import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2539020 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879686315) (lf 118211795902611) (lf 3359067)) (node (lf 113810124955787) (lf 3825639445) (lf 6241820701) (lf 1785946)) (node (lf 87421711769739) (lf 103916399599773) (lf 129758144512202) (lf 87421711769739)) (node (lf 30239724216359) (lf 120410416439435) (lf 3514795) (lf 30239724216359))) (node (node (lf 10134610055) (lf 96218744414351) (lf 16443416787) (lf 3457383)) (node (lf 7674638256168252850312) (lf 11437260579116744491030) (lf 6376087583) (lf 102265185058846)) (node (lf 8043492070650799079562) (lf 1441185969377509408) (lf 1908945) (lf 8043492070650799079562)) (node (lf 819750800968704134) (lf 14027432139) (lf 3326245) (lf 819750800968704134))) (node (node (lf 11476787339) (lf 11879702697) (lf 972895731106496662) (lf 3187075)) (node (lf 99516339626131) (lf 101717040857256) (lf 15705358563) (lf 113261912113206)) (node (lf 17044242358287) (lf 127008023060679) (lf 2007157) (lf 17044242358287)) (node (lf 15637881001) (lf 114912858267791) (lf 3424567) (lf 15637881001))) (node (node (lf 43432789794827) (lf 100617462112403) (lf 12765570287955624935450) (lf 95667175669776)) (node (lf 963870386419851410) (lf 103366643826842) (lf 1908841) (lf 119861129461846)) (node (lf 2214846481) (lf 14564335817) (lf 208914994790460) (lf 2214846481)) (node (lf 102816082649227) (lf 14027432081) (lf 3342661) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 133605092909203) (lf 3490139)) (node (lf 113811198697607) (lf 12685058227) (lf 121510733455517) (lf 86871887822876)) (node (lf 120407060603027) (lf 516143) (lf 129207784521898) (lf 120407060603027)) (node (lf 56628540203047) (lf 981897982156300426) (lf 3244315) (lf 56628540203047))) (node (node (lf 13355901063) (lf 96768768655502) (lf 16443482325) (lf 3391851)) (node (lf 3422740499) (lf 100617327796375) (lf 6241853473) (lf 126454441230366)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 129757943038128) (lf 85837127663781805736280084)) (node (lf 3288670247) (lf 14832771277) (lf 3162411) (lf 3288670247))) (node (node (lf 13624500363) (lf 1466419) (lf 118211594469526) (lf 3416479)) (node (lf 30238650327047) (lf 1531963) (lf 57731273482279) (lf 128655075131446)) (node (lf 88521357615255) (lf 127008023044231) (lf 134706483601589) (lf 88521357615255)) (node (lf 58827026571307) (lf 114363102445710) (lf 3522875) (lf 58827026571307))) (node (node (lf 43433863536647) (lf 102816619585683) (lf 120960977617098) (lf 117657408552976)) (node (lf 32437673631771) (lf 1548349) (lf 15638257865) (lf 126458467762266)) (node (lf 270365) (lf 50033081294923) (lf 25636356158) (lf 270365)) (node (lf 837765199746654346) (lf 50033618231379) (lf 3342667) (lf 837765199746654346)))) (node (node (node (lf 2617368583) (lf 26941189349415) (lf 1089990970819895442) (lf 3408225)) (node (lf 1187857) (lf 16443187381) (lf 121510666272924) (lf 113260167282716)) (node (lf 102815008776339) (lf 4228309023) (lf 1639370194860736556) (lf 102815008776339)) (node (lf 96218610196615) (lf 5436448843) (lf 3440927) (lf 96218610196615))) (node (node (lf 1812062219) (lf 3288719401) (lf 12617996333166656897094) (lf 3285391)) (node (lf 5570453523) (lf 101167352037526) (lf 1585318752055656480) (lf 102266258800686)) (node (lf 103914386186381) (lf 47834058006599) (lf 1666395641519816754) (lf 103914386186381)) (node (lf 3825541129) (lf 1695823) (lf 3457327) (lf 3825541129))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 729175) (lf 3408255)) (node (lf 118208171532435) (lf 11584834534455804051482) (lf 1612345848116068390) (lf 126456320278586)) (node (lf 87971601793174) (lf 5436416071) (lf 7852466233) (lf 87971601793174)) (node (lf 58827026554891) (lf 5436465225) (lf 3440961) (lf 58827026554891))) (node (node (lf 113809185431691) (lf 837769598330101906) (lf 120410617757850) (lf 133050571571216)) (node (lf 50029859659795) (lf 499771) (lf 59930565173323) (lf 133056342933606)) (node (lf 10805821584) (lf 12175256455500821782538) (lf 3227907) (lf 10805821584)) (node (lf 1417261) (lf 50033618214931) (lf 3244369) (lf 1417261)))) (node (node (node (lf 4765048839) (lf 11142112670088899674126) (lf 6241820755) (lf 3539297)) (node (lf 6493974569610265067656) (lf 31339772698647) (lf 778319) (lf 128653330300956)) (node (lf 120409073901723) (lf 4094042145) (lf 1941737) (lf 120409073901723)) (node (lf 100617059360903) (lf 6241787981) (lf 3195173) (lf 100617059360903))) (node (node (lf 5033385995) (lf 11215841098488869093392) (lf 12617996332616565440534) (lf 3252619)) (node (lf 12013756563) (lf 3825655849) (lf 63229100089443) (lf 126455514972206)) (node (lf 121508719730829) (lf 12027736546106405347334) (lf 134156727894226) (lf 121508719730829)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 3277107) (lf 11342766217))) (node (node (lf 25840603766799) (lf 11289668611578937106450) (lf 1794139) (lf 3539327)) (node (lf 118209782210711) (lf 103916399583387) (lf 127558852821190) (lf 119860592590926)) (node (lf 1318945) (lf 7047159881) (lf 206715166064696) (lf 1318945)) (node (lf 96218878664843) (lf 12396576851988690042896) (lf 3178821) (lf 96218878664843))) (node (node (lf 96217938927759) (lf 3825639475) (lf 761947) (lf 1490998)) (node (lf 50031738707979) (lf 4094009373) (lf 1630362445917274154) (lf 50031738707979)) (node (lf 1482921) (lf 113813212455051) (lf 3326211) (lf 1482921)) (node (lf 4094042157) (lf 12470512451469814947858) (lf 3359063) (lf 4094042157))))) (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 133605361361107) (lf 3391835)) (node (lf 113811198697611) (lf 7852204085) (lf 761933) (lf 1884262)) (node (lf 102815008792731) (lf 103915929829532) (lf 129758144512170) (lf 102815008792731)) (node (lf 56628003282983) (lf 129206509461643) (lf 3547567) (lf 56628003282983))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 14295916693) (lf 3506535)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 6376054863) (lf 113260301500446)) (node (lf 8043618171440365453450) (lf 696397) (lf 1908913) (lf 8043618171440365453450)) (node (lf 1035923583082487942) (lf 14832738507) (lf 3162407) (lf 1035923583082487942))) (node (node (lf 13624270987) (lf 11879702673) (lf 118761685926038) (lf 3219847)) (node (lf 1237015) (lf 12416630964) (lf 16242229475) (lf 117659958689846)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 958579) (lf 86441664369572614550798358)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 3522871) (lf 8560118009301034123400))) (node (node (lf 43433863536651) (lf 133602945179827) (lf 12765570287405265141786) (lf 100065222246416)) (node (lf 963870385950048390) (lf 103366643761306) (lf 7047274569) (lf 126458199326806)) (node (lf 270367) (lf 15638077641) (lf 208914994659388) (lf 270367)) (node (lf 129205167055019) (lf 14027399313) (lf 3162439) (lf 129205167055019)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 133605361344659) (lf 3539291)) (node (lf 113811198828687) (lf 16443154611) (lf 121510733389981) (lf 95667980976156)) (node (lf 102814874558603) (lf 516127) (lf 1941613) (lf 102814874558603)) (node (lf 56628003266567) (lf 1053955576194228362) (lf 3490077) (lf 56628003266567))) (node (node (lf 13356032135) (lf 96218677297294) (lf 1761367) (lf 3457387)) (node (lf 5570224147) (lf 828762948696850582) (lf 6241787937) (lf 128653464518686)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 1990771) (lf 85837127663781805736280076)) (node (lf 3825541159) (lf 15906611405) (lf 3309867) (lf 3825541159))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 1777753) (lf 3539325)) (node (lf 47830836371463) (lf 33539064422427) (lf 56631493189671) (lf 113262180548666)) (node (lf 88521357615247) (lf 963883583378350214) (lf 16443408564) (lf 88521357615247)) (node (lf 58827831877675) (lf 113813011087502) (lf 3350935) (lf 58827831877675))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 990912328639266970) (lf 119856431841296)) (node (lf 50029859676187) (lf 4094124085) (lf 15638257833) (lf 128657491050586)) (node (lf 270353) (lf 58829979623499) (lf 3162371) (lf 270353)) (node (lf 1053944579064430763) (lf 63227757764691) (lf 3359055) (lf 1053944579064430763)))) (node (node (node (lf 4764852231) (lf 26941189349391) (lf 1089990970954113170) (lf 3440993)) (node (lf 82209907429036952849055752) (lf 16443220149) (lf 121510263619740) (lf 117658213859356)) (node (lf 120407194820755) (lf 4228243487) (lf 15906726093) (lf 120407194820755)) (node (lf 127005338443943) (lf 6241755211) (lf 3490079) (lf 127005338443943))) (node (node (lf 2885804043) (lf 3288719377) (lf 103366625961301253300994070) (lf 3482023)) (node (lf 10403111059) (lf 100617260679318) (lf 1585318752055590944) (lf 113261375242286)) (node (lf 103914654638229) (lf 56630687899719) (lf 1666395641519685682) (lf 103914654638229)) (node (lf 7046897705) (lf 44535523139599) (lf 3522863) (lf 7046897705))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 729173) (lf 3441023)) (node (lf 118209782145171) (lf 11584834534455803985946) (lf 1612345298024710182) (lf 128655343566906)) (node (lf 87971601793166) (lf 5973286983) (lf 206715971502168) (lf 87971601793166)) (node (lf 10994520702001000833034) (lf 5436465169) (lf 3506497) (lf 10994520702001000833034))) (node (node (lf 87420906365063) (lf 1089971177462849682) (lf 1810525) (lf 1277980)) (node (lf 32437673615371) (lf 4094124077) (lf 58830516477995) (lf 133056611369066)) (node (lf 10805805200) (lf 12175328519691929477130) (lf 3260675) (lf 10805805200)) (node (lf 3288703019) (lf 63227757748243) (lf 3260753) (lf 3288703019)))) (node (node (node (lf 10134560903) (lf 11142112670088899641358) (lf 5973385237) (lf 3162467)) (node (lf 7674566190327676371080) (lf 11437260579666835947558) (lf 778271) (lf 133051376877596)) (node (lf 120409073868947) (lf 1441185969646010416) (lf 1941713) (lf 120409073868947)) (node (lf 127005875364007) (lf 7315529805) (lf 3227941) (lf 127005875364007))) (node (node (lf 11476770955) (lf 97318524526737) (lf 119311441748119) (lf 3375481)) (node (lf 14161240211) (lf 466999) (lf 194620672491619) (lf 128654538260526)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 134156727894194) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 3309875) (lf 15637749927))) (node (node (lf 43432789811215) (lf 11289920813158069854226) (lf 51133398278219) (lf 1179664)) (node (lf 118209782145159) (lf 102816351084699) (lf 127558852821158) (lf 126457662455886)) (node (lf 18144022470673) (lf 14027399367) (lf 7852630109) (lf 18144022470673)) (node (lf 129204361732267) (lf 14027448525) (lf 3195205) (lf 129204361732267))) (node (node (lf 113810124972175) (lf 4094074931) (lf 6241869853) (lf 1523770)) (node (lf 85231410240267290920763402) (lf 499757) (lf 1630361895557480490) (lf 85231410240267290920763402)) (node (lf 1482925) (lf 129207314784459) (lf 3350935) (lf 1482925)) (node (lf 3288702989) (lf 12470512453668838203410) (lf 3408215) (lf 3288702989))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 133605361377491) (lf 3440987)) (node (lf 96217938911367) (lf 7852236853) (lf 6241755165) (lf 1917034)) (node (lf 120407194837147) (lf 516155) (lf 1062978719843958954) (lf 120407194837147)) (node (lf 56628540153895) (lf 129207314768011) (lf 3383707) (lf 56628540153895))) (node (node (lf 13355835527) (lf 96768768688294) (lf 14832836821) (lf 3211625)) (node (lf 1204243) (lf 101717107957911) (lf 6376054815) (lf 117658348077086)) (node (lf 8043618172539877081226) (lf 178126521466952) (lf 15638077617) (lf 8043618172539877081226)) (node (lf 1035927981128999046) (lf 15906480331) (lf 3211559) (lf 1035927981128999046))) (node (node (lf 11476885643) (lf 11879686289) (lf 972895731106496662) (lf 3375485)) (node (lf 30238650327059) (lf 12416630952) (lf 16242262243) (lf 119858981978166)) (node (lf 86441664369572614550798350) (lf 118211393151111) (lf 7852679253) (lf 86441664369572614550798350)) (node (lf 1400875) (lf 114363102478534) (lf 3359035) (lf 1400875))) (node (node (lf 25840603750407) (lf 102816485367955) (lf 121510733439179) (lf 102264245534736)) (node (lf 963870386419851398) (lf 846779546229620890) (lf 7047274537) (lf 128657222615126)) (node (lf 2214830097) (lf 15638143177) (lf 208914457788476) (lf 2214830097)) (node (lf 129204361715851) (lf 941365585509941392) (lf 3244363) (lf 129204361715851)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 981902380739747986) (lf 3318163)) (node (lf 7600770206283894702214) (lf 12685090997) (lf 121510666338508) (lf 100066027552796)) (node (lf 120407060603019) (lf 4228341791) (lf 7315742797) (lf 120407060603019)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 3359007) (lf 10847144912192706764806))) (node (node (lf 109962438189190) (lf 1450033) (lf 48934106587207) (lf 3244397)) (node (lf 3422773267) (lf 101167352135846) (lf 5973352481) (lf 133051511095326)) (node (lf 103914654638235) (lf 14228750536) (lf 64329148424243) (lf 103914654638235)) (node (lf 3825606697) (lf 14832738445) (lf 3326251) (lf 3825606697))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 5973401685) (lf 3359103)) (node (lf 47832447049751) (lf 32439015923739) (lf 1612345848116297798) (lf 117660227125306)) (node (lf 88521357582479) (lf 1035941177416278150) (lf 7852597337) (lf 88521357582479)) (node (lf 32438747488267) (lf 1712209) (lf 3375425) (lf 32438747488267))) (node (node (lf 87420906365067) (lf 133602945163411) (lf 120960977617050) (lf 126453501706256)) (node (lf 50031738724379) (lf 4094124077) (lf 128108541313192) (lf 133055537627226)) (node (lf 88521357631633) (lf 58829979639883) (lf 3187075) (lf 88521357631633)) (node (lf 1053937981860438154) (lf 63228026200147) (lf 3457359) (lf 1053937981860438154)))) (node (node (node (lf 2617434119) (lf 26941189316623) (lf 1744981) (lf 3490145)) (node (lf 114908697059465) (lf 1499191) (lf 778331) (lf 119857237147676)) (node (lf 102815008776331) (lf 4228358201) (lf 15906726061) (lf 102815008776331)) (node (lf 100616656707719) (lf 7315497035) (lf 3522847) (lf 100616656707719))) (node (node (lf 5033287691) (lf 3288702993) (lf 12617996333166656897046) (lf 3391859)) (node (lf 12013723795) (lf 1515577) (lf 1585318751787155488) (lf 117659421818926)) (node (lf 121506840682637) (lf 56630687948871) (lf 1666395090623021106) (lf 121506840682637)) (node (lf 11879653543) (lf 44535523106831) (lf 3211569) (lf 11879653543))) (node (node (lf 1171471) (lf 63225610002451) (lf 729161) (lf 3473791)) (node (lf 100615985488007) (lf 11584834533905444192282) (lf 128108608413863) (lf 133053390143546)) (node (lf 87971601760398) (lf 5973352521) (lf 206715971502136) (lf 87971601760398)) (node (lf 10994736881380184383498) (lf 5436448785) (lf 3522881) (lf 10994736881380184383498))) (node (node (lf 96216999387271) (lf 1089973376486105234) (lf 6241869909) (lf 1294366)) (node (lf 50029859659787) (lf 4094124061) (lf 1630362445917470794) (lf 50029859659787)) (node (lf 160532187676712) (lf 120410416455883) (lf 3285391) (lf 160532187676712)) (node (lf 4094009387) (lf 63228026183699) (lf 3162451) (lf 4094009387)))) (node (node (node (lf 11208302727) (lf 11142112669538808283150) (lf 14564368595) (lf 3309923)) (node (lf 7674638247921714299016) (lf 11437260579666835947542) (lf 6376087639) (lf 95668115193886)) (node (lf 120409073868939) (lf 1441185969646010400) (lf 1941681) (lf 120409073868939)) (node (lf 127005338427527) (lf 5436448781) (lf 3260709) (lf 127005338427527))) (node (node (lf 13624254603) (lf 11879702701) (lf 118211661586583) (lf 3424633)) (node (lf 14161436819) (lf 466997) (lf 194621209395299) (lf 133052584837166)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 134156727763122) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 3326259) (lf 12416589993))) (node (node (lf 43433863553039) (lf 11289920815357093109778) (lf 12765570287955625001034) (lf 85771570872336)) (node (lf 819742003734659206) (lf 846779546229620890) (lf 127558852591782) (lf 128656685744206)) (node (lf 2214846493) (lf 14564270279) (lf 7852499005) (lf 2214846493)) (node (lf 102815948431499) (lf 14027448521) (lf 3227973) (lf 102815948431499))) (node (node (lf 113811198713999) (lf 7852171315) (lf 6241869853) (lf 1687630)) (node (lf 85232590957988797898440714) (lf 499741) (lf 130307900334251) (lf 85232590957988797898440714)) (node (lf 12081004712) (lf 120410282221707) (lf 3449251) (lf 12081004712)) (node (lf 7315267629) (lf 120410953392339) (lf 3424599) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 120410953375891) (lf 3473755)) (node (lf 113810124955783) (lf 12416622771) (lf 761885) (lf 1982578)) (node (lf 102814874558611) (lf 516151) (lf 129758144315562) (lf 102814874558611)) (node (lf 30239724199943) (lf 1053962173398221003) (lf 3490065) (lf 30239724199943))) (node (node (lf 11208417415) (lf 96768768688270) (lf 16443449557) (lf 3342697)) (node (lf 1812127763) (lf 101717107859607) (lf 6375989279) (lf 119857371365406)) (node (lf 1286173) (lf 1679561) (lf 1712305) (lf 1286173)) (node (lf 1384489) (lf 13758980237) (lf 3309863) (lf 1384489))) (node (node (lf 13624369291) (lf 11879653521) (lf 118761685827734) (lf 3391869)) (node (lf 47830836371475) (lf 12416614568) (lf 1892455) (lf 126456051843126)) (node (lf 86441664369572614550765582) (lf 127007486173319) (lf 7852679221) (lf 86441664369572614550765582)) (node (lf 32438747504683) (lf 114363102478478) (lf 3391803) (lf 32438747504683))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 120410684874907) (lf 113259361976336)) (node (lf 1269787) (lf 102816283967642) (lf 1621353597059530792) (lf 133055269191766)) (node (lf 2214830097) (lf 1663051) (lf 778303) (lf 2214830097)) (node (lf 129205167022219) (lf 1728595) (lf 3293515) (lf 129205167022219)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 1089988771796639890) (lf 3375457)) (node (lf 7600842263877932630150) (lf 12416622741) (lf 121510666338460) (lf 102265050841116)) (node (lf 120409073885339) (lf 4228309039) (lf 7315742765) (lf 120409073885339)) (node (lf 100617059377319) (lf 1053962173398212746) (lf 3408159) (lf 100617059377319))) (node (node (lf 1138699) (lf 3288719405) (lf 48934106587159) (lf 3309933)) (node (lf 5570256915) (lf 101167352135830) (lf 1585318752055656528) (lf 100067235512366)) (node (lf 121506840682651) (lf 1630279) (lf 1666395641519816786) (lf 121506840682651)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 3359023) (lf 7046832169))) (node (node (lf 774704907479523466) (lf 63225878454323) (lf 5973401673) (lf 3383707)) (node (lf 100615985488019) (lf 11584834534455804051498) (lf 1612345848116297766) (lf 119859250413626)) (node (lf 720663361889681550) (lf 1035945575462789254) (lf 7852597305) (lf 720663361889681550)) (node (lf 58827831894059) (lf 5436465229) (lf 3408193) (lf 58827831894059))) (node (node (lf 96216999387275) (lf 133603213598867) (lf 120960977551514) (lf 128652524994576)) (node (lf 32437673615379) (lf 4094124061) (lf 1925227) (lf 128658296356966)) (node (lf 10805821596) (lf 50033081278475) (lf 3195139) (lf 10805821596)) (node (lf 1053944578930204810) (lf 63228026216531) (lf 3490127) (lf 1053944578930204810)))) (node (node (node (lf 4764917767) (lf 11142112670088899674150) (lf 5973385299) (lf 3514795)) (node (lf 114910844690577) (lf 31339772796951) (lf 778327) (lf 126454307012636)) (node (lf 120407194820747) (lf 4094107697) (lf 130307833036972) (lf 120407194820747)) (node (lf 127005875314855) (lf 5167996941) (lf 3178789) (lf 127005875314855))) (node (node (lf 2885902347) (lf 3288670225) (lf 12617996333166656798742) (lf 3424627)) (node (lf 14161207443) (lf 3825655861) (lf 1859683) (lf 119858445107246)) (node (lf 121508719763613) (lf 47834057990151) (lf 133605898215603) (lf 121508719763613)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 3162419) (lf 12416524455))) (node (node (lf 43431850270727) (lf 63225878437907) (lf 14564360392) (lf 3506559)) (node (lf 118208171532423) (lf 103916399648939) (lf 127008828350631) (lf 117661569302606)) (node (lf 87421510402190) (lf 7047094345) (lf 206715971371064) (lf 87421510402190)) (node (lf 102816082665643) (lf 5436416017) (lf 3547567) (lf 102816082665643))) (node (node (lf 113809185431687) (lf 1482805) (lf 6241869901) (lf 1425454)) (node (lf 50031738740763) (lf 499765) (lf 1630362445917470762) (lf 50031738740763)) (node (lf 1417385) (lf 129206509478091) (lf 3293443) (lf 1417385)) (node (lf 7315234859) (lf 12470404365078758055954) (lf 3293523) (lf 7315234859)))) (node (node (node (lf 13355786375) (lf 97318524510375) (lf 14832804051) (lf 3424615)) (node (lf 7674638256168252850316) (lf 11437260579666835849238) (lf 6376087631) (lf 100066161770526)) (node (lf 6862900449933387776138) (lf 1441185969645944864) (lf 15906513073) (lf 6862900449933387776138)) (node (lf 127005875298439) (lf 7315628109) (lf 3309861) (lf 127005875298439))) (node (node (lf 10403045515) (lf 97318524493969) (lf 118761685926086) (lf 3449251)) (node (lf 7748434236364146507923) (lf 466985) (lf 133606435250403) (lf 102266795671606)) (node (lf 1302559) (lf 113812943986823) (lf 133605831098546) (lf 1302559)) (node (lf 12416524425) (lf 114912858300559) (lf 3359031) (lf 12416524425))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 12765570287955625000986) (lf 86871082516496)) (node (lf 963857191810515078) (lf 103366643826858) (lf 127008761233574) (lf 133054732320846)) (node (lf 2214846481) (lf 15638012103) (lf 208914994790492) (lf 2214846481)) (node (lf 129205167038635) (lf 14027448465) (lf 3293509) (lf 129205167038635))) (node (node (lf 96217938911371) (lf 4094107701) (lf 761941) (lf 1753174)) (node (lf 87421711769747) (lf 103916399665309) (lf 129207851638955) (lf 87421711769747)) (node (lf 1368103) (lf 129207314800843) (lf 3482023) (lf 1368103)) (node (lf 7315365933) (lf 133605092925651) (lf 3490135) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf1a37ac3610659 0x163237bc3cb06b6 0x1be62e6858d8c9e 0xc7a37dc64f0b99) (w 0x2cc17046fd8df2 0x17562c185d48dff 0x1744380c63f0c79 0x1c161b084568e07)) (q (w 0x1aba383c4bf09b1 0x184a357c309060e 0x18f631e87098c7e 0x12d2385c557096a) (w 0x2a386c1630936 0x1c4605a870f8042 0x15a2389c58d0c1d 0x164c2c087158cae))) (q (q (w 0x19342b44717828e 0x193c31d45858b0a 0x1c6e327864c8e33 0x1c7e2b4871d8c1e) (w 0x193c2e24721896a 0x18862bf86208b8b 0x1c6c31d472389a6 0x1bec2d7471b8ad2)) (q (w 0x1c6638c85be8b5f 0xaba392c37f08d1 0x10c0054727856a 0x1cae1d086f48e53) (w 0xebc196472d8792 0xde61bc832c875f 0x1cbe1e586f7069d 0x161a2cac5830b29)))) (q (q (q (w 0x78c11545878c2e 0xb7a399c1990e63 0x1c6c2ab473584d6 0x1cde19783c88e37) (w 0x89c11581b50349 0x1cee06182ae8e73 0x1cf618283070d7d 0x51239fc11308d9)) (q (w 0x1cb41e5474181ee 0x1d0e0e782188e5b 0x1ac618483050d61 0x13723a2c4510cfd) (w 0xd0c3364747833a 0x9bc00547498cd2 0x16de32085b68e97 0x1d360ba825b0b2e))) (q (q (w 0xa6a3a7c0d902ad 0xa442a547518576 0xb600e802c8ea7 0xd861ad8361088d) (w 0xd6c1a683db0659 0x1d5e14382708eab 0x1caa2e2c5c50b99 0x66c26d472b883a)) (q (w 0x1d6e0f0800a8eb3 0x1d7617082e304d2 0x1d7e32386490c21 0xc7a3b0c08b02a5) (w 0x185c30a4763860a 0x17b23b3c5d30ecb 0x185c2f745ed8c66 0x15f62be85c08bdf))))) (q (q (q (q (w 0x173a2e0c7130965 0xc7c3b4c6470c92 0x424086800a8ed7 0x1dbe085800a8edb) (w 0x193c3004771820e 0x171a3b9c60f0c03 0x1db436745c78c92 0x15ec2f0476d8ee2)) (q (w 0xf123bac5a1064a 0x194c2b447778686 0x1de6202843e8ca7 0x2a2bfc57f0b61) (w 0x45c005477b8102 0x16fa3bfc1130efb 0x1c0c2ab45bf8c9e 0x1e0e2df85cc8f03))) (q (q (w 0x16443c2c63f0bf9 0x17e632785f88f0f 0x18cc32a47898c76 0x86c2d8c5690b62) (w 0x16ce2c185b28f17 0x1b0a3c6c19b0565 0x17e430746c388a2 0x1e4632486468f1f)) (q (w 0x12ca2c9c5810b25 0x54a2c0c5810c2a 0x22c11346158102 0x9742ba85b88f27) (w 0x176419245758b3a 0x5d42bd85a08b3b 0xc9414085e10af7 0x2c01f822a8503)))) (q (q (q (w 0xb8c16f80b90546 0xc1c34f45a183ae 0x1e5e03f81528f2b 0xf2a2ccc59902e9) (w 0xb7a3ccc471087a 0xb9a3cdc2e1008a 0x4640ab479d8082 0x1e8620384428f3f)) (q (w 0x4543d1c1110015 0x1e9e03f81568f4b 0x78c28347a9822a 0x1eb604581568f57) (w 0x1a1a3d7c0b90015 0xe0400547b184d6 0x1ed624c867c8f67 0x140a3dbc2690015))) (q (q (w 0x44c0a847b9897e 0x1ef6089800a8f77 0x183c2f5c64f0bd5 0x180e32486028c9f) (w 0x13723dfc4bf0a7d 0x19fa3e0c19309d6 0xe0423447c3886e 0x1f1e0cd84dc8f8b)) (q (w 0x1243e4c19b0455 0x20c1e483c7069e 0x1bc41f786e88f97 0xc7c37d864c8f9b) (w 0x1bee17e864d8ad2 0x1a7618583090d39 0x89a3e7c4b90d55 0x1f4e04187d183c2)))))) (q (q (q (q (q (w 0x195a200c4010885 0x141c26246578c2e 0x114435a47d5808e 0x80c10685068faf) (w 0x1f6e1a383c88fb3 0xb0e16281790585 0x9ca162c2330641 0x1f7616f82e30172)) (q (w 0xe3231bc63f0c6d 0xe8c1c547df8742 0xb823f0c46d08e2 0x4dc18147e384d2) (w 0x158c3b4831c8fcb 0x1f9e24d86748ed3 0x15623bdc0870ef5 0x34400547e98c76))) (q (q (w 0x1df23f6c0d70fd7 0xa34170477d81ae 0x35c3d247ef850e 0x5f23f8c15502a6) (w 0x171416847f38402 0x6f40be47f5863a 0x1fde114822b03ae 0xb84173820303d9)) (q (w 0x1fee320856a8ff3 0x1ff60ba80030b2e 0x19fa3ffc1c903a2 0x192431a4801892e) (w 0x200e04586768c6b 0x19d2402c1cf0439 0x16bc18f48078116 0x92415548098432)))) (q (q (q (w 0x15b42b580029017 0x15b6067800a8ad7 0xa41e4480d81aa 0x20462a18532901f) (w 0x8ac114820103dd 0x205620f84929027 0x1a0240bc11908d9 0xa241394819892a)) (q (w 0x110619784409037 0x2a40ec3dd0659 0x160c2e4481f8166 0x17262a185628b07) (w 0x1422410c08702a9 0xf2a411c045008e 0x10c284482586fe 0x40c0b948278082))) (q (q (w 0x20ae042800a9053 0x20b608d840708e1 0x11b2417c0b702a1 0x18cc31548318236) (w 0x80c10482269067 0x20de0da8226906b 0x18a241cc25305a1 0xf741e446298c92)) (q (w 0x20f62c182ce9077 0x17642fac6410be9 0x21060e282e6907f 0xd32421c54b0a75) (w 0x1124221884586ba 0x212605d800a908f 0x11c2425c291058d 0x18fc30f484d880a))))) (q (q (q (q (w 0x18fe13a82ae8c3f 0x1122427c3430795 0xcb2428c0270056 0xd842218853884a) (w 0x22c1e343618752 0x215e19d83c490ab 0x1122395c72b088d 0x9241594859868a)) (q (w 0x21760bb82c690b7 0xf2a42fc1e50455 0x6dc0d148618116 0x21961598863855e) (w 0xc9400187fb0bb1 0x92c12887fc8bb3 0x946149854a8497 0xaca3fdc06d02a5))) (q (q (w 0xad4156486784d6 0x21ae13582e690d3 0x38a3bac77502e9 0xcac248486d816e) (w 0x6dc0be448f891e 0x21be21485388923 0x2a438c40308da 0xf12439c03f0046)) (q (w 0xd74221487586fe 0x16433148778892 0x15d62ba817490f3 0x21ee06980db0015) (w 0x21f623883a308d9 0x1c6a43fc26b0a7d 0x1c7c25848818a86 0x220e30186508e3f)))) (q (q (q (w 0x11e4442c56908ba 0xdbc2ec4887892a 0xd6c26e436986d2 0x11c1c5436386c6) (w 0xc72444c46d08d2 0x1e0418e488b85fa 0x223608c82e08f03 0x223e21b878f0969)) (q (w 0x224607b830d0285 0x224e1f883e90bb1 0x22561b680eb08c1 0x117431586330c0d) (w 0xa4c16f462b89f6 0x1c4c25a46338516 0xc340748142912f 0x196c0ad86729133))) (q (q (w 0x226e1a1844882b7 0x8aa44ec47908c1 0xfc1e34837906e 0x9ac29d489f808e) (w 0x228e08281529143 0x229625a864f076d 0x17f62fe87090961 0x21aa384c8970285)) (q (w 0x13ac26d489783ce 0xf4425a48a7832e 0x15a432b85fe9153 0x22ae32885688caf) (w 0x1c7a0f4c20703d1 0x11e438f48ad890e 0x191c3248650915f 0x157c324c5690c8f))))))) (q (q (q (q (q (q (w 0x17862f083248ca3 0x19622ffc6170bfd 0x15a416a88b18b06 0x18642ea888a85ab) (w 0x170e2eb85c29167 0x175e2b4829d0cb2 0x22d621f80290885 0x22de1e380250789)) (q (w 0x191e2b486470ac1 0x22e645a834d087d 0x22ee1e288b7069d 0xabc45ec0270345) (w 0x5e445e48bf855a 0x1d4c2a582ad055e 0x23063b984b2917b 0xac2461c0cd0285))) (q (q (w 0x1e1421a48c5837a 0x2dc15746138c26 0x232601482b2918f 0x136a465c28702f9) (w 0x177419248cd832e 0x136c015834a8bbb 0xd1c26f48cf89b2 0x234e01183c891a3)) (q (w 0x235621b878f095d 0x15a22efc5df0649 0xa2c2a548d78942 0x154a2a5c5390a7e) (w 0xfa41b448d98c7a 0x20fc19248db87e2 0x182630b8608907f 0x15a246ec11d08e1)))) (q (q (q (w 0x80446548b19162 0x22ce45984b09197 0x140c28080490711 0x22c645882d091bf) (w 0x91e123824502f9 0x11e446b871d0965 0x15a4441845e8e3b 0x235e05a800a9107)) (q (w 0x110a470c343087d 0x16c0a248e391ae 0xb60dc802c91cb 0x2242473c42904a1) (w 0x1fc42f48918942 0x227624a889c90bf 0x230a3a8c3070ea1 0x125c44748c38622))) (q (q (w 0x229624c88a4911f 0x2352474c495115d 0x126c38448d5892e 0x1c7624d871c8e13) (w 0xa2bbc5770005 0x15bc00145798af2 0x15c62b880028adf 0x5d2001c5730005)) (q (w 0x166c0ba45738b2e 0x5d62cf81748b2f 0x15a2192c5db0649 0x19542b4459b8cb2) (w 0x162e30b858a8ad3 0x178a2cfc6410c35 0x19042d145db8c82 0x16a632085a88b47))))) (q (q (q (q (w 0x16622b7c6430add 0x190c19245998c86 0x15c631c8570864b 0x17722cbc6390b2d) (w 0x18c42f945dd8c72 0xe31880028bc7 0x17da2f3c60d0bcd 0x18342bb45f38c1a)) (q (w 0x177e30685de8aef 0x16f22d6c5cb0b59 0x172c2bc45bd8b96 0x172e25288c28af3) (w 0x1f522fbc0050f95 0xa943ab460d808a 0x186e01182b28c2f 0x1dd2318c2ef0639))) (q (q (w 0x219231cc4e309ca 0x1fe2320c007016e 0x1732321c0090176 0x15dc2dd46558b0a) (w 0x1d5e1ba88ba8cb3 0x14fa3e5c41f10dd 0xe32210c53b0842 0xf241e287d58086)) (q (w 0x22ee063857890df 0x2a461c2fb0af5 0x67c00548eb822a 0x23be30188aa91db) (w 0xc82478c04103d9 0xf9c29e48f38caa 0x23de003812291eb 0x23e613680cf055d)))) (q (q (q (w 0x11b247dc2490e4d 0xd2422448fd87ce 0x1c542c9814291ff 0x240e2ea831c9203) (w 0xc72482c6450ac5 0x13c42af49078caa 0x13c63c8845d0a5e 0x11f417e876b0ac5)) (q (w 0x30c223476b8a86 0x1cc036800a9213 0x1cee124873a9217 0x18be28885df0c5d) (w 0x1894273490d83fe 0x552487c5990c4b 0x22dc005491180e6 0x11ba489c467113e))) (q (q (w 0x39c2e5491581ce 0x24661f38442922f 0x1122320c0bd0c81 0x20fc1fc491b804a) (w 0x20fe1b6888487f3 0x1442442c32b08ad 0x13a426c45118c5a 0xc94312462d8682)) (q (w 0x189625f862c864b 0xef248ec4bf0a95 0x247e19b8437001e 0x1372490c4bf0a01) (w 0xe4c1db49238682 0x2ac1fd49258732 0x2a1fdc431086e 0x10c0398927816e)))))) (q (q (q (q (q (w 0x54c236846f02a2 0x144c1bd85009253 0xe9e1d3809a86f7 0x115a47fc0db11fd) (w 0x1124213892b86ba 0x111a496c0d30a7a 0xe4c27a492f865e 0x1d7c2584931873e)) (q (w 0x11ba49ac5631267 0x24e608e8937870a 0x24ee26f835f09b5 0x237a309c6130961) (w 0x237e25f89210746 0xb8a49ec349088d 0x24fe173881b9036 0x50a442c3271109))) (q (q (w 0x173419045c18b82 0x250e08582e29283 0x2e4157494583ce 0xbc432a8762928f) (w 0x252e19a84309293 0x158a4a6c3e70861 0x2f4321494f8aa2 0x254606189188c87)) (q (w 0x2ec4a9c38b08dd 0x2556444840f0012 0xab2248c28d0921 0x1224196495784d6) (w 0x35c49e49598916 0x16062c0871492b7 0x24a6082816d1251 0x12cc4aec75f0ac9)))) (q (q (q (w 0x9d24afc48705ea 0x258615982b1050e 0x10e24b1c0d5033e 0x14024b2c3f3018e) (w 0xea437a49678a26 0xbc418e46f5884a 0x25ae084846c92d3 0x2a4b6c2f10ec5)) (q (w 0x15e42f4496f8236 0x194c31b852e92e3 0x1f8e3f1800a92e7 0x5f24bac2690565) (w 0xfbc4a5497784be 0x240a32bc6571297 0xea4196490385d2 0x2456239891492f3))) (q (q (w 0xdca4bdc26b05c1 0x9ac45f497192e2 0x25f600280dc917f 0x25fe03d816d02a5) (w 0x1c924c0c34309b1 0x16642da4983883a 0x1c400542398472 0x1ca41e4459980ee)) (q (w 0x261614982e08b6b 0xce24c3c95908dd 0xce621a8431002e 0x260a4c4c041078d) (w 0xddc4b34983884a 0x11bc05d891292cf 0x12c2489c37f0e4a 0x614267463d8c7a))))) (q (q (q (q (w 0x3340a3498b89ca 0x263e08e800a931b 0x8c0d049918236 0x26561d188529327) (w 0x110a4cbc383078d 0x11c24ccc40901a6 0xf124cdc40b0236 0xf6c40e437786ee)) (q (w 0x215e1ee8856903b 0xf224cec4090885 0x1f561a187770faa 0x267e1e5804702a5) (w 0x14a24d0c0cd1121 0x9bc17349a38a16 0x269e2dc8258934b 0x14d24d4c1c509f5))) (q (q (w 0x114425a49ab8492 0x26be1a383ca935b 0x25aa4d8c19f11a1 0xd1c26e496b8816) (w 0x107420849b3833e 0x111c05b88e0936b 0x2cc44d49b78686 0x236425a49b98176)) (q (w 0x26ee1f7843491b3 0x1e024dec3ef0861 0x1d2c17049bf8a86 0x270e06781509383) (w 0x271612c85bd0bc1 0x24d2169c58305a5 0x9c49349c7890e 0x8a40ce84c09393)))) (q (q (q (w 0x35c0ab49cb83c6 0x273e1a28446939b 0x2746283851d044d 0x7ec1ce841b0501) (w 0x4a60958129035a 0x11c2095c4871165 0x7ee20384490786 0x1422140c1e305cd)) (q (w 0x119c1e5439d897e 0x1cb220dc859068a 0x21641a28447083a 0x22ce0f382e68e5b) (w 0x5f24e9c083078d 0x3cc2bc49d585fe 0xbdc18e49d781de 0xa0c2b149d9857a))) (q (q (w 0x15ca141c2f7063a 0x15da4edc22f0462 0x5d24eec0f101ea 0x11c24efc22f0462) (w 0xa2417349e18232 0x14e24f2c2e313c7 0x8a24f3c427083a 0xbc42e449e980ea)) (q (w 0x27b60f182e293d7 0x279a4f7c51f044d 0x8f411349f1897e 0x27d6015822a93e7) (w 0x27de23780bb08d1 0xf224fcc19309b5 0xf4c45249fb8116 0x12c43b9845c93fb)))))))) (q (q (q (q (q (q (q (w 0x140c1d2838893ff 0xb82501c5091403 0xc2c38a4a0584de 0x28260dd81a4940f) (w 0x282e0aa8025088d 0xb7a506c1930449 0x512507c2e30172 0x1a22508c0eb0942)) (q (w 0x1dc1e44a1382ce 0x5fc10d4a15868a 0x1bd401f846a942f 0x1bd61c083c50796) (w 0x285a1eec3dd0789 0x165c2f24a178b66 0x10fc4e484468bcb 0xcb4212846c887f))) (q (q (w 0x286e14483029433 0xaa41734a1d8412 0x28864da8446943f 0x11c4237841f12f1) (w 0x1f7e3ef83c892f3 0x114409486190c2 0x1cae39583c89447 0x54a512c50f0ac1)) (q (w 0x1eea3bec1550efa 0x101c42347bb81a2 0x28a6202853e944f 0x101429c828b0a7d) (w 0x28ae0fa87fc8517 0x101414582710a7d 0xa2e0f0893e84e3 0xac250cc87d1431)))) (q (q (q (w 0xd6c4bc4a2d8336 0x267e040899e86b7 0x136426f81bb0341 0x216420e84468343) (w 0x12dc27d44d9868a 0x14240f48500945f 0x28c6068815083d3 0xf1a519c34309bd)) (q (w 0xcb21adc3cb06b6 0xd0c0d04a358682 0x20043dd877a946f 0x126433e87e71032) (w 0x206440087bb0efa 0xdfc284477d8fce 0x5e40db863e8f77 0x1a0231fc9610346))) (q (q (w 0x200624a87e70efe 0x60e0c581830ff9 0x206251cc4b90a5d 0x1f9c0a488010836) (w 0x16a42b9441b8efa 0x28ee31a85329003 0x1e6620d83810f31 0x206251ec5b3042d)) (q (w 0x34406b800b0f32 0x94c14d47998fce 0x106c3cc8156947f 0x1cac44d441b8fce) (w 0x85a395c343109e 0xd7c22345af8b5e 0x106c3da435f86ca 0x110c01288448837))))) (q (q (q (q (w 0x8c4b047998892 0x9426f48458c7e 0xd0450c4a418046 0x111a50cc4490886) (w 0x7ec3bd43418682 0x1ed43be814d0296 0x7ee40c87e70836 0x106e11982f1063d)) (q (w 0x7ee24b81fb0cfd 0x1dee08980b702ad 0x1df6002800901c5 0x2374207841f08dd) (w 0xab406a88d68f6b 0x107c20747e78562 0x290e05b853c9033 0x1f6a41dc33f1075))) (q (q (w 0x5fc42d4a45810e 0x15bc2d2818c90b7 0x1e062a08780948f 0x292628183a50a11) (w 0x292e02e806b0cbd 0x292c35180590ccd 0x293619a83ba9497 0x1c5a2d8c5b10439)) (q (w 0x6243c54a4f80d6 0x294606684348f17 0x1a42529c4790d01 0x295636586a301d2) (w 0x166a52bc5150a05 0x2966178883d907a 0x159c23d88c108c1 0x16ae2bb85aa9183)))) (q (q (q (w 0x55252dc11905cd 0x21cc1124a5d810a 0x4541714873844e 0xb8c507887294bf) (w 0x1e56185879494c3 0x5f22d0c2090b41 0x8f44394a6383ae 0x14ec210875294cb)) (q (w 0xdb41e988c094cf 0x29a603f882a9183 0x11c231ec63d0aad 0x24ec1a54a6b817a) (w 0x29be25f84de94db 0x892538c28d05bd 0x137a539c1bd036e 0x288c1154a75865e))) (q (q (w 0x29de20f840c9447 0xb8a53cc0b90565 0x29c241ac1d7106a 0x6dc1114a71850e) (w 0x23043674a7b837a 0x1b4c36586650d1e 0x39c08a81171183 0x44408988c094fb)) (q (w 0x230653e800b01ce 0x19ea53ec8ff0f31 0x66c0474a7f860a 0x11ec3474a818f32) (w 0x2a162f583b89507 0x211a543c0ff1461 0x1fc453f4a898812 0x28c60888a309517)))))) (q (q (q (q (q (w 0x29fc5188a691515 0xa1c14682dc9517 0x784160ca7b0582 0x35c06c81490016) (w 0x5265348a8b14fe 0x29ee428802b1441 0xacc545c2db0455 0xb0c0058199151b)) (q (w 0x29a40a48157022a 0x1e432d414994fe 0x52408880d102ae 0x2140ab4a8f94fe) (w 0x2440b94a9181ae 0x6641594a93951e 0x1fae3f58156952b 0x88400589750585))) (q (q (w 0x40c54887eb029a 0x53653f81e11526 0x5345188a690fe1 0x1d3c160414d94fe) (w 0x25d2160c11500fe 0x24416180071502 0x22c0a682c1151e 0x34453f811102ae)) (q (w 0x2f417342c18292 0x5340a481110582 0xc2433b414994fe 0x5ca0a4c149029b) (w 0x46417142c1827a 0x1fc604781568fd7 0x1a52540c36d0d09 0x1b7a547c479090e)))) (q (q (q (w 0x150c3384a938a86 0x18f62b3863c952f 0x4540a9804105c5 0x54c38882e09533) (w 0x1fce0de87f28e23 0x26ea54dc3350d81 0x12e436345fd8bfa 0x1c4654c8710953b)) (q (w 0x19e254cc0431099 0x78c5014a9f860e 0x2a860f185089407 0x5f247ac54111e9) (w 0xc1c3624aa394e6 0x2441787e0954b 0x281405d853c905f 0x110c45a80dc954f))) (q (q (w 0x2aae0ce82289553 0x8a2556c19113d1 0x5f2557c021004e 0x2ace1208ab1847a) (w 0x11ba55ac1db14ad 0xf9255bc385021a 0x1040f743e58656 0x6dc0bb8a730452)) (q (w 0x11c08f4a73837a 0x2ae61b68460823f 0x1a9a1f1c3e30659 0xd743834abb88f2) (w 0xe140054abd86ca 0x2b061958388957f 0x15a2561c37f078d 0x2a391c4b90e46))))) (q (q (q (q (w 0x1041124ac581a6 0xab405a8274958f 0x114435242758562 0x2b1e56382289593) (w 0x89a565c7a50e9d 0x2b3644f80450a4e 0x2b3e193838d0ded 0x2b460678269055d)) (q (w 0x223a3e8c07f0fa1 0x1e940ab4ad3866a 0xb8c0f088d695ab 0x11b45474ad785c2) (w 0x5ac32f4ad988e6 0x1ac3604adb82c6 0x178402f857895bb 0x29462528a5095bf))) (q (q (w 0x27ca4ddc49d1375 0x36c54a49f383b6 0x225624f8894952b 0x1d02472c4a711c9) (w 0x127c4a544a18942 0x252e25289648e83 0x281a252c4a51319 0x1c4b149658936)) (q (w 0x195e24f865692c7 0x29f220dc3090835 0x44c417498d8042 0x247e251891e905f) (w 0x20223abc3270ead 0xc144a448098612 0x281e1828a589293 0x386070800701c9)))) (q (q (q (w 0x26f2072c30d0941 0xc44252430d893a 0x12961378aa68943 0x20fa145c0090515) (w 0x22c430483f893e 0x26f6177864c90c3 0x246a421c4211085 0x6644b0491b8042)) (q (w 0x29f617e876894b3 0x23da553c47308d9 0xdfc1ad48f7800a 0xac26a8a0895c3) (w 0x19741e9869089ab 0x2c05e884695c7 0xaba572c149055e 0xd342234ae78512))) (q (q (w 0x159e2b389c695d3 0xaca4e3c0ff1385 0xd3a575c0cf04da 0x124397434f959e) (w 0x2bb60228872959f 0x2bbe06789471385 0x130a572c80d15c9 0x6640054af18a6e)) (q (w 0x29b426f4af38fce 0x251e067894694db 0x2bd600283830e5d 0x2bcc40689470f59) (w 0x2bde1c0835a928f 0x1b9a57cc0cf02ad 0xdb427d4afb8a86 0x2b4e1e98ad295fb))))))) (q (q (q (q (q (q (w 0x48257fc149055d 0x76c1124b018166 0xe961d285169607 0x2a582cac70015) (w 0xc4c33a4b07820e 0x2c2e1358a669613 0xb8206fc02901bd 0x26ba535c11b14d6)) (q (w 0x101429c49af8112 0x2c3e1218226961b 0xb9c171830112ed 0xbfc12f82dc9623) (w 0x2c5601482b09627 0x9ac4ab8027055d 0x6544bb82ae962f 0xd744294b19804e))) (q (q (w 0x2b121aec4430892 0x841584853952a 0x42c5894ac58046 0x2c6e562800a9627) (w 0xab258ec0d3055d 0xf9c5534b1f8336 0x192632485c8954f 0x191422f88f50ac5)) (q (w 0x23d638a85850c12 0x1a8a590c11b10e5 0x16144824b23866a 0x2c9606c8a2c920b) (w 0x2a8a593c2530539 0x26144504aa394e2 0x114024884c930b 0x98613082ac9653)))) (q (q (q (w 0x19e2595c0e90d29 0x3dc5954b2d819a 0x2cbe066867e9657 0x2cc635f81cf0d91) (w 0x28fa0b3c1670cb5 0x3dc3444a3f860a 0x2cbc33c4b3381da 0x28f651e859a965f)) (q (w 0x101443e835d08d9 0x2cde066829e966b 0x86c10b80331455 0x22c618288b09673) (w 0x79c2848af105cd 0x21fa578c8dd023a 0x266c20582e709fe 0x21443984b3b8236))) (q (q (w 0x54259ec4051236 0x2d060a98b3f8042 0xac228ec51d0a05 0x235c5214b439632) (w 0x2d1618586749487 0xee419a836d0ddd 0xaec4794b478776 0x2d26135853c91e7)) (q (w 0x2c3a5a5c0b50885 0x5ec42e4b4d80f2 0x4ee239813a90bb 0x8a25a7c8370ced) (w 0x1643524b518322 0x2d560fe856096a7 0x230a5abc47f0bbd 0x29c416348c385ee))))) (q (q (q (q (w 0x1c46388815096b3 0x17825adc03303a9 0x14225aec48308fe 0x2d6c10d4b5f870a) (w 0x11544544b5b842e 0x2d5e2418b569153 0x234213ac52b04e9 0x2abc58248d1833a)) (q (w 0x632582ca2d0336 0x4610b82190022 0xb824fcc4eb13f1 0xab25b0c10704ca) (w 0x2c165828a2d016a 0xfe25b1c0a904b9 0x168c0084b65815e 0x102c41840118ae6))) (q (q (w 0x2da603c815296cf 0x2dae41381e5044d 0x7945b6c083044d 0x2dc65208a6c96df) (w 0x2bc25b9c57916b9 0x2244094af1870a 0x2dde0cc822896eb 0x2b145bb4b798112)) (q (w 0x19144a7871e96ef 0x22a42bd8b5d0b0a 0x161430789d9063a 0x2df608087fa96f7) (w 0x2dee2c285cd16f5 0x22da5bfc7450e3d 0x295c0be4b8186fe 0x2e161c083c69707)))) (q (q (q (w 0x7f43174b8780e2 0x2e26079856a8c5f 0x120c288c5970a21 0xb4e169859a8b2f) (w 0x241e24d8163120d 0x2e2e29f84210819 0x8a25c6c3d30b01 0x3242b54b8f80aa)) (q (w 0x2e4e22985e09723 0x1612504c0231411 0xc1441c4b95860a 0x2e260778b889073) (w 0x3145c84b978ae6 0x2e6622a84ae9723 0x20f25cdc4790ac5 0x14c241ec305039e))) (q (q (w 0x18740ba84bb0a8e 0x19402f85768977 0x2e7653382ae8c3b 0x1424413804506b5) (w 0x2e865ab89de973f 0xf8a5d1c1db0a0d 0x13404f43e187c2 0xf8e0cd8b04809b)) (q (w 0x2332582c4b90a69 0x18a427d48cd8382 0xab25d2c4b91156 0x1442144c289051a) (w 0x1ac0724ba783fa 0x2eae30e89de9753 0x20425d6c5430d35 0x196412e4baf87de)))))) (q (q (q (q (q (w 0x250e0f089428cb3 0x19325d8c4510961 0x80c1814bb385d2 0x3f25dac2e105ce) (w 0x8a207ec5710b12 0x8a433b4bb78112 0x1540bf82151773 0x2b432c4bbb845a)) (q (w 0x2aae0448aaa8cb3 0x20da5dec2370641 0xadc2b94bbf8106 0x18403380fc9783) (w 0x2f0e044822a81fb 0x2ec42438ae31359 0x241623c8904935b 0x2ec60eb823b044d))) (q (q (w 0x19e256ecadd0d3d 0x2cbc33a4bc58576 0x2f1e0358146965f 0x2f2611f818f0451) (w 0x105c1c8806515bd 0x117c2308a1107ea 0x1c7c30183550b2a 0x11ec45585810b36)) (q (w 0x174404441781d6 0xaec3314adf8466 0x2f2e18f831d0466 0x1acc35e87410d71) (w 0x11e433547418d6e 0x1c761e9871c979b 0x2f3e24284810bc1 0x284250bca170561)))) (q (q (q (w 0xafc4614a118b2a 0x2f4e17e864897a3 0x118422e80af0ad5 0x2f5603480630766) (w 0x285a5ebc0f71201 0x285e38b859b0186 0x22c22d5c5ab03a9 0xd441fd4bd98492)) (q (w 0x164c10980e497b7 0xbc438a894905a6 0xad41584bdd81ee 0x2f7e10d832102fe) (w 0x2f8637080cd0d89 0x157c2b1839b1219 0x136122804c921b 0x91600280070241))) (q (q (w 0x1afa5f1c8c316b9 0x17c41ec4be581ee 0x168c0c645dd8bba 0xc2c5ee45f193b6) (w 0x15c42c480fa97bb 0x30c2eb40fb815e 0x162647684c08ae3 0x1b02476c3d11731)) (q (w 0xf443904b998576 0x5a44de4be7889e 0x2fa623c86ea937b 0x22521f5c3eb0bb1) (w 0x2844305489588f6 0x197a305c89502ba 0x1a820adc15b1426 0x226244ac6cb00d6))))) (q (q (q (q (w 0x58c33a4a1182ba 0x19ec5d486749427 0x19ca5f5c67d0d02 0x196a5f6c67502ba) (w 0x12cc33e8bef87a6 0x59e0b3867297e3 0x81e1ce82071241 0x1a425f9c4870ce5)) (q (w 0x1ac33e4bf5890e 0x2fe623c8bf097ef 0x2bd25fdcafb0ac5 0x844334bfd904e) (w 0x1124015884697ff 0x2fe43404c018562 0x19ec50886729807 0x3016086846a9423))) (q (q (w 0x301e36f83d30ce1 0x2a1630783d31509 0x1fa2604c343088d 0x3dc36c47e98b0a) (w 0x51c0a1806b112a 0x24ac2244b099612 0x2a0c367492b8886 0x302e23c86489507)) (q (w 0x285a606c02b0345 0x20741e34a1780b2 0x2b8e2438ae2981f 0x265a608c71f0e42) (w 0x67c3f349978102 0x3544884c138016 0x271c5be800a982b 0x2043954c17982a)))) (q (q (q (w 0x306e3078c029833 0x55a0eec1dd02f9 0x36457f4c1d8102 0x2d8617f8b6095ff) (w 0xb3a168c30505a1 0xc143a142cf860a 0x128e2518a4c8e87 0x1bfa526c16d16f9)) (q (w 0x97c4c246ff816a 0x22a624c88a8930b 0x290a59dc26f1675 0xc241624a43800e) (w 0x2b9e1468ae6858b 0xb523c5c30f0f15 0x126c2e042d5860a 0x127624e8b468937))) (q (q (w 0x293a2e0c30711e5 0xc1416944a7894e 0x17f624a85fc85a7 0x26b2460c3051181) (w 0x127c5ea4497892e 0x105e24a841691e7 0x2b3229cc4bf0a71 0xc4459b49ad8106)) (q (w 0x293e1828b268623 0x2ae224cc49911d9 0xc2c483449f893e 0x125624a890491db) (w 0x129a095c1690255 0x57420b44a78626 0x105e1e983b882bb 0xf92482c0430f69))))))))) (q (q (q (q (q (q (q (q (w 0xcac4a943e58652 0x241e3f0840f083e 0x270c01089050015 0x254e08c815302a2) (w 0x52c08c8a7b1595 0x94510414b81b2 0x2934005491b9236 0x80610081ec9443)) (q (w 0x55401f8aef1635 0x241253dc0d902a2 0x18d427849058012 0x2c8c35444f18c06) (w 0x11a4136811e9573 0x1b32566c53f08da 0xc4d346cd88a2 0x2bbe1f18676934f))) (q (q (w 0x15942b084871759 0x2c6e0418af48acb 0x2a591c8ad0d1d 0x1fc5654b279632) (w 0x9a41588af30332 0x2cde06c8aff0292 0x11a2484c32f1211 0x112c48c4b47880a)) (q (w 0x2b343e5854a9233 0x73c16a4acd880a 0x2df61ea877485ab 0x12e4061892f0999) (w 0x19d434386851132 0x134a44cc44b0ce6 0xf9c197853510b6 0x2c7242dc443088e)))) (q (q (q (w 0x63c563492f84d2 0x2c761368b1c975b 0x2ca411388731531 0x2664136892c9533) (w 0x34c3d0492d8812 0xc542e486868f43 0x13044c2884297ab 0x225e1358897183f)) (q (w 0x3086135886310cd 0x59a611c16d1385 0x271e4e3815500f2 0x30960a68b371689) (w 0x309e13480d310c9 0x2d5c46189df0c99 0x27da614c71f16ba 0x24cc5cd4c2b86fe))) (q (q (w 0xbc436a493388f2 0x2e6e2a88543063a 0x30b615980bd12c1 0x1d12431c86312e9) (w 0x1b40ab4c2f966e 0x1a040ae86869863 0x20220aec6750ce6 0xc7a404c1c505d2)) (q (w 0x11cc30945af8b5e 0x184e238846f07ce 0x19fa619c37f03d1 0x30d622584510886) (w 0x19d2424c81f1092 0x1a02508c0c31422 0x30c33a867b1122 0x30e60f28b5e986f))))) (q (q (q (q (w 0x30ee06189010ce9 0x30f60f1826905cd 0x40461fc1690ce5 0x271a621ca131883) (w 0x310c0ac800b0166 0x310e3cb800a938f 0x1d3a327c64f0945 0x33c3d64c4580fe)) (q (w 0x1c7c48c845e988f 0xb1a624c7150c12 0xacc05f818f051e 0x34c1368409163a) (w 0x24040618c48851f 0x17e419787c2963b 0x12c41ef860f0792 0x55c061874502e6))) (q (q (w 0x1d023e1c08102a6 0x1f5c35a84b10f1e 0x1d041848b7e8e83 0x2d340b947418f86) (w 0x1cda3e1c1e10f2e 0xf34348830d0102 0x1c5439086570bfe 0x1a4c34d830908a2)) (q (w 0x1a0423d868b0d2e 0x1a4e3e188970e82 0x1af435a84790bf9 0x1a1c186867e8bfb) (w 0x1e141e683c9065e 0x17f418486530e42 0x2040ab80c30e8a 0xcd41b689fc8bfb)))) (q (q (q (w 0x1aec35a86b30cc2 0x198618486b90fae 0x8f434dcb1302f9 0x17f43e88049177e) (w 0x225c34980810e5e 0x198633088ae8bfb 0x1f4458988371561 0x17f433081e100fe)) (q (w 0x17f63498745149a 0x26ec3e683350dbd 0x19fc2fc8435086e 0x55c60180c30c1e) (w 0x130c2fe882717fa 0x225c3498745149a 0xc2432a82c48bfb 0x19d42fe8680858b))) (q (q (w 0xca420e8ae88bfb 0x30843cc86618822 0x1d3c62280d90102 0x17f62fe86750012) (w 0x2712349ca8f0e3d 0x194429883f50736 0x2fec57d82f709e2 0x191432986371156)) (q (w 0x23a21fac6e70b0a 0x13c62fe87450616 0x17f418588ad0d29 0x1ace27886e108a2) (w 0x14bc27180b11389 0x11fc2a185530a62 0x18dc314893113b2 0x22ac38f85cd0c76)))))) (q (q (q (q (q (w 0x1bac2c284b90ca6 0xc2c37482c9052a 0x191a35ac6e108a2 0x251428582e90a86) (w 0x1acc35a81e70a06 0x130c27886ed0616 0x19da278c5fd112e 0x19ca0aec69d02ba)) (q (w 0xc2c5478b1d01d6 0x2622323c4f10bfa 0x2ecc17146b38092 0xd9c39184fb0422) (w 0x18a41e483c7065e 0x285a35ac4b91156 0x1ae611982c5056a 0x1cde09f869d11d1))) (q (q (w 0x19f41ef86b30d69 0x1c5c253865b00aa 0x187c25c885b0186 0x1ae422586530c6e) (w 0x16042a1890c8d6b 0x161432286b517d2 0x1a1c341845508a6 0x4fc34e86770e6e)) (q (w 0x2c3a35ac4f10bfa 0x2efc558406f80de 0x63c55846b98fa6 0x1c5c02a822b044e) (w 0x1ae41a647378186 0x110c22384110652 0xc2c457844b0e6e 0x2c4c27885fd0012)))) (q (q (q (w 0x13c632386b503c2 0x23b435ac5510929 0x191c4a282e911d2 0x79c28e82270d3a) (w 0x4fc27884c3104e 0x2f4a278c8970bfa 0x1a022fec695151e 0x9a443144f189e2)) (q (w 0x1b9425c83f48c8f 0x114422984550dc6 0x1ae6547871f0b02 0x160239bcc270015) (w 0x1b9423c84b907ea 0x114c22a86e30dce 0xa541fac8e908a2 0x1f0e1f78b048e83))) (q (q (w 0x1cdc3a0c2c90e81 0x16023e6c4f1029a 0x2bec42dc479121a 0x23a4228845308aa) (w 0x1f3427785850c8a 0x1f362788737029a 0x2a4c54b83d30939 0x1e45ea863d15f6)) (q (w 0x1eb42f5879100aa 0x15b4307861102ae 0x11e418586750962 0x13c41858675185e) (w 0x30bc5a2449d8f9a 0x21743f7817c8adb 0x34c4ba892f031e 0x1f34278849d0016))))) (q (q (q (q (w 0x184661e800a893b 0x13c4308849d0e81 0xba43f147418f9a 0x24bc15a8655063a) (w 0x184424e87410016 0x307a24ec4f10f9a 0x1d0613582e703c6 0x19fc2a084511265)) (q (w 0x308439b800b1486 0x9ac17082e90e82 0x30a224ec4f1093a 0x27642a982bf09c6) (w 0x194c38085431102 0x1a02278c5850b9a 0x36461b449d893a 0x211a431c63f0f9b))) (q (q (w 0x164c43146618cc2 0x2ef2423c0090e2a 0x27bc2824863857e 0x7941c18083078e) (w 0x1a1c1788c0a8a0b 0x24c624e8a7f0cf6 0x23a24a2c2330e85 0x19fc22889898d62)) (q (w 0x27be24e8988938b 0x277c3268bd10641 0x221c1b585e10bbe 0x1b4c2c285cd13b2) (w 0x281a1b5c45508a6 0x1a124fec685039e 0x2ba633e8a17907e 0xf9c12489fd06d5)))) (q (q (q (w 0x27143e68c3510ca 0x1ac433b87150b26 0x23a21b5c9ef093a 0x27be22889c5860a) (w 0x221c574836713a5 0xf343e68c3507ce 0xc1438a85810b26 0x27bc33f89c508f2)) (q (w 0xdae24e836b0cf6 0x177c2a889df0641 0x221c2c08391121a 0x19142e6847913b2) (w 0x27be22a84530b0a 0x1b343e68c3507ce 0x13bc38a859311d2 0x281a4fec6b10cee))) (q (q (w 0x92429b8509038a 0xf9c443836710ca 0x1c542c987cd186a 0x27f447484510cfe) (w 0x127449886b106d6 0x274c28f850686d7 0x147e0f2838316de 0x2eb24e9c305115d)) (q (w 0x14745b549fd8482 0x11e458e4b0583ca 0x19fc622867501ee 0x19ec18289d308a2) (w 0x196a1b5c49d06d6 0x14fa4a2c685128a 0x274e005826d0c82 0x30d2589c45111d1))))))) (q (q (q (q (q (q (w 0x262400580d30c82 0x1ac41b58b130cfe 0xc5431e4989893a 0x150c23c8933062b) (w 0x18f647483050daa 0x216e2c2864510b5 0x127624e89c50cf5 0x1272147c28f0015)) (q (w 0x24c4147867f08a2 0x892147c36b1312 0x1a021b5c241031e 0x11545d0428f851e) (w 0x13c44a489d90c92 0xc142c285cd05e2 0x30a42f98bda893b 0x11fc4ec823113be))) (q (q (w 0x1144390871f1292 0x1c542ff85850b9a 0xd442684931860a 0x12400487b489a3) (w 0x27163f587e31313 0x2c1bf808f0ef5 0x18441c287b48ef7 0x287c1154b6b987a)) (q (w 0x1ed402180490f52 0x6dc1634b6f8012 0x9a456882b30fde 0x11bc1c5832b081e) (w 0x2dbc40687ad08da 0xe2e09b8172836f 0x20340ab8079036e 0x254c4e2814d16de)))) (q (q (q (w 0x6de147830b0cea 0x30a2207cb7b1525 0x1c84207855306ae 0x1934118822f0c76) (w 0x16142e6831d057a 0xe0402482e305d2 0x11bc321800b12a7 0x19dc38f847308da)) (q (w 0x20d44bb82e696df 0x2dfe021804913fa 0x268a5d6c0090f6a 0x268e2a9856109c2) (w 0x2c27c82691081 0x268c2a1855b0de6 0x18ec3228629045a 0x1614455864d079a))) (q (q (w 0x11bc1b3871f0e42 0x2106147875d05d2 0x2eb442084730e3d 0x6de14781b716de) (w 0x11b423789290ef5 0x159c239868b1272 0x27142a182e9126a 0x159e184869d0d7a)) (q (w 0x1dee3f1898905c5 0x11bc4d1837f081d 0x1914116822f0462 0x193423983cd0c76) (w 0x19dc38f87210b0a 0x2dac2b3877b05d2 0x30940dbc28f036e 0x11cc4a9846e881f))))) (q (q (q (q (w 0xa3c39b86770e3e 0x5f22b3c40f036e 0x150c49a4841906a 0x101c5bf800a9253) (w 0x1c7c239846d08de 0x6dc147840f0ace 0x158c5d0864c836f 0x1dec57d89d905d2)) (q (w 0x19142e6845508a2 0x2044343440f8b0a 0x124124847107ce 0x194c31b82e305c2) (w 0x2dec36f4567851e 0x12417382490a66 0x11b423783e70f66 0x18dc322856308e6))) (q (q (w 0x8c42a885850ca6 0xba4326831d045e 0x103c61387370ace 0x53433b85850b9a) (w 0x25ca207c1b7051e 0x192425c847311fa 0x1b8c3738afb0dca 0x16043248c068acf)) (q (w 0x20c021846f08e6 0xb9c037825f1082 0x1e8400589fd03c2 0x1d74174856d0ace) (w 0x1144225828f081e 0x78c5af41b7836e 0x130c0db840f0c22 0x127434341b7851e)))) (q (q (q (w 0x6dc33b867b0d06 0x25b44ec8ba0881f 0x28e4369449d8da2 0x158c17886d10daa) (w 0x11bc1f384731736 0x161432285cd08e2 0x11c22b3c6530c6e 0x114433f87a1157e)) (q (w 0xc5449446df8896 0x2d5432643158a86 0xd5c5ae88c30af6 0x191415e82bf0aa6) (w 0x1c7c39088810c76 0x29fc371c5430b0a 0x5fc2688b568ef7 0x7140e5822502ea))) (q (q (w 0x156c2a7836709f2 0xc744d1846f057e 0x18a423983cd13b2 0x173431d86450c3e) (w 0x22ac38f8721045a 0xbc44a485850ca6 0x1dec36a86f10de6 0xf4c33241cb94fe)) (q (w 0x308c33f8335114a 0xdfc0058ae50d96 0x11bc3478367070a 0x19d418a8473090e) (w 0xc1418586d10daa 0xc543718686862b 0x2f446341cb8396 0x6dc0e5840e862b)))))) (q (q (q (q (q (w 0x16c20b41cb851e 0x252435086cb0cca 0xe045878227045a 0x13461b380430092) (w 0x2d142618b050acd 0x1c542f784d1188a 0x1e840058c45168a 0x72c228867f0896)) (q (w 0x6de14781b7081e 0x25ca0e5c6410c7d 0x1a1444c84b90a9a 0x164c33d86830d0e) (w 0x103e329861f0e2a 0x127227cc8970015 0x1b2a24ec67f066a 0xd4424e87b31262))) (q (q (w 0x1c842e685ff0862 0x11642c287150e3e 0x1ac433b867f08a2 0x19940618ad28a9b) (w 0xe0403787a70d96 0x1b440058b450092 0x1e9c268454f860a 0x17fc21a80c30016)) (q (w 0x19fc2a787150bde 0x19fc228854d09f2 0xf9c205840509f2 0x6dc295846d08de) (w 0x239c5a444d1851e 0x9ac27c82e10816 0x1304244854a89f3 0x110c36f80d91422)))) (q (q (q (w 0x11442c9867f080a 0x13e438f87150896 0x1344239828f036e 0x14f421487528a9b) (w 0x29fa2a7c26d11f2 0x13442a6828f09f2 0x20741e241b7836e 0x41c34e8692851f)) (q (w 0x1ae21e2c00b0222 0x1dc437086e70612 0x1cdc1e284510fae 0xf1616481b7052a) (w 0x572268c5fd0dd9 0x6dc1e281150216 0x30d43e6867e82bb 0x13c437643c588a2))) (q (q (w 0x72a278c8e90dd2 0x11441e2867f0f9a 0x19dc38a859309e2 0x19d20aec15d0d62) (w 0x2a3c258876512ca 0x6dc08a810b0397 0x2c0888b4489e3 0x1bb43b685fc89f3)) (q (w 0xfd616484f907ea 0x2c08881070395 0x1daa0e5c1b709e2 0x1a0434386730616) (w 0x42c439822d0cea 0x6dc0048045022a 0x207c22144f182ba 0x6dc14a84f107ea))))) (q (q (q (q (w 0x13421fac1cb0896 0x19d42b68a8f163a 0x104c00581150216 0x39c0e583f50176) (w 0x1a020e5c15d036e 0x13460e583f58c7a 0x19843e6858d1835 0x114433f89ad09e3)) (q (w 0x24022806f09a2 0x5760e5815d036e 0x6dc0ae884909a1 0x73c456869882bb) (w 0x72e59182f105a6 0x1c8460883cd113d 0x2d140e5867700de 0x39c0228117021a))) (q (q (w 0x13463de8b448397 0x7cc3a685431345 0xc7413c822d035a 0xbc4458864d05a6) (w 0x173431d8645079a 0x4242c28b230e42 0x72c268800b014a 0x15364c880e7052a)) (q (w 0x30ec61a83e7081d 0x2d14228867f01ce 0x1e840058117021a 0x153422584510cfe) (w 0x5760db815d1322 0x142422483c3044d 0x280c05980bb0a3a 0x208c39b800b03c6)))) (q (q (q (w 0x2c0838692881f 0x216a2a6c4c31046 0x114c22a86e115f6 0x103c27c854d08a2) (w 0x130c0ae882309de 0x6dc411896f036e 0xfd4207c15d0986 0x13e6474868087eb)) (q (w 0x2d1428280d90cc1 0x211c00484c30d62 0x103c1fa84510cfe 0x1414278454d82ba) (w 0x114433f854d00de 0x6dc004804507ea 0x13c6207815d0986 0xfd22a6c1f30e99))) (q (q (w 0xfd60db84f11092 0x9e415f85110ac9 0x1934458831d03e6 0x19141cc82f105a6) (w 0x1c7c3908b230b9a 0x2c08484ef0b0a 0x130c41184d101ce 0x19fc3d0800a8213)) (q (w 0x208c084844b08a2 0x6dc0ae840f07ea 0xfc39741098986 0x18cc421415d808e) (w 0x228405d800b008a 0x4240db826b10fe 0xb5434c43f58982 0x1ac427c42d59506)))))))) (q (q (q (q (q (q (q (w 0x13c633f8451081f 0x114037815d1181 0x22bc5a2800b0202 0x2e40598b9c89f3) (w 0x19fc22884f109f2 0x130408481b70d02 0x92416a44f987ea 0x3644e988650202)) (q (w 0xb5633b84c101ce 0x2faa207c3f5081d 0xb540928755113e 0xffc624844708f6) (w 0x166c2ca83c50f9a 0x1ac427c81b701ce 0xfd433b81090d02 0x274a092c40f0896))) (q (q (w 0x130408481250012 0x5f41318afe824b 0x11e462442d5968a 0x103c4a486ce881f) (w 0xb542cd85950f9a 0x27f41138a65045a 0x39c005803f008a 0x42409284f9036e)) (q (w 0x2ec29f412587ea 0x6dc09282d58172 0x6da092c4c10212 0x2a1fac125131e) (w 0xfd433f84510396 0x2b320e5c1b7024a 0x1dfc43f800b021a 0x49416a81cb080a)))) (q (q (q (w 0x4960db81090982 0xc0c0bc8a71117d 0x114085879b0fb2 0x72e135800b008e) (w 0x42409281b709e2 0x103e393871a87eb 0x2cc32386b1186a 0x2e405d853d0a82)) (q (w 0xfd608481b707ea 0x2192278cc270395 0x16541e287cd0a6e 0x1a0447488230b36) (w 0xfd427886b10016 0x24b40db8109024a 0x27421e2c10907ea 0xfd6023803f008a))) (q (q (w 0x14a428383bf0711 0x8f428a81db044e 0xca4195817d09da 0x14f41488753031e) (w 0x2cc05d82af0566 0xf141fa800b0172 0x76e0848125036e 0x11a45f3849d1299)) (q (w 0x1e142ea847317ea 0x1144329859b0e3e 0x2b0a1e2caf50cfe 0xca421288b90a36) (w 0xf1420284690926 0x11408685070a26 0x19dc0058047007e 0x4940db81cb0d62))))) (q (q (q (q (w 0x103a0e5c1db0212 0x134429e8c350a82 0x2405c80b30176 0x76c08481b70396) (w 0x1c2c1e685288397 0x5f4276823d0a2a 0xa443a9818f0652 0xacc61a8541056a)) (q (w 0x2cc05d853d055e 0x72c1fa800b0172 0x4260db8109024a 0x1fec092c16b0cb5) (w 0x127c35141b782b2 0x72e3538abb0d56 0x5644e181b70015 0x21920dbc1091426))) (q (q (w 0x3104406800b0172 0x42450981b70212 0x76e3e5848c8173 0x284a1e2c07d161d) (w 0x2e408481b7138e 0x1fac020874e8173 0xfcc1f54109938a 0xfae1ef8b86836f)) (q (w 0x103e1bf897910e9 0x130a24ec2ef0ce5 0xdfc41281e9068e 0x2c2c58b44d1800a) (w 0x13e60cc8b7489e3 0x21622adc02b088d 0x104600384d90822 0x307226cc0071235)))) (q (q (q (w 0x7841734565822e 0x15b611586768acf 0x1ed22fec0430791 0x11a2319c009023a) (w 0x89c33b437d86fa 0x18fe0698a268c7b 0x2222320c4071061 0x4543ce437d86fa)) (q (w 0x2042323cacb04d6 0x78c33b469387ce 0x18ce1c086328d73 0x267236fc0d71221) (w 0x102c39f46e381a2 0x1bb608b89368dcf 0x26c050820b00a5 0x26e51a877880a7))) (q (q (w 0x1ce2050c2f10cf5 0x21c0ab420b83c2 0x1bce3e486768de3 0xe1a385c7ed02a1) (w 0x8422343878746 0x20fc3554727804a 0xd3239bc6a70d46 0x3643a784470e4e)) (q (w 0x1d5618289688e9b 0x23ba3b5c1630d4d 0x8f433b477983f6 0xc145ec88f48ef7) (w 0x7ec4a4479d83f6 0xc9c194848c8f43 0x17454284b28f67 0x1d523dac1fb07a6)))))) (q (q (q (q (q (w 0x7ec1828bc50caa 0x1954534874e8cab 0x29a40aa47bd825e 0x123c3de865501b2) (w 0xc145bd46558dc6 0x1d523dec1fb05e2 0x8bc3de47cd978a 0x195433b87a10462)) (q (w 0x56438546558cfa 0x39c3ce86808e17 0x19540928a4d0e16 0x1956247847305e2) (w 0x11cc33a80f70f39 0x253a385c65505e2 0x22ac38f88ed0f22 0x6242d8479d83f6))) (q (q (w 0xeac0ed45b183f6 0x1e720edc8df097e 0x1c2c353876b05e2 0x195632a830508e6) (w 0xd361a6812f1415 0x185a385c3e7142d 0xd342234617816a 0x2e521a6c0d90e9a)) (q (w 0x2a5433b474d83f6 0x10943d984568f7b 0x8a232ac6550faf 0xaf42b947fb8486) (w 0x2126358883e908f 0x216e450826b1179 0x308243ac6550cf5 0xf8a2adc8670ab6)))) (q (q (q (w 0x2a444c22d056a 0x62433148978c8e 0x1fc02548998cda 0x78433d404b8016) (w 0x12e025800b114b 0x19dc332836d0f69 0x55a3dac6cb0da6 0x92415d80410ae2)) (q (w 0xb8433c86af0016 0x12c3da889705c6 0x1a040fd86e312b6 0x1954239816d0fae) (w 0x4bc09b8159070e 0x298a025c48f026a 0x2d2c554413584ce 0x15c6557893c870f))) (q (q (w 0x19ec371c9431381 0x19540b882430ae2 0x12c247812f026e 0x22be0fd85808ae3) (w 0x9ac1c3870b0cf9 0x1954239867b05c2 0x1a74247812f026e 0x1f5c34085710096)) (q (w 0xc402b80fa8097 0x18041dc845d093e 0xf4c259860f0bd6 0x127a02bc1fb06da) (w 0x18241e783f901e2 0x160441f845308aa 0x3ee0fd88e912ca 0x40c5188b411885))))) (q (q (q (q (w 0x114c22a8b7c825f 0x160417b82fb046e 0x199c3ce85c111d2 0x8de0fd86a30d82) (w 0x15e35580570cbd 0x15c38e80fb0cdd 0x15e3ca842b046e 0x3ee171813505c1)) (q (w 0x49c295847300ad 0x123c0258875025e 0x78455141358caa 0x255c069800b10ba) (w 0x9ac0cd8a950566 0x2d9209ac875026a 0x72e39b81cb08a6 0x14f211bc19d13d1))) (q (q (w 0x2b1c16b800b0812 0x239c0be8193141a 0x1dc4371830105fe 0x4d41c3c243046e) (w 0x2b6a09ac48f10ea 0x21d40978135070e 0x19aa09ac48f0096 0x7ec36c8473171a)) (q (w 0x4bc3b58b45070e 0x123c32a81350d9e 0x11cc3da41358096 0xb9c12485d6870f) (w 0x19e435782bb11e2 0x2d0444b80c30602 0x28c40a981510e22 0x2fe22b8c1fb0206)))) (q (q (q (w 0x1a740fd85850c1e 0x123c32a83870ae2 0x1fe21c3c1350096 0x2d0452685718e96) (w 0x180c0e545eb8206 0xf3c1e8871f1156 0x11020e5c1fb115e 0xdb441f83bd07ce)) (q (w 0x114c1fc444183f6 0x3c422089ef07f3 0x17b42c980c3028a 0x129c2258355079e) (w 0x1c7c2c085690e2a 0x7ec035852b0856 0x19f40e584730cee 0x17ac34e852b0856))) (q (q (w 0x4d443a804b070e 0x219a0e5c473091e 0x2c1a1c3c19f01b6 0x110639a897b008a) (w 0x1e442e682830ee9 0x8bc2298455079e 0x160445585850462 0xc2436285c10e3e)) (q (w 0x1e74353428383f6 0x11043fc82e90c8e 0xa0c13583870eda 0x1b6435b83090d9e) (w 0x123c32a84730396 0x17ac09241cb826a 0x123c02581350396 0x72c32a867b1426))))))) (q (q (q (q (q (q (w 0x2d14225834c8097 0xdb441f89ff0e7a 0x7ec23986cb0da6 0x2141208b50826b) (w 0x4bc09b86e301f6 0x91c556412f8206 0x1b8c07d805704ce 0x39c174874105c2)) (q (w 0x1a8c5a28b1d0f3a 0x285c0fd81270a56 0x123c3d98135025e 0x1f2c2a583e70caa) (w 0x15e239804b0982 0x49e3a084f10edd 0x4bc093879500ad 0x1ecc204848f026a))) (q (q (w 0x1f2c32a854b07ce 0x1cda02bc04b0982 0x4bc093879502c6 0x195423980570cf6) (w 0x152c20483e7091e 0x15e02584c10f96 0x49e36588490da5 0x130442d86af15d1)) (q (w 0x49c260854b07ce 0x11cc2a583e700ae 0x12c26087cb0caa 0x2c1c371404b8d02) (w 0xd243a340579286 0xd240ce84de824f 0x4d608189cc825f 0x29820e5c1031521)))) (q (q (q (w 0x91e18e822d05d2 0xa0e1d583a30f55 0xd3620f84251171 0x1ecc0ed8283091a) (w 0x2b6a141c8750096 0xc6c18e822d013e 0x4d41748137178a 0x2c073872705c2)) (q (w 0xf9c204853708be 0x22ac30184731172 0x115c0fd85850b9a 0x141c28081e7069a) (w 0xea41d583ad0746 0x21d4247834d091a 0x76c14186af0f66 0x115c2ad409f8096))) (q (q (w 0xe8c28381e710f6 0x1ecc1a6848d0756 0xa0c04f804b03b6 0x194a025c68110ea) (w 0x91c190409f83f6 0x76e0fd8584826b 0x1cd2123c1fb1105 0xaca141c97b008a)) (q (w 0x9243fa434d90a6 0x66c51682b3056a 0x50e0fd8142870f 0x10c20a3c1fb028d) (w 0x7ec25a43a383f6 0x10c60fd84b0875b 0x11820a2c1fb0289 0x7ec22f444183f6))))) (q (q (q (q (w 0x11760fd845c88bf 0x12ba230c1fb0965 0x7ec21b448f83f6 0x10e60fd8438886f) (w 0x118a21ac1fb0869 0x7ec219446383f6 0xee60fd83b88867 0xeda1ddc1fb0775)) (q (w 0x7ec1de43b783f6 0x12be0fd8716877b 0x1c7a258c1fb0df5 0x7ec44044b383f6) (w 0x14de0fd85d6896b 0x166a2adc1fb0e35 0x7ec455458183f6 0x166e0fd87148b0b))) (q (q (w 0xfea2b4c1fb0ad1 0x7ec48043fb83f6 0x17ae0fd89248baf 0x18aa329c1fb12bd) (w 0x7ec19c462b83f6 0x19560fd87208673 0x1c8a34ec1fb140d 0x7ec4b946af83f6)) (q (w 0x1b8e0fd88d88d6f 0x1922328c1fb0ca1 0x7ec458464983f6 0x17060fd85c08df7) (w 0x1932385c1fb1079 0x7ec5d2464d83f6 0x1c560fd8a3c8e23 0x4aa38bc1fb0f15)))) (q (q (q (w 0x7ec169412b83f6 0x1c6e0fd8bf085a7 0x2f7238ec1fb1379 0x7ec20b471f83f6) (w 0x1c860fd8c02882f 0x2c22391c1fb0fd1 0x7ec456473783f6 0x1d060fd89288e7b)) (q (w 0xb1205cc1fb0171 0x7ec49942c583f6 0x1dbe0fd8bd68edb 0x184a3c5c1fb178d) (w 0x7ec4ff461383f6 0x1e562ff843683f7 0x2c523d5c3350d05 0x1e1c21c47b38056))) (q (q (w 0x1ed601181a48f0f 0x1f5e21c83ef0d01 0x89a311c6230bfe 0x19a23f4c2251412) (w 0x16c0a347f596a6 0x136601084d8907b 0x1862424c9090775 0x36c4e748539206)) (q (w 0xf3c23b846090b7 0x22060878b1090eb 0x1634441c60f0759 0x106405785d8912f) (w 0x85e0d582168bb3 0xdc00a81ab1455 0x51410d8219014e 0x9fc2ca85b3028e)))))) (q (q (q (q (q (w 0x22b6203889a9157 0x22c6081816d02a1 0xc7a008c2170021 0x85e2ea83211156) (w 0x22ae2ea85b317bd 0x5d415b82eb0635 0x61c0e381cd0aee 0x16cc10d82190302)) (q (w 0x10da0c0c3070baa 0x16542c04187865e 0x22ce08a88b2838f 0x11ba45cc00915d9) (w 0x186c43248bd8232 0x21961f38b488c37 0x1eda3efc7df0795 0x22fe15882af0332))) (q (q (w 0x5f2111ca1d0445 0x23060f08835106e 0x1242463c19b09bd 0x21ac4bd82af0406) (w 0xac2248c26b10ce 0x35c0888b170296 0x23661f782468297 0x118a46fc5ff0619)) (q (w 0x90433b48ef87de 0x23f64f9817c91eb 0x7bc0028083159d 0x89433b41eb83d6) (w 0x21ce439867683df 0x19da480c7590ced 0x76c4a049039566 0x244602c81449213)))) (q (q (q (w 0x2e1248dc3ef0871 0x76c2e649258102 0xc42496c31d1253 0x78c09a49318f06) (w 0x24d62ff84389267 0x203249bca3b0b09 0xdfc2384939822a 0x250e23c84309283)) (q (w 0x8924a4c8330ad1 0x9ca3dac2270f6a 0x2a42ba494d817a 0x253e0ce8bc28aeb) (w 0x118a0d7c1af121d 0x1b0436483ef06da 0xe441b8490f8d8a 0xa0401388d692a7))) (q (q (w 0x121c457495f8e62 0x594177864c92d3 0x1e563ca859a82cb 0x150c328496d866a) (w 0x25e644983a292e7 0x12f625e818b09a5 0x47e234811f08d9 0x1f22234c9751055)) (q (w 0x2d142c249899482 0x13ee4a484fa931f 0x206e45981e71035 0x1d524a4c2411419) (w 0x5124c8ca4f0f06 0xadc15c82ed172e 0x242432685950192 0x15ca4cec581095e))))) (q (q (q (q (w 0x5045c882d105d6 0x14dc5c48bc09347 0x160c12589a30bae 0xae403080670b02) (w 0xc7c190899d05da 0x2e7a033c1db0b9a 0xe841d3424b86fe 0x46c32187e0874f)) (q (w 0x6d4398499d8012 0x21a24d1c1e3044e 0x79c52f486992ee 0x270603583bc937b) (w 0x128248ac3671229 0x11c24e1c0cd0f0e 0x89240ac46f102a 0x271612f836b1562))) (q (q (w 0x10d24e3c603131d 0x27c3c284b3154e 0x246e19a891a939b 0x81604e820503d9) (w 0x273e04081e10455 0x22ba4e8c3090b35 0x42c54749d388f6 0x71c072410b823a)) (q (w 0x1dbe182876e81cb 0x2e2c21087530629 0x21fe13588a110fe 0x22c3b080b302a9) (w 0x27be0cb897493d3 0x1f224f9c2db0565 0x3644068b1b03ca 0x1ebc3c649fd8116)))) (q (q (q (w 0x20dc34d81728f5f 0x1f440f08761047a 0x22c54f880d022a 0xc1433d814d0cea) (w 0x5544148a7e8d37 0x19d4045869b0f5a 0x1f240ae469b829a 0x25c114415d808a)) (q (w 0x20a63e4819b0d66 0x20a439780491699 0x364406815d0ec2 0x227a414c08b01aa) (w 0x19ea41bc8b9012e 0x22e6182819915aa 0x48a4ffca790015 0x8ac4f981eb06fe))) (q (q (w 0x1eb445c89ff000e 0x22e44ff83450116 0x1eba091c08b0f5a 0x21544fd8123148a) (w 0x20dc0b6823b012e 0x20a43d6808b02aa 0x25c45c8228812f 0x19d4045869b1052)) (q (w 0x25e33e8a9f029a 0x2d12091c19b0ced 0xf2204bc097027e 0x234a11dc3cb0742) (w 0x1bea0d1c1a3181a 0xe8a1d0c5d70e76 0x17f4147469b87ce 0xd0c47083ff103a)))))))))) (q (q (q (q (q (q (w 0x1d144cc800b0172 0x494447473b8896 0x135c33f88670186 0xf2c4278421065e) (w 0x1241e683df103a 0x1ebe13586b30082 0x135c43380c311a9 0xf2c210867f065e)) (q (w 0xfc1e6881d109e 0xb9c44f810b008e 0x212a085c26b0f5e 0xacc1578b49032e) (w 0x2c13580b30176 0xad450987808f5f 0x1e3462389571486 0x25ec174826b0336))) (q (q (w 0x2cec25f887e8f03 0x9ac21587810ff2 0x102406984488857 0x10ac33f47818686) (w 0x42c00587af0f02 0x1f6a085c0b90e76 0x219c26e80210a42 0x20821a3c19f068e)) (q (w 0x5640028adb101a 0x10ac60a8a128857 0xa4433473b82b2 0x214c39a47af8056) (w 0xf3427f8821875a 0x843a283c90796 0x1ebc58b82b501b6 0x13fc22888209053)))) (q (q (q (w 0x1cb41e583cd0cfe 0x6540cc80230346 0x9ac39d88290566 0xd1c2608b17056a) (w 0x19f408587af09e2 0x24a418d410b812e 0x68e0118bfe832b 0x2c8218dc6ff0015)) (q (w 0x1144218434785b2 0x21406a815689e3 0x55a414c1191043 0x2452148378dfe) (w 0x21560ef8a5690a7 0x1e2a447c007184d 0x3fc61143138626 0x18fe003863e8f17))) (q (q (w 0xdf218dc2830635 0x14323437d8f8a 0x18c618286308c8f 0x1c723e2c7a51689) (w 0x4fc39b471d860a 0x59618281648e6f 0x16ba0aec03f02b9 0x45408445af8612)) (q (w 0x22e608a88c08213 0x206a460c3091795 0xc141c3481b8012 0x85e1858216870f) (w 0x89a455c3091155 0xc3c2d848d383c6 0x52e0a58a7a8b63 0x24120aec00502b9))))) (q (q (q (q (w 0x2454c48d5823a 0x22e603f88b8920b 0x512185c30b0f39 0x1bf602c82330dfa) (w 0x2d423cec20d0a2d 0x1e4c33b49298112 0x27ee06184349333 0x1a7a2b3c11d0acd)) (q (w 0x8bc0d749ff8576 0xc743b384f0940f 0x1f063e086768ecf 0xc423c1c7830ea1) (w 0x8b45c74a099776 0xdf61be800a9417 0xe8a179c2f31449 0x2a0423147ab8f56))) (q (q (w 0x1174073813a941b 0x63c33b413b88c6 0x28464b68682831f 0x196a50bc9690ce5) (w 0x2b8c2594a1d8466 0x294c2304a258caa 0x28ae00a8a46944f 0x1b2a51acbb10ced)) (q (w 0x28e635186d901ee 0x14fe204826f0a7d 0x2320dac1b51189 0x512462c0070012) (w 0xf4c45741c7838e 0x9e432c416182c2 0x19665a2864c84f3 0x1d5251dc2bb0d7d)))) (q (q (q (w 0x225c0a24a3d8576 0x290e23c86d8912f 0x3052523c3350745 0x20642384a4f82da) (w 0x9040e1481988de 0x3343544a538326 0x207c2364a578d8e 0x101445a83850886)) (q (w 0x2a6c52b481f968e 0x2ae421a83a314a2 0xf445ae48b58746 0x19d2528c431075a) (w 0x295e15a82af01b2 0x215a094c3550251 0xcee19d881d0bfa 0x2d121aac0050fbd))) (q (q (w 0x1de424f45fd8292 0x3ac599868e893f 0x1a423bccb2b0d9e 0x2394331485785de) (w 0x166c06685930d82 0x73c16948e58bae 0x29865f286c494bf 0x1372531c7af0695)) (q (w 0x29960cb89570382 0x2f3a53cc1290861 0x1c36230870d089e 0x13d253dc0071511) (w 0x133a1cdc3910736 0x1e320d9c1b30356 0xb52540c26d0166 0x279c4714a83897e)))))) (q (q (q (q (q (w 0x1b42471c3ff0842 0x1b224f3c6d30972 0x114432a4a85953a 0x1ce401583549513) (w 0x30721aac08b0456 0x17bc1de4a95913e 0x2a6e04486769533 0x25c254ec74b0501)) (q (w 0x2b6a1c8c0390722 0x25c60ac81671146 0x27c64f88abd0659 0x228a553c7470ced) (w 0x1bc2451c105167e 0x2243994aa981aa 0x43c0ad89088e67 0x8b415a87f70fde))) (q (q (w 0x1c443424ab18452 0xa41e583670d06 0x71404b825f0556 0x13144d880891786) (w 0x6641d8810b0e66 0x2ae4120817c9573 0x2241148bc303ae 0x25c55886870332)) (q (w 0x42c04481991052 0x17941b848298762 0x1a5a0ffc39503fe 0x13dc25c801105f2) (w 0x1c5401a81ab03fe 0x20cc2c085b30432 0x6ae13f80970ad2 0xdc433683970125)))) (q (q (q (w 0x17a40d981b112a6 0x14d41f985790ffe 0x13cc0e882df0492 0x15a431081ab038a) (w 0x242413f85850c6a 0x24e04b864d05d2 0x19c40d5c059042d 0x160404981b18d5a)) (q (w 0x26aa049c15b012e 0x7143ff82df07e6 0x188425c87110366 0x6ce2c286350ad2) (w 0x16040d981ab0d51 0x1934174890904fe 0x7fc0d9866c83ff 0x9fc33f85810362))) (q (q (w 0x24c32682e91212 0x43c08c867f02b6 0x6c2049c09708b2 0x7c43fa80110366) (w 0xb8c0e281ed0432 0x2424326827f05d2 0x16042d98677052a 0x2064554836715b6)) (q (w 0x161c00682950126 0x19dc26289b113a2 0xec408580971052 0x51402f88ba8023) (w 0x197432f870d0bae 0x43c08c83cd02b6 0x25c40c88b701ce 0x24e334800d0762))))) (q (q (w 0x25c428689d90c71 0x14a440e83bf082a 0x84428584cf09c2 0x24c1b3871109ea) (w 0x8bc338866d0972 0x164c008822d0466 0x16042ea89d10eca 0x26c42b488330c42)) (w 0x25c4148677098a 0x8c3b10216 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(8,318540687395331232755495225352541541818475),(22,13423141001),(37,1094496220117393614),(38,7674624745370176069774),(41,515044717463179285298995609736),(43,8965964399368870273158),(51,23878572599396683990958111),(55,96218677125259),(73,32156225357272977216391574047413825445932875243536),(75,639039),(77,73450766923757856256327884),(79,3440702),(80,1523773),(92,15436537990),(111,963879732268687506),(112,117659959279767),(114,3357586677029776121870),(125,8965964399368870363290),(126,222853085496267777941774155791),(132,599229174639565999459586367622),(133,133603213631566),(143,66499000698567076326113426),(145,127005875298350),(146,1179681),(147,1044962121572802695),(148,47189460052425859396275059923991371802),(149,48382672830493),(151,1040455773166362759),(154,96720965439677298788204576),(157,856711332602670283501880361034),(161,10551816850933027127318),(162,10551816850933027127310),(163,10551816850933027094542),(164,118209916428351),(165,64986662715332832934453383),(166,1425471),(173,86871888756769),(174,7896138809287613046923),(176,414374600588386321),(178,32438814482449),(179,10470162465),(186,222104838832168),(192,130868396936808676827742222),(193,31131758528153741401669642),(195,1540340479873966102),(199,100616656707630),(202,34088887451696),(208,8523413684433464967302),(209,1094477526070321287),(213,15975096566455256473617),(215,3874275662226906292268),(218,100617193595030),(219,34759827421229969580310534),(227,279240771163602958),(229,7932942221043364503687),(237,3383358),(238,842272097841774731),(244,8670987639222433071242),(245,70730646913613845308473515),(247,96768433111086),(253,3394610785512663367712),(256,1053939631262097546),(258,4746598883509989897574609851596936),(259,1094503917571096749),(261,69520134529876093897367686),(267,15975096566455256473614),(273,57128349699393020943892622),(283,1040428282691068039),(284,1918682085339255078928),(285,113813212414094),(290,981871590655615111),(291,414381199000584218),(293,1058470171944542347),(296,16443408573),(304,828762948898177171),(312,73450582456316567458594962),(314,6863017558368784269427),(316,34456525938062699905761286),(320,1058448728716075162),(321,1094478076094898315),(324,103916131229862),(325,8929066404873044705419),(327,116562125734086),(352,66497856779740531735527564),(353,1515702),(354,30789479956497),(359,1414163272303001642),(360,1414163272303001626),(361,32989308600346),(362,133605830647955),(377,1711431637256331309),(389,50581561671711),(390,12618090910408166268998),(392,11437373169657520111647),(393,10551893420373096783894),(394,116010826260627),(397,8965964399369407094918),(402,3874275668825586860072),(412,846849518089030855946956030024),(413,968390482010382475),(416,1040450275608436886),(419,8080525187430506422427),(422,7932924208295196278922),(423,4746653365566915461945481910894726),(426,579425459663898571157869510815),(429,986402131404865678),(430,995413729243398294),(431,128107534688406),(432,995413729243439254),(433,127007620407462),(436,27506161805062804009533446),(437,100617059385513),(443,1058460275534569670),(444,954876934080757899),(445,129207784661197),(446,8634067138824708964486),(451,571983612963129055019895357466),(453,121508719763600),(456,32039854998553744164143110),(461,1630361895557537869),(462,1094503917571096746),(464,455617245100933824002987909146),(465,1540279456911474758),(466,130307833028780),(467,7564079388915934544008),(470,193519952724000),(471,71334740879533037279838348),(475,1504246261309063238),(476,1504246261309063182),(477,1504246261309030414),(478,1504245711217672206),(482,113811198918801),(494,113813011112134),(496,14228791441),(497,1040432681274704047),(498,117112015798416),(501,120410415964299),(506,129204361584779),(508,34457669766817254566592530),(509,846853145309220565352855535686),(512,972895731307430035),(519,8670956116774760267930),(520,8929206034605582499975),(523,1504245711217238030),(525,1441184319505956881),(528,133605831123122),(533,932345737844416545),(536,193520221224992),(537,12617969311018801217558),(538,1540279456911474710),(539,1540279456911376406),(540,1540278906820018198),(543,972895730300936330),(544,1558296054712582170),(558,1558296054712647754),(559,1558296054712647706),(560,193520221159456),(561,1558295504352788506),(564,463044889506087702854743744650),(583,193520221225040),(584,1094477526070411414),(586,63777781825596),(587,12987435655186334015520),(588,193520221151305),(589,27808245609429035710103574),(590,10469482555),(591,3948017612972643303450),(592,10551929453568162258958),(593,12322888959833724805134),(594,1099011912359174291),(595,355810211233259542),(599,279240771163570190),(600,34088081948701),(601,50583440965664),(602,63227824685112),(605,1000367381624130189909299658792),(606,886472062269703258505560317959),(616,599234011486632664189098901639),(618,128106460790951),(620,1089990971020664967),(632,193520221216800),(636,70729798237272470224715911),(637,481939041164967978),(642,1058470171138973835),(648,4021867631414115401768),(654,129207784317098),(655,129206509232267),(667,279253966913945622),(668,1099011915513651410),(671,1094498968694907027),(677,133605831114962),(678,282266651374322594358569009170),(679,8966113030801494106259),(685,63777580499000),(690,986402128519151755),(691,986391134678147211),(692,3473470),(693,213856219643910),(694,93469629595694),(695,216055242899462),(696,73450877460084016599351430),(697,213308745809960),(698,34456525915544702910005271),(699,222652312666118),(700,224851335921670),(701,224853617901608),(702,3449143),(703,3481903),(704,3539006),(705,3547451),(706,3407934),(708,8634098644228005576842),(709,3514653),(710,3383583),(713,3514655),(714,3547423),(715,4021867640759964237864),(716,113809252556943),(717,3506238),(718,213310893555784),(719,3187043),(720,56524108186547236784939142),(721,3186983),(724,3186987),(725,32038674240282247750041606),(726,3350827),(727,2213825487468602114080),(728,463901001343385614),(729,3547439),(730,7674777891399758135430),(731,3186995),(734,3350835),(735,3383607),(736,3691380768),(737,3547447),(738,2629947),(739,3416379),(740,208914927550524),(741,10551929453568162258970),(746,3547457),(747,279240771163602966),(748,28110587807869520008265734),(749,3187015),(750,3099417838839076028432),(751,222656742391880),(752,224306009833544),(753,3285329),(755,3318091),(757,1504253408134668358),(758,3481935),(759,3514703),(760,252556090431464459462022324230),(761,3318099),(762,3187027),(763,64685206127272410331078795),(764,3383639),(766,14429921343),(767,3514711),(768,3383643),(769,3416411),(772,3514715),(773,32342123337931203065126926),(774,1090000867430719627),(776,71031291808897980798419078),(777,66196141802109452939427862),(778,932333094467485835),(779,102266997989527),(781,8486326530506415587471),(782,1823983689688825871),(783,3449191),(784,3481959),(785,13245744092869982470166),(786,1094503917571203273),(788,3416427),(789,32342381650910976496189482),(790,127008761372873),(791,4021867635813772754993),(792,1441184320109936669),(793,8929210537655454359691),(794,3416435),(795,3449203),(796,3874280172425214066732),(798,96768432914478),(799,8486488680436113793171),(800,990912328974688403),(801,1053958323832209555),(803,8966085996559346163851),(804,63228093120572),(806,34088887386144),(807,13023865234634687766542),(808,63778922922046),(809,486432744180809757),(810,48383880839200),(811,34760417753075723381891134),(812,86865445519392),(816,599232500292500697545736077446),(841,203423812050994),(845,1540347076943732806),(846,3959832618),(855,4243233078742872473638),(856,12483674175),(857,114363102224523),(858,409876498519392313),(859,522480785270915134),(860,129205167022126),(865,117659958714422),(870,117660227149882),(879,968361891486376071),(881,522474737285857312),(883,1094495670428229779),(886,1058466873409265803),(888,932332544376094855),(889,1040432130646196270),(890,8080651300866537078923),(891,113813011112078),(892,2629919),(893,32989308665882),(894,18740564025002374107185169),(895,103366643605651),(896,3449209),(897,3088705),(898,14564360401),(899,1094503917638443206),(900,26599319789814406535397398),(901,481918149437308975),(903,83022926962826),(905,2892063),(906,279249568330498086),(907,463901001410535438),(908,3088695),(909,1585380328196505632),(910,3959816221),(911,409860004838113311),(912,1585386929427447840),(913,57180510732344),(914,1058466873409683663),(915,118761685377159),(916,111610229284998),(917,1040449725315334286),(918,968387729405624455),(919,8486466158039661658246),(920,1058448728514674830),(921,8670902062582974505095),(922,1094478076094898346),(923,708167596529302768272017711126),(924,8486322025257252274310),(925,113811735502881),(926,48382672633885),(927,990912328638914707),(928,517964540588556320),(929,11142315338119512449038),(930,1753177),(931,1044962120431952007),(932,7637848342013284106256),(933,1094477525801844870),(934,3383355),(935,968374535870169230),(936,170427993702438),(937,16443408569),(938,175925820325920),(939,8486488679886492393677),(940,1044962122311065775),(941,842269349062525062),(942,6936818045462168944774),(943,3121505),(944,932341340871843994),(945,1441184870067208224),(946,3514721),(947,3394592756819026182176),(948,4280058990355221512224),(949,119857371365409),(950,522467590460112928),(951,409860003831472150),(952,102814874558598),(953,2892123),(954,3099395317540793450536),(955,1040449725382910154),(956,8043618172539943247899),(957,11879686190),(958,117659959222411),(959,120407194820742),(960,8966158069548157690003),(961,176475307655206),(962,3449175),(963,1292580927314640918),(964,3088727),(965,824246153520504977),(966,1040432131183337622),(967,2892119),(968,3416445),(969,932341891634380959),(970,396364600662540310),(971,788217906391629963),(972,8486470663288824971407),(973,103366643826827),(974,130307833036989),(975,986391133402873998),(976,3959816224),(977,842260551895695494),(978,102815008776326),(979,788217356300238987),(980,842269348257251467),(981,12618608822715979284559),(982,932341340804694166),(983,1094484123408851079),(984,102816619585650),(985,109413756493959),(986,8486322025807343861928),(987,842273747645841542),(988,1094504467595583658),(989,1058470171944542378),(990,968374537145081902),(991,1094503917571162290),(992,127006881947694),(993,111829881547431942942285874),(994,102814740168767),(995,1044962120432017583),(996,1040432130981970062),(997,133605831188693),(998,175934074740768),(999,8633787858466026315806),(1000,842269899086880907),(1001,932347939015483531),(1002,70730683825120790760251596),(1003,12618554794363857715222),(1004,129206173802669),(1005,1040445877024571527),(1006,8929070911221921120426),(1007,8634058125027579117706),(1008,8634062630277010899082),(1009,6936818045460759527558),(1010,995399433578709153),(1011,828762947891486858),(1012,8597218666330316988586),(1013,986391685037899935),(1014,118208171532426),(1015,102816753819802),(1016,510083890325488161882828259462),(1017,101716906614955),(1019,6899915548466227757198),(1020,8633918497494601515146),(1021,96218408689806),(1022,1918659564040838266886),(1023,32340684347767820887670790),(1024,164380478373928),(1025,113810124955694),(1026,91277847263391892178780174),(1027,113811198697502),(1028,6973639401789924311054),(1029,828762947891413043),(1030,100615985488010),(1031,936862532081139847),(1032,203417369329714),(1033,8633913992245169733770),(1034,986400482137440410),(1035,990912328639144095),(1036,8929210537655118545042),(1037,73148682898672905106964619),(1038,14228791503),(1039,8966176086696251818199),(1040,824254949747802247),(1041,129207784136843),(1042,1058466322848465038),(1043,129207784038539),(1044,66196326418221210446987399),(1045,788217355763310730),(1046,986406529451647123),(1047,8634062628074900676755),(1048,990912328639144083),(1049,3481963),(1050,842269349196808334),(1051,6936818032266620067982),(1052,11585073225236054728730),(1053,113812943519879),(1054,86441110967250403264217105),(1055,3948017612972844769342),(1056,6899893027718841974926),(1057,133605830852786),(1058,599232499111764944048062873743),(1059,213309081354280),(1060,100953275899579284265820174),(1061,16443187368),(1062,1094495120404332698),(1063,1040449725315760270),(1064,118211594215559),(1065,134156727279763),(1066,129207784399021),(1067,927827290380279867),(1068,968389382498336903),(1069,972895730905047175),(1070,1515693),(1071,1058442130840871051),(1072,70730204160225930347012234),(1073,1441185968370745361),(1074,1099011912292032595),(1075,1094477526070509718),(1076,6899906536868456742969),(1077,1094477526070542490),(1078,963886330949066886),(1079,8634058125577939419334),(1080,1094498968963555482),(1081,792727003308638254),(1082,1585317101915709472),(1083,118211594494102),(1084,6715263390866586460175),(1085,118209782145162),(1086,120410617782426),(1087,8966135553199758074039),(1088,8080516178031825715357),(1089,226505301557280),(1090,1777869),(1091,50033282596926),(1092,1040432130981044273),(1093,1441185969377378333),(1094,986391685037965471),(1095,8486470650642897944723),(1096,10551947470165694996502),(1097,27506272503542194532073478),(1098,7600896314764337471503),(1099,26599319789814406535397390),(1100,8486322008206566809616),(1101,1040449725517127830),(1102,190221619118106),(1103,114363102093451),(1104,1099011914909311159),(1105,986376289995956359),(1106,96218744184890),(1107,127008761110697),(1108,193519348686880),(1109,130872972157180921396854798),(1110,8523382168583599734931),(1111,50582904094752),(1112,842260552030011537),(1113,1058448728715944075),(1114,846820507706706249576388157522),(1115,114363102478471),(1116,842272098110136459),(1118,990912328102273183),(1119,6899911046515867697290),(1120,11806735941475158581280),(1121,27448025128),(1122,927828394523099279),(1123,1040455772025577647),(1124,896316943107408007),(1125,833264349233897640),(1126,1040455771153162409),(1127,8560329705974331457736),(1128,1040455772629491847),(1129,1058448728581857422),(1130,8929210537654111821963),(1131,98416425255046),(1132,4243165518152533000218),(1133,27506272503543844001349638),(1134,986403780672577675),(1135,15827824379233628250182),(1136,1040450275608510671),(1137,8966135551550423122054),(1138,510086307623423279368828608538),(1139,16443482301),(1140,50033685151776),(1141,842260551895761030),(1142,4026990623),(1143,12765664862997775466522),(1144,1053937981860438159),(1145,963221926042033300959301853199),(1146,11879653422),(1147,981886983818403975),(1148,1094475876803010707),(1149,100615380738099),(1150,1058444880223993998),(1151,1040449725516931207),(1152,1044962122311065646),(1153,12081045550),(1154,8966104026350548803723),(1155,599233709255209296722970951818),(1156,34088618950688),(1157,87420973490319),(1158,114852232985447015887020104),(1159,7018293144695921571928420030791706),(1160,86440483710397902728937489),(1161,1058466873409667279),(1162,120402764980251),(1163,10552235715936553009183),(1164,118207567044691),(1165,103367400792108542871592982),(1166,1094503917571178706),(1167,103375480398456633684475911),(1168,1094504467595583690),(1169,1044962121573015718),(1170,986402681496264843),(1171,116008611299462),(1172,932341891634372743),(1173,118211728785558),(1174,34088887451680),(1175,968376736571383955),(1176,11843201539279130247199),(1177,96722736381154319212675104),(1178,1932092074401251350),(1179,522480784197009458),(1180,842273746303803543),(1181,127008761258150),(1182,1040450275608019079),(1183,8929066404872709161106),(1184,1058466323049865370),(1185,193520154116128),(1186,11142887342002170880014),(1187,7637780809464249835658),(1188,127005338452137),(1189,12618090908207934595091),(1190,1089987120515678387),(1191,1040445325121503367),(1192,118761684885527),(1194,599233709292125307270466224332),(1195,1094477526137757862),(1196,121510733349021),(1197,1040450275608092807),(1198,194071050813500),(1199,71031291772857638706069642),(1200,8929061901822569136274),(1201,8929264565456209174663),(1202,3506207),(1203,129207784562893),(1204,43984626122781),(1205,1094495670428213395),(1206,3800425643785434152982),(1207,986391133134340230),(1208,120406188081185),(1209,63229167108158),(1210,842273746773524627),(1211,842273747646120104),(1212,6936809416135599331503817682403334),(1213,1094478076094898330),(1214,819742003734659211),(1215,932332544577454225),(1216,1044962122311327951),(1217,1058466323519676623),(1218,8966135536155247419546),(1219,986399382491603098),(1220,8523413676186657964167),(1221,1612345298024587305),(1222,7933045820878834753671),(1223,3408030),(1224,4243016880121228558358),(1225,819750800968704143),(1226,121510599155912),(1227,1058460275534192779),(1228,932341891298746414),(1229,1094495119531794579),(1230,8634062628076712738963),(1231,932353985255563403),(1232,86441553801713007995387935),(1233,1058448728514699406),(1234,1094477525197996179),(1235,17531416866987303042629638),(1236,1630397080533745738),(1238,113811198795915),(1239,1040445326933483655),(1240,1040455772629557383),(1241,1044962121035997319),(1242,1089990971155439762),(1243,1040450275608486035),(1244,1040449725315375251),(1245,12618090910408166268950),(1246,1058449279075737739),(1247,4243147487809292927008),(1248,12322780866295170981919),(1249,26297162157928485549760526),(1250,6899906540717217235110),(1251,2842782),(1252,116009685147786),(1253,68613440138143526198296711),(1254,66194370617440249982484502),(1255,7637794315864481456267),(1256,3506223),(1257,409871550716837917),(1258,851283145454321821),(1259,1842004685268148230),(1260,175926021627936),(1261,213308745850927),(1262,1824007878944710662),(1263,222104838873135),(1264,986403780672577695),(1265,851283146058317978),(1266,102816485294234),(1267,8634112156672665083962),(1268,932341340871843987),(1269,208914927550523),(1270,1058449279075868826),(1271,8523238035800787697811),(1272,1094503917571219660),(1273,6899906536318566621334),(1274,896312544523829383),(1275,120960977551507),(1276,127008761045161),(1277,1540314091594899538),(1278,8670902060383414247575),(1279,100066161795102),(1280,71032730812578762820239498),(1281,71032730812578761746538634),(1282,1094478076094660755),(1283,3874275662226906292271),(1284,93694961005834405492809743),(1285,96218407903247),(1286,12766200791353097052186),(1287,103366643761299),(1288,8485898638507660263446),(1289,1294369),(1290,968388282986668167),(1291,85767276183584),(1292,8523382168583801094294),(1293,103915862720668),(1294,9664077871),(1295,6899906535768877908119),(1296,716158662213771398),(1297,8633913992245169840270),(1298,7600761199080948351008),(1299,193528676876320),(1300,1094498968963571890),(1301,30829600828698431701794826),(1302,1040432681274695830),(1303,1630427866859126826),(1304,968376734960574611),(1305,1040455773166624934),(1306,842268247806033966),(1307,69823804979453883109982342),(1308,8043708259925788049435),(1309,102266795671609),(1310,175925820317728),(1311,11437499272096421175334),(1312,127008760782983),(1313,119860592615502),(1314,1040445877024710791),(1315,12618036865563303231567),(1316,129207784546474),(1317,927828394320977935),(1318,87421711687819),(1319,824246153520488583),(1320,1837662167919878176),(1321,8560329682881969725576),(1322,7600896314770914394139),(1323,968374537144442910),(1324,73146875099735434166681735),(1325,986391134678106271),(1326,788217906391597191),(1327,481918149437284378),(1328,8043618185727237677083),(1329,73450139675903757808787639),(1330,8966158060200966676649),(1331,133605830893746),(1332,96217938935951),(1333,986399381686542483),(1334,8523413693231168536710),(1335,1094503917571063974),(1336,102816753819818),(1337,1053944579802652841),(1338,127008760971335),(1339,995415378779332754),(1340,58491792246669185672391099458015961114),(1341,8966153565948462940307),(1342,4280058990354952880157),(1343,1523775),(1344,8966158051953823932563),(1345,1094503917570711699),(1346,8634112154473641828406),(1347,968361891486474387),(1348,47834125025312),(1349,6899888524119080394894),(1350,56524034363536096271450254),(1351,14631010397),(1352,968370137823658119),(1353,133054732345422),(1354,936862532618076299),(1355,133050571595792),(1356,1932087675817869326),(1357,113809051148334),(1358,73450914353572713774268550),(1359,1491007),(1360,1058470170803527855),(1361,842274846889312426),(1362,119858981978175),(1363,1044962120431624238),(1364,932345738851205255),(1365,1040445325188653191),(1366,792729753027223687),(1367,96768768532615),(1369,12081045679),(1370,129207784300717),(1371,1058466873409249419),(1373,119857371389982),(1376,981901830581215370),(1377,1058466322915647630),(1378,101167351849095),(1379,96768768655499),(1380,117658348101662),(1384,842274297670262931),(1386,842260551560183942),(1387,6936818041062713122950),(1388,115459191160925),(1389,10604380193),(1390,7600878300365559554063),(1391,2914855805465093472273),(1392,1058466322848104590),(1395,103916131229846),(1397,1094475325906346131),(1399,1040432681274703918),(1400,1058472370967634059),(1401,6789226074074862731402),(1402,8671005660219421343883),(1403,986402128183541899),(1404,824246153319178382),(1406,13355924648408021327914),(1407,968374537145278527),(1408,8043492070650799120522),(1409,1058442681200779430),(1410,129207784300683),(1413,1094498966815842487),(1414,1099011914909573335),(1415,96218677125262),(1417,50033618042912),(1419,1094477526137757831),(1420,6899911046515666509959),(1423,1040432681274720431),(1424,8080516174183870578843),(1426,8523364137141049614495),(1427,56524071293056340049674378),(1428,1094495120404078731),(1430,100061396852759),(1431,117659959279639),(1432,8633913996085943459883),(1434,1094495120403939478),(1435,7932942225442484772927),(1436,50179614501320403205255507223513284614),(1438,73450914497709894297575559),(1440,87971601793159),(1441,6899911046515666370695),(1442,1294399),(1443,1094495670428688586),(1444,1099011913835569335),(1447,93469830922286),(1448,792729753027199111),(1451,27179851848),(1452,102816753729704),(1453,6126025544605040431963892701560870),(1454,27381178440),(1456,102816485187731),(1457,11289920815357093109783),(1459,1094495670428459155),(1460,788217906391629969),(1462,932341891634380939),(1464,8523413693231168536719),(1465,418874348972097542),(1467,828762948562706567),(1468,932345739992227975),(1472,1058466322915647623),(1473,1058470169326993576),(1476,1751932692720738310),(1477,8966135553199758000274),(1481,224306345377864),(1483,17833574498879822037737478),(1484,113261912113209),(1488,418874351254118447),(1489,1062978718233125037),(1491,4021867631414115442728),(1492,86441553765684210439553055),(1493,1918682085888138297359),(1495,1666395090153300018),(1496,842269349196734606),(1498,842272098311438490),(1499,932341891634348167),(1500,96768164479022),(1505,932341341542989959),(1506,1491001),(1508,824254950418817166),(1510,119856431865872),(1512,27448025145),(1520,8043744286519219970071),(1521,51132123029544),(1524,128657491050589),(1526,10604478497),(1527,9664340047),(1529,1278045),(1530,113260167405646),(1531,113252852031503),(1536,69521167673662056447795350),(1538,8117553796212875042955),(1540,1040450275608486038),(1543,116562125734030),(1545,8523224525001234464906),(1547,824246703410618513),(1548,8523364149783822516363),(1550,932332544376094859),(1552,73450729886136376067539078),(1557,1058466873409659027),(1558,8929174493463661822102),(1560,716157013214765195),(1561,71032730817082911062605962),(1562,14094090329),(1564,1058470171944280203),(1566,8670811988390866796691),(1567,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539020,get4 s2539020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa20d5c2330355 0x57c0d541b18232 0x1604008866f0d56 0x25c41486770362) (w 0x16404940118762 0x27442c98765028a 0x39c1d880970cee 0xdfc40c810f02b6)) (q (w 0x22dc29089b28127 0x8cc25841b386fe 0x56c049865f0d12 0x441bf8819021e) (w 0x42c04b88290cee 0x1422008c1b10762 0x130c015802913e6 0xdfc0d988251032))) (q (q (w 0x24e03b83b10216 0x6ce03b801f0791 0x8a417182010409 0x2424496822d05d2) (w 0x7c01482b1056a 0x1dc04b83c90056 0xf7c049810f0762 0x14a00fc73b0022)) (q (w 0x1dc0d8875702de 0x42c0d984c51362 0x24c1ef801f0762 0x140088007000a) (w 0x7045ac4011800e 0x1f6c45b8ac509fe 0x26cc4d884c50a42 0x25da00fc3b10216)))) (q (q (q (w 0x8430d886f10aa 0xc9c41d833f0112 0x42c26184ed0a42 0x7c00881c10762) (w 0x9f405489a680a7 0x5be5d7866a8127 0x2b143d985210791 0x70c4bb405380a6)) (q (w 0x2d0c58c801b055a 0xf2c1c6852710aa 0x2b143d9823b0792 0x7c2618011000a) (w 0x6e02983b10216 0x1fdc3ef825f1191 0x1404481990e66 0x2c4c162866a803f))) (q (q (w 0x25c00f86770856 0x19fc00d82b50762 0x7044bb401b8022 0x42a00fc2b10566) (w 0x11d42ee40538762 0x195425983330732 0x17fc39d8745061a 0x19fc341868713a2)) (q (w 0x2441d880970d02 0x14c33b80110036 0x1f6c1ef801a8023 0x4600d80770022) (w 0x2ec439d88691211 0x6645e48229045a 0x25c00d80770022 0x6ac2c040118762))))) (q (q (q (q (w 0x1d5437c88908037 0x1de0038a5880a7 0x1cb20d5c021101d 0x1427c41b181b6) (w 0x7065bc86768367 0x130a0e1c0db10b1 0x2cc4a041f193de 0x20c10541ff816e)) (q (w 0xeac2944201800a 0x8f411242058752 0x27b2105c19903ae 0x12ca108c2811436) (w 0x136a11dc92d0d6a 0x9fe114827d8a46 0x152a17cc19d1482 0xcce16a840b10e2))) (q (q (w 0x170c1908a090941 0x2a3a19fc5d50b2a 0x55a1b8c47313ee 0xe560428199151a) (w 0x1b6080806d029d 0x278a0a7c07b0e55 0xe5e56b88b903c2 0x1cb21d5c7a50ae1)) (q (w 0x28cc51b8993004e 0x10563d3800a87e7 0x1172036c16d00d9 0xe544b1442b8ee6) (w 0x66c4638a6d0052 0x1fc45287c8899f 0x2bac18280d50016 0x13d65a2819b098a)))) (q (q (q (w 0x219c5398263058d 0x131427a8a2d0f1a 0x168455144f58336 0x1cc40f18085044a) (w 0x12fc42f86d50fce 0x2d14182819b09ea 0xa245da44f5953e 0x354406831b022a)) (q (w 0x1ac41358b4510ce 0xa4c432862a89ef 0x4544358bb5038a 0xdb41358b450506) (w 0x13dc0cf83ab012e 0x1af423e84bf0d76 0x12dc27a868b0d62 0xeae54f8309168a))) (q (q (w 0x1af41358aff10fd 0x2c92135c3090d62 0x232c3c644f58bfa 0x9401488cd0452) (w 0x13d453687b31312 0xeac135819b118e 0xec45a28459153e 0x13d4267426b812e)) (q (w 0x19dc1d5c0970762 0xc245a2826b0a56 0x29fc234873089eb 0x5340cd885f101a) (w 0x14ac5a284f5098a 0x9ae183867904d6 0x1cc21d5c4c50755 0x11a661e885f1056)))))) (q (q (q (q (q (w 0x219c06a83971019 0x66c08184690756 0x2d1433b83050cf6 0x9ae54f826b0612) (w 0x2bcc15981b51195 0x5ac327846088d3 0x13d604b847907a6 0x2d1227bc0050171)) (q (w 0x13d432d44f9901a 0x1544588b370cfe 0x2d1453f810302ae 0x2d1413584f7101a) (w 0x9ae1358a9f0d06 0x13d615981990f89 0x1d7417382a90445 0x35403f81e1022a))) (q (q (w 0x9ac5a2880d168a 0xaac11081568447 0x1edc1738bb50fde 0x2d1413587a3168a) (w 0x2a2c27a426b8446 0x88c13580850332 0x9ac0428157168a 0x88c3d48223168a)) (q (w 0x19fa111ca9f168a 0x98c5c5426b8fda 0x88e1118a7e8b0f 0x532234c21f08d1) (w 0x11e445742238446 0x2934543800a8b43 0x30ca2f2c6df0bbb 0x2ac23145e98496)))) (q (q (q (w 0x166c30480f10bae 0x24b42c581288bfb 0x121c2cd873d12d2 0x18ae08087968253) (w 0x193e01380210e61 0x1e32338c45b076d 0x5a44e9468b850e 0xf2c02487de82d3)) (q (w 0x1aae15d892c8d2f 0xd5c0d746ad9186 0x1ad60cd89748d63 0x2d5c2ef84530965) (w 0x8d41eb83d502ea 0x76c2e689d910c6 0x6640cd80b8846b 0x8a426a83c88bbf))) (q (q (w 0xf7619e83dc89ab 0x2c7c16f82091545 0x2aca35dc19b044a 0x98e58f83e304c6) (w 0x192235ec84b0a79 0x204c33b46d585ea 0xcee194833a8e1b 0xe5a388c249163d)) (q (w 0x1cce06b8397822a 0x2c04789b7111d 0x1ee434347578e4e 0x193e32786768ee7) (w 0x1e5e02d88491079 0xeda3d1ca6f0d0d 0x10e422784ad11b6 0x17fc2f7833512da))))) (q (q (q (q (w 0x10bc22f47b98b36 0xcdc1dd47c58952 0x12a422e836900d2 0xda622784ad089a) (w 0xeee23a84770b39 0xda421c80a70f89 0x1ee221cc335148e 0x12b421784a300d2)) (q (w 0x17bc2ff86090872 0x19c424744398b36 0xdb425e88da889b 0x16742cf88f3077a) (w 0x11341e883cf0956 0x15a430487650c42 0xfa41f7830913a2 0x343dc43e9866a))) (q (q (w 0x19ec00580c3060a 0x1e408180ff02aa 0x284c61f862b16d2 0xfa2226c159024a) (w 0x113433b89d10bde 0x17740ac86de87d3 0x284c61f83e90cfe 0x5521f4c159024a)) (q (w 0x18ac03c844d04d6 0x30fc509812502b2 0x10e42f2867e84d7 0xfa41358677029a) (w 0x5640928a13187e 0x284c2f28c3e84d7 0x1b21f4c159024a 0xc64169406d8efa)))) (q (q (q (w 0x18c0e680f90302 0x11dc1e7848e81f3 0x15c43a587be8303 0x3e433d81031682) (w 0x3e65098159041e 0x2c0138a6f1025 0x1e408180ff02aa 0x224c07c867716d2)) (q (w 0xcc419b842d0302 0xf9c5098159065e 0x3e61f7868707e2 0xef425580310881) (w 0x25e20c0c36f076e 0xf441e784ad123e 0x15043284319876e 0x1a1449085390a16))) (q (q (w 0xc641b3836d08b6 0x182403680f90302 0x166c30785ef0bfe 0x19e454f858103b6) (w 0xf9c0928a13187e 0xfbc343826b0d06 0x10d207cc3e90cfe 0x17bc2ff860906d2)) (q (w 0x1cc005859b014a 0x5440a9867f0186 0x19dc60b8a9f0bca 0x2934509815916d2) (w 0x27ec33f40a59426 0x17fc25485e502aa 0x305c54f859b048e 0x2c03981591426))))))) (q (q (q (q (q (q (w 0x294073810101fe 0x30fc60b80f91426 0x2960ac81251426 0x3fc00583df0355) (w 0x1ec526897f02aa 0x284c61f80a50cfa 0x25fa052c159024a 0x30fc0528681020a)) (q (w 0x284207cc1251426 0xaec25a86870f7e 0x30c05b882f08a2 0x228c0a8800b11ae) (w 0x1a040828a9f0cf2 0x305c036867f014a 0x4945098c3f02b2 0x30fc2f280f90cfa))) (q (q (w 0x1b60ac81251426 0x207a052ca290d0d 0x145c29440f993e2 0x60621382508203) (w 0x78c4f289a31081 0xc664d2868684d7 0x10c2198ca7b0d0d 0xa0433b4337986a)) (q (w 0x71e03581c686d3 0x71c36c871f0d95 0xede463867686df 0xfa607b82f105a1) (w 0xfc648e85490a71 0x3012216c23d1605 0x14da21cc38112b2 0x1014343444d8186)))) (q (q (q (w 0x99e1338686880b 0x1a1a22dc53b0d0d 0x12fc34344758a7a 0x123e3a5868688ef) (w 0x9ca254c52b0989 0xffc34342738a56 0x100e201868687ff 0x1a1a209c52b0825)) (q (w 0x1024343440b8816 0x9be13786868813 0x1832136c26d0d0d 0x213434344ab8a56) (w 0x12f629584c2895b 0x1a1a25fc8710d0d 0x219c34344c38a96 0x14e648e8686898b))) (q (q (w 0x1a1a29dc6250d0d 0x23e4343453d8e0e 0x152e3e586868a93 0x1a1a210c4210d0d) (w 0x14ac4aa45719242 0x167e29589628b3b 0x1a1a2eec99b0d0d 0x9c4343460d92d6)) (q (w 0x1896295896084e3 0x2112145c52b0515 0x2814343462b8a56 0x129625286868ca3) (w 0x2a5a338ca670d0d 0x210c34346df8a56 0x1d2e58686868e0f 0x1a1a3dccb170d0d))))) (q (q (q (q (w 0x1cd434347c59142 0x1f2e4ab86868e6b 0x1a1a3f3cb490d0d 0x2cf434347f59652) (w 0x203e4c286868fef 0x1a1a40fcb350d0d 0x214c34348259616 0xe761ce86869053)) (q (w 0x1a1a415cb670d0d 0x14ac46a4207840e 0x153e2a78686907b 0x1362420cc210d0d) (w 0x14ac61644d98a56 0x104629584109087 0x1342330c52b0cc1 0x241434344d18a56))) (q (q (w 0x4262958108908b 0x18ca323c6470d0d 0xb5434346338a56 0x12e025868685ab) (w 0x1a1a02bc0570d0d 0xa0c3434849968e 0x3ee07d86868507 0x2a4a04dc09b0d0d)) (q (w 0x1b9c343484b8a56 0x213643586868dcf 0x1f72429c52b120d 0x1efc34347dd8a56) (w 0x21664bd86868f7f 0x1a1a40dc52b1035 0x1244343410b8216 0xc6e18d86868923)))) (q (q (q (w 0x26d2432c52b127d 0x68c34348678a56 0x1e063c086868347 0x20623d7c7af0d0d) (w 0x299434348198a56 0x14fe29f868690d3 0x1a1a435ca630d0d 0x2a0c34345878b0e)) (q (w 0x21c64f8868690df 0x1da1d5c52b0755 0x14ac26740778a56 0x7c629581f0899f) (w 0x1a1a449ca9d0d0d 0x2a0434348a191c6 0x14ae295894c9147 0x1a1a43fc87f0d0d))) (q (q (w 0x2bac34343338666 0x98e1318686914b 0x1a1a35ec6bd0d0d 0xfc434340f981f2) (w 0x1a1e1118aa487e3 0x12ca458c0d70729 0x22c433c8159060e 0x21406b81550896)) (q (w 0x2a3c002802b087e 0x72e54881190396 0x8a445bc22d0b81 0x5540ac86790396) (w 0x72e458808501ae 0x2142458c4b915f9 0x1d6c171485190ce 0x88c36248bb8ca2)))))) (q (q (q (q (q (w 0x232e11186ea9193 0x11f6111847d093d 0x127e08881cb11d5 0x1f82466c1cb0015) (w 0xc1c35548d5880a 0xba451881590d57 0x1e6246dc8cd141e 0x3440ab87ad13f2)) (q (w 0x9940be84a9093e 0x236c0f181d7119a 0x2fc099817291b7 0x28c446d82e1017f) (w 0x2334068815700f2 0xba43554133893e 0x4cc05e82e111b7 0x127c4668a3102b2))) (q (q (w 0x194420480be8267 0x1e4518813304de 0x127c46680d102ae 0x4ce15d8722817f) (w 0xb74466c2e91259 0x9a44ba82b50442 0x56433c892f166e 0x2c0688a3102ae)) (q (w 0x2fe24f81cb017e 0x72e5e28a9f1259 0x2fe05f87330f51 0x127e08984071431) (w 0x1403f81e50e71 0x105654884148e67 0x4f2471cbc51211 0x94c29b40c18182)))) (q (q (q (w 0x1b5624386d491d7 0x23ce4dd8785013d 0x3d40a2803511dd 0x12cc1a883bb0ad6) (w 0x23cc06380cb0caa 0xd62cd86090b26 0xdf247cc24908e9 0x1e442b0437d8c1a)) (q (w 0xe94294460d8b9e 0x1f41ef83c709aa 0x7660ec8b6c874b 0x13560bb81d70f69) (w 0xaec2aa87030639 0x1ed652f86768e07 0x29416a80b5103d 0x150447c427184e2))) (q (q (w 0x176c1f7833885ab 0xc3c46443398776 0x12d414b8936861f 0x1a041f788f30a86) (w 0x78c25442978cf2 0x1e3416d87c88bb7 0x232608a828a8f1b 0x8aa479c7310951)) (q (w 0x59247cc085033a 0x30c45541658466 0x241e47c800a920b 0x88441b491d83c6) (w 0xc7248fc111141e 0x1df43d449218576 0x1d6a4a6c00b127f 0x1f244e7880d0d6a))))) (q (q (q (q (w 0x1ad6045819b0022 0x9fe254808b04fd 0xba42df85cd1241 0x5fc33c8837053e) (w 0x2f141d8809704fe 0x257c06189e902b2 0x22c08881570012 0x176c468427f8d6a)) (q (w 0x1ad413f894d129e 0x16fe48f890684ff 0x176e0f184a914d9 0x2c08889e51565) (w 0x176c112807f010a 0x2792112c08504fe 0x64c110817d0f4a 0x2332112c085044a))) (q (q (w 0x1f840ac8bc50d0e 0x2b5416c89c902a6 0x1f444698227033a 0x2f140ca45db8452) (w 0x2a7c17485db045a 0x26f42df419584fe 0x2a0f1c1e30e62 0x16fe49f819d123e)) (q (w 0x9244468a750fad 0x1e145e286790a6e 0x12a454f867f013e 0x170448745db83c6) (w 0x554073811902b2 0x1a1e2c2860302ae 0x19fc34380c30bb5 0x8a411681e3153e)))) (q (q (q (w 0x89413f81950b7e 0x66c47984ce832b 0x19dc13f8225032a 0x78e2728554832b) (w 0x1da112c1b30171 0x36c208407781b6 0x16fe040870e84ff 0xec408586330825)) (q (w 0x10d43c485588bb7 0x10ae21584608d0f 0xcee19d8379051d 0xde605b85990795) (w 0xec404b8055095d 0x19d41bc80c315b6 0x25c02c84ae86f3 0xde41e540598762))) (q (q (w 0x2b6c02c865a86f3 0x4ea02cc0c30cea 0xf9c231877902e2 0xba416e8681138e) (w 0x4ec56d86588277 0x8b411582a9007a 0xe040248047044e 0x2dc21d885b0016)) (q (w 0xde41b380590cee 0x216c05b87290cea 0x249a02cc3790876 0xf2209dc43b10b6) (w 0x4ec02c807107be 0x1e143a2843480b3 0xec404b867f013e 0x16602c83e70186)))))))) (q (q (q (q (q (q (q (w 0x37a09dc9350b35 0x16605b8059087a 0xf2c1e683670855 0x37e01080290356) (w 0x37a070c05901c1 0x37456d868108f2 0x37e05b805907ce 0x3740b8c3df1429)) (q (w 0x37c07080b700b2 0xff41bf828e81bb 0x376070843d01ba 0x3841fe843d051d) (w 0x20740d5800a81bf 0x37c1c083fd016e 0x2dc4be40df81c2 0x843ef405980b2))) (q (q (w 0x37c21e80b70016 0x86070805901ba 0x267a02cc4630d01 0x36433f40dd887a) (w 0x66c0f540df8042 0x22c3c9822903b2 0x38657b840c8117 0x820ecc5f91105)) (q (w 0x1e3c21941eb901a 0x1d141d64227875a 0x10ca16ec16b079a 0xb741e4832f0e8a) (w 0x17342e985f90eca 0xb021bcc08107ce 0x29dc0a9803d0846 0x249444f83c7081a)))) (q (q (q (w 0x114421a42c18102 0xb7430785f907ce 0xde418f82e90582 0x25c048816b0466) (w 0xf7c32d40918762 0x2a3c4bf8bcc8583 0x10cc2fc860f0862 0x54c197815908a2)) (q (w 0xb04492889f0792 0x20406f83e70186 0x2e2160c02103d6 0x1d1411342dd8f8e) (w 0xf3429282dd065e 0x22c07083290bee 0x24433b89fd02ba 0x3541f380c302d6))) (q (q (w 0x7ac2ed808101be 0xb0405b802101b2 0x10d41e681d88117 0x19fc07187450356) (w 0x22c05b83e70186 0x11ec09e86728123 0xc7423082e90d02 0xf40ed85cd0c1e)) (q (w 0x107c1fe838d008e 0xf3440e83db0846 0x2dc2da83b1012e 0x84048843d01ae) (w 0x24201ec08b178a 0x8401e83830fda 0x11e2df83ca807b 0x22c014843d10d9))))) (q (q (q (q (w 0x24405b80468123 0x1d1201ec021007a 0x162023c02101ae 0x17ec301815301ce) (w 0xf9c0618047086a 0xf433f808702b2 0x11e1b3802101ae 0xf2c023846702a5)) (q (w 0x8449380870052 0x1df2023c03d02b2 0xf40ac808b01ba 0x1552010c021008e) (w 0xc3c14b403d8a86 0x16614c8908808f 0x22e47080211811 0x22455585270fb5))) (q (q (w 0x24647384748113 0x2de23b896710e1 0x3e206ec983051d 0xdec3a5832d0852) (w 0x37206fc4770a76 0x3761bf808b0686 0x3861b080c30935 0x1efa07cc4770bd1)) (q (w 0x14143d6802111ae 0x38209ec47711a2 0x13c2070c473079a 0x14545d1416b8f1e) (w 0x7641b5817c83b3 0x7ae120822883b3 0x16541908a0b028d 0x25bc30842278baa)))) (q (q (q (w 0x51214bc1991872 0x7aa14cc06101ea 0x275407d41eb8326 0x5b60b685e48583) (w 0xb763c58a4f1441 0x6fc04c8adb1259 0x1ee40be82b5037a 0xbfc18087710346)) (q (w 0x1cd4174812d0262 0x6ba04cc103168a 0x4b62ac85570a8e 0x4c60f381df164d) (w 0xd72039c07302ad 0x268c0d241bd88ca 0xd720d2c6770e62 0x1a020dfc48d083e))) (q (q (w 0x176421a435d81ee 0xc44018827886c3 0x170c2e584a10542 0x8fc33b42798b2a) (w 0x250c3af855e847f 0xd944c0431188f2 0x34c45643658116 0x1c3c587f086f3)) (q (w 0x3fe06780ff0012 0xd0619688710681 0x1b120fdc47903f5 0x4ce18781fb0266) (w 0x5641d3815515b5 0x144c2b883670266 0x101433b853d09c2 0x11240cf801d07ce)))))) (q (q (q (q (q (w 0x4bc22588710f46 0x11dc49e83491482 0x10244508538803b 0x110a099c4770012) (w 0x67e438834107fe 0x2c02485130ae1 0x67c524801d0266 0x30c395419f88ee)) (q (w 0x19410a827883f7 0xc2425785811212 0xd4c2a94279819a 0x532187c4e3099a) (w 0xd0653f87b1163e 0x104c084820915dd 0x304c0028341032a 0x29fc1848b45062a))) (q (q (w 0xeac42f891c8413 0x2d140a68ad10336 0x77450f434194fe 0x2c18d81150526) (w 0x15243dc82af032e 0xd043f387b10f96 0x77653f8b450412 0x774104c0bf0ced)) (q (w 0x77653f8309168a 0x29fc5a280bf0299 0x5343d488be817f 0x13e41a0cb4514fe) (w 0xcd431184d286a7 0x88c37486e10972 0x78452d884d1196 0x29fc04b828106a6)))) (q (q (q (w 0x2d1406180bf03ba 0xd04154814d02fe 0xd0406a8a7f0f4a 0x7844e240bf968a) (w 0x29fc05f82ad06a6 0x24e453f40bf829a 0x1e9453f41dd968a 0xcc0494223968a)) (q (w 0x2bf43e183bd0a5e 0xc1c182836d0972 0x18dc1f78097066a 0x181c30285ed1066) (w 0x1a1404b836d11de 0x280c111800d01ce 0x46408a84c7097a 0x25c1d88a7f168a))) (q (q (w 0x17ec3018a0c8067 0x39c1f780331236 0x45426384bd1406 0xec453f8b450232) (w 0x29fc08c8681012e 0x1ec427a4033968a 0x19dc53f81dd0066 0x1e3434140338612)) (q (w 0x2d1453f80d5010a 0x19fc019814d0446 0xce05f8b450292 0x24e01988211689) (w 0x29fc5a280cf12e9 0x29fc0f080930016 0x1ea43db4097829a 0x2fc5a282e7054a))))) (q (q (q (q (w 0x24c0198a7f012e 0x8841734097829a 0xa8c5a2809315aa 0x29fc05f8097054e) (w 0xce54f814d0066 0x24e0198bef142d 0x160204bc0330b35 0x90408040bf8066)) (q (w 0x98413a414982ee 0x5de1af8922829b 0x7401383490f45 0xc040ef87dc803b) (w 0x15e02b867683bb 0x204a111c62709cd 0x906463819b0786 0x15fc4028bab0e29))) (q (q (w 0x2292130c0330ad2 0x3440cf42758336 0x248437c84a08503 0xcc10d42a38066) (w 0x86601982188437 0xc8210ec0330439 0xcc18f42a58066 0x50e0198142854f)) (q (w 0x5120a3c033028d 0xcc14e41458066 0xa7e019829e853b 0xa6a154c0330639) (w 0xcc150429b8066 0xab601984ae8543 0x12ca182c0330961 0xcc44343078066)))) (q (q (q (w 0xc76019888a8613 0x23a218fc0330969 0xcc29b43218066 0xd2601987088683) (w 0x156a0edc03303b5 0xcc04f43538066 0xe360198584813f 0x20fa1d3c0330ad1)) (q (w 0xcc2eb43ab8066 0xf6e0198768875b 0x2762206c0330cad 0xcc4df44138066) (w 0x10a601986548847 0x1ada215c0330d5d 0xcc45744338066 0x118e019849a8877))) (q (q (w 0x2ce2232c03316b5 0xcc324448d8066 0x1286019864c8937 0x1252257c0330e29) (w 0xcc09544958066 0x12c6019860a8257 0x1cf2259c0330e45 0xcc09a44b58066)) (q (w 0x13360198a7c826b 0x2362123c033048d 0xcc48444d38066 0x13d6019897289c7) (w 0x25b227cc03310c5 0xcc03345058066 0x13ee01984fa80cf 0x25a2289c0331265))))))) (q (q (q (q (q (q (w 0xcc4e645158066 0x14de01987948a4f 0xe8229cc0330ecd 0xcc50b43a18066) (w 0x156e0198a248a77 0x1bf22b4c033126d 0xcc44b45718066 0x161601988e48b03)) (q (w 0x3922ccc0331259 0xcc00d40e58066 0x58601981608037 0x8ea2cdc0331221) (w 0xcc094423b8066 0xcfe019833e8253 0xdba2dac0330bf9 0xcc0b4436f8066))) (q (q (w 0x8d6019823482d3 0x11320e3c033038d 0xcc544444d8066 0x175e01987968b7f) (w 0x238a2edc0330d59 0xcc36a45e58066 0x17f601987028bf7 0x4ea302c0331241)) (q (w 0xcc475413b8066 0x168601985a08c0f 0xd2305c0331009 0xcc02c40358066) (w 0x38601980e080b3 0xa62113c033044d 0x2d8c14f40338066 0x26604c884c8533)))) (q (q (q (w 0xb561a982d50681 0x2632308c1110ca1 0x3541ca46238386 0x4260848282872b) (w 0xe5a0eec17b03b9 0x219c44d4397800a 0x8423846498116 0x19361c081170aca)) (q (w 0x100c1c0803f181d 0x1e1422883a28ca3 0xf9c256867f013e 0x11c4201828f065e) (w 0x165405f43a38702 0xa9c16582188cab 0x17542d981450597 0x195e4e880bf0b26))) (q (q (w 0xe8c01f83810ded 0x47c1d4889e8cb3 0x42c328864d0012 0x1ab61d1810d0762) (w 0x2b0c28dc51b0a0d 0x1ab4196854b0982 0x19641c0803f008a 0x1944004810d023e)) (q (w 0x19341d8810b0746 0x152e1e685be823f 0x213c1e386518cfe 0x43401f8bed023e) (w 0x47e1c0864d0746 0x57c350877f0c29 0x10e20afc00502b2 0x2042b286f70042))))) (q (q (q (q (w 0xc1400d868f0d42 0x57c1c086770466 0x2b1c29283c68043 0x57e0cd80830eb2) (w 0x57c1f580210cc9 0x861c0811f0952 0xc1605f85d50835 0x20621d1c3eb12e2)) (q (w 0xfc305817f1466 0x47c00483a300aa 0x57c05f85b30cee 0x47c25486850702) (w 0xf9c09d43a38042 0x6400a867f0872 0x15dc519893b0cba 0x197c4ef817f01d2))) (q (q (w 0x15404087430c16 0x2fc2d983eb005e 0x277c2278b568033 0x25c43b1843b0852) (w 0xf2c1e38749079a 0x173412782570032 0xbc40ed870b14be 0x131c1f583a30cde)) (q (w 0x47c254815f0cee 0x1bd200cc0210702 0xd0c045833b083a 0x8431980188043) (w 0x197200cc4f7023e 0x1a22017c6650ca6 0xbc2b886a10ca6 0x56c1e686770a16)))) (q (q (q (w 0x227c0ae84ab0142 0x18cc40c80e7021a 0x92c32684bd0042 0xe0400483eb0032) (w 0x50c33a4019823e 0x1e1c2e54021965e 0x27fc29c402f819a 0x20c4d6835a823f)) (q (w 0x28f4369415d8702 0x1c456d415f8d92 0x126a038caf70102 0x2194127c4730142) (w 0x10400c800908de 0xcee1c084ad15ee 0xcbc4e186c3060d 0x1c457b8055051e))) (q (q (w 0x11cc1f3833b0cfe 0xe04238846f083e 0x2bdc04086750032 0x56c070867480e3) (w 0x12f4424840507d6 0xe041258ac315ea 0x45c01f810d01ce 0x145434440e180e2)) (q (w 0x2264215866c8497 0x164c125859b0cde 0xcbc1e68271012e 0xf2c0ad83c70e5e) (w 0x641c0800507d6 0x47401f810d01ce 0x3842608071022e 0xa82070c15d0cee)))))) (q (q (q (q (q (w 0x4345f6415b84aa 0x19d2125c071022e 0xb4a138c071022e 0x2cc434686bf05ea) (w 0x3341d6428f8cee 0x434073815d051e 0x19fc138824b023a 0xfc1c080e1109e)) (q (w 0x118a0aec01900e2 0xbc1f3872508e6 0xf2c19780e7019a 0x9c412583c7079a) (w 0xe040ae884f0cfe 0xbe0708071007e 0x1afa070c6550289 0x142c017868d0ca6))) (q (q (w 0xf34125815d0a0e 0x43401f811d078e 0xe0400c8071008a 0x64615800a8033) (w 0xfe1da8436805f 0xf4414281f9035d 0xd4c25988ed09c6 0x862022c1630b7e)) (q (w 0x166202ec23300ba 0xc6c157407185d2 0xa72086c7b10f72 0x57615d85570a5a) (w 0x15ca125c36d09f5 0x128427182fb057e 0x9c60ed85cd0826 0x202a142c0750ff5)))) (q (q (q (w 0xa3e15482d1056a 0x10d414ec5ff012d 0xbd63b284968543 0x4a617e81290941) (w 0xc6e19a8a99012d 0x19da19dc0d1093d 0x1324298438194a6 0xed63458a2c8747)) (q (w 0xfae41c85c50c09 0x10ea0d7c1af0aa9 0x17bc1e783b90726 0x277c5774393812e) (w 0x11e427a43b9845a 0xbb40d482388837 0x18142e0875105d6 0xa44143847485db))) (q (q (w 0xa4626c801c850f 0x11220fbc1f70a21 0x8aa20fc44710ce 0x22a21cc2290fe6) (w 0x34420044478896 0xf161e286768803 0x19da037c06f0ced 0x9241a0444f8486)) (q (w 0x127e10b80be88c7 0x91e1d68951048d 0x12ae01b803909f5 0x19ca0ebc1d70ced) (w 0x82c33b44ad8252 0x13ee15a85988417 0x19da283c8350ced 0x17fc01f4135826a))))) (q (q (q (q (w 0xfe2148097055a 0x3ea135c26b0ced 0x10d2160c2c10602 0x1c042be878502ba) (w 0x10c6389843082bb 0xd64b2803511bd 0x4c018839906c1 0xab418385ff06a2)) (q (w 0x10a404b8537075a 0xc628986768027 0x17fc18683510671 0xc3604b83070852) (w 0x1aa4351840d0d4d 0xe418d43398d4a 0x291c0db8061028a 0x1e142f685eb07a2))) (q (q (w 0xc1c21480cb0b2a 0x141405f809f074e 0x2a8433b4061866a 0xd860738580836f) (w 0x13842ac8719147d 0xd62288034881b 0x182282c4510641 0x19fc35086cb0d9a)) (q (w 0x8f611e84d480c3 0x13c226ac4391459 0x1144009451392ba 0x145620989da8027) (w 0x13560cd83b509a9 0xece21d83b30881 0xad4296c0a10b31 0x13522acc2630a73)))) (q (q (q (w 0xeb40a280c300aa 0x19ea2b2c0970b26 0x1d522b8c56501ee 0x15c436787a11112) (w 0x6ba2b8c0bf0baa 0x138c45481af85f6 0x28ec30285430826 0x25c3b280f714c2)) (q (w 0x76c31d80bf0baa 0x51423c83b28ae7 0x15cc1d9c0970b26 0x4fc4c78603098e) (w 0x112c2eb45738ae2 0x4b45f083d30b03 0x18140fc860705da 0x19c15d88a904a6))) (q (q (w 0x15c42b986cf0d8a 0x1d942f78593098e 0x2fc2e185d5012e 0x1b410781db0c76) (w 0x8ec4618b9280cf 0x85c11884790642 0x25c3b288751152 0x2fc033867700d6)) (q (w 0x17f40c6412d80da 0x1694273854505d6 0x15bc31385e113b6 0x8c400a85790ad6) (w 0xdcc00b89c08477 0xb3425d85e70aee 0x8ec3058253843a 0x3cc0778231045e))))))))) (q (q (q (q (q (q (q (q (w 0xe4c0e387370596 0x4b43b586cf1152 0x16cc033867700d6 0x164c2f787650baa) (w 0x263c04b80bf0c6a 0x19e1d884c7027e 0x11dc0cf86170ce1 0x4b417c834a825b)) (q (w 0x66c13188c71276 0x4cc005412d88ee 0x250c58282f90d9a 0x11dc04b876501ee) (w 0x263c30183b300ce 0xfe41d54133827e 0x250c36984f10932 0x3dc078887508f2))) (q (q (w 0x19c09983b301e3 0x1d9409f898f0c06 0x67c3664133812e 0x2ea407880c30642) (w 0x4cc33b81c7094e 0x19c04b85930eca 0x3c609f8a1280cf 0xee2033c68100ce)) (q (w 0x30c1c3413396ae 0x13544628624859b 0xfa415a871085d7 0x22442c785c700a6) (w 0xdce17883ea85db 0x3dc17882cd05d9 0xbb602a81fa859b 0x28e42b2836f0ced)))) (q (q (q (w 0x19fa1b7c067027e 0x11e41838387888e 0x1b021b7c36f006a 0xc7a1dcc6cb147a) (w 0xbb407243e99476 0x22c22583e90ede 0x19e44d0867a81cb 0x17541dc80e50cfe)) (q (w 0xdbc04b80bf0b26 0x19c33e40e580ce 0x1c7c166867680cf 0xbb643d889a859b) (w 0xe0c2c3820702f9 0x14f2103c4770012 0x1084196833d09d2 0x22c103800b04da))) (q (q (w 0x229c4d8896710e2 0x1a5c3e4420788ee 0x20e0d9800b0106 0xd2219ec6cd1285) (w 0x20741ff889b0186 0xb3433d4349879a 0x22c44287d4859b 0x22c05b844b0692)) (q (w 0x19c072867b01ee 0x3345e2805280cf 0x19ec166867f0cf2 0x154305405380ce) (w 0x19e26f83c902fe 0x20a029c0530d01 0x1032041c3430f02 0x28cc4c0844b02fe))))) (q (q (q (q (w 0x3c402940b78116 0x90c02683a480a7 0x19da026c3df00fa 0x1b3203ec1c70aca) (w 0x19fa072c44b0116 0x3c622584510116 0x16c0b08915082d 0x17bc365866500fa)) (q (w 0x66c175405b812e 0x148c3d9874682c3 0x8a40a681e50016 0x89c02a82b50f92) (w 0x66c0b080c3055a 0x94a0a6c0bf027e 0x17bc07980ef0476 0x2fc2d982ad012e))) (q (q (w 0xe4c0e3822f0462 0x195c11986671152 0x16c0a686771496 0x76c4c7860f0c6a) (w 0x13bc22c84c7027e 0x120c230405b80a6 0x6bc154414d879e 0xad42a18413054a)) (q (w 0x586263824307c6 0x1a3c05084870935 0x14445ab84f48337 0x8c4117841313be) (w 0x19dc44a82170726 0x4fc36588a902c2 0x183c05f85d509de 0x1d520b0c1db0c76)))) (q (q (q (w 0x175412183e3056a 0x84e10982d283cb 0x104c24d85970ac1 0x8c411782f10a86) (w 0x2fc2d985d50596 0x1e82113c1db0c8a 0x8a60328b890a2a 0x89e05f85d5044e)) (q (w 0x51417882130f41 0x5840f28677044e 0x13bc02d80bf0b2a 0x16542f7858080b7) (w 0x58605f80970852 0x6ba0f2c227038d 0x166431d845505ee 0x150c51d81db07d2))) (q (q (w 0x32422a8b72835f 0x108c1ed80f301de 0xbc42a183731322 0x16c33d86790576) (w 0xad415e813280b7 0x11418383d1042e 0x4ce26385bf017e 0x84e0c680370439)) (q (w 0x4b433b88950265 0x28ec0224133827e 0x37c33f86cd0266 0x4ce02d8053098e) (w 0x8bc0228b89108d 0x71c32b80cb0462 0x89e228806b007e 0x4cc263812d0cee)))))) (q (q (q (q (q (w 0x16c02980df0cfe 0x2cb4228803e825b 0x14c06f867f025a 0xd441fd403f80b6) (w 0x276c4ef85f516ae 0xc2c15e85ff08fe 0x16fc47689650f42 0x19f202dc45105e2)) (q (w 0x1384371403f807e 0x244c01783cd1366 0x11cc050874081bf 0x19fc228854301be) (w 0x37e01f805301ba 0x134402a83cd06c1 0x184c2c88916825b 0x37433f80cd02ba))) (q (q (w 0x4ce1bf80e50d7e 0xbc4121c4510e81 0x26bc017847304a7 0xb2e1bf80dd0cfe) (w 0x244c017812d08dd 0x19fc129845108e6 0x37c09982cb01ba 0xbe01f805306fe)) (q (w 0x250206fc0cd02b9 0x2344005840b10de 0x6401784770bd2 0x1f2017c053007e) (w 0xba01fc67301d2 0x13c2017c13f1426 0x4b60ed80e98c1e 0x1b341f441338cfe)))) (q (q (q (w 0xca4316859c82bb 0x11b421e884284a7 0x159446385df01ce 0x6a451542cb8952) (w 0x182c07980ef0e86 0x79403e806b094e 0x2fc2d98295098e 0x98400a82ac80fb)) (q (w 0x276c12b82291712 0x1e84209869d05a6 0x1f436e81cf05e2 0x19da03ec1db0b9a) (w 0x14c127807d0596 0x1ecc1a541e5805e 0xf433b82b5118e 0x79446784e100fa))) (q (q (w 0x19ec25481db0c76 0xc9c129403d805e 0xbc2548053007a 0x6bc2e0403d849e) (w 0xf4c0b0407d8d7e 0xbcc15f823882c3 0x6be2a187550826 0xe4c07980ef0475)) (q (w 0x1ac253860b038e 0x17344548161035e 0x16cc0ed86450c1e 0x57c03e87a1017e) (w 0x76c2e684c70772 0x6ba03ec02f007a 0x173411385bf07a6 0x5743d081db0c8a))))) (q (q (q (q (w 0x1f433f83b902be 0x131c01e81db0b9a 0x11fc317403d805e 0x4fc509803c80fb) (w 0x17842298a50807b 0x6320aec14d1152 0x19430e848d0b4e 0xafc1ab832482bf)) (q (w 0x150c18f847f0aa6 0x39418384290732 0x6be0ed863b098e 0x26c400c83790015) (w 0x195c0af84a083cb 0x15841ab862e82bf 0x150c3d0847f0aa6 0x76c322863b05e2))) (q (q (w 0x1a6c23542278732 0x1594120832f01ce 0x25c2ff8019118e 0x57c2f882608453) (w 0x1d540e782bf057a 0xcbc4a585370196 0x89c114867700ce 0x16fc27883cd08e6)) (q (w 0x16cc2ea84c708a2 0x17fc0ed860f017e 0x19fc0d78295012e 0xbc254803d03ca) (w 0x151c358415f80a6 0x18141a984b303f2 0x1afc51d84290b82 0x2da0d7c4c701ca)))) (q (q (q (w 0x19e205bc6790576 0x2dc33f845101be 0x57c0d7809f0952 0xf401780bf0baa) (w 0xbb201ec13f1426 0x1af205bc019080a 0x2c539840b04da 0x37e00c81b304c6)) (q (w 0x98c5398287058d 0x10c4189415f880a 0x21dc04d80c30896 0x11cc4ac84890916) (w 0x26e20288ff06fa 0x1ed201fc03f0cf5 0x1b7452a88570aca 0x19ec017813f007e))) (q (q (w 0x19dc04d867c807f 0x14c017803f02be 0xbc4476402f807a 0x26e13182b5007f) (w 0x116404d805b0ced 0x19ec01e805300b7 0x4fc509802f0cfe 0x16f414c8750805f)) (q (w 0x15f411c815d0352 0x58417b81f90eca 0x17044768965013e 0x11204dc6bf0d96) (w 0x28ec04d867f0d9a 0xf401784c70d96 0xaec01f4045841e 0xbc022803f8cf2))))))) (q (q (q (q (q (q (w 0x39c40f867e808b 0x129c0e382790186 0xfc36586bf1476 0xf402980450cee) (w 0x149a017c163005e 0x19ea01fc3ad01ce 0x14c05b867f00b6 0x4fc509803d005e)) (q (w 0x226c06182d4808b 0x19e4202844b0576 0x2cbc01f405b8116 0x4fc02d867f08a2) (w 0x1140178053007a 0x150c2a9402f82c6 0xfe0d880b8807b 0x2e02022c0770171))) (q (q (w 0x17a405c80450ca2 0x1a5c1154053897a 0x114c486405b8cee 0x11e42d083211152) (w 0x183c36786cb0a86 0x7da04dc1db0c8a 0x15844eb82d3057e 0x57417887550826)) (q (w 0x183c2e68543029a 0x27aa05bc1db0c8a 0x2e400680b71486 0x2de0ed86450136) (w 0x25c30480f70765 0x3dc51e86c481ef 0x173404d80b70772 0x1a4a04dc02f03b6)))) (q (q (q (w 0x39c053846d04b2 0x7a40de84a7038e 0x11400280db0cee 0x11625e82950172) (w 0x1afc51d81e30bb5 0x57420985bd008a 0x1b4436580610a86 0x18ec30785cd027e)) (q (w 0xbc04f863703b6 0x158c03e8560808b 0x150c0a682f10f42 0x191430784ef1152) (w 0x120c5d3406183b6 0x158c03ec561057e 0xbc43aa87a10826 0x173427780611096))) (q (q (w 0x2e9a030c1db0c8a 0x11205bc561057e 0x13bc04d837b00c2 0x2432022c02f097a) (w 0x1684190845308aa 0x1860ed864508f2 0x155427a84e517c5 0x28ec28584550c0a)) (q (w 0x14c28083e90d7e 0x150c03086cf06fe 0x173427784bd0da2 0xc2a029c1db0c76) (w 0x1e843aa841300fa 0x19142e6854305e2 0xbc277805303b6 0x14143404045808a))))) (q (q (q (q (w 0x143411a83d880a7 0x57413884f50876 0x16f42db85e316ae 0x10ea03ec5b90b76) (w 0x2f8c22986390736 0x262c1f4855505f6 0x96414a82bb0c0a 0xc3c29880b100fa)) (q (w 0x187c31b86290826 0x263c2ea87650c76 0x25c21981db013e 0x1b444f380bf0a86) (w 0xaf405b407d8da6 0xc2c2cc86450906 0x26e17881db0f42 0x2e205bc2250ced))) (q (q (w 0x2e5c52f40f796ee 0x7f404d80f70cee 0xad415e82bf0ac2 0x1e842cc8645045a) (w 0xbc405c800d03b6 0x1b1c187877481ef 0xaf415f82f3150a 0x187c241847f0576)) (q (w 0x166404d863b0c8a 0xbc40ed809f0616 0x1f42a180f70a86 0x11609f802f008a) (w 0x18e203ec60d0551 0xd7433d409b88fe 0x207c06d80b881ef 0x57e15a83a0829b)))) (q (q (q (w 0x2e40ae800d0af1 0x1d603a867682c3 0x19ec178815f0b31 0x112c12340f781ee) (w 0x19ea0afc4790642 0x6a60ed85cd0f9a 0x277c13840f781ee 0x104c02f861d0ad6)) (q (w 0xef20d7c1db0b9a 0x5320d9c4a30722 0x32c0d9414d81ce 0x1a740f981748367) (w 0xc2bb85b904b6 0x1e840d680130196 0xa541788599057a 0x53433f80ef01e6))) (q (q (w 0x19ec07b8045005e 0xaf4054854c8007 0xeb437d82d3035a 0xbc414a87a10b32) (w 0xe022867b0006 0xd0415680ad01f9 0xe00181a8805f 0x183c22f89191285)) (q (w 0x11e42c7858d0c06 0x3be02a8144808b 0xcc2001c1630005 0x211433b40d381a6) (w 0xbe01783ac81e7 0x3de1e589f50e71 0x1c5c01b81f30b55 0x31406481410b62)))))) (q (q (q (q (q (w 0x506239843a81fb 0x39636780e50641 0x1d9418384f1070d 0x150c030414d812e) (w 0x6a619e86ce82c7 0x2408b83851031 0x78e52184f0835b 0x796225808b0d05)) (q (w 0x19f20f9cbf30e35 0x1eac33e40938126 0x7960f2874483ef 0x19da0ccc1990ced) (w 0x64433b419d833a 0x21604286768323 0x7b2047c20f011d 0x78433b41ed841e))) (q (q (w 0x1fe03f867683c3 0x19da03cc0790ced 0x64c33b41f98442 0x7f610f86768327) (w 0x19da10fc7d30ced 0x217c33b42218bee 0x89e1078642844b 0x7a2114c9cb0ced)) (q (w 0x218433b41e9841e 0x8e614586768457 0x18aa0d0c20f0341 0x83c51b423b841e) (w 0x91e53486768483 0x19da127ca030ced 0x2b1c33b4253956a 0x9863d6867684b7)))) (q (q (q (w 0x19da136caf30ced 0x2c3c33b4271928e 0xa2e557867684f3 0x19da14ccb250ced) (w 0x1fdc33b42bf96a2 0xb3655186768597 0x19da16ac9f90ced 0x2ddc33b42eb9642)) (q (w 0xbce5e1867685db 0x2102192c20f11e1 0x83c4474331841e 0xd2610785e8867b) (w 0x19da1a8c36b0ced 0x1d7433b43578f4e 0xd861fa867686bb 0x19da1b5c51f0ced))) (q (q (w 0x1ea433b436f960a 0x3ee07d867686e7 0x19da1bcc20f0ff1 0x8dc33b412f825e) (w 0x49e0938676846f 0x19da1a6c34d0ced 0x1fa433b437d91fa 0xe465b48676870f)) (q (w 0x19da1c9c20f0c35 0x22e433b439993da 0xe863b086768737 0x19da1d9c20f1339) (w 0x159c33b43b99292 0xd1e1a38676877b 0x19da1e5cb1f0ced 0x27f433b43cf938a))))) (q (q (q (q (w 0xf6e494867687b3 0xfca1f1caad0ced 0xd5433b43e9841e 0xfae234867686ab) (w 0x19da1f9c4cf0ced 0x224c33b43f58ff6 0x806100867687f7 0x19da1cbc3970ced)) (q (w 0x84433b440d9146 0xe561ca86768423 0x19da17cc2f90ced 0x1aec33b4423976e) (w 0x98e13186768863 0x1d5a216c42d0ced 0x177c33b443d841e 0x11663ad8676888f))) (q (q (w 0x19da20ac4150ced 0x234433b445f900e 0x8f611e867688c3 0x19da1d2c3a50ced) (w 0x1ccc33b44699176 0x11fe47c867688d7 0x19da245c8c90ced 0x22433b448d9446)) (q (w 0x4f609e86768113 0x19da0ecc1d90ced 0x7ac33b4297852e 0xb06160867683d7) (w 0x19da07fc20f01fd 0x9d433b41498292 0x10e621c867684eb 0x19da142c2850ced)))) (q (q (q (w 0xed433b449994ba 0x3e610780f8876b 0x19da107c5590ced 0x3dc33b44a389aa) (w 0x20e041867681ef 0x19da06fc0df0ced 0x13433b407780ee 0x12ce0018674809b)) (q (w 0x14b225dc2f10b31 0x2a267c06d0576 0x1d9439044d19536 0x261a272c5d309ab) (w 0x28041ce44e7820a 0x29b44e4815703f2 0xccc0be813d07e2 0xb54005828110de))) (q (q (w 0xdbc23b825305f2 0x112c183413d88ee 0x4ee197813a8667 0x982092c0790249) (w 0x15d21b7c803091a 0xa6c14f82f70462 0x76c2e682a909c6 0x88a1cec0bf0b86)) (q (w 0xfac17942239186 0x1400381990382 0xbce26786788383 0x200c17983d90945) (w 0x6402d43eb8966 0xd3c3ef405b8e1a 0xfc605c82f2869f 0xbcc25983d90382)))))))) (q (q (q (q (q (q (q (w 0xdf205bc2f3016e 0x2ec4528287031e 0x9840e0800b04e2 0x63e40183d906d6) (w 0x117a0e0c3eb016d 0x48c0e0870d0006 0x882138c0b705e6 0x24ec138825b0a4a)) (q (w 0x70425489011466 0x70617980b70246 0x10da0c7c18f0ce9 0x1d1415285cd0bf2) (w 0x16c061822d065e 0x12cc401836f1772 0x63c06f80830cfe 0x98c15a81230006))) (q (q (w 0xe17980b70382 0xa02dc73b0171 0x293c47b400380da 0x5a2041c0d500e6) (w 0x18c423d80ed14f2 0x1d942c582ef0e3a 0x2de0ed85cd012e 0xf2401582f1051d)) (q (w 0x6a408284ac81bf 0x1bc40738087007e 0x1d9425983f101aa 0x37a01fc2f3012e) (w 0x35437880e70a96 0x12cc04381b10cfe 0x160c0ed85cd07e2 0xfe01f82f3017e)))) (q (q (q (w 0x133c01f805b0cf1 0x19c1b38a2e807f 0x16e0e783430eee 0x103c4a084d71085) (w 0x203400583dd0226 0xc1a4801906fe 0x19e259803f0b3e 0xb1c0288ae70181)) (q (w 0xddc0df817310ba 0x2ec40e819702a2 0x53c3248843062a 0x36444d841d1832) (w 0x12cc01f83430116 0x14c33f405180ce 0x146179806700a2 0xfc00180f9040d))) (q (q (w 0x1992028c2f300a2 0x1ec4558233128a 0x33c0898af900aa 0xc05f85b30016) (w 0x12cc01f859f00a2 0x1a12029c01905e6 0xc34340406780a2 0xf34072805b0cfe)) (q (w 0xe3421485b30c52 0xec40788067017e 0x14c01f84c70006 0x102c2a786e680a7) (w 0x26cc2908a4480cf 0xfc00c80670016 0x30602982f30966 0x61a06fcbe90299))))) (q (q (q (q (w 0x20454a83c90186 0xad41628bcc8103 0x20400585490f16 0xf34522805b0cfe) (w 0x17fc2d98629151e 0xe34072814d0852 0x3c406f8097017e 0xbcc01f80510006)) (q (w 0x1b406080530966 0x29343c5800a8007 0x21c06b872c807f 0x18fc3bf841480a3) (w 0x1894091866101b2 0x14e001807701b2 0x16e24284810ee9 0x101440f88ff0efd))) (q (q (w 0x45c618407781b2 0xc31f80528103 0x306042800a80a7 0xa1206fc0d50931) (w 0x2e842e440e5888e 0x3b63d0841305e2 0x2e2072c0e50171 0x113c5dc82f30332)) (q (w 0x2e2078c4b300f2 0x149c0618157010a 0x1d1404980f9820a 0xbcc00180530cfe) (w 0xc307872080a7 0x14c0a6c1db0227 0x16fa029c4b301e2 0x1b7433780f187a6)))) (q (q (q (w 0x191445480ec829f 0x1b043a685cd0c1e 0x3b600184cf0d7e 0x73412b816117e9) (w 0x30d416982d1060e 0x28433d846701ce 0x35452781e900e6 0x27443b280b9000a)) (q (w 0xc25e80bf0b06 0x5a611d815682c3 0x41407f80b901aa 0x27443b2816103e6) (w 0x12cc02980ed0006 0x19ec24e8a5e82c3 0x293c03980e70d0a 0x1a620c3c0b901aa))) (q (q (w 0x1a420c7c66f02ca 0xb3a0b2c66702ca 0x1974177863111f6 0x63c0e7816500ba) (w 0x160c2d981db0b9a 0x5a202ec003017e 0x35433d805d020a 0x5840c380b9000e)) (q (w 0x176259805301da 0x53407680830171 0x14e259805300ba 0x1e41fa81230cf1) (w 0xb1a02ec4cf0966 0xfcc06c8299076a 0xd2a076c4a9114e 0x14a41f283631256)))))) (q (q (q (q (q (w 0x1f0427588a709fa 0x210c0be890306a2 0x89400580cf076a 0x12cc2cf8003085a) (w 0x17417980ed0246 0x17602984b30006 0x167c01f85fb0335 0x19cc02982f30966)) (q (w 0xbcc029859f007e 0xc1433140ed8966 0x19ba0b0c4cf0d7e 0x5fc455860b0466) (w 0x3643a7862500aa 0x2fbc2df41658b66 0x2c55b81650cfe 0x7cc239810501fe))) (q (q (w 0x2fc307871b0cfa 0x584001867b0e9a 0x3b425981610b3e 0x19ca029c05300ba) (w 0x17633d8681016e 0x14c0ed80ed0225 0x12d4348405380da 0x8bc15e805a816f)) (q (w 0x1c742cc83070462 0x36440f405b85de 0x2c15a8ac481db 0x55c021867b0976) (w 0x149c23980c308de 0x414076867f060e 0x12cc00180ff00a6 0x1d1433f80f902c3)))) (q (q (q (w 0xbcc082805301da 0x14e460040ed8966 0x12cc17980d9080a 0x19ca07cc0530006) (w 0x1d14309405b80b6 0xd5c31e80c30092 0xbb4136877f00fe 0x12842cc822d056a)) (q (w 0xbcc07c867f00ce 0x41605084b300a6 0x14ec05b83d100b5 0x41400187450cf6) (w 0x44a02dc0f901da 0x76c02d80b90106 0xfa02dc4b305e6 0xbca01fc4b30106))) (q (q (w 0x20e029805b041e 0x1dc041874502c1 0x12cc179805b00a6 0x2de3a285268107) (w 0x304c04081170186 0x166430782b5092e 0x284033800303b6 0x14c03b867f0106)) (q (w 0xe25982f300b6 0xbcc001803f0299 0xe036800300ba 0x1774268403f8592) (w 0x1ae4100837f01ee 0x6dc25e810b0006 0x14e00183b106fe 0x179202dc2e90395))))) (q (q (q (q (w 0x14ac3f0405d845a 0xc4f282e70472 0x1de12f800280cf 0xa041c2650005) (w 0xbfc00140a184ce 0x3e60ef800281db 0xa082c1e70005 0x123c00141138d72)) (q (w 0x47608e8002822f 0xa08dc11b0005 0x464001410f821e 0x45608a80028233) (w 0xa0a6c2db0005 0x44400141038206 0x41e08380028223 0xa0b0c2df0005))) (q (q (w 0xb94001416585c6 0x61e170800282d3 0x7520c7c2e70005 0xfc12e419b807e) (w 0x6de01f82588353 0xa0dfc03f03a5 0x75c00141c18f62 0x7360f080028397)) (q (w 0xa0e7c26f0005 0xb5c00141d384d2 0x75e180800283ab 0xa0efc2d90005) (w 0x87c00141e18f4a 0x7a63cd800283cf 0xa0f9c4c50005 0x8a40014207844e)))) (q (q (q (w 0x87e4188002841f 0xa110c3190005 0x8e4001422591ba 0x8a63f58002844f) (w 0xa11cc24f0005 0x141c001423b894a 0x95e3f78002849f 0xa12cca710005)) (q (w 0x1f14001425b92ee 0x97e39a800284bb 0xa131c7cb0005 0xfc232426594d6) (w 0x9a63f3800284cf 0xa136caf10005 0x203c001426f8596 0xa1e412800284e3))) (q (q (w 0xa147c2cd0005 0xbac001429996c2 0xaf64158002854b 0xa164ca350005) (w 0x20f400142cb8ee2 0xb3e1988002859b 0xa168c33d0005 0xd7400142d3925e)) (q (w 0xb661b9800285af 0xa16dc7e30005 0xa0c001405780ae 0x4d609a80028507) (w 0xa07dc0fb0005 0xde400142df976a 0xb8e426800285c3 0xa172c3990005))))))) (q (q (q (q (q (q (w 0xda400142e79166 0xbb640b800285d7 0xa177c39b0005 0x22f400142f19102) (w 0x52e0a5800285e7 0xa17fc8590005 0x1bfc00143018766 0xc60188002860b)) (q (w 0xa186c81b0005 0x19040014319937a 0xcf64f080028663 0xa085c10b0005) (w 0xd1c0014349877a 0xd5e1e78002868f 0xa1aec8370005 0x219400143698922))) (q (q (w 0xdbe42a800286d7 0xa1b9c88d0005 0x1ebc00141a38346 0xde6434800286ef) (w 0xa1bec53f0005 0x7c001438d90d6 0x7c60f88002803f 0xa1ccc3fb0005)) (q (w 0xe5c00142018402 0xe6e01f89a6872f 0xa108c2110005 0x21fc0014395872a) (w 0x4600880028767 0xa105c20b0005 0x191c00143b58c9e 0xf3e2188002877b)))) (q (q (q (w 0xa1e8c9e50005 0x42400143d394b6 0xf6621e80028213 0xa1eec4590005) (w 0x11a4001423d847a 0x826104800287cb 0xa1f5c48b0005 0xa5c0014195832a)) (q (w 0xfc63db8002852f 0xa160c2c10005 0x4c400140998132 0xfce41680028263) (w 0xa1fdc79f0005 0x9ac00141a5834a 0x7760ee800284d7 0xa086c10d0005))) (q (q (w 0xfc01740038c22 0x3f601f80fc805f 0x5f201fc03f0739 0x2a1429a439d969e) (w 0x101606280a90156 0xf44127c24f0739 0x3de1b380f6881f 0x296052814d11a9)) (q (w 0x8211fc23f07c5 0x1a32010c0bf0b2a 0x2a6c0d843e38252 0x16c0c344158022) (w 0x11b41e68140883b 0x5061a283fd0792 0x22d21a2c8f507b5 0x14ba1e4c67f08a2))))) (q (q (q (q (w 0x12b21edca850a86 0x1074218c0e7021e 0xa7614e83c8883b 0x2f410f84730259) (w 0x87c43e81bd0cfe 0xf7446b80bd04ca 0x10740ea814d039a 0xdd40a0832c825b)) (q (w 0x174294414186b6 0x50433f85bf079a 0x20ec28b817909da 0xdd4089800704e6) (w 0x5340968a9b06b6 0x15a202ec23d083a 0x1f841f3812d8a86 0x9240e6811300ba))) (q (q (w 0xa7202ec41d029a 0x1f84052814187ce 0x17408b80fb068a 0x130420e814d03aa) (w 0x128202ec113039a 0x63c1748347045a 0x4dc05140a582c2 0x842051c3030272)) (q (w 0x6e405183e10912 0x240c0be821f03de 0xdac1e888c5017a 0x24a051c26b05ca) (w 0x43c1528093889e 0x17411e80a50146 0x175415340a380a6 0x4e430c84968273)))) (q (q (q (w 0x113c005826f0cfe 0x43c08d8347045a 0x5840c7834905d2 0x64413683988273) (w 0x240c0be81ef10e6 0x28c09c80a1039e 0x14e02e823d00a6 0x21f41c383bf0291)) (q (w 0x240c0be839d08e2 0x19c1e8818f017a 0xf8a051c23d06d6 0x39c08782a5116e) (w 0x14e029805d0146 0x3cc02181410449 0x18f40c8800b0402 0x73c481817d03de))) (q (q (w 0x17402980a50142 0x113c1d24053847a 0x14e509805280bb 0xb8c1ab84bd052d) (w 0xaaa050c11305d6 0x96400583b50332 0x1dec12d81610606 0x28408e811b054a)) (q (w 0x286089835105e2 0x14c051c4150171 0x1ef41248810814b 0x27c31b863f07ba) (w 0x2840e687e107ce 0xba427d83148273 0x4e4429800705ae 0x4e605081cd0fc2)))))) (q (q (q (w 0x4e609c844703dd 0x5060e082710e0d 0x96c0c382e90941 0x4e4116877b11ea) (w 0x284c05084c10282 0x2a050c053014a 0xa2c15940a5882a 0x21cc0a683dd0332)) (q (w 0x24c02980a10236 0x46c052810f17da 0x14e02980a1023a 0x2a6c211802b0fbd) (w 0xac428843e8127 0xae00384d91772 0x93a050c249030d 0x8841e8800b1536))) (q (q (w 0x47639681a4814b 0x38602a80e10ce9 0x1b1c36288b10d81 0x50641182388273) (w 0x8e20a6c5c10d3d 0x4720a0c141044e 0x9aa022c04501de 0x50c0a380e700aa)) (q (w 0x1554241809a81df 0xbdc3c887010abe 0x1f42e785d105f6 0x1ba42a182bb0062) (w 0x7d8d8a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,103364764524658),(8,117661637206151),(9,47830903545878),(12,14698537099),(13,25840670990353),(14,1058472920454586482),(15,1049439330035351702),(16,963870386418876442),(21,65894390061658394908844078),(22,13423141001),(23,222853085422588890237284614166),(24,1441281077133295648),(25,10551947481160811274251),(26,517963990765404191),(30,206715904393304),(31,34456452142077007930638368),(34,319903644571791598959950629561909763104794),(35,8043600134497370824751),(37,995415378846400626),(38,70729798219245426123612206),(40,118211392823431),(41,126458535329838),(43,846763050601955374),(44,247724370401951767),(45,12685066272),(46,8634008571686037889070),(48,63778788696096),(51,579422134675060176569446064174),(54,33),(55,93468220284974),(56,12684034080),(57,716157013214765191),(58,79724190687278),(59,12282405043),(60,87420906364974),(62,4766935775169386126367514763313184),(63,87420772114478),(64,986375739636064395),(65,12148170899),(66,87420772081710),(68,127007485648942),(69,127008090284239),(71,7600707155339020124207),(72,995410979054829682),(73,70730204160213833235882030),(75,428),(76,100616723734642),(79,420),(80,12617728051),(81,126457730228270),(82,7637717743124064649262),(91,8080637759273274966038),(92,15436537990),(95,432),(96,716152614698434606),(105,8486470661088258187378),(110,1058472920723677391),(111,824246703410438190),(112,86871015424026),(114,126456119304238),(116,226505570050080),(118,12685058205),(119,10552595981365210767382),(120,47834057670673),(121,8080642274971020574766),(123,69520872399636293499838510),(124,15772000427),(125,846769099258085422),(126,32040334496790677406572567),(127,7600882804521855770671),(128,8634121175972521050284),(129,10671595675),(130,15771984011),(131,10537361555),(132,8080520681630714650758),(133,12281856078),(134,103366442541170),(135,14698127515),(136,10671579283),(137,15771983918),(138,10671579275),(139,98415552807026),(140,14698143899),(141,14698111123),(143,55011954377971918168129566),(145,127005875298350),(146,87420771352609),(147,1044962121572474926),(148,2147721242),(149,5906038813),(150,7718191154),(151,1040455773166034990),(152,8670798477591716356242),(153,14362050592),(154,1441245343005392928),(156,7342801794834034015669378200551466),(157,109407246106646),(158,1058472916696317998),(160,71032730812578761410502702),(162,1288047087694594062),(164,8634121175972520992814),(165,7932928714642528886919),(166,819741996821512222),(167,8634004047191259930656),(173,11437499269896189689875),(174,224323995033632),(175,968323949811458074),(177,63229032882208),(178,12617859226),(179,10470162465),(180,103366039781530),(181,188572418891808),(182,118208171581585),(183,111833681743350910123655184),(184,118211392708743),(186,222104838832168),(187,1040449724912812182),(192,16443449533),(193,31131758528153741401669642),(195,12617924762),(199,11946770586),(201,127004935774254),(202,8523359626942741372974),(204,100616522227758),(205,1342130966025822218),(206,127004801294382),(207,1058472920454709362),(208,8523413684433464639535),(209,100614911615090),(212,1378164161628233746),(213,114363102060679),(214,8670956120620299018355),(215,1734138075160412020742),(216,968387731620216967),(217,3724368744993824620565539639617852106329964558),(218,100617193595030),(219,1378131176279400466),(223,1342097980676988938),(224,12282388594),(225,968389382498607239),(227,355810211233259546),(229,11611234350),(230,11476754478),(233,12282388627),(234,12685041835),(235,12684992669),(236,8670879542385613029422),(237,413),(238,1058445979601313907),(239,12684976283),(240,10671579270),(241,12987489725865827876896),(242,13892370521),(243,113811265773614),(244,12617924747),(245,127004935569454),(246,1053936882281431087),(247,96768433111086),(248,8375646061114745315443),(249,100616455241842),(251,12618608887587232473170),(252,94019452526638),(253,1040449725315268631),(254,97318256042030),(255,1058466322848080019),(256,1035941725963640878),(258,127558181560496),(259,128657021624367),(260,14429708334),(261,100616924880942),(263,8375614537016328380462),(264,1058440480902299694),(265,50184320121860138040179832348880232454),(267,15975096566455256473614),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(272,93468824330354),(273,472934040799256616),(276,120409141100703),(277,70730204160225929273098286),(282,44533509521425),(283,1040428280677720110),(284,8670987648019867975726),(285,134153036259442),(286,126456052424750),(287,92918464438318),(288,69823804979453883109654575),(289,517964540521447456),(290,981871590655615111),(291,87420973473838),(293,481939042305957930),(296,16443408573),(297,129207784284206),(299,12416622746),(301,100617327837352),(302,134155586691186),(303,103366375325810),(304,932332544376094766),(305,101167352037490),(306,120410080772243),(307,91284894117780385517895718),(308,134154512949362),(309,129202952192046),(310,129208053096587),(313,819754100241612915),(314,8523220008206661992494),(316,93468220309550),(318,127008761061542),(319,8043748803868984664179),(320,8671010164365583343730),(321,103366375071858),(322,91269196996654),(323,124257230577778),(324,103916131229862),(325,96767157788718),(327,101716369686574),(328,8671010166018608849031),(332,12147990675),(333,1396146674501828646),(335,1396146674501730326),(336,48384350765078),(337,3210003715041821712398),(340,175925887434784),(342,17594266599438),(350,120960977100914),(351,792726452680319022),(352,756691059396722734),(353,1515702),(354,30789479956497),(356,95117487751214),(357,10537361542),(358,986405975736017011),(359,8486326515110568149039),(360,1035946124077326383),(361,118209849516179),(362,127008760995886),(364,87421241876526),(365,846777345595490438),(366,100615985537169),(367,98967993155738),(368,1053940179675463727),(369,100616723710066),(370,129205233991726),(371,129204562944139),(373,129204562903086),(374,120960977617055),(375,98966717947950),(376,986388935117963421),(377,120960977551519),(378,15828234242537604964384),(380,127008760717358),(383,103366375194738),(384,1053962723153567791),(386,12617703571),(387,6174736416),(388,6107578442),(389,50581561671711),(390,8670789457197181001843),(391,13873563895874768879689),(392,522476936510504992),(393,10551893420373096783894),(394,116010826260627),(396,129205234032779),(397,463918595677175822),(398,175925618802717),(399,7718240312),(400,6107627552),(402,1053936882281472047),(408,120960977658003),(409,14563377184),(411,1585382527622414368),(412,569518312424578215683681878046),(413,1040451924875534483),(414,120410617757855),(415,15975272211790069760031),(416,30790016974870),(422,7932924208294592069678),(423,579425459663930110096941596806),(425,7785349176),(426,579425459663898571157533876270),(427,824257149509353518),(430,846764151456030862),(431,128107534688406),(432,129203019276334),(433,127007620407462),(434,1040455773166624969),(436,100615649935474),(437,819748601005752435),(439,15772434605),(440,111061144592477),(441,120409141166239),(443,109413688991858),(444,1040440377856041074),(445,129207784661197),(446,124259243548786),(448,8560329682881566801966),(453,121508719763600),(454,7896134315035445354610),(456,720663361889640494),(457,8486326530504804917295),(458,100615985356846),(459,87421308985390),(460,8670663344861400154158),(461,1992482575180009390086),(464,932333094467485742),(465,111829918476949987696984103),(467,424),(469,481935743771099215),(470,17594266632214),(471,71334740879533037279838348),(473,1017933376915955826),(474,129202750808110),(475,1040455772025577518),(476,127005002899502),(477,213311497658440),(478,968374535870046322),(482,113810863169582),(485,1040432681274720302),(487,1040432131183296558),(488,12148097178),(489,120408470012063),(492,65289927183379576785027119),(493,111834272426507672302010422),(494,94018043166766),(498,846761401334513710),(500,69823804979453883109933103),(501,819742552684912686),(504,100617327558790),(505,120410953302163),(506,91269197053998),(508,34457669766817254566592530),(509,120407194779790),(511,118211795902578),(512,972895731307503763),(513,120410819158130),(514,916146359717950851494646571027),(516,118211661160562),(517,120410684416114),(518,8523220006007638736942),(519,93468824289326),(520,8043748803866770071667),(521,21475270688),(523,1504245711217238030),(525,7718404187),(527,8043748798918967836787),(528,124259109585010),(532,5906235424),(533,517972787932479526),(534,129204227457070),(536,14698111008),(537,63779392733266),(538,1540279456911474710),(540,833264898251276334),(541,6174670880),(543,972895730300936330),(544,1558296054712582170),(550,83016886444082),(551,11879456814),(557,134155586650226),(558,1558296054712647754),(560,1040455772629164078),(561,98410049232918),(565,8671005642624014049326),(570,134154512908402),(571,129208120270962),(574,481935193209544730),(575,1040424983082360878),(586,7785373756),(587,12987435655186334015520),(589,7718273084),(591,216198622784774158),(592,4026925088),(595,355810211233259542),(596,15705333875),(597,58830448975883),(598,10469244954),(599,26391433527334),(600,3948013102772724670478),(602,5905842205),(606,15436898419),(607,1017933926604423282),(609,124259042738290),(614,522468138068213789),(617,517964540790104090),(618,1932164100734976032),(625,3758489632),(626,1445775340978962464),(627,986399382491619485),(632,193520221216800),(634,7718404188),(635,15436537995),(636,175924612169745),(648,4021867631414115401768),(649,486439343129853984),(653,129206643671210),(654,129207784317098),(659,8080367507011749019670),(661,950359589014364275),(685,927827294809686048),(692,63779392602162),(693,213856219643910),(694,93469629595694),(699,222652312666118),(700,224851335921670),(701,224853617901608),(702,3449143),(703,3481903),(706,62266394973562410019053594),(708,8634098644228005576842),(710,3383583),(713,3514655),(714,3547423),(716,4026990624),(720,6107562016),(721,3186983),(724,3186987),(726,3350827),(727,2213825487468602114080),(728,463901001343385614),(729,3547439),(730,409868250168680467),(731,3186995),(734,3350835),(736,3691380768),(737,3547447),(741,10551929453568162258970),(746,3547457),(748,28110587807869520008265734),(749,224853819195424),(752,224306009833544),(754,12214206496),(759,3514703),(761,3318099),(768,3383643),(770,175925887426592),(772,3514715),(784,3481959),(785,968389380887666823),(795,3449203),(804,69823509831548701609443443),(810,287),(816,569518312461471699435135221875),(824,124257230536818),(835,3837319131933054533654),(843,8634058125027579355278),(853,4026982432),(857,114363102224523),(865,117659958714422),(879,79172689879056),(886,1058466873409265803),(888,932332544376094855),(889,1040432130646196270),(898,14564360401),(899,124256894992498),(912,1585386929427447840),(915,118761685377159),(927,990912328638914707),(928,517964540588556320),(930,1753177),(935,968374535870169230),(936,170427993702438),(937,16443408569),(946,3514721),(950,522467590460112928),(953,1062978720179241074),(957,11879686190),(961,176475307655206),(962,3449175),(972,8486470663288824971407),(974,130307833036989),(989,1058470171944542378),(990,968374537145081902),(991,1058472920119394418),(992,127006881947694),(999,8633787858466026315806),(1004,129206173802669),(1008,8634062630277010899082),(1010,995399433578709153),(1018,986406527370879090),(1022,1918659564040838266886),(1023,32340684347767820887670790),(1024,164380478373928),(1025,113810124955694),(1028,6973639401789924311054),(1030,100615985488010),(1032,203417369329714),(1034,986400482137440410),(1036,8080637785666051260531),(1039,986406526230118514),(1041,129207784136843),(1043,129207784038539),(1044,134150553231474),(1047,8634062628074900676755),(1049,3481963),(1061,113257550340174),(1065,579422134970316159343226077299),(1070,1515693),(1081,792727003308638254),(1082,1585317101915709472),(1083,118211594494102),(1084,6715263390866586460175),(1090,1777869),(1100,8486322008206566809616),(1101,1040449725517127830),(1102,190221619118106),(1107,127008761110697),(1108,193519348686880),(1109,130872972157180921396854798),(1120,11806735941475158581280),(1121,27448025128),(1130,70730241089747271422132338),(1133,12684025888),(1146,11879653422),(1153,12081045550),(1154,130872971697813208642543630),(1157,87420973490319),(1176,11843201539279130247199),(1184,1058466323049865370),(1197,1040450275608092807),(1216,1044962122311327951),(1221,1612345298024587305),(1226,121510599155912),(1227,1058460275534192779),(1228,932341891298746414),(1236,1630397080533745738),(1244,1040449725315375251),(1248,12322780866295170981919),(1249,26297162157928485549760526),(1256,3506223),(1261,213308745850927),(1262,1824007878944710662),(1263,222104838873135),(1279,100066161795102),(1283,3874275662226906292271),(1289,1294369),(1294,9664077871),(1299,193528676876320),(1305,1040455773166624934),(1312,127008760782983),(1316,129207784546474),(1318,87421711687819),(1323,968374537144442910),(1334,8523413693231168536710),(1346,8634112154473641828406),(1351,14631010397),(1363,1044962120431624238),(1364,932345738851205255),(1373,119857371389982),(1376,981901830581215370),(1377,1058466322915647630),(1378,101167351849095),(1380,117658348101662),(1388,115459191160925),(1389,10604380193),(1390,7600878300365559554063),(1391,2914855805465093472273),(1392,1058466322848104590),(1395,103916131229846),(1408,8043492070650799120522),(1431,117659959279639),(1454,27381178440),(1464,8523413693231168536719),(1473,1058470169326993576),(1484,113261912113209),(1488,418874351254118447),(1500,96768164479022),(1506,1491001),(1510,119856431865872),(1512,27448025145),(1521,51132123029544),(1526,10604478497),(1531,113252852031503),(1545,8523224525001234464906),(1550,932332544376094859),(1557,1058466873409659027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x39c22283c304d5 0xd9c22e844107ce 0x165430080ef0186 0x114432586450cfe) (w 0x11e4188855f0896 0x1424285807d0a86 0x1f608984bd0a06 0x11405983b50015)) (q (w 0x44c10080a501ce 0x227402a80f6808b 0x183c2ca8601028a 0x11433f84f10c32) (w 0x294073868108f2 0x44c029820100fa 0xf1456d40458cea 0x502022c113008a))) (q (q (w 0x1754018407d897a 0x4d2018c0bf0576 0xc8403085d50aa2 0x13bc01886c5017e) (w 0xe62018c0530226 0x1bc13c80750596 0x1f40188bed15b6 0xc60298113008a)) (q (w 0x230c1878b5d0875 0x12e42a184f9046a 0x1bac33585c10c0a 0x18ec05f85d50dd2) (w 0x1161d3862103b6 0x61c2958479066d 0x76c30782cb0532 0x175430282e9060a)))) (q (q (q (w 0xbf43394061817e 0x24c1ee806100df 0x8042e08605045a 0x17402280bf0baa) (w 0xaec09a4075847a 0xc405f85d500ea 0x13e42bd407580a6 0x114c2f085d50826)) (q (w 0xf5405f850f08aa 0x198c20d83210b42 0x17403a86c90d8a 0x1d60298031047a) (w 0x2a3c1be84f10cfd 0xba4049805707ba 0x17043028135045a 0x183c05f85d50576))) (q (q (w 0xc410084c103b6 0x230a03ac07500a6 0xc2c2f085d509f2 0xf5405f845508a6) (w 0x198c19084790b42 0x17403a869f0d8a 0x2b6c0298031047a 0x1d6018823d00ba)) (q (w 0x12e40ae898b1185 0x1b6437486eb0c0a 0x183c05f85d50d8a 0x24e1d3862103b6) (w 0x1bc015806107b9 0xcfc09a867f039a 0xaec2e08605045a 0x18604980bf0baa))))) (q (q (q (q (w 0x12540fa85ad037d 0x150c09c803302ba 0x24c03086c90d82 0x76c30780bf0b2a) (w 0x176a030c3a71066 0x1a8c3e7815d1316 0x183c030869f0d52 0x14c1d3862103b6)) (q (w 0x1d42030c03100ea 0x16f406281850352 0x104c18e802f1186 0x1ba415d860502ba) (w 0x2fc2e185d50db2 0x3ea017c1db0c1e 0x2c0738727057e 0x114433f837d02be))) (q (q (w 0xba40e683210896 0x17043028135045a 0x2fc2ea84c10576 0x11441fc402f805e) (w 0x22a419085b50612 0x1b14360836d10ea 0x76c307802f0d92 0x1d402980610cea)) (q (w 0x8e2017ca130062 0x14c25e80a309ee 0x2b040ec4031805e 0xabc134828d0ea6) (w 0xd840058b010176 0x97c04c83b1048a 0xc408581c105c6 0xc601780530226)))) (q (q (q (w 0x1b92030c0a3005d 0x3c43704075829e 0x1b5a04dc6d90cd6 0xfb41d54035806a) (w 0x15e42b585e10776 0x21d401988a90b6a 0x1d404d803506da 0x76c30780bf0b2a)) (q (w 0xac47a825a806b 0xae10580050f7a 0xac01a8ac90671 0x2b6c05c80e5001a) (w 0xc4017805301ca 0x944141400d80c2 0x10843de80d30016 0x7041d9825d0762))) (q (q (w 0xc4260800d0216 0x842006c02f00a6 0x2d439f8151026e 0xb941b583d10a56) (w 0x464089825305d6 0x30c08c80b68057 0x82408c867f04c2 0x11440fb402f801a)) (q (w 0x1f8404f83e70f0a 0xfac08c867f005e 0x3425e82090056 0xe844178852805f) (w 0xfac015802f02b2 0x3410484bd0232 0x1f428e89988057 0x112017c4bd0226)))))) (q (q (q (q (q (w 0x19fc02e8a8f09a6 0x39c33c83550396 0x8ac01482610206 0xbc1008803069e) (w 0xc600682090056 0xfbc0b1836d0611 0x183c33f81e30126 0xc4104802f03b6)) (q (w 0xae036800d0056 0x11ac1cc808504d5 0xc61048744805f 0x30c1fd82d90181) (w 0x130c20580310a4e 0x1304104867f097e 0xac0068119005e 0x54c41782468063))) (q (q (w 0xbc01881590742 0xbe015800d0232 0x11341248071030d 0xc60428157178a) (w 0xc41f282e90c09 0x340ed85cd0056 0xc654781328057 0xbc33c802b0206)) (q (w 0x54a015c00d0412 0x340158159024a 0x78401383f4805f 0x40c0b3807902aa) (w 0x340158159005e 0x3540428156804f 0xa140b9402b8172 0x444005819901be)))) (q (q (q (w 0xae0158103022a 0xbac042807f07e1 0xac006402f84d6 0x94422d400d804e) (w 0xc74344402783aa 0x8fc0be402b93fe 0x28201ac1cb07ba 0x3c1d6404585d2)) (q (w 0x3e04b8593028a 0x14e15e840b0121 0x1f8202ec57902b9 0x265419840618816) (w 0x1d6045836507e6 0xf0c1518371023d 0x1f65dc84df00aa 0x1fe30282bb1261))) (q (q (w 0x1fc4ff84510255 0xa64339807d02fe 0x44c25482d502fa 0x1d0203ec2e90396) (w 0x21634686c3090e 0x24600681fd04f9 0x5f414c807d0109 0x72c08984a905aa)) (q (w 0x1d4048867f05d2 0x44c254846107ba 0x7e434b407d801a 0x24608983431466) (w 0x5f414c8a8f0485 0x19fc17481cb05aa 0x1f408984a90122 0x3423083dd030e))))) (q (q (q (q (w 0xf7404181130952 0x3416a817d08c2 0x1f608984a90396 0x341ee812f10a5) (w 0x24608984a9039a 0x12a4536817f00fd 0x3b41748675010a 0x44c25482d502fa)) (q (w 0x1c203867f0396 0x73400687e10122 0x126a03ec11300fa 0x1f4076807f951e) (w 0xb540be818705d2 0x72c00681130952 0x1a34075847c80fb 0x1a7c36486c10d8a))) (q (q (w 0x24e17c83dc8123 0x12a416a817d0106 0x44c03e81cb001a 0xf7414c817c80fb) (w 0x2b6c227823705aa 0x72c254807d17da 0x47a03ec00d0226 0x21433f80838546)) (q (w 0x135c2248bed15b2 0x5f40ee842d04a6 0x15405e80b505d2 0xbac17283d106d6) (w 0x1f400683b904d6 0x28603e818e8137 0x19fc23980830109 0x15403a846d03ae)))) (q (q (q (w 0xdac174852b02fa 0x19c0b283d1081e 0x1fa033c4a90772 0xf44174817d03ae) (w 0x28403383b902ca 0x1b404d807d001a 0x22c0c0847480cf 0x5ac21a40758812)) (q (w 0x11d41f38b2f03ca 0x5f41608293151e 0x144a03ec67f0396 0xf9c4e186c508f2) (w 0xcac285825108ea 0xcbc1e081490a52 0x13ac47a87c100aa 0x44c263807d03d6))) (q (q (w 0x14c03a867f05d2 0x1f455d811e80fb 0xba403a867f00a6 0x2241ee83e5022e) (w 0x14e0e6800d00ce 0x83c291813b154d 0x1d606682a300aa 0x19cc03a86c30969)) (q (w 0x61c17486750582 0x943e040758cfe 0x9c03a807d83d6 0x1841f3840307ba) (w 0x73400687e111aa 0x19c0c3811300a6 0x148402783ae804f 0x49c14284e90a32))))))) (q (q (q (q (q (q (w 0x10241ff83dd033a 0x34076829308ea 0xe02027c1cd0396 0x1e741618529012a) (w 0x102423a82510656 0x23d403e808d07ba 0x13c0be81eb09d6 0x61c0e5800d0096)) (q (w 0x44c0e6838f00ce 0x13e35580908097 0xd8c03ac79d0a51 0x1f0403e834b064e) (w 0x5f40c984eb11ea 0x9c025804f01da 0x44c006818705d2 0x3ea013c0530396))) (q (q (w 0x340ea811700fa 0x92c340404b839a 0x1c1c33e8061096e 0x2b6c076804d006a) (w 0x9c0ac8bed0d0a 0x44c0e6804b030e 0x1a1a013c067038a 0x13845e28b2f0e8a)) (q (w 0x205433f83e7040a 0xd6079847108de 0x1b12025c7830c09 0x12c36486c10962) (w 0x79c02180350cea 0x19cc0bf819d022e 0x75c0f7877317da 0x240c1248055041a)))) (q (q (q (w 0x63c20782e902fa 0x9c1dc816507a2 0x24a013c00d00ce 0x44c25480270236) (w 0xccc2214035801a 0x2cc08380bb151e 0x9c006812f07ba 0x8401a81130952)) (q (w 0xf72010c02701ce 0x2b6c083844f046e 0x9c006802117da 0x172c2c680e88043) (w 0x1b0c17e876c806b 0x27fc266404b8d8a 0x19fc2a0804b006a 0x26e411d8673151e))) (q (q (w 0x2241ee80570236 0x8401381df01ce 0x10c40134035801a 0x148c070820e8097) (w 0x39c02b82f9024e 0x34010802703be 0x110c2138456809b 0x2c0405d823b10ee)) (q (w 0x77c0e6804d0242 0x12e0258021004e 0x67414285850ce9 0x9c0ef80e700ae) (w 0x19fc0068021006a 0x9c07384ad0096 0x6741428ada806b 0x8401a8bed00ae))))) (q (q (q (q (w 0x86013800d03be 0x9401ac523154d 0xb2c256404b8ada 0x21ca026c02701ce) (w 0x34003819d0096 0x1341658bec8097 0x8601380210096 0x2c19482511051)) (q (w 0x10e41bc81a3071a 0x7cc17f825702fa 0x72c08583b104c6 0x73409181c1069a) (w 0xa24182800a804f 0xedc0be801f0052 0x73425488a709b6 0x8409181130396))) (q (q (w 0xa3c1e5401f801a 0x7c0f783570ef6 0x7e00680210246 0x2c1bb80350515) (w 0xf3c0e68027081a 0x48c00f81c103e6 0x2a00fc00d0042 0x45400681cb08fe)) (q (w 0xb22010c01f0222 0xe440b3402780f2 0xa6c33c402982b2 0x2f1403881690492) (w 0x7bc0bf80bf0b86 0x8240ca81cb0ef6 0x5940eb8166806b 0x72c0108027006a)))) (q (q (q (w 0x7c104800d032a 0xd8c03a8002804f 0x200c1a583dd064e 0x13ac47a87c100fa) (w 0x72c0be819303d6 0x34013813d0412 0x4441104003803e 0xbbc001847f0016)) (q (w 0xe013800d003e 0xc0bc805b01f5 0x3ec0768029004e 0xc0bc801f004e) (w 0x59c17a80968007 0x9e0ce8089050a 0x44401381150015 0x3433f80030206))) (q (q (w 0x2dc2001c01f0412 0x1bcc01788030952 0x8240ca81cb0042 0x340018123003e) (w 0xe541cb800a8043 0x48c010827503e6 0xe006801f0006 0x3615680fd0289)) (q (w 0xa6a00fc80104cd 0x32010c24d056e 0x1d42006c0970b26 0x15f40c48605008a) (w 0xc0ed85cd013e 0xa61ac8222804f 0x18140d3831f0aaa 0x9c0be85430576)))))) (q (q (q (q (q (w 0xdbc0ed85cd0c76 0xa42ab4027897a 0x173431d86050aaa 0x25045cc40298576) (w 0xe42aa86c51382 0x60c26484cb13ba 0xdc0cd402f8316 0x14c41f3802f043a)) (q (w 0x16a42db81b70ad2 0x29c11789df13b6 0x13bc1568145042e 0x25c2f78593017e) (w 0xe9c2bf81db0c76 0x16d2017c09f0c6e 0xf7c36283c706ce 0x19456e81af15c2))) (q (q (w 0x198c209802f00aa 0x150c0ed801b0b9a 0xc01386c70d3e 0x15dc4c58174804f) (w 0x3240e881c90972 0xab42d8800d080a 0x8431b83a70c42 0xbe04f857d0312)) (q (w 0x27c31b8405035d 0xaec14f802f00ca 0xbe0c4809f0afa 0x150c2e082310051) (w 0xc017c1db005e 0xe7c2ec40358cea 0xe6c13d849b0ac2 0x5c21540398162)))) (q (q (q (w 0x51425580390316 0x191404b8593055a 0xc3c04f86370a62 0x76c31d83a70c42) (w 0x9ec5ae849a8073 0x19402f839b0af2 0x14c418780b10072 0xf6c54285430d92)) (q (w 0x18dc01a86c70d3e 0xe9c04f863b0c42 0x1b4001802703b6 0x1160c484ae804f) (w 0x12e1d3857f0431 0x128415c82fb003d 0xe9c2bf818909c6 0x56a00fc00309de))) (q (q (w 0x8c411787fd018a 0x34032805f003e 0x624277802704ee 0xc341809f0afa) (w 0xd400fc6790cea 0xd9c4d483d0806b 0x2b7443c83df078e 0x1a7c1d3883300aa)) (q (w 0x150c01c404d8d92 0x27c31b804d07b6 0x1b24542869f0d8e 0x9c001801f006a) (w 0x150c014401f80da 0x3400781ae804f 0xc1d680c509de 0x3600f80e70d06))))) (q (q (q (q (w 0xd9c3538abb0881 0x39c28487bb001f 0xf1a01ac4bd003e 0x197c1ef8ac3001e) (w 0x1142d8823300aa 0x39c0018035038a 0xaa007c6a9003e 0x29242848389021e)) (q (w 0x7c41185b1038a 0x3c0ed85cd097a 0xc35489d10c12 0x9542bb402b801a) (w 0x5344ff89df0536 0x1a8c015806300d2 0x18242be8021001e 0x1aa40c489d1013e))) (q (q (w 0x2272006c003001a 0x2b0c1e386c506ce 0x18241ef814500aa 0x274436086630b26) (w 0x3434f81c70036 0xbc00f80e70006 0x3633c86750006 0x86a007c215053d)) (q (w 0x2fdc001401b80b2 0x17942e1800e803f 0x9a007c2bb017e 0x76c2d9801b0462) (w 0x131c00182ad017e 0x19d400f8675001a 0x7e3ff821c8037 0x19fa007c00f0005)))) (q (q (q (w 0x150c21940138026 0x10441f38241096e 0x33433f80dd1136 0x6c00182ad0186) (w 0x7ec0074021801a 0x9e02a801b001a 0x9c33f80cd001d 0x6ec1f4400f8042)) (q (w 0x4a010ca331302 0x12a4010867f019a 0xc006801b001e 0x129a006c6790cea) (w 0x3e03580bf120a 0x95c0cb80f902f9 0x4e15782b3031e 0x7a00dc0390865))) (q (q (w 0x8c44ed85a3031a 0x15dc2d18212803f 0x8611889df13b6 0x155418b8ba10935) (w 0x25c3b288a9140e 0x175420981db0c76 0x14c2013c543017e 0x6dc4e0821d09e6)) (q (w 0x7c2db8017002a 0x131c013401793b6 0x3e0068003001e 0x5400fc19b0439) (w 0x276c01085a90002 0x5a000c22f014e 0x27c31b80970bde 0x5603580bf0b66)))))))) (q (q (q (q (q (q (q (w 0x2042007c00f0cf9 0x1940d780af015a 0x27c31b83ad055a 0x2a40558568802f) (w 0xbe03281ae8057 0x175410b84130001 0xcd40d940018b66 0x144427a4035814e)) (q (w 0x20441fb83230832 0x276c2f985b7036e 0x85c117823113be 0xd401cc5d50826) (w 0x18dc04b85ef052a 0x29c05f806b013e 0x7a01ac4a7038e 0x8bc4ed81830b52))) (q (q (w 0xcc00fc5b3042e 0x29c0008413006a 0xa5403584a7038e 0x2fc2ea80970b26) (w 0x154a000c4ef0006 0x2044298842f0992 0x16dc01c821d036e 0x7c4ed80f5006e)) (q (w 0x25c2c98145042e 0x18dc0ed863b0b66 0x2fc2ea8413013e 0xbc00fc0170056) (w 0x1b6c42580170056 0xc14a84ef0002 0x1bbc00a82168003 0x71c05380bf00d6)))) (q (q (q (w 0x12e400d4015894e 0x5400dc543003e 0x175403585430826 0xac0174015817e) (w 0x1b6c425801b002e 0xc0078001002a 0x138a000c00d052a 0x57401384a117a2)) (q (w 0x19d2007c0970eca 0x1240c740018002 0xb8200ac7e108e2 0xc00c801b87e2) (w 0xad41698648803f 0xc00b831f0186 0x9e045844b01ba 0x6bc0a28021093d))) (q (q (w 0x164c00b80c70196 0x175420985b3012e 0x9c00bc67f017e 0x8626382950006) (w 0x112c0ed863b0079 0x12a44c084e10116 0xa5400180170042 0x5e000800d098e)) (q (w 0xad429982c50dbd 0xf9c1c98ac50492 0x5c40e180db0362 0x6616880190016) (w 0xc00c827f0171 0x400b809f0c6e 0x4405c4019801a 0x400680170032))))) (q (q (q (q (w 0x3657382de8003 0x650980010ce9 0x12a008c0d700e5 0x20240c3401780aa) (w 0x71400b401987a6 0xba400bc16506ba 0x9cc0bd81ec8043 0x1282013c2e106d6)) (q (w 0xc3400540218042 0xbe26a80968057 0x7a2015c02b0001 0x2f141a0824911b6) (w 0x10433c81570186 0xce000836b0016 0x5b401ac31d0ce5 0x25c3b28bc50e42))) (q (q (w 0xcec01bc0bf0baa 0x124c21284008073 0xf601b833106f6 0x34401e82070f31) (w 0x23c0b68039097a 0xe606881570012 0xbb417480bd06e5 0xc1c2ea84730552)) (q (w 0xe43a28bc5017e 0x11c00180010066 0xcc01c87450cfe 0x156a019c0030002) (w 0x290422584ff09ce 0x8c06b895b02ee 0xf611988988073 0x12c2d9821d0072)))) (q (q (q (w 0x440ab8055017e 0xdac0e2800301ae 0xc7a01cc001000e 0xcc01c8bc50e8a) (w 0x12c01e821c8073 0x440ab80550522 0x1c1b581c501ae 0x11a008c0bf0b66)) (q (w 0xe4008867f0e8a 0x9c01980010006 0xcc00380050006 0x1bb43ec87e48023) (w 0x2c03b8109070a 0x3640a8833b0026 0xb44136800a8067 0x4b2019c0030066))) (q (q (w 0x188c15983e70492 0x3643a780330046 0x32019c0110002 0xfc416d80cf01fe) (w 0x125a01cc0030016 0x19fc27f84eb05e2 0x8c0128a4109ba 0x19b418d86668047)) (q (w 0xe8c2a940258cd2 0x1b6c36b824908a2 0x105c10d80191096 0x18dc01180250466) (w 0x17bc3b285b30c76 0x25c05f81db013e 0x20640ab836700aa 0xe400380d500e6)))))) (q (q (q (q (q (w 0x40018033035a 0x139415440198022 0x135c17482b1056a 0x107c48588270632) (w 0x1d3c00981d307e2 0x4e00080b901b2 0xb6a011ca4d0061 0x8c40683f1001a)) (q (w 0x25c3b2872105ba 0x6400880010026 0x354039802e801b 0x400c800d0027) (w 0xe2c179400d8022 0x54404080430212 0xc0406c874f0016 0x1d14293867e8033))) (q (q (w 0x214c16681570186 0x40200cc3010032 0xb1c42e835f036a 0x2b14442870508ae) (w 0x55c1ec83fd00ee 0x1cc3f0885305c2 0xc0400c800501aa 0x3400880010006)) (q (w 0x8cc00786668033 0x242c26380bf1156 0x3e02a80d90cc2 0x7b40be8ae702d1) (w 0xb44169885d114e 0x1d3c007800903a6 0x12a4000800301b2 0x36008800d0032)))) (q (q (q (w 0x3401782dd0061 0x3600880190002 0x32007ca1d09c5 0x400880190026) (w 0x1ec1c58150801b 0x7fc1bf8c2b04ca 0x16c182401195c2 0x92444c829a8027)) (q (w 0x5c0c38233062e 0x170c2ea88c105d2 0x58c3354017817e 0x840ab823300f6) (w 0xc01580110026 0x46277800d0002 0xf3404b8765144d 0x21c3788ae10356))) (q (q (w 0x4600680010022 0x34400586b306d5 0x403d83df02ae 0x4c5e2800e8027) (w 0xb82007c00d0006 0xc0718009016a 0xa004c011001e 0x5c33c40138342)) (q (w 0x81c19e83c30026 0x442548003004e 0x240ab807b183a 0x5ba009c001001a) (w 0xb8401082490466 0x1ec60e809f0c6e 0x3074009800b02ae 0xc007867f0012))))) (q (q (q (q (w 0x26008800d0002 0x240028007004d 0x146a002c0030022 0x2c08289970706) (w 0x2e2003c001019e 0x3e40be81f1114e 0xb6c1f88ae7031e 0x40038c1d0016)) (q (w 0x264068000800f 0x8cc27c8be30941 0xc1c2148bcd07ae 0x1d1405f85d50046) (w 0x400180d90012 0x140068007003e 0x2460e801a8013 0x140008003000e))) (q (q (w 0x340028aa9001a 0x46401b40058002 0x1a52003c001000a 0x19fc54784d30252) (w 0x40c07380070013 0x1e00080050232 0x40c0a582b50069 0xc1c3a280bf0baa)) (q (w 0x40c08a8a8f0016 0x400281190222 0x7840024007800e 0x1c00080510002) (w 0x40c0738008800f 0x1c00080050232 0x39c1b4400180da 0xc18981450186)))) (q (q (q (w 0xc03580010216 0x19d432a80010216 0x1e2538002800b 0x4c40cb82931705) (w 0xa1c18a8263021a 0x70423b87bf04ba 0x1c33e40098002 0x3d402e4007965e)) (q (w 0x207c33c86810192 0x1d9407380a70186 0xc04b81c7094e 0x1c509867d0002) (w 0x284c00286751426 0x4644068368800b 0x118c17340078002 0x67c00e80c30016))) (q (q (w 0xfa005c0010502 0x166434182fb0312 0x1b4001800b001b 0x2352005c0010cf2) (w 0x3e08c82290fea 0x1b4390816d00dd 0xba400781db0c1e 0x2c03680010b32)) (q (w 0x13c2005c005178a 0x183c2cc83530aba 0x19fc5e2806d03b6 0x4aa005c00b0e8a) (w 0xddc339843f0896 0x7cc1b482cf0206 0x4fc00180d914ae 0x19ca007c0010382))))))) (q (q (q (q (w 0xabc08182b50256 0x3c3a2880d06d2 0x40e082e70012 0x4442c486708013) (w 0x36417081f3055e 0x40e08003077a 0x5fc11685ae801f 0xea4144802d013a)) (q (w 0x124c0b982df064e 0x100c1798153026e 0x124192803b05d2 0xdcc00a81c50406) (w 0x70408c800707a6 0x2c00480030002 0xbf42cc4007800a 0x9a41f382a08023))) (q (q (w 0xda416f80c30526 0x304a009c1c105fe 0x4c15a81150222 0xecc26086730022) (w 0x46007867f0002 0x7141748adf0cb5 0x40c04c82dd05fe 0x3c00387450022)) (q (w 0xc08580050012 0x1603680010016 0x794014855d060d 0x76c2cc84e30462) (w 0x19e45e284c70006 0x1400083b10216 0x2f140068002800f 0x141d8810b000e)))) (w 0xec408586790002 0x368001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h12 h55 h56 h59 h61 h76 h95 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u120 := (R (R (R Z3936 u12 12) u56 56) u76 76)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2539020 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1103 82),Z2094,Z3733⟩,⟨Z341,(R u18 Z1302 18),(R u48 Z2342 48),(R (R Z3930 u12 12) u76 76)⟩,⟨Z646,Z1534,(R (R Z2747 u119 119) u125 125),Z646⟩,⟨Z922,Z1893,Z3337,Z922⟩⟩,⟨⟨(R u65 Z125 65),Z1167,(R u98 Z2151 98),Z3789⟩,⟨Z404,(R Z1367 u59 59),(R u63 Z2398 63),Z3965⟩,⟨Z666,(R (R u32 Z1631 32) u64 64),(R u128 (R u120 Z2902 120) 128),Z666⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z3496,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R u120 Z1215 120),(R Z2218 u111 111),Z3866⟩,⟨Z491,(R (R Z1441 u76 76) u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4038⟩,⟨Z735,Z1780,Z2965,Z735⟩,⟨(R u82 Z1011 82),Z1991,Z3575,(R u82 Z1011 82)⟩⟩,⟨⟨Z315,Z1264,(R Z2300 u61 61),Z3900⟩,⟨(R Z561 u76 76),(R (R Z1496 u95 95) u125 125),Z2647,Z4114⟩,⟨(R u48 Z786 48),(R u98 Z1836 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u48 Z786 48)⟩,⟨Z1063,(R u120 Z2053 120),Z3641,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2106,Z3739⟩,⟨Z345,(R u82 Z1319 82),Z2362,Z3940⟩,⟨Z651,(R u63 (R u32 Z1562 32) 63),(R (R Z2752 u119 119) u125 125),Z651⟩,⟨Z935,(R Z1900 u97 97),Z3445,Z935⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3803⟩,⟨(R u1 Z420 1),Z1381,(R u48 Z2448 48),Z3975⟩,⟨Z694,(R u98 Z1736 98),(R u120 (R Z2908 u119 119) 120),Z694⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3517,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R Z2222 u111 111) u123 123),Z3875⟩,⟨Z529,Z1447,Z2598,Z4045⟩,⟨Z751,Z1792,Z3001,Z751⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),Z3596,Z1027⟩⟩,⟨⟨Z319,Z1273,(R (R Z2323 u111 111) u125 125),Z3907⟩,⟨Z621,Z1500,(R u120 Z2679 120),Z4127⟩,⟨(R u48 (R u32 Z793 32) 48),Z1854,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1070 u81 81),Z2065,Z3670,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1130,(R Z2115 u97 97),Z3759⟩,⟨Z353,(R u82 Z1329 82),(R (R Z2379 u112 112) u126 126),Z3949⟩,⟨Z656,(R u63 Z1572 63),(R (R Z2776 u50 50) u56 56),Z656⟩,⟨Z949,(R u34 Z1906 34),Z3463,Z949⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1187 32),(R Z2191 u59 59),Z3823⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R (R u48 Z2458 48) u64 64),Z4018⟩,⟨Z705,Z1751,(R (R Z2934 u59 59) u61 61),Z705⟩,⟨(R u18 Z984 18),Z1958,Z3540,(R u18 Z984 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R u60 (R u48 Z2229 48) 60),Z3882⟩,⟨Z551,(R Z1470 u61 61),(R (R Z2619 u55 55) u59 59),Z4059⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1800 34),(R u60 Z3087 60),(R (R Z773 u95 95) u111 111)⟩,⟨Z1039,(R u48 Z2016 48),Z3616,Z1039⟩⟩,⟨⟨Z330,(R Z1282 u81 81),(R (R Z2328 u111 111) u125 125),Z3915⟩,⟨Z631,(R u62 (R u32 Z1504 32) 62),Z2706,Z4155⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R Z1874 u33 33),Z3321,(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨Z1076,Z2077,Z3691,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1153 u55 55),(R u34 Z2122 34),Z3764⟩,⟨Z400,Z1349,(R u63 (R u48 Z2390 48) 63),Z3956⟩,⟨Z660,(R u32 Z1620 32),(R u128 (R u120 Z2896 120) 128),Z660⟩,⟨Z960,(R u34 Z1916 34),Z3489,Z960⟩⟩,⟨⟨(R u1 Z212 1),(R Z1205 u56 56),(R Z2196 u59 59),Z3854⟩,⟨(R u65 Z449 65),(R u32 Z1399 32),Z2499,Z4028⟩,⟨Z717,(R Z1769 u33 33),(R (R Z2959 u123 123) u125 125),Z717⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),Z3559,(R u82 Z999 82)⟩⟩,⟨⟨Z308,(R Z1256 u17 17),Z2276,Z3886⟩,⟨Z557,Z1481,(R (R Z2641 u119 119) u123 123),Z4104⟩,⟨Z777,(R u34 Z1813 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z777⟩,⟨Z1052,(R Z2034 u56 56),Z3632,Z1052⟩⟩,⟨⟨Z334,(R u18 Z1290 18),(R u62 (R u48 Z2332 48) 62),(R (R Z3923 u12 12) u76 76)⟩,⟨Z638,(R u32 Z1514 32),(R (R Z2724 u55 55) u61 61),Z638⟩,⟨(R u82 Z907 82),Z1882,Z3327,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),(R Z2088 u33 33),Z3716,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),Z2096,Z3735⟩,⟨Z342,(R u18 Z1303 18),(R u62 (R u48 Z2343 48) 62),(R (R Z3934 u12 12) u76 76)⟩,⟨Z647,(R (R Z1552 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),Z647⟩,⟨Z924,Z1894,Z3339,Z924⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),(R u98 Z2152 98),Z3791⟩,⟨Z405,Z1369,(R u63 Z2399 63),Z3969⟩,⟨Z669,(R u34 Z1723 34),(R u128 (R u120 Z2903 120) 128),Z669⟩,⟨(R Z966 u81 81),(R u98 Z1936 98),Z3498,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u120 Z1218 120),(R (R Z2219 u111 111) u123 123),Z3868⟩,⟨Z512,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4039⟩,⟨Z747,Z1789,(R u62 (R u60 Z2966 60) 62),Z747⟩,⟨Z1021,Z1997,Z3579,Z1021⟩⟩,⟨⟨Z316,Z1265,(R Z2302 u61 61),Z3901⟩,⟨(R Z562 u76 76),(R (R Z1497 u95 95) u125 125),(R u60 Z2655 60),Z4118⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1837 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1064,(R u120 Z2056 120),Z3642,Z1064⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),Z2109,Z3741⟩,⟨Z346,(R u82 Z1323 82),Z2364,Z3943⟩,⟨Z652,(R u63 (R u32 Z1563 32) 63),Z2753,Z652⟩,⟨Z936,(R Z1901 u97 97),Z3456,Z936⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),Z2170,Z3806⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),(R u48 Z2450 48),Z3976⟩,⟨Z695,(R u98 Z1739 98),Z2912,Z695⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3524,(R u18 Z972 18)⟩⟩,⟨⟨Z244,Z1236,Z2223,Z3879⟩,⟨Z530,Z1455,Z2610,Z4053⟩,⟨Z752,(R Z1794 u97 97),(R (R (R Z3017 u114 114) u124 124) u126 126),Z752⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z3613,Z1032⟩⟩,⟨⟨Z320,Z1274,(R Z2324 u111 111),Z3908⟩,⟨Z622,(R u32 Z1501 32),(R u120 Z2680 120),Z4128⟩,⟨(R u48 (R u32 Z797 32) 48),Z1860,Z3317,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1071 u81 81),Z2067,Z3680,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1132,(R Z2116 u97 97),Z3760⟩,⟨Z379,(R u82 Z1332 82),(R (R Z2381 u112 112) u126 126),Z3950⟩,⟨Z657,(R u63 Z1573 63),(R u120 Z2782 120),Z657⟩,⟨Z950,(R u34 Z1910 34),Z3465,Z950⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1190 32),Z2192,Z3830⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),(R (R u48 Z2459 48) u64 64),Z4022⟩,⟨Z709,Z1754,(R (R Z2935 u59 59) u61 61),Z709⟩,⟨(R u18 Z985 18),Z1962,Z3543,(R u18 Z985 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R u60 (R u48 Z2235 48) 60),Z3883⟩,⟨Z554,(R Z1471 u61 61),(R (R Z2620 u55 55) u59 59),Z4060⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1044 u17 17),(R u48 Z2020 48),Z3618,(R Z1044 u17 17)⟩⟩,⟨⟨Z331,(R Z1285 u81 81),Z2329,(R (R Z3918 u12 12) u76 76)⟩,⟨Z632,(R u62 Z1509 62),Z2719,Z4159⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z1877 u33 33),Z3323,(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R u18 Z1077 18),Z2080,Z3692,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1154 u55 55),(R u34 Z2132 34),Z3765⟩,⟨Z401,(R Z1363 u59 59),(R u63 (R u48 Z2392 48) 63),Z3958⟩,⟨Z663,(R (R u32 Z1628 32) u64 64),(R u128 (R u120 Z2899 120) 128),Z663⟩,⟨Z961,(R u34 Z1917 34),Z3491,Z961⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2200,Z3858⟩,⟨(R u65 Z450 65),(R u60 (R u32 Z1401 32) 60),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4029⟩,⟨Z721,Z1777,(R (R Z2960 u123 123) u125 125),Z721⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z3560,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,(R Z1259 u17 17),Z2281,(R (R Z3895 u12 12) u76 76)⟩,⟨Z558,Z1490,(R (R Z2642 u119 119) u123 123),Z4108⟩,⟨Z779,(R u98 Z1826 98),(R u62 Z3194 62),Z779⟩,⟨Z1053,(R u120 Z2040 120),Z3633,Z1053⟩⟩,⟨⟨Z335,(R u18 Z1293 18),(R u48 Z2333 48),(R (R Z3924 u12 12) u76 76)⟩,⟨Z639,(R u62 (R u32 Z1515 32) 62),(R (R Z2726 u55 55) u61 61),Z639⟩,⟨(R u82 Z910 82),Z1886,Z3328,(R u82 Z910 82)⟩,⟨(R u18 Z1088 18),(R Z2089 u33 33),Z3718,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2102,Z3737⟩,⟨Z343,(R u18 Z1306 18),(R u48 Z2344 48),(R (R Z3935 u12 12) u76 76)⟩,⟨Z648,(R u63 (R u32 Z1557 32) 63),(R Z2749 u119 119),Z648⟩,⟨Z926,Z1898,Z3341,Z926⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3794⟩,⟨Z406,Z1370,(R u63 Z2401 63),Z3970⟩,⟨Z670,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u120 Z2904 120),Z670⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),Z3500,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1224 120),(R Z2220 u123 123),Z3873⟩,⟨Z524,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4040⟩,⟨Z748,Z1790,(R u60 Z2968 60),Z748⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3589,Z1023⟩⟩,⟨⟨Z317,Z1267,Z2307,Z3902⟩,⟨(R Z563 u76 76),(R Z1498 u125 125),(R u60 Z2656 60),Z4119⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u32 Z791 32)⟩,⟨Z1065,(R Z2059 u112 112),Z3665,Z1065⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),(R Z2112 u97 97),Z3756⟩,⟨Z348,(R u82 Z1325 82),(R (R Z2376 u112 112) u126 126),Z3944⟩,⟨Z653,(R u63 Z1569 63),(R u62 Z2761 62),Z653⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),Z3460,(R Z941 u17 17)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1182,Z2172,Z3813⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),(R u48 Z2453 48),Z3978⟩,⟨Z700,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z700⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),Z3525,(R u18 Z981 18)⟩⟩,⟨⟨Z287,Z1239,(R u48 Z2224 48),Z3880⟩,⟨Z531,Z1464,(R (R Z2615 u55 55) u59 59),Z4054⟩,⟨Z755,(R Z1795 u97 97),(R u60 Z3085 60),Z755⟩,⟨Z1037,Z2011,Z3614,Z1037⟩⟩,⟨⟨Z328,Z1277,(R (R Z2325 u111 111) u125 125),Z3912⟩,⟨Z628,(R u32 Z1502 32),(R (R Z2697 u114 114) u124 124),Z4130⟩,⟨Z805,Z1866,Z3318,Z805⟩,⟨(R Z1072 u81 81),Z2070,Z3684,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1135,Z2117,Z3762⟩,⟨Z386,Z1341,(R u63 (R u48 Z2385 48) 63),Z3951⟩,⟨Z658,(R u32 Z1607 32),(R u120 Z2783 120),Z658⟩,⟨Z951,(R u34 Z1911 34),Z3467,Z951⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1196 32),(R Z2193 u59 59),Z3835⟩,⟨(R u65 Z446 65),Z1394,(R (R u48 Z2460 48) u64 64),Z4023⟩,⟨Z712,Z1763,(R (R Z2938 u59 59) u61 61),Z712⟩,⟨(R u82 Z997 82),Z1965,Z3546,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1251,(R u60 (R u48 Z2240 48) 60),Z3884⟩,⟨Z555,(R Z1473 u61 61),Z2630,Z4062⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1810 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1048 u17 17),(R u48 Z2026 48),Z3619,(R Z1048 u17 17)⟩⟩,⟨⟨Z332,(R Z1286 u81 81),(R u48 Z2330 48),(R (R Z3919 u12 12) u76 76)⟩,⟨Z633,(R u62 Z1510 62),(R (R Z2721 u55 55) u61 61),Z633⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1880,Z3324,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),Z2083,Z3697,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1155 u55 55),(R u98 Z2145 98),Z3773⟩,⟨Z402,(R Z1364 u59 59),(R u63 Z2394 63),Z3963⟩,⟨Z664,(R (R u32 Z1629 32) u64 64),(R u128 (R u120 Z2900 120) 128),Z664⟩,⟨Z962,(R u34 Z1918 34),Z3493,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R u120 Z1212 120),Z2211,Z3860⟩,⟨(R u65 Z452 65),(R u60 (R u32 Z1407 32) 60),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4031⟩,⟨Z722,Z1778,(R (R Z2961 u123 123) u125 125),Z722⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z3561,(R u82 Z1007 82)⟩⟩,⟨⟨Z310,(R Z1260 u17 17),(R Z2297 u61 61),Z3896⟩,⟨(R Z559 u76 76),(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z4109⟩,⟨(R u48 Z781 48),(R u98 Z1827 98),(R u62 Z3196 62),(R u48 Z781 48)⟩,⟨Z1057,(R u120 Z2043 120),Z3635,Z1057⟩⟩,⟨⟨Z336,(R u18 Z1297 18),(R u62 Z2339 62),(R (R Z3928 u12 12) u76 76)⟩,⟨Z643,(R u62 (R u32 Z1516 32) 62),Z2733,Z643⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,Z3333,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1089 18),Z2091,Z3719,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),Z2103,Z3738⟩,⟨Z344,(R u82 Z1316 82),(R u62 (R u48 Z2345 48) 62),(R (R Z3937 u12 12) u76 76)⟩,⟨Z650,(R u63 (R u32 Z1560 32) 63),(R (R Z2750 u119 119) u125 125),Z650⟩,⟨Z934,(R Z1899 u97 97),Z3397,Z934⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3800⟩,⟨(R u1 Z417 1),Z1375,(R u63 Z2402 63),Z3971⟩,⟨Z671,(R u98 Z1735 98),(R u128 (R u120 Z2905 120) 128),Z671⟩,⟨Z970,(R u98 Z1938 98),Z3505,Z970⟩⟩,⟨⟨(R u65 Z238 65),(R u120 Z1227 120),(R (R Z2221 u111 111) u123 123),Z3874⟩,⟨Z525,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2594,Z4044⟩,⟨Z749,Z1791,(R u60 Z2969 60),Z749⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),Z3591,Z1025⟩⟩,⟨⟨Z318,Z1268,Z2320,Z3906⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R (R Z2670 u50 50) u56 56),Z4121⟩,⟨(R u48 Z792 48),Z1852,(R u63 Z3246 63),(R u48 Z792 48)⟩,⟨Z1069,Z2064,Z3668,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R Z2114 u97 97),Z3758⟩,⟨Z349,(R u82 Z1328 82),(R (R Z2378 u112 112) u126 126),Z3945⟩,⟨Z654,(R u63 Z1571 63),(R u62 Z2762 62),Z654⟩,⟨Z948,(R Z1904 u97 97),Z3462,Z948⟩⟩,⟨⟨Z194,(R u32 Z1184 32),Z2174,Z3816⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R (R u48 Z2456 48) u64 64),Z4017⟩,⟨Z701,Z1746,(R (R Z2933 u59 59) u61 61),Z701⟩,⟨(R u18 Z983 18),Z1955,Z3536,(R u18 Z983 18)⟩⟩,⟨⟨(R Z294 u66 66),Z1242,(R u48 Z2228 48),Z3881⟩,⟨Z550,(R Z1469 u61 61),(R (R Z2616 u55 55) u59 59),Z4055⟩,⟨(R Z772 u111 111),(R Z1796 u97 97),(R u60 Z3086 60),(R Z772 u111 111)⟩,⟨Z1038,(R u48 Z2013 48),Z3615,Z1038⟩⟩,⟨⟨Z329,Z1280,(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z630,(R u32 Z1503 32),Z2700,Z4153⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1867,Z3319,(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R Z1074 u81 81),Z2076,Z3686,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1151 u55 55),(R u34 Z2119 34),Z3763⟩,⟨Z399,Z1344,(R u63 (R u48 Z2388 48) 63),Z3955⟩,⟨Z659,(R u32 Z1617 32),(R (R Z2804 u114 114) u126 126),Z659⟩,⟨Z952,(R u34 Z1912 34),Z3488,Z952⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1199 32),(R Z2195 u59 59),Z3837⟩,⟨(R u65 Z447 65),(R u32 Z1395 32),Z2488,Z4024⟩,⟨Z713,Z1764,Z2958,Z713⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3553,(R u82 Z998 82)⟩⟩,⟨⟨Z307,Z1254,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3885⟩,⟨Z556,Z1478,Z2636,Z4103⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1811 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R (R Z776 u95 95) u111 111)⟩,⟨Z1051,(R u48 Z2029 48),Z3620,Z1051⟩⟩,⟨⟨Z333,Z1288,(R u48 Z2331 48),(R (R Z3922 u12 12) u76 76)⟩,⟨Z634,(R u62 (R u32 Z1513 32) 62),(R (R Z2722 u55 55) u61 61),Z634⟩,⟨(R u82 Z906 82),Z1881,Z3325,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),(R Z2086 u33 33),Z3704,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1156,(R u98 Z2148 98),Z3787⟩,⟨Z403,(R Z1366 u59 59),(R u63 Z2396 63),Z3964⟩,⟨Z665,(R (R u32 Z1630 32) u64 64),(R u120 Z2901 120),Z665⟩,⟨Z963,(R u34 Z1922 34),Z3495,Z963⟩⟩,⟨⟨(R u65 Z231 65),Z1214,(R (R Z2217 u111 111) u123 123),Z3861⟩,⟨Z455,(R u60 (R u32 Z1412 32) 60),Z2525,Z4034⟩,⟨Z724,Z1779,(R (R Z2964 u123 123) u125 125),Z724⟩,⟨(R u82 Z1010 82),Z1988,Z3572,(R u82 Z1010 82)⟩⟩,⟨⟨Z314,Z1262,(R Z2299 u61 61),Z3897⟩,⟨(R Z560 u76 76),(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4111⟩,⟨(R u32 Z785 32),(R u98 Z1828 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u32 Z785 32)⟩,⟨Z1058,(R u120 Z2047 120),Z3639,Z1058⟩⟩,⟨⟨Z340,(R u18 Z1299 18),(R u62 (R u48 Z2341 48) 62),(R (R Z3929 u12 12) u76 76)⟩,⟨Z645,Z1532,Z2745,Z645⟩,⟨Z917,Z1892,Z3335,Z917⟩,⟨(R u18 Z1094 18),Z2093,Z3722,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
