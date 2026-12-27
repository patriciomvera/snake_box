import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1295201 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876003) (lf 155655) (lf 155655)) (lf 102815948431499) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 43433863667727) (lf 16913031292) (lf 43433863667727) (lf 43433863667727)) (lf 4094074931) (lf 53332555817037) (lf 3473723)) (node (lf 47830836387863) (lf 56630151028807) (lf 13208400238713586106406) (lf 3457387)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 132507057856721) (lf 1335320))) (node (node (node (lf 4764917767) (lf 11677491246) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 113811198828687) (lf 128657222615126) (lf 113811198828687) (lf 113811198828687)) (lf 102816351084699) (lf 995415378645057692) (lf 3424585)) (node (lf 50029859676187) (lf 7896134315035445444742) (lf 66527500754985) (lf 3309941)) (node (lf 53328528793617) (lf 936862535504150670) (lf 16309313747) (lf 16912449560))) (node (node (node (lf 2885787659) (lf 113262180548666) (lf 2885787659) (lf 2885787659)) (lf 97318524510375) (lf 118761685827734) (lf 3244315)) (node (node (lf 7674638256168252833928) (lf 15435874400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091037) (lf 53332555800609) (lf 3408215)) (node (lf 102814874558611) (lf 14027399305) (lf 15906726059) (lf 3506557)) (node (lf 1466531) (lf 101553901283135817486237712) (lf 8121147507) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 1794139) (lf 3162407)) (node (node (lf 12013756563) (lf 16913309820) (lf 12013756563) (lf 12013756563)) (lf 1663171) (lf 8929278099347788546210) (lf 3514795)) (node (lf 51131384569869) (lf 120410416439435) (lf 132507057873069) (lf 13087408144)) (node (lf 1035923583015338118) (lf 63228026200147) (lf 2072763) (lf 133051511095326)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 7852499029) (lf 974943)) (node (node (lf 87420906365063) (lf 15369617486) (lf 87420906365063) (lf 87420906365063)) (lf 1466519) (lf 68725718605853) (lf 3162431)) (node (lf 14429642899) (lf 56630151012359) (lf 128108608413863) (lf 3285391)) (node (lf 87421577519247) (lf 15906480269) (lf 132506990739632) (lf 1597464))) (node (node (node (lf 10134610055) (lf 119858445107246) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 65426915254295) (lf 3326211)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 1548349) (lf 6510338139) (lf 3359055)) (node (lf 32437673615379) (lf 7047028807) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 53328528744465) (lf 1712209) (lf 1099011914909499570) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 53332287348761) (lf 3359007)) (node (node (lf 3422740499) (lf 983136) (lf 3422740499) (lf 3422740499)) (lf 4228341791) (lf 106390194929471084095537184) (lf 3539287)) (node (lf 120409073885339) (lf 50033081294923) (lf 15772246187) (lf 3408255)) (node (lf 1417379) (lf 114912858284177) (lf 7986896983) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 1597541) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 12765570287955625001034) (lf 3162411)) (node (node (lf 1220629) (lf 15436021862) (lf 1220629) (lf 1220629)) (lf 696393) (lf 893029) (lf 3342691)) (node (lf 6936696433977169445004) (lf 8634058123378647646346) (lf 132507057627309) (lf 9664462864)) (node (lf 7046832169) (lf 63228026183699) (lf 1925339) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 16107462768) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 16443416787) (lf 8658067577)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 33539064422427) (lf 53332555702301) (lf 3195205)) (node (lf 14429642887) (lf 118211393167559) (lf 1044962122311188646) (lf 3457393)) (node (lf 87971601760398) (lf 12322848423588720623686) (lf 1990771) (lf 786456))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 26941189349391) (lf 103367511432038939215151126) (lf 3514795)) (node (node (lf 97316511015053) (lf 126458467762266) (lf 97316511015053) (lf 97316511015053)) (lf 68723570810909) (lf 6376087639) (lf 3490127)) (node (lf 50031738707987) (lf 7047028745) (lf 1925227) (lf 3539321)) (node (lf 10805813393) (lf 62128917192783) (lf 66528306159669) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 66526426865689) (lf 3490079)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 1548449) (lf 1859683) (lf 3473755)) (node (lf 120407194820747) (lf 50033081278475) (lf 62129722712141) (lf 3539327)) (node (lf 56628003282983) (lf 1080978823360118984) (lf 113643749955258445950943320) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 14832853203) (lf 3440943)) (node (node (lf 117108525670547) (lf 15704457322) (lf 117108525670547) (lf 117108525670547)) (lf 1679561) (lf 1941733) (lf 3457383)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 1974385) (lf 128652524994576)) (node (lf 32438747488267) (lf 120410953392339) (lf 2072701) (lf 13825064995)))) (node (node (node (node (lf 4764803079) (lf 1335416) (lf 4764803079) (lf 4764803079)) (lf 11879686315) (lf 14564368533) (lf 8658034785)) (node (node (lf 113811198697611) (lf 14362083414) (lf 113811198697611) (lf 113811198697611)) (lf 11584834534455804051482) (lf 121510733389981) (lf 3342661)) (node (lf 10330573015638421454856) (lf 127008023109831) (lf 66528037642343) (lf 3359091)) (node (lf 18144022470673) (lf 114912858300615) (lf 13651122103080490647634) (lf 15704342552))) (node (node (node (lf 40133852274697) (lf 11677925422) (lf 40133852274697) (lf 40133852274697)) (lf 11142049619144025096206) (lf 119311441649815) (lf 3522833)) (node (node (lf 6493974569610265067656) (lf 14630715482) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685107357) (lf 6376054815) (lf 3277139)) (node (lf 87421711769747) (lf 15638012103) (lf 1630362445917470762) (lf 3391869)) (node (lf 417827) (lf 53331750395921) (lf 112434676557187076642734132) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 66526426767385) (lf 3227941)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 614467) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 8043618172539877081226) (lf 99740291179273090748661770) (lf 68727060930637) (lf 9663963152)) (node (lf 11745419399) (lf 1080978823225868432) (lf 13872528070710125199448) (lf 15369224222))) (node (node (node (lf 43433863553039) (lf 16241279043) (lf 43433863553039) (lf 43433863553039)) (lf 11289920812058490978322) (lf 14698569883) (lf 3309875)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 1876181) (lf 57731273482311) (lf 3309929)) (node (lf 17044242358287) (lf 14027432139) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 14020102025498287898684) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204227498123) (lf 1744981) (lf 1056887)) (node (node (lf 87420906365067) (lf 117661569302606) (lf 87420906365067) (lf 87420906365067)) (lf 7852171315) (lf 68725987057755) (lf 3506491)) (node (lf 47830433718279) (lf 56630687899719) (lf 13208400238163494748198) (lf 3539307)) (node (lf 88521357615255) (lf 15906513101) (lf 132507057660081) (lf 11677319192))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 1761367) (lf 3227907)) (node (node (lf 6420178585566483398790) (lf 131955757547606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12550824107) (lf 1135028616763703452) (lf 3162443)) (node (lf 32437539397643) (lf 8486430125394151096454) (lf 66528037642313) (lf 3252619)) (node (lf 18143888220177) (lf 114363102478478) (lf 16309313715) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 118211594469526) (lf 3277083)) (node (node (lf 1204243) (lf 15704342624) (lf 1204243) (lf 1204243)) (lf 139100905906333) (lf 70925010313297) (lf 3424599)) (node (lf 120407060603027) (lf 15638143177) (lf 130307900137643) (lf 3539325)) (node (lf 1859747) (lf 132505178595533) (lf 8121147495) (lf 10603487262))) (node (node (node (lf 9887797121270329483274) (lf 786499) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849709) (lf 51133398278219) (lf 3211559)) (node (node (lf 14161240211) (lf 128658296356966) (lf 14161240211) (lf 14161240211)) (lf 1728707) (lf 1876069) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 129206509461643) (lf 139104127639725) (lf 113259361976336)) (node (lf 3288670247) (lf 63227623530515) (lf 1990891) (lf 10604183582)))) (node (node (node (node (lf 1597575) (lf 15704342563) (lf 1597575) (lf 1597575)) (lf 6862972516324592599178) (lf 7852433429) (lf 974911)) (node (node (lf 96216999387271) (lf 126457662455886) (lf 96216999387271) (lf 96216999387271)) (lf 1368215) (lf 68725987057749) (lf 3350935)) (node (lf 10671546503) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3375473)) (node (lf 720663361889681550) (lf 8707854109071898132620) (lf 132506990543024) (lf 13825064984))) (node (node (node (lf 11208351879) (lf 11677728814) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 52232641470487) (lf 3350935)) (node (node (lf 44533509398543) (lf 14630518874) (lf 44533509398543) (lf 44533509398543)) (lf 68723570860085) (lf 6510338135) (lf 3408207)) (node (lf 32437673615371) (lf 4899528713) (lf 132506789404873) (lf 3449251)) (node (lf 88521357631633) (lf 53331750412365) (lf 2007157) (lf 13087506460))) (node (node (node (lf 5033385995) (lf 15369453626) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 66526426882073) (lf 3408159)) (node (node (lf 5570224147) (lf 16912449632) (lf 5570224147) (lf 5570224147)) (lf 4228243487) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 102815008776339) (lf 58829174317131) (lf 1062978719843958954) (lf 3441023)) (node (lf 1876141) (lf 132505178595473) (lf 7986798679) (lf 10603749406))) (node (node (node (lf 112711552966797) (lf 1876163) (lf 112711552966797) (lf 112711552966797)) (lf 16174686381) (lf 12765570287955625000986) (lf 3244331)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 11953940565911115726914) (lf 958565) (lf 3359079)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 139104127393965) (lf 9664503824)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 1925307) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16241279011) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 14295916693) (lf 8658067569)) (node (node (lf 113811198713999) (lf 13825409102) (lf 113811198713999) (lf 113811198713999)) (lf 34638576115755) (lf 68725987057693) (lf 3227973)) (node (lf 963857191810515078) (lf 127007486189767) (lf 127558852591782) (lf 3482023)) (node (lf 87421510402190) (lf 12322848423588720623630) (lf 64329148555347) (lf 827416))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 34637770743847) (lf 103367511432038939215052822) (lf 3547567)) (node (node (lf 114909770817679) (lf 128657491050586) (lf 114909770817679) (lf 114909770817679)) (lf 68723570745373) (lf 6376087631) (lf 3539279)) (node (lf 50031738707979) (lf 99135754527527676485877768) (lf 59930565173323) (lf 3187075)) (node (lf 88521290514576) (lf 53331750412305) (lf 68727329415221) (lf 10469769244))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 62125695688749) (lf 66526963769417) (lf 3522847)) (node (node (lf 10134659219) (lf 15705350250) (lf 10134659219) (lf 10134659219)) (lf 1450145) (lf 63229100089443) (lf 3490139)) (node (lf 120409073901723) (lf 58829174300683) (lf 62129722712109) (lf 9663873040)) (node (lf 56628003266567) (lf 941365585509941392) (lf 13872528070710259515496) (lf 119857371365406))) (node (node (node (lf 43431850270727) (lf 15705071722) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 121510733373595) (lf 3457327)) (node (node (lf 10470203538) (lf 138554169589866) (lf 10470203538) (lf 10470203538)) (lf 1745097) (lf 2007269) (lf 3506535)) (node (lf 8117414157133615890572) (lf 5436448781) (lf 62129722695761) (lf 131951059927056)) (node (lf 58827831894059) (lf 133605092925651) (lf 14020102025498824900700) (lf 13825761358)))) (node (node (node (node (lf 1543626759) (lf 16912449571) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 16443482325) (lf 8657969249)) (node (node (lf 96217938911367) (lf 14362124374) (lf 96217938911367) (lf 96217938911367)) (lf 11584834534455803985946) (lf 139103053717661) (lf 3162439)) (node (lf 10330573015638421438472) (lf 118211393151111) (lf 62129454243913) (lf 3391859)) (node (lf 53328528793629) (lf 114912858267791) (lf 13651122103080490647602) (lf 16107044888))) (node (node (node (lf 13422895238) (lf 138550143057966) (lf 13422895238) (lf 13422895238)) (lf 11142112670088899674126) (lf 118211661586583) (lf 3424537)) (node (node (lf 7674638247921714299016) (lf 138553095848026) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16980091067) (lf 6375989279) (lf 3293523)) (node (lf 87421711769739) (lf 13490512009) (lf 1630362445917274154) (lf 3416479)) (node (lf 811043) (lf 62128917192777) (lf 138554908754148) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 62125695672337) (lf 14564376788) (lf 3260709)) (node (node (lf 10403111059) (lf 983141) (lf 10403111059) (lf 10403111059)) (lf 680003) (lf 133606435250403) (lf 3440993)) (node (lf 1286173) (lf 120410416455883) (lf 68727060930605) (lf 10939924496)) (node (lf 15503581351) (lf 1728595) (lf 2072819) (lf 126454441230366))) (node (node (node (lf 25840603750411) (lf 16241942642) (lf 25840603750411) (lf 25840603750411)) (lf 12550824083) (lf 990912328639266970) (lf 3359035)) (node (node (lf 17044108140563) (lf 16241328242) (lf 17044108140563) (lf 17044108140563)) (lf 1026937276964864194) (lf 57731273482279) (lf 3359083)) (node (lf 86441664234464075638292494) (lf 14832738507) (lf 13577380161132188991536) (lf 10469212184)) (node (lf 102816082665643) (lf 120410953375891) (lf 16980549853) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 1876131) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 5973385299) (lf 1056863)) (node (node (lf 96216999387275) (lf 119860592590926) (lf 96216999387275) (lf 96216999387275)) (lf 7852171285) (lf 53332555816989) (lf 3522875)) (node (lf 10671546515) (lf 56630687948871) (lf 128108608643271) (lf 3244397)) (node (lf 88521357615247) (lf 14027432077) (lf 132506789224625) (lf 12482723864))) (node (node (node (lf 11208302727) (lf 113261375242286) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 65426915254355) (lf 3260675)) (node (node (lf 7600770206283894702214) (lf 133055269191766) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12550824091) (lf 1135028616763637916) (lf 3244363)) (node (lf 50029725442059) (lf 8486466154191170060422) (lf 66528037642281) (lf 3375481)) (node (lf 53328528777241) (lf 114363102445710) (lf 16309182643) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 1777753) (lf 3490077)) (node (node (lf 1543675923) (lf 16107044960) (lf 1543675923) (lf 1543675923)) (lf 1135011022429847708) (lf 106390194929471084095537232) (lf 3473751)) (node (lf 102814874558603) (lf 14564270217) (lf 15772442827) (lf 3359103)) (node (lf 368681) (lf 114912858316945) (lf 8121147479) (lf 10940039198))) (node (node (node (lf 95117487743115) (lf 1597536) (lf 95117487743115) (lf 95117487743115)) (lf 11879702673) (lf 51133398278171) (lf 3309863)) (node (node (lf 14161436819) (lf 131956831289446) (lf 14161436819) (lf 14161436819)) (lf 1859779) (lf 827491) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 8043708269824413548682) (lf 139104396091597) (lf 117657408552976)) (node (lf 2751782921) (lf 63228026216531) (lf 1990875) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 14564368595) (lf 778303)) (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 11946737814) (lf 53332555767837) (lf 3547567)) (node (lf 118208171532423) (lf 98531217785703672605851654) (lf 127558852821190) (lf 3408241)) (node (lf 87971601793174) (lf 1695823) (lf 132506722107568) (lf 14362001432))) (node (node (node (lf 13355835527) (lf 11677769774) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 65426781003799) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 14630559834) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 68723570860077) (lf 6510338127) (lf 3440975)) (node (lf 50029859659787) (lf 5973352521) (lf 128108541542600) (lf 3473785)) (node (lf 10805829789) (lf 53331750412361) (lf 68727597867123) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 126456320278586) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 66526963769429) (lf 3440927)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 1432179320012783646) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 120407194820755) (lf 58829979623499) (lf 1941613) (lf 3473791)) (node (lf 15302230178) (lf 132505178579089) (lf 66528440393833) (lf 13087522846))) (node (node (node (lf 918820095555379338) (lf 15435874371) (lf 918820095555379338) (lf 918820095555379338)) (lf 16174686353) (lf 12765570287955624935450) (lf 3359023)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 1646787) (lf 1876195) (lf 3408231)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 9298240007368016167116) (lf 15369109520)) (node (lf 32438747504683) (lf 102158438002440724053245970) (lf 1794235) (lf 12483584058)))) (node (node (node (node (lf 1597587) (lf 16241680498) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 14832836821) (lf 8658067553)) (node (node (lf 96217938911371) (lf 138552290541646) (lf 96217938911371) (lf 96217938911371)) (lf 32439015923739) (lf 68725718491165) (lf 3260741)) (node (lf 84628054144109948558278664) (lf 127008023060679) (lf 127008761233574) (lf 3506545)) (node (lf 1318945) (lf 12322848423588720590862) (lf 64329148555315) (lf 1875992))) (node (node (node (lf 13745036271623) (lf 131953073193006) (lf 13745036271623) (lf 13745036271623)) (lf 25841409253391) (lf 119311441748167) (lf 3383707)) (node (node (lf 114910844559503) (lf 131956025983066) (lf 114910844559503) (lf 114910844559503)) (lf 11658617006051033448476) (lf 6376087583) (lf 3211601)) (node (lf 85231410240267290920763402) (lf 14027399367) (lf 59930564976683) (lf 3219847)) (node (lf 319523) (lf 62127843434513) (lf 68727597867093) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 12483231802) (lf 10403045515) (lf 10403045515)) (lf 26941189333009) (lf 53332287234073) (lf 3178789)) (node (node (lf 10403094675) (lf 16107044965) (lf 10403094675) (lf 10403094675)) (lf 12617908384) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 120409073868947) (lf 58829979607051) (lf 68726792478797) (lf 85771570872336)) (node (lf 10846892702916925472774) (lf 1080978823360118928) (lf 13872528070710259515480) (lf 10603986974))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 63225878437907) (lf 14698569931) (lf 3522863)) (node (node (lf 14228299922) (lf 133057014022256) (lf 14228299922) (lf 14228299922)) (lf 1876169) (lf 1892455) (lf 3539303)) (node (lf 1302559) (lf 7315628109) (lf 62129722695729) (lf 133050571571216)) (node (lf 58827026554891) (lf 118211795902611) (lf 14020102025498824900668) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 14832803989) (lf 3162371)) (node (node (lf 113810124955783) (lf 15369683030) (lf 113810124955783) (lf 113810124955783)) (lf 11584834533905444192282) (lf 139103053652125) (lf 3211591)) (node (lf 1269787) (lf 127007486173319) (lf 62129454243881) (lf 3424627)) (node (lf 18144022437905) (lf 113813078204559) (lf 13651122103080490516530) (lf 16241279000))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 11142112670088899641358) (lf 118761685926086) (lf 3490073)) (node (node (lf 7674638256168252850316) (lf 827488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992669) (lf 53332690018385) (lf 3342675)) (node (lf 102815008792731) (lf 14564335817) (lf 1630361895557480490) (lf 3441021)) (node (lf 1368227) (lf 53331750363153) (lf 134706416615636) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 62125695639569) (lf 14564376776) (lf 3309861)) (node (node (lf 12013723795) (lf 1876088) (lf 12013723795) (lf 12013723795)) (lf 811075) (lf 8634112179769926238370) (lf 3473761)) (node (lf 33537051025429) (lf 113813212455051) (lf 110016824881924623227781164) (lf 95667175669776)) (node (lf 127005338427527) (lf 50033618231379) (lf 2072811) (lf 128653464518686))) (node (node (node (lf 25840603750407) (lf 983107) (lf 25840603750407) (lf 25840603750407)) (lf 16308920467) (lf 1810525) (lf 3391803)) (node (node (lf 47830433718291) (lf 138554706460786) (lf 47830433718291) (lf 47830433718291)) (lf 1630279) (lf 13208400238713586335814) (lf 3391851)) (node (lf 86441664369572614550798358) (lf 15906480331) (lf 13577380161132188794928) (lf 10603446296)) (node (lf 96218878664843) (lf 133605092909203) (lf 16980484317) (lf 786467))))) (node (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 7852433491) (lf 1056831)) (node (node (lf 113809185431691) (lf 13825212494) (lf 113809185431691) (lf 113809185431691)) (lf 1466535) (lf 51133398229021) (lf 3277117)) (node (lf 118208171532435) (lf 47834057990151) (lf 128108608643239) (lf 3342701)) (node (lf 88521357582479) (lf 15906611405) (lf 132506990739664) (lf 548888))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 48934106587159) (lf 3293443)) (node (node (lf 7600842263877932630150) (lf 14362280022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 846779546229620890) (lf 1135028616360984732) (lf 3342667)) (node (lf 50031738724379) (lf 1646665) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 53328528777233) (lf 113813011087502) (lf 133605898215603) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 12483035194) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 66526963769431) (lf 3522845)) (node (node (lf 1812127763) (lf 16241279072) (lf 1812127763) (lf 1812127763)) (lf 4228341807) (lf 106389051217826615441096736) (lf 3490135)) (node (lf 120407060603019) (lf 1663051) (lf 15772442795) (lf 3383707)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 7986896999) (lf 95668115193886))) (node (node (node (lf 95118293049483) (lf 1876035) (lf 95118293049483) (lf 95118293049483)) (lf 16174686383) (lf 51133398212635) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 630857) (lf 860261) (lf 3309923)) (node (lf 121506840682637) (lf 8634004080183119200394) (lf 139104396091565) (lf 119856431841296)) (node (lf 7046766631) (lf 50033618214931) (lf 1990843) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 8633913991695749628042) (lf 14832804051) (lf 1720445434319323198)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 1531963) (lf 68725987057741) (lf 3178821)) (node (lf 14429708439) (lf 98531217821732469624815622) (lf 127558852821158) (lf 3441009)) (node (lf 87971601793166) (lf 44535523139655) (lf 1085497268139327664) (lf 14630469656))) (node (node (node (lf 11208417415) (lf 15369355310) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 103367511432038939215151174) (lf 3482023)) (node (node (lf 88520417992845) (lf 15369715802) (lf 88520417992845) (lf 88520417992845)) (lf 68723570860061) (lf 6510338079) (lf 3457359)) (node (lf 50031738740763) (lf 7047094345) (lf 131957033566408) (lf 3506553)) (node (lf 10805829777) (lf 44535523123217) (lf 66528306159701) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 128655343566906) (lf 9597722763) (lf 9597722763)) (lf 96218677297294) (lf 53332287332377) (lf 3473695)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 1548465) (lf 106390194929469984315408416) (lf 3440987)) (node (lf 102815008776331) (lf 58829979639883) (lf 68727060930667) (lf 3506559)) (node (lf 1368103) (lf 132505178546321) (lf 66528440393817) (lf 113260301500446))) (node (node (node (lf 918828891648401546) (lf 15436636262) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961229026328720) (lf 12765570287405265141786) (lf 3408175)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 1679555) (lf 1908965) (lf 3424615)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 58827831877675) (lf 102158438020455122562727954) (lf 1135040162709586106) (lf 1597603)))) (node (node (node (node (lf 873787397950750854) (lf 983075) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234829) (lf 16443449557) (lf 8658034801)) (node (node (lf 113810124955787) (lf 119861129461846) (lf 113810124955787) (lf 113810124955787)) (lf 11584834534455804051498) (lf 121510733455517) (lf 3293509)) (node (lf 10330573015638421454868) (lf 118210990497927) (lf 1908841) (lf 3539313)) (node (lf 18144022470681) (lf 12322848423038629232654) (lf 64329148424243) (lf 15435874328))) (node (node (node (lf 22541666230281) (lf 133052584837166) (lf 22541666230281) (lf 22541666230281)) (lf 11142112670088899674150) (lf 119311441748119) (lf 3244301)) (node (node (lf 114910844690577) (lf 133055537627226) (lf 114910844690577) (lf 114910844690577)) (lf 12685107373) (lf 6376054863) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 14564270279) (lf 1630362445917470794) (lf 3375485)) (node (lf 352291) (lf 62128917192781) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 138550948364346) (lf 11476787339) (lf 11476787339)) (lf 62125695688745) (lf 66526963769369) (lf 3195173)) (node (node (lf 12013707411) (lf 16108003440) (lf 12013707411) (lf 12013707411)) (lf 581699) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 8043618171440365453450) (lf 99739700883462732043010058) (lf 68726792478765) (lf 86871082516496)) (node (lf 10847144904496058220550) (lf 1080978823360086160) (lf 13872528070710259417176) (lf 10604027934))) (node (node (node (lf 43432789811215) (lf 16107724912) (lf 43432789811215) (lf 43432789811215)) (lf 11289668610479358230546) (lf 120410684874907) (lf 3162419)) (node (node (lf 14228357269) (lf 16107110512) (lf 14228357269) (lf 14228357269)) (lf 1745101) (lf 65427989127267) (lf 3211625)) (node (lf 18144022454295) (lf 7315496973) (lf 62129454063665) (lf 9664659472)) (node (lf 58827831861259) (lf 133604958691475) (lf 14020102025498824769596) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 102266258800686) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 16443416725) (lf 3187075)) (node (node (lf 113811198697607) (lf 126458199326806) (lf 113811198697607) (lf 113811198697607)) (lf 12685107371) (lf 1135028616763703500) (lf 3342663)) (node (lf 32437673631771) (lf 127008023044231) (lf 66527500755017) (lf 3277173)) (node (lf 53328528793625) (lf 114363102478534) (lf 13651122102529593851954) (lf 983064))) (node (node (node (lf 1006739467) (lf 13087752250) (lf 1006739467) (lf 1006739467)) (lf 11142112669538808283150) (lf 118761685926038) (lf 3522841)) (node (node (lf 7674638256168252850312) (lf 1876064) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980091053) (lf 53332555800657) (lf 3359063)) (node (lf 120407194837147) (lf 15638077641) (lf 15906726091) (lf 3473789)) (node (lf 1400995) (lf 62128917192721) (lf 138554908639444) (lf 10469965852))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 11879702701) (lf 14564360392) (lf 3326245)) (node (node (lf 14161207443) (lf 16912449637) (lf 14161207443) (lf 14161207443)) (lf 1630403) (lf 8929260084949279064226) (lf 3490145)) (node (lf 51129237069845) (lf 129207314800843) (lf 139104396091627) (lf 102264245534736)) (node (lf 15503515783) (lf 63227757764691) (lf 2072795) (lf 131951999451166))) (node (node (node (lf 43433863536647) (lf 1597560) (lf 43433863536647) (lf 43433863536647)) (lf 1089973376418857106) (lf 53332555817045) (lf 3440955)) (node (node (lf 17044108140551) (lf 16912449656) (lf 17044108140551) (lf 17044108140551)) (lf 47834058006599) (lf 13208400238713586335782) (lf 3441003)) (node (lf 86441664369572614550798350) (lf 13758980237) (lf 13577380161131920359472) (lf 286744)) (node (lf 129204361732267) (lf 8929188018558074372242) (lf 16980484285) (lf 1335392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24063b482591055 0x240e1d884ad0721 0xe8a482c33d05f5 0x13f2483c3a7066a) (w 0x1d1c37549098b86 0x19263a386489217 0x243646085191191 0x1464487c4570f2d)) (q (w 0x231422b879a9223 0x15c051491391ee 0x23a448788c0922b 0x245e3958728921f) (w 0x2466394872b0e1d 0x19b248dc33d08bd 0x1cac36d466d8e8e 0x133448fc729123b))) (q (q (w 0x1742491c5d51243 0x1b5a492c5190b86 0x24a60c089278c92 0x24ae31a87450c1d) (w 0x1752496c7470e49 0x1b5a316c62d0e52 0x1d1c3a247298e8e 0x183c498c6d7125f)) (q (w 0x1c9249ac4cd1267 0x249427e89379216 0x19ea49cc5c30a32 0xefc3b7467b8e8e) (w 0x18bc378493b91ca 0x1c9249fc503127b 0x2506307892f925e 0x24124a1c0290749)))) (q (q (q (w 0x251e1d2894586f2 0x1d144a4c7470e15 0x2536318872e9297 0x1c2a4a7c6330ca5) (w 0x12143dd49518cda 0x1d3c3074953916a 0x183c31987508e9f 0x1c4c32746538ca6)) (q (w 0xbf41d249558ce6 0xefc0d484cc92af 0x170c2e2889e92b3 0x12a4255889692b7) (w 0x23a42e588a692bb 0x12c4455495b92b6 0x5fa4aec95d1132 0x1714413495f825e))) (q (q (w 0x251c1d349619072 0x12a425787d2928f 0x22ac25a87d492c7 0x7cc11d496392c6) (w 0x259e3e387c912cb 0x25a644b83191161 0x195433bc7330ced 0x64a4b5c1c704f2)) (q (w 0x1424296496d821e 0xd741cf496f8672 0xaac2fa49718786 0x16224b9c6110b6e) (w 0x15ea4bac58d0706 0xea4bbc2570a4a 0xcf42204025804a 0x25243754979866a))))) (q (q (q (q (w 0x175c48c857a8dd7 0x170c308854f0a32 0x25ee1e182fa9293 0x143a4bec3350646) (w 0x1cec36c497f83b6 0x1fdc00b49818e72 0x1b8436f498390ba 0x1abe38986ae930b)) (q (w 0x132a358c6e10d61 0x51c00b4987924e 0x1d1c36549898286 0x1a0a4c5c6d70d97) (w 0x1cec33e498d8c62 0x1b4a4c7c64b0cfb 0x2624422498d931a 0x5a4c4c83f0fda))) (q (q (w 0x5143fdc8610ff6 0x5264c481490282 0x5a4c4c6cb0e6d 0x5a4c8c81d1102) (w 0x5a4c9c7ff10ca 0x1a623f6c83f0fda 0x197c17589958c56 0x266618c839e932f)) (q (w 0x9223a5c74b0c1d 0x284442499b83b6 0x25c442499d9052 0x18bc339499f8ff6) (w 0x264c04b88868ce7 0x220c04b80169343 0x2684255885d0fee 0x12b425b88989347)))) (q (q (q (w 0x20aa4d1c9a3134b 0x209a4d3c8870142 0x269c25588830142 0x209c255882a9353) (w 0x201640280169357 0x26b645f84a9115d 0x26be46584a91175 0x1b0a4a6c94d0ba9)) (q (w 0x26ce32689b18e56 0x1d1c35f49b58866 0x22a42e288fe8d7f 0x26e6389874c936f) (w 0x1b1a33ac6330ce9 0x26c4356494d929a 0x26f612f82d49377 0x1afc36b49bf857e))) (q (q (w 0x270e39d87389383 0x2322328c6310ca1 0x132a4e2c8990b8a 0x732318c6310dbe) (w 0x207441d89c784be 0x1fdc0e649c991c2 0x1a3c17547f7913a 0x238440e81cc9397)) (q (w 0x273615f82d4903b 0x273e42185c510a9 0x27463e885c50fc5 0x18ae0e3862b0cbd) (w 0x197e25c84ab0fa9 0x274e4c984a90ff5 0x8f44eac66d0dad 0x211c255884293af)))))) (q (q (q (q (q (w 0x25c04a882493b3 0x6f40e0828c93b7 0x53c0a587fa93bb 0xb8c22149df82a6) (w 0x2840c949e185be 0x27964c084ce93c7 0x5a4f3c14d0319 0x76c12649e9829a)) (q (w 0x132a4f6c26713d7 0x1d1c35449ef8956 0xe544f9c6d713e3 0x27de39d86cc93eb) (w 0x27ee23589f98d82 0x23224fec6af0c9d 0x1f8a4ffc6150c22 0x2322500c7d50c32))) (q (q (w 0x2732501c6170c36 0x232c41581cd138e 0x1b124e6c7ff117e 0x10cc362c501127a) (w 0x281e13582d4940b 0x1640514a09857e 0xc92505c3a5073e 0x26d40c04a0d85be)) (q (w 0x1f1c164881e936b 0xb2c16387c8941f 0x1cac3564a0f941e 0x23742e2889c9423) (w 0x284e0ed8512913b 0x22c250ac1db049d 0x145250bc8e707ca 0x140250cc2df05ca)))) (q (q (q (w 0x208c00b4a1b8a32 0x277400b4a1d8fd2 0x1fcc00b49dd93c2 0x12bc3e847f390b2) (w 0x1f6a50fc65f1132 0x1f72510c8c1095e 0x230a511c7e109a6 0x288c25788c709a6)) (q (w 0x1f6425788be944b 0x1ffc25787c4944f 0x1ecc09088aa8fff 0x264102824a9453) (w 0x127416181709457 0x25f42b48586945b 0x6f40f04a2f85f6 0x162419f852c83c3))) (q (q (w 0x171c4524a318b16 0x47c3db4a338b96 0x60251ac84d0fb6 0x186447b4a378ca6) (w 0x1632501ca03118a 0x1c4251cc33d0686 0x111c41c462f8c5e 0x12244554711904e)) (q (w 0xf6251dc7b31196 0x1bea51ec2f305ee 0x29063928a3f8e8e 0x15e4521c9190bad) (w 0x7cc14d4a45921a 0x25442bd4a47855e 0x1c76395871c9493 0x1cda38cc7470e31))))) (q (q (q (q (w 0x1c643854747947e 0x6b409c818c9497 0x293e39285d6949b 0x29460868107002d) (w 0x1c9a529c4f10add 0x295e2f98a559386 0x296644384b31155 0x195452dc7330c39)) (q (w 0x175252ec1c70006 0x2443af4a5f8b5e 0x2682530c8410f92 0x16b43f14a63813a) (w 0x1c6e39d871a94cb 0x166c533c7190e49 0x29ae128858a94d3 0x1f92536c1cf0a05))) (q (q (w 0x18740014a6594ca 0xcd4506461d8c3e 0x29be22b84ce8c3f 0x18d631a86fb0a71) (w 0x17e437dc9c30e19 0x29ce0a6899294e3 0xe9c30fc61f0745 0x29de10c820c94eb)) (q (w 0x20e253cc73b0cdd 0x224253dc85503e6 0x224a53ec8c7095a 0x232a53fc8c9095a) (w 0x2212540c895095a 0x296652c84a9095a 0x1a12541c3c705f5 0xabc2fb46338c66)))) (q (q (q (w 0x64a342c6050926 0x13b426f4a8581f2 0x19ec39b44df8386 0x2a2604e8190950f) (w 0x17d2545c4930be5 0xcfc1e94a8d8a9a 0x220a547c5890b16 0xd7c548c8870956)) (q (w 0x175a549c9a512ba 0x2a5e2678a95923e 0x2a661df82590afd 0x14642eb4a9b8c0a) (w 0x12b425787ce953b 0x221c25d87d4953f 0x258c1af8a9f953e 0x290e521857e9543))) (q (q (w 0x2a8e3be84af0f21 0x8ea548c9a51521 0x181441589011492 0x37c0c64a498c1a) (w 0x264c25787cc954b 0x16f23ffc7ff002e 0x1ccc32a4aa7882e 0x1f1a554c1c70d6e)) (q (w 0x1da2555c82b095e 0x12bc3ee4aad80ea 0x1c4c3804aaf9186 0x92a389c6810e03) (w 0x14ea558c21b0442 0x1c4c14d4ab383e6 0x1cec37e4ab58a76 0x264c25687f2956f))))))) (q (q (q (q (q (q (w 0xa6c38985389573 0x2aee31982968e27 0x1bf24a8c9510475 0x14f411d86fd94f2) (w 0x12b44234a798c1a 0x12a44cf4abd9082 0x29641c6809d1342 0x21142548846933f)) (q (w 0x2afe0a6814b1343 0x22c2560c54d0b0d 0x22ca561c8c10952 0x222a562c8c30952) (w 0x1ada563c8c1095a 0x2b2634786b78e66 0x2a5e1df8519152d 0x2252351c7330d45))) (q (q (w 0x21fc4f44acb8b5a 0x28450e49e99172 0x145c2eb4acd813a 0x18243028a9c959f) (w 0x2b4e2a785f895a3 0x2b56073841901ed 0x1bba56bc54f0af9 0xc641d34ad98e56)) (q (w 0xbc019844295b7 0x2b7e20a82fa95bb 0x2b861c08979087e 0xe7a571c0a10745) (w 0x24b43544ae58622 0x24b629685868d53 0x29aa573c31b0885 0x9c41464a6b8a9a)))) (q (q (q (w 0x2bae22585d495d3 0x1402389c60d0e25 0x1824302857f0dd6 0x826104824e95db) (w 0x2782577c0a1074d 0xa32578c85d021e 0x2bd60708af383c2 0x5a57bc105031a)) (q (w 0x1a3a3c0c7890f02 0x296e175800314b6 0x3bc0758039006a 0x2be60d181170232) (w 0x63a57dc10f0319 0x7cc3894afd8106 0x2bfe082818c8e27 0x265c0e34b01829a))) (q (q (w 0x225c09387ae932f 0x153c24485f89607 0x13b426e4b058c0a 0x223425688c289bb) (w 0x2094256882a960f 0x128c17b84a49613 0x12961df84cc8947 0xe7a38ac6e10e29)) (q (w 0x249c264435f86be 0x5f2586c17d1617 0x137a587c4b90202 0x1cec3254b118a16) (w 0x183c49785d49627 0x170458ac5ad125f 0x24ce49984c8962f 0x11a458cc9f70e91))))) (q (q (q (q (w 0xdc08c4b1b8c1e 0xd241a88a5a963b 0xcfc19a8512963f 0x2c3c4c7829a9643) (w 0xe1c2b74b0f823e 0x14f414a859e8adf 0x10ec21c84209647 0xe4c4f984c4964b)) (q (w 0x153c29b4b278762 0x9c19d803a9653 0x10cc4e084cc804f 0x4bc164817c8677) (w 0x1b3658986cc9657 0x2c4e097846d1656 0x2cb61f383dd14b5 0x944597c5170b19))) (q (q (w 0xd3c090846c9663 0x161c112856e9667 0x15a417d456f8b1a 0x2cde51c8589166b) (w 0x2ce62f485e30801 0x5f259dc9270999 0x175a59ec2c9023e 0x2cfe22b89219242)) (q (w 0xc642214b418a32 0x2d16241846c9687 0x2d1e1d2802b1415 0x2d2602e80550745) (w 0x2d2e235898b0991 0xd64314868b0d4d 0x1c5436f43598006 0x146c1dd85788d4f)))) (q (q (q (w 0x1c5609f818e8dbf 0x13225a6c58d1069 0x602361c6c3123a 0x5f248ec4311366) (w 0x4ec3d34b4f9676 0x2d460cf81a50f8e 0x1e0a5a9c4570991 0x1d243074b55833e)) (q (w 0x2d66249893296af 0x1d225adc4831265 0x183c39cc7390e76 0xbaa3a4c5f30e77) (w 0x26e437846998d32 0x20d428c89090c1e 0x242449b85d68de3 0x1ca426249b98a32))) (q (q (w 0x1bac27e47298e8a 0x1b8436346eb8af2 0x183c39c85f88d8f 0x1d1631987508e73) (w 0x17e25aec60f053a 0x249c0be4b5f950e 0x249448c857896c3 0x6343e349198a32)) (q (w 0x2d96088843e96c7 0x2d9e1d1802d073d 0x2b9c18d8029074d 0x2dae157829896d3) (w 0x2db62bc86a70989 0xc925b7c031074d 0x5fa192c39f16ce 0x262c2654927924e)))))) (q (q (q (q (q (w 0x2dce0b687a696e3 0x2dd63ae81a10f8d 0x1a3a4a5c94b0c1d 0x1a3e17586e50e66) (w 0x10c25bbc5191211 0xbaa5bcc6db1362 0x14bc28646938d26 0x2df6084844296f7)) (q (w 0x29445bfcb550f8d 0xa723f4c8230fd2 0x176c41d4a51825e 0x10cc4e084c49703) (w 0x2e0e22f843c9383 0x183a34bc69705d5 0x26543334b85896a 0xbf45c1466785d6))) (q (q (w 0x2e1e48f85d0932b 0x13f428181e70a51 0x14a6394860e83cf 0x1ca61c989f30995) (w 0xbaa5c4c26d0eb9 0x27d42664ac99592 0x1b4e37086d29717 0x1bc23a2c7450c1d)) (q (w 0x642378c8310b86 0x1d1414c4b8d8216 0x1bbe50886ee8e8b 0x120c5c289310995) (w 0x183c58c846a9263 0x2c6628b85d09423 0x5fa5c2c3190879 0xbf41ca4b8f80ee)))) (q (q (q (w 0x137e17284de9723 0x1372588c2df1621 0x70413f44dd8386 0x16f627985bc84ff) (w 0xc82270c1c309c1 0xb8c200432185be 0x82e0df820a8803 0xd92106c1bf0419)) (q (w 0xb8c1ff436585c2 0x25be277896e87ff 0x16ea191c2df0645 0x13cc2df45bb89e6) (w 0x83e0df820e8b7f 0xd9a1b4c2e106d1 0xb844a2436785c2 0x14be277852e928b))) (q (q (w 0x14b22b6c4f10ad9 0x267c4b1452d89de 0x2b3604b8acc933f 0x29da553c4f3154d) (w 0xb8c59c4a77837e 0x249630b89249673 0xc3a293c4e70a4d 0xb641ab430f85ae)) (q (w 0x16e627585b886af 0x9da13cc1b904f1 0x6d40ea42778372 0x1576274855c83ab) (w 0xfaa1f7c2db07dd 0xb6c1f643eb85b6 0x7e60db81f887db 0xc320ebc1b503ad))))) (q (q (q (q (w 0xb5c185430d85ae 0x135e0dd84d68617 0x136226ac1bb09a9 0x26a450f41bb8376) (w 0x268e4d18a1e89b3 0x2caa035c06b1459 0x25410449a9896a 0x28b62548b448413)) (q (w 0x25da4acc61b12b1 0xb7c4be49778c2e 0x24e630b893892fb 0x297a4f4c81913d1) (w 0x186c2524a5f8b82 0x25ae0dc896a894b 0x271a570c9e115c1 0x186c59349c78026))) (q (q (w 0xd6616c8358964f 0xcea4b3ca0f12cd 0xb6458f433b8956 0x2c3e1648b0e85b3) (w 0x2cb258fc4a916b5 0x12ac4e04b2b85b6 0x2cb62578b4e9383 0x2d2a5a2c61b16d9)) (q (w 0x12bc4984b4b8952 0x2d0630c8b409263 0x2a5a517c1cb145d 0xa54bc5c30c36) (w 0x18a400146278c4e 0x188631080028c53 0xa311c6230005 0x19540e340038c4a)))) (q (q (q (w 0x195632b81c68c4b 0x71a32bc659038d 0x19740e346598cb6 0xb3634482cc838f) (w 0xbaa32dc69105d5 0x1a8419942eb8d2a 0x19763a8860e8667 0x18ea307c74d0c1d)) (q (w 0x1cac199463b8e56 0x18f6370863c8667 0x18e2322c6e10c89 0x1a3431f46398d1a) (w 0x191e34686468c7f 0x1a6a344c7330dc9 0x1ccc330468d8e66 0x19a639986688cc3))) (q (q (w 0x1882166c7330599 0x1cd432a46218e6a 0x196e39a865a8cab 0x195a311c7230c45) (w 0x1c8c34946578e46 0xe38480028d23 0xbaa32cc7090cb1 0x1b5435d42eb8e12)) (q (w 0x189e36a86268d27 0x18a234ac6d50d2d 0x6f400b46298d16 0x70e0e18016837b) (w 0x5a0dfc1bf002d 0x72400b41c18382 0x1a2e40180168393 0x5a34bc7c5002d)))))))) (q (q (q (q (q (q (q (w 0x205400b469b9012 0x1aee40880168d43 0x5a36ac7a5002d 0x203400b46e19032) (w 0x5e3ad80168dcb 0x732004c0090399 0x4c0e6400f801e 0x7363f781cc8027)) (q (w 0x135226bc2dd09ad 0xb740dd44d585ba 0x135e27284d68377 0x6ea26ac4e509a9) (w 0x21ac40241bb89ca 0x1c8e17284dc8e13 0x70a270c4ed09c1 0x21a434541c385ca))) (q (q (w 0x73643581cc8d17 0x1a5a26cc9a509b1 0x21bc34d46978f9a 0x1a8643d86a08d37) (w 0x1b5235dc8770d75 0x21fc37046d58f56 0x1b9643986e48dc3 0x291a00bc761002d)) (q (w 0x12b4593472b858e 0x1cd625a8b128e67 0x2c7a3a6c197161d 0x185449847518c2a) (w 0x1d862e18b408eb7 0xe7a3d2c2df145d 0x27dc35547c585fa 0x200e48b85d68fdf)))) (q (q (q (w 0x294c112852d0b19 0x2daa404c92d100b 0x43c3e3480d824e 0x3c00481c09023) (w 0x20660728af2902b 0x162a434c00701be 0x14844cb486b870e 0x1a4c33c486f8a3e)) (q (w 0x15f213cc27907da 0xa4429d49319296 0x19e631386788523 0xe5a4d2c36916dd) (w 0x27f40bf4a2f9376 0x5fc3e34a47872e 0x2c4e02c8368961f 0x294a58fc3a5073e))) (q (q (w 0x2c9e2c3858d044a 0x11b25a0c7010c1d 0x122409385f91312 0x26a44084b4f855e) (w 0x63c027816a9023 0xaf416a4b6b8276 0x2dbe4958a4e96db 0x27dc5ab4b938a2e)) (q (w 0x5ac06980f4972b 0x18a4374416b831a 0x1bec2fa4b9789ae 0x266441246fb8afa) (w 0x28725ccc347069e 0x2e6e00780130012 0x20cc41a854f0e71 0x24c62a789308e73))))) (q (q (q (q (w 0x5f25cec31f0885 0xb525cfc74f0ca2 0x2e8e1288ba18552 0x2e9603983090729) (w 0xe423f7c7ef08d1 0x270c3764ba785fa 0x26264c4846a9753 0x40423589f90861)) (q (w 0x2eae2e083e50896 0x174a5d6c6cd08d5 0x26242fb4baf922e 0x17ca4c4c2af024e) (w 0x270c23485990a66 0x1c9c36587190a67 0x2ec62d685c10e4a 0x17dc406859708d5))) (q (q (w 0x118c5d3843c9767 0x3e42204ba787b6 0x2ede01581bc976b 0x28724ddc9bb085d) (w 0x2240c84bb980b2 0x24945208b289777 0x255a5dec5ad09a6 0x26224abc43300e2)) (q (w 0x2ec42ea49898912 0x2efe39285d49763 0x2f062ad8559132d 0x2f0e13582b705a9) (w 0x15e25e2c11d02d9 0xf94413494b9296 0x2f261ed843e978f 0x2ece24481271765)))) (q (q (q (w 0x2be25e5c25105a9 0xb42214bcd8c7e 0x2f4628b8586979f 0xfb25e9cb171071) (w 0x1a7c35e830f05d2 0x7c02180cf0c52 0x1af6481846908da 0x14f429b82130ab9)) (q (w 0x2f5e136858e97ab 0xfb25cdc82f1735 0x31c3144ac99592 0x14ec237804917b3) (w 0xd3c58d4bdb869e 0x11a41c784c49637 0x26c44fb8985085e 0x2f763a58b570e9e))) (q (q (w 0x240c5efc01f061d 0x14a25f0c3b10726 0x164c4974be38762 0x1c145ea85c117cb) (w 0xd3c58d83e10d22 0x1c162e08b57156e 0xea41d98b890b15 0x14da5eac4c51713)) (q (w 0x157c419834f09a6 0x127417d4be78a9a 0x13e42bc449d8936 0x1c2c29b8be11206) (w 0x1d3c4958ab70d62 0x17043a74be996ae 0x2fac4c28bd497d7 0x2c8e591846e97db)))))) (q (q (q (q (q (w 0x2c8c1f083e914b5 0x15e429e855103ee 0x20c428c84d30602 0xe4c17e801f16f6) (w 0x20bc41a83b11206 0x17043f38821105a 0x2f7a1f0c34f1072 0x196c1c983910d3a)) (q (w 0x11ba5f7c453097e 0x2f161ed8413178a 0x18bc1f085671735 0x2adc3a786b10c1e) (w 0x1d2c38e8b5713ee 0x178440f88390b82 0x1774419882309c2 0x1e0a5f8c5db106e))) (q (q (w 0x26145ea8bf388ae 0x2c8a5eac5c10e9e 0x12fc5f78ba709a6 0x11fc240834f0b82) (w 0x2e241c84ba78846 0x2f125fac43d05fa 0x2a943e34bc58582 0x4745e2812f0802)) (q (w 0xd3c5fa83db08de 0x1d3c3588b5713ee 0x12143d3847d0b82 0x2f16414883717aa) (w 0x47409780f916c5 0x1c441f2846f0862 0x2f5641c85c1104e 0x18bc1f08bf11789)))) (q (q (q (w 0x2adc3a786b10c1e 0x2f5441184e10e3a 0x1d2c4d88b5713ee 0x20cc1a788390b82) (w 0x20dc2f0881f0bba 0x2dca5e2c8290bb6 0x11ba5b9c11d024e 0xbec20c8b7317ca)) (q (w 0x17fc2fe85650a6e 0x20cc41788230a9a 0x27dc2f0881f0bba 0x20dc2e08b57156e) (w 0x1c125b9c4450bb6 0x1c1626283ad0756 0x1e9c1608aa70c01 0x2dcc382847d090a))) (q (q (w 0xf842b88bc5088a 0x2adc35889850c5e 0x1d3c307871d13ee 0x17041a7874b16ae) (w 0x20dc41984e1103e 0x20ec2ed85dd0bc2 0x20ac410882d1046 0xf8641488251072)) (q (w 0x13525b9c5250ba5 0xa042cd85d30a32 0x1a543738b73038e 0x17cc2fb855b0ab2) (w 0x245c4e18453089a 0x1d2c5ab8be30e3a 0x17ca2acc5c10b5a 0x16b42ac855b8a9e))))) (q (q (q (q (w 0x17045ab89c30906 0x11841c683e08ab3 0x20843f388390ab2 0x2fcc2664b73905a) (w 0xf6c21e4bc5832a 0x17744194bd585fa 0x2f8a5f8c83b17cb 0x2fd641c85c117e6)) (q (w 0x20843f3855917e1 0x2c8a2acc839105a 0x1140fc862907d2 0x154c18484d30a7a) (w 0x2fa4481839317de 0x1f9c2238559069e 0x1d2c38e86d30d62 0x1a7434c8b57156e))) (q (q (w 0x1204348866b0cb6 0x2dcc1938821105a 0x17045f58985178a 0x2fd423f88390762) (w 0x1a4616082d4808b 0x15fc2d881e3038d 0x1464269892509fe 0xec45f48be10aa6)) (q (w 0x18bc3a5891715b2 0x2f625f0c5c10c1e 0xf94218846f0086 0x240c1c9801f17c2) (w 0x1a740228559069e 0x11fc32d86950d32 0x2dcc1938bf50902 0x1b1c3698985178a)))) (q (q (q (w 0x20b41d88beb0d62 0x20e42e087e71042 0x10f406f8400808b 0x14ac28645598882) (w 0x2fcc41c4903862a 0x20ec2af8bec96e7 0x17cc28b8ac0978b 0x2f142d68bd98ba2)) (q (w 0x2d5c4e1874b122e 0x261426283a90b82 0x2c5c3824bc597d6 0x26145b98bc51066) (w 0x20e4410882d17d6 0xb52382c045106a 0x1e9c1608bc584da 0x6540d481a50eba))) (q (q (w 0x20cc5d3881e97c3 0x1c7455b85dd0bc2 0x1d2c5ab86b10da6 0x1704410882d17d6) (w 0x1c14241883b1072 0x1d725d3c711088a 0x65426683b30362 0x1384418890307c2)) (q (w 0xe34411855f17ce 0x261441d859108c2 0x13325f3c83917d6 0x1e0c5f08be99712) (w 0x2fac4c2883b17ce 0x2f6c4194be79072 0x1f9c410854d0abe 0x1774270850c8abf))))))) (q (q (q (q (q (q (w 0x6545f44bdb8a56 0x1a642af8bdb07c2 0xc1c17e82ff1062 0xf94218842f060a) (w 0x261455b8be7104e 0x2fac5ab86c70da6 0xe34410882d1046 0x20e42e0859108c2)) (q (w 0x12143d3847f0902 0x20d438284831076 0x1622022cba7008a 0xe422afc58b067e) (w 0x1cca382c39317be 0x178c419834f0d7a 0x171436b89f10d96 0xec45f184c50b86))) (q (q (w 0x20dc41c87e71042 0x163235ecb73008a 0x178c41b4ba784da 0x17cc2b2883a97b7) (w 0x208c201840705f6 0x1e0a5efc54d105e 0x17cc41d8be197c2 0xeb41d58ac9080e)) (q (w 0x261423684c5019e 0x1d3c49989f71386 0x20cc1a78b1b16ae 0x2084416854d17b6) (w 0x1145ed4be78846 0x174428b8bd697d3 0xecc564875d080e 0x33c1d483ad0756)))) (q (q (q (w 0x27dc4c2846d098a 0x1d2c5ab874f122e 0x2fa4419834f1636 0x2084416842317ce) (w 0x20d45b980451072 0x6c1cb4bd78d7a 0x135a5f3c3070866 0x1241cb853d060a)) (q (w 0x1b9c5f3861d0086 0xeb41d586951396 0x1ac44c2846d098a 0x1d3c4d889f7156e) (w 0x20cc1a7874b16ae 0x2f741f383dd17b6 0x20844168bd7104e 0x18765b980450fce))) (q (q (w 0x10c00f80cf172d 0xe4c23684690a6e 0x27c43658a3f0722 0x2e5e1a784c50dae) (w 0x4bc3d3816b0f8d 0x6542f3881f169e 0xe244c2883b0992 0xbec3a08565070e)) (q (w 0x33c564840317be 0x208c2368469023a 0x20dc410882d105e 0x16d42f9416b8a9a) (w 0x65437383e10d2a 0x1cdc29b84c909ae 0x27dc36587010db2 0x2084416816b0da2))))) (q (q (q (q (w 0x20dc2f188331072 0x2c9a0b5c54d08c2 0x5ac178852b0bb6 0x2e5c1d483ad0756) (w 0x2dcc3f388210a9a 0x178c419834f0b8a 0x187441c85c31062 0x11441b86bd106a)) (q (w 0xba4382416b871a 0x188435c869d07da 0x10c00f80cf0006 0xe441c9846d08d2) (w 0x131436b89f10d96 0x20cc1a7816b1712 0x18742e185c50bc6 0x20845b986bd106a))) (q (q (w 0x11441b88390fce 0x7c2418b80803f 0x18a200fc045106e 0xe541c880470036) (w 0x11617e850c8087 0x10bc21980cb07dd 0x32e2f28836808f 0xb52067c5df1075)) (q (w 0x3441f5416b8362 0x32a174c59b0b32 0x7c4148839162e 0x7e00f8829019e) (w 0x7a065c1111739 0x110200fc83917e6 0xdb429b438985fa 0x2604264436d86ea)))) (q (q (q (w 0x16b42ad43ab8bee 0x145419c850e875b 0xfae5bc84c887c3 0x11021f7cbd109f9) (w 0x261c0be455b863e 0xa46148846c8c3b 0x10ba35cc54d0b1d 0x40451b46bd860a)) (q (w 0xbcc19a85588e0b 0xbcc18a855896f3 0xbc42958b269703 0x270c48b8bd89713) (w 0x7e00f882a972f 0x5f24fec9fd0725 0x125c17d4b9d975a 0x6a43ae44998932))) (q (q (w 0x63c3f487830106 0x65441387c7031a 0x2f46318874e975b 0x132c5ebc9810bf1) (w 0x63a5ecc493055e 0x9fc1464bdb80e2 0x2f7e08581df17bb 0x2e425f3c1071439)) (q (w 0x2fa60c9844100e2 0x156a4a2c40d1289 0xe044824bed8222 0x19a40fc4905882a) (w 0x1c742cc4bef8c4a 0x9ec1464bf18e96 0x2fde1618b9a97eb 0x2c8c0fb83e90c51)))))) (q (q (q (q (q (w 0x11fc2f08699103e 0x1f9c410882d0902 0x3e44084bf98a7a 0x13244c5846c9023) (w 0x2ff65fb860097f7 0x1af62e383e50d79 0x2e225ffc3a90b15 0x1a3c26b4b89867a)) (q (w 0x300611181728d1f 0x13142f983a91581 0x2b0624186d70e6e 0x1892601c17908d5) (w 0xd1c3e24c058d12 0x2ece1578bb2980f 0x302604881ab031d 0x4bc09387c70f4e))) (q (q (w 0x301c2344c0b823a 0x301e35f86cb085e 0x3e40bb811d16c5 0x1b1c369843108d6) (w 0xc642864177832a 0x2443f4819096c7 0x1f1c5d6875d16a2 0x1fa60ca819f0352)) (q (w 0x1d7409f8091031d 0x6940d487c70f4e 0xc925a8c195033e 0x1fa25d6c39f066e) (w 0x5dc49947e98846 0x30361f281778e9e 0x2c3e0388acd161d 0xd6434f82e70619)))) (q (q (q (w 0x8402580c70c52 0x10c4217846908d6 0x131436b86bf0d96 0x2b340838a4c85cf) (w 0xe8c038895f0f8e 0x1f1a1acc01f104a 0x250c2204a4d97ce 0x21c50e49438636)) (q (w 0xa0c2dc4be7811a 0x132a2dcc5990b3e 0xe92607c3bf034e 0xc644cc89431772) (w 0x3046353857c9773 0x3e401481811499 0x1b2c23483db0886 0x132437186d7129e))) (q (q (w 0xd8c03887830fd2 0xc644cc83a5068e 0xd8e222801f104a 0x10c421780210619) (w 0xd8c6068826861b 0x20e42e0882b088a 0x37c2204363906e 0x29365c283191772)) (q (w 0x293441387111819 0x20e42e0882b06c6 0xd8e41b801f104a 0x20e42e084450a51) (w 0xe9a5dcc3a9106e 0x28f41fa8be70a8a 0xc645c0855916f6 0xb9a609c82f170a))))) (q (q (q (q (w 0x304c413871107ca 0x13d41b183a91772 0x7c41287e71042 0x14c441c85c11056) (w 0x174a173c8371052 0x245c2ee883b0b5a 0x146441b85c10e96 0x20e441a82e71062)) (q (w 0xd8e1d4852885cf 0x24ac48b8b191581 0x2e5c36d45298e96 0x2fcc29445318db2) (w 0x177441d85ad0b82 0xbcc18885588a53 0x20dc29488389583 0x17a441582e71052))) (q (q (w 0x11a440186ce85cf 0xda417b8b8307b6 0x2e64222834300b2 0x17045268999074a) (w 0x145c41b88331072 0xb9c2708b630632 0x20a400f88251046 0x20ac54a84c48a53)) (q (w 0x145c41b88390b82 0x13845b185290752 0x208c00f882505ce 0x200e0848b428a53) (w 0xac17d8a1d07e2 0xe941a1835b06c2 0x20bc4118a4d1332 0x16b40674a958632)))) (q (q (q (w 0x131436d89170ba2 0x2fcc2948a950752 0xc645b185150a2e 0x20dc41c85c11056) (w 0x209441182e709c2 0x30344144529803e 0xeb40674a958b82 0x170441a892b0e6e)) (q (w 0x2d443c140cf9066 0x20ec2d685310992 0x33c58cc5c10bbe 0x209c54a801f104a) (w 0x16b42ea40cf906e 0x2d462e085df1076 0x2d425cbc5ad0bed 0xea426286db122e))) (q (q (w 0x209c3888a95019e 0xb9c41c882b0a52 0x247c26440cf906e 0x14a61ed844285cf) (w 0x24cc48fc7e90f05 0x20e42e0801f104a 0x2a5641b883917e6 0x24ac3928a9d1069)) (q (w 0x2c625a8c5c11062 0x20a45a884c50752 0x2a544138711181a 0x24ac36b801f104a) (w 0x2a5641b88390b82 0x2a5234ec65b0d39 0x2e6a067c82b019e 0xf946034a95857e))))))))) (q (q (q (q (q (q (q (q (w 0x2ee61fb82fa9633 0xa445a283a91731 0x270c2f985f90b9a 0x1b643658a3f1256) (w 0x13225ccc54f0dae 0x7c4128b99123e 0x14943154b99906a 0xedc1dd86990bae)) (q (w 0xab436b8725098a 0x1ce449583dd0556 0x20b4413896102ee 0x5de41a87e71042) (w 0x6543858bcb0af5 0x1ce43a8892b0552 0x2e6441885c30a32 0x20a4419854f02ee))) (q (q (w 0x179c2f285e3103e 0x33c415883b106a 0x6445bf41779072 0x5da1eec19501f2) (w 0x10fa0bbc0cf0bb6 0x5da39cc3fd0212 0x5de41c882b17e6 0x25c5ccc95f0f8d)) (q (w 0xd761ae83a300e2 0x2f2e3ae81a90f05 0x2eb41a3846d1816 0x13143a783a90da6) (w 0x207c41486d70992 0x208c2f385e51256 0x2a0a5d6c01f104a 0xf1c5724a838786)))) (q (q (q (w 0x2fce17b845e95cb 0x2c4c1d24c0d85e2 0x24aa589c3191332 0x30564188c138b86) (w 0x1fa426486d71626 0x17942f18c0d0f06 0x7c41280cf1056 0x2d0a606c4451072)) (q (w 0x207c4148c151022 0x7c41285e70bca 0x1e0c1f9894f0fd2 0x131417d86e30dae) (w 0x30341d483c3078e 0x33c415882f1046 0x20e400f882502ee 0x1740c747e9888a))) (q (q (w 0x2e2422e4811874e 0x33c41585e3175a 0x1fa44b0844502ee 0x29341f98a828fd3) (w 0x2e264178823170a 0xa443d3834706b1 0x24b42a685f9055e 0x27dc41784cb0752)) (q (w 0x19744a78b57156e 0x2c7a148c8310b86 0xea417883598622 0x1cdc48f84cb0522) (w 0x20a4419892b0dae 0x179c2f285e3103e 0x20945c488310b86 0xdf44024291803e))))) (q (q (q (q (w 0xa46148883a900b 0xe7c1be8acf0b0d 0xa325c4c01f104a 0x9f407c85a90a16) (w 0xbf418e8433143a 0x7c412835d1712 0x179441485e7103e 0xd745678b2686bb)) (q (w 0x253c35f89170b56 0x1b8c36b86db0a62 0x2e6a1aec83b0992 0xdf42c5853184d6) (w 0x8a416a4b89873e 0x2e6c135858b175b 0x2584413835d032a 0x2c7a1aec5e30e22))) (q (q (w 0x2a945664b899712 0x47409783a30f8e 0x27dc234846b068e 0x2e2417e842f0d82) (w 0x301c36b84c9032a 0x207c414835d07b6 0x7c41285e70bca 0x178c3888961104e)) (q (w 0x2016402892c86bb 0x20bc411835d064a 0xd8c2f1801f104a 0x2c9a192c9610e22) (w 0x17942f18b1f0672 0xc941aec3c705e2 0x33c41587e90522 0x20e400f882502ee)))) (q (q (q (w 0x10ca067c0cf0bb6 0x1a9c266417785fa 0x111c26642918af2 0xd8e2e08838864b) (w 0xf1e221839d08f5 0x2dcc41b8bd31075 0xc741d347e99056 0x20a42f287e8863b)) (q (w 0x33c415883b0906 0x25861b188368fd3 0x2a9604880711731 0x12941d4875d074a) (w 0x1d3c36b8651099a 0x20942f0881f1256 0x10025c4c835003e 0xa45a18b99881a))) (q (q (w 0x29341d28059143a 0x2e12526c3191332 0x2f4e18c844101be 0x209c4b083191711) (w 0x1fa4414801f104a 0x3645c14b899056 0x29341bf82f702e2 0xdfe18c89991626)) (q (w 0x180420884171709 0xdfc1e1858105f6 0x1384286890317ee 0x20bc4118b890bba) (w 0x12143d387e908fa 0xc6441580cf1052 0xdfe413801f104a 0x2e2607180db1685)))))) (q (q (q (q (q (w 0x1741bc85dd06d1 0x1b8c4a78b0f074e 0x2e2452683a9099a 0x1fa418c837f023a) (w 0x7c41288271056 0x29362ee87e886ff 0x15cc27f802309f9 0x16e4231853717f2)) (q (w 0x20c42f884d316a2 0x1c6c55b874f0da6 0x1c843a58ad916ae 0x20b441a83bb0d2a) (w 0x20ac240847f1042 0x29344194b51819e 0x24ac36b84cd16a2 0x18a25a8c82b0fd2))) (q (q (w 0x13f438383e90046 0x157459181f709fe 0x161c109881f0a2e 0x159429b853d0bc2) (w 0x20841cf8b1f068e 0x20a424085f10fce 0x7de41984d30ae2 0x28c592813901cd)) (q (w 0xfd407885ab04e2 0x2c3c2cc859f001a 0x119c23180a90746 0x14dc17d83c1068e) (w 0x196c2a685650d6a 0x13f428b832f0b0e 0x7dc17e83110636 0x1c6c56c84cd0752)))) (q (q (q (w 0x1b5c32886d3156e 0x24ac3a78b570e96 0x15c42ee883309a6 0x208c1bf883116a2) (w 0x1204410882d105e 0x209c4b0883708fe 0x20ac41484850f4e 0x2094067847d0fd2)) (q (w 0x1bc441c41f7803e 0x20ac5b981f68427 0x14341a18b7a83ef 0xf065c384cc86ff) (w 0xc364e5868d0619 0x1b5c36384cd0776 0x20b441a892b0e9e 0x2ff2231c01f1042))) (q (q (w 0x2c7c2e885650b56 0x10bc18682fd0652 0x1b5c36d86bf122e 0x209427a8821105a) (w 0x2fdc2de860088cf 0x157658f82f70aca 0x11bc1a38aa50745 0x3c40b8468d9816)) (q (w 0x2b3404b813900de 0x1ad6038895f0f8e 0x1e0c08180350229 0x5c4098862901d2) (w 0x174029846f007a 0x1ad41d1834706d2 0x159c2b285ff05f6 0x1d741de869917fa))))) (q (q (q (q (w 0x27dc5df85ab0d1a 0x1b0435f894f0c7e 0xbf4189842f0d92 0x207c23384cd0aba) (w 0x2084416882f0bc2 0x12143d3847d0fce 0x11fc27a84631072 0x208c52680cf0902)) (q (w 0x20dc2e4882907ca 0x209441587e903ee 0xca42eb4035803e 0x1afc48b842f061a) (w 0xea426686d70db6 0x20e427a8821105a 0x11fc240801f006a 0xf942e4882b019e))) (q (q (w 0xd6414883703ee 0x1a645fc83550c51 0x167c01083030192 0x2adc38d8431085e) (w 0x1d3c5ab86c70da6 0x20cc01a883109a6 0x1f9c410882d149a 0x33c23f84810fd2)) (q (w 0x7dc1f285c91056 0x108c3888829106e 0x1fa42ef882b03ee 0xd61be839e8043) (w 0xefc25286a70afd 0x1fa42ed80208193 0x2f9c5668b748043 0x7de1f28430822b)))) (q (q (q (w 0xd1c18c8bc708dd 0x2dfa181c3a3074a 0x302c181830d8122 0x1b4c5e585e1103e) (w 0xd8c41487e90e9e 0x20944158021106e 0xda418e4303803e 0x1f1c604813b143a)) (q (w 0x4562ee811516aa 0xc6441383dd0865 0x1a4218ec3a705fa 0x341b4831d016a) (w 0x17740ca83c5022a 0x13043a786c71796 0x12143d3830312c2 0x843f480cf1052))) (q (q (w 0x2d600f88251056 0x134c1d282fd0425 0x1fa441885dd1066 0x287208ac01f104a) (w 0x30240c8813b134a 0x84e0ca8b550f8e 0xda41d3891f1419 0xf241098007001a)) (q (w 0x17741868115078a 0x12143d388370042 0x33c3f4882b1052 0x7e05a801f104a) (w 0x2f2a05ac3e5085d 0x7e4158021003e 0x2f8400f85db0fd1 0x177c3f4882b0042))))))) (q (q (q (q (q (q (w 0x179c41b401f8fd2 0x4041f2891c8043 0x4e457f40cf8b92 0x84e4c6829a822b) (w 0xa6a181c6191071 0xc0c00f430d8c66 0xc645a38514803f 0x7e00f882a8607)) (q (w 0x124c18ecbd70991 0xefc60884a486ab 0xf7624983aa86c7 0xeae24981a70755) (w 0x9da231c6070df5 0x13542cc859b07c6 0x18ac31286e90cee 0x9a43ae43e39782))) (q (q (w 0x1e0c4ac84679736 0x14e40f7881e8903 0x1a2431584d70bce 0x16dc2da89cb0d32) (w 0x17542928523076e 0x18bc48b857b0afa 0x1b5c36e86db147e 0x181c3f38821105a)) (q (w 0x20dc4a4854f0c16 0x157615e8b9a8983 0x245c2ea85ad0041 0x15d42eb45658db6) (w 0x123c2fc45758bf2 0x2f043438699056a 0x16d410886590c56 0x2e6c29285230b6e)))) (q (q (q (w 0x270c48b85d70baa 0x129416486d90db6 0x6c40d6875d0f8e 0x1f9c410882d02b6) (w 0x65400f860b0c0e 0x16dc2da8bc0856b 0x149429183e28cb3 0x249415982b1055e)) (q (w 0x17dc1d685f30ba2 0x1c6430586070b5a 0x245c36c89c30dae 0x14942eb43e38db6) (w 0x11ea33bc60b0c0e 0x2dac02c80f50826 0x63457f8029143a 0xae45078715027e))) (q (q (w 0x120c24988290f4e 0x49c235468788fa 0x178c26088328d13 0x245c2ea85ad106e) (w 0x7c30586070db6 0x119e1df84668983 0x94441c84c1098a 0x1a3600f860705aa)) (q (w 0x13044e189170ae9 0x182c30386d90db6 0x6943c14575803e 0x20e42ba84c90d23) (w 0x1a34154855d0f4e 0x1202346c01f0c0e 0xb5412888390982 0x20d400f868d0d0e))))) (q (q (q (q (w 0x8440f448196e6 0xad43d382af07c6 0x208441684c90aea 0x20d400f86070fce) (w 0x120441c81951076 0x20e2010c83b1056 0x8424987a7056a 0x20ec4158481106a)) (q (w 0x8422b88388043 0x6f2010c82b0f06 0x131215ac02f01be 0x27c41ca448193ea) (w 0x15d65c884408983 0xe9a343c2af0bf1 0x1a36573831b08ee 0xc6c220840d128d))) (q (q (w 0x14945e046b595ce 0x3344b546c18a46 0x4a409586288de3 0x1bee2e3892a8253) (w 0x27ea383c4851695 0x93a388c0b507ca 0x26d238ac24d14ee 0x15042c547c78202)) (q (w 0x208e2a68bfe8fd3 0x270c4c285f3099e 0xe92417c7270e5e 0xde41b4491d8142) (w 0xc1451786bc923f 0x11bc4fc842e92c3 0x26964f98392931b 0x116e22d82f308b9)))) (q (q (q (w 0x6a426683330db5 0x9a45b640398072 0x175c49b85008667 0x5bc06a817288bb) (w 0x7de2e481f681ab 0x2b5a49bc1270e55 0x9a405149b584a2 0x27d6006800704be)) (q (w 0x27e609084b502fd 0x93a4fdc4110b79 0x2da250ecaab039e 0xe9c02a87ff08f2) (w 0x2a7c50f8b890632 0x2ba414e4a2f92c6 0x29de0d387a2949b 0x1c2c38c8ae90b3d))) (q (q (w 0x4443ff4aa58c12 0x2dec5de8a20961f 0xe6421e84450fc6 0xfc43ef8a9f068e) (w 0x1f9450f8a2705f6 0x13843f08aaf0bbe 0x1f344b185e90bca 0x28bc48c8a209647)) (q (w 0x241423d87e314ca 0x258c5138605088a 0x1f8a48cc3a90f9a 0x288451286eb0a32) (w 0x246421e8b8505fa 0x2abc3f0854f1646 0x177c2f485e50fca 0xf2c17d87df07e2)))))) (q (q (q (q (q (w 0x18141d483c50792 0x2a7c50f8a270c12 0x1baa48cc7cd12c6 0x134c5328939097a) (w 0x1f8c28c86090c0a 0x12f42f287e0897b 0x1f142f8854f0dd7 0x28843ea85e9155e)) (q (w 0x287c48c8a9f1332 0x258c2ef87e50fbe 0x2c8e15787a28f8b 0x7cc56987470a71) (w 0x2abc51282af0a9e 0x17b42f485e50f92 0x1c4a3a3c9630c0a 0x2a1c5694713855e))) (q (q (w 0xe8a543c2af0e56 0x2d4648c8a9f010e 0x2d5618d808d0741 0x2adc11d8a6b0a71) (w 0x13f437a86ed0cea 0x2abc512851703e6 0x17b42f4856f0f92 0x182430685e508f6)) (q (w 0x1c417e89991442 0x2a7c1cf85df0746 0x29ae5138963143e 0x1a042a6893d07dd) (w 0x2abc512872b0e26 0x258c30485e90bca 0x50c3e487a307df 0x1f94535811d02aa)))) (q (q (q (w 0xbf404985df1556 0xfec3e2839f0746 0x2a7c4cc8a2112c6 0x1ffa0aaca1f1232) (w 0x287c5aa815516a2 0xe920aac919153e 0x20123e2c31b011a 0xe9418c83110bbe)) (q (w 0x55448c8aa1144e 0x29ae50f8963153e 0xfec535839d16f9 0x246450f87c50ffe) (w 0x2a7c4b1815506c2 0x287c0848b0e94d7 0x287c5a8c443161f 0x2da62ef896296ab))) (q (q (w 0x28825b5cb0f087d 0x287c17e83190dd6 0x153c54f89630faa 0x29ac3ef8b690fca) (w 0x1bae0aa8aa1155e 0x2d42535cb0f0881 0x287c3e287ff07f6 0xd843758963153e)) (q (w 0x258c54f891902aa 0x241402a847a82ab 0x1bae1b0839f074e 0x258c54f8a2716aa) (w 0x246650f843d0f9a 0x27961df89e515a5 0x1cdc146890b14d9 0x28943d18a650d0a))))) (q (q (q (q (w 0x3840a187c90fc2 0x182423d85ed0bca 0xbf43f287d512c6 0x10e454f831b0ffe) (w 0x162a536ca1f1232 0x27943ef8b5184ce 0x69c2f687c9055e 0xbec3d180a3070e)) (q (w 0x2b8420a84990746 0x111421c8a6d08fa 0x1f344b18a270c0a 0x1f940aa87570faa) (w 0x246418d8311155e 0x287c5b58a9f143e 0x270c53286848873 0x2d563f286ed14db))) (q (q (w 0x26141d48a6f1545 0x1a143ef87410ade 0x145c3f18a650a32 0x18243028b5509fa) (w 0x69c23e82fd0fca 0x2a7c18884990f46 0x1f345138963143e 0x1f840aa87570faa)) (q (w 0x17942f687c9144a 0x2c92537c9631232 0x58c34280e90b56 0x19ec4be86450e6e) (w 0x1d1c39587df0d06 0x140c0e7824f1556 0x13d4513860916aa 0x2a7c50f831b05fa)))) (q (q (q (w 0x1f2415785e50fc2 0x1d5c0d389630bda 0x1f543f2849302aa 0x133c53686d88d0b) (w 0x124c342843f088a 0x28943d183a9034e 0x16c02a87c90fc2 0x179408e81471692)) (q (w 0x10e4537847b0bda 0x258c54f8a1f0c0a 0x1f940aa87570faa 0x201221cc919155e) (w 0x12f2342ca2709ea 0x1f8434287df0a9e 0xc4421c83990bca 0x2a7c50f891905fa))) (q (q (w 0x2abc3f287d512c6 0x166452585788873 0x18143f18a650a32 0x73c57444bd8c12) (w 0x13fc3a3c59f0d0b 0x15e4385890b0e32 0x1ffa48cc6090c0a 0x12f2525c099013e)) (q (w 0x1f543ef83bf0a9e 0x2abc3f281550eae 0xfe451287e107b6 0x12f621c8963143e) (w 0x2b644b38b3109f9 0x182438186ff0cea 0x259c2a6853892cf 0x13c555838b03e6)))))))) (q (q (q (q (q (q (q (w 0xbf403887ff0132 0xf0c1cf83a316ce 0x1f2425e8ae505f6 0x289c2f6847108ea) (w 0xfec55787cd153e 0x10e41fc8a2507e2 0x258a21cca1f12c6 0x17a421c44bd8bd2)) (q (w 0x195c352443992c6 0x15442a983570506 0x14f42cc859f03a2 0x28fc38c82370a72) (w 0x183438b870b0cea 0x177c21c45538c12 0x1bac587443992c6 0xdfa352cb850caf))) (q (q (w 0xd6c27082fb1206 0xc643e68a271542 0xfe454f84390fb6 0x259e4b18a1f07e2) (w 0x29b621e82b50881 0x259c537cb0f1685 0x1f34270851514da 0x287c21c87db0632)) (q (w 0x2a7c4b183611542 0x259c1fc8a6e92cf 0x10e43ed896306c2 0x11ea4b3ca1f153e) (w 0xac48287ff07f6 0x1f344b18a2714da 0x287c18c83a71332 0x1f6c4b38a2f153e)))) (q (q (q (w 0x17a42704a2f8872 0x1f345178a6f8a2a 0x1f6c2f28a9f0632 0x28be50f89630872) (w 0x258c2f287cd14dd 0x10e43ed8a1f0632 0x2a6c3ef4a6f953e 0x19b417d870b12e2)) (q (w 0x143411f8517067e 0x1f2455784e103e6 0x289c30685ed0bd2 0x26640aa87570f9a) (w 0x258c3ea85e500e2 0xe9c51780991556 0x1f6c50f831912ce 0x29bc0e78a9f0872))) (q (q (w 0xfc43758b8482ab 0x1f6c18c8a2f02aa 0x287c51387cd0872 0x1a920aac963153e) (w 0x55425788650632 0x287c5a18a2712c6 0x195c2214439953e 0x287c21e8963153e)) (q (w 0x5542578865144e 0x19b62f289628caf 0x1ecc395862d0cfd 0x1824302811d0286) (w 0x17b442385df1196 0x18b60aa84af12c6 0x92a352c3991009 0x20165298583043e))))) (q (q (q (q (w 0x92a4b3c2631461 0x259c1068971938e 0x2aac404839b100a 0x2314352847b0c5a) (w 0x105446485ad1272 0xbf4513843f088a 0x2abc17b88c70622 0x10e4510866d144a)) (q (w 0x2a7c32b831b0ffe 0x17b42ef88cb143e 0x2c3c0aa84af12c6 0x17dc15787b28c5b) (w 0x1eca352c47d092e 0x47408f847b092e 0x18bc4da824a900b 0x17d4389873f1556))) (q (q (w 0x1c4e15786050a9e 0x242c3958a1d0a05 0x18243a187370c66 0x9cc2908aa89273) (w 0xa6427e82e903de 0x18cc48587190536 0x1ecc3a18737055e 0x183430284970d4a)) (q (w 0x258c230865f0c12 0x55425787fd117a 0x29e20f7c5ad0806 0x2aac1ab81f300ea) (w 0x272c12782510d46 0x145c28f81cf0b12 0xe3430484fd0a06 0x218c4b18461153e)))) (q (q (q (w 0xd5e0aa84af117a 0x1cac55582670495 0x15341ab86f50c66 0x24e42fb85f506ea) (w 0x1c4c46283cb0ed2 0x2d243d983a9055e 0x11ec02a805b028e 0x201446485ad03de)) (q (w 0x177c46585ed108e 0x2894316803d06c2 0x28844b18605155e 0x2a7c32b82fd0872) (w 0x554257866d118e 0x7be4b185e90806 0x11ec0a381430ffd 0xbec1ad831b0932))) (q (q (w 0x287c32b831103de 0x5542578865144e 0x17d20a1c963153e 0x24342d684fd1752) (w 0x1814462854f1192 0x2abc46382fd0c12 0x288433685e9144a 0x50c3d982af0872)) (q (w 0x177c46585ed108e 0x55425789630cae 0xa34070847a828f 0x140c28b81cf0ade) (w 0x14b44ba435789fa 0xa64138828d0486 0x2c3c1ab86f50c66 0xfbc55580990ffe)))))) (q (q (q (q (q (w 0xabc0a383c30746 0x211c0a187b3023e 0x232c2f48a250bda 0x7bc17d835b0bbe) (w 0xbf418d83110cda 0x289c304860d0cae 0x21944b18a9f143e 0x10e45108155095e)) (q (w 0x249453385988287 0x10d4513837e828f 0x7be2b88143143e 0x2a7c5138a4b128d) (w 0xfec0aa84af10ca 0x287c21a896307e2 0x7cc2a943578286 0xea4465884715ae))) (q (q (w 0xe7c48085df0bda 0x181401e8361010e 0x22f42308a9f071a 0x10d446383db0ffa) (w 0x289455783571556 0x219427081ef1442 0x50c1fc8155095e 0xdd625e8a1f12c6)) (q (w 0x177c4658aa515ad 0x10dc46383db0c0a 0x7bc5108a25155e 0x50c1fc886509c2) (w 0x240425e8a1f12c6 0x7be0aa84af06ae 0x7bc1d48475073d 0xdd43ff802b011a)))) (q (q (q (w 0x50c21a83fb153e 0x289c4a38a1f12c6 0x5542578865153e 0x287c21a896307e2) (w 0x11d40a141ef8286 0x2b944bd435792c6 0x7bc4628357073e 0x219454f8a27086a)) (q (w 0x50c1f88155095e 0x25420f7c963143e 0x211c1abcad703e6 0x240455785ed1196) (w 0x26425e85df1556 0xe9c03880290ffe 0xfec30686050882 0x7bc50f89630286))) (q (q (w 0xf0c46283c50752 0xdd60aa84af153e 0x232c486854f1231 0xfe446383db0bbe) (w 0x231450f89630286 0x28945108155095e 0x10ec51084bd155e 0xea41e183750632)) (q (w 0xfc417d83f9153e 0x289c4b18a1f0286 0xdd60aa84af10ca 0x19d438e8747047d) (w 0x7cc29c87030dfe 0x28942f6854d108e 0x12f4555838b155e 0x28840388099009e))))) (q (q (q (q (w 0x26641d187ff0876 0xbec1ba8943073e 0x2a7c51386090c1a 0xfc41fd83db10ca) (w 0x258c0a183f9118e 0x7bc0aa84af143e 0x153c0f98a4886eb 0x2d8c4658847121a)) (q (w 0x2abc27085df0bda 0x1ffc04c84bd1556 0x1c4014833f0792 0x11041d3839f118a) (w 0x2a7c1ba831115ca 0xfec0aa84af10ca 0x258c50f814307f2 0xc44535437583de))) (q (q (w 0xdd41ad836105f6 0x219454f8a2703de 0x287c4b1814307e2 0x50c2388155095e) (w 0x145c4bf414392c6 0x2b4c39f862f0af2 0x269c30283b50a9e 0x11f4191808f0ed2)) (q (w 0x17942f484e1160e 0x2a042f68847055e 0x11ec24c87b30bbe 0x10fc2218337029a) (w 0x25455c83fb020e 0x296411784d90136 0x219445f81430142 0x5545a888c482ab)))) (q (q (q (w 0x2b8420a82fb070e 0x22fc432814d08f6 0x41c221843f066e 0x296404a8ab907f6) (w 0x26c11784d90142 0x25d41e941558286 0xd9a1adc58d03df 0x110c19b8bf30bd2)) (q (w 0x2ae41fd8107087e 0x296411784d90136 0x5540a180950142 0x41c0a6819282ab) (w 0xe1e2f4871486eb 0x54455c815315ba 0x50c5488a5906ea 0xe2e52c847902aa))) (q (q (w 0xf1615781ad0f65 0x2a440aa838b12d9 0x43c0a1438b8286 0xfbe5cc84408793) (w 0x257221bc31b15ce 0x179c21b43c98792 0x64c55f814f1326 0x5540a1895d0792)) (q (w 0x7021e4c8470716 0x17b41e440dd81ba 0x27b451e43c9908e 0x27ac5064437835e) (w 0x10dc5064439866a 0x5540a1843b07fe 0x99c51e4437866a 0x43c21c4471816e))))))) (q (q (q (q (q (w 0xe0424c84a708e2 0x17942ef843708f6 0x2bbc571818f066a 0x50c4c9836102a2) (w 0xe2c0aa8865117e 0x2bbc5498714886f 0x140868031005e 0x41421b40318286)) (q (w 0xe2c0aa81430062 0xe1a21bc3c9051e 0x264c1c3c1d9051e 0x10dc0c98151029a) (w 0x10de1e481550286 0x10e6577891f0749 0x11c62c4821f0025 0x2b4446282670496))) (q (q (w 0x134c281890b0e4a 0x23244b785a9118e 0x18245f982fb082e 0x73c0aa8865117e) (w 0xc64561831105fa 0x111421b895d0716 0x137407080e3087e 0x10e418d8319037a)) (q (w 0x10dc4ae838b10ca 0x230c0aa81430326 0x23144868aec892f 0x2b0c133849984a2) (w 0x2bbc12582fd0632 0x2d2402e805b0752 0x25741c581cf092e 0x5540a18193086e)))) (q (q (q (w 0x93c02d8714892f 0x64c1e4828f092e 0x152a24bc1550286 0x178c24c8b110b06) (w 0x2b0c17e81cf0752 0x824577824b0632 0xe2c5a4805d00b6 0x50c0c9843712ba)) (q (w 0x642104c49702aa 0x50c125849985a6 0x251422044a782aa 0x2b9c57784bd874a) (w 0x6bc0a144d98636 0x28f42a08a3089bb 0x2f0226ec8bf09ba 0x147428d828501de))) (q (q (w 0x14040b185f70bf2 0x19ec49e86450e6e 0xabc14d86810d06 0x1e442ee89af1476) (w 0x218c304860d0c0a 0x1ecc0ca87fd117a 0xf2426e897d118a 0x73c24b811d0322)) (q (w 0x129c12081eb0272 0x110c17e8b891586 0x22fc26c81bd01c6 0x50c0c988650412) (w 0x10dc4ae838b02aa 0x3bc2a483a281df 0x5541c58497094e 0xf26070828c81df))))) (q (q (w 0x82426c80ef1326 0x55445f81430326 0x43c21b895d0716 0x3be0a1843712ba) (w 0x63c08681511571 0x29640a183750322 0x41c4f341559522 0x25404d8ab90413)) (w 0x2a4452c814302aa 0x10de19b83228717 0x91a24bc443087e 0x4a785a6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(15,95663820357678),(16,1135039059170410542),(18,13423141001),(19,1630345),(24,62568774142065437192544351),(26,1067467474789310662),(28,21269757543346214365297005674597916689),(33,67963555842068352477073370509482319890),(34,127558852821063),(35,56831352566439494956843066013801676870),(53,9334975834338937225364),(90,846786654426053264943509856326),(100,2596428235151942711924780267995153),(101,127008023134343),(103,19109559211242595657995519003260559374),(106,8117414157133615882380),(110,873796744135131270),(119,11744837727),(138,87971601817747),(148,123615100291544634567647238),(161,1294431),(163,2454463750954215499967082181361746),(164,707150362641645626),(170,113260436242527),(181,103365905457297),(187,103370499912668569821437974),(221,194621209395299),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(234,1324083581899038726),(235,1324114368224616454),(240,126455515504774),(243,59822521210100598451387586619736916038),(247,72846340862397194249306256),(251,103367400751576146292432918),(252,10994520702001000833034),(260,986406526632845459),(261,837765199746654346),(262,1053944578930204810),(263,1053944579064422538),(265,12802319643320634392602),(315,1378133375302656018),(316,34457559077345611443757074),(319,133053390676114),(328,2596428236361126799470541478166560),(346,950366185211486346),(358,1751934893556088862),(364,2028466290842674116885172300431366),(371,113945981302062516437450784),(372,7505328436485266815150815311478868),(373,14794739153262386675778),(385,571996610391690727780498260112),(389,12027664488512367419398),(390,15975159623998677270554),(391,12027736550504451858438),(398,2596457946921811380668208729522208),(400,963883583378350214),(401,1035941177416278150),(402,871548477747684348347026112544),(409,95118494507153),(413,2596440612436383308479007469862934),(426,2596457946921811380666007826989085),(427,21270183513565901021192847237761589262),(428,70730204196260227071967433),(429,8892375591904674709648),(430,1135040712935071945),(431,1058466322915647686),(433,2596428236360868531539409442701329),(434,981897982156300426),(435,1053955576194228362),(436,1053962173263995018),(438,1630361895557636173),(442,986406526565638286),(447,8855477612254001307846),(451,8080462112294161145915),(452,118761685434439),(453,113261443022943),(469,2596457949339663019895266176376849),(470,940873120095347694268727517276),(480,21270102396309607776060447882545332256),(482,5940567732801147215931),(483,544759813907237043329574289551),(484,91269868208275),(494,2596457949339663019895266176401437),(496,127008761258150),(497,3936251688831021646868733900778557884997058589),(501,21270041497080665636292930020198055958),(502,12470512451469814947858),(503,73148055835491134084399250),(511,1089988771796639890),(512,1089990970819895442),(539,1035947225132884102),(540,579421832480570821402724253834),(557,1777878),(558,316949224417000725294166360102),(561,309520072839564486373655674928),(563,6530931090557260931118),(568,8892375603997691961491),(576,2596388618048186536252679733690382),(587,8486470663288824971398),(588,97317450596494),(590,9335079443521531822237),(593,138553297944732),(594,106389641527148872540094481),(595,788223404419588238),(606,564565645462396047514156581006),(608,15237433987234829746190),(618,194620672491619),(619,194621209362531),(620,564565645314677955543927210119),(623,16242229475),(624,133056612294850),(659,13282160193960348811304),(660,118210788769875),(662,15638249672),(663,16108036296),(664,132503030841390),(665,38094512531770451473069501516647638381518255775826),(684,8929206035155875692742),(685,1040450275608019079),(686,103915527053358),(687,132506990485680),(690,7160153632256728474611912515715118),(694,1135039063399416012),(698,827009236169668756929677746190),(732,7545972485668620737230982064275538),(733,16913441010),(734,16443654356),(735,16913440980),(775,1909596618668884030),(782,21269615559050743809752956564605714454),(783,69521130766660912129622150),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(791,3481969),(792,129662016957052695708565536),(793,3547451),(794,1860046026913366058),(796,3547409),(797,3449113),(798,3514649),(799,3547417),(802,3514653),(803,3547421),(804,3383583),(808,3514655),(809,1292603469719126078),(810,14499591230488700059682),(812,20771641895413477735266988153133924386),(813,14499591248083033849922),(814,1945625415687847998),(816,3186983),(819,10884029409635961733186),(820,3186987),(825,3481903),(826,3547439),(827,13872496541112807710761),(828,11326598117525976858630),(829,3383611),(830,3416379),(834,10066747431),(835,114852675792881974466011165),(836,104575551798932480008347677),(837,80273610948709),(838,66196621656182987506696327),(839,282281160255261593010564563010),(840,783679664563691549),(841,3318099),(842,14942313105852063088706),(843,711649014735487006),(844,15052993570294320398402),(845,1035908187906162790),(846,12064621030353373036610),(848,1089951383434608754),(851,3023201),(852,3088719),(855,3481935),(856,3514703),(858,68916704750337343626526855),(859,3187027),(860,1085495067505197165),(861,1080944184179867760),(862,846785747288966696202599587919),(863,3383639),(864,20771641885508748347590385332159676450),(865,103670111835338168452448288),(866,12654997916502299557926),(867,3514711),(869,3383643),(870,2842911),(873,3514715),(874,702641815480746012),(879,111225898279994892151955529),(880,80273610948728),(882,1053922586415644778),(885,564566854609590104025751634059),(887,2941263),(888,34458075442046894512341019),(893,15237587128865224638526),(894,2973999),(896,3481963),(898,2596440611529651937663506589097998),(899,316941969865886788396133883930),(900,125903880405126),(904,2393609087853084119218301054795802),(906,8633913992245169733770),(908,3383667),(909,3416435),(910,3449203),(913,15705358563),(916,2596388618048186500223332623056910),(917,94905289007684416478355482),(921,34155733486843123370377230),(922,27808651491856696322809878),(924,133605160050835),(925,1715941834691952702),(930,316948316837003123958430973978),(932,316950433342874385868051415102),(933,1891582220159402046),(934,26296350451642499535708185),(935,1927611017178366014),(936,37783285731457754703839264),(941,309520676712101922135804739615),(944,299615645461932319830211559449),(960,80273610948632),(978,596757225119548087985425981574),(994,968388282986668167),(995,19608019702233996015977962838052511758),(1012,1085496716772638891),(1014,837749804301860922),(1015,12359741918334014865482),(1017,927821796849270862),(1019,14362706006),(1021,981864992377716826),(1025,1040449725517127827),(1028,623994626214575619725585907912),(1030,94905288935628472513347613),(1032,7637843847213575422091),(1034,1026927379682263186),(1036,8486452629095348068486),(1038,16912842876),(1041,132502963200081),(1047,62644757797872224630054093218005057568),(1076,126457998590099),(1077,1085489020191482032),(1079,20106703344301110340738612848971055138),(1102,15369683063),(1152,783705507583754289),(1153,1085494518957662409),(1154,1026942225639678146),(1155,113813011112078),(1156,13208413749512468447302),(1157,3383655),(1158,126451421356128),(1159,15435874393),(1160,8486047271590759768153),(1161,16107044953),(1162,6420237140058287759494),(1163,3449209),(1165,14564360401),(1166,936862535235526815),(1168,2596448046424069914591512800919584),(1169,2596448046424512636449281830158368),(1170,13872496542763753201752),(1171,106691171848117653227126798),(1172,106691171848117653227094030),(1173,1860057022767808574),(1174,8892393619499203035336),(1175,38690090871222505315172414),(1176,2596457949944716284063034502529072),(1177,316948316947827721182896439328),(1178,316948316947827718983336312864),(1179,94905289007702009469853725),(1181,8855473062466563088465),(1182,3481959),(1183,15680263944040574664742),(1184,1697927436182470718),(1187,68916778559838786648817806),(1188,37783396483988588098945072),(1189,316948317538186588533857845310),(1190,12655042961845429108824),(1191,3547423),(1193,8855419025868775497821),(1194,2482463),(1195,6937099130071479023229522543820815),(1196,106389641527148872540037137),(1197,15436791927),(1198,14631485535),(1199,708130115585585138057680773134),(1200,2332732148481149351820365128089614),(1202,91277847263391892245962766),(1203,8892393619499202764973),(1204,8043712770668483002454),(1205,34458075442046894512341010),(1206,118208171557006),(1207,15637995687),(1208,1026916933717614734),(1209,14020088512500382261301),(1210,132506722082992),(1211,13577348635934796931113),(1212,118211527385238),(1214,72846267160992591470190726),(1215,127558852821167),(1216,3121505),(1217,963850593868234838),(1218,3514721),(1219,86745150360733360006496288),(1220,316950433268988321034756644893),(1221,2892123),(1222,2393557093464592176565495817355290),(1223,2580767),(1224,1134987379708313724),(1225,80273610948704),(1226,968390482211700807),(1227,2028448957264014187371642338213922),(1228,1040449725382910154),(1229,127005405601962),(1230,8043496567099238236206),(1231,119856566493279),(1232,119859250454586),(1233,963850594203779167),(1234,13023824698389683585038),(1235,716150962276384814),(1236,10551947470165694996502),(1237,117659421892654),(1238,15369715807),(1239,138553095848031),(1240,3449175),(1241,2810143),(1243,138552827412599),(1244,316949224417041257691483930694),(1245,101251891247713338159415366),(1246,103365838479520),(1247,139099966382240),(1248,2596440612436530886939045735743510),(1249,3416445),(1250,14362271840),(1252,138550344384558),(1253,14315123807345938333762),(1254,87969252507694),(1255,117660227395642),(1256,117658348347422),(1257,981864992377716831),(1258,2892079),(1259,13023680565607273906190),(1260,117660227199034),(1261,716150965162065966),(1262,968356393055764614),(1263,842260551895662682),(1264,14430003350),(1265,932341340804694166),(1266,21270183513565901648517269676431245329),(1268,5866762749257175728218),(1271,106390194929469984248299552),(1272,3383631),(1273,2892111),(1274,797232252404785295),(1275,3416411),(1276,86441553689108172293513230),(1277,16443654355),(1278,10588854480660022771726),(1279,1056893),(1280,10604257310),(1281,1966209),(1282,2393581855892376708450113976320022),(1283,132503769030816),(1284,139104395567264),(1285,62871780463815627174445190),(1286,1035945575462789254),(1287,102266259619903),(1288,316948316837138248991225921562),(1289,127558852591791),(1290,127005338452110),(1291,8929260079443331440723),(1292,15503745190),(1293,108203325499062034197168166),(1297,8929278060856559296542),(1300,981870487116439579),(1301,932347939015483531),(1302,12765709902292852490266),(1304,1085497268005273776),(1305,133055269232743),(1306,8486340030308973068315),(1307,316948316837003108563388907534),(1308,132505715417264),(1309,1135026963334561885),(1310,131955691233424),(1311,3383659),(1312,3088747),(1313,316949224417041258240568590384),(1314,4665271158064301238768307924566096),(1315,1906742119637174596216205915406350),(1318,94906801834354894711373850),(1319,15200693644017347133528),(1320,94904034426425421198606367),(1321,1135037413930401964),(1322,3121529),(1323,13909421561056567591004),(1324,14631419999),(1325,2028448957264014187361744988487686),(1326,2028404384168011861222355525255174),(1327,13872528070710057959509),(1328,6862832853051513225232),(1329,7637668199130452459598),(1330,1134993975368638494),(1332,13909376520112424370226),(1334,7969961822627082592394),(1336,13614273655876677763132),(1337,8080390061846948790368),(1338,8486466158039661658246),(1339,5829873742162616893457),(1341,837765196256469035),(1342,133054732320863),(1343,13825409119),(1344,138552290541663),(1345,8892357580805304344770),(1346,87421510336535),(1347,2596457948433337581042625440620570),(1348,932333094467453063),(1349,114852675792886373586575389),(1350,14020592919508079771708),(1351,8892393606303452627088),(1352,14362984543),(1354,139100905914414),(1355,299615645461932318731236802577),(1356,111225898279992692725637137),(1358,113643749955258445749608536),(1363,16443654361),(1366,648571126053855247),(1368,103915594293390),(1369,13355929156954310008879),(1370,267427389981714209783853432858),(1371,3416427),(1372,927821796849270879),(1373,15975159623998677336106),(1374,113262180687930),(1376,8929206035155875651785),(1377,126458467762271),(1378,128657491050591),(1379,126457662455903),(1380,2312442308819152052944432278290450),(1381,9298086821201158496334),(1382,932332543839166510),(1383,13873000952519625457752),(1384,13872496541113814605912),(1385,114852675792884724251983932),(1386,65591974148331096654397587),(1387,111225898334040836727767088),(1388,3449191),(1389,1040449725315760270),(1390,118211594215559),(1391,8412710712439907877058),(1393,936862535503962271),(1394,1085485721589465289),(1395,968389382498336903),(1396,11141300275),(1397,113643749955258445950803993),(1399,932356186829086879),(1400,13087531094),(1401,1035925782508257414),(1402,8486285985463774896262),(1403,8486285988213157945478),(1404,381132868086438622483239765877504878977034),(1405,118208238706842),(1406,720663361889640587),(1407,87971601793171),(1408,120407261962387),(1409,8043744272225300602907),(1410,940872212958198064136441004061),(1411,128656685744223),(1412,113261375381550),(1413,86745150360733360006561824),(1414,21269615559050744104900861743958540310),(1417,70730683825120790760251596),(1418,316950433453563861357854130238),(1419,38690238458685344117882942),(1420,68625614536136685305107811785943744599),(1421,2596440615458919240968511177744446),(1422,84628054184646193696653329),(1423,8634058125577939419334),(1424,127007620407462),(1425,5829873757557658968094),(1426,73752592532275843088703636),(1427,9298244509318241714380),(1428,13356005721448725102666),(1429,2028466291749516060052333485178886),(1430,2596388616234354967852985130106902),(1431,132505111232617),(1433,856686849419560108616812060701),(1434,72846525415409622799892653),(1435,596757225045783636285458874541),(1436,129206845071506),(1437,86745150360733359738060832),(1438,86441664356061815668711446),(1439,2596448046424069914591512263655449),(1440,1634877041399283774),(1441,1040449725517127830),(1442,279807093712985205293582057552),(1443,62871780463815627778539664),(1444,114363102093451),(1445,316941969902793790644325449754),(1446,8560226095692426117166),(1447,316950432973840415854866948125),(1449,871548477747684348347361263641),(1451,1873567821649920062),(1452,2596457949944125929702580897972253),(1453,2596457949944125929704231910490144),(1454,316948316837003123408071114778),(1455,11622025295916046188604),(1456,106691171848117653227126806),(1457,1044962122311327951),(1458,118761685926023),(1459,114363102478471),(1462,96768634388637),(1463,38690090871215908245405758),(1464,104879037654952797627088928),(1467,13208413754460270772294),(1468,8929206035155875668169),(1469,8855477612254001168582),(1472,8929264583050610270409),(1473,968390482211700934),(1474,1040450275608510671),(1476,1040449725315375251),(1477,2596388618048038926270742678208526),(1478,87971601694855),(1479,708130115142863265445177409553),(1481,70424651904035451478671422),(1482,1562819447361355838),(1483,114852675792889122835365948),(1484,1089990971155439762),(1485,11678351406),(1486,1906774311216573471323296314376214),(1487,316948316837003108563388940310),(1488,11812470845),(1489,10737918001),(1490,100949106390483070995275783),(1491,132506722107537),(1493,2454456316664039130489589294383129),(1494,130303940468896),(1495,15532735037344119160936),(1496,1427417853996387398106950811082083670709436498),(1497,517286693199637728055689100903967705489437),(1498,118761685827607),(1499,873790146729861258),(1500,73450656207258018903507091),(1501,720663361621205127),(1504,20771479616325677961960456857401491490),(1505,132503701921952),(1506,132503768924305),(1508,118761685434451),(1510,589385676642052962122825025625747024388106),(1511,968389378673074311),(1512,316948316947827721182359568416),(1513,1040450275608486035),(1514,118761684885575),(1516,2596457946921811380661609713369117),(1517,87971601793039),(1518,1089973375546343570),(1519,8929264565454598455431),(1521,2596440617272418659862646610321470),(1522,139099898724398),(1524,6774859662702258768415708425093199),(1525,15790989454375851376702),(1526,127008090284167),(1527,2028384577127457100133599765872650),(1528,316948317648898574874971881534),(1529,14564303048),(1530,102815478497427),(1533,2596388618048186549767876326457370),(1535,132506990280785),(1536,66497856851808571939332244),(1537,856682920336854876226505072655),(1538,13097638680886774136866),(1543,871548477452536443168008413201),(1545,15237587132163759521854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1295201,get4 s1295201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1295201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c0a8814d1571 0xd9c23d44dd94b2 0xcdc22f82f7082a 0x27741fd8443087e) (w 0x43c0c980950136 0x12ac25688830286 0x154e52c85e901de 0x61426e81d90e29)) (q (w 0x17b41c5814302a2 0xe2e2a98a590bd2 0xf641ff838108f5 0x2dc2878585147a) (w 0x17a42f2824d09c2 0x2b8c19a8a0d03b6 0x21744c1836115de 0x12ac08781050216))) (q (q (w 0x2840c9818f01de 0x93a05bc1430716 0x2bba19ac1bf037a 0x27621ffc2df05c2) (w 0xffc0a68335070e 0x28405b815302a2 0x2bba1c3c1430716 0xe1c18d8ae708ee)) (q (w 0x5440a683350062 0xffc05080b702a6 0x1362018c1430716 0xda205bc0a1021a) (w 0xe1e188854917e6 0x38c221843f12e2 0x2840c9805d0ff6 0x22bc2558897016e)))) (q (q (q (w 0xe2c07784a90062 0x11c41ec44778286 0x9045f9852d035e 0x10fc4b88311051a) (w 0x1fec0c980e101c6 0x11dc5718aef0632 0x12ac44b80b70322 0x3bc2548031115e)) (q (w 0x2de0a1838b0142 0x16c238c2d30495 0x2840c88193016e 0x225c08781430716) (w 0x3bc25584a90062 0x25c40840318286 0x43408387fa816f 0x6345c4899e81df))) (q (q (w 0x50c05b80ef0322 0x3be4ae8a590632 0x6344cf809d15e9 0x50c1c5c10f0322) (w 0x3bc4ae8a590062 0x11de28c88b881df 0x230a26cc1f31185 0x2e240c645538bc6)) (q (w 0x4340c8456f820e 0x2dc2b7899f1326 0x257452c81430632 0xe2a05bc0ef0952) (w 0x2dc4ae8a590062 0x103422040b78286 0x29ca077c31b15ce 0x298c0c7438b82a2))))) (q (q (q (q (w 0x15be0a1838d15fe 0x15bc1c5809d1719 0x211a2b7c0b70286 0x13662f685e909b2) (w 0x160e0a18afb1521 0xb422183f917b9 0x53426e81890056 0x5542c1858582a6)) (q (w 0x15bc0a180b71522 0x15be37e853a82ab 0x6322c1c9dd1345 0x16140a1462d820e) (w 0x12b42558883016e 0xd0c289458582aa 0x16140c681428caf 0x12ac0a18883021e))) (q (q (w 0x268a2c2c155095a 0x50c0c4810f15fe 0x197e18c85148313 0x50c2c2809d0311) (w 0x27404b85828313 0x2c040c481430b0a 0x50a0c4c143016e 0x63a2c1c1890322)) (q (w 0x42c4c1458582a2 0x12ac05b81430b0a 0x43c2c1818902aa 0x50c58081430b06) (w 0x43c0c840b7816e 0x5440a689dc82ab 0x160e0f08bdc8313 0x53c02e83a70632)))) (q (q (q (w 0x2dc0c1818913a6 0x16162c881430062 0x176c4d784930d0d 0x96445a85890a9a) (w 0x94428b81af0ece 0x24f439b82370a02 0x1814340867b0ce6 0x2dc0a186090c1a)) (q (w 0x25a417e80311052 0x26ba336c4230952 0x7cc336872b0bb6 0x12a4414811d1166) (w 0x124c4d7466d8062 0x22e422b85db099e 0xa7434189850f1e 0x7cc0e7828d04e2))) (q (q (w 0xea42f188b30cda 0x18343028b49074e 0x20a402e811d032a 0x53c422813b0f62) (w 0xc405b81830312 0x161445b84a90286 0x60c0c489d30952 0x2c122c2c143016e)) (q (w 0x176c465466d855e 0xa7433d87370cda 0x18342c18af304e2 0x4ec3d988ab023a) (w 0x20ac0f984f5118a 0x274c0a78585108e 0xc405b81830312 0x178c2c1466d8286)))))) (q (q (q (q (q (w 0x53c05b81830062 0x274c27a86a38286 0x60c0c4866d1186 0x19b62c28143016e) (w 0x2d7a351c6a313a5 0x181449b8489055e 0x2dc0c185828d4b 0x297237ac0310286)) (q (w 0x21bc28081d303a2 0x19140b180ed01d6 0x15544648791127a 0x1a9434086830aae) (w 0x26bc51d8937055e 0x1a8c46186f50bb6 0xe9c4be82fd0806 0x2b6c561866d1692))) (q (q (w 0x20ac45587b3108e 0x161443188bd0ffa 0xf409d805d029e 0x4740ca860913a6) (w 0x2dc0c18189135a 0x2bd2075c1430062 0x60c01880eb1712 0x133a075c0b70286)) (q (w 0x1ad2076cad70d4e 0x60c07589e1135a 0x3ac34680b70286 0x3ae05b81430306) (w 0x18920c4c2590ebd 0x1a7418544cf8cd2 0x19d411b430b85ae 0x1da425487668b0b)))) (q (q (q (w 0x20ac25488288cd3 0x13bc5b188ce8cdb 0xc4336468d89da 0x50c075896c8cdb) (w 0x2b6c25e8b4281d7 0x10d44a344bd8632 0x12a445a469d881a 0x12a445b46a3918a)) (q (w 0x139452e46a5918e 0x12a446446a785ba 0x16b44d746b59172 0x1bd62f185dd0d4a) (w 0x1bf644484ad117d 0x1c4e1a183390881 0x179423c8add17b9 0x64c0a984dd0e87))) (q (q (w 0x13760758a590286 0x18e311863700c5 0x29640a1837509b9 0x8ac03040eb81d6) (w 0x43c0754061843e 0x12b43d940eb8286 0x50c15781ad0f5a 0x16b453f4375816e)) (q (w 0xa5c33f871d0b36 0x2c240f986090c1a 0x2bca26ec3750062 0x13741388ae90056) (w 0x2dc07581870062 0x137656384d30286 0x110c21f802d086d 0x13742f68abc886f))))) (q (q (q (q (w 0x13765408a5914fa 0xfe426e85e9160d 0x2dc0a18187086e 0x2f7226eca5901d6) (w 0x265a31bc5830056 0x1ffe2d787478b62 0x137652c85df09b9 0x1452402c057041d)) (q (w 0x2f72408c02b005a 0x21760a180b7030e 0x3c2d68a8d0459 0x270c16982d114fe) (w 0x21740e7823f0cde 0x2044053800d009e 0x13841ba81f3100a 0x179455e8b0714fa))) (q (q (w 0x177c54085ed0bd2 0x1c43068605035e 0x50c075818713c2 0xc45848a59016e) (w 0x27721bac4dd0dfa 0x27404b80b7030e 0x13760a180eb06ea 0x10fc20a831108bd)) (q (w 0x6141fd83c70886 0x3ac1ba80b7030e 0x10fa1e3c4dd0286 0x2bcc072866f88be) (w 0xdd404e81870062 0x2dc0a184dd01d6 0xfd420a843e8dfb 0x3ac0c384dd0dfa)))) (q (q (q (w 0xd62402c0b70286 0x201442ec2f112f2 0x50c075818706ea 0x2bca402c3c7016e) (w 0x2dc0c3803104fa 0x50c0758375013a 0x14e45208ad09233 0x18042c6854d0d46)) (q (w 0x2b0c16982d10a5a 0x2a9c35a80b7088a 0xe6c48c885d158a 0x27457980e5087e) (w 0xf1c26e803106ea 0x2dc0a180eb030e 0x206640c8442923f 0x201448c85ef123e))) (q (q (w 0x27405b81870062 0x13740a180eb06ea 0x2b1433681f3051e 0x105c07b4805878e) (w 0x6b413e85a901ce 0x134c35283fd087e 0x2dc0c38185100a 0x50c075872309ba)) (q (w 0x1a961e38ac51586 0x1a8c1e180350b15 0xd6336825104b2 0x1a944d0827b15e5) (w 0x2dc0c38031078e 0x50c0758375013a 0x28e417d43c789ba 0x94412c80350d46))))))) (q (q (q (q (q (q (w 0x19a433689ad13c2 0x110c20683750122 0x50c07581870882 0xc440c4035816e) (w 0x137404e80b7030e 0x1a960a180eb06ea 0x111435a86f50ba9 0x17a430489170c0a)) (q (w 0xfd437e4805878e 0x3ac0c38805087e 0xc4426e80b70286 0x1a8a402c6a506ea) (w 0x163422285d70a32 0x16ec21086b50a5a 0x1bf406b80e505a6 0x201433846fd95e6))) (q (q (w 0x182430286fc900b 0x137404e81870062 0xe6c1888ac30bc6 0x128c1ba80eb0d4a) (w 0x17a40a180b7035a 0x152a26ec3c70bba 0x15ec11d854d03d6 0x163435182590a32)) (q (w 0x1cb435a852d0c5e 0x183430284dd05a6 0x19a433680b700e2 0x137c56181430122) (w 0xe6c18885e90bc6 0xdd41e386a5073a 0xa321e3c80501d6 0x2d0c28a81c301ca)))) (q (q (q (w 0x2dc0c383c70632 0x3ac1ba809d012e 0xc6401a43c78286 0x1bd442e403586ea) (w 0x245c35a845f0baa 0x111401a823d0ce2 0x18145a18bd3081a 0x73c03886090c1a)) (q (w 0x27404b83c7037a 0x19b405b818713c2 0x7840a180eb06ea 0xdd404e83c70062) (w 0x78201ac14301d6 0x6f401a83fb1686 0xdd404b809d078e 0x50c075818713c2))) (q (q (w 0x26aa01ac0b70062 0x260a018c0350062 0x1d92075c10b020a 0x17b44ae4375835e) (w 0x9641ba43c7806a 0x124c1578a7086eb 0x2284454854f15ae 0x1d941df85e90bbe)) (q (w 0x18140d681af0f5e 0xdd41e389d912ba 0x50c05b80310956 0x177c4654375806a) (w 0x50c0d687b3055e 0xd41ba895d016e 0x137652a85f4878f 0x232422585ad0baa))))) (q (q (q (q (w 0xd444c86090c0a 0x232c2a786698f22 0x17942ef88c3118e 0xd44ae83c70bd2) (w 0x17b44ec437586ea 0xdd601a895d06ea 0xd445184ab1189 0xf140a1437586ea)) (q (w 0x232c2f689d9016e 0xf1601a895d0bbe 0x143c12881cf046d 0x17442a685170b12) (w 0x19cc2d6844b0bea 0x1cdc33f89170d02 0x181446483c78cf6 0x231c44c83750c12))) (q (q (w 0x219427085df1196 0xf1414b85e50bd2 0x136430685ed13b2 0x1e4401a895d0062) (w 0x166c2d688c88cdb 0x1c7433688c109a6 0x182430682970cfe 0xc426c85ed13b2)) (q (w 0x179446385e91186 0xd44ae85df1196 0x15345184297878a 0x22fc1ba82d30cd2) (w 0x2dc1e285df1196 0xd44ae85e5118e 0x46c01b86a68cdb 0x10ac081815f0b32)))) (q (q (q (w 0x1c644e18af9172e 0x1cc439287270c7e 0x19a42ea85550aae 0x1ff445e8863032a) (w 0x9d40d787691186 0x112c2d6829704e6 0x19b41e3829b0246 0x17a443284e10f22)) (q (w 0x179446385df1196 0x181430483751132 0xf14306803109b2 0xd44ae85ed13b2) (w 0x50c05b81ad0f66 0x20bc2ea40319192 0x229c01bc5ad08ae 0x1824302819505a6))) (q (q (w 0x1e342f288a506ea 0x2dc0d687af0926 0xc425588a90286 0xc601a895d0bbe) (w 0x3a01ac3130cad 0x153c2fa40b7845a 0x188433181d68247 0x1e404087568287)) (q (w 0x1f3c03a876282bf 0xc141ca415f82be 0xa5e1d8876284eb 0xa4630d83b10521) (w 0x1332189c081146d 0xdd630d83b1134a 0x21043e7811f0f59 0x1f7c08f87ba878b)))))) (q (q (q (q (q (w 0x124c26443c790a2 0x155655d865c8857 0x181c2428b7108d9 0x2435046058c1a) (w 0x22304c8d9001e 0x86c106462184be 0x243f646578492 0x922334c84b001e)) (q (w 0x3c00481bf037a 0xd3c399466d839a 0x19fe2238b4a8ce3 0x92c1248055176d) (w 0x1a8e1f28b4a8d03 0x19b2352c0130cd1 0x3c34b466d8026 0x1f6400987d90012))) (q (q (w 0x1ad653485d28d4f 0x182c30384dd0ba5 0x1bd6131868089bb 0x1bf61248287054d) (w 0x13762a7851909b9 0x16242c6838314a5 0xd3c1d986048707 0x20162d689888e67)) (q (w 0x26c0df481987ca 0x98c124824d03fa 0x98e093873283fb 0x78248cc2e70ba9) (w 0x644544891f8142 0x247e015891e9273 0x181c1d9834f0e51 0xf8419047298c1a)))) (q (q (q (w 0x18c6318872e9287 0x19fe30383e50cfd 0x1c5612781ff0e29 0x1ca24a2c9bb0729) (w 0x22544798947890a 0x259a4a8c8bb0f82 0xefc447495d8ace 0x12143e049638766)) (q (w 0x1ccc42249698906 0x213c420875f0f52 0x4740a7815112e3 0x52c0a6897092f7) (w 0x1ccc4ef4971823a 0x1b943f986d50fda 0x4744bd8971002e 0x53c0a5899292e3))) (q (q (w 0x32c21b497b908e 0x268604d89dc933f 0xb524d1c3f902ad 0x914105821b0432) (w 0x2774070828d030a 0x124c1f149ab821e 0x2144429875f12b2 0x1e143d4885712f6)) (q (w 0x20f442487eb10aa 0x178c2ee8021058e 0x87c28481af0b12 0x82c1078af30432) (w 0x111422181390c1a 0x26ac0c880e3087e 0x43c4ee80e1051a 0xe1c51e8ae28417))))) (q (q (q (q (w 0xc8c1208a3108be 0xcdc087828d03b6 0x6440d7821f0396 0xbe422f4387821e) (w 0x82c12083870cda 0x110c21f8337029a 0x38414689ab01c6 0x11c4105c10f13ba)) (q (w 0x1332120c10f0322 0x183430384a5052e 0x20ac163897a852f 0x843998be4870f) (w 0x20a43d388250eba 0x9641b144718c1a 0x21444d5c60d0c0e 0x26b623882c70ebe))) (q (q (w 0x8b42c6854d070e 0xbdc00983d300da 0x6bc168845f05f2 0x2bcc5c4850905a6) (w 0x4740c881950482 0x384146814d0272 0x110c21f8337088a 0x82c08789dd01c6)) (q (w 0x10dc0ed80a68417 0x26be5a1891e8483 0xea41d8858d10a1 0x132436b89f1072a) (w 0x1ea44228a61090a 0x26d6038860d0c0e 0xe541d483b11699 0x121426486d713e2)))) (q (q (q (w 0xb1c41487a7104a 0x1c43068607136a 0x1a4634887a6936b 0x26ee3c281a50f51) (w 0x9a44da8691058e 0x111422f82f90026 0x5d44b783870152 0x10fc19b814d0272)) (q (w 0x10dc0ed824105fa 0x384146820b135e 0x43c4ee80e30886 0x1c1e30387068417) (w 0xf4c37a831915e5 0xbe417b8a3d001e 0xf5a37ac05b001a 0x7820f7cadb03de))) (q (q (w 0x11044b781ef0496 0x103422f41ef92f2 0x7be4bc81ef136b 0x1eb4148c5190521) (w 0x271e3df87b70f76 0x221445a82911161 0x18344e387071172 0x20a438387a68523)) (q (w 0xe1c2f18971058e 0x10341d084010496 0x3408e8445086a 0x6440ca81510276) (w 0x16c02e81ef07b6 0x1c1a4e9c10f00aa 0x1ea4422885508ae 0x163423882c70f0a)))))))) (q (q (q (q (q (q (q (w 0x474579838715b6 0x25bc0c881af032a 0x224a238c10f0882 0x140426585190762) (w 0x1b44365893d0dae 0x1834305860708d6 0x1efc22b877a8da3 0x1b4624286d093b3)) (q (w 0x279e45c84570f1d 0x7bc4e9824b08e1 0x4ec02e805b07b6 0x6bc169828702a2) (w 0x43c10580550322 0x76c571849683df 0x16344d64471821e 0x11c4579838715b6))) (q (q (w 0x1bd4007822d0a9a 0xcdc4b7845f05f2 0x7bc21f8443088a 0xa1c16981af05a2) (w 0x17402d811d13c2 0x6540a880510276 0x43c10580550322 0x1d74399883283df)) (q (w 0xb1c41487a7104a 0x65408e85e312e2 0x54409d83870322 0x6bc00681ef17ba) (w 0x43c10580550322 0x16d42db886e8deb 0x17542eb8857069a 0x1b2c48b856708da)))) (q (q (q (w 0x2a5c36b86db10a2 0x1214108822d0992 0x2154334884f08ae 0x1ea4422884d0ebe) (w 0x20f442487eb0f0a 0x1cce306860b0c0e 0x2d2441d83a917b1 0x153454b88350ace)) (q (w 0x20c4116848508ae 0x20a43d387830eba 0x1ccc1638b9b1072 0xe1c37a8adb0bc6) (w 0x181c16981af05a2 0x17402d811d0c1a 0x6540a880510276 0x345ee80550322))) (q (q (w 0x129c08781ef0416 0x15402d819103de 0x1d820f7c10f0416 0x1584427420b876a) (w 0x121442887291462 0x4c42a88470416 0x6340ca80710c1a 0x1d7c42087851096)) (q (w 0x211442687a9011e 0x394146824307f6 0x2544ee80a1086e 0xe1e0f7896d021e) (w 0x2e2a37ac7130a59 0x1cce30686070766 0x110c22282fd108e 0x76c14680e5087e))))) (q (q (q (q (w 0x43c0c6819500e2 0x23c3af80a11082 0x4d45a549ad92da 0xb64001847f0c86) (w 0xc044f8839306a2 0x133439986d70612 0xe1d9860d0c0e 0xc09ac45710a9)) (q (w 0xfec0ad8845108e 0x10dc426838707b6 0x1e14420875f135a 0x5d441e88490fd6) (w 0x23c0c6819500e2 0x2544ee80c30142 0xe08781ef12da 0x244c24284770a01))) (q (q (w 0x6b42c689d9121e 0x27c456c86d70996 0xecc3998be90d5a 0x1c4306860b0c0e) (w 0xfec0c6819512da 0xa340e7844105fa 0x56e087843f01ca 0xed428086ef17d1)) (q (w 0x163446488c50a32 0x1834305815b1182 0xa340e7844105fa 0x56e087843f01ca) (w 0x258c4498761111d 0x1e2c44589a70b1a 0x6544b6860d02b6 0x1b420adc10f031a)))) (q (q (q (w 0x16343aa8773024e 0x1da43b3876f035a 0xc8c5bc871302b6 0xa340e781db0486) (w 0xf6c1fd80e505fa 0x65421f84410e72 0x284047822f031a 0x43c4b6809513ba)) (q (w 0xb66093870682b7 0xc061ed83fb0ece 0xc261b3847b0bdd 0x105c20a83678c02) (w 0x9f410f81ff05ee 0xcdc146824908be 0x4c18084430482 0x6b416982d10eaa))) (q (q (w 0x6340ca87690eda 0x2544ee80a1011e 0x56c222810f12da 0xd9a180c1ef0006) (w 0xbdc20a821f03fe 0x2a9c22f80130492 0x1ccc44482d305a2 0x39422182fd066e)) (q (w 0x6540ed828d04fa 0x82c3c74367888a 0x22e44ce88b51162 0x153414889c7024e) (w 0x16340368013045a 0x65430681ad05a2 0x1bd448d82f105ea 0xf6c222818d08be)))))) (q (q (q (q (q (w 0x25b421b83f507f6 0xa341228243021e 0x1c41b3843701ca 0x23c117810f031a) (w 0x82e4b680950142 0x23142a683b51489 0x914036858d045a 0x117c48d828d05e2)) (q (w 0x10dc37a83f501ca 0x221c222860b0c0e 0x90e45f80131192 0x14bc17b83d30b15) (w 0x138419b850f08be 0x39410f81ff0886 0x76c146824904fa 0xb4c16880130486))) (q (q (w 0xc0410588bf035a 0x23c0c689e102b6 0x25b404a89dd0142 0xe001810f03de) (w 0x1e0c415845705b1 0xb1c41c88290f4e 0x82e22b873282b7 0x21043af8855108e)) (q (w 0x25c0ad82438f0a 0x39413f81c107f2 0x276a148c3db00e2 0x1e0c3ae882b0416) (w 0x29c12182c71072 0xbf41488af30632 0x43c4f0843f0882 0xf6c0ad429180e2)))) (q (q (q (w 0xb1c5668b4307f6 0xd2c52f874685b3 0x20d441988370cee 0x159c2b1832907f2) (w 0xe4c2eb85d502b6 0x27c448b83db1076 0x1b5c36d844317b2 0x8b426682fd0a9a)) (q (w 0x13c02b83b30e66 0x182c30380a7104a 0x208441680710c1a 0x1d743d388390fce) (w 0xc0610882c71056 0x20d4194c3bf0ec1 0x394221839b0b1a 0xb6457986f51062))) (q (q (w 0x1d744158301159a 0xb1c5cd88390f06 0x110a16cc10f0c1a 0x163407283018736) (w 0xd9e087809713ba 0xfe442789471089 0x3c31b822d0ac2 0x10dc006804f00ae)) (q (w 0x21441b380a71082 0x2bcc37a884d0652 0x212c038810f0c1a 0x90a1b3c8550ebe) (w 0x90e2218b4305fa 0x215c30085df0941 0x175433b85ab0cb2 0x26ac36d854d122e))))) (q (q (q (q (w 0xc9c51c885112b2 0x90c206845f05e2 0x1ea442a884706ce 0x1fac3c2881f0ebe) (w 0x111416c883d1092 0xb4c0d782d10522 0x1c40ca8003035a 0x181c0f7896d031a)) (q (w 0xe087860d0c16 0xc7c14685a70a29 0x43c5ef81df0196 0x103459b41ef800e) (w 0x27840198add14da 0x1cca121c84b000a 0x110c42082fd00f2 0x7f440f85a515ce))) (q (q (w 0x2144121828d17ba 0x211c3af84570652 0x1bd416981af0cd2 0x1c08789e10c1a) (w 0x7bc42688550f0a 0x9320f7c1950006 0xfe40ad42438136 0x1d0c0ab429187b6)) (q (w 0xa44573899f0326 0x7bc0d682d30486 0x43c5ee8005032a 0xca2121c003000e) (w 0x16944cf42918352 0x2f741218a890322 0x43c0018007051a 0x6b423c815a8487)))) (q (q (q (w 0x6441ed819503de 0x7640158add0326 0xe001810f0486 0x1ea20adc6350dad) (w 0x1cca0f7c847090a 0x10fc221844505fa 0xb664f883928487 0xc9e31586e909ad)) (q (w 0xe4a1b3c34f0721 0x52c3164387869e 0x23c04a80168723 0xe440aa84778136) (w 0xcc1f7447f8006 0xa8425344a195ba 0x53c4ee81d9051a 0xc23b810f0326))) (q (q (w 0xb4415344a788fe 0x158e13d828d048a 0x64a316cad5087d 0x129c0a581070ac6) (w 0x64a23fc00308fe 0x18b2253c10d0136 0x129c0df81070546 0x2462151c003040a)) (q (w 0x1e2c44984570b5a 0x182c30384830e52 0x254446545638c1a 0x64c122828c8c6b) (w 0x6fc15180e5020e 0x9160018205094e 0x22042a7858b10ed 0x28fc29d854d0bc2))))))) (q (q (q (q (q (q (w 0xecc24284cb0dae 0x181c169886507a6 0xbb40ca80a90c1a 0x21641a787ab05de) (w 0x2772151c86107fe 0xa8c43944a7821e 0x81c0f5847f048a 0xa32122c0030bda)) (q (w 0xa8c372464383b2 0x52c1508643037e 0x7ac23f82450306 0xc2f68207040a) (w 0x9162418728840f 0x642103c1ad040d 0xe44151c10f1342 0x8160018205040e))) (q (q (w 0xe440aa80950545 0x2544b642078006 0x76412342a3829e 0xb4c08789dd0136) (w 0xc10282070546 0x52c13d82a6848f 0xc102820705a2 0x2244ee4205848e)) (q (w 0x267a044c10f0106 0x277404e802d07de 0x2772103c14f02a6 0xa32123c057005a) (w 0x53c15089dd15ba 0x43c221824712da 0x26bc0d58240848f 0x9ec5fa862d0326)))) (q (q (q (w 0x1c006814b0722 0x64a120c10f048e 0x29c0c94247805a 0x91a06ec0dd0547) (w 0x41c3164247821a 0xbdc200866e87df 0x158c448447f85e2 0x18d41218885111a)) (q (w 0x175c2d6882e8487 0x1d9c3ba87770906 0x182c30382430ef2 0xe5a121c43f088a) (w 0x23241a785d70d52 0x90c46188871156 0x111417e850f0a2e 0x181c21f8443086e))) (q (q (w 0x1384038860d0c16 0x1fbc1cb424393c2 0x22ac51d834f0c5b 0x18d630688c3110e) (w 0x23c2316c60d0c59 0xd3c3b887990416 0x158c44a462d8c5a 0x18b43b1888d1122)) (q (w 0x82c45c462d92d2 0x18b4442878f0ece 0x103422082fd0c6a 0x15b412183db0802) (w 0x17842f5822d08fe 0x1c40278097050e 0x25b42f382a70bda 0x43c4ee814f0402))))) (q (q (q (q (w 0xb4c0d681950006 0x3a105c2d1035e 0xc2f687fb115e 0x10fc2f384008487) (w 0x3c17a82f908be 0x20da316c10f13ba 0x20ec41c8021006e 0x183430586070f06)) (q (w 0x90c230862c806f 0x117a105c0030416 0x17b45e983f510ba 0x9ec2f58af307de) (w 0x64c05381070296 0x82c006814b020e 0x6bc0d682050006 0x115c2b284c8820f))) (q (q (w 0x1e9c41d88390926 0x183430586070f06 0x6b40ca82050006 0x1ec424988ba8417) (w 0x2b2c448424392d2 0x206c43788ea87df 0x159627385ad0b62 0x23d43ba832911cd)) (q (w 0x175c2ea85650f3a 0xca6306860b0c0e 0x23ec2b1c0790ac5 0x22e4478877711fe) (w 0x25442d688ee8acb 0x18b612180790e52 0x18d63bc85ad0ee9 0x18b44a885ad116d)))) (q (q (q (w 0x2462316c63500f2 0x190e306860b0c0e 0x1e743d085630ea5 0x190c22b878f0f32) (w 0x158e12185650c5a 0x159622b85ad0c85 0x1e2c4488893112a 0x17ac2f682430ac6)) (q (w 0x82c2f381af032a 0x1002105c003035a 0x274077896d02a6 0xc2f3820b15ce) (w 0x82e083810d000e 0x16722b1c5ed0005 0x11ac13886cf0e3a 0x91c019811d051a))) (q (q (w 0xf6c200840d0882 0x434003860d0c16 0x17542a68a568c5b 0x2d941208445045a) (w 0x22ac51d806d0c5a 0x231c2d6856308fe 0x232446585e70012 0x182c303820b117e)) (q (w 0x6bc16981ad0006 0x434003800505a2 0x41e00185e1020e 0x110c22085e71731) (w 0x64401683910417 0x41c086818d02a6 0x53c57d410d8006 0x41c1c8810d094e)))))) (q (q (q (q (q (w 0x1b0c0fb41078006 0x182c30383ea821b 0xd2459542418c1a 0x69c4a3434986a2) (w 0x90e1218a3a86a3 0x115c0d28a650c85 0xfae3f187a30fc2 0x129e22b81a906c5)) (q (w 0xbe014802f0499 0xf561ea82f107ad 0x1f444e884471245 0x158e17b83d287af) (w 0x15ea316c3b10995 0xf943e8466f8a32 0x2fac35883928d53 0x11b2361c4b3069e))) (q (q (w 0x153c4a546d1869e 0xd0c29746ef8c26 0x1c760f985388687 0x1a9a3a1c4830fa5) (w 0x2c8a3a3c2d5057e 0x1740ac475d82e2 0x1fbe0498ab08f57 0x27fc465861911fd)) (q (w 0x127416186009037 0x134c49f860e8587 0x21542258784904b 0x21660198a6c905f) (w 0x1b8219fc33f0a5d 0x28c2430c7810896 0x1a9a439c1cb0452 0x112c3c8487784be)))) (q (q (q (w 0x11244644881888e 0x229a48cc8810f3e 0x1e3249fc7e30006 0x1df24a3c89908ae) (w 0x251c00187d508ae 0xb241478919127e 0x4141e48afe8007 0x5340a881bc8793)) (q (w 0x24644a388a682a3 0x254622b87e29297 0x12141df8b710d11 0x183430387bf1192) (w 0x1e2c2248882933b 0x26b64ee89829343 0x1f52102c205114d 0x3c0de49af88ae))) (q (q (w 0x274e02b8248938f 0x9244edc1db1461 0x1a9a4f5c21b0452 0x274c12649ed857a) (w 0x27fe13586a693a7 0x28762e085e30fc1 0x25b40a7814b1359 0xda44834a1f821e)) (q (w 0x262c4f74a2185e2 0xe941a383a908da 0x27be25880a115de 0x1bf633681fb0df9) (w 0x1c92512c3050675 0x18a2513c9251826 0x138203dc69900f6 0xb8c15a42e585ca))))) (q (q (q (q (w 0x3ae08780ea856b 0x2b5a270c881128d 0x4c40a48818c26 0x251e3088b96902b) (w 0x7da517c61315a5 0x72c4ae41f78962 0x28ee2598b3292bb 0x2de2520c4bb171d)) (q (w 0x12d44af433d867a 0x1af625986bc92bf 0x8205ac5c90169 0x186c31640218062) (w 0x29162588baa8c5b 0x2f7a524c2db1591 0x184c5434a4b800e 0x1a76171869c94ab))) (q (q (w 0xb0a131c1a704c5 0xa44cf42c38396 0x289e30b8a26933f 0x2cda52bc611162d) (w 0x186c5f14a598396 0x299e2748bc094c7 0xd8a4c6c4b11319 0x139c36043638c36)) (q (w 0xeae30a83aa8d83 0x33a32cc4e90cb1 0xef401c40cf896a 0xef600886ea8073) (w 0x21ba375c61b13c9 0x12e43e3486f89ce 0x3b630980ec8973 0x129a1e0c6190781)))) (q (q (q (w 0x185c52744a78c32 0x20560e688148f8f 0x257a36fc61b0dbd 0x12c405a495f8592) (w 0x82e2f6820a816b 0xeb2316c4ad0c59 0x12b41ba43ad8c2e 0x259e0e5896686eb)) (q (w 0x2c6a256c4ad14c5 0x18545ec49e58966 0x1c462588710949f 0x10e225bc4b712c1) (w 0x115401c44398142 0x20962e388248073 0x2c621abc61306ad 0x1e41ca49618962))) (q (q (w 0x12ae25583050766 0xa0c13b804b0cf1 0x11ac23480c70206 0xf940fb859f0b32) (w 0x9de306860b09a6 0x17602e847306d1 0x2f3a239c84b0d49 0x7645ee46798052)) (q (w 0x2d42d6894c8d4b 0x25361f287069097 0x183403983070729 0xcec0388a8480e7) (w 0xc1e30586070e66 0xd6a19dc34908d9 0x49c351434984ce 0xd6a351c48506b7))))))))) (q (q (q (q (q (q (q (q (w 0x265a1adc0030c0e 0x19b45cd4a638aa2 0x16342c584ef0452 0xea416382d514d3) (w 0x29be4c284c894d7 0x20ec538c72f0926 0x2e6c41c85670bae 0xb1c306860b0c0e)) (q (w 0x181c1aa4a738006 0x29cc3d343558c1a 0x145c0d681951056 0xb1c535858b0b1a) (w 0x159c3364a738752 0x22541d9877894f3 0x1d541d987ac94fb 0x2a06157835494ff))) (q (q (w 0x2a160018a7d14fe 0x17c543c21f0419 0x284571824b0a86 0x92c10f866c8a87) (w 0x242c2804a8d89de 0x17e4460838f0e6e 0x90c0e781db169e 0x1fa42f482491156)) (q (w 0xabc306860b0c0e 0x162c2a688cb0f66 0xe3e1d4858d0a2e 0xc143f4c1071131) (w 0x11ea548c60b0a02 0xa4c1a3859f07b6 0x231c26985390a6e 0x17e423e82430bca)))) (q (q (q (w 0x1bb455b871b1386 0x73c0ed88c11522 0x1ecc157860b0c0e 0x2a1c12442939196) (w 0x2541c788c30526 0x2a144438a8d030a 0x15345398a790a86 0x16342c5851709de)) (q (w 0xea414781af035a 0x2a02149ca6b032a 0x274c543438f8006 0x17943e945438492) (w 0x132451184830ddb 0x1cbc485898509fe 0x1f6c3f185d70e4a 0x181c2a181cf03b6))) (q (q (w 0x283c001860d0c16 0xb243f28517051e 0x15843ec866c94e7 0x1634535819514e6) (w 0xea41478a0f0b16 0x19b2535c2c90526 0xbc45294a818ac2 0xb2453587d494a7)) (q (w 0x1f642c58a790526 0xb241478293141e 0xc1428042938752 0x1ba40dd4a6b9216) (w 0x242c02186bd0a06 0x270436b89f10d7e 0x18343058607098a 0x6ee18289448087))))) (q (q (q (q (w 0x64a374c4830cfd 0x98c458494582a2 0x238c460876f0f6e 0x72c10f8a309383) (w 0x2a1612681db0496 0x183409384850675 0x204c02188c68677 0xb6c50b83e5060a)) (q (w 0x226452788a8951b 0x26c435e4a918f5e 0x2d2c36788c1118e 0x18343038a8d08d6) (w 0x2a362eb88388d9f 0x20ea549c5890a2e 0x2a4c2a68567149e 0x133436d89170c16))) (q (q (w 0x20ac30686070006 0x1e9c5cd8293058e 0x1622549c195058e 0x1b6c48b85d70a2e) (w 0x8a43488839099a 0x182c30382d51736 0xb1c14980030c1a 0x1a46163882b1526)) (q (w 0x15760d6855d05a9 0x2a4e16386918d22 0x2a6e27784f10b11 0x2a4c5428a9f8cda) (w 0x157c0ed852c9527 0x86c11482490b12 0x2a8e54d8aa18cda 0x2a960ff85a305c9)))) (q (q (q (w 0x76c14682490a2a 0x2aa62af89670642 0x23aa1a4c52d0691 0x1eb2555c895060a) (w 0x2aac1c787b7060a 0x133436b86bf085e 0xc306860b0c0e 0x269c0dd88c09557)) (q (w 0x3dc07383db1556 0xd2417682f3037a 0x2a442a181db050e 0x2aa42a68a790ac2) (w 0x6b40c28187020e 0x19b455182d5032a 0xb1c147860d0c16 0x2a6c03882930006))) (q (q (w 0x23c04a809b0142 0x17fc2c440e79526 0xb1c073869081ef 0x16ac1ed85a881cf) (w 0x140c2ea842f1446 0xa1c48b89b115b2 0x150c3568723039e 0xc1451883950ac2)) (q (w 0x1834305860709ea 0x1c43f182930006 0xb243ec866d150a 0x6ee14780e7141e) (w 0x29416a80b30b15 0x9244e9821b043e 0x6ec3ed82ed83b6 0x1f643368a850f9e)))))) (q (q (q (q (q (w 0xa3c0738a0f0592 0xd261cd85148377 0x87c13e858b05ca 0x76c124828d03fe) (w 0x1f841fb85a88bff 0x1f541eb85ab14ca 0x1f6430686071506 0x1f521ebc0150fc6)) (q (w 0xf5c2c6869194e6 0x150c16a8287032a 0x25742b082290e46 0x26434b85ff1462) (w 0x2a1414987d10376 0x283c16487d90cda 0x29b20ddc28f01ce 0xe6c5418443081a))) (q (q (w 0x1bd42b0858d0a86 0x1a5c4f085ff1462 0x2e9a1ebc7d90132 0x39c16480b30d22) (w 0x25e41e94691832a 0xb5434886f50b1a 0x25742b082290ad2 0x2a140dd83d71462)) (q (w 0x39c50787d90cda 0xf5c176828f0592 0x1f643368a850376 0xa3c0738a0f0592) (w 0xbb626687d48377 0x259c1ebc5a31021 0x1a94124828d043e 0x2a140dd800703b2)))) (q (q (q (w 0x283c16487d90cda 0xbb20ddc28f01ce 0x145c2eb872f130a 0x87c16a8589032a) (w 0x6ec14582490436 0x183430586070cda 0x283c3ec82930006 0x39c16487e3051e)) (q (w 0x6ee529852c81cf 0xa4e306860707b9 0xc1a1eec27d0519 0x12141ad4691860a) (w 0x20dc413882906b7 0x209e16387a71056 0x1af2529c1cd0379 0x1b1630583050d8a))) (q (q (w 0x2816306860b1409 0x14ba536c54705c9 0x19b2539c50f07c2 0xa3453984ed154a) (w 0x284a53cc24901ce 0x175c219851705fa 0x14e437f89171362 0x1f742ed87e50a9e)) (q (w 0x29cc0ff84d105ca 0x1f7c3f186a70fa2 0xa40df81050212 0x274c0f58a7901f2) (w 0x181c50c824d0492 0xc164860d0c16 0x7fc3364a1381ce 0x924276872314f3))))) (q (q (q (q (w 0x1a9c04d87089523 0xd3c37647098cda 0x175c39289f10726 0x1f743e78519076a) (w 0x1d5c3ef87e30fb6 0x181c045809b013e 0xc164860d0c16 0x1c92549c07101ce)) (q (w 0x175c1da83050982 0x11dc28c87f31306 0x1aec34d83ff020e 0x2a4c0df86e10d2e) (w 0x182c303870903fe 0x39c00182c90c1a 0x106c3ae44c180e2 0x1f743f285bf09ba))) (q (q (w 0x86c10e85db0b56 0x1a9c3ed85a903fe 0x37c06987df0fc6 0x9f4146810501b6) (w 0x93407382c90982 0x284c54889d30492 0x10c41ef865a81bf 0x4240ea87d10cc6)) (q (w 0x46434b81e50656 0x183430580f90052 0x1f5c3e58003058e 0x1f4a0eac0230592) (w 0x167c2ef84430d52 0xa345ee827101ca 0x1f9416a819503aa 0x14f429c836f0a9e)))) (q (q (q (w 0x242c51f871909fe 0x1cc4392863f0d7e 0x14644dc85d705fa 0x1f6c3f08a230fba) (w 0x181c3ef87e30efa 0xc164828f0c16 0xc1444c41d581ce 0x269c1da839503cb)) (q (w 0xb540ca82970ed2 0x1c400182c70c1a 0x1cbc4f88985020e 0x181c28c85d70e4a) (w 0xca214bc0030c16 0xd2c2d785df122e 0xdd449189c10db6 0x23040ca81ad099a))) (q (q (w 0x239c44583b505aa 0xa5c436876f11c6 0xc306860b0c0e 0x232214bc07101ce) (w 0xe544f886d712b2 0x229c3bb83b5060a 0xa5c3cf889311d2 0x41c03880030c1a)) (q (w 0x23140ca8732852f 0x228c472830505aa 0x41c14b8773111e 0x86c0ea808f0142) (w 0x39c001821103fe 0x93403889d31426 0x37e06f824903d6 0x23c3b68291117d))))))) (q (q (q (q (q (q (w 0x1e5446b88cf11ba 0x183406f866d0d4e 0x93450980e70592 0x10bc2c984fc81bf) (w 0x245c4d88ad9124a 0xed418283950d5a 0x269c46488c71132 0x1834305890d0ed2)) (q (w 0x7560388003058e 0x60c08786911145 0xa5e1d981950006 0xca630586071449) (w 0x8b2195c3b10fa9 0x27b403487dd03fe 0x6943f287a30a9e 0x256426687570e8e))) (q (q (w 0xcac2bc854d0faa 0x18bc001860d0c0e 0x146439789850e5a 0x1f6c07387df0fc6) (w 0x37c353877d03b6 0x7fc3ee40698592 0x24c3f2824b0a9e 0x18344ac87570e8e)) (q (w 0xb2407387df0006 0x1cb431785790faa 0x1a9c3be872f130a 0x14642eb80690f9e) (w 0x76c3ed80e70fbe 0x1f8c001860701be 0x2f21a5c2c90c16 0x1d5c049824b043a)))) (q (q (q (w 0xd2c1d487d512b2 0x1df435380690f9e 0x175c39789850c1a 0x146430580030c0e) (w 0x1f6c07387df0fc6 0x1a616480df03b6 0xd2e475851911fd 0x1a6c37082910f01)) (q (w 0x64402a84770d76 0x264a1efc60d031a 0xf7c0c6819100aa 0x221c53587c687bf) (w 0x243446088c91132 0x73c001860b118a 0x39c0ed81071272 0x11de03480df0516))) (q (q (w 0x225c15f82bd12d1 0xaf43e044c18fee 0x19b40d28483057e 0xc14444878b110a) (w 0x140426284cd0982 0x1f1c397890b130a 0x182c30385190bae 0x228a260c2d50c1a)) (q (w 0x164e306888f04ea 0x130449f82751125 0xb24147860d0b26 0x11dc49c81cf0006) (w 0x41c1ef818d029a 0x1c407381d903b6 0x37c034828b0322 0x235c26088dc84eb))))) (q (q (q (q (w 0x131412182bf0cda 0x181c13a89f10dae 0x24e40e780030c1a 0x63409c814d08ee) (w 0x7640ed810707be 0x37c034828b01ce 0x178c367427585aa 0x1dbc0d2848504c6)) (q (w 0x222c45887b71382 0xc13a8797113e 0x11dc0618939039e 0x63409c814d023a) (w 0x7640ed810707be 0xa2c0c8808f01ce 0x232213ac06901be 0x11de47b88930762))) (q (q (w 0x1176305860708b9 0x23c05e822705a9 0x23141d987730983 0xea446b888f0026) (w 0x7960f288868d23 0x22243b184c10025 0x11740f283b1077e 0xc1ef86910a32)) (q (w 0x41c1d481d9039e 0xa2c0ed893908ee 0x39c034827501be 0x222c1d888c083cb) (w 0x24e41ef81e50d22 0x39c03482750516 0x1a606f81db03b2 0x221c48e82fd08b9)))) (q (q (q (w 0x24344608769076a 0x76c0e780031192 0xea403481af01be 0x9d6242876683cb) (w 0x26144f184c9029a 0x14040de86f3020a 0x2b8c12582fd00be 0x146405083ff123a)) (q (w 0xefc3bb87630eaa 0x181c0f2893b0762 0x39c001860d0c16 0x37c0ed81d9039e) (w 0x1a40d781ad032a 0x29e451041e58752 0x278c083814d141a 0x92c02f86bb020a))) (q (q (w 0x258c050891d15c6 0x79446b88c50ee6 0x76c0ec80e70752 0x79603481af01be) (w 0x18144f783470c3d 0x53445188b5090a 0x2844f1811d020e 0x10a1efc1050c0e)) (q (w 0xd1c23888a3060a 0x1c1c242860507b6 0x73c0018263024e 0x239443a880f03b2) (w 0x1c42c9404383b6 0x22d40a68193020e 0xf7c1ea888f0086 0x23940ec80c3020a)))))) (q (q (q (q (q (w 0x6b43dd80df03b6 0x1b5c4f881af0ee6 0xc07388c5099a 0x183403481950c0e) (w 0xa5c0c9426383ca 0x11c4451429782a2 0x10c1ed834707ce 0x22d409387070c0a)) (q (w 0xc1ea888f052e 0x76c472819503b2 0x2832021c773118a 0x16c1d3890712da) (w 0x10c125829780be 0x98c35d8011012a 0x76c0ec80e70f76 0x1a40d781ad01be))) (q (q (w 0x1524510404383ca 0x41c53a814d141a 0xa5c0de81050326 0x76c05083ff0496) (w 0x10e2131c0df03b2 0x53453a82630a92 0x6f40828193020e 0x2841ff824b052e)) (q (w 0x98e06f81db03b2 0x226414bc30508b9 0x232448688c1110e 0x182c50d43d58006) (w 0x534183888a87bf 0x10bc1ef876f142e 0x1b5c48586bf0c16 0xf7e3068607099a)))) (q (q (q (w 0x183415785ad0755 0x177c47543e78006 0x239c1ad88b107ce 0x17a444243e78ede) (w 0x2244269835b111a 0xf9c28c830509fe 0x1b5c485860b07be 0x18343038003099a)) (q (w 0x1af44f4830687bf 0x224c3bb88fb060a 0x6bc00683df11d2 0xf5426686d70d7e) (w 0x10c13181d9020e 0xc06f81cf03b6 0x183403481950c0e 0x179445c430783ca))) (q (q (w 0x140428d833b07bf 0x1ddc1828ba5085e 0x205c46d88e91126 0x10be001860d0c16) (w 0x22c4093833b0e0d 0x222c3b780730bca 0x139c28c8523100e 0x182c183842f0bae)) (q (w 0x1b2c35f89f1035e 0x1b6c48b86d71216 0x98c08383d5099a 0x37c0e781db0086) (w 0x1a40ca86070006 0x229a039c1e50c1a 0x1cc3c6889f0ec2 0x73c306810707aa))))) (q (q (q (q (w 0x1a40ca80df03b6 0x1ce131804303ca 0x183430586071241 0x227a183c5190006) (w 0xcee06f81db020e 0xf561ed899d1171 0x1fa419d83070409 0x10c0f28069032a)) (q (w 0x3e44a288b8840b 0x4404a832906b6 0x1b8444988c911f6 0x76c0ec800311d2) (w 0x182c3038a9c860f 0xf9c36d891706b7 0xc3068607099a 0xe2c0c943e783b6))) (q (q (w 0x1b1450288ab01f2 0x221c46381d5060a 0xc1c1f3890d1182 0x73c00182050846) (w 0x37c0ec819503b6 0x6bc131804303ca 0x221a039c07300d2 0x75648688c1052e)) (q (w 0xabc1d58659071d 0xc30685db11d6 0xe2102c80710da 0x19dc102852305fe) (w 0xd6c3cb888b0ede 0x75426686db122e 0x73c001860d0c0e 0x1cc02181e5032a)))) (q (q (q (w 0x98c0ed8069035e 0x242c217403981be 0x1b5c4f886bf0d96 0x181c01c88c9099a) (w 0x76c0e780030c1a 0x1a40d7819501be 0x1cc131804303ca 0x125c1fc83d48073)) (q (w 0x7564538777021e 0x41c44c87610f19 0x1cc0ea81e50c1a 0x6540d681af04c6) (w 0x37c0ec81db00d2 0xe602180390676 0x1dec3db87610f65 0x79402180390f7e))) (q (q (w 0x37c0ed860d035a 0x1df201cc069032a 0x65430687d50ec2 0x37c0ed87db0fc6) (w 0x39c3ef80690656 0x10e16480390f9e 0xea43ab80930749 0xbf44c284cd094a)) (q (w 0x181c2eb845d0e5e 0xc164860d0c16 0x10c3ea8519032a 0xe43ef87e30fb6) (w 0x37c0e781db00d2 0x8201cc0e70592 0xe416385f101ce 0x1a654a82d48087)))))))) (q (q (q (q (q (w 0x15742ef85db104d 0xa3c0348195141e 0x20ec08382c70072 0xe41478a0f0086) (w 0x16c45314039858e 0x84441b88330b5e 0x20ec5cd85db0bba 0x149429185d50cb2)) (q (w 0x208441687e70c16 0x15f436d8917058e 0x183426286dd0c5e 0x181c01c82510006) (w 0x2e6a021c2c71072 0x107c07a4069858e 0x1e9c0d6817301aa 0x18042ef8829090a))) (q (q (w 0x88c112802108fa 0x119c02180690442 0xb1c1478a0f0072 0x10e163882b0ae2) (w 0xe402185311069 0x119c2bf4043858e 0xb1c01c82510c0e 0x181c54640698086)) (q (w 0x245c16380030c16 0x10c41580690e1e 0xe429882c7106a 0x12145fd4043858e) (w 0x278c145824e80d3 0x1ce5718b4900be 0x356082810b0669 0xffc16980730322)))) (q (q (q (w 0x9943ab87630142 0xe416483bf0762 0x1262039c3a90086 0x269c44383ff01aa) (w 0xe41638769076a 0xe413280730086 0x243450240df8086 0x3e444c88c1039e)) (q (w 0x278c4b68a15049e 0x2b8c5a482fd00be 0x1da41da8887123a 0xc06f809504ca) (w 0x1cc1d480430072 0x1da41da888680e7 0x10c43b803881bf 0x1ce164807301cf))) (q (q (w 0x22e2073c2c901cd 0x146447d41d58bd2 0x4c34d41e591ce 0x81612f8621001e) (w 0xc30586071485 0xe039803904a2 0x1b82039c8cf0409 0x816004800f0026)) (q (w 0x93e12f822191ba 0xe2131c9430a29 0xd8a14bc043049e 0x7dc44c42c78a9e) (w 0x2052164c8c71156 0x76c146850f09da 0xc28b851900e6 0xe4021825f052e))))) (q (q (q (w 0x22a2183c28b05ff 0xb22195c8a50b5a 0xc14b42c98bbe 0x10c03980388007) (w 0xe14b80030a32 0x29cc276800f0385 0x42c12f83070006 0x15c407382ff020a)) (q (w 0x1aea001c0430072 0x4c13388d70c42 0x99c12f88d7001e 0xe00180430072) (w 0xe6306860700d1 0x1f52021c0130d75 0x5043d1848907d6 0x17b434b87e50fa6))) (w 0xac02a85e10bce 0x7ec54286fd0492 0x2a6c33682d10efa 0x1a600187c904ce)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,516155),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(15,95663820357678),(16,138554572652590),(18,13423141001),(19,1630345),(23,96768768532615),(24,95),(26,1040450824827379878),(27,5111766436298391037768838729285664),(28,240187873930720264126225162266),(33,8855464070662887358576),(34,127558852821063),(35,56831352566439494956843066013801676870),(46,1053963822531436699),(48,8744666513181148037259),(49,1541626551262151097847801211600902),(52,8892118861984083468318),(53,9334975834338937225364),(57,126455716896870),(61,136126905203972540194209550650157849239558),(68,968361340858146959),(90,12618090910408166268998),(91,71335035919334231241752715),(100,2596428235151942711924780267995153),(101,127008023134343),(103,2332702436106670082195404007612430),(106,7158124917955404873866),(110,4178656753193337445729113929236614),(111,927820695659610193),(117,87421308977238),(118,2535581007247682056356713288040480),(119,968391031765778567),(123,1139543212446687408),(131,14429708351),(134,21269980649851854681295169527417667606),(138,87971601817747),(145,114852675792886373922201660),(148,123615100291544634567647238),(154,837722862978023449),(161,252559716766156402435941285894),(163,2454463750954215499967082181361746),(164,707150362641645626),(168,8080547694432385982598),(170,118208238706830),(173,1589830049271136298),(175,927828394320977935),(181,103365905457297),(187,103370499912668569821437974),(196,6862837375892594237487),(221,9298226494919799521452),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(234,15771566170),(235,1324114368224616454),(240,126455515504774),(242,1089997561312190569),(243,59822521210100598451387586619736916038),(247,837755298839748666),(251,12618090910408166268950),(252,10994520702001000833034),(254,72844938756707060769087634),(258,15302230136),(259,599227965676726780499659473039),(260,986406526632845459),(261,968382784086392978),(262,1053944578930204810),(263,1053944579064422538),(265,12802319643320634392602),(272,1409144),(288,240188176162233725026115518486),(289,138553096110173),(290,2535566148944674663267414774521870),(291,968383331963191431),(295,11879702648),(305,8523413693231168536710),(314,8043428987816261165072),(315,2268352339660451890939053325606752926706107787283620184089),(316,34457559077345611443757074),(319,133053390676114),(328,36574175471427285135073297),(329,309520072249178594676352221213),(337,510083890325488161882828259462),(346,116009685147786),(353,76473561164692741804105885),(355,2535581007247682065363910395166737),(356,103372492719540855481499670),(358,1751934893556088862),(364,15237433987234829778958),(370,16242262243),(371,113945981302062516437450784),(372,7505328436485266815150815311478868),(373,14794739153262386675778),(374,871557544949572360999882981406),(384,7933045822529712865423),(385,571996610391690727780498260112),(388,41875590789771370754909655534960590986),(389,247614002861602096447494873094),(390,15975159623998677270554),(391,12027736550504451858438),(393,2596440611529356789766573640638486),(398,2596457946921811380668208729522208),(400,963883583378350214),(401,1035941177416278150),(402,871548477747684348347026112544),(403,282281160255261575416230772770),(404,2089328376143321542761969745133590),(405,9298249001915302977622),(409,95118494507153),(414,1089990971021205705),(415,16108036305),(417,16108036313),(420,8523413690482456576143),(421,1135033558256984169),(424,264948488215860274008162443278),(426,309517654397539365418002808861),(427,2535581007247054731934273276076046),(428,70730204196260227071967433),(430,1135040712935071945),(431,1058466322915647686),(434,981897982156300426),(435,100949253964441708053258310),(436,1053962173263995018),(438,1630361895557636173),(442,34155733468823776722681870),(447,8855477612254001307846),(449,9298244509318241452204),(451,100949253964441708053258254),(452,118761685434439),(453,986375739971518560),(456,968376734960574611),(470,114852565094406983399596124),(478,68916852369334729495330955),(480,2454463750953809599534918059819040),(482,7600896314770914394139),(483,8855274911783164182555),(484,91270203826323),(491,1094501715057696903),(494,133601804075155),(495,16308437082),(496,127008761258150),(497,3936251688831021646868733900778557884997058589),(502,12470512451469814947858),(503,9298248997517256466510),(512,1089990970819895442),(533,871548477895258300936769241117),(539,8486470663288824971407),(557,1777878),(561,309520072839564486373655674928),(569,12483657786),(575,8929206034605448282258),(576,2596388618048186536252679733690382),(587,8486470663288824971398),(590,9335079443521531822237),(592,73148055835466941607329927),(593,138553297944732),(594,106389641527148872540094481),(595,299615645646399760565159534609),(597,100949106403997718168330257),(598,35667481079691966308540478),(603,284757342233196325944452268046),(604,2393542236974530736983432948293646),(606,8523422700980246069390),(615,11031603344631304355874),(618,194620672491619),(619,194621209362531),(620,120402966077483),(622,309521584107542001946609573948),(623,16242229475),(624,14362288217),(659,13282160193960348811304),(660,118210788769875),(662,15638249672),(663,16108036296),(665,38094512531770451473069501516647638381518255775826),(673,8744810635517526139046),(681,16308322400),(682,316948316837003123958430973994),(684,8929206035155875692742),(685,1040450275608019079),(687,132506990485680),(689,959381633421082768),(690,309521584070576447956130725913),(694,1135039063399416012),(695,1364650067902414890),(698,827009236169668756929677746190),(705,73148498426724169733521542),(706,15975159617400802197542),(732,7545972485668620737230982064275538),(733,16913441010),(734,16443654356),(735,16913440980),(767,4888632705346607625054349121708175),(772,133052450881650),(775,1909596618668884030),(782,21269615559050743809752956564605714454),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,12987016787981905813536),(791,3481969),(792,113945981302062516437385248),(793,3547451),(794,9298248963432396005392),(795,73148498426724169733521551),(796,3547409),(797,3449113),(798,3514649),(799,3547417),(801,36574286124867380446748704),(802,3514653),(803,3547421),(804,3383583),(808,3514655),(809,1292603469719126078),(810,14499591230488700059682),(811,70729134154481968390389898),(813,14499591248083033849922),(814,1945625415687847998),(815,1040455773166624934),(816,3186983),(819,10884029409635961733186),(820,102266125303866),(822,125356138160300),(823,111225898316026438285582384),(824,279806791223253364956681854990),(825,3481903),(826,3547439),(827,13872496541112807710761),(828,118211594018951),(829,3383611),(830,3416379),(831,2454456317570733495200563322945562),(832,7158129430352400441490),(834,10066747431),(835,114852675792881974466011165),(836,104575551798932480008347677),(837,80273610948709),(838,125908511481958),(839,282281160255261593010564563010),(841,3318099),(842,14942313105852063088706),(843,711649014735487006),(844,15052993570294320398402),(845,1035908187906162790),(846,8412692696942356586638),(848,1089951383434608754),(849,2596433184796258281169247512297501),(850,8929061897423448850567),(851,11544018974),(855,3481935),(856,3514703),(858,316949224417054775087838543922),(859,3187027),(860,1085495067505197165),(861,1080944184179867760),(862,103367400792108542938767439),(863,3383639),(864,2535600816102142132265419658395682),(865,2596448045517486203315688227454990),(867,3514711),(869,3383643),(870,2842911),(872,104576031423286146071388186),(873,3514715),(874,702641815480746012),(879,13577312604388663763017),(880,80273610948728),(882,1053922586415644778),(884,2535600816706162257166219499274266),(885,2535581007247682056356711945732113),(886,133601266712606),(887,309520677302469803284835729470),(888,34458075442046894512341019),(890,128108541436054),(893,15237587128865224638526),(894,8412562077157650981018),(896,3481963),(898,2596440611529651937663506589097998),(904,292188609283274450977964998682),(905,128107534688406),(906,6862977020473640075402),(908,3383667),(909,3416435),(910,13355929156955920621615),(913,15705358563),(916,2170458015767001613512579800506382),(917,94905289007684416478355482),(921,240186966904296145429062623246),(922,27808651491856696322809878),(924,133605160050835),(925,1715941834691952702),(929,8043492053604476100638),(930,316948316837003123958430973978),(932,316950433342874385868051415102),(933,1891582220159402046),(934,26296350451642499535708185),(935,1927611017178366014),(936,37783285731457754703839264),(941,309520676712101922135804739615),(944,299615645461932319830211559449),(960,80273610948632),(978,596757225119548087985425981574),(981,8043694749126906568850),(994,968388282986668167),(1014,837749804301860922),(1015,932349038459986065),(1017,927821796849270862),(1019,14362706006),(1021,981864992377716826),(1023,20106946762926914808466907235166257186),(1025,1040449725517127827),(1026,2596457950851484377201856932700189),(1028,623994626214575619725585907912),(1030,94905288935628472513347613),(1032,127008760782983),(1034,15302287532),(1036,2596457950851484377201857268244509),(1037,2064513),(1038,16912842876),(1041,132502963200081),(1042,316947410622438425180156444710),(1047,102260554784826),(1061,2596457950851595152241891767672902),(1068,7969961820426247159943),(1070,8634058129426230091926),(1072,657601420891725911),(1076,126457998590099),(1077,1085489020191482032),(1079,2454431560583041301546289728946210),(1081,1085493966718501037),(1088,13577366650333239574576),(1102,15369683063),(1152,783705507583754289),(1153,1085494518957662409),(1154,1026942225639678146),(1156,13208413749512468447302),(1157,3383655),(1158,126451421356128),(1159,15435874393),(1160,8486047271590759768153),(1161,16107044953),(1162,6420237140058287759494),(1163,3449209),(1164,729175),(1165,14564360401),(1167,1035941724957171855),(1169,2596448046424512636449281830158368),(1170,13872496542763753201752),(1171,106691171848117653227126798),(1172,106691171848117653227094030),(1173,1860057022767808574),(1174,8892393619499203035336),(1175,38690090871222505315172414),(1176,2596457949944716284063034502529072),(1177,316948316947827721182896439328),(1178,316948316947827718983336312864),(1179,94905289007702009469853725),(1181,8855473062466563088465),(1182,3481959),(1184,1697927436182470718),(1187,14020088512500852293692),(1188,37783396483988588098945072),(1189,1753177),(1190,2332717292293872877564855278870554),(1191,3547423),(1192,711622073411420185),(1193,8855419025868775497821),(1194,2482463),(1195,6937099130071479023229522543820815),(1196,106389641527148872540037137),(1197,15436791927),(1198,1139543212312354989),(1199,10551947470165694996494),(1200,8377150211930747717907568852140119),(1201,1080977166776803345),(1202,91277847263391892245962766),(1203,1085497268004839597),(1205,34458075442046894512341010),(1206,118208171557006),(1207,15637995687),(1208,318538526284179274509507317537108226687008),(1209,14020088512500382261301),(1210,132506722082992),(1211,13577348635934796931113),(1212,118211527385238),(1213,716157561896435770),(1214,72846267160992591470190726),(1215,127558852821167),(1216,3121505),(1217,963850593868234838),(1218,3514721),(1219,86745150360733360006496288),(1220,316950433268988321034756644893),(1221,2892123),(1222,292181355580764792915323568154),(1223,2580767),(1224,1134987379708313724),(1225,80273610948704),(1226,968390482211700807),(1227,2028448957264014187371642338213922),(1228,1040449725382910154),(1229,127005405601962),(1231,968389382431170695),(1232,963883576465236046),(1233,601703846640862854327546560650),(1234,13023824698389683585038),(1236,10551947470165694996502),(1237,279807093454690238819551412241),(1238,675620217716523094),(1239,711635267550953497),(1240,3449175),(1241,2810143),(1242,14564352200),(1243,138552827412599),(1245,837755299107913761),(1246,103365838479520),(1247,139099966382240),(1249,3416445),(1250,14362271840),(1251,8412589090508473778310),(1252,138550344384558),(1253,14315123807345938333762),(1254,87969252507694),(1255,117660227395642),(1256,117658348347422),(1257,96768768655499),(1258,2892079),(1259,13023680565607273906190),(1260,85768417255452),(1261,8892393618396201476263),(1262,968356393055764614),(1263,842260551895662682),(1264,14430003350),(1265,932341340804694166),(1266,316948317316753594907674402878),(1267,119853277724761),(1268,5866762749257175728218),(1269,8892357568158705770669),(1270,103914453311518),(1272,3383631),(1273,2892111),(1274,797232252404785295),(1275,3416411),(1276,86441553689108172293513230),(1277,16443654355),(1278,10588854480660022771726),(1279,132503030710302),(1280,10604257310),(1281,1966209),(1282,257522661258232982507863982102),(1283,132503769030816),(1284,139104395567264),(1285,62871780463815627174445190),(1287,102266259619903),(1288,316948316837138248991225921562),(1292,15503745190),(1293,108203325499062034197168166),(1294,1058432781971808286),(1295,7932942212246130442326),(1296,8634058125027780444298),(1299,36574286196931022201487422),(1300,981870487116439579),(1301,932347939015483531),(1302,12765709902292852490266),(1303,14020088508102268911676),(1304,1085497268005273776),(1305,133055269232743),(1306,8486340030308973068315),(1307,316948316837003108563388907534),(1308,132505715417264),(1309,104576031414278396255133725),(1310,131955691233424),(1311,3383659),(1312,86441110967250403264249873),(1314,299616249518986732073845473305),(1315,1906742119637174596216205915406350),(1316,282280555275775397087943393298),(1317,1089998115900219527),(1318,94906801834354894711373850),(1319,309517654397566396361548759069),(1320,94904034426425421198606367),(1321,774710954927669382),(1322,309519165923766777377276010522),(1323,4612231017210527285310),(1324,72846340898429289400500397),(1325,2028448957264014187361744988487686),(1326,2028404384168011861222355525255174),(1327,13872528070710057959509),(1328,6862832853051513225232),(1330,1134993975368638494),(1331,2535581007851665260734022372622370),(1332,1085481872090595374),(1334,16242204843),(1335,129662016957052695708631072),(1336,933445479859527314681725452317),(1337,131956899332262),(1338,8486466158039661658246),(1339,5829873742162616893457),(1341,837765196256469035),(1342,9298086833846011830353),(1343,7600761199081552486428),(1344,8892398125847609213103),(1345,8892357580805304344770),(1346,1085464278965002382),(1347,1067481767030907018),(1348,932333094467453063),(1349,114852675792886373586575389),(1351,8892393606303452627088),(1355,299615645461932318731236802577),(1356,111225898279992692725637137),(1357,16175112368),(1359,132502963740844),(1360,1085492867206873263),(1363,16443654361),(1366,648571126053855247),(1368,103915594293390),(1369,13355929156954310008879),(1370,267427389981714209783853432858),(1371,3416427),(1376,8929206035155875651785),(1383,13873000952519625457752),(1385,114852675792884724251983932),(1388,3449191),(1389,1040449725315760270),(1390,118211594215559),(1391,8412710712439907877058),(1394,1085485721589465289),(1395,968389382498336903),(1397,113643749955258445950803993),(1400,13087531094),(1401,1035925782508257414),(1403,8486285988213157945478),(1406,720663361889640587),(1407,87971601793171),(1409,8043744272225300602907),(1413,86745150360733360006561824),(1414,21269615559050744104900861743958540310),(1417,70730683825120790760251596),(1418,316950433453563861357854130238),(1422,84628054184646193696653329),(1423,8634058125577939419334),(1424,127007620407462),(1426,73752592532275843088703636),(1427,9298244509318241714380),(1428,13356005721448725102666),(1430,2596388616234354967852985130106902),(1431,132505111232617),(1434,72846525415409622799892653),(1436,129206845071506),(1437,86745150360733359738060832),(1438,86441664356061815668711446),(1439,2596448046424069914591512263655449),(1440,1634877041399283774),(1441,1040449725517127830),(1442,279807093712985205293582057552),(1443,62871780463815627778539664),(1444,114363102093451),(1445,316941969902793790644325449754),(1449,871548477747684348347361263641),(1451,1873567821649920062),(1452,2596457949944125929702580897972253),(1453,2596457949944125929704231910490144),(1454,316948316837003123408071114778),(1456,106691171848117653227126806),(1457,1044962122311327951),(1459,114363102478471),(1462,96768634388637),(1463,38690090871215908245405758),(1467,13208413754460270772294),(1469,8855477612254001168582),(1472,8929264583050610270409),(1473,968390482211700934),(1474,1040450275608510671),(1476,1040449725315375251),(1481,70424651904035451478671422),(1482,1562819447361355838),(1484,1089990971155439762),(1485,11678351406),(1486,1906774311216573471323296314376214),(1487,316948316837003108563388940310),(1488,11812470845),(1489,10737918001),(1491,132506722107537),(1494,130303940468896),(1495,15532735037344119160936),(1496,1427417853996387398106950811082083670709436498),(1497,517286693199637728055689100903967705489437),(1498,118761685827607),(1500,73450656207258018903507091),(1501,720663361621205127),(1505,132503701921952),(1506,132503768924305),(1508,118761685434451),(1510,589385676642052962122825025625747024388106),(1512,316948316947827721182359568416),(1513,1040450275608486035),(1514,118761684885575),(1517,87971601793039),(1518,1089973375546343570),(1525,15790989454375851376702),(1526,127008090284167),(1527,2028384577127457100133599765872650),(1528,316948317648898574874971881534),(1530,102815478497427),(1535,132506990280785),(1536,66497856851808571939332244),(1537,856682920336854876226505072655),(1538,13097638680886774136866),(1543,871548477452536443168008413201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1295201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2994073c4570c85 0x120c2f387e10fc6 0xc3e485ed0fa6 0xb9c2eb42978fca) (w 0xbfe208843e85cf 0x99c54d8bc30cd9 0x1a600187c900d2 0x99c54d82d10df9)) (q (w 0x11f431885d6860f 0x162c0b885170752 0x9242a1821d0b12 0xb4442a866d0516) (w 0x2a6c306860b0c0e 0x65406980db04ce 0x1e1408488430892 0x7fc12440d38006))) (q (q (w 0x99c54d866d0516 0x36c18380d3066b 0x76c194884c81a7 0x2cc1e5824d1082) (w 0xca60ca80030752 0x162c14583350a85 0x112406981b30652 0x1e144218267108e)) (q (w 0x3e406d8109060e 0xd3c4fe40d38006 0x2a6c55082d4860f 0x7ec3f6432984ce) (w 0x19b4145824913a6 0x99c0178a9b0006 0x2cfa069c32901a6 0x183430586070766)))) (q (q (q (w 0x133427c815a866b 0xecc30686070e66 0xcee1e581b282b7 0xd6e133822f14d1) (w 0xbc42b085ed163d 0x162c296896f0cda 0xd8e0ed82671536 0xd8c37e80550149)) (q (w 0x99c54d858106b6 0x1ba44c8435b83b2 0x26b437089930d42 0x179c19d81490282) (w 0x47402a8567014a 0x65400186fd0cda 0xd6c2c681d90652 0x92c54d80d313b6))) (q (q (w 0x19b21adc2670492 0x1af44534363856e 0x23a447d88931172 0x1b6c35f89170bae) (w 0xe3e30586070dae 0x231c4648a451155 0xe3c26487911132 0x145c38982431296)) (q (w 0x163440485e70bda 0x2cc2b085670ad2 0x19b408e81b10126 0x276c1b186fd06b6) (w 0x181c124824b03b6 0x6541338a9b0c1a 0xd6e06980690652 0xd6c1c7c1fb0cd9))))) (q (q (q (q (w 0x6ca1adc2671536 0x40450243ab8126 0xc3c28305105e 0xf5437a884287ab) (w 0xf56001884d0a2e 0xf542c680b30365 0x73c1d580031082 0x7e42db84ce8757)) (q (w 0xf4290815b1246 0x210405283350766 0x1fac306860b0c0e 0xc3af80711092) (w 0xd745dc415b88ae 0x16ac2d688530b52 0x214a00ac01510ae 0x145c27f85e509a6))) (q (q (w 0x1c942c688451216 0x190c2ea83a90906 0x2643f680151246 0x6c4423845702b6) (w 0x15a442787230756 0x215442b854d0ac2 0x844542895d12ce 0x213433682870f0a)) (q (w 0x181c0e781d903b6 0x8bc001860d0c16 0xca40ca82671536 0x561ad80d300d2) (w 0x19b42ff821f12cd 0x27c3f682671536 0x274c12682490006 0xf5c352406984ce)))) (q (q (q (w 0x28c405980a5000e 0x19b410f828d0b16 0x34c1948a9b00d2 0x274c126824906b6) (w 0x2e6a00ac267002a 0x5413589ff0596 0x2e6c16586a680d3 0x545078bc30133)) (q (w 0x26600a809881a7 0x20ec397848314dd 0x162c28b85670bae 0x183430586070b1a) (w 0x120c2f3803682b7 0x145c2c485671076 0x133436d89170bae 0x20ac22b815b0752))) (q (q (w 0x654306860b0c0e 0xb2c3c188291072 0x34c0348015141e 0x4745a540378132) (w 0x178414b406987b6 0x283c01b877d0faa 0xde0698195002a 0x26622b84930c85)) (q (w 0x5450785ed006d 0xde1d48880802b 0x237446c85ad11c1 0x26442d6860881a7) (w 0x2400780130dc2 0x1b411640d381a6 0x70a0adc56d00db 0x13b4004800f0026)))))) (q (q (q (q (q (w 0xca60ed8a72852f 0xcd647c85ad11e9 0xd6e3df84891171 0xe921d5c5190ba5) (w 0x181c60743a58066 0x179c3f043d58c1a 0xae40a082a687cf 0x182c30386b487d7)) (q (w 0xeb424187d487ff 0x543ef87271386 0x10bc4d785d4885f 0x1f743f28a650fa6) (w 0x1f842f585e10bda 0x1df430586070bce 0x10be00187c90fc6 0x10e6306860716a5))) (q (q (w 0x110c4f0833715bd 0x144116445d887e 0x11c622581f688cf 0x181c22b83bf1245) (w 0x1d5a23bc60d0c16 0x6ec1c1449984b2 0x184439d89468377 0xe5a267c5c10983)) (q (w 0x1e72276cbeb0d62 0x42c3c044f98bc6 0x4c3c04501820a 0x1e540048795001e) (w 0x3c00486e48a63 0x6fa2a4c8d30026 0x1fca2aec0130012 0x2224009800f0012)))) (q (q (q (w 0xd3c4d284c68b27 0xc40f44c780f2 0x47c3d845ff803e 0x2592302c17f12be) (w 0x15be00181f30ade 0x2ad2306c67512c9 0x131a30fc00303e6 0x21143af8841090a)) (q (w 0xc442787a9108e 0x221c1a788aa898f 0x1b6107806c8c43 0x26140d384850995) (w 0x5cc30c8beb0daa 0x1bc00b87fb0dc2 0xc400186a11326 0x4c00482f7083e))) (q (q (w 0x13cc2de8473001e 0xb4c136826b0752 0x17842c485870c02 0x2f42037c5db0bbe) (w 0x115c499420f8c32 0x211c3c286318c32 0x18c43ce46598062 0x18c2348c031118e)) (q (w 0x18244c980030b82 0x3c009800908e6 0x18c601882050a62 0x1b544c984850ff5) (w 0x1a9600780130012 0x3c00980091325 0x69c0d287528d53 0x1c7430c8b408d5b))))) (q (q (q (q (w 0x143c34d84d31326 0x18240de80030b82 0x242a481cd08e6 0x17fc102800f0026) (w 0x13c417282670062 0x186449a46b58a9a 0x264c2e084570d7b 0x4c00486090a62)) (q (w 0x54362c031001e 0x18c410286a5035a 0x2c42c4631832a 0x13c431846a5800a) (w 0x49c09787a28c63 0xb541d486308d9f 0x1bc2b386b50b1a 0x176c2ef85e10bba))) (q (q (w 0x3de16780f680df 0x18c60ce819f0ed1 0x22ac45c85c1041d 0x257a35ac031116e) (w 0x1ba6001823b12aa 0x1d43b686c50eed 0x27fc31886b50dd2 0x94423e85db0bbe)) (q (w 0x7cc29883a904da 0x11cc00185dd0a92 0x5a362c26b0bc2 0x164c17a8079001e) (w 0x43c2878a7507a6 0x174082810b0516 0xe04038818f0322 0x1aa645f86a88de7)))) (q (q (q (w 0x1bcc26289d50475 0x11f422b86190062 0x1b1411086a90752 0x11cc29881f30006) (w 0xb942f08b9b0a92 0xb4c12885db0bba 0x1624135826704da 0x3dc03785fd0b0e)) (q (w 0x4c004869a80df 0x161e46780f7801e 0x1ba2304c0130c11 0x161432e46c580ea) (w 0x21041d984c68b0b 0x69e3d4875f034e 0x1632263c60d0cb9 0x204494460d8796))) (q (q (w 0x12ec523462d8c5a 0xc309860e8de7 0x1c1e0d782d48dfb 0x16fa384c0030e89) (w 0xb2c2174733882e 0x15c02780b68e8b 0xc141a788e2816f 0x1c723a3c3950726)) (q (w 0x9a416a475d8a9e 0x184c1da89308edb 0x84e109846c8f8f 0x29ca00cc01914b9) (w 0x1d40bf47e7839e 0x7cc36247e9825e 0x207e4a085d28fe7 0x21ba410c48b0d29))))))) (q (q (q (q (q (q (w 0x123c4104827891e 0x16b42db83269043 0x8ec00e81d69053 0xeec347401d846e) (w 0x20b6156862a8d1f 0x260a42cc8210be5 0x198400e41418282 0x1c0429c46618c4a)) (q (w 0x222624184ca90ef 0xad2469c13b15f9 0x173c2fb42b586c2 0x238608f87ae8b9f) (w 0x21de2a788770df9 0xe9a186c30d0cb9 0xecc5e849078066 0x11b248ec7af0926))) (q (q (w 0x1fda29ac5f90a6a 0x18bc37e4921857a 0x184c1df88889263 0xefc2498bd09113) (w 0x184e30980311132 0x31400d832d14b5 0x17dc1b9803f0816 0x5fc0be84c90996)) (q (w 0x261439b816502c6 0x1a0c33d86450ca2 0xabc08f84930532 0x6e30a84af0006) (w 0xc09784830c39 0x5a201fc615095e 0x1b3451d40c58446 0xdce242868882c7)))) (q (q (q (w 0x102e018894b125d 0x2902322c3bf0af9 0x12145e846538ca6 0xafc3fb49398006) (w 0x250e1a7861e927f 0x22824a2c26d0c19 0x120c2fb49558bc6 0xc0f9855492d3)) (q (w 0x267612c88808aab 0x71c26a85b10b35 0x7cc33044d58dce 0x1be641086f88cc3) (w 0x22924d2c4d310ed 0xf3c2c649a78b82 0x107c2de43cf8a56 0x47452649af82e6))) (q (q (w 0x8dc03881cf0316 0x18cc0f9800312ca 0x2044af418b8cea 0x26e61a78ab2846f) (w 0xc2418b0b0fd1 0x85c03149c18c2a 0x3ec07f83770082 0x2cf40b2829b0bf2)) (q (w 0x253c32386331386 0xabc00186e30db2 0x1db43fb4041823e 0x24fc3b640639242) (w 0x16b43e041658fee 0x172447d42178f7a 0x24a426643778b8a 0x111c1d988928c8f))))) (q (q (q (q (w 0x4da3b6c4c90996 0x23c209bc6230c82 0x2d82182c305104a 0x10b65a584c9085a) (w 0x10b421284291739 0x10a61df88f8884b 0x1db426484470eed 0x1efc53f8324885b)) (q (w 0x23fc53e83248c83 0xc9621686410926 0x258c3b183b10ee5 0x19060908b0c885b) (w 0xf523b6c3bf17a1 0x28da1eac49307c6 0xecc442407780ee 0x209626484cd0906))) (q (q (w 0x9860fd82610495 0x6024b1c7511109 0x15724eac1010102 0x11aa2aec1cd001e) (w 0x1ea213c6d3084e 0xfa4202836b00fa 0x253c235846d13f2 0x197449989f7065a)) (q (w 0x4842428b5717a2 0x1d3c2138b9e80f7 0x1902196c4251266 0x119421843e9890a) (w 0x1d3c4998b9f0d8e 0x10962e0865c880b 0x182203dc5c100f5 0xc14474442791b2)))) (q (q (q (w 0xd3c379430591f6 0x120c45a44318102 0x120c3b3446591f2 0x1d0c3f246098ef2) (w 0x1eec09088b48c83 0x5fc24281628e87 0x1d0c45a88ed0102 0x27e23a1c7bb0fbe)) (q (w 0x8fa0b1c48502c6 0xcb246cc1eb039e 0x139c2e8432d825e 0x5140a044eb89d6) (w 0x27be24987bc8283 0x566002800702b1 0x22e447f84830659 0x281653d88f093fb))) (q (q (w 0x23a2506c5c11121 0xf945084a138956 0x229c3df88fb090a 0xddc4d388a69423) (w 0x2400986d486ef 0x172447349a7801e 0x10a50aca33113e 0x265a021c00f0012)) (q (w 0x285e40788d510ea 0x288e47984831165 0x1622512c1f314a1 0xc144494a338452) (w 0x66c08f817e860b 0x1d9448e88a89483 0x290e319829c923b 0x1dc2522c447125d)))))) (q (q (q (q (q (w 0x291e42787dd0fd2 0x29363e787e90ec5 0x1f743dc80811481 0x1812520c84f111a) (w 0x1f4c3d880810336 0x1dc2528c845110a 0x1d7a52ec8e30956 0x2152531c84d0956)) (q (w 0xeae42688510756 0x261e242898713f1 0x29a60cd81a10ea9 0x1f7a535c2bf0441) (w 0x8f40bf84998932 0x22e253ac675129e 0x23c447f87bf126e 0x47c3954a7990aa))) (q (q (w 0x215447f87bf0fc6 0x27e64fc8a50950b 0x2a3642881f311d9 0x2a4642b895f0fc9) (w 0x1da406f807906ad 0x29dc3ab4a93910e 0x2043e44a6994d2 0xd5c3ef4a779082)) (q (w 0x214254ac7c90fca 0x9643b141898312 0x540104a9d911e 0x261e1d889869543) (w 0x1ea2551c19b1679 0x2a9630289f993f2 0x224a0ccc1990f65 0x23844214aa98b8a)))) (q (q (q (w 0x22ce52388b291c3 0x2702523c1a10fd1 0x2a8400f49c18342 0x1e1411b877c9543) (w 0x1012555c78b0f1e 0x882202c4490202 0x1fea557c2d504d2 0x2ace009800f0012)) (q (w 0x1efa55ac3bf1269 0x1dea55cc8b907d2 0x1e8a0cdc19f0336 0x2aee0cd877d034a) (w 0x224a021c8d70085 0x290246bc78b08ae 0x1b8c4a78a51069e 0x1d0c1d88375099a))) (q (q (w 0x1d1455247438e8a 0x261e04089869483 0x1d9a552c0810e85 0x50a55ec75f046e) (w 0x15fc11e8525036a 0x8dc45a414384b2 0x1d840a141b590a2 0x22be4578ab28287)) (q (w 0x235c55582370269 0x115c3a94aab93ce 0x132c46b83b30eee 0x9a43834ab38992) (w 0x210c49c8896957f 0x6a43b249398f5e 0x6a43aa4ac38f1a 0x269a356c6ad0ef6))))) (q (q (q (q (w 0x2afa562c531034a 0x27f44e74ac7857e 0x23fa4fec4230b8a 0x27e2564c7a108ae) (w 0x1e124fcc7c914ee 0x27543cf4135826a 0x24ac21185c513a2 0x2756371894f0dae)) (q (w 0x225253bc4930f7d 0x29f2565c7ad0926 0x2b3626684c90906 0x1eea568c1010625) (w 0x10256ac8f90926 0x8dc3d688950fe2 0x2b223f8c6e3129e 0x23fa56bcab30906))) (q (q (w 0x2b5c5664a7794ee 0x2b5e52b88b6959b 0x26864d08acb0991 0x1fda56fc33b0b15) (w 0xec44894ae18b8a 0x2b8e26484cb11ae 0x2ba60d081a90ef9 0x23c2554caa91105)) (q (w 0x1bae3bb88f70dd6 0x3b647b80ed11e1 0x2bb645c85c5112d 0x17143d789371141) (w 0x2bb44db89cf14f2 0x1e2c0d287ac95df 0x1e3c24187a095eb 0x1dda57cc6090352)))) (q (q (q (w 0x24ac2e2879f0352 0x10b457c84c50dae 0x109a57cc94b1586 0x171447b4afb94ae) (w 0x13141d88afd9146 0x178c5778683130a 0x6943dd4b018486 0x6943da4b058f36)) (q (w 0x2242562cac50a62 0x220c3d68885129a 0x22d41f188b6960f 0x22e43d888bb0ff2) (w 0xa4444547f990be 0x1e2c4498763111e 0x1ddc50988a68ec7 0x223e0f181d690bf))) (q (q (w 0x5a40b7841d01e9 0x120c58589a882d3 0x10762f2889082df 0x284e134826b0859) (w 0x2c263a28ad10d4d 0x1d5a585c15f146d 0x1e8a586c74515a2 0x2c2a568c74515a2)) (q (w 0x284c15e82d50362 0x268455485930202 0x268621187450f9e 0x108c585c5e506ed) (w 0x5ae15e816a961f 0x2b445848b0d1426 0x13344d083b3161e 0x16b420e49a18926)))))))) (q (q (q (q (q (q (q (w 0x275455488930baa 0x1d144d086db122e 0x26c44ab441d8846 0x4044abc74b146e) (w 0x1ee40b585489343 0x26861d489a095a3 0x1d1420e8b0f126a 0x2c2652b87e0883b)) (q (w 0x1f8c586c7450bca 0xccc353441d883a 0x2aec574819f0eae 0x24ca20ec41d032a) (w 0x107421187451616 0x1d242b985d09617 0x20b2587c74b122e 0x1f742a78a2f12ee))) (q (q (w 0x1adc02382fd06be 0x16d42db86991396 0xedc1dd8b0f14ca 0x26c436b84c50752) (w 0x24ac3e7862f1386 0x12b437e8b570e96 0x27443f18bc50fbe 0x1f2c3e187d70f92)) (q (w 0x2ba40cf89ed0eae 0x107458581951576 0x11e23084230e8a 0xd7e2e485e511f9) (w 0x4040cf83131129 0x24d41d48956883b 0x4041af841d08c3 0x1d1402387e5033e)))) (q (q (q (w 0x11c3a289fc808f 0x5bc442435f833e 0x1be4293482d9082 0x174458e84cd065e) (w 0x192448b863b0dae 0x67c03a81810c9a 0x67c3a284608a4f 0xd7c189882d0202)) (q (w 0x11c0cf81010e8a 0x57c21686468df3 0x96416349578e8a 0x120c3048a23116a) (w 0x176c1bb42c78be2 0x1124211835f13fb 0x108c2f3837686bf 0xf145cf435f86be))) (q (q (w 0x22ea511c7450626 0x101602384050df2 0x11240cf87450bb6 0x1d1420246f986be) (w 0x177c1af8449033e 0x7dc4d989a8880b 0xc4c42088851122 0x11240cf8745080a)) (q (w 0x7de37c835f0202 0x404224819f08c1 0x7de0fb874506be 0x258c20e44058bda) (w 0x4040cf83130892 0x67c3a2840508c2 0x17841af81010892 0x105c21f41f783ee))))) (q (q (q (q (w 0x5f404083c486bf 0xec449a43c58302 0xd5e12c8356880b 0x18a20ec075077e) (w 0x70c1bf40638362 0xc645c28109077a 0x25521dec0cb1686 0x8dc32589f70da2)) (q (w 0x210c441812f0906 0x2942224c8971152 0x1b8c4a789f91352 0x11cc241873488c3) (w 0x2b8a37cc8af103a 0x5ca230c24308c2 0xaf4033822d05a6 0x11863a2846092ab))) (q (q (w 0x258e55e82590369 0x1b2c5208c0314a1 0x2b8c37186d7129e 0x26ce3a2824308c2) (w 0x1b5c2668acd13cd 0x57c216817f0c92 0x5c40b9811d0362 0xfc4f341738e8a)) (q (w 0x2942585c1351592 0x1b8c4a789f90fe2 0x90c4d98ae305b6 0x15241a786f8961f) (w 0x1cd237cc8af0b26 0x170c4f24b11868e 0x207411088cf0906 0x205445785930a92)))) (q (q (q (w 0x22ec4f3882493cb 0x20965598acd0c12 0x29e2566c49f02e1 0x192433e86d716a6) (w 0x2d2a58bc2430c96 0x2aac4fc8a51025e 0x67c3a28243162e 0x4bc22b8b4a9633)) (q (w 0x207423982210906 0x22ea58dc19f115e 0xb4c0624a919522 0xe5454e40c5857a) (w 0x57c4948824963b 0x235c41649298e8a 0x2c7411e482d912a 0x2c763a2815f085a))) (q (q (w 0xb5c025814301d9 0xe541c982c704b2 0x5fc54881b5157a 0x253c4f8862f1556) (w 0x1b7407d80ff0cea 0x24a43b186e30dae 0x1d140af842d104a 0x19c0b941b5833e)) (q (w 0x1d43f84173857a 0xb6c52089f914a2 0xa2c21d85148ec7 0x11042848974957b) (w 0x240c135845f05f6 0x6c40604b1f8396 0x27c417e8b1d04d2 0x1b5c5bd80250cea)))))) (q (q (q (q (q (w 0xe0457182f10dc6 0x2c7c0b9847d093e 0x73c0ef81bd00ce 0x3d40e58abd051a) (w 0xfcc2d08b191636 0x112417183db07fa 0x178c0cf81f70bca 0x6040b58b16804b)) (q (w 0x20b437c82690102 0x3060cf87451252 0x117c0b5c4170b51 0x110c21f83150a16) (w 0x7dc2248025051a 0x178c06080f9033e 0x249c41240258bca 0x5c40d8811d02be))) (q (q (w 0x1d1415e806705aa 0x2c643b184c882e7 0x9ac0b98243162e 0x111420c8415102a) (w 0x10fc22f84ef13ba 0x29cc1f0850f0196 0x9f42d185a5050e 0x1d1406080f9004a)) (q (w 0x67c0fb85e50892 0x6c40da40258bc6 0xaf40628a3905aa 0x2c6458d80f508be) (w 0x56456e83db07e6 0xa3457980070d4a 0x67c0fb8449045e 0x178c06080f9004a)))) (q (q (q (w 0xb6c3f840c58bca 0x2c640b9c9f914a2 0x1b8c0b8894f0486 0x1334054822b0452) (w 0x9ac1d483d31462 0xb6e0cf87451012 0x26cc58b817315c5 0x9a405f81b10486)) (q (w 0xb6c0da83d10152 0xbdc20c8415102a 0x11140ac845f05f2 0x125c21b8027062e) (w 0x3142d28443087e 0x178c01280c101f2 0x7dc2f284490e8a 0x258c54e4025833e))) (q (q (w 0x1b8c33a894f047a 0x2fe3a2815f104a 0x34422784551491 0x1b5c512846b0992) (w 0x19241b5867d13ee 0x26a439a803f0c96 0x3160978483033e 0x132430482c70851)) (q (w 0x28943b84159899a 0x5ce03a87670ebe 0x1b8c4a786330302 0x10743bb41b582b2) (w 0x2b2422b891311e2 0x67c0da82c7826a 0xb6e27180c4836b 0xc5e09a8aa313b1))))) (q (q (q (q (w 0xc5c55c85c31265 0x90c58b817d146a 0x10de01f8472862f 0xe9c3b38b110ebd) (w 0x2c5c0c0807100ea 0x162a224c19f0486 0xdf6589899906fa 0x1822271c3cb04da)) (q (w 0xcfc50546f980ea 0x24ec2e188f68e6b 0x1dda3b1c4cd094a 0x115c4f389131112) (w 0x1d8c30447f19592 0x2d0a404c7f10992 0xdfc22049278b4a 0x210c06288a092c7))) (q (q (w 0x26ce44b88a91136 0x19c596811d02e1 0x106420a83a9057a 0x138c22f8a0b0892) (w 0x2e142228343006a 0x144c2d081c3052e 0x67c11783190cbe 0x26cc08481110516)) (q (w 0x179401285e301f2 0xd63a281f70b22 0xfcc58d81cb1505 0x2e0a528c2e307b6) (w 0x29442d4843d082e 0x10dc45744179416 0x2c2c5964437903a 0x9ac5188061023a)))) (q (q (q (w 0xe6c1cc84370392 0x16fc17b8b270752 0xb7c21d85a909e6 0xd742968945082e) (w 0x42408880f9033e 0x105e14485e30e46 0xde63d583791599 0x1540b88381093d)) (q (w 0x7240338379074e 0x3d415e85a905c6 0xea451e84370b7e 0x1d141178a0b0892) (w 0x1a2c06242e3833e 0x2074457854908e6 0x1d1418b40c5801e 0x19c0b84317833e))) (q (q (w 0x7245a48067857a 0x107c20d8a3d018a 0x10ec2d484f30b7e 0x3e44d982e305be) (w 0xcca171c7450b22 0xb6c06243338362 0x2074457854908e6 0x105c18b82e30666)) (q (w 0x44408480350e46 0x8bc07c82891366 0x17942c881f70e8a 0x1eba01ac0250bc6) (w 0x13243b280410666 0x1fdc4a584831382 0x22a43fa885b1086 0xa32062c19f112e))))))) (q (q (q (q (q (q (w 0xc642718a51168e 0xb6e2f18b43124e 0x2b9c18d8a51168d 0x5fa171c28d15e6) (w 0x4744a7863302e6 0x28c426680610dc6 0x9ac1d4839b0732 0xbe417b8815164e)) (q (w 0x2b9c22289dd08be 0x9f42d28443087e 0x1bd44a282e304e2 0x1d14117835d05b6) (w 0xd401285e3033e 0x5ce0fb85e5018a 0x1a3442e85a116f5 0x178c27a8b430632))) (q (q (w 0x1a9448d8b4685b7 0xa34579831b01de 0x255402d806685c7 0x22d412c8766862f) (w 0xa740bc812f0476 0x5621aec6750c66 0x1d1445943798fe2 0xd760f9835c882f)) (q (w 0xd7442685c310a9 0x1b5c4a7892b082e 0x9c40da83790dc6 0x17940cf874505c6) (w 0x117a0dac22f004a 0x3bc04686a51442 0x2361468af3000a 0x238c51a8a550f6d)))) (q (q (q (w 0x170c472884d11d6 0x24cc371863314f2 0x205419982430992 0x10fc222845f05f2) (w 0x178c3a2885d0b4a 0x9c1a2844085c7 0x19405d43458076 0xd764ee8345010e)) (q (w 0xb6c0da82e30119 0x178c01a80c502e6 0x17940fb819f045e 0x4bc3af4025804a) (w 0x6040be80750ece 0x42408881c2806b 0x962f38024811b 0x1b54249811f14a9))) (q (q (w 0x1fb44c886bb0dca 0x17a40b7889682e7 0x5be45488431296 0x279c4ec8bb311f5) (w 0x132409a8ac908ae 0x6045858b3a82fb 0x2b6c4cc80710752 0x34c1548968836b)) (q (w 0xccc5e2881d115e 0x90c0be42e38362 0x27dc4e186d705c6 0x60432586490cfa) (w 0x1d14494882d0102 0x15140da417d833e 0x22ba0dac5e90cbe 0x14b43d2881d0906))))) (q (q (q (q (w 0x11f45058311164a 0x133426480e90752 0x192431d86d7022e 0x24b2171c0f90c9a) (w 0x237410283a90ac2 0x111422b8b0b1582 0xb8c01a4379833e 0x3e40cf8745045e)) (q (w 0x14b429f8ae4882f 0x9b44a28a9b1462 0x5f40da8379082e 0x3e40cf87450bd2) (w 0x2bec11043798b76 0x171c1894417903a 0x235c48788fb0837 0x109a21bc19f08ae))) (q (q (w 0xccc18982210b82 0x1d142308929105a 0x1b5c404874e8877 0x67c01a86490ca2) (w 0x17042e188e68893 0x90c55c893308c3 0x2e7a279c4170666 0x243c47d812f0b8e)) (q (w 0x13cc09a845713ce 0x17a421d81b50892 0x5bc088828b06f2 0x940fb819f0e8a) (w 0xc4c441416f81f2 0x1d141e241b586ee 0xf1654288f086f3 0x24ca21dc9ef11f9)))) (q (q (q (w 0xddc3b2832b0a4e 0x216c44d88a71296 0x23d2224c19f1152 0x13342e08acb0762) (w 0x19f436b83c515c6 0x288c1bc864b0c92 0x14fe03a8a368a4f 0x2d8a2dfc3770eca)) (q (w 0x8bc2df83190e6a 0x23845cf468b8e8a 0x162a39ac37700c6 0x9ac1d48b25166a) (w 0x45c20b84cd01d2 0xe523d2c5bb01f2 0xbf43d288d7097e 0x240c2778a190a2a))) (q (q (w 0x10f23d5c47d0a1e 0xce40b88a3908f2 0x28c42c6822b0a5a 0xce615e826b0396) (w 0xea453e849314fe 0x45c20b84cd01d2 0x2acc23e87ab086e 0x192431d86af0dae)) (q (w 0x57c0c0864d0c9e 0x67c3a281b50182 0x5bc17280f903ee 0x1122060c28b004a) (w 0x112617284f50cbe 0x3a423e83a90671 0x1b5c08b84c9099a 0xce632686490c76)))))) (q (q (q (q (q (w 0x1dd43bb8a570ef1 0xce423cc18100ea 0x28c411482d50366 0x1d1420b81cb04d6) (w 0x171c29f4339833e 0x115c48788fb0eee 0x17bc22485bf0672 0x7dc0cf87450182)) (q (w 0xa2c012816f01f2 0x11f43d240c18ae2 0x192431d86d70992 0x105c19983790c9a) (w 0xce607c819f0e8a 0xccc0c0898f0789 0x115c46b82050102 0xf8428a84ef0672))) (q (q (w 0x67c3a2850f1432 0xf1219cc2e501f2 0xde4325867d08c2 0x10dc20b83331446) (w 0x67c3a281b50672 0x11d421e41b581f2 0x14b457283111472 0x25142f787350cbe)) (q (w 0x1d14060826d036a 0xb9407c81f7033e 0x306145802502de 0x1d8c49d85c30eed) (w 0x194436b874f099a 0x1a2c23c81b58c92 0x16fc08882c712ae 0xb9407c819f0e8a)))) (q (q (q (w 0x149c19984168623 0xccc53b43398e8a 0x244c46e82050c5a 0x1d1419c845711ae) (w 0x171c47d4205833e 0x24d451a85c30673 0x9c05d4379965a 0x1941bc83a90742)) (q (w 0xccc0b98361010e 0x1d1420b84f304d2 0x21e2e389a4804f 0x243c47d88f114f6) (w 0x4d456484571226 0x444102865f004e 0x30418887350212 0x8bc0b782e50516))) (q (q (w 0x940fb819f0e8a 0xd1c23d402781f2 0x1dd42e087768183 0x24ac0c0807502df) (w 0x5ce37186d7129e 0x81644883b30ee9 0x1d144208a4d1109 0xddc0f985848623)) (q (w 0xa721b0c8431142 0x18cc52089f902f2 0x152c37181eb129e 0x5f41b284cd0666) (w 0x2d0c1d483d30a0a 0x1584518858b0b12 0xbe417b881504d6 0x10fc19b844508be))))) (q (q (q (q (w 0x3407282710886 0x3143a28bdd051a 0x67c01280270bd2 0xe141e9417983ee) (w 0x7ac2af858b045a 0x8fc1358561057a 0x253c5558a41082e 0x20940af86e30cea)) (q (w 0x1034541417d8e8a 0xc643468b470882 0xd964f084f51686 0x1c56e80ef0801) (w 0x8bc0be836503c2 0x1642a540ef839e 0x162416885070172 0x1941018561045a))) (q (q (w 0x1961368a9b001e 0x25bc17d83f50885 0x15842c58589079a 0xd1403281bd0026) (w 0x2a6c4f081df079e 0x1584004406584da 0x2a6c03281e11462 0x3140bc80ef04da)) (q (w 0x94013822f0bd2 0x2292077c19f03ee 0x22a4453894b14ae 0xb9432f830882f3) (w 0x17bc1cc847a82fb 0x5f424b86f50b1a 0xbe417b881504d6 0x10fc19b845f082a)))) (q (q (q (w 0x3407080e50886 0x5f65ee828d000e 0x80e1108457082d 0xf4c22185090b19) (w 0x9ac58f82f707e2 0x1d1411783650406 0xc26172890313c2 0x214c47e8a4f0f79)) (q (w 0x1b8c31983c50b82 0xea42a684cd126a 0x14242228ba70b12 0xccc1f88443087e) (w 0xb943a28203163e 0x17bc184826d13c2 0x103452c430982fa 0xcc56e826b0882))) (q (q (w 0xc240f086f50406 0x3bc0bc817d13c2 0x940138745045e 0xc42077c19f03ee) (w 0x1b5c4a789f1072a 0x57c21688250dc6 0xc461998b0e8613 0x2d0c17e83090152)) (q (w 0xa5c2f480c50886 0x3160cf874514e6 0x236c47f801b0f7d 0x118442a887d102e) (w 0x1dda00dc2431266 0x215447f88b91382 0x21444af88b48613 0x133430483bf00ea))))))))) (q (q (q (q (q (q (q (q (w 0x118449543798992 0x6d418483790dae 0x11142f4801b0666 0x3141018179087e) (w 0x2f7414680e504e2 0x7dc01280270e8a 0x225a00dc0ef033e 0x22a44a583770ea2)) (q (w 0x2a41888202818b 0x9407781cf017e 0x266205fc745033e 0xdfc20685451236) (w 0x2d0c18c868d0882 0x13d42f480c5017e 0x7dc01280270e8a 0x2fe00d80ef033e))) (q (q (w 0x228c44f832b144d 0x23d2184c8a71296 0x2b2a188c8f914ae 0xde626484cd0762) (w 0x13241bc831114ed 0x29dc02087be86f3 0x215443e881711fe 0x2041ba4385833e)) (q (w 0x224452b889486eb 0x11042068b388733 0x1c019830915ba 0x8bc00d80bf03c2) (w 0x7dc01280270e8a 0x17043ba401b81de 0x12450282d70286 0x73c11f8b1d151a)))) (q (q (q (w 0x27c4317817f14e6 0x1b5c36e8675129e 0x24d407d80ff0dc6 0x57c2168957099a) (w 0x8bc00d82e5058e 0x1d140cf802501de 0x1ef424980408093 0x21e4429881311fa)) (q (w 0x1b5c1c2892b0b82 0x115c53b4041833e 0xccc0208ae306f2 0x67c3a280a90406) (w 0x12602480ef004a 0x1d9424980630f5d 0xddc451841d1266 0x22a442188a11296))) (q (q (w 0xc643468962817f 0xb9427a80490287 0x9c077801b017e 0x1d140cf81f7004a) (w 0x23c420e88f6804f 0x12642a88ff0eee 0x24d449783bf0c69 0xb1c024831108c2)) (q (w 0x6c012819f0e8a 0xd2a024c02701de 0x24bc2eb82170926 0x2fe230874b122e) (w 0xb1e42b81f311e5 0x132453b80bf0621 0x29dc52a88f0817f 0x115c48989d9023e))))) (q (q (q (q (w 0x10405f81351592 0x12405482030666 0x1d14077801b004e 0x24aa00dc025033e) (w 0xad44cc40278b82 0x2dec19f8b851702 0xc643468b6306fe 0x23da020ca7309ea)) (q (w 0x23a44788a05010e 0x12642a88ff11f6 0x26b2013c02711f9 0x50a043cbdd03be) (w 0x1d4445c40ef89ea 0x18dc1d285828287 0xcc2c142b597ba 0x1632019c86917ba))) (q (q (w 0xbf429443798752 0x6041cb846901f2 0x1b5c4a789f10d96 0xd3c04084c90dc6) (w 0x229c47f88930906 0xe1a1bfc8f11172 0x224447788b7040a 0x1b5c4f8892b0b82)) (q (w 0x8163a2815f104a 0x22dc3de808102c5 0x24cc2e0889111de 0x80c10283330486) (w 0x7dc0cf874506fe 0x6c01285eb0bda 0x1d141458448840b 0x942f5857103ee)))) (q (q (q (w 0x5e21bfc0f90036 0x197a1c2c5ed09c6 0xe141bf817906ca 0x7dc3a2822f040a) (w 0x6c01285eb05ca 0x23ec20d8892870b 0xfbc497438791d2 0x3e41c384610626)) (q (w 0xccc3bb43a1833e 0x24d449983b314ee 0x23a447d88930b8e 0x11841bc86bc874b) (w 0x1bd41358745074a 0x1d141d081790406 0x941c281f7033e 0x132437c81808743))) (q (q (w 0x13cc088817305c6 0x5e40cf822f01f2 0x942dd874503ee 0x118419c88e88223) (w 0x1bd4135858c82e7 0xea40bc82030222 0x5cc1d085ed126a 0x7dc0cf8745070a)) (q (w 0x191a088c01b004a 0x228c44180810762 0xb8e1458a7282f3 0x23da19cc3991125) (w 0x10406243858622 0xe662f582e50bda 0xb942f680ef0189 0x8141cc80c58bd6)))))) (q (q (q (q (q (w 0x940fb819f0e8a 0x2492102c1110036 0x1ddc49d87730c6a 0x80c19980be8743) (w 0xe960b9874f130a 0x26141d285ed02b1 0x8142f581730e9e 0x940cf87450222)) (q (w 0xec41c241118036 0x170447b42058672 0x283444943a591ea 0x1b5c1d982d8878b) (w 0x80c19988250eee 0x2041a7816313b2 0x17b44f3819f11ae 0x58e22b85eb11e2))) (q (q (w 0xc64271837f0881 0x17ac2f6894b02c6 0x444222801b0e8a 0x12c52d4163804a) (w 0xbf41cb839506d6 0x3ec07f817f0882 0x235c1c3808101f2 0x11542278445033e)) (q (w 0x236c40b887d1296 0x9ac110404b88ae 0x1d6c29683a90b1a 0x12c2f689e71582) (w 0x252c3a786510d62 0x1d140b181731592 0x111400d8025033e 0x279a0b1c11108ae)))) (q (q (q (w 0x2b2431684830bda 0xf41fd89ac85b3 0x124c241813713ce 0x253c36b817f15c6) (w 0xbf41ca86b313e2 0x3ec07f843f0882 0x2041d882d901f2 0x205c47b88d717da)) (q (w 0x1d14564894b10fa 0x111400d828f033e 0x58c0fb811108ae 0x2e142088558826f) (w 0xc6422042d98632 0x1d1409b894b0732 0x111400d8025033e 0x4de0b181f70222))) (q (q (w 0x140c2be83b70615 0x153c29c82350462 0x17ac478423189a6 0x28dc03e8231046b) (w 0x1c2c47b88db01f2 0x2b645ab8ab71256 0x8d2118c38d0e96 0x2bcc138859f09a6)) (q (w 0x10fc22083db0636 0x1ac438d804b0462 0x5cc3a78b570ca2 0x2b244a5890f11f6) (w 0x1d141178163026e 0x111400d8025033e 0x44422b8455089e 0x24579401b83ee))))) (q (q (q (q (w 0x1b143bb4025902a 0x9ac5ff8b2c8097 0x88445c812f0ace 0x4bc379411190aa) (w 0x23bc45b8081069e 0x170442985c1078a 0x1cd42df413796de 0xbf408881370cbe)) (q (w 0x1d1407c828b0a2a 0x177c2ed85dd05ca 0x224a088c06f0a2e 0x1fa411b87770796) (w 0xea426686e3129e 0x22e42b3826b0b16 0x2c7a0b1c8550442 0x110c4f08427081a))) (q (q (w 0xddc2e085150882 0xb9409b8b6f05fa 0x197c2718364826f 0x8c41bb8b6e8463) (w 0x145c0888163026e 0x1d1411785df00de 0x4462ed85dd05ca 0x177c0378b9302c5)) (q (w 0x176c3a2811102e6 0x17840cf81f70036 0x1abc1b341118036 0x2e141e2864f05fa) (w 0x2af45cf89a9087a 0x10c209bc12f01f2 0x8c422088d705fa 0x9ac2c583a9026e)))) (q (q (q (w 0x279c09782210ace 0x11143a2822f0bbe 0x177417288f11296 0x79c5ea85b8826f) (w 0x196c17586f70e3e 0x2b6429e853906de 0x2d5c3a58ab70e36 0x4dc487817309a6)) (q (w 0x4d450285db11f6 0x15c42f88745045e 0x236c43e894b088a 0x115c2f085dd11e2) (w 0x67c088844f08aa 0xd3c1ba41118036 0x8fc447823a826f 0x1b8c31386750cca))) (q (q (w 0xec41ba84cd06a6 0x3ec07f81f30102 0x5e442188a11106 0x67c3fa885b1146) (w 0x1b8c08e8a7482c7 0x57c266806702f3 0x19e3a2842d0366 0x22c201ac1b50069)) (q (w 0x1efa0dac7b707d2 0x224c47b88b9130e 0x110c19b845e83cf 0x14645b74235887e) (w 0xa46148875e8637 0xd4e42a884d10a2 0xb8a1b2c5db0035 0x44400d85dd05ca))))))) (q (q (q (q (q (q (w 0xd0c28642e386ca 0x19445f54367886a 0x1c43a18a411122 0x2ee19980bb03ce) (w 0x8ac11282d500ce 0x103c00782bf0c02 0x10041e882f90826 0x17743a2808708fe)) (q (w 0x10c09b854880cf 0xf1209bc593115e 0x180423e8933154a 0x36417d806b0ad6) (w 0x1d1403383f501c6 0x4dc15f81cb13c2 0xd9c5c089fb0bba 0x77c1a281cf0bbe))) (q (q (w 0x19e2ee82e514e6 0x5c2035c7450175 0x6cc0af84cd02f2 0x89416a806b085a) (w 0x10541e886010456 0xcdc55382f70832 0x19c21f8443046a 0x77c1a28137057e)) (q (w 0x1d142ef8a73039e 0x1d140b185dd05ca 0xd9408881f7033e 0xb8c00d85dd09ea) (w 0x24d42bb8b6e80cf 0xddc45188a706c2 0x19c53980ef039e 0x7dc0cf874505c6)))) (q (q (q (w 0x6c2ee836505ca 0xc1c55540678222 0x177c46b808113ce 0x244c46b88f10762) (w 0x1ae22b85dd033e 0x252c020c04101dd 0x1774172806700d6 0x19e1b281110036)) (q (w 0x1ae2c984050085 0x2dbc04085191115 0xccc0f38a4112a6 0x24d44998651085a) (w 0x5cc03585df0e9e 0x1ac42ba40bb8e8a 0xc4c1d8874f01f2 0x252c46b81730102))) (q (q (w 0x1d1405d84451226 0xd94088801b033e 0x123418540bb80ce 0x13fc27e87af03a6) (w 0x1c743b2857300c6 0x2adc56c83bf076e 0x24d449984d30776 0x210c4508b570e96)) (q (w 0x229450a889f1146 0x29bc34140639136 0x4de0f7884481b3 0x2e7c51b807d0251) (w 0x16e41ed843f01f2 0xdbc34a86990e42 0x2adc38d871d0a7a 0x28144788b5709a6))))) (q (q (q (q (w 0x2a9c17f85bc80fb 0x58e0d8816c8253 0x2ae44a9831b0369 0xb040b1416d9266) (w 0xd408e80e902da 0x1d3c31e8b9f022e 0xd60cf893308fa 0x5c40388605026d)) (q (w 0xda407080d70746 0x342b5822b15e6 0x13c415a8025000e 0x35e23e85dd0c02) (w 0x2004433807b0f69 0x9421388af09d6 0x35c16082bf14d6 0x177c01a80f90252))) (q (q (w 0x24cc32887250752 0x18c3a7892b126a 0xe34117819f0bba 0x177403e403582e6) (w 0x23ec43e881711b6 0x115c4a58135121e 0xd4222844f08aa 0xd9403380bb02e6)) (q (w 0x7dc0cf8745045e 0x1784088801b0be2 0x1d44376401b8036 0x18e3a887d2806b) (w 0x275426480470c81 0xe5a033c01b0e8a 0xfb403f8403132a 0x240c37386930c4e)))) (q (q (q (w 0x4c41ed84d109ae 0x1b44234853d0266 0x1b5c4f886cb147e 0x1f4c320834f0992) (w 0x1f0c3e584f50bca 0x1f60f985910fa2 0x1f43ed85c30069 0x1f943a285e30fba)) (q (w 0x1f3c03387e30f92 0x1d143f18b090036 0x301201ac01b0fca 0x25cc4bb84d704a6) (w 0x1f742a7875d1102 0x1f8c2e185c1143a 0x1b6451f862f1386 0x133449a86d70dba))) (q (q (w 0x1d1401a87df0762 0x1f243f287d70f86 0x2f1201ac01b0f9e 0xccc353406793da) (w 0x2ba43ab801b00fb 0x254400d80351576 0x160418b40358036 0x241420c86970a26)) (q (w 0x2e14065828b0212 0xdf454183f31686 0x24dc3d189ff0d4e 0x274437183190c66) (w 0x1f4c32087510992 0x1d142f185e50fba 0x1f943e487cd0fb2 0xd400d87e308ae)))))) (q (q (q (q (q (w 0x1d142f4806280ff 0x18e2e084570fca 0x1af43e883a90605 0x18c17285ef008e) (w 0x8bc03f87e10b82 0x6c3f184570e8a 0x27444994047806a 0x178c2f2864109c6)) (q (w 0x25042e840638e8a 0x18c3f08a650b82 0x1d1402389450a2e 0x6c3f18457006a) (w 0x1d4458687d2808f 0x1d1402387db0b86 0x6c3f184570fca 0x2ba40338756808f))) (q (q (w 0x6c02381951576 0x17cc1568828808f 0x270c3ae8977145e 0x1b7436c8a3f0c5e) (w 0x18e2a784c90dae 0x21da033c3f90779 0x19c4e886bd0d1e 0x18c320848f0916)) (q (w 0x16442f187dd03e6 0x1f0c3e587d90e8a 0x1f7c3f187e50fae 0x295c3f2406389ea) (w 0xc6a03fc7e308ae 0x18c3ed80bb8b86 0x115c3a2807f0fc2 0x1d5a031c7df0fc6)))) (q (q (q (w 0x18c55d8ae900fa 0x6c3e48035008e 0x1d5a023c5db006b 0x18e55d8ae90666) (w 0x71c2b385250fbd 0x11f41b886950c02 0x1f2c2668933065e 0x1d3c4c287d70f86)) (q (w 0x16c415f80630422 0x2dbc49786a70b56 0x1704495872514be 0xd43a280470fc2) (w 0xd600d87e308ae 0x1f8c3a28a5707cd 0x1f8c22b80350fca 0x6e01a85e10036))) (q (q (w 0x9ba01ac5e50f1d 0x13443f34047844a 0x18e0f988770b0a 0x1dda03ec27309a9) (w 0x1fe47b8a770eda 0x1e6c3cc841d0ea5 0x2a6206bc7850f42 0x17a43c741118a32)) (q (w 0x170c3a7865112be 0x1d4c3cb81a100ea 0x6c3a287850f3e 0x48e2d681228263) (w 0x11ac1a680d11491 0x19f44fb8a25145a 0xcb422684530c96 0x120c4e0812f0fd2))))) (q (q (q (q (w 0xb543a98195006a 0x178c13583330f32 0x1e7c3be87930e8a 0x14c415e87850f42) (w 0x35a01ac5910036 0x1df43a285e30666 0xd600d80350a62 0xfc418a897505f5)) (q (w 0x10fc22085170f1e 0x194407c85d30fd2 0x102c51b84450e4a 0x1e2452b892b0e9e) (w 0x1e7c2d685c10f2a 0x6c3be874500ea 0x8fc0e7817c81a3 0x28dc0f9867501f2))) (q (q (w 0x4c43cc865d0816 0x1d4c0ca807501a2 0x1d14135833305aa 0x14c415e87850efa) (w 0xd43ce85ad0b82 0x34600d879f0f42 0x17d4410807d14cd 0x24ac39b85ad099e)) (q (w 0x1f62e08b570e36 0x35e0e38a6710b1 0xaac4b9854f00f9 0x174c28c852501ae) (w 0x113422987250e6e 0x3443cd8a571256 0xd43ce85c10b5a 0x1e1c3bf87930e8a)))) (q (q (q (w 0x1e8429882110f3e 0x132201ac01b0f0a 0x19ec4c287370b9e 0x7cc395830d0d06) (w 0x13e203ec2af0926 0x47c03e8799099e 0x66c3bd8493055e 0x1e143d0879f006a)) (q (w 0xd600d87450efa 0x177c3a98a470f1d 0x1d3c32885310666 0x1e7c2ed879d0b82) (w 0x6c3a2877d0f0a 0x176c01a407d806a 0x177c03d878e81a3 0x1dec3cf80d10f3a))) (q (q (w 0x1dfc3c3877d0336 0xd400d87450f26 0x964064403580fa 0x34600d879e80fb) (w 0xd206bc54f0e91 0xecc1ca41318bce 0xbf418c878b0267 0x111435880f90882)) (q (w 0x295c205874f146e 0x179c3ce85ad0b82 0x3443a2875300ea 0x58e00d87a1006a) (w 0x1e7403d85ed0f1d 0x58c199877b0262 0x1e4c06880350e8a 0x6c29887870efe)))))))) (q (q (q (q (q (q (w 0x1664269879880f7 0x3e421f83db0bd6 0x4c65ab871b146e 0x1e2c3a9826b0c19) (w 0x244404080750f36 0x1c942e981310a2e 0x295c495840b088a 0x170c2f3879d0b5a)) (q (w 0xd43a2807b0f2e 0x6c29887a101a2 0x1d4c199853080f7 0x6c03d81a10336) (w 0xc9448e888280f7 0x269a068c92b0dae 0xefc56a41318f6a 0x1c9449989350742))) (q (q (w 0x22a20b1c1731256 0x1d9445187af0c26 0x5b60b98163088e 0x5e63bb864511ed) (w 0xea41df8b67002d 0xd42f0807a8337 0xd400d877c806b 0x2bbc4a580d88037)) (q (w 0x252c49980358486 0x252c499407b8486 0x17a406cc24306ee 0x29dc2e0843a8343) (w 0x29f42498a7e836b 0x27620e9c933126a 0x74c5598ac90926 0x74e49586d70d5a)))) (q (q (q (w 0xd5a0f3c54f094d 0xefc3dd41ef80f2 0x43c16d41f78eaa 0x178c00d85e500f6) (w 0x10b457c8934844b 0x210c53188408457 0x23e42e58ab4855b 0xad63bc88a911d6)) (q (w 0x214442a825903cd 0x215c3c2875f109e 0x115c088875283cf 0x1fc48789130c5e) (w 0x1f447c407f8c1e 0x124c0fb41118ef2 0x2672171c933126a 0x1ddc47b88f10c5e))) (q (q (w 0x13344db85c50dba 0xd2c08842ff926a 0x10a43bc411191f2 0x12b2181c2e3126a) (w 0x24aa183c2431602 0x1b8c36b863315de 0x55c5a483a9098a 0xc1c57a8091031e)) (q (w 0x90c4a5807b160a 0xc560858bba860f 0x1302196c5ad144d 0x1b5437080030926) (w 0xabc35087ed1322 0xcbe3f689910daa 0x2bd2044c08902a9 0xcde4998b05095a))))) (q (q (q (q (w 0x1fea1a2c5e502ad 0x17142f2835796b6 0xd864c886e101d6 0x26b409f85c506ad) (w 0x6a40018361031a 0x5c3f6899108ae 0x6b408a87810dc2 0x2a6c11540178036)) (q (w 0x19a42f2889d0006 0x5a416782bd001e 0x43c04b804f1296 0x45409d818d031e) (w 0x62c4504357835a 0x131457c86e305fe 0xb541288a1304d6 0x178c0048483057a))) (q (q (w 0x26dc4e7889d15da 0x63409f8a890c16 0x6b41ab80170216 0x22320c5c94b0036) (w 0x20940f98ac314ba 0x18cc36b82ad053a 0x183c32e892b0d5e 0x213c0d4824486cb)) (q (w 0x215c3af88451082 0xf5c1b280030f0a 0x4fc08e8a890bc6 0xa341388071031a) (w 0x42c0d681910056 0x62c00d8357002e 0xaf460082d48317 0xbc417a849f0012)))) (q (q (q (w 0x19e41f9845f01ea 0x4fc08a818b0882 0x42c0c8802d031a 0x6c1ab8017035a) (w 0x3d61a98784802f 0xc1b0418b8006 0xbea122c1050fda 0x16342d08b210842)) (q (w 0x145c2d5850f12ea 0x245c53c85d70baa 0x132437186db0c66 0x2a6c12184a3006a) (w 0xb4c00b86ad0bca 0xbd62f1845b1296 0x45c2fc815d0071 0x1ea4422863f1386))) (q (q (w 0x1b8c36c878510ae 0x1842648003068e 0x90c03d800f0a9a 0xbd42f28a9b1462) (w 0xb4c00b86ad0bc6 0x228201cc0111296 0xbfc3b288a303de 0x182c4db89cf1552)) (q (w 0xc1128303085a 0x5c35685e303ce 0x62c17140619296 0xe4030895b0222) (w 0x60c4a580f3048a 0x43c082828b030e 0x5c356801b01f2 0x23cc52787b88073)))))) (q (q (w 0xcc452d415d909e 0x46c0fa834d0206 0x3a429c8537022e 0xfdc2d4842109a2) (w 0x16d4061827d1506 0x215c3f68845034e 0x1e143f5883d107e 0x57403d89390006)) (q (w 0x16342c483a90a9a 0x175c2ea85170b56 0x28fc48b8a7909d6 0x1b5c36d863f0c66) (w 0x116c01a84c90dc6 0x90c54d86ad1296 0xe98946 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,516155),(4,15302230151),(7,15302230155),(9,15302230163),(10,16174530623),(11,5111768915200157179956431317352495),(12,16616790161817110524716516138742267913),(13,711639116379045935),(14,747804643539526401888490962984),(15,95663820357678),(16,138554572652590),(18,1035953270299132054),(19,1022614643705160489310251368510),(23,96768768532615),(24,95),(25,73148498539327906729279638),(26,2810212435536100295590288659114614147426672672),(27,13577744959299411337264),(28,343045004929604786604844605031589647990831),(31,309514329630138465305336471574),(32,8929305122594753274063),(33,16107536496),(34,127558852821063),(35,1080994214576504976),(36,5111766455643418359922185607250014),(37,2920964116040508360546514882527263),(46,1053963822531436699),(48,343045006025028235849665991631824472490031),(49,2676403866000893250071642149899439083457216559),(50,72846451641945773896286353),(51,73451099019200975894929615),(52,522457547176743925505092943904),(53,39881018475815891925488529883326300192),(54,321265438430319699119964784956359499186314),(55,16980517096),(57,126455716896870),(59,2596440611529356789758327236247569),(61,2810212435536100295590288659015533304209596448),(62,2596428235151942711924780200886289),(63,23021327190471245070650143890088807205799945691168),(67,73148535320199122744590422),(68,968361891486384273),(70,124808999395466),(76,309521584107469920158550827033),(90,12618090910408166268998),(91,8707890126871854178443),(93,38690090848697360352739390),(95,3925274199781261199179609954875594469062197280),(96,990912328638873675),(98,343044839871528760619598614823042896347168),(100,2596428235151942711924780267995153),(101,127008023134343),(103,2332702436106670082195404007612430),(104,343040186883755876841235331196595735085088),(105,138554706854005),(106,7158124917955404873866),(107,2596457949944826991556222289412158),(108,41875590750155474116448365232813228064),(110,4178656753193337445729113929236614),(111,927820695659610193),(115,36574286124867378768773145),(116,12656126864564256989916552382708091487068253831464905855451183),(117,87421308977238),(118,39881586266916011853009652914485329952),(119,8855477611153751400598),(122,72544035516900358914555962),(123,126459139424358),(131,14429708351),(134,21269980649851854681295169527417667606),(136,343044507361490292908668562629329877852192),(138,87971601817747),(145,940873120095347694268727517244),(148,134706416509078),(152,11544002588),(153,100948885029553636120862734),(154,102261091672122),(155,981886983817895994),(160,7896048723000072126550),(161,539779640488038812796269871136),(163,2454463750954215499967082181361746),(164,707150362641645626),(168,8080547694432385982598),(170,118208238706830),(172,3925274199448832476061571356319128535381172256),(173,343044507442768502263795587876567878074506),(174,41875428411632951193449713670306791456),(175,927828394320977935),(177,2810223328227543198303267429633563312857268256),(178,1139528364207513686),(180,6936696433977169428620),(181,8966135552649935339698),(182,23021349504840035056909839193144982567691475206176),(183,133050571612176),(185,16242229367),(187,103370499912668569821437974),(188,911196409776455580034838306864),(190,623994928704302947665020502166),(196,8855274904080005603375),(204,702614320642777105),(205,512568232405135836324976926801),(208,41875590792245435452151294579383451680),(211,38884340952089902338810253204984905775),(218,9298248970029331390557),(221,76171219033846935994106028),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(233,5111677298569826727297361927454782),(234,15771566170),(235,1324114368224616454),(240,126455515504774),(242,1089997561312190569),(243,5111761502068101214189564541222959),(251,8855139796093801996316),(252,10994520702001000833034),(254,72844938756707060769087634),(257,76171255634525781959884825),(258,5111766455642384743224724125524030),(259,599227965676726780499659473039),(260,986406526632845459),(261,968382784086392978),(262,1053944578930204810),(263,299617156397832397333771829280),(265,1906774311216278323433512003518490),(267,9298248970029465772060),(272,1409144),(274,23021360655212800333818295879061012472463003869216),(277,2810220602312906447627386574057056018677563454),(280,40047740028864455664509108767893471382),(282,118211728785558),(283,86441553765684210439553055),(288,240188176162233725026115518486),(289,138553096110173),(291,968383331963191431),(295,11879702648),(304,842269349196734606),(305,8523413693231168536710),(314,8043428987816261165072),(315,2268352339660451890939053325606752926706107787283620184089),(316,34457559077345611443757074),(319,133053390676114),(328,3772884749584700359800644822319129),(329,309520072249178594676352221213),(331,1859756),(337,510083890325488161882828259462),(342,6774894324722861442214566746865711),(346,2810220604306748287795359661078624173386350624),(353,76473561164692741804105885),(355,9298212957725321977899),(356,103372492719540855481499670),(358,1751934893556088862),(364,74055635715979087561023695),(365,73451099019195478068289686),(369,326696995111002664143544577230355281985568),(370,16242262243),(371,2596448046424069914591513069420576),(372,7505328436485266815150815311478868),(373,14794739153262386675778),(374,871557544949572360999882981406),(378,1544937361396970570523784161595849025950517128610303426607),(384,7933045822529712865423),(385,343044505860591982238223590328348768190496),(386,40213893525855642120111413594191020070),(387,103678991268380411097932841683052902238833857062405935477853503535),(388,623994928667391444563161432126),(389,247614002861602096447494873094),(390,316948316837003123958430908442),(391,12027736550504451858438),(392,623994928666900496128685047870),(393,2596440611529356789766573640638486),(394,87971601719431),(395,8707854089827222978699),(397,316949224417041257691215495230),(398,2596457946921811380668208729522208),(400,963883583378350214),(401,1035941177416278150),(402,58491143491834868234494796469189140512),(403,282281160255261575416230772770),(404,131956899332271),(405,9298249001915302977622),(406,309521584070648511599563440190),(407,41875590670909781808909790380894724190),(409,11611119761),(410,9298249016208954138736),(411,39881018436201810668356361086822973502),(412,76171255787646519620517950),(413,8892272009660383608988),(414,1089990971021205705),(415,16108036305),(417,16108036313),(418,8965955375125843034250),(420,8523413690482456576143),(421,1135033558256984169),(424,264948488215860274008162443278),(426,309517654397539365418002808861),(428,70730204196260227071967433),(429,981870489063325789),(430,4361233110409857057519231321645190),(431,1103500120501665942),(433,1026924631440097455),(436,1053962173263995018),(438,1630361895557636173),(441,104575662488404121520398365),(443,16242098295),(444,132506721845329),(449,9298244509318241452204),(450,76171255940778802958499902),(452,118761685434439),(453,986375739971518560),(455,1026923531190263979),(456,968376734960574611),(464,62478827568346689296877542927114051600),(466,133057014063216),(469,931003453578122858288372416570),(470,114852565094406983399596124),(480,2454463750953809599534918059819040),(482,133054732361806),(483,8855274911783164182555),(484,91270203826323),(490,1393961290683698279873004532226591023360614417),(491,1094501715057696903),(494,133601804075155),(495,16308437082),(497,3936251688831021646868733900778557884997058589),(501,842270998262947987),(503,9298248997517256466510),(511,36574286205938771480272946),(517,7895782990828364791870),(523,9298248978823746617406),(530,15938563406965527789630),(531,16241754226),(533,871548477895258300936769241117),(534,1080977169931051089),(535,10603716638),(540,106389936675052950703570969),(557,1777878),(558,8412710711340798935190),(561,309520072839564486373655674928),(562,9298239996914467348573),(563,71333560125763489681858699),(568,103367622207080622914215958),(569,12483657786),(571,299616552525231895230632108049),(575,8929206034605448282258),(576,2596388618048186536252679733690382),(587,8486470663288824971398),(588,8855148803289835233310),(590,9335079443521531822237),(592,73148055835466941607329927),(593,138553297944732),(594,106389641527148872540094481),(595,299615645646399760565159534609),(597,100949106403997718168330257),(603,284757342233196325944452268046),(604,2393542236974530736983432948293646),(606,8523422700980246069390),(611,2596440615458919105842927888621582),(615,37783396492988639789695036),(618,4505254168113195908854473693717504993710637090),(620,120402966077483),(622,309521584107542001946609573948),(623,16242229475),(624,14362288217),(625,72846414748459278966317201),(629,13872528070710259392600),(630,2596448045517006533923277111803918),(640,87421308977176),(662,15638249672),(663,16108036296),(664,1409048),(665,38094512531770451473069501516647638381518255775826),(666,517286689427102108695301729244003095109658),(673,8744810635517526139046),(676,15704883306),(681,16308322400),(682,316948317316762585062955171887),(684,8929206035155875692742),(685,1040450275608019079),(686,15302230187),(687,132506990485680),(689,959381633421082768),(690,309521584070576447956130725913),(694,1135039063399416012),(695,32644945066125572801159182),(706,316948316837003117360555835430),(707,15436447846),(713,13825835086),(732,7545972485668620737230982064275538),(734,16443654356),(767,102266259095598),(772,9298140877039728304144),(775,1909596618668884030),(782,21269615559050743809752956564605714454),(783,32644945066126123295170586),(784,981897975645864011),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(791,3481969),(792,79167052046361),(793,3547451),(794,9298248963432396005392),(795,73148498426724169733521551),(796,3547409),(799,3547417),(801,36574286124867380446748704),(804,3383583),(808,3514655),(809,2596440611529356789758327236280337),(810,14499591230488700059682),(811,70729134154481968390389898),(812,56219515255621432061149216),(814,1945625415687847998),(815,1040455773166624934),(816,3367558182780851596774696775971870285102383138),(819,10884029409635961733186),(822,125356138160300),(823,111225898316026438285582384),(824,279806791223253364956681854990),(825,3481903),(826,3547439),(827,13872496541112807710761),(828,118211594018951),(830,3416379),(831,2454456317570733495200563322945562),(832,7158129430352400441490),(834,10066747431),(835,114852675792881974466011165),(836,104575551798932480008347677),(838,125908511481958),(840,73144476730238337148239904),(842,14942313105852063088706),(844,15052993570294320398402),(845,1035908187906162790),(846,8412692696942356586638),(848,1089951383434608754),(849,2596433184796258281169247512297501),(850,118761685573767),(851,11544018974),(852,1409120),(854,85771571437601),(855,3481935),(858,73148055281481851544780832),(859,3187027),(860,1085495067505197165),(861,1080944184179867760),(863,3383639),(864,2535600816102142132265419658395682),(865,2596448045517486203315688227454990),(867,3514711),(869,3383643),(870,2842911),(871,711654509138894875),(872,104576031423286146071388186),(873,3514715),(874,702641815480746012),(879,13577312604388663763017),(880,80273610948728),(882,1053922586415644778),(884,225322920576877649162462814222),(885,39881586313959245351701369235456884768),(887,309520677302469803284835729470),(888,34458075442046894512341019),(890,128108541436054),(893,15237587128865224638526),(894,15643401989337891192891),(896,3481963),(898,2596440611529651937663506589097998),(899,103365905473681),(900,38689980082640883326271514),(904,292188609283274450977964998682),(905,128107534688406),(906,6862977020473640075402),(908,3383667),(909,3416435),(910,13355929156955920621615),(913,15705358563),(916,2170458015767001613512579800506382),(917,94905289007684416478355482),(921,16913440985),(924,133605160050835),(925,1715941834691952702),(930,10603716655),(931,6774904233074746505169469876854798),(932,316950433342874385868051415102),(933,1891582220159402046),(934,26296350451642499535708185),(935,1927611017178366014),(936,37783285731457754703839264),(941,309520676712101922135804739615),(942,109412398870107956040917039),(944,299615645461932319830211559449),(945,479157454129865678293833938161300066795537),(960,80273610948632),(994,968388282986668167),(995,2535593388461832583465130476830737),(1011,131956899332135),(1012,5801001906877113450976767297970193),(1014,837749804301860922),(1015,932349038459986065),(1017,264946673646399610962649014289),(1019,14362706006),(1020,480520577683169736455055644302075650310207),(1021,981864992377716826),(1023,20106946762926914808466907235166257186),(1025,1040449725517127827),(1026,2596457950851484377201856932700189),(1030,94905288935628472513347613),(1032,127008760782983),(1036,2596457950851484377201857268244509),(1037,2064513),(1038,16912842876),(1039,38690090871222505986310206),(1040,122408351372412926619615298),(1041,132502963200081),(1042,7140032168159245697032361563897888),(1043,170161290163813531935665755039884986646562),(1047,102260554784826),(1061,2596457950851595152241891767672902),(1068,67299874919211186969567708760530026562),(1071,827013467373116912681397903407),(1072,657601420891725911),(1077,1085489020191482032),(1079,2454431560583041301546289728946210),(1081,1085493966718501037),(1088,13577366650333239574576),(1092,871547570758171732196060299281),(1111,14631141466),(1129,720663362090967179),(1131,113256207949902),(1132,11142603627870231584782),(1152,783705507583754289),(1155,932356184748441735),(1156,13208413749512468447302),(1157,3383655),(1158,126451421356128),(1159,15435874393),(1161,16107044953),(1162,6420237140058287759494),(1163,3449209),(1164,729175),(1165,14564360401),(1167,1035941724957171855),(1168,117660429033558),(1169,2596448046424512636449281830158368),(1170,13872496542763753201752),(1173,1860057022767808574),(1175,38690090871222505315172414),(1176,13614260141229840515131),(1177,316948316947827721182896439328),(1178,316948316947827718983336312864),(1179,94905289007702009469853725),(1181,8855473062466563088465),(1182,3481959),(1183,139102583758934),(1184,1697927436182470718),(1185,267427390608980069483643527194),(1186,132506722099345),(1187,14020088512500852293692),(1188,37783396483988588098945072),(1189,1753177),(1190,2332717292293872877564855278870554),(1191,3547423),(1193,8855419025868775497821),(1196,106389641527148872540037137),(1197,15436791927),(1198,1139543212312354989),(1199,10551947470165694996494),(1200,8377150211930747717907568852140119),(1202,91277847263391892245962766),(1203,1085497268004839597),(1205,34458075442046894512341010),(1206,118208171557006),(1207,15637995687),(1208,318538526284179274509507317537108226687008),(1209,14020088512500382261301),(1210,132506722082992),(1211,13577348635934796931113),(1212,118211527385238),(1213,716157561896435770),(1214,72846267160992591470190726),(1215,127558852821167),(1216,3121505),(1217,963850593868234838),(1218,3514721),(1220,316950433268988321034756644893),(1221,2892123),(1222,292181355580764792915323568154),(1224,1134987379708313724),(1225,80273610948704),(1227,2028448957264014187371642338213922),(1229,127005405601962),(1231,968389382431170695),(1232,281775069852026698959501527200249382428697),(1233,601703846640862854327546560650),(1236,10551947470165694996502),(1237,279807093454690238819551412241),(1238,675620217716523094),(1239,74055635666422995226960012),(1240,3449175),(1242,14564352200),(1243,138552827412599),(1244,109411771653779054783848495),(1245,837755299107913761),(1246,103365838479520),(1247,139099966382240),(1249,3416445),(1250,14362271840),(1251,8412589090508473778310),(1252,138550344384558),(1253,14315123807345938333762),(1254,87969252507694),(1255,117660227395642),(1256,117658348347422),(1257,96768768655499),(1259,13023680565607273906190),(1260,85768417255452),(1261,8892393618396201476263),(1262,968356393055764614),(1263,842260551895662682),(1264,14430003350),(1265,932341340804694166),(1266,343043510440676692923661083176761050153022),(1267,119853277724761),(1268,5866762749257175728218),(1269,8892357568158705770669),(1272,3383631),(1273,2892111),(1274,797232252404785295),(1275,3416411),(1278,16980295799),(1280,10604257310),(1281,1966209),(1282,1053944579064004651),(1283,132503769030816),(1284,139104395567264),(1287,102266259619903),(1288,329428891192728526223992897260077208551450),(1291,594245071879327059109264850984),(1292,15503745190),(1293,108203325499062034197168166),(1295,7932942212246130442326),(1298,777458686794480180998057615391),(1300,981870487116439579),(1301,932347939015483531),(1303,14020088508102268911676),(1304,1085497268005273776),(1305,1085495066230128813),(1307,316948316837003108563388907534),(1309,104576031414278396255133725),(1311,3383659),(1313,15975159623448317476890),(1314,316949224417054765191562715198),(1317,1089998115900219527),(1319,309517654397566396361548759069),(1321,774710954927669382),(1322,309519165923766777377276010522),(1323,4612231017210527285310),(1325,2028448957264014187361744988487686),(1326,6774904233076591247136333270474799),(1327,13872528070710057959509),(1328,6862832853051513225232),(1330,1134993975368638494),(1332,711654512695975969),(1333,16980091000),(1334,16242204843),(1336,933445479859527314681725452317),(1337,131956899332262),(1339,1134992876058189917),(1340,777502515631912647754544775215),(1344,8892398125847609213103),(1345,8892357580805304344770),(1347,1067481767030907018),(1348,932333094467453063),(1349,114852675792886373586575389),(1350,8855491099955487432747),(1351,8892393606303452627088),(1352,708177872841491411418101317646),(1353,34230541867963675491598873632262455343),(1354,343044506469098926320611030516779911987214),(1355,299615645461932318731236802577),(1357,16175112368),(1358,8855364976073895190575),(1359,132502963740844),(1360,1135002774212952110),(1363,16443654361),(1366,648571126053855247),(1367,103364831617144),(1368,103915594293390),(1369,871572052649856674244758044704),(1371,3416427),(1373,86871888371745),(1375,103365704147089),(1378,94568469766177),(1379,139099832049809),(1380,138546787393625),(1383,13873000952519625457752),(1384,1053939079559594012),(1385,114852675792884724251983932),(1387,599228870083524056006584369214),(1388,3449191),(1389,1040449725315760270),(1390,118211594215559),(1391,72846488427326089379168412),(1392,117659287887991),(1393,871582330806719663732727447584),(1397,113643749955258445950803993),(1398,119861129699418),(1399,6369300608056628536522515455860783),(1400,13087531094),(1401,1035925782508257414),(1402,927827291655487521),(1403,8486285988213157945478),(1406,131955757604976),(1407,87971601793171),(1408,188590986487485566814634087352969919155929290535198767),(1409,8043744272225300602907),(1410,1080949679992872993),(1411,329429556983299305219412325814804339228698),(1417,70730683825120790760251596),(1418,316950433453563861357854130238),(1423,4888632711090444280906319675056278),(1428,13356005721448725102666),(1431,132505111232617),(1438,86441664356061815668711446),(1441,1040449725517127830),(1442,279807093712985205293582057552),(1451,1873567821649920062),(1452,2596457949944125929702580897972253),(1454,316948316837003123408071114778),(1457,1044962122311327951),(1459,114363102478471),(1462,96768634388637),(1463,38690090871215908245405758),(1467,13208413754460270772294),(1476,1040449725315375251),(1481,70424651904035451478671422),(1482,1562819447361355838),(1484,1089990971155439762),(1485,11678351406),(1487,316948316837003108563388940310),(1488,11812470845),(1489,10737918001),(1494,130303940468896),(1495,15532735037344119160936),(1496,1427417853996387398106950811082083670709436498),(1497,517286693199637728055689100903967705489437),(1498,118761685827607),(1505,132503701921952),(1506,132503768924305),(1508,118761685434451),(1510,589385676642052962122825025625747024388106),(1512,316948316947827721182359568416),(1513,1040450275608486035),(1517,87971601793039),(1518,1089973375546343570),(1525,15790989454375851376702),(1526,127008090284167),(1527,2028384577127457100133599765872650),(1528,316948317648898574874971881534),(1530,102815478497427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1295201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c11a850b02d5 0xff439c828d0237 0x179407489dd04fa 0x178c01c82d3002e) (w 0x124c4ad893281d3 0x1b544ee84570006 0x1e0437087ed1322 0x3a40f0828d04fa)) (q (w 0xe400b86ad045e 0x9f400187ec81d3 0x4444ad828d05c6 0x8bc4a5806103c2) (w 0x2bca0b5c0170d5a 0xff439c828d0236 0x3a40b589dd04fa 0x1082074c039045e))) (q (q (w 0x25c541819300d2 0x24ac0018845034e 0x175428b85ab0b1a 0x18cc48b8a790bae) (w 0x132437186d70db6 0x2a6c12184a3006a 0xb4c356801b0bca 0x3407980110072)) (q (w 0x252c2f1801701d2 0x26e43d6406988b6 0x22520b5c7b10f72 0x1a1c47988bb1372) (w 0x270c36b8a3f02d6 0xbdc58f416b8db2 0x157c2c483d30a0e 0x90c0b5854d0b16)))) (q (q (q (w 0x7be04b84bc8317 0x16941e982f70469 0x1534146858b0abe 0x178c169816b0316) (w 0x69c0c5c5e50486 0x178c00886ad0992 0x3c00b85e50486 0x1a41698a9b03de)) (q (w 0x7d600d803901d2 0x7d4412818b0269 0x179454d800f03de 0xb4c00b86ad0036) (w 0x1a407480110072 0x25f448d84408023 0x15344f2858f0396 0x20940b583db07e6))) (q (q (w 0x90c37a86ad092e 0x1b8c0f98a428317 0x4742a684cb02ba 0x25b454d8a310752) (w 0x1ab40c580970b1a 0x6c08385e305a6 0x8bc57982710dea 0x442f282430072)) (q (w 0x57600b80e900d2 0x215442685c30cb1 0x442f2824302ba 0x1ab400d8069020e) (w 0x24dc3da4011802e 0x3c40e88af0a92 0x25b402d846680d3 0x153403481cb016e))))) (q (q (q (q (w 0x2094371816b0c66 0x41c11285e50486 0x6c2f1806103ce 0xb4c16880170d5a) (w 0x442034c01101d2 0x1ab44a5895b05c6 0x62e2d2849682bb 0xa642e182af0f6d)) (q (w 0xc0c371863314f2 0x79e001811102b2 0x295438485c311e1 0x2b244ec8913055e) (w 0x25b408e81e7121e 0x90c2f1818b012e 0x3d4001815d0bca 0x1a40f0828d04e2))) (q (q (w 0x8bc01c80e90022 0x4600b86ad0036 0x2c17a85a50195 0xa3400b800701e6) (w 0x6c008810b03be 0x1a62d385108073 0x2fb418f80cb0686 0x77c146803900c2)) (q (w 0xe600d80110216 0x1404e83450325 0x27cc19240e9800e 0x3440018843055a) (w 0x1ae40b540d192b6 0x11141f981a71236 0x209412384410886 0x179437a824302ae)))) (q (q (q (w 0x1ab42f180e901a2 0x1eda068c007000a 0x1dec3dd87bf0ec2 0xac2d2828c81d3) (w 0x55c12381930886 0x3d4001815d0bca 0x1c085803901a2 0x6c1698011000a)) (q (w 0x28cc16a4011802e 0xc499402b84d6 0x175c28b802b08e6 0x1b6c319891714f2) (w 0x252c01a84c90dc6 0x1c05340358486 0x64402a81571712 0x179401a810f031a))) (q (q (w 0x1ab400d822f0bc6 0xe60308011002e 0x1540538b8913b9 0x1c4d180ca80c3) (w 0x6340c8805500c2 0x6c1178039021e 0xd201cc011002e 0xd62f186ad0bca)) (q (w 0x55a065c00715ed 0x17940c6819100aa 0x5c01a80d1821e 0x6c00880390196) (w 0x3440ae4035845e 0x32c01a80f50006 0x8bc00b80110072 0x17145c940118036)))))) (q (q (q (q (q (w 0x11cc11083830006 0x5e13683331242 0x245c57785d714f1 0x131437186db0c66) (w 0x8a428b858b0752 0x5c16282430056 0x5e1368bc51296 0x4c221896f0055)) (q (w 0x43c04483fd0792 0x178c54d85e5002e 0x6c00881af04da 0xccc5298a72802f) (w 0xc5408a88d30386 0x2c0457a4035835e 0x252c121807b066e 0x2f41a0803a8073))) (q (q (w 0x70c539403b8172 0x298203dc1050516 0x214442788450ce2 0x1c404880390006) (w 0x2a40ba807b0322 0x179412181af062a 0x178c00d8011006a 0xd5201cc94b002e)) (q (w 0x2afc0d2854f0552 0x215c42887a9109e 0x29cc00182970f0a 0x20c0c8828b060e) (w 0x6bc4a58039001a 0x6c00880350bca 0xf2201ac0170bc6 0x9f41fe87390236)))) (q (q (q (w 0x6bc01a810f0112 0x2dba01ac01b0022 0x1aec01cc5190006 0x1ee34d86e10fda) (w 0x2b1445780030ea1 0xec1348473103a 0x20c469818f00a2 0x252c4ad801700f6)) (q (w 0x179401a80cb0112 0x8bc00881af062a 0xc52b40118036 0x1a8437087ed1322) (w 0xea459785d6802f 0x24cc49a872514ee 0x16b404c40359256 0x215c42988550f52))) (q (q (w 0x22e2054c0030f0a 0x23fc3df88fb1766 0xddc01a40b990aa 0x6b405482d31296) (w 0x2f600881950036 0x2d0c23d8059014d 0x16617b83f108ba 0x8d458f83fb138d)) (q (w 0x5f40a8819300b2 0x278452585e905ca 0x9e44064059821e 0x214c2da85b706e6) (w 0x170410b86b5004e 0x1b6c48b85d70bb2 0x1b2c36c89c30172 0x132c37186330dae))))) (q (q (q (q (w 0x2ecc3ce40d18486 0x276409a89e708ae 0x270c05c80d11592 0x1b5c36c86330d96) (w 0xea428b84cb0dc6 0x4c2b0858b0b12 0x90c54d80a90186 0x7bc2b08a8e81a3)) (q (w 0x2f740de847f001e 0x278402c85ef01a2 0x2a6c05e8423021e 0x6b41698195045e) (w 0x34600d80111496 0x3ce4a583770605 0x2acc12c807913ad 0xe940da816f078a))) (q (q (w 0x29cc07781d3039e 0x3cc08785e905ca 0x6540d680a901a2 0x1ef2077c01b0022) (w 0x17042fb8853055e 0x270c05c85cd004e 0x1b6403e86330d96 0xe940b786e30dae)) (q (w 0x9e12183030992 0x21c5e980e30545 0x43c21f84231496 0x1b2c36b88248237) (w 0x11041ed86890632 0x276409a89e7087e 0x3bc1218027088a 0x2a406880f3021e)))) (q (q (q (w 0x440ca801b035a 0x247c34e86a4804f 0x5f40e981e115ba 0x2f454d810f045e) (w 0x654054802702e6 0xb4c008801b035a 0x3442b0802481a3 0x2f40878a9b1462)) (q (w 0x9c00d82d3045e 0x9403f8302804b 0x6b4054802702e6 0x96008801b032a) (w 0x295a013c2bd140d 0x884213807f9296 0x11cc00180bd903a 0x21c09d818c81a3))) (q (q (w 0x9c0688423021e 0x9ac01a40d1822a 0x2a44a58377082e 0x642077c0110d5a) (w 0x3ce087818d00c2 0x292c07980d101dd 0x8bc00d80250022 0x11cc001841682a3)) (q (w 0x63c0278169057a 0x55e08a80170276 0x55c35680a90605 0x3cc4a5837702a2) (w 0x4400d822f1496 0x115c4974151804a 0x11cc11080d30006 0x5cc01280270a62))))))) (q (q (q (q (q (q (w 0x3be077801102a2 0x43c06586370321 0x63409f822a8197 0x5740ab810b1512) (w 0x252c07780f50006 0x940a881730196 0x96008801b045e 0x4141458a190391)) (q (w 0x2dbc50889e881df 0x4fe4a58377023a 0x2a600189bb0151 0x8241e480650bdd) (w 0x634054813f0112 0x145c01d808301de 0x344162802b044e 0x6bc5e283150022))) (q (q (w 0xae012826d0036 0xc5408a88d3002d 0x5c43982c4802f 0x9b401580cb1296) (w 0x6bc008822f178a 0x252a00bc01b004a 0xc5408a81570112 0x24419b402b835e)) (q (w 0x2bfc0a681910486 0xac05481af020a 0x252c00d8025002e 0x105a068c01106ee) (w 0x63c028803b04d2 0xddc068832f0106 0x2a40d783151296 0x4400d80250056)))) (q (q (q (w 0xce4102848081a3 0x110c21f82fd088a 0x90c06580e31712 0x6340c8820900e2) (w 0x2a4068810f0112 0x940d780170056 0x4600d822f0022 0x1a84075810d0ff5)) (q (w 0x224a00bc10501f2 0x10ca012c77700f2 0x175c1958517008a 0x245c36b86bf0c86) (w 0x22e2015c4c90db6 0xac47d88a7021a 0x8042ae402b86ee 0xa1c0c982a7014e))) (q (q (w 0x116147826312e2 0x14c411080d301cd 0x1b842b2899081a3 0xa4a075c6a10f02) (w 0x189c0e385b30562 0x954081894d024a 0x21f440b88db1172 0x1ddc3cf87bf11f6)) (q (w 0x8e428b85d711fe 0x7ac10f80710b12 0x2fd41538193039e 0x3e4061827b0296) (w 0x25c0c941258422 0xb9402280eb029e 0xa341528192808b 0x39a09fc1df1022))))) (q (q (q (q (w 0x4943c688a70656 0x3e4068813f008a 0xb44169802b1536 0x1b6c33a89171256) (w 0xddc26486e30dae 0x17ac17281951296 0x17b4121822f0bce 0xae00d81ad0022)) (q (w 0x7bc17e81330671 0x1c408789dd0416 0xa9a073c423143e 0x39c13d8bf511b2) (w 0x1c4087892b02de 0x4400d8423143e 0x1b8c36b867513e2 0x27c409940e78992))) (q (q (w 0x235c0e986d702de 0x110417e8319104a 0x41c54d80e7088a 0x1c40c282d105a6) (w 0x108c087813f143e 0xb942f682430056 0x179c0d681950bd6 0x172015c0110036)) (q (w 0xc14d405d86f6 0x496001829c81cf 0x2592099c0030599 0x108c50f41518006) (w 0x576254837282af 0x1bea0b5c1ab11a5 0x1724388418b8006 0x6ae2e28aea834f)))) (q (q (q (w 0x19ba0dac6151515 0x12a444441c38c2e 0x79e54d8a3083c3 0x2620fac1b717dd) (w 0xc1094099834a 0x8160d484768403 0x3ba104c2cb0fd1 0xc5ae40ef8216)) (q (w 0x89630c89228427 0x1872115c5c51095 0x186c0644245895e 0x9e625887468193) (w 0xc32149c4bb0625 0x12a408642998006 0xa6e2e48960821b 0x194a14ec4b309d9))) (q (q (w 0xc54942a38976 0xb362178a94855b 0x135217ac8ad0ff1 0xc13b42ff8b82) (w 0xc1e25986d084ef 0x2892104c4b50411 0x1844115430d8006 0xa4e16582928457)) (q (w 0xae00d81af0055 0x145409e828b0319 0x8ac04c82fd0262 0x22bc06987f714ae) (w 0x14c440e84270442 0x2f0c2f582e50bda 0xac00d85e71296 0x53c4ee422b8022)))))) (q (q (q (q (q (w 0x43c1c8818d027e 0xb94015822b027f 0x6c00885e70bd6 0x90c10f80d08057) (w 0xa9c2f6803503ce 0x60c16982d10512 0x6b40ca802b02e6 0x6c00885e71296)) (q (w 0x8ae42f88928307 0x158a165c3b30725 0x12ac45842f385e6 0x297403c83138e52) (w 0x8ac321832b0c6a 0x2972192c243160e 0xcac31a83ef0626 0x3aa115c22b0c86))) (q (q (w 0x9ec115809d012e 0x252c0c982a700e2 0xda4483828c812f 0x52c152832501d6) (w 0x25c08e8185029e 0x79c0688569043e 0x1b5c4f882d305a2 0x17b412189330992)) (q (w 0x5cc4a581830bd6 0x65400885e70056 0x25e00d81af035a 0x41c37a837917a1) (w 0x43c2f6824305a6 0x5cc0ca81ad012e 0x6c00885e70056 0x4c4562842a812f)))) (q (q (q (w 0x13c0df82a6813b 0x6340b480290512 0x4f415c8115031e 0x17543978985013a) (w 0x207411080d31296 0x179c0158173039a 0x4404b8bc30036 0x63410381908053)) (q (w 0xa4087802b8722 0x4400d85e7012e 0x4c42a781b48053 0x1524021881d01a6) (w 0x42c08281be812f 0x1ddc1df80ec81d7 0x4161df83a081db 0x22042bf851911c5))) (q (q (w 0x23b2085c0ed020a 0x203c45188e504ee 0x1ddc3ac83e28307 0x96407487750ed6) (w 0x1b7431781050216 0x3a608886db122e 0x3a447a81830f35 0x1afc4a583770606)) (q (w 0x42e36b87190d96 0xb5c43c80b510b5 0x1ddc1d687708223 0x60e12c87790eea) (w 0x23dc45183350355 0x7ac11c41b58f36 0x60c0c982a700e2 0x77c02281b50296))))) (q (q (q (q (w 0x29cc0e7828b050e 0x245c0e581110216 0x34433a86bf1386 0x1b5c36c86db05ea) (w 0x90c0ac83030dc6 0xddc2f585ed05ca 0x6bc2f382d11296 0x6c1178195035a)) (q (w 0x5a022c0290022 0x63c0c680831296 0x19fc3a44017862a 0x2644350854f0b5a) (w 0x1b8437286bb1306 0x4740a7814b13be 0x5e1bb8315002e 0x20c28081a50da9))) (q (q (w 0xc540c7818d15fe 0x1a8433f82e28217 0x277c37089831322 0x52c0a7811d06ee) (w 0x53c3708983088e 0xa2c0ef818d0296 0x4440da80e914e6 0x1b5c36d86bf122e)) (q (w 0xc0c121815905ea 0xb941bb894b0d5a 0xb54111826e81d3 0x4f415c811502d2) (w 0xa411780e902b3 0x6c00880450bda 0x1b540d2878081d3 0x5c085814f0296)))) (q (q (q (w 0x5e18a85ed0486 0x63c0b480b105a9 0x5c09e82b9022a 0xa4008801b01d2) (w 0x179c00885eb008a 0x12840ab40178022 0x116087818502a6 0x2dc11682030f29)) (q (w 0x91c4d6804f00ae 0x108c23f820b0ada 0x2bca027c96d021e 0x3413d80a7018a) (w 0x15e211822f000e 0x25b402b85ed009d 0x14c2027c107021e 0xa34150815b0406))) (q (q (w 0x53c0a5804508fe 0x654087804f02a6 0x41c16981af035a 0x4400d85eb05a2) (w 0x4401580170052 0x179c00d8017021e 0x87c2ae40118022 0x228c4a687ba802f)) (q (w 0x9d2014c8f5116a 0x24d44a981f7077e 0x1784008402b9266 0x4c43518472808b) (w 0x13e45787f7084e 0x1d7c12c85190191 0x15e428884d10aa 0x1ae035800308e5)))))))) (q (q (q (q (q (q (q (w 0x1afc365871904ed 0x211409b84390dae 0x214c3f588550f0a 0x213c421883d109a) (w 0x13a053c94b0006 0x1774008404f8bbe 0x148c29287fe8163 0x32410282110aa2)) (q (w 0x1e1423982591356 0x1fac42488550ebe 0x213c428883d10a6 0x177c01540c58006) (w 0xb9a074c0c50193 0x177c03781370a2e 0x159c2c5410b90aa 0x24d41d4804f0297))) (q (q (w 0x3a4085800306ee 0x11400880b105a6 0x6bc0d6819506ee 0x1802027c01b1296) (w 0x11c11180b1935e 0xac16082d504de 0x314499847d0bbe 0x1654092402b845e)) (q (w 0x18cc55b871d023a 0x2d5c49a8573031e 0x2dbc0f980910cba 0x15240358003148a) (w 0x10c2398221084e 0xddc0158165158e 0x6a43c2402b9296 0x2d9c35d40918ebe)))) (q (q (q (w 0x13141d4842d0336 0x1b5c058847d00ba 0x4ec04880031256 0x9bc023822302d2) (w 0x1ab4160811505aa 0x6f4539807a808f 0x734562811502d6 0xac0238315158e)) (q (w 0x6c11782e51296 0x13c1bb80450022 0x1ba015c0110bba 0x11e0018b6f0a2e) (w 0xac4a584730442 0x2824008804506ee 0xae008804f0056 0xaa022cae10441))) (q (q (w 0x322015c0110bb6 0x6540b980570006 0x442f081af035a 0x2d0c06e404f8036) (w 0x9fc00680e101ca 0x8f403c83c4801b 0x1b8c28b867516c6 0x5bc12c84a500fa)) (q (w 0xa3406481cf074a 0x13c525800d020e 0x6542118af1021e 0x178417281af035a) (w 0x8bc00d80110056 0x5744c58ae2809f 0xc642ef89e7090a 0x110421f83db0066))))) (q (q (q (q (w 0x13c22289d9026a 0x17840d68195021e 0x8bc00d80110056 0x442ee80110bb6) (w 0x13e37a806e8067 0xac00d810f0066 0x26d408d40578022 0x17608781ef1686)) (q (w 0x25bc22089b50885 0x292c389800d051a 0x178402b85db00de 0x43c008822f0066) (w 0x6bc015842315e2 0xbe4009400d8036 0x1840718ac7046a 0x17840658a4b010e))) (q (q (w 0x6340c880550846 0x34019c5db021e 0x8bc00d80110056 0x462a788c2801b) (w 0x270c05681610759 0x118c38b870d0c72 0x37c3e380790afa 0x8bc4808769110e)) (q (w 0xda00dc54f0b5a 0x1cdc39f829b0c5e 0x17b44558243075a 0x1ecc2f588c30036) (w 0x2324465822f1202 0xae2f288aa8037 0xc32e8633126e 0x179c4238553006f)))) (q (q (q (w 0x22ac31084b680af 0x1c6c299407d910e 0xf945d840ad93ee 0x17b446188ab0486) (w 0x231c2d688990bd6 0x295c46540b19196 0x2c44238003001a 0x232400688c7035a)) (q (w 0x3444c8919138a 0x6b43d988cb00ae 0x143a02bc00d138a 0xb940f98585039e) (w 0x145c48685dd1186 0x1784423800316de 0x6bc11788c51202 0x31600689191192))) (q (q (w 0x3142f08047108d 0x226448c89c51192 0x15c2ed800d00ae 0x232c58a88c6808f) (w 0xddc464894b001a 0x15e00680470e8a 0x1d444389450ed1 0x4043c840c58102)) (q (w 0x2e62f480b881bb 0x37e5cf85e51451 0x37c03a81b10ed1 0x6543c88101146e) (w 0x1f544e288990e8a 0x15e0068057008e 0x11c06fc00d0fa9 0x65406e8a3681c3)))))) (q (q (q (q (q (w 0x1e4408082c881bb 0x22643a786c71296 0x15c0238745001a 0x1774461404781c2) (w 0x15c2ed804681c3 0x13fa023c05713fa 0x15e26985390466 0x2cf2074c5ed108d)) (q (w 0x1794121410b8202 0x28fc02b892a8237 0x153c0e1870b1216 0x1ecc0d1801a80af) (w 0x231411781590ed2 0x11c4a58791001a 0x231c1bb800d1132 0xddc205401b801a))) (q (q (w 0x232446388cb0b5a 0x3400d88470006 0x2bfc04189928037 0x264a041c315031e) (w 0x26243d9811502d6 0x25ec1c588ab07ca 0x1aa2041c3150106 0xc03f41259786)) (q (w 0x20c00d8125108e 0x226446388cb0b5a 0x6e023800d1192 0x2e52041c82f1085) (w 0x12243d4414f8006 0x53c3444157908a 0x22e41ad885507ca 0xc225892e829f)))) (q (q (q (w 0x14c406982210fee 0x1ea0acc37708e6 0x89c01d407b90c2 0x1efc0a788fe8077) (w 0x57613d83ea829f 0x5865b78a570695 0x231c4658243099d 0xaf40ac41659192)) (q (w 0x5be15b822082d7 0x34464807f1195 0x2cf200dc01b0e8a 0xccc110407f832e) (w 0x3400d88c68307 0x66e2f488c28037 0x19cc29285190cc1 0x183c5b788c30b62))) (q (q (w 0xc10885dd0816 0x231442386a91296 0x23243fe88bd118e 0xb5412885e106ee) (w 0x68e023801b001a 0x121c02681b714b5 0x11bc07e81030532 0x11c409381110d12)) (q (w 0x1d2c4d8844b07ca 0x3f60018b5713ee 0x16bc07e85df115d 0x2dbc49784e70a46) (w 0x11cc098844b0006 0x24fc21380430a62 0xaec15f82c114d6 0xddc00d81a30552))))) (q (q (q (q (w 0x40e00686a881fb 0x11c00d80fd1412 0x230c031890c8037 0x211c00185e316de) (w 0x271446588c51296 0x199a031c2511192 0x14ec00e836b05ba 0x153c0f988810eba)) (q (w 0x178c2a4401d8006 0x146429185b5003a 0x19cc38084e70a4a 0x1bf45b7892f0c5e) (w 0x14c4239844b0006 0x207411087f70086 0x16d400e40fd8036 0xd2c29285190a46))) (q (q (w 0x1c2c5b7892f09d6 0x2d5c55b892b0e4a 0xc6a088c60f0ce6 0x153c0e141a38896) (w 0x25cc2728326836b 0x6de2a7875d12ee 0x2dbc28b81770a25 0x5de3a589b10896)) (q (w 0xb542f3800d00c5 0x230a031c01b008e 0x9ac35441bd836e 0x11c006806305aa) (w 0x21442aa88ec80c7 0x7be1678062839b 0x6c2f3800d108d 0x230c270894883ef)))) (q (q (q (w 0x6f2101c8c11192 0x29e20dec8c90ffa 0x13d40de42078bca 0x24ac39b870b0406) (w 0x6f60018b57156e 0x474038818f0fc9 0x1f0407381510e9a 0x22a447982c70f42)) (q (w 0x164400681bc831f 0x3f415e818f0422 0x2d5c33e860f0ce6 0x6c2f381f70006) (w 0x63e02380630552 0x54408e8bdb078d 0x63c4768a8d01ce 0x19f415480fd057a))) (q (q (w 0xc307867316ae 0x18c02385e703ee 0x68c0db40fd8036 0x1d943ac87530ee2) (w 0x2adc49587370e16 0x25aa0c7c00316ae 0x1d744b980cd09ca 0x153c2aa81f301ce)) (q (w 0x1a5424a86868347 0x2dbc0e385230d82 0x6ac22585b70b6a 0x21c44688ad10f32) (w 0x63c0d188a11016 0x19f449587370e4a 0x63e0018b57156e 0x179c11082bd040d))))))) (q (q (q (q (q (q (w 0x39c14186f08347 0xb1c3d081ab0aaa 0x63c46f88a911e6 0x96412b82530346) (w 0x24ac39282a90b22 0x179c0018b570cfa 0x25aa0c7c01b00c6 0x16dc0668b6f03d2)) (q (w 0x6ac07382110896 0x2a340e680430f36 0x23dc47c88a311aa 0x1c9433e80fd031e) (w 0x7dc001892b16ae 0x7bc2f382a90b22 0x2952066c01b00c6 0x1ebc5768b030912))) (q (q (w 0x26dc4e788a10bca 0xd6c0938a5481fb 0x23c42f287bf15da 0x26dc4e780fd0b8a) (w 0x33402282bd15fa 0x11600d80630bce 0x1384031c90d16dd 0x178c02240cd92b6)) (q (w 0x24dc3d940458036 0x230c35488ab004e 0x2d5c33e85e51196 0x1142f18047001a) (w 0x27140fb80030036 0x4c03d4045801a 0x263fb8009001e 0x3e00d85db0089)))) (q (q (q (w 0x231c461807d1181 0x29c42340139132 0x11606886a88037 0xa9c177827b0381) (w 0x2540c2809b02b6 0x2f2023c1fb0496 0x6a03dc6a901a2 0x334188401b8006)) (q (w 0x1ec023801b02c6 0x3c010819505a6 0x252c0d68243035e 0x974099862480fb) (w 0xc0c37582b30562 0x23dc3df877701da 0x232440b88db11fe 0x6bc121894b00fa))) (q (q (w 0xddc0078175035a 0x27c413c407d832a 0xec436b82f50656 0x2c1c26486430052) (w 0xa9c08e80131266 0x15b417781c904f6 0x2bc042808b045a 0x7ec12580710126)) (q (w 0xa6121819506ee 0x6c34881610621 0x252c0ca83770052 0x40408640298486) (w 0x229c3f1879f1172 0x1ec01488fb1192 0x252c0ca82430366 0x23ac2d688e68053))))) (q (q (q (q (w 0x190c31a8335152e 0x10c102853080f7 0x16b40f2408581a6 0x89448b85d70696) (w 0x119425283bf0db6 0x51a03dc07b0c12 0x22ac2d683e509a6 0x231c46288c31182)) (q (w 0x2b5a04ac8cb1132 0x25403d82b50ea2 0x120c120409586ee 0x22e41f281010ea2) (w 0x229c47f87e30f3e 0x6c404a88fb1192 0x1f4169894b0052 0x3c010819506ee))) (q (q (w 0x1f62f680a88053 0x25600185ed01e9 0x24d418887250209 0x6541bb80951256) (w 0x264098409b9296 0x29e069881d0a62 0x1f449586d7017d 0x6541bb809b0362)) (q (w 0xc074407d9296 0x1f446588c714ae 0x6c4082407d9296 0x24cc49a872514ee) (w 0x17b442a80030316 0x23ec46488f711d2 0xddc014894b00fa 0x841728329032a)))) (q (q (q (w 0x41445a4029801e 0xad449a87250906 0x6541bb892b1266 0xcb4460407d9296) (w 0x26e46588c7118a 0x22ac42388190f65 0x5b44658899118e 0x1ee2f4807a817b)) (q (w 0x2a205fc5eb108d 0x2fc03d81b10bd6 0x1f203dc1950006 0x295c463407d8bd2) (w 0x6c40d040bf9196 0xddc03d80bf00fa 0x1ee014894b032a 0x23fc001875103a9))) (q (q (w 0x17ac03d88551192 0xa40ca83771296 0x151c169824880f7 0x1ec0ed8a7300fb) (w 0xa600780210052 0x1ee5b7816103c9 0x211c3af83d50f51 0x2144424883d0fd6)) (q (w 0x346001885710a6 0x1eea05ec5e90179 0x3a63cd87df0216 0xa2076c5e91169) (w 0x16b404c402985a2 0xa9a04cc8371056 0x9241258287030a 0x79c54d866d043e)))))) (q (q (q (q (q (w 0x26400f40fd84ce 0x20ec04cc7830f4e 0x4a082c0fd0203 0x17b428b824305ce) (w 0x1c404980b30b1a 0x99c54d866d04c2 0x3c0828aa10366 0x252c014819506ee)) (q (w 0x1b5c00a892a8027 0x20e453b84c901fa 0x3c4a580131192 0x4e014819506ee) (w 0x6b407e81051071 0x1e2406787cc820b 0x1a040a4814110f6 0xa1c038815d054e))) (q (q (w 0x924125801303b2 0x2a6c336821f0ac2 0x2a8400a826703ce 0x252c0ca828f020a) (w 0x211a009c00f0052 0x2fa054c0030152 0x229a067c377006a 0x247c05480cf060a)) (q (w 0x73c4a58195035a 0xea449a80be819f 0x2fe5b785170b1a 0x229c3cf87050fc5) (w 0x1c40678015017e 0x87c2b082490496 0x99c0f38a9b0cda 0x6541bb80130bfe)))) (q (q (q (w 0x4e00780291296 0x245c0808acf12fd 0x2c605884c90db6 0x76c133838f0491) (w 0x2c205fc8dd1072 0x2c60ca81ad0486 0x99c1248a9b071d 0x2fc0588aa103b6)) (q (w 0xddc2f585ed05ca 0xa4009800f1296 0x14541cd82628163 0x87c53688110b16) (w 0x9241268a9b0cda 0x2c42ff81db04ce 0x4e014800f0026 0xc72014c1bb03cd))) (q (q (w 0x2c646488ff14ee 0x1aa2009c2d10025 0x93c20b80bf814e 0x105a067c94b04be) (w 0xadc3548221014e 0x844a580cf05aa 0x76c1728a72819f 0x1522082c5eb0203)) (q (w 0x27242f580431292 0x94412f80731296 0x33c15c82d5049e 0x3c0108013020a) (w 0x41612f8158819f 0x34404d86ad0179 0x97c14b8328817b 0x1da40cc87d481a3))))) (q (q (q (q (w 0x29dc569410d94d2 0x1ec46488ff11e2 0x4c649583850e6e 0x26c0478abb01b1) (w 0x26e054894b017a 0x17a404d814f11f5 0xddc18481311562 0x266c4a580a90552)) (q (w 0x41416a82c50436 0x4140b582d48137 0x3c01080cf0136 0x1ec1c2409b8026) (w 0x2e6c1338a9e8153 0xb544f585fe817b 0x2f40e5826b1786 0x4e00780130136))) (q (q (w 0x6c42eb8a710f51 0x211c42680f50a32 0x21540ca885710a2 0x24ec0d887b68137) (w 0xd2c067c93516b2 0x2dbc0ca8519019a 0x24ca06cc94b12b6 0x16dc2da8211104e)) (q (w 0x23e44728043118a 0x24bc06c880f10ea 0x252c4ad819516de 0x29dc0d8877681b3) (w 0x232447b8933094a 0xc49586d701b2 0x256c0ca894b0136 0x1edc08587da81b3)))) (q (q (q (w 0x41644f884d0f2e 0x3a645180e910a1 0x21543df810b0fc5 0x362085c8a70f3e) (w 0x1ea206cc0130bce 0x4c642b884716b2 0x23143a885e51169 0x23020a0c8f90267)) (q (w 0x33e0ca88eb019e 0x10cc09682850031 0x45c08c86770356 0x18fc48b89b102f6) (w 0x14e438186ff129e 0x20c42788450a9e 0x212441e87eb0f0a 0x2154421885710a2))) (q (q (w 0x66001860b085e 0x1f443f181770ef9 0x120c2644117946e 0x192436b89c51296) (w 0x273c57689d11352 0x30c00c8117136e 0x3e401780ef0226 0xca426885a3051a)) (q (w 0x1c40f5820d0422 0x1794126824913a6 0x65416980d903b6 0x3c2f385ff0bc6) (w 0x9945d040198026 0xefc4e1875f145e 0x120c2648b450db2 0x213c2a785e5108a))))))))) (q (q (q (q (q (q (q (q (w 0xaf423940c38bc6 0x10bc13287070f52 0x30c0cf8091034a 0x17fc4268519108e) (w 0x214442b88550032 0x179c00180830f0a 0x11ca041c00f0026 0x76c16a82490436)) (q (w 0x17fc001808301a2 0x6400780130bce 0x2410881c68107 0x21b446789331042) (w 0x16dc2928523100e 0x102c2eb831b019a 0x256c495872509d6 0x1d441ef40919296))) (q (q (w 0x4c2f380911192 0x2464a5895b0106 0x24447f80bb11d5 0x4c0a0894b0106) (w 0x2464a5895b0106 0x23c18a803b0139 0x1ab455d82650e0e 0x23e06688c88077)) (q (w 0x233c0398b6d0011 0x264a5895b0636 0x1e7c4ac81830eed 0x17fc047803b0012) (w 0x256c49586d7001e 0xc6c47540099296 0x256c00c800911fe 0x252c04180130bce)))) (q (q (q (w 0xccc02140098122 0x23140d48b050ee6 0x2604880090f36 0xee34385e506b5) (w 0x195a041c2bd1379 0x3440ed82d513a6 0x178c00c80090123 0x4c00785e70bfe)) (q (w 0x211c1a888408013 0x21140d780a10ebe 0xc00a884f0f52 0x1a1c3d9401980e2) (w 0x90c09880351196 0x6449587371296 0x2eb4133895b032a 0x79c2a6821f0496))) (q (q (w 0x661338a9b0cda 0x24d444c80dd0fa9 0x2dbc28b858d0752 0x232201ac94b032a) (w 0x194454880350286 0x6b400a894b0e9e 0x256c00c8027032a 0x259c10f824b00e2)) (q (w 0x17fc2f282670052 0x242f1800f0bce 0xf740fe40198026 0xf5c146403581d6) (w 0x99c0ed824d005e 0x27140978244805f 0x2764e78aed13a2 0x30e42a82e7108d))))) (q (q (q (q (w 0x253c4c2818105d9 0x23fa06cc7310e5e 0x232445c87e3007e 0x27406180d90bae) (w 0x3e406d817108fa 0x2a0c146894b01e2 0x6fc052827d15be 0x2cc01a8015005e)) (q (w 0x86c10e82d5032a 0x83403885170752 0x274c12685890b16 0x2a6c2a182491432) (w 0x179c2ff826703b6 0x178c00780190bca 0x15a004c0130012 0x232446588c3121a))) (q (q (w 0x5cc46388c51182 0x94400cc00d0027 0x15ec5d7870e807f 0x20cc28c854f0b5a) (w 0x20e441d8831106e 0x94401f8173106a 0x6bc48088c4807f 0x232c09188c280af)) (q (w 0x250204ec8c7118a 0x243402b85d30e8a 0x231446580130b5a 0xc2a009c173118e) (w 0x3665bb84ff0046 0x34464800d0025 0x36e08387448027 0x153c2fa87371256)))) (q (q (q (w 0x10c40e854901a6 0x4c16a82a9056e 0x8401f81730012 0x16b4486881e8027) (w 0x231c46288c91196 0x24083803f82e6 0x179c2f5801281bb 0xfc02380968027)) (q (w 0x6b40d782d305a2 0x5cc083892b0e6e 0x4f40e980dc808f 0x6440c680890142) (w 0x43c08380470722 0x11e0b980130012 0x14c435484571291 0x93c4e485490086))) (q (q (w 0x8bc128825f00e6 0x6c404a8766812f 0x11405380850906 0x26b2022c1950d52) (w 0x28ac04f82490516 0x2942b680b6810b 0x17b40ec828b08fe 0x6cc0ae80850492)) (q (w 0x92c0e582d50846 0x17b42ac409583f6 0xbc417b832308be 0x2bc045822d0ada) (w 0x7ec12580950126 0x11604b82d5008a 0x22e15b82b9017d 0xec412580931129)))))) (q (q (q (q (q (w 0x20743b081fb012a 0x232c47c88eb0f42 0x22c16a8045032a 0x262c51d4045812e) (w 0x22e43df889315c6 0x92c0d8809306b6 0xb540fd80950bda 0x5bc4788221033e)) (q (w 0x11446488ff0f3e 0x4c004842f012e 0x6d40214045808e 0x97c12880730a92) (w 0x174c28c85868117 0x2560b9804301a6 0x10fc15380e30d01 0x924145828713c2))) (q (q (w 0x111438580090116 0x2540fd82b70152 0x5cc022892b0e4a 0xbf45da40978026) (w 0x1c426989090302 0x23ac1a587e5032a 0x92c47e88f911e6 0x7ec04b825f05aa)) (q (w 0x2a42228095056e 0x253c02380130012 0x2b6449587250cba 0x25e0b980450e96) (w 0x60406380ff0c45 0x7e4038866b02fe 0x14e41258195009a 0x8440fd82d51652)))) (q (q (q (w 0x8840b784d30a9e 0x1e7c478824f0fc6 0x21f447f88f711d2 0x2adc04b88fb102e) (w 0x11432e8b57129e 0x4c117828f008e 0x4e2f585e702e6 0x272402189310115)) (q (w 0x11612f822f08e6 0x17fa023c90f019d 0x5cc00980450032 0x93c024401984a2) (w 0x283a00cc0130032 0x7444cb408b820e 0x22c01f40978aa2 0x4c00485ff001a))) (q (q (w 0x78c02681f4813f 0x13fc29b85390386 0xa044858a3f0c5e 0xeac1ff87250e5a) (w 0x153c26984dd0422 0x213423985ad0a32 0x214c4288849109e 0x1360b9800310ae)) (q (w 0x16b43ce8457007d 0x24ac39285d30152 0x2b2401f40a782e6 0x1340548519014e) (w 0x5cc009809f045e 0x134054890f1226 0x5cc009809f045e 0x10242d98996809b))))) (q (q (q (q (w 0xabc34385f506da 0x1adc2d982e8813f 0xdb441089cb038e 0x7841df844f17a2) (w 0x1ddc0ca88c9094a 0x1efc15e833305aa 0x205c28e851b013e 0x134c2a788db10fa)) (q (w 0x62c39b86d70422 0x2d5c38d86fd0e02 0x73c124409f8006 0x14e40f5809f09fe) (w 0x153c269893d0e02 0x23c402482210dfa 0x23dc474879f10aa 0x6402688fb11fe))) (q (q (w 0x4c004842302e6 0x17e42f281568033 0x13622b8b588093 0x1a1c24485e51161) (w 0x1dbc25388c0813f 0x4ca053c1b10f2e 0x4446540af9226 0x46495870b0386)) (q (w 0x116422881c50039 0x238c3cb8111036e 0x201c46688eb109a 0x1c2c39b8ab70022) (w 0x19744958b570cea 0x1142ff808b001a 0x642c880130012 0x34460401184a2)))) (q (q (q (w 0x442e180730bfe 0x4d404d40118026 0xaf4024401d908e 0x6400e82d50552) (w 0x4c239854f0022 0x175c22b8846808b 0x1e14022873d122e 0x1eca022c5190026)) (q (w 0xefc3a9404993b2 0x2ac4af407388ae 0x1cc45587690faa 0x26e0ca81b1035a) (w 0x26c12186870091 0x26e00186ef0a9e 0x90c25f82bd0d51 0x26c16a82a9145e))) (q (q (w 0x253c39b857b0bca 0x24ac18d86ef0c5e 0x11400186fd0cba 0x146400880190a9e) (w 0xc6c22b88c2808b 0x11442787990006 0x2b2446540458026 0x215c001831b0137)) (q (w 0x3da022c013008a 0x1edc02382d5057a 0x153c4958737013e 0x233c42688e30006) (w 0x64009804511d6 0x260421540458022 0x21640e3409f813e 0x15e44b985cd0a46))))))) (q (q (q (q (q (q (w 0x1b7436c862f1386 0x24ec3b1825b04ba 0x1edc05381b10ede 0x201c460890f013e) (w 0x6542e188cd10da 0x29e2a785c3109a 0x230448781a5013d 0x161c15e87b70f2e)) (q (w 0x238c2a780a705aa 0x1142e188eb109a 0x4600c80130022 0xa62022c1a50099) (w 0x22d424481270a6a 0x23b447c82af0bca 0x2d5c4fb892b0e6e 0x654057404d8006))) (q (q (w 0x27e428800311f2 0x1c403a81550fbd 0x94412f85ff02a2 0xccc3b9809f05aa) (w 0x19d402687bb057a 0x10c2e180030cba 0x4447688e510a2 0x4600c80130012)) (q (w 0xf7a01dc03b0f7d 0x23fc0ca88c903c2 0x13611083330eee 0x28143ae84fb0b09) (w 0x94412f857b0bfe 0x88415e804d05aa 0x1c0436b87370076 0xc37e892b0c5e)))) (q (q (q (w 0x23dc478854f10aa 0xa2c1ae409f91fe 0x1ce404987c5049a 0x20e457183a90eee) (w 0x29dc52783bf088a 0x23dc46480b1001a 0x88447f87bf055e 0x23c42a782d3032a)) (q (w 0x24e42a88ff11ee 0x2b8c3bb87ef155d 0x69452783bf1072 0x23dc47f800d14ee) (w 0x24c464879f0f7e 0xec3a089850442 0x23c42a788550012 0xf7a01dc8ff11ee))) (q (q (w 0x1a52049ca2f0906 0xd342f9846b080e 0x2ca40e38483025e 0x97427b82ab1172) (w 0x1b7c2bc80930bca 0x28fc31789c302f2 0x1b7436c83bf0d96 0x13446487e30dae)) (q (w 0x236c43e8817035a 0x23fc47b88f10a9e 0x88419987770422 0x24e00688c8809b) (w 0x13416a824f0bfe 0x27c01d8221057a 0x6400888e910aa 0x122407640118026))))) (q (q (q (q (w 0x6615787bb099e 0x7600981730039 0x22c201dc00d007d 0x286c47387b7100a) (w 0x10fc22083db05fa 0x9242f481cf0516 0x25401d85ff03fe 0x24ac49e84450e4a)) (q (w 0x7400186fd00f6 0x4c0b980110012 0xc00c401d85a6 0x7447a88510f76) (w 0x251a00cc0130022 0xb542f482a902ae 0x24ac4e1808b04be 0x16b41d587250e4e))) (q (q (w 0x760b9885308e6 0x6400e80030075 0xee00480130022 0xe741cb8a1b1115) (w 0x152c220834705fa 0x8a403881cf0516 0x7fc16a824b0492 0x24f401d85ff04be)) (q (w 0x111426f86fd0d5e 0x24ac39280950152 0x4400c801d0006 0x244c0b980130012) (w 0x2400e80030152 0x6400981730022 0xc04d81608033 0x7647c885711fa)))) (q (q (q (w 0x178c00981730032 0xefc1e040198022 0x1d7c2d6851908ae 0x214c4268785108e) (w 0x115c2d6879c8077 0x1c9403d803f0ba6 0xc023892b0a32 0x5cc0ca81b10076)) (q (w 0x3d419984728077 0x115c0418530808f 0x17fc023800300f6 0xfa026c173001a) (w 0xec02688470006 0x257a01dc0130032 0x253c12588b500e2 0x20d439881ff0bd2))) (q (q (w 0x244c3ef800d0baa 0x6540d682d3118a 0x34462403f8086 0xfc04185ff009b) (w 0xec19a88510086 0x4c0b980190022 0x178c0098173003a 0x2e400840198022)) (q (w 0x24ac39b865d0c66 0xc0b98b5713ee 0x7600c801310aa 0x23243bb81e103a9) (w 0x75201dc1950362 0x1f8c03a819d12be 0x20c3bb85ff0196 0xec110879f0666)))))) (q (q (q (q (q (w 0x24ac4a786d7003a 0x4400481730cba 0x4c42a800311ee 0x442f1801911fe) (w 0x1d5c3e387ce8023 0x18aa009c7dd0932 0x1a644bb809d0562 0x114424a870b0e6e)) (q (w 0x84406b892b08b2 0x153c2d685c114ae 0x218c3fe87910d52 0x230c3d988c7117a) (w 0x34465800d01b6 0x6600485eb0042 0xca400c804d1069 0x6600885eb05ca))) (q (q (w 0xabc2e0873b0139 0x232c3d988c7108e 0x211c1578164803b 0x17a401dc8cb0f66) (w 0x17fc006808b003a 0xb9200cc0190012 0x640ed832900fa 0x46c52a401d8022)) (q (w 0x211c3ea88c3023e 0xed4166403f8f66 0x1f7424c87570f9e 0x19c16d404d82be) (w 0x22fc42388c3055a 0x43c0d78057118a 0x178c01f40718bc6 0x179c2ff800d00e2)))) (q (q (q (w 0x23140048011003a 0x742f385ff001a 0x179c2ff800d1196 0x2341464071803a) (w 0xb4c19489d30b46 0x2400e807103b6 0x2e642ad401d8022 0x2240a98061133e)) (q (w 0x43c1c8818d0322 0x1f842e0801280c3 0x17ba009c7df0fca 0x6340798089029a) (w 0x2312038ca4b021e 0x19e201fc8cb007e 0x1e02a80071346 0x110c28587330b51))) (q (q (w 0xff41e4873904fa 0x64402a8007135a 0x1e211810f031a 0x19c289828b05b5) (w 0x1ee27a83190d1a 0x17fc0068007007d 0x2400c85e30bce 0xb1200cc01d0022)) (q (w 0xb54124829f0436 0x7400c81db01a2 0x24043e340198022 0x221c46287690b82) (w 0x3446388cb1186 0x6c40d680210e8a 0x1da42e087c6803b 0x231c4618887118a))))) (q (q (q (q (w 0x17040ce82a2807f 0x23f444a87a10ef2 0x5740b4811d007e 0x9bc00982230432) (w 0x1843a282d504a2 0x17ac00e8021001a 0xccc35440138572 0x104010800d0026)) (q (w 0x242f585e705ca 0xbfa009c0190022 0x7b414a85250c4e 0x8ec0bf85d303e2) (w 0x1c6c07f80fb02a2 0x28dc33a894f0e4a 0x16b432e892b16ae 0x19c455401d8b82))) (q (q (w 0x178c46182ad0fe6 0x240403a801d118e 0x23143c887690e8a 0x22fc45e88630ffa) (w 0x6b442388cb0faa 0x13d400481950362 0x17fc00680190022 0x4ec4d640218026)) (q (w 0x292c0878115031a 0x240401f40618846 0x17fc3a2800d118a 0x170412c84c6807f) (w 0x23cc42b88fd0ef2 0x1040af88c5007e 0x1843a2800d05ca 0x842ff80090032)))) (q (q (q (w 0x11fa01fc0110026 0x144c4fa83d90516 0xaf419f833d05aa 0x151414b8adb073e) (w 0x1f62f483190082 0x231c48086310039 0x22f443187fd0f22 0x1f5427a85ff108e)) (q (w 0x17fc00680610e8a 0x1f40af800d118a 0x8403085ff007e 0x2400880190026) (w 0x67409782a2803b 0x1e843bc88bb0b82 0x215c47e87e5112a 0xfc2f4807d003a))) (q (q (w 0x6401080610e8a 0x4c2ff80090022 0x4c08185fe803b 0x7600c801d0666) (w 0xc7c1a180690519 0x26b433c855b03be 0x4540c6813b0322 0x1f7a01fc423021e)) (q (w 0xab4461404d809a 0x6743744061908e 0xb1c3d087791176 0xbc4589406990ae) (w 0x19c03d852f067e 0x19e2f184f50d1a 0x178c004800d00c2 0x250a030c5ff0022)))))))) (q (q (q (w 0x1d9c154854f025e 0x2a7412c82d50ee2 0x179403082510312 0x2401f8067009a) (w 0x1862ff80110bc6 0x1843bc825900d1 0x19c02685e502be 0x442f18009007e)) (q (w 0x9443f940618bfe 0x22d415e819d05aa 0x23b4021879b0ee6 0x1794026806110a2) (w 0xfc2f185ff00ce 0x15ba026c0090022 0x4bc1a7861f1746 0x164c457854f0102))) (q (q (w 0x11cc021881d0a92 0xccc35380670bca 0x742f1803f009a 0x2400985ff0042) (w 0x922009c0190022 0xca4172854701a2 0x4c008801983b6 0xb4c4e9808c803b)) (w 0x168c2f3828d0122 0xca400e802189b6 0x44004801303b6 0x27)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,516155),(3,623995230566737385510539616412),(4,138552827445342),(6,70375254507567),(7,117656334876719),(8,1135039062928785502),(9,1135039056083624030),(10,16174530623),(11,15906668715),(12,133057014980783),(13,4908922549543368172693787819630624),(15,95663820357678),(16,73451099019200425870352550),(18,927820696128970767),(19,132502762291357),(20,9298244509318107234476),(21,16308240474),(23,1094507216105758855),(24,95),(25,1139528914902974623),(26,4929222279425650857263751677337738),(27,40377896829916764134326734008692891677),(28,316949224417041257691215495227),(29,623994927855536515050633936958),(32,8929305122594753274063),(33,16107536496),(34,2596457950851595071178745997139993),(35,72544035516907505740136506),(36,10469711900),(37,2920964116040508360546514882527263),(39,1139543212312682646),(43,8855220870237104373809),(44,343044839891811176571291722627420679037072),(46,40213832673677794005998655768156692624),(49,4665271158064301238761710720581694),(50,72846451641945773896286353),(53,39881018510491511578524397217459666976),(54,321265438430319699119964784956359499186314),(55,16980517096),(56,5111766453829918882481805177651359),(57,5313207290912179953745),(59,2596440611529356789758327236247569),(63,86441664356061265778647062),(66,512563700040256555070994374742),(67,73148535320199122744590422),(69,118209983660095),(71,69521130410827606387310654),(73,70376798011439),(75,10323070849920790659831087036759520433705090080802),(76,73146432256252985461162030),(86,567612258207651305079697460745479079551058),(90,12618090910408166268998),(91,8707890126871854178443),(93,38690090848697360352739390),(94,16174645294),(96,990912328638873675),(97,3772845134596416780992403569328160),(98,8892375531421266337807),(100,344405635328275736092077088758075841036320),(101,73148498557335157607760031),(102,569517100325535789667851157566),(106,7158124917955404873866),(108,32702448490995518539256572389027860760266128588872),(109,14428921903),(111,711639116177334302),(112,16979411040),(115,1414163272302936090),(116,5801363422547628973613456795877408),(121,69823398966410836710654086),(126,72846266980834860198011039),(128,1090003066924359855),(130,5801338663746843266007958142304288),(131,14429708351),(133,708166386865487349834184376352),(134,86871888756769),(146,132503701815392),(148,134706416509078),(155,981886983817895994),(159,8523413693779649233055),(165,1139543210835968173),(168,11142315338119512449038),(174,102815746990227),(178,623994927855401374076329508924),(185,16242229367),(190,623994928704302947665020502166),(197,15237587128865224638523),(205,14697709664),(211,34760011924706101771681818),(223,873792345753075846),(228,873793445264703622),(235,1324114368224616454),(242,1089997561312190569),(243,132506990723248),(256,232760536037143348928926007322),(260,86441553675605619815735313),(263,299617156397832397333771829280),(265,38689980082640332966412314),(267,9298248970029465772060),(272,1409144),(280,40047740028864455664509108767893471382),(282,118211728785558),(283,86441553765684210439553055),(289,138553096110173),(305,8523413693231168536710),(328,3772884749584700359800644822319129),(329,38689980015079740278038550),(331,1859756),(332,38689980082640883326205978),(334,2596448045516895853458834854494222),(353,76473561164692741804105885),(357,100948885029553636389298190),(364,74055635715979087561023695),(370,16242262243),(373,14794739153262386675778),(377,117112015798416),(384,7933045822529712865423),(387,12765628834750780792858),(389,247614002861602096447494873094),(390,94904624852840169098043423),(391,12027736550504451858438),(395,8707854089827222978699),(397,316949224417041257691215495230),(400,963883583378350214),(409,11611119761),(413,8892272009660383608988),(420,8523413690482456576143),(428,70730204196260227071967433),(431,1103500120501665942),(433,1026924631440097455),(436,1053962173263995018),(438,1630361895557636173),(452,118761685434439),(484,91270203826323),(517,7895782990828364791870),(530,15938563406965527789630),(531,16241754226),(569,12483657786),(590,9335079443521531822237),(594,106389641527148872540094481),(604,2393542236974530736983432948293646),(615,37783396492988639789695036),(620,120402966077483),(625,72846414748459278966317201),(629,13872528070710259392600),(662,15638249672),(664,1409048),(673,8744810635517526139046),(676,15704883306),(687,132506990485680),(707,15436447846),(732,7545972485668620737230982064275538),(734,16443654356),(767,102266259095598),(784,981897975645864011),(787,14942159955973048975366),(788,15089733908562725388294),(793,3547451),(808,3514655),(810,14499591230488700059682),(814,1945625415687847998),(815,1040455773166624934),(822,125356138160300),(825,3481903),(826,3547439),(830,3416379),(834,10066747431),(836,104575551798932480008347677),(850,118761685573767),(851,11544018974),(852,1409120),(858,73148055281481851544780832),(865,2596448045517486203315688227454990),(870,2842911),(871,711654509138894875),(873,3514715),(890,128108541436054),(906,6862977020473640075402),(909,3416435),(910,13355929156955920621615),(913,15705358563),(917,94905289007684416478355482),(932,316950433342874385868051415102),(933,1891582220159402046),(935,1927611017178366014),(941,309520676712101922135804739615),(1011,131956899332135),(1019,14362706006),(1025,1040449725517127827),(1032,127008760782983),(1037,2064513),(1041,132502963200081),(1077,1085489020191482032),(1079,2454431560583041301546289728946210),(1156,13208413749512468447302),(1158,126451421356128),(1159,15435874393),(1161,16107044953),(1162,6420237140058287759494),(1163,3449209),(1170,13872496542763753201752),(1173,1860057022767808574),(1175,38690090871222505315172414),(1177,316948316947827721182896439328),(1178,316948316947827718983336312864),(1179,94905289007702009469853725),(1189,1753177),(1191,3547423),(1197,15436791927),(1198,1139543212312354989),(1203,1085497268004839597),(1205,34458075442046894512341010),(1206,118208171557006),(1210,132506722082992),(1212,118211527385238),(1218,3514721),(1222,292181355580764792915323568154),(1227,2028448957264014187371642338213922),(1232,281775069852026698959501527200249382428697),(1236,10551947470165694996502),(1238,675620217716523094),(1247,139099966382240),(1254,87969252507694),(1257,96768768655499),(1261,8892393618396201476263),(1264,14430003350),(1265,932341340804694166),(1267,119853277724761),(1275,3416411),(1280,10604257310),(1281,1966209),(1282,1053944579064004651),(1284,139104395567264),(1291,594245071879327059109264850984),(1292,15503745190),(1300,981870487116439579),(1307,316948316837003108563388907534),(1309,104576031414278396255133725),(1317,1089998115900219527),(1323,4612231017210527285310),(1327,13872528070710057959509),(1330,1134993975368638494),(1333,16980091000),(1334,16242204843),(1337,131956899332262),(1344,8892398125847609213103),(1347,1067481767030907018),(1357,16175112368),(1359,132502963740844),(1360,1135002774212952110),(1363,16443654361),(1366,648571126053855247),(1371,3416427),(1388,3449191),(1389,1040449725315760270),(1391,72846488427326089379168412),(1401,1035925782508257414),(1438,86441664356061815668711446),(1441,1040449725517127830),(1451,1873567821649920062),(1463,38690090871215908245405758),(1485,11678351406),(1487,316948316837003108563388940310),(1494,130303940468896),(1505,132503701921952),(1508,118761685434451),(1510,589385676642052962122825025625747024388106),(1512,316948316947827721182359568416),(1525,15790989454375851376702),(1528,316948317648898574874971881534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1295201 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20e200eca4b01e5 0x4e009803f8126 0x29cc01080110032 0x24008801303b6) (w 0x2fc42228bc88023 0x16b426980db125e 0x3446088c71186 0x2408785eb02e6)) (q (w 0x37c55040138132 0x20ec00688ca8033 0x4e0d980130043 0x17b42b483590a59) (w 0xcec56f858d0052 0x2bcc352828c809b 0x10fc1ed859d04e2 0x3e42d68a57088a))) (q (q (w 0x2d5c03a871b146e 0x640068769118e 0x6b401080151542 0x4400481730026) (w 0x3e41494013832a 0x1342228887087e 0x1c6c2cc83db14ae 0x230c5ab85ad09a6)) (q (w 0x6400688c1118e 0x6bc01080151542 0x654009826d0362 0x4400485eb02e6) (w 0x6600681248027 0x440098bc3017a 0x4741ed80c08027 0x7cc3958bf10a7a)))) (q (q (q (w 0x2adc32e863309a6 0x11f40cd800316ae 0x16b4157803b099e 0x230446387b30006) (w 0x5cc0d688470042 0x21ba030c5ff001a 0x295c2e9879108a2 0x166c29e836f04e6)) (q (w 0x134c0f9871d0aae 0x1ff446388c30b5a 0x211c01088c110c6 0x2adc4958725001a) (w 0x542ff8b570e36 0x1a6104876880cf 0x109401d894f0362 0x211c3ea88c71156))) (q (q (w 0x5403385e9032a 0x340b9801100c2 0x312030c0130bfe 0x65c0bf80f90dea) (w 0x19e423811f00fe 0x1ecc03dc0270d51 0x1d3c328879100ce 0x340b980090faa)) (q (w 0x17fc0658011002a 0xfc00480610026 0x11145e480ac8027 0x17042d6892f16ae) (w 0x231c46188ab0486 0x36c006810f0042 0x28ec118888680c3 0x2fac5cf86d301f2))))) (q (q (q (q (w 0x28a412187b30b82 0x1f5446388c31156 0x17b40ca806105ca 0x4c06d800d0bd6) (w 0x52030c0090022 0xebc1874067820e 0x18a4361829d0d3e 0x8c409688870c42)) (q (w 0x3e407d80ff02fe 0x109403a8a37129e 0x22ac3b487910b82 0x218c3fe88c71186) (w 0x1840d881ad0faa 0xb94033801f001a 0x2421185eb0bda 0x654008801309ea))) (q (q (w 0x4402c801280c3 0x17fc00688bf0012 0x1ecc00182af02ca 0x340d788470042) (w 0xa6202cc0610bfe 0x47c423803b09b2 0x231c3d985c1055e 0x3442380210faa)) (q (w 0x16401dc0150bfe 0x75a02cc0610022 0x8ec11f866504aa 0x22ac09584d90c4e) (w 0x3ec07f820902fe 0x197451b86510cea 0x1d43fe88630e9e 0x1da400a87910b82)))) (q (q (q (w 0x6b442387d5118e 0x17fc00680590362 0x4400984f500c2 0x4fa01fc03f032a) (w 0xf2202cc5eb05ca 0x1c400e808700ca 0x6340c8805500b2 0xea00ec423021e)) (q (w 0x4c01f801d0032 0x3403d80110012 0x7c0498011007e 0x4c01f801d002a) (w 0xda009c0110012 0x23043d988c30b86 0x17fc00688470042 0x6600985e70bc6))) (q (q (w 0x1d3c32882090055 0x1f543b480150b86 0x6c40d688471182 0x179c2ff800d0032) (w 0x23240ca80110026 0x4c2f385ff001a 0x3400c88c8803b 0x1ec00985e70bfe)) (q (w 0x179c2ff800d003a 0x1a2200cc0110026 0x18843698b4307b6 0x49c49b82010d06) (w 0x22ac12181f3055e 0x211c01087b31186 0x17fc006810f035a 0x19442718068803b)))))) (q (q (q (q (q (w 0x24dc10086830c42 0x90c51481f3055e 0x1f543d988c31156 0x17fc00688470042) (w 0x75a015c01d032a 0x19544b586630002 0x13a438e40018372 0xa040f1800109ca)) (q (w 0xc34073823f042a 0xaa000c1f302a2 0x19cc000402b8bc6 0x192c327867d156e) (w 0x1da409780750412 0x211c3ea88c31156 0x7400a802b0362 0x13d42f18591032a))) (q (q (w 0x2042000c5ff001a 0x15401389ad052e 0x6340c880070272 0x822003c423021e) (w 0x19442718769021a 0x7cc10086830c42 0x90c51482af126e 0x1f543d988c31156)) (q (w 0x17fc00688470042 0x1c03d85e50bc6 0x17942ff800d0002 0x2400980190bce) (w 0x3f45e140018022 0x99c54d866d06c6 0x1d244118bd0800f 0x1f543f087e514ca)))) (q (q (q (w 0x208c3ad401382e6 0x1f043df82170e92 0x1d2200cc1730242 0x22ec2d686b51046) (w 0x760b988b9116e 0x90c00e80191451 0x3e437a858c8033 0x863ad8b9f0752)) (q (w 0x1c2f582670099 0x1e2c0228894804f 0xc1c44988870f5a 0x23ca015c74f0da6) (w 0x9c01588c30042 0x90c009801d0032 0x17b42f5817304ce 0x240008007002a))) (q (q (w 0xa9a009c1950022 0xa1c04280a5028a 0x924125815d03b2 0x79c00980170362) (w 0x1c1338a9b05a2 0x2421180110002 0x1c5e180bc800f 0x1e000822f0022)) (q (w 0x92c02d8541150d 0x25e41e989e30142 0x6bc37a858d12ea 0x1632009c267021e) (w 0x92c0d986f50166 0xa42a1821f0516 0x2a0413381e70026 0x1c13381e71536))))) (q (q (q (q (w 0x4e00880090002 0xbec1e983f10601 0x278437a858d12f2 0x15a42a1824b0516) (w 0x17bc0148967043e 0x6c454082671536 0x1c0f38a9b0026 0x4400082670012)) (q (w 0x1c5d680bc800f 0x4133822f03ce 0xd7c2d440078022 0x16344bc82fb07e6) (w 0xa2c14389e10dea 0xa44b385690a86 0x1c2f185e70e46 0x41338a9b0012))) (q (q (w 0x43c0be40078022 0x29b432f8811014a 0x2941fe88028027 0x4c0178035037e) (w 0x86c2c582d50166 0x19b400b81fb03fe 0x92450c824d13a6 0x99c54d800703b6)) (q (w 0x600480110002 0x9a455640078bc2 0x1aa446187d502a2 0x2633a8251108e) (w 0x1c7427f85b1012d 0x134c2e9845108b2 0x230c108890d0636 0x22f443187fd0f22)))) (q (q (q (w 0x231446388c11192 0x2d5c55b88470d52 0x5cc3a58ad9122e 0x17fc007800d0116) (w 0x176c00085dd000e 0xa4442340118002 0x2154428884d0f0a 0x23c46240138006)) (q (w 0x6b44ad80010192 0x6540d780131296 0x112c01c4015800e 0x11cc02182210b0e) (w 0x5e4df85310fee 0x440038001002a 0x177c00d401592b6 0x40ca80130362))) (q (q (w 0x26840354013800e 0x1fdc3548531126a 0xc6c08240198d4e 0x6e4ad80e90216) (w 0x33418d84a50edd 0x252c4ad874f130a 0x24d41dc8a16803b 0x147c2908a5f0b62)) (q (w 0x239447a88c50ee6 0x245c2058b6f003a 0x764a5895b0e96 0x23dc46484a50eed) (w 0x84400d81b1003a 0x19440ca894b0032 0x4c4ad874f130a 0x42ee8015000e))))))) (q (q (q (q (q (q (w 0x256c00b80010bb6 0x4e00880070002 0x11c06185df026d 0x21544268519108e) (w 0x1c0b980010006 0x134c2d780d8802b 0x109c2a48519124a 0x21b44cb40178b0e)) (q (w 0x7942d885af100e 0x2dbc497831b0a4a 0xec41dd80170422 0x18c499893506e2) (w 0x1d2c56c891709d6 0x121445c401782e6 0x1ddc0d887bf0bbe 0x6544648933094a))) (q (q (w 0x5a00cc74f130a 0x65400a80190846 0x56000801302e6 0x24bc52f85b110dd) (w 0xdc4021821116de 0xc49989350e4a 0x23d442888c50316 0x203c43a88f711ca)) (q (w 0x17740038173002a 0x42ed81950002 0x10c00180ba802b 0x26fc23985870442) (w 0x40088007002a 0xbf42698908802b 0x43c220879d0f32 0x3e41c484fc802f)))) (q (q (q (w 0x1e743cc8b3d09a6 0x6622280490efa 0xdb407c80770615 0xbf4011820f0882) (w 0x13f427f80730ea6 0x1e4c00c84d30362 0x5c3be879d0f32 0x65422284230a32)) (q (w 0x1944229844d08ae 0x2b645ab8ab70e9e 0x1e1448780030e96 0x17740b9801508ae) (w 0x5e00380010026 0x1f544d485df1155 0x110400cc0f9021e 0x194456c84fd05fa))) (q (q (w 0xc269874f0e96 0x2304461890d118e 0x542228017108e 0x4c2ee8173032a) (w 0xbaa00bc0070002 0x16e45e8871f0922 0xf6c1df844f08aa 0x10fc3bb87bf0f3e)) (q (w 0x111408781af035a 0x1c6c46d887d032a 0x1a14281401b96ae 0x11041ed82fd0b3e) (w 0x177c4f3401d887e 0x1f8c00e80f91352 0x194438d8ad90036 0xc3a78b570e96))))) (q (q (q (q (w 0x23c442a88c909a6 0x5cc00b88e911f6 0x4c2ee80070be2 0x65400a84450002) (w 0x14c2009c0010bb6 0x26fc4e6822108ae 0x17c400a89130026 0x460008011045e)) (q (w 0x19440ca8019009d 0x3c42380030e9e 0x23242e180110002 0x1c2ff800d1182) (w 0x5650486a88027 0x3400880010026 0x2a7a009c0070bfe 0x44009826712ba))) (q (q (w 0x1e40a840118002 0x4e0d780570ed2 0x1f5404087e7047d 0x221c32e86750026) (w 0xb9446380410b82 0x211c00181f31192 0x3842ed85ff001a 0x1c2ff800d001e)) (q (w 0x1e00080110bba 0xafc32e800905a9 0xc46386a90b82 0xcc2ed800d108e) (w 0x17fc006800f1192 0x42ee80070bc2 0x1c2ed8100800f 0x1e00080110bba)))) (q (q (q (w 0x174c23785970425 0x1743d98621024e 0x13bc28b81af035a 0x7cc007806f0a56) (w 0x22ac5f586d301c2 0x17043a589170bbe 0xc46485db118e 0x17842ff800d108e)) (q (w 0x260008011000e 0x1f541188237110d 0x10944a780190012 0x211c45588c90006) (w 0x176c17285df118e 0x17fc007800d0bba 0x400880070bc2 0x17fc0068015032a))) (q (q (w 0xe00380010bc2 0xa3407282f30469 0x2cc1cd83210212 0x28240a5802d0392) (w 0x286428a89d3049a 0xc13381db0cda 0x1bc17284ef0a56 0x442ee80070bb6)) (q (w 0x61c06a40018002 0x1e40d80008007 0x1a000c0310001 0x1b3418340078062) (w 0x3e1c0886a8013 0x4644386191125 0x4e35486190441 0x26018800902fd)))))) (q (q (q (q (q (w 0x5618f81dd0a29 0x11b200bc03102fd 0xc41c940198062 0x76018801e8037) (w 0x3200fc0310bfd 0xc4165400d8062 0x8e30c88fa8043 0x5e359894f002d)) (q (w 0x180c1f281271319 0x5e00b801a804f 0x62014c3cb0b15 0x79a00cc127090a) (w 0x1864006402b8ace 0xb635482211736 0xbe3ea8a010019 0x215445c8a050095))) (q (q (w 0xc600f800d0c32 0x98c00288110e29 0x181c000400583b6 0xb7c17083a68067) (w 0xde5018000806b 0x180201cc2fd034d 0xee22f8aa70936 0x12e201fc8110145)) (q (w 0x1e7c453804180ea 0x10444c40438eee 0x10c30c87910ed2 0xda401f83a705fa) (w 0x107c16c83171296 0x180c00e86010b7a 0x8b201fc2e50582 0x59c0058035122a)))) (q (q (q (w 0xf0c01d803f093a 0x159c015814b0abe 0xb0400085db005a 0x6b401781b1032a) (w 0x13bc2ef85dd003a 0xc4354400b80de 0x177c005825104d6 0xbc0d881950bba)) (q (w 0xb2005c01d035a 0x4a005c00b1412 0xd345e640139412 0xbf405a80270d92) (w 0xe9c44c894b01f2 0x14c4b680278326 0x1ff445e803d00a2 0x9a017c79110c6))) (q (q (w 0x8b402f805b15b6 0x1e444558769005e 0x218c46388c30f66 0xf442388bd0ffa) (w 0xe2013c1cb016e 0x2b6c1d388a71296 0x14c02f822c805f 0x22e40938485005e)) (q (w 0x186401188550f7e 0xcec03680b7004e 0x52c2ef80290786 0x9ac2b3802b057e) (w 0x2c009802d0396 0x177400085db0066 0x32005c037000e 0x7400588870022))))) (q (q (q (q (w 0x44000400b8066 0xb941a4824c801b 0xac2ee814b03b6 0x4336881b0bb6) (w 0x2c00682671536 0x1784003400b806e 0x20400b400b8016 0xccc500800d8d9e)) (q (w 0x52c1d482f3035e 0x159c30085bd05a6 0x181c00f802d05a2 0x22ac2f088470bb6) (w 0x18845018013032a 0x430c85dd1186 0x2c1c680070bbe 0x2cc00180a48023))) (q (q (w 0x9344e98129002a 0x159c0ed80050c02 0xb44001c14b12ba 0xb9400882670cda) (w 0x177400988bf10ca 0x176c2f08a030c32 0x2c1c68001000e 0x93405983d2800b)) (q (w 0x276c007855f0b16 0x4c005838d04ce 0x4501806f09de 0x1f52008c0070bfa) (w 0xf4c16181af001a 0x52c007855f0752 0x4400f86a905a6 0x1431085fd0bf6)))) (q (q (q (w 0x219442388ab1186 0x1784005838d1192 0x6542ee86070bbe 0x1c0008a030026) (w 0x1f8c0d687be800b 0x253c4fb82370032 0x360ca86b30d56 0x6c43f186cf0011)) (q (w 0x6c3bb84c3035e 0x18640ca86070042 0x6bc3f14009869e 0x340048081004a) (w 0x261a78619071a 0x4453580030cd9 0x21fc004801d04ce 0x186445c88f110aa))) (q (w 0x4c17284ef000a 0x181c50185dd00de 0x1c2ed85e10bbe 0x5838d0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h91 h92 h96 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1295201 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,Z2115,(R Z3229 u128 128)⟩,⟨⟨Z320,Z4102,Z320,Z320⟩,(R u18 Z1293 18),Z2331,Z3594⟩,⟨Z519,Z1752,(R Z2619 u55 55),Z3806⟩,⟨Z749,(R u98 Z1942 98),Z2897,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2166,Z3319⟩,⟨⟨Z346,Z4119,Z346,Z346⟩,Z1490,(R Z2377 u112 112),Z3654⟩,⟨Z622,Z1794,Z2656,Z3848⟩,⟨Z786,(R Z2006 u111 111),(R u125 Z2955 125),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4053,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1156,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨⟨Z405,(R Z4135 u112 112),Z405,Z405⟩,(R u96 Z1542 96),Z2448,Z3718⟩,⟨Z650,(R u98 Z1838 98),(R u125 Z2735 125),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),Z2034,(R u63 Z3019 63),Z3960⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,Z1211,Z2276,Z3498⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u98 (R u65 Z1692 65) 98),Z2539,Z3763⟩,⟨Z691,Z1893,Z2783,Z3905⟩,⟨(R Z966 u84 84),Z2070,(R u127 (R u125 Z3154 125) 127),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R u34 Z2134 34),(R u63 Z3242 63)⟩,⟨⟨Z331,Z4107,Z331,Z331⟩,(R u92 (R u91 Z1370 91) 92),Z2339,Z3606⟩,⟨(R u91 Z554 91),Z1765,Z2630,Z3823⟩,⟨Z761,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2180,Z3327⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,Z1500,(R u63 Z2385 63),Z3680⟩,⟨Z630,(R u34 Z1802 34),Z2673,Z3860⟩,⟨Z795,Z2011,(R Z2962 u123 123),Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),Z2230,Z3460⟩,⟨⟨(R u1 Z420 1),(R (R Z4139 u112 112) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u63 Z1569 63),Z2458,Z3724⟩,⟨Z654,Z1854,(R u125 Z2746 125),Z3882⟩,⟨(R u82 Z902 82),Z2044,(R u63 Z3030 63),Z3965⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,(R u96 Z1222 96),(R Z2297 u61 61),Z3517⟩,⟨⟨Z459,(R Z4156 u124 124),Z459,Z459⟩,(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z718,Z1903,Z2795,(R Z3909 u112 112)⟩,⟨(R u18 Z983 18),Z2083,(R u127 (R u125 Z3164 125) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4010,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,Z1455,Z2344,Z3633⟩,⟨(R u91 Z558 91),Z1777,(R Z2644 u123 123),Z3829⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1979 u55 55),Z2912,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1132,Z2193,Z3337⟩,⟨⟨Z382,Z4127,Z382,Z382⟩,Z1519,(R u63 Z2394 63),Z3686⟩,⟨Z637,(R u34 Z1815 34),Z2700,Z3864⟩,⟨(R u96 Z817 96),Z2019,Z2969,Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2239,Z3465⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 (R u92 Z1644 92) 96),Z2488,Z3738⟩,⟨Z659,Z1867,Z2756,Z3886⟩,⟨Z924,(R Z2058 u112 112),Z3092,Z3970⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1235,(R u125 Z2308 125),Z3539⟩,⟨⟨Z492,(R Z4160 u124 124),Z492,Z492⟩,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨Z722,(R u34 Z1916 34),Z2859,Z3913⟩,⟨Z1037,Z2091,Z3177,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4014 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1103 82),(R u98 Z2158 98),(R u63 Z3270 63)⟩,⟨⟨Z342,(R Z4115 u112 112),Z342,Z342⟩,(R Z1470 u61 61),Z2364,Z3641⟩,⟨(R Z590 u28 28),Z1789,Z2652,Z3833⟩,⟨Z779,Z1985,(R Z2933 u61 61),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4032 u124 124),Z159,Z159⟩,(R Z1152 u55 55),Z2205,Z3399⟩,⟨⟨Z400,(R Z4131 u124 124),Z400,Z400⟩,(R u96 Z1529 96),(R u63 Z2401 63),Z3703⟩,⟨Z645,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,Z2991,Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2243,Z3491⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u34 (R u1 Z1666 1) 34),Z2513,Z3759⟩,⟨Z670,Z1875,Z2767,Z3898⟩,⟨(R u91 Z960 91),(R Z2063 u112 112),(R Z3097 u28 28),Z3974⟩⟩,⟨⟨⟨Z310,Z4097,Z310,Z310⟩,(R Z1259 u27 27),(R u125 Z2321 125),Z3560⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u98 Z1742 98),Z2597,Z3799⟩,⟨Z735,(R u98 Z1932 98),(R Z2880 u55 55),Z3917⟩,⟨Z1044,Z2102,(R Z3201 u61 61),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4003,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1059,Z2117,(R u63 Z3233 63)⟩,⟨⟨Z328,Z4103,Z328,Z328⟩,(R u18 Z1297 18),Z2332,Z3595⟩,⟨Z521,Z1754,(R Z2620 u55 55),Z3809⟩,⟨Z751,(R u98 Z1943 98),Z2901,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4021,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),Z2170,Z3321⟩,⟨⟨Z347,Z4120,Z347,Z347⟩,(R u125 Z1491 125),(R Z2378 u112 112),Z3661⟩,⟨Z626,Z1795,Z2664,Z3854⟩,⟨Z788,(R (R Z2008 u111 111) u119 119),(R u125 Z2956 125),Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,(R (R Z2222 u111 111) u123 123),Z3446⟩,⟨⟨Z406,(R Z4136 u112 112),Z406,Z406⟩,Z1546,Z2449,Z3719⟩,⟨Z651,(R u98 Z1839 98),Z2736,Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),Z2040,(R u63 Z3023 63),Z3961⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4085 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1212,Z2281,Z3500⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u98 (R u65 Z1694 65) 98),Z2541,Z3764⟩,⟨Z694,Z1894,Z2788,Z3906⟩,⟨(R u18 Z971 18),Z2074,(R u127 (R u125 Z3161 125) 127),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1070,(R u34 Z2137 34),(R u63 Z3243 63)⟩,⟨⟨Z332,Z4108,Z332,Z332⟩,(R u92 (R u91 Z1375 91) 92),Z2341,Z3613⟩,⟨(R u91 Z555 91),Z1768,Z2636,Z3826⟩,⟨(R Z771 u95 95),Z1955,(R (R Z2909 u119 119) u128 128),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4025 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2183,Z3328⟩,⟨⟨Z363,(R Z4124 u112 112),Z363,Z363⟩,Z1507,(R u63 Z2388 63),Z3682⟩,⟨Z632,(R u34 Z1803 34),Z2679,Z3861⟩,⟨Z805,Z2013,Z2965,Z3948⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4058,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),Z2233,Z3462⟩,⟨⟨(R u1 Z421 1),(R Z4140 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u63 Z1573 63),Z2459,Z3733⟩,⟨Z656,Z1855,(R Z2749 u119 119),Z3883⟩,⟨(R u82 Z912 82),Z2047,(R u63 Z3035 63),Z3967⟩⟩,⟨⟨⟨Z293,Z4090,Z293,Z293⟩,(R u96 Z1223 96),(R Z2299 u61 61),Z3521⟩,⟨⟨Z460,Z4157,Z460,Z460⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z719,(R u34 Z1906 34),Z2799,Z3910⟩,⟨Z1023,Z2086,(R u127 (R u125 Z3165 125) 127),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R u98 Z2152 98),(R u63 Z3266 63)⟩,⟨⟨Z336,(R Z4112 u124 124),Z336,Z336⟩,Z1458,Z2345,Z3635⟩,⟨(R Z560 u76 76),Z1778,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1982 u55 55),Z2920,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1140,Z2195,Z3339⟩,⟨⟨Z388,Z4128,Z388,Z388⟩,Z1520,(R u63 Z2396 63),Z3688⟩,⟨Z638,Z1824,Z2706,Z3866⟩,⟨(R (R Z825 u76 76) u112 112),Z2020,Z2972,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1186,Z2240,Z3467⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u92 Z1649 92) 96),Z2499,Z3739⟩,⟨Z660,Z1868,Z2757,(R Z3895 u76 76)⟩,⟨Z936,(R Z2059 u112 112),(R Z3093 u28 28),Z3971⟩⟩,⟨⟨⟨Z307,Z4094,Z307,Z307⟩,Z1242,Z2311,Z3540⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z4161,(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨Z723,(R u34 Z1918 34),Z2871,Z3914⟩,⟨Z1038,Z2093,(R Z3198 u61 61),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4015,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R u98 Z2160 98),(R u63 Z3272 63)⟩,⟨⟨Z343,Z4116,Z343,Z343⟩,(R Z1471 u61 61),Z2374,Z3642⟩,⟨(R Z591 u28 28),Z1790,Z2653,Z3835⟩,⟨Z781,Z1991,(R Z2934 u61 61),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4033,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,(R Z1153 u55 55),Z2211,Z3434⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u96 Z1530 96),(R u63 Z2402 63),Z3704⟩,⟨Z646,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,(R (R Z3013 u90 90) u124 124),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1198,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3493⟩,⟨⟨(R u65 Z443 65),(R Z4149 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u34 (R u1 Z1668 1) 34),Z2525,Z3760⟩,⟨Z671,Z1880,Z2768,Z3899⟩,⟨(R u91 Z961 91),Z2064,(R u127 (R u125 Z3151 125) 127),Z3975⟩⟩,⟨⟨⟨Z314,Z4098,Z314,Z314⟩,(R u91 Z1273 91),(R Z2324 u111 111),Z3589⟩,⟨⟨Z513,(R Z4165 u124 124),Z513,Z513⟩,(R u98 (R Z1745 u66 66) 98),Z2598,Z3801⟩,⟨Z746,(R u98 Z1936 98),(R Z2881 u55 55),(R Z3918 u76 76)⟩,⟨Z1051,Z2103,(R u125 Z3209 125),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,(R u18 Z1308 18),Z2333,Z3596⟩,⟨(R u91 Z550 91),Z1763,Z2623,Z3813⟩,⟨Z752,(R u98 Z1944 98),Z2904,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2173,Z3323⟩,⟨⟨Z348,Z4121,Z348,Z348⟩,(R u125 Z1492 125),(R Z2379 u112 112),Z3665⟩,⟨Z627,Z1796,Z2665,Z3858⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),(R u125 Z2957 125),Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,Z2223,Z3456⟩,⟨⟨(R u1 Z408 1),(R Z4137 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1551 u90 90),Z2456,Z3721⟩,⟨Z652,(R u98 Z1840 98),(R u125 Z2743 125),Z3880⟩,⟨(R u18 Z890 18),Z2041,(R u63 Z3024 63),Z3962⟩⟩,⟨⟨⟨Z276,(R Z4086 u112 112),Z276,Z276⟩,(R u96 Z1216 96),Z2283,Z3505⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨Z695,Z1900,Z2793,Z3907⟩,⟨(R u18 Z973 18),Z2076,(R u127 (R u125 Z3162 125) 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2342,Z3620⟩,⟨Z556,Z1769,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨(R (R Z773 u95 95) u111 111),Z1958,(R (R Z2910 u119 119) u128 128),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,Z2186,Z3333⟩,⟨⟨Z377,Z4125,Z377,Z377⟩,Z1509,(R u63 Z2390 63),Z3683⟩,⟨Z633,(R u34 Z1810 34),(R (R Z2697 u84 84) u124 124),Z3862⟩,⟨(R u96 Z806 96),Z2016,Z2966,Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4059,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2235,Z3463⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1574 u27 27) u32 32),Z2460,Z3735⟩,⟨Z657,Z1860,Z2753,Z3884⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2053,Z3073,Z3968⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4091,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1228 96),(R Z2300 u61 61),Z3536⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,(R u98 Z1730 98),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨Z720,(R u34 Z1910 34),Z2800,Z3911⟩,⟨Z1025,Z2088,(R u127 (R u125 Z3166 125) 127),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1087 18),(R u98 Z2154 98),(R u63 Z3267 63)⟩,⟨⟨Z340,Z4113,Z340,Z340⟩,Z1464,Z2349,Z3637⟩,⟨Z587,Z1780,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z777,(R Z1983 u55 55),Z2921,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z146,Z4030,Z146,Z146⟩,Z1141,Z2198,Z3341⟩,⟨⟨Z389,Z4129,Z389,Z389⟩,(R Z1521 u32 32),(R u63 Z2398 63),Z3690⟩,⟨Z639,(R u98 Z1826 98),Z2710,Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z2977,Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4063 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1188,Z2241,Z3488⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2511,Z3756⟩,⟨Z663,Z1872,Z2761,Z3896⟩,⟨(R Z938 u27 27),(R Z2061 u112 112),(R Z3094 u28 28),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z308,Z4095,Z308,Z308⟩,Z1254,(R u125 Z2319 125),Z3543⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z4162,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,(R u98 Z1737 98),Z2594,Z3792⟩,⟨Z724,(R u34 Z1922 34),Z2872,Z3915⟩,⟨Z1039,Z2094,(R Z3199 u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R u98 Z2161 98),Z3317⟩,⟨⟨Z344,Z4117,Z344,Z344⟩,(R Z1473 u61 61),Z2375,Z3644⟩,⟨Z618,Z1791,Z2654,Z3837⟩,⟨Z782,Z1997,(R Z2935 u61 61),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,(R Z1154 u55 55),(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨⟨Z403,(R Z4133 u112 112),Z403,Z403⟩,(R u96 Z1540 96),Z2440,Z3706⟩,⟨Z647,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R u82 (R u65 Z859 65) 82),Z2029,(R (R Z3015 u90 90) u124 124),Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1201,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3495⟩,⟨⟨(R u65 Z446 65),(R Z4150 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u34 (R u1 Z1669 1) 34),Z2537,Z3761⟩,⟨Z677,Z1882,Z2779,Z3900⟩,⟨Z962,Z2065,(R u127 (R u125 Z3152 125) 127),Z3976⟩⟩,⟨⟨⟨Z317,(R Z4099 u124 124),Z317,Z317⟩,(R u91 Z1277 91),Z2329,Z3591⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,Z1746,(R Z2615 u55 55),Z3803⟩,⟨Z747,(R u98 Z1937 98),(R Z2883 u55 55),(R Z3919 u76 76)⟩,⟨Z1052,Z2106,(R u125 Z3211 125),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u34 Z2125 34),(R u63 Z3236 63)⟩,⟨⟨Z330,(R Z4105 u112 112),Z330,Z330⟩,(R u92 (R u91 Z1369 91) 92),Z2338,Z3602⟩,⟨Z551,Z1764,Z2624,Z3817⟩,⟨Z755,(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z2174,Z3325⟩,⟨⟨Z349,(R Z4122 u124 124),Z349,Z349⟩,(R Z1494 u95 95),(R Z2381 u112 112),Z3670⟩,⟨Z628,Z1799,Z2670,Z3859⟩,⟨Z792,(R (R Z2010 u111 111) u119 119),Z2958,Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4056 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2229,Z3458⟩,⟨⟨(R u1 Z417 1),(R Z4138 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u63 Z1568 63),Z2457,Z3722⟩,⟨Z653,Z1852,(R u125 Z2744 125),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,(R u63 Z3029 63),Z3963⟩⟩,⟨⟨⟨Z281,Z4088,Z281,Z281⟩,(R u96 Z1217 96),Z2285,Z3506⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z712,Z1901,Z2794,Z3908⟩,⟨(R u18 Z974 18),Z2077,(R u127 (R u125 Z3163 125) 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1075,(R u98 Z2148 98),(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,Z1447,Z2343,Z3632⟩,⟨(R u91 Z557 91),Z1770,(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨(R (R Z774 u95 95) u111 111),Z1959,(R Z2911 u128 128),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2191,Z3335⟩,⟨⟨Z381,Z4126,Z381,Z381⟩,Z1510,(R u63 Z2392 63),Z3684⟩,⟨Z634,(R u34 Z1811 34),(R (R Z2699 u84 84) u124 124),Z3863⟩,⟨(R u96 Z811 96),Z2018,Z2968,Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1181 u95 95) u119 119),Z2236,Z3464⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 (R u92 Z1643 92) 96),Z2461,Z3737⟩,⟨Z658,Z1866,Z2755,Z3885⟩,⟨Z917,Z2056,Z3074,Z3969⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4092,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1231 u84 84),(R Z2302 u61 61),Z3538⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u98 Z1731 98),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨Z721,(R u34 Z1911 34),Z2804,Z3912⟩,⟨Z1032,Z2089,(R u125 Z3175 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4013 u124 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1095 18),(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨⟨Z341,Z4114,Z341,Z341⟩,(R Z1469 u61 61),Z2362,Z3639⟩,⟨(R Z588 u28 28),Z1781,Z2647,Z3832⟩,⟨Z778,(R Z1984 u55 55),Z2922,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,(R Z1151 u55 55),Z2200,Z3375⟩,⟨⟨Z399,Z4130,Z399,Z399⟩,(R u96 Z1528 96),(R u63 Z2399 63),Z3697⟩,⟨Z643,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,Z2978,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4064,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1189,Z2242,Z3489⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u34 (R u1 Z1663 1) 34),Z2512,Z3758⟩,⟨Z669,Z1874,Z2762,Z3897⟩,⟨(R Z941 u27 27),(R Z2062 u112 112),(R Z3096 u28 28),Z3973⟩⟩,⟨⟨⟨Z309,Z4096,Z309,Z309⟩,(R Z1256 u27 27),Z2320,Z3553⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z4163 u124 124),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,(R u98 Z1739 98),Z2596,Z3794⟩,⟨Z725,(R u34 Z1924 34),Z2878,(R Z3916 u124 124)⟩,⟨Z1043,Z2100,(R Z3200 u61 61),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4018,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R u98 Z2163 98),Z3318⟩,⟨⟨Z345,Z4118,Z345,Z345⟩,(R u125 Z1482 125),(R Z2376 u112 112),Z3651⟩,⟨Z621,Z1792,Z2655,Z3847⟩,⟨Z784,(R (R Z2005 u111 111) u119 119),(R Z2938 u61 61),(R (R Z3938 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4052,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1155 u55 55),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨⟨Z404,(R Z4134 u112 112),Z404,Z404⟩,(R u96 Z1541 96),Z2446,Z3716⟩,⟨Z648,(R u98 Z1837 98),(R u125 Z2734 125),Z3877⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R (R Z3017 u90 90) u124 124),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1210 96),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3496⟩,⟨⟨(R u65 Z447 65),Z4151,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u98 (R u65 Z1689 65) 98),Z2538,Z3762⟩,⟨Z678,Z1892,Z2781,Z3902⟩,⟨(R u91 Z963 91),Z2067,(R u127 (R u125 Z3153 125) 127),Z3977⟩⟩,⟨⟨⟨Z319,(R Z4100 u124 124),Z319,Z319⟩,(R Z1286 u90 90),Z2330,Z3593⟩,⟨⟨Z517,(R Z4167 u124 124),Z517,Z517⟩,Z1751,(R Z2616 u55 55),Z3805⟩,⟨Z748,(R u98 Z1938 98),(R Z2884 u55 55),(R Z3920 u76 76)⟩,⟨Z1053,Z2114,(R u125 Z3212 125),(R Z4000 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
