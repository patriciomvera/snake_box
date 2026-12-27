import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155659) (lf 15637749927) (lf 6241755211) (lf 1085497268139327664)) (node (lf 113809185431687) (lf 35737416622097) (lf 120410819158163) (lf 3326211)) (node (lf 101715094462601) (lf 4362543157) (lf 53332555702301) (lf 117657945423896)) (node (lf 35736342749213) (lf 576496490189815840) (lf 13282160193960348811304) (lf 128656685744206))) (node (node (lf 13355901063) (lf 102815948431499) (lf 61028197556295) (lf 134156727763122)) (node (lf 97317584773263) (lf 106114751766673) (lf 14832804051) (lf 3277117)) (node (lf 50031738740763) (lf 136902151184553) (lf 6510338079) (lf 128653330300956)) (node (lf 53330676293657) (lf 56630687948871) (lf 58830516477995) (lf 1785946))) (node (node (lf 5033517067) (lf 12684992683) (lf 53331750412305) (lf 576527280542384216)) (node (lf 12013756563) (lf 11289920815357093109778) (lf 14430027926) (lf 3211625)) (node (lf 8043618172539944263818) (lf 12550758555) (lf 15101198496) (lf 105564793733166)) (node (lf 123708011454621) (lf 1035945575462789254) (lf 132507057873101) (lf 1982578))) (node (node (lf 112710479093899) (lf 97318524510375) (lf 123709085524113) (lf 1056891)) (node (lf 87421443301523) (lf 7852236853) (lf 4501428942933745877018) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 495453140528414790) (lf 131953878499386)) (node (lf 10847144907794660253702) (lf 120410416455883) (lf 1974385) (lf 10847144907794660253702)))) (node (node (node (lf 1204363) (lf 12416524425) (lf 5436448781) (lf 67627683438643)) (node (lf 113811198697611) (lf 35737416572945) (lf 133605092909203) (lf 3195173)) (node (lf 6789122479188201341064) (lf 4362543129) (lf 121510733455517) (lf 128653061865496)) (node (lf 53328528793625) (lf 12953526433) (lf 132506789404873) (lf 1687630))) (node (node (lf 84122371432583) (lf 129204361715851) (lf 4058707078016750108686) (lf 1675403390463148084)) (node (lf 7674638256168252850316) (lf 132504104607913) (lf 14832803989) (lf 3227973)) (node (lf 102814874558611) (lf 1116998273120764072) (lf 6376054863) (lf 95668115193886)) (node (lf 88521357631633) (lf 127007486189767) (lf 130307900334251) (lf 133055940280416))) (node (node (lf 13624254603) (lf 15906250925) (lf 132505178595533) (lf 136905641238713)) (node (lf 86321931657363) (lf 133603213598867) (lf 66526963769431) (lf 3342701)) (node (lf 3394471143134332141588) (lf 35738222026797) (lf 194620672491619) (lf 123156980039726)) (node (lf 123708011454609) (lf 7047094345) (lf 130307833036972) (lf 123708011454609))) (node (node (lf 918828892453707914) (lf 11879702671) (lf 8855378520966094717072) (lf 1007711)) (node (lf 118207768879239) (lf 16443154611) (lf 121510733439131) (lf 119856431841296)) (node (lf 88521357615255) (lf 1581231) (lf 128108608643271) (lf 117660629778496)) (node (lf 127005338427527) (lf 120410282221707) (lf 4722875450107926216752) (lf 127005338427527)))) (node (node (node (lf 2582715319200744800263) (lf 1400875) (lf 13758980237) (lf 549502933931802674)) (node (lf 113811198828687) (lf 106114751783085) (lf 1089990970819895442) (lf 3326245)) (node (lf 828750302635278472) (lf 8120639513) (lf 1008927827197329612) (lf 86871887822876)) (node (lf 18143888220177) (lf 178126521466952) (lf 136905372803273) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 1053937981860438154) (lf 114363102478534) (lf 134706483601589)) (node (lf 5570224147) (lf 8855301943827497320616) (lf 423386749323591750) (lf 3162443)) (node (lf 120409073885339) (lf 67623924949035) (lf 4722803383716721393696) (lf 117658348077086)) (node (lf 106113677910161) (lf 127007083520135) (lf 129758144512170) (lf 131956831289446))) (node (node (lf 11476885643) (lf 8707709976289488486540) (lf 114912858284177) (lf 136905574121656)) (node (lf 954862087519248530) (lf 1089973376486105234) (lf 53332287332377) (lf 3342709)) (node (lf 86322065875085) (lf 35738221977629) (lf 15705358563) (lf 1425454)) (node (lf 1417385) (lf 13490512009) (lf 7584211023) (lf 1417385))) (node (node (lf 43432789811215) (lf 792729753094504590) (lf 1728595) (lf 8658034785)) (node (lf 963857191877664914) (lf 16443220149) (lf 120960977617050) (lf 131951059927056)) (node (lf 10805829775) (lf 1433759) (lf 127558852821158) (lf 128655746220096)) (node (lf 1384489) (lf 129206509461643) (lf 132507057856689) (lf 1384489)))) (node (node (node (lf 10134610055) (lf 58827831894059) (lf 14832738445) (lf 134706483585203)) (node (lf 7600842271574581174406) (lf 132503030849705) (lf 7852433491) (lf 3244331)) (node (lf 50029859676187) (lf 106115288703129) (lf 1008927826794610844) (lf 117658213859356)) (node (lf 53328528777233) (lf 14228750536) (lf 1117020816129196200) (lf 126458467762266))) (node (node (lf 900812294652502150) (lf 7315234859) (lf 1712209) (lf 136355885252788)) (node (lf 14161191059) (lf 3959857203) (lf 118211661586583) (lf 3318163)) (node (lf 120409073868947) (lf 549471593488007194) (lf 15101296848) (lf 128653464518686)) (node (lf 106113677893785) (lf 127008023044231) (lf 129207784521898) (lf 136355146301546))) (node (node (lf 15944059559947) (lf 495422350444281894) (lf 132506252353741) (lf 8255332411)) (node (lf 5838675991) (lf 7852171315) (lf 1794139) (lf 83572547584016)) (node (lf 121508719730829) (lf 106115557187741) (lf 61029942616103) (lf 119859250413626)) (node (lf 1368103) (lf 1044949476249747592) (lf 7449960495) (lf 1368103))) (node (node (lf 43433863667727) (lf 62125695688749) (lf 120410953392339) (lf 8657838145)) (node (lf 1253401) (lf 3758506006) (lf 53332555817045) (lf 86871619387416)) (node (lf 720663361889681550) (lf 292766964886405152) (lf 1908841) (lf 117661569302606)) (node (lf 7046897705) (lf 1053955576194228362) (lf 132506990739632) (lf 7046897705))))) (node (node (node (node (lf 141838208024582) (lf 12416589993) (lf 7315497035) (lf 1990771)) (node (lf 113810124972175) (lf 62126769446959) (lf 133604958691475) (lf 3350935)) (node (lf 101715631349909) (lf 3825639449) (lf 123709890978005) (lf 119856968712216)) (node (lf 53328528793629) (lf 12953559225) (lf 13282196222757367775272) (lf 131955220676686))) (node (node (lf 13356032135) (lf 129205167038635) (lf 4058707078566841499718) (lf 133605831098546)) (node (lf 6493974569610265067656) (lf 132504104607917) (lf 16443416787) (lf 3350935)) (node (lf 87421711769747) (lf 136902151184537) (lf 6376087639) (lf 131951865233436)) (node (lf 53330676293649) (lf 47834057990151) (lf 4501501009324950700074) (lf 126458870415456))) (node (node (lf 2730307288387953983499) (lf 15906218155) (lf 62127843434513) (lf 576527280542384184)) (node (lf 14161240211) (lf 102816485367955) (lf 118211594469526) (lf 3309929)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 123709823778976) (lf 113261375242286)) (node (lf 106113677861009) (lf 5436416071) (lf 132507057873069) (lf 2031736))) (node (node (lf 95118293082253) (lf 11879702699) (lf 132505178546321) (lf 1056879)) (node (lf 118207768879251) (lf 12416622771) (lf 4501428942933745811482) (lf 105562780467216)) (node (lf 8117414155484147122316) (lf 864795044787683500) (lf 495453140528414758) (lf 136351925076026)) (node (lf 96218610196615) (lf 129206509478091) (lf 62129856716849) (lf 96218610196615)))) (node (node (node (lf 9799024774) (lf 15637881001) (lf 14027432139) (lf 63228563054643)) (node (lf 96217938911367) (lf 62126769446953) (lf 133605361344659) (lf 3227941)) (node (lf 720660063086346376) (lf 8120705081) (lf 121510733389981) (lf 131951596797976)) (node (lf 35736342749201) (lf 12953460897) (lf 132506789404841) (lf 119861129461846))) (node (node (lf 92919001325703) (lf 129205167022219) (lf 114912858300615) (lf 1675405039931916340)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 16443416725) (lf 3293509)) (node (lf 120407060603027) (lf 1531963) (lf 6376054815) (lf 102265185058846)) (node (lf 123705863954589) (lf 113812943986823) (lf 130307900137643) (lf 136354475212896))) (node (node (lf 10403045515) (lf 12684992653) (lf 114912858316945) (lf 16712106216)) (node (lf 99516339658901) (lf 102266662445202) (lf 53332287348761) (lf 3285391)) (node (lf 3394471143134332141580) (lf 35738222026781) (lf 194621209362531) (lf 126455514972206)) (node (lf 7084274890716363292816) (lf 7047159881) (lf 131957301805228) (lf 7084274890716363292816))) (node (node (lf 918828892453732493) (lf 11745452199) (lf 8855446076609906966672) (lf 909407)) (node (lf 118208171532435) (lf 12416622741) (lf 120410684874907) (lf 123154966773776)) (node (lf 10805829787) (lf 1581215) (lf 128108608413863) (lf 119859653066816)) (node (lf 95668787273862) (lf 129206375243915) (lf 4722875450107926020144) (lf 95668787273862)))) (node (node (node (lf 10134560903) (lf 32438747504683) (lf 14832771277) (lf 549502383035138098)) (node (lf 6420178585566483398790) (lf 97318524526737) (lf 1089990970954113170) (lf 3162407)) (node (lf 828750302635262088) (lf 66524816023605) (lf 1008927827197329564) (lf 102265050841116)) (node (lf 35736342732825) (lf 1679561) (lf 136905372803241) (lf 136353804124246))) (node (node (lf 110512261243017) (lf 1053944578930204810) (lf 114363102478478) (lf 136905641074869)) (node (lf 5570453523) (lf 8855234388183685070992) (lf 423386749323591702) (lf 3244363)) (node (lf 120407194820755) (lf 549472143847866410) (lf 4722803383716721328160) (lf 119857371365406)) (node (lf 123705863954577) (lf 127008023109831) (lf 1062978719843958954) (lf 136354877866086))) (node (node (lf 13624369291) (lf 1433647) (lf 132506252353743) (lf 16712007864)) (node (lf 1237015) (lf 133053390676114) (lf 66526963769417) (lf 3252619)) (node (lf 121508719763613) (lf 35738221912093) (lf 16242229475) (lf 105565599039546)) (node (lf 1482921) (lf 15638077641) (lf 7584210991) (lf 1482921))) (node (node (lf 43433863553039) (lf 1450033) (lf 63227757764691) (lf 8658034753)) (node (lf 963853893275631750) (lf 16443154581) (lf 120960977551514) (lf 136349106503696)) (node (lf 10671579287) (lf 105565599940766) (lf 1044962122311188646) (lf 131954281152576)) (node (lf 3288670247) (lf 129207314768011) (lf 132507057660081) (lf 3288670247)))) (node (node (node (lf 11208351879) (lf 10994736874783114616842) (lf 1695823) (lf 133605898215603)) (node (lf 1187857) (lf 106114751783057) (lf 6241853525) (lf 3211569)) (node (lf 50031738724379) (lf 136902151184565) (lf 6510338139) (lf 119857237147676)) (node (lf 53330676293661) (lf 1630279) (lf 1117024664621220008) (lf 128657491050586))) (node (node (lf 1138699) (lf 4094042157) (lf 53331750412365) (lf 2039929)) (node (lf 10403111059) (lf 7717953587) (lf 14430126278) (lf 3162467)) (node (lf 120409073868939) (lf 12685107371) (lf 123709823778976) (lf 131951999451166)) (node (lf 123705863938201) (lf 1035945575865450695) (lf 1941613) (lf 1917034))) (node (node (lf 86321394720907) (lf 495422350444281870) (lf 123709085556881) (lf 8255266907)) (node (lf 2080563219) (lf 4094107701) (lf 67626206978123) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 57731273252903) (lf 123157785346106)) (node (lf 3154452519) (lf 1663051) (lf 7449927759) (lf 3154452519))) (node (node (lf 87420906365067) (lf 35737416622121) (lf 133605092925651) (lf 3162371)) (node (lf 84122774184073) (lf 3758407702) (lf 53332555817037) (lf 102264782405656)) (node (lf 1318945) (lf 576496490458316848) (lf 66528037642343) (lf 119860592590926)) (node (lf 11879653543) (lf 1053962173263995018) (lf 1085497268139327664) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 6241787981) (lf 67627817787443)) (node (lf 113811198713999) (lf 62125695688721) (lf 133605361377491) (lf 3178785)) (node (lf 101715094446217) (lf 8120639541) (lf 123709890977997) (lf 123155503644696)) (node (lf 18144022437905) (lf 12953559201) (lf 13282196226605859799080) (lf 133054732320846))) (node (node (lf 7305658333200028598407) (lf 129204227498123) (lf 4058707078566841499662) (lf 2007157)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 14295916693) (lf 3178821)) (node (lf 87421711769739) (lf 136901614182553) (lf 6376087631) (lf 136349911810076)) (node (lf 87046201075363972785569808) (lf 12027736550504451858438) (lf 4501501008774590709802) (lf 128657893703776))) (node (node (lf 9597722763) (lf 12685025453) (lf 62128917192721) (lf 576527280542253112)) (node (lf 14161436819) (lf 133603213615283) (lf 53332287348821) (lf 3342697)) (node (lf 8043618172539877081226) (lf 1548349) (lf 1859683) (lf 117659421818926)) (node (lf 123705863905425) (lf 7047028807) (lf 130307900154029) (lf 123705863905425))) (node (node (lf 112710479126669) (lf 97318524510351) (lf 132506252353681) (lf 1056863)) (node (lf 87421443301511) (lf 12685058227) (lf 4501428942383386017818) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 495453140528185382) (lf 1523770)) (node (lf 127005338443943) (lf 113813212455051) (lf 70926084186161) (lf 127005338443943)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 14832738507) (lf 549502933931933778)) (node (lf 113810124955783) (lf 62126769446929) (lf 981902380739747986) (lf 3260709)) (node (lf 828750302635278484) (lf 3825541145) (lf 123709890928797) (lf 136349643374616)) (node (lf 53328528793617) (lf 869298094524989600) (lf 136904835915977) (lf 123159664394326))) (node (node (lf 110511187370119) (lf 837765199746654346) (lf 114912858267791) (lf 136905641320661)) (node (lf 7674638256168252833928) (lf 132504104607889) (lf 1098999269653364884) (lf 3342661)) (node (lf 102814874558603) (lf 33539064487963) (lf 6375989279) (lf 105563719991326)) (node (lf 88521357598865) (lf 127008023060679) (lf 129207851638955) (lf 1835104))) (node (node (lf 11476787339) (lf 15906349229) (lf 123709085573321) (lf 136905574121656)) (node (lf 117108525703317) (lf 133053390684339) (lf 66526426882121) (lf 3277173)) (node (lf 88521223397525) (lf 33539064504349) (lf 194621209395299) (lf 128654538260526)) (node (lf 8265006124671624741008) (lf 14027399367) (lf 7584211051) (lf 8265006124671624741008))) (node (node (lf 1171471) (lf 11745452175) (lf 8855446076609906933904) (lf 70376932360286)) (node (lf 118208171532423) (lf 16443187381) (lf 120960977617098) (lf 126453501706256)) (node (lf 88521357582479) (lf 1532079) (lf 127008828350631) (lf 123158187999296)) (node (lf 126455112851590) (lf 129207314800843) (lf 4722875450107657584688) (lf 126455112851590)))) (node (node (node (lf 11208302727) (lf 58827026571307) (lf 15906513101) (lf 134706483716307)) (node (lf 7600770206283894702214) (lf 132503030849709) (lf 5973385299) (lf 3211559)) (node (lf 1269787) (lf 66524816023593) (lf 1008927827197264028) (lf 105563585773596)) (node (lf 53328528777241) (lf 1745097) (lf 132506789159081) (lf 1753174))) (node (node (lf 756688309946753158) (lf 3288703019) (lf 114363102445710) (lf 136355885498580)) (node (lf 10403094675) (lf 8855301943827363070096) (lf 423386749323493398) (lf 3277139)) (node (lf 120407194820747) (lf 549472143847866394) (lf 4722803383716452892704) (lf 123155906297886)) (node (lf 123708011454623) (lf 118211393151111) (lf 129758144315562) (lf 1884262))) (node (node (lf 13624500363) (lf 61026184060967) (lf 123709085573265) (lf 8255332459)) (node (lf 2080579607) (lf 1482805) (lf 53332287234073) (lf 3187075)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 16242262243) (lf 113262180548666)) (node (lf 1482925) (lf 14027399305) (lf 7449960551) (lf 1482925))) (node (node (lf 25840603750411) (lf 35737416622125) (lf 63228026216531) (lf 8657969249)) (node (lf 963857191877664902) (lf 9002857885867424759956) (lf 120410617757850) (lf 1179664)) (node (lf 10671579279) (lf 1581121) (lf 127558852591782) (lf 136352327729216)) (node (lf 3825606697) (lf 1053962173398221003) (lf 132506789224625) (lf 3825606697)))) (node (node (node (lf 13355835527) (lf 10994736881380184383498) (lf 44535523139655) (lf 134156727894226)) (node (lf 79724190736521) (lf 132504104607919) (lf 7852466261) (lf 3162419)) (node (lf 32437673615379) (lf 136901614280857) (lf 6510338135) (lf 123155772080156)) (node (lf 35736342700049) (lf 47834058006599) (lf 1925227) (lf 131956025983066))) (node (node (lf 2885804043) (lf 3288702989) (lf 53331750412361) (lf 66528305946681)) (node (lf 12013723795) (lf 3959840787) (lf 118211594469526) (lf 3309923)) (node (lf 6862900449933387776138) (lf 12550824107) (lf 15101296800) (lf 136350046027806)) (node (lf 106113677893777) (lf 963883583378350214) (lf 1639370194860736556) (lf 136355548954736))) (node (node (lf 112709673787531) (lf 495422350444249102) (lf 132505178579089) (lf 8255266875)) (node (lf 2080563207) (lf 3825639445) (lf 4501428942933745877066) (lf 86871082516496)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 61029808365639) (lf 126456320278586)) (node (lf 3154436103) (lf 58829979639883) (lf 7449927727) (lf 3154436103))) (node (node (lf 113809185431691) (lf 26941189333009) (lf 118211795902611) (lf 3187075)) (node (lf 101715094462613) (lf 3355754518) (lf 53332555816989) (lf 105563317338136)) (node (lf 18144022470681) (lf 576496490458316832) (lf 66527500755017) (lf 123159127523406)) (node (lf 12416524455) (lf 1679437) (lf 132506990543024) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 7315529805) (lf 64329148424243)) (node (lf 113810124955787) (lf 35737416605713) (lf 120410953375891) (lf 3178789)) (node (lf 101715631349897) (lf 4362543145) (lf 123709890977949) (lf 126454038577176)) (node (lf 35736342749209) (lf 12953526449) (lf 136905372803303) (lf 136353267253326))) (node (node (lf 13745036271623) (lf 129205167055019) (lf 4058707078566841466894) (lf 66528306159669)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 16443482325) (lf 3195205)) (node (lf 120407194837147) (lf 864792845361676440) (lf 6376087583) (lf 1277980)) (node (lf 88521357631641) (lf 118211393167559) (lf 130307900334283) (lf 131956428636256))) (node (node (lf 10403029131) (lf 11879686285) (lf 123709085573325) (lf 576527279736946744)) (node (lf 7748434236364146507923) (lf 133602810945683) (lf 53332287348809) (lf 3244397)) (node (lf 1286173) (lf 35738222026805) (lf 63229100089443) (lf 119858445107246)) (node (lf 123708011454617) (lf 5973352521) (lf 132507057627309) (lf 123708011454617))) (node (node (lf 918828891648401546) (lf 11879702695) (lf 8265082710607389065360) (lf 1007727)) (node (lf 118208171548823) (lf 12148170901) (lf 121510733439179) (lf 117657408552976)) (node (lf 1302559) (lf 1581243) (lf 495452590436827174) (lf 113262583201856)) (node (lf 127004935774343) (lf 129207314784459) (lf 62129454063665) (lf 127004935774343)))) (node (node (node (lf 2617434119) (lf 8560118009301034123400) (lf 15906480331) (lf 549502933931933746)) (node (lf 113811198697607) (lf 91882494582086001678942224) (lf 1089988771796639890) (lf 3309861)) (node (lf 828746454143238280) (lf 8120639529) (lf 123709890863261) (lf 1245208)) (node (lf 53330676293663) (lf 696393) (lf 136904835915945) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 1053944579064430763) (lf 113813078204559) (lf 136905641320629)) (node (lf 1204243) (lf 7084346957107568115856) (lf 1761367) (lf 3211591)) (node (lf 120407060603019) (lf 67624059232307) (lf 1843297) (lf 113260301500446)) (node (lf 123705863954585) (lf 118210990497927) (lf 129758144512202) (lf 128658296356966))) (node (node (lf 13624270987) (lf 15906218125) (lf 132505178595529) (lf 16712106168)) (node (lf 954862087250813074) (lf 133052988022930) (lf 66526426882073) (lf 3309941)) (node (lf 121506840682651) (lf 33539064438813) (lf 133606435250403) (lf 131953073193006)) (node (lf 160532187676712) (lf 15638012103) (lf 7584211047) (lf 160532187676712))) (node (node (lf 25840603766799) (lf 11745419407) (lf 8855446076609772716176) (lf 8658034801)) (node (lf 711652314142883974) (lf 12685058197) (lf 990912328639266970) (lf 128652524994576)) (node (lf 10805829783) (lf 1532063) (lf 127558852821190) (lf 126456722931776)) (node (lf 126455515504774) (lf 120410416439435) (lf 132507057856721) (lf 126455515504774)))) (node (node (node (lf 13355786375) (lf 32438747488267) (lf 15906611405) (lf 134706483716275)) (node (lf 7600842271574581174410) (lf 106114751783081) (lf 6241820755) (lf 3162411)) (node (lf 32437673631771) (lf 66524816023577) (lf 995415378645057692) (lf 113260167282716)) (node (lf 35736342732817) (lf 1745101) (lf 1080992019110232232) (lf 123159932829786))) (node (node (lf 900812294115631238) (lf 4094009387) (lf 113813011087502) (lf 134706416484532)) (node (lf 12013707411) (lf 1466419) (lf 423386199232135190) (lf 3293523)) (node (lf 120409073901723) (lf 549472143847800858) (lf 123709890896033) (lf 126454441230366)) (node (lf 88521223381137) (lf 127007486173319) (lf 1062978719843958954) (lf 131957099724906))) (node (node (lf 7453250302387237781643) (lf 61026049810471) (lf 132505178595473) (lf 8255332443)) (node (lf 47830836387863) (lf 4094074931) (lf 66526963769369) (lf 3219847)) (node (lf 121508719730837) (lf 106115557187757) (lf 1892455) (lf 117660227125306)) (node (lf 12081004712) (lf 15638012041) (lf 7449960527) (lf 12081004712))) (node (node (lf 25840603750407) (lf 26941189365777) (lf 12470512453668838203410) (lf 8657969217)) (node (lf 963857191810515078) (lf 3758506022) (lf 1810525) (lf 85772107743256)) (node (lf 10671546511) (lf 35737953509409) (lf 127008761233574) (lf 1572928)) (node (lf 7046832169) (lf 981897982156300426) (lf 132506990739664) (lf 7046832169)))) (node (node (node (lf 11208417415) (lf 129204361732267) (lf 61028331806791) (lf 134156727894194)) (node (lf 97316511015053) (lf 132503030849681) (lf 5973385237) (lf 3277107)) (node (lf 32437673615371) (lf 106115288604825) (lf 6510338127) (lf 126454307012636)) (node (lf 53328528744465) (lf 56630151028807) (lf 67627280850987) (lf 136354072559706))) (node (node (lf 5033287691) (lf 11879686315) (lf 62128917192783) (lf 66527500640313)) (node (lf 14161207443) (lf 7718002739) (lf 14430126230) (lf 3342691)) (node (lf 8043618172539944263826) (lf 12550824091) (lf 123709823778976) (lf 1294366)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1639371844329504812) (lf 1966192))) (node (node (lf 95118293049483) (lf 495421800352890894) (lf 132506252353737) (lf 8255135803)) (node (lf 5838725143) (lf 7852204085) (lf 3468402267056396386330) (lf 95667175669776)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 61029808136231) (lf 128655343566906)) (node (lf 6912598055) (lf 12175328519691929477130) (lf 7449731119) (lf 6912598055))) (node (node (lf 87420906365063) (lf 62125695688745) (lf 133605361361107) (lf 3293443)) (node (lf 101715631349911) (lf 1515577) (lf 53332555767837) (lf 113259898847256)) (node (lf 18144022470673) (lf 576496490458251296) (lf 66527500754985) (lf 126457662455886)) (node (lf 11342766217) (lf 5436448843) (lf 132506722107568) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d223e2c4850975 0x1d023e3c6eb050a 0x1b8a3e4c285051a 0x1b7e3e486df0506) (w 0x10fc2e8851f0845 0x173c2e8877e8f93 0x10dc1e684328f97 0x1ec42e9874a8f9b)) (q (w 0x173c2ee874e8e97 0x1bc12d474b8e96 0x1f4614083808f9f 0x1eaa3e9c1df0acd) (w 0x24a3eac7a30af6 0x112c21947d7809a 0xe023edc0850fb3 0x4843ad47dd851a))) (q (q (w 0x1f862a7856e8fbf 0x14d23f1c3170701 0x1f9e0c787e58a42 0xbda3f4c65f0cd9) (w 0xfb427647eb8616 0x1fbe100859a8fdb 0xe623f8c0190869 0xe623f9c44b08a2)) (q (w 0x77c12c47f587ca 0x1fe630a85ae8fef 0x13023fdc2830701 0x19743ac47fd81d2) (w 0x17543d847ff8cb6 0x14743c548018b9a 0x148c3cb48038a36 0x1cca401c8030f1a)))) (q (q (q (w 0x1cd2402c51b0a42 0x201e40287970a4e 0x1baa404c21904b5 0x2a405c18f0316) (w 0x1b5434e480d8592 0x203e17686388d3b 0x1302408c28304b1 0x15ec3234813879a)) (q (w 0xefc2248398902b 0xb8c1654817879a 0x206e18c81d69033 0x1ca240ec4530a81) (w 0x1502394c36b06d2 0x1484299481f88be 0x4ac097800a9043 0x4b400548238eb2))) (q (q (w 0x208c413c129104b 0xe4434186ac9047 0x11341cc48298d22 0x20b61d984309057) (w 0x206a417c5051055 0x2443bd481b863e 0x21c3bd48318e8e 0x21c3be48338016)) (q (w 0x21c00548358016 0x147c294878c906f 0x1db428e87689073 0x1d1428e87489077) (w 0x504004813e907b 0x5062238398827f 0x20fe39f852b0f29 0x210609981350015))))) (q (q (q (q (w 0x210e3d6851b0f41 0x3da422c2bf05f9 0xc2c3c948478176 0xc2c3d548498ed2) (w 0x1a941c8484b8eda 0x73c34186908d4b 0xe4416e86ad0d07 0x1a461f784f285bb)) (q (w 0x21363ad851d0ead 0x16d241bc8370ecd 0x153c2d8484f844e 0x1ed42c387be90a3) (w 0x21561d3843490a7 0x1e2442bc4530f7d 0x216e071810e90b3 0xbbc254815701a1))) (q (q (w 0x10c4027809290bb 0x197c3cd485f886a 0x13b23ffc7ff0ebe 0x173439c486187de) (w 0xd2c39348638e76 0x219e2ef876690cb 0x142c0ae47418e82 0x21ae40b85fe90d3)) (q (w 0xf8c10f85c50b65 0x21b623e84be8b67 0x21be0fd82010bfd 0x17f42fc83d30b31) (w 0x17542e787b690e3 0x1edc2ec874e90e7 0x174c2e6874c90eb 0x17643d2474d90ea)))) (q (q (q (w 0x9342da48758e92 0x10542e548778482 0xe541cb846e90f3 0x21f61db843490f7) (w 0x97a43fc6650fa1 0xcd2440c1df00de 0x16ec2fc4883857e 0x7440ea8328910b)) (q (w 0x221e10182ae8653 0x20c4041887f0dd1 0x147c28d877b0ed6 0x22260ef87989063) (w 0x10da445c2bf0c1d 0x82c1ec488d876a 0x111414285ea911f 0x3b4075800a9123))) (q (q (w 0x225621c84349127 0x1e5a44bc21104bd 0x19ea44cc77d0a4a 0x73c00186870daa) (w 0x227606a82fa9137 0x1dc244fc27304b9 0x96a450c7b90616 0xa451c66b0502)) (q (w 0xf0233dc67d0cf6 0x8421a467d879a 0x229e18482fa914b 0x19f621b867d0865) (w 0xbe2454c4a10a31 0x76417d48ab856e 0x22be1398380915b 0x22c6184830b0e19)))))) (q (q (q (q (q (w 0x1e163d4851f0f09 0x22ce3c4851f0f59 0x226428d851f0ef5 0x22d60ef82fa9133) (w 0xe6245bc3110c89 0x77c12f48b9889e 0x20ec18487009177 0x14402985b89077)) (q (w 0x22fe1f68436917b 0x2306026804f0b71 0x230e3be851d0ef1 0x231641c880307da) (w 0xdf2463c30b0701 0x232e33288c98696 0x1cb2466c2bf05ed 0xafc30948cf8616))) (q (q (w 0x234e142825a91a3 0x13d241cc8391185 0x972461c139090e 0x35417c48d583be) (w 0xbe246cc31111af 0x4e427848db857e 0x237e23f84ec91bb 0x17da470c4a3091d)) (q (w 0x146c41948e38b12 0x226420d808d106a 0x1e8c28d87989067 0x1ac636a86b0906b) (w 0x1504417c503105d 0x114c29c48e58a7a 0x23a6046800a91cf 0x1f72475c3ed09e9)))) (q (q (q (w 0xa0437848ed8cca 0x94c141874f8e9e 0x1d3e36f874e91df 0x10d2478c3110ee9) (w 0xe9c26048f38752 0x23de24284f491eb 0x13ca47cc3b3086d 0x12c21948fb8a0a)) (q (w 0x23fe282839891fb 0x10c2480c0910865 0x23441b4903874e 0x121c25f48378ece) (w 0xad60ea82b4920b 0x17dc2fe82070b31 0x24261da84c2920f 0x17f2485c1ab0a7d))) (q (q (w 0x1034278490d88a6 0x24462508398921f 0x192c32982ed0c6d 0x245606184be9227) (w 0x96a47fc50311fd 0x11e425f491780e6 0x104c48884be9233 0x158a48dc3a709e6)) (q (w 0xafc308491d83be 0x247e21584ba8c23 0x194a490c16f0a79 0xc9a491c2ff0af2) (w 0x82c2cb492585c6 0x17b2493c64b0c9e 0x502494c66b0cca 0x114c2184141889a))))) (q (q (q (q (w 0xae415e889a9257 0x17c1b0815a9137 0x12fc250853c925b 0x24c622f8398925f) (w 0x187a499c3d30731 0x104c29e49358a8a 0x20a40e749378a82 0x24e60ef82fc9053)) (q (w 0x1e9249dc6650701 0x1dda49ec7810a3e 0xe5c28a493f8cf2 0x14c21b45138a26) (w 0x12fa28ac08702f2 0x129c30e4941890a 0x251623f84f11287 0x13c24a3c3ed0861))) (q (q (w 0x132c29849498a0e 0x193a4a5c6690cc2 0x13d24a6c64b0416 0x15b42a9490f921e) (w 0xf4c1e685748adb 0x25462a7861c929f 0xfe24a9c117066d 0x255627884ed00a6)) (q (w 0x17224abc67306f9 0xaa42fc4959882e 0x174421f842492b7 0x5c1e8803892bb) (w 0x17fa4b0c20912bf 0x48427149638b0e 0x9cc2bc85fe92cb 0x259e18b83810c8e)))) (q (q (q (w 0x138a498c4591261 0x25a632d83dd0232 0x17fc2fb824912b1 0xe6423c83f692d7) (w 0x1b640bf86f692db 0x25c61d984c292df 0x19b247ec05311f9 0x20c21a49738bbe)) (q (w 0x25de06c84b492eb 0x75a4bcc4410849 0x37c25a497b8b86 0x25fe2c5857092fb) (w 0xe4221ec43d0a69 0xa408446ad8d5a 0x172c0f3897e9303 0x15ec2b0497f83ae))) (q (q (w 0x26162a285609307 0x8b24c3c5ef0c95 0x2a4c4c2cb0012 0x8425f498b87e2) (w 0x74218498d8976 0x6421b498f8866 0x264e48483b51323 0x263a4cac2e30c9d)) (q (w 0xefc25d499788a6 0x263c1e04999931a 0x10fc2f5499b8862 0x105420b8538933b) (w 0x13824d0c399133f 0x128c49349a38242 0x1aac35c86ce934b 0x194a4d3c3910c52))))))) (q (q (q (q (q (q (w 0x26a62c7857103fa 0xef2354c6a90721 0x15bc4d5c5710046 0x26be1db8576935b) (w 0x1fbe2b787ef0aed 0x192a4d8c5870c95 0x45427049b38946 0x26de01480a4936b)) (q (w 0x5044dcc3e31335 0x1aac1c849bb8732 0x188c17486388d57 0x18bc31049bd8c3a) (w 0x26564ca8620937f 0xbe24e0c071084d 0x4ec27a49c381be 0x193c1c4853c938b))) (q (q (w 0x1f261d087c8938f 0x15824b2c65f12c9 0x33425649c98742 0x8b40ea82ca9397) (w 0x16bc02a83f6939b 0x140c3f649cf8b62 0x274e205853893a3 0x275e1cc89d5881a)) (q (w 0x17da4ecc3b30975 0xc241c049db8b0e 0x1d3e1ba874e93bb 0x23a2403c833100d) (w 0x19e43f34833810e 0x23a6071886c8fcf 0x12d2402c8311009 0x14b44e048318a3a)))) (q (q (q (w 0x25de26589769383 0xa33fc67f0005 0x1a1c0e740038d02 0x1a1e34481ce8d03) (w 0x73a344c68b039d 0x1a3c0e7468b8d1a 0xe463538390839f 0x1a4a346c6d50d75)) (q (w 0x1b5434b468f8daa 0x1a1e36b86868d27 0x1a221c8c6d70721 0x1b4c35446898da6) (w 0x1a2e365868a8d2f 0x19fa353c6b90d6d 0x1ae4355467f8d72 0xe35180028d53))) (q (q (w 0x2592351c51f12b9 0x174c40846ab8a4e 0x1ae6295897c8d6f 0x1aee062833d1399) (w 0x17f2365c65b0cd9 0x31430f46d3882e 0x15fc41446d5891a 0x274c276457d8afa)) (q (w 0x37c259457f8a0a 0x20461f0899a8daf 0x188a414c4a11285 0x1b2a4a1c61f0946) (w 0x9242e446cb8bae 0x26c24aec5f70bfe 0x11ec4ec49658c5a 0x2736026823092fb))))) (q (q (q (q (w 0x24d24e9c1d90ae9 0x19743364935856e 0x27861a2895693bf 0x13b24f1c38b0bfd) (w 0x14e424289e58816 0x195c33649e78a0a 0x27ae2e8866c93d3 0x13824e4c5471391)) (q (w 0x35c25949ed8236 0x35446d49ef899e 0x27ce12185ca93e3 0x27de2d789f58b72) (w 0x2a4fcc0d30981 0x189430649fb8036 0x1aa4361460d8a8a 0x1a1c36085808d87))) (q (q (w 0x27f6027800a8b03 0x10da4ffc0bb0015 0xe6c45f4a0180da 0x2816074800a9407) (w 0x281e2eb83dd0845 0x15c24fbc3ed13ed 0x39c25f4a0983b2 0x28362a286129417)) (q (w 0x1b22507c47109b9 0x2fc24846c98d06 0xeb4508c4c10976 0xeb42c4856e9427) (w 0x285e1d6856e942b 0x285250cc3ad0981 0xf342fb4a1b8a9e 0xf4c2fc4a1d879e)))) (q (q (q (w 0x39c2604a1f8bfa 0x288e15685fe9443 0x16ba512c54f1379 0xb7c3144a278a9e) (w 0x11da16fc6410c8e 0x2c625884b50162 0x19062e083e70b5d 0xf7a1afc35f03ad)) (q (w 0xfe2138423007e 0x1302208c4110149 0x1a0c3624a298736 0x28b61d684ba9457) (w 0x23da517c2410459 0xfcc2794a31825e 0xb2a51ac13b1467 0xf3c2b84a3785d2))) (q (q (w 0x10fc29a4a398aee 0x28f602a82309477 0x15e45114a3f8486 0x289c20689ce9447) (w 0xee42604a418a9e 0x291630282f89487 0x291e07480e30015 0x123a524c0c9018d)) (q (w 0x14e2525c4f30186 0xf6c5074a4d9262 0x152e346854a941f 0x16e42d782230b95) (w 0xe541e68a10949f 0x284e1ca8a1294a3 0x294e1c9858912b9 0x29561ca85911225)))))) (q (q (q (q (q (w 0x295e28585090731 0x16bc2dc841713e5 0x1a2434c821a93e7 0x29660768a428437) (w 0x14ca52dc0ed0981 0x1ac43524a5d887e 0x8c0f5403f807e 0x244a358c5710ade)) (q (w 0x297e2c389b10946 0x16ba530c9a90d61 0x16441cc4a638b82 0x1714028822c94cb) (w 0x15ba533c5af0b72 0x163450b4a698b1a 0x29ae2538912942f 0x2662536c5871362))) (q (q (w 0x17042fb4a6f9222 0x29ce31b864e94e3 0x13b253ac20303ad 0xc8c3294a4b9496) (w 0x29e62c38a6094ef 0x7aa53dc12b09e1 0x13042b9801f03fa 0xe541e989128ae7)) (q (w 0x29fe0fe832694fb 0xaba540c2f10c6d 0x74c31b4a83847e 0x17fa542c9270b2e) (w 0x24c45384a878872 0x2a262a78a6094e3 0xb8c060833f0595 0x105c20784ec9517)))) (q (q (q (w 0x2a3e2098398951b 0x2a4631782c50c41 0x29d2549c0630145 0x1b5430e4a958b86) (w 0x2a5e2a78a168dab 0x14e254cc17b0701 0xecc2b74a9b87a6 0x2a7e121822c953b)) (q (w 0x1a6a550c6330c9d 0x17f2147c28f0d0e 0x1fc4260469b8b56 0x1f421b47f1876a) (w 0x2a9625183989547 0x204553c07d0015 0x129c25187ec9553 0x27f421a4aab930e))) (q (q (w 0xecc41687f113fb 0x2abe52b84f2955b 0xecc55680bf0981 0x1342194aad93b2) (w 0x2ace1d484309563 0x2a531c3e314c5 0xfc42194ab58fe2 0x2ae6316861c956f)) (q (w 0x3840854abb88f6 0x4e427a4abd8192 0xf8c3ec4abf8916 0x2b061f184308fb3) (w 0x257245cc4491171 0xe642278ac38b22 0x2b1e2278902958b 0x2a22564c489097d))))) (q (q (q (q (w 0xe4c4dc4acb8b0e 0x2b3605e88189373 0xb2a567c2030bfd 0x162c4ad4ad185ca) (w 0x2b56206891095a7 0x225256bc5871539 0xedc21b48958736 0x29ee2458a7a95b3)) (q (w 0xecc26080bf13b1 0x2b760fd857495b7 0x163c56fc3250ca5 0x29a61d48a6895c3) (w 0xb7a571c4150731 0x10d216fc6a90d9e 0x11d425946cf8756 0x2b9e091817895cb))) (q (q (w 0x2ba61d387f110bd 0xe9c21884e70975 0x2bb61d384ba95d7 0x129c1cc4aef890a) (w 0x2bce1c4865295e3 0x193a57ac0d305f1 0x161c5794af78712 0xc86190865295f3)) (q (w 0x1fba57dc5450ac5 0x2fc0054afd8a9e 0x1302580c01f15ff 0x1a4c10e4b03876a) (w 0x127c16e4b058d02 0x5240fa823d0812 0x84412d41498296 0x130c21784f4847b)))) (q (q (q (w 0x153c2dc42dd890e 0xed427584368813 0x147429a449f9212 0x1e412d49098996) (w 0x2c26141837e960f 0x2c2e08e811f0005 0x9ee13a827b0d01 0x2c36287850d0731)) (q (w 0xf8c3ed4b0f8a72 0x258410686528fb7 0x22421b4b1192be 0x15b6301856c9627) (w 0x2c5627980c309d9 0x17f258bc1e50ae1 0x102c1fd4b198b82 0x2c7622a853e9637))) (q (q (w 0x257a58fc6790cd9 0x2c8605280a9040a 0x2d60b080b502c9 0x27d2591c20103d9) (w 0x187a4faca270a9e 0x19a592c2c50c5e 0x2c9e0ae815f0496 0xe62594c3dd09c5)) (q (w 0x2ec25f4b2b8752 0x2cbe0cc8710965b 0x10d2598c0930865 0x1692599c3b50102) (w 0x29ac3254b358a8a 0x2cde59684f094d7 0x10c2542ca851225 0x2c042604b39889e)))))))) (q (q (q (q (q (q (q (w 0x2cf62bb8b3b8976 0x1eb2456c8ad0aed 0x169259fc73f0a42 0x19ac12e45a58432) (w 0x2d0e188889c9683 0x2d16332830906f9 0xc2417c4b478696 0x2d2e05e800a9693)) (q (w 0x13d427984a1151d 0x188c51b861c951f 0x2c6e58d8434969b 0x188a5a7c4850c45) (w 0x2d46242861d05d2 0x12145a882cb0c45 0x22644208b3e96a7 0x1994458837c96ab))) (q (q (w 0x2d660ec82fc96af 0x7aa5adc371167d 0x2d762b785770402 0x22645afc3b30981) (w 0x16943cd4b619006 0x10dc2a283db07e2 0x3b4449817716ba 0xecc1b7875916c2)) (q (w 0x226459f86690cd6 0x16965ad87471006 0xa043ce84570dd1 0x6844ee4b618506) (w 0x10d45b08a210e06 0x2d8c0bb84c096c7 0x2d8e1b587770cca 0x1ba42cc820d0155)))) (q (q (q (w 0x23a40054b658bfe 0x124588839916cf 0x17f405480ab081e 0x2d843ce86e90866) (w 0x24ec13982830502 0xe9c1da8777100a 0x2da609281789623 0xbcc403800b01a2)) (q (w 0x282c08684a30172 0xc24327870301ce 0xed41b5877705fe 0x1e5c5ad874716c6) (w 0x2dae59f88991006 0x5e406181250015 0x1c6c04180e71416 0x6840cd86e90e06))) (q (q (w 0x2d943ce4b6d8346 0x9cc141828116c2 0x1ddc58888051276 0x2dac3cf4805874e) (w 0xed45b688050616 0x2cfc1b5877716c6 0x1d1c3cb88031132 0x2cfa2d2c5a516b6)) (q (w 0x64c5a3480586d6 0xa040368b409623 0x2cfc44c80830dd6 0x146c3a488050eee) (w 0x1ea25a0cb5b0b4a 0x1514238848911a2 0x1e8c1d98b5d12e2 0x22643348b4103be))))) (q (q (q (q (w 0xdbc3ad8b5b0e92 0x3ac00385a50a36 0x5e2468c803167e 0x200c07588d1122a) (w 0x23f400548d1967e 0x1bac4b8c4571666 0x2d0614182810f4e 0x10d447e83b50015)) (q (w 0x2d8e252810c96c3 0xbfc18487051416 0x49438e81971276 0x11241cc8b030016) (w 0x1ddc5a089710dd6 0x204c5ad8749100a 0x201c59f817916c2 0x22642d2851b11a2))) (q (q (w 0x112c37549719006 0x128c49d8399032e 0x15e4329892705fe 0x1e9c21c89290faa) (w 0x49438e84bf0aae 0x204c40287771682 0x2344403817916c2 0x2d6c3a488031132)) (q (w 0x169428d8971167e 0x24a41d987a29253 0x2cfc581800b0a2a 0x169428d88031132) (w 0x22d441a492991a2 0x2d6c3a488990766 0x39c382830901a6 0x20143bb88031252)))) (q (q (q (w 0x20d62d2851b167e 0x2d724b8c4570dd5 0xbec0ef87a3166a 0xf6c1f887a50432) (w 0x1c141848835086e 0x34c07680e70016 0x1d6c46888071252 0x1d24402877706de)) (q (w 0x226440185a50a36 0x2d6c59f86690cd6 0x201e1b7875a8b4b 0x21f241ac4810731) (w 0x19941bf4899811a 0x24a61e9865291a3 0x2a5a0c3ef0015 0x742604b61920a))) (q (q (w 0x16ba5b5c83916cb 0x2cfa54fc5b9153e 0x28641cc417582ea 0x16e420b85531433) (w 0x228c10c893d0b6a 0x13c02686e509e6 0x11e4243800b00f6 0x14743bc806d0b4a)) (q (w 0xdac3bb8b5b0e86 0x2cfc0ba836f0eaa 0x12145b587ad0a3e 0x147c3bc85a5097e) (w 0x2cfc0bb87ad0a3a 0x1d0e1d9857682eb 0x2cfa419c833167d 0xdac3bb48a382ee)))))) (q (q (q (q (q (w 0x20ce4198174927b 0xe4c1f08a8f0861 0x4cc16e879496d7 0x1eb428e85a51066) (w 0x5d64518b3f02ea 0x1bfc26080170221 0x66c46582ff0612 0x2c24f87550e2e)) (q (w 0x49c1b787ad0a3e 0x1ddc2d28179026a 0xb7659f817506d6 0x193c25582f301a1) (w 0xbfc424883b021a 0x16940bc812706d6 0x127e59f87ad0a3a 0x232a419c39b0acd))) (q (q (w 0x213438c819b093e 0xdbc093877705ba 0x169459f817906d6 0xb760ba87ad0a3a) (w 0x2cfc1b78b471099 0x2cfc49e87ad032a 0x2cfc1b5883a893f 0x1e3a41dc7ad0a3a)) (q (w 0x1d163a2894f116a 0x12940af83451689 0x1d1452b839909e2 0x10d45b587770342) (w 0x127c38c812706d6 0x7c01087011076 0x5d42d28b3f01ca 0x14745ad883901a6)))) (q (q (q (w 0xf34547449f8f5a 0x20ee21b84330e8b 0x2a424c3ef026a 0x2cfc41c8849093e) (w 0x127e16e81750b4a 0x212607688490015 0xe62451c4bb093d 0x15442538b45875a)) (q (w 0x13c448788a307e6 0x121447b8b530c42 0x2d2415b82bf0f0a 0xdac1b787770eaa) (w 0x21240058b550dfe 0x34c24f80e701da 0x147c2d28b3f05ba 0x1e5216ec1750f5a))) (q (q (w 0xb74099817901d6 0x14742d28b3f02ea 0xecc5ae41758f5a 0x127e1f685b885bb) (w 0x1db22d2c1b10eed 0x2cfc3e382830362 0x6c65ad874902ea 0x159a3a4c37f0eed)) (q (w 0x5ac59f47858a8a 0xa14370484982ea 0xf6c2dd85b49147 0x5d40b78b3e968f) (w 0x10cc48d843696ab 0x121c581800b07de 0x1a4c340491b897e 0x2db614189dc96d7))))) (q (q (q (q (w 0x15925b7c41308dd 0x151c2b14b7183be 0x2dd647a839896e7 0x21244218b551235) (w 0x21261e784c09087 0xcca421c8431165 0x16da459c2190cd2 0x246e1f384f3082e)) (q (w 0x2d5600d801d0aed 0x2a7a5bbc23d0b69 0x77c4194b79885e 0x2cfc0b888429067) (w 0x2d6c41e484382ea 0x24079483d9086 0xdbc59f4b5b800a 0xa0c2d286e696f7))) (q (q (w 0x231441d45a5850a 0x1b9e42188031072 0x1ddc0ba817b11a1 0x69c5b68700918b) (w 0x1ddc462834b0e32 0x16945bd884d100a 0x5ec59f86650a3a 0x169641e884302ea)) (q (w 0x5d40bd866516d9 0x1c740d38705107a 0x16940ba8b3f0696 0x1d22402cb3f127a) (w 0x5ec59f866506d6 0x20142d281b102ea 0x1696250848e8363 0x2cfc0d8836f1099)))) (q (q (q (w 0x14743d341b19086 0x6c60d888430f22 0x1e523a4c1df0f45 0xf3c21a48059086) (w 0x2512462c44f12ba 0x19ac4628399166a 0x20ec1f083db0cd2 0x1e9410c88390362)) (q (w 0x5d40b581710dce 0x20f4402851d1006 0x210c59f836f109a 0x1b9c45987a48363) (w 0x20f40ba816b02e2 0x21340d887a9057e 0x201428e884306de 0x3645a44669967e))) (q (q (w 0xd2c38e81a70e0a 0x6c43d482bf0cd2 0x1ddc42688050a3a 0x5d459f836b06de) (w 0x161c2b841759086 0x15042868140834f 0x5d4334c53d0363 0x1b9e22a85408cd7)) (q (w 0x1e823d4c28106fd 0x14f40ba48038a46 0x20e61e783c0900b 0x16e241ec5910bed) (w 0x2702421c5b1081e 0x1e436e484d8886 0x1bc37248b380e6 0x1b92462c8b30e5e))))))) (q (q (q (q (q (q (w 0x24fc2f68445087e 0x2cd622185ec91a3 0x97251dc6751475 0x6343714b3f8506) (w 0x23ea5a4c76d0e5a 0x170c2d848fb87ce 0x15dc0ec82f696f7 0xadc1f8800b076e)) (q (w 0x141de8b5c96fb 0x11fc1b68b7d07ee 0xbfc49383991576 0x88c2dc884316f6) (w 0x193c17181d71032 0x187c30e80c5129a 0x1cbc3e487349577 0x2df6398873b0e6e))) (q (q (w 0x5ec056880b1691 0xa0c4e1879096ff 0xbfc3d6893f0702 0x1db25c0cb7f0ea2) (w 0x1dbc3b387690f92 0x14e45be8b810ee6 0x139c1b7836d06ce 0x206415b86d513ee)) (q (w 0xf6c30f861d018a 0x1db436f88d096fb 0x19dc3df48d18ee6 0x23443a783811703) (w 0x2b4574873f16fe 0x1d2c19380ff0a82 0xdbc1b683671092 0xf4c1eb857905fe)))) (q (q (q (w 0x16341eb83d316fa 0x93c1248abb072a 0x2dec42185b90b62 0xb8c0eb88190446) (w 0x314325894d0c9e 0x1942468c61f0c3a 0x1e43964abb87a6 0x12842484ae98ece)) (q (w 0x1a342a64b7d89d2 0x187c4a1880e96ff 0x17fc20a85c8901f 0x110429945c98bf2) (w 0x2e1651c83bc9707 0x1da25c3c54f0aed 0x15c23b4c76f0742 0x12842464b898a9e))) (q (q (w 0xb6016810a9717 0x2e3622084450f05 0x21c25c7c4fd0e4d 0x135c37b48718b86) (w 0x135c38147258e4a 0x21242cc4b918f3e 0x212649885fe8b33 0xfe627a890f07f1)) (q (w 0x1e8223ec47d0731 0x24dc28b4b8f971e 0x15142bb4b938a7a 0xe4c1ca8516972b) (w 0x2e3e5c787ac972f 0x168a5cccb970a79 0x26340774b9b8a8a 0x11841cc4b9d897e))))) (q (q (q (q (w 0x170c2da445b88b6 0x2e8610f8b7a973f 0x2e8e1f9812f09e5 0x11b25d2c5d30bd9) (w 0x119a235c46b0726 0x20a429c446d872e 0x15bc1e6886e974f 0x42a5d4c5950ae2)) (q (w 0x2eb60e18bab8062 0x294a5d7c1c90a81 0xe02529c3951262 0x250c1cc4bb18cf2) (w 0x2ed62c385f89767 0x184a4f6c65f13d9 0x118c1cc4bb788ea 0x2eee09884f09773))) (q (q (w 0x12445088007077d 0x2efe2a788d0977b 0x2a5e0c58f0ae1 0xfcc0054bc38912) (w 0x29861b68a60978b 0xe625e3c53902e9 0x2a5e4c5c10b12 0x16341cc4bcb83d2)) (q (w 0x2f3e1f68432979b 0x2f4622a80850865 0x2f4e3d686710f85 0x166a49fc93f0f59) (w 0x133c3824bd587a6 0x132c3d54bd78992 0x1c023d5cbd70e1a 0xb423c6c78d09ae)))) (q (q (q (w 0xb461748619018a 0x1e363d5878d0f25 0x26623c9c3dd0f75 0xda5ebc4bb079e) (w 0xd841af4bd987aa 0x2f6e15181d686bf 0x2f7622984651189 0x12fc30e80bd146d)) (q (w 0x172251bc94308f6 0xf3c3294bdf8b26 0xf4401b4be18976 0x1b740d1873497c7) (w 0x141c29e480b9016 0x102c20a85b497cb 0x2fa608b833497cf 0x20225f5c0cb0225))) (q (q (w 0x129c29e48098bb2 0x66c1bf4bed8c9e 0xc745f54bef8696 0x2df60618b7c97e3) (w 0x20f2405c80b1691 0x14ac36b4b49889e 0x2fce2918ae48daf 0x25a25fac21f173d)) (q (w 0x148458f49698a4a 0x297633a8a5c8a43 0x25da58fc5d11669 0x744438451d8a3a) (w 0x25de0e88bde90e3 0x27aa408c3931021 0x14ac4f749eb8cea 0x148e29184e48a57)))))) (q (q (q (q (q (w 0x259a4f7c6710a69 0x1404c49678ce6 0x1c07a4097812e 0x147c52e409981e2) (w 0x3d628f8a3a81e3 0x27aa51dc67716d9 0x149436549eb8a3e 0x297633b87fa8d97)) (q (w 0x2cd63d681830e4d 0x2db64a186390c3d 0x2f7e00280070279 0x26aa4c1c5cf1305) (w 0x20ea4d5c7e10a9e 0x15ac5914bf787da 0x102c1fb456b8046 0x1e241d087b49647))) (q (q (w 0x2fee02a867c97f3 0x2ff621983db0a45 0x166a5ffc1950e29 0x1f0a600c5711472) (w 0x8b2601c7b50af6 0x30162d885af00aa 0x168a515ca2b0b05 0x1df22a5c6810a96)) (q (w 0x148a603c6eb0886 0x210c2e5452388ea 0x2e142bb4c098b62 0x141f8867c970b) (w 0x155430d84f49817 0x303e04280a6981b 0x2a12350c68b0d41 0x23c56c4c11894e)))) (q (q (q (w 0x304e242861c95b3 0x13ca60ac4851319 0xfc42dc4c178262 0x306e1f989c49833) (w 0x307660482490b61 0x243260fc2850db9 0xe84397490d8552 0x308e1f6899a9843)) (q (w 0x3096028805511ed 0x309e27981150671 0x1eba614c1df0efd 0x1c6a615c5dd0bb2) (w 0x161c3584c2d822e 0x30c6037825c985f 0x220a361c6c30b09 0x4846164c338cb2))) (q (q (w 0x30d61ee86aa985b 0x30de06c84cb17e5 0x1d7a61cc9111319 0x1c0261dc6590caa) (w 0x19a61ec0df01aa 0x19e0b2815f008e 0x30fe08d81210e21 0x31060c281890dd5)) (q (w 0x17fa621c1df0f65 0xf3c3e24c4588ae 0x31261e687c4988f 0x2f400583ef17ad) (w 0x30543e286210ad2 0x311c1cc84a71052 0x13c4487894111ee 0x14b42144c4b890a))))) (q (q (q (q (w 0x313e06f82fa989b 0x12fa628c0df05f9 0x189449a4c539696 0x24d632187eb0ac6) (w 0x315603c83a11899 0x315e184818706f9 0x24002831d01dd 0x316e03c877c98b3)) (q (w 0x31762ef807904b9 0x57c0ad80650a21 0x184623a861098bf 0x1dca630c5870ca5) (w 0x1eba477c8ef0dbe 0x202612e880903be 0x318e2ef85d90f01 0x75a158c2030561))) (q (q (w 0x12fa632c31d064a 0x176c2134c67817a 0x6bc2a04c698742 0x31b632f84e298d7) (w 0x96412e803d0439 0x10f6269843c807b 0x7824d7c1e9135d 0xd141bd400f801e)) (q (w 0x31be040887c86f7 0x2c02638c3ed1629 0xfb44c74c7387de 0x1f41f7843298eb) (w 0x47e08f867a98ef 0x193233dc3ed132d 0x7945e049978b0e 0x17f263cc54f1783)))) (q (q (q (w 0x15e44424c7b88ca 0x17041f185b4910b 0x31fe22d854298fb 0x32062e083e70b69) (w 0x150429e850d08b5 0x32162298c6a9907 0x321e31189430919 0x14f2644c9651261)) (q (w 0xc6c3274c8b8382 0x4ac4754c8d8c5e 0x324622d8540991f 0xbe2649c673118d) (w 0x11443674c95865e 0x19dc1c04c978732 0x2fbe33c8bee9933 0x1a0224cc4990c55))) (q (q (w 0x11942a1462b8d1e 0x2fa61a58be88d1f 0x10ca64dc5911091 0x276a5b7c7cd16de) (w 0xf142c24c9d8872 0x15022c2c5630ace 0x105c1cc4c9f88ca 0x328e12a88cc9943)) (q (w 0x47a652c2ad1889 0xe1c329411d823a 0x16162a68584823f 0x85c0ee81db1135) (w 0x11945d74ca78426 0x32a603c825e975f 0x152430784990c25 0x1a04341868d0da2))))))))) (q (q (q (q (q (q (q (q (w 0x1524313860e8933 0x1cc2307c6bd039e 0x72458e4627987a 0x32ae22985fe8e63) (w 0x1faa656c3230c9d 0x1bc4694caf865e 0x31b61ee8c6c91a7 0x16e446080511075)) (q (w 0x32ce1f68a9f1963 0x32d611f82490b69 0x17f42ff85c714c9 0x2ee622e8bb88b8f) (w 0x18c0544cb78b8e 0x2a1e1398a869973 0x18a2471c46311c5 0x12763218647093a))) (q (q (w 0x17fa2dfc6c90b7d 0xe62314c58908c6 0x71429e46c98b2a 0x143449885409977) (w 0x200443987ae997b 0x21ce185837c9003 0x184a463c281118d 0x162c622455d8aba)) (q (w 0x330623886d6997f 0x330e18382890701 0x1f3a1aac6a106a9 0x17142da46a18502) (w 0x33161d087d28b8b 0x331e30c861b11a1 0x2ed2664c2b71385 0x20c2122c24d048a)))) (q (q (q (w 0x17121cec39d098e 0x1d0433645c58446 0x33362ef877c9997 0x1e0a667c5cd0f39) (w 0xda668c5d70b9a 0x10fc3784cd387ae 0x1f025c6cb8d0dca 0x1dfa66ac7a10cae)) (q (w 0x15d266bc5df0bba 0x175c2904cd98b1e 0x336e15585fe8a43 0x1bf266ec4570b26) (w 0x1be2478c8b111e2 0x30f62578c3d01b2 0x2fca66fc22316f5 0x177446a4ce181be))) (q (q (w 0x339618589c299c7 0x2672673c30b0ff5 0xa0448b499d8506 0x177c2e9878299d3) (w 0x33b618586f299d7 0x13fe28084ff0d59 0x194a280c8730e79 0x95c19c487385fe)) (q (w 0x2dc2678c2fd19df 0x37c3c54cf38742 0x32e61528cb88f17 0xbea5d8c18f1761) (w 0x18c0b0425584aa 0x1fee3fd87be99eb 0x1d3267bc2e903ad 0x32e267cc74b0a9e))))) (q (q (q (q (w 0xd141284cfb88ae 0x33fe065810899fb 0x3172680c65f0f41 0x162c2ff4d0383be) (w 0x341e6218c5c9a0b 0x339a684c34b0db5 0xaac65f4ce78ce6 0x2c2633b8b08997f)) (q (w 0x18c11185c304a1 0x66c0d186da84a3 0xc74317864e9a17 0x1e8432d87ba9a1b) (w 0xc2c26486469a1f 0x1a3413d4d118cf2 0x344e185878684f7 0x1c5a68ac0cd02c9))) (q (q (w 0xafc5db4d178336 0x17e412685c89a33 0xd8c125815c9a37 0x187c06288188497) (w 0x210c1cc4d1d8c3a 0x1936317864c9a3f 0x75a690c1830e29 0x34961038d23847e)) (q (w 0x1eea693c1830e25 0x13244184d298caa 0x63436d48318742 0x7ac6004d2b8306) (w 0x307e60f873a9a5b 0x1efa697c65d0ec9 0x2cd439f4d318cea 0x1d8410c87b69a67)))) (q (q (q (w 0x34de687866c9a6b 0x2cbe6958b2f0db9 0x34ae3aa80790e55 0x1d92451c8a30ec1) (w 0x34e63368d019a02 0x34ee395865f0e65 0x34f63b286590f81 0x1bf269fc17f0e39)) (q (w 0x1be26a0c18f0312 0x1bea6a1c18f0342 0x1bda6a2c7030cbe 0x1c426a3c1890306) (w 0x351e6a386f9032a 0x2ca26a4c3a10f61 0x90c513465b8cb6 0x135c3e14b298812))) (q (q (w 0x132c3ca4d4b8e1e 0x67c37c4d4d8e1e 0x62436c4d4f831a 0xe326a7cd4f0dba) (w 0x1f020dec1bd0542 0x34bc3dd4d519a52 0x355643c85b49aa7 0x1e820dec3610379)) (q (w 0x1eea6abc7650242 0x2a8a6acc7650432 0x31cc4164aa387e2 0x1fbc5ea89d91426) (w 0x1fbe60083b3153a 0x1dea639c22b0b71 0x17226adc7550cbe 0x35760e882a90b16)))))) (q (q (q (q (q (w 0x357e0dc835f0719 0x306a6b0c3650719 0x33546a88a350b4a 0xd640dc838c9ac7) (w 0x1bec26587569acb 0x27b623889ec9acf 0x31a2477c25311dd 0x14945034c698a52)) (q (w 0x10f628f843c940f 0x3312128c2a504a1 0x246b1451f8bb6 0x184632b8610998b) (w 0x320a64dc3951935 0x177c4ce4d63836e 0x33a62ef8ce8933b 0x1f423d4c18b0f51))) (q (q (w 0x176c6794d698316 0x346632b8d1899e7 0x25ca6b5c6710c89 0x146c5724d6d8a5a) (w 0x2b9632c8c268a37 0x94221ec6710879 0x149432d425186ba 0x19c66628d3c8cb7)) (q (w 0x231a4cec6771339 0x30ac40448c78ce6 0x309e1528cb69013 0x75a236c39508d9) (w 0x8fc1184cb78486 0x30866108736998b 0x35be370865f0dd1 0x86469a82850ddd)))) (q (q (q (w 0x34d62e9825c8433 0x1b6a08dc11b0e4d 0x25bc37c4d71830a 0x1cfc0be872692df) (w 0x1cec0be87229ae7 0x25bc0be8d709aeb 0x35de21c8c689ae3 0x1d6a6bcc44318d1)) (q (w 0x1e0a3abc7570992 0x1f2e3e587b10bb6 0x35ee3dd85d50f69 0x2a6bec5db0f11) (w 0x34fc39a4d7f962a 0x44a597cb2f0dd6 0x1e525ecc54117b2 0x1d7269fc7ad0992))) (q (q (w 0x1c2a6c0c75f0baa 0x5f438e4d759aea 0x1efc14286f49b07 0x16d413284329b0b) (w 0x2e64624854084cb 0x361e24289989733 0x1d0c5af82010fdd 0x121427647ef953a)) (q (w 0x24be497845a953b 0xe626c4c345066d 0x11c44cc4a2d945a 0x36362eb877e9b17) (w 0x1e626becd7d0f69 0x1b726c7c75d0cbe 0x35c44b787110322 0x1d842e7875c92df))))) (q (q (q (q (w 0x1e4426487a69ae3 0x1d5c3b147918f7a 0x364660e838c8eaf 0x350e6a08d430e59) (w 0x1bea0cfc19f0dc5 0x18826c9c7530342 0x1f455b4d95894e 0x67e0cf86fc9b2f)) (q (w 0x366606481b70211 0x1f2a690cd210e59 0x56a60cc8011832 0x178c1c04d9b836e) (w 0x197c3b54d9d8a6a 0x36743364d9f8ea6 0x66c0c787109b3b 0x63c3974d219a42))) (q (q (w 0x63c39b4da18ece 0x63c6cf4da38ede 0x1d8432f879c9b4b 0x16862d085609b4f) (w 0x1d52558c0551561 0x43a6d4c75d0bb6 0x1da43b34dab87a2 0x36366c687ae8ed3)) (q (w 0x1e026d6c8b90861 0x36366c685d50bb6 0x36be39b85d50e71 0x36c6029804b0cf9) (w 0x36ce06080c30c45 0x1cfc6dac0790f11 0x68c0d086d89b6f 0x34ee6d28d3a9b73)))) (q (q (q (w 0x14426cbc4571b2d 0x6643714da59052 0x31da0cccd0b0e2a 0x29345424c7788ae) (w 0x2a3c4a34a8582ea 0xedc2a94d0b87da 0x141f688bf153e 0x36f60c386fe9b77)) (q (w 0x1c9a300c89f0c01 0x1cfa44fc7651196 0x1e22293c7a10a4e 0x10d2296c73f0a5a) (w 0x18b44934dbf809e 0x370e23d84be9b83 0x34243704dc58282 0x12fa684c37d11da))) (q (q (w 0x13b223ec8f508fa 0x50423c891f923e 0x13d26e3c1750a72 0xfa42764dc98972) (w 0x3736252810a9b97 0x292a6e7c1350d21 0x11a26e8c397081e 0x19946844dd394fa)) (q (w 0x17f405087d69a13 0x17f26eacc7d0866 0x14943c44dd792b2 0x23f427945258f42) (w 0x21c55b4dd987de 0x2b6e56d800a956f 0x255246ec48711b9 0xfcc2764dcb9b96))))))) (q (q (q (q (q (q (w 0x11e40a04ddb92aa 0x25f64be81409bbb 0x23524f2c9e512a9 0x247c5e348d5850a) (w 0x5d45e38ddd0a5a 0x377e293883f0a5a 0x12145e3891f13c9 0x27964c7800a923f)) (q (w 0x27ca313cc3d0c4d 0x540f54bc78aa6 0x15d41ec886f04ce 0xe62437c5890bfe) (w 0x14b4281850515d6 0x1d92575c1751bbe 0x5d261ec7271622 0x377c2968de1905e))) (q (q (w 0x824193452d95d6 0x194c32582ed020e 0xea42c68af307b2 0x14b441f41078a82) (w 0x2b544f945278a4e 0x249a296c829137a 0x105c2d7483f9822 0x2bae2538399081a)) (q (w 0x304620684171ba9 0x12fc3278acd0c41 0x377e0dd8b969bab 0x128425389d9124d) (w 0x37960b585269bc7 0xdbc3b24de789e6 0x37ae29388651bd3 0x149a6f6c1970db1)))) (q (q (q (w 0x5a42784def86d6 0x25526f8c527097e 0x1d526f9c39708fe 0x14a43c44df59622) (w 0x64c0ce86da9bef 0x37ee04381789bf3 0x5ec0d988ed0de9 0x23b618581750a4e)) (q (w 0x2b226fec3710a4d 0x37b437b4dff81d6 0x38060b784be9bdb 0x11f629380eb08f9) (w 0x149a701c8030f29 0x5bc2604e0586de 0x1d82703c527075a 0xebc25e4e099622))) (q (q (w 0x28ce09a8a329c17 0x17fc1ec82050069 0x37de6fb8794806b 0x1c6638c85290e2d) (w 0x21fe37a887f0ea1 0xe02706c171179d 0x2d143e24e0f9162 0x1bfc29487009c23)) (q (w 0x149c1da8a5a8e03 0x1e542948df494b7 0x6cc0bd887e8a53 0x5d429381b50eee) (w 0x1c3c3bb8dfd0612 0x5d429381af036a 0x15c40fd897690ff 0x15026facc2f0b0e))))) (q (q (q (q (w 0x14f243fc17510fe 0x149c0ba8e13835e 0x385e23d89989c2b 0xc9c3294e1992ca) (w 0x26c44d485870c66 0x5d442b85249c37 0x1f7437a485790fe 0x19944588df910ae)) (q (w 0x21fc0ba852508aa 0x149c586893d01f2 0x149443f8175089a 0x3876250814090af) (w 0x149c42b870f1416 0x215e292887f02ea 0x25f60ba897d10fd 0x149c0ba81b50a79))) (q (q (w 0x114c70487229c3f 0x149c0d5887f0a4a 0x2c443704e0982ea 0x19941c0828d0db6) (w 0x5ec43f852508aa 0x38240ba85270356 0x1bec46586f68ccb 0x38544588e050cca)) (q (w 0x149c0d5817b10ae 0x215c0ba853d02ea 0x200c3ca8527127a 0x215e586853c8ccb) (w 0x1554465c37105b9 0x149452d852712fa 0x378c49084be9623 0x2c4449384a30a4e)))) (q (q (q (w 0x5d40a08453089a 0x199643f85250cca 0x380a588c3fb086d 0x23fc29e46658cca) (w 0x21fc0ba845f1bc7 0x23fc23c8df09c07 0x1efc22f89311c06 0x380e332887f02ea)) (q (w 0x2d5a704c3cd0975 0x1bd40cb8deb1442 0x23fc22d8727079a 0x149c0ba85030a0e) (w 0x23b4402866510fe 0x149c49e8e030f86 0x371c6f0887e91db 0x23fc6248a7c9443))) (q (q (w 0xe625abc17510fe 0x13bc4ea84691c36 0x21fc4cc84bf02d2 0x6cc70f8e151442) (w 0x5d42938b570a7a 0x102c6f3853c9443 0x29f451084790732 0x2d5c48f855510fe)) (q (w 0x37dc0ba88ed0cca 0x5d433285031056 0x1c3a332c87f0826 0x5d429381ab187a) (w 0x199633288049057 0x3814293893d1056 0x20140d78664900b 0x1efa332c52702ea)))))) (q (q (q (q (q (w 0x21fc0ba85031262 0x14a62948718900b 0x116c4028df91a11 0x141c458870f10fe) (w 0x24f429281750a06 0x2d5c6fb47198a4e 0xe6238cc7190a4a 0x5d47038de511f6)) (q (w 0x227a402c4790cca 0x149c0ba817b0356 0x1c640ba853d1162 0x14f2415c527127a) (w 0x37dc0ba84851be2 0x2a1244fc5250e32 0x29f46f8880508f2 0x20160ba887f0a7a))) (q (q (w 0x14f43bb81ab0a51 0x5d429388051c3e 0x20ac44f88050e02 0x149c1b787190a4a) (w 0x19ac6fc893a8a53 0x14dc3878dfd0e9e 0x21fc0ba845508a6 0x37bc3bb88b10a52)) (q (w 0x5d40b78dc48cd7 0x5d429e887f0a4e 0x502335c5290cd6 0x114c4be866b1b82) (w 0x21fc0ba8529089a 0x26ec23f89d08cd7 0x1e5440183ed13ea 0x114c22386650cd6)))) (q (q (q (w 0x21fc0ba8529089a 0x16bc11288788cd7 0x10ac2a98a9f0b72 0x37f40b784c10766) (w 0x21fc22986650a4e 0x1e54335852902ea 0xfc45e342259006 0x296c250800b13b2)) (q (w 0x19940a0847d0a7a 0x21fc0ba8453088e 0x19ac294822508fb 0x22fa112c8030f2a) (w 0x2c54005808d076e 0x27dc2a988ff1b9e 0x149c335822507da 0x113422984470cca))) (q (q (w 0x381443f81750a52 0x23fa223ce15044b 0x5d407384471026 0x37dc112887f0a4e) (w 0xbac06844478a4a 0x11f2068c10b0222 0x6bc3ca80e71b8a 0x5d42238527044a)) (q (w 0x20bc29e447d90fe 0x6bc223847d1006 0x21fc2938175044a 0x89620a85ae82eb) (w 0x19b2223cdf91bd9 0x19bc3df447d82ea 0x1e2432d87a08a4b 0x46c3d045278f76))))) (q (q (q (q (w 0xfd620683f48237 0x14a666885d10f6d 0x1d8a1bcc86506f1 0x1bda1bcc3791926) (w 0xa041bc8df9032e 0x338c3ae43799162 0x7400c84c08cb7 0x149e08d85268ccb)) (q (w 0x1d543af89690e25 0x1e82335c72b0eb2 0x1cfc3dd8789186a 0x62c0c086da8e03) (w 0x1c666c6866c8db7 0x1bd23a7c1751345 0x363423e480380e2 0x20ae238874e900b))) (q (q (w 0xf3c39f87a10976 0x13dc498896b161a 0x310439a487f8a1a 0x1eba44fcd4f0e0a) (w 0x1df23d7c7391a06 0x63c3b848b19b42 0x63c3b548ed8f4a 0x1d9c0d186e4923f)) (q (w 0x68c3b5493b8efa 0x5d4299493d8dd2 0x247e48f87328a67 0x1f0a39cc8ed0e71) (w 0x60438d48ed9926 0x5f4396496b8e66 0x1bda0bec7150dfa 0x30d439f46f7830e)))) (q (q (q (w 0x1dc40d0870892fb 0x14c60ba85309347 0x22b24ddc18f01e1 0x27b44cc4a218622) (w 0x2c340d5881e93db 0x105c414851694b7 0x34e2542ca410a9e 0x46c6364b578656)) (q (w 0x1e2427b87bb0f42 0x30d652d8bc782ea 0x16d42fe85931505 0x267c2068a71120e) (w 0x2e4c28b85370366 0x2e5c54289990942 0x296c61ec36b06e2 0x98c1b94a5b986a))) (q (q (w 0x10342da85fd0716 0x2e4c28b8537133e 0x2f1c54289990942 0x2f1e52d832b172e) (w 0x21fe1958d0110fd 0x324c05e89bf0f85 0x9cc14c8b9d03ae 0x287443585c306e6)) (q (w 0x12fc25d898d17ae 0x1cfc3bb874f08e2 0xcac68084f70f42 0x6ec0bd850d1436) (w 0x296c43f8b0d103e 0x2c3440f81c1178e 0xe54288486b978e 0x5d45c1487f8726)))))))) (q (q (q (q (q (q (q (w 0x287631789b0937f 0x36e4382819d0dd5 0xdc44b9875094b7 0x24fc3c4832b1a02) (w 0x25ce1b5817510d6 0x1e5a5c1cd0108f9 0x105c6d2491f923e 0x26625e3ca410a9e)) (q (w 0x104c369482b9056 0x30d61b487508da7 0x241e2098417120d 0x1b4a620c4a11331) (w 0x30d2636c40d196a 0x241c2884d0998c6 0x1c0627b87009a73 0x13dc3808bc71055))) (q (q (w 0x21ac43f832b1a02 0x1c063d089730e7e 0x14a666885290f01 0x5d45128a0f13e9) (w 0x20ae2a289828f03 0x2d5a435c28519c5 0x2f3432549738ba2 0x2a4c1c50d0a1e)) (q (w 0x5ec2a04a0f80f6 0x24a430a857296af 0x28b42a0858d075a 0x143c0e08b0d1306) (w 0x15a430e45738a1a 0x6240784cd18c96 0x15ce1b485729a9f 0x26da6d0ccd10975)))) (q (q (q (w 0x2a1429349b78cca 0x1e043dd452789ee 0x1d3c39f46cb8d96 0x2e5c4f687268f03) (w 0x15024f6c7a109ee 0x25cc3c44da588c2 0x1c043bb87bf0cee 0x19bc365497382ea)) (q (w 0x143428785730f86 0xcac68084f70a4e 0x1e2438087bf0f42 0xdac4be452792e6) (w 0x13dc2938bc70f76 0x149e4b987890f42 0x1f0a2b9c17513d9 0xdac3c045258a4a))) (q (q (w 0x15041e684bb08e2 0x13dc2b981c1161a 0x25cc3d0832b1a02 0x34c423e45278a4e) (w 0xcac68085270f5a 0x1e2438087bf0ba2 0x15ce4df86f48a4f 0x1e72365c1810ded)) (q (w 0x138237bc77b087e 0x7142a044e182ea 0x62c372470188c2 0x1ff23c0c7670e5e) (w 0x268c3d24973875e 0x268e20985f692fb 0x1db438e81810e69 0x2f431149ed9a42))))) (q (q (q (q (w 0x42a690c4bf169a 0x1fa26dcc0c901c6 0xc2c17d47e982ea 0x1d3e32f874e9b8f) (w 0x373e3b5819b0e35 0x1db220ec41d1055 0x2d720cfca5b033e 0xeb451c84c1003e)) (q (w 0x7246d2482b8a9e 0xb2c40c8bea94b7 0x345e68b87669b4b 0x1dda665c1751995) (w 0x332a6f0c7c30ce6 0x1b4c1b682731c1e 0x343c6f085270eca 0x144c5c9817b0a2e))) (q (q (w 0x1c544b4872c9997 0x9cc47687670ee2 0x332c0d784f70da6 0x144c28b8b9302f6) (w 0x1d4c1bc86e09997 0x3bc1b8836f0ea2 0x93c12385f886f3 0xcf404b805700d6)) (q (w 0x282c335836d067e 0x15a44ae846506f2 0x12ec4cc8b4b017a 0x20a461c8621097e) (w 0x332c1cb84a1094e 0xfd45cb852709ee 0x25a439f406b8a26 0x93e3c487270f76)))) (q (q (q (w 0xde60ba8de10cd9 0x19ae37c81930e21 0x19aa1bcc52906f1 0xde20bec17d0d96) (w 0x29ba035c06b1a1e 0x37845c14379920e 0x1ac54283790f96 0x1f8c387466b972e)) (q (w 0x17b2365c17b035e 0x8442db84df083a 0x1cfc08c807904b6 0x1ed460182830d96) (w 0x1e2439387c30eee 0x13dc4cc84710f7e 0x1d441bc87cb1bc2 0x105c206866b109e))) (q (q (w 0x1ac5428c410a2e 0x2e4c0ba8b970a26 0x2e5c2898a851882 0x6043bb406b80d6) (w 0x1ac3d043798e4e 0x1076293876480d7 0x1ae03584df86ce 0x16de0ba8d8d1a6d)) (q (w 0x1d92335c3670ec9 0xc2438546cb86da 0x13dc6f4824e8fc7 0x1cfa483c7a10a4e) (w 0x1d4466b8789160e 0x844139896984c6 0x2b5461e85b50da6 0x310428b84171332)))))) (q (q (q (q (q (w 0x144c5cb8907150a 0x29be0ef86ec8a27 0x2c1e57488bb0edd 0x144c3fcc7f9124d) (w 0x310456a8517082e 0x1ac4838a851332 0x319c5ce406b972e 0x241e1b687588a27)) (q (w 0xe62542c4a11b29 0x2e0e286850f14a6 0x343c1b885210e55 0x1d7c5c1875b0ea6) (w 0xdb4293806b0eaa 0x5d449f866c8a43 0x1d9c4df86e2987b 0x15ce2b98788937f))) (q (q (w 0x2e0c3a88c631879 0x14862908d0f00d6 0x5d43a88c630cd9 0x16de6f085b69707) (w 0x16da5c1cde11705 0x24c456145b78a42 0x1baa561c50f161a 0x24fc38c4c3d8fa2)) (q (w 0x5d426e471982ea 0x319e1ee8d8b09bb 0x16dc5618d0f0e31 0x14842a8882900d6) (w 0x231411e452189be 0x1b2c5c1423d91de 0x1eda2dbc5271a1e 0x285c5864719887e)))) (q (q (q (w 0x143c4c18a2d0c2a 0x79466c49838a1a 0x188c4c6880c83cb 0x1b2e29386ca942f) (w 0x2409482310685 0x28b60eb8ae1173a 0x3f4071882502b5 0x28b40e8832701fe)) (q (w 0x129c30b85110832 0x15a41b78da10ca6 0x2a4425f898d0976 0x1ac4c186cb0eca) (w 0x1c62412c5b70a4e 0x5d4214842707ba 0x75c62c84c08e33 0x192c4a6864f0ad2))) (q (q (w 0x2c1a1836f0442 0x13dc4da4a2d904e 0x75419349b582ea 0xd0c118894d0c9e) (w 0x1452180e9136a 0x122430d8615145a 0x1d94687882508e2 0x149c03585b70d96)) (q (w 0x23bc1c089be904b 0x8242888413015a 0x194c25382ff0562 0x1eb449f8d43129a) (w 0xdbc570875109ee 0x56429387650b1e 0xd741ad81d702a6 0x1ac4c18765104a))))) (q (q (q (q (w 0x1b2c2db85270a42 0x20965e18a1682b3 0x88402b806d0e31 0xe6c413882503ae) (w 0x14a43d68b5d1352 0x1d943c48b250832 0xee459e44199306 0x20a42888419000a)) (q (w 0x16dc4c186cb02b2 0x14841fa806b0a4e 0x1eda0acc4df0f42 0xfd63b887af0506) (w 0x6ec20cc3cd0a81 0x11c431185130976 0xdbc1fa83dd09ba 0x1e242a8836d0ea2))) (q (q (w 0x5642938765161a 0x13dc0358d0f0a42 0x1c665c087768b6f 0x149c3b283670b6d) (w 0xdbc63383f48b6f 0x1e2436587511a1e 0x21fc293876509ee 0xd9c29081590b6e)) (q (w 0x241c1fac5270eca 0x1e439945b78a4e 0x1dac141836f19c6 0x1e6429387590ef6) (w 0x1e742db874706ce 0x14840ac83f50eb2 0x36a433641598a4e 0x105c206884e87eb)))) (q (q (q (w 0x1eb44dd873e8a43 0xa0468145b78eee 0x1e243bb87b50e7e 0x207c3a881bf0dea) (w 0x2c341b3836f1056 0x1ac365841d02b2 0x153c415852c8cdb 0x1d1e0c587368a5b)) (q (w 0x77c3d7c30b1269 0x1ddc3da87c31806 0x1f2c29287510f7e 0x564365866d0a5a) (w 0x34e2296c41d06ce 0x14b45e3887f1882 0x16dc3c4466d82b2 0x107427b836f0f7e))) (q (q (w 0x10741b3852d0cda 0x6fc2e188868a5b 0x207c41e8c9b0ca6 0xd0a2dbc9310b22) (w 0x54c0a781bf047a 0xd741a1414f99ae 0xfdc2e58243025a 0x12ec30a89f3139e)) (q (w 0x15041e983cd0c96 0x1d444c1850f029e 0x143458685b706de 0x1ac0ac841d06da) (w 0x12ec6ef8418829f 0xdbc0a78cc70a26 0x564296841d161a 0x53e20e836700d6))))))) (q (q (q (q (q (q (w 0x2f1c2938d0107e9 0x5d40a7893f02b2 0xbac54c8c5e82a7 0x24fc66b8b0705fe) (w 0x2a0c0eb862f0c9e 0x164c108833b0682 0x17142da827306de 0x105c20986d30bee)) (q (w 0x14442908751081a 0xd760ef87b0847b 0x16bc4cc8615124d 0x105c296806b047a) (w 0x31042888153081a 0x5640a7887f178e 0x53e69887ac80d7 0x1502035c4df00d5))) (q (q (w 0x1b720a9c4610366 0x1df20acc711032e 0x1b6c0ac41b39a2e 0x26646208bbc82b3) (w 0x175c3dd423d80d6 0x12c220cc78907eb 0x5d429a441d82ea 0x12c60ba84e288c3)) (q (w 0x12da25ac1750969 0x5d425944b782ea 0x137e0ba84e48967 0x109a212c1750849) (w 0x5d4211442782ea 0x10a60ba84288847 0x27a2058c1750161 0x5d401f44e382ea)))) (q (q (q (w 0x13960ba89ee807f 0x25e2287c17513bd 0x5d46ce452182ea 0x19841ed84b082eb) (w 0x14b647f823c8a4f 0x2a82190c5930641 0x11c420e45358636 0x171606c84b48b6f)) (q (w 0x1bd2336c4710965 0x171a365c78900e6 0x18bc0eb45c78546 0x18bc53a47118daa) (w 0x1644124864b0ca6 0x12da3dbcc9b107a 0x32d42fe482588e2 0x18b44e348278b86))) (q (q (w 0x2094256482b949a 0x40e0e58103095b 0xc9c256c2eb0959 0x37c1d081030376) (w 0x18b4327894d0e7e 0x36425641038a7a 0x40c0d7870f064e 0xe84232864f129a)) (q (w 0x1e543c489650f6a 0x386431685391056 0x293429e839511ce 0x93c3d041038f82) (w 0x17dc3168ca0849f 0x261441444ad8c96 0x8444b448258cc6 0x1b4c139824f0b6a))))) (q (q (q (q (w 0x20941cc899f081a 0x1e5427b87890742 0x1ed43e08103161a 0x188417f8cc8849f) (w 0x2b5428b862d0c9e 0x1cfc127899b081a 0x161c2bc8b0d0f2a 0x93e3e08103095a)) (q (w 0x128432789250c41 0x33cc3c4482b8c5a 0x20ac1cc840d1336 0x93c0d783710ea2) (w 0x15e42c985870f6a 0x1e5408187c1095a 0x93e3e087b70a82 0x1ede6ff8ab70015))) (q (q (w 0x1284413899503ad 0x46428b85270c5a 0x13dc3db873f1822 0x12b42c985410fe2) (w 0x93c0358147172e 0x1ede3e081030f42 0x46412d85a10961 0xe6c03681710e7e)) (q (w 0x1b4c218843304e6 0x1eec5d3839913aa 0x198c33087b70aa2 0x15e4129854109ee) (w 0x2e5c25688530b0e 0x1e84127806b028e 0x5c62f087c10206 0x6ec2c883a70069)))) (q (q (q (w 0x12ea01acb0d037e 0x149a256c92b15aa 0x13dc1b8873f0232 0xd439381710ea2) (w 0x1f0403585410fe2 0x149e081824f0f42 0x72c00580e31591 0x10cc4808bd10112)) (q (w 0x1c9c0b887510a4e 0x1ac2a087f1006a 0xd6081824f0f82 0x192c2bc88250f69) (w 0x1e543da83a10c5a 0x24c470c878912ca 0x1f0401a845f08a6 0xe8425b40358206))) (q (q (w 0x80c12481d682e3 0x18bc22f8c9b107a 0x23fc2c8864b0ca6 0xd608187c1006a) (w 0x93e3bc89c30e5d 0x149e3c789c30e6d 0xd42c88af3103d 0x20a42e185508b43)) (q (w 0x2bcc28b85fd0b0e 0xa8c36981c10a6e 0x93c63485268ef3 0x10e41b4875117ba) (w 0xadc1b585c30bfa 0x18842a8879505fe 0x259425088290c9e 0x207403582a30c5a)))))) (q (q (q (q (q (w 0xc8464681d70ef2 0xe6408187c1006a 0xc840eb82a30da6 0x40c01a8c8d0b42) (w 0x168408188ff0f82 0x2fb4540864e8207 0x17d42a0424f870a 0x109461445278716)) (q (w 0xf6c108866304be 0x17bc4aa84ed0b62 0xe5c25188c50872 0x23fc52688e70a72) (w 0x194c293838d0392 0x1d441278a550c9e 0x180c2a9836b06d2 0x326c6f1424f8206))) (q (q (w 0x93a293c389070e 0x1092127c52718c2 0x17bc4e7452787b6 0x11d425b45a188b2) (w 0x1e3e12787a08ef3 0xe6c4d8860d0add 0x19842c38627096e 0x11d40da81c7095e)) (q (w 0xf6c26e47b78206 0x2fe4473892b09ee 0x11d43db84b70736 0x1c3a3dbc1030cc2) (w 0x1cfc3c787b701ae 0x1e5406bc1c7036a 0x2b541b48b308f1f 0x29340038009047a)))) (q (q (q (w 0x161c25184911262 0x7240da86530c9e 0x1b4c28b423d94aa 0xe2411e47b7949a) (w 0x180c127878f097e 0x128c57b423d8206 0x180c12780bf0922 0xefa3c7c23d0206)) (q (w 0x263425d8a5515f2 0x35c3ca81030c06 0x2bac57b48258f1e 0x24c21989d507f6) (w 0x26341b480ef0012 0x8f40e481c7036a 0x93c0e08b970f1e 0x114c4738a6d0aa6))) (q (q (w 0x1e540818603104a 0xc3417d40d781ae 0xc361f0882c847b 0x1d423c7c2710ea1) (w 0x13dc299482586e2 0x213e1b687509057 0x10d2480c2ed064d 0x1644552490780fa)) (q (w 0x17fa492c6530c9e 0x9244b149358b22 0x170c5da496993b6 0x260e0fc8a2a92f3) (w 0x11f24cac07f141d 0x329c12e49b58bbe 0x26fe2e8847c9377 0x271e02d812502b9))))) (q (q (q (q (w 0x31324efc1d30b35 0x27be1ed89e980f2 0x259a2a1c1c50a85 0x8445a34a17899e) (w 0x234e2e988d29457 0x13ca516c4390845 0x61437e4a75826e 0x2a0e58d84369503)) (q (w 0x12da548c443084d 0x11d426e4a998736 0x2a8615f89c289bb 0xd43018a6b11cd) (w 0x2a9649f87191bc2 0x266c3d083db09b9 0x29b4552859111fe 0x198422988e709ee))) (q (q (w 0x378438c80350c06 0xfda26ec795127e 0x6bc39f4aa5881a 0x24fc06c80df0e1e) (w 0x1ed41d08541096e 0x13743c4860314da 0x1e543d084750a72 0x24fc6f08719006a)) (q (w 0x36452a88fe81b3 0x24fc01a86030a72 0x1d4206ccde10e32 0x261c4e74ac384ba) (w 0x29b447f84a70aa6 0x13746f080350c06 0x364498845f08b2 0x109a575c93f0e32)))) (q (q (q (w 0x10e426e87890cc6 0x7646274af781b2 0x31842ba82ff15f3 0xe6c3ca8de10b0e) (w 0x119437a807115ee 0x1e2449f871901b2 0x2bdc1d087b509ba 0x13743c4879500e2)) (q (w 0x1c6406c84650dea 0x18cc53f4b07927e 0x161c4d88c610aea 0x37841cd83a10f6a) (w 0x24c426e87890f2a 0x29fe49f871901b2 0x1b2e1b886cb0ea1 0x1cfc0d78a7f15ee))) (q (q (w 0x36423284dd160e 0x24fc575853d0e32 0x281e50387a094ff 0x15e42c389c90f69) (w 0x1e546f080350cc6 0x24fc38c84dd0f12 0x25524e4ca7f0f76 0x13746f088ff1366)) (q (w 0x364498845f08b2 0x272453f893f0e32 0x10e426e8789140e 0x26ce53f87bb01b2) (w 0x26cc1d089ad0f69 0x117c53f85551392 0x1c6401a860301b2 0x1e243ca893f1bc2)))))))))) (q (q (q (q (q (q (w 0x119436540d989ba 0x1cfc38c893f08a6 0x198c1ee842500e2 0x1e2423286f50872) (w 0x29544cc84790f42 0x24c422980350c06 0x378406c893f0e32 0xf744e787ba87bb)) (q (w 0x266423c84a3130e 0xd43018a550aa6 0x114c22c8de101b2 0xf7649f87191262) (w 0x1cfa26ec6631381 0x12ec1cd84dd02de 0x180c1ee8a5f097e 0x10e46f080d9006a))) (q (q (w 0x114c3c484650dea 0x31021eec93f0e32 0x24c41ee853d14da 0x180c06c8a5508a6) (w 0x1c646f0893f006a 0x15042508e0087bb 0x36449f83dd0a72 0x29b455a852c8d97)) (q (w 0xd43018a550a72 0x3646f0893f0e32 0xa7c607498787ba 0x75462c875100d2) (w 0x1b2c0e5832716e2 0x12fc32780ff12c2 0x198c1cb84a1094e 0x15e43da8b0f0a82)))) (q (q (q (w 0x12b41cd8a6b0b26 0x36452a8a6d0a5a 0x1c646f080350c06 0x1a649f83dd0a72) (w 0xc7444380910395 0x24a256c0a103aa 0xc9c0eb8c85052a 0x72a256c0a1095a)) (q (w 0x754157809110b6 0x284327863705e6 0x28401b8987095a 0x1edc1cc89d50866) (w 0x150458788ff00d2 0x164c536852d0fe2 0x29541ee853914d6 0x24fc01a860301b2))) (q (q (w 0x29ca048c7191bc2 0xabc25f81d501fe 0x21c04484910396 0x10cc05080910012) (w 0x1a41cc87b713aa 0x23fc535852d0b26 0x150429c8b0f14da 0x180c06c8a5507ba)) (q (w 0x24fc38c8de1006a 0x27340028bfa806b 0x37c3bc40698462 0x28618e81d68123) (w 0x22e41cc89db1371 0x164c56740d99692 0xbce15f8760855f 0x236a157c2af0ca5))))) (q (q (q (q (w 0x161c4d643dd8612 0x18de2c98ade895b 0x11f226fc12109bd 0x202432d46cb806a) (w 0x1c662ea87a48cb7 0x1de62d7840b139d 0x313a3dbc18713b9 0x344c3b348098616)) (q (w 0x14a42a787ca90b7 0x25860c08716927f 0x215a4c3c4570bf9 0x117405649ad903e) (w 0x179c23049b380ca 0x5722f3c6470702 0xedc00549c18192 0xc6e18d864c9393))) (q (q (w 0x240632589010ca5 0x2caa4e6c2830f6d 0x1fcc219843507c2 0xb3e06282ce940f) (w 0x11f2539c5cd08f9 0x7dc2c04a7f8b9e 0x16060dd89ac83ef 0x11f24abc30b12ad)) (q (w 0xd9c01a49ad8bb2 0xd0c51e84f2956b 0x2b3e2ee847c947b 0x2eca3fbc5dd0fed) (w 0x2b7e3f0854f079a 0x13d44a7848b13f5 0x129c3f949fb951e 0x4cc06080930c42)))) (q (q (q (w 0x10dc4fd84e90016 0xcfc31041338862 0x295c1cc8bdf094e 0x4cc046801b129e) (w 0x104c21b89fb09d2 0x23bc12e41338862 0x86445149fb86ce 0x7644fd825d04be)) (q (w 0x1d44227894f19f2 0x12c5ae8409151e 0x4cc002804d00fa 0x4ce21b806d0862) (w 0x86626284c70d59 0x23fa4fdc3750d95 0xdac01a4aeb88be 0x1af42a6856095ef))) (q (q (w 0x6060c088c88d7b 0x1daa201c4030b7d 0xc2c3a945bf92d6 0xe0439648c98ec6) (w 0x35043b6496b806a 0x9361268958960f 0x171258dc9c30e69 0x16ac11945c5899e)) (q (w 0x8ce1388ab10486 0x11da435c06f10d5 0x11de25a84b7092a 0x14c206cc5c101b1) (w 0x11c454c4b318992 0x8ca59ec4ed086e 0x261c21984350ad6 0x115c14f8085188a)))))) (q (q (w 0xfc411485b88467 0x15ae06f84b6853f 0x2ce25a3c1c11039 0x746bf4b398752) (w 0x251c5e783ed1bb2 0x2e0e1f68cb09703 0x353a208c40b0821 0x6dc5d54bb389ee)) (w 0x2ef62bc8d109757 0x10925e1c3ed0f99 0x199c330853309b6 0x2fee3308532978f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224851335921670),(7,10847144907794660253719),(22,7416311777694326096007),(26,1572993),(30,737845512785097024938428432422),(31,2231327526893942601917421891158086),(51,544755279439118145865691332752),(52,70730646913613844503167147),(53,1094496220117393614),(72,517963990765715487),(75,927837191354318991),(76,117658348617879),(80,1121498023584923801),(88,102158438020457321854566470),(90,8117414157133615882380),(104,64078972100324597892792456),(107,9187564039925564448897),(108,75264524660117768534352077),(120,508960090381475872),(122,508960090113040416),(129,1121528813466951794),(131,9187519003930297753801),(141,119857236893723),(142,1751932692720738310),(143,136904768495793),(153,601708682713224841146840694958),(159,981886983952629915),(160,123709286916303),(164,15287927286549306779912201321480167450),(167,16107962497),(169,123708548309137),(172,711654512695713825),(184,463918595878543382),(186,316949526463956654769092100128),(190,864778000343957537),(192,4722659249284775665693),(204,864776900026572833),(207,1008911879848984609),(211,1121528813870399654),(216,1013431426086076573),(217,8265069192108703334433),(222,869295894763380881),(231,222104838832168),(242,1121523314097250473),(251,33853797224871843798065196),(268,1837521980254511180),(269,32038452888361113923944458),(274,1058470171273437386),(281,1085481322133446801),(286,22542538711062),(290,1121528813870096557),(293,4462605538907061055616509398958228),(294,130307833176253),(295,9187564039927309541505),(296,8892389092256384262289),(298,499930348252422166),(306,71335294263840300300902575),(317,1598813605334491183),(327,33851841631294956146851856),(335,1058470171138973835),(343,1121528813937361065),(344,8855301948225745174700),(346,8855301946026721869968),(359,133055068405939),(360,134704335896755),(366,8523413693780991524998),(367,316949224269426764457884352584),(377,1080966172868739123),(390,8523382168583667310797),(397,1121529913448865973),(400,136905372475561),(404,136352328261805),(426,2250764014361208225820),(430,1080990361922691111),(431,106115557032093),(444,105563585519647),(445,851250702679736368),(456,216059672625224),(462,436896997912944662),(494,517949695235137558),(506,15704383567),(508,8634062630277010899082),(513,4132561606105499009064),(516,1094503917571096746),(520,7564079388915934544008),(524,15705161839),(526,48384350765126),(529,495439944778072134),(530,495439944778072078),(531,495439944778039310),(532,495439394686681102),(542,544988886527975456),(547,702645114417717281),(557,123709286916241),(560,576514084523606048),(565,1080987069898670224),(566,1008923428546789520),(571,102158438020456770957393938),(574,8590934126),(588,2474751112015460766047508294369320),(590,112434824135641616947281972),(591,1058470171944542378),(598,75264524642109967228846280),(600,549489738181591066),(601,48384350765078),(602,48384350666774),(603,47834259308566),(622,4759620302422661128209),(623,4501415426636164587551),(624,549489738181656602),(625,70376462598235),(626,544988887132012576),(639,1837521980522823709),(640,74959230563730791508213790),(647,70376127029307),(649,968389380619354264),(650,7637843847213575487627),(653,4243188036150737166358),(654,53332152991769),(655,463924643528040495),(656,4058720588815631785998),(657,4501523517975896342554),(658,16644964481),(659,914291202865094670),(660,131957100494959),(661,544983389170819097),(662,8486515705333017067720),(664,576514084792107040),(665,576514084792041504),(666,136903493427381),(673,1013430876397314193),(677,20273039402794236940187270647537549352),(686,36876480749339332015874098),(693,47834259308575),(694,124807925784691),(697,7600707147089931108384),(702,36573880323514957748928556),(703,123709756686541),(704,132506251927705),(706,59822440080460974918917804697818824742),(716,9150634525731381903510),(720,596758131924656327539518218446),(722,1089992620221554834),(729,8670987641972487217325),(731,116004383023174),(735,8043645194137707954209),(738,66526292525081),(739,9187564032779745763501),(740,1085496168627437740),(755,316949224232501751111798423584),(768,596758434119136615022704508942),(774,1103506711463747666),(775,8194395573819109755978889587687464),(776,522480784801194043),(787,117658348617751),(788,1085494517279621265),(789,162181455118376),(795,136905372278937),(800,1085496717980950733),(806,1121529913448792245),(813,8634112156668168364046),(818,14429577351),(820,123708950970525),(821,1581114),(822,116004383023126),(824,133055269396603),(829,8892389113150192607367),(830,8486466158039661658246),(831,222652312666118),(832,213308745809960),(833,224853617901608),(835,216057524879400),(836,218256548134952),(837,220455571390504),(838,3187043),(839,1085491220019675281),(840,990912328437547147),(841,3186987),(843,218258695880776),(845,8892389103803269775531),(846,3186995),(848,4058576456033222516753),(849,508960089509019662),(850,213310893555784),(851,3318099),(852,222656742391880),(853,414381198463688735),(854,224306009833544),(856,1044962122310992040),(859,508942495175229478),(860,48384350666783),(861,950357939344203914),(862,122105714134180592530284614),(865,36271907132035531643879464),(868,1085495617529675945),(869,12885901422),(871,936862535436583047),(873,132505983885488),(874,9003105606939157643476),(875,48384350765087),(877,702640711069343775),(879,864786795631353905),(883,123708950970513),(891,8855419053355559501905),(896,123708548259985),(904,616567590146571189319584022696),(908,1053965465556934752),(914,9150287705671201398812),(916,12952387614),(920,1013430876330533009),(924,8634085138376321482785),(928,927847088032440384),(929,1040455773166624934),(930,986403230916862106),(931,8486213898726973644817),(932,1035951066040360999),(933,131956831797359),(934,131957100232815),(935,414381199000559647),(939,9150593984536695742522),(948,8486466157489234174016),(956,8707921672962785812686),(960,7600923336367873310753),(962,1022377595465416742),(965,981902372550991895),(966,1117015867252736089),(967,792727004046802990),(968,9150666047630171045977),(969,128648968003659),(980,4722659249833927499793),(981,1117015863091470423),(983,601677549183530000712804605990),(987,576496489652805657),(994,133605361377478),(995,8264925050529462878257),(996,4169428084752130891850),(997,131956832059503),(998,113813011112078),(999,4058499894839557218321),(1000,4722659247634904252433),(1001,495452590436827183),(1002,9150621011627119288416),(1003,6420237140058287759494),(1004,1058459725644046478),(1005,1058459725644292241),(1006,4722875425365424341009),(1007,8264979067335235330075),(1008,1094503917638443206),(1009,1080947480969355321),(1010,4722803380417380745247),(1011,436897547735801887),(1012,70376126898235),(1013,66524815966246),(1014,1058466873409683663),(1015,74962330121229603585056975),(1016,118211460325511),(1017,116562259992721),(1018,954876934080757899),(1019,56628070441002),(1020,5050921702712615728929378366210248),(1021,8855013651870774583328),(1022,118210788794503),(1023,128657491705979),(1024,131957100691567),(1025,79170139054095),(1026,1053968770467364986),(1027,123155973406778),(1028,544983388030025759),(1029,1008911880251637793),(1030,1094477525801844870),(1031,1117026313418776754),(1032,8486488679886492393677),(1033,118211527385238),(1034,4722911480553876947000),(1035,8892366588004559020166),(1036,102266997989522),(1037,106115288629401),(1038,132506252337312),(1039,132506252288160),(1040,4722803382616404000799),(1041,707150362641645626),(1042,1302574),(1043,1085496716772851885),(1044,133605831188693),(1045,995365892903272480),(1046,1040449725382910154),(1047,1013431426891784399),(1048,4464575989931483717654),(1049,896276805899272239),(1050,986404330562715795),(1051,7084265876919165763648),(1052,1049465171377447046),(1053,986402131404865678),(1054,1121528814205796553),(1055,9187568551774012547272),(1056,120407194820742),(1057,129207784546474),(1058,63225878331414),(1059,963857192078991494),(1060,1085495068646342832),(1061,1117015865775882297),(1062,4169459600052776591377),(1063,1531950),(1064,1094504467595583658),(1065,136904834941030),(1066,968388282987126926),(1067,123708481208477),(1068,123709084794958),(1069,1117005970171084857),(1070,121508719665298),(1071,62871780463815627174445190),(1072,990912328639307915),(1073,1080992564033478686),(1074,85766269542459),(1075,927847083804196911),(1076,66196252509633430609363084),(1077,508963385896067089),(1078,118211795402899),(1079,1085494517749588166),(1080,9150670557278186635437),(1081,16712007737),(1082,1053965469784858720),(1083,129206173802669),(1084,131957301846188),(1085,1080987070167130256),(1086,1040445877024571527),(1087,123160135155913),(1088,4058747592819062595601),(1089,549502380484812826),(1090,132502963200105),(1091,7084382987553988771984),(1092,1035947767102824487),(1093,549502933931933755),(1094,968387732895285383),(1095,7674750867052342616200),(1096,38689795687284131097862161),(1097,118208171532426),(1098,113808983597127),(1099,770176012574310414),(1100,1040445877024710791),(1101,2176945508470663233542),(1102,30788875968537),(1103,1008893188151312417),(1104,1117021363334103097),(1105,8855274904080005603375),(1106,936862532081139847),(1107,35736678244374),(1108,1008927826727501980),(1109,12012945430),(1110,1040455772024537110),(1111,797207507151290400),(1112,8265069192108837552161),(1113,711647911263723535),(1114,56628607311894),(1115,576527280542253081),(1116,132505379938511),(1117,495452587014045710),(1118,129207784136843),(1119,1058466322848465038),(1120,129207784038539),(1121,986406529451647123),(1122,927828394320977935),(1123,544971292194111505),(1124,1116998273186873401),(1125,8523413693780991402118),(1126,63225878478886),(1127,864777997994369054),(1128,1121530463943221474),(1129,508932599234945041),(1130,4169459613245372506126),(1131,30789681274905),(1132,66523809177625),(1133,63225878478870),(1134,990912328974688403),(1135,1094495670428672202),(1136,1103514963975757970),(1137,1085497268072161425),(1138,123709756661920),(1139,132506252443855),(1140,118211795427475),(1141,1058466323049865370),(1142,136343804313632),(1143,1080969473349263407),(1144,136352327991353),(1145,1040445877025054862),(1146,118211393167510),(1147,1094495120404332698),(1148,1040449725315760270),(1149,1058469622188712090),(1150,114363102093451),(1151,123709890977992),(1152,1121523863450353816),(1153,968388282987135177),(1154,120410952876179),(1155,936862535235281035),(1156,4722803379867624931353),(1157,1013430876397363357),(1158,8892393616749014556841),(1159,120410617782426),(1160,121510196510920),(1161,136905439903956),(1162,118207903088787),(1163,4058639506978097152017),(1164,120410953392278),(1165,8670987648569556943002),(1166,495453140528414767),(1167,8265123235304366096417),(1168,123709823377559),(1169,16710967353),(1170,1121528812528042168),(1171,1121530463741853896),(1172,136903225057464),(1173,1085491219147604166),(1174,58337054090517623562469515),(1175,8302003221998886633617),(1176,132506252378321),(1177,128107333427404),(1178,1121528812326690992),(1179,15101173920),(1180,56628204658710),(1181,8265069192107898028065),(1182,8043645186437167136801),(1183,1094506666081763439),(1184,133605361377430),(1185,133605831123122),(1186,1094498968963555482),(1187,1058466322915647686),(1188,1013430326775750810),(1189,4538335941879778246681),(1190,16712106153),(1191,127007620407462),(1192,1099011915513651410),(1193,4501275802401184669725),(1194,8634067138824709456076),(1195,66524816048160),(1196,130307833176236),(1197,1085497268139204777),(1198,1085496168627699916),(1199,109412682498185),(1200,7600761162795520892959),(1201,1121528813870252208),(1202,1121529914053157077),(1203,72845455022300008735309849),(1204,1121528813870252205),(1205,7084261323835139424286),(1206,64987548258139110620332170),(1207,711654513233231905),(1208,8892339564757392293904),(1209,118210990121095),(1210,936862535235395729),(1211,1121528814071316649),(1212,9187564045425672847533),(1213,1085497818096238760),(1214,8634085138375918829601),(1215,71637378225854510466957447),(1216,55616491349509745386070151),(1217,36271648864101102483046444),(1218,1022377595532795974),(1219,1085497266461343889),(1220,6862999541770848927915),(1221,1058459725509836934),(1222,14430126215),(1223,114363102478471),(1224,932356186828890247),(1225,968389382498762887),(1226,87420973490319),(1227,1121530463808970936),(1228,1035946125889749192),(1229,8486466158589753508040),(1230,4169450602749730758703),(1231,15906644173),(1232,130307229122760),(1233,1085497268139434189),(1234,9187559539076058734792),(1235,4317051569790144544820),(1236,136904701657257),(1237,73450914556265487358607560),(1238,70376932335663),(1239,1040455772629491847),(1240,136905574195431),(1241,72845344589573134576918664),(1242,70376932106287),(1243,64987437370481044064665735),(1244,8671005660219488985293),(1245,33247636984912972460941326),(1246,1117026313418997970),(1247,70376932384847),(1248,66496823744058005826723980),(1249,47832514314271),(1250,986403780672577675),(1251,66496823753066854013345931),(1252,1040445326731919498),(1253,9003002017000365203609),(1254,4722875425364820353049),(1255,8707921672962785788108),(1256,8670983144970466771151),(1257,127558852591655),(1258,15101173963),(1259,123709286867144),(1260,127008023134415),(1261,1121528814205984976),(1262,576496489652813849),(1263,1117024664621220021),(1264,851246854389039136),(1265,1085495067505336481),(1266,936862535503724682),(1267,1094498419207758029),(1268,4058639521273291857951),(1269,67077793390671),(1270,1008911880251736097),(1271,7489873533320496013343),(1272,517946396498976793),(1273,1080993118353596618),(1274,8966198612941531087050),(1275,8855495625552529318092),(1276,14430027799),(1277,8188182593),(1278,7674777891399758135430),(1279,85222285721734),(1280,113813011087375),(1281,1058466322848006215),(1282,968358042658816138),(1283,8523382166934332252302),(1284,127558852821031),(1285,118211594150041),(1286,1022384193340588082),(1287,716152614832693382),(1288,1089990971021230278),(1289,1089998118048161993),(1290,1085494518957662409),(1291,72845455022299458979495961),(1292,1040449725651320982),(1293,8966203116541158547657),(1294,1121529914053157045),(1295,132506990485680),(1296,8523413684429370105878),(1297,1085481872358776937),(1298,9150679564477508780242),(1299,1094504467595583690),(1300,14429634631),(1301,129199931744299),(1302,941312800562167878),(1303,851282595832750218),(1304,8966104026352293486731),(1305,1058466873409265803),(1306,1058466873409495179),(1307,1094498968695120058),(1308,127008761258150),(1309,508942495175147545),(1310,4746628607067401888468273053663386),(1311,1067481768171782315),(1312,73450951463264434129682638),(1313,127008022642823),(1314,554007083314774038),(1315,118207768879242),(1316,63475173277808086433841299),(1317,8929215044004330766538),(1318,132506252443860),(1319,8855495625551522644155),(1320,1089990971021205705),(1321,1085496168560730313),(1322,136905439977673),(1323,121510733349021),(1324,127008022716551),(1325,123708548587665),(1326,508942495779250208),(1327,1121529364297343187),(1328,1121523866068074683),(1329,1085496717980852429),(1330,1121528814004502732),(1331,71032730754029767500349595),(1332,1121523315976560841),(1333,136905439903965),(1334,1121529364297343197),(1335,1035907082286850064),(1336,8892389116998885998797),(1337,70376932384875),(1338,990912328102273183),(1339,136904768495769),(1340,1121528813870399662),(1341,1094495670428213395),(1342,136905439715529),(1343,70376932384871),(1344,7084234306634415071249),(1345,8634058125027579117706),(1346,133605495578802),(1347,132506721067057),(1348,9187573052624995147950),(1349,12416606363),(1350,130306826453197),(1351,986403230916870298),(1352,4169459600052776476686),(1353,53199119357155448965939336),(1354,8892398125844723564721),(1355,9187573052624927908041),(1356,109407246106646),(1357,128108205932745),(1358,1094495670428688586),(1359,8670987639222433071242),(1360,517961789863297055),(1361,1058459725174284427),(1362,995415378242396298),(1363,932325396946477190),(1364,113809252556943),(1365,616566986089566315569118585039),(1366,127008023118031),(1367,986399382491603098),(1368,114363102224523),(1369,1040445877025063113),(1370,1532033),(1371,1058460275534192779),(1372,1121529913046376658),(1373,1121530461661241528),(1374,5903674262249740066952),(1375,1094495119531794579),(1376,1058460275534569670),(1377,783686811523530766),(1378,9187564044874642219212),(1379,1085485721589465289),(1380,133605092409491),(1381,9187573055923731357870),(1382,102266997989527),(1383,70376932302895),(1384,103916332540050),(1385,1085497268072095913),(1386,121510196502728),(1387,9187564043226314367183),(1388,1040445326933483655),(1389,1040449725315235974),(1390,1044962120431968425),(1391,73450914556265487023046834),(1392,136904701190297),(1393,130306356682952),(1394,66499000662499239999717418),(1395,5903674262249538740366),(1396,7600923336362504347663),(1397,1085491220087267537),(1398,118211594543305),(1399,1094495120404373705),(1400,134705007132872),(1401,136904768495777),(1402,10133897266),(1403,1302657),(1404,91815059849247),(1405,1022377595532795942),(1406,74962367014719950362837190),(1407,116008611299462),(1408,116009685147786),(1409,118211392749703),(1410,32038674276311596202786826),(1411,8265006119717513207839),(1412,508942496047685664),(1413,1842004685268148230),(1414,123709890822301),(1415,123709018407069),(1416,70730204160229230425260170),(1417,932356186829086859),(1418,120960977551507),(1419,1044962122311000233),(1420,1085496716772876464),(1421,8264852966545400725554),(1422,1013430876330262673),(1423,4722875446807444717585),(1424,62871485144761566481203340),(1425,981899631557959818),(1426,1121529913046163637),(1427,544755278406032920444406988938),(1428,1094503917571096749),(1429,1040448076048335047),(1430,118211594117267),(1431,1008893188419747873),(1432,4722911471757045719072),(1433,968388282986668167),(1434,123155771564063),(1435,990912328974876819),(1436,1085494517682487497),(1437,118210788909194),(1438,66499000685065072462716950),(1439,4169459592354651750414),(1440,986402131471908998),(1441,66523003871257),(1442,1040449725651321031),(1443,1085491219147530397),(1444,1121528814205788361),(1445,98416425255046),(1446,1094498968359354514),(1447,1094498968963571890),(1448,1094498968963571893),(1449,8966135553749580988562),(1450,127008760782983),(1451,15101198369),(1452,11207589910),(1453,117657945956491),(1454,1040455772025503878),(1455,127008023109782),(1456,986406525961584774),(1457,7859263336087452590230),(1458,118207567487111),(1459,968391028141801606),(1460,5903674262249538699403),(1461,164380478373928),(1462,1117026313418735794),(1463,72543814313632103021019278),(1464,495453140528185391),(1465,4243246591743059877926),(1466,968390482010407062),(1467,71335294236765365886902286),(1468,581900130410785320858819879050),(1469,1085496717980573866),(1470,133055739748507),(1471,213862662881379),(1472,1058466873409667279),(1473,1058470171944542347),(1474,8523413693231168536710),(1475,1094503917571063974),(1476,1094503917638443174),(1477,995415378779332754),(1478,1080977169931051089),(1479,123159933321309),(1480,9150566928848098377817),(1481,1013429777154179228),(1482,127006881923171),(1483,121510666248348),(1484,8966131047949990625436),(1485,8375371309099063795754),(1486,968389379210018962),(1487,1085496716369961130),(1488,1085496717980590253),(1489,1058466873409249419),(1490,4722875446807511826479),(1491,1094498969366208720),(1492,1085494518957547689),(1493,7416298266895443984529),(1494,7416460396482029322385),(1495,132506252222609),(1496,436884901741330463),(1497,8153969840669130481689),(1498,1121528814205984944),(1499,4501523521824455581746),(1500,132505379938449),(1501,990912328639144093),(1502,1049405240141078593),(1503,1121530463943221479),(1504,1121523315976298665),(1505,1058466322848489614),(1506,1058466322579603590),(1507,37178048031371698632917006),(1508,8892398125847945208020),(1509,1040427732398391434),(1510,1121524415823773900),(1511,1058466322915647630),(1512,1013423729169260689),(1513,16644833409),(1514,1117024664621293736),(1515,1049465171444646094),(1516,557128634464950065476003823750),(1517,1085473625149415592),(1518,8892344068353730928655),(1519,837756402579759239),(1520,1121514518809747640),(1521,896308694488260742),(1522,123709756276893),(1523,129206643695786),(1524,4501298320399858393117),(1525,6789217058629136621704),(1526,1121520016569073824),(1527,436884901942657053),(1528,9187293788211378331784),(1529,517963990832963606),(1530,1085496716369977517),(1531,1058466322848104590),(1532,126457662332999),(1533,553996086655189024),(1534,515045623493308057539496787994),(1535,7084252339176946802713),(1536,9150666051479267508390),(1537,136354877808745),(1538,8707921672960638042284),(1539,8265069165717538734161),(1540,1080993118353195178),(1541,8671005660219421343883),(1542,8634098664021563957402),(1545,1099011914909573335),(1546,133605361377415),(1547,990912328102273181),(1548,8855473107551103574127),(1549,1058466323049701515),(1550,1080993118353236138),(1551,8855148803289835233310),(1552,8486430102296889712670),(1553,71032878391039350506381512),(1554,1094495120404078731),(1555,1121528812594897041),(1556,1035941169227751463),(1557,128658296397871),(1558,981870484633411611),(1559,9187564043226314031272),(1560,4058499894839288782865),(1561,63225945612314),(1562,1581102),(1563,517967289569173529),(1564,995413728840712327),(1565,128655343706227),(1566,554640663652155353976856240160),(1567,711654509138894875),(1569,1117019159478525991),(1571,1094502817254269129),(1572,1094495120404390089),(1573,1094502817254269082),(1574,4058639521273291726862),(1575,47832514215967),(1576,47832111562783),(1577,968389380619190406),(1578,33249260460538089729024031),(1579,576496490458112025),(1581,8265069139324829949967),(1582,355810761995763743),(1583,4543799557155107736773363735101585),(1584,136905372786872),(1585,128656685785135),(1586,136901614207129),(1588,463918595744325646),(1589,123709018071193),(1590,1085496717645291693),(1591,1040445877024596103),(1592,1058466873409659027),(1593,1058470170803527819),(1594,1058466322915647623),(1595,1085487920612253835),(1596,9187573052624927580329),(1597,1085497267669303441),(1598,1085496716705767594),(1599,1013430876665806993),(1600,1085496717511073962),(1601,123705796829329),(1603,8966135553199758000274),(1604,9187573055923462873297),(1605,123709823656093),(1606,136905506693301),(1607,8670956118424497135763),(1608,123709286514833),(1609,66524815949856),(1610,553976293231099926),(1611,7822351844535633559687),(1612,508942495779258400),(1613,1121528813467541680),(1614,1121528814205984849),(1615,132506251952273),(1617,4243251068951186513967),(1618,1085495067438227601),(1619,265740418715836455),(1620,4058639506428005761055),(1621,1085495068646301872),(1622,136905573802137),(1623,4538444013425683554342),(1625,8670987648569691291822),(1626,129206173704365),(1627,130304208887976),(1628,72845455256526777952116878),(1629,123709823328401),(1630,1085491220086784157),(1631,1085494517682217105),(1632,116004383023135),(1633,576496489183051793),(1634,1053939631262097546),(1635,1121529913650340019),(1636,98412129615903),(1638,1008919573678522415),(1639,1080983764786307162),(1640,9187577560622601748679),(1641,1049431081818857606),(1642,16242131067),(1643,126457662529583),(1645,1085495067505139857),(1646,1121528812259319953),(1647,1085496717980688557),(1648,517963990832963615),(1649,56628070440974),(1650,544983388030124063),(1651,544997681681260576),(1652,355820107844632593),(1653,131955220668463),(1654,1116971876787626000),(1655,36876332941170422308986906),(1656,36876332941170422308880406),(1657,468430991934480431),(1658,66497856833787026402918545),(1659,134702188298408),(1660,1094506666081501295),(1661,72845418363038630533013646),(1662,8707655931444491026493),(1663,55617266144289887205113992),(1664,14631256187),(1665,463914195550068767),(1666,1085494517749383337),(1667,74961886858856304440893471),(1668,128656686456943),(1669,8670956116774760267930),(1670,136905506594969),(1671,15705260155),(1672,544992736026746945),(1674,66498779238544706291048588),(1675,7600923335265207566369),(1676,517967839324987451),(1677,1085496168627544240),(1678,1099011914909302969),(1679,1058470171474722986),(1680,1094498968695095482),(1681,98967926169768),(1682,128105185681579),(1683,6862891410292029530143),(1684,15704481907),(1685,7600896314764337471503),(1686,74962256293718159831400582),(1687,12483256427),(1689,123155906789409),(1690,508933149326360590),(1693,65893541556477994853998625),(1694,16241868923),(1695,123159664599129),(1697,864778000075071521),(1698,981886983549706264),(1699,711654513232846881),(1700,8855473044873370263623),(1701,136349643186265),(1702,117657945514073),(1703,4169401060405050335257),(1704,16242262139),(1705,15704998011),(1706,8855495616205539344554),(1707,119859249930267),(1708,128655343083563),(1709,981897980947685454),(1710,1085496168560468137),(1711,7121271971551621914777),(1712,477901077003981430194294751388),(1713,123705595469969),(1714,7121285486749087408281),(1715,7896044216647773003834),(1716,4722659247634904244241),(1717,544999333096521784),(1718,576527827814703135),(1719,981886983012835344),(1720,1080990366889271354),(1721,86871887847449),(1722,8855148809893817745441),(1723,941308952808382478),(1724,4169428079254035374094),(1725,15705358447),(1726,15436726383),(1728,1053968769125048378),(1729,8264843959342521901081),(1730,131951059410991),(1731,8966153568148090634440),(1732,851247403742085146),(1735,1035947773545898086),(1736,594282251587682510826835886240),(1737,7084387477404552478753),(1739,1085496716705276043),(1740,55616380669045303061651592),(1741,56825306493165181198278796),(1743,981890284366291008),(1745,8486367051903113371681),(1746,56221655267120906954227848),(1747,1080983769819603056),(1749,7416487435122425118868),(1750,1085484072322023622),(1751,1053968767246000158),(1752,8486466158036507517062),(1753,133605830647955),(1754,113252852031503),(1755,113260301246479),(1756,7932820613957418115208),(1757,599234011486632664189098901639),(1758,7600743148397011410975),(1759,936862535571259531),(1760,9187573055373639852232),(1761,133605092925590),(1762,8966131047950527881366),(1763,66524815867926),(1764,8080642289268698595479),(1765,8634067138824709456011),(1766,7859263322892843270280),(1767,8043645193034236903457),(1768,8929291605748087439565),(1769,75264561576121164908560528),(1770,9187577560621528006842),(1771,8892384607350803529900),(1773,8117553796213143863435),(1774,8302021239699354034383),(1777,123709756604576),(1785,8966171583096624423118),(1786,9187564044875917443246),(1789,7637672709877644050571),(1796,118211594559689),(1797,968389382095683719),(1798,8670956117324985540767),(1799,9150269678076404564000),(1800,8966158071747718054092),(1801,123709823377561),(1803,8966153565948933161160),(1806,1013431426354913487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc2607c30911ad 0x1fcc4794c118af6 0x310633087d091e7 0x22a627988a909e9) (w 0x75a622cc690f11 0x61c5834c59852a 0x2c1e6a187050e6a 0x11f2633c4cb0db1)) (q (w 0x128c2484c8599aa 0x32c62f487be9943 0x332e3df82830eed 0x1e9a650cca10c9d) (w 0x15525c6cb8d180e 0x301e3a188f907e2 0x201266ccc630d95 0x197c3cb48059aa6))) (q (q (w 0x34c64b28c269a27 0x260a644cc8912d1 0x146d84d378792 0x10dc20584349a73) (w 0x1e9c3e38d349a83 0x34d66de872e8f8f 0x17fa364c6c91091 0xdb451f4d438b26)) (q (w 0x13246b54a3f8686 0x35fe483885e9ad7 0x362e153831f0719 0x1c54396817f0dc5) (w 0xd9c6a9415982b2 0x36560c787ac9b1b 0xe5c5384d9d8eee 0x35e06b803494e3)))) (q (q (q (w 0x362a083c44d020d 0x93c01a4d8b8386 0x271e0d489c6849f 0x2a426d0c5df13d1) (w 0x105c6e84a918ba2 0x36c64308dca9b53 0x137a430c8611bb5 0x7143734dbd8cbe)) (q (w 0x31060c58c409b97 0x22ea6e0c3951b81 0x19dc3ee4dd18bba 0x19de33b89cc8fbb) (w 0x35fa479c39511e5 0x19e40ba49cd800a 0x179e33985e682eb 0xdfa339c6730f5d))) (q (q (w 0x205233cc375006a 0x62c3ee466f8cde 0x168622985a08f5f 0x1dda33ac6751121) (w 0x23fc0be87010db6 0x36740bd853d17ca 0x36346a9836f0e7e 0x23c59e47dd9a1e)) (q (w 0x36b46658751102b 0x13a425b839b17f2 0x188c4a1847109d6 0x4e40058d510aa2) (w 0x37c6878d530276 0x1bd469885c89123 0xa0c1408ccb10a6 0x22442ab836d0ea2))))) (q (q (q (q (w 0x35443bb8d5304e6 0x1e443e87888b93 0x10e42cf825b00da 0x199c33085ed1962) (w 0xf141e580b09123 0x213a058c583071e 0x31843df80b11122 0x13646a886030aae)) (q (w 0x18ec09d81390016 0x1b0434586b505fe 0xdfc1a983510d0e 0x343c6a981310e4e) (w 0x1ddc3308381060e 0x77c500825c8163 0xe6c5fc88150ea2 0x11c427584e9096e))) (q (q (w 0x199c2a887b50c46 0x4ec09c800b1aa2 0x2c406f8d0f1aa6 0x1f7460a87950b92) (w 0x4ec09c800b0f76 0x2c66a88d0f1aa6 0x156c0fb828303c1 0x2cc36b84b7099a)) (q (w 0x1b3434a82c1093a 0x7cc34586870d3e 0x1e5406f8c4f1386 0xdf411d8351182a) (w 0x2c43e1830b0702 0x180c33087770e4e 0x4c419587dd1aa2 0x4ec09c800b001a)))) (q (q (q (w 0xd9c058cd0f1aa6 0x27843e140b39aa6 0x18e40ea823083c3 0x13c427a84a700aa) (w 0xc2c0f0834306da 0x354431083670eee 0x1f0c6878d530fba 0x1bd40e28c9083c3)) (q (w 0xdb43a88d69038b 0xd9c3bb830b0cc2 0xe3c295870e871f 0x11fc25786d71a7e) (w 0x35443e181e108e2 0x7860598d531a1e 0x7ac00d88f30de9 0xea466585750f9e))) (q (q (w 0x33141fc8bb503a2 0xcec02a8a3f0462 0x1d441b386670422 0x163427a8d5306da) (w 0x343c059890f0732 0x188c2a886210c5a 0x19e200dcd5103c2 0x1ea437a88e31996)) (q (w 0x6c1a18345049a 0x13c42a8862d0732 0x19843118621121e 0x7840598d0f0fba) (w 0x1ddc1b687511aa2 0x258a00dcd5306ce 0x2fe41398ccb1772 0x8c63bb856b0cf2)))))) (q (q (q (q (q (w 0x343c5038c6f154d 0x2c243df433b8fe6 0x1fcc19d8811158a 0x19843d486f50462) (w 0xdb43a884af1a1e 0x8c66a983670eee 0x20ec37a83e1192d 0x2c12f806d00de)) (q (w 0x1ed403481df0442 0x28f2034c21106da 0x332c6138bb91bae 0xcec034422184e6) (w 0x88412d80790f12 0xd0c10886a10dea 0x122c23f8231068a 0x1d443bb801b08e2))) (q (q (w 0x199c0f0836d06ce 0x343c6a987dd1aa2 0x384200dc0b3095e 0x2c448784f1094e) (w 0x18845a785511b1a 0x6c3ca8d0f090a 0x198445b401b9aa2 0x2c61b7873e80d3)) (q (w 0x209200dcd530036 0x9d40fb40b394ba 0x886238856a83c3 0x2cca0a6c14d021d) (w 0x1459d42318fe6 0xcee16e87430766 0xe3e3e68ae30865 0x1cfa1e2c6150975)))) (q (q (q (w 0x11d43a743f992a6 0x156e401873e8a57 0x11822c1c0731af1 0x2fe42b045c99a9a) (w 0x12c0278a8e8d0f 0x172625785c88d17 0x334234acd930eb5 0x360c382469f8c5a)) (q (w 0x162c58b46a19a8e 0x1b062e589ce8d6b 0x1de42fe8d250bed 0x592366c8430b82) (w 0x11e0a2813f008e 0x1d5209fc24b02bd 0x596397877b0242 0x92e24482c90c45))) (q (q (w 0x252164c04b0289 0x1e8204ac0070012 0x2d32397c7890f26 0x233c39e40af815e) (w 0x1dcc18587bc8f27 0x1f766cf847c8f53 0x1cda401c8d70e15 0xa3436e481599c6)) (q (w 0x38c6cc48918e76 0x1cb43c98c98916f 0x1f7601a87dc919f 0x233a471cc5b0e69) (w 0x1e43c148cf8506 0x21943b248f38e76 0x27860ef87b490cb 0x280602282c902c5))))) (q (q (q (q (w 0x3162023c04702bd 0x169427a4a3d8532 0x20bc46f45a589e6 0x237e4a383ed0282) (w 0x28fe2d78cb70b71 0x2a405381b712bd 0x41c5788538814f 0x161c2298a711362)) (q (w 0x1efc2e787b4820f 0xce415f87c0836f 0x2a9e6a4878294e3 0x20f2517ca2f0b69) (w 0x2bac64d8653152a 0x2a566a98d010b22 0x1eb45fd84231275 0x10e4624879517f2))) (q (q (w 0x21445a485f707b6 0x348c1528249196a 0x34f4333820303ae 0x80e6a98d010b22) (w 0x1c43a883710e7d 0x19842b9407180e6 0x17fc10186528493 0x15ce2c883951172)) (q (w 0x309c2318cdb03ad 0x287a578c591072a 0x194c101832512f6 0x16442b98249033e) (w 0x80e57887ad1aa6 0xe5445c811f0bfd 0x29dc44f82490b22 0x1eb4578820306d6)))) (q (q (q (w 0x47e2c884f7152a 0x47c101c62f0c95 0x268a08fcd3d0b22 0x295c3168519082e) (w 0x340469e864b11fe 0xe6463681d68493 0x354c69e862d0c5e 0x1bf22b9c2490b26)) (q (w 0x5e40bd83811296 0x2d6c028804d0f2a 0x8b46328373184a 0x3204139838704c6) (w 0x13dc33086d318da 0x34f46a988ff0f5a 0x98e17f811f1a02 0x3043ca88eb0d0d))) (q (q (w 0x15145668819097e 0xe6423f8ab90c42 0x15e4333864f04c6 0x340412485870f6a) (w 0x47c69e8d530ae6 0x1db40cb86ea823f 0x2ba0ccc1990e3a 0x180c25b847708e2)) (q (w 0x199c35389851a7a 0x34f430186670d7a 0x2be68084d91a5e 0x199c1b88b710ea1) (w 0x2fe405787b48493 0x92439f879501be 0x1ed44a3879517f2 0x16341e983cf188e))))))) (q (q (q (q (q (q (w 0x354c6808d3d0af2 0x153c2b087b4815f 0x9266a986670a8a 0x98e38781a10eed) (w 0x11de3b9843f0ecd 0x15865fc87c50f29 0x340469e839b0fc2 0xfcc51845739aa6)) (q (w 0x2be05786528d0f 0x165c06081d30595 0x11fc25386510c42 0x295c2a783991152) (w 0x12fa353c3ed13e6 0x2ac424288f713fe 0x26e435ec5b5131e 0x153c35384170826))) (q (q (w 0x47c69e83ed13e6 0x1a9e0578d531a02 0x22a63bb8ccb17dd 0x22a41b58d3301e1) (w 0x1c9c3c487ad0f7e 0x1cfc4f688209153 0x22a43a8837106d2 0x1eb43df843f0cc2)) (q (w 0x340427b8a570f12 0x22a6353811f015e 0x1e243d680f10f7d 0x26161b5873e92f7) (w 0x25ec0cd81830ea6 0x1a9c4548a570e26 0x340408f84f70f5a 0x254449346a7815e)))) (q (q (q (w 0x34f428c847f094e 0x23fc52b811f1aa6 0x1af461148a99a02 0xc8c38746bd944e) (w 0x3c40cd81950eee 0x105c20986bd0f12 0x1eb435388a907ce 0x34f452b88ff0e4e)) (q (w 0x1efc6a98d0109ee 0x6244c24195823e 0x1af6191870f0d4f 0x3f4064899502f1) (w 0xdec0ad48a9824e 0xdc43a882831152 0x1bd40eb812700c6 0x68c192831d0e7e))) (q (q (w 0x1af43bb8263031e 0x1efc680866102f6 0x3c4131c7ad05fe 0x13dc28c87ad0f7e) (w 0x2bc1ca8393023e 0x1cfa1bdc789032a 0x139c1b886231992 0x153c4fa8a890f2a)) (q (w 0x47c69e8e110b1a 0xbfc1ca83931aa6 0x1af66808195015e 0x54c37a80711af1) (w 0x5fc64886f49153 0x270c39f497b82f6 0x1efc25f87951152 0x1e2405782ff023e))))) (q (q (q (q (w 0x1af43da837b032a 0xbfc57a8d0109ce 0x1dda454c195015e 0x27a43a8836906fa) (w 0x25ec19786670cc2 0x33a43bb432f872a 0xdc41b586f50ea2 0x15cc197873f02a6)) (q (w 0xadc19886210c92 0x34f41ed84e71152 0x6543c480af05fe 0x34041bd85070e4e) (w 0x2e640b488f6865f 0x31a43ca8485097e 0x54c37a80710886 0x1e2408f87bf1a7a))) (q (q (w 0x6541bd8d010a0e 0x54e19786bd0f6a 0x5a6680839b0ac1 0x315a197c6671099) (w 0x1c043bb870f10ca 0x1cfc19786f514b6 0x47c3df866102a6 0x5a468085070f12)) (q (w 0x34f40ca837b0d7a 0x1cfc0c0877682a7 0x1c9c2a08e0d0712 0xe5433085070282) (w 0x34040ca80af05fe 0x1bd20c0cd5302a6 0xe043a8828d010a 0x1c3a197c66114ba)))) (q (q (q (w 0xcbc3bb83231296 0x1464131879505fe 0x1f3457781810f5a 0xe54057815307da) (w 0x13dc69e81950726 0x47c3df8d531a02 0x80c57840af8eca 0x1d8208fcd3d0b22)) (q (w 0x26a451f4153887e 0xa646a141818a9e 0x80e2bc8248832b 0x1efa124c62f11a1) (w 0x27fc2784263887e 0x12144c683f3097e 0x1f243d6432f953a 0xf6c19787950a72))) (q (q (w 0xfb43da80af0f12 0x28b469e8d011aa6 0x5a43c483db0cce 0x34046a98d3d07da) (w 0xdee6a98d3d0a9e 0xdec3df8a2d1079 0x199c310862d0732 0x169c3c483e707b6)) (q (w 0x354c1f6854f02d2 0x192a1bdcd3d1a02 0xdec30b85618406 0xfb469e854f02d2) (w 0x98a1bdcd011aa6 0x14e437a87ad023e 0x108c214843900e2 0x1e241ed80af0cce)))))) (q (q (q (q (q (w 0x47e6808d5307da 0x1e545fc858d0ae5 0x2bc6808d53065e 0x47e1cc811f1a7a) (w 0xf9c69e837b1572 0x98e6808d5307da 0x34f4131847f023d 0x34046a983ed07ce)) (q (w 0x47c2db84ec823f 0xcbc3ca87ad0996 0x34f40578d011aa6 0x18b41cc42638e1e) (w 0x1e240388a9086f7 0x116c0a087bf0dea 0x14e4276847f149a 0x34f40578d0104c6))) (q (q (w 0x9240c04071823e 0x1e5446f8bf90a9e 0x2bc6808d53065e 0x98e1cd811f1a7a) (w 0x22f45338bcb0aed 0x153c3f0858713ea 0x23444f84608847 0x10dc00584390fe6)) (q (w 0x108c0b48d39128e 0x13cc2768b1508fe 0x132c1cd811f0cc2 0x1e5403882630f5a) (w 0x2bc6808d53065e 0x2dda038c70f1a7a 0x1d4433a82850b76 0x23c3df86f50997)))) (q (q (q (w 0x22e400587f300da 0x5a469c8947086e 0x13b458a847f0846 0xe6c13187ad09e6) (w 0x34046a9832f0cce 0x5a608f8d3d015e 0x2c37a808f0995 0x1fcc03687ad0f7e)) (q (w 0x251c21b88df1b5a 0x98e6a98d010cce 0x1fe2265c56b0e7d 0x2c1d5801d071e) (w 0x354c1978d3904c6 0x2c5427984ed08fe 0x34f408f80af1a02 0x98c45c89e484c7))) (q (q (w 0x2c54279832f1a72 0x2bc08f84ed08fe 0x98e6a98d011a7a 0x153c2118b831391) (w 0x13cc6a98d3d04c6 0x2bc08f8d01162a 0x18bc173861e84c7 0x5c010810f03ae)) (q (w 0x2a7c0058c651782 0x153c5948423117a 0x13cc0388d531a7a 0x2bc08f8d01162a) (w 0x319449285ca821f 0xe4c2d782e78486 0x1c46a9832f0776 0x34f4057811f09da))))) (q (q (q (q (w 0xeae08782631a02 0x34f40eb85970c99 0x39404580248777 0x34c0a68110804b) (w 0xac012813d096e 0xe4c32083bb03c6 0x2a7c12182e718ca 0xcbc3ca83ab0b5e)) (q (w 0x5a40388d3d1aa6 0x13b423884f3162a 0x43c68080af023e 0x5a41018650804b) (w 0x2bc08f84ed0c2a 0x1d42015cd3d1a02 0xac632821f0a3e 0xcbc3ca80250a8a))) (q (q (w 0x2bc0388d3d1aa6 0x1ed413187891a02 0x6b40854025821e 0x5a42b0402b8052) (w 0x2bc08f84ed0c2a 0x942dc8d3d1a02 0x2c54005811f1aa6 0x96057811f1a02)) (q (w 0x354c19784cb0f29 0x13b423881691a7a 0x2bc2798025026a 0x28fa012c11f1a02) (w 0x344c34a40718492 0x22e6cf8d450342 0x2be20e86d71841 0x943b1865f0f3d)))) (q (q (q (w 0x47e1e38148821f 0xe9c45c8dbf158d 0x5361b48b068293 0x1d420b4cd5108f9) (w 0xc641c641e384d2 0x1bb463486e48407 0x1d842e6875e8487 0x444175810a84c7)) (q (w 0x46461f871284d3 0x1ba208ccc2d0eb2 0x207a173c76b0316 0x13c56d42eb838e) (w 0xeae3f8882d086a 0x1f9a1ddcd350ecd 0x14c21e3c4b5083e 0xdfc1be8533023e))) (q (q (w 0x131c27f411f8696 0x29521bfc5330fce 0xb1400d441d8c06 0x10544b1441f9aa2) (w 0xe5c06c4423976a 0xe6445c893481b3 0x1884545864e8997 0x22e4547862d08fe)) (q (w 0x36ca27fc3ed089e 0x2cec51c45618a9e 0x250a2b9c54f075a 0x1b322dbc47b18a6) (w 0x35745ed464d8c82 0x19d668e864e8ca3 0x2b0235ec1930e39 0x2c3448546cd8892)))))))) (q (q (q (q (q (q (q (w 0x1ba61b887408daf 0x1da639687690ad5 0x23fa3e4c39b0ad5 0x17743c247e78e02) (w 0x1fe6567876e8f0b 0x1cea416c20d19a5 0x20f63b986f10316 0x213637185811501)) (q (w 0x61c0c585810db1 0xfc4589484d909a 0x237e56d83b31153 0x39c37e84d709c9) (w 0x3940bc44d78eea 0xbbc0b0490b80fe 0x33e004805b019e 0x11fc5ef8a570fd9))) (q (q (w 0x1392177c39517ee 0xd43fc49358992 0xb9e17387328ff3 0x2b124a5c74b0d95) (w 0x6445248119022 0x1e842ee87e892c7 0x9cc67e497b8f6a 0x1d6a4cac38106fa)) (q (w 0x2ac42da49a39a26 0x2ec47549b987e2 0xf946d640bb817e 0x279625d89250946) (w 0x15a4f4c92f0a81 0x23f41f2805d1562 0x1c046f1405d80fa 0x14761cd851c8e03)))) (q (q (q (w 0x166a15ac1d30569 0x1c6a1ebc3d7041a 0x15ec688471b8cbe 0x28b622b896293ff) (w 0x28c6092807b02f1 0x7641088a391a3d 0x2d7425c8b4c94cf 0xf341e28a149503)) (q (w 0xe6454b895d0732 0x161c21189651362 0x108e6a08398878b 0x285623d862d1ba9) (w 0x9941164a898732 0xf8c2e088270bfa 0xaba545c44918fa 0x117c70b42af8b26))) (q (q (w 0xe5470b4a8f9262 0x2a5670489989523 0x108a518c1a91461 0x108e4ec847b0766) (w 0x2ac625d85691a41 0x12ec55885690495 0x2e4c253864a9563 0x6fc6414ac18a7a)) (q (w 0x14f45758540837f 0x35444758cd4959f 0x26ee4dd87ce95b7 0x75c32582ed0ca5) (w 0xfcc6394aef8b0e 0xf6c41584ec95e3 0x18fc361482b884a 0x14f20fcc1f90796))))) (q (q (q (q (w 0x23c21b43cb838e 0x1182361c3ed076a 0x2b7244ac4b5112a 0x71c2a04add840e) (w 0xd8e122836295eb 0x14e4526847b1529 0xe540a44b3d91ce 0x2dc62298aac8293)) (q (w 0xcda5bbcc4911fd 0x2ddc035421b8436 0x17dc2d3857096ef 0x15a42f885b09797) (w 0xdbc055822d1796 0x32e465f895f03d6 0x365c63780830866 0x1f022f8c45712ea))) (q (q (w 0x13ec3524bcb970e 0x33c4e346a589f2 0x271e0328b20819f 0x25d2225c44b1a82) (w 0x2c863f98399074e 0x2f6e28585091c21 0x1f1a5efcb4f0f81 0x1f1e3a486eb00de)) (q (w 0x76c62781f504b9 0xd41b38d5883eb 0x1efc46a87b497df 0x71c38748d580de) (w 0x1e825fdc03517a6 0x1f3c37a4c21986e 0x6d4616c73f184b 0x30b261bc0350cc6)))) (q (q (q (w 0xab41b58bef0cc6 0x3092616c273006a 0xdac39f82730cc6 0xe1c5f68c91006a) (w 0x14940a780350716 0x30fe06a870e984b 0x3092624c6630f9d 0xce2612cc2d17de)) (q (w 0xdac1b386610232 0x16ec5cd4c2d806a 0x314662887949737 0x200e62482851005) (w 0x6d439f88d717f5 0x200c37a4c49806a 0x72462480d70e7e 0x200e01a81c7036a))) (q (q (w 0xbfc19188d70e1d 0xdac39f8bd3056e 0x185c2aa48d7806a 0x12fa4cbcdf5132e) (w 0x37c3ca864f05a2 0x265c3da893901a6 0xd9c15b825311ae 0xdac39f8bd3029e)) (q (w 0x257a46bc03505a3 0xe3421a82090646 0x1bd40e484550156 0x1cfc03c806f0f12) (w 0x257e03680350a4a 0x1e2437a81c91039 0x257c39f807900de 0x2c34616495f806a)))))) (q (q (q (q (q (w 0x14e4629c8ff132f 0xdac39f82b714a6 0x315e01a83670eca 0xb3416580c51379) (w 0x256462981d5072a 0x17f462b85510a72 0x1d941b5873f056e 0x265a4acc03506ce)) (q (w 0x1d941b5873f15d6 0x117e22f803506ce 0xb4a4cbcc8b0069 0x30b44aa8df3018a) (w 0x114c498845f132e 0x1cfc3b2895908b2 0xd41b58367056e 0x180c17182cc88bf))) (q (q (w 0x117c06b8103071a 0x1efa22fc03506ce 0x1bd412d8955850a 0xd433181c912b3) (w 0x12fc4e18794985b 0xbfc40c8acd018a 0x117c39f8c2d071a 0xd9c1b588d712be)) (q (w 0xadc5f78035184a 0x235e331895888bf 0x2fb464886f500de 0xe141b585250e7e) (w 0x117c5f780350706 0x180c1b382cc870b 0x117c17280350206 0xccc3b24959870a)))) (q (q (q (w 0xd433081d706ae 0xb941a282b717de 0x1a3c593433388be 0x7044de8829072e) (w 0x2406080c5016e 0x7441728ad106ca 0xd9c01a8d5d0aa2 0xe1401a833308be)) (q (w 0x2ad416640b792b2 0xb4422f82e5016e 0xc6c2aa40b7806a 0x168a060c5871bea) (w 0x1f042a38b73110a 0x1eec5f786630cc2 0x2d3c39740c583be 0x1e2463484250f2a))) (q (q (w 0x1bd421c88b900de 0x18bc0eb8c270b8e 0x198c30f894312ee 0x1cfc5e980b7006a) (w 0x3142ab855115ee 0x2dc13987f6816f 0x2e6c2fc40b797de 0x161c6fa80c10ca2)) (q (w 0x30601a86630cc2 0x2f4c06080b70f69 0x2de1298bef0f76 0x30637a88810e7d) (w 0x31601a8663036a 0x3065f786630181 0x302168c6631175 0x1c9a060c03506d6))))) (q (q (q (q (w 0x19840e081b507f2 0x254c4c2431b806a 0x1d9401a86610e4e 0x1ed46ae835f0667) (w 0x2fbc01a80c1156a 0x93463d40c1868a 0x119401a81c90a7e 0x1eea060c0b70182)) (q (w 0x19843b282bf0a96 0x10a126cbef0cc6 0x10e02c824d0806 0x200c44d832d05ae) (w 0x1f0c188831b0e4e 0x9dc13e825f03ba 0x30dc37a80c50eca 0x7040e480d717f6))) (q (q (w 0xd9c2f08bef0cc6 0xdac06080b712be 0x10c44d40c5806a 0x1f3c11d834d0672) (w 0x19843938333022e 0x257c2f08bef0cc6 0xd9c3b280c1016e 0x77401a836b0e7e)) (q (w 0x265a021c6f503b6 0x1ed45298043161a 0x2fbc331825f016e 0xd41b580c112be) (w 0x2dc062854108ca 0x2dc4af8bef05a2 0x10e01a80c106d6 0x1e52060c4530865)))) (q (q (q (w 0x188c3e040c598d2 0x9cc33189168477 0x10c15686f517de 0x20743c4424d806a) (w 0xab461b824d05a3 0xd405b804304e6 0xab463d404397de 0x182c11d40b7806a)) (q (w 0x1cfa126c4710a8a 0x1efa16bc6f500de 0x1cfc37a8bef11a6 0x10c0a781c9036a) (w 0x2fb4648431b806a 0x149401a8387065b 0xcce18d8043029e 0x179413f81df0a95))) (q (q (w 0xd3c4af825b04be 0xcdc15f82b9068a 0x1efc3b281170672 0x1eec5f786630cc2) (w 0xd41b5873f06ce 0x53c18d8c830e4e 0x24ca18dc3330086 0x29dc49b854117da)) (q (w 0x1f3a199c0350646 0x1cfc18d86f512aa 0x198c5f7804306d6 0x19245c44043806a) (w 0xc6e1c687c1177e 0xcd42a783451b21 0x1a0424c811d0f82 0x329c17c82ff0606))))))) (q (q (q (q (q (q (w 0x10c2ce86610426 0x76c3e782110c76 0x9740ef87b503ba 0x1bd406a82d71b0a) (w 0x198c01a836b0e7e 0xbec17f832c823b 0x1f042a78c1c865b 0xc0c1a28499071a)) (q (w 0x1ed417c833505fe 0x198419681df194e 0x45c06a863b0b3a 0x4740218c830e4e) (w 0x84c108836b0e7e 0x84e01a83670eca 0x1ed20edc1db0479 0x77c1a282bf0636))) (q (q (w 0xcdc19c827303b2 0x1984109825b04be 0x1c9c0ed81170cc6 0x1d94021811d1906) (w 0xdac39f80d506ce 0x1b9c3c44213806a 0x1d9408e821300f2 0xd9c1b5870f0e7e)) (q (w 0x1684560411d806a 0x180c53685530a82 0x40c127853d197a 0x1d3a081c043023a) (w 0x222c3e0411d89ee 0x27542d78a270a8a 0x374a109c661133e 0x129c251853913b2)))) (q (q (q (w 0x18941098a890732 0x2bcc3b2864f0b1a 0xd40e483670712 0xd3c24c421381ae) (w 0xafc5508c330606 0xbf211ec1170cc2 0x93e02188d714ce 0x18b412789551375)) (q (w 0x8f43e0854f11a2 0xd9c10987650f2a 0x1c9c39f80d503b6 0x198c2ab86f505ae) (w 0x72431d80430b3a 0x35c01a81b50382 0x1cfa0edc70f0206 0x198c109c6f511aa))) (q (q (w 0xd40da81c903b6 0x1bd206bc10301ae 0x198c13982ad1862 0x1e52081c525006a) (w 0x1f041d1862108f6 0xb9417882bf1136 0xbfc10b838d05fa 0x9dc44e84dd04be)) (q (w 0x1e2437a8c3104fa 0x114c232893117ba 0x35408185410872 0xd9c1b587650e7e) (w 0x149438780350cc6 0x2cf43ca41db81ae 0x226c3e083a30812 0xf6c020821d057e))))) (q (q (q (q (w 0x14dc3c484dd084a 0x1674331843908a6 0x8440e486f50a4a 0x8f601a81b50e7e) (w 0x93e0358c4711fd 0x443da839b170d 0x34013856303d6 0xafc44d87c10a9a)) (q (w 0x15e455a8765042e 0x1a6435f823d0bfe 0x97c17e86890d06 0x354081827d04ee) (w 0x1bd439f8c3100de 0x1c3c0ed81c9036a 0x94c01a86630a4a 0xb5406b80430b3a))) (q (q (w 0x1d944f8873e8023 0x9e01a836706d6 0x29043e041038f82 0x1c3c1888026836b) (w 0x1c3c1888102804f 0xd9c2a78c0483b7 0x77c3da81db047b 0xd4129804303aa)) (q (w 0x17bc56f810283b7 0x14e415b80430b82 0x77c3da853d1892 0x76c06b870f0622) (w 0x153c4148bc884fb 0x76c13e81031712 0x1c3c02181d90622 0x4600881df0f6a)))) (q (q (q (w 0x1f0a081c39b1899 0x3012008c0d70022 0x149c2da41db86ce 0x35c008852484fb) (w 0x1f0401387c28023 0x198c21283db1652 0x1e24039843910e2 0xd415185fd08a6)) (q (w 0x75c2e180b70dea 0x35c29280430022 0x97c108827c8023 0x23143da843903be) (w 0x2b4c05b85fd0f12 0xaa40218663121a 0x35c00880350a4a 0x10415f8b04804f))) (q (q (w 0x97c17e830304ee 0x1674331889d1862 0xd2039c0d50086 0x274c039427d975e) (w 0x137421287c10736 0x10e422987891356 0x7c43318d050b16 0x9c2e086c9072a)) (q (w 0x1bd457b873f00de 0x4429282a904fa 0xd402180d70e1e 0xbec18887c2804f) (w 0x35401387b503be 0x35c3878af70e7e 0x1b1415f8584804f 0x1a0434187650d1a)))))) (q (q (q (q (q (w 0x9dc181831106ce 0x77c61882fb05fa 0x10c2ce80350cc6 0x1ce06a85250bc2) (w 0x15d405f81e701dd 0x13741cd84c10976 0x162c5b884390f12 0x9c03987b51a0a)) (q (w 0x9f437a8af70e7e 0xd4292870f0552 0x4600881f101ae 0x9e00883cb0069) (w 0x2e4c61c84a917b1 0x1f0468c8795126e 0x207c2c0823d0a8a 0x94c0eb831903b6))) (q (q (w 0x2b4c55a8765016e 0xd40e38acf0f42 0x9c02185250022 0x346425d879480e7) (w 0xf6c2d785450ad2 0x128408d84b10f82 0x114c4988b0d1482 0xa8c2fe85f9143e)) (q (w 0x1e8401384f700e6 0x10c0e38661159e 0x149401a8ab50eca 0x4c5ec40278022) (w 0x75c18c810d0226 0x3582009c035038e 0x12a400981d3063e 0x2bd41cc84650be6)))) (q (q (q (w 0xd9c40f85810a7a 0x71c01385c30b82 0x149402180350022 0x2f7406287888027) (w 0x1ed440e852d0872 0xdac40f83cb15ea 0x149401a8011038e 0x440e383330026)) (q (w 0x4e0a78011806a 0x754646855303b5 0x102c1bd8552804f 0xe34120887716f6) (w 0x9c0eb82a30bfa 0xc8412980430c9e 0xe62039cc61006a 0x170405bc1d70a6a))) (q (q (w 0xc842c880730b86 0x29dc0a78043006a 0x1ce01a83230022 0x8444218b7b016d) (w 0x77c2b1825f0a8a 0x1cfc37a87b500de 0x4c1908c610b22 0x1cc0e18a770af2)) (q (w 0xd41b586630646 0x249411d40138086 0xbfc15b82bf0a8a 0x77c17d82fd0ac6) (w 0x2ed42fc87b50af2 0x10c33182a30b86 0x1cfc06a83670eca 0x4c387803506d6))))) (q (q (q (q (w 0x14d452a83988027 0x115c3c44073991a 0x2de03780790dea 0xc84039801303ad) (w 0x225c2da4013806a 0x75c2e3840b016e 0x198c2ab81df004e 0xdac39f832104a6)) (q (w 0x4c2e08397006a 0x161c48940278086 0xe5c01387b51596 0x53c02182530026) (w 0x460088bd30022 0x30d2009c11909c1 0x11f4008c0350022 0x6c4068d50804f))) (q (q (w 0x1f0201ac009000e 0x218c36540439592 0x1cb4448896a80e7 0x1b9c0ac40b78f26) (w 0x1c040358cba818b 0x28740eb40d78dce 0xde439f411b92d2 0x166c1058112829f)) (q (w 0x25843b341c387ae 0x7c600889b483b7 0x1dba0cac1950ea1 0x26fa105c6ed0316) (w 0x61c36c423d8022 0x62c37c42418dba 0x26aa0cec241033a 0x35b2120c54f0b42)))) (q (q (q (w 0x18c44a842778022 0x21443e0427d944a 0xb5e2a7824885ab 0x1f02172c4850f81) (w 0xb1c3e042c5858a 0xbc630f87c0858f 0x1f02181c61d0f81 0x153c3e0431b8c42)) (q (w 0xcce3018634865b 0x155219ac80d0f81 0x185c3e043378c06 0xd3e30d87c0869b) (w 0xe021abc6150f81 0x180c24843658022 0xe06008846086f7 0x19121c2c0110a61))) (q (q (w 0x4432343878022 0xe8e00886428713 0x1f021fcc47b0f81 0x120c3e0440388fe) (w 0x117e301848e8817 0x1f02230c6030925 0x12243e0447b8916 0x11fe30c87c088fb)) (q (w 0x17a2241c0110bd5 0x4429944858022 0xb4e30182d28913 0x1f02166c6030599) (w 0x441be448b8c5a 0x123e00885ec86fb 0x1f02248c0111041 0x180c470449391ee))))))))) (q (q (q (q (q (q (q (q (w 0x137630185528963 0x1f02292c6031225 0x26f43e04527928a 0x14ce00887e48a63) (w 0x1f0229ac9e70f81 0x180c5084537944a 0x151e4b287c08a7f 0x1f022a5ca1b0f81)) (q (w 0x20a43e0454f8fc2 0x15564a187c08aa7 0x29b2271c01109c5 0x2a5c3e045858c06) (w 0x171e56587c08b47 0x284a2f2ca270f81 0x1f143e045e98c06 0x17b63018a4a8bd7))) (q (q (w 0x29422fcc60314f9 0x1b543e0460b8c06 0x185e55f87c08c2b 0x1f0230ccafd0f81) (w 0x2d4c3e0461b94f6 0x187e5a887c08c3b 0x2772310c8d10f81 0x27d43e046238022)) (q (w 0x18be59287c08c5b 0x29aa16fc01105bd 0x180c5be46318c06 0x190e00887e88c6b) (w 0x1f02322c0111749 0x4458f4647977e 0x19465d387c08c93 0x1f02330c80f0f81)))) (q (q (q (w 0x44287466396da 0x1a664d587c08a1f 0x1f02362cc150f81 0x28dc3e046c99826) (w 0x1b665a687c08dab 0x1f0236ecc4b0f81 0x321c3e047019282 0x1276008849c8e5f)) (q (w 0x1f02204c4090f81 0x4428047c598f2 0x1f4600887d08a03 0x1f023f0c0111985) (w 0x446b447e599f2 0x1fbe30187ee8fd3 0x34f2401c9510f81 0x361c3e0480d8c06))) (q (q (w 0x207e5cc87c0901f 0x1f02338c6030ce1 0x180c6d448219b82 0x21466e287c09053) (w 0x1f02438c6031b75 0x44707406b80d6 0x221669087c09103 0x1f02445ca9d0f81)) (q (w 0x19cc3e048919c22 0x20fe301883e8ce7 0x297a44eccc70f81 0x443db48bb8c06) (w 0x1c4638887c08f6f 0x1f02468cadf0f81 0x4448448d79712 0x4ce09987c091c3))))) (q (q (q (q (w 0x172247bc0111661 0x180c65045c98022 0x243664487c09213 0x2012489c60319a9) (w 0x180c60348058022 0x1fee00887fa922f 0x1f0234fc69f0f81 0x180c2d249319572)) (q (w 0xcbe19787c08b4b 0x1f020c0c1810f81 0x444d642498492 0x25063018a709267) (w 0x250e00886031909 0x1f021bfc01106fd 0x13fc3e046878d0e 0x92e12587c089ff))) (q (q (w 0x1f0208fc011023d 0x44457407180e2 0x2516008897a915f 0x1f022b9c5730f81) (w 0x4461e45618ac2 0x254e0088a7e92a3 0x1f024aac01114e5 0x2a3c3e049599502)) (q (w 0x108e21187c092bf 0x1f024b0ca150f81 0x370c3e045b78b6e 0x25ae008899492cb) (w 0x1f02167c603059d 0x19d43e043c5878a 0x25de3018ada8ceb 0x1f024bdca910f81)))) (q (q (q (w 0x2ac43e042ef85de 0x20ae008882a932b 0x5a244ac0111129 0x1f02008c6030022) (w 0x2a143e04169967a 0x265e5bb87c08c07 0x1f024cfcbdb0f81 0x35c3e0424f849e)) (q (w 0x46e08d87c081af 0x1f024d5cd0d0f81 0x9043e0493f927e 0x9f613e87c08483) (w 0x2b0a16bc2d70f81 0x33b437146df8dbe 0x1f9e3f38cba8f83 0x9a4d6cd4b0f59))) (q (q (w 0x14a401349b58f96 0x26f621c84889377 0x26fe3cb84c90f3d 0x1d424e9cc63004d) (w 0x13f447b49d58bb2 0x279e667879a93bb 0x12124f8c1c7187d 0x9a242c4831a6e)) (q (w 0x1d3401349f59002 0x284e0d58be49423 0xac250ac4a90219 0xac605180a51772) (w 0x293a50dc5d3004d 0x18c420e858d09ba 0x7040d88c8a943b 0x287e01280268383)))))) (q (q (q (q (q (w 0x1ac2512c50700d5 0xf9c60b4a2786da 0x290608a8c32946f 0x9a525c6250745) (w 0x15e41c44a519856 0x268c0d18d6e94ab 0x17740134a5f9b3e 0x1c4c0cd875a94cf)) (q (w 0xa5461747138ea6 0x9a535c1d1176a 0xe8c3c34a6d9b02 0xdc44ea4a7190b6) (w 0xbe400782f694e7 0x206c0148112801f 0x145a28b5c85ef 0x29f64ea802694f7))) (q (q (w 0x1db235ec1a10d79 0x1af638786bd17fe 0x9a53fcd470e69 0xdc43a88a8199d6) (w 0x2a2632c8a1a950b 0x1c7a547ca1b0ea1 0x1c7e3d1876f0336 0x2a465ef80bd0e01)) (q (w 0x10e41c04a978c3a 0x2ac621f8644953b 0x1baa55ac5df0f11 0xc243e84ab998ce) (w 0xa6414a8aee957f 0x2b06453870e8533 0x1dda256c41d0959 0x1754013486590ca)))) (q (q (q (w 0x2b0e11c821c8bab 0x2b2618584c902e9 0x5260a487f51b59 0x1fd60bd815d02b1) (w 0x108a565c98b1855 0x1e8a48bc917129e 0x29443a847198e32 0x2b363c684b294a3)) (q (w 0xcdc4a784030731 0x15dc45f89631a82 0x1143fa4ad38032 0x14c0ae47f58096) (w 0x137c3ad4adb8092 0x6ec56d4adf8f2e 0x150e22a854295df 0x100a579c18f0ee5))) (q (q (w 0x354c0134af78022 0x235646a86f495fb 0x1d4439f8b059002 0x9c1b68d52963f) (w 0x2c7e45c8801163e 0x2c7a592cd3f0f85 0x8445f89630806 0x2c7e05f80f70032)) (q (w 0x34a4594cd7b004d 0x8445f8b1f1663 0x2c7e05f80f70032 0x115c3f9880115ed) (w 0x844b188bf163e 0x2b4c05f80f70032 0x2fc07b8021003e 0xe5c2508b269003))))) (q (q (q (q (w 0x2c7e2dd848295ef 0xdb43a889e11861 0x7c5e58d010dea 0xdb46804b3d8042) (w 0xf2c59e88ef0ea2 0xe5c1fd873f004e 0x8400c8005086e 0x2e2c230848d01ee)) (q (w 0x2cf604c8801017e 0x137c3ce85cf0f31 0x1d2c1b68b459ae2 0x11c439f8b3d0cce) (w 0x10dc1fd8bcb07b6 0x1424683970032 0x844008461003e 0x258a59ec0bf01ee))) (q (q (w 0xe5407b8b3d08de 0x2fc400848d072e 0x2cf626487c288df 0x16b41384b4d8966) (w 0x2d3432586750bea 0x258c21b83db15be 0x8400f80d306da 0x299c3da45f58032)) (q (w 0x17d45a7c751169b 0x12342518b8b11ce 0x7c5e584710f2a 0x84400846f08c2) (w 0x1dda237c0bf01ee 0x30c414085f586ce 0x1bd41b6875113c2 0x2f2c23786671a02)))) (q (q (q (w 0x118407b8021003e 0x2c42237c0bf1002 0x2c4600c8021000a 0x3dc588846f0e7d) (w 0x2fc400848d072e 0x34c59284b288df 0xfec5e589270f2a 0x7c0028471086e)) (q (w 0xe5423080190042 0x28b424684a3072e 0x20042378b8b0a86 0x26605f80f70132) (w 0x1fcc11889070015 0x2641fc84b9017e 0x150e680802688df 0xd72400c8770686))) (q (q (w 0x241e036825d0906 0x9cc477881b041d 0xf4c40081d7120e 0x10e42dd84150732) (w 0xd3c3f2875103de 0x12c02684310b6a 0xfc446081490112 0x2d72400c3f90016)) (q (w 0x16d2460c8df065a 0x1f5c1f883d515c6 0x2a3ebc09310be 0x200242fc0bf0112) (w 0xfe405f885f0fae 0x12e407488c108de 0x355421847d78132 0x2c1f88149009a))))))) (q (q (q (q (q (q (w 0xfe405f87d703aa 0x1f5e04c84b901d2 0x3a43eb898b086d 0x1f5e04c84b9017e) (w 0x11bc3a582130ea1 0x12e445c801f1796 0x1f5c07787f107f2 0x150a109c099017e)) (q (w 0x1cfa237c21306da 0xdb42378667168a 0x10dc45c83db0426 0x7c00c87f11796) (w 0x11c41fc87d701de 0x84e04c84b9017e 0x1caa237c49115bd 0x11bc39686f907ba))) (q (q (w 0xda40e68b27171e 0x11c4069836d028a 0x3bc002889f1226 0x1d920a2c0bf07b6) (w 0xbfc48441cd9b7a 0x7343ac8b9111b6 0x10e40698adf0702 0x6421b83db0fe2)) (q (w 0x3bc44f873f0972 0x11c404c8913017e 0x1bd455f8776839b 0x7341b383dd8e1e) (w 0x10dc21c81450ea2 0x3bc44f80190fe2 0x12842528397017e 0x26425c82130a7e)))) (q (q (q (w 0x1ddc46387c2828b 0xa041b282ff124a 0x1d4437a81cd8eee 0x14fc1cb836706da) (w 0x5760dc815c88df 0x1d92009cb8f0025 0x11c1a28d571866 0x1bd40e680130372)) (q (w 0x2a009c91308e2 0x11bc00987511152 0x14fc25084a5072e 0x262c21840138f42) (w 0x1cfc29f801310f6 0x12c022815c8027 0x2cbc00583f1086e 0x51407480131016))) (q (q (w 0x14fc25084a5017e 0x4e04c84b90426 0x11604c80bf1409 0x2a3a0a2c74b004d) (w 0x137c3df876506da 0x11c439f87a11226 0x4c59984570426 0x3bc00c843707b6)) (q (w 0x26425c80bf008a 0x1ccc0c48702808b 0x4c551804482bb 0x21e2009c0990972) (w 0x16d44a781eb03a2 0x22a4026868b09ba 0x251c45f83ed1706 0xfb400c8dad0016))))) (q (q (q (q (w 0x4c1728479117e 0x4e04c84b9017e 0x34a4580874313e9 0x4c1728337008b) (w 0x26425c84791b5a 0x7345898a10839b 0x34a423c84b91b5a 0x736009809905ca)) (q (w 0xcdc0e683ef0089 0x11604c82e50026 0x11445c89630015 0x7341f78479017e) (w 0x307c67140458132 0x1b40448aa90ea2 0x343c6d78026839b 0x9a109c013008a))) (q (q (w 0x343c1fc88b910c6 0x12e41d58013008a 0x1b2a1d5c0990426 0x11be687886306d2) (w 0x1ca4395879311b5 0x94c2378ad706da 0xcdc3a1801f05ba 0x26406982130756)) (q (w 0x1d92109c0450026 0xdb41ed87a109be 0xcdc68782dd1626 0x29b426f87a085bb) (w 0x11be58983db0757 0x343c16e81ef06da 0x84c238801f1676 0x11404c84b90026)))) (q (q (q (w 0x11c42378a5085bb 0x11425c82131a1e 0xcdc04c82dd0e86 0x2644005446f8026) (w 0xe5c05f846f07f6 0x26402284b90a7e 0xdb4528446f8026 0xcdc16e874308de)) (q (w 0x4c04c80451a1e 0x9c1b6874c85bb 0x52400980451a1e 0xb7404c84b907f2) (w 0x1a2e582875088df 0x9c4f384df04c5 0x5242388b1307b6 0x11bc5088d0f07f2))) (q (q (w 0x84c00980451a1e 0x12e416e83f90292 0x22e44b142138132 0x2c00c8a8285bb) (w 0x4c02284b9017e 0x2a009c0990426 0x10d200cc0bf0032 0x6454180459bba)) (q (w 0x84e00980990972 0x236c3ae89530ec1 0x114c493836911e2 0xfe448984a3089a) (w 0x2f52237c36d0282 0xad456e83270c9e 0x1d0c2d6836904e2 0x10dc45f846f0aea)))))) (q (q (q (q (q (w 0x504251845308aa 0x1fa43b942b5886a 0x11be50d87be864f 0xad43a8891308a6) (w 0x5041fc8aff01d2 0x84c00c88bf086a 0x26425c80d31602 0x38742a040198026)) (q (w 0x1cb2109c1c70796 0xc9a15ac73b119e 0x9c2e986f10f52 0x244c29e817b056a) (w 0x114c23c83f90942 0x27343a884550282 0x1407782130972 0x26400980bf0032))) (q (q (w 0x6425c89cc8427 0x3fc29e43278132 0x11e41fc84a11212 0x26410983270282) (w 0x6400280ef0026 0x2bbc21b4213817e 0xeaa193c7f502b2 0x193c3f780b706da)) (q (w 0xcdc193853d01fe 0xfe425284a30796 0x11540a0845315aa 0x10d41ed8d0f089a) (w 0x22a40448b13008a 0x6400280ef0426 0x11c404c84b90026 0x12844908013817e)))) (q (q (q (w 0x31ac07940198282 0x5b421a4045817e 0x6400984b90a82 0x11404688a48133) (w 0x6600c80130132 0x2fc24683951349 0x67c55c8380808b 0x67a04cc43908ae)) (q (w 0x25443a840b788ae 0x34c3d584b282db 0x139c5c5421388e2 0x100c46d8806864f) (w 0x34c05987a705ba 0x5b216ec0190026 0x258c022837108ae 0x12341cb83fb1796))) (q (q (w 0x8410982dd08c2 0x12bc0798b5b003e 0x1db41848013017e 0x1e8a022c0190e0a) (w 0x2d720b6c7a50baa 0xcdc0b6821386e2 0x2cc3d3814907f2 0x224c1f783f11a1e)) (q (w 0x1143ca80ed0972 0x4c3b687050612 0x2b343ca40458032 0x2ce00c847101a6) (w 0x2e4427e81630e49 0xdf41c08489068a 0x11e41fd80530092 0x22e422484a50942))))) (q (q (q (q (w 0x3b405f89fd0872 0x2ce00980b30972 0xdc43a88acb004d 0x27f445c84a31362) (w 0x4c05f80ed0972 0x2092059c0450166 0x3cc4b180990fa2 0x4c05f80b30f2a)) (q (w 0x6a04cc0450032 0x26606980991156 0x2340108d411249 0x2ce00980bf01e6) (w 0x12e432789e50015 0xbfc47880b301da 0x1ddc00980bf0132 0x258c21c85c88133))) (q (q (w 0x11405f879501e6 0x2641f888930167 0x3b457f40998026 0x2b043bb40f38026) (w 0x28ec3b7414981a6 0x5240ef835d0e0e 0x135a0a4c013104a 0x23bc0fe8abb1102)) (q (w 0x2c841b8875103d6 0xcdc1ab83f90846 0x2ab448b84391196 0x3cc04380ed0292) (w 0x3cc1f883e50026 0x1160598099008a 0x2661cb83e10919 0x116009836b0089)))) (q (q (q (w 0x11407280bf1315 0x27743dc40b38026 0x21d44ea879b0e42 0x2842079c7ff0d96) (w 0x3cc33a85511362 0xdc40b78adb0ffe 0x1294251836b06de 0x64230848d07f6)) (q (w 0x39c04c83270f2a 0x2cc05f8013008a 0x2fc02280e51682 0x5dc41d40458026) (w 0x1e5204cc01302e6 0x34c1cd84b9096e 0x5dc21b40b388e2 0x11600980450166))) (q (q (w 0x15dc230832d07f5 0x3b458080bf15a6 0x2340108d41086e 0x512079c01315fe) (w 0xdbc0cf808b08ae 0x154445f837106d6 0x64310878c8293 0x128c00980e501da)) (q (w 0x1e5423880d30966 0x4c076848d08c2 0x2bf20b1c3fb017e 0x1d441b7816d9856) (w 0x58c2758bf706e2 0x10dc6a080f30292 0x23401080e512c6 0x11400c801315fe)))))))) (q (q (q (q (q (q (w 0x2b542528ada81e7 0x67c35e84511642 0x10dc21a8d4106d6 0x5ec00c8b5b0972) (w 0x4c0798087008a 0x354c22b8a108293 0xdac1b783710332 0x5ec21b83f115b6)) (q (w 0x2e2c25280b3010e 0x3cc00c80bf091a 0x114009814901ce 0x1161f780988033) (w 0x11400c80b30869 0x4e00980f3010e 0x13d200cc5010e59 0x2bb2022c3ef025e))) (q (q (w 0x4c25d40998026 0x1ed42ee87d28167 0xd9c3a888850a8a 0x5262ee87b481e7) (w 0x1143a880f31286 0xc6a022c39b13b2 0x3ec06586391b4a 0x3ce0b0815b0952)) (q (w 0x2cc00983690089 0x30d2022c00501ee 0x5be68081639502 0x184434815b06b2) (w 0x1140b141738372 0x295c43042dd9a02 0xe646b282dd08f2 0x1140b98033040a)))) (q (q (q (w 0x14077810101ee 0xb4c19982f482e7 0xdec03542d38bd6 0x16c1b482b285bb) (w 0x357c1af815b00be 0x3bc0dc810102e6 0x24b440d4101800a 0x3bc0dc81010226)) (q (w 0x250c0354101800a 0x196a159cceb02e7 0xbd63a8833714f6 0x1874199c8910aa1) (w 0xacc1f9836705ea 0x5844628057081a 0x8fc0de8751012e 0xe34139829100be))) (q (q (w 0x29dc07941bd8372 0xb9424983670092 0x2f1417a40498372 0x13ca079c00507d2) (w 0x37241ec423f82aa 0x5842838a5708d6 0x1241b380f3047e 0x362c13980cd01f6)) (q (w 0x32c0eb8297040e 0x1260dc80fd071a 0xe6c01384271ab5 0x2e341b3839907b2) (w 0x58429e806108d6 0x2314024894300d6 0x81c14b875119d6 0xe340de81d71b16))))) (q (q (q (q (w 0x3f402281b901ee 0x40406680cb01f6 0x3402024c00501de 0x15a079c01b1746) (w 0x15e5d183e9045e 0x1d4467580f3004d 0x2b44022836906b2 0x404024815706b2)) (q (w 0x4b4097816e8093 0x3f40b9804681e7 0x4066758c3481f7 0x12602280f30091) (w 0xe62079c5930ca5 0x2a5410783f90066 0x119a096c8d103de 0x17a2019c033005e))) (q (q (w 0x55c0f783991746 0xcc089820f019a 0x346c2ff85c1025a 0xda42c0800512b6) (w 0x6e418f82a9071a 0x266425281128067 0x37443da412d8732 0x17041f585b50422)) (q (w 0x250c097805682af 0x55c36985510cc6 0x1844d98097118a 0x16541068cd7025a) (w 0xb2c07980330b16 0x74418f82a906ce 0xda43a881b903a6 0x144168bea8067)))) (q (q (q (w 0x1401b8bea80af 0x12ec16982dc806f 0xe54033811307a2 0x15c32980370726) (w 0xab415181d70196 0xd7c0dc8d5f06ce 0x2e7c63180fa806f 0x56c029812f00a2)) (q (w 0x3f440d836700be 0x1d44019835f006e 0x6e4022804906d2 0xce00280f701de) (w 0x281201bc80d004d 0x190448940458066 0x298c32640499a52 0xe5c1f385ec80af))) (q (q (w 0x186171866080bf 0x2d7a033c875004d 0x57a04bc9d90026 0xcba079ca570256) (w 0x19043648399094e 0x295a07dc32d0a96 0xb941f687ed158e 0x23f4596813c825b)) (q (w 0x55e172812d11d6 0x193a0b7c5791495 0x122c1cc41738916 0x7be1088842837b) (w 0x2a7a103c32d1965 0x10e4248420d87ce 0x1ac29c420f89ee 0x8fe47f88e6845f)))))) (q (q (q (q (q (w 0x5f214bcbe51225 0x244c14b86db0fce 0xa5e0bd816706ea 0x21f40a0848b17a9) (w 0xb5442185c307ee 0xba419e81d7147e 0x804181823b0db2 0x2d5400380050a9e)) (q (w 0x1862151cbcb065a 0x1554328889d0b42 0xaa62a7832d072a 0x29c212cc66704b1) (w 0x189412c80270bbe 0x1aec139838b05e2 0x14f45e485fd0422 0xe6430c884308b2))) (q (q (w 0x123404b806b0ae6 0x15e40ec82a30552 0x14003832d0a9e 0x7a65e581e90ea2) (w 0x1634038848b13ad 0x80419681e90c42 0x2a6a0f4cbcb0a9e 0x210c04b839900d6)) (q (w 0x2f2c1b6826b0daa 0x7a41968b5d0a9e 0xa8e205893084b3 0x10d40a085a117aa) (w 0xace100800b07ee 0x2436c82a90919 0x9bc20488430566 0x153c5e5836d04d6)))) (q (q (q (w 0x9640f4832d16ba 0x1b64530853683d3 0xeb41fb8009091a 0x10241cc83a9079e) (w 0x9660f4832d1086 0xaa612c848b0c8d 0x8c00583f10d31 0x172c0e88c010b36)) (q (w 0x141de42b3865a 0xfe415988e707ee 0x210c20482d50816 0x9642a9839503d2) (w 0xbe2159c2a9065a 0x34c39f8da110b6 0x1d4425f836706de 0x162c58b83bd0db2))) (q (q (w 0x2dec4738cf712fe 0x10241ed82d50736 0x154c1ca81e91086 0xc0c12c8555056e) (w 0xaa4159827d065a 0x166c51386d885a7 0xb5416985cb03a2 0xcb412c83951086)) (q (w 0x1942154c2b30552 0xaa400483f70856 0x9640f488430812 0x5043bc4259865a) (w 0xea41f183988553 0xacc0da85388567 0x17940f4832d0552 0x273c2158538836b))))) (q (q (q (q (w 0x17940da83970aa6 0x19420dac1e9065a 0xcf436a42a9865a 0x18b447382a90482) (w 0xe541cb85550aa6 0x9640da85ab065a 0xcb40e986b08483 0x26840da42a98596)) (q (w 0x98435842d38482 0xf3c316884903f6 0x7a419683931472 0x90412c81b50b56) (w 0xd5c4a641b585a6 0x7a62cb84dd17ae 0x7a419685690a7d 0xd042d885b507ce))) (q (q (w 0xe620f4c3970726 0x19040eb81fb8c66 0x194c26e859319be 0x244c630841d0c9e) (w 0x26b2120c80d1a52 0x12ec07183ad11fe 0x96646e8487097e 0xc4446c86050745)) (q (w 0x986387873f0f86 0x14e447d841503d1 0xe9401f41e98a0a 0x135426883910d5e) (w 0x214c0f487ad087e 0x199c1fe82611176 0x12bc32a86571226 0x1e246948557101a)))) (q (q (q (w 0xfe2bc870f012e 0x14ea0f4ca450745 0xc440f442618a0e 0xfc1cc858d0f86) (w 0x3a42ba870f0af2 0x290c23c8b0101a6 0x344c683b914b2 0xd0a006c9130016)) (q (w 0x172c0ea8877059e 0x34a42da8417101a 0x7646e38776807f 0x1f0c167c5890aea) (w 0x34c01f83671176 0x105c1cc83ad0982 0x306c51a85b508f2 0x34115813b07e6))) (q (w 0x36694880d1226 0x1cfc47f8d4f0f59 0x3ac1d687bf0e1e 0x13dc25d858501c6) (w 0x23742438259097e 0x244c04b8789001a 0xd901a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224851335921670),(6,1040449719677902937),(7,10847144913292889538600),(8,15704416366),(9,14161666199),(12,9150449838553838125086),(13,15704932475),(18,16711630971),(19,999534),(21,5866753748655930482823),(22,7416311777694326096007),(25,7121154867514808877195),(26,128655411011707),(27,12483190894),(30,737845512785097024938428432422),(31,594278019793952059912465899635),(33,118207567519858),(34,64986883959153833083592850),(35,4462669911486872350414054800654482),(36,1085491768768553075),(43,1085496717980836020),(46,936862535705043083),(47,8670960626972396986483),(48,1117016964818444402),(51,1053965469784948832),(52,554009282405400601),(53,995415378846400626),(56,9187537018878160076914),(57,8855491103257109938206),(69,67707889543628764386123809),(72,517963990765715487),(74,927828394523099279),(75,15503909071),(76,118211393167511),(80,1121498023584923801),(83,515043206896254627164032450700),(87,8486430102296956952658),(88,1531934),(89,118211393142935),(90,8117414157133615882380),(91,72846045714492564115226657),(93,1058466322848080019),(96,1085491219147604110),(98,68009715170148506821427233),(103,4462655047742924050855373231497355),(104,64078972100324597892792456),(107,8302003195060381950066),(108,9187564045424532250829),(120,508960090381475872),(121,66196068168295132548989075),(122,508960090113040416),(125,8892389116448727556210),(128,131955221340271),(129,7342299580731087904782),(131,9187564045425673248975),(135,119859250684024),(140,8043618172539943247899),(141,9187564043225106022514),(142,995345550931353631),(143,29319845619330733563944986),(150,72846451587902581052252274),(153,571995099381985655736910594162),(159,544751652587908354480348020884),(160,123709286916303),(162,131956831797370),(164,15435948079),(166,1008902534402867233),(167,105563720744993),(169,8855274878243026100282),(171,4888642612495138361615667000754290),(172,864778000343892001),(174,8043492068447883051041),(177,131955221340282),(178,8043708259925788049435),(180,8892366595152122929266),(182,128658297012271),(183,134705811759160),(184,463918595878543382),(185,136903493353586),(186,36876406899304394916298784),(190,864778000343957537),(192,9187537021626939244658),(202,1121528812326428718),(204,1008911880117420065),(206,711652313672458273),(207,1008911879848984609),(211,1121528813870399654),(216,1013431426086076573),(217,8265069192108703334433),(218,1058472921126355058),(219,16108011631),(222,1121531011081502834),(223,15100780689),(224,123708951240861),(225,74962256302711064495333524),(226,123709286457360),(230,594273786597976320473595437086),(231,222104838832168),(237,7600923335263932129311),(240,277330306866150151540777033775),(241,11879440430),(242,1121523314097250473),(244,4538444040916359905302),(247,129207784546347),(248,8187928623),(250,4058675535224957558798),(251,33853797224871843798065196),(252,4132543599405718667321),(253,1121531011081502901),(257,7121289988699447361689),(259,71032915284523648158122098),(261,8486367044206531452959),(262,71032730817081811550978186),(263,995410423123804191),(265,1040455772025380998),(268,1837521980254511180),(269,20272877019708592427601518286726184970),(272,116004315775007),(274,1058470171273437386),(279,8302016736099525312626),(280,968390482009923719),(281,1085481322133446801),(285,124258908258418),(286,8188207183),(287,1085491219952951496),(288,1121528810715439219),(289,69520835334965726346870798),(290,1121528813870096557),(292,1121525514999603314),(293,1017931725836279922),(294,97863179329587),(295,8597196169775274377330),(296,8892389092256384262289),(298,499930348252422166),(304,1013430326641557661),(305,1080992565912526906),(306,71335294263840300300902575),(308,815239503753166984),(315,67075511279647),(317,1598813605334491183),(318,9150643533480057020530),(327,33851841631294956146851856),(331,8301588839149745741855),(332,1121528813869998255),(335,1058470171138973835),(337,1121520566324584562),(340,581901944684899907697193926770),(343,136905372598441),(344,35228436569034580907816840072040382600),(345,8671010162719537586375),(346,74962256118040382444666910),(354,102816485367922),(355,99517816004722),(356,8043618172539877081231),(358,102266662445171),(359,72846303932875851227406358),(360,132506251952206),(362,1062978720179241074),(363,1121525515335147634),(366,66801195282514881545879698),(367,36574212369414083708551240),(370,120410953375858),(371,8043645194136902647841),(373,1085491218744877209),(375,4766908538978287230469930816168050),(376,134155586650226),(377,1080966172868739123),(379,58337017197027276717432967),(390,8523382168583667310797),(397,134154512908402),(400,136905372475561),(403,995413179554685074),(404,136352328261805),(406,129208120270962),(407,1058466873409724530),(409,70730536255671800979619954),(410,842271545871089778),(411,15705333875),(413,1040455773166624942),(422,134705409581170),(423,124808731189362),(426,2250764014361208225820),(430,1080990361922691111),(431,106115557032093),(433,75264524642091273853288628),(434,35737886392352),(444,105563585519647),(445,981901281160478835),(446,35738154893344),(447,1010188391718089751607099252765),(450,53332488683552),(451,66528238829624),(452,66527433523256),(455,1067469673812541582),(462,436896997912944662),(465,66528238960696),(477,7600923336368410181665),(482,9187564043225575850098),(483,274852008419498889360626147350),(485,123709823656089),(491,136355549880457),(494,864774701002907680),(506,15704383567),(508,118211795902578),(513,120410819158130),(516,1058472919582457970),(517,117112149532786),(520,7564079388915934544008),(524,15705161839),(526,136905372541043),(527,128655411290235),(530,495439944778072078),(531,495439944778039310),(532,495439394686681102),(542,544988886527975456),(547,702645114417717281),(549,62569475050789542951002254),(557,123709286916241),(559,963886882650996851),(566,1008923428546789520),(567,16107126831),(571,8855365002463449587776),(573,120410684416114),(574,118211661160562),(575,134704335839346),(577,508967238280806448),(578,2434168960136523942336522487201836),(580,53332488618016),(581,136905641074802),(583,508967238012370992),(584,436899746758787103),(585,986406529451376754),(588,2474751112015460766047508294369320),(590,13724922589073960796212),(591,1058470171944542378),(598,75264524642109967228846195),(600,1103499570611110003),(601,48384350765078),(602,48384350666774),(603,47834259308566),(613,9187564032779678744752),(622,15436898419),(623,4501415426636164587551),(624,549489738181656602),(625,7718420571),(626,544988887132012576),(639,75264524660120517112094834),(647,7382851643),(649,968389380619354264),(650,7637843847213575487627),(653,4243188036150737166358),(654,109407917236249),(655,463924643528040495),(656,4058720588815631785998),(657,4501523517975896342554),(658,136904768651379),(659,1017933926604423282),(660,131957100494959),(661,4243165518152532975647),(662,8486515705333017067720),(664,1117016966630621298),(665,436897547735531551),(666,1013430327111688306),(667,9150643533480191475826),(673,14631256174),(675,1121528813870293106),(679,1058473471284658290),(681,124259646742642),(682,124259109585010),(685,86871082917903),(686,36876480749339332015874098),(688,1058472916428152946),(693,47834259308575),(694,124807925784691),(702,36573880323514957748928556),(703,123709756686541),(704,132506251927705),(705,4169428079254035619857),(706,1121528813870358643),(716,9150634525731381903510),(721,9187537021627811831922),(722,8080637785666051260531),(729,8670987641972487217325),(731,8338896712343852466290),(735,8043645194137707954209),(738,66526292525081),(739,9187564045425672831090),(754,1062978720179503218),(755,36574175444400737622622240),(756,1040451375120064627),(757,120410953269362),(760,40047760311268315294975160371199017105),(762,1531968),(764,136903225057395),(768,596758434119136615022704508942),(769,121510330515570),(773,981902930294153331),(774,1103506711463747666),(775,8194395573819109755978889587687464),(776,522480784801194043),(778,9003029041347177382002),(779,986399381619105906),(780,74962256311735308865028210),(781,990912325082046578),(783,1017933926738862194),(784,1121530463406276722),(785,35737349390361),(787,117658348617751),(788,1085494517279621265),(789,162181455118376),(791,1121520564580032626),(792,136904768725107),(794,121510196109427),(795,136905372278937),(800,1085496717980950733),(801,7382720571),(802,508963937866612783),(804,508963937799503889),(817,1117016964482875506),(818,14429577351),(820,123708950970525),(821,1581114),(822,116004383023126),(823,544997684231733304),(824,117657073311859),(825,36574212396444478840774694),(827,508942495175139353),(828,35738154827808),(829,8892389113150192607367),(830,8486466158039661658246),(831,222652312666118),(832,213308745809960),(833,224853617901608),(835,8670956121169920614514),(836,218256548134952),(837,8855491124148904787999),(838,3187043),(839,1085491220019675281),(840,990912328437547147),(841,3186987),(842,8265006138415116664865),(843,218258695880776),(844,71032952232058840738758770),(845,8892389103803269775531),(846,3186995),(847,9187518997333362139250),(848,8264852999535111446559),(849,508960089509019662),(850,1747449987975569480),(851,106109381910553),(852,222656742391880),(853,414381198463688735),(854,224306009833544),(856,1044962122310992040),(858,1085494518957334697),(859,508942495175229478),(860,48384350666783),(862,1008911880117485601),(864,72544220164525770350887084),(865,8670956121173276352647),(866,120410952753266),(868,1099002568590942322),(869,12885901422),(870,1085496716705767622),(871,936862535436583047),(875,1013424278790725789),(876,1017928976990093426),(878,1049459124130234482),(879,58034859457020327440465934),(883,123708950970513),(884,927847087025807424),(891,8855419053355559501905),(896,120410952876146),(904,616562451916671906465533198450),(905,8265006138415385100321),(908,1053968771675185248),(909,981870488928608284),(911,8486511185786510819361),(919,8338910223695174844530),(920,1013430876330533009),(924,8634085138376321482785),(928,927847088032440384),(930,986403230916862106),(931,8486213898726973644817),(932,1035951066040360999),(933,131956831797359),(934,131957100232815),(935,414381199000559647),(939,9150593984536695742522),(948,569517103203547645478492061760),(960,7600923336367873310753),(962,1022373744959938598),(965,981902372550991895),(966,1117015867252736089),(967,792727004046802990),(968,9150666047630171045977),(969,1116998271307816990),(980,1117024661869035577),(983,508942495779119121),(987,35737349382169),(992,1116998270368292880),(994,9187537021625127215218),(995,594280740356535423657446858783),(996,109407246106655),(997,131956832059503),(998,113813011112078),(999,4058499894839557218321),(1000,292764765259038737),(1001,495452590436827183),(1002,9150621011627119288416),(1004,1058459725644046478),(1005,1058459725644292241),(1006,981890284366184512),(1007,8264979067335235330075),(1008,35736879628305),(1009,1080947480969355321),(1010,1080988716816547951),(1011,123709756219537),(1012,292764765259030545),(1013,66524815966246),(1014,1058466873409683663),(1017,116562259992721),(1019,56628070441002),(1020,1035933475599286319),(1021,1080899648455303200),(1022,118210788794503),(1023,128657491705979),(1025,1099007517198532722),(1026,128658297176250),(1028,544983388030025759),(1029,1008911880251637793),(1030,12483256435),(1031,8486488680436113932402),(1032,5050916749138848424991060429242575),(1033,118211527385238),(1034,8486213869038951710734),(1035,8892366588004559020166),(1036,102266997989522),(1037,106115288629401),(1038,132506252337312),(1039,8302003217600840171634),(1040,1121528264047370354),(1041,707150362641645626),(1042,1302574),(1043,1085496716772851885),(1044,1067473522573025395),(1045,542281209871246917803211751438),(1046,128102769434758),(1047,1013431426891784399),(1048,4464575989931483717654),(1049,896276805899272239),(1050,986404330562715795),(1051,7084265876919165763648),(1052,1049465171377447046),(1053,986402131404865678),(1054,8855301933380123099169),(1055,9187559539076595515507),(1056,120407194820742),(1057,129207784546474),(1058,63225878331414),(1059,963857192078991494),(1060,1085495068646342832),(1061,1117015865775882297),(1062,72846082531392026856136735),(1063,1531950),(1064,8302003222002040750194),(1066,968388282987126926),(1067,123708481208477),(1068,123709084794958),(1069,1117005970171084857),(1070,121508719665298),(1074,105565599793213),(1075,927847083804196911),(1077,508963385896067089),(1078,118211795402899),(1079,1085494517749588166),(1080,581898014790542441863391010931),(1081,16712007737),(1082,1053965469784858720),(1084,131957301846188),(1086,1040445877024571527),(1087,123160135155913),(1089,549502380484812826),(1090,1017931727380103282),(1091,7084382987553988771984),(1092,1035947767102824487),(1093,990912328974811250),(1094,968387732895285383),(1095,7674750867052342616200),(1097,118208171532426),(1098,62567150477271541508997142),(1099,770176012574310414),(1100,1040445877024710791),(1101,2176945508470663233542),(1104,1117021363334103097),(1105,8855274904080005603375),(1107,35736678244374),(1109,12012945430),(1110,1040455772024537110),(1111,97311141593120),(1112,8265069192108837552161),(1113,711647911263723535),(1114,56628607311894),(1115,64986551913254707258335368),(1116,132505379938511),(1117,1121528813870276723),(1118,129207784136843),(1119,1058466322848465038),(1121,986406529451647123),(1122,927828394320977935),(1124,1116998273186873401),(1126,63225878478886),(1129,508932599234945041),(1130,8855473062467099549727),(1131,1058473471284396146),(1132,66523809177625),(1133,63225878478870),(1136,436896997979717657),(1137,8265069173412978876431),(1138,123709756661920),(1139,132506252443855),(1140,118211795427475),(1141,1058466323049865370),(1142,136343804313632),(1143,1080969473349263407),(1144,136352327991353),(1145,8855364983772758269967),(1146,118211393167510),(1147,544988887400505376),(1148,1040449725315760270),(1149,1058469622188712090),(1151,123709890977992),(1152,1121523863450353816),(1153,968388282987135177),(1154,120410952876179),(1157,5903674260600472608903),(1158,9187564043226246914162),(1159,120410617782426),(1160,121510196510920),(1161,14630740083),(1162,118207903088787),(1164,120410953392278),(1165,8670987648569556943002),(1166,495453140528414767),(1167,8265123235304366096417),(1169,16710967353),(1172,136903225057464),(1173,1085491219147604166),(1175,8302003221998886633617),(1176,1121520566325100658),(1177,8188157999),(1178,544988887064903712),(1179,15101173920),(1180,56628204658710),(1181,8265069192107898028065),(1182,8043645186437167136801),(1183,1080988718964031599),(1184,549502380417564698),(1185,14630674542),(1186,126458467409967),(1187,1058466322915647686),(1188,1013430326775750810),(1189,1080990367292440698),(1191,127007620407462),(1194,8188207211),(1195,66524816048160),(1196,4685796232327918636607165634232434),(1198,1085496168627699916),(1199,72846267147483441855578226),(1200,1121514519010951282),(1202,118211795402866),(1203,72845455022300008735309849),(1204,1121528813870252205),(1205,71333006696401531641987104),(1206,64987548258139110620332170),(1207,711654513233231905),(1208,8892339564757392293904),(1209,118210990121095),(1210,936862535235395729),(1211,945869731537051763),(1212,9187564045425672847533),(1213,1035946126091075698),(1214,8634085138375918829601),(1216,55616491349509745386070151),(1217,36271648864101102483046444),(1218,1581086),(1219,1085497266461343889),(1220,6862999541770848927915),(1221,1058459725509836934),(1222,14430126215),(1223,114363102478471),(1225,968389382498762887),(1226,8597223188074167689330),(1227,8302030246898474532978),(1228,1035946125889749192),(1229,8486466158589753508040),(1230,4169450602749730758703),(1231,8523391177982414659698),(1233,1008926175781675104),(1235,4317051569790144544820),(1236,136904701657257),(1237,136901345615986),(1239,1040455772629491847),(1240,136905574195431),(1242,131956832059514),(1243,64987437370481044064665735),(1244,1062978718636040331),(1245,131957100494970),(1246,114905475416096),(1247,9150593986729276547159),(1248,66496823744058005826723980),(1249,47832514314271),(1250,986403780672577675),(1251,515045021133498247701884706958),(1252,1040445326731919498),(1253,9003002017000365203609),(1254,7674777888649368551563),(1255,8707921672962785788108),(1256,8670983144970466771151),(1257,128656685875247),(1258,11677851755),(1261,1121528814205984976),(1263,1117024664621220021),(1264,15435423783),(1265,1085495067505336481),(1267,1080992568060010586),(1268,1013428124396994705),(1269,67077793390671),(1270,1008911880251736097),(1271,7489873533320496013343),(1272,1013416029835223063),(1273,1080993118353596618),(1274,131957100691578),(1275,8855495625552529318092),(1276,14430027799),(1277,8188182593),(1279,4464621029226963460161),(1280,36558191914900458220800452084559372427),(1281,1058466322848006215),(1283,8523382166934332252302),(1284,127558852821031),(1285,118211594150041),(1286,1022384193340588082),(1287,716152614832693382),(1288,131957100232826),(1289,123709756268701),(1290,8154420248466060157078),(1291,72845455022299458979495961),(1292,1040449725651320982),(1293,8188207151),(1294,616565172110401462331548065907),(1295,16711630958),(1296,8523413684429370105878),(1297,1085481872358776937),(1298,8302030246898272804978),(1300,14429634631),(1301,129199931744299),(1303,71335294236808805858263178),(1304,716158662482206859),(1305,1058466873409265803),(1306,1058466873409495179),(1307,8670960626971792859293),(1308,127008761258150),(1310,132503232192687),(1312,85219869163579),(1313,127008022642823),(1315,118207768879242),(1316,63475173277808086433841299),(1318,132506252443860),(1319,8855495625551522644155),(1321,1085496168560730313),(1322,128101225529400),(1323,121510733349021),(1324,127008022716551),(1325,123708548587665),(1326,508942495779250208),(1327,67707889543628763849252897),(1329,1085496717980852429),(1330,1121528814004502732),(1331,8188125231),(1332,1121523315976560841),(1333,9187564045975429071021),(1335,1035907082286850064),(1337,10671218795),(1338,990912328102273183),(1339,136904768495769),(1340,1121528813870399662),(1342,11677941867),(1343,8264852999535111446558),(1344,131955220758575),(1346,131955221061754),(1347,132506721067057),(1348,63229502382127),(1349,8892389103253648261258),(1350,130306826453197),(1351,11677941873),(1352,1017933926738583666),(1353,53199119357155448965939336),(1354,1035946125889773774),(1355,1017933926738903154),(1356,109407246106646),(1358,114905475383328),(1359,8670987639222433071242),(1360,517961789863297055),(1362,995415378242396298),(1363,8855473096552094556231),(1365,616566986089566315569118585039),(1367,986399382491603098),(1368,4169432588351221137455),(1369,1040445877025063113),(1370,13825335343),(1371,1058460275534192779),(1374,5903674262249740066952),(1377,10994750418568285085706),(1378,9187564044874642219212),(1379,1085485721589465289),(1380,36876702119272117585846304),(1383,132506252435616),(1388,1040445326933483655),(1390,127006882013353),(1392,136904701190297),(1394,66499000662499239999717418),(1395,5903674262249538740366),(1396,7600923336362504347663),(1397,1085491220087267537),(1400,1058470171944378507),(1401,8855301908088200896543),(1402,123709018349721),(1403,527426233476221922196874985610),(1404,91815059849247),(1405,1022377595532795942),(1406,15704997998),(1409,118211392749703),(1410,8855491124146890727455),(1411,1008911880251703329),(1412,508942496047685664),(1413,1842004685268148230),(1414,123709890822301),(1415,123709018407069),(1417,932356186829086859),(1418,120960977551507),(1419,1044962122311000233),(1420,1085496716772876464),(1421,8264852966545400725554),(1422,1013430876330262673),(1423,1067415241476407344),(1424,7933054828629254725777),(1425,981899631557959818),(1426,136354475982937),(1428,15705358458),(1429,1040448076048335047),(1431,1008893188419747873),(1432,15705358451),(1433,968388282986668167),(1434,123155771564063),(1435,990912328974876819),(1436,1085494517682487497),(1437,118210788909194),(1438,136345952133207),(1439,4169459592354651750414),(1441,66523003871257),(1443,1085491219147530397),(1444,1121528814205788361),(1445,98416425255046),(1446,15436038191),(1447,15436464250),(1450,127008760782983),(1451,15101198369),(1452,11207589910),(1454,1040455772025503878),(1455,127008023109782),(1456,986406525961584774),(1457,7859263336087452590230),(1458,118207567487111),(1459,968391028141801606),(1460,5903674262249538699403),(1461,164380478373928),(1463,72543814313632103021019278),(1466,968390482010407062),(1468,581900130410785320858819879050),(1471,213862662881379),(1472,1058466873409667279),(1473,1058470171944542347),(1474,8523413693231168536710),(1477,995415378779332754),(1482,127006881923171),(1483,121510666248348),(1486,968389379210018962),(1488,1085496717980590253),(1489,1058466873409249419),(1492,1085494518957547689),(1493,7416298266895443984529),(1494,7416460396482029322385),(1496,436884901741330463),(1497,8153969840669130481689),(1498,1121528814205984944),(1499,4501523521824455581746),(1500,132505379938449),(1501,990912328639144093),(1502,1049405240141078593),(1504,1121523315976298665),(1505,1058466322848489614),(1507,37178048031371698632917006),(1509,1058472919313989746),(1510,1121524415823773900),(1511,1058466322915647630),(1512,1013423729169260689),(1514,1117024664621293736),(1519,1017933926738837618),(1520,1121514518809747640),(1521,896308694488260742),(1522,123709756276893),(1523,129206643695786),(1524,4501298320399858393117),(1528,9187293788211378331784),(1529,517963990832963606),(1530,1085496716369977517),(1531,1058466322848104590),(1532,126457662332999),(1534,515045623493308057539496787994),(1537,136354877808745),(1538,8707921672960638042284),(1540,1080993118353195178),(1541,8671005660219421343883),(1542,8634098664021563957402),(1543,35737483599897),(1544,4464621033075656671279),(1547,990912328102273181),(1548,8855473107551103574127),(1549,1058466323049701515),(1551,8855148803289835233310),(1552,981847947195637785),(1553,71032878391039350506381512),(1555,1121528812594897041),(1556,1035941169227751463),(1557,128658296397871),(1560,4058499894839288782865),(1561,63225945612314),(1562,1581102),(1565,128655343706227),(1567,10200801303),(1568,4538191806897808728081),(1569,1117019159478525991),(1570,927798153926279182),(1575,47832514215967),(1576,117651099926559),(1578,33249260460538089729024031),(1582,355810761995763743),(1583,4543799557155107736773363735101585),(1584,136905372786872),(1585,128656685785135),(1588,463918595744325646),(1591,1040445877024596103),(1592,1058466873409659027),(1593,1058470170803527819),(1594,1058466322915647623),(1595,1085487920612253835),(1598,1085496716705767594),(1599,1013430876665806993),(1600,1085496717511073962),(1601,123705796829329),(1605,123709823656093),(1607,8670956118424497135763),(1608,123709286514833),(1609,66524815949856),(1610,553976293231099926),(1614,1121528814205984849),(1615,132506251952273),(1617,4243251068951186513967),(1618,1085495067438227601),(1620,4058639506428005761055),(1621,1085495068646301872),(1622,136905573802137),(1623,4538444013425683554342),(1625,8670987648569691291822),(1626,129206173704365),(1628,72845455256526777952116878),(1629,123709823328401),(1631,1085494517682217105),(1632,116004383023135),(1637,131954280636463),(1638,1008919573678522415),(1643,126457662529583),(1644,1053955575388258351),(1646,1121528812259319953),(1647,1085496717980688557),(1648,517963990832963615),(1649,56628070440974),(1650,544983388030124063),(1651,544997681681260576),(1653,131955220668463),(1655,36876332941170422308986906),(1656,36876332941170422308880406),(1657,468430991934480431),(1658,66497856833787026402918545),(1661,72845418363038630533013646),(1663,55617266144289887205113992),(1664,14631256187),(1665,463914195550068767),(1666,1085494517749383337),(1667,74961886858856304440893471),(1668,128656686456943),(1669,8670956116774760267930),(1671,15705260155),(1672,544992736026746945),(1674,66498779238544706291048588),(1675,7600923335265207566369),(1676,517967839324987451),(1683,6862891410292029530143),(1684,15704481907),(1685,7600896314764337471503),(1686,74962256293718159831400582),(1689,123155906789409),(1692,1035945575932190859),(1693,65893541556477994853998625),(1695,123159664599129),(1702,117657945514073),(1705,15704998011),(1707,119859249930267),(1709,981897980947685454),(1713,123705595469969),(1715,7896044216647773003834),(1717,544999333096513592),(1719,981886983012835344),(1720,1080990366889271354),(1721,86871887847449),(1722,8855148809893817745441),(1723,941308952808382478),(1725,15705358447),(1726,15436726383),(1732,851247403742085146),(1735,1035947773545898086),(1738,123149664657439),(1739,1085496716705276043),(1741,56825306493165181198278796),(1742,123158187483167),(1743,981890284366291008),(1744,355825057190502431),(1745,8486367051903113371681),(1747,1080983769819603056),(1749,7416487435122425118868),(1750,1085484072322023622),(1751,1053968767246000158),(1752,1053963273782313099),(1754,113252852031503),(1755,113260301246479),(1756,7932820613957418115208),(1765,123708950913169),(1766,7859263322892843270280),(1767,8043645193034236903457),(1786,9187564044875917443246),(1789,7637672709877644050571),(1797,968389382095683719),(1801,123709823377561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8425c8977077d 0x1cfc5d9870e8043 0x3b407484f30f5a 0xe6400583e711f6) (w 0x34a44898479090e 0x342c3c484bb04b3 0x343df89130042 0x19dc2fa40219a52)) (q (w 0x3b4074873f0e1e 0xb4e3df880d0016 0x13d439f839b13dd 0xb4c24380eb0976) (w 0x841c989f70f12 0xdb43a889130cce 0x344068d2909ba 0xb4e1b7880c8043))) (q (q (w 0xebc1cc88971235 0xb4c39f80790982 0x77c25f84790cce 0x34a426e836d0ea2) (w 0x244c00687b5101a 0xb8c581878885c7 0x8425f84870016 0x89463a40219226)) (q (w 0x97a112c9f707da 0x1374694866703de 0x293c00687b503be 0x244c112878900f2) (w 0x3426e836d0ea2 0x12f20f7c80d1a52 0x7bc1ed84eb0206 0x8943c480790cce)))) (q (q (q (w 0x3426e836d0ea2 0x203409b873f1a52 0x21cc60141039226 0x18242b182fb0af2) (w 0x2c08180d305fa 0x1d440ef80210272 0x244c33387bf06da 0x8600687b5101a)) (q (w 0x40e3e182ff0481 0x4de0bd8acf1669 0xebc0f7c9190731 0x3426e86410982) (w 0x17d2120c9131a52 0x3a4171c70f114e 0x1d440ef824101a6 0x1ed4406800b06da))) (q (q (w 0xb8a010c00d0042 0x12fc40680d301c6 0x121c00687b503be 0x2034010884f1226) (w 0x2034694891315e2 0xe62006c00d09ba 0x1f4437a402187ce 0xb8e1b6880c8483)) (q (w 0x40e1be89570205 0x63c174cbe50f59 0x1cfc081817b026e 0x20341b3836f0eee) (w 0xa5c3d641039226 0x4de40685f5031e 0x203409b8b090be9 0x40c3df82e30ea2))))) (q (q (q (q (w 0x40e40680b1068a 0x2a034c60500d1 0x4e42758137931a 0x244c4068d2907e6) (w 0x26344b9896c852f 0x2c5a5890485c7 0xadc607870f05c6 0xa5c1b383430eee)) (q (w 0xfb4081836f0e7e 0x34a448983e707e6 0x27e41674103901a 0x107426e87c3075a) (w 0x11e41cc85b9007e 0x4ec60d8a3506ce 0x244c40681031a52 0x1f0c2318966852f))) (q (q (w 0x61c50e803f07ba 0x244c27983670eee 0xfe387880d1a52 0xc244a7886f0ff5) (w 0xd9c2dc877709ba 0x4c46b9880d1a52 0x3b43a8873f007e 0x130459d870f06da)) (q (w 0x11e41cc83af12e6 0x3414b800b131a 0x244c40681031186 0x1eb469980f4807f) (w 0x2c63a87890a72 0x1efc51a8a3714ea 0x346408be7082e 0x40c4618d290b6a)))) (q (q (q (w 0xfe01f8913101a 0x34188806905f1 0xe644b9870f01aa 0x230c00584f508f2) (w 0x34a4406822b1226 0x1a6169873f007e 0xe640348a1d0f85 0x244c27a84f308f2)) (q (w 0x20341a08d29101a 0xd044064069807e 0x40e48984f3007e 0x1efc12c8a43107d) (w 0x199444687890726 0x230c005898d09d2 0x34a4406822b1226 0x40e0348103007e))) (q (q (w 0x40c32088bb09b9 0x244c461800b131a 0xfc694880d0456 0x234c39f410380d2) (w 0xa5e1b3880c84b3 0x2c2167c66704bd 0x1d4410882cf00f2 0x34a4406803f044e)) (q (w 0xee452a8574859f 0xb3c0ec81df0f6a 0x2c1138751001a 0x203411589131186) (w 0x1ddc185803f1a52 0x3608187c3052e 0x23437a82590f7d 0xed421b82311b5a)))))) (q (q (q (q (q (w 0x1a41cb800d0f12 0x84448988c30016 0xfc11387510456 0x1ed2006cd29101a) (w 0x97c0ec81df0aee 0x84433384290736 0x1d4403c85ad07b6 0x1e24406803f044e)) (q (w 0x34a4489800d07da 0x4f2006c80d0162 0x297201fc4f3162a 0xfb4249406990b6) (w 0x40e22b8b328163 0x1bf437181850e59 0x13e44d3419d833a 0x1ae43ca422789f6))) (q (q (w 0x198a115c39b0766 0xdbc6804231865a 0x684174872684b3 0xba214bc17b0326) (w 0x5ec1b5873f0312 0x35ca167c2970eee 0xa5c3bb82cf06d6 0x1eb40df86f4852f)) (q (w 0x1cfc6b98189030a 0x96614b8258859f 0x96439f81870be9 0x1ed212cc2971a02) (w 0x27542ee87bb0b8e 0x6d4687429784a6 0x235c0b782f085a7 0xadc0ec801b065a)))) (q (q (q (w 0x343a0b7c2f905f6 0x16dc29b42e38e02 0xba6196800908fa 0xaa616589df0551) (w 0xaa433181d31a59 0x28641c988430452 0x2c19686d907f2 0x2862114ca4305d2)) (q (w 0x31cc11442a992ca 0xcb42e0800b081e 0x179452182e90552 0x290c174800b00aa) (w 0x15619682a91086 0xaa41f582490301 0x262202ac055065a 0xb1c13581eb03a2))) (q (q (w 0x92c4ca823b11ae 0x290c02a800b08fa 0x15619682a91086 0x252a034c0690f05) (w 0x94c0a2418184a6 0x9ae5af87948453 0xd92154c0d301be 0x27ec15482e984aa)) (q (w 0x8a611483750f52 0x27ea0d4c1a915cd 0x14ca154c0df05d2 0x11b429242f18992) (w 0x121c489847c85eb 0x2f2a181c0e3097e 0x7e521801f0772 0x7da19ec3110711))))) (q (q (q (q (w 0x1bc20fbc27505c2 0x60c0bf87a70fce 0x9d6391873b1aea 0xb863b987a906f9) (w 0x12fa1a2c7c9128d 0x17c41a435781c6 0x1d2a1acca5709e2 0x5e21c0c74d036a)) (q (w 0x1520d6c1ad0106 0x6ac334439181d6 0xeae4cb853c874b 0x14a21d6c0e30085) (w 0x19a21dac7cb036a 0x11d408e41bb8376 0xee646d8760823b 0x122c22d814108d1))) (q (q (w 0x32b42a089371252 0x89a1dec1c70646 0xf0c1c3838505b2 0xefe35c85331386) (w 0xe1416c83c9044d 0x14cc17c83870712 0xb661b88144844f 0x1a82119c36d0465)) (q (w 0x59c08c43c982ce 0xce00480328233 0x2e2a1e4c3c914fd 0x62447042dd85ba) (w 0xf662e78c1087a3 0x28021eec5d1084d 0x114c4af43e58012 0xfce1f7883a87d3)))) (q (q (q (w 0x5621fdc3a91399 0x23fa1fec80b109a 0x3144f6440f91ea 0x83c6d840c582f6) (w 0x22e406084790e32 0x30ec0138c191b5e 0xdb421984dd1706 0x23e40288369018a)) (q (w 0x4bc09a808907de 0x172c2f982708847 0xb2c0e981d503da 0x154428c85b50c06) (w 0x222c54b88ff0826 0x14028812f0846 0xdb421987cd0012 0x20ec04483ef11f2))) (q (q (w 0xdf20f6c08907de 0xb8401385cd1142 0x2a8413142e18eee 0xb8432782ff004e) (w 0x100c258886500e6 0x23fc0a08d5309da 0x10cc3e680090182 0xfbc04481ed0f2a)) (q (w 0x4d41b480c50276 0x220c13142e1825e 0x21940128115004e 0x1a7a1b6c13b025e) (w 0xdb61b684238806 0x13b4238856b00e5 0x1f341b683990826 0x1e542198b130736))))))) (q (q (q (q (q (q (w 0x1404481ed0cfa 0x4ec012813507de 0x22ec276407386d2 0x22e4211836d8b0a) (w 0x19f42198b1300e6 0xfbc002808903da 0x1e5459284b480e7 0x108c06f80188847)) (q (w 0xb8403988650f2a 0x7b41f78b130736 0x4d41b480c50276 0x32d42e54019825e) (w 0x15b420a82710be6 0x645c185b50812 0x22433e84331626 0x7b4002805107de))) (q (q (w 0x1ce06f88448033 0xfbc04480191075 0x1d443e387348033 0x1cd443587a28113) (w 0x7b64ea87ba818b 0x3143754271804e 0x6343d640c58f4e 0x1f4170c6f50e7e)) (q (w 0x2f9220ac3f3010e 0x10a620a842382f6 0x10ae1e5882f15e9 0x10a40ac845992de) (w 0xfcc043807d082a 0x23fc41783fa882b 0x73439b43fb8032 0x2449589470d16)))) (q (q (q (w 0x20bc03e801907de 0xfcc043869107f6 0x15ac60f8814839b 0xe6c238879500fa) (w 0x1b404383fb039a 0x1a4400c875107e6 0xd0c42e8daa8853 0xe2c0e58373110e)) (q (w 0x32ac5c18827069e 0x7341e7842912ba 0x641f7845f0a82 0x23fc283804d00fa) (w 0x1a442828503105e 0x21c002800901ee 0x23ac0b641cd87e6 0x1d441f781cd138a))) (q (q (w 0x21c34883fb0032 0x23fc417890307e6 0x420b6c3ef0d22 0x25c26e8b831856) (w 0x643a883ef0926 0x2c143e48dac839b 0x7343ca83f300fa 0x13d427984a108e2)) (q (w 0xd3e00c875107de 0x641a787c90265 0x73400485a50f2a 0xfbc27a84f308e2) (w 0x4ce1f980870e7e 0xd121a7c8b90689 0x1cfc3ca8345937a 0x11c427984f70266))))) (q (q (q (q (w 0x21c20a81cd09ea 0x2221c5c3ef07e6 0x102439f838b069e 0x169423884a10266) (w 0x7343ca84f509e6 0x1f4026808702da 0x641f7800907e6 0x83c3a482fc809b)) (q (w 0x21e463b8b2f0e7e 0xadc16580d303aa 0xb944e88603097e 0x302c26e838f1116) (w 0x245c185b5179e 0x14400c875107de 0x4d409d804b025e 0x30ec013407d809a))) (q (q (w 0x22454b8d388113 0x30ac2a8804d0276 0x1f600c875100fa 0xfbc63b80c1165d) (w 0x13409a804b025e 0x174c09d80368113 0x4bc09a808904ea 0x22602680190ea2)) (q (w 0x129c50a88190635 0xf2450384031b62 0x4ec0978009165e 0x4d402588f9108e) (w 0xfbc204817b000a 0x30603e804d00a2 0x53c060845508b1 0x12c2198135025e)))) (q (q (q (w 0x22604483ef009a 0x30602681350e7d 0x9c2099c9330f75 0x1441f784090032) (w 0x10246a9807d009a 0xfbc03e813b00a2 0x30ec1384135809a 0x13409a813b0032)) (q (w 0x13dc24887ac8033 0x15ac23887ed13a2 0x10cc21c84370736 0x23e43ca80c10112) (w 0x6402885b5071e 0x1f4026804b07de 0x1d446598c2a8033 0x64638800a8097))) (q (q (w 0x1f617284f0809b 0xa840eb881b19fd 0xa403280a3054e 0x6340c786f50eee) (w 0x1cfc0bd87ad1a66 0x25cc1cc89370113 0x1c3c4b2817b0016 0x2a060c043059e)) (q (w 0x10e06080430cca 0x30622e82ad1631 0x2d209ac17b126d 0x28c005802f06be) (w 0x63c3bb817b0112 0x1bd403281890e1e 0x34cc39f87ad031a 0x3044f587be8113)))))) (q (q (q (q (q (w 0x63437a818f0eee 0x3409a873f0f5a 0x104c044416d8086 0x1bd4032817b0152) (w 0x34cc39f87ad031a 0x73620c80108113 0x5b6021878902da 0x1efc3a88a890cd5)) (q (w 0x9c63bb82ad0536 0x2d40ad8635097d 0xbc00580c906be 0x9c404480ad0102) (w 0xe5c021817b0fe6 0x34cc0c7877700ca 0x63437a81890e1e 0x5b439f81350f5a))) (q (q (w 0xe641d7800a8113 0x2d9a05ac0cd0172 0x2eac0858399002e 0x34cc26084bf016a) (w 0x2bd200bc08902f6 0x5e0bd8017125e 0xde40c781bf0f59 0x1c3c39f80170eee)) (q (w 0xdec25e4017859e 0x14341ea83cd1b72 0x322c57a8507161a 0x63439387770f5a) (w 0x5c37a817f0316 0x5ec02182cf0e1e 0x22f40bc40178e7e 0x2266be80268087)))) (q (q (q (w 0x11242e089b91515 0xe1c30382f8816b 0x6bc56740b98616 0x270c069826a82db) (w 0x6be3b082bf0772 0x532135c5df1869 0x53607c852f06e2 0x1dcc4be85f10edd)) (q (w 0x5ec35387410d7a 0x174c4ea81a101f2 0x53439f87510bba 0x67a0a6c52f0312) (w 0x62439f814d06d6 0x1bd20a6c52f01f2 0x20920c4c985031a 0x9d63b982718ba6))) (q (q (w 0x9d40d182710de1 0x9c629781891016 0x2f8a13ac3711015 0x43408582130412) (w 0x2de41094209865a 0x221c2ff429b86de 0x10b42178569104e 0x15d4416810a854f)) (q (w 0x7ae0f5810d054e 0x22e41cc83a910dd 0x8b40638c7d15ee 0x7ac0e981d1059a) (w 0x3240bc82090536 0xdbc00580e10246 0x151468c832c83a3 0x17bc50482fc8413))))) (q (q (q (q (w 0x82436c85af057e 0x34c0098795069f 0xfc449e817911f2 0x640438125156e) (w 0x1bbc0cc817b0012 0x1b842ee86ed13aa 0x1d442ef86e506de 0x624405827104ea)) (q (w 0xca460243798a5e 0x542c385ef0212 0x82400ac5770ade 0x1ff4066893d0f2a) (w 0xedc07288b9117e 0xde40e8808d1132 0x1b94376836f0dc2 0x27542ef85dd0dde))) (q (q (w 0x1c3c0bd82750ea2 0x6240cc880b029a 0x1daa0e8c2710a5e 0x2c0c43887951a32) (w 0x22e2046c753011a 0xb3468280c715ee 0x5e40f581d315ba 0x23400581230192)) (q (w 0x14541b8832d0a8a 0xdbc0cc880b02f6 0x3412046c80b0dd2 0xa9c2168109040a) (w 0x48c064817903d6 0x5ec405819906e2 0x20dc5b440c7876e 0x2341db80c70016)))) (q (q (q (w 0x202c0bd86e90836 0x21c021408d8332 0x48c14d81788087 0xdc41db80430016) (w 0x1ba440540c782f6 0x22e406680148213 0x84c1b8889906de 0x5ec0468109018e)) (q (w 0x1d4200ac1991016 0x2363b783710bba 0x1d4a063ca730ee1 0xfc43b5836f069e) (w 0x34c0098019156e 0x39c00587950dd2 0x31c00a80e501c2 0x9c40e881a3011a))) (q (q (w 0x14bc0c4870f1016 0x2ad43a84015829a 0x1b62063c371011b 0x174c3df4109865a) (w 0xdc40f5c75103a3 0x158433385228427 0x2c07081ad022a 0x5343878d971b9e)) (q (w 0x10cc1ed8bcf1132 0x25d41d987950106 0x31c00a821308ae 0x38607081a884e3) (w 0x115c44c82710016 0x31c04182131b2e 0x31e0a6870f002a 0x1dda109caf30e75)))))))) (q (q (q (q (q (q (q (w 0x31c138c73f031e 0x1d4c0c7872a84eb 0x18dc31981d6854f 0x10fc41542cd9362) (w 0x1dec2e8879c869f 0x1efc2e8878886f3 0xe2e15f88d886f7 0x202a1c7cbf50ea1)) (q (w 0x9a2148c2930522 0xe62149c0e90052 0x349c39543b3819a 0xf260a680268773) (w 0xda1f7c487191d 0x64439343f38656 0x64439043fb8dea 0xcc5a544158dde))) (q (q (w 0x10b63a482fa8853 0x1ac2217c4b91795 0x343c0134437865a 0xdac167870e88b3) (w 0x17a400689b4859f 0x7042c08b0d144a 0x1bd222ec53d0a0e 0x117439f872702fe)) (q (w 0x58a0bfc17b059e 0x342a084650dce 0x5ec167817f01ae 0x22dc022811081af) (w 0x5ec167802f063e 0x1944098398805f 0x41407e80a30156 0x2ae1c68047019a)))) (q (q (q (w 0x2a4a07ec0e3002d 0x58e00580290cca 0x75a0bfc02f06bd 0x5fc1c68319005e) (w 0x2b218fc2cf02f6 0x56c52b81051026 0x58c019812f02c2 0xe34167831f00c6)) (q (w 0x3ca097c17b02fe 0x4bc07180c9175a 0x3ce0bd82cf02fe 0x75c03189151b35) (w 0x29a097c0e30192 0x1fcc0328c5f0592 0x2eac25082dd0732 0x11e02384bf0982))) (q (q (w 0x55416e87f30159 0xb2467a81d6814f 0x41425f80a70156 0xc640978047019a) (w 0xc640978045071a 0x5ec16780d7071a 0xbc1af80f3005e 0x3a44c0404586ce)) (q (w 0x32c071810c808f 0x2c019810c814f 0xc640658047014e 0xbc0bd82cf03ae) (w 0x12fa017c0450542 0x9a019c0d11b9a 0xbc6994045801a 0x35c3d6402f81ae))))) (q (q (q (q (w 0x1bd40c6873e808f 0xb2017c02f008e 0x3a4581402d81d2 0x140748016808f) (w 0xbe1b5802e802f 0x2d92053c1f11275 0x297c05340ab81da 0x68c3d140ad805e)) (q (w 0x2b2068c76f0dda 0x1d440178199024e 0x2c0c0bc836f06e2 0x2b60bd80ed0156) (w 0x25cc7098a590a59 0x104465a880481af 0x5441cc82b10146 0xac08880331b9a))) (q (q (w 0x5e4003802f1416 0x35c056802912e6 0x2ac1b78b0306e2 0xb8a015c17b01da) (w 0x296401540a380aa 0x5ec42b819e8057 0x24cc4be40ad805e 0x24cc20a40d79a52)) (q (w 0xebc26040e39a52 0x1c3c4f480e3015a 0x1d44015802f01ae 0x2b60bd80ed06e2) (w 0x130459183af0dad 0x35e0768005024e 0x111c37181910e29 0x67c38780d701c7)))) (q (q (q (w 0x2c0c0bc802b005e 0x137400280ad153e 0x2ac1b7837114b2 0xfda06bc17b01da) (w 0x49c2608b23138e 0x2a7c06b89e90d7a 0xdc41b78b03015a 0x5ec26e80ab02f2)) (q (w 0xac0768005005e 0x22c01340ab94b2 0xac01786bd024e 0x335c1b7817913d2) (w 0x1d44076807f1606 0x1fe52c817b06e2 0x2ac07688510755 0x5ec017802b033e))) (q (q (w 0x15040cf408b80fe 0x22c017802b00fe 0xebc447402b82f6 0x194031839903ae) (w 0x1fe0bd89b680c7 0x5ec03f85411015 0x2c1a03fc02b005e 0x5ec03f808b8a82)) (q (w 0x22a03fc02b005e 0x22e015802f02f6 0x14ec58681550059 0x42c0668062805b) (w 0x202c01482930222 0x1fc04580e9005a 0xb6015802f02f6 0x5ec016854113d9)))))) (q (q (q (q (q (w 0x1e8a016c02b005e 0xa9c3ad40639b46 0x5f40df819c80ff 0x562055cb070117) (w 0xbc0bd880b10ae 0x2b601683d50056 0xa458381bf02f9 0x2b6015802f015a)) (q (w 0x22e015802f0115 0x141c58682dd1c15 0x1c06681410a7a 0x22c074810b005a) (w 0x3a401980ad02f6 0x2b4003817b0116 0xbc00b8b06805b 0x9a00bc02b005a))) (q (q (w 0x34ec4d1402b8ffe 0x2c1c00480fc805b 0x9c43d64009805e 0x108c045c02f0067) (w 0x5f43f38158815b 0x22c056802f01af 0x3ae0758904815b 0x1504281845b07f5)) (q (w 0x2524387817b0a7a 0x5c42084bf01ce 0x3ce00b884081db 0x3f607580170015) (w 0x13c26087450a81 0x111a027c0e702f2 0x5ec07e804f1922 0x64464886e2820b)))) (q (q (q (w 0x1c54005804f0e1e 0x3ac00b802f020a 0x11e40798be502f6 0x2b2027c17b01da) (w 0x28c405340ed81fa 0x1d4400c802f01ce 0x53466640a786e2 0x1d4438783f301e7)) (q (w 0xcca07ec01906e2 0x2a5c34385090a16 0x29c34a80fd00fa 0x2b4027802f01da) (w 0x39c5078178814f 0xbc05386bd0332 0x13c0bd80eb002e 0x5c0568841015a))) (q (q (w 0xbc50586bc814f 0x2b605381430186 0x1d44061c1f10365 0x2b40d6802f06e2) (w 0xbc35e80e70332 0x345c5af871e815b 0xdc43a885df0bba 0x3ae01786bd01ce)) (q (w 0x9a076c7f30865 0x3b406140eb81d6 0x5e402983710ea2 0x39c0cc80ad00f6) (w 0x14e017817b0d7a 0xd2c0298c3312c9 0x454075876d0e3a 0x39c056807b02f2))))) (q (q (q (q (w 0x5ec35e87130332 0x365c4494053805e 0x1df43d187a716be 0x9c2ef85dd0ba6) (w 0xdc403383710ea2 0x224c436800a80cf 0xf2438740ad802e 0x2b451880e70187)) (q (w 0x1d42033c06700a6 0x6a400540ad94ce 0x3ae04180171462 0x224c3f9805d1641) (w 0x81401c405d81d6 0x33a01cc0a50152 0x104c01c40a5824a 0x16c052851110fe))) (q (q (w 0x5ec073889300f6 0x48c4e04039802e 0x5c0bd800b00b7 0x274a03dc0651462) (w 0x48c0648d9b145e 0x1ec55284170016 0x5c06183710ea2 0x19c02e80391462)) (q (w 0x1960298065014e 0x5ec005805b0d29 0x274c5068a9e80b7 0x1d44238847d057e) (w 0x29c1fb8371097e 0x7c43a8407b9462 0x1ec00540a986e2 0x176518805d002e)))) (q (q (q (w 0x16c0d4809d1b71 0x5ec02e800b0d2a 0xe45188017005e 0x19402980a700ce) (w 0x19c05380650a22 0x3ac0f8877c8073 0x14c01c83710ea2 0x3cc1f9806a80b7)) (q (w 0x1742258b2080bb 0x224c0bb870f014a 0xdc43a8805b01ce 0x5ec03380390eb6) (w 0x37ea01cc053014e 0x25c068405b824a 0x1763a8802f19c6 0x22e42ff882d1579))) (q (q (w 0x1b402e827311de 0x2c091817911d2 0x5ec1b8875100b6 0xbc0cf80e7002e) (w 0x16c054893a80b7 0xe60298039005e 0x182c5864053826a 0x16e334853d00d6)) (q (w 0x39c50588131221 0x174071870e80bb 0x5ec29e802f00b6 0x29c0bd80530a82) (w 0x119454240538072 0x2d5c22a803900a6 0x53a01cc03900a6 0x320a029c039005e))))))) (q (q (q (q (q (q (w 0x14e029805d82f6 0x564053817b00b5 0x14e017803900a6 0x19639f818b0ddd) (w 0xca033c5d109c5 0xda03dc02f0072 0x14c03d409d8ba2 0x1ee10987a680a7)) (q (w 0x2961fc848b0635 0x2d5a04cc09911e9 0x2143a8405380a6 0x2a61198750814f) (w 0xbc01c80530065 0x13e0278d008073 0x14e01c82590e1d 0x2c518871b0e25))) (q (q (w 0x268c0cd8a5f075a 0x5c01787011b3e 0x203402980e70072 0x13e01c804f0072) (w 0x34046a98507065d 0x13c01c802f029e 0x1ce4343800a80a7 0x1fc016865d0012)) (q (w 0x13c406814f00a6 0x2600b802f0072 0x5e065835b02b5 0xbc0a7805d0115) (w 0x15045f2805a8073 0x5ec045803902b2 0x62c3c9402f805e 0x16c2a040398f82)))) (q (q (q (w 0x241b7802e809f 0xbe1b480ac8013 0x30d2029c3670ffd 0x16e19c82fd04ae) (w 0x15aa029c053004d 0x17623a84df0842 0x22e489879f0f0e 0x15aa056c1e50ea1)) (q (w 0xadc12640c38aba 0x33e0ef851f05fa 0x38e196851d1441 0x24c205cc0b90965) (w 0x146c3ac40e78806 0x3f61f181bc81d7 0x1e5a082c2ff115d 0x37c05c410b8fbe))) (q (q (w 0x48e07a87b08173 0x9a045c08b0ec5 0xa542fe412584c6 0x4d618583be825f) (w 0x1efc0a1c5cd0f75 0x556220893482a3 0x1afa007c62b001d 0x313a001c54d0006)) (q (w 0x1644586415986ee 0x5862c08c3e82b7 0x1c0a0b1c1b50055 0x59c2df81870b02) (w 0x7cc00741778ed6 0xd241a38365119a 0x177c15f830b1866 0x1d943e187770242))))) (q (q (q (q (w 0x1fa007c5430aae 0x3c004879500ba 0x3e2a1866702ce 0xbe202ec86506f9) (w 0xc2c02e82bf02c2 0x3c3b287770f86 0x5ec64f83fc82c3 0x3e0b3800f02c2)) (q (w 0x22120b0c0d312c9 0x34fc0ec8055085e 0x1eb4196822705f6 0x37c02a879482fb) (w 0xc2c0be817f81a6 0x1f0c1fa877702fb 0x1eea0c8c543001e 0x150c2eb8191036a))) (q (q (w 0x2fc1344191801e 0x14dc2468b1703ae 0x2e841ca85890062 0x2fc07b4031865a) (w 0x184089810d0052 0x162c0eb827d0196 0xcb45d080310d32 0x240bd8b070e72)) (q (w 0x5ec1fe8c9f029e 0x106c0b3800f0322 0x150c2ef87510bae 0x59c0bb891e801f) (w 0x3e00787a08063 0x1e52030c6430ea9 0xc2c58d40bf812e 0x32e67084c9057e)))) (q (q (q (w 0x1ddc07bc2bf19c9 0x1d943e180970f2a 0x1e22089c00f0f12 0x64604b8177801e) (w 0x10d20bec17d0f85 0x34120d4cbcb04de 0x102c13e81d7147a 0x2e840d483a90732)) (q (w 0x26bc14f800b14c6 0x1ad40eb41a9865a 0x6a445c840b04fa 0x2e8414f89af0016) (w 0x4d43d641a9865a 0x1ddc09ac7c3164a 0x6ce2c0870e835b 0x1f0c1858a1700ba))) (q (q (w 0x1e540d68777037b 0x1db20d6c1130322 0x114c09a877505e2 0x6443ca81ad0872) (w 0x5de3d081770226 0xeec458858103b5 0x24cc3b8419182ce 0x1554163813e835b)) (q (w 0x158406482b30aa6 0x365c0058b5d153e 0x115c637832d0352 0x4fe22b85408193) (w 0x3243dd823314f9 0x53c09f8b07005a 0x5ec1fe81910226 0x3e0b3800f02ee)))))) (q (q (q (q (q (w 0x3263aa823d0ec1 0x19c089c00f0f7d 0xde401340678f12 0x19e489800f00ce) (w 0x6ba09fc0970ead 0x5de033800f0f52 0x4fc46481750eb5 0x6a615f849882eb)) (q (w 0xd1c0d4830706c9 0x155c14686790692 0x6be56480be8353 0x1f0c04b80cb0f29) (w 0x244c0b3817702ea 0x6bc3cb40cb80ce 0x3c065879f0f3a 0x1e52065c0671226))) (q (q (w 0x10d404b839b0122 0x1ebc3708455010a 0x1f0c4648ce70ea2 0x24603380cb02ee) (w 0x1e52065c30b0f85 0x32e06580971542 0x236a048c0670122 0x1e7c18580970f16)) (q (w 0x24603380910eb2 0x59c03f884b1541 0x244004818f0f2a 0x20f46e5870a82eb) (w 0x1b846e586fa82ef 0x6fe01c88da835f 0x6fc22a808517f9 0x6bc0908a1b0ea2)))) (q (q (q (w 0x59c23a80df02ee 0x62c3ca8913001e 0x19c0488009030e 0x372c38141af82ea) (w 0x19c0ba81af05ce 0x19e0b38091030e 0x246489823d0ecd 0x33844e1863d0c21)) (q (w 0xafc04b879502eb 0x1dcc3a9876b0122 0x19e00780670eea 0x2463ff817f02dd) (w 0x19c3b188c9047a 0x6be08985d10c86 0xbec25c81d91795 0x24fc0bf8055110a))) (q (q (w 0x2b243ca80610a52 0x1e1c3be8d5b10b6 0x3c0338113035e 0xc2c048802680c3) (w 0x3c03083790f3e 0xed4015406180ce 0x19c0078061036a 0x19c0da817c80c3)) (q (w 0x111404287c08123 0x492042c533112a 0x49604887ff001e 0x190a0bec5cd0c85) (w 0x24409281130286 0x1e544df85e68123 0x1e740da8797012e 0x27ea089c79f0616))))) (q (q (q (q (w 0x24408987ff13ce 0x186033800f00c2 0x1dcc3b385d10fb9 0x89a048c00f00c2) (w 0x174c2648751010a 0x1db404b86430f2a 0x1dac03381b502fe 0x3c3b987750ea6)) (q (w 0x1dc2042c0610122 0x1d4c3b9808502fa 0x18600780610ed6 0x1fc3b085d102c5) (w 0x19c0b3800f0eaa 0x8f43d3408580c2 0x63c0b381b51162 0x3c042865f1376))) (q (q (w 0x247a042c06100ce 0x3c042837902c6 0x216030806702ce 0x235c51c83b30385) (w 0x1d443ed8af9065a 0x1e9c42580270ba6 0x6d4583802d1016 0x59c0a7817b001e)) (q (w 0x1e54042818f00ce 0x1ce2016c0610012 0x63c0b387a712aa 0x59c0bb40918ffe) (w 0xb40154113830e 0x1946e587088057 0x244089802b0b9a 0x3c0c38085005a)))) (q (q (q (w 0x9a015c16700c2 0x19c0da876d04ea 0xb6030802b1b3e 0x1dcc01689550ee1) (w 0x3e007802b1b3e 0x19fc01d8a4316c1 0x34c06d80dd0c1e 0xa244e182f90f2a)) (q (w 0x1bd415f830b050e 0x1f0c00786590aae 0xae2ce876511da 0x2332016c65903e1) (w 0xd241a3828f03e6 0x255c185809b0bc2 0x1d943e1802d1926 0x322015c7890056))) (q (q (w 0x1efa016c02b101a 0xb432c802b047a 0xc2c0b7402b8f12 0x13241e3802d804e) (w 0x3ec3ca80df0f86 0x1efa030c02b001e 0x1e543e184c901ea 0x184007832d152e)) (q (w 0x1863c487ad0056 0x1d82032ca9d1701 0x2e43ca40679436 0x192042c13f012e) (w 0x1e52032c4c909ee 0x184042809701ee 0x158447540858f86 0x32cc4d7800b08f6))))))))) (q (q (q (q (q (q (q (q (w 0x18400c8085065a 0x7c43b34061801e 0x1860308776810b 0x14da048c86512ad) (w 0xcb428189f3064e 0x28e413388488137 0x32647f85030b12 0x149c20185610211)) (q (w 0x3241b940f7865a 0x32607b832d149a 0x1f0c01685d10f7d 0x2a5c3ca80df0192) (w 0x59c007802b065a 0x8fa015c78900c2 0x20bc559402d9672 0x286c11440c991fe))) (q (q (w 0x2b6430c8751101a 0x13422683b708a6 0xac1f680c91702 0xae3bb800f00c2) (w 0x1861d484510861 0xaa07dc0291b99 0x1a3c1fe41139b2a 0x20f2092c17b02ce)) (q (w 0x1c2a0a1c781013a 0x141c65d409d813a 0x58c04e83ba82c7 0x141c09281870286) (w 0x3c015816701ae 0x2a3c0bb409d8226 0x2741f6804d15b2 0x141c0928187101a)))) (q (q (q (w 0xac089816701ae 0x62c37a409d801e 0x5ec07b8c7f0056 0xac08980d70a0e) (w 0x1ddc04e800f02ce 0x1d8c47b875a8057 0x10640158010813b 0x132405c40d78056)) (q (w 0x35c06587648227 0x13bc1cd82208197 0xe5c1f0850b1b5a 0x32e065877681af) (w 0x1064092c02b15f9 0x1c043ca41438056 0x59c287807e82c7 0x6be4aa87a682fb))) (q (q (w 0x6fe1d4844f10dd 0x2194047861b0015 0x37c00c837d112a 0x23e27b84c90616) (w 0x23dc04782a90ea1 0x199c18580970f2a 0x32c3e18143024a 0x5f2047c7ad001e)) (q (w 0x1ce4405823310ea 0x19740d7818f02ce 0x23c03f8739031e 0x1ddc0b3802b0286) (w 0x32e529823e811f 0x32c092c15113f5 0x23c015800f1aa6 0x672007c7770286))))) (q (q (q (q (w 0x23e0bd81bb163a 0x32e0078d7d006d 0xf6c2dc82111281 0x8cc37a41438d56) (w 0x134c35481cf0512 0x13ec27c857d0712 0xd1c1a48c930286 0x17743a8830b1866)) (q (w 0x13743d087b51aae 0xdc3e1880d001e 0x29020a1c7650196 0x121c1f788eb10ca) (w 0x44c3ca86c30016 0x1d940a1804b0032 0x32c00784dd0f86 0xda065c7ad006e))) (q (q (w 0x3c3da87bf0b9e 0x32e0078b310196 0x285c3ca8099161d 0x44e22985810e1e) (w 0x45c0a580590435 0x19e414388e709ee 0xc543878dcb0dea 0x1c9c2ce8313062e)) (q (w 0x44c432837d0eca 0x1ed40138d7d0bba 0x2ca406587c3001e 0x6dc0134059801e) (w 0x203400780590197 0x44e283804c80b3 0x2c3202cc0590eed 0x368204cc8e70132)))) (q (q (q (w 0x37c0b1411787b6 0x5c43c3414381a6 0x21541cc414b81be 0x32541be41638fe6) (w 0x5f66d8800a82e3 0x48e26488310245 0x23da0c7c06d1405 0x50c0b8406580ca)) (q (w 0x9c3b287c30616 0x1c020b8c0590a86 0x1943ca41af81a6 0x19ec0898090836f) (w 0xbec0b088b88227 0x12742bc85590bfe 0x1f8413986830da2 0xd1c1a4830b06ca))) (q (q (w 0xc2c11986f506fa 0x173c3df85dd0ea2 0x1e520b0cd7d0f6a 0x1f0c3d08161026a) (w 0x1e5404c805c826b 0xc2c09a8859037a 0x35f42ed85cf0f7e 0x5c43b287c30f6a)) (q (w 0x1eb204cc00f00b2 0x45427b88ff023e 0x2c44458ac70e4e 0x1eb208fc3ed025a) (w 0x47c3ca80650226 0x35f46bd85cf0f7e 0x3c3e180990f6a 0x3e3b2817100b2)))))) (q (q (q (q (q (w 0x1dda02cc3db1335 0x3ec005400f801e 0x3ee6ca800e8133 0x53c37a8d630e1d) (w 0x62c0c3816701f6 0x20c43b7400f801e 0x3e007877681f7 0xabc08d4113943e)) (q (w 0x47e14583648237 0x47a096c1530ea9 0x2c2c356411f860e 0x109c1cf8696826b) (w 0x54e35183df0d66 0x5862c288bb09e1 0x145a0b8c2ff18c1 0x14f449b804f0942))) (q (q (w 0x13e06989f1097e 0x14e4a181b500a5 0x6ee29e8a5b11fd 0xdc54b832d15f9) (w 0x7240dd41bd80a6 0x1c3c175809a8377 0x5bc29b831108f6 0x140c47f87c31aa6)) (q (w 0x354c02884088387 0x10941ed84f3007e 0x70c64585390872 0xda43a8816700f2) (w 0x9c3c4879501be 0x287c0298037037a 0x1e54051802680a3 0x14e01b80d301be)))) (q (q (q (w 0x6f61b482770ea1 0x70e12f833105f9 0x2e141cc80050419 0x2a5c0e181d91472) (w 0x19743dd832d01ee 0xcb46a940058ea2 0x288c16f41c9952e 0x1b8421c812d092e)) (q (w 0x55449a84b3080a 0x7243ca8757013a 0x143b1875b087a 0x6f41b4875100f2) (w 0x14c2a1803700a2 0x81a002ca1f0f12 0x31841de405186d2 0x81c3dd40538646))) (q (q (w 0x354a04ec0270cba 0x141b48027040e 0x2752002c543006e 0x6f63dd815586d2) (w 0x184c08a847111d5 0x32cc12b85450672 0x6f41b486670ea2 0xafc3ca800500e6)) (q (w 0x72402881bc8393 0x5543af4051800a 0x322c01f4155800a 0xfb4032875b0192) (w 0x1e5400c816702aa 0xfe04b80510ec6 0xf0c20281350671 0x139447b825703ba))))) (q (q (q (q (w 0x12cc2398073096a 0x132415f80df0cce 0x4d60e38ace80a3 0x5562c48ba9086d) (w 0xcb407b86410732 0x9ac01f8788837b 0x9ac3aa403f800a 0x7260368894838f)) (q (w 0x73e0098b4b0475 0x140edc36903d5 0x3384028879e83bb 0x14bc1b48751164a) (w 0x1463ca8005007e 0x37c028813f01d5 0x25c297803f0f2a 0x20642b0815e80a3))) (q (q (w 0x2f408441e58706 0x79408640bd8026 0x154c2aa81b9019a 0x2d545ae410d865a) (w 0x37c35c88950736 0x144ea87bb065a 0x1e541b48b3d00a2 0x43405e855480a3)) (q (w 0x14604b80508373 0x33c20f2c25705f9 0x177c0b287550cce 0x2ad461a41eb82ce) (w 0xf2a028c00500a2 0x25c3858795023a 0x1e743b087bd0716 0x174c028803f0f4e)))) (q (q (q (w 0x1eb208ec0050ea2 0x11d43a784f711ce 0xfc028811d0f42 0x1e9a05fc765017e) (w 0x4763a885d30702 0x33c20f8c1ed0009 0x6fc1cc8555056e 0x5fc085875b14c6)) (q (w 0x4740f8832d036a 0x143338751017e 0x2fe1b48051007e 0x22e15f81750115) (w 0x1408ec26b0ef9 0x1e820bac0bf00a2 0x2fc01f80050116 0x30d402781ea8117))) (q (q (w 0x5d415f808b0f2a 0x71c05f803f000a 0x3422027c0bf000a 0x2fc027811d036a) (w 0xfe002803f00a2 0x13e2c288bb0fd9 0x14619b83691be9 0x22e3ca8d190f41)) (q (w 0x1d6c6b3862701d5 0x25c3ca808b14ee 0x41c02786b10a8a 0x161c0b3805106d2) (w 0x14601f81dd0642 0xda4028808d0009 0x1f94659874c80a3 0x171c3dd408b86d2))))))) (q (q (q (q (q (q (w 0x144002836913aa 0x42002c03f03ba 0x20441140118e9a 0x8ac03088bf1a16) (w 0x1d6c1dc818d0dc2 0xfb426c8167027e 0x1460bd88e4807f 0x1440e883f3007d)) (q (w 0x460088751000a 0x1c2a01fc79117e5 0x1cc41e586f1030a 0x1e7429584f7007e) (w 0x444a185d30ec2 0x14004879501be 0x9423740118ea2 0x462008c7510022))) (q (q (w 0xda4008403f8382 0x444068a808023 0x15a44a34011986a 0x2b92028c457194a) (w 0x1445978a5703ca 0x59c1f68cb31672 0xafc004879501be 0x141f981ed0ea2)) (q (w 0xd8417b40518022 0x5ec1ac815f0016 0x2060668ba30012 0xbfc12b8d890719) (w 0x454046c8db00e6 0x295c02f83990102 0x60c15687170c52 0x3cc3be86ff0312)))) (q (q (q (w 0x1e5406f817b00a2 0x1d442ef86590012 0x1400883f303da 0xd7c101815c80a3) (w 0x59c090810b03ae 0x5ec046405f82f6 0x1964004879501be 0x20402f81188103)) (q (w 0x32fc15689870b86 0x441f981ed0ea2 0x2e5202fc051000a 0x1cc68c839b03b2) (w 0x543cb84750ad6 0x141f980090f2a 0x594040408d80a2 0x14404682ad00be))) (q (q (w 0xfcc0b387510bbe 0x1d941b480050022 0x17e0bd8ace80a3 0x1ca040c17b1039) (w 0x30d415f865919de 0x9ac02f808102ca 0x243ca816707e6 0x17e0288011000a)) (q (w 0x17c01b8081038d 0x46002801100a2 0x272028c65d0f75 0x44045801106d2) (w 0x1ce19681b880bf 0x17e0ed805f0a85 0x14c2045c051004d 0x243ca8b251982))))) (q (q (q (q (w 0x9c0128011000a 0x44045832d01ee 0x17c080808b8a86 0x236196815480bf) (w 0xcb407b86410731 0x464039815c813b 0x2740b381210216 0x2341968a630732)) (q (w 0x44002808b03da 0x155415b8cf100be 0x1e5406f8a630732 0xcb43a886670012) (w 0x1404581ed011a 0x10a2039c01100be 0x33408685c305ee 0x3041cc89cf0aaa))) (q (q (w 0x60c0c486ff0e2e 0x274039811d01e6 0x7b42ef832d011a 0x140bd81670ea2) (w 0xda4045805f0022 0x354c508405f8eca 0x26c29e407386d2 0x14c045c53708f6)) (q (w 0x6d2029c1b501ee 0x6ec4b740bf97ca 0x1cc0da8053017e 0x14004817b02ce) (w 0x274a029c05f0022 0x14c00287510102 0x161b4805f1aa6 0x141b481bd0369)))) (q (q (q (w 0x1602f801100a6 0x226a008c05113ea 0x1fb2029c27f04f2 0x14c3fb405f841e) (w 0x1ce3ec816280a7 0x20600283690289 0x1bdc03c8a2907b9 0x85c00140bf8ef6)) (q (w 0x35ba060c56304be 0x304036806f00e6 0x22242bd8965017e 0x363c6d389a3021e) (w 0x36c06e87950286 0x19642ce80d301be 0x1d443a580810cbe 0x1ce002801106d2))) (q (q (w 0x23cc19880530efd 0xbf403c807700ea 0x300c48e40538386 0x2a5c2a287b50f7e) (w 0x30a205fc0250cb2 0x59c0298c430246 0x159c0c781c280a7 0x1942a287b31886)) (q (w 0x2fc3ca80531966 0x14e012874b0ea2 0x1dc03a82bd0005 0x1d60e182fd0ac6) (w 0x1e8c3d387490faa 0x15ec03a40778cb2 0x363c6d3810f1112 0x1674039807700a6)))))) (q (q (q (q (q (w 0xda43a587510022 0x197c0128659000a 0x59c17040538102 0x143da407380a6) (w 0xe6417783c080eb 0x340403bcbc3117e 0x70c0368db70fb2 0x59c039807503be)) (q (w 0x243ca80df000a 0x19641b487510cce 0x4600880530102 0x14e0028369169d) (w 0x13cc23884f70689 0x55a039c3ed11d6 0x17e0b382e500be 0x1f0a03ac0df0f29))) (q (q (w 0x30601280bf80ca 0x1d432c81af1a01 0x17e02f8d00819b 0x77c0e1407580ea) (w 0x59c3da8db701d7 0x1d44079c0050cce 0x14c1b480cd00a6 0x26fc0e481c28203)) (q (w 0x17c3ca80c11112 0xda43a880cd0202 0x9432c8667000a 0x4402980510cbe) (w 0x1e5406f80f280bf 0x1d443d6805f0012 0x1ed2060c05306d2 0x59c03b806d01d6)))) (q (q (q (w 0x2d468086590cce 0x37c1b487510182 0x1eb402f80090f2a 0x14008805300a2) (w 0x14017875c8023 0x244a028c011005f 0x32ca029c4dd1966 0x2cc5ba405f95f6)) (q (w 0x3402059c399074e 0x77c333805f80be 0x54a060c75d0ea2 0x126c200804109b6) (w 0x3c407a825f0d46 0x3043aa812d1a56 0x199c3ad81670b3a 0x943b187610af6))) (q (q (w 0xda43a881df00a2 0x354c00280110eba 0x77c02f40cd80a2 0x199c075c3690ea2) (w 0x143ae87610af6 0x14400880250ec6 0x406418875481e7 0x1d8c002875d01e6)) (q (w 0x243ca80df004a 0x144008875b019a 0x1d6a066c0511aa6 0x14c066801100ea) (w 0x14e002805106d2 0x10e417d863f09c9 0x1b8461882730bfe 0x14c0608579194a))))) (q (q (q (q (w 0x1d741b4875103be 0x1d8c333875b000a 0x3340088051004a 0x20343808d0080a7) (w 0x14406980df0f2a 0x87400082c080eb 0x1a04349869d05fa 0x97c11a8305061e)) (q (w 0x77c6958c5d05f6 0x1d440683690ea2 0x1d740b380530eaa 0x943b18667000a) (w 0x62ce801100a2 0x199c652857900bd 0x1b84080875103be 0x1e540c6836901be))) (q (q (w 0x143ae80010012 0x14401287630eb6 0x1446a980cd0022 0x1d8c2bd80ea8003) (w 0x1d84013875d004a 0x3402008c0051ae2 0x2d0c45186fb0fce 0xda43a881df18ba)) (q (w 0x943b180110eaa 0x143ae8d71004e 0xfc00040118002 0x4f405d840e807f) (w 0x4058832f0382 0xcf2028c01902ce 0x300c215870f099e 0x1443ca87bf0f86)))) (q (q (q (w 0x4432c8025000a 0x1d42028c0010102 0x203c1b48a5b11aa 0x4432c8667000a) (w 0x4602880010102 0x1ed43c4855b1aed 0x400287e715ea 0x144008879502ce)) (q (w 0x2fe42e2870e80a7 0x443ca80530f86 0x1440408025000a 0x32aa008c0811a02) (w 0x296c1e78093053a 0x2f3c4a38b8111fe 0x14622980190cf6 0x140138cd71869))) (q (q (w 0x4008805100a7 0x2bd461f405f82ce 0x1d6000801108a6 0x1d401382bf00b5) (w 0xfe02f802f007e 0x145c1fc85130c05 0x114c57a81c111ce 0x2e5c02c86aa80b7)) (q (w 0x17743cc88e709ee 0x16c5a383690ea2 0x2d40178167004e 0x42298005007e) (w 0xbe029801100be 0xba01fc3e9045d 0x1446804053901a 0xbc008800102ce)))))))) (q (q (q (q (q (q (w 0x93c4f1881e80a3 0xcbc4078aeb144a 0x1c3c2e2879480b3 0x1643ca87c317f2) (w 0x440008005026a 0x144029802f004a 0x2bf4000c02f1a02 0x141b487511856)) (q (w 0xd5a000c9850002 0x121c59b4005890e 0xbe610870e8023 0x1d42028caa70fa5) (w 0x94c1164053843e 0x16e129837280b3 0x1d2a02fc26d0ea1 0x94c3a6407584a6))) (q (q (w 0x24e2d987508103 0x1ac2058c2530b8d 0x1f6c3a840bb84a6 0x3361298a788183) (w 0x2d72075c253153d 0x2f443a840f384a6 0x42e3e287508203 0x32ca086c2650ea1)) (q (w 0x94c6fa410f84a6 0x4665e08750822b 0xcea08ec29f0ea1 0x94c4ac412384a6) (w 0x4d612986de825b 0x1d4209ec2990ea1 0x94c1c0413f935e 0x12e129804a8287)))) (q (q (q (w 0x1d42097c12f0ea1 0x94c21b41458522 0x556129829a82a7 0x2320abc25303d9) (w 0x2b643a8408d84a6 0x57e004879482bb 0x158a0b1cafb021d 0x302a0b2c68516fe)) (q (w 0x3c39f4087810e 0x59e16c800f8002 0x1dda0bac825001d 0x1fec0ba417f8002) (w 0x1ed20c1c17f0616 0x5fc3d687bf13fe 0x60e3e1818302be 0x5d20c2c9650165))) (q (q (w 0x2b1c0f74189969a 0x641f68893016a 0x3c0c48d01036e 0x255a0c1c0890306) (w 0x1d9441281df195e 0x5fc00781830f6a 0x11ec52441838f5a 0xadc0698a310016)) (q (w 0x49c18587eb05f6 0x1bd40ef81271216 0x20343da8d010e4e 0x68438788250312) (w 0x3c0bf819b0346 0x1f0c3d6818302f6 0x5fc5098090824f 0x49c00081891a02))))) (q (q (q (q (w 0x58c6804091801e 0x58c5fc83d882c7 0x1ed43df81df0af6 0x2440af807502ce) (w 0x207466b416382ea 0x5d4048817b004e 0x1c9a0b3c12702c6 0x5b4509870f0326)) (q (w 0x58c0b38d0102fe 0x1f0c093800f0122 0x1ec2048ca1f001f 0x27cc026405180a2) (w 0x247a093c3ed044a 0x94065416389c6 0x6c404740cb801e 0x2ca047c14f02f6))) (q (q (w 0x4342fe416792c2 0x4362e0844907c6 0x10741cc8aab1845 0x5b626e83ed0b5e) (w 0x2a097c5c3025d 0x1c3a0c1c8e9008e 0x1ddc39f8183181e 0xafc20e83990002)) (q (w 0x3c065810d0eca 0x30a0c1c4dd023a 0x1cfc3da87a108ea 0x60c3ca816d057e) (w 0x32c0488025021a 0x2512061c765001e 0x2443b280c30096 0x524025c82509ba)))) (q (q (q (w 0xe5426540c38122 0x13fc03b8c2303c6 0x75a03bc825016a 0x35341c781951356) (w 0x12441c283db0872 0x194a086c7a10d56 0x12d20b6c17314ca 0xd242af86830432)) (q (w 0x270c1be82fb0572 0xbfc0b6418381be 0x1f8408684fb0306 0x1eb43da87a10dea) (w 0x43b287770e7e 0x1dc3ca800f0196 0x59c04888250152 0x3c06580c3016a))) (q (q (w 0x32c04880c3052e 0x20944054077801e 0x58a086c0a90187 0x18e00080630bba) (w 0x75c005802917e1 0x1c7c3878cfb01c2 0x17740a68cdd0106 0x21c0bd8091002a)) (q (w 0x43426e810f00c6 0x2400080cb001e 0x299c3d1401580ee 0x1dc0868025002a) (w 0x5600080cb001e 0x32e2014c7f90219 0x34438f84570106 0x177448e406382f6)))))) (q (q (q (q (w 0x15142bc8063010f 0xe6424586210c96 0xc740eb85c31692 0x18e086816d064a) (w 0x18c38781a10051 0xa404387a28053 0x15142d385f70af2 0x33ec21981d70492)) (q (w 0x1af422b8cdd0106 0x2d402d8063033e 0x1dc0bd810d002a 0x3c06580250002) (w 0x72c0ad8900802b 0x26ac09781d68053 0x12c41280a90052 0x40ca854111ce))) (q (q (w 0x32c00a8453001e 0x3c0128b4c802b 0x940444015802a 0x7e2007c015001e) (w 0x178c33c4015898a 0x4015873e8053 0x35aa025c825001e 0x328c01340638c4a)) (q (w 0x12c185865906ca 0x19e033804a80ef 0x203403381d107e5 0xfb401640678096) (w 0x1d9403b87c2805b 0x31c01b407782fe 0x20e000807f0eb6 0xfcc39f80c70f59)))) (q (q (q (w 0x3c01580770106 0x5ec16840838002 0x1dc04180370bbe 0x4b201bc04b00ce) (w 0xcb400f80550722 0x12d41cd80f28097 0x1fea033c0d301ca 0x1cfc412817f0616)) (q (w 0x1f0c000800f0056 0x74c165823080ef 0x14dc2c4847b0176 0x209419680f7013a) (w 0x20e000802b0e7e 0xe6444c83a901e5 0x102c16540879172 0x189405d880303a6))) (q (w 0xc2c68883870af2 0x1cfc02587950992 0xcb42aa80010056 0x1cfc4128037001e) (w 0x226000800f0056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,4206335084793312657414),(2,120410952900755),(4,1761313),(6,14429413491),(7,15772467386),(8,120960977658003),(9,14161666199),(10,33853797202363193859080249),(11,56523960509000859153277068),(12,14698537099),(13,15704932475),(15,1058472920454586482),(16,1058466323184050376),(18,16711630971),(19,999534),(20,4169464104751580282912),(21,9150643533478849101855),(22,8892389116449130242255),(23,981868289368793175),(24,8892312533805926981663),(25,123158188507169),(26,128655411011707),(27,136355213951091),(28,74960485077479223623884833),(30,737845512785097024938428432422),(31,72846267147485091525673074),(33,71032730763013875198771339),(34,14429347950),(35,118211392774279),(36,1085491768768553075),(37,71032915266497702964117551),(38,1058466873409659014),(39,75264524660127114852950131),(40,594280739692173395135442903087),(41,129204227498030),(42,1058472920454709362),(43,1085496717980836020),(44,837764100167647279),(45,105565599809583),(46,7084387479601428234272),(47,11476787246),(48,1040445326933696657),(49,1103448435669524536),(50,71032472508575398627041312),(51,571996608325407662753425580079),(52,614090802635648786482554331168),(53,995415378846400626),(56,9187537018878160076914),(57,581898014790398284340425654303),(58,131956831281199),(59,1117024664755322912),(61,8855446067260836151329),(62,990912328974418034),(63,8265006138415519318049),(64,131957099716655),(65,74962293205223457559101554),(66,927847084542394415),(67,596756922740519235587082018863),(68,74962071745190635653308481),(69,41210936229538910693152479396091920498),(70,8892389116447518769199),(71,1013423728498032673),(73,8670987641972487200814),(74,927828394523099279),(75,15503909071),(76,527426233476203905599208038538),(77,41210936229538910693161489344259833970),(80,1121498023584923801),(81,1040449721489907826),(82,1121514519010885746),(83,113809185431598),(85,105563720712225),(86,1121523314097201198),(87,8486430102296956952658),(88,9187564045425672339503),(89,118211728761036),(91,72846045714492564115226657),(92,4464630028179209723935),(93,1044962122310942767),(94,71032915230468907287634034),(95,74962071772223776678928416),(96,1058459725644046382),(97,1008911879311310881),(98,72544035688044844490162223),(99,71032915162900064906256417),(100,8523409193480704614602),(102,1121528813870399535),(103,3800421137986783404054),(107,596753295262052564210056618015),(108,9187564045424532250829),(113,581901638394837003564812017686),(115,1121520566727778418),(117,8670987639222432776239),(118,954876934013198478),(120,508960090381475872),(121,1040455772025176111),(122,508960090113040416),(123,8671010166568230797426),(125,569510450975165391489607401494),(126,75264672234066509316030578),(128,1013423729169014830),(129,1085485721588998279),(130,101716704370720),(131,9187564045425673248975),(132,8671010161618616205426),(133,9187537021624724111406),(137,105565599416351),(138,9187564044875917443119),(139,914274159763513375),(140,1121523315976249390),(141,1121528813870252146),(142,1058470171138678830),(143,62126769381408),(145,1040455773166624815),(146,131957099806785),(147,1080993118353580239),(153,15704473647),(154,58033752512762662923583502),(155,118211594043530),(158,1121528813869998126),(159,1040455772629164078),(160,123709286916303),(161,8855450585151161884719),(162,8264938577274283081761),(164,15435948079),(165,74961001415153963139481631),(167,105563720744993),(168,16108044399),(169,8671014676761907445807),(170,4766938253468238871738636668289071),(171,15704383535),(172,3210026229741826351135),(174,1040445326933155886),(175,704545),(176,9187564043225844105331),(178,87349096820260003757482022),(180,8892366595152122929266),(182,1121528812058116210),(183,8522949771336083767318),(184,136905372786745),(185,136903493353586),(186,16644522030),(187,594279228572152679355801411608),(190,8634067138824708964486),(191,1523776),(192,1080990367292014639),(194,968387733029568626),(200,8892258490609593229343),(204,1008911880117420065),(206,864778000075456545),(207,1008911879848984609),(211,1121528813870399654),(212,38383933129401461549135914951761985553),(214,1053947874108768303),(217,132506251927576),(218,1058472921126355058),(221,123709756547217),(226,123709286457360),(230,15705161843),(231,8338860649461973041266),(232,16107036719),(240,277330306866150151540777033775),(244,4538444040916359905302),(250,4058675535224957558798),(251,2373319253934111589753369781477423),(252,4132543599405718667321),(253,1121531011081502901),(260,8671010170958089216059),(261,8486367044206531452959),(285,124258908258418),(288,648554084227735584),(289,69520835334965726346870798),(290,1121528813870096557),(293,1017931725836279922),(296,8892389092256384262289),(298,499930348252422166),(300,8254660633),(304,1013430326641557661),(308,815239503753166984),(315,67075511279647),(317,1598813605334491183),(318,9150643533480057020530),(331,1121528806017720367),(337,1121520566324584562),(346,74962256118040382444666910),(354,102816485367922),(358,9187564043225441599641),(361,1040455223611449458),(362,1062978720179241074),(363,1121525515335147634),(370,120410953375858),(372,4095469949128779497494),(377,1080966172868739123),(378,75264192569182096679108723),(385,118207768846459),(390,8523382168583667310797),(404,136352328261805),(406,129208120270962),(410,842271545871089778),(411,15705333875),(422,134705409581170),(423,542281209981985938386473713678),(426,2250764014361208225820),(430,1080990361922691111),(433,75264524642091273853288628),(434,35737886392352),(438,9187564043225844498547),(445,16107815023),(447,1010188391718089751607099252765),(451,66528238829624),(462,436896997912944662),(465,66528238960696),(466,123708950962333),(470,118207768846450),(478,9187559536325937012850),(482,9187564043225575850098),(488,436896997979709465),(491,136355549880457),(498,4462669911486872341406305186078859),(505,7718420539),(510,8892195421527541555231),(513,120410819158130),(524,15705161839),(526,136905372541043),(527,128655411290235),(530,495439944778072078),(534,8486511133003241349142),(556,15705260142),(557,123709286916241),(567,16107126831),(571,8855365002463449587776),(573,120410684416114),(575,134704335839346),(577,508967238280806448),(578,2434168960136523942336522487201836),(580,53332488618016),(581,136905641074802),(583,508967238012370992),(591,1058470171944542378),(598,75264524642109967228846195),(602,48384350666774),(603,47834259308566),(613,9187564032779678744752),(622,15436898419),(624,549489738181656602),(625,7718420571),(639,75264524660120517112094834),(649,968389380619354264),(656,4058720588815631785998),(657,4501523517975896342554),(658,136904768651379),(659,1017933926604423282),(664,1117016966630621298),(666,1013430327111688306),(667,9150643533480191475826),(675,1121528813870293106),(679,1058473471284658290),(681,124259646742642),(682,124259109585010),(688,1058472916428152946),(693,47834259308575),(703,123709756686541),(704,132506251927705),(705,4169428079254035619857),(706,1121528813870358643),(716,9150634525731381903510),(721,9187537021627811831922),(757,120410953269362),(764,136903225057395),(768,596758434119136615022704508942),(774,1103506711463747666),(778,9003029041347177382002),(779,986399381619105906),(783,1017933926738862194),(784,1121530463406276722),(785,35737349390361),(787,117658348617751),(791,1121520564580032626),(792,136904768725107),(795,136905372278937),(800,1085496717980950733),(802,508963937866612783),(804,508963937799503889),(822,116004383023126),(823,544997684231733304),(824,117657073311859),(825,36574212396444478840774694),(827,508942495175139353),(828,35738154827808),(833,224853617901608),(836,218256548134952),(838,3187043),(844,71032952232058840738758770),(845,8892389103803269775531),(849,508960089509019662),(850,1747449987975569480),(859,508942495175229478),(864,72544220164525770350887084),(866,120410952753266),(868,1099002568590942322),(869,12885901422),(870,1085496716705767622),(871,936862535436583047),(878,1049459124130234482),(883,123708950970513),(896,120410952876146),(904,616562451916671906465533198450),(919,8338910223695174844530),(931,8486213898726973644817),(932,1035951066040360999),(948,569517103203547645478492061760),(960,7600923336367873310753),(962,1022373744959938598),(966,1117015867252736089),(967,792727004046802990),(969,1116998271307816990),(980,1117024661869035577),(987,35737349382169),(992,1116998270368292880),(999,4058499894839557218321),(1004,1058459725644046478),(1009,1080947480969355321),(1011,123709756219537),(1012,292764765259030545),(1017,116562259992721),(1019,56628070441002),(1021,1080899648455303200),(1028,544983388030025759),(1029,1008911880251637793),(1032,5050916749138848424991060429242575),(1035,8892366588004559020166),(1036,102266997989522),(1038,132506252337312),(1040,1121528264047370354),(1041,707150362641645626),(1042,1302574),(1044,1067473522573025395),(1045,542281209871246917803211751438),(1049,896276805899272239),(1052,1049465171377447046),(1057,129207784546474),(1061,1117015865775882297),(1063,1531950),(1069,1117005970171084857),(1074,105565599793213),(1075,927847083804196911),(1077,508963385896067089),(1081,16712007737),(1084,131957301846188),(1086,1040445877024571527),(1100,1040445877024710791),(1104,1117021363334103097),(1109,12012945430),(1110,1040455772024537110),(1113,711647911263723535),(1114,56628607311894),(1116,132505379938511),(1117,1121528813870276723),(1118,129207784136843),(1119,1058466322848465038),(1121,986406529451647123),(1122,927828394320977935),(1131,1058473471284396146),(1137,8265069173412978876431),(1139,132506252443855),(1143,1080969473349263407),(1144,136352327991353),(1145,8855364983772758269967),(1151,123709890977992),(1158,9187564043226246914162),(1159,120410617782426),(1161,14630740083),(1169,16710967353),(1180,56628204658710),(1185,14630674542),(1195,66524816048160),(1198,1085496168627699916),(1202,118211795402866),(1204,1121528813870252205),(1205,71333006696401531641987104),(1207,711654513233231905),(1208,8892339564757392293904),(1209,118210990121095),(1212,9187564045425672847533),(1213,1035946126091075698),(1217,36271648864101102483046444),(1219,1085497266461343889),(1221,1058459725509836934),(1223,114363102478471),(1225,968389382498762887),(1227,8302030246898474532978),(1228,1035946125889749192),(1230,4169450602749730758703),(1231,8523391177982414659698),(1236,136904701657257),(1237,136901345615986),(1240,136905574195431),(1249,47832514314271),(1250,986403780672577675),(1252,1040445326731919498),(1253,9003002017000365203609),(1256,8670983144970466771151),(1257,128656685875247),(1261,1121528814205984976),(1264,15435423783),(1270,1008911880251736097),(1277,8188182593),(1283,8523382166934332252302),(1293,8188207151),(1295,16711630958),(1301,129199931744299),(1305,1058466873409265803),(1307,8670960626971792859293),(1308,127008761258150),(1315,118207768879242),(1323,121510733349021),(1326,508942495779250208),(1329,1085496717980852429),(1332,1121523315976560841),(1333,9187564045975429071021),(1335,1035907082286850064),(1344,131955220758575),(1347,132506721067057),(1350,130306826453197),(1352,1017933926738583666),(1354,1035946125889773774),(1356,109407246106646),(1367,986399382491603098),(1368,4169432588351221137455),(1370,13825335343),(1377,10994750418568285085706),(1378,9187564044874642219212),(1392,136904701190297),(1396,7600923336362504347663),(1406,15704997998),(1411,1008911880251703329),(1412,508942496047685664),(1420,1085496716772876464),(1423,1067415241476407344),(1426,136354475982937),(1429,1040448076048335047),(1438,136345952133207),(1439,4169459592354651750414),(1446,15436038191),(1452,11207589910),(1457,7859263336087452590230),(1461,164380478373928),(1463,72543814313632103021019278),(1486,968389379210018962),(1496,436884901741330463),(1498,1121528814205984944),(1499,4501523521824455581746),(1500,132505379938449),(1501,990912328639144093),(1502,1049405240141078593),(1507,37178048031371698632917006),(1509,1058472919313989746),(1510,1121524415823773900),(1511,1058466322915647630),(1514,1117024664621293736),(1519,1017933926738837618),(1520,1121514518809747640),(1522,123709756276893),(1524,4501298320399858393117),(1531,1058466322848104590),(1532,126457662332999),(1540,1080993118353195178),(1542,8634098664021563957402),(1543,35737483599897),(1547,990912328102273181),(1549,1058466323049701515),(1555,1121528812594897041),(1557,128658296397871),(1560,4058499894839288782865),(1567,10200801303),(1568,4538191806897808728081),(1569,1117019159478525991),(1570,927798153926279182),(1575,47832514215967),(1576,117651099926559),(1578,33249260460538089729024031),(1584,136905372786872),(1585,128656685785135),(1588,463918595744325646),(1591,1040445877024596103),(1593,1058470170803527819),(1594,1058466322915647623),(1598,1085496716705767594),(1599,1013430876665806993),(1600,1085496717511073962),(1601,123705796829329),(1614,1121528814205984849),(1620,4058639506428005761055),(1631,1085494517682217105),(1637,131954280636463),(1643,126457662529583),(1644,1053955575388258351),(1646,1121528812259319953),(1647,1085496717980688557),(1648,517963990832963615),(1649,56628070440974),(1651,544997681681260576),(1653,131955220668463),(1657,468430991934480431),(1664,14631256187),(1665,463914195550068767),(1667,74961886858856304440893471),(1671,15705260155),(1672,544992736026746945),(1674,66498779238544706291048588),(1684,15704481907),(1705,15704998011),(1707,119859249930267),(1713,123705595469969),(1725,15705358447),(1739,1085496716705276043),(1742,123158187483167),(1752,1053963273782313099),(1754,113252852031503),(1765,123708950913169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1852043ca63010d 0x1e54196808900c6 0x1cfc41280830096 0x400780370056) (w 0x1dc0bf87ad0616 0x2f5429c40638f86 0x28e41d881e70a9e 0x3ac00583e70732)) (q (w 0x14dc23d809b1466 0x18c0da80f70106 0xac39f88250096 0xdc007832d0002) (w 0x7642bc88d68097 0x235c0ff80ba80c7 0x75a03bc32d07ae 0x444134832903fa))) (q (q (w 0x2ef446b406780ce 0x684264870f00ce 0x1dc0af817b065a 0x20940bf804b0f5a) (w 0xdc000802b0e7e 0x9a033c7c3001e 0x20645b14077818e 0x22619685550212)) (q (w 0x1c2b0815502f1 0x246196817b0086 0x2c04480b71131 0x155405e80430122) (w 0x9c2ef877d010e 0x20940bd832d00ee 0x12c000802b0e7e 0xdc03380831a02)))) (q (q (q (w 0x20c045402b801e 0x2401581b501ee 0x3c01b804b02f6 0xdec015ca1f0013) (w 0x2a021c127006f 0x16140b08011117a 0x13c2b784ad0046 0x240218587034e)) (q (w 0x44c3954011801e 0x1642da40238002 0xa2021c01907da 0x1cc095848910ca) (w 0x43a9872b00fe 0x10c67540298eb6 0x22fc2b486308097 0x16d40ae805f009a))) (q (q (w 0x442e5837b07da 0x12c015800f0012 0xdb2025c5cb0056 0x18cc4d840598b4e) (w 0x119c155839903ae 0x13c4ed8bb50bf2 0x16400780090096 0x4400780090096)) (q (w 0x13402f8b6e8097 0xf9c2da80c102ba 0x16601b800f0096 0x184c15f88250045) (w 0x11c41bd8009004a 0x20a443c8a8d061a 0x442a2800f00b2 0x33ac01540238096))))) (q (q (q (q (w 0x1d52021c0230086 0xbcc15f8753133a 0xc3423887ad0c26 0x16ec4148879151a) (w 0x3c00080230086 0x442a28009004a 0x12c1f3836d0096 0x148a008c00f0012)) (q (w 0x8e39f87a11aae 0x20943ca8009004a 0x2edc3d040438022 0x151415f87950097) (w 0x10e1ed804280b3 0x1d9202fc82500fd 0x25c02185af00b2 0x440078009004a))) (q (q (w 0xbc3d640438b96 0x10e0218036805f 0x1bd202cc097001d 0x43bb87bf0352) (w 0x9431d800f0b3a 0x10c06087650012 0x10c00080c10186 0x7440154043806e)) (q (w 0x19e2e984e28057 0x282021c02b0085 0x149203bcc6115c2 0x303c3878587059a) (w 0xafc00780430e7e 0x2094004817f0eca 0x1e5403b802e80ff 0x240218011012e)))) (q (q (q (w 0x177c4fd4011801e 0x9400087770f12 0x46008807f0012 0x240128029004d) (w 0x4ac5f487268053 0xafc3d6873f00e6 0x1efc27b817f0052 0x2094005804d0f2a)) (q (w 0x641f6815d012e 0xa60048025001e 0x1a3427084c70d49 0x11d42a4812119c2) (w 0xafc3d0804b0e7e 0x1d942ce87950aae 0x24012802900b2 0xac41287ad001e))) (q (q (w 0x1d9410487a08053 0x170c04b8a6b0f2a 0x3c0048029009e 0xdec01340298022) (w 0xbe00480250052 0x25a44bc82a505e9 0xa401780438b0e 0xa6008800f0012)) (q (w 0xca017c5bb0909 0x940008a81104a 0x17a025c0290012 0x31c1f940598002) (w 0x2d643c7405f8066 0x51439a80a701be 0x14c0af80011016 0x16415f805f104a)))))) (q (q (q (q (q (w 0xa4008800f0002 0x67c68a819880a7 0x22e422b82470b0a 0xac4b48979048a) (w 0x3c004800100a6 0xa6014817b0022 0x4401480430096 0x572008c00f0012)) (q (w 0x14f4026816b00b6 0x41f680c909e6 0xf6c08086f48053 0x16743df80230352) (w 0x25c3ca80250c76 0x3c00480110052 0xac412876502fe 0x1dcc033876a8047))) (q (q (w 0x10e000808e8057 0x1bc2015c02b1049 0x174c3738723032e 0xac4128027074a) (w 0x4011817b0086 0x240088029004a 0x240078107001e 0xa601b80238022)) (q (w 0x741f280950015 0x16a42d384ed0f1e 0x4640fe80ad0396 0x25e45da81d700ee) (w 0x11940008363027a 0xbb429284ab0a72 0x22ec29e89b118c2 0xa42c380110c62)))) (q (q (q (w 0x90400780090046 0x18c429c846505fe 0x24008858718c2 0x760bf800f0052) (w 0x5fc00e81ab00b9 0x18c4630853d05fe 0x3c00080290b0e 0x14f2000c0090022)) (q (w 0x5ec01485870c62 0x3c00480110002 0x188407e80708003 0x1c4404983988023) (w 0x2c0e780550546 0x49c085813f023a 0x94237832d14d2 0xdc00780010012))) (q (q (w 0xe641e6811a803b 0x18842a780570916 0xcb400e858705ae 0x600780090002) (w 0x272a004c0810d95 0x3e24585090806 0x46a98151004d 0x8e0008afc803b)) (q (w 0x35ea007c00f140d 0x2042012c0230002 0x55c0ba40299172 0x69a015c0230002) (w 0x37c19b82bf16b2 0x25c3ca87650e7e 0x400e80250056 0x46c2a388b8806f))))) (q (q (q (q (w 0x9400e802b006e 0x209401180010832 0x9620184f0803b 0x8c00081570039) (w 0x297449186448003 0x2a5429c401d8506 0xcac000402385ca 0xde1b380008057)) (q (w 0x2021c2c30001 0xd6c000404b858a 0x14e1118000809b 0x202bc3350001) (w 0x4e400040598276 0x176098800080b7 0x202fc1290001 0x213c00040678686))) (q (q (w 0x20e1b7800080ff 0x2043c33f0001 0xac41140898682 0x24630b80008117) (w 0x2049c9c50001 0x2eec00040958c5e 0x27660d80008137 0xd5201ec02b0079)) (q (w 0x94400040a18056 0x2a660b8000814f 0x2056cc730001 0x107c00040b599be) (w 0x2ee1258000816f 0x2b0a01ac0350001 0x28dc000402b8056 0x3064618000817b)))) (q (q (q (w 0x2a2000c0170001 0x1dda00bc3db09ee 0x2a4409b40c38616 0x132433740c785ca) (w 0x1cec39b873d0f26 0x18e42a98db08193 0x187c36482e5018e 0x1cf40a587b28197)) (q (w 0x2be3ca80af0992 0x2662012c5030049 0x144a068c2e517c2 0x3444cb854101fe) (w 0x8c172870117be 0x6ec1de896e8047 0x3460bd8be5029e 0x1e52070c48f0f7d))) (q (q (w 0x10421240e58ed2 0x8dc5b5803c8083 0x8e45b5802a807b 0x1ed468187888057) (w 0x244c0938ccb0e7e 0x286a075c4dd0302 0x1fc3df80eb1a52 0x2d3403f40eb806e)) (q (w 0x1e2466e86f481ef 0x127c62240fd83ae 0x3fe0ef825f0422 0x1ddc080c8090f85) (w 0x972083c00d0f2a 0x75c07f8593150e 0x244c333800d0f2a 0x1fc0ef8d29016a))))))) (q (q (q (q (q (q (w 0x1e403780fc81ff 0x77c01b810701fe 0x137469480b500fe 0x3ac07b873f0f6a) (w 0xcc0d9814e81d7 0x75460440fd84b2 0x193c20e81fa81ff 0xc243e1870f063a)) (q (w 0x343ca8c4f1012 0x12602480370eee 0x49c1088ca90f11 0x34a4489866701fe) (w 0x3dc3da81df0092 0x1cfc03f84dd01d6 0xc2412a87b68093 0x33c25b40eb81aa))) (q (q (w 0x1adc01e8b08819f 0xc0401ec283023e 0xe8c26681e081ff 0x181415d87bd070e) (w 0x41e4e1836514ba 0x42603f8ceb0089 0x102085c0370eed 0x1b1c01585bd080e)) (q (w 0xc0411b8689090a 0x332c52e8b0904b6 0x33ac0fa87bf0f12 0x1143ca402b86ea) (w 0x155c31d810b0056 0xae03f8ceb0b3a 0x1e243d68b2501e9 0x109451584828083)))) (q (q (q (w 0x43614284430f9e 0x10408681bb0de9 0x4243df87770f12 0x124015807f19d6) (w 0x10603f8ceb1286 0x1f0c3ca830b020d 0xac0208a81001a 0x1cfc024855700fe)) (q (w 0x25e4123896a8057 0x1dc17f80530b86 0x161c07586ff0ca6 0x10603f80450bbe) (w 0xf6c2d38c9d0849 0x9c489878906da 0x1ddc02084ad156a 0x782020c07f006e))) (q (q (w 0xd940f484cd0576 0x1f0c18580b91386 0x1143ca80df004e 0x1042f0855700fe) (w 0x12403f810b156a 0x1fc6da873f0056 0x16d2015c1cd0e7e 0xc041088237005e)) (q (w 0x2c2452e825b0616 0x1fc01b87771996 0xfb43df86670aae 0x2722020cd291226) (w 0x1b45fb88bf00b6 0x34a400686710082 0x11bc03f40419226 0x106024802b0082))))) (q (q (q (q (w 0x13c3ca80bf0f59 0x36489800d005a 0x25c015402d804e 0x18344d840458092) (w 0xba202dc475019a 0x13c02d876b10e6 0x13e06f807f0b0e 0x1ddc3e1830b05d1)) (q (w 0x1143ca80df009e 0x104006807f005a 0x3601b80490056 0x17643b888a105d1) (w 0x4ca015c0df004e 0x1cfc03f800d1a52 0xb61f880ac801b 0x10638787e70de9))) (q (q (w 0x11638687e70de5 0xdd400680410065 0x3408581870316 0x1fc6758943009f) (w 0x1de07e802680b7 0xdc006807f10ce 0x177c03b40ad80b6 0x3405683750322)) (q (w 0x2aba02dc07f00b6 0x262030c05d00c2 0xe6404d84810026 0x202c00c817b14ae) (w 0x3ca009cb0713da 0xea42288c6f066e 0x1841f683e10026 0x27b4405805b00fe)))) (q (q (q (w 0x286c03d4013801a 0x13c489800d00fe 0x61c0bb4061806e 0x1fc4a185d30ee6) (w 0x184006805b009e 0x27c34d404f806e 0x134000804300ce 0x17c0538cbf03ae)) (q (w 0x5ec22b8431086a 0x55c6cb800b1532 0x31bc03f80df1286 0xff44f68b0708ae) (w 0x4c018847500b6 0x124006815f009e 0x13c006817b103a 0x639f803700b6))) (q (q (w 0x1fa006c3090e1d 0xe840674013822a 0x10e1f680c08063 0x1dbc37185830ee5) (w 0x20c00040498ece 0x15405d80ee8003 0xf42026c01f065a 0x13e3b686fd08ee)) (q (w 0x8dc16d802f05a9 0x1e412d86790422 0x1fc14185570002 0x16e18486fe805f) (w 0x1fec02d802f0fc5 0x1cfc03f8ceb009e 0x2c1c000804d0f2a 0x403f863b0162)))))) (q (q (q (q (q (w 0x1e543fd804e80b7 0x5bc042404f960e 0x17e000807f0eea 0xe540eb858b0d31) (w 0xcb405a853104fa 0x1e3402780618cda 0x1cfc03f805b11e2 0x402686270f2a)) (q (w 0x1c42c68020809f 0x1fc07389a902a6 0x40da8021865a 0xa0c0b787bc80b7) (w 0x403f827706ca 0x1cfc03f805f00d2 0x141c2938c7e80bf 0x5ec0a7819d00ba))) (q (q (w 0x19e00081b5065a 0x162c2aa804b03ad 0x190404686990732 0x23c4033805f016a) (w 0x189c02781b500b6 0x403f832d009a 0x13e4f082fa809b 0x3439f807f187e)) (q (w 0x1fa006c04d0eee 0xadc607404d809e 0x1e2413b801b0e1e 0x1cfc3bb800d00fe) (w 0x163c34c400d8106 0x14c36081d70726 0xfa027c32d012a 0x25c006403f8002)))) (q (q (q (w 0x1a6196812680cf 0x1c3c03f83090ff5 0x194c2458bcc80ef 0x1dda03dc0010c9e) (w 0xc24174407780ee 0x2561a689b0810b 0x2c400989fb0036 0xbfc174800100fe)) (q (w 0x189c3bb807f18c2 0x2660068077012e 0x2e7204dc2e51325 0x27e00082e50176) (w 0x244053cc750015 0x400c83ed09fe 0x39c04f8028815b 0x403b80ad0aa2))) (q (q (w 0x1c3a03bc099001a 0x1be204fc07f0cee 0x1efc141809f0c46 0x132a04fc77700fe) (w 0x9cc02b8b19014a 0x1edc08184571b2e 0xc243f480010dea 0x1dc22c870f00fe)) (q (w 0x1cfc0068777013e 0x1c1c06a808480ef 0x1fc03b85dd0e7e 0x313a03bc7770132) (w 0x1c3c184807f13c2 0x1ddc03b873f0f2a 0x40b740778132 0xea447f81b4810b))))) (q (q (q (q (w 0x38c456876d11ce 0x174c3b88773065a 0x1e5404280270bb2 0x1dd4478807f00ce) (w 0x400680d500ee 0x1dba042c72d0dfa 0x1bf406a8085116a 0x1dc478807f0e5a)) (q (w 0x2660b787c2810b 0x19c313800113f6 0x19e042807711e2 0x15c07985551655) (w 0x75a04fc00100fe 0x153c5e5804b0402 0x27c00383b70e5e 0x25c31382e8800f))) (q (q (w 0x1dc478807f00ce 0x2a006c085001a 0x641f680430136 0x23c402640438002) (w 0x1cfc61f8077001a 0xd3a006c0830156 0x1dfc3d1804b80f2 0x1fa033c07f0e6e)) (q (w 0x1943a440318062 0xdc00640779886 0x860008020801b 0x2f7c00f809d00ad) (w 0x216000832d05ca 0x212c42d8b3d01e9 0x155204dc05f0f52 0x26a043c527010e)))) (q (q (q (w 0x439f806901be 0xe6204dc0850f2a 0x21c03f8641011a 0x26c043c001065a) (w 0x27452340218042 0x400682e50e02 0x238c59f87a6811b 0x26e03a876d0e92)) (q (w 0x1e22028c07500a1 0xc0413d409f81ea 0x144627825d0a9a 0x1cec3b988f306ba) (w 0x394238834e80a3 0x2ae03f8ae90ece 0x194c2bc8ab10f11 0x2ac1418bb105fe))) (q (q (w 0x26c39f802100fe 0x84046807f00ea 0x1d400080508173 0x142c05e405180fe) (w 0x167405c8050817b 0x2e6010808d0f2a 0x1cc0448b1f0b69 0x74396407387da)) (q (w 0x1fcc47780c500e6 0x1e5403f80751042 0x263c21c8021011a 0x404880190016) (w 0x1bc200ec0b907da 0x7439d835d1862 0x20843f988ef00ea 0x64005898f0042)))))))) (q (q (q (q (q (q (q (w 0x2e41f680010122 0xc43da401d80fe 0x2b4039c78901be 0x7439f808d0f2a) (w 0x20cc261401d8042 0x31c005854501d2 0x1efc1d6809d00ce 0x1d4006800105ca)) (q (w 0x341a033c02100fe 0xa0c5d8885b0616 0x1fc03a809b0156 0x22406487348113) (w 0x1674033879500a2 0xbea028c01d0042 0x1943ba87bd01fe 0x19606f859d00fe))) (q (q (w 0x1dc032884b189d 0x10c3ca807f00ea 0x8403f8051056a 0x3ec3ba4051803a) (w 0x7dc1c340658ece 0x13244ab8d111762 0x37c1ce87b30616 0xbec00a84b480cf)) (q (w 0x19c0ef83a119e6 0x2bc238882b0876 0x37c03f8cd700f2 0x2fe425a40158f2a) (w 0x543c380678992 0x1e5406f85e100ca 0x8400e8051011a 0x54425842c802b)))) (q (q (q (w 0x2343ca807f01be 0x5639f8021003a 0x2c3f48971131d 0x1fc05f876d1096) (w 0x41f680910032 0x5439f80430f2a 0x260a00ac01d00a2 0x4030401d846e)) (q (w 0xfac03840218f2a 0x2ec57083990016 0xcb400685a3003e 0x2f340a940438002) (w 0x1fc02789a91086 0xcb4310848b0086 0x2b8400840438002 0x34196804314d2))) (q (q (w 0x2f1a008c001002a 0x1e2403c8a1b087e 0x1eb43df807f0f42 0x1bd2021c0150e7e) (w 0x1fc036806f01da 0x1fc4f0807f04ba 0x1fc03a87770506 0x208405983e30f7e)) (q (w 0x1cfc00880430002 0x194c3678838809f 0x1f643f98399086a 0x1b417f86f502e6) (w 0xa0c12e8bb11862 0x1fc03a89e10f7e 0x1463bb87ad0002 0x1cec52e81df01fd))))) (q (q (q (q (w 0x13c028872d0e6e 0x1fc00880750086 0x339c3e140118b3a 0x443bb807f0087) (w 0x2c403f40118f7e 0xf6c290404f8002 0x170c61385b50dea 0x1fc03c81d700a6)) (q (w 0x1fc66b87ad0f12 0x26ac027897b0c6e 0x1460088001001a 0x15941ff849503f1) (w 0x3154634856b096a 0x1e2403c83a105f6 0x1e5406f89e10f6a 0x1fc66b85e100a2))) (q (q (w 0x262a027c011009e 0x14c2e185b5008e 0x18dc181800d03ae 0x146000800d1356) (w 0x292030c2a5130d 0x11c05983f100ae 0x14c2e18c7d0b6a 0x3431b89ab03ae)) (q (w 0x1bd2023c0110002 0x1fa40eb85c300c2 0x5b417f8325063a 0x3403f804701b2) (w 0x40088777009e 0x2d6446b40478e7e 0x8ec0eb82b70b16 0x34c07984b904fa)))) (q (q (q (w 0x2d403f8055003e 0x8200fc001065a 0x443d687c30992 0x1e5406f8795008e) (w 0x7e0238011003e 0x48c531802d000d 0x1fc19680b5003e 0x1e00880150002)) (q (w 0x2c01d80030acd 0xe6426089730736 0x400689650b3a 0x17ec2bc86728007) (w 0xaac00080030b82 0x2ee406e80db0f6a 0x417d80d312ca 0x27841858c410dea))) (q (q (w 0x1704300401580fe 0x542cc800300fe 0x36c06e89651772 0x1e417d86f501a6) (w 0x27843da87891882 0xc2c0068001075a 0x1b2c03f8cd70f86 0x1f0a001c07f19ae)) (q (w 0x1e5406f87ad00ce 0x1c00887770006 0xe6c3c24003808e 0x34c0c28a630d9a) (w 0x403f830b009a 0x1fc4f087b50f86 0x1c0088777002b 0x402001c003008e)))))) (q (q (q (q (q (w 0x1ddc03f801193c2 0x11c00380030f2a 0x5045e740038e7e 0x23bc12e806d118a) (w 0x16c000807f1042 0x1e001800d0fce 0xbfc1088c8102d9 0x2b44628c4f04be)) (q (w 0x1fc3da81df000e 0x343f3805b0002 0x52404687950006 0x1e001805b00fe) (w 0x1efc1418c310389 0x278433380011042 0x7e02d807f001a 0x8602d8051007d))) (q (q (w 0x30c2016c0df0061 0x1e246e586f50502 0x7c0108795005a 0x1ed403f89e10cce) (w 0x7e3bb800d00b6 0x1c00f805b01ed 0x18c32440078006 0x1fc37188ef026a)) (q (w 0x343f387730002 0x2ba403f88670ece 0xc043806900fe 0xbc3d4401f8002) (w 0x37c02f830b10b6 0x7c03f8ceb000e 0x2143ca808700d2 0x100c4e8401f8002)))) (q (q (q (w 0x97414080448043 0x23143da81df1012 0x335c00680f90fce 0x504053402d80fe) (w 0xfb400c80910042 0x1ddc0468795005a 0x1c0018001003e 0x8602187be803f)) (q (w 0x403f806b02d2 0xb40088794805b 0x400f81b500fe 0x463bb80070006) (w 0xd9412e830b1885 0x29bc3e082fa805b 0x54010807e805f 0x1ddc0088001036a))) (q (q (w 0x560018007003e 0x1bc14085dd0059 0x37c6e5802f0f6a 0x3403f80150f2a) (w 0x400f81b5000e 0x1cfc00887770006 0x1d1a003c0330007 0x12421c824318d2)) (q (w 0x320c2a087811166 0x5ec03f808f00b6 0x34003858102be 0x82a008c003029e) (w 0x153c3c088b318d2 0xf4c1e6843908b6 0x941f6839904c2 0x141c02e80bd0152))))) (q (q (q (q (w 0x1c0af817b00fe 0x560008003029e 0x77c2bd81650349 0x1dcc3b7877510d6) (w 0x3407c800100fe 0x860da87b4803f 0x960008007002a 0x57c03c815919c5)) (q (w 0x358c3c0402d83be 0x50c00f8025005a 0x4400a81b500fe 0x1c297800d0b02) (w 0xc000814f028e 0x401040258b3a 0x313c6e580388043 0x7c012802103be))) (q (q (w 0x1fc00a81b50286 0x14bc0af81470b3a 0xc0a780070b02 0x1cfc008800d0002) (w 0x44cf807c8007 0x12c03f400780ba 0x25c17287bf0f12 0x4603f80810002)) (q (w 0x96c07083010039 0x1e421f89c30cf2 0x20404f8789098e 0x1efc141801b056e) (w 0x8dc2cf8484802b 0x270c33c825b0602 0x1a0c1bf401d8506 0xd441a98365060e)))) (q (q (q (w 0x1b443e84390cf2 0x15c3dd8727003a 0xadc14180150032 0x431d801b0f7e) (w 0x9c03f80810aae 0x1fc04080110f2a 0x404a40118f5a 0x1fc14b89fa802b)) (q (w 0x4c00a801b0002 0x5c35140118022 0x1bd200bc07901e2 0x74036806f001e) (w 0x18ec00680010f76 0x1efc03f80810aae 0x5c3c4801b056e 0x2044fd807f0f7e))) (q (q (w 0x1c3ca87ad00fe 0x151c562400f8022 0x5e02e800101ae 0x6c00b8c6313f5) (w 0x1e540078013002a 0x1e03f8011000e 0x5f4049840d0a31 0x1b14172800b001f)) (q (w 0x314401a800101ce 0x6c3da82b703be 0x46003807f0aa2 0x145ef800f00ad) (w 0x39c00686c505ca 0x4407b40058002 0x854050400f800e 0xc043fb803d1612))))))) (q (q (q (q (q (w 0x77c1418a5d060e 0x1fc61587b50f7e 0x3e003800f028e 0x243c40b86dd12b9) (w 0xb942f580050116 0x154407384d90d8a 0xa403940058002 0x39c00780050f2a)) (q (w 0x43bb80070aa2 0x343c09240058006 0x1e00287770006 0x1468781ad00fd) (w 0x414329400f8006 0x462c38001078a 0x37c22c817105d1 0x1c00780110f2a))) (q (q (w 0x1e002800300fe 0xc03f8c2b08b1 0x1cfc0028007001f 0xe6c08b8c0c800b) (w 0xbf40ec85750ae2 0xac3ca4007856e 0x16436e80068023 0x3a404b800b0f12)) (q (w 0x3403f80a301a6 0x1e01a801b0002 0x270c005c0c30f85 0x6c15b80070f2a) (w 0x1fc0018cd8800f 0x25c0018005000e 0xc03f80070022 0x336403f4007800a)))) (q (q (q (w 0x25c00180071a1e 0x343c002807f0022 0x22aa003c003000e 0x27ec06f801b0016) (w 0x1e5403f8c2b0eee 0xc2a880010196 0x3a002c005000e 0x367439f8005000e)) (q (w 0x11fc2bf40058e7e 0xd9417f864f00f6 0x1f9c0eb890d11de 0x4006807f15c2) (w 0x2c3f48040800f 0x3407c807f000e 0x343c00d80b7000a 0x8a003c0030eee))) (q (q (w 0x343c07385350166 0x1462880010aa2 0x1ed40ef801b056e 0x3e03f8003000e) (w 0x1f0c06588090f29 0x15443da81df001e 0x1fc6878777000e 0x1e39f80030002)) (q (w 0xc03f809713a5 0x2434004400f800e 0x1fc4d58ae103ae 0x1c0028003001a) (w 0x1c01340098002 0x2400780108027 0x1e003800300fe 0x1fc0038c2b0025))))) (q (q (q (w 0x9a003c73f0006 0x160404080d105a6 0x1fc002800d029e 0x2600080070006) (w 0x9c000800b0131 0x1c0a785810102 0xc03f8005001a 0x1c0af80df0012)) (q (w 0x1ed415b89388003 0x37c001807f0036 0x9c000800702be 0x340a785810102) (w 0x1fc0038003000a 0x1b80830e7e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h62 h91 h95 h97 h108 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1000 82),(R u34 Z1910 34),(R Z2911 u128 128)⟩,⟨Z333,Z1190,Z2097,Z3327⟩,⟨Z599,(R u27 Z1395 27),Z2344,Z3929⟩,⟨Z780,(R (R Z1631 u31 31) u160 160),(R Z2670 u50 50),Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1057,Z1970,(R (R Z2961 u123 123) u125 125)⟩,⟨Z387,Z1222,(R u98 Z2148 98),Z3602⟩,⟨Z634,Z1438,(R u63 Z2392 63),Z3956⟩,⟨Z796,Z1763,Z2719,(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1107 82),Z2020,(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z449 65),(R Z1260 u17 17),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3794⟩,⟨Z668,(R u95 Z1487 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z4019⟩,⟨Z819,(R Z1796 u97 97),Z2782,(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨Z282,Z1156,Z2055,(R u63 Z3232 63)⟩,⟨Z539,(R u18 Z1306 18),(R Z2299 u173 173),Z3902⟩,⟨Z721,Z1540,(R (R Z2615 u59 59) u179 179),Z4061⟩,⟨(R Z940 u17 17),Z1880,Z2859,(R Z940 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1010 82),(R u34 Z1918 34),Z2930⟩,⟨Z342,Z1199,Z2106,Z3489⟩,⟨Z612,(R u27 Z1400 27),Z2362,Z3935⟩,⟨Z784,(R u95 Z1638 95),Z2679,(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨Z172,Z1065,(R Z1984 u167 167),(R (R Z2990 u50 50) u62 62)⟩,⟨Z403,Z1226,(R u98 Z2161 98),Z3635⟩,⟨Z650,(R Z1442 u91 91),(R u63 Z2399 63),Z3963⟩,⟨Z805,Z1778,Z2733,Z4138⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1115 82),Z2040,Z3112⟩,⟨Z486,Z1280,Z2229,Z3817⟩,⟨(R Z694 u142 142),Z1502,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4025⟩,⟨Z823,(R u34 Z1811 34),(R (R Z2804 u114 114) u126 126),Z823⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1163 95),Z2060,(R u63 Z3239 63)⟩,⟨Z547,(R u82 Z1323 82),Z2309,Z3908⟩,⟨Z751,(R u127 (R u95 Z1588 95) 127),Z2623,Z4068⟩,⟨Z962,Z1887,(R Z2881 u184 184),Z962⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1023,(R u98 Z1938 98),(R (R Z2935 u59 59) u185 185)⟩,⟨Z346,Z1210,(R Z2115 u97 97),Z3496⟩,⟨(R Z616 u108 108),(R u27 Z1404 27),(R Z2376 u126 126),Z3940⟩,⟨Z788,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z4120⟩⟩,⟨⟨Z185,(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),Z3001⟩,⟨(R u1 Z421 1),Z1230,(R (R Z2191 u59 59) u171 171),Z3661⟩,⟨Z654,Z1465,(R Z2458 u176 176),Z3970⟩,⟨Z811,Z1782,(R (R Z2748 u119 119) u125 125),Z4154⟩⟩,⟨⟨(R u65 Z237 65),Z1126,Z2044,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z510 u66 66),(R Z1286 u81 81),Z2236,Z3849⟩,⟨Z702,Z1512,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u63 Z2814 63),(R u82 Z906 82)⟩⟩,⟨⟨Z309,(R Z1178 u119 119),Z2064,(R u63 Z3270 63)⟩,⟨(R Z561 u91 91),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3914⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1599 95) 127),(R (R Z2642 u119 119) u123 123),Z4074⟩,⟨Z970,Z1894,Z2898,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1038,(R u98 Z1949 98),Z2948⟩,⟨Z351,Z1215,(R u34 Z2125 34),Z3521⟩,⟨Z622,Z1432,(R Z2381 u126 126),Z3950⟩,⟨Z792,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z4127⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1083 18),Z2011,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u65 Z441 65),(R u27 Z1236 27),Z2211,Z3756⟩,⟨Z663,(R (R Z1473 u31 31) u157 157),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3976⟩,⟨Z815,Z1792,(R (R Z2752 u119 119) u125 125),Z4160⟩⟩,⟨⟨Z249,(R (R Z1151 u31 31) u151 151),Z2051,(R u63 Z3137 63)⟩,⟨(R u27 Z522 27),(R u18 Z1297 18),Z2276,Z3895⟩,⟨Z717,Z1529,Z2601,Z4055⟩,⟨Z917,(R Z1850 u108 108),(R u63 Z2821 63),Z917⟩⟩,⟨⟨Z320,Z1186,Z2091,(R u63 Z3274 63)⟩,⟨Z565,(R (R (R (R u27 Z1364 27) u31 31) u59 59) u155 155),Z2330,Z3919⟩,⟨(R Z772 u111 111),(R (R Z1627 u31 31) u160 160),Z2647,Z4103⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1007 82),(R u34 Z1911 34),Z2912⟩,⟨Z335,Z1191,Z2100,Z3328⟩,⟨Z603,(R u27 Z1397 27),Z2356,Z3930⟩,⟨Z781,(R u95 Z1633 95),(R Z2671 u50 50),Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1058,(R Z1979 u167 167),(R (R Z2964 u123 123) u125 125)⟩,⟨Z400,Z1223,(R u98 Z2151 98),Z3613⟩,⟨Z645,Z1439,(R u63 Z2394 63),Z3957⟩,⟨Z797,Z1764,(R Z2722 u181 181),Z4135⟩⟩,⟨⟨(R Z218 u133 133),(R u82 Z1109 82),Z2021,(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z450 65),Z1267,(R (R Z2222 u111 111) u123 123),Z3799⟩,⟨Z669,(R Z1498 u125 125),(R (R Z2487 u108 108) u128 128),Z4022⟩,⟨Z820,(R u34 Z1800 34),Z2783,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨Z287,(R u95 Z1157 95),Z2056,(R u63 Z3234 63)⟩,⟨Z542,(R u82 Z1316 82),(R Z2300 u173 173),Z3903⟩,⟨Z722,(R Z1548 u126 126),(R (R Z2616 u59 59) u179 179),Z4063⟩,⟨Z949,Z1881,Z2869,Z949⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1011 82),(R u98 Z1932 98),Z2932⟩,⟨Z343,Z1200,Z2109,Z3491⟩,⟨(R Z613 u108 108),(R u27 Z1401 27),Z2364,Z3936⟩,⟨Z785,(R u95 Z1640 95),Z2680,Z4114⟩⟩,⟨⟨Z175,Z1069,Z1985,(R (R Z2991 u50 50) u62 62)⟩,⟨Z404,Z1227,(R u98 Z2163 98),Z3639⟩,⟨Z651,Z1447,(R u63 Z2401 63),Z3965⟩,⟨Z807,Z1779,Z2736,Z4139⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1119 82),Z2041,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z497,(R (R Z1282 u81 81) u91 91),Z2230,Z3823⟩,⟨(R Z695 u142 142),Z1503,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4028⟩,⟨Z824,(R u34 Z1813 34),(R (R Z2805 u114 114) u126 126),Z824⟩⟩,⟨⟨(R Z299 u66 66),(R u95 Z1166 95),Z2061,(R u63 Z3244 63)⟩,⟨Z551,(R u82 Z1328 82),Z2320,Z3909⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1589 95) 127),Z2630,Z4069⟩,⟨(R (R Z964 u81 81) u91 91),Z1888,(R Z2883 u184 184),(R (R Z964 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1025,(R u98 Z1942 98),(R (R Z2938 u59 59) u185 185)⟩,⟨Z347,Z1211,(R Z2116 u97 97),Z3498⟩,⟨(R Z617 u108 108),Z1407,(R Z2378 u126 126),Z3945⟩,⟨Z789,(R u98 Z1735 98),Z2691,Z4122⟩⟩,⟨⟨Z187,(R Z1074 u81 81),(R (R Z2008 u111 111) u119 119),Z3007⟩,⟨(R u1 Z426 1),Z1231,(R (R Z2193 u59 59) u171 171),Z3665⟩,⟨Z657,(R (R Z1469 u31 31) u157 157),(R Z2459 u176 176),Z3971⟩,⟨Z812,Z1789,(R Z2749 u119 119),Z4156⟩⟩,⟨⟨(R u65 Z238 65),Z1129,Z2045,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z512,(R (R Z1287 u81 81) u91 91),Z2240,Z3854⟩,⟨Z713,Z1514,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4050⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R u63 Z2815 63),(R u82 Z907 82)⟩⟩,⟨⟨Z310,Z1182,Z2067,(R u63 Z3271 63)⟩,⟨(R Z562 u91 91),(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3916⟩,⟨(R u95 Z762 95),(R u95 (R Z1600 u91 91) 95),(R Z2644 u123 123),Z4075⟩,⟨(R u18 Z971 18),Z1898,Z2901,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1046 u17 17),Z1958,Z2958⟩,⟨Z353,Z1216,(R u34 Z2128 34),Z3546⟩,⟨Z628,Z1433,(R u63 Z2385 63),Z3951⟩,⟨Z793,Z1746,(R Z2699 u114 114),Z4128⟩⟩,⟨⟨Z194,(R u18 Z1087 18),Z2013,Z3071⟩,⟨(R u65 Z443 65),(R u27 Z1239 27),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3765⟩,⟨Z664,(R u95 Z1475 95),(R (R Z2483 u108 108) u111 111),Z3977⟩,⟨Z816,(R Z1793 u97 97),Z2753,(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨Z275,(R (R Z1153 u31 31) u151 151),Z2052,(R u63 Z3138 63)⟩,⟨(R u27 Z524 27),(R u18 Z1299 18),Z2284,Z3896⟩,⟨Z718,Z1532,Z2604,Z4056⟩,⟨(R u27 Z922 27),Z1852,(R u63 Z2823 63),(R u27 Z922 27)⟩⟩,⟨⟨Z328,Z1187,Z2093,Z3317⟩,⟨Z593,(R (R (R (R u27 Z1366 27) u31 31) u59 59) u155 155),Z2331,Z3924⟩,⟨Z777,(R (R Z1628 u31 31) u160 160),Z2652,Z4104⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),(R Z2908 u119 119),(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R u34 Z1916 34),Z2919⟩,⟨Z336,Z1192,Z2102,Z3469⟩,⟨Z605,(R u27 Z1398 27),Z2357,Z3931⟩,⟨Z782,(R u95 Z1635 95),(R Z2673 u50 50),Z4111⟩⟩,⟨⟨Z139,Z1059,(R Z1982 u167 167),Z2965⟩,⟨Z401,Z1224,(R u98 Z2152 98),Z3632⟩,⟨Z646,Z1440,(R u63 Z2396 63),Z3959⟩,⟨Z803,(R Z1770 u33 33),(R Z2726 u181 181),Z4136⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),Z2031,(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z452 65),Z1268,Z2224,Z3800⟩,⟨Z670,Z1500,Z2488,Z4023⟩,⟨Z821,(R u34 Z1802 34),Z2789,Z821⟩⟩,⟨⟨Z288,Z1158,Z2057,(R u63 Z3235 63)⟩,⟨Z543,(R u82 Z1319 82),(R Z2302 u173 173),Z3906⟩,⟨Z723,(R Z1551 u126 126),(R (R Z2619 u59 59) u179 179),(R (R Z4064 u62 62) u126 126)⟩,⟨Z950,Z1882,Z2874,Z950⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u185 185)⟩,⟨Z344,Z1202,(R Z2112 u97 97),Z3493⟩,⟨(R Z614 u108 108),(R u27 Z1402 27),Z2368,Z3938⟩,⟨Z786,(R Z1658 u128 128),Z2681,Z4115⟩⟩,⟨⟨Z176,(R Z1070 u81 81),Z1991,Z2994⟩,⟨Z405,Z1228,(R Z2166 u108 108),Z3641⟩,⟨Z652,Z1453,(R u63 Z2402 63),Z3966⟩,⟨Z808,Z1780,Z2745,(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1120 82),Z2042,(R (R Z3119 u123 123) u128 128)⟩,⟨Z498,(R (R Z1283 u81 81) u91 91),Z2231,Z3847⟩,⟨Z698,Z1506,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4029⟩,⟨Z828,(R u98 Z1826 98),(R u63 Z2808 63),Z828⟩⟩,⟨⟨Z300,(R u95 Z1169 95),Z2062,(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z556,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3912⟩,⟨Z755,(R u127 (R u95 Z1594 95) 127),Z2636,Z4070⟩,⟨(R (R Z967 u81 81) u91 91),Z1892,(R Z2884 u184 184),(R (R Z967 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1027,(R u98 Z1943 98),Z2946⟩,⟨Z348,Z1212,(R u34 Z2119 34),Z3500⟩,⟨Z618,Z1412,(R Z2379 u126 126),Z3946⟩,⟨Z790,(R u98 Z1736 98),Z2692,(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R (R Z3012 u114 114) u126 126)⟩,⟨(R u65 Z437 65),Z1234,(R (R Z2195 u59 59) u171 171),Z3703⟩,⟨Z659,(R (R Z1470 u31 31) u157 157),(R Z2460 u176 176),Z3972⟩,⟨Z813,Z1790,(R (R Z2750 u119 119) u125 125),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1136,Z2046,(R u63 Z3135 63)⟩,⟨(R u27 Z518 27),Z1288,Z2241,Z3866⟩,⟨Z715,(R Z1525 u62 62),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4053⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R u63 Z2817 63),(R u82 Z910 82)⟩⟩,⟨⟨Z314,Z1184,Z2076,(R u63 Z3272 63)⟩,⟨(R Z563 u91 91),Z1337,(R (R Z2328 u111 111) u125 125),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u95 Z764 95),Z1606,(R (R Z2645 u119 119) u123 123),Z4077⟩,⟨(R u18 Z981 18),(R Z1899 u97 97),Z2904,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1048 u17 17),Z1959,(R (R Z2959 u123 123) u125 125)⟩,⟨Z380,Z1217,(R u34 Z2131 34),Z3553⟩,⟨Z630,Z1436,(R u63 Z2388 63),Z3952⟩,⟨Z794,Z1751,Z2700,Z4129⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1088 18),Z2016,Z3087⟩,⟨(R u65 Z446 65),(R u27 Z1247 27),(R (R Z2218 u108 108) u111 111),Z3773⟩,⟨Z665,(R u95 Z1484 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3979⟩,⟨Z817,(R Z1794 u97 97),(R (R Z2778 u50 50) u62 62),Z4163⟩⟩,⟨⟨Z277,(R (R Z1154 u31 31) u151 151),Z2053,(R u63 Z3139 63)⟩,⟨(R u27 Z529 27),(R u18 Z1302 18),(R Z2297 u173 173),Z3897⟩,⟨Z719,Z1534,Z2606,Z4059⟩,⟨(R u27 Z934 27),Z1866,(R u63 Z2824 63),(R u27 Z934 27)⟩⟩,⟨⟨Z330,Z1188,Z2094,Z3318⟩,⟨Z594,(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),Z2333,Z3925⟩,⟨Z778,(R (R Z1629 u31 31) u160 160),Z2655,Z4105⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2909 u119 119) u128 128),(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R u34 Z1917 34),Z2922⟩,⟨Z341,Z1196,Z2103,Z3488⟩,⟨Z608,(R u27 Z1399 27),Z2359,Z3934⟩,⟨Z783,(R u95 Z1637 95),Z2678,Z4112⟩⟩,⟨⟨Z146,Z1064,(R Z1983 u167 167),Z2969⟩,⟨Z402,Z1225,(R u98 Z2160 98),Z3633⟩,⟨Z648,(R Z1441 u91 91),(R u63 Z2398 63),(R (R Z3960 u62 62) u126 126)⟩,⟨Z804,Z1777,Z2732,Z4137⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),Z2039,(R (R Z3096 u59 59) u188 188)⟩,⟨Z455,Z1271,Z2228,Z3813⟩,⟨Z671,Z1501,Z2499,Z4024⟩,⟨Z822,(R u34 Z1810 34),Z2795,Z822⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1160 95),Z2059,(R u63 Z3238 63)⟩,⟨Z545,(R u82 Z1322 82),Z2307,Z3907⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),(R (R Z2620 u59 59) u179 179),Z4067⟩,⟨Z953,Z1886,Z2878,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1021,(R u98 Z1937 98),(R (R Z2934 u59 59) u185 185)⟩,⟨Z345,Z1205,(R Z2114 u97 97),Z3495⟩,⟨(R Z615 u108 108),(R u27 Z1403 27),Z2370,(R (R Z3939 u62 62) u126 126)⟩,⟨Z787,(R u34 Z1720 34),Z2682,Z4118⟩⟩,⟨⟨Z184,(R Z1071 u81 81),Z1997,Z2995⟩,⟨Z406,Z1229,Z2170,Z3644⟩,⟨Z653,Z1454,Z2435,Z3969⟩,⟨Z810,Z1781,(R (R Z2747 u119 119) u125 125),Z4153⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1121 82),Z2043,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R (R Z1285 u81 81) u91 91),Z2233,Z3848⟩,⟨Z701,Z1508,Z2525,Z4030⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R u63 Z2811 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z308,(R u95 Z1172 95),Z2063,(R u63 Z3269 63)⟩,⟨(R Z559 u91 91),(R u82 Z1331 82),(R Z2324 u111 111),Z3913⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123),Z4073⟩,⟨(R (R Z969 u81 81) u91 91),Z1893,Z2897,(R (R Z969 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1037,(R u98 Z1948 98),Z2947⟩,⟨Z350,Z1213,(R u34 Z2122 34),Z3517⟩,⟨Z621,Z1413,(R Z2380 u126 126),Z3949⟩,⟨Z791,(R u98 Z1739 98),(R Z2696 u114 114),Z4124⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R (R Z3016 u114 114) u126 126)⟩,⟨(R u65 Z440 65),Z1235,(R (R Z2196 u59 59) u171 171),Z3704⟩,⟨Z660,(R (R Z1471 u31 31) u157 157),Z2476,Z3975⟩,⟨Z814,Z1791,(R Z2751 u125 125),Z4158⟩⟩,⟨⟨Z244,Z1142,Z2047,(R u63 Z3136 63)⟩,⟨Z519,(R u18 Z1293 18),Z2242,Z3868⟩,⟨Z716,Z1528,Z2594,Z4054⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),(R u63 Z2820 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z317,Z1185,(R Z2089 u33 33),(R u63 Z3273 63)⟩,⟨(R Z564 u91 91),(R (R (R (R u27 Z1363 27) u31 31) u59 59) u155 155),Z2329,Z3918⟩,⟨(R u95 Z767 95),Z1623,(R (R Z2646 u119 119) u123 123),(R (R Z4078 u62 62) u126 126)⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1053,Z1964,(R (R Z2960 u123 123) u125 125)⟩,⟨Z382,Z1218,(R u34 Z2132 34),Z3559⟩,⟨Z632,Z1437,(R u63 Z2390 63),Z3955⟩,⟨Z795,Z1752,Z2709,Z4131⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1103 82),Z2019,Z3091⟩,⟨(R u65 Z447 65),(R u27 Z1248 27),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3774⟩,⟨Z667,(R u95 Z1485 95),(R (R Z2485 u111 111) u128 128),(R (R Z3980 u62 62) u126 126)⟩,⟨Z818,(R Z1795 u97 97),(R (R Z2779 u50 50) u62 62),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z281,(R (R Z1155 u31 31) u151 151),Z2054,(R u63 Z3140 63)⟩,⟨(R u27 Z531 27),(R u18 Z1303 18),(R Z2298 u173 173),Z3900⟩,⟨Z720,Z1538,Z2613,Z4060⟩,⟨(R u27 Z935 27),(R Z1877 u33 33),(R u63 Z2826 63),(R u27 Z935 27)⟩⟩,⟨⟨Z331,Z1189,Z2096,Z3325⟩,⟨Z597,Z1394,Z2342,Z3928⟩,⟨Z779,(R (R Z1630 u31 31) u160 160),Z2656,Z4108⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
