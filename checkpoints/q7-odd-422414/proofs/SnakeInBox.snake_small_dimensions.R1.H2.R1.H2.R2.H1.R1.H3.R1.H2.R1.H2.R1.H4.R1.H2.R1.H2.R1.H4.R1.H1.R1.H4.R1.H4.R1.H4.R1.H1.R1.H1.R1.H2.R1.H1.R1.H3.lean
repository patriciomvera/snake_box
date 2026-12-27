import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2571129 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 56628540153895) (lf 6241787981) (lf 3162451)) (node (lf 3154370575) (lf 15906218155) (lf 1761367) (lf 102264782405656)) (node (lf 118207768879239) (lf 12416622741) (lf 15705358563) (lf 118207768879239)) (node (lf 6862900449933387776138) (lf 12685058205) (lf 208914994790492) (lf 6862900449933387776138))) (node (node (lf 11208417415) (lf 1035923583082487942) (lf 5436399631) (lf 3539297)) (node (lf 114910844559497) (lf 97318524477583) (lf 729175) (lf 100066161770526)) (node (lf 84122774184073) (lf 101717107859607) (lf 7047274537) (lf 84122774184073)) (node (lf 8117288054694580748428) (lf 103366442483872) (lf 3547567) (lf 8117288054694580748428))) (node (node (lf 5033287691) (lf 15637749897) (lf 63228026200147) (lf 3424627)) (node (lf 12013756563) (lf 11879653521) (lf 120960977617098) (lf 117660227125306)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 7315742765) (lf 7969822190145161560200)) (node (lf 87971601793174) (lf 126457260597382) (lf 3309861) (lf 87971601793174))) (node (node (lf 112710479093899) (lf 102816082649227) (lf 981902380739747986) (lf 3473791)) (node (lf 47830836387863) (lf 133603213631667) (lf 121510666338460) (lf 1917034)) (node (lf 87421711769747) (lf 102816351084699) (lf 133605831098546) (lf 87421711769747)) (node (lf 10805829789) (lf 6107537483) (lf 3309881) (lf 10805829789)))) (node (node (node (lf 9799024774) (lf 10847144912192706764806) (lf 14832738507) (lf 3424599)) (node (lf 96216999387271) (lf 12684992653) (lf 1540278906820018198) (lf 128653061865496)) (node (lf 118209782145171) (lf 16443154581) (lf 1612345848116297798) (lf 118209782145171)) (node (lf 8043618171440365453450) (lf 4228341807) (lf 3129406) (lf 8043618171440365453450))) (node (node (lf 22541666230281) (lf 3825541159) (lf 183623811121166) (lf 3359079)) (node (lf 7674638256168252850312) (lf 792729753094504590) (lf 729173) (lf 126454441230366)) (node (lf 119307280507017) (lf 101167352135830) (lf 15638003880) (lf 119307280507017)) (node (lf 8117414157133615890572) (lf 1745101) (lf 3490077) (lf 8117414157133615890572))) (node (node (lf 11476770955) (lf 58827026571307) (lf 63228026183699) (lf 3449251)) (node (lf 1220629) (lf 63225610018867) (lf 1810525) (lf 1523770)) (node (lf 32437673631771) (lf 12416622745) (lf 15906717868) (lf 32437673631771)) (node (lf 1318945) (lf 14027399367) (lf 3309863) (lf 1318945))) (node (node (lf 918828891648401546) (lf 837765199746654346) (lf 6241820755) (lf 85771570872336)) (node (lf 47832446984211) (lf 1089973376620331187) (lf 6241787937) (lf 47832446984211)) (node (lf 102814874558611) (lf 102816283967642) (lf 958549) (lf 102814874558611)) (node (lf 88521223381137) (lf 7181262859) (lf 3522875) (lf 88521223381137)))) (node (node (node (lf 4764852231) (lf 100616656707719) (lf 15906513101) (lf 3490139)) (node (lf 711647915559436422) (lf 1433647) (lf 118761685926086) (lf 102265050841116)) (node (lf 118209782145159) (lf 31339772698647) (lf 128108608643271) (lf 118209782145159)) (node (lf 85837127663781805736280076) (lf 4228243487) (lf 3227907) (lf 85837127663781805736280076))) (node (node (lf 110511187435657) (lf 11879653543) (lf 663625) (lf 3309929)) (node (lf 5570256915) (lf 1450033) (lf 119311441666201) (lf 100067235512366)) (node (lf 119307280490633) (lf 31339772813337) (lf 1630361895557480490) (lf 119307280490633)) (node (lf 17044242358287) (lf 56630687899719) (lf 3473695) (lf 17044242358287))) (node (node (lf 13624270987) (lf 58827026554891) (lf 120410953392339) (lf 3391869)) (node (lf 117108525703317) (lf 63225610002451) (lf 6241869853) (lf 128657222615126)) (node (lf 50031738724379) (lf 32439015923739) (lf 1666395641519816786) (lf 50031738724379)) (node (lf 2214846481) (lf 14564335817) (lf 3506479) (lf 2214846481))) (node (node (lf 25840603766799) (lf 4094009387) (lf 16443416787) (lf 119856431841296)) (node (lf 47832446984199) (lf 1482805) (lf 193519952724000) (lf 47832446984199)) (node (lf 120409073885339) (lf 4094124061) (lf 16443408564) (lf 120409073885339)) (node (lf 725166411895472272) (lf 129206375243915) (lf 3178821) (lf 725166411895472272)))) (node (node (node (lf 13355786375) (lf 127005875364007) (lf 15906480269) (lf 3408225)) (node (lf 783713206178758790) (lf 11142112670088899674126) (lf 1777753) (lf 128653330300956)) (node (lf 7896026205551422750854) (lf 11437260579666835849238) (lf 127558852591782) (lf 7896026205551422750854)) (node (lf 103914386137229) (lf 1548449) (lf 3350935) (lf 103914386137229))) (node (node (lf 1138699) (lf 12416589993) (lf 14027391120) (lf 3309933)) (node (lf 14161191059) (lf 11879702697) (lf 1558296054712647754) (lf 119858981978166)) (node (lf 7969714099905612644488) (lf 3825655833) (lf 129758144315562) (lf 7969714099905612644488)) (node (lf 10551816850382935736334) (lf 127008023060679) (lf 3244321) (lf 10551816850382935736334))) (node (node (lf 7453250302387237781643) (lf 96218878664843) (lf 133605361377491) (lf 3359103)) (node (lf 1237015) (lf 102816485367955) (lf 761885) (lf 1785946)) (node (lf 50029859659787) (lf 11584834533905444192282) (lf 134156727894226) (lf 50029859659787)) (node (lf 2214797329) (lf 14564270217) (lf 3424567) (lf 2214797329))) (node (node (lf 2080497675) (lf 7315365933) (lf 14564368533) (lf 85772107743256)) (node (lf 87421443301511) (lf 12685058227) (lf 194620672491619) (lf 87421443301511)) (node (lf 120407194820747) (lf 12685107373) (lf 206715971502136) (lf 120407194820747)) (node (lf 1482925) (lf 128656552321162) (lf 3342667) (lf 1482925))))) (node (node (node (node (lf 1138823) (lf 30239724199943) (lf 7315529805) (lf 3342675)) (node (lf 87420906365067) (lf 12685025453) (lf 1540279456911474758) (lf 117657945423896)) (node (lf 118209782161559) (lf 16443187381) (lf 16242229475) (lf 118209782161559)) (node (lf 8043492070650799079562) (lf 12684992669) (lf 208914994790460) (lf 8043492070650799079562))) (node (node (lf 13355901063) (lf 1035927981128999046) (lf 5033746447) (lf 3162467)) (node (lf 6493974569610265067656) (lf 96218744414351) (lf 5973401625) (lf 102265185058846)) (node (lf 101715094462613) (lf 100617327796375) (lf 1621353597059530792) (lf 101715094462613)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 3383707) (lf 8117414157133615939732))) (node (node (lf 2885902347) (lf 8560118009301034123400) (lf 63228026216531) (lf 3252619)) (node (lf 14161240211) (lf 797232803100295312) (lf 120960977617050) (lf 119859250413626)) (node (lf 1269787) (lf 12416639145) (lf 1639370194860736556) (lf 1269787)) (node (lf 87971601793166) (lf 5973352521) (lf 3326245) (lf 87971601793166))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 1089988771796639890) (lf 3506559)) (node (lf 47832447000599) (lf 133602945163411) (lf 121510666272924) (lf 133056611369066)) (node (lf 87421711769739) (lf 103366643826858) (lf 2007157) (lf 87421711769739)) (node (lf 88521357598865) (lf 7181279307) (lf 3359035) (lf 88521357598865)))) (node (node (node (lf 1105927) (lf 100617059377319) (lf 15906480331) (lf 3490135)) (node (lf 96217938927759) (lf 15906349229) (lf 119311441748119) (lf 1245208)) (node (lf 100615985488007) (lf 9002857885867424759956) (lf 1612345848116297766) (lf 100615985488007)) (node (lf 8043618172539877081226) (lf 4228341791) (lf 3162371) (lf 8043618172539877081226))) (node (node (lf 84122371432583) (lf 7046766631) (lf 183623408467982) (lf 3424615)) (node (lf 7674638256168252833928) (lf 96768768688270) (lf 729161) (lf 128653464518686)) (node (lf 119309428007063) (lf 101167352037526) (lf 1925227) (lf 119309428007063)) (node (lf 1302559) (lf 14228750536) (lf 3359007) (lf 1302559))) (node (node (lf 13624254603) (lf 58827831877675) (lf 12470404365078758055954) (lf 3187075)) (node (lf 29139004497941) (lf 63225878454323) (lf 6241869909) (lf 133053390143546)) (node (lf 50029859676187) (lf 12416524441) (lf 15906472108) (lf 50029859676187)) (node (lf 18144022470681) (lf 14564270279) (lf 3326247) (lf 18144022470681))) (node (node (lf 918828892453707914) (lf 1053944579064430763) (lf 7852433429) (lf 86871082516496)) (node (lf 30238650327047) (lf 1089971177462849682) (lf 193520221225040) (lf 30238650327047)) (node (lf 120407060603027) (lf 1548349) (lf 958517) (lf 120407060603027)) (node (lf 10805813401) (lf 12175328519691929477130) (lf 3277119) (lf 10805813401)))) (node (node (node (lf 2617434119) (lf 127005875314855) (lf 14027432077) (lf 3539291)) (node (lf 783705509597364358) (lf 26941189349415) (lf 118761685926038) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 127008828350631) (lf 6715326495144419672198)) (node (lf 121506840682651) (lf 11732412989545260630046) (lf 3260675) (lf 121506840682651))) (node (node (lf 110512261243017) (lf 12416524455) (lf 663569) (lf 3391851)) (node (lf 10134659219) (lf 1369121227708629008) (lf 119311374647496) (lf 1425454)) (node (lf 119309428007061) (lf 3825655861) (lf 129207851638955) (lf 119309428007061)) (node (lf 10551816850933027127318) (lf 6912925767) (lf 3490079) (lf 10551816850933027127318))) (node (node (lf 11476885643) (lf 58827831861259) (lf 133605092925651) (lf 3416479)) (node (lf 954862087250813074) (lf 102816619602099) (lf 6241869853) (lf 1753174)) (node (lf 32437673615379) (lf 11584834534455804051498) (lf 1666395641519816754) (lf 32437673615379)) (node (lf 18143888220177) (lf 15638077641) (lf 3522863) (lf 18143888220177))) (node (node (lf 2080514063) (lf 7315234859) (lf 14295916693) (lf 126453501706256)) (node (lf 87421443301523) (lf 3825639475) (lf 1585317652275527712) (lf 87421443301523)) (node (lf 102815008776339) (lf 4094074909) (lf 7852597305) (lf 102815008776339)) (node (lf 160532187676712) (lf 129207314768011) (lf 3293509) (lf 160532187676712)))) (node (node (node (lf 10134610055) (lf 127005338427527) (lf 8707854109071898132620) (lf 3440993)) (node (lf 1187857) (lf 11142112670088899641358) (lf 5973401685) (lf 1277980)) (node (lf 1253401) (lf 11437260579116744491030) (lf 127008761233574) (lf 1253401)) (node (lf 121506572181645) (lf 1515697) (lf 3449251) (lf 121506572181645))) (node (node (lf 1006739467) (lf 11879653513) (lf 1728595) (lf 3285391)) (node (lf 10403111059) (lf 97318524493969) (lf 1558296054712647706) (lf 126456051843126)) (node (lf 7969822190145161576596) (lf 3825639449) (lf 129207784521898) (lf 7969822190145161576596)) (node (lf 88521357615255) (lf 118210990497927) (lf 3178789) (lf 88521357615255))) (node (node (lf 86321394720907) (lf 129204361732267) (lf 120410953375891) (lf 3383707)) (node (lf 17044108140563) (lf 133603213615283) (lf 121510733455517) (lf 128658296356966)) (node (lf 50031738740763) (lf 103916399648939) (lf 134156727894194) (lf 50031738740763)) (node (lf 10625473221738958618640) (lf 15638012041) (lf 3522871) (lf 10625473221738958618640))) (node (node (lf 3154239499) (lf 11879686315) (lf 16443482325) (lf 86871619387416)) (node (lf 100615985504407) (lf 12148170901) (lf 194621209362531) (lf 100615985504407)) (node (lf 120409073901723) (lf 12685107357) (lf 206715971371064) (lf 120409073901723)) (node (lf 12081004712) (lf 128657491845258) (lf 3359055) (lf 12081004712))))) (node (node (node (node (lf 1204359) (lf 56628540203047) (lf 5436448781) (lf 3359063)) (node (lf 96216999387275) (lf 11879686285) (lf 1540279456911474710) (lf 119856968712216)) (node (lf 100615985488019) (lf 12685058197) (lf 16242262243) (lf 100615985488019)) (node (lf 8043618172539944263826) (lf 851282596235411612) (lf 208914994659388) (lf 8043618172539944263826))) (node (node (lf 13356032135) (lf 1035927981531652230) (lf 183623811153990) (lf 3195235)) (node (lf 7674566190327676371080) (lf 792729753094504590) (lf 5973401673) (lf 117658348077086)) (node (lf 119307280507029) (lf 828762948696850582) (lf 128108608430249) (lf 119307280507029)) (node (lf 8117414157133615939724) (lf 1679561) (lf 3522841) (lf 8117414157133615939724))) (node (node (lf 9597722763) (lf 1400875) (lf 50033618214931) (lf 3375481)) (node (lf 14161436819) (lf 1466419) (lf 120960977551514) (lf 126456320278586)) (node (lf 17044376608787) (lf 12416639129) (lf 130307900154029) (lf 17044376608787)) (node (lf 87971601760398) (lf 7047094345) (lf 3162407) (lf 87971601760398))) (node (node (lf 112710479126669) (lf 129204361715851) (lf 1089990970819895442) (lf 3539327)) (node (lf 30238650327059) (lf 133603213598867) (lf 121510263619740) (lf 1982578)) (node (lf 102815008792731) (lf 103366643826842) (lf 958579) (lf 102815008792731)) (node (lf 10805829785) (lf 7181393995) (lf 3391803) (lf 10805829785)))) (node (node (node (lf 1543626759) (lf 96218610196615) (lf 13758980237) (lf 3359067)) (node (lf 96217938911371) (lf 15906218125) (lf 119311441649815) (lf 86871887822876)) (node (lf 118208171532423) (lf 1499191) (lf 1612345848116068390) (lf 118208171532423)) (node (lf 1286173) (lf 4228309039) (lf 3187075) (lf 1286173))) (node (node (lf 92919001325703) (lf 7046832169) (lf 1712209) (lf 3457383)) (node (lf 1204243) (lf 96768768655502) (lf 729113) (lf 1294366)) (node (lf 119307817394325) (lf 100617260679318) (lf 59930564976683) (lf 119307817394325)) (node (lf 18144022454287) (lf 1630279) (lf 3408159) (lf 18144022454287))) (node (node (lf 10403045515) (lf 32438747488267) (lf 12470512451469814947858) (lf 3219847)) (node (lf 86321931657363) (lf 32439284424723) (lf 6241869901) (lf 119861129461846)) (node (lf 50029725442067) (lf 833265998702641304) (lf 1990771) (lf 50029725442067)) (node (lf 2214846493) (lf 15638012103) (lf 3244331) (lf 2214846493))) (node (node (lf 1171471) (lf 1053937981860438154) (lf 14564368595) (lf 102264245534736)) (node (lf 47830836371463) (lf 1089973376486105234) (lf 193520221224992) (lf 47830836371463)) (node (lf 102814874558603) (lf 4094124085) (lf 134706483601589) (lf 102814874558603)) (node (lf 10805813393) (lf 129207314784459) (lf 3350935) (lf 10805813393)))) (node (node (node (lf 9597689991) (lf 127004935774343) (lf 15906611405) (lf 3318163)) (node (lf 783713206245908618) (lf 25841409253391) (lf 118761685827734) (lf 119857237147676)) (node (lf 7895918115861830975622) (lf 11437260579666835947558) (lf 127558852821190) (lf 7895918115861830975622)) (node (lf 103914386186389) (lf 1548473) (lf 3293443) (lf 103914386186389))) (node (node (lf 900812294115631238) (lf 11342766217) (lf 14027423944) (lf 3457387)) (node (lf 10403094675) (lf 11879702701) (lf 119311240331416) (lf 102266795671606)) (node (lf 119309428007049) (lf 31339772715033) (lf 129758144512202) (lf 119309428007049)) (node (lf 10551816850933027127310) (lf 5839052807) (lf 3522847) (lf 10551816850933027127310))) (node (node (lf 13624369291) (lf 10994736874783114616842) (lf 133605361361107) (lf 3441021)) (node (lf 954862087519248530) (lf 100617462112403) (lf 761941) (lf 126458467762266)) (node (lf 50029859659795) (lf 11584834534455804051482) (lf 1666395641519685682) (lf 50029859659795)) (node (lf 2214830105) (lf 14027399305) (lf 3178801) (lf 2214830105))) (node (node (lf 3154255887) (lf 4094042157) (lf 14832836821) (lf 1179664)) (node (lf 100615582834835) (lf 7852204085) (lf 1859683) (lf 100615582834835)) (node (lf 120407194820755) (lf 4094009373) (lf 7047159865) (lf 120407194820755)) (node (lf 1417385) (lf 128657491853515) (lf 3342661) (lf 1417385)))) (node (node (node (lf 11208351879) (lf 127005875298439) (lf 5436432455) (lf 3490145)) (node (lf 97316511015049) (lf 11142112669538808283150) (lf 5973401685) (lf 133051376877596)) (node (lf 84628054252200188107210772) (lf 101717107957927) (lf 1908841) (lf 84628054252200188107210772)) (node (lf 121508719730837) (lf 1515681) (lf 3482023) (lf 121508719730837))) (node (node (lf 1812062219) (lf 15637815465) (lf 50033618231379) (lf 3482023)) (node (lf 12013723795) (lf 11879702673) (lf 1558296054712582170) (lf 128655075131446)) (node (lf 7969822186296669536392) (lf 11511025036863824265240) (lf 1941613) (lf 7969822186296669536392)) (node (lf 88521357615247) (lf 127008023044231) (lf 3227941) (lf 88521357615247))) (node (node (lf 95117487743115) (lf 102815948431499) (lf 133605092909203) (lf 3408255)) (node (lf 17044108140551) (lf 133602810945683) (lf 121510733389981) (lf 1884262)) (node (lf 50031738707979) (lf 103916399648923) (lf 134156727763122) (lf 50031738707979)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 3178809) (lf 88521357631641))) (node (node (lf 25840603750407) (lf 12684992683) (lf 14832803989) (lf 95667712540696)) (node (lf 118208171548823) (lf 16443154611) (lf 194621209395299) (lf 118208171548823)) (node (lf 120409073868947) (lf 103916399665309) (lf 206715166064696) (lf 120409073868947)) (node (lf 1368103) (lf 5436448843) (lf 3457359) (lf 1368103))))) (node (node (node (node (lf 1204363) (lf 10847144907794660253702) (lf 14027432139) (lf 3408215)) (node (lf 87420906365063) (lf 15906250925) (lf 1540279456911376406) (lf 126454038577176)) (node (lf 118208171532435) (lf 16443220149) (lf 1892455) (lf 118208171532435)) (node (lf 8043618172539944263818) (lf 4228341815) (lf 208914457788476) (lf 8043618172539944263818))) (node (node (lf 7305658333200028598407) (lf 1384489) (lf 183623811153934) (lf 3342691)) (node (lf 7674638256168252850316) (lf 96768768688294) (lf 5973401625) (lf 119857371365406)) (node (lf 101715094462601) (lf 101167352135846) (lf 15638249672) (lf 101715094462601)) (node (lf 8117414155484147122316) (lf 1745097) (lf 3244315) (lf 8117414155484147122316))) (node (node (lf 10403029131) (lf 32438747504683) (lf 63227757748243) (lf 3424633)) (node (lf 7748434236364146507923) (lf 32439284441139) (lf 120410617757850) (lf 128655343566906)) (node (lf 17044376608779) (lf 101717107875993) (lf 15906717900) (lf 17044376608779)) (node (lf 87421510402190) (lf 7047159881) (lf 3211559) (lf 87421510402190))) (node (node (lf 112711552966797) (lf 129205167022219) (lf 5973385299) (lf 83572547584016)) (node (lf 47830836371475) (lf 837769598330101906) (lf 6241853473) (lf 47830836371475)) (node (lf 120407194837147) (lf 103366643761306) (lf 7852679253) (lf 120407194837147)) (node (lf 10805829777) (lf 6107521035) (lf 3506491) (lf 10805829777)))) (node (node (node (lf 2617368583) (lf 127005338443943) (lf 14832771277) (lf 3391835)) (node (lf 96217938911367) (lf 8707709976289488486540) (lf 118211661586583) (lf 95667980976156)) (node (lf 118209782210711) (lf 31339772796951) (lf 1612345298024710182) (lf 118209782210711)) (node (lf 85837127663781805736280084) (lf 4228309023) (lf 3195139) (lf 85837127663781805736280084))) (node (node (lf 92919001391241) (lf 7046897705) (lf 663629) (lf 3178857)) (node (lf 1543675923) (lf 96218677297294) (lf 119311441764505) (lf 133051511095326)) (node (lf 101715094446217) (lf 1515577) (lf 1630362445917470762) (lf 101715094446217)) (node (lf 18144022421519) (lf 5839069255) (lf 3440927) (lf 18144022421519))) (node (node (lf 11476787339) (lf 58827831894059) (lf 12470512453668838203410) (lf 3375485)) (node (lf 99516339658901) (lf 63225878470707) (lf 761947) (lf 126458199326806)) (node (lf 50029725442059) (lf 1531963) (lf 63228563054643) (lf 50029725442059)) (node (lf 2214846489) (lf 13490512009) (lf 3457327) (lf 2214846489))) (node (node (lf 1140973575) (lf 1417261) (lf 14832804051) (lf 117657408552976)) (node (lf 47832447049751) (lf 1089973376620322962) (lf 193520221159456) (lf 47832447049751)) (node (lf 120407060603019) (lf 4094124077) (lf 16443654356) (lf 120407060603019)) (node (lf 10805780625) (lf 120410282221707) (lf 3547567) (lf 10805780625)))) (node (node (node (lf 11208302727) (lf 100617059360903) (lf 14832738445) (lf 3375457)) (node (lf 783713206245908614) (lf 11142112670088899674150) (lf 118211594469526) (lf 126454307012636)) (node (lf 7896026202252887867526) (lf 11437260579666835947542) (lf 127558852821158) (lf 7896026202252887867526)) (node (lf 121506572230805) (lf 1548465) (lf 3326211) (lf 121506572230805))) (node (node (lf 900812294652502150) (lf 15637749927) (lf 14027423888) (lf 3244397)) (node (lf 12013707411) (lf 97318524526737) (lf 1794139) (lf 117659958689846)) (node (lf 6789122479188201341064) (lf 3825655849) (lf 129758144512170) (lf 6789122479188201341064)) (node (lf 10551816850933027094542) (lf 12027736550504451858438) (lf 3211553) (lf 10551816850933027094542))) (node (node (lf 13624500363) (lf 102816082665643) (lf 133604958691475) (lf 3506557)) (node (lf 954862087519273109) (lf 133602945179827) (lf 761933) (lf 128657491050586)) (node (lf 32437673615371) (lf 11584834534455803985946) (lf 133605898215603) (lf 32437673615371)) (node (lf 2214830097) (lf 15638143177) (lf 3359031) (lf 2214830097))) (node (node (lf 25840603750411) (lf 7315267629) (lf 16443449557) (lf 133050571571216)) (node (lf 118207768879251) (lf 12416622771) (lf 63229100089443) (lf 118207768879251)) (node (lf 102815008776331) (lf 12685107381) (lf 206715971502168) (lf 102815008776331)) (node (lf 1482921) (lf 119860459298954) (lf 3211591) (lf 1482921)))) (node (node (node (lf 13355835527) (lf 819750800968704134) (lf 5436432399) (lf 3514795)) (node (lf 97316510998665) (lf 97318524510375) (lf 5973401673) (lf 95668115193886)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 7047274569) (lf 84628054252200188107210760)) (node (lf 6936696433977169445004) (lf 1450145) (lf 3514795) (lf 6936696433977169445004))) (node (node (lf 2885804043) (lf 15637881001) (lf 63227757764691) (lf 3391859)) (node (lf 14161207443) (lf 11879686289) (lf 1558295504352788506) (lf 1490998)) (node (lf 7969822190145161576584) (lf 12416639157) (lf 7315742797) (lf 7969822190145161576584)) (node (lf 720663361889681550) (lf 117661167575174) (lf 3260709) (lf 720663361889681550))) (node (node (lf 95118293049483) (lf 129205167038635) (lf 133605361344659) (lf 3441023)) (node (lf 30238650343447) (lf 102816619585683) (lf 121510666338508) (lf 133056342933606)) (node (lf 85231410240267290920763402) (lf 103916399583387) (lf 1099011914909499570) (lf 85231410240267290920763402)) (node (lf 88521357631633) (lf 1663051) (lf 3277113) (lf 88521357631633))) (node (node (lf 2080497671) (lf 11611234445) (lf 16443416725) (lf 100065759117336)) (node (lf 100615582834823) (lf 12685090997) (lf 133606435250403) (lf 100615582834823)) (node (lf 120409073868939) (lf 103916399599773) (lf 7315628093) (lf 120409073868939)) (node (lf 30239724216359) (lf 6241755211) (lf 3490127) (lf 30239724216359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa373c4590921 0x196c31446e987a2 0x16ae32d85aa8c53 0x191a375c4ad0d15) (w 0xf4425a46ed8c92 0x1bc627f85148ddf 0x186a379c4b10755 0x1bde32386f58c92)) (q (w 0x16ac30b46f989e2 0x162237ec1b70df7 0x19122d1c5a30cb2 0x196c30b46ff8cb6) (w 0x1c0e32d86588e03 0x1c1e2c487058c2e 0x196c2f1470989e2 0x18b62ce862c8bc7))) (q (q (w 0x1c0c322470b8a1e 0x175e37f85d68e07 0xeaa37fc2370a51 0xb8c194470d8836) (w 0x16842da470f81ea 0x1c4e13182ae8e23 0xca238ac205052d 0xb841b1471785c2)) (q (w 0x1b64268869a8e33 0x1c7633185888e37 0x16d42c485a10cc9 0x173c31e85b08b6b) (w 0x71405d81c28e3f 0x1c8e08084948e43 0x6d2392c1750985 0x93c14c472782b6)))) (q (q (q (w 0x1cae10d85188e53 0x71a396c2e50011 0x11dc2ac472f821e 0x15c2398c4530926) (w 0xf4424a43038606 0x14429c43c98792 0xb9a399c2ab07a3 0xe740e2473585ee)) (q (w 0x1ce610c85168e6f 0x1cee32886530c31 0x2239ec0fd0389 0x187c30e473f811a) (w 0x17f631e85fc8e83 0x17442ffc61f0bfd 0x17662cd85d88ba3 0x1a8a3a1c6fb09dd))) (q (q (w 0x5bc0044745870e 0x196c306474782d6 0x17923a4c6170c1b 0x1d362d6874b8ca6) (w 0x223a3c7470d85 0x1d460b4874f82da 0x16642fa47478e8e 0x16223a9c5c30746)) (q (w 0x12bc379465f8cbe 0x16762ce85ce8de7 0x6160c380070309 0x61e0ba81790011) (w 0x18223aac2c506a9 0x196c30247578c92 0x173c31e86608c0b 0x1d6614d85cf8b12))))) (q (q (q (q (w 0xaaa2e9c5a10ba5 0x864196475b84b2 0x1d7e30286168ebb 0x16ca3b0c6530ca1) (w 0x17c41d1459f8b3e 0x7cc2cc85c28b67 0x170e04681c28b33 0x5cc3b1c0f30381)) (q (w 0xd9402983628ecb 0x1da60bd81c68ecf 0x5dc3b5c1730011 0x5dc04681c68edb) (w 0x1dc613185388edf 0x17ea3b9c1750381 0x196e30b85fb8cb6 0x194c30747758852))) (q (q (w 0x181e25d86070c1f 0x16c23bbc4ff0ac1 0x67406a45fd8bfa 0x14623bcc30508fa) (w 0x110c36a477b8432 0xbec06a46df8dbe 0x1dfe26e81a08efb 0x6da3c0c2610555)) (q (w 0x1e0e1c8829b0e3e 0x6da331c61f0cc5 0xb4c1b147858b6a 0xb7c194478786ee) (w 0x14e23c5c0f50f13 0x152a3c6c27d0516 0x7e41a644118822 0x1924320434d83ea)))) (q (q (q (w 0x12402780a28c83 0x3f40ee81c08f1f 0x13ce37b84f28f23 0x19523c9c6450af9) (w 0x166e32385850b36 0x16ec323c64b0b15 0x94432ac1f30002 0x12b42bd42498492)) (q (w 0x18fe329863e84a3 0x3523cac24f0539 0xf6401a479788f2 0x16342c580008f33) (w 0x16362b285548b17 0x17a23cdc17b0985 0xce412845a18b42 0x13ce25684f304a3))) (q (q (w 0x143a2f4c0d9038d 0x178c327479d840a 0x1e8626c85808f3f 0x1e8e02980550a75) (w 0x1e9602780510a75 0x1e9e029804f0385 0x130a3d4c0bf0381 0x18f431a47ab82fa)) (q (w 0x9f414182aa8c6b 0x18f611882aa8507 0xab2319c6530c65 0x16841a947ad8576) (w 0x180632586008f5f 0x116426347b18be2 0x18ae324862a8f67 0x192615580530385)))))) (q (q (q (q (q (w 0x1ed60108025092d 0x130a3dbc4750755 0xf641d547b98812 0x11bc1d547bb88ee) (w 0x1efe253857a8f7b 0x8823e0c265055d 0x1f0e19683290466 0xe8c00086470be1)) (q (w 0xb1c16686548be3 0x191e1838570859b 0x1f1602f8383033d 0xcb23e3c0830385) (w 0xb841b447c985c2 0x1f361bc83668f97 0xefa3a9c75303e5 0xea427147cf8796))) (q (q (w 0x116424944e189c2 0x1c8e379872289c7 0x130c3e8c47b0ab1 0x1bec27647d388aa) (w 0x131a3ebc1b30fab 0x3840d947b98f72 0x1f6e17085608fb3 0xca23eec5130a05)) (q (w 0x1c0c2bd47df85aa 0x1f862b287038b12 0x19723f1c70709d9 0x162425c87e58c1e) (w 0x17c23f4c4cf0fcf 0xfe23f5c3e107ce 0x1fb626184c100aa 0xda23f7c17b06c9)))) (q (q (q (w 0xf3c01b47f18a66 0x1d7c27847f38032 0xe2c0d947f5890e 0x10f42f847f782b6) (w 0x52c25e47f9888a 0xc1c1b147fb87ca 0x1bec27847fd85fa 0x1cc21981b50fff)) (q (w 0xe2c0a481b29003 0x15f637c857c9007 0x2ac0538015006d 0x201626784bc8df3) (w 0x13b231ec63d055d 0x712403c4bb0e92 0xb842ad480983c6 0x20360b381c29017))) (q (q (w 0x182630486f509d9 0x1f2a37ac7ff0365 0x10c427847cb84ce 0x203e25684ec8fff) (w 0x204604181e7037d 0x182a409c2310441 0x1622331c5890cc6 0x13643f148158cba)) (q (w 0x8441a3832a902f 0x206e26787e29033 0x162432886530cb9 0xe8a32ec5810ca3) (w 0xac09b45f58bea 0x207e1c786b0903b 0x196632c870109d5 0x1992305c61f0c15))))) (q (q (q (q (w 0xd662c483590b42 0x176a380c3c10921 0xc5c33285db8bde 0x208e19c88218b12) (w 0x8c249482581c6 0x195c2c348278922 0x1876276861d0c3e 0xc6a32bc2810a95)) (q (w 0x209c38048298bb6 0x20ae01082208e03 0x20aa416c3270652 0x20ae193832903ee) (w 0x15642b082fd0ae1 0x13ba418c4ff105f 0xecc24148338e92 0x20de07781b2906b))) (q (q (w 0x20e630d87570909 0xefa41dc343064d 0x20f628a8517004a 0x1bfe28a86ff0a35) (w 0x17962f286531029 0x7d4110465386ae 0x21060ad84bc907f 0x210e243875f09d5)) (q (w 0x15da2f9c5f30745 0x19642c448458dee 0x109c32d84ee8cb3 0xe8a423c0730cb7) (w 0x1dd427843a38f62 0x184630f86108eeb 0x131a3d8c4750981 0x19842c4484982fe)))) (q (q (q (w 0x212e07783168cc3 0x14dc29a805707ed 0x17962f28354909b 0x1c0234fc81f0d3d) (w 0x1c14277481f88ee 0x213e26787058b12 0x1f962c487e50975 0x594428c37b06c9)) (q (w 0x215605e81c090a7 0x215e0e0804d0389 0x10a242cc0730369 0x2dc3be485b875a) (w 0x217623d86468efb 0x206242fc08d0f81 0xe3c41b481981fe 0x16562ca8000906f))) (q (q (w 0x22cbc5970001 0x1644000458f8b1e 0x62c980008b23 0x7ca2c9c5bb03e5) (w 0x16fc0f945bb8b7a 0x7ce2e081f28b7b 0x16221c9c5eb0725 0x187c2d445898cca)) (q (w 0x16962f785a48b53 0x17122dfc64b0c45 0x193431245c18c96 0x163e326858e8b8b) (w 0x16ea2c8c6430b21 0x18ec00045bb8c86 0x16f631d85bc8003 0x17ca2cac6150b29))))))) (q (q (q (q (q (q (w 0x17b42e545eb8c2a 0x165e2f685968b97 0x12fa2f6c1d11001 0x183c40a45ef87ca) (w 0x18561f287e68be7 0x187e28f85210ea5 0x9b2311c01b022d 0x2fc3e1462580a6)) (q (w 0x9f4136463b800a 0x30c321c36906ca 0x52c41b464b800e 0x199623787d08c9b) (w 0x11c62ad84710ac1 0x17c23e1c5fd0369 0x1fea3e8c3b5075e 0x87419547e789a6))) (q (q (w 0x20063b3826c8ff7 0x1572430c04f04d9 0x16d40d948638876 0x219e002818890cb) (w 0x21a617181050651 0x22435c3bd092d 0x11243f5486d820e 0x21c606c849490df)) (q (w 0x22439c0e30909 0x166c2bd4875803a 0x150c2f586388b37 0x21c0e2463984f2) (w 0x21e60bd84c490ef 0x124a43dc0bb0011 0x134c25d487d8876 0x31431d487f8296)))) (q (q (q (w 0x220600f84968c77 0x11321dbc5f7076d 0x3f424943a38746 0x124405f8464889b) (w 0x18dc2a145f7892a 0x50c21d84ba8a87 0x220e27f85348c6f 0x221620083ff0849)) (q (w 0x1094020800d0b2d 0xfcc26240418852 0x7ea444c16f110f 0x40424b488b8702) (w 0x1034052488d877a 0x21ae088886a911f 0x1cee2c2873b09d9 0x145a448c77d0279))) (q (q (w 0x13b2449c51b079a 0xc0c41548399072 0x1024426482b8ae2 0x125244ac4ff1106) (w 0xbe41754897877a 0x226e1b4889986ce 0xd9a44ec7430365 0x2286133889f82da)) (q (w 0x1612451c0c10651 0x31432548a58ca2 0x229e1b585848c97 0x22a61bc825f06cd) (w 0x17de1d383b90bed 0xc9a455c3f90989 0x136c1d548ad85c2 0x105432b48af89ba))))) (q (q (q (q (w 0x225a32bc5350a76 0x43424a48b1821a 0x22d603681c29167 0x145c28a8025043d) (w 0xcac17b82ec916f 0x42c10e88b9865a 0x1254036885a9177 0x44444b485b838e)) (q (w 0x11d420786e8912f 0x22f60b584c28dd3 0xd8c1b380c105d5 0x197c3208550917f) (w 0x2306017813e8aa3 0x12f2220c44110dd 0x20d23a4c4ed0e92 0x230e331886f8886))) (q (q (w 0x1fea462c0df0365 0x103c1d547fb81fe 0x23261708364918f 0x20b2465c0630145) (w 0x6c425d48cd85c2 0x23461408268919f 0x1312439c4a310e5 0x15942c248d3915e)) (q (w 0x1bde37b84ec91ab 0x80629082010a15 0x124a46bc0ef036d 0x229a46cc45d0212) (w 0x117424948a78ac6 0xe941d484b291b7 0x237617c82e68967 0x1ef246fc2e506d1)))) (q (q (q (w 0x229c2ae47bd8812 0x128427848a786ca 0x22f622f88bc91c3 0x1bfa471c46d08c9) (w 0x13c2472c51507ae 0x110c2424845908a 0x23a6221848291cf 0x702475c72d06c9)) (q (w 0x136430e48ed820a 0x1cee26c873a8c3b 0x1a22cdc5650b35 0x54425d4069881a) (w 0x23c627f86fe91df 0x23ce01080bf0011 0x98c156821b0a01 0x23de26487e291eb))) (q (q (w 0x1dd247cc2910125 0x124c24b8499075a 0x23f6131836891f7 0xab247fc4ff0a75) (w 0x11c0044901857a 0x24161b885869207 0xda2483c3e50979 0x55c2cb490984ce)) (q (w 0x5642ca490b82a6 0x5ec263490d82aa 0xd9c17c8368921f 0x244e0b883669223) (w 0x156248ac4d1100d 0xab248bc47708da 0x98c1b349198112 0x247627f89169237)))))) (q (q (q (q (q (w 0x181e47484430c0d 0x1302474c54d0fb9 0x145a48fc4c50186 0x98c1fc4921841e) (w 0x248e1b487b9098e 0xd8a492c3e50a61 0x102c1fb492785b6 0xd92494c53b0a6e)) (q (w 0xe0c445492b85ca 0x69405a81a8925b 0x9041ed86f8925f 0x83c15349318156) (w 0xde41bb81fa9267 0xd9c0608362926b 0xd241a581fa926f 0x24ee0a581b49273))) (q (q (w 0x125249ec1d70d19 0x2249fc49111e6 0x130a4a0c0bd0036 0x250e3dc83ab08ea) (w 0xda24a2c39f0559 0x238c24a49478646 0x252e05e80089293 0x131c262846f118d)) (q (w 0x156417e82e6918f 0x15042c1494d8ac2 0x1dce0838772929f 0x124c4a8c3cb0781) (w 0x255622d8953892e 0x15824abc4590ac1 0xbf622c855905fa 0x116417e82e70ac1)))) (q (q (q (w 0x256e130889a92b3 0x21b24aec2190655 0x8dc10f495f821a 0x28a4b0c5150a36) (w 0x4340e249638736 0x259e27a853092cb 0x234629d88d10a69 0xeaa4b4c1070381)) (q (w 0xbb4194496b8772 0x22e411081f70466 0x25be31f855492db 0xc524b8c5d3052d) (w 0xe641b34973859e 0xf5c1e6849492eb 0x124c00f8950879b 0x195c2624951892e))) (q (q (w 0x25e6145854a92ef 0x22e64b6801d1171 0x25ee00e801f0a35 0x125c24983b91285) (w 0x25f61dc84949287 0x124a1e6c3cd0a4d 0x2fc0e3497f896a 0x414004498182ea)) (q (w 0x146a4c2c10b1307 0x11bc26249878046 0x45a4c4c84908c6 0x252a4c5c003000e) (w 0x263619583270216 0x15724c7c46f08c5 0xdb41a94991817e 0x7ea163c387058e))))) (q (q (q (q (w 0x13dc2a94993851e 0x14dc205853a932b 0x1d4040866a932f 0x266e1d984289333) (w 0x26761c8838d0d41 0x12124cfc0810f09 0x19405549a181de 0x1ab40a4869a9347)) (q (w 0x136427649a58d92 0x14dc4bc8366934f 0x1ebc2c44979932e 0x134441984bc8f5f) (w 0x26a615a81fa9067 0x5ec1b449ab8572 0x3e404781c4935b 0x1d163a286a0935f))) (q (q (w 0x201a4d8c1750ec5 0x13404849b38942 0xa9c0268874936b 0xe2c35a48758556) (w 0x5dc00449b7871e 0x1a7e4ce869e9373 0x7ea4cec9af0d65 0x98400449bb84ae)) (q (w 0xd9a4dfc367137b 0x7ec004825d02ee 0xe1c3648765133a 0x1d124e0c6bf071a) (w 0x24dc43a4745936e 0x7ec12b89b786ce 0xe744e0869f0e8a 0xd241a5839b072a)))) (q (q (q (w 0x11c418149c1868a 0x5cc0e349c38ab6 0x20ca4e3c0f3138b 0x224e4c3e50866) (w 0x27224e5c08d011e 0x1bdc2bd49cd82a2 0x10cc1f2865a8def 0x274644983be939f)) (q (w 0x274e19680c111d9 0xd8a4eac4ff0a2d 0x8cc15342ff85fe 0x78c43b42338472) (w 0x26ce22189b28473 0xfe24ebc46f08c1 0x71a4ecc4c70f72 0x13444e749db8126))) (q (q (w 0x277e04781c693bb 0xa0e12b828306cd 0x1b0a17fc2f705fd 0x1b1c33686911392) (w 0x50c0bb817913c3 0x5cc0ba89e093c7 0x27864f180090286 0x6224f1c86b12a1)) (q (w 0x43c39b49e588b2 0x27a61c486b293cf 0x75434849eb8d92 0x8644f549ed8d02) (w 0x30419689e712a2 0x279e08780090186 0x1a124f7c4ad0cf1 0x8644a949f1895a)))))))) (q (q (q (q (q (q (q (w 0x13439b49f3821e 0x7024f3c10f13ce 0x279e4f3810f073a 0x27aa4fac4330ee9) (w 0x279c1ce81c5011e 0x7439b49e7821e 0x27de1c386be93d7 0x13ea4f3c6c913ce)) (q (w 0xf9421249f98c4e 0x27ee0b08968884b 0x26e24fec45d12a5 0x7140e18107021a) (w 0x5cc4b449ff93ce 0x25a44e589fe92d3 0x944a449ff93ce 0xe744ff4a018f6a))) (q (q (w 0x277e08689de93ff 0x24501c45b13b1 0x98c130817b13be 0x13ce2b284f2940b) (w 0xd9a503c43309e1 0x21c0044a09837a 0x25244f14a0b8106 0x5dc0bd8009003e)) (q (w 0x276e4a589da93c7 0xe941d4846512fd 0x28362b2867692ff 0x5dc0e1804f06cd) (w 0x1afc1c686b2941f 0x11b423287c91423 0x25a44ff8497092a 0x5ec0e2801d003e)))) (q (q (q (w 0x279c1ce810d0382 0x241ca8a0e9427 0x279c1ce89691426 0x284e1c686be93cf) (w 0x28560e1894106c9 0x1aa304c60911cd 0x1ae05180a90826 0x104e19c84a70b35)) (q (w 0x1eca2cdca0f1429 0x26bc3454a1580a2 0xf843fc49af9422 0xe3c35643e187ce) (w 0x26bc50cc6bf142f 0x240bb81c2935f 0x5cc07981be9437 0x272c50841bf9436))) (q (q (w 0x6fe0df87651437 0x1a2a4eec1d713b9 0x6fe4d78a19037e 0x70a4d7c85506c9) (w 0x287650881651396 0x70a494c2631251 0x840e24a1b9436 0x240478713143f)) (q (w 0x288e04782ae9443 0x1b82431c56310c5 0x286c0bb8a111442 0x474064830a9443) (w 0x188437b85a50ac6 0x75426884ed0672 0x2722064c69b0946 0x324349866f03aa))))) (q (q (q (q (w 0x8451183610db2 0xe6c0e280d9021a 0x50c50e81bf0d7e 0x23c5108a1b02f6) (w 0x28444d58377057a 0x26ce0ea89b28193 0xd7c01087370741 0x286c0648875055a)) (q (w 0x5dc0048a11011e 0x128c42140c99436 0x3240b981c28e6f 0x1c3d489d89393) (w 0x26be0b989ae8f53 0x104c3b088a70dc5 0x273c27786d10c32 0x1b433a81d90866))) (q (q (w 0x70405f86d90e36 0x22c4b481bf0d7e 0x26bc1ad837b06d6 0x28444e482630f52) (w 0xda20dfc0c902e6 0x3240b981bf10aa 0x131c06283648193 0x32450c41bf82fa)) (q (w 0x124c41381128193 0x1b8e10689188827 0xaec10680890549 0x6c01082ac90ab) (w 0x14dc02b8534914f 0x10dc1d284389233 0x10e60298364886f 0x7bc4d7c0310271)))) (q (q (q (w 0x273e1eb85289393 0x1a9a50dc24f0a5d 0xf2c3784a1d899e 0x117400446f187ae) (w 0x288e1f980089443 0x15c2512c4a10aed 0x252a513c55b08e2 0xab419583270112)) (q (w 0x13dc38586609453 0x28ae4e0813a8e17 0x1a0a1e9c3d30a51 0x12b433d4a2d895a) (w 0x274e08289d2945f 0x28b2518c0c505d9 0x30c2494a2d8942 0x27fe4ff8a2c9467))) (q (q (w 0xca404680c50011 0x43c39789df0926 0x28de02782a6946b 0xcac19380bd05d9) (w 0x28ee1e084949473 0x14c0e2839f10e9 0x30c10b8009011a 0x43c51a84930656)) (q (w 0x28bc24c89ff145a 0x19f24ffc9f70716 0x27fe1c489ff095a 0x134505801d0125) (w 0x7040e2832b016a 0x1ac40f280fb1456 0x1cfa517c9c10932 0x79451581c5016e)))))) (q (q (q (q (q (w 0x3ec1958329042e 0x28bc4e084990d7e 0x1ab41c4838713fe 0x99439943878716) (w 0x1cfe51b82ac8e67 0x270611e82370559 0x23124ffc76d0e5d 0x4143c441cb8396)) (q (w 0x231604687808f13 0x27140048177038d 0x121c1d986de938b 0xd9c130894a8dbf) (w 0x130c38d4a2b86ca 0xf3c01a4a2f8992 0x28d624a813f004a 0x7ea206c40d0349))) (q (q (w 0x50251bc2bf0582 0x2040db4a3d819e 0x17d403b8596947f 0x11e406784b49483) (w 0x1a602580689487 0x22ea11cc0f90471 0x75c4e648bb800a 0x1ea60ba87a8939b)) (q (w 0x25604a8003012d 0x235a04bc38b0e4d 0x1c4ad4727871e 0x220600d888091af) (w 0x256e00180050301 0x27d43fa806d0bd1 0x291626484c28feb 0x19a2433c00310cd)))) (q (q (q (w 0xcfc0fd4a478866 0x13f2525c3431493 0x21bc28784fd8c4e 0x17ec30286290082) (w 0x10627588430c2e 0xca400480c512a5 0x14110450f93ce 0xbe4194462985da)) (q (w 0x21be0b088ec9087 0x19d23fac3b30fe9 0x293e2788a4d8866 0x294628b88930a51) (w 0xb8c004808f0d59 0x2944525825b0a0a 0xe2c195832d0686 0xab439f82a713ee))) (q (q (w 0x29561c586ac94a7 0x294c00d8009020a 0x294e4fb82ad0e7e 0x25061958941064d) (w 0x3040e081c913e9 0x1b7408283b3065a 0x279c33a80090da6 0xe1c52a808b011e)) (q (w 0x1b439f8a5313ee 0xab44fb8941055a 0x1fd436949418e7e 0x27dc1c381bb021e) (w 0x23b23fac4330392 0x70a451c1051146 0x294e04689f582c6 0x192252bc38303f5))))) (q (q (q (q (w 0x228c0048649811a 0x27dc4a08a59842e 0x272c0e24a5b94aa 0x29764cd86d29397) (w 0x13ac30b85fb0dba 0x5d40b0806d0e36 0x279c4e581c1038a 0x8641c38a5b0642)) (q (w 0x296e52a89f71282 0x10cc33a808b0e41 0x250452c83211396 0x272e52a8a5b13ee) (w 0x293252ac4d10ce1 0x10252cc9cb03ce 0x10ec4f986d30766 0x27340a8891509a2))) (q (q (w 0x1b7410b81fd070e 0x2972020c9f70432 0x5d40e3850f00da 0x2b408280410db2) (w 0x86436e8217000e 0x78434d89f71282 0x185c2fd81e70cea 0x272c0e4838709e2)) (q (w 0x1fd40e349cd94b2 0x27cc3694187830e 0x2454020843b088a 0xe1c0c386d902a2) (w 0x86436e81c9042e 0x24046867513ee 0x250410b869b139a 0x272c0f381e113ee)))) (q (q (q (w 0x1c287404194b2 0x1043564187820a 0x1061c486b30716 0xe264c682170011) (w 0x22287c4d10e91 0xcfc19247498216 0x14dc4cb854a922b 0x272e4e8851a9283)) (q (w 0x27362828557098d 0x7124e8c0050711 0xe6c1cf832b0542 0x27ce4f4804113ee) (w 0x1cbc16b85051395 0xabc19f8053064e 0xc046885f03f6 0x29244c64a598432))) (q (q (w 0x86415a82b914b2 0x29264f4804113ee 0x19d40e387f50385 0x27a452486dd057a) (w 0x27a404687f58082 0x7ec16a891494b3 0x23c1508009020a 0xad44fb8a590fea)) (q (w 0x1fd602089e90572 0x1b941d984d10c0d 0x21a436986d90d36 0x240c3817502c2) (w 0x50c52486dd070e 0x27a43fa89ab067e 0xcfc4e889f70082 0x1044f489f71356))))))) (q (q (q (q (q (q (w 0x181430b8a4e830f 0x1b4c0e983b3090e 0x36407d810f0d16 0x61c0b1869b13e6) (w 0xaf433a86dd0fea 0x1044fb83871492 0x1061c586ad13d2 0x1e1a0c3c0bb06c9)) (q (w 0xe1e1bb81f91002 0x270a1c5c1030651 0x84c280460785c2 0xb8445687f5944e) (w 0x12b426c86f69003 0x233411888ac922b 0x27a616981fa93a3 0x60a4f9c5650dc9))) (q (q (w 0x27de49b836700aa 0x26da524c263136d 0xe640644a59873e 0x297622c855894b7) (w 0x165a52fc459104d 0x21220a2c147028a 0xdfc4f4414787e6 0x27a2530c36906ce)) (q (w 0xca2531c2bf0582 0x299617088ad0042 0x8410889e90651 0x29a6028800894cf) (w 0x29ae05e88a70011 0x124c24b83cb0f6d 0x143e1f2850e94db 0x29be00e801b0655)))) (q (q (q (w 0x14da538c9ab054d 0xca2539c941050e 0x10ec5224a758212 0xcac10989e8948b) (w 0x84c4e54a778652 0x194632888d494f3 0x218e25d88630b09 0x1c742d186110c9e)) (q (w 0x29f615c893294f7 0x29f253fc17d10e9 0xb3c18b4a8184c6 0xbfc11981fa9507) (w 0x2a162ff842a8467 0x15c3d94a878e3a 0x1442634a8980a6 0x2a361a181fa9517))) (q (q (w 0x25c547c1490d29 0xe3435a4a91836a 0x56c5474a938082 0x3bc06f8682951f) (w 0x75c0ea86668d07 0x25ce0208972952b 0x1a0c33f80e10d6d 0x1ade4b885888d07)) (q (w 0x11643dc8a6d0985 0x2a5e04086fc92e3 0xe8254cc0410cc1 0x1042f24a9b865e) (w 0x2a764a584928bcb 0x2a3454fc25f0e31 0x702546c395067e 0x21d2550c1c30036))))) (q (q (q (q (w 0x98c47e8363072e 0x71c1ce8a6e9547 0xcb2552c10b1542 0x27ae085832913d6) (w 0xca2533ca670655 0x2642553c2e31322 0x10642a549919296 0x1e0e04087828833)) (q (w 0x137a554c4770add 0x2aae0d1819f00ca 0x264a556c3910d59 0x1b6a4c9c04f008a) (w 0xa6c39486bd040a 0xd8c18e82a6955f 0xde412e87189563 0x2ad605e84929567))) (q (q (w 0x1e241c44ab7818a 0xa1c0534789918a 0x83415648c5851a 0x2aee03881b49573) (w 0xe2632488a30711 0x7022f5c4d50bd5 0xa2c4db459b8b36 0x98c29b894114e6)) (q (w 0x135c26a85f4957b 0x23cc13387fc957f 0x1f6c38b88ad144e 0x1f6e303880b05c2) (w 0x17aa3fec4ab0ffd 0x3c10445eb89ae 0xd92104c2970532 0x81a14bc16905b2)))) (q (q (q (w 0x270452840138026 0xccc2cc47ff8a2e 0x7c4a54599866e 0x270439f895d064e) (w 0x146c528823d047e 0x1d8a39cc7390432 0x117c3d5476382c2 0x2b0e04581c29583)) (q (w 0x1e94562c2650555 0x146c4bd83be958f 0x2143c04ac99126 0x28a639f8a288f03) (w 0xe823adc0850eb5 0x24d44db4acb86d6 0x1ffa566c2631502 0x14a441e4acf9592))) (q (q (w 0x29bc10b82ac907b 0x1f1e0b187c695a3 0x1c5a52cc39914b1 0x2a3455188fd0176) (w 0x2a044d44a8d85c2 0x1e1c5468503159a 0x98c55e8a590192 0x5940f0859a9353)) (q (w 0x75430e4a8d86f6 0x2a8e0ab858a8c3b 0x1e122a1c5bb0a85 0x5243494acd81b2) (w 0x2b5630f850a95a7 0x2b5e2b0847108c1 0x1a4c26c84330e09 0x161c29684bc95b3)))))) (q (q (q (q (q (w 0x1d8430788628a5b 0x218e51687e28b0f 0x17c256dc0eb0b15 0x11ac057800d0786) (w 0x13bc2c284050076 0x63c0da81b309da 0x167c3a0864f0322 0xd542f385e30b52)) (q (w 0x1041b8814909b2 0x56c267889c8077 0xa140cf40af8082 0x64626888ee831f) (w 0x2162142c5b510b1 0x101627786210e22 0x39407583370ca9 0xcdc0ff831488d7))) (q (q (w 0xa740d8831a8b53 0x179e0a98aa28bc7 0xdbc10181ff0b26 0xd641a982c70bc6) (w 0x16242d085db0ba6 0x39456d45e38082 0x2a8e25584ea91df 0x1ebe020824f0f5d)) (q (w 0x2b6e03e80770b29 0x1a9256ec1ef0741 0x56c2c34adf8d06 0x13fc4e54587899e) (w 0x56c3aa858695c3 0xf9442045878082 0x2b8e12783528eab 0x2574193873f14d5)))) (q (q (q (w 0x10b43844a6b8432 0x2b9e03a866e95cb 0x2ba640a86330a61 0x168a04bc081012d) (w 0x82c51c4aeb8082 0x7f406c832a95db 0x1a72577c29d036e 0x1bf4278469d8aca)) (q (w 0x227e130889e95e3 0x1c7e0db871f0539 0x1e72579c5450a71 0x97c579479d8766) (w 0x2bd625084ec95e7 0x2bd426c8a4711c1 0x2be6221887e95ef 0x1e123ebc14b0fad))) (q (q (w 0x133c4524afb80e6 0x2bf6040829c914b 0x120434180e30cf5 0x193426887d495ff) (w 0x1d6610287588c9b 0x119c1fe807d1481 0x12ec25e893b0892 0x1f8c30783c30e22)) (q (w 0x134440a87050b12 0x13443eb407d8296 0x112603a86768787 0x19c233bc4cf0db1) (w 0x11fc3be47d5899e 0x290602681828faf 0x2c0634d814b0db1 0x1792581c7111275))))) (q (q (q (q (w 0x84c51c4b05858a 0x2c264508008960f 0x2c2e36680ef0d71 0x18e2586c59f1275) (w 0x140c146398806 0xbc0514b0f8006 0x2c4e11a832a9623 0xa721a3c3471181)) (q (w 0xb5c1c548c18b9e 0x13fc53c43418682 0x2c5e16785e4962b 0x57a58cc02f026d) (w 0x2c605885910b4e 0x1ada0afc4170149 0x10c455145a783fa 0x12f422084ba9547))) (q (q (w 0x2c6e16d83648883 0x9a236bc4cf0dad 0x10b40534b1d8f1e 0x2c4e589813e963f) (w 0x2c861b182c50635 0x19ba21fc43f0be1 0x2c0c3094ad995b2 0x1c0a309c7e7039a)) (q (w 0x7345484b038942 0x1b0c35386950102 0x13443a1893a9647 0x8f41188516964b) (w 0x7340e88668964f 0x87e10f8a509653 0x2cae38881b50d59 0x19b249dc93b1645)))) (q (q (q (w 0x93c3704b2d83a2 0x22441c54b2f8d92 0x7e416148918206 0x24f43354b3183ee) (w 0x204351493d9652 0x32454986b29667 0x2cd634f81e51527 0x2a4449dc93b0d21)) (q (w 0x2b4e56986c09523 0x2c9634d8b250db1 0x2ba326c1cd0c99 0x25c33d40af83a2) (w 0x19e259bc6850d02 0x1a3259cc1cf039a 0x2ce659c867b03aa 0x2a4259dc3b30db9))) (q (q (w 0x25c36c4a91955a 0x12b459b40978d92 0x10cc2568666966f 0x291a59ec4ed09de) (w 0x19a252ac43314aa 0x2a5654a867903b2 0x2cfe47f82811105 0x24ee3518b331275)) (q (w 0x1a6a5a0c4cf09d9 0x133c59e4b4389b2 0x2d1e15f81fa968b 0x2aee3378abb0d49) (w 0x19ea5a4c6eb09d9 0x199a33dc1d103b2 0x2d2e33d866b039e 0x29425a6c0750ce1))))))))) (q (q (q (q (q (q (q (q (w 0x133c3424b4f863a 0x2d4e3ea81d916a3 0x28b45268b558cb2 0x1a2c0ea869a96af) (w 0x69423e80d296b3 0xafc1d04b5b833e 0x8225afc1ed16bb 0x29345784209848e)) (q (w 0x267a578caad1332 0x2d8e0e78b61955a 0x13fc3ed4b6581c2 0x2d9e1bc8a9e8fb7) (w 0x131426385570cad 0x1cc4191895696d3 0x116427f8a511062 0x125c012895296d7))) (q (q (w 0x1bec5a44b6d8656 0x13040a184c90366 0x252a5b8cb6916df 0x3640888b7107e6) (w 0x2dc65b5882d16da 0x13925b7cb6f098d 0x126457881ed08ea 0x1eec57886ef014a)) (q (w 0x12c24c84770fda 0x2dbc37383ef00a2 0x157406c85130012 0xca453a83270ac2) (w 0x2dce22c886b155a 0x1fb42648a971691 0x245568b6f07de 0x2a5e171845910d6)))) (q (q (q (w 0x144c5bac917105d 0x36419584e3092e 0x2a5e22c8b73152e 0x12d240fc3a7103d) (w 0x207c1814b73922e 0x266452688fa903f 0x11e40d4806311f7 0x256c1dd84b5115e)) (q (w 0x138c4b8849712a6 0x207c2ae81fb063e 0x11ec3f6495b88b2 0x2dc25bbc3030752) (w 0x1545b74b7188b2 0x364088894b0fa6 0x20b45b68b79905e 0x11645b88a970a02))) (q (q (w 0x46c55682910da6 0x256a5b8cb65039e 0xcfc1ce839516d6 0x1543d884b492b7) (w 0x125c24980090772 0xb8c18f886b12e2 0x2ddc2ac855d0a02 0x2dc4369845912b6)) (q (w 0x1ec65b281cf0236 0x25024adcb650da5 0x20ec195894b1512 0x7d4109886b09fe) (w 0x2dba5b5c4590686 0x36408881091446 0x11641a18b6b16da 0x2db45bc856096d7))))) (q (q (q (q (w 0x11645b58a970a02 0x2ab43d8834312b6 0x2c8a3d8c1cf0236 0x1884388893b0fee) (w 0x1fde556871b1692 0x25e3108711012d 0x2c8a49dca4d09e2 0x1c443068a91119e)) (q (w 0x1fdc5a486210c2e 0x27c2467caad0e36 0x16ac30b84f1168a 0x7b44cc8a4d036a) (w 0x2ab40d381a90286 0x2664526877492b7 0x1f544f88a068eeb 0x1624f8cb3d168a))) (q (q (w 0x7b437c4a078812 0x1bf44f846f9857e 0xe8237ecaad1332 0x1e0c1588a91925a) (w 0x3640fe86fd03da 0x10a23c1c329064e 0xeb437c8999149a 0xe9430b86ff0bf6)) (q (w 0x132426f840f1692 0x874004805f12b6 0x7ec0698a510706 0x11743c182d70aae) (w 0x233c5b286d308a6 0x46c0e787b10876 0x18c1e989308df3 0x36424786fd0a32)))) (q (q (q (w 0xe9426f4931865a 0x125402f84b512b6 0x87419085130012 0xcfc06989c31262) (w 0x2d3a190c45d08a6 0xe540fd83210aae 0x1be419f839d0736 0x1b4c08d843b119e)) (q (w 0xc860e78b650f62 0xca406c87830fed 0x1cc41918a508df3 0x2d7a398c83109fe) (w 0x144c24b47838706 0x1bf24adc32b1263 0x2dca54bc7f70f06 0x125c249895b0772))) (q (q (w 0xb5c0fd8a9701b2 0x2a437e46f98df2 0x124c00480d91326 0xdc2a3843511b2) (w 0xc0c1d383a908ee 0x21ac4e1855d09fe 0x264c05488fa9647 0x12d41d48547086a)) (q (w 0x125c24983b90fe6 0xb8c18f80090e62 0xe741cd83951646 0xc8443586f9067e) (w 0x2d943d886d30236 0x2cdc49d4321839e 0x1e0c4f886210e22 0x73c08d88cf03f6)))))) (q (q (q (q (q (w 0x7ec06c8a968df3 0xb5c37c843b16da 0x1b4c08d8291105a 0xc840e78b650f62) (w 0x25e04b89f08df3 0xa3a398c1cf0236 0x13426f840f118a 0x2aac0d4818b00a6)) (q (w 0x7ec069873100c6 0x10ec22e8453119e 0x2d943d886d30236 0xe6c1ce833f039e) (w 0x2a2398c6f9072a 0x12d43ba83a9086a 0xeb43f983bb0932 0x254c4a884970926))) (q (q (w 0x1cc440f855d063e 0xc8437c839d0736 0x73c5b286d30236 0x10d623b855e8643) (w 0x1d2c36c85870d91 0x6dc1d085ad06d6 0x1fdc160808103da 0xcac06c8aad0dfa)) (q (w 0xf422afc3430426 0x16c05580a30822 0x9143fb81ed07a3 0x7f411a8501053a) (w 0x7d40fb883b144e 0x16c42ce86fd0582 0x10465568081036e 0x50c1aa84cf0e8d)))) (q (q (q (w 0x114c23c87008b63 0x16c40d080d3074e 0x7b402d83a106d6 0xb145a487f70992) (w 0x16ac3a586170822 0xb0404081b70b5a 0x44408486fd0012 0xd0c0fb8aad01b2)) (q (w 0x1bbc51d44118abe 0x7b402d80ab0792 0x114c00488cf012e 0x8d410882310876) (w 0xca41958b6d05c6 0xc842af83430822 0x2d940e7811b0da6 0x19dc27640978f62))) (q (q (w 0x2b8c26786c28423 0x56c33643218dae 0x6dc0d980710ce2 0x7dc3fa883a8823) (w 0x22740518a4c8abf 0x5fc023804d0e36 0x8d41cc837b0286 0x20b44e887670f96)) (q (w 0x1b4c53a87db0012 0x22b4532832901b2 0x16b61708b671496 0x16c608481110011) (w 0x144c10e8a21092d 0x7ec55985b10f92 0xe1c3698a270a02 0x200236bc2e10b5a))))) (q (q (q (q (w 0x16b41c386d70686 0x2ab4148809705c2 0x1b9204bcb65039e 0x293438445ad8fc2) (w 0x1bbe06c8b628daf 0x16ca37cc0d916c1 0x100426a858b0862 0x1cc627684f10dfb)) (q (w 0x10c0da47078e0e 0x16242cf85d3053a 0x1f82021c0770e3a 0x55c19586cb065e) (w 0x1dc02181b503fa 0x36c06e859f0dfa 0x2d8438e87090fc6 0x1bbc04b81cf155a))) (q (q (w 0x1d1e0fb8b0680ef 0xe1a03bc4ad00ed 0x10e4004477585a6 0x10e6169878706ee) (w 0x256a3c3c8a903f5 0x15429d87dd1292 0xb4c133878702fe 0xb7c195821d0012)) (q (w 0x1f3453b47b18652 0x2cac14e8143048a 0x293427886210ba6 0xcac0fe8aad1332) (w 0x5fc4bf85468fbb 0x97402e87cd051e 0x1f740fd8379057e 0xb7c10e80090f62)))) (q (q (q (w 0x176194832b05a6 0x174147c32f0b59 0x1dc55686d30df2 0x46c0e78b65012e) (w 0x1bf406d899e80bb 0x2c38487e30086 0x73c19581fd0442 0x2ab4377828f0522)) (q (w 0xe82021c05d012e 0x29da02ec37b03da 0x1c1a04bc1f50df2 0x299c16f80090072) (w 0x36406d80dd0652 0x2ab41a181f516c2 0x12b40e780770086 0x1de133853a8087))) (q (q (w 0x12d206dc5a30f25 0x37624984970796 0x1ab208dc1ed0345 0x140430340438086) (w 0x12343e7428f953e 0xe0459c43cb8046 0x10c345454783f6 0x1bf614382c28ddf)) (q (w 0x20f2383c1eb1521 0x152c0fd83a50682 0x2664592479389fe 0xa4437e8707149a) (w 0xafc56e46fd955a 0xa2c59f83f30dfa 0x13fc00489190f26 0x1ada37ec7fb0e1e))))))) (q (q (q (q (q (q (w 0xcac0fe87b1965e 0xac433a8071159a 0xec34d47cf8e0e 0xb143f9c6c90fbb) (w 0x1c456683290feb 0x1f3c400c6750fef 0x1bf637786fd155a 0x7ec16b86f90651)) (q (w 0x39c07687308f9f 0x2ab438e8b610e82 0xb143ee47318072 0x1e0c39886d30716) (w 0x1f3c3fd870f0012 0x1bf636486ef0dfa 0x1e4c14582870741 0x1c3c27f80091232))) (q (q (w 0x74433a42878ff6 0xac42d383268f27 0x2cbc0fd870705ae 0x1e4c34d8783050e) (w 0x2ab437e81c9039a 0x2b9405542878dde 0xe822d3c1eb00b6 0x169c0f786fd870a)) (q (w 0x2ab4578802f0582 0x169e06c81f503ee 0x1d042d0832109d5 0x29e44e6871d0b12) (w 0x28c2168051009a 0xe12190c2c50156 0xe841b5832100b6 0x74433a802f0582)))) (q (q (q (w 0x40c58a85a70392 0x7d4109832b064e 0x1fec004828703ee 0xa1e55686ef0e1e) (w 0xc865568ad31575 0x50c09b80d910c9 0x169e0d481a3013e 0x13242d380cf03f5)) (q (w 0xe8436b87830fc6 0x1d1c49681eb0e8e 0x2ab402182870d16 0x16744cc829a8b4f) (w 0x19b451c8a9903fa 0xac455682911662 0x170410485bc8f9f 0x8bc19e85dd0bbe))) (q (q (w 0x1b242d689f30aee 0x168c32285890ba6 0x3d607a87de8413 0xac4104c2f10411) (w 0x1a2c0f5892d0742 0xc3455680430a0e 0x1e0c0fd82870e8e 0x1d1c49683a10f9e)) (q (w 0x10c143868b03d6 0x2002117c5a703a2 0x8222d3caad127a 0x2ab42838043061a) (w 0xafc158874703f6 0x8bc2d381ef0742 0x82614380430d16 0x210a2dec1cd0d35))))) (q (q (q (q (w 0x26405345c18df2 0x1c2438d842d07e6 0xe143c682890fc6 0x7bc55682910b82) (w 0x8242de83970b4e 0x8bc021868b0ff6 0xbb40628a2e8133 0x2b340da83290286)) (q (w 0xe1414480a700da 0x1ec415883a10b82 0x1f8c384859f085a 0x141452881fd0e3a) (w 0x8bc2d381ef0e8e 0x10c143868b0132 0x26611785bd155a 0x2bba104c1031469))) (q (q (w 0x1b4a117c1d100e2 0x33c17642878942 0x40c1c5813b156e 0xbec09e4289850e) (w 0x2adc1dc82ed006a 0x1b4c081838b092a 0x1df21c2c7fb0942 0xe2c249813b08e6)) (q (w 0x22422e0c2870206 0x8241dc81eb006a 0xcac24a84530426 0x1b4c08188970926) (w 0x177624c84a10d16 0x1b4c1a0c34103f5 0xa1a2efc7830942 0x177c1a386f98206)))) (q (q (q (w 0x7bc2e081ef0932 0x126402185dd0dde 0xe1434543478132 0xe821c2c7470932) (w 0x126414445dd8562 0x1a2c0f785c103de 0x26424c8347070a 0x26940da40998086)) (q (w 0xa2627886210e22 0xcac01280c512d9 0x40c1c584950926 0xe160818b6c868f) (w 0x2ab42efc7930dad 0x155c1c282868e8f 0xe84161827b14e6 0x7ac148882d125a))) (q (q (w 0x1e3437c8b128f1b 0x1bbc0f587470932 0x293414446f98132 0xa2649e8aad1332) (w 0x1fdc3f184d90cd1 0xa2637c82888e8f 0x125419580250441 0x128436981030f1b)) (q (w 0x8d444847b18932 0x40c249832b08a6 0x12643d882870f9f 0x1bbc14886f90512) (w 0x9ec53942898132 0x1be649683a10586 0x25040fe824515f9 0x1be40fb81f51472)))))) (q (q (q (q (q (w 0x140c37785a703d6 0xa2455685890ba6 0xc82144c2910132 0xa1a190c93d0942) (w 0xa621a3c499068e 0xb5c0fd45a79332 0xf423eec82d0df3 0xbc16080090f1e)) (q (w 0x7bc38787dd1032 0x28ba1e8c2910f06 0x2ab43f187310302 0x155c1c286d30b7a) (w 0xe8413e828b0a6e 0x1c3c41687dd057e 0x26414481ef07a2 0x1bf20c0c6ef0522))) (q (q (w 0x1bf60fb81f50582 0xe1436984a10301 0x9f414585370aae 0x20b43ee82bf0742) (w 0x26414883d10dfa 0x60614486ef03de 0xa2e41686291471 0x9a40248053033d)) (q (w 0xe161c080cf1282 0xbc1608b1d1281 0x7bc3c183850516 0x20414c43858a06) (w 0x29cc2c482450ba6 0xa2c17c83a10562 0x140c1c286fd105a 0xa4437781ef0302)))) (q (q (q (w 0x6061448099155a 0x174c33a8b2f045d 0x8be38e85890b3e 0xcac0e880711599) (w 0x1f72144c2310cea 0x1ebc370428b8522 0xe84162836b0d92 0x1e0c14582c10abe)) (q (w 0x26455681eb045e 0x1d1a1c2c6ef0302 0x26455682910f62 0xf461c2893d0dde) (w 0x167c24c87cf0641 0x24f41e8871d0e8e 0xc861c286ef155a 0x1bf414887f51059))) (q (q (w 0xe14377832103de 0x1ebc34843d18132 0xdac1e881cd0d32 0xb1414582bf0742) (w 0xc840f786fd105a 0x60404c8291070a 0x27cc4ca428b8dde 0x1b74190c6e50dc2)) (q (w 0xa4441682c5070b 0xcf21e8c8150c7e 0x23542f582f30bc2 0xec437285ad0642) (w 0xe2c06c86d3090e 0x182c327830d0652 0x168c40a863f0e3a 0xc8c066813685e7))))) (q (q (q (q (w 0xd1c36e82f305da 0x8d411883a106d6 0xf440fb82271472 0x10c556829103d6) (w 0xa2c37780990302 0x604556822e844f 0x205431f8320845f 0x20b416282ed8dba)) (q (w 0x89c11781ef0dfa 0x2ab414886ef0516 0x26635680990302 0x10c04c83450d15) (w 0x2665a187e28087 0x1b9434d807d0db1 0x168c30b8b4880fb 0x2455981fa8303))) (q (q (w 0xb843ed855f070e 0x9740b687cc844f 0x84c11e8516845f 0x9ec3a787cc8517) (w 0x1dd41bd83a103f6 0x2c24282828b0522 0x1e2c1bd81eb0742 0x5fc03e428b868a)) (q (w 0xa2c21c80090f0e 0x1fec148878b044e 0x2ab402186ef068a 0x7bc15f80a680fb) (w 0x1c6c3828999085a 0x11c026817f036a 0x2412e87cd0286 0x1dd438e859f03f6)))) (q (q (q (w 0x1e2c113828b00fa 0x1bbc1a287fb0522 0x10c04b8aad0086 0x19d203ec6ef068a) (w 0x25e0a181b500e2 0x168c30b8af715b1 0xc86143809885e7 0xcf61bd81eb0741)) (q (w 0x26408184990f19 0x99c00443478642 0x9ec04b8a60870f 0xa441a2833d0586) (w 0x1c742cf8345068e 0x2ab402186ef00fa 0xa2419e40978522 0x25c5568043068a))) (q (q (w 0x11cc09e42898dde 0xcac24982351122 0xc8404c81030932 0x1bbc1a280970512) (w 0xde41d04097955a 0x20b416981fb14c6 0xb0e0f783450513 0xcf404c84990b81)) (q (w 0x25c0f782c30582 0x2ab402186ef068a 0x2d7203ec07d0522 0x134051409786f2) (w 0xcf43e58b29008e 0x23344e88501046a 0x2421c8227144e 0xb844568a650f16)))))))) (q (q (q (q (q (q (q (w 0xa2a161c1c9068a 0x1f2145c3450ff6 0x147451243478f26 0xbc08182430da6) (w 0x7ec53b82130582 0x1fec2d184390c8a 0x2ab4145878b0d3a 0x25c14882c3039a)) (q (w 0xd1403e81c9068e 0xa22145c0430dde 0xa2614880430392 0xa24160833d0d35) (w 0x1f40e683470516 0x1ab402186ef068a 0x1f638d88628087 0x1c24144c4d9148d))) (q (q (w 0x13644f7428b8fc6 0x185c54a828b167a 0x2d5c38442c38b46 0x128c3494347949a) (w 0x1e9c13443d18cf2 0x10e602086c884d3 0x58c2e0ca6f0011 0x2cfa2f0c1c1038a)) (q (w 0x1e9439781fb00aa 0xb5c10e82130012 0x21a408783290656 0x43c2f045eb89fe) (w 0x764345462990de 0x18a45168a4f0cea 0x168c30b804303c2 0x1782314c4390586)))) (q (q (q (w 0x79c3e388690e92 0x1f65ac807c8bc3 0x70c191817915ad 0x8740048083038a) (w 0x21a427f85eb14a2 0x20c0bc81c28bd7 0x2410e898c8cf3 0x1b0c0ea850e8d3b)) (q (w 0x10434086910d8e 0x43c0a18a2d00fa 0x20c33c81c50386 0x1bf443485eb0d3a) (w 0x18a402181e70bc2 0x17ae08588768a1f 0x1c6c377cb590fc5 0x43c21c807c8e63))) (q (q (w 0x2411086790656 0x21a42f086fd0a1e 0x18a40f385eb0522 0x1f1c004450f8086) (w 0x17860f3886f0bd6 0x1b0a37ec0430c52 0x1a0436586911366 0x1c6c0a1807d0082)) (q (w 0x2404186790386 0x7123a3c1e70da6 0x1d1c3a4ca0b021e 0x1bf428785eb1146) (w 0x143e314804303ce 0x71402688a30b81 0x79407d86298382 0x17961b885e48dfb))))) (q (q (q (q (w 0x143e02186fd0a1d 0x10c0f0886f0011 0x2d6c1c18a4a8dfb 0xcfc0b181c3008a) (w 0x1d1e0f0886f068a 0x1d3e21c8a2d068d 0x125424c8b550e11 0x7c526874f13ce)) (q (w 0x42c0e081c502ce 0x10c0f087470dfa 0xa2a37ec50f068a 0x10d23a3c6c90082) (w 0x10d624b80dd0a26 0xa2a289c17912e1 0x143a3a7ca95145a 0x28b43a34775873a))) (q (q (w 0xd1437e8747952a 0x13404947878a1e 0x144f2886a8f1b 0x7040e2804d0f1a) (w 0x10c1488787021e 0x274a3c3c7750dfa 0x2202110c0050442 0x624004879388b2)) (q (w 0x43c0e081c5009a 0x88436480410e9e 0xa4437e87750f0e 0x143c1a183450086) (w 0x240ba88ec8313 0x1bf60f385eb0cf2 0x1a0434881d50ded 0x15742b1807d0082)))) (q (q (q (w 0x2417188ed0186 0x1c6c0f385eb065e 0x10c0c485e10dfa 0x1f62878345145a) (w 0x28c05383d5006d 0x11c52582bf006f 0xd1403e80830386 0x79c2f5850f0686)) (q (w 0x274a03ec0430312 0xb8c22e88d9086a 0xd1403e810f0e92 0x10c0c481e70a1e) (w 0x11c5a3803680fb 0xf5600480830386 0x79c2f5807d0442 0xcfc02182910312))) (q (q (w 0x1f62878343068a 0x1b2c34885651229 0xb0c0c4c0410d02 0x10c0f0832f0392) (w 0xb0e287834500fa 0x43c0e0878d0389 0x11452b8b5a886b 0x21bc00481630386)) (q (w 0x2a540c4828a8bc3 0x22ec21a8a2d0bc2 0xcfc19780430522 0x1f42878343068a) (w 0x22e40e244358586 0xd1a110c10f0442 0x178408581c102ce 0x28b436480410e9e)))))) (q (q (q (q (q (w 0xa4416184350442 0xd0c1a2833f0086 0x622110c07d0a1e 0x17820c4c04113da) (w 0x1cc2161c1e70bd6 0x6240f388ed02ea 0xcfc1a182210586 0xd14516832f0086)) (q (w 0x17ac1ea807d0a1e 0xcfc1a1822103ce 0xf5628783450086 0x30c24984990b59) (w 0xf5408787490382 0x8840f382c30312 0xcfc1a2834300fa 0x1f6021850f065e))) (q (q (w 0x2d34224860915cd 0x88636f88388313 0x1a4c36889dd0d99 0x18140c482210cde) (w 0x10620c4c4ed0c2e 0xdf414b4221851a 0xa5e15b875a851b 0x2bfa0eec1dd0ec5)) (q (w 0x1041aa42b7861a 0xd5602083568587 0xe4a1a9c04106a5 0x10439443578082) (w 0xf560ef87c68727 0x72a0c3c0bd030d 0x144c841cb871e 0x10d61c687588833)))) (q (q (q (w 0x2aba1acc04106b1 0x73401d44498082 0x143e02086528077 0x1cf22f0c04113c1) (w 0x784406460983ca 0x19be0208a828ca7 0x212a2d4c38d0b51 0x7341e14681871e)) (q (w 0x1a4e1c8899e8787 0x109a0c4c71b0311 0xa2427646cd8866 0x10cc4cd428989e2) (w 0x1b7e02889888da3 0x25a40e089e30389 0x6ec1cc83648dfb 0x6ee1ce82e10652))) (q (q (w 0x109c03ac0750ce9 0x2934004898907be 0x185c2fd807d0376 0x79c0f28a2d0512) (w 0x41408581c903c2 0xc8c4e542898086 0x13c00447298a0a 0xb7c1c38729038e)) (q (w 0xe64552836506ce 0x1ca6021807d0376 0x22aa3a7c9f30b09 0x2764231846f0752) (w 0xa2406c818888c7 0xb7c5528367070e 0x7840f3839906ca 0x1ca40f28a2d0392))))) (q (q (q (q (w 0x626021807d0376 0x71c195883f10c1 0xd9c16f83870312 0x1ca41cc8aa506ca) (w 0x62603e80430522 0x1b6440384430dc9 0x724144c6d3145a 0x1c6c0dd814303ca)) (q (w 0x78403e818902f6 0x1efa0c4c39d0086 0x6ee34586d313e6 0x283c3b0836b0e9d) (w 0x28b410889830c32 0x70c0e0801b01f6 0x1c6c14443878e36 0xcac53788128513))) (q (q (w 0xa443a7836b0742 0x1d8434e8043038a 0x10c38d82110c32 0x4fc00a80088c33) (w 0x3ec0e286190932 0x50c0bb81730512 0x62403e8043070e 0x7140bb85c08513)) (q (w 0x2a5407d87650382 0x20c4c142898512 0x1db42f581c30382 0xdec2cd43878bd6) (w 0x1b7c00445c182ca 0x70c0e088ed0036 0x170414445eb82f6 0x10c03e81890bd6)))) (q (q (q (w 0x62403e8043070e 0x5dc3e5855e8513 0xb841138009119a 0xa44144886914ca) (w 0xd92113c07d0086 0x5941bd81c1063e 0x186c37681ba8513 0xa2454a871b09da)) (q (w 0x89c1a28a2d065e 0x1f402181890bd6 0x6ec1c3807c8377 0x220ddc0430312) (w 0x2acc2cd817313d6 0x6ec1708a4b06f2 0x1f40218189044e 0x2402789748313))) (q (q (w 0x43c19482df14de 0x28044ff41bb8e5e 0x6ec08781bd02f6 0x43c195832905be) (w 0x62403e8043073a 0x220400f89488377 0x1f40dd86fc837b 0x6ee0218189021e)) (q (w 0xa3c1b2821d0ed5 0xca452583791566 0x43c0dd82e10f92 0x10e021807d0312) (w 0x1b5a03ec28103f5 0x293427541898082 0x50c45a83928377 0xca45188b6c844f))))))) (q (q (q (q (q (q (w 0xc7e08786288503 0x21422afc0070dbd 0x38440145c182e2 0x18661bd891281c3) (w 0x121c47383b30da9 0x1a7616f80088c53 0x1bda36fc2b513d1 0x2942376c67713e6)) (q (w 0x128436046fd8432 0x1c240f58a2c8e53 0xbce0e48a4d05e6 0x9840c180bb0649) (w 0xc961b18365053e 0x1a2c4d287d90d59 0x10438e859f0da6 0x159439d472f8d92))) (q (q (w 0x1b0436586910942 0x1b061b58041126a 0x1a2c35680e10d35 0x1b2e49a872e81c3) (w 0x1cbe49e84390641 0x38636980e10d91 0x19d239dc3ad10e1 0x7f456a474f95f6)) (q (w 0xb2c2a8832708d2 0x14fc2a084f7058a 0xe1436486510b06 0x1b7437289f30dc2) (w 0x197c327863f0c56 0xdac21c85a3102a 0x1b0c3f386908597 0x15460fb8aec8a7f)))) (q (q (q (w 0xb0a31fc4590981 0x29aa3acc3710292 0x1bd23adc3430572 0x1b640208a4d02b6) (w 0x1bd635686c90dd6 0xc9a3b1c49910f9 0xd0c2a8476b8416 0xdac12283528aa3)) (q (w 0x10e02186b28eeb 0x21ea3c3c2df14e9 0x29623c6c3650ece 0xe7c1ce8ad1137a) (w 0x1e240f8878b0f4f 0x28aa0f8c39d073e 0xca23d8c1150176 0x7bc3c087b10d3a))) (q (q (w 0xe74568878903e2 0x1e9a0f8c399073e 0x7ac3d8832905be 0x2b441cc878903e2) (w 0x260a0f8c39d073e 0x10c085876d0b86 0xa841ae83a08217 0x7041958329038a)) (q (w 0x1bb2085c0430216 0xcbc2f58387152a 0x7c40858345145a 0x7c408582890086) (w 0x27a4193410b8086 0x229c10b82b50572 0x1b2c16f876a8513 0x24f414487b1022a))))) (q (q (q (q (w 0x240bf8a2a8513 0xc921aec0ff0f16 0xe8415c835d0dbe 0x1cfc43a8946864b) (w 0xc941cb800904c2 0x42c144878b01fe 0x24d2085c04303e2 0xe8415e8a290416)) (q (w 0x10c0f8810b057a 0x1b7c49a83a08217 0x42c19583290416 0xd8a085c04303e2) (w 0xae44f48327053e 0xdec144c3a1056a 0x42e02181f10216 0xd0c1ca89bb1561))) (q (q (w 0x42c0f8c33f0736 0x24d43c6410b8086 0x1c5c4568a650416 0xa3c525432585c2) (w 0x7ea147c325072a 0x2b44004873f0416 0xa241cb837706f2 0xa3c08587870f4e)) (q (w 0x42e02181f10086 0xc9c53582d31355 0x10c08581f10432 0x1cbc07d87468217) (w 0xa2621c82ec83e3 0x19ec333428f8216 0x10438482d3839e 0x3fc3648a2d149a)))) (q (q (q (w 0x9944c280090d5a 0xaf405e828f14e6 0xb14281810b0086 0xa7c4a0828881ff) (w 0x42c02182b50656 0x3fe16280ff0a06 0xd1a147c4a10bbd 0xa3c35680fb101a)) (q (w 0xa840f884390942 0x1b4c07f8329064e 0x42c02182bd073e 0xcac088894a81ff) (w 0xa245398265053e 0x1d3a0f8c503058a 0x36435682d30872 0x7c4144c3290716))) (q (q (w 0xe7c08580ff063e 0x1be207fc043057a 0x2a520f8c2b9056a 0x3ee4c280fb13ea) (w 0x68c0d480bb1205 0x13ac26480fb127a 0x157452683090e12 0x182c3a084850876)) (q (w 0xe7c21c80d90e3a 0xa8410b8329057a 0x3fc0f8832703f6 0x10c15c82b50216) (w 0x1c2207dc6d30942 0x1b24020828f8dd6 0xc7c0f88288853f 0xe7c15e80ff01f6)))))) (q (q (q (q (q (w 0xbca07dc10b0086 0x10417640ff8872 0xcec137875283e3 0x7ec290851f09aa) (w 0x143420081eb0d16 0x1c243f1828b0dba 0x12640fe83ad0b5a 0xb5455b832b092e)) (q (w 0x2b1c004894b018a 0x140c2a88ad103e2 0x1b24020865f0c56 0xe840e482c501fe) (w 0x7c6085804301f6 0x7b40f387f30d59 0xe840e482c503e2 0x1d3a0f8c10b01f6))) (q (q (w 0x1ab436480410392 0x3ec1d080ff021e 0x7c419480d90216 0x10e44d28864821f) (w 0x43c0f681e70d5a 0x42c0f8832901b2 0x43e07d83a10392 0x1b220c4c1890d91)) (q (w 0x15c15541f18216 0x1c6c0f586ea84df 0x1c24382849909c6 0xc8c0f880410392) (w 0x42c1d0873f01fe 0x2b441718009149a 0x7c602180fb021e 0x3ec1d0810b01fd)))) (q (q (q (w 0xe2c526829e81ff 0x72408581f101fe 0x7ea07fc0fb0742 0xb8c16b8009052e) (w 0x188438880e083e3 0x2fc05d8a2f09da 0xca40f78a2d022a 0x79c514820b03e2)) (q (w 0x72408780ff03da 0x42c07d8ad10742 0x14fc36341158086 0x18342d180410d5a) (w 0x2a2438d8b490c2e 0x2404282ab04ca 0x82c0f8811514ea 0x7b40f381ef1452))) (q (q (w 0x2b440e4810f01fe 0x42c02180fb0742 0x3fe49686c081f7 0x154407f892d0641) (w 0xe24496893c821f 0xe640858551021e 0x43e02180fb072e 0x1b4c250810b0311)) (q (w 0x626105892c822b 0x2d2c38780090e7e 0x43c1c48115127a 0x3ec1cb8ad10732) (w 0x295c3f9410f8086 0x2453a82c505f2 0x2b4435682cb158e 0xe64087831f072e))))) (q (q (q (q (w 0x10c085855101f6 0x42c21c41158a06 0xa261718a7483e3 0x2a2415588751429) (w 0x8244278684853f 0x7c43848499095a 0x1cfc1058a4d0732 0xa245688009053e)) (q (w 0x3ec1cb810f022a 0x62419541158086 0x45449e8b4b0206 0xe64021810f063e) (w 0x12458f410f81f6 0x45604282ab0e12 0x128407f892d0131 0x10c07d810b0aa2))) (q (q (w 0x295c04c40ff8da6 0x4540048aa7060e 0x28a41058ad10732 0x26636984a1072e) (w 0x26208ac0851589 0x3ec08780ff0872 0xa0204cc0430216 0x240848a7505f2)) (q (w 0x42c16540ff822a 0x43c04c8ad101fe 0x42c02180fb072e 0x1241a0803681ff) (w 0x2414b80850556 0x28a410580ff0512 0xe5c56883990132 0xde087804301f6)))) (q (w 0x231c3488a8f0a1d 0x12401880a70e0e 0x9143c7805300ae 0xa5c04285470556) (w 0x7341cc839706d6 0x10b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(27,126456186724384),(29,32438948716573),(32,516155),(33,1499310),(46,842274297200484497),(52,111611974123661),(53,435806883542358030672054009992),(58,9664061455),(59,1058470170803527819),(62,130304208887976),(66,31406784384219747868497034408588746783),(74,95668115996815),(75,842274296999182481),(87,3357667741823001608209),(88,25087350714439489479065606),(100,102816552321087),(109,57180510732344),(110,968390482211307670),(112,86446092146665936259317792),(122,828762948898070675),(125,126456455168183),(133,1532087),(135,126456186724496),(141,8117414155484147122321),(162,1841989291971141638),(163,1058466323049701515),(175,66800826302568819349110920),(192,83569058234400),(194,981886983952629915),(195,103366643605651),(199,56826044448500371395133588),(200,1558295504352665629),(221,193523710918744),(222,73148055835457595490033799),(223,986399381686542483),(229,10551785325185745502233),(238,87421711753363),(248,1499199),(249,222104838832168),(256,1612345298024587305),(264,193528676941856),(271,8523413675636835025030),(272,1941645),(275,747764146627700804244639965211),(279,102815948316811),(281,842274846889312426),(284,87421443252359),(292,32340684347767820887670790),(296,206715971100697),(308,6862972516324592582815),(311,914327493124669579),(321,842269349196808334),(322,279240771163602961),(323,1753177),(325,702640712613085216),(326,102816485187731),(327,83568252928032),(331,96218878451851),(347,711652309847171095),(353,1414163272303001626),(355,1414162722278776874),(358,17833685210871661313736710),(382,1094498968963571893),(383,102816753819818),(385,16443408569),(414,842274297200484505),(422,101717040799896),(425,1414163272303001642),(426,1414163272302936090),(427,1801474489188728862),(428,32438948806682),(450,1666464918739402802),(452,6789226074625692401823),(457,11142315338119512449038),(465,34457559077345613054541842),(475,14462706768234112671750),(481,3357703772269288071190),(484,118211527385238),(485,14564253847),(486,128108541436054),(488,963856092365529116),(489,15638077608),(490,87421711687819),(496,3357699280217485934598),(514,27808245609429035710103569),(518,66498484158208914712928410),(520,5801308944721869720671272428625942),(521,65289927304997658451706002),(524,1099011909875818634),(530,1504261105521393734),(538,463901001410535438),(539,1712272),(540,1523775),(543,284752506234715910802440798214),(544,104576326562183575138156550),(548,747786514375139103323181146126),(550,972895731106177177),(561,73148646149317537614151818),(565,17229222305567945749880842),(568,133605831123122),(601,14564376781),(624,14832844956),(625,1094495120471548054),(633,4243165512103071318041),(638,224308023345251),(647,32989308600346),(649,8966104026349407748235),(662,940939005888303287318314573850),(673,4021867631414115401768),(675,6973643971367699415073),(680,1089973376687399081),(687,73148092724462484783751307),(702,468422745127321632),(707,126042102344528122318643231),(708,3539006),(709,213856219643910),(710,203417369329714),(711,216055242899462),(712,218254266155014),(713,213308745809960),(714,222652312666118),(715,224851335921670),(716,224853953536044),(717,846779545021571226),(718,3481903),(719,3514655),(720,3547451),(721,3383358),(722,3547417),(723,91279729200584229332049962),(724,1396146124410445865),(725,3383583),(726,133046813048888),(728,118209782145162),(729,213310893555784),(730,2351166),(733,218256548134952),(734,10469253151),(735,3187043),(736,120409074057373),(737,788217906391629963),(738,3219811),(741,3350823),(743,2482238),(744,2744623),(745,3547439),(747,3088695),(748,3449143),(749,3547447),(750,103366442352689),(752,579403998942969938275937542176),(753,2176963526168177623071),(754,32438948700186),(755,1751932692720738310),(756,87421510336535),(758,396350854149652497),(759,1558304301049856026),(760,3099395317538511470598),(761,2842686),(762,224306009833544),(763,8929264583050610270409),(765,3383631),(766,2744607),(767,3514703),(768,3187027),(770,3383639),(771,1094498966815842487),(772,118208171548814),(773,3514711),(774,3383643),(775,3416411),(776,3514715),(777,3948013093426875834382),(778,481935743771099198),(780,120409073991837),(782,486437142294405145),(783,3874280172425214066732),(785,7896026202252887867535),(786,1053937981860438171),(788,103371644061172647422779414),(789,3449191),(790,3481959),(793,3416427),(794,3481963),(795,1558361479949549659),(796,4021867635814108299325),(797,1035943925054292115),(798,96218677321870),(799,1094495670428688586),(800,3449203),(801,8633918497494601515146),(803,16443408573),(804,792729752423358603),(805,1053958323832209555),(806,3357703786014794047517),(808,63228093120572),(809,120407194837134),(810,1918659564040838266886),(811,129207784677578),(812,50583441113150),(813,414375151149514766),(814,63778922922046),(815,3440702),(816,3473470),(817,2809918),(818,133605831188693),(823,11437499272096421175318),(827,1785949),(828,986376289995858059),(832,11437373169657520209951),(833,963870386016215063),(841,25840670990358),(847,100067236364351),(859,279249568330498086),(870,183623408033806),(872,1504258906229186574),(875,79170743287840),(881,792729753027223687),(883,1094495120471548102),(884,14832836817),(885,1245273),(887,702645110928244798),(888,1094503917571219657),(889,119311441690777),(890,65893320069445023646875670),(891,522468140215894048),(893,2892063),(894,1040455771018879144),(895,127008761249990),(896,1035946675981140168),(897,63777580499000),(898,50582904094752),(900,48383880839200),(901,4243233078742872473638),(902,71334740879533037279838348),(903,1094475876802961555),(904,3547423),(905,1058448728514674830),(906,91277699689437103546294314),(908,1094478076094898346),(909,14631010397),(910,3506238),(911,153518771299465282552003215374),(912,87971601735822),(913,968386083359498375),(914,990912328638914707),(915,10551929453568162258958),(916,117660227149882),(917,1044962120431952007),(918,1094477525801844870),(920,981870490875002942),(921,1062978716488294539),(922,837771247731761298),(923,3394592766715301666838),(924,127008761110703),(925,118761684787223),(926,968361891486441614),(927,96768768655499),(928,3514721),(929,157786093256736),(930,102266796490815),(932,7932924198398517723281),(933,3416379),(934,2580767),(936,102814874558598),(937,3099395317540793450536),(938,12765628834750780629023),(939,3449175),(940,1414162721943052317),(941,127005875364009),(942,1040432131183337622),(943,2892119),(944,3416445),(945,118207567044691),(946,842261101920067731),(947,103366643826827),(948,986391133402873998),(950,102815008776326),(951,842269348257251467),(952,1062978718233223343),(953,986406526632845459),(954,1414234198319259698),(955,1094503917571162290),(956,121508719665298),(957,1044962120432017583),(958,116560246309013),(959,66196252509633430609363084),(960,842269899086766219),(961,101166680875153),(962,279240771163570190),(967,6494024117452704669832),(968,968361341596418201),(969,1094495120403849351),(970,91277847263391892178780174),(971,977380085656101010),(972,977373487780929670),(973,990912328639144095),(974,13208332681419566800943),(975,3121467),(976,208914994790429),(977,129207784136843),(978,129207784038539),(980,1053962720066658451),(981,990912328639144083),(982,788222854663643278),(983,481918149437308975),(985,1094495120404332698),(986,118211594215559),(987,121510599164104),(988,120410617782426),(989,134704738697353),(990,121510196502728),(992,1058442130840731787),(993,12359597770156563185678),(994,6383294111765882896523),(996,1094477526070509718),(998,102815948423322),(1000,3210111812980367835146),(1001,1094498968963555482),(1002,119856431865872),(1003,134702188167317),(1008,63227824685112),(1009,50583440965664),(1010,414381199000584218),(1012,50033282596926),(1013,3357685765020355543046),(1014,1053963273782313164),(1015,986391685037965471),(1016,8670992143371883397274),(1020,27506272503542194532073478),(1021,1040432681274515591),(1022,23622918176),(1023,1040455770481934478),(1025,10551803340134145040406),(1026,190221619118106),(1028,716156463458951310),(1029,1099011914909311159),(1030,986376289995956366),(1031,193520220766233),(1032,716157013214765195),(1034,3407934),(1035,48382672633885),(1037,50033685151776),(1038,55616491349509745386070151),(1040,279253966913945622),(1041,279253416822382614),(1042,391847256133091353),(1043,118761685926023),(1044,15975159621249294188566),(1045,9039940540592490430638),(1047,133605831114962),(1048,1094503917571178706),(1049,3357667750069405982746),(1050,1540287703315832914),(1051,10551929453568162258970),(1052,3394597274164025098262),(1056,12765561280205473407007),(1058,522474737285857312),(1059,3394561238216825102353),(1060,986403780672577675),(1062,1062978719844090060),(1063,50033148280864),(1064,102816283861146),(1065,102816283877533),(1066,788223404620783751),(1067,87971601760395),(1068,10551816850933027127313),(1069,100953275899622720009322576),(1070,16443482301),(1071,1058442130840871051),(1074,279240771163602966),(1075,981886983818403975),(1077,1040449725516931207),(1078,968361341193633926),(1079,824246703410618515),(1081,1540278906819895321),(1082,792729753094414482),(1083,720663361621205127),(1084,990912328102273183),(1086,118761685434451),(1087,1558295504352436253),(1088,118211594018951),(1089,1094504467595583690),(1090,183624683593798),(1091,1058466873409224843),(1092,1058466873409249419),(1093,103915392925853),(1094,1040449725516685447),(1095,62871706699349633019265160),(1097,127008761258150),(1098,8966180598543021744346),(1100,73146911988722182323912850),(1101,8929066404872709161106),(1103,846779546028187787),(1104,1058449279075721355),(1106,63777781825596),(1107,96768768532615),(1108,129205167038618),(1111,121510733349021),(1112,1040450275608092807),(1113,972895730300870791),(1115,8560329705972183711912),(1117,8929264565456209174663),(1118,1094495670428213395),(1119,8929070911221921120426),(1120,279249018239107086),(1121,4243215057748501389374),(1123,986403230916870298),(1124,1094478076094898330),(1125,53199119357155448965939336),(1128,8670987639222433071242),(1129,986399382491603098),(1130,208914927550524),(1131,8929066404873044705419),(1132,1094493471136735379),(1133,1094493471136465043),(1134,851282596369686674),(1135,1094477525197996179),(1136,193519885615136),(1137,1089990971155439762),(1138,127008761389254),(1139,12618090910408166268950),(1140,124807925784691),(1141,8965964399367460831366),(1142,824246703410593939),(1143,1751930493697449994),(1144,1094503917571080390),(1145,116009685147786),(1146,68613440138143526198296711),(1147,121501940957216),(1148,648596970684858415),(1150,1058448728716075162),(1151,1094503917571096746),(1152,96218408689806),(1154,1711427238203187229),(1155,1558304301117038618),(1156,1058448728715903115),(1157,1842004685268148230),(1158,1824007878944710662),(1159,986403780672577695),(1160,102816485294234),(1163,133605831155925),(1165,1058449279075868826),(1166,1094503917571219669),(1167,120960977551507),(1168,1044962122311000233),(1169,66196437098682903925309578),(1170,1630361895557619754),(1171,1094478076094881962),(1172,8670987648018593210506),(1173,1094478076094660755),(1174,12684951709),(1175,8117414157133615882380),(1176,8523418197380820164758),(1177,1040428282691272873),(1178,12685107368),(1179,103366643761299),(1180,12416549017),(1182,86871888756769),(1183,972895730300936330),(1185,8523382168583801094294),(1186,96218408820878),(1189,98416425255046),(1190,8966135548799832473746),(1191,1711431637256339501),(1192,1035946125889290383),(1193,1035946125889290374),(1194,8486488680432355401862),(1195,1094498968963571890),(1196,73450582456316567458594962),(1198,1040432681274695830),(1199,118208171532426),(1200,8523413684433464967302),(1201,6826015962937036996744),(1202,968361891486351495),(1203,1630427866859126826),(1204,968376734960574611),(1205,1040449725651321031),(1207,1878064824006098994),(1208,1094495120403939478),(1209,11437499272096421175334),(1211,1058470171944501402),(1212,1058470169796755610),(1213,127008760782983),(1214,1040450275608436886),(1216,986404327542382734),(1219,1040455769877831815),(1220,599229175598864247485581377675),(1221,963870386017198219),(1223,1089992620221554834),(1227,129207784546474),(1228,86871082655759),(1229,1504258906229702670),(1230,720663361822449710),(1232,12617969311018801094687),(1233,62871706577752443885592712),(1235,193519952330781),(1236,129205167054911),(1237,12081045679),(1238,986391134678106271),(1239,65289410570967669760229521),(1240,986376289995923603),(1242,711653962940539014),(1243,846779546095444138),(1244,842260551895761030),(1245,842272098110234792),(1246,842269349062525062),(1247,6936818041062713081990),(1248,128104850071694),(1249,133605830893746),(1250,842260551560183942),(1251,842260551761551502),(1252,7969898747490334834833),(1253,1040455773099180166),(1255,15638143144),(1257,824250002012627091),(1258,1094503917638443174),(1259,995415378779332754),(1260,1053962723422060682),(1261,54105850610849319304118406),(1263,968370137823658119),(1271,85772108242972),(1272,1585386925803569184),(1273,1982581),(1274,720663362090942603),(1275,65893947393870761792094364),(1276,224308023312483),(1277,968361891486474387),(1278,8966153565944704819334),(1281,8634062633022300250250),(1282,8080642281020750913695),(1283,66800715464475091397607563),(1284,6936818038314403881103),(1286,133050571595792),(1288,12215238719),(1289,12214329391),(1291,10603716663),(1292,12215107647),(1293,13355929156955920621615),(1294,119857371389982),(1295,752189109372567687),(1297,1058466322579603590),(1299,133605830852786),(1300,6789226074625692450961),(1302,14362542169),(1303,115459191160925),(1305,972895727415115923),(1306,4381532844222440085561630317002896),(1307,12081045649),(1310,65288783476248604570755208),(1311,10551816859179431485462),(1312,8043492070650799079567),(1313,977391082450165909),(1314,120406858768467),(1316,1058449279075877039),(1317,12416639148),(1318,1179729),(1320,127008760987814),(1321,788217906391654539),(1322,981870490338173009),(1323,103915929796765),(1324,102816082641057),(1325,103916399673407),(1326,1099011914909573335),(1327,1094495120471548039),(1330,1094477526137757831),(1332,111610229284998),(1333,1040432681274704047),(1334,995413729243398294),(1336,98967791943846),(1337,129207784317098),(1341,73448810996860160622166042),(1342,127005338452137),(1343,8080516174183870578843),(1344,1058472918575866025),(1346,235850210787342),(1347,40686628356110),(1348,1094495120404078731),(1349,986403777450991755),(1350,12550660253),(1353,100067236380735),(1354,85772108693537),(1357,103365905481785),(1358,7969961829223145488518),(1360,87971601793159),(1361,23623073865),(1363,1099011912090706067),(1364,16443654361),(1365,539805937133561809179447034001),(1366,10603716655),(1370,972895731106341011),(1371,118761685672083),(1372,792729753027199111),(1374,129207784399023),(1375,27381178440),(1376,1094495670428459155),(1377,788217906391629969),(1380,1040455773099180175),(1381,101166882226237),(1383,1040455773099253926),(1384,828762948562706567),(1387,8966135553199758000274),(1389,1823983689688825871),(1391,7896026205551489368087),(1392,8966176092743229816966),(1396,481939041164967978),(1397,3383355),(1401,1058458625931436205),(1402,193520221216800),(1403,1585352840405770272),(1404,12765664862997775114269),(1408,119857236664347),(1409,63777513390136),(1410,98410317701146),(1413,8043744286519219970071),(1414,129660651740331165289259022),(1415,981871590655615111),(1416,53198971783200660266270860),(1419,517946946456313882),(1420,55616823422429918951276689),(1421,1094478076094881946),(1424,767579650770305587601245257750),(1427,127008761061545),(1430,837748699420696607),(1431,128655343083563),(1432,99517682008208),(1433,837756396002205711),(1434,100067236323391),(1436,86871888822305),(1437,15435751495),(1438,1585350641382555680),(1440,193520154116128),(1441,1278045),(1443,98967926145169),(1444,193524247789600),(1445,86871620321313),(1448,119856968736792),(1449,981868291314917409),(1452,10470228001),(1453,465519862336850895076083253388),(1460,8966176086145354850458),(1466,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571129,get4 s2571129 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571129 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2662a380f503f5 0x2404c83830d35 0xe2435681cd010a 0x3ec1cb8ad10732) (w 0x42c2a88037021e 0x21435640998086 0xc1c52b8b38810b 0x2207acaa70e1e)) (q (w 0x28a410580f5010a 0xe6408580990712 0x10c07d839715a2 0x1bd201bc037021e) (w 0x13143bd83bf0206 0x152c1d284150a52 0x1440cf8539127a 0x217c1328045009a))) (q (q (w 0x36408580090f82 0xaf415a839f0eb6 0xb5c28282fb072e 0x29ac4ae80bd1356) (w 0x10c10c8739064e 0x27cc4224085806e 0x28b43bd8a4d0a3a 0x1fec08880231696)) (q (w 0xaf408580851176 0x29ac4ae89ab05ae 0xdc0218219064e 0xcbc0f885ac806f) (w 0x21601b8345145a 0x8840208b5b0515 0x1ccc3648b4b10ea 0x292c280829704b2)))) (q (q (q (w 0x1cfc324831d1386 0xe741cd833f0012 0x2661a28a2d072a 0x30c4768b4b0dad) (w 0xcbc58185630aba 0xd1451686d3073a 0x42c21c82e3006e 0x2aac59c80e081eb)) (q (w 0x115c22f80c30172 0x1c742b1859f0aba 0x10e407a808b1606 0x292c280825b0556) (w 0x21404c82e31386 0xcbc08580430da6 0xe541a2839d0736 0x1bac2d64085806e))) (q (q (w 0xd14197810b0872 0x2d2c1474099806e 0x19245258297149a 0xe741cd80430012) (w 0x3860f88037068a 0x4242ae847701b9 0x3d622e88d905c6 0xd14042809901c2)) (q (w 0x28b43844085806e 0x1c2204cc0411696 0x229c04c84950932 0x29340478b4b003e) (w 0xab404486c90082 0x214021839b042e 0x21601b83450216 0x158c59c8a2f0ded))))) (q (q (q (q (w 0x2ec0598419033e 0x274c1968a2d017e 0xe7419782e301ea 0x9fc39f8395068a) (w 0xa9c525825b0a0a 0x21437e839b0432 0x26601b83430086 0x14744358a2d0af9)) (q (w 0x2d2c526877b0aae 0x224047801f065a 0xcbc04c8009114e 0x1414156873f068a) (w 0x8641538a4b04b6 0x10c04286fd0736 0x23b201bc0370686 0x30c4a8408583be))) (q (q (w 0x2660f187648113 0x4da059c08b1011 0x67a070c0cd03d2 0x1e6409b40f583d2) (w 0x29cc15540fb8276 0x40e13287a501ff 0x1582085c63b12a5 0x1c02087c0c10186)) (q (w 0x199426f411588ea 0x20141fe861e8313 0x183c2b5856909d6 0x205438180db0c2e) (w 0x10fa06dc4cf0b46 0x181c53241f1888e 0x6f600281bc8413 0x82e003817f1311)))) (q (q (q (w 0x131a10bc10912a9 0xfbc2604219891e 0xfcc26042218fda 0xadc56f42598fda) (w 0xa062eb866e84b7 0x199441787bd0cad 0xa3e08688768513 0x236a14bc0fd0165)) (q (w 0x117c392429f820e 0xb2e0bc8886856f 0x472169c96b0dcd 0x1e940e140cb8196) (w 0xb5620483f4823b 0xb8e00f801b0929 0xbb635386150d55 0x241a179c15b0975))) (q (q (w 0x1d54356431d8be6 0x2c1453d431f8db2 0x259c4a643218082 0xc8e40a843b0c66) (w 0xc961d283a709bd 0xd3c02083230fd1 0xc9e10288c08647 0x225427f84150311)) (q (w 0xca621984048313 0xc861b881510641 0xd4434580d91045 0x10ec191844d0926) (w 0xf9430a89070d7e 0xa7c02088150c1e 0x1b8214fc0370dc2 0x183c14f831f863e)))))) (q (q (q (q (q (w 0x1b642648041102a 0x1bac1ea81ba853f 0x70400d80fd0012 0x1c743a081e10386) (w 0x1c0421d84bb0286 0x1ab402088150c1e 0x1c0421d845d05e6 0x183c19284e10992)) (q (w 0x10414f8189102a 0x20c00441bb8db2 0xbce1ea8008853f 0x2202191c86f0e91) (w 0x17cc25d80090876 0x19c421984ea8657 0x2438e80870e82 0x50c0b181610656))) (q (q (w 0x7ac30480fd0382 0x2054307831e82c7 0x11d425a81630082 0x6ec24c84e1064a) (w 0x7020b1c4c90082 0x182407e89510c6e 0xc7e40a860f0db2 0x107c06d846b0371)) (q (w 0x21041b6836f07ce 0x1b7435f815b0b0e 0x2054307874b0d5a 0x1c743a084eb0b3e) (w 0x7ac18f86d90082 0x126402084b5006e 0x138419281630312 0x36e0dd84750992)))) (q (q (q (w 0x1a220b1c3bb0e45 0x1c7430a8741101e 0xb9c39a8a3c8377 0x202c170882a863f) (w 0xcae0a187e485c3 0x26ea196c081064d 0x10cc423433b85b6 0xd0655a8412867f)) (q (w 0x2c21a1c89f11d5 0x12e4483803d00de 0x185c2fd860d084e 0x1be1f2843309de) (w 0x2c61b3833b06c9 0xe8a19dc72d0c85 0x18c13643458952 0x4443e4434780b6))) (q (q (w 0x5a40044111843a 0x1c644648053043b 0xd760b28790869f 0x146a1b6c3bd0e55) (w 0xd0a1c3c3bd0436 0x1b8210ec89f043a 0xa621a1c42b07ca 0x190a1c4c3430ba2)) (q (w 0xd062098341000e 0x220219dc7510675 0xe840c983650aae 0x14a415c89c1047e) (w 0xef410d83870a32 0xe2e364837b043a 0xac416089990711 0x12441a583ad067a))))) (q (q (q (q (w 0xdec1b382450682 0xe221a0c69f0d66 0xb0424b8999075a 0x67c19e81250562) (w 0x11d425a81eb0696 0x9141b285570682 0x1a7c359837b06ce 0x7240f581ba8683)) (q (w 0xd2c593833c8713 0xd9c024892b16b6 0x1d441b282db0676 0x20bc21d838906f6) (w 0x12426483410cca 0x1a7c3a8833b06ce 0x7ec1bd834f151a 0xb6c19d836704ba))) (q (q (w 0x1b241bd875106ca 0x138406d83250716 0x11d408084b48677 0xcaa1a0c827092e) (w 0xef41a0843b0992 0x155c37f432b864a 0x1a7c1bd832b06ca 0xd0406d86c90222)) (q (w 0x1b245468325077a 0x36c27083250716 0xcfa088c6d90676 0x5944ef432b83a2) (w 0xcfe1a5833c8677 0xcfc5ad81c90375 0xd9405882db1356 0x205430784bb0286)))) (q (q (q (w 0x140410e82091432 0xc9c35e41bb86f6 0x91430a80810db6 0x183c25d814306ce) (w 0x286417686b3102a 0xdec54681bb05c2 0x132436484df082e 0x117421d84e101b6)) (q (w 0x4442808665105e 0x36c36441118db2 0x456237811481b7 0x6ee20a84090ee1) (w 0x6240dd811509bd 0x6ee06d8111064a 0xc0c00c848d026d 0x1c042ae8341096a))) (q (q (w 0x65c3a884bb0876 0x13241b281430326 0x169a0c9c11506f6 0x7ac19f80a50562) (w 0x22041a084b50032 0x9142ab81fb0e02 0x2a341448af30a72 0x105c20a840f022a)) (q (w 0x228439682db0812 0x183c2ce819306f6 0x1a7c35988150cc2 0xc9408a84df151a) (w 0x138406d81110312 0x10e0dd80430376 0x36e36e82050d7d 0x1b7435f832d0d59))))))) (q (q (q (q (q (q (w 0x10e02186d88223 0x23520c4c0fd1011 0x1c720c9c2c30f3e 0x182c2434197961a) (w 0x1a0c12d86a08377 0x96e03981b68413 0x10a20dec01b0379 0x133427742898e76)) (q (w 0x5240da42c3885e 0x42e002810a85c3 0x6e2176c4a10cb1 0x1ba40a0432d8102) (w 0x16d40dc43418342 0x4e437480aa869f 0xe2e1d684868713 0x2aa1cac1771211))) (q (q (w 0x18f21d1c1a10262 0x7dc29443bb84c6 0xbec09680d287eb 0x1240d381a508f2) (w 0x5b4003836706ca 0x4b60f281c081a7 0x984141863d03f5 0xff622187e4834f)) (q (w 0x82a200c2ff117d 0xd52105c26d00ae 0xc6a139c27904e6 0x17f442c4279859e) (w 0x1f0c2134405884e 0x82e105826a8827 0x112436284350d69 0x10662218488882f)))) (q (q (q (w 0xc821d8c3b10a11 0x25bc40a432189a6 0x6e42118488887f 0x52c0e54423897e) (w 0xcae1f2832a8297 0x26da223c37b06cd 0x112612b8379056a 0x892226c0810369)) (q (w 0x17fc38e4225803a 0x6dc075814488af 0x18941b14145836a 0x110c2f7446b86ca) (w 0x123635c86bd08f3 0x1a9c35584790d5d 0x12d6597829c88f3 0x127e24d849f0be9))) (q (q (w 0xbaa202c0730809 0x239a260c45b08b2 0x137e25184f10ebe 0x88a270c4d90e09) (w 0x1c72111c2af0c7a 0x14261d981bb8376 0x164a286c08f12c9 0x10121b9c37306ea)) (q (w 0x19d43708a4d07ca 0x1b640ad86c886eb 0x147e01b8a5a880b 0xe561ca82671131) (w 0x154a290c8290b11 0xb3c1ac453f8aca 0x151e3a6875886b3 0x121c2448467089d))))) (q (q (q (q (w 0x1546203888e889f 0x1c0be864b13b1 0x15ae0f489ae8ad3 0x2902292c52507b9) (w 0xf643db457d8182 0x67a1ecc1370276 0x61c0e3458782d2 0x169e040842a830f)) (q (w 0x1a1a2d6c1ef0155 0x199a2e8c6a9039e 0x291424245d78946 0x177e32f87570fc6) (w 0x14e220cc3b30831 0x285c1a743f187e2 0x38c243434f8356 0x151c40145398946))) (q (q (w 0x15a614885688a8f 0x4fa2f5c1e30381 0x24c428045ef8f2e 0xe822f9c95708b2) (w 0x222fec2c10696 0x187e11c86078cf2 0x7bc2fe46259362 0x18de1c88a3e8bfb)) (q (w 0x85a042c1610109 0xe3438a4217800a 0xb8602082e08c77 0x1c7a0b1c3a502c5) (w 0xe44208463d8722 0xca60e883288723 0x69a08ac3a70229 0xe3c0a241a782ee)))) (q (q (q (w 0xe3e0038394828b 0xc9a1cac2630555 0x5fc2af4327871a 0x42e084810a8823) (w 0x25e20d3c08d034d 0x2ab4088455f84c6 0x1be195806e8223 0x2a82195c85d0ab9)) (q (w 0xef4004464b82ce 0x144c4b8849702ea 0xef4472451388b2 0xdbc4a746579162) (w 0x12fc2a789248ccf 0x19ee221858c8a9f 0xf4638484e107a1 0x2d42341c5ff084d))) (q (q (w 0x1a2627884ef0946 0x2132348c0371431 0x37c35c469d8a96 0x11c0d446af8d0a) (w 0x24ca0c2c18b030a 0x158235ec921047a 0x1c32360c45d05ca 0x1340c546cb87ba)) (q (w 0xfee02883fa8daf 0x113236dc5b50369 0x15c2226c71d0b3e 0xdc3a2447788ee) (w 0x1bb607b80e08dbf 0x31a37ac0810d59 0x6140d146f981ee 0x1bf603281a4830b)))))) (q (q (q (q (q (w 0x1bfe262898f098d 0x1f629a807d0a75 0x14d635d80ef0d51 0x1a1a380c0e30e6d) (w 0x20d424286bb01c6 0x120c1d985348e0f 0x10c455f4483890a 0xaba386c4ed09e2)) (q (w 0x3342c3470f8436 0x1c561f284268b0f 0xc0609f83010271 0x15f61b3857d06c5) (w 0x10a38bc24f0a1d 0x144fe47198f66 0x1f8c52a87088e3f 0x93403d83268e4b))) (q (q (w 0x1cae21d84b880f7 0x124a397c4ff021d 0x224a399c453095e 0x13fc1dc86f1127e) (w 0x11c448b8a9c8e6b 0x1284384473788a6 0x18ee127863a8e73 0x23f239dc6630911)) (q (w 0xddc58d47458e5a 0x1d261bb89268e8f 0x1bc648e86f10755 0x1c223a7c4cf05d9) (w 0x4e23aac43303b2 0x19ec338446d88da 0x1b3e47086ce8cf7 0x1e12236c47308d9)))) (q (q (q (w 0x131438d447381de 0x1f4c417475b8992 0x209a3b5c10f08be 0x844c3477b96ea) (w 0x25ec10d87fe8f0f 0x145c11f8a508f13 0xf6c1208528847f 0x115e22b842887b7)) (q (w 0x1e2e264891f0e35 0x4b2195c8dd0655 0x1e460a1878d81fa 0x8c130886d1395) (w 0x284a011c51b055e 0x20e23cbc6b3006e 0x1e660ea84a301c6 0x1e5a3cfc26314b1))) (q (q (w 0xf7c20d47a59352 0x1e963d284388f4f 0x7140e381e110cd 0x7844fd47b1821a) (w 0x22c0f387208f6f 0x3fc3a485028f7b 0x3fe13183951356 0x53e1f3814f1065)) (q (w 0x164c2f483310195 0x162c1b9861d0a82 0x1b40088143029a 0x1b842128715120e) (w 0x78438d87a5029e 0x18842d284b70d22 0x2d0430b860d0bf6 0xdc21c80c90392))))) (q (q (q (q (w 0x3240f386748197 0xcc634880370872 0xcc421980cb0d7d 0x1a62065c4ad006e) (w 0x47a037c66900de 0x41ab85e9066a 0x1b40088143029a 0x6ac2128715120e)) (q (w 0x53c01482910dc2 0x169402081e700de 0x185c30685fb0c42 0x78438d843309de) (w 0x3240e484b70d22 0xcc406584ad006e 0x1e943cb804100de 0x78438d81e70392))) (q (q (w 0x1a4401b84390192 0x3240f2868b096e 0x634880370872 0x27ec004401187a2) (w 0x1be14783d50053 0x1462065c1e70381 0x47e28e85750716 0x121a0a6c1e90745)) (q (w 0x196a0a7c3b30942 0x131c26183df0992 0x8400d87128663 0xcd619c83188043) (w 0xd5e3ac874d05c1 0x108a1b9c4d909dd 0x113a073c44501ce 0x56c0dc438b8c06)))) (q (q (q (w 0xe5600086848373 0xa26039828904b5 0xe8e26584cd0b65 0x108e266842f09d5) (w 0x1b92212c24f0bc5 0x176459044cb92ae 0x6dc31e85af048a 0x38c35f44cd840a)) (q (w 0x1584372451d8d16 0x15d604081b88ac3 0x94e12983e90a61 0x71a1f4c1790b85) (w 0x3144d645a58116 0x237c37245e393b2 0x18f638f86e48c3b 0x156c23886471255))) (q (q (w 0x39a238c2e5021e 0xdf40fd40e782aa 0x10cc3a1825a86fb 0xb3c14a85208cb7) (w 0x1b9214ac38d06b2 0xb5c372445988b2 0xb6e16d86e485af 0x1b9216ec2dd0dc9)) (q (w 0x156c37245218ada 0x15662ac86e48ab7 0x1b922aec55d0dc9 0x15342b744ff89fe) (w 0x15be39686e48adb 0x1b92282c54d0a09 0x153417545578aae 0x11962a6846485d7)))))))) (q (q (q (q (q (q (q (w 0x1b92229c4530dc9 0x117c372445588aa 0x117622e86e488bf 0xba2177c54d05dd) (w 0xb9437242e98a9a 0x19a63d986e485cb 0x1b92281c54d0a05 0x20bc37246998fa6)) (q (w 0x1cb641886e48e3f 0x1b92332c6650dc9 0x15342fb47439106 0x1b9e37386e48bef) (w 0x1b923a6c8f10dc9 0x25643724797917a 0xbf617e86e48f4b 0x235a3d9c54d1135))) (q (q (w 0x24ac37247bf8a9a 0x1f1e2a68a0c8f87 0x1b923e4ca270dc9 0x297437247cb94be) (w 0x1f4e2a689f28f9f 0x1b923ecc94d0dc9 0x29ec37247db9512 0x138e27186e48fbb)) (q (w 0x1b923efc9710dc9 0x23fc37247e795ae 0x1fb656086e48fd3 0xe123f9cb690dc9) (w 0x153420843858a9a 0x6f62a681bc8823 0x1b92087c10f0dc9 0x87437240438086)))) (q (q (q (w 0x18fe31f86e4843b 0x1b92058c0b10dc9 0xc8437242d385a6 0xade15b86e48643) (w 0x118a105c54d0415 0x153420044638a9a 0x1fd62a688be8803 0x1b923bbc7770dc9)) (q (w 0x153423c47f793aa 0xe3e2a6838e88f3 0x238a3fdc54d1551 0x17cc37247ff8a9a) (w 0x144e28986e48be7 0x1b922a6c54d0dfd 0x1b0437246ff8e32 0x1c6639a86e48d83))) (q (q (w 0x1b9239ac7470dc9 0x1cbc37247478e92 0x1bc637886e48e5f 0x1b92195c32b0dc9) (w 0x1cdc37247458e8a 0x1cce39986e48e6f 0x1b923a4c77b0dc9 0x1e4c372476b8ed6)) (q (w 0x1e4e57086e48ef7 0x12d2238c4710dc9 0x23c3d846e59332 0x183425d86d89003) (w 0x153a25dcb490c2e 0x1ffc3da454f87ca 0x940bd80051166 0x10ec38d84ba804b))))) (q (q (q (q (w 0x21d41b080250ac2 0xcec30481c90286 0x714002821b0a02 0x23c08689df02f6) (w 0x23c08681c5073e 0x23c08681c5128a 0x23c08681c50f3e 0x2a042818744804b)) (q (w 0x244422481fb034e 0x2af40d3c2630eda 0x1f0c4df433b804a 0x183600086b88977) (w 0x1e7e01283990975 0x28143d987bf0bc5 0xe5219dc33b006e 0x1c6c0c0860d09e6))) (q (q (w 0x72401b8a4d0676 0x1e7c0f281e703c2 0x170c4b480088677 0xc7219dc0250676) (w 0x26e218ec00109a6 0x9619d8173004a 0x134c1b8852d06a9 0x994111415182a2)) (q (w 0x1b12046c003011a 0x692111c6c70e16 0x205a0c5c92f0316 0x198c473433b83aa) (w 0xaec04582ac8a5b 0x185c27545e3841e 0x1c2e060855c8cc7 0x1e7e2ae847b0ae1)))) (q (q (q (w 0x1a4a3dac2c50ab9 0x13fc55e47ff8412 0xc5c0098314900f 0xc4b589608027) (w 0xa5614a834e9013 0x1582405c1cd0d29 0xc243eb80d50172 0x2f43ef430988fe)) (q (w 0x43e3d284cb021e 0xec223fc5630f69 0x2dc17543b1878a 0xf161b281a305f6) (w 0x183217cc2f905d1 0x1d3c34247b5871a 0x203e19c87e08faf 0x15943f0830f087d))) (q (q (w 0x19fc34284430a5a 0x204e2648b3c861f 0x4da3dfc1770f7d 0x23c387402d805a) (w 0x24dc15181868e1f 0x7942e1418782e6 0x205e3b781771316 0x14143b6821b0045)) (q (w 0x1db2011c1c3038a 0x70c0e280230042 0x61c08b4023873e 0xdc156821b138a) (w 0x7943b681c2822f 0x24d4156821b022e 0x8e01182ad041e 0x2a0410785051395)))))) (q (q (q (q (q (w 0x45e1bb81fb011e 0x69c28241878046 0xdc20083a09033 0xa8c1508a09103f) (w 0x61c04788191396 0x110c21f40238046 0xa8601b87b2830f 0x1b22151c0230d65)) (q (w 0x6820dcc6ad0372 0x1c43c241a183d6 0x1b4a038c67303a2 0x3641d6848f0912) (w 0xcac0cf48198876 0xcae0f580370342 0x160e2d1864f0b05 0x1b5436280af0ce5))) (q (q (w 0xb3c59640af8d52 0xe4435f82050636 0x176438e859f00e2 0x81413c40718cbe) (w 0x1c435486a10d46 0x1572038c65f0bb2 0x4840678571063e 0x9e60d2819f08fa)) (q (w 0xe042b880d10655 0xc7e01b88dd0aba 0x61446e86470ab9 0x6121c8c0370086) (w 0x28c20782c11116 0x1340308783014a 0x1522323c16d02de 0x106e0c2841b0706)))) (q (q (q (w 0x14ec20d84c909d5 0x1b7c281871d0e82 0x239229dca4d086e 0x14c20a83f10a0a) (w 0x2c5c1a786a287e3 0x83c3e044159332 0xe0c0fd84150d66 0x61420d836b0702)) (q (w 0xe4435f853b07e2 0x50c0308499006e 0x14c0b78055009a 0x7ac323843702da) (w 0x19621c8c6f3095e 0x132424c8a4d0dbe 0x7ac0cf837b0342 0x16b21f8c6f300c2))) (q (q (w 0xe0c0fd83f10582 0xe440cf83410702 0x4ac09486f300c2 0x3641e5848b024a) (w 0xc08981eb0232 0x266422b4125806e 0x1cfc35941298dbe 0xd0624883ad0252)) (q (w 0xbc11a823b149a 0x24e40fd84650282 0xe041bd83830086 0x1843bf819f0342) (w 0x1aca1c8c1eb0752 0x1240228071054a 0x123c23785190342 0xd0436f80d9006e))))) (q (q (q (q (w 0xaa409486b28343 0x12440248045075a 0xeac0d084530656 0x44c09281190722) (w 0x962022c0370006 0x29340228451115e 0x8d411d83ab067a 0xe44019802f0482)) (q (w 0x44c0938119024a 0xc2a019c0370006 0x11637382ef0ada 0x112094c4650085) (w 0x1bfc19280370f66 0xd41d383cf00d2 0x16c0f581a3033e 0x67c02f804903f6))) (q (q (w 0x4640938033125a 0xdc001811303d6 0x1f1449c4033824a 0x44c0f580330282) (w 0xce09280370006 0x22a4022c5f700e1 0x1a601b804305aa 0x141440485cf082d)) (q (w 0xb4c28040718d66 0xfcc22380710f4a 0x16420483ab00d2 0x1acc04a81a51332) (w 0x17c13d87831526 0xe841588037056a 0x12c13c405f83d6 0x116433487db088e)))) (q (q (q (w 0x1c2034c1eb006e 0x2a4c00183ef1446 0x1312038c03703d6 0x8641ee419b8336) (w 0x66c0d288af086e 0x1a417585c100e2 0x17f415880d10242 0x33c0fd82b9047a)) (q (w 0xdc0f581230742 0x18450381a480d3 0x1c402283aa80e3 0x174c14c824506ce) (w 0x7ac06c80370b12 0x1c61d68456808b 0x10dc52683ab07ba 0x11402181a500c2))) (q (q (w 0x1acc04a899900d2 0x17f411e82b91526 0xe84158805f03f6 0x4940f5811901b2) (w 0x34406781210246 0xdc00181130066 0x222406d86e4808b 0x17e36f85890ba6)) (q (w 0x167c02f81b90db1 0x266406c80370e3a 0x17e1bd86df0d66 0x24b402f83b90a49) (w 0x9ac02c405f886e 0x1b6202cc88907de 0x1ab4364859f0aea 0x17c1d580590e3a))))))) (q (q (q (q (q (q (w 0xe0c06c86b3012a 0x88a02cc37b0dbe 0x1f2436582cf075a 0x99402b85010a92) (w 0x14f42b9858280bf 0x123c27a86cb0a16 0x1b24167831f0f92 0xc6c02f82ab00a2)) (q (w 0x36435f80af0632 0x293421b838306d6 0x18ac2ec823703fa 0xae439f820f0cbe) (w 0x33c068819900b2 0x24b408c81250242 0xcc0ce80030226 0xdec36f803711ba))) (q (q (w 0x144137405f808a 0x16415c805f098a 0x34409081250232 0x24b401b80030226) (w 0xcc0228199033a 0x1ab4202834e80b3 0x1b401b837b0d7e 0x131416081eb0146)) (q (w 0x16416080a300a2 0x114496819d0332 0x7ac06c80330242 0xce01b80030226) (w 0x1acc4cc834f0d59 0x28743ee40458d7e 0x1b7c20a834f0d4e 0x1afc15286b31332)))) (q (q (q (w 0x50401782350476 0x237449681951272 0x7ac01b836b0706 0x14c0b7804d0286) (w 0xdc022405982da 0xd3c21a86a8808b 0x17c038851880bf 0x266452680370d7e)) (q (w 0xe8415886df0d66 0xe8411e82b90462 0x50c0f5834b0bfa 0xd4192818480bf) (w 0x24e40fd8a3d019e 0x7ac00182ab056a 0xd40a18044806b 0x14c06c805900be))) (q (q (w 0xcc026816f02da 0xdc0018113024a 0xc2c23d856c806b 0x7ec0c2804305de) (w 0x29415f839b0242 0x11c02681eb014e 0x5bc0b6805900be 0x46408981250066)) (q (w 0x11606c80370006 0x1e0c0508a3d03f5 0x258a029c1eb0742 0x7ac0228053024e) (w 0x16402f8047009a 0x44c092803302da 0xd406c80370006 0xea426e8128806b))))) (q (q (q (q (w 0xc3c40786be808b 0x38c19a40478f6a 0x16622f89d880a7 0x17e29784f50ab5) (w 0xf8420e80f1090d 0x13a421887e5097a 0x18638e86110c16 0x68a034c85d0ab9)) (q (w 0xeaa038c8af02d6 0x201c08740959126 0x118439640a189fe 0x7dc16b88b6814b) (w 0x84c17340a789fe 0x13fc3fb80a700fa 0x2be2cb838a814f 0x48603c81590369))) (q (q (w 0x250a092c37d0161 0x426085845b0212 0x7ea085c087038d 0x98c1dd82831222) (w 0x566256880e824f 0x5640cdc0370d7d 0x77c19141598d16 0x124c23a80dc8343)) (q (w 0xeac378897c81bb 0xef438c874c8347 0x134436c41b98006 0x1cb210cc7e30427) (w 0x13fc003845d0e6e 0xb9c1fa80a68447 0x1f240fb821e814f 0x265c2058265014e)))) (q (q (q (w 0x1f6422981a3074a 0x6e4111800909fe 0x68c2298492814f 0x1dc05341a38de2) (w 0x68c27f80090816 0x1d0c01b81b90446 0x6e4111800900ae 0x1de27f81a3132e)) (q (w 0x79c0f08af70da5 0x284406480250392 0x1043648691006e 0xfe2053c61b0cbe) (w 0x1ee440b82a3100e 0x10ec0bd890f0892 0x14e443986d91676 0x1b4c526868b0022))) (q (q (w 0x7240f381e503c2 0x2844064838d004a 0x1a4402086c90d7e 0x19f41c6867e8023) (w 0x136427941a3966a 0x68c50986b10d1e 0x79c52681e10392 0x68e01b869f1526)) (q (w 0x1b240d180250d21 0xe643f740418082 0x3244ec8463018a 0xdc21c881702f6) (w 0x140a10fc0410d22 0x246c4548127022e 0x1a440bd821f157a 0x45e0d184390082)))))) (q (q (q (q (q (w 0xe5407184df0db1 0x79452681170c1a 0x10e406481c903ce 0xdc02086910da6) (w 0x24d42f080b08083 0x146c11b81178436 0x7840f381c90a2a 0xdc0648041100e)) (q (w 0x72410781168347 0x10440381e103ce 0x1c0208bc0370192 0x87e30683950e36) (w 0x276428f85570fdd 0x87c118c17b102e 0x79428b8519075a 0x1b4c0f38a4d03c2))) (q (q (w 0x3240208807004a 0x2b3a11bc117006e 0x8c40d1423b8a22 0x201c08b82370476) (w 0x1060208037004a 0x1a2430b86050021 0x29340f281c90082 0x9436980c903ce)) (q (w 0x205c4ec4011806e 0x1e6436a843b02f6 0x1a5c343800109b2 0x7840f283b30d76) (w 0xdc01286d30192 0x1d7c38340018022 0x276421d8a2d09e2 0x410f817b102e)))) (q (q (q (w 0x29340f081e50392 0x9436980c903ce 0x69a000c011006e 0x455e80ff011e) (w 0x284401b8a190022 0x17c2000c439006e 0x12e425f803d110a 0x129424e87eb150e)) (q (w 0x175a008c0010886 0x41e8828b0866 0x1060008738807b 0x1622064c0010e39) (w 0x42da40ff8002 0x68e0008708822f 0x10c409088ef0745 0x1c7438487e30b3e))) (q (q (w 0x10c41db41a78002 0x3ac213842b0b1e 0x438e87850bfe 0x8c6526899a843f) (w 0x1db211bc0011035 0x8ee07e812d0472 0x290c0988a370155 0x10c00584408263)) (q (w 0x3d40d481430ea2 0x1a6c1bd80650262 0x10b411d86ad039a 0x1b642678aa309d6) (w 0x72437984b10932 0x1ab41ae869a8017 0x19d4098c1d103ae 0x18443a082370016))))) (q (q (q (q (w 0x424c86d90e3a 0x22bc20688d28017 0xdec0f5800b02e2 0xca211dc6f30962) (w 0x41ae86ad0286 0x213c26086d88483 0x125400c8a4d0602 0x9660008101104e)) (q (w 0x1b742c682d30251 0x190421d846f008a 0x124c0d28999064e 0xd402486b3014e) (w 0x91412c8009137a 0x214422382c5156e 0x1afc1bd81eb06ba 0x19d4098823b006e))) (q (q (w 0x5c433b8240808b 0x25e2022c675008a 0x99c3f484ff00aa 0x5f40bf80088093) (w 0x1a6c01d86ac80ab 0x5f40b586c9059e 0x179201dc6bf02ea 0xdc01d4131859e)) (q (w 0x90605d863c8477 0x2cec03c807f015d 0x3bc41b85af0eae 0x12dc05682410da6) (w 0x1afc0ba86ad0286 0x50c36d823b006e 0x2be00081750d5a 0x1a6c11dc1cd0d59)))) (q (q (q (w 0x5ac0ba80af0483 0x2ec3ae803a815f 0xa1201dc0af0182 0x5ac12086ad0286) (w 0x1aca12cc00102ea 0x99e37a82659202 0xb84369806d0be6 0x1c74432859f01de)) (q (w 0x1b2435680bb0286 0x5ac120869b02fa 0x19d401b86bf02ea 0x304057872f04b2) (w 0x113435940af8002 0x1ab40a180af0076 0x40ba816b0482 0xce40e786f68077))) (q (q (w 0x1bda057c4c90932 0x1a2c19c84c90dd6 0x5f60e786ac82d7 0x1a2c2ae856302d6) (w 0x1f7c08380f7017a 0x5ae22f803b0986 0x50405e83030ab9 0xc406681ed0ad6)) (q (w 0x7ec031838884b3 0xd241a5812b146e 0x11dc2ae412b83da 0x150c56d839284d7) (w 0xcdc2c2836f03e6 0x19742ce87610806 0x198440a82ed0e06 0x158c15882bd0d66))))))))) (q (q (q (q (q (q (q (q (w 0xbc41c0830b0742 0x4ac1ec80bd04d6 0x2b4066803104b2 0x4ae00081ed0992) (w 0x1ab4077817d0bbd 0x74432d41f38002 0x7cc345812b0cea 0x13243dc84db115e)) (q (w 0x1b2422f803b0986 0xa1c36986ad01de 0x2bd2095c00102d6 0x1a6c12088030df6) (w 0xec26184c90256 0x1ab407786c908be 0x130a095c16b0da6 0xa1c22f803b11ee))) (q (q (w 0x7ce00086bf02d6 0x276428487770db9 0x117c01d80070002 0x1b4c4d8868b094e) (w 0xec0e080d9017a 0x7cc0e4812b02d6 0x4ae01b86bf061a 0x142b787f10ac1)) (q (w 0xec22f84c70256 0xec00389d9000e 0x1084384412b88be 0xd5a0b5c0010376) (w 0x1a6c09686ad00e6 0x7ac0e486750d92 0x7ce01d800501f6 0x7240f485470d35)))) (q (q (q (w 0x1a6c120854683d3 0x7a409b803100e2 0x1c4a580b7058a 0x1ab407786ad000a) (w 0xb140f980b303d3 0x14003894b016e 0x7dc17c86bf0d92 0x7ce09582e905ee)) (q (w 0x252c01d85eb03d1 0x1ab20f4c005000e 0x3ec0e48727025a 0x1c742cf81e900ea) (w 0x7dc17b81f30d66 0xdc35f82f905d2 0x1c4a580b70076 0x1b4c09586c9000a))) (q (q (w 0x209436941e98002 0x966000868b03e7 0xdc0f482c50d7e 0x85e4a1821683d3) (w 0xec0f4894312a5 0x31400280071296 0x144a58a6c83d3 0x31400387b90f56)) (q (w 0x276a137c1e90076 0x14003894b0196 0xcbc0e485dc8197 0x1bd434087270532) (w 0x16742ec80cb0d5a 0x1c74330865f0b3e 0x9141ad82630d66 0x276416f86bf058a))))) (q (q (q (q (w 0x401d80c5000e 0x1bd4120847284f3 0xec35980cb0d5a 0x2a0428140cb8002) (w 0x9e422380cb0a6e 0x4ac45481fb0a96 0xb7c35f87b905b2 0xec062800713b2)) (q (w 0x1ab437a84728197 0x32c0f442798002 0x902065c26f0da6 0x1f4c2bd41e98b82) (w 0x32c1b2426f850e 0x91408842838076 0xec4a1810906d2 0x3bc0cd41098522))) (q (q (w 0x1a4c06c81090da6 0x26406b41098d5a 0xc1423e819d0126 0x1c00280c70ed2) (w 0x28b419d40c78f36 0x41c34d80010d16 0x42406380f306f6 0x31e148803b0506)) (q (w 0x7a206bc37b16b1 0x31c0e480d70eca 0x248c35940c78506 0x31e01d8007018e) (w 0x1eb206bc9350505 0x1acc0368675041e 0x167c13c878504b6 0x435680ef0e3a)))) (q (q (q (w 0x122459d80d703d2 0x1ab401b86bf01de 0x31c22d86d30876 0x35e000871d0c16) (w 0x4263458a2d0ea9 0x24c01182310db9 0x1b4c0958007000a 0x1b438e85ff08b6)) (q (w 0x26b413e80c71302 0x79c000828301ae 0x31c05f80d70382 0x1b82063c0cb0076) (w 0x221438240d789ee 0x127c103842f0766 0x5ac2ca85970b92 0x21943c2815700fe))) (q (q (w 0x438e85ff0d26 0x7a60368266833b 0xe82118c36b06a5 0xaf412dc2a70eea) (w 0x1f4c08f857684cf 0x13aa08fc6d3050e 0xebc0f8842f157e 0x1c7430581bb090a)) (q (w 0x80c48582870002 0xd3c0ab82670d66 0x7240e8867503d2 0xc6c0fe8229033a) (w 0x185c3a585d9065e 0x2bac40a865f1042 0x31c36482cf015a 0x1ab436980ef0256)))))) (q (q (q (q (q (w 0x85a0cec19b0002 0x116c01d80070b62 0x37c41141bb833a 0x1afc16786ad0d16) (w 0x1d6434d41e98002 0xb3c0f486f9019a 0x20543a581bb0d7e 0x4ac06386c90076)) (q (w 0x67422d80cb0d5a 0x3cc09640cb8002 0x67601d80cb025b 0x9620ddc49910b5) (w 0x6740f081e98ee6 0x1b2401b86bf059e 0x7c6065812b018e 0x1afc167819d03d1))) (q (q (w 0x4ac06386c9006e 0xce434541e98196 0x85e01b86bf033a 0x1b4526845b0661) (w 0x19bc28e85e90da6 0x1764364803b042e 0x67409580c70cbe 0x406580370d7e)) (q (w 0x7a606581e903ce 0x7240e98ac30ce9 0xec0f8869b03d2 0x74e0ce868b0196) (w 0x24c2f482171041 0x32c01d8007000a 0x1b2401b86bf059e 0x40e9812b018e)))) (q (q (q (w 0x79c3b981f283a7 0xb3c0ce868b0196 0x31c36480370d7e 0x31e00081d30256) (w 0x168a065c7150dc1 0x31c109419d8002 0x74e09681610d36 0x198a0f4c00107f9)) (q (w 0xa1c10c85a300c2 0x1a6c0a186d90902 0x17fc1a140618002 0x125c397871d075a) (w 0x31c06186d90c7a 0x18436981310002 0x3cc0f281c500da 0x143b686c90286))) (q (q (w 0x4b40b0869b018e 0x1860e980370d7e 0x13b2096c10700ed 0x28b4098c71b16b2) (w 0x1fac0ae880483a7 0x10f41d783b50fa2 0x28b443985390846 0x182c2d186170d16)) (q (w 0x4369871d0c22 0x27ec06386d9015a 0x408440ad80c2 0x78405641098cea) (w 0x5760e4886e815b 0x1afc03080850211 0x6ec3844085815a 0x57404281a1149a))))) (q (q (q (q (w 0x1afc082871d0bfe 0x2160008161015a 0x74c09887630321 0x862056c69b0db2) (w 0x2b2082c001145a 0x168c38e86170c22 0x2d6408281070002 0x18406380850d36)) (q (w 0x140f38092810b 0x41c0b981c7000e 0x2143648969004a 0x15bc4288730815b) (w 0x28b401b851d0a5a 0x1c00280ad0da6 0x5cc03080c70db2 0x21600080850d92))) (q (q (w 0x14e000820500a5 0x9aa056c0010e05 0x3840a080bf017a 0x7dc0f580cd005e) (w 0x16ac30b8b40820b 0x744098c8370213 0x12cc3dd41418cea 0x2aac05d80e10276)) (q (w 0x7ec16e830b0a42 0x3340a08105125a 0xa1c326869b03d6 0xdc35f80c70db2) (w 0x38604286ad0da6 0x3ec1d080bb031d 0x3840fa87830706 0x1a6c0f580cd000a)))) (q (q (q (w 0x31c36c82870c9a 0x1ab436980370d7e 0x30c3cf40e1810a 0x18c0d4819f0182) (w 0x24b409881d10cea 0x3841a583491272 0x193434d80cd03d6 0x1afc06386d9050e)) (q (w 0x21435686d3006e 0x1a2c0e7813081c3 0x1b64369828701c2 0x1afc04286ad018e) (w 0x4240d940e1806e 0x43f141098002 0x31c11b86d88263 0x31c021892e8283))) (q (q (w 0x1bcc0e8867500ca 0x38422e80f70926 0x73434d81cf0d16 0x5040e480850d5a) (w 0x24b449c810482bb 0x19d434d815d0706 0x73c0e881cd0d16 0x41604286ad0282)) (q (w 0x126437580f70925 0x386070845d020a 0xa62082c0010535 0x414e41418002) (w 0x58600081b282bb 0x6d20c7c001036d 0x418b41918002 0x6ce00083188343))))))) (q (q (q (q (q (q (w 0xc6a0dac0010629 0x43c241b78002 0x74e00087e08377 0x20820f8c0010bd9) (w 0x441241f38002 0x85e00088148427 0x1852114c0010cc1 0x443242598002)) (q (w 0x9ae00088c284cf 0x194213cc0010e09 0x43ee42838002 0xa2e00086b6850b) (w 0xf0a14cc0011149 0x4309429b8002 0xa8e00086ee853b 0xbb2152c0010fc9))) (q (q (w 0x425a42a98002 0xb4e0008374856b 0x65a16ac0010a11 0x457441978002) (w 0xb7600084e085af 0x177a16fc0010825 0x421f42e18002 0xbb6000872485d3)) (q (w 0x1d3a0c0c0010301 0x422642f18002 0xbe600084cc85ef 0x39a144c0010511) (w 0x419d40e78002 0xc3600087d68607 0x213a187c0010e75 0x419643158002)))) (q (q (q (w 0xc660008794862f 0x203a009c0010025 0x4090431b8002 0x56600081588243) (w 0x61a10cc0010431 0x2d645a440018002 0x29320c3ca8d0e36 0x17fc06c885b1022)) (q (w 0xce43b680c903e6 0x87218fc0370d7e 0x169c58086b306f6 0xf9430785ff097e) (w 0x1b6421d82170192 0xef41d684e30926 0x26f453843238dc2 0x1acc1208692864b))) (q (q (w 0x176c0db81fd064a 0xb1401b86bf01fe 0x1f7c01980d90d5a 0xef400482db00aa) (w 0x26ac3c0403385ca 0x169c03986b30cea 0xcc36c83e50856 0xeb416d80c90bfe)) (q (w 0x1ab417283bd0012 0xfbc42440338dc2 0xc7c24c8302864b 0x2a3434d83bd0607) (w 0xc7c3c6868a863f 0x2402480330eda 0xce17282c5077a 0x1a6c3c683030d15))))) (q (q (q (q (w 0xc1628a8d0eda 0xa6c19286d88607 0x36424c86f30916 0x1f6c01983688537) (w 0xc7e22c849100aa 0xc9658081cd04cd 0x44c34d829b063e 0x1ab401b8007006a)) (q (w 0x2144580411381b2 0x2ec06380e10537 0x44c18fc0090ade 0x1f6c1b441138d5a) (w 0xdac142432980aa 0x1b6458084d30ece 0x1c01a869b0652 0x1a6a142c6ad063e))) (q (q (w 0xc7c0038035064a 0xc52192c0d90356 0x70c0e481e7149a 0xca41b486d9009e) (w 0x214004876d0606 0x1ee408a84e48607 0xd422c80550986 0xa1418f832505ca)) (q (w 0x44e18186ad0226 0xa9202ac0550fbd 0x45636c8b010e36 0x1142238a370f1d) (w 0xf041e7811503d6 0x254c005843b092a 0xa16089873500aa 0x4540e687630261)))) (q (q (q (w 0x36c0db43038e36 0x214425d82c50d66 0x37c0a5869b06f6 0x1b6435f82850d16) (w 0x3fc2ed80c90b3e 0x36e01b811300aa 0x36c3a883030d35 0xa6a06dc11300aa)) (q (w 0x242b780e10286 0x34c22981288297 0x21440198495092e 0x52c06d800706f6) (w 0x85a069c11300aa 0x125c21d887f0c1e 0x52c06d86d90066 0x34c34d811300aa))) (q (q (w 0x1acc37a829c8067 0x1a6c0198369137a 0x36c02486e101a6 0x1b640d5814b000e) (w 0xa8a019c11300aa 0x2a343c6871b0dd6 0x44c02a80330d5a 0x2ce406f82668067)) (q (w 0x1ab401b86bf0d16 0x2c191849481a7 0x1ab406d804901a6 0x1d443b680e10306) (w 0x44c02a80330286 0x18fc207815e8067 0x7c433a81ef0aa2 0x1f2c24c877b0de6)))))) (q (q (q (q (q (w 0x6622c84970032 0xcc3e58499134d 0x1a2c0e585ab0c2e 0xcc01b86bf0032) (w 0x16ac30b89a68033 0x126400c80d902c2 0x1a6c0c187cb0482 0x50c01980050006)) (q (w 0x1bac08440198356 0x40402ac68b039e 0xa92069c03301b2 0x1b64267800b10fa) (w 0x1a2c06f805481b7 0x5c436c80d301b6 0x50c01b86bf0032 0x3243a081868033))) (q (q (w 0x34e00c86ad02f6 0x34c304800b05c5 0xcc00c86ad02f6 0x7ac37e80448033) (w 0x10ec021811506f6 0x1ccc1d5800b0926 0x58c3c681010d5a 0x7ca005c0330032)) (q (w 0x1545808851058a 0x1a2c36c833901be 0xbb2022c0370d7e 0x2a340868b590216) (w 0x6437580450d5a 0x682005c00b0066 0x18842ae85db058a 0xce405784ed0ac6)))) (q (q (q (w 0x132434586ad02fa 0x126406c8101021a 0x11643e587df0986 0x1afc01980190016) (w 0x11fc0f9400b806e 0x1c01a4019815a 0xd609489d68067 0x205a022c0251001)) (q (w 0x940114055806e 0x2b60e886ac8047 0x43a057c6930d65 0x50c17b40d38d82) (w 0x37e08b831681b7 0x19d2070c60b0191 0x13fc3ec40ad815a 0x239c27381e88213))) (q (q (w 0x322085c1af035a 0x14e2086c3b3150a 0x9e2089c68b1676 0x17fc217842707fe) (w 0x12a409841158192 0x12a42d941178b66 0x167c09088ef034e 0x8140da41298192)) (q (w 0x27bc38d82a28297 0xf54147800882bf 0x27ec2758a4d02c3 0x27ec0b087d48307) (w 0x584256818282c3 0x7540ec81c902be 0x57e0ce861702fa 0x194c3258a69098d))))) (q (q (q (q (w 0x60e3b9845902ce 0x60c54a828f0c0d 0x5f40af81c90ee6 0x1afc256831a82bf) (w 0x1e0a0afc15f006e 0x1a2a0bec037069a 0x6f40dc415f82be 0x91c12686548307)) (q (w 0x67c17d8766830f 0x22da0d3c38100b6 0x2ccc1a741cb89fe 0xcc00441d5852a) (w 0x19dc27541d98202 0x101c463819d0c2e 0x126425886f3085a 0x4fc3bc8199029a))) (q (q (w 0x1bb40ec8137032a 0xb042fe802f0696 0xeaa0a6c1c902be 0x28c05480650792) (w 0x614068812f0246 0x4cc17140658742 0x48e03180090352 0x6660d2806303f5)) (q (w 0x7ea0f8c14d1259 0x7c41d08349029a 0x48a123c15f0392 0xac0b188cb115e) (w 0xf24055424d8012 0x6940cf88af025e 0x18c126803302de 0x7c41d0815f048e)))) (q (q (q (w 0x12c44e440ab8392 0x2ac07b80cd00e2 0x2ae0e4815f03e2 0xe2406181350925) (w 0x7ec031818b01ea 0x33600380f7019a 0x614249846f0069 0x4d437489a281eb)) (q (w 0x3d60c280f50de6 0xd403286d70331 0x3d406881330926 0x7641d08349019a) (w 0x57c1d08349019a 0x24b4055814d0392 0x6f44654035829a 0x207c12e80090056))) (q (q (w 0x10c091406586f6 0x194004802b1196 0x9341bd822f067a 0x7ec031822f0b0e) (w 0xd419e837b0692 0xd60a681c902be 0x69a031c1011039 0x33c031800902da)) (q (w 0x5340e48b470692 0x7ea032c15f006a 0xafc0a68065051a 0x1fec0214065806a) (w 0x24bc0cf80c10616 0x4ec018809f00e2 0xc606780f70dda 0x10c17787fb0615)))))))) (q (q (q (q (q (q (q (w 0x4ec0cf81a902de 0xc4004803300b6 0xdc1a480cf00c6 0x7240af806503f6) (w 0x24b401a82bf029a 0x1ab40e6869b029a 0x3ec07b80088063 0xb40fd403583ee)) (q (w 0x2b2016c1011272 0x1dec02140318062 0x1174385405b8126 0xa3c2b8800900c7) (w 0x1ccc3c6873d009a 0x133c275406581fa 0x10d428c86170daa 0xe84158823d033a))) (q (q (w 0x24e40fd80d5032a 0x7c00e806d005a 0x293404786b30ef6 0x24171849900ca) (w 0x3f4399857100c6 0xb639e878d009a 0x58403387a70d99 0x185c2ff84eb0e36)) (q (w 0x293421b819d0192 0x19e3e485010a8a 0xd7438d82a50db1 0x14a428c806705ce) (w 0x126421d802d03ea 0xb8c391888100b6 0x7400f877b02c6 0x15c40318009011e)))) (q (q (q (w 0x1cf4026806d006e 0x194399878d0286 0x72401b86bf01fa 0xe8200ec15f0062) (w 0x4dc01a8307013a 0x13400480b500c6 0xc141d0402d8692 0x5401acb31026e)) (q (w 0xd24016828f011e 0x1e340e4873d003a 0x760af803101fa 0x74a016c3490069) (w 0xb406a8137065e 0x6f424c84af02ce 0xa3c047801505c6 0x1e3439e80fd000a))) (q (q (w 0x1340308008805b 0x74016878d0e7a 0x760af81c90062 0x1182018c1df00dd) (w 0xd600e81c908da 0x2202dc143062d 0x774179404d809a 0x12a431c40618472)) (q (w 0xc5414c85810956 0x12840984063846e 0x19e03f890a80cb 0x6da037c15504cd) (w 0x11243594071859e 0x27612b86b28127 0x6ea04fc3bb0d65 0x1e2435940ab82d6))))) (q (q (q (q (w 0x30609386b2816b 0x2c6092837f0161 0xf842cb84fd0761 0x1aa413586a6819b) (w 0x55c1a740cf8d4a 0x81c2e3858f00f2 0xb3c33781b7066e 0x1c206ac0ff0bb6)) (q (w 0x1ca411b407181de 0x20dc24640f58d86 0x4061d283be81ef 0x2aa091c6050905) (w 0xaac35941258942 0x9e420f84bc824f 0x1ad43fe8128825f 0x4a606487410586))) (q (q (w 0x167c0c884cf025d 0x1264144412f8192 0x2a8c1a282588267 0x133c5a086c715ea) (w 0x4d60ad81550586 0x36407780770da5 0x10bc26b84ee80ef 0x1c442ff8132829b)) (q (w 0x4ce07f80c90346 0x185c485814d093d 0x2ac0ce826700fe 0x1cbc08441558376) (w 0x42627f869908aa 0x1c32099c4330265 0x5343fe85f50952 0x25cc115801282bf)))) (q (q (q (w 0x57c2e585990af2 0xb3c2b28667084a 0x1e5c11080088027 0x58e075818e82c3) (w 0x199c2a0856300bd 0x19c133405f8496 0x3942cb40678376 0x1b4a0b5c06701d6)) (q (w 0x1e40c8416d8082 0x18440ad812e82df 0x133c031412f8192 0x14ba031c19d0c9e) (w 0x1b720adc24b04ee 0x3b40084185829e 0x9ac1d980e70832 0x184430585ff0b3e))) (q (q (w 0x12943fc40118192 0x6bc03f807905aa 0x7436984bf021a 0x241c1f2888501cf) (w 0x43600e86d30766 0x6bc07680cd1335 0x17fc08682d507ce 0x29c31580c90c22)) (q (w 0x39c00e86d3088a 0x12840088423106a 0x67430b801d0da6 0x4606486110c16) (w 0x58a066c2d30db1 0x185c0af40e780fe 0x4d2033c19d00ce 0x3b60ce82670c2e)))))) (q (q (q (q (q (w 0x1f64308841f0e55 0x3240dd8315099e 0x13fc0dc86c30446 0xdc03386c301da) (w 0x5ac485816e80cf 0x167c0ce861702be 0x43607580ed8192 0x4a4361413580ce)) (q (w 0x19e01b8067026a 0x3bc0aa87290155 0x1ad2033c0670da6 0x19c055c6b9025e) (w 0x3c06a4067806e 0x99c31b81b702a6 0x1764064859f0376 0x434007c2cf014e))) (q (q (w 0x45a033c0670a0e 0x4a4037858b0746 0x1ff416180e70242 0x185c2cf80670d86) (w 0x19e01b819d0192 0x19e03380370155 0x16442e6801304a9 0x2c5c0c88271007e)) (q (w 0x185c07580e506b2 0x167c575864f0c8a 0x4e05385d90192 0x179c21885670b65) (w 0x10ec1d685550852 0x3242ff8493092a 0x2afa01fc0a70c82 0x68c09884311216)))) (q (q (q (w 0x6c408a803f0932 0x3ac06c85070026 0x9d41594013859e 0x1ebc18c839303fe) (w 0x17e42ea821f07d6 0x45448585e702ae 0x174c009808105ee 0x141c16780ff0266)) (q (w 0x3ac07280ef096e 0x19c07786d30d92 0x3e283800e8027 0x6dc168859702bd) (w 0x19b415e82ad03fa 0x1e4039807f0d66 0x1a4c30b85d900da 0x3c0ce80a70376))) (q (q (w 0x5845a1400f8026 0x138c24c81310992 0x36422c8497077a 0x1b4c007806700ee) (w 0xcc4ec401381de 0xdc22c87df0142 0xcc09286d28067 0x99c0a181490d36)) (q (w 0x2bc36480670356 0x3e0cd8013001e 0x93c16b859713f1 0xce25986f08027) (w 0x159419c828104a1 0xe4c370403f8d0a 0x174c0c3814080cf 0x8c41d0406f81fe))))) (q (q (q (q (w 0x154a03bc2b10526 0xe4c03784f905ea 0x7fc485862700ee 0x168419780710406) (w 0x54c2ec86410ba6 0x29c07f81f3035a 0x141c0d582cf03aa 0xdc35f80ef0392)) (q (w 0x1b24007801d0da6 0x294427a853e80df 0x1c40fe825b0572 0x176432085a1065e) (w 0xb3c05380ff03e6 0xdc35f80ef0392 0x3c364801d0da6 0x1a02037c06f0d66))) (q (q (w 0x126c2d94071865e 0x10ec1d789a107c6 0xf7c30184c7089e 0x80c00985e71216) (w 0x6b40ab81530632 0x182c37080ef0286 0x1b4c07f85d30192 0x3bc18b84b7003a)) (q (w 0x7436980c90b3e 0x1afc359806f0a0e 0xc5a009c037001e 0x167c0098079880a) (w 0xdc35f80ef0192 0x1acc007801d0da6 0x6dc1a8815c8027 0xfb41d5889303fa)))) (q (q (q (w 0x3bc0a181ad12ee 0x3fc2e980a70bb2 0x3bc18b801d0da6 0x3242cf84ff0d66) (w 0x42435f801d0da6 0xdc0378013001e 0x3242cf80788027 0x1b4c01b86bf01de)) (q (w 0x4c359800f003a 0x10ec14389a08027 0x1b4c35f876b0fb2 0x7f412d4079803a) (w 0x17640f981b7065e 0x1fe07f85a1014e 0xc3c4d0849b0fa1 0xf7c1f184c70876))) (q (q (w 0x182c07783510a62 0x50c10b86330192 0x2b2050c15302ae 0x13d405040ab857a) (w 0x32430586e100f2 0x1e635f801d0da6 0xd54050c32f1595 0xaac0fe82450366)) (q (w 0x7241a7806d055a 0x168405385d901de 0x1afc00e86d301fe 0x1e403f40af806e) (w 0x2ac05781c901de 0xdc35f801d0da6 0x3c00981ab00de 0x6ac05580af080a))))))) (q (q (w 0x28b203cc013001e 0x2fc05c89a10276 0xb1419787770876 0x182c2ec81b70366) (w 0x240fe80c9014e 0x40c01987890f26 0x724009807909fe 0x1b4c01b86bf01de)) (w 0x1b24037800f003a 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,522480784801194034),(5,14429937778),(7,15503671327),(8,463920791613071386),(12,7748145969697802084374),(14,1761313),(16,1058448728514551943),(17,8523238031402942586995),(18,118210050777247),(20,7932820615057198104710),(22,7932820615056929644659),(24,118208171581585),(25,1058472920589451378),(26,65894242384129611611045921),(27,183),(29,14698111123),(30,7895909108662105989152),(31,65892065497159136855908374),(32,5839126560),(33,121510666362994),(34,981902928012107911),(35,65893172468450491483480111),(36,1058472918575571058),(38,85221950218374),(41,11437445244293988343833),(42,963873136339837067),(44,8634062599486725767282),(45,1288114708733485078),(46,842274297200484497),(47,114861309107802550328320045),(48,87421711753361),(49,63778788696096),(50,6174728224),(51,11142887295272188502030),(52,995410979054829682),(53,435806883542358030672054009992),(56,11437814539463432749087),(58,9664061455),(59,777481961162144929034837286951),(61,463903200903553035),(62,1058470170803470504),(66,1302675),(68,8486470633048497086607),(70,8671005642625087955083),(73,12550774830),(74,1040455772965273766),(75,842274296999182481),(76,842260551761551505),(78,102815948431406),(79,1058448728111824942),(80,96767761162297),(82,71032915280023898566049906),(83,420),(86,10604380193),(88,6899870505871676227698),(89,788217356233130129),(90,127008760717358),(96,1058448727105191982),(99,1794195),(100,428),(101,1504330924509757454),(102,8634058090381821861914),(103,69521278372114504304230430),(105,8338914727844826472562),(107,128650578813027),(109,85215305531423),(110,995413729242972310),(111,25840603840534),(112,343),(118,265742616732360710),(122,981902378993664032),(123,57494912166266087438690674832132268058),(125,455612715245090992391564951686),(127,432),(128,117661503119494),(130,1360113478899384334),(133,103367400738063144695619599),(135,8338914727845095194738),(136,1035927980456927274),(137,1540357526599163959),(141,8117414155484147122321),(142,8670987616130876784779),(143,931034281223542641159832018966),(145,124830077197226368188473426),(146,47830903545878),(147,96768432914478),(149,14698045554),(150,8671010164365583343730),(152,6174736416),(160,1360113478899417102),(162,123623216840921568749264910),(163,1058466323049701515),(165,11437445227251558137903),(166,23622950944),(167,188023401275414),(168,114860719424477891580616733),(172,1245299),(173,13355924648405873598509),(174,1360112928808026126),(175,27383300128),(181,15089702394911145582602),(182,14361952288),(190,95118293139601),(192,10201301024),(193,8671010166018608849031),(194,188031924101142),(196,968361341327909006),(199,1288047087694561294),(200,1288047087694594062),(201,4243165501108223623194),(203,409845160357371918),(205,54),(206,413),(208,1396146674501828630),(209,5906235424),(217,1396146674501730326),(218,1396146674501828646),(219,1396146124410372118),(220,1058472920454586482),(221,17594266599438),(222,981902925864427635),(223,986399381686542483),(229,71032952232041246404968562),(233,7718240312),(238,87421711753363),(244,517964540790104090),(249,30790016974870),(256,1612345298024587305),(260,963870386419859479),(261,70730241085226080816947315),(264,193528676941856),(265,47832447205401),(267,416),(268,119852673269789),(270,6936818041062914310258),(272,1053963273782313099),(274,1035927981531652239),(275,747764146627700804244639965211),(276,424),(281,842274846889312426),(283,6107627552),(284,87421443252359),(285,10603470877),(287,127008761127078),(288,10604478497),(292,32340684347767820887670790),(297,1630361895557357579),(306,91269197053998),(307,17594266632214),(308,6862972516324592582815),(309,517970588104065111),(311,206722548260920),(313,1414190210337841178),(316,6174670880),(321,7718273084),(323,1753177),(325,26391433527334),(327,968361891486376071),(331,968370137823649937),(335,716152614832693382),(336,842266599142604915),(337,85772108267608),(340,6174728272),(346,11142887365091109683214),(347,990912325216264306),(355,1414162722278776874),(357,1058466873409265803),(358,17833685210871661313736710),(362,56630755123222),(363,58830449360938),(365,102816485367922),(366,5368971293),(367,2951812335760220307470),(368,8080367507011749019670),(370,102816350888050),(372,63779392602162),(373,819754100241612915),(376,6107619408),(380,3813556026193075980536481566605326),(382,1017933926738862194),(383,102816753819818),(384,7969808679346279465096),(388,1103506163989913714),(390,981868287489605656),(394,6107562016),(395,1288055334031802390),(396,11142315338119445266446),(397,63227824627737),(398,58829979230234),(400,62678270173213),(403,463901001343385614),(408,8080619744874295721998),(415,842269898684211353),(419,8633859946850014077069),(422,101717040799896),(423,247715023680618510),(438,1044962121572802695),(441,193519415459869),(450,1666460520423514162),(451,1040455773166362759),(455,71031291804385585078034547),(482,544750443698991235197847158899),(486,128108541436054),(489,15638077608),(493,1908873),(500,986384536400289931),(509,128657491845263),(512,6936818046562150465651),(520,8080637777418975797363),(547,102815746990234),(554,120410819158130),(556,120410953375858),(559,120410684416114),(561,70730241085215083955568755),(562,981901281160478835),(565,8633923006042299809964),(568,124257364500594),(572,856725237389422654143160631322),(577,103371643899066700337438802),(613,1017933926738837618),(639,129208120270962),(641,15436898419),(642,15705333875),(646,968370137890807943),(647,32989308600346),(649,8523382168580378509426),(654,100065759387671),(666,8486322015906839584791),(671,203417369460786),(678,8080637785666051260531),(679,896373164769245056595105497114),(683,124808731189362),(684,134155586912370),(685,134155586650226),(687,1058470169796796570),(692,1053962721878499375),(695,842271545871089778),(702,65893393987035604224016527),(713,213308745809960),(717,846779545021571226),(718,3481903),(719,3514655),(720,3547451),(722,788217356300238993),(724,1396146124410445865),(725,3383583),(733,218256548134952),(734,10469253151),(735,3187043),(736,120409074057373),(737,788217906391629963),(738,3219811),(744,1035914785915191329),(745,3547439),(748,3449143),(749,3547447),(753,1040427732532715665),(759,3732409073848838952774638649884808),(760,3099395317538511470598),(765,3383631),(766,103365435662481),(767,3514703),(768,3187027),(773,3514711),(775,3416411),(776,3514715),(780,120409073991837),(782,842266599142613106),(783,8080394567646606147729),(785,7896026202252887867535),(786,986376289995923601),(788,103371644061172647422779414),(789,3449191),(790,3481959),(793,3416427),(794,3481963),(797,91277847448039477437923375),(800,3449203),(801,8633918497494601515146),(804,792729752423358603),(805,986376289995956359),(811,1040455773166231687),(818,124259646742642),(819,1711431637256331309),(828,986376289995858059),(829,111833681743350910123655184),(833,235850613473294),(844,1017933926604423282),(846,1058470171877408940),(855,8043600154838469697559),(862,1040455770481967273),(864,1017931725836279922),(871,12987543773460409483296),(872,1504258906229186574),(881,792729753027223687),(885,1245273),(899,103371643899063401802555474),(903,1040427732599824519),(904,3547423),(905,1058448728514674830),(907,481918149437284378),(909,14631010397),(911,124259042738290),(912,87971601735822),(915,10551929453568162258958),(918,1058472920253874290),(919,1058472916428152946),(922,102816485163122),(926,968361891486441614),(928,3514721),(930,71031291772857637833588850),(931,102816485294194),(932,1017931727379685490),(936,102814874558598),(937,3099395317540793450536),(939,3449175),(941,111061144649821),(946,842261101920067731),(948,986391133402873998),(949,124259511984242),(950,102815008776326),(951,842269348257251467),(952,1062978718233223343),(953,986406526632845459),(955,1058472920119394418),(957,986406525491798130),(958,116560246309013),(960,842269899086766219),(963,127008760848519),(965,111061144592477),(966,118208171557017),(968,118208171548699),(969,8671010163816297185394),(974,13208332681419566800943),(976,208914994790429),(977,129207784136843),(980,1053962720066658451),(983,481918149437308975),(984,8043748792322502017159),(985,6899902032168378056819),(987,118208171581587),(990,96217938944145),(991,6899902034917492613235),(993,846779544618819698),(995,79172689879056),(996,124256894992498),(997,986407080079450226),(998,102815948423322),(999,1099002568590942322),(1001,958579),(1005,986406527370879090),(1011,8338910223695174844530),(1012,1058472919582457970),(1014,990912327095312498),(1017,8670956114024571551858),(1018,6936818044912748806259),(1019,1058473471284396146),(1022,23622918176),(1023,64684246675877798286196767),(1026,190221619118106),(1029,981870486713802783),(1030,986376289995956366),(1033,1585388575071010848),(1036,188030649950359),(1039,6936818041613542752371),(1050,1540287703315832914),(1051,10551929453568162258970),(1060,986403780672577675),(1064,102816283861146),(1065,102816283877533),(1066,788223404620783751),(1067,87971601760395),(1081,1540278906819895321),(1084,990912328102273183),(1088,118211594018951),(1094,1040449725516685447),(1097,127008761258150),(1104,1058449279075721355),(1107,96768768532615),(1108,129205167038618),(1111,121510733349021),(1115,8560329705972183711912),(1128,8670987639222433071242),(1130,208914927550524),(1136,193519885615136),(1140,124807925784691),(1145,116009685147786),(1146,68613440138143526198296711),(1148,648596970684858415),(1150,1058448728716075162),(1152,96218408689806),(1154,1711427238203187229),(1155,1558304301117038618),(1158,1824007878944710662),(1160,102816485294234),(1170,1630361895557619754),(1172,8670987648018593210506),(1177,1040428282691272873),(1179,103366643761299),(1180,12416549017),(1182,86871888756769),(1189,98416425255046),(1199,118208171532426),(1200,8523413684433464967302),(1202,968361891486351495),(1204,968376734960574611),(1212,1058470169796755610),(1213,127008760782983),(1221,963870386017198219),(1227,129207784546474),(1228,86871082655759),(1229,1504258906229702670),(1230,720663361822449710),(1235,193519952330781),(1237,12081045679),(1242,711653962940539014),(1246,842269349062525062),(1248,128104850071694),(1251,842260551761551502),(1253,1040455773099180166),(1255,15638143144),(1260,1053962723422060682),(1272,1585386925803569184),(1274,720663362090942603),(1275,65893947393870761792094364),(1281,8634062633022300250250),(1293,13355929156955920621615),(1295,752189109372567687),(1302,14362542169),(1303,115459191160925),(1305,972895727415115923),(1306,4381532844222440085561630317002896),(1316,1058449279075877039),(1318,1179729),(1321,788217906391654539),(1324,102816082641057),(1342,127005338452137),(1343,8080516174183870578843),(1349,986403777450991755),(1350,12550660253),(1354,85772108693537),(1357,103365905481785),(1360,87971601793159),(1372,792729753027199111),(1374,129207784399023),(1377,788217906391629969),(1380,1040455773099180175),(1397,3383355),(1402,193520221216800),(1403,1585352840405770272),(1404,12765664862997775114269),(1413,8043744286519219970071),(1415,981871590655615111),(1416,53198971783200660266270860),(1420,55616823422429918951276689),(1436,86871888822305),(1441,1278045),(1444,193524247789600),(1445,86871620321313),(1449,981868291314917409),(1452,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571129 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8141588a9b0365 0xb3c1c240138c76 0x55c0b5815e80df 0xdc35f8aeb0c2e) (w 0x1fe077812480f3 0x167c0c8800d01d9 0x1afc03c82670192 0xa1c16a400d806e)) (q (w 0x1afc36980ef0dba 0x3403cc037003a 0x3bc06f400d801e 0x143c05081b2801f) (w 0xaac156824503fa 0x1b22050c0a70bb2 0xcbc03b400d801a 0x1de07f85a103e6))) (q (q (w 0x282055c4c904f1 0x159403140a1857a 0x56c113827280c7 0x2e600686ac815f) (w 0x60413c82971499 0x1a6c52682dc81ab 0x24325828f01bf 0x293405540e78ee6)) (q (w 0x39c055c6790596 0x243258b4281db 0x1b4c57a80c70207 0x1d0405c80ab01da) (w 0x1e8c08e40ed8192 0xa6014871a8213 0x352086c08b1201 0x22022c0450052)))) (q (q (q (w 0x1e3439e80fd0112 0x9f41d0834d005a 0xfdc4cb826904f6 0x140c01b804511a2) (w 0x140c08480ed0172 0x9ac36e402d8172 0xb436984a10db2 0x21c57b402d81da)) (q (w 0x7140ba81670012 0x7f408f40458382 0x11406c81f3036e 0x176c32280e70da6) (w 0x3fc0ce860b0e82 0x1b2416780ab0192 0x1532016c02d0172 0x116003817907e6))) (q (q (w 0x41c24c8a330f19 0xa400481311692 0x1ec2044c0c90e82 0x133c5a440ed837a) (w 0xfe06c80fd007e 0x1d0401f88570111 0x1ab407686c90192 0x842076c02d001a)) (q (w 0x2bac30b41158942 0x3b436980f5022a 0xb3c29f402d805a 0x1a541b8819281db) (w 0x7043db81430e36 0x1b2207ac95f0012 0xb4053864100de 0x70c40c8a8a80df))))) (q (q (q (q (w 0x215c1f4817912c2 0x195c01b87730012 0xa448380f4822f 0xfc0e088570286) (w 0x343568657022e 0x1d04308860b0a0a 0x32403786c9059e 0x1d4a014c02d0dc2)) (q (w 0x1ff40a684d50cce 0x9bc19b83330fa6 0x1b2401486d315ea 0x191406487410dc2) (w 0xa6016819d0c9e 0x293406c80b30a39 0x3243058041030a 0x2426482b6805b))) (q (q (w 0x1b4c28680d50112 0xb601b808d005a 0x4ac004877b12c9 0x1ec2f8403f8156) (w 0x10bc07480f108d2 0x61436e88350d92 0x182c250804115ea 0x1be06487410ffa)) (q (w 0xc8452680310d35 0xfc36486d9062a 0xb4359806f0da6 0x712016c0b90052) (w 0x1dda018c78712f6 0x1e4c0e0894b11e6 0xc4004812d0e5e 0xa401684ff0212)))) (q (q (q (w 0x187c526402d8172 0x19e407e8812807f 0x39c28085130442 0x3243a0810f08b2) (w 0x1ee325800880df 0x10452686790205 0x1ea403786d315ea 0xdc06487410d5a)) (q (w 0xa6014802d001a 0xf9437587911009 0x45436986d9046e 0x32435686110e82) (w 0xb401486e1001a 0x2412014c0370d7e 0x2d0c13c402d89b2 0x2e40f38a4d03c2))) (q (q (w 0x14c34540298052 0x1be15e86b280a7 0x1aca044c2630d65 0x83435940ab8436) (w 0x23e04786b281ab 0x1aca073c2a70d65 0xa4413640e9855a 0x3d615786b281e3)) (q (w 0x1aca07ec2610d65 0x22c35941038572 0x43e10786b28117 0x22da08bc2bb0d65) (w 0x1dc4359411d8522 0x48647a86b2823f 0x2582092c29111a1 0x26ac35941298522)))))) (q (q (q (q (q (w 0x4b649986b28257 0x1aca097c8550d65 0x1c4c35941319252 0x4d645386b28267) (w 0x1aca09dc6490d65 0x2ae435941499382 0x55611986b282a7 0x1aca0abca7f0d65)) (q (w 0x1e04359415b94b2 0x58e2e186b282c3 0x1aca0b5c76f0d65 0xa44321416f843a) (w 0x5e61c386b282eb 0x1aca0c2c291068d 0x2b0c359418786da 0x64e148820a8317))) (q (q (w 0x1aca0cac8fd0d65 0xa4423541998abe 0x69e52486b2833f 0x1aca0d4c2910449) (w 0x1b8c35940b38166 0x6b635e86b28357 0x1aca0d7c7bd0d65 0x294c35941b18e8a)) (q (w 0x6f655e86b28367 0x1aca010c0210d65 0x26f435941d58b4a 0x77e2f186b283b3) (w 0x1aca046c08d0d65 0x9435941e18e1e 0x15602a86b2804b 0x1aca011c0230d65)))) (q (q (q (w 0x2c435941f18f7e 0x7d653e86b28163 0x1aca0e5c2910395 0xfa4359410d821a) (w 0x28605086b283ef 0xb52103c01d0da5 0x1b40e280d90942 0x82e10381c91336)) (q (w 0x14e07f85db00a5 0x22c106ca1f0011 0x44a086c1af021a 0x44e10380a70eae) (w 0x43601b808d0219 0x13d408480850011 0x434029879d0472 0x29c31580b90392))) (q (q (w 0x82a029c029040e 0x17fc05c8053149a 0x14e36e80290192 0xaa438d81dd0011) (w 0x71406c80a0810b 0x2860c5808b0286 0x72454a899d0011 0x1ea436480a100f6)) (q (w 0x72405c81f700a6 0xbc436c407b8052 0x832105ca4d021b 0x22c13281af0276) (w 0x72403d820b00de 0x1ee05c8029040e 0x36438b836b0025 0x1b40e181c50286))))) (q (q (q (q (w 0x3fc2ed85d3064e 0x1ec36486dd049e 0x72405c80530dc2 0xb143d740138052) (w 0xaa2029c36f00be 0x13ec50d857f0866 0x164c2dc85bf03b6 0x1ebc10985a90b76)) (q (w 0xb1c10b86330bb6 0x93c10380ff0b42 0x1ee251831a80bf 0x7240e086230385) (w 0xb3402f408b803a 0x72450d8253015e 0x18cc07f85a10ba6 0x2d4c275405f842e))) (q (q (w 0x13c3f440af945a 0x22022c3f3008a 0x20343258045018e 0xa8a022c01d0392) (w 0x2934154413b945a 0x136409d8625035f 0x740e480450d36 0x4c01486e1040e)) (q (w 0x14c16640458172 0x15341da81ff00ee 0x14421482b500ce 0x36401f803903ee) (w 0x1b40e0808b0012 0xdc40681670c96 0x67432786c9003a 0x85c31980ff0ba6)))) (q (q (q (w 0x14ac3d480c90bfe 0x81c05c80450392 0xfc15440398052 0xe434d84d916b2) (w 0x72405c852b0f52 0xe60228029040e 0xc8201fc0310011 0x16da022c6710f8e)) (q (w 0x3b40ed84f90b8a 0xfda029c20700f6 0xc409281290202 0x26c050805309fe) (w 0x740e4800d006e 0x14e05386410a0e 0xc3427a81dd007d 0x2ba01fc07b01da))) (q (q (w 0x13fc018800903ba 0x7240298a4d007e 0x1b2405c8013003a 0x19040ce86170dc2) (w 0xe40148207014e 0x3b427f4053831a 0x9140ae408b89ea 0x11429b80b30137)) (q (w 0x4ec2c2853d01e6 0x1b40eb8371005a 0x7f4390869b0e36 0x4244e5800900a6) (w 0x174c320808b0062 0x67407f80a70c9e 0x4c014801d0392 0x1b8401c86c90172))))))) (q (q (q (q (q (q (w 0x29340308158805b 0x2e400981c9007e 0xe405386410d92 0x6201fc029040e) (w 0x38c439843b0672 0x1d5c0308a2d0d16 0x6600e8207014e 0xaa2022c01d015d)) (q (w 0x13d438b8a1b0afe 0x2a84018899d0286 0x293402281dd0012 0x4c0e4803f0032) (w 0x67430b86c90172 0xe401682170c66 0x17a00cc029040e 0x1dc56482cf09ea))) (q (q (w 0xc640fe820303fe 0x27d406c806d00ce 0x63400c88570366 0x141c00e81c9001a) (w 0x14ac36480b90026 0xa401680ff0ba6 0x1a6c0a886d8801b 0x67432786c9001a)) (q (w 0x85c30780ff0b42 0x360cd8039005a 0x472009c1e31315 0x13fc1ed87f7046a) (w 0xa606b86dc8033 0xb636c80750195 0x18a2018c5410ea5 0x6f201cc0c90c16)))) (q (q (q (w 0x1fca01fc00d0a06 0x3540d8819507e6 0x7ec08180e702ae 0x3404480930e8e) (w 0xb141c2403f807e 0x29c32085c1008b 0x107c0a24053801a 0xa40af82dd05ae)) (q (w 0x67430b86bf0d5a 0x8ec02fc0ff0e22 0x91437080530d36 0x18630c800c80a7) (w 0xb243d084a90061 0x5343fe89a70402 0x1b7401483850fa6 0x67432786170d7e))) (q (q (w 0x29c32082290c5a 0x18434d823b0053 0xc601f80530dc2 0x32029c2d90019) (w 0xddc006406785b6 0x1de12f800c80eb 0x32044c0890019 0x5fc006408b8ade)) (q (w 0x2be0b8800c8143 0x32059c17b0019 0xd8400640b982ee 0x35e0b2800c8197) (w 0x32071c1730019 0x5a400640e786f6 0x4061b1800c81db 0x32084c3670019))))) (q (q (q (q (w 0xda4006411d86ca 0x27604e800c824b 0x3207ec0fd0019 0xb94006412986f2) (w 0x5361ad800c828b 0x320a8c25d0019 0x1d94006415786be 0x57e3b6800c82b3)) (q (w 0x320b2c8530019 0x22a400641679142 0x47e08f800c82d3 0x32090c1210019) (w 0x24dc00641718c3a 0x5de4bc800c82e7 0x320bdc8490019 0x166c006417f8542))) (q (q (w 0x6ce4e3800c8337 0x320e2c7c30019 0x4c400641db8f9a 0x4ce099800c8263) (w 0x320f1c9690019 0x51c006420185fe 0x80e4fb800c828f 0x320dfc1bf0019)) (q (w 0x56c006415582aa 0x82e3f6800c82b7 0x320b0c1610019 0x25c006405d80ba) (w 0x836208800c812f 0x3204cc0990019 0x5bc006416b82d6 0x83e3a8800c82df)))) (q (q (q (w 0x32108c33f0019 0x5d40064213951a 0x85e200800c82eb 0x3210dc7f50019) (w 0x6640064195832a 0x87643c800c8333 0x3210fc4470019 0x67c006422390a2)) (q (w 0x69e0d3800c833f 0x3204fc09f0019 0x24c00642258ad2 0x89e1c7800c8127) (w 0x32115c7b30019 0x1b04006422f8afa 0x8ce39a800c8463 0x3211ac7470019))) (q (q (w 0x6f400641b18362 0x8de2e0800c837b 0x32010c0210019 0x2444006423d88e2) (w 0x92e17c800c848f 0x320ecc1d90019 0xf14006424d903e 0x96012800c849f)) (q (w 0x3202ac0550019 0x7c400640238046 0x2c6058800c83e3 0x32128c7690019) (w 0x12400640c18182 0x2e005800c8093 0x238425081230c2d 0x45c0d5400d949a)))))) (q (q (q (q (q (w 0x34c3a480088247 0x199411040d388b2 0x1f3c22c80d30ae2 0xfc28080d385fa) (w 0x1fc35640318062 0x6ae41b86ac80ff 0x1fe369807f0d7d 0x128424140318062)) (q (w 0x3f44ec843b0443 0x94c057869a84a7 0xfc11d80e1040e 0x184120403f8062) (w 0xc601b8031007e 0x235201fc2210da5 0x193c1b580e70e36 0x19041c240e1833a))) (q (q (w 0x7b44f84221814e 0xb1408e41ed83d6 0x17c34d80e70442 0xe202fc503037a) (w 0x128422180cf1616 0x33e00e8207007e 0x32430586e100be 0xc41228503037a)) (q (w 0x94e10f869a80bf 0x33c28181bd0052 0x6f4064860b0dc2 0x17e018805f0a06) (w 0x27c400a89390485 0x4d40918153079a 0x4ac0fd80d5013a 0x67430b809d0466)))) (q (q (q (w 0x454369823103b2 0x67430b850100be 0x1a6a067c0310112 0x53a06ac1030422) (w 0x81c00e85d10412 0x8cc06a81fa826b 0x8ec09a80d5813a 0x17c064860b019e)) (q (w 0x4bc0b08008819f 0x1c6c0fd8279149a 0xc410f81db0256 0x17c067824702e2) (w 0x17c11d825280bf 0x20dc369405f819e 0x33e35686bf0016 0x1b84110854f0db1))) (q (q (w 0x324308805f0286 0x91401882290c6a 0x1e8c098412f8112 0x93403780cc8263) (w 0xa434d80e703da 0x1b84356819d0c2e 0x140c098812f0286 0x33a014c03100be)) (q (w 0x50c01480ff0e22 0x4436c402980be 0xa40a186dd0d5a 0x4da008c05f0062) (w 0x8604480210402 0x662008c0370021 0x77438340298166 0x185c0ea8af70942))))) (q (q (q (q (w 0x67421d80bf0eae 0x1b4c4ec8463014e 0x9401481f10166 0x118a018c0110a06) (w 0xa401881c90f52 0x9428180b303e2 0x45436940298022 0x94018c19d0c2e)) (q (w 0x336008802900bf 0x26740ac816b0011 0x1ec01c868b01b2 0x940e486d30d7e) (w 0x9406686d30942 0x302014c0110052 0xe604681b1011e 0x5ac03dc08f0011))) (q (q (w 0x128417080d904a2 0x1b4c34c871f08be 0x2cc01c8501004a 0x1ea046c0290022) (w 0x7240fb81c30f52 0x440598039011a 0x4402f80398052 0x29340428a9480bf)) (q (w 0x58c047808b02ca 0x94369818b0386 0x17c0e480390052 0x267409d40298022) (w 0x1c6c012815f00f7 0x72401c802901ae 0x4601b801100be 0xa60448a0303b1)))) (q (q (q (w 0x8cc0fd812b02a5 0x63c0cb86ae8073 0x4ca02fc0c90b3e 0x7ea00ac015002e) (w 0x5e04e81d90246 0x43c081806d01d1 0x1ab435f81fb0e4e 0x1a6a042c09d00ea)) (q (w 0x762046c23b0446 0x141400880c1816a 0x382067c195019b 0x3f404286d30052) (w 0x3242cf811d0022 0xa604680cf000a 0x1d6c57a800b0da5 0x32416b874107be))) (q (q (w 0x1a6c37084f50476 0x65411982230f92 0xa609282450052 0x21606487410229) (w 0x1a6a046c0890199 0x82402f80dd0236 0x1b404881bb0bfa 0x1ab4087810301d2)) (q (w 0x14c05e89d903f6 0x23400280c5016e 0x53407e809d0112 0x5b2002c0110052) (w 0x5c52685571102 0x19c0a280b50072 0x27400880050116 0xe82002c02901fa)))))))) (q (q (q (q (q (q (q (w 0x7ec0878103047e 0x4405a81d900a6 0x2d2a00bc14d013a 0x2c404580d50246) (w 0x8ec34d80170a0a 0x3f404480050392 0x24c0fd40058052 0x440fa8247002f)) (q (w 0x13bc0f6871a8053 0x140144039949a 0x117c034820a800b 0x4401d80c080a7) (w 0x224002805f8a0a 0x124c24c821880d3 0x3b4046c0c30d36 0x440bc81d90176))) (q (q (w 0x1a40448505000a 0x1b4c07b84788123 0x167c30880690122 0x22400281430192) (w 0x17e044805e80d3 0x19c449c806f00b9 0x73c085869b0d0a 0x81c04e823b03a2)) (q (w 0x17c23c80ef069e 0x1afc064860b0c22 0x140a18069040e 0x5244e7405f8112) (w 0x1a63e5877b030e 0x3640c8806d004d 0x9e06482670b3e 0x4401d806903b1)))) (q (q (q (w 0x24601386ac80d3 0x2ac0c383bd07b6 0x5bc05d808c8163 0x50c03480b103b2) (w 0x17c008800502ae 0x2365a18af480d3 0x3243a086d3015e 0x1b4c042800500d2)) (q (w 0x2bc120406980d2 0x9944928670810b 0x2ac27a80730dc2 0x914076816f0fce) (w 0x18d400e801102ae 0x3bc1a7806d0452 0x50c04480cb040e 0x1404286bf0d5a))) (q (q (w 0x17e02f80690482 0x14050803b0011 0x3d400f809080d3 0x4403480ab002a) (w 0x1a602f80050286 0x4b408b89b5013d 0x24c03a81fa80e7 0x1402f8073010b)) (q (w 0x3ec10440918022 0x1ab413380d9092e 0xea4232806f02b6 0x4cc08f88e90a96) (w 0x8bc10181f905f6 0x86c0808173042e 0x83c0398091034e 0x4c402f81430022))))) (q (q (q (q (w 0x2039c00500d2 0xb1401386a70aca 0x60c36980e70202 0x2c3c00a80f5003e) (w 0x4403480730156 0x602f80050286 0xec05080b50011 0x428280050022)) (q (w 0xd2424c8a34803f 0xe452689f10346 0x3243a0806f0256 0x3d409381ad01b2) (w 0x3dc0c886d300da 0x140a1801104ce 0x167c00f850500be 0x9e00080c90c22))) (q (q (w 0xc740bc820f0d19 0x1aac35384790da6 0x7c0648611004e 0x50c00880010a0a) (w 0x540104001800a 0xbec5a5893d041e 0x2141d0810100de 0x7d404981fb02aa)) (q (w 0x17c00281c90022 0x2d410740158002 0x428282410022 0x5a000c005002a) (w 0x400881f5046a 0x84c000c03700be 0xfec3c582a8800b 0x23c52681d900b2)))) (q (q (q (w 0x77c087810301d2 0x22404e802303f6 0x9402a86d30022 0x1601480050002) (w 0x140fc80230465 0x1ea002c0010022 0x484012839f0e36 0x240f0808f016a)) (q (w 0x2cc06b80b901c6 0x60008011000a 0x2002c6830191 0x5da008c2450222) (w 0x2c6200ac0110a06 0x49200bc34b03de 0x540538641008a 0xccc0da40118022))) (q (q (w 0x243422540158592 0x148c31786310c02 0x15e41748467078e 0x7fc188831303a6) (w 0x3ac2b2819d0c8a 0xcdc1168578803f 0x54082815d0492 0x8141454015803e)) (q (w 0x8a42ce81408043 0x406d80108047 0x3bc0dd40258d5a 0x5fa014c6d3004f) (w 0x50c063801f0136 0x174c38880e50322 0x141c24080ff0376 0x7e01280290002)))))) (q (q (q (q (q (w 0x14ac00f80630db1 0x1ab400080810d5a 0x6940c28108803f 0x1b843e980148053) (w 0x141c0ce86450bb6 0x3ac07280ff0ba6 0x167c0c887270376 0x9404080010192)) (q (w 0x1afc356801f0002 0x6fc2a64015806e 0x22bc0fe88930a66 0x39c162824f036e) (w 0x724057823700c2 0x3bc2de86bf003a 0x81c07f85db0d7e 0x2be434d401f802a))) (q (q (w 0x172012c2071016 0x7cc33d82b1065e 0x88c12282c50046 0x20418b814304a6) (w 0x1904064859f01de 0x7440c68207014e 0x32430886bf004a 0x400a801f0047)) (q (w 0x960a88192803f 0x894057806108c6 0x5400f801d0b7a 0x400a80230002) (w 0x1afc0078206803f 0x7c00881430002 0x3e3568037002a 0x20c0e380130385)))) (q (q (q (w 0xbac0fc80f08023 0x71a009c1750456 0x447c8009020e 0x6ca00ac00f044e) (w 0x7e003809911f2 0x8e00782270011 0xe63698a2d008d 0x116112820d08c5)) (q (w 0x78a023c04f0455 0x8c007801503ce 0x28bc1414015806e 0x28bc0c0405586d6) (w 0x84c0f381c1017e 0x1b4c0078213007a 0x4011801f002a 0x9e200ac037001e))) (q (q (w 0x13240f3803d949a 0x15c027821d0386 0x13e007817f0012 0x15e0f3829f0385) (w 0x15c064874113e1 0x13e007878d009e 0x15e526871b04f1 0x78c0e381e711f1)) (q (w 0x40278007020e 0x940044007801e 0x1c018800102fe 0x89401c4025802a) (w 0x540038025003e 0x1e01b800f0002 0x560f380870385 0x1c00a821301bd))))) (q (q (q (q (w 0x3c0af8007801e 0x7e0f3828e802b 0x1c05980d700ad 0x7e0078015003e) (w 0x1c6c01c82390079 0x2cc06b8015003e 0xdc0078001000e 0x66c05f8054800f)) (q (w 0x6c01b80230426 0x72400781c10386 0xdc01c4015800e 0x4a011c01d003f) (w 0x11401180f3008e 0x7401b8001002a 0x72400781c10386 0x75c3384013800e))) (q (q (w 0x8e410381e90d2a 0x1c6c0a1801f02be 0x400e80b301ae 0x1e003800f0026) (w 0x43ff800f8016 0x76a009c6ad006e 0x185c046401582a2 0x1b4c0098213033a)) (q (w 0x85404a4013801e 0x1fcc0fd869907da 0x13fc11b80af00ce 0xea4052401f800e) (w 0x8f4004801f0d3a 0x4c00e800709fe 0x1afc08980e702ce 0x2ce45a5817d006e)))) (q (q (q (w 0xcbc0f9401f8026 0x19c0fd82c100ba 0x400f819f058a 0x7410486bf000e) (w 0x2d2c0be80e7006e 0x2d6200fc0131672 0x4e009801f0426 0x132c0dc81470115)) (q (w 0x7e00384ff08b2 0x13fc0dc82310011 0xf4c0544023800e 0x4fc1a5839b0396) (w 0x1c00c801303de 0xb7a012c0370002 0x1f40b483df0286 0x4fc180834b1272))) (q (q (w 0xdc00c86ad0026 0x1e1c4bd80251332 0xe6000800709fe 0x156c2ac84550ef9) (w 0x7ac1ce813d0612 0x18201ec013000e 0xe449c893d00ee 0x94526803d027e)) (q (w 0xcc00c878712f6 0x12400f876b0012 0xdc009800109fe 0xe5c588401f800e) (w 0x76c028804b03f6 0x1f6c0bd82330212 0x116444680090142 0x7bc0008225000e))))))) (q (q (q (q (q (w 0x8cc0fd40398026 0x17ba01ec0070142 0x17f4017801701ce 0x8cc00a803d1272) (w 0x1c08c80090142 0x5e00981ef006e 0x155c13f897b0145 0x1c0ba89d903b6)) (q (w 0xac00181ef0002 0x1aa017c2bf0026 0x3c44bd82c100c2 0x2764017855703f6) (w 0x1c000823302ea 0x4c015800303de 0x3fc38881aa805f 0x5c01781430d7e))) (q (q (w 0x89401b80390da6 0x2bc120801f0002 0x41128017005e 0x12017c01f0072) (w 0x2234004817b07be 0x7c112801308b2 0xbc52680011332 0x29340204005800e)) (q (w 0x14056801f8da6 0x14c0e24005805e 0x149a017c007028a 0x6c121813f07ae) (w 0xdc00980010352 0x6c02e806a8037 0xac49c81fb0582 0xe00981ef0006)))) (q (q (q (w 0x6e001802f002d 0xae00381690466 0xbe01b800f00fd 0x176c01cc14b0a69) (w 0x40416280ff03e6 0x4a404b8077065e 0x1afc00981ef0002 0x734354403d806e)) (q (w 0xe8412282b10042 0x24e40018075046a 0xec01e869b002e 0x4003802b015e) (w 0x1b4c002801303de 0xdc01786bf001e 0x276421d803e8043 0x34c064860b002a))) (q (q (w 0x1401080070a02 0x34c119801b006e 0x8400380050a02 0xe40d04015806e) (w 0x25c3e4832f058a 0x7bc003800103f2 0x8d200dc0370026 0x5c00d800301e2)) (q (w 0x3fc2ed80150142 0x1b4c00082250d7e 0x1c002850101a6 0x1a6a001c0370042) (w 0x562d5861706e6 0x266400a87270d59 0x2bc21d8330802b 0x29344cc8015001a))))) (q (q (q (q (w 0x1401b80010006 0xdc00786d30d7e 0x1aa2001c003015a 0x17ec393866b0da2) (w 0x1631086170e22 0xcc3c3897b0049 0x12411e80230012 0x1ab2006c00709fe)) (q (w 0x36006802f00f2 0x44cc80270d7d 0x8c36986ad001a 0x5601b80070092) (w 0xd409c80d10e59 0x1e1c00a81c9127a 0x8f401180090066 0x427f80490032))) (q (q (w 0xc01b8013000e 0x92c3674015801a 0x3c36980ef000a 0x1ab435f805701ce) (w 0x293400089990006 0x1601b8015001a 0x2934002810d040d 0x1b4a002c00d0006)) (q (w 0xc38d800f00ca 0x7bc0148000801b 0x10c06d80e70026 0x1ab401880070002) (w 0x360068003000a 0x1c404b400f8482 0x8cc08e81fb058a 0x4c2fe81ef000e)))) (q (q (q (w 0x1afc10380ef00b6 0x3fc2ed80c90b3e 0x39c0008037001a 0x7a006c6ad001e) (w 0xb2003c0070016 0x3242ff800d149a 0x600180050002 0x70407c81590011)) (q (w 0xe00981e50166 0x5640c4804d0f19 0x16009823903ca 0x2600480b90021) (w 0x56401b8239000a 0x1c000801303ca 0x1a6c0eb8674800b 0x79410980030cf2))) (q (w 0xe00280130002 0x56401b82390011 0x6bc00e801303ca 0x1410380030e36) (w 0x10426 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h39 h55 h56 h59 h61 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2571129 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z926,(R u34 Z1916 34),Z3697⟩,⟨(R u39 Z320 39),(R u82 Z1109 82),Z2170,Z3924⟩,⟨Z547,(R u82 Z1328 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z547⟩,⟨Z665,(R u96 Z1538 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z665⟩⟩,⟨⟨(R u65 Z128 65),(R Z966 u81 81),(R u39 Z1965 39),Z3764⟩,⟨Z398,Z1161,(R u60 (R u48 Z2229 48) 60),Z3964⟩,⟨Z593,Z1375,(R u60 Z2656 60),Z593⟩,⟨Z719,(R u96 (R Z1653 u95 95) 96),Z3339,Z719⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1012 82),Z2070,Z3837⟩,⟨(R u65 Z449 65),(R u96 Z1225 96),(R (R Z2323 u111 111) u125 125),Z4054⟩,⟨Z617,Z1423,(R u62 Z2762 62),Z617⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1795 u97 97) u103 103),Z3495,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z282,Z1063,(R Z2112 u97 97),Z3884⟩,⟨Z519,Z1274,(R (R Z2378 u112 112) u126 126),(R (R Z4158 u56 56) u120 120)⟩,⟨Z645,Z1490,(R (R Z2964 u123 123) u125 125),Z645⟩,⟨(R u96 Z806 96),(R u39 Z1854 39),Z3586,(R u96 Z806 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z941 u17 17),(R u98 Z1936 98),Z3719⟩,⟨Z332,(R u82 Z1119 82),(R (R Z2196 u47 47) u59 59),Z3935⟩,⟨Z554,(R u82 Z1334 82),(R (R Z2615 u55 55) u59 59),Z554⟩,⟨Z669,(R u63 Z1568 63),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z669⟩⟩,⟨⟨Z158,(R u18 Z972 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3784⟩,⟨Z404,(R Z1178 u119 119),(R u60 (R u48 Z2235 48) 60),Z3975⟩,⟨Z600,(R (R Z1390 u95 95) u123 123),(R (R (R Z2699 u114 114) u120 120) u124 124),Z600⟩,⟨Z723,(R u98 Z1739 98),Z3456,Z723⟩⟩,⟨⟨(R u65 Z226 65),Z1027,Z2083,Z3861⟩,⟨Z459,Z1239,Z2329,(R (R Z4061 u56 56) u120 120)⟩,⟨Z621,(R u96 Z1432 96),(R (R (R Z2801 u114 114) u120 120) u126 126),Z621⟩,⟨Z777,(R u98 Z1826 98),Z3505,Z777⟩⟩,⟨⟨(R Z296 u66 66),(R Z1070 u81 81),(R u34 Z2122 34),Z3896⟩,⟨Z528,(R Z1283 u81 81),(R u48 Z2450 48),Z528⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R u62 (R u60 Z2977 60) 62),Z650⟩,⟨Z814,(R u39 Z1868 39),Z3596,Z814⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z951,(R u98 Z1943 98),Z3739⟩,⟨(R Z348 u103 103),Z1129,(R (R Z2217 u111 111) u123 123),Z3945⟩,⟨Z558,Z1349,Z2623,Z558⟩,⟨Z695,(R u63 Z1573 63),Z3321,Z695⟩⟩,⟨⟨Z185,(R u82 Z997 82),(R u48 (R u39 Z2016 39) 48),Z3799⟩,⟨(R u1 Z424 1),Z1182,Z2258,Z4017⟩,⟨Z606,Z1397,(R (R Z2726 u55 55) u61 61),Z606⟩,⟨Z735,Z1754,Z3464,Z735⟩⟩,⟨⟨(R u65 Z233 65),Z1039,Z2091,Z3874⟩,⟨Z498,Z1251,(R u48 Z2333 48),Z4119⟩,⟨Z628,Z1464,(R (R Z2933 u59 59) u61 61),Z628⟩,⟨(R u48 Z786 48),(R u98 Z1836 98),Z3542,(R u48 Z786 48)⟩⟩,⟨⟨Z308,(R u18 Z1081 18),(R u98 Z2151 98),Z3908⟩,⟨Z532,Z1288,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z532⟩,⟨Z654,(R u62 Z1510 62),(R (R (R Z3017 u114 114) u124 124) u126 126),Z654⟩,⟨(R Z825 u112 112),Z1888,Z3632,(R Z825 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z961,(R u98 Z1950 98),Z3759⟩,⟨(R Z352 u103 103),(R Z1153 u55 55),Z2223,Z3956⟩,⟨Z564,(R Z1366 u59 59),(R (R Z2645 u119 119) u123 123),Z564⟩,⟨Z714,(R u128 (R u96 Z1648 96) 128),Z3328,Z714⟩⟩,⟨⟨Z194,(R u82 Z1007 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3816⟩,⟨(R u65 Z441 65),(R u96 Z1213 96),(R (R Z2297 u47 47) u61 61),Z4040⟩,⟨Z613,(R u60 Z1404 60),(R (R Z2750 u119 119) u125 125),Z613⟩,⟨(R Z750 u47 47),Z1780,Z3471,(R Z750 u47 47)⟩⟩,⟨⟨Z244,Z1052,Z2102,Z3880⟩,⟨Z512,Z1267,(R u62 (R u48 Z2345 48) 62),(R (R Z4129 u56 56) u120 120)⟩,⟨Z633,(R Z1473 u61 61),(R (R Z2959 u123 123) u125 125),Z633⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),Z3575,(R u48 Z795 48)⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1094 18),(R u98 Z2158 98),Z3918⟩,⟨Z543,(R u82 Z1319 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z543⟩,⟨Z659,(R u96 Z1528 96),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z659⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),Z3670,(R u82 Z910 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z934,(R u34 Z1917 34),Z3706⟩,⟨Z328,(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3929⟩,⟨Z548,(R u82 Z1329 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z548⟩,⟨Z666,(R u96 Z1540 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z666⟩⟩,⟨⟨(R u65 Z129 65),(R Z967 u81 81),(R u39 Z1971 39),Z3765⟩,⟨Z400,Z1167,(R u48 Z2230 48),Z3965⟩,⟨Z594,Z1381,(R (R Z2670 u50 50) u56 56),Z594⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,Z720⟩⟩,⟨⟨(R u1 Z211 1),Z1021,Z2076,Z3854⟩,⟨(R u65 Z450 65),(R Z1231 u120 120),(R (R Z2325 u111 111) u125 125),Z4055⟩,⟨Z618,(R u96 Z1425 96),(R (R Z2776 u50 50) u56 56),Z618⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1810 34),Z3496,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z287,Z1064,(R Z2114 u97 97),Z3885⟩,⟨Z522,Z1277,(R (R Z2379 u112 112) u126 126),Z4159⟩,⟨Z646,(R (R Z1495 u95 95) u125 125),Z2965,Z646⟩,⟨Z808,(R u39 Z1855 39),Z3589,Z808⟩⟩⟩,⟨⟨⟨Z88,Z948,(R u98 Z1937 98),Z3722⟩,⟨Z334,(R u82 Z1120 82),Z2200,(R (R Z3936 u56 56) u120 120)⟩,⟨Z555,Z1337,(R (R Z2616 u55 55) u59 59),Z555⟩,⟨Z670,(R u63 Z1569 63),Z3317,Z670⟩⟩,⟨⟨Z172,(R u18 Z974 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3787⟩,⟨Z405,(R (R Z1179 u95 95) u119 119),(R u60 (R u48 Z2240 48) 60),Z3976⟩,⟨Z601,(R (R Z1392 u95 95) u123 123),Z2700,Z601⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,Z724⟩⟩,⟨⟨(R u65 Z227 65),Z1032,(R Z2086 u33 33),Z3866⟩,⟨Z471,Z1242,(R u48 Z2330 48),Z4062⟩,⟨Z622,(R u96 Z1437 96),(R (R (R Z2805 u114 114) u120 120) u126 126),Z622⟩,⟨Z778,(R u98 Z1827 98),Z3506,Z778⟩⟩,⟨⟨(R Z298 u66 66),(R Z1071 u81 81),(R u34 Z2137 34),Z3897⟩,⟨Z529,(R Z1285 u81 81),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z529⟩,⟨Z651,Z1500,(R u62 (R u60 Z2978 60) 62),Z651⟩,⟨(R u96 Z815 96),(R Z1877 u33 33),Z3610,(R u96 Z815 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z952,(R u98 Z1944 98),Z3741⟩,⟨(R Z349 u103 103),Z1130,(R (R Z2219 u111 111) u123 123),Z3950⟩,⟨Z559,Z1355,Z2636,Z559⟩,⟨Z701,(R Z1574 u32 32),Z3323,Z701⟩⟩,⟨⟨Z187,(R u82 Z998 82),(R u48 (R u39 Z2020 39) 48),Z3803⟩,⟨(R u65 Z434 65),(R (R Z1208 u32 32) u56 56),(R (R Z2270 u112 112) u124 124),(R (R Z4030 u56 56) u120 120)⟩,⟨Z607,(R u60 Z1398 60),Z2745,Z607⟩,⟨(R Z747 u47 47),(R u39 Z1763 39),Z3465,(R Z747 u47 47)⟩⟩,⟨⟨(R u65 Z237 65),Z1043,Z2093,Z3875⟩,⟨(R Z509 u66 66),Z1262,(R u62 Z2339 62),(R (R Z4120 u56 56) u120 120)⟩,⟨Z630,(R Z1469 u61 61),(R (R Z2934 u59 59) u61 61),Z630⟩,⟨Z788,(R u98 Z1837 98),Z3543,Z788⟩⟩,⟨⟨(R u39 Z309 39),(R u18 Z1083 18),(R u98 Z2152 98),Z3912⟩,⟨Z539,(R u18 Z1290 18),(R (R u48 Z2461 48) u64 64),Z539⟩,⟨Z656,(R u62 Z1519 62),(R u60 Z3086 60),Z656⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1898,Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z962,Z1955,Z3760⟩,⟨Z353,(R Z1154 u55 55),(R u48 Z2224 48),(R (R Z3957 u56 56) u120 120)⟩,⟨Z565,(R Z1367 u59 59),(R (R Z2646 u119 119) u123 123),Z565⟩,⟨Z715,(R u128 (R u96 Z1650 96) 128),Z3333,Z715⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1008 82),Z2064,Z3823⟩,⟨(R u65 Z443 65),Z1214,(R (R Z2299 u47 47) u61 61),Z4044⟩,⟨Z614,(R u60 Z1410 60),(R (R Z2752 u119 119) u125 125),Z614⟩,⟨Z751,Z1781,Z3488,Z751⟩⟩,⟨⟨Z275,Z1053,Z2103,Z3881⟩,⟨Z513,Z1268,Z2362,Z4153⟩,⟨Z634,Z1478,(R (R Z2960 u123 123) u125 125),Z634⟩,⟨(R Z798 u32 32),(R u98 Z1841 98),Z3579,(R Z798 u32 32)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1103 82),(R u98 Z2160 98),Z3919⟩,⟨Z544,(R u82 Z1322 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z544⟩,⟨Z660,(R u96 Z1529 96),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z660⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1904 u97 97) u103 103),Z3680,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z935,(R u34 Z1918 34),Z3716⟩,⟨Z329,(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3930⟩,⟨Z550,(R u82 Z1331 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z550⟩,⟨Z667,(R Z1551 u126 126),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z667⟩⟩,⟨⟨(R u65 Z130 65),(R Z969 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3767⟩,⟨Z401,(R Z1176 u95 95),(R u60 Z2231 60),Z3970⟩,⟨Z595,(R Z1388 u95 95),Z2683,Z595⟩,⟨Z721,(R u98 Z1735 98),Z3439,Z721⟩⟩,⟨⟨(R u65 Z221 65),Z1023,Z2077,Z3858⟩,⟨(R u65 Z452 65),Z1235,(R (R Z2326 u111 111) u125 125),Z4059⟩,⟨Z619,(R u96 Z1426 96),Z2789,Z619⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1811 34),Z3498,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z288,Z1065,(R Z2115 u97 97),Z3886⟩,⟨Z524,Z1280,(R (R Z2381 u112 112) u126 126),(R (R Z4162 u56 56) u120 120)⟩,⟨Z647,(R (R Z1496 u95 95) u125 125),(R u62 (R u60 Z2966 60) 62),Z647⟩,⟨(R u96 Z809 96),(R u39 Z1866 39),Z3591,(R u96 Z809 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z949,(R u98 Z1938 98),Z3733⟩,⟨Z340,(R u82 Z1121 82),Z2205,Z3940⟩,⟨Z556,Z1341,(R (R Z2619 u55 55) u59 59),Z556⟩,⟨Z671,(R u63 Z1571 63),Z3318,Z671⟩⟩,⟨⟨Z175,(R u18 Z983 18),Z2011,Z3789⟩,⟨Z406,(R (R Z1180 u95 95) u119 119),(R u60 (R u48 Z2242 48) 60),(R (R Z3977 u56 56) u120 120)⟩,⟨Z604,(R (R Z1393 u95 95) u123 123),Z2710,Z604⟩,⟨Z726,Z1746,Z3462,Z726⟩⟩,⟨⟨(R u65 Z231 65),Z1037,(R Z2088 u33 33),Z3868⟩,⟨Z486,Z1247,(R u48 Z2331 48),Z4114⟩,⟨Z625,(R Z1444 u124 124),Z2912,Z625⟩,⟨(R u48 Z781 48),(R u98 Z1828 98),Z3521,(R u48 Z781 48)⟩⟩,⟨⟨Z300,(R Z1072 u81 81),(R u98 Z2145 98),Z3902⟩,⟨Z530,(R Z1286 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z530⟩,⟨Z652,(R u62 Z1507 62),Z3001,Z652⟩,⟨(R u96 Z817 96),Z1886,Z3613,(R u96 Z817 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z953,(R u98 Z1948 98),Z3756⟩,⟨(R Z350 u103 103),Z1141,(R (R Z2221 u111 111) u123 123),Z3951⟩,⟨Z560,(R Z1363 u59 59),(R (R Z2641 u119 119) u123 123),Z560⟩,⟨Z703,(R u128 (R u96 Z1645 96) 128),Z3325,Z703⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z999 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3806⟩,⟨(R u65 Z437 65),(R u96 Z1210 96),(R (R Z2275 u112 112) u124 124),Z4034⟩,⟨Z611,Z1402,(R (R Z2747 u119 119) u125 125),Z611⟩,⟨(R Z748 u47 47),(R u39 Z1764 39),Z3467,(R Z748 u47 47)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1046 u17 17),Z2096,Z3876⟩,⟨(R Z510 u66 66),Z1264,(R u62 (R u48 Z2341 48) 62),Z4127⟩,⟨Z631,(R Z1470 u61 61),(R (R Z2935 u59 59) u61 61),Z631⟩,⟨(R u48 Z790 48),(R u98 Z1838 98),Z3545,(R u48 Z790 48)⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1087 18),(R u98 Z2154 98),(R (R Z3914 u56 56) u120 120)⟩,⟨Z541,(R u18 Z1303 18),Z2488,Z541⟩,⟨Z657,(R u62 Z1520 62),(R u60 Z3091 60),Z657⟩,⟨(R u82 Z906 82),(R (R Z1899 u97 97) u103 103),Z3641,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z963,(R u39 Z1959 39),Z3762⟩,⟨Z385,(R Z1155 u55 55),(R u60 Z2226 60),Z3958⟩,⟨Z588,Z1369,Z2647,Z588⟩,⟨Z716,(R u128 (R u96 Z1651 96) 128),Z3335,Z716⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1009 82),Z2065,Z3830⟩,⟨(R u65 Z446 65),(R u96 Z1216 96),(R (R Z2300 u47 47) u61 61),Z4045⟩,⟨Z615,(R Z1415 u32 32),Z2753,Z615⟩,⟨Z752,Z1792,Z3491,Z752⟩⟩,⟨⟨Z276,Z1057,Z2106,Z3882⟩,⟨Z517,Z1271,Z2364,(R (R Z4154 u56 56) u120 120)⟩,⟨Z638,Z1479,(R (R Z2961 u123 123) u125 125),Z638⟩,⟨Z804,Z1850,Z3581,Z804⟩⟩,⟨⟨Z317,(R u82 Z1107 82),(R u98 Z2161 98),Z3922⟩,⟨Z545,(R u82 Z1323 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z545⟩,⟨Z663,Z1532,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z663⟩,⟨Z917,(R u34 Z1906 34),Z3684,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z940 u17 17),(R u98 Z1932 98),Z3718⟩,⟨Z331,(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3934⟩,⟨Z551,(R u82 Z1332 82),Z2594,Z551⟩,⟨Z668,(R u63 Z1566 63),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z668⟩⟩,⟨⟨Z139,Z970,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3774⟩,⟨Z403,(R (R Z1177 u95 95) u119 119),(R u60 Z2233 60),Z3971⟩,⟨Z599,(R (R Z1389 u95 95) u123 123),(R (R (R Z2694 u114 114) u120 120) u124 124),Z599⟩,⟨Z722,(R u98 Z1736 98),Z3445,Z722⟩⟩,⟨⟨(R u65 Z225 65),Z1025,Z2080,Z3860⟩,⟨Z455,Z1236,(R (R Z2328 u111 111) u125 125),Z4060⟩,⟨Z620,Z1428,(R (R (R Z2800 u114 114) u120 120) u126 126),Z620⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),Z3500,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z293,Z1069,(R u34 Z2119 34),Z3895⟩,⟨Z525,(R Z1282 u81 81),(R u48 Z2448 48),Z525⟩,⟨Z648,(R (R Z1497 u95 95) u125 125),(R u60 Z2968 60),Z648⟩,⟨(R u96 Z811 96),(R u39 Z1867 39),Z3595,(R u96 Z811 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z950,(R u98 Z1942 98),Z3735⟩,⟨Z343,Z1126,Z2211,Z3943⟩,⟨Z557,Z1344,(R (R Z2620 u55 55) u59 59),Z557⟩,⟨Z694,(R u63 Z1572 63),Z3319,Z694⟩⟩,⟨⟨Z184,(R u18 Z985 18),(R u48 (R u39 Z2013 39) 48),Z3793⟩,⟨(R u1 Z408 1),(R (R Z1181 u95 95) u119 119),Z2253,Z3978⟩,⟨Z605,Z1394,(R (R Z2722 u55 55) u61 61),Z605⟩,⟨Z729,(R u39 Z1751 39),Z3463,Z729⟩⟩,⟨⟨(R u65 Z232 65),Z1038,(R Z2089 u33 33),Z3873⟩,⟨Z497,Z1248,(R u62 (R u48 Z2332 48) 62),Z4118⟩,⟨Z627,Z1447,Z2932,Z627⟩,⟨(R u48 Z784 48),(R u98 Z1829 98),Z3540,(R u48 Z784 48)⟩⟩,⟨⟨(R u39 Z307 39),Z1076,(R u98 Z2148 98),Z3907⟩,⟨Z531,(R Z1287 u81 81),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z531⟩,⟨Z653,(R u62 Z1509 62),(R (R (R Z3012 u114 114) u124 124) u126 126),Z653⟩,⟨(R u96 Z820 96),Z1887,Z3620,(R u96 Z820 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z960,(R u98 Z1949 98),Z3758⟩,⟨(R Z351 u103 103),(R Z1151 u55 55),(R (R Z2222 u111 111) u123 123),Z3955⟩,⟨Z562,(R Z1364 u59 59),(R (R Z2642 u119 119) u123 123),Z562⟩,⟨Z704,(R u128 (R u96 Z1647 96) 128),Z3327,Z704⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1000 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3813⟩,⟨(R u65 Z440 65),Z1211,Z2276,Z4039⟩,⟨Z612,(R u60 Z1403 60),(R (R Z2748 u119 119) u125 125),Z612⟩,⟨(R Z749 u47 47),(R Z1770 u33 33),Z3470,(R Z749 u47 47)⟩⟩,⟨⟨(R u65 Z239 65),Z1051,Z2100,Z3878⟩,⟨(R Z511 u66 66),Z1265,(R u62 (R u48 Z2343 48) 62),Z4128⟩,⟨Z632,(R Z1471 u61 61),Z2958,Z632⟩,⟨(R u48 Z792 48),(R u98 Z1839 98),Z3572,(R u48 Z792 48)⟩⟩,⟨⟨Z314,(R u18 Z1089 18),(R u98 Z2157 98),Z3915⟩,⟨Z542,(R u82 Z1316 82),Z2499,Z542⟩,⟨Z658,(R u96 Z1527 96),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z658⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u103 103),Z3644,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z964 u81 81),(R u39 Z1962 39),Z3763⟩,⟨Z391,Z1156,(R u48 Z2228 48),Z3963⟩,⟨Z590,Z1370,(R u60 Z2655 60),Z590⟩,⟨Z718,(R u128 (R u96 Z1652 96) 128),Z3337,Z718⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1011 82),Z2067,Z3835⟩,⟨(R u65 Z447 65),(R u96 Z1222 96),(R (R Z2302 u47 47) u61 61),(R (R Z4046 u56 56) u120 120)⟩,⟨Z616,(R u96 Z1421 96),(R u62 Z2761 62),Z616⟩,⟨(R Z771 u95 95),(R (R Z1794 u97 97) u103 103),Z3493,(R Z771 u95 95)⟩⟩,⟨⟨Z281,Z1058,Z2109,Z3883⟩,⟨Z518,Z1273,(R (R Z2376 u112 112) u126 126),Z4155⟩,⟨Z639,Z1481,(R Z2962 u123 123),Z639⟩,⟨Z805,Z1852,Z3585,Z805⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1108 82),(R u98 Z2163 98),Z3923⟩,⟨Z546,(R u82 Z1325 82),Z2525,Z546⟩,⟨Z664,Z1534,(R u62 Z3197 62),Z664⟩,⟨Z922,(R u34 Z1910 34),Z3686,Z922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
