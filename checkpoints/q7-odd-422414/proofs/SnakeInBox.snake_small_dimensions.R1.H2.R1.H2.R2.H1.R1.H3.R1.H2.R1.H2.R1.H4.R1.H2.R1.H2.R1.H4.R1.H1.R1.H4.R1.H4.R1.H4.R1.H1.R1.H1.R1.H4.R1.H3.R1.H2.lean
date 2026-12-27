import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 917568) (lf 155655) (lf 155655)) (lf 11745468587) (lf 14027391120) (lf 3440927)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 50033349713947) (lf 3539279)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 128108608643239) (lf 3539325)) (node (lf 53330676293649) (lf 5973352521) (lf 133605831098546) (lf 128653464518686))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 6241853525) (lf 3309867)) (node (lf 10182981059645553156114) (lf 3825639445) (lf 68725987057755) (lf 3408225)) (node (lf 51131384569883) (lf 68723570860085) (lf 1049465172316979368) (lf 9664593936)) (node (lf 10773348927599370633250) (lf 1663051) (lf 2007257) (lf 1015843))) (node (node (node (lf 1155085) (lf 917600) (lf 1155085) (lf 1155085)) (lf 1360112928808026126) (lf 5973401683) (lf 3473723)) (node (lf 100615985504407) (lf 3825655831) (lf 53332555800657) (lf 3359083)) (node (lf 18144022454287) (lf 1441187618913386528) (lf 62129722712141) (lf 10201464856)) (node (lf 127005875364007) (lf 7315628109) (lf 3227907) (lf 12214337590))) (node (node (node (lf 3154370575) (lf 15436054630) (lf 3154370575) (lf 3154370575)) (lf 62126769446959) (lf 53332287348821) (lf 3293509)) (node (lf 101715094462613) (lf 35737953558553) (lf 827491) (lf 3277173)) (node (lf 18144022470673) (lf 125358554317000) (lf 1657386792259289136) (lf 128653330300956)) (node (lf 15637749927) (lf 183623811153934) (lf 3522833) (lf 12483035194)))) (node (node (node (node (lf 1006706695) (lf 14630469699) (lf 1006706695) (lf 1006706695)) (lf 15772000427) (lf 63228026183699) (lf 3178789)) (node (lf 1812111379) (lf 102816619602099) (lf 1558296054712582170) (lf 3359063)) (node (lf 10671595675) (lf 103916399583387) (lf 127558852821158) (lf 86871082516496)) (node (lf 88521223381137) (lf 7047028745) (lf 13724904574675183108148) (lf 11677319203))) (node (node (node (lf 109962438312073) (lf 14630518874) (lf 109962438312073) (lf 109962438312073)) (lf 12685025453) (lf 7852433429) (lf 3457327)) (node (lf 116560313417877) (lf 12416622771) (lf 68725987057749) (lf 3514795)) (node (lf 121508719730843) (lf 68723839311917) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 1482925) (lf 12175328519691929477186) (lf 1908921) (lf 11677491246))) (node (node (node (lf 13758505101) (lf 15436914790) (lf 13758505101) (lf 13758505101)) (lf 96218744414351) (lf 5839151127) (lf 3350935)) (node (lf 100066162573463) (lf 11437233557518980268054) (lf 1585320401323032608) (lf 3539307)) (node (lf 1288047087694561294) (lf 680003) (lf 68727060930605) (lf 10469269532)) (node (lf 1384489) (lf 15906480331) (lf 3350935) (lf 12214599734))) (node (node (node (lf 11745353871) (lf 16241279088) (lf 11745353871) (lf 11745353871)) (lf 62126769446929) (lf 53332287234073) (lf 3260743)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 1876195) (lf 3211639)) (node (lf 53328528793625) (lf 4899528711) (lf 7852679219) (lf 10603487262)) (node (lf 15637881001) (lf 6510223437) (lf 3162391) (lf 128655343566906)))) (node (node (node (node (lf 4764852231) (lf 917571) (lf 4764852231) (lf 4764852231)) (lf 15772115115) (lf 133605361361107) (lf 3309861)) (node (lf 5570224147) (lf 102266796671155) (lf 120960977617098) (lf 3359067)) (node (lf 14698127515) (lf 103366643826842) (lf 1908841) (lf 9664200720)) (node (lf 319523) (lf 15638012103) (lf 942183) (lf 548899))) (node (node (node (lf 1663117) (lf 128657491050586) (lf 1663117) (lf 1663117)) (lf 15906218125) (lf 14295916693) (lf 3162419)) (node (lf 30238650343447) (lf 12685090997) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 121508719730829) (lf 103916399599773) (lf 130307900334251) (lf 10201071640)) (node (lf 1368103) (lf 15772377291) (lf 68726792364093) (lf 11677769774))) (node (node (node (lf 1171471) (lf 1876080) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 119311441748119) (lf 3473729)) (node (lf 48932092846103) (lf 100617327796375) (lf 63229100089443) (lf 3285391)) (node (lf 720663361889681550) (lf 696393) (lf 130307833233612) (lf 10469507100)) (node (lf 3825606697) (lf 14027432077) (lf 3383707) (lf 128655075131446))) (node (node (lf 82209907429036952849055752) (lf 97318457409704) (lf 14564384969) (lf 3195211)) (node (lf 17044376608787) (lf 12416639129) (lf 1892455) (lf 3449251)) (node (lf 35736342732825) (lf 98531217821732469624815622) (lf 7718199347) (lf 10603724830)) (node (lf 32438747504683) (lf 7584096337) (lf 3244315) (lf 548928)))) (node (node (node (node (lf 40133852209159) (lf 14362083414) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 133055538430163) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 3825639475) (lf 120410617757850) (lf 3539291)) (node (lf 120409073901723) (lf 35738222026805) (lf 13282128667113555558440) (lf 9664462864)) (node (lf 368675) (lf 14027399305) (lf 843831) (lf 15435874339))) (node (node (node (lf 1400987) (lf 827488) (lf 1400987) (lf 1400987)) (lf 26941189316623) (lf 14832803989) (lf 3522871)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 121510666338508) (lf 3211625)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 1062978719843958954) (lf 10201333784)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 1711436585126035516) (lf 11677859886))) (node (node (node (lf 3154255887) (lf 1876092) (lf 3154255887) (lf 3154255887)) (lf 62125695688749) (lf 118761685926038) (lf 3178821)) (node (lf 84628054144109948558278664) (lf 100617260679318) (lf 133606435250403) (lf 3457393)) (node (lf 87971601760398) (lf 1876169) (lf 62129454063665) (lf 10469769244)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 3195149) (lf 12482773050))) (node (node (lf 114910844690577) (lf 1466419) (lf 14564270233) (lf 3359055)) (node (lf 50029725442067) (lf 1531963) (lf 6913024071) (lf 3391869)) (node (lf 53330676293661) (lf 1646665) (lf 133605898215603) (lf 10603986974)) (node (lf 10994520702001000833058) (lf 62128917192777) (lf 3490077) (lf 827456))))) (node (node (node (node (node (lf 286727) (lf 16241279040) (lf 286727) (lf 286727)) (lf 129204361732267) (lf 1728595) (lf 3473695)) (node (lf 7674638256168252850312) (lf 63225878437907) (lf 1558296054712647754) (lf 3162451)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 128108608413863) (lf 3383707)) (node (lf 88521357631641) (lf 7047094345) (lf 2007157) (lf 10604118046))) (node (node (node (lf 110511187435657) (lf 14362214486) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 7852466261) (lf 3326251)) (node (lf 99516339658901) (lf 7852204085) (lf 53332555816989) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 1925227) (lf 133050571571216)) (node (lf 1417385) (lf 6107537483) (lf 2007225) (lf 100067235512366))) (node (node (node (lf 1207006484530167821) (lf 16241279072) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 97318524510375) (lf 5973401671) (lf 3506491)) (node (lf 118208171548823) (lf 3691405351) (lf 53332555735073) (lf 3391851)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 68726792478797) (lf 133051108442136)) (node (lf 100067236446375) (lf 7315496973) (lf 3260675) (lf 12214362166))) (node (node (node (lf 10671497359) (lf 15704391786) (lf 10671497359) (lf 10671497359)) (lf 62125695688721) (lf 53332287348809) (lf 3342661)) (node (lf 119307280507029) (lf 35737953542169) (lf 860261) (lf 3309941)) (node (lf 35736342749213) (lf 1630279) (lf 1990771) (lf 10469900316)) (node (lf 12416589993) (lf 183623811121166) (lf 3424531) (lf 12483076154)))) (node (node (node (node (lf 4764803079) (lf 786499) (lf 4764803079) (lf 4764803079)) (lf 12550791339) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 5570207763) (lf 133602945179827) (lf 1558295504352788506) (lf 3178841)) (node (lf 102815008792731) (lf 102816351084699) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 88521290514584) (lf 99135754527527676485877768) (lf 16443662549) (lf 12214255651))) (node (node (node (lf 1171597) (lf 14630559834) (lf 1171597) (lf 1171597)) (lf 15906250925) (lf 14564368595) (lf 3506479)) (node (lf 1237015) (lf 12685058227) (lf 68725987057741) (lf 3539297)) (node (lf 103914654638221) (lf 68723839311901) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 1876141) (lf 129207314784459) (lf 1777849) (lf 117659421818926))) (node (node (node (lf 11611119757) (lf 15704342629) (lf 11611119757) (lf 11611119757)) (lf 792729753094504590) (lf 5839052823) (lf 3375425)) (node (lf 117658348617879) (lf 101717107957927) (lf 1585320401054597152) (lf 3244397)) (node (lf 1288046537603203086) (lf 811075) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 3288670247) (lf 13758980237) (lf 3482023) (lf 12214640694))) (node (node (node (lf 95668115996815) (lf 1015920) (lf 95668115996815) (lf 95668115996815)) (lf 91882494582086001678942224) (lf 12691760790363645214744) (lf 3342663)) (node (lf 7969822190145161576584) (lf 12416639157) (lf 1908965) (lf 3252619)) (node (lf 35736342749201) (lf 6912925767) (lf 64329148424243) (lf 95668115193886)) (node (lf 15637749897) (lf 7583965261) (lf 3277079) (lf 12483166266)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 133605361377491) (lf 3326245)) (node (lf 3422773267) (lf 133053122248883) (lf 990912328639266970) (lf 3391835)) (node (lf 120409073885339) (lf 103366643761306) (lf 62129454243913) (lf 9664225296)) (node (lf 352291) (lf 13490512009) (lf 942167) (lf 14362001443))) (node (node (node (lf 1269903) (lf 14630649946) (lf 1269903) (lf 1269903)) (lf 8707709976289488486540) (lf 14832836821) (lf 3277107)) (node (lf 47830836387863) (lf 12416622741) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 6936696433977169445004) (lf 103916332548268) (lf 129758144512202) (lf 10201096216)) (node (lf 30239724216359) (lf 128657491853515) (lf 1711436585663037532) (lf 15369355310))) (node (node (node (lf 1140973575) (lf 16241279077) (lf 1140973575) (lf 1140973575)) (lf 96218677297294) (lf 119311441649815) (lf 3506497)) (node (lf 48932092846101) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 130307833233580) (lf 10469531676)) (node (lf 3288670217) (lf 15906611405) (lf 3424519) (lf 12214730806))) (node (node (lf 88520417992841) (lf 97318457409680) (lf 119311441666201) (lf 3244363)) (node (lf 32437673631771) (lf 12416622745) (lf 7047274595) (lf 3187075)) (node (lf 53328528777241) (lf 127008023060679) (lf 134706483716307) (lf 10603749406)) (node (lf 58827026571307) (lf 6510223377) (lf 3293467) (lf 14362001472)))) (node (node (node (node (lf 40133852274697) (lf 14362124374) (lf 40133852274697) (lf 40133852274697)) (lf 3288702989) (lf 5973385299) (lf 3162411)) (node (lf 15944596496403) (lf 4094074931) (lf 1810525) (lf 3244381)) (node (lf 14698373275) (lf 35738222026797) (lf 15638257865) (lf 15369109520)) (node (lf 434211) (lf 15638143177) (lf 712759) (lf 15704342563))) (node (node (node (lf 1663131) (lf 1876064) (lf 1663131) (lf 1663131)) (lf 1360113478899417126) (lf 16443416725) (lf 3211577)) (node (lf 47830836371463) (lf 1499191) (lf 121510666338460) (lf 3260777)) (node (lf 8117414155484147122316) (lf 35737953509409) (lf 129207784521898) (lf 15369175064)) (node (lf 100617059377319) (lf 6241787981) (lf 3162371) (lf 133052584837166))) (node (node (node (lf 25840603750407) (lf 128658296356966) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622121) (lf 118761685827734) (lf 3195205)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 128658297356515) (lf 3482023)) (node (lf 87421510402190) (lf 1745101) (lf 1657386792527921232) (lf 10469810204)) (node (lf 11879653543) (lf 5436432399) (lf 3293453) (lf 12482797626))) (node (node (lf 6493974569610265067656) (lf 32439284441139) (lf 1794139) (lf 3408207)) (node (lf 50031738724379) (lf 33539064422427) (lf 6912794663) (lf 3416479)) (node (lf 35736342700049) (lf 5973286983) (lf 134156727894226) (lf 10604027934)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 3522845) (lf 1876032))))) (node (node (node (node (node (lf 548871) (lf 1015872) (lf 548871) (lf 548871)) (lf 12550774955) (lf 63228026200147) (lf 3490079)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 12765561280206010400794) (lf 3277139)) (node (lf 10404224882845128286226) (lf 103916399648939) (lf 127008828350631) (lf 83572547584016)) (node (lf 88521357631633) (lf 7047159881) (lf 68727329415253) (lf 133051511095326))) (node (node (node (lf 109961364504713) (lf 133055269191766) (lf 109961364504713) (lf 109961364504713)) (lf 12684992683) (lf 5973385237) (lf 3359023)) (node (lf 117108525703317) (lf 4094074901) (lf 68725718605909) (lf 3473761)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 59930564976683) (lf 9664692240)) (node (lf 1482921) (lf 7181279307) (lf 16443449529) (lf 102266258800686))) (node (node (node (lf 10537279629) (lf 1015904) (lf 10537279629) (lf 10537279629)) (lf 97318524510351) (lf 5973401623) (lf 3522875)) (node (lf 118209782161559) (lf 3691405335) (lf 1585320401323098192) (lf 3457387)) (node (lf 1288047087694594070) (lf 581699) (lf 68726792478765) (lf 10201563160)) (node (lf 126455515512999) (lf 14027432139) (lf 3293443) (lf 117659958689846))) (node (node (node (lf 11745239183) (lf 133056611369066) (lf 11745239183) (lf 11745239183)) (lf 62126769446957) (lf 53332287348761) (lf 3162439)) (node (lf 88520954929289) (lf 35737953443865) (lf 893029) (lf 3342709)) (node (lf 53328528793629) (lf 5839069255) (lf 7852679267) (lf 133051376877596)) (node (lf 11879653513) (lf 183623408467982) (lf 3277077) (lf 15369453626)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 120410953392339) (lf 3227941)) (node (lf 1812127763) (lf 133603213615283) (lf 121510733439179) (lf 3211609)) (node (lf 120407194837147) (lf 846779546229620890) (lf 127558852591782) (lf 100065222246416)) (node (lf 88521290481808) (lf 14027399367) (lf 16443662517) (lf 12482723875))) (node (node (node (lf 1269901) (lf 15369715802) (lf 1269901) (lf 1269901)) (lf 12684992653) (lf 14832804051) (lf 3522863)) (node (lf 17044108140563) (lf 12148170901) (lf 53332555702301) (lf 3162467)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 1876149) (lf 14698520779) (lf 15638143161) (lf 119858445107246))) (node (node (node (lf 13758603405) (lf 15705350250) (lf 13758603405) (lf 13758603405)) (lf 96768768688294) (lf 12617969311018801217558) (lf 3408193)) (node (lf 117659959230615) (lf 101717107957911) (lf 12986944727638820388896) (lf 3309933)) (node (lf 88521357615255) (lf 598083) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 3825541159) (lf 14832771277) (lf 3514795) (lf 15369420854))) (node (node (node (lf 82209907429036952849072140) (lf 16241361010) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524526737) (lf 14564384981) (lf 3424585)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 1941733) (lf 3277175)) (node (lf 53328528793617) (lf 5839052807) (lf 7718330451) (lf 100066161770526)) (node (lf 8560118009301034123400) (lf 6510223433) (lf 3424537) (lf 133053390143546)))) (node (node (node (node (lf 4764917767) (lf 1015875) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 119861130461395) (lf 3162407)) (node (lf 5570256915) (lf 133053390684339) (lf 120960977617050) (lf 3473755)) (node (lf 12550660251) (lf 102816283967642) (lf 62129454243881) (lf 117657408552976)) (node (lf 417827) (lf 14564335817) (lf 942135) (lf 14630469667))) (node (node (node (lf 1400975) (lf 133055537627226) (lf 1400975) (lf 1400975)) (lf 1433647) (lf 16443449557) (lf 3309875)) (node (lf 47832447000599) (lf 12685058197) (lf 121510733455517) (lf 3359079)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 129758144512170) (lf 117657945423896)) (node (lf 56628540203047) (lf 1679437) (lf 1711436585663037500) (lf 126455514972206))) (node (node (node (lf 25840603766799) (lf 16242221170) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 118211661586583) (lf 3522881)) (node (lf 48932092846089) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 87971601793174) (lf 1679561) (lf 130307430383788) (lf 117658213859356)) (node (lf 7046832169) (lf 14832738445) (lf 3211529) (lf 133053121708086))) (node (node (lf 97317584773263) (lf 97318457376912) (lf 14564384921) (lf 3293515)) (node (lf 50029859676187) (lf 12416524441) (lf 7047274567) (lf 3219847)) (node (lf 35736342732817) (lf 14362935495) (lf 134706483716275) (lf 117658348077086)) (node (lf 58827831877675) (lf 7583965201) (lf 3375389) (lf 14630469696)))) (node (node (node (node (lf 9740205152083120300038) (lf 15369683030) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315267629) (lf 7852433491) (lf 3195179)) (node (lf 29138736029715) (lf 7852171315) (lf 53332555817045) (lf 3318163)) (node (lf 981886983952629915) (lf 35738222026781) (lf 15638257833) (lf 126453501706256)) (node (lf 368681) (lf 15638012041) (lf 1684408939645157430) (lf 917539))) (node (node (node (lf 1663147) (lf 15435874400) (lf 1663147) (lf 1663147)) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3359035)) (node (lf 47832447049751) (lf 3825655859) (lf 121510666272924) (lf 3309929)) (node (lf 8117414157133615890572) (lf 1441187618913452080) (lf 1941613) (lf 126454038577176)) (node (lf 127005338443943) (lf 7315529805) (lf 3187075) (lf 11677958190))) (node (node (node (lf 2080497671) (lf 15435956326) (lf 2080497671) (lf 2080497671)) (lf 62125695688745) (lf 118211594469526) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 133056343867619) (lf 3506545)) (node (lf 1318945) (lf 1876173) (lf 1657386792527921200) (lf 15369207836)) (node (lf 12416524455) (lf 5033746447) (lf 3457297) (lf 117660227125306))) (node (node (lf 7674566190327676371080) (lf 63225878454323) (lf 51133398278171) (lf 3457359)) (node (lf 32437673615379) (lf 1414163272303001642) (lf 13208337187768711561254) (lf 3473789)) (node (lf 53328528744465) (lf 7047028807) (lf 134156727894194) (lf 15369224222)) (node (lf 10994736881380184383522) (lf 14027423944) (lf 3359007) (lf 15435874368))))) (node (node (node (node (node (lf 1161964990027153414) (lf 14362001475) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 129205167038635) (lf 63228026216531) (lf 3522847)) (node (lf 1543675923) (lf 92487031319405306755432466) (lf 1558296054712647706) (lf 3342675)) (node (lf 10404369013426366930962) (lf 103916399648923) (lf 127558852821190) (lf 85771570872336)) (node (lf 88521357598865) (lf 5973286921) (lf 68727329415221) (lf 10604216350))) (node (node (node (lf 109962438246537) (lf 14362312790) (lf 109962438246537) (lf 109962438246537)) (lf 15906218155) (lf 7852499029) (lf 3408175)) (node (lf 116560313385109) (lf 7852236853) (lf 68725718605853) (lf 3490145)) (node (lf 121506840682651) (lf 68723839311925) (lf 58830516477995) (lf 85772107743256)) (node (lf 1876137) (lf 7181393995) (lf 1908953) (lf 11677466670))) (node (node (node (lf 11611021453) (lf 15435874405) (lf 11611021453) (lf 11611021453)) (lf 97318524477583) (lf 5839151175) (lf 3326269)) (node (lf 118209782210711) (lf 3691307031) (lf 1585320401323098144) (lf 3506539)) (node (lf 1288047087694594062) (lf 614467) (lf 68727060930637) (lf 86871887822876)) (node (lf 126456052383911) (lf 14832738507) (lf 3326211) (lf 119858981978166))) (node (node (node (lf 96217938927759) (lf 15704490090) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 53332287332377) (lf 3211591)) (node (lf 7969714099905612644488) (lf 11511025036863824265240) (lf 958565) (lf 3162487)) (node (lf 35736342749209) (lf 6912811079) (lf 7852679251) (lf 10469998620)) (node (lf 15637815465) (lf 1712209) (lf 3326229) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 15772016811) (lf 133605092925651) (lf 3260709)) (node (lf 3422740499) (lf 133603213631667) (lf 121510733373595) (lf 3277145)) (node (lf 12550643867) (lf 103366643826858) (lf 127008761233574) (lf 102264245534736)) (node (lf 88521156264080) (lf 14564270279) (lf 1103514964915290292) (lf 524323))) (node (node (node (lf 1400973) (lf 126458467762266) (lf 1400973) (lf 1400973)) (lf 15906349229) (lf 16443416787) (lf 3211569)) (node (lf 17044108140551) (lf 16443154611) (lf 68725987057693) (lf 3195235)) (node (lf 121508719730837) (lf 103916399665309) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 125356406571176) (lf 15772262603) (lf 134155989614776) (lf 11677728814))) (node (node (node (lf 112710479126669) (lf 917605) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 119311441748167) (lf 3440961)) (node (lf 1253401) (lf 101717107859607) (lf 1859683) (lf 3342701)) (node (lf 88521357615247) (lf 630857) (lf 130307900154029) (lf 102265050841116)) (node (lf 7046766631) (lf 15906513101) (lf 3547567) (lf 126456051843126))) (node (node (lf 82209907429036952849072136) (lf 97318524493969) (lf 119311441764505) (lf 3162443)) (node (lf 1269787) (lf 12416639145) (lf 2007269) (lf 3342711)) (node (lf 53330676293663) (lf 6912794631) (lf 7718330419) (lf 102265185058846)) (node (lf 1400875) (lf 7583965257) (lf 3522841) (lf 12483264570)))) (node (node (node (node (lf 79187223900077411688054791) (lf 119861129461846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094009387) (lf 133055269994707) (lf 3211559)) (node (lf 5570453523) (lf 1482805) (lf 120960977551514) (lf 3490139)) (node (lf 14698143899) (lf 1548349) (lf 62129453998121) (lf 119856431841296)) (node (lf 811043) (lf 15638077641) (lf 843863) (lf 786467))) (node (node (node (lf 1663119) (lf 14630748250) (lf 1663119) (lf 1663119)) (lf 26941189349391) (lf 16443482325) (lf 3359031)) (node (lf 47830836371475) (lf 16443220149) (lf 121510733389981) (lf 3178857)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 129758144315562) (lf 119856968712216)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 1711436585662906428) (lf 128654538260526))) (node (node (node (lf 2080514063) (lf 1015909) (lf 2080514063) (lf 2080514063)) (lf 35737416622125) (lf 118761685926086) (lf 3547567)) (node (lf 84626873552489231146975240) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 87971601793166) (lf 1745097) (lf 62129722499121) (lf 119857237147676)) (node (lf 7046897705) (lf 15906480269) (lf 3293449) (lf 12214829110))) (node (node (lf 114910844559497) (lf 97318323159184) (lf 14564368537) (lf 3342667)) (node (lf 32437539397651) (lf 833265998702641304) (lf 7047274535) (lf 3375485)) (node (lf 53328528777233) (lf 15436677319) (lf 134706483585203) (lf 119857371365406)) (node (lf 58827831894059) (lf 62128917192781) (lf 3391773) (lf 786496)))) (node (node (node (node (lf 9740205152083657170950) (lf 126458199326806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 5704933397) (lf 3244331)) (node (lf 10182981059645284720658) (lf 4094107701) (lf 53332555817037) (lf 3375457)) (node (lf 1286173) (lf 68723839311931) (lf 15638012073) (lf 128652524994576)) (node (lf 434217) (lf 8560262142083443769480) (lf 2007273) (lf 16241279011))) (node (node (node (lf 909820593553129612) (lf 15704342624) (lf 909820593553129612) (lf 909820593553129612)) (lf 1360113478899384334) (lf 1761367) (lf 3391803)) (node (lf 84023517546404981246148614) (lf 3825655847) (lf 121510263619740) (lf 3342697)) (node (lf 1302559) (lf 1441187618913452064) (lf 68727060930667) (lf 128653061865496)) (node (lf 127005875314855) (lf 5436448781) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 35737416622097) (lf 1777753) (lf 3260741)) (node (lf 84122774184073) (lf 35737953558569) (lf 133056612303075) (lf 3539313)) (node (lf 18144022470681) (lf 1876181) (lf 1657386792527724592) (lf 126454307012636)) (node (lf 11342766217) (lf 183623811153990) (lf 3490065) (lf 119859250413626))) (node (node (lf 7674638247921714299016) (lf 32439284424723) (lf 51133398212635) (lf 3490127)) (node (lf 50029859659795) (lf 1414163272303001626) (lf 128108608643271) (lf 3506557)) (node (lf 53330676293657) (lf 4899528713) (lf 134156727763122) (lf 126454441230366)) (node (lf 102816082665643) (lf 14027423888) (lf 3408159) (lf 15704342592))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eba437c41308ad 0x1532438c71904c6 0x9a43d3487389ca 0x984388487584c6) (w 0xf7a43ac8750e16 0xe541b0487787e2 0x21ee02a823c90f3 0x17f235ac7030d69)) (q (w 0x21fe325887d8e06 0x1c0c3254881828a 0x221608081449107 0x194a32ac5cf0ca9) (w 0x221e30283430b9a 0x141a444c1010fc1 0x11cc1b0488b89b2 0x2236381862488e7))) (q (q (w 0x1a7a447c16f0995 0x224e0a4889190fa 0x1c2231ec7030c79 0x189244ac78307f6) (w 0xb6c16a46259106 0x226638186d2912f 0x181a44dc3d906c1 0x1bac365489d8b9e)) (q (w 0x15361a9854d0cba 0x177e36e86a90bbd 0xb5244fc20d04a5 0x223436948a1851e) (w 0x229613083429147 0x229e41984a30ec5 0x22a631486db0c05 0xb52455c31d0ec5)))) (q (q (q (w 0x6c416c48ad8156 0x22c60808146915f 0x7dc11e48b382de 0x5bc0b58718916b) (w 0x18243798630916f 0x56a318c1a1050a 0xc7c19e48b9818e 0x22f601b85369177)) (q (w 0x22a40a348bf849e 0x230e15482909183 0xbf4462c63d0c95 0x5bc18f833f118f) (w 0x1a6c375865c9193 0x1422258c4b106a6 0x21fc0a448cb8382 0x1bec35048cd8682))) (q (q (w 0x30c0ac48cf8df2 0x234e061815491a3 0x1f1246ac76b0f56 0x235e0aa80c10186) (w 0x1bda46cc0690f45 0x1aa435348db8ba2 0x132446fc65311bb 0x19f2471c34111c3)) (q (w 0x1aa433f467d8db6 0xf8c472c62b0cff 0x17f2474c23f11cf 0x224426448eb91b6) (w 0x1be437d864c91db 0x23c6381869091df 0x173432148f38d3e 0x23de37d863e91eb))))) (q (q (q (q (w 0x23d434b48f98bfe 0x43c08887de91eb 0x23f647886f691f7 0x183a47fc6a10991) (w 0x27c0d085e50da2 0xd4c2e48662813f 0x11bc23949018c26 0x240e46f834088e7)) (q (w 0x8fc314c5cb0c51 0x1c0c31b49058ca2 0x241e13c82fe8c6f 0x17f2344c7030d11) (w 0x173c36f45fd9132 0x166c3e049098ac2 0x166c3ba490b8fe6 0x173c316490d8eda))) (q (q (w 0x2446100824e921f 0xb62489c59b0fad 0x1a2434f49158382 0x246637d86f8922f) (w 0x182a302c5cd0c09 0x18ee0d0863b0dea 0x17362e686a70991 0xd4a48dc81d035d)) (q (w 0x21640d7491d8cb2 0x6842e48612923f 0xd4c15086630b93 0x248601982528c27) (w 0x7fc189830f0596 0x249603481569247 0x13a4493c4ef0af9 0xc4401c830e9253)))) (q (q (q (w 0x24b601a83149257 0x8fc497c88d0d3d 0x24ce034815a9263 0x83429b4935822a) (w 0x24e62cd87c8926f 0x14d246dc8db0cf1 0x24141a0493b89b2 0x24fe0e08250927b)) (q (w 0x1a7c4a0c7030cf1 0x1a4a4a2c3e31287 0x19f430149478df6 0x2a24a5c3e31293) (w 0x253615a8439025e 0x14324a7c94b0291 0x70412949518382 0xc7c18e876692a7))) (q (q (w 0x1d9418e87ec92ab 0x1d2c19587bc92af 0x256e443814892b3 0x15ea173c63b05cd) (w 0x93a31dc4e909de 0x22a40a4495d8416 0x1644412495f847e 0x172c36c49618b2e)) (q (w 0x137a4b2c56112c7 0x20a24b3c03b0a6e 0x25a63ac8845094e 0x8944b5c22f0a6d) (w 0x13b41e7855492db 0x1c0e38186c092df 0xd0a4b8c25f0685 0xd403d4973920a)))))) (q (q (q (q (q (w 0x60c0aa4975805e 0x1b024bcc0c312ef 0x23bc19f497b9106 0x25fe38186f692fb) (w 0x260615482b10621 0xbfa4c1c64b067d 0x16ea4c2c33f118a 0x1c30489878de6)) (q (w 0x262e0f989898342 0x263611e86250681 0x16ee2de85bb000d 0x1b522dec6c10a59) (w 0x17442de46c19232 0x18fc37d86268b7b 0x263e21684be8c7f 0x19124c8c8c50601))) (q (q (w 0x13a426e45cf8b9e 0x191631e86f689bb 0x264e01c803b0a75 0x16d40f7853d0a69) (w 0xd401b853a932b 0x19e644c8678932f 0x172e36c85cb0ca1 0x93a36cc6db0d89)) (q (w 0x93a44cc2250452 0xe4129499983b6 0xa0614082fe9337 0x1b0a4cec1f70a59) (w 0x228c11e46c38df6 0x196437986829147 0x19be379866e8d07 0x267e3dc825f0e41)))) (q (q (q (w 0x267a4d0c23504c2 0x14fc2dc499f90ea 0x269620984989347 0x1d424d3c53f0abd) (w 0xe40ab49a9864a 0x10cc1b049ab849e 0x26be0d48276935b 0x9ca4d8c42d06c1)) (q (w 0x94a139c2750346 0x228c2af4275841e 0x18b6484862c9367 0x242616a81dd0389) (w 0x1bdc2dc49b585b2 0x261c32c45d18ba2 0x26224c3c353000e 0x55a4dbc27b04fe))) (q (q (w 0xa3c16c49b980c6 0x26f614783149377 0x136a480c9010341 0xe3c1ba44db89d2) (w 0x270648184c6937f 0x12ee25d835b0979 0x1b7225ec3fb0995 0x104c22c49c38d52)) (q (w 0x271e21b857a938b 0x27261e683d500fd 0x272e0a28891098d 0x269424880ef0936) (w 0xf1c24a49cd8826 0x2cc0a249cf8932 0x274e147858093a3 0x17fa4eac50509b9))))) (q (q (q (q (w 0xe8c4c349d78df6 0x276e47c830093b3 0x277624a803b0921 0xc424efc32b067d) (w 0x174434849e18232 0x114c21e45d18906 0x250c262443d88aa 0x14a24f1c3f107c2)) (q (w 0xe4c01449e58a7e 0x27a622284c693cf 0x27ae3e0831f0fad 0x2214349c9d70d25) (w 0x12224ebc1010912 0x1a524f6c3a701ea 0x14bc24186c50db6 0xadc18746c5874e))) (q (q (w 0x224426549ef855e 0x5124f9c14713e3 0xa404249f581e6 0x27e6250848893ef) (w 0x131a4ccc99904a5 0x5624fdc48711e6 0x270c35349fd830e 0x27fe147857c9387)) (q (w 0x193419f82e308d5 0xc9c2dc86f90df6 0x1bd4308868d0342 0xd4c330865b0d3a) (w 0x132419c85b89403 0x144c1fc855a9407 0x281e1f8855e940b 0x1322504c10d02ad)))) (q (q (q (w 0x104c3d64a0b87e2 0x18c0c38150941b 0x28464a183de941f 0x27c40a24a138996) (w 0x285e1f8855a942b 0x28663b581090e95 0x1e8a50dc16902e6 0x11401f4a1d8b32)) (q (w 0x288610889bc943f 0xd4a511c5970f55 0x162c2bd46638cc6 0xb4a513c4d9144b) (w 0x23bc2dc4a298aea 0x28b623684569457 0x288a501ca030abd 0x28b63da8377145a))) (q (q (w 0x16e2517c37708ad 0xc9417f8a318c8a 0x3bc13c811b0f4a 0x512519c1110e96) (w 0x19544ef48919122 0x5740ab4a358d56 0x18e632b8638946f 0x28e639582f10b5d)) (q (w 0xbfa51aca35098d 0x270c2624a3b864a 0xc3c3d24a3d8ab6 0x289e5138a2c947f) (w 0x2852520ca1d0f69 0x1cac3b581690202 0x117c23a80ab018e 0x290e3d2845708ba))))))) (q (q (q (q (q (q (w 0xa3c51183f106ee 0x29163da87b91482 0xb4c43a81df0109 0x9542c681af05de) (w 0xfc4264855f02ba 0x1bec35086d5143a 0x15fc2c185b30df2 0x153c1e7853d148a)) (q (w 0x12843da87b907ae 0x1ecc51383610f7a 0x7141694a1d8f5e 0x287424887ac948b) (w 0x289c1b083d30792 0x8441484a1d8f66 0x6bc28e8509037e 0x15ec2c0853b055e))) (q (q (w 0xf242a78a1d09b2 0x28763d98a2706c2 0x289e18f8a3105f9 0x14ec3d281ef0f4e) (w 0x14f413c8579051e 0x23cc2644a31943a 0x4040b78487148f 0x13240b7876a9493)) (q (w 0x1bec20a86a1018e 0x168c2d982d50df2 0x1e9c250847b0b06 0xc5c18f8a3e9497) (w 0x5fc2888a38947f 0x1314264855b08be 0x1be437d86a10daa 0x15f42988a3f0b72)))) (q (q (q (w 0xfc451887a71496 0xd6c3de84a11482 0x28c63dc8a1d0a7a 0x28e61b0840f1445) (w 0x1ed450e87b31462 0x290618987a49463 0x28e2518ca310f5d 0x28743d98a310792)) (q (w 0x104c5114a318f6a 0x1ed450e8a310f5a 0x1ab437986589463 0x78c16b465986a6) (w 0x16bc16588c28d5b 0x16cc10885830afa 0x1424354844f0dfe 0x131428886a70a0e))) (q (q (w 0x1ef425083f1147a 0xd843d683c90a76 0x14f43d9840f0826 0x28e651884d9143a) (w 0x14ea525c42f0829 0x29362e882270742 0x1e941ad831f0aaa 0x292c2be828f082a)) (q (w 0x1ecc23d84a10f4e 0x166c3d184030a7a 0xe424b4a4f8f56 0xf241e98a518a76) (w 0x294e26c841106c2 0x294c3d68a4f0f79 0x136450e87b31472 0x280251cc7b91462))))) (q (q (q (q (w 0xe1413281d50846 0x1bfc2ad855f0b66 0x132435386a90dba 0x30c01a81588d4f) (w 0x5bc0bf876b0e56 0xfc43d386a702ba 0xd841da83c90a76 0x1e243d487ab081e)) (q (w 0x287429e87b30f62 0x1a9e2508a3109b2 0x1e940d7831f1499 0x16bc147828b0a3a) (w 0xbc452587a70afa 0x166c23287a30e56 0x11ec25086a7087e 0x2874201853d0f66))) (q (q (w 0x1a9e22f8a3109b2 0x28c450e87b314a5 0x28e435387bc9403 0x1ebc50087ad0f72) (w 0x28060df85088d4f 0xa2c2be4a1d8a3a 0xfc42624a318b1a 0x197632e83529473)) (q (w 0x1be437d86a11471 0x156c36085b28df3 0x292e1ba85069473 0x3bc50d8a150ed5) (w 0x117451080ab018e 0x1cac22f83771486 0x16643d18a2f08ea 0xe8429b4a1b8f6a)))) (q (q (q (w 0x1ee41f88a1a9487 0x1dac05589cc9437 0x117c1bb811708ba 0x11d43958173145e) (w 0x124425b874b145e 0x286c3d689cf0756 0x27363d787b306c2 0xc0a2d2c5a505a9)) (q (w 0x27345114a1b8202 0x78429049cd8f6a 0x1634145857e8a43 0x293e0808488949b) (w 0x2352330c66106a5 0x5740b781791432 0x181c0a44a19887e 0x1322303c6570156))) (q (q (w 0x15c529c3e11286 0x295e1f9816d14ab 0x132a341c68306a5 0x1aa434b4a59928a) (w 0x273651689cc8d2f 0x1a42516c11b0931 0x220e19f86919106 0x14d452dc03d0a65)) (q (w 0x297e0d882d294bb 0x16da530c0ef090d 0x136452d4a638c8a 0x1a9c4e68a5b9276) (w 0x29960198158939b 0xf8a533c057028d 0xb841a14a6986c6 0x15c4a5814694d7)))))) (q (q (q (q (q (w 0x29b60ef80289297 0x15522c7c4ef0b1d 0x13b42a8455589da 0x154e27685528aa3) (w 0xdc20fdc19303f5 0xd1c1d44371868a 0x7f60c981fc8753 0x162228cc4e30a31)) (q (w 0x654143458989ce 0xa160ca8284850f 0x152a0dbc191036d 0xd24205454b89ca) (w 0x7e60c981f88817 0x13520dcc1910371 0x65c26944d5832e 0x65e0cb84d689a7))) (q (q (w 0x18c226bc06904e9 0x64c4c54631832a 0x27661a389d89317 0x1a2e2c5c5000d) (w 0x16fc00345c78b8e 0x17062e080068b7f 0x5a003c5c3000d 0x178c04c40178ba6)) (q (w 0x170e30481a08133 0x6822e9c60b0341 0x183c0d045e38c1a 0x68630881a08c13) (w 0xd4a305c65b06a5 0x19b41c543538cbe 0x1836376859c8717 0x1672307c6e90b39)))) (q (q (q (w 0x1b9c2ce46118dde 0x17de37d85f68b3b 0x5a2f6c6f10bd9 0x1bc404c40178de2) (w 0xe2e378838a8133 0x17e22eec6db0bb9 0x195c2f045f98d52 0x17be32b85ee8bc3)) (q (w 0x19922fdc6570bf5 0x1bcc2f446578de6 0x185637986148bd3 0x167230dc6f30c35) (w 0x1bd4357459d8de6 0x176637a85d88cb7 0x19c230ec6f50c39 0x1bd42df465f8dea))) (q (q (w 0x174e37a85d28b7f 0x1702305c6f50c15 0x1bac2f145c18dd6 0x1976375865c8bc7) (w 0x1aea332c6d10cd1 0x1b4400346698da2 0x18263688608800f 0x175a1a9c6d106a5)) (q (w 0x1a742ed45d78d3a 0x17ce34e85f28bb7 0x1712336c69d0ce9 0x1a7433045c58d3a) (w 0x179e32485e68cc3 0x191a311c6490c45 0x19242e346478c92 0x13561a584d48b8f))))) (q (q (q (q (w 0x65a269c34b09a5 0x138426a41978696 0x134e27084d289ab 0x137a0cbc4e1032d) (w 0xe44b344df89d2 0x19c64a3867a8c93 0x230a33ac0fb1475 0x19142da469d859a)) (q (w 0xe9c245464585fe 0x1abe18e833e8d53 0x14b235dc3a713ad 0x172c2af42fb85f6) (w 0x51a36dc3410da3 0x171431a46e78d26 0x1bae0d882d68dd3 0x1602376c42d138d))) (q (q (w 0x51a377c57d085e 0x1bce1f286f19292 0x122a37ac0ef02ad 0x7bc51f46fb8d26) (w 0x2ec05b85c69187 0xca42e449678292 0x21d44ac8340938f 0x16e447e848893af)) (q (w 0x28ee19284a701f6 0xdb61b68365130d 0x29be18f85cb0681 0x157a538c4a713d9) (w 0x133c2c04a7392c6 0x13542e386b294eb 0x29e618b85b894ef 0x9e453dc4030afd)))) (q (q (q (w 0x29fe44e814894fb 0xf82540c3f50abd 0x2a0e02b86f18de2 0x2a1602b83f50de1) (w 0x29d613c840314e9 0x28ea543c50105a5 0x225a544c53f074e 0x44c3d2489784f2)) (q (w 0x277c19f874b063e 0x276620489d89517 0xf7a546c6710905 0x23f42434a8f86c6) (w 0x16cc46d83de9523 0x174246dc53f074e 0x121a2e8c53f074e 0x16443da4a938d26))) (q (q (w 0x3ec54885b6952b 0xf9254bc3251523 0xe9c2414a998cfa 0x2a7643f833e9537) (w 0x19e41ef4a9f828a 0x5143b54aa18ab6 0x2a3e54784569547 0x116a552c2270aa9)) (q (w 0x9e44564aa78156 0x2aa633086bc915b 0x87c2a586610d99 0x2aae20689dc8d9b) (w 0x240254bc4a7152d 0x16d2556c5490a8e 0x14fc2ad4aaf9232 0x159c53186749563)))))))) (q (q (q (q (q (q (q (w 0x512531c4a70ae2 0x3bc24b4ab381de 0x124255bc3a1156b 0x100c22c4ab98742) (w 0xd0c2e585609577 0x3d42538486957b 0x2b06053813c957f 0x102a561c1791381)) (q (w 0x100c54d46838d06 0x2b1600883709537 0x1162563c8dd0989 0x19543404ac98186) (w 0xf7c3338ac49597 0xcfa566c60b07c2 0x24642d94acf82fe 0x2b4e29f85b295a3))) (q (q (w 0x115a50cca190e55 0x120c56ac3630806 0x106422b4ad790ee 0x152e365854a95b3) (w 0x3bc56dc403090d 0x28660bf8a1895bb 0xf7a56fc3730a0d 0x29da562c3e1158a)) (q (w 0x120c2948011012a 0x1c0c1ef83e10912 0x131434f894111e2 0xd445624a77874e) (w 0x16fc34286670816 0x44570c095000e 0xf7c1f084890906 0x131434f894111e2)))) (q (q (q (w 0x2b9626c853295c7 0x116a573c37308b5 0xedc1ef4ae9818a 0x1a6c25943bb8776) (w 0x44424b44b38cba 0x2bae1d483de8d37 0x2bb61e083b70a51 0x1afa577c41313b9)) (q (w 0x44425f4af18b92 0x233c2634af3934a 0x2bca57bc5b715eb 0x27341d8835506ae) (w 0x4444d24af38826 0x2bee1d8849695f3 0xd542aa4afd8236 0x2b9429d86a7044e))) (q (q (w 0xe442844aff89b2 0xc745614b018a1e 0xc4c15582929587 0x23b40a24b03862a) (w 0x2c1e0878312960b 0xd8c2834b098422 0x275e4eb87a69617 0x275a586c3170b6d)) (q (w 0x1c2c3a587a702ea 0x2c3e2a3855a93af 0x2aea588c28f1255 0xa3c1694abb8156) (w 0x2aee55d84869627 0x1b92549ca930289 0x12d41b04b158b92 0x4344dc4b17896e))))) (q (q (q (q (w 0x5e40c0874b0e16 0x2c660ae876b0f4e 0x14cc29d83d31549 0x2c6e2c987ba954b) (w 0x2c762f1861f03f5 0x1dac57dc11715f5 0x2c5c031818e963f 0xd8c22d847108ea)) (q (w 0x55445c805107c6 0x1e8c08b80c70f66 0x132434f89410b2a 0x1dac3dd87b907e2) (w 0x2c6c3d58b1f0936 0x5f43854b1f8f5e 0x23540ab872b00c6 0x2c7a385c15d0ed6))) (q (q (w 0x247246ac7af1632 0x1eb258ccaeb0cde 0x2aa428c48d591aa 0x2c7e33c855e9553) (w 0x14443a8b2187c2 0x5540ad83a1030a 0x1e9a591c10d092e 0x1a8448c85b912b2)) (q (w 0x2c8c3a584af0992 0x16543d587a3018e 0x1ee41f8853f0b26 0x1dac3d687bd0f6e) (w 0x132446785b89647 0x2c9e2578325164b 0x23543d78b230f75 0x1eac50c87a69647)))) (q (q (q (w 0x1ebc3dd8b230b26 0x2ca60e185089647 0xb6416b82a90529 0x2cb622f84ca9657) (w 0x1d2a597c3f10f71 0x7e41bc8b27162e 0x14ac35f861f0a32 0x161c2b285c90bc6)) (q (w 0x16cc2dc81d50432 0x1ecc29f855b0abe 0x1a7c38187890f62 0x1a8448c86a512c6) (w 0x1c2a598c49b0992 0x164c3dc8b31022e 0x1edc3b584f1165e 0x116a599ca950f7a))) (q (q (w 0x2c8a59ac37308e2 0x1ebc3dd88d51666 0x14453448d58f5a 0xd82534c15b08b6) (w 0x2b7a591c47108da 0xeac5284adf8a36 0x29463d98adf06c2 0x19243d2853d164d)) (q (w 0x125c34d874b0236 0x1ecc5558a510762 0x1eac3d783f10f5a 0x1ee43d3816f0b26) (w 0x1ef446a87af0f76 0x12a423084c48c93 0x141c1c78a4a94a3 0x11e423b83609667)))))) (q (q (q (q (q (w 0x1eec3248a94966f 0x10cc1e688788c93 0x2ce60b787a690f3 0x2a3e1d0848d151d) (w 0x28fc18f8a331481 0x14c42aa85b912da 0x126c3de853d07a6 0x15a42db4531954a)) (q (w 0x8443d2831f05fa 0x2a3c298853703de 0x24642c987ab0f4e 0x1a7c35085cf1282) (w 0x1eec59c84c90d56 0x1ee41f8849b0f7a 0x95401a80808a63 0x62c4eb89590682))) (q (q (w 0x1cac29b81690f4e 0xeac1e983d5096e 0x1eac32a8b2308ea 0x21e426285930d56) (w 0x1eec3d9853108be 0x1ee41f8849b027e 0x1eb446a86490f5e 0x192618f833e8a63)) (q (w 0x157c1c281d51551 0x140c16b49d78ab6 0xeb434d4a3388b6 0x25642578b24947f) (w 0xd840b78a3f0e96 0x1eac5558adf0f4e 0x1ee41f8853f0b26 0x29063de87bb0f66)))) (q (q (q (w 0x284a555c31f0681 0x117c1b1844f1572 0x1edc26f8a409573 0x1ebc3d687bb152a) (w 0x1ee2520c53111aa 0x13c45978b391662 0x2a543de87b70f76 0x1eb42988a410f76)) (q (w 0xc3a298c8d50f5e 0x144428342938526 0x116456e8a6891ab 0x2c244ac4a41818e) (w 0x2b763de85b9062e 0x21da55dcabb0289 0x1204592c45706c6 0x84429b4b318806))) (q (q (w 0x1e9456e853d1673 0x2cc424183a10202 0x1e8c520876b1576 0x250447889190b2a) (w 0x1aac34f86a1113a 0x1e9c1f88a190992 0x1eec58d87ab0f72 0x1ebc29887bd0942)) (q (w 0x2c6e15b858e95bb 0x29064a088f11481 0x121a598c02101d5 0x2cf61808b3b91ea) (w 0x2792537ca6f0ac1 0x1b4c2b28b3f8e06 0xfc429f855b1472 0xe9c3dd85110f72))))) (q (q (q (q (w 0x28e629884a10f6e 0x14a22e6c3e70b99 0x19ec3618b418aca 0x141c1b188db10ee) (w 0x16441f8853f0f6a 0x1ef42508a390f72 0x1edc1d384df0f76 0x236e3d7853115ba)) (q (w 0x2824ecc40513b1 0x50406e80d9053e 0x2ac063876b01ea 0x2ac0638aa28283) (w 0x24741bf81409473 0x16ec22e85b70bca 0x159c2028409000e 0x120c1b180110806))) (q (q (w 0x24641ef83e113f2 0x1a842f7894111e2 0x1ec426286ab0d3e 0x1eac25087890f52) (w 0x1eec2ca87a30b26 0x145c1c5414188be 0x19742f1801906d2 0xc840fd861f0b82)) (q (w 0x16cc2db83030a92 0x101420485710902 0x1e243d487b10ace 0xc7c4e04019874e) (w 0x6143d3887506d3 0x1dac06381550e16 0x3bc07d81010e96 0x16543d18019090e)))) (q (q (q (w 0x1cac3d98b23076a 0x1eec2c987ab08ea 0x23c435585cf0d46 0x131435089190d3e) (w 0x236c22f85310942 0x117428285328033 0x16cc51c853d05ae 0x1eac20185670902)) (q (w 0xe842ca87a30b26 0xc4c29e8a7886ff 0x121c07782110a6e 0x640bf87a506fe) (w 0x22742d587b90f4e 0x246434f88f10d56 0xe8422f84c50d42 0x2cbc0a083a70f6e))) (q (q (w 0xed423a872b0942 0x1eec2c987ab1646 0x6629888db0f66 0x1ef20a0c8f30911) (w 0x1eec54a87af0032 0xdfe07781548033 0xe3c599844f1399 0x15f21c5c88b09b2)) (q (w 0x23c424144058b4a 0x1314299869f0742 0x1ee416a83f10af2 0x1e8c22f84a10b56) (w 0x114420186a70b32 0x165c3d58471139a 0x642d3838b0f6a 0x1eac23889cd141a))))))) (q (q (q (q (q (q (w 0x169c1c587b50b2e 0x1a9c52e438b8032 0x1e92240c4d90a36 0x2aec07781011442) (w 0x23c428bca410ed6 0x1324355869f113a 0x1ee43d383f11432 0x1ef4250838b0032)) (q (w 0x12043da85990f46 0x12043da8a230032 0x25f42db44818032 0x23c428b80188a63) (w 0xdcc3538a5a8a2f 0x1e8c2cc87b51116 0x1aac34f889d0a2e 0x145e00c8a190992))) (q (q (w 0x246435286d31405 0x19ec33e89410a7a 0xd8c1d0887714ba 0x1ed444584d915fe) (w 0xfc428b87ab0b2e 0x128424087b90f4e 0xe2e3de838b0032 0x2bfa240caf315dd)) (q (w 0x1eac2cb87b50762 0x1ebc1c587ad0902 0x14fc51e438b8032 0x2cbc571448187e2) (w 0x642b187890f52 0x13cc59f869e8a2f 0x16961f88481098a 0x1ee22f2c31f1105)))) (q (q (q (w 0xe9c21f85170b4a 0x145e250845f0f6e 0x12841f8853f14ed 0x145c3d585970f72) (w 0x158c3c487a90f7a 0xe2c3db87af0032 0x111c241451788be 0x1a7c4a088f110ee)) (q (w 0x13222d2c3f1098a 0x23c456b46a39386 0x1c2e34f86a79282 0x1e9c1f88a190992) (w 0x12843db83a70f72 0x2a3443b48838f7a 0x1ee42d284430882 0x1ef425088830f56))) (q (q (w 0x1ebc28b87b7074e 0xd4428c45178716 0x1b8435c84f10b12 0x15ec30485d309b6) (w 0x7542c182a70432 0x24642af85b30b72 0x131435286a112c6 0x158c1f8853f0902)) (q (w 0x1e243d887b90b4b 0x64209845f0f6e 0x12043dc48838f7a 0x230c2dc44818a22) (w 0x1a8438189190a56 0x169426285790d3e 0x1e9c26783f10a7e 0x1ef42408b330f72))))) (q (q (q (q (w 0x643db87890f62 0x1eac2cb87b508be 0xe2c28b87ad1106 0x2ac22e44818f5e) (w 0x3bc22f8ab9142a 0x1dac0b48b2f092a 0x11d424a872b021a 0x196426a48838826)) (q (w 0x2a844f283650cb3 0x44409a43658a7e 0x236e46e86c69187 0x132a4bec1110929) (w 0x237439589cd82fe 0x27941b086c708f2 0x44424b83a1075a 0x1e9c267897d0856))) (q (q (w 0x1ecc1f885a71666 0x165c3da845f0f6e 0x12bc3a588830f56 0x145c3d684810936) (w 0x1ee400c87af0716 0x4444ac44818f7a 0x246454785b9134a 0x132434f86a11282)) (q (w 0xfc429f87a71432 0x1d2e577849b0f7a 0x1ee2441c3cd06c1 0x16e23a5c7b70e96) (w 0xe8418f84910936 0x133c14789e50f4a 0x167c3d3857b0afe 0x246436987030032)))) (q (q (q (w 0x14fc1f8855b0daa 0x27324acc5110f72 0xbc439587a708ca 0x280e543857c939b) (w 0x16e417f849b1569 0x9e414787a5063e 0x27342cf87a71406 0xd841da83650742)) (q (w 0x246452889590822 0x1b542e7870311ba 0x156c36f86d30dba 0x146c3dc83f10a7e) (w 0x1ea43d887b30a22 0xd963da80190ac6 0x1e943d9c28f0621 0xcfc5458317063e))) (q (q (w 0x1e9c355817f0caa 0xb6c17889cd0e56 0xe944eb472b8032 0x25044b1887712b3) (w 0x1bdc37e84610886 0x277424d85b30b4a 0x165c3c487a90f62 0x1edc29f83f10f56)) (q (w 0x29444ac45a58b06 0x258c46e8877089a 0x1bf437f89410d12 0x1a2629f83f10dee) (w 0xc5c18f892b0f49 0xd8c05586890b6a 0x15cc2bb850705aa 0x160c3d385a50806)))))) (q (q (q (q (q (w 0xfc429f872b0b5e 0xd943da87a90f62 0x1eac2cb859b0f46 0x1edc3de80190e96) (w 0x145c3d684810f72 0x2ac200cc7af0716 0xa342bf436587e2 0x10542bd438b8b1a)) (q (w 0x145e1478a448903 0xf8a2d2c4d915bd 0x6140ab46898d02 0x9ac2e9862e8e57) (w 0x18be16d85ae84d7 0x125a3a5c9c30abd 0x4040a54789962e 0x99413385c88f4b))) (q (q (w 0x1ec605e81488f5f 0x16223dac2990c61 0x26b2371c6610dc6 0x2c542c447b7878e) (w 0xa9c21186e28f73 0x1ef608d8a20854f 0x16ca4acc40f1449 0x55a153c5b9054e)) (q (w 0xaac14849cd8076 0x26c61e389b093af 0x280e2ad89c30995 0x70a506c42b0831) (w 0x270c2b04a1983b6 0x28e61fd84bd1447 0x12f251ec8f50601 0x132a3a5c3fb0e96)))) (q (q (q (w 0x3040ac4a239446 0x29de4b18a069483 0x14aa53cc3f10ac1 0x3ec2434a8783de) (w 0x2a3646e8a0a9517 0x55a547c4af1415 0x2a8e0318a958212 0x5bc386874d0eda)) (q (w 0x2ad60ae818102f2 0x1efa55cc3f10fa5 0x1f5a55dc3170626 0x23641274ad78942) (w 0x2b7612a82610f46 0xc4a1b4c4a106d1 0x8443e84ae38416 0x1efc29f81150626))) (q (q (w 0x157c18b89eb0fae 0x126c2db49eb8682 0x18c424b85690fae 0xb8c07d80f70f8e) (w 0xc7419f830105fa 0x61c3df874d0e5a 0x1c340ab820b030a 0xd401c803d0f46)) (q (w 0x9a4132826703de 0x24644f58add04c2 0x1a8432a85cf12c6 0xfc426586ab0d4a) (w 0x27ae3e980f78f96 0x1094150808b013d 0x121c0e8821b01a6 0xcfc1a081250246))))) (q (q (q (q (w 0x1a7c32a85fb11e2 0x1322045c31d0d56 0x27ac045809f9572 0x1d343df87c70946) (w 0x3bc0848115022e 0x184a045c7cb0f16 0x74410d83bf084a 0x1f42069c1250246)) (q (w 0x86e29e853f0a6e 0xa861a08aab1575 0x1f4c3eb821b0da2 0x8f2212cab504be) (w 0x195448782a103de 0x184e13187d28543 0x126c25084970f8d 0xf8c22184ca8da3))) (q (q (w 0x2aee34086ab13d7 0xcc3e483f30849 0x28d2212c037006a 0x18c3864a35895e) (w 0x12bc4e04425884a 0x109446c4add8656 0x236610687d0884b 0x1322212c4250f81)) (q (w 0x2ad415086ab0da2 0x117c1b18a588543 0xc52368c45908ba 0x2aac3e04af3841a) (w 0x12844708aaa95ff 0x22a597c7d7162b 0x14ea045c7c1156a 0x22c3e44ab589b2)))) (q (q (q (w 0x2cce19285b88117 0x86a59fc3a70911 0x86e3d1853f11b2 0xc5246cca2b1555) (w 0x12bc4714a2b8422 0x1c343a68b4384d2 0x2d160ae81870306 0x7441718aad0b71)) (q (w 0x195448c833f0682 0x1f0c26486ab0d42 0x1cb40ae87cb0f16 0x55c3e087c9168a) (w 0x11a423384250116 0x1f4c0ab8b450e5a 0x1f0404584250f92 0x2d162e589a6955b))) (q (q (w 0xec413487d10682 0x1f1c0c284970e1a 0x126c25784a10e9a 0x55c0ae80f7155a) (w 0xfc43e084250116 0x3de3eb87c90fa6 0x1e8c30980590541 0x1c3401e820b07e6)) (q (w 0x1d343df81850626 0xc5c3eb832b063e 0x55c3e087c901ee 0x16e207bc4250116) (w 0x3f42e342a1843a 0x184e193833e884b 0xc9c19f82a30b6d 0x95c12d85c2955b))))))))) (q (q (q (q (q (q (q (q (w 0x2d2607f85c4968f 0x121626488f30909 0xcfa561c4a31585 0x6825a5c31905c6) (w 0xc525a6c25704b6 0x2d461898b4f8556 0x28625a9c7cd035d 0x133c46a4a19848e)) (q (w 0x10d4215857a91ab 0x2d56107803e886b 0x13125abc20d0625 0x10d20a0c1010282) (w 0x10ac20a443589b2 0x2d6e34f888e96b3 0x27525aec0970c61 0x233c2da49d58ac6))) (q (q (w 0x6f42844b5f8996 0x2d8e1d3852e96c3 0x131c5b2c8f30905 0x250e4a183e096cf) (w 0x1f404081e513cd 0x7ac1ce89f693cf 0x7840e34b69810a 0xa342c6857c96d7)) (q (w 0x2dbe0de824c96db 0x1ce25b8c0f5028d 0x8fa5b9c2e108ea 0x18b411f4b758362) (w 0x269c0fb88a28c5b 0x26464c883409147 0x8a45bbc2ab0669 0x125c216888296f3)))) (q (q (q (w 0xabc14848838932 0xdda5bdc5810af6 0x2df622e8459071e 0x16025bfc4130b01) (w 0x2e06209857b055e 0x16025c1c2171311 0x2e162098b810522 0x2aaa581c20b1605)) (q (w 0xb5a5a2c269168a 0x7840e14b878382 0x1cda5c4c5070a1e 0x2dcc3e44b8b82fe) (w 0x2e361e9855496e7 0xd8231fc63f05f9 0x270c2664b8f86e6 0x98c38744cd934e))) (q (q (w 0x2e4e30d85c29723 0x8ea5cac26114d5 0x16411f46258c4a 0x89c118803e972f) (w 0x2e6e11785549733 0x28b420b842d092d 0x2e7624d8496882f 0x125c24c83d3131d)) (q (w 0x26c0914b9f8a6e 0xf2429d409b81f2 0x165c3fe40f98a6a 0x208c2cb885c8793) (w 0x16403087089743 0x2e962cc87c09747 0x166441e4ba78ffa 0xdac1f14ba98f92))))) (q (q (q (q (w 0x2eae1fa856086d7 0x166442e4bad8e32 0xfc45014baf8fa6 0x2ec61fa87189407) (w 0x250e1f889430995 0x1d625d9c26112b5 0x5b43884bb58656 0x1dfa5dbc7f70ee2)) (q (w 0x1f125dcc7750b2e 0x2ef62cb8bbb8b32 0x2ef440f859b0f9d 0x1ddc08a8154977b) (w 0x2efe0ae873702d2 0x5a43c3810b02a9 0x128425187450ece 0x1314265815d177e))) (q (q (w 0x3cc3b14bbf87e2 0x131a5e0c7eb0f06 0x2c44ad4bc3895e 0x1f1c2cd8816978b) (w 0x2f262cc877e978f 0x16643eb4bcb8eda 0xf825e7c861179b 0x2f4e3408bd187e2)) (q (w 0x3e429a8b9b0625 0x2f5603087709737 0xe8429e8b1f10ed 0x2c7e1f8853b0a6a) (w 0x2f5e0fc85c50c41 0x6ba5ecc855035d 0x46418a4bdb8fca 0x2f7e019824e97bb)))) (q (q (q (w 0xc4a5f0c1150625 0x1df40d74be397be 0x269c33c83e097cb 0x1fec0d74be7874e) (w 0x2c06580837497d3 0xc3a5f5c4d90a11 0x7741264bed8562 0x10b420a4bef83c6)) (q (w 0x7fc44c831297e3 0x2fb61548bec97e7 0x2fd625084a30ecd 0x15825fbc1150fc1) (w 0xfc426546a38d46 0x2fee4cd815a97f3 0x13525fec94107c1 0xf7a5ffc5c90d66))) (q (q (w 0xe9c1f04c01874e 0xd8c54c86949807 0x4641894a998906 0x1d5c2578836980b) (w 0xd41894bf597ea 0x2692603c11502ae 0x160c53d4c09806e 0x25a65fa896894f7)) (q (w 0x1162605c53f0f01 0xec434d4c0d8192 0x1ddc608c747181f 0x304e24d84a1095e) (w 0xffe1ff83550801 0x7745f7803504a1 0x2c00f440183c6 0x1bc26583e3070e)))))) (q (q (q (q (q (w 0x3ec59d400b87e6 0x2cee2ca876c803f 0x16443bf4c158f0a 0x30660898494982f) (w 0xa1260dc37715b1 0x186431a81b9033e 0xc0400780930b8a 0x18f411d823d05fa)) (q (w 0x7dc19e864b111a 0x18d60fb852a833f 0x222a60ec4a10eed 0x142260fc39b071e) (w 0x4ec3a34c218a3a 0x155451d8231045e 0x1052611c7870a7a 0x239411f4c258762))) (q (q (w 0x1dc41308b1e984f 0x95403f4b1f8ef2 0x30a6120823b1746 0x2e8c1f183f50f05) (w 0xb5a615c07f0e12 0x2c7c3b54c2d8b52 0x8ac4cb8363049e 0x136410487830a6a)) (q (w 0x844513876e963f 0x14f407c8c1303de 0x29742aa87790ee2 0x1e1c26c8279163e) (w 0x30ac4728c28944f 0x25bc3b581db03be 0x89c107802f17ca 0x30923b5c1b103de)))) (q (q (q (w 0x14ec07c836106e6 0x289c37785810efa 0xd8c3b5496f89b2 0x142401e8ae5132e) (w 0x25bc1048be50a3a 0x1364513857d0b1a 0x2e245188be48ed7 0x143c0f0820f0412)) (q (w 0x25be3b5888b09b2 0x146c1b089591219 0x25bc07c876b1116 0x308a513c77d09b2) (w 0x289c147876f0076 0x15ec20884310eee 0xd842c586ed0dde 0x1dac445877d0a36))) (q (q (w 0x14ec1d080f90a6a 0x219a3b5c4d912de 0xe44517496f874e 0x119439f4a2788ae) (w 0x11944214b1f907e 0xd41264c138e86 0x309614a82d29847 0x22fa614c37708b5)) (q (w 0x308c12848bf841e 0x30ae3b587849847 0x7841284c2f8efe 0x45445c41e183ce) (w 0x30ce034895c9863 0x30d624d849512d1 0x185430580050371 0x73c28c86b70d72))))) (q (q (q (q (w 0x6043bc400589c6 0x14da45bc8b70e12 0x28c0764c3783de 0x30ee03081489873) (w 0x30f618e817911c5 0x2c6a61fc45116b1 0x13ac2904c41886e 0x22de45b8bb68a43)) (q (w 0x1b8a341c3490d05 0x64c5eb46e389ce 0x2b760bc8adc976f 0x1f9a531c32514c5) (w 0x87c4804bd78b2e 0x2dae2818b6a9887 0xb52622c3f30e49 0x100c5be4c478556))) (q (q (w 0x1a8448c89a29893 0xa2c1008be89897 0x313e0b98750989b 0x2f42628c03917bd) (w 0x1a454a4c538742 0x26ae03489aa98ab 0x55262bc57909b9 0x2bc428c4c598182)) (q (w 0x316e14584de95e3 0x155262ec28b05a5 0x143a62fc53501f2 0x15e424c4b019602) (w 0x137c5804c6189be 0x3196101824c98c7 0xb521cec39d0051 0x76c5894c67818a)))) (q (q (q (w 0x177c0374c698a2e 0x31ae27481ae8bbf 0x163a636c289035d 0xfd43914c6f885e) (w 0x31ce4678a0a98e3 0x282a63ac4130af5 0x31de2578c4b9896 0x125a63cc0af0b8d)) (q (w 0xec45164c7b8226 0x268c36089a698fb 0xc4c1988c6c8d83 0xa241864c7f862a) (w 0xa3c187430d865e 0x11741c789ac9903 0x23745fc438f88b2 0xa3c144858e935b))) (q (q (w 0xc5401988989907 0xc36087830c990b 0x1b02642cc85061d 0x8ac29a4c8787ea) (w 0x98c3844c8998be 0x323614482d29917 0x31b2647c1c105a5 0x324616a82d7037e)) (q (w 0x29ee2438a7b0b6d 0x324e3c2876b0f01 0x31aa64ac0c7170d 0x31aa64bcbed17de) (w 0x269264cc2eb05de 0x52264dc039007a 0x13d45d54c9d8896 0x404301894b12c6))))))) (q (q (q (q (q (q (w 0x252e02b83f51162 0x1f5464fc5910f9d 0x328e2c8882e9943 0x22c4652c0f30ead) (w 0x16443f34ca7828e 0x32ae1d388289953 0x216a656c4fb07c5 0x32c64328caf8b22)) (q (w 0x2d4a652c1011949 0x7bc1264cb38b2a 0x16542cc885e996b 0x2c439a4ca19942) (w 0x166440f4cb7817a 0x32ee2cc873c9973 0x1f1a65ec599105d 0x16543e44cbf8b2a))) (q (q (w 0x3ec08087469983 0x331607a874e9987 0x1cbc3b780b30fb9 0x1cb405987c4998f) (w 0x300c3e84cb7996e 0x332e41d81ae9993 0x6ba666c92f0479 0x23941f04ccf9092)) (q (w 0xe8429648e5847a 0x273c1c7849499a3 0xe6c437438f8826 0xe54437439b8722) (w 0x13fc5134395871a 0xd843db86ed10de 0x12544e789a50736 0x184449439b8826)))) (q (q (q (w 0x1841f24cd39416 0x14ec62b831499ab 0x315e516811b0422 0x320266bc5a313fd) (w 0x1843bc4cd9840e 0x33760f7823a99b7 0xcfa66fc2610681 0x16d2670c2e102ce)) (q (w 0x1acc2c185c90a92 0x338e26781970afa 0x1552672c1fb05f9 0x73c28c4ce787ae) (w 0xbac0644ce989ee 0x1844af4ceb85e6 0x1e9603087a499db 0x4dc099804f0971))) (q (q (w 0x16542cd882499df 0x268443a880099e3 0x219c45d87fe99e7 0x33de29f863499eb) (w 0x20403e81e504e1 0x33e6147857e83cb 0x20267dca3d0911 0x205a67ec2310456)) (q (w 0xfc44114cff874e 0x340e03181589a03 0x12a43304d058182 0x271e19389c69a0f) (w 0x1f741068c8917c5 0x2a52684c317063e 0x1dd438a875500ce 0x5740b7818102f2))))) (q (q (q (q (w 0x1dd46828714952b 0x34160ae816f0302 0x2c3a680cd010ac1 0x8bc5f14b0f87ee) (w 0x83429a8c5f1912 0x33460f78cd09a17 0x1dd2686c7af0dc9 0xc5c0ae816f180e)) (q (w 0x172c687c33d0686 0x343c3ee4d118aba 0x42c4dc4d0f9176 0x13cc6804d138eaa) (w 0x19444b188231032 0x1cd46828bba9a03 0x2eee4138aab02fe 0x68c62f803d18ad))) (q (q (w 0x162c20a4d158a2e 0x1f144ff89d31a2a 0x1f74685859912c2 0x340468782db1776) (w 0x1fcc40c84f1099e 0x2baa5ddc821104e 0x34062da84a10aae 0x1ebc672829d0b6e)) (q (w 0x1ac4359866d0c46 0x65c27984f9161e 0x25042c8891912c6 0x192c32686510c7a) (w 0x99440c87931036 0x1eac68587dd1a12 0x1fcc4118bbb04c2 0x345641384cf1042)))) (q (q (q (w 0x1bdc5878d011559 0x190431e89630cfa 0x1ebc14c82a319ca 0x1ac4359866d0c46) (w 0x164427984f9032e 0x2a543ee8d15067e 0x9943d58d091a16 0x206c4108bbb04c2)) (q (w 0x1fcc40c84cf0f26 0x268a0cbc823104e 0x192c18f8aab0986 0x190636989a70dee) (w 0x1cd2336c3f1134d 0x1f72587c17f1a0a 0xd0455583171622 0x157436f8655161e))) (q (q (w 0x20642cc84f30f8a 0x208c413853f0fe6 0x2c3e0cb84d1104a 0x2eee25584a90cc5) (w 0x3406328896306c9 0x12a41518d0d0b11 0x237448c84c90b6a 0xfc42ad86dd0daa)) (q (w 0x14fc3c9881b067e 0x9843d58d01152a 0x1f741058be29a0b 0x13cc6828317063e) (w 0x2c3c12a82610f56 0x1fcc40c819709a2 0x317a0cbc823104e 0x339417e821303de)))))) (q (q (q (q (q (w 0x2c3e1d8853a89a3 0x341a686c1fd0475 0x14f452e4d078956 0x235a68bc5b51a2b) (w 0x80c29a48d78212 0x72429e8d199236 0x160c2c68ce30b6a 0x2094307857d04f6)) (q (w 0x208c26882790ade 0x208426787931036 0x134c35986230cb6 0x2464325863d032e) (w 0xbf2268c7ab0c9a 0x133c2b78565132a 0x193448c864b0c7a 0x7bc0d48c5e932b))) (q (q (w 0x15f413c82fd0522 0x6c466e853499c7 0x167c2da85090a7a 0x183c15d8ce30b06) (w 0x24642688995104a 0x192c326888d0c7a 0x196c410881f099e 0x26563ee819709a6)) (q (w 0x7c431fc63f0475 0xb7416f82bf0b92 0x1dd43aa88d7057a 0x5bc0bc87350f56) (w 0x2aac0ae817f152a 0x1f7418f89951a1e 0x134c35987931036 0x246a0f8c819032e)))) (q (q (q (w 0x343410381b11842 0x133c29e85490a6a 0x1acc3118821103e 0x208c17c819709a6) (w 0x157c1fc8d06932b 0x1dd468987149a37 0x5740b7818102f2 0x2c2658487549a27)) (q (w 0x344c1a083170656 0xbac1448a5e9a3b 0x16d42a489951a1a 0x188c2ca85650f8a) (w 0xbe40cb84d30d66 0x208468587ab1046 0x346c2dc4a5f899e 0x297c4128b6d132a))) (q (q (w 0x201c4118d0b0f56 0x1ac441084cf1036 0x323252fc19709a6 0x14243e289950b52) (w 0x73c0d881b31a22 0x1eac2e48d0d039a 0x208c68583270652 0x223448c896314be)) (q (w 0x3474325864d0ca2 0x206c40c81f105f2 0x208440f84cf0f26 0x65c26986b30c46) (w 0x342c13087aa8367 0x98441141f19046 0x13460d9831f09a2 0x7044cac5631849))))) (q (q (q (q (w 0xb6c16e87c50c1e 0x1eac14b8a95067e 0x206441182610f5e 0x297e40f87931036) (w 0x235e3ba88d70ea9 0x1f7418f84d114bd 0x1acc32d81b303e2 0x65c267882109a6)) (q (w 0x7c60e08c228367 0x15741fc81d715e1 0x1e4c40d8d0f134e 0x3c0dc44d18a7e) (w 0x1962269c23b047a 0x12ac254856507f2 0x258c4d185b5134e 0xd0432686511232))) (q (q (w 0x206c4038a95191b 0x34460d9853f032e 0x12a42b283850cb1 0x268c2da84cb0956) (w 0x340448c88dd0ab2 0x206c403864d0ca6 0x2ffa32cc53f032e 0x132a5ffc5650546)) (q (w 0xfe61fc855b070a 0xfe45dd860b14bd 0x237450584ab0952 0x16d437e86ff12c6) (w 0x99c32c833f17fe 0x206454a8d1104ca 0x65c3c9881b100e 0xc7c0d988230a7e)))) (q (q (q (w 0x171c3084a5f8fba 0x3c2b782c30126 0x22d411d82fd0602 0x2064320888d0c7a) (w 0xc7c0cb8793100e 0x1eac0d981f704c2 0x3e41187dd14be 0x15be32889630cd9)) (q (w 0x27fc3e2466d9032 0x15945ff882505be 0x133c3c9881b0b06 0x33441894a5f832e) (w 0x128440b8113092e 0x246452f85b30936 0x134436986d50e06 0xca43aa866d1a1e))) (q (q (w 0x19b618b83270656 0x14fc0cb88191a22 0x1b5600781b31046 0x341c35e8519142d) (w 0x258c46e8a0b07f2 0x297c2da86fd0dfe 0x206c4038659067e 0x99c13281b30a7e)) (q (w 0x3c36a88191a26 0xb4a32cc823032e 0x70452fcc6d0b52 0x16543e28a1d1196) (w 0x1ebc0ff86b309aa 0x196418b832717c6 0x207440d86d504aa 0x65c40f84cf0f26)))))))) (q (q (q (q (q (q (q (w 0x323232cc00f1046 0x2064689866d0a7e 0x14fc0cb881b100e 0x1eac130800f0366) (w 0x1cd2007c8230cb2 0x5bc0bc817f11ae 0x3c413419782ba 0x144468a855c801f)) (q (w 0x3c3f941b38a12 0x6ce0e081b2801f 0x163416981bb1235 0xbf413c857d0b46) (w 0x314a32cc1ef0406 0x3224127853b00a2 0x6cc40f89610cb2 0x194431e894112c6))) (q (q (w 0x34243ee83410c96 0x206454a88271a16 0x19660e08b008367 0x3212336c56f1555) (w 0x6ec48d86d58416 0x2db41478cd705a6 0x207c33687dd12c2 0x2a540d988210cb2)) (q (w 0x6ce3f98819104e 0x142429e81bd1a31 0x160c2cf858d0b6a 0x1664678881f19c6) (w 0x192c326863d1232 0x342c68487dd0682 0x206454a88270f8a 0x209c33688188e6b)))) (q (q (q (w 0x15be2b783408cdb 0xcac189810f0ea9 0x14ac0f7856f062e 0x14fc54a88d7801e) (w 0xca45784bff8fba 0xfe42ae82df05ba 0x23743698d0f0682 0x1b2436387030caa)) (q (w 0x1e4c40d84f117fe 0x19b465c853f152a 0x209c54a87351042 0x1fcc0d987c51032) (w 0x13dc284881e8367 0x29e439ac1b10a22 0x194444689630476 0x14f429a81ef0c96))) (q (q (w 0x6c4589896097ff 0xaec446823b09a6 0x29de53b865098a7 0x3bc08989f9102d) (w 0x206429d8b9b0742 0x170c30a8c52990b 0x32140f7823b039a 0x1e4c40d888d11e2)) (q (w 0x108c2634c5385b6 0x68468386610b66 0x15742af81d707ee 0x1a7c36986f707f2) (w 0xca43ee875518a6 0xd0455583270656 0x65c68a8a771a1e 0x1e4c40d88071032))))) (q (q (q (q (w 0x6cc3f982bb0f56 0xafc5ff8d0e94ef 0x14f429a81ef0476 0x317a5ffc88d1032) (w 0x14240d181b119ba 0x338c3ee4c539652 0x1b7c32a83411a26 0x314c288859f0aba)) (q (w 0x1eac446863d17fe 0x166440f8cf11032 0x1140994bff8f8a 0xa4415582ad0212) (w 0x1d5468b85830afa 0x5bc0bc87150eea 0xd040ae8d130302 0x33c45ff864b0dee))) (q (q (w 0x1f725ffc8190f8a 0xc5c18f832b1612 0x208453b882117fe 0x33fa53bc1b30fe6) (w 0xcac18987550226 0x235a584c56f062e 0x65c33687dd0a7e 0x320246bc2bb1032)) (q (w 0x2bc411d896103de 0xc5c19383290e6a 0xd042ae83f903ae 0x243c46e86d31a1e) (w 0x1b2436387030caa 0x65c33687dd11ae 0x14fc3c9881b1032 0x6cc3d587f30576)))) (q (q (q (w 0x344c584473594ee 0x14ac3ee81ef11af 0x14fc00789e519ee 0x134419483409613) (w 0x343c3ee82dd1a26 0x1c0c32a86d30c82 0x166440c8b090d92 0x1fcc53b87350f8a)) (q (w 0x134a0d9c1b30f56 0x209a269c5c30c2a 0x2ac0a241b38366 0x28405580d68e6b) (w 0xa0c0eb81d905b2 0x1464235827904fa 0x1af42f3868d19ca 0x341c5dd860b0c42))) (q (q (w 0x15241c284af0952 0x157c26584c90a8e 0x193c2f6831f14de 0x194c46e865112c6) (w 0x147452f40a19556 0xd8c49b89510456 0x1445e883e30742 0x1f74106889f049a)) (q (w 0x206454a83f10142 0x20944b084dd0382 0x18f440e881b100e 0x2863d588211282) (w 0x151c06bc4a91631 0x157c264851309ea 0x206c4038b1514de 0x19444b1881f04fb)))))) (q (q (q (q (q (w 0x2a54555865311ba 0xfc441084d91032 0x128406b45e79032 0x132428984f50a8e) (w 0x206c40385610abe 0x194c4b188dd07e2 0xc5c1a080d78ca2 0x179c3ee820d1902)) (q (w 0x136440f8819152a 0x1eac41089410142 0x33c426c881e8143 0xea456245e78b32) (w 0x197448e86730cae 0x13242a383850952 0x2c54537855f0996 0x258c4a0881b100e))) (q (q (w 0x2aac32988dd0ca2 0x25841f88819032e 0x17b641085e71032 0x341c00286211a19) (w 0x151c2a483850952 0x15842af84cb0992 0x1944329896311ba 0x223440d88071a3a)) (q (w 0x1f7440c81971042 0x258440c85ed07e2 0x20842f387c50142 0x258c4a0827c8143) (w 0x2aac32988dd0ca2 0x20640cb881f07e2 0x20842f380a109b2 0xd0418b892a84fb)))) (q (q (q (w 0x9f43ee80d7051e 0x136440f8819032e 0x179c3e289410142 0x6cc3f988271042) (w 0x19b454a88188143 0x209c0078cf70f56 0x235c40c40d78fba 0x279429f852b03de)) (q (w 0x28406b8827001e 0x1322050c7f30e06 0xd041f8855f0b62 0x179c40c8827032e) (w 0x192c0d987f31042 0x35e05086d30d3e 0xd04193832909a1 0x209c32087dd1a26))) (q (q (w 0x13c4369864b1032 0x28406b852309b6 0x55a050c7f30366 0xf042a640d780ce) (w 0x6ce107824e832f 0x155c264427d932e 0x1145aa44d18b72 0x1d5408883b100ca)) (q (w 0x153625084af102e 0x194c48c88dd09a1 0x14f445f44d18c9a 0x153463985b90aaf) (w 0x9a438a8255063e 0x206454a88271042 0x1fcc05082610f56 0x834032824e8a9b))))) (q (q (q (q (w 0x1eac12a854d0fba 0x284134871504c2 0x25722a6c8210fe6 0x2f7c24b45e780ca) (w 0x14ac40b83a103de 0x1c0c24d84a113ca 0xc7c19f864b09a2 0x20644138a950a7e)) (q (w 0x9843d58255001e 0x3e2a687f30142 0xd441c2858916bd 0x2bc42ac83518dca) (w 0x165416e8d050f5e 0x206441387c50a7e 0x206c2788b010382 0x1eac13382650f26))) (q (q (w 0xcec19b854d04c2 0x2442268c7f30142 0x28c448d85ed80ca 0x25843e28c230376) (w 0x3c268881f0b32 0x1c5413087ab04aa 0x13463f980a104d2 0xb743d7835115e1)) (q (w 0x34142ac81f10f8a 0x209c19b833b0a7e 0x158c278800f1032 0x206c26884df09b6) (w 0x99c13282550f26 0x1fcc05082610f56 0x1c52007c54d0a46 0x9843d582690bce)))) (q (q (q (w 0x1f7405082550fe6 0x1284264400f801e 0x171c33583708143 0xd461d88c568677) (w 0x1c0c1808ab70a5d 0x3c41144d18c7a 0x15360de8c20801f 0x2eaa2a5c5e30a95)) (q (w 0x1bbc20a455984d2 0x95412744158b02 0x24644a38a7a8c83 0x19ae34f8a0a8c9f) (w 0xfec050466d90fa 0x1b9602e85ba8143 0x21c0068381130d 0x13242db83bf0852))) (q (q (w 0x48c0a38145098e 0x181446e86f7024a 0xbfc321863d0bf2 0x21e19280f3095e) (w 0xefe08084a11609 0xd04325887d14cd 0x2a3432945f984d2 0x1c5643e81468ddf)) (q (w 0xbfa3c9c4a31515 0xaf417f47ab81e6 0xfc458247c5867e 0x8ec16182fc9033) (w 0x18fa161c88d0c7a 0x192c45d82bd057e 0x16ea161c31f0586 0x12842db463f81fa))))))) (q (q (q (q (q (q (w 0x235e02d85c49037 0x157c2ae83830a31 0x1dd2488c219043e 0x22a411e491b996e) (w 0x1284080864e930f 0x299e26c8b0094bf 0x297e080890714bd 0x183253bc3a7149d)) (q (w 0x1a342354a7b86a6 0x8ac29b468d8c16 0x9842b74a958446 0x7dc17e456f863e) (w 0xbf404987b4956f 0xfb41ef4b098602 0x19dc33183a906ce 0x2d7e2508a0a96ab))) (q (q (w 0xbfa5ffc65311ba 0x21f431e8885115a 0x22b608083410c96 0x23920f4c1e91401) (w 0x2fe2500c059074e 0xac41694c2188be 0x1844584c538556 0x2d7614c8b5c98af)) (q (w 0x2672639c87d18ad 0x6ec612499d874e 0x323627b823e990b 0x32e612f80590479) (w 0x2d4a143c6e9050d 0x132a374c32f0662 0x82c58348939126 0x33460878c7e96a7)))) (q (q (q (w 0xcd266ec3630a19 0x338e1888315044a 0x2d3433083bd0b71 0x2ac5594ce585ba) (w 0x52445482409567 0x33de12880189153 0x95402881b10472 0x65404982868473)) (q (w 0x131c22488908127 0x1114549428793f6 0xf8a143c2870882 0x1a7c44e8941193a) (w 0x110c4a748918d56 0x224644884cb088a 0x622a7c54f0a6d 0x164c3b2494f97e6))) (q (q (w 0xfcc1f887209527 0x272e07a89ca99ff 0x2d22680c51d0a19 0x10dc641405b80b6) (w 0x34262cd87d29a0b 0x93a687c59b0e59 0x344e0ff8d1184da 0x2eca68bc0610ed9)) (q (w 0x6c466e4bb380c2 0x32dc05a87289a33 0x2cc61d40b5887e 0x9bc0dd82509a37) (w 0x347e2e5855c9a3b 0x21524e5c4a31395 0x1643914d218c76 0x97c02c898c9a47))))) (q (q (q (q (w 0x281e1308a069a4b 0x21a2693c3b10a6d 0xfc44004d298b26 0x34b602c87109a57) (w 0x20f2697cc170f09 0x270c5054d318b22 0x270c50b4d33940e 0x9845ea4d359416)) (q (w 0x34e61f886a29a6f 0x1c5a69dc3a713f1 0x34e269ec7250942 0x30743c34d3f84c2) (w 0x350624d813a983b 0x192c44682c7047d 0x1d8c195886a858f 0x1d8c07a88329a87))) (q (q (w 0x282c46f88a49a8b 0x1c342cc871c9a8f 0x238e19588e29a93 0x2dc26a5c49b0991) (w 0x3bc38a4d4d913a 0x40414347158c96 0x6d4613836a850f 0x309e0df8c2486d7)) (q (w 0xb5a6a7c29905fd 0xd0c6a8c1b105b6 0xc7c52f4d53847e 0x355e2cc87e69aab) (w 0x2c4a005c5d50015 0xef436645d5837e 0x24a1dec5b30b6e 0x22946a146cd864e)))) (q (q (q (w 0xec1ec4d59867e 0x12d405281349ab7 0xa1e25082869abb 0x357e15f82c119d9) (w 0x2cc2163c2c712b5 0x6441204b3185da 0x192c3e24d618326 0x1f162ff887d11ee)) (q (w 0x358e174828b18cd 0x14226b2c04500f9 0x356c09c4d6783ba 0x17042f881049ab7) (w 0x244c4134105812a 0x5e40c087068b83 0x16642ca8c2e8be3 0x12244ec84869227))) (q (q (w 0x1d342cd875493b3 0x207c2c9885e985f 0x2a4c3aa481f92c2 0x35a60848a0e9527) (w 0x11de23b80a501d1 0x35ae43384a11061 0x1ff26b6c51f06c1 0x5943a84d6f8b32)) (q (w 0x286e0fb8a1a9ae3 0x27b26b9c4a30ea1 0x23f42d949ed8946 0x35de11181ae9aeb) (w 0x51a64fc595193d 0x353434c4d7981e6 0x27b64f681651a9b 0x2a161d380f51509)))))) (q (q (q (q (q (w 0x35ee25188ed16e1 0x218a645cc8b0f05 0x1c826bec7eb03ee 0x1c3c38f87251146) (w 0x35366a68a709aff 0x1faa6c0c0610edd 0x5944fa4b919722 0x3616489876c9b07)) (q (w 0x26ca6c3c1b103d9 0x132a4d9c1ef0a7a 0x1bdc4d14ccd999a 0x1d040bf88009b13) (w 0x5bc0b487309b17 0x5bc0bf87289b1b 0x32ee65d872c9b1f 0x6ba6c8c851035d))) (q (q (w 0x16443fe4d93905a 0x1c6e38d81ae9b2b 0x365e55a822715c9 0x366643584af0ec5) (w 0x366e3a28465104d 0x20ba00ec01d01b1 0x218206cc8170b2e 0x1c5a40bc8270b2e)) (q (w 0x2d645264d9d80b2 0x1cdc25087449b3f 0x1ffa6d0cd3d02fa 0x368e1d083a71b2e) (w 0x1a4e0a38693167d 0x4cc09c8439014d 0x369667f86d08873 0x22a26d3c50508b9)))) (q (q (q (w 0x3bc50a4da980c2 0x36b61f987229b57 0x219a03cc07907b1 0x309a6d7c7ef03ee) (w 0xfc44494c27834a 0x164442e489380c2 0x2ff26d9c8691b63 0x14ea5fec69f07e6)) (q (w 0xfc43c14db58422 0x36e64d686c69b6f 0x8fa6ddc453137d 0x1b4c4878941195a) (w 0x98c5d58cad8dbe 0x36fe1fd89a69b7b 0x1d5a51cc2631471 0x34e26e0c9f5110a))) (q (q (w 0x79c2844dc384aa 0x230411e4dc5837e 0x216c2cb88209183 0x1d0423288229b8f) (w 0x1c1c1fd87629b93 0x37364d188329b97 0x373e3af85970ea9 0x1f7639784650fb9)) (q (w 0x1d526e8c53f164d 0x55a3aac72708ca 0x37560318dd3822e 0x154c2a883cf19f9) (w 0x273603189cc8aa3 0x56267ec593001d 0x37660318dd7818e 0x104c08b863b071d))))) (q (q (q (q (w 0x2041cc80288c77 0x4240aa439980f6 0x377653281549bb7 0x7ac1ce4ddf818e) (w 0x339e1188ce6873b 0xe6a679c23519e5 0x9b42f6439b89d6 0x2d615d80b48bdb)) (q (w 0x311a551c1851545 0x138c5784c478562 0x152e272854a95e3 0x2a120cbc4e5032d) (w 0x5940434a8582c2 0x24460ce8910810f 0x15ea4dbc195136d 0x5944e54de189b2))) (q (q (w 0x28d60bc8a349397 0x30c26bdc1651af5 0x89c0d7414f829e 0x378e29f883e844f) (w 0x7dc6be82630e3d 0x1540b08b709bcb 0x1e1c39288370ece 0x379e1fa88a282c3)) (q (w 0x2f8a62fc22f18bd 0x7c400c4de9841a 0x37b625084c69bd7 0x2402553c363154d) (w 0x1c9228ac5150a26 0xc02480c78700ae 0x29f45454def83de 0x29f631e88f105fe)))) (q (q (q (w 0x379a545c1a51909 0x104c2484c8584c6 0x37c6253864e9bcf 0x6e26f9c3250f55) (w 0x174c31886170002 0x139431a4001832a 0xa6c0e5800109c2 0x286c18082410432)) (q (w 0x1b0c31481f7116a 0x4042ff860311ee 0x282c4798b3e8003 0x23920cac0fb0946) (w 0x315a0e5c0591956 0x1de2000c0610002 0x5b425e429b98ae 0xb4c121830e89c3))) (q (q (w 0x18c60ff81ae8487 0x326c1278bdf1811 0x6ce03281b29beb 0x37de6c68d8f0ee1) (w 0x20c03f80450315 0x7160ef81c48107 0x9026fcc17d0e21 0x1cba69bc23b1a6e)) (q (w 0x26ea6fdc7d902fe 0x194a484c28f1212 0x19c4fe4dfd935a 0x128457a881a9bff) (w 0x380625089a295eb 0xc440f783171319 0x43c3a34e03862a 0x18941a04e05822a)))))))))) (q (w 0x381e2e588a48c4b 0x1dc26fccdf90e61 0x3043934d719ae2 0x23c43354e098212) (w 0x83c587466b890e 0x382e0c48132961f 0x1d1a6b9cd730fe9 0x35c66b8817902de)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(2,31738066279019207557824551),(3,1805979736741134342),(5,533621244138844323328230513679004439027726),(7,1753174),(11,127242025229758921382625287),(12,1425454),(14,381160117260342301880228378392609048100870),(15,11621863147636018077725),(45,1002758937318736161087940681743),(60,584374197026853189020225249420),(65,62870636585526976587088008),(67,2535548817783202240660741470543901),(69,100066229706806),(73,34456821090472030252523526),(76,127242468005662085500534803),(77,703177750965524787600633831443),(79,12987327536356194172960),(80,106390084321065885076029457),(90,711652309847171095),(105,212523165492200682788326650029407069528578917757329434),(107,788217906391629969),(108,126458468679770),(123,12215115830),(124,129207784546474),(130,205517995937372218446829543430),(160,240188176272918691969226989599),(167,7932942225441545248923),(176,86446239594516636052193327),(202,34156102444244243623182365),(203,307042076882487431396084695084),(207,1271288134118283426971757827006145081196797986),(208,14905419600110310195234),(217,129204428857489),(219,10846928735012546469894),(220,10847144912192706764806),(226,126455515504777),(229,539774199436235667700298629137),(240,128104850071694),(242,62870562861605474578579596),(244,1040455771153162409),(248,127005875372207),(252,1342104577880981547),(253,1342130966160048171),(254,1342130966965354539),(269,500184299868538469886584078382),(275,1067478468093370536),(284,3288653839),(289,56826413432934087280435375),(309,2271877479334687806636249575604240),(313,11879694480),(314,129204361674894),(318,129207784308911),(320,11585073225236054728730),(322,11289920813158069854226),(323,37782510941182860168790047),(329,8929070911221921120426),(333,86444025705968874176241696),(336,14020088496554242351149),(339,63140865383266934065693321275441217602),(353,37781330205429361757511722),(355,6510814431904284138174343830298638),(371,247605237042488134778759692312),(381,109411771653769707727052827),(390,842273747780321437),(413,252565762575990229080561827846),(424,129208053096635),(425,14794739153262386675778),(434,13577366650333239771233),(436,309514329630174497402702397472),(437,31133049948863736691679246),(438,247614305093047990156351782930),(440,12027736550504451858438),(447,87971601760283),(453,133604757168309),(455,8966144560948835467414),(458,1094495120404390089),(460,53198934889711963091353740),(461,1094502817254269082),(462,15637610633),(468,1486246157188956235),(477,183624683593798),(478,517249969260297448407461202620828797698114),(479,309514329630138465305336471574),(484,15435751488),(508,111234162421339913628229664),(511,1712272),(512,12416573609),(514,8966135552647921811606),(517,12470512451469814947858),(522,1094498968896454834),(523,8929210537655118815386),(530,123615100291544634567647238),(538,1094503917571219669),(540,56826155070416369027842188),(542,73752592532275843088703636),(569,1026940026482163865),(571,7859141725703172726934),(576,9003105606939157643476),(578,240188176272891670371462545434),(600,2028478672963555933725056765018140),(601,2515266406971510306941989988876316),(605,14832844956),(606,12987016787981636993041),(614,2535581007247682056356713288040480),(616,1022604971449958754996294475818),(617,411078048925814595148352666896638757109794),(618,194621209362531),(619,129204361674911),(621,15705358563),(622,16242229475),(623,16242262243),(624,12987016787981636984849),(650,18777475348516194467834805788690710562),(651,73450729886136926427529384),(652,1621353597059530792),(656,128108541313191),(664,37783211921949166198521888),(677,277331515939561726010775109666),(678,127008761045161),(679,1058458625931321514),(680,1067481765285863566),(681,15906717868),(682,15906472108),(683,129204428857453),(684,1657386792259166225),(695,309519165923789298674753200160),(708,1675403390463148084),(711,134706416484532),(718,1751962934055714870),(722,1094503917571203273),(733,1751936541212688390),(734,1860046026913169450),(735,1769950939722170374),(736,14362787964),(737,14315123789751604543522),(738,1823994135250616326),(739,1842008533760098310),(740,15089887040847405711394),(741,3023169),(742,1932159145617358880),(743,3547451),(744,37783101309053563839332412),(745,14499591230488700059682),(746,8966158054153451397289),(747,3318025),(748,3219725),(749,3318029),(750,3481873),(751,111526358554691710335696904),(752,3547409),(753,14647165183078376472610),(754,12802603372845937917984),(755,102816149790865),(756,3186967),(758,11745468561),(759,3547417),(760,702640713217089569),(761,3318043),(763,3416349),(764,34154552751076428336021521),(765,3547421),(766,3023135),(770,3514655),(771,1950141653927059470),(772,14794739135668052885538),(773,14499591248083033849922),(774,1801502529956790326),(775,1765473732937826358),(776,1837531326975754294),(777,11806479192865420779552),(778,3186983),(781,3186987),(782,3219755),(785,3350827),(786,19647258394225192691089440),(788,3481903),(790,34155991687194967395319822),(791,134155989614649),(792,8412557569709665771688),(794,13355929156955920621615),(795,3383607),(796,3547447),(797,1094495120403980438),(798,3383611),(799,117570471193471488694116358),(800,96218677100593),(802,37783211994004011390222362),(803,3350845),(804,11806479192865622130720),(807,1032515441575152628765896966170),(810,3547457),(811,3187015),(812,1040455773099319471),(813,3219811),(814,14647165200672710262850),(815,3219787),(816,14942313105852063088706),(817,15052993570294320398402),(818,3285319),(820,3285353),(821,34155733486844772838801434),(822,1292595221972615200),(823,3187019),(824,2842959),(826,11585118278274758623261),(828,3023183),(830,3481935),(831,3514703),(833,282280555275775397087943393298),(836,237499880882190),(838,247614909629780805311978291224),(840,2842945),(841,32342160285446053338234894),(843,3514715),(845,120960977551517),(846,102266997989527),(849,34155991763780352531103776),(851,1022603762376592208827599511626),(852,1558304301049856026),(854,824256049930616982),(855,11806208973589243494429),(858,3383655),(861,32342160285460896812359702),(864,37783101309053563100954672),(865,3416427),(866,3948044635120968810538),(870,2535583470735090244818513565016070),(872,64987511112390551940628494),(874,102816284008621),(876,3481963),(877,34156139261156903793066016),(881,35365286459720864111280180),(882,14351864145615215804431),(883,1562766664964194318),(884,6973711533059362496566),(885,101167351906343),(886,133605831188693),(887,1445717609303212064),(888,2951812335760220307470),(889,2730433392477196206094),(890,87971601694747),(892,1715933586945441880),(893,1292583126337929242),(897,3383659),(901,874050957662346575839704604746),(906,1445740694684819470),(909,810742502202146832),(917,716158662750642318),(922,1288112508703596570),(933,34156139337730741036646417),(938,7895909108658951888924),(949,1094503917570736158),(964,8412701696994047139994),(969,12765583798204147130397),(978,10551947470166701629462),(981,11584825526706189361181),(983,123616834470152191827386402),(984,10551929453568162258958),(985,1094478076094898330),(986,282280554205729115229634494482),(987,1026942225639629000),(988,289712427268365146958739079202),(990,1094503916765667511),(994,86742825904327642453377050),(1006,7896044216647773003834),(1035,15436791932),(1036,34155733486812333823180822),(1037,14020088509750865256508),(1039,16242229462),(1079,1094495120471548102),(1080,783705507583754289),(1081,13429788191944845393964),(1082,95667176218673),(1083,1504264404458881094),(1084,125359158403281),(1085,11142049619144025038865),(1086,3383583),(1087,2629919),(1088,1445673074652561430),(1089,8412701700842472407194),(1090,10551947470165694996502),(1091,1292568830941724704),(1092,837722313356206107),(1093,1094503917638443206),(1094,3383599),(1095,12986944725439260139551),(1096,3579060207449847095310),(1097,34155733468806181718056982),(1098,711647912471961630),(1099,100615380738099),(1100,103915594293390),(1101,584376615431939793531317059724),(1102,3547423),(1103,1058448728514674830),(1104,1094477526137757846),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1107,981870488190722141),(1108,14206428078128464511811598),(1109,702623118883528763),(1110,3732416480631746550397719739105311),(1111,100617260548135),(1112,10551947470165694996494),(1113,86441775180659589822799886),(1114,11142315338119512449038),(1115,10604380193),(1116,968374535870169230),(1117,11806479192865622130736),(1118,129758144053391),(1119,129758144102575),(1120,14508844018487257410519054),(1121,8117553768722064375948),(1122,2629947),(1123,1445688469694595114),(1124,309514328670813196232205615135),(1125,1044962122311065775),(1126,19647258394216945615552526),(1127,3121505),(1128,968361891486441614),(1129,968361891486449817),(1130,127006881423459),(1131,122406174417886809864421391),(1132,309517654212968340240143351840),(1133,2974049),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,309514329667031956752364208157),(1138,2951812344557387202574),(1139,166581380890638),(1140,2951794330158877687822),(1141,3121439),(1142,1292586425543950368),(1143,3121473),(1144,3383643),(1145,2892123),(1146,2842939),(1147,3416379),(1148,2580767),(1149,86322065391674),(1150,3121499),(1151,1873550777474744352),(1152,86871083286543),(1153,1589806406616612896),(1154,1445681871819423758),(1155,1414228693312036890),(1156,8966153550553756844182),(1157,14362787904),(1158,117659959279646),(1159,3547439),(1160,13578424996245335941165),(1161,129203219914782),(1162,1040432131183337622),(1163,2892119),(1164,3416445),(1165,7896026205551489368087),(1166,14315123807345938333762),(1167,98967590600828),(1168,96218677297307),(1169,6936818046562217615533),(1170,96218006151322),(1171,133606032556210),(1172,16309330098),(1173,12617998514),(1174,102816283836559),(1175,2892079),(1176,1589797059895279630),(1177,96217939001494),(1178,102816082550934),(1179,1062978718233223343),(1180,12214599767),(1181,1094504467595583658),(1182,19647258394225192422604814),(1183,1040432131049119886),(1184,3383631),(1185,4169401058205691543566),(1186,194069171585038),(1187,3416411),(1188,2744607),(1189,279805582075924179012030816273),(1190,14832607381),(1191,842268248410013742),(1192,1044962120432017583),(1193,1040432130981970062),(1194,85766269542459),(1195,8929061886975671803965),(1196,133605831139541),(1197,19647110820264355939139598),(1198,102816149790862),(1199,14508844000472858901004302),(1200,16242098279),(1201,3481969),(1202,1914091971019407408),(1203,1012721393541574235948188950542),(1204,14631010397),(1205,1058456975791464618),(1206,129206173802669),(1207,128651182694475),(1208,11806208971939372072977),(1209,19647110820272602746191886),(1210,792727553399988360),(1211,716158662750707862),(1212,968361341596418201),(1213,2974017),(1214,120960977617053),(1215,3121515),(1216,102816753819802),(1217,1855518784631537696),(1218,19647258443769736931311642),(1219,1292559484488859662),(1220,247607957051759260403119570950),(1221,2170465435547780508135207559380998),(1222,19647258394225192691040270),(1223,121510196510876),(1224,19647258443765338347929626),(1225,15772434587),(1226,6863017558368784269427),(1227,15772434575),(1228,96218677321870),(1229,96218408771726),(1230,13355929156955450859567),(1231,95667175825457),(1232,79169199677487),(1233,14020088508102268911676),(1234,1094495120404332698),(1235,13577366650333239574576),(1236,702630265642000443),(1237,96768768606367),(1238,1932106369059192864),(1239,99517681959056),(1240,1026942225236975816),(1241,71635164107590728847581198),(1242,1035928531555958934),(1243,247607957310063223078939590662),(1244,87971601793169),(1245,1094477526070509718),(1246,1094477526070542490),(1247,14564376775),(1248,29319845722916825407553568),(1249,3023201),(1250,1094495120471548054),(1251,123617277192009961460531234),(1252,8154384215269987958920),(1253,3579078226246335963158),(1254,111611168940177),(1255,120410617782426),(1256,10551929440923711389721),(1257,1094498968359362743),(1258,124807925784691),(1259,103916332564659),(1260,7017998479299053705291418459914246),(1261,1292566082363932698),(1262,14765744338),(1263,11806479192865420607517),(1264,986391685037965471),(1265,4169401060405654667278),(1266,13356005721448725102666),(1267,62871485144761566481203340),(1268,12986944727638752886807),(1269,106397794988025603334340622),(1270,3948040130967558660110),(1271,134702725243050),(1272,1292586425275514912),(1273,29319698112917294823981070),(1274,10551803340134145040406),(1275,515043509127709532471063355532),(1276,12765709902292852490266),(1277,29319845736440270149648410),(1278,716156463458951310),(1279,1099011914909311159),(1280,32342123342427107184951313),(1281,4169450606599229603872),(1282,13577312604388663763017),(1283,13577312604388260847663),(1284,986376289995956366),(1285,1585329197751697440),(1286,133055538471123),(1287,716157013416132753),(1288,194069171617862),(1289,3579064711052293357600),(1290,29319698112917294823981078),(1291,1657386792527921249),(1292,100067437764751),(1293,94904624852840169098043423),(1294,127008761110697),(1295,7453250304037310570638),(1296,1094503914618151066),(1297,34155991763778153507848224),(1298,133605831123154),(1299,1049465171511795922),(1300,9039999095634050605222),(1301,129205167079578),(1302,120410617757883),(1303,1035946675981140168),(1304,133605830877365),(1305,70428452361209932601024662),(1306,4612122915974116999197),(1307,87421510336545),(1308,34155991763778151293124625),(1309,4612172457219889520669),(1310,1562782060006162458),(1311,120960977576093),(1312,824246703410585742),(1313,129758144053323),(1314,8486331036855090659496),(1315,1562802403186180128),(1316,240188176272891670370858786847),(1317,1044962122311319752),(1318,133604757135541),(1319,12765561280205473407007),(1320,12987070831177098764368),(1321,3579082725450802528270),(1322,29319845686892974311727121),(1323,436899746356125713),(1324,3579064711052024610830),(1325,133606502392039),(1326,15839617250),(1327,8458542304514273450104985848602655),(1328,1558330689396105298),(1329,4612203982417885093917),(1330,87971601801366),(1331,1094503917571195046),(1332,100953275899622720009322576),(1333,11806208971389683367961),(1334,109962371203209),(1335,309519165813032273038830600224),(1336,12765709907790410276893),(1337,1914091971287842864),(1338,133597307232307),(1339,12765628834750780629023),(1340,1657386792259428400),(1341,2312447264810623354596628451835958),(1342,8377239354492949303023205873852442),(1343,1950076232918024206),(1344,1657386792527462417),(1345,2951812335760220307473),(1346,4169446095848346984465),(1347,1630397080600928354),(1348,4612194984015260246045),(1349,8929061902373466005673),(1350,1932106369059225632),(1351,12987070839973862440989),(1352,309520072064724675183499501597),(1353,133055269535772),(1354,129206173704365),(1355,4612208486017445355549),(1356,7342218522535402225678),(1357,1558361476728324187),(1358,1292568831210225696),(1359,19647258430245742634549270),(1360,4169450606598088638534),(1361,10671595665),(1362,129207784677578),(1363,118761684787223),(1364,259998239548057189669654773800),(1365,11806479192865622065184),(1366,114859759342597481028821024),(1367,1878069771875745852),(1368,13577366650333239771216),(1369,1288114715712815135),(1370,1094503917571096746),(1371,11585037196439035723823),(1372,100062068351030),(1373,15938423776683032313870),(1374,34155991687204313848217632),(1375,12765709898993713274909),(1376,544757697290793403921059741836),(1377,29319808829428677921341469),(1378,100957333674372041076719688),(1379,1932097572630626384),(1380,972895731106177177),(1381,2744641),(1382,55497337877413813025728291033219399746),(1383,11806353092076122865689),(1384,1878069771875745884),(1385,14020088509751939129436),(1386,118761684885575),(1387,819708464737247286),(1388,8929206035155875692742),(1389,1558361475721682970),(1390,4612122915974116933661),(1391,127008761372873),(1392,454636185774332452585647392787361100423174),(1393,103366643802266),(1394,1094504467595583690),(1395,1040450275608436886),(1396,972895730301067417),(1397,100957481266341228285886534),(1398,1630361895557636173),(1399,133605428519127),(1400,31738066224962816010682402),(1401,1058448728716075162),(1402,37783211944481459865616416),(1403,37783211944482009621430304),(1404,1094495120404332701),(1405,129207382007967),(1406,129207382007995),(1407,96720780746995556891885600),(1408,127008761364646),(1409,1089973926376104090),(1410,29319845686869884500394006),(1411,103366643761309),(1412,52174511276858908223245567086349860904),(1413,127558852821063),(1414,1711471770639171676),(1415,129207784661167),(1416,133603280773303),(1417,1094477526137757862),(1418,309514329630138468605683433504),(1419,1026942225773822109),(1420,55497419007053436558229601451265015874),(1421,134706416484541),(1422,262473513392659557448776220706),(1423,1053925882802675799),(1424,4169450593403546238990),(1425,125358889951436),(1426,100953275899650754803933258),(1427,37782916796570231252451357),(1428,8560329705972183711912),(1429,1089973376687325334),(1430,1585386372356243488),(1431,3691638735738239548982752413351968),(1432,65288746528717261354746001),(1433,14020088505352482938909),(1434,127008023060630),(1435,125358889861273),(1436,129758144315579),(1437,100066162270238),(1438,27808651527886044909617178),(1439,1558304301117038618),(1440,13355969693751284949066),(1441,2535581004224740196409047903346705),(1442,309519165923712737481087778833),(1443,117269494144196338226946082),(1444,122407096840658888262115334),(1445,11806208973589042167833),(1446,122105197422654854925770786),(1447,851283146058317978),(1448,102816485294234),(1449,103366643802269),(1450,67797402372312751034157166825516400706),(1451,1058449279075868826),(1452,119861331804371),(1453,15200554014284406333471),(1454,282280555164973319511150526504),(1455,12987070839973862924320),(1456,1044962122311000233),(1457,1630361895557619754),(1458,1589821252104241226),(1459,29319845736440270149992480),(1460,70427603630808318149271692),(1461,128106460790951),(1462,133605830910133),(1463,1040428282691272873),(1464,10551947455322220896270),(1465,8006855301971831169081),(1466,1360178899908419598),(1467,103915862720668),(1468,103915862761628),(1469,1094498968359354550),(1470,126458267320470),(1471,1094498968963571890),(1472,1094498968963571893),(1473,2028404386888390116774549011972102),(1474,8966135553749580988598),(1475,1040432681274695830),(1476,1040455772025569454),(1477,8043465016613079097377),(1478,15906611372),(1479,8523422700980582056135),(1480,837748699420827695),(1481,11031603344631304355874),(1482,96718234826095207838384153),(1483,1360113478899384337),(1484,1067464173972308110),(1485,1058470169796755610),(1486,120410080493661),(1487,8670956114023967588506),(1488,15436791920),(1489,86871082655759),(1490,12214657088),(1491,15436529728),(1492,15436529760),(1493,1657386792259026961),(1494,13577452218725958418480),(1495,15436529776),(1496,79172421288017),(1497,34154552733070276230897686),(1498,702630267789516861),(1499,19949416053143706691321862),(1500,126458199785502),(1501,123315045737123898500644930),(1502,15436791990),(1503,871575681013843624000693739608),(1504,837756402579406875),(1505,12987070831177165439005),(1506,160949132097932079029763121166),(1507,119861130215514),(1508,126454440845342),(1509,126456052301854),(1510,12214829159),(1511,15436529788),(1512,1504264404458881038),(1513,1945617167941189646),(1514,86865713946639),(1515,126456320155706),(1516,1089970077414260850),(1517,837768498281513018),(1518,986391134678106271),(1519,96768768688283),(1520,103366643761311),(1521,846779546095444138),(1522,810742502202261534),(1523,37783101309053013345042446),(1524,98967590600768),(1525,1094503917638443174),(1526,102816753819818),(1527,101716571013289),(1528,121510666354899),(1529,842269349196808334),(1530,119857237205085),(1531,87421577068602),(1532,1585329197751664672),(1533,788221204926480526),(1534,1589823999741927438),(1535,11843372707403870724128),(1536,1504261105521393734),(1537,1504261105521393678),(1538,986391685037899935),(1539,103366643679391),(1540,1094495120403939471),(1541,8633787863964255625246),(1542,7969961829223346978968),(1543,129207382007965),(1544,8670960626968637456412),(1545,1089954680358510679),(1546,133053122068510),(1547,126454441336862),(1548,990912328639144093),(1549,73148498570862451916177608),(1550,981871586695684126),(1551,1094503917571219657),(1552,1585386373430124576),(1553,11812593830),(1554,8929061902373466046630),(1555,8929264565456276480169),(1556,1035946675981058198),(1557,1058472916629209118),(1558,128105386918038),(1559,117659959263260),(1560,968376736504078478),(1561,102816149790879),(1562,115459191160925),(1563,129758144315435),(1564,65288783476248604570755208),(1565,1288055334098952214),(1566,29319845686888028321480733),(1567,119861331779735),(1568,134706416558269),(1569,18112759891526742782501747786997104674),(1570,79173159493713),(1571,103916131229846),(1572,126458266828883),(1573,37783101309056312685330464),(1574,73448995856160252103032896),(1575,702614872478982169),(1576,11812593819),(1577,103916131229862),(1578,96218006151325),(1579,10551947470166701637663),(1580,824246703410593945),(1581,1053967119656853683),(1582,1094475876803190950),(1583,1067482319471222954),(1584,8634098664021563957402),(1585,1089999768188010662),(1586,1058442681200779430),(1587,968375087236792473),(1588,73450729886136926427553966),(1589,124806650757288),(1590,8412557571359201657000),(1591,134706416476340),(1592,1089950282312196177),(1593,15237420464888927748127),(1594,1099011914909573335),(1595,37783101309056310537617437),(1596,123615100178952994213257234),(1597,990912328102273181),(1598,129207314825403),(1599,68915671624569631903293594),(1600,1094478076094898346),(1601,1103498469489172659),(1602,37783101309035418944151566),(1603,37783101309053561758679057),(1604,129207784317098),(1605,711647909250457630),(1606,11142306355109513519118),(1607,1040432681274720431),(1608,69823878640316744065187990),(1609,1040418382992457758),(1610,8523364137141049614495),(1611,8375664084311025746090),(1612,124806986391724),(1613,133605361377451),(1614,10551929462364255281166),(1615,15436529779),(1616,16242229430),(1617,126458467868762),(1618,981870484633411611),(1619,86446239585456102966550542),(1620,126456320385082),(1621,119853948862539),(1622,13614161041142954975246),(1623,128658296430698),(1624,133056612319338),(1625,819754099772031091),(1626,96768768655403),(1627,963870386016215063),(1628,1360122824748253201),(1629,126456052252696),(1630,126458467663927),(1631,119858982183002),(1632,12214755424),(1633,711654509138894875),(1634,6862891406993494630427),(1635,7896044219949998620695),(1636,100953939833753197487767566),(1637,98967590600800),(1638,240186966941090545589257764878),(1639,1035926881885814886),(1640,8412557571358597644445),(1641,34155733486820580227538966),(1642,1504242962169978911),(1643,1094498966815842487),(1644,8966176069101918019757),(1645,86867861430287),(1646,127558852329543),(1647,11806425149670160719904),(1648,11806208974138932191257),(1649,842272098311438490),(1650,2329486767356351424437063343924869841002446768916767563810),(1651,1941645),(1652,197919140020263),(1653,101716973568151),(1654,1771099121151472033814),(1655,539805937133561809179447034001),(1656,16242098231),(1657,9664077871),(1658,11806970107764993884208),(1659,96768164479022),(1660,1099011913835569335),(1661,27808651491857247890653210),(1662,1753203),(1663,9664471121),(1664,127006881947814),(1665,87971601760401),(1666,1103503417291497651),(1667,122408351372412926619615298),(1668,12214730839),(1669,129207784399023),(1670,747805852612901954708832616486),(1671,100065759387672),(1672,788225053955334286),(1673,842269349196734606),(1674,15772434541),(1675,819741997224288271),(1676,127558851551271),(1677,10551929449170115747865),(1678,824254950418817166),(1679,1445717610041507888),(1680,15369650290),(1681,1089950282311655439),(1682,2398346971401226027025),(1683,129758144454826),(1684,16241262679),(1685,6510223424),(1686,79169132552207),(1687,133056343293982),(1688,15435980896),(1689,34156139337732941200875552),(1690,4169450606599229636640),(1691,11142545051387255144486),(1692,4169432588352093552672),(1693,12765709907790813421594),(1694,981863890114289680),(1695,34155991763780351524462624),(1696,6936682921528617173085),(1697,85769423691837),(1698,981870488190181403),(1699,34155733486830477442932768),(1700,126456052187152),(1701,1585388571379499040),(1702,37782879876034095910985742),(1703,11584825526706659303450),(1704,100615380738087),(1705,6491118844266153468700924303376398),(1706,8458542304514273450104986184146975),(1707,126456319918135),(1708,11806618804453869215776),(1709,584374197137547170308611612812),(1710,66196547657538609962229900),(1711,2103176548773827706911),(1712,166029410197518),(1713,1094492919233421465),(1714,7674566196924947480712),(1715,1044962122311082153),(1716,716158662683574417),(1717,1053962166686457949),(1718,1049464071731642537),(1719,15435563063),(1720,86871888371745),(1721,981870487184056384),(1722,1562817797959811164),(1723,1026919682966642856),(1724,10551803340134145040398),(1725,3579078221848289452046),(1726,1053944574902657067),(1727,579412158749192656499387793422),(1728,837756396002205711),(1729,10551974491763392094230),(1730,129204831371294),(1731,8560118009301033877543),(1732,15200680128819680215100),(1733,83570400698401),(1734,83569393541151),(1735,711652310518341665),(1736,98967590600816),(1737,981883686357368922),(1738,15435980864),(1739,1094503917571096749),(1740,85769423954013),(1741,963853891463290969),(1742,981863889644150799),(1743,8966099523852983263413),(1744,8043465042452072341537),(1745,8966158046450627993664),(1746,64987511112416391604731918),(1747,8523418197380820164758),(1748,1734183115005916078102),(1749,46849454574777929994330134),(1750,1089950282312065105),(1751,1053944575707963435),(1752,15435980912),(1753,16242229360),(1754,129207784521915),(1755,86867928817694),(1756,1634868793652740128),(1757,14564253847),(1758,34155991790795351010713614),(1759,111225787599529899735777297),(1760,86446239585456102966550550),(1761,6530656366032189095968),(1762,1040455771018895529),(1763,128658297241706),(1764,963853890657984601),(1765,702640713217220636),(1766,114855996206814692429742140),(1767,126458199769116),(1768,309519165923789306921090285597),(1769,120407261962382),(1770,120407261962385),(1771,968374535937319054),(1772,968374535937319057),(1773,87971601817750),(1774,10738720918),(1775,118209782218911),(1776,1099011915513651410),(1777,1053911039865626720),(1778,70729023284802011896602667),(1779,1094495670428688586),(1780,1058449279075877039),(1781,127005875372078),(1782,12987070831177367224352),(1783,1414224295265525786),(1784,1032515441575152628214060523546),(1785,11585118260681968443421),(1786,1094495120404119727),(1787,86871619936289),(1788,684626314707599393),(1789,837753100084658209),(1790,1445717609303179296),(1791,788217356233130129),(1792,114852565058373787260248124),(1793,463043377573595008880301309966),(1794,102814739316764),(1795,13614206068893428342816),(1796,6752224488540732620824),(1797,56825306493165181198278796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38363fe816f0efd 0x383e3ff86a90fe9 0x23a2708ca9504ed 0x4ea474c4f509ee) (w 0xc6428a4e13855a 0x258c1a085610636 0x385603488b88a2b 0x2ac4788adb16f9)) (q (w 0xfc45058b050d3e 0x192c28a86029c2f 0x19c4600451590fa 0x38660c18c588ce3) (w 0x10641ab842b1851 0x31260558c489c37 0x9f270dce1b16f9 0x105a13ec20f1912))) (q (q (w 0x38766028c89807a 0xdda644cc890625 0x12bc3a84e1f8726 0x10cc5174e21900a) (w 0x6040bf87049c47 0x389e0878d709c4b 0x1c42714c6ed0971 0x5de2f8875102ee)) (q (w 0x17c63be816f0ff5 0x387460280351171 0x355647b8d549c3b 0x190c19f889705fd) (w 0x9e455b48978ca6 0x94c0f186309c57 0x82c18a4e2d84a2 0x105e08d84169c5f)))) (q (q (q (w 0x125a718c44f0921 0x2412719c3ad0236 0x1572482c8a504c2 0x4544964e3584c2) (w 0x124a496cc31051e 0x14f436d4e378072 0x32d612a8cb49c73 0x246a2dec1ef0b79)) (q (w 0x14fc56840b5816a 0x2b4602c8c849237 0x2772642c0c31bfd 0x9a43604e3b8822) (w 0x2a061348a809c7b 0x115a5c7cb8f10dd 0x2d143f64e3f871a 0x38f2720c72310ca))) (q (q (w 0x172c19e4e438656 0x391e07782fe9c8b 0x39c07582b30151 0x39e4a980188153) (w 0x1c9441b8daf1401 0x19c459f4a0190ce 0x219c59f88368ce3 0x392e1e383b29c93)) (q (w 0x20c26abcd570f7d 0x7dc4724dcd9b9a 0x121c6e64e4d874e 0x393e48c89471c92) (w 0x139c34281d10c11 0x102c5558aad042a 0x394619f85b7083a 0x1fd43ff8a891009))))) (q (q (q (q (w 0x3942544c8010ea2 0x4042434097812e 0x39560638c289ca7 0x132265eccbd0f8d) (w 0x6042644e5782ba 0x216a72cc845100a 0x1ffa72dc7d10b32 0x1fd272ec83f02de)) (q (w 0x4043384e5f82de 0xc7c5d88e3c8ce3 0x1fdc420883f0e32 0x39860c0871e9c7b) (w 0xc7c52788fd1345 0x20a441f8cab0ef2 0x225a731c7f71082 0x399e0558e658d2e))) (q (q (w 0x1e0272fce5f0eed 0x100c7294e5d9cba 0x57c3b84e6991e2 0x1c9a0afc7510e62) (w 0xc9467d4e6b82ce 0x39be1d38e6d81f6 0x5746edc0c31bb5 0x32ec0bf8ba69ce3)) (q (w 0x2e2e5c587f49ce7 0x39d63ff817f0e7d 0xda440083f10999 0x10742a287b8899b) (w 0x16e40e8879d109e 0x2ab432489a31036 0x14fc17d441d863e 0x133420e88011346)))) (q (q (q (w 0x195459f83a70906 0x1a7c38188f10d56 0x107626386a11232 0x13363fa831f1b99) (w 0x1332563cac70dfd 0x29aa37cc8330df2 0x2447284a6b84d2 0x2214729831f0602)) (q (w 0x1e043cd87ff0202 0x173c4788919083a 0x1a7c3508655113a 0x268a728c4c70d56) (w 0x5bc3c183f1158e 0x23cc2624ac7863e 0x1dc41f881409cef 0x39741d38ac71002))) (q (q (w 0x23920a0c6f91ca2 0x346411f4ac780b2 0x20cc53b87829a33 0xe9c17d8b3e94ef) (w 0x1c3a728c70311e2 0x37ec0c080c31ad2 0x2c44404e798fb2 0x241c3274e7b99c2)) (q (w 0xd541ab84b89cfb 0x14bc53a84829cff 0x18f41d381f7156e 0x20fa53ac70311e2) (w 0x1322730caa31cc2 0x2ff61f9805917fa 0x389439c817b0e31 0x376e0ae8ddb1c4b)))))) (q (q (q (q (q (w 0x3114392825f1401 0x39643924a0185f2 0x2c22622c845188a 0x396632a86490b9e) (w 0x38a2740ce5f1051 0x296e52d84d907a6 0x10dc2e789070afd 0x16e425c8701085a)) (q (w 0x241e24d853d07a6 0x192c326863d1cf9 0x39f616d86489c53 0x31ce00c8c730c95) (w 0x231617f88c50c91 0x394a741c0610031 0x1f1a51ec101147a 0xd8c6004e858b32))) (q (q (w 0x1bdc22b89411d0f 0xfc42e889a30806 0x3a2e3508a0a9d13 0x1bda746c03502ad) (w 0x2bc2747c9a314ea 0xfb43714e91870a 0xe9c20e84850846 0x12140ae8c54890b)) (q (w 0x2104408857f0806 0x9e414e85430b06 0xbfc2dc85b71346 0x7dc2e786f70032) (w 0x2cfc67d869911e2 0xbfa242c563074e 0x173c7278301012e 0x233c50586ab0d42)))) (q (q (q (w 0x20fc73080979416 0x38a4242879b10c6 0xfb434144858ac6 0x237424184c91cc3) (w 0x3a4e325865311e2 0x2aac55681d10f71 0x10742118e930c92 0x16dc2a18545074e)) (q (w 0xfa473045438b72 0x237424184c90836 0x150c37b86ff11e2 0x362a2a1c3a7083a) (w 0x213c2a1815d11a6 0x234e21f88410f3a 0x279406384cf16f5 0x1bdc201870308b2))) (q (q (w 0xe9c46989a30ba2 0x1caa469c2f90ac6 0x6438f8e6180d2 0x1cfa749c26104d2) (w 0x3a4c58a817f1ce2 0x234c431883f07e2 0x10fc24280ef0206 0x1ffc74487f6890b)) (q (w 0x3a42242c4851002 0x269c262836503aa 0x39441f8869f0da6 0x20043ff87f70a7e) (w 0xc7c19083230f1e 0xc8e278848503ab 0x150c2e7808f05fd 0x5bc34c85ff110a))))) (q (q (q (q (w 0x1e0c53b81011aaa 0x20042b1879d109e 0x25a2a1c43f1d12 0x1e04080816f1c52) (w 0x158c3cd88630ffe 0xd941b188d4812f 0x1c0c4b18c010a52 0xfc437b86fd1282)) (q (w 0x14a61d389a30a7e 0x150e7318543012d 0x12ec52d81d50646 0xc8e24d843f09e2) (w 0x2cfa37ec31f174d 0x1c723cdc53f1aea 0x5740c28b1504d2 0x3a340778b3c91a7))) (q (q (w 0x21743fe83f111a6 0x14dc2cc81ef107a 0x100c24d848501ee 0x10b425c83c707a6) (w 0x12ec73f8e55145e 0xc8c72a86fd0646 0x10fc2a144859cfe 0x1bf61788c668a87)) (q (w 0x2c5435582671cb1 0x2c5413283f11416 0x244c1f886fd1bee 0x36143c1877b0ef2) (w 0x14cc0f78579147a 0x12e41e983c70a6e 0x150c5178403085a 0x39fc19185630936)))) (q (q (q (w 0x23f459f4543890a 0x30dc51e48d39346 0x25c51784031362 0x1fdc080890711a6) (w 0x150c3fd88010ee2 0x39fc191849b087e 0xed43714097890a 0x1e6c21184b906ce)) (q (w 0x1ffc0a086ed0ce2 0x1fc42b1849b09b6 0x1fdc40083f10ffa 0x282a2a1c7710202) (w 0x15e434f86fd1b1a 0x26c47298aa511e2 0x1f042a18a2f0806 0x1dc43fe87f70b32))) (q (q (w 0xc7c19087fb1002 0xc8c73f8485012e 0x297a04bc49b087e 0x12162ff832391ee) (w 0x35a22a1cc0b0f05 0x282c72f8b8b0186 0x1bfc13488dd0e2e 0xfc426688310d82)) (q (w 0x126c25d882914b6 0x25c3fa831f1066 0x99461b8b0891ab 0x2aac32484cd04ce) (w 0x166432a85cf1232 0x20ac26486ab0d42 0x23f63fa831f1066 0x397c5c580c31851))))))) (q (q (q (q (q (q (w 0x26c425c83d311fa 0x158c24d8a2f085a 0x39fc46a882f105a 0x25c419882907e2) (w 0x5bc5238a4e812f 0xd0c17087d691ab 0x9a400c86551c2a 0x1d143928a010d56)) (q (w 0x5740c181851cae 0xe9c46a87870212 0x20dc42283f110ce 0x54c061874491fb) (w 0x3114505806302fe 0x42447e86a70d3e 0x219c1d388d50f0e 0x12ec4228a5b07e2))) (q (q (w 0x21ac40288370936 0x39545e648fd812e 0x29243c3490790c2 0x28bc1f88403120e) (w 0x20dc24d8e7f108a 0x23f404b886b100a 0x23f60b18e6a812f 0x21020a0c1411cc5)) (q (w 0x3a3c41f49079bc6 0x36246c549139082 0x26c62b1841d14ea 0x1ffc130817f1629) (w 0x26c4431873f07e2 0x26c60ea89139226 0x1bd237cc6f91051 0x20fc469818500ce)))) (q (q (q (w 0x362a37ac8411c7a 0x2b3a500c41d0a52 0x1aac32a87ff05c2 0x218c39f83f1098a) (w 0x325407b86f51402 0x7544d880190b56 0x296c23a81410df2 0x158c24d843f09e2)) (q (w 0x75604b84bb08be 0x9e424188f5156d 0x160c2bd857d0806 0xe9c53a86f70b6e) (w 0x23d63fb883f063e 0x23d418f86f50031 0x376473946f58fee 0x26c60ae8e2511eb))) (q (q (w 0x9544d581271d25 0x26c420e89c110c6 0x126c18f89130032 0x244e23a845f0ac6) (w 0x57473980511bad 0x20041d3841d13c6 0x158c37a89130ffe 0x11d40ea84db0976)) (q (w 0x1be424d809708be 0x50404b845f0936 0x117c2b1849b087e 0x15e44574141812e) (w 0x56c0288b7d127a 0x1f2471480c701de 0x20f413085991556 0x83c29b441d863e))))) (q (q (q (q (w 0x56c03187188deb 0x7bc06380ef1a4a 0x2aac29c87c91c52 0x64130841d0b32) (w 0x107618f883d0dea 0x38942cc8dd90f91 0x20f4420841d02ba 0x107624d84750fee)) (q (w 0x30dc17e82bd1611 0x19242dc81d1043a 0x139c32a85cf1232 0x270457b86ab0d42) (w 0x26c429cc31f098e 0x1be623a845f0936 0x31c45c812702b1 0x18c43a823e824f))) (q (q (w 0x49c02883e309f6 0x20041f886f50032 0x1a7c3e0890f1282 0x126c26385990d56) (w 0x21d63fe809708be 0x5740be88f50e21 0x107437c873110ea 0x50423a84bb0ac6)) (q (w 0x12e41e983c703aa 0x20ca20ec0970866 0x270437a801904c2 0x1fd4414817f063e) (w 0x117c24d841d0e6e 0x10cc25c83c707a6 0x10760a0809708ea 0x210413088bf0031)))) (q (q (q (w 0x59c7148aab04aa 0x1de439c831f0202 0xf4c24d88290fee 0x1be623a84330972) (w 0x117c1e383d30a71 0x312472945398936 0x14e43fa8771110a 0x1aac34f889d11e2)) (q (w 0x107437c8df7098e 0x126c0ea84750282 0x10cc25c845f0ac6 0x14fc4ce4141812e) (w 0x10762ec86b883ab 0x218a29cc3f11065 0xe9c4f245d994ee 0xa6e14d88288df3))) (q (q (w 0xb8406d841f0815 0x171c3eb80ab0d0e 0xd8c00888b908ba 0x21ac4f1887700a2) (w 0x40c24187870806 0x39241d380ef0202 0x1e842b1843f10ce 0x1aac2f78837102a)) (q (w 0x131c34f88f11282 0x117c23a874502fe 0x32342b041038936 0x49c00c805104c2) (w 0x40470b441f8dea 0x21ac1f8841f0f0e 0x39fc3db84bb106e 0x1a944b186ab121e)))))) (q (q (q (q (q (w 0x16643eb817f098e 0x117c24d84750e8a 0x20140818a5b10c2 0x211421984b907a6) (w 0x25e0a0809710b2 0x13a40d384eb1651 0x50673a883e8207 0x107e07d831d19f5)) (q (w 0x260a219c70b1415 0x58c3bc46f5863a 0x1c2e6b887f70eb2 0x1fda43ac20f0031) (w 0x2002457ce251bf2 0x254400c48ab9156 0x13141f88d8a917f 0x2a6c2bd48f5898e))) (q (q (w 0x29f2489c4db1cb6 0x5c43a3498381f6 0x57e0af88fd0e52 0x1c441d383f5158d) (w 0x23f667987ff1002 0x26763a082e10fa5 0xfa4d8c8ef19bd 0xe9c5fe4a0180d2)) (q (w 0x18c61468630947b 0x412524c3f314a9 0xf842418b3f00a6 0x132434f894111e2) (w 0x1da438483a707e6 0xc42029c7810ee6 0x1c42082c3130c62 0x2a62318c7ff147a)))) (q (q (q (w 0x28f622c845b0806 0x39e43b74a4f88be 0x29563ec87e102de 0x395414780c70809) (w 0x2f2c0b78ba494bf 0x1eca53acba91c1a 0x23c407786f7161a 0xe9c03084830d26)) (q (w 0x1a4e422883f0ef2 0x25e2202cc3f0809 0x42c4924a778216 0x1a5436c86f894fb) (w 0x2a661f888628db3 0x1b4c5058339134d 0xfc4363870311ba 0x1acc31181f88673))) (q (q (w 0xce44f2852d09aa 0xe9c294853f0652 0x1fbc3ec87eb0fc2 0x2a6e11a84f10fd2) (w 0x29f653e812d16a5 0x210437c897f1345 0x179a4bfc845107e 0x1e0c524872104de)) (q (w 0x38b42d744338866 0x52440d80510b06 0x1aac350889d1232 0x219c3c088631416) (w 0x10ce2748433074e 0x292617a802101d9 0x25fc21988b71bee 0x4bc198812d18d6))))) (q (q (q (q (w 0x2d4c28284ff062e 0xe2c22c84570156 0x10ce53e84cf0936 0x2d4c53ec1291c5d) (w 0x2a6c2198b0d8af2 0x2802219c49b0ac6 0x1446d24a018216 0x3246fb803f04de)) (q (w 0x4a40d7897f16de 0xc5c19883051402 0x16841ea857f16a6 0x133c21984751646) (w 0x2a6c586838b09d2 0x2c4a219c49b0ac6 0x10cc67c81c10b46 0x126c2b18a9b161a))) (q (q (w 0x168e0de8d008867 0x2d4c198854d035d 0x1bb45b684b906ba 0x158c24d8a9b0866) (w 0x10ce25d8e4b012e 0x9841f883390d81 0x1fac3f080190df2 0x2a6e3f487ef0fb2)) (q (w 0x1643908d470e31 0xd0c325888d047a 0x2a8c0ae8cf311fa 0xb6c17a8c0d0872) (w 0x24ac01785750b5e 0x641c58c6b021e 0x2c44583820503de 0x133c54d845709fe)))) (q (q (q (w 0x126c04b84bb0866 0x1be44bd88a4960f 0x20fc3fb884116e6 0x2e5439f4b0d908a) (w 0x2d8c3ff87d110c6 0x1aac34f86550e06 0x7bc0ae8b0d098e 0x133c08783130872)) (q (w 0xe9c54c4b0d88be 0x34ca54cc3e507c6 0x2c3400c4b3d8a86 0x11d41c5849b1622) (w 0x2c1c2748b2307aa 0x12ec21984cf1536 0xc42583c49b012e 0x241c4224b0d821e))) (q (q (w 0x2c1c2bc8b0c920f 0x12ec21984cf1536 0x2002583c49b012e 0xcf462287ff1d12) (w 0x1a044a086550d3e 0x16bc1b182db1532 0x33cc2bc857508ae 0x14401a8aa3062a)) (q (w 0x64267897f02ae 0x33cc5d1898c961b 0xd436281e50ffe 0x12e418a83cd03de) (w 0x3034201842d0af2 0x37dc00c80971536 0x2e9624d84cf12fe 0x22dc5d18e030c61)))))))) (q (q (q (q (q (q (q (w 0x3b42ba802119e6 0x2c345d282f50b5e 0x2a6c4bf851d0032 0x2c3624d84cf012e) (w 0xa3c64c81bf05a5 0x133c54d8b0d174b 0x1ffa586c49b012e 0x33241d382bf067a)) (q (w 0x243c4a0823f07c2 0x1314355869f0caa 0x1445518cf319fe 0x2bdc433433d82ae) (w 0x15fc0f7858316c6 0x131c34f8703062a 0x1441b18a98979b 0xc14064803f08ba))) (q (q (w 0x1a7c4a08317179a 0x337c4314bcd898e 0x100c5b383a70ffe 0x131c3558655179a) (w 0xc5c267833d1bee 0x201466f886a867b 0x11d419e897e979b 0xc5c7258b0d08be)) (q (w 0x4b409781310252 0xcbc6358ba50032 0x133c54d8b070662 0x10cc24d80970976) (w 0x37ec23a86a6867b 0x14fc4d38d330da6 0x641d3826107e2 0x1fbc3ec87eb0fc2)))) (q (q (q (w 0x26c44d146a78fd2 0xe9c5d88ac692ff 0x26c641f88410e32 0xd0c11d82db1b0d) (w 0x395c3558655121e 0x6bc28e89b119fe 0x940f7820511fa 0xc4c0ae827319e6)) (q (w 0x42c53b8c07030a 0x6240f24a9b8032 0x7bc01a82051362 0x98408783130192) (w 0x28f43fb80191082 0x20fc3bc83a700c2 0x359c2d749b18032 0x2b1e28e8c0d0aee))) (q (q (w 0x33cc45b8ced00a5 0x77c22c89c90156 0x14242bb81b103b6 0x147456382f50b5e) (w 0xc4c01a8205035e 0x47c24d810f0622 0x2a6c4d88b6d06ba 0x1a9c5b683d5079a)) (q (w 0x2c4400c835d0936 0x25fa029c49b0d4e 0x20fc3fb88411bb6 0x240c3184577908a) (w 0x3a2440246318992 0x18c47128d8b0282 0x2a8c679857719fe 0x30320a0c01914ee))))) (q (q (q (q (w 0x25fc20188b71492 0x1fdc4208ccb0ba2 0x15de00c8845107e 0x1c8438f8e890e49) (w 0x7bc01a8d2503ca 0x2b1c524806a8c63 0x18c24d8c315007e 0xd40f288fd116e)) (q (w 0x15dc0d789b103de 0xc5c0a0801916da 0x28740d741418662 0x4b41988b6d0282) (w 0xd740298129025e 0x126c35383d5079a 0x9840308bc480a7 0x21045b987790e72))) (q (q (w 0x30ea097c7f70f92 0x1e0c3a081418162 0xafc26941e58fa6 0x337c271829f043e) (w 0x98469c8d471a66 0x3a1c3ff45778322 0x34dc0d885770a16 0x22744a081e507e2)) (q (w 0x1aac34f8655121e 0x72428e812f098e 0x7bc102815d035e 0x13c408783130872) (w 0x2c4422f801916da 0x10e65b68a9b08ea 0x1de439c8167025d 0x126c21c412f8fee)))) (q (q (q (w 0x311221cc3d506ba 0x18ac48c88dd0b6e 0x142c0d8823f0c4e 0x15ec679851d0b06) (w 0x114c61f8aa3035e 0x2db40ab815500a2 0x268c3ff450b8032 0x24645e681e519be)) (q (w 0x1aac3508655113a 0x142c0978df7098e 0x4be23a845f0032 0x796147840513a5) (w 0x4a4198812d025e 0x1a9c0298439062e 0xcf437684b906ba 0x25c24d8e7f0866))) (q (q (w 0x2a1a029ce4b0976 0x1534381824d099e 0x364c37b8255037a 0xcbc1988dcd0d82) (w 0x20c429f8b53062e 0x2e2a094c83307e2 0x1eb46998e5f14ee 0x20cc29f88290252)) (q (w 0x20dc3ef87f51062 0x12ec04b849b00a6 0x4a62cc87be80a7 0x1be2093c069024d) (w 0x2504381887709f2 0x1dbc0b78a0b0d3e 0x1f643538129024e 0x1fac3f483a70936)))))) (q (q (q (q (q (w 0x49e3f387e10fde 0xc4a094c20b1401 0x16cc07786f70b7a 0x4be29f83a70f36) (w 0x23c45d4869f177d 0x136c2bd8913187e 0x3245be433d88be 0x10ce1a087f6880b)) (q (w 0xc5c2e884030809 0x2ebc19e8583025e 0x4be23a8e5b179e 0x156c26484f51c19) (w 0x258c33e869f1802 0x1a54478853f07e2 0xcf61d38483175e 0x2f3c2018ba91cb6))) (q (q (w 0x392c094812f145e 0x1bb425c83d51cfe 0x14c04b812709b6 0x1ff2094c49b0976) (w 0x39cc2cc853f1a66 0x3dc5e78baf1cb6 0x246c350412f94ee 0x160c22f84c7175e)) (q (w 0xcf4201857b145e 0x4bc53a8bcf1cb6 0x4a400c84db1752 0x25c25d81270936) (w 0x2c42094c0531cfe 0x23f2097c28f14fa 0x22dc0f786930c62 0xc5c0968085062a)))) (q (q (q (w 0x2c440e281a3021e 0x335c5898c690a2e 0x27fc2c1828f0936 0x4bc00c89d30806) (w 0x4a452f81e509b6 0x39fc04b84bb024e 0x1bb425c83d5079a 0x3a12093c05309b6)) (q (w 0x1f7c41784bb025e 0x4a60298097024e 0x34cc7428a5f1cbd 0x126c3fa8e7f1052) (w 0x14fc41780970fbe 0x20cc09487ad106e 0x14c26d81271062 0x95418b8be280a7))) (q (q (w 0x10b47114127867e 0x296c04b8d568253 0xf1c1e98b3900a6 0x14c52d81290972) (w 0x360411e412f9cfe 0x395443a81c584c2 0x288a0f2c7d903de 0x64130823b09ee)) (q (w 0x243c0f2845f041e 0x1fac50583f10d56 0x1f9c3ec87e114aa 0x4bc25d80970936) (w 0xf1c1e9853703de 0x14c52d81290972 0xf1c29b82111cfe 0x39fc09484b907a6))))) (q (q (q (q (w 0x256a029c05314b6 0x1db204bc05704d2 0x30c4fe412f81ee 0x49e093834283cb) (w 0xcf63b181791081 0x10163e4816f0ed9 0x233221cc10f0265 0x4a460d450b862e)) (q (w 0x9e44c2412980a6 0x7045c382d905b6 0x20bc4f6877e8ab7 0x93c00c45778ebe) (w 0x32dc05a876c8b7b 0x18c62538e6c816b 0x1a4e3af83250fcd 0x1a9e0a288851989))) (q (q (w 0x2bc2376c0570291 0x1eb62b0855f043e 0x357c13082c71149 0x16da163c06104c2) (w 0x3c437248fd8656 0xb740a281490b86 0xb044c240f18582 0x3cc3e289f5058a)) (q (w 0x1b963f6876512ae 0x25c489caa707c5 0x1d940c4872300ae 0x250446e84c9095e) (w 0x33c423a864b0ca6 0xfc4436815d1006 0x1c8a48dc8691086 0x277c13487650312)))) (q (q (q (w 0x574401891b0686 0x3c248dc86d10d2 0x3c616f84af11da 0x19f434f85d30015) (w 0x180c43e83290bba 0x15c13486ed119a 0x132413289028017 0x1d9419584af01e2)) (q (w 0xb7c00587230312 0x214c48d82c105ba 0x200c067879f1026 0x210c1f8886d02ba) (w 0xcac5a145d390d2 0x60c0c387650e46 0x21b41f885d30f0a 0x200c0ae884310d2))) (q (q (w 0xcac53b87648ba7 0x240e55583410fda 0x12a448dc3851631 0x132426580a10a8e) (w 0x23742ac89a70abe 0x1944329894112c6 0x214c13489030c96 0x116c1b188031026)) (q (w 0xfc467884750186 0x12a4250891a930b 0x157c26484cb0a8e 0x258c46e89a70ac2) (w 0x192c32886531282 0x200c40988531206 0x11d4061845b06c6 0x62481c3f119e2))))))) (q (q (q (q (q (q (w 0x1c8c48182611bfe 0x33c40618803130a 0x1c8a481c84310d2 0x9a43f680511a26) (w 0x25041a1864907c6 0x246e355869f0caa 0x20d42068a3f06c1 0x126c25784a10eca)) (q (w 0xbd40d7891b0992 0xdcc1b1885505b6 0x21a4163801907e2 0x30544018ca119e2) (w 0x308a48dc2bb1206 0x2dac0d7802704da 0x246c07585af03d6 0xdcc2e9885518de))) (q (q (w 0x21a4163801908b6 0x3284678847508b2 0xaec4818c151006 0xad449586e49237) (w 0xbcc07482ad0146 0x200c67884751236 0xaec4818c150ba6 0xcfc3778868856b)) (q (w 0x20d402588c28dcb 0x126c25784a10eca 0x1fb402584389187 0xc5c195831f0eca) (w 0x3840d788c30dca 0x215416d82f305ea 0x12e15a85d31006 0xc7c3b28b530fd9)))) (q (q (q (w 0x2b8a070c3170656 0xb7c0054439865e 0x126c02286e50e46 0x1e7c42981370266) (w 0x38405585d3019e 0x305443482c70032 0xaec40182b51206 0x246e02281349187)) (q (w 0x16bc28d8027162e 0xefc41a88c3056e 0x2ac42a84390fda 0xb1c00c83f1056a) (w 0x30544018ca110d2 0xa5c0d282bb1206 0x12c2e98c390146 0x20d2013ccf108ea))) (q (q (w 0x3bc0888b050942 0x2ac4818c15004e 0xaec43483f1056a 0x15241328a72804f) (w 0x1b9450580f10d4a 0x1e7c4098853095e 0x6cc432404b87e2 0x1c8c1a089a304aa)) (q (w 0x1a8400586551232 0x282c16e82df0d56 0x33c3cf88530dca 0xb1c00c80e10156) (w 0xad44818c1510d2 0x6ba005c2bb1006 0x1ec078c26d04de 0x114032813501be))))) (q (q (q (q (w 0x15c13488cc8dcb 0x44437287231187 0x2c24d84a1106a 0x3840258765004e) (w 0x2ac43482c70032 0x174c4018855056a 0x210c15d8903182a 0x30c6ee400b90da)) (q (w 0x12e2e98cf1004f 0x12c60a816f1085 0x2e15d88030016 0x12e23384690cc5) (w 0x132c50589c7076e 0x192c34f83e119c2 0x180c43e82670cfa 0xfc4058814912b6))) (q (q (w 0xeec02540e185c2 0x33842658a0b138e 0xad61f8864b0d3e 0x24c6898297035d) (w 0x51416489b70fda 0x6f415a887d0c6e 0x994133823904a2 0x64650885504aa)) (q (w 0xb8404b8723058e 0x38402e80510162 0x21a443688031bee 0x1e7c00587431086) (w 0xaec60a88531026 0x1fb4212804a856b 0x14f41dc8865126e 0x204c429855f134e)))) (q (q (q (w 0x132c36f83a10f3e 0x195443e88dd028a 0x174e1a1864b0ca6 0x19240a286cd0591) (w 0x195444e863919c2 0x174c11c82b50d02 0xb841f880b107ba 0x38402e82c70032)) (q (w 0x21a443688031bee 0x1e7c00587431086 0xaec60a88531026 0x8e404982c8856b) (w 0x19241a18145064e 0x195444e863919c2 0x2b32049c2e10162 0x282c23384690956))) (q (q (w 0x24c34086ab0996 0xfc4070805d056a 0x21a443688031bee 0x204c4298c151086) (w 0x166c2cc82bb0f3e 0x125a049c00b0e86 0x199c0868ac50742 0x12843058765106a)) (q (w 0x11a424d84af0956 0x1aac2658a0b08ce 0x166c2cc881310a6 0xfc4049800b0e86) (w 0x42c395872281c3 0xd0c3f6876504d2 0x1d0c170864913be 0x200c11cc0930016)))))) (q (q (q (q (q (w 0x1440708655056b 0x20d40c28a0881c3 0xb2625784a10eca 0x38642180e110d9) (w 0x195402882b510d9 0x255a070c0e10d02 0x93c6e9820b030a 0x64391825500ce)) (q (w 0x2e5419f8a6b0686 0x1d0c40182e10126 0xe845ce42b58016 0x23745058093022e) (w 0x192c4a083e10ca6 0xad642180e1056a 0x65a2e9c3f11085 0xdf41d38221093a))) (q (q (w 0x157c03680a11416 0x177446e83e307c2 0x194c55e894112c6 0x29ac134864b0ca2) (w 0x19c11c463785c2 0x351c35580190caa 0x1c8c43684a11416 0xad441a88430c6e)) (q (w 0x1d0c409880305c2 0x38404985d30016 0x200c0bf88428127 0x21a400587430126) (w 0x24e12a8dea8017 0x38612a82631bd5 0x24e1a08cdf0125 0x87c0e6829f05cd)))) (q (q (q (w 0x157411f83410686 0x21f44b186290c96 0x2dc211cc2610c06 0x5ec3a142b590fe) (w 0x1f5416d82f1157a 0x18b20bdc2690016 0x2e1c0d887bb1a46 0x1f54134817b05ae)) (q (w 0x5ee63887230016 0x7043dd8d23047d 0xb9e00587d50362 0x348c2e9ccdd07c5) (w 0x258c2ac851105ce 0x192c328888d1282 0x1566391826918e2 0x225a31bc1b10c49))) (q (q (w 0x244c0a446398c0a 0x1b3643e89410ccf 0x2aa2372c2611005 0x1bc26483c103b2) (w 0x177434f855f0ac2 0x524301887d12c6 0x38402b83fb02da 0x210c40988530e46)) (q (w 0x207c00587d510d2 0x2c0410784de81c3 0x18400c81c112a6 0x5b640f800b0faa) (w 0x766421816f1005 0x31b43f68aab10d9 0xb4c12a826d04de 0x200c17881c103e2))))) (q (q (q (q (w 0x1cae42a800b0faa 0x1414f83f70f59 0x257c11c88a5039e 0x24c39587bb0dca) (w 0x180c43e89630c96 0x21a43cf88530292 0x1f54421880303b2 0x1440b641d98016)) (q (w 0x165c3c280e103b2 0x210c230846508c6 0x304c21f881f088a 0x13241e0855e81c3) (w 0x5b61fb869f0da6 0x51c009808d017d 0x22340308149047e 0x17a41a9816d10fa))) (q (q (w 0x33c235868b0d1e 0x5bc070881310a6 0x210c3c2800b1006 0x8e6030878483b3) (w 0x198c17289c710d9 0x192c0b688a519be 0x200c3cf881310a6 0xfdc4b243539086)) (q (w 0x1adc48e865119d2 0x2bc06885bb0686 0x8e40a4823f015a 0x1d0c1a9887d111a) (w 0x1e7c409885303b2 0x210c3c2880302de 0x8e603083e283b3 0x11ae1f4849f0991)))) (q (q (q (w 0x31ba0ecc1d910d1 0x17a616a8459055e 0x258c0b68c430abd 0x180c43e82e305ca) (w 0x5bc0a4895b119a 0x17a62f485ae82db 0x132a345c8dd112d 0x177434f806f01aa)) (q (w 0x180c43e8269012e 0x1940a487231b5a 0x25e401884300a2 0x3561dd84f915d9) (w 0x35402587af0a29 0x1b0c33e869f0992 0x119c2ff860310fa 0x13d450b40d587e2))) (q (q (w 0x19fc36983df0777 0xe9429686c70e06 0x17421286630a82 0xfc406a8149028a) (w 0x204c429846708d2 0x217c40188430f3e 0x35614b81ef10d2 0xa1417e831f10d9)) (q (w 0x52402e80070c66 0x1aac07e889d0b9e 0x3541f8888f142a 0x1fb44328bd9052e) (w 0x7bc105820f0402 0x204c61181bb049e 0x200c6fb80970f3e 0x1e1406287431086))))))))) (q (q (q (q (q (q (q (q (w 0x1f540f8881f018e 0x35643480ab0016 0x268a142c3c507f9 0x18f409d86f70936) (w 0xc7c04382fd0eca 0x21940f7802f0072 0xab413e824f10da 0x214c3f682950556)) (q (w 0x200c421879f1026 0xb5413c886909ba 0x2c3ea81f101aa 0x390c3b243a592ba) (w 0x125c4328c7f0936 0x215470d886d1736 0x137400587d51006 0x21b227cc869103e))) (q (q (w 0x252c41a8b0f1c82 0x36b413484f90fda 0x19401980370e46 0x217c26e83a5006a) (w 0xb5c0dd81f110d2 0x5bc00587d501aa 0x2f421d2c8431006 0x45c70a44f99292)) (q (w 0x3541d287851c36 0x2c3ea81f1103e 0x22e408b8e1a81ab 0xb5c5c38247103e) (w 0x318a123c00b0faa 0x31c40f81c109ae 0x35400587d5048e 0xe96537886c848f)))) (q (q (q (w 0x21f45ad44d787e2 0x14403281491b5a 0x2c0426f820f12a6 0x209440f80e10382) (w 0x1e140b7800b0faa 0x135a28ac8431006 0x1fb426f88cb0a22 0x25c4a9820b041e)) (q (w 0x5bc06a825510d2 0x1d0c42188030f0a 0x91c0558515018a 0x1fb204bc00b0faa) (w 0x1b7c12186551556 0xfc44d38243855e 0x21a4436858f10ca 0xd5c2d7827d1636))) (q (q (w 0x114c1bb8455144e 0x35412a800b0faa 0x210c401878502de 0x137412380ab0a2a) (w 0x2c6c12142af812e 0x21942178c6f134e 0x16bc13e845710da 0x35412a800b0faa)) (q (w 0x1454401878502de 0x25c26e82470156 0x90e42183f1055e 0x17142eb80890039) (w 0x17410f85130342 0x157c2b0829f05ca 0xd041a181490dda 0x195444e85ef12c6))))) (q (q (q (q (w 0x285444786ab0d4a 0x1fb200ec3f102de 0x3bc3b28439074a 0x2f641a081450242) (w 0x1b7c1368655113a 0x15c2b08d390e46 0x90c0b6851103ce 0x7422f846708d2)) (q (w 0x1e7c409885307e2 0x1e140b780d504aa 0x3143a188431006 0x1f5412380ab0a2a) (w 0x21a404b885f0016 0x268c0888d40803b 0x1d9448c8835008a 0xc7c043864d115a))) (q (q (w 0x9f443688651556 0xaac15682770fda 0x204c42981a90512 0x5bc06a82550f3e) (w 0x210c40182470f0a 0x2e1c26e82d70376 0x1f5400e82d504f2 0x17a204bc8690016)) (q (w 0x1584265851108be 0x1944329896311ba 0x21b419587648243 0x8a416a829516a6) (w 0x1c8c1fd81210682 0x6ec04b8bd904da 0x2e1c40f886905ae 0x95400587d5003a)))) (q (q (q (w 0x91c3c2816f01aa 0x171a00ec8031086 0x8045ec4097815a 0x2c3ea82ef05d6) (w 0x14f469340d5803a 0x9a41fd855f1c82 0x2d7c41a85ed0e46 0x1944329896311ba)) (q (w 0x2f6416d87ed0c92 0x1d0c0bf82ef05d6 0x210c00587d505e2 0x21b4434801d1006) (w 0x44c63f412181aa 0x5b4547876482db 0x194c46e8b5f106a 0x21b406a8121024e))) (q (q (w 0xbc43a1817f10d2 0x215400e82db05de 0x2c3ea88031086 0x3560f18a8a803b) (w 0x137a090c9870291 0x309c121cdc50422 0x31c40f827105de 0x88c00e800b0faa)) (q (w 0x88c00e8270848f 0x8f427d88e68557 0x210c0308ced07e2 0x217c3c2801d0f76) (w 0x90c12a81ef0156 0x6940f18c2510d2 0x91c00587d50556 0x91e37288688487)))))) (q (q (q (q (q (w 0x5243018629047a 0x7bc055801d0f76 0x743dd878500c2 0x1d9456e886c8557) (w 0x21a41cc86e5030a 0x8241088c99184e 0x210c6918b0109be 0x90c00e87bb1006)) (q (w 0x304c40f802f006a 0xaac06388250182 0x3332121c00b0faa 0x210c43486e507e2) (w 0x90c0f7801d0f76 0x31c06088251826 0x90e00587d50556 0xaae00e82470f75))) (q (q (w 0x237426583f110d1 0x304c155823b0c56 0x210c06380c1104a 0x6c40f7801d0f76) (w 0xaae00587d50486 0x6c41558da90f09 0x2ac00e87bb0486 0x3043a1424383de)) (q (w 0x1f540b7817f0f0a 0xaae40188430016 0xa7c172821f09a5 0x90e1558242855f) (w 0x243c1a182af0681 0x2fe442142af8caa 0xabe1578a068733 0xc5c4018be112ad)))) (q (q (q (w 0x6c0218070874b 0x28e41fd8af1069e 0x6c55187228037 0x6842ed83a5023e) (w 0xa7c17282af042e 0x17844b183430682 0xe6435586a50caa 0x210c3cf88530dca)) (q (w 0xaac00e87bb1006 0x304c3a189610486 0x1e1406080c7104a 0x6e434800b0faa) (w 0x6c09f80e11125 0x743dd80ab0556 0x73411d42439086 0x20941218868855f))) (q (q (w 0x11a423381d88487 0x76600e87bb1086 0x21a21ccc46714f5 0x2ac00e87bb1126) (w 0xaae15588430036 0x1d0c155824703b1 0x2c3ea8243018a 0x743dd801b027e)) (q (w 0x4c0e68b828037 0x51c11f823d011a 0xa7c44e890f0292 0x23400985c68487) (w 0x223461d8147047e 0x1a02009c06110fa 0x8e41a183410486 0x116c36683630c96))))) (q (q (q (q (w 0x200c3cf881310a6 0x384412845f0036 0x1e1400e87bb00c2 0x7dc555887281c3) (w 0x1fb4365834f048f 0x32442f18af109a6 0xb6c14f81d7043e 0x195448783430682)) (q (w 0x12f451c874b0d56 0x1f543cf885310aa 0x6c40188430016 0x743dd88690dca) (w 0x10403842ab89e2 0x1eb40f783890466 0xa7c0eb831709a6 0x17844b183430682))) (q (q (w 0x1a9429e8655121e 0x12f451c874b0d56 0x1eb2038c21307f6 0xe140eb888d0da6) (w 0x1e7c16b817b05ce 0x13c400d800b0faa 0xd041a1829f05b6 0x210c39183fb0ab2)) (q (w 0x743dd88690dca 0x1c4155417b9006 0x214c391827302f6 0x200c421800b0f3e) (w 0x743dd88690dca 0x14fc436407189e2 0x1eec37282f91a1a 0x91c3f686eb003a)))) (q (q (q (w 0x17241a7861b0d9e 0x87c26987ad0b86 0x157c16d829f03ae 0x243c4b183430682) (w 0x132c35586a50caa 0x1f543cf88531446 0x6c40188430016 0x743dd88690dca)) (q (w 0x75e0eb8af082f7 0x5ea119c2af09a5 0x13c4434884307e2 0x34cc1dc8ac482f7) (w 0xe641a984ad1282 0x1d943a1846908ce 0x19946ee8185030e 0x204c429843f0c1a))) (q (q (w 0x1c4278801b1006 0x743dd86e501c2 0x21a442183f102f6 0x299462c42478016) (w 0x91c4128c13030e 0x2c3ea83f101c2 0x21a4372801b1086 0x5ec038801d0f76)) (q (w 0xd0c121834080e3 0x2240a240e18caa 0x354a044c0ad01b6 0xb5a0bdc655121e) (w 0x116c2f483910a42 0x91e23a82f10487 0x149423382c9032d 0x132c0288d230f0a))))))) (q (q (q (q (q (q (w 0x8ec43b8239140e 0x25044b188dd12e6 0x144c27b8213111a 0x2f6432586510ca6) (w 0xbbc4528d47157a 0xd8c12182db05d6 0x1b94401881308b6 0x210c1f8885f0f76)) (q (w 0x207c123874310d2 0x1f5400e801b00e2 0x1aac26542438016 0x1e140ec806101c2) (w 0x200c3cf881310a6 0x210c1f887bb0dca 0x207c123874310d2 0x1f5400e801b00e2))) (q (q (w 0x53c4ab41d98016 0x348c45c8159030a 0x19540bd834100a2 0x90c22f84cb0d56) (w 0x1c440f83f103b2 0x2c3ea88690dca 0x743dd88031086 0x35a4391400b8036)) (q (w 0x6043c287430eca 0x2c0b7817f02f2 0x2e42188030036 0x4d200dc1151455) (w 0x266200ec0450212 0xb8419f4071841a 0x76603086f2829f 0x337a121c3f114b1)))) (q (q (q (w 0x9844e042478656 0xabe131887a8557 0x120a164c119092d 0x19e41f142e78942) (w 0xd4e36c8a70869f 0x6ba1ccc4a10fed 0xe961058bf31332 0x143a1dcc9470905)) (q (w 0x2de4127442f8382 0x114e2888d388873 0x212256c8db0df1 0xf6225ec229045a) (w 0x22c2269c02f007a 0x1f7a26bc1010df6 0x39ea27bcdc10d4e 0x98455e44fb82ce))) (q (q (w 0x49e10681268a2b 0x5122acc2031a21 0x49c00c458f8892 0xe9c52b412792e2) (w 0x1f422edc4a10baf 0x8ea2eec8210b36 0x19544878343057e 0x6940d482708c37)) (q (w 0x514077810484e3 0xd0c1a082c1062e 0x174a319c655113a 0x2dbc12981e700a2) (w 0xfec26445d3837a 0x122625184888ccb 0x6ba347c2691b7d 0x2e42353c331065e))))) (q (q (q (q (w 0x1ade11f82411bca 0x1b2e23084630cc5 0x1b361f783eb0cc5 0x1222367c4650995) (w 0xa944c4448981f6 0x36c0e980090432 0x52406e83430112 0x2266408db28013)) (q (w 0x31b46c882b105a9 0x226206dc1bb10a2 0x192c43e814700a2 0x58c16a82db13be) (w 0x3bc18381150f06 0xcc43b1880110d6 0x26f46d940dd81b6 0x36c11280dd03a7))) (q (q (w 0x1ecc6d940db8382 0x22206ec0db0382 0x37406d81c10072 0x364206ec2d701b7) (w 0xac41268bef0452 0x37410580db0433 0x94c0198ae281bb 0x36e06d820b01ba)) (q (w 0x2a72004c009067d 0x19413b40dd862e 0x82c152cc2304a6 0xbac1778d908db3) (w 0x7fc10c830e8dcb 0x36c16782cd0dca 0x1b9616889208433 0x34a2375c5931045)))) (q (q (q (w 0x31c08a8823137a 0x142a379c20b01b6 0x14412a8ae302de 0x93437288411002) (w 0x36c05582d304a6 0x1bcc3c1820b0432 0x82c01981d28433 0x74e4ae82190382)) (q (w 0xc541a080ef1101 0x3644186876302c6 0xc5c0e982550452 0xb443c1820b0156) (w 0x200410c81bb01b6 0x70410580890de6 0x4043f540898432 0x36343fb40db9066))) (q (q (w 0x866130823a83a7 0x227411e81491915 0x23e46f9423b921e 0x142e2c8800a861b) (w 0x281a372c4030915 0x1aac50546f38b96 0x1cae3258cde8e47 0x2392379c6f319bd)) (q (w 0x8445f0474383de 0x1e7e030893c8f0b 0x1eb612a826119ed 0x12623ddcbd11089) (w 0x230a3eac497131e 0x230c38e47ed82d6 0x20f2401c50b0ffa 0x28bc40f48138a16)))))) (q (q (q (q (q (w 0xc5c4018d2e9043 0xcc055828f15c6 0x2240348065116e 0x320c1ad85549007) (w 0x137c6dd85af0a6e 0x200c2a685a30a3a 0x82c166828f0346 0x8a436c4803806e)) (q (w 0x200c1688ae31846 0x2eac38446d98066 0xfd46de48038f06 0x1de40b381d2904b) (w 0x206a0e9cdf70e72 0x269a41ac34111de 0x164c005484384c2 0x1fca42ac00f10a7))) (q (q (w 0x2cdc065485f8b26 0x241c71a48659646 0x2102434c7f71082 0xcac4bf486d9b92) (w 0x31c147885490e7 0x2206129801890f7 0x15de28585771961 0x46c64484511459)) (q (w 0x20046a183409133 0x21ac13088049187 0x1dfc030857691cf 0x1de469f87708aef) (w 0x272c41948ef8f06 0x1fda481c8410ec6 0x30ec449887d0e56 0x23ba481c9030e57)))) (q (q (q (w 0x1ff2477c779183a 0x21f4285864b19be 0x24864778db31876 0x227448c85b702c1) (w 0x2e8c1f286810cf6 0xa40c583a1097a 0xdd426f80c512da 0x2084286850906c6)) (q (w 0xa3c4b48b770346 0x1dc20b0c31705a2 0x195444e83411876 0x252e60e8778897b) (w 0x252661d894919a9 0x1e1c3bb82611069 0x20d63c187790ee2 0xd8c26f8a431291))) (q (q (w 0x3c5178457143a 0x31fc2aa883510a6 0xc5c18381610662 0x13bc2c1887b0156) (w 0xd5c1fe859f0b42 0x31bc641835b13ba 0x5861478d050512 0x33cc67f8bb11185)) (q (w 0x62c1b189e70472 0x192c00780c508ae 0x180c43e88530cfa 0x20d2183c0ab028a) (w 0x1dc43a387870656 0xcc016810f060e 0x584189430781de 0xff468289dd060e))))) (q (q (q (q (w 0x31bc641835706b6 0x21ec2c185a10512 0x28744104161851e 0x84410284df035e) (w 0xd5c2d084ef02c2 0xa3c1448c6f1906 0x22dc087891a82c3 0x94a183c15d0e16)) (q (w 0x1b66168820b0db2 0x16bc288851d1241 0xd7c1ad8c7f10ca 0xd7e18983170156) (w 0x13ac490851d18fd 0x208618983170a22 0x7b45f2872b1b21 0x29c09a807300ea))) (q (q (w 0x36ec286881f018a 0xd7c41085af08be 0x1ac00c80ab092e 0x1ce1898331062e) (w 0x1dc203ac72b1b65 0xaae3c187790556 0x36ec286835f80ea 0x2ac41085af08be)) (q (w 0x31fa395c313062e 0x11442d784eb1ada 0x12dc5168417096a 0x64039849b0e56) (w 0x1ce0158033006e 0xf34062818b13ed 0x12ec3ea841706aa 0x282c54c8832882f)))) (q (q (q (w 0x258c33e869f10d2 0x143c301887d06c6 0x137c47789210292 0x117c48182aa8e57) (w 0x25a439585110b5e 0x68c4b68417092e 0x5840398b7916ee 0xb340558289051e)) (q (w 0xdc028801905a2 0x21ec36c806b0056 0x1ce0198313062e 0x2940718c830b5d) (w 0x11b42d742ab859a 0xaac06580a70876 0xaae43d82cd0512 0xff41ad8ad9103d))) (q (q (w 0x79c1bb8085082f 0x31fc28f851d03d6 0xc1c15584eb0b4e 0xcc01b828f092e) (w 0x57436c806b0056 0x1ae43d80730e16 0x1e2407681290195 0x31fc28f851d03d6)) (q (w 0xc4c4a684eb0b4e 0x207c06281d28253 0x4a42d78dbb0a1a 0x574385806b1882) (w 0xdc019831300e6 0x21ec16882cd051e 0x20ec3db803e80d7 0x1c2c6fb83070262)))))))) (q (q (q (q (q (w 0x125403a894a80e7 0xc5c039835f0936 0x1dfa039c45f0626 0x142c2bb407580c2) (w 0x4c65da87f68253 0x1c2c1af8129108a 0x46c087899312d2 0x11c423680a700e6)) (q (w 0x117c05580c508a2 0x17c441d407389ba 0x1434039881e8253 0xc1a039c0191b76) (w 0x341464181610876 0x58643d86d90032 0x1140f581e700f5 0x1c2c45b810f18fe))) (q (q (w 0x207a155c4eb02ba 0xeb460c8361081a 0x147c28e8789162e 0x13ac00c8c7f1042) (w 0x2ec4420435f8556 0x1a041f0843b99fe 0x12f66798ba3097a 0x62a142c3970509)) (q (w 0xa14040807f01ca 0x8b401f83a1097a 0xc5c1af8b7916ee 0x64055828f0626) (w 0x21ec03582ab0db2 0xf9c2b088c281cb 0x8b603d807d04aa 0x33cc4618a0b1759)))) (q (q (q (w 0x3141ce818b045a 0x258c325869f001e 0x514301887d10a6 0xb4087896911de) (w 0xaac07280ef0236 0x64055828f0a22 0x396035887b0db2 0x1ac07280730b5d)) (q (w 0xb441668289051e 0x1ae0b086d910f6 0x940f6812117c9 0x22dc1398cf31746) (w 0x252c59e40258032 0x1e0c3bc87710f0e 0x36cc449881280e7 0x33bc385407380e6))) (q (q (w 0x29c012807302ba 0x207c062847108da 0x16bc284845f1132 0x9626f80190156) (w 0x1ce0ae807b116d 0xd403f8883082d 0x3961bb803d005e 0x8ec09086df1005)) (q (w 0x1cc0728cf31746 0x147c28e81eb03ce 0x144427585a7035e 0x844017803d004a) (w 0xd4182830b040a 0x640b0806b03de 0x2ac144828f0db2 0x9643d82d1059a))))) (q (q (q (w 0x1ae08d810f12d1 0x14d2072c9931735 0xe9c3784161841a 0x3d42c78abe8317) (w 0x150a0f5c8f110fa 0x24642dc81eb0ed6 0x129c429864b0c9a 0xc5c588874e83db)) (q (w 0x1d8c1308cdf1556 0x7bc5a68636845b 0x235c18b8c53052e 0xa3c3d98ce3137a) (w 0x13dc0a480ef01fe 0x8b4325887d13a2 0x1d4c3ad87470166 0x1d3439387510e92))) (q (w 0x11ec429859b02be 0x1dfc19581ec82bf 0x165c32581eb0ee2 0x2434049878283db) (w 0x23b887e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(2,31738066279019207557824551),(3,1805979736741134342),(4,29233222134314316329596799643072931738253860741142),(5,1982578),(7,1753174),(9,1022662087549966119252370128927),(11,127242025229758921382625287),(12,1425454),(13,129205167079583),(14,8117288055794293702801),(15,11621863147636018077725),(18,102816619585687),(19,118208238706841),(37,123314123386405014953541657),(41,133605495619799),(45,1002758937318736161087940681743),(53,12550627421),(56,1058448728514699406),(57,6493965560761608634401),(58,1035914782559297551),(60,584374197026853189020225249420),(65,62870636585526976587088008),(67,2535548817783202240660741470543901),(68,102816619552880),(69,100066229706806),(73,96722588789153246367678496),(75,123615100178952994213257222),(76,127242468005662085500534803),(77,703177750965524787600633831443),(79,12987327536356194172960),(80,106390084321065885076029457),(84,65289816399338940839149704),(90,963870386419859479),(105,212523165492200682788326650029407069528578917757329434),(106,8929061901823307538601),(107,788217906391629969),(108,126458468679770),(109,981886980864598043),(110,1292637001266692128),(112,71946493676246668789299004826024402958),(114,129207784399018),(115,1040432130646196270),(120,1026919682966675601),(123,12215115830),(124,129207784546474),(129,127008962429102),(130,73450656103665879947215002),(144,14508844018487257410486286),(147,96722736381093845670297617),(148,15369224225),(151,12214255646),(152,85770296361021),(160,10551785333982039891993),(167,11806208974138932199449),(175,391236206129518335800679718940),(176,1062978719843836079),(182,68916852234211894783967389),(187,85771571437601),(189,1072111387911702669827462397966),(197,32342123342418310018056206),(202,34156102444244243623182365),(203,307042076882487431396084695084),(207,1271288134118283426971757827006145081196797986),(208,14905419600110310195234),(217,129204428857489),(219,10846928735012546469894),(220,10847144912192706764806),(226,747772004608661836083826647082),(229,539774199436235667700298629137),(233,10604445729),(234,109412398870107955571154991),(235,31738066224965565326655522),(236,2730433400723600564250),(240,128104850071694),(242,968361341327909006),(244,1040455771153162409),(245,124826202971104286670577693),(246,97022126758201270527590429),(248,127005875372207),(252,1342104577880981547),(253,1342130966160048171),(254,1342130966965354539),(268,11142342363015744405542),(269,500184299868538469886584078382),(275,1067478468093370536),(278,6490972767341739424982694212403228),(281,411078048925822023393198867443441444667426),(284,1504246260704862239),(285,792351446438289096968233025566),(289,4169401058205423108110),(291,96718677764131256539545629),(309,2271877479334687806636249575604240),(312,12148154542),(314,129204361674894),(318,15772434607),(320,11585073225236054728730),(323,37782510941182860168790047),(329,8929070911221921120426),(333,86446239594483644998475808),(336,14020088496554242351149),(338,788224504199708838),(339,63140865383266934065693321275441217602),(343,11142342353119804121105),(346,11843219540481889509390),(353,37781330205429361757511722),(355,4169256924873861890079),(356,990912328102273183),(371,12765709902292852555850),(381,109411771653769707727052827),(387,990894732963119137),(390,10588994080701652656157),(401,1032515439619671655611281924127),(412,898782251622495135889449558077),(413,252565762575990229080561827846),(414,85769423691809),(423,202865264607246),(424,129208053096635),(425,37783101309056862373797917),(434,13577366650333239771233),(436,309514329630174497402702397472),(437,31133049948863736691679246),(438,247614305093047990156351782930),(440,12027736550504451858438),(447,87971601760283),(453,133604757168309),(455,8966144560948835467414),(458,1094495120404390089),(460,68725718605888),(461,1094502817254269082),(466,8412557569709665632398),(468,1486246157188956235),(476,1878051628255952970),(477,13577312604388663763015),(478,517249969260297448407461202620828797698114),(479,309514329630138465305336471574),(484,15435751488),(508,111234162421339913628229664),(511,1712272),(512,12416573609),(514,819741997962543137),(517,12470512451469814947858),(522,1094498968896454834),(526,2957581),(527,27808651491859996669722653),(530,123615100291544634567647238),(535,1040455772025577647),(537,1441204661343617056),(538,1094503917571219669),(540,6973675500414187045006),(541,1179729),(542,73752592532275843088703636),(553,8596691698439032274976),(565,1585320401255899168),(569,1026940026482163865),(571,7859141725703172726934),(576,9003105606939157643476),(578,710651029405472784137509625887),(580,12765583798203610259485),(598,13023964328121953173595),(600,2028478672963555933725056765018140),(601,2515266406971510306941989988876316),(605,14832844956),(614,114856586921469712085499963),(616,1022604971449958754996294475818),(617,1062970472298815659),(618,194621209362531),(619,27506087995559712257204238),(621,15705358563),(622,16242229475),(623,16242262243),(624,12987016787981636984849),(635,86446239720617418101612566),(636,1292595221972467726),(637,2398346975798534291481),(645,1982567),(650,34155991687204313848209440),(651,73450729886136926427529384),(652,1621353597059530792),(656,128108541313191),(660,571966081251154743316080975932),(664,37783211921949166198521888),(668,119853277724753),(673,1053929182612791326),(677,277331515939561726010775109666),(678,127008761045161),(679,1058458625931321514),(680,1067481765285863566),(681,15906717868),(682,15906472108),(683,129204428857453),(684,1058442131310518414),(685,4685689757393953241241532473016346),(695,309519165923789298674753200160),(708,1675403390463148084),(718,1751962934055714870),(721,127006881996969),(722,1094503917571203273),(733,1751936541212688390),(734,96768432914478),(735,1769950939722170374),(736,14362787964),(737,14315123789751604543522),(738,1823994135250616326),(739,1842008533760098310),(740,15089887040847405711394),(741,3023169),(742,1932159145617358880),(743,3547451),(744,37783101309053563839332412),(745,12323465468970580385872),(746,8966158054153451397289),(747,3948040131521341022225),(748,104580717454763507384549435),(749,4612167956919937654801),(750,128657223237738),(751,111526358554691710335696904),(752,3547409),(753,14647165183078376472610),(754,12802603372845937917984),(755,102816149790865),(756,73148572348830995663216790),(758,11745468561),(759,3547417),(761,3318043),(763,3416349),(764,34154552751076428336021521),(765,3547421),(766,3023135),(770,3514655),(771,1950141653927059470),(772,14794739135668052885538),(773,14499591248083033849922),(774,1801502529956790326),(775,1765473732937826358),(776,1837531326975754294),(777,11806479192865420779552),(778,3186983),(781,130868618297737561342558240),(782,3219755),(785,3350827),(786,19647258394225192691089440),(788,3481903),(790,34155991687194967395319822),(791,134155989614649),(792,4612095886679368613917),(793,589409439432289817642180869007072496451615),(794,13355929156955920621615),(796,710632896440371636154793197594),(797,1094495120403980438),(798,3383611),(799,117570471193471488694116358),(800,96218677100593),(802,37783211994004011390222362),(803,3350845),(804,11806479192865622130720),(807,1032515441575152628765896966170),(810,3547457),(811,3187015),(812,1040455773099319471),(813,3219811),(814,14647165200672710262850),(815,3219787),(816,14942313105852063088706),(817,15052993570294320398402),(818,12987016787981905428497),(819,827030392408698227363630276622),(820,3285353),(821,34155733486844772838801434),(822,1292595221972615200),(823,3187019),(824,32342160285472444234817567),(826,11585118278274758623261),(828,3023183),(830,3481935),(831,3514703),(833,282280555275775397087943393298),(836,237499880882190),(837,874040981626041832441477595162),(838,247614909629780805311978291224),(839,111225787599529899735916561),(840,2842945),(841,8486340029207381065789),(843,3514715),(845,120960977551517),(846,102266997989527),(849,34155991763780352531103776),(851,1026924631440031901),(852,1558304301049856026),(854,824256049930616982),(855,11806208973589243494429),(858,3383655),(859,91282533294879697443012622),(861,32342160285460896812359702),(864,37783101309053563100954672),(865,3416427),(866,3948044635120968810538),(869,123314123386405015691821122),(870,15053052125886106181698),(871,12986944724889504055321),(872,64987511112390551940628494),(874,102816284008621),(877,34156139261156903793066016),(881,35365286459720864111280180),(882,1558361475654434842),(883,1562766664964194318),(884,6973711533059362496566),(885,14362239088),(886,1288047087694561297),(887,1445717609303212064),(888,2951812335760220307470),(889,34156139337718097458356256),(890,15200409883151800991773),(892,13356005721448725102683),(893,1292583126337929242),(894,118209782366361),(897,3383659),(901,10604478497),(906,1445740694684819470),(909,810742502202146832),(913,1945617167941337120),(922,1288112508703596570),(929,6309146801864008130574),(933,34156139337730741036646417),(938,7895909108658951888924),(962,129205234262175),(964,8412701696994047139994),(969,12765583798204147130397),(973,37783212016547850265255962),(975,19647258394225192422604831),(978,10551947470166701629462),(981,11584825526706189361181),(982,747675611052908593),(983,123616834470152191827386402),(984,10551929453568162258958),(985,1094478076094898330),(986,282280554205729115229634494482),(987,1026942225639629000),(988,289712427268365146958739079202),(989,1504270452846575630),(990,1094503916765667511),(994,86742825904327642453377050),(1002,986400482137440410),(1006,7896044216647773003834),(1014,4169256927621567135761),(1035,15436791932),(1036,34155733486812333823180822),(1037,14020088509750865256508),(1039,16242229462),(1042,4169432591647608283150),(1057,111225787599529898595065903),(1065,1982551),(1066,1982678),(1071,14362239040),(1074,1026940025743589527),(1078,117657945636953),(1079,1094495120471548102),(1080,783705507583754289),(1081,309519165923766780675810918429),(1082,15771983918),(1083,1504264404458881094),(1084,125359158403281),(1086,3383583),(1087,2629919),(1088,93469629595694),(1089,8412701700842472407194),(1090,10551947470165694996502),(1091,1292568830941724704),(1092,837722313356206107),(1093,1094503917638443206),(1094,3383599),(1095,12986944725439260139551),(1096,3579060207449847095310),(1097,34155733468806181718056982),(1098,711647912471961630),(1099,1059731987518848873676346228762),(1101,584376615431939793531317059724),(1102,3547423),(1103,1058448728514674830),(1104,1094477526137757846),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1107,981870488190722141),(1108,14206428078128464511811598),(1109,85769423659067),(1110,3732416480631746550397719739105311),(1111,10201727009),(1112,10551947470165694996494),(1113,86441775180659589822799886),(1114,11142315338119512449038),(1115,10604380193),(1116,968374535870169230),(1117,11806479192865622130736),(1118,129758144053391),(1119,1044962120432017454),(1120,14508844018487257410519054),(1121,1441237650182111264),(1122,309504657079788838461712367642),(1123,1445688469694595114),(1124,309514328670813196232205615135),(1125,1044962122311065775),(1126,19647258394216945615552526),(1127,3121505),(1128,968361891486441614),(1129,37783101309053563839152154),(1130,240188176272882659873069162527),(1132,309517654212968340240143351840),(1133,2974049),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,309514329667031956752364208157),(1138,2951812344557387202574),(1139,8321900591),(1140,3874280170224311721998),(1141,3121439),(1142,1292586425543950368),(1144,3383643),(1145,2892123),(1146,1585350638228439128),(1147,3416379),(1148,2580767),(1149,86322065391674),(1150,14020088509750529499165),(1151,1873550777474744352),(1152,86871083286543),(1154,34154552733070276633559054),(1155,15704367200),(1156,8966153550553756844182),(1157,14362787904),(1158,117659959279646),(1159,3547439),(1160,13578424996245335941165),(1161,12323397936960361390094),(1162,1040432131183337622),(1163,2892119),(1164,3416445),(1165,8117288054694580748433),(1166,14315123807345938333762),(1167,98967590600828),(1169,6936818046562217615533),(1170,96218006151322),(1171,133606032556210),(1172,16309330098),(1173,12617998514),(1174,1094492919501873311),(1175,2892079),(1176,1589797059895279630),(1177,96217939001494),(1178,102816082550934),(1179,1062978718233223343),(1180,12214599767),(1181,1094504467595583658),(1182,19647258394225192422604814),(1183,1040432131049119886),(1184,3383631),(1185,4169401058205691543566),(1186,194069171585038),(1187,3416411),(1188,2730433400723600564246),(1189,119857371389982),(1190,14832607381),(1191,842268248410013742),(1192,1044962120432017583),(1193,1040432130981970062),(1194,85766269542459),(1196,133605831139541),(1197,19647110820264355939139598),(1199,14508844000472858901004302),(1201,3481969),(1203,1012721393541574235948188950542),(1204,14631010397),(1205,1058456975791464618),(1207,128651182694475),(1210,792727553399988360),(1211,716158662750707862),(1212,968361341596418201),(1213,2974017),(1214,120960977617053),(1215,309519165923766780676683456544),(1216,102816753819802),(1217,1022612225890252600466699935773),(1221,2170465435547780508135207559380998),(1222,19647258394225192691040270),(1224,19647258443765338347929626),(1225,15772434587),(1226,6863017558368784269427),(1227,15772434575),(1228,96218677321870),(1229,96218408771726),(1230,819738702581866553),(1231,95667175825457),(1232,79169199677487),(1233,14020088508102268911676),(1234,1094495120404332698),(1235,13577366650333239574576),(1236,702630265642000443),(1237,96768768606367),(1238,1932106369059192864),(1239,99517681959056),(1241,71635164107590728847581198),(1242,1035928531555958934),(1243,247607957310063223078939590662),(1244,87971601793169),(1245,1094477526070509718),(1246,1094477526070542490),(1247,14564376775),(1248,29319845722916825407553568),(1249,3023201),(1250,1094495120471548054),(1251,123617277192009961460531234),(1254,111611168940177),(1255,120410617782426),(1257,1094498968359362743),(1258,124807925784691),(1259,103916332564659),(1260,7017998479299053705291418459914246),(1261,1292566082363932698),(1262,14765744338),(1263,11806479192865420607517),(1264,986391685037965471),(1265,4169401060405654667278),(1266,13356005721448725102666),(1267,62871485144761566481203340),(1268,12986944727638752886807),(1269,106397794988025603334340622),(1271,134702725243050),(1272,1292586425275514912),(1273,29319698112917294823981070),(1274,10551803340134145040406),(1276,12765709902292852490266),(1277,29319845736440270149648410),(1279,1099011914909311159),(1281,4169450606599229603872),(1282,13577312604388663763017),(1283,13577312604388260847663),(1285,1585329197751697440),(1286,133055538471123),(1287,716157013416132753),(1288,194069171617862),(1289,3579064711052293357600),(1290,29319698112917294823981078),(1291,1657386792527921249),(1292,100067437764751),(1293,94904624852840169098043423),(1294,127008761110697),(1295,7453250304037310570638),(1296,1094503914618151066),(1297,34155991763778153507848224),(1298,133605831123154),(1300,9039999095634050605222),(1302,120410617757883),(1303,1035946675981140168),(1304,133605830877365),(1305,70428452361209932601024662),(1306,4612122915974116999197),(1307,87421510336545),(1308,34155991763778151293124625),(1309,4612172457219889520669),(1310,65289927034732198289293326),(1312,824246703410585742),(1314,8486331036855090659496),(1315,1562802403186180128),(1317,1044962122311319752),(1318,133604757135541),(1319,64985297241889630476386318),(1320,12987070831177098764368),(1321,3579082725450802528270),(1323,436899746356125713),(1324,3579064711052024610830),(1326,15839617250),(1328,1558330689396105298),(1329,4612203982417885093917),(1330,87971601801366),(1331,1094503917571195046),(1332,100953275899622720009322576),(1333,96718234826095206831693841),(1334,109962371203209),(1335,309519165813032273038830600224),(1339,968376734893449369),(1340,1657386792259428400),(1343,1950076232918024206),(1344,1657386792527601681),(1345,2951812335760220307473),(1346,4169446095848346984465),(1348,1053962170041630779),(1350,1932106369059225632),(1352,309520072064724675183499501597),(1353,133055269535772),(1354,129206173704365),(1355,4612208486017445355549),(1356,12323478936883206602766),(1359,19647258430245742634549270),(1360,4169450606598088638534),(1361,10671595665),(1362,129207784677578),(1365,11806479192865622065184),(1366,114859759342597481028821024),(1367,1878069771875745852),(1368,13577366650333239771216),(1369,1288114715712815135),(1370,1094503917571096746),(1371,11585037196439035723823),(1372,100062068351030),(1373,15938423776683032313870),(1376,544757697290793403921059741836),(1377,29319808829428677921341469),(1378,100957333674372041076719688),(1380,972895731106177177),(1381,2744641),(1383,11806353092076122865689),(1384,4612194984013112664081),(1385,14020088509751939129436),(1386,118761684885575),(1387,819708464737247286),(1388,8929206035155875692742),(1389,1558361475721682970),(1390,4612122915974116933661),(1391,127008761372873),(1392,454636185774332452585647392787361100423174),(1393,103366643802266),(1394,1094504467595583690),(1395,1040450275608436886),(1396,972895730301067417),(1397,100957481266341228285886534),(1399,133605428519127),(1400,31738066224962816010682402),(1401,1058448728716075162),(1402,37783211944481459865616416),(1403,37783211944482009621430304),(1404,1094495120404332701),(1405,129207382007967),(1406,129207382007995),(1407,96720780746995556891885600),(1408,127008761364646),(1409,1089973926376104090),(1410,29319845686869884500394006),(1412,52174511276858908223245567086349860904),(1413,127558852821063),(1415,129207784661167),(1416,133603280773303),(1417,1094477526137757862),(1418,309514329630138468605683433504),(1419,1026942225773822109),(1420,55497419007053436558229601451265015874),(1422,262473513392659557448776220706),(1423,1053925882802675799),(1424,4169450593403546238990),(1425,125358889951436),(1426,100953275899650754803933258),(1427,37782916796570231252451357),(1428,8560329705972183711912),(1429,1089973376687325334),(1430,1585386372356243488),(1431,3691638735738239548982752413351968),(1432,65288746528717261354746001),(1433,14020088505352482938909),(1434,127008023060630),(1435,125358889861273),(1437,100066162270238),(1439,1558304301117038618),(1440,13355969693751284949066),(1442,309519165923712737481087778833),(1443,117269494144196338226946082),(1444,122407096840658888262115334),(1445,11806208973589042167833),(1446,122105197422654854925770786),(1447,851283146058317978),(1448,102816485294234),(1449,103366643802269),(1450,67797402372312751034157166825516400706),(1451,1058449279075868826),(1452,119861331804371),(1454,282280555164973319511150526504),(1455,12987070839973862924320),(1456,1044962122311000233),(1457,1630361895557619754),(1458,1589821252104241226),(1459,29319845736440270149992480),(1460,70427603630808318149271692),(1462,133605830910133),(1463,1040428282691272873),(1464,10551947455322220896270),(1466,1360178899908419598),(1467,103915862720668),(1468,103915862761628),(1469,1094498968359354550),(1470,126458267320470),(1471,1094498968963571890),(1472,1094498968963571893),(1474,8966135553749580988598),(1475,1040432681274695830),(1476,1040455772025569454),(1478,15906611372),(1479,601708682971479263127449272524),(1481,11031603344631304355874),(1482,96718234826095207838384153),(1483,1360113478899384337),(1484,1067464173972308110),(1485,1058470169796755610),(1486,120410080493661),(1487,8670956114023967588506),(1488,15436791920),(1489,86871082655759),(1491,15436529728),(1492,15436529760),(1493,1657386792259026961),(1495,15436529776),(1496,79172421288017),(1497,34154552733070276230897686),(1499,19949416053143706691321862),(1500,126458199785502),(1501,123315045737123898500644930),(1502,15436791990),(1504,837756402579406875),(1505,12987070831177165439005),(1507,119861130215514),(1508,126454440845342),(1509,126456052301854),(1511,15436529788),(1512,1504264404458881038),(1513,1945617167941189646),(1514,86865713946639),(1515,126456320155706),(1517,837768498281513018),(1518,986391134678106271),(1519,96768768688283),(1523,37783101309053013345042446),(1524,98967590600768),(1525,1094503917638443174),(1526,102816753819818),(1527,101716571013289),(1528,121510666354899),(1529,842269349196808334),(1530,119857237205085),(1531,87421577068602),(1532,1585329197751664672),(1533,788221204926480526),(1534,3579082722150455705617),(1535,11843372707403870724128),(1536,1504261105521393734),(1537,1504261105521393678),(1538,986391685037899935),(1539,103366643679391),(1540,1094495120403939471),(1543,129207382007965),(1544,8670960626968637456412),(1547,126454441336862),(1548,990912328639144093),(1550,981871586695684126),(1551,1094503917571219657),(1552,1585386373430124576),(1553,11812593830),(1557,1058472916629209118),(1558,128105386918038),(1559,117659959263260),(1560,968376736504078478),(1561,102816149790879),(1562,115459191160925),(1564,65288783476248604570755208),(1565,1288055334098952214),(1566,29319845686888028321480733),(1567,119861331779735),(1571,103916131229846),(1572,126458266279959),(1573,37783101309056312685330464),(1574,73448995856160252103032896),(1575,702614872478982169),(1576,11812593819),(1577,103916131229862),(1578,96218006151325),(1579,10551947470166701637663),(1580,824246703410593945),(1581,1053967119656853683),(1582,1094475876803190950),(1583,1067482319471222954),(1584,8634098664021563957402),(1586,1058442681200779430),(1589,124806650757288),(1590,8412557571359201657000),(1593,11843593371688433352735),(1594,1099011914909573335),(1595,37783101309056310537617437),(1596,123615100178952994213257234),(1597,990912328102273181),(1598,129207314825403),(1599,68915671624569631903293594),(1600,1094478076094898346),(1602,968370137823649937),(1603,37783101309053561758679057),(1606,11142306355109513519118),(1607,1040432681274720431),(1608,69823878640316744065187990),(1609,1040418382992457758),(1610,8523364137141049614495),(1611,8375664084311025746090),(1612,124806986391724),(1613,133605361377451),(1614,10551929462364255281166),(1615,15436529779),(1617,126458467868762),(1618,981870484633411611),(1619,86446239585456102966550542),(1620,126456320385082),(1621,119853948862539),(1622,13614161041142954975246),(1623,128658296430698),(1625,819754099772031091),(1626,96218407903275),(1628,1360122824748253201),(1629,126456052252696),(1630,126458468417626),(1631,119858982183002),(1632,12214755424),(1633,711654509138894875),(1635,7896044219949998620695),(1637,98967590600800),(1639,1035926881885814886),(1640,8412557571358597644445),(1641,34155733486820580227538966),(1642,1504242962169978911),(1644,8966176069101918019757),(1645,86867861430287),(1647,11806425149670160719904),(1648,11806208974138932191257),(1649,842272098311438490),(1650,2329486767356351424437063343924869841002446768916767563810),(1651,1941645),(1652,197919140020263),(1653,101716973568151),(1654,1771099121151472033814),(1657,9664077871),(1658,11806970107764993884208),(1662,1753203),(1663,9664471121),(1665,87971601760401),(1667,122408351372412926619615298),(1668,12214730839),(1669,129207784399023),(1670,747805852612901954708832616486),(1671,100065759387672),(1673,842269349196734606),(1674,15772434541),(1675,819741997224288271),(1676,91282459710525253729247246),(1677,10551929449170115747865),(1678,824254950418817166),(1679,1445717610041507888),(1680,15369650290),(1683,129758144454826),(1685,6510223424),(1686,79169132552207),(1688,15435980896),(1689,34156139337732941200875552),(1690,4169450606599229636640),(1691,11142545051387255144486),(1692,4169432588352093552672),(1693,12765709907790813421594),(1694,981863890114289680),(1697,85769423691837),(1698,981870488190181403),(1699,34155733486830477442932768),(1700,126456052187152),(1701,1585388571379499040),(1702,37782879876034095910985742),(1703,11584825526706659303450),(1704,100615380738087),(1707,126456320933946),(1708,11806618804453869215776),(1709,584374197137547170308611612812),(1710,66196547657538609962229900),(1711,2103176548773827706911),(1712,166029410197518),(1713,1094492919233421465),(1714,7674566196924947480712),(1717,1053962166686457949),(1719,15435563063),(1721,981870487184056384),(1723,1026919682966642856),(1724,10551803340134145040398),(1725,3579078221848289452046),(1726,1053944574902657067),(1727,579412158749192656499387793422),(1728,837756396002205711),(1729,10551974491763392094230),(1733,83570400698401),(1735,711652310518341665),(1738,15435980864),(1739,1094503917571096749),(1740,85769423954013),(1741,963853891463290969),(1742,981863889644150799),(1743,8966099523852983263413),(1744,8043465042452072341537),(1745,8966158046450627993664),(1747,8523418197380820164758),(1749,46849454574777929994330134),(1751,1053944575707963435),(1752,15435980912),(1754,129207784521915),(1755,86867928817694),(1756,1634868793652740128),(1757,14564253847),(1761,6530656366032189095968),(1762,1040455771018895529),(1763,128658297241706),(1764,963853890657984601),(1765,702640713217220636),(1766,114856586921469712085499964),(1767,126458199769116),(1768,309519165923789306921090285597),(1770,120407261962385),(1772,968374535937319057),(1775,118209782218911),(1776,1099011915513651410),(1779,1094495670428688586),(1780,1058449279075877039),(1781,127005875372078),(1782,12987070831177367224352),(1783,1414224295265525786),(1784,1032515441575152628214060523546),(1785,11585118260681968443421),(1786,1094495120404119727),(1789,837753100084658209),(1790,1445717609303179296),(1792,114852565058373787260248124),(1793,463043377573595008880301309966),(1794,102814739316764),(1795,13614206068893428342816),(1796,6752224488540732620824),(1797,56825306493165181198278796),(1798,1035914782559707169),(1799,12766200861172085293082),(1800,1058456974986117264),(1801,66497856869826268782346380),(1802,968374536943952026),(1804,824246153520562329),(1805,1089997568292348054),(1806,73148092607368896418406554),(1807,15436669065),(1808,85768417288256),(1810,83572547919905),(1811,842260002139545633),(1813,11585361481450796834863),(1815,102816284008602),(1816,8117553800062038524103),(1817,120960977576123),(1818,13577312604388730609711),(1819,990912328639266987),(1820,71633024136651145304473632),(1821,133605428519125),(1823,972895731106586825),(1826,1661864000654606384),(1827,1414215499172503602),(1830,32342123342433154566053902),(1831,126039150752886889338339354),(1833,12765561280206010277919),(1837,128658296979562),(1838,128653464518689),(1840,788217356501598353),(1842,859185701154617269142688104474),(1843,859185698018648258062359674903),(1844,15237960914989107077151),(1847,37782879880570133010530333),(1848,968361341596409889),(1849,1035927980054683681),(1851,1562802403186245712),(1854,11806749441829015871520),(1856,119857371365409),(1857,11677196303),(1861,1873559573903409184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18243ce80930f15 0x10a427385890dc2 0x23f455685b90442 0x17d437b81250246) (w 0x166c11d80f503d6 0xd040e884a70b26 0x1ee211dc9df0656 0x2ab42dc82210852)) (q (w 0x1bdc092812311fa 0x211c07a81eb0bea 0x74411d87990efe 0x164c19589df0682) (w 0x1f62091c4a70b2e 0x7bc1d089ff0c62 0x88649d8ae509b2 0x1ffc11dc53f1001))) (q (q (w 0x16dc29e85830442 0x1f62110c4a70b72 0x88418b83251622 0x1dc43fe81eb0dee) (w 0x166c0f681230f82 0x1fda091c59710a6 0xec09d41eb8bb6 0x37842408431085a)) (q (w 0x2f5426b41ed89b2 0x8861d087710806 0x1a5c0a284490915 0xc0c321860504e7) (w 0x404110858104f2 0x80c10380190fb2 0x287451881af0443 0x2b9426c81ef0742)))) (q (q (q (w 0x14f411d87ff1276 0x1fec2cd87c110a6 0x8ee2cb87fd0ee2 0xe843b881ef0441) (w 0x28743fd81af1b2e 0x166c3e084d91462 0x88642985970ffa 0x232c1b181d90031)) (q (w 0x4041b0851b1116 0x33640f687d90b16 0x14d407c8231045e 0x6bc6cb83a10442) (w 0x10fc26c8a1d1462 0x166c3e0847b10a6 0x165c3fe87710ff6 0x1b1c44e827283b3))) (q (q (w 0x20f6c52d0d92 0x8862cd85930b2e 0x254c0f783a703d9 0x1ff42cd87c10ffe) (w 0x111c1f241ed8b2e 0x251c33e8e0f074e 0x1440a385ff0c06 0x40411087a703da)) (q (w 0x17520f6c7ff08f6 0xcbc5f4422185de 0xcc458842319256 0xa3c110823104e7) (w 0x8ec0ec81ed0fb2 0x1d443e087710ffa 0x48c2cb88530b36 0x7b60f78b6283b3))))) (q (q (q (q (w 0x1cd2110c27310a5 0xbc432582d510fa 0x1b5400c815f045a 0x8843a38ce301de) (w 0xa3c0d481d90246 0x9b400c415f90a6 0x8c625087228443 0x3bc0828cd30031)) (q (w 0x1f4c118889d028a 0x1db40d581a310a6 0x1284091874d0662 0x8ee2cd815f0f92) (w 0x170c00c825b01c1 0x24642dd8105155a 0x1a8407781430caa 0x11244f489fb0d56))) (q (q (w 0x8ec05b84450176 0x214c0ec87c90942 0x1db410981ab0346 0xcc43e5878b0f86) (w 0x48c2cd815f0e9a 0x57e1fa83e28177 0x8ee2ae838303ad 0x187c0fe853f1086)) (q (w 0x257c19381cd0bc6 0x9844528cdf0242 0x21f4325860312c6 0x111412141cd8292) (w 0x8c444e8149193a 0x166c3e9859b0f92 0x38436486f88463 0x166c118876c84e7)))) (q (q (q (w 0xa1602b870c8463 0x1440de825104de 0x3a0c2cd843f177a 0x1ba45a98e828513) (w 0x1db43a682310512 0x326458942318b36 0xaae26d81c10513 0x373a166c28f0829)) (q (w 0xaac26c8af3021e 0xaae429828f087e 0x214c2cb84d900e9 0x984197876280eb) (w 0x6c40df8625035e 0x6ba1afc1ef062e 0x26ec62980cb05da 0x10fc4de835f1626))) (q (q (w 0x214c147892b0032 0x293461f85ae85db 0x6bc15889ef188e 0xc2414481bf0a02) (w 0x1d449584db05da 0x214c14782ab0032 0x192c116407589d2 0x5240e0887d0032)) (q (w 0x43c0558dcf0e8e 0x214c147843f05aa 0x214c16680751932 0x214c1668289087e) (w 0x26040d7422d887e 0xd7c3bf42ab83ba 0x82c05580191152 0xa240d882ab05aa)))))) (q (q (q (q (q (w 0x8b43d989bd03de 0xa3c16684e900ea 0x214c21f80bb0462 0x764091847b0b2e) (w 0x16346cf85ae80eb 0x32640df850118d6 0x48e6dd850c8177 0x28a42d7422d8a3a)) (q (w 0x6bc28e82d7045a 0x2ec64c87e518ba 0x8c66c081cc845b 0xa262cd82d30f7d) (w 0x334c00c8dc303e1 0x30b43f080ab0942 0x166c3df85af0a22 0x1f9c42985750fd6))) (q (q (w 0x14453f42ed8b2e 0x88c2ae89530dbe 0x62184c1f104aa 0x1efc28883090462) (w 0x1dbc2cb87e70b36 0x48c10987e30f1a 0x165c3f387eb0156 0x1b7c6c080e08247)) (q (w 0xb5a118c2610aba 0x1fac29f82ed0246 0x1dbc2cd87bf0512 0x1f9c42984d90fd2) (w 0x17bc00441238b2e 0x131c3558655113a 0x1f6c3c684a10fba 0xb6c3f0872f0fc6)))) (q (q (q (w 0x8b409182f1198e 0x214c23d859b0f7e 0x1d42cb87e70ede 0x9ca004c43f03b2) (w 0x1f6c3c6876f1b02 0x1fa426782610fc6 0x165c3f3885309b2 0x240e087eb0032)) (q (w 0x1f9c2cd87bf03b2 0x1f82004c0750b2e 0x360407086ab16be 0x1f8c3ed878d0ede) (w 0x1fac465801904c2 0x166c3df85970fce 0x1e34118876e8247 0x365a116c7e30fb6))) (q (q (w 0x112c3f48cd50742 0x3840e6853f0d02 0x641308d81045a 0x14745ed82130cb2) (w 0x1fac51881230a22 0x1e343ed87e30012 0x1d43df87e70ede 0x165c429859b087e)) (q (w 0xa1c41e400983b2 0x1d62cb877f0b2e 0x48e0d781bb1845 0x165c06c807510c1) (w 0x73618689f480eb 0xbfc729856b1035 0x17fc47b89471232 0x76625088b10202))))) (q (q (q (q (w 0xb5a109c5030a41 0x31ac493422d804a 0xa3c4de82250556 0xb643d982b103ba) (w 0xb4a0eec28f05aa 0x30c507422d845a 0x89e27682268463 0x136a139c4130195)) (q (w 0xa265bf84131b4e 0x39ba00ec1850039 0x64c58e42ab894e 0xc2608a8e1c85db) (w 0x2092186c1150749 0xcdc672438380b2 0xe5e106824e866f 0x14a2186c0690619))) (q (q (w 0x4344bb439d8942 0x105e6fe88a4874b 0x522214c11b1c5d 0x3ec3ac442d89f2) (w 0x84e1c882128863 0x2e5a1c8c0590e41 0x3742223c71910e2 0x23ec3a7444987e2)) (q (w 0x11ec24d84af092e 0x12f61e283b28903 0x15fa26bc07517ad 0x119450944e78d3a) (w 0x14266fd87e089f3 0x22ca28fc6e7090d 0x4f2242c31f090a 0x2dba08ec11d005a)))) (q (q (q (w 0x6209ecb6103ce 0x2c5438b45219a26 0x14a638787110e4a 0x1dbc3c38b150ee1) (w 0x404354456b8eee 0x32944ed8ca68aef 0x163e0ed86ac8b13 0x20da1cfc39f1135)) (q (w 0x21ac3dd85d592de 0x57409c870a8bc7 0x1c645d88a828bdf 0x20fc1d387791082) (w 0x33cc46045f19052 0x7dc5b145f59746 0x187e16086488c0b 0x14a638c8cff0a51))) (q (q (w 0x62318c31f09f5 0x9b40d94637927e 0x1e0c13487088c87 0x15ae2b5869d8ee2) (w 0x1fda354c0610f05 0x14e461e46318c62 0x1d3c19587ee8d5b 0x47409b46d592aa)) (q (w 0x1b6618f88d8823b 0x89e29982270a75 0x1c62370c2610031 0x5dc3ac87f702ea) (w 0x5de1d88af882eb 0x153a373c3f10fd5 0xec46f342038406 0x1c8e1b5885c8a9f))))))) (q (q (q (q (q (q (w 0x2eea152c20f0549 0x1cae26384cb07da 0x16e4556821d0b85 0x1dae1a0833f03a2) (w 0x24643618b410b69 0x2dfc2a784da8f73 0x125407782ff04f2 0xec44d247bb8826)) (q (w 0x136c13c82ff01de 0x16dc2c1857b0afe 0x23dc20987bb0936 0xe145dd47bb9232) (w 0x4c5058bf914de 0x2374325826107e2 0x1f7618f8cdf0ca6 0x200e17e821505d9))) (q (q (w 0x28ca069c38101a5 0x1f421c0c0c505e2 0x1f4c3a6870d150a 0x3d4661874e9027) (w 0x3a07acca50fbe 0xb843fa48218b2e 0xdc1ec48258e6e 0x17e60b585f8906b)) (q (w 0x5ae3e0816b0e19 0x214e3c181630ec5 0x157a42ece450abd 0x7b4189486984c2) (w 0x132406984c683db 0x192c34f8341067e 0xc742ff887d0bee 0x22664d2805290f7)))) (q (q (q (w 0xe141c385df0ac1 0x103c23784588bbf 0x226e46f809288df 0x14261a188bb0a11) (w 0x1cc2460c1f70585 0x235e393873902f2 0x236646e849b0cc9 0x56a46fc5950f81)) (q (w 0x2ff43fb48ef806a 0x5743fa83a70732 0x33cc64348fb8ffe 0xc2424d83171002) (w 0x55440288fb0592 0xdc3ff80c703ba 0x18c38880690032 0x4b45bb48fb9172))) (q (q (w 0x7741648309062a 0x22e401b80c702aa 0xc4c11788bc8613 0x22f63fd8c6d040e) (w 0x22f406382ef05ad 0xb6645c80c705b2 0x386c29b822f1921 0xc5418982cb006e)) (q (w 0x31c0ee87fb11de 0x1e12165c8b905b2 0xd401b830912d6 0xb2e47d82cb1172) (w 0x74a16cc1171811 0x102419d430988ea 0xf7c2418011080e 0xe9c4a088f11806))))) (q (q (q (q (w 0x14cc4d9853a880f 0x5ae0b5876c917b 0xd82477c5a70a0d 0x122a21ac435183e) (w 0x15407048fb8202 0xcac3af405584be 0x16a4116490390c2 0x135e26b800e9243)) (q (w 0x21fe324887f1109 0x24f2493c2611445 0x646798313062e 0x57449a8063006a) (w 0x1d440ad815500a2 0x9411681150362 0x255e285875e927f 0x22745c38e83028d))) (q (q (w 0x282c00786ab1c36 0x1d6408d806b0b26 0x1c2c3a380250ec6 0x3bc1478765127e) (w 0xc4c18b879e92bb 0x324400c820504c2 0x6c43a8875d170e 0x1d8c116895d004a)) (q (w 0x255c49f870b0e8e 0x26e40ba479f851e 0x29141af815d0e16 0x6940d4820b0032) (w 0x1d443ae8ce3062a 0xd7e3cf892b045a 0x389c702806b1031 0x1d641af80ef022a)))) (q (q (q (w 0x1e7c16a80ab0ec6 0x574532870a86bf 0x206662880188f3f 0x24fe1a08cdf04aa) (w 0xbfc31e864b0f3e 0x1b543b182d504f2 0x3bc1af874f0ea2 0x1d544b484c68f3f)) (q (w 0x1d1c06080c7022e 0x194c43e88dd028a 0x1d8c3ac893f0c96 0x3bc1af87510daa) (w 0x38224abc79f0156 0x1e7c4ab870b02fe 0x235a3cfc7510eb2 0x574385817f18b2))) (q (q (w 0x2576034801892af 0x6c40288269127a 0x61c16b815b0e0e 0x1b543b18c590182) (w 0x1d443cf895706be 0xec455a49618eb2 0x373c3b081ef17ea 0x15bc31289c11526)) (q (w 0x373a4b2c76704c2 0x6c44b280190382 0x1d643a889570ec6 0x6bc145885492cb) (w 0xb4c3ae8d1d0bda 0x25843ac875512ca 0x1d3c3cf80631172 0x25ae3a8835f0daa)))))) (q (q (q (q (q (w 0x21546e78a670ec1 0x25944b580190ade 0x1d8c03188b90eaa 0xd7c3a786d50ece) (w 0x1d643a8879f12ae 0x2e743ab485592c2 0x2c5401b87551382 0x372c0ab8ddf04d2)) (q (w 0x258442a818f0e0e 0x1d3c36a87670ec6 0x1d443cf895706be 0x2e7c3ab47558eb2) (w 0x9a45a28b150ec2 0x1d8c3ac87071b96 0x6242ac7510ece 0x215403289618fba))) (q (q (w 0x1d243ad8037006a 0x1d9c3b187590ea6 0x190400c48558ea2 0x1d5c4b4897f115a) (w 0x12429b87d50ec2 0x1d9c3b1803f19ce 0x1d543a388550daa 0x1e7c3ac875112ae)) (q (w 0x142a024c35f0e9e 0x19063af84db1462 0x323c0498279118d 0x17b410781af0c82) (w 0x1b543b1875d1a3a 0x255c3aa874710aa 0x1d3c3cf87590ea2 0x1244b081ef06be)))) (q (q (q (w 0x1d8c3a987490eb6 0x255c3aa87470ece 0x1d3c3cf87590ea2 0x1d6c3ee404986be) (w 0x1d9c3b187530e92 0x1e7c4ab835f0e9e 0x1d543a387590ea2 0x373c2098a4c8c83)) (q (w 0x1d7c456850b0eae 0x93c4a981af04aa 0x190400c8d1d0bda 0x1b543ae8049007a) (w 0x255c3aa874710aa 0x1d3c3cf87590ea2 0x236424b404986be 0x1d843ab86530762))) (q (q (w 0x9a45a288ad1556 0x1d8c02487071b96 0xd7c3a786d50ece 0x1d643a8879f12ae) (w 0x2faa024c7550e8e 0xb0427b435f8a22 0xc8c32685ff0c92 0x1d643ab85950eca)) (q (w 0xc7c17c80490e9a 0x34d227bc7510ece 0xfc43b1450b8a7e 0x1d8c1f887588c83) (w 0x27e457084828eab 0xeb4591886e8f3f 0x1d5c4b4879e8fab 0x2f441b180110faa))))) (q (q (q (q (w 0x1d744a088f107be 0xfc43b387530e92 0x461d087650eb2 0x1e7e5fa84131869) (w 0x57438589cd02e9 0x1a7c3cf8a0b0fab 0x1d8c3ac803b0022 0x1d942cd800f0b32)) (q (w 0x46024874d0b2a 0x5d446b806311a1 0x1e7e0ae870b02fe 0xe459f8ab50ec1) (w 0x37540ab875701de 0x95461947dd80c6 0x19241a180190e9e 0x61c39382e1172a))) (q (q (w 0x16543b287670fba 0x195400885990ebe 0x282c34f88f10d56 0x1d342cd800f0f3e) (w 0x1d643b187510092 0x95413786328fbb 0x24fc4d246338bce 0x18cc36a874f09ee)) (q (w 0x1f743a382c70032 0x442ca87650eba 0x1e7c50586ab0caa 0x1243a6859b001e) (w 0x13de3ac87630ea2 0x1a3c29e8ae50ec1 0x258c27b87071502 0x1d8c3b38a0b0d4a)))) (q (q (q (w 0x16643af85950eca 0x166c007879f0022 0x1d643a880490e9a 0x126c6f38bf489ef) (w 0x3c3b2801109ee 0x1d343ac859b0b2a 0x9842de40118092 0xbc4617404984aa)) (q (w 0x1d640bf88d70f3e 0x1c1a27bc0110ea2 0x9a400c874f0bce 0xd0c6ac864904aa) (w 0xb6c3a887670ec6 0x13dc37780118022 0x1d92319c7630eb2 0x2fc00782811bce))) (q (q (w 0x171c2f5804b0d96 0x223c006808f000e 0x23740a3814505fe 0x192c329887d0c7a) (w 0x1d1c36a874f0022 0x1d6c08b811b0eaa 0x12ac3a887530e92 0x2fd424b80ef0ece)) (q (w 0x13dc319849b0eb2 0xd942798ac4800f 0x24743b0865713ca 0x12a41bd84430762) (w 0x21dc5fc8bf50956 0x258c46e83f11416 0x194432989410e06 0xe843ea80110c96)))))))) (q (q (q (q (q (q (q (w 0x1d643b18767000e 0x26ba003c7530eb6 0x2d44186400d834a 0x14d2008c20b022a) (w 0x18c0a940bf98be 0x2dea1b2c1090503 0x2d3a27bcb8908aa 0xc36571830d0416)) (q (w 0x278a2f5c5a11bc1 0x166c00784a1149e 0x241c54087f68c67 0xf844a086d30e32) (w 0x14223a4c6330876 0x24cc1708127133e 0x25a40c187390732 0xdfc0ae847b0e32))) (q (q (w 0x1164201848b01de 0x49e2cd800f0caa 0x10ec590853d09a5 0x3e41ff847b00a6) (w 0x20ec236847106c2 0x20f42ca800b09b2 0x1664319859b001e 0x9a43fb437f8e92)) (q (w 0x18cc38c837f0733 0xdfc0938a3c86ff 0x251c34086330e92 0x3c21d83e10cf6) (w 0x36844f141278b36 0x3c22f84751286 0xdc0ad437f8b36 0x98c590853d07b2)))) (q (q (q (w 0x3bc499804d0032 0x103c1b983610916 0x1c9442c8bf50806 0x28f422c845b10c2) (w 0x49c42283ff06fe 0xf8433d89470b32 0x2c23d80530876 0x49e2cd800f0b2a)) (q (w 0x98c2b08ce9047d 0x5f4535880486ff 0x1a0432a87250e8a 0x134e422843b07c2) (w 0x15840d8835f107d 0x20f44388447134e 0x642ca800b0b32 0x9a43ff435f8876))) (q (q (w 0x83c49d46338e3e 0x269c590883f0a7a 0x166438c883d0732 0x1b4c1af85950016) (w 0xf84340890f1282 0xe142b0435f8876 0x64388826306fe 0x102c3428669124a)) (q (w 0x106c0ae8e25012a 0x278c505848301de 0x134c1af84a113f2 0x1a7c36981270186) (w 0x19ec4a0890f128e 0x3c21d83e10d02 0x1f1204ac5950b36 0xb044624127863e))))) (q (q (q (q (w 0xc7c0938885058a 0xe660588a1486bf 0x1dfc65d84751591 0x3c2cc816502e6) (w 0x1a82269c2bb0b36 0x28ba334c6930f76 0x1a161ab846d081e 0x53a3a4ce3f145d)) (q (w 0x19a4262414f863e 0x21846f3849b096e 0x212422f8b230756 0x136c5d7859907e2) (w 0x2c17c841316f6 0xaec2cd800f0b2a 0xd540bb84be8cd3 0x136c334854f145e))) (q (q (w 0x3c20982f916f6 0x165400582bb0b36 0x3c3428599107a 0x19a62ca800b0b36) (w 0x1d7c34984a71521 0x25e4739475585f2 0x23742438a0b01de 0x16dc37b86ff11e2)) (q (w 0x3c2cc87fd063e 0x32f42508baf0b36 0x282a3adc2bb0cd2 0x394c478869f1c1a) (w 0x1d9641e84a10efe 0x2ebc3b285830eb5 0x20f43348861197a 0x1ff23adc2bb0b32)))) (q (q (q (w 0x1aac32a8765829e 0x746a4817d1416 0x2ebc5648cbb014e 0x32f441e84a10d0a) (w 0x1664334805310c2 0x3c3ad84030b1a 0x165400582bb0b36 0x1dfc70683be803b)) (q (w 0x100c22c80ab003a 0x19a44308cbd0eb6 0x20f41f8859b001e 0x762cc82bb175e) (w 0x100c37f84d31519 0x1d7c34987550b6e 0x2ebc17c8583003a 0x218465e883d0942))) (q (q (w 0x762cc82bb0cd2 0x1a7c50581790ff9 0x16643af86931306 0x2ebc17c85950016) (w 0xaec3348cbd0942 0x30c1b2871c82fb 0x1ff47068e730302 0x20f400e817d02ba)) (q (w 0xaec2cd800f10c2 0xaf4401401d8b32 0x2ab466f89a304ce 0x2ebc18f8b15067e) (w 0x32f42508599108e 0x24643fe82bb0cd2 0x1aac35086550b9e 0xfc4250801d1416)))))) (q (q (q (q (q (w 0x32f45d78861107a 0x7615d86690b32 0x195423a87651975 0x32f425084c50d56) (w 0x2ebc1f8845f0cd2 0x166c007801d107a 0x20f20bec5990576 0x3c23a85991ce6)) (q (w 0x2f3a262c2bb0b36 0xaec00e84c502fa 0x5e44c186f4803b 0x181402c871e82fb) (w 0x3ec39344c59b3a 0xaf441282e105fe 0x1aac32a85cf067e 0x25a454484c712aa))) (q (q (w 0x3c23a845f09a7 0x165400584d90b36 0x45c4e74605803a 0x275c70946698826) (w 0x16842bf46938522 0x134084869308a2 0x2c8c334860500a6 0x3c2ca800b09d2)) (q (w 0x114615d82f90b36 0x1adc45a82bf19e9 0x19544878703098a 0x33cc26586ab0d3e) (w 0xd92262c2f90876 0x24cc00c84c5030a 0x1364267845f0212 0x13a459186690c0a)))) (q (q (q (w 0x2c2cd800f003a 0x1c921b2c4510b2a 0x19241a1886b04d2 0x1cfc5a2870488a3) (w 0x114417087410e8a 0x27e417d839c88a3 0x1ffc3fa853f074e 0x1c0c2288801100a)) (q (w 0x1aac34f865511e2 0xbee00e843b0996 0x113e2f5844f11dd 0x113c2698aa305f5) (w 0xbe42ca800b170a 0x3c23a845f003a 0xbee1b282bb0b36 0x10ec38c8b450fed))) (q (q (w 0xbec422883f1082 0x14fc51d87591546 0x20fc6558841108a 0x20ec59186691052) (w 0x3c17d85950016 0x136422742fb8b36 0x2c2cd800f05f6 0x9f217dc01d0b2a)) (q (w 0x2d1438c436589b2 0x25a4551844f8876 0xc7c41488410ba2 0x1146422883f0fee) (w 0x37443ab8aa30e2d 0x741f8839d168a 0x321467f44c5863e 0x1a7c0a784c90e82))))) (q (q (q (q (w 0x120c34c88f10caa 0x131441984a1074e 0x282a0a7c59b001e 0x1fd425083a716ca) (w 0x141a0a7c14f1002 0x56c2be84550b3e 0x1c02681090d26 0x216441b8361032a)) (q (w 0x100c228814f10d6 0x1a4029836516f6 0x745c28adf12b2 0xaec2cd800f05f2) (w 0x1d82026c5950016 0x23c44d581850f26 0x2c5434f82550c66 0x20c43ff83f11416))) (q (q (w 0x13443188671ad6 0x745c2836508a2 0x16540058b7b0806 0xbe415d859b001e) (w 0x2561d38094809b 0xffa0a7c4e70b5d 0xd840d783d904de 0x154c0a7858b0b1a)) (q (w 0x80401e802f00a6 0x13fc61182531936 0x116422b83730a0a 0x11545fd419589d2) (w 0x20da262c0690a0a 0x19344c18919099a 0x2a2418e86af0c96 0x226409d8969000e)))) (q (q (q (w 0x104c01c803d005e 0xbdc15982b105b6 0x1004262845b0186 0x1a40ca85730b5e) (w 0x7402682f906ca 0x2c15d859b001e 0x1ab209dc2fb0b2a 0x2a24228895502fa)) (q (w 0x25a412a82db0806 0x9dc55180070826 0xbdc0d4813b049e 0x1004262845b0186) (w 0x1a40ca85730b5e 0xbec026836505f2 0x3c2ca800b003a 0x55a09dc2bb0b36))) (q (q (w 0xbc2a9827700f2 0x14c1008039007a 0x14041b08c2304a6 0x131409d85a30a36) (w 0x1a40ca8413081e 0xbe41b2804d09d2 0x165400582fb003a 0xeca026c59b001e)) (q (w 0x19e45d5407986ba 0x98c49886648277 0xe8424d8a52832b 0x1242127c499092a) (w 0x21f41d0869f1a96 0x93c07781470de2 0xace17982b8849f 0xaca179c20d13dd))))))) (q (q (q (q (q (q (w 0xbc416a42b38146 0xd96154891486bb 0x92a1d9c0c1170d 0x25c025440183de) (w 0x2aac34889f8812f 0x79c0ed850c88a3 0x13161148c968923 0xc3a165c1150595)) (q (w 0x7041268c8f098a 0x31b41148922898b 0x70412687fb03c6 0x134e0e0822d041a) (w 0x134c57984c51325 0x384412644c5841a 0x1946478bef0382 0x134e1078953006e))) (q (q (w 0x35dc5f4822b1275 0x2fac14581f103ce 0x139e26981c10ff6 0xa52283c1c10549) (w 0x35426985070352 0x1e9c0f884c509ce 0x1e9c12281f0852b 0xfc41df87f4898b)) (q (w 0x20143fb81d30932 0x22e406284550ee2 0x2ac21781c11602 0x1e9c14a84df1002) (w 0x131401c803d1656 0x13163d381c10fb2 0x1314182830b15c5 0x35dc61143058f4e)))) (q (q (q (w 0x7a40e087fb05d6 0xa5426f8305191e 0x4ec0af41e98f4e 0x200403287110277) (w 0x10bc1b188cb0a22 0x254c028829509be 0x7040f4824d04aa 0x7c43d341e98f4e)) (q (w 0x1fcc45b8c9c860b 0x250460187f510de 0x1b7c3698363113a 0x14442d68bab0276) (w 0x1c4440083f50ee2 0x1b4c4d388048277 0x25441b1815f1282 0xa543ff82550276))) (q (q (w 0xfd43d381e900d2 0x4ee18287111002 0x1a0444e88b70dd9 0x20041fa87710ba6) (w 0x7c41228b870156 0x1e9c38880690276 0x138422187f2848b 0x19f434f89a502be)) (q (w 0x368c301887d0fea 0x1fdc45b842d0dda 0xcc01b824517d2 0x323c5c3828b0156) (w 0x1a43b888010276 0x4ee38881e90f4e 0x323c2ba8dbb0b5d 0x163c0f381e312a2))))) (q (q (q (q (w 0x88c0f482771b8a 0x70409d825112a6 0x15c3b8413b8f4e 0x24542c78c4c82bf) (w 0x704128895303d2 0x26fc0a742458f4e 0x168c64785750af2 0x9dc6e281e703c6)) (q (w 0x88c0f4820b048a 0x4ec028825112a6 0x57a122c7a70382 0x9442c7815f818e) (w 0x2452182c1c100a2 0xc145f4828b02be 0x254c1288223048a 0x704388813b00a2))) (q (q (w 0x323a09dc1e90f4e 0x9bc5f4828b05d6 0x4ec0f487a704da 0x1d4209dc7a703e2) (w 0x9e4647415f81f6 0x5740bd868083d3 0x916063815514d2 0xc1602b89130dd9)) (q (w 0xc2e24e849f1239 0x19ec4a384410905 0x235c5518d8e8883 0x2e3a262ce250e72) (w 0x12d625b84b51646 0x2a269cb7f0015 0x21c40e543238646 0x10ec41f87191082)))) (q (q (q (w 0x16439141cb8032 0x2a270c7d30e42 0xe843a144e78b02 0x3a283c5330a6a) (w 0x131439845358b36 0x163e03280188b03 0x167e080831f05fd 0x287a2d0c32f18d5)) (q (w 0x5946e845eb80ca 0x18ce49d800a8c0b 0x2a209c4130015 0xa34005428b8516) (w 0x16362c6800a851b 0x2a2bec57d0015 0x15fc005457b8af6 0x136626c800a8aff))) (q (q (w 0x2a26fc56309bd 0x15e400545758aea 0x15ce2b9800a8af3 0x2a20cc5630831) (w 0x1044005440f881e 0xa3e147800a8823 0x2a2c5c58b0015 0x158c26e4679934a)) (q (w 0x1a464e9800a89bb 0x2a356ca210015 0x293400546af9376 0x1bb62b18ad88d6f) (w 0x2a37ac88b0015 0x1694005470592b2 0x1c7e572800a8b4b 0x2a391c86f0015)))))) (q (q (q (q (q (w 0x2e1400545178a2e 0x1d0e5c0800a8e4f 0x2a3aac5631655 0x158c581475b96da) (w 0x1d9663a800a8ec3 0x2a3cfc9ff0015 0x2c4c00547a79902 0xe2e1c5800a8f77)) (q (w 0x2a3e2cb7b0015 0x228400547d59936 0x1fee66c800a8fbb 0x2a412c9c50015) (w 0xe54005439b8736 0xe3e1c7800a872b 0x2a42aca310015 0x193c0054415882a))) (q (q (w 0x21be55a800a8c9f 0x207a438cd630015 0x2424005481f8ac6 0x22862b18e1a9117) (w 0x2a462cdf50015 0x38ec005405380a6 0x23466f3800a918f 0x2a082c1050015)) (q (w 0x2e3c00548d9925a 0x244e4de800a9213 0x17a206ac56301a9 0x158c14945e98ac6) (w 0x248e5f5800a8527 0x2a3d9c7b30015 0x37c400540bb8176 0x7760ee800a925b)))) (q (q (q (w 0x2832498cb110015 0xa2400545638ac6 0x9ce139800a8513 0x2a494c9290015) (w 0x153c005493b944a 0x226644c800a8a9f 0x2a0bbc1770015 0x2bbc0054485890a)) (q (w 0x5f60be800a927f 0x2a31dc63b0015 0x13dc0054435886a 0x53e0a7800a89ef) (w 0x2a3dec7bd0015 0x1a14005446f88de 0x19a6334800a8d0b 0x2a166c2cd0015))) (q (q (w 0x299c00542d985b2 0x2e25a800a9287 0x1dc43ec8a1b0ffd 0xc7c42e44b58fea) (w 0x25564208845120e 0x30024abc591199d 0x34d44a0840706fa 0x1f5c264853f0d3e)) (q (w 0x1f243e387d30fa2 0x16442ca87c30f16 0x256622f85ae880f 0x1d842098d210619) (w 0x9f24b0c1151c2a 0x1a40388bf318d6 0x424b2c20b16a2 0xfc4b2896100f2))))) (q (q (q (q (w 0x45449283130256 0x1a421c820b00d2 0x4541058313062a 0x7e00f86748023) (w 0x1a03cc1091265 0x30c46b812b82e2 0x5620b8c15d18aa 0x5c60ae817100d2)) (q (w 0x1d4221cc5cf1bdd 0x157a46bc7ff0556 0x5fc262423b8476 0x24965f48ccb098b) (w 0x52a4b0c5950f7d 0x91c3e0496580ba 0x14f42da496b8032 0x9a42f3870c92db))) (q (q (w 0x117c3eb8add04aa 0x1f043e987c90e9a 0x19544b587d292df 0x5cc3eb8bc30d56) (w 0x117c23a872d0f92 0xbb20b9c96f0e9a 0xbf413082651346 0x15a43e985cf1232)) (q (w 0x74435586a10b0e 0x28d456e8bc315ee 0x117c3e58179095e 0x5cc3df874d063a) (w 0x33f43e087c90fae 0x29c156831082e7 0x10ac0b98113026e 0x4d41e58b22826f)))) (q (q (q (w 0x10ac09b832f014e 0x44c3e68c7b1832 0x11c458b40a782e6 0x5cc3e68cfd014e) (w 0x33f2053ccfd08ea 0x37a43e8413788ea 0x643e9800d0d1e 0x1e2c3e5870d00aa)) (q (w 0x1563e087d70f86 0x154027810f0271 0x1a944b186ab02e6 0x1f1c3eb8b231bda) (w 0x1f343e4845f014e 0x24dc4cf87c080ab 0x10ec203828500da 0xf2c1eb804f0e1a))) (q (q (w 0x5cc02a8ac10082 0x37b435585e10942 0x1f5c23687cd1646 0x164c007816908be) (w 0x1f2405387c70e5a 0xe8466f821a8083 0x1f042b38b670fa6 0x128418b8af50b72)) (q (w 0x1a8448c86ab0caa 0x2da428640559bda 0xd8c12a870d0362 0x8e411e82af0482) (w 0x14dc00c81ef00c2 0x1f4c1f88407126e 0x21e41e983c707aa 0x250459180550082))))))))) (q (q (q (q (q (q (q (q (w 0x1aac34f8c9f121e 0x3c3eb84a11bda 0x4dc39681690b26 0x117c3e680a70f8e) (w 0x27c2020c76d0f92 0x4ba02acd1b08ca 0x29e3a687c102c6 0x1f042028109146d)) (q (w 0x8a419940a7814e 0x1f04031840482c7 0x3dc0b540a7814e 0x9e42bf40a7814e) (w 0x86e3748b5682d7 0x1b620a9c10902a5 0x250418242858a7a 0x2abc32642ad90fa))) (q (q (w 0xbf616d895a855f 0x382182c4d91a15 0x1fd2199c2611a2e 0x10c4414415f82be) (w 0x4ac62787f68797 0x2543fa412b8b02 0xb2c42f8912812b 0x2543ff43d5822a)) (q (w 0x1654485886f05b2 0xd403183d50f82 0x1f046b78051006e 0x347a04ac03507aa) (w 0x2c8a16cccdf04c2 0xf5620989cf0f9a 0x29c55c8a110991 0xf5439183630f92)))) (q (q (q (w 0x125433c849b0742 0xf56393811b0826 0x2bdc17f858302d5 0x1f5c05387bf064a) (w 0x1d3444c80ef0236 0x126c2098b170f6e 0x1f245fc86ab0b9e 0x29c22f87cd127e)) (q (w 0x1f5a0b5c7d308e2 0x14f42ff89191666 0x1db43a6853713ea 0x45c0bb87d50f7e) (w 0x126c053848f18fa 0x5ac41280ab127e 0x119c1de43d78826 0x1bdc26484c71416))) (q (q (w 0xec433c43bd8d3e 0x237404f43d787ae 0x126c05385b70dfe 0x2c5c3a683250f92) (w 0xf5426d83730fae 0x24fc3e6816b0e46 0x9e4043812e813f 0x1efc04f85830afe)) (q (w 0x104c3e1878b0f96 0x1f5c3e48b170e9a 0x1c8c1ea84db06e6 0xf5c49f87cd02d6) (w 0x252412987a2810f 0x28b43ea83a1006e 0x141404380f70eda 0x104c05383d709b6))))) (q (q (q (q (w 0x2ac391836307aa 0x3a043c16b104a 0x27e3e685931646 0x4be4a08d1907c5) (w 0x288c28881c30a19 0x29c1f882550922 0x249c288850c82d7 0x61403d87c114da)) (q (w 0xfc405380511a2e 0x8fc13087c08387 0x5ac0e1850d0362 0x1aac48787a306aa) (w 0x5ae1e880a717f2 0x14468b818502a5 0x5ac1b18dbb07c6 0x27c0b983ff0b4e))) (q (q (w 0x3c23a8c9f0f46 0x1a7c4a083f10b26 0x29c3e987c917f2 0x29b4286415388be) (w 0x2120b5c9e700fa 0xd8c2868a1914da 0x5ae0b580510486 0x6143e083330ed9)) (q (w 0x1f2c02785a702d6 0x1aac1aa87c30f16 0x5ae22f80a717f2 0x1524021841d06fd) (w 0x164036806f0712 0x1c3451c82630e96 0x17844b1815302d6 0x2fe435586a5121e)))) (q (q (q (w 0x47c053845f07e2 0x27c1da87c902e6 0x3c23a87d70f46 0x10e64f87d30b26) (w 0x1f444d382550bcd 0x2fe4352896307e2 0x86a036c0a70fa6 0x1b410685d3021e)) (q (w 0xfc45fc869f1282 0x1f5c0538c9f0fa6 0x1f240b9845f031a 0x10602081370086) (w 0xbfc181821703f5 0x2b5c7298b3f0ae2 0x173c47885c50c42 0x2854355869f015a))) (q (q (w 0x1743e983f117f2 0x40405387c30f16 0x1efc67e84750e5a 0x1f2411a876d0082) (w 0x27ca036c04308be 0x117c080806d1572 0x1efc3b687c9014e 0x29c57f406d8082)) (q (w 0x15a44b683d880df 0x1f2c3e888030756 0x23bc1d08e30826f 0x148c29f84df0f72) (w 0x9a4386804f026e 0x1f045a5831f04ce 0x1cb411a87d700de 0x173c0b984b708ea)))))) (q (q (q (q (q (w 0x19543e986a11232 0x33f455c84cb0d56 0x117c053809f0086 0x1b43e38c9f0f92) (w 0x220a020c0410f7e 0x1f3402083c50222 0x1f1c04f817306aa 0x6ba020c0f700da)) (q (w 0x13ac525404383c2 0x6ba027c4e906b2 0x13e02782ef05d6 0x1b636a89a91009) (w 0x1440308c310ef9 0x13a40b080190a0e 0x232c4ab406f89da 0x13ac27485950f9a))) (q (q (w 0x27e0d681ab034e 0x4de0d682911251 0x4a44928c850e35 0x6b40d38be90302) (w 0x29720a9c83b0356 0x25620b5c4ed09d2 0x237432484c705b6 0x268c38086ff0caa)) (q (w 0x1d9441684a102a6 0x13a46678597103a 0x214441d84eb09de 0x69c5f4891f063e) (w 0x21343f281ab035a 0x4da0a9c09f02d6 0x13a404f81531196 0x2a8c38d413789d6)))) (q (q (q (w 0x5e40c081290eba 0x213409b80190ade 0x2fa43f2891f02d6 0x20ec0d581ad034e) (w 0x29dc3ae413790a2 0x5fc0bc81290e76 0x6ac0d681a717d2 0x17a2094c1371076)) (q (w 0x54e06282f108ea 0x247c45285cb1085 0x13ac27785af05b6 0x6ac0d681a717d2) (w 0x210c42c416b90a2 0x117c5fc86a512c6 0x1bc426812902d6 0x1e7c2c9881d07e2))) (q (q (w 0x4dc41d84ef09d2 0x6b40d38be904c2 0x34ca037c8510356 0x2122094c4a10a7e) (w 0x1bc3e685990206 0x2d4c3ae406f8032 0x247c1ce83170656 0x20744248765105a)) (q (w 0x1e7c3e6859b0b32 0x1bc0b0809f109a 0x2fa427684ef09d2 0x20ec0d581ad034e) (w 0x1bea037c13710a2 0x4d204fc8850202 0x1052018c0310076 0x62448d410385a2))))) (q (q (q (q (w 0x5860b78800826f 0x1f620b5c99f0681 0x1322036c06d0daa 0x1fba0b9c7191a7a) (w 0x1c2a0c4c837013e 0x355a0c6c15d0062 0x374440241a7803a 0x1fdc3ff88010fb2)) (q (w 0x245c22641ab8ea2 0x270c05041ad8996 0x2f3c0e1c3fb134e 0x2ebc72d8cbd1a92) (w 0xefc3eb41e19752 0x29c3e487c70f7e 0x106402941fb8eda 0xa461ad84b70437))) (q (q (w 0x11ca192c06f06c1 0x1bc0d7433380de 0xd660378b22835f 0x2cda1b0c06f162d) (w 0x1bc3db437f80de 0xf460378c7e8713 0x1e221c7c06f071d 0x1bc08243d580de)) (q (w 0xf5e0378908820b 0x1a9a0b6c06f02d9 0x1bc6bb43fb80de 0x101e0378cd0880b) (w 0x2192091c06f0245 0x1bc1cf441d80de 0x10ae0378434873f 0x2a186c06f0619)))) (q (q (q (w 0x1bc078400b80de 0x10e037804281e3 0xcfa037c413001d 0xcdc3318431938e) (w 0xcde12d86f70c96 0x10d63b8869d0681 0x23ea226c59b100d 0xb9a236c349068e)) (q (w 0x2032173c349068e 0x5bc40544738b32 0x57460387f10ee6 0x7cc193823a891f) (w 0x186c36983410686 0x14fc36487030caa 0x1e441a5834713ca 0x12462cc881104c2))) (q (q (w 0x123e3f8848f102a 0x269c4d184c31015 0x124438186d30dee 0x123c18b881513ca) (w 0x1fc4130834b068e 0x84407c448f9022 0x201c2d28705064a 0x11cc40784d90b36)) (q (w 0x11ce3d4848f0b2a 0x11cc3ed88c11029 0x123e40887a904c2 0xb0c19281ef01f1) (w 0x169426c88150e0a 0x1fc4130848f101e 0x204415d81a70b2a 0x113423987db0f52))))))) (q (q (q (q (q (q (w 0x1a5433e88768587 0xd1c1a2881505ce 0xc14393444d9022 0x19fc43b447389b2) (w 0x11cc40789e50d8e 0xd142268809102a 0x204415d834b068e 0x20342cd88070b2a)) (q (w 0xb0e40582c30b32 0x2052226c31d1321 0x1b0c1a5847393ca 0xd1c40588770cf6) (w 0x104449d448f868a 0x12de1d882268923 0x130e26c8a1d10aa 0x165c406848f101e))) (q (q (w 0x204416187c3100e 0x136450e84b6891f 0xb0c3e184130d6e 0x1f6c6c18752896f) (w 0x31c3de81770ee6 0x104c4058b7d0156 0x203a274c2c30f86 0xd2c274847388e6)) (q (w 0x1b0c340889d091e 0xd1c40588770cf6 0x11ca274c3451022 0x123c1a584e9096e) (w 0x202c43b867b0d86 0x11ce1a28811068e 0x123e17384a1148d 0x12de17384a11ced)))) (q (q (q (w 0x202c1f884c509f1 0x20443f88347068a 0x3bc3d944e98e66 0x131424744eb862e) (w 0x1bf4405881507e2 0x204423988090fe2 0x123e16187c3051e 0xfc42508441096d)) (q (w 0xd14405881510ee 0x20442398809068e 0x202a220c48f100e 0x11b434a867d10ee) (w 0x11cc4048347068a 0x11b640884410fb6 0x13a40c180c102a1 0x3bc3a988b9100e))) (q (q (w 0x19ec4a3848b0f26 0xd1c1a2880b10ee 0x202422087db0692 0x11b43b9881108e6) (w 0x20520a8c2c30f86 0x19ec4a3880b05ce 0x20240a8805107ca 0x5461a3834508e6)) (q (w 0x38543d4825f0489 0x1c4c1f98a1308be 0x554028815d030a 0x1fc41a383451172) (w 0x42416187c3018e 0x9142c98806848b 0x542122c80b02a2 0x144618425f8b26))))) (q (q (q (q (w 0x21dc130868102f6 0x31c3f88347068a 0x443d482c30f86 0x2b2c04942e79022) (w 0x1f6c18e881110ee 0x201c1a3834505ce 0x5e42c8880d04be 0x1f0c3f882450ea6)) (q (w 0x9160a8880b0586 0x203212fc31d0f55 0x2042173c1510b22 0x184340817b04c2) (w 0x5bc1a3834519aa 0x202c3f882450ee6 0x252218ec2c30f86 0x1dcc0b78347068a))) (q (q (w 0x2ac40587f1048a 0x32d42b0431d863a 0x250436186d30a5e 0x204443b83f10cf6) (w 0x202c1a58347068a 0x137c46585110382 0xb0c3e181510a46 0xd26173831d0f52)) (q (w 0x1a041a5c8771021 0xf964058347068a 0xd161a383450695 0xa5c40881d714f1) (w 0x10141a0831b0686 0x9443ed80d504aa 0x1e440288953113e 0x1fc43b9816f069a)))) (q (q (q (w 0x19541a4880f09e2 0xd144a086d307ca 0xc743d482e70382 0xb0c3e182451016) (w 0x95463240d582a2 0xaa41778343035e 0x2ac48a8b8705b6 0x1dcc0b780d50292)) (q (w 0x70440587f1048a 0xc743d482c30f86 0x19541a4880f05ce 0x277206ac3e5113a) (w 0x2b463c4151897e 0x1684082424581aa 0x7dc46b8804852f 0xdf419d42a98a46))) (q (q (w 0x90c4f9808d002a 0x3541f880611126 0xb9e44381468587 0x71a18ec40d0649) (w 0x6ba19dc89f00e2 0x8340388bf316a2 0x6160c28dd8841b 0x248a1a2c9db0289)) (q (w 0x2d4c09843478a3a 0x15aa1a4c317108a 0x10ac573434b912a 0x103c22c434d864a) (w 0x36a1a6c42b069a 0x33cc2fa8ba3117a 0x21540d740db8876 0x30aa1f2c4d9143a)))))) (q (q (q (q (q (w 0x56c03f807301b6 0x6bc1a381db03be 0x1ce26c89971326 0x36e2c4851f0fbd) (w 0x36c5ea82d90d51 0x25a4385806d01ea 0x14440ad86931856 0x6942c68b290afa)) (q (w 0xf943e2840300e6 0x14cc00c853d079e 0x83c10482111132 0x264c4cb802f075e) (w 0x13641a680f903de 0x13641a680f90faa 0x21ac085800880e7 0x166c3e987b31a86))) (q (q (w 0x1fac18b88230b26 0x52402d814481b7 0x1a044f5405b81aa 0xb6606a836c83bf) (w 0x2e6a1a3caa30ec5 0x84443784d90076 0x39610880e4869b 0x350c0a388eb0b71)) (q (w 0xdb6435878310a6 0x49455683c30a95 0x17dc6a1879d06da 0x277c0e885ff1232) (w 0x192c461876310d6 0x8743c1814710fa 0x21f432588c306da 0x3a0a092c783028e)))) (q (q (q (w 0x8d44da421d872e 0x1e0c0b2884086db 0x74458441658ec6 0x19542e78341067e) (w 0x1d8c0b281cc8787 0x210443688f482cb 0x5960b28782839b 0xf963c1816f1081)) (q (w 0x97a1f9cbc10249 0x192212fcd8311f2 0x62215c4a111c2 0x9140a24441991e) (w 0x11ce06a898a88db 0x171a247c0d50b89 0x3544b344b781aa 0x12ce06a84b2898b))) (q (q (w 0x1982274c0d50cb9 0x35448e44ed81aa 0x13e606a866289df 0x16ea283c0d50c15) (w 0x3542df451f81aa 0xa9e06a82a68a67 0x2c622a4c0d50dc5 0x354258454b81aa)) (q (w 0x159e06a8b488963 0x2eda212c0d50849 0x3540cf456b81aa 0x15c606a8d06833f) (w 0x2d522bec0d51775 0x3544db457f81aa 0x162606a863e8b03 0x3820cbc0d5032d))))) (q (q (q (q (w 0x35402540e181aa 0x4e06a80128097 0x1b2a2d0c0d50d19 0x35436645a781aa) (w 0x34e06a80d28b77 0x21ea2dfc0d50e55 0x35418545c581aa 0x25e06a80968617)) (q (w 0xcda1dec0d50779 0x89405d40d581aa 0xb6c1888315045a 0x36c327833f01de) (w 0x1f4c14782cd1002 0xbe44118ba10b36 0x1aac32a84a108f6 0x2ee4358ded0d42))) (q (q (w 0x1e0c3a081150461 0x1674160805b05c2 0x2ab40b5833f169a 0x1e7442783410ed6) (w 0x200402dc43f0032 0x7b206dc4f1062e 0x16c6a1810f0e06 0x136443180db1002)) (q (w 0x16e26784a109e2 0x222c3568ab30f05 0x16c5d784db11b2 0x121c275881a80b7) (w 0x1a443cf84030b06 0x1c7c43140db8942 0x20020b5c3a1074e 0x13540e486b3138e)))) (q (q (q (w 0x7bc102852f035e 0x218c189879d109e 0x84431941c98e06 0x72629e816b0392) (w 0xe841d38db510c5 0x27e407781c883db 0x160c2d9881b062e 0x7b45b384030af6)) (q (w 0x36c3e98baf0b32 0x1954250805b0eb6 0x1a7c47886ab113a 0x21ac6f686a11232) (w 0x454186405b8176 0x15140e8826a8177 0xc5c2dc8341067e 0x200457185d7155a))) (q (q (w 0x166c41180110f06 0xc144318b3f01de 0x8d404487d3175e 0x1954478891900b6) (w 0x37b4355869f0d42 0x1e74427886b0942 0x1c8408580d680b7 0x5bc0c0833d0f06)) (q (w 0x35e02d815d1002 0x30ec1d383b90bfd 0x31c108878310c6 0x36e04480190156) (w 0x100c06d803903b9 0x13242fd80d281b7 0x1a8434c89df0682 0x193c24387630c9a)))))))) (q (q (q (q (q (q (w 0x244c18b80ef021e 0x21ac25080db0f4e 0x20043ce884f051e 0x34e2018dc91b16) (w 0x300410b80d503f1 0x19f43628acf0686 0x1a5447884d50caa 0x120c31186b10d32)) (q (w 0xed41d3804b09da 0xdcc039832510c6 0x1e74427845b06c6 0xb84234846708be) (w 0x356206ac4f10942 0x1a6439086551546 0x218c1d3848317fa 0x324008834d0032))) (q (q (w 0xb84207840301aa 0x21ac5d784a10fa6 0x362c3a08dc901a6 0x244a069c2f91002) (w 0xcd40f780d5821e 0x68c05589311152 0x145c44581b1034a 0x22400c82db0f76)) (q (w 0x30ea06dc80102ce 0x376055893101ba 0x59c35480db136a 0x22414788010032) (w 0x7720e4c783175e 0x37606e833f0e2a 0x16ba0f6c11b071d 0x2ddc21b81a305ee)))) (q (q (q (w 0x4b45d7835907ae 0x55c5ee8c0516a2 0x7b41cd89cf0186 0x104c24a8499006e) (w 0x7e608d87d51226 0x645a880f11189 0x1c8422b83631292 0xf940648a570666)) (q (w 0x126c48981f90f06 0x273c05587d50742 0x46c0f68499092a 0x7b620988011082) (w 0x7265d788d90391 0x362c0b78a770f05 0x7e64208801067a 0x16dc3b1831716a5))) (q (q (w 0x1aa4211801911fa 0x10ec1f681e50b42 0x14433e86f71802 0x120c51e869511e2) (w 0x34c43580cf0942 0x200421f884f00b6 0xed41b181f91082 0x1cc43183a7064a)) (q (w 0x1164201840f06ee 0x34e0f6883308b6 0x1d045d7828f0df9 0x116c06983730392) (w 0x34c22f805a81a7 0x7e442081ed1066 0x163428085ae81a7 0x94c078875b17da))))) (q (q (q (q (w 0x1c8410580650bce 0xc1443188410bb6 0x7b4419886b175e 0x21020e4c0110f06) (w 0x20cc0e4845f01ae 0x5ac24140d783da 0x1684153841b0a7a 0x1a7c23584c907da)) (q (w 0x17fc43e89471232 0x33c06187831876 0x1284055843f109e 0x16c43580c9019f) (w 0x645d7884103f2 0x7b441980d301ae 0x26c235868282d7 0x23c42fb88dd0906))) (q (q (w 0x350c325864d0ca6 0x1c8455187631ab2 0xd3443183a717fa 0xb84233846902d6) (w 0x128402d80cf0e82 0x21ac5d7884103f2 0x213c3e980d70032 0x34c4198801087e)) (q (w 0x13c4306405b83da 0x95c17180db0c12 0x59c46680dd03a2 0x1d043c186a9062e) (w 0x31406389310032 0x2ac02d82bb0112 0x1e74427880101a6 0xaec0d3405b887e)))) (q (q (q (w 0x33e09f80f48137 0x2fc2069c1151c4d 0x5a402a40d78436 0x1d603a800e80ab) (w 0x36e3878b270e0d 0x1d343eb86050f91 0x1d1a06ec7d10f7e 0x3d63b88787048e)) (q (w 0x59e64f87271779 0x21820b4c4130929 0x5bc402416b8b22 0x7263c381a7908a) (w 0x79665688e90ac1 0xb9a0f6c11107a9 0xb6c4738e0301de 0x1fbc0308805051e))) (q (q (w 0x6c4473895e8437 0x86c3ee87bb0156 0x87210dc7ef00c2 0x6210ec14700a2) (w 0xa3c00d421b8436 0x8c410e87868463 0x3bc19f864b10fa 0x1fec48983170452)) (q (w 0x86a103c805040e 0x1b94273421b85f2 0x9541cb84db0baa 0x20dc4a3864b0682) (w 0x10a401985ff10fa 0xc5c48980ef028a 0x24c464780ab0416 0x86c402828f05aa)))))) (q (q (q (w 0x20dc2ea86e4843b 0x2454413828916fa 0x2ac05988f10d5e 0x3bc19f8a9f0c96) (w 0x81c1878913062e 0xbbc48f874503fe 0x87416d82eb05e2 0x2ce10d8805051e)) (q (w 0x24c4198811519c5 0xbac177891f051e 0x18920ffc0b30f0e 0x7bc105801911ce) (w 0x6c418b8115062a 0x1e1c0ff87bb1262 0x2ce402828f0166 0x3043a2817f1089))) (w 0x69c3c3880503ba 0x17f8166 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(2,31738066279019207557824551),(3,1277980),(4,5829734127279257632800),(5,8523391177982414659698),(6,12148154512),(7,1753174),(8,118210050777247),(9,124836680528061379620634655),(11,127242025229758921382625287),(12,1425454),(13,129205167079583),(14,15435522103),(15,37782326473739374294351901),(18,102816619585687),(19,118208238706841),(24,990903529190432916),(32,119309226369078),(33,1049437680969285774),(36,765690009562390577),(37,15052993577442018426905),(38,788217349924118560),(39,1040449174083395756),(41,121510666362994),(42,3579060207450853728281),(45,118210050277488),(53,12550627421),(54,12483526717),(55,120410684145750),(56,1058448728514699406),(57,1058472920454709362),(58,8486484176283508367392),(60,96217939026070),(65,62870636585526976587088008),(67,986406528108871734),(68,102816619552880),(69,100066229706806),(73,96722588789153246367678496),(74,842260551090184256),(75,2028481147634191950832189986496518),(76,127242468005662085500534803),(77,15436562487),(79,27506087995559712257204246),(80,106390084321065885076029457),(83,12214255649),(84,65289816399338940839149704),(89,842273743954657312),(90,963870386419859479),(93,12550791327),(95,129207784415402),(103,981886983817388059),(105,102814739865633),(106,842273747042017394),(107,121510666338515),(108,126458468679770),(109,3772914467097409416087126382215184),(110,579412160151487515409336680479),(112,8782530966035846037480816169443342),(114,15772434619),(115,1040432130646196270),(120,98967926202513),(122,96719895442921293625950238),(123,12215115830),(124,129207784546474),(129,68312352552513622515048562),(130,6936818041063652671602),(142,544759510679549847462653173908),(144,14508844018487257410486286),(145,824257699667894444),(146,3205006988523055038949579540348942),(147,86745039536134485736423450),(148,309519165923789312968807014432),(149,10470228001),(151,1022629754909434637268208181262),(152,85770296361021),(155,8117274542246364086417),(157,127005874454574),(158,1040455770481967273),(160,10551785333982039891993),(167,73753035258635561605455986),(168,986404880721215644),(169,1044953323332116595),(175,981870484969185307),(176,61579160985631),(177,103916332548273),(178,47758325821940379813298198),(179,1035952173807517878),(180,990912328974418034),(181,15436054643),(182,8080516178031825715357),(184,968370137822928929),(185,12987489691780497276944),(186,10470162465),(187,1058466323385000050),(189,1072111387911702669827462397966),(190,40543766306322926686809543506871648285),(191,842273745968005234),(194,968374535870193809),(196,539798076754199746246133145622),(197,32342123342418310018056206),(198,990903529056141345),(202,279803768724034196522601160718),(203,37480722275694266527842348),(207,155186539809358292502740654338078587346978),(208,14905419600110310195234),(211,8321769503),(213,8633913981794037268512),(214,240186967199498103152342990870),(215,12081004712),(217,129204428857489),(219,10846928735012546469894),(220,10847144912192706764806),(225,309519165923789312967666040849),(226,747772004608661836083826647082),(228,10604216353),(229,8634058106882013003818),(230,1585384726780051548),(233,10604445729),(234,109412398870107955571154991),(235,31738066224965565326655522),(236,2535585955985303143781221217329166),(238,842273745968218226),(239,130576975463104840372322318),(240,70730646931614497103020064),(242,4169428075403664547854),(244,1040432681274695731),(245,4612167953619590832145),(246,120410080870557),(248,127005875372207),(252,118210050261025),(253,65893320177534708943863830),(254,1342130966965354539),(257,1058458625931337901),(262,1058448728514576526),(265,15637995687),(268,11142342363015744405542),(272,97318390079534),(275,1058470170803470504),(278,102816686727334),(281,411078048925822023393198867443441444667426),(284,1504246260704862239),(285,7464206541237453734074509424951330),(289,4169401058205423108110),(290,1841990941372784663),(291,96718677764131256539545629),(295,66196436693305051794628622),(303,29318849468124207614500886),(312,12148154542),(313,8080624250677779161202),(314,129204361674894),(318,15772434607),(320,720663361889681553),(322,71633466912552109795049504),(323,37782510941182860168790047),(325,100617462112370),(326,102816485367922),(327,102816619585650),(328,995413729310515357),(329,6936818044912748806259),(330,1058472918306521134),(331,562081301574764766021884788850),(333,86446239594483644998475808),(336,14020088496554242351149),(338,1058442131243597990),(340,5755866086189583261743),(341,4612167953619255377949),(342,124829560836968207312216081),(343,1445724207648178236),(345,9002857884217955819673),(346,11843219540481889509390),(353,18777475346039407842518312406393028639),(355,4169256924873861890079),(356,990912328102273183),(357,968376736504078400),(358,8338910223695779127410),(364,30226355602178709735620626),(374,32040223802814887383883816),(377,1103511113872875695),(381,977368534273679392),(382,55915217450096557952253966),(387,990894732963119137),(388,119311441313825),(389,14315123814493904920648),(398,986406530055766216),(401,1032479775902164654429017956383),(402,14228750536),(409,119311441690777),(412,898782251622495135889449558077),(413,8671005645374336917646),(418,18136064199188913963876374),(419,87420906111004),(420,102816082034749),(421,65893320069440622446247966),(422,129208119943282),(423,202865264607246),(424,129208053096635),(425,37783101309056862373797917),(428,14564384972),(430,100617260572822),(431,309512515282083773737479692314),(432,121510733349021),(434,8523229028602338467990),(436,309514329630174497402702397472),(437,31133049948863736691679246),(438,1035928531555762223),(440,12027736550504451858438),(447,14564294809),(448,8597223188624259342489),(449,508963939410108433),(452,121510599155912),(453,115461271756914),(455,986406526230118514),(456,79172353777679),(458,986406529921523826),(460,240186966941122062539573903385),(461,1049459124130234482),(462,69820078277728850502443068),(463,39216931939441972540383522010923368584),(466,986375740105891990),(468,1486246157188956235),(473,8523224525002308313241),(477,13577312604388663763015),(478,68457777371357753251562782948707270681),(479,309514329630138465305336471574),(481,71946777714161043026866710741162213408),(484,15435751488),(485,981870487116668955),(488,6899906535768945041562),(490,986399382491603098),(491,69823546729544850863652978),(505,3772919422483864392096248014045198),(508,111234162421339913628229664),(509,103916399558813),(511,1712272),(512,792729752825872427),(514,98967926169768),(515,842273747042107549),(517,12470512451469814947858),(519,118211795902578),(520,120410819158130),(521,120410953375858),(522,1017933376915914866),(523,34155733468816078933450784),(524,119860996235379),(526,119310703116439),(527,27808651491859996669722653),(530,15089702383366206349318),(532,120409074057391),(533,309514329630138468605683499040),(534,34155733405747540530479118),(535,1040455772025577647),(536,8296297847301297351307029624668192),(537,1441204661343617056),(538,11806627855084101566494),(540,1950152650922614810),(541,1179729),(542,73752592532275843088703636),(544,1040432681274720302),(547,91280319496422628805435430),(548,37783101309056310470508573),(550,19647221500734295821754394),(551,356564514415498574932065345568),(552,2535541388329872973888874172645402),(553,8596691698439032274976),(565,1585320401255899168),(566,123623216746345976574459929),(567,968391028141899890),(569,264949393471234821048244518918),(571,7859141725703172726934),(576,66196141946244982651985978),(578,309519467786282299260091490318),(580,12765583798203610259485),(583,222653386473478),(584,124259512524914),(598,13023964328121953173595),(600,247617025508246573941046968348),(601,307039356319764441765379637276),(602,777497074875284440977139712047),(603,224852409729030),(605,14832844956),(606,128657491894475),(609,1058472920723415154),(610,123623216985037856403873806),(614,114856586921469712085499963),(616,1022604971449958754996294475818),(617,1017933926738837618),(618,194621209362531),(619,8486484176285388226592),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(624,569507429509234136301787545647),(627,124258908258418),(628,1787984033285242952),(630,1824012830304206920),(631,1747451636638908488),(635,571996610391591634844800704626),(636,1837523629186318408),(637,2398346975798534291481),(643,1769969634775760968),(644,96720928442581621129281584),(645,37783101309060161311834144),(650,34155991687204313848209440),(651,69520134538887693346340978),(652,1621353597059530792),(655,213857293451270),(656,842268247806033966),(660,8043618164836114104336),(664,37783211921949166198521888),(665,216056316706822),(666,1753143),(668,119853277724753),(673,1053929182612791326),(676,4317051569790144544820),(677,6774587281134452704862011895906374),(678,127008761045161),(679,1058466873409724530),(680,1067481765285863566),(681,15906717868),(682,15906472108),(683,129204428857453),(684,1058442131310518414),(685,4685689757393953241241532473016346),(689,119861331779699),(691,14942272545964605792262),(693,2140029502325308669958),(695,309519165923789298674753200160),(696,14942425704640249831496),(697,134705409843314),(698,134705409581170),(699,12765628834200420835359),(700,124808731189362),(701,134155586912370),(702,15053106169082507141192),(703,8276050094276458866474263528505420),(704,30225322453892447099748358),(708,14351832620417824284678),(709,16443416690),(710,16443154546),(711,9731956782),(718,1751962934055714870),(719,94905288935630121780789279),(720,30226429398166602210934808),(721,127006881996969),(722,1058472920455127154),(723,15052993577442018517068),(733,1837530777085706321),(734,96768432914478),(735,123323420671525002857349152),(736,14362787964),(737,14315123789751604543522),(738,47688082829932397421023843468236267546),(740,15089887040847405711394),(742,1932159145617358880),(743,3547451),(744,37783101309053563839332412),(746,128657491198027),(748,104580717454763507384549435),(750,128657223237738),(751,279801350429790208583092281358),(753,1504330933032943630),(754,12802603372845937917984),(756,70125667499463421895819379),(757,7453272829182474403985),(758,11745468561),(759,8117414156033902870561),(760,70730203939519856489267226),(761,3318043),(764,4169256927621567168529),(766,3023135),(771,1950141653927059470),(775,1765473732937826358),(776,1837531326975754294),(777,11806479192865420779552),(778,3186983),(781,130868618297737561342558240),(782,3219755),(783,96718677547955176427749399),(786,19647258394225192691089440),(788,3481903),(790,34155991687194967395319822),(791,134155989614649),(792,37782473903561930608689177),(793,1062978720179241074),(794,13355929156955920621615),(795,1040432131048849454),(796,710632896440371636154793197594),(797,986406526565662834),(798,3383611),(800,85768417189916),(801,129204361732241),(802,37783211994004011390222362),(803,3350845),(804,11806479192865622130720),(807,1032495794575179479632694444058),(810,3547457),(811,3187015),(812,1040455773099319471),(813,3219811),(815,3219787),(818,12987016787981905428497),(819,827030392408698227363630276622),(820,986406529652744306),(821,34155733486844772838801434),(822,1292595221972615200),(823,3187019),(824,32342160285472444234817567),(826,11585118278274758623261),(828,986406529451376754),(830,3481935),(831,3514703),(834,126458267345010),(836,237499880882190),(837,874040981626041832441477595162),(839,111225787599529899735916561),(840,1017928977057505394),(843,3514715),(845,120960977551517),(846,86871082672158),(849,34155991763780352531103776),(852,86868935172111),(854,1058448729051447410),(858,3383655),(859,115461003321458),(861,32342160285460896812359702),(864,37783101309053563100954672),(865,3416427),(871,12986944724889504055321),(872,64987511112390551940628494),(876,37782916774043986778521632),(877,34156139261156903793066016),(880,95665095450673),(883,102261091606586),(885,14362239088),(886,8043753311868605218931),(887,1445717609303212064),(888,2951812335760220307470),(889,34156139337718097458356256),(890,1058473471284658290),(892,13356005721448725102683),(894,118209782366361),(897,3383659),(898,124259244089458),(901,10604478497),(906,1445740694684819470),(911,1062978720179503218),(913,986407080079966322),(915,8338914727845095194738),(922,1288112508703596570),(929,1017933926738862194),(932,1035946675981140177),(938,837770147146154099),(941,124257364779122),(944,842273197621723251),(946,1099002568590942322),(949,64475265903537215234865257122017591328),(962,129205234262175),(969,12765583798204147130397),(973,37783212016547850265255962),(978,10551947470166701629462),(979,846779546565165170),(982,747675611052908593),(983,123616834470152191827386402),(984,10551929453568162258958),(986,282280554205729115229634494482),(989,842274297670320242),(994,1017928976990388338),(1002,120410953048178),(1014,4169256927621567135761),(1033,70728875764939349811445791),(1035,15436791932),(1036,11812429870),(1037,14020088509750865256508),(1039,15436791923),(1040,1753191),(1042,986407080079573106),(1050,8707854109071897649292),(1057,111225787599529898595065903),(1066,124257096343666),(1070,34156139261156903793131568),(1071,14362239040),(1076,13577312604387119996975),(1078,117657945636953),(1079,1058472919582457970),(1080,968374537346556018),(1081,309519165923766780675810918429),(1082,15771983918),(1086,3383583),(1087,309512515282083774287235506198),(1088,93469629595694),(1090,10551947470165694996502),(1092,837722313356206107),(1094,3383599),(1095,12986944725439260139551),(1096,3579060207449847095310),(1099,1059731987518848873676346228762),(1100,995413728706117746),(1101,106696226800973937059004448),(1102,3547423),(1104,1035947775492276339),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1107,981870488190722141),(1108,14206428078128464511811598),(1109,85769423659067),(1110,3732416480631746550397719739105311),(1111,10201727009),(1112,10551947470165694996494),(1113,86441775180659589822799886),(1114,11142315338119512449038),(1115,10604380193),(1116,968374535870169230),(1117,11806479192865622130736),(1118,581900130225930512271197724686),(1119,1044962120432017454),(1120,37782879758955350617096239),(1122,986406527706718322),(1123,120960977641586),(1124,309514328670813196232205615135),(1125,1044962122311065775),(1126,19647258394216945615552526),(1127,3121505),(1128,990912328974811250),(1129,37783101309053563839152154),(1130,240188176272882659873069162527),(1133,2974049),(1134,3514721),(1135,12214755392),(1137,309514329667031956752364208157),(1138,2951812344557387202574),(1142,1292586425543950368),(1144,3383643),(1145,2892123),(1146,1585350638228439128),(1147,3416379),(1148,2580767),(1151,1873550777474744352),(1152,86871083286543),(1153,1035913683047817277),(1154,34154552733070276633559054),(1155,15704367200),(1157,14362787904),(1158,117659959279646),(1159,3547439),(1160,13578424996245335941165),(1161,842273747041992818),(1162,1040432131183337622),(1164,3416445),(1168,128105655492774),(1169,1058473471284396146),(1171,279805884528870633537433624608),(1173,12617998514),(1174,1032495794575179479080858001434),(1175,2892079),(1176,103366643867762),(1177,96217939001494),(1178,102816082550934),(1180,12214599767),(1182,19647258394225192422604814),(1183,120960977657970),(1184,3383631),(1185,1058472920387731570),(1186,194069171585038),(1187,3416411),(1188,2730433400723600564246),(1189,119857371389982),(1190,14832607381),(1191,842268248410013742),(1192,1044962120432017583),(1193,1040432130981970062),(1194,70725702582641667231645744),(1197,19647110820264355939139598),(1198,10671480878),(1199,14508844000472858901004302),(1200,102266796138554),(1201,3481969),(1202,1288046537603203079),(1204,14631010397),(1210,792727553399988360),(1212,968361341596418201),(1213,2974017),(1214,120960977617053),(1215,309519165923766780676683456544),(1222,19647258394225192691040270),(1225,15772434587),(1226,6863017558368784269427),(1228,96218677321870),(1229,96218408771726),(1230,819738702581866553),(1232,79169199677487),(1233,14020088508102268911676),(1235,13577366650333239574576),(1238,1932106369059192864),(1244,87971601793169),(1247,14564376775),(1248,29319845722916825407553568),(1249,3023201),(1251,123617277192009961460531234),(1255,120410617782426),(1258,124807925784691),(1260,7017998479299053705291418459914246),(1262,14765744338),(1263,11806479192865420607517),(1264,986391685037965471),(1266,13356005721448725102666),(1273,29319698112917294823981070),(1274,10551803340134145040406),(1276,12765709902292852490266),(1277,29319845736440270149648410),(1281,4169450606599229603872),(1282,13577312604388663763017),(1283,13577312604388260847663),(1285,1585329197751697440),(1290,29319698112917294823981078),(1291,1657386792527921249),(1294,127008761110697),(1302,120410617757883),(1309,4612172457219889520669),(1312,824246703410585742),(1314,8486331036855090659496),(1315,1562802403186180128),(1317,1044962122311319752),(1320,12987070831177098764368),(1324,3579064711052024610830),(1328,1558330689396105298),(1329,4612203982417885093917),(1332,100953275899622720009322576),(1334,109962371203209),(1335,309519165813032273038830600224),(1339,968376734893449369),(1340,1657386792259428400),(1344,1657386792527601681),(1345,2951812335760220307473),(1350,1932106369059225632),(1354,129206173704365),(1355,4612208486017445355549),(1356,12323478936883206602766),(1359,19647258430245742634549270),(1360,4169450606598088638534),(1361,10671595665),(1362,129207784677578),(1365,11806479192865622065184),(1366,114859759342597481028821024),(1367,1878069771875745852),(1368,13577366650333239771216),(1371,11585037196439035723823),(1372,100062068351030),(1373,15938423776683032313870),(1377,29319808829428677921341469),(1384,4612194984013112664081),(1385,14020088509751939129436),(1386,118761684885575),(1389,1558361475721682970),(1390,4612122915974116933661),(1391,127008761372873),(1396,972895730301067417),(1397,100957481266341228285886534),(1400,31738066224962816010682402),(1401,1058448728716075162),(1405,129207382007967),(1406,129207382007995),(1408,127008761364646),(1410,29319845686869884500394006),(1412,52174511276858908223245567086349860904),(1413,127558852821063),(1415,129207784661167),(1418,309514329630138468605683433504),(1423,1053925882802675799),(1426,100953275899650754803933258),(1427,37782916796570231252451357),(1430,1585386372356243488),(1431,3691638735738239548982752413351968),(1432,65288746528717261354746001),(1434,127008023060630),(1437,100066162270238),(1439,1558304301117038618),(1442,309519165923712737481087778833),(1443,117269494144196338226946082),(1446,122105197422654854925770786),(1448,102816485294234),(1451,1058449279075868826),(1452,119861331804371),(1454,282280555164973319511150526504),(1455,12987070839973862924320),(1464,10551947455322220896270),(1466,1360178899908419598),(1468,103915862761628),(1470,126458267320470),(1475,1040432681274695830),(1478,15906611372),(1481,11031603344631304355874),(1482,96718234826095207838384153),(1484,1067464173972308110),(1488,15436791920),(1491,15436529728),(1492,15436529760),(1495,15436529776),(1497,34154552733070276230897686),(1500,126458199785502),(1502,15436791990),(1504,837756402579406875),(1505,12987070831177165439005),(1507,119861130215514),(1508,126454440845342),(1509,126456052301854),(1511,15436529788),(1512,1504264404458881038),(1513,1945617167941189646),(1514,86865713946639),(1517,837768498281513018),(1518,986391134678106271),(1519,96768768688283),(1523,37783101309053013345042446),(1526,102816753819818),(1527,101716571013289),(1530,119857237205085),(1531,87421577068602),(1532,1585329197751664672),(1534,3579082722150455705617),(1535,11843372707403870724128),(1536,1504261105521393734),(1537,1504261105521393678),(1538,986391685037899935),(1543,129207382007965),(1544,8670960626968637456412),(1547,126454441336862),(1550,981871586695684126),(1552,1585386373430124576),(1553,11812593830),(1557,1058472916629209118),(1558,128105386918038),(1564,65288783476248604570755208),(1565,1288055334098952214),(1572,126458266279959),(1573,37783101309056312685330464),(1576,11812593819),(1579,10551947470166701637663),(1580,824246703410593945),(1581,1053967119656853683),(1584,8634098664021563957402),(1589,124806650757288),(1593,11843593371688433352735),(1595,37783101309056310537617437),(1598,129207314825403),(1606,11142306355109513519118),(1607,1040432681274720431),(1609,1040418382992457758),(1610,8523364137141049614495),(1612,124806986391724),(1615,15436529779),(1617,126458467868762),(1620,126456320385082),(1621,119853948862539),(1623,128658296430698),(1625,819754099772031091),(1628,1360122824748253201),(1629,126456052252696),(1630,126458468417626),(1631,119858982183002),(1632,12214755424),(1637,98967590600800),(1641,34155733486820580227538966),(1645,86867861430287),(1647,11806425149670160719904),(1648,11806208974138932191257),(1652,197919140020263),(1653,101716973568151),(1654,1771099121151472033814),(1657,9664077871),(1662,1753203),(1665,87971601760401),(1668,12214730839),(1670,747805852612901954708832616486),(1671,100065759387672),(1674,15772434541),(1675,819741997224288271),(1678,824254950418817166),(1683,129758144454826),(1685,6510223424),(1686,79169132552207),(1688,15435980896),(1689,34156139337732941200875552),(1691,11142545051387255144486),(1692,4169432588352093552672),(1693,12765709907790813421594),(1698,981870488190181403),(1699,34155733486830477442932768),(1701,1585388571379499040),(1702,37782879876034095910985742),(1703,11584825526706659303450),(1704,100615380738087),(1707,126456320933946),(1708,11806618804453869215776),(1709,584374197137547170308611612812),(1710,66196547657538609962229900),(1711,2103176548773827706911),(1712,166029410197518),(1714,7674566196924947480712),(1717,1053962166686457949),(1719,15435563063),(1721,981870487184056384),(1724,10551803340134145040398),(1725,3579078221848289452046),(1726,1053944574902657067),(1727,579412158749192656499387793422),(1728,837756396002205711),(1738,15435980864),(1740,85769423954013),(1741,963853891463290969),(1749,46849454574777929994330134),(1751,1053944575707963435),(1752,15435980912),(1755,86867928817694),(1756,1634868793652740128),(1763,128658297241706),(1766,114856586921469712085499964),(1767,126458199769116),(1768,309519165923789306921090285597),(1770,120407261962385),(1775,118209782218911),(1781,127005875372078),(1782,12987070831177367224352),(1785,11585118260681968443421),(1792,114852565058373787260248124),(1795,13614206068893428342816),(1797,56825306493165181198278796),(1798,1035914782559707169),(1802,968374536943952026),(1804,824246153520562329),(1807,15436669065),(1808,85768417288256),(1813,11585361481450796834863),(1817,120960977576123),(1818,13577312604388730609711),(1819,990912328639266987),(1820,71633024136651145304473632),(1827,1414215499172503602),(1830,32342123342433154566053902),(1831,126039150752886889338339354),(1833,12765561280206010277919),(1837,128658296979562),(1838,128653464518689),(1840,788217356501598353),(1842,859185701154617269142688104474),(1843,859185698018648258062359674903),(1844,15237960914989107077151),(1848,968361341596409889),(1854,11806749441829015871520),(1856,119857371365409),(1857,11677196303),(1861,1873559573903409184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c3b381791089 0x2cc0d3878702fe 0x165c41340b3900a 0x5fe27686bc82f3) (w 0x69e08a810900d9 0x7fe16885910829 0x7fa0bcc0c702f1 0x218408b8159018e)) (q (w 0xe4034895309b6 0x25a4332872483ff 0x21ac42a80f1108a 0x53444b859111ba) (w 0x3bc26d81ff02ba 0x254c43081a704a6 0x3144402803900d2 0x4543f781170212))) (q (q (w 0x53417582d483ff 0x14dc1158c6b0516 0x14ec26e899918a2 0xe403489530076) (w 0x21840bc8158829b 0x53401c806912a6 0x16543eb414d83fe 0x17040b8804c82f3)) (q (w 0x4543f788050fae 0x8543da414d829a 0x17ac13b417183a2 0x1f120e8c20f152a) (w 0x5843c141ff89b2 0x1f640b7876e82c3 0xbd41bf80ec840f 0x85613c864e81db)))) (q (q (q (w 0x86e05182e90571 0x22c210ec3f1049d 0x349a118c4a111da 0x2e645c6426b841e) (w 0x9ac1d8811700d2 0xe140eb406995f6 0xd041a18bf9053e 0x2e1a13bc64b0d3e)) (q (w 0x66c196428986ca 0x127c02580970c8e 0x13ba0cdc0af0942 0xf841b883a30cae) (w 0x132434f894107c6 0xd0c19f82650336 0x22c40a480af01a2 0x11a42338655113a))) (q (q (w 0x285a0cdc3f11af6 0x99c1328519032e 0x157c10f8276854f 0x192c15383410ac2) (w 0x51c1b8887d0006 0x128423f86570d72 0x11ac26484ef0a0e 0x1b7c1f183e11806)) (q (w 0x119c0cd86810d56 0x157a001c3f108d2 0x1a0436f8c01032e 0x344442832c832f) (w 0x22741a0834305c6 0x512068c1970caa 0x146407f85610bfa 0x6640ce8245096e))))) (q (q (q (q (w 0x191c35c837101a2 0xc2c02585070cae 0x119c25084a3093e 0xc02e83f108d2) (w 0x132447989d881a3 0x27404c86008333 0x68415088cc8133 0x21f43258aad138e)) (q (w 0x2760a485ff1232 0x620cdc0ad091d 0x2bc04b419d8ab2 0x2a6429c83e2843f) (w 0x1fd408087d88543 0xae62ca80a6854f 0x26e2173c26d116d 0xc92174c2f917ee))) (q (q (w 0xeb41ea42f586e6 0xc161d78a9485ef 0xc3622d856308b9 0x1ff438e81811079) (w 0xc46706883c8303 0x81c3f0432d8b32 0x94c0f18404840f 0x1a6c385433784a2)) (q (w 0x29c0628b34867b 0x22642c885950622 0x1c2c0e983610222 0x31415c433d867a) (w 0x4e4051816286cb 0x115a09bc045026e 0x1ec1c68137091a 0xccc192802300fa)))) (q (q (q (w 0x11401b83ad1aba 0x22dc38581d302ba 0xcf6385833d0222 0x22ba1b8c0c30749) (w 0xcf41b8815d1baa 0x5d4061828086e3 0xcf40ae83710256 0x5d2140c33d022e)) (q (w 0x57409580c31a06 0x22ba1b8caa3067b 0xcf619e83711ce2 0x120a1b8c2611181) (w 0x19ec4a385771296 0xff21bfcc01074e 0x1cc20c835b86b6 0xf9c1bf8e5d072f))) (q (q (w 0xd8c1408e81040e 0x74c062838d06ee 0x11621d1c403067a 0x74c06283a308ea) (w 0x16540ff43a3867a 0xddc1d180a708aa 0xe5c22c41ff871a 0xc241c6837703fe)) (q (w 0x16020ffc33d0502 0x7d44b2885d04ce 0x1de44838841057a 0x27e417f83011072) (w 0x1e0a1cbc3a7063e 0xe5c080847d1346 0x251c48c84590156 0x19ec201889d0b9e)))))) (q (q (q (q (q (w 0x3974600837f0d02 0x72418f830903fe 0xa04740820707ce 0xe8c0538363067a) (w 0xe5e19e830883ff 0x16541d1c40f08ad 0x1dc6758c38874b 0x18cc72e407781e2)) (q (w 0x122c12583a7038e 0x4d41e780ef0072 0x8401180df07fa 0x574032807700f6) (w 0x22dc385804503a6 0x252c2e88c92838f 0xaf42cf424b8f06 0x98447b864b1176))) (q (q (w 0xeb63d285ff10fa 0x147c0fa82670b85 0x9ec13f8e5d12aa 0xc0401c886f057a) (w 0x4d401889650b3e 0x1a6406f889d0b9e 0x19403b81c700f6 0x20e442083ad0032)) (q (w 0x92c0b781010f2e 0x35c04d81c9063e 0x3a041f3815d0dda 0x74c57480a70502) (w 0x81c45b870b008a 0x115c201845b0156 0xe940ff833d072e 0x7fc1cb8ae9014e)))) (q (q (q (w 0x237a06bc33d03a6 0xa0420c8459018a 0x19c425081c882df 0xf3c0b7871f1cba) (w 0xe341bb8325078a 0x81c0e983e706c6 0x1dc414087f71d02 0x5be1cb833d01ae)) (q (w 0xc5c38f85d11cb9 0xc94018811d079e 0x1dc03d802301be 0x1e940a5801900a2) (w 0x12847298699113a 0x3a04103815d0392 0x20043b882a70fee 0x22dc385804501ae))) (q (q (w 0xa04029833d03a6 0x115c201845b0156 0x81c00e816f072e 0xe5c0b78ae9014e) (w 0x5bc376833d03a6 0xd6a018c281072e 0x2282018c03106ae 0x1de0e9805306ca)) (q (w 0x1ee0628599014d 0x21403e8033026d 0x116c1bb839301af 0xa0403b804500f6) (w 0x11d418888b70e16 0xcf40ae803103a6 0x1ee02280d680ef 0xbc42f482130ea9))))) (q (q (q (q (w 0x29c06bc0c515d2 0xa0402981378b2a 0xbc41c085e88297 0xe8a0e3c0c502df) (w 0x15441ec41ff887a 0xac407481ff064a 0x8c11481af056e 0x1f4040886f0042)) (q (w 0x63408e80330072 0xa04018815d026a 0x22dc385804500ee 0x3a609b814b067a) (w 0xc40ae80df00f5 0x1c2c074814b116e 0x78c075407b867a 0x20206fc021010a))) (q (q (w 0x6bc0b1822f106a 0x116c1b9832501be 0x1dc018815d00f6 0x28c0a588b7008a) (w 0xcf438580e9014a 0xc941158d5a80ef 0x2040108023035e 0x1dc2f7803300fa)) (q (w 0x52c07480a3014a 0x57438588b7008a 0xc623a8031067a 0x74a03bc22f0aa5) (w 0x3592018c33d0062 0xd840118395006e 0x57408981690cf2 0xc445b870b03a6)))) (q (q (q (w 0x1ee02981388047 0x1ab4053834d0659 0x206018870b021e 0x16641cf83730621) (w 0xf640f38333064a 0x354053815d010a 0x6bc0108307014a 0x14c2f78331065e)) (q (w 0x1c2c022810f0046 0x21645b81d30062 0x98448c8e010fed 0xf9c6018be70cf6) (w 0x3a040fc8553010a 0x17ac00c80811cba 0x724198831700a2 0x8c01f80530bde))) (q (q (w 0xc445b8045021e 0xcbc099403f8e16 0x1b040e440858146 0x17bc03083171296) (w 0x7e402983a711ca 0x25d403e825507ce 0xd400c81af0042 0x3a040f782050416)) (q (w 0x2140408e5d0046 0x1c2c08788b7008a 0x14e0ae803103a6 0x8601084bd00f9) (w 0x840d7833100f5 0x214029803f006e 0x8c08780450102 0x1c2c0e9803102ba))))))) (q (q (q (q (q (q (w 0x8141894021916e 0x1c2c0188331021e 0xae40628b308047 0x6bc01088b70612) (w 0x74c385810f010a 0x114011815d0062 0x552010c70b116e 0x5d406182e901a6)) (q (w 0xc4010815d0256 0xfe55188ae8047 0xc4010802314ee 0x8e24d89dc8043) (w 0x165417d866907ad 0x20dc56e88288063 0x62029c7570fea 0x168c00c407180e2))) (q (q (w 0x1f618d834080f7 0x412040c20d0031 0x62042c2970662 0x144449340a38cb2) (w 0x34e4448828814b 0x2e1a06fc1c30e19 0xbc41d940e9866e 0x1f4422487d281d7)) (q (w 0xc42082c7bf0e9a 0x112c52c411d8b2e 0x95c1e14133888a 0x70414480e8826b) (w 0x1f8469d87e881d3 0x4e6055855a826f 0x21fc2cf82db03d1 0x4e444285ff11ee)))) (q (q (q (w 0x3a09cc101063e 0x52e05580bd00e6 0x15820b1c20f12a5 0x18420c6c3f104ee) (w 0xc640c687af0b4e 0x258c32580930636 0x2854301887d093e 0xaec2788885160a)) (q (w 0x3a20f1c3f10202 0x4378801900a2 0x40415d84f1074e 0x79e07480188003) (w 0x3a20f4c5790da1 0x15720fcc0510156 0x1d520ffc4e309ca 0x12ac26442058382))) (q (q (w 0x12c2df420d87d2 0x83417185c90457 0x6e45a6893c8497 0x16fa13bc2e505c6) (w 0x194c46e820d012e 0x123c30b82770c92 0xc7c05782450a66 0x9ee1b08c0e84ef)) (q (w 0xa920c6c6d30319 0xe845e941a98352 0x360413088bd01c2 0xfc43c687e3027e) (w 0x192c03e818c84ff 0x125417b831c80fb 0x11543aa418d8222 0x1a7c12586488503))))) (q (q (q (q (w 0xf44a942898c96 0x171405589f4852f 0xc7c07984af0ab6 0x169c276809c8563) (w 0x27622284610982 0x254a15bc1270289 0x1446c080190faa 0xae609f8413049e)) (q (w 0x64030826101c1 0x35e424d85c485d3 0x213c3b18bc113ba 0x18412783f10f3a) (w 0x2e40a44307827e 0x64410c879c8173 0x1be037824e8613 0x170a188c4a3083d))) (q (q (w 0xc6608085891056 0x66a157c2af067d 0x1840f2419b815e 0x12dc343431d84c2) (w 0x126c2a7432d8816 0x99c17643339416 0x2aac66f829904ca 0x21f447b864b0b3e)) (q (w 0x21fc44283450bfe 0x5c214cc101063e 0xc043248aab011e 0x21f447b864b0b3e) (w 0x23e080831f0bfe 0x16ea0b8caaf0bfd 0x17140a342ed8f5e 0xa2c0dd81ae8603)))) (q (q (q (w 0x24f219ec2d505ae 0x3584070435b863e 0xc7c2fc4365921e 0x34c38c88451082) (w 0xbf44ca43818fc2 0x58c12a800d00a2 0x70410280ab1846 0x3426f88ca801b)) (q (w 0x8162ca8ab8801b 0x1ebc20482830131 0x13e404b851f08da 0x664068849f0616) (w 0x11a4001846700ba 0x4e474181d88007 0xfc443587eb063e 0x31cc04940998a72))) (q (q (w 0x2114420831f0272 0x7c2068c7e11052 0xd0a0ccc56104aa 0x75c57881d984ce) (w 0x1e342788199070a 0x6620ebc0930652 0x14412141998a22 0x254426f836302c6)) (q (w 0xba40eb81991196 0x19544b18919155a 0x132435586a50d42 0x1f7c3f787eb0942) (w 0x3a0a0ebc7e30f1a 0x21ac141c2310272 0x7e44f942e99066 0x71c3a241f9942a)))))) (q (q (q (q (q (w 0x1e840fc845f0006 0x10fc278813910ae 0x1e8403e40038202 0x98462b8b1510fa) (w 0xe27880030032 0x1094122805d0291 0xbf439a855a85fb 0x1e540e387370096)) (q (w 0x15f21c6c45f1056 0x4c11c8a6f06fa 0x8341c6801904c2 0x250446e888f0992) (w 0x24c325865310fa 0x1e544158837063e 0x33f40eb82e90006 0x2b6a001c0d10132))) (q (q (w 0x10434f845911e2 0x165400784c90156 0x40414384a1077e 0x75e16e83188133) (w 0x25840bc8099197d 0xe0018cc1040a 0x4e400c86a90909 0xfc404cc13f10d6)) (q (w 0x232a0bcc5390dce 0x136469c80190a22 0x7f43f487af038a 0x24c37c8aad0652) (w 0x195448787031232 0x1aac34f86a109aa 0x1844264865b0c3a 0x1fac25080090c1e)))) (q (q (q (w 0x4fc3f1878d0fde 0xc2a0e2c2bb09e2 0x2c143a2885708d2 0x2ac06283bf142a) (w 0xa0c43341fd8202 0x16740fe80730002 0x621f82bb09e2 0x4e609c86e11629)) (q (w 0x111409981f91d05 0x1e8400081e3001e 0x264080813910ae 0x2ac45754001838a) (w 0x197c283837b070a 0x13bc2c481448133 0x77c231844500ba 0x83425480990c1e))) (q (q (w 0x258c46e888f0992 0x194c32a887d1282 0xc7c049864b0ca2 0x1e5441588371066) (w 0x3440bc80010fbe 0x600184f10576 0xf6c16085e513f1 0x21ac09388b3110a)) (q (w 0x14e4373810107e2 0xb7c0ec40999572 0x684488876a81a3 0x2ab42b3851f0d7a) (w 0x17405c412781fe 0x4dc0a58b048173 0x246406880b9024e 0x195444e88f112c6))))) (q (q (q (q (w 0x1aac34f86a50d42 0x1fac3df84a10992 0x13c43f1878d0fde 0x3c03987d0824f) (w 0xc7c14384a111a6 0x7ec3eb87d30156 0xefa09bc101027e 0x3e209cc42b0582)) (q (w 0x16943828325041e 0x2b541ef40f989b2 0x6407c85d50312 0x180c22f82c70cfa) (w 0x4e40808885142a 0x100c1b1837e82f3 0x1d1423a845908b6 0x2ac0a580b110ce))) (q (q (w 0x170409c813f02f2 0x4dc09c886b0272 0x1332093c099024e 0x1b5a09bc4c9119e) (w 0xe1c1fc805d002e 0xafc2d0831906f6 0xc7c3248ce105ba 0xfe421284f8802f)) (q (w 0x194443e89630172 0x5e44780170c96 0x227432480b903ad 0xadc00b86ab0caa) (w 0x99409b84ab0952 0x20c429f86db04ce 0x1e54163801901f2 0x1f7c18f88331056)))) (q (q (q (w 0x1940244017887e 0xb0416288c903de 0x2d1436d80190e2e 0x52c418853f0ade) (w 0xc7c41987c7002e 0x49c41b8bc70fbe 0xe00080030132 0x34c422835f0f91)) (q (w 0x400187e11052 0xe055868a8003 0x168400bc37906ed 0xefa04bc09708b6) (w 0x2661f88a0b0006 0x5ac18f84a11b62 0x15da05ccca90202 0x21f447888851892))) (q (q (w 0x328c00080b881f3 0x227433340b98002 0x49e34f89410d56 0x83c2d7804908a5) (w 0x34745ed858d05d6 0x49c38780510ab2 0x1fac505869f055a 0x2ac101833c8273)) (q (w 0x52e1f081490742 0x33e07781d1019d 0xebc06787350679 0x1c3c2ac8d1d0366) (w 0x16ac0a5805100ae 0x22744a0813906b2 0x128450586ab0d3e 0x792067c7eb0fde)))))))) (q (q (q (q (q (q (q (w 0x4fc6c0813984c2 0x33c26b414b8fd6 0x1f9c373814b0032 0x9540d940cf827e) (w 0x21ac24283db08a2 0x52e080843b07e2 0x14dc1f1853d0775 0x180c1d089630cfa)) (q (w 0x5ae08088b30de2 0x119c44e83dd032d 0x2854582818908d2 0x2ac2018745110a) (w 0xcf435b88710636 0x12464c8c6b115a 0x14448085591a3a 0x4fc107827d02d6))) (q (q (w 0x5ae430886b0202 0xc7c250832311fd 0x1f20a5c14b02d6 0x21ac1f8826103ca) (w 0x21f424286291ac2 0x6462b80610c06 0xa1c40b414b8296 0x33c0a5816b801e)) (q (w 0x12b2067c0b90002 0x128428584c909e6 0x1fac37387e90fde 0x17b4091414b8fce) (w 0x19f4592412381e2 0x22140c486030806 0x5e4055809682f3 0x3e434f8bf908be)))) (q (q (q (w 0x1743d08857087e 0x2354378849d093e 0x219c2ea886b07e2 0x399c35d40f98202) (w 0x40409f88630bb2 0x3e418f84a10132 0x52c0b5814b0202 0x155a04cc001019e)) (q (w 0x246455585b904aa 0x282c35586a10caa 0x12453740cf863e 0x16bc288820f00ca) (w 0x13a207cc58d05d6 0x19f433983e306ce 0x52421686030752 0x156468e81ae8203))) (q (q (w 0x3e408080510297 0x148c41587ed0e2e 0x87c39b40f9863e 0x49c2bc8bf906ba) (w 0x3e405581430da2 0x406419882b0f2a 0x22744a082fd0afd 0x2fe439b86ab0d3e)) (q (w 0x1e54080845f08ea 0x40629188331056 0xd8c33f80170a95 0x3e4055845b112e) (w 0xc7c291882b105e 0x20dc06784a90956 0x2fe40018a14802f 0x20bc080801708be))))) (q (q (q (q (w 0x12a4255831f0a72 0x9f441b8833019e 0x643ef813f00ea 0x20bc29c8833063a) (w 0x192415185488007 0x258c32585b507f2 0x17fc301887d1232 0x5e18f8149024e)) (q (w 0xf0c35a852709f9 0x6dc55086df0da6 0x18642898367140a 0xc742c4848f09de) (w 0x3f436d826504ce 0x2bc1fc85a0819f 0x250400b81270da6 0xdbc150824308be))) (q (q (w 0x1cda00bc43f00ba 0x18e434f80c50496 0x1e540a28a9f10fa 0x25a07cc31f1056) (w 0x225c46e8bf908be 0x5c06780f90156 0x12a436d826704ca 0xc7c09b853f0956)) (q (w 0x1f7c15d843f106e 0x1e5441585391066 0x3640018831105e 0xe00080b90132) (w 0x347466582eb0679 0x22c400c80510ab2 0xa64055808f0536 0x21042c888450702)))) (q (q (q (w 0x1f8415d813f0a46 0x20a441c8001107a 0x99c5ae40178006 0x7d447b88ad0b3e) (w 0xd1404f85ff05b6 0xc7c15d888510fe 0x15dc048832c812f 0x225c458869700ba)) (q (w 0x129404b80ab011e 0xaec422831f11a6 0x20a421f88390f2e 0x34c442088211956) (w 0x20f40698017107e 0xe00080030fc2 0x5e0018001193d 0xc7c25083231d15))) (q (q (w 0x32f46ab8baf179e 0x2ea40018001002e 0xa92000c0010006 0x168c1d88c23152a) (w 0x1202001c1c10502 0x1aac1f084c90742 0x6413080e10d02 0x1e343f1821d0006)) (q (w 0x58c00c40038fd6 0xc0288d81002f 0x4373813f0fde 0x6641b1834e8007) (w 0x1b7a047c8cb085e 0x246130884301c2 0x1e343f1808f0032 0x142c24d8492812f)))))) (q (q (q (q (q (w 0xa5c28882810072 0x704465842f12a6 0x25c0288d810032 0xc3f484df0fde) (w 0x437387eb027e 0x9fc051400399fa 0xbc4139409789b2 0x8742bc8c8f122a)) (q (w 0x86a047c13f011e 0x1b45808c610b1a 0x32c01c8123062e 0xa5c3d6870f0db6) (w 0x14402b80e912a6 0x14fc09f81c1011e 0xae404b87e90fde 0x242047c7eb0dce))) (q (q (w 0x1fbc04780191b02 0xc15c80970fd2 0x1f8c3c687eb0dce 0x1d8a001c001027e) (w 0x2465e0808f8602 0x25e24d836107e5 0x2665e08d990249 0x148c09f8097031a)) (q (w 0x18400b40978a36 0x125a04bc09700a2 0x1b444d409f954a 0x28e24d83611416) (w 0x14742d481a91329 0x215c1b286de8173 0x1841308a6f0ac2 0x640e080b8819f)))) (q (q (q (w 0x144404b83f1019e 0x34e0328162812f 0x16bc43e85830779 0x143405582cf1876) (w 0xd842388373166a 0x303c070c5230936 0x54c03087410132 0x213c43580d30032)) (q (w 0x4fc21d83f107da 0x34c00640e98a46 0x7b41bc80e0801b 0x1843a08099181e) (w 0xec4006801902a6 0x148c09f884f10d6 0x34e028824e8133 0x7044a881630502))) (q (q (w 0x108433784ee81c3 0x13241bd83b70752 0x1aac11c83e1111e 0x33c27183650d02) (w 0x38400c806104c2 0x11ec04b80e90132 0x25e00085230006 0x23342498051052d)) (q (w 0x1d8c12a811106c2 0xc7c1588c230156 0x1e74427886b0eaa 0x116204cc1c10a36) (w 0xf8c22f86810c0e 0x38da070c3f10486 0x3840288953052e 0xd8c14080990146))))) (q (q (q (q (w 0x146c26f81c1085e 0x126c1b080908133 0x246427879d027e 0x4fc5e08d99011d) (w 0x143a047c84f0f3a 0x2b413b40e18502 0x2440c6808e815b 0x26400c80610a36)) (q (w 0x3a60008003012e 0x6407483f1019d 0xc00085110132 0x21f41444099812e) (w 0x2b412d82571876 0x21ac3a0831f131a 0xaec3ce884f1afa 0x8e2056c06109e2))) (q (q (w 0x138c1b286811616 0x2b41f88261019e 0x232c00c815300c2 0xc04b809909be) (w 0xac400c409799fa 0xc1c3ce884f10d6 0x104c00580a30ec6 0xd5c23883d68133)) (q (w 0x2644ee40ad86aa 0x34a04cc0ad0826 0x9b44a985790876 0xa2c0d784050cb2) (w 0x14742d481f1191e 0x34c1ba895081a7 0x246051809081a7 0x184047811105ed)))) (q (q (q (w 0xd9455d408f8032 0xfc413080cf09c6 0x231c192808f0147 0x34c00c80610122) (w 0xc04b8099001e 0x1114466408f8002 0xc7c61182551382 0x2514505409190d6)) (q (w 0x323a048c09107e2 0x88c088804f18c2 0x14414b895304a2 0x3c24d84bf0122) (w 0xbc406540918382 0x27742bc8c8f122a 0x232c4a883630122 0x146c1ab8355027e))) (q (q (w 0x83404e84c68123 0x95c1e186ab03be 0x35f418f898d04b6 0x1843ce884f10d6) (w 0xfc40998cd2813b 0x2c2204ec061013a 0x192c19f84c511f2 0x96c12b84d509a2)) (q (w 0xc7c2b8898d0d62 0x218c4358d7d0afa 0x126c030879d109e 0x6403080a3013a) (w 0x130c04783790122 0x26400784f10576 0xe0008003012e 0xd845058471024d))))))) (q (q (q (q (q (q (w 0xaba047c3f10936 0x1ebc39e858705c6 0xde4238857d01ae 0x1b6c3af849b031a) (w 0xc7c29f8dd11896 0x13745878caf10c2 0x1e6442380011952 0xc6d883f10b22)) (q (w 0x282c1db83a88123 0x1aac45a8bd10cee 0xd9444689410026 0x64030826100fa) (w 0x36c442387990122 0xc654847b0b22 0x246001881f0002 0x1d2407883930105))) (q (q (w 0x31420e83250e46 0x1adc342838f139e 0x8c58240838826 0x2ac5be40238826) (w 0x1c3c04180ef0046 0x104c10e805100ae 0x1fac3738597001e 0x48a041c13f0fce)) (q (w 0x93c21d84130d6e 0x25e04880010826 0x134c3ea82d104a5 0x273c25f817709b6) (w 0x104c3428495071e 0x14f406d409980a2 0x5dc21d872504d6 0x8a04ec0510296)))) (q (q (q (w 0x2ac088825f0c82 0x9e4077841316fa 0x26404e84db09a6 0x104c35b809700ae) (w 0x400180910106 0x9ac0248e38812f 0x3bc32240a3841e 0x15ec24a82790b06)) (q (w 0x169c0d640cb89ce 0x3f40a1842505b2 0x23dc6a740d380ba 0x2a7c2d385ff0f5e) (w 0x225a06bca15028a 0x35c0558445135a 0x12ac065840301a6 0x312c36d849b0952))) (q (q (w 0x28c26d885b0a7e 0x22440288817063e 0x165c1f888470f32 0x20c04b800f1742) (w 0x20e00080910006 0x2084209821d0fd5 0x1c8a04bc0610fce 0x10744a480a386c6)) (q (w 0xe3c4e783a10156 0x36e209813f0932 0x104c06d8111060d 0xfc45d04097812e) (w 0x25c00780611122 0x24400180830032 0x2e400640038002 0xbb42ae400d8382))))) (q (q (q (q (w 0x14442c285871562 0x137c48388cb0b6a 0x20e43cb800d107e 0x19444b1864d1232) (w 0x1f84422831f0126 0x9ea006c0031082 0x2ac3ac883f166a 0x98461d8d79116a)) (q (w 0x2234006801919b6 0xc7c049864b10fa 0x409f8841108a 0x34c467e80030fc2) (w 0xa746f9400d8006 0xfbc1f585490962 0x210c00c4083884e 0x20c4d3825503e2))) (q (q (w 0x24644b189a30b6a 0x192c32686510c7a 0x2114483831f0126 0x11ec261883f1082) (w 0x2e32041c8390fc2 0x9ac4ee84bf060a 0x2462098177118a 0xf0c16880650801)) (q (w 0x9a41328b7d0e32 0x16d436c870104aa 0x134c06585830936 0x24426d89070eca) (w 0x104c42088390576 0x1f84422831f0d0a 0x36c38a8cde80cb 0xc7c032801919b6)))) (q (q (q (w 0x20c3f0813f108a 0x20c41e88211082 0xe0008003001a 0x1f2006c4dd02cd) (w 0x9d2032c269055a 0x87422b805113aa 0x190c2aa408389be 0x3cc21c409184d6)) (q (w 0x282c3a685370d56 0x25e24d829107a6 0x1d34593853d04d5 0xeac04b84970222) (w 0x1f5c18f80830122 0x1f4c55c80650e1a 0x13c43df878b0082 0x12a4002406589be))) (q (q (w 0x24f42a38a0b070a 0x98437981270586 0xc7c21f8061019e 0x3741b0818c8107) (w 0x640328adf161e 0x1f5c3e98ab90106 0x43df878b0082 0x33f42ca800309e2)) (q (w 0x360018001001a 0xf5c4e780ef0045 0x2ac27f814f0b16 0x8e20988250e46) (w 0x2c46d540658e4e 0xd643978083939e 0x1b9c032845f08ea 0x592032c0870826)))))) (q (q (q (q (q (w 0x2c2c18531057a 0x13fc4ee814f0936 0x104c41287230156 0x13ea048c86b063e) (w 0xd643a089cf01de 0x21ac18f809108ea 0x1d12048c13f0826 0x117c23a83590106)) (q (w 0x2852041c4130046 0x1aac07786550c3e 0x117c1ac8bf9139e 0x2441f880830046) (w 0x173c72340838826 0xf5c38082bd139e 0x160c2c585b5055e 0x209439184ff029e))) (q (q (w 0x192048c31f0826 0x404387270106 0x16ba032c00d0006 0x1aac28886551cfa) (w 0x35c2228bf91406 0x25f4201857301a6 0x1b6c24d84a90956 0x1774082853f1896)) (q (w 0xc7c3c587cb09b2 0x22443df87d30fae 0x292a041cab9001e 0x280c2be851106f2) (w 0x35c05b8445096e 0x12ac065840301a6 0x312c36d849b0952 0x1f2c58785dd0a7e)))) (q (q (q (w 0x1f4c3eb831f0f16 0x345c00c805d0f7e 0x4fc55c800f1122 0xf0c0f78048812f) (w 0x2fe436d86ab04ca 0x20c2ee845f0a7e 0x2244028809709b2 0xc7c55c87cb001e)) (q (w 0x166c3df87d30fae 0xc0008065001e 0x21c5de4065801a 0x129c2b4801e8107) (w 0x37b429c401f952e 0x19ac3e940978996 0x2c620187d70942 0x116422d840d05e9))) (q (q (w 0x32e0108534816f 0x845de40cf814e 0x35e050886081a7 0x1c3c3f780a10fd5) (w 0x98c0e140a18fbe 0x98c02c8c8c81b7 0x1440ab40dd8706 0x3ce0dd801881d3)) (q (w 0x6207cc24d0031 0x70400c40fd8416 0x19e03380188203 0x62082c2490031) (w 0x9bc00c4123837a 0x4de10080188267 0x620a5c2350a2d 0x2f7c00c41638ec2))))) (q (q (q (q (w 0x59e5f7801882cb 0x620b5cc230031 0x325400c41779196 0x62611a8a4482f3) (w 0x620cbc8c50031 0x9f400c41999c2a 0x6a60d980188343 0x620d6c9350031)) (q (w 0x2d5c00c41b38a9a 0x6ee5798018836f 0x9c2044c0890031 0x10a400c41bd846a) (w 0x71611a84468383 0x620e8c2a50031 0xbcc00c413d827a 0x76611a84f683af))) (q (q (w 0x62026c04d0031 0x8d40e540bb8176 0x77e49980188397 0x62021c0430031) (w 0x4400c40f181e2 0x1e603c80188023 0x620f1c99b0031 0xcec00c4085810a)) (q (w 0x7d61a4801883e3 0x620fcce610031 0x3ac00c414d829a 0x1a6034801881d7) (w 0x620fdc3370031 0x2e400c41fd85ce 0x80614b80188173 0x62101c33d0031)))) (q (q (q (w 0x26400c409d813a 0x266010800e8033 0x2cfa102cc6b1601 0x298c00f420b948e) (w 0x1f84006876e803f 0x2a8c388420f8fb2 0x87e08489788437 0x1ca066c1870199)) (q (w 0x115a0ecc4d903b2 0x81c107422389fe 0x90e29e823a846b 0x9263ec80650fc1) (w 0x682126c2c71081 0x26c2ca824f89b2 0x9440ec853484a3 0x76615d809b0b2a))) (q (q (w 0x13641d88117013d 0x1e1c18f8434813f 0x94e0c9830884a3 0x8ee29f83290475) (w 0x92615d82491aad 0x1f7c3a7810d02d1 0x312c1ce849b095e 0x1b7c32a850884bf)) (q (w 0x1cbc1348a8105c2 0x1b4551821f0e1e 0x1f84124876f04be 0x1fbc29f87d90b2a) (w 0x3c0ec87e90fd6 0x92615d8d570b36 0x1641fa852507c1 0x92212fccb91502))))))))) (q (q (q (q (q (q (q (q (w 0x4340fc42498196 0x98e1b8884483f3 0x11d407783990e61 0x2c011816908be) (w 0x82a011c2bb0e4e 0x8c3fa82a70942 0x242c3b88d2b0356 0x165415d809b009a)) (q (w 0x20140ec87ff0492 0x84485420b8fee 0x82e15d820b04cb 0x6ac01182310fe9) (w 0x242c09f8d2b17aa 0x20143fb820b0136 0xaec2ca824903b2 0x2b4410d81aa8047))) (q (q (w 0x8c3b88d2b027f 0x7643ff88010492 0x99410587f7100a 0x1943c340238576) (w 0x26c03280228417 0x117c6dc89e48437 0x234426780910742 0x312c24d894b0e4e)) (q (w 0xc7c10d8c930a86 0x8c2ca81d90416 0x3c124804d0136 0x1e0a105c2bb0b36) (w 0x26c026820b00ca 0x18c2105c0230492 0xd6439c89cf01de 0x1c9c209809108ea)))) (q (q (q (w 0x13400e87790002 0x241c4228939001e 0x9242ca82bb0416 0x33a200ec02303b2) (w 0xe14210821902fe 0x2fe45058541111a 0x1b7c53c8a0700fa 0x215c6d7861b0d56)) (q (w 0x76412488670f42 0x8c130809b09e2 0x28c2a5404d803a 0x2c541c284a91ad6) (w 0x2fe4505820d05f6 0x19453c8c9307e2 0x212c4a0896311ba 0x230432586510ca6))) (q (q (w 0x166c007804d1556 0x8c124859504c2 0x13604d81d9003a 0xc427f858b029d) (w 0x1c9c209863b0e46 0x2a8c3b182ab1066 0x3c032878305f6 0x35f446089a10b36)) (q (w 0x26c026886b10c6 0x8c12485950576 0x20fa018c1d9003a 0x74018884104c6) (w 0x32c011824903b2 0x1c942ea8a82803b 0x97c39240238f0e 0x1a3c38b403190ce))))) (q (q (q (q (w 0x4d4355404d9062 0x26e14f823a8123 0x1f043b6800d0f91 0xa546ca400d803a) (w 0x2e445f40a3801a 0x1444a083e306c6 0x40404980170c96 0xfc418f85910efe)) (q (w 0xc3c187790f0e 0x5e051800d041e 0x1f2400080650105 0x600e87c10eda) (w 0x1adc10e80570139 0x20042cb800f0826 0xa543fe87f70ee2 0x2df202bc0170002))) (q (q (w 0x282c055869f1cd2 0x1d43fa84a1077e 0x1fdc4028d2b00ae 0x1f6414a88010ee2) (w 0x94202bc0170002 0x1aac0cb80f10caa 0x2ee420983330d6e 0x19661587830ede)) (q (w 0xd2c58a82550351 0x1e1c1f880650eee 0xc3b787830ef2 0x5e02b80170002) (w 0x35e202bc08f181d 0x15c0038e210cda 0x217c3fb87711002 0x2f5440282310fea)))) (q (q (q (w 0x8d43b887f71a56 0x12bc6084057802e 0x1ddc46e8a0b0936 0x1e1c5558b150ca6) (w 0x1e0c3bc83f104c2 0x8d400680570006 0x104c10e4057802e 0x201411887f500cb)) (q (w 0x34ac5ea8891001e 0x1f6440087710fee 0xcca03ac057002e 0x2c54329877711ba) (w 0x9843c38bb91556 0x1e0c3bc8c2b07e2 0x403a80030ede 0x365200bc01700ae))) (q (q (w 0x62c3fa40578276 0xc840b84075854e 0x9142e481490b0e 0x12c093820c8107) (w 0xb0c501408f88be 0x1cc4041808e8127 0x964049845f038e 0x201429f88a304ba)) (q (w 0x22442c8885f0ffa 0x1ffc695805717aa 0x1fe440087710fee 0x5c107800d0f1e) (w 0x16446f5877e80af 0x150c18f86db04aa 0x1de41f8820f0f0e 0x5c02b80030f06)))))) (q (q (q (q (q (w 0x15bc3c34083801a 0x1de43c08083011f 0x83c02b80030f06 0x62006c017001a) (w 0x1fdc209821d0222 0x19c200cc0030276 0x1fd4250850b09ea 0x6ac2cb800f0032)) (q (w 0x34ac09d87fd100a 0x1f6440087f70ffe 0x3400080170006 0x24fc31b8bb88033) (w 0x126c4a582550b1e 0x2d1462586db0e12 0xfc43c38543063e 0x1dc43c187790f02))) (q (q (w 0x400b80190ede 0x1940074019801a 0x34ac5ea889100ea 0xc40087f70ffe) (w 0x640068001002e 0x1de404787808003 0x43b787710f06 0x3dc000c0170032)) (q (w 0x13740d04003803a 0x340808754801b 0x33f40018001018e 0x31c08b81de801b) (w 0x406388a1002f 0x16b422c40198006 0x4040bc817701c2 0xc00080c70032)))) (q (q (q (w 0x3667e800d09be 0x65200cc8750b79 0x2bec0d887110936 0x22e43aa806300a2) (w 0x2dd202bc0c7022e 0x243c3aa8cf31a5a 0x282c3a886ab1546 0x1963ec84a1003e)) (q (w 0x1fd402b813f0ffd 0x1f64695880500ca 0xc00080c7001a 0x2bec21d8d4a80af) (w 0x19608b88b900c6 0x10841e085b10965 0x13242af85df023e 0x35fc0c7893d0996))) (q (q (w 0x1d5403181b10876 0x54c0ff815508f6 0x1aac0328a790a22 0x22e4028817b0dbe) (w 0x98400080c7022e 0x196006800300ae 0x337a03ac17b0d11 0x20e4b4806d0dde)) (q (w 0xd8c45c805100e9 0x614186843b0212 0x15c13080650106 0x4001800d018e) (w 0x33cc0bd405799fa 0x196063805100c6 0x21aa047c0571b61 0x1440318cf306b6))))) (q (q (q (q (w 0x1fac40081171172 0x225c2e6807e813b 0x22ac45380ef005a 0x268403181851172) (w 0xb6063880104aa 0x28e21d839100e9 0x17c34b846913b1 0x3bc49e88971586)) (q (w 0x22e44558763114e 0xb40518063030a 0x84c0a9874114da 0x274419830d06c6) (w 0x1d540d8808f166a 0x213c3ce800d018e 0x15c00087eb1002 0x1d52016ccfd0006))) (q (q (w 0x211418f893d0362 0x1f8408b88b900a2 0x743e480c70fee 0x1c6402c807480af) (w 0x17e42082610876 0x20a43ac801f1089 0xc341b1805e803f 0x31c02b801f030a)) (q (w 0x400e87c90fc2 0xb442087f704c2 0x1e2006ccfd001a 0x7e00e87c1018e) (w 0x400e80170f81 0x1a7c4788792802f 0x35cc5be8a0b0806 0x7c3a880170fea)))) (q (q (q (w 0x4ec3ec8001018e 0x1ff4410801d0f82 0x5e00e87c10276 0x66200fc41316f9) (w 0x31c5be840314c2 0x282c016c69f11e2 0x15e3f787df0942 0x25a429b80490509)) (q (w 0x1e401d8039029a 0xe6063895d0332 0x3bc4b48a8d112d 0x31c0cc8079034e) (w 0x31c00b801f00ae 0xee000800d0006 0xec02bc95d03cd 0xee0008003018e))) (q (q (w 0x1c7410180670339 0x2c54215826905b6 0x1f9c1f88069105e 0x3c00b8597102e) (w 0x4006803b0006 0x373c0fc871c80bf 0x14fc1f88b27168a 0x165c6e388170fce)) (q (w 0x401d800f002e 0x1284625406980be 0x205c06c87e7063e 0x17c03485971b8e) (w 0x17e01d800f002e 0x2d146e78aa30e39 0x62034c53f164e 0x1a41a08dc704aa))))))) (q (q (q (q (q (q (w 0x257436786ab0caa 0x1f9c39e831f07e2 0x17c0608597102e 0xec00780170002) (w 0x4044a140178006 0x53c4df807a8033 0x15e42ba84050086 0x4dc64c84410516)) (q (w 0x2c044ae816b01ce 0xc00b810100ae 0xe00680010076 0x21c1308b2f0f8d) (w 0x743e087bf1572 0xee063801e802f 0x57c03682150ce9 0x3743888aa30ea2))) (q (q (w 0x1aac350890f0b9e 0x1fd440284a11416 0x43ec87fd0076 0x10e0068003002e) (w 0x79435580d7105d 0x10ec294805902f6 0x98401d8083030a 0x400b80c70086)) (q (w 0x3a021c003001a 0x152a02fc0430792 0x2fe452884630886 0x1bcc329854711ba) (w 0x1f418f8aab1282 0x1e64423856f162a 0xfc42cb88170fce 0x10c007805f04c2)))) (q (q (q (w 0x31c31d40438006 0x33cc6968e4c80bf 0x1fd4034c2a91546 0x31c03987ff00be) (w 0x743ec87c11a56 0x3400b8002811f 0x28458a804c802f 0x1a0435586df0bc6)) (q (w 0x614294805902f6 0x17c03983f10106 0x23c1308017018e 0x3402180030002) (w 0x136031815a802f 0x130c3ff813f1009 0x10c001800d0002 0x34ac00e87c10fb2))) (q (q (w 0x1a603487d88107 0x23c455184890ea1 0x282c5fe869f0e22 0x201411384a10742) (w 0x1ffc26c8a1d10aa 0x10c001800d00d2 0x743e08d2b0fb2 0x20c3fa40698002)) (q (w 0x27c3e3406980d2 0x1f5c2b78b150fa2 0x400e87bf1572 0x1a41308043001a) (w 0x345469940838006 0x136426187df0942 0x3864397408f8fde 0x1b436787df021a))))) (q (q (q (q (w 0x34cc37988dd0942 0x1fa4421853f0dba 0x23e1f887ef011e 0x2504487825300f9) (w 0x1bd203ec2610d02 0xf7c1b18443014a 0x287442a82270742 0x56a04ec3f109b2)) (q (w 0x110c03a8051022e 0x20c00083f104c2 0xc00b800f00d2 0x2aac6d78218813f) (w 0xb5c32a890f0362 0x105c5fc82db0d56 0x274130809f0143 0x13c4000808f00fa))) (q (q (w 0x5c00780690106 0x27e00680030086 0x28e6cd856f163d 0x2aac0188aa300d9) (w 0x1954487896319be 0x28c5fc86ab0d4a 0x1f404e82610182 0x20c2788001011e)) (q (w 0x10c00b800f00d2 0x14a2018c00d0006 0x14402c8159030e 0x98422180a300ea) (w 0x23c03e809d07e2 0x1a404184f10002 0xc0218017001e 0x284018809f001a)))) (q (q (q (w 0x23c03e809d0062 0x3c03482610106 0xc02184f1002e 0x5f2001c00d0002) (w 0x12843b182d505b6 0x68403c85790ae6 0x31c00f8b7d1066 0x5e5d0886b063e)) (q (w 0x5c00c80c700ad 0x1f4c3f58801001a 0x5e000801d0006 0x66250802d0991) (w 0x1d8c0778e650911 0x10ec03381851172 0xe9c435831f0032 0x2e84063801f1066))) (q (q (w 0x1f4c00087eb1002 0x5c431800d003a 0x318422040198006 0x4dc1b4804f1066) (w 0x39c10081e304aa 0x21ac580895d02d6 0x15c07580c710da 0x200400b80190202)) (q (w 0xc3e980010fd6 0xe447264017803a 0x1d8c0c2843b19e6 0x218c6be83a70622) (w 0x31c02f80731066 0x1fac400801d0fa6 0x10ec6798b148033 0x5c00187eb1002)))))) (q (q (q (q (q (w 0x2df434b8ada805b 0x6143b180fb112e 0x31c41984a1005a 0x1f4c000886b063e) (w 0xc40087eb003a 0x1f4c00680c7003e 0x7e000801d0006 0x2e82016c1170099)) (q (w 0x2aea00fc003003e 0x10ec679839102f6 0x3c00e87d31002 0xc00b801f0032) (w 0x2018c001001a 0x56a016c031005a 0x1364021c0631326 0xe9c1888346809b))) (q (q (w 0x20cc02688631afa 0x20040068031005a 0x5c00080030fd6 0x40c4a1402d803e) (w 0x2f0a018c4d90986 0x1d8c4358add0122 0x1fac400884f1156 0xc46be80c110da)) (q (w 0x400f8019005a 0xc006801d0fa6 0x24bc65c404d802e 0x13e21d87210d9e) (w 0x35f40278aa30099 0xb406087410062 0x5c00f8019001e 0x7400187d31002)))) (q (q (q (w 0x20f2001c00d0002 0x113a00bc0031042 0x32ac51d8759030a 0x211401c883f120e) (w 0x5c01d88411052 0x1f2400087f70fc2 0x5e006801d0006 0x3bc17f827906d9)) (q (w 0x37438c80631172 0x2aac325888d0c7a 0x43f08845063e 0x98441e801d0f92) (w 0xc3fb8841002e 0x20f42cb800f018e 0x7400187c90002 0x2aac4bd852a802f))) (q (q (w 0x9540f78845120e 0x5ac41f84cf01ce 0x31c4a18b0112ba 0x1fdc3f0810100ae) (w 0x7400187c90002 0x113200cc017001a 0x72c0c287590796 0x17c039883f03ee)) (q (w 0x7e4208261018e 0x1892016c31f1089 0x7dc016819f1aa2 0x1f243cb84c3107e) (w 0x10c0e2403989e2 0x6c461689228077 0x2aac325888d0076 0xee13084d9108a))))) (q (q (q (q (w 0x984555897b03a9 0x20a401d883f108a 0x1f243f0800d0072 0x98400b8001003a) (w 0xc3fb88410032 0x18f471582d28073 0x189432582db0362 0x7dc1308cdf033e)) (q (w 0xe4018883f005a 0x5c2788019003e 0x1f843cb87f71082 0x400680030f92) (w 0x164c04c4001803a 0x262006c0010007 0x660008017823a 0x210200fc8b70001))) (q (q (w 0x74462d402d82c2 0x2c040fe8133040a 0x840808deb0882 0x74c178801f0032) (w 0xe600e8001014e 0x11dc05f84b90bdd 0x264c0238209075e 0x21540d782270062)) (q (w 0x250c26184d9037e 0x34178802102ba 0x7c00c81d30e16 0xc600e8001014e) (w 0x38c1b0851b029d 0xc7c70585ef096a 0xc0c55b80ef062e 0x15d431a86c90b9e)))) (q (q (q (w 0x1c2c0e484cf0af2 0x81c72e81f703a6 0xb4c0228b0104f2 0xe4178802105ae) (w 0x7240188e5d0a7e 0xb400c870b001a 0x7405381d3003e 0x160c569400d8002)) (q (w 0x146c23c849b0b5e 0xe8408881ed092e 0x24640ea852d1d02 0x6c469b86270d86) (w 0x39740fb853f001a 0xe417882070062 0xb400c870b0392 0x400e80a703a6))) (q (q (w 0x31640198a40801b 0x64551812a8033 0x42470c401982ba 0x29c00c8175115e) (w 0x6000800d003a 0x207a006c20d0455 0xbe400040198042 0x7e1a88000803b)) (q (w 0x2016c28d0001 0x8440004031865e 0xee08d80008073 0x2021c1130001) (w 0x45400040458232 0x1360878000808f 0x2027c10b0001 0xc4c0004057861e)))))))) (q (q (q (q (q (w 0x17e18a800080b3 0x2033c01d020d 0x3f40004069851e 0x1d6198800080db) (w 0x203cc6910001 0x2bf4000407d9256 0x23e0a580008107 0x2048ca2d0001)) (q (w 0x58c000409d8eb6 0x28600e856a813f 0x2051cc050001 0x2fb400040a5929e) (w 0x32e1e880008173 0x206bcc7d0001 0x1eec00040d98f4e 0x38600e8d0c81bb))) (q (q (w 0x2071c38b0001 0x38cc00040e78a42 0x3c60d6800081d7 0x207dc9130001) (w 0x6dc00040fd8526 0x6e00d80008207 0x2083c1bb0001 0xb24000410982da)) (q (w 0x4361fd80008217 0x2044c0890001 0x74004407180e2 0x7620380008013) (w 0x2087c7850001 0x8b400041118382 0x9601280008227 0x208ac1dd0001)))) (q (q (q (w 0x1ac00041179262 0x4664f0800080d7 0x208dc1d70001 0x248400040bb8176) (w 0x47e1668000823b 0x2099c2cb0001 0x2f74000413596a2 0x4600880008277)) (q (w 0x204ac0950001 0x3540004085810a 0x4fe0f8800081ab 0x2040c0810001) (w 0xd34000414b83ea 0x3960728000829b 0x2059c0b30001 0x126c34d400180b6))) (q (q (w 0xe4c076405b8742 0x1d40968723035e 0x25340a88359064a 0xe3c0b489cf0192) (w 0x124401d841300b2 0x327c00f84db0e86 0x44a076cbbd00da 0x2182079c2ef01e6)) (q (w 0xec02c831718ee 0x7c2c88caf0ebe 0x1b407981090112 0x44200fcd3101da) (w 0x5c076801f00d2 0x28610b80a0803f 0x52407780510101 0x7a408340ed828a))))) (q (q (q (q (w 0x44605580ef0286 0x4440a38051027d 0x1324355889d01da 0x2f3c65e83f10942) (w 0x327c0d08baf177a 0x3fc05040ed803e 0x300c4fc852d00ba 0x1a7c4a088f10e06)) (q (w 0xe9c25084c91896 0x2f3c65e83f10a7e 0x2f2c0768baf1cb6 0x1765d480d3003e) (w 0x4140d782eb0225 0x120a050c0f3026e 0x1a7c37c88f10ada 0x12846258a0b0672))) (q (q (w 0x20bc43087fd074e 0x7c0448591195e 0x34c402e84dd0342 0x14402440198032) (w 0x1fd40a383410093 0x195444e892d0eee 0x25a450586ab0d42 0x2cc00380ef062e)) (q (w 0x21d408380d901aa 0x3a2a069c08900d2 0x3bc18b89691c9e 0x1b407d80d901aa) (w 0x34c26d80790806 0x17400c8089003e 0xd040248b7081a7 0xc5c496864d0bfe)))) (w 0x354059800701de 0x1a443a810701b2 0x498112 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429339760),(1,942113),(2,31738066279019207557824551),(3,1277980),(4,711637466708893728),(5,8523391177982414659698),(6,123323420671525002856890393),(7,1753174),(8,14429708334),(9,124836680528061379620634655),(11,15436333089),(12,126454441336878),(13,15772041375),(14,100616723824797),(15,126458535329838),(16,1761313),(17,579421830672546679756461178906),(18,12282388631),(19,118208238706841),(22,12148170866),(24,12685058205),(28,1925291),(29,1794203),(31,87421711745057),(32,119309226369078),(33,14698127515),(34,14698143899),(35,1302683),(36,581887131026643610596414849055),(37,15052993577442018426905),(38,1286299),(39,10671595675),(41,981870486714253360),(42,3579060207450853728281),(43,12617924778),(44,12617859226),(45,120407060095051),(46,126456052301870),(47,11946770586),(50,1072121060536168086318673682464),(51,1270064574820999186),(52,12282388594),(53,1269853),(54,1400878),(55,542252195171911281187515260942),(56,129203958825006),(57,1058472920454709362),(58,12684992669),(59,15906717885),(60,124258908299378),(61,127006881947694),(62,1540274),(64,129202952192046),(65,15772385499),(66,8375578500523533156398),(67,986406528108871734),(68,12281839662),(69,100066229706806),(71,8486331036854419079215),(72,14698561738),(73,18777536193268218797529584248146886687),(74,87420771901504),(75,12987489681336278122528),(76,704545),(77,61147023387113378019977310188389924898),(78,15168086130),(79,100065893834798),(80,100616790728750),(81,120409141100703),(82,95118091730990),(83,12214255649),(84,65289816399338940839149704),(86,1040451924875878514),(88,63777552036413714500681754),(89,12281938034),(90,963870386419859479),(91,8523382169133892862102),(92,12416622762),(93,1302574),(95,129207784415402),(101,824252201572737178),(102,7896026207201227104401),(103,1490977),(104,11806425149669825126432),(105,1035914782223745056),(106,100616723734642),(107,15772377298),(109,309519165923789312967598931985),(110,101167352037490),(111,30242857880608927872891971993631850528),(112,91284894117780385517895718),(113,14094344306),(114,1925346),(115,95117487751214),(116,87971601793039),(117,14765744333),(120,10671538222),(121,12282306606),(122,96719895442921293625950238),(123,12215115830),(124,96768433111086),(125,100616723710066),(126,846776797584769139),(128,127005875298350),(129,129205233991726),(131,129204562903086),(132,986388935117963421),(133,120960977551519),(134,12684951709),(135,15772123295),(137,12349530278),(138,100615649935474),(139,12617965682),(140,120409141166239),(141,134705946468398),(142,15637864614),(143,1017933376915955826),(144,14508844018487257410486286),(145,127004935774254),(146,3205006988523055038949579540348942),(147,106695673542748769691623438),(148,309519165923789312968807014432),(149,10470228001),(151,1022629754909434637268208181262),(152,85770296361021),(153,118209782210624),(154,12148097178),(155,11611234350),(156,4169428075404805398542),(157,120408470012063),(158,1040455770146414638),(160,10551785333982039891993),(165,6442950702),(166,15772475506),(168,986404880721215644),(169,1044953323332116595),(178,96768433020974),(179,101716235460654),(180,990912328974418034),(183,69823436044559212833063027),(185,12987489691780497276944),(186,10470162465),(187,1044962122311065646),(192,126453501706273),(196,8486331036855090610223),(198,990912328974794909),(205,1823976542863302679),(208,15772434478),(215,12081004712),(217,127008760995886),(220,10847144912192706764806),(222,12148154415),(225,309519165923789312967666040849),(230,1585384726780051548),(233,10604445729),(240,70730646931614497103020064),(242,4169428075403664547854),(245,4612167953619590832145),(253,833264898251276334),(262,1585335794821341216),(268,11142342363015744405542),(270,66196436765371991681392654),(271,118208171581593),(272,97318390079534),(273,8597223194671640666322),(281,411078048925822023393198867443441444667426),(284,1504246260704862239),(289,7464513551878353782900970876141602),(290,1841990941372784663),(291,96718677764131256539545629),(293,479138343840596636246881671159805177495577),(294,3542067626367737135135),(295,129208119345198),(303,911224825362320089968539983889),(336,12323479003404062736398),(343,37783211994006760236449824),(345,9002857884217955819673),(346,11843219540481889509390),(355,4169256924873861890079),(388,1360122824748253219),(402,14228750536),(409,871580820129452313877412585504),(425,37783101309056862373797917),(428,14564384972),(430,100617260572822),(434,1072086299564922611997035716622),(437,31133049948863736691679246),(452,121510599155912),(461,1049459124130234482),(465,972895731307823218),(484,15435751488),(508,111234162421339913628229664),(511,1712272),(520,120410819158130),(521,120410953375858),(523,34155733468816078933450784),(534,34155733405747540530479118),(536,8296297847301297351307029624668192),(537,1441204661343617056),(541,1179729),(567,968391028141899890),(569,264949393471234821048244518918),(584,124259512524914),(605,14832844956),(620,129208120270962),(621,15705358563),(622,15436898419),(623,15705333875),(624,569507429509234136301787545647),(650,34155991687204313848209440),(666,1753143),(673,1053929182612791326),(679,1058466873409724530),(681,15906717868),(689,119861331779699),(691,14942272545964605792262),(698,134705409581170),(700,124808731189362),(709,16443416690),(710,16443154546),(711,9731956782),(734,96768432914478),(735,123323420671525002857349152),(736,14362787964),(740,15089887040847405711394),(744,37783101309053563839332412),(750,128657223237738),(756,70125667499463421895819379),(760,70730203939519856489267226),(761,3318043),(776,1837531326975754294),(777,11806479192865420779552),(778,3186983),(786,19647258394225192691089440),(788,3481903),(790,34155991687194967395319822),(791,134155989614649),(793,1062978720179241074),(797,986406526565662834),(810,3547457),(828,986406529451376754),(830,3481935),(834,126458267345010),(845,120960977551517),(846,86871082672158),(849,34155991763780352531103776),(852,86868935172111),(859,115461003321458),(871,12986944724889504055321),(872,64987511112390551940628494),(877,34156139261156903793066016),(885,14362239088),(889,34156139337718097458356256),(892,13356005721448725102683),(894,118209782366361),(897,3383659),(898,124259244089458),(901,10604478497),(913,986407080079966322),(973,37783212016547850265255962),(984,10551929453568162258958),(1033,70728875764939349811445791),(1036,11812429870),(1037,14020088509750865256508),(1039,15436791923),(1057,111225787599529898595065903),(1076,13577312604387119996975),(1078,117657945636953),(1081,309519165923766780675810918429),(1086,3383583),(1088,93469629595694),(1094,3383599),(1095,12986944725439260139551),(1100,995413728706117746),(1102,3547423),(1106,11806425149669892284448),(1108,14206428078128464511811598),(1111,10201727009),(1116,968374535870169230),(1126,19647258394216945615552526),(1133,2974049),(1134,3514721),(1137,309514329667031956752364208157),(1146,1585350638228439128),(1153,1035913683047817277),(1154,34154552733070276633559054),(1155,15704367200),(1157,14362787904),(1158,117659959279646),(1159,3547439),(1164,3416445),(1174,1032495794575179479080858001434),(1180,12214599767),(1182,19647258394225192422604814),(1184,3383631),(1189,119857371389982),(1197,19647110820264355939139598),(1198,10671480878),(1199,14508844000472858901004302),(1201,3481969),(1204,14631010397),(1215,309519165923766780676683456544),(1230,819738702581866553),(1235,13577366650333239574576),(1244,87971601793169),(1247,14564376775),(1249,3023201),(1251,123617277192009961460531234),(1255,120410617782426),(1262,14765744338),(1263,11806479192865420607517),(1277,29319845736440270149648410),(1283,13577312604388260847663),(1285,1585329197751697440),(1332,100953275899622720009322576),(1340,1657386792259428400),(1350,1932106369059225632),(1361,10671595665),(1372,100062068351030),(1391,127008761372873),(1430,1585386372356243488),(1434,127008023060630),(1437,100066162270238),(1443,117269494144196338226946082),(1446,122105197422654854925770786),(1452,119861331804371),(1455,12987070839973862924320),(1468,103915862761628),(1478,15906611372),(1481,11031603344631304355874),(1482,96718234826095207838384153),(1491,15436529728),(1492,15436529760),(1497,34154552733070276230897686),(1502,15436791990),(1507,119861130215514),(1508,126454440845342),(1509,126456052301854),(1511,15436529788),(1512,1504264404458881038),(1514,86865713946639),(1523,37783101309053013345042446),(1530,119857237205085),(1532,1585329197751664672),(1535,11843372707403870724128),(1537,1504261105521393678),(1547,126454441336862),(1550,981871586695684126),(1552,1585386373430124576),(1557,1058472916629209118),(1565,1288055334098952214),(1573,37783101309056312685330464),(1580,824246703410593945),(1589,124806650757288),(1612,124806986391724),(1615,15436529779),(1623,128658296430698),(1625,819754099772031091),(1629,126456052252696),(1630,126458468417626),(1637,98967590600800),(1641,34155733486820580227538966),(1645,86867861430287),(1647,11806425149670160719904),(1652,197919140020263),(1654,1771099121151472033814),(1657,9664077871),(1662,1753203),(1668,12214730839),(1671,100065759387672),(1675,819741997224288271),(1685,6510223424),(1689,34156139337732941200875552),(1698,981870488190181403),(1699,34155733486830477442932768),(1702,37782879876034095910985742),(1708,11806618804453869215776),(1711,2103176548773827706911),(1712,166029410197518),(1717,1053962166686457949),(1719,15435563063),(1738,15435980864),(1740,85769423954013),(1752,15435980912),(1755,86867928817694),(1766,114856586921469712085499964),(1775,118209782218911),(1795,13614206068893428342816),(1807,15436669065),(1808,85768417288256),(1818,13577312604388730609711),(1831,126039150752886889338339354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x52c07d806b0ba1 0x332c0598403026e 0x136c41f809d00f2 0x1de441487f70092) (w 0x224079801f01a6 0x212024c05d0032 0x84385811f009a 0x17407980190092)) (q (w 0x25740404019803e 0xfe01f812a803f 0x12600c80111779 0x1b409d802501e1) (w 0x136c40f811e80bb 0x12402e8011003e 0x4600c80470032 0x16f444081db035d))) (q (q (w 0x1fd200cc135014a 0x1ffc402871103d6 0x1260198070803f 0x1f443eb8c4b0f91) (w 0x15943cd405d8fa6 0x1ddc0e1870880e3 0x1e1c34e87790f02 0x14407340798f06)) (q (w 0x1f1c3a688131a9a 0x2cec65987d10fae 0x8a40b240818b2a 0x68407e804918d6) (w 0x202024c06d013e 0x12426f813d009a 0x1b404f803b0022 0x16bc05882228093)))) (q (q (q (w 0x1043e387c9001e 0x46c05c85950b26 0xd4a040c0ef0342 0x1f1c3a684a700e2) (w 0x2cec3e987d10fae 0x12402680810b2a 0x4404f80ef0076 0x2f1a024c00300da)) (q (w 0xf62038c5c10012 0x16bc4df83591132 0x1ec28e81670aea 0x1d408685530366) (w 0xffc015803700b2 0x4400c805f0b1e 0xc942bc8ade80eb 0xd6400883a308ae))) (q (q (w 0xdcc382832480f7 0x22641ec807b0a0a 0x166c02e407b8022 0x3c24b849b00bb) (w 0x2044b4805c8103 0x8bc07c807b001e 0xffc03a833516f2 0x93c2c780370056)) (q (w 0x6402c831700be 0x66024801100da 0x6bc01981231101 0x238c00f405d8022) (w 0x1ac03c85f10046 0x954110843b0076 0x1c02e816501de 0x64008824f009a))))) (q (q (q (q (w 0x66067804900da 0x4d200fc071001d 0x10ca011c01900da 0x117c326805313f6) (w 0xc5c28085af1c9e 0x1ac05c888104aa 0xec019881900fa 0x274008804d00da)) (q (w 0x3bc201858d005a 0x93c00c802301c6 0xaca011c0110092 0x8c38581d30062) (w 0x12400c802d0b1a 0x40c0658b788033 0x4740bb4023820e 0x3cc07c802309be))) (q (q (w 0xbac0fd80a101f6 0x6400881010226 0x44c17581fb0066 0x2ec00880190202) (w 0x85c5c980e08023 0x984068821919be 0x64c184878e8033 0x1444446812e8047)) (q (w 0x98445285150c96 0xec401c8536805b 0xce23982408063 0xe8424d869b0e99) (w 0x1a045e88a0b095e 0x126c07540498d56 0x3c05b81270992 0x227461d80ab0b26)))) (q (q (q (w 0x440208ab90092 0xcac36d404d8fa6 0x1343e4405384c2 0x2ae40938b5e809b) (w 0x1f1c2c9800f0f92 0x1f5c02087d3009a 0x1db464f80111a2e 0x8bc5c640418b2a)) (q (w 0xec01c803100b2 0x158c36840318106 0x12840938cd30156 0x18440287f516be) (w 0x25a4546404d87e2 0xe411f801d0c56 0xb6c08981b1037e 0xfc40268261005a))) (q (q (w 0x44a026c01100c2 0x91a02ec2ef037e 0x336c41487f7056a 0xc4008804d108a) (w 0xe402e801d000e 0x351409240078082 0x25a400386a91002 0x148c0088039003a)) (q (w 0x33f4020805d0062 0x1ddc5ff80f4800f 0x1e1c01c8031003a 0x1e0c020801100ba) (w 0x392003c0070ef2 0x422003c00709ba 0x38843fa869b007a 0x49c5058b5f0936)))))) (q (q (q (q (q (w 0x34ac29f809308be 0x20143c787ff0fee 0x7621f806109e2 0x144446e8c210bd1) (w 0x257c316862b0156 0xb6c08981b1047e 0x98403083f1005a 0x24f404d8904805b)) (q (w 0x271c157403184c2 0x44c2c286bf05b6 0x6c40028ce9039e 0x38d41f783eb0062) (w 0x21141b286df10d2 0x1e5c41c8907107e 0xaec00e8261005a 0x33f4030805d09e2))) (q (q (w 0x161425485b2803b 0xfe401883f7000a 0x1b7c3808a7910d2 0x102002c3650d56) (w 0x760038011003a 0x218441e853f0009 0x32bc2c88799108e 0x365413082bb00c2)) (q (w 0x1c0088041003a 0x117c0b78740800b 0x210442785bf0096 0x126c0c68d98803b) (w 0x742e485870b6e 0x21f40a480ab166a 0x1e74427833f0c96 0x44400825b04ae)))) (q (q (q (w 0x2104355820d0e02 0x3143a0402d90d6 0x213c2df804b003a 0x20ca00ec841041a) (w 0x172401685871036 0x1aac380801d138e 0x2104435879d109e 0x44400825b04ae)) (q (w 0xc623d8066805b 0x20cc15080150acd 0x17cc34f89410062 0x271c0468b4d003a) (w 0xcfc0a48147064e 0xb432a889d13be 0x2104435879d109e 0x56008880104b6))) (q (q (w 0x54c062850308b5 0x66c0a4402d88ea 0x92c5a686ab113a 0x44c016874105c6) (w 0x95c12d801505b6 0x21ac3ce884f0022 0x1d0200ac8411002 0xb6c1728113005a)) (q (w 0x192c1a08343138e 0xd94355801d0026 0x1e744278011002a 0x1bac6d8880110d6) (w 0x4402080050d52 0x7bc1194005800e 0x19544878109114a 0x252c19383290e8e))))) (q (q (q (q (w 0x34cc37980530dbe 0x1743c3853f1086 0x1da415d87791b6e 0x98400387810ef6) (w 0x143c180410ee2 0x1460b84f10022 0xc5c0f78056800b 0x2ac01288cd0242)) (q (w 0x96c1258430800f 0x192c34f800d04ae 0x18540dc8032802b 0x184a00ec25b168e) (w 0x1aac32a801d05c6 0x2340578245001a 0x5443e81471876 0x7600a888d00c2))) (q (q (w 0x9624c803d00bd 0x138c2728e35109d 0xce17881128063 0x3da002c0030009) (w 0x21ca020c0050b2a 0x3340ab404b895e 0x2002026c06302b6 0xb40194053812a)) (q (w 0xb4065818e805b 0x22e46ef8063006a 0x142c9800f00ba 0x2cb4534402d8082) (w 0x22e403286810d56 0x1ff441e83f1018e 0x1644016881f1b62 0x11c02080050022)))) (q (q (q (w 0x28a001c003000a 0x337c11e831703de 0xfa002c655121e 0x1ca016c15d18b2) (w 0x3bc08a403f8192 0x4461d81470156 0x10600880610006 0x1fdc3988d2b00a9)) (q (w 0x15e05a8bb280ab 0x1ec44ad887d0029 0x213c3ce886b0fa6 0x15c35488410e82) (w 0x18ca02bc0b5001e 0x85c14f89630486 0x2334301819103de 0x18461d8ced0242))) (q (q (w 0x4413084f10006 0x4402a8057133a 0xfc05a800f1856 0x3201fc1d30006) (w 0x2f3c5d48cbb0026 0x194c46e864b04c2 0x8c0188bcb114a 0x192c328888d12c6)) (q (w 0x4401f8ba7114a 0x36001800103a6 0x2ea43e78ab903c9 0x413080611abe) (w 0x1db2009c0110006 0x2e9c009872905c2 0x2ef40e9803f001a 0xe405f400d807e))))))) (q (q (q (q (q (q (w 0x4e00184d9022e 0x41998b5f0fe9 0x21f434f85970fe6 0x1dc43fb87fd0082) (w 0x3400980030166 0x7bc06a403183a6 0x68c0d883350482 0x23c06e8117034a)) (q (w 0x45a01fc0110006 0xb6c19f8057862e 0x21f4314864b007e 0xc03080410c06) (w 0x1e0a02fc0130022 0x18e0088465082e 0x351c24d854f1295 0x4403187750002))) (q (q (w 0x18e3bc87290006 0x98406a81ef0c49 0x6c418b8783066a 0x37408b81a50346) (w 0x17c03182db011e 0x4400181d30062 0x1fd2006c00d0026 0x300c1b1845f0e46)) (q (w 0xc00882390996 0x1fdc48580319a56 0x19f45ea800d0ffe 0x50443e869f0c06) (w 0x4439887c10ee2 0x2f9c3e3405f83a6 0x1f5c3e480871572 0x413082c70fa2)))) (q (q (q (w 0x3400880610006 0x92a031c05f03a6 0x48434f82e503e6 0x52400e887d12b6) (w 0x1f2c68b872d0f92 0x17042ee859b0f16 0x13c4031800f016a 0x17c0e98011001a)) (q (w 0x740318bbc803b 0x47038a06803b 0x1e1c00180110a86 0xb843bc81d3001a) (w 0x74394805f0eda 0x37200ec01d121a 0x229411f82db0362 0x17e001801104c2))) (q (q (w 0x343fb80310ffd 0x180c33e801100c2 0x74c020887d0d3e 0x17c0004031803a) (w 0xc00880610062 0x21f432586030c52 0xc600e81d30082 0xc400880550fe5)) (q (w 0x1c021811480ab 0x73404b80151b32 0x1d044368841109e 0xc46b0869f0166) (w 0x21f4325805500be 0x18402086030c52 0x4400e81d30006 0x402b86f2800f))))) (q (q (q (q (w 0x1de400180110a86 0x2fe200ac0030166 0x150c3c18a071386 0x1de400a877508ca) (w 0x2cc00387290ee2 0x74006801103a6 0xc0a640078006 0x312a00acd6f001b)) (q (w 0xf424d80a3062e 0x84022867902d2 0x14b411b89a6803b 0x2504381896317a2) (w 0xe9c5af869f0d4a 0x201429f801d0fea 0x4400180011a56 0x1c00a87ff0042))) (q (q (w 0x13200ac7f70f82 0x7609588af009e 0x55a00ac0151215 0x1a018c053008e) (w 0xf22029c0150266 0x42a02ac0150026 0xc5c01e8c4b0936 0x11409d8119005a)) (q (w 0x23d202bc00300d2 0x133c25086f911b6 0x2cc02b811f0fea 0xc40080550ffe) (w 0x1fcc2328015000e 0x5639887f700a6 0x32f2029c41301ad 0x23745d48bcf16be)))) (q (q (q (w 0x43c18b8cdf0ca6 0x400a80110042 0xc0038053001a 0x1540068bbc80ab) (w 0x162c3178d4680ab 0x273c192849b0712 0x19e405681690736 0xc00880450826)) (q (w 0x97c0b940578042 0x25044b188dd1546 0x194c6b58bf5111a 0x22946a3864b0ca2) (w 0x1bca02fc3f10042 0x1f5c308853f138e 0xb943c587cb0fa2 0x8421f801105c2))) (q (q (w 0x1cda031c0030002 0x18c3a2873f0252 0x84008805700be 0x15e27880030002) (w 0x126c4b4804502d1 0x1c64551813112fe 0x22344a0896304be 0x21145ca864b0ca2)) (q (w 0x15c39c87c9107e 0xc00080210022 0x86003801500aa 0x544051812d02ad) (w 0x5a44e7803d006e 0x15e02284130cf2 0x2ea402f82e11975 0x8434280f700ae)))))) (q (q (q (q (q (w 0x4400a80070002 0x1f5a010c00300aa 0xb844b187d1134e 0x119436784170d4a) (w 0x24e468783f104c2 0x154003801d1a12 0x840078011002a 0x6f4014807e803b)) (q (w 0xcd41aa83cd034a 0x1044096818f097e 0xbc012810b02ae 0x464112803d006a) (w 0x1c00880450276 0x86001801d00d2 0x1d6441481311259 0xd0c4b4864d1a8e))) (q (q (w 0x984077804f05b6 0x31c000811505aa 0xc05980690022 0x1adc5ac85ae804b) (w 0x3740d785010b1a 0x89408f8c9900ba 0x11c00d80fb09b6 0x1c012811f022e)) (q (w 0xc00e8069002a 0x13c01640158042 0x7400380150256 0x210c4e1888e800f) (w 0x6e030821c802b 0x35ba00ece2119a5 0xc0008011058e 0x1f3c55c81388043)))) (q (q (q (w 0x2ea401087c11a2e 0x2f2c00880030002 0xcd2010c00d177a 0xe40d281a301aa) (w 0x4417881170312 0x4c0018069000e 0xb1c00040138042 0x4a010c0110006)) (q (w 0xe406a4025819e 0x4c38580250006 0x2f5405e806e8027 0x44001801d1a56) (w 0x2c0b4401d9002 0x242c005c0430006 0x765d387f7003a 0x104c000801b0021))) (q (q (w 0x4412685350006 0x334c02d842c8037 0xf1c25f402580c2 0x124420989dd0122) (w 0x6c00e40298006 0x12c012874c8037 0x2ae400a401d8022 0x1f4c3eb801d088a)) (q (w 0x21c00780110fa2 0x6c3e487c10006 0x49c26440158026 0x1c23a8d2b17aa) (w 0x2014250801f0022 0x6e00a87f70fea 0x5400d8021003d 0x1f4c09487d68037))))) (q (q (q (q (w 0x4c3e887c70f82 0x5400d87c90022 0x2c60e8d32802b 0x150c025890d0e8e) (w 0x1dc400887830f0e 0x4c00a87810ef2 0x2e00a876d1792 0x22a40f7803b01f5)) (q (w 0xd7401980ab0362 0x440308069000e 0x2400740158006 0xc5c08689691b9a) (w 0x1bf408b803f037e 0x1a400382f10066 0x18a42ff891900c2 0x5400880410c06))) (q (q (w 0x4c00580030166 0x189413087828027 0xc5c0d8801103de 0xec0048776802b) (w 0x1dd4059801501f6 0x1c01986fd022e 0x4c3b8800300d2 0x2e06780098016)) (q (w 0x24005805d002d 0x1c2c08681168027 0x4c001800b0012 0xc061863a8013) (w 0x1242e0400b800e 0x55c02880050b36 0x44130800f008a 0x1704025874c800b)))) (q (q (q (w 0x60c009c59b0bba 0x3c0038939000a 0x3c4858d090022 0x16004800d0016) (w 0x36c38881870061 0x1ffc40088050fea 0x2400380110fee 0x2401380068017)) (q (w 0x166c04589b8802b 0x170406f8bc6802f 0x24e400b859b0bba 0x2c1308015001e) (w 0x440068009000a 0xf6403b8058802b 0x56c01b802b006a 0x2cd42378047064a))) (q (q (w 0x2400380030186 0x3c0098938802f 0x2c00883ff002e 0x540c184bb030e) (w 0x14004800d000e 0x2e023804c800b 0x143e980010a69 0x2a2002c0cf0006)) (q (w 0x11d4342845b1c3e 0x61c00180c3043e 0x2e004800b000e 0x62006c005174d) (w 0x240c14f80f7036a 0x243c6ac83410046 0x1a8c35584e30caa 0x2410f80110992)))))))) (q (q (q (w 0x14c4b48ba9000e 0x148c0048007043e 0x140058cf30006 0x10ec5de800d0022) (w 0x3a006c0050016 0x10ec006800109c2 0x140058cf30006 0x1400540018022)) (q (w 0x87c01481e08017 0x245de84db000e 0x2c6798001000a 0x13c07440018022) (w 0x33cc0ba843b06d6 0x264053800b0302 0x24008800102ba 0x3041ae4001800a))) (w 0xc004800100d2 0xe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h67 h69 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4075 u96 96) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u69 Z1052 69),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3463⟩,⟨Z403,Z1248,Z2294,Z3688⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2624,Z3879⟩,⟨Z797,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,(R u18 Z1095 18),(R u34 Z2128 34),Z3524⟩,⟨(R Z484 u2 2),(R u18 Z1302 18),Z2332,Z3759⟩,⟨Z681,Z1507,(R Z2696 u120 120),(R Z3914 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u128 (R u124 Z3109 124) 128),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z247,(R (R Z4137 u112 112) u120 120),Z247,Z247⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2173 59),Z3594⟩,⟨Z544,(R u59 Z1351 59),Z2446,Z3801⟩,⟨Z726,(R (R Z1630 u31 31) u64 64),Z2756,(R Z3936 u120 120)⟩,⟨Z961,(R u34 Z1922 34),Z3321,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z4157 u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1191,Z2224,Z3639⟩,⟨Z594,Z1400,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2884 u55 55) u64 64),Z3956⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3399,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u69 Z1059 69),Z2083,Z3488⟩,⟨(R u1 Z411 1),Z1262,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨(R u69 Z646 69),Z1481,(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z814,(R u34 Z1815 34),(R Z2989 u60 60),Z3981⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4124 u112 112),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3540⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1316 82),Z2341,Z3763⟩,⟨Z707,Z1515,(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨(R u82 Z910 82),(R Z1877 u5 5),(R u128 (R u124 Z3115 124) 128),Z4020⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4142,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1167,(R u59 Z2186 59),Z3613⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1362 u31 31),(R (R Z2459 u47 47) u64 64),Z3809⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2768,Z3941⟩,⟨Z970,(R u98 Z1937 98),Z3328,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4162 u120 120),(R u69 Z340 69),(R u69 Z340 69)⟩,Z1202,Z2241,Z3647⟩,⟨Z614,Z1423,(R u98 (R u82 Z2577 82) 98),Z3852⟩,⟨Z784,(R u39 Z1753 39),(R u59 Z2916 59),Z3961⟩,⟨(R u82 Z1011 82),(R u39 Z2013 39),Z3422,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4095 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u69 Z1069 69),Z2096,Z3495⟩,⟨(R u1 Z421 1),(R (R Z1282 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨(R u69 Z653 69),(R (R Z1496 u95 95) u125 125),Z2647,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R u63 (R u59 Z3029 59) 63),Z3989⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4128,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3553⟩,⟨Z518,(R u82 Z1325 82),Z2351,Z3773⟩,⟨Z717,Z1534,Z2733,(R Z3925 u96 96)⟩,⟨Z917,(R u69 Z1898 69),Z3197,Z4026⟩⟩,⟨⟨⟨Z300,(R Z4146 u120 120),Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2200,Z3617⟩,⟨Z575,Z1381,Z2499,Z3823⟩,⟨(R Z771 u95 95),(R u34 Z1720 34),(R (R Z2800 u120 120) u126 126),(R Z3946 u96 96)⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),Z3341,Z4045⟩⟩,⟨⟨Z379,(R (R Z1230 u96 96) u120 120),(R u124 Z2257 124),Z3663⟩,⟨Z619,(R u124 Z1430 124),Z2594,Z3861⟩,⟨Z789,Z1770,(R u59 Z2928 59),(R Z3966 u96 96)⟩,⟨Z1025,(R u39 Z2019 39),Z3445,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z150,(R Z4115 u112 112),Z150,Z150⟩,(R u18 Z1087 18),(R (R Z2115 u73 73) u97 97),Z3505⟩,⟨Z429,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3741⟩,⟨Z660,Z1501,(R Z2671 u60 60),(R Z3909 u112 112)⟩,⟨(R u18 Z886 18),(R u98 Z1838 98),(R u63 (R u59 Z3036 59) 63),Z4005⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4133 u112 112),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1135,(R u98 Z2161 98),Z3579⟩,⟨Z529,Z1337,(R (R Z2376 u112 112) u126 126),Z3794⟩,⟨Z721,Z1620,(R Z2751 u125 125),(R Z3931 u112 112)⟩,⟨Z941,(R u34 Z1911 34),(R (R Z3201 u61 61) u64 64),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4152 u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1186,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z587,(R (R Z1393 u95 95) u123 123),Z2525,Z3829⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1737 98),Z2878,(R Z3952 u112 112)⟩,⟨(R u18 Z986 18),Z1955,Z3373,(R Z4050 u96 96)⟩⟩,⟨⟨Z399,Z1235,(R u124 Z2269 124),Z3680⟩,⟨Z625,Z1447,(R u59 Z2608 59),Z3874⟩,⟨Z793,Z1799,Z2958,(R Z3972 u112 112)⟩,⟨(R Z1044 u5 5),Z2028,Z3456,(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4076 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1053,Z2064,Z3464⟩,⟨Z404,Z1254,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),Z2630,Z3881⟩,⟨Z804,(R u34 Z1811 34),Z2965,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z185,(R Z4120 u120 120),Z185,Z185⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3525⟩,⟨Z497,(R u18 Z1303 18),Z2333,Z3760⟩,⟨Z694,Z1509,Z2700,Z3915⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),(R u128 (R u124 Z3110 124) 128),Z4017⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z4138 u112 112),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1156,(R u59 Z2178 59),Z3595⟩,⟨Z545,(R u59 Z1356 59),Z2450,Z3803⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),Z2761,Z3937⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1924 34),Z3323,Z4036⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4158 u120 120),(R u69 Z328 69),(R u69 Z328 69)⟩,Z1192,Z2228,Z3641⟩,⟨Z595,Z1406,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z780,Z1746,Z2912,(R Z3957 u120 120)⟩,⟨(R u82 Z1007 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3405,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4085 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u69 Z1063 69),Z2088,Z3489⟩,⟨(R u1 Z415 1),Z1265,(R (R Z2302 u47 47) u61 61),Z3725⟩,⟨Z647,Z1490,(R Z2644 u123 123),Z3900⟩,⟨(R (R Z826 u96 96) u112 112),Z1824,(R u124 Z2994 124),Z3983⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4125,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3542⟩,⟨Z512,(R u82 Z1319 82),Z2343,Z3764⟩,⟨Z711,Z1516,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R u82 Z912 82),Z1886,(R u128 (R u124 Z3116 124) 128),Z4023⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4143,(R u69 Z281 69),(R u69 Z281 69)⟩,(R Z1176 u95 95),(R u59 Z2190 59),Z3614⟩,⟨(R (R Z560 u67 67) u73 73),Z1369,(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2776,Z3943⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3335,Z4042⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),(R (R Z4164 u120 120) u126 126),(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,Z1205,(R Z2247 u60 60),Z3651⟩,⟨Z616,(R u124 Z1424 124),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z785,(R u39 Z1763 39),Z2922,Z3963⟩,⟨(R u82 Z1012 82),(R u39 Z2014 39),Z3427,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2102,Z3496⟩,⟨(R u1 Z423 1),(R (R Z1285 u73 73) u81 81),(R Z2324 u111 111),Z3735⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2653,Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R u63 (R u59 Z3030 59) 63),Z3995⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4129 u120 120),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1126,(R u98 Z2154 98),Z3559⟩,⟨Z519,(R u82 Z1328 82),Z2354,Z3774⟩,⟨Z718,(R (R Z1548 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z922,(R (R Z1899 u97 97) u103 103),(R (R Z3198 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4147,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1181 u95 95) u119 119),Z2205,Z3618⟩,⟨Z581,(R (R Z1389 u95 95) u123 123),Z2511,Z3826⟩,⟨(R Z772 u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2801 u120 120) u126 126),Z3947⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),Z3343,(R Z4046 u120 120)⟩⟩,⟨⟨Z384,(R (R Z1232 u96 96) u120 120),Z2258,Z3665⟩,⟨Z621,(R u124 Z1436 124),(R u59 Z2596 59),Z3866⟩,⟨Z790,Z1780,Z2946,Z3967⟩,⟨Z1027,(R u39 Z2020 39),Z3447,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4116,Z159,Z159⟩,(R u18 Z1088 18),(R u34 Z2119 34),Z3517⟩,⟨Z460,(R u18 Z1293 18),Z2329,Z3745⟩,⟨(R u69 Z664 69),Z1502,(R u124 Z2681 124),Z3911⟩,⟨(R u18 Z887 18),(R u98 Z1839 98),(R u63 (R u59 Z3037 59) 63),Z4007⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4134 u112 112),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3582⟩,⟨Z530,Z1341,(R (R Z2378 u112 112) u126 126),Z3797⟩,⟨Z722,Z1623,(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨Z948,(R u34 Z1916 34),Z3317,Z4031⟩⟩,⟨⟨⟨Z317,Z4153,Z317,Z317⟩,Z1187,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z588,Z1394,(R (R Z2537 u81 81) u97 97),Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3953⟩,⟨(R u82 Z997 82),(R u39 Z1962 39),Z3378,Z4051⟩⟩,⟨⟨Z400,Z1236,Z2276,Z3682⟩,⟨Z628,Z1455,(R u59 Z2614 59),Z3875⟩,⟨Z794,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z3973⟩,⟨(R Z1046 u5 5),Z2031,Z3458,(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4078 u96 96) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u69 Z1057 69),Z2070,Z3465⟩,⟨Z405,Z1259,(R Z2298 u47 47),Z3703⟩,⟨(R Z639 u5 5),Z1478,Z2636,Z3895⟩,⟨Z805,(R u34 Z1813 34),Z2971,Z3978⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4121,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3536⟩,⟨Z498,(R u18 Z1305 18),Z2335,Z3761⟩,⟨Z695,Z1510,Z2710,(R Z3917 u126 126)⟩,⟨(R u82 Z907 82),(R u39 Z1855 39),(R u124 Z3113 124),Z4018⟩⟩,⟨⟨⟨(R u69 Z275 69),(R (R Z4140 u112 112) u126 126),(R u69 Z275 69),(R u69 Z275 69)⟩,Z1158,(R u59 Z2180 59),Z3596⟩,⟨Z548,(R u59 Z1357 59),(R (R Z2456 u47 47) u64 64),Z3806⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2762,(R Z3939 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1932 98),Z3325,Z4039⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4159,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1197,Z2230,Z3642⟩,⟨Z596,Z1411,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z781,(R u39 Z1751 39),(R u59 Z2914 59),Z3958⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3417,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2091,Z3491⟩,⟨(R u1 Z417 1),Z1268,Z2307,Z3726⟩,⟨Z648,(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1826 98),(R u124 Z2995 124),Z3985⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4126,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3543⟩,⟨Z513,(R u82 Z1322 82),Z2344,Z3765⟩,⟨Z713,Z1525,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u82 Z914 82),(R u69 Z1887 69),(R u124 Z3117 124),Z4024⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4144,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R Z1177 u95 95) u119 119),(R Z2192 u47 47),Z3615⟩,⟨(R (R Z562 u67 67) u73 73),Z1370,(R Z2461 u64 64),Z3816⟩,⟨Z751,(R u34 Z1714 34),Z2778,Z3944⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3337,Z4043⟩⟩,⟨⟨⟨Z377,(R Z4166 u126 126),Z377,Z377⟩,Z1211,(R u124 Z2252 124),Z3654⟩,⟨Z617,Z1428,(R u98 (R u82 Z2586 82) 98),Z3855⟩,⟨Z786,(R u39 Z1764 39),(R u59 Z2926 59),Z3964⟩,⟨Z1021,(R u39 Z2016 39),Z3434,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4101 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3498⟩,⟨(R u1 Z424 1),(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3738⟩,⟨(R u69 Z658 69),(R (R Z1499 u95 95) u125 125),Z2654,Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u63 (R u59 Z3031 59) 63),Z3997⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4130,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1129,(R u98 Z2157 98),Z3560⟩,⟨Z522,(R u82 Z1331 82),Z2362,Z3784⟩,⟨Z719,(R (R Z1552 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨Z935,Z1905,(R (R Z3199 u61 61) u64 64),Z4028⟩⟩,⟨⟨⟨Z308,Z4148,Z308,Z308⟩,Z1182,Z2211,Z3619⟩,⟨Z585,(R (R Z1390 u95 95) u123 123),Z2512,Z3827⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2805 u120 120) u126 126),Z3950⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3352,Z4047⟩⟩,⟨⟨Z387,(R (R Z1233 u96 96) u120 120),(R u124 Z2259 124),Z3668⟩,⟨Z622,(R u124 Z1440 124),(R u59 Z2602 59),Z3868⟩,⟨Z791,(R (R (R Z1794 u67 67) u97 97) u103 103),Z2947,Z3970⟩,⟨Z1032,(R u39 Z2021 39),Z3451,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4117,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1089 18),(R u34 Z2125 34),Z3519⟩,⟨Z462,(R u18 Z1297 18),Z2330,Z3756⟩,⟨(R Z667 u73 73),Z1503,(R u124 Z2682 124),Z3912⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),(R (R u59 Z3042 59) u60 60),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4135 u112 112),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R (R Z1153 u31 31) u55 55),Z2166,Z3589⟩,⟨Z531,(R u59 Z1345 59),(R (R Z2379 u112 112) u126 126),Z3799⟩,⟨Z723,(R (R Z1628 u31 31) u64 64),Z2753,Z3934⟩,⟨Z950,(R u34 Z1917 34),Z3318,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4154 u120 120),(R u39 Z318 39),(R u39 Z318 39)⟩,Z1189,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z590,Z1395,(R (R Z2538 u81 81) u97 97),Z3831⟩,⟨Z777,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3954⟩,⟨(R u82 Z998 82),(R u39 Z1971 39),Z3395,Z4054⟩⟩,⟨⟨Z401,Z1242,Z2283,Z3684⟩,⟨Z630,(R (R Z1469 u31 31) u61 61),(R Z2617 u55 55),Z3877⟩,⟨Z795,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3974⟩,⟨(R Z1048 u5 5),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3460,(R Z4073 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4081,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1058,Z2076,Z3467⟩,⟨(R u1 Z408 1),Z1260,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R Z643 u5 5),Z1479,(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z808,(R u34 Z1814 34),Z2972,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4123 u126 126),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3538⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1306 18),Z2339,Z3762⟩,⟨Z701,Z1513,Z2719,Z3918⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),(R u128 (R u124 Z3114 124) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4141,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1161,(R u59 Z2184 59),Z3604⟩,⟨Z557,(R u59 Z1361 59),(R (R Z2458 u47 47) u64 64),Z3808⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2767,Z3940⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1936 98),Z3327,Z4040⟩⟩,⟨⟨⟨Z334,(R Z4161 u126 126),Z334,Z334⟩,Z1200,Z2236,Z3644⟩,⟨Z613,(R Z1418 u60 60),(R u34 (R u18 Z2561 18) 34),Z3850⟩,⟨Z783,(R u39 Z1752 39),(R u59 Z2915 59),(R Z3960 u126 126)⟩,⟨(R u82 Z1009 82),Z2011,Z3420,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u69 Z1065 69),Z2093,Z3493⟩,⟨(R u1 Z420 1),Z1274,Z2311,Z3729⟩,⟨(R u69 Z652 69),(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1827 98),(R Z3016 u126 126),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4127,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3546⟩,⟨Z517,(R u82 Z1323 82),Z2345,Z3767⟩,⟨Z716,Z1532,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1888 69),(R u124 (R Z3121 u123 123) 124),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z288,(R Z4145 u120 120),Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2198,Z3616⟩,⟨Z565,Z1375,Z2488,Z3817⟩,⟨Z752,(R u34 Z1719 34),Z2789,Z3945⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z3339,Z4044⟩⟩,⟨⟨Z378,Z1214,Z2253,Z3661⟩,⟨Z618,(R u124 Z1429 124),(R u98 (R u82 Z2587 82) 98),Z3857⟩,⟨Z787,(R u39 Z1765 39),(R u59 Z2927 59),Z3965⟩,⟨Z1023,(R u39 Z2017 39),Z3439,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4114,Z113,Z113⟩,(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3500⟩,⟨(R u1 Z426 1),Z1288,(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨(R u69 Z659 69),Z1500,Z2666,Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u63 (R u59 Z3035 59) 63),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4132 u126 126),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1132,(R u98 Z2160 98),Z3572⟩,⟨Z525,(R u82 Z1332 82),Z2364,Z3793⟩,⟨Z720,Z1617,(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨Z938,(R u34 Z1910 34),(R (R Z3200 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4151 u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1184,(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z586,(R (R Z1392 u95 95) u123 123),Z2513,Z3828⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2875,Z3951⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3357,(R Z4049 u126 126)⟩⟩,⟨⟨Z398,(R (R Z1234 u96 96) u120 120),(R u124 Z2265 124),Z3670⟩,⟨Z624,(R Z1441 u96 96),(R u59 Z2603 59),Z3873⟩,⟨Z792,(R (R (R Z1795 u67 67) u97 97) u103 103),Z2948,Z3971⟩,⟨Z1038,Z2025,Z3452,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4118,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),(R u34 Z2126 34),Z3521⟩,⟨(R Z483 u2 2),(R u18 Z1299 18),Z2331,Z3758⟩,⟨Z671,Z1504,(R u124 Z2693 124),Z3913⟩,⟨(R u18 Z891 18),Z1850,(R u128 (R u124 Z3108 124) 128),Z4011⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4136 u112 112),(R u69 Z244 69),(R u69 Z244 69)⟩,(R (R Z1154 u31 31) u55 55),Z2170,Z3591⟩,⟨Z536,(R u59 Z1350 59),(R (R Z2381 u112 112) u126 126),Z3800⟩,⟨Z724,(R (R Z1629 u31 31) u64 64),Z2755,Z3935⟩,⟨Z952,(R u34 Z1918 34),Z3319,Z4034⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4155,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1190,Z2223,Z3637⟩,⟨Z593,Z1399,(R (R Z2539 u81 81) u97 97),Z3832⟩,⟨Z778,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3955⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3397,Z4055⟩⟩,⟨⟨Z402,Z1247,Z2285,Z3686⟩,⟨Z631,(R (R Z1470 u31 31) u61 61),Z2623,Z3878⟩,⟨Z796,(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),Z3975⟩,⟨Z1051,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3462,(R Z4074 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
