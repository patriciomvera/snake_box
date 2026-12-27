import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211577) (lf 155655) (lf 155655)) (lf 53330676293657) (lf 1581215) (lf 6510338079)) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (lf 58827831877675) (lf 58829979623499) (lf 1630362445917470794)) (node (node (lf 15944596496403) (lf 1245208) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 1080987069697327248) (lf 133605831098546)) (node (node (lf 120407060603019) (lf 138550948364346) (lf 120407060603019) (lf 120407060603019)) (lf 136901614280857) (lf 66526426882073) (lf 8658034785))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (lf 106113677861009) (lf 12953559217) (lf 63229100089443)) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (lf 1053937981860438154) (lf 129207314768011) (lf 62129722712141)) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320616) (lf 118211795902611) (lf 134706483601589)) (node (node (lf 103914654638235) (lf 136353267253326) (lf 103914654638235) (lf 103914654638235)) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3547567))) (node (node (node (lf 900812294652502150) (lf 3440975) (lf 900812294652502150) (lf 900812294652502150)) (lf 1324083581899038726) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 10035244966473436872716) (lf 3391869) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 15906250925) (lf 15906611405) (lf 139104396091565)) (node (node (lf 84628054252200188107210760) (lf 123155906297886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133052988022930) (lf 6241853525) (lf 13872528070710125068344)) (node (node (lf 1302559) (lf 128657893703776) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 68725987057749) (lf 3391773))) (node (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (lf 3825541129) (lf 963883583378350214) (lf 13282196222757367775272)) (node (node (lf 3422740499) (lf 95667175669776) (lf 3422740499) (lf 3422740499)) (lf 11745452175) (lf 15101190345) (lf 132506990739632)) (node (node (lf 50031738724379) (lf 1835104) (lf 50031738724379) (lf 50031738724379)) (lf 16443154611) (lf 12617996333166656897046) (lf 139104664527069)) (node (node (lf 18144022470673) (lf 138555109113976) (lf 18144022470673) (lf 18144022470673)) (lf 103916399599773) (lf 139103322218709) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (lf 123705863954589) (lf 105565599940766) (lf 6376054863)) (node (node (lf 25840603766799) (lf 3359083) (lf 25840603766799) (lf 25840603766799)) (lf 58827831861259) (lf 58829979607051) (lf 130307900334283)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 50033618231379) (lf 68727329415253)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 66526963769417) (lf 8657838145))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 12953460897) (lf 15705358563)) (node (node (lf 113809185431687) (lf 3424627) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 1053962173263995018) (lf 68727060930637)) (node (node (lf 118207768879239) (lf 126454307012636) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827363070096) (lf 120410953375891) (lf 139104664330421)) (node (node (lf 103914386186381) (lf 128657222615126) (lf 103914386186381) (lf 103914386186381)) (lf 12685107355) (lf 120960977617098) (lf 3326221))) (node (node (node (lf 1812062219) (lf 3162451) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 12027736546106405347334) (lf 127558852821158)) (node (node (lf 9731956873) (lf 3506557) (lf 9731956873) (lf 9731956873)) (lf 8707709976289488486540) (lf 43435743043599) (lf 1135037413930401964)) (node (node (lf 101715094462601) (lf 136350046027806) (lf 101715094462601) (lf 101715094462601)) (lf 4094074931) (lf 16443416787) (lf 136905574121656)) (node (node (lf 10551960966121102950414) (lf 138553498501216) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 68723839311925) (lf 68725987057693) (lf 3408159))) (node (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11342766217) (lf 5973286983) (lf 132506789404841)) (node (node (lf 5570453523) (lf 113259361976336) (lf 5570453523) (lf 5570453523)) (lf 35737416622125) (lf 15101190289) (lf 1666395641519816786)) (node (node (lf 50029859659787) (lf 1982578) (lf 50029859659787) (lf 50029859659787)) (lf 16443220149) (lf 14430126278) (lf 139104597410012)) (node (lf 35736342749209) (lf 139101174472885) (lf 139103322218653) (lf 3309867)))) (node (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 35737953509409) (lf 12987084341976450695256)) (node (node (lf 43432789794827) (lf 3178861) (lf 43432789794827) (lf 43432789794827)) (lf 96218878664843) (lf 120410416455883) (lf 129758144512202)) (node (node (lf 954862087519248530) (lf 128653061865496) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849681) (lf 50033618214931) (lf 13724918087124272185396)) (node (node (lf 8043618172539944263826) (lf 136352327729216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1116998273120665752) (lf 1794139) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 160532187676712) (lf 178126521466952) (lf 57731273482311)) (node (node (lf 113811198697611) (lf 3252619) (lf 113811198697611) (lf 113811198697611)) (lf 7315267629) (lf 5167996941) (lf 13429788193594314162220)) (node (node (lf 963857191877664914) (lf 136349911810076) (lf 963857191877664914) (lf 963857191877664914)) (lf 63225475784723) (lf 981902380739747986) (lf 1135041812513849524)) (node (node (lf 121508719730837) (lf 123159932829786) (lf 121508719730837) (lf 121508719730837)) (lf 12550758555) (lf 120410617757850) (lf 3457297))) (node (node (node (lf 5033385995) (lf 3408215) (lf 5033385995) (lf 5033385995)) (lf 126455515504774) (lf 113812943986823) (lf 1908841)) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (lf 26941189316623) (lf 12322848423038629232654) (lf 1657395039200706664)) (node (node (lf 828750302635278484) (lf 123156980039726) (lf 828750302635278484) (lf 828750302635278484)) (lf 3825639445) (lf 16443416725) (lf 136905574121656)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 123709890977997) (lf 3522847))) (node (node (node (lf 95118293049483) (lf 3490145) (lf 95118293049483) (lf 95118293049483)) (lf 15637815465) (lf 1646791) (lf 136905372803241)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 16174915729) (lf 134706483716307)) (node (node (lf 85231410240267290920763402) (lf 113262180548666) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 66524816023605) (lf 14430027926) (lf 1139544861982818492)) (node (lf 53330676293663) (lf 139100905971869) (lf 8265136760400524181660) (lf 3506479)))) (node (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (lf 123705863938201) (lf 11806492703664571285536) (lf 12987084341976316444704)) (node (node (lf 43433863536647) (lf 3375473) (lf 43433863536647) (lf 43433863536647)) (lf 129204227498123) (lf 129206375243915) (lf 1062978719843958954)) (node (node (lf 47830836387863) (lf 138548666662936) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 12470512451469814947858) (lf 136905641320661)) (node (node (lf 33537051025421) (lf 123159127523406) (lf 33537051025421) (lf 33537051025421)) (lf 33539064422427) (lf 50033349713947) (lf 3326211))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 92919001391241) (lf 92919001391241)) (lf 12081004712) (lf 14228750536) (lf 1612345848116297798)) (node (node (lf 7600842271574581174410) (lf 3449251) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11611234445) (lf 15906480331) (lf 139104127639757)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 133603213615283) (lf 1744981) (lf 66528305946681)) (node (node (lf 8117414157133615939732) (lf 133055537627226) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 68725987057755) (lf 3211543))) (node (node (node (lf 11476770955) (lf 3211609) (lf 11476770955) (lf 11476770955)) (lf 2751782921) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 1360113478899384334) (lf 113813011087502) (lf 1657395039200673840)) (node (node (lf 1269787) (lf 1572928) (lf 1269787) (lf 1269787)) (lf 93091568025198314593337364) (lf 48934106587159) (lf 14020102025498824900700)) (node (node (lf 10671546511) (lf 138554169589866) (lf 10671546511) (lf 10671546511)) (lf 106115557187741) (lf 121510733455517) (lf 3260709))) (node (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 1646729) (lf 1117020816129196200)) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 16175079569) (lf 134156727894226)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 11511056563710483300376) (lf 53332287348809) (lf 8658067569)) (node (lf 53328528777233) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 3162419))))) (node (node (node (node (node (lf 141838208024582) (lf 3309881) (lf 141838208024582) (lf 141838208024582)) (lf 53330676293649) (lf 1532079) (lf 6376087639)) (node (node (lf 17043571204107) (lf 3211625) (lf 17043571204107) (lf 17043571204107)) (lf 32438747488267) (lf 58829979639883) (lf 1630362445917470762)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645356941328) (lf 1080987069697294480) (lf 2007157)) (node (node (lf 120409073885339) (lf 113262583201856) (lf 120409073885339) (lf 120409073885339)) (lf 106115288604825) (lf 66526963769429) (lf 8658034753))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 12953559201) (lf 194620672491619)) (node (node (lf 113809185431691) (lf 3539313) (lf 113809185431691) (lf 113809185431691)) (lf 1053944578930204810) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 118207768879251) (lf 113260167282716) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 133605361361107) (lf 139104933028053)) (node (node (lf 86322065875085) (lf 138552290541646) (lf 86322065875085) (lf 86322065875085)) (lf 1414162721943142426) (lf 121510733439179) (lf 3383707))) (node (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (lf 1324114368224616454) (lf 47834057990151) (lf 128108608413863)) (node (node (lf 10035244966473436872712) (lf 3416479) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 12684992653) (lf 14832738445) (lf 139104127393965)) (node (node (lf 84122774184073) (lf 126454441230366) (lf 84122774184073) (lf 84122774184073)) (lf 133053390676114) (lf 7852466261) (lf 13872528070709319761976)) (node (node (lf 17044242358287) (lf 131956428636256) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860077) (lf 53332555767837) (lf 3490077))) (node (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (lf 7046897705) (lf 1035941177416278150) (lf 13282196226605859799080)) (node (node (lf 5570224147) (lf 1179664) (lf 5570224147) (lf 5570224147)) (lf 11745419407) (lf 16174932169) (lf 1990771)) (node (node (lf 32437673615379) (lf 1884262) (lf 32437673615379) (lf 32437673615379)) (lf 12685090997) (lf 12617996333166656798742) (lf 139104664527037)) (node (lf 35736342749213) (lf 139100906021037) (lf 123709890928797) (lf 3326247)))) (node (node (node (node (lf 9799024774) (lf 3522875) (lf 9799024774) (lf 9799024774)) (lf 88521357598865) (lf 1581121) (lf 6376054815)) (node (node (lf 43432789811215) (lf 3391851) (lf 43432789811215) (lf 43432789811215)) (lf 10994520702001000833034) (lf 12175256455500821782538) (lf 130307900334251)) (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 63228026200147) (lf 68727597867093)) (node (node (lf 120409073868947) (lf 128655746220096) (lf 120409073868947) (lf 120409073868947)) (lf 864792845361676440) (lf 53332287234073) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624773776) (lf 106115557171361) (lf 16242229475)) (node (node (lf 113810124972175) (lf 3506547) (lf 113810124972175) (lf 113810124972175)) (lf 3020251149) (lf 1679437) (lf 68727060930605)) (node (node (lf 118208171532435) (lf 128653330300956) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 133605092909203) (lf 1135043461982863572)) (node (node (lf 121508719730843) (lf 131955757547606) (lf 121508719730843) (lf 121508719730843)) (lf 103916399648923) (lf 990912328639266970) (lf 3211535))) (node (node (node (lf 2885804043) (lf 3277139) (lf 2885804043) (lf 2885804043)) (lf 95668787273862) (lf 12027736550504451858438) (lf 1044962122311188646)) (node (node (lf 11879456911) (lf 3539325) (lf 11879456911) (lf 11879456911)) (lf 1433647) (lf 1504253957890457670) (lf 1135039063399170220)) (node (node (lf 101715094446217) (lf 138549069316126) (lf 101715094446217) (lf 101715094446217)) (lf 3557187605) (lf 14295916693) (lf 16712106168)) (node (node (lf 10551960965571011592206) (lf 128658296356966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35738221912093) (lf 68725718491165) (lf 3440927))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (lf 15637749927) (lf 7047028807) (lf 136904835915977)) (node (node (lf 82814444134824463330082835) (lf 117657408552976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941189365777) (lf 16174932113) (lf 1666395641519816754)) (node (node (lf 50031738740763) (lf 2031736) (lf 50031738740763) (lf 50031738740763)) (lf 9002857885867424759956) (lf 118211594469526) (lf 139104597409980)) (node (lf 53328528793625) (lf 106115557073053) (lf 139103053717661) (lf 3326251)))) (node (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (lf 123708011454623) (lf 11806208974138999439392) (lf 106390194929471084095537184)) (node (node (lf 43433863536651) (lf 3244397) (lf 43433863536651) (lf 43433863536651)) (lf 129204361732267) (lf 129206509478091) (lf 129758144512170)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 63227757748243) (lf 13724936101522781667380)) (node (node (lf 8043618172539944263818) (lf 138551351017536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1531963) (lf 51133398278219) (lf 3260675))) (node (node (node (lf 9740205152083657170950) (lf 3162443) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417385) (lf 1679561) (lf 57731273482279)) (node (node (lf 113810124955783) (lf 3375481) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 7315628109) (lf 139104396091627)) (node (node (lf 963853893275631750) (lf 138548935098396) (lf 963853893275631750) (lf 963853893275631750)) (lf 63225878437907) (lf 1089988771796639890) (lf 1135043461982617780)) (node (node (lf 121508719730829) (lf 126458467762266) (lf 121508719730829) (lf 121508719730829)) (lf 846779546229620890) (lf 1810525) (lf 3490065))) (node (node (node (lf 5033517067) (lf 3424599) (lf 5033517067) (lf 5033517067)) (lf 1384489) (lf 127008023060679) (lf 66528037642343)) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (lf 25841409253391) (lf 13893198023) (lf 13577380161132188991536)) (node (node (lf 828746454143238280) (lf 131953073193006) (lf 828746454143238280) (lf 828746454143238280)) (lf 7852204085) (lf 1098999269653364884) (lf 2072701)) (node (node (lf 88521357582479) (lf 131957099724906) (lf 88521357582479) (lf 88521357582479)) (lf 68723570745373) (lf 139103322218715) (lf 3178789))) (node (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (lf 12416524425) (lf 15638012103) (lf 132506789159081)) (node (node (lf 14161191059) (lf 128652524994576) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 16175079625) (lf 134706483716275)) (node (node (lf 85232590957988797898440714) (lf 117660227125306) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953443865) (lf 118211594469526) (lf 1056863)) (node (lf 18143888220177) (lf 139100905906333) (lf 9298167940976811344028) (lf 3522863)))) (node (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 11806492703664302850080) (lf 15101304993)) (node (node (lf 43433863667727) (lf 3408241) (lf 43433863667727) (lf 43433863667727)) (lf 129204361715851) (lf 129207314800843) (lf 129207784521898)) (node (node (lf 47830836371475) (lf 86871887822876) (lf 47830836371475) (lf 47830836371475)) (lf 132503030800529) (lf 12470512453668838203410) (lf 136905641320629)) (node (node (lf 51129237069837) (lf 126457662455886) (lf 51129237069837) (lf 51129237069837)) (lf 32439015923739) (lf 12765570287955625001034) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 1630279) (lf 1612345848116297766)) (node (node (lf 7600842271574581174406) (lf 3187075) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906218155) (lf 1810637) (lf 139104127639725)) (node (node (lf 48929945346057) (lf 113260301500446) (lf 48929945346057) (lf 48929945346057)) (lf 133602810945683) (lf 5973385299) (lf 66527500640313)) (node (node (lf 8117414157133615939724) (lf 136354072559706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 53332555816989) (lf 3375385))) (node (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (lf 3825606697) (lf 118211393151111) (lf 66528037642313)) (node (node (lf 1812111379) (lf 83572547584016) (lf 1812111379) (lf 1812111379)) (lf 1360112928808026126) (lf 15101190349) (lf 16175177961)) (node (node (lf 17044376608779) (lf 1687630) (lf 17044376608779) (lf 17044376608779)) (lf 12416622771) (lf 48934106488855) (lf 14020102025498824900668)) (node (node (lf 720663361889681550) (lf 133057014022256) (lf 720663361889681550) (lf 720663361889681550)) (lf 139101174472891) (lf 139103053766861) (lf 3309861))) (node (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 15638012041) (lf 1117024664621220008)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 1080987069697327304) (lf 134156727894194)) (node (node (lf 102814874558611) (lf 128655343566906) (lf 102814874558611) (lf 102814874558611)) (lf 11511308765289616048152) (lf 66526963769431) (lf 8658067553)) (node (lf 53330676293661) (lf 9298023808194401632412) (lf 6510338139) (lf 3277107))))) (node (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (lf 88521357631641) (lf 1532063) (lf 6376087631)) (node (node (lf 17043571204103) (lf 3309929) (lf 17043571204103) (lf 17043571204103)) (lf 58827831894059) (lf 50033081278475) (lf 1630362445917274154)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 1080987069563076752) (lf 68727597867123)) (node (node (lf 120407194820755) (lf 119859653066816) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 53332287332377) (lf 8657969249))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 12953526449) (lf 194621209362531)) (node (node (lf 87420906365063) (lf 3359091) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 981897982156300426) (lf 68726792478797)) (node (node (lf 87421443301511) (lf 119857237147676) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320592) (lf 133604958691475) (lf 139104933028021)) (node (node (lf 103914386186389) (lf 119861129461846) (lf 103914386186389) (lf 103914386186389)) (lf 12685107379) (lf 121510733439131) (lf 3211529))) (node (node (node (lf 1812045835) (lf 3490127) (lf 1812045835) (lf 1812045835)) (lf 127005338443943) (lf 56630151012359) (lf 127008828350631)) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (lf 15906349229) (lf 15906480269) (lf 1135039063399416012)) (node (node (lf 101715094462613) (lf 128653464518686) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 7852499029) (lf 136905641238713)) (node (node (lf 10551960966121102983190) (lf 133055940280416) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 68723570860061) (lf 68725987057741) (lf 3522845))) (node (node (node (lf 13624369291) (lf 3244381) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 1035945575462789254) (lf 136905372803303)) (node (node (lf 3422773267) (lf 102264245534736) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 13893181585) (lf 64329148424243)) (node (node (lf 50029859659795) (lf 1917034) (lf 50029859659795) (lf 50029859659795)) (lf 12416622741) (lf 12617996332616565440534) (lf 139104664395965)) (node (lf 53328528793629) (lf 139100906021021) (lf 139103322218701) (lf 3162411)))) (node (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 35738222010417) (lf 6375989279)) (node (node (lf 43433863553039) (lf 3457387) (lf 43433863553039) (lf 43433863553039)) (lf 10994736874783114616842) (lf 12175328513094859710474) (lf 130307900137643)) (node (node (lf 954848893111279762) (lf 123155503644696) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849705) (lf 63227623530515) (lf 68727597867061)) (node (node (lf 120409073868939) (lf 131954281152576) (lf 120409073868939) (lf 120409073868939)) (lf 1116998273120764072) (lf 66526963769369) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (lf 368681) (lf 869298094524989600) (lf 16242262243)) (node (node (lf 113811198713999) (lf 3309941) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 6241755211) (lf 13429734148749316948012)) (node (node (lf 118208171532423) (lf 131951865233436) (lf 118208171532423) (lf 118208171532423)) (lf 32439150206995) (lf 133605361344659) (lf 1135043461982863540)) (node (node (lf 103914386137229) (lf 136353804124246) (lf 103914386137229) (lf 103914386137229)) (lf 12550824107) (lf 120960977617050) (lf 3244303))) (node (node (node (lf 5033287691) (lf 3342675) (lf 5033287691) (lf 5033287691)) (lf 126455515512999) (lf 118211393167559) (lf 127558852591782)) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (lf 26941189349415) (lf 1504253957890457614) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 1425454) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852171315) (lf 16443482325) (lf 136905574121656)) (node (node (lf 88521357615255) (lf 131956831289446) (lf 88521357615255) (lf 88521357615255)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3473695))) (node (node (node (lf 9887797121271134789642) (lf 3440993) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416589993) (lf 7047159881) (lf 136904835915945)) (node (node (lf 10134659219) (lf 119856431841296) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 16175079629) (lf 1666395641519685682)) (node (node (lf 50031738707987) (lf 2064508) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14430126230) (lf 139104597278908)) (node (lf 35736342749201) (lf 139101174472877) (lf 139103053652125) (lf 3359023)))) (node (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 11806492703664571351088) (lf 12987084341976450695200)) (node (node (lf 25840603750407) (lf 3342701) (lf 25840603750407) (lf 25840603750407)) (lf 102815948431499) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 17044108140563) (lf 133051108442136) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 63228026183699) (lf 13724936103172250435636)) (node (node (lf 8043618172539877081226) (lf 117661569302606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 33539064487979) (lf 51133398278171) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 84122371432583) (lf 84122371432583)) (lf 1482921) (lf 1745097) (lf 57731273252903)) (node (node (lf 113811198697607) (lf 3408249) (lf 113811198697607) (lf 113811198697607)) (lf 11879686315) (lf 1679563) (lf 132507057873101)) (node (node (lf 963857191877664902) (lf 1294366) (lf 963857191877664902) (lf 963857191877664902)) (lf 1378133375302656018) (lf 1089990970819895442) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 128657491050586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 53332555817045) (lf 3522833))) (node (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (lf 3288670247) (lf 118210990497927) (lf 62129454243913)) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (lf 1360113478899417126) (lf 13893165199) (lf 1657386792527921200)) (node (node (lf 828750302635278472) (lf 136351119769646) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094074901) (lf 1761367) (lf 68727329366077)) (node (node (lf 10805829783) (lf 133056611369066) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3195173))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (lf 15637881001) (lf 13490512009) (lf 136904835670185)) (node (node (lf 10403111059) (lf 131951059927056) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 15101141137) (lf 134706483585203)) (node (node (lf 87421711769747) (lf 119859250413626) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 53332287348821) (lf 25636634718)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3178801)))) (node (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 96718788228420168508112928) (lf 15101296800)) (node (node (lf 81605370723237347941498886) (lf 3457393) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 129205167022219) (lf 120410416439435) (lf 1941613)) (node (node (lf 47830836371463) (lf 1277980) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607889) (lf 120410953392339) (lf 139104664576213)) (node (node (lf 85837127663781805736280084) (lf 128656685744206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 110512261243017) (lf 110512261243017)) (lf 56628003282983) (lf 47834058006599) (lf 1612345848116068390)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 1941709) (lf 130307900154029)) (node (node (lf 48932092846103) (lf 117658348077086) (lf 48932092846103) (lf 48932092846103)) (lf 133603213598867) (lf 6241820755) (lf 13872528070710125199448)) (node (node (lf 8117414155484147122316) (lf 138553095848026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311931) (lf 68725718605901) (lf 3522841))) (node (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (lf 3288670217) (lf 127007486173319) (lf 66528037642281)) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 16174932173) (lf 16175177905)) (node (node (lf 32437673631771) (lf 1753174) (lf 32437673631771) (lf 32437673631771)) (lf 12685058227) (lf 12617996333166656897094) (lf 14020102025498824769596)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 121510733389981) (lf 3326245))) (node (node (node (lf 918828891648401546) (lf 3359079) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747504683) (lf 1663051) (lf 1925227)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 1008919579920498832) (lf 134156727763122)) (node (node (lf 120407060603027) (lf 131953878499386) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 53332287348761) (lf 8658067521)) (node (lf 35736342700049) (lf 1581243) (lf 6510338135) (lf 3309875))))) (node (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 1433759) (lf 6376087583)) (node (node (lf 43431850270727) (lf 3342697) (lf 43431850270727) (lf 43431850270727)) (lf 58827026554891) (lf 58829174300683) (lf 1630361895557480490)) (node (node (lf 86321931657363) (lf 113259898847256) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 1728595) (lf 66528306159669)) (node (node (lf 120407194820747) (lf 123158187999296) (lf 120407194820747) (lf 120407194820747)) (lf 136902151184537) (lf 66526426865689) (lf 8657969217))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 12953526433) (lf 133606435250403)) (node (node (lf 96216999387271) (lf 3391859) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 1053955576194228362) (lf 68726792478765)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497287824) (lf 133605361377491) (lf 136905641074869)) (node (node (lf 121506572230805) (lf 123159664394326) (lf 121506572230805) (lf 121506572230805)) (lf 12685107371) (lf 120410684874907) (lf 3293449))) (node (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (lf 127004935774343) (lf 12027664488512367419398) (lf 127558852821190)) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (lf 15906218125) (lf 1695823) (lf 1080994218401956012)) (node (node (lf 101715631349911) (lf 131951999451166) (lf 101715631349911) (lf 101715631349911)) (lf 3825639475) (lf 14832804051) (lf 16712106216)) (node (node (lf 10551960966121102983182) (lf 136354475212896) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 35738221977629) (lf 53332555702301) (lf 3359007))) (node (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 1646665) (lf 132506789404873)) (node (node (lf 5570256915) (lf 105562780467216) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 16175079631) (lf 63228563054643)) (node (node (lf 32437673615371) (lf 1966192) (lf 32437673615371) (lf 32437673615371)) (lf 16443187381) (lf 118211661586583) (lf 139104127525053)) (node (lf 18144022437905) (lf 106115557138589) (lf 123709890863261) (lf 3244331)))) (node (node (node (node (lf 1006706695) (lf 3326269) (lf 1006706695) (lf 1006706695)) (lf 106113677910161) (lf 35738221944865) (lf 1843297)) (node (node (lf 25840603750411) (lf 3506539) (lf 25840603750411) (lf 25840603750411)) (lf 10994736881380184383498) (lf 12175328519691929477130) (lf 129207851638955)) (node (node (lf 954862087250813074) (lf 126454038577176) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607919) (lf 63228026216531) (lf 66528305913909)) (node (node (lf 6862900449933387776138) (lf 133053792796736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1116998273120764056) (lf 103972048106303450790821912) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (lf 434221) (lf 630857) (lf 1892455)) (node (node (lf 113810124955787) (lf 3342709) (lf 113810124955787) (lf 113810124955787)) (lf 4094042157) (lf 7315497035) (lf 13429788191944845393964)) (node (node (lf 711652314142883974) (lf 133051376877596) (lf 711652314142883974) (lf 711652314142883974)) (lf 63225878454323) (lf 1089990970954121427) (lf 1117027414004367540)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 12550824091) (lf 120960977551514) (lf 3375377))) (node (node (node (lf 2885902347) (lf 3359063) (lf 2885902347) (lf 2885902347)) (lf 126455112851590) (lf 127007486189767) (lf 127008761233574)) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (lf 26941189349391) (lf 1504253957890424846) (lf 62129722695729)) (node (node (lf 720660063086346376) (lf 105564793733166) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094107701) (lf 14832803989) (lf 16712007864)) (node (node (lf 88521357615247) (lf 136354877866086) (lf 88521357615247) (lf 88521357615247)) (lf 68723839311901) (lf 123709890978005) (lf 3490079))) (node (node (node (lf 86321394720907) (lf 3473761) (lf 86321394720907) (lf 86321394720907)) (lf 11879653513) (lf 5973286921) (lf 136905372803273)) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 15101173905) (lf 1666395090623021106)) (node (node (lf 50031738707979) (lf 105565599039546) (lf 50031738707979) (lf 50031738707979)) (lf 35737953542169) (lf 118211594469526) (lf 139104060407996)) (node (lf 53328528793617) (lf 139101174472861) (lf 9298167940976811344076) (lf 3457327)))) (node (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (lf 106113677893785) (lf 11806492703664571351072) (lf 12987084341976450662432)) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (lf 129205167038635) (lf 120410282221707) (lf 129758144315562)) (node (node (lf 17044108140551) (lf 136349643374616) (lf 17044108140551) (lf 17044108140551)) (lf 106114751733905) (lf 12470404365078758055954) (lf 139104933028083)) (node (node (lf 1286173) (lf 119860592590926) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 51133398212635) (lf 3293443))) (node (node (node (lf 110511187370119) (lf 3244363) (lf 110511187370119) (lf 110511187370119)) (lf 1482925) (lf 1745101) (lf 56631493189671)) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12684992683) (lf 14832738507) (lf 132507057873069)) (node (node (lf 963857191810515078) (lf 102265185058846) (lf 963857191810515078) (lf 963857191810515078)) (lf 1378164161628233746) (lf 1089990970954113170) (lf 66528306077785)) (node (node (lf 8117288054694580748428) (lf 131956025983066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 53332555817037) (lf 3424531))) (node (node (node (lf 10403029131) (lf 3539287) (lf 10403029131) (lf 10403029131)) (lf 3825541159) (lf 127007083520135) (lf 66527500755017)) (node (node (lf 6493974569610265067656) (lf 3506559) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417102) (lf 113813078204559) (lf 1657395039200706608)) (node (node (lf 828750302635262088) (lf 1523770) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852236853) (lf 48934106587207) (lf 68726792364093)) (node (node (lf 10671579287) (lf 136355146301546) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899516968988) (lf 139103053766869) (lf 3227941))) (node (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (lf 15637749897) (lf 1908937) (lf 1080992019110232232)) (node (node (lf 12013723795) (lf 133050571571216) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 16174882961) (lf 133605898215603)) (node (node (lf 87421711769739) (lf 123157785346106) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 66526426882133) (lf 8658067577)) (node (lf 35736342732817) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3211569)))) (node (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (lf 123708011454621) (lf 12953559225) (lf 1859683)) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (lf 837765199746654346) (lf 129206509461643) (lf 68727060930667)) (node (node (lf 10256777027746147745798) (lf 102265050841116) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7084346957107568115856) (lf 133605092925651) (lf 139104664576181)) (node (node (lf 85837127663781805736280076) (lf 131955220676686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 3408207) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628003266567) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 82208726765350394861289480) (lf 3375485) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879686285) (lf 1679501) (lf 139104396091597)) (node (node (lf 84628054252200188107210772) (lf 119857371365406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102266662445202) (lf 7852433491) (lf 13872528070710125199416)) (node (node (lf 8117414157133615890572) (lf 126458870415456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064504349) (lf 68725718605853) (lf 3244315))) (node (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 127008023044231) (lf 13282160193960348811304)) (node (node (lf 1812127763) (lf 86871082516496) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 13893214353) (lf 16175145137)) (node (node (lf 50029859676187) (lf 1785946) (lf 50029859676187) (lf 50029859676187)) (lf 12148170901) (lf 103366625961301253300994070) (lf 14020102025498287898684)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 139103053766813) (lf 3162407))) (node (node (node (lf 918828892453732493) (lf 3424615) (lf 918828892453732493) (lf 918828892453732493)) (lf 58827026571307) (lf 50033081294923) (lf 59930564976683)) (node (node (lf 14161436819) (lf 86871619387416) (lf 14161436819) (lf 14161436819)) (lf 62126769446929) (lf 1080977173958426768) (lf 1099011914909499570)) (node (node (lf 102814874558603) (lf 136351925076026) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184565) (lf 66526426882121) (lf 8658034801)) (node (lf 53328528744465) (lf 1581231) (lf 6510338127) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254647782f512a1 0x253e17a82ff129d 0x253c47082f311cd 0x253e2ff84ca91c3) (w 0x2a4f1c47109b1 0x22416b49e58252 0x204c467887c93cf 0x27a646787c690fb)) (q (w 0x163448749eb9026 0x27be467881293db 0x244a4f8c9eb0831 0x27ce4ee89c30b1a) (w 0x7c44fac16b0389 0x26ec4a4897f0bf6 0x27e602f80b693ef 0x26fa40ec7a11039))) (q (q (w 0x206a4f6c9cf13da 0x27ee3e7841b0f3e 0x205c4fec8b9116d 0x280617f841a93ff) (w 0x191a501c16b12ed 0x14ac0054a058c4e 0x282646787ec940f 0x22de45b88b910d9)) (q (w 0x180430b4a0b8c2e 0x194c39e4a0d83e2 0x2846012800a941f 0x1dd2509c9e910d1) (w 0x21a250ac7a3119a 0x233c4664a17919e 0x286e3ba88691433 0x233c4024a1d8c2e)))) (q (q (q (w 0x22063ce8880900b 0x9c1254a1f8c7e 0x286650c88b29443 0x1fb2507ca0f0eea) (w 0x126c2d447ed93de 0x2896135867a9447 0x2334513c8cf1131 0x137c27284389453)) (q (w 0x28b63d087d09457 0x1f5c517c8b11125 0x2092518c2310d5e 0x1abe21886af145e) (w 0x22843d9c8730f65 0x28ce5048898945f 0x1dd251ac2f30835 0x1e8446c4a3791ae))) (q (q (w 0x1f323e8c7d10eea 0x24b251cc7ef113e 0x4a42b84a3b8776 0x28fe0b581c6947b) (w 0xa1416b4a4183e2 0x7c40f688ee9487 0x291e39d86d8948b 0x21a444c841b0c2e)) (q (w 0xcf40054a499026 0x1fe645d87f89497 0x293611883370fa6 0x1cca527c3bd0829) (w 0x11c42b84a5186ce 0x118c26e843894a7 0x28e40e34a5588e2 0x29661ad833e94af))))) (q (q (q (q (w 0x8c252dc8051025 0x1bf23ecc7950fb2 0x1acc3484a5d8e2e 0x1e54413843094bf) (w 0x209e1be82388f2b 0x298646088c310d5 0xdea531c66f0e8d 0x49c0a74a659002)) (q (w 0x29a61b6815694cf 0x206c535c87310e1 0x210a537c61514db 0x1e2449c4843913e) (w 0x1e244864a719282 0x21cc4224a73920a 0x29d61f48238908b 0x205253bca130c29))) (q (q (w 0x24fa53cc8c11186 0x6040054a7b8c06 0x5fc005417d82fa 0x216a53fc17b14fb) (w 0x2a0e4348a81919e 0x201a542c79f1011 0x2a1e3e488079186 0x2722542ca8510c1)) (q (w 0x1e244c24a898efa 0x18544b04a8b9362 0x2a3e54088be951b 0x2a460ba81770015) (w 0x10c4549c79b1055 0x138421c4a958fba 0x2a662f285e1152f 0x174454b4a9b8c3a)))) (q (q (q (w 0x2a7e294800a953b 0x10e2469c8d30ee9 0x178421c4aa189b6 0xe0c4134aa38bca) (w 0x176c24885ae904f 0x2a9e2938568954b 0x2aa630286091349 0xb643f7c79d0fdd)) (q (w 0x2bc0054aab9032 0x64c0048190955b 0x64e1128a9a8323 0x1d02557c60312bd) (w 0x17ec4af4ab193fe 0xcac1cf4ab392c2 0x214e45c8852956b 0x2ae62b18ab78f96))) (q (q (w 0x22cc427c8cf109d 0x1f1e51387c69577 0x2af636c87a11145 0x10e255fc7a10fe5) (w 0x15ec4b54ac18bb6 0x21a2561c96112ba 0x230c4604ac5909e 0x1f3e3cf87ce958f)) (q (w 0x2b263cf88710c29 0x2b2e4ad8a9b12d9 0x1f72566c8210861 0x16ba3cdc2310f36) (w 0x1c5c3a547dd893a 0x1f563ea8230959f 0x255a568c56709b1 0x29b420c4ad3880a)))))) (q (q (q (q (q (w 0x1e7c4388a8c95ab 0x2b5e38b86fa8f3f 0x106256cc6270d25 0x233c41e4aab9556) (w 0x2a8a56ec86915b7 0x230c42e4adf89e6 0x1df43bb899095c3 0x19bc276843895c7)) (q (w 0x1d2c3a78ae58e46 0x2ba61c3815695cf 0x2bae4b68adf12cd 0x2642576c7170e8d) (w 0x1f32577c77f0f0e 0x2bce2678af19086 0x2bd63bd8777138d 0x2bde3bf8785138d))) (q (q (w 0x2be64c387811321 0x2be43c48783138d 0x914334864c95f3 0x25ac3c0896095f7) (w 0x25643c489a695fb 0x25843c4895895ff 0x2c0e45c88409603 0x269249eca7b1279)) (q (w 0x24f649e860b0c0e 0x24ca4d2c49d0b51 0x233253dc3bd0776 0x27be3ba841913de) (w 0x2c164bc83bb1251 0x2c1e49583cf13b1 0x27024fdc9fb0391 0xd7c0884b098c42)))) (q (q (q (w 0x2c362ee81b69617 0x2c3e16c8a390391 0x124c14986bd0d29 0x1af6290856c8d2b) (w 0x19e637084770cf1 0x25e44a1815d1251 0x235e43988d69623 0x2772589c7d10391)) (q (w 0x2bde57b89c30f02 0x1b6458ac79d1139 0x19434b862c962f 0x27242df89b09633) (w 0xb1434b4b1b924e 0x12f43654b1d856e 0x10d421b8504963f 0x2c8e2fe89609643))) (q (q (w 0xe82444c8cf1111 0xe3a592c3c5050a 0x106a1c7c391046a 0x22e4454439185e2) (w 0x2c9e25a84a89153 0x2ca602c805f01ad 0x1b22452c8cf1149 0x233e37086c9897a)) (q (w 0xe32364c6c90cf1 0x129a595c233046e 0x2cb62d685b1096e 0x932591cb2312b9) (w 0x29e420b424d84ce 0x2cc644488be965f 0x24d2599c51d0871 0x2ab259ac9610c02))))) (q (q (q (q (w 0x22cc3a14aad8166 0x2ce62ff895a966f 0x1cfc3ac8ac71169 0x2cee15a8238916b) (w 0x1f4c59ec8bb0f15 0xa1c59fc2310006 0x230c4534b4184fe 0x2d0e14282da914f)) (q (w 0x1fb616b87ed0831 0x1e2e3c6878b0005 0x4ca3c6c47108c9 0x18625a2c0050012) (w 0x2b1c44d4b478b1a 0x2d2e38286ec9693 0xe823c6c78d09b1 0x2d3620b8a5b94b6))) (q (q (w 0x25564bf828512a9 0x10e259ccb3912c1 0x3d40054b4f89c6 0x1e863d0880a96a3) (w 0x1a6a405c805117d 0x13625a9c06300ca 0x11dc27e4b558936 0x18434d4b578dc2)) (q (w 0x194c3a14b5980be 0x2d76359869296b7 0x206241eca271079 0x1db23cec89d0f3a) (w 0x289e381889d876a 0x1ba25afc6b30ed1 0x175c5604b618e6e 0x16c25b1c5a91583)))) (q (q (q (w 0x16b25b2c18b0a52 0x227c4464b678316 0x1dbc1b4876896d3 0x1da41b4872e96d7) (w 0xa143424b6d8ede 0x222e461888a96df 0x14ca5b8c35d067d 0x1b743634b738a92)) (q (w 0x494090800a96eb 0x2de63d0839c96ef 0x2ce2519ca3305ad 0x15343b74aad955a) (w 0x208445d884896f7 0x20ce45d88329093 0x187454ec5cf1539 0x28063b98a0096fb))) (q (q (w 0x1db25bfc3db0ed9 0xbc447a4b818e46 0xb2c179895392a6 0x254e47089529707) (w 0x1d7a5c2c77316b5 0x11342b84b878d3e 0x2e2e29385b09713 0x21fa5c6c69f0dad)) (q (w 0x116426c4b8f9172 0x2e4e22684389723 0x24825cac5d10871 0x8dc1944b97878a) (w 0x2e6615e83f48653 0x10e25cdc45b0ae5 0x15c425a8b9d88e2 0x2e862a38438973f))))))) (q (q (q (q (q (q (w 0x1d1c3a783670e61 0x2e562e78b949747 0xc925d2c5810e81 0x15b2192c3270466) (w 0x11342d784bb1742 0x2e9e2698568864f 0x1d1a5d4c1d50c39 0x1d3a5d5c6510e06)) (q (w 0x2ebe1b68bad8ca2 0x1d1c3a582750ced 0x2ece5b486849763 0x2ed63b682c50d8d) (w 0x13845504bb78ed2 0x1fce55e87f29543 0x2af627084db1741 0x2ee64ad860512bd))) (q (q (w 0x1e8e3d188bf0ebd 0x10c40018b3d1041 0x1d941b487329043 0x1c41f581b4967b) (w 0x15b42a3861c9777 0x2efe2798438977b 0x18725e0c4770871 0x180c4ca4bc38976)) (q (w 0x10e2554caa9132e 0x18244ae4bc589ea 0x2a541184bc792b6 0x2f261da876e952b) (w 0x23ae475860911d1 0x26ae4d58609133d 0x2f2e3bd87891325 0x17d256acad50c25)))) (q (q (q (w 0x22822f9c5f3086e 0x149c2b645f590e6 0x2f362a686f89143 0x1db25e7c5230b5a) (w 0x9d43a54bd18ba6 0x2244714bd38e8e 0x184a5ebc94d17ab 0x16b25ecc1c51426)) (q (w 0x7125edc5b1096e 0x18aa5eec60b0232 0x230c3e446458c8a 0x1dd450c874097bf) (w 0x184a5f0c7051433 0x2b844684be39436 0x2f9e3ba859b17cb 0x2fa62fd877b0b72))) (q (q (w 0x2fae23f84851041 0x2fb623b84710c99 0xe825f7c6270df1 0xb143b44bf1950e) (w 0x16a403284a697e7 0xf3c20b4bf58b5a 0x2ac420b4bf78efa 0x87427f4ab18f06)) (q (w 0x2fe621b84350c3a 0x1bba5fdc4f911c5 0x216a5fec6870736 0x1b823d1c59b0f46) (w 0x1a7c340485b8632 0x158c562861697ff 0x300e5eb81c89803 0x2172602c3bd12d9))))) (q (q (q (q (w 0x1424410485d97be 0x13b45df45098a22 0x120c0af859e97bf 0x21844398a36980f) (w 0x302e3bc8be69813 0x2236446889f10bd 0x303624186870b36 0x71c607ca130c2d)) (q (w 0x5740e24c118116 0x163450587429827 0x14742524a0b8ca6 0x78447e4c158872) (w 0x16e42cf4c1791b6 0x306e0f889589833 0x218437488731155 0x3076139803e9157))) (q (q (w 0x12343cc88111075 0x1ae43484c1f8006 0x21c2611c4931843 0xbf436945f58bea) (w 0x309632a86d090e3 0x92a438c65d10e1 0x309e323864f04d6 0x712614c32b0df9)) (q (w 0x2ae40e24c0f981e 0x30ae33486489573 0x2152616c58d0c25 0x1dd246bc77511ae) (w 0xaec14f4c2f91a2 0x30ce2e48be29863 0x234261ac5b917c5 0x23063ba88c11186)))) (q (q (q (w 0x20ac21848d18eb2 0x30de45f875a9057 0x8e436582471855 0x30e653c875e9857) (w 0x184261dc6db0e8d 0x2152466c8cd142e 0x2414f485590e6 0x1e8446c4a17867e)) (q (w 0x30fe3ba83a3187b 0x15b2620c49f0015 0x2f8a621c569005a 0x9426c4c458402) (w 0x31265cd845b188f 0xcfa625c3c5073d 0x118c2b44c4d875e 0x2a0c30a4c4f9886))) (q (q (w 0x28a6514877498a3 0x1582629c6530c71 0x1d3a62ac86d10a6 0x315e336864904ce) (w 0x8e2412c8250861 0xbc2304c598702 0x31763238c5b8c92 0x193a62fc45d0c9d)) (q (w 0x1d1a512c647144a 0x1c5c3b44c618cca 0x31960b583a298c7 0x18e2633c7030eb9) (w 0x5ac2cf4c698c3e 0x20a6414843098d7 0x1be438083610e65 0x10c454987e298db)))))) (q (q (q (q (q (w 0x84c5e147e38482 0x31be15886ae9527 0x1c42638c8b70e79 0x23343ba4c73915a) (w 0x133456e8614919b 0x10c263bc08b18eb 0x21cc43048499092 0x31e60c685b090c3)) (q (w 0x18e261ecc3d0ee9 0x42c2a94c7b8ca2 0x31fe2eb876898fb 0x1a4c34880670949) (w 0x30f661e839e9903 0x1da243fcb0310fd 0x320e38e8b038bc2 0x1672642c47d0d21))) (q (q (w 0x288a5f2c77517ca 0x11042654c878b9e 0x322e07b800a9913 0x15b2646c4590ad1) (w 0x22c0e34c8f9916 0x22c57981c69923 0x3c60788b0a9927 0x2cf24a9c40b12a5)) (q (w 0x1e245064b0b8a9a 0x1af609186bc941b 0x2cd2574c22515d1 0x181c4fa4aad955a) (w 0x2cf62fd8c1893eb 0x290260cc7850c2d 0x178c5fc4a418c02 0x30062fe8c0097f3)))) (q (q (q (w 0x304256ac78915a9 0x17ec61a4c118c1a 0x303e3008c0e986b 0x282a649c60d1925) (w 0x1e0c5244a0b8f02 0x1e5e3cb80029493 0xa3ccc7990005 0x1e44001478f8f1e)) (q (w 0xe3c980028f23 0x8c2075c7b701d5 0x1f5c11847938fa6 0x8c63ed82308f6f) (w 0x10c21acc7ff06b1 0x23643ba44319046 0x1dd646a87748fa7 0xd623e0c8c30f81))) (q (q (w 0x22e407543599186 0x1ec644f87b081d7 0x1ed23e1c8730f85 0x207c3de47b5903e) (w 0x1f1640f87c48f7b 0x20b23ebc8bb10ed 0x22ec3ef47db9176 0x1f9645d87e48fbf)) (q (w 0x1e3a3ffc8bd1069 0x22f43ea478f917a 0x10c645e84308fab 0x1eda3c8c8b10f21) (w 0x22c441247b79162 0xe44b8002903f 0x20e23d3c8670f4d 0x219c3cb482390ce))))) (q (q (q (q (w 0x209643388288f2f 0x1faa3d4c8110f51 0x204440747eb9022 0x1e664088798901f) (w 0x293a408c4bd16e9 0x18c58c48298efa 0x20d60f78c10905b 0x209241cc77b1869)) (q (w 0x32222bbc57f0aee 0x2b8441f48678906 0x21de0b08c4a90e7 0x2a5244bc3bb082d) (w 0x204a44fc6570cb2 0x28a436b48b1942a 0x22ee1cc86849173 0x8e245ec79d0dad))) (q (q (w 0x2f32461c3150632 0x152438048d58a8e 0x1b0411c48d98df6 0x2c6657881c6949f) (w 0x1e62581cbb51605 0x7245bac11d0236 0x2f361e6879a976b 0x5843af8a8f0b3d)) (q (w 0x3182608c3c50b7e 0x10f44104c358e32 0x16fc6034c4b8886 0x325607f85309913) (w 0x106264bc61f0e01 0x2d243ad48bd917a 0x106c4ff87429933 0x32763cc884c9937)))) (q (q (q (w 0xcac64fc5070df9 0x328e1ba8a4c9943 0x2c660458b190999 0x325e1958507192d) (w 0x2c62652c15f17b9 0x1a7c45c4ca783ce 0x32a625a85a89173 0x32ae51b87cf0389)) (q (w 0x32b60438445099d 0x105a657c51517d5 0x2a3c2ce4cb1903a 0x1a7c24187a29967) (w 0xdfc1c28238996b 0x32e64588416996f 0x1072659ccb30eb9 0x167220ec8cb103a))) (q (q (w 0x21de3ae88770dca 0x1db265dc5490ed9 0xaec3654cbd87ca 0x1a44660c69b197f) (w 0x331608985709987 0x294663c09f0015 0x332e38186e89993 0x20944424ccd8c3e)) (q (w 0x33463cc8886999f 0x197a669c6b31901 0x16ba66ac7d51106 0xf9c11c4cd78936) (w 0x1aac3548a9499b3 0x3376563875a99b7 0x1b4266fca290da1 0xd8c11c4ce18d3e)))))))) (q (q (q (q (q (q (q (w 0x1e64418844899c7 0x339e3918bb699cb 0x1da2674c1590b5d 0x126c6614ceb8e46) (w 0x33be3328c5c99db 0x1d2a678c5070ad9 0x58443b4cf38e06 0x1e7436c48778b7e)) (q (w 0x2eac36c4cf58836 0x33de07a812e9757 0x33e60af85bf0b39 0x166a67dc3690edd) (w 0x3bc08748ab9156 0x146267ec1bf0376 0x120c2cd48499092 0x2f9e2418be699ff))) (q (q (w 0x15b232fc2630cbd 0x17b421c4d01824e 0x34163b78d038bd6 0x31f2683c5070b35) (w 0x225263ec71d0a3e 0x80420b4d098f36 0x1b6412d873e9a17 0x1a7c3ac4d0d8cba)) (q (w 0x10ec28385689a1f 0x14d2688c94f0b36 0x344e2b8856901f2 0x191a356c8930d59) (w 0x1e6268ac4530cce 0xac1254d17812e 0x346e22986469a33 0x15c268ec4770dc1)))) (q (q (q (w 0x189c6364d1f824e 0x348e31386909a43 0x349638e851f0df1 0x1bea693c4530c99) (w 0x12b42654d298e3e 0x13400a87989a57 0x1d02696c4cf0996 0x2a32fc73d0cbe)) (q (w 0x21942e64d2f81f2 0x3a428b45cd903e 0x188a28bc6eb0dd2 0x1254348486590f2) (w 0x1342474d318d6a 0x10e2699c4cf0996 0x12cc6374d359a2a 0x34de32986d10db2))) (q (q (w 0x34e625984ad0d01 0x15a2443c79b110d 0x29843094d3b88a6 0x1c146874d3d8eba) (w 0x350625085ae9a7f 0xcfa6a1c3610471 0x11cc3244d4586c2 0xea43b74d478c9e)) (q (w 0x315662a86128753 0x189c69184b71901 0x352e22f85709a93 0x7126a6c4710ad1) (w 0x1bc43b54d4f94ee 0x354e409841a9aa3 0x14ca6a8cd511901 0x20a26aac5af01fa))))) (q (q (q (q (w 0x27ba6abc2fd06ea 0xbc1254d59877a 0x341e23e8d069ab7 0x1d726aec4410ab9) (w 0xbf420a47398e72 0x1c343858cdb06ea 0x344a6afc75f0eba 0x344a6b0c43508e2)) (q (w 0x33c26b1c43508a6 0x11f42d74d658226 0x129e25385ae9acf 0x5540ab80ed0221) (w 0x35ae1f182389ad3 0x289e50c8a27082d 0x35aa6b6cd650b39 0x1e6c4574d6f87be))) (q (q (w 0x35ce0128d2e9ae3 0x35d62ee85d90871 0x1a4434d84c1197d 0xdb43818748997f) (w 0x1edc3f3828c9aef 0x35e60968d4a8fcf 0x2b326bdc12d0ae1 0x1bb26becd331066)) (q (w 0x2b2451b4d7f8666 0x1854530875e9b03 0x191a6c1c5c9078a 0x15c26adc6491ab6) (w 0x315c6ad4d8588a6 0x362624a84389b0f 0x144e289811b0ac9 0xa7a6c5c6b50d21)))) (q (q (q (w 0x19ac3234d8d80c6 0x346e3358d1a9b1f 0x36462e085750c21 0x31846c9c54d1745) (w 0x19bc5d14d958cca 0x2e846274d97886a 0x35566aa85a89b33 0x366e35d8b1d0edd)) (q (w 0x361a6cec3870e9d 0x4ec0e44d9f8cca 0xef420b413b8186 0x368e1de84189b43) (w 0x192c01582670495 0xccc59f464b8ae2 0x1dba6d3c0971b4b 0x192c3a74da987de))) (q (q (w 0x308624a8c208c97 0x36ae35d83e30edd 0x36b621a84771745 0x36be46988a90dd1) (w 0x7126d8c6510c8d 0xda43984d6d9ada 0x36d662b82389b67 0x1aec6dbc3f30edd)) (q (w 0x1b84136874e9b73 0x1cc26ddc6b30ce2 0x32ba6dec677046a 0xef456a450b8a16) (w 0x235c2878d5c995f 0x2cbe597875c91af 0x318a6aec52d0e01 0x2a046884dbf9582)))))) (q (q (q (q (q (w 0x3ec6264d1195b6 0xfac66c4c4d86b6 0x370625d843899b3 0x370e38d83390df9) (w 0x35a6e2c235067d 0xf942f84dc780ea 0x372638b8c630ed6 0x318a6e5c6c10ed5)) (q (w 0x148c56084390d7e 0x1be464a86fa9b9b 0x373e3138d86992b 0x191a43bc3c510ed) (w 0x12446aa4dd188b2 0x375624984389ba7 0x307c418842f0891 0x7402880df0f32))) (q (q (w 0x15842ae859b0b3a 0x1126393874a885f 0xc0618087d50fed 0x1fde21a87231761) (w 0x10e2418c0a309b1 0x28c0054dd78a92 0x20cc2464dd98152 0xd3438a4ddb959a)) (q (w 0x10e26eec6e90dde 0x1aec3b54ddf8e46 0x15342a48a229bc3 0x339e67384389bc7) (w 0x1d1a6e9c4371ba5 0x378c61d4de588ee 0x2b0467584389bcf 0x18542fa86d699d7)))) (q (q (q (w 0x37ae6ba85ae9bd3 0x344a217c50f085d 0x362a6f6c435089a 0x1c143ae4d8b8926) (w 0x37c645b86129bdf 0x10c400f882f088d 0x10c44174df38c76 0x29d61f68a74905f)) (q (w 0x1e6a6fac4350be1 0x29326fbc2f905fa 0x20946394df9868e 0x37ee38d823898e7) (w 0x37f651b88610b3d 0x1c42678ccf10b39 0x150c6394d719ae2 0x1c6437c4c7386ae))) (q (q (w 0x1d62700c51f1bff 0x16c2639c75f18e6 0x2d3a701c52d0316 0x14ac2b64b4f89ba) (w 0x373e3328dce9c0b 0x216a703c0f714b1 0x12dc5d04e098cd2 0x1bfc1d585ac9c17)) (q (w 0x1bfe38e85230eda 0x21a44278a81085d 0x1fec19a442f8c26 0x383e6ef874a9c1b) (w 0x185a708c32b0df5 0x1362709c6d10bea 0x19946ad4e1588ba 0x386614486869c2f))))) (q (q (q (q (w 0x11642b880f91919 0x15c41358d189c37 0x31c430b4d198c8e 0x38761b3823898e3) (w 0x387e21b86bf16d9 0x19b4710c3890e9d 0x363e2278d8e9c47 0xcfa712c4bd0871)) (q (w 0x17d436c4e278a56 0x1582715cc191c53 0x5d40ed4e2d8a1e 0x38c632986d89c5f) (w 0x2ac2719c49d0015 0x14ac2b44ab18e0a 0x2a141d04e35889a 0x38e622685689c6f))) (q (q (w 0x1c943a54e3b8a4e 0x38fe2a684389c7b 0x1db2720c4270e9d 0x1c7c3b54e438e3e) (w 0x391e3d083a09c8b 0x1d3a724c6c1196d 0x1e5c4564385870a 0xc5c18982389c97)) (q (w 0x393e2338cda9c9b 0x3946386870b19b5 0x2892729c1610b39 0xac6974a258c4e) (w 0x395e37c89689cab 0x396648e85c912d9 0x247272dc52712d1 0x16e42dd896d07ca)))) (q (q (q (w 0x32be2dc8cae9cbb 0x25a272fc69712c9 0x172456a4e618dfa 0x1a7c4b24e63879e) (w 0x15cc26b85b09ccb 0xddc4b544d78a52 0x163409389008ae7 0x399e307896b1586)) (q (w 0x25b2734c6270d35 0x169c26c4e6b879e 0x15c25cdcb9b08b6 0x197466d4e6d88b6) (w 0x1e745c64e6f8cb6 0x39ce241895e9ce3 0x39d61f083dd0471 0x39de0b181670f31))) (q (q (w 0x39e61b883c9082d 0xf2420b83530eb9 0xba417687929cf7 0x39fe5c985709cfb) (w 0x3a060b281690f2d 0x3a0e2f385e30871 0x3a161db836f082d 0x8c2743c5eb1701)) (q (w 0x2472744c2e905da 0x179c2f28e6b9cd6 0x3a3630f8db09d17 0x2532747c4071269) (w 0x2b44a64e91880e 0x2c405a800a815b 0x3a5605884d89d27 0x3a5e21c84bd0d2d))))))) (q (q (q (q (q (q (w 0x256274cc35d0ed9 0x3a7649a8e9b8802 0x247274fc1ef0406 0x2b145064ea18b7e) (w 0x3a960268c1e9d47 0x238a322c6e30c89 0x139c4b34ea785fe 0x16bc07e85a89d53)) (q (w 0xcee19d89689d57 0x1922756c4011269 0x2b742664eaf848a 0x3ace3c48a369d63) (w 0x326e17986531935 0x3be0dd80ef037d 0x3ad615e82c10edd 0x330275bc26b049d))) (q (q (w 0x3572660cd230c4e 0x1bea6aec00b1496 0x1d6275cc3390e36 0xb0c03e4ebb8e6e) (w 0x71a75ec1b70372 0x2a75fc15f0c0e 0x7e448d4ec180ba 0x2c944058b869d87)) (q (w 0x2b042d6480b878a 0x364e6c987469d8b 0x36f65d18dbd1761 0x1b5a41bc7b7106d) (w 0x93c1724ec78d3a 0x3b261fa8233057a 0x3b2e2b48e550ae1 0x28ca3f9c7f305b1)))) (q (q (q (w 0x3b02519cb8d050a 0x12d427e4ec1804a 0x296e52d84189d9b 0x16c42d785471b81) (w 0x1c046a286f89d9f 0x3b4e353875a9da3 0x1c0276ac5270e01 0x3b5e29386f906c2)) (q (w 0x1c02154c2a9167d 0x3b662938ed7067e 0x39c617f8e711b45 0x106276dc2011215) (w 0x280276ec3bb03ee 0x114c6134edf83fa 0x1a6c61886909dc3 0x3b8e22c864e9863))) (q (q (w 0x25720ecc1d91669 0x2acc556818509ae 0x2cd459c89610bfa 0x2e6c59c41d983b2) (w 0x2acc0ed81870016 0x17f44ae8b3503b2 0x11c47674aad92c2 0x2b442d84b9b89b2)) (q (w 0x4b4005849d030e 0x3b96229843895a3 0x2ab45918ad11671 0x2ab60ec8ab3166a) (w 0x6140ed812b12b9 0x2acc59a81d9155a 0x309a0ecc9610bfa 0x8f459f4aad88b2))))) (q (q (q (q (w 0x17d430c4ad1847e 0x13042f84619971a 0x2592591c76d0ed6 0xbd44724ee7850a) (w 0x7640e88b349dd3 0x1c0c64c86d29dd7 0x32663a7874b0ca2 0x111a193c32709b1)) (q (w 0x7540ec4447905e 0x14a47194eed966a 0x3bb42b68e6d064e 0x3bac4b085fb12be) (w 0x1bb645386ec864f 0x15c2775cabf05a9 0x11cc2b84eed88b2 0xc9e1938b389ddf))) (q (q (w 0x2f4c1b1842b0715 0x1d946d9442b8e96 0x2acc26b800a9de3 0x2bc0ec81d3039e) (w 0x2cd41938b390166 0x5e42ef85ae839f 0x17f40e7895c83a7 0x148c76241cf92c2)) (q (w 0x32ec76241d98872 0x1922193c4350bae 0x178c55044d78cca 0x73a59ac61d1567) (w 0x31ec3a34b398c3a 0x106c4ff8b8498f7 0x27fe3b983770b02 0x8e435d83e30ed5)))) (q (q (q (w 0x1d2c5e98a5906b6 0x1c5c37d86f901fe 0x1a4c25c869a970b 0x23404d88de9977) (w 0x24ec04488e89de7 0x1e147094ef39de6 0x3bd604d8b129c27 0x29164ac8a451269)) (q (w 0x3bde24a85d10b5d 0x25c449d815d1245 0x251c0ae892c9df3 0x5744934efb92fa) (w 0x3bfe35b86929dfb 0x25b448e85bf1815 0x11f44b3893d12be 0x152c20283af037a))) (q (q (w 0x10e470088d50a46 0x32ec77f8507170a 0x1a4c16382c50d36 0xd6c11c8a59052e) (w 0x1be407f8bd30e96 0xbcc4b3493d8df6 0x38063c389de9817 0x24f63a384771279)) (q (w 0x1b42780c7790da1 0x2de43e94f038f0a 0x260c04d893896f3 0x1fa63cb87e89e0b) (w 0x14d2783c8730999 0x2e1a784c5a50a8e 0xf3c0fb85bf083a 0x1dac2a6872e883b)))))) (q (q (q (q (q (w 0x3c36133838c9e17 0xe326f8cdf10e81 0x193a1c6c26706b6 0x189c3244f0f8c4e) (w 0x1aec7858daa9e23 0x151c2984dab87c6 0x2dee5bd872e9e17 0xa4c789c6bb0d25)) (q (w 0x2dee5bd872c9e2b 0x3c5e2dc85bb1265 0x3c664dd858d1215 0x189278dc6b30dc1) (w 0x132a78ec79b10f6 0x120c2664f1f8906 0x3c8e5e9838a9e43 0x10e2792c5b912d9))) (q (q (w 0x17244de4f278a42 0x23da78bcf17124a 0x17da794c8fb0e0a 0x1daa795c61d1786) (w 0x2344714f2d8e2e 0x3cc626086c69e5f 0x327a799c70112d1 0x10d42fb4c9f8e06)) (q (w 0x3c5c58d4f358866 0x3c5e19e89689637 0x1db279bc69f1289 0x4ba798c76b1e62) (w 0x2a79cc56d1886 0x13bc5e24f3b8142 0x11dc36d84fa89df 0xaec11c44fb897a)))) (q (q (q (w 0x2a8c56085f0978b 0x3cf62a68d030976 0x3bfa79fc6b70d2d 0x6042d74f418526) (w 0x4c0194f438942 0x1e9c118401388de 0x30406182ab0026 0x140421985029e8b)) (q (w 0x140e21b84fc8a03 0x1b4a7a3c26d0dc1 0x191a7a4c2f30ca6 0x3d363398f4b88e2) (w 0xcd27a7c03b029d 0x2f7a7a8c34701c2 0x1f6c3c94f53886a 0x3d5e46c84389eab))) (q (q (w 0x33ee3598cfb16bd 0x3cf63b58f3d0edd 0x63a7acc6650dc1 0xf7c3b54f5b80ca) (w 0x1acc3b54f5d8e4a 0x3d8639287689ebf 0x10e27b1c4830b3d 0x2b1c4284f6589ee)) (q (w 0x3d9e43f863890a3 0x14d4689800708c5 0x1de434f8cde9ed3 0x183c0e78cae99bf) (w 0x3dae1428682995f 0x2a7b6c66d0c91 0x3fc19f4f6f8942 0x3dce3138b849ee3))))) (q (q (q (q (w 0xfea7bac66b0871 0x261a1fcc3f9046e 0x1dd21fdcbcb1512 0x37f250fc621143e) (w 0x16044804a8982c2 0x11dc33d4bcb92d6 0x15ec2c0890c9bfb 0x245c2be89c68b03)) (q (w 0x163448445818b02 0x163447f4909934e 0x187423b8e3e934f 0x10dc27f4e3f9786) (w 0x24244d64f77886a 0x15f44ca49098b02 0x11cc62749ad920e 0x20dc2464f798ad2))) (q (q (w 0x1b6473786d69ef7 0x3df63ba8b151cdf 0x3dfe27384f91de5 0x15b437c80f71a89) (w 0x233a6a2c8d90a3e 0x11cc3a74f818ce2 0x18d416c4f838ad2 0x1e1442187749f0b)) (q (w 0x1fbc02982d69f0f 0x16e44198775091e 0x286c6c88611159a 0x28a43c286d70d52) (w 0x3e1c26684cf087a 0x14e45c87850bfe 0x25a221ec6b90edd 0x9ec34b483395b2)))) (q (q (q (w 0x57448e4a1b92ca 0x2f5c26f895a95b3 0x397a6c8c94d0136 0x2afc16b827b050a) (w 0x25843c286d91146 0x36445e184b5097a 0xc4c2824f87929a 0x1534393861d0472)) (q (w 0x1b7c4b38f870872 0xffc21482e708ee 0xff44ab8401126a 0x1d3c13886510e96) (w 0x6ec48e4f87884a 0x3e2e0ac815d1f13 0x6e27c6c16315a1 0x5744af891d1aea))) (q (q (w 0x3e3e0e38a3f02b2 0x5640ae85b31f11 0x3040e3861500d6 0x1ae3d987cf14d6) (w 0x2f5c4718f89946e 0x230c4b382e70efe 0x175430e4f919c9a 0x5744af891d1f27)) (q (w 0x1f447cac1c7147e 0x10842148f9112c2 0x259c3bf83fd12ae 0x2f5c7c3896b1186) (w 0x39341ff8401126a 0x11e408981549f23 0x257c21c816b0396 0x18742ea85e70bc6))))))))) (q (q (q (q (q (q (q (q (w 0x240448e8a370f9e 0x7bc0f381e112c2 0x255c21284291f22 0x230c4b3877f07fa) (w 0x24d45eb8f8712d6 0x393447183ff0802 0x256c5be895e9f23 0x3e5e0e7860d0c0e)) (q (w 0x5440698023007d 0x17dc2a780d382ae 0xc8a7ccc4bb1e6a 0x25727cdcbdf09de) (w 0x1f3c4308d6d194a 0xe7c480880903be 0xf144af8f9902ba 0x25b42e7891d0656))) (q (q (w 0x153c2f085e306d6 0x10941ff8f9b0a9a 0x8d41fe89570842 0x24d47cb8f91046e) (w 0x32962d984290802 0x2f5c18e8e6f12cd 0x21bc5168b151f1e 0xb9c0f58b4710ea)) (q (w 0x35b406989009adb 0x16cc21a85390a9e 0x35b6084815681a7 0x44c08c8a5312b9) (w 0x3e3e04d895a9cdf 0x39bc60181c909ca 0x7ac5a38875145a 0x17e423c8d6d1202)))) (q (q (q (w 0x10944b680d30872 0x255c1ff894d0842 0xd1411a896b07fa 0x100449a8f971f22) (w 0x2bf44b085b30852 0x34e25d8f87194a 0x257c5a3c5df1239 0x2402601c16b02ba)) (q (w 0x11e40898e6f02aa 0x24046b6891c9cdf 0x39bc6a781eb03ca 0x37a2737cf9708f2) (w 0x1b7448e896703ca 0x39bc79e8d030d3a 0x109417380d31806 0x3e441fe89570842))) (q (q (w 0x10a420089351f2e 0x329457e89610b66 0x11f450d40d39f0e 0xb5c266869d050a) (w 0x2c543f788430dae 0x300e39484389437 0x8dc58f84bd0eda 0x1dfc50d8774994b)) (q (w 0x255c173831d12ce 0x3e5c7c3896b07fa 0xffc4a6809b0852 0x258250dc401126a) (w 0x37a649a81ef0c3a 0x34c2148e6f8802 0x3e6e50289689f33 0x1f23e8c7d1038d))))) (q (q (q (q (w 0x3e2c4af84bf1a82 0x3e5c3e8815902d6 0x1ac7ca89608fa3 0xa1416b87f10f9e) (w 0x1ddc7cc87d112ca 0xc8c36e876f12da 0xb9c04d8a1b11c6 0x255c1ff894d0842)) (q (w 0x8d47c3896b07fa 0x24d47cb8f91046e 0x1ae06984290802 0x139c4b08afd1f11) (w 0xb9c47183231f32 0xff44ab83ff0842 0x3e4411b82351f0e 0x10a420089351f2e))) (q (q (w 0x25a23e8c06b12b6 0x3df44b64a1b944a 0x10e457e876f0a72 0x137c512c967194a) (w 0x1f4418e84e509d2 0x3e1c4b5842105ce 0x24d47cb8f91068a 0x256c06984290802)) (q (w 0x13a451247d180d6 0x2f5c6c8831d09ca 0x34c035895b0fa2 0x25ac7cb8f91068a) (w 0x100421089351f0e 0x1ae173842907fe 0x34e3a5854d0c39 0x53c1b181d70369)))) (q (q (q (w 0x1dba210c1091ada 0x10a6262807707ea 0x3bc23e8c2c11021 0x3f478448118a9a) (w 0x35061ff894c944b 0x31fa009c2590025 0x1df46d142598e3a 0x31ae3038c6a98ff)) (q (w 0x37ba5c6c7791719 0x1de45c34da38eee 0x180e3018e2c970f 0x301a149c2931e7d) (w 0x18144334c078c0a 0x33e63038cf890cf 0x3222648c60d1921 0x181c51f4c898c0a))) (q (q (w 0x144e3058512947f 0x3aca6f7c7771cf1 0x17fc7094e2d8c02 0x39e63c286149c27) (w 0x3d226d5c2371b55 0x1e246854eb38efe 0x33863c28ce09a17 0x202a46bc60511ad)) (q (w 0x1e1c738480b8ef2 0x398e0fd8e629ce3 0x283a778c2331f01 0x8142104a0f8efe) (w 0x2f863bb8be08843 0x2332606c6051819 0x183458c48cd8f0a 0x34363bf8d0c9633)))))) (q (q (q (q (q (w 0x39ea597c77d165d 0x175c37f4e7b8efa 0x18663bc86188dff 0x31c220ec7870839) (w 0x182c5da4c718f02 0x31163c48c44976b 0x326203cc0790851 0x17ec21744298ef2)) (q (w 0x14e3bc8052885f 0x2e605c80050175 0x2ee09880070269 0x31f2098c7851849) (w 0x17fc26641358bd6 0x31f62ff8e78984b 0x233264cc77f1a7d 0x18145f348cd8bfe))) (q (q (w 0x329e3068ca697cf 0x356269fc77b1b05 0xbfc20e4d598efa 0x326e3c38c9a883b) (w 0x1e2519c7791465 0x1dfc69b40798986 0x14e2fe80529a6f 0x2ea6c1c3bb13dd)) (q (w 0x133a107c20f0442 0x17f62fe8441011a 0x1eb63c887ad0139 0x39e64e481e51265) (w 0x3c2646c87330df5 0x3d260028007031d 0x16b27bec3cf165d 0x189c62d4f818b66)))) (q (q (q (w 0x188431d4c5b940a 0x3e2624d8b9a9f0f 0x3ade01786431d6d 0x1a3403382bb0545) (w 0x3e462418c109f17 0x27427cac4b50949 0x1c027cbc9a30882 0x21fc2674f998a0e)) (q (w 0x19246a3867a90ff 0x1f5440083789f3b 0x274432989e086f3 0x1a44033829e93a3) (w 0x1f841204f9f8d26 0x221e44386609f43 0x1b2a7d1c3c51b45 0x1e327d2c6931976))) (q (q (w 0x1a1a7d3c005093e 0x15242b64fa98906 0x3eb6547875c9f57 0x1a1a7d7c47b0081) (w 0x2dec6e5488d911a 0x28bc0614fb18d82 0x1cc62a48730945f 0x276e4ef870513b5)) (q (w 0x25727d9c70512d5 0x194c39f4fb59796 0x385605a8e149f6f 0x310a7dcc5270df1) (w 0x45c3cc4fbb8a4e 0x3efe0c185ae9f7b 0x1d2a7e0c4a118f1 0x2d245c64c6798ce))))) (q (q (q (q (w 0x2c545c64b49970e 0x3f166fb882a9f87 0x2a527e3cb7b0ed5 0x11dc3a74fc98e1a) (w 0x3f3617a88de9f97 0x3e027e7c47d0b61 0x23046d14f818a0e 0x327c3ae4fd18eee)) (q (w 0x218445f8c9f8b3a 0x2a7e9ca37142a 0xe2c3a54e1b9c36 0x2fce5f9876c9fab) (w 0x1d8e3a487630dc1 0x1c8c21c86bf1e79 0x3f5e3a7866f0e96 0x28fc7ecc15d1249))) (q (q (w 0x29d47eb4fdb838e 0xa140ae892a9fbb 0x1f24403839d073e 0x333c3314fdf9fb6) (w 0x266424189b0999f 0x3f660b58fd89fc3 0x3f7418c86710ec5 0x392672487639fae)) (q (w 0x1d8a7ebcaa30c39 0x2e846214fdd996e 0x1b843a28dca9743 0x3f741f683150ec6) (w 0x3b9c4ab47459c92 0x372e3c08d808ec7 0x6fc0dc805700f9 0x39263c08a1c80fb)))) (q (q (q (w 0x3b9e0b0816b1235 0x25727eec15f123d 0x24d47f1c9010232 0x2594790895a9fcb) (w 0x79c0f588ee9e43 0xb5c51c8a3e9fcf 0x16343c086109fd3 0x1a7423e86849fd7)) (q (w 0x3fa60448fe89fdb 0x2a9a775ceeb0fa5 0x1de43ba4fef88e2 0xb5402582a89fe3) (w 0x2d442b64ff385b2 0x3fd619c8d2896a3 0x1062789c2971e25 0x13143654ff785e6))) (q (q (w 0x3fe61a98230898b 0x4ba7fdc66d0709 0x3ff600480050702 0x6e40da80770bdd) (w 0xbc404489fa9fff 0x1d2c71f874ea003 0x11e4064803e9c7f 0x2e0c470898ca007)) (q (w 0x4016521896491c3 0x401e4148e010829 0x30e6414877d1871 0x2772804c26d0641) (w 0x3daa805c7870f06 0x3dc2b6500d8d3e 0x404622084cea01f 0x3fa271bce370b3d))))))) (q (q (q (q (q (q (w 0x17044124fe9850a 0x342e1bb8d0aa027 0x22ba5e6c3c91799 0x170441550159bee) (w 0x405438850178b8a 0x1c0c708501586a6 0x40662c486169c23 0x3c72809c5c52025)) (q (w 0x317a78ec7050e1a 0x98c4434c5f8492 0xb5c00b8242a037 0x3aec308501d85aa) (w 0x3f0e7e188189d77 0x335a80fc06f0369 0x1f7c80e4cd78306 0x10c005501d8f26))) (q (q (w 0x2d9e2968b66a043 0x1a0a811c4b30d5d 0x162466d502596d2 0x59c3c550278b06) (w 0x3db61228f6ca053 0x1edc356502b8c4e 0x1a7c8128ff08d5b 0x391e72387d28f6f)) (q (w 0x32e630081f11971 0x13ba249c4930d2d 0x1b62816c61d0bc6 0x19fc2cf502f85fe) (w 0x1c0c65950318ebe 0x2b8464f4cb38a0e 0xdfc3a54c9f958e 0x2b2440450338e36)))) (q (q (q (w 0xf140ae85c9073e 0x353a81ac77b0c02 0x1dec300816b0b72 0x40e63348f1aa06f) (w 0x324481dc85d180d 0x40fe68e8ac0a07b 0x394a21ec43d0871 0x14fc38a50418b76)) (q (w 0x410e38b876c8e2b 0x198a822c77f1f6d 0x411e31d863f08d6 0x1e4c814c1632051) (w 0x412e2c48610a093 0x2d3a5bcc28516f1 0x1c54377504d8e46 0x1c1c37547158dd6))) (q (q (w 0x413e43c82310c46 0x414604a808f0f2d 0x1d2a829c71d0ed9 0x28e416b5055870e) (w 0x16e40b58c9e9473 0x2d640318b9aa0af 0x2ad482b50598d36 0x120c635505782d6)) (q (w 0x10c442c858ea0b7 0xad41608696a0bb 0x3d962788f64a0bf 0x37e2830c2850739) (w 0x37e61d0839d01ca 0x418e1b383630ed5 0x28c2832cd1d1e79 0x150c3894a3186ea))))) (q (q (q (q (w 0x1ac2389c73f0e86 0x12bc3584d099a12 0x12bc44a86b0a0cf 0x341627b8d04a0d3) (w 0x28fa835c2f31ab1 0x4144744506d8136 0x2dbe2418b6ea0df 0x1872838c4f51545)) (q (w 0x1d40df50738446 0x24bc3828932a0eb 0x27842dc89ba925f 0x41e621d864ca0ef) (w 0x5ca83dca4b12d1 0x259a0b9c7910f7e 0x238a83ec2390ce2 0xbec20d507f85e2))) (q (q (w 0x420e2dc875ca103 0x24f2842c6891eb1 0x1d3a843c6f50dee 0x3d62844c4390cea) (w 0x2592845c2c5057a 0x423e2cd908d8906 0x2372848c77b12d9 0x19944b350938112)) (q (w 0x11ec01f509592c6 0x42662878cf8a12f 0x19325ecc15f17b1 0xce44b4509b8cda) (w 0x427604a8e808673 0x24d284fc08b1625 0x15cc4804f8f9f1e 0x428604d81c88ae7)))) (q (q (q (w 0xbcc4f750a38232 0x1c941c0874aa14b 0x124e35c8492a14f 0x42a643085590b39) (w 0x42ae38b8bd30471 0x1b626eacdd50d21 0x1e3c3dc4a299452 0x42a4655411f823e)) (q (w 0x2f623dccbe3146e 0x16542b04bd98b76 0x28dc5f18cab10aa 0xbc404687ec8b2b) (w 0x41fe83f8418a153 0x1a5a856c2f30dad 0x17d463e50af8942 0x38a463e50b1a15a))) (q (q (w 0x23ec2dc88eca167 0x24b41e789dea16b 0x42e63c58890a16f 0x20aa2b7c4630add) (w 0x3afa2e1c5c70b86 0x5ac3dc45c7945a 0x42ee0b58caa8f73 0x248a85ec32b1879)) (q (w 0x1d3a85fc99702c2 0x59441050c18cca 0x43163e78ebea187 0x9863c582610f25) (w 0x6ea863c5b71b01 0x41c00550c980ea 0x140038194a197 0x433e41c896ca19b)))))) (q (q (q (q (q (w 0x255a868c3b50591 0x1dc0db50d382d6 0x4356391874a80ef 0x1d3a864c3f32191) (w 0x6da86bc4390cde 0x3fa286cc5d90216 0xfc40dc4fe985e2 0x25544eb50db8212)) (q (w 0x41b6836895692ab 0x3cb286ec3bb11b9 0x8e486fc6bb07e6 0x42963c390a4a1c3) (w 0x39c3c887bf02e1 0x7ec10188dc82e3 0x167c285859c8f23 0xe0438d874a8a17))) (q (q (w 0x1efe2a7814e8b3f 0x438e4ce869f133d 0x55a872c1fb1239 0x2d244b250e78216) (w 0xe243368748a1d3 0x1e240fd8d828e93 0x1b8416288cea1d7 0xdec3cb8802919f)) (q (w 0xfdc16181b69007 0x1bec07f8a58a1db 0x5bc3cb40ff8df2 0x36c478150ef82da) (w 0x1ae46ea4db18876 0x1fdc8444dd58872 0x198e6688662a113 0x3192878c1e51241)))) (q (q (q (w 0x16ec6034c65850a 0xa144468c6aa1e7 0x5a424485a0911b 0x43de5478758a1eb) (w 0x218a848d09112c1 0x43cc0f285c78b8e 0x120c0af8b18a1e7 0x25f47db897ea1f3)) (q (w 0x29dc75f50fb92f2 0x7bc46e4a778b76 0xfa479850fd83ca 0x92c7ce50ff846e) (w 0x3f367e68946a203 0x440e4be828513a5 0x237a2e3c5c71911 0x24da761d0fd1d86))) (q (q (w 0x25f287ec9710136 0xbd44744ee99dd2 0x5746485105933e 0x44260f28c12a20f) (w 0x2372885c1e1124d 0x3bec17a88e502ba 0x244c100898ca21b 0x7c40f58904a21f)) (q (w 0x256c836895ea223 0x7c410088fea0db 0x15f408c8594a227 0x44563598e088b2b) (w 0x445e483858d1341 0x4ea88cc58d12fd 0x239209dca2d0f6a 0x4464481511b8112))))) (q (q (q (q (w 0x241c77c8bdca233 0x268c04d8ebe97bb 0x7fc47f511d9266 0x7ac46d511f83de) (w 0x1d7a88fd11f11be 0x43a890c9a321c6 0x43e0da81bb0a9e 0xc4e10d83130859)) (q (w 0x448e77a8ef91955 0x27d2892c6b31f3d 0x1a62893c603156e 0xae403d82c7094a) (w 0xc4e1f583128573 0x239234cc4bb0bdd 0x71404488ed02d6 0x202c49151298392))) (q (q (w 0x260414289d89017 0x20c624f8830a257 0x10b2896cdfd1ba1 0x1a6a897c3d90436) (w 0x285459b5131853a 0x43f40b58996966f 0x43f60e481c50136 0x2cda6f0c3ed1bc1)) (q (w 0x15245fa51338ca6 0x1db43b7872f0d86 0x3eae7d5872ea26b 0x10b2160c2c10645) (w 0x25d289bc21719b2 0xde289cc91f02be 0x1a7434b437984c6 0x28a63298a28a277)))) (q (q (q (w 0x44f660989f51249 0xb5a89fc69f11a1 0x2e1c4db4a5794ae 0x35c23c8040a283) (w 0x3ebe13b8fae8083 0x1312010c0212005 0xb2c47044c5858e 0x400e304901091c3)) (q (w 0x40ba78fc6051e3d 0x17ec82050118f0e 0x41063009108a05f 0x28d287ac60721e9) (w 0x17fc80c4a358f0e 0x412e3c0904aa033 0x3ec2581c5e11605 0x8548164fb1846e))) (q (q (w 0x428e30490a2a05b 0x43e2800c1ed2001 0x44347e650f983c2 0x18063008d4ea213) (w 0x32e26a7c7851c55 0x79481a4cb98f12 0x2f662fd8bd89c57 0x29da77ac60d1de9)) (q (w 0x1dec5f14a778bf6 0x4ee0f3813aa06b 0x415a75dc7811d75 0x1e1c6af45fb8bf6) (w 0x3b0607a8ec09abf 0x412a80cc7812031 0x1dec84145ff8bfe 0x3d8e3028f62a097)))))))) (q (q (q (q (q (q (q (w 0x30e2581c71d1605 0x1e148594c39877a 0x420e3c390aca0af 0x42c245cc7791171) (w 0x7945ec50ad8f0e 0x29de0f28a7697b3 0x17ea285c6050a15 0x10d428145fb8ef6)) (q (w 0x151c21b84a68a07 0x2702253cb2d0a66 0x1b9c34346058d3e 0x42ce42e8e52a163) (w 0x2372886c1611265 0x78475f514383ce 0x26f44998089228b 0x23fa8a3c94b11f6))) (q (q (w 0x77c4964c17982e 0x77c8a15149928e 0x1f3c7ed5143982e 0x5844d9514b946e) (w 0x15ec4bb514d9252 0x28b47ed497392e6 0x38360018e0ca29f 0x3b0c477910b1281)) (q (w 0x27242bd89ae9d87 0x442e8a48912935f 0x45264e682f511e1 0x23d2662c43b1989) (w 0x45464a38efb1922 0x2a041cf8ca11ca5 0x89c8a84ca1900a 0x3c028a8c1dd0426)))) (q (q (q (w 0x9ac896515399b6 0x28ca6e8cdd11dc6 0x149c2d44a3385ea 0x45560ae839ea25b) (w 0x2ef42775157878a 0x324e0ae8c92977b 0x3e8a69dcd3b0871 0x17445df4fa38b7e)) (q (w 0x235463645d18b9e 0x1f840008242977f 0xd2412a87d5149a 0x31941d082db055e) (w 0x3192000c2851486 0x7cc46f51598656 0x7ce8a18c171236 0x25fa5eecbdd1275))) (q (q (w 0x2a0c7b1497392e6 0x305e0b085bb18fa 0x45428a1c1611ec5 0x7bc60c5151843e) (w 0x44448898938a2b7 0x444e0ff88e6a223 0x25f448983bd1a15 0x1bf2685c98d13be)) (q (w 0x126c755515d8a9a 0x458610a901ea2bf 0x458e4b890bb132d 0x16bc28385b318a9) (w 0x28545244c558b62 0x444c482516585e6 0x459e1798a28a227 0x24e28b4c49b1861))))) (q (q (q (q (w 0x147c37e50f1a1e2 0x45b610a81b4a2d7 0x43c40fd81f11235 0x260c0f8893aa1e3) (w 0x45c62ef85aca2df 0x45ce4c481f11285 0x6f28bac5b91b01 0x177c498435f86be)) (q (w 0x45e604b8beaa2ef 0xe428bdc8731e3d 0xdd484048b19162 0x2d7415b8fb0a103) (w 0x204c513517da24a 0xadc8924a27942a 0x1c1469e517f96ba 0x40fe3b3903ea303))) (q (q (w 0x248274cc3611d31 0x29328c1c9930b92 0x1743c65185854e 0xd8c1fa518780ca) (w 0x3ec07e8700a313 0x80c10088daa317 0x463e46a85eea31b 0x1e4449081f911cd)) (q (w 0x201c1de85fa83f3 0x2fcc1fa876c8f23 0x464e5be81cea323 0x10e46de84bd1e79) (w 0x18aa6dec1cf17be 0x126c5aa8c3108ba 0x125c2d75195800a 0x45ae38e916aa32f)))) (q (q (q (w 0x46660e7851f1541 0x1dcc329837719e9 0x467638c8bb0a337 0x2a848cfc51f0ad9) (w 0x280486e88e4a343 0x3c9c2b64a01882e 0x2e9c2d44b899712 0x8dc1629134974f)) (q (w 0x2fd428e8b6d0d8e 0x16a2363c1cf0ba6 0x61c3ee4f27892e 0x26844ff8906a1bb) (w 0x2802304c6091336 0x61c8cb49ff8ee6 0x44d623984629403 0x25c2793cf2717e9))) (q (q (w 0x455e49d892322ae 0x32328cbc51d1541 0x18344ad51a38a3e 0x32a45fa460d926a) (w 0x2db425e86c69953 0x182c49a46c797be 0x2d442d6460b92ba 0x24048cd896296a3)) (q (w 0x2e9c30651a592ce 0x182c30681cf232e 0x24d4303895e8c17 0x2a52305c60b0c0f) (w 0x2c0c55051a78d46 0x32a28d4c4e709b6 0x73a5d3c527174e 0x182c30691ab953a)))))) (q (q (q (q (q (w 0x18363b988b48c17 0x23546368e0b197d 0x181e3058606916b 0x46b62d7860b83a2) (w 0x25944718e7112ad 0x28ca8d7c96712da 0xbfc8cd4a33811a 0x258c47189012337)) (q (w 0x7748d8c96712d6 0x181c10989590422 0x7f447e51b3839e 0x3f0c76f51b591ba) (w 0x23f44958edf85fe 0x3f0e496893311ba 0x181c2b681cd0b59 0x182617f8608a36f))) (q (q (w 0x46e60fa81fd11b9 0x25648ddc4010c0d 0x46fe2038606a37b 0x276c4ea841d1371) (w 0x107649787051e52 0x24a434f86530c19 0x2cbc1e790b71256 0x4ac702441d883a)) (q (w 0x1072497c6070c1b 0x24b44ef89b70b7e 0x26e649688f503ee 0x2372497c92f0015) (w 0x2cbe79488fb1efa 0x2e26303812b1711 0x181c22981d50ae1 0x42de17f8b489e53)))) (q (q (q (w 0x2e1a597cb2f11f1 0x2e1c4b351c1879e 0x47167728aa6a387 0x35ea8e3c4050c0d) (w 0x47263038d7b88b6 0x259448e8b2512ad 0x238c8088966a397 0x25f48e08980a39b)) (q (w 0x3bc28e7c91f12f6 0x385c332864904ca 0x47466bc86068c93 0x73c8e9c20d0c39) (w 0x147c62751d58c0e 0x1d3a8eccc3523af 0x315c33287270716 0x30ec3b8472798c2))) (q (q (w 0x18745ef87230856 0x4664646442b839e 0x73c46a8aa0a333 0x272a8edd1990c52) (w 0x476c5dc51dda336 0x139c4dc89dca3b7 0x26e60e78bb909d2 0x274476f841d13ad)) (q (w 0x26e459782ff19ea 0x139c3b985732372 0x4e40e78bb909d2 0x37447418e9b083b) (w 0x139c30391db0c5a 0x2ee40e785b309c2 0x240455e8d00a3b7 0x2ee40e7860723b6))))) (q (q (q (q (w 0x2ee40e7861b1536 0x3b7c8ee89d6957b 0x1dcc17f8cf513a2 0x238c8edc1390ae6) (w 0x13a427381dd12ce 0x84c4ac81cf1772 0x2af40e786071672 0x18728eecbb92332)) (q (w 0x77467a51df8426 0x15cc32982ff1672 0x245c48788db1226 0x181c3b991a1024e) (w 0x46640e784e909ce 0x47848ef8958a3c3 0x2ee40e7860723ba 0x16fc46e51dd957a))) (q (q (w 0x10748ed88ed11f6 0x181c0ee82091372 0x15cc0e78bb909d2 0x374455e861d0272) (w 0x2ee427391dd0c5a 0x477c0e7441d839e 0x83448049b98c0e 0x107430e81cf0c0e)) (q (w 0x2af40e789b912b2 0x476e8d481ce883b 0x47760e78ea91771 0x25ac4b1919b11c5) (w 0x73c5dc84e923ba 0x18b46e8890103ba 0x47545dc84e723b6 0x18740e78abd083a)))) (q (q (q (w 0x256220ecabd039e 0x257455e841d1372 0x3a0c30e441d955e 0x466e59a81ce957b) (w 0x151c2a68c8d1761 0x18b42038aaca3b7 0x2ee48e486072332 0x476c5d4856c955b)) (q (w 0x2ab45d885490c0e 0x73c55084e709c2 0x136220ecbb9083a 0x10744ae4aad8952) (w 0x1474654441d955e 0x73c20e861b17be 0x2e5465451db92ce 0x10740e78fef0a4e))) (q (q (w 0x477e5ca861ca3bb 0x478e0e791e189e6 0x24b447a81f71ef9 0x16cc2e785d509de) (w 0x478c4b351e5839e 0x46ba8edd1db083a 0x181c10891e383ba 0x181c20286cd039e)) (q (w 0x3b7c48a51e7a3b6 0x275a47bc8f713aa 0x2cbc7be8edf0e0a 0x15cc8dc8fc311ee) (w 0x13bc2388d1f1202 0x16cc2e785d5172a 0x1b3420e8607039e 0x479c59c91dd23b6))))))) (q (q (q (q (q (q (w 0x23de4b686071d36 0x32a4293851d0d8d 0x10740e788f70ba6 0x16ac0e691928d8f) (w 0x14742b6856909a6 0x138426d86070872 0x1b1c47bd1ab039e 0x3fbc6d646c7883a)) (q (w 0x24560e785d3172a 0x12d427f87270871 0x313c2b681cd0b56 0x8444dc91d511ee) (w 0x73c30389150c3a 0x12d48d6861c839b 0x36b40e6851d0872 0x107448a8ba70c5a))) (q (q (w 0x181a0e6c1cf0d8e 0x1b1c48a81cf1752 0x19dc3a74727883a 0x8cc005838b23a2) (w 0x3cf43b4836907ea 0x16bc25e8a010312 0x1c9c5298b9f19ce 0x10ac6548f770a52)) (q (w 0x18741048211039a 0x23dc48a91d51372 0x107430381cf0d8e 0xda61e790b6839b) (w 0x2a5c215c1cd178d 0x12ec0e7841d0b9e 0x73c754842a8d8f 0x23de5d289008e4f)))) (q (q (q (w 0x25944718edf1201 0x13a48dd89590ae6 0x275639381cf0856 0x2752500c79d0829) (w 0x27564b686c723aa 0x27f44b5877311ed 0x15cc4ff895d102e 0x774104820d0312)) (q (w 0x26e430e8ec512b2 0x2edc55087030a92 0x13a4270872713aa 0x1b1c21584db09ce) (w 0x73420e8607039e 0x13a427391e28313 0x46ac59c81cf0856 0x2ce20e6c41d0856))) (q (q (w 0x10ac0e7841d153a 0x181c0e689590426 0x339a0e6d1c7039e 0x62426d84e709c2) (w 0x10ac20e81cf0ba6 0x28143044189839a 0x26ac47591b912ba 0x13bc7f7847708e2)) (q (w 0x24040c48b9517be 0x7360e785d50b9e 0x27744ef89db23c9 0x10760e785cf17be) (w 0x9e411d82d51299 0x46fc14c8239064a 0x43413d800b06d6 0x14a409686970686))))) (q (q (q (q (w 0x181c2b48a530b46 0x11dc5ef840b0312 0x13bc5ca847908e2 0x3b1c0e785d50b9e) (w 0x206417f8a09162a 0x46e44ff8b2f1026 0x16cc3b984ef083a 0xfe41c785731202)) (q (w 0x173c39585d50816 0x2ee40e68bc7039e 0x24545e3410da37a 0x24ba086c10d1772) (w 0x62489684a11f76 0x7360868bb9178e 0x3ca43058ef70871 0x107628e8189039e))) (q (q (w 0x46dc28e8bdf2366 0x73c5e3810d1772 0x10ae08681cf0c3a 0x10741fc851d1b79) (w 0x18746d68209236e 0x2f1c0e786071372 0x4345dc842b039a 0x25aa086c607080a)) (q (w 0x254c8cd91b9234a 0x139c30d8901237e 0x4348cc81cf09d2 0x46820e6d1bb12b2) (w 0x187430381cf03aa 0x73608681cd039e 0x46640e6919d1541 0x73c08684e109ce)))) (q (q (q (w 0x2a842918c86839b 0x6240e6895d155e 0x2c7a0e6c1cf021a 0x30c434d86910532) (w 0x15c422c84d30c56 0x62430391bf03aa 0x73408681cf09ce 0x32fa20ecaaf12ba)) (q (w 0x2c646849f0c56 0x2e2430e91c90a8e 0x139c26d81891542 0x43420e842b839e) (w 0x1076557895d039a 0x2c059845d16a9 0x18ac5ca90dd1d56 0x73420e849b19da))) (q (q (w 0x139c26d81890c0e 0x10140e7810d09c2 0x151c680410d8c0e 0x181c1068bdf0c3a) (w 0x2f0c21c41cd839e 0x8346808a530a3e 0x181c5548127039e 0x2f0c5de84fe883b)) (q (w 0x49c0e6841d1ac2 0x181c086820d1552 0x475408641cd839e 0x10745298b94883b) (w 0x43430381cf024e 0x5541b28110883b 0x10745e34111829e 0x468421541cd839a)))))) (q (q (q (q (q (w 0x434106895d024e 0x10760e781cd0c0e 0x73420e8b7d155d 0x181c0e7810d041a) (w 0x73625e8690821b 0x46dc2d7851d173d 0x181c59c81d103aa 0x2f1c0e7810d0ba6)) (q (w 0x2a640e7441d9772 0x46c2215c41d021a 0x73c20e84e909ce 0x2ea40ee8eed0fee) (w 0x10044ac8a9b1542 0x434303842b23aa 0x25740e7841d09ce 0x74430e442b955e))) (q (q (w 0x10ac24d85d30b5e 0x181c0c4810d083a 0x45ec7b1410d839e 0x6264ba897112f6) (w 0x73e3bf877713bd 0x27644d18f631379 0x107688689bc83a3 0x4012215c4b70945)) (q (w 0x29ec20988131412 0x45044da441392ae 0x46e40fb88fc8947 0x104e2b982f10826) (w 0x2b840e8859d0945 0x1f620e8c10d158e 0x39ec153884b04b6 0x1d7429f851918fe)))) (q (q (q (w 0x942b84519882e 0x1de47c846078052 0x260c4c986098d3e 0x263449089851316) (w 0x18244a3460b821a 0x24fc49d89451236 0x3a428c4609821a 0x7461d081d1073e)) (q (w 0x14664ad8c9111c5 0x1b1e4ad808b11c5 0x1c9e3bb877913b9 0x1dce0f681e311b9) (w 0x241c485869f1f21 0x18240ef910b1222 0x57c0c448eb821a 0x62649b8975123e))) (q (q (w 0x42ec589808b11d9 0x2f9c4a248f7821a 0x458a48ac93f1276 0x167247bc10d11ee) (w 0x2174497c10d02d6 0x178c5ef49ab93ea 0x275630384629373 0x290a4edc5030d31)) (q (w 0x166c4318abf1e5e 0x25944af810d0906 0x24347f3894093ff 0x45bc4cc4a97a23e) (w 0x27040f8898a9553 0x2cbe0f88984955f 0x293259cc20311e5 0xbe41a38b8981c2))))) (q (q (q (q (w 0x105c4fa839f04b6 0x207451687a118fe 0x5ac1de91211196 0x24ec4cf89971306) (w 0x2a3c5c34b9f87f6 0x3f844a083bd18d6 0x261c4e189b11382 0x2cbe597893e974b)) (q (w 0x470a5d3ca811ec5 0x2ee67b18a81117e 0x38da305ce830c15 0x2ef608684831dce) (w 0x248448281df1271 0x32a60f488fc978f 0x38da6dec8eb0c12 0x3b1e0868161078a))) (q (q (w 0xe645c34edf8906 0x218445f86851ec6 0x3fc451b8a1516d2 0x3bde086869f0ef2) (w 0x244276dcedb1309 0x2632794c98b0402 0x35c230cccaf0c32 0x1d7c12d853f0d4e)) (q (w 0xef473d8da12096 0x2e1c34f88ba8a7f 0x166c30c853f131a 0x21d440e8f630906) (w 0x2b1c43488891502 0x14fe086861310d6 0x128e4c283bd0945 0x18664d18aa9173d)))) (q (q (q (w 0x2e7e4db905b128d 0x2a0424188bb1ec5 0x2a3c64448bb9112 0x26044bd891f239e) (w 0x43485e8fd2995f 0x130446a85f69e5f 0x24727becd490c4e 0x259424182851d8e)) (q (w 0x3e462d98407129a 0x257a7e1c4f911d9 0x38da7c8c95b1f22 0x1074895848314f6) (w 0x3e444ec89bd1326 0x101c4a6895b0b66 0x10044dc810d0726 0x151c30d8f2a9f23))) (q (q (w 0x3cd47f0cf7d189e 0x2fea7c8cf911372 0x247451681e31922 0x3b9c7b18863126a) (w 0xa145de4fe792ca 0x16cc7f3895a977b 0x3f6a7f3c9591f22 0x3f6404d8b25150e)) (q (w 0x3f9c4af4b25821a 0x24c43bb8c2e9fcf 0x3d8c1428ae11d8e 0x25940868ee70906) (w 0x412e8ec8bde9d8f 0x16cc79a895b1d8e 0x3e447f383ff129a 0x2c940f08fc29d8f)))))))))) (q (q (q (q (q (q (q (w 0x3b1c49f89b5124a 0x256c7f383ff129a 0x13e447d4b259f22 0x252c0f18c911d8f) (w 0x3d8c4318a2d1266 0x451a7e1c5b313b2 0x264c1ff894d09f2 0x3d8c4318a2d1f86)) (q (w 0x2c944ec89bd083a 0x3f847c885b312b6 0x2ad464f441d9e6a 0x10764dc841c956b) (w 0x2c9621984350bdd 0x10742f9820713b5 0x1a1c64b859a993f 0x2014241828520c2))) (q (q (w 0x325e08688891502 0x75c19f835d203d 0x15342b686fd0016 0x17bc5d085470a9e) (w 0x183459285f30976 0x327c1c9841d13b6 0x2ce659c89c0993f 0x31d6086808d18e9)) (q (w 0x463448681fd11dd 0x3e462a38698921b 0x15b432081231da1 0x21747b14fc38ad2) (w 0xe7c3cf88089fc3 0x1bf449a832b02d6 0x12ec2f785470a9a 0x4341de83fb0b66)))) (q (q (q (w 0x18a446a86988f3f 0x107464f879e9fcf 0x32e456387388f3f 0x1ce60868c2f17c6) (w 0x26c264fcc9f1269 0x13048c7501f965e 0x2ad282dcd490c4e 0x2ad64098815100a)) (q (w 0x258285bc10d1b01 0x1e7c64f90bd83e2 0x1e7e4af8959083a 0x24d2633c36d18cd) (w 0x187c5df50bda17a 0x437661a8698977f 0x218c55f87a10001 0x25944a68f630136))) (q (q (w 0x18bc4ad816b07fe 0x24ba000c6e30b66 0x235463685071812 0x4342d980010c52) (w 0x3f9e86e8fe68003 0x1e7c20e8c9f0002 0x47f38af48003 0x151c6274001883a)) (q (w 0x2c9425d85ef0f3f 0x10740008af5a0b6 0x1c07b856e8003 0x15be2a38fc2883b) (w 0x64b6800112bd 0x1bf43a5841d14b1 0x448220ec5470a9a 0x3bda64fc983077a))))) (q (q (q (q (w 0x24b44958ef78906 0x32d60868cb49f87 0x15a42f185e71dc9 0x3a0c2338d5e9fcf) (w 0xe7c708875c9abf 0x2b6c21d8f1e9c23 0x2e1c28388bf0ad2 0x259c4b2910b996a)) (q (w 0x256c1de85b30e4e 0x2304251510d92b2 0x439385b3221a 0x58479744a3821a) (w 0x2f9c4b248c1878a 0x13fc23885690a0e 0x44363938a9309de 0x15a4283892f1229))) (q (q (w 0x179c27784ff08e2 0x23047e185e3221a 0x16cc6178ae112b6 0x43425180010e4e) (w 0x3bde77b8b9e922b 0x30fc0e5809b0519 0x20ac07480e30fd6 0x121423f83c31092)) (q (w 0x31ac49785fb0b06 0x251446685ff02d6 0x3bdc4e089d313ae 0x2b84535895b0802) (w 0x30bc51b8a2d0f42 0x1c9c37185550fa6 0x2da45b74849821a 0x16cc48a884896df)))) (q (q (q (w 0x128e4af84a30002 0x20745638d5f1245 0x16cc3e98c2f1182 0x260c4d0810d077a) (w 0x259a424c727133e 0x230448e49158002 0x357e00087270b66 0x25646ab8e4f1d05)) (q (w 0x1d7c3ae870d0e16 0x2b1c3e9881d0b66 0x3302385c10d185e 0x341e0868d211a0e) (w 0x1c2c727c3bd12b1 0x357c48a80010e4e 0x98c8778ff88e17 0xbfc8088cad200e))) (q (q (w 0x1aac4e784f511f2 0x3cbc3af875d1a0e 0x3a0c1de85e30bce 0x1c2c4ee89911262) (w 0x2b8456388451132 0x28dc50a88c1103a 0x1c9c2d987d3185e 0x43400084a31092)) (q (w 0x21260868ab48e17 0x31fc4fa825b1711 0x27540ed49159b42 0x49c10289d58ae2) (w 0xe4c4e189471a16 0x39442ff8960956b 0x313c283859b1ef6 0x1aa4355870d02de)))))) (q (q (q (q (q (w 0xbbc4a6416f821a 0x355c49c86d9080e 0x5ac55a816f0cba 0x3cbc3af875d02b2) (w 0x2b1c57087d3103a 0x226451b8a6b185e 0x34320b7c10d142a 0x3c0c2c18cdb0eaa)) (q (w 0x261c32988cd0bfe 0xf044c1898d1312 0x2264459816f077a 0x43451b8a1514d6) (w 0x49c4ea416f8e4e 0x8040ac8949122e 0x45d4797879103ba 0x197608683bd185e))) (q (q (w 0x2642355c86b18f9 0x416c0b789c70cba 0x16cc38585f3164a 0x128c33e80010e4e) (w 0x2a4c497891a82df 0x30bc46085f715c2 0x3df462785070a8e 0x439385b31e6a)) (q (w 0x1976086816f0946 0x141c385c92f1269 0x100474184710ad2 0x16cc32e8c2f15c2) (w 0x434000872702de 0x141c4978eac8cbb 0x2c940b785b3189e 0x197482d8c2f15c2)))) (q (q (q (w 0x43400087270946 0x3dd43a3416f92be 0x2ec2251c5e30bce 0x1c0c6f2465d9bca) (w 0x1d562838d4c8e1b 0x26723c8c6f1197d 0x3b7a405c99f1016 0xe4c4e9892d2206)) (q (w 0xdb40ee8e3e93ab 0x2754179900718fe 0x2ad61de88491016 0x32b65c38c97117d) (w 0x58485f892b125a 0x3df430583bd156a 0x192a55ac5b31e6a 0x34ec33584530de2))) (q (q (w 0x178c2f384a31d06 0x101c4a68ab50c97 0x245255ac16f0002 0x455c1d0834b0556) (w 0x1f143d0819d033e 0x248c46581e3145a 0x3b9c3048393193e 0x15bc79542ab877a)) (q (w 0xdb46d081dd1b7a 0xd2e1c9874b0e8e 0x22fc5408f6312c9 0xaac1a587030eba) (w 0x3b9c30583bd1092 0x1b8c2d98f351efa 0xaae55a816f0002 0x19ac22986f10c8d))))) (q (q (q (q (w 0x179c2518e831a76 0x5bc155834b8bc6 0x1d7458b88c68557 0x1d2c3a787030ca2) (w 0x128e179900706da 0xbcc61c836d0851 0x10a6871899f1306 0x29642b886410df5)) (q (w 0xdb46d0910f024e 0x1d74381874b0e8e 0x274c64b8813117e 0x101c4a6860d1386) (w 0x2eac3ae456f8726 0x205440c8ac7162a 0x25342b782f30946 0x32b44c544a3880e))) (q (q (w 0x253421484a3131a 0x11b44434429880e 0x184436882ef0947 0x22ec4348899171a) (w 0x26344c589870d3e 0xef41e083c31306 0x1cd4203894d0852 0x742214c10d0c5e)) (q (w 0x31f443a886b0f42 0x29ba0e8cc7d14c2 0x96c6b8456f821a 0x15bc6d08c7f1cf6) (w 0x1d74353853f0a86 0x2b24464453f8ebe 0x128a29fc10d0a7e 0x2e343088ce104be)))) (q (q (q (w 0x1a7c45d88691132 0x260c4c6898b130e 0x4341de83c10786 0x251c0f8853e8947) (w 0x14fe885898d0dc6 0x5ac0f8884903a1 0x1b8c4e9898b128a 0x338421d8e8c83a3)) (q (w 0x222458a8f1f0d02 0x1a7c45f88c715b6 0x7422b7c483170e 0x10a45d286190a7e) (w 0x18bc155905b0946 0x437185b30aaa 0x423a0e8c16f0e6a 0x1c0c3ae88bf1502))) (q (q (w 0x18a476885070cba 0x18344ad80010b66 0x4340e8839302de 0x2ec470587908557) (w 0x7440008f35189e 0x1e42214c2ab02de 0x141c540859b08fa 0x11c43ae8569117e)) (q (w 0x3a0c32e84a38e06 0x42d982ab0852 0x393c08681d102de 0x1c0c7d6892e8557) (w 0x18246278bb10a0e 0x3e62214c5b31e6a 0x2a041cf892f0656 0x232c45f816b0f42))))))) (q (q (w 0x384229fcc9f1276 0x218c54087a1117e 0x251c5cf816b0c17 0x3e0c70387008c33) (w 0x32d430c47918ada 0x5ac305892e8c33 0x1e442838619128a 0x18a42148e830a7e)) (w 0x74400083930b66 0x214c2ab02de 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,623995230935699306178372288571),(1,220453289410566),(9,1188999232510689289),(16,11275460745),(32,435805674616520401644369838214),(41,2535581004225035443403865492676622),(53,1581233),(59,66498483964537087903039633),(60,76472122120488911333630093),(62,544755279439118145865691332752),(86,113809185431598),(92,927837191354318991),(93,117658348617879),(105,1121520016569073824),(117,127242468005662085500534803),(119,8117414157133615882380),(120,116560246309013),(127,1099011914909302969),(134,95),(135,465519862336850895076083253388),(136,64078972100324597892792456),(143,3172948079714691530758),(152,13577312604388663763017),(154,9335146994218279608473),(157,1072084487061636896794769235982),(183,5111781311830104479823289367109691),(184,25087350714439489479065606),(185,27202970889757340920266758),(190,120407060603014),(196,4746623651378161915606844475752506),(200,981886983952629915),(201,1139534414675976345),(230,129207784546506),(231,138554572284025),(232,2810224687861446998638684243886644484666777659),(233,1139531115805270173),(236,9335146996416699236506),(249,711654513233231905),(252,864776900026572833),(263,963876433935130769),(280,222104838832168),(294,126456253759655),(300,1139544312226996437),(304,17229111589060411413045254),(329,1085496716369977517),(340,18438037404183536125165574),(341,23021360634794197006745578202798540653267803398203),(348,581900130816645208529855160458),(352,8855504605810728960144),(384,33851841631294956146851856),(393,869295894763380881),(402,1080969475564880016),(403,1139531116543705242),(404,8855301946026721869968),(412,102816485367922),(413,99517816004722),(421,75264598429085712781074589),(428,126034796609696959604080660),(431,66497856869826268782346380),(436,37783101309053562094067729),(444,3874104517194728964120),(450,136904768495785),(454,1116998273120755879),(455,136352328261784),(456,96718788228417968880746513),(468,1139540462862295195),(508,1135012671898730652),(509,138553499058305),(521,343045836670719711665962086699039463710734),(526,5050921699689747687489255411089594),(528,6678437513345541177480),(532,188590986420592860289039683724959363593010884991483963),(533,1053963823470985419),(535,174243681666147888533857810186315397447712),(536,216059672625224),(542,9335110968169972957372),(547,25995004526041467670028294),(548,136903493353653),(585,1139539912234213546),(593,188591169208671299313517359481182201953398509561143356),(595,599233709255209296722970951818),(610,138554573168781),(619,1121528813870399654),(631,15101231249),(637,130307766091982),(640,131956429406352),(641,123159598186640),(644,27506272503542194532073478),(645,856689267197407851383156326406),(649,12618090908207934595091),(651,916177787583101432530488442964),(652,10552465430852086784026),(695,4685546137609459657245335354990652),(697,136349642924089),(699,1824024375511933004),(704,1117015863091470423),(714,316941969976580766386052390937),(719,136905506594969),(737,1837521980522823709),(739,309517351944682983435171766286),(742,37480131907821365445066780),(744,132506252452059),(761,1135030266232520860),(762,3023201),(765,8458542304514273450104985848602655),(766,100949106403997718168330257),(767,12987052816778924777545),(768,38689205310367193228328982),(769,12618090910408166268950),(770,8634085101539662078048),(771,14429577351),(772,4868357726708844398926162876129310),(774,133605092483219),(802,124807925784691),(804,76171514199766513923932334),(805,616567590331070159102563172509),(814,136905574187238),(815,7627077366491404415415201427030088),(817,297139463225581012236298698758),(828,9150670557827942449320),(842,8670987641972487217325),(844,1135030266232520916),(853,15348200029416728420384),(854,33853944816841031007174696),(855,37480722275689318188646444),(862,118211795427475),(867,113259361591311),(868,623996742093032377854448730280),(886,1878064824006098994),(895,9335147000265996673211),(901,12765858518331776712763),(902,16711753845),(905,7627107077052457967525339045756980),(906,921139219441970303187357696050),(915,136355549028477),(920,1135041812513841332),(924,2596457950850820285393709006323743),(930,139104932995265),(932,1121530463137374361),(938,14430052435),(945,128655343083563),(953,702640711069343775),(954,28455207006),(965,213856219643910),(966,8486466158039661658246),(967,216055242899462),(968,75264598406562216347771066),(969,213308745809960),(970,220457719136328),(971,222652312666118),(972,224851335921670),(973,224853617901608),(974,3023169),(975,8486497687635838484680),(976,3547451),(977,2596457946921700691196017059119164),(979,3318025),(980,3350797),(982,23575750664013640577925126),(984,3481873),(985,3514641),(986,3547409),(987,4612194984015730294826),(988,2596388618048186549767325564010527),(990,3547417),(991,8154420235271450837128),(992,3416349),(993,3514653),(995,3023135),(999,3514655),(1000,15906717873),(1001,28992077918),(1002,216057524879400),(1003,3187043),(1004,220455571390504),(1005,3187015),(1006,990912328437547147),(1007,3186983),(1009,25390246441290881143463942),(1010,3186987),(1011,32038452888361113923944458),(1012,164378196393990),(1013,3350827),(1014,316932297315451575566866841614),(1015,3481903),(1017,38689795660229544629288974),(1019,1139547611030405333),(1020,3186995),(1023,3219787),(1025,297122838540062315287765139462),(1026,3383611),(1027,3416379),(1029,39881586467473179582635451739483267098),(1031,3350845),(1032,134706416558269),(1038,3547457),(1039,218258695880776),(1040,3099395317538511470598),(1041,3318091),(1042,222656742391880),(1043,106115288629401),(1044,11806479192865622130736),(1045,224306009833544),(1046,1090000867430719627),(1047,179775788908616),(1048,1058459725174284427),(1049,1062978720179241074),(1050,38689205292378633242099729),(1051,181972664418344),(1052,563003285842886688),(1054,3023183),(1057,3481935),(1058,3514703),(1063,3383639),(1064,3121495),(1065,3449175),(1066,3514711),(1069,1085497268139204777),(1070,2842911),(1072,3514715),(1074,222108463186019),(1075,12322906983029065572431),(1080,111225898316026438285271081),(1081,2842959),(1083,63145348290971402350547985950191345693),(1086,2941249),(1087,1616843948574687246),(1088,3481959),(1092,3383659),(1093,3416427),(1094,264948790484262715057731133471),(1099,96718788228419618752167965),(1102,139104597278781),(1103,36573880323514957748928556),(1104,133605361377430),(1106,3383667),(1107,3416435),(1108,3449203),(1109,287236849347507371761057022026),(1112,38689094508318756245340177),(1114,623996742166846378499186073800),(1115,3088737),(1116,563012083009699888),(1118,38689795678253289860104224),(1120,73446966471072129072193565),(1121,132504104632497),(1126,508960090381549647),(1127,9298244509318241558704),(1128,4722929496601989464156),(1129,28186771550),(1130,133605831188693),(1131,38689869442725882091987023),(1132,133605831123122),(1136,1080969473349263407),(1141,2676407964344754228139603821618300331548221469),(1147,4422075381112613579960434238414870),(1156,1117015867252736089),(1158,1008889889078911009),(1175,12765561280206010277919),(1182,1121530463943221474),(1191,1504255607157899334),(1192,8264925050529462878257),(1193,1080959577744744497),(1194,9150639005139001606187),(1209,9150593984536695742522),(1234,990912328639307915),(1235,5829855740962542395422),(1237,27808651527885493341773846),(1238,7896134288640320413774),(1239,9298167937122211668057),(1244,132506252451997),(1256,9298276032309361516649),(1258,39881586343669805999380072105186385967),(1261,9298167940976811294864),(1265,113813011112078),(1266,968358042658816138),(1267,11142049619144025038865),(1268,3383583),(1269,2629919),(1270,9150621011629736509529),(1271,4722789856972772868128),(1272,10589007594799740878880),(1273,9150666047626010296409),(1274,10551947470165694996502),(1275,5801383230797183359292692140400662),(1276,6420237140058287759494),(1277,2596381181641910286021285139103758),(1278,3449209),(1279,4746623632636343381378329779503151),(1280,13614273622888107409456),(1281,8264979067335235330075),(1282,1094503917638443206),(1283,1094492921112117382),(1284,3383599),(1285,299615645461932319828600946713),(1286,1585320401054474271),(1287,4464634545523806421080),(1288,83022926962826),(1289,2892063),(1290,27717009502),(1291,6862999541770848927915),(1292,4722911482202540408888),(1293,74962256311735308865028210),(1294,576514084926324768),(1295,38689869460746878073749542),(1296,95668787273871),(1297,1058466873409683663),(1298,133055739748507),(1299,5131994362031248947700329339093024),(1300,4722911480553876996144),(1301,14228775057),(1302,3547423),(1303,13613913316773089886216),(1304,2515318405289453831147565816905772),(1305,37783101309046414865981457),(1306,11806425149669892284448),(1307,28723642462),(1308,1292559484488859662),(1309,8855139778499468304443),(1310,118210788794503),(1311,10551947470165694996494),(1312,86441775180659589822799886),(1313,11142315338119512449038),(1314,1008911880251637793),(1315,111225898316026437010137136),(1316,1020099166546597750553035800608),(1317,1094477525801844870),(1318,4206091864026900660242),(1319,1139543212782157992),(1320,1135043461982617785),(1321,14430052502),(1322,1085493968262193286),(1323,232747236229669978938445873166),(1324,102266997989522),(1325,316932297315501115712523730970),(1326,1139547611231568050),(1327,1139543212648317130),(1328,3121505),(1329,136905574195401),(1330,14462787817083144306712),(1331,7932820615056929751176),(1332,720660062952030265),(1333,3514721),(1334,2892097),(1336,1008911880251514910),(1337,1008911879848861720),(1338,139101174472872),(1339,4722803382063359827982),(1340,3121473),(1341,1134992872366907451),(1342,842259452384133254),(1343,102814874558598),(1344,3383643),(1345,2892123),(1346,2842939),(1347,2580767),(1348,38689094629935189449990173),(1349,1008926176184377434),(1350,12987516704583108493344),(1351,3121499),(1352,87421711769734),(1353,123708817023135),(1354,3099395317540793450536),(1355,1008893188151312417),(1356,139103322218703),(1357,139103322103968),(1358,123709890977999),(1359,986406530055225478),(1360,15101231311),(1361,139103322218696),(1362,1139531116141191322),(1363,133605361377478),(1364,8265069192108837552161),(1365,316932297315451575566598406158),(1366,70730204160229230425260170),(1367,8634085138372831223839),(1368,309521584070535900715876286496),(1369,123709890879645),(1371,2810143),(1372,232759326963731751916523438102),(1373,3088727),(1374,123708481208477),(1375,3547439),(1376,139103053766856),(1377,136354475982937),(1378,2892119),(1379,3416445),(1381,123705796558926),(1382,213310893555784),(1383,139104933011640),(1384,31131758528153741401669642),(1385,1302586),(1386,240188780772721979183956623392),(1387,1139547611231699122),(1388,85765866643483),(1389,3383631),(1390,2892111),(1391,139104395993309),(1392,3416411),(1393,136352327803005),(1394,9335174032310597918945),(1395,1139547611097473208),(1396,9187491964736656015496),(1397,123709890199664),(1398,139104933011688),(1399,136352327802993),(1400,2744607),(1401,1292584775404011534),(1402,623995230714351889742208622798),(1403,136355549806721),(1404,136354475802753),(1405,1085494517078286505),(1406,16644833409),(1407,1008923977161121878),(1408,15033958529),(1409,76473524289237686672859340),(1410,8486340029205837258813),(1411,9298212941231439749181),(1412,8634085096041432768608),(1413,136355885326525),(1414,66196252509633430609363084),(1415,232747236229651964539936358414),(1416,8486340030308973068315),(1417,4722789838828884639758),(1418,3481969),(1420,2914918847612801204241),(1421,1135030266030686301),(1422,129206173802669),(1423,138554573168812),(1424,131956429463696),(1425,76473561110659443088392348),(1426,1135030266232520905),(1427,128657491845258),(1428,6494024117452704669832),(1429,136352328261805),(1430,8634062630277010899082),(1431,8043645194133748531233),(1432,3121515),(1433,986406530055766216),(1434,123708950970525),(1435,4722911475605470642232),(1436,8634085111984552419361),(1437,98967926169768),(1438,12765709902292852490266),(1439,1918659564040838266886),(1440,32340684347767820887670790),(1441,11142315338119445266446),(1442,117657945956491),(1443,139103053766684),(1444,4612194984015327363120),(1445,13651153631026661179442),(1446,316932297315501120110570242074),(1447,16174973135),(1448,8117553798962190827654),(1449,129207784136843),(1450,1058466322848465038),(1451,72846488503903778604712080),(1452,129207784038539),(1453,113643749955255696299327544),(1454,1139543212648317098),(1455,1139544862318485724),(1456,111830102944390724457275474),(1457,1139531116342493384),(1458,986406529451647123),(1459,1094495670428459155),(1460,3481963),(1461,139104060407989),(1462,9335169527061367455956),(1463,128452353312709464285470767),(1464,103916332540050),(1465,1103514963975757970),(1466,1842020078430904330),(1467,87421443301514),(1468,38689574254271261716135983),(1469,9150688575525389566132),(1470,123709756661920),(1471,1139544860908855483),(1472,1139547609688088764),(1473,1080943079768596527),(1474,1139547611231772898),(1475,14020088508102268911676),(1476,4206091864026900660247),(1477,1094495120404332698),(1478,1657393389933256752),(1479,3449191),(1480,1040449725315760270),(1481,968390482010407111),(1482,123709890977992),(1483,7084252354570109820987),(1484,7084401006900703273116),(1485,986402131404865678),(1486,14228750535),(1488,995413728840712327),(1489,1135044011537268948),(1491,15237492540627860709402),(1492,123709823377559),(1494,16711614569),(1495,16710967353),(1496,1121530463741853896),(1497,1914089222441615402),(1498,123623216985036756824997898),(1499,9335151511563212128460),(1500,594249001736863102085932482586),(1501,58337054090517623562469515),(1502,3205006987011381251101328037863471),(1503,9298276039462697451619),(1504,15638102220),(1505,15101173920),(1506,130304208887976),(1507,7084261378817700397089),(1508,139104060407869),(1509,136349643120727),(1510,1842040971433844776),(1511,1094498968963555482),(1512,1139544861244612796),(1513,16712106153),(1514,79167991570447),(1515,95667175546895),(1516,38689205305894379926560790),(1517,120410617782426),(1518,5801279234161443803774831741747232),(1519,16175079636),(1520,4612231017210527285304),(1521,4722803383716721393696),(1522,4722789871818260496410),(1523,4722848418613416312911),(1524,563003285842837578),(1525,27506161805062804009533446),(1526,15503794342),(1527,1099011915513651410),(1528,1292566082363932698),(1529,139104597278893),(1530,8634067138824709456076),(1531,11806479192865420607517),(1532,1080987619922919581),(1533,16175079440),(1534,7505387856700126030729720984199195),(1535,13356005721448725102666),(1536,38689205292383033905905686),(1537,1139545409590984885),(1538,138542827675707),(1539,104576031414278396255133725),(1540,23287824478),(1541,131945757810735),(1542,32342381650910976496230442),(1543,38689205292352794718846998),(1544,316950432973840415854866948125),(1545,86441664356061815668711446),(1546,64987548258139110620332170),(1547,279806791223248854758038175773),(1548,12987016787982040104992),(1549,105559626096671),(1550,900821639964467334),(1551,32039412254177976394006534),(1552,1139539913509396685),(1553,1139539913509298381),(1554,1504255607157899278),(1555,1040455772025503878),(1556,134156727762995),(1557,623993417178057513059625566343),(1558,871548477747684348347361263641),(1559,27918336094),(1560,8670987639222433071242),(1561,38690238350587407785787421),(1562,1121529914053157077),(1563,15200693646216236204092),(1565,136905574195437),(1566,4722789854223926706202),(1567,4722789853673566847002),(1568,1058459725509836934),(1569,14430126215),(1570,3579091739248066830361),(1571,932356186828890247),(1572,968389382498762887),(1573,26297235985448724523532298),(1574,12416606363),(1575,1035946125889749192),(1576,12802616901239355179040),(1577,13208413754460270772294),(1578,36391713812676230963383885471431262230),(1579,136904701657257),(1580,1121498023584923801),(1581,73450914556265487358607560),(1582,8560329705974331457736),(1583,1040455772629491847),(1584,136905574195431),(1585,1139547611231781084),(1586,94904624852840169098043423),(1587,114857139918467956908458041),(1588,1612413468148555846),(1589,12765561280205473407007),(1590,9298276039463033012434),(1591,37480722275689318188646449),(1592,36574286156395327020269600),(1593,63140926257734053179022696360545189960),(1594,316941969902739739749866799121),(1595,2596388618048186495716981398036497),(1596,986403780672577675),(1597,13208990287230585815110),(1598,12987016787981905813536),(1599,11806479192865622065184),(1600,8707921672962785788108),(1601,1139544312227045589),(1602,129758144512075),(1603,8670983144970466771151),(1604,104576695564619044209549341),(1605,98416425255046),(1606,127008023134415),(1607,968389380619190406),(1608,10551893412126692425745),(1609,23878867747289217819189265),(1610,9003105606939157643476),(1612,114852565094406983399596124),(1613,299615645461891771489036132384),(1614,186368428949510),(1616,68626344792006845190309010120823250970),(1617,299615946291254506808794251282),(1618,8855504629451973951669),(1619,2914918847062709837841),(1620,5756068733877083168796),(1621,4722789838828884672534),(1623,343044507442723926747875334920051576225823),(1624,15975456864322930016288),(1625,4969712802281476021418593589100570),(1626,2596457948433337581060219975884860),(1627,136902151184556),(1628,436884902009831455),(1629,129207784546474),(1630,1139544860908806301),(1631,9298240006267967611082),(1632,76171292834334579537576138),(1633,9298240006267967471818),(1634,14428987415),(1635,716152614832693382),(1636,87420973490319),(1637,1666466560019808338),(1638,1666466567536140370),(1639,36271907132035531643879464),(1640,198463056855046),(1641,76473450479738995181469900),(1642,33853797224871843798024232),(1643,8670960626971927077021),(1644,106115557032093),(1646,15385161086953331720252),(1647,563012083009781854),(1648,13577366650333239771233),(1649,103916265373864),(1650,30830486416546749686562822),(1651,76473745650166570851860680),(1652,120960977551387),(1653,9335174027361318961352),(1654,76171182131347190535807180),(1655,75264524642109967228846280),(1656,104580016172208746046119962),(1657,16711614581),(1658,38689795660238891082186784),(1659,711653963477475462),(1660,12765709898993713274909),(1661,1139543212648267957),(1662,544757697290793403921059741836),(1663,104576031423286146071412815),(1664,118211594150041),(1665,139103053611165),(1666,9335137998562219237521),(1668,37480832969660159670714408),(1671,114852675792886373922201692),(1672,1022603455791620132633085337674),(1673,1089990971021230278),(1674,1085494518957662409),(1675,15089792453708613804042),(1676,8523413693780387545255),(1677,1121523315976626377),(1678,132506990485680),(1679,118210788843673),(1680,76171477315286115515269330),(1681,1094504467595583690),(1682,1139544311555875029),(1683,1044962121573015718),(1684,1139544311555596466),(1685,12322848430735546228806),(1686,123624987904018871474118674),(1687,116008611299462),(1688,1085496717980950733),(1689,827043686533885362014251483206),(1690,8892371099301170544844),(1691,7464233779847732975262145941504072),(1692,1630361895557636173),(1693,1040449725651370188),(1694,2596457949339663019897467078934560),(1695,37782916796577927833845789),(1696,1581102),(1697,134702188298408),(1698,1094498968695120058),(1699,127008761258150),(1700,73450951463264434129682638),(1701,127008022642823),(1702,14430126281),(1703,34155991763781452579602464),(1704,5132051339918259620950751416254652),(1705,15200693613226860347424),(1706,8929215044004330766538),(1708,4612109392530448449568),(1709,1044962122310992040),(1710,8966135553747701547142),(1712,133055538454729),(1713,1089998118048161993),(1714,14429085719),(1715,120960977158219),(1716,64079857652130375701569672),(1717,1139514622124392616),(1718,6789217058629136621704),(1719,139100906021032),(1721,116008611340426),(1722,121510733349021),(1723,136904767873081),(1724,127008022716551),(1725,118211392823431),(1726,6774587279321063975439518378033222),(1727,13651113095329265180691),(1728,576514084926357536),(1729,38689094508320405579890717),(1730,127008023060630),(1731,1121523866068074670),(1732,1058466323184050376),(1733,1085496717980852429),(1734,837765199746654363),(1735,1121523315976560841),(1736,112711619043343),(1737,1135044011537268957),(1738,9298280542513911357661),(1739,1135044011537342665),(1740,8486497687635368706248),(1741,1139539913106604205),(1742,136904768495769),(1743,1121528813870399662),(1744,96718788498638895130804256),(1745,14020088512500852293692),(1746,284744042610167870445854998534),(1747,19109254895859496708051656836041007114),(1748,1139540462862344349),(1749,9335169527061300076717),(1750,138555177189577),(1751,4722888963654916227154),(1752,111229698818183583327068231),(1753,1135041812513849533),(1754,1121523315976339628),(1755,1139540462862180509),(1756,1139539913106366621),(1757,1139547611097555113),(1759,9335174031210750632136),(1760,14832795848),(1761,1121529911972421813),(1762,102266595254418),(1763,53199119357155448965939336),(1764,5132066197314388150353245138157755),(1765,544988887534764064),(1766,76473745663681217957617864),(1767,9187573055923731357870),(1768,9150666051479267893455),(1769,8929215044004330725581),(1770,9335110971468507898056),(1771,134704336044232),(1772,113809252556943),(1773,32039633624114613744893962),(1774,921139219441970303187357958226),(1775,1139547611365736648),(1776,1139544861915488429),(1777,1103511116020621519),(1778,16712106185),(1779,75264524669136513130995919),(1780,990879889555202065),(1781,986399382491603098),(1782,1089990971021189321),(1783,11806479223652350337056),(1784,2596448045819348736855267885908000),(1785,59485062437019035034756677438475403335),(1786,8265136760399987286172),(1787,1842034374364004401),(1788,777460801270952862130324717608),(1789,1121531013698519208),(1790,136355549880488),(1791,1121529913046376658),(1792,1135039056150757441),(1793,1094495119531794579),(1794,133605092409491),(1795,102266997989527),(1796,1085497268072095913),(1797,121510196502728),(1798,2140056527769685803014),(1799,1139547608614240440),(1801,34156139369260888915304480),(1802,1040445326933483655),(1803,9187564043226314031272),(1804,13355924648406880313355),(1805,1040449725315235974),(1806,134702590951592),(1807,9335169527061703000269),(1808,136904768299161),(1809,136904701190297),(1810,15906537672),(1811,8966086009753687195827),(1812,1589841044790116400),(1813,4612122900030191558685),(1814,235301998436383),(1815,5903674262249538740366),(1816,13577380165530571038768),(1817,986402131471908998),(1818,1094492920844198035),(1819,232760536037143348928926007322),(1820,118211594543305),(1821,1094495120404373705),(1822,139104932528309),(1824,136904768495777),(1825,1139544311153000629),(1826,1139544312226742453),(1827,4722789854223926640666),(1828,544988887534731296),(1829,205060126621702),(1830,106114953126033),(1831,105561505374267),(1833,104575551798932480008347677),(1834,116009685147786),(1835,134155586912370),(1836,138548934877277),(1837,120410953375858),(1838,851283140420542555),(1839,129755929460842),(1840,134154512908402),(1841,37782510954694209209499677),(1842,128651249983597),(1843,1116980128896524377),(1844,1094503917571096746),(1845,138548934615101),(1846,118211392749703),(1847,990898031631278097),(1848,37783101309038718284464145),(1849,119853948723275),(1850,103916399558813),(1851,1842004685268148230),(1852,9298167905236373741599),(1853,114859759342597481028821024),(1854,1747432393037717551),(1855,968390482010407062),(1856,1824007878944710662),(1857,123709890822301),(1858,96718788228419618550841369),(1859,1139547609218121885),(1860,1819489987075645487),(1861,1013431425951080509),(1863,1433630),(1864,1302574),(1865,113811198722191),(1866,932356186829086859),(1867,1058462474222239914),(1868,139102986346675),(1869,1302592),(1870,524318),(1871,6509830161),(1872,85770296336475),(1873,1544788004408139807),(1874,32039412254177976394047494),(1875,79172421034033),(1876,15101190256),(1877,120960977551507),(1878,1581086),(1879,1044962122311000233),(1880,1589822350810497038),(1881,111225640025577860217970735),(1882,139102986313901),(1883,15637995687),(1884,1121529913046163637),(1885,7708187196958688130282974520000604),(1886,544755278406032920444406988938),(1887,10551947455322220896270),(1888,10403111055),(1889,1008893188419747873),(1890,1139531116342476954),(1891,1135039612349022224),(1892,38219199569457789008807764962986541190),(1893,118210788909194),(1894,1008919579853389968),(1895,120410080870554),(1896,1094498968359354514),(1897,114852675792886373519163437),(1898,1094498968963571890),(1899,1094498968963571893),(1900,8966135553749580988562),(1901,8043645190835213647905),(1902,96718788228419618215272465),(1904,8523413693780588871814),(1905,1040455773166624934),(1906,1040449725651321031),(1907,711654509138894875),(1908,8855274904080005603375),(1909,4722789847626051567654),(1910,127008023109782),(1911,128107534688406),(1912,9298280541963685331113),(1913,927828394320977935),(1914,4722722293080878473238),(1916,7600896314770914394139),(1917,8855274911783164182555),(1918,8264843959344266731547),(1919,1085496717980573866),(1920,1657393389933265000),(1921,1657386792527921249),(1922,7600923336362504347663),(1923,1562800753046274062),(1924,9298276039463032750258),(1925,995415378779332754),(1926,1116998273120764071),(1927,1094503917571063974),(1928,1094503917638443174),(1929,1139539913509134509),(1930,1139539913509036205),(1931,102816350888050),(1932,9150566928848098377817),(1933,1139543212648366256),(1934,37783396502000237560561704),(1935,1504261105521385542),(1936,12323478996806791815182),(1937,9187577532581967986840),(1938,138544975421531),(1939,8634067138824709456011),(1940,8633941001194523336737),(1941,9298172442926768193692),(1942,1139547611231781052),(1944,9335151511563211866284),(1945,124258908258418),(1946,1135028616763613340),(1947,8633787863964255625246),(1948,968389379210018962),(1949,788210208870621318),(1950,139104060244156),(1951,1085496716369961130),(1952,1085496717980590253),(1953,1058466873409249419),(1954,370242003926238310068324362332096472162318),(1955,1085497268139139241),(1956,837756402579759239),(1957,127558852821193),(1958,1085494518957547689),(1959,7416311777694326096017),(1960,1378133375638200343),(1961,16175079625),(1962,179773641162792),(1963,1094498967956816050),(1964,1121528814205984944),(1965,7490215850328657715346),(1966,1139547610761617589),(1967,1139544862318485692),(1968,1139547610761887925),(1969,12765628834750780792858),(1970,16174973073),(1971,1508763056686776390),(1972,599232500292500700848365093064),(1973,13355929156955920621615),(1974,1121523315976298665),(1975,1058466322579603590),(1976,116010960453811),(1977,1139547611231772903),(1978,1121524415823773900),(1979,131955691208848),(1980,1049465171444646094),(1982,623995230714383414939600142492),(1983,1085491215857999887),(1984,120406858768467),(1986,91277773661069779199713294),(1987,13208386729564038815782),(1988,1058466322848104590),(1989,130305752514731),(1990,2089234281818527575651939109789706),(1991,113260301246479),(1992,1135030266232520915),(1993,123709756276893),(1994,119860593516682),(1995,9298194954321929101383),(1997,1058473471284658290),(1998,9150666051479267508390),(1999,8707921672960638042284),(2000,1765436345381347334),(2001,114852565094406981922807837),(2002,9298240006267967209642),(2003,8671005660219421343883),(2004,13355924648408021327914),(2005,9150688575523980214422),(2007,128103306305670),(2008,9335169527061702738093),(2009,136347831410803),(2010,136353804386393),(2011,113643749955257346237980728),(2012,1099011914909573335),(2013,133605361377415),(2014,15089576277628300705802),(2015,990912328102273181),(2016,1058466323049701515),(2018,34155253799430815851380785),(2019,9335169527061367193780),(2020,309521584144304868660324171816),(2021,16711753912),(2022,8855148803289835233310),(2023,120410617364555),(2024,4612231017210527318076),(2025,4929066279031579845472555744329754),(2026,9187577532581632344216),(2027,139103322046624),(2028,981870484633411611),(2029,708167594684214036332414230542),(2030,6862891406993494630427),(2031,318540520065172189792365734151937308483598),(2032,10588913034053053702170),(2033,117657944973335),(2034,117658348617751),(2035,8523409193480436203677),(2036,264946673867810079443064709137),(2037,12987052816779059101721),(2038,1630433370859986986),(2039,133605361377481),(2040,233104854622302),(2041,6125438744705404038538038238920710),(2042,1139544311555645621),(2043,96718788444595699669393440),(2045,136904701386921),(2046,9187311814154826997899),(2047,41875225666782005104206695762565955729),(2048,316941062212147251161759662097),(2049,1504258906229694478),(2050,11142887295272188502030),(2052,8855301948225745174700),(2053,136355549028417),(2054,109412398870107956040917039),(2055,118211594313875),(2056,1657386792259166225),(2057,1824026575072108616),(2058,297140974715081595626671513649),(2059,1837537373954220104),(2060,12987052816778052313120),(2061,36271648864101102483046444),(2062,747746613255447441372409577512),(2063,8265123235304366096417),(2064,9798991883),(2065,37480722275694266527842348),(2066,1914089222441812010),(2067,309521583996843517607345029160),(2068,1751932692720738310),(2069,9187573052624927580329),(2070,123705595469969),(2071,12765583798204147130397),(2072,517286689427102108695301729244003095109658),(2073,136905506693301),(2074,4612122919274464084000),(2075,37782510941167465194053654),(2076,9335137998015349260457),(2077,86744375574962615928217629),(2078,2170445636063934371261629612638225),(2079,9335137990317962666160),(2080,10551974491763392094230),(2081,1139547611231649980),(2082,13872496542763753201720),(2083,891425031574052344718489354278),(2084,17833574498879822037737478),(2085,75264598474121708652052680),(2086,1139547611366039759),(2087,8195009592078595304595239553302568),(2088,1823983689688825871),(2089,1139544311153205436),(2090,136905573802137),(2091,34155991763780352463994912),(2092,8670987648569691422859),(2093,623995230714383416589069009102),(2094,36271058496239748084465688),(2095,129206173704365),(2096,11585037196439035723823),(2097,139104060121269),(2098,1139543212715114672),(2099,13429788193594314154028),(2100,15053101672080754696236),(2101,37783101250491923128770592),(2102,86446239810705904330080287),(2103,19646963250823612227272719),(2104,139103322218641),(2105,123709823328401),(2106,66497856833787026402869393),(2107,9298276025712023183453),(2108,127558852329543),(2109,842271545871089778),(2110,1121524412400894064),(2111,96719378807960052785602592),(2112,96718788480624495413166097),(2113,1657386792527601711),(2114,75264524660127115389788336),(2115,1121529913650340019),(2116,76473745650164370754699433),(2117,1121528813870096557),(2118,128648968003659),(2120,16913268865),(2121,5756032695184325312527),(2122,136904834941030),(2123,1049431081818857606),(2124,104576695600647841765384221),(2125,1121523314097201318),(2126,14942272553111431372815),(2127,38689094571355955815170065),(2128,86441664446142054620454934),(2129,86441406191725022686732313),(2130,4169387534761486311456),(2131,139104932503705),(2132,316936528740341710701602275345),(2133,1139547611231322284),(2134,279807093454708262015361998880),(2135,1062978719373934731),(2136,109412029908191688335450154),(2137,86743895959616699681431581),(2138,9298140877039728304144),(2139,70375254491168),(2140,200662080110598),(2141,38689094625413994817773590),(2142,123155906043937),(2143,8043708243427744768027),(2144,136905372786872),(2145,225330477396380492665574211590),(2146,15827716260403152658446),(2147,4722803383716654194720),(2148,76472675437228434505547921),(2149,707149264137044102),(2150,981886983952621703),(2151,1134960438518939680),(2152,8707655931444491026493),(2153,102260688543771),(2154,139104932765880),(2155,1121528812595151032),(2156,66196547657538609962229900),(2157,76472675473257231524511897),(2158,623997044398305783556949647578),(2159,9335174031210683146397),(2160,76473745663677916805136541),(2161,8855491110951476633678),(2162,85768417058849),(2163,7859141725703172726920),(2164,8633639238578072944688),(2165,3579091724402713559069),(2166,41875144472763757057525538908229812372),(2167,1824007880823758854),(2168,864778000343506977),(2169,32342344752912628957028366),(2170,12765628834200420605963),(2171,12802616916633994494044),(2172,3948013102772724670481),(2173,7626800101776549144912080545464376),(2174,47524322924691855586246767918727815190),(2175,9335151511563211907253),(2176,74962256293718159831400582),(2178,8855364976073895190575),(2179,86441110953739604382162961),(2180,594267439737468380210417491995),(2183,8855301930079440609313),(2184,864778000075071521),(2185,7084234350619175419937),(2186,9335137998015349399721),(2187,9150512885652569923662),(2188,9150422813660022513722),(2189,6862837345655286128655),(2190,5801393130689613225708247631265823),(2193,34231393810884068181906870472183898134),(2194,76473450479738993033724076),(2195,284753715345052498618726211606),(2196,5801308944721869864786460504481814),(2198,1094495670428688586),(2199,7121285486749087408273),(2200,1058470170803527819),(2201,38690090848697360352739384),(2202,1049465170840576134),(2203,7121271971551621914777),(2204,8043618171433854951451),(2205,129206173646957),(2206,708167594684214036332414230550),(2207,38690238436166247341867100),(2209,104576031414278396255363101),(2210,10551947454772330766350),(2212,8855473062466562695215),(2213,539789009958180624066190499854),(2214,8486484144393913065499),(2215,1072121966234115837152756752398),(2216,708174246322318525155548987471),(2217,911161652015335420691390824488),(2218,11584825526706189361181),(2220,94907281256061970101428255),(2221,106389641527148872540086289),(2222,1094496219781808306),(2223,1058466873409659027),(2224,56825306493165181198278795),(2226,316949224232501754410333233184),(2227,38690090848697360352550959),(2228,71032730817082911062605962),(2229,1139544310817661106),(2230,56825306493165181198278796),(2232,1139531116342124698),(2233,8486367051903113371681),(2235,9335169515515353694236),(2236,225330477507074490446970503183),(2238,626472622208528154501192302766),(2239,76473450479738993235148974),(2240,21270183533375360128731592733323919392),(2241,9298023790046486437952),(2242,34456304550111119189278738),(2243,8486466158036507517062),(2244,7084401006901038776476),(2245,133605830647955),(2248,76473561092630749182853276),(2250,599234011486632664189098901639),(2251,1013430327111737551),(2254,9187573055373639852232),(2255,133605092925590),(2256,1094498418939256982),(2257,1094501717474189519),(2259,279807396055062016701030105128),(2260,1139544312092827855),(2263,76171182126821595641552928),(2266,5756068777309939965980),(2272,114852565058373786924490781),(2274,8966158071747718054092),(2277,94909310753730187271462938),(2278,1657456613932204097),(2279,7707939643711617683618049972248634),(2281,123709823377561),(2283,8966153565948933161160),(2287,123709756604576),(2288,132506252435616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b9c6278cb31761 0x14fe08685b31e6a 0x3a0c2d984a31bc9 0x4214853f021a) (w 0xaae155816f03a2 0x10a634f90f71ec5 0x128e0e5811314a5 0x2592155ce4f0555)) (q (w 0x2a042cd8483197e 0x1c0c378875d117e 0x2ec408685070b66 0x17bc25b816f0002) (w 0x2c944ad8c4f0a8e 0x74672781d10556 0xaae5c38a8f1ec5 0x182e3bc877d1319))) (q (q (w 0x3caa0e8c00103a2 0x74230ccf35083a 0x151c61447c58802 0x109c4758f2b1fbe) (w 0x2534304874b20aa 0x453a424c10d07fe 0x1d7479588cb03ba 0x24ac42487030a9a)) (q (w 0x25344058bbd0136 0x182477385b307fe 0x2dbc42f4609821a 0x27544958f630d3e) (w 0x3b9c304880b078a 0x1f1400085b31efa 0x7440b783ff129a 0x5bc0e883ff0c96)))) (q (q (q (w 0x17ee40385fa8c13 0x190437c480b8f92 0x456437d48498e8e 0x2234431861f0f42) (w 0x25940b584831ec6 0x259a443c95b126a 0x24d44b2816b0852 0x221c381895b111b)) (q (w 0x22ee2d983ff129a 0x22ea463cf37128d 0x744000860920b6 0xdfc71346098f8a) (w 0x22ee3a586f90df6 0x248c49684291255 0x16cc773853f078a 0x23ae04d894c8853))) (q (q (w 0x28b40e5895b07fe 0x24d4497816b10c6 0x1e4452985070226 0x22ec38184291d06) (w 0x7441c985b30c52 0x430487c502de 0xf1448e4429821a 0x5bc30487c50a7e)) (q (w 0xfac087453f8002 0x148668cb70572 0x15a429586f1025e 0x3f2c2388a53070e) (w 0x1c6c29f821f1d06 0x41c984290cba 0x18243e2816f03a2 0x438c87b892e8573))))) (q (q (q (q (w 0x1bc4348888d1276 0x2ec43818c4f0a0e 0x107421c84c1096e 0x1f1430482b9164a) (w 0x5bc00083930b66 0x10761ff864a8573 0x253420e8f7d13a9 0x5bc0e885b307fe)) (q (w 0x1dec3bc89c3133e 0x42ca20ec0010572 0x24b462791510a0e 0xe4c2d98f350c32) (w 0x10a60868001133e 0x10044a381e71355 0x15a408989130a0e 0x11c4529838711ea))) (q (q (w 0x10a47418fcb09de 0x270c20e865d0a9a 0x74415c877b0ef2 0x60b780010b66) (w 0x15340b7c8490ad1 0x44af41d18a8e 0x3144635400192da 0x344215cc10d03e2)) (q (w 0x73c4f0441d821a 0x10a60f18ca8839f 0x251229fc6051385 0x120c5ff460599fe) (w 0xddc1428b4c8c13 0x241c4ce83bb03ea 0x260c4d090bf1246 0x2f9c729892a8c33)))) (q (q (q (w 0x1834768464b821a 0x30bc570864a8cbb 0x2b7c000464b821a 0x1f1630c8e908f23) (w 0x4042446c8e113fd 0x26cc4db88ed0ca6 0x192c44c89bb130a 0x3a4248ac10d142a)) (q (w 0x15a428387c5111a 0x347a3e2c4ef08e2 0x1e443e289d588e2 0x17a455185e10b66) (w 0x2b8467847c58002 0x24ec47b8c2f0226 0x4341c98997217e 0x15b4089913c93ff))) (q (q (w 0x192c7b18507128a 0x1f3c6178ae11dce 0x3242325c10d146e 0x1f3c49f88ed1fb2) (w 0x27fc0868a370c96 0x24ec0f688e88c97 0xb0c3b549ff9306 0x1bc4034807f058e)) (q (w 0x191c72a82df05c6 0x294c238847717da 0x27fc446894d122a 0x192c23885690a0e) (w 0x1f140c8879109ea 0x2a8c2f2842b0b66 0x64600083930bd2 0xb0e577900b1319)))))) (q (q (q (q (q (w 0xb0a171c4551479 0x42f0819117be 0x2024430902e8323 0xa1468083a10a0e) (w 0x248c4ce86190776 0x26644cb8983217e 0x450c4b2461995f2 0x192e540895f123a)) (q (w 0x1e464b090e512b1 0x24c447e8feb124d 0x4342b984170776 0x151c68089590f22) (w 0x204c43484bb0be2 0x186457c85b30c96 0x244230cc407129a 0x29ac4e089d7185a))) (q (q (w 0x192e0868a3717ce 0xa14606861f1a69 0x141c4ad895f12ca 0x101c4a685b31a76) (w 0x64430c85eb0bda 0x115452a47c58002 0x3114483488d9a3e 0x260c681888d222e)) (q (w 0x4342f585b31332 0x192e2d9864a911b 0x26c44858f191889 0x2702485c10d130a) (w 0x242c3258be71e52 0x2702325caf90b66 0x28dc5f38a6b0c2a 0x257c48ac10d0b66)))) (q (q (q (w 0x115466349ff95f2 0x5646818b3903b6 0x16cc5f3859d1316 0x27fc4af8455821a) (w 0x49c2b88c2f15c2 0x141c446864b040a 0x18643e286290cba 0x64457c83930002)) (q (w 0x258230cc10d0c1a 0x259c48e8965182e 0x1e463c8895f12b6 0x26644cb902f1245) (w 0x18640c887908f8b 0x31f420e88688f23 0x259c4b289610906 0x10ec7338570911b))) (q (q (w 0x21a44218611129e 0x120c2cd841d10be 0x2be42d9896512c2 0x17b42f58d3b0a0e) (w 0x6444af810d12b6 0x3a424ffc0010f22 0x4344cf89a122ce 0x28f657c89831336)) (q (w 0x30bc48a8ae108a9 0x8140938571021a 0x2be40008a3d0c96 0x1e4430c860d0322) (w 0x27fc314865d0a0e 0x275468144558726 0x16cc3c884551216 0x258222ac1910002))))) (q (q (q (q (w 0x3dc380460da1e2 0xae230cc56d1da2 0x24d44ac89650906 0x256c57c89610b66) (w 0x340a0c8c19108aa 0x6444af42b989ee 0x34ec31486188323 0x434497860488ab)) (q (w 0x192e60d89348c0b 0x197608990bb1269 0x1e460838123029d 0x10e2485c06f0015) (w 0x130469284071dc2 0x24566a486271af2 0x15cc51a8a3b082d 0x4343e9881d12b2))) (q (q (w 0x10e44a684f313aa 0x42f285e1080e 0xd4406e8ca293ff 0xa9c0ce8e53082e) (w 0x27bc3e08ae1103a 0x30bc3e98c3d1c8e 0x261c49381610776 0x1b8c2d989ff138e)) (q (w 0x2b7c16140dd821a 0x406e819d95f2 0x141c32e856c81bb 0x3b9c6178ae10b3a) (w 0x67406e85b3021a 0x1acc68e40dd8002 0xd462f48960833b 0x17c206ec0dd0002)))) (q (q (q (w 0x352431384c11a4a 0x37606e895e8cbb 0x17c23e0c4331be9 0x28f62a389ff8976) (w 0x19743e08a55989e 0x29be30781910002 0x183c57c85b31b01 0x1e4a06ec0dd021a)) (q (w 0x2a8c52a4a8f86e2 0x2ad427987c0956b 0x281255ac6b31a92 0x1974551847708e2) (w 0x249c6048e529593 0x141c5518aef821a 0x256258bc5b3189e 0x28dc4308e53236a))) (q (q (w 0x141c21a84ef13aa 0x2ce608684710ad2 0x2ce45a6cee717c9 0x1f0423885690a0e) (w 0x42d98ac9162e 0xd4408680dd0322 0x17a455a43518002 0x23b2564caf90586)) (q (w 0x17a449284ef03ee 0xd444c289b10bc2 0x40c880dd1592 0x3c0c63786d886a3) (w 0x17fc46686530b06 0x1f14498892d1252 0x21a444c88611ca6 0x4343078a15146e))))))) (q (q (q (q (q (q (w 0x1f1653783508bff 0xc6c0ab890d2225 0xfcc11c826d04de 0x6746a883f10362) (w 0x77435984391a9a 0x9be2f585ed0c1e 0xe3411c803b1ad9 0x29148888a0504d6)) (q (w 0x193c35d87610df6 0x3524313891508a6 0x10521c6c60f03ba 0x443c2b98a6f85e6) (w 0xa7c02f81db024e 0x6ac1f9847d0d2e 0x141c6a8859b076a 0x17b40ee85b31a9a))) (q (q (w 0x4341c98407129a 0x1a748418966962f 0x285444c8813162e 0x340c5648a3710c2) (w 0x3741a887c504de 0x644203894d0002 0x3cea58bc959021a 0x1dac0d980d70c0e)) (q (w 0xbcc39f894d0e06 0x1b6434e82e70822 0x194c44c88b31e06 0x7c44a48947142a) (w 0x1e448b9860f148a 0x6ce08681dd2222 0x31ac158847f0d5d 0x21842c18f030db2)))) (q (q (q (w 0x28dc46686531132 0x24e44c8898d142a 0x45cc01d81b3021a 0x2c5c5548a452222) (w 0x2b2433e87530b66 0x340c1c684670c1e 0x3741a887c504de 0x2cba0c8c0010322)) (q (w 0x340c0c88edb13aa 0x37400083510f8a 0x1d1c23b8aa281bb 0x28f40b741918e2e) (w 0x406e81910e2e 0x1bec2958a588367 0x6cc3148c4f04df 0x6443e08717159e))) (q (q (w 0x6ce1c9800101ba 0x19ac314826f1ef1 0x2b3c1c981b31a06 0x406e87170e8e) (w 0xd8c58e83f48367 0x6443e08b231c16 0x151c56787170726 0x270c3c38cf484df)) (q (w 0x415c4ad4351930e 0x261a1a8c35112ce 0x23841a8890d2226 0xd940bb81b500de) (w 0x7541c5800b07e2 0x101c68f812d129a 0x24d21a8c52b06da 0x257c089838d9356))))) (q (q (q (q (w 0x44441c090e08823 0x3bbc1a8841112c2 0x17a4681866f08e6 0x3dcc7bc850704de) (w 0x2f4c56785b30366 0x37438b87470ca2 0x44444b040dd8002 0x16cc443895e8367)) (q (w 0x37420083ff129a 0x26843bf899e84df 0x26ec3bf89b686a3 0x11ce20080dc8823) (w 0x4137871d1b81 0x1abc5ef87c08d5f 0x1abe000826f0e3a 0x223448e81e51269))) (q (q (w 0x2a8c4af896112b6 0x11cc35780010b66 0x253404d84cc8d5f 0x256c49a848307fe) (w 0x167442f884312ca 0x1f164af810d1dce 0x221e4a4877f128d 0xe4c22a85070f89)) (q (w 0x16cc23986af0866 0x4137871d01ba 0xffc4758c2488e7 0x25844b289350906) (w 0x257c302885f1086 0x1154283840112b6 0x1c741c980dd0b66 0x423985ed0bd2)))) (q (q (q (w 0xbd4514426f84de 0x4534498892d11ba 0x28dc430859d1ca6 0x1dfc4b54455821a) (w 0x257c22a847392ce 0x13bc23885690a0e 0x16cc48a8407129a 0x9bc55a8aa30bc2)) (q (w 0x34646a344558002 0x1abe313860588a6 0x452a3e2c10d1699 0x26c49288ed03c2) (w 0x1f1449f810d132e 0x1f1627a8d4d0a0e 0x44c21d8af30395 0x23ae086856d0ad2))) (q (q (w 0x24bc4318a2d0945 0x221c77388eb0a0e 0x3bcc3e283510822 0x16cc551845509ea) (w 0x9bc55a83ff129a 0xd46086800101ba 0x257c57b85ff15dd 0x141c2a385f10956)) (q (w 0xd443e0865d189e 0x19f43a985b3156a 0x10e21a8c00104de 0x10463598d511a9a) (w 0x25244a38c531285 0x267c629899a88ab 0x5ac0e5809b1342 0x234c3e78b8f08aa)))))) (q (q (q (q (q (w 0x314a22ac10d146e 0x24fc4d9809b10fe 0x11544cb89bb136e 0x44c21d861f0802) (w 0x25342b685690c32 0x17a42088af70726 0x17ac1f784390d5e 0x3741ff83510bda)) (q (w 0x1156086826f0002 0x2bdc51b88610e15 0x141c200895f021a 0x17ac1f7841108aa) (w 0x16cc1a885e90bda 0x9be00080dd04de 0x190421c85470ad1 0x3cb431484c10cd6))) (q (q (w 0xdfc11c8a751bc2 0x2b3c3a38bd31176 0xe4c06e826f0e2e 0x28ec4c640018002) (w 0x9be2b9841a81bb 0x2b5c37c835d1c4d 0x11560b08ca086a3 0x1152251c10d0c21)) (q (w 0x57c48e4455821a 0x27843c189928be3 0x12ec2fb45ff95c6 0x23940af903c8c23) (w 0x25c44bd891f126e 0x239404684128e17 0x10144a6897112de 0x1b82209c12f080e)))) (q (q (q (w 0x1a403f82c7057e 0x100c1d783ad0172 0x13e42098d010312 0x322c07b843b0c82) (w 0x1bf42b68569189e 0x151c2a688d51742 0x42d98611086e 0x1fe2f9842b1e6a)) (q (w 0x10a448e81f511fd 0x187c3044189978e 0x22fc283888918da 0x25f41e791cf196a) (w 0x25ec4c0891f12de 0x447215fc5ff12e2 0x24cc4ec894b2076 0x2ee44b244139346))) (q (q (w 0x24d42f8895b12da 0x16cc4ac8e8b0853 0xafc2fb84050be6 0xafe2d9807f0002) (w 0x256448e81e31269 0x182459891c08be3 0x260448f896f12fa 0x10a2308c97112f6)) (q (w 0x16cc20289591cd6 0xafc46a861f0c22 0x1fe00085b300fe 0x255a15fc4bb1b31) (w 0x3df415f44298002 0x257c79a807f057f 0x73e39381ce80ff 0x1fc308c3fd0851))))) (q (q (q (q (w 0x1c9e1fe895680ff 0x1f164de877d1309 0x21fe4918cf91275 0x120c4958cf91289) (w 0x22ee086859b10fe 0x1fc2f98f352095 0x25bc657893691d7 0x2436201840712e2)) (q (w 0x25bc4be836911c9 0x10144bd8981123e 0x3fdc4b343698422 0x1c0c0b74915879e) (w 0x2b1c45d875d0a0e 0x245440988151502 0x171a48ac91d079e 0x24844c589391e0a))) (q (q (w 0x104c305895b122a 0x16cc486894d06d2 0x1fc0ee88eb0002 0x29e47fb45c78be6) (w 0xf3c8e0894d122b 0x26d44db87c50806 0x26f44ba8925130a 0x42d985c70f8b)) (q (w 0x259a2e3c1dd11d6 0x25b430587591cca 0x104c45d8a81117e 0x774486894d06d2) (w 0x313c2838bb10e06 0x104e201894c86d3 0x7742e383690f89 0x1fc79a80010b66)))) (q (q (q (w 0x46721b4c8eb0be6 0x43e447241d183a2 0x25c44bd891f126e 0x66406045c787fa) (w 0x228c51687b5038e 0x1de417a86d71692 0x26dc49f88ed0d3e 0x171c4de8925136a)) (q (w 0x7741ff894d1de6 0xda4549810d044e 0x23ac0e885f71e56 0x1fc79a80010b66) (w 0x1fe79a82bf0be6 0x23944bb848318e9 0x6664b8897b129a 0x81c4af8407080a))) (q (q (w 0xfec0ee80010b66 0x3ce20e8c07f1372 0x100c4ab42bfa01e 0x352a2e3c00106d3) (w 0x26e44ed45f38252 0x151c8ae45f780fe 0x22ee25d84390f8b 0x12ec21c8547057d)) (q (w 0x2c942fb82151176 0x7460e8807f1372 0x3d8c024808702e1 0x2b6c54084cd0b36) (w 0x434241861510d2 0x5c60868c76810f 0x21e4a2808711bd 0x21c471908d02e1)))))))) (q (q (q (q (q (q (q (w 0x662043c96112b6 0x26044b7877d1372 0xfec04341998b66 0x6644dc8197080a) (w 0x171c03f80010b66 0x4347f081c6810f 0x163475886128333 0x17de086809b1202)) (q (w 0x153c35e890b0369 0x2c9425d84391742 0x120c39c83b50bee 0x26c4b2819902b2) (w 0x24d44b585b3129a 0x21c202896112b6 0x10a44dc83fb03a2 0x25b44ac807f0b8e))) (q (q (w 0x257c03f89b921ba 0x7464dc8960810f 0x192a2fbc1f11269 0x44ab81d1080a) (w 0x1a62043c07f010e 0x18a446a807f1372 0x3c72043c611010e 0x22fc304875910e2)) (q (w 0x217c5408b1516d2 0x120c65a859b079a 0x33820e8c10d0d3e 0x29ac44c88bf1d76) (w 0x43434f888f1112 0x192c5df86088c97 0x7442838fe712ee 0x26044b7897d12fe)))) (q (q (q (w 0x18bc2d9897112f6 0x2da430441d18bfe 0x120c2cd896710be 0x256c4b68965021a) (w 0x3f9c28385b30c3e 0x100c3028e828bff 0x3bd449a45ff8bfe 0x25642fb888c8c0b)) (q (w 0x16cc202895b12c2 0x1fc04381d10bfe 0x103c5c641d18002 0x2224535889918fa) (w 0x2e9c44c440f911e 0x37dc1458b8d009e 0x1a14312887b0fd6 0xf341e4840f17fe))) (q (q (w 0x25dc241856f0d3e 0x25ec4c0896f12fa 0x100c165862f12e2 0x15be122909a8517) (w 0x17de3808c431495 0x92622f82490c9d 0x437185b30515 0x1fc0e8834b010e)) (q (w 0xbcc2078b488517 0x25f44bb894d0c12 0x25c44bd898112de 0x5ec15083b2881f) (w 0x8e47118f390012 0x48c53e81b482f7 0x8cc1c58147028a 0x1bcc2f784c302f6))))) (q (q (q (q (w 0x10140b7874f0a9a 0x15b462185690c82 0xa2c30f840f1b86 0x4043807f0696) (w 0x133a091c1d10b66 0x14fc4e4417b821a 0xd2c7c881228543 0x1a62091c07f03a2)) (q (w 0xf7411c8bd30a9a 0x187c207812307c2 0x4043807f0696 0x48e14581d10b66) (w 0xf7622f82470c99 0xbcc5c6841d1131 0x25f44bb894d0906 0x25c44bd898112de))) (q (q (w 0x107648a8b86881f 0x10ec369883d09a1 0x26c6c38c270ca2 0x2504150848305e6) (w 0xfec4e089871386 0x415a1fdc10d129a 0x281c2fb44cf85e6 0x17de82b89668a7f)) (q (w 0x2abc4c98ce11319 0x22642fb893503e2 0xb9c040817b15b6 0x8e414a82c900d2) (w 0x194421d8a7f0a7e 0xfec6c38c2718ae 0x3ae426184c1080a 0x16cc1a5840f12b6)))) (q (q (q (w 0x117c765864e852b 0x36d214ac295000a 0x103c14a83e11d72 0x23542f785b30696) (w 0x7441a5828b0246 0x21c215807f0002 0x5c2091c61112be 0x26c783417183de)) (q (w 0x1d5408689350b36 0x253420289650906 0x255c741895b0806 0x7462d9807f0002) (w 0xa2e3058e011325 0x25945f38507189d 0x2c942d9895b0516 0xff4043812303a2))) (q (q (w 0x64af800112ae 0x22d2043c9b900fd 0x4732091c6270d5e 0x9bc4b1902d0ca6) (w 0xbcc50a88991026 0x7b44a141d1821a 0x7442778a2911e2 0x4340e7896705e6)) (q (w 0x10a4202895912d6 0x404381230bc6 0xff42e3894d00fe 0x21e0008af50852) (w 0xaec0bf83e10765 0x32fc64084a50d96 0x11c43a385690de2 0x3a0c5ef85e708ee)))))) (q (q (q (q (q (w 0x1fc00084290bc6 0x48c8438d4c8247 0x1fc00080871d06 0x3f52000c00115ea) (w 0x151c2a68dc317a6 0x21e0a281b480ff 0x4282091cadf0001 0x28b4202893503c6)) (q (w 0x141c089859b10c6 0x2a8c2298d3b0ae2 0x24744b289590906 0x16cc201894d12be) (w 0x42f085e50852 0x47320e7c10d12b6 0x1dd40e8cb1509ea 0x258c4ac89670ca6))) (q (q (w 0xb0c0008aa312d6 0x73e08681cf0246 0x24d4879809b0825 0x257c4b0891d080a) (w 0x73c214895b12ca 0x100c3578438839f 0x189c32e8d250bca 0x33d2145c4290002)) (q (w 0x1f3214ac9d50ae6 0x24d404d8ebf03a2 0x2a8c32982f3052a 0x24744b1895912ce) (w 0x256c161895f12d6 0x10a40918403129a 0x48e00081cf0516 0x74648d81f711bd)))) (q (q (q (w 0x17842778773080a 0x10a409189590002 0x259c32984ce8247 0x256c4b5896112c6) (w 0x73c1458a54852b 0x238a091c1230f82 0x100c4a68c750572 0x73e2d985e912c2)) (q (w 0x120c0e7916512cd 0x256c4b5896112ca 0x2be4201894d12be 0x409184290bd2) (w 0x1abc14a41cf821a 0x73c2088403129a 0x17a42f585ed0b66 0x48c21483e51a06))) (q (q (w 0x7c44a441cf8002 0x101485e428b938e 0x48c2f48429039e 0x2f92091c9590002) (w 0xff409141cf821a 0x43454641238852 0xaee3598f3c852b 0x644214807f13fd)) (q (w 0x2c8a03fc0010246 0x10a43cf82c39ad6 0x1f0400081230e2e 0x5bc2a382c28697) (w 0x2b3c5e983810696 0x1c5c214819100fe 0x10a41fe80010246 0x1d1c2f484fa80ff))))) (q (q (q (q (w 0x17ac2f48dc90e2e 0x10a4091807f0bda 0x1dcc0e840018002 0x48e0868df080ff) (w 0x7220b7c10d0389 0x4342ae4191821a 0x7260868616838b 0x71a0e8c10d0c25)) (q (w 0x4340e541c7821a 0xb0e086859c8397 0x18521a5c10d0b35 0x4342b143fb821a) (w 0x10460868564881f 0x1682214c10d0ac1 0x4342af44c3821a 0x13ee0868a48899f))) (q (q (w 0x132a266c10d0999 0x43426844cb821a 0x14fe0868b1289a3 0x27ea2aec10d161d) (w 0x4343d1455f821a 0x158e0868be28ac3 0x30622b2c10d15a9 0x4345f0459b821a)) (q (w 0x16860868c128b3b 0x28522e3c10d1415 0x43450c45ed821a 0x17de08687d28bdf) (w 0x30ba2ffc10d11a5 0x43451b4609821a 0x184608687748c17 0x34ca309c10d1155)))) (q (q (q (w 0x4346964615821a 0x192e0868c3e8c2f 0x21da32ec10d1955 0x4346084699821a) (w 0x1af60868d2a8d5f 0x35f2379c10d1a7d 0x4346ac4755821a 0x1dd60868a1c8ee7)) (q (w 0x2a223d1c10d1cc5 0x43466f47d3821a 0x21c60868a1e90bf 0x31c243bc10d1b5d) (w 0x4346c1487b821a 0x22360868a0e9113 0x2342447c10d1e41 0x4347ed48ab821a))) (q (q (w 0x22ee0868fd0916b 0x30f2468c10d1a9d 0x43471b48d3821a 0x242e0868fd291d7) (w 0x392245cc10d1171 0x4346e5490d821a 0x25160868ff0922b 0x40c23dbc10d0f6d)) (q (w 0x4345bc499b821a 0x276e086906a936b 0x40d24f7c10d13dd 0x43477549fb821a) (w 0x1ee608687b893ff 0x391a503c10d218d 0x4348004a0b821a 0x2856086909e941f))))))) (q (q (q (q (q (q (w 0x4ea50cc10d21d5 0x4342ca413b821a 0x287608690a48b2b 0x44ca50fc10d14ad) (w 0x43489f4a37821a 0x28f6086914a9477 0x44a2524c10d2279 0x43459b4a4b821a)) (q (w 0x295e086912294ab 0x30ca53cc10d21f9 0x4348c04a7d821a 0x22c608688b09513) (w 0x28a2546c10d1a79 0x43455c4a29821a 0x2aa608690ba9527 0x3152557c10d2141))) (q (q (w 0x4348ad4ab5821a 0x4360868a269573 0xe12513d0c50c15 0xdfc22443858ce2) (w 0x25643be896c86ff 0x2b5642a840e9593 0x2b8e51681911269 0x1872577cdfb1929)) (q (w 0x2f7c38c874b084e 0x1c6461d8c631592 0x23aa579c96917be 0x2e3c63448eb82c2) (w 0x11f4265884111aa 0x2bde220841095eb 0x3d9a57cc6b70c51 0x256c4b190030882)))) (q (q (q (w 0x10041ff894d1efe 0x1d1c30f895d0ca2 0x438c8c3511aa 0x25a456f8ac909ce) (w 0x13cc25d843915e6 0x13cc5798b9515e6 0x2c3e6d9874a95e7 0x2c4e3a2842301a6)) (q (w 0x1f344ad88430999 0x3f9423e89350322 0x15247798c4f0b52 0x89c5ca8bdf09ce) (w 0x1b7c21681dd044a 0x2c4c6cb874b0e9e 0x10041ff894d0e8a 0x4782589caf30dc6))) (q (q (w 0x43045894b17884e 0x2b8c4234b13962e 0x1b6c6404ae3a006 0x143c43f4b1789da) (w 0x21fe4ca89a3132e 0x3f724cacb1312bd 0x191a592c16f13ea 0x104421d8c61199a)) (q (w 0x1f243e588a710a6 0x15543328fe5164a 0x84c10f8225126a 0x191e579850f03ba) (w 0x3e5c2208cf91251 0x139c287855510fe 0x1f2c57088530822 0x143c3238b250f92))))) (q (q (q (q (w 0x2bcc58989350e8a 0x3f940ee8213043e 0x8941098555132a 0x2f7a43fc95d0c8f) (w 0x256a4cac74b0a92 0x109c4ca4b2f82f6 0x1d2a43fc87f0ada 0x3e429a8549084e)) (q (w 0x21fc57986e31626 0x118c3328e4090ff 0x1d1462185691b2e 0x191c4ae8af30dc6) (w 0x118e1fe84e710fe 0x642323c77912cd 0x2240c8487f8116 0x2cc6662817a932b))) (q (q (w 0x318486083670e61 0x2ce603781b6966f 0x2d262c2858b1055 0x5ea5a6c3670715) (w 0x29b40e44b6f8876 0x2e7e4f581c696f3 0x1b5a5d0c15d1dba 0x21a444c83fb0966)) (q (w 0x1d2c3378dd6974b 0x26c0bd4ba78e9e 0x2ee62db83fa9757 0x71a33bceef0ced) (w 0x4543cc4bbd82ba 0x405c0288798977f 0x6425e3c3fb099a 0x2f860448a399472)))) (q (q (q (w 0x2f8e4f488690391 0x208629e80e71041 0x9825f2c25705a9 0x95c15440118022) (w 0xb5c06f804f0036 0x2afc0c881c705b2 0x1e62130c34f145a 0xb5c06f801b009e)) (q (w 0x282455781c705b2 0x3182154c09b13d2 0x2b741fd4be78e46 0x30365bc83909813) (w 0x10625f2cbe52039 0x98640e841b04c2 0x45409f80db02dd 0x30460858f6481b7))) (q (q (w 0x15ec3058a6b0945 0x209c2164c138f02 0x306651685f6982f 0x187232dc65b1f91) (w 0x5dc0db4c1b8bd2 0xa143254c2980de 0xddc5bc8a34985b 0x2b740bd4b798f06)) (q (w 0xf3c7fb4add8392 0x30ce3c28594985f 0x10a24f3c2f513cd 0x2c9c26c4c39909e) (w 0x62c07c8b2c987b 0x30fe41e84cc965b 0x18aa622c50f039d 0x13c46754af595ea)))))) (q (q (q (q (q (w 0x143c2614c5189ee 0x1d2c1b1876c98ab 0x1e1c4b34c698e4a 0x1e0c4b54c6f92b2) (w 0x217642e84c298e3 0x1ac263acb6b0471 0x12dc2524c77a172 0x211c51681c6896f)) (q (w 0x327e2738b00992f 0x1d1a638cc7112b1 0xadc11c4ca18e46 0x328e3a5836317a6) (w 0x32a64df87891311 0x2f4c655cce30e95 0x1e244c54cad8ed6 0x327c6374caf9382))) (q (q (w 0x27143c4898e993f 0x271655b8428931f 0x3d8a55bce99067d 0xa0463b4cb390c2) (w 0xab41d04cb58512 0x15cc4ac4cb78566 0x258c3108964998f 0x336e64f895a999b)) (q (w 0x187266fc1e92145 0x33c62f48ce1843a 0xd2a67ac4f51fad 0x110428784cb10e6) (w 0x1c941b18bd090e7 0x17a4104861c97a3 0x341e7bc874699ff 0x13cc7eb4d0b98c2)))) (q (q (q (w 0x34463918bde9a1b 0x2b245738f231592 0x346661d876895cf 0x347e5ef8d1d8e46) (w 0x34ae35f86b317e9 0x3a42297cf690a5d 0x32845ef4d2d811a 0x2c0456486db1943)) (q (w 0x32845804d3398de 0x2b9a650cac918de 0x34343b8820d06c6 0x2b94337874b1546) (w 0x31bc5808d331942 0x2d7a572cc711592 0x1332573c5690a92 0x70c2084c97992e))) (q (q (w 0x210457088530986 0x120c2208867107e 0x219c67788f090cf 0x24d404588ed0a1e) (w 0x19f431684f309f2 0x1b8c2aa8ae5193e 0x32866378c7115e6 0x22c4798ddf16bd)) (q (w 0x13b427984f9126a 0x2b945648ca10c36 0x2b246868c6f18e2 0x1e24473461b98de) (w 0xa4c6564ca191de 0x194457a42938d66 0x1c8c78d829319a6 0x21cc4c7429397ce))))) (q (q (q (q (w 0x32bc31484830df2 0x151c65484410526 0x12ec7b2872317ce 0x2a2c6388c9f1592) (w 0xa4e2d98c6f0622 0x141c28786f9131d 0x32a4657862910ce 0x3d943918be716be)) (q (w 0x22c4a68ca10526 0x186c5388a8b0136 0x31c45728c6f1592 0x2b2468e8f648527) (w 0x1e7a30dcc6f18e2 0x13dc7b2861b17ce 0x29c457f808b1942 0x2b946378c9f1592))) (q (q (w 0x347a149c29318e2 0x31bc564829315be 0x1c8c61d429398e2 0x13b42798bdf19d6) (w 0x2b2463882931602 0x174c580429398de 0x1b046db461b9592 0x44440f4898690cf)) (q (w 0x3882439ca7114e6 0x2fcc11c498f8ce2 0x33ac36d875117a2 0x2f7c39184ed09e6) (w 0x31c4580861b18de 0x2b8c4b14a719592 0x29c41c48fe512ba 0x1b6c69587510a3a)))) (q (q (q (w 0x7743918be719d6 0x18745ef84ed09e6 0x327c564861b1602 0xa4c6388ae518de) (w 0x315c6dd862c8c37 0x2c02538c67115da 0x31bc5e9872317be 0x2b22539cac918e2)) (q (w 0x2a2e0ee8c6f1a1a 0x291463782b91591 0x2b8e5728a8b0c1a 0x2b8c43390a70471) (w 0x2b24545860d10e6 0x29cc6388ae518de 0x31bc2798b0090e7 0x6640b5870a9517))) (q (q (w 0x219c27c893507c6 0x2b9464f8aa30ede 0x1b0458088730526 0x2a2c33e8c6f1592) (w 0xa4e68887688333 0x31c458081990b66 0x6666378ac90d82 0x2b246378adf1601)) (q (w 0x1c8c5af89648e17 0x2b240cc870b17be 0x6666378c711602 0x1b6c11c87250e8d) (w 0x2c040cc8adf0526 0x2b246378c7114e6 0xa4e5f38bde8333 0x257a385c483192d))))))))) (q (q (q (q (q (q (q (q (w 0x66666d861b0332 0x71a30dc5ed1aa5 0x40144ab48738112 0x2a2e28782c294e7) (w 0xa52564cac10ed9 0x256420b881b14d6 0x13ac2738a450332 0x43545a74295876a)) (q (w 0x249a14ac29506da 0x6644c38977112e 0x138c3608f3c95c7 0x340c5c04ae58472) (w 0x2b9257ac4e3169e 0x1c8c5e94295852a 0x25d214ac295169e 0xd8c3a54ae5964a))) (q (q (w 0x29245724aff8e4a 0x292461d8f5c9493 0xfec43a8a2d0e4a 0x44c2b68fe495cb) (w 0x2c0457289609603 0x1db43a585470702 0x2d3c57f8af51592 0x66414a8725126a)) (q (w 0x13ac2738a4509c6 0x8e43608768852b 0x1d2c1b18bd30b66 0x2b962d9904d0eda) (w 0x3d1c3a84295852a 0x1d9c3b28cab0ce2 0x25840fc90b68ce3 0x139c0cc867107e6)))) (q (q (q (w 0x30ec79e41f989d6 0x7e60fc84e3209a 0x2b940fc904d1a31 0x1a4425a8c8083f3) (w 0x7e60fc895a8ce3 0x31723b3c5b307f5 0x2c543084ae59e96 0x2bfe17f86d695eb)) (q (w 0x184430d8b15148d 0x23062df88c0948f 0x1042580c7791345 0x1bb43044b8190aa) (w 0x72c26484108ddb 0x32c42fb44118986 0x2f4624d85b08993 0x2af25d9cbb30c21))) (q (q (w 0x41c0db4c3b89e6 0xc82637c00b18bb 0x1d3a638c235046e 0x18425a6c747169a) (w 0x17b461b4c9f96d2 0x41ca61bc69f0ef2 0x1c947984ca1a0e2 0x97c66a4ca9846e)) (q (w 0x32b610c8c3a9957 0x8e2657c8450c15 0x35d466b4cb19c12 0x2ece2418bb299ab) (w 0x1bd637a83af0b59 0x151c2d280fd0a61 0x335e23e84cc81fb 0x281431384711ead))))) (q (q (q (q (w 0x336e8e68958940b 0x143c688c4830985 0x34664af895b12ca 0x24d447191071239) (w 0x7741098227043e 0x541408b3e9a3b 0x19740e383a10096 0x1824403860b0f9e)) (q (w 0x15d42bc882a9a3f 0x1dfc5ad89629a57 0x172485b4b5b92d6 0x39c44ac4d338ef6) (w 0xeec0cc89ee9a6b 0x182a69dc40b03ee 0x25aa56ac44115aa 0xd5459f4d3d9176))) (q (q (w 0x4fc12e800f055e 0x6440a0841b01b6 0x36e38288aa801f 0x105c17b82fb151d) (w 0x14240e2413f8832 0x16a47ad85ac8283 0xabe0f1889684bb 0x1822007c00f082d)) (q (w 0x327c34343558332 0x2a3e25986ac8a13 0x182a16ac2f305a9 0x1e748414b3f8ef2) (w 0x327e1db82308f3b 0x34fe24f829b0d35 0x2a3a6a4c62b22f9 0xb2c2044d4f8562)))) (q (q (q (w 0x18742138fca9aa3 0x2b046f18b5e9aa7 0x10626abc4e3169e 0x126c82c4b9f973e) (w 0x30fe61f86d69ab3 0x54a3cec79d1fed 0x8547a74d5f806e 0x35c624d89e29ad7)) (q (w 0x2e26bcc089143d 0x13426becf65169e 0x7b44ca4d818136 0x13c42758c80932b) (w 0x27c46484d838d66 0x2c244df49f185fe 0x158c7c084289613 0x2e326ccc5ff10a6))) (q (q (w 0x1e646954daf85e6 0x33867418ce09b67 0x42da6dac1990c15 0x152429a4db78b76) (w 0x1a5a6e4c74b1b7b 0x2bc46c04dcb8932 0x5fc59c4af1955e 0x375e0ee860d148a)) (q (w 0x28fa6efca130321 0x16e43dc4c199832 0x37c661a8f649bcb 0x256a6fac40317ad) (w 0x13ac4ad4dfb9542 0x377e0408dde9c03 0x1362708c005230d 0x84c4a34e21896a)))))) (q (q (q (q (q (w 0x24b44e1897d0b42 0x15744a04e2783ba 0x267a2aec9c312a2 0x5746bc49519602) (w 0x2c0628381c4933f 0x2b226bcc5db1ba5 0x742564c4350e46 0x14747624dd38af6)) (q (w 0x34dc63e4e37886a 0x38fe3358ac09a6f 0x390638e85230df9 0x391e18b83830859) (w 0x248449c81e111cd 0x1c5c37c407f80fe 0x7e63a281f88df3 0x3bfa231c4630331))) (q (q (w 0x8847234921852e 0x2c0e21b8b029c8f 0x36822edc5db1c3d 0x1e1c7fb4da18efa) (w 0x2c4e58981989c3f 0xfea614c2071851 0x26947934e498f0a 0x1e1e3c38c2e934b)) (q (w 0x2cb25d2c7851749 0x1e0c8404b2d8012 0x29e60e08a78985f 0x4672546c77b1519) (w 0x1e040914e4f886a 0x1e7e21a879e8247 0x2e8220ec7790839 0x1e243ce4ba183c6)))) (q (q (q (w 0x16560f585948f3b 0x29f251dc7791475 0x1ddc5444a7d8ef6 0x28a63bf8a289513) (w 0x1ce2728c7890ee9 0x1e0c08647398f12 0x1e0e2c68b78821b 0x10623bdc77b178d)) (q (w 0x204c3c4c40b0332 0x28da5bcc19113d2 0x1e1456e4a378efe 0x36e3bb80da95bb) (w 0x2c5a5e3c7850ee9 0x7ac6194b1789ce 0x2241788b9e9867 0x394e5618428973f))) (q (q (w 0x48a731c71718c1 0x130479641238af6 0xba46554e718eda 0x335e66b85ae9957) (w 0x28ac5eb4e8b82b2 0x44f18d029d1b 0x3ae64f18e249d63 0x187275dc3c31da5)) (q (w 0xfa47214ebf843e 0x24c43bf892c9c87 0x1bce34f86f28eff 0x3b3a769ccaf2005) (w 0x1bf276dc05d00c2 0x1c644244edf9c0e 0xb0e28382c29093 0x202e1de880b1481))))) (q (q (q (q (w 0x2592520c6b50ce1 0x6e2770c95b1e3e 0xddc4bf4eeba1da 0x88401f4ef79206) (w 0x3442110c15302a2 0x44e40e34f0582d6 0xcf43804f07916a 0x2824521433d8a56)) (q (w 0x290e17f8a468e03 0x34da145c28b1321 0x334a69bc5890b06 0x171c4c64cd39482) (w 0x261c4c48991120a 0x3c763e781c68b8f 0x259a790cc0b12b1 0xb146314f23946a))) (q (q (w 0xbfc46f42c5a086 0x71a793c939128e 0x8543c84be397c6 0x3ca611581548f23) (w 0x29ec48f83cf1301 0x1a445e2869a94f7 0x16e45af8992978b 0xf46b44f2f8b66)) (q (w 0x3ee07d8a589e63 0x3cd63138c571789 0x2d4238dc71b1279 0x44b42938c430942) (w 0xd4105814e96a3 0x132c25687549e6f 0x3cee38d8bc48eab 0x1d7c73d82b10f25)))) (q (q (q (w 0x1d7e20c841704b6 0x340c21c86bf0edd 0xf6c1f281889e7b 0x338627a8ce09e8f) (w 0x29e05380351b8d 0x3d2e7798f8502f5 0x194c801883d0db1 0x11f430f8cbe907b)) (q (w 0x210c44084cb0c72 0xffc65081889e9f 0xffc03f41898bd2 0x10b20c4c5e90312) (w 0xc8c11c83e906fa 0x2a8a1f4c07f03e6 0x17a411a83831e62 0x11e46b44f318bc2))) (q (q (w 0x174c0008d609ad3 0x20f44984d619546 0x1dfe49689290efe 0x251c443883d1291) (w 0x1dfe3bf81e11286 0x1dfc49181e11275 0x2baa3bfcef311c6 0x72c497855916b6)) (q (w 0x28b457089fd12be 0x20fc42091091dd2 0x452480183fd108e 0x25743bf8fcd220a) (w 0x35a41b683871ac2 0x3cc41f482371546 0x2a6c03f894d1de6 0x17a42d9875303e6))))))) (q (q (q (q (q (q (w 0x6260c485d30bc2 0x25921f4cfb516b5 0x1dfe48e88e321f2 0x26344c48fb71321) (w 0x6642f688b30c36 0x262471889909083 0x3dd2443c199131a 0x25a22f2c5e50bc2)) (q (w 0x143c1c6492f9e5a 0x120c266438d92be 0x2d6e34f8f009313 0x35860aa8365029d) (w 0x25d40af8ee7123d 0x1c5c5e94d699fb2 0x248c1dd89829c63 0x182c3e785189dcf))) (q (q (w 0x3c061428a0a8a33 0x3cb63598c8317bd 0x23c24f8c1ed13e1 0x257a798c8f90ca6) (w 0xc3481c4f57a1a6 0x260c85189049eb7 0x3d9e70f89669ebb 0x18e2500ca010dad)) (q (w 0x15e42e14df39be6 0x282a2e1c3fb141a 0x365a7b4c1610776 0x95c31d4f7b8dc6) (w 0x12f47ac425784c6 0x1bf4626874a9efb 0x2d3c76787190a46 0x252a626c49b09c6)))) (q (q (q (w 0x28bc36c4ecf9a66 0x25da237c46d08de 0x249c4a089871742 0x2b3c7188ce2945f) (w 0x189c8c54ce3a086 0x114c7658d469f03 0x323c46c4f838c4e 0x17ac8294c8f8a3e)) (q (w 0x29066988a409f0b 0x25e207fc0ff0e95 0x1dd27c8c97b0c42 0x21142684f978af6) (w 0x3eb605a894c9f33 0x338a7dbc4f51729 0x139c47042c5858a 0x7ec2b24ce389d2))) (q (q (w 0x3f0e13b90968acb 0x256447181ed1269 0x3f4624f8e949f93 0x16a222cce1b08b2) (w 0x149c27e8ecd0976 0x16e46094e1b9fde 0x29409281da9fa7 0x7fe0ff87749fab)) (q (w 0x148c7a48d751445 0x130a7ebc4351f12 0x1b627ecc50f02d6 0x2241304af595ea) (w 0x2244a34fdb85e2 0x1c5c7384fdd91ea 0x3f7e7ed85f69ce3 0x3f2c3a585510871))))) (q (q (q (q (w 0x270c4ed89c89fc3 0xb9c8684fe792ee 0x6ea7f5c41b082e 0x130603d82c90982) (w 0x2f427f8c54b029d 0x2d3a7fbc0f901ea 0x477a7fcc5690a92 0xbcc30d500189ea)) (q (w 0xca611a8328a00b 0x401e1798a471219 0x23362e085831199 0x11ee23d82770cf5) (w 0xdc41ba873b22a5 0x28d4536859aa017 0x40462838b4aa01f 0x407603f84e90c19))) (q (q (w 0xbec1a380e11a3d 0x1dcc26488d30cba 0x1bf23bec77d077a 0x76a37ecb711616) (w 0x262a818c177013e 0x471281ac8f305fe 0x75c5ed8d0b0e32 0x2d3a0ebc5271142)) (q (w 0x1d2a293c0012346 0x147c38c856d1dbe 0x475a81dc4391a17 0x475a81ecbdf09e6) (w 0x3534627504b886a 0xd4638b8350a09b 0xd7e19f8b7106bd 0x410a829c2072061)))) (q (q (q (w 0x2a0c1a5435186a2 0x3b7e76f874ca0af 0x18662b486410c31 0x15a430c86410679) (w 0x1c2431188768c33 0x120c3cb8beb10f2 0x15343a34485890a 0xfea384c61d1e56)) (q (w 0x2148144e299c52 0x21ea042c19102de 0x4122813c6cf204e 0x1e3c3d250499d0a) (w 0x41666ac91688f4b 0x1dd2628c6b318a1 0x182c5358bb91692 0xbb41b9861aa0b7))) (q (q (w 0xddc2c68c0ca0d7 0xcc05f4c0d8402 0x16cc6b38c248067 0x197407184c2817f) (w 0x3096305886102ca 0x11f42d98c090999 0x16a2604c5b10b5a 0x27a423e88690ece)) (q (w 0x30240ac81c7192e 0x302623e8b3c8ecf 0xf3406f81690021 0x6440e380c31cf6) (w 0x1ed456383910832 0x21d4435881d145a 0x22417885b907f6 0x11b439d8cce8023)))))) (q (q (q (q (q (w 0x3843f4426384c6 0xe841cf8cb7051a 0x21ae1c0836a8833 0x1872667d03f16bd) (w 0x67415d4e7b844a 0x144408d8410a07f 0x185c35e8d2a8823 0x5ea840c11b0ab6)) (q (w 0x2b92846cbc70ab6 0x7ec6db508f8cca 0x2efe5df8b48a12f 0x2f3461b83530991) (w 0x2d426c43539bee 0x2a05ac49b08b6 0x426e6ba85291e86 0x427e13882650c99))) (q (q (w 0xfda0e5c16b0395 0x143437750a1a116 0x224c3c5881f0662 0x1b3c3588d091122) (w 0x13400c82b104be 0x3e1c16d89ff08d6 0x184444085f7157e 0x14242578609114e)) (q (w 0xf1445d43318c42 0x1b3e3828c368a1b 0x19c240fc2f111b5 0x139c81e489389ce) (w 0x42962cb84cca07b 0x2bb2657ccaf1e3d 0x2e522f2c2c50bca 0x7b43b950b39fde)))) (q (q (q (w 0x319c6d050b985fe 0x15245db4c67877a 0x42ce8598000a177 0x42fe0458b3110fd) (w 0x43163bc83c511a5 0x42ac07f8de10c51 0x431e81985e50e2e 0x2b32787cf0f12d1)) (q (w 0x25a2866c5b50b6e 0x2e144b44e719ce2 0x3b5676a8968970b 0x26822fdc5fb12d1) (w 0x2582868c8f90116 0x7223c2c9670f0a 0xa144cf47818f02 0x2474471896512ae))) (q (q (w 0x57488d50d3929a 0x14fc849865d0a7e 0x6641fe8762a127 0x191e323896ca1bb) (w 0x1dde4b5877712d9 0x438647d877911e9 0x251a871c3fd0331 0x255a3bcc94b0ef2)) (q (w 0x1d1457e50e5a1c6 0x43b62318776a1d7 0x1c9a4cfc1e1133d 0x4382393c1991a3a) (w 0x26c044895109d2 0x16b23bccf7f0ef2 0x1b8c58749518ba6 0x107c3bb8af301a6))))) (q (q (q (q (w 0x107e84890ed0332 0x5740f08bf11779 0x43b48484b0f8112 0x26e40f9870a97e3) (w 0x139c30e84f912b6 0x25944ab893502d6 0x1ddc1c38b1312be 0x10043bc8bf1085a)) (q (w 0x42440cc841f07fa 0x256a20fc19900d6 0x43ac20f477989ce 0x1de63bc8bf18332) (w 0x24d2870c4010331 0x107c0cc8d0d0426 0x2c3c48e50eb97e2 0x89c87590e511c6))) (q (q (w 0x6641da83ef1a1a 0x2c3e20f8bf121ba 0x152423e8b631ce5 0x1a745ef8685086a) (w 0x257a872c76f0eda 0x43942d985d3180e 0x24743e48ae11116 0x34340cc821f0e4e)) (q (w 0x2fc43bc90dd12ca 0x438449a8b0f083e 0xbd40f38be0883f 0x1de61138cf48e4f) (w 0x65c0f083fd21a5 0x107c4b388e305ea 0x306a587c2cb0332 0x2c3c48e8be1843e)))) (q (q (q (w 0x66420f87850ef2 0x43fa587c1991d5a 0x34c5e04bf18e3e 0x6641c38d9d1786) (w 0x107c5878646980f 0x25747f2838c883f 0x11c48638d1312d2 0xff42d985d31546)) (q (w 0x255c30e81990802 0x191c3bc8a9b1eee 0x306c0f9819907fa 0x66420086470ef2) (w 0x18ac58b8708871b 0x18744dc86e31b2a 0xe343a28af31626 0x10f21c6c199083e))) (q (q (w 0x44ec36a443d9aa6 0x256c6538f4b08fa 0x107c165862b20b2 0xbd44cf827b02ba) (w 0x258c4ab893511c6 0x40428a80ea8dab 0x4060ae81150666 0xe7e1df832f073d)) (q (w 0x2b4436a810112bd 0x267c141827d0c5e 0x238c17a82d912ae 0x25a449a82cb17ae) (w 0x2a8c335874e8203 0x109c21190d5087a 0x25a41cf810112c6 0x2c543f78843218e)))))))) (q (q (q (q (q (q (q (w 0x1f243e587cd100e 0x438c4ab8bbd02ba 0x191c48e893517ae 0x77420f82cb12ce) (w 0x664109821f044e 0x406480838d08c6 0x2b7c67d438d8eee 0x11ca1dfc38d083e)) (q (w 0xefe1df843d8202 0x118e1fe86271f3d 0x40fa323c3fd1f3d 0x10f411c831507da) (w 0x1ddc1df841f0332 0x445423943bf8202 0xefc20f81010332 0xf6c6a443ed871a))) (q (q (w 0x10f418c903f1e5a 0x4041df838d07da 0x40620f82cb0332 0x66408082251a19) (w 0x894603877708e6 0x1e14080c1990202 0xe343a29090871b 0x10e21c6c1990202)) (q (w 0x1d14819837f1b2e 0xf6e52e8968877f 0x3504080838d15f9 0x22c80141018332) (w 0xe3678e860a8333 0x26321f6ce0512d1 0x107e4c9898b0d9e 0x13a4800800120e5)))) (q (q (q (w 0x40404d838c887b 0x1a7c66e883e871b 0x1122239c1011312 0x40453744498702) (w 0x6ec14c81948dab 0x1812384c0ef0592 0x40457a46058202 0x1dde15886ac8e8b)) (q (w 0xd8c0df84bf00f9 0x7a446d436586ca 0x7b447f41e991be 0x316a0f4c1e903fa) (w 0x14623bcc627162e 0x3b4a3c2c1011eae 0x1c1443b483f8202 0x22aa46fc1010a1e))) (q (q (w 0x22ae08085bd0d52 0x2fba208c1650821 0x1bca390cd210e42 0x269c4a446f383ca) (w 0x1c7e38f896891ff 0x25a237dc6fb12d1 0x1b8c39546278c4e 0x1cbe371872e8e57)) (q (w 0x25a2316c6e30c59 0x1bc44b446f78dee 0x106e080841a8de3 0xd0220ac1010829) (w 0x1b8c29a43418dc6 0x72608081c88a6b 0x25a20e8c10103a1 0x1c744b447178e2e))))) (q (q (q (q (w 0x1d0608087408e3b 0x1cf23a1c1010e85 0x40439f473d8202 0x147e28f89688e7f) (w 0x25a2291c52312d1 0x1b8c29945258a4a 0x14de37185368a67 0x25a2296c52d12d1)) (q (w 0x40436b452b8a56 0x1b4608086d08daf 0x1b4a3acc1010eb1 0x4043ad46d38202) (w 0xfee08083fa8eb7 0x1d72251c1010945 0x1b8c1a1475d8202 0x1cb6371872c8687))) (q (q (w 0x105a38cc71912d1 0x40436c44178202 0x14fe080853e8db3 0x20b22afc1010abd) (w 0x2e2c4b4482d8dc6 0x269e3718b72933f 0x3002315c6e30c55 0x1b8c5d14a5d8202)) (q (w 0x1586080856094df 0x25a22b1c1010ac5 0x31b44b44af3979e 0x20d6080883495eb) (w 0x303a57ecc6312d1 0x320c4b44b0f8202 0x2c0e58189689627 0x2db25b9cd2112d1)))) (q (q (q (w 0x1b8c6894b6d8dc6 0x2e8e61a89689717 0x17b25e7cd2512d1 0x4042f745ed8202) (w 0x197e080865e8bdf 0x17da09ac13512d1 0x4042ff45f78202 0x182608086088bff)) (q (w 0x1842305c1010c15 0x40432546118202 0x235646a89688c97 0x25a246cc8d912d1) (w 0x40432e425984b2 0x1a6608086988cbb 0x3652357c1010d5d 0x373c4b44c018dc6))) (q (q (w 0x303e6918968980f 0x31ca61ac6e31ac5 0x2a9c4b44c638202 0x31b63718d54954f) (w 0x25a2639c6e31b59 0x32544b44c839b9a 0x329e7018968992b 0x235a66ec6e31bd9)) (q (w 0x38d44b448d78202 0x344e71d896899eb 0x25a2690c1011d09 0x40421746ff8dfe) (w 0x1fb608087ec885f 0x25a2691ced912d1 0x24f44b44d259dae 0x1dd60808774927b)))))) (q (q (q (q (q (w 0x25a2660ccc112d1 0x40476e41d983b2 0x354e6ae89689a93 0x20426aac6e31b25) (w 0x1b8c5bd48118dc6 0x28963718a2496f7 0x21c23e9c1010fa5 0x1b8c6d548718202)) (q (w 0x21de08088769abb 0x25a256bcad712d1 0x4044444d639e12 0x316e62d89689113) (w 0x25a26c9cfbb12d1 0x40485b4d959f72 0x180608086009b2f 0x25a26d5c6e31f61))) (q (q (w 0x34a44b44d459a8a 0x36b63718fc69a53 0x25a26e1cdc312d1 0x36fc4b44dcd9da2) (w 0x234e08088d29b7f 0x242e080890b12d1 0x25a26e7cfef12d1 0x3fd44b448a19142)) (q (w 0x266e080899a9bdb 0x27ba4dac1011369 0x410c4b449ef8202 0x2b3e56789689c07) (w 0x1c4a702cf7312d1 0x39a44b447138202 0x2d9e5b389689c6b 0x27fa71dd02b12d1)))) (q (q (q (w 0x4043dc49ff8202 0x2f660808bd88f73 0x3bd21c8c1010721 0x4045034e698202) (w 0x282e0808a0a940f 0x283a742c1012151 0x40450a4a0f8202 0x2aae0808aaa942b)) (q (w 0x43ea2cac1010b29 0x40453b4ed18202 0x3b4e3718faa94ef 0x25a251ec1011479) (w 0x40452a4bef97de 0x295e0808a5694ab 0x25a2458c1011161 0x45ac4b44e4f9c9e))) (q (q (w 0x3b66371917c9daf 0x2ad2554c1011551 0x1b8c2ed4ab58202 0x3b768d089688bb7) (w 0x25a277ac6e32329 0x40413740018002 0x3c26896896884df 0x25a222ac45512d1)) (q (w 0x47144b44f1da1be 0x5c608081709e97 0x23020e7c101039d 0x23da460c9690202) (w 0x421c4b448f78202 0x1fce08087f29ee7 0x2ee259bc6e3166d 0x4041304bb98202))))) (q (q (q (q (w 0x31160808c4484c3 0x186a253c6e3094d 0x1b8c297461b8202 0x2bbe57789688a5f) (w 0x25a237cc6f912d1 0x40cc4b44aed95da 0x1cc637187309eef 0x25a2157c101055d)) (q (w 0x4045d04a05940a 0x347e0808d1e9743 0x41fa44bc101112d 0x4040074f9f8202) (w 0x3c467888968801f 0x4fa523c101148d 0x40456a413f8202 0x30fe0808c3e95ab))) (q (q (w 0x1422513c101144d 0x1bd44b445098202 0x2ece0808bb28deb 0x374a6dbc1011b6d) (w 0x4046cc4dd38202 0x37960808de49b33 0x25a26f8cdf112d1 0x1b8c6e44faba352)) (q (w 0x35e63718d789b93 0x1bb2731ce6312d1 0x39044b446ed8202 0x27c608089f09c83) (w 0x36f25cfc101173d 0x40475d46e38dc6 0x3ac675889689b7b 0x25a2424c84912d1)))) (q (q (q (w 0x4045f14dff9bfe 0x1466080851897c7 0x25a275dd0ab12d1 0x3cb44b44b5196a2) (w 0x3cd679a89689e5b 0x25a2721ce4312d1 0x4047b4471b8e36 0x132608084c89ed3)) (q (w 0x20f2521c1011485 0x40445e483d8202 0x2bfe0808afe917b 0x343a616c1011859) (w 0x40460c4d0f8202 0x38c671889689833 0x170a517c101145d 0x31344b445c38202))) (q (q (w 0xcf619e8968989b 0x2802237c10108dd 0x4043af4a018202 0x202e40589688ebf) (w 0x25a279dcf3b12d1 0xd444b445278a4e 0x3e167c2896886a3 0x427d8c10120d5)) (q (w 0x4047ef40118202 0x3e0e7c189689f73 0x25a2780c1011e01 0x75c4b44f819f02) (w 0x30360808c0c83af 0x401237ec6fd12d1 0x4047144fbb8202 0x3f1e08090069c53))))))) (q (q (q (q (q (q (w 0x25a27efc10120b5 0xb144b44edf9dbe 0x342e6858968858b 0x25a2647cc8f12d1) (w 0x4047ed4fefa33e 0x386e70d89689fb7 0x3faa7fac1012091 0x4042424feb8202)) (q (w 0x3fe07f8968890b 0x25a20ffc10103fd 0x3f5c4b45005a096 0x186630c89689faf) (w 0x30923b3c1010ecd 0x40452d4c258202 0x401e080909694b7 0x3e5a1a9c10106a5))) (q (q (w 0x4041984f978202 0x40ae81e89688663 0x32ba3e2c7c512d1 0x17944b44caf8202) (w 0x319e0808c668bcb 0x25a2819d0b312d1 0x404849503ba076 0x391672289688203)) (q (w 0x25a25f8cbf112d1 0x10f44b4446388c6 0x167e2cf8968887b 0x25a23bcc77912d1) (w 0x3edc83947218e42 0x37606e897c92d3 0x336a7dbcfe7130d 0x336e1b6874f0ca2)))) (q (q (q (w 0x25827d4c6211f51 0x32cc3054fe79b2e 0x266c1d04cb38b7e 0x16fe0b085bf078a) (w 0x186a4cdc5290ad9 0x1afc601503d8ae6 0x4092601c76f0eda 0x26ea812c6110c42)) (q (w 0x256a821c9b10af6 0x3c125d9c9651766 0x21c44bc4f058a0e 0x1b5c4a3504992f6) (w 0x416e58a86d6a097 0xcbc83083570dd9 0x24c21abc5f70f42 0x3e1a817c9c7205e))) (q (q (w 0x41d441350618ca6 0x7ec74d506b87de 0xbcc32988d09d37 0x41d61ff8bd691a3) (w 0x3ab283fcbc712cd 0x1254636508783ca 0x17b44345091886e 0x425e65088e2a127)) (q (w 0x84e109820d198d 0x3e4a035c06b0859 0x214c2ff50a98412 0x3152859c6032157) (w 0xe1c03550b7809a 0x7ac0f8890112b2 0x2ca42398e5ea18f 0x256c6f5800b12be))))) (q (q (q (q (w 0x28ac25a8d91004a 0x42c06b8439097a 0x1c0c07681a5035a 0x5540ab867520fa) (w 0x25b401c874f17a6 0xc4c1f783e719b2 0xffc49a81e5123a 0xe1c2168401076a)) (q (w 0x21a40e440ed83ba 0x11ce851857d13d2 0x396c25a8b5117e9 0x77430e46759e12) (w 0x10e40a28a529b23 0x1dbc21684bd20d6 0xfbc72181351c9a 0x41ac2a8872e9c87))) (q (q (w 0x431c035876d06fa 0x240447183ef1c86 0x7ac0f78959123a 0x36444b090bd03ca) (w 0x2397c1dd126a 0x340c51584711716 0x247447185df0bd6 0x24d44b081e503de)) (q (w 0x328461a81889b23 0x2a8c54c8d0d2066 0x6260ee8d910ba6 0x299c2b580f30221) (w 0x2a8c2f0847108f2 0x2472088c12719fe 0x25844ea8d031d36 0x4460ee81890222)))) (q (q (q (w 0x6260f582011d39 0x24740fa81df1d39 0x6244b085e90ad7 0x425c4b045e19202) (w 0x2a660fd81f714cf 0x3ab40f281e114cd 0x1784533ca9912b2 0x364674f89609533)) (q (w 0x390e54c891d0bd2 0x1e4481882e30015 0x35aa3c8c03b024e 0x21a72fd0312196) (w 0x25ac3a38fcb0eca 0x2ddc03784771826 0x25842d98a911cbe 0x340c3c8895d0bd2))) (q (q (w 0x4940d38d6a810f 0x21e68180871faa 0x2fb45618a3712c5 0x35f4510811112ce) (w 0xdf44138e4d1b8e 0x391c035896b06da 0x25641f790c707fe 0xec0438935217a)) (q (w 0x17a44b08e4311c6 0x2a6448e85eb1a06 0x17ba088c1dd0bc2 0x1db439787031586) (w 0x431c035896b06da 0x24d485e895907de 0x32844b0811103ba 0x2945488c6e8bc3)))))) (q (q (q (q (q (w 0x103a063c0c7013e 0x2b5442a896320f2 0x1d3c4ae8ac30c16 0x44c093827104ca) (w 0x43240ed83212012 0x31c2008ca1080e 0x42c515895b1eca 0x3ad4804815484e3)) (q (w 0x9c40bb8b77080e 0x9c6200810b1eca 0x2ddc11c826d0299 0x6fc61483f107e6) (w 0x53606380d704e2 0x76c54881a31e6d 0x31c0a6806f16ee 0x432486d8238818f))) (q (q (w 0x31c01a80391522 0x53608881dd0bc2 0x5360a68a671239 0x9c60a6856b1201) (w 0x25641008cf112c1 0x9c40a689010802 0x7ac60d89608403 0x24041388201126a)) (q (w 0x37a20a6c1dd029a 0x534471811103ba 0x2582100c4010223 0x8044ac820319fe) (w 0x4460a688e30222 0x24740f081f71d39 0x4460a688e30222 0x238a0a6d08712c1)))) (q (q (q (w 0x784480896120e6 0x100449a81df03ca 0x53448e4201923a 0x34c1da8d3c829b) (w 0x4444b681dd00d6 0xff4286895684e3 0x13bc138838712d6 0x4444b681dd087a)) (q (w 0x194c7a742718b66 0x258c5d8844112d6 0x1844622896517de 0x259c4af815f1966) (w 0x40042a3854d12b6 0x13d427784e909f2 0x16cc088896d03ba 0x784471827112ba))) (q (q (w 0x24d410081df1202 0x5360a6891d0802 0x10540efc5ed1025 0x25b41e7836d05ce) (w 0x24740a689590222 0xbcc34b90e883c3 0x131402d8407129a 0x2ddc04f8b2901ae)) (q (w 0x3cac83985b30f7e 0x24044b484f912ce 0x4444b683cf03ea 0x238c0ee81e3126a) (w 0x25640fd896103ee 0x7860f0891d029a 0x255c62284551025 0x253420281590daa))))) (q (q (q (w 0x340420381db12ba 0x78401c80210292 0x13e42a3854d12ce 0x16cc1e7836d1e56) (w 0x25a44b6895f20e6 0x78c49a81f51202 0x7dc47181dd0222 0x5344ac81fb12c2)) (q (w 0x22ec4604021923a 0x255c79580d312d6 0x16cc4b683cf080a 0x24044b4895f20e6) (w 0x4440f1893503ea 0x25840fb88e303ba 0x24740a6895903f6 0x3f5485e40218042))) (w 0x41c216800b12b2 0x1bc0ee81ad0346 0x3440ee81570042 0x1a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,220453289410566),(7,435608955238943130092068502454892681674762),(8,309514329630070904713856147473),(9,1188999232510689289),(16,1277985),(25,370271081194294296269087961412092477669382),(32,435805674616520401644369838214),(41,2535581004225035443403865492676622),(53,106115490054304),(59,66498483964537087903039633),(60,76472122120488911333630093),(62,544755279439118145865691332752),(63,864778000343892001),(66,117578587760862821385158673),(67,76472712272169237013012625),(83,435807790716356108556700885127),(86,113809185431598),(90,8670956121173276352647),(92,927837191354318991),(93,117658348617879),(95,100953386305333496042348558),(99,626464156702155485953305747592),(104,67706634989368825942704161),(109,563016481593196636),(110,8855301948774091194429),(117,127242468005662085500534803),(118,75262753506940774800695329),(119,8117414157133615882380),(120,116560246309013),(125,102266997989531),(126,121510397894811),(127,1121530462801969266),(128,56220806644775441016283158),(134,76472675203001665288863776),(135,465519862336850895076083253388),(136,2072609),(143,3172948079714691530758),(145,36574286124867380379582496),(152,13577312604388663763017),(154,9335020892325443477618),(157,130869503709918554684006414),(159,117277610963797497126060049),(160,6936809416135599331503817682403334),(183,1288047087694594070),(184,3579082724901046706193),(185,27202970889757340920266758),(189,183623744012302),(190,120407060603014),(196,6509830169),(200,1288047087694561294),(201,1139534414675976345),(204,12322888959833657303057),(206,1139543212648112304),(217,1008911880251703329),(226,1540279456911474758),(227,1288047087694594062),(228,193520556769312),(229,10551947470165627813902),(230,129207784546506),(231,50583642456090),(232,1585320401323098144),(233,1139531115805270173),(235,616566985868133326891072610418),(236,9335038901779036323954),(239,321),(244,711652313672458273),(249,711654513233231905),(252,139104932995150),(255,53332219731985),(263,963876433935130769),(265,1117016413451837497),(272,495234353174107023802549567622),(280,222104838832168),(292,1040455773166362759),(294,126456253759655),(299,1612345298024603689),(300,1139540462795399282),(302,66499000698567076326113426),(304,130868618266211813188427790),(305,4132543599405718667321),(311,11807033183448947097632),(325,9150593972440189042721),(329,1139547611097522401),(330,9335174030109292626078),(336,9298240005718076661856),(340,124836680667673518697349151),(341,309519165923766794971609792538),(343,11806208973589243486237),(348,1139543211708227729),(349,1139543212648104124),(351,968389380619354264),(352,8855504605810728960144),(353,1558361475721682970),(354,139104932823154),(362,11142342363015744405542),(369,118210990121095),(384,33851841631294956146851856),(393,869295894763380881),(402,1080969475564880016),(403,1139531116543705242),(404,1080969475833340048),(408,2515303550009019421672902249234470),(412,102816485367922),(413,99517816004722),(414,1017931725836279922),(416,98968060182643),(417,102266595065971),(421,1558296054712647754),(424,76473745587108479151587442),(425,1012672735236750103585097056288),(426,3408064),(427,4243233067197262110767),(428,126034796609696959604080660),(431,66497783073830679860101260),(434,66497746189357978435690640),(436,1433658),(444,3874104517194728964120),(447,136903493427381),(450,136905372475561),(454,355810211233259546),(455,136352328261784),(456,11806208971939372072977),(463,11585073224685896048666),(468,1139540462862295195),(479,1121528812058190005),(493,1139547609016713330),(494,1044962121572753543),(500,113648177664781274600841272),(502,118207567519858),(508,1135012671898730652),(509,193520556802080),(519,1540279456911376406),(520,856757880895007686586643243027),(521,1531950),(523,1441187618913452064),(524,52174409879666170436268455658409508870),(525,1441187618644951072),(526,309519165923766780676683456544),(527,623994323982949520452337795132),(528,6678437513345541177480),(532,1540279456911474710),(533,1053963823470985419),(535,19109802627395240610011181250073182240),(536,216059672625224),(547,25995004526041467670028294),(548,136903493329049),(556,8671010164368804798598),(561,71335294367415393269940338),(567,34155438253347557710372878),(569,29319661214933794181865497),(573,136355549880457),(578,20771520163811004558456401839370944518),(585,1139539912234213546),(593,193520556802136),(595,579422134970316159343226077299),(603,995415378242396298),(608,507612242114560930430376452250),(609,1558295504352788506),(612,35738154893344),(613,183623744045126),(614,183623744045070),(615,12617969311018801217558),(616,1504245711217672206),(619,1121528813870399654),(631,15101231249),(637,124523824041332731275509792),(640,131956429406352),(641,123159598186640),(644,58830449360938),(645,856689267197407851383156326406),(649,12618090908207934595091),(651,916177787583101432530488442964),(652,927820690223259674),(655,118211795902578),(657,120410819158130),(658,117112149532786),(659,8892371096552592826482),(661,118211661160562),(662,120410684416114),(663,69521278363136448215449715),(665,963886882650996851),(666,981901281160478835),(667,981902380672106611),(671,17594266599438),(686,326708294157513406181957256344753058005006),(687,19647110820264355939139598),(688,37782916774058281973399612),(689,53332488683552),(690,29319845722916825407553565),(695,1121523314097250473),(697,136349642924089),(699,1824024375511933004),(704,1117015863091470423),(714,436899197472727065),(717,1585329197751664672),(718,563016481593032760),(719,136901345615986),(720,10551803340134145040406),(735,940939013525403961419945697309),(737,1010265461108056590888569397277),(739,5030631862445970881631764957560864),(742,37480131907821365445066780),(744,132506252452059),(749,9335169526510470668403),(754,1139547610426384498),(758,413),(759,66528238829624),(760,105563720744993),(761,127008022667399),(762,3023201),(763,432),(765,1032479775902164654429017956383),(766,100949106403997718168330257),(767,420),(768,3579082699059637731350),(769,12618090910408166268950),(770,711612174988214294),(771,14429577351),(772,416),(773,428),(774,1008911880251736097),(776,424),(777,35063091961364546388115530),(778,100957481266341228218777670),(779,15090940898005362073618),(780,8597223188074167689330),(781,35737886392352),(787,129208120270962),(789,15436898419),(790,15705333875),(802,124807925784691),(803,8707921672961107804332),(804,76171514199766513923932334),(805,32438948806682),(813,2535600817311215525832639180537896),(814,17594266632214),(815,931039717331005828323848421448),(817,297139463225581012236298698758),(824,1062978719844090062),(826,990912328974844018),(827,8855486620552029077654),(828,9150670557827942449320),(842,8670987641972487217325),(844,940939013525403965817992208413),(853,15348200029416728420384),(854,33853944816841031007174696),(855,4612172457219889520669),(862,1504253408134668358),(867,113259361591311),(868,623996742093032377854448730280),(871,4612231017211802509372),(872,202317723697256),(873,1657386792527921200),(875,202317723697200),(876,202317723664432),(881,1103501769634365555),(886,63779392602162),(888,134705409843314),(889,37783101309056310470500381),(890,9039895508444775866482),(891,124808731189362),(892,1139547610090717298),(893,134155586650226),(894,74961555222847426533671026),(895,9335070435223637811314),(896,15237492522483032907790),(900,2631807835409711127757329213258795449840803980),(901,32342123337914710390685710),(902,16711753845),(905,931043344219167655751412285492),(906,921139219441970303187357696050),(907,139104933027954),(908,136905641074802),(909,1121525514999603314),(910,139104664330354),(911,139104664068210),(912,76171477279255118063509618),(915,34153888587224431340994577),(917,1135043461982617715),(918,1135043461982355571),(920,1135041810433212531),(924,309521583406471128460841713695),(926,1693419988130267224),(927,1693419988130267192),(928,1693419988130136120),(929,1693419987324829752),(930,7584153648),(932,1121530463137374361),(938,826975986208353579166975197254),(940,1711436585663037532),(941,1711436585663037500),(942,1711436585662906428),(943,960756330244797690802749276192),(945,128655343083563),(947,66196436693304502038814734),(953,562985691509030944),(954,6510280736),(955,33853944816841031007215656),(956,4888642616122284800380874622828658),(957,479173070429046761497146760641006253752326),(958,309517350985362219609727647761),(959,8633778867208884707359),(960,1585333595798175776),(961,36574175444388092030746649),(962,8043708259924848148511),(963,96718677764131256539545629),(964,1441187618913386528),(965,213856219643910),(966,8486466158039661658246),(967,216055242899462),(969,213308745809960),(970,220457719136328),(971,222652312666118),(972,224851335921670),(973,224853617901608),(974,34156139337718097458356256),(975,1035949424760234190),(976,3547451),(977,4612122915974116933661),(978,145686498721798),(979,3318025),(980,3350797),(982,23575750664013640577925126),(984,3481873),(985,3514641),(986,3547409),(987,563012083009732650),(988,29319845736439718850330655),(990,3547417),(991,8154420235271450837128),(992,1008927827197239452),(993,3514653),(994,121510330515570),(995,3023135),(999,3514655),(1000,15906717873),(1001,414381198463688733),(1002,216057524879400),(1003,3187043),(1004,220455571390504),(1005,3187015),(1006,990912328437547147),(1007,3186983),(1009,25390246441290881143463942),(1010,3186987),(1011,32038452888361113923944458),(1012,164378196393990),(1013,3350827),(1014,19647258394225192691040270),(1015,3481903),(1017,4169432561411038691342),(1019,1139547611030405333),(1020,3186995),(1023,3219787),(1025,297122838540062315287765139462),(1026,3383611),(1027,3416379),(1029,309519467786282299260091490318),(1031,3350845),(1032,134705007009907),(1038,3547457),(1039,5608458752491461664792),(1040,28110587807869520008265734),(1041,3318091),(1042,222656742391880),(1043,106115288629401),(1044,11806479192865622130736),(1045,224306009833544),(1046,1062974317032202355),(1047,179775788908616),(1048,1058459725174284427),(1049,1062978720179241074),(1050,3579064710499651502097),(1051,181972664418344),(1052,563003285842886688),(1054,36574175471421786570489870),(1055,56630687948814),(1056,614090803521092522910729764896),(1057,3481935),(1058,3514703),(1060,9187518997333362139250),(1063,3383639),(1064,3121495),(1065,3449175),(1066,3514711),(1069,1085497268139204777),(1070,1292583126337929242),(1071,68727060914280),(1072,3514715),(1074,222108463186019),(1075,1139543211641249949),(1077,75264635128894884081246356),(1080,517972787932479526),(1081,10551749296938616569873),(1083,63779392733266),(1085,4464634540575601393696),(1086,2941249),(1087,10551893412126692392977),(1088,3481959),(1091,111230326070596811302109232),(1092,292766414593589277),(1093,3416427),(1094,544999334170386520),(1095,1504330932227366926),(1097,8892393622247848026330),(1099,11806208973589243494429),(1102,139104597278781),(1103,36573880323514957748928556),(1104,120410952876146),(1106,3383667),(1107,3416435),(1108,3449203),(1109,563013732679770189),(1112,292764765259038737),(1114,86446239585456102966550542),(1115,3088737),(1116,68727060914224),(1117,563016481593065532),(1118,4169450585156269506592),(1120,563012631691485213),(1121,132504104632497),(1123,8855491084563197567006),(1126,4612231016111216959567),(1127,9298244509318241558704),(1128,299615645461932316530670166048),(1129,32989308665882),(1130,124259646742642),(1131,4243215057748501389391),(1132,124259109585010),(1135,4612231017210795745367),(1136,1080969473349263407),(1141,27808651491857247890653213),(1147,539804123670973299462550839318),(1151,9150296712870456139806),(1156,1117015867252736089),(1157,53801811172330366824841242),(1158,66526963761184),(1162,66526963793952),(1168,1085496717980688557),(1175,1139547610761625714),(1182,1121530463406276722),(1186,28455182449),(1191,1504255607157899334),(1192,1139534415481421978),(1193,1080959577744744497),(1194,9150639005139001606187),(1204,123709756219537),(1209,9150593984536695742522),(1220,1504261105521385486),(1223,136905372278937),(1226,10551830369978246414353),(1229,120410952876179),(1231,986406529451376754),(1234,1053963273782313099),(1235,1103499570611110003),(1237,27808651527885493341773846),(1238,7896134288640320413774),(1239,9298167937122211668057),(1242,481918149437308975),(1244,132506252451997),(1250,1292581477406097430),(1256,9298276032309361516649),(1258,118210990170265),(1261,4612194960923368480800),(1265,113813011112078),(1266,968358042658816138),(1267,11142342353119804121105),(1268,3383583),(1269,2629919),(1270,9150621011629736509529),(1271,35738154827808),(1272,34155069282443883503108113),(1273,9150666047626010296409),(1274,10551947470165694996502),(1275,5801383230797183359292692140400662),(1276,6420237140058287759494),(1277,563003285909995552),(1278,3449209),(1279,26391433527334),(1280,4169450585156269572144),(1281,8264979067335235330075),(1282,8671014676764323889266),(1283,53332421484576),(1284,3383599),(1285,32989308600346),(1286,1585320401054474271),(1287,2398328957001978265617),(1288,83022926962826),(1289,2892063),(1290,355801964828868625),(1291,6862999541770848927915),(1292,436884901942657053),(1293,74962256311735308865028210),(1294,508942496047685664),(1295,14508844018487257410519054),(1297,1058466873409683663),(1298,121510196109427),(1299,409845160357371918),(1300,66528037625904),(1301,14228775057),(1302,3547423),(1303,4543735176413940246811616043212814),(1304,2515318405289453831147565816905772),(1305,37783101309046414865981457),(1306,11806425149669892284448),(1308,14508844018487257410486286),(1309,563013732679901276),(1310,8043483010116975058958),(1311,10551947470165694996494),(1312,1085496717980844237),(1313,4464621021528234131473),(1314,1008911880251637793),(1315,4464621021528234262560),(1316,86446239720617418101612566),(1317,708167595791243854139286085654),(1318,4206091864026900660242),(1319,1139543212782157992),(1320,1135043461982617785),(1321,14430052502),(1322,66527433523256),(1323,510087517066062468189822115862),(1324,102266997989522),(1325,19647258443765338347929626),(1326,3579064714900315308054),(1327,1139543212648317130),(1328,3121505),(1329,136905574195401),(1330,14462787817083144306712),(1332,720660062952030265),(1333,3514721),(1334,2892097),(1335,1135044010866016371),(1336,1139547611097522345),(1337,11142887365091176865806),(1338,139101174472872),(1339,436899193714614286),(1340,708167596529302768272017711126),(1341,1135009371148263485),(1342,563003285641101341),(1343,102814874558598),(1344,3383643),(1345,2892123),(1346,2842939),(1347,2580767),(1348,309521584070576447957808676896),(1349,12765664863547799822362),(1350,37783211944482009621430304),(1351,33853944816850376856010792),(1352,87421711769734),(1353,26599578080260235488083990),(1354,3099395317540793450536),(1355,1008893188151312417),(1357,139103322103968),(1358,123709890977999),(1359,986406530055225478),(1360,15101231311),(1361,139103322218696),(1362,1139531116141191322),(1363,120410953269362),(1364,409860003831472150),(1365,19647258394225192422604814),(1366,70730204160229230425260170),(1367,10551893420373096783894),(1368,309521584070535900715876286496),(1369,123709890879645),(1370,542278793642921171429886263318),(1371,1139531664487506066),(1372,12987016787981636984849),(1373,3088727),(1374,123708481208477),(1375,3547439),(1376,139103053766856),(1377,136354475982937),(1378,2892119),(1379,3416445),(1380,1139547609620979900),(1381,123705796558926),(1382,213310893555784),(1383,139104932528242),(1384,31131758528153741401669642),(1385,1302586),(1386,463919145969901590),(1387,1139547610090455154),(1388,85765866643483),(1389,3383631),(1390,34155733468823776454246414),(1391,139104395993309),(1392,3416411),(1393,792349332072929274772731658272),(1394,1044962122311319758),(1395,76473450479735696445317318),(1396,9187491964736656015496),(1397,123709890199664),(1398,139104932921458),(1399,616562451916671906465533198450),(1400,23879015370789649801011222),(1401,1017933926604423282),(1402,9298276030116244635762),(1403,12618036865013211848726),(1404,1085497817761079469),(1405,1085494517078286505),(1406,1139547610761887858),(1407,1657386792527601681),(1408,1540347076943732806),(1409,9335133493865563725938),(1410,8486340029205837258813),(1411,9298212941231439749181),(1412,8634112177563386011744),(1413,136355885326525),(1414,66196252509633430609363084),(1415,3579064684661128249366),(1416,8486340030308973068315),(1417,1139540463198052466),(1418,3481969),(1419,8892389117548709028058),(1420,2914918847612801204241),(1421,1135030266030686301),(1422,129206173802669),(1423,138554573168812),(1424,131956429463696),(1425,76473561110659443088392348),(1426,86445058993852977741291542),(1427,128657491845258),(1429,136352328261805),(1430,8634062628076712550547),(1431,183632266838030),(1432,1504320478343520270),(1433,986406530055766216),(1434,123708950970525),(1435,9298280541963484291187),(1436,66496823744058005491163275),(1437,98967926169768),(1438,12765709902292852490266),(1439,28723617905),(1440,32340684347767820887670790),(1441,11142315338119445266446),(1442,117657945956491),(1443,139103053766684),(1444,1837521980254421017),(1445,13651153631026661179442),(1446,1121523863450353816),(1447,16174973135),(1448,1058466873409724530),(1449,129207784136843),(1450,1058466322848465038),(1451,72846488503903778604712080),(1452,129207784038539),(1453,1657393389933256808),(1454,1139543212648317098),(1455,1139544862318485724),(1456,111830102944390724457275474),(1457,1139531116342493384),(1458,986406529451647123),(1459,990912327095312498),(1460,3481963),(1461,139104060407989),(1462,9335169523761758765171),(1463,183631797149710),(1464,103916332540050),(1465,76171477279255118197964914),(1466,1842020078430904330),(1467,87421443301514),(1468,19647258394216945615552526),(1469,9150688572223633391731),(1470,123709756661920),(1471,1139544860908855483),(1472,1932092074401251350),(1473,1080943079768596527),(1474,1139547610694828146),(1475,14020088508102268911676),(1476,4206091864026900660247),(1477,981902930495455347),(1478,1657393389933256752),(1479,3449191),(1480,1040449725315760270),(1481,968390482010407111),(1482,123709890977992),(1483,7084252354570109820987),(1484,7084401006900703273116),(1485,986402131404865678),(1486,14228750535),(1487,19647258389713345988214801),(1488,19647221500728248306376718),(1489,1121528813870293106),(1490,15200626076826045120544),(1491,1121528812528042168),(1492,123709823377559),(1493,1504245710949048351),(1494,16711614569),(1495,16710967353),(1496,1121530463741853896),(1497,1053955569750859818),(1498,123623216985036756824997898),(1499,9335151511563212128460),(1500,1585320401255899168),(1501,58337054090517623562469515),(1502,10551803340134145040398),(1503,240187269024894923367306575878),(1504,15638102220),(1505,15101173920),(1506,1058470170803470504),(1507,62128917250080),(1508,139104060407869),(1509,136349643120727),(1510,1842040971433844776),(1511,1139534964968824946),(1512,1058466323049865370),(1513,16712106153),(1514,79167991570447),(1515,95667175546895),(1516,3579078226246335963158),(1517,120410617782426),(1518,5801279234161443803774831741747232),(1519,16175079636),(1520,139103321989277),(1521,3579064684661128249358),(1522,747746613439932897057971732522),(1523,1139547611097522389),(1524,563003285842837578),(1525,27506161805062804009533446),(1526,15503794342),(1527,1099007517198532722),(1528,9335133493863415980146),(1529,139104597278893),(1530,8634067138824709456076),(1531,11806479192865420607517),(1532,1080987619922919581),(1533,16175079440),(1534,7505387856700126030729720984199195),(1535,13356005721448725102666),(1536,9298280541963484373107),(1537,9335137989766931775669),(1538,138542827675707),(1539,9187564045425672831090),(1540,12766061198457352970266),(1541,131945757810735),(1542,4464548950738848653329),(1543,1062978720179503218),(1544,1085453832127946897),(1545,66526963794007),(1546,64987548258139110620332170),(1547,7121289985950399856793),(1548,409860003831472142),(1549,139103321718941),(1550,900821639964467334),(1551,32039412254177976394006534),(1552,1139539913509396685),(1553,1139539913509298381),(1554,409868250168680467),(1555,1040455772025503878),(1556,8117283551094550700171),(1557,623993417178057513059625566343),(1558,481917599077490714),(1559,11806461178465904492561),(1560,8670987639222433071242),(1561,4169401059855831392281),(1562,1040451375120064627),(1563,563013732679901244),(1564,1860035030454779926),(1565,132506251952285),(1566,8634058125027579117706),(1567,4169450592853790425102),(1568,1058459725509836934),(1569,14430126215),(1570,517964540790104090),(1571,932356186828890247),(1572,968389382498762887),(1573,26297235985448724523532298),(1574,9187564045424867795058),(1575,1035946125889749192),(1576,9335174030111171895441),(1577,13208413754460270772294),(1578,12765664862997775466522),(1579,136904701657257),(1580,1121498023584923801),(1581,71032952232058840738758770),(1582,66496823744058005826723980),(1583,1040455772629491847),(1584,136905574195431),(1585,7707625170669437038695704552898632),(1586,94904624852840169098043423),(1587,940931153109499728499986358304),(1588,139104932823221),(1589,12765561280205473407007),(1590,8117553798412569755763),(1592,1080969475833340078),(1593,138555176853619),(1594,1139540462862172328),(1595,307042983687456023622700843014),(1596,986403780672577675),(1597,13208990287230585815110),(1598,12987016787981905813536),(1599,11806479192865622065184),(1600,8707921672962785788108),(1601,76473745654661923538010226),(1602,129758144512075),(1603,8670983144970466771151),(1604,104576695564619044209549341),(1605,98416425255046),(1606,127008023134415),(1607,8338896712343852466290),(1608,10551893412126692425745),(1609,23878867747289217819189265),(1610,9003029041347177382002),(1611,2914918847612801204238),(1612,114852565094406983399596124),(1613,299615645461891771489036132384),(1614,186368428949510),(1615,14905261979072161218600),(1616,139103321661585),(1617,136905573769387),(1618,8855504629451973951669),(1619,986399381619105906),(1620,9335174029561348718773),(1621,277330306866150151540777033775),(1622,132506251927705),(1623,58829979639878),(1624,8892393620046609809580),(1626,2515296122368783587787465577086982),(1627,1414190210337841178),(1628,436884902009831455),(1629,129207784546474),(1630,1139544860908806301),(1631,9298240006267967611082),(1632,76171182131349938308202610),(1633,9298240006267967471818),(1634,14428987415),(1635,136352327991353),(1636,87420973490319),(1637,1666466560019808338),(1638,128658296430691),(1639,76473561187229983072297136),(1640,198463056855046),(1641,9335137998015014060238),(1642,8670956116774760177821),(1643,12323415953562860642318),(1644,106115557032093),(1645,13577925166511726657593),(1646,981902930159935603),(1647,86441406191734919298015257),(1648,15100780689),(1649,1013423728497139759),(1650,30830486416546749686562822),(1651,76473745650166570851860680),(1652,120960977551387),(1653,9335174027361318961352),(1654,76171182131347190535807180),(1655,75264524642109967228846280),(1656,139103321694353),(1657,16711614581),(1658,968387732828217458),(1659,711653963477475462),(1660,12765709898993713274909),(1661,1139543212648267957),(1662,544757697290793403921059741836),(1663,139103321710749),(1665,139103053611165),(1666,9335137998562219237521),(1667,9187577553474702426318),(1668,37480832969660159670714408),(1669,1121514519010951282),(1670,139104395993248),(1671,14020088509751939129436),(1672,12765628834200420999194),(1673,986406529787306098),(1674,1085494518957662409),(1675,15089792453708613804042),(1676,104580717454789895864901658),(1677,1121523315976626377),(1678,10552551026191699140667),(1679,2170366398229017461856369264246802),(1680,11806208973589042167833),(1681,8338914727845094899826),(1682,1017933926738862194),(1683,1044962121573015718),(1684,1139534962686836850),(1685,1837521980254511180),(1686,87416476147727),(1687,116008611299462),(1688,1085496717980950733),(1689,68725986557981),(1690,58033051536486213498437649),(1691,500954132654754361014874962027194406789152),(1692,1630361895557636173),(1693,292766414593564689),(1695,1058470171138973835),(1696,1581102),(1697,134702188298408),(1698,1017931727581429874),(1699,127008761258150),(1700,11806208973588706598929),(1701,127008022642823),(1702,14430126281),(1703,33853944816850376856051752),(1704,105565599809583),(1705,8338914712448710787186),(1706,1135044010866090099),(1707,1139543212648259791),(1708,1058470171944542347),(1709,1044962122310992040),(1710,9335169523209788039283),(1711,7416419864085382987911),(1712,815239503753166984),(1713,9298276030114096889970),(1714,14429085719),(1715,120960977158219),(1716,8043618172539943247899),(1717,7416298266895443984529),(1718,6789217058629136621704),(1719,139100906021032),(1720,1058466322848489614),(1721,116008611340426),(1722,121510733349021),(1723,136904767873081),(1724,9335038907277064642675),(1725,118211392823431),(1727,13651113095329265180691),(1728,12322780866295170981919),(1729,9335137998015014060177),(1730,127008023060630),(1731,1121523866068074670),(1732,1058466323184050376),(1733,1085496717980852429),(1734,837765199746654363),(1735,1121523315976560841),(1736,15032655889),(1737,120410952753266),(1738,1099002568590942322),(1739,6510313504),(1740,66194370657973198062354454),(1741,1139539913106604205),(1742,136904768495769),(1743,1121528813870399662),(1744,11806479192865622130720),(1745,14020088512500852293692),(1746,284744042610167870445854998534),(1747,19109254895859496708051656836041007114),(1748,1139540462862344349),(1749,9335169526508390031475),(1750,9335169523759611019379),(1751,13577366650333239451695),(1752,111229698818183583327068231),(1753,29319735037954828017942534),(1754,3506368),(1755,53332421115933),(1756,1139539913106366621),(1757,1139547611097555113),(1758,14020088509751536082989),(1759,9335174027361318928498),(1760,14832795848),(1761,1121511768487010418),(1762,102266595254418),(1763,53199119357155448965939336),(1764,9187460449436949430387),(1765,1062978718434410635),(1766,1017928976990093426),(1767,120410953293938),(1768,9150666051479267893455),(1769,12987052816778924843040),(1770,9335110971468507898056),(1771,554663635604321152065554440225),(1772,113809252556943),(1773,32039633624114613744893962),(1774,921139219441970303187357958226),(1775,1589849285690908694),(1776,1139544861915488429),(1777,1103511116020621519),(1778,37782510941182860168790047),(1779,75264524669136513130995919),(1781,986399382491603098),(1782,1139534963089514610),(1783,11806479223652350337056),(1784,1121528813869736050),(1785,7261360160768925175141195976376392),(1786,102814001127439),(1787,1842034374364004401),(1788,777460801270952862130324717608),(1789,15101231182),(1790,136355549880488),(1791,1121520566325100658),(1792,16174424142),(1793,1139547609687883890),(1794,1139547610694869106),(1795,102266997989527),(1796,1085497268072095913),(1797,121510196502728),(1798,2140056527769685803014),(1799,1139547608614240440),(1800,1035945575932190859),(1801,34156139369260888915304480),(1802,1040445326933483655),(1803,9187564043226314031272),(1804,13355924648406880313355),(1805,8265127751551598854258),(1806,134702590951592),(1807,11806425149670160719904),(1808,113813212414094),(1809,136904701190297),(1810,15906537672),(1811,5801363416200768434147452510797846),(1812,4169432588352093552672),(1813,4612122900030191558685),(1814,235301998436383),(1815,5903674262249538740366),(1816,139104932405362),(1817,986402131471908998),(1818,1058472919582457970),(1819,1139531116678127770),(1820,118211594543305),(1821,9187537021625127215218),(1822,139104932528309),(1823,9335174025712856965339),(1824,1139531116543623282),(1826,1139540460714762354),(1827,869298093518168209),(1828,1585329197751697440),(1829,205060126621702),(1830,106114953126033),(1831,1121528264047370354),(1832,53332220059680),(1833,103372308171035324489285654),(1834,116009685147786),(1835,134155586912370),(1836,138548934877277),(1837,120410953375858),(1838,851283140420542555),(1840,134154512908402),(1841,1139547611097522290),(1842,128651249983597),(1843,1116980128896524377),(1844,355810211233259542),(1845,138548934615101),(1846,118211392749703),(1847,990898031631278097),(1848,1139547608681250930),(1849,119853948723275),(1850,103916399558813),(1851,1842004685268148230),(1852,9298167905236373741599),(1853,123709823656089),(1854,1747432393037717551),(1855,968390482010407062),(1856,1824007878944710662),(1857,123709890822301),(1858,23878683284360327426474001),(1859,1139547609218121885),(1860,1819489987075645487),(1861,12323415953557827051534),(1862,954876932133216271),(1863,1433630),(1864,1302574),(1865,113811198722191),(1866,932356186829086859),(1867,1058462474222239914),(1868,139102986346675),(1870,524318),(1872,85770296336475),(1873,1544788004408139807),(1874,32039412254177976394047494),(1875,79172421034033),(1876,15101190256),(1877,120960977551507),(1878,1581086),(1879,1044962122311000233),(1880,626464461073684928479320195186),(1881,111225640025577860217970735),(1883,15637995687),(1884,1067469673812541582),(1885,1139547607003398258),(1886,544755278406032920444406988938),(1887,123709823656093),(1888,10403111055),(1889,1008893188419747873),(1890,1139531116342476954),(1891,1135039612349022224),(1892,38219199569457789008807764962986541190),(1893,118210788909194),(1894,1008919579853389968),(1895,9297870635219200229405),(1896,931005871798895159290219675704),(1897,9150688560678224183411),(1898,1017933926738837618),(1899,1139528917520367730),(1900,626472622171607639805522198643),(1901,120409946185867),(1902,1013428127551111282),(1903,75264635327069211141005426),(1904,1504330932227366982),(1905,1040455773166624934),(1906,1040449725651321031),(1907,7600923335263932358715),(1908,8855274904080005603375),(1909,5111711971772808855189187672096916),(1910,127008023109782),(1911,128107534688406),(1912,9298280541963685331113),(1913,927828394320977935),(1914,581898014790542441863391010931),(1915,9150422813657874776121),(1916,7600896314770914394139),(1917,8855274911783164182555),(1918,8264843959344266731547),(1919,1085496717980573866),(1920,481918149437284378),(1921,1657386792527921249),(1922,104579868404599722252656671),(1923,86446239720617418101612558),(1924,990912328974811250),(1925,995415378779332754),(1926,1116998273120764071),(1927,1058472919313989746),(1928,1058473471284396146),(1929,1139539913509134509),(1930,1139539913509036205),(1931,102816350888050),(1932,9150566928848098377817),(1933,1139543212648366256),(1934,9335174026808475754610),(1935,1504261105521385542),(1936,131954280636463),(1937,11806997106822568337440),(1938,138544975421531),(1939,8855301933380122583070),(1940,4543735175809477337035644383395976),(1941,9298172442926768193692),(1942,1139543212648308850),(1943,604187585622731814663048880192),(1944,9150620967646654177296),(1945,124258908258418),(1946,9187537021626939244658),(1947,5866753748655930482823),(1948,968389379210018962),(1949,9187537018878160076914),(1950,9335137985368885264541),(1951,1085496716369961130),(1952,1085496717980590253),(1953,1058466873409249419),(1954,370242003926238310068324362332096472162318),(1955,9334903784441547784225),(1956,837756402579759239),(1957,8523382168583935721586),(1958,1085494518957547689),(1960,1378133375638200343),(1961,16175079625),(1962,179773641162792),(1963,119859249930267),(1964,1121528814205984944),(1965,9335137998015349252265),(1966,5801279235974610861471135504269343),(1967,1139544862318485692),(1968,1139547610761887925),(1969,12765628834750780792858),(1970,16174973073),(1971,11806997106822836772896),(1972,409863304178384925),(1973,13355929156955920621615),(1974,1121523315976298665),(1975,1058466322579603590),(1976,116010960453811),(1977,1121525513992953970),(1978,1121524415823773900),(1979,136902151151730),(1980,1049465171444646094),(1981,1135044011469906035),(1982,1121528813870227632),(1983,1085491215857999887),(1984,1058472916428152946),(1985,8671010164368401842290),(1986,1139527816330846322),(1987,13208386729564038815782),(1988,1058466322848104590),(1989,130305752514731),(1990,2089234281818527575651939109789706),(1991,113260301246479),(1992,8634112156672665083962),(1993,123709756276893),(1994,119860593516682),(1995,66526963752992),(1996,1932087675817869326),(1997,1058473471284658290),(1998,9150666051479267508390),(1999,11806564761258609205280),(2000,1765436345381347334),(2001,114852565094406981922807837),(2002,9298240006267967209642),(2003,8671005660219421343883),(2004,109412029908202684592807978),(2005,1139539363686375538),(2006,113809051148334),(2007,128103306305670),(2008,292759817054060569),(2009,136347831410803),(2010,136353804386393),(2011,623994323614014674710999457824),(2012,292759816450072593),(2013,508942495779250208),(2014,15089576277628300705802),(2015,990912328102273181),(2016,1058466323049701515),(2017,128102769434758),(2018,34155253799430815851380785),(2019,4464621025926280765472),(2020,105563720646689),(2021,16711753912),(2022,8855148803289835233310),(2023,120410617364555),(2024,1058459725174530187),(2025,563016480385097815),(2026,5903674260600472608903),(2027,4766908538978287230469930816168050),(2028,104576326557677776622018591),(2029,15975173127648921772049),(2030,8855148803294063091727),(2031,1837521980388278297),(2032,136902889373845),(2033,117657944973335),(2034,117658348617751),(2035,15033139232),(2036,264946673867810079443064709137),(2037,792352958149339777467081490464),(2038,1630433370859986986),(2039,118211795402866),(2040,7859263322892843270280),(2041,6125438744705404038538038238920710),(2042,53170438334111096570304130470648160262),(2043,1058466322848080019),(2044,1103514414287020230),(2045,136904701386921),(2046,9187311814154826997899),(2047,41875225666782005104206695762565955729),(2048,123709756276881),(2049,1504258906229694478),(2050,1035946126091075698),(2051,53332421386269),(2053,7464236255727811469451055304548409),(2054,109412398870107956040917039),(2055,34155733468816078933450784),(2056,13651540942794041221170),(2057,1824026575072108616),(2058,297140974715081595626671513649),(2059,1837537373954220104),(2060,12987052816778052313120),(2061,36271648864101102483046444),(2062,932350686586437665),(2063,8265123235304366096417),(2064,9798991883),(2065,37480722275694266527842348),(2066,517973337956999210),(2067,20771641892937597656682705808196436000),(2068,1751932692720738310),(2069,1085493969134739570),(2070,123705595469969),(2071,856729468851143229779579912251),(2072,5903674262249538723979),(2074,8633940996796946661425),(2075,37782510941167465194053654),(2076,9335137998015349260457),(2077,9187446934790850691186),(2078,1116976274834063392),(2079,1139543212648005808),(2080,10551974491763392094230),(2081,9150593986729276547159),(2082,13872496542763753201720),(2083,891425031574052344718489354278),(2084,70730646787462470421659686),(2085,13577884589029465653278),(2086,126458267320526),(2087,8195009592078595304595239553302568),(2088,1823983689688825871),(2089,716158662482206859),(2090,136905573802137),(2091,1589821252104241226),(2092,8670987648569691291822),(2093,233653805088816),(2094,36271058496239748084465688),(2095,129206173704365),(2096,108203325485551235583762470),(2097,139104060121269),(2098,1139543212715114672),(2099,13429788193594314154028),(2100,15053101672080754696236),(2102,86446239810705904330080287),(2103,19646963250823612227272719),(2104,139103322218641),(2105,123709823328401),(2106,106112536010767),(2107,9298276025712023183453),(2109,842271545871089778),(2110,1121524412400894064),(2111,131947905613856),(2112,826973266125254944300971843607),(2113,1657386792527601711),(2114,75264524660127115389788336),(2116,76473745650164370754699433),(2117,1121528813870096557),(2118,826978101976098343806891646990),(2119,9187564043226314358990),(2120,8670960626972396986483),(2121,353),(2122,136904834941030),(2124,104576695600647841765384221),(2125,71032472544653680582041734),(2126,14942272553111431372815),(2127,127006882013353),(2128,623997044324473749823011897524),(2129,86441406191725022686732313),(2130,12322843926036406820878),(2131,139104932503705),(2132,123709756268701),(2133,343),(2134,279807093454708262015361998880),(2135,1062978719373934731),(2136,109412029908191688335450154),(2137,517963990832963606),(2138,9298140877039728304144),(2139,104576326557677773400432651),(2140,4612194960923368349713),(2141,76473413581743949264609484),(2142,123155906043937),(2143,100955858443749050693181457),(2144,136905372786872),(2145,225330477396380492665574211590),(2146,4612194957624229470234),(2147,9187325313404742410271),(2150,1747449987975569480),(2151,1134960438518939680),(2152,9150512881256066441231),(2155,1121528812595151032),(2156,66196547657538609962229900),(2163,7859141725703172726920),(2167,1824007880823758854),(2169,32342344752912628957028366),(2170,12765628834200420605963),(2176,74962256293718159831400582),(2188,9150422813660022513722),(2194,76473450479738993033724076),(2195,284753715345052498618726211606),(2199,7121285486749087408273),(2200,1058470170803527819),(2202,1049465170840576134),(2203,7121271971551621914777),(2210,10551947454772330766350),(2218,11584825526706189361181),(2223,1058466873409659027),(2224,56825306493165181198278795),(2230,56825306493165181198278796),(2232,1139531116342124698),(2235,9335169515515353694236),(2236,225330477507074490446970503183),(2239,76473450479738993235148974),(2241,9298023790046486437952),(2242,34456304550111119189278738),(2244,7084401006901038776476),(2248,76473561092630749182853276),(2251,1013430327111737551),(2259,279807396055062016701030105128),(2263,76171182126821595641552928),(2277,94909310753730187271462938),(2281,123709823377561),(2288,132506252435616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77406890e709dd 0x7740ab40d18042 0xaf420283f681a7 0x2574609896a829b) (w 0x16cc25d81271fc2 0x840ee81bb03b6 0x5dc5bb815483c3 0x256485e814d03c2)) (q (w 0x258406981091c9a 0x77406880d7205a 0x552068c0210222 0x242a069c1dd004a) (w 0x257c2dc816b1176 0x34c00580610b5e 0x6944ab8b7112d6 0x44bc07683b50362))) (q (q (w 0x24d485e8959085a 0x4444b681071992 0x40b44b080d10196 0x7740ab81dd0042) (w 0x34681690bc8197 0x41c0d18fd50015 0x1bc0ee8b77029e 0x209c4ac80d10042)) (q (w 0x346065802100ea 0xfda069cce10041 0x1014210916d057a 0x2ddc04f817701ae) (w 0x77420580d3217a 0x51406880210222 0x3b040da40d38196 0xe0c7268cd901ae)))) (q (q (q (w 0x51401081dd06fa 0x53627790bc81db 0x34407680d312b1 0x417c73240d38196) (w 0x5e41de8f951402 0x101481881db12ae 0x13bc11c8967217a 0xb9c1368a2b1eca)) (q (w 0xdb4088896d01ae 0x42c6b080d10196 0x840ee80d3029e 0x3b4664814c81db) (w 0x34c0a781070216 0x196a076c02103ba 0x29542f782ef0b8a 0x25b402988cd1826))) (q (q (w 0x25344ae8ac30222 0x25ac1b680a70c0e 0x32c41382a5070e 0x13bc4b080d70102) (w 0x28ac4ad8f6512ce 0x358407689591c9a 0x34c0a7810b01a2 0x2572029c02103ba)) (q (w 0x10e42d98a531826 0x17c02e84c10376 0x13bc4b080530016 0x39344b58cd901ae) (w 0x25641c38383104e 0x3584085810701da 0x32c06880d3029e 0x324029c02103ba))))) (q (q (q (q (w 0x3268168020814f 0x398437e87191b81 0x214430140cb96e2 0x1d2c4b58e671b46) (w 0x257c78580cb1022 0x257461485b31aea 0x50c0938b770242 0x2a440ed81130292)) (q (w 0x336473a8959217a 0x4444b681dd076a 0xe401a803b0042 0x3244b080a700a6) (w 0x50c8b08b768197 0x840ee8a9103b6 0x32c0538053006a 0x25640a4806a814f))) (q (q (w 0x77406480a7217a 0x1d02068c0530196 0x15b456184a3116e 0x28947d9815106da) (w 0x431c4b5811112da 0x3244b080a7126a 0x840da80d10b66 0x3ea069c1dd0196)) (q (w 0x10e42a68e6114fe 0x3f411080210976 0x3b60ee8021036a 0x3b40008fef1455) (w 0x32c01c803501a6 0x32405390bd12b2 0x14c01d80211aea 0x209c0a8403b81a2)))) (q (q (q (w 0x840ee803b00ea 0x32405390bd12b2 0x3934216403b81a2 0x840ee81090296) (w 0x1d40668c1681a3 0x2564068803b037e 0x32406580a7217a 0xee01081dd00a6)) (q (w 0xec47181dd1cdd 0x80c8e9896080a7 0x14c4ac8fc9014f 0x30fa029c03b11c6) (w 0x2b4a064c69f0906 0xdb42f688131052 0x259c23c82ff02ae 0x80c4b08cad1d06))) (q (q (w 0x25b40ee89591f92 0xec47180210222 0x15dc43240cb80a6 0x16744ae88df1156) (w 0x25947cd8c351f66 0xbd451480c912c6 0x25ac1ff894d011a 0x257c0ab8ae906da)) (q (w 0x175423b847108f2 0x7744b3850109fe 0x32c010811112da 0x14c25d803b11c6) (w 0x7bc75640c992b6 0x32465680cd92c2 0x32c01d88e30042 0x2acc06688e28193)))))) (q (q (q (q (q (w 0x14c01d80210192 0x19443a240538196 0x257441f89630c9a 0x2584656857112ce) (w 0x10044ac820305e2 0x2345bb8029004e 0x101c4a6803b11c6 0x8402981070016)) (q (w 0x29c4ac402792b6 0x9c0ed8401034e 0xec47181dd16ee 0x2bfa013c02100a6) (w 0x1a5c2f6869d1132 0x2dca014c05f00c2 0x3f842d9896b1176 0x76c0a2861d1786))) (q (q (w 0x14c441f89630052 0x14c083810b12ba 0x5dc7c983bd011a 0x32b44b38a3312ca) (w 0x10044ac820312c2 0x7740108407129a 0x4444b6840512ae 0x3a0a014c03b11c6)) (q (w 0xa4093861d14a6 0x10044ac820312c2 0xec471802103ba 0x3982013c95b004e) (w 0x29444ae8531188a 0xe1c0a2857102d6 0x1754035847112be 0x18742d981b11d06)))) (q (q (q (w 0x7741fe8957067e 0x41c084810b0222 0x7bc4b08fc900a6 0xec4718027126a) (w 0x42c55040278042 0x3644013802100a6 0x3a72013c03b11c6 0xa647181e703fa)) (q (w 0x343a01dcc731579 0x16cc7418ac70e1a 0x14e5c6861d1136 0x187474184f50051) (w 0x9c480802103ba 0x840c489608043 0x2aa2010c0271202 0xa601089351fca))) (q (q (w 0x84053cdf50a7d 0x25646638da08193 0x17b440984010042 0x32c67f896c8197) (w 0x1322065c40512ae 0x255c010896d077a 0x186c17f8ea8819b 0x2acc75f40d18042)) (q (w 0x331c06888e281a7 0x34667080d312b2 0x3b67f28a0f0825 0x3ee0898eed1fc9) (w 0x22c088ce8f1299 0x28b42fb4121811a 0x5367f2853e8297 0x223c41f8f9b12c5))))) (q (q (q (q (w 0x394242418992b6 0x110c2878c451696 0x13340bd883f0312 0x22a44ea895d1a5a) (w 0x182c2ff80cb108a 0x138423b895f12b6 0x3a0c2ea847108ce 0x33fc30e896d0b66)) (q (w 0x25ac67088e30412 0x14c17a8e908197 0x33844718c0f12ca 0x26e44b38cff12da) (w 0x14e06582090c3a 0x14a090c121107d 0x258c5e18cc10d8a 0x2acc000895d0242))) (q (q (w 0x18744dc85e31bf6 0x338447190a919fe 0x3e6c21540538412 0x2574090896300a6) (w 0x11dc2388dfb0002 0x187474185e31566 0x82467088e32152 0x14c67f803a80a7)) (q (w 0x2e2a01dc2090196 0x6640bd895d0876 0x178c5598dfb0d8e 0x338430e88e30baa) (w 0x238a029c03b126a 0x211402940cb99c2 0x14e4b18967167e 0x3ee485c83691299)))) (q (q (q (w 0x87c10e895911c6 0x24d4010896d00a6 0x1b62029c9670076 0x186c44c836d175a) (w 0xbfc090c5ed207a 0x187447189590432 0x14c2f48cf11d7e 0x42fa029c02112ce)) (q (w 0x3f943e78189908a 0x256c363853f0c16 0x238c49a802109ce 0x14c670803b0432) (w 0x3832029c0531876 0x188c37486ef069a 0x742cc8e8110f2 0x262426680df02d2))) (q (q (w 0x21fc648817b1832 0x256c01088e30d8e 0x22a430588450f9e 0x24d44af8ce10bfe) (w 0x14e029862f0076 0x238c3638e8b1921 0x256c01d89350042 0x338442287cf0baa)) (q (w 0x482029c0530c16 0x256410c82ff0042 0x13a44718ebf0c3a 0x138474184e712ce) (w 0x42fa029c0530243 0x40fa0ccc9e915b6 0x1c6455041a3876a 0x1d6a0d3c627127a))))))) (q (q (q (q (q (q (w 0x25b20dfc815158e 0x25942f28ebf1a6a 0x842708e83034e 0x3384471805312ae) (w 0x393c55041a792ce 0x359a0d3c1a700a6 0x2b6c4af84cd0baa 0x27c4409815902d6)) (q (w 0x24d401083bd18fe 0xb120f0c2ff0076 0x14c0f0896d0bd2 0x380a0f0cce111c6) (w 0x3afc4ac41f787de 0x24d467086c703c2 0x257a0f0c95b0076 0x1b1c0f085d51832))) (q (q (w 0x24d40108967034e 0x69e67089570076 0x69c0108cad0299 0xec49a8ce10d8e) (w 0x7ee2ea800083c3 0x7f65ef8ba32055 0x139c0d3805303c2 0x86459a41a7834e)) (q (w 0x7860d380d181a2 0x28fc100cce10d8d 0x255c01d89350042 0x3244065421d83c2) (w 0x257472d85ad02b2 0x175401d89350042 0x80449a40cb80a6 0x1e4a100c1e10076)))) (q (q (q (w 0x1dcc1ba837105f2 0x40a46568967019a 0x6440e3811d1fca 0x257c06585550402) (w 0xec49a8021043a 0x256c0d3896b12ae 0x52c4ac875303c2 0x8067c987848197)) (q (w 0x84065821f19c2 0x32e0f0803b126a 0x78467080210401 0x2852100c03b126a) (w 0x155410082191fca 0x3384471895b0042 0x80601d893503c2 0xb9c17f903f12cd))) (q (q (w 0x204c20b826f076a 0x28fc38589e912ca 0x331c33a895f02d6 0x238c4ad89570042) (w 0x24d40f08ce10d8e 0x17a45f089590076 0x69c065896d00a6 0x18720d3c20112ba)) (q (w 0x25b42f481a70432 0xf3480d40cb8196 0x27bc3a2861b069e 0x7ec17f895d107e) (w 0x2acc6fd89590d8e 0x24d4010873507fa 0x238c06580530076 0x25b474184670bc6))))) (q (q (q (q (w 0x33020d3c9670bd2 0x258c44784cd08fa 0x2574308883f1086 0x3444ad86c703f6) (w 0x17a42f38cad034e 0x338401d89350c3a 0x69e0298f9312be 0x356a0f0c1fb0299)) (q (w 0x1b1c0f041fb8806 0xec49a80211566 0x69c670861d00a6 0x3b60768934834f) (w 0xe440f0c1991025 0x3b40108403129a 0x24d40688cc712b6 0x338447180cb0076))) (q (q (w 0x69c10c821f12b2 0x1b1c0fe814c81db 0x338401d89350042 0x14c07681a70432) (w 0x8429f40ed89ce 0x784137414d926a 0x86401d89350042 0x69c10f895905fe)) (q (w 0x3b44b3812112b6 0x106a0f0cce111c6 0x664409889919b6 0xec49a802103c2) (w 0x69c10f895905fe 0x3b44b3812112b6 0x32a076cce111c6 0x3f9467089350192)))) (q (q (q (w 0x69c10c803b01da 0x32624a8fbe8077 0x1b5a065c5b91b2d 0x4192076c5ed1132) (w 0x219a090c6c1062a 0x385a0d3c4f71a06 0x7861198f590612 0x26ea0a9cfc302a5)) (q (w 0x29ac1fd41fda05e 0x30743df421d9036 0xe3210fc54f02a2 0x24d20f1c1e302be) (w 0x8864ab895f1832 0x9c6413803502ad 0xaf649281e51361 0x1b4a177c9c50321))) (q (q (w 0x2282190c819162a 0x348c07bced501ee 0x2f6c6e7843886d3 0xfde3148e5b15e6) (w 0xda476a86f51b29 0x2c7e083f6882b 0x396c5ed8d931e96 0xfde1b48ed51e2e)) (q (w 0xda40c68d931aa5 0x108446a83f68843 0x3d445043f7882a 0x16b40328d930016) (w 0x24d220ace5b1e12 0x56400581870c02 0x18a44b08bd11fee 0x846898c8d172a)))))) (q (q (q (q (q (w 0x10542d983f71cb6 0x108645081131b26 0x10841fb86272099 0x75c733442b9cb6) (w 0x168463e893512ce 0x232c4648a2d14d6 0x16cc010875d151a 0x10844ad88a10226)) (q (w 0x24741e28b9512c2 0x114c560896d1aea 0x105455383f70c52 0x24d4733856283af) (w 0x398476f832b1c56 0x844ab81d70e06 0x190445085b31cb6 0x2e544b08d75123a))) (q (q (w 0x18a42298ac112da 0x10ac20a8aa707ee 0x11f4578841283af 0x2cb449a800b18f2) (w 0x8421581d7080a 0x2a9c21d8d931cb6 0x10844ad88a10226 0x247464988e283af)) (q (w 0xfde010803b12d2 0x182c6cb88450ea9 0x843ba85750af2 0x10560eb895d0b22) (w 0x1052210c8430c21 0x3e5c4b544158cfa 0x110e30f8c7a887b 0x36fc22ac71714c5)))) (q (q (q (w 0x2b0c3ba44858d66 0x10541fb89608947 0x75c0e08fe512ae 0x24420c86d087ef) (w 0x5741e28bbd071a 0x2584516803b123a 0x2f1c2fb8b15100e 0x844b689450c12)) (q (w 0x11dc50d441592ae 0x19f44b384151c0a 0x3e6c328855b023a 0x75c4ae844112c6) (w 0x309a20ac3f70876 0x37346a180071e82 0x10e429188d917de 0x9ac20a8d310cce))) (q (q (w 0x258c3138f0f1f36 0x25741fb843b0882 0x221432f43f783ae 0x10564b590131f66) (w 0x1e2a20cc15917c5 0x41fc4b044c1984a 0x15e45f544c58042 0x1436562878089eb)) (q (w 0x31822a7c9ad1331 0xc3418490c11c3a 0x24042be84c4861b 0x107c4c8456b92c2) (w 0x15de39f896a883f 0x264a2f0cf7b19dd 0x319a2f1ca7b172e 0x18222f3c81d117e))))) (q (q (q (q (w 0x4092301cb87158e 0xab414746078d3e 0x196e536841a855b 0x2fa232fc5b318f9) (w 0x2bc508467588fa 0x10a455d87428d83 0x1bd682b83fa8dab 0x1bf60ee81b700fd)) (q (w 0x1c2e4fa816b10b9 0x18b45f685230871 0x943278b551c42 0x17402a86fc8c9f) (w 0x16c03281b68dfb 0x26c4385897680b7 0x1c3610c805a80cb 0x182a397cce90cb9))) (q (q (w 0x85459c47559702 0x24742d089568ecb 0x1e4630587cf0806 0x25323dfc4e917a9) (w 0x8640c887bf0f22 0x187430587cf03ba 0x1e4605d8113153a 0x39ec4a38f271451)) (q (w 0x250c54e84e909ce 0x193c05d87911292 0x3e409b802d0056 0x15240a3874a8f23) (w 0x1e4454e8aa10c3a 0x265449a47918176 0x1f3c089895911c6 0x29ec26448118c16)))) (q (q (q (w 0x3bac57183fb2306 0x2964435836d028e 0xb942018ca30e96 0x20444a687470dbe) (w 0x9401580bb148a 0x182c53581f9026e 0x204626385f7103a 0x169c4088387174d)) (q (w 0x269c05d84d90b46 0x14cc21a85050a96 0xb40128e210f22 0x2ec2408c0f9026e) (w 0x269c21a881109d6 0x23ea408c0f90a66 0x6440448fdd1172 0x252c46380ec9053))) (q (q (w 0x52c41440ed928e 0x253447080ed12ca 0x100c4bd40ed948a 0x27644e990350ee6) (w 0x22e44b348299316 0x1a7c75e8efa907f 0x3f2c3428147028a 0xb9432e840304f6)) (q (w 0x222c41f82e71e4e 0x1405d81130c12 0x25b452280250056 0x367452280ed1052) (w 0x10e45158b4f08ee 0x44c4088523058a 0x38843c88b550176 0x13642d185a708fa)))))))) (q (q (q (q (q (q (q (w 0x3e409b8025005a 0x51e4d789e081db 0x169e2f18a7b12dd 0x14362bd850d0851) (w 0x394a2f1d0ab0851 0x44c076860b10aa 0x3b63c8895d0a0e 0x3b23c8cebd1d85)) (q (w 0x4dc016802b0c9e 0x2f5c29f40ed81f2 0x2c946fa81909023 0x44c30e81dd0432) (w 0x290c4db4829945a 0x26ec0ee898511da 0x3c3c5d8861d1052 0x10a42fb802d0056))) (q (q (w 0x24d4283860b10aa 0x136421b84a91cf6 0x4dc0168025000a 0x14dc29884350a92) (w 0x2ec07680f91e16 0x10d4282811312ba 0x3e40768531086e 0xfec2bd90768a0b)) (q (w 0x27a442988690852 0x27dc4c848298f96 0x1436414850d10a3 0x3fc36f868f05c9) (w 0x11f4032850d0e8e 0x100c1ff84d9148a 0x94016802b0226 0x2e9c1c384088a1b)))) (q (q (q (w 0x292c414806490a7 0x1e460ee879080cb 0x6543c8885300c9 0x152c21b895d0a0e) (w 0x2534298854916be 0x3c2c27384d908fa 0x23bc85a83fa80cb 0x14fc2f6808910d2)) (q (w 0x6541fe8a44832b 0x44c286894d00ca 0x1405d895d0a0e 0x14145af84e7004a) (w 0x14dc78585310a92 0x3e409b802d01da 0xb40028aac80cb 0x19d426c4195804a))) (q (q (w 0x136423e86f48a1b 0x252a33ac025005a 0x1944a0893f0a1a 0x1414273819516be) (w 0x4dc012802d0a0e 0x14c42a484371e16 0x10a2032c0f901da 0x36ca0cac57b1d46)) (q (w 0x130c2db816902ca 0x215443084290696 0x24d400681130c16 0x9401684d908fa) (w 0x3e4283813712ba 0x83c6f082708a0b 0x26c40ca898484e3 0x14144b041959376))))) (q (q (q (q (w 0x44c1628271032a 0x12a449a85490a96 0x13640028531086e 0x1942748025005a) (w 0x3b478585370176 0x141c07c813712ba 0x16f40b490c284e3 0x10a41a584c30afe)) (q (w 0x272459f885510c2 0x14164d889c71386 0xdb4499821502ad 0x27840a386d517b2) (w 0x1b520a3cbe913a2 0x15ec329820f14d2 0x51c4d989bb032a 0x277a0a3c95d0226))) (q (q (w 0x51c4db89dd1fa6 0x2ec44ae81130a0a 0x12a4787893504e2 0x1428384d908fa) (w 0x8c016802b001a 0x10dc21a8537004a 0x14c42a4854b0a72 0x3b403284e909d6)) (q (w 0x19607c81370176 0x2ee032851f1455 0x3b67e681cb1dd1 0x23b20a3c6d712cd) (w 0x3f34076853f03de 0x182c44c87cf028e 0x1a7458e83b30bda 0x416c4b340ed8d2e)))) (q (q (q (w 0x20401381910f9a 0x209c13c4027926a 0x8e401382e711c2 0x12f421c847701da) (w 0x1bdc4a682510d3a 0x2c402e805f0d2e 0x2c24f8b59169e 0x309a076c0810a3e)) (q (w 0x3a5a0a3c4590c4e 0x2dc4fc849f08f2 0x65607c8e92816f 0x65405b80ed12c1) (w 0x2ec28f80f90226 0x1942b38129028e 0x209c89b8b22816f 0x238401340ed94ea))) (q (q (w 0x253458f869d01da 0x17c34b86f10582 0x127c5ac8b4f0162 0x2dc11a82370016) (w 0x2ec28f80f90226 0x1362013c0650252 0x3e409480271882 0x257a013c0650ace)) (q (w 0x2a5c4ab80b79552 0x3c4c11c40ed926a 0x37b4192838f04f2 0x51e5c280ed07fa) (w 0x257c4b685b90ce9 0x2a5c107c9610397 0x9e46b7876a84e3 0x1a241fe8325071e)))))) (q (q (q (q (q (w 0x2bb40a380ed0de2 0x2ec283811304e2 0x2d3c26c802b0046 0x94710843908ee) (w 0x9c097851f0ace 0x365a076c06501f2 0x1a243b481478b66 0x1c0c42042718de2)) (q (w 0xb9c194833f0df6 0x3912160ccc705ca 0x9e411c8d2906ba 0x3c541608f8b05ba) (w 0x2bb41ff838f04e2 0x25840e5851f169e 0x8c05d8a970a0e 0x11dc26c802b1e1e))) (q (q (w 0x159c0128e210872 0x3b420180650a3e 0x8e07c8027025e 0x2a5c5908b5f041d) (w 0x3e43718507025e 0x159c0118b8b0a8e 0x3cbc1fd402780ca 0x444b640bb930e)) (q (w 0x27a443480bb12c2 0x1362008c0890322 0x42d424f83fb1bbe 0x2534008800b11de) (w 0x4637183fd0806 0x25da05dc217036d 0x2582076c3fb1356 0x27a443480ed1e4a)))) (q (q (q (w 0x2a076c5071496 0x44076894d1fa2 0x24d45c58b2112be 0x17402a80ba8023) (w 0x3b0c005849f09b2 0x2d7c59040ed948a 0x9c09480ed0022 0x152c07c86e30226)) (q (w 0x159c0118b8b0a8e 0x3e44f2401180ca 0x141c107402780ca 0x3b607c8027025e) (w 0x1fdc77186890ed1 0x26c478c87748397 0x9c65548934841f 0xb0608984032232))) (q (q (w 0x331c16ecfbb12b1 0x23fc385911907fa 0x1dd44f982c1129a 0x83c26c847d0226) (w 0x3b40e58961004a 0x4bc01284eb09b2 0x3e43718507004e 0x159c0118b8b0a8e)) (q (w 0x8472a801100ca 0x1942b380111062 0x6447e6904a8023 0x21d44378a2d162a) (w 0x177c761855d07f6 0x8ec1258233163e 0x1a5c5f685b30d3a 0x3b6c315894d0b5e))))) (q (q (q (q (w 0x35647e8805d00be 0x2c5aa80810936 0x2d540128b4f1456 0x44c0088e5b0a3a) (w 0x46032856701f2 0x24d44b081470e5d 0x28ac0058129152e 0x19428e80f90226)) (q (w 0x24d401088108047 0x44c0118a2b1d2a 0x8e032851d0ace 0x1241a680e51c19) (w 0x197443b86ef17fa 0x2594666800d0a7e 0x17fc454800b0042 0x141c08986091116))) (q (q (w 0x3954771847d01f2 0x443168023093a 0x3649a80651cb6 0x8e4af870b12ad) (w 0x8c0ee805b0c19 0x9e74a83ff08fa 0x3b652587651491 0x6dc02d805509b1)) (q (w 0x3b601080ec80ab 0x3b40ac802102dd 0x9c4a6860b0f9e 0x141c0898005025e) (w 0x151c2a580f9126a 0x19400685671716 0x3b6623800a804f 0x10dc07c80270952)))) (q (q (q (w 0x19400685671716 0x3e407640278022 0x159c5c584370952 0x3b6008800d00ca) (w 0x247202ac17f00a9 0x15415e8e7919f2 0x21840ee8dd716fe 0xd2c4af40558c16)) (q (w 0x72e30588611636 0xed42758f9f11cd 0xff40e58bb70eda 0x2242f6881308fa) (w 0x14fc04084d90a7e 0x2243b28bd68113 0x15432e853f02b2 0x14201812f129a))) (q (q (w 0x152c2a3802701da 0x44c5c586e3086e 0x342b380f90a0e 0x9e49a801100ca) (w 0x24d40898a2b014d 0x15603280270a3e 0x2264b38e4912c1 0x141c74a847d0045)) (q (w 0x25340a58a4a814f 0x44c02a8a2b014e 0x9c28f8935001a 0x9e01080650ace) (w 0x3e400580251879 0x9c008800d0ace 0x465c61e400d80ca 0x340328567032a))))))) (q (q (q (q (q (q (w 0x3f3451489488023 0x20444a18947004f 0x2e445d8861d03ba 0x136c2a485470952) (w 0x13842748aa109ce 0x44508894d232e 0x3403280f90226 0xffc06882288023)) (q (w 0x139c2748bb10c3a 0x2a842a484e11c16 0xe2c3a58dfc80ab 0xffc1728329213e) (w 0x1543268ee30d1e 0x152427384e909b2 0x283c4c640559542 0x29e3a2894711ea))) (q (q (w 0x109c076c03b0451 0x331c053419589d2 0x29e27384e919c6 0x259c3a281011f99) (w 0x1d2c0538ebf07fa 0x13a430e81dd032a 0x29e326865109ce 0x338c44381e904dd)) (q (w 0x250a0cac4e709d2 0x7740808e27004e 0x65430e8ebf07fa 0x182c40988990f9e) (w 0x25340538bb10bda 0x1524697812900aa 0x13a455084e71c16 0x446b984d909c2)))) (q (q (q (w 0x1942b381131caa 0x14fa008c00d0c1e 0x7744a689350f7e 0x44c55085470c3a) (w 0x1c3426c4027801a 0x8a02ac6fd00fe 0x39ec02a89350806 0x13a45508e0b0a96)) (q (w 0x3a548cb847d09c2 0x44002812f004e 0x44c0328567001a 0x2ea2006c0f90a0e) (w 0x460068aa10a8e 0x8e0e48ac5099d 0x9e0e48c3910d1 0x258202ac5a31e15))) (q (q (w 0x242401340658022 0x44283811312ba 0x399c0fc896c80ff 0x29ac1a581c90b72) (w 0xe4474840a790c2 0x13ac47180a71036 0x4b4005849d12be 0x3407c8507098e)) (q (w 0x15f401340a788fa 0x44c48080a712ba 0x2e9a013c0650a0e 0x4cc059802d1c42) (w 0x1d2a053c00d01f2 0x331c05385671ff2 0x9e4ac802706da 0x29e006812d1a5d))))) (q (q (q (q (w 0x25b407c8dc9159d 0x3eec5f4836d198e 0x141c4ac895f12ce 0x29c24e800d1d22) (w 0x29e013806508fa 0xb4015864f164d 0x29c07c8133168a 0x40645c89648167)) (q (w 0x25b4080883f13a5 0x148c1628a2b11c2 0x269c21a8bb08203 0x1fc74881010a66) (w 0x3e4006805500ca 0x2d1425480270166 0x124429840b3814e 0x2ec403f4101886e))) (q (q (w 0x14c478784350a92 0x404059849b0a6e 0x29c099802b005a 0x100407c8065004e) (w 0x7f44bf4027801a 0x25dc0b084c280cb 0x2dda03fc9b1124e 0x29e0068027093e)) (q (w 0x10a403f857b00c9 0x1966da885510c2 0x18a46308d971f6d 0x19416280ff1636) (w 0x101c0ea805b129a 0x152c2a48401080a 0x44c29b85310952 0x257423e80110a0e)))) (q (q (q (w 0x9c093810100aa 0x38cc05380f9001a 0x3407c8027024a 0x9e36084d88023) (w 0x10ec28381130ea9 0x329202ac56712ba 0x2dc411a8d5b0db6 0xa6c46c9131067e)) (q (w 0x38d43138c0f0016 0x3e4013405b886a 0x84006801100aa 0x460108a4a801b) (w 0x9e24e81810b61 0x4202ac00d0ad1 0x4649a860b0f9e 0x844af827112ad))) (q (q (w 0x34013811307fa 0x25b40109036804f 0x24d44b0895712be 0xf641f78e8300cb) (w 0x1cc58681b50176 0x13fa039c2170866 0x9c039803d0072 0x1ce002812f0226)) (q (w 0xd0c2ef872b06d5 0x14d4000407f954e 0x1bc1ff8322814f 0x44dc66c81b500e2) (w 0x4bc10b814900e6 0x2eec4134073800a 0x4bc10b807302ae 0xff40084073800a)))))) (q (q (q (q (q (w 0x29cc55f85f68167 0x12841fe80bb929a 0x2e477980690166 0x1c415a8313129a) (w 0x85c21682e7060a 0x147b780ba80d3 0x2ee0d785ae8173 0x2ec0dd85d50a01)) (q (w 0x391c17383fd0172 0x10b408482390616 0x2ca05cc217028a 0x211459740b38226) (w 0x187428040bb8c16 0x3bcc05c80b281f3 0x8e4723830b129a 0x85c089842d00d2))) (q (q (w 0x1cc0848145004e 0x3e2034c005025e 0x44c03240b3842e 0x4bc01380b28173) (w 0x1cc03481b1000a 0x1842d780648167 0x2cc18b80d70c3a 0xfbc66c81b1035a)) (q (w 0x1cc0a1806907b2 0x1409782170226 0x6ac30e806480c3 0x5fc0c0821707de) (w 0x1ce779814c80d3 0x44c01383ff129a 0x52421280d68167 0x17410b80b300d6)))) (q (q (q (w 0x4bc030806900ae 0x1aa030c113000a 0x10e2034ccd9042e 0x413413c851f007a) (w 0x13f2035ca0504a2 0x30d201cc03d0072 0x6c412884391e86 0xe40ab82790216)) (q (w 0x216c46786b500d6 0xfbc1ff8cad000a 0x85c1c18319085a 0x313c2a581568073) (w 0x13c4039403d8872 0x19a43398277007a 0xe0c1fe833f0072 0xffc4a68217046a))) (q (q (w 0x147e18d6c8073 0x1401f8d6c807b 0x15a403f80a680d7 0x10d403e815708ea) (w 0xf43a7806b0866 0xc7418a82390212 0x336410b913707fa 0x17406b8072807b)) (q (w 0x209c18a8071036a 0x336401e81450292 0x1841ff894d0072 0x4dc0978217004e) (w 0x2794013c113000a 0x1ec1638b568073 0x1860108604807b 0x23a449d81ef0cb9))))) (q (q (q (q (w 0x6d40ac80611332 0xfac6e38cad007a 0xe409b8025104e 0x85c08983ff129a) (w 0xdf44618149028a 0x442ec85528073 0x19e2008cdcd0e5a 0x2d54032403d95f2)) (q (w 0x27f4381857680c3 0x18431685ff1cc2 0x4401e864d0ca2 0x945a784eb09ce) (w 0x279409b802b005a 0xfac09083fd1c0e 0x230c1ff894d104e 0xe1c1be8039001a))) (q (q (w 0xdb40138113028a 0x19e435a86c88023 0xb66c58a40804b 0x3ddc1ff862b0c8d) (w 0xe1c67e4039846e 0x8e41f5807b085a 0x1ad421b80391186 0x363201cc4bb070a)) (q (w 0x33ec01281bb061e 0x12fc11a823707ce 0x9635a84b50d2e 0x44d42b881551fc9) (w 0x140048027029a 0x10044a6829f1de6 0x8cc13b827507fe 0x9446186790dc2)))) (q (q (q (w 0x2d3c27884b50d2e 0x1ad421b84bb0072 0x1ad4658402587fa 0x303c6a59090804f) (w 0x1c2414c800b0022 0xb240778cfd096a 0x1ec25d842d0802 0x10dc013831507d6)) (q (w 0x1ad40128e0907fa 0x10b427883648023 0x9e1f382370976 0x356c34b882d053d) (w 0x12fc25d86df0376 0x8dc35a8e09096a 0xc3c231830f07ce 0xff40088237004e))) (q (q (w 0x146a008c6b5004a 0x1d5429d80e7193a 0x12404b844115aa 0x4052012c53f0cba) (w 0x180c26489ef0a8a 0x66c0364027986e 0x1ecc3e780c1038e 0x1a8441587a90c16)) (q (w 0x11bc2a086d70d46 0x1e94009403985ea 0x71c061801b01be 0x1ed409d82d90322) (w 0xe44518abf145a 0x424c17a859b07f6 0x1fc43d980c08027 0xa1c50f89e7008a))))))))) (q (q (q (q (q (q (q (q (w 0x4e040801305ea 0xe6646800d1dd9 0x68a01ecb0b1cc1 0x91c787404585ce) (w 0x126c6898b6280c3 0x175c673406b9cb6 0x1c61dd915480db 0x1ce24a8c150b59)) (q (w 0x129455087191bf9 0x2f144198cbb0d6e 0x37341b083ad0472 0x3e6c1358e571e66) (w 0x3c3c3138007000a 0x3dcc58b8a1a80f7 0x3e6c313843511b2 0x10e42768a1a80fb))) (q (q (w 0x1ec03e85311f06 0x10e203dc005000e 0x19ac79d8719096a 0x9ac313807b127a) (w 0x2f0203dcf0f1f36 0x100c16f8d451976 0x189c6138f9b1e1e 0x14946ff407f80f6)) (q (w 0x2a8458b8dfd014f 0x2ce135800b094a 0x246e6807d0a61 0xb7c71a8cbb0166) (w 0x309c7cd8f0f0806 0x1ee03f807b0c4e 0x1ec3138cbb1739 0x23647b98dfe80fb)))) (q (q (q (w 0x316a03fc62700fa 0x19ec017800b093e 0x189c36582331f3a 0x12940028460805f) (w 0x149428f802f09ce 0x1ec65d8e351066 0x1fc313807d086a 0x210c6c0895a805f)) (q (w 0x24d47bf81910f9a 0x1874202811303ba 0x11846e6894d0ada 0x350c61586691d5e) (w 0x20cc21d8eff09ce 0x1ec65d8e3508fa 0x1f446c88d5086a 0xbc39086271cae))) (q (q (w 0x7ec6e640b380fe 0x2cc36582330cf6 0x1f421a8cbb1066 0xbe017807f0c4e) (w 0xbc00484d30949 0x189c03d8cbb1c6a 0x134c5fc83f4805f 0x3a6430e8423074a)) (q (w 0x2d7435d871d0eda 0x1f446c88d5005e 0x1ec31388331c6a 0x89c38e9190805f) (w 0x11c427f843919e2 0x325203ec61d1d32 0x1f446a87610002 0x2fbc292805a80fb))))) (q (q (q (q (w 0x113c21c8aa30e3a 0x189c1d6807d08ba 0x1ae4359802f0d1a 0x23645ce405b80f6) (w 0x1ec31386b900b6 0x1f6550867080b7 0x16e313805b1626 0x320203ec62700f9)) (q (w 0x303c03e843709a6 0x351203dc07b0c4e 0x33042738779075a 0x189c21a843711b2) (w 0xbc03d868d00b6 0x189c11a8d5a80fb 0x371433d407f867e 0x389403d407f80fe))) (q (q (w 0x2f7c66040b380fa 0x1ec346805b0866 0xbe059807d005e 0x16e0488169038d) (w 0x345a03dc1151f79 0x4162407d82ca 0x5bc4f584168167 0xbfc0f6861a8183)) (q (w 0x71c4f5841a8187 0x33b424d81cc81df 0xba4176879a81f3 0x14743cf85ac81ff) (w 0x310c1718c148203 0x16bc755818e8213 0x10e428e8b628217 0x4a65e784388243)))) (q (q (q (w 0x2532099c58d0ac5 0x79c49c413b9c76 0x50e0f4890511ce 0x39220a2d0cf12c1) (w 0x34220a4c2030cb6 0x53615882f305da 0x10e20abc1f5112d 0x12d4607417f9b0a)) (q (w 0x189c5e7817f0d72 0x14ac6478b72831f 0x44020cac6270012 0xa6c03f8d63046a) (w 0x147c0bf84331976 0x65400586271b9a 0x3fbc0bf407f9a96 0x12e4898807e82ff))) (q (q (w 0x5fc31386b50016 0x19c6078d4b032a 0x32ec6a581950016 0x3cd2033c62702fe) (w 0x189c0bf84990e36 0x285a033c18f00ce 0xcec16f824b0466 0xcf430c8f331e22)) (q (w 0x352c033800b0a56 0x19e313817f1976 0x1fe2f688131ecd 0x5fe2fb809b04c1) (w 0xbcc4b58a2912c5 0x264049878a831f 0x2660c789668127 0x1e6a0c7c2071c5d)))))) (q (q (q (q (q (w 0x5ba0cacfdf1f62 0x33920cdc191213a 0x15e402481650032 0x42cc29f865d0eaa) (w 0x11a439e41a38a1e 0x2fba0d5c6570c72 0x1e020d6c7210e3e 0x1b1c5de41af8af6)) (q (w 0x6d62be81c88363 0x3c3a0ddceef1a4d 0xae6a5802b08be 0x72e5d588451b69) (w 0x307a0e6c66d07b9 0x96c6fc41d58962 0x20743d08789082e 0x2d0c83789fe83bb))) (q (q (w 0x1c20f3c6110fde 0x76a0f4d041150e 0x36820f6c20b0156 0x6520f7c5b9043a) (w 0x2a8427f41959a42 0x2f0c7e5871909de 0x7d6112838720aa 0x35a20fdc813082d)) (q (w 0x7ac23941fd8382 0x7960f28db683d7 0x295a084c0050211 0xe4c47b42038382) (w 0x83e1998c2c8417 0x85e3c4839905ad 0x1f3c40e8abf038e 0x282a10ecdb50bee)))) (q (q (q (w 0x38e4560425182ba 0x3b243b74271944a 0x2b0428e8eb916d6 0x60420189e316c6) (w 0x12745c8806307fe 0x347a13ac0b1000a 0xccc49a89650042 0x412412988d3065e)) (q (w 0x10ec002823b049e 0xb9c4f7895884ef 0x9dc14cc2e504f3 0x56474a862b1ab2) (w 0x407420182750b4e 0x12745c8806307fe 0x9de0c081870162 0x93c36586dd05c9))) (q (q (w 0x1f1419f8235046e 0x12ec31485f90d2e 0x9dc7848369172a 0x14031818104ea) (w 0x2e4420189e30012 0x25b2127c0b1093a 0x3a9c4f742759176 0x12741278b9a84ef)) (q (w 0x1604549424f8162 0xaf67948fe3053f 0xb0620f827712cd 0x112411c82790591) (w 0x1b1411482c11eda 0x2edc30e85a707f2 0x16a429189a70c5a 0x13a45ca8aa109b6))))) (q (q (q (q (w 0x1e344f1800909ce 0x127400280b1049e 0x407402b818d00c6 0x15e0c0818707fe) (w 0x1d1c13cceb70531 0x9e46aa4299934e 0x18c0048299134a 0x9e60c681810b4e)) (q (w 0x9e414cc5231091 0x28ac8d7895884f3 0x93c3c68e9504f2 0x407424e80050162) (w 0xffc0c68181030e 0x300459b85a884f3 0x9e45a782990583 0x2c4127878d1d2a))) (q (q (w 0x36fa13cc49d000a 0xa5467384bd1af2 0x2c44f182791582 0xffc0c3824f093a) (w 0xa667f2829e84f3 0x8cc595803f0579 0x2dac3b7893507ea 0x4dc4f18eb91456)) (q (w 0x10dc85d403f92ba 0x2a4c4a0403f807e 0x3f942c08023053f 0x1db48c8836302a2) (w 0x2d3c11585490a96 0x2b04283803f09d6 0x3a5421d89e316c6 0x6340ac849d0162)))) (q (q (q (w 0x40740028009026e 0x15c0c0818707fe 0xfe127895d04f2 0x152c7f88c1d02a1) (w 0x8ac4ae89350532 0x160452e89608533 0xa644d2821f1fca 0x278c2758b4f0456)) (q (w 0x12740588e950876 0x14004813702b2 0x9e402b8187203a 0xffc0c0824f12ba) (w 0x9e652e829e843f 0x24744b686f312c1 0x24d44b3896512ae 0x63402b803f043e))) (q (q (w 0x9e201fc181030e 0x3540a88fe50b02 0x152c1b1832909d2 0x2d8c560876d2322) (w 0x1b7482f87470d96 0x12f475c82e51bc6 0x1a5c71a86410c8a 0xffc80e803f1ab2)) (q (w 0x257474a843b13c6 0x56424e80b10f1a 0x4dc0c6818100c6 0x93c0028009030e) (w 0xfe24e80b11736 0x15e2d785b30111 0x1bba058c49d1735 0x2a743ee40d5999a))))))) (q (q (q (q (q (q (w 0x259c0098964826f 0x2d3c4b0893511c6 0x2bc051803f129a 0x151c09b80210162) (w 0x4e24e85b10b5e 0x16c42d78547169d 0x17d436b4151893a 0x238c4b3808905ea)) (q (w 0x1a5c34e894d02a2 0x16bc2d9801300be 0x2c40518021026e 0x75a009c49d007e) (w 0x1746ac8fa70c56 0x3b3c48d405f8026 0x21cc47140899282 0x182c3e780890147))) (q (q (w 0x1e345a7851d16c6 0x13ac2738ec313c6 0x6040ac849d000a 0x2534009818700ba) (w 0x2f5c0e34089807e 0x3842058c60b0f9e 0x63402f862906d2 0x1a8424541378026)) (q (w 0x1e647b585091076 0x25944b3876312ae 0x1824445811b199a 0xed4138876e82a3) (w 0x3dac1d0896d0d3a 0x25943b191cb12ae 0x1e840c08159199a 0x634304888b0bee)))) (q (q (q (w 0xfc4a6805f0026 0x71c00a815112ba 0x4dc305865d0f9e 0x5640218591098e) (w 0x17c044803f129a 0x24d40108013031a 0x24d202fc013030e 0x2c2044c013030e)) (q (w 0x4c0ac803f1456 0x259209bc0890042 0x27ec4c04151985a 0x1d340a8897312ee) (w 0x1534730832b14b2 0x269432085b3172a 0x4dc2918b631b9a 0x56401f894d0012))) (q (q (w 0x2e4426c89e3031a 0x127471a802100ba 0x4de02f801300c6 0x1d8c4ab889d1415) (w 0x245b18ac1134e 0x278c0ac803f129a 0x17424e805f1722 0x4de009818d026e)) (q (w 0x255c4b683c51415 0x5464a68763123a 0x6040ac803f026e 0x2c209bc013031a) (w 0x1d1c4b5418189d2 0x378c0c089611f2e 0x356434b86411d72 0x25740108089026e))))) (q (q (q (q (w 0x17402f8b9109b2 0xfc009815900c6 0x457c0054013893a 0x347c4ec403f8026) (w 0x15e42ba85cc80bb 0x210c6cb8a0d0d7a 0x17e2f688690c22 0x226178808d05ad)) (q (w 0x4de7c388810c21 0x27fc44c86330da5 0x8348f041818bda 0xf341ba8792830f) (w 0x204c6f789ef0c36 0x337c481418d8bda 0x3862106c971126e 0xcb41ac421f890e))) (q (q (w 0xedc1b8870f020a 0x1f843c784310faa 0x18cc38941058482 0x53445790250d06) (w 0xef41db840d0f36 0x1ac2127c61116d2 0x18cc2a08f6b0eba 0xdc4387873f0bde)) (q (w 0x1e2c5688891159a 0x22fc4da8f0101ca 0x9c63088b690bda 0x19da13cc04b0fcd) (w 0x24da14ccaed1c62 0x2a2a14fc96f03e2 0x409215ec3a1150a 0x3e6430542c78662)))) (q (q (q (w 0xa6c85742c98882 0xb7e095899a8537 0x166c1a7846d2035 0x204c43487890836) (w 0x1d6453083fa85c7 0xfc46818c0285eb 0x4cc2d9810c860b 0x14fc03e865c821b)) (q (w 0x1f3c02d8fdf00f6 0x12b46cb407d8c16 0x4ce3058845099a 0xc2e08b85b7177d) (w 0x1334225847f105d 0xfec4348adb02f6 0x16c0c881170616 0xc2e2c58585145a))) (q (q (w 0xbe433090231e05 0xacc171430f85fa 0x1e24189c6d90dae 0x71c4f48813061e) (w 0x10c42dc85971106 0x13344c48bb907f6 0xc2c42388751146 0x1b5a185c58b0b0a)) (q (w 0x211c4518f1f2046 0x4f44fa83d4861f 0x28b43c4841b06de 0x5ba187c30f103a) (w 0x19840b286d90f8e 0xc3c116807b0f32 0x1f6c40788830896 0x16dc8668b490862)))))) (q (q (q (q (q (w 0x162c2c285b90b76 0x8b618580970122 0xc3e1fd8a830a15 0x3ae08180eb0f95) (w 0x40e02d807b02dd 0xcd41b78349082d 0x1a742dc82f4862b 0x9b45388f5912da)) (q (w 0x31848608b4d0e06 0x245217ac967212a 0x36e44b24317a14a 0xc7675088ba8633) (w 0x25da191c6271ab5 0x5d462e429f853e 0xca6290800a864b 0x3982196c3bd1175))) (q (q (w 0x1cf2198c51f0e32 0xd041d9434386f2 0x17b440981948683 0x24040848696832b) (w 0x1d8c0ca86b309e2 0x282c4b3827b04fa 0x84065896d143a 0xd404380c68213)) (q (w 0x4241dc81951202 0x257c4b080cb12da 0x56473684050042 0x81c09681db02f2) (w 0x101c4a6800b014a 0x2bf2043c40112b2 0x21c4ab40a58d72 0x12dc03b4087880a)))) (q (q (q (w 0x3d947904077894a 0x2afc03b8c3114e6 0x18ac29080f30bee 0xb7c4a683ed0ada) (w 0x2ac0408175040e 0x15c203bc12b031e 0x21144c1817b0876 0x6ec68140c78c16)) (q (w 0xed411d81b91ffe 0x31c1798a1d05b2 0x844b385f7157e 0xb7c203894d0802) (w 0x2ac0408175040e 0x3cc290812b031e 0x21c03b85211eca 0x15b42028401080e))) (q (q (w 0x2d3203bc0870256 0x21e7d7874f04e6 0x35c18d86df1699 0x4340664087810e) (w 0x2584480896b1cce 0x331c202802112b2 0x1dc8298401024e 0x142008207010e)) (q (w 0x414c093806f013e 0x1fc4ac408780ee 0x2534010810f076a 0x81c004817700de) (w 0x102063d053024e 0x21c063823518e2 0x27c829806f024e 0x10042038077000a))))) (q (q (q (q (w 0x1245684041840e 0x17b440989ff042e 0x17da024c5f7157e 0x73a03bc2f304c2) (w 0x39da043c65d1aca 0x59432e409f812e 0x5c00c8870818f 0x13c0288508802f)) (q (w 0x46c2ad86168033 0xb1471f8aec81e7 0x257c46b89628213 0xee45f2410d92b6) (w 0x4ae1dc8788821f 0x259a0b2c62719a5 0x32ac39e4175a01e 0x65600c81c682ef))) (q (q (w 0x26620dcc5231bfd 0x26fa0ddcad50eea 0x1e2a0ddc1bb0eea 0x280c4d841cfa1ea) (w 0x315475281c684e7 0x182c43087cf140e 0x8c41dc813e84fb 0x64408e87970f16)) (q (w 0x21d440e8a2d185e 0x20d43c0816302ce 0xb7e4ad86c711c6 0x21144b186c72005) (w 0x15ec41c431b8c16 0x281c5ba8d2a8697 0x73a0d1c7750346 0x1ee4866811b023a)))) (q (q (q (w 0x21444a489d70a1e 0x15e42bd89732086 0xdb406141cf92ba 0x257c84c891c86b3) (w 0xec48e43618076 0x68c85b8c1886c7 0x21844b089571eae 0x13120d1c95d0c16)) (q (w 0x16ec3dc43659586 0x257c4b08957123a 0x79448e436b92ba 0x25aa0f2c95f12c2) (w 0xef40134379921a 0xdf61dd84c8804f 0x25aa1c1cac30ac5 0x25644ab8ac305be))) (q (q (w 0x9c4b342df92ba 0x9e4ac895712ca 0x1e221c2c3f712b5 0x944d0438f9d4e) (w 0x6ee0dd857b139e 0x34aa1c8ca1511c5 0x1dd442280f381e6 0xf563638e2d0266)) (q (w 0x39f20eec2e903b9 0x3fbc21c43d99bde 0xf9e1bb815687bb 0x34145bd8235063d) (w 0x1acc6d5903f1ebe 0xc7e4338c74846b 0x340c6228c3512b9 0x1acc7ad831f0b66)))))))) (q (q (q (q (q (w 0x2594782856c863f 0x1974089895707d7 0x3d5c18f8d1912ba 0x7941aa8ae1098e) (w 0xfc67928d96863f 0x257c18f83f992c2 0xc5c4bf431f8042 0x1f3c1c68a3f04e6)) (q (w 0x253404d860b108a 0x90a139c021063e 0xbb400d878f0fc2 0x123c00e8d808037) (w 0xe6c82788230f2e 0x6c5a1831785b6 0x59c0b182ed05d2 0x4cc1c68a79042e))) (q (q (w 0x407c4ba89851376 0x253404d82731362 0x211440e8abf063e 0x182c2fb88a70f9e) (w 0x131c31781c106aa 0xc7e15f8ed684e7 0x259456684830981 0x16e30587cf00b6)) (q (w 0x365c4b585b52032 0x71c04b8a6b1772 0x2584200c60b0f9e 0x131c13981651eae) (w 0x9ce4af802107f2 0x306426384f90d8d 0x9ce010895704e6 0x24746508573055d)))) (q (q (q (w 0x9cc4af44038d8e 0x101e65088e484e7 0x107e31780390345 0x108e139895b09ce) (w 0x256a212c16b17c5 0xee464f427384e6 0x1e2c3cb813f185e 0x21d4041881d027f)) (q (w 0x109427581af11c6 0x449c4b0811b023a 0x41443fe44259586 0x17ac5a74427866e) (w 0xd240708426885b 0x2c19d8d28886f 0x3d0469f8c5f0472 0x2c0219dc6271eb6))) (q (q (w 0x202473088551586 0x1641d0800906be 0xb9413d82a300c6 0x91457d843b09aa) (w 0x1da411c83b50fa2 0x10b418288671f0a 0x138c5a7871d03ca 0x25744ab816b09ce)) (q (w 0x704204833b0072 0x9ca004c42304e6 0x37944b040598072 0x25744ab84e712da) (w 0x26139800900b2 0x1662fb81dd0ee5 0x26010800912bd 0x35fc5f5427392ce))))) (q (q (q (q (w 0x253c8118f030e6e 0x15b421d8507195e 0x44c4ae82f90ae2 0x211444c88a7012e) (w 0x3e5c2c48583148e 0xd5460c8aa91b2e 0x9cc5e3860b0bda 0x256c1f8896b0ea6)) (q (w 0xa8e4af896112ae 0x25b2182c0530805 0xc146028053063a 0x25ac2fb8c19103a) (w 0xa8e4af82a312ae 0x2572182c2ff09f5 0xcee2bd831d8072 0xd7e15184c7083d))) (q (q (w 0x107e5618e5112c1 0x24721afc35f12bd 0x9dc1dd842380a6 0xa8c139895709d2) (w 0xa8e4ac802106be 0x16a171c2e30db1 0x40647cb895d00ce 0x281c63e854112d6)) (q (w 0x44c60c8097178e 0x25842f688691552 0x256c151827312ae 0x2c0c277405b92be) (w 0x25b434f86ae86bf 0xec471891d06be 0x255c241816b1632 0xbc4b2895f12b6)))) (q (w 0xa8c004827300b6 0x9ce1428be480b7 0x107a1afcbc9082d 0x2401786271ba2) (w 0x4c05b0546 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,220453289410566),(4,5030619483347588121822480509960223),(6,14161666199),(7,435608955238943130092068502454892681674762),(8,8892389102153331114141),(9,14698537099),(11,517972787932028935),(12,58830448975883),(13,252559414866778923651553181706),(16,33),(17,29319698144469982623563798),(18,282281462117727569246406565910),(19,594281948101817450320989405216),(20,963857191877173307),(21,1058472920454586482),(22,132506923581645),(23,1058472921126355058),(25,370271081194294296269087961412092477669382),(28,15503909071),(29,1843357),(30,9150580471538992431218),(31,1058466873409659014),(32,1008924524702572689),(34,1139543212646965297),(36,140207136345683326276755943755684906229778),(41,15100780659),(42,118211393142935),(43,106394327572169474570403872),(44,309519466605551063654891601952),(45,614088082995339624411006500895),(46,343043508290350041451459899711208093335570),(47,20605001551253254364886051340413034524),(48,8671010155020405497970),(50,9298167939325395976214),(51,1058472920454709362),(52,869295894427836569),(53,9335110967620418527346),(54,626472924366164547869290889416),(56,11584848044704326213661),(57,4766911016672049768654339180806282),(59,4169256920474808737806),(60,76472122120488911333630093),(61,1841989291702673418),(62,3579078221298600763417),(63,1080899648723738656),(66,117578587760862821385158673),(67,7932514332890752081946),(68,11142189240628413808657),(73,1751943688910684175),(76,1117024664418787375),(79,15089792469102649106447),(81,10552186154348875866138),(82,9335174026811630264434),(83,1121520566324584562),(86,113809185431598),(88,783705502147403802),(89,9335174017465445892210),(90,8670956121173276352647),(91,981817156507525142),(92,9298167939325395976343),(93,13824999438),(95,100953386305333496042348558),(96,19647258430245742634549270),(97,508942495779119121),(99,409845160357314579),(100,8670960626971792859293),(101,68725987041312),(102,138550947881016),(104,136354543034525),(105,123708951240861),(106,13651644583309428277298),(109,563016481593196636),(110,8855301948774091194429),(117,710602367484690443780088840211),(118,8301899612819043844240),(119,19647110820264355939172366),(120,116560246309013),(121,826973265977671980113792851991),(123,1017933926738583666),(124,9298240006267967594703),(125,1040445323980505111),(126,121510397894811),(127,1842007985212497967),(128,8486488680436583743642),(129,1012721393689206734233442402329),(130,4649870083188351113624715706251258299513126918),(132,1139547610426335346),(133,66499000662538279307149450),(134,8486484171882576412759),(135,50180425807610790075323052444025741354),(136,376862),(143,3172948079714691530758),(144,9335038907826619105480),(145,36574286124867380379582496),(148,9335070433024010682482),(149,11806208973588706730016),(152,13577312604388663763017),(153,436892599731879950),(154,9335020892325443477618),(155,517972787999858726),(157,9187537021624724111406),(159,6490670674305263026353152637091846),(160,6936809416135599331503817682403334),(161,864778000075456545),(162,1135030257507303456),(163,14831853600),(164,34155733486830477442940945),(165,287),(166,37480722140570882396266543),(168,9298212957728678314010),(169,70426718083504490834690182),(171,11806208973589243469849),(178,76473450479741743960539250),(183,1288047087694594070),(184,3579082724901046706193),(185,27202970889757340920266758),(186,72539128241580555230371872),(187,511804786775564539324742125443552307978287),(189,183623744012302),(190,120407060603014),(191,2914878324013321682975),(192,34156139364758386114945066),(195,1085491219952558233),(196,129667846659596493592453137),(198,14315236417676849315872),(199,5866771763054372855950),(200,1288047087694561294),(201,1139534414675976345),(202,86442144147048117584379915),(204,15237978922236831326225),(205,122414291183444772564230166),(206,1139543212648112304),(209,37222805977165796613424410250281484319),(211,1139543208487002257),(213,113652235457531251960594505),(214,9150643533480057020530),(215,1585333595798167584),(216,86445796809555138408865821),(217,1008911880251703329),(218,1585320400987095065),(220,1121520566727778418),(221,337598327834219589059138279401768351948822),(223,1445724207648178236),(226,1540279456911474758),(227,1288047087694594062),(228,193520556769312),(229,864734563862437919),(230,1121523315238051975),(231,258934065163822349791323311471583179341722508782673952),(232,1585320401323098144),(233,1139531115805270173),(234,32039412249643040349700102),(235,14698602610),(236,9335038901779036323954),(238,8782565628357388804037725246537760),(239,321),(240,9187564045975429071021),(241,3357663241522982936605),(242,123159933321247),(243,2170378777629410347189813675024402),(244,29318849468124207614500886),(245,3579060206901097914393),(246,7637668203529170501777),(247,37782510941170765541081120),(249,711654513233231905),(250,9187559536325937012850),(251,9335174018563480723570),(252,139104932995150),(253,1855518784631537696),(254,981886983817388059),(255,53332219731985),(256,123707541659735),(257,62266542601536204991356950),(261,65894057876106442438860822),(262,5801279234161443785724697627803695),(263,4243233054552072863763),(265,1117016413451837497),(267,6491118808599484406086204083363854),(270,475388622307086762605864542222),(271,13355924648407215857675),(272,981886983951613966),(278,89804983590394374933842684641266046042300525576445977),(280,222104838832168),(282,5132063720829809632165550032658547),(292,1040455773166362759),(294,126456253759655),(295,281367657005209174628090922228988739307333822890442791),(296,270248416054075421),(299,1612345298024603689),(300,1139540462795399282),(302,66499000698567076326113426),(304,130868618266211813188427790),(305,4132543599405718667321),(311,11807033183448947097632),(312,2304963846643437458461948597161732893064301291438990245894),(313,6125552650300996912118409267109932),(314,1134973634269118524),(315,648580473110888480),(316,32038452888361113923944463),(318,156547503022194906266844678020992598163462),(325,9150593972440189042721),(329,1139547611097522401),(330,9335174030109292626078),(332,76473745650164371492618354),(333,1062978719373975691),(335,8265006138415519318049),(336,9298240005718076661856),(340,124836680667673518697349151),(341,309519165923766794971609792538),(342,10994750418568285085706),(343,11806208973589243486237),(348,1139543211708227729),(349,1139543212648104124),(350,284754017687187867269845041178),(351,968389380619354264),(352,76171514199764863850987635),(353,1558361475721682970),(354,139104932823154),(355,307043890308155370335036063782),(356,463918595677175822),(362,11142342363015744405542),(366,864753254620586016),(367,337597330710398677913054143437268614119455),(369,68462706006797076615730131380839219232),(375,26599578134303431016497166),(378,5050891977641463437409716924014624),(384,33851841631294956146851856),(386,124523824041332731275378705),(389,10962522410936813305846571465585132070487233601550),(390,1121528813869998255),(391,2332717292596214976909105613193222),(393,68462706006797076615730131381711667232),(394,792374110366181861467627921426),(395,685564712868342685824319915616079098963386802244172411413955265564327857541464074),(396,1139531663614910570),(397,8486430094600308383775),(398,15503843414),(399,76472491149959170362638450),(400,1445717610041507888),(401,8671014676762310541426),(402,66496823753066854348906636),(403,1139531116543705242),(404,968391032034115718),(406,4612231017210392879163),(408,1121514519010885746),(412,102816485367922),(413,1040445321497026649),(414,1017931725836279922),(416,56826413414912540334506099),(417,7626485627524630825473626742292504),(421,4612231007314721300512),(424,76473745587108479151587442),(425,1012672735236750103585097056288),(426,3408064),(427,4243233067197262110767),(428,833228057832841233),(431,96723400684642093710639136),(432,104580385413352038872047647),(433,1843228),(434,136355549806806),(436,1017933926738903154),(437,67707889642707956455964703),(444,136345952124960),(446,292766415130460189),(447,136903493427381),(449,9150593984530723078176),(450,71032472504107534267965463),(454,355810211233259546),(455,11806564787647223922720),(456,648561779198386198),(463,11585073224685896048666),(468,1139540462862295195),(479,1121528812058190005),(490,4178532934403219511795994499211287),(492,960738189163255253375413248032),(493,1139547609016713330),(494,968386083493691506),(499,11806461178467112427545),(500,113648177664781274600841272),(501,856725237278706147709208191007),(502,118207567519858),(504,138544975405088),(507,71032472413995956953145367),(508,138553498230816),(509,193520556802080),(512,614088985225074293455286689818),(513,53174251895112627952432635955124625423),(515,9335065913478040993808),(519,1540279456911376406),(520,856757880895007686586643243027),(521,1531950),(522,62478746148992522211933153070536130632),(523,1441187618913452064),(524,5718927560394475298830),(525,1441187618644951072),(526,309519165923766780676683456544),(528,335),(529,15100436508),(530,22655962923353979981052183929315919004471426023455),(531,34456304550110018872164367),(532,1540279456911474710),(533,129207314866290),(535,19109802627395240610011181250073182240),(536,216059672625224),(539,34456636591503345644134415),(542,136345952116768),(545,13208990287238907355206),(547,25995004526041467670028294),(554,1139547611097276530),(573,136355549880457),(578,9335174030111171895410),(585,1139539912234213546),(593,1117015867252285472),(595,579422134970316159343226077299),(609,1558295504352788506),(610,16107962456),(612,35738154893344),(613,183623744045126),(614,183623744045070),(616,1504245711217672206),(619,1121528813870399654),(631,15101231249),(634,1967619063543171568573044056276998),(637,124523824041332731275509792),(641,123159598186640),(644,58830449360938),(649,12618090908207934595091),(651,916177787583101432530488442964),(652,927820690223259674),(655,118211795902578),(657,120410819158130),(659,8892371096552592826482),(661,118211661160562),(662,120410684416114),(663,69521278363136448215449715),(666,981901281160478835),(671,17594266599438),(679,8265105228602035347534),(687,19647110820264355939139598),(688,37782916774058281973399612),(689,53332488683552),(690,29319845722916825407553565),(693,131956428963927),(695,1121523314097250473),(697,136349642924089),(714,436899197472727065),(718,563016481593032760),(719,136901345615986),(720,10551803340134145040406),(723,1135012671697158205),(735,940939013525403961419945697309),(737,1010265461108056590888569397277),(739,5030631862445970881631764957560864),(742,37480131907821365445066780),(744,132506252452059),(749,9335169526510470668403),(752,623997044324473768516387455091),(753,48384350765078),(754,1139547610426384498),(755,1072180602567601174110311768096),(758,413),(760,105563720744993),(761,127008022667399),(762,3023201),(763,432),(765,1032479775902164654429017956383),(766,100949106403997718168330257),(767,420),(768,3579082699059637731350),(771,4612203994514123972650),(772,416),(773,428),(774,1008911880251736097),(776,424),(777,35063091961364546388115530),(778,100957481266341228218777670),(781,35737886392352),(787,129208120270962),(789,15436898419),(790,15705333875),(804,76171514199766513923932334),(805,32438948806682),(814,17594266632214),(815,12987503185538090393632),(817,297139463225581012236298698758),(842,8670987641972487217325),(844,940939013525403965817992208413),(853,15348200029416728420384),(854,33853944816841031007174696),(862,1504253408134668358),(867,113259361591311),(871,4612231017211802509372),(872,202317723697256),(873,1657386792527921200),(875,202317723697200),(876,202317723664432),(881,1103501769634365555),(886,63779392602162),(888,134705409843314),(891,124808731189362),(892,1139547610090717298),(893,134155586650226),(895,9335070435223637811314),(896,15237492522483032907790),(906,921139219441970303187357696050),(907,139104933027954),(908,136905641074802),(910,139104664330354),(915,34153888587224431340994577),(920,1135041810433212531),(924,309521583406471128460841713695),(927,1693419988130267192),(928,1693419988130136120),(929,1693419987324829752),(930,7584153648),(932,1121530463137374361),(941,1711436585663037500),(942,1711436585662906428),(943,960756330244797690802749276192),(945,128655343083563),(947,66196436693304502038814734),(953,562985691509030944),(954,6510280736),(955,33853944816841031007215656),(957,479173070429046761497146760641006253752326),(958,309517350985362219609727647761),(959,8633778867208884707359),(961,36574175444388092030746649),(962,8043708259924848148511),(963,96718677764131256539545629),(964,1441187618913386528),(965,213856219643910),(969,213308745809960),(970,220457719136328),(971,222652312666118),(972,224851335921670),(973,224853617901608),(974,34156139337718097458356256),(976,3547451),(977,4612122915974116933661),(979,3318025),(982,23575750664013640577925126),(984,3481873),(987,563012083009732650),(988,29319845736439718850330655),(990,3547417),(992,1008927827197239452),(993,3514653),(999,3514655),(1001,414381198463688733),(1002,216057524879400),(1003,3187043),(1004,220455571390504),(1007,3186983),(1009,25390246441290881143463942),(1010,3186987),(1011,32038452888361113923944458),(1012,164378196393990),(1013,3350827),(1014,19647258394225192691040270),(1015,3481903),(1017,4169432561411038691342),(1019,1139547611030405333),(1020,3186995),(1023,3219787),(1025,297122838540062315287765139462),(1026,3383611),(1027,3416379),(1029,309519467786282299260091490318),(1038,3547457),(1039,5608458752491461664792),(1040,28110587807869520008265734),(1042,222656742391880),(1045,224306009833544),(1049,1062978720179241074),(1051,181972664418344),(1052,563003285842886688),(1054,36574175471421786570489870),(1057,3481935),(1058,3514703),(1063,3383639),(1066,3514711),(1071,68727060914280),(1072,3514715),(1080,517972787932479526),(1081,10551749296938616569873),(1083,63779392733266),(1085,4464634540575601393696),(1086,2941249),(1087,10551893412126692392977),(1088,3481959),(1092,292766414593589277),(1093,3416427),(1094,544999334170386520),(1095,1504330932227366926),(1097,8892393622247848026330),(1099,11806208973589243494429),(1103,36573880323514957748928556),(1104,120410952876146),(1106,3383667),(1107,3416435),(1108,3449203),(1112,292764765259038737),(1114,86446239585456102966550542),(1116,68727060914224),(1117,563016481593065532),(1118,4169450585156269506592),(1120,563012631691485213),(1128,299615645461932316530670166048),(1129,32989308665882),(1130,124259646742642),(1132,124259109585010),(1136,1080969473349263407),(1141,27808651491857247890653213),(1156,1117015867252736089),(1158,66526963761184),(1162,66526963793952),(1168,1085496717980688557),(1175,1139547610761625714),(1182,1121530463406276722),(1191,1504255607157899334),(1192,1139534415481421978),(1193,1080959577744744497),(1194,9150639005139001606187),(1204,123709756219537),(1223,136905372278937),(1226,10551830369978246414353),(1231,986406529451376754),(1234,1053963273782313099),(1242,481918149437308975),(1261,4612194960923368480800),(1267,11142342353119804121105),(1268,3383583),(1270,9150621011629736509529),(1271,35738154827808),(1274,10551947470165694996502),(1278,3449209),(1279,26391433527334),(1283,53332421484576),(1284,3383599),(1285,32989308600346),(1286,1585320401054474271),(1287,2398328957001978265617),(1289,2892063),(1292,436884901942657053),(1293,74962256311735308865028210),(1294,508942496047685664),(1295,14508844018487257410519054),(1297,1058466873409683663),(1299,409845160357371918),(1300,66528037625904),(1301,14228775057),(1302,3547423),(1303,4543735176413940246811616043212814),(1304,2515318405289453831147565816905772),(1306,11806425149669892284448),(1308,14508844018487257410486286),(1309,563013732679901276),(1310,8043483010116975058958),(1315,4464621021528234262560),(1316,86446239720617418101612566),(1318,4206091864026900660242),(1319,1139543212782157992),(1321,14430052502),(1325,19647258443765338347929626),(1326,3579064714900315308054),(1327,1139543212648317130),(1329,136905574195401),(1330,14462787817083144306712),(1333,3514721),(1335,1135044010866016371),(1336,1139547611097522345),(1337,11142887365091176865806),(1339,436899193714614286),(1342,563003285641101341),(1344,3383643),(1348,309521584070576447957808676896),(1351,33853944816850376856010792),(1352,87421711769734),(1354,3099395317540793450536),(1357,139103322103968),(1358,123709890977999),(1359,986406530055225478),(1360,15101231311),(1362,1139531116141191322),(1364,409860003831472150),(1365,19647258394225192422604814),(1367,10551893420373096783894),(1368,309521584070535900715876286496),(1370,542278793642921171429886263318),(1371,1139531664487506066),(1372,12987016787981636984849),(1375,3547439),(1376,139103053766856),(1377,136354475982937),(1379,3416445),(1380,1139547609620979900),(1381,123705796558926),(1383,139104932528242),(1384,31131758528153741401669642),(1387,1139547610090455154),(1388,85765866643483),(1389,3383631),(1390,34155733468823776454246414),(1391,139104395993309),(1392,3416411),(1394,1044962122311319758),(1395,76473450479735696445317318),(1397,123709890199664),(1398,139104932921458),(1399,616562451916671906465533198450),(1401,1017933926604423282),(1402,9298276030116244635762),(1403,12618036865013211848726),(1406,1139547610761887858),(1407,1657386792527601681),(1410,8486340029205837258813),(1411,9298212941231439749181),(1412,8634112177563386011744),(1415,3579064684661128249366),(1416,8486340030308973068315),(1418,3481969),(1425,76473561110659443088392348),(1429,136352328261805),(1432,1504320478343520270),(1433,986406530055766216),(1435,9298280541963484291187),(1437,98967926169768),(1438,12765709902292852490266),(1439,28723617905),(1440,32340684347767820887670790),(1441,11142315338119445266446),(1443,139103053766684),(1444,1837521980254421017),(1446,1121523863450353816),(1447,16174973135),(1448,1058466873409724530),(1449,129207784136843),(1450,1058466322848465038),(1451,72846488503903778604712080),(1453,1657393389933256808),(1454,1139543212648317098),(1455,1139544862318485724),(1456,111830102944390724457275474),(1457,1139531116342493384),(1458,986406529451647123),(1459,990912327095312498),(1460,3481963),(1461,139104060407989),(1462,9335169523761758765171),(1463,183631797149710),(1465,76171477279255118197964914),(1467,87421443301514),(1468,19647258394216945615552526),(1470,123709756661920),(1473,1080943079768596527),(1474,1139547610694828146),(1475,14020088508102268911676),(1476,4206091864026900660247),(1478,1657393389933256752),(1479,3449191),(1481,968390482010407111),(1482,123709890977992),(1484,7084401006900703273116),(1487,19647258389713345988214801),(1488,19647221500728248306376718),(1490,15200626076826045120544),(1491,1121528812528042168),(1493,1504245710949048351),(1495,16710967353),(1496,1121530463741853896),(1497,1053955569750859818),(1498,123623216985036756824997898),(1502,10551803340134145040398),(1503,240187269024894923367306575878),(1507,62128917250080),(1509,136349643120727),(1510,1842040971433844776),(1511,1139534964968824946),(1512,1058466323049865370),(1513,16712106153),(1514,79167991570447),(1515,95667175546895),(1518,5801279234161443803774831741747232),(1519,16175079636),(1521,3579064684661128249358),(1522,747746613439932897057971732522),(1523,1139547611097522389),(1525,27506161805062804009533446),(1526,15503794342),(1528,9335133493863415980146),(1529,139104597278893),(1530,8634067138824709456076),(1531,11806479192865420607517),(1533,16175079440),(1535,13356005721448725102666),(1536,9298280541963484373107),(1538,138542827675707),(1539,9187564045425672831090),(1540,12766061198457352970266),(1541,131945757810735),(1542,4464548950738848653329),(1544,1085453832127946897),(1547,7121289985950399856793),(1548,409860003831472142),(1549,139103321718941),(1552,1139539913509396685),(1553,1139539913509298381),(1554,409868250168680467),(1555,1040455772025503878),(1558,481917599077490714),(1559,11806461178465904492561),(1560,8670987639222433071242),(1561,4169401059855831392281),(1562,1040451375120064627),(1563,563013732679901244),(1565,132506251952285),(1569,14430126215),(1570,517964540790104090),(1572,968389382498762887),(1573,26297235985448724523532298),(1574,9187564045424867795058),(1575,1035946125889749192),(1576,9335174030111171895441),(1577,13208413754460270772294),(1578,12765664862997775466522),(1579,136904701657257),(1580,1121498023584923801),(1581,71032952232058840738758770),(1583,1040455772629491847),(1584,136905574195431),(1585,7707625170669437038695704552898632),(1586,94904624852840169098043423),(1587,940931153109499728499986358304),(1588,139104932823221),(1589,12765561280205473407007),(1590,8117553798412569755763),(1595,307042983687456023622700843014),(1598,12987016787981905813536),(1599,11806479192865622065184),(1601,76473745654661923538010226),(1602,129758144512075),(1603,8670983144970466771151),(1604,104576695564619044209549341),(1605,98416425255046),(1608,10551893412126692425745),(1611,2914918847612801204238),(1612,114852565094406983399596124),(1613,299615645461891771489036132384),(1616,139103321661585),(1619,986399381619105906),(1620,9335174029561348718773),(1622,132506251927705),(1626,2515296122368783587787465577086982),(1627,1414190210337841178),(1628,436884902009831455),(1630,1139544860908806301),(1631,9298240006267967611082),(1633,9298240006267967471818),(1634,14428987415),(1635,136352327991353),(1637,1666466560019808338),(1638,128658296430691),(1639,76473561187229983072297136),(1640,198463056855046),(1641,9335137998015014060238),(1642,8670956116774760177821),(1643,12323415953562860642318),(1646,981902930159935603),(1648,15100780689),(1651,76473745650166570851860680),(1652,120960977551387),(1653,9335174027361318961352),(1656,139103321694353),(1657,16711614581),(1658,968387732828217458),(1659,711653963477475462),(1661,1139543212648267957),(1665,139103053611165),(1667,9187577553474702426318),(1669,1121514519010951282),(1670,139104395993248),(1672,12765628834200420999194),(1674,1085494518957662409),(1676,104580717454789895864901658),(1677,1121523315976626377),(1678,10552551026191699140667),(1679,2170366398229017461856369264246802),(1680,11806208973589042167833),(1682,1017933926738862194),(1684,1139534962686836850),(1685,1837521980254511180),(1688,1085496717980950733),(1689,68725986557981),(1691,500954132654754361014874962027194406789152),(1692,1630361895557636173),(1693,292766414593564689),(1695,1058470171138973835),(1696,1581102),(1699,127008761258150),(1700,11806208973588706598929),(1701,127008022642823),(1702,14430126281),(1703,33853944816850376856051752),(1704,105565599809583),(1705,8338914712448710787186),(1707,1139543212648259791),(1709,1044962122310992040),(1710,9335169523209788039283),(1711,7416419864085382987911),(1712,815239503753166984),(1715,120960977158219),(1717,7416298266895443984529),(1719,139100906021032),(1720,1058466322848489614),(1722,121510733349021),(1723,136904767873081),(1724,9335038907277064642675),(1725,118211392823431),(1728,12322780866295170981919),(1729,9335137998015014060177),(1731,1121523866068074670),(1732,1058466323184050376),(1733,1085496717980852429),(1735,1121523315976560841),(1738,1099002568590942322),(1739,6510313504),(1740,66194370657973198062354454),(1741,1139539913106604205),(1742,136904768495769),(1743,1121528813870399662),(1744,11806479192865622130720),(1745,14020088512500852293692),(1746,284744042610167870445854998534),(1747,19109254895859496708051656836041007114),(1748,1139540462862344349),(1750,9335169523759611019379),(1751,13577366650333239451695),(1752,111229698818183583327068231),(1754,3506368),(1756,1139539913106366621),(1757,1139547611097555113),(1758,14020088509751536082989),(1761,1121511768487010418),(1763,53199119357155448965939336),(1765,1062978718434410635),(1766,1017928976990093426),(1769,12987052816778924843040),(1770,9335110971468507898056),(1772,113809252556943),(1773,32039633624114613744893962),(1774,921139219441970303187357958226),(1778,37782510941182860168790047),(1779,75264524669136513130995919),(1781,986399382491603098),(1782,1139534963089514610),(1783,11806479223652350337056),(1784,1121528813869736050),(1785,7261360160768925175141195976376392),(1787,1842034374364004401),(1789,15101231182),(1792,16174424142),(1793,1139547609687883890),(1794,1139547610694869106),(1798,2140056527769685803014),(1799,1139547608614240440),(1801,34156139369260888915304480),(1802,1040445326933483655),(1803,9187564043226314031272),(1805,8265127751551598854258),(1807,11806425149670160719904),(1809,136904701190297),(1812,4169432588352093552672),(1814,235301998436383),(1816,139104932405362),(1819,1139531116678127770),(1822,139104932528309),(1824,1139531116543623282),(1829,205060126621702),(1831,1121528264047370354),(1834,116009685147786),(1836,138548934877277),(1837,120410953375858),(1838,851283140420542555),(1840,134154512908402),(1841,1139547611097522290),(1843,1116980128896524377),(1844,355810211233259542),(1845,138548934615101),(1846,118211392749703),(1848,1139547608681250930),(1849,119853948723275),(1851,1842004685268148230),(1853,123709823656089),(1854,1747432393037717551),(1855,968390482010407062),(1856,1824007878944710662),(1858,23878683284360327426474001),(1859,1139547609218121885),(1860,1819489987075645487),(1862,954876932133216271),(1864,1302574),(1874,32039412254177976394047494),(1876,15101190256),(1877,120960977551507),(1878,1581086),(1880,626464461073684928479320195186),(1881,111225640025577860217970735),(1885,1139547607003398258),(1890,1139531116342476954),(1891,1135039612349022224),(1893,118210788909194),(1894,1008919579853389968),(1896,931005871798895159290219675704),(1897,9150688560678224183411),(1898,1017933926738837618),(1899,1139528917520367730),(1900,626472622171607639805522198643),(1902,1013428127551111282),(1904,1504330932227366982),(1906,1040449725651321031),(1907,7600923335263932358715),(1909,5111711971772808855189187672096916),(1910,127008023109782),(1912,9298280541963685331113),(1913,927828394320977935),(1914,581898014790542441863391010931),(1915,9150422813657874776121),(1916,7600896314770914394139),(1918,8264843959344266731547),(1920,481918149437284378),(1921,1657386792527921249),(1923,86446239720617418101612558),(1925,995415378779332754),(1926,1116998273120764071),(1927,1058472919313989746),(1928,1058473471284396146),(1929,1139539913509134509),(1930,1139539913509036205),(1931,102816350888050),(1933,1139543212648366256),(1934,9335174026808475754610),(1937,11806997106822568337440),(1941,9298172442926768193692),(1942,1139543212648308850),(1944,9150620967646654177296),(1945,124258908258418),(1947,5866753748655930482823),(1948,968389379210018962),(1949,9187537018878160076914),(1950,9335137985368885264541),(1951,1085496716369961130),(1953,1058466873409249419),(1954,370242003926238310068324362332096472162318),(1955,9334903784441547784225),(1956,837756402579759239),(1958,1085494518957547689),(1960,1378133375638200343),(1961,16175079625),(1962,179773641162792),(1963,119859249930267),(1964,1121528814205984944),(1965,9335137998015349252265),(1966,5801279235974610861471135504269343),(1967,1139544862318485692),(1968,1139547610761887925),(1969,12765628834750780792858),(1970,16174973073),(1972,409863304178384925),(1973,13355929156955920621615),(1974,1121523315976298665),(1976,116010960453811),(1977,1121525513992953970),(1978,1121524415823773900),(1980,1049465171444646094),(1981,1135044011469906035),(1982,1121528813870227632),(1984,1058472916428152946),(1986,1139527816330846322),(1988,1058466322848104590),(1990,2089234281818527575651939109789706),(1991,113260301246479),(1992,8634112156672665083962),(1995,66526963752992),(1997,1058473471284658290),(1998,9150666051479267508390),(1999,11806564761258609205280),(2000,1765436345381347334),(2001,114852565094406981922807837),(2002,9298240006267967209642),(2003,8671005660219421343883),(2004,109412029908202684592807978),(2005,1139539363686375538),(2006,113809051148334),(2008,292759817054060569),(2009,136347831410803),(2010,136353804386393),(2012,292759816450072593),(2013,508942495779250208),(2016,1058466323049701515),(2018,34155253799430815851380785),(2019,4464621025926280765472),(2021,16711753912),(2023,120410617364555),(2027,4766908538978287230469930816168050),(2028,104576326557677776622018591),(2029,15975173127648921772049),(2031,1837521980388278297),(2033,117657944973335),(2034,117658348617751),(2035,15033139232),(2036,264946673867810079443064709137),(2037,792352958149339777467081490464),(2038,1630433370859986986),(2041,6125438744705404038538038238920710),(2042,53170438334111096570304130470648160262),(2043,1058466322848080019),(2045,136904701386921),(2046,9187311814154826997899),(2048,123709756276881),(2049,1504258906229694478),(2050,1035946126091075698),(2051,53332421386269),(2053,7464236255727811469451055304548409),(2054,109412398870107956040917039),(2056,13651540942794041221170),(2057,1824026575072108616),(2059,1837537373954220104),(2060,12987052816778052313120),(2064,9798991883),(2065,37480722275694266527842348),(2066,517973337956999210),(2067,20771641892937597656682705808196436000),(2068,1751932692720738310),(2075,37782510941167465194053654),(2076,9335137998015349260457),(2077,9187446934790850691186),(2079,1139543212648005808),(2080,10551974491763392094230),(2082,13872496542763753201720),(2083,891425031574052344718489354278),(2086,126458267320526),(2088,1823983689688825871),(2092,8670987648569691291822),(2094,36271058496239748084465688),(2096,108203325485551235583762470),(2097,139104060121269),(2099,13429788193594314154028),(2100,15053101672080754696236),(2102,86446239810705904330080287),(2104,139103322218641),(2105,123709823328401),(2106,106112536010767),(2109,842271545871089778),(2110,1121524412400894064),(2112,826973266125254944300971843607),(2113,1657386792527601711),(2114,75264524660127115389788336),(2116,76473745650164370754699433),(2117,1121528813870096557),(2118,826978101976098343806891646990),(2119,9187564043226314358990),(2121,353),(2122,136904834941030),(2125,71032472544653680582041734),(2128,623997044324473749823011897524),(2129,86441406191725022686732313),(2131,139104932503705),(2134,279807093454708262015361998880),(2136,109412029908191688335450154),(2140,4612194960923368349713),(2144,136905372786872),(2146,4612194957624229470234),(2150,1747449987975569480),(2151,1134960438518939680),(2152,9150512881256066441231),(2155,1121528812595151032),(2156,66196547657538609962229900),(2167,1824007880823758854),(2169,32342344752912628957028366),(2170,12765628834200420605963),(2194,76473450479738993033724076),(2200,1058470170803527819),(2210,10551947454772330766350),(2232,1139531116342124698),(2235,9335169515515353694236),(2236,225330477507074490446970503183),(2239,76473450479738993235148974),(2242,34456304550111119189278738),(2244,7084401006901038776476),(2259,279807396055062016701030105128),(2281,123709823377561),(2288,132506252435616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2574151cf9712c1 0x16c20fc96b0072 0xeec08d8d1e885b 0xec4b2891d1552) (w 0x11260b5837106ea 0xec1bec37d1239 0x25ac01c895d0892 0x16c0048957085a)) (q (w 0x26010895912be 0x59c0b1801b062d 0x2afc29f860b108a 0xe3417482ed0bee) (w 0x17141fd405b8266 0x10b65a481c8862f 0x112618b836f0f36 0x85403a90d91ec9))) (q (q (w 0x116671b8b6c80eb 0x10e466785491d89 0x117e2ed903f033a 0x1ab202dc05b1345) (w 0x37bc45d875b0b8a 0xba402d83bd0e0a 0x2afc40e821705da 0x16e2f688bf0bee)) (q (w 0x268c81483d90ee5 0x1d6a1ecc09b012a 0x118e6f788bb151e 0xba44e483bd0e0a) (w 0xf6410b805b05da 0x22fc2fb8abf103a 0x188c28b405b8bda 0x2b1c4098462842f)))) (q (q (q (w 0x33ea1ecc7c913d2 0x434411c8ba122ee 0x2d1c3b7446391f2 0x11be35983b50776) (w 0x6bc2d9845912b9 0x1b1c0e3815907f6 0x204c40d89e914d6 0x118c359846f0f12)) (q (w 0x28bc2ef8cfa88b3 0x266447782390116 0x7047ad830908b2 0x1acc5ab82e712ae) (w 0x70420480090bb6 0x11663b9896c8613 0x212c5da8879042d 0x17043ca882b104a))) (q (q (w 0x368c18b901902ce 0x22945638a6b038e 0x204c40a881b13d2 0x25b41de870518fe) (w 0x18bc4ad896b0d8e 0xa32231c0090b22 0x28b40c4428d8fd2 0x426a0c4c5f70c16)) (q (w 0x15c46a5856d08a6 0x2b0c1b88ab088df 0x44c48e846f05be 0xbec1ec887f177a) (w 0x19f400488e305ee 0x1c144ab83bd0d9a 0xc24231896b12da 0x256c363867d12ae))))) (q (q (q (q (w 0xd54453805a85bf 0xb7c4b0405b871a 0xc2680b83fa85bf 0x15a44b08ac310f5) (w 0x8e43288f150c82 0x25341888f5b1e36 0x5644b5895b071a 0x33ec38185490b5a)) (q (w 0x13dc560843916be 0x212c10b43118bb6 0x404c3ca857b10f2 0xc5c80c85c1082a) (w 0x2b1c4fe8a6b1b46 0x205440b881b114a 0xc2210bc7051026 0x374a184c0971cee))) (q (q (w 0x11bc4ae8ac3082a 0x247418481910226 0x27f41d0901902ba 0x231451687a114d6) (w 0xa9c3ad88cb1192 0x368412d83010562 0x1c1410b8def18fe 0x1644317896d077a)) (q (w 0x1cc6f542178cfa 0x16c10b40739e86 0xc444b5867d0b22 0x1b3416f80bd12ae) (w 0x25844ad862f0012 0x85e44c82e280b7 0x1af404b8f550895 0xabc1db85cd0266)))) (q (q (q (w 0x408c781873b0992 0x226442282f905fa 0x16242c18a471026 0x365c2f6860b1f2e) (w 0x18bc4b58967178e 0x16c004867d0b22 0xb7e4ad875312ae 0x334171d00b12d9)) (q (w 0x17b42c485831132 0x16c4b58967178e 0x34aa02dc96105be 0x25c4348e77062e) (w 0x14fc3ba85ed0cba 0x204c095821685bf 0xda421e895c8257 0x258402d86270012))) (q (q (w 0x3bd4040841880b7 0x15ec544896c842f 0x16cc5608309980a 0xe44ae8e15007e) (w 0x16ba188c49b09c6 0x15ec2d9803f042e 0xe46ab895d0612 0x2424d89570622)) (q (w 0x85e4b0896b00b6 0xe44ae90931ba5 0x3f1c4b343098b66 0xc2401f8e15129a) (w 0x85c4b589610936 0x2f4210bc00900b6 0x317c005852d1f02 0x4c10b862720b2)))))) (q (q (q (q (q (w 0x2db202dc00900b6 0x16c4ac42178d66 0x2cac07a815280b7 0xfd412e8f490dc2) (w 0x16b40d08b990452 0x1dbc2a4855109f2 0x1acc10b8b5f19f6 0xbec1ec40f59a1a)) (q (w 0x238c0e38ba105ee 0x25b438284f90d8e 0x1b342d3891d02ba 0x17444ab80f500a6) (w 0x2402d867d12d6 0x41cc2b940f58382 0x259c1dd82770992 0x2445de4153923a))) (q (q (w 0xbf41b887cf0fce 0x3343058a0b05f2 0x5741c6896708b2 0x174c4ad891d0b4e) (w 0x14c0a941a18baa 0x3d44b589570342 0x3d602d80090cfa 0x308421c847715c9)) (q (w 0x57432e41538c4e 0xe144ab803b123a 0x3d602d800901ea 0x117427380531435) (w 0x2a7401f810b09c2 0x16c07a849b0026 0x844ac81c10012 0x25fc48a897680b7)))) (q (q (q (w 0x6861c1896081eb 0x169c12ec27512d5 0x410448e42759582 0x182c3e785710226) (w 0x9dc229827484ef 0x2407a81a112c2 0x34540d040f58b66 0x27220d0c05b0c5a)) (q (w 0x259463e89c71932 0x21a445f895b12ce 0x177c6ba81a10bda 0x16cc02d800901ea) (w 0x177c19689c881eb 0xa7c145860d03e2 0x240e085b301ea 0x176c5998bf481eb))) (q (q (w 0x169c72c825c8343 0x18b468a81a083e3 0x9767cb895c8343 0x36f413ac3750601) (w 0x25b43828da11bde 0x59c0b1801a8517 0x26c7348b43071a 0x22fc40981890516)) (q (w 0x11642fb8abf0bda 0x256c4b2896b12ae 0x3d4004862f0342 0x25aa00dc05b0d9a) (w 0x6c0d0c95d0546 0x8e41a28fc48037 0x10e45b682450d86 0x16a4031851d05ca))))) (q (q (q (q (w 0x11f4040810b0b5e 0x114c4a7817b0d7a 0x21140e082770876 0x21a463e85410c16) (w 0x18e5e382e70bda 0x5ee2598db10d79 0x1d4c03181970b99 0x21a463e85410b22)) (q (w 0x1732031c5ed178e 0x7c417181971b42 0x25744a6817b00c6 0x15042bd8fc709f6) (w 0x164480c8c7d178e 0x21a4409862d0012 0x182c42285ed1132 0x25844ad805b12ce))) (q (q (w 0x3d400d896b12ae 0x160c0e4401b8042 0x18e18b90191056 0x8420f801b12b1) (w 0x11f48588c2c8037 0xa147628b6302b2 0x187c37d40f58a0e 0x19740ac8d9883e3)) (q (w 0x9de0eb825c848b 0x2584004801b12d6 0x27c32e40098042 0x26c03b401b8a7e) (w 0x80c6708ef2813f 0x182c3e781c10322 0x254c65089128517 0x2ef214fc94d05e6)))) (q (q (q (w 0x17b4409891d0806 0x255c01d860b0f9e 0x38468f42e38012 0x1c42d08309868e) (w 0x27bc48e825b02ba 0x182c3e785a70992 0xec188c5f70f42 0x16c171896512ae)) (q (w 0x139c02dc9590012 0x13a41c742e38012 0x259c2f683bb1026 0xcb64ab803b123a) (w 0x2564004805b05c6 0x3b9c78040098042 0x3d5c200405b871a 0x334c4af896112b6))) (q (q (w 0x942171c0090c56 0x56450542518776 0x1dbc2a483b522e2 0x24742ef821716be) (w 0x2d7413d895704a2 0xb8c004862b0d66 0x93c11f8270842f 0xbb41428b432032)) (q (w 0x874495893105d2 0x2c440ae81670266 0x240e0838d0136 0x2afc2f688b310d2) (w 0x3be402d424f8bee 0x3bf202dc1c1133a 0x16e02d838d049e 0x9441538c9104e9))))))) (q (q (q (q (q (q (w 0x28640ae82af073e 0x17b4409891d00b6 0x17dc3d0860b0f9e 0x16e4b5895b12c2) (w 0x40941ba839b1a3d 0x1da41da869d1972 0xccc19787030eda 0x2fd428386ef0dd2)) (q (w 0x2594666805b0bbe 0x255c4b1896112d6 0x176c10b85ff1152 0x16e366800905c6) (w 0x85e2dd83bb11d5 0x10e468184d315cd 0x362c52f849b19ba 0x10944ae424f8c56))) (q (q (w 0x257c10b891d049e 0x2d7413d896112d6 0x18ac52f849b08fa 0x85e02d800912ae) (w 0x32d2090c4e30241 0x542848681184a 0x4172127caa91832 0x73c5df846d0aaa)) (q (w 0x10ec3ba85390c72 0x11f424484d9169e 0x21845c7888b049e 0x281c04080150f9e) (w 0x182c31085ff06aa 0x273c4eb8c191552 0x1b3400481c11376 0x31ac259824e839f)))) (q (q (q (w 0x195c3f142718d02 0x21c431c8fe9185e 0x2d3c21d88ef0a72 0x11f424084d909d6) (w 0x545c7888b04e2 0xd54430881d0102 0x17dc60c8aa90bfe 0x27044e389bf0c16)) (q (w 0x9c63668b091362 0x243431c859316c1 0x11f426c843b122a 0x2e3c454888b049e) (w 0x2042ff8355140e 0x257c4b28ccd0442 0x70413881cf12c6 0x16c36687530012))) (q (q (w 0x2d3a0e7c957042e 0x47a127c1591c6e 0x9c603883e70666 0x177c3b48b6b1da5) (w 0xa2434e8271123a 0x5466685090d02 0x93c32e81c70226 0x1f3c2f688130aaa)) (q (w 0x9742fb87a10c16 0x48412e424f92ca 0x222c2ed824f08fa 0x73c4b5800906aa) (w 0x258402d821712ae 0x131469b896680b7 0x1d4c4b5896312b6 0x17b444c886900b6))))) (q (q (q (q (w 0x9f2090c9610012 0x6ac6f941cf8236 0x192c2da86e70dca 0x1340258c6b0986) (w 0x182c43085ed1166 0x1232026c5ff171e 0x27461287ab0ffe 0xee451842178f5a)) (q (w 0x1fc7dd8eb3076e 0x540e7804d042e 0x30645548a07060a 0x257c7ab89670ca6) (w 0x242f6889912c6 0x3a92026c4c712d6 0x31147ec811b095a 0x1344b041cf802a))) (q (q (w 0x19f402d87530242 0x2440e3404d92ae 0x52617f81488243 0x256c10bcd37178d) (w 0x19f43a9896712c6 0x2264434805b12d6 0x1b42127c0090bda 0x1a744b389630ca6)) (q (w 0x2264127849b0d22 0x1344b5862b0bda 0x1364b0800900b6 0xbe417e801f0209) (w 0x1d14629821f1a72 0x3334830901918fa 0x17b4434896512b6 0x17fc5c786531116)))) (q (q (q (w 0x255c4b5896712c6 0x16c02683550132 0x9cc4e541058012 0x162469c8446849f) (w 0x1dd47cb89150a72 0x314c00f84c71456 0x25944718ccd20c2 0x17b418283551116)) (q (w 0x242ff8b8f12c6 0x134082896b12ce 0x1dda026c96100b6 0x37bc02dc75b06ea) (w 0x1c1418b83bd1b42 0x255c4b5845912da 0x22fc43488130d9a 0x41633e804d0bda))) (q (q (w 0x1d743ad83751a9d 0xef46d087731bde 0x25dc4e389c90e0a 0x17b440988bf020a) (w 0x416366867d009a 0x1cfa138c04d12d9 0x22cc2c185892016 0x1c142f6888d1132)) (q (w 0x25f44c089790ca6 0x1624805427392fe 0x22642e08967111a 0x17b439c84c912c6) (w 0x25b44b58705077a 0x414026800904e6 0x404c6cb410592c2 0x1bac07483350ffa)))))) (q (q (q (q (q (w 0x2e3c4548def0356 0x17b42ff881d1166 0x3e442fb870510ee 0x9ce4bf898112f2) (w 0x9d614086a70d05 0x58c1978ad103cd 0x255478089b502ce 0x16a0f3c9d7129a)) (q (w 0x132445f85c506e2 0xef42f687730e72 0x258c0d58a9480b7 0xdc41ba8dbd199a) (w 0x22fc5c785c50b82 0x1ce4264805b1166 0x1c141de85ed0bfe 0x9cc366827112d6))) (q (q (w 0x16e004804d020a 0xd4c34f8131202d 0x273c4eb89dd170e 0x4c62f688bf1132) (w 0x6aa138d02713a5 0x1b3c4e68a950c42 0x17142e082b104e2 0x1c146f787390eb6)) (q (w 0x1dcc6d0825b0262 0x22fc5c7896d077a 0x17b42ff88131166 0x134004827300b6) (w 0x14f454a405b820a 0x36f412d8d390263 0x132445d8def0356 0x22cc45f8b8f1116)))) (q (q (q (w 0xef43b988771026 0x1c142f685ff06aa 0x25dc4e389bf1392 0x41402d8b091382) (w 0x1422026c009009a 0x1c541ca868320ce 0xee43cd8895115e 0x16e2ff88a9076e)) (q (w 0x41614082b10d05 0x97c12ac255026d 0x1884264861b00b6 0x9ce27982ba84e3) (w 0xb9c0ac845f1125 0x9ec35989ef1416 0x255c13983b516ba 0x9ce02680090c56))) (q (q (w 0x3fd43cb8083038d 0xc040428117022a 0x23ea042c2310f26 0x3b1a13ec2fb19c2) (w 0x186c13e80851f72 0xee4656891906ee 0x260436685a7076e 0x182c3e785ed1026)) (q (w 0x9ce139896c84fb 0x3c1c0ac832717bd 0xa06656808b1922 0x237414084e71245) (w 0x2404140ccad1942 0x2372144c60b0f9e 0xddc14442e39942 0xa261dd83b5009a))))) (q (q (q (q (w 0x23f4042865904a9 0x1b3401d892b1252 0x182c3e785ed1026 0x1f3c14082cb0c36) (w 0x41a428442558c16 0x1884142879b1ed6 0xbb427c88f311e2 0x186c12a894d05e2)) (q (w 0xeec1db83b90512 0x1b344b5804d076a 0x241aa888b04e6 0xccc68f425592ae) (w 0x12c00a8da48503 0x16845de8071054e 0x182c3e7891d04a2 0xdc44f785f70f42))) (q (q (w 0x132144c4c906ea 0x255c12a82890076 0xccc02e425592d6 0x32b4499815d00e2) (w 0xdc41bb83751232 0x17dc3d0827d0992 0x13413982551302 0x103436c405d92d6)) (q (w 0x1a7436842558ca6 0x3b44381876b04e7 0x22cc44c83b504aa 0x1744be86530bda) (w 0x9f6004897912d6 0x27bc77b82ff080d 0x1344be827d0992 0x954487427d80ba)))) (q (q (q (w 0x306a144c3771226 0xc9e49482198432 0xc9c10c825501b9 0x338447842898512) (w 0x273449480c3064f 0x19645c1808486a7 0x411439f8cf11226 0x24742f4876d0e06)) (q (w 0x17b4459881306a6 0xeec1da860b0f9e 0xd4e30d83b9076e 0x86406e80c305c5) (w 0xeec14483530707 0x2ef2144c5ed1132 0x182c3e7825104f2 0x9e4678891c84f3))) (q (q (w 0xbfc17982f911b6 0xdd41bb83711226 0x24b417f82e286a7 0x54199828c85c7) (w 0x1c416782a70096 0x1f3c12885a1177a 0xa362fb87a10c16 0xd4c146821905c5)) (q (w 0x19f414484c913de 0x134004805d12d6 0x3ee4120428984fa 0x314c00f88dd0fc2) (w 0x18848308ca10faa 0x2e3c06e8b051256 0xddc1ba89010bfe 0xeec1bb89010432)))))))) (q (q (q (q (q (q (q (w 0x3e8210cc3b9076e 0x1f5431c801f803e 0x28d417e90610c42 0x374582892b0ca6) (w 0x23d417d808481bb 0x9064898ce11706 0x411438182730ee1 0x90406183270ca6)) (q (w 0x226440980dd0bd2 0x182c3e785ed1166 0xeec1da85ff171e 0x86430d83b9076e) (w 0x30e1dd82190706 0xbcc3ea801f18a5 0x243c3109061020a 0xa3200fc9111226))) (q (q (w 0xb8c0ae80710502 0xdd41b885f70f42 0x7c01d89ef0992 0x27bc1b8837706ea) (w 0x9f414480c30992 0x2e3c02e896b009a 0x241aa888b0bfe 0xbdc042401f92da)) (q (w 0x348427c88f91f72 0xa344988cad122e 0x25fc3b98da104b6 0x1f3c2f688130d9a) (w 0x12b4266405d8c16 0x25c434e808b01b6 0x338427386e111ca 0xb9c2c38651113e)))) (q (q (q (w 0x167439f85a7079a 0x3bdc48184c90c36 0x2114459804d0ea6 0x204c6f787050c16) (w 0x244bc801f0bda 0xdd42e587768117 0x13244f788bb0eb6 0x22c65685a7123e)) (q (w 0x1c1445f86cd0ea6 0x13433e805d1bde 0x22e00f85ed1026 0x22ec3ad825b1a9d) (w 0x22c1de87731b42 0x22fc02e87051bde 0x1b3400f85ed1026 0x105a02ec67d009a))) (q (q (w 0x212045c69d037e 0xc42042c25b06de 0x21448b80c3995a 0x222c08281e70596) (w 0xd5426487cf1026 0x1dcc30585ed0c42 0x273c4bf89d7077a 0x7c3a9804d0012)) (q (w 0x1f62042c05d0d9a 0x169c3fd875b0d4e 0x3bdc1ba8cad066a 0x34e406d40dd8ea6) (w 0xf3429d889f0d4a 0x374264859d0e7e 0x222c6f786eb01d2 0x204c45988bf1152))))) (q (q (q (q (w 0x17b42ff835510ee 0x1c144bc897b1f22 0x240406186ac81bb 0xddc3ad84b30562) (w 0x22ec45f825b06e2 0x1d4c2f687730992 0x3741de87050d9a 0x24026805d010a)) (q (w 0xa341b1405d803e 0x6ac09840858ee6 0x1a7c4e6862110ee 0x1d6c25982b1010a) (w 0x22fc5c7825b06e2 0x1dcc26488bb1166 0xef438285ed0bfe 0x174026896b12ae))) (q (q (w 0x7e4ac801f0012 0x234c070832f1a3d 0x40442d6404d8cba 0x36c3ad85b3072e) (w 0x249a02ec1590e0a 0x2582042c95122e2 0x396c4ae891d0402 0x56400f8277010a)) (q (w 0x255c4b5896d02ba 0x15ec1bc40859eae 0xec4b040c392ba 0xb240e1802481b7) (w 0x2b740e18a5c81bb 0x2f3c5a741058af6 0x3d920dfc6290263 0x79e5af86c70e3a)))) (q (q (q (w 0x257c4b28d1112b5 0x18a4100cdcd0a0e 0x218400083ed03ce 0x182c3e781c70226) (w 0x40640a041e78cba 0x2444b08ac3140e 0x258c4ad8ca10882 0x25744af8fe50a32)) (q (w 0x17b443481c103ce 0x1f3c0e3801510aa 0x2400f865d0c16 0x137422683dc8283) (w 0x20c09f41e78ae2 0x86627588e2827f 0x79c4ae811b027e 0x44c0e380150282))) (q (q (w 0x182c32e88130f9e 0x258a0a0c01f0bda 0x22644348967042e 0x100a0f3c95b0bda) (w 0x17b440989610076 0x85e30587cf038e 0x44c43083ed0401 0x19f4314865d0c16)) (q (w 0x85c30781e706ca 0x25ac0a0801f0012 0x2e220f3c08512ae 0x308c094420186ea) (w 0x259c4b18c530c3e 0x2e3c2b8843b089a 0x4a632e81130bfe 0x14ac3d590210139)))))) (q (q (q (q (q (w 0x160c2c4856d0862 0x294c21c84ab121a 0x5426382cb1cda 0x2762f683050226) (w 0xedc1dc82010c95 0x253403f87631f76 0x18a45e78967013a 0x25ac0a0801f0252)) (q (w 0x71c32e81e712ae 0x214004860b0f9e 0x2582004c96b0186 0x27632e81131dba) (w 0x2b2c09f822311c5 0x25747f2811b12c2 0x71c00a8009013a 0x182c32e88130f9e))) (q (q (w 0x7040f384c70bda 0x25ac4ab8085003e 0x174c5a8400992da 0x30e65082a2813b) (w 0x3f9408d813f11c6 0x71c00a81d712ba 0x25ac0e0860b0f9e 0x19742f6881312ae)) (q (w 0x25b400f8009010a 0x384025811e8013 0x36844698a0b06ee 0x71c00a8957077a) (w 0x204c3e78f570cba 0x242aa85ed0c16 0x46c8c2404b92d6 0x3d5c32e88d31416)))) (q (q (q (w 0xef422c8da106ea 0x17b44098def12ae 0x7c4b5804b12ba 0x21a025c0090ea6) (w 0xf3c3af40858b72 0x16bc3c581730b66 0x11f402880df023a 0x204c2c880dd004a)) (q (w 0x21e0ac85ed117e 0x41443c58e890319 0x17b44098def011e 0x25ac01d82a281bb) (w 0x75c4ae815d123a 0x12e00f804b12ae 0x19741b880e12309 0x12c4b588d31416))) (q (q (w 0xef43b984c904b6 0x2600f800912ae 0x7e0b781591569 0x4332004c00912b1) (w 0xe14012404b8fae 0x8400441298b22 0x4fe2818a6e8013 0xdb41da8fcb0575)) (q (w 0x3c6c173861b13de 0x504332813e8283 0x3d920b9c0090cca 0x15b20c6c7470e46) (w 0x6f205ccb370172 0x42840ac8eeb019e 0xd9c2a8865d1492 0x15b48608c610226))))) (q (q (q (q (w 0x3d9430587cf166e 0x26f2067c0091802 0x1ba42878975077a 0x31841b687030992) (w 0x187c2ff88a92182 0x634067895d15ca 0x33e004866502e6 0x8e20b9cbe70871)) (q (w 0x12ec1328f6103c2 0x346c0b98f7d0d7e 0x423c09f800909ae 0x24067862d0cca) (w 0x5ce5f38f64827f 0x4fc0b980b90bc1 0x240e080cf0c5a 0x43041b680cc8173))) (q (q (w 0x2e600480b91cc6 0x37dc28a833301d5 0x20ac5df878b0206 0xc3c11685b7219a) (w 0xc2c2c28091012e 0x340c18c40cf8b16 0x29dc64b891d0906 0x11a46dc8ee081d7)) (q (w 0x16ec421905d123a 0x1f342d985b50b6e 0xb92081c9f50c02 0x364321800b0522) (w 0x40c089811f0ae2 0x3ac0408091012e 0x429c2f98239060e 0x18bc39a80cf1202)))) (q (q (q (w 0x130a09fc66d0aaa 0xfac2838641190a 0x1a74540856d0ae2 0x2c3c70988690226) (w 0x257c328813f141a 0x4fe61a89571eae 0x47c2b680d90dc5 0x2c3a0c6c5550226)) (q (w 0x24404b818d0206 0x2d3411c813901d6 0x1d1c39285550e6a 0x12ec1af40eb92be) (w 0x1ae45068875103a 0x3db4480862d019e 0x1cd44af80eb0712 0x1d3c1b685550c5e))) (q (q (w 0x30d43a387230872 0x259c09f89571eae 0x256c05c80090f0a 0x33e0e089610812) (w 0x10447ec91791831 0x218442a87cf12be 0x15e42ba89570c16 0x68c4cb40eb8eea)) (q (w 0x40c07589608207 0x33e31780cf12ba 0x21a42b68a810585 0x40dc4ae83fb0226) (w 0x257c0b58de50b72 0x33c4b0895712da 0x3ae2d982c4819f 0x2cc4ae81038f72))))))) (q (q (q (q (q (q (w 0x4fe4b0895f12ae 0x11a42368b5b0c29 0x25920c6c7ff0862 0x16e4155895d00ce) (w 0x259c08983bd1bca 0x704032896d12b6 0x257c09f895702d6 0x258400480b9019e)) (q (w 0x2e62228d8080cb 0x35da067c1671f19 0x217c61b8da10ca2 0x2cc40c8413f877a) (w 0x21a456d8875145a 0x5ac042896c837b 0x79e1f8895e83c3 0x2faa100c62b19a6))) (q (q (w 0x14bc26580d908ce 0x15c42b6843b0a6a 0x21146cb85b50fee 0x240f082010c16) (w 0x2aa460c80150226 0x13d44ad41e192b6 0x31543ba85750236 0x5ac0f0801512ba)) (q (w 0x255c4af8aa91832 0x786032860b10c2 0x257c4b686c71015 0x80680280b31eca) (w 0x16cc10bc6b315f9 0x257c6f287b912da 0x1944ab820112ba 0x1aaa100c1e10012)))) (q (q (q (w 0x25b41de85b90bf6 0x4162895b12ce 0x16cc162896c845b 0x9064ae8de50f72) (w 0x8044af8957045a 0xfaa0f0c00903c2 0x2aa4089860b10c2 0x5ac68c895d12b6)) (q (w 0x255c4af860b10c2 0x2a042f3420183c2 0x120c2dc8b3d10c6 0x5ac4b2895b12da) (w 0x18a4000835112ae 0x8044af89570482 0x2584032800903c2 0x7862d985aa80cb))) (q (q (w 0x10e2100ccbf0b5d 0x18ac69881011ef6 0x449415a903e8203 0x313a116d17f16ba) (w 0x34ac3ba42418a3a 0x2114846853e84cb 0x39dc13242738c16 0x4cc29f81c7023a)) (q (w 0x17a13ec60b0f9e 0x11042f688690b86 0x17c18b826480bf 0x9f404b80910f32) (w 0x17b443484410a26 0x8a02fc60b10aa 0x70c73b8c4b1a56 0x8e048809702c6))))) (q (q (q (q (w 0x341a048c47d1b01 0x3d6204bce5b0e2e 0xc345a68381149e 0x9f63328a712182) (w 0x22c7ac42818812 0xc341de836d0e06 0x22e4b690c118c2 0x240e082810812)) (q (w 0x2e9c7bc428192ae 0x2b247b242898e9e 0xa241b684c9076a 0x624471428989e2) (w 0x238a144c28903f2 0x2ebc31c428d9eca 0x2594666844104e2 0x17fc5c7873512c6))) (q (q (w 0x1b3418d8c5104e3 0x25744ab81f90ea6 0xa041aa888b0512 0xa32144c00900ca) (w 0x256c7bd82410312 0x39dc09087988313 0xb7c6958513023a 0x25b43ba8441062e)) (q (w 0x1f3c2f6886912c6 0x255c4ad860b10aa 0xa04144818912ba 0x27ba090c0650012) (w 0x6262f688990626 0x66617f81990255 0x1aec3a581a52311 0x2b2471b851d0aa6)))) (q (q (q (w 0x2b0421c8ceb0e46 0x2c0e68238834b 0xa6c5b58eab1b36 0x2b040d286b9092a) (w 0x1aec14d41cd8c5a 0x15bc3928ecb0472 0x19ac22987470c9a 0x7363168409039a)) (q (w 0x6966108d1b0349 0x19fc0b78cc5129d 0x22f452d89e915b6 0x2d2453242818256) (w 0x2c3c1978df70faa 0xbf40ae81e90182 0xe7c6d380708183 0x204c4f48805038e))) (q (q (w 0x190c3a7836d1fd6 0x2c02180a105ca 0x44c2b685710a52 0x57414082fd0182) (w 0xed41f982b7123a 0xa9418386c30ede 0x12ac634823900f2 0x92468d8ac119ce)) (q (w 0x259c0cc88e31eda 0x6944b287350c5e 0x10e00481c1039a 0xbcc04d87010255) (w 0x6944b28043129a 0x1cd44ad8967039a 0x255c31781c10012 0x5ea021c0650242)))))) (q (q (q (q (q (w 0x197401186e90c3e 0x11f44a7855b0aae 0x2fcc381872318da 0x388c85385b30472) (w 0x15ac2ba827318fa 0x256c4ab84c512ce 0x21142f6889910d2 0x25742ff88a90c16)) (q (w 0x48403280090086 0x3c0c31885168047 0x37dc81186bd109a 0x225c1db83b90b9a) (w 0xdb438184c90c36 0x10e48448bd308ce 0x19f478a8c210472 0x204c31587530b22))) (q (q (w 0x22a430588451132 0x1fdc4b185550bfe 0x259c63e85b318d2 0x332a021c5ed10d2) (w 0x313c038cbb10a0e 0x417403d801a80f3 0x87c03c84671056 0x10c4b28ccd1a72)) (q (w 0x27c63e894d0a82 0x256c4ab84c512ce 0x22a42f688690e6a 0x222c09085550bfe) (w 0x24011806506aa 0x258c02f895a8037 0x8c00d895d12ae 0x3ca00dc0650b22)))) (q (q (q (w 0x25b426282df062e 0x17b4434895b12ae 0x2574011c60b108a 0x234c0ac80728087) (w 0xdec2c7832f08ce 0x200442c844912ca 0x4fc48e85b305f2 0xc5c2e0818d04b6)) (q (w 0xef46998d970ee6 0x25b426280cd12ce 0x164439a895b12ae 0x17b444c88691026) (w 0x10c2aa860b108a 0x19400481210036 0x6c0eb80648037 0x256c1ea83908087))) (q (q (w 0x2574004801b1be2 0xdb4157405f8086 0x1e62ef8acf123a 0x17c4ae81090045) (w 0x2400d80650086 0x2b5c2968ab68087 0x17e4ab80790df2 0x25b418b80f30ee9)) (q (w 0x204c0eb895d00be 0x182c42285ed10d2 0x257401283850c52 0x16444b1895b03ae) (w 0x1874838896c804b 0x4004363405f8d8e 0x24743e78bbd1a3a 0x1e64ad89570c16))))) (q (q (q (q (w 0xe3203dc2272001 0xec050c91d02ba 0x2534060c95b12ae 0x17944b640f387fe) (w 0x3d5c1c68d408243 0x2b046b3412b92b6 0x5ee21d84531b02 0x15b42b8851d1dc9)) (q (w 0x6662bd8244831b 0x35020d2c2470471 0x33a40e341cd9cd2 0x211c1fd8a2d0b66) (w 0x25347c78bab037a 0x14a4005849707fe 0x6342b8856d0876 0x6f64ad81c11a96))) (q (q (w 0x365c3ba88452101 0x44c0de895d0c16 0x3cc4b0895b0256 0x7a079c95b039a) (w 0x894565401f9426 0x21844af81a306c2 0x2df20dec95d0c16 0x7a615181cd844a)) (q (w 0x18bc0e080fb037a 0x3cc01c895d098e 0xec0d0421f92d6 0x255c10f85a1123a) (w 0x3cc01c860b0f9e 0x9163918a2a843f 0x2ae453e88e312da 0x2f5c12281508493)))) (q (q (q (w 0xffc4ab891d02ba 0x9cc1ff905884e7 0x9242ac88770c3e 0x1c0c034891d177a) (w 0x7343a5909512c2 0x3ec1c38d9d037a 0x21a4263862f0382 0x182c3e789570bda)) (q (w 0x3fec079803912ba 0xe1c03440fb843e 0x6f62be877480d3 0xec4b080691202) (w 0x3fec07d85a1123a 0x257430587cf043e 0x3ee07989570072 0x24744b685bf12c9))) (q (q (w 0x25840688193005e 0x1e840f4895f1f2e 0x182c2fb88bf10c2 0x255c07d80f30bda) (w 0x7044ae8fe512d6 0x34607981131dda 0x57448e819901b5 0x255c4ae865d1eae)) (q (w 0x3cc068803912d6 0x1a43368d9c81a3 0x255c5de891d00d3 0x36e068860b0f9e) (w 0x36a0c9c7190e95 0xe1c0c983ff1d1a 0x36e07980fb01a2 0x3f92034c06901a1))))))))) (q (q (q (q (q (q (q (q (w 0x7d206dc1c101b6 0x36a0e6c3872182 0x1d7206dc0f30072 0x25b438185c9078a) (w 0x1f2456381090e96 0xe1c034891d2082 0x3ec4ab80d101b6 0x148c2ec85ac80d3)) (q (w 0x6440b78e8d02b2 0x5be0da8875145a 0x5bc48e815d161d 0x255c03489010afa) (w 0x3ec1ff895d01b6 0x1d8c393406981e6 0x13a408588e30936 0x7345ca89671202))) (q (q (w 0x258406984e109ce 0x4c1ff894d00d2 0x34407d80f30382 0x16cc0fb406981b6) (w 0x37943dc836b12da 0x257c4ae89570c1e 0x25942df812082df 0x2584069802f123a)) (q (w 0x201c5708ac702de 0x1a44af89f50f92 0x3444ab80fb01e6 0x1a6079803901b6) (w 0x126c0d7857b003d 0x34611291e0803f 0x34e3338f4d0645 0x36e0068c8b1e65)))) (q (q (q (w 0x288a079c4e712c1 0x305a07dcc01166e 0xd406b8dc70352 0x34e31380d2806b) (w 0x25b2034c02100d1 0x25944b387630f6e 0x177c6d440d7999a 0x42c2eb8a2a8243)) (q (w 0x1a7423e88e30242 0x259c812868713ce 0x2afc1428963199a 0x35c304888b0bee) (w 0x259400981c100d2 0x1a74090891c82df 0x258c7c79025177a 0x1f3c0b782850382))) (q (q (w 0x1a44b280d70c16 0xf5c3cb880c82df 0x25404780e1065e 0x2aa46328f01196e) (w 0x3d5c1109025032e 0x102c4b181e512be 0x17dc3d082850382 0x840b780690042)) (q (w 0x259403480d70ea6 0x6a62728dea82df 0x197405480351fc9 0x86c0d4815902fa) (w 0x2b640a840358382 0x60423e82e7006a 0x25b434f900d0d0a 0x5bc1b4895d0046))))) (q (q (q (q (w 0x25844b186091116 0xa144b389e711c6 0x17dc55f894d12ca 0xcfa011c0690c52) (w 0x25ac37c8ad70a5a 0x25840118bf11f2e 0x25340b7836912ba 0x16ba011c0690c52)) (q (w 0xd62ef81211fda 0x3c02011c0210045 0x8845548c2d086e 0x25947ab895f0382) (w 0x84011894d02de 0x2e1c28381e08047 0xe6c1cc847d0dde 0x258c666860717fe))) (q (q (w 0xffc01140a982b2 0x3e3c05f8c7c8047 0x5647ab905912b6 0x2ec205fc94d0382) (w 0xdfc2b687f70e62 0x16243ba4121886a 0x376c612879882a3 0x4844b581511056)) (q (w 0x73c4ae8a2b0a72 0x23c82c895f140e 0x256c4718113012a 0xe34439865d038e) (w 0x1f3c4228861017e 0x18ac2f6860b10d2 0x259c034894d0cfa 0x15e24d8056817f)))) (q (q (q (w 0x15c4ad83851cd1 0x5647ab85ed10d2 0xe1c0c98a2a80af 0x6bc439896b11c6) (w 0x17b430588690f9e 0xfdc4ae8fe512b6 0x4864a681c103ae 0x25b41f78f851455)) (q (w 0x3064042895b17ae 0x25844a6838d03ca 0x253402b812112be 0x8c1ff8961017e) (w 0x25b40fb84a2810b 0x7943dc8de50b66 0x4844af808512ba 0x25344b080bf00ae))) (q (q (w 0x15c32e802307fe 0x25340118961017e 0x3f5c232402387fe 0x15e6b88b550872) (w 0x2f5a011c0210045 0x7045a18f8f09d6 0x2efc08f4085929a 0x122c73481c904ca)) (q (w 0x59c0b18e771076 0x12bc2f6886902d6 0x1a41428963204a 0xe3470080b0817f) (w 0x2afc042823f017e 0xa1466685f70a12 0x2160348963129a 0xd343ae85c504c9)))))) (q (q (q (q (q (w 0xbac06783c1136a 0x2f5c5398b43176a 0x59c4b1894d11c6 0x182c3e785ed117e) (w 0x26d2058c5f7157e 0xc0c11783c3066e 0x1e5c11e87f50ffa 0x4745398b432052)) (q (w 0x59c4b1840b0386 0x2afc0eb895d02c6 0x222c01a896d0bee 0x57448e80690c12) (w 0x2fe7ab828502b2 0x2f405f8aaf1c01 0x222c01a896d0162 0x257430586090f9e))) (q (q (w 0x5747ab891d03ae 0xa1403486cd02b2 0x71a01ac085129a 0x1f3c0708349084e) (w 0x182c6168f010cba 0x2f62758f8e8163 0x253404280350161 0xd6011896507fe)) (q (w 0x441df80750471 0x6ec2a7821b131e 0x3e246cc8ef30406 0x257473480690382) (w 0x1a42008c53f0102 0x39dc34e801d0122 0x99202ec06300ba 0x25ac080895d176a)))) (q (q (q (w 0x3e3c734813300ba 0x59c7ab905912b6 0x22fc43481c102b2 0x18ac116896d0bda) (w 0x22a430588450f9e 0x256a02ec94d0bfe 0x21643980758432 0x182c3e7805d071a)) (q (w 0x298c4b5405d929a 0x126c0d786f11bd6 0xe14434905917a2 0x75c4ae80110bda) (w 0x5740b58f57123a 0xffc02e894d02b2 0x4601a80690046 0x182c1c687cf0109))) (q (q (w 0x8c1ff894d0022 0xed4505401192c2 0x255c01080108047 0x113402a8e7e8023) (w 0x13a45eb40358872 0xffc82c8053147a 0x255c00880690c56 0xec54e810a80bb)) (q (w 0x126c0e080110026 0x5404781d4810b 0x1f4c3e180e1033e 0x2cfc86283c51832) (w 0x89473d8acb0b66 0xec48e8967098e 0x24476e8fe48123 0x704089895f1eae))))) (q (q (q (q (w 0x1744ab867d0022 0x2dc04283ff129a 0x6c202ec957010a 0x44029891d00f6) (w 0x347402f407b92ae 0x24744ad8a3d0d32 0x1e8403d805312be 0x17dc45f87cf10c2)) (q (w 0x255c00885ed0c16 0xe14095405380ba 0x108a029c05d00a6 0x17e008865d02ba) (w 0x256c0eb812912b9 0x17e034805f12c6 0x19741058ce103f9 0x174029805f0022))) (q (q (w 0x52c68e405392ae 0x139c4ab91e112b6 0x4202ec01100a6 0x146202fc05309ce) (w 0x447ab805309f2 0x14e010805f00ba 0x4202ec03b0021 0x279c471405f96fa)) (q (w 0x17c11389670ec6 0x14c00885f7157e 0x256a02fc3ff129a 0x30400840698142) (w 0x8402f83ff129a 0x1e400884e700bf 0x7ca03cc05d0022 0x34402e807909f2)))) (q (q (q (w 0x17e00881c100be 0x22d203cc4e90021 0x182c3e7895720ea 0x8402e805f00f2) (w 0x3d8c2d9861c80f3 0x257c4ad860b10c2 0x1e4029801112ca 0x1ee02f805d03fa)) (q (w 0x89c4af877f12b5 0x1e4029801100f6 0xe8a008c05f00ba 0x1e8419783570b32) (w 0x43bc10740538bee 0x1224029823115a2 0x333481286870d46 0x8fc11e86091116))) (q (q (w 0x44756405392c6 0x17601c89ec8023 0x17241e28cf30eb9 0x1be202fc5ed117e) (w 0x142203ccad71ee2 0x22a437785071f9e 0xb2c125407b8bfe 0x246170894c810b)) (q (w 0x932050c6951299 0xb2c60340b18596 0x2fe1658d86816f 0x367a060c2cb1ab5) (w 0xb2c61840cf8596 0x42e1658c268203 0x4492090c2cb1c2d 0xb2c76c41298596))))))) (q (q (q (q (q (q (w 0x52e16590588257 0x19220b1c2cb0459 0x34fc4a641678596 0x2d605a894c82df) (w 0xc8a0becc5f1299 0xb2c11a419f8596 0x6c6165829e8353 0x2532069c2cb01a5)) (q (w 0x9f44a641b59c2a 0x22e045894c8377 0x383a0e0c0af1f4d 0x15f418e41c38cd6) (w 0x7562918aa0839b 0x386a0f0c0010c39 0x7a635982591eca 0x3aea0eac1d51445))) (q (q (w 0x1a6a0f9cf1d0b3e 0x337424d8d710122 0x18ac61187f70872 0x3ff47d6800a8123) (w 0x3aec758829919ea 0x1aec344903b159e 0x1c5c4978e711646 0x7d668582c500d6)) (q (w 0x13240fbc36d159d 0x7d65c281f5076a 0x25e16280970001 0x10e2052c4bb0149) (w 0x3eea0feccdd0fee 0x5640f6420383ee 0x82e221893c83db 0x319a107c4c703f1)))) (q (q (q (w 0x17b445f88130b72 0x3dec6f384388437 0x18ac107849b0d22 0x2c7fb856c843f) (w 0x2d600980b50a3a 0x1a4c23e869d0ac1 0x64c86b42258d36 0x89c1b681ee844f)) (q (w 0x3dec120843883df 0x297c23e84ca845b 0x85e56f8216845f 0x3020c2c1851f11) (w 0x189c23d8f1104d2 0x5546b08f0c8183 0x70e0e1874e82ab 0x38f211ac2f30da5))) (q (q (w 0x388c62c423da0c6 0x2cdc2b64241a182 0x1a7436b4249824e 0x93600889588497) (w 0x29c57780a10871 0x5bc00580db00ce 0x363c07c813b02fa 0x10d403640a18c4e)) (q (w 0x39b422d805480db 0x1b45c9856880ab 0x10cc2488b6280db 0x35e4673406d80da) (w 0x2b045528ce6814f 0x158c2a1871081b7 0x197c57e413b9476 0x1e7440d869d14d6))))) (q (q (q (q (w 0x1a74856417d9c3e 0xed4701892f0b66 0x3ac0a4417d82fa 0x3dac19581f081d7) (w 0x1da41da869d136a 0xd6c56741498eda 0x4820f8cad700f2 0x20c0ca412194e2)) (q (w 0x30ea041c5f7145a 0x148c2d641958412 0x44004893484cb 0x32e065895e84d3) (w 0x9a2139c1e712c1 0x564011427d9d22 0x2b45158f891592 0x1a7413d8aff11c6))) (q (q (w 0x3e424d86910d36 0x73c4ae402392ce 0x257c32e81c70122 0x22640118f5704e6) (w 0x38b42f687cf10c2 0x25644ab8961126a 0x18ac13e84c70022 0x1b2011ce910cfa)) (q (w 0x1560098055153e 0x13947e5835911c5 0x1fdc02a8d790872 0x8c4b3801112b2) (w 0x392c6ee405584fa 0x143c08d85b521ea 0x2aa42ff88a90f72 0x3374038856c80db)))) (q (q (q (w 0x2aa4089806d12ba 0x154110895f002e 0x25844ab87350ea6 0x182c4308ccd12ca) (w 0x9f42ff88a912c6 0x13200bc9350046 0x3341de80a904ae 0x24d400b896d04e6)) (q (w 0x25944b3801112b2 0x258c2f688bf199a 0x17fc4548b8f12ae 0x3a4401186091116) (w 0x7940f98028802f 0x7d4052805712be 0x24d44ab801112b2 0x9f400b81f10c52))) (q (q (w 0xa600682988047 0x2b447181f701d5 0x256413e80170046 0x8e4b089670022) (w 0x75c47184df00ad 0x256400b82732172 0x24d44b389570022 0x1cd4013802312da)) (q (w 0x8c4b6801704fa 0x42e447140178022 0x8c4b68017015a 0x25644ab8967126a) (w 0xfa00bce910022 0x258424d81b5028e 0xfe56080a68047 0x204c01f813f12d9)))))) (q (q (q (q (q (w 0x18b44b28d8f0bda 0x8e01c89670046 0xe401181a312bd 0x444ac8957126a) (w 0x5c317827d098e 0x381405040239d22 0x424081895e807f 0x25844ab803912ba)) (q (w 0x13613e80170046 0x1cd4026802712d9 0x5c011803f0022 0x5e010811104fa) (w 0xa9c17e834704f1 0x9444f788d30992 0x238a011c15d0776 0xcb44ac402789d2))) (q (q (w 0x5e01080170022 0x15b201fc4dd043d 0x40dc0898e6d0652 0x892026c0b512be) (w 0x143c2dc82bd04f6 0x257401f895f1eae 0x255c4b683bd009a 0x10e4315816f12b2)) (q (w 0x137426381f91ef6 0x24d400b80110012 0x7bc4af403f92c2 0x25644b0803f189a) (w 0x13740fc896d12ae 0x4449a8009098e 0x3a4400b84e7002e 0x1360fc808a807f)))) (q (q (q (w 0x444ac8017098e 0x44201fc03f12ae 0x4401f80558012 0x122c1978836807f) (w 0x4094343839d0d4a 0x33cc375405784ea 0x96c0b580570736 0x31fc1de877d06da)) (q (w 0x3343d088a91116 0x1824041881312da 0x17b40fc85f70bfe 0x25944ab8959199a) (w 0x15e008800912c6 0x5647ab8af3169d 0x15c0f8896d0efa 0x131c00484eb11c6))) (q (q (w 0x255c0088959002e 0x44401f862912ca 0x131c0268054807f 0x255c0088959002e) (w 0x2ef447e4017807e 0x5e0108016807f 0x44026c09912b1 0x6140054055802e)) (q (w 0x331c45840578026 0x76c103820511c6 0x1b600889591522 0x1b4038ce671219) (w 0x444ac9007123a 0x15c4af801712d6 0x15e02a80f304d2 0x3c047cf81ed1201))))) (q (q (q (q (w 0x1b448e83bb07ce 0x25ac4ab801112b2 0x1b600b85ed1026 0x1b4079807112d5) (w 0x9a402a805712ca 0xb641418ad080af 0xedc1dc80d905ae 0x238c7cf800b05e2)) (q (w 0x15c04080ab015e 0x17b42fb8813157e 0x255c008895904d2 0x257202bc01712c6) (w 0x3cc4b58f971af6 0x84134805500ae 0x2afc1db810e80ab 0xbcc2fb8a1d1f76))) (q (q (w 0x25ac19d877480af 0x3aa202ac96100aa 0xec48e83bb143a 0x5c008895912ae) (w 0x59a02ac02100aa 0x3542036c62d03f2 0x5a038c0170022 0x2872041c0550406)) (q (w 0x22b438a40918776 0x25404790511c1a 0x2e9463181d08143 0xb12052c869117e) (w 0xef402c40a79e16 0xe640b6804880b3 0x704080847d18aa 0xedc1dc81fd12ba)))) (q (q (q (w 0x182c4f78c2310c2 0x258c4af82f304e6 0x154008895912ce 0x5c0a5807112ae) (w 0x74c4af40498c56 0x142448e805308fa 0x2594179888913fe 0x259c66680d70ec6)) (q (w 0x5c038801112b2 0x259a024c9570092 0x276c4b640538106 0x14c041c95712ce) (w 0x1260248017049a 0x124c3a78e871ee9 0x9ec1b683b5123a 0x15c7dd8a1d1432))) (q (q (w 0x255c02a862f0106 0x444ac896705e6 0x14e0248961002e 0x255c4b3876300ad) (w 0x124317801112b2 0x152024c01700a6 0xbc410c4053841e 0x14c4b6877300ab)) (q (w 0x255c0088959002e 0x255a024c04900a7 0x247447188e11a76 0x4454d82090422) (w 0x20c00b824d00e2 0x14c00b8049049a 0xec048891c802f 0x444ac895712ce)))))))) (q (q (q (q (q (w 0x5e01080168093 0x256449a801b12c1 0x92029c0170022 0x258400480650086) (w 0x5c0088959126a 0x15042e6400980a6 0x26748800880a7 0xbcc7dd8baf0e89)) (q (w 0x25640048fc712d6 0x622004c9670022 0x258202bc2f31f8e 0x12602480098012) (w 0x234c26482fd0611 0x5741dd88890cba 0xec49a891d0046 0x444ac895712ce))) (q (q (w 0x54a004ce910012 0x124004402383ae 0x428c04d803e8013 0x1261089000807f) (w 0x24743b183bb1d09 0x255c01d895b11c6 0x1c600b801112b2 0x8400440839d22)) (q (w 0x368c8098e888013 0x2463b98def077a 0x1944b0801b0049 0x6e12680170022) (w 0x96c1a38c910601 0x27bc4698a2d054e 0xeec2fb82510992 0x255c4ad891d02ba)))) (q (q (q (w 0x9600486cd002e 0x6c1268009195a 0x1a44ab406584d2 0x6c0048cad002e) (w 0x9a2032c26900ca 0xec012401b8036 0x2f7a012c24d0036 0x41b2034c0090a3a)) (q (w 0x446da87cf002e 0x44c2b68069004a 0x6c00b80250516 0x5c0088f5c80d3) (w 0x874670881e8153 0x1f3c04d803f2146 0x3384474403f9b6a 0x83401f8bdd1f72))) (q (q (w 0x446da87cf0152 0x194012801b002e 0x112200dc06912ba 0x963b98da105d2) (w 0x18f200dc01b1269 0xc5c166857504c6 0x2400881ba807f 0x244ab824d0116)) (q (w 0x1a618b842c80cb 0x5c008804312c1 0x7ea021c01b049a 0x2ef486089e906da) (w 0xec7c7891d0776 0x5c008895912ae 0x6c13480650012 0x6e01089350086))))) (w 0x439d22 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,220453289410566),(4,1966266),(6,14161666199),(7,435608955238943130092068502454892681674762),(8,1581242),(9,14698537099),(11,1695930),(12,58830448975883),(13,1523870),(15,4766908537161725260207902129643542),(16,33),(17,76473229100791863464018034),(18,58492522495123795613116365056478806041),(19,15101190160),(20,626472924366146531271623958642),(21,1058472920454586482),(22,132506923581645),(23,1058472921126355058),(25,370271081194294296269087961412092477669382),(26,118211728761036),(28,15503909071),(29,1843357),(30,9150580471538992431218),(31,267919558546175499683585682783467342304786608560627744),(32,1008924524702572689),(33,1523758),(34,1139543212646965297),(36,123709756268689),(37,1598831200272343112),(38,1117024664419827759),(41,37480131907824114224136220),(42,1085481314012241967),(43,4169423581151026864160),(44,37783138013372382013898784),(45,492749472769627473792103522737424108576808),(46,74961665925839760250421337),(47,9187307279764779655197),(48,8671010155020405497970),(49,123323420671536547729367072),(51,1058472920454709362),(52,15054128499941815091225),(53,9335110967620418527346),(54,75264524655623508245200943),(56,8634089638676473962528),(57,581898317464849825274986209434),(58,16173875216),(59,4169256920474808737806),(60,9335174021861546033266),(61,66194370739048437453832234),(62,3579078221298600763417),(63,1080899648723738656),(65,8634089638677481390112),(66,92370185011247),(67,298108124922625970065864949709856122855451),(68,11142189240628413808657),(72,517282369375258677805407727164430578212896),(73,1751943688910684175),(75,9335174024062515658866),(76,1117024664418787375),(78,9335110970919221911666),(79,4169319980766203215903),(80,503638508511097500389883153429334566518799),(81,10552186154348875866138),(82,560806112307312164021452330342159718154272),(83,76473745551076383328977010),(88,126456253702191),(89,9335174017465445892210),(91,9187564045425672339503),(92,100949106322925775902466055),(93,13824999438),(94,1085454381346054159),(95,1121523866068074543),(96,74962256311735304636481583),(97,9334741631762734702624),(99,409845160357314579),(100,8670960626971792859293),(101,119855156830240),(102,138550947881016),(103,1121528813870399535),(104,1085491219952836761),(105,8892389116447518769199),(106,13651644583309428277298),(109,626472924366164547868888203418),(110,2535600801592744571832816499810310),(118,8301899612819043844240),(119,19647110820264355939172366),(120,116560246309013),(122,7342858740377850935391221648416815),(123,1017933926738583666),(124,9298240006267967594703),(125,623997044324491785664011559027),(126,121510397894811),(127,1842007985212497967),(130,2454451365810391832186183173267483),(132,1139547610426335346),(133,1040455772025176111),(134,8486484171882576412759),(143,3172948079714691530758),(144,9335174030110903517231),(145,36574286124867380379582496),(148,76473450479738993033707567),(149,626472622171607639805521715247),(152,9335137993066473447538),(153,436892599731879950),(154,9335020892325443477618),(155,517972787999858726),(157,61811637402339112532626403767691411488),(160,76473745654670721039212576),(161,864778000075456545),(162,1135030257507303456),(164,896345062003707906889892716591),(166,37480722140570882396266543),(168,66526963638304),(170,74960485118020422269583496),(171,11806208973589243469849),(177,9335137998015013797935),(178,76473450479741743960539250),(179,76171514199766513923932207),(184,3579082724901046706193),(185,1139547611097522321),(186,72539128241580555230371872),(187,511804786775564539324742125443552307978287),(189,55500400845644456337817044060641550367),(190,5132066158321991996705743103713312),(191,2914878324013321682975),(192,34156139364758386114945066),(195,1085491219952558233),(198,1040451924875903126),(199,5866771763054372855950),(200,1288047087694561294),(201,136903493353586),(202,132506251944093),(204,66193153172863779785138198),(205,122414291183444772564230166),(206,1139543212648112304),(207,8671014676761907445807),(208,136354475982880),(210,1040430481513177223),(211,1139543208487002257),(212,5132063720829809632165548891463727),(213,113652235457531251960594505),(214,9150643533480057020530),(215,1585333595798167584),(216,76473413541126329459925016),(217,1008911880251703329),(220,1121520566727778418),(222,53332152680473),(223,76473450475237594376036466),(225,1139547610426212536),(226,1540279456911474758),(227,1288047087694594062),(228,193520556769312),(229,864734563862437919),(230,1040445319886348313),(232,1585320401323098144),(233,1139531115805270173),(234,8670983145520625213554),(235,14698602610),(236,9335038901779036323954),(238,8782565628357388804037725246537760),(239,321),(240,8302016736099390718066),(241,3357663241522982936605),(243,138553095626784),(244,626470506330012841877706489970),(245,3579060206901097914393),(252,139104932995150),(254,5132066196407472397690141375299699),(255,53332219731985),(256,76171182131347190535766170),(261,108208048433065527838826566),(263,139104932995279),(265,1117016413451837497),(267,9335174030111171944562),(268,16174931984),(269,75260244393928289509924896),(275,1121528812058116210),(278,5111783787106052186673450977951859),(279,100954641075819551100887110),(280,222104838832168),(282,13577312604388730609711),(286,139104932954293),(288,1121528813869957273),(290,1139547611365761169),(292,623997044324473762465382080627),(293,202326045237296),(295,50183103494211076549645554146947227692),(298,111225640025575108888731705),(300,1139540462795399282),(302,117655865139232),(304,130868618266211813188427790),(306,990912328840200306),(311,11807033183448947097632),(312,4036773841056080181289094187642977732065189920),(313,138553499271200),(315,986354846498824224),(326,16174972944),(329,1139547611097522401),(330,9335174030109292626078),(336,9298240005718076661856),(340,124836680667673518697349151),(342,10994750418568285085706),(348,1139543211708227729),(349,1139543212648104124),(351,968389380619354264),(352,76171514199764863850987635),(354,139104932823154),(355,307043890308155370335036063782),(356,463918595677175822),(362,11142342363015744405542),(366,864753254620586016),(375,26599578134303431016497166),(378,5050891977641463437409716924014624),(394,792374110366181861467627921426),(399,76472491149959170362638450),(400,1445717610041507888),(402,66496823753066854348906636),(408,1121514519010885746),(412,102816485367922),(414,1017931725836279922),(416,56826413414912540334506099),(417,7626485627524630825473626742292504),(421,4612231007314721300512),(426,3408064),(433,1843228),(444,136345952124960),(446,702597279957581856),(454,355810211233259546),(468,1139540462862295195),(493,1139547609016713330),(500,113648177664781274600841272),(508,138553498230816),(519,1540279456911376406),(521,1531950),(523,1441187618913452064),(525,1441187618644951072),(526,309519165923766780676683456544),(528,335),(532,1540279456911474710),(533,129207314866290),(535,19109802627395240610011181250073182240),(554,1139547611097276530),(559,626472622171607635956560248947),(578,9335174030111171895410),(585,1139539912234213546),(593,1117015867252285472),(595,579422134970316159343226077299),(612,35738154893344),(616,1504245711217672206),(631,15101231249),(644,58830449360938),(649,12618090908207934595091),(655,118211795902578),(657,120410819158130),(659,8892371096552592826482),(662,120410684416114),(671,17594266599438),(687,19647110820264355939139598),(689,53332488683552),(690,29319845722916825407553565),(697,136349642924089),(714,436899197472727065),(719,136901345615986),(739,5030631862445970881631764957560864),(749,9335169526510470668403),(752,623997044324473768516387455091),(753,48384350765078),(758,413),(760,105563720744993),(762,3023201),(763,432),(766,100949106403997718168330257),(767,420),(771,4612203994514123972650),(773,428),(776,424),(777,35063091961364546388115530),(781,35737886392352),(787,129208120270962),(789,15436898419),(790,15705333875),(814,17594266632214),(817,297139463225581012236298698758),(873,1657386792527921200),(875,202317723697200),(886,63779392602162),(888,134705409843314),(891,124808731189362),(892,1139547610090717298),(893,134155586650226),(895,9335070435223637811314),(906,921139219441970303187357696050),(907,139104933027954),(908,136905641074802),(910,139104664330354),(928,1693419988130136120),(929,1693419987324829752),(932,1121530463137374361),(941,1711436585663037500),(945,128655343083563),(947,66196436693304502038814734),(953,562985691509030944),(954,6510280736),(957,479173070429046761497146760641006253752326),(961,36574175444388092030746649),(963,96718677764131256539545629),(964,1441187618913386528),(969,213308745809960),(971,222652312666118),(972,224851335921670),(977,4612122915974116933661),(979,3318025),(984,3481873),(990,3547417),(992,1008927827197239452),(999,3514655),(1007,3186983),(1010,3186987),(1013,3350827),(1014,19647258394225192691040270),(1015,3481903),(1017,4169432561411038691342),(1020,3186995),(1025,297122838540062315287765139462),(1038,3547457),(1040,28110587807869520008265734),(1049,1062978720179241074),(1052,563003285842886688),(1054,36574175471421786570489870),(1057,3481935),(1058,3514703),(1063,3383639),(1066,3514711),(1072,3514715),(1080,517972787932479526),(1081,10551749296938616569873),(1086,2941249),(1088,3481959),(1095,1504330932227366926),(1099,11806208973589243494429),(1104,120410952876146),(1107,3416435),(1108,3449203),(1112,292764765259038737),(1116,68727060914224),(1117,563016481593065532),(1118,4169450585156269506592),(1120,563012631691485213),(1128,299615645461932316530670166048),(1129,32989308665882),(1130,124259646742642),(1132,124259109585010),(1136,1080969473349263407),(1156,1117015867252736089),(1158,66526963761184),(1162,66526963793952),(1168,1085496717980688557),(1175,1139547610761625714),(1204,123709756219537),(1226,10551830369978246414353),(1231,986406529451376754),(1234,1053963273782313099),(1268,3383583),(1271,35738154827808),(1278,3449209),(1284,3383599),(1286,1585320401054474271),(1287,2398328957001978265617),(1292,436884901942657053),(1294,508942496047685664),(1295,14508844018487257410519054),(1299,409845160357371918),(1300,66528037625904),(1301,14228775057),(1302,3547423),(1306,11806425149669892284448),(1308,14508844018487257410486286),(1318,4206091864026900660242),(1321,14430052502),(1333,3514721),(1336,1139547611097522345),(1348,309521584070576447957808676896),(1352,87421711769734),(1360,15101231311),(1362,1139531116141191322),(1365,19647258394225192422604814),(1367,10551893420373096783894),(1375,3547439),(1376,139103053766856),(1377,136354475982937),(1383,139104932528242),(1384,31131758528153741401669642),(1387,1139547610090455154),(1389,3383631),(1392,3416411),(1397,123709890199664),(1398,139104932921458),(1401,1017933926604423282),(1402,9298276030116244635762),(1403,12618036865013211848726),(1407,1657386792527601681),(1411,9298212941231439749181),(1418,3481969),(1425,76473561110659443088392348),(1437,98967926169768),(1440,32340684347767820887670790),(1446,1121523863450353816),(1447,16174973135),(1449,129207784136843),(1454,1139543212648317098),(1455,1139544862318485724),(1458,986406529451647123),(1459,990912327095312498),(1460,3481963),(1463,183631797149710),(1465,76171477279255118197964914),(1467,87421443301514),(1468,19647258394216945615552526),(1470,123709756661920),(1474,1139547610694828146),(1478,1657393389933256752),(1482,123709890977992),(1487,19647258389713345988214801),(1497,1053955569750859818),(1509,136349643120727),(1510,1842040971433844776),(1511,1139534964968824946),(1512,1058466323049865370),(1514,79167991570447),(1521,3579064684661128249358),(1522,747746613439932897057971732522),(1526,15503794342),(1531,11806479192865420607517),(1533,16175079440),(1536,9298280541963484373107),(1540,12766061198457352970266),(1541,131945757810735),(1542,4464548950738848653329),(1544,1085453832127946897),(1552,1139539913509396685),(1553,1139539913509298381),(1554,409868250168680467),(1559,11806461178465904492561),(1561,4169401059855831392281),(1569,14430126215),(1572,968389382498762887),(1574,9187564045424867795058),(1579,136904701657257),(1581,71032952232058840738758770),(1584,136905574195431),(1595,307042983687456023622700843014),(1601,76473745654661923538010226),(1603,8670983144970466771151),(1604,104576695564619044209549341),(1605,98416425255046),(1611,2914918847612801204238),(1613,299615645461891771489036132384),(1616,139103321661585),(1619,986399381619105906),(1620,9335174029561348718773),(1630,1139544860908806301),(1633,9298240006267967471818),(1635,136352327991353),(1638,128658296430691),(1640,198463056855046),(1641,9335137998015014060238),(1642,8670956116774760177821),(1643,12323415953562860642318),(1648,15100780689),(1653,9335174027361318961352),(1659,711653963477475462),(1674,1085494518957662409),(1680,11806208973589042167833),(1682,1017933926738862194),(1684,1139534962686836850),(1685,1837521980254511180),(1688,1085496717980950733),(1699,127008761258150),(1700,11806208973588706598929),(1701,127008022642823),(1702,14430126281),(1705,8338914712448710787186),(1707,1139543212648259791),(1710,9335169523209788039283),(1711,7416419864085382987911),(1717,7416298266895443984529),(1719,139100906021032),(1722,121510733349021),(1728,12322780866295170981919),(1729,9335137998015014060177),(1732,1058466323184050376),(1738,1099002568590942322),(1739,6510313504),(1750,9335169523759611019379),(1751,13577366650333239451695),(1754,3506368),(1757,1139547611097555113),(1761,1121511768487010418),(1765,1062978718434410635),(1769,12987052816778924843040),(1770,9335110971468507898056),(1772,113809252556943),(1782,1139534963089514610),(1783,11806479223652350337056),(1784,1121528813869736050),(1789,15101231182),(1792,16174424142),(1793,1139547609687883890),(1794,1139547610694869106),(1798,2140056527769685803014),(1809,136904701190297),(1812,4169432588352093552672),(1816,139104932405362),(1824,1139531116543623282),(1831,1121528264047370354),(1834,116009685147786),(1837,120410953375858),(1838,851283140420542555),(1840,134154512908402),(1844,355810211233259542),(1845,138548934615101),(1846,118211392749703),(1848,1139547608681250930),(1849,119853948723275),(1854,1747432393037717551),(1856,1824007878944710662),(1860,1819489987075645487),(1864,1302574),(1880,626464461073684928479320195186),(1881,111225640025577860217970735),(1885,1139547607003398258),(1894,1008919579853389968),(1898,1017933926738837618),(1899,1139528917520367730),(1912,9298280541963685331113),(1913,927828394320977935),(1927,1058472919313989746),(1928,1058473471284396146),(1929,1139539913509134509),(1931,102816350888050),(1934,9335174026808475754610),(1937,11806997106822568337440),(1941,9298172442926768193692),(1942,1139543212648308850),(1944,9150620967646654177296),(1947,5866753748655930482823),(1948,968389379210018962),(1949,9187537018878160076914),(1950,9335137985368885264541),(1951,1085496716369961130),(1954,370242003926238310068324362332096472162318),(1955,9334903784441547784225),(1960,1378133375638200343),(1961,16175079625),(1964,1121528814205984944),(1967,1139544862318485692),(1970,16174973073),(1972,409863304178384925),(1973,13355929156955920621615),(1977,1121525513992953970),(1981,1135044011469906035),(1986,1139527816330846322),(1988,1058466322848104590),(1991,113260301246479),(1997,1058473471284658290),(1998,9150666051479267508390),(1999,11806564761258609205280),(2001,114852565094406981922807837),(2002,9298240006267967209642),(2004,109412029908202684592807978),(2005,1139539363686375538),(2008,292759817054060569),(2009,136347831410803),(2010,136353804386393),(2012,292759816450072593),(2013,508942495779250208),(2016,1058466323049701515),(2019,4464621025926280765472),(2029,15975173127648921772049),(2031,1837521980388278297),(2033,117657944973335),(2034,117658348617751),(2035,15033139232),(2041,6125438744705404038538038238920710),(2049,1504258906229694478),(2050,1035946126091075698),(2051,53332421386269),(2057,1824026575072108616),(2060,12987052816778052313120),(2066,517973337956999210),(2076,9335137998015349260457),(2079,1139543212648005808),(2082,13872496542763753201720),(2083,891425031574052344718489354278),(2086,126458267320526),(2088,1823983689688825871),(2109,842271545871089778),(2110,1121524412400894064),(2113,1657386792527601711),(2114,75264524660127115389788336),(2117,1121528813870096557),(2144,136905372786872),(2150,1747449987975569480),(2151,1134960438518939680),(2169,32342344752912628957028366),(2200,1058470170803527819),(2210,10551947454772330766350),(2259,279807396055062016701030105128),(2281,123709823377561),(2288,132506252435616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2864032c3710299 0x257c0e9891d112e 0x1a1c7d484af08fa 0x33344b287631ed6) (w 0x4064048896d0256 0x204c43488bf16d2 0x258c4b585ed0c22 0x25644ab896112b6)) (q (w 0x5c31580090022 0x632045c01b0086 0x55c48040a9824e 0x104054891d198e) (w 0x2444b685db0342 0x29ac40988bf2032 0x256c4b58db50bda 0x444ac895712c2))) (q (q (w 0x22c00d8009002e 0x4064029408b8086 0x1dcc6a4890d122a 0xbc440988690266) (w 0x25ac47185ed011a 0x25644ab896112b6 0x164404580170022 0x6a444740538086)) (q (w 0x238c7cf808d076a 0x2444b681a10082 0x22fc421891d2032 0x1844803881310d2) (w 0x256c4b5895f0bda 0x444ac895712c2 0x10c004801b002e 0x331c1be405380a6)))) (q (q (q (w 0x444ac89570076 0x6c00481870117 0x3e8c575409180a6 0x17b448e91d3117e) (w 0xec4b5895f0116 0x6c00486cd12ae 0x14e010809100a6 0x238c2b8808d16dd)) (q (w 0x256c4ae8041024e 0x35d4192408b802e 0x63c0a78d6b018a 0x8140058b77020e) (w 0xae47bd8d748123 0x2440378c11036e 0x2a4410280530012 0x8bc138406f8036))) (q (q (w 0x1bc4af821b12da 0x22c22085fd11c6 0x444ac80210d9a 0x240ca896112ae) (w 0x210c4b1862b0036 0x256c029861116d2 0x27ba037c043002e 0x16c34384af029a)) (q (w 0x33344b287631ed6 0x3484012896d02c6 0x2da403789011f62 0x17b4308881310d2) (w 0x8439a86cd0c56 0x25844ab801112b2 0x24029801b032a 0x924230405b8086))))) (q (q (q (q (w 0x422c3268bed0576 0x2fc11c80850c5a 0xd9c33280171c46 0x1be00490c118c2) (w 0x3bc4326807308c1 0x9b41338f7b1802 0xbd45a6895f14e2 0x18bc33290c100de)) (q (w 0x5c0088a9100b6 0x258402180210d9a 0x24029801b032a 0x246088f3680b7) (w 0x22a037c01b024a 0x1acc3b740738842 0x16cc2fe90c1049e 0xd3c1da83b912da))) (q (q (w 0x365c55f884306da 0x184445889ef0ee6 0x238c17880730bee 0x444ac802100de) (w 0x6c0ca896112ae 0x5c4ad800900a6 0x2ea037c05b0086 0x15c4471843b011a)) (q (w 0x256c4ae8041025a 0x5e42534073802e 0x69c315810d0252 0x94471896d02e6) (w 0x3ec40ff881310d2 0x1cc2aa857d0bda 0x14003806f1202 0x25644ab896100b6)))) (q (q (q (w 0x65401080170022 0x10c029801b0012 0x259407a86e8800b 0x19bc4b68163199a) (w 0x1d2c3a7805f0e06 0x18ac004900712be 0x17fc454861116d2 0x24741dd84c906da)) (q (w 0x840298957000a 0x1e00889590086 0x238c00384f912c1 0x24741dd89ef05e2) (w 0x444ac89570042 0x1e02180050012 0xeec860836d0991 0x444ac8957123a))) (q (q (w 0x1c00280530012 0x3d1448640058042 0x2241db82d9181a 0x3e7c04682f1185e) (w 0x1ebc409896b11c6 0x1e2fb8abf0bda 0x14442c9809309a1 0x11046e981c5219a)) (q (w 0x1c020895d1586 0x21a442188552032 0x257c2f686110c16 0x256c4ab801112b2) (w 0x964b0896b002e 0x94029c1d70945 0x258402180050036 0x140298960804b)))))) (q (q (q (q (q (w 0x2564803895e80a7 0x2474029805b8022 0x1322012c961004a 0x6c0048187198e) (w 0x17e01d891d0776 0x444ac8963004a 0x2bdc4ae406f92ae 0x29340f080e101d2)) (q (w 0xa9c12d83710426 0x27bc26488d310aa 0x257c7b481610c16 0xec48e83bb00de) (w 0x256c4b58963004a 0x5c008895912ae 0x1892012c0050036 0x142480c8fe70096))) (q (q (w 0x1d8c6da848314d6 0x140b28e9112ca 0x4400480250c5e 0x6c4b5801712b6) (w 0x12e029895f12c2 0x1040258ac3219d 0x10c02d8007123a 0x256400d805312be)) (q (w 0x5c4ad89570022 0x256402f800792c2 0x20a020c9570022 0x24020802f09f2) (w 0x1c01280050036 0xfc3ba40078042 0x1dcc02c8a6b1102 0x3346da86110882)))) (q (q (q (w 0x2dc242896312da 0x255c00889590d9a 0x257400b895b0042 0x140038e9103ae) (w 0x522012c0090036 0x2da44b687170bbe 0x1d8c010861100b2 0x6c748802512ca)) (q (w 0x444ac8005000e 0x50201fc96112ae 0x1acc11e8f1d20fa 0x2564366821b12da) (w 0x2401089570022 0x1064af8007000a 0x2b5c497835d00f1 0x14244b6869d0c3e))) (q (q (w 0x14003821b1766 0x844ab801112b2 0x5c4ad89650906 0x257c02180410ec6) (w 0x286200bc961007e 0x1d8c1dd85f703ba 0x1400d80251d22 0x844ab801112b2)) (q (w 0x9600b891d12c2 0x2474012805b12c1 0xbc44f74017802e 0x840248e9111c6) (w 0x5c0ca891d0776 0x444ac80090036 0x23044b6401192ae 0x24744ab8005042e))))) (q (q (q (q (w 0x1c00d8017032a 0x16008895f0012 0x1402184f900e1 0x160048021002e) (w 0x12003c0a70df1 0xff400240098726 0x1200bc9590023 0x181c4b1401b8826)) (q (w 0x12012c96712da 0xf7c002403f8672 0x10e14b80048083 0x12024c29d0009) (w 0x62c002404ba0f6 0x1660c1800480a7 0x1202dc3ab0009 0xf94002405f8766))) (q (q (w 0x1c6004828e80df 0x12039c0090669 0xeb40024079880a 0x2161d780048107) (w 0x12044c3b10009 0xe9c002408b874a 0x24678b8004811b 0x12049c3e30009)) (q (w 0x329c00240a787c2 0x2ae1d480048153 0x12056c6ff0009 0x354c00240af9cba) (w 0x2ee6ae8004816b 0x1205fc0091ea1 0x370c00240c59f82 0x35e6f68004819b)))) (q (q (q (w 0x12075cb670009 0x44c400240f39ade 0x40666a800481eb 0x12081cf130009) (w 0x3d1c00241079242 0x43e19e8004821b 0x3832088ccbd0009 0x2415641258012)) (q (w 0x3260648004824f 0x12094cb650009 0x2418a40058682 0x21e00480868257) (w 0x352004c0090141 0x2a050c0e101c6 0x35672d80f71886 0x16e02d85a51c05))) (q (q (w 0x35439988d51349 0x3566928d951cb6 0x33344b68fb30dd1 0x38e020823881c3) (w 0x8e2012c02512c9 0x1f44ad40f7807e 0x4b62e7826480fb 0x24744b683cf0f11)) (q (w 0xd8a099c9590076 0x32244ad413f82be 0xec4b2891d12da 0x77c099414192be) (w 0x2b5c02d86f8828f 0x44c4508fe480b7 0x52e5fb891c8293 0x19720a6c3e912cd))))))) (q (q (q (q (q (q (w 0x182c3e781c7002a 0x25842e48a88802b 0x25ac4b6891d1586 0x14b401e80ea82a7) (w 0x44026801a807b 0x1406c8ff2809b 0x22075c27b05a6 0x8d40c086350a26)) (q (w 0xb5417985ed1132 0x66a0abc6110fde 0xacc1188ad10236 0x18443f782d502ae) (w 0x23c50e8fbb069e 0x3ac17985f704c2 0x257c11c895d04a6 0x308c7c4810303fa))) (q (q (w 0x20404a896312b6 0x1cd4315817f04c2 0x1f3c2fb8753009a 0xd544538db510aa) (w 0xed430887ef0022 0xbcc50e8fbb069e 0x3ae49a801b002e 0x257c13d80e500f5)) (q (w 0x28406380050cba 0x33344b2800901b2 0x1d4c026873504c2 0x441aa88a70bee) (w 0x28747dd834f076a 0x3ac00d801705e6 0x2582002c967126a 0x3e3c09980f90196)))) (q (q (q (w 0x25b44ac807705e6 0x24d42f688130c56 0x25646d789648013 0x242f6889912da) (w 0x4400d800512ce 0x117c6c140058042 0x27bc40982e71f3e 0x2564315801b0bda)) (q (w 0x443598dad076a 0x19420b4009800a 0x12bc6d683b513de 0x1d4c81285090d3a) (w 0x982026c5ed1026 0x1baa032c2d3059a 0x47c38387fb0256 0x742208b410006))) (q (q (w 0x13ac29f895b0142 0x22a42f68813059e 0xa1c7ed88e30bfe 0x18ec32c863f12ca) (w 0x220466685f700ca 0x3802001c9630c22 0x238c026800302fe 0x33344b589651fb6)) (q (w 0x24d400d85f712c6 0x14008800912b2 0x5fc173819c8007 0x24d40fc8ceb12b2) (w 0x83c01686b319a6 0x12bc63b40098036 0xb6c8128509047e 0x3342016c6110fde))))) (q (q (q (q (w 0xb344389047088a 0x6417682e9005a 0x39a404d817f01be 0x33344b281f9071a) (w 0x1cd43a986cd12c6 0x256449a86111102 0x6c00880030012 0x256a001c0050c56)) (q (w 0x1444af8d8117a2 0x8fc56886371d02 0xb6c02780708013 0x1bac2838009005b) (w 0x1f943fc80730dda 0x37c1748e891cfa 0x19f429f81c704c2 0x21143e785f712b2))) (q (q (w 0x22a430887ef0c16 0x12cc41040098bfe 0x4941a488bb0eb6 0x74438404d81d2) (w 0x71c00c804d047e 0x22fc30587cf0a7e 0x6ac2ff88a90dd6 0x17b445986111102)) (q (w 0x10fc00e877a809b 0x37c27c81cb12c2 0x21143e7853f038e 0x3ee4471860b14d6) (w 0x13ac4ad8f8f12b2 0x444ac8fb911c6 0x97c331404f926a 0x4dc16c801d08d6)))) (q (q (q (w 0x13ac5ea406590e2 0x13c4b640739f1e 0x1400d800312c6 0x8dc7d240038042) (w 0x1d4432886d2800b 0x25ac11e87250d3a 0x2b42027c36d04aa 0x9ec23e82d5184a)) (q (w 0x25b40028cc3079a 0x3e2426f895f009e 0x2040478f8f17aa 0xbcc50e8077146a) (w 0x24d44b3801112b2 0xc1a2862b12c6 0x1fbc2f688991026 0x25b2002c01b0c22))) (q (q (w 0x28a44b58ca91b5e 0x256450e82f3076a 0x258c4b389650022 0x6c2f68899000a) (w 0x1fbc16b40058006 0x2f4471407b8c22 0x444ac8fb904c2 0x36600d85f7126a)) (q (w 0x3965a784350201 0x256c11682c912b9 0x257c48e8d3101ca 0x2b44740815b00a2) (w 0x258c315801b047e 0x14fc0e380df005a 0x1fbc30587cf0cfa 0x1f9405e801b0c22)))))) (q (q (q (q (q (w 0x3a2473e82e911c6 0x36400889591f72 0x24d40028003068a 0x1cc004402d8036) (w 0x25b40168fb30022 0x24d40028003068a 0x3e3a004c01b12c6 0xb9c39482d7169e)) (q (w 0x2d7481f8f5f04f6 0x18443f780090082 0x14001862b0036 0x9fc0508ad08013) (w 0x1ec16c853f050e 0x17fc45486110fde 0x1460398934805b 0x1944ac82e915a1))) (q (q (w 0x1b341a287350022 0x3847d9804c80cb 0x28400c806512d6 0x14429f81c7005a) (w 0x182c3e7834512da 0x17fc45486110fde 0x2594666893512c6 0xd14039802c809b)) (q (w 0xb64b2893512c6 0x1e5c568801d0c7d 0x14fc0e380a10032 0x1844440860b0f9e) (w 0x18fa00cc5ff1152 0x6416882cf058e 0x444ac82e91d12 0x25940268753005a)))) (q (q (q (w 0x22044b18935199a 0x6c00280090c22 0x3e3a001c003068a 0x1600d80811f12) (w 0x1d2001c0210005 0x24d44ac838d1f72 0x4400181590036 0x257c6048cc28013)) (q (w 0x4cc07c84df12c2 0x1dc1798f8f17aa 0x24d44b6896712b2 0x36d42f688611026) (w 0x564315801b0012 0x2d72004c0110006 0x2a00cc62b0112 0x308c0fe80531cda))) (q (q (w 0x200a00ec62b16a6 0x94c4ae811b0232 0x13c4b58239003a 0x3eec50e834f04aa) (w 0x23c008895905e6 0x226408981c70206 0x197400a895b0f9e 0x18ac1c6860b0bda)) (q (w 0x6c4b1893502b2 0xc004801912ce 0xd3c51487148013 0x28d450e82f3017e) (w 0x17fc45485ed1026 0x662758966802b 0x258c6668959002a 0xe344ad887311c6))))) (q (q (q (q (w 0x28482888ad0ffa 0x71c2ff88a90cba 0x17dc516800302b2 0x1d4c49a80090036) (w 0xb3c36b40158022 0x22644b380250d3e 0x13ac4b689650bda 0x71c471895b002a)) (q (w 0x28b449a8873071a 0xc00481590bee 0x39cc6c040038036 0x6c2b8843b02f6) (w 0x25740618fe28013 0x238c29f81130012 0x564700801b1f72 0x1f3c42288e3038e))) (q (q (w 0x25ac4ac8db51f72 0x18b400181210022 0x2600d8965126a 0x5600d8077002d) (w 0x24d4004801d92ce 0x9600d80510013 0x15cc6508fc712c1 0xb600d8fbb12d6)) (q (w 0xb4026c2450e95 0x944b38fbb06da 0x3e3c5ea801112b2 0x2600d89350012) (w 0x9681c80e3207d 0x1162af8045082d 0x1a5c2d9847d02e1 0x2cec47189610ede)))) (q (q (q (w 0xa4c6dd823d01e6 0x259c3598f5902e6 0x6c4ad8f8f002a 0x5600189350012) (w 0x186c5ea836d0099 0xa544b382f300ee 0x256449a801b002a 0x39a400d40158022)) (q (w 0x94173817e809b 0x256c7c7801d0176 0x444ac89350036 0x9600a80030012) (w 0x256449a80770035 0x2bc3b7404f8022 0x2584561842f0b66 0x355c4af84e712ba))) (q (q (w 0x18bc02789670d66 0x131c00a80090cfa 0x2600180250072 0x245ea802d0031) (w 0x24d44ac8015004a 0x372a004c01b0022 0x2d0416d40158092 0x184c23e8f3e8033)) (q (w 0x90430f87030086 0x1ad400a800a804b 0x15b46a5818d0a52 0x178484282c0802b) (w 0x37bc80c8176805b 0xb44b58fb31586 0x207445982e7002a 0x17b40bf811314d6)))))))) (q (q (q (q (q (q (q (w 0x18bc734860b0bee 0x1b3400d895b12da 0x238a016c01712c2 0x13e4ac80499f72) (w 0xb48f080d10446 0x39a408980151fc6 0x247200ac01b12b6 0x257c1fc803b144e)) (q (w 0x22f200ac01d002a 0x3fa016c2f3079e 0x17dc40e817f1bde 0x24d44b58063002e) (w 0x18b40b3860b14d6 0x335a028c96d12b6 0x25847a98141172a 0x564422886100a2))) (q (q (w 0x5400e838d0c16 0xc00d895b1f1e 0x247200ac009126a 0x1dc3c3800500b2) (w 0x207449a801112b2 0x25b4065801b0bee 0x1e1c00b40058012 0x144b0803b123a)) (q (w 0x25b400d85f7103a 0x22646d740058012 0x25b44b380170bda 0x6c4b3800512ca) (w 0xd0c09140058012 0xf3c1e983d113fa 0x54c08c886d0b92 0x40400f81af123a)))) (q (q (q (w 0x138c4b58fb31586 0xe44ae896d01f6 0x94480401792c2 0x25ac0e680cf18c2) (w 0x16e41a5850f085e 0x6c4b0801712be 0x2574263896d0c5e 0x5e273867d0072)) (q (w 0x5c03684e70341 0x542638039000a 0x6c0018009126a 0x1e647ef811e8007) (w 0x32a2002c0df02d2 0x90c00c40098082 0x561768e7d0fbe 0x37200bc07105b5))) (q (q (w 0x1f9400b4019812a 0x9841748e7d15a2 0x1fac6954017957e 0x1d5c09382a10ac6) (w 0x1b5c5f28ce10d52 0xf3458388f31352 0x2874179834f171a 0x22642fb8abf1f76)) (q (w 0x3d200ec01b0bda 0x84001401f893e 0x96347805e8007 0x10602180a700bd) (w 0x1072001c0790005 0x2582021c5c9079e 0x14604c862f00ae 0x4a2029cfbb12cd))))) (q (q (q (q (w 0x3f402f40578936 0x1dac01f80cd0d16 0x38c416280f30716 0xfe5c28717159e) (w 0x18e0018e05012e 0x322c087803d0049 0x267c45080c5025e 0x42a012c0031cb6)) (q (w 0xc00d862708a6 0x19604c85c6807b 0x1c7435c8439007a 0x331c00d876d0ede) (w 0x43c097403d8006 0x1fa033c62700ce 0x171c000803d076a 0x18c663800300ce))) (q (q (w 0x9401ec01b0366 0xc0eb402580c6 0x6cc663806480db 0x94032c02b0036) (w 0xf2012c00300c6 0xc67b856d1cb6 0x18c0018065004a 0x28b47c78190804b)) (q (w 0x42c21d840f10ae 0xc00d8627126a 0x5d44b0403d92ba 0x1960d98cc70b8e) (w 0x22cc55787431341 0x103c42b884f145a 0x3c4478786510876 0x35c0818239048e)))) (q (q (q (w 0x1943138935007a 0x944ae8fe51212 0x18c66380030036 0x3d9476640258366) (w 0x1bc40468d4d0d2e 0x45af876f0e3a 0xc35981e919a6 0x1960158066807b)) (q (w 0x26c4f488130089 0x16544cc4045955e 0x19e0228907132e 0x19c47482591ec9) (w 0x256449a8a0f008a 0x1acc01e895d1fca 0xc00d81b3004a 0x8a012c063198e))) (q (q (w 0xc313802f015a 0x1dbc03782288047 0x420c28f869d09de 0x206458a861d209a) (w 0xc04e8001146a 0x94011802112b2 0x600d8063198e 0xc0008f2d12cd)) (q (w 0x3e3c2af4001804a 0x19e4b3804585e6 0x251c4a18c9b1291 0x331c4ac8bcb00ce) (w 0x4347c284ee80cf 0x1ce00185f10286 0x3f940398f2d00cd 0x94011800112ba)))))) (q (q (q (q (q (w 0x603180030036 0x261c4c181eb1209 0x259c7f28044804b 0x2c541258832808b) (w 0x2abc51c87cd04f6 0x6c17980030136 0x6c012895b12ce 0x1947f2895d126a)) (q (w 0x6c05b81b30006 0x11401240638006 0x316a012c1b312ba 0x6b421a82390cd2) (w 0x116313810715ea 0x28b43de800f120d 0x215c047809b103a 0x114283842905de))) (q (q (w 0x331c484802512b2 0x400d81b300c6 0x1947f2895d126a 0x19ac6c440258006) (w 0x6e462b819f1e76 0xbc022c6270036 0x302c2af40638006 0x25644ad801b0136)) (q (w 0x2bcc2774067926a 0x189c2f8814300b2 0x236203ac003005e 0x316c21c866901ee) (w 0x19c0838d3101a6 0xbc0318cc700ea 0x189c0328fe5004a 0x1a2012c0030036)))) (q (q (q (w 0x27c4b340658552 0x256449a895b0036 0xa3203ac1b300cf 0x19203bc01b05e2) (w 0x106c130881310ea 0x2584480900500ee 0x6c001809b12da 0x2de2032c93512b6)) (q (w 0x744034813d179a 0x257c13085b910ea 0x24041b981d700ee 0x6c04d896d12c2) (w 0x256c80289350006 0x6cc001807500ca 0x96000802512b2 0x3f944ad804d1269))) (q (q (w 0x52a012c1b3004a 0x257a032c96d0076 0x259a034c91d03c6 0x4cc17982f117f6) (w 0x6c55789e91026 0x52401d806880eb 0x4001801b00ea 0x24d4012895912b6)) (q (w 0x1444b340018042 0x1344ad40258036 0x1bc42b4404d9fca 0x44479e84531a2a) (w 0x75c03e895e80a3 0x6cc001890112c2 0x1a649a81b3009a 0x2474241815f192d))))) (q (q (q (q (w 0x25940eb803b12be 0x256c00d80030136 0x8402680690002 0xfa000c079126a) (w 0xe4014403f8006 0xafc1ed404d8006 0x172026c003009a 0x10e202ec741208a)) (q (w 0x34046849314a6 0x1743818e611646 0xc76b806b12d6 0x1dbc0408eb080d3) (w 0x9ec345868f05ae 0x6c034806f00be 0x25aa02fc00300d6 0xc37d870300ba))) (q (q (w 0x28ac051893480bb 0x3b5c02e805f02b2 0x13400d800312ce 0x24437b8f3880bb) (w 0x3cc411a405f8006 0x1a4c34e8a2b15fe 0x174041805f179e 0x27f44098a0913d2)) (q (w 0x206458a8039102e 0x259c179804d04de 0x331c4ac801b0006 0xc7a026c001009a) (w 0x40268aa10a3e 0xfe01f804d8006 0x113c6a381a50215 0x34a446c81031baa)))) (q (q (q (w 0x176001801b0c4e 0x3c8c40b89fd0299 0x8e422e806080bf 0x35c00f81030096) (w 0x7e001862700ba 0x256401f8cc700bd 0x134000801f0036 0xaec0458ed6807f)) (q (w 0x13600184e3169e 0x24144c385951309 0x1654476405d9272 0x236a02fc4eb11de) (w 0x24d4507805f09d6 0x331c7f2895d00ba 0x355c026820f09ce 0xfe000801b007e))) (q (q (w 0x1be202ec0390001 0x17431480010052 0x6a02fc003007e 0x259c02f8cc705ba) (w 0x186001813080bf 0xc02f805d037d 0xe2a02fc03f0002 0xc0048acf1c62)) (q (w 0x1e0c4b54069807e 0x6c480896712c2 0xc7d5806912b2 0x862034c03f0002) (w 0x214720406b941e 0x1d6001843903b2 0x1d435f80ab1549 0x16544b0407b9582))))))) (q (q (q (q (q (q (w 0x1ec49a890112be 0x17c034895d09c6 0xfc0018fab0002 0x1cc0d9403f8002) (w 0x189c07c403f807e 0x36bc2fa8a0c80bf 0x25844b2896d039a 0xc02f890112ce)) (q (w 0xfc4ac89350036 0x1a7c01640698002 0xec4b2896d123a 0x1a44ac801b12ce) (w 0xc000803f00be 0x257c6198960805b 0x24d4017890112ce 0xc02e802d12ba))) (q (q (w 0x259c00e896c805b 0x24d429f8995011e 0xb42fb8a2d12b2 0xfc00d805d1fca) (w 0xdb4035401d8c5e 0x256449a801b2182 0x400e80391fca 0xb672d8c48803b)) (q (w 0x25845be84e901d9 0xb44ae8901037a 0x126c00980a90016 0x4ea02ec0010006) (w 0x22bc4b086552026 0x2f3409982350462 0x204c44c836f079a 0x17b40298fb1143a)))) (q (q (q (w 0x25944b682f30d3e 0x2564480896712c6 0xfc001801b00ba 0x313202ec01d0e6a) (w 0x6e45a740698006 0xc02e80690c52 0x3fca02ec01d0002 0x23c1b783cd15a2)) (q (w 0x28740638abf012a 0x17dc29f8fb11f76 0x24044b1895f12da 0xcc2035c01b05e6) (w 0x512039c51f057e 0x257c4808147027a 0x6c179806b1f76 0xfc4ac8967126a))) (q (q (w 0x2d3a00ec05d003a 0xc000801d00e6 0x258409f865c803b 0x24d4480895f0b2a) (w 0x17400e895d1fca 0x28b4047800e803b 0x24047da88130f76 0x3f942f685f70a7e)) (q (w 0x74663801b0072 0x649a89590002 0x62007c02d0015 0x25ac4b6853f018e) (w 0xfc00d806d12be 0x5a016c01d12b2 0x28b41e481c702d2 0x45406e85f70992))))) (q (q (q (q (w 0x258c4b5896d022e 0xb40eb895f1202 0x331c01f801b0cfa 0xc00e800112b2) (w 0x25842c68838802f 0x24044b5896d00ca 0x3542f6881312be 0x331c01f80170c52)) (q (w 0xc00e800112b2 0x25407380dc8003 0x25b429f865d0bc6 0x25747f2896b1f6a) (w 0x256401f801b0002 0x1e40108935003a 0x126c02b800e8003 0x2007c0030026))) (q (q (w 0xc02240018022 0xac062804a802f 0xc3138e5b1daa 0x2bcc04288d8803b) (w 0x256c0828be28057 0x25ac56189671f1e 0x9ac7cd843b12c2 0x35c03a8d470472)) (q (w 0x6c00f81031842 0x25740018627126a 0xbcc3d1402d803a 0x25844b68ac312ce) (w 0x6c0168959123a 0x34c21c401d803a 0x189c015801b1a62 0x1fcc4b3403f8006)))) (q (q (q (w 0x55410a8ef311c2 0x3e6c11d8e550ca2 0x2c21c84571a8e 0x14b410084a1092a) (w 0x7402f8b7300b2 0xac01f80c1005a 0xc00d8627002e 0x1aec497400b8002)) (q (w 0x167c7188ebb01e6 0x10aa00bc0010006 0x1774064401d8006 0x24d47dc89588057) (w 0x19c7278a2b11c6 0xb6005801b0006 0xdb4105887d17ed 0x11600181930e32))) (q (q (w 0x6c022807702fd 0x1047b98766808b 0xac11383890472 0x1104022891d00b2) (w 0x256c4b1896d1f1e 0x167c49a895912c2 0xb4034801d12ba 0x4001801b002e)) (q (w 0x23444b1402b8016 0x25844b58ac312ce 0x6c033800f12b2 0x400a016c02b0016) (w 0x3e3c0e4886915b6 0x2584561895b12c6 0x2c00d801d12ba 0x3f6c471400b8056)))))) (q (q (q (q (q (w 0x25ac0d7887509d6 0x257449a895912c2 0x6c016800b001e 0x5c139800b8056) (w 0x3c0128958801f 0xc00f8164801f 0xe342cb82c8804b 0x256c7c78ac30ac6)) (q (w 0x25744b0895f12c6 0x5c012801b007a 0x1bc7c28b4e804b 0x1dba015c003123a) (w 0x15941da82bb0f82 0x1acc01581970b76 0x134561895f12c2 0x25640128055002e))) (q (q (w 0x24d4007800b0036 0x37ea005c00b04e6 0x2e7c0ac9003025a 0x24747ed83cf108e) (w 0xec4b188e317aa 0xc00d895912da 0x5c000896900c6 0x3e00e895d0016)) (q (w 0x88c79584f91c9d 0x57c1e78b9f11c6 0x257c4b6803b123a 0x18c007801712b2) (w 0x2c00080030036 0x5e00f8022801f 0x75200fc0031e59 0x256a011c5d30006)))) (q (q (q (w 0x25ac4b18967107a 0x7c0d880231de6 0x2744ae801712b2 0x4e4001801b1942) (w 0x5e007800b0002 0x9ec7ce82331f49 0xf3c55587ed0476 0x259c7c7891d05e6)) (q (w 0x17c4ac896d0076 0xc00d8627007e 0x5e00b800f0016 0x400a00fc523190d) (w 0x25a44718fdb108e 0x6c4b18f8f12b6 0x7c55040238002 0x256400e895d0046))) (q (q (w 0x5e0058003002e 0xec4ad81e31239 0x2c00b801b12be 0x11c019401d92b2) (w 0xaec11f807108ce 0x259c16c87a70fca 0x1ec43f782310f26 0xf2c1e3837504aa)) (q (w 0x287c45187cd076a 0x3f6c8a28b9f01de 0x32844718bd505e2 0x25ac33e80010272) (w 0x24740af801b12c6 0xbc4013401f8076 0x744af801f028e 0x3c00b802f12b2))))) (q (q (q (q (w 0x24d400580030036 0xc084400b8042 0x5e45c896c801f 0x25944b3800f05e6) (w 0xc6f8400f8036 0x2564007801d8092 0x3764115400f8036 0xdc058814f0062)) (q (w 0x3405a8d5f08a2 0x3c44ad801301b6 0x1be402d817d0122 0x2474021896d15ae) (w 0x25844ac80010036 0x2c31481b912ca 0x380a006c9670006 0x3400b806f0bbe))) (q (q (w 0x25944ac896705e6 0x36001801b0016 0xc37c84551905 0x256c043838c8027) (w 0x34009896d169e 0x3c31489630372 0x6c4ac81d712ba 0x2ca006c00b0006)) (q (w 0x1be404880070052 0x28d2007c00315ae 0x2bb41b686510642 0x24bc738869d0386) (w 0x1c5c3a482390126 0xbcc00180010012 0xbcc00b801b12ce 0x2c4b2895912ce)))) (q (q (q (w 0x6c4ac801d0036 0x19542f680a48013 0x25b42dc869f1c52 0xc4b3800f05e6) (w 0x258c00d895f0e6a 0x1c03080b2801f 0x79c0018ad70122 0x25940048629001e)) (q (w 0x2c006895912c2 0x3f1c00d4007926a 0x1c4b5896112b2 0xc13b400992ce) (w 0x36003896b12c2 0x2474037813500a1 0xe47c7895b21e6 0xc000801b0a4e))) (q (q (w 0x9744af800b12ca 0x1c4b0896b001a 0x5413040098012 0x47408d8def0032) (w 0x17dc0cc88130fde 0x75c4ae85ed0c22 0x25844b2896b12da 0x2c001801b12b2)) (q (w 0x9cc004862f000e 0x2e400240098012 0x256c0e3853f0906 0x1630888431f1e) (w 0xde47598583234d 0x12ac1ba837102a2 0x6fc01a805312ce 0xc2aa8bcf000a))))))))) (q (q (q (w 0x257c4b589650c52 0x6c2f6889912c6 0x25ac6da87cf04ba 0x24005895912c2) (w 0x34139800d000e 0x6a001c021126a 0xc0008ca1009e 0xec7354005926a)) (q (w 0x6c11191e100fe 0x13c00280030002 0x502000c01b12b2 0x2c1aa8ae109d2) (w 0x13c00080050006 0x1e401089350036 0x22 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h27 h55 h59 h61 h91 h95 h104 h108 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R u1 Z9 1),(R u1 Z9 1)⟩,Z796,(R u127 (R u95 Z1589 95) 127),(R u63 Z2392 63)⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,Z1032,Z1860,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z460,(R (R Z3923 u27 27) u91 91),Z460,Z460⟩,Z1205,(R u104 Z2061 104),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z653,Z4064,Z653,Z653⟩,Z1436,Z2233,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,Z820,(R u95 Z1634 95),Z2499⟩,⟨⟨Z329,Z3831,Z329,Z329⟩,(R Z1072 u81 81),Z1898,Z2756⟩,⟨⟨Z539,Z3946,Z539,Z539⟩,Z1230,Z2094,Z3001⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),Z3339⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3683,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z938 u17 17) u27 27),Z1763,Z2623⟩,⟨⟨(R Z377 u40 40),Z3874,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z2794⟩,⟨⟨Z590,Z3972,Z590,Z590⟩,(R (R Z1285 u81 81) u91 91),(R u34 Z2128 34),(R Z3094 u59 59)⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1507,Z2341,Z3452⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z984 18),(R Z1794 u97 97),(R Z2671 u50 50)⟩,⟨⟨(R u1 Z420 1),Z3900,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1169 95),(R u104 Z2042 104),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z628,(R (R Z4041 u27 27) u91 91),Z628,Z628⟩,(R u82 Z1323 82),(R Z2193 u59 59),Z3220⟩,⟨⟨Z779,Z4167,Z779,Z779⟩,Z1534,Z2367,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,Z807,(R u95 (R Z1600 u91 91) 95),(R u63 Z2399 63)⟩,⟨⟨Z308,Z3801,Z308,Z308⟩,Z1043,Z1872,Z2732⟩,⟨⟨Z497,Z3929,Z497,Z497⟩,Z1212,Z2065,Z2971⟩,⟨⟨Z660,Z4073,Z660,Z660⟩,Z1440,Z2240,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,(R u95 Z1640 95),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z333,Z3837,Z333,Z333⟩,(R u18 Z1081 18),(R Z1903 u97 97),Z2767⟩,⟨⟨Z547,Z3955,Z547,Z547⟩,Z1234,Z2103,Z3010⟩,⟨⟨Z705,Z4119,Z705,Z705⟩,(R u95 Z1476 95),(R (R Z2323 u111 111) u125 125),Z3380⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3697,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,(R Z1769 u33 33),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u104 Z386 104),Z3878,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1126,Z1971,(R Z2804 u114 114)⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,(R u18 Z1293 18),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z749 u31 31),Z4140,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1513,Z2345,Z3462⟩⟩,⟨⟨⟨Z244,Z3758,Z244,Z244⟩,(R u82 Z999 82),(R u34 Z1801 34),Z2680⟩,⟨⟨(R u1 Z426 1),Z3906,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1184,(R u104 Z2046 104),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z633,(R (R Z4047 u27 27) u91 91),Z633,Z633⟩,(R u82 Z1332 82),(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z783,Z1539,Z2371,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,Z1623,(R Z2456 u40 40)⟩,⟨⟨Z315,Z3810,Z315,Z315⟩,Z1052,Z1880,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z510 u66 66),Z3935,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1218,Z2077,(R Z2989 u50 50)⟩,⟨⟨Z667,Z4077,Z667,Z667⟩,(R Z1445 u91 91),Z2276,Z3321⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2597⟩,⟨⟨Z342,Z3854,Z342,Z342⟩,(R u18 Z1089 18),(R u34 Z1912 34),(R Z2779 u50 50)⟩,⟨⟨(R Z561 u91 91),Z3959,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1245,(R Z2112 u97 97),(R Z3016 u114 114)⟩,⟨⟨Z716,Z4124,Z716,Z716⟩,(R u95 Z1487 95),(R (R Z2328 u111 111) u125 125),Z3395⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3718,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z969 u81 81) u91 91),Z1779,Z2647⟩,⟨⟨(R u104 Z395 104),Z3882,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1135,(R Z1984 u55 55),(R (R Z2880 u40 40) u55 55)⟩,⟨⟨(R Z614 u108 108),Z4025,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u18 Z1302 18),(R u98 Z2163 98),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u95 Z753 95),Z4157,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1519,Z2357,Z3467⟩⟩,⟨⟨⟨Z281,Z3762,Z281,Z281⟩,(R u82 Z1009 82),(R u104 (R u98 Z1826 98) 104),Z2691⟩,⟨⟨(R u65 Z440 65),Z3912,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u104 Z2053 104),Z2946⟩,⟨⟨Z639,Z4053,Z639,Z639⟩,Z1407,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3229 u128 128)⟩,⟨Z787,Z1545,Z2377,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,Z816,(R Z1630 u31 31),(R Z2461 u40 40)⟩,⟨⟨Z319,Z3826,Z319,Z319⟩,Z1059,Z1888,(R Z2751 u125 125)⟩,⟨⟨Z519,Z3939,Z519,Z519⟩,Z1226,(R Z2088 u33 33),Z2994⟩,⟨⟨Z679,Z4105,Z679,Z679⟩,Z1455,Z2294,Z3327⟩⟩,⟨⟨⟨Z184,Z3668,Z184,Z184⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z350,Z3861,Z350,Z350⟩,(R u82 Z1108 82),(R u98 Z1937 98),Z2787⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1268,Z2117,Z3087⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1502,Z2332,Z3424⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3726,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z973 18),Z1789,Z2656⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R (R Z2884 u40 40) u55 55)⟩,⟨⟨Z618,(R (R Z4035 u27 27) u91 91),Z618,Z618⟩,Z1311,Z2174,(R Z3198 u61 61)⟩,⟨⟨(R u95 Z767 95),Z4161,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1529,Z2362,Z3493⟩⟩,⟨⟨⟨Z289,Z3773,Z289,Z289⟩,Z1021,(R u104 (R u98 Z1838 98) 104),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z447 65),Z3916,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,(R u104 Z2057 104),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z648,Z4059,Z648,Z648⟩,(R Z1415 u27 27),Z2228,(R u63 Z3266 63)⟩,⟨Z792,Z1549,Z2381,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3586,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z797,(R u127 (R u95 Z1594 95) 127),(R u63 Z2394 63)⟩,⟨⟨Z302,Z3794,Z302,Z302⟩,Z1037,Z1866,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z462,Z3924,Z462,Z462⟩,Z1208,(R u104 Z2062 104),Z2965⟩,⟨⟨Z654,Z4067,Z654,Z654⟩,Z1437,Z2235,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,(R u95 Z1635 95),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z330,Z3832,Z330,Z330⟩,(R Z1074 u81 81),(R Z1899 u97 97),Z2757⟩,⟨⟨Z542,Z3949,Z542,Z542⟩,Z1231,Z2096,Z3003⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,(R (R Z1473 u31 31) u61 61),Z2307,Z3341⟩⟩,⟨⟨⟨Z194,Z3684,Z194,Z194⟩,(R (R Z941 u17 17) u27 27),Z1764,Z2630⟩,⟨⟨(R Z378 u40 40),Z3875,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u82 Z1119 82),(R u98 Z1949 98),Z2799⟩,⟨⟨Z593,Z3975,Z593,Z593⟩,(R (R Z1287 u81 81) u91 91),(R u34 Z2131 34),(R Z3096 u59 59)⟩,⟨⟨Z735,Z4137,Z735,Z735⟩,Z1509,Z2342,Z3456⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3741,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z985 18),(R Z1795 u97 97),(R Z2673 u50 50)⟩,⟨⟨(R u1 Z421 1),(R (R Z3901 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1172 95),(R u104 Z2043 104),Z2912⟩,⟨⟨Z630,(R (R Z4044 u27 27) u91 91),Z630,Z630⟩,(R u82 Z1325 82),(R Z2195 u59 59),Z3221⟩,⟨Z780,Z1535,Z2368,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3596,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z808,Z1606,(R u63 Z2401 63)⟩,⟨⟨Z309,Z3803,Z309,Z309⟩,(R Z1044 u17 17),(R Z1874 u33 33),Z2733⟩,⟨⟨Z498,Z3930,Z498,Z498⟩,Z1213,Z2070,Z2977⟩,⟨⟨Z663,Z4074,Z663,Z663⟩,(R Z1441 u91 91),Z2241,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,Z827,Z1644,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z335,Z3840,Z335,Z335⟩,(R u18 Z1082 18),Z1905,Z2768⟩,⟨⟨Z551,Z3956,Z551,Z551⟩,Z1235,Z2106,(R Z3012 u114 114)⟩,⟨⟨Z707,Z4120,Z707,Z707⟩,Z1479,(R Z2324 u111 111),Z3384⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3703,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z964 u81 81) u91 91),(R Z1770 u33 33),(R Z2644 u123 123)⟩,⟨⟨(R u104 Z389 104),Z3879,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1129,(R (R Z1979 u40 40) u55 55),(R Z2805 u114 114)⟩,⟨⟨Z605,Z3980,Z605,Z605⟩,(R u18 Z1296 18),(R u98 Z2152 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z750 u31 31),Z4153,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1514,Z2349,Z3463⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,(R u82 Z1000 82),(R u34 Z1802 34),Z2681⟩,⟨⟨Z429,Z3907,Z429,Z429⟩,Z1185,(R u104 Z2047 104),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z634,(R (R Z4048 u27 27) u91 91),Z634,Z634⟩,Z1337,(R (R Z2218 u108 108) u111 111),(R (R Z3225 u125 125) u128 128)⟩,⟨Z784,Z1540,Z2374,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,Z813,(R Z1627 u31 31),Z2458⟩,⟨⟨Z316,Z3813,Z316,Z316⟩,Z1053,Z1881,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,Z1222,Z2080,(R Z2990 u50 50)⟩,⟨⟨Z668,Z4078,Z668,Z668⟩,Z1447,Z2281,Z3323⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3661,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z906 82),(R u98 Z1735 98),Z2598⟩,⟨⟨Z344,Z3858,Z344,Z344⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z2781⟩,⟨⟨(R Z562 u91 91),Z3960,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1254,(R Z2114 u97 97),(R Z3017 u114 114)⟩,⟨⟨Z717,Z4127,Z717,Z717⟩,(R Z1498 u125 125),Z2329,Z3397⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3719,(R u1 Z213 1),(R u1 Z213 1)⟩,Z970,Z1780,Z2652⟩,⟨⟨(R u104 Z398 104),Z3883,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1141,(R u104 Z1985 104),(R Z2881 u55 55)⟩,⟨⟨(R Z615 u108 108),Z4030,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u18 Z1303 18),(R Z2166 u108 108),Z3177⟩,⟨⟨Z755,Z4158,Z755,Z755⟩,Z1520,Z2358,Z3488⟩⟩,⟨⟨⟨Z282,Z3763,Z282,Z282⟩,(R u82 Z1010 82),(R u98 Z1828 98),Z2692⟩,⟨⟨(R u65 Z441 65),Z3913,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,(R u104 Z2054 104),Z2947⟩,⟨⟨Z643,Z4054,Z643,Z643⟩,Z1411,(R (R Z2222 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨Z788,Z1546,Z2378,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,(R Z1631 u31 31),(R u104 Z2476 104)⟩,⟨⟨Z320,Z3827,Z320,Z320⟩,Z1065,Z1892,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z525,Z3940,Z525,Z525⟩,Z1227,(R Z2089 u33 33),Z2995⟩,⟨⟨Z680,Z4108,Z680,Z680⟩,Z1464,(R Z2297 u61 61),Z3328⟩⟩,⟨⟨⟨Z185,Z3670,Z185,Z185⟩,Z917,Z1746,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z351,Z3866,Z351,Z351⟩,(R u82 Z1109 82),(R u104 (R u98 Z1942 98) 104),Z2788⟩,⟨⟨Z574,Z3969,Z574,Z574⟩,Z1271,(R u34 Z2119 34),Z3091⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1503,Z2333,Z3432⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z981 18),Z1790,Z2664⟩,⟨⟨(R u1 Z411 1),Z3895,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1155 u31 31) u55 55),(R u104 Z2039 104),(R u104 Z2897 104)⟩,⟨⟨Z620,(R (R Z4038 u27 27) u91 91),Z620,Z620⟩,(R u82 Z1316 82),Z2179,(R Z3199 u61 61)⟩,⟨⟨(R Z772 u111 111),Z4162,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1530,Z2363,Z3495⟩⟩,⟨⟨⟨Z293,Z3774,Z293,Z293⟩,Z1023,(R u98 Z1841 98),(R Z2699 u114 114)⟩,⟨⟨(R u65 Z449 65),Z3917,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,(R u104 Z2058 104),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z650,Z4060,Z650,Z650⟩,(R Z1418 u27 27),Z2229,(R u63 Z3267 63)⟩,⟨Z793,Z1550,(R u63 Z2385 63),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,Z804,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63)⟩,⟨⟨Z305,Z3799,Z305,Z305⟩,Z1038,Z1867,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z469,Z3925,Z469,Z469⟩,Z1210,(R u104 Z2063 104),Z2966⟩,⟨⟨Z657,Z4069,Z657,Z657⟩,Z1438,Z2236,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,(R u95 Z1637 95),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z331,Z3833,Z331,Z331⟩,Z1076,(R Z1900 u97 97),Z2761⟩,⟨⟨Z543,Z3951,Z543,Z543⟩,Z1232,Z2100,Z3004⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,(R u95 Z1474 95),Z2309,Z3352⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,(R u1 Z199 1),(R u1 Z199 1)⟩,Z950,Z1765,Z2636⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,(R u82 Z1120 82),(R u98 Z1950 98),(R Z2800 u114 114)⟩,⟨⟨Z594,Z3976,Z594,Z594⟩,Z1288,(R u34 Z2134 34),Z3112⟩,⟨⟨(R Z747 u31 31),Z4138,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1510,Z2343,Z3458⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3745,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R Z1796 u97 97),Z2678⟩,⟨⟨(R u1 Z423 1),Z3902,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1178 u119 119),(R u104 Z2044 104),Z2922⟩,⟨⟨Z631,(R (R Z4045 u27 27) u91 91),Z631,Z631⟩,(R u82 Z1328 82),(R Z2196 u59 59),Z3222⟩,⟨Z781,Z1536,Z2369,Z3517⟩⟩⟩,⟨⟨⟨⟨Z88,Z3603,Z88,Z88⟩,Z810,Z1617,(R u63 Z2402 63)⟩,⟨⟨Z310,Z3806,Z310,Z310⟩,(R Z1046 u17 17),(R Z1875 u33 33),Z2736⟩,⟨⟨(R Z507 u66 66),Z3931,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1215,Z2074,Z2978⟩,⟨⟨Z664,Z4075,Z664,Z664⟩,(R Z1442 u91 91),Z2242,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z890 18),(R Z1658 u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z336,Z3848,Z336,Z336⟩,(R u18 Z1083 18),(R u34 Z1910 34),(R Z2776 u50 50)⟩,⟨⟨Z556,Z3957,Z556,Z556⟩,Z1241,Z2109,(R Z3013 u114 114)⟩,⟨⟨Z714,Z4122,Z714,Z714⟩,(R u95 Z1484 95),(R (R Z2325 u111 111) u125 125),Z3385⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3706,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z965 u81 81) u91 91),Z1777,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,Z1130,(R (R Z1982 u40 40) u55 55),Z2859⟩,⟨⟨Z612,(R (R Z4017 u27 27) u91 91),Z612,Z612⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z751,Z4154,Z751,Z751⟩,Z1515,Z2354,Z3464⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3760,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1007 82),(R u34 Z1813 34),Z2682⟩,⟨⟨(R u65 Z434 65),Z3908,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u104 Z2051 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z637,(R (R Z4049 u27 27) u91 91),Z637,Z637⟩,Z1394,(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z785,Z1541,Z2375,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,(R Z1628 u31 31),(R Z2459 u40 40)⟩,⟨⟨Z317,Z3817,Z317,Z317⟩,Z1057,Z1886,(R Z2749 u119 119)⟩,⟨⟨Z513,Z3937,Z513,Z513⟩,Z1223,Z2083,(R Z2991 u50 50)⟩,⟨⟨Z670,Z4103,Z670,Z670⟩,Z1452,Z2283,Z3324⟩⟩,⟨⟨⟨Z172,Z3663,Z172,Z172⟩,(R u82 Z907 82),(R u98 Z1736 98),Z2604⟩,⟨⟨Z345,Z3859,Z345,Z345⟩,(R u82 Z1103 82),(R u104 (R u98 Z1932 98) 104),Z2782⟩,⟨⟨(R Z563 u91 91),(R (R Z3964 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R Z1256 u17 17) u27 27),(R Z2115 u97 97),Z3071⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,Z1500,Z2330,Z3399⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3722,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z971 18),Z1781,Z2653⟩,⟨⟨(R u104 Z399 104),Z3884,(R u104 Z399 104),(R u104 Z399 104)⟩,(R (R Z1151 u31 31) u55 55),(R u104 Z1991 104),(R (R Z2882 u40 40) u55 55)⟩,⟨⟨(R Z616 u108 108),Z4032,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u18 Z1305 18),Z2170,Z3195⟩,⟨⟨(R u95 Z756 95),Z4159,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1525,Z2359,Z3489⟩⟩,⟨⟨⟨Z287,Z3764,Z287,Z287⟩,(R u82 Z1011 82),(R u98 Z1829 98),Z2693⟩,⟨⟨(R u65 Z443 65),Z3914,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,(R u104 Z2055 104),Z2948⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1412,Z2224,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z789,Z1547,Z2379,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,Z1632,(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨Z323,Z3829,Z323,Z323⟩,Z1069,Z1893,Z2753⟩,⟨⟨Z530,(R (R Z3944 u27 27) u91 91),Z530,Z530⟩,Z1228,Z2091,Z2997⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),Z3335⟩⟩,⟨⟨⟨Z187,Z3680,Z187,Z187⟩,Z924,Z1751,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,(R u82 Z1113 82),(R u104 (R u98 Z1943 98) 104),Z2789⟩,⟨⟨Z575,Z3970,Z575,Z575⟩,Z1280,(R u34 Z2122 34),(R Z3092 u59 59)⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1504,Z2337,Z3439⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3735,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z982 18),Z1791,Z2665⟩,⟨⟨(R u1 Z415 1),Z3896,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u95 Z1157 95),(R u104 Z2040 104),(R u104 Z2901 104)⟩,⟨⟨Z621,(R (R Z4039 u27 27) u91 91),Z621,Z621⟩,(R u82 Z1319 82),(R Z2191 u59 59),(R Z3200 u61 61)⟩,⟨⟨Z777,Z4163,Z777,Z777⟩,Z1532,Z2364,Z3496⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3784,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1025,Z1852,Z2700⟩,⟨⟨(R u65 Z450 65),Z3918,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1200,(R u104 Z2059 104),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z651,Z4061,Z651,Z651⟩,Z1432,Z2230,(R u63 Z3268 63)⟩,⟨Z794,(R u127 (R u95 Z1583 95) 127),(R u63 Z2388 63),Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R u127 (R u95 Z1599 95) 127),(R u63 Z2398 63)⟩,⟨⟨Z307,Z3800,Z307,Z307⟩,Z1039,Z1868,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z486,Z3928,Z486,Z486⟩,Z1211,Z2064,Z2969⟩,⟨⟨Z659,Z4070,Z659,Z659⟩,Z1439,Z2239,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,(R u95 Z1638 95),Z2525⟩,⟨⟨Z332,Z3835,Z332,Z332⟩,(R u18 Z1077 18),(R Z1901 u97 97),Z2762⟩,⟨⟨Z545,Z3952,Z545,Z545⟩,Z1233,Z2102,Z3007⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,(R u95 Z1475 95),Z2320,Z3357⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,Z953,(R Z1768 u33 33),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u104 Z383 104),Z3877,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u82 Z1121 82),Z1958,(R Z2802 u114 114)⟩,⟨⟨Z597,Z3977,Z597,Z597⟩,(R u18 Z1290 18),(R u98 Z2148 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z748 u31 31),Z4139,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1512,Z2344,Z3460⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),Z1799,Z2679⟩,⟨⟨(R u1 Z424 1),Z3903,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,(R u104 Z2045 104),Z2932⟩,⟨⟨Z632,(R (R Z4046 u27 27) u91 91),Z632,Z632⟩,(R u82 Z1329 82),Z2211,Z3223⟩,⟨Z782,Z1538,Z2370,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3604,(R u1 Z89 1),(R u1 Z89 1)⟩,Z811,Z1620,Z2435⟩,⟨⟨Z314,Z3808,Z314,Z314⟩,(R Z1048 u17 17),(R Z1877 u33 33),Z2745⟩,⟨⟨(R Z509 u66 66),Z3934,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1217,Z2076,Z2981⟩,⟨⟨Z665,Z4076,Z665,Z665⟩,(R Z1443 u91 91),Z2247,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z894 18),(R u34 Z1719 34),Z2594⟩,⟨⟨Z341,Z3849,Z341,Z341⟩,(R u18 Z1087 18),(R u34 Z1911 34),(R Z2778 u50 50)⟩,⟨⟨(R Z559 u91 91),Z3958,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1242,(R Z2111 u97 97),(R Z3015 u114 114)⟩,⟨⟨Z715,Z4123,Z715,Z715⟩,(R u95 Z1485 95),(R (R Z2326 u111 111) u125 125),Z3392⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3716,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z967 u81 81) u91 91),Z1778,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u104 Z394 104),Z3881,(R u104 Z394 104),(R u104 Z394 104)⟩,Z1132,(R (R Z1983 u40 40) u55 55),Z2872⟩,⟨⟨(R Z613 u108 108),Z4019,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u18 Z1299 18),(R u98 Z2161 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z752,Z4156,Z752,Z752⟩,Z1516,Z2356,Z3465⟩⟩,⟨⟨⟨Z275,Z3761,Z275,Z275⟩,(R u82 Z1008 82),(R u34 Z1814 34),Z2690⟩,⟨⟨(R u65 Z437 65),Z3909,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1189,(R u104 Z2052 104),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z638,Z4050,Z638,Z638⟩,Z1406,(R (R Z2220 u108 108) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z786,Z1542,Z2376,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,Z815,(R Z1629 u31 31),(R Z2460 u40 40)⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,Z1058,Z1887,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z517,Z3938,Z517,Z517⟩,Z1225,(R Z2086 u33 33),Z2992⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,Z1453,Z2285,Z3325⟩⟩,⟨⟨⟨Z176,Z3665,Z176,Z176⟩,(R u82 Z910 82),(R u98 Z1739 98),Z2610⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,(R u82 Z1107 82),(R u98 Z1936 98),Z2783⟩,⟨⟨(R Z564 u91 91),Z3965,(R Z564 u91 91),(R Z564 u91 91)⟩,(R (R Z1259 u17 17) u27 27),(R Z2116 u97 97),Z3085⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1501,Z2331,Z3405⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3724,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z972 18),Z1782,Z2655⟩,⟨⟨Z400,Z3885,Z400,Z400⟩,(R (R Z1153 u31 31) u55 55),Z1997,(R (R Z2883 u40 40) u55 55)⟩,⟨⟨(R Z617 u108 108),(R (R Z4034 u27 27) u91 91),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1306 18),Z2172,Z3197⟩,⟨⟨(R u95 Z762 95),Z4160,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1526,Z2361,Z3491⟩⟩,⟨⟨⟨Z288,Z3765,Z288,Z288⟩,(R u82 Z1012 82),(R u104 (R u98 Z1837 98) 104),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z446 65),Z3915,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,(R u104 Z2056 104),Z2958⟩,⟨⟨Z646,Z4056,Z646,Z646⟩,Z1413,Z2226,(R u63 Z3265 63)⟩,⟨Z791,Z1548,Z2380,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,Z819,(R u95 Z1633 95),Z2488⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,(R Z1070 u81 81),Z1894,Z2755⟩,⟨⟨(R Z536 u27 27),Z3945,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1229,Z2093,Z2998⟩,⟨⟨Z695,Z4110,Z695,Z695⟩,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),Z3337⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3682,(R Z190 u66 66),(R Z190 u66 66)⟩,Z936,Z1752,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z374,Z3873,Z374,Z374⟩,(R u82 Z1114 82),(R u104 (R u98 Z1944 98) 104),Z2793⟩,⟨⟨Z588,Z3971,Z588,Z588⟩,(R (R Z1282 u81 81) u91 91),(R u34 Z2125 34),(R Z3093 u59 59)⟩,⟨⟨Z723,Z4135,Z723,Z723⟩,Z1506,Z2339,Z3445⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),Z1792,(R Z2670 u50 50)⟩,⟨⟨(R u1 Z417 1),Z3897,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1166 95),(R u104 Z2041 104),(R u104 Z2904 104)⟩,⟨⟨Z622,(R (R Z4040 u27 27) u91 91),Z622,Z622⟩,(R u82 Z1322 82),Z2192,(R Z3201 u61 61)⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,Z1533,Z2365,Z3498⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3787,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1027,Z1854,Z2710⟩,⟨⟨(R u65 Z452 65),Z3919,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1202,(R u104 Z2060 104),(R Z2963 u125 125)⟩,⟨⟨Z652,Z4063,Z652,Z652⟩,Z1433,Z2231,(R u63 Z3269 63)⟩,⟨Z795,(R u127 (R u95 Z1588 95) 127),(R u63 Z2390 63),Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
