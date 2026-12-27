import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 91882494582086001678942224) (lf 3468384250458863616022) (lf 3187075)) (node (lf 113811198713999) (lf 106115288719541) (lf 123709890863261) (lf 1597470)) (node (lf 14563877015) (lf 1646787) (lf 68727060930667) (lf 12214829110)) (node (lf 6715398561535624495238) (lf 4058707078566841466894) (lf 136904835801273) (lf 15033213024))) (node (node (lf 10134610055) (lf 132504104607889) (lf 66526963769431) (lf 131951059927056)) (node (lf 14027202705) (lf 9150449853405299277976) (lf 15101305049) (lf 12886237248)) (node (lf 279240221072211982) (lf 118210990497927) (lf 7449731119) (lf 113262583201856)) (node (lf 15637881001) (lf 62127843434513) (lf 974911) (lf 16643981413))) (node (node (lf 11476770955) (lf 16443187381) (lf 119311441666201) (lf 15369175064)) (node (lf 117108257235091) (lf 105565801250972) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 123158188490904) (lf 13490512009) (lf 65428660183091) (lf 15033983072)) (node (lf 15906218155) (lf 132506252353737) (lf 3187075) (lf 16643981426))) (node (node (lf 112711552868493) (lf 828762948696850582) (lf 1810635) (lf 117658213859356)) (node (lf 118207768879251) (lf 576496490592567344) (lf 132506789404873) (lf 11677876270)) (node (lf 1482925) (lf 927853687049044106) (lf 7986896999) (lf 13825253454)) (node (lf 96218744414351) (lf 14564368595) (lf 3195205) (lf 96218744414351)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 119311441748167) (lf 9663922192)) (node (lf 927820697673220230) (lf 106115288719513) (lf 6510338079) (lf 827422)) (node (lf 1269787) (lf 1745097) (lf 132507057627309) (lf 13825065018)) (node (lf 3825541159) (lf 114912858267791) (lf 1121530463204868280) (lf 131956428636256))) (node (node (lf 13355901063) (lf 1466419) (lf 53332287332377) (lf 85772107743256)) (node (lf 5570453523) (lf 279255615845777434) (lf 63229100089443) (lf 13825761358)) (node (lf 10537345169) (lf 127008023044231) (lf 4722875450107926216752) (lf 15369502784)) (node (lf 58827026571307) (lf 123709085573325) (lf 576525630872207422) (lf 15435907174))) (node (node (lf 13624270987) (lf 1499191) (lf 136903762026649) (lf 10201481240)) (node (lf 954862087519248530) (lf 4362592303) (lf 1044962122311188646) (lf 11677417518)) (node (lf 352291) (lf 15638143177) (lf 2007157) (lf 868419)) (node (lf 12684992653) (lf 8265082710607389065360) (lf 3178773) (lf 12684992653))) (node (node (lf 17043571204103) (lf 35737953558581) (lf 1663131) (lf 10469851164)) (node (lf 118209782145171) (lf 12953526449) (lf 136905372803273) (lf 105565330604086)) (node (lf 1368103) (lf 14027432139) (lf 7986798647) (lf 131955220676686)) (node (lf 96768768655502) (lf 14832836821) (lf 3162443) (lf 96768768655502)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 118761685926086) (lf 9664151568)) (node (lf 9731956873) (lf 136901614297241) (lf 1843297) (lf 16107044894)) (node (lf 10537361555) (lf 1876181) (lf 7584211047) (lf 15435874362)) (node (lf 7046897705) (lf 114363102478478) (lf 576529479565541436) (lf 15435874405))) (node (node (lf 92919001391241) (lf 98968060313746) (lf 103972048106303450790821912) (lf 100065759117336)) (node (lf 12013723795) (lf 68723570860077) (lf 1908965) (lf 15436374118)) (node (lf 15100780689) (lf 1646665) (lf 132507057856689) (lf 12885835840)) (node (lf 96218878664843) (lf 132505178595529) (lf 8658067521) (lf 15436054630))) (node (node (lf 7453250302387237781643) (lf 4353710855362368126998) (lf 136903761928345) (lf 10940022812)) (node (lf 30238650343447) (lf 4228341791) (lf 1908841) (lf 113261375242286)) (node (lf 1859747) (lf 1663051) (lf 68727597867093) (lf 933955)) (node (lf 61026049777679) (lf 12470386349580669698066) (lf 3227941) (lf 61026049777679))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 68725987057741) (lf 10469998620)) (node (lf 963870386017198226) (lf 614467) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 96218610196615) (lf 14832771277) (lf 66528440393785) (lf 123159664394326)) (node (lf 35737416622121) (lf 14832803989) (lf 3277145) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 118211594469526) (lf 117657408552976)) (node (lf 14026940559) (lf 136902151184537) (lf 576514084926357584) (lf 11678277678)) (node (lf 10537361549) (lf 118211393167559) (lf 7449960527) (lf 16643981370)) (node (lf 15637749927) (lf 53331750412365) (lf 1056863) (lf 16107044965))) (node (node (lf 1138699) (lf 12685058227) (lf 123709622509769) (lf 13087473688)) (node (lf 14161436819) (lf 68723839311901) (lf 65427989127267) (lf 16107462768)) (node (lf 15101075609) (lf 7047159881) (lf 132506990739632) (lf 13826023502)) (node (lf 3288703019) (lf 132505178595473) (lf 8657969249) (lf 1015914))) (node (node (lf 112710479093899) (lf 101717107859607) (lf 9150593986187708924056) (lf 105563585773596)) (node (lf 30238650327047) (lf 1581121) (lf 66527500755017) (lf 15369355310)) (node (lf 1482915) (lf 13893214411) (lf 8121147507) (lf 1015875)) (node (lf 4058562945234340462606) (lf 14430134419) (lf 3244331) (lf 4058562945234340462606))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 15101304989) (lf 12214255646)) (node (lf 48932092846103) (lf 1663171) (lf 495455339820105770) (lf 12214681654)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 4722911483303528562776) (lf 131955757547606)) (node (lf 35737416605713) (lf 52232775721031) (lf 3285391) (lf 35737416605713))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 4353827965996922093590) (lf 3219847)) (node (lf 113811198697611) (lf 101717107974297) (lf 1008927826794610844) (lf 13825064990)) (node (lf 12416393353) (lf 1679555) (lf 62129722712141) (lf 12885426234)) (node (lf 8486285992611741450374) (lf 4058707078016750108686) (lf 136905574121688) (lf 15369764960))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 53332287348761) (lf 9664610320)) (node (lf 7674638247921714299016) (lf 279256166205636650) (lf 15101305041) (lf 1335363)) (node (lf 423372451913875478) (lf 127008023109831) (lf 1974385) (lf 117660629778496)) (node (lf 15637749897) (lf 62128917192781) (lf 909407) (lf 16644874360))) (node (node (lf 13624254603) (lf 16443220149) (lf 136903762043033) (lf 126454038577176)) (node (lf 99516339626131) (lf 103915929829532) (lf 128108608413863) (lf 1015843)) (node (lf 123158188490896) (lf 14564335817) (lf 531488535422451794) (lf 1876163)) (node (lf 12685025453) (lf 123709085524113) (lf 3293443) (lf 1015922))) (node (node (lf 774704907479523466) (lf 101167352037526) (lf 1810587) (lf 123155772080156)) (node (lf 100615582834823) (lf 576496490592534576) (lf 132506789404841) (lf 136351119769646)) (node (lf 1876141) (lf 1679437) (lf 7986896983) (lf 15369617486)) (node (lf 792729753094504590) (lf 14832804051) (lf 3260741) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 119311441748119) (lf 10939924496)) (node (lf 927837190347636870) (lf 136902151184567) (lf 6376054863) (lf 1875998)) (node (lf 32437673631771) (lf 1876169) (lf 131957302001836) (lf 14362001466)) (node (lf 7046766631) (lf 113813078204559) (lf 136904768684216) (lf 15033319520))) (node (node (lf 13356032135) (lf 63225878470707) (lf 66526963769417) (lf 10200793112)) (node (lf 10134659219) (lf 1548349) (lf 125359560868002) (lf 14362632278)) (node (lf 12953297049) (lf 7896134315035445444742) (lf 4722875450107926020144) (lf 126456722931776)) (node (lf 58827831877675) (lf 132505178595533) (lf 8658067577) (lf 131956831289446))) (node (node (lf 11476885643) (lf 31339772698647) (lf 136904298930377) (lf 136349643374616)) (node (lf 1237015) (lf 4362592287) (lf 1044962122311188646) (lf 105564793733166)) (node (lf 1368227) (lf 14564270217) (lf 68727597867123) (lf 1597546)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 3162391) (lf 15906349229))) (node (node (lf 25840603766799) (lf 66524279136309) (lf 120960373571738) (lf 131951865233436)) (node (lf 118209782145159) (lf 106115490054320) (lf 136905372803241) (lf 12214362166)) (node (lf 56628540203047) (lf 14832738507) (lf 7986667575) (lf 13825359950)) (node (lf 96218677297294) (lf 16443449557) (lf 3342667) (lf 96218677297294)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 972895731106496662) (lf 105562780467216)) (node (lf 97316511015049) (lf 136902151184565) (lf 53332690018385) (lf 933918)) (node (lf 10537361547) (lf 1026937276964864194) (lf 7584211023) (lf 868410)) (node (lf 11879653543) (lf 114363102445710) (lf 576529479028670524) (lf 15436914790))) (node (node (lf 756688309946753158) (lf 100067571941522) (lf 123709622509781) (lf 10201022488)) (node (lf 14161207443) (lf 68723570860061) (lf 1941733) (lf 868387)) (node (lf 15101075613) (lf 5436416071) (lf 132507057660081) (lf 136352327729216)) (node (lf 95669055742114) (lf 114912858284177) (lf 8658034801) (lf 16107044970))) (node (node (lf 86321394720907) (lf 4353710855362368028694) (lf 9150593986187843240136) (lf 95667980976156)) (node (lf 47830836387863) (lf 4228309039) (lf 66528037642343) (lf 117659421818926)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 68727597867061) (lf 1597554)) (node (lf 4058562945784431853606) (lf 14430150867) (lf 3309861) (lf 4058562945784431853606))) (node (node (lf 25840603750407) (lf 66524279136297) (lf 68725987057693) (lf 286750)) (node (lf 963870386017198214) (lf 680003) (lf 9150666052578913616040) (lf 123157516910646)) (node (lf 127005338443943) (lf 15906513101) (lf 66528440295513) (lf 15369683030)) (node (lf 35737416622097) (lf 16443416725) (lf 3318163) (lf 35737416622097)))) (node (node (node (lf 9597689991) (lf 106114751733905) (lf 1777753) (lf 123154966773776)) (node (lf 11879456909) (lf 136901614182553) (lf 576514084926324816) (lf 12215148598)) (node (lf 12684861589) (lf 127007486189767) (lf 7449960495) (lf 1015866)) (node (lf 12416589993) (lf 53331750412361) (lf 1056831) (lf 16108003440))) (node (node (lf 2885902347) (lf 12148170901) (lf 136904298930391) (lf 113259898847256)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 65427989127207) (lf 933923)) (node (lf 15101075601) (lf 14027399367) (lf 132506990543024) (lf 14362001475)) (node (lf 11879686315) (lf 132506252353741) (lf 8657969217) (lf 16107061360))) (node (node (lf 112711552835723) (lf 100617327796375) (lf 14832787659) (lf 10469531676)) (node (lf 47832447049751) (lf 35738222010417) (lf 108807456308923179341512744) (lf 126455514972206)) (node (lf 1417385) (lf 113813212455051) (lf 8121147495) (lf 1597564)) (node (lf 97318524510375) (lf 963886882651390098) (lf 3211569) (lf 97318524510375))) (node (node (lf 113809185431691) (lf 35737953443865) (lf 14832803997) (lf 475166)) (node (lf 396347555212083220) (lf 1728707) (lf 495455339819909162) (lf 131953610063926)) (node (lf 127005875364007) (lf 1695823) (lf 4722911483303528562744) (lf 14362230870)) (node (lf 62126769446957) (lf 65426915254295) (lf 3162487) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 4353854988144777674774) (lf 83572547584016)) (node (lf 113811198697607) (lf 136901614297269) (lf 6510338135) (lf 14362001438)) (node (lf 14564139161) (lf 1745091) (lf 62129722712109) (lf 548922)) (node (lf 8486322021408760414342) (lf 114912858300615) (lf 136905574121656) (lf 126458870415456))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 66526426882073) (lf 136349106503696)) (node (lf 1812127763) (lf 279256166205636634) (lf 15101272273) (lf 1597603)) (node (lf 423372451913875470) (lf 118211393151111) (lf 62129856946225) (lf 123158187999296)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 909375) (lf 1015909))) (node (node (lf 10403045515) (lf 16443154581) (lf 136904298930389) (lf 10201415704)) (node (lf 99516339658901) (lf 4362592315) (lf 127558852821190) (lf 1335420)) (node (lf 123158188458128) (lf 15638077641) (lf 531488535422451762) (lf 15435874371)) (node (lf 11879686285) (lf 132505178546321) (lf 3326211) (lf 16644014200))) (node (node (lf 918828892453732493) (lf 100617260679318) (lf 1728715) (lf 10469810204)) (node (lf 118207768879239) (lf 12953559225) (lf 136904835915977) (lf 11677958190)) (node (lf 1876149) (lf 6241755211) (lf 7986896951) (lf 126457662455886)) (node (lf 96768768688294) (lf 16443416787) (lf 3293509) (lf 96768768688294)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 119311441649815) (lf 95667175669776)) (node (lf 1187857) (lf 101717107875993) (lf 6376054815) (lf 15435874334)) (node (lf 32437673615379) (lf 1745101) (lf 130307430383788) (lf 15033172026)) (node (lf 3825606697) (lf 114363102478534) (lf 576529479565672540) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 100617462112403) (lf 53332287234073) (lf 10939990040)) (node (lf 12013707411) (lf 35738222026781) (lf 860261) (lf 15033720928)) (node (lf 15100780697) (lf 8486430125394151096454) (lf 4722875450107657584688) (lf 12885770304)) (node (lf 58827831894059) (lf 114912858316945) (lf 8658067569) (lf 15435972710))) (node (node (lf 13624369291) (lf 65424767508503) (lf 123709622395033) (lf 10201563160)) (node (lf 17044108140563) (lf 4228341815) (lf 127558852591782) (lf 11677491246)) (node (lf 1400995) (lf 15638012041) (lf 68727329415253) (lf 16107044931)) (node (lf 15906218125) (lf 8855446076609772716176) (lf 3178789) (lf 15906218125))) (node (node (lf 43432789811215) (lf 35737953558569) (lf 1810525) (lf 10469916700)) (node (lf 819738705199775878) (lf 1597507) (lf 136904835670185) (lf 13087719478)) (node (lf 88859811084653856798556166) (lf 15906480331) (lf 113038991888536552793096246) (lf 136353267253326)) (node (lf 1450033) (lf 14564368533) (lf 3162451) (lf 1450033)))) (node (node (node (lf 873787397950750854) (lf 106114751766673) (lf 118761685926038) (lf 13087408144)) (node (lf 114908697059465) (lf 136901614280857) (lf 4722803383716721393744) (lf 16643981342)) (node (lf 85772310036618) (lf 1630279) (lf 7584210991) (lf 16107044922)) (node (lf 12416524455) (lf 113813011087502) (lf 1056887) (lf 868453))) (node (node (lf 900812294115631238) (lf 1482805) (lf 136903762043093) (lf 105563317338136)) (node (lf 12013756563) (lf 68723839311925) (lf 2007269) (lf 1335402)) (node (lf 12953264273) (lf 7047028807) (lf 132506789224625) (lf 12885917760)) (node (lf 94569476931722) (lf 132506252353743) (lf 8658034785) (lf 933994))) (node (node (lf 95117487743115) (lf 4353710854812276670486) (lf 8265118743802991411352) (lf 100066027552796)) (node (lf 47832447000599) (lf 4228309023) (lf 62129454243913) (lf 123156980039726)) (node (lf 1384611) (lf 12175202411205714526218) (lf 136905641074869) (lf 16643981379)) (node (lf 4058562945784431853582) (lf 118211795902611) (lf 3326245) (lf 4058562945784431853582))) (node (node (lf 43432789794823) (lf 66524279136281) (lf 15101305045) (lf 1335326)) (node (lf 963870385950048390) (lf 811075) (lf 61030211084331) (lf 15369420854)) (node (lf 100616656707719) (lf 15906611405) (lf 66528440164409) (lf 126458199326806)) (node (lf 62126769446959) (lf 9003002018649834406036) (lf 3211625) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 132504104607913) (lf 53332287348821) (lf 126453501706256)) (node (lf 114910844559501) (lf 7084382990303170461848) (lf 576514084792107088) (lf 1335354)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 7449927759) (lf 12885450816)) (node (lf 15637815465) (lf 62128917192783) (lf 974959) (lf 933989))) (node (node (lf 5033517067) (lf 16443154611) (lf 123709622509721) (lf 117657945423896)) (node (lf 10182981059645553156114) (lf 106115557073053) (lf 4353927054535982596166) (lf 1335410)) (node (lf 105563586494608) (lf 14564270279) (lf 132506722107568) (lf 14362894422)) (node (lf 12684992683) (lf 123709085556881) (lf 8657838145) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 1810643) (lf 13087506460)) (node (lf 84023517546404981246148614) (lf 4722659250934311747632) (lf 108807751456828358694338600) (lf 11677810734)) (node (lf 1482921) (lf 13758980235) (lf 8121147479) (lf 117661569302606)) (node (lf 97318524510351) (lf 1744981) (lf 3350935) (lf 97318524510351))) (node (node (lf 96216999387271) (lf 66524816023593) (lf 14832738461) (lf 12885426206)) (node (lf 10268893321) (lf 1859779) (lf 495454789460115498) (lf 12214747190)) (node (lf 127005338427527) (lf 61028331806735) (lf 4722911483303528431672) (lf 136353804124246)) (node (lf 62126769446953) (lf 52232641470487) (lf 3252619) (lf 62126769446953))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 4353854987594686316566) (lf 85771570872336)) (node (lf 783705509597364358) (lf 106115288719529) (lf 6510338127) (lf 15033171998)) (node (lf 7969822186296669536392) (lf 1679561) (lf 68726792478797) (lf 1597498)) (node (lf 8486322024707295297670) (lf 114912858300559) (lf 136905573990584) (lf 15033253984))) (node (node (lf 11208417415) (lf 8855301943827363070096) (lf 66526963769429) (lf 9664692240)) (node (lf 5570256915) (lf 279256166205571098) (lf 123709823844560) (lf 13825064995)) (node (lf 423372451913842702) (lf 127007486173319) (lf 4722875450107926216784) (lf 12885729344)) (node (lf 1400875) (lf 62128917192721) (lf 778303) (lf 1876092))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 123709622493337) (lf 131951596797976)) (node (lf 117110136316053) (lf 4362592311) (lf 127558852821158) (lf 100067235512366)) (node (lf 319523) (lf 14027399305) (lf 531488535422320690) (lf 15436636262)) (node (lf 15906250925) (lf 132506252353681) (lf 3350935) (lf 15906250925))) (node (node (lf 1171471) (lf 1515577) (lf 1728667) (lf 126454307012636)) (node (lf 118209782161559) (lf 12953559217) (lf 136904835915945) (lf 12214288438)) (node (lf 1026919682631073954) (lf 7315628109) (lf 7986798679) (lf 13825294414)) (node (lf 96768768688270) (lf 14295916693) (lf 3342661) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 118211661586583) (lf 100065222246416)) (node (lf 9731956877) (lf 136901614297257) (lf 6375989279) (lf 868382)) (node (lf 32437673615371) (lf 1876173) (lf 7584211051) (lf 1876026)) (node (lf 7046832169) (lf 936862535504150670) (lf 576529479565672508) (lf 15033401440))) (node (node (lf 84122371432583) (lf 100067639189666) (lf 66526963769369) (lf 95667712540696)) (node (lf 10403111059) (lf 68723839311931) (lf 1876195) (lf 15435874339)) (node (lf 12953297041) (lf 8486466154191170060422) (lf 132507057856721) (lf 131954281152576)) (node (lf 90068884478223274941366282) (lf 123709085573321) (lf 8658067553) (lf 136354877866086))) (node (node (lf 13624500363) (lf 4353710855362368127014) (lf 136904298930329) (lf 10469228572)) (node (lf 17044108140551) (lf 4228341807) (lf 127008761233574) (lf 13087653934)) (node (lf 1466531) (lf 8560262142083443769480) (lf 68727329415221) (lf 16107724912)) (node (lf 1433647) (lf 1728595) (lf 3195173) (lf 1433647))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 68725987057749) (lf 136349911810076)) (node (lf 963853893275631750) (lf 581699) (lf 8855486620552901755048) (lf 113261912113206)) (node (lf 100617059377319) (lf 13758980237) (lf 2039929) (lf 13825441870)) (node (lf 35737416622125) (lf 16443482325) (lf 3178841) (lf 35737416622125)))) (node (node (node (lf 1105927) (lf 132504104607917) (lf 118761685827734) (lf 113259361976336)) (node (lf 11879456911) (lf 136902151184553) (lf 576514084926357592) (lf 1015838)) (node (lf 51131384569883) (lf 56630687948871) (lf 7449960551) (lf 933946)) (node (lf 11342766217) (lf 1712209) (lf 1056879) (lf 1876074))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 119311441764505) (lf 10201096216)) (node (lf 14161240211) (lf 68723839311917) (lf 1892455) (lf 16107044899)) (node (lf 15100747921) (lf 7047094345) (lf 132506990739664) (lf 13825065027)) (node (lf 1417261) (lf 123709085573265) (lf 8658034753) (lf 16643981418))) (node (node (lf 112709673787531) (lf 101717107957911) (lf 9150562459341049888920) (lf 10469457948)) (node (lf 30238650327059) (lf 4228243487) (lf 62129454243881) (lf 11677769774)) (node (lf 1417379) (lf 12175328511995280900106) (lf 134705476960436) (lf 16644595832)) (node (lf 4058562945784431820814) (lf 14295916691) (lf 3309863) (lf 4058562945784431820814))) (node (node (lf 43433863667727) (lf 35737953542169) (lf 15101305037) (lf 11677319198)) (node (lf 1253401) (lf 1630403) (lf 495455339820105802) (lf 126456051843126)) (node (lf 127005875314855) (lf 15906480269) (lf 66528305946681) (lf 14362165334)) (node (lf 62125695688721) (lf 1761367) (lf 3309929) (lf 62125695688721)))) (node (node (node (lf 13355786375) (lf 132503030800529) (lf 53332287348809) (lf 9664544784)) (node (lf 14026940553) (lf 9150418326558640242840) (lf 123709890961617) (lf 12885426211)) (node (lf 52228882915351) (lf 127008023060679) (lf 7449927727) (lf 13087801408)) (node (lf 12416524425) (lf 53331750412305) (lf 974943) (lf 1876082))) (node (node (lf 9597722763) (lf 12685090997) (lf 136903762043081) (lf 123155503644696)) (node (lf 86321931657363) (lf 105565801316508) (lf 4353927054535982596134) (lf 16643981347)) (node (lf 123155772539024) (lf 15638012103) (lf 1085497268139327664) (lf 15033172035)) (node (lf 11611234445) (lf 132505178579089) (lf 3162371) (lf 16107143280))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 14832787611) (lf 113260167282716)) (node (lf 100615582834835) (lf 576496490592567352) (lf 136905372803303) (lf 131953073193006)) (node (lf 1876137) (lf 13893197963) (lf 8121147447) (lf 123159127523406)) (node (lf 97318524477583) (lf 6241820755) (lf 3178821) (lf 97318524477583))) (node (node (lf 113809185431687) (lf 66524816023577) (lf 123709890928797) (lf 548894)) (node (lf 12416393367) (lf 11953940565911115726914) (lf 1941613) (lf 136351656640566)) (node (lf 127005875298439) (lf 4058707078566841499662) (lf 4722911483302723125304) (lf 14362312790)) (node (lf 62126769446929) (lf 4353854988144777773126) (lf 3342711) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e30d81f70da9 0x1f260fb81ff0d95 0x1f2430681f50c25 0x144428987648f93) (w 0x1f361a183128f97 0x1f3e1ca833b0721 0x1b6a3e8c55b0979 0x1b7a3e9c7ab0a2a)) (q (w 0x1f4e3e985110a3e 0x13023eac1f305c5 0x134c3c647d782d6 0x10bc32147d98f0a) (w 0x1e2421786468fb7 0xeb41c847dd8f7a 0x1f6c3c247df8102 0x7fc17147db8f5e))) (q (q (w 0x110622083128fc3 0x1f8e269855b0af1 0x126a3f2c27f05c5 0x7fc29647e78912) (w 0x1fae16581268fd3 0x1fb63d583a70c39 0x13ca3f7c5110b51 0x157c2bd47f18332)) (q (w 0x1fd601083928fe7 0xe4c3fbc3690f99 0xc4c1ad80148ff3 0xc4a3fdc319064a) (w 0xc4a3fec3ad0766 0x5ac0e947ff86b6 0x200e1cb849a9003 0x19aa402c1f505c5)))) (q (q (q (w 0x10842be4807855a 0x202e133857c9013 0x2036260816904c9 0x1314407c4d10af1) (w 0x204e1d3849a9023 0x1dd240ac0e5082d 0x1eaa40bc55b0aba 0x1df240cc50f0a2e)) (q (w 0x205e40b87af0ace 0x206e2ae856b0dfd 0x206c3be855f0de1 0x1fe63fc83949037) (w 0x20762ad855f0ded 0x207437f85690f5d 0x207e0d681d4903b 0x208616482c50d91))) (q (q (w 0x208e19f84c309e1 0x209629e83730a71 0x105a413c01d006d 0x15fa414c33b0686) (w 0xeac189482b89a6 0x20be19d832d105b 0xb54418c0d1024d 0x20d615782de9067)) (q (w 0xf843fb48378b5e 0x20ee0bd84c69073 0x1b2c374872b09be 0x162a41ec7330e5e) (w 0x210626f883f8886 0x210e39e86ab0029 0x19ea422c2c505c1 0x44c00a4847859a))))) (q (q (q (q (w 0x16c43c748498222 0x1c1c34e88489097 0x1b143ad8014909b 0x1c7c3508014909f) (w 0x1ab43a0801490a3 0x1c1c34e801490a7 0xbfc2e385e68d3b 0xebc18948558baa)) (q (w 0x2166191838c90af 0x1c8242bc47710ad 0x10dc220485b86be 0x21760bd81e48883) (w 0x1c8442fc3a90625 0x12343bf48618e52 0x12343ae48638d2e 0x4c08a48658d06))) (q (q (w 0x12343914867801e 0x122c34248698cfa 0xa92432c865091e 0xb4433e486b8452) (w 0x1a6c00a486d858a 0x6c40f3469b8dda 0x1bc4138877c90df 0x5ec13248718e46)) (q (w 0x1bc421086fe90e7 0x110c2c348758de6 0x1c94138878c90ef 0x11d418948798de6) (w 0x21f6101816690f7 0x21fe3d386c50dca 0x21fe43f82090dc9 0x1aae3b986ab02cd)))) (q (q (q (w 0x59a440c5df05fd 0x1a52362c7a70d8a 0x1a52441c6850aba 0x136a442c6790abe) (w 0x1752443c5150a3e 0x1a1a2e3c1530b8e 0x21f22eac48d090a 0xf6420a487d8412)) (q (w 0x52c0a782649113 0xbdc17d84189117 0x1ccc2ac8730911b 0x1ba42af8732911f) (w 0x1bcc2af878c9123 0x1c8c2b187309127 0x225e10882ea912b 0x1cca44cc5ab0d2d))) (q (q (w 0x1efa44dc5b10b56 0xe4a44ec7b109be 0x8443df489f8646 0x137c3ba48a18dca) (w 0x16ac3c648a38ef2 0x16b432348a58b5e 0x49c33b48a78c9a 0x19dc24686d29153)) (q (w 0xe3402480869157 0xbdc19748ad8726 0x1a2c2468772915f 0x19dc16886c89163) (w 0xb5c167867a9167 0x19da459c8b3116b 0x1a3a45bc6d1091e 0x1cf245cc6910a1e)))))) (q (q (q (q (q (w 0x7aa45dc681091a 0xcbc02788bd82f6 0x22fe04183930722 0x230634185190d1d) (w 0x230e15782ad0ce1 0x231633682ad0e2d 0x133a463c5210e41 0x792464c2f705fa)) (q (w 0xed4103853b0382 0x1a54247876c9197 0x1a54246877c919b 0x1a643678014919f) (w 0x223444580148d33 0x1ce435480149117 0x1dc424486848d53 0x122434645d58baa))) (q (q (w 0x12a434748d18f0a 0x12a43c348d38d26 0x235646984890f16 0x1e0a46bc23b0191) (w 0x19d246cc68b0912 0x75a356c6ad0912 0x20bc29e48db85ae 0xf561ea8414905f)) (q (w 0x13c246ec14b0305 0x237e29d8539068a 0x238628b85110f65 0x7a2471c23d0461) (w 0x1dea472c16f0412 0x199a473c5670ac2 0x23a6388868d0216 0x23ae25884b50b09)))) (q (q (q (w 0x23b61a183490a79 0xe541a183690799 0x146c36f48ef8726 0x143c36e48f18f66) (w 0x1b8a478c8f10a2a 0x1e1a479c6d30842 0x23de36a88f58a36 0x23e61d884e1069d)) (q (w 0x23ee184830d0799 0xe4a47ec54b0af9 0xae416f48ff864e 0xacc0d682a69203) (w 0x56c0b0829e9207 0x241e11582a4920b 0x242628084d30a4d 0x1642485c3250059))) (q (q (w 0x1664239890d8572 0x2446217857c921f 0xc4a489c5010b19 0x8ac2a2491587a6) (w 0x2466259850c922f 0x24262d185991211 0x95248dc2b3054d 0x6b40ec491d8456)) (q (w 0x24862d385a3123f 0x1a52491c6010b7d 0xff412849258a96 0x75a1fec5a70a8e) (w 0x249434b492783da 0x168c0f981d4924b 0xacc2c849298b4e 0x2496c4731257))))) (q (q (q (q (w 0x22ba2dfc5c10b7e 0x9d448845c18676 0x24be2a585909223 0xe4a498c5010b25) (w 0x152c2a349338052 0x24d62d382a68a8f 0xe4249bc27504a5 0xa9a2e0c3950b82)) (q (w 0x6d249cc1e7034e 0x7b4170493b8376 0x169c2cc8834927b 0x94e0b48252927f) (w 0x192a4a0c1ed05c5 0xbaa4a1c26f04e2 0x5744a2c21d0586 0x6b4371494782b6))) (q (q (w 0x9d42be49498e32 0x253623985909297 0x524a7c3b10625 0x24b24a8c021015e) (w 0x24ac33149538b32 0x25562d389069257 0x14b24abc54b07f9 0x168c2cc83a703ee)) (q (w 0x121c244868292b3 0x1d7c247868692b7 0xab416f495b92b6 0x257e115824e92bb) (w 0x18fa4b0c3a70a59 0x19f24b1c62b0912 0x122433c496584e2 0x1f1c0ea49678de6)))) (q (q (q (w 0x25a62d385a30daa 0x5442984890d01 0x34412846ad8d5a 0x9424b6c27512d7) (w 0x844348496f8456 0x25ce115896c92e3 0x25d636a84890ced 0x25de3c384890d1d)) (q (w 0x25e60de81c303cd 0x13da4bdc19303cd 0x6b427d497d89fe 0x26061f283da92ff) (w 0xe4a4c1c28705d5 0x168c27e49858762 0x17b630085ec930f 0x17a24bec97d0a6d))) (q (q (w 0x35412845e98c02 0x215e23a88569313 0x15fa4c5c3b5094d 0x7cc310498d89a2) (w 0x263e0e781f50dbe 0x1cca4c8c7c90a55 0x6b44c3499384ea 0x26561ac8312930f)) (q (w 0x266621989978872 0x105418c84330625 0x541ec899b8832 0x1ca438f835f06b2) (w 0xd7c428499d8d42 0x2676434899d01d2 0x1c844cfc48f0cf9 0x19f24cec99d1343))))))) (q (q (q (q (q (q (w 0xc6420b49a38912 0xe1420b49a58872 0xc4c1f083e3094e 0x1c924d3c9a51336) (w 0x265a4cec9a3133a 0xac20b841907c2 0x1c7c4ce802710d2 0x268c39249978e52)) (q (w 0x267c3908997133b 0xac0118395132f 0x140429549a39342 0x26ae19183949353) (w 0x1c8438f83af10c1 0xc4c23b84a6935b 0xe341e983190812 0x1c7c1e989af935a))) (q (q (w 0xc4a4d8c7210e52 0x11dc18949b38632 0x11418c846b136b 0x129a4dbc391071a) (w 0x60a4dcc43308ea 0x97c09e81950102 0x11ac42480b50722 0x266c191843d08ee)) (q (w 0x540748419082a 0x4f20c1c9b9136e 0x11d4073846b1092 0xea41db89ad1336) (w 0x122439289b10306 0x268c4cf87210cfa 0x1a84394871f132e 0xacc32c418390d2)))) (q (q (q (w 0x1cc4065891c932f 0x169c2cf899b0e06 0x21a40b487290e3e 0x15ea48ec1830dd2) (w 0xea448e49a389a6 0x9c0158418923b 0x10541f483129363 0x26724dbc3711052)) (q (w 0x26cc1c6491d923a 0x26ce4dc846b08ee 0x18c1bc88250a15 0x26cc189884908ee) (w 0x20c04083191372 0x64c0cc8391071a 0x1c7c0c3818502b6 0x26740c186a10e52))) (q (q (w 0x60e434891d10b2 0x60c011802b071d 0xe320c1c9a1123a 0x1c844d681878632) (w 0x267c4d787209093 0x60c43487290e3e 0x26740c1886907a6 0xd644dc83128307)) (q (w 0xc6433e84890e4a 0x21a4394871f070a 0x160c399491d8306 0x26824d7c5490a96) (w 0x10cc4ca491d923a 0x122424787250e42 0x1c7c1ec84110cfa 0x24740c188690e52))))) (q (q (q (q (w 0x60c0248995802a 0x26724d9c71f0d42 0x26cc1ec84110872 0x12400a891d10d2) (w 0x26ce38f86a10306 0x265638f86a11329 0x1c9439089ad0725 0x26cc48e8489091e)) (q (w 0x26544d9c3090cfa 0x26ee2328410932b 0x104242dc48710b5 0xd7418983d30866) (w 0x247443487290e3e 0x265442d87251366 0x20e420b485b8306 0x21a4394871f1362))) (q (q (w 0x216c013891d0306 0x216c011891d0726 0x67427841839342 0x246a41cc5370a76) (w 0x10e4189485b8b4e 0x98c374491b8866 0x106248ec26704ea 0xd2c4854995864a)) (q (w 0x1fec1898851082e 0x1ca438f83d307b2 0x1fee1ac835f0d42 0x1c7c3fd899b1339) (w 0x1c841ac81830e52 0xed429d47fb933e 0x26ce22583129217 0x150a3fdc7fb10d1)))) (q (q (q (w 0x246c20949bd8a96 0x26fe0d687028827 0x1184253891b10d1 0xe1c394871f06b2) (w 0x10624e0c99d0ff6 0x1c84245872308ca 0x23f439a49c39382 0x1ccc48e8731138b)) (q (w 0x106c21e843b0c6a 0x9400a83d9082a 0x1c7c2cf85991386 0x1fec02481830d42) (w 0x122c39184870e4a 0x104a3fdc9c10e42 0x27121b5c36b08b6 0x60c2cf8599123a))) (q (q (w 0x1ccc31a841b0e62 0x21a420b843d0876 0x9042ab4413933a 0x164248ec5830b16) (w 0x216a4d7c731135e 0x25cc374485b835a 0x18d439982650e62 0x1054381843d0876)) (q (w 0x19f443480b7016a 0xe44012804510a2 0x1fec0c185a70b3e 0x11d44da49c18826) (w 0x27064e089a09387 0xcf42368599135d 0x1c0c1598413067e 0x1c7c23a84770626)))))) (q (q (q (q (q (w 0x1cd423c86590e52 0x129c2048868935f 0x1fec4e089af08d6 0x216c36544138826) (w 0xea41e9899a8ff7 0x21a42478721135a 0x104c394871f0cfa 0x116c4244413933a)) (q (w 0xc4c1bd83190822 0x267423b891b08ea 0x942424c71f0e52 0x26824d7c58704ce) (w 0xd641c748499092 0x10cc48d88611383 0x214401484110872 0x1ca438f8951015e))) (q (q (w 0x1042350c7210d42 0xd6448d84a7070a 0x123c39086a108d6 0x104c394871f0cfa) (w 0x2682350c849133a 0x1a84424846b06be 0x1cd43fd872c90c3 0x114381865903d6)) (q (w 0x218408481130096 0x26b20c1c1830d42 0x21244ce84a7133e 0x60c1e984130816) (w 0x104e26985288307 0x160c2c381a109dd 0x1fee2cc85928d43 0x21a2424c5010a4d)))) (q (q (q (w 0xebc42f41838306 0x21861da838c90bf 0x99412f819511b9 0x18e4316801490d3) (w 0x449185de8c5b 0x55400a45df85fe 0x248e1e0831282ab 0x25462c184b51239)) (q (w 0x54a4cec1f703ad 0x1664171485590aa 0x16f439a499f8b4e 0xcf419549a18b5e) (w 0x20562208814935b 0x48a4e2c2ad1089 0x157c48849c78212 0x123406981229223))) (q (q (w 0x272e140887c9393 0x272c4e6c22d04bd 0xabc152487d90fa 0xa2c27949cb85a2) (w 0x974267833f0342 0x16a24e7c17b098e 0x16bc2d449d18ab2 0xd1419d84cc93a7)) (q (w 0x275e08589c893ab 0x24024ecc43b0829 0x16dc16f49018b62 0x129c09883ca93b7) (w 0x14324eec30d0612 0x16ec2d4450d86ea 0x144c1ce837e93bf 0x143c28084f693c3))))) (q (q (q (q (w 0x7c1a0803689ef 0x14f20cfc19f13c7 0xb4409149e589be 0x1134223831293cf) (w 0x26ce22289b2889b 0x1432491c3bb1245 0x27a629e8537038e 0x5cc00a81b102cd)) (q (w 0x142418949eb82fa 0x4924f6c8ed0a72 0x42c09149ef80da 0xc8c20c49f185a2) (w 0x25ee4bd81ea93e7 0x27d61c980231159 0x13602680450721 0x10124fbc55b0b51))) (q (q (w 0x1b409349f981aa 0x27f603687ea93f7 0x27fe16a80db0245 0x28060bb84e3098d) (w 0x2372501c4d10979 0x11cc24b4a058326 0x179e2f382fe940f 0x25aa3e8c4d30fa1)) (q (w 0xe5c24c496b85aa 0x282e09b80869413 0x283620880290829 0x283e1c880250719) (w 0x161a24ac3970929 0x841ca4a118522 0x149a509c995064a 0xed45074a15872e)))) (q (q (q (w 0x286613a857e942f 0x286e506832d0821 0xcbe1c68a0f065d 0x149a50ec5670b51) (w 0x10ec3504a1f89a2 0x288e21d84a69443 0x97412f802711b9 0x289e50f858a944b)) (q (w 0x28a616282af0545 0x28ae1ba8373094d 0x162a516c0b304bd 0x28be27384c7032a) (w 0x139c518c177098d 0x28d650f84c49467 0x1314263802b0655 0x28e619384ce946f))) (q (q (w 0x1fc626287f1099d 0xe4a51dc4df0b05 0x28542534a3d8046 0x29061458262947f) (w 0x13ba521c0d10245 0x291e2c58a458332 0x1162524ca030b15 0x292e208841901ce)) (q (w 0x15e22f2c5e505fd 0x2936269855b0b66 0x14da527c43b1435 0x106c24b4a519406) (w 0x295618b84bc94a7 0x126252bc1a70545 0xc8c2084a5988da 0x297626f853694b7)))))))) (q (q (q (q (q (q (q (w 0xb8a52fc5ad0b51 0xa2c2c34a6184de 0x209e0cb882694c7 0x8c246bc0ad11ad) (w 0x52c0c04231829e 0x155e25a85568303 0xcaa255c1510955 0x5340d9432b85ee)) (q (w 0x6d60a681b48367 0x6121edc2fb07b5 0x53c11941858296 0x208e25888228467) (w 0x8ba196c2f70659 0xbe41b0422f829e 0x1fde17c87f686c3 0x13ca277c4b109dd))) (q (q (w 0x12cc28544f38962 0x13c625884f08a17 0x2602471c14f11c5 0x53449d498185f6) (w 0x26b617b89ac9277 0x136a0d7c149035d 0x16f43f344db895a 0xd5e17883568fcf)) (q (w 0x13721aac2f106a9 0xbcc1e844dd895a 0x5b60a3816c87a3 0x221a419c4891065) (w 0xc6c47c44ad895a 0x23e62da8910910f 0x26da488c5b91025 0x15941fe49b7911a)))) (q (q (q (w 0x255e2ae895687fb 0x21f2532c5650a89 0x11fc4ee487d8022 0x27ae0a689ea93bb) (w 0x22fa41bc2cb106d 0xb3412a48bf801e 0x266e446899a94cf 0x25b248bc565122d)) (q (w 0xb54128496d85aa 0x29ae242840494d3 0x125a4ebc2d113ad 0xbe41b54a6d8b7a) (w 0x29be243849a86d7 0x48a538c48f13dd 0x16e42934a738912 0x29de288852694eb))) (q (q (w 0x269a417c2f7105d 0x108c4fc49a7911a 0x29e645588a893f3 0x22e1c5c30001) (w 0x17340a940018b8a 0x17362e781528b8b 0x54a2e7c5d102a5 0x178417f41538ba6)) (q (w 0xbfe2f182fe8ba3 0x15b22e9c5ff0ad9 0x18042e5456d8bf6 0x15b6300856c8b97) (w 0x17422e6c6030b99 0x17f42e745d18c06 0xbfe2fc82fe8b9f 0x17922e1c5f30b85))))) (q (q (q (q (w 0x177400045e18be6 0x52e0a580148003 0x520acc1590029 0x53400a415182a2) (w 0x53e0a78014829b 0x520abc1570029 0x19d400a45dd8d46 0x179635880148bc7)) (q (w 0x522f9c6bd0029 0x194400a45f98d72 0x17f636080148bf7 0x522ffc6b50029) (w 0x1c0b340158c16 0x360068166800f 0x59a008c01102cd 0x12bc25541678d4a))) (q (q (w 0x18060cc88228957 0x17720a8c2fd02a1 0x1d0c0b345dd85da 0x178e34085e282cf) (w 0x17ca2f2c7470bc9 0x1d3c2fc45f38ea6 0x17ee32e85fa8bf3 0x17fa2fec7570bf9)) (q (w 0x185400a45ff8e96 0x180e24689fe802b 0x2782305c2cf1205 0xc45f4615890e) (w 0x19762af896c8ca3 0x16a233ac56b13f1 0x13c429e46a38a2e 0x1a9648c81c702b6)))) (q (q (q (w 0x7446e46b19072 0x34003814e8d6b 0x1af61ba853a8d73 0x1b0600280b310d1) (w 0xcba411c2af1089 0x36c53448bf86b2 0x278647885a89207 0x19da4fcc5190b51)) (q (w 0x71c48c49ff824a 0x160a53dc5370a7a 0xedc4c84a7d943e 0xadc2e34991872e) (w 0x29fe4fc86dc856f 0x14ea540c2b905c1 0x1c34c49419282 0x27a2541c00d0022))) (q (q (w 0x24f429e4a8589be 0x36c093493d89be 0x2a260c9825c950f 0x16a2545c4a90a85) (w 0x2952546c6c70aca 0x22bc1c94a558a2e 0x1b3c36c887a951f 0x2a46065841690f7)) (q (w 0x17da549c0230295 0x12434c4a958bc2 0x2a662a58a4c952f 0x163a54dc26705c5) (w 0x42c4f74a9d8a02 0x4cc30686530cee 0x15644fc49ef8276 0x1b444c589e093f3)))))) (q (q (q (q (q (w 0x21ec36e88b313f2 0x27e637086e30ab2 0x19da54fc0110461 0x2a86099865313ae) (w 0x2a8e13f82af13b5 0x1b243728aa10d96 0x111c369862f1166 0x1b6418989f90866)) (q (w 0x29da223c6e30d9e 0x1b7c36d850109a6 0xf4c45b898b14b6 0x27e625383971156) (w 0x1b944fc84331155 0xc4c37184470dba 0x111e43d86cf0db2 0x16a24fcc0d3024d))) (q (q (w 0x2a963698aa18ac6 0x2a9e1f28a9b0b0d 0x1b6c554c5610b51 0x2ab626f8a369557) (w 0x131c557c2590829 0xa2c5134ab18b16 0x23c42808991151a 0x10540658122944f)) (q (w 0x16a42b186d307a6 0x277432986770216 0x111445986c90dc2 0x111c36786d90626) (w 0x277636e86d10a32 0x2a364598a7f0da1 0x1b6c1e984df1561 0x158c2b086c70da6)))) (q (q (q (w 0x1b844ee8a8d0aca 0x1b641898447088a 0x1b7a4eec6cf0956 0x1b944ee898b144e) (w 0x129c1cb86dd1166 0x111c222887b0dc2 0x277636786d90626 0x162a156c2ad05c1)) (q (w 0x13440768a278516 0xe142358a77015e 0x105450681390db6 0xf4c4c88a5b0822) (w 0x1b7437288ab0a02 0x1b7c25383970b46 0x277445b84451316 0x1b64189887b088e))) (q (q (w 0x2e436044478d9e 0x21ee36c8a828d83 0x13120c8c19109b5 0x60226dc31f09c2) (w 0xc7c262499181ce 0x14ec1a2853893bb 0x2a36110853c9507 0x105a558c1ed1089)) (q (w 0xdb41b04ab381ce 0x15e40c8857c956b 0xf420c8c5d10bea 0x2a62a285430152) (w 0x321e8c1130d31 0x156437045d18576 0x244a2fac6e314fe 0xc40d249138a96))))) (q (q (q (q (w 0x2ade46b8106834b 0x2ae6267833f098d 0xb7a55dc39d0935 0xca420b4abd84ce) (w 0x2b061908312957f 0x2b0e07280e10d31 0x29ea562c0b504bd 0x15dc2c84ac78692)) (q (w 0xf041dd84468aef 0x138453d4ac9894e 0x32c0934acb860e 0x2b3e2398498959b) (w 0x11f623e847b0625 0x6ba49eca091279 0x12620d7c5cf0bb2 0x2a5426e45cf873a))) (q (q (w 0x2a5614582ea8bb3 0xdb448e840908d5 0x14dc53d8a37061a 0x12ac26f84c51596) (w 0x1314015818095a3 0x8dc1184ad3898e 0x1b7a56ac26504c6 0x1b641cb839d150a)) (q (w 0x146455585f514b2 0x10fc20b4a598dba 0xf843fb4ad7863e 0x2b6e274831295b3) (w 0x2b7621f84350625 0x277256fc4e50989 0x3ac55f49dd89ca 0x131419e8a3695c3)))) (q (q (q (w 0x1144224831295c7 0x97c11e855695cb 0x18bc36382910b0a 0x2b9e06580d301b6) (w 0x28ec574c3ef1239 0xdc43e64aeb89be 0x13a448e47cd87d2 0x139448e4aed8612)) (q (w 0x2bc614c858a95df 0x131c56983d3155d 0x28bc48e8a370b16 0x1762579c4df15da) (w 0x149c2958339031e 0x126424d846f08e2 0x12dc2b786cd0dae 0x63e2fa86e5073a))) (q (q (w 0x162c20b84c304c5 0x2bd614885d981ce 0xdec579818f0dbd 0x14042fa86cf0db2) (w 0x1b643678af30dbe 0x17d4372851906f6 0x194c08883d0831f 0x125c1cb847315a2)) (q (w 0x1b9436c86cf0936 0x137c57184c50652 0x63c20d85f506f6 0xf4636e86cf0956) (w 0x106c1e88abb0dbd 0x1b7436784ab031e 0x146436a86e11556 0x9640c0418f8dba))))))) (q (q (q (q (q (q (w 0x105c2658027032a 0x132e52c86e087a3 0x63a1e8c3d10b15 0x29aa0c7c6d50996) (w 0xd1448e44cb81a6 0x287c48e4a598612 0x1b6452c8447061a 0x144c2fa84a7072e)) (q (w 0x1b7c37286dd0a02 0x1b82555c18f1592 0x2bbc36d851d1552 0x2aac23a8477088e) (w 0x2aae36c85f5031e 0x10ec369856314fd 0x1b842fa818f1556 0x17d61218556831f))) (q (q (w 0x139c53fc28f0b15 0xc2418684469557 0x13bc0ae85569593 0x2bbe5178ad295a3) (w 0x29d61ce850114e9 0x29ca579c2af1279 0x137c36d4af78196 0x2be636e851711e2)) (q (w 0x1312529ca530da9 0xcf41974afb8646 0x19c4ff4afd871a 0x2bfe2aa858693ff) (w 0x80610085cd0bb5 0x173619287f5082d 0x2be428b8afb0db5 0xc4a2edc6dd0956)))) (q (q (q (w 0x1b3c2ed47f587ca 0x13ac26f88dc8bb7 0xd7c504838c9603 0xc8c57083d90d32) (w 0x1b4c36d86c714b6 0x1b442b185610aca 0xa445774a09831e 0x28242d44b038b16)) (q (w 0x1b2c57986c8960b 0x2be42c58aef0516 0x12ac3728b0511e2 0x294c37086d50d9e) (w 0x1b6c35186dc95df 0x1b8436a8a0915de 0x2a5c1c94a0994a6 0x294e19188590b9a))) (q (q (w 0xc8c52980b3082d 0x11c1c84a5394b6 0x105c561862e952f 0x2642561c41b085e) (w 0x2b0c20b862f0006 0x27ca4c8c41b085e 0x1a640c083d301d2 0xd641af80230626)) (q (w 0x294c42c83930692 0x66419186d90d9e 0x6644c884950d33 0x1b541918afb099e) (w 0x1b3c2558a090dc6 0x125a24ac18f0da2 0x282436a849511e6 0x294e35186da892b))))) (q (q (q (q (w 0x1b8c2ac86dd092a 0x171a24ac6e11412 0x6020fdc1fb03fa 0xcfc1c64a098046) (w 0x2bbe07484149587 0x2164582c36d0a6d 0xe32583c3ab09be 0xeac4a74b098812)) (q (w 0xec42748a7a929f 0xec40c34b0b8626 0x2c3e1ac8858961b 0x2c46183830d08a5) (w 0x29ea352c36d0d49 0x1a9441c4b05960a 0x134450a86988d4b 0x1a661918afb099e))) (q (q (w 0x1b4250ac8f11551 0x1b6c552818f0d32 0x1b7c4788501142a 0x137c57d46998dba) (w 0x158437186db142b 0x134453d4aa58ab2 0xe4418a8359097a 0xe2c2354b138726)) (q (w 0x16a258bc419162b 0x1a642edcaa50bb6 0x1b8436786e50956 0x2bea58cc18f0da2) (w 0x16a428b86db101e 0x1b7458c86e30a96 0x1b942558699154a 0x63c36886e10d9e)))) (q (q (q (w 0x1b3c25585da9633 0x176e0c786d10dc2 0x2bec26784e31321 0x12a405449918646) (w 0x22042f689910db6 0x176c371854b0856 0x1b5c3698aa51632 0x1b44238846f0d9a)) (q (w 0x12ac34c86dd031e 0x1b8436786d5092a 0x2a8437045db8dca 0x18bc2248b029323) (w 0xc5453580d315ce 0x145c57c86db098a 0x1b3c25586dd1322 0x29aa4c8c6e10ac6))) (q (q (w 0x1b5c0c88579066a 0x1b8a0c8c5230d9a 0x24c01a4335901e 0x21ec14180c5020e) (w 0x2c441ac85090722 0xe5c53d85370a7a 0xc6c19381770936 0x18bc19a84c5098e)) (q (w 0x32c06d80d30d8e 0x16a428b86db0322 0x11bc4c886e30a96 0x1b44239865308e2) (w 0x12ac34c86dd031e 0x1b9436786d5092a 0x1b842ed856307ee 0x2be458186da8127)))))) (q (q (q (q (q (w 0x108c3178aa10a2e 0xfdc049841b11e6 0x1b3c36e84ab0bb6 0x2782049c6e10daa) (w 0x24c33b40c58ac6 0x6460bf8a388127 0x296a19ac3270999 0x125619184170166)) (q (w 0x176e05b80af13e5 0x194e26283490fe1 0x27fa34cc31b15bd 0x64c0c046cd8212) (w 0x1b6e2b086a28daf 0x1b4c407c0d314f1 0x11aa479c6770876 0xe341c884090d9a))) (q (q (w 0x217c48d847706b2 0x63c36880931592 0x1b4a366c6cf0db2 0x264636680c5818a) (w 0x2b2442f8ac7088d 0x18ba4f0c6cf0db2 0xe44033844f11e6 0xf6c23548f386b2)) (q (w 0x21c005804d13ff 0xe444798457026e 0xc1c23b8359141e 0x217c366899113c2) (w 0x63c36880931592 0x22a2366c6cf0db2 0xe341b580670196 0x2b2442f83190726)))) (q (q (q (w 0x1b3c36c818f0da2 0xdae0498477088e 0x217c36684a7018a 0x1b4436786d91592) (w 0x294a062c093031e 0x1b4c2b186dd1596 0x11dc22380c506d6 0x2b2442f86cd094e)) (q (w 0x1b640c786d10126 0x1042049c6e10d9e 0xdd429b40c58632 0x8ac533418f8626) (w 0x111e2d786e486d7 0x137c26246cd8126 0x19dc036880e8dbb 0x4ec369862f0c1a))) (q (q (w 0x1b8c365843b089e 0x1b5437285ab0b62 0x183604986d10d9a 0x16bc36a88f31365) (w 0x24c37286d90d9e 0xea44d9462f8c1a 0x19dc22386d48cef 0x24c36c86cf0c5e)) (q (w 0x16ac372460d8c1a 0x24c306862f8dc6 0x1b444f786c88c1b 0x16bc36a85b10d96) (w 0x162a364c0930dca 0x2c2c36f46cd852e 0x11d423b86e50b5a 0x1b5436c86cf094e))))) (q (q (q (q (w 0x16b437246cf888e 0x1b5436783b50dbe 0x1834364862f088e 0xfbc2fa40938126) (w 0x18364598092888f 0x155a317c1ed05d5 0x1b3e2c286c987d6 0x14aa368c2430b09)) (q (w 0x23f2295c5a50b36 0x52a36ac5a10b36 0x105a36cc0270166 0x146437746df864a) (w 0xc8c40e46e58df2 0x10f420b480f9036 0x207613f86fe9037 0xc9420b83e10ff1))) (q (q (w 0x143c4d448a9932a 0x26460fa82e091e7 0x26a6086810f0001 0x9e613c82b505bd) (w 0x27860f781f10b89 0x11fe240847f0625 0x7c40a94481894e 0x68c2c549ef83de)) (q (w 0x1a6a529c9e3033e 0x299e37a8011001a 0x1be42878a7b0df5 0x29e61a18349060e) (w 0x1b5e01181df0dad 0x143c26486fb0a7a 0x1bdc37686f90956 0x1bbc1c986f90a2e)))) (q (q (q (w 0x1952552c6f90a32 0x7340e5811d125a 0x1c0448c86e70a96 0xc4c1f483ed08d2) (w 0x133c36b853b06da 0xe3453c85970dea 0x1bfc28c86ef0726 0x143c37d8aa509be)) (q (w 0x1bf437c85170dee 0x24b637986ed0956 0x246405d8161045d 0xfb41f0846901e6) (w 0xdb4189844d1236 0x24b426786d70a76 0x29e437a86ed0956 0x145c37b850f0df6))) (q (q (w 0x146c36380850d36 0x1bbc1c9838d0092 0x299a1f6c6f90a32 0x230c4a64469800e) (w 0x1f603e81e8925b 0x208a533c21303cd 0x81c0f34aa583e6 0x106c2d1849a95bf)) (q (w 0xe5c2cb83b50de6 0x143c37d85190dde 0xe521f6c3ed0df2 0x29b43744ae78106) (w 0x1954380821108e6 0x11ac025811303ce 0xeac379831307c2 0x29e42d1841b076a))))))))) (q (q (q (q (q (q (q (q (w 0x1bd404183910f9a 0x143c37c4a6d8dda 0x29b65368af98df6 0x2c0e4bd818503d5) (w 0x1be2536c35f14d9 0x29b653686c70a36 0x34c32a812d0c61 0x169409281270216)) (q (w 0x13d42c74b118b46 0xc8c58886f089eb 0x1b9c1f685170dee 0xed41c880670cf2) (w 0x2c4637c850f0df6 0x7aa4dac3e91369 0x130c58cc1e91276 0xe2c1ac8b1b94f6))) (q (q (w 0x29b41f683b51622 0x143c37d851b0d8e 0x2c4637c85170dee 0x1bec28d8b1b0d8d) (w 0x1be428b86f70a1e 0xfb41c2838b14da 0x1b5c2634b1b86b2 0xeac26f8391104a)) (q (w 0x29e437a831308a6 0x2c44191850f0df6 0x145c37b8b1b0956 0x2c7637683ed0df2) (w 0x11ac0888a070ca9 0x2c6c3808b1d07c2 0x1a6c2d185970836 0x1be428b86f7064e)))) (q (q (q (w 0x2c443798a6d07da 0x1f34542845294db 0x1bb45888a6d07d2 0x143c37d8a790dea) (w 0x1be428b86f70646 0x84c0f443ed87da 0x29b60b984c688a7 0x11a21f6c3ed0dc9)) (q (w 0x16f42d444698dea 0xaf415d846894f3 0x2c6e0cc81849623 0x7921a9c35309f5) (w 0xacc4984b1d82e6 0x169c2cc82de963f 0x2c8e2d382a49643 0x13441d589590d21))) (q (q (w 0x133430489750626 0x1fc04283d31052 0x1ab450980210046 0x21641918395008a) (w 0x256c2ea88d90bb6 0xe422edc4890d02 0x2a644684959810e 0x106c56e86950fe2)) (q (w 0x1a444ad83850822 0x175446c831307a6 0x1a0425586930d2e 0x176c3f188d08fe3) (w 0x2b742358695124a 0x23642cc841b0f9a 0x2c9634386810baa 0x243c4b3828b0305))))) (q (q (q (q (w 0x1ab4089864f122e 0x15241f7846b015e 0x134c34a86a10b16 0x234446a8a7709a2) (w 0x284c592841514b6 0x25dc34985010fe2 0x1a441e986970cf6 0xeb41d983b90626)) (q (w 0x175446c8599072e 0x1fc6343868112b6 0x243e23580af0d59 0x1a841c883ef00f6) (w 0x28344ad885911b2 0x29da592c5d5082a 0x16644928a4d0926 0x1404349869509a6))) (q (q (w 0x2344343849392ee 0x17543f8895b10b2 0x1a5c3f88b250d22 0x2c9634088d90626) (w 0x1a1c5928add0925 0x1fc44ad885911a2 0x1a0434b86910baa 0xacc327449391b2)) (q (w 0x6b435689350222 0x424507804d0cf6 0x24d64ad846b12ee 0x166433d8b1f12ed) (w 0x24d4236847d0c9e 0x1a5c24987df12ea 0x1fc4348868111b2 0x256c2ea818712b6)))) (q (q (q (w 0x6b427c41878fe2 0xe4249ac4ff0927 0x2c7e3f8895b00f6 0x2c96192807f071d) (w 0x11ac4f488d51405 0x2164468859f0b46 0x17544ad838d062a 0x182c4bb4b2791b2)) (q (w 0x44433d864f1653 0x25d434b8b270212 0xf640c383910102 0x61e2ea87f112b6) (w 0x2c940c38b1f0d59 0x61e3f8895b0baa 0x2c7e192807f0725 0x2c4e2cf85a31625))) (q (q (w 0xe4c19188d111aa 0x2c962ea895b0fe2 0x1a944908169099d 0x2b1c34084ab0cf6) (w 0x2044ba806712ee 0xd64340841115ba 0xf64592838b11b2 0x17543f88b1f0d5a)) (q (w 0x24864ad818706be 0x1ab2592c16903ad 0x2cae2ea80e901d6 0xc8c46888d509ed) (w 0x1a5c4ad83510baa 0x61c4bb89210d22 0x1a5454c8692965b 0xf64208841b15ba)))))) (q (q (q (q (q (w 0x2c7c3564b2f8d02 0x1fc42ea88d9165e 0x61c4ad835f06b2 0x2cb434b89210d22) (w 0x2b742558652965f 0x236458f86ad092a 0x234258fc95b0baa 0x24845968b1f165e)) (q (w 0x1fc40c3835906be 0x1a920c3c68112b6 0x284c48747f1958e 0x245a487c95b0baa) (w 0x1a4c46a867b124a 0x2b7420c8b2b12ce 0x1a0446c85d50822 0x1f34022846a9243))) (q (q (w 0x284e1af838d072a 0x1a044ad88d91242 0x243a490c5d50822 0xe34509890f8f9a) (w 0x104420c892106b2 0x1a044ad85d511b2 0x12761cb849c9243 0x14ec1bc81c500c5)) (q (w 0x2b1c27f87fa958f 0x11cc4988691093a 0x12762cc864f0566 0x2b744a9c92512a5) (w 0x19ec349864f093a 0x1a0446c846b0222 0x25dc34b81870d0e 0x106c4ad83250d5a)))) (q (q (q (w 0x1a4224ec5d51242 0x19ec159893114a2 0xc4c327837511aa 0x11b44db83e908fa) (w 0x168c2cc840d093a 0x1a5c34088d90b3e 0x248418c831512ee 0x249224ec95b0baa)) (q (w 0x8ac48b8549135e 0x259c34988d50cf6 0x127420a80cb1656 0x12762ea859f0b4e) (w 0x254c48bcae90b05 0x168c20684bd09a2 0x193c18a86970b3e 0x17544ad831908fa))) (q (q (w 0x1a4c343868111b2 0x2c9c348495391aa 0xacc4a989b71262 0x25dc34b85990cf6) (w 0xc6423e864f08da 0x23642ea895b1242 0x25d24a9c4630d02 0x13040b481eb0c16)) (q (w 0x19ec18a859f0b46 0x11446a864f0d2e 0x11ac08481130096 0x24844bb849d12a6) (w 0x254e589895a893b 0x23544a984f70d21 0x12741a883850716 0x25dc34b895b1242))))) (q (q (q (q (w 0x247456886a0893b 0x167c49285429243 0x168c2cc852692a7 0x153c2a68854935f) (w 0x168c27c85430356 0x21435641ab8b3e 0x13540d5454d8106 0xc4c1b189af09ae)) (q (w 0x19fc339868111b2 0x140433d83d30d12 0x18241d389770d2e 0x23543488687030e) (w 0x12741e785d50d26 0x10fc52c838c830f 0x23644a981870632 0x235434983cf12b6))) (q (q (w 0x61e24e84650baa 0xfc4ba893506f1 0xe4450786ad0106 0x61c58683130756) (w 0x168c22e84650cf6 0x25dc340895b11b2 0x127446a83d307b2 0x1b6420b41878baa)) (q (w 0x24942bc41ab8822 0x6ac20d8add0d2a 0x12ac26284cf09a2 0x23642cf85990d26) (w 0x61c34683230d02 0x256c1af83590baa 0x1ab41ec846a893b 0x23640d580230f9a)))) (q (q (q (w 0xc8c1ca88590d02 0x12742ed895b0baa 0x135634381870d1a 0x135426bc4ab099d) (w 0x1a344ad83230d02 0x135a26ac5d5030e 0x1a342ea83230d02 0x25da2a7c95b030e)) (q (w 0x168c2d3867b123e 0x1354041897500ce 0x1754191849d072a 0x5a44ad81870d1a) (w 0x94c26741878a9e 0x1e3413a84ab04a7 0x169c21b843512c6 0x2cac4b380cb0b3e))) (q (q (w 0x1d041918a5b1426 0x27cc46c81870912 0x216221bc95b0baa 0xd241898359121e) (w 0x284c21b84ab098a 0x236419189f314b6 0x12243a0895b0baa 0x243c1c64437830e)) (q (w 0x17542088a130832 0x256c0c384890e82 0x8ac386449d91b2 0x32c2cf85a704a2) (w 0x259c56e878d04ea 0x258c20c8a131656 0x256c24e83590882 0x61c244874111b2))))))) (q (q (q (q (q (q (w 0x12243c585d50822 0x168c406449d830e 0x6b427e44d58b3e 0x444594866289fb) (w 0x1224386878f0212 0xe14352454f830e 0x14cc0e081e68bb7 0x81c46f45339232)) (q (w 0x276c0c1467382b6 0x79c12f887d04ce 0x14cc33981b51606 0x25d415986b10712) (w 0x2d4088854f0cc6 0x29343c485db08d6 0x2b741f4878d0a96 0x23642d384150836))) (q (q (w 0xc343c583190e82 0xc94356843711a2 0x1e3c2ea895b093a 0x14ce0c384890e1a) (w 0x9422a7c54b14c9 0x29222edc59f0b4e 0x153c3c685db04ce 0x103459589670456)) (q (w 0x1e3c38685330196 0x127418a859f0b46 0x61c244878b0baa 0x14ce21b88d111aa) (w 0x11ee236847b1255 0xc542cf85a31491 0x127421b88d111aa 0x2a722a7c5d5086a)))) (q (q (q (w 0x24a22edc2b30b32 0x25d40c181ad00d6 0x66c0068207042e 0x186c2c784ff0a72) (w 0xacc2ed87890772 0x11ac089804d0cc6 0x160c48b85490aaa 0x153c21a878f0b32)) (q (w 0x12242ea895b06be 0x25dc29988d9030e 0xc542cf85a31406 0x127421b88d111aa) (w 0x12242cc847a8a9f 0x261a23dc54b030e 0x7ac2f4897506aa 0x130426c81691102))) (q (q (w 0xdec2cf85a3097a 0x12243c0873f12b6 0x16442c78367030e 0x12c08986630566) (w 0x152c23d846b008a 0x1e3c386854f0f1a 0x2354299803906be 0x10dc468859912ee)) (q (w 0x1e2c4ad849d062a 0xd561ee81870912 0x259a1b3c5a710d5 0xd9c26a847b92aa) (w 0x234446a878b062a 0x1e3c38682b3086e 0xd9e0c38489093a 0x11ac08981110d59))))) (q (q (q (q (w 0xc4c1ac832508fa 0x175424e831906aa 0x61c244874111b2 0x1f6425e44d592b6) (w 0x1e241b3840d1242 0x235418a859f0b46 0x198c085843711a2 0xc641aa870d09aa)) (q (w 0x23642ea895b093a 0x11ea1b3c1870912 0x2d4235447b9656 0x13440b489e904ca) (w 0x25544b384bd0982 0x25d404186ad08f6 0xd9c1d583911652 0x1354331810b0566))) (q (q (w 0xd643c788d50e1a 0xc643c583550626 0x168c24e8315064a 0x256c2ea88d90b3e) (w 0x23440c384890e82 0x15343fc4355886e 0x12243a0895b11b2 0x10241e983d9030e)) (q (w 0x1e3a1b3c3550baa 0x1f1c1cb843791e6 0x16641af807b071a 0x25dc1b3840912b6) (w 0x17541aa81870912 0x25dc2cc843688f7 0x61c24483670f8e 0xe5c232838c86cf)))) (q (q (q (w 0x11ec356807f06ce 0xd5420483d912b6 0x256c46c87f90baa 0xf4c0c384890e82) (w 0xd9e1aa85d50812 0x234446a85a312f9 0x12ac18984db0692 0xd441ac87f712ee)) (q (w 0x23641e983670f12 0x61c244874112b6 0x20b223dc3550baa 0x1e2423d838d161a) (w 0x256c46c840906ce 0xf4c0c384890e82 0x25da1b3c5d506aa 0x1ab404187c7086e))) (q (q (w 0x166420b83950042 0xd9c2ea835507b2 0xeac3c483ad072e 0x10de0c3848912b6) (w 0x1e3c3ec8501135d 0xd541e988d91242 0x61c24487890baa 0xeac21b832312ee)) (q (w 0xc4c1b3895b072e 0x23642ea835507a6 0x10de0c384890e82 0x235427f84930e19) (w 0xfc4ba837912ee 0xe4435688d10106 0xc4c21b85cd10b2 0x1d044ad88d90b46)))))) (q (q (q (q (q (w 0x17541aa83d307b2 0xfe1b381870912 0x25dc38681ad12d1 0xecc356808312ea) (w 0xe343c480670042 0xc645868417072a 0x61c244895b007e 0xd9c2ea835507b2)) (q (w 0xfc2328354807f 0x61e0d68928807f 0xfe1aa845d007d 0x53a1aac26f05bd) (w 0x56c0da43678162 0x12c58c8b03030a 0x12a426044379606 0xe4c56c841688f7))) (q (q (w 0x105419e832c893b 0x13561ec84c18832 0x11aa299c1ff1045 0x5e458c454d86c2) (w 0x17560bd82628a9f 0x9522edc37108d5 0x52c0f545e982d2 0x70429c4689829a)) (q (w 0x133c0cc81808d5b 0xf8420b4181898a 0x133a39fc325132a 0xa0411847818652) (w 0x133a416c26504c6 0xc8c0c048558646 0x167c2d1847a8303 0x8c412f447b82d6)))) (q (q (q (w 0x2b5446e815d032a 0x23460fa884490d7 0x248246ac1f70c21 0x23ac3d148d98632) (w 0x24a61b883cc921f 0x12bc2588afb0f25 0x26ac24e89f29257 0xcfc20b449d8646)) (q (w 0x1bc0eb49538692 0x256e2cf854692ab 0x258e435802315a9 0x259e0118025099d) (w 0x10524b4c1f503a9 0x166442249758172 0x255e115895692ef 0x26124bec2b913b5))) (q (q (w 0xcfc1c9431d863a 0x131a4c2c3b114f6 0x19c0eb498789be 0x24de06a8936935f) (w 0x22ba532c59f1515 0xcf44574a8b867e 0x2b4654d858a958f 0x144c2dd83a10fd1)) (q (w 0x1bc03b86088fd3 0x1a0c035861695b3 0x22dc0494ad995b2 0xfc21d886495d3) (w 0x2c7e18b83809627 0x49a593c3a10a59 0x16e455d4b2980ee 0x1a0c085865e9577))))) (q (q (q (q (w 0x42c3354b2b8e12 0x1efa596c7150d22 0x16b42934b2f8b76 0x1c8403b867c8a4f) (w 0x1c0c09c870c9663 0x83c3984b338c66 0x1c2f94b358c46 0x1a59bc79f001a)) (q (w 0x2cda59cc2090406 0x1ae259dc2090406 0x4235cc2090406 0x1c34e4b3d8e1e) (w 0x2cf659e870f001a 0x19e2166c469059a 0x52c0f24847908e 0x59c0068007029a))) (q (q (w 0x7940228a92967f 0xb443734a9383ce 0xa245a0c84705aa 0x2cfe0088b3e9687) (w 0x1a2c003800d0bc5 0x12fa5a2c68b0022 0x24942bd44bf91a6 0x16842cd857a968f)) (q (w 0x2d0c436867a9693 0x2d3600888509697 0x268e2d0859b1345 0x2d325a7c3a114ed) (w 0x2d363948007001a 0x21b45a582cb0e05 0xdcc48c4b439686 0x1c0a5a5c5390a7a)))) (q (q (q (w 0xb2167c6cb059e 0x2ae4195402d864e 0x66c0ca81e48657 0x268e2a589a296a3) (w 0x2d4e1cf83a70ed1 0xe025aac17903d5 0x2d5e18b85a70b4a 0x2d66337842f0c51)) (q (w 0x13c2167c821059d 0x248c29e482192a6 0x2d7605c823096b7 0x10625afc3d913e5) (w 0x244438a4b618712 0x2d960bc8ad496c7 0x9925b3c54b0e2d 0x10bc36a4b6982f2))) (q (q (w 0x14042cd858e8dab 0x2db6280868e96d7 0x2dbe20a8a0d01d9 0x259c5b8c17d03d1) (w 0xef41e1831296e7 0x8401381e896eb 0x24c0bd868c96ef 0x168c2d2851b0a2e)) (q (w 0x161c1a48a4496f3 0xc245234b7b8b0a 0x291e5bd855707d6 0x20225bec5150a59) (w 0x20262b786851106 0x270a441c30d0791 0x6d25bfc68b0d02 0x2d445c0c1e9008e)))))))) (q (q (q (q (q (q (q (w 0x2d460cd819502b6 0x2e0e28f81f50825 0x2b2a5c2c41910c9 0x2e1e18483011246) (w 0x129a5c4c4df0a71 0xf141894b8b9246 0x20c0428366971b 0x2e3e0f4825d04c6)) (q (w 0x1a4a5c8c3e510bd 0x140453b4b939552 0x2e5e2b084bc972b 0x13ca5ccc5ad1091) (w 0x2e6e2c081a10692 0x14a25cec5150b51 0x97c58d4b9f83ee 0xe425d0c0050166))) (q (q (w 0x1a525d1c3b70102 0x2e9620d84210b16 0xafe15f81610581 0x22943c785b50f89) (w 0x268442587248583 0x2296145825c9097 0x268638c84250c65 0x13ca5d3c02b0355)) (q (w 0x109431f4ba9868a 0x108c3c64bab8842 0x18f25d5cbab0c96 0x2d725d6c771085e) (w 0xfbc2ab4b5d847a 0x13bc29a81e6975f 0xc341e54bb1868a 0x247425383cb8612)))) (q (q (q (w 0x2eb43be4bb3922e 0x8f412e4bad9756 0x10545ae825e976b 0x2ee61458a63176f) (w 0x79a5ddc88b1085 0x12c022813f041e 0x3ac07485e30226 0x1a141458a63176e)) (q (w 0x106c21784230d2a 0x238a5dec62b0d0e 0x4525dfc25f016a 0x2efc05780ef0006) (w 0x109434a828b14c6 0x2efe315841b0d0a 0x11dc208833f0625 0x117e25389b908be))) (q (q (w 0x2ec40b7820903c5 0x12c022845f117a 0x2edc07580e90bc6 0x1a041458a63144e) (w 0xe5c53b445f8d16 0x1a5c34784a70a02 0x84434884d308c6 0x134c424868e88c7)) (q (w 0x1a3423181e69093 0x1a540258045117a 0x3a405b841488c7 0x2efc22f8463022a) (w 0x166c20d8bbd0266 0x2de4368b4105a2 0x283422fc0e90bc5 0x3ac4164463882a))))) (q (q (q (q (w 0x118c1ec85e302f2 0x2e5c269869088c7 0x1a3422e88d31716 0x105c416831502f6) (w 0x2c34a868b0d02 0x20b634983d308c6 0x2e2c1cb88490d21 0x1a0422e8697094e)) (q (w 0x5ec34683d30d16 0x249446985429093 0xb4434983cf0b42 0x150c26b868c8a87) (w 0x166c416840f1092 0xb4434a86810b4a 0x11dc1ae846a89af 0x134c2808b4e8a87))) (q (q (w 0x29ec34686830d22 0xcec18f833f0632 0x7aa416c68f0d2e 0x11d4235804f0092) (w 0x1a2c340882d0626 0x4ec30486950a86 0x11d41af846a9093 0x5ec41683131436)) (q (w 0x135c20885431092 0x1a1c09d860908c6 0x1a54212842f0d0a 0x21b45a0859b0836) (w 0x18ac3458681016e 0x12fc34640b785a2 0x16942d0816902f6 0x2c4471446385a2)))) (q (q (q (w 0xa2c231826304ba 0x118e51384d114c6 0x12fe208833f1435 0x2d0420d8463016d) (w 0x108c32240b790da 0x108c3c544d78f0e 0x2584304482d8c92 0xbac34881ed041e)) (q (w 0x11c0f24849912e 0x26e6058823092c3 0xcb253bc26304ba 0x2dc4594b4f8712) (w 0x108420b8684816f 0xd341a08a270d2a 0x3f420d81390d0e 0xb4442382c50cfa))) (q (q (w 0x5e401a4341816e 0x3f41a0826302de 0x19f445981351686 0xb4442380b7058a) (w 0x108420a86848683 0xf9c1f98a630d2a 0x106c12f810711ae 0xaac4a68696976f)) (q (w 0x134453188490a92 0x1a142108ba50d2a 0x193c1a08bb701ce 0x106c09c86870256) (w 0x2dc5a185a50b36 0xb14168867d108e 0xaec5a240b79166 0x25840f44341857a)))))) (q (q (q (q (q (w 0xed41e38ad8908f 0xc5c46984bc9093 0x13441b6832f0d06 0x112c10888250a76) (w 0x159c34589b30776 0x145c340843b0d0a 0x1a12197c68d0d1e 0x16c4346843b143a)) (q (w 0x1a5c197867d10da 0xcbe346868f0a2e 0x25860ce819903d1 0x2e965458bb10725) (w 0x2d2a4c2c3071309 0xcfc2c54bb189d6 0xc5c5354bb78822 0x12c422a8582977b))) (q (q (w 0x2efe18584b50622 0x2f0637d839d0ddd 0x182a5e1c3a716f9 0x42c1524bc58216) (w 0x1bba5e4c2b3178f 0x146c2d44bcb80ee 0x207e28d881e979b 0x1b62255c2fd0955)) (q (w 0x12cc28646d985f6 0x29162588a448a1b 0x23ca411c5b11045 0x16ac49748f38b5a) (w 0x24c62d68930925f 0x2bb25b4c0eb16d1 0xfc3064aed8616 0x9e62d58278979f)))) (q (q (q (w 0x173a543c48d150d 0x144c59345cf8b72 0x2e0e2d98b82964f 0x20525dbc43f176d) (w 0x121433a48158012 0x132e21184ca8ceb 0x25a2299c5bb0a65 0x23ac5bd49698592)) (q (w 0x2ec60ad8bb096f7 0x27b25e8c5ab13a1 0xc1c45f49ed82c6 0x2f4e2d88590917f) (w 0x25325eac5ad0a59 0xb240ea494d8b5e 0x29861638a6097af 0x22a2509c00f1425))) (q (q (w 0xb142d448a98012 0x2f6e24689f897b3 0x126a5ccc50f1731 0xb244024bdd8b6a) (w 0x25062db8940900b 0x2bca129c55f04a5 0x1407942c5858a 0xb5454340f181e2)) (q (w 0x173e24385ce81e7 0x244a249c51b0925 0x146453a49138b66 0x121e2438aba94eb) (w 0x19ca543c5b11549 0x16bc567467382c6 0x2aee2d88bd8954b 0x2e92402c5bb1009))))) (q (q (q (q (w 0x16f41624af392f6 0x24f62de893c858b 0x4525d2cb651681 0x1c4a5ecc003000a) (w 0x1f425efc7110a2e 0x160429c47d18a22 0x2f8e48282ea97c3 0x2f9601584c31635)) (q (w 0x12c40e58b3f10f5 0x281a43dc53d0a76 0x189a5f3c5a70b36 0x197a5f4c76f073e) (w 0x6d25f5c607073e 0x2dc5f34bed8382 0x7944238bec97df 0xa2c2bf869497db))) (q (q (w 0xd045f8c2eb04ce 0x16842cd8bed02de 0x13444598b41016e 0xb4434b8bef0c9e) (w 0x2fd614082ea97e7 0xd063458341167e 0xe5c29d8bf30a79 0x2fe6545838c97ef)) (q (w 0x2fee1438281167d 0x24625fec9b314c5 0xcbc2784bff860e 0x72c48c83071456) (w 0x16842cd8bf1065f 0xb4426880b70b4e 0x22cc5f6817b02de 0x2fdc5f8c6871682)))) (q (q (q (w 0xe5c29d853d05a2 0x16842024bf790da 0x8e412f4c018b4e 0x300e5fd8b3f05d6) (w 0x7044bc8a9511bd 0x5ec47281e702c6 0x2a943bf4c0583d2 0x2372603c6610ee2)) (q (w 0x14e2604c231000a 0x133a605c4b10966 0xc5c3d84c0d8956 0x2fdc5ab4c0f8ede) (w 0x1a2c5fd8c0500ce 0x2d0443688b305a2 0x22404c853a96af 0x5ec0f288470382))) (q (q (w 0x1a0c5ab868d1823 0xb443458bfb180a 0x2d5e5a0886d1166 0x14ec2558389099d) (w 0x304e0bd81e50382 0x202460ac9250d25 0x1a542cd83b50d0e 0x14f45f98bf09013)) (q (w 0x2d5c60988df1012 0x301414382670d0a 0x22cc168868b17f6 0x6aa404cb4110da) (w 0xe244a7841907c2 0x237c410853d17da 0x1a2c041888d1826 0x4ec5f9868696af))))))) (q (q (q (q (q (q (w 0x21b41688099151a 0xf04196841697e3 0x20a41e44bf39236 0x3c410853d17e6) (w 0x237c2848bf10112 0x2fec602880916ae 0x21b445982870d16 0x2d5c60882d11682)) (q (w 0x2fec60282871012 0x21b445982d10d16 0x263429c48099682 0x2d5e0f281c1131b) (w 0x16842cd880902f2 0x2fec1338695016e 0x21b445982d10d16 0x9645ab48099682))) (q (q (w 0x166c1338bfb1012 0x21b45a080b70b42 0xb4434a88b30d16 0x6f442e86729013) (w 0x5bc46f485d8396 0x841314b5782f6 0x2e065c081e497e3 0x2d5e42e868b16ae)) (q (w 0x304634989250b1d 0x1a5a5ffcbff09e1 0xaac5ab84ff1822 0x2d042cd880905d6) (w 0x202645982d110da 0x202445984a508c5 0x1a1a231c86d1682 0x169c2cd84630936)))) (q (q (q (w 0x118e1688bf7016e 0x193c5f7832f0d0d 0x137c0e583410d2e 0x169c29e853b09d6) (w 0xa2c17588b305a2 0x118c4368b411012 0x2fc405885e2865f 0x211c1a0c26304ba)) (q (w 0x5ec5bd446383d2 0x5ec1218a469013 0x243c45984631012 0xb44436828b152a) (w 0x118e5a0856f065e 0x2d5e00681670295 0x13ca5f7c04b1525 0x12ac279c4c71572))) (q (q (w 0x98c608c28717ef 0x2d044368463065e 0xd9c608825c982f 0x7a44238c170042) (w 0x118c1978b411192 0x20ac3464c1190da 0x16842cd86910d2a 0x118c19780b705a2)) (q (w 0xb441a08c1104ce 0xd0642381e91682 0x20ae343813b0c11 0xacc4a6c54b1299) (w 0x29341688c149823 0x1a541978691016e 0xd040bd868d08c6 0xcbe45982d11682))))) (q (q (q (q (w 0x13121a0c1ed11e5 0x137c2c244638956 0x21b41078608982b 0x22cc19782d1074e) (w 0x186c1d0875e982f 0xd7c2a785e29833 0x20c2f14c1b8722 0x306e60d8c1d810a)) (q (w 0xb4434a89251499 0x166c29440b7816e 0x1a5c28081ed0b4a 0x307e168832f0d1e) (w 0x97401381df151d 0x289c11e844b04be 0x307a547c2810b0a 0x12dc05b8a8f09a2))) (q (q (w 0x80c5a283971682 0x305c34386930412 0x83c30483a10d06 0xb44459832f10da) (w 0x19440148366816f 0x2ae426788c904c6 0x2dc346817b139e 0x1a2c1cb85230956)) (q (w 0x8241018b450502 0x18241d086831682 0x22cc197886d041e 0x21449940b785a2) (w 0x2de1fb80b69267 0x178c1c8835b134d 0x98c43e81df02f2 0x80c5a282810d16)))) (q (q (q (w 0x3a460d487d8412 0x1a0c05b868510fa 0x1a1c10786090742 0xb441cb8c1710da) (w 0x2de459832f1682 0x97a43ec22d04b9 0x131a4d3c585047a 0x2db24e7c17b0956)) (q (w 0x7b434b852b05a2 0x2de168832f016e 0x1f02295c17b17ed 0x1a22547c7ad09a6) (w 0x2ce40068b458022 0x2ce6101820902ce 0x1c00680110bf9 0xcac2674b6d8f46))) (q (q (w 0x2fde51982268657 0x1dfa60bc15d14ed 0x29ea60dc77b0a96 0x21b260fc53706ee) (w 0xcbc45980b712e2 0x8404440b785a2 0x3b2168c1e9108e 0x2dc33d432f815e)) (q (w 0x9740b78b3c90db 0x2dc17282bb057a 0x9645f6898c92e3 0x2a5444b871904ce) (w 0x8442d0859b12e2 0x3a438584230162 0x25c605b80df0c66 0x195c05b8be70e35)))))) (q (q (q (q (w 0x1c2c386842312e2 0x2dc06f80e90c66 0x26365f6853a92e3 0xdb448c4c218422) (w 0x72c18b870910c2 0x1c4454588971802 0x14ec610817b04b2 0x8445bb80cb0a7a)) (q (w 0x225a611c0b70e16 0x23945fd8b3d0486 0x248c04483f5180a 0x2dc1da84a3094a) (w 0xfd609d82111816 0x225c2c3824310f5 0x5bc12c841b1342 0x25c41fa8c211846))) (q (q (w 0x2dc07480df0e16 0x4c1088b77039e 0x2d0405580b30016 0x964423869c87eb) (w 0x25c61088b77016e 0x169c2cd8acf0e19 0x12fa610c0b70cae 0x248c0778bfd07ca)) (q (w 0x308409c83bb094a 0xe5c007808302f6 0x1a7438d81e50a72 0x6f40e582bd10f6) (w 0x5840ad8c0510ba 0x2ddc60581cf016e 0xfd44b888970422 0xcb41e984109843)))) (q (q (w 0xf041da84a51246 0x2ffc21d8a629847 0x3bc611853d0a76 0x5ec0078c0b0272) (w 0x211c0b78b3d0486 0x30841088b770d3a 0x2dc1fa8971112e 0x30961a680369847)) (q (w 0x13c4189843514c5 0x30940518345077e 0x1e40f380411696 0x2ddc60580ef027e) (w 0x211c0bd816f001e 0xc278422 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,69823103782471361639809159),(31,1835103),(38,114363102093451),(62,792729752825897095),(73,95663820357678),(84,102158585711518345987801172),(91,516155),(98,972895731106570441),(120,117659959230615),(121,47832447049742),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,14905419600110310195234),(170,873791246241448070),(171,873793445264703622),(172,873797843311214726),(179,107214464712872),(182,10847144907794660253702),(192,69823804979453883109982342),(193,12885680192),(194,1035927981128999046),(195,32342270848831749764554766),(199,596757225045801650684908077250),(200,1040455772629557383),(207,109413823348873),(210,70124486732194071539032209),(213,7969961822627082592394),(215,2150183021712667094620374800023562),(217,11678351531),(218,11544125578),(253,123616834470152191827386402),(256,2271877479334687806636249575604240),(279,12215287987),(280,12081062034),(281,12215279762),(297,571996609764109536384279568406),(316,563016478237376565),(342,4722659250934244573213),(347,1012672734756945604285477224482),(351,12886450332),(352,16644833409),(354,5050916748228279694519476251271227),(358,819754099772031039),(359,12886327359),(360,7600851288121161212048),(383,14794739153262386675778),(398,1085481323139809415),(405,8523413693231168536710),(406,1035941177416278150),(407,819740354534367366),(410,1044962121035858055),(416,797205861105492048),(425,4058770143805031686186),(426,4722659250934311739417),(427,1486246156249423882),(432,113263389532298),(435,873796744135131270),(437,4353949547791886106646),(485,1080981022584717456),(488,616564265785070719723181228206),(490,972895731307430035),(493,117661972979858),(502,119309226336310),(506,8892199934473488457791),(510,35063091947850996377903154),(521,38690090848701209583083568),(539,8486322025256245641350),(544,8412692696941886718105),(547,16443482301),(550,8412728726838417309849),(553,1085463728604979342),(559,7932924193449306013726),(561,15571148998),(564,819754099772031030),(573,34760565381075355736399919),(574,1026942224498704541),(575,8412728729037172129949),(576,68917073725758914401157277),(579,62128917250127),(585,486447590205251631),(586,1040450275608486035),(590,8523422700980246069390),(597,227),(598,13282155690358707970088),(607,70428415467721786926940354),(608,8486470663288824971398),(613,4353868498392762802201),(618,8486470661086043594886),(619,1008889886528970839),(621,1085494518957662409),(622,13282196222757367775272),(631,1080992019110232232),(632,1117020816129196200),(633,9150666051479267508390),(634,38690238436165147829960747),(635,563012083009732682),(638,4058765635257266298927),(645,16108069036),(646,15906611372),(659,4612194985665668907088),(661,9150666051476381884584),(665,563012080190840849),(673,1013425378637856907),(675,4612231018861203963954),(678,8117513261617339646090),(679,824254948606820487),(683,16443408564),(694,117572463712091412198244406),(699,38690238458672699398389817),(735,14351864145614343323654),(736,8486466158039661658246),(737,14942159955973048975366),(738,14315123789751604543522),(739,15089887040847405711394),(741,3186967),(742,972895730972352647),(743,62128917282895),(744,68915893012521213693763723),(745,123314861355260900778098742),(746,1040432681274695830),(748,75264155639668449299849369),(749,945870834471878810),(750,80273610948675),(751,2028448957264014187361744988487686),(752,14942313105852063088706),(753,80273610948638),(754,1035908187906162790),(755,15052993570294320398402),(756,6161743979463571816470),(758,3187027),(761,80273610948722),(762,16443408573),(764,1080944184179867760),(765,702641815480746012),(766,1116972981198831736),(767,80273610948714),(768,136355079839911),(769,47832447049754),(773,4612167936026263920666),(774,11677712430),(778,508960089509019662),(790,684627416971264024),(791,106115490054193),(808,64685206127272410331078795),(809,74962256293719262833090758),(814,544965794837291033),(825,9150670557827942441133),(826,436896997308817433),(827,75264044999737504878420162),(836,7158124910807975280774),(844,1121523315976560841),(845,819735405792378934),(846,80273610948666),(848,75264635363109006095352008),(849,4722897966456460001342),(850,74962293182703809416749256),(852,927821796849270862),(853,963869287847886934),(854,1085495065357689003),(856,74962293182703809416757448),(858,1035923583082487945),(860,564559297937638673671957897362),(862,1085489020191482032),(864,1035943925054292115),(866,98967590600828),(868,16443449524),(870,1121523865061171369),(871,1121523865128206516),(872,1121523863249158325),(874,37783396492990287110930457),(875,100067437764751),(876,116009685147786),(877,4722884455657577889854),(878,1121528813870399686),(879,972895730904776839),(882,113261912383542),(927,968391031765778567),(960,1040455773166289031),(995,8264925050529462878257),(996,864786795631353905),(997,126457662546031),(998,1026942225639678146),(999,113813011112078),(1000,544997684231815238),(1001,131956831797359),(1002,4722659250934043238417),(1003,35667370426252419142180911),(1004,9150621011627119288416),(1005,9150621011629736509529),(1006,9150666047626010296409),(1007,932357836364963985),(1008,4722875425365827190801),(1009,4722911482203815600216),(1010,4722911454162846089241),(1011,436897547735801887),(1012,508963937799643153),(1013,423374101181284366),(1014,8855473062466563088465),(1015,4722897969754994884670),(1016,614091105752709611690147807435),(1017,4722911482203211235383),(1018,9039931532844889342146),(1019,1026940026280878283),(1020,68916778559838786648817806),(1021,563009333425307708),(1022,8412670175645416308881),(1023,68916594069877852527411339),(1024,33249260347934903160397866),(1025,941322697374941272),(1026,62126769504303),(1027,8855139778499468304443),(1028,75264635363083714307678375),(1029,6825871834553210798168),(1030,453139857111976738960301637702),(1031,1117006520397512823),(1032,571996609764141094021425430616),(1033,4722875442960160981009),(1034,8412683683694915035271),(1035,136354878636151),(1036,131956831281259),(1037,1013428126947156118),(1038,9150404751430072582169),(1039,3947882487389555646478),(1040,9150634525731381903510),(1041,68723839295536),(1042,132506722082992),(1043,109962371203209),(1044,118211527385238),(1045,106109314777104),(1046,1008889887065841751),(1047,596757225119620152176533700742),(1048,3468267139272943017998),(1049,436879402505281550),(1050,4722929468561355661368),(1051,4612122903329330626591),(1052,74962293209726508034818248),(1053,1044962122311065775),(1054,559606930624056423382736355374),(1055,1121523864993988761),(1056,9187564043225575915673),(1057,963850593868234838),(1058,576496490458341424),(1059,96768768655499),(1060,1085491219280551951),(1061,15033958529),(1062,86322065752122),(1063,80273610948732),(1064,864771402066083904),(1065,1008886590141939808),(1066,1040455773166624934),(1067,8412728729037776216258),(1068,1040449725382910154),(1069,37782879894063338901184538),(1070,74962292998031483535220909),(1071,8412728724089973891266),(1072,1085491219147604166),(1073,14362312799),(1074,14362984543),(1075,13087506587),(1076,8486326530506415587462),(1077,8486326528305781686406),(1078,516126),(1079,792729753295634571),(1080,9150548936445525671993),(1081,1040432131183337622),(1082,9150593984536427307062),(1083,1121530462063755417),(1084,9150593972441799458873),(1085,72845455328595368381579310),(1086,828762948898177171),(1087,869293696008290350),(1088,14315123807345938333762),(1089,8265100726655300206736),(1090,136351656632350),(1091,8892371093803075444872),(1092,118761685434515),(1093,7932924192900087103622),(1094,14430003350),(1095,136352327721024),(1096,1116998272918937664),(1097,1117015865104982112),(1098,117660630048832),(1099,1085473625686343855),(1100,8658034718),(1101,136352327803005),(1102,1121524408642306150),(1103,1040449725382910094),(1104,869292043183980590),(1105,9187528005075795230806),(1106,1121502422369714342),(1107,131951596937240),(1108,8412683685340961161351),(1109,117659421892654),(1110,7674777888649368436870),(1111,1035945575462789254),(1112,15369683039),(1113,1425471),(1114,516143),(1115,113261375381550),(1116,16107036702),(1117,14362894431),(1118,1040432130981970062),(1119,8486466158589753532610),(1120,13825335326),(1121,85766269542459),(1122,85769557909565),(1123,927847083804196911),(1124,15503745190),(1125,8892344067255361183910),(1126,136353267253343),(1127,136353804124255),(1128,4722875425365692997679),(1129,6913024030),(1130,648580472641036335),(1131,116560246309013),(1132,5050914272049770234129337491775687),(1133,4058499894839288782862),(1134,1035923583082487942),(1135,74962293209726508034556072),(1136,16107036775),(1137,16443138194),(1138,869295345141883022),(1139,14362271847),(1140,126454307012635),(1141,16711983288),(1142,132505715417264),(1143,72543814295617704243101838),(1144,16107552879),(1145,563012083009585200),(1146,123152752181295),(1147,123156980162656),(1148,544999333096251417),(1149,1080987070167130256),(1150,38690238458686994794610744),(1151,1040445877024571527),(1152,562985691710423069),(1153,4353823445353052389407),(1154,1116994424628682904),(1155,4243030393119402549274),(1156,37783396483988588099002448),(1157,1085497267669557424),(1158,4722929496600915484701),(1159,15369437304),(1160,508960090515767313),(1161,4612231017211802509404),(1162,8412683687543608770754),(1163,1121523865866707160),(1164,15906472108),(1165,8412728726839155589314),(1166,1121523865866666196),(1167,33249407921889691792883726),(1168,75264487744119319828267208),(1169,8892357587952331268290),(1170,136347294523422),(1171,6530642832140206915598),(1172,8855446083207178027152),(1173,125908511481958),(1174,386275982495474803216956743709),(1175,563016481593065532),(1176,563012083009683516),(1177,936862533691826311),(1178,8744252145727787458607),(1179,36574359866791184122036249),(1180,53199193063014718004224026),(1181,11879669898),(1182,5050916748227246663339448310677564),(1183,563002184586190904),(1184,72846488431799445993537592),(1185,1116976274834137143),(1186,72844901903755158689751196),(1187,1085473625417785500),(1188,1116988373153439787),(1189,38690090871222504912248857),(1190,4612231017210728382493),(1191,8892357580805304344770),(1192,136904768684244),(1193,128107534688406),(1194,33248374904215516744040465),(1195,309521584070567438007828676663),(1196,62871780481830024744353926),(1197,4612231017210594345010),(1198,4722659250934244638749),(1199,35667554709024130099240998),(1200,128104850071694),(1201,8486326528305781686415),(1202,864757652734271518),(1203,127008760782983),(1204,4169459592354651783182),(1205,4353683833214512390169),(1206,4464643520833666670617),(1207,35667554709024130099240982),(1208,596745436432469260580802412607),(1209,299617157061771050655619997721),(1210,972895729025728659),(1211,427877702755115056),(1212,103915594293390),(1213,96218677321870),(1214,4612230989720588845085),(1215,4058770143804695994415),(1216,134704537428114),(1217,869298094457880745),(1218,132505044328590),(1219,1121528813870399654),(1220,35666521691354353029759001),(1221,1085491220020134095),(1222,1085481871218172070),(1223,1080943079768596527),(1224,4722875425365827223599),(1225,9150449786876590481433),(1226,968389382498336903),(1227,7084252354570109820987),(1228,68917073730266362789060802),(1229,68917073721256414755258518),(1230,34156212967058508257304590),(1231,52231164854320),(1232,1116976276444995642),(1233,37783396492999085888364600),(1234,1013428127551529110),(1235,9187523484988258820246),(1236,123615100291544634567647238),(1237,1040449725315760270),(1238,977398780709625990),(1239,5276264235128024588326),(1240,118211594215559),(1241,9187505493132019597506),(1242,8412728729038313029826),(1243,8412710711340798976150),(1244,12081062039),(1245,118761685868742),(1246,4612231018861204095058),(1247,864749956622573611),(1248,936862535705477262),(1249,1026944424931295426),(1250,576496490391142429),(1251,698109623449935894),(1252,391847254522282009),(1253,4611978784842115702810),(1254,828762948898046099),(1255,127558852468911),(1256,4722911481653858385982),(1257,4612217503663067480126),(1258,127007620407462),(1259,391845605254864921),(1260,1121520016703504534),(1261,544971293200973880),(1262,1121523315976626377),(1263,4353940568632795340862),(1264,117269494144196338226946082),(1265,109412682498185),(1266,1121528813870252208),(1267,423370802646433814),(1268,1085495068847743184),(1269,571997214079711165617330774162),(1270,72846340898429289400500397),(1271,122105197422654854925770786),(1272,423370802646458390),(1273,1040449725517127830),(1274,7674777888649368625296),(1275,4722911478904609554494),(1276,3468379733111917977614),(1277,3468343704314898989073),(1278,3468343705964166430737),(1279,8117531279314249793682),(1280,1085494518957400233),(1281,8596714223584733315142),(1282,1035925232752582790),(1283,4722929486155689426973),(1284,819750800968704143),(1285,8301818543626697916550),(1286,118761685926023),(1287,114363102478471),(1288,1121530462130856089),(1289,8412692694193309008011),(1290,9187564043226314367183),(1291,1085491219147604103),(1292,38690090871215907842482201),(1293,69521204589670402503540930),(1294,4722861935459813744702),(1295,8596759261230744305744),(1296,616567892894588977933727752392),(1297,1121520017039089872),(1298,8486331036855090659496),(1299,1121523865061171383),(1300,562985691509047338),(1301,130307229155533),(1302,950360688727310483),(1303,1121523315976634537),(1304,1044962122311065769),(1305,1121523315976364201),(1306,571996609764141089622841983056),(1307,70126220951341723301773506),(1308,1040455772629418119),(1309,1121530463808970968),(1310,936862535235461255),(1311,557139516568069891033834291304),(1312,1121502422369616022),(1313,3468267139272943026201),(1314,1080992019110232231),(1315,75264487744119317680521383),(1316,616559428347311871236395253830),(1317,614085967264501865862003212471),(1318,544999334170386520),(1319,616563661100750440629039333570),(1320,596758433233287575521941274694),(1321,1121515067826962569),(1322,35667259750294327170621519),(1323,770149625167831090),(1324,1121521666038046921),(1325,1040450275608510671),(1326,1121528814205984976),(1327,4612217505313207337022),(1328,576496490122706969),(1329,1121530462130938039),(1330,4280162597888548659282),(1331,1085463728873414798),(1332,4353683833214512390166),(1333,4353868498943659786262),(1334,1044962122311000233),(1335,576514084523606095),(1336,355818457503318033),(1337,436883250795986966),(1338,4612194984016132972623),(1339,101167352152230),(1340,4353927050687087648830),(1341,132506722107596),(1342,616567892008685832004040491088),(1343,1121523865061089449),(1344,4722929468561355571229),(1345,132506990485680),(1346,9187564043226448634064),(1347,562985691509022737),(1348,828762948696940713),(1349,1049465171377447046),(1350,1085495067505336465),(1351,1117019159076413545),(1352,118761685827607),(1353,7158129430352400441490),(1354,1121502422705299632),(1355,936862535503929483),(1356,4612231017211802476632),(1357,833236304170303536),(1358,4722929496602325114940),(1359,1026919683100868776),(1360,4722884457306241294398),(1361,4612230989720588869657),(1362,563003286044147741),(1363,616559429417641872169948921904),(1364,4722884457306845331518),(1365,1121523315305275561),(1366,616566985868164851538708725954),(1367,7969961829223548510375),(1368,797207507151323195),(1369,972895730301067417),(1370,130305953980554),(1371,534854176828931903333271257224),(1372,127008761258150),(1373,4612217503662865915963),(1374,833236304170303548),(1375,1040450275608019079),(1376,68916704772860842610278535),(1377,1049453076279804105),(1378,828762947153215635),(1379,1035947225669755014),(1380,1013427025824710702),(1381,132506654998729),(1382,680095224940453902),(1383,4722929486155689361437),(1384,75264192533108759976198192),(1385,8560329705972183711912),(1386,100616455241874),(1387,1121523315238314134),(1388,113259361722383),(1389,75264524651118265860980930),(1390,9187505488733838868674),(1391,1085463729074946190),(1392,1040450275608289415),(1393,70126220951343373106135234),(1394,9187505488733100589209),(1395,932356186829086859),(1396,113261375111214),(1397,9187564043226448634072),(1398,136905372664009),(1399,972895731106373779),(1400,1121523865061171353),(1401,576949579437753854169768378502),(1402,9187518998982964994201),(1403,680096874207895578),(1404,131953610055734),(1405,1044962122311327951),(1406,69521241478653850850771138),(1407,1121515068766748853),(1408,9187564044322335940742),(1409,8486322025257252274310),(1410,132506722107595),(1411,9187564043225576104141),(1412,8006855317922267128010),(1413,75264524628591471295561922),(1414,1085485721589465289),(1415,1040449725382910157),(1416,7121294492848293650486),(1417,136903761969247),(1418,8117513262166759915663),(1419,66498853124626031253307535),(1420,96218408665226),(1421,1049465169229701254),(1422,1040428282691272873),(1423,33249260492067685570043918),(1424,52231164887096),(1425,427874953908863002),(1426,6161707950666083065870),(1427,4722875446807444717585),(1428,3468343704315972804630),(1429,113260167282715),(1430,131951865233435),(1431,131950053392449),(1432,927847080649941007),(1433,52780853575704),(1434,797233348962942992),(1435,810742502202163314),(1436,8412584591307564245134),(1437,7121253957703337918578),(1438,98967590600762),(1439,8412526042313250930856),(1440,1491007),(1441,12416393279),(1442,4624869764775942602002249773301894),(1443,614056949576419838306195800094),(1444,544999333566079032),(1445,132506721845420),(1446,864790096045736000),(1447,8486443636193032790150),(1448,12416573609),(1449,1080977166776803345),(1450,824254950485901447),(1451,68915413320611904489668742),(1452,9150287705671201398812),(1453,72846340947976033335263408),(1454,16443400371),(1455,1040449725315334291),(1456,7933045822529712865423),(1457,8854874056227392274449),(1458,824254949143756935),(1459,68727597867066),(1460,968374537145409671),(1461,4612208498113751015484),(1462,1116991675178483832),(1463,7969961829223346929810),(1464,1040428282691043463),(1465,1040455770549117063),(1466,8412728724089973784721),(1467,96768768532615),(1468,824250548479680542),(1469,9187577558973266985127),(1470,4722875446807511826479),(1471,123709890822174),(1472,96768768704678),(1473,4464621031976145002543),(1474,945869184734249055),(1475,1085494519091962057),(1476,1121528814205984944),(1477,72846193360509896266252482),(1478,72846193301957052991029393),(1479,62569069330520607659778214),(1480,74055119180119577168830658),(1481,4722861935459813539870),(1482,38690238422652149723619408),(1483,4243246590093725286470),(1484,563012083009781840),(1485,131957033476281),(1486,4722897969754390642735),(1487,38689795687284131567624209),(1488,70428415445186744212054163),(1489,1013423729169260689),(1490,788212407960920127),(1491,7969961820426247159943),(1492,1117024664621293736),(1493,1117015863091470423),(1494,1117015867252736089),(1495,16443482292),(1496,136905372336297),(1497,616566683673612449276073984144),(1498,1103483076057931942),(1499,1121514518809747640),(1500,9187451444437322227862),(1501,6752183951195412414550),(1502,35667112144808293027143702),(1503,1121522216330772632),(1504,8855364996965891448886),(1505,38689795660256482731352081),(1506,4612167936026263937053),(1507,2287666513556575346717),(1508,4611965274043233591325),(1509,7600878243190485016591),(1510,4722897966455855759407),(1511,15033810990),(1512,4612231017211601076286),(1513,563013731270271036),(1514,4612194985665400274992),(1515,4058576456583313965070),(1516,10470252679),(1517,391847254522273806),(1518,544988887534731344),(1519,15435948090),(1520,9187564045974489211056),(1521,74960522106096258035064984),(1522,128106460790951),(1523,563003285641355293),(1524,927820696397815889),(1525,7600761199081552486428),(1526,130303940485286),(1527,7158129430351393734795),(1528,828762947891355783),(1529,328070421641610022747772854963700692598918),(1530,869298094457921712),(1531,5050914272351927793952714355212432),(1532,70428415458710739180142726),(1533,68915892994512863035252908),(1534,616567892451844588970341572791),(1535,9150652541780165492904),(1536,396364600662548502),(1537,564558995337230871942604849302),(1538,72844901899249360240484494),(1539,8265105201110352314448),(1540,8486313020257289437351),(1541,16175112368),(1542,15503769766),(1543,1035941172315086919),(1544,4612231017210728374301),(1545,596756922039412339352549040271),(1546,1121530463808970936),(1547,101167352062118),(1548,8265069165717538734161),(1549,117655865303126),(1550,932341339932188702),(1551,132506722107533),(1552,72844901899248810350272575),(1553,72846082535909922216009791),(1554,1049431082355728518),(1555,2721018983644746648116236765523010946080063627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c645f3c42117cd 0x39c080870b0b0e 0x1c6c611870d184e 0x2cf412182bb0cae) (w 0x2dc34e884702de 0x25c444b821116ee 0xfd65a08c2107ea 0x25c61dc83b5027d)) (q (w 0xfd41088c0b1805 0x2cca601cb4102de 0x169c2cd80f7159e 0x2b3e1cb80b705b2) (w 0x2242c3800b11c5 0x2b3c09f8971094a 0x1c6c32b809904be 0x301442e82bd10f6))) (q (q (w 0x2dc44b8c0302c2 0x5bc1fa8211039e 0x262a42ecb4102f2 0x2b3e1c6887b88c2) (w 0x14f4358860111da 0x2044b8813f1667 0x34c6004c039816 0x2dc31983171342)) (q (w 0x3004410870a9803 0x1c2a600c0b70e22 0x2240078bf3163e 0x14f41cb8099027e) (w 0x302c2d385a51802 0x2dc38480670e22 0x1c6a58fcb431806 0x1c34217857d16ce)))) (q (q (q (w 0x1c642848b1f0266 0xa2c3198c050ce6 0x21741338b4317f6 0x166c0b7817902f6) (w 0x84460580b70b42 0x21765a083f510da 0x2fec60981c10ce5 0x79413182111816)) (q (w 0x98a58fc21103d2 0x2d0e1fa8b4110ba 0x26404480051749 0x2d0c5fd81c10a76) (w 0x2d041fa8c0b163e 0x217442381e903ca 0x2d0442e8a410422 0x8744c143f587ea))) (q (q (w 0x260e073825e90bb 0x10421fac3f51165 0xe844794a4188b6 0x1e7c2a587a6963f) (w 0x440a84b438f46 0x2d9e2578007001a 0x345d2c0110295 0xf942ab4bf382ce)) (q (w 0x1efc2a587ba97f7 0xa5c10482ea9803 0x30161f789209807 0x2b0e27783451585) (w 0x2bf657e82f70719 0xac1c94c13894a 0x308e23985ce9843 0x1a42613c0cf0001))))) (q (q (q (q (w 0x106c5134c298b9e 0x30b620680ee9857 0x117a617c4a909f1 0x8c5f8445f96d2) (w 0xd141a1858a97e3 0x10ec22780ee9863 0x30d6284853a9867 0x18aa61bca070c9d)) (q (w 0x7dc5934c3981ce 0x2dae2a58b6a9877 0x280a61ec1f70c11 0x2ffc5a54c3f862e) (w 0x3106074825e97ff 0x1a3a621c17b04b9 0x1b3c5134c4591e6 0x31260758262988f))) (q (q (w 0x162a625c92f0d29 0x313e2c28c4d8d92 0x1b242ab83e51419 0x314e05b863298a3) (w 0xe325cfc501173d 0x11dc189831b08c2 0x116c1c64c5588ea 0x1c2ff4c578822)) (q (w 0x31663cb8011001a 0x316e00880070299 0x1ea2153c0b7054d 0x295262ec51f0a36) (w 0x207a52ac5610952 0x137c5694c5f816e 0x318e03588da98c3 0x13ee0d6851b09f5)))) (q (q (q (w 0x319605b82d30dcd 0xb4c2b4816b12bd 0x55c0c2884692bf 0x31a62b487ac98cf) (w 0x31ae06d80d10c79 0x31b6115856504a1 0x31be37381ad0df1 0x214a638c5b50b51)) (q (w 0x31ce0068011000e 0x2e9e0018009174d 0xc01181b503cd 0x19ec069870a98eb) (w 0x34c3784c778c66 0x31ca63ccc6b0c62 0x1c2f24c738f06 0x31ee3c9800d0022))) (q (q (w 0x236a59bc011166d 0x1c4433d806b02d6 0x1ac3474c7d8c22 0x2b8a63fc1ad0c3e) (w 0xfc2d44c81881a 0x32161dc853c9907 0x297a1c1c48f0705 0x2dc1524c87816e)) (q (w 0x12ec0c584dc9913 0x137627386cc8317 0x16a2645c0770ebd 0x1ac3f54c8d8a3e) (w 0x3246165886c991f 0x324e2b2856b0ef5 0x2561a380950069 0x12d625a84b10b05)))))) (q (q (q (q (q (w 0x1f264c787c90e5d 0x207c37c816b0f51 0x146c3b3416b83ae 0x1404249498f8a42) (w 0xc5c28e83808927 0x172405e80fa992b 0x3ee0358124817b 0x17822e4c06b0d09)) (q (w 0xad415b45e188de 0xade47385a8856b 0x179a25cc4b90a51 0x1782237c47108de) (w 0x5f451c452988e2 0x131c4b084f28bc3 0x325e03f88fe9473 0x321a64ccc1b0b1d))) (q (q (w 0x20c0f34c9b8a1e 0x327e1af86d8993b 0x15c62c8857105bd 0x328603d835f0721) (w 0x208a2dfc10f0b7d 0x113c2c34ca383da 0x1df443889da994b 0x329e39182af016e)) (q (w 0xabc2d880b705bd 0x32ae08586609953 0x32b65c481c11695 0x16a2657c3c70a75) (w 0x2dc6414cb1816e 0x47c1524c838b62 0x16c405b82b712de 0x1dec1158c93055e)))) (q (q (q (w 0xedc2998618823f 0x152454e88a2856f 0x32ce22785870b16 0x262c45f84751615) (w 0x32d639e8773076a 0xadc253846d1261 0x113c15bccb50ef2 0x18f455d803f10ca)) (q (w 0x145c08f887104de 0x1a1439182af0eea 0x1c8a08fc6f11926 0x77c1c84cb79952) (w 0x2b9441283ab06b2 0x228c3ae858b098e 0x143c28b85190ef2 0x1dcc3bb84ab023e))) (q (q (w 0x18f443882670e7a 0x1c8c3858cb704de 0x12dc6594cb98de2 0x32e43bb811f1906) (w 0x99c438826f0c7a 0x16c43788c93196e 0x47e3858723055e 0x1aaa438c2711951)) (q (w 0xea445f4c83857a 0x24e605b89389967 0x198265bc3b513c9 0x2f1e05b812b178e) (w 0x32e601f89d30ee1 0x32ee3788c93016e 0x8443bc850f0eed 0x2dc52b81e6997b))))) (q (q (q (q (w 0x320e15d8c8294af 0x225c3be8bb1027e 0x204534826704ea 0x2f1c31e8c7914ae) (w 0x1d74378822b0d0a 0x1ddc28787790a32 0x1df427f8c9894af 0x295c1da8cb70a76)) (q (w 0x145c3ae87790eea 0x32f43bb85190a1e 0x1c2c378877b1926 0x99c4b74a578b2e) (w 0x1ddc2878779112e 0xacc330812b18f2 0x1a1405b8a570556 0x1c2c378877b1926))) (q (q (w 0x42c099866092df 0x2dc65d82a514af 0x1c2c378877b0456 0x19840998cb8854b) (w 0x324c4b782a50566 0x47c38586f1016e 0xacc644411f8d0a 0x93612682de854b)) (q (w 0x225a4b7c0b71791 0x2ac2534c239046e 0x14f2558c7710b7a 0xb821a3c34d068e) (w 0x2f1e05b87710b7a 0xb8a5e4c0231635 0x217c2534cb98b76 0xab62de82ac9977)))) (q (q (q (w 0x241a65ec4e916b5 0x1a8c3bb4907816e 0x1f3c4948390997f 0x42c05b8a429253) (w 0x47e08f877e9487 0x323605b85691919 0x1dda660c1f51045 0x328c3bf4cc38a36)) (q (w 0x2dc55e4cc58e46 0x332615785b1198f 0xfac4f64ccb8e46 0x228c60a8b4b0b16) (w 0x33363ba873d0ef2 0x33146658c8d1982 0x1b4c378803f194e 0x32363bf87230b62))) (q (q (w 0x2aea661ccc30da5 0x330c39186f11926 0x2aee08f870b0efe 0x137c45f89b31969) (w 0x1de430c83c7190a 0x208c0f681f503e6 0x329c55d8cb590ca 0x1c2c39e8773191a)) (q (w 0x1c8c3bf811f0da6 0x23b41ba83129577 0x2dc15143758a76 0x3212646c22b0547) (w 0x47c6614ca78442 0x16fe08685be998b 0x16bc6628c930b51 0x1bc405b803f0ee2))))))) (q (q (q (q (q (q (w 0x241a662c70b0efe 0x1de2665c2b30216 0x242e27f85011216 0xaa2667c4771365) (w 0x8ac34280b714ae 0x241a378c77b0de2 0x6b43bb4a578566 0x1b4c3858cc50de2)) (q (w 0x2f3208fcabb023e 0xe5c47946f1816e 0x33160fb86189577 0xdd2668cc790d09) (w 0xed429e437587d2 0x33562de82de99a7 0xabc05b89db0ef9 0x29e266bc70b0efe))) (q (q (w 0x14a44f74a79816e 0x1dd428b877699b3 0xcac29a865099b7 0x211c41d8ab909e6) (w 0x38c0ae83670956 0x5ec2ea8a7704ba 0x336e08f873d19b6 0x330a53cc55914f1)) (q (w 0x1dc401f8a7919b6 0x18f43bd877d0e16 0x1df466b826704fe 0x16f415788d094f3) (w 0x14f42848ada9987 0xefc5c64adb8a76 0x331a66bcadb171b 0x336e1578cc78b7a)))) (q (q (q (w 0x1dfc1578cc70ee1 0xabc5584cc78e16 0x3332558c70b0efe 0x2ac416f82670db6) (w 0x16f401f80b70eee 0x1c2c3bf82af0ee2 0x3376291877b14f2 0x1c2c3bf82af178d)) (q (w 0x336e66d870a978f 0x9744238b7706cd 0x1dd25bbc17b0baa 0x1cf466d8b771552) (w 0x1dc42de803f016e 0x47c369877b0e16 0x7b43bf87770a1e 0x2f1e66e8779178e))) (q (q (w 0x2aa2558cab10e45 0x331c6668cdb8a3e 0x16f401f80b71562 0x1dec53c870b0ee2) (w 0x16f44688723178e 0x1c2c3bf82af0ee2 0x2aa2468c723178e 0x8f45234a79816e)) (q (w 0x15643bd4ab196f6 0x331e06f8842978f 0x14f2518c1a11461 0x162a1e2c4e1078a) (w 0x114614884e508a2 0x97266ec46d0b9d 0x32fa66fc239047e 0x16c405b8775102e))))) (q (q (q (q (w 0x32fe391870b0efe 0xb7c0f6826716ed 0xabc2d880b71046 0x1dfc39e8cbf19c3) (w 0x32fe08f87230e16 0x11344c5846d0ff5 0x1cf43b98cb31216 0x7b413f863d10ca)) (q (w 0x234405b882305be 0x1c2c3bf82af0b62 0x1ddc65f877d0e46 0x242e13f893e8ff7) (w 0x1fec3bc85011931 0x1dfc15785b10eee 0x1b4c3be87230e16 0x47c39e86d319c2))) (q (q (w 0x1fee391870b0efe 0x1dda49fc2af054d 0x4dc31e4bcd979a 0x2a1c16f861904fe) (w 0x1fec15785b1016e 0x1c8c468877f0efa 0x2dc36d463d8e16 0x1cf467087750ff7)) (q (w 0x1c8c385877f0b62 0x47c369877b0eee 0x14ec25489349933 0x99c3bc83c7199a) (w 0xb7c0f681f50c32 0x2dc3bd8823150e 0x1dfc15785b111a2 0x146c31e87230e16)))) (q (q (q (w 0xada49acc990eee 0x1cf43b98cb31366 0x33843bb877f055e 0x1dfc468873d10ca) (w 0x18f449a87230e16 0x1dcc65a42b7823e 0xadc369877f0e7a 0x1c8c385863d126a)) (q (w 0x5bc53b42b791a2 0x1b4e0378bd68c7b 0x2892468c5590af1 0x24d614584df0422) (w 0x238640c88e10f51 0x32663da85190ed5 0x1f0265ac2710ca9 0x193a2aec55d0ac6))) (q (q (w 0x146c550497d92fa 0x333636d87b6997f 0xbbe17782f3080d 0x16a25b8c08516e1) (w 0xc5c3eb4ce19922 0x338e1b183128faf 0x2e22481c56b1205 0x49a0e1c1cb0386)) (q (w 0x2645334ce580d6 0x33a603380f299cf 0x33ae28c850f0ed1 0x1bea676c8e10b51) (w 0xd2677c6f709be 0xe743104cf1869a 0x1d925a9cb530c2e 0x1ef2679c5210a3e)))))) (q (q (q (q (q (w 0x126424b83a70842 0x33de65f878699eb 0x115267cc5ad0f11 0x161c2c283e90692) (w 0x33f60cd81e899f7 0x1eca5e5cbcb0cf1 0x19c5ed4cff890e 0x250c40e86309a03)) (q (w 0x250c4c98634903b 0x31e406a862a9287 0x1464322499387ee 0x9ec0a94d038c76) (w 0x82c0b781e882a7 0x59c0068c5a9a0b 0xc414d810698b7 0x32606481068063))) (q (q (w 0x2cda14dcc5d0b51 0x2d4c24d4b378f3e 0x1b4e0f986d29a0f 0x342629085150ed1) (w 0x2ad2685c6030df5 0x52c12e4ab5809e 0x1c8403786129a1b 0x344659486a89a1f)) (q (w 0x33363e08ccd0f5d 0x344e33582b90f7d 0x4922bac57505c5 0x42c3014d158216) (w 0x34662b1866c9a2f 0x195a68dc17714ed 0x2c941314d1d940e 0x348626f858a9a3f)))) (q (q (q (w 0x348e17e82f70989 0x38c03f817f0059 0x2f44312402d805e 0x19b2017c6270c46) (w 0x66453b4d2588e6 0x34360a78d0c9a4f 0x1daa4a4c9490f6d 0x2f1c3be4d298ab2)) (q (w 0x37c2f14bc78aba 0x1f5e2b587d69a57 0x34b600780130bc9 0x1db265accb50cdd) (w 0x1eb2697c6ef04e2 0x239e47387750ac6 0xb8268ccd190cc1 0x156c3464d318592))) (q (q (w 0x442fc4d338d2a 0x1ad269ac00d000e 0x72c5a54197832e 0x22442d446b58a72) (w 0x27de28f89f69a6f 0x14e269cc4d114e9 0x6ec62d4d3b8396 0x1a4c2b286789a7b)) (q (w 0x15942b086f69a7f 0x350463486fc9a83 0x350e56c81d698d3 0x1a425a3cb470d29) (w 0x2f1434a4c3d987a 0x351638c87c50cde 0x126c5f48a0717d5 0x2fae0858a7097d3))))) (q (q (q (q (w 0x1efa6a3c6270d2e 0x1eca6a4c5b90b5e 0x16a26a5c715035a 0x2adc4c14d4d978e) (w 0x5841124ab781ce 0x23cc3484d4f82ba 0x235438a4d518d2e 0x354e2b087a891ab)) (q (w 0x35563b481f70c2d 0x29c2632cc650c19 0x355e3108691165a 0x2f42655ccab0e15) (w 0x24443114d598a36 0x356e21185630f76 0x18926aecce50c31 0x88409f4d5f99ca))) (q (q (w 0x1e6c69a4d6185d6 0x358e03b8bda9a6b 0x359631d842f0ed9 0x2db26b3c42f0e31) (w 0x24443484d69885e 0x10bc3e24d6b8c12 0x359c3194d6d8c9a 0x35be56c81269acf)) (q (w 0x19ba672c0d319c9 0x11cc3b74d7188e6 0x108c3bf4d738cbe 0x35c43e24d758c9a) (w 0x186407d86849ae3 0x35e60e680a29aef 0x2b326bdc9710a75 0xe743ee4acd95b2)))) (q (q (q (w 0x124424b84991aca 0x35fe21186429afb 0x29da6c0cbd1166d 0x5fc0774d8399be) (w 0x3616512825d04be 0x311c513855508a9 0x239c5658c1509be 0x243c54f4d87978e)) (q (w 0x34640978d5a9b13 0x3dc1fb84911b0e 0x1ac5ed4d19872e 0x361e45a861f1ab7) (w 0x22d409785a90a36 0x16a428d86689b17 0x16a26c5c8b51b16 0x146c3474d8d916a))) (q (q (w 0x34646c58d8d1b1f 0x157268cc49b08e6 0x11cc6c54d918516 0x2f426c5cd191b22) (w 0x1a5445a86931b1e 0x125c68c828b1b16 0x362e2b187c29a33 0x16a46c7c51b0f71)) (q (w 0x346645a8d191b16 0x27d26c5cae3144d 0x9744a784550636 0x311c513823d0aaa) (w 0xa2c60a84df025e 0x364e2118d189b23 0x35846c280131b21 0x137c6238243047a)))))))) (q (q (q (q (q (q (q (w 0x361614588eb182a 0x25bc17582bd0cc1 0x1aac3bf870b042e 0x106401584c08d57) (w 0x320c1754d9184c6 0xe744798c0703da 0x1dfc3ae87770ef2 0x1dc5954c078922)) (q (w 0x23ca641c1270246 0x4fa6cac3a703ee 0x57416182eb0436 0x10fc277421b82b6) (w 0x365e1458a630b0a 0xaf417581c50239 0x7260e482ea9b33 0x4fc46d82bd0c5d))) (q (q (w 0x34ec175462f95b2 0x130c4124d3b842e 0x85c22c8313082e 0x86a6cdc16309b6) (w 0x3654312421b825e 0x35b421787dd0f6e 0x2d5e15d8b569b3b 0x105a6cfc653082d)) (q (w 0x368601b819f0696 0x368403d80550145 0xc3422c4da19116 0x4fc15d8bf49b47) (w 0x2b726d2c161044a 0x28545838a2705fa 0x137c6c54da789be 0x301e145873d180e)))) (q (q (q (w 0x137c36e840d144d 0x3694317800c9b17 0x182c32f4da9839e 0x36ae384876f1656) (w 0x1d9c3d98c230cd1 0x2ca46d54c238f72 0x34446d4812f1846 0x263c6038c411b16)) (q (w 0x289447588b50922 0x12ac0b4828b039e 0x308e06588a5004e 0x4bc3308cab0c15) (w 0x36143bc8d950c32 0x73c3bf870b0eee 0x102c5094da98922 0xc0c2ab814b14c6))) (q (q (w 0x22b46d283cd11f6 0x2f142fd4dab804e 0x36b634e884f0bfe 0x36b41af807b1355) (w 0x362c1918dab025e 0x308c34c8da91882 0x229451280270956 0x364c07b8491039e)) (q (w 0x35ba611c28b11d6 0x4bc6ae4d8b915a 0x1dfc385896f0cc2 0x14d46c54daf916a) (w 0x10342678d970442 0x16142558daf01d6 0x8e411e8a9514c6 0x8a4058825b0462))))) (q (q (q (q (w 0x22d40e7828b1846 0x35ba611c0cb1b26 0x36045b64d6f916a 0x4bc6414d818d8a) (w 0x156c3d64d8b916a 0x2ca43ae4d978ab2 0x4fc15e85d09b5f 0x236c0f68c0b05d6)) (q (w 0x22d464145d195b2 0x35166a287b69907 0x3a46888d8b0ba1 0x22d4248898f1b5e) (w 0x17460658d9301ee 0xbac6bd82bd16ad 0x24ac45685350a5e 0x3574074832315f6))) (q (q (w 0x364c07b88b5039e 0x12dc01384ab0196 0x24641ac838c8a5f 0x14ec17584c30396) (w 0x14bc1dc8221194e 0x14be01381690ba2 0x3694683862f1ad1 0x362c07b8491039e)) (q (w 0x23c40b48c230196 0x119442c45d1839e 0x24ac32984111752 0x17446a6832315f6) (w 0x289425b852f11e2 0x308c45a81cf04ba 0x32c6b7452f8956 0x12ac42a8d5c8ba3)))) (q (q (q (w 0x49c035802e8c5f 0x10bc6af402f916a 0x18bc62e802e96af 0x32c6c988b50ba2) (w 0x344629782591846 0x35326afc0cb1b15 0x26ea6b4c7770a36 0x13c4586831911da)) (q (w 0x357c6538d6910aa 0x364c45a8d110442 0x14bc12c84ab1846 0x3dc2488d9c9377) (w 0x23c4065802e9a23 0x15843e0402f839e 0xe3c4f180a29abf 0x1ec02a849b072e))) (q (q (w 0x8540978dad06be 0x73c47888b51b02 0x35be2b08c9a80ab 0x1f743ed87c10f6e) (w 0x1546b38d6d085e 0x3a40758d8b10aa 0x9644dd802f1ad2 0x1244255852f0502)) (q (w 0x32c6c980f7116a 0x44c235402f9846 0x103c0a786a500ab 0xe5c45682f70632) (w 0x2c424b849b08da 0x1f762ac86248a5f 0x2d5c29749bb8c46 0x17443178d5d01d6)))))) (q (q (q (q (q (w 0x12440e78d610442 0x32c6c980f7116a 0x337c5fa816504ae 0x95e058823104b6) (w 0x320c1af89c700a1 0x25c09780eb1b5a 0x95c6d28d690136 0x337c0b08bf50366)) (q (w 0xbc058825b0462 0x12440e780cb1846 0xbe6c980f7116a 0x366420c8baf19f5) (w 0x130c05a80ad0172 0x4fc6238d890462 0x23ac558856f1b4a 0x26e145826304be))) (q (q (w 0x95e14589a7188d 0x14be3b5839f0c45 0x88429a89f51a85 0x8c411c8a9503da) (w 0x2c0462e80050056 0x5a445a81cf09be 0x2a5405083788ba3 0x15c0b082390a16)) (q (w 0x117456e82311776 0x106420b80b908ca 0x18be145825f111a 0x130c3178da9180d) (w 0x1744558809b02fe 0x97c13184ab04ae 0x12440e7828b11d6 0x8e44938bf48137)))) (q (q (q (w 0x98c0b4825f116a 0x2a7a317cad9131e 0x130c22c8d3b0622 0x237420c841509b6) (w 0x8c4355800507b2 0x26c24881cf0c5e 0x97c11480f71b26 0x18be255802f04c6)) (q (w 0xd7c42c853515f5 0x22a24e3c17f1776 0x35a44e388dd12c6 0x59411c822d17ea) (w 0x23724e3c4ab039e 0x1aac00283d913e6 0x98c0e789c70462 0x14e24e3c25f0452))) (q (q (w 0x72c46e84190986 0x1aac16180050172 0x4bc17582390462 0x8a44e3862f0442) (w 0x22d40e7825f04c6 0x3dc6c9802f0136 0x105c1f0894e8c5f 0x27cc191892b13ea)) (q (w 0x1dea355c88d096e 0x1dfc3bb877d1ab2 0x12ac42a854c938f 0x2ebe1c2846a96af) (w 0x2d5c26088210a7a 0xc441868a9f042e 0x105419e845907d2 0x2c05a80b90832))))) (q (q (q (q (w 0xcf656a8265000a 0x106422cc4c30a79 0x366c18683d30792 0x1aac4c78d81042e) (w 0x3dc45a8491039e 0x1aae25584db111a 0x130c20d88031519 0x366c1e98419082a)) (q (w 0x3dc45a84911b02 0x2d5e355888d0956 0xee44f983d91b41 0x2d5c28d898f18b2) (w 0xcf40bf86ab0442 0x1aae24880f70502 0x85c20b83e113d9 0x20846c0802b1362))) (q (q (w 0x22343558c5d11ba 0x18bc14089c7067a 0x26c45a8491039e 0xcf607b8d93005e) (w 0x18be3df8bd10f75 0x125c24d839d1ae5 0x1aac3178d708d57 0x3444683462f892e)) (q (w 0x364c017809b067a 0x10bc6b846ab81ee 0x22d40978d7d0c5e 0x3dc6c9802f0136) (w 0x1aac0e7833d11e2 0x11cc09786608c5f 0x1de46ca84970c32 0x12443bf8777175a)))) (q (q (q (w 0xc8c4958d9e8d57 0x12ac25b862f1363 0xbc04d833d0d56 0x1ef2317c0f71b26) (w 0x1f1431287b71b2a 0x271e6cb85a88d57 0xbc04d88b50d56 0xcf447880f71b26)) (q (w 0x1ee24f6c62f039e 0x35c25abc71b035a 0x1eda603c497138e 0x10bc5ac810b0c16) (w 0x4bc6038d671ada 0xcf4478862f13da 0x22d40e7802f0136 0x2162017cd9301ee))) (q (q (w 0x194c5d48a5b193e 0x12dc191892b15f6 0x35bc3de409b89e6 0x1f143e087af0f6e) (w 0x18be4e3833d8e32 0x21aa4d8c4b71361 0x27b656a89631842 0x1b0456a802b10d5)) (q (w 0x346a603c41716b3 0x200c29e4c2182ba 0x8740ae8a770332 0x18ba401c02f050e) (w 0x1f4c0af88b5148e 0x29dc0e78c211006 0x18be017828702ba 0x200e43586c10829))))))) (q (q (q (q (q (q (w 0x289c3ed8cdb0f81 0x106c2178a770332 0x5741438c210c5e 0x3dc45a8491005e) (w 0x365c6af87ae805f 0x3082611c5a90c5f 0x15643de4c83850e 0x336e694876c993f)) (q (w 0x1daa67dc5610f55 0x105a683c7650ac2 0x1c5d24d118646 0xbaa5d2c00d02ce) (w 0x346e12e8a250326 0xc8c4d582f90ff1 0x1824097864e9a53 0x126c24b839f08e6))) (q (q (w 0x356601786830d2e 0x137c5128b5d1435 0x30a46aec4eb09d2 0x1a541458a270b0e) (w 0x106c2118685085e 0x1a0c0e786811ab2 0x30f45be4c29805e 0x30a4239864f025e)) (q (w 0x1a441ce84d10d2e 0xa2c51385871aba 0x108c342842f0d2a 0x73c3408d590836) (w 0x3612614c02f0d06 0x369c69d8b4b043a 0x2e4a69dc28b09be 0x34ec5c9c68d0a3e)))) (q (q (q (w 0x3dc45a8491039e 0x3566614802f0d16 0x30da6aec02f1ad5 0x356434b8d5d025e) (w 0x2bbc4714c37805e 0x34ec2758a2516ba 0x2bbe1458587144e 0xc4c42c83ad1b55)) (q (w 0x105c1e98465114a 0x13941918a5b11c6 0x161c513849509ba 0x18226accaef0516) (w 0x289c2688c3d1786 0x108c3428aef0d22 0x1a2c6148c370836 0xbc0e7849101ee))) (q (q (w 0x13bc5ae8bb69787 0x35645e1821b144a 0x289c2c3868515de 0xa2c61b841b0846) (w 0x1a2c07b8491039e 0x86e614802f0d02 0x56c10e84e31695 0x2f0e4fa885495df)) (q (w 0x2f7434283970646 0x10bc0e784ab1a32 0x30a4017821b0d2a 0x1a4c49288d0986f) (w 0x30a461b8ca709a2 0xbc10d8695085e 0x23444fb868c91a3 0xbc10d8695116a))))) (q (q (q (q (w 0x1a545e8869691a3 0x1a4428a88b50d26 0xbe017821b11a2 0x24443088bc50c0d) (w 0x2cb4305866a8437 0x1efc38a87b30256 0x4ac503866891a3 0x7dc40f49f78f72)) (q (w 0x86c38d862700d6 0xa420689ac8437 0x26b6114896e903f 0x30a645a8cab1aed) (w 0x34ec5138c8104ad 0x192a61bc6dd09be 0x191428d8c3713a2 0x73c31c86410c92))) (q (q (w 0x95a61bc4ab116a 0x320626f8a270202 0x19b2653c51b13a1 0x15644c18717135a) (w 0x1f0a4d6c5a9178e 0x35c424b4cab93a2 0x34644d68caa9a33 0x304433449ad8256)) (q (w 0x363c38987b50f6e 0x320409589ad0a36 0xbc45a8491186e 0x18140978628935b) (w 0x191c3228d95178a 0x86a5e2c6330c9a 0x27dc4688135116a 0xbc4d68bc50256)))) (q (q (q (w 0x234606f89cc8437 0x289a4d6c5591935 0x329c32249cd89be 0xbc45a86490c96) (w 0x27de10d841b139a 0x105401a83d3156d 0x30de0738ae109b6 0x30dc6a284211851)) (q (w 0x12ac4fb81350256 0x86c20d89cd1842 0x353c1218a9493ef 0xd411d81069853) (w 0x36543bf4c378462 0x27d45668106994f 0x130c1f988fb006a 0x30a453b855702fe))) (q (q (w 0x13942c381cf0922 0x106c26e8bc5144e 0x22d401789f70436 0x27dc0178bc5026a) (w 0x19146ca8604959b 0x1de2302c64d0c8e 0x2f163bb8619194e 0x105418f80b9186d)) (q (w 0x39c4c18ae1082e 0x1aac3028421178a 0x1922302cc210836 0x191c322864b135a) (w 0x181409a86330c9a 0xbc10d89f7159a 0x18161618a948437 0x1aae4758a4714ed)))))) (q (q (q (q (q (w 0x98c4d6c02b11b9 0x302453b49f7882e 0x2aa43244acd944a 0x317401788b50c86) (w 0x365430e4aa98436 0x30263d587b10f52 0x98c0738a1d1789 0xbac10e81931812)) (q (w 0x5740ad82c318ba 0x2a762a58a9c943b 0x1eac3d887ad0f52 0x30260958aa8978b) (w 0x40411285d104c5 0x8e4531858517ea 0x2894566823d02c2 0x86c45a81cf143a))) (q (q (w 0x22d46118c091552 0x2aa409a821b18ba 0xbc095862a8437 0x110c2ec42258436) (w 0x174455086848ba3 0x22d464086910a2a 0x11cc1598c4b0d26 0x18ac34982250c9e)) (q (w 0x86c33d8697005e 0x86e45a821b1726 0x1912112cbd10c95 0x22d411285d18a36) (w 0xa243268649005e 0xbe10d828b005e 0x86e0bb819d098d 0x2512112c5630d09)))) (q (q (q (w 0xd7c68645d982b6 0x32c459e494585f2 0x191c2118778943b 0x181c1d3866a9553) (w 0x135e26b8776967b 0x2e4e3d585670ef1 0x302624d8a071679 0x204e31388130f7d)) (q (w 0x204a5b1cb630c21 0x30a42c248139812 0x1b5438c4c09988e 0x2dc319871b0e2e) (w 0x30960d18c248dab 0x1f2204ac01b0129 0x9244c947c9839e 0xaa605b82a89327))) (q (q (w 0x32525c3c30b170d 0x12244f8448b8916 0x22fe18188be8913 0xd524d3c285134d) (w 0x13ac49a4355858e 0x104e2d98412926b 0x1f5261bc3031965 0x14743eb47d58592)) (q (w 0x237e60588de8faf 0x24da52cc30b14b1 0xc2465e49378abe 0x1b4e29086d29897) (w 0x15f2417cc0b105d 0x2dc0b54c818b6a 0xb7616482dc82d7 0x2b6a64ac13b007d))))) (q (q (q (q (w 0x58c66b4adb82c6 0x2ca62478b28994f 0x247a242c48519e9 0x156c2bf4cab8a36) (w 0x311e1458c469967 0x319a523c8eb148d 0x16542b84c6782b6 0x2ac64758ab08ae3)) (q (w 0x31b2632c5a718c9 0x14442094c6d816e 0x29661a18a588827 0x312a5d0c0b91741) (w 0xb5c6b14c4b8602 0xab605b82ac997b 0x33520b5cc5d02d5 0x302c1ba42cb8596))) (q (q (w 0x329e10c8ca686eb 0x15c266ac2d71651 0xc2444145718b42 0x335e0e08c5a9107) (w 0x20840ae82871a4d 0x3466658870c99eb 0xbc3c58cf70ee1 0x33943244cf7916a)) (q (w 0x361c3224ce58c46 0x146c3478d278a36 0x22d45e68bc71b1a 0x33dc09d8139178e) (w 0x2c7e0fb8b1e979b 0x1aaa68cc8f71a31 0x1dda5fecbfd1852 0x146c09c868f1a4e)))) (q (q (q (w 0x349e67b813b1b1a 0x34ee34285630d25 0x1de2672c56319c9 0x1dfc30c8777173e) (w 0x73c60484d119ca 0x25625cfc59d0516 0x28dc077836d0016 0xbdc014831314ba)) (q (w 0x1b741f58257094a 0x2e1c60a84df139a 0x23ac0e784ab173e 0x2f3409c813b0516) (w 0x349c69d88e7116a 0x7dc30f43eb99ee 0x104a4acc1ad1a96 0x32c438d44138a02))) (q (q (w 0x2f3628a81d6973f 0x11aa604c3e108d5 0xaf45b64ce58092 0xe842454b6d8576) (w 0x1ddc212864499ef 0x3566104860c9a4f 0xfac0ae863d179d 0x4cc1614d5d850e)) (q (w 0x56c0ae8d5d1abf 0xa1c1f58d5905d6 0x1dd42808c2e9ab3 0x1dfc3bd87790eee) (w 0x12143124c2f91c2 0x1e12242c78d0efa 0x1e3c3c487870826 0x271c05b8b629abb))))))))) (q (q (q (q (q (q (q (q (w 0x2eb40f68d5d11c2 0x83c4094b63841e 0x149a409c12b05d6 0x186428084d3074e) (w 0x1dfc3bc87770eea 0x83c47088130842 0x32c45e7870d05d6 0xbac4708bc716c6)) (q (w 0x2eaa293c3eb179e 0x12146b889110256 0x1e343be87bd0c4a 0x2f3c175820f0a4e) (w 0x1b544e3448587d6 0x149e144826711c2 0x152c5e887d91691 0x149c3c7878b0f12))) (q (q (w 0x1c62293c26711c2 0x1b563e087af14f2 0x121647084850a4e 0x1214293c17b09e5) (w 0xfac5e78d590956 0x1c2c210870c890b 0x1eac28e87688fb3 0x109432148138f96)) (q (w 0x104c38844258eea 0x271e389871b0e2a 0x2d263d882b31789 0x2a624e3ccb1138d) (w 0x1c5c38a87111342 0x16a405b870b0e36 0x1c624d0c8e1178e 0x2f1c47089a11962)))) (q (q (q (w 0x121624281391343 0x121425585270c19 0x195a242cd5907d6 0x1c2c38d870d17ce) (w 0x23845e385a9016e 0xaec15e8a1c96c7 0x28764708bc716c6 0x1f143c68d710b25)) (q (w 0x1ef43db850116da 0x28761558a1d0f8a 0x28745b1c17b1b05 0xb946ac83eb179e) (w 0x23245bb4a1d890a 0x26843068b6d82f6 0xb941738a1d0272 0x2f3a242c3eb090a))) (q (q (w 0x1ec24d0c289112e 0x1a3a50ec7b90db6 0x145c3d64b7996f2 0x145c3d84bc58f6a) (w 0x2f1447e8be78f72 0x27e434a4d598b52 0xfd46ac877d0c96 0x2cfc0e081e700ce)) (q (w 0x99c14088df1816 0x2f1c30688970422 0x12144d08bad10ba 0xe24195477d87d6) (w 0x12ac4b3853b099e 0x7a46058b3f0382 0x5ec108828103ca 0x21743be860d112e))))) (q (q (q (q (w 0x237a3bec48507d6 0x237c0e589a197fe 0xb944a382e713f3 0x2cfa5d6c4850efa) (w 0x2eb415d82bd0c7a 0x18345b182e71816 0x12143be82e507d6 0xd1e1a3803485cf)) (q (w 0x259a3bec94713f1 0x70404486730956 0x7940f488471196 0x302c4b88b3293f3) (w 0x353447e8bc49667 0x28743e148fd978e 0x349c3518424943b 0x5ec50e8ccd11fa))) (q (q (w 0x2fd41338b3f13f2 0x4e45e3885d112e 0x24c1088c0b0276 0x121417383eb07ea) (w 0x1a8e0368bda884b 0x10941728b630ef9 0x4cc1fa80930422 0xb961f5848505ce)) (q (w 0x1c52173c8e1138d 0x347438643eb9532 0x10843bf44258e36 0x1df444b44858f1e) (w 0x6645c0477d8422 0x16a242ecb4b1342 0x145c33448fd87ea 0x1ac30f49c78cce)))) (q (q (q (w 0x1e3c54e878693f3 0x292a50ec78b0f12 0x1daa525c2f7060a 0x2aec1c84a9d80da) (w 0x2a4618a8a909577 0x2d263888b490ccd 0x1b540f6862f05cd 0x2dac38942e791c2)) (q (w 0x16a405b87170e2a 0x2d8e155862f11c2 0x2dae31788e1173d 0xbac5b58b630da9) (w 0x1c42173c2e711c2 0x1c6c38b87151346 0x18bc47085a9016e 0xb9e19e82e704ce))) (q (q (w 0x1a5219ec55b1961 0x4ec6ab46d580d6 0x18f60ae863c9347 0x2d8e15e820305d5) (w 0x21544d881990135 0x2c7c3da409b95f6 0x26c62ac89bb19b6 0x198c38682b31439)) (q (w 0x26c45ce4a1d8f1e 0x19c46a3876e9363 0x12ac04d89b10e36 0xbc4598a1d0276) (w 0x14ac17382e50c1a 0x18824d8c2e71906 0x4ec596869101f6 0x2dc306802f0f12)))))) (q (q (q (q (q (w 0x320c4d8852b0e2a 0xe846a840fb85ce 0x1a3c61e86090d06 0x274250ec6911363) (w 0x1e2445a878b0a2a 0x183401780fb0266 0xa1c1048b7681f7 0x5ec464852b13a3)) (q (w 0x3ee07d82e70a57 0x189408586d50249 0x4cc09d866f0d2a 0xbc3c68719016e) (w 0xb9c29580fb0dc6 0xa6e14d860c81f7 0xb9e07d862f07ea 0x19c424889f15b1))) (q (q (w 0x1e2c2ac8d188a57 0x2d6a36ac60d005e 0x34543494b1f87a6 0x2f0a5b5c66d0e2e) (w 0x12ac4c78323076a 0x14ac5b5855911fa 0xb941fa86d50276 0x1b5630680fb05ce)) (q (w 0xfd42ac88f70b51 0xbc36a81330f16 0x1c6236ac0fb0c1a 0xfd434a852b1a2a) (w 0x1e34099813b0cde 0xb9436a86e3005e 0xc4a173c0fb05ce 0x14ae23a8477170e)))) (q (q (q (w 0x17660ae82870bb1 0x1d9236ac1ed18bd 0x26429e48fd8a32 0x9640f3813f19ea) (w 0x1df45f681c10512 0x8442ec88df10ba 0xa2607d82e505ce 0x223467a8b1f0981)) (q (w 0x14240bc82591666 0x302c42e877d17da 0x4e410885d911be 0x3ec17382890983) (w 0xf4c5b0428985ca 0x14f441483130792 0x79c12c888d19ea 0x2d8c0e0850917da))) (q (q (w 0x844605885d0ce6 0x237e143863c8793 0xa24099812f0791 0xa2607d82e705ca) (w 0x12ac42a89670111 0xa0466b853b0132 0x7a442389d116ee 0xa240bd81e51192)) (q (w 0x3ec17382111816 0x21c1ca40fb85ca 0x2417b800f05f2 0xb965448a248513) (w 0x1c6202dc05b06f1 0x2dc53842e78fb2 0x2dc09989a28793 0x27c433347d98e2a))))) (q (q (q (q (w 0xc5426549a38d1a 0xc0417d8a4a8997 0x292e0b7884693a3 0x2012444c0e91111) (w 0x14c0a04a8984fe 0x18bc6764b1f8146 0x2dc64887029667 0x2cce59980fb16c3)) (q (w 0x1c5a5b5c0e71775 0x2e456a4b9d855e 0x99c6594b9f84ca 0x2eee0738cc6975b) (w 0x7d42d4857316f9 0x108420a82b696fb 0x2eec3164bc38836 0x2dac3164bf5815e))) (q (q (w 0x56407b82a08c5b 0x27443168d0d02aa 0x2524153462d87ee 0x1961d5806496d7) (w 0x2ffe39585170e59 0x299a54bc04f152d 0x145c2ff4a6780f2 0x1b6c3964cc78bca)) (q (w 0x32666c72b0e62 0x2f9c2d44ced8506 0x1f6c28b864499eb 0x292e1068a4a8fb7) (w 0xa6a13cc27919b1 0xa6e07d82cf0c5e 0x1c0c05b8bff0b51 0x253a66ccc91059f)))) (q (q (q (w 0xbec2e0839107a6 0x28b605c8a2c9a2b 0x1d9c68ac0831a29 0x346628b851d0f2e) (w 0x1ea428c8d150ec9 0x28b46868d190f26 0x47268ac46b05f6 0x73633981cd0396)) (q (w 0x251405f88d118b2 0x145c28e86450ece 0x23440e680108ce7 0x14643b28945017e) (w 0x19cc3c987a90c86 0x9fc4e3863d1a2a 0x276c236847304ce 0x308c5ef82af092e))) (q (q (w 0x18bc14d8cd9059e 0x336467a80fb1666 0xb3a0e6c0fb0c5e 0x19ce07d862f19c2) (w 0x1240278ca303cd 0x34541038cec9847 0x34643c9882f08ba 0x208420b83d31846)) (q (w 0x2f9c3ed80e71786 0x18b4525867317be 0x108421782b71112 0xa6c16781cd0836) (w 0x18bc599849101f6 0xa6e360886a839b 0xe32167c8fd0f51 0x32c4212462d929e))))))) (q (q (q (q (q (q (w 0x132212c49118ba 0x299c24d8be9072e 0x12c08984250c1a 0x1794663833c884b) (w 0x152c496433d8d3a 0x2f9c5ef8bff138e 0xcf408885a9178a 0x2f4a19ec42516c2)) (q (w 0x152c157842588e6 0x2f9c5ef8bff138e 0x3ec0898673178a 0x214466482608ce7) (w 0x53c0a5869d109e 0x2744444867317ea 0x106c210842f056e 0x2ccc24880fb067a))) (q (q (w 0x1d9a0e6c62f039a 0xb3c19ec5170a3a 0x1a3428b868e859f 0x1b061dc8ca08ce7) (w 0xc56a80211631 0x10ec57047db800a 0xc9c606482f807e 0x5e43ed432782fe)) (q (w 0x169c2cc8a808fb7 0x193c34888fd83ea 0x198447e8778925b 0x1dda47ec92d091a) (w 0x26ca496c68f091a 0x32545fe49d186b2 0x1822525c03f0516 0x19ec3488a818a66)))) (q (q (q (w 0xadc47e848d0262 0x218c4558a4b0306 0x285a47ec03f1162 0x30dc4d988fd10f6) (w 0x21943ed88b10012 0x21942558191007e 0x11dc5c5892090f7 0x12d41e983210626)) (q (w 0x10ec4178415082e 0xfc004887b01d6 0x20be13f87d48643 0x218a43dc8c312ed) (w 0xc7435244938926 0xc7601f8a17076a 0x1a3434984a90925 0x124e496867b0d22))) (q (q (w 0x123438581ad185d 0xc84458831d0926 0x644432892d1156 0x2b5218ec8650956) (w 0x1418e80230042 0xfe45cb431d8fb6 0x14045c143f98b46 0xd644b1838e8927)) (q (w 0x1e6c5a18a4c91fb 0xfc48d87a30f26 0xea447e49778836 0xc84004800512ee) (w 0x3ac1928417007e 0x21458c48fd863a 0x23f600188fd02f2 0x1a2e345848f0ec5))))) (q (q (q (q (w 0x283420b83d31581 0x1d8e004803f1236 0x25de3488a890c55 0x1d9c3b484930edd) (w 0x1d92249c977091e 0x124a4bbc68d091e 0x104a249c03f087a 0x1d9c3b4876f1aaa)) (q (w 0x60c09d8a1d091e 0x2832209c03f0926 0x23340758413180e 0x2d9445b89770642) (w 0xc74075800511fa 0x1a4424787688827 0x3ac0028b648927 0x26542328a1691fb))) (q (q (w 0x265601f831d01d6 0x2876315848f0c75 0x168c2d3813b1a85 0x60a525c1ed007e) (w 0x20940f68a4b0fca 0x2b540b481751042 0x233400285a70b32 0x2e2c21e8a1d0642)) (q (w 0x3ac3b18477061a 0xc7401f80090d16 0xc862098995116e 0xc82209c97d0d2d) (w 0xca460643218fb6 0xc7618e832102fe 0xc862f1848f0d51 0x1d8e34b848f0edd)))) (q (q (q (w 0x10cc206885f0719 0x1241c947e5807e 0x2ce4437800c9043 0x210c24685e290df) (w 0x1dd4246868c92fb 0x1de42468690932b 0x24941fc8a4c9497 0x1234269869311a6)) (q (w 0xa8468643f9919e 0xc740aa815901ce 0x1e9c54c87a282ab 0x244c3d14a4d8f3e) (w 0x1e6c3cf87970f4e 0x16645a1858c9513 0x1daa2c6c7a70a02 0x123c3b34ac1891e))) (q (q (w 0x2b043494b398d1e 0x2d961e98a1a9583 0x106c54c4b839242 0x1984159858e972f) (w 0x306c15b870b0266 0x218c46783f90a02 0x16644ca8a4b125a 0xc543e843f9807e)) (q (w 0x246c2548359071a 0x1d6c3dc87a70f86 0x2eb412f4be9807e 0x11ac022888b016a) (w 0xe443f2838d0812 0xfc2cc891b06b2 0x1e7a5d6c41b063a 0xbe41c64a999532)))))) (q (q (q (q (q (w 0x2a645d68bf585ee 0x2eb6269841b17d2 0x1f8e2cc8b430fc5 0x32c03381090241) (w 0x2234340839508d6 0x217c3fb82fb05ee 0x106c2d38bad0fc6 0x20323fbc03f0866)) (q (w 0x11ac02285fd016a 0x1f941c683150812 0x246c25483590722 0x1edc3ab87c110be) (w 0x167c2d187f70f46 0x1fde01f8433063a 0xe3417b8a4d1369 0x106c3fb8461093e))) (q (q (w 0x97a3fbc03f0872 0x11444580b51016 0xe343f28409162e 0x166448d83590722) (w 0x106c18e803f0b3e 0x4c2fc480b97ea 0x217c405480d801e 0x1ef4600880d136a)) (q (w 0x10cc18e87f70f36 0x2d223fbc03f0872 0x2c5c022888b0222 0xe441c687e50812) (w 0xfc2cc891b06b2 0x217c5fa8793063a 0x1ebc3c98d2d136a 0xfc21984390fee)))) (q (q (q (w 0x5523fbc3f9063a 0x55601f81150266 0x1f42405c1e71591 0x16645ca87c30952) (w 0x7dc40547d189a6 0x202e01f859903da 0x134c3e8861f0a5a 0x12f23e8c5a30b32)) (q (w 0x163a25ec59f0b46 0x17b4054480d8b32 0x136440685071102 0x1c5415984a9097a) (w 0x1ecc60087bf0f76 0x1f44335874d0f32 0x11ac0aa81130096 0x104418a83850712))) (q (q (w 0x167c1ee83d3082a 0xe5c1fc888907ee 0x1fdc01f84a7076e 0x1e5c48487a68153) (w 0x2a442f41558f36 0xfc253839702aa 0xbdc20840a98fee 0x2a2418944bd85f6)) (q (w 0x11d422e84110632 0x12f401f846d08ee 0x12c4058aba89b3 0xf4c208846b0712) (w 0x17f4312885f06be 0x1e8c3e287bd0f6e 0x136425380a9076e 0x12f4444831d007e))))) (q (q (q (q (w 0x2d22054c3f90fee 0x217c1e9846b0226 0x12f401f8599094e 0xc4a26cc35f0f26) (w 0x11dc23a845d018a 0x1ebc3c985e509b2 0x1fdc44484bd0152 0x2a61fc831d007e)) (q (w 0x14042368b97147d 0x1d8c46684d31226 0x25dc2498b391582 0xfc2d185990152) (w 0x1234540867a8153 0x1aac1458183056e 0xebc42f86a10aaa 0x218c4d984a7076e))) (q (q (w 0x22ec4588a4b186e 0x52062c0a9007e 0x213442785f90a66 0x11ac0c1813d0226) (w 0x1aac07383850516 0xf4c2aa84150822 0xedc1d7885f1442 0x288c44484b5097a)) (q (w 0xc7401f80c50876 0x2fe448e40c58152 0x22ec458885f1366 0x12d446c43f9807e) (w 0x11841fc843b0822 0x31423b847508ba 0x316054831d007e 0x12fa1fcc4bd1705)))) (q (q (q (w 0x2474253850788ba 0x12f41fc830914b2 0x314432868b1626 0x60a054c03f0152) (w 0x1fc460940c5900a 0x22fc45888bb1366 0x2a2c567803f076a 0xed418e88bf14f6)) (q (w 0x2c121fcc0a9007e 0x29022f6c6a50962 0x1a961898b0d0632 0x1ac653d84b10d61) (w 0x21723e8c1ed17ad 0x2d4434826503be 0x142458b80451116 0xe443f288390812))) (q (q (w 0xc3c181847710c2 0x10ec21c86b10bda 0x2a401f83b5063a 0x12c4189430387f2) (w 0x11d42308a7b161a 0xc0c4c584bd08ee 0xfe4054803f076a 0xc3e1488ab68607)) (q (w 0xfe625884b30a6d 0x135229bc30310c9 0x2cac30544d581d2 0x29922f6c65f0e12) (w 0x77c02847e5879e 0x21ac56a885d03b6 0x1fc61ae85430816 0x7b42478c5f0cf5)))))))) (q (q (q (q (q (q (q (w 0x176456c89a10bda 0x1d8c01f80a90276 0x1c223fbc3031672 0x276c20982af091e) (w 0x104e3b185a704fe 0x60c26087f7116d 0x2a43f881130826 0x3c345891b119a)) (q (w 0x287418e84d50642 0x14dc181803f087a 0x246c41c850906ee 0x2a451184a70872) (w 0xc84007868b007e 0xc74181853709aa 0x98646b82608983 0x246c22e84bf13d1))) (q (q (w 0xc8400784c108ee 0x2a418e868b09aa 0x130629b8303007e 0x3c491891b16c9) (w 0xc7434584d50642 0xeec1e085370606 0x2a601f80a90982 0xc0e24684fb0e15)) (q (w 0x168c181897f0cf5 0x19ec551862a8607 0x169c0c182b7091a 0x149c18188aa8983) (w 0x11ac1a884c11906 0x115c07783e1015e 0x1404467831d0202 0x194c18d88631496)))) (q (q (q (w 0x13ee05488651162 0xf6c22b81051459 0x134235453787c2 0xd4418147f186be) (w 0x4ec09b84c08607 0xc0c1c847f7807e 0x1fdc43288ab010e 0x149a181c8cf10c6)) (q (w 0x1fc418185d51462 0x140418d84fb0a6e 0x218c255892d0ca6 0x2a452588b1063a) (w 0x13ee01f84a710ca 0x4c416e88c30cf5 0x22ac04381f5091a 0xa2c0bd8183056e))) (q (q (w 0x2e4516826504ce 0x16641ed800b0166 0xb76054831d007e 0x99c14580c51155) (w 0x2d4132825f02f6 0x1fc4235897d015e 0xe44222831d05ba 0x129c45889b306b2)) (q (w 0x219405488bb007e 0xfc62a8a4b09f6 0x2a443288b11176 0xba443e8010818b) (w 0x113426184c1042e 0x13fc1ac8b050a76 0x22b404383030722 0x1fdc49688b11176))))) (q (q (q (q (w 0x12ac5008863119e 0x2b2c29b87f112fa 0x2a401f80c51316 0x130216ec31d10ca) (w 0x79443e82830422 0x5ec46581b50022 0x28043f8897d05ba 0x218c56584ab0a6e)) (q (w 0x262c05488b1063a 0x233c01f80c510ca 0x2c1ed87f085bb 0xc0e255883b010e) (w 0xdb429e8391012e 0x297426f84451366 0x22ec18e898b05ba 0x31405488651162))) (q (q (w 0x22c4062852b007e 0x316054803f1176 0x215216ec2f913a1 0xc8c24a81ab02a2) (w 0xbe402489990983 0x24ac42c83230726 0x2a425b831d007e 0x317c38444fb818a)) (q (w 0x124c4d8848f1aaa 0xc8229bcad91672 0x2ba2329c00f0026 0x12ac64185370a4e) (w 0x2a401f85a70276 0x123c33d47f789f6 0x276c157880b8e12 0x1d8c3fb818304fe)))) (q (q (q (w 0x10f450e88cd0b4e 0x13ec062803f094e 0x21a622e84108fef 0x11d448d8313063e) (w 0x1a2c32987f708ee 0x314054831d007e 0x139448b47f789f6 0x12f423b84750626)) (q (w 0x1fdc21d84b51446 0x1fde06280a9007e 0x16642a184091021 0x106c51188cd0b3e) (w 0xc7432984a71236 0x2a401f83f9018a 0x14f22a1c4fb0fee 0x119c5c284c3124e))) (q (q (w 0x5ec45b8ad90a86 0x169c0058ad502d2 0x2b043b1854b0b46 0x104c0c1813b0956) (w 0x129c21e8a1d119a 0x2a427d80c51446 0x11aa233c03f0fee 0x14f458282e9158a)) (q (w 0x30d4008454387b2 0x994131822d05d2 0xf645c285430986 0x104c0c184670642) (w 0x246c21e8a1d119a 0xfe418e8653094e 0x12ac50080c51446 0x1fdc05484fb007e)))))) (q (q (q (q (q (w 0x104c20688108827 0x202c48581830266 0x106c2cf85990956 0x1d8c2a5843d143a) (w 0x288c46680a9094e 0x13ec56080c5007e 0x1fdc1fc86530a56 0x2a418e803f09f6)) (q (w 0x22dc424891e818b 0x168c2d3816902f6 0xed40548b391016 0xbaa209c0c5007e) (w 0x2d1c13384679b06 0x211c45b85ed091e 0x104c26384d10a6a 0x167c2cc813d139a))) (q (q (w 0x39c4448321078e 0xf0418983d3082a 0xc7432983bb1236 0x1d8c560868b10ca) (w 0xed405484ab1672 0x1822209c0c5007e 0x61a27dc617091e 0x13c45e88b71092)) (q (w 0x2ce40c1846b0092 0x104c09981131016 0x222419083d30152 0xc4c23a88651236) (w 0x194c1dd868b0782 0xed41e384fb063a 0x161a0c3c0c5007e 0x2ea417488a511c6)))) (q (q (q (w 0x5ec41d884711be 0x14dc2998ae90306 0x124c05485a709f6 0x12ac4058763030e) (w 0x31425288890642 0x104e18e8865007e 0x16640bd8991116d 0x61c24980a90b4e)) (q (w 0x22dc0fa8bd48a6f 0x14dc263884709a2 0x4ec0508183055e 0x124c1cb80a90b46) (w 0x2224190880b030e 0x219401f80c5094a 0x12ac3b18413063a 0x12f41e9885e8643))) (q (q (w 0x12ac04d843b14b6 0x24ac0c380c5007e 0x104e19080a9096e 0x7dc61e848d0c31) (w 0x19ea29bc8f31496 0x14da2a1c70b091a 0xfc19083b7072e 0x14de0c38a4b018a)) (q (w 0x185e58c804b08d5 0x133c1c48385117a 0x31429b88ab02f6 0x12ac49680a90642) (w 0x3fc65285268fef 0x20c5cf896101de 0x14dc455817b1076 0x1fdc1eb83e512fa))))) (q (q (q (q (w 0x218c42f892d0956 0xfc20988bb1162 0xc840c380c5063a 0x12f442b41878152) (w 0x127c05484b71256 0x215a054c0c5007e 0xfc05488bb1162 0x2a60c38321018a)) (q (w 0x1bba062ca311841 0x61e0548679091e 0x10f42a5894b1439 0x288c25388cd0836) (w 0x219401f859f0b32 0x153218ec1870ec6 0x2332190c00b015e 0x230c59082711082))) (q (q (w 0x4e409680ff0306 0x283420a832101da 0x129425e8b8b07a6 0x61c34588650152) (w 0x194a209c03f0776 0x104c5b2448f8012 0xf041dd89231236 0x123c3458865007e)) (q (w 0xc841b4846a8827 0x2a420a8b6f015e 0x287c4a8453790ca 0x14dc1e7895b119a) (w 0x166409d81390796 0xe5c0c3822b0b46 0x202c20984930a02 0xc7425287631672)))) (q (q (q (w 0x14da0c3c03f1582 0x13ec5ba813707a6 0x12940c381830a66 0x123c3458865007e) (w 0xc7420984930ec6 0x60a0c3cac11016 0xbe44cc431d8272 0x1b1c108885c8827)) (q (w 0x242c32a818310b6 0x1be434d86310222 0x21a27dc1090152 0x250c099813b0efa) (w 0x13ec2be853784ce 0xfc2cf85990a96 0x15360688c6c89f7 0x1bfc34a864b0a6e))) (q (q (w 0x13ee054803f09f6 0x1bf4090c0d10241 0x169c27d86490d26 0x13ee08480670152) (w 0x1b9c33d81210c65 0x19c05485a709f6 0x8ac32e41218212 0x1a5c38087c50c9a)) (q (w 0x11ac09087c30e36 0xfc50b80a90fe2 0x142420481870722 0x21641c688390d62) (w 0x106c0c383f90826 0xfc21c843d0876 0x60c157880c8243 0x72c48281c705d6))))))) (q (w 0x10e605484ff0a16 0x4f448281c50391 0xde408c808f00c6 0xe3423582f71236) (w 0x10ec05484130722 0x18e3f8803f087a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,8523328107792261324935),(23,7121267441558950232111),(24,75263602025642968384438417),(31,1835103),(38,114363102093451),(42,990907380299702411),(45,71334740861516989502693515),(49,4787213233618635287578882424299615),(50,72845492303143909704466573),(62,792729752825897095),(73,95663820357678),(74,114910240563337),(77,9150666051479267893455),(84,1499231),(91,516155),(94,7869792829053270832865959347404818),(98,127008761110697),(100,4381525416582647045594305558364296),(120,117659959230615),(121,47832447049742),(125,1116998822741934174),(143,14362787926),(144,8892321554757467111519),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,1000285777286411091199117246489),(170,8855468546222619091024),(171,873793445264703622),(172,873797843311214726),(179,107214464712872),(181,8486321961477389803534),(182,10847144907794660253702),(192,69823804979453883109982342),(193,12885680192),(194,1035927981128999046),(195,14765637727),(197,13282196230454150496295),(199,596757225045801650684908077250),(200,1040455772629557383),(203,126455515504777),(207,109413823348873),(210,70124486732194071539032209),(213,7969961822627082592394),(215,2150183021712667094620374800023562),(217,11678351531),(218,11544125578),(225,1121528813870096557),(230,614087779472288341232139903070),(253,123616834470152191827386402),(256,2271877479334687806636249575604240),(269,1040455771018895529),(274,117655731068958),(279,12215287987),(280,12081062034),(281,12215279762),(294,38690016845525741130407959),(297,571996609764109536384279568406),(299,1121523863517585558),(304,64079857665644473118539925),(316,1393961288191071251883911695776010956788064290),(324,113812541128848),(333,8486452634044761030790),(337,32989308665898),(338,562982392370012186),(339,32989308600346),(340,32438948806682),(342,436884901942657053),(346,123617277192009961460531234),(347,14362869846),(351,12886450332),(352,16644833409),(354,5050916748228279694519476251271227),(357,436884902009831455),(358,819754099772031039),(359,15436726383),(360,7600851288121161212048),(366,9187505493132019622091),(370,8486331036855090684078),(371,1117015867252219962),(375,531476438915244054),(383,14794739153262386675778),(385,315820422423669198760766586607345880653958),(391,616559429491433382307091914888),(398,123705326559296),(400,8117513261617339621523),(403,127007486042247),(405,8523413693231168536710),(406,1035941177416278150),(407,819740354534367366),(410,1044962121035858055),(414,13825335399),(416,797205861105492048),(419,8892123369431062618246),(425,4058770143805031686186),(426,576496490458308633),(427,1486246156249423882),(432,113263389532298),(435,873796744135131270),(437,4353949547791886106646),(442,8892326058356624605360),(449,4058639521273291726862),(482,1085494517279621265),(484,355816808235876369),(485,1080981022584717456),(488,616564265785070719723181228206),(490,972895731307430035),(493,117661972979858),(501,72540161407894961613635642),(502,119309226336310),(506,16174817343),(508,16175112400),(510,35063091947850996377903154),(521,8412728726839155613899),(530,4612208489314839396381),(539,8486322025256245641350),(540,614090803779166800909397909563),(544,8412692696941886718105),(547,16443482301),(550,8412728726838417309849),(552,1121523314298642585),(553,1085463728604979342),(556,8892371089404491858087),(559,64986515114354246910296094),(561,15571148998),(563,869295895434625190),(564,819754099772031030),(567,123315045737123898500644930),(573,34760565381075355736399919),(574,1026942224498704541),(575,8412728729037172129949),(576,68917073725758914401157277),(578,1008923972597653593),(579,62128917250127),(580,436881601528569878),(581,463918595744325646),(583,13826023519),(585,131955220676703),(586,1040450275608486035),(590,8523422700980246069390),(597,227),(598,13282155690358707970088),(602,16711983320),(604,316948619769650501590033653808),(606,14497276099),(607,70428415467721786926940354),(608,69823436044572409723961478),(613,7342335619424583933977),(618,8486470661088258187398),(619,1008923974476578905),(620,39881505372515223284170503849406939231),(621,1085494518957662409),(622,1121523315305357481),(631,1080992019110232232),(632,1117020816129196200),(633,9150666051479267508390),(634,38690238436165147829960747),(635,563012083009732682),(638,4058765635257266298927),(643,70428415490240335155151042),(645,16108069036),(646,15906611372),(659,74962256293718160435437736),(660,122408351372412926619615298),(661,8892371100401353334978),(663,927820695726727249),(665,563012080190840849),(673,14362075194),(675,4612231018861203963954),(678,4243016880121228550169),(679,824254948606820487),(683,16443408564),(686,16643973207),(694,117572463712091412198244406),(696,4612231019409416134716),(698,38690090875711259589197872),(699,38690238458672699398389817),(710,9150616447004193841244),(735,117570471193471488694116358),(736,8486466158039661658246),(737,14942159955973048975366),(738,14315123789751604543522),(739,15089887040847405711394),(740,963817602411536399),(741,3186967),(742,972895730972352647),(743,62128917282895),(744,83570333179928),(745,123314861355260900778098742),(746,1040432681274695830),(748,1085473625350676636),(749,945870834471878810),(750,80273610948675),(751,2028448957264014187361744988487686),(752,1040455772629491847),(753,80273610948638),(754,1035908187906162790),(755,15052993570294320398402),(756,6161743979463571816470),(758,7600761188636863086639),(761,80273610948722),(762,16443408573),(764,1080944184179867760),(765,702641815480746012),(766,1116972981198831736),(767,80273610948714),(768,136355079839911),(769,47832447049754),(770,75262753538480817680253084),(773,4612167936026263920666),(774,11677712430),(778,508960089509019662),(779,66498668621138906093764750),(790,72846193301955953345216706),(791,16644882551),(798,101167352111273),(808,64685206127272410331078795),(825,15435948062),(826,436896997308817433),(827,75264044999737504878420162),(836,7158124910807975280774),(837,15369617503),(844,1121523315976560841),(845,819735405792378934),(846,80273610948666),(848,75264635363109006095352008),(849,3210089287282965291025),(850,4888625281939088201115227999797442),(852,927821796849270862),(853,9187559539074112348340),(854,1085495065357689003),(858,132506721951920),(860,564559297937638673671957897362),(862,1085489020191482032),(864,132505043869835),(866,98967590600828),(868,16443449524),(870,1121523865061171369),(871,1121523865128206516),(872,1121523863249158325),(873,355820107844632593),(874,797195961876471822),(875,100067437764751),(876,116009685147786),(877,4722884455657577889854),(878,1121528813870399686),(879,972895730904776839),(882,113261912383542),(888,4722897966455855734831),(927,968391031765778567),(945,13825441887),(960,1040455773166289031),(995,8264925050529462878257),(996,1080969473349263407),(997,126457662546031),(998,1026942225639678146),(999,113813011112078),(1000,6530642833789474390030),(1001,131956831797359),(1002,576496490189807633),(1003,3800470679781707800623),(1004,1080987618579972175),(1005,12282355847),(1006,1116971880411979792),(1007,932357836364963985),(1008,4722875425365827190801),(1009,74961849969890452038213720),(1010,7785048479891305848927),(1011,436897547735801887),(1012,508963937799643153),(1013,423374101181284366),(1014,8855473062466563088465),(1015,4722897969754994884670),(1016,990907380702765195),(1017,4722911482203211235383),(1018,9039931532844889342146),(1020,68916778559838786648817806),(1021,4722884455657577889851),(1022,8412670175645416308881),(1023,68916594069877852527411339),(1024,33249260347934903160397866),(1025,69521204589655556948672646),(1026,62126769504303),(1027,8855139778499468304443),(1028,75264635363083714307678375),(1031,1117006520397512823),(1033,131956832059503),(1034,8412683683694915035271),(1035,136354878636151),(1036,131956831281259),(1037,1013428126947156118),(1038,1116992773347090489),(1039,119310837670039),(1040,936862535571259531),(1041,68723839295536),(1042,132506722082992),(1043,109962371203209),(1044,118211527385238),(1045,106109314777104),(1046,1008889887065841751),(1047,4722911454161839267857),(1048,3468267139272943017998),(1049,436879402505281550),(1050,4722929468561355661368),(1051,4612122903329330626591),(1053,1044962122311065775),(1054,559606930624056423382736355374),(1055,1121523864993988761),(1057,963850593868234838),(1058,576496490458341424),(1059,96768768655499),(1060,1085491219280551951),(1061,15033958529),(1062,86322065752122),(1063,80273610948732),(1064,864771402066083904),(1065,1008886590141939808),(1066,1040455773166624934),(1067,8412728729037776216258),(1068,1040449725382910154),(1071,8412728724089973891266),(1072,1085491219147604166),(1073,14362312799),(1074,14362984543),(1075,13087506587),(1076,121510532145350),(1078,516126),(1079,68915892971990466314748043),(1080,563016478237351991),(1081,1040432131183337622),(1082,9150593984536427307062),(1083,1121530462063755417),(1084,9150593972441799458873),(1085,702613773034676272),(1086,828762948898177171),(1087,869293696008290350),(1088,14315123807345938333762),(1089,1008923428546789520),(1090,136351656632350),(1091,8892371093803075444872),(1092,118761685704851),(1094,14430003350),(1095,136352327721024),(1096,1116998272918937664),(1097,1117015865104982112),(1098,117660630048832),(1099,1085473625686343855),(1100,8658034718),(1101,136352327803005),(1102,1121524408642306150),(1103,1040449725382910094),(1104,869292043183980590),(1105,9187528005075795230806),(1106,1121502422369714342),(1107,131951596937240),(1108,8412683685340961161351),(1110,7674777888649368436870),(1111,1035945575462789254),(1112,15369683039),(1113,1425471),(1114,516143),(1116,16107036702),(1117,14362894431),(1118,1040432130981970062),(1119,1035945575999725773),(1120,13825335326),(1121,85766269542459),(1122,85769557909565),(1123,927847083804196911),(1124,15503745190),(1125,8892344067255361183910),(1126,136353267253343),(1127,136353804124255),(1128,828762948898070675),(1129,6913024030),(1130,1080943079298834479),(1133,4058499894839288782862),(1134,1035923583082487942),(1135,106115154436265),(1136,16108011631),(1137,16443138194),(1138,869295345141883022),(1139,15436791927),(1140,126454307012635),(1141,16711983288),(1142,132505715417264),(1143,72543814295617704243101838),(1144,16107552879),(1145,563012083009585200),(1146,123152752181295),(1147,123156980162656),(1148,544999333096251417),(1149,1080987070167130256),(1150,118209782341767),(1151,1040445877024571527),(1152,562985691710423069),(1153,391843957598208031),(1154,1116994424628682904),(1155,517946946456313882),(1158,4722929496600915484701),(1159,15369437304),(1160,508960090515767313),(1161,4612231017211802509404),(1162,8412683687543608770754),(1163,1121523865866707160),(1164,15906472108),(1165,8412728726839155589314),(1166,1121523865866666196),(1168,75264487744119319828267208),(1169,8892357587952331268290),(1170,136347294523422),(1172,72543814313632103021019278),(1173,125908511481958),(1174,14362165343),(1175,563016481593065532),(1176,563012083009683516),(1177,936862533691826311),(1178,75264524651099022461124785),(1179,4464503913093844484121),(1180,6494042121949904592922),(1181,11879669898),(1182,5050916748227246663339448310677564),(1183,562985691508981786),(1184,72846488431799445993537592),(1185,1116998270905163831),(1186,7637866378407462453382),(1187,1085473625417785500),(1188,136351119769643),(1190,4612231017210728382493),(1191,8892357580805304344770),(1192,136904768684244),(1193,128107534688406),(1194,33248374904215516744040465),(1195,309521584070567438007828676663),(1196,8855085706165807865899),(1198,4722659250934244638749),(1199,4243215040154167599151),(1201,8486326528305781686415),(1202,864757652734271518),(1203,127008760782983),(1204,4169459592354651783182),(1205,4353683833214512390169),(1206,4464643520833666670617),(1207,562982392370028573),(1208,1085482423054205080),(1209,299617157061771050655619997721),(1210,972895729025728659),(1211,126457662455903),(1212,103915594293390),(1213,96218677321870),(1216,134704537428114),(1217,968375087236792473),(1218,132505044328590),(1219,1121528813870399654),(1220,35666521691354353029759001),(1221,1085491220020134095),(1222,1085481871218172070),(1223,13825335343),(1224,4722875425365827223599),(1225,83568722632727),(1226,126458199326815),(1227,7084252354570109820987),(1229,68917073721256414755258518),(1230,34156212967058508257304590),(1231,52231164854320),(1232,9150670554525783654568),(1233,8486204891529665273878),(1234,1013428127551529110),(1235,1121523862846480534),(1236,123615100291544634567647238),(1237,1040449725315760270),(1238,1035937327380496551),(1239,5276264235128024588326),(1241,9187505493132019597506),(1243,8412710711340798976150),(1244,12081062039),(1245,136349106495504),(1246,4612231018861204095058),(1247,864749956622573611),(1248,936862535705477262),(1249,1026944424931295426),(1250,576496490391142429),(1251,126454307086364),(1252,391847254522282009),(1253,4611978784842115702810),(1254,9187564043225643098295),(1255,127558852468911),(1257,4612217503663067480126),(1258,127007620407462),(1259,391845605254864921),(1260,1121520016703504534),(1261,544971293200973880),(1262,1121523315976626377),(1263,4353940568632795340862),(1264,117269494144196338226946082),(1265,109412682498185),(1266,1121528813870252208),(1267,423370802646433814),(1268,1085495068847743184),(1269,571997214079711165617330774162),(1270,69520909405721580576882834),(1271,122105197422654854925770786),(1272,423370802646458390),(1273,1040449725517127830),(1274,7674777888649368625296),(1275,569517707998462831072566902934),(1276,648576623611994127),(1277,3468343704314898989073),(1278,3468343705964166430737),(1279,8117531279314249793682),(1280,1085494518957400233),(1281,8596714223584733315142),(1282,1035925232752582790),(1283,4722929486155689426973),(1284,819750800968704143),(1285,8301818543626697916550),(1286,118761685926023),(1287,114363102478471),(1288,1121530462130856089),(1289,8412692694193309008011),(1290,9187564043226314367183),(1292,38690090871215907842482201),(1293,69521204589670402503540930),(1296,616567892894588977933727752392),(1297,1121520017039089872),(1298,8486331036855090659496),(1299,1121523865061171383),(1300,562985691509047338),(1301,130307229155533),(1302,116010826260627),(1303,1121523315976634537),(1305,1121523315976364201),(1306,571996609764141089622841983056),(1307,70126220951341723301773506),(1308,74962256293718159898493070),(1309,1121530463808970968),(1310,936862535235461255),(1313,3468253628474060939289),(1314,1080992019110232231),(1315,9187559539074112323751),(1316,616559428347311871236395253830),(1317,131955757547615),(1319,616563661100750440629039333570),(1320,596758433233287575521941274694),(1321,1121515067826962569),(1322,4243233079294843084879),(1323,4612203964823819755546),(1325,1040450275608510671),(1326,1121528814205984976),(1327,4612217505313207337022),(1328,576496490122706969),(1329,1121530462130938039),(1331,1085463728873414795),(1332,1085473625216540847),(1333,4353868498943659786262),(1334,1044962122311000233),(1335,576514084523606095),(1336,355818457503318033),(1337,436883250795986966),(1338,4612194984016132972623),(1339,101167352152230),(1340,4722884457306845331515),(1341,132506722107596),(1342,616567892008685832004040491088),(1343,1121523865061089449),(1345,132506990485680),(1346,9187564043226448634064),(1347,562985691509022737),(1350,1085495067505336465),(1351,1117019159076413545),(1352,118761684787223),(1353,7158129430352400441490),(1354,1121502422705299632),(1355,114363102224523),(1356,8449171802240433578072),(1357,833236304170303536),(1358,927804197481619471),(1359,1026919683100868776),(1360,4722884457306241294398),(1362,563003286044147741),(1363,616559429417641872169948921904),(1364,8855401009271242760281),(1365,1121523315305275561),(1366,616566985868164851538708725954),(1367,7969961829223548510375),(1368,9187559539074112315559),(1369,972895730301067417),(1370,130305953980587),(1372,127008761258150),(1373,62569364289242712597422128),(1374,833236304170303548),(1375,1040450275608019079),(1376,13825359967),(1377,8855486620551492485288),(1379,1035947225669755014),(1380,1013427025824710702),(1381,132506654998729),(1382,8486331036855224877224),(1384,75264192533108759976198192),(1385,8560329705972183711912),(1386,100616455241874),(1387,1121523315238314134),(1388,113259361722383),(1389,75264524556531677361733805),(1390,9187505488733838868674),(1391,1085463729074946190),(1392,1040450275608289415),(1393,70126220951343373106135234),(1394,9187505488733100589209),(1395,932356186829086859),(1397,9187564043226448634072),(1398,136905372664009),(1399,132506654875817),(1400,1121523865061171353),(1401,576949579437753854169768378502),(1402,9187518998982964994201),(1403,680096874207895578),(1404,131953610055734),(1405,1044962122311327951),(1406,8486479672687237652682),(1407,1121515068766748853),(1408,9187564044322335940742),(1409,8486322025257252274310),(1410,132506722107595),(1411,9187564043225576104141),(1412,8006855317922267128010),(1413,75264524628591471295561922),(1414,1085485721589465289),(1415,1040449725382910157),(1416,7121294492848293650486),(1418,8117513262166759915663),(1420,96218408665226),(1421,1049465169229701254),(1422,1040428282691272873),(1423,4543774792309250173201555955736712),(1425,427874953908863002),(1426,6161707950666083065870),(1427,4722875446807444717585),(1428,355818458577100822),(1429,113260167282715),(1430,131951865233435),(1431,131950053392449),(1432,927847080649941007),(1433,9150666050926625685598),(1434,797233348962942992),(1435,98967590600818),(1436,13825294431),(1437,7121253957703337918578),(1438,8855139796093801996316),(1439,8412526042313250930856),(1440,1491007),(1442,4624869764775942602002249773301894),(1445,132506721845420),(1446,864790096045736000),(1447,8486443636193032790150),(1448,12416573609),(1449,1080977169931051089),(1450,824254950485901447),(1451,8321884203),(1452,8486452642841458229398),(1453,72846340947976033335263408),(1454,16443400371),(1455,1040449725315334291),(1456,1572927),(1457,869295894897729693),(1458,69521204589672051770982594),(1459,124806650757288),(1460,968374537145409671),(1461,9150368752869824749594),(1462,1040432681274704047),(1463,7969961829223346929810),(1464,1040445325188653191),(1465,1040455770549117063),(1466,8412728724089973784721),(1467,8523269561548874842287),(1468,100616522031134),(1469,9187577558973266985127),(1470,21270102383928393625506305220456988719),(1471,123709890822174),(1472,96768768704678),(1475,132506655137993),(1476,1121528814205984944),(1477,72846193360509896266252482),(1478,8892357580805304238225),(1479,62569069330520607659778214),(1480,74055119180119577168830658),(1481,1080990368768385136),(1484,563012083009781840),(1485,131957033476281),(1486,68727127679037),(1487,116010759012502),(1488,8597218682273772396691),(1489,1013423729169260689),(1490,1026919682631073959),(1491,118761685573767),(1493,1117015863091470423),(1495,8117513263266808783002),(1496,136905372336297),(1497,616566683673612449276073984144),(1498,1103483076057931942),(1499,1121514518809747640),(1500,9187451444437322227862),(1501,6752197464743073595478),(1502,35667112144808293027143702),(1503,1121522216330772632),(1504,8855364996965891448886),(1505,7748497284557959864409),(1506,15435972719),(1507,16644751479),(1508,1049465169229701263),(1509,927841582420713487),(1510,4169243410226689130510),(1511,15033810990),(1512,4612231017211601076286),(1513,563013731270271036),(1514,4612194985665400274992),(1515,4058576456583313965070),(1516,10470252679),(1517,391847254522273806),(1518,544988887534731344),(1519,15435948090),(1520,9187564045974489211056),(1521,74960522106096258035064984),(1522,128106460790951),(1523,15436054639),(1525,2914864819260679757841),(1526,130303940485286),(1527,7158129430351393734795),(1528,101167351849095),(1529,8412526040113757872262),(1530,13960339651),(1531,5050914272351927793952714355212432),(1533,16443400372),(1535,126456723005504),(1537,1121502422705234089),(1538,616568195126043881590753001672),(1540,990911229328965786),(1541,16175112368),(1542,15503769766),(1543,1035941172315086919),(1544,4612231017210728374301),(1546,1121530463808970936),(1547,101167352062118),(1548,8265069165717538734161),(1550,932341339932188702),(1551,132506722107533),(1554,128103306305670),(1555,1012654900665982928595003260938),(1556,616568195125877223662843969680),(1557,1121523863517585497),(1558,8006783227888810475654),(1560,136903225057464),(1561,9187491977930661314694),(1563,1035951623716331725),(1564,968374535332282392),(1565,4722875446807444709393),(1567,70424282919606135317782607),(1568,968375087236792467),(1569,1040432681274720431),(1570,563012081197383710),(1571,1121523863517585588),(1572,968375087236694151),(1573,9187564041576979701936),(1574,1121531012960420020),(1575,136904768422068),(1576,134704604283015),(1577,10201063448),(1579,8154433776310594166982),(1581,1026919682631098536),(1582,15435948079),(1583,481917598943272974),(1584,75264524642109965081100456),(1585,4058499894839288782865),(1586,12215238719),(1587,569511057688933808552142848134),(1588,15436529783),(1589,963853886832238615),(1590,517946396499173398),(1591,100059182391339),(1592,4464643551073391067198),(1593,1008905284121591904),(1594,792729753228730503),(1595,117657945194519),(1596,963870386016215063),(1597,1035926881885814886),(1598,69518547785562254435811375),(1599,648550785088839695),(1600,4464643554371925901368),(1602,1085495067438088337),(1603,4612217505313207337019),(1604,32989308665882),(1605,8265069139324829949967),(1606,517946946456313898),(1607,3468280645673778593809),(1608,532543),(1609,14362271799),(1611,1040445877024596103),(1612,13825359983),(1613,4612217505313006010427),(1614,932341891634380939),(1615,1117024656970113136),(1617,97315168198715),(1618,1121530462734844057),(1619,9187564032778806075537),(1620,68723839295544),(1621,3947882487389488463886),(1622,9187564043776405405867),(1623,1085497267669303441),(1624,576525630872207419),(1625,4722911475606074622008),(1626,9150404801458388541468),(1627,9187564043226247192752),(1628,508942496181977136),(1629,68917073743777711762563266),(1630,391856601444900889),(1631,38689869460741929801596975),(1632,563012080190840879),(1633,4612194978515957276719),(1634,7895855044022208176175),(1635,1035908187906162799),(1636,101713214709819),(1637,4612203964823819771933),(1638,8486367035409901813822),(1639,9187505493132288139458),(1640,963870386016665623),(1641,1085495068646301872),(1642,43433863667734),(1643,1067478468093370536),(1645,136353267245134),(1646,121503618965583),(1647,103916131229862),(1649,1026937276696379469),(1650,990907377078362251),(1651,1085482420906836113),(1652,78620920307743),(1653,131955220668523),(1655,9187527987483609186358),(1656,1049431081818857606),(1657,126457662529583),(1659,4169428079254035374094),(1660,1080987064529297504),(1661,1080990362393010288),(1662,833262149673730190),(1663,1080922191195471951),(1664,644062579630792729),(1665,113259899117592),(1666,824254950418817166),(1667,126457662595150),(1668,131955220668463),(1669,8855256872091256086554),(1670,7158165463545855164550),(1671,7600923328665922953231),(1672,1040450275608486038),(1673,1080949679992610877),(1675,391845606865494045),(1677,69520355917831526730317998),(1679,455617248347785962607578832910),(1680,1121528813870317752),(1681,15571148995),(1682,702630268997738589),(1684,69823878775441777262977166),(1685,6752197464743073595422),(1686,126456924520550),(1687,9150512902143969075257),(1688,576496490458251311),(1689,136354877857822),(1690,1080962878159519856),(1691,614076294640081482612380008510),(1692,8596745750431660777551),(1693,14362271774),(1694,1026919682966642856),(1695,12214788126),(1696,126456051982451),(1698,136349911810095),(1700,16107184225),(1701,131948911910955),(1703,1080963428250927248),(1705,126451824091242),(1709,3210012717842962784273),(1711,1013416031715492012),(1714,9150512885652569923662),(1722,963853891463290969),(1724,71636529450430093679771784),(1725,8892393606851329228952),(1727,8486186877131357364311),(1729,103916198355110),(1732,6789212565475876470904),(1734,576525630872207407),(1736,69521167673662056447795350),(1745,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c3c98a990f35 0x10f420d854b0872 0x12ac0c381210136 0x1b8a08cc03f0876) (w 0x71c23d818517da 0xe34285831502b6 0x1edc2098063141e 0x46437f87a30f5e)) (q (w 0x61c090809b0152 0x18e01f843b0956 0x2a3c37e8a190f81 0x167c2cc87bb0c92) (w 0x10f421d841b0152 0xfac38c4119807e 0x46420d80630e22 0x10ec25581870136))) (q (q (w 0x1932031c03f0242 0x1a5c38087c512e6 0x169c08c80630e36 0x26c21e80a90b3e) (w 0x10ec25581870242 0x11945844063807e 0x18aa031c18700c6 0x255c13a8271063a)) (q (w 0x2a42468679007e 0x44452b864e8233 0x1fc423585e30212 0x283c054848d0cf2) (w 0x4841e784028243 0x113c4c9838d062a 0x1a4c08c88cf05ba 0x218c2a1848d0cf2)))) (q (q (q (w 0x167c031811f1162 0x106c0c380a9007e 0x2400980ec80c7 0xea4054885f1336) (w 0xfc42f82fb007e 0x1e6c3f187a28243 0x10cc04d81210f26 0x106c255843b087a)) (q (w 0xff2090c03f076a 0x1a54315822b04ea 0x113433c8693124a 0x22c42a1848d0cee) (w 0xea4090811f1176 0x61c054803f00c6 0x486138899e80c7 0x1bec38084d317a9))) (q (q (w 0x1f2408a84d90242 0x2b2409c812d0306 0x11ac057843716de 0x10542088389070a) (w 0x168c2cc83d3141a 0xedc1cb898b0152 0xfc0318187094e 0x217c0aa8792822b)) (q (w 0x12f42538397022a 0x18c4c584ab0136 0x11aa08ac03f030e 0xe145b78121815e) (w 0x60c20a84110272 0x189442f853307a6 0x1e8c3de87c50e32 0xedc4c580a9022a))))) (q (q (q (q (w 0x12f401f8187094e 0x2aec38a411580c6 0x1f2443d871b0e26 0x2b2409c812d0306) (w 0x11ac057843716de 0x10542088389070a 0x217c1e98a0d14b6 0x166425e8115096a)) (q (w 0x129c1db898b0152 0x45601f8063030e 0x42423583851469 0xe5c2d185991646) (w 0x234c2a4854482ab 0x22c42cf89950d42 0x260453e41c98d26 0xacc0e4815507ae))) (q (q (w 0x233c0c181330c9e 0x182411581190a66 0x217c28086790d26 0x150c4968a4b091a) (w 0x47c45d88b110c6 0xe5c1db83af022a 0x12ac03184a71316 0x2a401f85a30b32)) (q (w 0x4643494063830e 0x2a408f8543091a 0x4564c98cd08153 0xfc5c389130925) (w 0x1d8c59c806308da 0x246c25f8a7a8233 0x18c23b848f0d16 0x244c24987e5007e)))) (q (q (q (w 0x18c3b1854b08da 0xc4c08c8b3912ee 0x11dc247868b08ea 0x141a08cc03f00c6) (w 0x464466891d09ca 0x246c23a83131582 0xfc23b848f0d16 0x12f4352411980c6)) (q (w 0x11d423b83f90942 0x12ac04d4155807e 0x61e2c687968307 0x726189831918ad) (w 0xc7603184a1007d 0x61e3cd84b5030d 0x11b40aa84bd0392 0x46418e847508ee))) (q (q (w 0x21a208cc03f00c6 0x123c189833b093e 0xfc031847508ee 0x215a0aac1190d16) (w 0x127c23684bd030e 0x18c0aa803f076a 0x2a443141198232 0x118456140a98232)) (q (w 0x24742728aed09da 0xc4c05488cf1366 0x18c458847508ee 0x46401f88651176) (w 0x18e22d838e807f 0x1b9a054cc050d41 0x466380860f0a66 0xb8a0aac54b17a5)))))) (q (q (q (q (q (w 0x137c5714187903a 0x18e03184108393 0x2ec218ec3f91615 0x318426f84c70326) (w 0x155414e858a86f3 0xea651d8a2f09be 0x31b21f5c33b0821 0xfc2d443fd81aa)) (q (w 0x10de4a186e88807 0x10e62d985ab0f7d 0x116e67585130f65 0x105a23dc1c5044d) (w 0x1ef2246c0250042 0x3ec247c5ab0b5a 0x1b43134493807e 0x134e01f8d36893f))) (q (q (w 0x321a26cc0b71069 0xfc24b44ed807e 0x140613a825289f7 0x1cb2283cca30a75) (w 0xb2a29bc7210a32 0xb2e01f84970aee 0x1af224bc03f1961 0xfc4e9437186e2)) (q (w 0x15162758a7e8a87 0x15de675845b0ecd 0x16363d485690df1 0x1a822ccc2911305) (w 0x16c4397459f896a 0x15a437d45a38b5a 0x10e43e245a78f56 0x16a62b487008873)))) (q (q (q (w 0x194e3af85190f0d 0x48a32ecabd0ba9 0x84c1e24123807e 0x1a8606581228d17) (w 0x1a96341839d0d21 0x1bca358c03f13cd 0x201c39746bd8ad2 0x1f142db87348dc7)) (q (w 0x1f240ea45b79136 0xb244c8476395b2 0x10e624784388efb 0x49203ec17d00f9) (w 0x1af43c24125807e 0x1d7c2d7876e8d7b 0xca40be84ce8f47 0x126601f84988653))) (q (q (w 0x168e2d18b2f0e69 0xf8e1f183e91435 0x1f8e6a48cf90f1d 0x4922cfc3ef0b3d) (w 0xfc4fe47e580ee 0x1fde01f88308fe3 0x1f02403c03f18e1 0x1bfa405c55f0aca)) (q (w 0x203640586fd0ab2 0x20463b685190f6d 0x20c63b785190f71 0x9945b480e90299) (w 0x49e01f8126829b 0x126a1ffc03f07fd 0xfc488449b807e 0x101601f8404906b))))) (q (q (q (q (w 0x1002203c03f080d 0xfc1bf4401807e 0xe0601f838086ff 0x2f423f5c03f0fd5) (w 0xfc4f84839807e 0xb1601f82c49083 0x24f242bc03f1549 0xfc53c485b807e)) (q (w 0x24e01f809290bb 0x2f7236dc03f0db5 0xfc5504863807e 0x183601f860c90cb) (w 0x326a434c03f1485 0xfc378486b807e 0x1fee01f87fa8de3 0x32fa43dc03f14bd))) (q (q (w 0xfc177488b807e 0x226e01f8c8e85df 0x277a455c03f13f5 0xfc01748b1807e) (w 0x1fbe01f87ee805f 0x363245bc03f140d 0xfc07d48bb807e 0x73601f81cc81f7)) (q (w 0x2cca466c03f1999 0xfc5be48cf807e 0xfe01f89a291a7 0x235e60a84df1899) (w 0x100a46cc02116a9 0x16bc3e149098a2e 0x1d4c3cf89c29217 0x19c5ed86929223)))) (q (q (q (w 0xed42cd836d0722 0x244c52e88be9227 0x26cc227877b0c92 0x1e7c488898b1446) (w 0x2bb2488c3b50ea6 0x2722488c9110896 0x166c5ed49138b36 0x188c03681390c92)) (q (w 0x1a4c488876b0276 0x247e3e185b10e62 0x10ec5118aed1385 0x249e3a9879f0ef6) (w 0x29c4311491f923e 0x1cc42d887c2925b 0x2fac349493d8266 0x24443b5859b0e2e))) (q (q (w 0x24f433683c70c46 0x13ac3664911923e 0x247e1498afe8d9b 0x1b3249ec10b0249) (w 0x57427582970d9e 0x31e408a86788d9b 0x1dfc2d88722822b 0x2bf41fc82dc8d9f)) (q (w 0x1bd24a1c43b076a 0x248c3b986411312 0x19323b9c59b0b2a 0x1caa4a5c6350b62) (w 0x14ea4abc7b10b62 0x85c54a84a50396 0x258663e86e692b7 0x25ce36e82f70391))))))) (q (q (q (q (q (q (w 0x1e9e3d385b10e51 0x25de3ad85b10e3d 0x10124bec3cf07fd 0x1bc313497f862a) (w 0x264668785b10ede 0x1c824cac21715b5 0x101a4ccc76f0b62 0x19f24cdc115079e)) (q (w 0x1ee24cfc6970b62 0xc5c20349a38b62 0x26d606581269363 0x1a0a4e4c5b10c4d) (w 0x1d763ae86ef1206 0x2b322f6c5ed0ecd 0x26c24e8ca250472 0x17b43b749b18b2a))) (q (q (w 0x1a344eb87108bdb 0x26c44e9c6430cce 0x277e01181849363 0x10ec133822b0ee5) (w 0x23ac3878c4708d2 0x12c43a184b507f2 0x1b340b281630622 0x162a188c9110272)) (q (w 0xba629a82e9094a 0x165c4b08ad902d5 0x129a0b5c22103da 0x250c57684699386) (w 0xc44174816b17ea 0x17b424589d282d7 0xe5c56c8b65023e 0x262c25381330276)))) (q (q (q (w 0x1ce2174c9c31716 0x1a6c43084a90fae 0x12f439e874b1a5a 0xbdc007801305f2) (w 0x1012174c2e90012 0x17b44e98595062e 0x250c08f8133022a 0x312c174841b0876)) (q (w 0x12ac09c837902d6 0x166c04983111222 0x19ec5ed863282d7 0x1a3a174c59b0e16) (w 0x317c3bb864517b6 0x88456c859b05d2 0x25cc4e88a9503da 0x24c25581390d9a))) (q (q (w 0xba60b5828b0b36 0x298c512823d1599 0xc0a2f6c28b139a 0x14ac0bf83910442) (w 0x32dc5fa84df098e 0xba41da894305ba 0x5ac2f684450876 0x5ae18884ab0d9a)) (q (w 0x2fd44a189c31315 0xba662583b5196e 0x5e4044804519c9 0x298c53b897907ca) (w 0x7a2181c28b152a 0x1d0e0c288470112 0x1a0c31d89d70e11 0x45408f89b10cbe))))) (q (q (q (q (w 0xd8423583cf07a6 0xc0c3a1800317b2 0x4ec186891f167e 0x1b344e18b8b0266) (w 0x8441748c4b0272 0x30fa181c31102d6 0x1ce4696891d0952 0xc1425e873d0e96)) (q (w 0x165c2ca83030012 0x5ac10882e91222 0x2e8409043038622 0x97c48c80ef06da) (w 0x129425082390a76 0x360c59f8b4b18ea 0x1b341458a9512b6 0x48621d82110272))) (q (q (w 0x128610884a51319 0x2463a89231329 0x111409084a1030a 0x84418886cd0606) (w 0xc845b7412182d6 0x2d6c4d983d3082a 0x348c4128a371386 0x48426f84c702f6)) (q (w 0x5ac1088c4b05d2 0x48609c84ab0622 0x5ae14b8293167d 0xc0e0f28bc903cd) (w 0x1862188c06b024d 0xeb448a44a18b92 0x105c0768c970766 0x1d4c3cf8a5b092a)))) (q (q (q (w 0x9246348c930646 0x2b741d68b0e892b 0x202c3a9879f092a 0x12561248c691926) (w 0x1e2c24a85cf0ed5 0x130224ac13b026a 0x6ac42a45c995ba 0x1e7c1ac8add0956)) (q (w 0x1faa3a1c3230ea6 0xd7c3a1477381a2 0x1f5e48f886e8e87 0x31a464987431015) (w 0x123426048258492 0x1eec41a862290df 0x2b743c5862d075a 0x1e7c20d843b086a))) (q (q (w 0x2164191880b0ea6 0x324c1248c69104a 0x2b9c2558180923b 0x26ac48e848d10de) (w 0x324c3a98323104a 0xe02412c24918d2 0x2fac38b491d862a 0x4ac3118d3f0cda)) (q (w 0x1dac12485a1026a 0x1fa4311495b904a 0x256c39888250ed6 0x324c2218d210f76) (w 0x2586405824918d2 0x173c4cac4730f85 0x4a409b866d0f16 0x1eec412876b12c2)))))) (q (q (q (q (q (w 0x110c2c584d11a42 0x924634880b1926 0x2314126884092c3 0x1c5c2d085950cda) (w 0x167448e8416849b 0x324c22188250ed6 0x20943b5806d1016 0x1e2c311852f1a7e)) (q (w 0x2094124812d0252 0x256c1268730923b 0x258407f891d0d26 0x256e5488380923b) (w 0x28ec690824117f5 0x16842ca82de92c3 0x188a4d8c267173a 0x168409889d39156))) (q (q (w 0x192406888250ed6 0x2ca2126c24d123a 0x344412876b0b42 0xea24f3c91d0c92) (w 0xdcc56e83130956 0x1a2c1098b890a7a 0x202c3a9879f09be 0x24c48e82d91926)) (q (w 0x31a42d08d3f13ce 0x474336468b8492 0x10a421685e693cf 0x27ee2ca849a93e3) (w 0xb8a4fec2b50f85 0x1c5a503c5a10b2a 0x11bc24c44d989b2 0xd543e18595056a)))) (q (q (q (w 0x1aec0fe839d0b2a 0x9343c587bb140e 0x1dac48e864904de 0x10b43ce8751104a) (w 0x2474324824d0f16 0x1a2c3dd839d0936 0x1e2c412876b0b2a 0x7f61248d3f049a)) (q (w 0x274a126c2410539 0x20943b585a103fa 0x19241248d3f01a2 0x168445541fd923a) (w 0x192406888250ed6 0x339c630429d923a 0x2b7448f8cd70956 0xf145c483bf0626))) (q (q (w 0xa743118221151a 0x1d4c3cf84df0d9a 0x9246348c931016 0xad62d08126853b) (w 0x1e2c0978d250929 0xa743dd87c30276 0x92469f81fd0e62 0x1dac2d088ab0c46)) (q (w 0x92469f80d1104a 0x1f0a0fec91d0c92 0x28da14ec59509b2 0x262c25584c7155e) (w 0x162c4b08aed15d6 0x7f437e87530f3e 0x5a44d743c589be 0x131c0f686e10722))))) (q (q (q (q (w 0x2d6c582883b0392 0x26cc22283bb0956 0x1d4c3cf83c50876 0x7f437e859d0b42) (w 0xf4c52743c589be 0x1e7c1da8923092b 0x239c21d8aed0ea6 0x15142f644d9878a)) (q (w 0x1a2e4e18a228bdb 0x1eb42b384d9124d 0x68c06443c5878a 0x20fc27783e502ba) (w 0x2c4d28415194a 0x4f404380e70522 0x17ca064c43b091a 0x1bf403d84d99112))) (q (q (w 0x202e21d848d03fa 0x289c1458a4514ed 0x20941848556904b 0x10ec0648a631852) (w 0x32404184d88193 0xf140fe86fd1016 0x298a064c43b091a 0x216409e885f07ca)) (q (w 0x105c024807b01ce 0x3241918a5b10de 0x7f437e87530f3e 0x1d0c4d540c98876) (w 0xa2c35547438192 0x1054073813d1017 0x217c510855507ca 0x1bf43a9879f075e)))) (q (q (q (w 0x1d0c21d83c503fa 0x2a63cf80a8904b 0x288c054831900c5 0xedc41240638876) (w 0xf14064874300c6 0xe1402a85f280c7 0x314420a841101d2 0x128c510855507ca)) (q (w 0x1d4c3cf83af10be 0xf1421d81fd0dfa 0x32623c8a228153 0x217c0548aa714b5) (w 0x1cc431181ff0192 0x1e7c03181330262 0x1eec2d085950ea6 0x24a031c43b078a))) (q (q (w 0x99c0f680a996ee 0x7b40fb80a8876f 0x360c59286e08153 0x16843a98a9516ee) (w 0x7f437e828b0b3a 0x209603381268e87 0x19243bd89d70e2d 0x21be03181390d26)) (q (w 0xb843be83b705bd 0x21bc39888c5076f 0x16842ca87530cda 0xf143dd81fd0dfa) (w 0x2fda437c06311ce 0x1faa0ddc1bb0956 0x1bf445e88c580ce 0xe24253491d83fa)))))))) (q (q (q (q (q (q (q (w 0x2ddc0f4847f1736 0x6ec34c883b099e 0x1e7c0bd891d0956 0x1bf41e287310ea6) (w 0x226c37041bb83fa 0x192431180d30376 0x4cc09681310e62 0x18c3bd88e710de)) (q (w 0x13443f440638d26 0xa44227858b0377 0x1bf43118cbd0c92 0x1dac1e287bb03fa) (w 0x192223fc69300c6 0x1dac23f8137197a 0x11fe3bd869300c6 0xc541c1803d03a9))) (q (q (w 0x33c06684170002 0x16742d087eb0196 0x11444e1403d80ee 0x1d4c3cf803d0c92) (w 0x1dac37e86bb0ea2 0xf143dd81f500c6 0x7f42b783f70ba6 0x1a4c23f843b096e)) (q (w 0x130c13081068707 0x20fc20b80350796 0x11440738291026e 0x1aec3a8803d0c92) (w 0x1eec0fa80630ed6 0x15bc1fb85d3078a 0x1bf45558ae1096e 0x288c349843b03fa)))) (q (q (q (w 0x2b4201ac47f0706 0x4c431187e909a2 0x7d423f843b006a 0xf143dd85a10b2a) (w 0x2eca01ac0630ed6 0x1e7c31181bb0876 0x18c3b583c50f76 0x97407488e2807b)) (q (w 0x6ee0bd85d50b0e 0x17cc0a680e912e9 0x1bf43a9884703ca 0xa1459b414d83fa) (w 0x53401e81bb040a 0x5ec21d8ae11556 0x1bf42d080350126 0x2ed42c3403d83fa))) (q (q (w 0x12ac195414d850a 0x1f6102807d0377 0x2362130c8230f85 0x113c07780031276) (w 0x21f40a685d516ee 0x24c0bd8753050a 0x7f437e85a1006a 0x82c5bb4383807a)) (q (w 0x1d4c03e8b37051e 0x1f60fe86fd02f6 0x1922105c17b14ed 0x82c14887f101a6) (w 0x1dec1c1807d0c46 0x1a4c0fe86fd007a 0xd404980630ed6 0x22ac59a40358b42))))) (q (q (q (q (w 0x1d4c2ea8b770196 0x1bf4398828b0b42 0x353c3a1403d83fa 0x16843a9808d0152) (w 0x7f437e828b0f76 0x1f409d862280fb 0x1cc401e86e100ee 0x18c3b583c5006a)) (q (w 0x1344623403d8d26 0x4ec31180a9164e 0xd4398828b007a 0x1bf42d085950ea6) (w 0x1dac1e287bb03fa 0x17d4531403580c6 0xd1422e8a22807b 0xf1401e8c0309de))) (q (q (w 0x10ec53183e5144e 0xf60fe86fd11ce 0x1b8409d8c3b0c45 0x289c26884bf007a) (w 0x7f437e85950ea6 0x18c3b583c50f76 0xf601a88e70876 0x1f63cf8c311241)) (q (w 0x11e43e1890d0cd9 0xf9403e8a2308da 0x161c2c58549097e 0x18c1e285950ea6) (w 0x1cc401a88e70876 0x2404336420b807a 0x168423c83838f86 0xf4398820b04ce)))) (q (q (q (w 0x188c06587f088a3 0x188a1e1c3c31052 0x28841f28b750fc2 0x114451183c3149e) (w 0xf4398820b04ce 0x18c3b5803511ce 0x16543a9879f0d26 0xd61e287bb0b42)) (q (w 0xc8c0858a710ed5 0x4b4073881b0cda 0xd45e3862f0b42 0x1c5c34981fd0dfa) (w 0xa840448cfc807b 0x8dc002800b13e6 0x17541328ad5173e 0x1f54370406382f6))) (q (q (w 0x192413f862f00c6 0x16545e380fb0e62 0x26ec3e081fd0dfa 0xd7c4d54063806a) (w 0x49c2f9876b00ce 0x32c07580e91156 0x18bc2d0803d00c6 0x1bf401a8bc71376)) (q (w 0x4dc01ec69303fa 0x1684098838280c7 0x165407d873104fe 0xf40fe86fd0f82) (w 0xd603180350c92 0x16742d0895b024d 0x1dc44f876a807b 0x35e459b406380ce)))))) (q (q (q (q (q (w 0x161c1428291033e 0x1bf420a841707ca 0x1f5c2f6420b83fa 0x3a461285f3163e) (w 0xc4c10580e701d6 0x1bf43a9879f15ba 0x13a429d803503fa 0x1662105c53d09d6)) (q (w 0x5342c38827047a 0x209c6244265850a 0xa141328443184a 0xddc28480a3166e) (w 0x14ec0fe86fd0416 0x82e29e84eb09d2 0x1141bbc11d0281 0x9740ac8a950476))) (q (q (w 0xe0e5f8887d19be 0x52c1e1c22d1881 0x2cdc1c18b0100f2 0xdd42c08ca717e2) (w 0x1bf43a984350886 0x14f4275803503fa 0x31040a54383811e 0x161c580823d00f2)) (q (w 0x28921e2c285029a 0x1054040807b06ce 0x12342c38bfb1436 0xf5607483d488a3) (w 0x12fc1f3829106ed 0x17cc03d804507c6 0x72c54a845107aa 0x12341e28b3715b6)))) (q (q (q (w 0x13ac105808f0706 0x14ec29e84df09d2 0xd40fe86fd0ea6 0xbc0fa8730811f) (w 0x1e2c0fe86fd0b2a 0x1e426c4377806a 0xe0e0fe86fd091a 0x67c59b81bf0145)) (q (w 0x105451682850522 0x1d4c2f981ab01d2 0x162a0cfc1fd0dfa 0x28c1428265069a) (w 0x67c0d88041166e 0x34140f381e9174e 0x67e0fe86fd0706 0x2cdc2f980e9134d))) (q (q (w 0x13bc051806100ae 0x7a40bd8179104e 0x121c3b540579a0a 0x2b7421f80570102) (w 0x24c0cf841b0886 0x1e7c04787bb06ee 0x7f437e85a10ea6 0x50202bc0350f16)) (q (w 0x17ca047c0a300ba 0x67e1c888ff06be 0x27541e689450bb5 0x1bf40cf88fb07b6) (w 0x2a74473803503fa 0x97407183670096 0x24c0bd88bd0baa 0x188c093806700d6))))) (q (q (q (q (w 0xa4469085a10ea6 0x67e47381fd0dfa 0x5ec2ea80e30375 0x16843b580770126) (w 0x6ee47381fd0dfa 0x161c26188e304b9 0xe540fe86fd0b16 0x29da132c8e706be)) (q (w 0x9942f9434d829a 0x7f437e8291005a 0x20b41fd819f11ce 0x1a4c1fb80350aba) (w 0xad403381bb0836 0xa441fb83fb0d26 0x7f437e8035105a 0x4a4336402d8aba))) (q (q (w 0x188a0cfc7171082 0x1b840cf81bb8622 0xa4401680df0baa 0x157441683fb11ce) (w 0x7f437e85a107ee 0x372016c693006a 0x75c0928019014a 0xc427740dd824e)) (q (w 0xc4c1f283e70b12 0x1dc311876b0632 0x12dc1b180dd00d6 0x17c42e5856d05fe) (w 0x10c420a84170bde 0x1e7c07b829101ce 0x16843a8879d0ea6 0xb43bd841b0b3a)))) (q (q (q (w 0x148c34981fd0dfa 0x3ac36f40318ade 0x105424e829a81bb 0x37403381cf0f3e) (w 0x1bf434980770ed6 0x2f543e1419f83fa 0x1440d381d30976 0x174c029835f0746)) (q (w 0x16fc4d4866d1102 0x1aec3a8879d1082 0x188c03980670b3a 0x42403b876b00d6) (w 0x7f42d080cb0246 0x17cc38b80350f16 0x3742b7819f01d2 0x1dec34980770ed6))) (q (q (w 0xb8a0cfc1fd0dfa 0x19240cf812701f2 0xb420d85a10062 0x1bf42ca802f0e62) (w 0xd43c5869303fa 0x1dac0738d108063 0x234c217839d0c92 0x1684018862f0f82)) (q (w 0xb43bd841b0b3a 0x1bf42ca802f0e62 0xc601a878b03fa 0x1cc42d085750f81) (w 0x7f437e8595005e 0x67e01a878b01f3 0x17c41f28ce305fd 0x10c42c3841509d2))))))) (q (q (q (q (q (q (w 0x3dc14880e7107e 0x1fd207bc56f0836 0x9962c5858709d2 0x1d4c3cf83631536) (w 0x165401787310b42 0xd43c581fd0dfa 0x1dc1c042b5882a 0x16e284805a85ff)) (q (w 0xb8c170827b13f9 0x16842ca86bb0f3a 0xbc39882b50bce 0x192420d878b0b2a) (w 0xc43dd819f01ee 0x1bf401a802d0ef6 0x1d4c3ce875103fa 0xee4105427b8f3e))) (q (q (w 0x19c03b82190ed6 0x226c3f58b370c46 0x16540178731050a 0xd43c581fd0dfa) (w 0x155459b42b58196 0x2c7c1ad82190626 0x1dc3b583b90722 0x1a4c3a9879f00ce)) (q (w 0x165401785a1024e 0x151401a878b0d26 0x13a42c381fd0dfa 0x226c311435b8b16) (w 0xad42c58c2506b6 0x32c07580e90be6 0x1654017873104f6 0x106c2a2878b0d26)))) (q (q (q (w 0xc43dd819f01ee 0x1bf401a802d0ef6 0x1d4c3ce875103fa 0x32c3f540318f3e) (w 0x1754558825e81ef 0xbc049819f84c6 0x168401a878b0b2a 0x9ee0fe86fd0516)) (q (w 0x1cc429185a1136a 0x239c0bd834c856b 0xd6e41a8b34869b 0xbc049875316ee) (w 0x168401a878b0b2a 0x7f437e87310516 0x90c1ad8a948707 0x1654398802f0126))) (q (q (w 0x1e2c2d081fd0dfa 0x1614364841b006a 0xe0c473843f09de 0x1cc414585230836) (w 0x1bf21adc1fd0dfa 0x2dda1c1c1fd1016 0x24c3a983831676 0xd43c58595005e)) (q (w 0x9ec074828b0b42 0x1daa13dc1fd0dfa 0x77c15a806d0726 0x2a5403e833f166a) (w 0x90c48f817b148a 0x24c349827b029a 0xd43c58595005e 0x298c14585230b42))))) (q (q (q (q (w 0x7f437e8731144e 0x16540178093069a 0xa2c2d080350f16 0x1f60fe86fd0e62) (w 0xa2c03e863d06b5 0x1654398802f0126 0xd43c581fd0dfa 0x3ec398407d8b42)) (q (w 0x9ee0fe86fd0b2a 0xefc105407d80fa 0x298c4c18add027e 0x2cdc12182bb14d2) (w 0x239c3cf81e1037a 0x1b346c1875316ee 0x1f43dd8211152a 0x1e2c2ca802f0126))) (q (q (w 0x9ec14585a1006a 0x82e0fe86fd0e62 0x310409f8a670295 0x5e415d8a691306) (w 0x26541cb8498856b 0x2d8c0e5866d0a76 0x360c10582b5166e 0x1b3454a8b7711ce)) (q (w 0x1eec108827b0516 0x1cc4017809300fa 0x1bf42d085950ea6 0x1f601a878b03fa) (w 0x106421a838915b5 0x8c45168d91082a 0x79c0b78b3704be 0x7f437e8b7711ce)))) (q (q (q (w 0x168434989b50ea6 0x26d2105c1e700ce 0x51213dc6930b42 0x97c11e85870886) (w 0xd40a58a6704f6 0x2ddc473807d05b2 0x79c03381790ea6 0xf0c10581fd0dfa)) (q (w 0x1bf45bb88e70416 0x13ea105c75303fa 0xdc408e866d132a 0x8ec2c3841b15ba) (w 0x1d4c3cf8239047a 0x8ee01a878b0b2a 0x2b74205837108d5 0x279a13dc7530f3e))) (q (q (w 0xabc2c88371132a 0x9142aa87c30626 0x161c27485490486 0x16543cf827b0b16) (w 0x7f437e8b7711ce 0x1e2c03e87170ea6 0x13c11d825f006a 0xf0c0a580410096)) (q (w 0x5e43a98b7711ce 0x8ee10581fd0dfa 0x474336896f0f85 0x8a434984150f9a) (w 0x310451680b5015a 0x14ec38b814b01d2 0x335c0df81bd0362 0x5e4105823b166e)))))) (q (q (q (q (q (w 0x2ddc473879f02de 0x2b63a981fd0dfa 0x2fc4105c0e90be5 0x2b40f4884704c6) (w 0x7f437e8b7711ce 0x168441240ad8ea6 0x179c28183528477 0x49c09180751352)) (q (w 0x10a4216859d0b42 0x1dac561858a80eb 0x1d443ce841b00ea 0x1eec01a878b0d76) (w 0x162a03ac04f034e 0xe545618245881a 0x211c0b781e7009e 0x3ac07485f30476))) (q (q (w 0x2b406588e70d26 0x1d4c0fe86fd16ee 0x1dac1ce87e684f7 0x1c5c3da807504f6) (w 0x8ec423816f03ce 0x1f407580e90be6 0x39c32480350f16 0x1bf45bb88e70d26)) (q (w 0x1eec065875303fa 0x8f45bd4075815a 0x97c13180ad0462 0x1bf43a98b7700ea) (w 0x1aaa11dc00b03fa 0x8ec0a5822d015a 0x1d4c5bb825f02f2 0x7f437e807504c6)))) (q (q (q (w 0x2b6050822680eb 0x82a04ec09d044d 0x98403e420b81d6 0x1d40f6823b8e2e) (w 0x9ee4a984ee80eb 0x1f0c03e89b100e9 0xad60cd863c80eb 0x175406587eb0d25)) (q (w 0x18bc45e806700fa 0x2a6c0fe86fd00ea 0x16842ca81e503da 0x1d4317817b00fa) (w 0x1f21a6c1fd0dfa 0x5ec1318267053a 0x7f437e80750c5e 0x1b41098622853b))) (q (q (w 0x26ac3f585270ed6 0x13c34982b50956 0x32c1058047108e 0x2f1c0bd834d053a) (w 0x7f437e80750c5e 0x2ed460a407580fa 0x10b4018429d850a 0xc4c1bb83dd0936)) (q (w 0x126a1a6c3ad0f76 0x2c0774353872e 0xd4c29e435b8006 0xdc601a878b0b2a) (w 0x2e34565810108a9 0xa1460a8d210aaa 0xdc410c821f166e 0x1bf43a9879f09be))))) (q (q (q (q (w 0x2f1c473803503fa 0x177a10cc77b005a 0xe4a053c3df014e 0x29c200876b062a) (w 0x49c033807300e2 0x1aec3a8879d0246 0x1d437080cb1652 0xe8c1d284fb0b42)) (q (w 0x1a4c01685950936 0x1eec1a980350f16 0x16543bd802d0432 0xd32038c0350f16) (w 0x1e7c1cb83b90766 0xd43c585950ea6 0x1bf403880e70c92 0x1b8403b876b03fa))) (q (q (w 0xc2053c69300ea 0xd43c5842d0852 0x13e2018c0750dc2 0x16540d485050972) (w 0x14a43e141a98b3a 0x54a10cc7510f3a 0x1e7410c880504ee 0x165427d807d0d76)) (q (w 0x1d437083770062 0x1bf403880e70c92 0x6a401a878b03fa 0xddc01889fb074a) (w 0x39c32480350f16 0x7f437e80710f6a 0x1eea0a9c0750dc2 0x82c3d681530d82)))) (q (q (q (w 0x1dc3b581fd0dfa 0x1c434980750dc2 0x1d437080a700c6 0x168409380710d26) (w 0x1a4c0dd86930196 0x1d437085a10196 0x2f1c26f8c8480c7 0x15c3174071893a)) (q (w 0x18c3cf807111ce 0x7cc31183b903da 0x15e03e80750dc2 0x1c601a89fb0f15) (w 0x2052053c46f0ae1 0x9dc59b864900c2 0x18603e879f046a 0x18c0fe82630df9))) (q (q (w 0x27842df871682a7 0x5c01180a300c2 0x54c4d688dd003a 0x1aec3a8879d04ce) (w 0x239c03e80750dc2 0x5e27581ed13ca 0x28c02f8add082d 0x26b446e801d0046)) (q (w 0x18c03a87530f3e 0x94051406191ce 0x17420b832d003e 0x54c1428581166e) (w 0xb7c08b866d00c2 0x165427484eb002e 0x1f40fe86fd0b42 0x7b44f288e700c6))))))))) (q (q (q (q (q (q (q (q (w 0x1f0a00bc1ed0a7a 0x13ec00b87c104f2 0x165435d87510f3a 0x1d4370807d0b42) (w 0x1dac1cd852f072e 0x49401a878b00e2 0x1d437080770b42 0xec00040178ed6)) (q (w 0x75c0ea80a50032 0x6603b8b29024a 0x2f1a00bc0170475 0x17cc03189e516be) (w 0x54c2c08802803f 0x18bc5d8853d11ba 0x1ec03f801f11ce 0x7b40f980570c46))) (q (q (w 0x1c41cb80170476 0x1b8403e81fd0dfa 0x5e349806300ea 0x105c20a832316b1) (w 0x18c03a81fd0dfa 0x5c016877b0836 0x1234576832c803f 0xa4459b8a53011e)) (q (w 0x105c4d68263050a 0x151403182d9006a 0x7b40fe86fd0c5e 0x1d437081f30c46) (w 0x7c016877b00fa 0x27da02bc0170836 0x15c01886490522 0x7f437e862f0a8a)))) (q (q (q (w 0x1dec20d806300ea 0x3e2018c017005a 0xd43c5841512c2 0x106c03180750dc2) (w 0x245202bc02d0ef6 0x10543a9879f0a12 0x2e74053405d80c6 0x1e7459b82350b8e)) (q (w 0xd43c586bb0ea2 0x17429d406180fa 0x15c0f68417063e 0x1dec018841b00c6) (w 0x69202ec017005a 0x18e0bb84e3051a 0x7bc0f880610f85 0x10bc32480630856))) (q (q (w 0xd43c589e50f82 0x1d437081f30c46 0x5c02b81ed00fa 0x1740fe86fd0062) (w 0x1dec20d803c8063 0x1d43708077005a 0x7c3b583970d26 0x279200bc031002e)) (q (w 0x98200fca5d038e 0x12ac0e4402d83da 0x1c5c15787c28063 0x1f42ca877d00fa) (w 0x1d437080170f76 0xd628a8402802f 0x1f0a01ec0170805 0x17600b80578a86))))) (q (q (q (q (w 0x1c5a030ca2701f5 0xf601e8063816e 0x1ed4038c50f0805 0x2fba03ac063002e) (w 0xa0c59b407d8016 0x29616488b0811f 0x100a053c34b006d 0xae43be40f9978a)) (q (w 0x29628a80a4822f 0x53a0a9c0d30fd5 0xe841c0414f8106 0xe440328050834b) (w 0x6a60bd84ce80cb 0x218a0ddc3b5003d 0x2dc38141c7872e 0x7563f280928393))) (q (q (w 0xb740fecd010721 0xeec21d86cf0b36 0x168c3d389771366 0x212c2db844f1296) (w 0x25dc667420b933e 0x86642587a70b6e 0x252c0848913133d 0x16dc21d86cf089e)) (q (w 0x25f4235421f9096 0x106c2ca8c0f043e 0x864105843b0d9e 0x25dc018884b0b6e) (w 0x212c2db843b0b46 0x12a452840318416 0x24442cb85950f72 0xdb452e8c0f0f62)))) (q (q (q (w 0x25dc4d983bb0062 0x10ec36785a30f4e 0xc6105884b0b6e 0x7f61dd835903f9) (w 0x1b432c81310c25 0x1c0c4898bdb0216 0x1b3c2cd81fd1332 0x16c4227894b0876)) (q (w 0x16dc4bb89b30062 0x267c42585a30f4e 0x1e9c4f4898a8063 0x212c2d18031076a) (w 0x7f427489c283fb 0x168c3d389771316 0x7f6018884b0b6e 0x2954105c9a30e59))) (q (q (w 0x266436789e909a2 0x129c575895703fa 0xc442589110f4e 0x184a10cc5b70b46) (w 0x1c5a2421f9392 0x1b744ab4007801a 0x16dc2d18315062e 0x8ee0fe89990d9e)) (q (w 0x26642cb84ab0702 0x212c2d183c71322 0x98610c839703fa 0x1c10386ad15bd) (w 0x165c5a8838100ce 0x24c11d83971332 0x166c0fe84ab04c2 0x16dc01885830aaa)))))) (q (q (q (q (q (w 0x25dc2d182191246 0x1654501884b0f4e 0x255c254823b0b2e 0x8641e084ab155a) (w 0x2444105897703fa 0x292442585b70b46 0x8ec55689570952 0x7f401885970b2a)) (q (w 0x12ac10c89770782 0x212c2db85a31222 0x2bb424a41fd8416 0xed42db803103fa) (w 0x1e9c4bb85a31246 0x166c455420b9096 0x258420a80cb133e 0x16dc01881fd0416))) (q (q (w 0xed44cc83c7043e 0x2bb4234884b0b46 0x16dc4bb87a70062 0x240a018c84b0b46) (w 0x20c02841fd8456 0x1361af804d152e 0x10da105c4df1a45 0x160441d4219903a)) (q (w 0x87e3d586fb0baa 0x1cf211dc26f18d9 0x8646364261897a 0x137c6918a3684f3) (w 0xc5e1cb837e85bb 0x1e1a196c06b0249 0xcec262434b8a2e 0x34bc390433b946e)))) (q (q (q (w 0xdc62d6876e869b 0x23940b788470111 0x181c351862886ef 0x14ea1bfc13b0272) (w 0x4ac15b43838772 0xe9603381248747 0xeb63bb856b0df1 0x126211fc23f0da1)) (q (w 0x9342c543b3874e 0x277c0f2424d8b06 0x14544ce43c583ce 0xf7628a88da878f) (w 0x13221efc50f10f5 0xf8e0f4853d0712 0x100a1f3c27113b5 0x147c20143fb8a36))) (q (q (w 0x10a628f88008803 0x1b9a216c8990d29 0x256446a4431816e 0x179a21bc1d703b2) (w 0x22da20ec41d083e 0x1146380841f8b5e 0xbaa23fc51d0805 0x40c01944959a9e)) (q (w 0xe4c0ca80910036 0xc6c2c5834f099a 0x257200dc44b09ca 0x3ac2fc40339922) (w 0x2104335409181d2 0x1b6c3f181330207 0xa2c558825f0196 0x1c5405b87bf0926))))) (q (q (q (q (w 0x6563d987ab0f76 0xd3e38c82710e05 0x2d8401888b90805 0x1bf407986928897) (w 0x12a627a82a28927 0x5a1a1c3430799 0xd2427743cd8ac2 0x1aac2c2815d0973)) (q (w 0x36c24e877a8977 0x100a264c79f0196 0x24443e044cd9932 0x13662d685ab0f76) (w 0x2eea27ac2d510d9 0x9bc4b5450381c6 0xdd63e683748a0b 0x142621d8ca501dd))) (q (q (w 0x100a297c2d7024d 0x81c54f455d879a 0x15c65b087628adb 0x5a2bac1f511e5) (w 0x164620185898ac6 0xc4430d45a38ee2 0xb240e445b18d0e 0x23ba2dbc0310806)) (q (w 0xb822e5c393094a 0x161a2e9c72f1a26 0x30643c445098a12 0x103445745db96a6) (w 0x23ac1488bbe8bbf 0x17be1088c0a8bdb 0x1a5a2f8c5590805 0x17d638d8671127a)))) (q (q (q (w 0x198a311c55b0fdd 0x25bc3c746a39082 0x186c3e38c628d5b 0x1b3e2d786968d77) (w 0x1a22368c20b0e9d 0x9c34e46dd86be 0x1b7e05b835f1632 0x1cf60808c2d0b95)) (q (w 0x2d842cd88a501f5 0x30cc33b89328e87 0x106c41a870d0ea3 0x1ae4107814d0c22) (w 0x1c1c3a18b8f0162 0x1c241fa87150e1e 0x3ec14588b3016e 0x1b7a3a1cb610b36))) (q (q (w 0x20241218a9503be 0x2d8407d83f50516 0x18236fc8b30b36 0x1b7c0748af3158e) (w 0x5ec01383910726 0x90c54a81df03b6 0x3ec1fa828b1012 0x1b7e459859b16c2)) (q (w 0x2484477840d158d 0x83c36f8c3110be 0x15541218a9503be 0x9c05b870f0e0e) (w 0x3ec145880902f6 0x2d841fa88b30b36 0xa2c3a1817b0d56 0x2dc38483f501f6))))))) (q (q (q (q (q (q (w 0x1b9c2cd8b611166 0xb5643682d5016e 0x1b7e12f823d0d55 0x67e07d828b033d) (w 0xfd416a8b411166 0x100c16ac59b16c2 0x1d943b1c3cd0e87 0x1da40bd87cb0f3b)) (q (w 0xd2460684ee8f4f 0x53411e881f0b0a 0xa2c47582090d72 0x3ec45280b10e72) (w 0x3ec14587a708ce 0x5bc5c04349833e 0x117c342416f967e 0x13be12186aa88cf))) (q (q (w 0x2db41758d831012 0x1fe23d3c0fb0516 0x2bcc17c8061158e 0x3ec14588eb0b82) (w 0x1844a28ac28f97 0x15543e58c410e7a 0x20240ed81df0d56 0xa2c013825b02f6)) (q (w 0x77e104820f01f6 0x1cf62e580290e79 0x232439e8021029d 0x2c40a6823d0976) (w 0xa2c0ef88a514ee 0xd243d3820f01f6 0xbe41ca414f833e 0xda41c9419f85ee)))) (q (q (q (w 0x130c2e541df872a 0x3ec1458a630b0a 0x128446d86848693 0x24c47884a18b22) (w 0x77c18983e514b6 0x1b2403084e50986 0x64c5f982150692 0xa2c47581ed05ca)) (q (w 0x96c013816901f6 0x33142504215833e 0x162445187710276 0xf9452d88f10806) (w 0x139426181df0626 0xbc475806114c6 0x12dc0cf81690126 0xd22030c0fb0516))) (q (q (w 0x18409d84450aae 0x1a8c386406181f6 0xbc03086870943 0x23ac5f982eb057a) (w 0x3ec14582150196 0x186049802702ee 0x1845128199189d 0x18612d80fb0516)) (q (w 0x5de07d8c290691 0x1fe42c484350ee1 0x23ac53185850986 0x1dc210ac19f0516) (w 0x15542c487fd113e 0x23ac09d8403042a 0x14540cf80fb0516 0x4ec3c44215805e))))) (q (q (q (q (w 0x57446e8177042a 0x9c049802f00c2 0x1f1c1ee868680c3 0x2e4452d41778f12) (w 0x30cc284835b10b2 0x2c02481770272 0xa2c4758087001e 0x5de033802702d2)) (q (w 0x346c5bd82431015 0x24c017828b02ee 0x3a42d1417784b6 0x4ec3c488530a2a) (w 0x1ec0138093005e 0x18607d806102ee 0x4ec09784a11055 0x5de065802f011a))) (q (q (w 0x85631383110d2d 0x245f880290ff1 0x238c5318509088a 0x2a546a78a76857b) (w 0x1840bb80fb0516 0x23ac15e41778126 0xaf605880fb0516 0x3ec1458d8302ed)) (q (w 0x2564151406180c2 0x31fc21b417791aa 0x318c33d41d383a6 0x5dc0e9c1d30c22) (w 0x8a40b482ab0276 0x3ec21d8bb882ef 0x18a46ad86608693 0x74a1eec64f0c0e)))) (q (q (q (w 0x5dc54a81ed0276 0x97c13181690126 0x23c403080fb0516 0x97c11486ac82ef) (w 0x4bc38686870cc6 0x5dc07d828b00c2 0x1a1c35d8093005e 0x5a40bb87890a2a)) (q (w 0x3ec145806104c6 0x24f2030c093005e 0x4cc32f868315b2 0xbc3af870902ef) (w 0xb540a7809300c2 0xbc030875f0276 0x18616a814f0126 0x1f8a0a7c3710ed1))) (q (q (w 0xbaa0e9c0610276 0x56c0ae81931abe 0x1843f18c17050e 0x10e40304193850e) (w 0x1884196809286e3 0xbac1d28978886f 0x1a4459684370406 0x80e3f1828b0266)) (q (w 0x21021d2c17b0329 0xa2c13184378196 0x19dc26189f4888b 0x30a4531858516f6) (w 0x23ac3488445074a 0x4cc335874f0516 0x1c543f182031a6a 0x74c03082d50ed2)))))) (q (q (q (q (q (w 0x1a5a0c9c3710326 0x2ac412f80cb1082 0x80e09986710516 0x22940a6823d0975) (w 0x1c6c145880b0406 0x1d440a642038fc6 0x2db4452887f0162 0x73c101817b0baa)) (q (w 0x1d6c3f1828b11d6 0xe9603585f48407 0x80c04981330d2e 0x16b43f1814f0c4e) (w 0x1840e983710326 0x16bc2d8406185aa 0x2a541108121042a 0x98c06582d519be))) (q (q (w 0xa2c53b80610516 0x19bc035893c829f 0x4ec2d587190c4a 0x64e160842d0266) (w 0x10b40c983a50c4d 0x53c160813b0266 0xaf42d8414f85aa 0x26e466f8a950442)) (q (w 0xa2c45282630196 0xb540a780fb005e 0x14d44f6414f80c2 0x8b411e89a7182a) (w 0x22b20c9c28b04b6 0x253c08080ef081a 0xe420e9c28b11d6 0x2c0438203960a)))) (q (q (q (w 0x30542aa894f03a6 0x24d401386d1139a 0x8840c9825f05ca 0x21e14588eb0a46) (w 0x8e41218c151449 0x21e1458087152a 0x289401381c317e5 0x70c4e8419384be)) (q (w 0x15bc54a81931b12 0x2e920c9c28b11d6 0xa2c4758193042e 0x24f41ee4087810e) (w 0x75c03382028327 0x7b411089f50c02 0xed42cb81690126 0x74e04380fb0582))) (q (q (w 0x334c300813b13e9 0x3ec16083b503a6 0xb54049814f010e 0x26b451e408780c2) (w 0x13643e1414f91ba 0x49c0c98c7683a7 0x80e16080fa8327 0x21c2ec81330d9a)) (q (w 0x4ec0bb408780c2 0x8562d5876c82ef 0x5dc049422181f6 0x5de043870905aa) (w 0x5dc3af87a3005d 0x21e16a8093010e 0x2db43b2833d0f39 0x8443d180fb0516))))) (q (q (q (q (w 0x97a0bbc061010e 0xa2c16a8a690d42 0x1a0c0998b2b010e 0x8b60bb806101f6) (w 0x1f4024826508d5 0x22425283bb0946 0x2cfc0e589790a76 0x1a0c2228179045a)) (q (w 0x4ec099865f0bb2 0x302c07d828b152a 0x1ce403080870422 0x1dba116c1770e12) (w 0x5dc03081210442 0x23b44c54177845a 0x5ec43084f108c2 0xa2c66988cb0c02))) (q (q (w 0x302c1408287167e 0xa2c07d82c10422 0x4fc04083928443 0x298c08085df12e2) (w 0xaec0bc825f09d2 0x337c534823f0486 0x8441108b6d112e 0x219c235422d8406)) (q (w 0x1124572848305f6 0x2a4c0578106850f 0x111c235830507e6 0xa1c5318bfb0aae) (w 0x35ec1a383ab070e 0x72c04080850a76 0x2cfc5b181bd12f2 0x225c6058203045a)))) (q (q (q (w 0x5ba116c2110442 0x302c116815d02b6 0xba44d0422d8422 0x4cc29d81cb0bb2) (w 0x225c5b6822d076a 0x84460581770442 0x1252030c061010e 0x21e14082bb025e)) (q (w 0x1d0a0bbc4c31489 0xc4430942218062 0xa062598cd6845b 0x2d82143c1f51a95) (w 0xdec22d42bd87ea 0xc160718d2a85d3 0x6a090c1210061 0xc2c625401b875e))) (q (q (w 0xa0e14188d08617 0x1df219ec00509a9 0x148417f43478b76 0x1f6007807c85ff) (w 0xeca169c2d30851 0x2dc49e43718b72 0x69628981a4870f 0x32aa0d5c4bd0355)) (q (w 0x16d40e643a5816e 0xebe2ac8546839b 0xdd208bc5bb022d 0xfe44f443759816) (w 0xf7625e8a1a8767 0x12fa1fac4b5122d 0x7244664429897a 0xc3e221830e888f)))))))) (q (q (q (q (q (q (w 0xc42190c0b30641 0x348c19d431185ae 0x1e0b380068677 0x9920a4c149035d) (w 0x158c202416785f6 0x9962b3847e835f 0xeda224cd090ae1 0x165c25443b78b76)) (q (w 0x118601885d288b7 0x134a23fc4b51241 0x12f44e144838062 0x662908018892b) (w 0x1972165c5bd0595 0xc417044a1816e 0x15bc0e644a385b2 0x12a62d98622839b))) (q (q (w 0x235a223c031088d 0x72424144b382c2 0x6616b80188907 0x2d2a104c20906ed) (w 0x135c5de42d789be 0x19e21bbc7670f52 0x34a40d544b592ca 0x21544b383230006)) (q (w 0x1dc1c341ab8302 0x1b41c387188977 0x4ec216866f0c4a 0x80c07d80610266) (w 0x7b462f88a0897f 0x134e03683868987 0x4ec21686710c4e 0x16ac38d80610266)))) (q (q (q (w 0x3ee10180fb097e 0x1982101c1330be9 0x16ac312437f86fe 0x2e9412e44bf8c4e) (w 0xa2c2b7890f1b12 0xcfc0bb44d581f6 0x166c10187e282ef 0x127c34b42038b5a)) (q (w 0x16e4030878f0276 0x182101c2030b5a 0x80c3f1833f8fb2 0x19c42d6866a8407) (w 0x19844208684893f 0x11fa26cc03f04ca 0x1841bd83cb068a 0xd1607d828b0b16))) (q (q (w 0x18744748a710d19 0xd264da83488797 0xf2c1bd88130ab9 0x184101813b0266) (w 0x288c22e842889e3 0xd26101834888bb 0x18440368cf70e21 0x21b4030813b016e)) (q (w 0xd1422e454789e2 0x151c385843b0b16 0x3ec14584f1016e 0xd16030837b0276) (w 0x1b420183491725 0x1c543108691016e 0x1841bd8813068a 0x2c9a1a2c13b0406))))) (q (q (q (q (w 0x12f42c580a909a2 0x3ec14580610876 0xd2619f83450406 0x1a5c34080a91889) (w 0xe841a280fb0516 0x18222ec061067e 0x184099837f09a6 0x134e4da85d486ff)) (q (w 0xd261a4837f08b9 0x1344513843b0325 0x4e4101860d164e 0x1c1c05481330276) (w 0xd1407d828b067e 0x134c030867b00da 0xa2c1a4867b00da 0x2a6030834501f6))) (q (q (w 0xc0c9cbf11631 0x175405888e30a12 0xa2c459817b1886 0x2b641c340b181f6) (w 0x20ac222817b0c1a 0x2c405486070c22 0x1244030837b068a 0x2a6099813b01f6)) (q (w 0x2c630d87c712a9 0x1c343b8856709d9 0x574523433f8832 0xcfa1a2c0fb0516) (w 0x28944d6825b16ba 0x3ec1458b7b068a 0x1e3c3c480610a42 0x2a45e7802f0f0a)))) (q (q (q (w 0x3354343433f8406 0xcfc13183458196 0xbc07d828b00c2 0xcfe0548203179e) (w 0x25bc331808714ed 0x2294114870d0d0e 0xbc3c780fb0516 0x21e0548203179e)) (q (w 0x10643b8858909d9 0x96c12b870d02ee 0x1e3c3c480610a42 0x2a41018bcf005e) (w 0x95e07d828b145a 0x214c12b834504bd 0xbc19f808702fe 0x3ec1458061179e))) (q (q (w 0xd9a12bc0a90406 0x310c2ea88c90326 0x64e07d828b02f6 0x8f40a684b90b09) (w 0x64c14586ab11be 0x8f607d88a504ae 0xc0441a841b08fd 0x52c42985f9002a)) (q (w 0xd161bb8776867f 0x189c34b80b71155 0x65434843498e36 0x65611e82570326) (w 0x2d4c1a288f30691 0x125c386434586f6 0xa0c4738195068a 0x7b4107833f1882)))))) (q (q (w 0x155412f82eb0196 0x80c5238ab10486 0x2dec030837b1026 0x3ec05481930516) (w 0x64e12b823d02f2 0x65624d85431ae9 0x49c065827b134d 0x3ec14586ab02ba)) (q (w 0x2dc67b8771047b 0x1c343c2868700da 0x18405487890c36 0xaec1a082ea84af) (w 0x67f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,8412526041763293757582),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,974962),(12,123615579938423446062776351),(13,1121523315909451977),(15,1121528813870252205),(22,97314430001211),(23,869295341987176495),(24,1572993),(25,576496490391207965),(26,576525631073271855),(30,8590868590),(31,1035913683047768086),(38,936862533691736203),(42,990907380299702411),(43,531487435575271486),(45,72845898136035275971076235),(46,62679545552958),(48,12953509966),(49,933951),(50,40047192331988312521137636160897663115),(56,576525631073640510),(58,8590868593),(62,96768768565387),(67,1080970025723347110),(71,6826119560573618430066),(72,8855405529915917942896),(73,11677450286),(74,114910240563337),(77,9150666051479267893455),(78,72543260780689007853240461),(82,64878769872943),(83,977373488317800582),(84,131956496408759),(86,8855378513267701153960),(88,37221913377809567359270082169905995814),(91,516155),(94,7869792829053270832865959347404818),(98,127008761110697),(100,1121520016703488157),(110,972895730905047175),(120,117659959230615),(121,47832447049742),(123,83017490227214),(124,1035898290959171646),(125,16644579511),(129,8855139778499065405462),(138,117659959230487),(139,563012080190742557),(140,819734304602464310),(143,14362787926),(144,136905372737665),(145,34086941048854),(146,34086941048846),(147,34086941016078),(164,262473513392659557448776220682),(165,873790146729820294),(166,1121515066753458342),(167,8486439136440018600103),(168,124804368777350),(169,391848903789715470),(170,4612231017210392879164),(171,873793445264703622),(172,873797843311214726),(179,75264524628593670587252920),(181,75264044855604722401665196),(182,10847144907794660253702),(183,8412539555311223431340),(187,131957033328807),(192,69823804979453883109982342),(193,1117024664487125199),(194,1035927981128999046),(195,74960116115567355575648304),(197,13282196230454150496295),(199,596757225045801650684908077250),(200,1040455772629557383),(201,131954348843146),(202,529884280718186081670788677694),(203,126455515504777),(207,13893132430),(210,508950193299922958),(212,1040455772025577647),(213,571997215260460432665081200814),(215,517962341498273814),(217,11678351531),(218,11544125578),(221,9187564043226247192749),(225,1121528813870096557),(227,114907086069848),(228,12885426239),(230,1035928528602734689),(233,15100551282),(234,783669770032767002),(239,113813212414094),(253,123616834470152191827386402),(254,4243142982560129671199),(256,2271877479334687806636249575604240),(257,131954348843137),(260,62266800977620804803100806),(261,136905372786883),(266,1117005965943611470),(268,1116998272919207993),(269,1040455771018895529),(271,5050914270840438401461761145094198),(272,105561036013646),(274,117655731068958),(278,58033752292059892903305238),(279,12215287987),(280,12081062034),(281,12215279762),(285,4243043903368260165654),(286,594280740024579620161789878286),(287,136904768463029),(290,9187523502031762817175),(294,75264192533143952200892568),(297,571996609764109536384279568406),(299,8855473089410034172000),(304,14497112150),(306,576517382991372350),(316,614076294640189571749867085846),(317,8855486620552029077654),(320,130304208887976),(321,100617461899411),(323,1080899647985541163),(324,113812541128848),(333,8486452634044761030790),(334,9187564043223428407462),(337,32989308665898),(338,562982392370012186),(339,32989308600346),(340,32438948806682),(342,436884901942657053),(346,100617193644201),(347,14362869846),(350,1974335),(351,12886450332),(352,16644833409),(354,616566985867709923647262564411),(357,37783396411922745173442591),(358,819754099772031039),(359,15436726383),(360,7600851288121161212048),(361,463901001410535466),(362,639039),(363,1121528813869990060),(366,75264524642109967228846280),(370,8486331036855090684078),(371,1117015867252219962),(372,16107036751),(375,64877025058838),(383,360331405596942367),(385,8597218666330316988586),(386,824242854582894622),(389,1121528813467541680),(391,75263565325826098019377288),(392,25840603807761),(395,941312800562167822),(398,75264524556531678234378434),(400,990905181410615443),(403,127007486042247),(404,1040455773166362759),(405,8523413693231168536710),(406,279249017500811281),(407,819740354534367366),(410,1044962121035858055),(413,8560329705974331482318),(414,1035946125621125267),(415,477900472430287547604514201680),(417,8855446081008154804368),(419,62126769537071),(421,123152752238688),(422,9150512907648506642489),(423,1116998264596930615),(425,114907555831896),(426,576496490458308633),(427,1486246156249423882),(429,117657945956491),(432,113263389532298),(435,873796744135131270),(437,4353949547791886106646),(440,62128917282833),(442,1085489020795371696),(444,9187564043226314096814),(448,495439944778039310),(449,1085497266461343889),(451,32437673631758),(465,117658281517142),(466,481917598876090382),(468,5050916748232006472816148891484312),(470,117659958960234),(471,563016481592983602),(473,132506722214096),(475,69822624243666292723662908),(481,968375087236817043),(482,8486322025807343861928),(483,4169243409676329164814),(484,355816808235876369),(485,8486204914619946491966),(486,974951),(488,616564265785070719723181228206),(490,972895731307700371),(493,117661972979858),(494,8486475169637500305608),(495,563014832191529022),(497,596757225156504630374375481510),(499,544971293200973879),(501,972895731106586825),(502,119309226336310),(506,136904768725208),(508,16175112400),(509,576525630670618671),(510,4243142982560129671193),(511,531473140380483654),(512,576525630402183215),(513,70376663924798),(514,531473140380385302),(515,531472590289027094),(521,8412728726839155613899),(526,123314123386405015691821122),(527,68725987016733),(530,4612208489314839396381),(532,8597218685024632193230),(534,16644055070),(536,12214329398),(539,83017087574045),(540,16644964481),(544,8412692696941886718105),(547,15436611648),(548,8855365002466603425834),(549,131954281201694),(550,8412728726838417309849),(552,819708464401399837),(553,1085463728604979342),(556,8892371089404491858087),(557,37783212007540648862769202),(559,64986515114354246910296094),(560,8855301932278463578160),(561,15571148998),(563,55314924076472482522644510),(564,8412728726288929980610),(567,123315045737123898500644930),(573,8855301943827094438029),(574,1026942224498704541),(575,9187559539076260069576),(576,68917073725758914401157277),(577,1116998272918863936),(578,1008923972597653593),(579,62128917250127),(580,436881601528569878),(581,463918595744325646),(582,118761685377159),(583,136355549028477),(585,100063209250830),(586,8412728729038246043848),(587,70376663924795),(588,70375254491216),(589,70375254458448),(590,8523422700980246069390),(591,131951865372700),(592,571983612963129092403693584443),(593,35738289143856),(596,66528037625918),(597,227),(598,13282155690358707970088),(601,1121528813870055597),(602,864791192133902366),(605,355816809309659165),(606,14497276099),(607,136349106577424),(608,69823436044572409723961478),(609,58337201502315884487073806),(612,69823103674365173534285847),(613,7342335619424583933977),(614,927811899902279742),(618,869295345477451944),(619,1008923974476578905),(620,569517101358584964298997981206),(621,1085494518957662409),(622,1121523315305357481),(630,563014832191553595),(631,75264672256597150896947383),(633,9150666051479267508390),(634,516151),(635,563012083009732682),(637,70375254491224),(638,4058765635257266298927),(640,571996609764109536384212213782),(641,824242854582894678),(642,4353724365611158724633),(643,8892393607397661745211),(644,75264635295529717749399686),(645,16108069036),(646,15906611372),(659,74962256293718160435437736),(660,122408351372412926619615298),(661,8892371100401353334978),(663,25840603807758),(665,563012080190840849),(667,113262583472192),(674,1121528812863414441),(678,4243016880121228550169),(679,824254948606820487),(683,16443408564),(694,72846193157825370428661928),(698,4612194984014522097711),(699,16107815023),(708,974935),(710,126456051982442),(712,70376126865470),(716,1121514516997619865),(719,75264487744115471537578184),(723,1080990366620901488),(724,100063880601703),(731,105561036013615),(735,117570471193471488694116358),(736,8486466158039661658246),(737,14942159955973048975366),(738,14315123789751604543522),(739,15089887040847405711394),(740,5050891988524120531592713103032454),(742,972895730972352647),(743,62128917282895),(744,83570333179928),(746,1040432681274695830),(749,1080987069696835665),(750,80273610948675),(752,1040455772629491847),(753,80273610948638),(754,1035908187906162790),(755,15052993570294320398402),(756,6161743979463571816470),(758,1121522216330772663),(759,132506520658095),(760,576527280475324478),(761,80273610948722),(762,85770228973582),(764,1080944184179867760),(765,702641815480746012),(766,1116972981198831736),(767,80273610948714),(769,47832447049754),(770,75262753538480817680253084),(773,4612167936026263920666),(774,1425454),(778,508960089509019662),(779,66498668621138906093764750),(790,72846193301955953345216706),(791,16644882551),(798,101167352111273),(808,64685206127272410331078795),(809,123159127646304),(825,15435948062),(826,436896997308817433),(836,7158124910807975280774),(837,75264044999736405299626178),(844,1121523315976560841),(845,819735405792378934),(846,80273610948666),(848,83017288900634),(849,8264843959344266731542),(850,1080977166776803358),(852,927821796849270862),(853,9187559539074112348340),(856,32437673607190),(858,132506721951920),(860,564559297937638673671957897362),(862,1035951071812313184),(864,132505043869835),(866,98967590600828),(870,136905372475561),(871,8657838110),(872,136904701403248),(873,355820107844632593),(874,797195961876471822),(875,100067437764751),(876,116009685147786),(877,576523981403512894),(878,62569401416945530645364870),(879,75264672256597150561394838),(881,8855301932278463569979),(882,113261912383542),(888,576525630670594095),(927,968391031765778567),(929,70376663924814),(942,7896134305131719491634),(945,70376126996558),(953,292764214429425678),(960,1040455773166289031),(996,1080969473349263407),(998,1026942225639678146),(999,113813011112078),(1000,6530642833789474390030),(1001,131956831797359),(1005,12282355847),(1006,1116971880411979792),(1007,932357836364963985),(1009,16107962497),(1011,436897547735801887),(1013,35736208457742),(1014,8855473062466563088465),(1017,4722911482203211235383),(1019,279253415547314190),(1021,576523981403512891),(1022,8412670175645416308881),(1023,68916594069877852527411339),(1027,545000433480638526),(1030,16644489335),(1031,1117006520397512823),(1032,136353267253359),(1033,131956832059503),(1035,136354878636151),(1036,131956831281259),(1039,119310837670039),(1040,936862535571259531),(1041,68723839295536),(1042,78619242389526),(1045,106109314777104),(1046,1008889887065841751),(1047,4722911454161839267857),(1048,13825441903),(1049,436879402505281550),(1050,62128917250065),(1051,4612122903329330626591),(1052,563016481593212990),(1053,1044962122311065775),(1054,559606930624056423382736355374),(1055,1121523864993988761),(1056,32437673631766),(1057,963850593868234838),(1058,576496490458341424),(1059,96768768655499),(1060,1085491219280551951),(1062,86322065752122),(1063,80273610948732),(1064,864771402066083904),(1066,1040455773166624934),(1067,68725986951197),(1068,1040449725382910154),(1069,616566985867583820107105157180),(1070,576523981604839483),(1071,8412728724089973891266),(1072,1085491219147604166),(1073,66526963761232),(1074,576523981604708414),(1076,265742616665235481),(1077,563014832191529019),(1080,563016478237351991),(1081,1040432131183337622),(1082,9150593984536427307062),(1083,1121530462063755417),(1084,9150593972441799458873),(1086,828762948898177171),(1089,1008923428546789520),(1090,136351656632350),(1091,8892371093803075444872),(1092,118761685704851),(1093,4722884455656503885871),(1094,14430003350),(1095,136352327721024),(1096,1116998272918937664),(1097,1117015865104982112),(1098,117660630048832),(1099,1085473625686343855),(1101,292759816382890001),(1102,1121524408642306150),(1106,1121502422369714342),(1107,131951596937240),(1108,8412683685340961161351),(1109,355818457503285265),(1111,1035945575462789254),(1114,516143),(1116,16107036702),(1117,70376663924783),(1118,1040432130981970062),(1119,1035945575999725773),(1120,13825335326),(1121,85766269542459),(1122,78619443716118),(1123,927847083804196911),(1124,15503745190),(1125,8892344067255361183910),(1127,1117024664419754112),(1134,1035923583082487942),(1136,16108011631),(1138,869295345141883022),(1139,15436791927),(1140,126454307012635),(1144,16107552879),(1145,563012083009585200),(1146,123152752181295),(1147,123156980162656),(1148,544999333096251417),(1149,1080987070167130256),(1150,118209782341767),(1153,391843957598208031),(1154,1116994424628682904),(1155,517946946456313882),(1156,576525630670954558),(1157,8657977441),(1159,15369437304),(1164,15906472108),(1165,8412728726839155589314),(1169,8892357587952331268290),(1170,136347294523422),(1172,72543814313632103021019278),(1173,125908511481958),(1174,5313175747020741402650),(1175,563016481593065532),(1176,563012083009683516),(1178,75264524651099022461124785),(1179,4464503913093844484121),(1180,6494042121949904592922),(1183,562985691508981786),(1184,72846488431799445993537592),(1185,9187564042676491460815),(1187,1085473625417785500),(1188,136351119769643),(1190,4612231017210728382493),(1191,8892357580805304344770),(1192,136904768684244),(1197,65289926854581615318982670),(1199,4243215040154167599151),(1200,1121528813870317779),(1201,8486326528305781686415),(1203,127008760782983),(1204,4169459592354651783182),(1206,4464643520833666670617),(1207,562982392370028573),(1209,75264524642109967430238414),(1212,103915594293390),(1213,96218677321870),(1215,896281202939060246),(1216,134704537428114),(1218,132505044328590),(1219,1121528813870399654),(1220,35666521691354353029759001),(1221,1085491220020134095),(1222,1085481871218172070),(1223,13825335343),(1225,83568722632727),(1227,7084252354570109820987),(1229,64685316695120469262262342),(1235,1121523862846480534),(1237,1040449725315760270),(1241,9187505493132019597506),(1243,8412710711340798976150),(1246,4612231018861204095058),(1247,864749956622573611),(1248,936862535705477262),(1249,1026944424931295426),(1250,576496490391142429),(1251,126454307086364),(1253,4611978784842115702810),(1254,9187564043225643098295),(1255,127558852468911),(1259,391845605254864921),(1260,1121520016703504534),(1261,544971293200973880),(1262,1121523315976626377),(1265,109412682498185),(1266,1121528813870252208),(1269,571997214079711165617330774162),(1271,122105197422654854925770786),(1272,123314123386405014953541657),(1273,1040449725517127830),(1276,648576623611994127),(1279,8117531279314249793682),(1280,1085494518957400233),(1282,1035925232752582790),(1284,819750800968704143),(1285,8301818543626697916550),(1287,114363102478471),(1288,1121530462130856089),(1289,8412692694193309008011),(1290,9187564043226314367183),(1297,1121520017039089872),(1298,8486331036855090659496),(1300,562985691509047338),(1301,130307229155533),(1305,1121523315976364201),(1308,74962256293718159898493070),(1309,1121530463808970968),(1314,1080992019110232231),(1319,616563661100750440629039333570),(1325,1040450275608510671),(1328,576496490122706969),(1329,1121530462130938039),(1331,1085463728873414795),(1332,1085473625216540847),(1333,4353868498943659786262),(1334,1044962122311000233),(1335,576514084523606095),(1336,355818457503318033),(1337,436883250795986966),(1338,4612194984016132972623),(1339,101167352152230),(1341,132506722107596),(1345,132506990485680),(1346,9187564043226448634064),(1347,562985691509022737),(1354,1121502422705299632),(1355,114363102224523),(1364,8855401009271242760281),(1369,972895730301067417),(1370,130305953980587),(1372,127008761258150),(1373,62569364289242712597422128),(1374,833236304170303548),(1375,1040450275608019079),(1379,1035947225669755014),(1381,132506654998729),(1382,8486331036855224877224),(1385,8560329705972183711912),(1386,100616455241874),(1387,1121523315238314134),(1388,113259361722383),(1389,75264524556531677361733805),(1390,9187505488733838868674),(1391,1085463729074946190),(1392,1040450275608289415),(1394,9187505488733100589209),(1395,932356186829086859),(1397,9187564043226448634072),(1398,136905372664009),(1399,132506654875817),(1400,1121523865061171353),(1402,9187518998982964994201),(1403,680096874207895578),(1404,131953610055734),(1405,1044962122311327951),(1408,9187564044322335940742),(1409,8486322025257252274310),(1410,132506722107595),(1411,9187564043225576104141),(1413,75264524628591471295561922),(1414,1085485721589465289),(1415,1040449725382910157),(1416,7121294492848293650486),(1418,8117513262166759915663),(1420,96218408665226),(1421,1049465169229701254),(1422,1040428282691272873),(1429,113260167282715),(1430,131951865233435),(1432,927847080649941007),(1435,98967590600818),(1438,8855139796093801996316),(1440,1491007),(1445,132506721845420),(1446,864790096045736000),(1447,8486443636193032790150),(1449,1080977169931051089),(1451,8321884203),(1453,72846340947976033335263408),(1454,16443400371),(1455,1040449725315334291),(1456,1572927),(1457,869295894897729693),(1459,124806650757288),(1461,9150368752869824749594),(1462,1040432681274704047),(1463,7969961829223346929810),(1464,1040445325188653191),(1465,1040455770549117063),(1466,8412728724089973784721),(1468,100616522031134),(1469,9187577558973266985127),(1471,123709890822174),(1475,132506655137993),(1476,1121528814205984944),(1477,72846193360509896266252482),(1478,8892357580805304238225),(1481,1080990368768385136),(1484,563012083009781840),(1487,116010759012502),(1489,1013423729169260689),(1490,1026919682631073959),(1491,118761685573767),(1493,1117015863091470423),(1495,8117513263266808783002),(1496,136905372336297),(1499,1121514518809747640),(1504,8855364996965891448886),(1505,7748497284557959864409),(1506,15435972719),(1507,16644751479),(1509,927841582420713487),(1510,4169243410226689130510),(1511,15033810990),(1515,4058576456583313965070),(1517,391847254522273806),(1519,15435948090),(1520,9187564045974489211056),(1521,74960522106096258035064984),(1522,128106460790951),(1523,15436054639),(1525,2914864819260679757841),(1526,130303940485286),(1528,101167351849095),(1530,13960339651),(1533,16443400372),(1535,126456723005504),(1537,1121502422705234089),(1540,990911229328965786),(1541,16175112368),(1542,15503769766),(1544,4612231017210728374301),(1550,932341339932188702),(1551,132506722107533),(1555,1012654900665982928595003260938),(1557,1121523863517585497),(1560,136903225057464),(1561,9187491977930661314694),(1563,1035951623716331725),(1564,968374535332282392),(1571,1121523863517585588),(1575,136904768422068),(1577,10201063448),(1581,1026919682631098536),(1582,15435948079),(1583,481917598943272974),(1586,12215238719),(1587,569511057688933808552142848134),(1588,15436529783),(1589,963853886832238615),(1590,517946396499173398),(1591,100059182391339),(1593,1008905284121591904),(1597,1035926881885814886),(1600,4464643554371925901368),(1602,1085495067438088337),(1604,32989308665882),(1605,8265069139324829949967),(1606,517946946456313898),(1612,13825359983),(1614,932341891634380939),(1615,1117024656970113136),(1617,97315168198715),(1619,9187564032778806075537),(1620,68723839295544),(1622,9187564043776405405867),(1623,1085497267669303441),(1625,4722911475606074622008),(1626,9150404801458388541468),(1628,508942496181977136),(1629,68917073743777711762563266),(1630,391856601444900889),(1632,563012080190840879),(1633,4612194978515957276719),(1635,1035908187906162799),(1636,101713214709819),(1637,4612203964823819771933),(1641,1085495068646301872),(1642,43433863667734),(1645,136353267245134),(1646,121503618965583),(1647,103916131229862),(1652,78620920307743),(1655,9187527987483609186358),(1656,1049431081818857606),(1657,126457662529583),(1659,4169428079254035374094),(1661,1080990362393010288),(1663,1080922191195471951),(1665,113259899117592),(1666,824254950418817166),(1667,126457662595150),(1669,8855256872091256086554),(1670,7158165463545855164550),(1672,1040450275608486038),(1675,391845606865494045),(1679,455617248347785962607578832910),(1680,1121528813870317752),(1688,576496490458251311),(1689,136354877857822),(1690,1080962878159519856),(1692,8596745750431660777551),(1693,14362271774),(1694,1026919682966642856),(1696,126456051982451),(1698,136349911810095),(1701,131948911910955),(1705,126451824091242),(1714,9150512885652569923662),(1727,8486186877131357364311),(1729,103916198355110),(1745,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18403680b70479 0x49c06986428683 0x215c33387750256 0x298a1a2c0b70f62) (w 0xe8c20d80ef0dbe 0x1dfc42b86610936 0xa2c1a0834519ee 0x64c005800301f6)) (q (w 0x80c12b837b16a6 0x100a1a0c06100da 0x8f41bd88131726 0x80c030806d0682) (w 0x1344615423d816e 0x187c07d8b990936 0x95c030837b16a6 0x8f431386210406))) (q (q (w 0x100c1e6868c847b 0x204c10180b7047a 0x195a11ec06106f6 0x1aac24c8473067e) (w 0x1c6c10180fb0516 0x2d4c11e87130e2a 0x8f6030837b04ae 0x83c54a84ef16f5)) (q (w 0x95e11e80fb0516 0x337c0f181b10585 0x1e454a812f04ae 0x8f40c980fb041e) (w 0x4bc351882a83c7 0x3ec14582630196 0x181212bc70d011a 0x28140ae815b025e)))) (q (q (q (w 0x2f3c017825711ba 0x80c07d823d03c6 0x78e0c980030152 0x1ae40a6881f1819) (w 0x2294131808716da 0x15bc487806106f6 0x2c00780fb0516 0x2c2043c1e30326)) (q (w 0x1e24030852102d2 0x2f3c017870d016e 0x80c0f1808702f6 0x12ec34340b18152) (w 0x4bc331870d00c2 0x5ec5e7802f0162 0x80c05481e3010e 0x2a603b8696810f))) (q (q (w 0x1ee2058c1c305ad 0x18438d80a9074a 0x1c3403b83a48327 0x16bc01741e38d0e) (w 0x1840f18786805f 0x64e0b48193005e 0x24d44e6881f08c5 0x1841bd825f05ca)) (q (w 0x78e04380fb0516 0x360c17580a90985 0x1c6c14580610a46 0x3ec043802f0f72) (w 0x1b54175402f8326 0x1bc386828b1b06 0x64c07d82570c36 0xbc3c38061005e))))) (q (q (q (q (w 0x18645f58660805f 0xf2c245870b0d0a 0x254441813f061e 0x19c29d83970132) (w 0x56c5b189790396 0x2db444b806106f6 0xa2c017860d0422 0x1be04382bd01f6)) (q (w 0xbc306812708cd 0xa2c12f80cb00ce 0xc3448c409581f6 0x14ec04a83f708aa) (w 0x40409f80790132 0x90c12f84e914c6 0x225c1618a69047e 0xa2c017860d0422))) (q (q (w 0x1bc04382bd01f6 0xaec10484d4812b 0xdec5f88095025e 0xbc306889700c2) (w 0x1bc07d828b010e 0x2b741df80a2812b 0x6d4007835b0082 0x298c08080a7027e)) (q (w 0x29a415d824304be 0x79c472817918b6 0x243c037809503d2 0x183410888970ade) (w 0x3ec1458087005e 0x21c5348230805f 0x293c1dd816680df 0x97c61980ef0d16)))) (q (q (q (w 0x224007800b00de 0x84409d830b16da 0x15bc487806106f6 0x2fc40178139010e) (w 0x78a037c0fb0516 0x19ea04ac0870422 0x53421d84d919aa 0x184065825b053a)) (q (w 0x135409980fb0242 0x844049821d042e 0x254043802f057a 0x24c2908ad91a3e) (w 0x1841bd81ed0422 0xaf407d828b0276 0x2b7a030c087005e 0x2a540de808700de))) (q (q (w 0x1a1204ac0fb00c2 0x2b32054c68d0ace 0xb0c04a828b128e 0x3ec54a82390266) (w 0x70c043802f00c2 0x4cc04382390586 0x3ec0308a95005e 0x2a5411f8c46827f)) (q (w 0x6d20b3c0fb00c2 0x90c0f385090016 0x13ac58084d500de 0x2a54017808702ce) (w 0x97c12e802700c2 0xbe07d828b027e 0xbc0ad80951449 0x18454a813f0162)))))) (q (q (q (q (q (w 0xbe07d828b010e 0x1863b28cbd0c85 0x1be536819d1639 0x21e002800b0111) (w 0x1ec2044c6cf0d0d 0x12d434a40958b52 0x4fe1a786e681f7 0x1bec39782710f79)) (q (w 0x2d840178b4082cf 0x1b9c2b4871082f3 0x1a440ff86088327 0x322c343419d8cfa) (w 0x72e1ce83808387 0x230c32b82b90e35 0x80e15782ca83c7 0x278a104c20d0ad9))) (q (q (w 0x1caa10ec0a30252 0x2bc2118c72f0a22 0x1f340c7423995ca 0xbc08f418f87d2) (w 0xfa42cf423d856e 0x95e1ce87148487 0xa8c01d81b90291 0x2084586403b9912)) (q (w 0x11a20a4c319129e 0x63c57541b99286 0x143c389418f89be 0xd343ae425b8e2a) (w 0xa2e090849e84bb 0x21641c980490981 0xdec3a142b78b9a 0x2e241b989e4857b)))) (q (q (q (w 0xb2e03583868587 0x1a4216bc6630d0e 0x19aa172c2cb106a 0xb9616b82e5106a) (w 0x1a3a185c7e31175 0x1a4415984731262 0xf1a187c2cb0d2e 0xce429485f70316)) (q (w 0x1ac1b8852d0ae6 0x19c432d866503ee 0xc3c3358b3d0c9e 0x22d418582d705ca) (w 0xcb20c5c7e3011a 0x39442841f78b42 0x14dc20140e581c2 0x199c08b87b085af))) (q (q (w 0x2af42c5411788f2 0xae408b87ab09d2 0x270c3d886671366 0x1e4c3a3847908ee) (w 0x45e16c80310592 0x71a0d1c1a319e1 0xe7c24d42b98842 0xb96287872c8593)) (q (w 0x886017837b0441 0x153a185c42110c5 0x98a042c0850006 0xc4a131c29101c6) (w 0x41c618858707e6 0x53c0ef85ed15ca 0x21414880e30012 0xac0ba817f0046))))) (q (q (q (q (w 0x1ec200ec263003a 0x32e2011c7111982 0x10ec06e402b84ce 0x100c2c4823c829f) (w 0xbc018832711c2 0x5d60a7837b05aa 0x262c61b84750639 0x53c0ba83b51286)) (q (w 0x8820a7c3270012 0x1624110417591ce 0x24c1938c5d047a 0x98e1bd82d5010a) (w 0x374507835915b9 0x98e00483f904c6 0x106c56e849b0f05 0xbc018800901ba))) (q (q (w 0x98c1d58397029e 0x108c2008642861f 0x10043c2431d847a 0xdec16a88e7063a) (w 0x100218ec02f0062 0xdec16a87850ace 0x74049831d0936 0xe5c187823d010a)) (q (w 0xc41bd82d504c6 0x98e0a78327005e 0x37411e801d1afd 0x126c0a783270836) (w 0x98c3f6802f0062 0x1f4c11083cd064e 0x761938263039e 0x1e4c56e87fd1381)))) (q (q (q (w 0xc9439f82bd079a 0xc400480dd01d6 0x98c0e787d3005e 0x5d400e807f064e) (w 0xc9c13181cf0fa6 0xc41bd8762803b 0xc9c3c287d3005e 0x24c131814f003a)) (q (w 0x761bd82d5010a 0x211a03fc5af0f71 0x6d45a580031636 0x8445d883c5037a) (w 0x39c2ea414f912e 0x131c0d084f282eb 0x88628786688343 0x98e2d785250b25))) (q (q (w 0xaf634b8b990d21 0x176a187c565002d 0x261a18ec3971446 0x22a2192cba516ce) (w 0x21540c08a09004e 0x77e0ef8312804f 0x2142193c3eb07b9 0xce642785f91982)) (q (w 0x77a19fc92b0355 0x100a0efc3231256 0x143c05b8523091e 0x16fa1a0c7190f6e) (w 0x2dc093812300d2 0xd2600b84cc868b 0x1e2a02ec06300b9 0x1ac3fb405780ae))))))) (q (q (q (q (q (q (w 0x5c03183fa869b 0x146c02b434f83a6 0xd3c00b80630f6a 0x1e2a02bc6e10f6a) (w 0xf20e9c90b03a6 0x18c170434f8062 0xd26031834886b7 0xf8a170c2e10e61)) (q (w 0xdc62718173041a 0x1a4a1b9c1db1695 0x74c01e4377824e 0x18c065837686ff) (w 0xdc41038b3686ef 0x1ed464c850f0f76 0x15a1b8c0570956 0x1a4c08582b31272))) (q (q (w 0xe0638b87c30cda 0x14443dd821105c1 0xacc02b80630f5a 0x74c336803d03da) (w 0xacc1ad42e18f86 0x1324420435b83da 0x1bf43dd85130ed6 0xd6c398802f0422)) (q (w 0x15c1c0803d05c2 0x19b434981d30f86 0x19c1c3403d8e2e 0x19b4349803d05c3) (w 0x11641c9403d8e2e 0xe0628787b486b7 0x1a4a1a4c1d30691 0x4cc01e43a3824a)))) (q (q (q (w 0x18c03383a2874b 0xefe49f87308747 0xf4097892d0d25 0x24fc398876b00c6) (w 0x18c2648122807b 0xf434983a38746 0x3e201ec02f0dfa 0x3e60e98063002e)) (q (w 0xf63e183bf007a 0x1bf42ea828d011d 0x32c06980db0c92 0xa54690408f80ae) (w 0x106c41684210f82 0x8dc439428d8922 0xf1e26f8cac877f 0xf2e0f48be50725))) (q (q (w 0x15c5b88b5f0be5 0xf2e1e5853c87c7 0x13c0bd89ab01e9 0x2dc400588470106) (w 0x40407e888687d3 0x6f40df811d08fa 0xfa42f981b5017e 0x1c5c01e810b0cda)) (q (w 0x2dc434987530f3e 0x1eec02b8c99178a 0x69c02e87b50a1e 0x13841d8853e81fb) (w 0x7040df811d08fa 0x1d4c3cf81b5037a 0x1ed428787bb017e 0x32645e28b710be6))))) (q (q (q (q (w 0xf20dfc05700ba 0x6fc33687170216 0x29aa01ec1a70d26 0x1dec18a84c9051a) (w 0x5ec24e83950dfa 0x211c041804f13d6 0x1e7c07e803d0016 0x1a4c02b80170ea6)) (q (w 0x143c3dd8bc51932 0x1dea01ec05d0f6a 0xfa424e83950996 0x5c3cf8083009e) (w 0x2f1464c869300ae 0x242c1a940fd80ba 0xc5433a86fc837f 0x15c0f4839302f6))) (q (q (w 0x1745e286491932 0x20b406981bf104a 0x1924349849100c6 0x1bf4065850081a7) (w 0x28540d487c107c6 0x3f4069877b0646 0x12ac031803d0c92 0x1eec02b8c99178a)) (q (w 0xf602e87b50a1e 0x279426f83890989 0xddc1f1877a81a7 0x32740f380670926) (w 0x2f1402b81e502f6 0xf601e805d1932 0x1bf207ecbc500b9 0x2bc05a88730746)))) (q (q (q (w 0x4243498b710be6 0x3f402b803d00fa 0x1cc201ec05d1932 0x1c5c02b8211005a) (w 0xf43da850f0f76 0x5d4324402d80ba 0x15c138827f0dfa 0x10ec690403d84ce)) (q (w 0x1e2c133803d0f82 0xc439882e3005a 0x1dec02b80630422 0x1d43dd403d83da) (w 0x133201ec1d3007a 0x129429d836d10b2 0x5c3a9879f1236 0x1e2c0e9803d00c6))) (q (q (w 0xd2201ec77b005a 0xb43c5803d1316 0x1e2c3a9879f0a56 0xe043dd403d805a) (w 0xd5201ec37f007a 0x17637e82d90062 0x1e2c420812d0cd9 0x17403ac649005a)) (q (w 0xabc01e86fd01b6 0x232c28787ba80bb 0x211c19581b50806 0x1740bd8b7303ca) (w 0xb43c58063002e 0x12ac01e83f700ae 0x5e16c80310f6a 0x137c4f28cd30675)))))) (q (q (q (q (q (w 0x1c5c00b87c280bb 0xe943c540178d26 0x5e00b8731005a 0x8443dd850f06fd) (w 0x3f63da801700ae 0x298403a4175869e 0x1cc401881ed0e2e 0xdc40b0808f01fa)) (q (w 0x1a4c01e801702ea 0x21f4133894080eb 0x14c43e086510be6 0x20ec0c8829d1572) (w 0xed403a86fd02f6 0x143c1b88c990f76 0xb43c5806302ea 0x12ac01e83f700ae))) (q (q (w 0x3f439880170f6a 0xe2429d401781f2 0x2db40bd81a10352 0x12ac0e4803105ae) (w 0xcaa016c02f0d96 0xbc365817b1112 0x15bc038883c807b 0x7240188249005a)) (q (w 0xbc255872d096e 0x160442a803c805b 0x55c016888f112a 0x259c5b68bed036a) (w 0x5ec38f81dd008e 0xbc36584ab1076 0x5ec40f814c805b 0x2194391403d8352)))) (q (q (q (w 0x20f4287803d10aa 0x72401882490ade 0x12ac00b872d096e 0xf601786cb02f6) (w 0x223c29a804d05ad 0x10456a803d09e6 0x7a458c8d3d0016 0x72401880c5005a)) (q (w 0x12ac41d817b0e52 0x19f2016c02f0d96 0x19c01781c9024e 0x1b2c01688bd0196) (w 0x2f6c391403d805e 0x69439088550cfa 0x68430982910c6a 0x2d3410482050e5e))) (q (q (w 0xf42ea8873046e 0x22f40f2806f00ce 0x12ac0d48315005a 0x1b2c0bd87290392) (w 0x1454118802d805e 0x20e4326403d8a46 0x5c321864b0a2e 0x2c3c32282d50876)) (q (w 0x18e431d885f1236 0x15e2020c4330c82 0x5a02bc54b0b56 0x314c20140638be2) (w 0x10602086450a32 0x104037c559002d 0x1932020c43b0c96 0x10ec32580410b56))))) (q (q (q (q (w 0x1c62ac83de8083 0x84435a8be31695 0x24243224075805e 0x192c2ad864d0b56) (w 0x23e31980b70c86 0xc9a07cc3090291 0x19045118b8b07a6 0x3f604780410c72)) (q (w 0x190407e8aed0929 0x6e207ec08f0082 0x23c07e83b515da 0x23e02086390c82) (w 0x3f61da8323056d 0x23c320852b094d 0x2dba0a4c6390082 0x1054690898704b2))) (q (q (w 0x191428c806282af 0xc840ab864b0c76 0x270c20a80fd0776 0x248c1e984ab0782) (w 0x10404786390292 0x55c32585ab0c82 0x3f432684ab0642 0x10541e089c30776)) (q (w 0x18e40a4892307a6 0x314c04780410c82 0x23e28786448083 0xc40208647092e) (w 0x193415783b68293 0x314c02086470c72 0x190c2b286310c6a 0x18cc00b81490ac2)))) (q (q (q (w 0x1b44ad88aa8083 0x8ac152864c8293 0x42c0178631002e 0x10409986290c56) (w 0x9345d541578c66 0x16bc32641758836 0x1894036876c8343 0x6860d0863e834b)) (q (w 0x1e1a0dfc1330cd1 0x1fe3d9807f0242 0x1fc4a485ab16ad 0x16b43dc407f839e) (w 0x16bc5ab407f80fe 0x74e03f81ad0e1a 0x18820eec2150edd 0x1bea102c6270b5a))) (q (q (w 0xc401787010b5a 0x31cc2d786c48413 0x1a5c2d68690842b 0x18441a6867a8463) (w 0x74c09c813b0c66 0xc4017859b18de 0x1ec203fc07f035a 0x192a0e9c7850b5e)) (q (w 0xb0409c864d0b56 0x16bc38042378062 0x936018802f0de6 0xa3638085ab0dfd) (w 0x10b425f831101a2 0xc40178121046e 0xa760688156846f 0x1052152c4ab06f1)))))))) (q (q (q (q (q (q (q (w 0x25bc3df42b796ba 0xc4017828c85af 0x1c342d7871a851b 0x1fc646801685b3) (w 0xc2616c82ab049a 0x74a152c02f0549 0x7b40e782a505a6 0xc24160829305d6)) (q (w 0x1fe126807f0062 0xbac133895f05b1 0xde410a81d3042e 0x73c01784ab0d9a) (w 0xc2401882c1049a 0x8dc03fc01700fe 0x1fe018807f0276 0x1ce20e9c3b50721))) (q (q (w 0x85e17b82f910c2 0x17d41c385ad0e29 0x166c0998231093e 0x8c211bc7e30062) (w 0x4ec11b820500d6 0x1ae018807f0fc6 0x1fe38a85ad0e35 0xc04102c43b07b9)) (q (w 0x16bc3ad423785f6 0xa4c10a42d38e82 0x31aa10ac031052e 0xb840f34297853a) (w 0x7741da83ca853b 0xb04017806700da 0x1ac04984390422 0x12fc09380310b36)))) (q (q (q (w 0xa3416082970276 0xb0409c859b0062 0x2220eec42d0062 0xf12146c0310272) (w 0x48404442c19762 0xb02044c1dd0462 0x24c10881dd005e 0xb06018859b00d6)) (q (w 0xb0c11c87f70341 0x2240ee82c109be 0x8440f380671816 0xc42cd806b0126) (w 0x77409082d3049a 0xb06434807e8473 0xa2c03f88410111 0x22409c82970266))) (q (q (w 0xc411c82090fc6 0xb04104408983ba 0x4cc14588a70462 0x1f8c0ee80310272) (w 0x99c63682d88413 0x225c14c81a101a2 0x1ac0498089037a 0x48412680310b36)) (q (w 0x8e6104801703ba 0x93404481a71919 0x5c16c81dd0242 0x8e410a82eb0556) (w 0x1ac04980310422 0x77410481210b36 0xa2e64682d88473 0x2240d382ab002e))))) (q (q (q (q (w 0x7741048121049a 0x6842ca89888583 0x8ac1338239051a 0xb0444b824d05b2) (w 0x166c03580930062 0x6860ee82090242 0x105c0f48025169d 0x31b412780cb02d2)) (q (w 0x165411581a1023e 0x14ec133824d005e 0x48416c8b891506 0x22460182930502) (w 0x82416088970422 0xc42cd806b0126 0x225a012c01703ba 0xc40de81c117c2))) (q (q (w 0x7742cd806b0126 0x1fa0d0c0250112 0x47c099849f13ae 0x113c4538031005e) (w 0x8c40ee80250fc6 0xbac155828a80ff 0x6840908215049a 0x2240d381dd0062)) (q (w 0x10ec03f4089802e 0x940ee80890fc6 0x941088208804b 0xc42cd806b0126) (w 0x7aa018c403004b 0x9a401d406b8bd2 0x15201dc18d0456 0x199a03fc35f08fa)))) (q (q (q (w 0xf4c3d8807f10ae 0xe443e783970ffa 0x1d1c5d187850b82 0xd7c03d80030f26) (w 0x1c4430587a88113 0x22604480930f62 0x1d0a090c025092d 0x94171418d804a)) (q (w 0x776012849a8343 0x15f2104c02509f5 0x942bf4215804a 0x8e601285788463) (w 0x164a126c0250af5 0x942c7428b804a 0xa4e0128498851b 0x14b2160c02505bd))) (q (q (w 0x9442242d3804a 0xb7e0128a6e85b3 0x2982171c02510b9 0x944e242f9804a) (w 0xc4601286da8613 0x1bc21a4c02510c9 0x943fd434d804a 0xd4e012888a869f)) (q (w 0x32ca1aac0251a61 0x944674371804a 0xdfe01284a086ef 0xca0c3c025030d) (w 0x941324033804a 0xe0601287f284cb 0x16421d1c02507f5 0x940ca43a5804a)))))) (q (q (q (q (q (w 0xec6012882e832b 0xb2201ac0250069 0x9403142c9804a 0x18e3718714804b) (w 0x16640738443056d 0x1e1215bc29110ee 0x1584018434b8696 0x4c00285c88783)) (q (w 0x2c444b43e38016 0xb1c0e440b18422 0xb1e2b280308393 0xc204ac0950061) (w 0x146401843e99a82 0xa2e27f828a87d7 0xb3a1f9c54b0499 0x1c4a1fcc57709be))) (q (q (w 0xc21fdc7090a32 0x2c6c5a54401901a 0xc0178211108e 0x10660bc80308807) (w 0xabc27c85410545 0xbc39587110f62 0xb3c20c85611a82 0xf6a151c4ff034e)) (q (w 0x143448c846b061a 0x108e025800b0382 0xa8c6a981210e25 0x53429342a3859e) (w 0x2b5420682810a62 0x20ec0d480c503d2 0x11c00584ab02f6 0x472023c1c10366)))) (q (q (q (w 0xebc3db42818186 0x8ac3dc8211078e 0x1034514872c881b 0x11c1e786f90456) (w 0x1ee4025842308d6 0x6cc389850d0a16 0x2ad40e081a7036a 0x76c1e3440d8546)) (q (w 0xdcc263442d930e 0x1c6c418812086e7 0x1bbc11583ae8867 0x10e620085191022) (w 0x203421c83fb0061 0x10b4406843302f2 0x108c2358047079e 0x12ac55a850d0a16))) (q (q (w 0x6cc025840d0546 0x14c426340478382 0x146c04941b397da 0x11c0da42a38b4a) (w 0xc3c01840478382 0x11e0238016881b 0x24641d58a970369 0x199a023c0470382)) (q (w 0x1c42211c6690622 0x142a188c7130622 0xc2023c1c1008e 0x121c37741c191c2) (w 0x10e61f680308867 0xa32222c8f10061 0xfb441c428d89fe 0x11761f6840088b3))))) (q (q (q (q (w 0x10c41f6843b0801 0x119e1838da288c7 0x11a6161821106f1 0x1bcc32a841b08a1) (w 0xd2408f445188c6 0x11461f6843108a2 0x47a22ccb4108b1 0x116437f843b074a)) (q (w 0xe9222cc3ed1682 0x1c02231c11f07da 0x10c4018445988b2 0x1176218845c88ef) (w 0x452245c37b0319 0x61a247c0cb1a22 0x262c37486fb03fe 0xb54098860f0266))) (q (q (w 0x61e23c83ed06f6 0x61e0c3880d0915 0x1be2249c08701d9 0x10c41f484958a2e) (w 0x6c0c343e98dee 0x1bb437a8481025a 0xaa24bc3e908b2 0xf9437d858703fe)) (q (w 0x1bd452d80fd1976 0x524377402b8dda 0x4cc1cb86e90056 0x4c423c8a230c1e) (w 0x11dc4068563023e 0xfa422c84310cf2 0x125a07ec6e50057 0xac57c80fd076a)))) (q (q (q (w 0x61a07ec0170057 0xdb41c74187825a 0x32141c18be51232 0x7fe04081e90772) (w 0xc21c1cc5d0061 0x134411843e58a3e 0x125e0d88c9c88ef 0x24a24cc1a10e65)) (q (w 0x210432a449b869a 0x21640958454893f 0x33041e086e90dee 0x1b1c186830707da) (w 0x114437384590e02 0xde4200445186b2 0x115625586fb07da 0x158c4068add023d))) (q (q (w 0xfb401886f50dda 0xcfc6a044a18862 0x1144219433f8ac2 0x10ce0ee83970942) (w 0x10cc21c84551a81 0x319422c86f30836 0x183c10982c28867 0x1bbc1ce839f0df6)) (q (w 0x114621884628873 0x115608881130d35 0x7741cb8b0f0871 0x106c250843308a2) (w 0xc46a084590de6 0x10c622e843107da 0x1bea10ac54b0429 0x12ac19d44338a26))))))) (q (q (q (q (q (q (w 0x194c21088108873 0x28ec120832488a3 0x117610682071a42 0x191a231c50f0061) (w 0x98c3c3408f811e 0x2bb2131c50f0f72 0x1cd216ec2dd12e6 0x2792250c1e3132e)) (q (w 0x143c3cb44a58422 0x12e628b8030896b 0xc425dc0b70e1d 0x130e41d8792897f) (w 0x132641181ed1815 0xf9225ac4b50f35 0x2140e644cb8ac2 0x1b142648b4c899b))) (q (q (w 0x1c3c0b2816302be 0x158426186f48993 0x12d425f44c38aca 0x12bc26144bf8992) (w 0x12fe25f80170962 0x1b1425f8cc10125 0x5940af8b4d0e1e 0x13243cd84bb02c6)) (q (w 0x12fe148883e8977 0x12ec017830f0de9 0x2b4c28f8c7a8987 0x57c25781650126) (w 0x12ec01784b102c6 0x12d42f784ba895f 0x5940b182cd095e 0xc425d802f02be)))) (q (q (q (w 0x57c25d802f059a 0x57e261816502c6 0x5a0b1c907002d 0xdec16a80930996) (w 0x5960598c1d0d1a 0x1a3a166cd3b0319 0xb3616684af8546 0x28540b48bcd0d21)) (q (w 0x12ac1bd82d510aa 0xb3461c83b10d2a 0xbc33e81f302ca 0x2cc60e80930c12) (w 0x596033837b05aa 0xb540f9c6730061 0x1a42054c0a906f6 0x1a5c26388f30a6a))) (q (q (w 0x2a5c34783970956 0x7a40f688bd060a 0x2a40598c1d02f6 0x2a404280ee8153) (w 0xb5401884af0166 0xf4c054cd3b06f6 0x3e43ff862c859b 0xd7c2f140f982be)) (q (w 0x2a4059840b01ba 0xc140b28394860b 0xe3a0b2c0a9081e 0xc140b2807b0ffa) (w 0x37420785e3059a 0x2cc17d80a90816 0x20941ca40a982be 0x596065837b05aa))))) (q (q (q (q (w 0x158438881ad1aa5 0x5960b280a8859b 0x52182c7eb10a1 0xb54116889b06be) (w 0x3740b2802f06f6 0x32c05980a90816 0x5436e8092802b 0x59417d837b05aa)) (q (w 0x56059840b01ba 0x5403380490609 0x2a401780b30196 0x560b2840b01ba) (w 0x5c04885610069 0xe4c34483b90126 0x13042f2837b05aa 0x2cc20580dd05f6))) (q (q (w 0x2cc0658851118a 0x102c06e80a9005e 0x560b2835f002a 0x205c04283830125) (w 0xdec16a80ef003a 0xf9200ac0150166 0x17942b3837b05aa 0xb54412868881bb)) (q (w 0x37404940ef86f6 0x54071850301de 0xbec065837b05aa 0x1b6460680a90166) (w 0x541af8164802b 0x184c0c58702802b 0x24c15189f88153 0x5c2b1840681bb)))) (q (q (q (w 0xc541e780cb047a 0x1f1200ac015081e 0x78c38140e3890a 0x11941ca40ef8942) (w 0x2cc07a80210052 0xe9c3434021802a 0x1a3c3048691057a 0x21546a081c08053)) (q (w 0x5961bd82d50db2 0x18b400b84ab002a 0x8417d840f07a6 0xcfc01841e382be) (w 0x18b40f18ae711e2 0x5417d837b05aa 0x5c25583d3081e 0x5920f1c15f0042))) (q (q (w 0x5425581e306be 0xe4a0b2c021002e 0xb540b2894f104a 0x103c17d80cb06f6) (w 0x5960af802107a6 0x7ca116ccc70061 0x1b6442a8d4102ca 0x5c25581e306be)) (q (w 0x8400a837b05aa 0x861d1861e802b 0x1cd20b2c2b5044d 0x78e32c872510ae) (w 0xbc001812b01d9 0x8c42a580e283e7 0x2b745b74231849a 0x57c18942b582be)))))) (q (q (q (q (q (w 0xb560af8440857b 0x217a182c15f136d 0x57c48d431382be 0xe3e0af89ea8707) (w 0x11321d8c15f1245 0x57c54243e582be 0x460af80108883 0x2c2a006c15f0019)) (q (w 0x57c575444d82be 0x12860af8adc890b 0x11f2257c15f0f99 0x57c572447d82be) (w 0x12060af84808963 0x127225ac15f1425 0x57c5ba449d82be 0x13060af894e8977))) (q (q (w 0x316a261c15f16b5 0x57c20944c982be 0x132e0af89c28827 0x1a269c15f1719) (w 0x57c0b5400782be 0x13560af8d3c82d7 0x1ff226cc15f0d15 0x57c0b744e382be)) (q (w 0x13ae0af8ba482df 0x2e2a0d5c15f0355 0x57c0dc44ef82be 0x63e0af818e8373) (w 0xc92013c15f004d 0x57c03f432582be 0xf8e0af83e280ff 0x1e220afc15f08b9)))) (q (q (q (w 0x13d4018445d88c6 0x1af425c44638de6 0x209456f44f18f0a 0x18fc06884f1078e) (w 0x13d43c3816b0532 0x844343802f0de6 0x1ad426f814e89e3 0x84401784f1112e)) (q (w 0xbc449846289e3 0x1e1c3c2851709e2 0x1c34170866288c7 0x225c3438b6312f2) (w 0xa740d382a685c3 0x1c3415d86630216 0x8443438aef18e6 0xb8423188970556))) (q (q (w 0xe042a58016853b 0xbc3798b4b09a2 0x1e3c13384f10f1a 0x1bca15dc29d0422) (w 0x198c159810b02c6 0x1c3415d89050256 0xbc27886870f1e 0x11743c34163853a)) (q (w 0xbc37984f5061e 0x1024563416382c6 0xbcc17a89bc853b 0xa8c27e42b38eb2) (w 0x1c1417a82f10c1a 0x19fc06d82ee8577 0x3442177c30f05c3 0x1d52179ca5b002a))))) (q (q (q (q (w 0xd6425584a10a02 0x40431b832f08d6 0x92417680cb002a 0x4061798323016e) (w 0x12740418b5f0bb9 0xbb417983750202 0x2dc438282ef0e76 0xfac39b41018422)) (q (w 0x2dc18782bb0202 0x146420641018e0a 0x1cdc08081c905df 0x2c1c25082f28393) (w 0x15ac3aa873b065f 0x72417082ed0abe 0xb541d58b0e85c3 0x1dca176c2f305da))) (q (q (w 0x1cec176863700ce 0x40438e81c905c2 0xe4c1dc814486eb 0x1cec176832306ea) (w 0x40608081c905c2 0xc8c080841310c1 0x724170873b05e6 0xc12080c7490cfe)) (q (w 0x2dc17741c995ee 0x15a40c687490e0a 0x4043a287490a2e 0x63615d87488203) (w 0x1c1215dc43b05e5 0x143c3a440b7816e 0x2dc080874d0062 0x13dc3a640b7861e)))) (q (q (q (w 0xbcc25788588203 0x1d542ac82b285c3 0x261c08042b3802e 0xbd417887490956) (w 0x2dc375818d02f6 0x1d2205bc2b30eb2 0x2dc3a28705069e 0x33461340b7802e)) (q (w 0x134c29d4101816e 0x3a60748b5e831b 0x1112159c2a30f71 0x10d40ef42ed839e) (w 0x11aa0efc4b705e6 0xa3c31e42ef973e 0x9960bc8264851f 0x1062178c5370831))) (q (q (w 0x23a409242f5859e 0xc2c34a430582f2 0x2794441895086eb 0xfae43e8a768703) (w 0x11da128c17904a1 0xe0c1a144098836 0xe541c6841100f6 0xbcc221809a8687)) (q (w 0x15dc5af88e0871b 0x1a4406886b08827 0x180c3bc445d8e2a 0x19ac16b869088c7) (w 0x1bec08887150456 0x4246a582a685af 0x24c08880630e2a 0x99c019406382f2))))))))) (q (q (q (q (q (q (q (q (w 0x2bc017872f04be 0x4443358715016a 0x97e47084188067 0x169c0e044778ac2) (w 0x1de2019c1790066 0x23c420988731a16 0x1a4405a80af0212 0x103437d449d8066)) (q (w 0x10360bc849d005e 0x18c43982d7002d 0xcc05a80af081a 0x12ac10f81d48067) (w 0x222404889f30ed2 0x158c64f877907b2 0x12dc00586fb002e 0x5a031c30f02f2))) (q (q (w 0x1dc3e840af99f6 0x22c18e80a31a96 0x87c16f80a70126 0x12ac1b78369018a) (w 0x11f43c4876908d6 0x10ec22184a113e6 0x244397841b087e 0x1de401783d91112)) (q (w 0x15942b18c9f0df6 0x140318b2d002e 0x1674019800b0026 0x1a440bc80af096e) (w 0x22e0bc83a480c7 0x24634881290205 0x18c3b482e90831 0x18c2098030814f)))) (q (q (q (w 0x14005801306ce 0x40c34840af82f2 0x23841bf86fa816b 0xd9c05a841901b6) (w 0x24c002800b0026 0x1ecc39782af069a 0x5e4348871500c6 0x2c6423e8b14816b)) (q (w 0x5ec0d4852709ca 0x2c00980c51076 0x2d4081c1c10956 0x18c3d9834d0126) (w 0x2bc3bc87bf0e2a 0x5e405c8033014e 0x7066748690816b 0x89c17c80910c8d))) (q (q (w 0x6d40e081e703da 0x8bc06d815d02c2 0x24c34880b50df6 0x2c031872f069a) (w 0x2bc3bc87b30e2a 0x36c035409182f2 0x1a4406d882502f2 0xbc37d877900c6)) (q (w 0x5840da849b02f2 0x2bc048802f045e 0x8a403187150f66 0x1112035c1790016) (w 0xe2c58c409182f2 0x1eca057c1a902f6 0x24c38a8063069a 0x3cc3bc409382f2))))) (q (q (q (q (w 0x49a05ac69107b2 0x17a458c412782f2 0x2d4033815d82f2 0x1a4406d80630016) (w 0x57205ac3d90ef2 0xc20aec22b01b6 0x21cc3d981791032 0x2ce05980b900c6)) (q (w 0x5c38a822b0169 0x2ce04980b30df6 0x11ac1ac84b10b0d 0x116c34c854908fa) (w 0x99c0b3803111c2 0x1cbc15782490f66 0x31b40bc87150f7e 0xc638a822b0956))) (q (q (w 0x32c018823b0c8d 0x1cbc00b80630026 0xc638a80330166 0x191c05ac26f0a99) (w 0x1cbc01880bb017e 0x1ac3488715002e 0x5a018c0330166 0x191c068871518da)) (q (w 0x2cc03580bb017e 0x300a05cc6910066 0x1ef45b18d350236 0x191c05c826704ea) (w 0xcc05d80c3017e 0x24c018806b0166 0x10441c58b0280d7 0x11ac1ac84a107c6)))) (q (q (q (w 0x2edc5b1847d036a 0x191c07882750f7a 0x2cc0058013000a 0x24c01882490066) (w 0xc4095826700d6 0x5c03580cb18da 0x2cb422e40318e2a 0x97c1c6846280d7)) (q (w 0x2cb403586470956 0xc603186910062 0x106447086a106fd 0x24c3488063165a) (w 0xbc39787bf055e 0x5e438a80310df6 0x24c01886fb0206 0x5e401980b300c6))) (q (q (w 0xce2bb84188063 0x772031c031014d 0x2aa4535406b86fa 0x5e41f340938ef2) (w 0x2ce0bc8122814f 0x75a05cc0e10829 0x5e40ec40bb82f2 0x30e0bc81a0817f)) (q (w 0x492078c1790945 0x5e4160410382f2 0x48e0bc824e8237 0x276a092c17904a9) (w 0x5e441c41a182f2 0x7560bc8a728383 0x170a0ebc1791281 0x2dc00041d9816e)))))) (q (q (q (q (q (w 0x87e05b85e68003 0x216a114c17914e1 0x5e4129422f82f2 0x93e0bc83488477) (w 0x14a2129c179126d 0x2dc2374255816e 0xb5e0bc88068583 0xd4a16fc0b70b7d)) (q (w 0x5e425442e982f2 0xd260bc850085f3 0x27c21a9c179076d 0x2dc00c4369816e) (w 0xcb60bc832c8033 0x10721bec17907bd 0x5e41d143a5816e 0x6560bc81948747))) (q (q (w 0xd21dbc17908c1 0x2dc1a2403582f2 0x2260bc8088816f 0x22aa0a4c1790291) (w 0x5e4038434582f2 0x960bc802480e3 0x10021efc1790845 0x5e41e043e382f2)) (q (w 0x8b60bc822c8783 0x1262163c179058d 0x5e418843e782f2 0x3760bc80dc8623) (w 0x8204ac1790129 0x5e425c402182f2 0x7260bc81c88803 0x18320bcc17905d9)))) (q (q (q (w 0x18c2fc42ed99aa 0xf6017803c881b 0x7ca209c02f1621 0x8dc26c41f38016) (w 0x10762b58124846f 0x2f0a211c5650699 0x2f1c1184445805e 0x112e442844a8463)) (q (w 0x19620a7c02f029d 0xe1c32c42cb8596 0x1c62230c70308bb 0x158c2ac823d142a) (w 0x11be151841888c7 0x20ec42385350721 0x11ba24cc17b0106 0x12ac24c871308c6))) (q (q (w 0x11ba231c35f002e 0x1cb2237c35f0932 0x11bc3dc802f150e 0xd7c25584990c1a) (w 0x1834360802108c6 0x861af84ab0932 0xbcc07c83e10969 0x8f207cc00f0646)) (q (w 0x5c07c80210ac6 0x3e662e848a8043 0x1704231c0830c1a 0xd7c00183f70ac6) (w 0x317420c446f802e 0x72224dc60d0933 0x211c2358b790216 0xd2c15681ed00fa))))) (q (q (q (q (w 0x2ffc62e89c70c1a 0xf4c03f841917be 0x3c0e983910982 0x11bc11e8b0d005e) (w 0x84231835f0042 0xa6c02c804c8393 0x541e982bd0982 0x2c34007800300fe)) (q (w 0x7dc306404d86be 0xe4434688e90106 0x215c3c2405986be 0x199c02c8397076a) (w 0x158430e87b1009a 0x5c237823d0392 0x19ea010c0210d82 0x136017867d05b2))) (q (q (w 0x42419682d90c21 0x16601787c9009a 0x16438182cb0c25 0x3bc01087c9009a) (w 0x14cc3d8404d805e 0x106467d85610c3a 0x22f447084470622 0x8400b804d0c1a)) (q (w 0x136022804b005e 0xf7c20c85610111 0x8400b88bd11c2 0x166022804b0212) (w 0x8f44d5802319f5 0x1141af85630ac2 0x183401080170122 0x13b2026c04d00b2)))) (q (q (q (w 0x26ac395403d807a 0x1cd401e8561112a 0xd7c026872f0e06 0x1140178021002e) (w 0x1a5415d868c807b 0x15642b082250316 0x1a4433d80a50a2a 0x8f2026c6090cfa)) (q (w 0x2f5c2b182cd0576 0x118428a8017014a 0xc243374059805e 0x118405285590e32) (w 0x16600b802f00b2 0x145402c83550151 0x18343e4804d076e 0x5c033807b0106))) (q (q (w 0x13601780ef0042 0x16639a8abb0e59 0x187434688e90659 0x158c2b0823d1356) (w 0xbc3e48059014a 0x6c4113884680b3 0x22f40bd8a391466 0xbc0b24089805e)) (q (w 0x269c1428244814b 0x2a431781208153 0x211c0b78a450622 0x59647081b1014a) (w 0x1444bd847b1939 0x1f3c04485c102ca 0xbc1af800315ce 0xeda044c0170956))))))) (q (q (q (q (q (q (w 0x22430687c900b2 0xbc010801706be 0x8f202cc03d009a 0xd7c4d580898116) (w 0x596026802111e2 0x5be1af80030b81 0xf4c235824306ed 0x1f3c1c884e30317)) (q (w 0x841af816502de 0x164007803d009a 0xd7c0c5816e82cb 0x3c20c5c00f057a) (w 0xb40bd884703da 0x73c3ef87cf0316 0xf4026805902ca 0x84017835f01de))) (q (q (w 0xf4c23f8376807b 0x2e7c0bd816f053a 0x2b9c3e7807f002a 0xd7c00780030106) (w 0xd0a026c03d0042 0x3c03f83070632 0x5414d405986be 0x10620b2c00300b2)) (q (w 0x1f4c0b2818b91ce 0x8f42b1809082cb 0x726010804d002e 0xc4c255838d0289) (w 0x216402c807b07c2 0x5940e489ab05e6 0xd7c007803d009a 0x1062010c021005e)))) (q (q (q (w 0x56c0c2403d8c5e 0xc0258b02809b 0x84041835f1356 0x271c156834a80b3) (w 0x25203dcbdf17fe 0x99c1f3807b125e 0xfbc1f883f5048e 0x3bc15f846d095e)) (q (w 0xf4c264807f08d6 0x130410685350806 0x2c11983910f9e 0x16458181b1002e) (w 0xd7c4d58021001e 0x97c0f680830006 0x844d580171a82 0x11aa03dc08306be))) (q (q (w 0x3c265831307a6 0xd7c04183910f9e 0x2f945a5825e812b 0x6c404a807b108e) (w 0x16400b8d411606 0xd7c4d58ae70006 0x1ba202cc0210106 0x1a1a03dc6fb0232)) (q (w 0x109434340958166 0x19f434b864f124a 0x25653580948233 0x195438088570de5) (w 0x59645c841882b7 0x2be40c2c0db06d5 0x50a0e4c56304b6 0x5a408c81c90d82))))) (q (q (q (q (w 0x1064025808303d6 0x16408f856301de 0x4660108113002e 0x2520a1c1c91171) (w 0x57c20d84b1022a 0x170457383150232 0x10640a183ab0006 0x5a4007856300fa)) (q (w 0x42400b804b03d6 0xe440108059023e 0x50c0e9835f0106 0x5c2b1835f0832) (w 0x5a40108059023e 0x12e025808303d6 0x25620c80b31171 0x2ce45c80db15f1))) (q (q (w 0x47c2b180950832 0x5c03e804b0422 0x12e02c80210212 0x2c47d892913fd) (w 0xd7c041807d8722 0x135a04ac04b00b2 0x65453580930a1e 0x58c04a8135022a)) (q (w 0xe441cb8ae7062a 0x20c1af80170ac6 0x24e0108059023e 0x132c09c899b08d5) (w 0x2b9c18a87cf0126 0xd7c02580170ac6 0x16408f800f0106 0x2f945a540938042)))) (q (q (q (w 0x84442384970233 0xd7c57380210126 0x46608c88468127 0x36c11583af0d29) (w 0x101c43a82e701c6 0x258408f856307fe 0x1fc1e783e101c7 0x46429a837300ca)) (q (w 0x12ac0108ae7062a 0x17041c884c1002e 0x74c00187cf00b2 0x20c1af804b0d82) (w 0x81c24b4065801e 0x714028406580ca 0x25ec04e41358362 0x146041813500a2))) (q (q (w 0x2b204ec4af1811 0x76c2638a3909ce 0x17041c8813500a2 0xd7c25580590006) (w 0x19404980830096 0x4540ba81ae80a3 0x41a056c11f0252 0x3d40a080c7013e)) (q (w 0x3bc0f1811b04ce 0x2e8c271809d015a 0x5c1c88397062a 0x2b9c0108be50126) (w 0x2c423838f02e6 0x79c00180590b82 0x20c1af804b00a2 0x8ac12d409f801e)))))) (q (q (q (q (q (w 0x112c06d8419083a 0x2744c0807b0b06 0x254265831308d6 0x211c0b48be5013e) (w 0x158c049806500a2 0x16408f804b002e 0x20c57387cf0722 0x841af800b001e)) (q (w 0xf4c045811e8097 0x23c4010847508d6 0x146025835f03a6 0xd7c02883130721) (w 0xd7c03e4051801e 0x1966a0841880b3 0x3174032407b802e 0x35040ef811e80fb))) (q (q (w 0x1262049c563101e 0x24c025860d1356 0x5c1af87cf072a 0x38a04ac00f0042) (w 0x1641ed816f013a 0xe4400583cf012a 0x5c1af8395062a 0x146028800f0042)) (q (w 0x1c4c3478ccb0cd1 0x106415187b90df2 0x24c025805100fe 0x5c1af87cf072a) (w 0x1062028c00f0042 0x841af83950126 0x12c02886c111e2 0x5c1af87cf001e)))) (q (q (q (w 0x166025849a80a3 0x12ac0c0833f0931 0x1834010800307a6 0x1f203fc0170096) (w 0x5c03f846b05c2 0x1834010835f001e 0x3cc347407d8096 0x12c04582a30df2)) (q (w 0x1f408f805100ce 0xe8c34740518042 0x84634805880fb 0x1834211868e80b3) (w 0x19ec01086790096 0xa8c090407f8d26 0x12c30186f90dce 0x47c2b1807f0212))) (q (q (w 0x1141af80591356 0x8602880170042 0x2892022c0cb024d 0x162c2c3842916ba) (w 0x57c1c040518a8a 0x7b4061405989be 0x24e4c7841880ff 0x19aa04ac9bf0e59)) (q (w 0x85c3a7409d8442 0x2b60b480be813f 0x27e2878519013d 0x5a061c51f0781) (w 0x1d5a063c5e50782 0x159c2ad8843040a 0x38e2f282fb0602 0x1360da804d1631))))) (q (q (q (q (w 0x31a07ac3cd0bc9 0x25fc1a440c78a3a 0x4262b280d50956 0x4d663683fb0831) (w 0x9d41a483230aca 0x12ac0178109023e 0x21545af814a8283 0x223416388c10096)) (q (w 0xca40a080cb01a2 0xbc084811f0956 0xb0c2508a3a8097 0x5062ac82d68213) (w 0x50e26f84b31695 0x82c16184a11a41 0x82c120810882df 0xefc2ea416f82de))) (q (q (w 0x5d6115896c82e7 0x48a0c0c2af0341 0xbac0f2826702d2 0x241c15482ab034e) (w 0x2db430641238456 0x6860fa82d2832b 0x5a0bfc17f0f01 0x55c31f41a7858e)) (q (w 0x1c640e0871a82af 0x716145853a8383 0x18320e4c31f0579 0x66c26a41db9632) (w 0x11aa0cdc1e903d6 0xe420f1c3d90222 0x24c30641e589c6 0x7de1a087c483d7)))) (q (q (q (w 0x1832102cd330831 0x299c306420d8102 0x162c0bb8ad48443 0x5de0738ab30522) (w 0x862113c2130c19 0x19a2119c27f005a 0x8ac347896f0256 0x1ee401786f90e26)) (q (w 0x101419981dc8483 0x90e23882c1074a 0x2c62120c241002d 0x9160018ba7091a) (w 0x17fc01083f90831 0x15945b783d312a2 0x162123c6f9002e 0xa2e2bb82cf025e))) (q (q (w 0x8441c583850795 0xbcc23e88e103c6 0x104420c828b0632 0x25bc334824707b2) (w 0x1ee42b2874b0d1e 0x1be400b87130456 0x10bc3db8245005e 0x124412084d70c8a)) (q (w 0x319c08c42478836 0x121c3d9821112c2 0x91c3a58b6f082e 0xc07680210ece) (w 0x466120800b005e 0x1ea426f84390949 0x91c24382650f66 0x464132c7770ece)))))))) (q (q (q (q (q (q (w 0x12c58d41198042 0x84400b884700ea 0x1be467f8003005e 0x1d9c12382410c8a) (w 0x1d601787b70042 0x319c20141198232 0x121c3d9821108d2 0xbc3a584a10956)) (q (w 0x1d9c0058003048e 0xe03a81190042 0xc03a802104c9 0x2e13382508007) (w 0x1d606a88e1029e 0x84421680d303cd 0x1a3c033883281a7 0x1be4120864503ce))) (q (q (w 0x2c1754119805e 0xc08c81b5037a 0x19143bb80d5075a 0x1be4389822b0482) (w 0x20d430f400b805e 0x1ecc005820f01ab 0x8ac045807501a6 0xeb412382650e26)) (q (w 0x1be412086450eee 0x2e00b84ab005e 0x84410780d50f65 0x19a4097861e80eb) (w 0x77420f83a70117 0x35612387b90f66 0xf4c02683890821 0x14ec2c084c1048a)))) (q (q (q (w 0x53c1e280470a72 0x844255802f142a 0x107c04541198d9a 0x35408c87670592) (w 0xc123874b0f72 0x71c29e40038016 0x1d43d482f90f66 0x2e12380030f6e)) (q (w 0x1ea400584d106e1 0x90432287b704ea 0x91c001802f0df2 0x1edc12380170096) (w 0x1be412086450006 0x12c00b4003805e 0x1d606881268017 0xbcc21a84ab0355))) (q (q (w 0x1262045c003005e 0x1834017808b0b1a 0xeb420c408b8006 0x3172045c08b005e) (w 0x183404588f1054a 0xc30680930006 0x22e01786f9061e 0x1eda049c0d103a9)) (q (w 0xbc37c808b11f2 0x2f206ac2410c8a 0x1834359807305be 0x1edc21782750006) (w 0xbc37c80d10116 0x154408682410c8a 0x49c3dc80d50aa6 0x34404587b70126))))) (q (q (q (q (w 0x191401786f90d1e 0x3202001c7130482 0x11cc3dc40738a96 0x1edc21782090006) (w 0xe12086450116 0x3482049c2070c19 0x230420c40bd9992 0x1ae035812681ab)) (q (w 0xd4a08cc3390c19 0x22c3c3414f855e 0x5b40ec85d68117 0xee16d803a82db) (w 0x47c06d806b04b9 0x7ec411406b8456 0x31606285268357 0x1eda0dec1690249))) (q (q (w 0x1bda0eac7af0a2e 0x17520eec6fb0a22 0x143c3dc42078336 0x1a941ba420f8f7e) (w 0x8ee18a823a8483 0x2ea123cca30a79 0x81a05dc0bf050e 0x69205fc17b02e6)) (q (w 0xdfc07b806708a6 0x21c56a40f782f6 0x39c5cf8444810f 0x81e13f8ca8834b) (w 0x6963b681a51ac9 0xa2212ec14b10a9 0x2c62132cbf50772 0x5ca13ac651118a)))) (q (q (q (w 0x6a413241738196 0x141a143c2fd05ee 0xa262a582af051a 0xa2e179840915f5) (w 0xb9a118c4d10461 0x8f2146c41b05e6 0xa6e20d842105e6 0x9420c1c183178d)) (q (w 0x1062128c219052e 0x21c05f429d95f2 0x11c4149408782f6 0x27bc1aa40bf8732) (w 0x33c0ec8ca904ee 0x3bc4a640cf855e 0x8f20ecc71b0cae 0x6963b68421034a))) (q (q (w 0x7f2152c0c50c19 0x1bba154c655196a 0x210432c42ab8866 0x76438642ad88f2) (w 0x3dc5b541d98e32 0xaee2ac866f0216 0x1064408892f1061 0x11b40ec80ef0576)) (q (w 0x1c640a0870c83b3 0xe7442b87c48283 0x336c64f878d0cde 0x15dc0a081210ab2) (w 0x1144035412183b2 0x20c2035c6e50ca6 0x3bc1f1881102aa 0x7aa090c12108da)))))) (q (q (q (q (q (w 0x136c2708bc71076 0x80c3ad41558956 0x76638387570e82 0x10620e0c3fb0381) (w 0x8f45e381c100d6 0x1ae25584db02aa 0x33040aac1a90c19 0x2f1c64f87c5063e)) (q (w 0x50420c84ab0ab2 0x1ac2bb83e30aee 0x11b409081d908fa 0x486012871880d7) (w 0x48407782bb0831 0x84c03c821c8283 0x14e0298a010352 0x1dc5eb81ed0389))) (q (q (w 0x17f4029860d1292 0xe7c4448ae10fba 0x824149841b072e 0x1f141578cdb178e) (w 0x2e7a029c4ab0ab2 0xc5c05141c1881e 0x10c1a88129006e 0x119a01bc0550092)) (q (w 0x78c44483610252 0xda43f340438bfa 0x9541cd81290c96 0x3411a89ef0b8e) (w 0x119415e84d300b6 0x5fc021803707a6 0x1f740f681f103de 0x252403b86d317ae)))) (q (q (q (w 0x14c23880f70c1a 0x1afc3c687c5055e 0x15645e38cdb0f42 0x3609084ab1402) (w 0xde45e804f1631 0x1ac0a0800d0831 0x340128756801b 0x138419d8aca801b)) (q (w 0xf8c255800d09b6 0x252403b8968801b 0x18343b687bd0087 0x3425580c5004a) (w 0x10dc1bf400d87c6 0x39c11e4049855e 0x9fc21085d50c8a 0x1464126823904ce))) (q (q (w 0x12ac41d84d10b3a 0x69411c404f8a96 0x1344418854b009e 0x1674255883b02f6) (w 0x13e4c7860d1022 0x1b9413888371061 0x204432983fb009e 0x223c178400d801a)) (q (w 0x8f2006c00d009f 0x17f40748053849e 0xf8c01084ab0322 0x2154074814a80b7) (w 0xa2a035c1910042 0x1564179843104e2 0x34012805a81d3 0x15e02b871a80b7))))) (q (q (q (q (w 0xa34151883b09a2 0x12ac2ce87190e26 0x11ac00a82ee8243 0x124337811108fa) (w 0x5ec057831b0f8a 0x1edc2fe82a30352 0xa1c09081910042 0xfac68640158956)) (q (w 0x17dc25640af82f6 0xc2c11c833704aa 0x152c49784210b3a 0x183415187b9055e) (w 0x84133827d015e 0xa1c035823d0322 0x8c441d41418956 0xacc255828700d6))) (q (q (w 0x5409081410302 0x1e9413381808283 0x5043ca82a3015e 0xa1c09081910042) (w 0xfca090c0150956 0x2bc268878f04ce 0x5409088f71076 0x6442ce8021050e)) (q (w 0x31447840158956 0x9e200ac4ab002a 0x52c5af80cb01c2 0x1d5c01088550652) (w 0x7fc31240e18dfe 0x4860f681b703f2 0x4842e280b70401 0x36c35f87a10a46)))) (q (q (q (w 0x3c437f826904da 0x36c63687c5055e 0x146c15180e1047a 0x12ac38c87b70dfe) (w 0x386006805b002a 0x48609f82150e35 0x16c00a859d051a 0x1be20a0c0e1001a)) (q (w 0xae414441a583fa 0x8f443c82710e02 0x16c00a814101d2 0x6de255800d01c2) (w 0x6dc0c081fd0e01 0x3840a080e9047a 0x3402d80150956 0x1edc28787bc81c3))) (q (w 0x143c01885f881d3 0x3a413881a50063 0x96c478823d0bc2 0x540708af90136) (w 0x3401084ab00b6 0x2b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(1,12952879201),(3,810744151738220686),(5,69822587314153747875553305),(6,74961924220788641759125535),(8,98967590600851),(10,74961924220780940009938975),(11,114),(12,15089792463056408952863),(13,1121523315909451977),(14,136903090692231),(15,1121528813870252205),(16,1695883),(17,1035890043547820079),(18,991342),(19,69823804979453883109982376),(20,1080987065535758366),(21,1013409982253522998),(22,127005874454574),(23,1581239),(24,8855369476378746282091),(25,16107815030),(26,7919771695),(27,8523310093395228409998),(29,2332739577933814432211241909231662),(30,16644882542),(31,1035913683047768086),(32,1013428126544494616),(33,5030468421111229625513510896525343),(34,10133692430),(35,1941675),(36,571983612963016467777990156317),(37,571986635277547517442154487833),(38,69519950030907960386994310),(39,136353267843136),(40,5050916747929406078523568951845038),(41,14362239086),(42,990907380299702411),(43,4464643553822639849530),(44,616566985868155845438965407888),(45,74961924220780940010307615),(46,75264524642109967967109296),(48,69520835371002770173059103),(49,16107331696),(50,126456051949678),(53,8523413693780991688887),(55,991351),(56,563016481593237611),(57,37783396506510983879655480),(58,30238650343438),(61,15436529774),(62,7919231006),(63,11878801464),(66,113811735830663),(67,8523323604194110390416),(68,1753198),(69,136904231624810),(71,131951596789784),(72,16107552886),(73,132503030833198),(74,105557411618859),(77,9150666051479267893455),(78,131951865225244),(79,123708145262699),(82,8855261411430918094992),(83,66524816048183),(84,9187523502031762809013),(86,752161614064861198),(87,69822624248208382640603270),(88,9187564043224099520687),(89,1080963973576843287),(90,4243043903368260214809),(91,14351832620417824243729),(92,972895731106128019),(93,8854932587076877860878),(94,75264524642104463696863291),(95,68725986943053),(97,7718363183),(98,9150666051479267631279),(99,8486159875327285583951),(100,1121520016703488157),(103,170157800128919258548225752427385980076042),(105,75264524642109966758977711),(106,13825392670),(110,783705507449004047),(113,569520427749565089913957826679),(114,7932964726946336424000),(119,12886179901),(120,4362567728),(121,47832447049742),(122,1035908187906162807),(123,337600155664690681400873430627855022645279),(124,126457729695791),(125,1116998272918429726),(126,123707273224246),(128,15089589791725851959306),(129,2080587790),(132,75264635367613154605940912),(138,117659959230487),(139,75264118786715991558070319),(140,72542633510308663723606075),(141,4362567736),(143,14362787926),(144,614076294640049961814444408890),(145,477898054357111743575000277018),(146,531454995955236886),(147,2080555022),(154,7600590046350042128406),(159,1116998272918437945),(161,1121528813870055600),(164,65289926854581615319048209),(165,873790146729820294),(166,1121515066753458342),(167,69822624243672893014679611),(168,124804368777350),(169,391848903789715470),(170,1040455772025577518),(171,118207701319704),(172,873797843311214726),(173,1008906382558756918),(174,3549773297322494098456732171165727),(175,9187564043225642967215),(177,123158255755360),(178,16107094046),(179,9150666030035837517881),(181,9187347845152077373612),(182,252553672137058329290067755014),(183,9187564043225575891120),(185,1040432131384664087),(186,36574359992890324420911129),(187,75264487681061776004423826),(188,16107094063),(191,1040455773166428295),(193,1117024664487059575),(194,35667554821614120716255263),(195,9150598484287764537398),(197,15436791918),(198,8892393609601316421777),(199,9187564043225978699970),(200,1040455772629557383),(201,126456051982394),(202,1040432681274703918),(203,126455515504777),(205,833264898855452814),(206,1080969473349263390),(207,13893132430),(208,4169459613797343305775),(209,128102769434758),(211,901175),(212,1040455772025577647),(213,1012672735236718578388376649762),(215,517962341498273814),(217,8892398123648451731622),(218,11544125578),(220,616566985831266856493194477762),(221,9187564043226247192749),(222,752166012648308758),(223,123708011003932),(224,968389931717550246),(225,1008919572671488015),(227,114907086069848),(228,8523364152535621886146),(229,4169459609948985540622),(230,1035928528602734689),(233,1085491219147604110),(234,136354877866095),(235,8892393607397393309752),(237,91268995694638),(238,1080990366620835894),(239,75264155635160452699799694),(241,990910129078771859),(242,7822351843439410290830),(249,106113409409163),(251,136347495874673),(253,123616834470152191827386402),(258,136354877784094),(259,563016478237351961),(261,136905372786883),(262,113809185431598),(263,16107143279),(267,132506252238926),(268,1116998272919207993),(269,1040455771018895529),(271,1837523629186318408),(272,1085460978416574510),(274,117655731068958),(275,132503030603822),(276,43432789884945),(278,1035908187906162806),(279,75264524642039040540418108),(281,614088082035865699156912095257),(283,75264118786712700137881800),(285,69823804556040742889775126),(286,1753174),(287,136904768463029),(288,9150666037726714454046),(289,1010196855342615276170141949974),(290,118761685639303),(291,8892375592999152263227),(295,7718420567),(296,5030594712758447327219671825268767),(297,544983387358937113),(299,1080917242319331386),(301,16107036730),(302,571996610391686217032166097030),(303,16108011638),(304,14497112150),(305,8264650312808841838641),(306,132505044279470),(314,35561068141011688455049737334052610070),(317,8855486620552029077654),(320,66497856869814173953056908),(321,100617461899411),(323,1085494517682430135),(324,72845455040332552542363707),(325,69823804979453879015882808),(326,9150625515233054761018),(327,136901480013993),(331,1013393482733314071),(333,1040445321497026649),(334,131953610113078),(337,11677851755),(338,9150666051479267631150),(339,32989308600346),(340,5030488239032264251515378279374876),(341,1080977172481302582),(342,68010231678929787485937686),(346,616559127075475015164742533266),(347,136903627563161),(348,114907086069847),(350,116561924391106),(352,15053106169082507141192),(353,1121528813870227632),(354,616566985867709923647262564411),(355,7718420535),(359,15436726383),(360,7600851288121161212048),(362,977399330331181209),(366,9187564043226314358990),(367,14351832620417824284678),(369,63229301415995),(370,105560700477504),(372,63229099958319),(374,95662813470742),(376,113262583529536),(377,127008090284239),(378,15436726390),(383,360331405596942367),(385,8597218666330316988586),(386,1035913683047538702),(391,974903),(398,75264487699076176057335889),(400,990905181410615443),(402,9187564043223227007144),(403,8486475169637500330190),(404,1040455773166362759),(405,8523413693231168536710),(407,9187564043225576104130),(410,1044962121035858055),(412,72542633384203475841671215),(414,1035946125621125267),(418,43432789852177),(419,62126769537071),(422,64878367170607),(423,63229100089403),(425,8523269560994420498492),(426,35738154827823),(427,1486246156249423882),(429,72846303964405995347959950),(435,873796744135131270),(436,15052993577442018426905),(444,9187564043226314096814),(446,68727396507755),(449,1013429227600052418),(451,32437673631758),(454,8855477611153751400601),(455,69822624230189585816412306),(465,7919722543),(468,5050916748232006472816148891484312),(472,1085491219483205826),(473,132506722214096),(480,7718420583),(481,968375087236817043),(483,1121528813869990059),(484,355816808235876369),(485,72845455409661261185933454),(486,974951),(488,616564265785070719723181228206),(490,972895731307700371),(494,8486475169637500305608),(497,16644489326),(498,1013429226861772953),(500,126456051949622),(502,119309226336310),(506,136904768725208),(509,13825335354),(510,4243142982560129671193),(512,7919722599),(514,531473140380385302),(518,131950657454192),(521,869298643206905910),(524,966766),(526,391843407506751510),(527,68725987016733),(536,119309226369078),(544,1121528813870358736),(547,15436611648),(548,8855365002466603425834),(550,9187564032779678744770),(554,819741454247182390),(556,1013429225384730678),(557,37783212007540648862769202),(558,7084252321034669383694),(559,64986515114354246910296094),(571,131956831314023),(574,121509458231453),(575,9187559539076260069576),(576,8302007725051442905245),(577,1116998272918863936),(578,1121528813870358744),(579,62128917250127),(580,436881601528569878),(581,13892501614),(583,8523368653384993406999),(585,62266395009626398927216774),(586,100063008055350),(588,15436005423),(589,15436464246),(591,6715317436811363737622),(592,1121515618656944322),(594,9187564043225106227375),(597,227),(600,1121515617918664857),(605,1013426478418247825),(606,14497276099),(607,1121523864993980569),(608,1085484072456282306),(609,8892375602350840627376),(613,123709890822338),(614,8486434619646318420065),(617,1085484072456175761),(622,1121523315305357481),(629,98967590600871),(631,8892344074404938547394),(642,4353724365611158724633),(663,25840603807758),(665,563012080190840849),(667,113262583472192),(683,16443408564),(698,4612194984014522097711),(699,16107815023),(731,105561036013615),(738,14315123789751604543522),(743,62128917282895),(744,83570333179928),(752,1040455772629491847),(753,80273610948638),(754,1035908187906162790),(764,1080944184179867760),(765,702641815480746012),(774,1425454),(778,508960089509019662),(779,66498668621138906093764750),(791,16644882551),(808,64685206127272410331078795),(809,123159127646304),(825,15435948062),(836,7158124910807975280774),(844,1121523315976560841),(845,819735405792378934),(846,80273610948666),(852,927821796849270862),(856,32437673607190),(872,136904701403248),(873,355820107844632593),(875,100067437764751),(881,8855301932278463569979),(882,113261912383542),(996,1080969473349263407),(1001,131956831797359),(1005,12282355847),(1006,1116971880411979792),(1013,35736208457742),(1030,16644489335),(1032,136353267253359),(1033,131956832059503),(1036,131956831281259),(1039,119310837670039),(1041,68723839295536),(1048,13825441903),(1053,1044962122311065775),(1055,1121523864993988761),(1056,32437673631766),(1059,96768768655499),(1060,1085491219280551951),(1062,86322065752122),(1064,864771402066083904),(1066,1040455773166624934),(1067,68725986951197),(1072,1085491219147604166),(1077,563014832191529019),(1080,563016478237351991),(1092,118761685704851),(1094,14430003350),(1095,136352327721024),(1096,1116998272918937664),(1098,117660630048832),(1102,1121524408642306150),(1111,1035945575462789254),(1116,16107036702),(1118,1040432130981970062),(1119,1035945575999725773),(1120,13825335326),(1123,927847083804196911),(1124,15503745190),(1136,16108011631),(1139,15436791927),(1144,16107552879),(1146,123152752181295),(1147,123156980162656),(1150,118209782341767),(1153,391843957598208031),(1185,9187564042676491460815),(1188,136351119769643),(1192,136904768684244),(1200,1121528813870317779),(1201,8486326528305781686415),(1218,132505044328590),(1219,1121528813870399654),(1221,1085491220020134095),(1222,1085481871218172070),(1223,13825335343),(1225,83568722632727),(1235,1121523862846480534),(1251,126454307086364),(1253,4611978784842115702810),(1255,127558852468911),(1260,1121520016703504534),(1262,1121523315976626377),(1266,1121528813870252208),(1280,1085494518957400233),(1285,8301818543626697916550),(1288,1121530462130856089),(1297,1121520017039089872),(1301,130307229155533),(1305,1121523315976364201),(1331,1085463728873414795),(1338,4612194984016132972623),(1339,101167352152230),(1341,132506722107596),(1355,114363102224523),(1372,127008761258150),(1375,1040450275608019079),(1386,100616455241874),(1387,1121523315238314134),(1388,113259361722383),(1389,75264524556531677361733805),(1391,1085463729074946190),(1392,1040450275608289415),(1398,136905372664009),(1402,9187518998982964994201),(1404,131953610055734),(1405,1044962122311327951),(1410,132506722107595),(1420,96218408665226),(1429,113260167282715),(1430,131951865233435),(1432,927847080649941007),(1455,1040449725315334291),(1457,869295894897729693),(1471,123709890822174),(1475,132506655137993),(1484,563012083009781840),(1495,8117513263266808783002),(1496,136905372336297),(1504,8855364996965891448886),(1507,16644751479),(1509,927841582420713487),(1515,4058576456583313965070),(1519,15435948090),(1522,128106460790951),(1523,15436054639),(1533,16443400372),(1535,126456723005504),(1542,15503769766),(1544,4612231017210728374301),(1550,932341339932188702),(1551,132506722107533),(1575,136904768422068),(1582,15435948079),(1583,481917598943272974),(1588,15436529783),(1590,517946396499173398),(1597,1035926881885814886),(1619,9187564032778806075537),(1620,68723839295544),(1623,1085497267669303441),(1632,563012080190840879),(1633,4612194978515957276719),(1641,1085495068646301872),(1642,43433863667734),(1645,136353267245134),(1646,121503618965583),(1652,78620920307743),(1655,9187527987483609186358),(1657,126457662529583),(1661,1080990362393010288),(1665,113259899117592),(1666,824254950418817166),(1667,126457662595150),(1675,391845606865494045),(1680,1121528813870317752),(1692,8596745750431660777551),(1696,126456051982451),(1698,136349911810095),(1701,131948911910955),(1705,126451824091242),(1714,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cb4016851b0049 0x2d7c072821881c3 0x223c39980210516 0x4a405b861281cb) (w 0x9cc06d82b10b8a 0x1c9c68b865904d6 0x8ac22d40e98d3e 0x33a41c841418a96)) (q (w 0x8620c0c3590756 0x240c374873301d2 0x39411e87350282 0x16c15185e110a2) (w 0x12ac07086e90456 0x1ccc381800d0042 0x3600b80150e5a 0xbc200ac0db0911))) (q (q (w 0x4c46a2405b9122 0x18344a486d30fba 0x336c3e282af01ee 0x1832070c5590e32) (w 0x3843de80c50086 0x10e255855919b6 0x98420a83d30761 0xfdc21e80e7094e)) (q (w 0x34021841881c3 0x104119811a8087 0xcac26582af01c2 0x1f6c4648ab91062) (w 0xfec4c7860d02f6 0x3402185771022 0x10600b804f0956 0x9d2021c1310cd1)))) (q (q (q (w 0x2bc08282a102e6 0x28040c8802102f6 0x132c4c584ab00d6 0x341da8287170e) (w 0x282c0e9404f8082 0x84186835908ae 0x1ac5e3848a81c3 0x39e02084ab050e)) (q (w 0x1c4c3db82070f71 0xf94073851b0ba2 0x644027860d01c2 0x132c4c584ab00d6) (w 0x1040068287170e 0x1cb4174802c809f 0xa1c035823d009e 0x242027c0410956))) (q (q (w 0x12ac0278183018a 0x1b92020c0170082 0xf8a027c811014e 0x104077804f0082) (w 0x86414b8134809f 0x34027802b025a 0x16c00b8041101a 0x2be4127404f8082)) (q (w 0x2034090871880b7 0x2e1c265898b0836 0x34027837b042e 0x345c15440918082) (w 0x2034128843d047a 0x262c22c80910456 0xdec10b8b870996 0x29e020800d009e))))) (q (q (q (q (w 0x8ac053812d04a1 0x132c4c584590122 0xdec0068217170e 0x246020880d009e) (w 0x104053c80d0539 0x1c438d40c58122 0x24438c87130e2a 0x59c13881f680e3)) (q (w 0x31406d807118da 0x2034048809b047a 0x5c02780410956 0x86411d81ae80e3) (w 0x12ac4c5812d0836 0x143c241409181b6 0x210432c80910e5e 0x39411e80db055a))) (q (q (w 0xd3430685e110a2 0x13c010800d0956 0x1ba439687330e06 0x5c02080711122) (w 0x1c645ef8024801b 0x1bdc20086f88083 0xf6006803c809f 0x732038c4950ded)) (q (w 0x92048c60d11fa 0x9600687c517ce 0x343d781d50781 0x3174266860c8137) (w 0x1c2062c419059e 0x26c062841910e2 0x34020862f004a 0x1c341a7878480e3)))) (q (q (q (w 0x1c600680710f0e 0x18bc3d784010f6d 0xed4144409b801a 0x10401e82cf018b) (w 0x94038800d0136 0x94470803c804b 0x3cc11e4025801a 0x945ff803c8083)) (q (w 0x214306400d801a 0x360068016804b 0x1dba01ec2c70dcd 0x2e643894071829e) (w 0x95c384408589a2 0x3861e087108137 0x1062072c2850785 0x10fc24240e78326))) (q (q (w 0x2fec20a40e9831e 0x3de16181090942 0x13ac00f839705fd 0x183451989870152) (w 0x12ac26283151076 0x12ac16e80a989be 0x20ea082c00d0e12 0x15d43064085810a)) (q (w 0x1c4c255871b010a 0x216082809b0e2a 0x26e00680a90111 0x50c0b7825901ed) (w 0x1834054c35503da 0xabc25589871076 0x22410584df0ede 0x26e042800d0136)))))) (q (q (q (q (q (w 0x1fac2358067006d 0x32c335811308fa 0x22742fc8ad50092 0x5ec27284b700c6) (w 0x22f401b86168093 0x12466e81cb00ce 0x23f40d483150382 0xde00684ab02f6)) (q (w 0x133a024c17f0819 0x33406741058382 0xadc323852f019b 0x1e6444e80490072) (w 0x3425584b70d6e 0x26c01b860d00ee 0xe740d040cf810a 0x134401b860d019e))) (q (q (w 0x335201bc09b010a 0x1243238039019a 0x12ac35b87990f7e 0xc5420d83d08093) (w 0x1241ce82ff090e 0x12ac41d860d097e 0x4c0d481188093 0xdc00482f7001e)) (q (w 0x21400684ab0092 0x1da201bc0890136 0x26c01b873900e2 0x11c0c64037810a) (w 0x18742f28a670426 0xf4c21a83dc808f 0x11c04681448093 0x10fc57640478092)))) (q (q (q (w 0xb8c023800c80e3 0xcf407088fd056e 0x11e006803700e2 0x258c56a81970145) (w 0x1542058050810b 0xdb4075828502b2 0x6345d8808518f6 0x7b4269805f194e)) (q (w 0x1b4c5eb847d0c3a 0x15846a981ad060a 0x1c402482bd067a 0x11c20c860d00ee) (w 0x62c01b80e1001a 0x269c0034047806e 0x11ac205827b0362 0xd7423f8d0503ce))) (q (q (w 0x1e40898049057a 0x190c13b811a800f 0x10fc160817703f6 0x173c003c0070662) (w 0x3c430e81ed19ba 0x1ec415783050a66 0x179467d86af0f22 0x14619e856111fa)) (q (w 0x199c23681ed000d 0xabc42b85cf01e2 0x144036861d0f62 0x38400688fd0bca) (w 0x15843578791067a 0x11c01b8cfb073a 0x43c1b28356800f 0x317c30a85eb0b9e))))) (q (q (q (q (w 0x1dc0fa80190206 0x33ec35780070c1a 0xdc02380e10ac2 0x1e01b818b0832) (w 0x1c3b282e30e11 0xf043a34007806e 0x91a003c037000e 0x5a00cc47d09d2)) (q (w 0x137c4e74007800e 0x5bc06580f6806f 0x6b45eb81ed0a5e 0xdc30681c30f0e) (w 0x1c3a0870d001a 0x1e240a7878e806f 0x1c3a0870d006e 0xb8c3c240378112))) (q (q (w 0x5c003870d006e 0x10c405e8700806f 0xf400682c7008f 0x12f422180ec807b) (w 0x1460048013111a 0xf601b803d00f5 0x1054190812901d9 0x15623e82bd07a6)) (q (w 0x1541868d3912a1 0x277419486f902b6 0x183c661860d0956 0x1c0437d8bc10292) (w 0xf437786e70862 0xf6006803700a2 0x146359886b0d85 0x1ec04482c70079)))) (q (q (q (w 0x15600b803d806e 0x17e0c4814702d9 0x183a036c02f07c5 0x195409d810b0452) (w 0x69c01586ef0dce 0x722015c02f002e 0x1de20a841707a6 0x31b4086805f0249)) (q (w 0x33ba02fc5650456 0x254438084d114ea 0xc3425b802f0df2 0xbc37786ed00ee) (w 0x10c4065808900f3 0xbc01586f300da 0xdbc08e4085834e 0x1a6c05581e30642))) (q (q (w 0x1154209847d03e6 0x9144ee84890caa 0x137437386ed0956 0x1e4176802f0862) (w 0x1bcc03684310dde 0x2140d3802f0056 0x972015c0170112 0x67c0ef406d82a2)) (q (w 0x10c4179808880f3 0x5c015802f058e 0x2161c386548057 0xe1c08a812b0ca9) (w 0xf2a044c02f024e 0x2be415182110572 0x224033802f0df2 0x8f4015802f0dfe))))))) (q (q (q (q (q (q (w 0x612020c0410113 0x574151408d82d2 0xac010859d0006 0x8f4044804100ce) (w 0x61c247849e8083 0xbc1f686f30272 0x26e0b188f68113 0x10411e80f30111)) (q (w 0x10c06e40a38056 0x1674420815d0546 0x26c04480db0042 0x10411e80670056) (w 0xd6a020c0170146 0x3cc0338b19038e 0xbc37380210842 0x1c4c151825b0422))) (q (q (w 0x94c31940438056 0xed44c6813902d2 0xa8c10880430e1a 0x1b9c015871304b6) (w 0x10438c823d005e 0x2d7c446806c8083 0x15c38c40438042 0x10c06581250456)) (q (w 0x13440cc80270652 0x12ac42a8afb02d2 0xbcc1f6841b0b3a 0x5c015802f0082) (w 0x19c0de81e8804f 0x844115859d01e6 0x1b944c7860d01b6 0xac1fd8577005e)))) (q (q (q (w 0x7440924041804e 0x106020823c8087 0x197a02bc2d500ed 0x18ec3b78c110256) (w 0xbc377876d01a2 0x1674021812680db 0x1b401786ef0456 0xac013860d002e)) (q (w 0x18ec0958b2a8087 0x1b4021804b0d62 0x1db401786ef002e 0xe40004043804e) (w 0xd8c1ec821f0d52 0x36402b8abf082a 0x1ce43b080cb01ae 0x2cac35840018d4e))) (q (q (w 0x10ac21380010256 0x1db4021841b1aca 0x5c020802f0dde 0x14640014001804e) (w 0x10c00087088087 0x55a000c02b004e 0x1db43af813902ea 0x42ce802f0dde)) (q (w 0xac01380170082 0xa5c42081be8083 0x183437281630272 0xbc02085190a42) (w 0xfec01580270002 0xc2000c02b004e 0x23c4255808b0bc2 0x9e01080010056))))) (q (q (q (q (w 0x27409c82971081 0x9c12d8af90266 0xac2bb802b005e 0x12ac0698378804f) (w 0x82c1974031805e 0x401880268083 0xac4c7860c8087 0x264249402b8086)) (q (w 0xb7419484a100ee 0x12ac16183c715be 0x844252829902d6 0x82c017802b0162) (w 0x60218001004e 0x192001c0030f0d 0xbc03d4027805e 0x10e00088e10057))) (q (q (w 0xa7a013c001004d 0xf4c0b08b63056a 0x13040da800502e2 0x79c0f4804d0756) (w 0x8f403a80670796 0x843a3802f0422 0x271c0958643059e 0x17a002c0010216)) (q (w 0x34408781cf00d2 0x4ac321800501e6 0x9c28b89c70c3a 0x402180030216) (w 0x350402182110246 0x35040278001005e 0x1600b8001005e 0x42c013812f138d)))) (q (q (q (w 0x350410881230002 0xbc1f48001005e 0x2041e540278002 0x9c00b404b8772) (w 0x1ea002c043000a 0xbc00180050546 0xbc07340058002 0x16000800517be)) (q (w 0xc0a013c1dd0831 0x263466983cb03c2 0xed4000802f0422 0x31a4021849b000a) (w 0xaa002c02f0002 0x60008005059e 0x1a1a002c3d90171 0x17842fc402b8002))) (q (q (w 0x143c03180210087 0x106425588f11032 0x159401980030aca 0x19cc20c404d802e) (w 0x15e1878001009f 0x18aa02fc41f0c9d 0xa6c02f812b0016 0xa8c02b86970d2a)) (q (w 0xc40008003034e 0xc3c06a804d00ae 0xeca001c02b0002 0x250c0dc84a709d2) (w 0xc3c0b2400b876a 0x5f4306402b8002 0x17e0f4860c809b 0x88a034c2110c19)))))) (q (q (q (q (q (w 0x5ec306406d839e 0x2060e787d280eb 0x1832041c0830c19 0x73c47840898362) (w 0x266328860c8117 0x183204dc38f0c19 0x211c30640a38d12 0x2c660e860c8157)) (q (w 0x183205cc8bd0c19 0x117c30640bd9076 0x33e0e78378819b 0x1832068c98d0c19) (w 0x57c30640d38652 0x35e0d9860c81ab 0x1832052c0a50c19 0x66c306405980b2))) (q (q (w 0x3860e7826481bb 0x1832025c04b0c19 0xa3c3064087810e 0x3ae168860c81cf) (w 0x1832057c0af0c19 0x23f430640438086 0xc000867881e7 0x5a420e4003805e)) (q (w 0xdb41c186848207 0x18ac430898b04a6 0x4e40b48be516fe 0x14ec29e80d109c2) (w 0x230428d83b500d2 0x401786730d1e 0x1a5401581a70006 0xc446040698002)))) (q (q (q (w 0x4015806900ae 0x27c3a5402b834e 0x19e400181a70056 0x16dc000c02f0002) (w 0x1a3428886908007 0xbe13783fc8057 0x12a018ccc10d2d 0x12415e404b844e)) (q (w 0x208a024c4a115da 0xf433d403b8076 0x15e00087030e1a 0x1872002c4430009) (w 0x159412f40698a66 0x18c0108042813f 0x22e4282808e8087 0x12ac2bb8565071a))) (q (q (w 0x346172872e811f 0x6ac078824304c5 0x14428787950f0e 0xabc08d82690aca) (w 0x144096864480a3 0x345c04e80430a1e 0x23c05a811f0166 0x27c25582491172)) (q (w 0x96c115820f0aee 0x5e400082c701a2 0x19f2028c0170aca 0x2f9a047c001001a) (w 0x2f7c0008bff1952 0x31743ca803a813b 0x27e05b85c48077 0x27a059c1f91045))))) (q (q (q (q (w 0xb7c4e5409f8496 0x171404f812501b2 0x1abc3c8861d0166 0x9a4115803b0a2e) (w 0x12c04e867304da 0x2ffc62e8bdf059e 0x92400081a717ce 0x2b6a01dc30f00a2)) (q (w 0x22fc226404b8126 0xec00b40938982 0x2761ac83908077 0x5bc1d480ff01ed) (w 0x1740a184c30876 0x17626f85230da2 0x4fc386828d00e5 0x9241fd871b0e32))) (q (q (w 0x40d3859d0076 0x1a5c07d8ca880e7 0x23c000800d0492 0x1a5a039c01700e6) (w 0x19ea047c001001a 0x230204fc001001a 0x23c34a867d018a 0x400681a7013e)) (q (w 0x1ce00b805100e6 0x12ac1158103130d 0x10408f867d01b6 0x13419a408f8492) (w 0x1c0c0478016813f 0xec02880730002 0x2ce1eb8bae811f 0x1a740c0844d14f6)))) (q (q (q (w 0x10408f8021109a 0x63c26f84c50492 0x1cc36884ab0d32 0x19ec01d80510a46) (w 0x12ac0468986816f 0x2ce05984c0811b 0x279458286d70721 0x44405940c589be)) (q (w 0x2dc04680210bc6 0x10408f81a70b3a 0x63c26f84c5013e 0x31429186d10d32) (w 0xec03984ab130e 0x8ba046c24900a2 0x1c6c386865708e6 0x3bc039803b00a2))) (q (q (w 0x54338409f8002 0x348200ac78f0d2e 0x46c31482670962 0x2de29186d11a2e) (w 0x1a1c32784730589 0x27c00a802f016e 0x3141d5808d01de 0x47c00084ab130e)) (q (w 0xec02880730082 0x5600b808f0492 0xbe221812900b1 0x1642fd809b0441) (w 0x110c002802f052a 0xb740268d03107e 0x1b4425580b5130e 0xec03984df0a46)))))))) (q (q (q (q (q (q (q (w 0x429b88c100a2 0x11cc00b81a707f6 0x14dc32983fb058a 0x14400080151062) (w 0x1603981a70076 0x1400ac4ab019d 0xec02880730492 0x16744c98404800b)) (q (w 0x106c020811f034e 0xc5422084a7089e 0xed426f8b0510c2 0xec0288249000a) (w 0x35402e402f80e6 0x263c25582dd0876 0x69c0398005005e 0x412480510076))) (q (q (w 0x19ec01582e2800b 0xae000800d0d1a 0x97a013c005004d 0xa94053402f8c5e) (w 0xee01780050956 0x1a2013cd41004d 0x10d4250835903ca 0x7401080a31112)) (q (w 0x1cac38887b10e8e 0x834034404d8002 0x1c4439587b1009a 0x97c67d88e70ac2) (w 0x5c013803b0002 0xbcc02d811e804f 0x13601380050862 0x22454b80a10149)))) (q (q (q (w 0x1d405c81db00be 0x143c0a9864480a3 0x2bc14880430832 0x19c10680830052) (w 0x134411e856300a2 0x232425584c710aa 0x13400e8075005a 0xa600b803b004e)) (q (w 0x17a01dc04d002d 0x3c40f6819d041a 0x3433d8697055e 0xec01680750002) (w 0x120409e4043804e 0xe2405782910b02 0x55405e820d0106 0x232400084ab00a2))) (q (q (w 0x6c01d802500ea 0x6e01380290086 0x9e00b800507d1 0x1b9c023800d0cf1) (w 0x14000801b0dd2 0xaf2014c017004e 0xee03884a107aa 0x155c0d180c1020d)) (q (w 0x284414180df189e 0x812021c2910962 0x136000800d0ce6 0xee4021c0430289) (w 0x401d88af0726 0x13401080a3130a 0x14601480250036 0x6c02883ab0139))))) (q (q (q (q (w 0x52c0228ad480a3 0xa401080250162 0x4021405980ce 0x12c07280108087) (w 0x10c18683ab0126 0x94028820d00b2 0xa400d804d01ce 0x4c07a822c8023)) (q (w 0xa401080250022 0x4410b800a8023 0x4600d837b009a 0xb400d80d703ad) (w 0x4006869500ea 0x4401481550712 0x23240ed80af04ce 0xa403a84ab004a))) (q (q (w 0x14d404c40258022 0x215455c80250156 0x1d400d84ab017a 0x261a012c0290022) (w 0x1d400d80250956 0x252008c0290022 0x3e4008401b8002 0x1a3c28d848a804b)) (q (w 0x1bc000800d0022 0xa6000800d0d2a 0x1c4a021c1790021 0x1c02025c0110746) (w 0x437386e91982 0x13600880050df6 0xa40088015004d 0xf043954015809a)))) (q (q (q (w 0x9e00880810002 0x8a026c2e30e55 0x4401380430ac2 0x54014801d081a) (w 0x2252011c0170042 0x438f84ab00d6 0x9e01180150086 0x1e40b480670175)) (q (w 0x158c34c823d10aa 0x4404580290956 0x8e01180270086 0x5a013c0ef068d) (w 0x640f140238046 0xd641c88067060a 0x1cac2f2803b0756 0x158447387110f62))) (q (q (w 0x740008021004a 0x440708029002a 0x10402940198046 0x8fc14040258052) (w 0x2cc00f8c1f064a 0xb1423986690222 0x146c47a872d0f72 0x52c0c7804b004a)) (q (w 0x261c5198699098a 0x137c00e80210956 0x64020823d0ac6 0x54011801101c2) (w 0x6600b80010052 0x4400c80c30d19 0x89403e401d802e 0x6400e80170082)))))) (q (q (q (q (q (w 0x6601180110052 0x86c0e9809700d9 0x6ec4f28b050956 0xed4070800b09be) (w 0xa400a80230032 0xf2005c0010022 0x1ba433c86f30556 0x4600580050002)) (q (w 0x2c2bb802d0099 0x40409340158002 0x6405f83688033 0x2b8419c86350072) (w 0x121c20d888915ea 0x158444a872b0e6a 0x3400a8b310832 0x1cbc33e87210e4a))) (q (q (w 0x44000869f0e4e 0x56005857700ae 0x90415280910479 0x33200cc00b0d2a) (w 0x1a5a00ec41506ce 0x7200fc69106fa 0x89403a80f3020a 0x2f40ca80ab0b02)) (q (w 0x7c2b0868d00ea 0x1a5c15780f103da 0x1a0402b84ab0032 0x5401b86870d1e) (w 0x44000800b0aee 0x5401b86910062 0x15dc000801100ae 0xa9a008c0170016)))) (q (q (q (w 0xf4c4a840158dc6 0x6621d89d904f6 0x443888131007d 0x741a2861c803b) (w 0x32c23b868d0eca 0xbc03280e70032 0x62c008800b1026 0x6600b800b1026)) (q (w 0x1c0c33e8b3108b9 0x187200ec00b0002 0xe5c1e984bb0292 0x45c21d8a23064e) (w 0x239c683868d0e56 0x4015825f0ac2 0x6400588130022 0x861938a22803f))) (q (q (w 0x9a00fc01f002d 0x38c01a40238002 0x2400780130e9e 0x64008800b003e) (w 0x7e660875a8033 0x3ba012c00b0065 0x9e00880010262 0x94014c06f0d29)) (q (w 0x288a015c001001a 0x2b5c03b84cb077a 0x288c1de8320805f 0x4dc01784cb01da) (w 0x8f425580d313ba 0x9400584310ac6 0x1400880190056 0x42c1e4860f002e))))) (q (q (q (q (w 0x3f437786790caa 0x4400580050dce 0xb40138352805f 0x3aa013c02f0032) (w 0x2c013808700fe 0x53453b8267005a 0x942b1823d0876 0xbc03a80110056)) (q (w 0x212013c0170032 0x1b9c07e86791796 0x72017c00b000a 0x4c4011401d8262) (w 0x9c00e80270022 0xe840a4401d8022 0x167433d87090c22 0x8e0058563047a))) (q (q (w 0x1a3c30f81490ecd 0x4f423c831d18be 0x743e48ad90046 0x158c11e843b15ea) (w 0x167400c800b0002 0x9c017802b004a 0x37200ec0170022 0x5343f58a7700ce)) (q (w 0x303456a80cb103e 0x18c000872f0016 0x7437d80750d22 0x8e00c802b000a) (w 0x40988b2d0029 0x746a587150022 0x46a584490046 0x46005801d0046)))) (q (q (q (w 0x1c1c3a7801f02a9 0xbf417b86ed0e3e 0x1400080190022 0x3401484188023) (w 0x3400588c10002 0x15437940158002 0x2c0028001006e 0x62a00ec2cf0033)) (q (w 0xb3c00a807b056e 0x4223401f8016 0xfd200ec00b003a 0x28ac657402389d2) (w 0x409e8049044e 0x5421d80110016 0x9e00582f4804b 0x9402483bb0191))) (q (q (w 0x7c00a80110016 0x7601388e7003a 0x439583cd0931 0x2c00e8cf30032) (w 0x13bc0118236804b 0x4400583d30762 0x126400e40238876 0x8c08b8020804f)) (q (w 0x4395843b0016 0x5401380170ac2 0x182010c025003a 0x2c67980030ace) (w 0x8411e801f003a 0x1a341e6804f0007 0xfec02b40038006 0xb4374401d8016))))))) (q (q (q (q (w 0x2f200fc0050002 0x7c02380218956 0x4426f8005003a 0x6c0568986803b) (w 0x459888c70956 0x54001801d0022 0x263c00c401b8016 0x54005801d0036)) (q (w 0x1b9a00cc0170006 0x7c0088005008e 0x6e00884df0042 0x2584424804513b1) (w 0x6c074843b1446 0x4400a80030032 0x6425582dc8033 0x4400180150016))) (q (q (w 0x2a44c34017802e 0x89434b82af0956 0x4400d85210832 0x1433c80150006) (w 0x1a0c000867d0cf6 0x5c349800b002e 0x2c00386808007 0x438f80050dda)) (q (w 0x1d1a003c0030e82 0x2417e8155018e 0x1bb4009800f05ee 0xc0058739000a) (w 0x142908006800b 0x16001800b0e72 0x147400280e30831 0x2400587390e8e)))) (w 0x16001800f0026 0x14105800d0d01 0x80110006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h79 h80 h95 h109 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1205,(R Z2192 u171 171),Z3866⟩,⟨Z336,Z1421,Z2370,(R Z3968 u79 79)⟩,⟨(R u80 Z598 80),(R u98 Z1730 98),Z2755,(R Z4049 u126 126)⟩,⟨Z964,(R Z1983 u167 167),Z3117,Z4133⟩⟩,⟨⟨(R u65 Z125 65),Z1228,Z2229,Z3914⟩,⟨(R u80 Z399 80),Z1446,(R u80 Z2474 80),Z3988⟩,⟨(R (R Z745 u16 16) u143 143),Z1781,(R u63 Z2826 63),Z4067⟩,⟨(R u82 Z1011 82),Z2021,(R u63 Z3243 63),Z4149⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2258,Z3933⟩,⟨Z489,(R (R Z1550 u93 93) u126 126),(R Z2620 u179 179),Z4014⟩,⟨(R u80 (R Z826 u79 79) 80),(R u98 Z1829 98),Z2927,Z4086⟩,⟨(R u82 Z1109 82),Z2054,Z3318,(R Z4165 u121 121)⟩⟩,⟨⟨Z289,(R Z1391 u123 123),(R u125 (R u109 Z2310 109) 125),Z3950⟩,⟨Z542,(R (R Z1630 u16 16) u160 160),Z2679,(R Z4031 u121 121)⟩,⟨(R u82 Z910 82),(R Z1901 u117 117),(R u63 Z3029 63),Z4106⟩,⟨Z1167,(R u98 Z2145 98),Z3633,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,Z2198,(R Z3897 u79 79)⟩,⟨(R Z348 u79 79),Z1426,(R u63 Z2392 63),(R Z3973 u79 79)⟩,⟨Z618,(R u98 Z1736 98),Z2795,(R Z4053 u93 93)⟩,⟨(R u18 Z972 18),Z1991,(R Z3121 u123 123),Z4137⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2236,Z3918⟩,⟨(R u1 Z426 1),(R (R Z1473 u61 61) u157 157),Z2499,Z3994⟩,⟨(R u80 Z814 80),Z1792,(R Z2881 u184 184),Z4072⟩,⟨Z1027,Z2039,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2265,(R Z3937 u121 121)⟩,⟨(R Z510 u66 66),(R u63 Z1562 63),(R Z2643 u119 119),(R Z4018 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2965,(R Z4093 u117 117)⟩,⟨(R u82 Z1119 82),Z2059,Z3412,(R u82 Z1119 82)⟩⟩,⟨⟨Z305,Z1395,(R u125 (R u109 Z2322 109) 125),(R Z3956 u117 117)⟩,⟨Z554,(R u80 Z1649 80),Z2690,Z4035⟩,⟨Z917,(R u98 Z1932 98),(R u63 Z3036 63),Z4110⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3661,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,(R (R Z2217 u111 111) u123 123),(R Z3902 u93 93)⟩,⟨(R u80 Z384 80),Z1430,Z2435,(R Z3977 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1742 98),(R u63 Z2811 63),(R Z4059 u93 93)⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),(R (R Z3200 u61 61) u190 190),Z4141⟩⟩,⟨⟨Z184,(R (R Z1286 u93 93) u121 121),Z2247,Z3923⟩,⟨(R u65 Z446 65),Z1509,(R u98 (R u82 Z2583 82) 98),Z4006⟩,⟨(R u80 Z818 80),Z1799,Z2898,(R Z4076 u121 121)⟩,⟨Z1052,Z2043,(R u63 Z3268 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z244,(R Z1364 u155 155),Z2269,Z3942⟩,⟨Z518,(R u63 Z1569 63),Z2647,Z4022⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2977,(R Z4097 u121 121)⟩,⟨Z1148,(R Z2086 u45 45),Z3491,Z1148⟩⟩,⟨⟨Z314,Z1401,Z2343,(R Z3960 u126 126)⟩,⟨(R Z561 u79 79),(R u34 (R u1 Z1666 1) 34),Z2697,Z4039⟩,⟨Z949,(R u98 Z1942 98),Z3075,Z4115⟩,⟨Z1187,(R u98 Z2161 98),Z3729,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R (R Z2222 u111 111) u123 123),Z3907⟩,⟨(R u80 Z388 80),Z1439,(R (R Z2459 u16 16) u176 176),Z3982⟩,⟨(R u80 Z699 80),Z1777,(R u63 Z2820 63),(R Z4063 u93 93)⟩,⟨(R u82 Z1000 82),Z2013,(R u63 Z3235 63),Z4145⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2254,Z3927⟩,⟨(R u65 Z452 65),Z1516,Z2596,Z4010⟩,⟨(R u80 Z822 80),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z4080⟩,⟨(R u18 Z1077 18),Z2047,(R u63 Z3272 63),(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨Z282,Z1375,Z2275,Z3946⟩,⟨Z529,Z1606,Z2655,Z4027⟩,⟨(R u82 Z903 82),(R u109 Z1880 109),(R u63 Z3019 63),(R Z4101 u126 126)⟩,⟨(R Z1155 u151 151),(R u109 Z2103 109),Z3521,(R Z1155 u151 151)⟩⟩,⟨⟨Z329,Z1407,(R u109 Z2359 109),(R Z3964 u79 79)⟩,⟨Z575,(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u61 61) u181 181),(R Z4045 u117 117)⟩,⟨Z960,Z1955,(R Z3092 u188 188),Z4120⟩,⟨Z1196,Z2175,Z3823,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R Z2194 u171 171),Z3868⟩,⟨Z342,Z1423,(R Z2381 u126 126),(R Z3969 u79 79)⟩,⟨(R u80 Z608 80),(R u98 Z1731 98),Z2756,(R Z4050 u93 93)⟩,⟨Z966,(R Z1984 u167 167),(R (R Z3118 u123 123) u128 128),Z4134⟩⟩,⟨⟨(R u65 Z126 65),Z1229,Z2230,(R Z3915 u121 121)⟩,⟨Z402,(R (R Z1469 u61 61) u157 157),(R u80 Z2476 80),Z3991⟩,⟨(R (R Z747 u16 16) u143 143),Z1789,Z2859,Z4068⟩,⟨(R u82 Z1012 82),Z2025,(R u63 Z3244 63),Z4150⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),Z2259,Z3934⟩,⟨Z491,(R (R Z1551 u93 93) u126 126),Z2630,(R Z4015 u126 126)⟩,⟨(R u80 (R Z827 u79 79) 80),(R u98 Z1836 98),(R (R Z2933 u61 61) u185 185),Z4090⟩,⟨(R u82 Z1113 82),Z2055,Z3325,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1392 u95 95) u123 123),(R u125 (R u109 Z2312 109) 125),Z3952⟩,⟨Z546,(R (R Z1631 u16 16) u160 160),Z2680,Z4032⟩,⟨(R u82 Z912 82),Z1905,(R u63 Z3030 63),Z4107⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3637,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2200,Z3899⟩,⟨(R Z352 u79 79),Z1427,(R u63 Z2399 63),(R Z3974 u79 79)⟩,⟨Z621,(R u98 Z1737 98),(R (R Z2801 u117 117) u126 126),(R Z4054 u93 93)⟩,⟨(R u18 Z974 18),Z1997,(R (R Z3122 u123 123) u128 128),(R Z4138 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2240,(R Z3919 u79 79)⟩,⟨(R u65 Z434 65),Z1500,(R (R Z2539 u117 117) u121 121),Z3996⟩,⟨(R u80 Z815 80),Z1794,(R Z2883 u184 184),Z4073⟩,⟨Z1032,Z2040,(R u63 Z3265 63),Z4154⟩⟩,⟨⟨(R u65 Z237 65),Z1349,Z2266,Z3938⟩,⟨Z512,(R u63 Z1563 63),(R Z2644 u123 123),Z4019⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2966,(R Z4094 u117 117)⟩,⟨(R u82 Z1120 82),Z2060,Z3422,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1398,(R (R u109 Z2324 109) u111 111),Z3957⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),Z2691,Z4036⟩,⟨Z935,(R u98 Z1936 98),(R u63 Z3037 63),(R Z4111 u121 121)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3670,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,(R Z2218 u111 111),Z3903⟩,⟨Z385,Z1433,Z2440,(R (R Z3978 u79 79) u121 121)⟩,⟨(R u109 Z653 109),(R u98 (R Z1745 u66 66) 98),(R u63 Z2814 63),(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),(R (R Z3201 u61 61) u190 190),Z4142⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1287 u93 93) u121 121),Z2250,(R Z3924 u93 93)⟩,⟨(R u65 Z447 65),Z1510,(R u98 (R u82 Z2586 82) 98),(R Z4007 u117 117)⟩,⟨(R u80 Z819 80),(R u34 Z1800 34),Z2901,Z4077⟩,⟨(R (R Z1071 u93 93) u117 117),Z2044,(R u63 Z3269 63),(R Z4158 u117 117)⟩⟩,⟨⟨Z275,(R Z1366 u155 155),Z2270,Z3943⟩,⟨Z519,(R u63 Z1571 63),Z2652,Z4023⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,Z2978,(R Z4098 u121 121)⟩,⟨(R Z1151 u151 151),(R u109 Z2091 109),Z3495,(R Z1151 u151 151)⟩⟩,⟨⟨Z317,Z1403,Z2345,(R Z3961 u79 79)⟩,⟨(R Z563 u79 79),(R u34 (R u1 Z1668 1) 34),Z2699,Z4041⟩,⟨Z950,(R u98 Z1943 98),Z3079,Z4117⟩,⟨Z1190,(R u98 Z2163 98),Z3756,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1225,Z2223,Z3909⟩,⟨(R u80 Z393 80),Z1440,(R (R Z2460 u16 16) u176 176),Z3984⟩,⟨(R u80 Z709 80),Z1778,(R u63 Z2821 63),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 Z1007 82),Z2016,(R u63 Z3236 63),Z4146⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),Z2255,Z3928⟩,⟨Z455,Z1538,Z2603,(R Z4011 u121 121)⟩,⟨(R u80 Z823 80),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4081⟩,⟨(R u82 Z1103 82),Z2051,(R u63 Z3273 63),(R Z4162 u121 121)⟩⟩,⟨⟨Z283,Z1381,(R u109 Z2307 109),Z3947⟩,⟨Z531,Z1617,Z2670,Z4028⟩,⟨(R u82 Z906 82),Z1882,(R u63 Z3023 63),(R Z4102 u126 126)⟩,⟨Z1156,(R Z2114 u121 121),Z3546,Z1156⟩⟩,⟨⟨Z330,Z1411,(R u109 Z2362 109),(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u61 61) u181 181),Z4046⟩,⟨Z961,Z1958,(R Z3093 u188 188),(R Z4121 u121 121)⟩,⟨Z1197,Z2180,Z3850,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R Z2195 u171 171),Z3895⟩,⟨Z345,Z1424,(R u63 Z2388 63),(R Z3970 u79 79)⟩,⟨(R u80 Z610 80),(R u98 Z1732 98),Z2757,(R Z4051 u93 93)⟩,⟨Z967,Z1985,(R (R Z3119 u123 123) u128 128),Z4135⟩⟩,⟨⟨(R u65 Z127 65),Z1231,Z2233,Z3916⟩,⟨(R u1 Z417 1),(R (R Z1470 u61 61) u157 157),(R u80 Z2479 80),Z3992⟩,⟨(R (R Z748 u16 16) u143 143),Z1790,Z2863,Z4070⟩,⟨Z1021,Z2028,(R u63 Z3245 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1334 82),Z2261,(R Z3935 u117 117)⟩,⟨Z497,(R u63 Z1557 63),(R (R Z2641 u119 119) u123 123),(R Z4016 u126 126)⟩,⟨(R u80 (R Z828 u79 79) 80),(R u98 Z1837 98),(R (R Z2934 u61 61) u185 185),Z4091⟩,⟨(R u82 Z1114 82),Z2056,Z3327,(R Z4167 u126 126)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1393 u95 95) u123 123),(R u125 (R u109 Z2319 109) 125),Z3953⟩,⟨Z547,(R u80 Z1644 80),Z2681,(R Z4033 u126 126)⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R u63 Z3031 63),Z4108⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3639,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,Z2205,Z3900⟩,⟨Z353,Z1428,(R u63 Z2401 63),(R Z3975 u79 79)⟩,⟨Z630,(R u98 Z1739 98),(R (R Z2804 u117 117) u126 126),(R Z4056 u93 93)⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u190 190),Z4139⟩⟩,⟨⟨Z139,Z1264,Z2241,Z3921⟩,⟨(R u65 Z440 65),Z1503,(R u34 (R u18 Z2557 18) 34),Z4000⟩,⟨(R u80 Z816 80),Z1795,(R Z2884 u184 184),(R Z4074 u117 117)⟩,⟨Z1038,Z2041,(R u63 Z3266 63),(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),Z1351,Z2267,(R Z3939 u126 126)⟩,⟨Z513,(R u63 Z1566 63),(R (R Z2645 u119 119) u123 123),Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2971,Z4095⟩,⟨(R u82 Z1121 82),Z2063,Z3488,(R u82 Z1121 82)⟩⟩,⟨⟨Z309,Z1399,Z2329,(R Z3958 u121 121)⟩,⟨(R Z559 u79 79),Z1659,Z2693,Z4037⟩,⟨Z940,(R u98 Z1937 98),Z3042,Z4112⟩,⟨Z1182,(R u98 Z2158 98),Z3697,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1222,(R (R Z2219 u111 111) u123 123),Z3905⟩,⟨Z386,Z1436,(R Z2456 u176 176),(R Z3979 u79 79)⟩,⟨(R (R Z665 u79 79) u93 93),Z1746,(R u63 Z2815 63),(R Z4061 u93 93)⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3233 63),(R Z4143 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2252,Z3925⟩,⟨(R u65 Z449 65),Z1513,(R u98 (R u82 Z2587 82) 98),(R Z4008 u117 117)⟩,⟨(R u80 Z820 80),(R u34 Z1802 34),Z2904,(R Z4078 u126 126)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2045,(R u63 Z3270 63),(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨Z276,(R Z1367 u155 155),Z2271,Z3944⟩,⟨Z522,(R u63 Z1572 63),Z2653,Z4025⟩,⟨(R u82 Z901 82),(R Z1874 u45 45),Z3007,Z4099⟩,⟨(R Z1153 u151 151),Z2094,Z3496,(R Z1153 u151 151)⟩⟩,⟨⟨Z318,Z1404,(R u109 Z2356 109),(R Z3962 u79 79)⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1669 1) 34),Z2704,Z4043⟩,⟨Z951,(R u98 Z1948 98),Z3081,Z4118⟩,⟨Z1191,Z2166,Z3794,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1226,Z2224,Z3912⟩,⟨Z395,Z1441,(R (R Z2461 u16 16) u176 176),(R Z3986 u93 93)⟩,⟨Z722,Z1779,(R u63 Z2823 63),Z4065⟩,⟨(R u82 Z1009 82),Z2019,(R u63 Z3241 63),(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2256,Z3929⟩,⟨(R Z484 u2 2),Z1540,(R Z2615 u179 179),(R Z4012 u121 121)⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4082⟩,⟨(R u82 Z1107 82),Z2052,(R u63 Z3274 63),Z4163⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R u125 (R u109 Z2308 109) 125),Z3948⟩,⟨Z536,(R Z1628 u160 160),Z2671,(R Z4029 u117 117)⟩,⟨(R u82 Z907 82),(R u109 Z1887 109),(R u63 Z3024 63),Z4103⟩,⟨Z1158,Z2117,Z3613,Z1158⟩⟩,⟨⟨Z332,Z1412,(R u109 Z2364 109),(R Z3966 u79 79)⟩,⟨(R u80 Z596 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u61 61) u181 181),(R Z4047 u121 121)⟩,⟨Z962,Z1968,(R Z3094 u188 188),Z4122⟩,⟨Z1200,Z2183,Z3854,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R Z2196 u171 171),Z3896⟩,⟨(R Z347 u79 79),Z1425,(R u63 Z2390 63),(R Z3972 u79 79)⟩,⟨Z615,(R u98 Z1735 98),Z2761,(R Z4052 u93 93)⟩,⟨Z969,Z1988,(R (R Z3120 u123 123) u128 128),(R Z4136 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1234,Z2235,(R Z3917 u126 126)⟩,⟨(R u1 Z424 1),(R (R Z1471 u61 61) u157 157),(R (R Z2482 u111 111) u128 128),Z3993⟩,⟨(R (R Z749 u16 16) u143 143),Z1791,(R Z2880 u184 184),Z4071⟩,⟨Z1023,Z2031,(R u63 Z3246 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1337,Z2262,Z3936⟩,⟨Z501,(R u63 Z1560 63),(R (R Z2642 u119 119) u123 123),Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R (R Z2935 u61 61) u185 185),Z4092⟩,⟨(R u82 Z1115 82),Z2057,Z3328,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1394,(R u125 (R u109 Z2321 109) 125),Z3955⟩,⟨Z548,(R u80 Z1646 80),Z2682,(R Z4034 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R u63 Z3035 63),(R Z4109 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3641,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,Z2211,Z3901⟩,⟨(R u80 Z381 80),Z1429,(R u63 Z2402 63),(R (R Z3976 u79 79) u117 117)⟩,⟨Z632,(R u98 Z1740 98),(R u63 Z2808 63),(R Z4058 u93 93)⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),(R (R Z3199 u61 61) u190 190),(R Z4140 u126 126)⟩⟩,⟨⟨Z172,(R (R Z1283 u93 93) u121 121),Z2242,Z3922⟩,⟨(R u65 Z443 65),Z1504,(R u98 (R u82 Z2577 82) 98),Z4005⟩,⟨(R u80 Z817 80),Z1796,Z2897,Z4075⟩,⟨Z1046,Z2042,(R u63 Z3267 63),Z4156⟩⟩,⟨⟨(R u65 Z239 65),(R Z1363 u155 155),Z2268,(R Z3940 u79 79)⟩,⟨Z517,(R u63 Z1568 63),(R (R Z2646 u119 119) u123 123),Z4021⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z2972,Z4096⟩,⟨Z1129,Z2064,Z3489,Z1129⟩⟩,⟨⟨Z310,Z1400,Z2341,Z3959⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1663 1) 34),Z2696,Z4038⟩,⟨Z948,(R u98 Z1938 98),Z3071,(R Z4113 u126 126)⟩,⟨Z1184,(R u98 Z2160 98),Z3725,Z1184⟩⟩⟩,⟨⟨⟨Z88,Z1223,(R (R Z2221 u111 111) u123 123),Z3906⟩,⟨(R u80 Z387 80),Z1438,(R (R Z2458 u16 16) u176 176),(R (R Z3980 u79 79) u126 126)⟩,⟨Z681,Z1763,(R u63 Z2817 63),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 Z999 82),Z2011,(R u63 Z3234 63),(R Z4144 u117 117)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),Z2253,Z3926⟩,⟨(R u65 Z450 65),Z1515,Z2594,Z4009⟩,⟨(R u80 Z821 80),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z4079⟩,⟨Z1076,Z2046,(R u63 Z3271 63),(R Z4160 u117 117)⟩⟩,⟨⟨Z277,Z1370,Z2273,(R Z3945 u93 93)⟩,⟨Z524,(R u63 Z1573 63),Z2654,Z4026⟩,⟨(R u82 Z902 82),(R Z1877 u45 45),(R (R Z3016 u121 121) u126 126),Z4100⟩,⟨(R Z1154 u151 151),(R u109 Z2097 109),Z3505,(R Z1154 u151 151)⟩⟩,⟨⟨Z320,Z1406,(R u109 Z2357 109),(R Z3963 u79 79)⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u61 61) u181 181),Z4044⟩,⟨Z952,(R u98 Z1950 98),Z3087,(R Z4119 u117 117)⟩,⟨Z1192,Z2170,Z3799,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1227,Z2228,(R Z3913 u117 117)⟩,⟨(R u80 Z397 80),Z1444,Z2472,Z3987⟩,⟨Z737,Z1780,(R u63 Z2824 63),Z4066⟩,⟨(R u82 Z1010 82),Z2020,(R u63 Z3242 63),(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),Z2257,Z3931⟩,⟨Z486,(R (R Z1549 u93 93) u126 126),(R Z2616 u179 179),Z4013⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 Z1828 98),(R Z2911 u128 128),Z4085⟩,⟨(R u82 Z1108 82),Z2053,Z3317,(R Z4164 u126 126)⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),(R u109 Z2309 109),Z3949⟩,⟨Z541,(R (R Z1629 u16 16) u160 160),Z2678,Z4030⟩,⟨(R u82 Z909 82),(R u109 Z1893 109),(R u63 Z3025 63),Z4105⟩,⟨Z1161,(R u34 Z2122 34),Z3632,Z1161⟩⟩,⟨⟨Z333,Z1413,Z2368,(R Z3967 u79 79)⟩,⟨(R u80 Z597 80),(R u34 (R Z1729 u2 2) 34),Z2753,Z4048⟩,⟨Z963,(R Z1982 u167 167),(R Z3096 u188 188),(R Z4123 u126 126)⟩,⟨Z1202,(R Z2191 u171 171),Z3857,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
