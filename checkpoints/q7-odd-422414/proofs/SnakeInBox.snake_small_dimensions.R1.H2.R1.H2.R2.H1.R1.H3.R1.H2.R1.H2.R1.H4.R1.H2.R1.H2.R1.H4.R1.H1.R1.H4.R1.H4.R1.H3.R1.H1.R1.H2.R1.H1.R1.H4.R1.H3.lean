import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2539508 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 531455546046693398) (lf 68727597867123) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 1581121) (lf 3326251) (lf 14161240211)) (node (lf 10805829789) (lf 16174948497) (lf 10603749406) (lf 10805829789)) (node (lf 26941189316623) (lf 127558852821158) (lf 131954281152576) (lf 26941189316623))) (node (node (lf 7305658333200028598407) (lf 105565532881064) (lf 8389615723) (lf 7305658333200028598407)) (node (lf 32437673631771) (lf 127007486173319) (lf 100065222246416) (lf 32437673631771)) (node (lf 1384611) (lf 4501428942933745811482) (lf 13825761358) (lf 1384611)) (node (lf 792729753094504590) (lf 129758144512202) (lf 133054732320846) (lf 792729753094504590))) (node (node (lf 25840603750407) (lf 846779546229620890) (lf 139104664395965) (lf 25840603750407)) (node (lf 120409073868947) (lf 1053962173398212746) (lf 12214255640) (lf 120409073868947)) (node (lf 6715398561535624495238) (lf 14832853149) (lf 128654538260526) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 7584211047) (lf 133056611369066) (lf 132504104607917))) (node (node (lf 6420178585566483398790) (lf 139101174472877) (lf 8658067577) (lf 6420178585566483398790)) (node (lf 10805829787) (lf 113813078204559) (lf 102265050841116) (lf 10805829787)) (node (lf 90068884478223274941366282) (lf 133606435250403) (lf 138550679928886) (lf 90068884478223274941366282)) (node (lf 133602945163411) (lf 132506990739632) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 1204363) (lf 12282388631) (lf 8121147507) (lf 1204363)) (node (lf 1237015) (lf 576496490189815840) (lf 3350935) (lf 1237015)) (node (lf 12953329821) (lf 14698569875) (lf 128653464518686) (lf 12953329821)) (node (lf 495422350444281870) (lf 66528037642343) (lf 13825065027) (lf 495422350444281870))) (node (node (lf 10403045515) (lf 67623924883483) (lf 8255332443) (lf 10403045515)) (node (lf 50029859659787) (lf 58829979639883) (lf 113259361976336) (lf 50029859659787)) (node (lf 1482921) (lf 120410684874907) (lf 16107462768) (lf 1482921)) (node (lf 62126769446959) (lf 1941613) (lf 128657491050586) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 139104060407996) (lf 113809185431691)) (node (lf 8043618172539944263818) (lf 1663117) (lf 13825064984) (lf 8043618172539944263818)) (node (lf 1384489) (lf 16980353181) (lf 138550143057966) (lf 1384489)) (node (lf 8855301943827497320616) (lf 7449960527) (lf 16107110512) (lf 8855301943827497320616))) (node (node (lf 7600842271574514024582) (lf 7084401006900703232156) (lf 8658034753) (lf 7600842271574514024582)) (node (lf 720663361889681550) (lf 114363102445710) (lf 119857237147676) (lf 720663361889681550)) (node (lf 6862972516324592599178) (lf 827491) (lf 119859250413626) (lf 6862972516324592599178)) (node (lf 8929061900174174208146) (lf 1990771) (lf 8929061900174174208146) (lf 8929061900174174208146)))) (node (node (node (lf 9597689991) (lf 35737953558553) (lf 7986896951) (lf 9597689991)) (node (lf 30238650327047) (lf 869298094524989600) (lf 3244397) (lf 30238650327047)) (node (lf 352291) (lf 1728711) (lf 138549069316126) (lf 352291)) (node (lf 11879702699) (lf 1925227) (lf 16107044931) (lf 11879702699))) (node (node (lf 13624369291) (lf 549472143847800858) (lf 8255135803) (lf 13624369291)) (node (lf 120407194837147) (lf 13893197963) (lf 131951059927056) (lf 120407194837147)) (node (lf 56628540203047) (lf 120960977551514) (lf 16912769148) (lf 56628540203047)) (node (lf 35737416572945) (lf 16175177963) (lf 138553095848026) (lf 35737416572945))) (node (node (lf 113810124972175) (lf 106115557187741) (lf 1056863) (lf 113810124972175)) (node (lf 88521223397517) (lf 1941725) (lf 16107044888) (lf 88521223397517)) (node (lf 11879653513) (lf 6375989279) (lf 113261912113206) (lf 11879653513)) (node (lf 32439284424723) (lf 7449731119) (lf 16912449656) (lf 32439284424723))) (node (node (lf 7674638247921714299016) (lf 1581215) (lf 3293443) (lf 7674638247921714299016)) (node (lf 35736342749213) (lf 1712335) (lf 133051376877596) (lf 35736342749213)) (node (lf 7315267629) (lf 1892455) (lf 133053390143546) (lf 7315267629)) (node (lf 16443154611) (lf 134706483716307) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 66524816023593) (lf 576527280676700216) (lf 13355835527)) (node (lf 12282224791) (lf 811075) (lf 9663873040) (lf 12282224791)) (node (lf 1400995) (lf 14094483606) (lf 12482723875) (lf 1400995)) (node (lf 11879702671) (lf 130307900334283) (lf 119860592590926) (lf 11879702671))) (node (node (lf 25840603766799) (lf 103916399648939) (lf 4722929499901061333052) (lf 25840603766799)) (node (lf 120409073885339) (lf 129207314800843) (lf 10469212184) (lf 120409073885339)) (node (lf 127005875314855) (lf 1810651) (lf 11677491246) (lf 127005875314855)) (node (lf 132503030849705) (lf 15906726061) (lf 133056342933606) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 139100906021021) (lf 974959) (lf 96217938911367)) (node (lf 423355959239458838) (lf 4058644027621966921742) (lf 86871887822876) (lf 423355959239458838)) (node (lf 15637749897) (lf 14765654176) (lf 128655075131446) (lf 15637749897)) (node (lf 133602945179827) (lf 4722875450107657584688) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10403111059) (lf 1499311) (lf 3260709) (lf 10403111059)) (node (lf 18143888220177) (lf 14027448465) (lf 95668115193886) (lf 18143888220177)) (node (lf 12685025453) (lf 128108608643271) (lf 113262583201856) (lf 12685025453)) (node (lf 31339772698647) (lf 134156727894194) (lf 31339772698647) (lf 31339772698647))))) (node (node (node (node (lf 1138823) (lf 531455546046595094) (lf 139104664576181) (lf 1138823)) (node (lf 14161436819) (lf 576496490458316848) (lf 3162419) (lf 14161436819)) (node (lf 10805829777) (lf 16174948497) (lf 113260301500446) (lf 10805829777)) (node (lf 61026184060967) (lf 127558852591782) (lf 133053792796736) (lf 61026184060967))) (node (node (lf 11275411590) (lf 1531963) (lf 8389615707) (lf 11275411590)) (node (lf 50029859676187) (lf 15503777927) (lf 102264245534736) (lf 50029859676187)) (node (lf 1417379) (lf 4501428942383386017818) (lf 14631067738) (lf 1417379)) (node (lf 1450033) (lf 129758144512170) (lf 13825409102) (lf 1450033))) (node (node (lf 43432789794823) (lf 1548349) (lf 139104597410012) (lf 43432789794823)) (node (lf 120409073868939) (lf 1712331) (lf 12482723864) (lf 120409073868939)) (node (lf 8486285992611741450374) (lf 139103053766813) (lf 131953073193006) (lf 8486285992611741450374)) (node (lf 132504104607913) (lf 7584211023) (lf 15704457322) (lf 132504104607913))) (node (node (lf 7600842263877932630150) (lf 139101174472861) (lf 8658067569) (lf 7600842263877932630150)) (node (lf 88521357582479) (lf 114363102478534) (lf 105563585773596) (lf 88521357582479)) (node (lf 129205167055019) (lf 128658297348258) (lf 105565599039546) (lf 129205167055019)) (node (lf 133603213598867) (lf 132506990543024) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 1335435) (lf 12282290327) (lf 8121147495) (lf 1335435)) (node (lf 17044108140551) (lf 12953559217) (lf 3342667) (lf 17044108140551)) (node (lf 12953329809) (lf 16309182611) (lf 131951999451166) (lf 12953329809)) (node (lf 495422350444249102) (lf 132506789404841) (lf 14630469699) (lf 495422350444249102))) (node (node (lf 11476787339) (lf 270248416591036442) (lf 8255332411) (lf 11476787339)) (node (lf 50031738740763) (lf 12175328513094792527882) (lf 119856431841296) (lf 50031738740763)) (node (lf 1482925) (lf 120960977617098) (lf 16241279011) (lf 1482925)) (node (lf 62125695688721) (lf 68727060930667) (lf 131956025983066) (lf 62125695688721))) (node (node (lf 87420906365063) (lf 35738221977629) (lf 1056891) (lf 87420906365063)) (node (lf 8043618171440365453450) (lf 1810641) (lf 14630469656) (lf 8043618171440365453450)) (node (lf 11879653543) (lf 16980353181) (lf 102266795671606) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 7449960495) (lf 138554572243056) (lf 8855234388183685070992))) (node (node (lf 97317584773263) (lf 1581243) (lf 8657969217) (lf 97317584773263)) (node (lf 1318945) (lf 113813011087502) (lf 126454307012636) (lf 1318945)) (node (lf 8633859947400709554314) (lf 860261) (lf 126456320278586) (lf 8633859947400709554314)) (node (lf 3825639475) (lf 4501537042520553046098) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13355786375) (lf 66524816023607) (lf 7986798647) (lf 13355786375)) (node (lf 10671546515) (lf 581699) (lf 3252619) (lf 10671546515)) (node (lf 417827) (lf 1728663) (lf 11678277678) (lf 417827)) (node (lf 97318524510351) (lf 4501501009324950700106) (lf 16241279043) (lf 97318524510351))) (node (node (lf 13624500363) (lf 12685107379) (lf 2072701) (lf 13624500363)) (node (lf 120407060603027) (lf 15772377291) (lf 133050571571216) (lf 120407060603027)) (node (lf 88859811084653856798556166) (lf 120410617757850) (lf 100067235512366) (lf 88859811084653856798556166)) (node (lf 62126769446953) (lf 132507057873069) (lf 16241279077) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 139101174472891) (lf 1007735) (lf 113811198713999)) (node (lf 103914654638235) (lf 1810573) (lf 16241279000) (lf 103914654638235)) (node (lf 15637815465) (lf 1810641) (lf 119858981978166) (lf 15637815465)) (node (lf 63225878470707) (lf 1974385) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 7674638256168252850316) (lf 1532087) (lf 3178789) (lf 7674638256168252850316)) (node (lf 18144022437905) (lf 16174948559) (lf 10469965852) (lf 18144022437905)) (node (lf 11879686315) (lf 4353927054535982596166) (lf 12483231802) (lf 11879686315)) (node (lf 16443187381) (lf 134706483585203) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 66524816023577) (lf 576527280676601912) (lf 11208417415)) (node (lf 12282159239) (lf 1630279) (lf 85771570872336) (lf 12282159239)) (node (lf 1466531) (lf 1794139) (lf 12483584058) (lf 1466531)) (node (lf 11745452199) (lf 130307900334251) (lf 126457662455886) (lf 11745452199))) (node (node (lf 43432789811215) (lf 103916399648923) (lf 4722929499901061201980) (lf 43432789811215)) (node (lf 120407194820755) (lf 120410416439435) (lf 10603446296) (lf 120407194820755)) (node (lf 127005875364007) (lf 16980353243) (lf 113261375242286) (lf 127005875364007)) (node (lf 132504104607919) (lf 16980517101) (lf 15436021862) (lf 132504104607919))) (node (node (lf 113810124955783) (lf 106115557138589) (lf 974943) (lf 113810124955783)) (node (lf 423355959239458830) (lf 4058707078566841499662) (lf 10940022812) (lf 423355959239458830)) (node (lf 1400875) (lf 1859683) (lf 131953610063926) (lf 1400875)) (node (lf 133603213615283) (lf 132507057856689) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 12013723795) (lf 1499295) (lf 3309861) (lf 12013723795)) (node (lf 35736342732825) (lf 132505178595473) (lf 100066161770526) (lf 35736342732825)) (node (lf 15906250925) (lf 128108608413863) (lf 119859653066816) (lf 15906250925)) (node (lf 65424767508503) (lf 134156727763122) (lf 65424767508503) (lf 65424767508503))))) (node (node (node (node (lf 1204359) (lf 12416639155) (lf 16443654324) (lf 1204359)) (node (lf 7748434236364146507923) (lf 576496490458316832) (lf 3277107) (lf 7748434236364146507923)) (node (lf 12953329823) (lf 1728595) (lf 119857371365406) (lf 12953329823)) (node (lf 61026184060943) (lf 127008761233574) (lf 12885884992) (lf 61026184060943))) (node (node (lf 11275468937) (lf 67624059232299) (lf 8389615675) (lf 11275468937)) (node (lf 50031738724379) (lf 126457663250566) (lf 105562780467216) (lf 50031738724379)) (node (lf 1482915) (lf 121510733439179) (lf 15436374118) (lf 1482915)) (node (lf 35737416622121) (lf 129758144315562) (lf 138552290541646) (lf 35737416622121))) (node (node (lf 43433863667727) (lf 35738222026781) (lf 139104597409980) (lf 43433863667727)) (node (lf 6862900449933387776138) (lf 1810635) (lf 12885426200) (lf 6862900449933387776138)) (node (lf 8486322021408760414342) (lf 2072797) (lf 133052584837166) (lf 8486322021408760414342)) (node (lf 132504104607889) (lf 7584210991) (lf 138554169589866) (lf 132504104607889))) (node (node (lf 7600842271574581174410) (lf 139100905971869) (lf 8658067521) (lf 7600842271574581174410)) (node (lf 10805829775) (lf 936862535504150670) (lf 10469531676) (lf 10805829775)) (node (lf 129204361715851) (lf 133056343859362) (lf 12482797626) (lf 129204361715851)) (node (lf 6863008549520194945170) (lf 132506722107568) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 8121147447) (lf 1335443)) (node (lf 30238650343447) (lf 12953559201) (lf 3318163) (lf 30238650343447)) (node (lf 864779649745649808) (lf 133605361344659) (lf 133051511095326) (lf 864779649745649808)) (node (lf 495421800352890894) (lf 15638249640) (lf 15435874371) (lf 495421800352890894))) (node (node (lf 13624270987) (lf 549472143847866410) (lf 8255266907) (lf 13624270987)) (node (lf 87421711769747) (lf 14698537163) (lf 126453501706256) (lf 87421711769747)) (node (lf 98967590600866) (lf 990912328639266970) (lf 16241680498) (lf 98967590600866)) (node (lf 35737416605713) (lf 13429734148749317144620) (lf 133055537627226) (lf 35737416605713))) (node (node (lf 96216999387271) (lf 35738221912093) (lf 1056887) (lf 96216999387271)) (node (lf 1286173) (lf 1941713) (lf 15435874328) (lf 1286173)) (node (lf 15637749927) (lf 6376087631) (lf 105565330604086) (lf 15637749927)) (node (lf 1466419) (lf 7449927759) (lf 16241328242) (lf 1466419))) (node (node (lf 97317584773261) (lf 1581239) (lf 3162371) (lf 97317584773261)) (node (lf 18144022470681) (lf 1712209) (lf 128653330300956) (lf 18144022470681)) (node (lf 8633913990596238000266) (lf 893029) (lf 128655343566906) (lf 8633913990596238000266)) (node (lf 12416622771) (lf 4501537042520553046066) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 576527280676700264) (lf 10134610055)) (node (lf 12282159251) (lf 614467) (lf 3187075) (lf 12282159251)) (node (lf 811043) (lf 1630359) (lf 12214255651) (lf 811043)) (node (lf 11879702695) (lf 4501501009324950503466) (lf 983107) (lf 11879702695))) (node (node (lf 774704907479523466) (lf 12685107371) (lf 68727329366109) (lf 774704907479523466)) (node (lf 102814874558603) (lf 14698504331) (lf 9664659472) (lf 102814874558603)) (node (lf 127005338443943) (lf 1810525) (lf 102266258800686) (lf 127005338443943)) (node (lf 62126769446929) (lf 16980484331) (lf 128658296356966) (lf 62126769446929))) (node (node (lf 113810124955787) (lf 139100906021045) (lf 1007727) (lf 113810124955787)) (node (lf 8117414157133615939724) (lf 1062970472298791052) (lf 983064) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 1810593) (lf 12214640694) (lf 12416524425)) (node (lf 92487031301390908245950482) (lf 4722875450107926216752) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 7674638256168252833928) (lf 1532079) (lf 3195173) (lf 7674638256168252833928)) (node (lf 35736342749209) (lf 14027448465) (lf 138548935098396) (lf 35736342749209)) (node (lf 12684992683) (lf 4353927054535982596134) (lf 138550948364346) (lf 12684992683)) (node (lf 16443220149) (lf 133605898215603) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 94300641405253634983526424) (lf 576527280542384184) (lf 13355901063)) (node (lf 819742003734659206) (lf 15503843527) (lf 86871082516496) (lf 819742003734659206)) (node (lf 1859747) (lf 4501428942933745877066) (lf 12886237248) (lf 1859747)) (node (lf 11745452175) (lf 130307900137643) (lf 128656685744206) (lf 11745452175))) (node (node (lf 43433863553039) (lf 12550824107) (lf 4722929499900524331068) (lf 43433863553039)) (node (lf 120407194820747) (lf 129206509461643) (lf 1335320) (lf 120407194820747)) (node (lf 127005338427527) (lf 14832853149) (lf 119858445107246) (lf 127005338427527)) (node (lf 132503030849681) (lf 139104396091565) (lf 138553901154406) (lf 132503030849681))) (node (node (lf 113811198697607) (lf 139101174472885) (lf 909407) (lf 113811198697607)) (node (lf 423355959239426062) (lf 4058707078566841466894) (lf 95667980976156) (lf 423355959239426062)) (node (lf 58827831894059) (lf 63229100089443) (lf 133053121708086) (lf 58827831894059)) (node (lf 133602810945683) (lf 132506789224625) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 14161207443) (lf 1433759) (lf 3211559) (lf 14161207443)) (node (lf 35736342732817) (lf 1974481) (lf 102265185058846) (lf 35736342732817)) (node (lf 15906349229) (lf 127008828350631) (lf 126456722931776) (lf 15906349229)) (node (lf 65424633258023) (lf 133605831098546) (lf 65424633258023) (lf 65424633258023))))) (node (node (node (node (lf 1335431) (lf 12282388647) (lf 16913440948) (lf 1335431)) (node (lf 12080873621) (lf 576496490458251296) (lf 3211577) (lf 12080873621)) (node (lf 10805813393) (lf 16309248211) (lf 126454441230366) (lf 10805813393)) (node (lf 495422350444281894) (lf 1908841) (lf 138551351017536) (lf 495422350444281894))) (node (node (lf 2885787659) (lf 67624059232283) (lf 8255332459) (lf 2885787659)) (node (lf 50029859659795) (lf 1663051) (lf 9664225296) (lf 50029859659795)) (node (lf 1417385) (lf 121510733439131) (lf 15704809578) (lf 1417385)) (node (lf 35737416622097) (lf 129207784521898) (lf 126458467762266) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 68723839311931) (lf 139104597278908) (lf 96216999387275)) (node (lf 8043618172539944263826) (lf 1941707) (lf 548888) (lf 8043618172539944263826)) (node (lf 8486322024707295297670) (lf 1810589) (lf 11677925422) (lf 8486322024707295297670)) (node (lf 7084346957107568115856) (lf 7449960551) (lf 133057014022256) (lf 7084346957107568115856))) (node (node (lf 7600842271574581174406) (lf 139100905906333) (lf 8658034801) (lf 7600842271574581174406)) (node (lf 10671579279) (lf 114363102478478) (lf 113260167282716) (lf 10671579279)) (node (lf 129205167022219) (lf 133056612294818) (lf 113262180548666) (lf 129205167022219)) (node (lf 8929043885775664726162) (lf 1085497268139327664) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 7986896999) (lf 89070240874630)) (node (lf 30238650327059) (lf 12953460897) (lf 3309923) (lf 30238650327059)) (node (lf 319523) (lf 133055538421906) (lf 10604183582) (lf 319523)) (node (lf 97318524510375) (lf 16108036264) (lf 15704342595) (lf 97318524510375))) (node (node (lf 11476885643) (lf 549472143847866394) (lf 8255266875) (lf 11476885643)) (node (lf 87421711769739) (lf 15772278987) (lf 128652524994576) (lf 87421711769739)) (node (lf 1368103) (lf 120960977617050) (lf 1335416) (lf 1368103)) (node (lf 62126769446957) (lf 139104396091627) (lf 14630715482) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 68723839311901) (lf 1056879) (lf 113809185431687)) (node (lf 3394471143134332141580) (lf 1712269) (lf 15704342552) (lf 3394471143134332141580)) (node (lf 12416589993) (lf 6376087583) (lf 12214362166) (lf 12416589993)) (node (lf 32439284441139) (lf 7449927727) (lf 138554706460786) (lf 32439284441139))) (node (node (lf 7674566190327676371080) (lf 1581231) (lf 3285391) (lf 7674566190327676371080)) (node (lf 18144022470673) (lf 62127843434513) (lf 131951865233436) (lf 18144022470673)) (node (lf 3020251149) (lf 958565) (lf 131953878499386) (lf 3020251149)) (node (lf 12685058227) (lf 4501537041969656250418) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 66524816023605) (lf 4722911483303528562744) (lf 11208351879)) (node (lf 10671546503) (lf 680003) (lf 3219847) (lf 10671546503)) (node (lf 1368227) (lf 14161600663) (lf 12215148598) (lf 1368227)) (node (lf 97318524477583) (lf 4501501008774590709802) (lf 16912449603) (lf 97318524477583))) (node (node (lf 1171471) (lf 12685107355) (lf 4722929499901061333084) (lf 1171471)) (node (lf 120407060603019) (lf 15772246155) (lf 138548129792016) (lf 120407060603019)) (node (lf 100616656707719) (lf 68725718605853) (lf 105564793733166) (lf 100616656707719)) (node (lf 132503030849709) (lf 139104127639725) (lf 131956831289446) (lf 132503030849709))) (node (node (lf 113811198697611) (lf 139100906021037) (lf 1007711) (lf 113811198697611)) (node (lf 1302559) (lf 1695823) (lf 16912449560) (lf 1302559)) (node (lf 15637881001) (lf 1712289) (lf 126456051843126) (lf 15637881001)) (node (lf 92487031319405306755432466) (lf 4722875450107926020144) (lf 92487031319405306755432466) (lf 92487031319405306755432466))) (node (node (lf 3422740499) (lf 1532063) (lf 3227941) (lf 3422740499)) (node (lf 35736342749201) (lf 16174948559) (lf 10940039198) (lf 35736342749201)) (node (lf 15906218155) (lf 4353927053985891008550) (lf 12885450816) (lf 15906218155)) (node (lf 1499191) (lf 134156727894226) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13356032135) (lf 101717040857256) (lf 8389615731) (lf 13356032135)) (node (lf 1269787) (lf 13893165191) (lf 95667175669776) (lf 1269787)) (node (lf 10773348927599370633250) (lf 4501428942933745877018) (lf 1335363) (lf 10773348927599370633250)) (node (lf 11745419407) (lf 129207851638955) (lf 131955220676686) (lf 11745419407))) (node (node (lf 43432789794827) (lf 12550824091) (lf 139104664527069) (lf 43432789794827)) (node (lf 120409073901723) (lf 129207314768011) (lf 11677319192) (lf 120409073901723)) (node (lf 127005875298439) (lf 16980353243) (lf 126455514972206) (lf 127005875298439)) (node (lf 106114751766673) (lf 7584211051) (lf 131957099724906) (lf 106114751766673))) (node (node (lf 113811198828687) (lf 106115557073053) (lf 576527830432464990) (lf 113811198828687)) (node (lf 88521357615247) (lf 4058707078016750108686) (lf 100066027552796) (lf 88521357615247)) (node (lf 58827831861259) (lf 106994141370980030466244642) (lf 12214796342) (lf 58827831861259)) (node (lf 133603213631667) (lf 132506990739664) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 12013756563) (lf 864793395251757214) (lf 3309867) (lf 12013756563)) (node (lf 35736342700049) (lf 1712273) (lf 105563719991326) (lf 35736342700049)) (node (lf 1433647) (lf 127558852821190) (lf 128655746220096) (lf 1433647)) (node (lf 531455546046693414) (lf 2007157) (lf 531455546046693414) (lf 531455546046693414))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x174e0d581b50a6d 0x174c24f81a90949 0xf041e1859a8ba7 0xdce20583728bab) (w 0x175e2db83c50a7d 0x175c1e083cf0a85 0x176601c81888baf 0xdda2edc1a70511)) (q (w 0x2ac06c45dd8262 0x178617a82e68bbf 0x105a2f1c1b50511 0xd841bf45e58426) (w 0xe2420584148bcf 0x17ae10d82888bd3 0x117a2f6c1b507b1 0xf0422f45ef8862))) (q (q (w 0x7fa2f9c40b0be3 0xae419545f58426 0x17e60a6838e8bef 0xba22fdc40d082d) (w 0x4c40c345fd8586 0x18060d482888bff 0x15a2301c3870829 0x16da302c42d085e)) (q (w 0x36a303c3bf078e 0x17f417546098156 0x102c20685568c17 0x157c20985ba8c1b) (w 0x5740c4460d8c1a 0x46c0f1800e8c1f 0x184e17c82e88c23 0x75423984950905)))) (q (q (q (w 0x91c14141d5823e 0x18560f984068907 0x118430bc3890835 0x23406e46198816) (w 0x7b60f681e48c37 0x161a30ec2470509 0xf7a30fc57b0676 0xb0c1ac4621875e)) (q (w 0x9442ba46238662 0x9642b142518b0e 0x13e2128c25104c6 0x3a312c27104de) (w 0x15d2313c0b3016e 0x3a314c5690846 0x14c400745238a46 0x18b628e800e8c57))) (q (q (w 0xb8a28dc51b001d 0xab4198462f853a 0xcec3114631867e 0x32400480c68c67) (w 0x3261788578818f 0x18d605d80bd001d 0xd6431bc2c30655 0x10342a846398676)) (q (w 0x145c007463b8b46 0x18f620f843a8a2f 0x11e40eb846f0909 0x11be298812c83af) (w 0x11e627d840d0a1d 0x121628583c30a05 0x18b2298c2bb0661 0xe9231fc57900aa))))) (q (q (q (q (w 0x10242c1464182c6 0x10342c246438b0a 0xd841d146458a9a 0x192623085108c8f) (w 0x192e23284610b09 0x19362d282f70b95 0x193e233846b0b09 0xe0a328c3bb07c5)) (q (w 0x14da329c1350716 0xb4030465588d2 0xb8a32bc2e905c6 0x16a232cc359058a) (w 0x1816302856d0862 0x13e232cc2f10cb1 0xcaa32dc53b06a2 0xefc284465d8576))) (q (q (w 0xf34281465f8a16 0xf2428446618a0e 0x91427a46638a06 0x9142754665848e) (w 0x9142b846678ad6 0x93c2a4466989e2 0xf442bc466b89ba 0x16ba337c5370cdb)) (q (w 0x168a338c50f069e 0x3a339c50f06a2 0x148400746758a26 0x50e08b81428a43) (w 0x16fa33bc38d07c1 0x13aa33cc3c70782 0x19ee2b585070142 0x19f62df83cb0a85)))) (q (q (q (w 0x19f41e283bf0a81 0xc41d283668cfb 0x5d40be83a48cff 0x1a06200841882fb) (w 0xa12341c2a105d1 0x5741184685849e 0x176a344c2490d0f 0x74c117468b88a2)) (q (w 0x53e0a781c68d1b 0x1a3e2a981310b4d 0x1a4604b8093001d 0x1a4e22e815d0319) (w 0x4239849508d9 0x1004287446d823e 0x170c109857e88e7 0x11ce2398510892b))) (q (q (w 0x117434ac1a70311 0x1a661d5843c8d2f 0xf5a34dc01d05d1 0x114430e469d85da) (w 0x1a8612182848d3f 0x1352351c1a30511 0x151a352c2110426 0xcba353c57302ba)) (q (w 0x85420c46a9817e 0x189c02e81688d57 0x3a356c02b0172 0xd92357c01500f2) (w 0xc41d34365823a 0xae417546b1805e 0xac01683a68d67 0x1ade10982888d6b)))))) (q (q (q (q (q (w 0xb6235cc3af0745 0x91414242d985de 0x1af60d483d68d77 0x110a35fc1d303fd) (w 0x84c27f46c1875e 0xfbe0e983ee8d87 0xcaa362c3a907ad 0xc2419946c7867e)) (q (w 0x23410046c98182 0x802366c2150d97 0x4c434946cf83a6 0x1b4e060832e8da3) (w 0x1b5622481f50885 0x19d236bc2130d15 0xcca36cc05b00be 0x11442f146db8572))) (q (q (w 0x150c0d384b08bc7 0x1b7e0bf81a90dbb 0x185a36ec5d30db9 0xf5a30bc45b08a2) (w 0x8542c246e18ba6 0xea422485868dc7 0x8c41ca82430492 0xd3c156857a872b)) (q (w 0x1b9e13d86e589fe 0x1ba61a8827b09fd 0x1b9e37386eb8af2 0x1bac00f801705d6) (w 0x1bb618383328dd7 0xbaa377c3ab07ad 0xce419846f1853a 0x1bd601482e68de7)))) (q (q (q (w 0xc2431680c90de6 0xce432e46f78af2 0x1be619c832a8cbb 0x13fc1a7857b0dee) (w 0x1b9c37586e904f6 0x1ba612484e28dcf 0xc62375c2d70191 0xcca37dc01b003e)) (q (w 0x15ec27f86fb0c6a 0x1bf602f82e68667 0x13fc1a786f90af5 0x1b9c28e81470dfa) (w 0xb9237fc6eb0c5e 0x1bfc380c017003e 0xd3419946eb8dd6 0x1474375857906a2))) (q (q (w 0x15e402d863e8667 0x1bf41a784fe8c7f 0x1c0437b81470af6 0x14742bc80c90c5e) (w 0x158a375c3330dce 0xce419880bf0d7e 0x116c2628585042a 0x13fc373854d025e)) (q (w 0x15ec183858306a2 0xcce19986eb069a 0xa740a3827d0dc9 0x7c19986e70a3a) (w 0x1bae1aa832e8dcb 0x1bac18482b50c59 0x147400f863501d2 0x1bdc15a86908def))))) (q (q (q (q (w 0xd441a684ff0af6 0xccc28e86e50af2 0x7c17082a48dcb 0x160416c84a4803f) (w 0xb1c1ac83df0206 0x7c1bd82c3058a 0xb842bc835109fe 0x117414d86e5006e)) (q (w 0x15e200fc333054e 0x13fc1a882d9855a 0xccc18483190126 0xd9c1bf437b803e) (w 0xc640a6830b055e 0x13fc02f86910282 0x15ec1a6834f0af2 0x3c00f86e706f6))) (q (q (w 0x1b9628e8333005a 0x1474372819f028d 0x32417441478dce 0x15ec1a685790dcb) (w 0x3c0a3801f06f6 0xb5c372437b8a3a 0x51e0a3801f803e 0xdec1a682b50af5)) (q (w 0x51c2bc437b8666 0x5c00f414786f6 0xf4349401f828e 0x12942b185370afe) (w 0x40c13b827d0566 0x4bc37d832901d2 0x51c00d80170666 0xd342bd835109fe)))) (q (q (q (w 0xe5200fc01f0af2 0xe320a3c45d08ae 0xcce1ef83e302a6 0xa9c2bf82c5028d) (w 0xdee2718563013e 0xacc2bc834d0af5 0x9f40634395855e 0x5e413446e5855a)) (q (w 0xd4413e84fe8dcf 0x57429b86e50af2 0x158c1ca857f06f6 0x1b9614f831886f7) (w 0x189e28e83290c4e 0x13fc37bc10106b1 0x15ec1a782c50586 0x13fc1a885788df7))) (q (q (w 0x189e37d80b10c4e 0xb041a880bf09fd 0x18b2160c0310af2 0xc419480c10dca) (w 0xd3c13b84fe8df7 0xdec16086fb0af6 0x15f2160c3950c4e 0x15fc1b386d1070a)) (q (w 0xc1c01e8311072a 0x1bac2b185370a9a 0x9dc13e827b094a 0x13fc2bd80e90206) (w 0x7c28e8351069a 0xb6616c837b8582 0x2942bf815d028d 0x14dc27182c5055e))))))) (q (q (q (q (q (q (w 0x9dc13e81010ac6 0x15ec1a784ff01d2 0xb041bd857905b2 0x39432c4147854e) (w 0x51c1a784ff05c2 0x882160c2ad0af6 0x3941ac42d9824e 0x51c18c83250586)) (q (w 0xd342bd835109fe 0xcba170c2c10af2 0x18d40078309058a 0xb428e82e10032) (w 0x15ec1a884ff028e 0x51e1608579069a 0x15fa160c3a9086d 0x15f41b286d1074e))) (q (q (w 0x49c1c1803d02d2 0x940ac85370a9a 0x842b1827d04f6 0x3a405e8635017e) (w 0xbfc1a884a509fe 0x7c28e83570192 0x384198401f828e 0x15e41a884ff028e)) (q (w 0x51c00f82e506b2 0xd441718578803f 0x7c1ac80e509fe 0xcc2170c307028e) (w 0xd4427f814701ce 0xc1c00f82e10192 0x324171401f8632 0xd34170c579028e)))) (q (q (q (w 0x15ea00fc01f0af6 0x7c170834d0672 0xc440a3832a803f 0xce4170c01f0af6) (w 0x39417343258af6 0xd342bc814706b2 0xdee192834f09fe 0x5741ad83a30afd)) (q (w 0x116c0c6837702b6 0xdc09882d108ba 0x9ec17385630a9a 0x14dc00f829b04ee) (w 0x15f41a784ff0dfa 0xc941a685790c5e 0x32400fc37b028e 0xc9601e8188828f))) (q (q (w 0xb2c0a3834d05c1 0xab4172401f803e 0x1e4316801d0192 0xcbc2bc851d0d5e) (w 0x147434884ff06a2 0xcba00ec339003e 0xc419541478672 0xce400e82e1828e)) (q (w 0x74189801e803b 0xdee1c483d4803b 0x15e418a82b105c9 0xd3431f851d0d22) (w 0x15ec1a784ff0126 0xd34064801f003a 0x183a00ec01d0af6 0xbdc171401f88ba))))) (q (q (q (q (w 0xe5625e800e8193 0xfec1eac3ff0831 0x73c0e8846c886f 0x7460fa8406839f) (w 0x11b62d1834d0b5d 0x1542090c121001d 0x132a25ec553069a 0xf5a28ec4c9069a)) (q (w 0x1144144462785de 0x10f619b843c8c6b 0x154074803105d5 0xcfc15983308c7f) (w 0x1abe12282868d23 0xb8a368c44b0509 0xcec22346eb8572 0x75e0eb811e8df7))) (q (q (w 0x1bfe03f823b0189 0x8ba380c1df07f9 0xbfc1ac4703848e 0x117a383c10b0e0b) (w 0x119434247098812 0x1c2e23482848d0b 0xf82386c3ff0829 0xeac1c9470f8386)) (q (w 0x8a388c421077e 0x2ac19040138026 0xaa405183208e27 0xec06d4715885a) (w 0x1c6605080d88e2f 0x1c6e24c80ef0971 0x1d403980110045 0x1c7614e83188023)))) (q (q (q (w 0x1c7e17480170cad 0x117a37ac0310de9 0xed41d047218816 0x14f2392c2af0e47) (w 0x107c2118545060e 0x1ca601d80dc8e4f 0xebc2a4472b893e 0x1cb623384610a86)) (q (w 0x4e609c838b0701 0x150a397c42508bd 0xe241b945e98bd2 0x14fc2a185d706e7) (w 0x1cce1a6845e8e63 0x184239ac42308bd 0x9dc27c461182ce 0x17a62f4853e8e6f))) (q (q (w 0x1ce6173801905c5 0x1b9414f801505d5 0x1cf617b87388e77 0x106a39fc3730a8d) (w 0x19ac3854741842a 0x1d1607583588e87 0x1846015861102d1 0xe9c39fc35b0e7d)) (q (w 0x14fc2a185130c22 0x1cfc1fe46118bae 0xb9c39c829b0c22 0x175c29f854305c6) (w 0x1cfe39085468c23 0x175c29f854308c6 0x14ec1a685490846 0xec416683b90c22)))))) (q (q (q (q (q (w 0x14f2308c2c7076a 0xb4416386110656 0xff40f884068c23 0x1d261b0874787ee) (w 0x14ca308c3b50c22 0xc44171474b8e82 0x1d34399853a8e9b 0x102c18387270a7a)) (q (w 0xb342a4853f0bae 0x1cb430882c7076a 0xa9c18e47278a8e 0x1c9e1d887268e5b) (w 0xe12399c2a10709 0x18422fcc37f0bf2 0x1c9c1b085f90622 0x85425f46118762))) (q (q (w 0x23406c47278a66 0x1be615986f88e9f 0x41c24f47518a7a 0x1d4e17682ef06b2) (w 0x1d56211834f08bd 0x1d1c1ad87310a8d 0x1d5427c47318866 0x1d562a3840b08ce)) (q (w 0xc643aa80990e95 0x119c2eb87310536 0x150c2a383890816 0x1cc625f87510a7e) (w 0x110a3a5c0fb0509 0x119c30883450e1a 0x150c2a383890816 0x1c3639885490a7e)))) (q (q (q (w 0xe2420584670829 0x1d4617e83328e63 0xb6a386c70d0c22 0x1cdc29a47558076) (w 0x1c4e21887128e6f 0x1cde05180a50e6d 0x5a23abc3450885 0x1d1a3acc23902ea)) (q (w 0x1d64162875b8892 0xd841fe83a10066 0x144c308870d0c8e 0x1c3610d870a8a27) (w 0x151a3aec2110511 0x4741b1475f88ce 0x7a608d81e886c7 0xd9a0a0c1170281))) (q (q (w 0x46c0f34367823a 0x5a608c816883cf 0x5aa0b6c11902d9 0x45c0a2416b8232) (w 0x79608d81e4828b 0x1b720f6c11b03d9 0x15436c46dd8502 0x1d6608d87588db3)) (q (w 0xaaa088c11102c1 0xdb41d64161852a 0x4ce08781328557 0x177a1afc11506bd) (w 0x44c0ea43ad869e 0x177e08c86ac83ab 0x19fa344c4250d11 0x1094381467f823a))))) (q (q (q (q (w 0x1c0e1a887168d5b 0x47a000c4710001 0x11dc08f447188ea 0x47e23d811e88eb) (w 0x11d2238c49708e1 0x123400044758926 0x11de24484808003 0x3a08bc117001d)) (q (w 0x4740074125824a 0x46608c800e823b 0x3a08dc11b001d 0x147c00741238246) (w 0x120627b800e88f7 0x3a244c525001d 0x14a4007448d8a5a 0x125e26d800e8927))) (q (q (w 0x3a26dc52f001d 0x1c096400f8a4e 0x2e005812c800f 0xd7a006c00d0259) (w 0x120a096c3690532 0x10342fa435f88ca 0x120e1a7871286d3 0x14fa27bc02f0cfd)) (q (w 0x1d5c2a484230e7e 0x17a42a3451f8c22 0xfc41d082c30666 0x1496289861107fe) (w 0x1ce4173802b0ce9 0xbf429d82af074a 0x149e29f85d7079a 0xc2c29385250a3d)))) (q (q (q (w 0xb9a28fc6110a26 0x13e417882af0db2 0x147c1a6834f0a76 0x150a28fc5130616) (w 0x184428f875f0ea2 0x147e28983070a7a 0xe14095813f03c9 0x46c11e82a302d2)) (q (w 0x1c9c2fd45258106 0xe141c3813f0a66 0xc2c188811906fe 0x14941fc83ff0a8e) (w 0xe8428986470066 0x144e28f861106c2 0x149e04182a30235 0xf8c2a3828f0ca9))) (q (q (w 0xd64289875f0a86 0xd841d082c3058a 0x117a289c51f0c22 0x144c2a0842d078e) (w 0x144c1b183f68a3f 0x147e205851e8a53 0x14f41a686590a75 0x147e29e83110a3e)) (q (w 0xba2296c42d08bd 0x14ec297c4f90db2 0xd5c296834d069e 0xfe4041851f0622) (w 0x144c2a083c706c6 0x14a429f840b0a7a 0xb441f1451f8a8e 0x150c1dd87568a53)))))))) (q (q (q (q (q (q (q (w 0x151c23084670a92 0xbf42f4451f8a3e 0x17ee1dd83328beb 0xd8c3a385f50bd2) (w 0x147c2a383ff0a26 0x19fe12382868cab 0x14ec18583110a5d 0x17d4296834d069e)) (q (w 0x14fc1e385470816 0xffc28985410a7a 0x1d4228fc51f0caa 0x15242a1852d8776) (w 0x147c2a3846108ce 0x14dc38684be8a3f 0x8ec06980c5020a 0x151c3a384490486))) (q (q (w 0xd6407583fd00fe 0xcac15a82c70586 0xc1c19c8363028e 0x150a28fc51f0a26) (w 0x117a297c2fd0ebe 0xf2422f453f8cfa 0x195606d84f88beb 0x150a389c21b0509)) (q (w 0x10f238bc5410e22 0x17d42a047278492 0x1cfe19b87148beb 0x174c313475f89ba) (w 0x1cdc1904627893e 0x189e08386268e6f 0x10cc26e866b0879 0x174c2f5443d8a6e)))) (q (q (q (w 0x14dc21e8107097e 0x1d5221ec0eb0a8e 0x41c1ac45eb85de 0x1d8e1a382ff0ec3) (w 0x14d413b875f09f1 0x33621680cd0e4e 0xb6c01d86250dc1 0xd1c3a98763093e)) (q (w 0x19f415480cd09ba 0x144c2a085430756 0x1b86178862e819b 0x10f239bc3370e6d) (w 0xd6439b84dd0212 0xbc437082a7058a 0x10b428f80cd0a76 0x144c2a085430756))) (q (q (w 0xaa4317853a819b 0x187429a443d854e 0x1d4e35183e28dc3 0xf8a3afc40d08bd) (w 0xb1c32c8765851e 0xf2429d862f053a 0x10b413685330ebe 0x1d8c395476785fa)) (q (w 0x1cdc31784dd0a76 0x10b40468753058e 0x3d410d82fd087a 0x14cc13986e08e57) (w 0x1b8610d80f50e56 0xb1c32c80eb0ea5 0xf2429d862f053a 0x9ec299840d08be))))) (q (q (q (q (w 0x14dc10d86e109f2 0x10b42a384bf0ece 0xbf428f85130a82 0x1d5431240cd819a) (w 0xa1a370c53b093e 0x1b8429b85d301fe 0x14ec12182a9097e 0x127c22485430cfa)) (q (w 0xbfc16682fd05e2 0xd14289854105da 0x1122370c0cd0a92 0x18bc163872b851a) (w 0x1cae1dd872a8e6f 0x14ec1e485eb0a86 0x1c1c27c849f0e6e 0xd141ac843d020a))) (q (q (w 0x1a863508448887b 0x1a8229ac6bb0a69 0x14dc10d835901d6 0x144c2a0851f087a) (w 0xd1437084bf0a8e 0x14d239bc0cd0a92 0x13743af853304e6 0xb1c317853b0c4e)) (q (w 0x3ac21687370752 0x10f429b821b06b2 0x12fc2a385410a3e 0x3342a483450dc2) (w 0x14d6289867d0a86 0x86c29a83bb0d41 0x3ac25f843d0a6e 0x15042a386e106b2)))) (q (q (q (w 0x15241a2851f0a26 0x91c38940cd819a 0x14d61298448887b 0xcaa313c42f08bd) (w 0x1b8616186a1860e 0x33429e87138672 0x17ac3b285428e6f 0xab4163853b0792)) (q (w 0x13e4183832b054e 0x15043838105093e 0x1d5619c83590a26 0x11241c58179038d) (w 0x1d9e1dd83df07c6 0x19d238bc7530e2d 0x1c5a3b4c0950136 0x3ac2a4874706b6))) (q (q (w 0x90c38547178a6e 0xa9c16387170892 0xc1c25f832b0436 0xd6407587550a6e) (w 0x33429e83390a26 0xc62066c7370a8e 0x1b6404985138616 0x13e4178829d05d2)) (q (w 0x14f41a6834f0a76 0x1cde15183188e2f 0x196c05d8675012e 0x51c19582b5055a) (w 0x33438b8339060e 0x11842a340cd8a3e 0x3341a2851f8a92 0x150c1dd87648e2f)))))) (q (q (q (q (q (w 0x11a423385490a6e 0x14bc1ac854708c2 0xfaa066c717019a 0x10a422f435d86ba) (w 0xf0c22f43eb8812 0x1c5e12c84468a5f 0x17a23aac7090a8d 0x102434047658802)) (q (w 0x28c06d476b8436 0x41427c84dd0076 0xcc23b6c0eb0212 0x109c29f476f8572) (w 0x107c38447718a82 0x1dd6204852e8ee7 0xca437a87390ce9 0x19d6123870a8653))) (q (q (w 0x93c38647778436 0x14be29785428ef3 0x1dee0518337063d 0x10123bec1f50891) (w 0x6418c41f583ea 0x150c30183de8eff 0xb4416583eb0786 0x150a301c4010812)) (q (w 0x10a41ac82fd0eea 0x3342a2853b0c06 0xeec29f46038a8e 0x15142a38409076a) (w 0x7d4224453f819a 0x10a429f41f58886 0x3340fa80cd0a8a 0x14f43018549068a)))) (q (q (q (w 0x180e16283a08a7f 0x11223bac34b0891 0x1244155478182f2 0x12461b083a08557) (w 0x1e0e0ec840307f1 0x1e161d882b30741 0x5a239bc09b0e6d 0xbc1d3478782ea)) (q (w 0x8dc22447898662 0x5dc019816a8f17 0x1e36162849082d7 0xd6211dc23b0891) (w 0x5cc01a478f85fa 0xe8427b80d100da 0xcc416a83a507c6 0x1e3c17e82b30762))) (q (q (w 0x107c204852f006b 0x17d42a385490a8a 0x15242a2841f0812 0x19ac31e406d8a8e) (w 0x14dc0368335067a 0x151c2a485450802 0x15041d8875280db 0x1dcc25f83c90436)) (q (w 0x15243c780eb06ae 0x102429b852f0a8e 0x151c2a48545083e 0xb561aa853e81a3) (w 0x33403680d105ae 0x102401a85f480db 0x151c2a48545083e 0xd43b6853c806b))))) (q (q (q (q (w 0x1b43c78707093e 0xd419c82d4806b 0x102420f852f05ae 0x3342a485470a8a) (w 0x1b616681f4806b 0x7d41da83bb0ee1 0x151c2a28409006a 0xb561dd81f481a3)) (q (w 0x33401a834501a1 0x34615482da806b 0xe8224fc6dd0511 0xeec221452f85a2) (w 0x15061d883a08a7f 0xe9c1dc802f02d1 0xec41ef43b98742 0xedc0be84488beb))) (q (q (w 0x19ae059832e82fb 0x1e2a391c2b30e45 0x11223b6c691076a 0x1dce1db877184ce) (w 0x17d23c5c0ab0e05 0xc341fe45f585fa 0xb44163832a8f23 0x1e561de84448f27)) (q (w 0x5a23cbc29d06fd 0x1b6432a4799846a 0x5dc0b44655806e 0x1e6e1a083308db3) (w 0xb9a3cec3b503e9 0xaf41d3802b8056 0x150615785408f3f 0x18f2194c0810651)))) (q (q (q (w 0x5c0a0463d8802 0x1e8e15e82e68f43 0xf7a2f0c2af0bc1 0xabc17147a5858e) (w 0x1ea60f781e48f4f 0x1c3a3d5c2c70665 0x100420a470f8716 0x1ebe09f87328f5b)) (q (w 0xe0a335c30d0cd5 0x2ec27c47b18296 0xdc04f865501b6 0x1ece0a581408cab) (w 0xab431883290655 0x1ed606685448653 0x42429b876b0a8d 0x1ed41788359097e))) (q (q (w 0xd1c2a480350a76 0xb8c15783668ed7 0xccc3b247b78bf2 0x14ec178829d0a8e) (w 0x19641688765806a 0xd429d82f106b2 0xa743db47b98a92 0xd429d82f10bd2)) (q (w 0x38c38e45e98a8e 0xe14182806b0e3e 0x1eac1b3872d07c6 0xba417182af058e) (w 0x38c160876481c7 0xbc42a384010bd2 0x107c1f480350a76 0x13742a4853d066e))))))) (q (q (q (q (q (q (w 0xcb2071c7b90ed6 0xb9c07583110caa 0xce4156835905c6 0x38c01a853b05e2) (w 0xd143ce40e38f6a 0x1d52196c0e30583 0x14f4196867d0852 0xd1416a432d8a8a)) (q (w 0x33419680e309bb 0xcb419d8328865b 0xd429d82f101c6 0x1b2a071c51f006b) (w 0x100c223432983a6 0x147e2018444865b 0xb522f4c2d107bd 0x119c2a180e3019a))) (q (q (w 0x38c1a280350a8e 0x38e1b085f8806b 0x15422a1c42d0ab1 0x183232ac5590792) (w 0x2b428b472d853a 0x1d560ad8188815b 0xe9a3b2c21b0abd 0x93c2b0476b86c2)) (q (w 0x1ed614f860a8f3b 0x2b2377c3bf0ddd 0x10942a540ad815e 0x1a662108698815f) (w 0xa1a3dbc0450311 0x2a400047b98352 0xc0432840a7814e 0xd143ce84de8153)))) (q (q (q (w 0x6541c14651868e 0x5c0cb87b2832b 0xb1c0cc83e28f3b 0xf2c29982e305d2) (w 0xf242a883bf0ab6 0x64429947b38ab2 0x1ef61d887b28f77 0x157422c844f0f59)) (q (w 0x157c3de83df070e 0x15441e887ba8f7f 0xb5416282e3074a 0x1ef41f187bf0ac2) (w 0xcfc16a47bb8f66 0x15443d387b28f7b 0x14ca3dfc557079a 0x191c2a8818f07a2))) (q (q (w 0xe141d8854107c6 0x1ecc3dd87bf06c2 0xf0c3d38550831f 0x63e3d9818f0ab6) (w 0x156a3d9c27d09f5 0x1eee0c783c305fa 0x63a3dfc1a70cfd 0x63e3dd855105e2)) (q (w 0x15823ddc05705d5 0x7bc22347c18cfe 0x1f0e0c883e283df 0x14cc17983b1074a) (w 0x155c1e083cf0ab6 0x1f160c7829d055e 0x1f1e19880810655 0x155a3e4c265088d))))) (q (q (q (q (w 0x1f142ac83c7053a 0x6441f047c5831e 0x1f2e1d083a506f2 0x191c07b81f50f81) (w 0x68c0de81910942 0x155c1e48559089e 0x13ec1e1855b079a 0x152c137854d04fa)) (q (w 0x15441e8853304ea 0xb0c1f147c18f8a 0x15441e1855b0f82 0xf4429987cb0f8a) (w 0xf342ab83c30ab6 0x1f142a883c90ab2 0x63c3e582c5031e 0xf342ab83c90ab2))) (q (q (w 0xf0c2ad83d10a66 0x156c1d887c50aa2 0x15441e483c30ab2 0x17c174418f8f8a) (w 0x1d40ac80108f83 0x5e40bd84488023 0x5160a6814480eb 0x1a220acc17907c5)) (q (w 0xaa41904179814a 0x28c1a780da8f8b 0x5560aa80248f97 0x1f3614f804f05d1) (w 0x79a3e7c33f065d 0x5741cb47d183e2 0x1f56385801c8fa7 0x46a34bc15d0d2d)))) (q (q (q (w 0xb2c19847d780f6 0xfdc0f881e48fb3 0xa9418c47db87fa 0x1f7618383fc854b) (w 0xc1c1fb81f107f9 0x1f7c0f283fc8fbf 0x6d433f47e1860e 0xe140a681408fc7)) (q (w 0x3f4357414186fe 0x1abe07f85e286ff 0x1f960d380ff0c69 0x1a0a1cbc2a7072d) (w 0xc240a347e780b6 0xe9c36c83a08fd3 0x1fae14e83848db3 0xb9a3f6c2710039))) (q (q (w 0xa740a047ef8fb2 0x1fce15c83a68fe3 0x18623fac1a90eb9 0x17f437846198436) (w 0xc4430545fd853a 0x1fde14e83828c17 0x1fa23fcc2470a35 0x641c247e98176)) (q (w 0x6a40c44019802e 0x1d563aa83a48ff7 0xd623fec24f0e15 0x114434047ff868e) (w 0x116c1ae480188b6 0x914385435d88ae 0xe8c16383a69007 0x11ac17785ec900b)))))) (q (q (q (q (q (w 0x118c39745ed8786 0xf4022849c900f 0x140c01c84a89013 0xbbc1ec48099012) (w 0x203602280dc9017 0x203e231824f0f71 0x13ba379c2b30de5 0x20462b7850b0142)) (q (w 0x15e2409c46b0b95 0x11427f48158352 0x1c24648178af2 0x1c28d48198016) (w 0xc3a40dc00d0016 0x2c2404327864e 0x1a6240ec00d000e 0x18b240fc24f066e))) (q (q (w 0x2086003800b001a 0xf92411c61507f1 0xe12412c3e1059a 0xebc1f0482786c2) (w 0x6e40db881c9053 0xafc05b83309057 0xf661e283d8905b 0x20be024804f0901)) (q (w 0x144421183390a09 0x6a41bd4831868a 0x10a42824833879e 0x1df436048358a1a) (w 0xd14224477d875e 0x5661de8158906f 0x111241cc0310189 0x2e41974445875e)))) (q (q (q (w 0x55e0ab838e9077 0x12141e0871d0a0d 0xd342f7483d8a16 0x143c233829d0a06) (w 0x20fc0a38504907f 0xe041c5850b107a 0xd8440e8169026a 0x1d6a41ec4fd0066)) (q (w 0x11e441e81750f1a 0x7740f0807f00f6 0x1ee1ce83610106 0xcc03d82a30901) (w 0x1e34293875a80f7 0xe741b0807b0472 0xc2c240407b8066 0x1ec1fe82a30473))) (q (q (w 0xd8440283610066 0x149e188874680f7 0xd8403d8491076a 0x1d6e1d8838e80f7) (w 0xe140a680330922 0x20f603d85e706c2 0x76c240813d02d1 0x20fe1fb83f90106)) (q (w 0xd841c2814d0eb5 0x5a2420c07b0bce 0x13fa421c13b04e6 0xe1c0b4826b0bca) (w 0x144423083ff0bce 0x210c23c84fb0a1e 0x20f4095883f0806 0x17961b0807b070a))))) (q (q (q (q (w 0x1d1c2f2813d0471 0xe14095883f0806 0x8e641e807b06c2 0xf8a2f2c40707f1) (w 0x20740b9838f05fa 0xe140a688410472 0x201403d85e706c2 0x9e40a1407b86c2)) (q (w 0x20f615c82e68473 0x20fe27e84250a21 0x1432420c2f105cd 0x211e283884580f6) (w 0xf5a424c40b0812 0x3b43a743d7836a 0x11de23b848a8e9f 0x122e139827b09f9))) (q (q (w 0x11223e4c4030f91 0xcf4311484b876a 0xb0c16683a4909b 0x21461788358909f) (w 0x117a344c0a10d11 0x1142a8485388c2 0x215e1e5845e90ab 0x20da307c3cb0c1d)) (q (w 0xce425e4859859a 0x2176081835890b7 0x20ba193c081064d 0x119433f482f80a2) (w 0x1bbe23186ee8cff 0x1a6231ec4610c79 0xd3438a469988c6 0x1dee1a7877a8e2b)))) (q (q (q (w 0x182239fc34d0e7d 0xf0c4054609869e 0x20ce23388329017 0x1f8a393c4250e4d) (w 0x118438447e388d6 0x17ae1a885ea8e13 0x83221dc4650875 0x11ac40f48439086)) (q (w 0x217e2348752903f 0x196032800300cd 0x1efa033c4230ef5 0x11ac3fa477b88ca) (w 0x1c2620f87088f7f 0x1db22f5c3c30bd5 0x11ac300476d867e 0x1dfe00a877e8feb))) (q (q (w 0x218600180050189 0xdca431c24f0875 0xae43f743738782 0x219e124863c90cb) (w 0xe8c1d0803302d1 0xcc0b9816890d3 0x1202435c6470922 0x136a436c05d00ae)) (q (w 0x21be003800b001a 0x1e52438c3370c79 0xbbc3774405880a 0x2c006811c8f2b) (w 0x3408b4873800e 0x172c20085c690eb 0x13cc19b85ae90ef 0x21ee19b869890f3))))))))) (q (q (q (q (q (q (q (q (w 0xcc21fbc30707ed 0x93c34c487d8172 0x21fe15e83a68d33 0xe24281880b0939) (w 0x22060d5849c9017 0x1422441c3c10a0d 0x221e286888580f6 0x1bb2444c41f0842)) (q (w 0x133a445c02f0066 0x6ac261801f0eaa 0x144268849904ee 0x11741738333006e) (w 0x12ec37e84bf0c5e 0x147416282d1069e 0x7e19c83530996 0xe52446c40110c5))) (q (q (w 0x223e003800b001a 0x340058007001d 0x3400381189123 0x2c00385209127) (w 0x4c42a84895801a 0xf2c2da48978b36 0x2842744899879e 0x227606d86091137)) (q (w 0x1a320c5c0390315 0x2ac44d468d8856 0x227e15484829137 0x228621584270ad9) (w 0x228e0e984110401 0x22962a5815d0ab1 0x229e05280ab09b1 0x22a61a6834f0a05)))) (q (q (q (w 0x1542455c0a309c1 0x2062068c55901a2 0xe43074819801a 0x22be17d83e4915b) (w 0xb7a458c307028d 0x2843a748b386a2 0x84407a8284916b 0x1b7c2e98580916f)) (q (w 0xd7c40982828ba7 0xf441e5859c9027 0x11ac23485c89173 0xb6609582d89177) (w 0x1cca45ec0370c11 0xa9c2414733827a 0x1dbe05c876e8907 0x1b4a45fc7c70239))) (q (q (w 0x13c34146d3861a 0x1a0e15c87c6809f 0xb9a460c2b90e71 0x231602488c38576) (w 0x1cf2463c1a30cfd 0x68c1af48c98572 0x91c23282849197 0xaae23a82aa919b)) (q (w 0xe9223ac30307c5 0x23461d888cf855e 0x234e1d882b30749 0x21ea46ac2131199) (w 0x7ec142487b8492 0x20a61c5882891af 0xa2235bc4690d6d 0x21641ac48d988d6))))) (q (q (q (q (w 0x237609e81a091b7 0x19fa46fc3ff0d81 0x7f411648e18352 0x7f61238425030e) (w 0xc0c116c5290f1d 0x60c22c86be91c7 0x1afe1d783e28307 0x2396081830306b1)) (q (w 0xf923b0c3030ec1 0xbc3f748e785ee 0x1b6435ac3a70d6a 0x5ec1d248e98572) (w 0xd843c1417b82e6 0x23ae1d488328f07 0xf8a34fc21b0d3d 0x11430448ed8762))) (q (q (w 0x1e460f0879091df 0x13d21afc1a906bd 0x16d2478c4f10802 0xa12303c6070cf2) (w 0xf242d046798426 0x108c2d448f38b82 0x84c26f48f58842 0x23e620f85ac91ef)) (q (w 0x197c285807b1105 0x23e621188f89107 0x23ee210841f0b81 0x23f6331807b0cc1) (w 0x167a47fc3bf0b55 0x173a480c3c9077e 0x23e647c85b10852 0x240e1e883cf0b35)))) (q (q (q (w 0x13ea020c041014d 0x1d9426040a790aa 0x1b8c26247658d4a 0x2c44946e38d4a) (w 0x224e1da88ce90ab 0x233e214842d0b81 0x1802482c2af0741 0x69c19249078426)) (q (w 0xf441e2859e9213 0x13bc12785ca9217 0x13ec33c850e921b 0x2446127863c921f) (w 0x16c2489c8870a0d 0xe43044915884a 0x18240c2867e922f 0x105248cc43108be))) (q (q (w 0x13ca1b5c36f06d6 0x16b21b7c4df081a 0x233e46785a9084e 0x246e14286011219) (w 0x2476279824f0ba1 0x247e2eb83610cf9 0x22b2490c0ab0a95 0x10c448a4923834e)) (q (w 0x1a9e35385c2922b 0x1682492c38b07c9 0x23bc2d149278812 0x241e23489069253) (w 0x143248cc4651231 0x4fc08e492b884e 0x1044423492d86c6 0x10b42e248478826)))))) (q (q (q (q (q (w 0x16aa47ac8f50b62 0x16aa497c5bf085a 0x13ca498c5cb0846 0x84c2d148f791ee) (w 0x102c28349338aa2 0x3424949358a1e 0xa0a49bc00b000e 0x191422f42838346)) (q (w 0x24ee21585629273 0x54c49ec17310a9 0x10442078556927f 0x15c421785c09283) (w 0x109c2e249439142 0x251e306845e928b 0x25262b3842f0b39 0x252e130825d10e5))) (q (q (w 0x25362d7840d0aa5 0x253e2b9842f0b85 0x2546284842f09f9 0x254e130825d10dd) (w 0x25562e1842d0b5d 0x143a440c8810a15 0x15cc2e884f30d12 0x255e212856c8d13)) (q (w 0x256621784210ae9 0x256e2a5842f0ab1 0x12bc25b86ef0961 0x158420685d092bb) (w 0x1424210851092bf 0x4a409581ca92c3 0x159c02284fc8397 0x1444377850a92c7)))) (q (q (q (w 0x167c0d584a88ddf 0x259e215850c92cb 0x117c314c9150c51 0x25a642384fa922b) (w 0x25ae27087cb0ad1 0x25b627e84310a09 0x25be21584250b9d 0x25bc2ba841f0ae1)) (q (w 0x152c206857292e3 0x25d621185a692e7 0x15c2456c8ad0969 0x16b24bbc4290862) (w 0x25de4bb85690856 0x25e62ad840d0b91 0x25ee265842909a5 0x25f62a984310a95))) (q (q (w 0x3400580070a45 0x24ae495850892ff 0x12423e2c42d0f89 0x255a3b5c76b02ee) (w 0xae436c495792b2 0x159c1d685989303 0x10bc2b74983901a 0xebc43449858b7e)) (q (w 0x23ec4a285ce930f 0x25644ab85c491f7 0xdf61be8318928b 0x255e2ba80ab0b61) (w 0x256631782c707c5 0x26262b5840b0ae5 0x262e04a809b0239 0x2636204840b0b71))))) (q (q (q (q (w 0x1732344c6890b85 0x4c038498f881e 0x1c620484b48027 0xa742fc49918966) (w 0x15d40ae85c49327 0x26344c785ba932b 0x249e49385a2931b 0x12d24c7c40f0b6d)) (q (w 0x1c43a49978bb2 0x10c42cc48758016 0xe2c41249998ace 0x266e38f87ea904b) (w 0x267638c83ad09d1 0x22c24cfc119074d 0x102c2e149a1817a 0x12d401e85a29347))) (q (q (w 0x21b602f886c934b 0xdea2e9c17f0ba5 0x4ac202437b88ce 0x215e2178856880b) (w 0x7f2155c36d0555 0xf4448441fd88b2 0x24261e8818886db 0x20320e7c113039d)) (q (w 0x102c20d480d86a2 0xdee1e0837a934f 0x21523e2c34d0f89 0x6ac307485582ee) (w 0x1e560d587949353 0x26ae269842b0985 0x26b6267842f0985 0x26be25184310955)))) (q (q (q (w 0xdea4d4c0391351 0x92443849b18756 0x26ce05284f490e3 0x26d62b4833709c1) (w 0x141425580f30995 0x26e6079849a936f 0x13d238dc71b0975 0x13ba4ddc51101da)) (q (w 0x1c624dec50b01da 0x3b44dc49bf81da 0xcec1ac49b98e36 0x16dc1e6859e9383) (w 0x100426b45d58baa 0x17041e385b89387 0x17141e385bc938b 0x27261e685a4938f))) (q (q (w 0x272e2b683c70ad5 0x27362d383c70b51 0x172a4dec9bd09a1 0x107c2e849cf883e) (w 0x274e07984b493a3 0x64e1d2819305cd 0x1bba4eac3070df1 0x220424e850305de)) (q (w 0x6ac2ec46ef8a12 0x134c07684f08bb3 0x1bbe377850a93af 0x266a4ecc0450c1d) (w 0x166a4cdc29d05ee 0x27242de49db8792 0x143c40585069393 0x10c42d3480b8a16))))))) (q (q (q (q (q (q (w 0x3e424e49dd8ad6 0x1c6e4dc871b09b2 0x26e62b783c10ad5 0x20624b3c96709f9) (w 0x15ba4efc81b0856 0x278e2e389e18856 0x17da4f2c42b0ae5 0x226c28249e78676)) (q (w 0x2943e249e9914e 0x17241e085ba93d7 0x27be10d87f493db 0x27c63168493072a) (w 0x15ea05bc0b70f35 0x10a42cc49f3885a 0x1243d149f58b42 0x146c21885228f47))) (q (q (w 0x181c43f85d493ef 0x15fc213858290ff 0x158c218857a93f3 0xd8c3c8894293f7) (w 0x27fe1a1832e93fb 0x28062b784310b55 0x280e2be83c70afd 0x3a015c0330055)) (q (w 0x17ea244c489078e 0x5d42024a0585e6 0x1792503c9870d72 0x464092811b0d72) (w 0x1eac1714a09823a 0x282e13c803485c7 0x283635c8175130d 0x283e2b583cd0acd)))) (q (q (q (w 0x16d20f7c1f103dd 0x109c26941f193b6 0xae44cf49db899e 0xf1c1e6859c9423) (w 0xf1c28441f183e2 0x2041fe4a138a0e 0x10942d2408180fe 0x20fc4b18045142b)) (q (w 0x231617d88c4942f 0x1baa50cc27b10c1 0x166250dc2b90fb2 0x22a6454850506a2) (w 0x86c2ed4a1d84f6 0x1b641508364943f 0x288600182b90d66 0x2862419c3ab1065))) (q (q (w 0x1e4c224863901a6 0x1c0419c8407028e 0xfde18387df07ee 0x1c0617882ad0e71) (w 0xd442cd837b0b3d 0x9b400e86df1016 0x9e433984510cb6 0xd641988861020e)) (q (w 0x7d41d482cd058e 0xd8c1fb833b0e02 0x142c4f784ba9017 0x167c41985a49433) (w 0x20ce50c83510b3a 0x288e28383510b35 0x1bbc36f80f712b9 0x3ac1ac82ed05fe))))) (q (q (q (q (w 0x25944d846df9066 0xd442ce859f0b4a 0x1b7c00e87070dde 0x9e432d8a230ce6) (w 0x1b7e40587010672 0x1bbe28583510b3d 0x1b7e13d82730dbd 0xf9a380c2ad0e79)) (q (w 0xbf422882c70d46 0x12bc34984a28d47 0x218408388090d16 0x1e3c07586a30662) (w 0xd4426446a38672 0x4a40f4473d8976 0x840aa8025041a 0x1a8a010c09b000a))) (q (q (w 0x840978137071a 0xc44430810700ca 0x743c983310436 0x9b413983330f56) (w 0x1e3c17e86730cb6 0xce439e836307ee 0x9e413d86df0e02 0xc1c1b383848043)) (q (w 0x8409f87370546 0x1bcc15983b88043 0x9cc01089d506ca 0x1b7431a402584f2) (w 0x83413981e880cb 0x4de1c781570252 0xf8c1d2817b02d1 0xec417e827304f2)))) (q (q (q (w 0xa8c1c182b3026e 0x844ea8025027e 0x8600280030136 0x962d3834f0a0d) (w 0x4de2d8834f0a21 0xd3c2d589ef0995 0x7406680eb1432 0x19c413682790cb2)) (q (w 0xa7c00286e5061e 0x9ec04d80211152 0x7a61da875682ab 0xee62d5834d0b3d) (w 0xb8a1fbc0eb13dd 0xd342554635853e 0xbf431a8a1c8cb3 0x1e9a31ac1550042))) (q (q (w 0x55c10646a385ee 0x55e3f583f50706 0xbf4027814f12b1 0x83413d82d91152) (w 0xe141fa826d04f2 0x1cdc151830f02aa 0x8404d8635027e 0x197408d4021800a)) (q (w 0xc1c1fe87910042 0x12041a88520809f 0x13c10482a4829f 0x13e183802107fa) (w 0x55628883510b49 0xc1c02786f906c5 0x12041a785228a43 0x16ac1a7850a8a47)))))) (q (q (q (q (q (w 0x15a44d484aa8c6b 0x19761a785a90a7a 0x13e629e834f09f1 0x12ea36fc3130e8d) (w 0x19c2380c4cb069e 0xc2c1fd83ff0e62 0x2204307475783c2 0x18d432e850909fa)) (q (w 0xd3c2b4465d89f2 0x15c024865c9017 0xac41738273006e 0x9431a87570a46) (w 0x148c3cf85210042 0x148401286350eae 0xfdc00e465d8042 0x1c041fbc26d06b2))) (q (q (w 0x15c30882d10ce2 0xaf401582e7074a 0x1d5c291865d06c6 0xbc431a80250042) (w 0x148450e827b0a42 0x9e44f887688a43 0x8426d839501ea 0x8841064523803a)) (q (w 0x45c240826d0a46 0x84090811b024a 0x1f1c15682a48243 0xcec09080950612) (w 0x23ac0fa41218042 0x9b400e827909f2 0x18d401285210ce2 0x72090c121068a)))) (q (q (q (w 0x10e413682730ff2 0xeac22b84510802 0x8400784930c56 0x1484010848d09b6) (w 0xce43e342218242 0xc2415282ad0a47 0x8860108221012a 0x18462d4834f0a11)) (q (w 0x1c0413686190039 0x4dc30cc635004a 0x88433882210242 0x53e508814e8243) (w 0x840a783090df1 0x53e090852106ca 0x9cc110c2790db1 0x4840a788a9055e))) (q (q (w 0x2102090c52106ca 0x53e15d83310052 0x27bc32d465d8676 0x3ac1368279003a) (w 0x7d416683590e7a 0x1974377833b0ce6 0x1bd232ec5210242 0x53c090475785e2)) (q (w 0xc4c170414f8672 0x1da61a885a08627 0x1fe628483510b39 0x4823b4c7690a19) (w 0x10041ae43138626 0xc4c15283050ce6 0x1da432e81550042 0x53c51187f90a42))))) (q (q (q (q (w 0xd943c4414f8672 0x4840a78521057e 0xd940a782bf0a5e 0xfda090c1210a42) (w 0x13e431a870105e2 0x48433888a904f2 0x1864338414f868a 0x486090814f026e)) (q (w 0x53e2d6834f0a19 0xcaa090c27b0241 0xd543d580c90622 0xd62152c12105ee) (w 0xbdc15282bf8672 0x281409042a58242 0x9cc405848a8627 0xd64075870a86ab))) (q (q (w 0x1c04199821b05a2 0xcca1fbc2f70ce2 0x91c1fb448b85a2 0xa94189813706aa) (w 0x9ec090826d003a 0x1e4c182835c854b 0x1fe402787690802 0xccc0aa83b106c6)) (q (w 0x288c09086730bf6 0x1692027c2a51152 0x13a152c5b1069a 0x13e09082fd04f6) (w 0x48615d86f50661 0xd9c08e898b0a25 0x1ac13d899a8627 0x1e3c3f5813b12b2)))) (q (q (q (w 0xb143d383130bf2 0x18bc14e82e9005a 0x17e2016c04f0042 0xd56183831106ce) (w 0x112400e82430e19 0x196a1aec79304da 0xd6407582790fea 0xb439e86730436)) (q (w 0x159c1a884fc87ef 0x9b41fb801c89f3 0x9ec19c802d0dde 0x14ec1a6853c87ef) (w 0x148632c84a88a27 0xfde01683f71439 0xd36273834d09d1 0x9cc00e877709f1))) (q (q (w 0x19cc16a815504da 0xfdc39e878f01d6 0xc4a297c02d04f6 0xb843a387a506f2) (w 0xc1c37c835d0656 0x19cc075873d0a5e 0x22a41fb804f0f1e 0xce4010802d04f6)) (q (w 0x86016827b1152 0x3fc25483510939 0x19cc39e82ff0d3e 0x13e4136801d0042) (w 0x1b40aa402d84e6 0x843708021005a 0xbc401083531152 0x1542010c27b0042)))))))) (q (q (q (q (q (q (q (w 0xb601084fb06a2 0xb54027c68102a9 0x8543b4845b08a2 0xb5601686730e7a) (w 0x85422d8451009d 0xc4e01686730e7a 0xc4c0fa83550f25 0x13a189c76905aa)) (q (w 0x116c22883130582 0x19cc39e82150ed2 0x185c377404f805a 0x19cc39e821505aa) (w 0x13e0278a23005a 0xb5601682150e79 0xcaa189c08d1145 0xbc402782ad0e9a))) (q (q (w 0x1e741f1404f809e 0x18bc3f585fd058e 0x13ec1a7855286a3 0x1aac380434f8042) (w 0x10041a7845b08a2 0x53e027814f0ce2 0x18bc1aac3b10665 0x53c09b435d855e)) (q (w 0x854380414f809e 0xd444c943f7869e 0x185c31a435186ce 0xfdc1a88025140a) (w 0x19c40a788a90042 0x13c45482f1009e 0x72027c14f0582 0x3ac1f1885f051e)))) (q (q (q (w 0x1c44377878f029f 0xcac153873d042a 0xd6c016804f060e 0x19cc0aa87930e8e) (w 0xab402783070ff2 0x18dc02783070656 0xf52016c04f060e 0x19cc3c9844305aa)) (q (w 0xc1c016845b08a2 0xc1c19582ad009e 0x2754027402d809e 0x185c012402d805a) (w 0x18bc163814e804b 0x281429382e2829f 0x53e1ac814f06c6 0x1124121828d0fa9))) (q (q (w 0xb1c1ad8711026e 0x18bc14e85f9054e 0x19c438082151152 0x18d41ac80eb069e) (w 0x53c31a8025005a 0x85430888a9009e 0xb41a786710e02 0x13e01688a905e2)) (q (w 0x9631782150049 0x19c41a782af0e02 0x22a4027835d0c6a 0xb445482f1005a) (w 0x18ba027c339005b 0x5562458137858a 0x13c454802d05ee 0x116c228841685ab))))) (q (q (q (q (w 0x9400f42e38712 0x19c41a788a9058a 0x13c01682d50c6a 0x51a012c02d06a6) (w 0xe2c0e381230176 0xb1c15a87a507c6 0x840a083110656 0x941ac81050206)) (q (w 0x384012402d86ce 0x130410d885e809f 0x1a4a091c0210abe 0x170c0128103134a) (w 0x1b8c42f85470ae6 0xcc413b82c70246 0xa8c1c2812f009e 0x41400e80eb005a))) (q (q (w 0xb61b3802506b2 0xcc2091c6970a95 0x48c29942d5809e 0x40c01085590942) (w 0x48e0128105003a 0xd6401687ab05a9 0x48a016c02504fa 0x15442508533007a)) (q (w 0x48e01281030042 0xb5627587fd0b79 0x1a2c25b87fd0935 0x74081810101d6) (w 0x12d21a7c025020a 0x40c075834f0d16 0xd3e0128105003a 0x7408180eb00c9)))) (q (q (q (w 0x48c3718025020a 0x9413b8025020a 0x3ac486870a80cb 0x94082801d0202) (w 0x9413e80648247 0x48e30b812280cb 0x1921eac03d0c1d 0x51a016c359005a)) (q (w 0xd640168307009e 0x13e3fe82a4805b 0x3ac032c3bb10bd 0x941ac8105003a) (w 0xfdc2f183b887ef 0x11b400e80eb009e 0x40c2908101069a 0x41401084bd0dc6))) (q (q (w 0xb4027c02506b2 0xfde07e8498805b 0x1bca22dc3b110bd 0xb52070c02501c2) (w 0x275416044f98246 0xb407083588a4f 0x3ec342402d809e 0x3ac22d84f8809f)) (q (w 0x94082801d0202 0x116e010885a81c3 0xd3227cc2710049 0x13e400e8347009e) (w 0x11b410a8345054a 0xb422d801f0672 0xa9635784b6805b 0x13bc24d86af0971)))))) (q (q (q (q (q (w 0x116e01b860e869b 0xb140aa86fd093d 0x40c075802d08a2 0x14be01080250eca) (w 0x126e07d80ff0935 0x16c08d81250bc9 0xc2c188863f05ca 0x18bc1b186df0e8e)) (q (w 0xb429782c5004a 0x49427c801c824b 0x3ac3b28684824b 0xd1409244f98042) (w 0x743b2814e824b 0x840128359020a 0x720a7c02d024a 0x3942fe452f89f2))) (q (q (w 0x1f0424f453b804a 0x14ec1b187470622 0x3ac0168451029e 0x41400e87650206) (w 0x84092802506b2 0x174427c84f2829f 0x41400e8101029e 0x53e092802506b2)) (q (w 0x127c29ec27d0049 0x53c29d8a05093f 0x40c082801d0eca 0x1144092835901d6) (w 0x49601680250042 0x21dc2e0881f0b59 0x13aa0a7c8f10802 0x10ec127890d05c6)))) (q (q (q (w 0x1d0a0a7c457029e 0xb43d586fd069e 0x743b2810101d6 0x48c0108025020a) (w 0x743b2835105aa 0x840758101020a 0x48e092802d004a 0x1fd20a7c335029d)) (q (w 0x13d42e5854901f6 0x7c0108765029e 0xd1c3f680250dfa 0xd641a88155058a) (w 0xb401280210246 0x14bc279401f824a 0x17440128101020a 0x9dc2b94123803e))) (q (q (w 0x1bf4279854702f2 0x48c1ac82c5068e 0x7c2d785d10b86 0x127a00fc02d004a) (w 0xd4400e8a050eca 0xd640758103020a 0x940108451068a 0x7e00f8125005a)) (q (w 0x1342091c3f70971 0x151a092c4b101fe 0x53e26a84b50fca 0x55416886dd0ea9) (w 0xdc02880e506b2 0x33422e82af05ce 0xb4138801d0a7a 0xb4448240e5804a))))) (q (q (q (q (w 0x5560728365005a 0xb040aa80e106b1 0xb4157862f01ca 0x1d940a780210eca) (w 0xb9c02886fd0042 0x1fb40168025055e 0xb9200fc01f004a 0xcac198831101be)) (q (w 0xab419c8359004a 0x144a00fc01f005a 0x13e41a6402d8dae 0x3863b2828881bf) (w 0x15b42b786990ae9 0x115c43140e589c2 0x5561a9801e829f 0x41400e853d0059))) (q (q (w 0xc0c3c7852101d6 0x8425e801f004a 0xbfc290401d88da 0x12f410a801f0d5e) (w 0x11b401287ed0042 0x14740aa801d0772 0x74178801e803b 0xb617e801e803b)) (q (w 0x40401684f909dd 0x1c4c00f402d804a 0xce43c74179803a 0xcf40a784ee85ab) (w 0x2c406a414f866a 0x4943858243121a 0x21dc0a782ff059e 0xb542ad85c90426)))) (q (q (q (w 0x5e400f80250042 0x172a016c02d003a 0x1fb400f802d05fa 0x1d9406f402d804a) (w 0x9408181010042 0x134a06ac02d07a6 0x173410984b30d5e 0x1d9206fc0210aba)) (q (w 0x72092c8010042 0x3f43f1414f8c46 0x49425a857309e6 0x37c0a780bf0162) (w 0x7c012815505fe 0xb40bc80d5003a 0xa9206ac0250fda 0x84c00f84d705fe))) (q (q (w 0x35401085610ba2 0x8601287ed005a 0xcec31b830700d9 0x7600e801f0042) (w 0x138200fc49b0245 0x1562010c4c301f6 0x743af4025881a 0x35600e845e805b)) (q (w 0x214a06fc6e30a99 0x11842e540fd881a 0x1f142d8412388ce 0x16c2092c5c50b4a) (w 0x27ac2bc414f9366 0x158c2bd84e30afe 0x24041e185be82ab 0xa960ae890882f3))))))) (q (q (q (q (q (q (w 0x15b42ba873f09c1 0xb3e27e85690ace 0x161a092c14f0249 0x138c2bd857f10f6) (w 0x744ce414f8b02 0xb8e45387c485ab 0xb9623084630b91 0xd362d1840b0b35)) (q (w 0x117a1a7c01d1271 0x19fc2bd4351929a 0x168c21e84c88773 0xfde2d2857908ca) (w 0xee60d183b90b61 0xb8c2e2867f0afd 0x14a41a381a30772 0x139a1dcc33506a6))) (q (q (w 0x15e41a384c901f6 0x25344f5836e8877 0x3c4274443d88be 0x115e17184518a0a) (w 0x138c26280ed09fd 0x142407884ec88bb 0xcd41a3845d08ae 0x3d425c44578876)) (q (w 0x168c07e855088db 0x3f600e88b90b4a 0x117e00e836f08bd 0x13ca21ec01d0879) (w 0x10f423085af13d6 0x126e00e8806887b 0x9b4012c0250b85 0x12f600e8734893f)))) (q (q (q (w 0x2272275c2d10f19 0x1424276804501e2 0x12f227cc01d05c6 0xb8c2e18461093e) (w 0x127e04683ac85c7 0x15fa289c8c707c5 0x166228ec5790792 0x1eda290c5a90792)) (q (w 0xb2c294452f82ba 0x15e41e6857c8a77 0x151e165848a8a7b 0x1526162817b0a75) (w 0x178e2c2840b0af9 0x183e48081790b39 0x184623c889f0049 0x13ba30bc7030969))) (q (q (w 0x154230cc5bf13d6 0x422cdc59b0826 0x156a008c2cb05a6 0x1742169c5b70826) (w 0x10ec1fb46358246 0x5543b288ca87ef 0x88c19a827b0a52 0x1d94409415589d6)) (q (w 0x9ec30c82470352 0x9f401a8155029e 0x13ac1fb8353066a 0x115c1dc4155803a) (w 0x282c30843b987ee 0x183c0a784bd09f2 0x192c19a81550772 0x53e00e84eb07ee))))) (q (q (q (q (w 0x15ec274821b009d 0xd1c0a785af0996 0x86c07d88cc809f 0x16042e484d109de) (w 0xd43b2835e829f 0x55600e827b04fa 0x15f41afc40b0979 0x53a1dcc64b0b0a)) (q (w 0x5562ea83b902aa 0x282a1fbc0f108d9 0x24d41fb867f0352 0xee40aa84bd0c1a) (w 0x192c19985d5029e 0x3ec30e414f803a 0x132c2bd84e90436 0xd4c168814f0b5e))) (q (q (w 0x13e1a3804f0c96 0x88c314826d01f9 0x53e13882e281fb 0x53c2d4826d0879) (w 0xcd427588b901fa 0x13c13780350c52 0x175207ec01d0446 0x9b44a3414f8666)) (q (w 0xb920a7c01d029e 0x3f4168814f0666 0x18a41a9804f068e 0x102c2db404f8446) (w 0x53e20980d481fb 0x16f409185f30b95 0x174409284eb0a8e 0x88c3148335068e)))) (q (q (q (w 0x13ca027c01d009e 0x48e33382450816 0x16d2092c01d063d 0x22ec2c041559346) (w 0x23bc01a42e38c9e 0x7406c431f803a 0x3f607e85c881b3 0x48a1dcc01d0bdd)) (q (w 0x119c2df41238446 0x119c2d5443b8b86 0x119c285443d8b5e 0x23406c44578a1e) (w 0x13e1a2804e88db 0x192c2e884690b0d 0x138c38a84fe89f3 0x24722dac5790afe))) (q (q (w 0x16d414386510d6e 0xcd4139853b0346 0x843bc45ef89f2 0x13842b985630986) (w 0x3ec25d40218aea 0x117445c83f708be 0x9cc13a85ef019a 0x13c01084f904ee)) (q (w 0x3942b1402191ea 0x24340d480e081cb 0x9dc2da8765050a 0x33427c833504e6) (w 0xcd402780e504ea 0x13e449c445f8042 0x3ec26c45b5803a 0xfdc13b85ef8976)))))) (q (q (q (q (q (w 0x17ba2dac60f0b6a 0x16d21fbc45d07ee 0x39447a845f04e6 0x8619a804f0042) (w 0x352072c6990a15 0x13e402789890c52 0x8427585470baa 0x117e2ea894688bb)) (q (w 0x742ea84f9128d 0x13ac22e854704e6 0x27bc26b45b58042 0x108c49885d10b0e) (w 0x190406685470b6a 0x13ac16882c508ba 0x3c42c340218042 0x9dc1fb45b589ea))) (q (q (w 0xd42010c45d0042 0x15a427c801d04e6 0x16a41e488f5009e 0x14121a8c0210b32) (w 0x3343dc80f104ee 0x16ac16882c50c82 0x93c1a884eb0a8e 0x16c42b484e90af6)) (q (w 0x8602784f90042 0x840278271059d 0x3361728634809f 0x13e010826b009d) (w 0x2452167c01d0be1 0x334136860d0baa 0x9b422f42e5803a 0xb921a8c01d019a)))) (q (q (q (w 0x13ac010854704ee 0x28c3a742e5809e 0x1354279850f0abe 0x3b4236445d803a) (w 0x158405184d708bf 0xd44211883109ea 0x842a3826d05ca 0x132a172c04f09d6)) (q (w 0x16ac2a983890e82 0x183417285af0b4e 0x13ac2a380cd04da 0x36a010c021009e) (w 0x7418e404f803a 0x861a3802081b7 0x1442172c09f009d 0xd46022831d84ee))) (q (q (w 0x82275c03b0945 0x1140274021868a 0x17be00e87288a8f 0x20322f8c01d0c35) (w 0x10b426545f3811a 0x150c2a94611899e 0x18661d788368a87 0x186e20684110b99)) (q (w 0x186c2ae84090abd 0x37600e80dc8c3b 0xc8a190c01d0641 0x7416d4323803a) (w 0xb7600e82dc85b7 0x1c2216fc01d05bd 0x7438c4635803a 0x18fe00e88528c6f))))) (q (q (q (q (w 0xd21f5c01d07d5 0x743134035803a 0x34600e80d08c4f 0x22d2320c01d1139) (w 0x7442b464b803a 0x194600e872e8c9f 0x1c8232cc01d1231 0x744df465b803a)) (q (w 0x7600e89828cbb 0x1432333c3c701a9 0x284027467184e2 0x7b2340c0ef0ce7) (w 0x5ec1f141ed840a 0x22406e42058766 0x3641d688aa8d17 0x1a5e13780348d27))) (q (q (w 0xd234cc03901b9 0x9d401a469f84fa 0xec07980dc8d57 0x1b5e04f80d88d5f) (w 0x1ee436fc2790069 0x1bbe34284f08dc7 0x1bce30d827b0ab9 0x1512380c0ff0bb5)) (q (w 0x287c26947098bb6 0x3dc2e682790a8a 0x113413685831322 0x1bcc286861b0aba) (w 0x1c4602482e88e1b 0x1bcc28680f50511 0x9b42c184d30436 0x173430d855d089a)))) (q (q (q (w 0x41c33482848e27 0x6a42e38303045a 0x3d410d87130346 0x9cc13c854509a6) (w 0x160c379850d0e1a 0x157422685cd04da 0x19cc278461b8c36 0x1c3602286de8de7)) (q (w 0x1c72389c8c70b9d 0xf1406a47158612 0x1c8630d80d48e33 0x352394c3d101a9) (w 0x714471472f88ce 0x12cc07986708e6b 0x19c239ec4d30ec6 0x352338c73d13ae))) (q (q (w 0x186c2d0873d8786 0x1d0e1a488da8e83 0x134c07d834709e1 0x1c623a6c6710b06) (w 0x1d34382474f88d6 0x160c26980ff0966 0x7d2338c0eb0ce2 0x9ac2c1474d858e)) (q (w 0x23ec15988f88eab 0x21f447c474d8e9a 0x151c2d0475f92e2 0x96442588ce8ed3) (w 0x1dde3a6887d0ebe 0x1d7c3bb82c11285 0x1f44223474d8e9a 0x9640b3824104e6)))))))))) (q (q (q (q (w 0x20b44bb80b511f2 0x11445940098012 0x1d7e4e280d4816b 0x12cc2e383010d7d) (w 0x23e40d181a70352 0x1742464777919e 0x17661e285d88ef3 0xe123c4c0f30989)) (q (w 0xe2c2fd413b8276 0x1ede17e87a58bea 0xc8a3dcc5470069 0x11a441047c18552) (w 0x1d9406f47c590de 0x1f46122868c81bf 0xbf427c83710bf5 0x16ec234857c8fab))) (q (q (w 0xe2c0ac87c48fc7 0x1b5417e87d50fc6 0xbf41ef84f90892 0x13e41a284f90776) (w 0x40e081870489f3 0xb6a171c4f905c5 0xef43b844f98076 0x1dc617180d48e0b)) (q (w 0x230a3e2c039009d 0x109c06a47d580aa 0xb5434985688fc7 0x1a4e16183a085ab) (w 0x3523f2c42b01a9 0x3d43ae47ed83e2 0x1fe64ba85bc8ebb 0x4423fec9330af1)))) (q (q (q (w 0x17520b0c16108ee 0x35223bc60f06c2 0xdc027480188c6 0x202e21080d4900f) (w 0xb9a319c0bf0c65 0x352409c2f5055a 0x84c385481f8792 0xd061a0876e9043)) (q (w 0x3523b7c79d05d1 0x9ac17148338796 0xfcc11f832e90a7 0x216e210883290af) (w 0x143a2ffc3cf0bfd 0x10a42bd46498c92 0xd140fa48618b06 0xc2418381e690ef))) (q (w 0x2206140877090f7 0xb8a44ec2c505cd 0xb141ac489f84e2 0x20e419748a985ce) (w 0x8398656 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600839),(4,8929282598544671334523),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,1049460221024665745),(9,62871485216827956612153484),(12,127008760782983),(14,65894058065251029718654998),(15,85771571175457),(16,133605495619790),(18,128655075237994),(21,114363102224523),(22,576527830633791543),(26,1425454),(32,1002758937318736161087940681743),(39,17594266632206),(50,76473450358084070613123104),(51,562999986703556637),(54,139104463061201),(56,79172824096784),(58,139102986313901),(61,1094503917570736158),(64,133605830647955),(83,7600878300365559554063),(84,139104395591825),(86,6715331001493094449206),(87,837769594638655542),(90,4058639521273291857951),(91,120410080518283),(99,981886983952629915),(100,132505044336838),(102,16913399937),(104,579418204780378410877723262990),(106,70376932425838),(108,17594266632214),(109,549489738181656650),(110,17594266599438),(111,12886392889),(112,819725505288077344),(113,1094506666618839238),(114,594258976039025263973394268189),(126,131956831346800),(129,14765252753),(136,10994736874783114616842),(139,91819019944070),(140,94018043199622),(141,98416089710726),(142,124804368777350),(143,14905419600110310195234),(144,990912328505090187),(145,8486204900873567969339),(146,549489738181656602),(150,194621209395299),(153,10847144907794660253702),(155,127008425771215),(156,1085494518957400233),(157,1040455772025577647),(160,8523413684433464967302),(161,1035923583082487942),(162,1049465169229701254),(163,14698561690),(167,576527829895536695),(170,128658296463466),(171,4929219814729464436649060711317654),(172,1139543210836074669),(176,32039412249658435593134090),(180,837765199746654346),(181,1067481768171782315),(182,1053944578930204810),(188,1080992567254704207),(189,129206173704365),(190,1139539913106604205),(193,34760712756848120325087279),(197,4058499894839288782865),(199,12214722614),(201,71335294263840300300902575),(202,1044962120431968431),(229,1080963428250927248),(231,2028404386284037923462673126735878),(232,16913440957),(234,282280554095039643588122443794),(235,2312442300355490579888528234397714),(242,837769598330101906),(243,1089971177462849682),(244,16980541675),(246,102266997989522),(247,139102986346675),(248,128658297176175),(250,139104463192284),(254,309520977762821076142776508458),(258,1085496716772851885),(272,8670987639222433144970),(278,132505111232672),(284,1035928530884812934),(285,9335115471767922434203),(296,851266649557827642),(321,797207507151323192),(338,3947959048583220944910),(341,33853944816827836330737698),(351,14698545312),(352,16980525291),(359,576527830432489575),(361,1080990366620901488),(362,8043618171432110120982),(364,12886417581),(365,495439944778072078),(366,495439944778039310),(367,495439394686681102),(368,120960977617035),(369,1572993),(370,85214298890254),(393,4243016880121228550169),(398,138551015473182),(399,6419876808651683659807),(400,549489738181591066),(401,549489187821797402),(402,4058639506978097152017),(403,133055739748507),(404,35667554695511681882382361),(406,1139544311153000629),(409,132506990723280),(416,1058466322848374941),(422,126457662595150),(423,7084369449813581611072),(424,9298001254454955204623),(426,132506923614416),(430,132506923434191),(431,4722929499350902825051),(433,15705358563),(434,16242229475),(435,16242262243),(436,544971292731129894),(437,70376865316965),(438,355820107844632593),(439,100066028085276),(441,544997684231815238),(445,544997684567400496),(446,1040456322586566806),(447,4722659249284238778385),(458,80273610948632),(459,7489927593560938135594),(470,409860003831472150),(476,576525630872182843),(490,3947959048583220944913),(491,38689795687284129957158929),(492,4722875446807511826479),(501,576527280475324507),(503,36876591447815424003498039),(507,105563720744993),(514,1139543762806472877),(539,73449991975810790912344120),(541,131957099864170),(542,131956026122330),(546,1139544862318485692),(552,8043492070646436339745),(555,131951999590430),(557,644073574545883183),(558,819742004069990491),(559,247715023881977881),(566,247715573772009497),(567,1135006073687965820),(568,14499591230488700059682),(569,1134993975368638494),(570,132506990280849),(571,1094506666081763439),(572,100066162303006),(573,80273610948675),(576,711649014735487006),(577,914281307998478367),(578,1080977170870689822),(580,8634112134683976319087),(581,132506587996368),(582,1089951383434608754),(584,1094504467595583690),(585,1080944184179867760),(586,1053947873034969143),(587,702641815480746012),(589,563014832191553595),(591,3357573164031870754841),(606,576529479699906651),(621,80273610948728),(622,16980525297),(629,6862837357200896417807),(635,1090000867430719627),(636,4058644027621966602257),(649,72846488431801645016768544),(651,819735405792378934),(653,837749804301860922),(654,1053955575388168256),(655,1139544312226742453),(656,1053962173397459034),(657,14698496147),(658,69823804961424090900816010),(659,16980467931),(660,132505983910064),(662,16980517094),(663,33249407998450885525364767),(664,990912328437547147),(666,1139540462862344379),(669,16175046832),(670,1035941176878686272),(671,139104597450972),(672,132506923581647),(673,1053962171786944566),(675,355810211233259546),(676,132506923540653),(717,1035941176207663182),(730,9298023790048297885727),(745,1080969473349263407),(746,131956832059503),(747,131956831797359),(748,508932599234945041),(749,4722659247634904252433),(750,35667370426252419142180911),(751,66196326350660617758793871),(752,129206508986510),(753,126456723071040),(754,1135040711928217778),(755,1094503917638443206),(756,132506722214096),(757,508950193568473105),(758,508963937799643153),(759,355801964828868625),(760,247715573772001294),(761,2914833287466285522969),(762,16175161576),(763,1058466873409683663),(764,131956899332294),(765,139104396034256),(766,15503843470),(767,463901001410535466),(768,4722875425365424463904),(769,129758144512221),(770,128657491705979),(771,131957100691567),(772,409860003831472142),(773,14161666190),(774,15436529783),(775,131957100494959),(776,128657491189784),(777,113812742217870),(778,16913440953),(779,5313202768616492359706),(780,139104396075196),(781,16241320050),(782,16241836151),(783,995401079087382592),(784,1139543212648366288),(785,120960977207450),(786,12952387614),(787,576525630872313915),(788,138553096355963),(789,1134987379708313724),(790,864771402066083904),(791,127007553347786),(792,139102919450778),(793,1139531114798645407),(794,68727597850734),(795,265729972281516054),(796,139102919475360),(797,113261912449102),(798,563016481593065532),(799,563017031751745646),(800,8043483010116975058958),(801,133053792837696),(802,105565331054656),(803,1094504467595583658),(804,138549069357086),(805,265742616665235481),(806,1135022013384884302),(807,576525630670594095),(808,576529479699906619),(809,1085494517078286505),(810,1053955574717079606),(811,62871780463815627174445190),(812,309520676490623888115099762719),(813,576527830633791591),(814,265729422391451670),(815,1080992564033478686),(816,1035941174596984862),(817,1053955573106466846),(818,1134992872366907451),(819,576527830432440423),(820,8929061886975671803965),(821,1094495670428213395),(822,927847083804196911),(823,927847088032440384),(824,16241279009),(825,265729972281516046),(826,4612230989720387518496),(827,1085497268004847784),(828,4722911454162711928864),(829,8486340030308973068315),(830,131957100232815),(831,562985691509030944),(832,265729422391386126),(833,1058466873409659027),(834,562985691307573277),(835,4501487472134567878682),(836,76170960549704536656117807),(837,83015275634702),(838,517946946456313882),(839,8486484158686758821927),(840,139103993290906),(841,129758144512209),(842,4058576456033222402062),(843,1581102),(844,211686776753012753),(845,936862532081139847),(846,7711315545692685828144),(847,1302574),(848,133605428519114),(849,132506923425990),(850,4362543159),(851,1053944579064004651),(852,990912328639144095),(853,1531950),(854,562985691509047322),(855,355801414670401553),(856,129207784136843),(857,1058466322848465038),(858,8670987648569691422859),(859,544971292731113504),(860,1139543212648317098),(861,4722659249284775673885),(862,38689795687284129957158959),(863,1139543212648169648),(864,1139544862318485724),(865,7084261359569871495198),(866,8744333213820420489264),(867,139102919475402),(868,120410080764051),(869,4353683833214512390169),(870,4464643520833666670617),(871,4353949547791953354774),(872,553978492321464352),(873,1094495670428459155),(874,139104060407989),(875,85214298890262),(876,8670987639222433071242),(877,1058466323049865370),(878,1080959577744744497),(879,1499182),(880,133605428519121),(881,6752084853856768852000),(882,115462613680263),(883,7084401006900703273116),(884,7084252354570109820987),(885,1058466322915647686),(886,133605361270938),(887,73145768033848692396458016),(888,127007486197902),(889,73145767984278857710821390),(890,114363102093451),(891,120960239001757),(892,15772377298),(893,139104597270716),(894,936862535503962271),(895,6973675491067398676618),(896,4722659247634904195089),(897,355801964828901393),(898,1139543211641249949),(899,14765531281),(900,599215572010157218385327554577),(901,544971293066723360),(902,100610615795727),(903,1085497268072095913),(904,936862535235281035),(905,76171255657053123999391776),(906,1040451924338589843),(907,1139544860908806301),(908,576527830432489519),(909,86871888756769),(910,127007687565462),(911,62871780463815627778539664),(912,1089941486756053102),(913,139103993348315),(914,139103993348303),(915,4722929492202801815581),(916,576527830432210991),(917,1139543211641413793),(918,113812809629815),(919,549505682912452718),(920,66528239034471),(921,1040455772629491847),(922,132504104468625),(923,127007687368839),(924,114363102478471),(925,115462614106247),(926,576527830432489551),(927,4612167953620597465117),(928,8929151943575593697393),(929,139100838690973),(930,14765654049),(931,138554774405330),(932,1135040712532615378),(933,4722659249834531463193),(934,133055672197243),(935,549504033309073455),(936,16175169766),(937,72846488431803294284185632),(938,133053457252416),(939,13892804747),(940,851278747542053002),(941,130307900383400),(942,4722659247085215539225),(943,73148646198809852367519858),(944,132505916383377),(945,1286289),(946,12214345785),(947,626470506182420868840662876304),(948,73147612658679631596216346),(949,1094503917571096749),(950,139103993290939),(951,7674777888649905578151),(952,105561304514670),(953,1139539913106366621),(954,139104060145821),(955,73148055421106633126060079),(956,73147649826941789560455282),(957,4611978784841914384401),(958,1139543212648267957),(959,14094033031),(960,1139540462862213293),(961,9335147005214604058805),(962,132506923581659),(963,851282595832750218),(964,864726315042070545),(965,3357663238223441420305),(966,1094504467595583709),(967,16175038624),(968,1094498968963309715),(969,15906595026),(970,4612194984014454841361),(971,127558852821199),(972,851275998628765834),(973,120410080518298),(974,100067437764751),(975,1058470171206344843),(976,819750800968704143),(977,1058460275534078091),(978,1139543212648169641),(979,129206576603334),(980,851282596369686674),(981,132506587889867),(982,4722929499351439794280),(983,1040455772629557383),(984,1044962120431968425),(985,100067302621214),(986,13892698247),(987,139104396075177),(988,783669768019501082),(989,932356186829086859),(990,139104463233243),(991,4169256924873861890073),(992,4501487489178541875226),(993,1085497266528444587),(994,211686776753045521),(995,120960977551507),(996,1139544311152943261),(997,409845160357371918),(998,114363102011527),(999,139102919475354),(1000,4243043903368260198426),(1001,36876296263881447094837295),(1002,986402681496264843),(1003,98416425255046),(1004,120410550648986),(1005,8966135548799832473746),(1006,133605831172274),(1007,133605831172277),(1008,8966135553747634798738),(1009,576525631207882859),(1010,576525631207882811),(1011,1040445877024710791),(1012,14698143891),(1013,127008761307302),(1014,8634112167668653965430),(1015,986402131404865678),(1016,8523413689381267292294),(1017,1058470171944542378),(1018,508942495779250208),(1019,127558852665510),(1020,1135033564565299302),(1021,4169459592354651783182),(1022,927847088569040953),(1023,13959954589),(1024,563017031550378094),(1025,4464404832252841951261),(1026,15772434602),(1027,78617229123610),(1028,927828394320977935),(1029,576529479699906667),(1030,355810211233259542),(1031,4612194960922563051549),(1032,8855274911783164182555),(1033,120410415964302),(1034,7600923311624432263215),(1035,7600923336362504347663),(1036,1089970077414260850),(1037,837768498281513018),(1038,810742502202261534),(1039,576527830432440399),(1040,544971293066715168),(1041,1135040711928258738),(1042,132506654736553),(1043,1094503917571063974),(1044,9335137998015349260457),(1045,8892141388779454971934),(1046,1058466873409249419),(1047,932325396946477086),(1048,121506639077406),(1049,576527830432440367),(1050,1089990967195295774),(1051,16980476092),(1052,66499000698567076326113426),(1053,990912328639144093),(1054,1058466322915647630),(1055,1135009371282956318),(1056,13893189774),(1057,571983915489858026226276548746),(1058,1058472916629209118),(1059,1058432781837066270),(1060,1058432781971808286),(1061,139103993299132),(1062,120407261946010),(1063,15772295338),(1064,14765645984),(1065,1532033),(1066,130304208887976),(1067,9039999091788108751027),(1068,16980254908),(1069,576529479699882031),(1070,120960239001745),(1071,72846488431799445993488416),(1072,1089990969476997184),(1073,4612235521359776063517),(1074,1058466322848104590),(1075,4612231017210392829981),(1076,8707921672960638042284),(1077,73450951463264431780536494),(1078,932341339932188702),(1079,98967590600824),(1080,4612231017210325721117),(1081,124806650757288),(1082,98967590600871),(1083,16980525292),(1084,981870489063325789),(1085,986404329086156979),(1086,990912328102273181),(1087,8855473107551103574127),(1088,67078129041473),(1089,1094506661450473502),(1090,1094501713648107550),(1091,1040418382992457758),(1092,1040418383730794526),(1093,133605361016971),(1094,37783433413509929845137437),(1095,98967590600728),(1096,1053941280395296874),(1097,139103993192618),(1098,927840490828922958),(1099,8486430115490425069607),(1100,128658296397871),(1101,981870484633411611),(1102,121509995208846),(1103,1302657),(1104,128655343706227),(1105,517946396499173398),(1106,8633913996085943459883),(1107,711654509138894875),(1108,114363102134414),(1110,43525757206621939525083167),(1111,1085495067438088337),(1112,16309248154),(1113,4058639521273291726862),(1115,4722659249834464370713),(1116,128656685785135),(1118,644064778452729887),(1119,8375812721792238305414),(1120,1058466322915647623),(1122,1085487920612253835),(1124,1085496717511090311),(1126,562985691509096480),(1127,133056612221051),(1128,132506923425962),(1129,132506923524266),(1130,4612230989720387510304),(1131,38690016845524641283047447),(1132,508942495779258400),(1134,8523188491806907154567),(1135,1139543212648267893),(1136,4612194960923368480800),(1138,132505916399761),(1139,132506722099376),(1140,8670987648569691291822),(1142,132506923434160),(1143,3357663238224448061471),(1145,1089999766509469807),(1146,138554170359931),(1147,819740898450939932),(1148,138554707230843),(1149,138554707361915),(1150,1094487969752801310),(1151,1080983764786307162),(1153,126457662529583),(1155,4464621008333423632416),(1157,131955220668463),(1159,55011954540089410125561886),(1160,4612231017210392879133),(1161,711631420401696798),(1163,3357573159633824243729),(1165,623994321104969183787210891296),(1167,1094506666081501295),(1168,6863008500583537827867),(1169,3947895998188370518033),(1170,1085494517749383337),(1171,133054732361806),(1172,62264107338591097627869215),(1173,1089999763288317982),(1174,8634098644228005576842),(1175,1080992568060108912),(1176,1135039062123438192),(1178,126454441369630),(1179,1080962878159519856),(1181,864793391291850816),(1182,98967926169768),(1183,128105185681579),(1184,126456051982451),(1185,133056611958907),(1186,138554170097787),(1188,1053955574985613390),(1189,1139535513248047272),(1190,119858982215770),(1191,128655343706232),(1192,1053944577990287390),(1193,1139516821281767544),(1194,128657491189880),(1195,9298140900131283918875),(1196,1085494517749637296),(1197,1053944579600900150),(1199,138550679928951),(1200,1135035759562022942),(1201,7600896314764337471503),(1203,1089973375009251358),(1204,1058445978594369566),(1205,65893320060386139829428238),(1206,981886983952359454),(1207,138554706452539),(1208,138554706968699),(1209,102266796171322),(1211,133055538217083),(1212,131953610121328),(1213,133055537700888),(1214,981886985562972214),(1215,981883686357368922),(1216,71032730817082911062605962),(1218,1080992565912625264),(1219,76473450479738993033724076),(1220,126456320417850),(1221,124806851911818),(1222,16242229367),(1223,1080990362393010288),(1225,131956899332303),(1226,9298212957725321977899),(1227,43525757220126691026092063),(1228,981897980947685454),(1231,8670987639219748421766),(1232,133605360918667),(1234,927820696128970767),(1235,576527279737069624),(1237,133053390217240),(1238,128655343706136),(1239,981886983012835344),(1242,8043618171438351753274),(1243,981871589849776161),(1244,1080990366889271354),(1245,9297870667660967288857),(1246,1080950782457413665),(1248,139102919458976),(1249,1134973634403524632),(1250,1089999768120082543),(1251,1135035764393869423),(1252,1135033563760001135),(1253,1053968769125048378),(1254,1053968771272532058),(1255,1135039055748030576),(1256,138546720473203),(1257,648584319253864473),(1258,16309379291),(1260,3947959048583220944927),(1261,133056611442712),(1262,1035947773545898086),(1263,8929061900173704495227),(1264,1080966173405634672),(1265,1090003063702249584),(1266,102262836756595),(1267,1139539913039560911),(1268,981871590654828571),(1270,131956831354991),(1273,981890280138301504),(1274,1089990970416521294),(1275,8043618165941666365563),(1276,1089999765570019392),(1277,981890284366291008),(1278,70730646936120298371702907),(1279,1139531116342124698),(1280,1080983769819603056),(1281,1053968769527701568),(1282,139104396034255),(1283,76473487400253688703828142),(1284,8966203116535453663366),(1286,76473450479738993235148974),(1287,1035941176476033082),(1289,1053968767246000158),(1290,1135020364050055227),(1291,76169927532036406706036751),(1293,1058466322848465050),(1296,599234011486632664189098901639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539508,get4 s2539508 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539508 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x372455c0f10d75 0x11442bd48b581ea 0x171419b84ec9177 0x13b4078857e9187) (w 0x15cc1098562918f 0xb8c32f80d49197 0x16ac055856e8cbf 0x160c48385cc91b7)) (q (w 0xef433b48e38aba 0x104406a4677824e 0xb3e23182ce91d7 0x250a231c2bb0fdd) (w 0xbe406a8977107a 0xb8c13a80530c36 0x184a478c3c104de 0x14c47885b9053a))) (q (q (w 0x2406182832291e3 0xac0bb839d02d9 0xf8c14e81450342 0x1f3417382e907ca) (w 0x171c17d81bd028b 0x14c13c827511e2 0x5de136877082db 0x23b21cec61b0ee1)) (q (w 0x1ca401a48ed8602 0x241630d872891e3 0x68c27885290ded 0x15c433882890d76) (w 0x9c42c182e304ee 0x160c13d855d0426 0x241c2e3452984e2 0x9f401a86710a52)))) (q (q (q (w 0x9c42c1827b0aba 0x19c447185c68a53 0x9c413d827d006a 0x25c419d89769213) (w 0xc0c2ed84b2921b 0x19c410989090a52 0x9ec2ae827d006a 0x1734138858305c6)) (q (w 0x11240ba83a28a53 0x91c1a485ce8747 0x17f2484c5710cd2 0x24663048915806e) (w 0x2476294850d0ce2 0xb8c3388909050d 0xb8c3a049338502 0xa041ce47418502))) (q (q (w 0x1bc43dd8778873b 0x16e415c829d0f8e 0xefc1e085450b82 0x1d04499839d078a) (w 0xf0448e85b88ef3 0x1de42d683b90ae2 0xb8c2b8861b0e82 0x21942d645b98502)) (q (w 0x14a4286809f0156 0xf0c0b685a08e83 0x6d42a284b3073a 0x5120b6c5b90352) (w 0xbec13c81bd00a6 0x516171883280a7 0x17842e0439d8502 0x171c0298035073a))))) (q (q (q (q (w 0x19c445e861b02da 0x16e62b885290a1a 0xde445786210e25 0x19c44c086eb06ca) (w 0x231402982fb0ae2 0x1c4c1ce85c08e27 0x14c01a85b90b5a 0x14e0b685c70c36)) (q (w 0x17321cec39d0069 0x106c2e645b98426 0x17f44e24713870e 0xe023bcc61b1102) (w 0x186c3af861b0e26 0x16e414082e306ce 0x1de40cf82790aba 0x67e30d85c1073a))) (q (q (w 0x59615e8165074d 0x19c406c808d09a5 0x9e42ae85290a1a 0x14a428680390a8a) (w 0x19c43a0804f0e82 0x12cc0cf85290a1a 0x1dd21cec57100a6 0x173c2788243075e)) (q (w 0x69c3bd837f050e 0xb8c2b88671006a 0x67446841a78502 0x12cc0cf839d034e) (w 0x14e0b685c700a6 0x186412186790b99 0x157414082e30ce2 0xacc3cd419f84f2)))) (q (q (q (w 0x2ac05085ad09e2 0x14a42868231013e 0x234c2d641a782b6 0x1434338803b0c12) (w 0x6f4476439d8a52 0x91c0d3839d0966 0x171c2d0819f0b9e 0xa04171861b11e2)) (q (w 0x23cc06a419f8b42 0xb8c0b68053033e 0x14e2b8861b0502 0x98c0b6c1090e85) (w 0x11433886f3033f 0x9bc01a85290a1a 0xe7623085cc834f 0x24141ce81a70b9d))) (q (q (w 0x1ffa0d3c26f006a 0x134a1d3c2f70212 0xe9c27885ad8c96 0x143439083c50b8e) (w 0xd4136855d0a52 0x160c0d385a104de 0x14320d3c57100a6 0x9b42ae85290b5a)) (q (w 0xe742e7819f09e2 0x15c40298583034e 0x62622a818880a7 0x1140c48225050d) (w 0x1ef44b841a78896 0x151a112c05312ee 0xae43b4439d8ce2 0xe742a243a78ce2)))))) (q (q (q (q (q (w 0x17f42d0439d84de 0x1ac40148365073a 0xe9c19887c7018a 0xcec0cf84f10142) (w 0x15144bb852912ce 0x250c2b8896f04de 0x1c8c4bb439d80a6 0x15c4029896f1286)) (q (w 0x69e0d481a6874f 0x22fa2d6c2b90d69 0x17f402e890d00ae 0x250c15c83a706ca) (w 0x13da2dcc05312ee 0x20f408e82ed0d8a 0x27c02780371442 0x6a448683310f8e))) (q (q (w 0x19c415c85b90a8a 0x14a44b384550896 0x160c029894312ee 0xe9c11285c7073a) (w 0x8ac23f81108b73 0x10c04781cf0002 0x14ac02780d9007e 0x6bc33885b30b26)) (q (w 0x2374246403f8366 0x112441680b30736 0xfc12186691212 0x25dc4b7842f013e) (w 0x15741d383651286 0x16840d3854504f2 0x160c11285c70b72 0x19c42948967073a)))) (q (q (q (w 0x10e0d1857100a6 0x242422483990661 0x25dc2b8896f0486 0xe742c180531286) (w 0x4d44ef40b3874e 0xe7c1cc81a10daa 0x13c41a187730662 0x10c059803f0142)) (q (w 0x250c4bb896f085e 0x9e42ae83a706ca 0x16e42d081a70a8a 0xe742c182250b8e) (w 0x14c338852912ce 0xcba01fc1a30ae2 0x25dc4b7833b0612 0xfc023804d023a))) (q (q (w 0x69c2a281b50966 0x8942e385b90b42 0x14a44b3839d0b06 0xe9c2b880530ce2) (w 0x259c01f803705ca 0xfe02986710a52 0x1d32021c671050d 0x112c02186691212)) (q (w 0xfc029839d0b06 0x10e135839c807f 0x212a023c6bd0069 0x1364bb89430686) (w 0x9e42a588b71355 0x2c41d2896702d2 0x9441da86910566 0x112c026824304ce))))) (q (q (q (q (w 0x10ac4bb89430866 0x151c2b3404d807e 0x2064214897e80a7 0x446121884a8167) (w 0x23e42258777050e 0xed429a4135919e 0x6bc09a8860835f 0x23e44678977068a)) (q (w 0x9d42a241358ce2 0x6ce1358976835f 0x4d64bb8135035d 0x25da0d7c80d0069) (w 0x9dc4bb41cf84ea 0x95412b80b2844b 0x25ea059c8f912ee 0x112c300422b81ea))) (q (q (w 0x16bc109875284a3 0xe041cd883684cf 0x233c47c85ff0b4e 0x73c01a81350852) (w 0x1d0c45d430982b6 0x224c4fa438181d6 0xc244bd85f1008a 0x233c0e481530296)) (q (w 0xe040d18835006a 0x4d421488f9044a 0x5ea0a5c1cf0366 0x23e40a58075058a) (w 0x4d42148553119e 0x112c18082668297 0x1e942a481c682f7 0x73c46788f905fa)))) (q (q (q (w 0xebc224817b0366 0x233c47c83810296 0x154c0d98861044a 0xa1a0a5c1350852) (w 0x52c121825908a2 0x23e44bb844b0346 0x10a40d98861044a 0x8ac41a414b826a)) (q (w 0x5ee0d98861044a 0x2cc41483650d25 0x23e41d786bf106e 0x16aa059c14b119e) (w 0x4d421480b304a2 0x73c01a81b310c2 0x2cc10985ae8167 0x154c0d9886102f6))) (q (q (w 0x25dc13981350852 0x35209ac0d50167 0x20542cf414b8bae 0x6ce20480d482f7) (w 0x1fb20e4c9fd0c09 0x1fc08c41cf928a 0x24dc233886e844b 0x21bc230846e8457)) (q (w 0x99e1a2835884a3 0x11842d1430185ee 0xc2c04a83188613 0x9cc4a14399853a) (w 0xe7622f89da8737 0x23ea0f3c1ef03cd 0xe6c47143a789ba 0x19c41d385c70502))))))) (q (q (q (q (q (q (w 0x250c35589430eaa 0x112c108874a874f 0x13b412989f90486 0x156447d894304b2) (w 0x133c1d384270736 0x19e2214c3a7084e 0xe742ac44518896 0x2e4276809f0736)) (q (w 0x2fc49583a7084e 0x23ea1cec8cf1286 0x5aa1d3c8cf0676 0x79a0b5c24104ea) (w 0xcbc198816b0106 0x233c1ce83a70892 0xe6c214894311f6 0x158c217857e83cf))) (q (q (w 0xc1c1be83628483 0xc1c21b437d8fba 0x9b4120821b0737 0x79c229844b129e) (w 0xe7613989ad0c0a 0x195a1d3c2c70891 0x10bc25744278e22 0x252440984298946)) (q (w 0x181401b8039008a 0xcec37081e6886f 0x13b2237c9450c0a 0x270223fc4e1085e) (w 0x3ac4a2860508de 0x11240b5833088df 0x5ae12c80b90686 0xfda246c0eb1381)))) (q (q (q (w 0x5ac07582530c66 0xcec166844882d7 0x5ae237848d02d6 0x9dc28480f5099d) (w 0x1842246c57f08de 0x13c62bd84e901f6 0x13c412c82770701 0x5ac237848d085a)) (q (w 0x11ba0b5c46f04d6 0x1084315425984d6 0xb5c0bc4381801e 0x2d61e880b482f3) (w 0x109a1aec2f706b9 0x11ac37144278006 0x55e0ab871c88d7 0x3521a7c2e3069d))) (q (q (w 0x144173446988d2 0xb8c143448d85f2 0xa740ab44f18502 0x1b61a9806c82af) (w 0x23d407583390c45 0x1084463435382d6 0x25841a980b90b6a 0x5ac12c88f504ee)) (q (w 0xa8c1b1416b88de 0x22418387dd0632 0x27c0b581e701b2 0x251406180c10702) (w 0x23d4183814711ea 0x9dc4b0425983ce 0x15fa12cc94504b2 0x10bc2b2435393e6))))) (q (q (q (q (w 0x95443943818b1e 0x9d40d7425584ae 0x95e36184fa835f 0x1412237c09f100d) (w 0x1812294c509085a 0xd8c3ee852b84ea 0x60401a813306e2 0x11c40eb847d03fe)) (q (w 0x4ce0f383e908a6 0x100c19f88550891 0xc1c1be83fb0342 0x5240d280350a56) (w 0x23c04880370266 0x68c06c804f0112 0xa24121824b049a 0x9640b5844b050a))) (q (q (w 0x114c225836b03ce 0x2460b58802811f 0x150a099c2a30239 0x112c048808f0736) (w 0x23e0f3839d08a6 0x44c08783690a29 0x37a047c39d011e 0x4ca048c281073a)) (q (w 0x268445883190176 0x112c1cd410f860e 0x4ce04881e708a6 0x14a20a4c2770c09) (w 0x4cc0c0c60504ee 0x11fa047c091011e 0x47413b80bd13fe 0xd8c08780970126)))) (q (q (q (w 0x9640a483070fba 0xbd43e6410f83ce 0x14a423686108293 0x23c08781330a86) (w 0xd4a047c39d02d6 0x43e047860504d6 0x4ce11b8441065d 0x9640f383a70d41)) (q (w 0x9ac099861f0343 0xc6c04782590866 0x79c087830707f6 0x254421b804e821f) (w 0x904137803504e2 0x23e0b5808f021e 0x4cc12c833f0341 0x96418383fb129e))) (q (q (w 0x23e047895503ce 0x43e3f880190bf9 0xb9a099c34504b1 0xeec49741a1859a) (w 0x24409984490fea 0x9d4135803506a6 0x4ce302825902d6 0x5ac22580910509)) (q (w 0x4cc12983530486 0x27c458860504b2 0xcc2047c1e7011e 0x24619d8877058e) (w 0x119c27980a10ae5 0x12c2099c0d71022 0x12d20b5c4b508ce 0x110a0d2c4b708c2)))))) (q (q (q (q (q (w 0x77c30241d78042 0x97419641ff873a 0x15cc2308574846f 0x13cc23384ee8497) (w 0x15bc2338572849b 0x9664b584fc84a7 0x1a4c1f1893f07bd 0x1582166c8050762)) (q (w 0x2342a942f58846 0x86c2b9431b8996 0x2ac2b3432d8986 0x1f021a9c5030b32) (w 0x78c1fe43698156 0x6a429741e38616 0xdc612b850e86d7 0x15aa1cdc8cb0a95))) (q (q (w 0x12721cec54b0826 0x23621d3c50b036a 0x158a21bc4ff06e2 0x15ec2bc84a50f16) (w 0x142c0d484368883 0x142c022859e886f 0x11f620185d08897 0x1994270824f0ae9)) (q (w 0x4c417a868e88ff 0x108c28842f58ff2 0xf342dd45298a0a 0x2340c0452b8b46) (w 0x8540e684530402 0x23c0ef85430c22 0x6064aa86050166 0x18b205bc2bb016d)))) (q (q (q (w 0x15f2297c0bd0176 0x16f229ac5810782 0x15722a1c5cb0782 0x9a22a3c54b0856) (w 0x1b540178175009a 0xcfc34883a50892 0x79c05982b3076a 0x24026417592e2)) (q (w 0x25c40f380b30686 0x11243c383a48013 0xbc13782b3076a 0xe9419f869102ea) (w 0x2cc1598971076a 0x10ac2c1404d83ce 0x2bc2b041758ac6 0x15262128586815f))) (q (q (w 0x159a2aec2cb0bd1 0x109427a4571942a 0x10c42d7459389c2 0x344fb45a18ae6) (w 0x143a003c00b000e 0x1122005c4bb0436 0x352006c34b0776 0x79c0d945b38cc2)) (q (w 0x12740ae86948367 0xdc436882f006a 0xd8c1fe45b589fe 0x16e60f0830b0732) (w 0x21b401a83cb0b69 0xe642fe85b58502 0x9b427f8935110a 0x24d22f4c27309fa))))) (q (q (q (q (w 0x16d427e407b80f6 0x9b413985b909fe 0x1ee03d84790a12 0x24d414e82cb05d1) (w 0x218c27f407b80f6 0x17c619c80208b6b 0xcd4072407b80f6 0xd1c26c83450a22)) (q (w 0xf1436f40e589fe 0x180648884fe8bff 0x143c28884d904da 0x216c2f480208c23) (w 0x14441718279006a 0xd1c308850d110a 0x9b419a8339068a 0x18461e586de8bd3))) (q (q (w 0x39423282830a75 0x144414084d9049e 0xa041b88347068a 0x1892072c5e9110a) (w 0x192423c84bd0796 0xd1428883390a0a 0x39427f88850bd2 0x220c03d880081cb)) (q (w 0x9ac300407b8a16 0xcd4287887109fa 0xd1c26c83390a0a 0xd1428880e50a1a) (w 0x21c413584fc81cb 0xd14288834709b2 0xce4282850d0a1e 0xa0c2da84d88507)))) (q (q (q (w 0x14444188347066a 0xa0e286834508e6 0xd1432488310b65 0x122a239c0e5126a) (w 0x1ec072847305ee 0xd1441885110506 0x39606f885e80f7 0xa0e2b783bf0ad9)) (q (w 0x1382052c0a50641 0x226c2b480a3114e 0x139c12285788147 0x122e0e1892488e7) (w 0x2242286c0ed01b1 0x24842a945b38792 0x17a60dc88288b6b 0x23a300c421103d))) (q (q (w 0xe8a0edc1e703b6 0xd8404043a3876e 0x188e07b87c48c3f 0x91c279800d0ba1) (w 0x362c28243048a 0x18ae162862f0041 0x21641dd8449067e 0x5740fe80d48c5b)) (q (w 0x19961a386f68c67 0x19a635f87a5038d 0x1dfa2a4c5490ac5 0xf3c1bb4679860e) (w 0xebc30143778262 0x1a3e3c484a48c07 0x1a3c07a80f70931 0x1a4612080d48d1f)))))))) (q (q (q (q (q (q (q (w 0x1a42191c0ab0645 0x7fc059469185c6 0xb2c162873883ff 0x15ac47085bc8d2b) (w 0x5600a869a8d6b 0x1a6e28386590b4d 0x1af615782ad03fd 0x1ce204dc09b0dc9)) (q (w 0x135a361c2f10d7a 0x1f1a362c4cb0846 0x2cc15c8119121a 0x1b8613986c303ce) (w 0x1b8e15c833b0f8d 0x78404786bd0ed5 0x1bde16c820c8de7 0x5a409386f30286))) (q (q (w 0x1b0c13681e104f2 0x1b0c08c86e104e6 0x10bc3f9800e8287 0x3e4fb811d0a36) (w 0x185409482390419 0xd841d2843f080e 0x1e4415c85f707f6 0x3c0f0808f061a)) (q (w 0x4a636182730286 0x8e613983b50c51 0x23c1d281e1011e 0x1b0c0a1800f03c2) (w 0x4a635e82730252 0x79c4b886e30165 0x1b0c0a1800f0252 0x11c4f1400f84e6)))) (q (q (q (w 0xbb417982790752 0xcfc198812109ee 0x79c4b881750b5a 0x9cc22a826d05c6) (w 0x1a82023c00f0576 0xcec4a241218576 0x3c023812104e6 0x1e7a023c04713aa)) (q (w 0xebc50081a90d3a 0x5941d080350752 0x9b44fd845505c6 0x7fc15e82730c52) (w 0x2802094c00f008e 0xd742d086dd06f6 0x1e8c01583a50752 0x9b44fd827905e2))) (q (q (w 0xd844ee800f057a 0x11c0ff80b30252 0x8e40ff400f84e6 0xaf401583a4808f) (w 0xac04a89f68057 0x9cc00786c305e2 0x1b6a023c1ff008e 0x88203ec07d00f2)) (q (w 0xae413986c3023a 0x1f6007804700fa 0x1f402383390241 0xa740148a1a8243) (w 0x4841b282b90de2 0x11e023807d0b5a 0x11c0478209001d 0xb2c16883e6801f))))) (q (q (q (q (w 0x1f61e0814e808f 0x1e3a090c63d09e9 0x22c10e41298e56 0x75400084870812) (w 0x1dc0f5811f08e2 0x14542aa815f0d5a 0x8c40d681b10a9e 0x91c1438247085e)) (q (w 0x11943138247050a 0x235c06c400181b2 0x91c23286270002 0x1efc00689788003) (w 0x16140fb844d050a 0x1d8c25a400d881a 0x103407d80ff09e6 0x1034138858509aa))) (q (q (w 0x50418b87da80ef 0x135406f800c8117 0x9c42b9803500ee 0x10340fb827704fa) (w 0x1de206850f001b 0x19fa08fc3110329 0x1ea4316414381ee 0x257c23e83fb03ba)) (q (w 0x12d443785850286 0x6f40dc81b70376 0x88c208861b03ee 0x68c006840d0a1e) (w 0x9fc145862c8287 0x19140e288ac829f 0x11340a7895f0c66 0x143c0fb845308b2)))) (q (q (q (w 0xd42e181a3001a 0x88c208861b06c2 0x7144cb414f881a 0xf6c0eb415f8c8a) (w 0x257c0cc811f0c16 0x3dc4a680ab0002 0x12d42c2830707e2 0x53c0de81bb0286)) (q (w 0x3428781f708b2 0x104430d83610b86 0x100c29f4001881a 0x47e03a81b910de) (w 0x9fc0e1823710dd 0x1e3a03ac075023e 0x2014353411f81d6 0x7f40af414382b6))) (q (q (w 0x116403a895f0286 0x88c208861b03ee 0x68c006840d0a1e 0x1d1a03ac0350002) (w 0x820a1c307067e 0x186c03a8143021e 0x1d60fb80010822 0x1e5c3f583dd0edd)) (q (w 0x1c0c2d14143853a 0x3dc4a680ab0286 0x12d443785850fbe 0x6f40dc81b70376) (w 0x186c0fb800100ea 0x34206850f0822 0xeb40fd88cc8003 0x143c4a6826f0b0a)))))) (q (q (q (q (q (w 0x7dc4af800d081a 0x1d4054861680eb 0x25340558001023e 0x34206850f03ee) (w 0x1124387895280eb 0xfe20a7c27f0776 0x21e20afc1d10f52 0x103422981250212)) (q (w 0x4960fb895f129a 0x49414881ed1045 0x1d1c182830b02be 0x88c208861b03ee) (w 0x143c4a680ab0002 0x4960fb840d001a 0x161412388b709a9 0x1d40a7895f024a))) (q (q (w 0x7dc111844d0b46 0x1d6006840d0a1e 0x1fac3f887a10f69 0xa7417b82e8824b) (w 0x7dc4a6814f917a 0x3408f840d0a1e 0x204197407580ea 0x7dc03a83070fc2)) (q (w 0x1d611184110c36 0xcac161879307c5 0x57e208861b060e 0x40bac2f712b1) (w 0x66622c84f8832b 0xbb40cc83030969 0x6542d182a90a1e 0x104430d83610b86)))) (q (q (q (w 0x1d40af894d081a 0x6560fb800d0002 0xeb20ccc00107c9 0x40af894d023e) (w 0x34206850f03ee 0x6641bc83190112 0xda20cac075032a 0xd842e1850f08a6)) (q (w 0x1d40af894d081a 0x654182800d0002 0x1d6208861b03ee 0x47c03a814f0b45) (w 0x143c0fb815f129a 0x1d6000840d001a 0x14ea08fc2cb0c55 0x7dc30680750002))) (q (q (w 0x1d60fb860c8003 0x8141f1819302d1 0xbcc46882af0762 0xc2c049871c829f) (w 0x17f402d8055023a 0x64e06f870a82bf 0x1a6201fc275007d 0x20cc2e04195811a)) (q (w 0x17320ccc61b03ce 0x10c2c181ad8436 0x3fc17187088363 0x10c2c184d30966) (w 0xa220d8c4d30362 0x10c2c1867105c6 0x8b408386ee836f 0x6dc0d186bf0b9e))))) (q (q (q (q (w 0x10c2c186710606 0x1fd42e341b18362 0x160c33885450362 0x160c26981ad0086) (w 0xb8c2a281990086 0x1e0433440438086 0x10120ccc3af0d7e 0x10a0d6c66902b2)) (q (w 0x9c0b0403f807e 0x33c118832102de 0x10e0a987b0804f 0x22da067c2f10f4d) (w 0x14da0a9c28105c6 0xf140b0c26d04f2 0xf2c0cb803482df 0x1e9c1b384cf0fd6))) (q (q (w 0x1cc20cbc29d0bfa 0x1e620d8c2c11386 0x5f41d2802b033a 0x135c1a283b50892) (w 0x133437c84cb06be 0x1e9c31782e70622 0x132426a8467055e 0x102c33384ce82fb)) (q (w 0x132450284d108ce 0x1a820cec4cd09aa 0xd140ce8181055a 0x108431f419d8992) (w 0x133c1e3819d09ae 0x67626a84cd0816 0x6de26a840b0e5d 0xf1c502863509ad)))) (q (q (q (w 0x13420e8c4cd09aa 0xfc0f381d1036e 0x132426683c7033a 0x65c0bb419d899e) (w 0x264c3f589590f3a 0x13541f4840906ce 0x18bc15681810bfa 0x65e26482f1033a)) (q (w 0x18bc156818101a9 0x6de26482f1033a 0xd425d89230931 0xe5413c87e70292) (w 0x9cc1cc84c50986 0x74626484cf04da 0x1344224828b12b1 0xb8c230846709ae))) (q (q (w 0x39426241d589aa 0x25643c781bb01d6 0xf2c1df803509a2 0x130420681d5036e) (w 0xb1c0cb803f03a2 0x67431782b1058a 0x132417884d5099e 0x13441e0817c81cb)) (q (w 0xabc31784cd06ba 0x39626482f101ca 0x105436283ff03d1 0x119c20583cd01aa) (w 0x275407284d50712 0x6c401f417d899a 0x5f6266817d09aa 0x5f426882fd06a9))))))) (q (q (q (q (q (q (w 0x9cc35b84c082fb 0x5cc0c884c510d2 0xec41b08647051e 0x10520c8c0eb0346) (w 0x102426b840108c2 0x1e3c0c8803f0582 0xf8c2fa838709aa 0x6460be82fd0762)) (q (w 0x118401f84090f59 0xd1419c84d7023e 0x13542fa83870322 0x18d401f419182fa) (w 0xb4426b878d032f 0x65c26a419d868a 0x3940c884d10786 0x38c1888748832f))) (q (q (w 0x6440be8433032e 0x3ac0c984c4832f 0x5a41ac827904de 0x1a4c1d182b7046a) (w 0xd841d086470486 0x135c16083b50892 0x13441e1819d032e 0x1354072817d0322)) (q (w 0x6460d9803e82fb 0x60411988570df5 0xfc1a280d5011e 0x9cc260840d0fc6) (w 0x3941e4826b05c6 0x64e26a817d099e 0x10340c9880b09ad 0xf2426a82730982)))) (q (q (q (w 0xb8c072817d099e 0x26b406a419384d6 0x5f426783c90326 0x91c343419781ca) (w 0x51c26284bf013e 0x1304183826d04f2 0x65c204840d007e 0x26b426184cf09aa)) (q (w 0x4a0cec17d0326 0xc64034810d024e 0x9ec06982690dce 0x112436a839500f2) (w 0xb1c39b81470c72 0x9e415a82c30592 0xfc26086a1060e 0xb5c26a8409081a))) (q (q (w 0x4e19c819301ca 0x1a604883070f9d 0xf24140801301a9 0x64c4d680e5099e) (w 0x4e0ce84d702fa 0x1314136802d0981 0x133c1e484d50026 0x5f40c989ad01ca)) (q (w 0x135c09484d08027 0x4c171846108ce 0xa92009c4d50672 0xf409484d10356) (w 0x133c072826f097e 0x12640c984c302fa 0x65a048c3450e0e 0x2762069c09105c6))))) (q (q (q (q (w 0x9ec25f84bb0352 0x34c20684c104f2 0x5f426780e509aa 0x24426281930986) (w 0x5641c5888e8123 0xeec22486d507be 0xd1404884d105fa 0x34e3b184988123)) (q (w 0x34a052c3370149 0x12e433284bb0f16 0x130c3c780eb014a 0x132c1548193135a) (w 0x5f426780e50026 0x34e17e809109ae 0x18ac25c8867007d 0xbf40698335068e))) (q (q (w 0x4c0c984c309aa 0x207a069c09109ae 0xf5c0b0419788c2 0xbbc0cb840d0982) (w 0x12e43b184990f2a 0x34c26883ab0e4e 0x132c04884d708c2 0x64c26189ad0026)) (q (w 0x5f426783c909aa 0x1804267401381ca 0x119c205817d01ca 0x24600984cd09aa) (w 0x1a603487930475 0x26b40ed81df10f6 0xd140be808f0302 0xf2404884d701aa)))) (q (q (q (w 0x102c0be80e5099e 0x133426a84d108ce 0x207c07240918026 0x135426884670816) (w 0x4c266809103ce 0x17ea048c17d099e 0x24604882fd0026 0x1084266840b103d)) (q (w 0x135426b8461099e 0x2440be801301ca 0x246123846a8027 0xfa069c24508d5) (w 0x1f7401f40e5904e 0x128401d855082fb 0x12d401d85a28327 0x6762f784fa832f))) (q (q (w 0x79403f8083065d 0x1814047833b03de 0x6ae1a2878e8107 0x414276864b0a11) (w 0xb8c13685590212 0x11844ca84cf0356 0x16fc0bf856d0d4e 0x10ea0d8c2e304d6)) (q (w 0x92a0d8c1b107a6 0xb8c13581b102ba 0x96407684e08367 0x6de27e833b0692) (w 0xd6418186af0945 0xc044b18567036e 0x130c04681b304a6 0x9ac13888a509fa)))))) (q (q (q (q (q (w 0x6c40ae82e304da 0x6de18485a48367 0x157a0ddc08d0025 0xb8c136855b08ce) (w 0x128c0ca84fc83a3 0x229408581050986 0x574171826d10a6 0x6c60d980eb0362)) (q (w 0x6ce26b846109a9 0x7562b084610abd 0x19240d28699011a 0x9b407581050366) (w 0x1b2c0ea41d785c6 0x9b422686490366 0xb9a0edc2e3020a 0x42c11641dd8f56))) (q (q (w 0xbfc13341e585c6 0xb8c13681d483d3 0x7ae138864883ab 0x7b62de84610b75) (w 0x79201cc0390d01 0x42c0eb41e58606 0xbf411641ef85c6 0xbdc17341ef83de)) (q (w 0x171423085c283f7 0x7fe1fe803e83fb 0x6c40d1844f0649 0xb8c0f781c5034a) (w 0xd6422d889c8363 0x92c0d881b705ee 0x7140eb81fd10a6 0x6c617181ef0346)))) (q (q (q (w 0x4a417141d7868a 0x11d2094c1b103ae 0x137a0d8c2e3038a 0x17ca0ebc4a10072) (w 0xe40b541ef81e6 0x42c08284570073 0x13ea0fec12905c6 0xe4126420984e2)) (q (w 0x94c3a1803983d2 0xb8c138845710a6 0x7f4126421d8252 0x94c171821d0212) (w 0xe20fec12910a6 0x115c0fe8263051a 0x214c12982e304e2 0x87c14840398252))) (q (q (w 0x6fe130826d037e 0xb8c130825d0455 0x876079819483fb 0xe609480390199) (w 0xb8c0e2821d0349 0x692094c1d5019a 0x113c0d181c50316 0x6920c5c0cd05c6)) (q (w 0xbdc18181b703de 0x9c4324818b045a 0x3340d981d505c6 0x6940ca86488317) (w 0x62c075810b020a 0x62e17181d50366 0x18640e8813308d9 0xb8c14880eb0212))))) (q (q (q (q (w 0x143412641338072 0x10f41a4808d0156 0x111437d844703a2 0xe4111813303e6) (w 0x94a099c2e304ba 0xe4099826b0c32 0x115a099c2e304ba 0x13420cac89f0c32)) (q (w 0x135430c81f388ce 0x97401c81950266 0xd143be413385c6 0x135423384d1032b) (w 0x65401c42218072 0x62a118c18b032b 0x8c40e58707068a 0xb8c0c5813302fe))) (q (q (w 0x92c19486488267 0xb8c226826b04e2 0x62e3c6803f03aa 0xe20e5c78d007d) (w 0x85409881ed0316 0x19320c5c1b303aa 0x227c1f1864903de 0x6cc0ea846107a6)) (q (w 0x1e3a0f7c1b1034a 0xb8c0948649020a 0x21a2094c1ef0366 0x4a20f7c26b06c2) (w 0x4cc01c83b10316 0xec401c4129832a 0x19240fc86368317 0x42408281db09e6)))) (q (q (q (w 0x76e0ea82e301d6 0xd1c14883dd06b1 0x1b2c279820f04b6 0x74c171844d0c96) (w 0x6cc0ea82e303d6 0x9ac12581d303b6 0x4c40f681ef007e 0xb8c0bf812b03aa)) (q (w 0xa6c1c141db8072 0x7b4097844f05ba 0x6dc17681d50262 0x76c1ef82f7134a) (w 0x62c0d88133032a 0x197412641298252 0x9c422b808d02da 0x7f4110885304a6))) (q (q (w 0xb8c09480cd03a2 0x5ac38d89168253 0x42c0df413388ae 0x9ac13882530266) (w 0x112419d843d0692 0xe4094822b076e 0x261a099c2e303fa 0x5fc171887304d6)) (q (w 0x98430c416b8072 0xe4171813302d6 0x17cc32441338252 0x754148889f01d6) (w 0x6dc136821f0366 0xb8c0e083e305ee 0xe409482510766 0x17ca0b5c133019a))))))))) (q (q (q (q (q (q (q (q (w 0x75413886490e36 0x5ac171825f0366 0x6c41f182f7036e 0x33412881c10766) (w 0xe417181290266 0x9c410e86488253 0x7940d281b303aa 0x33409482e30386)) (q (w 0x4ce0f984d4819b 0x115c135864b04a5 0x5ae0e882e304e2 0xb8c0b5819f0499) (w 0x3343db8133019a 0xb8c34b80390252 0x1834066c0d50073 0x4a60de822c81ab))) (q (q (w 0x12f2099c0390ca1 0xe4394416b8072 0x166432c856682db 0x62e314816d0b4a) (w 0x12620cac6090a95 0x12ea0d2c49d01ea 0x3de0d280ff01ee 0x1cf20d2c2470d19)) (q (w 0xf4436f41b18072 0x6de01c88ea8367 0xb20dfc0390fc9 0xc1c01f402d8072) (w 0x7460ec803e8383 0xfa0eac403007d 0xfec01f41d987f2 0x7961b0803e83b7)))) (q (q (q (w 0xfa0f5c3e906cd 0xfc401f41ed87ea 0x7ce01c828883df 0x106a0fcc0390831) (w 0xe420b41fd8072 0x85601c841c841f 0xfa10ec30b007d 0xe421c421f87e6)) (q (w 0x77e0ef803e8443 0xa120f0c1e1007d 0xfa4321422b8072 0x8ce1f484f68463) (w 0xd9211cc6ed007d 0x1d1c01f423b87d2 0x9363a4803e8497 0xfa0fac3e903e9))) (q (q (w 0xe41f542518bce 0x966248803e84a7 0xfa071c0e3007d 0x1f8401f425b8cd6) (w 0x97e01c837e84bb 0xee2130c3e9064d 0xe41ec42818072 0xa1e411803e850b)) (q (w 0xfa144c5e5007d 0x222c01f428b8fb6 0xa96458803e8523 0xfa15ac0390c9d) (w 0x1e0c01f42b790d6 0xb06369803e857b 0x243a16ec8fd007d 0xe42ed42e38072))))) (q (q (q (q (w 0xc1e48f803e85d3 0x196a184c039134d 0xfa44c6430b8072 0xc5e1f48926861b) (w 0xfa190c3e912e1 0x1e4401f432593aa 0xca61f48a06864f 0xfa195c3e90f79)) (q (w 0x55c01f43559412 0xd7e1f4896682af 0xfa036c3e900d9 0xfa430e40818102) (w 0x86010803e86c3 0xfa070c03901c1 0xfa426e43658d42 0xda601c875c86cf))) (q (q (w 0x22aa1bdc0390e01 0xe435d437f8072 0xe8601c885a872b 0xfa187c3e9061d) (w 0xfa4059437d86fa 0x79e1f481e68167 0x246a0e7c039039d 0xe6401f43ab8072)) (q (w 0x1361f4804c8733 0xfa11bc237007d 0xfa42a343b38f92 0xee601c8832876f) (w 0xfa004c3e90011 0x78c01f43d78b72 0x47e08f803e83c7 0xfa1ecc62d007d)))) (q (q (q (w 0x57c01f43db8c3e 0x1f601c807c82bf 0x52a1eec0390e31 0xfa40d6414b8072) (w 0x22e045803e835b 0x4d601c83e90269 0x6421efc679007d 0xfa01cc3e90072)) (q (w 0x147c01f41918be2 0xfe23b803e87cb 0xf9e4be82130b41 0x3321f4c90b0199) (w 0x175406643eb83e2 0xfce0f380cc87e3 0x3321fac3c90199 0x104c06643f99282))) (q (q (w 0x159c1e4856c87f7 0x100e1b080cc87fb 0x332202c3cb0069 0x23fc2d444078002) (w 0xea61d48220882b 0x105e2af818f0c69 0x11a4059876d03cd 0x9ac2a684170ac2)) (q (w 0x105e1b0855f031e 0x105c1db818f0805 0x13ec138854c882f 0x106e06c84fa8833) (w 0x79a20ec10501bd 0x2c442644398a4e 0xb0c1b2443b8202 0x10fe4be80cc887b)))))) (q (q (q (q (q (w 0x1302223c16b0ac1 0x137c13884fb01da 0x153407d84c0889b 0x76a226c4df089a) (w 0x2bc066444f80fe 0x11363b1844c88af 0x128407980ff0831 0x154a20cc4c1089a)) (q (w 0x9dc21f444d888e 0xcf4156887c88b7 0x11a4293808288c3 0x115e2af854d08ae) (w 0x115c232c10910a1 0x119222bc33d08c2 0xba42994461868e 0x1064233c27508cb))) (q (q (w 0x153406f843f0942 0x10fe3b1845708c2 0x15342ad81b501c1 0xe4c21a821481c3) (w 0xe1c38b856101b6 0x641c1835b03de 0x182428b854b002e 0xdc20c8305043a)) (q (w 0x36c345831881b7 0xa9c15682b10aa6 0x1994317855909f6 0x17f417887a7006e) (w 0x1cb423080df068e 0x10fc229860d06c2 0x36e2af8419031e 0x9f42ad87f50a65)))) (q (q (q (w 0x67420c81010f1e 0x128420c854d01be 0xd1c06d85510ec6 0x1abc104419d8112) (w 0x128418c8089033a 0x36c2a884c10ec6 0x1b741ea8558833b 0x153413e80e30a66)) (q (w 0x9dc138878f0a96 0x34210ac4a10202 0x63c17682fd01c6 0x152a068c60d082e) (w 0x37c20c860908ce 0x3441ac81090a9a 0x36c3b184a10326 0x6740e08553068e))) (q (q (w 0x85427d40d1882e 0x36c2a8876301a2 0x3461a3860d082e 0x34414d818f05bd) (w 0x67606d85510552 0x13ec08080ad01d1 0x145a056c0370076 0x6742a9825b05c2)) (q (w 0xc441a384170ab2 0x3441518315015a 0x128406d85510c1a 0x98c07040ad8ec6) (w 0xecc1da8449059a 0xc4405681e5049a 0x1064306834701a2 0x2b620b87630942))))) (q (q (q (q (w 0x64c30482750a95 0x34620c827d09f6 0x9c4135819509f5 0x1ecc29940e18832) (w 0x119201ec03d0076 0x384068854d01be 0x154401e84190aa6 0xf63b184a101b6)) (q (w 0x10640e082e5028d 0xf421d84fb082e 0x13ec21d845a807b 0x63c056803d0076) (w 0x36c2a887630942 0x2b61b08020807b 0x25ca068c2430c31 0xbf40ac40018002))) (q (q (w 0x38644c80cc81b7 0x36e06d83bd106d 0x7f20acc3cf0199 0x272c0664193870e) (w 0x1ff410785a2832b 0x7f6109820e833b 0x6da10ac96d0199 0xf143124263878a)) (q (w 0xe4e13d841885cb 0xd21dec1e7036d 0x10ac13143d587d2 0x97404082a484c7) (w 0x92c19c80688103 0x204034c17d0382 0x10d6192836284bb 0x70418c843f8546)))) (q (q (q (w 0x25c20d425d84ba 0x27c20c825d0112 0xe5212ec1c1065e 0x14cc137854d01be) (w 0xab42a888b3014e 0xc6426f829b031e 0x1e412d854b09f6 0x97428b82c10176)) (q (w 0xd9419782a70062 0x1e619c81c10832 0x2252053c40103f1 0x7e630781b90b66) (w 0x146a107c387041d 0x161a05dc0bb017a 0x33212ec47f0dd2 0x108406642c1878e))) (q (q (w 0x115e20480cc8837 0x6fa22dc33d1075 0x284c06644658786 0x11a600780cc88cf) (w 0xd2158c2b10191 0x562070c27901c2 0x25140664471801e 0x11f64b080cc88ef)) (q (w 0x97612e847f0ac5 0x19f223fc2750295 0xf74285448784ea 0xb8e17184fe8923) (w 0x5ae282816b0a21 0x1e3a24cc90b0d2d 0xf3c48944b3868e 0x153a25dc035080a))))))) (q (q (q (q (q (q (w 0x10143e944bd84e6 0xe0414c8295006a 0x9bc25fc5650722 0xe0420344c184d6) (w 0xf241c882750aca 0x134e2068594880f 0x14021fac58907ea 0x9dc14a8293016a)) (q (w 0x101c01a83f50702 0x18c21fac3910b12 0x10b42cb858b047e 0xe441c08421011e) (w 0x134c3b8423f87ea 0x9d4202823f0982 0x162c15680c8847f 0x131c07a808d075a))) (q (q (w 0x8fc2b284c10aee 0x14021d6c3f5053a 0x12fc1d683f584fa 0x6140f9423f847e) (w 0xc0c0838128875b 0x101c35784a6880f 0x1592203c4c70376 0xec07782750ce6)) (q (w 0x131c127815281df 0x1afc08585970aee 0x129c18181bd045a 0x163c20384e501de) (w 0x34441040ef847e 0xd2c46f81fc81a3 0x7f61d783e1070e 0xfba127c1e50a81)))) (q (q (q (w 0xa64111824f0012 0x134c11f858f052e 0x1592004c0ef0b12 0x2600480ef84ea) (w 0x15941228153098d 0x15dc00484e504ea 0xa6421583ee8013 0x9bc0044153852e)) (q (w 0xa5c14a83228013 0xa5414980b4852f 0xae414e80c88647 0xfbe14e86a287c3) (w 0x1622203c23f0b1e 0x2429c84070646 0xc8e13b85008013 0x4ac16644078012))) (q (q (w 0x9f420381e510d2 0x24280823f0b1e 0x8fe11f858f0762 0x54a0fac3af03e9) (w 0x159211fc23f0822 0x24280823f04ee 0x8fe1e3841a8013 0x162c14bc431052d)) (q (w 0x101e2b28501064a 0x106e2b282970a01 0x70436d86f5029d 0x9f413a8406885b) (w 0xa5e14b83f4880f 0x101c2c6841302a5 0x14e21fac0ef0012 0xa6414983f506ee))))) (q (q (q (q (w 0xfd6004858d0826 0xdde14c829306ed 0xe02203c5dd0a71 0x104c160838184ea) (w 0xfd42c780090b1a 0xfd42c783c7080e 0xa4c004858d0826 0xdcc2ca40098532)) (q (w 0x7cc07a84c68583 0xc8c00485910352 0x1632191c5950426 0xc8c2bb437386ee) (w 0x162a191c26b0a72 0xdca1bbc3c50502 0x7dc1bb808103ca 0x159400485910a72))) (q (q (w 0xc8c26984bf0b1e 0xc8c2b284d302a6 0xdce0f288e88647 0x279a087c1e5021d) (w 0xa4c16043778382 0x242c8858d0532 0xc8c21580ee8533 0x10c4040858a8583)) (q (w 0x7dc0f282750aca 0xa6416083810646 0xa5c2c542c18646 0x11ec1ed821d0db6) (w 0x54c0f281650e66 0xefc2c782990646 0xb0406683c30b12 0xc8c07780090b22)))) (q (q (q (w 0x9e42a7400989a6 0x91427840ef8012 0x153c13984be82a7 0x2425e41658012) (w 0x163c0778164852f 0x24f435f40ef864a 0x79409c82bd0d72 0x74414388428273)) (q (w 0x9ec20d412b8256 0x153c077858b04e6 0x9ec28040ef8012 0xa5414982de82cb) (w 0x10ac14b856483a3 0xa4e165862e850f 0x153c0e8804502c9 0x115c2ca41658012))) (q (q (w 0x3bc0b28589001e 0x59629c80090a9e 0x16442c783ef0b11 0x5941e283cb07a2) (w 0x103c0bb41658a72 0x5942c683cf01de 0xa1c004854f0a72 0x242a7827901de)) (q (w 0xa2c11e88048013 0x4fc0f2800503fe 0x11540c340ef81ca 0x2534033836e82cb) (w 0xf440ce406792be 0x21140b28067019a 0x76413b810707fe 0x68c14782b7038e)))))) (q (q (q (q (q (w 0xf8c0ad852502e6 0x201417e878f0762 0xc142fe802101c6 0x5341c3812f01de) (w 0xc0f2801904a2 0x39409f813d006a 0x38c3be887480cf 0x19c2fe80210746)) (q (w 0x9440a681e50032 0x66c402406781ca 0x19c0f2814101ca 0x3be0f2880480cf) (w 0x3bc019875b04b1 0x4f60728251029a 0x81c09c812b0511 0x79407182fd0416))) (q (q (w 0x201409e806701ca 0x38e188806783ca 0x3740cb870b0881 0x41c06f88450376) (w 0x9a413c827d007a 0x8d4146875901d6 0x1b541ac81ff0486 0x72c07184490746)) (q (w 0x9640198693055e 0xce07781e5076a 0xcc03383110499 0x19e4b1804e8067) (w 0xd4007842b00a5 0x9cc190405384f2 0x3be13c87b881c7 0x2ca095c0f50be5)))) (q (q (q (w 0x144209cc1e70566 0x2e405f84f508be 0xc8420f80b3013e 0x1584168833109ae) (w 0x79c1d2841f01c6 0x144205fc0b30272 0x9ac19041398bb2 0x4fe22a818c827b)) (q (w 0x58c01a815b06a2 0x107c0f38321017e 0xa8c0c983828283 0x50409781310b7a) (w 0x4640b1803508a6 0xc840b380b30d92 0x161c10980bf03ce 0x107c0718561027a))) (q (q (w 0x4e44e7413d93a2 0x524064805b096e 0x4f42d2829f05d6 0x107c05986c90232) (w 0x58c01a816702b6 0x4660f38321017e 0x4bc09883850b79 0x115416f829b027e)) (q (w 0xa9c0ad80e30ac2 0x58c01a8045073e 0xae42d28321017e 0x107c0f380b30232) (w 0x2fe20f8321063a 0x2fa071c7f513c1 0x4be05981198872 0x31619887c70189))))) (q (q (q (q (w 0x4e60598527017d 0x24c411a83b5106d 0x4fe0598402827b 0x131425280f309fd) (w 0x25438a40f781ee 0x3cc3b184b68283 0xe52079c5111376 0x1b1c4a2414981f6)) (q (w 0xa8c08d80c30062 0x704152831900fe 0xca018c181011e 0x1fe15183190382) (w 0xa44152822502f9 0x79403f88050066 0x58e0bf814a82b7 0x2406e804101b1))) (q (q (w 0x106301877c8013 0xb320b2c51d0199 0x9cc4f040418082 0x23c0ef898482cf) (w 0xc94500417383ce 0x59c0b9827302ef 0x24c409e889282cf 0x160409584d0827b)) (q (w 0xd413b826b0a16 0x167c0b3855b04ea 0x39615180e482cf 0x4f60b3813d125d) (w 0x6e03f801b01c9 0x4f403fc9790199 0x39600d817904e6 0x17f402e840500fd)))) (q (q (q (w 0x9cc2df80e50b3e 0x124a072c13d0036 0x25e2060c0c10186 0x9e41ea416784e6) (w 0x5e6108831282e7 0x175a0c3c80d0dbd 0x56a0c6c67d0066 0x8440a440938126)) (q (w 0x1754019860e8293 0x67632c86de8337 0x72e20886cf0add 0x11fa09ec13d1401) (w 0x30415241d185a6 0x3c436b82a48183 0x116c277826b0b02 0x1aa2078c0890382))) (q (q (w 0x704078850b0672 0xc6421f806881e3 0x1a60e080f10182 0x56c060c0fd08fd) (w 0x332078c069027a 0x1a409e848702ce 0x4f406040f181e2 0x3940e840c180d2)) (q (w 0x3961398069027a 0x4f43f8830700fd 0x304072827300d2 0xfc2fc40c184ea) (w 0x25e418a80cd0baa 0x3040788069027a 0x142c22588b4807f 0x9e404c803509a2)))))))) (q (q (q (q (q (q (q (w 0x3c404480c1007e 0x28a01fc26b0b02 0x7dc000406981ae 0x26620883b88003) (w 0x2102051c4790cbd 0x138a060c0290576 0x8e2072c5630ce6 0xac2060c0c10576)) (q (w 0x3c07040f1853a 0x188c01a40e181e2 0x141c33d8057027b 0xbdc15d87d505ce) (w 0x103c2be84ad016e 0x2314060826d01c2 0x8ea070c27301e2 0x30407085ad01e2))) (q (q (w 0x1bc435a898e81c3 0x3c601482bb081e 0x1d3c0ac86f10b6d 0x30400782bb01e2) (w 0x9e401a802901c2 0x59e0b7849a81e3 0x59c20786f10af9 0x3c42c085630b0e)) (q (w 0x9b407080c10576 0x9b405e83f70052 0x9b413d83f681e3 0x1d3c204850e82cf) (w 0x13ca0b7c4ff0a16 0x1024038857304be 0x3c13680e50e9e 0x97c25840e58182)))) (q (q (q (w 0x3942c0856f09de 0x15c01a85d302de 0x3c01b804900aa 0x9b40b380e10182) (w 0x9cc05b80f108c6 0xaec19f83308093 0x332024c7570092 0x7ec43f4055861a)) (q (w 0x8ec2d688a1019a 0x12401782751282 0x2de02b82bb0de2 0xaec05b833906c9) (w 0x15e02b82bb0fde 0x170a05bc94107e5 0x15642bf856d11aa 0xce429840c18b8a))) (q (q (w 0x39644c83f281c3 0xbc15d81a10749 0x332017c0e10052 0x30c02480811142) (w 0xbc44c836301c2 0x20202bc057006a 0xd8c02b80f19282 0x12407080c3005e)) (q (w 0x1261af80cc805f 0x38401486f1005d 0x23a444c40298576 0x1a0c4cf402f806a) (w 0x1f1c014811d0052 0x3860e0832e80af 0x59e1b181ed0e6d 0xbcc1d8802b029d))))) (q (q (q (q (w 0x53e18585d08057 0x3320b7c4850199 0xcec3be41a18cc2 0x84404681ca83a3) (w 0x9e42eb41cb89a2 0x77e1e8869683b3 0x23040f6c2b900ad 0x7fe1e8869e83f7)) (q (w 0x81e2cc83c30b55 0x15e4105c7fd03e5 0x8d60e986cc844b 0x33211cc63b0199) (w 0x20fc066423d862e 0x9b41318418849b 0x4d6208813484a3 0x15d212cc6c50199))) (q (q (w 0x33212fc5730c6a 0x18bc1c6426380ee 0x8b42ae82c50386 0x13d20e1c2f70f1e) (w 0x12d2116c4b701f2 0x10f213ac4f301f2 0x99c27482f90322 0x33411185930862)) (q (w 0xdbc1e280eb04a2 0x9ac270422384da 0x1d8c00980ed0446 0x1c1a076c26f006a) (w 0x1ee13880ed00f6 0x26f40e28011008d 0x3ac3b1870700f6 0xd1c38d401184e2)))) (q (q (q (w 0x143a023c2710022 0x10341f4407b93a6 0x108c1b289b681db 0x3b40cf80f3017e) (w 0xd643c782c300f6 0x4438d8461008e 0x4c138826f006a 0x46136841901d6)) (q (w 0x6fa023c0bf0199 0xf7c010407b878a 0x874227406380c6 0x3b64c480cc817f) (w 0x1dc2079c30f0631 0x1d406641c5801a 0xc60ad80308447 0x1b448586350459))) (q (q (w 0x40c1ac878f04ea 0x98405880350026 0x3ac07485fd04fa 0xce43c783e880db) (w 0x1b402c805b006a 0xc6407584190822 0x1404b82a301e6 0x440e2406d84f6)) (q (w 0xd445c827b0832 0x56c07387b504fa 0x1fa073c09700da 0xe1c2e982ed050a) (w 0xe0c45c878f06b2 0x5c02d8063006a 0x3a413d827d0096 0x3ac036815b01ce)))))) (q (q (q (q (q (w 0xa8c04b80030022 0xc408c80f280c7 0x25c00282a300c6 0xfcc09c80cc8063) (w 0x16401a805b1206 0x32a02cc031061a 0xc3b182ff057e 0x9ec05b4005800a)) (q (w 0x9f401a87b51206 0x1992031c03100b2 0x3e4271406d8586 0x1b403fc01f094a) (w 0x18c36c80110026 0x9f4018823b0006 0x3a413b800504ee 0xe04b80eb00b2))) (q (q (w 0x12c13b800501d1 0x27ea002c0eb012e 0xfc2025c9af01fe 0xd9413b804b0062) (w 0x6443c780130586 0x3ac008800305e2 0x1d41c94005800a 0x82002c031000a)) (q (w 0x1400183590d2a 0xd8c125405981d6 0x99c02c81c1064a 0x3ac0188003000a) (w 0xfdc3b180f68007 0xc018c011000b 0x16600883f68007 0x125c20c87d10101)))) (q (q (q (w 0x9ec29780bb023a 0x51c04f80bd0162 0x18e3f480030022 0x2ec24b87d10831) (w 0x2f4058827b0a5e 0x1fa40018011013e 0x2172031c0630382 0x7c036c2ff0672)) (q (w 0x3e403684a4803f 0x4400f84e30026 0x7e0758063109a 0xc2031c41102d9) (w 0x544011406d803e 0xfa2011c06f00e6 0x1fc3ff84b305e2 0x44075801300ee))) (q (q (w 0xd413d841901ae 0x841ac406f84fa 0x219c2c3407381d6 0x1fe2b184e30b0a) (w 0x1fc07d812109e5 0x1d1419a834704ba 0x1cc00880eb04ce 0xb2401140738026)) (q (w 0x144246800301d6 0x1bc03682ff00e6 0x3dc3b180590007 0x94a001c0110006) (w 0x7a402540238786 0x3ac00f80130c52 0xe01880030022 0xe00182770061))))) (q (q (q (q (w 0x2242008c099099d 0x181200fc0db046e 0x372018c0cd04d6 0x19d42d8404b89d6) (w 0x1660f2804080a3 0x116401a818b0cdd 0x8441d680dc80db 0x1ce3be881c80df)) (q (w 0x170a03fc9b90199 0x156204bc5bb078e 0xf426f4099878e 0x2c612388710d1a) (w 0x2de2ad83c10aad 0x13a42d7821306fd 0xa0c06640bb8aa6 0x32e29a80cc817b))) (q (q (w 0x1112073c3cd0aad 0x332074c1d504ca 0x23bc36f40f391ea 0x3e6129857281ef) (w 0x3e418f827906c1 0x174207cc0f9037e 0x3ee2c2855f034a 0x1b9a07cc00301f1)) (q (w 0xeec3b180a90daa 0x9e41ec83570ece 0xdec25140ff8f1e 0x13843b184c3065a) (w 0x15d413c80350e7e 0x15b44b9802101fe 0x3e401982d70ac6 0x4340de80a88207)))) (q (q (q (w 0x2a613c803d0356 0xf415480a506dd 0x2a413c895f004a 0x40c18f803301ae) (w 0x3e401986050002 0x3e40198605019a 0xfdc18187fe8153 0x35c05480eb0d1e)) (q (w 0x3e605984568153 0x3d62bd80f50995 0x40e05482791299 0x19041b687630955) (w 0x40c01a804502ba 0x16a407a857b0ad2 0x2a42d780f90066 0x3e40198605019a))) (q (q (w 0x6cc054c0a90b5e 0x6ec3b1804a81f3 0x13844da888c8097 0x152c1b385750096) (w 0x2a422a85630ae6 0x2ac07d404b81f2 0x84c058856081f7 0x97411540b18156)) (q (w 0x4360dd82008207 0x2c4081803d03a6 0x1312058c0fb08b2 0x3ec058854d046a) (w 0x116407c804b06ce 0xc0c094404b8152 0x12c058c0eb0d1e 0x12e05483d1006a))))))) (q (q (q (q (w 0x56a07cc46d09ad 0x3ee05580d90112 0xecc44881f91049 0x36c1bf84ed0692) (w 0x195424a80c107fa 0xb5c36f80330a3a 0x2a41e880350792 0xf4401a80b10096)) (q (w 0x3442a9404b8152 0x40e46a85b08163 0x15a413c85530162 0x15ec29080f50b5e) (w 0x2a41e880350096 0x1ac38f404b85ae 0x17f43f5829d12b2 0x3442a840a985ee))) (q (q (w 0xa4a058c5790b46 0x8f207ac1f5058a 0xfbc08cc0b30096 0x2a409b878e8243) (w 0x7ac13c80a985ee 0x46606b81190242 0x168c2a888d50b49 0x100a090c5790ace)) (q (w 0x1b7a08cc0b30232 0x1ac30941299172 0x188435f81ad06f2 0x4de17b82790652) (w 0x5d209cc0d10a95 0x1a342a841438286 0x1694036824704f2 0x35c2bc856706a6)))) (q (w 0xfbc308856c828f 0x12c08c8367028e 0x15fc0ce85c482a3 0x11640a883ef0c22) (w 0x12c08c8367028e 0xfbc0f5814282a3 0x12c08c8367028e 0x11982a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,132503634370615),(1,33),(2,12886196257),(3,8043618184635646017659),(4,122407096755090495409217558),(5,86865781137438),(6,10671284279),(7,13893034107),(8,8633625728876219326488),(9,24),(10,114363102060679),(12,127008760782983),(13,129208119517298),(14,65894058065251029718654998),(15,626470506293101325034971873386),(16,121510666289266),(17,544998784414474319),(18,128655075237994),(19,166075409194569132504813759595213343662106),(20,14698537099),(21,132506923425978),(22,67078330368055),(23,69521573542564624594223215),(24,1053962172525101166),(25,129208120197234),(26,1425454),(28,128650981564526),(30,12215099446),(31,131953945624688),(32,139104396075234),(33,127006882013353),(35,138546384887918),(36,6862900429039982198814),(37,72846304009433745954824223),(38,12483256435),(39,17594266632206),(40,623987670721518081381442715680),(41,56221802674417212552634394),(42,126452025417838),(43,8670960626971927199878),(44,1139543212648358002),(49,549502381759848495),(50,76473450358084070613123104),(51,510087517065621115426339807258),(52,981886983817388059),(54,5111707024244113470277465959301151),(55,274842335795276693636498268182),(56,79172824096784),(57,626470506329994801637519245342),(58,15436013623),(59,7986405406),(60,120408737988662),(61,531487985532100655),(62,67077793439799),(63,8855473085557649621050),(64,1017933924792713330),(65,1139539361068925051),(69,4685796223563058870448514441199730),(71,15704932475),(72,6752071343057886732320),(73,1058472916696588402),(75,128658296471663),(76,1053942375812751414),(77,115462613950599),(81,72544183117895441169989662),(82,4612235507614672707613),(83,563016481794580536),(84,8892371099300633362590),(86,995415378242224247),(87,1135009372893569078),(88,626470506329931762238791204896),(89,14630740083),(90,355825057190502431),(91,1080990366620835894),(93,65893172486451144553881631),(94,8855491099956159103034),(95,134150821666930),(96,76170960576741529327845408),(98,66499000662538279307149450),(99,981886983952629915),(100,132505044336838),(101,8855473088856184504384),(102,8188248174),(103,15772278982),(104,76473450479681260552118304),(105,6752017273473676345373),(106,126456052007022),(108,17594266632214),(109,16980517037),(110,17594266599438),(111,12886392889),(112,120960977158258),(113,594267438446011604035787153440),(114,1053968764561678383),(115,1035927977303072822),(116,9335137998011993661554),(118,1035930177064779834),(119,824202164665835546),(120,8486520207831186456695),(121,1135035763588513902),(122,9335137998015349514355),(123,6751918201978455588895),(124,9297717489742125457434),(125,71032914811581907085819935),(126,131956831346800),(127,626470506182420860044167274610),(129,623987670721518081381442707488),(134,531455546046693407),(135,8671010159969080557682),(136,139103993299005),(139,91819019944070),(140,4888632708671743974312644161306655),(141,98416089710726),(142,124804368777350),(143,127008425853042),(144,76169927559073401592725536),(145,8486204900873567969339),(146,8523413689381267292328),(148,128656686375023),(149,2914878327861612371993),(150,194621209395299),(151,1007731),(153,68727396483131),(154,119854485848119),(155,42041724009314086101183383517426622579),(156,5132046387854063081427696917889056),(157,1040455772025577647),(158,783662071370956817),(159,119858982183022),(160,1040451924338860179),(161,1085494518957596854),(162,864758206584152111),(164,292766415063326745),(165,1080990366084055158),(167,1134975284006469735),(169,292766414593589277),(170,128658296463466),(171,72544072504985543616151666),(172,67078128984111),(173,129208119640178),(175,1040456322385174642),(176,12281446446),(177,1080990362594361391),(178,8634004073580612993088),(179,8634098644228810793074),(180,837765199746654346),(181,9298140884737719123998),(182,67078128787503),(183,8855364983773429940254),(185,1080977172548501622),(187,8855495603555853549680),(188,4243043903368260214809),(189,8855365002462174257199),(190,124259512238194),(192,15705260155),(193,34760712756848120325087279),(195,824202164665835542),(196,553969145600098318),(198,1080983769014222959),(199,12214722614),(201,128101225775160),(202,8634112156673135001658),(203,927820696128839695),(204,626470506329994821430339289232),(205,1080983771161706607),(207,16980123805),(208,8486430102299238907934),(211,304567404733485990960005644319),(213,16980517024),(215,842216563175317526),(216,67078129066063),(219,67077927714871),(221,3691241495),(223,64878904459323),(224,14698569842),(225,132505044263072),(228,8634112156677228879995),(229,72542411883648704596860959),(231,9298212981920081854582),(232,1139543212648259765),(234,139104664068210),(235,55011880825167410387869727),(236,131956831871087),(237,134154512908402),(238,1085493967993823374),(239,12952920143),(240,100617327632498),(241,124257364500594),(242,129208120270962),(243,15704481907),(245,15705333875),(246,1058466873409659014),(247,134705409843314),(248,128658297176175),(249,35737886392352),(253,1058466873409667279),(254,5132046387853694033956235599421495),(255,10671218767),(258,1085496716772851885),(259,1080983771161682010),(260,106115086336030),(261,62266764079575724462571552),(263,1049405241550602296),(266,8043618172537393758238),(270,14161174642),(271,134704335839346),(272,563017031416119356),(273,126452025376823),(274,7600923349557583413280),(277,35738154893344),(280,105561103163456),(281,1062974317032202355),(282,36574359992890324420911129),(284,927841586984632398),(285,15436898419),(287,68727396458599),(288,1053947878404218944),(293,138553633423474),(294,9297996769549643268126),(295,1085496718316396658),(297,66528171901019),(298,1139535512979595432),(299,7084369466306188484638),(300,1135026960784539672),(301,990912325082046578),(302,1135012671697158205),(303,1135009368397168698),(305,67077591719966),(307,16980246688),(320,64878568759355),(329,127008425763018),(338,14698102898),(341,33853944816827836330737698),(346,64878367170607),(359,563017031550378087),(362,8043618171432110120982),(364,12886417581),(365,495439944778072078),(366,927828392308236318),(368,120960977617035),(369,7084369466302094639134),(370,106110456291358),(372,292764765259038737),(378,76170813119880326979903527),(384,139104395845792),(388,66527433646136),(389,67078330368103),(390,15436013683),(395,113257684557902),(397,981884780364947479),(400,138550948356211),(402,15772377202),(403,1017933924591100018),(404,76473450479738993033724019),(405,139104395944051),(406,102258943934521),(409,132506990723280),(416,1058466322848374941),(422,126457662595150),(423,864791192201445440),(425,8043708259925788049435),(426,8892389069714046894194),(430,16175161551),(431,837756400364838942),(432,12214788211),(433,15705358563),(434,120960977551474),(435,16980516979),(436,292764215570325529),(437,279807698286494396312000520223),(438,355820107844632593),(440,864791194616930334),(441,71032915284523648158122098),(443,1139539913039536242),(446,8634062612682207576178),(447,292766415130451997),(457,10670751777),(458,292766415130460189),(459,7489927593560938135594),(460,1040445325658185842),(461,864793395250806841),(462,1035930181091385402),(464,68727396458543),(467,8855148803290908991518),(468,1067421839351775292),(469,76171181775474298347446304),(473,1139531664151781490),(475,837769594504372278),(476,67078129016879),(478,128650578870327),(491,1053956124540297330),(494,67078129066031),(496,1085496718316495055),(498,1139540460714762354),(499,8043618185731868467257),(501,1053968770467315830),(508,1035927978041565294),(509,67077592113207),(510,1053955574985515066),(513,100063746351214),(514,11677851755),(522,1080992568060010586),(523,12214755382),(526,100066363957305),(531,7674777888649368551563),(532,1053944577050763280),(534,72846451587898732761792626),(538,126459072700530),(539,594269254011650481460649132062),(541,14698143901),(547,9297978733160364204086),(550,9298140897931858657334),(552,4538444013425616412704),(555,67078330409070),(558,819742004069990491),(559,247715023881977881),(560,13893116061),(562,531487985532264507),(563,8634112141279972212766),(564,113811735363694),(565,824220858578337824),(567,85221747982367),(568,932345736099323951),(569,7600923335263932358715),(570,132506990280849),(571,1135035761441030254),(572,100066162303006),(574,9298212942331757051934),(576,711649014735487006),(577,914281307998478367),(580,8634112134683976319087),(581,1085494517749522601),(584,8855148791199837839390),(588,131955221340271),(591,3357573164031870754841),(601,16174547101),(605,783713204232380446),(621,80273610948728),(632,35738154827808),(649,72846488431801645016768544),(657,14698496147),(659,16980467931),(660,1135026963469000734),(661,126457662603375),(662,16980517094),(666,1080990367291924544),(670,1035941176878686272),(672,132506923581647),(673,1135039062928752751),(676,1135012671696887872),(696,1135020368278282318),(717,1035941176207663182),(720,119859250684024),(730,8043618185727237677083),(746,131956832059503),(747,131956831797359),(751,66196326350660617758793871),(752,129206508986510),(753,126456723071040),(756,9335137998015349252265),(757,508950193568473105),(758,508963937799643153),(761,2914833287466285522969),(764,131956899332294),(766,15503843470),(767,12281847919),(770,128657491705979),(771,131957100691567),(772,409860003831472142),(774,15436529783),(775,131957100494959),(778,16913440953),(780,139104396075196),(788,138553096355963),(791,127007553347786),(797,113261912449102),(798,563016481593065532),(809,1085494517078286505),(811,62871780463815627174445190),(816,1035941174596984862),(817,1053955573106466846),(822,927847083804196911),(826,4612230989720387518496),(827,1139543212312363181),(829,8486340030308973068315),(830,131957100232815),(831,562985691509030944),(834,562985691307573277),(836,76170960549704536656117807),(837,83015275634702),(840,8633941019887026421824),(843,1581102),(845,38219726835336763110071001809206763552),(847,1302574),(850,4362543159),(851,1053944579064004651),(853,1531950),(856,129207784136843),(857,1058466322848465038),(859,544971292731113504),(864,1139544862318485724),(867,139102919475402),(870,4464643520833666670617),(872,553978492321464352),(874,139104060407989),(879,1499182),(882,115462613680263),(883,7084401006900703273116),(885,1058466322915647686),(891,7084373980904422686870),(893,139104597270716),(894,936862535503962271),(895,6973675491067398676618),(897,355801964828901393),(898,1139543211641249949),(899,14765531281),(902,100610615795727),(906,1040451924338589843),(910,127007687565462),(911,62871780463815627778539664),(914,139103993348303),(922,132504104468625),(923,127007687368839),(925,115462614106247),(929,139100838690973),(935,549504033309073455),(936,16175169766),(944,132505916383377),(945,1286289),(946,12214345785),(962,132506923581659),(967,16175038624),(969,15906595026),(971,127558852821199),(977,1058460275534078091),(983,1040455772629557383),(987,139104396075177),(993,1085497266528444587),(994,211686776753045521),(997,409845160357371918),(998,114363102011527),(999,139102919475354),(1003,98416425255046),(1004,120410550648986),(1013,127008761307302),(1016,8523413689381267292294),(1018,508942495779250208),(1019,127558852665510),(1021,4169459592354651783182),(1022,927847088569040953),(1027,78617229123610),(1028,927828394320977935),(1031,4612194960922563051549),(1035,7600923336362504347663),(1037,837768498281513018),(1040,544971293066715168),(1045,8892141388779454971934),(1047,932325396946477086),(1052,66499000698567076326113426),(1054,1058466322915647630),(1055,1135009371282956318),(1058,1058472916629209118),(1059,1058432781837066270),(1060,1058432781971808286),(1063,15772295338),(1071,72846488431799445993488416),(1081,124806650757288),(1088,67078129041473),(1091,1040418382992457758),(1092,1040418383730794526),(1099,8486430115490425069607),(1100,128658296397871),(1104,128655343706227),(1105,517946396499173398),(1108,114363102134414),(1116,128656685785135),(1118,644064778452729887),(1121,9298212941231439978587),(1124,1085496717511090311),(1126,562985691509096480),(1129,132506923524266),(1130,4612230989720387510304),(1132,508942495779258400),(1133,8855419042361449373723),(1138,132505916399761),(1139,132506722099376),(1140,8670987648569691291822),(1143,3357663238224448061471),(1147,819740898450939932),(1152,950326597691981850),(1153,126457662529583),(1155,4464621008333423632416),(1162,15503843343),(1164,8523328057208417288223),(1169,3947895998188370518033),(1172,62264107338591097627869215),(1174,8634098644228005576842),(1178,126454441369630),(1181,864793391291850816),(1184,126456051982451),(1186,138554170097787),(1188,1053955574985613390),(1189,1139535513248047272),(1190,119858982215770),(1192,1053944577990287390),(1195,9298140900131283918875),(1196,1085494517749637296),(1197,1053944579600900150),(1200,1135035759562022942),(1201,7600896314764337471503),(1204,1058445978594369566),(1206,981886983952359454),(1209,102266796171322),(1212,131953610121328),(1214,981886985562972214),(1215,981883686357368922),(1221,124806851911818),(1225,131956899332303),(1228,981897980947685454),(1239,981886983012835344),(1244,1080990366889271354),(1251,1135035764393869423),(1252,1135033563760001135),(1253,1053968769125048378),(1254,1053968771272532058),(1262,1035947773545898086),(1266,102262836756595),(1267,1139539913039560911),(1268,981871590654828571),(1270,131956831354991),(1277,981890284366291008),(1279,1139531116342124698),(1281,1053968769527701568),(1282,139104396034255),(1286,76473450479738993235148974),(1287,1035941176476033082),(1289,1053968767246000158),(1291,76169927532036406706036751),(1293,1058466322848465050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539508 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x51e38283b310e5 0x8e408c802101fd 0x1920a8c04b1332 0x1ff42d181ab06ae) (w 0x1640a888b90dbe 0x16608c804b0af2 0x54638283b31035 0x1b5207fc11f01fd)) (q (w 0x36c0a188730776 0x47c07f827f0ca6 0x16408c80d7053a 0xe2c0dc88e680b3) (w 0x5d608b87ea8287 0x139c009821b06fd 0xd43e284a90ec6 0x4842bc85a304f2))) (q (q (w 0x12c06b856706a6 0x59c106405980b2 0x71c030898b05b2 0x109c496804300d6) (w 0x17f4054878f12b2 0xe6414e824f05ee 0x35c13c8043823e 0x1ae08c805900c3)) (q (w 0xbdc06482c710bd 0x24642b185730736 0x1660358059053a 0x16a409d84050071) (w 0x16bc14e80f503d6 0x1ae09b83008073 0x12c02c80390b31 0xea4289403981fe)))) (q (q (q (w 0xbdc054c401048e 0x16c42b4800f0b5e 0x12c2cc803900c2 0x166201cc0590af6) (w 0x18602c804b01ea 0x7ac064c1930f2d 0x2534025859900c2 0x154c2bd85af0426)) (q (w 0x15a402880590072 0x16bc01c85530426 0x25fa028c0590af6 0x2ec1a583b30286) (w 0x166406b80db04fe 0xe42bd85690096 0x154c081805100b2 0x15a42bd85af0072))) (q (q (w 0x15ba01cc00300b2 0x12e2b385730046 0x1461b081b10b91 0x12a02cc3c31101) (w 0x65c30440618072 0x1d8c06984f28177 0x1b7a05dc5c90176 0x2cc05d840902da)) (q (w 0x168c2ff82528177 0xe403080bb0b3e 0x1840e5855a80c3 0x18402880230072) (w 0x1322011c0390166 0x1462d18551046a 0x1841b0804b0046 0x115c2d740238072))))) (q (q (q (q (w 0x2cc01c8023040e 0x12e08387428047 0xa744c980cf03d5 0x15ba011c0230072) (w 0x37c08640619232 0x33e14e80ce8177 0x15e2011c0030045 0x15fa069c0b30362)) (q (w 0x34c14083bf019e 0x8c42c085630af6 0x15ba011c0390046 0xe44bc85ab01ee) (w 0x183a069c0390b3e 0x15bc069828101f6 0x34e01180390b56 0x1b7a07ac0f70b45))) (q (q (w 0x1d8c03440fb834e 0xa6c25183191202 0x258c16d80b505de 0x61c0448279006a) (w 0x34c06b856d0552 0xcc30280390336 0xd205ac0f70046 0x12c13c84a91246)) (q (w 0x90c12384730b4a 0x2d42b3859d08d6 0x12e011803301a6 0x16a413c836b0069) (w 0x34c02585990ad2 0x8c01980390336 0x157c24f84d48097 0x137c06f837e816b)))) (q (q (q (w 0x25cc05a840d007a 0x181402580cd129a 0x8c01c80330336 0xd419687f48097) (w 0xe4030891904f2 0xe5c31740618096 0x9e401a815d05e2 0x17e41ad81e50b52)) (q (w 0x11640308569053a 0x12c00780230072 0x33413c818c80c3 0x12c0118039001e) (w 0x24644b9406180c2 0x186030804b129a 0x2f205ac0230065 0x2d430280610072))) (q (q (w 0x2202025c04b1232 0x12c0198605082a 0x8e011803900c2 0x158c2bd88ef02c1) (w 0x27ec2bc83c3069e 0xe601c80230b02 0x8c2b189190af5 0x137a011c0030072)) (q (w 0x914224834301a2 0x100a01cc3af0486 0x1642e4404b8642 0xa9202cc3610856) (w 0x6c0be87d70d62 0x1582030c1e502b6 0x5b42bc40b59042 0x5a205ec2311276)))))) (q (q (q (q (q (w 0x1e144698233040a 0xce419883b105fa 0x2442e840d384f2 0xacc06985c90a4e) (w 0x34a048c0230ae6 0x18f42ba40d38566 0xcd419e833b04ba 0x27c02980cc81ff)) (q (w 0x15bc1e180ff0662 0x5ca029c4090ace 0x102406980530856 0x8c15980230122) (w 0xec43e188d280a7 0x2082048c27f05fa 0x24401140d384ba 0x15ca07fc05301ae))) (q (q (w 0x97a02cc5a300b2 0x159c2b783c30a4e 0x228a081c0ff0046 0x105c109810d8376) (w 0x14c07f80590206 0x166030802280a7 0x201c175405380a6 0x15c19882a1013e)) (q (w 0x8c02982b90672 0x160202bc0bd00a7 0x35c011809108ca 0x58402985630462) (w 0x164029857900ae 0x1fea029c003019e 0x59202bc6a7008a 0x50408b40598462)))) (q (q (q (w 0x1863d780290fd6 0x102420b82130191 0x29e05385748123 0x704030898b0e39) (w 0x406640bd8052 0xb8408e824a8193 0x4740be40ff84b6 0xd0c12d82e10236)) (q (w 0x41c34441038382 0xd4353836d00e2 0xce4195878f04f2 0x1c6204831701ae) (w 0x172413c80570069 0x15e204831700e2 0x332038c3dd0b91 0x14c0f3802300ae))) (q (q (w 0x79c02c80530252 0xdf437b405780a6 0x20e437f8269012a 0x1e4c08186d50892) (w 0x704070873705c2 0x8c02b80530676 0x1854106405981ae 0x262c0f080bf06fa)) (q (w 0xb8407f824b1072 0x70439b833901c2 0x8c02b805300b2 0x184011405781ae) (w 0x2f402b805303d6 0x8a02bc02300ae 0x228c1fe40598656 0x105c06f81bb019a))))) (q (q (q (q (w 0x15c1b0805303ce 0x27c0dd80d880c3 0x15c03c833901c2 0x332030c02300c2) (w 0x1644c940bf8106 0x166029806103d6 0x16407fc2ad06c9 0x16601180610676)) (q (w 0xd842b9839b014d 0x2ea02cc05700b2 0x105c02c81d306c2 0xce407f405780ae) (w 0x184011805700b3 0x15e02a80238006 0x1fa030c0990aad 0x240c36f407f861a))) (q (q (w 0x29e4f680cc8133 0x279405383670ba1 0x1582053c023061a 0x86c2ba810d04f2) (w 0x3341e7803509ae 0x8c18683670b7a 0x9e405b40a7814e 0x175411d87248177)) (q (w 0x29c02b85430c0e 0x19dc13440a78046 0x40e0e886190dce 0x15a053c04d014d) (w 0x7b202bc0a7083e 0x9e42af410d867a 0x15cc01a84d502f2 0x15c01185bb079e)))) (q (q (q (w 0x68c10788e6822f 0x283c200832d03e6 0x45c02b8023061a 0x107c0544119814e) (w 0x44c08a83ec823f 0x19fc11081710556 0xe441e9841f061a 0x29c08c82470802)) (q (w 0x45c10c82170046 0x29c08b81190cea 0x16ec11f85c28227 0x44c0538023061a) (w 0x107c1868194822b 0x7c417b811e822f 0x44c08a811700ae 0x1722089c0a70046))) (q (q (w 0x107c18685bb059e 0x1fe20f807e822b 0x175c08a82130175 0x45403f80570cea) (w 0x15e01180a70226 0x15c011893b00a9 0x14f41ae8a0280ab 0x15c02a80230a6a)) (q (w 0x15e01180ec80ab 0x2ac2d7830b0b4d 0x29e011805700ff 0x13cc055c34301c1) (w 0x2ee050809f0ba2 0x7042de89ff0cf5 0x2ec066809f0816 0x8c06b80a700ae))))))) (q (q (q (q (q (q (w 0x1edc0a840a780aa 0x18a430280550692 0x3c2f685668177 0x3b41cd81f281db) (w 0xe243b184a3036a 0x3b601189dd0b42 0x29c03480bb11b6 0x26bc0d1847480d3)) (q (w 0xd41b680450312 0x35c007827906a6 0x18a430283af0452 0x44e1f386d08177) (w 0x2ec1a980fb0b55 0x10c41138113001e 0x1a605380d700d2 0x2ee04f81c10f9d))) (q (q (w 0x44e03480550aea 0x1b0422481ef1419 0xdb42144115875e 0x454276859d0ec2) (w 0x9e401a87cf0676 0x8a4050842f013e 0xdb425b4115801e 0xcf413c8761006a)) (q (w 0x28408a84f50ae2 0x15c208ac00f0452 0x45405d85cb01f6 0x1a40538055001e) (w 0x23dc36840bb8226 0x174422880ae81f7 0x89c05d80fb0156 0x29c03481130142)))) (q (q (q (w 0xd2034c055013e 0x3c06b827900ce 0x138422f84c280cf 0x4e42b7854b01da) (w 0x1a403385730c0a 0x16ba050c0570aea 0x9e450280351252 0x76c0ea8086814f)) (q (w 0x78410e8095010a 0x1f343d180c709b6 0x4f425a82f90ec6 0x16bc07a827901ae) (w 0x91408384f2810b 0x248c2788267096a 0x6a404285c305e2 0x16bc07a8279006a))) (q (q (w 0x174406a80a70b92 0x28403480550046 0xd3447785a6810b 0x9e401a80cd0816) (w 0xebc1994087940a 0x8c04380d4812b 0x29e386834c810f 0x1a4011804f019a)) (q (w 0x1782055c02301aa 0x4f4256804f006e 0x41c09140bb8816 0x248c13384ad09e2) (w 0x6a405d815505e2 0x102c07e8279006a 0x2140438023019a 0x35405580690142))))) (q (q (q (q (w 0xc2c2de40878046 0x2160118085010e 0x21e00780ef1331 0x21c218831b01b1) (w 0x21603480a1010a 0x70404d811b02f9 0x13a043c3270052 0x279c1b1409b814e)) (q (w 0x3340e0809b010e 0x21c0a785bc810f 0x21403480550046 0x20e2043c02301aa) (w 0x7240e0833b0ec6 0x2524027803b095e 0x8c033842f064a 0x154043800f00d2))) (q (q (w 0x1b7a01dc0d7010a 0x35c033c04f142e 0x21c034803b001e 0x70415986c68077) (w 0x1322043c055010a 0xd8c040409b811a 0x21c07c85608143 0x1a4042803b0142)) (q (w 0xb9a01dc0550046 0x15a034c2f1055e 0x21601d84330c52 0x1fe219862900fd) (w 0xdc2d182fb03b9 0x12d407e804f11de 0xd433f87c50352 0x169a043c5af04f2)))) (q (q (q (w 0x772050c40b01ee 0x169c053c2f7117a 0x2ac23580fc8157 0x21c20580a1069a) (w 0x214066807f048e 0xec21986290046 0x21617b81dc80ff 0x8c314807f01a9)) (q (w 0xa9203fc03b0866 0x3c0338087813e 0x15401d843300ae 0x21a02bc0d700fe) (w 0x5f2033c07f00aa 0x109411781cd086a 0x8c02b8067048e 0x15e03f803b00aa))) (q (q (w 0x10cc070833d01a5 0x15cc02a807f0076 0x36404f80570a96 0x19c04684c280cf) (w 0x183409980570a96 0xee011803b00ae 0x26e4507835d1395 0x14aa02bc0230076)) (q (w 0x19e4f680970056 0xd417b80951131 0x1fe04c827903b2 0x21e10980e70ff9) (w 0x8aa050c0230a59 0x84c1a286070222 0x19c03f80a1016e 0x3e203fc0230076)))))) (q (q (q (q (q (w 0xd413c856112ae 0xec03f85bd079e 0xe4115407f8046 0x19c0f88099010e) (w 0x1fc011803b00ae 0xbc13c80808073 0xec01c837706c6 0xe602a807f0046)) (q (w 0xe42ea83770c0d 0x15403f80230076 0x9e412e80b48073 0x172c01a88c9021a) (w 0x27244e383c1079e 0x19c03f80390b7a 0x233201cc03b0046 0x1b4033c279010e))) (q (q (w 0x10cc01d80230a56 0x1a6a036c0570072 0x18203fc459079e 0xac03640619042) (w 0x20405389cc8103 0x8c01d805700da 0x9e446a80b680db 0xd403689ed0103)) (q (w 0xec01180d700fe 0xd2036c03900ae 0x8c295890300ce 0x19e02b80390076) (w 0x1b403382f70859 0xc9c030406780aa 0xbc014805d0912 0xd8c04b81f1010a)))) (q (q (q (w 0xec02a802300ce 0x1b402b8039048e 0xe4040805680bb 0x8c02e89ed0bae) (w 0x14f414040398076 0x178c1ae857b0ac6 0x27ec06580390046 0xee01180390bc6)) (q (w 0x15ec01d8a030501 0x8c01c85e30ac6 0xec02a83248077 0xec50186908077) (w 0xc01180390bc6 0x15cc21285d08047 0x15442da87028073 0xe74066403b8942))) (q (q (w 0x15e506861880ab 0xc202ec26d027d 0x18602e80318066 0xaa42f587070969) (w 0x103431d8979129a 0x840308001004a 0x9602e803304da 0x152c02ec8ef0d2d)) (q (w 0x942a9855100c3 0x134066402584da 0x2512033c26d06c2 0x2024027406d8106) (w 0xce41978707013e 0x9bc01a80d70382 0x154a012c02500ce 0x5d2027c55100ba))))) (q (q (q (q (w 0x49c2ef405d823a 0x286c14980c5109e 0xf8415c86eb071e 0x6400b81eb0fee) (w 0x4d4014871500ba 0x35c044829d0bfa 0x245406e4017804a 0x105c00b80250033)) (q (w 0x22f42a9401784da 0x5c01280790bfa 0x9202ec26d0a96 0xc2033c01700b2) (w 0x117200bc067002e 0x5c206894d08c2 0x19c02e80d704da 0x9bc2024017804a))) (q (q (w 0xc6136818e804b 0x1e5c0a6826f0249 0x17613681eb0fd6 0x1acc375846f0fb1) (w 0x16414e805d0572 0x9b40ef855080b3 0x19e0ef856680bb 0xd445c81e50f09)) (q (w 0x14203fc49904de 0x16403f845904da 0x19c00b81df002e 0x42028c01700b2) (w 0x15b42e181d30d9a 0x101401a845908aa 0x4600b8031019e 0x7a018c0330ab1)))) (q (q (q (w 0x7e17b848b068a 0x118431788c30905 0x15b42d482f7003e 0x5c2028011031a) (w 0x144008803300a2 0x17400b401184de 0x6ec00e40178022 0x4402880170d2e)) (q (w 0x1b406640118006 0x9b44a081be802f 0x7e2eb8222803b 0x7a019c0110445) (w 0x52a00fc01104de 0xddc057405184de 0x9b4008805480b3 0xc84137832880ab))) (q (q (w 0x6ec2a5405d8476 0x242b4406784da 0xd6c09688e9091e 0x9bc01a813106ea) (w 0xe7428c8391009a 0x15cc1c4826d0a96 0x15bc02a80670ad6 0x130a004c0111372)) (q (w 0x159c13780350be6 0x26136854b0012 0x44136894100a1 0x1460dd8078809b) (w 0x134136801f00f1 0x154c45e8068809b 0x134004826d0376 0x7c01e82d480ab)))))))) (q (q (q (q (q (q (q (w 0x7e136804d00aa 0x7c2ea801d0011 0xcc027401d8022 0x24136801d064a) (w 0x76008801f0baa 0x7e13683250635 0x74004842b0649 0x18a40cf82d4809b)) (q (w 0x10ac218801f009a 0x7ea004c009003a 0x1e1200ec2f70672 0xc9400480110476) (w 0xae0158008803f 0x4401989030d2d 0x1842a9404d8056 0x1340158551003e))) (q (q (w 0x4402e402b84da 0x1a026c02b0012 0x1043db894b07ca 0x7c31483af01b6) (w 0xc026802b0012 0x9bc01780cc800f 0x1b4008836301e2 0x5a004c26d000e)) (q (w 0x7c4136836301e2 0x2600880070012 0x18341368007002d 0x1c008860704da) (w 0x9b40368222803f 0x1c03680328057 0x11841f5402f84da 0x1b4008803d00ea)))) (q (q (q (w 0x7a019c26d000e 0x7c4015404d8e6a 0x44003801f0386 0x70c136804d0076) (w 0x260018009003e 0x226401781d70a95 0x1c008826f006a 0x24085803304da)) (q (w 0x1c172850a800f 0x461af816e8013 0xd200fc00704c5 0x1d40df402b8dfa) (w 0x142c28383c109fa 0xc9410a402f800e 0x141c1e08075005e 0xf0400b80070a16))) (q (q (w 0x1c136850b0a0e 0xbe138801780ea 0x119a019c3af0ea1 0x9b40368075000e) (w 0xfaa01dc02f0066 0x1b401d81050602 0xbc03a826d0066 0xb41e780268077)) (q (w 0x13644f483370492 0x7428281c30212 0x13f41c8802f05ae 0x20fc28785110a0e) (w 0x20fc0d080070076 0x9c401d8075000e 0x144411f8508803b 0x9e03a80070a0e))))) (q (q (q (q (w 0x9c08281c3039d 0xec0178075003a 0x9e0bf85d6803b 0x195a017c05f0069) (w 0x5fc33e403b82fe 0x13e0bf871e809b 0xd202ac17f0fe1 0x5fc02b405d9056)) (q (w 0x17e0bf819880af 0x22a030c17f0249 0x5fc25d406782fe 0x1fe0bf810e80d3) (w 0xd2021c17f0085 0x5fc1b940358bd2 0x12602488448103 0x211c0248033002d))) (q (q (w 0x1c423824d000e 0x1b400f401784e2 0x2400bc26d002e 0x3ac0e1400984e2) (w 0x5c003801d0cc2 0x77c28140098012 0x240038017019e 0x1c01285088013)) (q (w 0x8241388009002e 0x7f2003c26d000e 0x2332004c0e900ba 0x1f4285401786e2) (w 0x7627f850701a2 0x7400fc8d50a21 0x8c27f84fd003b 0xe9c46c4025800e)))) (q (q (q (w 0x8ac12284d90ec6 0x2408140338a16 0x20fc1af896d0066 0x13fc27e8075004a) (w 0x7dc003802306e2 0x7427f40098006 0x1edc0a38102803b 0x25b419d803300ae)) (q (w 0x13f400e883f06be 0x240fb837109fe 0x2600180070046 0x12ca00ec2f70129) (w 0x1a7c00440258202 0x239417b805e8093 0x88c1a280271206 0x9e00480070092))) (q (q (w 0x15e17b802f1151 0x15ac2be88d50b79 0x9c1118049079e 0x24ec1924027800e) (w 0x5da02ec00713f6 0x84c07186b70352 0x126013804900ba 0x27ec1f382fd10bd)) (q (w 0x1241d780250206 0x9c00481f7000e 0x17600385488093 0x18a402e843b01a5) (w 0x2400380270092 0x9e1c483088013 0x88a004c0030011 0x1682024c00913da)))))) (q (q (q (q (q (w 0x2402489e5064a 0x7429580cc8093 0x176004804900ea 0xa9c2d780a509e5) (w 0x15c015883d0202 0x33429582f7005e 0x15cc03a805d0ba2 0x2400380230a1e)) (q (w 0x16ec03a81590092 0x94081402b8012 0x12401580390b42 0x1c01180090a1e) (w 0x9634f84fc8013 0x42015c69f09fd 0x33c003805300ee 0x1362008c69f0012))) (q (q (w 0xd4039402f872a 0x143c00f80db0692 0x13f427f8003005e 0x14c0fb850f04ae) (w 0x1a7c00880070012 0x158c483856e8023 0x7e00380110ae6 0x4403b807b0b01)) (q (w 0x7c003800900a6 0x7cc0c181b6805f 0x7c00882130856 0x14c03b8071005e) (w 0x10ac00880070012 0x6da00fc003003e 0x19b2017c0071276 0x1c004802f019e)))) (q (q (q (w 0x344025402f8022 0x1dc0df81f70ae6 0x7c003800900a6 0x1c0904035805e) (w 0x34406783d103ee 0xbc00f80110012 0x33c2d1401f806a 0x2401a83d1003e)) (q (w 0x19a008c0030022 0x79400d815b0126 0x1c02988450d3e 0x2600881f70012) (w 0x46267814909d9 0x7e00488a1036d 0x9600380230049 0xaa017c1f7017d))) (q (q (w 0x28a015c0070046 0x1b400380230d3e 0x124201ac1f70012 0x1c011807712a2) (w 0xba01cc0350012 0x11dc0048035009a 0x340048035009a 0x514015400d8072)) (q (w 0x1c004857f0482 0x284a017c00d0002 0xbc00f86630122 0x143c0fb800903d6) (w 0x7e34f80070046 0x33416e82f700c9 0x1c01183710a1e 0x1b400f802f0002))))) (q (q (q (q (w 0x1a7c00681f70012 0xc0416e802c806b 0xd434f80eb0a1e 0x240fb801f00da) (w 0x7e00680070046 0x2428489510771 0x3400080070046 0x1b40644001803e)) (q (w 0xb600681f70012 0x15b418081010021 0xbc01683cb1172 0x340048001003e) (w 0x434f85108003 0x5a006c0070046 0x34003802303ee 0x3634f802b004a))) (q (q (w 0x7dc00683cb0181 0x1c01680010012 0x1b7c27d40018006 0x2600380230002) (w 0x420b400d8d3e 0x423484fa8023 0x141a00bc0070046 0x427d893508e2)) (q (w 0x7e0038023001a 0x42ab83cf01a9 0xedc02c4025801a 0x94000897d12b6) (w 0x13ea00fc01f04f6 0x7c422800100d6 0x1442012c0070046 0x142c17b80250152)))) (q (q (q (w 0x3c42288490e9e 0x143c27e84ff09f6 0x8c000800d003e 0x540ab4025800e) (w 0x20bc178804f0076 0x102414e83d70bfa 0x13ec007850f019a 0x10a007c5090796)) (q (w 0x3c00b8409017a 0x3401285090796 0x143c00084fb003e 0x1422007c0070046) (w 0xc00740158772 0x440408030801f 0x7c00680010722 0x4415a85588023))) (q (q (w 0x9ec00680010a96 0x9ec2af4011801e 0x57c13d8054802f 0x3420485fd00b6) (w 0x5c008800f003e 0x54a007c00f0002 0x156c01e84df0352 0x4003854d0a96)) (q (w 0x413d84168023 0x36008800c802f 0x13f427f800b0065 0x3413d80070046) (w 0x41c259800d8006 0x2400582e88023 0x8c008849d09fe 0x2c1ca4009800e))))))) (q (q (q (q (q (q (w 0x13fc27e800909b2 0x2600180070046 0x7fc004400b802e 0x46000800f0aa2) (w 0x2e000800b00f1 0x2b43c7841d0455 0x914005897d019a 0x152c008803d09be)) (q (w 0x3c00080070a9a 0x2413d8009001a 0x600480010726 0x30c000400784d6) (w 0x2e05c80008013 0x2006c2730001 0x9dc000400f8d56 0x5e1a080008023))) (q (q (w 0x200fc2550001 0xfc000402383c6 0x60d78000804b 0x1e4a015c1c10495) (w 0x1bfc37d8449043e 0x2619d80090016 0x3a005c4210b0d 0x240a016c94102c6)) (q (w 0x8ec00783f90a82 0x2504072812f005a 0xda4267402d801e 0xef41e581850afe) (w 0x133a017c007001e 0xef41e580dd011a 0x104400a800f005e 0x137a00ac1e7001e)))) (q (q (q (w 0x5420b402f8f96 0x13fc068850e802b 0x13fc21b8015000e 0x2c2018c00f000e) (w 0xce0078063000e 0x54019832b0165 0x2343fa84d08067 0xcc35280dd001e)) (q (w 0x23426240358062 0xd401880dd000e 0x205c0bd820a806b 0xc40038035008a) (w 0x52018c00f0066 0x105c018802d019e 0xc62088046802b 0xce28888890199))) (q (q (w 0xc41e8809b01b9 0xca018c015001e 0xf44208802d002a 0xc600780310a06) (w 0x1142d2841f036d 0xce0078031002a 0xcc0c280070449 0xc60078031008a)) (q (w 0x1444281888902d9 0x54016800f0062 0xb406780158822 0x1e5c0a680608063) (w 0xc40f580338fd6 0x56007802d002a 0xb62a9803d005d 0xc0068015082d))))) (q (q (q (q (w 0x134440784b8802b 0xbe1d5821109ae 0x52018c2b90a45 0x8c04e40158022) (w 0x6e00d81e502b6 0x13fc2a685f30af1 0xc00987f50047 0x112201ac00f01be)) (q (w 0xebc3db8041003e 0xc940108035004a 0x8c262401f802a 0x7e006801e8043) (w 0x3a00dc0150035 0x1a1426f40218042 0x8e0dd8561007a 0xd6007804501ba))) (q (q (w 0x225c2cd81bb0405 0x3c00f80350aa2 0x5aa01ac01b0042 0x5401a8969064a) (w 0x6c0078903003e 0x3400180210eca 0x7e1d085108037 0x15e4000c1bb0001)) (q (w 0x6040b640218a9a 0x54007800100f2 0x27c15281808003 0x15440dd80d9019a) (w 0x6c45c80150002 0x4ac0074001801e 0xd403c802c806b 0x18ec0078015008a)))) (q (q (q (w 0xc00980210002 0x60400482a48003 0x22e400a80cd011e 0x3c45c847d001e) (w 0x3400d800108f2 0x9c2c240018022 0x34007807f0afa 0x9406f87f5002a)) (q (w 0x54000800d001e 0x540f287248013 0x260008009003a 0x90c18c868b05c5) (w 0xb1c221844903de 0x17f41a2862f006e 0x34019829d05e2 0x4e00a800f0002))) (q (q (w 0x342a683fb0af9 0x60419d80fe8037 0x94009860d07ba 0x24000800d001e) (w 0x4c5024009802a 0x1600280010012 0x1cea004c0690199 0x5c01740138382)) (q (w 0x6a00bc001001e 0x2e002857f0016 0x6200ec08d04b1 0x1314006854d011a) (w 0x15ea010c00109fe 0x6c0058423064a 0x161c010857d079e 0x2e00a8005001e)))))) (q (q (q (w 0x1401180190001 0x66005800d01be 0x644438479003d 0x540068005001e) (w 0x5c00983548033 0xa403c82b90062 0x4e0008015001a 0x183400782f50405)) (q (w 0x3430680cd001a 0x37c0028013089a 0x3400c860d0016 0x5e00680508027) (w 0x5c18d801d088d 0x6430680050026 0x3ca009c015001a 0x1400983630056))) (q (q (w 0x5400680190c1a 0x1334046806e8027 0x3c00983cf0aae 0x2e00680190016) (w 0x70401886e50901 0x2400740138052 0x4c2944009802a 0x80c044800912c2)) (w 0x2c27d85070262 0x3c06f80190c1a 0x1400a8001001a 0x380110006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h95 h97 h107 h108 h112 h114 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2539508 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u155 155),Z2966,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z1606,Z3525,(R u65 Z450 65)⟩,⟨(R u112 Z807 112),(R u102 Z2053 102),Z3967,(R u112 Z807 112)⟩,⟨Z1135,(R (R Z2642 u119 119) u123 123),Z4075,Z1135⟩⟩,⟨⟨Z139,(R (R Z1446 u76 76) u124 124),(R u63 Z3126 63),Z139⟩,⟨Z621,Z1791,Z3901,Z621⟩,⟨(R u82 Z901 82),(R Z2300 u173 173),Z3994,(R u82 Z901 82)⟩,⟨(R Z1178 u119 119),(R (R Z2747 u119 119) u125 125),Z4111,(R Z1178 u119 119)⟩⟩,⟨⟨Z317,(R Z1498 u125 125),Z3222,Z317⟩,⟨Z663,(R Z1904 u97 97),(R Z3923 u76 76),Z663⟩,⟨Z964,(R u102 Z2364 102),Z4029,Z964⟩,⟨Z1223,(R u63 Z2811 63),Z4159,Z1223⟩⟩,⟨⟨Z347,Z1541,(R u63 Z3265 63),Z347⟩,⟨(R u95 Z753 95),Z1997,Z3945,(R u95 Z753 95)⟩,⟨Z1046,Z2525,Z4049,Z1046⟩,⟨Z1277,(R (R Z2907 u119 119) u128 128),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1379 95),(R u63 Z3019 63),(R u65 Z28 65)⟩,⟨Z512,(R (R Z1631 u31 31) u160 160),Z3613,Z512⟩,⟨(R u112 Z819 112),(R u107 Z2103 107),Z3976,(R u112 Z819 112)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2652,Z4079,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1467,(R u63 Z3136 63),(R u65 Z231 65)⟩,⟨Z633,Z1866,Z3906,Z633⟩,⟨(R u82 Z907 82),Z2320,Z4010,(R u82 Z907 82)⟩,⟨Z1191,Z2753,Z4128,Z1191⟩⟩,⟨⟨Z330,Z1510,(R (R Z3227 u125 125) u128 128),Z330⟩,⟨Z668,(R u102 (R u98 Z1938 98) 102),(R Z3928 u76 76),Z668⟩,⟨Z970,(R u112 Z2371 112),Z4033,Z970⟩,⟨Z1230,(R u63 Z2820 63),(R Z4163 u124 124),Z1230⟩⟩,⟨⟨Z352,Z1547,(R u63 Z3271 63),Z352⟩,⟨(R Z772 u111 111),(R (R Z2009 u111 111) u119 119),Z3951,(R Z772 u111 111)⟩,⟨Z1070,(R u34 (R u18 Z2551 18) 34),Z4055,Z1070⟩,⟨Z1286,Z2912,Z1286,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1400,(R u63 Z3031 63),(R u65 Z115 65)⟩,⟨Z529,(R Z1658 u128 128),Z3813,Z529⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u107 Z2198 107) 108),Z3980,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u95 Z1157 95),Z2700,Z4095,(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u31 31) u157 157),(R u63 Z3140 63),(R u65 Z238 65)⟩,⟨Z648,(R u102 Z1882 102),Z3914,Z648⟩,⟨Z935,(R (R Z2326 u111 111) u125 125),Z4016,Z935⟩,⟨Z1199,(R u102 Z2782 102),Z4132,Z1199⟩⟩,⟨⟨Z335,Z1529,(R u63 Z3235 63),Z335⟩,⟨Z699,(R u102 (R u98 Z1948 98) 102),(R Z3936 u76 76),Z699⟩,⟨(R u82 Z1008 82),(R u63 Z2402 63),Z4038,(R u82 Z1008 82)⟩,⟨Z1247,(R u63 Z2826 63),(R Z4167 u124 124),Z1247⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1589 95) 127),Z3325,Z402⟩,⟨Z780,(R u112 (R u102 Z2039 102) 112),Z3958,Z780⟩,⟨(R u18 Z1089 18),Z2594,Z4062,(R u18 Z1089 18)⟩,⟨(R u82 Z1323 82),Z2946,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1412,(R (R Z3094 u44 44) u188 188),(R u65 Z127 65)⟩,⟨(R u107 Z557 107),(R u34 (R u1 Z1669 1) 34),(R Z3895 u76 76),(R u107 Z557 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3985,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1163 95),Z2732,Z4104,(R u95 Z1163 95)⟩⟩,⟨⟨Z308,Z1478,(R Z3199 u190 190),Z308⟩,⟨Z654,Z1892,(R Z3918 u76 76),Z654⟩,⟨Z952,(R u112 (R u102 Z2357 102) 112),Z4020,Z952⟩,⟨Z1215,(R u102 Z2789 102),Z4155,Z1215⟩⟩,⟨⟨Z343,Z1536,(R u63 Z3241 63),Z343⟩,⟨(R (R Z747 u31 31) u143 143),(R Z1981 u167 167),Z3940,(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1012 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4045,(R u82 Z1012 82)⟩,⟨Z1265,(R Z2884 u184 184),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u95 Z1597 95) 127),Z3493,(R u65 Z443 65)⟩,⟨Z788,(R u112 Z2046 112),Z3963,Z788⟩,⟨(R u82 Z1113 82),Z2623,Z4067,(R u82 Z1113 82)⟩,⟨Z1349,(R (R Z2960 u123 123) u125 125),Z1349,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u155 155),Z2998,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R (R Z1628 u31 31) u160 160),Z3553,(R u65 Z452 65)⟩,⟨(R u112 Z812 112),(R u112 Z2057 112),Z3969,(R u112 Z812 112)⟩,⟨Z1136,(R (R Z2645 u119 119) u123 123),Z4076,Z1136⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1447,(R u63 Z3127 63),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z622,(R u107 Z1792 107),Z3902,Z622⟩,⟨(R u82 Z902 82),(R Z2302 u173 173),Z3998,(R u82 Z902 82)⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),(R Z4112 u124 124),Z1182⟩⟩,⟨⟨Z318,Z1500,(R (R Z3224 u125 125) u128 128),Z318⟩,⟨Z664,(R u102 (R u98 Z1932 98) 102),(R Z3924 u76 76),Z664⟩,⟨Z966,Z2365,Z4030,Z966⟩,⟨Z1226,(R u63 Z2814 63),(R Z4160 u124 124),Z1226⟩⟩,⟨⟨Z349,Z1542,(R u63 Z3266 63),Z349⟩,⟨Z755,(R (R Z2005 u111 111) u119 119),Z3946,Z755⟩,⟨Z1064,(R (R Z2537 u97 97) u114 114),Z4050,Z1064⟩,⟨Z1280,(R (R Z2909 u119 119) u128 128),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1384 95),(R u63 Z3023 63),(R u65 Z29 65)⟩,⟨Z517,(R u95 Z1634 95),Z3670,Z517⟩,⟨(R u112 Z823 112),(R u107 Z2106 107),Z3977,(R u112 Z823 112)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2680,Z4083,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1468 u31 31) u157 157),(R u63 Z3137 63),(R u65 Z232 65)⟩,⟨Z634,(R Z1875 u38 38),Z3908,Z634⟩,⟨(R u82 Z910 82),(R (R Z2323 u111 111) u125 125),Z4011,(R u82 Z910 82)⟩,⟨Z1192,Z2755,Z4129,Z1192⟩⟩,⟨⟨Z331,Z1512,(R u63 Z3232 63),Z331⟩,⟨Z669,(R u102 (R u98 Z1942 98) 102),(R Z3930 u76 76),Z669⟩,⟨(R u82 Z997 82),(R u102 Z2375 102),Z4034,(R u82 Z997 82)⟩,⟨Z1231,(R u63 Z2821 63),Z4164,Z1231⟩⟩,⟨⟨Z387,(R u127 (R u95 Z1583 95) 127),(R u63 Z3273 63),Z387⟩,⟨Z777,(R (R Z2010 u111 111) u119 119),Z3955,Z777⟩,⟨Z1072,(R u34 (R u18 Z2557 18) 34),Z4059,Z1072⟩,⟨(R u18 Z1290 18),(R Z2933 u185 185),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1401,(R u63 Z3036 63),(R u65 Z118 65)⟩,⟨(R u107 Z551 107),(R u34 (R u1 Z1663 1) 34),Z3854,(R u107 Z551 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u107 Z2200 107) 108),Z3982,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1158,(R Z2721 u181 181),Z4097,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1474 95),Z3177,(R u65 Z239 65)⟩,⟨Z651,(R u102 Z1886 102),Z3915,Z651⟩,⟨Z940,(R (R Z2328 u111 111) u125 125),Z4017,Z940⟩,⟨Z1200,Z2783,Z4147,Z1200⟩⟩,⟨⟨Z336,Z1530,(R u63 Z3237 63),Z336⟩,⟨Z700,(R u102 (R u98 Z1949 98) 102),(R Z3937 u76 76),Z700⟩,⟨(R u82 Z1009 82),(R u112 (R u108 Z2472 108) 112),Z4040,(R u82 Z1009 82)⟩,⟨Z1248,Z2859,Z1248,Z1248⟩⟩,⟨⟨Z403,(R u127 (R u95 Z1592 95) 127),Z3488,Z403⟩,⟨Z782,(R u102 Z2040 102),(R Z3959 u124 124),Z782⟩,⟨(R u82 Z1103 82),(R Z2615 u179 179),(R Z4063 u124 124),(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),Z2948,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1413,(R (R Z3096 u44 44) u188 188),(R u65 Z128 65)⟩,⟨(R u107 Z558 107),Z1746,Z3896,(R u107 Z558 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z3986,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u95 Z1166 95),Z2733,Z4108,(R u95 Z1166 95)⟩⟩,⟨⟨Z309,Z1479,(R Z3200 u190 190),Z309⟩,⟨Z657,Z1893,(R Z3919 u76 76),Z657⟩,⟨Z961,(R u112 Z2358 112),Z4022,Z961⟩,⟨Z1217,(R u102 Z2793 102),(R Z4156 u124 124),Z1217⟩⟩,⟨⟨Z344,Z1538,(R u63 Z3242 63),Z344⟩,⟨(R (R Z748 u31 31) u143 143),(R Z1982 u167 167),Z3942,(R (R Z748 u31 31) u143 143)⟩,⟨Z1023,Z2488,Z4046,Z1023⟩,⟨Z1268,Z2898,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u95 Z1598 95) 127),Z3495,(R u65 Z446 65)⟩,⟨Z789,Z2047,Z3964,Z789⟩,⟨(R u82 Z1115 82),Z2630,Z4069,(R u82 Z1115 82)⟩,⟨Z1351,(R (R Z2961 u123 123) u125 125),Z1351,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1368 95),(R (R (R Z3015 u106 106) u114 114) u124 124),(R u65 Z25 65)⟩,⟨Z455,(R (R Z1629 u31 31) u160 160),Z3559,Z455⟩,⟨(R u112 Z813 112),Z2064,Z3971,(R u112 Z813 112)⟩,⟨Z1139,(R (R Z2646 u119 119) u123 123),(R Z4077 u124 124),Z1139⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z1456,(R u63 Z3128 63),(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z628,(R (R Z1795 u97 97) u100 100),Z3903,Z628⟩,⟨(R u82 Z903 82),Z2307,Z4006,(R u82 Z903 82)⟩,⟨Z1187,(R (R Z2750 u119 119) u125 125),Z4113,Z1187⟩⟩,⟨⟨Z320,Z1503,(R (R Z3225 u125 125) u128 128),Z320⟩,⟨Z665,(R u102 (R u98 Z1936 98) 102),(R Z3925 u76 76),Z665⟩,⟨Z967,(R u112 (R u102 Z2369 102) 112),Z4031,Z967⟩,⟨Z1228,(R u63 Z2815 63),Z4161,Z1228⟩⟩,⟨⟨Z350,Z1545,(R u63 Z3268 63),Z350⟩,⟨(R u95 Z758 95),(R Z2006 u111 111),Z3947,(R u95 Z758 95)⟩,⟨Z1065,(R (R Z2538 u97 97) u114 114),Z4051,Z1065⟩,⟨Z1282,(R (R Z2910 u119 119) u128 128),Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1391 u123 123),(R u63 Z3025 63),(R u65 Z31 65)⟩,⟨Z518,(R u95 Z1635 95),Z3756,Z518⟩,⟨(R Z824 u76 76),Z2109,Z3978,(R Z824 u76 76)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R Z2697 u100 100) u114 114) u124 124),Z4091,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1469 u31 31) u157 157),(R u63 Z3138 63),(R u65 Z233 65)⟩,⟨Z645,(R u102 Z1880 102),Z3912,Z645⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2324 u111 111),Z4012,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1196,(R Z2776 u38 38),Z4130,Z1196⟩⟩,⟨⟨Z332,Z1514,(R u63 Z3233 63),Z332⟩,⟨Z671,(R u102 (R u98 Z1943 98) 102),(R Z3934 u76 76),Z671⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),Z4035,(R u82 Z1000 82)⟩,⟨Z1235,(R u63 Z2823 63),(R Z4165 u124 124),Z1235⟩⟩,⟨⟨Z393,(R u127 (R u95 Z1586 95) 127),Z3317,Z393⟩,⟨Z778,Z2011,Z3956,Z778⟩,⟨Z1074,(R u34 (R u18 Z2560 18) 34),Z4060,Z1074⟩,⟨(R u82 Z1316 82),(R Z2934 u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R (R Z3092 u44 44) u188 188),(R u65 Z125 65)⟩,⟨(R u107 Z554 107),(R u34 (R u1 Z1666 1) 34),Z3866,(R u107 Z554 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u107 Z2205 107) 108),Z3983,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u95 Z1160 95),(R Z2724 u181 181),(R Z4099 u124 124),(R u95 Z1160 95)⟩⟩,⟨⟨(R Z294 u66 66),(R u95 Z1475 95),Z3194,(R Z294 u66 66)⟩,⟨Z652,(R u102 Z1887 102),(R Z3916 u124 124),Z652⟩,⟨Z950,Z2329,Z4018,Z950⟩,⟨Z1202,(R u102 Z2787 102),Z4153,Z1202⟩⟩,⟨⟨Z341,Z1533,(R u63 Z3238 63),Z341⟩,⟨Z721,(R u102 Z1955 102),(R (R Z3938 u76 76) u124 124),Z721⟩,⟨(R u82 Z1010 82),(R u112 (R u108 Z2474 108) 112),Z4042,(R u82 Z1010 82)⟩,⟨Z1259,(R Z2881 u184 184),Z1259,Z1259⟩⟩,⟨⟨Z405,(R u127 (R u95 Z1594 95) 127),Z3489,Z405⟩,⟨Z783,(R u102 Z2041 102),Z3960,Z783⟩,⟨(R u82 Z1107 82),(R Z2616 u179 179),Z4064,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),Z2958,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1418,(R (R Z3097 u44 44) u188 188),(R u65 Z129 65)⟩,⟨(R Z559 u76 76),(R u107 Z1789 107),Z3897,(R Z559 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2297 u173 173),Z3988,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1169 95),Z2736,Z4109,(R u95 Z1169 95)⟩⟩,⟨⟨Z310,(R u95 Z1484 95),(R Z3201 u190 190),Z310⟩,⟨Z659,Z1894,(R Z3921 u76 76),Z659⟩,⟨Z962,(R u112 Z2359 112),Z4024,Z962⟩,⟨Z1218,Z2794,Z4157,Z1218⟩⟩,⟨⟨Z345,Z1539,(R u63 Z3244 63),Z345⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1983 u167 167),Z3943,(R (R Z749 u31 31) u143 143)⟩,⟨Z1038,Z2499,Z4047,Z1038⟩,⟨Z1271,Z2904,Z1271,Z1271⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u95 Z1599 95) 127),Z3500,(R u65 Z447 65)⟩,⟨Z791,(R u112 (R u102 Z2051 102) 112),Z3965,Z791⟩,⟨(R u82 Z1120 82),Z2636,Z4073,(R u82 Z1120 82)⟩,⟨Z1356,(R (R Z2964 u123 123) u125 125),Z1356,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1378 95),(R (R (R Z3017 u106 106) u114 114) u124 124),(R u65 Z26 65)⟩,⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R (R Z1630 u31 31) u160 160),Z3582,(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨(R u112 Z818 112),(R u107 Z2102 107),Z3975,(R u112 Z818 112)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2647,Z4078,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z200 1),Z1457,(R u63 Z3135 63),(R u1 Z200 1)⟩,⟨Z631,Z1852,Z3904,Z631⟩,⟨(R u82 Z906 82),Z2309,Z4008,(R u82 Z906 82)⟩,⟨Z1190,(R (R Z2752 u119 119) u125 125),Z4127,Z1190⟩⟩,⟨⟨Z329,Z1504,(R (R Z3226 u125 125) u128 128),Z329⟩,⟨Z667,(R u102 (R u98 Z1937 98) 102),(R Z3926 u76 76),Z667⟩,⟨Z969,(R u112 (R u102 Z2370 102) 112),(R Z4032 u124 124),Z969⟩,⟨Z1229,(R u63 Z2817 63),Z4162,Z1229⟩⟩,⟨⟨Z351,Z1546,(R u63 Z3269 63),Z351⟩,⟨(R u95 Z764 95),(R (R Z2008 u111 111) u119 119),Z3949,(R u95 Z764 95)⟩,⟨Z1069,(R (R Z2539 u97 97) u114 114),Z4053,Z1069⟩,⟨Z1285,(R Z2911 u128 128),Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R u63 Z3029 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z524,(R u95 Z1640 95),Z3773,Z524⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2115 u97 97) u106 106),(R Z3979 u124 124),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1156,(R (R (R Z2699 u100 100) u114 114) u124 124),Z4093,Z1156⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u31 31) u157 157),(R u63 Z3139 63),(R u65 Z237 65)⟩,⟨Z646,(R u102 Z1881 102),Z3913,Z646⟩,⟨Z917,(R (R Z2325 u111 111) u125 125),(R Z4014 u124 124),Z917⟩,⟨Z1197,Z2781,(R Z4131 u124 124),Z1197⟩⟩,⟨⟨Z333,Z1516,(R u63 Z3234 63),Z333⟩,⟨(R Z695 u142 142),(R u102 (R u98 Z1944 98) 102),(R Z3935 u76 76),(R Z695 u142 142)⟩,⟨(R u82 Z1007 82),(R u63 Z2398 63),Z4036,(R u82 Z1007 82)⟩,⟨Z1236,(R u63 Z2824 63),Z4166,Z1236⟩⟩,⟨⟨Z401,(R u127 (R u95 Z1588 95) 127),Z3324,Z401⟩,⟨Z779,Z2021,Z3957,Z779⟩,⟨(R u18 Z1082 18),(R u34 (R u18 Z2561 18) 34),Z4061,(R u18 Z1082 18)⟩,⟨(R u82 Z1319 82),(R Z2938 u185 185),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1407,(R Z3093 u188 188),(R u65 Z126 65)⟩,⟨(R u107 Z556 107),(R u34 (R u1 Z1668 1) 34),Z3868,(R u107 Z556 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2211 107),Z3984,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R Z2726 u181 181),Z4101,Z1161⟩⟩,⟨⟨Z300,(R u95 Z1476 95),(R Z3198 u190 190),Z300⟩,⟨Z653,(R u102 Z1888 102),Z3917,Z653⟩,⟨Z951,Z2339,Z4019,Z951⟩,⟨Z1212,Z2788,Z4154,Z1212⟩⟩,⟨⟨Z342,Z1535,(R u63 Z3239 63),Z342⟩,⟨Z724,Z1958,(R Z3939 u76 76),Z724⟩,⟨(R u82 Z1011 82),(R u112 (R u108 Z2479 108) 112),Z4044,(R u82 Z1011 82)⟩,⟨Z1260,(R Z2883 u184 184),Z1260,Z1260⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u95 Z1595 95) 127),Z3491,(R u1 Z420 1)⟩,⟨Z785,(R u112 Z2045 112),Z3962,Z785⟩,⟨(R u82 Z1109 82),(R Z2620 u179 179),Z4065,(R u82 Z1109 82)⟩,⟨Z1341,(R (R Z2959 u123 123) u125 125),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1444 u76 76) u124 124),(R u63 Z3125 63),(R u65 Z130 65)⟩,⟨Z618,(R u107 Z1790 107),Z3900,Z618⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2299 u173 173),Z3991,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1172 95),Z2745,Z4110,(R u95 Z1172 95)⟩⟩,⟨⟨Z315,(R u95 Z1485 95),Z3220,Z315⟩,⟨Z660,Z1898,(R Z3922 u76 76),Z660⟩,⟨Z963,(R u102 Z2363 102),Z4028,Z963⟩,⟨Z1222,(R u63 Z2808 63),Z4158,Z1222⟩⟩,⟨⟨Z346,Z1540,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z346⟩,⟨Z752,(R Z1984 u167 167),Z3944,Z752⟩,⟨Z1043,Z2513,(R Z4048 u124 124),Z1043⟩,⟨Z1274,(R (R Z2906 u119 119) u128 128),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1600 95),Z3524,(R u65 Z449 65)⟩,⟨Z794,(R u112 (R u102 Z2052 102) 112),Z3966,Z794⟩,⟨Z1129,(R (R Z2641 u119 119) u123 123),Z4074,Z1129⟩,⟨(R (R Z1363 u31 31) u155 155),Z2965,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
