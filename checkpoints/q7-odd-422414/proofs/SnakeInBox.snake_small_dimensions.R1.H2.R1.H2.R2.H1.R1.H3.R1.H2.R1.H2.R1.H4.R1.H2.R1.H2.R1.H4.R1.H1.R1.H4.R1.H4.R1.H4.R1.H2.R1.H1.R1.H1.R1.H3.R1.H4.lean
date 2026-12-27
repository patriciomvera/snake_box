import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138554169589866) (lf 155659) (lf 155659)) (lf 127005338443943) (lf 16443482325) (lf 3285391)) (node (lf 113809185431687) (lf 106114751783057) (lf 1859683) (lf 113260167282716)) (node (lf 118208171532435) (lf 1531963) (lf 16443662547) (lf 11677769774)) (node (lf 53328528793625) (lf 860233) (lf 3359007) (lf 15705071722))) (node (node (lf 9597689991) (lf 8560118009301034123400) (lf 53332287332377) (lf 85771570872336)) (node (lf 97317584773263) (lf 102816619602099) (lf 1612345848116297766) (lf 105563719991326)) (node (lf 32437673631771) (lf 16980074669) (lf 1990887) (lf 12214640694)) (node (lf 106113677910173) (lf 14832738507) (lf 3522863) (lf 133054732320846))) (node (node (lf 1812062219) (lf 15906218155) (lf 136903761928345) (lf 131951059927056)) (node (lf 10403094675) (lf 1482901) (lf 132506789159081) (lf 11678277678)) (node (lf 1286173) (lf 12953460897) (lf 1024115) (lf 126456320278586)) (node (lf 123708011454609) (lf 6510207049) (lf 3547567) (lf 15435874394))) (node (node (lf 25839664226311) (lf 1450033) (lf 139103322218709) (lf 123155503644696)) (node (lf 47830836387863) (lf 66524816023607) (lf 139104396091565) (lf 16107044899)) (node (lf 88521357615247) (lf 1745101) (lf 3187075) (lf 131954281152576)) (node (lf 1482915) (lf 963886882651390098) (lf 3490135) (lf 15705350250)))) (node (node (node (node (lf 1335431) (lf 136355683172466) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 48934106587207) (lf 3309941)) (node (lf 96217938911371) (lf 132504104607917) (lf 8929260084949279064226) (lf 15369207836)) (node (lf 7896026202252887867526) (lf 12550824107) (lf 2007157) (lf 131953073193006)) (node (lf 18143888220177) (lf 15638143177) (lf 3522847) (lf 16241942642))) (node (node (lf 13355835527) (lf 129204361732267) (lf 123709622509781) (lf 100065222246416)) (node (lf 792721505079378060) (lf 133603213598867) (lf 128108608413863) (lf 117658348077086)) (node (lf 32437673615371) (lf 12953428125) (lf 1892535) (lf 131953610063926)) (node (lf 123705863954585) (lf 14832738445) (lf 3359031) (lf 123159664394326))) (node (node (lf 10403029131) (lf 15906218125) (lf 6107586635) (lf 85772107743256)) (node (lf 14161207443) (lf 31339772698647) (lf 130307900334283) (lf 12886237248)) (node (lf 121506840682651) (lf 614467) (lf 942187) (lf 136351925076026)) (node (lf 352291) (lf 7583948817) (lf 3162439) (lf 16643981402))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 139103053717661) (lf 131951596797976)) (node (lf 30238650327059) (lf 66524816023577) (lf 1657386792527921200) (lf 16644333688)) (node (lf 720663361889681550) (lf 56630687948871) (lf 3293443) (lf 13825065027)) (node (lf 1482925) (lf 5704933397) (lf 3440993) (lf 16242221170)))) (node (node (node (lf 1597579) (lf 12416524455) (lf 1540278906820018198) (lf 3424633)) (node (lf 113810124955783) (lf 132503030800529) (lf 958565) (lf 133051376877596)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 139104664576213) (lf 102266795671606)) (node (lf 53328528777233) (lf 99740291233316286277107722) (lf 3326245) (lf 16913031292))) (node (node (lf 9740205152083120300038) (lf 129204361715851) (lf 123709622509721) (lf 13087408144)) (node (lf 1812111379) (lf 3557187605) (lf 1908841) (lf 15369224222)) (node (lf 87421711769739) (lf 16979959965) (lf 66527500640313) (lf 105565599039546)) (node (lf 88521223381137) (lf 13893189830) (lf 3522871) (lf 128657222615126))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 53332555817045) (lf 100065759117336)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 129758144315562) (lf 14362001443)) (node (lf 121506572230797) (lf 1663171) (lf 876603) (lf 113262583201856)) (node (lf 1400995) (lf 7583899665) (lf 3440975) (lf 126458870415456))) (node (node (lf 43432789794823) (lf 62126769446953) (lf 1843297) (lf 86871887822876)) (node (lf 47832446984199) (lf 106115288703129) (lf 16175169712) (lf 102266258800686)) (node (lf 87421510402190) (lf 113812943986823) (lf 3482023) (lf 737347)) (node (lf 1368103) (lf 7852433429) (lf 3162467) (lf 128658296356966)))) (node (node (node (lf 1543626759) (lf 11879653513) (lf 53332287348761) (lf 3187075)) (node (lf 7600770206283894702214) (lf 8855301943827363070096) (lf 2007269) (lf 10940039198)) (node (lf 7969822190145161560200) (lf 16980123835) (lf 2040051) (lf 113261912113206)) (node (lf 53330676293657) (lf 1053954476615417994) (lf 3309867) (lf 15369617486))) (node (node (lf 110511187435657) (lf 8633913991695749628042) (lf 136903762026649) (lf 123154966773776)) (node (lf 3422740499) (lf 12416622771) (lf 132506789404873) (lf 133051511095326)) (node (lf 102815008776339) (lf 175926222979104) (lf 1693419987324829752) (lf 117660227125306)) (node (lf 123708011454621) (lf 113813011087502) (lf 3440961) (lf 138552827412566))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 68725718605853) (lf 13087473688)) (node (lf 1237015) (lf 1515577) (lf 132507057873101) (lf 15033172003)) (node (lf 1288047087694594070) (lf 1646787) (lf 16980549869) (lf 12885729344)) (node (lf 434221) (lf 63228026216531) (lf 3342675) (lf 136354475212896))) (node (node (lf 96216999387275) (lf 132503030849709) (lf 15101296856) (lf 102265050841116)) (node (lf 100615985504407) (lf 9150449853405433594024) (lf 7852679219) (lf 113261375242286)) (node (lf 35736342749213) (lf 8486466154191170060422) (lf 3244303) (lf 1876163)) (node (lf 88858040197222780681601030) (lf 14295916693) (lf 3424615) (lf 138553901154406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133057014022256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 14832803989) (lf 3441009)) (node (lf 96217938927759) (lf 132504104607919) (lf 106994141370980030466244642) (lf 117658213859356)) (node (lf 100615985488007) (lf 3959840811) (lf 16309313747) (lf 15369355310)) (node (lf 35736342749201) (lf 14564270279) (lf 3440927) (lf 16107044931))) (node (node (lf 11208302727) (lf 1400875) (lf 66526963769417) (lf 86871082516496)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 1612345848116068390) (lf 10603749406)) (node (lf 50029859676187) (lf 16980074653) (lf 1990871) (lf 15369420854)) (node (lf 123705863954589) (lf 15906480331) (lf 3277107) (lf 136353267253326))) (node (node (lf 2885804043) (lf 1450157) (lf 9150562459341049888920) (lf 133050571571216)) (node (lf 12013707411) (lf 2007221) (lf 9150634525732254580904) (lf 12215148598)) (node (lf 10478164982626875818004) (lf 106115221553312) (lf 1024107) (lf 128655343566906)) (node (lf 7084274890716363292816) (lf 7583948873) (lf 3178821) (lf 15704342618))) (node (node (lf 25840603766799) (lf 35737416622125) (lf 139103322218701) (lf 10201374744)) (node (lf 30238247673863) (lf 31339772715033) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 88521357582479) (lf 1876173) (lf 3227907) (lf 133053792796736)) (node (lf 1417385) (lf 1744981) (lf 3539287) (lf 16107044965)))) (node (node (node (node (lf 1597575) (lf 138554706460786) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 1540279456911474758) (lf 3342709)) (node (lf 113810124955787) (lf 132503030833297) (lf 8929278099347788546210) (lf 126454307012636)) (node (lf 1253401) (lf 12550824091) (lf 68727597867093) (lf 133052584837166)) (node (lf 35736342732825) (lf 14564270217) (lf 3178789) (lf 16643981379))) (node (node (lf 11208417415) (lf 129205167038635) (lf 136903762043093) (lf 102264245534736)) (node (lf 792721505079378056) (lf 6863008549520194945170) (lf 15504007367) (lf 10603937822)) (node (lf 50029859659787) (lf 16980123821) (lf 1761463) (lf 133053121708086)) (node (lf 106113677910161) (lf 15906480269) (lf 3424567) (lf 14362124374))) (node (node (lf 13624254603) (lf 1433647) (lf 6107586587) (lf 86871619387416)) (node (lf 12013756563) (lf 1396146674501828646) (lf 129207851638955) (lf 1335363)) (node (lf 10537361557) (lf 680003) (lf 942171) (lf 138550948364346)) (node (lf 417827) (lf 7584096333) (lf 3293511) (lf 16912449626))) (node (node (lf 43432789794827) (lf 62125695688721) (lf 139103053652125) (lf 133051108442136)) (node (lf 47832446984211) (lf 101717107974297) (lf 132507057856689) (lf 16912449571)) (node (lf 87971601793174) (lf 98530627489893313900199942) (lf 3326211) (lf 13826023502)) (node (lf 1876141) (lf 7852466261) (lf 3490145) (lf 16644874360)))) (node (node (node (lf 1335443) (lf 11342766217) (lf 1777753) (lf 3449251)) (node (lf 113811198697607) (lf 132504104607889) (lf 1876195) (lf 136349911810076)) (node (lf 7969714099905612644488) (lf 12953542837) (lf 139104664576181) (lf 105565330604086)) (node (lf 53330676293661) (lf 129206509478091) (lf 3309863) (lf 117661569302606))) (node (node (lf 92918464454791) (lf 129205167022219) (lf 136903762043081) (lf 113259361976336)) (node (lf 3422724115) (lf 7852171315) (lf 66528037642343) (lf 126454441230366)) (node (lf 102815008792731) (lf 1135012671294636188) (lf 1693419988130267224) (lf 12482797626)) (node (lf 106113677893785) (lf 113813011087502) (lf 3350935) (lf 131955757547606))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 53332555817037) (lf 102264782405656)) (node (lf 99516339658901) (lf 12416639155) (lf 129207784521898) (lf 14362632278)) (node (lf 10537312397) (lf 1728707) (lf 745531) (lf 117660629778496)) (node (lf 1466531) (lf 7584096273) (lf 3457359) (lf 128657893703776))) (node (node (lf 43433863667727) (lf 62126769446929) (lf 6510321753) (lf 10940022812)) (node (lf 87421443301523) (lf 106115288604825) (lf 16175136944) (lf 105564793733166)) (node (lf 1318945) (lf 127008023109831) (lf 3514795) (lf 1597530)) (node (lf 30239724216359) (lf 14564368595) (lf 3309923) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 15637815465) (lf 66526426882121) (lf 3416479)) (node (lf 7600842263877932630150) (lf 1466419) (lf 1892455) (lf 95668115193886)) (node (lf 1269787) (lf 12550840477) (lf 2040039) (lf 117659958689846)) (node (lf 53330676293649) (lf 1679437) (lf 3359023) (lf 126457662455886))) (node (node (lf 110512261177481) (lf 3288703019) (lf 136904298930377) (lf 15369109520)) (node (lf 3422773267) (lf 1482931) (lf 132506789404841) (lf 136350046027806)) (node (lf 102815008776331) (lf 175926222913568) (lf 16712114409) (lf 12482986042)) (node (lf 106113677861009) (lf 6510207053) (lf 3473729) (lf 15033172058))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 68725987057749) (lf 113259898847256)) (node (lf 17044108140563) (lf 35737953558581) (lf 139104127639757) (lf 15033720928)) (node (lf 1288047087694594062) (lf 1679555) (lf 16980484317) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 3359063) (lf 138553498501216))) (node (node (lf 113809185431691) (lf 106114751783081) (lf 123709823844512) (lf 105563585773596)) (node (lf 118208171548823) (lf 9150449853405433594008) (lf 7718330419) (lf 117659421818926)) (node (lf 53328528793629) (lf 1646665) (lf 3424537) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 14832836821) (lf 3457383) (lf 131957099724906))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 16443416725) (lf 3457393)) (node (lf 113810124972175) (lf 132503030849681) (lf 133606435250403) (lf 10469720092)) (node (lf 118208171532423) (lf 3959840795) (lf 16309313715) (lf 126455514972206)) (node (lf 53328528793617) (lf 15638012103) (lf 3473695) (lf 16107724912))) (node (node (lf 10134610055) (lf 90068884532266470469812234) (lf 53332287234073) (lf 10939924496)) (node (lf 720655664502898824) (lf 102816619585683) (lf 1612345298024710182) (lf 13087522846)) (node (lf 50031738724379) (lf 12953493661) (lf 1990839) (lf 126456051843126)) (node (lf 88521357598865) (lf 13758980237) (lf 3309875) (lf 138552290541646))) (node (node (lf 2885902347) (lf 11879686285) (lf 6241869907) (lf 136349106503696)) (node (lf 10403111059) (lf 16443154581) (lf 1925227) (lf 12483584058)) (node (lf 10478164982626875817996) (lf 1597507) (lf 1024091) (lf 131953878499386)) (node (lf 8265006124671490523280) (lf 7584096335) (lf 3293509) (lf 16107044954))) (node (node (lf 43432789811215) (lf 35737416622121) (lf 123709890863261) (lf 126454038577176)) (node (lf 47830433718279) (lf 66524279136281) (lf 9298240007367613317292) (lf 16241279011)) (node (lf 87421577519247) (lf 1026937276964864194) (lf 3260675) (lf 136352327729216)) (node (lf 1482921) (lf 5973385299) (lf 3318163) (lf 16108003440)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 1540279456911474710) (lf 3252619)) (node (lf 113811198697611) (lf 106114751733905) (lf 827491) (lf 128653330300956)) (node (lf 84628054252200188107210772) (lf 12550758555) (lf 112434676543674628493180980) (lf 136351119769646)) (node (lf 53328528777241) (lf 15638012041) (lf 3227941) (lf 16644595832))) (node (node (lf 13355901063) (lf 102816082649227) (lf 123709622509769) (lf 105562780467216)) (node (lf 792721505079361672) (lf 8929043885775664726162) (lf 15504007335) (lf 123155906297886)) (node (lf 50031738740763) (lf 16980123805) (lf 1117025763931635894) (lf 136351656640566)) (node (lf 123705863954577) (lf 1695823) (lf 3473719) (lf 15369683030))) (node (node (lf 10403045515) (lf 1360113478899417126) (lf 6107521051) (lf 10939990040)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 129758144512202) (lf 1597603)) (node (lf 121506572230805) (lf 811075) (lf 942139) (lf 12885450816)) (node (lf 811043) (lf 7583932433) (lf 3342667) (lf 15033213024))) (node (node (lf 43433863536651) (lf 62126769446957) (lf 1008927826794610844) (lf 136349643374616)) (node (lf 30238650327047) (lf 106115288719513) (lf 16175169768) (lf 16912769148)) (node (lf 87971601793166) (lf 98531217785703672605851654) (lf 3350935) (lf 14362001475)) (node (lf 1876149) (lf 5973385237) (lf 3514795) (lf 16912449637)))) (node (node (node (lf 1597587) (lf 15637749927) (lf 66526426882133) (lf 3506553)) (node (lf 113811198828687) (lf 7084346957107568115856) (lf 1908965) (lf 138548935098396)) (node (lf 7969822186296669536392) (lf 12953542829) (lf 139104933028053) (lf 12214362166)) (node (lf 35736342700049) (lf 129206509461643) (lf 3326247) (lf 13825163342))) (node (node (lf 92919001325703) (lf 6862972516324592599178) (lf 136904298930389) (lf 117657408552976)) (node (lf 5570207763) (lf 7852204085) (lf 66528037642313) (lf 128653464518686)) (node (lf 102814874558611) (lf 1581121) (lf 1693419988130267192) (lf 13087752250)) (node (lf 123705863938201) (lf 13893189774) (lf 3375425) (lf 133055269191766))) (node (node (lf 13624369291) (lf 97318524510351) (lf 68725987057755) (lf 105563317338136)) (node (lf 117110136316053) (lf 12282388631) (lf 1941613) (lf 737315)) (node (lf 1302559) (lf 1859779) (lf 2072701) (lf 12885639232)) (node (lf 1859747) (lf 1728595) (lf 3490127) (lf 131956428636256))) (node (node (lf 81605370651179753903570950) (lf 106114751783085) (lf 6510321697) (lf 95667980976156)) (node (lf 100615582834835) (lf 136902151184553) (lf 1990771) (lf 11677491246)) (node (lf 18144022470681) (lf 118211393151111) (lf 3547567) (lf 15033172035)) (node (lf 30239724199943) (lf 14832804051) (lf 3342691) (lf 133056342933606)))) (node (node (node (lf 2617434119) (lf 12416524425) (lf 66526426882073) (lf 3383707)) (node (lf 1187857) (lf 32439284424723) (lf 57731273252903) (lf 100066161770526)) (node (lf 17044376608787) (lf 16980074677) (lf 2040023) (lf 12214550582)) (node (lf 88521357631641) (lf 893005) (lf 3440943) (lf 128656685744206))) (node (node (lf 110512261243017) (lf 11879686315) (lf 123709622395033) (lf 126453501706256)) (node (lf 5570256915) (lf 12148170901) (lf 136905372803273) (lf 138549069316126)) (node (lf 711654513434574986) (lf 1441187618644951072) (lf 16712114393) (lf 123157785346106)) (node (lf 123705863905425) (lf 7583948877) (lf 3506497) (lf 827482))) (node (node (lf 1171471) (lf 96768768655502) (lf 68725987057741) (lf 117657945423896)) (node (lf 30238247673875) (lf 31339772813337) (lf 139104127639725) (lf 15436374118)) (node (lf 1288047087694561294) (lf 1679561) (lf 139104597410012) (lf 126456722931776)) (node (lf 1384611) (lf 102158438020455122562727954) (lf 3424599) (lf 15435874405))) (node (node (lf 87420906365063) (lf 97318524493969) (lf 15101296800) (lf 10469531676)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 7718199347) (lf 11677679662)) (node (lf 18144022437905) (lf 598087) (lf 3522841) (lf 15436636262)) (node (lf 100617059377319) (lf 16443449557) (lf 3506535) (lf 133056611369066))))) (node (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 1761367) (lf 3482023)) (node (lf 113811198713999) (lf 106114751766673) (lf 8634112179769926238370) (lf 123155772080156)) (node (lf 118209782210711) (lf 3959775259) (lf 1099011914909499570) (lf 128654538260526)) (node (lf 53330676293663) (lf 13490512009) (lf 3490079) (lf 16241279043))) (node (node (lf 11208351879) (lf 102816082665643) (lf 66526963769369) (lf 95667175669776)) (node (lf 792713258540826760) (lf 133603213631667) (lf 15638257891) (lf 113260301500446)) (node (lf 32437673615379) (lf 16980123829) (lf 1892567) (lf 128655075131446)) (node (lf 106113677910169) (lf 15906611405) (lf 3326259) (lf 14362034262))) (node (node (lf 5033517067) (lf 1941677) (lf 6241869851) (lf 138548129792016)) (node (lf 12013723795) (lf 1499191) (lf 7315742819) (lf 12885426211)) (node (lf 10805813403) (lf 581699) (lf 1024059) (lf 133053390143546)) (node (lf 319523) (lf 6510206993) (lf 3342661) (lf 16241279066))) (node (node (lf 43433863553039) (lf 35737416622097) (lf 139103322218653) (lf 128653061865496)) (node (lf 47832447000599) (lf 35737953542169) (lf 1974385) (lf 16241680498)) (node (lf 720663361889681550) (lf 1630279) (lf 3285391) (lf 138551351017536)) (node (lf 1876137) (lf 7852433491) (lf 3375457) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 11879653543) (lf 1540279456911376406) (lf 3375481)) (node (lf 96217938911367) (lf 132504104607913) (lf 860261) (lf 131951865233436)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 139104933028083) (lf 138550143057966)) (node (lf 35736342732817) (lf 1044953874296258696) (lf 3260709) (lf 16912449603))) (node (node (lf 13356032135) (lf 129205167055019) (lf 136904298930391) (lf 9664225296)) (node (lf 1543675923) (lf 3825639475) (lf 1044962122311188646) (lf 10604027934)) (node (lf 87421711769747) (lf 16980025501) (lf 2039929) (lf 138550679928886)) (node (lf 123708011454623) (lf 1504245711217672206) (lf 3506487) (lf 126458199326806))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 1810525) (lf 95667712540696)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 129758144512170) (lf 13825761358)) (node (lf 10537361549) (lf 1630403) (lf 876635) (lf 13087801408)) (node (lf 1368227) (lf 7584096329) (lf 3359055) (lf 15369764960))) (node (node (lf 25840603750407) (lf 35737416572945) (lf 1135028616360984732) (lf 138548666662936)) (node (lf 47832447049751) (lf 101717107875993) (lf 132506990739632) (lf 100067235512366)) (node (lf 87971601760398) (lf 127007486189767) (lf 3449251) (lf 14362894422)) (node (lf 1026919682631073954) (lf 7852499029) (lf 3539297) (lf 16913309820)))) (node (node (node (lf 873787397950750854) (lf 12416589993) (lf 66526963769431) (lf 3539321)) (node (lf 6420178585566483398790) (lf 8855301943827497320616) (lf 1941733) (lf 10603487262)) (node (lf 7969822190145161576584) (lf 12953542813) (lf 9150688575524852891828) (lf 13087719478)) (node (lf 53328528744465) (lf 927853687049044106) (lf 3244331) (lf 123159127523406))) (node (node (lf 92919001391241) (lf 8633859947400709554314) (lf 123709622493337) (lf 9664413712)) (node (lf 1812127763) (lf 7852171285) (lf 136905372803303) (lf 131951999451166)) (node (lf 102814874558603) (lf 175926222979120) (lf 1693419988130136120) (lf 113262180548666)) (node (lf 123705863938193) (lf 13893157006) (lf 3408193) (lf 136353804124246))) (node (node (lf 13624500363) (lf 792729753094504590) (lf 53332555816989) (lf 10201096216)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 139104396091627) (lf 1335386)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 8389566557) (lf 123158187999296)) (node (lf 434217) (lf 50033618231379) (lf 3539279) (lf 133055940280416))) (node (node (lf 87420906365067) (lf 97318524526737) (lf 1585320401323098144) (lf 100066027552796)) (node (lf 87421443301511) (lf 136901614182553) (lf 7852679251) (lf 13087653934)) (node (lf 18144022470673) (lf 127007486173319) (lf 3260681) (lf 15033983072)) (node (lf 56628540203047) (lf 16443416787) (lf 3359079) (lf 136354877866086)))) (node (node (node (lf 4765048839) (lf 15637881001) (lf 66526963769429) (lf 83572547584016)) (node (lf 88520417992841) (lf 92487031319405306755432466) (lf 1612345848116297798) (lf 102265185058846)) (node (lf 17044376608779) (lf 12550774941) (lf 2039991) (lf 123157516910646)) (node (lf 88521357631633) (lf 630797) (lf 3457327) (lf 131955220676686))) (node (node (lf 900812294115631238) (lf 1417387) (lf 136904298930329) (lf 128652524994576)) (node (lf 5570453523) (lf 1515701) (lf 136905372803241) (lf 11677319203)) (node (lf 837755303000948874) (lf 1441187618644951072) (lf 1121530463204868280) (lf 15369453626)) (node (lf 123708011454617) (lf 5302231057) (lf 3522881) (lf 1876058))) (node (node (lf 25839664226315) (lf 96218677297294) (lf 68725987057693) (lf 10201284632)) (node (lf 30238650343447) (lf 35737953558553) (lf 139104396091597) (lf 15704809578)) (node (lf 1288046537603203086) (lf 1745097) (lf 3162371) (lf 128655746220096)) (node (lf 1417379) (lf 133604958691475) (lf 3473751) (lf 15436914790))) (node (node (lf 96216999387271) (lf 132503030849705) (lf 15101264032) (lf 13087506460)) (node (lf 100615985488019) (lf 9150449853405433495704) (lf 16443662563) (lf 123156980039726)) (node (lf 35736342749209) (lf 729161) (lf 3391773) (lf 15704342595)) (node (lf 96218610196615) (lf 14564368533) (lf 3539303) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e13582730de5 0x203c31382690c59 0x20461e287a2901f 0x17da409c8050fb2) (w 0x20562da85f78c3a 0x16d440bc61d0b01 0x167240dc1591033 0x20762fc859d8c26)) (q (w 0x207e3e884b30fb1 0xed2410c61d0b69 0x15d42df4823810e 0x160a412c33d0b7f) (w 0x16f2413c5f90c26 0x20a62c3833d0ae6 0x16e4415c6130c21 0xcf4417c535105b))) (q (q (w 0x184430986029063 0x20ce096873c8c07 0x183a41ac61d0b35 0x184c2f44837902e) (w 0x12cc29948398c22 0x20f640b85e69077 0x179a41fc61d0c1d 0x17dc30748418c3a)) (q (w 0x1fcc1e9863c9087 0x211e2b885fa908b 0x16a22cdc8210b35 0x112c2054821907e) (w 0x16062c085db02b6 0x162241fc04d0769 0x8bc12f48498aea 0x21360fb824c9097)))) (q (q (q (w 0x1a3a427c2690679 0x1612428c7c508ae 0xeda429c59f0c0e 0x3dc0b7485586ce) (w 0x153c2a8873a90af 0x61c0c1863890b3 0x74c154801690b7 0x1e9c1b987c090bb)) (q (w 0x21860d6816e90bf 0xb2a431c10702e1 0x180c274486585c2 0x214c0ad46038a72) (w 0x60406f815c90cf 0x21ae0d7816e90d3 0x1332436c4d709d9 0x20640ae486f89ae))) (q (q (w 0x11fa439c33b10e3 0x10fc23f4875887a 0x21e604a816c90ef 0x21ee3b786d3002d) (w 0x21f637780950e31 0x16f42f5c5ed0bd5 0x174e30385d290ff 0x16aa2eac5ed0ba9)) (q (w 0x15143a5456f8ade 0x1b5c00b46078e76 0x4d409b86d78ee6 0x1e4400b48818e76) (w 0x1b2400b48838dda 0x1ddc00b46c98e9e 0x1b1400b46db8db6 0x118c23e46c58e6a))))) (q (q (q (q (w 0x11fc21e843706ca 0x118c23083648eef 0x1dcc3df8776910b 0x1bf404a8794910f) (w 0x1b5c04587949113 0x167e2b8859e9117 0x16a2446c5bb04a2 0x20b429b488f8c3a)) (q (w 0x224e44785b49123 0x15cc2d74895859e 0x22662c382cf112f 0x160c2eec6130bb9) (w 0x176a44ec40f1137 0x2286307889f8c3a 0xb42451c56f0b05 0x5a452c587112e))) (q (q (w 0x1682361c7170d86 0xb843db45758aea 0x1cb22d0c7530e36 0x229e38f871b082e) (w 0x1f622b9c5730b0d 0x161e38f875705c2 0x1bec189827b03dd 0x90c39c87ad0da6)) (q (w 0x22ae04a825a9153 0x168a456c13b002d 0x159e2c7829f0ace 0x163e3d686d303dd) (w 0x7ba457c5c306ad 0x1642376c7ef0dda 0x5b22b6c1db0ada 0x3cc0b545918112)))) (q (q (q (w 0x22b2459c1391163 0xcea369c6d30ede 0x22c36448ad90fe 0x4ec09c86d6916b) (w 0x22e61178258916f 0x22ee09d808902e1 0x5a45ac8b50ea1 0x134245ec13b0272)) (q (w 0x2540b848bf845e 0x230e446833a9183 0x11e22e7c61d0b9d 0xf6435548c5910a) (w 0x211c2ef48c78d72 0x16762ce85aa9193 0xd922d5c34f06f1 0x11f41d883510742))) (q (q (w 0x233644e815c9197 0x21643a185530f85 0x1a6c46686fa8e87 0x233e25984a290b3) (w 0x5a468c82902b9 0x35a469c6c10dee 0x5360608403029a 0x100e3b586cf002d)) (q (w 0x96a15ec2bd01ad 0x214c0ae46cf845a 0xe2427948d584a2 0x23662b8860491af) (w 0x236e37d84170e19 0x1a1c3ed84590f75 0xdde1bb83b688b3 0xbea46ec4b109e5)))))) (q (q (q (q (q (w 0xcf217dc2ff03ca 0x85c14a42ff84ce 0x23861e9863691bf 0x238e1a783510761) (w 0x1c74472c1f70f81 0x149c29187f491cf 0x23ae29087b491d3 0x23a647488ed8f5e)) (q (w 0x94a477c02d076d 0x18642af459d8b3a 0x1a7c042862a91e3 0x1f431b48f38e6e) (w 0xffc06b48f5916e 0x1ffc170875e87ff 0x146428e87b491ef 0x23ee29187b691f3))) (q (q (w 0x1ed247ec8f91012 0x1caa47fc71b0a4a 0x23fe47f852b0a46 0x2406127859b0675) (w 0x157e2b0855f0005 0x14e22b0c02f076d 0x97a481c2cf1042 0x74412f49058ac2)) (q (w 0xb843364907839e 0xb84379490985be 0xb9429b490b8dde 0x243e0fb84a4921b) (w 0x24460ea84930911 0x134a489c5710b59 0x133a48ac05300aa 0x144269491789aa)))) (q (q (q (w 0x224c4324919809e 0xb8419e4865867a 0x24761e9879e9237 0x133a48fc4b30a71) (w 0x15c42dd492189ae 0x248e284855c8ae3 0x1812492c22f04b5 0x181619e85718ae2)) (q (w 0x1a82493c4d70ab9 0x147438d492985c2 0xf4c31a492b8a3e 0x146c28c8488925b) (w 0x14942948488925f 0x24ce44982cc9263 0x135449149358672 0x8fc121825a9247))) (q (q (w 0x24e6107825a926f 0x97c107802b040d 0x244c2fd493b84b6 0x244e1b783b68bf7) (w 0x24f6048809511a5 0x190242bc09110ad 0x9a449fc70904ce 0x203c49f49418496)) (q (w 0x250e1728764927f 0xd922fcc6130bf1 0x24445a494587f6 0xf2431648b58ea2) (w 0x7a60f48298928f 0x13b4278821b0985 0x10a421683649293 0x25360d1847c9297))))) (q (q (q (q (w 0x14da4a7c43b06c9 0xa6c1884951883a 0x128c2fd82ce92a7 0x255604a83b88bf7) (w 0x193632c864d002d 0x170a32cc2bf0685 0x23c61ab800311e2 0x255e18c831708dd)) (q (w 0x5b20eec1dd002d 0xf243e2495980ee 0xd84221847e92b7 0xa9c188495d86ba) (w 0x25861fe855c92bf 0x258e03b81ad02d9 0xd92243c493090d 0x11da01dc1e70076))) (q (q (w 0x14943774965915a 0x25a61e4870892cf 0x39c4b5c5230df5 0x152c38585250dde) (w 0x5ac0d4864f0dfa 0x1464386496d81b2 0x19d40c7893505c2 0xc6419186ef0de6)) (q (w 0xc44313829b054e 0x152c385823312c6 0x1514387854f0e0e 0x6a4459496d92da) (w 0x25c620c847692df 0x242c16688930679 0x25ce37786f30e1a 0x13e42b3c56703b5)))) (q (q (q (w 0x154c3e249758566 0x56444d840c92ef 0x20f641e847692f3 0x11f24bdc0e102b1) (w 0x149c244497d8382 0x228c0ae44898a46 0x224419c497f859a 0x12de25b84f29303)) (q (w 0xd924c1c12d02b1 0x23724c2c43d086e 0xba419e853904c2 0x253e21a894e91bb) (w 0x20fa49cc93904bd 0x6940b7483f80aa 0x26261e98626930f 0x1c3a4c5c5450df9))) (q (q (w 0x6940b3498d8a8a 0x225c2f0416780ee 0x263e20782cd112f 0x5644c8c8a30599) (w 0x265626b870e9327 0x265438449978a8a 0x2666225840c932b 0x18742c485db02b2)) (q (w 0x16262f785e70b82 0x135c4cdc3c50e11 0x5624cec5450e1e 0x265244ec0ef113a) (w 0x17f424f85450966 0x267e230898c932b 0x1c3a4d0c5530de1 0x269628889a39316))))))) (q (q (q (q (q (q (w 0x4524d3c3230ce9 0x171c1ab40d581aa 0x26a623c86fe8b8f 0x14e24d5c2e90de5) (w 0x1c24259849f1086 0x21042d449ad8e0a 0x21060df87768b53 0x1bdc29183790761)) (q (w 0x26c62f685e0935f 0x2656077840f132a 0x10061fe840108f1 0x189c4d9c1bd08fd) (w 0x8d24dac4130792 0xaec18482ab001a 0x26de28384d30482 0x193c0d7843708fd))) (q (q (w 0x26b434d82e51216 0x1b044db8481132a 0x4224dbc6ef0e0a 0x26e60b681710352) (w 0xda42008997136d 0x14644ce86ff0e1a 0x26bc37c85230df6 0x26ee29287050dfa)) (q (w 0x11e24dac9b50e11 0x1bfc4dd8413133e 0x1bf44d786f9133a 0x267e1e286f8933b) (w 0x154c378885d072a 0x262c38784d70e12 0x141c37e86f70dfe 0x26be4ce84c9134a)))) (q (q (q (w 0x24d22d8c5c10b61 0x19d434d80ef02f2 0xc8c4b686f31216 0x1bc442e83190616) (w 0x26bc2a2870f0aa6 0x1bdc37d85250dde 0x148c37e85190e1a 0x13244d285070536)) (q (w 0x236c4d4496d933a 0xa41d8499d8826 0x26be37c8029876a 0x1bfc3848029133d) (w 0x26ee37e896d132e 0x242c34d81ab02dd 0x17cc24189ad132a 0xedc2f28367005a))) (q (q (w 0x189c1ab80810b8a 0x1bd41e783d30796 0x1c1426287010d7e 0xd0a4cac7090dde) (w 0xa3c27989bd843e 0xe5c4cb8994937f 0x1bdc37f88db1376 0x141f1836109ea)) (q (w 0x146438686fb0a4a 0x26ee29186fd12da 0x26ba4ccc99902bd 0x149438289b706d2) (w 0x269428c870d0df6 0x26ec29186fd12da 0x1be24d7c6fd132e 0x26ec4b68029136a))))) (q (q (q (q (w 0x1bec4d7841d0c9e 0x265c28c870d0a46 0xcc05349af8dfa 0xcdc130893f0102) (w 0x14e430886130b72 0xc8c379890b00b6 0x1c3c26e81ef0632 0x1c0c36082a31316)) (q (w 0xaec1554081800a 0x1b0438484b30102 0xd844cb80070e0a 0x1bf428c870d0a4a) (w 0xa8e0d488568103 0x6f4379893f12e5 0x265c23f8173037e 0x193c151869b01de))) (q (q (w 0xa6c0408413083a 0x26bc26483970a0e 0xd8437b86fd1376 0x1bec29286ef000a) (w 0x269428c870d0a46 0x104c23c408192da 0x20629080808547 0xaae31380850d35)) (q (w 0xa61d8802906f1 0x26321bcc41308ed 0x1bdc040836509b6 0x1be2040c6fd0e06) (w 0x137638483c5132a 0x189a308c0ef02b1 0x25ce0de896d8792 0xd5c2f886190b85)))) (q (q (q (w 0x127c1e1850b0906 0x17b430785fd1076 0x102c2ed85e10c3a 0x1822285c3690966) (w 0xd5c28685c50bca 0x14e41e582b50b87 0x12cc30783cf0a66 0x17b6259849e8bc3)) (q (w 0x268a285c3bd0a15 0x2674285498b89ae 0xe9c014870f0df2 0x1afc37a83a309b6) (w 0x1c1426286f70e02 0x142e384870d0df6 0x134c1ca84dd002d 0x137637b86c10482))) (q (q (w 0x262400b88bd02cd 0x193c34d86f1132a 0x36407380ef0aa6 0x178430e85db081a) (w 0x1be426e84e50aaa 0x1b0437a88db078a 0x1bbc37b87030e02 0x1c1438687090df6)) (q (w 0xb940df864e89bb 0x26a22edc6ef1216 0xfcc1fa86fd09ba 0x142c1b283e307be) (w 0xf5427a86f70e06 0x149429080810a06 0x2064c585190a46 0x1bdc1efc3930051)))))) (q (q (q (q (q (w 0xf7c1b243f5933e 0xfd61fa870889bb 0x140e20780e10c9d 0x11fa1abc5c506ad) (w 0x242c19c450b835e 0x61c0cd82aa8b8b 0x48c4d386f08557 0xa4c31345e1825a)) (q (w 0x1afe0c381850de6 0x1bca360c0ef0599 0x252438445c58b8a 0x133402b8396917b) (w 0x20b419c4989899e 0x15724cac5391317 0x265e288846188c2 0x267637e84611319))) (q (q (w 0x267235fc6bf09e1 0xfec23f499d8102 0x64c4ca499f88fa 0x26824d3c6f31216) (w 0x11a433a89a70632 0x12cc2a2870f0aba 0x149438280810e12 0x267437f88db0e1a)) (q (w 0x1c0c4a485230a32 0x267637e85190102 0x263615184631319 0x268c4d3c8850ab9) (w 0x26be38186f70102 0x26bc37f894907e9 0x1bdc381899d06ca 0xfd628c85230102)))) (q (q (q (w 0x189c30e80650b01 0x6a40de860f0d36 0x26340b984431076 0x1bf423e847906d2) (w 0xd9426e83a10df2 0x1bdc38187090802 0x146438686fb0e0a 0xfd427f84cd0a12)) (q (w 0x1c0c4a480810a46 0xd92200c0810a32 0xf1437c8393134a 0x1bfc45e86f70e06) (w 0xfd427f84cd0802 0x148428c80810e06 0x1006032815a87eb 0x24422c0c2df0679))) (q (q (w 0x30c15e461d86aa 0xaf60ea84868187 0xf82104c1cf0411 0x126428b435386a6) (w 0x121e0ea848a87c3 0x8d2156c1d30559 0x74411b423583a2 0xe5e1a88396846f)) (q (w 0x8e2103c1cf040d 0xd441cc423983a2 0x122e24b84e28733 0x130a24cc49709c9) (w 0xcd449f44c3892a 0x1396045893c89c7 0x24c228bc1d5125d 0x75424448bd83aa))))) (q (q (q (q (w 0x1436248850c8913 0x8921c8c3490721 0x72c14f42258392 0x7e60e381f8853f) (w 0x7ea1eec34b07b9 0xd1c1b641fb838e 0xdae1a3836a86db 0x24ea241c1cd0905)) (q (w 0x12444ba4907920e 0x232e1ae88ca9223 0xa2b4c5690005 0x158c001456b8ad6) (w 0xe2b280028ac7 0x76a2b2c58b03b5 0x186c2bf41db8b1a 0x15ee309857a8aff))) (q (q (w 0x17c22bec5c10af9 0x18642e4458b8c32 0x158e30685628b1b 0x15da0edc60d03b5) (w 0x180400145778c02 0x17062f285ca8007 0xd5a2b4c5e50ad1 0x16cc2ca43578bca)) (q (w 0x169e2d985a68b2b 0x5a2b5c5b30ad5 0x78400b41cf839e 0x7560ea801683c3) (w 0x5a0e8c1d1002d 0x77c00b41d383a6 0x16ce365801683bf 0x5a2e4c699002d)))) (q (q (q (w 0x1b9c00b45cb8dba 0x17c637180168bcb 0x5a300c673002d 0x1b7c00b460d8dd2) (w 0x5e31280168c27 0x7ba004c00903dd 0x4c0f7400f801e 0x7be36681ee8027)) (q (w 0x120e246834d0905 0x145a243c493090d 0xd5445e448d86aa 0x12261aa84888a2f) (w 0x16ca0eac35503a9 0x1de40f745b3868a 0x172635285c883df 0x17922e5c77d0b95))) (q (q (w 0x1e142f845e58f12 0x180633f86008be3 0x184a306c78d0c19 0x18c400b46138f02) (w 0x18660e58910802f 0xd5a30dc3631195 0x1bf2312c41b082a 0xfd4318c7070a9e)) (q (w 0x3c00481d28ce7 0x1b2e01281088d33 0x8fe188823f046d 0x1842366c5690b49) (w 0x137c4a446dd8246 0xec402883988dbf 0x91c24546e3876e 0x25b2230c4610917)))))))) (q (q (q (q (q (q (q (w 0x6dc23e46e7835a 0x13c11b46e988ca 0x1df641685388ef3 0x9842588785867a) (w 0x234a416c4f109da 0x22f600780130012 0x25ea465c007027d 0x153c38348d38246)) (q (w 0x1c2c2a586fc9223 0x142d583b6925f 0xa41cc893180a2 0x24f601381ce9277) (w 0x178c49fc5bf0671 0x25d603e816e92db 0x5ba4c6c21b1379 0x122c2ae499d81b2))) (q (q (w 0x157416183e08917 0x61c19686f2934b 0x26d61d084cc935f 0x20438184851291) (w 0x22f638188bc936f 0x22f24ddc19312c9 0x13b449384bb0a26 0x133c1d0822b1292)) (q (w 0x1c0c37b8989099a 0x11ac1b240818102 0xfec4b0446988d2 0x258614588bc88d7) (w 0x19d24dec46b1349 0x13b24d7c17b135e 0x121426649c1870a 0x14e415a850c9387)))) (q (q (q (w 0xa3445e42b58a66 0xa4c1a149c5864e 0x272643f8476938f 0x13dc41d49cb8672) (w 0x13de27b840c939b 0x273e1888321046d 0x25824e8c0ef1269 0x21b427885130982)) (q (w 0xf1438484d7124e 0x133a4b0c3c70c4e 0x130427649d389fe 0x26dc04049d59292) (w 0x154c37883ad12c2 0x1514387854b0e16 0x266c37e854f0e0e 0xd7c191846c8103))) (q (q (w 0x1bc423883f506ba 0x1c3c2a5870b0aa6 0x1bf42a787070a8a 0xaec15640818102) (w 0x21b24cdc31112c3 0x10f428149b78712 0x26dc23f45038826 0x12e625c861c93af)) (q (w 0x262626b886d1312 0x19cc37e89d71221 0x268c04086ff125e 0x39c07281f893b3) (w 0x103c251859504e2 0x227c2fb85f5067a 0x185c30784830b7e 0x62c1748539135a))))) (q (q (q (q (w 0x39638487050966 0xda407289570de5 0x1bec32785210e0a 0x11fc209842d087a) (w 0x1c342a9854f0de2 0x19d41af835d09ea 0x19cc23e86fd08ce 0x268c04086ff125e)) (q (w 0xc8445e40e593b2 0x21b449384c10a26 0x154c2a786f10e0e 0x24bc33989a30dfa) (w 0x2044b986fe83f3 0x2044d4451381ca 0x14e40e089aa8b2b 0x227c032860f0c4e))) (q (q (w 0x12cc1b4850310b2 0x1b9c34d80e102e6 0x3940fc87090826 0x193c21686fb0e1a) (w 0x24bc3398595087a 0x1c120fcc0810dfe 0x24bc0fc85038a42 0x165626b882c83f3)) (q (w 0x1c1c0b9841d12d2 0x189c4d186fd0a9e 0x6bc37982e9035a 0x3940d4864f0e1a) (w 0x24bc4b580810dfe 0x9842ed833c8dcf 0x205c27885250b6a 0x189c384840109ae)))) (q (q (q (w 0x6fc0de85130de6 0x3940b9892f0e1a 0x1a6c091854f0e0e 0x1bf423386750dce) (w 0x268c04086ff03f2 0x103c1b485028803 0x3844bd85830bba 0x1c34200864f083a)) (q (w 0x48c0728173125e 0x119c33a86e70d36 0x20437f81f90dfa 0x206497896b1346) (w 0xd92072c4d909d9 0xd920fcc4330856 0xa52200c4410872 0xcc445e442b847a))) (q (q (w 0x14644974433865e 0x162c2b240818102 0x11061c983b08873 0x140e042819f02d9) (w 0xa2289c08502d9 0x8d22b2c3b10706 0x136c4d242418482 0x20e423b46e786ca)) (q (w 0xd0c14389c48e0f 0x21661af846c9073 0x57241cc1bb1071 0x20e4485495781de) (w 0x129c436483985b2 0x1741db49698c3a 0x25161d0894492d7 0x3640b789af0d35)))))) (q (q (q (q (q (w 0xe541da497382e6 0x128400f836a872b 0x1394079864e803f 0xd741ef436b832e) (w 0x26dc235836487bf 0x3bc4c1497b89ae 0x26a609786749307 0xc424d5c83f02d9)) (q (w 0x135c27849af8552 0xd041608118938b 0x14e416c82e50c9e 0x12c41c4838d117a) (w 0x13c4276828f0512 0x189c1b5816a8233 0x13c435f82930d36 0xdae15586f302e6))) (q (q (w 0x189c27281911351 0x1afc1b582930d36 0xaae15586f309e2 0x1bbc17288390c9d) (w 0x1a6c077899886d7 0xe3602e80850dfa 0xedc4b98367081d 0x227c2f58477071a)) (q (w 0x185c30786151092 0xf4c313836b0a72 0x149437780810df2 0x12cc29188db0df6) (w 0x1c3429087050e12 0x464485438d8a32 0x11dc2f4882b0a72 0xedc27682ab0962)))) (q (q (q (w 0x1bbc26b83f51382 0x1c3429188db0a4a 0xc642e241198a32 0xe3408c86308557) (w 0x24bc4d180810df2 0xd5c30441198dfe 0x1c3c22a86fc871b 0x56a272c1190dfe)) (q (w 0x174042869b0bc2 0x46423986fe8b8b 0xd8426f89a488e7 0xfd4260886c8bc3) (w 0x10ce22b86750866 0x21241b385c5076d 0xad41b58617135a 0x162c30486270906))) (q (q (w 0x12cc457835707a6 0xfd4382870d06f6 0x1c2429285210a32 0x1bd438084c50866) (w 0x13d42aa80810df2 0x114422984e5125e 0x244437f81190dfa 0x7c24f436b8dfa)) (q (w 0xdae239836a803f 0xdaa1fac371076d 0x46637f811908ea 0x5aa1b5c3d90819) (w 0x39c16743d981fe 0x11ce44286e68867 0x1b8a23ac3830dc5 0x13961ae8383136e))))) (q (q (q (q (w 0x10ec38682e512cd 0x1716339843d0c9e 0xaac19181890ce9 0x57c34d80850c4e) (w 0x1bbc073840d0896 0x227c2a986f10a4a 0x185c30785bf1092 0x1c1425985c50a72)) (q (w 0x1be41db805d0a42 0x1c244d186fd0102 0x1bec38683830826 0x10f4327843b085a) (w 0x171608c892f0ce6 0x1b7440b85b50555 0x1bbc33a86fd0d36 0x203c20e87848557))) (q (q (w 0x6bc0d6864f0de6 0x1c1425982ab0352 0x146438685db0a42 0x1bec2a986f10a4a) (w 0x1c2449786fd0a46 0x11e4233847f02e6 0x17164d181190b8a 0x11d61ae897b08e9)) (q (w 0xaae37e82ab1341 0x193c379841d0b29 0x176c15581a9035e 0x119c23f81730a4a) (w 0x11d429186fb08f2 0x1c0c43684bd0e1a 0x24bc2e286730dee 0x268c08c80810df2)))) (q (q (q (w 0x2212040c6fd1222 0x46623f847d0876 0x127a155c0df12fd 0x2140b744758906) (w 0x176e1e387188b8b 0x1c622f4c54f0e4d 0x4bc3614627878a 0x193e111824e8c63)) (q (w 0x18a2339c45f12c9 0x1bbc43e8083078e 0x1a6e174872c8ceb 0xc422edc5db0c51) (w 0x14c0e846bf845e 0x1bbe1db87188dcf 0x18c2313c6270e51 0x8cc18846318262))) (q (q (w 0x109c17489ca8de3 0x1be62cd824e8def 0x1b0a15dc2bb0621 0x243918013001e) (w 0xd4e1f983528dfb 0xfce49c820704bd 0x233237fc02f04bd 0x68c0b6470181c2)) (q (w 0x2541db47038266 0xaf4283852c8e0b 0x1c260178704857b 0x1c3609d81390d85) (w 0x134c26783a3072d 0xad61c682b48e1f 0xd0a1c6c7230df9 0x1cba37ec28d05e6))))))) (q (q (q (q (q (q (w 0x21f638e88398a8a 0x109c20c892b0e59 0x9a42598784917b 0x14e442184a28f0b) (w 0x81a466c4b31087 0x6ac1a148db842a 0x80610082589217 0x244617882f30719)) (q (w 0xf82495c12302b5 0x14321f0c50107ee 0x1694304829f0a8e 0xa0c27843f78566) (w 0x24be0c886708a03 0xcf24b3c1f104a1 0x31c0e94895912a 0x26661e4863892e7))) (q (q (w 0x97a4cdc22d1335 0x25524d0c1d1039e 0x22524aac34f06a2 0x40436b489585be) (w 0x90426649a3820a 0x4040b5424189a6 0x26b613488949353 0x9322c0c2690b01)) (q (w 0x223c16549d98b36 0x3fc43d49db8b6a 0x3408449dd8206 0x7dc3e84109800a) (w 0x27861c283b693bf 0x278e07980f70dad 0x134a1bbc09106ed 0x1d424f2c4cf0746)))) (q (q (q (w 0x27a63ab89e7878a 0x27ae03380730c45 0x27ac35380630c65 0x1f6c2a287ba93d7) (w 0x1e524f7c3c513db 0x27ce3d289f18a8a 0x15143e249ef93de 0xf143b049f5900e)) (q (w 0x27e62a2875493ef 0x1c024efc9df0e3d 0x3bc20649fb86d2 0x27a64f4876093fb) (w 0x1d5c35081850c59 0x1cf42a387da93ff 0x280e22f84769403 0x1d9a502c0df11a1))) (q (q (w 0x3bc4bf49f993f2 0x1af42a286aa940f 0x1adc1e286a69413 0x1d4403986a09417) (w 0x3c00485e4941b 0x9d40044a0f8fd2 0x243624a1184f6 0x5ba509c73f001e)) (q (w 0x285e07b8a15811e 0x240e881cf04b1 0x17c250cc1ef001e 0x13449e4a1b878a) (w 0x284a49ec25b04b2 0x4c50c4a138026 0x2400785c89433 0x287635880130d62))))) (q (q (q (q (w 0x1d5a50fc0130d91 0x3c50f4a2187a6 0x1b2250fc75b0012 0x4e40b84a23811e) (w 0x2245114a2581e6 0x1d5c1e387509447 0x4ec3644a278c5a 0x28843164a298272)) (q (w 0x1d741b487529443 0x28b628b870e9457 0x84610b821104b1 0x2472517c1a512e9) (w 0x115c34a491d878e 0x4e436d4a3188aa 0x5ba519c73d0276 0xf143e24a358352))) (q (q (w 0x115c33c4a378f2a 0x135c2774a398e7a 0x28f609789a89477 0x5a4d4c1391351) (w 0x28fe04780830112 0x5c2520c3c50c81 0xf1c3dd4a43811e 0x25cc04d8170948b)) (q (w 0x29261e38636948f 0x1f2a525c3c70c89 0x28c6518868508be 0x200c526c3d30c85) (w 0x29461b48718949f 0xd408b83ff0221 0x8bc387411781ee 0x294e29082bc87ff)))) (q (q (q (w 0x26663cb89990fa9 0x247648e8a410c65 0x84450c49999332 0x11ba520c3150626) (w 0x116252ac35d06be 0x295423e44599462 0xbd617a834294af 0x9f40ff807f04ad)) (q (w 0x9fc13c8a1c84af 0x13a625984e894b3 0x152c3554a5b84d2 0xb0c4934a5d8d72) (w 0x1aac2a786b48587 0x1a9c1e3862294bf 0x21b42a486b494c3 0x287428c86b9097e))) (q (q (w 0x154c3554a63863a 0x298e5318a658d3e 0x299e3a4841d0ca5 0x29a6396841d0ca1) (w 0x29ae20b841d0cc1 0x29ac33684190fb1 0x1ea4213865c94d7 0x1282535ca6b0f6e)) (q (w 0x10643eb4a6d908e 0xf1435b4a6f8cd6 0x29ce4c2847e94e3 0xed253ac5210d71) (w 0x100a53bc35d0732 0x1ab253cc1cf12aa 0x216e42d86230336 0xe32025c04b00b5)))))) (q (q (q (q (q (w 0x29ca53dc287051a 0x1cc38c4a7d88ca 0x3cc07b86c294ff 0x2a0e0d6847c9503) (w 0x1232243c355090d 0x124c28b448d8926 0x122624984888a2f 0x2442083c10713b9)) (q (w 0x216c4ff42ed85da 0x1bf60dd86fc90b7 0x2a02488c3511289 0x4c34c494581f2) (w 0xfde27c83f68d33 0x234a4eec0f7145d 0xd8430d48d382ea 0x19ce0c986728c37))) (q (q (w 0x262208bc1e5022d 0x15c1cb435986b2 0x1a624c4c4cd099e 0x344cd469983de) (w 0x45e00381169337 0x1bda1acc35d06b1 0x141430e46f78332 0x1cfc50949ff895a)) (q (w 0x28be14284f29427 0x236a465c0051195 0x191a254c02f0952 0x2a163d28a81878e) (w 0x2a1e31083c70d01 0x13ba544c3690945 0x1fe2277c495092e 0x16aa545c7a506d2)))) (q (q (q (w 0x2a3e3828a8d94ee 0x19ea548c0570769 0xf243224a93831a 0x2a5e1e387a2952b) (w 0x203254cc91108f9 0x5aa54dc7f90966 0x15c11a4a9d81f2 0x218211ac4cf099a)) (q (w 0x2342e448618106 0x24c4774a9f8126 0x133c4f284989543 0x1fd425988088933) (w 0x2a9600989a09547 0x9ec0f78a11001e 0x4c3064aa784ea 0x2aa63f58009001e))) (q (q (w 0x4f2270c4e109e1 0xeac02d4aab818a 0x2ab602680988757 0x2abe32183c90f41) (w 0x7521e8c3d106ad 0x124c004800f0026 0xa8615086989563 0x1c6a0e7c013039d)) (q (w 0xd3c1d84ab394d2 0x24c482434f8aca 0x47c08e856a8acb 0x80e10182d6920b) (w 0x171a55ac28504b5 0x24644254ab7877a 0x2aee2a186b49573 0x1a9a55ec27b0401))))) (q (q (q (q (w 0x8bc55e4abf86d2 0xbcc0df8342957b 0x107407389029583 0x8445584ac385ca) (w 0x223419b4ac5857e 0x3c0048612958f 0x742564c7e10026 0x100a565c0130012)) (q (w 0x1e64009800f0012 0x1e6c0fb87188f33 0x2b3e40e8250959b 0x1a1240ec81d0941) (w 0x125c27641218242 0x4b40904495892a 0x2b4603387a08243 0x2b4e07780df0cb9))) (q (q (w 0x1b6a2fdc1f70bf5 0x2b5600780130012 0x2b5e3008191002d 0x2b660c8818d0c3d) (w 0x496092812d0ce1 0x2b4c32880e10e35 0x5f40c0863895b7 0x2b7e007801695bb)) (q (w 0x172a3e7c7cf15a9 0x1f7c00780130012 0x283e0098a0e8fbf 0x1fda56ac1f711a9) (w 0xeba570c72d03ee 0x2b961b48ae380e6 0x296a573c0ef059d 0x5aa302c2690c0a)))) (q (q (q (w 0x9a419d4ae9804a 0x2bb6073889495d7 0x2bbe16f817f0671 0x1eea578c07311a9) (w 0x169c3054af38aa6 0x182e0d488768b4f 0x203e4a0880f0ec1 0x1a0c232876f1309)) (q (w 0xa5a4a0c4310f5a 0xa5e05480a50432 0x2bd6332817f0d65 0x24ce16f89330b01) (w 0x21d257bc0831569 0x154c3d34af98352 0x2bf60ff825c95f7 0x1e9a57fc0630d51))) (q (q (w 0x10c1124b018a96 0x117422d85c69607 0x934581825088b7 0x2c0e041870288bb) (w 0x22c2281c1330a05 0x20c0b648b1825e 0x1b3e03c86ce960b 0x2562583c08d04b5)) (q (w 0xe4c2684b098262 0x13ca586c4d91617 0x96412d802711b6 0x2c463748a72961f) (w 0x5e43d486350d06 0x1eb40b981870306 0x2c4e0bf865d0ede 0xfca48bc481122d))))))))) (q (q (q (q (q (q (q (q (w 0x17412e4b158e12 0x2c661e987a8962f 0x16823c9c3c90f25 0x3b42af4b1b8a32) (w 0x2c7625d8a3a8abf 0x1e9a57dcafb0e71 0x9c46d4b1f8a9e 0x205c18281589643)) (q (w 0xa8e15185389647 0x13c446b83a706c9 0x157e074855e91af 0x11f4232894f08fd) (w 0x1bc034856888cb 0x2c9e56d86a8964b 0x93a46bc3fb11ad 0xa142784b2990a6))) (q (q (w 0xa44145858e9657 0x2cbe10d886c965b 0x296a598c2611389 0x13041b245718ae2) (w 0x2cce1ac88848983 0x11f24a6c4671299 0x63c3414b35837a 0x1ffc2a1880c966f)) (q (w 0x15142a187c29673 0x2cf617083389677 0x1f1a54bc417152d 0x202a59fc5450a82) (w 0x2d0659f87cb0a96 0x2d0e40685450f91 0x2602366c6cd053d 0x99c48d4b458aae)))) (q (q (q (w 0x1b5a4e4c9c91237 0x151431b4b478a8a 0x228c5734b498c8e 0x2a5e54b84769147) (w 0x94a5a5c5410e55 0x2d360ae885390a6 0x9725a7c5430fa5 0x18c46a4b518126)) (q (w 0x206640c815a96a7 0x2d561a3834b0821 0x2025abc22f0101 0x2ec3664b5984ba) (w 0x24f404046cd8396 0x3bc4c8861096b7 0x25e622289789323 0x200a5aec08d1271))) (q (q (w 0xda44874b5f878a 0x2d8e49b808096c3 0x11da5b2c09304bd 0x105c3224b67882e) (w 0x2a1254bca9708ee 0x117e54b8a8708be 0x2a1e3d083c70c85 0x11dc1e984171009)) (q (w 0x2da620b87c8952f 0x2dae39385430e5d 0x24d25b6c5430ebd 0x1f2a5b7c2df01ce) (w 0x200659d88010a9e 0x2cee113827704b5 0x1af253fca7f0d39 0x1a6c3284abb9576))))) (q (q (q (q (w 0x250c32a469b9212 0x13cc48e49099212 0x2b6c073864a923b 0x15143374943880e) (w 0x15145244b718cbe 0x1cc0ae4a4993e2 0x2a125bac0e116e7 0x3c5654a499492)) (q (w 0x152c3954acb83de 0x1f0c2a487c696ef 0x2de62a587628f87 0x20f2585c4db1615) (w 0x4f241ec6dd08ae 0x1ff25bdc013001e 0x1c723fec54b0a9e 0x152c4014b7796ee))) (q (q (w 0x1f0e3fe87c296fb 0x1e9c3fec5450f71 0x2e062af88ae96ff 0x1d525c1c54f0f61) (w 0xacc3664b7996f2 0x2e1e2a7868c970b 0x1f4a564c54f1591 0xa444e24b898a9e)) (q (w 0x1e742a487a09717 0x15244014b8d878a 0x283e3f48a0e971f 0x2e463ca854f0f39) (w 0x18a25c9c54b0f41 0x246a5cac64505c2 0x99c5ca487f90fe 0x1fea5cbc33b0672)))) (q (q (q (w 0x2e4c3ca4b998a92 0x2e6e2a487e09727 0x2e76060840501ad 0x1fea5c4cb890f75) (w 0x1f125cfc7c50a9e 0x2dec1884b7d96fa 0x2e1c3424ba19596 0x1dc42a7877e970f)) (q (w 0x2e961338b489747 0x1cf25d3c54f0c6d 0x1f2a5d4c7bb0aa6 0x181e30385530a8e) (w 0x18da5d5c9c50f89 0x2b3c2514bad8aa6 0x2ebe2a9871c959f 0xb844e54bb18e22))) (q (q (w 0x2fc30c4bb3882e 0x1cc42a98754817f 0x12442478532976b 0x1e9c077871c891f) (w 0x14ce4498ae68923 0x2e82449c44712f1 0x224c23b4979863a 0x151440645898b12)) (q (w 0x2ede22b86909127 0x4f25dccb010f69 0x3a5ddc005000e 0x1a645d04bbd863a) (w 0x1e762a1879c9743 0x2b7e004801315bd 0x2efe36b85530d89 0x2efa5e0c12d0e21)))))) (q (q (q (q (q (w 0x545e1c00b0022 0x1b142a38882978b 0x1b160058011002a 0x1f225e3c5410e8d) (w 0xf0422d4bc98aa6 0x16762ce82d088b7 0x2f2e0c9819b0c41 0x2a225e6c0f50b91)) (q (w 0x105c29c4a8983ee 0x17a438e4bcf85c2 0x2e0e5c187a697a3 0x2f4e38c82e10f45) (w 0x2f561c682e11551 0x3c00480130c01 0x2f662a287be97af 0x1a02098c13102cd))) (q (q (w 0x90c27041678326 0x2f6e1e287a089c3 0x1f6a5eec3c50805 0x153c3af4bdf8a8a) (w 0x5ec33d4be18eaa 0x2f9609b86c897c7 0x2f9e10d823d1595 0x2ac2530c95714c1)) (q (w 0xa3c5f4c32b064e 0x5ec0c2862097d7 0x1ffc2a787c897db 0x1fc42a787c097df) (w 0x1c442a8872697e3 0x6ee0dd89c68aa3 0x24be5f6892f0c45 0x15344e3c5471015)))) (q (q (q (w 0x2fb45e3874a97db 0x2fb62a287c0978f 0x20f25f9c1770d0d 0xf4c5a4483d82f6) (w 0x152c2a9874697eb 0x61c0c0865497ef 0x197c2a9865297f3 0x1cec2a687c697f7)) (q (w 0x6643254bfd97ee 0x152c3354bff830e 0x10642c44c018cbe 0x2436b458981c2) (w 0x1f02601c013001e 0x199a602c7410aa6 0x1922603c65f0a9e 0x19c2604c18102f6))) (q (q (w 0x3026604864b031a 0x1e8a605c3690fe5 0x300a606c65b084e 0x284c2a98c038f7e) (w 0x30462138748981f 0x188231dc63b15bd 0x2b6656c8649032e 0x199a56fcc110ca5)) (q (w 0x65c3254c118a86 0x60430f4c13830a 0x1bb2609cc130c46 0x19c31b46ed8a8a) (w 0x6343474c158f2a 0xc945074c178cd2 0x8d626b82349833 0x2d0260dc52517f9))))) (q (q (q (q (w 0x306c18c8c1d8a4a 0x30862a98794983f 0x1f2a564cac91805 0x73a611c74b025a) (w 0x73e00781ef0012 0xf14610cc210e6d 0x25de4bb8744984b 0x28e439d4c25984a)) (q (w 0x14942958bb89473 0x30a61e2879a984f 0x2f5a433c867049d 0x154c3424bd78d12) (w 0x2b4656886429857 0x2e72124c2490755 0x25454f42c5858a 0x203e125880e8757))) (q (q (w 0x2c224a1c2c71285 0xd6c1ef4a9f833e 0x6c60d88b1087bf 0x118215ac48f0569) (w 0x13bc46b44618a22 0x40c07f81d0891f 0x18040c6864c81ff 0x1f1427487c88a23)) (q (w 0x18dc22b862091af 0x2c4611e82369613 0x18aa55fcabf0d65 0x267c2214b9d975a) (w 0x1ce25d6ca5708fe 0x5dc4954a6794ce 0x190c3e3869100c6 0x5d434a4c2d8d72)))) (q (q (q (w 0xda43e04c2f8d7a 0x2ff21b5c40f06d6 0x30ce5a08c318632 0x30d6507854b1805) (w 0x12625aacb550ed9 0x10743334c37848e 0x2a544024c398f62 0x30f613d80809877)) (q (w 0x22e25e4cbc90e91 0x105c39e4c3f83fa 0x107433247398e72 0x2fcc3564c418f5e) (w 0x13c25f9c92f0c72 0x1ee2123c289048e 0x1a1a144c7db082e 0xf341e84c4382ea))) (q (q (w 0xf460318866879b 0x1f52622c46708f9 0x311e40287b3082e 0xd0a624c7390e91) (w 0x74424c4c4b84f6 0x313e1748784989b 0x2ffe5fc8bff0d41 0x28fa628c1970c59)) (q (w 0x194a511ca230336 0x22ca51fc7310332 0x155c4b24c53834a 0x315604189868aaf) (w 0x2ef203dc07b0729 0x25544d04bbd8642 0x31662928b7898af 0x5ec33d813517c9))))))) (q (q (q (q (q (q (w 0x31625f2ca290d42 0x152c3fa4c59983e 0xba43c28c5b8f82 0x316404085251802) (w 0x14942138c0098bb 0xc8c3244c5d98ba 0x307462e81930332 0x88c4804c5d98b2)) (q (w 0x296a62fc3111203 0x20ac46c883b1246 0x25942dc85bb089e 0x20462d82690676) (w 0x20ee62c8c1d0a4a 0x309a491cb9b0fd1 0x19c241dc83b082e 0x317460e8a9d0646))) (q (q (w 0x20ec0c3819302e6 0x4dc3384a5b98b2 0x3e45e64b9b8276 0x4e40998600979b) (w 0x19c409a85c88c03 0x61c52d8b9b0c02 0x20ee62c883b0326 0x20ee41d852516f9)) (q (w 0x1d0a4ecc9d90675 0xf146108b9d00f6 0x314432a4a5b87a6 0x5cc54e895916fb) (w 0x20ee41d8c1a953b 0x19342e48bcd02d5 0x2e6e5f186a08c9b 0x133c0fe84971779)))) (q (q (q (w 0x2e3255cc22d1572 0x2ae44918bbd16ba 0x8b418882a70c3a 0x248e41d8c1d14b6) (w 0x14943e1861d09a5 0x248c52dc05300aa 0x8bc15283109247 0x152c29285e4971b)) (q (w 0x14943e14bbd8dae 0x2ef460d8b8d179b 0xb5a5f1c9231076 0x125c00981fd0422) (w 0x8bc267831d0642 0x32c292861d0f86 0x2ef460d81fd818a 0x20ec60e892317c6))) (q (q (w 0x64c0c386709247 0x61c3534b9b9736 0x6643264bbd8ea2 0x4d40c385c88c9b) (w 0x2ed25f1cb9b17ca 0xe40524c1b830e 0x200c55c8b98984f 0x8b418882a70c3a)) (q (w 0x153429288029573 0x2ae655c8b998e8a 0x2e343fd8525171d 0x307455c8b990be2) (w 0x17c23fdc9231076 0x1fec5cc8a5b03fa 0x7f6491883b183a 0x1fee09c813b0c19))))) (q (q (q (q (w 0x1f242a585251011 0x1e455a41fd83fa 0x1b7e36f83649077 0xd741b183a31291) (w 0x220a371c6e30762 0x85416b49238a8a 0x98407a82ef1476 0xb5e37b89651802)) (q (w 0xc743488a0f08ae 0x74420b8323054a 0xc8449088ff0466 0x2d043e187630f12) (w 0x152c163861d17ee 0x296e0fe8c1f0a4a 0xa943e182d71681 0x3d460042d797fa))) (q (q (w 0x10144c080cd05d2 0x249c4d2850907c2 0x300c20b82d7089e 0x14ac152831d0f4e) (w 0xc8426b82330dae 0x2ff45a087c31242 0x296c29287550c3a 0x273a066c1fd183e)) (q (w 0x28ac3a840f583a6 0x187418689208467 0x2d0406681fd0f86 0x187a066c52517fa) (w 0x25640fec19b0332 0xb5e0b98a9d01f2 0xf8652e818716f1 0x5ac16b864d0d91)))) (q (q (q (w 0xf840b9815507b2 0x287a16bcc1f019a 0x64c30043d9830e 0x2ff41f0cbe50276) (w 0x101616b8c1f019a 0x18065cd813717c5 0x307c16b840517fa 0x306c53240cd819a)) (q (w 0x33629280cc85af 0x18b2202c60105ad 0x19365e5867b0322 0xeda4acc0871569) (w 0x6e462249cf810e 0x28ae0bf865a8373 0x269e1ae84db134d 0xa5252dc09518ad))) (q (q (w 0x9a44464a9d845e 0x22c1ca4ab9909e 0x10b62168472971f 0x187a4a1c943164d) (w 0x4144ba4b27831e 0x2e6607d8c5492eb 0x18825f1c41d0cb5 0x19225f2c18b032a)) (q (w 0x77c6264b27964e 0x91402d4bf783aa 0x86c11e8a9c848b 0x2a7627884cf09da) (w 0x17c260dc5430f71 0xfca60ec1390276 0x4ec4b14c4d845a 0x315e48c816c98a3)))))) (q (q (q (q (q (w 0x26224aac9550481 0x2f94593498989ae 0xbf632c82fc964f 0x1c4a484c9090e25) (w 0x1a84506875d15aa 0x60c0bc862095ab 0x2a1654287da97cb 0x304c3308add0d59)) (q (w 0x2ef65de879695bb 0x304e3e981870ebd 0x18ca62cc1870ea9 0x18ce3cb87510336) (w 0x27de4fb818714e1 0x1ad2538cc590d55 0x27dc5de46b59826 0x2ef6142862c93ef))) (q (q (w 0x197c609c18b0d09 0x1aac0bc868498b3 0x19540ba86a098b7 0x5fc3244c5d8cf6) (w 0xdc14680ac98c3 0x2bbc06f881a98c7 0x19840ca863895df 0x29c43dd41fd83fa)) (q (w 0xa441458c0298cb 0x319e1d389488517 0x11fa510ca210ec1 0x5e46304c69836e) (w 0x31ae033801698c3 0x1ab2625c2f31895 0x2e6c3ab868702f2 0x31b644c81589737)))) (q (q (q (w 0x2162637c3c91739 0xa144e2485986ba 0x31ce0c7863698e3 0x31d63aa81930d09) (w 0x1d5a63bc269066d 0x1d420fec1fd16fa 0x153c3f0416782ce 0x541808bc296fb)) (q (w 0x31e62a787809787 0x3184325818b0ce1 0x10c423f4c5d98ba 0x1a540bc876698c3) (w 0x18f40fb862898f7 0x2236033888c98fb 0x4dc09a81d11279 0x320642e823e98ff))) (q (q (w 0x2b1a641c27f15f9 0x4d40ea4ac78d36 0x37c5b94c85826e 0x322611681d0990f) (w 0x1ca2645c1851691 0x9a4646c7f303ee 0x2df65be87be991f 0x2dca648c54f0fe1)) (q (w 0x6b423f48999132 0x131e26384e89927 0x1d7a64ac57b0b71 0x325e2a7868d0326) (w 0x188a64cc0df1131 0x261a64dc671031e 0x59c3cb40fb81f6 0x1c7c0c3869c82cf))))) (q (q (q (q (w 0x32660fb8c98930f 0x140264ec2e51131 0x2f9464d450189ae 0x2b6c4a1869c97cb) (w 0x16760fb859c9287 0x1042380c0730e01 0xda4208489b9136 0x1acc503872495b7)) (q (w 0x9c1034c9b8f5e 0x964590825a993f 0x2bfe57f86349643 0x171a650c06502b9) (w 0x11fa210c421084a 0x2ca40ae4425891e 0x213c64a810c9653 0x74022856a992b))) (q (q (w 0x56c128824f016e 0x1cc40b883516e6 0x4cc0cf816a803b 0x2de2df833a808b) (w 0x36c08680b102b1 0x5ac09785e48163 0x200a06dc13113ba 0x1dc2f24131938a)) (q (w 0x5440524ca380fa 0x66c06d864282a3 0x66433581930d22 0x32960b981870d72) (w 0x3cc07b8a9f0bc9 0x19ac3488643194a 0x6640c9819b0d72 0x3cc2f24ca5830e)))) (q (q (q (w 0xcb45e34ca781ee 0x2f1e6528763062e 0xa345078327138d 0x1243a380a9050e) (w 0x329c03b816d0276 0x6340c8866b0c86 0x1d8c0b98bc70d22 0xbc45074049994a)) (q (w 0xa3460c428785e6 0xbc4143834285e3 0x19ac32186910652 0x1ae40c0818502f6) (w 0x32943b181730092 0x34c6318a0e8093 0xdc60c40d38652 0xa1c06982f18222))) (q (q (w 0x54c17840d38652 0x1a44194828701a6 0x1ae40c2817b0c86 0x32943b1817302d6) (w 0xa1c17840d38092 0x190c34883290296 0x1d8c0b9818502f6 0x54e0698049194a)) (q (w 0x36c2f28091150d 0x36e0b7804d025e 0x190c651813917f9 0x5bc06d86910322) (w 0x5cc06981530d72 0x328c0b740d38092 0x190c348816b025e 0x6040cb818d0d72)))))))) (q (q (q (q (q (q (q (w 0x5cc02480d30cd6 0x34e2338b408093 0xd5a06dc28f091d 0x30c44054153877a) (w 0x22145a04197967e 0x21d43c487e908fa 0xa1e02487d702e6 0x44e23d814d0225)) (q (w 0x11f20a6c13b0de1 0x5cc62242f194fa 0x62c069869088f7 0x65c3b182870cd6) (w 0x1f5c23e80490fae 0x2ff2069c1730092 0xa1e5a081978646 0x205c2f2c5b50671))) (q (q (w 0x1f1a3a3c2e90de3 0x16f42f5847708ae 0x1a4433582e9109e 0x34c0b7819f034a) (w 0x18242864763810a 0xadc1e585c29017 0x11dc25a855707de 0x20ac2f585390a6e)) (q (w 0x213c64a85b90b7a 0x2ff215bc26905d2 0x694653816d0276 0x1d8c06c82b70cd6) (w 0x21406987870fce 0xade4048bdb0e16 0x1e841f7c08501f5 0x109c3da866b078a)))) (q (q (q (w 0xade40482b7082e 0x1e243f4842f0859 0x2a0c55744278852 0x14342d3829e8853) (w 0x325415880b5085b 0x1cac0738b6f081a 0x25b43fa85530a52 0x34c17487851302)) (q (w 0x10dc3da88090cd6 0x1554209894b086a 0xd844bd880307c6 0x2d63e387890fd2) (w 0x104c4b28287176d 0x12602487c704d2 0x1243eb80b50915 0xff41fd836109ce))) (q (q (w 0x200c49387c28093 0x1261fd83fd0092 0x187205ac1a702d5 0x9a409843e3963a) (w 0x4c63e18b4104c2 0xfee20b85270f69 0xd3a1fec31d17f9 0x1fa426684db03f2)) (q (w 0x7e628d861d0f12 0xffc45d82d50299 0x2154207434f8a2e 0x2d9404681d2885f) (w 0x122e4508950886b 0x8b449b8939001d 0x169e03e89468aaf 0x1b7a3b1c89b02bd))))) (q (q (q (q (w 0xd741b080e50976 0x12ee260886c81cb 0xe5a260cbbd0de5 0x2455246f38742) (w 0x1de454847a1801e 0x12f449d4875846e 0x13c425b84f309be 0x278225bc8e3138a)) (q (w 0x97c04044df80ba 0x270405083b69277 0x145c529494b89e2 0x1a6c48445078a0e) (w 0x178623185e09213 0x2024bdc17f16e9 0xff456549c19096 0xe8427083991242))) (q (q (w 0x13ac014855d1262 0x125425e84bf0a76 0x147425b848d0a32 0xa443687c28053) (w 0xa6471851b0a32 0xe8606f817f1129 0x2bba1fec4fd0821 0x2fb43fc44b782fe)) (q (w 0x15602a86f2897b 0x300a25fcbd30ea1 0x26bc5dc44eb8a8a 0x23c43d8afb0272) (w 0x29041a1453b8112 0x2c6a379c22f0506 0x2cdc3a949318a4a 0x11fa4e3c3130636)))) (q (q (q (w 0x1ea43548a8301b6 0xbcc32e818d02ea 0xd0c18b858f0d06 0x1dbc14983150cb2) (w 0x2a0a06dcafb02e6 0x10963d486a9084a 0x5cc3b7819902fe 0x21ea4f0c0db0ea6)) (q (w 0x29064ee8a9f18a6 0x2904529cb130d51 0x197406d875315f6 0x5e421249e193c2) (w 0x1dbc4f086830326 0x109606d875302e6 0x25bc4ee8c5110f5 0x5e44f0c7a90d52))) (q (q (w 0x36c3a98afb0326 0x109418d8b2c94fb 0x2904354442595f6 0x1ea40cc81870cba) (w 0x62c53e865c9483 0x36c3a984250d06 0x10961898afa81b7 0x8744b1805b0159)) (q (w 0xbd40ba86a912ba 0xc5c341818d0f52 0xa341a182f30cba 0x2bec18a84250b1e) (w 0x1f405140ad82e6 0x4ec09c805b10f6 0x1ea4354895d015a 0x1a0c32e818d02ea)))))) (q (q (q (q (q (w 0xd0c18b82f3043a 0x10942c7828d05ea 0x28e0b98afb062a 0x64c0bc89e10cb9) (w 0x28c3a98afb0316 0x7dc2a088ec815b 0x1bec1918ac70f72 0x41c4a782690e36)) (q (w 0x1ba464986fb00ba 0x6c43818963008a 0x1ecc3d6876f1606 0x28c3a98afb01b6) (w 0x1d4c52980ad0d06 0x4cc52940db8146 0x28c3a98afb01b6 0x1a0c52080ad0d06))) (q (q (w 0x28c57d8753015a 0x1a0c18b8afa8147 0x18d40cd87530322 0x11f2056c0a30f52) (w 0x50405681731282 0x36e056817308fe 0xc542c782f3022d 0x1d4c3548afb138e)) (q (w 0x36c341818f02ee 0x36e051863502e6 0x2bec0998ae90e05 0x5cc056817d0d52) (w 0x36c32e81890d06 0x1e4a06dc0a30c6a 0x4ec3d9816d0116 0x22cc560887b051e)))) (q (q (q (w 0x5dc0c486a90cba 0x271c18a86830b1e 0x18d40b98afb062e 0x36e06d80ad0146) (w 0x63c32e82f10d05 0x2b406d8753032a 0x1dbc0b980a30c6a 0xc8c5bf40a38f5a)) (q (w 0x36e22a8476815b 0x56a056c0ad15f5 0xc542c741079052 0x174438421d8626) (w 0x306a17acb3b0672 0x1cc37c44258632 0x317a2a0c269109e 0x36402e89350536))) (q (q (w 0x962374c16b02da 0xe8237cc25b193e 0xc643fe479384d2 0x15e41e280748ffb) (w 0x10c04e80758ac6 0x5bc1268133038a 0x38c06e883502e2 0x160444a85b501b2)) (q (w 0x28c3b686d10cba 0xcd40aa847100ba 0x1b4c0b640e384d2 0x71651281a513ba) (w 0x1c6c0fb80e3125a 0x38e57d805d0df6 0x18d4485828d0439 0x2bec071875307a6))))) (q (q (q (q (w 0xa363fe8afa81c7 0x117416581d9053d 0x213c2da8835111e 0xe745c0445d84d2) (w 0x1814211841f18da 0x14643db85a10f0a 0x1a0c091854b0f6a 0x1eac1468753015a)) (q (w 0x7dc051876d0da2 0x38c35480690e36 0x1e9a056c7a70df6 0x6a43bb40e38ffa) (w 0x16642d2845c8847 0x152c2a7856908bb 0x197416f889501ba 0x1845bf87a70846))) (q (q (w 0x1b4431a8aff00be 0x1eb4051876d0ede 0x3763a982690602 0x5bc32e80d91129) (w 0x15e605181ad038a 0x10fc3db85a10f09 0x19740de847f0826 0x3742bc86a90f26)) (q (w 0x1ea4071875304d2 0x28c57d805d015a 0x2b637d871b03ee 0x28c3a982691185) (w 0x38e37d871b03ee 0x2b4071828d0f4d 0xa3618c8752815b 0x16663d785211771)))) (q (q (q (w 0x37412840ad815a 0x2ee429087af03ee 0x20d413483350e36 0x2b416c884f0b6a) (w 0x2c6457d80a30df6 0x2e403a40dd8c6a 0xb3c16580430032 0x16640fb80e3049a)) (q (w 0xcd438d876d0da2 0x16d4447883504d2 0x1bec05682d9109e 0x55406e809d0146) (w 0x7dc03e85788033 0x4ec09c87af10f6 0x6b45dc86e90a42 0x2bec38d80190f52))) (q (q (w 0x2b416c86fb04d2 0x26ca00cc0dd0146 0x2cd44428043887a 0x152c2a7845c80eb) (w 0xb3c07487a7164a 0x1db436881f701c6 0xcd457d83010e36 0xb6442785b5111e)) (q (w 0x2b605186fb015a 0x2b43d7854b11d5 0xa343d380190d52 0x14d200ccb7f15f6) (w 0x9c413686191316 0x236426384a0815b 0xcf42da85bb0bee 0x14643db84b3015a))))))) (q (q (q (q (q (q (w 0x1ec43da80a30172 0x245c27440dd8f5e 0x17dc46c80ad0942 0x23f42da85bb0966) (w 0x2e406e822f0672 0xc043d782cb059e 0x223c2f240ad8146 0x24c405180ad01bb)) (q (w 0x6438d87b50a42 0x2b6580875315f6 0x2b43d8842515f5 0x3a621287b081c7) (w 0x5843d3892b0d51 0xd0c341884900ba 0x22a418b85ff04b6 0x2b1425986bf0942))) (q (q (w 0x126447e85050902 0x13d429083190f5e 0x92c27383010146 0x640718315045e) (w 0x1872136cafb015a 0xc6410e8499157a 0x38c1368315045e 0x2bec00c84e7015a)) (q (w 0x8bc4548258815b 0x2bec00c824b0602 0x2bec07480ad03e2 0x3a628c8bb881c7) (w 0x46c0ad853b0d51 0x212c02e80a30d7e 0x14145dc421d845e 0x205c05681f1043a)))) (q (q (q (w 0x3a42d083390b6a 0x38c3a98b1f0f62 0x87657d80a30032 0x133c26a84e90b31) (w 0xce42dd88d9043a 0x98407487b70b42 0x2c7c3d8822f04b2 0x2b40f880e30ea6)) (q (w 0x660518afb0032 0x14fa056c22f1241 0x6d417840e38802 0x984258883081d3) (w 0xeda10ec4f109da 0xc6457d426d810a 0xa3626b8b8284e3 0x872178c9271705))) (q (q (w 0x1edc2d0828d0146 0x643d985090a1e 0x87613887531772 0x1eb42ad852113a9) (w 0x1ecc5dc82f10a5e 0x2ee427a88fd0032 0x2bec18e858f043a 0x665bf8afb0642)) (q (w 0x2d0210ec5ed0eb9 0x152c38e42718a42 0x645b78b76851b 0x148460085170912) (w 0x108c45b895305e3 0x1c744ab86ab0122 0x122400c849306aa 0x16d440b83b700ba))))) (q (q (q (q (w 0x132c18c8b79172e 0x12ac1388bfd0762 0x145c2468521090e 0xbc409c8952884b) (w 0x30b4048842303aa 0x16d440b84250a96 0x12342498355172e 0x2de419183b700a2)) (q (w 0x145c1d884cb0632 0x121c255827117fa 0x231c20642f18a42 0x24244a1842591a2) (w 0x16d42098985113e 0x98410c833b071e 0x124c1aa87051172 0x129c25684890032))) (q (q (w 0xc8455883b700ba 0x12344d2832308da 0xc645bc844106be 0x145c1d884c9063a) (w 0x121c255827117fa 0x227c212445d8a42 0x88420985b504c2 0xbec4a1838f0672)) (q (w 0x21403a803b1212 0xd5422e808105e2 0x12b424480190926 0x2ac41db805d094e) (w 0x2694191846d0642 0x2de4220835f091a 0xec4264831d0632 0x12ac1388bfd0a2e)))) (q (q (q (w 0x300201dc521090e 0x34c3bb854b1826 0x11b45bc803b02e6 0x2ff44d283190646) (w 0x1234249835504e2 0x12ac1d884c90882 0xee1af8521090e 0x1c92138c5490e55)) (q (w 0x2372178c72d123e 0x2ada1c7c5b50c1e 0xac4b943c38786 0x1cba212c84b0d7e) (w 0x1bba220c3191696 0x1c94207836906ce 0x110427a852111fe 0x1cbc50185e7113e))) (q (q (w 0x58c0b980d90632 0x1c7c45e81a10cee 0x58e0d38651035e 0x414080899b0d85) (w 0x148448341a18a46 0x2a3a220c22d1336 0x68413880950a42 0x25422084250e4e)) (q (w 0x68638b870d1182 0x4fa138caa11181 0x9c40038005028e 0x2544258aa102de) (w 0x2ec20a3cbd10e12 0x122a0a3c1470342 0x242415e840f0a12 0x194438b872d1566)))))) (q (q (q (q (q (w 0x10942f441a18032 0x1c745d8870d02e2 0x22ea138c00d0e2e 0x1b0c5d8870d0882) (w 0x10945e8427184e2 0x5c45d880050e2e 0x212c5e842bd84e2 0xaf40038005027e)) (q (w 0x9c2212c2710056 0x17a215ec2bd1196 0x205419f4441924a 0x242400c8369094a) (w 0xffc240848d0912 0x1c9422082610bd2 0x1438c81f1040a 0x81638e871302e6))) (q (q (w 0x1c74102884b0bd1 0x5bc4358a35057a 0x8160a38271084a 0x22436181391761) (w 0x11f2138c205011e 0x26ba15ec47f091e 0x152c393872b045e 0x1c4438e833f8a9e)) (q (w 0x23c3618271175e 0x25ca102c2050112 0x1afc2c8816b011e 0x68e0d181330e06) (w 0x2ec40d183231001 0x5aa0d1c717040a 0x25140b542058c62 0x58c06481a084e3)))) (q (q (q (w 0x5b4512817101b2 0x26bc154822f0cea 0x146438f824b0272 0x1c941b481a30a46) (w 0x51c38c872b0a42 0x16a064c28d11fe 0x130c053804506ba 0x1b0c0ff80230056)) (q (w 0xa14116825d09e6 0x18a43948b3b15ee 0x92c33a83c7078a 0x68c38f81470e32) (w 0xa3439585190a42 0x31c439440a78192 0x1cbc1e383c50c52 0x51c38c85510a8e))) (q (q (w 0x29c38881a30e3e 0x32626b88be814f 0xed41db83831221 0x58e2f98474828f) (w 0x1d520d0c81b0671 0x51c23f41a398b6 0x1d241708730851b 0x11fc21e8a988553)) (q (w 0xf7c4e18b40884b 0xe9c21884250eee 0xe9e59a847f130a 0xf7e3b281790d25) (w 0xe9e3bb83a71001 0x4b63e2812d0e89 0x202212cbf90ead 0x25840a644318d7e))))) (q (q (q (q (w 0x11764a986c08883 0x202236cb4f0fb5 0x9a412644758df2 0x122e13f8200890f) (w 0xfec3fa8aa3003d 0x16342c584170906 0x1f9c3c3841f115e 0x20241e283cb06fe)) (q (w 0x10441f283dc803f 0x8f44e243dd881e 0x2cca11ec921046a 0xcea1f2c7e90f12) (w 0x2cbc4e243fb9032 0x123e18c8b78891b 0x24ac40b85b50675 0x152c34881790262))) (q (q (w 0x12ae2ad84ce8933 0xedc1b784ad8c3a 0x1f0c02e80731726 0x1e245a088850446) (w 0x2d0423384990fd2 0x12e4490436f8a96 0x1fa43c4888510da 0x1f0c2568b408933)) (q (w 0x12b401d84aa895b 0x1fd2255c7c31682 0x93c426805d1226 0x1744b384ae849f) (w 0xedc1d8852d0992 0x10ec1c18427137a 0x88c5a084ab08f2 0x93e39587c3049e)))) (q (q (q (w 0x16042da88350262 0x1f0c43688030e56 0x4ec12243b19682 0xe2c055816d014a) (w 0x1ae464981ad0e06 0xd7402e807315a2 0xf6c0a983f68717 0x254420e840d07ae)) (q (w 0x146c07388091266 0x20ac0fb87f511d2 0x16d42dc8ab9113e 0x2be4600858105be) (w 0x152c06987e70f0e 0xb7c502415386f6 0x19ac0218aae86f7 0xe2c0a98a5d06f6))) (q (q (w 0x1f0c5fe83591006 0x34c5c981311682 0x14f42ae41538a96 0x1241b2847309b6) (w 0x1f0c0a9888508f2 0x152c5a087890fd2 0xd66098833a82a7 0x123435c84291005)) (q (w 0x205c61a8c0112f6 0x11cc2da831d087e 0xc645bc804906b2 0xc8423c84270f6a) (w 0x1fa43e18bfd110a 0x34c5c98b410f12 0x93c382870a86b3 0x180c5518529155e)))))))))) (q (q (q (q (w 0x1ae4541864304e6 0x1a4426a883511a6 0xa1c4d285e50e8e 0x104c1af80d30f8e) (w 0x109c3da83830712 0x2d043e189b71006 0x202421e8c0105d2 0xec40a9424f8876)) (q (w 0x313c3fa85290e56 0xe2420980d30f8e 0x10f4600843b1012 0x2d043e189b71006) (w 0x33c068842c82a7 0x39c166810d0566 0x1ae4382834f0e56 0x20ac2bd88d30a6e))) (q (q (w 0x16d42dc8817111e 0x1a440a9870b0672 0x1ed4174824f08ce 0xe0c21388091802) (w 0x2cfc209843b087a 0x1f1c5fe83010f86 0x11e2067c0d31682 0xf42068c4cf0ab6)) (q (w 0xec30e415386de 0x54c385822f01a2 0x11e413986910246 0x108c5bc81b514ba) (w 0x1f0c5fe88410eee 0x1fa44c280d30f8e 0x10c321878906ba 0x2b201dc8031682)))) (q (q (q (w 0x261446240ad92d2 0x1d45578b0b0076 0x200c11787890fd2 0x2ff45a087c3015a) (w 0x11cc1c981f88077 0x33c024835906ca 0x1e243f487c31682 0x48c1b788668093)) (q (w 0x1ae40d68aae815b 0x33c098847f015a 0xe2c4018c3316f2 0x1f0c5fe8b9307ca) (w 0x221434880d30f8e 0x3463f487891682 0xba4395851f1011 0x6d6069884f0b02))) (q (q (w 0x20240fcc41d189d 0x14a428f88ff0fea 0x12aa127c0d3058e 0x6d42da88350c9e) (w 0x10ac4e241b58262 0xec2143c499091a 0x200c12781b509be 0x92c06981ad050e)) (w 0x11e4442847f0f86 0x1e245a08b790092 0x1b58fd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,14362787926),(14,8377647825138995449960361045000223),(15,886440030457885987999069249625),(20,139104932995279),(29,1089994816627089522),(33,123708548259985),(34,842260552030011537),(36,8929237560896243900463),(37,918845935957803149),(42,121509860958363),(58,9335079445720152088721),(61,129206508986507),(64,1425454),(81,14362001441),(83,100067303481398),(86,329430720199487730532456810325473147199502),(88,708186330525489717430808944659),(90,869282149592932502),(91,238048629882912),(95,4316911943906366947368),(97,116560246309013),(100,9335137998013403193519),(102,9150620989088540336225),(103,8929237560902082773057),(104,73148314116927012184408111),(105,16241279009),(106,65289853400927223210492040),(109,12987070831177367224352),(110,170978420654112),(113,616567892599432052358900023449),(114,626472622171607640906309058729),(116,1026944423119003801),(122,5132029044302060292531397067882630),(125,968361341327909006),(127,7158160953350030549130),(131,19647110820264355939172366),(132,963870386017198219),(137,557138306314228841378277933192),(139,55616823422433217888854151),(140,9335174022963675021472),(144,85765866643483),(146,711654509138894875),(150,1080966172666748955),(152,1089933786348920879),(163,1026942225639661710),(166,1058448728715944075),(168,66799055198962212339302536),(169,329430720199487730532456810325473147174929),(177,122114716163302961300955206),(179,8265069192108703334433),(203,16980525213),(208,2398328948755641090070),(209,864778000343449633),(216,8412728714190879137937),(218,599230988729294201005288054809),(220,139103321989277),(221,1085473625417654417),(226,64684431147822691342467158),(231,1026919682631073959),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,14647165183078376472610),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(244,8855301946026721869968),(247,107214464712872),(252,299615645461887267888804659225),(253,10847144907794660253702),(254,1008911879848984609),(256,1040428282691272873),(257,6789226075724801294471),(258,55012028466727876987764790),(259,1035927981128999046),(260,1035927981531652230),(264,101716571013289),(270,886434588447054839993682411584),(274,10994736881380184383498),(281,8486466157489234174016),(282,76473450479738993033724076),(283,1053937981860438154),(284,1053944579064422538),(286,9335137998015013798062),(287,8633918497494601515146),(288,8670987639222433071242),(290,918831641232777354),(291,16174817453),(292,130302598029450),(295,73146764108488527055282201),(299,788223404620783751),(310,113812742332561),(312,5903674260600472551478),(323,42041744306580179814311379733310472306),(324,9298167937122211668057),(325,1085466478122246234),(326,8412728729037641613454),(331,594269253716565678909459382412),(335,11289920815357093109778),(336,8412557571359201657000),(337,13872964974300141256760),(340,9150449853946866901047),(341,16926990841650492131713038),(342,1089971177462849682),(346,62476231120297846563851675032787419202),(347,5030636797278768260128403947790401),(349,102816485294234),(350,1085491218274975904),(353,1139543212648267957),(354,134700644655253),(363,864793393640513569),(374,869296444452053046),(376,931005871429744064899861381174),(378,3793243927188003799253202512371734),(381,1116998273120780440),(382,614076596982460081380659560600),(383,11806208971939372072977),(415,56523997470041351245226038),(425,119311374639250),(427,14942313105852063088706),(437,103371643597287042329468950),(438,12027736546106405347334),(443,127007485845639),(444,1585386372356341792),(445,19647073926776208520060942),(454,819754099772031030),(455,124528251295934270784405529),(456,12175328519691929477130),(458,129206508961931),(459,113263389532298),(460,128656552321162),(464,2398324453952576544793),(467,68917073685218818488737937),(469,932341339932188702),(472,329431883355400923945988387144680643756057),(481,15053052125886106165314),(486,14942371661443848749073),(492,58035080944080237218766879),(494,846853145309220564801958363154),(495,9150449837458353037343),(496,58035339139943329654644769),(497,76473487400253688770855081),(498,626470808782878217314353397874),(503,968387730009694353),(505,8486322025257252274310),(506,113812943519879),(507,1819518576525467666),(509,2398292919958622126094),(510,12618090908207934758934),(511,8670987641421523443850),(512,9187505488733100589209),(513,927821796849270862),(514,7084261378266736893985),(528,123314123386405014953541657),(529,9335079445720152137881),(530,8265006119717513207839),(533,7084346957107501006992),(534,307044495029234019142147137554),(535,12618505269611430862870),(536,1058448728715903022),(537,11437373169657520111641),(538,512565815771121345115649622159),(540,13097638680886774136866),(544,73148682898672905106899083),(556,138553498763357),(557,123315045737123898500702274),(558,767579347911589341587751493663),(559,7140032177226189398194071995605024),(560,76473524289237686672859340),(562,9187505493130475733149),(564,9335079443521531822237),(565,139104060383445),(566,138554170409056),(569,5132063721132041249219137427275970),(570,8486322025807008301102),(573,139103321694241),(577,194621209395299),(579,11142342363015744405542),(580,1859799),(581,1085494515534741673),(582,139104396075177),(583,139104462790720),(584,963870381855465495),(586,1974501),(596,128106460790951),(603,292764214429433881),(605,626470506330030852427186978985),(606,16913317990),(607,9150512907648506642489),(608,8892195431967533416464),(609,1117020816129196200),(622,581901340111435754874072531138),(624,16980517037),(625,1080959577744744497),(626,1139543211440201929),(629,98967590600829),(631,16175112368),(635,12618099930801560543254),(640,1139543212648046767),(641,932347937874485393),(643,614092012926716688527108096178),(645,123709555220639),(646,13724936101522781667380),(648,47153715432770366409023521),(649,932333094467485841),(651,1859767),(665,11843201539279130247199),(672,279798327561762288056119066655),(683,8412557569709665534091),(687,117570471175457090184601610),(688,113810661818503),(689,14647012050793696149510),(690,113811198918791),(691,2312442300355490579888528234397714),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(695,3449143),(696,97020761645105967415173167),(697,3514655),(698,3547439),(699,3285257),(701,3449113),(702,3547417),(703,3416349),(707,9150593972441799458873),(708,3579078225696647274521),(712,788217906391629963),(714,626470506329548899088008151072),(717,2629935),(718,31131869222130632009891854),(719,3481903),(723,58034306050206611356115008),(724,2892087),(725,1035945575462789254),(728,3547447),(729,80273610948675),(735,3547457),(736,3318087),(737,2515308503280075497729613917339700),(738,932333094467453073),(739,15052993570294320398402),(740,711649014735487006),(741,1035908187906162790),(743,3383631),(745,3481935),(746,3514703),(749,927841588460920886),(750,3449175),(752,9335169527061703041229),(757,3514721),(758,13208413754460270772294),(760,1080944184179867760),(763,3383655),(764,3449191),(765,31435871654542306642878486),(768,58035339135439730027274273),(770,299615645646426766220542205984),(771,2064570),(773,136904298455193),(774,1116972981198831736),(776,10551929453568162258970),(777,1053922586415644778),(780,4316799350066922192914),(781,1013423729370775712),(782,16242229475),(786,122408203798455938494070850),(787,1080977172481187894),(792,6715331001493094449206),(793,8265069192107898028065),(797,810742502202146832),(806,864776900026572833),(812,106115020226720),(825,4612122915974116933661),(844,1026919683100868776),(845,1116992773347090489),(858,8634085138376321482785),(863,1058448728716075162),(864,11437373169657520209951),(865,819735405792378934),(866,16913031354),(868,864771402066083904),(869,7896026202252887867535),(870,282270278373146871828672757766),(871,842269899086766219),(875,80273610948698),(877,1008886590141939808),(878,86441553801710807428620317),(879,626472622171585122908642017474),(881,9150670556728431075526),(883,873792346357121158),(886,1135006073687965787),(888,157784281120800),(889,72846451628422881728651424),(891,544988887400325145),(892,8486322025807343861928),(894,106114214731921),(895,896312544523829383),(896,217903743965704388027491803161),(897,1013412731167154318),(898,113812742463647),(899,1697910392007360544),(903,1058470171071824010),(924,8265105217604838694970),(929,1917114),(945,26297162157915291007500302),(955,9335079445720152146073),(956,1053937981860438159),(958,1445722007819452472),(962,299615645461891771489036132384),(969,34154552728566677006180377),(972,927840490828922958),(974,128656685899854),(976,68915929865478614002499726),(993,1982698),(999,1008905284121591904),(1007,1035926881885814886),(1021,9150427321111833264248),(1024,2064618),(1029,14905527722240192970804),(1031,1080969473349263407),(1032,1117005965339533409),(1033,1117024664017289336),(1034,2941249),(1035,3383583),(1038,1364647868610920486),(1039,9150621011627119288416),(1040,3088695),(1041,113813010899089),(1042,1950094376537817120),(1043,2941215),(1045,3449209),(1046,72846488039968136470396960),(1047,1445722008624889912),(1049,8264979067335235330075),(1050,3383599),(1051,3088671),(1052,138550679658550),(1053,1085463728873414795),(1054,29319808829440772280672285),(1055,13892804747),(1056,9335079445720152416409),(1057,36573843430029008950460454),(1058,1080990364070625377),(1059,3481959),(1060,3547423),(1061,1058448728514674830),(1062,11142297321521979711530),(1063,11806425149669892284448),(1064,1080949679992873053),(1065,1292558934397468686),(1066,13892698183),(1067,932333094467477639),(1068,123160135016604),(1069,1008911880251637793),(1070,8965991420966902775942),(1071,932354531118497878),(1072,1013406134097330321),(1073,968374535870169230),(1074,299601136617913825975664427040),(1076,10551974489564368805902),(1077,1013416029701980302),(1078,139104396075240),(1079,1139543212648317130),(1081,2398292919958622093326),(1082,1053956123936522411),(1083,136904298463385),(1084,932341340871843994),(1085,963850593868234838),(1086,16912924726),(1087,106692167985821077882535953),(1088,707150362641645626),(1089,1134987379708313724),(1090,9335079445721964413122),(1091,1139534411521531994),(1092,716150961873731630),(1093,5866722219609308217422),(1094,11843165506083527901201),(1095,3383607),(1096,1445722008624758840),(1097,138555109081179),(1098,19647073926779507122053142),(1099,2810167),(1100,195611453197918226425913270294),(1101,1292580927314640918),(1102,26599578080272879938953242),(1103,3383639),(1104,3088727),(1105,10588822942266880737311),(1106,1292563332980850710),(1107,9150593984536427307062),(1109,932341891634380959),(1110,194068164771872),(1111,14315123807345938333762),(1112,720663362091032723),(1113,842261101920067731),(1114,7084265876919165763648),(1115,842260551895662682),(1117,842269348257251467),(1119,1062978718233223343),(1120,932341340804694166),(1121,2398292928205429145614),(1122,9335079445721628868802),(1124,2941271),(1125,102265051635847),(1126,36574175471422335722389542),(1127,13208413754460270542886),(1128,19647110820264355939139598),(1130,14508844000472858901004302),(1131,111230326070529735120338992),(1132,3481969),(1133,1049465169229701254),(1135,7084382987553988771984),(1136,79172421296218),(1137,1695939),(1138,1035877396009836583),(1139,1035927975893524519),(1143,113809588076679),(1144,2028448957264014187361744988487686),(1145,6862832853051513225232),(1146,6899798441129872670736),(1147,9150639008432972570679),(1148,16711041110),(1149,136355750281302),(1150,8053997654),(1151,7651115062),(1152,6309079233575879180302),(1153,36573843362457421347078166),(1154,123615100178952994481725446),(1156,1116998272919207993),(1157,869295894964723857),(1158,13872496542762075086873),(1159,13208332681418425950255),(1160,1026942225639629000),(1162,129207784136843),(1164,129207784038539),(1165,96718529974000387191210001),(1166,1044948375059955809),(1168,1139543212648317098),(1169,1134987379708313691),(1170,1058448728581857422),(1171,1139544862318485724),(1172,7084261359569871495198),(1173,10551947455322220896270),(1175,711654512695975969),(1177,279794095952431733781381193750),(1178,2398328961401299927062),(1179,11745468558),(1180,96218677321870),(1181,93469629595694),(1182,7158129430352400441490),(1183,238048629948448),(1185,963870386419859479),(1186,716156463526002742),(1187,864770300876283968),(1188,9150670557827942875336),(1189,8892393606853006991505),(1190,139103321710749),(1192,13872496542762007986201),(1194,581900130410798836606309752970),(1195,10551929453568162258958),(1196,1085481321395208337),(1197,131947435778065),(1198,9150598488137598763160),(1199,1094477526070542490),(1200,133053122240658),(1201,1013397337668722827),(1202,3579082729848245190688),(1205,13893156879),(1206,188570606698528),(1207,1013412731167121555),(1208,12986944727638752886809),(1209,873796744135131270),(1210,968361891486376071),(1211,16107651184),(1212,626466575550004471832234934428),(1214,123709823656081),(1215,16926990841650492131688462),(1216,4464634531777360625696),(1217,86441553801713007995387935),(1218,8412728726838417309849),(1219,8264961087019841667105),(1220,9335137998015013961932),(1222,128106058031264),(1223,26599578080273431238426646),(1224,26296202859679909463449626),(1225,16926990841650492131721238),(1226,4464580488581832179744),(1227,1139544312227045589),(1228,131956429406352),(1230,87971601694743),(1231,15101239456),(1232,7158124910807975280774),(1233,968361341193633882),(1235,76473561160204537420161218),(1236,968376734960574611),(1237,932333094467387531),(1238,279794095952418218034696757270),(1239,1094477525197996179),(1240,3514711),(1242,1062978719844114637),(1243,1139543212648243401),(1244,557137701925101506208675774598),(1245,3579082729848245190685),(1247,132504104542368),(1248,1058448727910498350),(1250,139104396075184),(1252,2454411750218014255928607238258705),(1253,3579082729848245256224),(1254,113643491673817066601381971),(1255,113812742463633),(1256,26296534905579585849786399),(1257,1103515515208163498),(1259,9335137998014946812064),(1260,2398292928205697630240),(1261,1445686270402904102),(1262,87421443252359),(1263,8486511180284925698087),(1265,716156463526002778),(1266,129207784546474),(1267,927847083938684992),(1268,1080987069697228864),(1269,927828394320977935),(1270,16913268832),(1271,138553499172977),(1272,13825450062),(1273,16913121358),(1274,16913399920),(1275,72543814246069859320078369),(1276,16913006656),(1277,255042247670909129261354000398),(1278,12617969311018801094687),(1279,15235178663),(1280,138553499009120),(1283,26296202859679909463449614),(1284,16912728094),(1285,1080977170870575134),(1286,7600923336362504347663),(1287,1089970077414260850),(1288,8412584591307564245127),(1289,837768498281513018),(1290,788217906391597191),(1291,788217906391621767),(1292,8412526042313250930856),(1293,8855094756801476567119),(1294,810742502202261534),(1295,864790096045736000),(1296,1080987068757311552),(1297,58034896418080613427060769),(1298,842260551761551502),(1299,1008919579114733632),(1300,7084391984856363483200),(1301,7600743148397011410975),(1302,8670996648620509708426),(1303,132506721837201),(1304,138548934877277),(1305,8264857502583775559738),(1306,1013397337601654926),(1307,131955220553818),(1308,1008908581582118970),(1309,1139543212648366256),(1310,968361891486474387),(1311,7084387477404552478753),(1313,788217356300238983),(1314,123151342755857),(1315,4178656753193337445729113929236614),(1316,138552290705505),(1317,1116971880478941263),(1318,1089950282312196193),(1319,1090003060883603553),(1320,7600878270131204579382),(1322,138553297805468),(1323,1135030814645682332),(1324,8892141388779454971934),(1325,7637740263871517638790),(1326,16241639454),(1327,15704768542),(1328,5801279225698446291890249360736270),(1329,9335174030106943537182),(1330,12483543070),(1331,9150548933144977547322),(1332,9150404799260976144438),(1333,1117015867252736089),(1334,1914087023150120998),(1335,8929233021562488823895),(1336,864777996384026657),(1337,8412728719690920362137),(1338,127004197142558),(1339,1053956125748215946),(1340,52896666536813259746492494),(1341,7121262966551994310710),(1343,7600878300365559554063),(1344,1134986279256858703),(1345,123709823377553),(1346,1135030265225281660),(1348,108202698242195238399959087),(1349,9298194954321929101383),(1350,579425459516324627911827079302),(1353,7084252339176946802713),(1354,1116971880479072335),(1355,871584749912597875665628561425),(1356,8412728726838350250144),(1357,9298276032309361516649),(1358,72846488553454368816849040),(1359,87421711687819),(1363,8412584591307564245134),(1364,1116991675178483832),(1365,711654513434615946),(1366,7600770212331275804806),(1368,124806650757288),(1369,9150548930945954291766),(1370,1085463728873414798),(1372,34154552733070276633559054),(1373,138554169868318),(1375,8486430102296889712670),(1376,1013416030842986649),(1377,4464580488031405129753),(1378,1022418831984132266),(1380,128654941454504),(1381,1026919682631098536),(1382,8486430115490425069607),(1383,31435871654537908059422734),(1385,963853886832238615),(1386,38219483530618670629929661365341126678),(1387,47153494062834282639663137),(1388,702645114417979425),(1389,12618036865013211848726),(1390,1008893188151312417),(1391,9150422813660022513722),(1392,9150620988537844391975),(1393,12322780866295170981919),(1394,100949106358957323512569887),(1395,11437373169657520111647),(1397,1441214007527989280),(1398,26296534901072137126412313),(1400,23878056036510077672480790),(1401,15033172027),(1402,8486213926217247629345),(1403,1085463728873529489),(1404,123708548309145),(1405,14362820694),(1406,792729753027199111),(1410,788217906391629969),(1411,932341891634380939),(1412,702640713217318928),(1413,1139539912234213546),(1414,1085496716705767594),(1415,8892366571509669814442),(1416,1053939631262097546),(1418,569514986697843049748151656590),(1419,96768768655375),(1424,8597218666330316988586),(1425,15237276345301798739990),(1426,122406174417886809864421391),(1427,702645114417717281),(1428,14508844018487257410486286),(1429,132506990272657),(1432,139104396075057),(1434,123709823328401),(1436,138555110015096),(1438,1441218405574565920),(1440,2064626),(1441,16913465464),(1442,37783396393906147640672288),(1443,80273610948733),(1444,16912613392),(1446,14206428078128464511811598),(1448,932341891634348167),(1449,14508844000472858901004305),(1450,188030850195478),(1451,129205167022126),(1452,96768164479022),(1453,7158129427602614665262),(1454,932341341543014539),(1455,1090003058870198351),(1456,108202661326189092844003375),(1457,11610996782),(1458,932341341542989959),(1459,12987052816778924843040),(1460,1116946039942357079),(1461,138554170064950),(1462,128655746375744),(1463,3210026233041166532633),(1464,16912678936),(1465,10551893420373096783894),(1468,16241918016),(1469,68915413320611903885770907),(1470,1917157),(1474,289712426013869455805281026054),(1475,15704752156),(1476,15705309280),(1477,1139543212647850129),(1478,8670811988390866796691),(1479,129206509101195),(1480,15705161806),(1481,16242032718),(1482,9150404794861318774800),(1483,96723215973965195295186976),(1484,968370137823649937),(1485,1008911880251736097),(1486,12483428368),(1487,16108044400),(1488,68915671611059932532818076),(1489,1916995),(1490,1134986275297042479),(1491,9664552976),(1492,15033909344),(1493,1139539910153076826),(1494,76171477234209772585320600),(1496,12483739702),(1497,36573585126071831024295968),(1498,12886425664),(1501,86871888846983),(1503,102264380407942),(1504,6863008500583537827867),(1505,1597499),(1506,1597626),(1508,16644522104),(1509,702640713217089569),(1510,1917111),(1511,113643491624268673533354039),(1512,15704965174),(1514,74960116241692341310070841),(1515,810742502202245148),(1516,1876093),(1518,7600716159789227188321),(1519,138553498271835),(1520,15705047104),(1521,7600743172038122463310),(1522,711654512695713825),(1523,1049464069583937707),(1524,139103456207016),(1525,1139543212111175857),(1527,16644915320),(1528,15705358438),(1529,1008893188419747873),(1530,138548129701985),(1531,76171182131329593450250374),(1533,12483493912),(1534,1982650),(1535,864778000075071521),(1536,16241590296),(1537,98967590600794),(1538,15436562534),(1539,15704719384),(1540,711654513232846881),(1541,8855473044873370263623),(1542,9150512885652569923662),(1543,102266662387880),(1544,128653062021144),(1546,927820694115704847),(1547,8855139800492855271457),(1550,8855279415932480438384),(1551,1581239),(1552,13825949774),(1553,1135009369000501275),(1554,131955221282913),(1555,7416311777693990502540),(1556,1035941171577012321),(1557,10469466140),(1559,9297870667660967288857),(1561,1982657),(1562,133052987965608),(1563,9298240007368083259562),(1564,8634040080387332194393),(1565,1117024658647875663),(1566,106114751733806),(1567,8670811988390934077609),(1568,8486466127797655748697),(1569,8264843959342521901081),(1570,139103321718941),(1571,9150666047630171045977),(1572,9150593984536695742522),(1573,869290946692645017),(1574,69520134529876093897367686),(1575,299615645461891771488432029721),(1577,842260551761551505),(1578,788217356233130129),(1579,8670987616130876784779),(1580,702645110793838625),(1581,711654509071835169),(1582,864778000343957537),(1583,463043377573595008880301309966),(1584,123709487841433),(1586,1008911880251195425),(1587,74962293182703810289180872),(1588,123709554925713),(1589,44131105699797614385815567),(1590,16926990787607296603275286),(1591,102264245985359),(1593,648567828726947869),(1594,864776896872398881),(1595,1441214007528063023),(1596,15705071707),(1597,9298023790048297885727),(1598,8486322008206566809616),(1599,58639802126322834567553158),(1600,601709588411321238805166506118),(1601,1085463728806281351),(1602,1022419930287661190),(1603,86441110935733452277014553),(1604,7158178969948368552070),(1605,1134986277444395039),(1606,8855473083357954695207),(1607,72544035498842526474166311),(1608,128658296324187),(1609,123709554942097),(1610,2292130182306663800595177550299156),(1611,8633941003392942563361),(1612,255039526444008785631066185753),(1613,4665484102188652763256395961466894),(1614,2454367173192523396179511424000022),(1616,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30041c2824f0761 0x190c5c98075076e 0x2b40a9805d00e6 0x4c406987c70246) (w 0x1fa43c488851006 0x12423c84670d22 0x6d406840ad9682 0x2b435c8af91802)) (q (w 0x12423c8467110a 0x2de45a087890fd2 0xf944a58286815b 0x12423c847f110a) (w 0x1f0c5bc80ad09ae 0x92c5a087890fd2 0x1265fe8b410632 0x30fc09184b70e55))) (q (q (w 0x6b413e8c0114ba 0x1f1c3c487e900ea 0x124385831916f2 0x283c19186910f86) (w 0x2ff45a0831d0642 0xc6401d81c2815b 0x2d0419180490e16 0x1ed201dc0ad17fa)) (q (w 0xcfc244829b16de 0x774516870f0d7e 0x224047809502c2 0xec0d489391802) (w 0x1fa418e8321141e 0x8bc06987c70f12 0x124385831916f2 0xee5fe8b410f86)))) (q (q (q (w 0x8bc12d820f1095 0x2b601d847c8093 0x2ff418c80cf16f1 0x1e245a080ad110a) (w 0xee01d847f0fd2 0xde42ac853f003d 0x179c267880308ee 0x205c30e8a3b0bf2)) (q (w 0x84410082150b06 0x1a445d084571256 0x2d0412c83230642 0x1f5c3e387e9098a) (w 0x2ff43e1822f0076 0x9f4527401f82aa 0xec3eb8a0f04fe 0x2ff45a0801f0642))) (q (q (w 0x7e01d87d7030e 0x7a056c2e1020d 0x7e5fe8b41063a 0xa6c067c2e110c9) (w 0x2ff418e8b4081a3 0x41c19087a0820f 0x2d0400f805d0092 0x2ff43e187890fd2)) (q (w 0x18742458b5e803f 0x22404a8b9307fe 0x8bc01d87d70092 0x30d20a9cbfd0f86) (w 0xc745a08bfd0642 0x7c35c8153036b 0x1f5a00fcb4117fa 0x54e00f803b056e))))) (q (q (q (q (w 0x147c39581f713b1 0x4c4069851b0fea 0x2932069c01f0102 0xec3eb80d302a6) (w 0x200a069c2230d72 0x8ac56580d3091a 0x1fa43e18b4117fa 0x123450740d3820e)) (q (w 0x1f0c5a08bfd0642 0x20409888ac8457 0x694537424f803e 0x16c47c8477052e) (w 0x65c348832108ae 0x1ec585808502a6 0xf141e98b930c86 0x1f5c3e387c31682))) (q (q (w 0x1ae400f83350076 0x8ac40180d317fa 0x1a440c9824f020e 0x1f5c5a08bfd0646) (w 0x2bc478405b8076 0x1a4037839f07da 0x24ac0ac81450286 0x16dc1bf88170afe)) (q (w 0x61c19d89650b6a 0x1e1c372812308ae 0x20409887c70fce 0xec3eb805b003e) (w 0x7c1918690803f 0x2d042478b4117fa 0xc7461a401f97fa 0x2ff45a0827f04f2)))) (q (q (q (w 0x16e19186848077 0x22dc58240af831e 0x1d43dd40d393ba 0x18dc0698a71020f) (w 0x1efc5a08335015e 0x2ff400f854b0ee6 0x2ff45a0848f02e6 0x80430e83fe815f)) (q (w 0x8bc13e808700f2 0x147446b40d38092 0x21cc2dd849111b2 0x22ac1398a5d0676) (w 0x24641ff87c509aa 0x18743e08a3b099e 0x96461f8201042a 0x2bc18c8b79045e))) (q (q (w 0x34c31b804900ba 0x2d0418e8321186a 0x7c2a58bfd0f86 0x156407188d68263) (w 0x2794071c4cf09aa 0x1dcc3df861d0f82 0x149c2484143845e 0x25452e88730a52)) (q (w 0x23640a1804900ba 0xc645bc833b0b76 0x98401d821b015e 0xc8461a82110262) (w 0x7c2a5822f063a 0x2be5fe8b410f86 0x2bc0a1c3c91725 0x18dc098803b0f8a)))))) (q (q (q (q (q (w 0xc741908c3501a6 0x2d043e1801f0a96 0x6d45fe403b97fa 0x9cc3e240af9682) (w 0x2de40698a3b0c6e 0x96418c80af042a 0x7c2a58b4104c2 0x4c65fe87c3045e)) (q (w 0x24643558095072d 0x18741d089e509a6 0x30fc10081f10e3a 0x8bc00f854b04b2) (w 0x124098803b1802 0x1c720a2cbfd0f86 0x56c1bd811b171a 0x2340498a5d0dae))) (q (q (w 0x4c41258b931112 0x18dc0ca804900ba 0x152c5fe87c301a6 0x205c01d8c01003e) (w 0x34c31b85b50792 0x9fc3e28bfd0f86 0xcec00f854b028a 0x152c0698637032a)) (q (w 0x30045fe87c3003e 0x123c05781310076 0x1f0201dcb4117fa 0x5fc15540d38a4e) (w 0x7dc06984908263 0x1c7455c897f01a7 0x29c444387ba828b 0x4c4600814502e6)))) (q (q (q (w 0xec0408b4114ba 0x1c746198b7900ba 0x5aa0a9c01f0a96 0x146c17d419782e6) (w 0x314c47087ba836b 0x7dc3e081b512de 0x1745fe81971572 0x2046198b790e3a)) (q (w 0x87c51d87c502a6 0xec06580af042e 0x7c2a587c31682 0xb6415c82ad018e) (w 0x28ec3e241538536 0x54e1698152836b 0x1f1426a857115d5 0x248426787c90f82))) (q (q (w 0x316c28b851f0a52 0x152c3e18b410646 0x2de401d8081003e 0x1f1210acbfd1866) (w 0x1f243d387c103f2 0x147c29585291242 0xc2410a422b8a2e 0x135c4ad421597fa)) (q (w 0x1dc028863709a2 0x1f0c5a086d71116 0x28b2028c01f0a96 0x85402880050122) (w 0x1f0c5fe82a50612 0x14600f854b0f7e 0x129c110421592c2 0x27c050861d13fe))))) (q (q (q (q (w 0x1f1204fca470e1e 0x2f3c1e984b110da 0x2dbc600896f0f76 0x149c28d87a70f92) (w 0x7dc2dc87c11056 0x18dc13388c30676 0x65c057809f010a 0x3406580c702d6)) (q (w 0x2d045fe8215000e 0xec04087730f86 0xa6c6198b7900ba 0x152c028871d02a6) (w 0xb24461409f803e 0x1c74134814510e6 0x2845c587c48143 0x25c19180af18b6))) (q (q (w 0x2d045fe8007001a 0x20400f854b0f86 0x30cc5bc805d0076 0x27c52e80510536) (w 0x4c2028c05112c2 0x12343e2409785be 0x2ff41848050813f 0x2ff419181a280a3)) (q (w 0x7c2a580a19682 0x46c62f41319866 0x2bac2da881702b6 0x2ff41348131028b) (w 0x2de402e803b0102 0x4c652e80511866 0x2d043e1848d015d 0x4c410ac7c502a7)))) (q (q (q (w 0x512098c01f0a96 0x99c62f414584d2 0x4e462981970c6e 0x29145c9424f8102) (w 0x1b5c03e86370122 0x1f0c0a689e3049e 0x2de4028805d0076 0x152c5fe81311866)) (q (w 0x45c057425b803e 0x11ca08bcbfd0266 0xbdc143c437087a 0x45c15f80af0226) (w 0x2d0462f816104b6 0x99c01087730f7e 0x93c36b807d0c6e 0x1440a6805d13c6))) (q (q (w 0x152c0988bfd0f86 0x2de401d8081003e 0x4cc34241179866 0x18dc08b8197031e) (w 0x278c12786d700fa 0x17401d801f0a96 0x1440a68c3316f2 0x45e5fe87c30262)) (q (w 0x50a0cbc18b00b5 0x317c45b88f50122 0x65c0a987c504d2 0x14409881171802) (w 0x2ff402e8c3316f2 0x20400f854b1682 0xf2404f40518076 0x1c7428f88d6822f))))))) (q (q (q (q (q (q (w 0x1f0426781f709aa 0x4c624683770c3a 0x236408b81439726 0x99c461833b0b76) (w 0x2bc01d80810f86 0x30040cb88b7061a 0x7c2a5831916f2 0x1f0a08bcbfd1682)) (q (w 0x2bc01d80810286 0x16ec46c830d116e 0x152c60081970676 0x2ff418c8b79003e) (w 0xea412241439682 0x6b405580a508fa 0x12343e283c50f76 0x2043e188c30286))) (q (q (w 0x65c19180510076 0x2d0418c8b791802 0x2bc08b86370066 0x2ff400f854b116e) (w 0x1f141f18920822f 0x2d020a1c26104d2 0x9120a9c7c3091a 0x149c05580a512ba)) (q (w 0xcc3dd81ad0232 0xddc5c98c15078a 0x7c2a587730f7e 0xc8c028803b0102) (w 0x22dc0578bfd1682 0x50c0a987c5022e 0x2de43e1803b0102 0x2bc1868b410632)))) (q (q (q (w 0xce00f854b17fa 0x1e9a08bc4cf0f85 0x147c1ba871d15da 0x134c1cb83b70262) (w 0x45c26a84db11ae 0x54c019861d0f82 0x65c19d85bb11b2 0x50c45b80511802)) (q (w 0x2ff418c8b79061a 0x152c01d8081015e 0xce5a087c3003e 0x277431b83d3013d) (w 0xcc4f18a350f76 0x152c02887c3116e 0x2bc5a08bfd003e 0x27e4f181708067))) (q (q (w 0x254408bc51b0f91 0xb7c0fb84f90f82 0x3fc3d3871d16de 0x152c3b981711346) (w 0x16e4415822313b2 0x65c10a82690676 0xcc188809f1802 0x7c2a587c3029a)) (q (w 0x2de4028803b0102 0xce5a08bfd0632 0xdac20e851f0f91 0x1443e183951726) (w 0x3fe00f854b0f4e 0xba420e84f712a1 0x1e9c07f851b0f92 0x258408188630dae))))) (q (q (q (q (w 0x1440b880d9018e 0x20ac2da889f0616 0x30040cb833b0b72 0x2bc01983090286) (w 0x7c2a5803b0102 0x2ff418c8b790f86 0x3e422040c79682 0x31c04f8a2502e2)) (q (w 0x152c3e180330616 0xce5fe8051003e 0x27e17782eb1805 0x17ea063c3b71725) (w 0x5240a840f98966 0x1734023839081ff 0x7457183bd0a82 0x2dcc06988c2803b))) (q (q (w 0x297401d808100e6 0xcec2da88170e3a 0x2ff45a0832318b6 0x984019801f0a96) (w 0x1242023cc3316f2 0x135416888d70a3a 0x88c49084cf09f6 0x7dc426861d094a)) (q (w 0x297401d80810936 0x17dc44788350e3a 0xcec2dd88d90b6a 0x2ff45a0832318b6) (w 0x984019801f0a96 0x34e3e18c3316f2 0x1b04081c2e1022d 0x217c077841109fa)))) (q (q (q (w 0x29741b380d30f82 0x16d444f888f0e3a 0x2d041918c5b0676 0xcc00f854b17fa) (w 0x2e4c6198b7904c2 0x46c22e40d3808e 0x1f24265861105c2 0x149c28d83b90f4e)) (q (w 0x24840714117895e 0xe841118c011616 0x18743e081f7109a 0x11c5c980d3022e) (w 0x205c41a888f11b2 0x83c19d85b50b76 0x2bc62d82170436 0x2d045fe82610646))) (q (q (w 0x2043b987bf0f86 0xcc52e80510076 0x152c38e8c3316f2 0x2d4c31b4047803e) (w 0x88428e80370922 0xb7c16740d385ee 0x29c4083863681c7 0x41e3b987bf0306)) (q (w 0x45e25884b30369 0x4c602883c5018d 0x3002063c051018d 0xf241bd863700ea) (w 0x1efc5a080c700e6 0x9a40198a5d0ee6 0xec0408c3316f2 0x152c09887bb0e3a)))))) (q (q (q (q (q (w 0xcc05040c7803e 0x28600f854b1866 0x1f0c5a08bab018e 0x31e023801f0a96) (w 0x11c3e189c51681 0x145417b853e8263 0x12c43e4840106ca 0x2e4c25188cf1616)) (q (w 0x16d403982230bee 0x316c57588c313b2 0x2d045fe8323015e 0xd9c3b987bf0f86) (w 0x1e4c6008269018e 0x297401d808103ee 0x2de409887c50066 0x7c2a5871d1866))) (q (q (w 0x50e00f854b0f82 0x20920a4c3211805 0xb8446785ff020e 0x9a406383671682) (w 0x2040fb87931802 0x1f140198a5d0076 0x1c746198b790262 0x1f22083c01f0a96)) (q (w 0x152c3e081070a3a 0x34c0a44151803e 0xe141b8831d0412 0x31c0238b4117fa) (w 0x41c3e487931802 0x5442488af11726 0x9a438e87c103ee 0x7c2a581310f8a)))) (q (q (q (w 0xec0408c3316f2 0x18da069c03314ba 0x34c0b981830156 0x7c2a58143070e) (w 0x2de40198a5d00a2 0x11e06380471866 0xcf42da85cf0039 0xff4360401d84d2)) (q (w 0x2e4c1b9885f0922 0x16d4447889f003a 0x1dc43e184c5067a 0x1c740198a5d0daa) (w 0x1f1413480c706ce 0x2de400f854b0262 0x126c01d80811866 0x1d431b401d808e))) (q (q (w 0x284081801c818f 0x152c38e8c3316f2 0x147c00ec047003e 0x28628b801c808f) (w 0x2a72069c5290039 0x40e26b847f037a 0x7405783090405 0x1eec06680fd17fa)) (q (w 0x11c190809f0f92 0x248400f854b003a 0x1f0c5fe8b410142 0x261408140af81a6) (w 0x2ff405080af0bc2 0x1dcc3df87c31682 0x11c619801f0a96 0x11c14388c48143))))) (q (q (q (q (w 0x7c2a587bf0ee6 0x452057cb410f86 0x30c150803d05aa 0x60c0318467028a) (w 0xd7c03a863708f2 0x1dcc3df8287015e 0xc8404f803314ba 0x2ff43e18b41008e)) (q (w 0x152c05087c5003a 0x2046198b79003e 0x2734205403d8076 0x2baa04fc5e30c2e) (w 0xedc1b3809f0b7e 0x2e4c29587a7082e 0x29c429487c1078a 0xcc028803d0f76))) (q (q (w 0x1f1400e80470f92 0x2de400f854b0142 0xf601d80811866 0x1f243e081f90f4d) (w 0x152c28f85290a56 0x7401d8081003e 0x297401e8c0102fe 0x11e6198b790066)) (q (w 0x107429c8261022d 0x1f243e08b2905d2 0x8ac28f85290446 0x2d040ae85831056) (w 0x20400f854b0f86 0x30040bf801d0076 0x2de40198a5d007a 0xc7414540519866)))) (q (q (q (w 0x2ff4031863709e2 0xcc52e803b0102 0x152c02387c509ae 0xee5a087c3003e) (w 0x14200ec52b0039 0xec00e87a701c2 0x7c2a5803d1802 0x255a00ec03314ba)) (q (w 0x1a6200fc0ef1136 0x604380403384f2 0x5fc212403b86d2 0xf65ff86610d5a) (w 0x133a023c3a50095 0x238c3b5404b845e 0x704140834280a3 0x286073840e813f))) (q (q (w 0x3140b740af8832 0x13ca061c09510f2 0xfd426e40d38952 0x3f60d585c481c3) (w 0x11fc23e84e51109 0x1e743d24103892a 0x45e51586a6820f 0x213a098c82f109d)) (q (w 0x30e4206414393b6 0x68c0d041458f62 0x233a0a4c6ab0eaa 0x5dc316415186d2) (w 0x54e5f2867b0d42 0x1d0c1918c9718e9 0x199c03a863e832f 0x7061918742836b)))))))) (q (q (q (q (q (q (q (w 0x1a340c5818f0369 0x1f843c0875f0382 0x301a0dac1971712 0x1a140c5818f018e) (w 0xc8c3aa87bf0ee6 0x65c5c481b50a9e 0x20043a183190e86 0x7061b08460836b)) (q (w 0x269a0fcc19d1161 0x6f41d3420386c6 0x71607d81c4837b 0x319a104c4951291) (w 0x79c25d421586ba 0x3961b180e4842f 0x16220f7c1ef0f41 0x2c070421b8302))) (q (q (w 0x88604283b481c3 0x80a066c52f0199 0xd8c10a420386b6 0x3961ad80e4842b) (w 0xfea115c0890aad 0x14da122c06304ce 0x141a05fc40d017e 0xf544a8824f8a12)) (q (w 0x101c3e181450cce 0x6c5c241458ffe 0x10457386c10a6e 0xa1e0498afc84b7) (w 0x8fe1888057047d 0x10b214bc0f71485 0xb3415983f10166 0x39c172890d021a)))) (q (q (q (w 0x178c2d8857d083a 0x1fc2086c89f0c1e 0x1f02150c7c30a42 0xa842a782a58a42) (w 0xd9c3828b9106d2 0x2fbc20e810d081e 0x15540da84f50a32 0x39c3e183011002)) (q (w 0x184a150cbcd17a2 0xa8460342ab8a9e 0x20ac28c81448543 0xce42da85b9113e) (w 0x1f0c18c8be105be 0x2f440738801036a 0x153c3c08c07179a 0xb3c0fb82a4828b))) (q (q (w 0xb7c19c85b5111e 0x1f0c0a2831917c2 0xa840408801036a 0x301c5e68bd101ce) (w 0x2f3c258891c828b 0xb8419c85b91056 0x6a45f082551712 0x5ac05a81711182)) (q (w 0x2fbc5e68bd1036a 0x51462a87c30a32 0x4e415588b684ab 0x95618682548543) (w 0x3cc4f180f70555 0x9560a2822d04aa 0xc7404789391591 0xc4409d82a10642))))) (q (q (q (q (w 0x13cc5cf42a59002 0x20ac5e783c50962 0xab617083390b72 0x2e2212ac2550549) (w 0x344dc8b91055a 0x1de443a8be1000a 0xc841868319046e 0x6d43e1851917de)) (q (w 0x2f345e884071002 0x7dc648423784aa 0x317c4ec83b5182a 0xc640d28be10a42) (w 0x14c027805702da 0x6d43e182611622 0x2045e68bd11002 0x14e111814504aa))) (q (q (w 0x8da02bc31d1001 0xe8c1cc405380a6 0x142422783b50aba 0xab44c084771722) (w 0xb8451a8b89082e 0xd4c1278980846f 0x2e24089824f8826 0x2440108b91055a)) (q (w 0x16f42f5823702c2 0x14645f78b9705c2 0x2f4420381b50f86 0x4e402b8081179a) (w 0x2c400831917c2 0x4ec15089dd01ee 0x51412a80530622 0x6d412787c28123)))) (q (q (q (w 0xfe4283411397de 0x44c08a80d7058a 0x237c14a82e1006a 0x277428c809117de) (w 0x2f84190800b01ee 0xc6409d81390542 0x95402b80530622 0x1f0c191814517a2)) (q (w 0x1d0c2038801179a 0x14e2598ac2806b 0xc643a1409183ee 0x31e43b940d79002) (w 0xc8418e8ab08227 0x2fbc28c87c2828b 0x8de494869c82c3 0x7ea127c0ef15b5))) (q (q (w 0x2b9c208859306d2 0x223c44f856903ae 0x16d40e580bb0d9a 0x1040388339126a) (w 0xc045b989570c22 0x12741b640bb81de 0x75e41b86108397 0x1b740fdc2e10de1)) (q (w 0x954191868c84ab 0x2f443a18801036a 0x58406b8be1179a 0x9562a7803514be) (w 0xb840a080ef0291 0x205c65080c6854b 0x197c5c483390b6a 0x186405f8951082e)))))) (q (q (q (q (q (w 0x178c3b987bf01de 0xc04170893f0c2e 0x31e07782e1126a 0x18dc04082f512f1) (w 0x6d4105826f04ca 0x2f8417087431002 0x297c077816101ae 0x1efc5e68bd1006a)) (q (w 0x1c44ab420b84aa 0x24d42da86cd102e 0x47c07781d90672 0x2ec20483dc823f) (w 0x205c44785d904b6 0xcf403885b5120a 0x185c2f180ef11a2 0x47418082e1127e))) (q (q (w 0x1c410580c680e3 0x504152811d023e 0x20040da87c309ea 0x2f4417087430602) (w 0x58406b8be1179a 0x1dc436a803514be 0x1d0c400805b04aa 0x16c400407184aa)) (q (w 0xeca02dc2550e86 0x17641ee8367047e 0x3bc125806f120a 0x178c0388b910daa) (w 0xb8412a8771127e 0x2f845e68bd102c2 0x13d40da874301ae 0x16c08e811b0f86)))) (q (q (q (w 0x2ee02e803514be 0xe6c0e08a7706c9 0x24142e38b8904fe 0x105420b841b04ba) (w 0x2b9c12d81f10036 0x8b419c85b5111e 0xc7418889371806 0x200402e80bb0102)) (q (w 0x1dcc3de86d50f7e 0x24fc30b80711722 0xb8412a877100b6 0x2f845e68bd102c2) (w 0xc0401a8a5f01ae 0x1f0c27a81b50e86 0x7ec4ab401b8236 0x2f345e881610036))) (q (q (w 0xd452f80d717c2 0x16c0a08149036a 0xb8452f80ef04aa 0x35c0b08bd117c2) (w 0x2c5a00dcbcd006a 0x2e9c31f403584c2 0x6c291801880b7 0x72038c7c3179a)) (q (w 0x28fc39e40bb8a4a 0x30246218660818f 0xffc48c8048823b 0x13c45f384ec823f) (w 0x1c720a0c9e509b2 0x1be20a4c65f01be 0x3404c41618452 0x8dc35d41b5800e))))) (q (q (q (q (w 0x7ee15487108383 0x1ca43b082e11009 0x5060a089888417 0x196c3d18c0d189d) (w 0x1e7a114c79b0f3e 0x239a116c6b700e6 0x8fe25e81f71072 0x72019c27f0065)) (q (w 0x36449a42558a46 0x7dc64888e684b7 0x65e0cb880084df 0xeda152c43504bd) (w 0x2f42154c09306ea 0x7403882a704de 0xc945f9426f8e86 0x88454c847e854f))) (q (q (w 0x249c3b3422194ae 0x29e2156c44f08aa 0xade4258139005e 0x1aca15ccc0b0f3d) (w 0x18e2162c72501de 0x19343438757031e 0xb4e1e98b9c8593 0x2fec0cc8af3018d)) (q (w 0x146400e42d5976a 0x27f452882c485d7 0x102c55f840d0816 0xbbe1758bc8858b) (w 0x287217ac45b08ed 0x244217bc27704fa 0x208c23f8b350086 0xbc655982f08087)))) (q (q (q (w 0x1cec09181250cf1 0xa6c03841218242 0xbee27a801c824b 0x85a186c41d071d) (w 0x1c7210bc4d7132e 0x112400f433f9782 0x124040434f875e 0x1044225815e86a7)) (q (w 0x175c2e888490bba 0x1aec20e864a86b3 0x45e08b875086b7 0x19b432280750fb1) (w 0x1e340c5818f0326 0xd44269435d8fd6 0xd86117835f86aa 0x192433081930ca9))) (q (q (w 0xd960c5868686c7 0x25412f856107e5 0x285c07986e686d7 0xdb662a8b0515ee) (w 0xdbe4e2848d0529 0x1afa1b8c44d0ec5 0x26d44c4437390ba 0x3dc0b4437589ae)) (q (w 0x9447740f780fa 0xde6290801c86ef 0xdee336817f0d75 0x213a1bfc9390101) (w 0xe0e174841d0efa 0x236002808d1899 0x1d6c35881790d11 0x7a60f281e8870f))))))) (q (q (q (q (q (q (w 0x8c10980cd040d 0xe2661b84ce819b 0x2a9a1c5c3291425 0x28621c7c9250626) (w 0xd0c32c8315043e 0x2b0c3ec421f89de 0xe221c8c71f0cc2 0x105c2074389845e)) (q (w 0x90c1b7439586d2 0x94425436f938a 0xb94167402b8056 0x97406983b68733) (w 0x28620e80a081a7 0x90c0f283130531 0x160c2ee842e84bb 0xe6e0df8a728533))) (q (q (w 0x110a1cfcc110cdd 0xe8e26b89b708d6 0xe962288453115d 0xd8c16a832316e1) (w 0xe421d3c33506c7 0x277c3e887d50966 0x2c2423b43918fb2 0x83412843a987a6)) (q (w 0x160c2b781f315ce 0x250a106c5850b3e 0x48c63643b184aa 0xef61478ac08767) (w 0x242a1e8c29309e1 0x95456943d58526 0xf6e27f801c87af 0x13ca1eec9d30ab9)))) (q (q (q (w 0x6fc43b421f843e 0xf965ec87ee87c7 0x19b43ec80430c89 0x5cc0ba817b02ee) (w 0x28ea021c6930fd6 0x9cc12c880511b6 0x23f4077887304c2 0x17404387650c8a)) (q (w 0x203439683f30632 0x1c42a2854b0176 0x10c06587c9000e 0x126c09a81390d76) (w 0x10c1bc87f68087 0x20fc2b2860c8087 0xfb64d7801c8197 0x24c30680438086))) (q (q (w 0x77a1f8c93916ba 0x90c49b8b070126 0xfc43c682bb1552 0x10c06543f18086) (w 0x9f461d404387e2 0x30ea065c2010916 0x97c12c80790066 0xaec18880430f46)) (q (w 0x229465040798fd6 0x97c07788fa84bf 0xc4414d87a30306 0x1fac15d822b0d76) (w 0x1b3c32281f10e5a 0x257c0028207041e 0x23f21f8c04300f2 0x1a4c0bb825f01de))))) (q (q (q (q (w 0x19141f88765062e 0x7c4103820f0d9e 0x1fac11586bb00f2 0xaec27a80430f46) (w 0xc4414d895f0e5a 0xc8459c4079800a 0x7fc0138aa9124a 0x2a52013c2bb04b2)) (q (w 0x90c4028aa904ae 0x1e8c3f580270066 0x217415d83110086 0x743c6831100f2) (w 0xaec1908aa8804f 0x174c1b4834e80f3 0x56c29185850f6e 0x1fdc30e87c90e5a))) (q (q (w 0x1241008c3f00ba 0x1e8c5a1814504fa 0xf7c08d822f0086 0x12340a242018d76) (w 0x1f2418c8892841f 0x1e45a142018402 0x32c0134079845e 0x8bc02187a300f2)) (q (w 0x1d940c183fa80f3 0x98412e8a110197 0x1aec04c81b5127a 0x10c3c687eb00ba) (w 0x8bc03c804d0236 0x23c3fd422b8c8a 0x80610083fe84af 0x8ac03f860d026a)))) (q (q (q (w 0x95c1178043009a 0x31fc100422b80f2 0x1343c6807f050a 0x1e412b822f0086) (w 0xa0c06542018456 0x19140da893d04c2 0x1e3402e822b0402 0x1aec117811b0086)) (q (w 0x1e65f7807904ae 0x1c038885d0f85 0x2db43b340cb801a 0x31ec2a281a28403) (w 0xe1c3a781a380ea 0x8ae5cd815318ba 0x8ac0bc867f0345 0x2e6c0a98c5d070e))) (q (q (w 0x1a9403a8a0882f3 0x2e6c0a98c5d070e 0xf6417b415382f2 0x187a0bcc27704fa) (w 0x192a0d1c62302fe 0x68e0d181950306 0x6210fc283043d 0x8743b0422b8a4a)) (q (w 0x95e6358402843b 0x97635280730ed5 0x7212fc4850039 0x141400e427790ba) (w 0xd3e4cb801c85ef 0x721c3cc810039 0xdcc00e4217842e 0xf661ee801c86e7)))))) (q (q (q (q (q (w 0x18b200ec22b0039 0xb84177422b972a 0x4bc16443dd9762 0x5bc0b58085025f) (w 0x8c41f943df82e6 0x1eea002c0050112 0x22940af423196d2 0xf5e0df83d687e3)) (q (w 0x51a102c9450409 0x1d4314414782ca 0x19dc1918bb082cb 0x2ec21fcc18d07eb) (w 0x19dc0c587130632 0xfe438f846707f7 0xc9c53d43f98ca2 0xbb619582ed1216))) (q (q (w 0x64438f84630735 0x1c5c39182ed0c52 0x59438f432b87f2 0x1c8c0c9818f02cb) (w 0x5dc0b241938e2e 0x59638b872302f6 0x1c4c0b2832b0d39 0x1c4a195c3f90326)) (q (w 0x1c7c0cd83fd865a 0x1006195867708ce 0x3de07b807d01fd 0x5a405280591289) (w 0x16403b827080b3 0x11a401c80f70c62 0xff201cc7230e2e 0x18a401c80f7930e)))) (q (q (q (w 0xcac33b84670802 0x3da01cc17307f2 0x3de38b872300ea 0x166052814f00b1) (w 0x16403b807d0409 0xcc4197838c80b3 0x5cc07b8059006e 0x1c4c176869c806f)) (q (w 0xdc33b819302ca 0x16623e871e806f 0x1f601b83fb0ca1 0x1c4c0cc8a830e3d) (w 0xdc3288039065a 0x60402c407d80fa 0xdc328807d0d3a 0x16201bc03902e6))) (q (q (w 0x5cc19687130336 0x1f601b86290072 0x1f433b819100b1 0x5cc01c80370c52) (w 0xafc17c403790fa 0x2ec419188388073 0xd7434940598e3a 0x66c5ce407d8eca)) (q (w 0x301a052cbb51752 0x20f434f40f78316 0x19e439d873d0e72 0x1be207fc2c70032) (w 0x8d20a7c1e3044e 0x216a0b2ca3b17d6 0x61400b4191854e 0x6641b241938db6))))) (q (q (q (q (w 0x8145498756840b 0x3024356420586c6 0x9c62d388b4846b 0x9c43648077128d) (w 0x288c36d4271916a 0x2d9a044c089011e 0x66c36442a78b52 0x213200bc0170db6)) (q (w 0x2f541348c770b36 0xc640258a1f0102 0x12542a987e50e7e 0xbac24984cf0446) (w 0x1f7c1f287bf092e 0x7b40f381eb06f2 0x12e5be80bb0e46 0x79e0fb83691199))) (q (q (w 0x14e20f5c0d910c1 0xbb620681ed9142 0x203217cc4e30675 0x64c2e442898512) (w 0x22e04589aa8327 0x2212195c04b0eed 0x12c4c2435d8096 0x4e025801286cb)) (q (w 0x22007c04b001d 0x12c08c40098096 0xf9602586988233 0x28621fcc04b1081) (w 0x12c23243fb8096 0x6c602581b087fb 0x2dea200c04b1741 0x12c56544038096)))) (q (q (q (w 0x102602586de880f 0x3a20f7c04b03dd 0x12c0de40e98096 0x108e0258422837b) (w 0x1d2212c04b0de5 0x12c0e740758096 0x38602580e0839f 0xca110c04b0441)) (q (w 0x12c0a040338096 0xa36025828c8283 0xe6a1c7c04b071d 0x12c0a3439b8096) (w 0x51e07383988097 0xe663b680ef16a9 0x1dc2213c5530ee1 0xcf2214c78f0a8a))) (q (q (w 0x1cca216c2e11662 0xddc2d94427884e 0x5cc217c0c302de 0x2542174435812a) (w 0xa0c19e874c885f 0x14e425884f304c2 0x178c44f85bf0c1e 0xd2c1a384170816)) (q (w 0x28444f830c886f 0x6a40d786570e9a 0x10d421784370eea 0xd1c00282eb0f16) (w 0x1dc2217c379058e 0x17442587331306 0x7e1a58347003e 0xaf221ac84b084d))))))))) (q (q (q (q (q (q (q (q (w 0x6143a687750506 0x10d4043862f0306 0x2b9c0f8801f02e6 0x2d542f188490b62) (w 0xd1421786a301de 0x28bc317401f8eda 0xebc24f80650962 0x2d542ef85d3108e)) (q (w 0xd341a4834701de 0x1961bc877b0eda 0x21b439985470f1d 0x7c402e84b11096) (w 0xb3c1d7842f893e 0x177c2d885d3108e 0xd241a38b550bc6 0x10d61bc877b069a))) (q (q (w 0x211c1d7842f0949 0xd241a385df0ba6 0xbac3c5442f869a 0x28d43ba8417086f) (w 0x12c443684288877 0xebc2e885f9093e 0xd341a4843b00ba 0xd1c1a5842f0816)) (q (w 0x10d406c80e70cae 0x7c3b480650d46 0x9541bc877b0eda 0x196598824c803f) (w 0x1ccc2a383030f1e 0x9341078920849b 0x17fc2ba85b10596 0x12943b885450f1e)))) (q (q (q (w 0x1bd41a3834d03ee 0x83e1bc877b003e 0x1e3c107822300c9 0x17fc2ba87710a8a) (w 0x7c37a81f7094a 0xde43bd834d068e 0x21345988428803f 0x7dc25285ff0aea)) (q (w 0xde43bd834d068e 0xde41638b0e80cb 0xb8421b420f845e 0x83e10782830e9a) (w 0x19600f80650dea 0xb943a681bb0cad 0x2d520ddc2d905c2 0x3ee07d81a5133a))) (q (q (w 0x195c16f83d50e99 0x19c351862f01f6 0xd241d78ae300ba 0x17f44d885d505b2) (w 0xd3437a81f7094a 0x19e1bc877b068e 0x69c45988570b65 0xb84172874d0cae)) (q (w 0x1da45c782eb0f16 0x19f4495877081f7 0xe6c18b806317e6 0x6ec3a686570c5e) (w 0xbac3c582e105ca 0x1a8c2ff8849068a 0x88c3b48b0d01f6 0x7dc252806700ca))))) (q (q (q (q (w 0x1dec37a8347069a 0x7c107801f06f2 0x1e2a00fcba3084e 0xde4175877b0bda) (w 0x31da032c34d068e 0x17b42ff80678b7e 0x7c3c1834d068e 0xde43bd40fb85c2)) (q (w 0x1d34175878b01f6 0xc6421440fb8dea 0x212a07dc42701f6 0x153c3bf822f162a) (w 0xb1c3b885530e66 0x1920ddc0fb012a 0x1a8c1cc85df108e 0x7c3c182550376))) (q (q (w 0x2d540f586a280cb 0xf2431780fb0732 0x1e0c4d883c50eea 0x9540328769003e) (w 0x16cc09c8372803f 0xe643518005011e 0x1741d785d10bba 0xb1c1a283491096)) (q (w 0x109c032876901f6 0x17f425281f104aa 0x1dec1a3834d003e 0x1c5200fc3791746) (w 0x57200fc01f0176 0x16fc424833d006a 0x1ac095815a806b 0xc04491888080cb)))) (q (q (q (w 0x220a035c137026a 0x81a07dc1050202 0x406040884b0092 0x12449b82bb03dd) (w 0x78c0b04049845e 0x4de4ab871c8257 0x1954316817d0d41 0x9f404041618346)) (q (w 0x2d241e489f48347 0x8fc219872e8377 0x620f1c54516e2 0x11442e141eb882e) (w 0xdc2103c01f08a6 0x1cc1ac83af0892 0x98419b8766841f 0x8bc4038259084a))) (q (q (w 0x14e40f880811536 0x16c4307814703c6 0x2842f1889f0b7e 0x9543dc8a8b083a) (w 0xb1c3e586071002 0x5cc40682e50216 0x2d2411082eb03c7 0x5cc18b86950312)) (q (w 0x78a0c4c3790c0e 0x1a545a483fd0a06 0x6243b3818b032a 0x181c0b9879106f2) (w 0x78e18b87668313 0x1f6c0c681990d2a 0x78a0c4c6070312 0x62435e8c2f02fe)))))) (q (q (q (q (q (w 0xdd416141898c0e 0x46c02441418282 0x6364ab861100ba 0xbe20f1c1a91331) (w 0x208429b4221834a 0x21441758a96845f 0x5cc0ce87d50c82 0x25dc459896f18a6)) (q (w 0x78c0b5424d8f66 0x78e07988c118aa 0x25dc629809b1449 0xbe2006c00d000e) (w 0x25dc079896f07be 0x9f62df8761010a 0x9f40b481730441 0x2d43b081e3001a))) (q (q (w 0x9342f785bf01e6 0x30744bb400d84aa 0x36003800d016b 0x5a64288c1708ed) (w 0x11f20f1c1f7028d 0xc644bb4221851a 0xacc103424d93ea 0x179c29b847701b6)) (q (w 0x160c40b837d1056 0x61c308889d1322 0x1ca43f187610416 0xe04103427d900a) (w 0x14e423b80db0566 0x205c41585e70a6e 0x36e0ac89930b06 0x158a103c01f0c49)))) (q (q (q (w 0x7c00142c3803e 0xb2e00f856a8007 0x22ba16cc01f06ad 0x7c15a42f9803e) (w 0xd1600f8b24856b 0x1b321a3c01f0abd 0x7c1e64349803e 0xd3600f84208697)) (q (w 0xbd21abc01f0785 0x7c1d242f5803e 0x4760aa811c803f 0x8d2090c1550241) (w 0xf84300411d823a 0xd660aa83b0846b 0xea15bc2b70091 0x312c31d403b8832))) (q (q (w 0x44a1b8c3250652 0x90411c436186c2 0x90608981d08473 0x1c0c0d682490151) (w 0x98402e825d04ae 0x17fc2ba884d04a6 0x54443d40a983ee 0x1e4443782550be2)) (q (w 0xbac36b878d0a8a 0x88c054835103aa 0x172c05d86c303ee 0x13341d6808106f2) (w 0xd440ea82390482 0x21bc50d40a983a2 0xd440ea85450f22 0x90405486db0dae))))) (q (q (q (q (w 0x1460e8805103a2 0x7440288361177d 0x2a6448833c80a3 0x1941e08347003d) (w 0x115437587ed0ae6 0x54620f82f8803f 0x2f5c50e817b0f9d 0x3c0c9417b8dfa)) (q (w 0x66c3e840098012 0x2ea2007c75d0c7a 0x2564040419385ae 0x8e604380808447) (w 0x202120c37b0ec9 0x5e404042499076 0x95e142808082f3 0x2d1a12ec2710ec1))) (q (q (w 0x67c19180fb1352 0x11654f8045020a 0x25d451e8a9f177d 0x65a022c045033e) (w 0x19cc3dd40fb81ae 0x41634287550f96 0x1bda0cbc2270101 0xb32113c2e9168a)) (q (w 0x185c30785b11646 0x97e12f814084e3 0x1ca2142c18d0101 0x12404042d78b2a) (w 0xba606b8be08093 0x4aa17cc2571389 0x1eea1b0cc1f04ea 0x1bc40c643759066)))) (q (q (q (w 0x53e13c814e831b 0x9e60e481c704a5 0x1d22004c0130011 0x36a009c71101fe) (w 0x12fa06dc0ef05c2 0x9cc11540ff878a 0x1e8a139c33b0672 0x255a1bdc3c516ce)) (q (w 0xb2c2fa437d9146 0xda410743818906 0xe66416866c841f 0xcc6198832f1425) (w 0x1cba1d2cb090c71 0x1fb414487db01b6 0x6dc62240db901a 0xa260508654836f))) (q (q (w 0x15b417ac34d05e9 0x2012173c3bb05ce 0x25aa1a6cb6706f6 0xebe207837b86ce) (w 0x71e0e384870dc1 0xa8a08ac3650229 0x12cc19c85b91056 0x39607282168547)) (q (w 0x16fc21680bb0e21 0x95457d8b670bde 0x85e17786070e86 0x85c39e80e50661) (w 0x85e39a86070e86 0x227c05d89fd0e21 0x2bec6248b670bce 0x112c177847104aa))))))) (q (q (q (q (q (q (w 0xa8a198c73b088e 0x301417780bb03f6 0x1cf4303846706f2 0x111c10b812d0662) (w 0x24d2096c1210e76 0x2ec19f849107ba 0x4b42a9830504aa 0x85e2f38b66825b)) (q (w 0x95457d80ef0341 0x4b405d871103f6 0x21b41c282088663 0xaa4040433f89ae) (w 0xe1612a84908553 0x682138c2710a71 0x154c05d83dd070a 0xd5a096c12d0662))) (q (q (w 0x202165c2cb082a 0x1fc04043319656 0xcbc2468aa880ff 0xe162468ab086af) (w 0x2ed21d8c4171059 0x5540c9412d825a 0x1d43a54193825a 0x2f0c39a862b0ca6)) (q (w 0x2e745fd85550362 0x5540a981930c0e 0x2ed4096817f0306 0x187c0d98370825b) (w 0x64e5f187a28307 0xa0413a81910011 0x6460b9834304f6 0x312c004828107f5)))) (q (q (q (w 0x260b98329064a 0x6c6043828d12f9 0x19e462583250715 0x5cc0be81770ca6) (w 0x3ee07d87d282fb 0xfc40af830310a5 0xee437f83f282bf 0x181c19681208367)) (q (w 0xf4c4e78b9c84eb 0x8c444e8367146e 0xbac4bb825515f6 0x154c13a871d0f76) (w 0x7341c04275983e 0x12cc40e8252839b 0x30144bb82ef11ce 0x3b60768157039a))) (q (q (w 0x1bc2d681cd14d9 0x239c2ce84b305a2 0x55e602897705de 0x49c182830701da) (w 0x154c2a684c50252 0x94e12a8afa81db 0xa740e6427b81de 0xb44250806f00d2)) (q (w 0xbbc47384b302be 0x15bc2fc8c0512ee 0x3b413d81590b06 0x20406b84c5183e) (w 0x154c2a6837904ea 0x2fca076cc1f1762 0xbcc08e41838306 0x64432c832d07f6))))) (q (q (q (q (w 0x308c0c8c28102e6 0x35c0aa83610306 0x6040c2854706f2 0x55c040427581da) (w 0x35c262837904ea 0xdc12a80a301de 0x3b42a9854d183e 0xc1c18281270252)) (q (w 0x6443e5412786ea 0x5540c281810306 0x2fca094c37906c2 0x28040c88add0012) (w 0xde40aa83610252 0x4a61bc87c08013 0xd9c20788c9119d 0x25dc1778231076e))) (q (q (w 0x57c02e80731842 0x28c077812903ee 0xbac60f803704aa 0x151c0048081024e) (w 0x2606b80ed0aa6 0x181a043c08701a5 0x34e00480d70a02 0x3b612a8c1f0921)) (q (w 0xcbc278828f181d 0x181c09084e109ae 0x3b62a980ec8243 0x3084473807302bd) (w 0xde460f85531762 0x34c090808101da 0xa62093c00901ae 0x239c118815f00ba)))) (q (q (q (w 0x49c12a8afb1762 0x20409080ed02b2 0xbac1bc8c1f01a6 0x34e00480d70aa6) (w 0x181c5ce84d707a1 0x35c5d480d3030a 0xabc1a440098012 0x7dc03782d1059e)) (q (w 0xcb400940418082 0x307c0aa860704aa 0x572004c00905d6 0x21242d881590082) (w 0x34e19686068027 0x3b660f827b0e21 0xbb429c844b03ad 0xfe43298a6705ca))) (q (q (w 0x95457d873b0c0e 0x1d242598c1f0e22 0x1d14076874105d6 0x3b6004873506f2) (w 0xb94090c1ed0141 0x2bec3a4865314ce 0x181c1938c0e824f 0xda409381bf1896)) (q (w 0x241b0825515f6 0x307c38883790e82 0xf5c630412785d6 0x307c5d884910292) (w 0xb9413841298012 0x52420e82528293 0x4a400483f917f6 0x1dcc3038c1f1762)))))) (q (q (q (q (q (w 0xbbc25980ed0aa6 0x3b64bb8379180a 0x2712094c2e50a71 0x2430381030682) (w 0x3945f4414981da 0x240a486070282 0x1b120a4c2eb01da 0x5241aa835110de)) (q (w 0x5f431540ed81da 0x1d2425981268293 0xbac1bc87410e6e 0x154c0ba8684824f) (w 0x6c403a812717f6 0x181c0dc80ed02e6 0x5dc61541278012 0x3b40938b9d0292))) (q (q (w 0x49e00486070372 0x7dc56183f917f5 0xbbc25981270102 0xde460289770c0e) (w 0xdc12a80a30012 0x822093cc1f01da 0x55626b814993ae 0x241bc81270c0e)) (q (w 0x2f1417580ed02e6 0x23bc4d040098e86 0x254061800502de 0x296a076c379183e) (w 0x4fa061c0c3000a 0x144c03d80c501a6 0x24532874301fa 0x2fa203dcba905a6)))) (q (q (q (w 0x3b411e8165131a 0x299403d897709c2 0x1ee30380090e86 0x2992062c91518ad) (w 0x16c40f140098012 0x1ec61240d38bc6 0x2fac11e407b9752 0x282076c501138a)) (q (w 0x181a093c1e3112e 0x1ee3a1807b01da 0x2c008805106bd 0x134c06b413f802a) (w 0x4400a835100a2 0x1ee03d83550016 0x240d582d30499 0x1ee0768ba900f6))) (q (q (w 0x3b6177812917f5 0x4a632981290e91 0x1ee06b807b0c0d 0xd54008835112a9) (w 0x30c465887882af 0x2fec02982ee82bf 0x301457d81f7049a 0x6e41fc815f0102)) (q (w 0x240d78c1f02ae 0xd7423e416584aa 0x240d7850b087a 0x54028870e82eb) (w 0x5de1aa800b0022 0x5d603d816502ea 0x12cc44f860f01d9 0xbbc1b4841d0142))))) (q (q (q (q (w 0x2bec1268c2117f6 0x9540b28175180a 0x3b6303874300f6 0x135c00481af0291) (w 0x181c076807b0e86 0xb40b7400985d6 0x24e049808080f7 0x202076c1ff0101)) (q (w 0x92c04d408f811e 0x52612c80808137 0x2020b2c27f0101 0x92c14a41758506) (w 0x20e041808082fb 0x20204ac0950101 0x1c140404183917e 0x6464d08080830b))) (q (q (w 0x2020d8ca170101 0x84404041b994b2 0x7fe1ff808083af 0x202108c3ab0101) (w 0x2ad4040424d9182 0x966562808084a7 0x1de2138cb650101 0x164404042758496)) (q (w 0x3d612580f484f7 0x20211ec24b0479 0x92c1c3427f9176 0xa0e125842a8503) (w 0x202146cb210101 0x7bc040428f960a 0xa56625808083df 0x20214cc4250101)))) (q (q (q (w 0x29c040429d90f2 0x3260648080814f 0x202157cb990101 0x27c04042d39906) (w 0xbb662a8080813f 0x20214bc2970101 0x47c0404287850e 0xa961528080823f)) (q (w 0x202019c0330101 0x92c1b742b7856e 0xbce1b580808497 0x202181c36d0101) (w 0x234040430586e6 0xc1e1c48080811b 0x202192c38f0101 0xac040432796a2))) (q (q (w 0x9e01380808057 0x20203cc0790101 0x322404040438086 0x53e0a780808653) (w 0x202002c0050101 0x87c04040898112 0xd601a8080843f 0x202095c12b0101)) (q (w 0xd84040432d942a 0x6360c680808683 0x202043c0870101 0x6cc04040c38186) (w 0x2060af80808367 0x2fea051c2550145 0x2b5a029c97700a6 0x57e0b98ad90362)))))))) (q (q (q (q (q (q (w 0x5cc0b586cb02d9 0x307c5d8434984aa 0xd441bc800886a3 0x240968a648013) (w 0xd7600489e886a3 0x28e456f87070251 0x11639e8045055e 0x2d640cf80cd0155)) (q (w 0xcf423b82611472 0x185c30a85bf0bd6 0x11400c8739179e 0x1cc439e83d30c56) (w 0x12cc00482c703f6 0xd4404a87410e92 0x31c0d880c2808b 0xb1c004804502e6))) (q (q (w 0x954624404586a2 0xb1c0fd87310f0a 0x210a055c7490012 0x1ce447980c790aa) (w 0x7dc05582550336 0x1cc40fd84b3008a 0x1cf43a087450e92 0xeb4004812d058e)) (q (w 0x2ae0048bb4808b 0x105c17084b31329 0x95400c8c050f8a 0xb1c05580450aa6) (w 0x6c416a40cd9752 0x2406681730186 0x31a094c351058e 0x301405284b3010a)))) (q (q (q (w 0xb84163800911ce 0x28c20b855312ee 0xd4409480cd1752 0x11617780ab008a) (w 0x95400c84171329 0x30a425982e1058e 0x482063c04506ba 0x3363d4866114d6)) (q (w 0x31e4bb80c71751 0x292090c0890321 0x6c409080f305da 0x5cc0048199074e) (w 0x5ac176812e8253 0x3340d886db01e6 0x1f543cb881f06d2 0xd7417081290fa2))) (q (q (w 0x31c0b982550146 0xb1c00280450012 0x114409813f06a2 0x2f3c0338616819b) (w 0x30144bb82e10966 0x33406380a306ba 0x1b41654067808a 0x2b3c42180eb01e2)) (q (w 0x207c13483690bf6 0x1f443ea89df0f2e 0xb8403386d90f9a 0xb1c06380a306ba) (w 0x11440980cd008a 0x19e19f8184808b 0x2712036c351008a 0x1d5c3a883c70982))))) (q (q (q (q (w 0x12c40b140c78012 0xefc436882d040e 0x1f443cb863906d2 0x16d42fb83b10f9a) (w 0x31c170842d05f2 0x6426b84c500da 0xb1c17d804504aa 0x2f2c458812080db)) (q (w 0x6641d383030362 0x1b40558ba902e6 0x114002813f0012 0x292a036c2c706a2) (w 0x19c3d184d70662 0x1141a8806d0fb2 0x641d88ba880cf 0xb8426b82c704aa))) (q (q (w 0x1b617780450156 0x214063c33f076d 0xd4400480a5019b 0x1e62052c04500da) (w 0x59c319832f0522 0x17fc2df833681d7 0x138413080eb16c2 0x30144e282e10146)) (q (w 0x29411e84810012 0x2ac036804500ce 0x19c1ab807c80cf 0x2402284e100da) (w 0x22c416440458c0e 0x1b6074815280cf 0x11ba052c2330511 0x3ae23e899f042a)))) (q (q (q (w 0x3c6050841d03d9 0x2fec259841d1329 0x95400c8c0512ee 0xd4409f82c70846) (w 0x48605582e1008a 0x1074094c2550031 0x10244168af917f6 0x4fc5da83dd069e)) (q (w 0xb1c004812109ae 0x3c2004c351008a 0x2430340f186d2 0x275c261886c8013) (w 0x55c0bb412181ca 0x2064a68080825b 0x3c45fd807518dd 0x308460282e10966))) (q (q (w 0x4fc05180ab12ee 0xd4400481730102 0x4fc09082c7008a 0x206022800902e6) (w 0x30140fb842300a5 0xd4400480810146 0x5541a8812d008a 0x260048173008a)) (q (w 0x181a022c0850441 0x6c2004c2ef0012 0xbac00440538352 0x20607481608013) (w 0x22043c257010d 0x63c323400986f2 0x31cc34240ab8d2a 0x4260d281088243)))))) (q (q (q (q (q (w 0x1822096c34d0031 0x19c0fe412f85b2 0x19e04181730112 0x2c9a004c0090e85) (w 0x62c3474089929a 0xd9c136413f8cd2 0x55e54683b682ab 0x3172004c0091761)) (q (w 0x58e0b9847b0656 0x8a20b3c26109e1 0x4fc3b04177878a 0x63e1dd82f4827f) (w 0xc04004c0bb0011 0x66e18c80088323 0x1adc105818d0f65 0x2419a872904aa))) (q (q (w 0x7b61898008833f 0x220fdc31d0011 0x2d5c00442078636 0x88613b8008842b) (w 0x2209dc13b0011 0xc2c004423d861e 0x4ce099800884ef 0x2209cc1390011)) (q (w 0x4d40044289862e 0xa461918008826b 0x892157c3110011 0x64414f42258322) (w 0x65e0cb8008853f 0x22163c3090011 0xc7c00442cb8642 0xb66459800885ab)))) (q (q (q (w 0x22176c8b70011 0x60c00442ef92de 0xbd638180088307 0x28ca17cc3ed0011) (w 0x28a400443018322 0x7fe0ff80088607 0x22184c9c10011 0x3d4004430b862a)) (q (w 0xc3e629800881eb 0x2213fc27f0011 0xa040044311990a 0xc4e20080088503) (w 0x220a6c14d0011 0xa6400443158862 0x7160e280088533 0x22064c0c90011))) (q (q (w 0x64405f431786a6 0x5160a28008817f 0x43218cc1910acd 0xa84004410d8322) (w 0x47e08f80088543 0x2202bc0570011 0xc1400442b7856e 0x2360468008860b)) (q (w 0x22183c3070011 0xac004431b864a 0x32e06580088057 0x22013c0270011) (w 0x1e400442bb8576 0x10e021800880f3 0x2211ac2350011 0x53c004431d8652))))) (q (q (q (q (w 0xc7e2818008829f 0x2210fc21f0011 0x404004406b80d6 0x12602480088203) (w 0x22142c2850011 0x6440204009831a 0x4e0c880128083 0x2d8c0c6c37f03dd)) (q (w 0x150c17087668323 0xa1e0b282868643 0x1aec3fb824f0f45 0x6416288a7082e) (w 0x1c4c30886a0849f 0xb162df88490676 0x287c1c6805d0159 0x5d4130818d0372))) (q (q (w 0x158419340ad82ca 0xd430b41b98126 0x12cc07680ef179e 0xc7420382e1003a) (w 0xba452f825517e2 0x32c02b8b9f17a2 0x8545f78215032e 0x66c1488b9a806b)) (q (w 0x85401a8b888197 0x3b40e740358196 0xabc0e982a50596 0x23401a82f90576) (w 0x65e17b811e81db 0x95417089d10039 0x765e882e914be 0x720cfc19f0ec1)))) (q (q (q (w 0xa6c01380ed032e 0xc4c0cd8b9b055e 0xd416582bb0522 0xd410a8800806b) (w 0x74c049819081db 0x64617c82bb055e 0x20040cbc2f7060d 0xd607682af006a)) (q (w 0x3b6497817b0239 0x8540bdc23d00e1 0x8e45fa41cf806a 0x66c06b831b13ea) (w 0x4041488bba83a7 0x8f608d815b00ba 0x8e41d4825503d5 0xa440fd82cb031a))) (w 0x10c40b85e703d7 0x54b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,8671005642624014049326),(4,581858114999034308788169736223),(6,1080951332012187760),(7,8486511185785705512993),(9,1072090532207275337998464704534),(11,67706930105748257946779681),(12,14362787926),(13,15704932439),(14,8633895968497790763040),(15,71284962681374712409746537798017736727),(19,9150620981943056924718),(20,139104932995279),(21,129202750808110),(25,1085466478256726062),(26,5030631862445970890655463195754542),(27,12214255649),(28,1116998273120780456),(29,31133418915283602346598425),(30,1008911880251703329),(32,6287829258592844106737360927113231),(33,1117006518450847790),(34,1013423726350557329),(35,111611974221965),(36,129202952192046),(37,8154438275508886266007),(40,94018043199622),(41,1013397337601531950),(42,121509860958363),(43,1917109),(44,12215099446),(45,15704653840),(50,10551947481160811274251),(51,8265006123571105611809),(53,138549002461318),(54,8301908637060728823841),(56,1917106),(58,1139534413803233425),(60,136349039394862),(61,896304297448423559),(62,9335169499568207233057),(63,79724190687278),(64,68009235554801490794250273),(65,87420906364974),(67,1085481321864765486),(68,76472859841614377898221601),(69,113810192195723),(70,1035941725963640878),(71,87420772081710),(72,36574175471421784959868953),(73,113809051148334),(74,113810124955694),(75,2398324455051618361358),(77,7600707155339020124207),(79,1013416031379660846),(80,12618117929805699014681),(81,704545),(82,56829162303914597028922508728223662135),(83,100066228879406),(84,36574286084320138245832736),(85,9297861653864643043361),(86,328062445299960797036092232152045880344602),(87,12618009843414642122777),(88,708186330525489717430808944659),(90,1080951332146298992),(91,238048629882912),(93,183),(95,62480652685583583982843168605641965590),(97,581901339336528359999671418926),(98,1058470167984726155),(99,76473708761182573487054990),(100,1139543212648120366),(101,139103254593569),(102,626472622171607642005954617489),(103,36572404367797585294180384),(104,54103894832584708849975328),(105,103669853607938883508887577),(106,65289853400927223210492040),(107,1917121),(109,23021416385294900060731287759221440807959687061530),(110,170978420654112),(112,71032878368520252790259847),(113,11437274089914821189654),(114,76473708761182573151404201),(116,123708078530713),(117,76171477306276167078379676),(118,554655474912249341555721904161),(120,299612925378793142670347132953),(122,626468389196880210121209200687),(123,1053925880050753565),(124,299615645461810701747874029590),(125,128657893703713),(126,932351236409311377),(127,74961001739456568764407865),(128,8671005642622873157678),(129,9335137992516180656288),(130,76170591641843556288233520),(131,138554170261582),(132,64684246689392452439253131),(134,849264348114804446112893894681),(137,1917123),(138,557134680053386916845965181064),(139,7600923336368410181665),(140,1139547610023477408),(142,1008893188419813409),(143,1058470171071815726),(144,702640712747327521),(146,1916979),(147,36573806464473370882072601),(148,1491030),(149,8671005642625155178542),(150,7140022271288318849028665895518240),(151,1679897642228351048),(152,299616552525263421529146122272),(153,10671595675),(154,10537361555),(155,86444911122660613635170318),(156,10671579283),(157,10671579275),(159,8855301932281148342305),(160,1139543212648317134),(161,279794095989347741577211330592),(162,16980402344),(163,11437526309087280939033),(164,96768433111086),(166,129204562944139),(167,1085493966248714286),(168,117270269065098162682298440),(169,105563720744993),(170,113810124972103),(171,70730646913613842355404934),(175,393712085986813761698077720609),(176,864778000075456545),(177,9335065917878705569825),(178,132503030800430),(179,16175169585),(180,106394327265887860229415000),(186,132504104607790),(187,41210936217151951820224004561366802464),(188,475423383278327734429534240801),(189,15704875163),(190,7084346956007787855919),(193,129758144315438),(194,113812742332462),(196,1134975279509544985),(198,810742502336348206),(199,1010265462141132823406800273433),(200,7637825838312288501806),(201,9150512885652033036366),(203,1135039063264747566),(205,2072769),(207,5030631863955947519496639496962080),(208,2398328948755641090070),(209,97318121644078),(216,720663361822449710),(217,69520872489714884996612142),(218,927828394523099279),(219,139103321694353),(220,113811265740846),(221,138554572406863),(222,1013423728632209553),(224,9150449851754554531870),(226,716156463123382358),(227,11142914320168420458531),(229,98531328466168114862940166),(230,4206335084793312657414),(231,5030631862445970890655464068202542),(232,873792345753075846),(233,1080977722975199278),(234,124804368777350),(235,101716235460654),(237,14647165183078376472610),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(241,93696215596118192817561625),(243,2454451367623817491130020786528303),(244,1080969475833340048),(245,58491163776728210941762651487673368608),(246,1581237),(247,810742502202130478),(252,87421711753363),(253,2072757),(254,1008911879848984609),(255,1058470171071561774),(256,138554170146880),(257,1139544861915750605),(258,1008911880117485601),(259,1482909),(260,1117025214578606280),(261,9150666030035837517881),(262,86743637538542289527496718),(263,31133197554354717831979030),(264,932325396811464734),(266,15771983918),(267,15200662105624071036960),(269,436899197472727065),(270,886437612163876186140134916160),(271,132504104468526),(272,106664641511558),(273,1085481321059459118),(274,1342130966025822218),(275,37783396411920546149957657),(276,41210936217151951820151936521968410656),(277,9150449851753615007760),(278,8855364983772758269967),(279,1400686012351053880),(280,1117015858930720855),(281,8486466157489234174016),(282,864776349599670305),(283,7084369466306188484638),(284,113809185431598),(286,47525032880841804743011428226371420191),(287,1135033562148757543),(288,9150449838560012861473),(290,2398288416358994755601),(291,16174817453),(292,1085460978416574510),(293,9335137998012731752495),(294,932332544376094766),(295,56829527426906984994210541569772888146),(297,1085460978416599086),(298,215),(299,132503030603822),(300,1022418831782789166),(301,5571209475026080645152),(302,8855301933930013384768),(303,1139543212648358094),(310,113812742332561),(311,128658295873575),(312,932338592495231022),(313,792356585627828941553341571104),(314,1053936882281472047),(315,1466523),(316,166029410197518),(317,720663361889591342),(318,2765619107595204950145381918234197714673066010),(319,87421241876526),(320,8633950009495437492271),(321,7084346955458032042031),(322,86446866464004036719018015),(323,1085481320992268334),(324,1581213),(325,1085466478122246234),(326,8597218666330316947502),(327,720663361889640494),(328,2072733),(330,869287647553724462),(331,716157013416009774),(332,1085496715765874734),(334,932333094467485742),(335,1378164161628233746),(336,1053929734382108806),(337,557139513063120957534030463008),(338,47691186412494408925135527247736061984),(339,11474419802734741610528),(340,118211392626734),(341,1053922586415644763),(342,604187585622731814663048880192),(343,11946770586),(346,7626493056676983223126425174900808),(347,71031734422651215754674222),(348,8855473096552094556231),(349,12148097178),(350,1085491218274975904),(353,1787947744971800582),(354,1072114109175807279666406096922),(355,1466539),(356,1008911880117420065),(357,2072749),(361,1085460428459401262),(362,1417373),(363,42041602183601571061521313497268797472),(364,87971601784979),(371,3925101312742167678799194081404364583195639833),(372,1916992),(373,249),(374,87421577379930),(375,123705729687699),(376,7626800098753644282063944331755574),(377,8486434619096227373102),(378,123705729720462),(379,1859763),(380,11409768595),(381,115),(382,614076596982460081380659560600),(383,11806208971939372072977),(384,1008893738108371040),(385,864778550032515136),(386,8670843497642856595502),(387,1135039063265132590),(388,129203757498414),(389,1581229),(390,124528251295933721028591641),(391,87421443268753),(392,124805107114118),(393,810742502202261660),(394,129204562903086),(395,129203958825006),(396,282280554021248159845097685010),(397,129205569437742),(399,113810125070481),(400,9298023770805703745591),(406,720663361621123118),(416,1058472369222688814),(418,14942074387581001416719),(419,14351814606019314769930),(420,6715330999843625779233),(421,1824019978203594769),(428,100065758928919),(429,9150296712869919252510),(433,1008911879848075288),(434,1013429226861772953),(443,13892771975),(444,231),(445,13892116495),(446,26296202859673312393682958),(447,93469830922286),(449,299615645498780756036223762457),(450,9335137998015080857772),(456,5030631862445970836595770831593519),(458,103367622153040725921095702),(459,113263389532298),(460,5030634340136781382245453803028504),(461,1013422079365095577),(463,138554169819160),(464,2398324453952576544793),(465,76473708761182572614697112),(466,1008892088102395920),(471,12618505239924549271567),(472,596758430023459518457370312736),(473,225322014140726817328243908630),(478,1085491218207809689),(492,1139540463869198506),(493,2007267),(497,136904298733721),(498,98968060395688),(503,968387730009694353),(506,139100435169308),(507,1819518576525467666),(510,1121520015293808797),(513,6641602578040927518875),(514,7084261378266736893985),(529,1139534413803282585),(534,792358098593123057195991621664),(540,13097638680886774136866),(556,138553498763357),(559,7140032177226189398194071995605024),(566,138554170409056),(570,8486322025807008301102),(573,139103321694241),(577,194621209395299),(582,139104396075177),(606,16913317990),(624,16980517037),(629,98967590600829),(646,13724936101522781667380),(648,47153715432770366409023521),(649,932333094467485841),(665,11843201539279130247199),(694,15089887040847405711394),(695,3449143),(699,3285257),(701,3449113),(707,9150593972441799458873),(714,626470506329548899088008151072),(719,3481903),(724,2892087),(725,1035945575462789254),(736,3318087),(741,1035908187906162790),(749,927841588460920886),(750,3449175),(757,3514721),(760,1080944184179867760),(764,3449191),(770,299615645646426766220542205984),(773,136904298455193),(774,1116972981198831736),(776,10551929453568162258970),(781,1013423729370775712),(787,1080977172481187894),(845,1116992773347090489),(858,8634085138376321482785),(865,819735405792378934),(877,1008886590141939808),(881,9150670556728431075526),(886,1135006073687965787),(888,157784281120800),(894,106114214731921),(903,1058470171071824010),(962,299615645461891771489036132384),(1024,2064618),(1029,14905527722240192970804),(1031,1080969473349263407),(1032,1117005965339533409),(1034,2941249),(1035,3383583),(1039,9150621011627119288416),(1043,2941215),(1045,3449209),(1046,72846488039968136470396960),(1050,3383599),(1052,138550679658550),(1058,1080990364070625377),(1060,3547423),(1062,11142297321521979711530),(1063,11806425149669892284448),(1066,13892698183),(1067,932333094467477639),(1068,123160135016604),(1069,1008911880251637793),(1076,10551974489564368805902),(1077,1013416029701980302),(1086,16912924726),(1087,106692167985821077882535953),(1089,1134987379708313724),(1094,11843165506083527901201),(1095,3383607),(1098,19647073926779507122053142),(1100,195611453197918226425913270294),(1103,3383639),(1107,9150593984536427307062),(1128,19647110820264355939139598),(1130,14508844000472858901004302),(1137,1695939),(1138,1035877396009836583),(1147,9150639008432972570679),(1151,7651115062),(1152,6309079233575879180302),(1153,36573843362457421347078166),(1156,1116998272919207993),(1157,869295894964723857),(1159,13208332681418425950255),(1162,129207784136843),(1164,129207784038539),(1165,96718529974000387191210001),(1168,1139543212648317098),(1171,1139544862318485724),(1173,10551947455322220896270),(1177,279794095952431733781381193750),(1181,93469629595694),(1183,238048629948448),(1185,963870386419859479),(1189,8892393606853006991505),(1195,10551929453568162258958),(1201,1013397337668722827),(1206,188570606698528),(1208,12986944727638752886809),(1209,873796744135131270),(1215,16926990841650492131688462),(1223,26599578080273431238426646),(1224,26296202859679909463449626),(1226,4464580488581832179744),(1228,131956429406352),(1238,279794095952418218034696757270),(1240,3514711),(1245,3579082729848245190685),(1247,132504104542368),(1250,139104396075184),(1252,2454411750218014255928607238258705),(1253,3579082729848245256224),(1256,26296534905579585849786399),(1262,87421443252359),(1263,8486511180284925698087),(1267,927847083938684992),(1268,1080987069697228864),(1269,927828394320977935),(1270,16913268832),(1271,138553499172977),(1272,13825450062),(1273,16913121358),(1274,16913399920),(1275,72543814246069859320078369),(1276,16913006656),(1277,255042247670909129261354000398),(1278,12617969311018801094687),(1283,26296202859679909463449614),(1284,16912728094),(1285,1080977170870575134),(1286,7600923336362504347663),(1296,1080987068757311552),(1299,1008919579114733632),(1304,138548934877277),(1306,1013397337601654926),(1316,138552290705505),(1322,138553297805468),(1327,15704768542),(1328,5801279225698446291890249360736270),(1329,9335174030106943537182),(1332,9150404799260976144438),(1333,1117015867252736089),(1338,127004197142558),(1343,7600878300365559554063),(1344,1134986279256858703),(1346,1135030265225281660),(1348,108202698242195238399959087),(1349,9298194954321929101383),(1365,711654513434615946),(1366,7600770212331275804806),(1368,124806650757288),(1369,9150548930945954291766),(1373,138554169868318),(1375,8486430102296889712670),(1377,4464580488031405129753),(1382,8486430115490425069607),(1383,31435871654537908059422734),(1386,38219483530618670629929661365341126678),(1388,702645114417979425),(1392,9150620988537844391975),(1394,100949106358957323512569887),(1395,11437373169657520111647),(1397,1441214007527989280),(1398,26296534901072137126412313),(1400,23878056036510077672480790),(1402,8486213926217247629345),(1412,702640713217318928),(1413,1139539912234213546),(1414,1085496716705767594),(1427,702645114417717281),(1432,139104396075057),(1436,138555110015096),(1438,1441218405574565920),(1441,16913465464),(1442,37783396393906147640672288),(1444,16912613392),(1446,14206428078128464511811598),(1453,7158129427602614665262),(1457,11610996782),(1459,12987052816778924843040),(1461,138554170064950),(1463,3210026233041166532633),(1464,16912678936),(1465,10551893420373096783894),(1475,15704752156),(1476,15705309280),(1479,129206509101195),(1480,15705161806),(1483,96723215973965195295186976),(1485,1008911880251736097),(1487,16108044400),(1490,1134986275297042479),(1494,76171477234209772585320600),(1497,36573585126071831024295968),(1501,86871888846983),(1510,1917111),(1512,15704965174),(1518,7600716159789227188321),(1519,138553498271835),(1527,16644915320),(1528,15705358438),(1529,1008893188419747873),(1531,76171182131329593450250374),(1537,98967590600794),(1539,15704719384),(1551,1581239),(1555,7416311777693990502540),(1566,106114751733806),(1568,8486466127797655748697),(1571,9150666047630171045977),(1575,299615645461891771488432029721),(1580,702645110793838625),(1586,1008911880251195425),(1588,123709554925713),(1590,16926990787607296603275286),(1598,8486322008206566809616),(1603,86441110935733452277014553),(1605,1134986277444395039),(1606,8855473083357954695207),(1607,72544035498842526474166311),(1609,123709554942097),(1610,2292130182306663800595177550299156),(1612,255039526444008785631066185753),(1613,4665484102188652763256395961466894),(1614,2454367173192523396179511424000022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xce42de85eb03d5 0xa9411e81c10d42 0xb8443e41eb8086 0x6420b89f9132a) (w 0x7ac25e82550966 0x74c0e78043033e 0x9dc03841cf806a 0x3b20e7c035039e)) (q (w 0x3b60f6830b0512 0x101410381790371 0x73c0768b9b10b6 0x24540ff40ed806a) (w 0x6e6142812882f3 0x205c2da8b3d13cd 0x282c313819b0372 0x67c408819b033e))) (q (q (w 0x179c09641b98336 0xa2440b82551462 0x46c18d805d02b6 0x6407f8008825b) (w 0x189c09689e904aa 0xd40dc89f51412 0x264400c40ff81da 0x297c12a829b05c2)) (q (w 0x2fbc03882e917a2 0xd408d80ff025b 0x2dc414a8ab081ff 0x5e41a0818103da) (w 0x27dc0cd80d71412 0xd407680ff02e6 0x3b61548100806b 0x161c3ab80090031)))) (q (q (q (w 0x2f7c38f819b04aa 0x2f7a07fc7bb1712 0x1ab43dd80ff0196 0xc4201ac2eb006a) (w 0x122065caab0056 0x5640ae811b00ba 0x24840fd838481ff 0xa342794159842a)) (q (w 0x60610a817502bb 0x1d5417080090251 0x6e638e81810013 0x1d9c12a80db0031) (w 0x6e408d85450302 0x56404682fb0322 0x8540218035029e 0xd40a781591412))) (q (q (w 0x88c42d40db85d6 0xd406d81730532 0x15418a40db842a 0x135c06482f707b2) (w 0x11da02ac2151242 0xeec00f834702a2 0x17ac07f80650782 0xce42da85bd102e)) (q (w 0x1e94406876705c2 0x1cbc37587cb0fda 0x1c7400487c8803f 0x154504801f0a8a) (w 0x27b401a80db0302 0xd406d82eb00aa 0x1fc18883048013 0x216c124825303fe))))) (q (q (q (q (w 0x36c0c080091736 0xc4a004c035042a 0x15c1488221050e 0x240a7808d00e2) (w 0x7e0048801006a 0x3bc170896d0729 0x2f445c88bf117de 0x297c12a801905d2)) (q (w 0x245c48009003e 0x153c632401f85d6 0x5cc07d821f00cb 0x2ec01a8009003e) (w 0x25415b81848013 0x55a01ac3ad003f 0x254046818500f6 0x23c024407b84aa))) (q (q (w 0x7a03fc005060a 0x7e00483ad000a 0x27e42f782e1127d 0xc6c4f68b4316ce) (w 0x23c18b814508b2 0x4e400f817903aa 0x29c002807f0266 0x7e00482550032)) (q (w 0x55c016817b0499 0x254046818505e6 0x32600f800904aa 0x9fa06dc10d0141) (w 0xa6c14b822104b6 0x5465d982e881f7 0x27740a883c71611 0x3ec099813b0542)))) (q (q (q (w 0xb841b480db180e 0x2f445c88bf117de 0x95400c807105d2 0x155400f80c905f6) (w 0x200400f8b890012 0x8d4180401f803e 0x8140b681b10193 0x5cc0cd829100ce)) (q (w 0x19c10f89988373 0x5cc14e828f02da 0x30a033c009003e 0x40203dc07b0056) (w 0x20c0b788010056 0x4cc09d813902be 0x7c0dc817300ce 0x1ec0b740678012))) (q (q (w 0x19c4f6407b812a 0x2ec004801f0372 0x61401681568013 0x254046824d0092) (w 0xbac004401f84aa 0x85416380708013 0x47c48c8190805b 0xaec16583e505ee)) (q (w 0xabc0cb8049055e 0x2340c84067805a 0x9c033801c8107 0x7601682af0536) (w 0xabc00e803302b9 0x84200ec02d0576 0x9e0c6805d02b6 0xb61db802f1275)))))) (q (q (q (q (q (w 0xbe10c82130291 0x1954484841d0a71 0x1d74259802f022a 0x75c11c80c104e6) (w 0x100c0c6813d1556 0x740fd82910596 0x2c2c0cd8043011a 0x2412a8019042a)) (q (w 0x205c2da85831056 0x12cc1ad89948067 0x1acc11b86a1022a 0x8f40eb802f0182) (w 0xcc20180271556 0x640fd82910596 0x66c12a8b0b033e 0x23400e811b0012))) (q (q (w 0x352013c2150086 0x7bc01c839306ca 0x2d8c4a1802301c2 0xdfc0d983090636) (w 0x56c02e80ed0202 0x85408d800901fe 0x7401383070196 0x30f4201402f811a)) (q (w 0x7a4199403383da 0x8e4121806b0066 0x7c4184814904e2 0x12f44fa84b30942) (w 0x7401785830bf2 0xc1c24082150086 0x9e0138a09004e 0x45423c8a55007d)))) (q (q (q (w 0x3ac55581c306ca 0xafc10382c11776 0x5740ba80ad02ca 0x53c0ac8b0d010e) (w 0x2410a8043004e 0x9e046801d0236 0x9c00e811b0259 0x6846368712804f)) (q (w 0x872017c9431212 0x17fc19d87650466 0x1a82019c019058a 0x7c401786b30546) (w 0x60c48481490ab6 0x2641cb80750346 0x2eec18b8079009a 0xf6c1018291028a))) (q (q (w 0x240cd8255033e 0x740bc82150236 0x6d45ad402f804e 0x964558809f187a) (w 0x2418d834103da 0x7941994039842a 0x4ac5ad8475026a 0x16d4019403f842a)) (q (w 0x98400c8285102e 0xe401f887d1412 0x5e4240802f04aa 0xbe013801d0236) (w 0x8601080230611 0x81c5dd8aad0201 0xfc12b81651562 0x53c0bc80550302))))) (q (q (q (q (w 0x8e013801d005e 0x4b2013c32111ed 0x7600e811b0046 0x20c17b891903fd) (w 0x8e10a8049062a 0x3aa017c19b02c5 0x5cc04382990102 0xce004801d005e)) (q (w 0x9645588c3d0685 0xe610a834103da 0x54c18880930059 0xbc01983070072) (w 0x85400e81730012 0x68c0b0402d8046 0xb5412c8ab10222 0x2d6c0b982070296))) (q (q (w 0xc4409a802b0042 0xb40bc803902a6 0x740b982150046 0x8e0db81608043) (w 0xb60a9847b1001 0x84016802101ad 0x761758009003a 0x7c01a817b05e5)) (q (w 0x27e200fc01d011a 0x5145b880e7112a 0xc5c4358a3503e2 0x23c01582610612) (w 0x7fc09c81d516b6 0x85400280a700fe 0x7412a80190012 0xbc43944005803e)))) (q (q (q (w 0xb604782d28043 0xb845b780fb180d 0x2fbc03882e90536 0x7412a8019014e) (w 0xaac176402f800a 0x4ec00481a90362 0x301a019c01d0272 0xb8425980f100a6)) (q (w 0x2e441508b9f17a2 0x245f782e917e2 0x1400f82550032 0x2600e802f0276) (w 0xf9200fc0a50ec9 0x1c41508057005a 0xbc09d8009029e 0x1c2002c01d000a))) (q (q (w 0x5b40478973062a 0x5cc00e827b02d6 0xac1964009800a 0xcc015c1ff03aa) (w 0x2403d813b0272 0xb600e800502e6 0xba4017c0f7170d 0x4e403d802b005a)) (q (w 0x5cc00481330276 0x2ec175801d000a 0x14cc19c400586f2 0x7611881048013) (w 0x2ac2015c2e106f9 0x1b1a016c92103f6 0x2342019c1c9038e 0xb9411740359662))))))) (q (q (q (q (q (q (w 0xce201cc147083a 0xfe131826505ce 0x31a2021c5b50bce 0xc2c60140498826) (w 0x197c31b81ed0dfa 0x5ac012809a809b 0x1dc07a405382da 0x5b202ac00502da)) (q (w 0x15e03b81710212 0x19e56680e30cb5 0xb240fe81f9002d 0x5ac0b68025010a) (w 0x242a00bc1730116 0x307c0d5829305fa 0x1ae0d58512804b 0xc0203bc1a710ad))) (q (q (w 0x4e4099813b0a22 0x1ee0e882ae80f3 0x11203fc1ad0a25 0xec3284045835a) (w 0x2064bf8c9b0e3e 0x8b43948c8d06f9 0xe4411483c50d6e 0xde401e890913d2)) (q (w 0xbac00282550032 0x195401d875c8107 0xee35087570ea2 0x2ba01ac0730069) (w 0x1a7455f86bb021a 0x21e2aa864b0d5a 0x21c01a882d0f45 0x250c535825f0076)))) (q (q (q (w 0x20c26b82550032 0x242417d8005007a 0x32643ae403b85d6 0x195435087130ea2) (w 0x226464788d08107 0xd6c0c98a6900e6 0x29fc0398066811b 0x9a42da88d1111e)) (q (w 0x3234015408f909e 0x23c11688050e52 0x1acc3c286ba811f 0x20c046808f0d6e) (w 0x8c0a9408d9212 0x3940a281408047 0x644a18023011a 0x1401d837904aa))) (q (q (w 0x1c6201dc0bb05d6 0x63a046c65b05be 0x2d342f3823b0ada 0x37c0fb881715aa) (w 0x20c43482e305ba 0x19543b38a0d0eba 0x1d643ab87130ea2 0x23e01e86a10d8e)) (q (w 0x19943ee803f0ff1 0x234444c89df03ee 0x205c2f385b500e6 0xfc397409396e6) (w 0x24c390871f0ca2 0x167c2da85e704f2 0x23445b98585102e 0x223c021403f80e6))))) (q (q (q (q (w 0x1a6a021c895059e 0x2b34004409385d6 0x26002803f0e32 0x1acc35e81f70085) (w 0x192c35386ad0d3a 0x1400486970d5e 0x95400c89430126 0xec002803d011e)) (q (w 0x4112400986f2 0x76c16885970632 0x160c5a6823b0ade 0xb7464381f715aa) (w 0x1d7404182e306b2 0x1c4c3a88655141a 0xbec35086c70eb2 0x1bc45b94001800a))) (q (q (w 0xec4f9800506b2 0x282426283790002 0xde400080930076 0x34c00f4001898a) (w 0x103a00fc6550eba 0xb3c2d789b10092 0x7c57a81f706d2 0x250c1fe89090482)) (q (w 0x54c01b8161022e 0x40b982550146 0x600283790012 0x2004c17f16e1) (w 0xbac48440018176 0xf400283790106 0xfe09289328077 0x24c00d829b0101)))) (q (q (q (w 0x250c00c800500e6 0x23406e80668087 0x9544a180430e32 0xf4000800506f2) (w 0xde404340438076 0x2aec35b84e114c6 0x95400c8943007e 0xec021864b0d3a)) (q (w 0x1400082fb007a 0x1cc09280968077 0x10e00082e8807f 0x2f44002803f180d) (w 0xfe00080431722 0x1aec1bc8abf01b5 0x155412a801905d6 0x2aec34e864b05f6))) (q (q (w 0x10c0118aba8087 0x2f34000803b007e 0x1c14040018002 0x7f409980570692) (w 0x7a003c005040a 0x64175876506f2 0x7e389800504aa 0xee12e830302d9)) (q (w 0x240200fc0bb003d 0x140b882af00ba 0x10e0cc8362807f 0x12615c80db1009) (w 0x8a41e287290cd2 0x19e002839105f6 0x5dc33482271009 0xde41c8804300ce)))))) (q (q (q (q (q (w 0xbac12a801914d6 0x512021c005003e 0x27c2033c141091a 0x26c42078a8b06d2) (w 0x2dc407382cf0b5e 0x14033823f097a 0xde453580191212 0x19e02182eb04aa)) (q (w 0x1cb411385950e5d 0x19c01b86510e3e 0x9545358909003e 0x36a021c04305d6) (w 0x2fbc5c88c0706d2 0x15541bc806797e2 0x1c5e8880105f6 0xbac12a80190086))) (q (q (w 0x9a457640078002 0x10e4fa823f16e2 0xc2040c3c918f9 0xa7c08785a30aee) (w 0x104c64a82b10166 0x15ec17d809d1926 0x204002884f0b72 0x2b840f98383096a)) (q (w 0x24cc44a8acd03ea 0xbec073804904d2 0x2a22018c555000a 0x1994259884f102a) (w 0xc432d866d0cd2 0xa0a018c0050086 0x138401684f11926 0x1426b80e50746)))) (q (q (q (w 0x2d240d682bc805b 0x8fc44a826104ce 0xb45b880e7000a 0xde412a80190062) (w 0x44848007003e 0xda407c403185d6 0x62c073868b0d02 0x79c33240438146)) (q (w 0x1f420980430cb6 0x2241488c93027e 0x14051801f0002 0x1f2425980f08087) (w 0x27d425e85450f2a 0x2dc4024c0a30312 0x10e48480070086 0x316415e82070515))) (q (q (w 0x5cc0c48b490a8a 0x1c00f807d832a 0x10c0168b710086 0x4018825506f2) (w 0x2aca018c2eb000e 0xdc0028c4f04aa 0x20e2021c72d0ca2 0x1ca447f8a690b2a)) (q (w 0xde4392871d0086 0x242401880370e5a 0xc600f82fb05d6 0xc400f8291005d) (w 0x640338bd0803f 0xde4018855504aa 0xc440082eb05f6 0x2eb200fc01f005f))))) (q (q (q (q (w 0x19e12a804382e6 0xb541a4827505f1 0x7c033813305ea 0x1c01882eb005e) (w 0x605d8001000a 0x19543ab821b0ea9 0x111447240078d42 0x10340108477059e)) (q (w 0x223c44f882b0bd6 0x642da85b90b7a 0x1d740488764803f 0xbe32a87130ec2) (w 0x2344058834507ed 0x1acc332840d07ce 0x2b840fb8c410152 0xcc01082cd059e))) (q (q (w 0x223c44f882b0af6 0x16d42dc8817106a 0xbc4a18269109e 0xaa010c0191212) (w 0x201464680db06f6 0x8435b87290cd2 0x95400c82eb005e 0x155417d80bb000a)) (q (w 0xe82010c00106f2 0x20b4130872d15c2 0x1aea018c4d7138a 0xce26b86ad0762) (w 0x1c01980310731 0x242400c84d714d6 0x252c23381c2800f 0x1c08184790412)))) (q (q (q (w 0x135c12a80290746 0x2ec00283790042 0x36c5f740078002 0xd9c5e882fb180e) (w 0x841bc82eb0dc6 0x2ec00382550032 0xf2003c5550002 0x27e4003c0070046)) (q (w 0x177420e80be8043 0x83457082631056 0x281c1be88d10b06 0x2f40e6402392ae) (w 0xedc1b38411121e 0x1bc03485e30bfe 0x8c0098c6d00ba 0x2ec5b884bd047e))) (q (q (w 0x131443e800505f6 0x250c00c8379000e 0x2ec175890904aa 0x263a014c0210002) (w 0x107414d805d10aa 0x2ce41cf801b0046 0xa45b580bb000a 0x1c12a80191286)) (q (w 0xbac1bc80211212 0x1c50480010176 0x6c00380088037 0x1e0038a090042) (w 0x2ec002802f0251 0x25c2004c37905d6 0x16bc28485eb055a 0x643ab81470072)))))))) (q (q (q (q (q (q (q (w 0x1d540048255005a 0xbac3b28655000e 0x1c4c1bc875d03ee 0x27e417480050176) (w 0x78c2d481688013 0x213c3f988050522 0x2448480e7003e 0xbac1bc839114d6)) (q (w 0x2ec12a8019000a 0x19a43c286648037 0x14535801b0cda 0x2ec175890906f2) (w 0x201200dc2550012 0x72a00fcae1135a 0xfa41fb81f50b82 0x225405484b50166))) (q (q (w 0x9a41c18c951266 0x203a010c41d01ce 0x846468895008a 0x107406d810d081a) (w 0x1c00280e7003e 0x2ec1bc82eb1212 0x2417d8001075a 0x14341ce812e803f)) (q (w 0x106c20a81310566 0x18143c284b3019e 0x19a4332826903ee 0x6c00f86630cda) (w 0xde400282550032 0xbec05d82eb1212 0x225200dc5550012 0x20b4570864504ce)))) (q (q (q (w 0x7e00c84d701ce 0x7c33683b10cc1 0xb426b801914d6 0x1c0028255019a) (w 0x2ec1bc82eb1212 0x7e00d80010012 0x954559878505ad 0x1400f87250e5a)) (q (w 0x2ec1bc82eb1212 0xc345f7401f8012 0x6407382cd111e 0x1c414d82550176) (w 0x2ec1758909180e 0x6e00d801f0012 0x7c00d80bb17a1 0x2d240aa80a08037))) (q (q (w 0x22542d782671362 0x8fc5a180e703c6 0x95400c84bd16e2 0xde41758007000a) (w 0x6c00480010176 0x2600d80bb10fa 0x40c08c8379005d 0x2ec0028291040a)) (q (w 0x2405181730002 0x4cc102401b93f2 0x12c0b7401f802e 0x2c9c042807f08fa) (w 0x6c0b9829108fe 0x40038009003e 0x2b0c25989f48043 0x12f45b8823f00fa))))) (q (q (q (q (w 0xdc05180051686 0x2400f801b0176 0x841bc8001000e 0x1e0cd800185d6) (w 0x8fc4f98c9d1685 0xbac003800501be 0x261bc8001183e 0x17fc20785311511)) (q (w 0xda4009837d0bc6 0x19b4332807303ee 0xbec00280090cb6 0x307c12a89430032) (w 0x2617583790002 0x2afc35981270d75 0xde400280090c96 0x460f82550032))) (q (q (w 0x2acc4fd400985d6 0x29fc38c86510e4a 0x6417580090d3a 0x307c002837904aa) (w 0xebc1be40098002 0x4c172841d0bc6 0x12f45a18b71047e 0x641ac82fb000a)) (q (w 0xde400382eb04aa 0x28240008c1f0012 0x307c003887d000e 0xa9c0f140078002) (w 0x2d0c5b8845913da 0x9540cd8019097a 0xa2460f800506f2 0x2eb2004c2eb0002)))) (q (q (q (w 0xa2417582550336 0x2400dc001035e 0x66c43e4007800e 0x1e0008c1f000e) (w 0x1c00082890239 0x9540cd80428013 0x400482eb000e 0x122004c0010512)) (q (w 0xdc5b88b4305ca 0x1ac1bb8078803f 0xe4456c801f01fa 0xa240cd80a3000a) (w 0x460f80070012 0x9200fc2eb06f2 0xbac0048173137e 0x7e000801f000e))) (q (q (w 0x66c00f8ad913d9 0x6c00080070512 0x209c48740018012 0x8b415c87f312ae) (w 0xb6c21c40078d6e 0x2bc444c84830476 0x3bc4ab820d169a 0x1e7c64687e3000e)) (q (w 0x1adc3b0822d0dc2 0x2baa003c00505f6 0x105c3c240098b6a 0x1acc35b86bb0037) (w 0x7e35081c10d5a 0x8620b8b451395 0x205c44780410c21 0x8e07782fb000a)))))) (q (q (q (q (q (w 0x9a4004c8d50012 0x1411f84bd13ea 0x11145b3402581de 0x4c2f185ef13fa) (w 0x95400c80ef082e 0x1d5c3b2875d0eaa 0xde400282fb0e26 0x2bc43d1402985d6)) (q (w 0x2b34167402d95c2 0x23442da8073111e 0x9a401682e1109e 0x1fdc5708008805b) (w 0x26077800504d2 0x1f04017c44716cd 0x8c2f586110fa2 0x23442da85bd102e))) (q (q (w 0x3bc00482e1109e 0xbac1bc82550032 0x26002802904d2 0x185c5b384510569) (w 0xf3c1e580b70bde 0x12cc12a8019114e 0x1c7c38e87250e5a 0xbec01482690012)) (q (w 0x15541758379000a 0x2400f81288013 0x26002837905d6 0xdf42238023042d) (w 0x1fcc646801904fa 0x311c3e287d50416 0x1adc12a8729100a 0x6200fc00505f6)))) (q (q (q (w 0x21f44fc8255004a 0xde400f80091412 0x83a004c0bb05d6 0x1fdc3e487a301de) (w 0x95400c80050e5a 0x1e5a00fc37905d6 0x3bc17080350762 0x1124127402389ae)) (q (w 0x2dc2eb85e315ca 0xbac12a80191662 0x1438c87250e3e 0x6400f80230e3a) (w 0x7e1bc800504aa 0x59c46a805d018d 0x135c3968ae101de 0x2b9c1d889de8047))) (q (q (w 0xb8421685b5111e 0x115c4dd402589ae 0x229c38e871f07ea 0x940b382eb04aa) (w 0x7c12a80190046 0xde426b80050052 0x4a200fc00905d6 0x7c35081c10066)) (q (w 0x1f2a004c00905d6 0x31b401085ef005e 0x1407782e10026 0x2d0c25e887d05f6) (w 0x27e400289ed047e 0x241bc82550032 0x2ec0048a0905d6 0x3940be84f08013))))) (q (q (q (q (w 0x403a800509ae 0x140168006803f 0x138400f400781de 0x9844e2880e803f) (w 0x24ac2c2859f04a2 0x18b407480630cf6 0x27e4000800500ea 0x1c4c3ae875503ee)) (q (w 0x8e0048379000a 0x95400c801f000d 0xbac0048379098a 0x1cc01540078046) (w 0x6411f8b4313e6 0xde4002800704aa 0x2e5a003c02305d6 0x205c39785b500ea))) (q (q (w 0x29fc33b892b0a8a 0x14003871d00b2 0x8c17580090002 0x23541708ae0800f) (w 0xecc310401f91a2 0x9631b8c7d0456 0x940318267003d 0x6407780e9037a)) (q (w 0xbac000800504aa 0x1c011800906f2 0x1d41228628800f 0x19dc09180050002) (w 0x1c38e887d00b2 0x892003c0090046 0x168c2cb829f03b2 0x17c05c80030586)))) (q (q (q (w 0x94442682cf00c2 0x33c2da8835111e 0xbac0e086bb05fe 0x403a862304ce) (w 0x1a8434b8009098a 0xbec53a86b303ee 0x282400280070d3a 0x54a001c0bb000e)) (q (w 0x27e4003c0030522 0x61c00389ec8013 0x1c50480030012 0x1c0748000800f) (w 0xba4001c00302a6 0x6414d89d0800f 0x2fbc12a807105c2 0x7e0138b388013))) (q (q (w 0xbac0018009000d 0xc52f800317a2 0x1c0018bcc800f 0xc03286b48013) (w 0x1b400340098012 0xc5e680090002 0x2d402b85f08007 0x322003c00d13ba)) (q (w 0x260b9801710ae 0xc3c4ee805717b9 0x754387400d8002 0x1b6a00bc13b03a2) (w 0x5c006c057001a 0x27741878255000e 0x8e4cc80030002 0x12cc17084171205))))))) (q (q (q (q (q (q (w 0x71400380d903ee 0x172c361860d0076 0x5bc0b6808b0602 0x2774187808507de) (w 0xc0008005034a 0x3cc0e8402586f2 0x884000803f055e 0x1914115801a804f)) (q (w 0x202a00dc84507a6 0x50c1f582b30696 0x1f444ef81310f0a 0x1f642c3881f0c72) (w 0xbec00d87cd0e3e 0x288412a80190aaa 0xde400282eb004a 0x115c4e440298046))) (q (q (w 0x311c32088050d1e 0xa43e287290faa 0x8c0128a2104aa 0x8e14882eb000a) (w 0xc3c02a813b0541 0xc00081a513ba 0x9bc0688bd08053 0x2884015c07117de)) (q (w 0xbac0118029101e 0x1a011c379000a 0x2fda003c00104aa 0x27bc003402d8116) (w 0x960118003004a 0x4cc0ce8857004d 0x6c4fa40278002 0x95400c89f913da)))) (q (q (q (w 0xde400282eb004a 0x2774006401b8046 0x277400380c90002 0x5cc16c800904aa) (w 0x266400180010036 0xc000801b0012 0x36110807a800f 0x277412a801700ae)) (q (w 0x200200dc001061e 0x8e001801b0052 0x16ac0ef8047184d 0xc7c136808b076a) (w 0xc3c011808507de 0xc00081a513ba 0x2164104402386f2 0x135c0a083db124e))) (q (q (w 0x246a012c2eb0522 0x2d0c4f9823f111a 0x151400e402984ce 0x765138b4904ce) (w 0x532014c0291691 0x67402980c505ee 0x64542801d0266 0x4175802504aa)) (q (w 0x1401180070006 0xe940a8401d86f2 0x2f440158b8904ce 0x289c148801d17de) (w 0x8c17582550032 0x62012c00506f2 0x2dac00f8a810042 0x41c236820104aa))))) (q (q (q (q (w 0x7417580251672 0x92c002401d8046 0x16a003c0070046 0x1c174802b04ce) (w 0x8c1bc800505d6 0x1cba00fc9f9000f 0x11642a28b6710fe 0x99c20b8027020a)) (q (w 0x145a48b4313da 0x6400f82eb0046 0x740038255171e 0x1e00388010006) (w 0x167c1288ba513f1 0xabc14d82d10b5a 0x5b406c805d009e 0xa440fb816b00a6))) (q (q (w 0x5cc01b80090266 0x8c003800f0592 0xc000800506f2 0x40018423000f) (w 0x1c30580008013 0xa443e400f8006 0xde4007801b13f2 0x20040048003000a)) (q (w 0x4cc199400f8012 0x7440ef81e1055e 0x7642b808b0442 0x6a41778009001e) (w 0x3e0008003000e 0x200400b89630019 0x3600082ef13ba 0x27e405585450241)))) (q (q (q (w 0x3a40078009001a 0x2600180070002 0x6a400484230039 0xc000800705de) (w 0x1e0cd80038176 0x117c2f7884914c1 0xc2c0f683128013 0xa2400080030dfa)) (q (w 0xa24001400d8006 0x27b400485da801f 0x14175800d13d6 0xc60f82550032) (w 0x3c5f98007001e 0x6c4004009801a 0x240018007183e 0x1c52489ec8013))) (q (q (w 0x3bc00940098012 0x14338868b0cee 0x3e0018c1f05f6 0x4e5048c8b13d9) (w 0x2124007892b026d 0xde422c8b670bde 0x27b460f82550032 0x4c00182eb1686)) (q (w 0x28240068b4900c6 0xc1448005000e 0x7842758882801f 0xb6404581df03ba) (w 0x2400781a700ee 0x1e0018001000e 0x3a41de82470625 0x4001800703da)))))) (q (q (q (w 0x27cc30d839a8013 0x12cc56783c906ce 0x18c4fa8b4304d6 0x28245a484bd047e) (w 0x340cd800506f2 0x241f18c1f037e 0x1600180070002 0x1bf418586ed0099)) (q (w 0x7b4085809d0336 0x6ea004c0010006 0x2600180090336 0x244f980770059) (w 0x66c06b800505de 0xc0008007037e 0xde41f1819b01d6 0xa240008007037e))) (q (q (w 0xe1aa80018006 0x2002c00b0001 0x5400040078022 0x16003800500a2) (w 0xc000870f0225 0x2001c005000e 0x311c6 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4161,(R u1 Z12 1),(R u1 Z12 1)⟩,Z950,(R u98 Z2160 98),Z3823⟩,⟨Z333,Z1216,Z2488,Z3949⟩,⟨Z551,Z1447,(R u123 Z2941 123),Z4026⟩,⟨Z784,(R u40 (R u34 Z1811 34) 40),Z3460,Z4094⟩⟩,⟨⟨(R u65 Z115 65),Z1021,Z2236,Z3896⟩,⟨Z387,Z1262,(R (R Z2616 u55 55) u59 59),Z3966⟩,⟨Z621,(R u94 Z1535 94),(R u127 (R u123 Z3055 123) 127),Z4042⟩,⟨Z806,(R u98 Z1936 98),Z3543,Z4111⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1109 82),Z2269,Z3914⟩,⟨(R u65 Z437 65),(R u94 (R u82 Z1331 82) 94),Z2692,Z3982⟩,⟨Z671,(R u94 Z1646 94),(R u63 (R u61 Z3125 61) 63),Z4059⟩,⟨Z823,(R u40 Z2016 40),Z3620,(R Z4127 u109 109)⟩⟩,⟨⟨Z306,Z1182,Z2367,Z3931⟩,⟨Z519,Z1401,Z2794,Z4009⟩,⟨Z752,(R u98 Z1739 98),Z3318,Z4075⟩,⟨(R u82 Z903 82),(R Z2112 u109 109),Z3722,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z2172,Z3848⟩,⟨Z340,Z1223,Z2538,Z3954⟩,⟨Z562,(R u94 Z1478 94),Z2965,Z4030⟩,⟨Z788,(R u98 Z1839 98),Z3467,Z4098⟩⟩,⟨⟨(R u65 Z127 65),Z1053,Z2250,Z3901⟩,⟨(R Z403 u104 104),Z1280,Z2630,Z3970⟩,⟨Z632,(R u94 Z1540 94),(R u127 (R u123 Z3062 123) 127),Z4046⟩,⟨Z810,(R u98 Z1949 98),Z3572,Z4115⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),(R u61 Z2293 61),Z3918⟩,⟨(R u65 Z447 65),Z1349,Z2732,Z3988⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3135 61) 63),Z4063⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2021 40),Z3642,(R Z4131 u109 109)⟩⟩,⟨⟨Z314,Z1191,Z2374,Z3936⟩,⟨Z524,Z1413,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨(R Z772 u111 111),Z1763,Z3325,Z4079⟩,⟨(R u82 Z910 82),(R u34 Z2126 34),Z3760,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z998 82),(R (R Z2196 u47 47) u59 59),Z3860⟩,⟨Z344,Z1227,(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),Z2997,Z4034⟩,⟨Z792,Z1877,Z3496,Z4102⟩⟩,⟨⟨(R Z164 u2 2),Z1065,Z2256,Z3905⟩,⟨(R u1 Z411 1),(R u18 Z1296 18),Z2647,Z3974⟩,⟨Z646,(R u94 Z1546 94),Z3091,Z4050⟩,⟨Z814,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3579,Z4119⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),Z2330,Z3923⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),Z3995⟩,⟨Z706,(R u98 (R u65 Z1692 65) 98),(R u63 (R u61 Z3139 61) 63),Z4067⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2030 40),Z3683,Z4135⟩⟩,⟨⟨Z318,Z1200,Z2435,Z3940⟩,⟨Z532,Z1432,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4018⟩,⟨(R (R Z776 u95 95) u111 111),Z1779,Z3335,(R Z4083 u109 109)⟩,⟨Z917,(R u34 Z2137 34),Z3765,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1008 82),Z2230,Z3866⟩,⟨Z348,Z1234,(R u98 (R u82 Z2587 82) 98),Z3962⟩,⟨Z617,(R u94 Z1530 94),(R u127 (R u123 Z3045 123) 127),Z4038⟩,⟨Z796,(R Z1903 u109 109),Z3524,Z4107⟩⟩,⟨⟨Z185,Z1075,Z2265,Z3909⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2679,Z3978⟩,⟨Z656,(R (R (R Z1629 u30 30) u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z4054⟩,⟨Z819,(R (R Z2010 u111 111) u119 119),Z3616,Z4123⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),Z2339,Z3927⟩,⟨Z512,Z1394,Z2782,Z3999⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1730 98),(R u94 Z3221 94),Z4071⟩,⟨(R u18 Z894 18),Z2076,Z3706,Z4139⟩⟩,⟨⟨Z329,Z1212,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3945⟩,⟨Z544,Z1442,(R u61 Z2919 61),Z4022⟩,⟨Z780,Z1796,Z3385,Z4090⟩,⟨Z938,(R u98 Z2152 98),Z3787,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4162,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R u98 Z2161 98),Z3828⟩,⟨Z334,Z1217,Z2513,Z3950⟩,⟨Z555,(R u61 Z1465 61),(R u123 Z2952 123),Z4027⟩,⟨Z785,(R u98 Z1827 98),Z3463,Z4095⟩⟩,⟨⟨(R u65 Z117 65),Z1023,Z2240,Z3897⟩,⟨Z400,Z1268,(R (R Z2619 u55 55) u59 59),Z3967⟩,⟨Z622,(R u94 Z1536 94),(R u127 (R u123 Z3056 123) 127),Z4043⟩,⟨Z807,(R u98 Z1937 98),Z3559,Z4112⟩⟩,⟨⟨(R u1 Z206 1),(R u94 (R u82 Z1113 82) 94),Z2273,Z3915⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1332 82) 94),Z2697,Z3984⟩,⟨(R Z694 u30 30),(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3126 61) 63),Z4060⟩,⟨Z824,(R u40 Z2017 40),Z3632,(R Z4128 u109 109)⟩⟩,⟨⟨Z308,Z1184,Z2369,Z3932⟩,⟨Z520,Z1402,Z2802,Z4010⟩,⟨Z755,(R u98 Z1740 98),Z3321,Z4076⟩,⟨(R u82 Z906 82),Z2117,Z3724,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R (R Z2191 u47 47) u59 59),Z3849⟩,⟨Z341,Z1224,Z2539,Z3955⟩,⟨Z565,(R u94 Z1479 94),Z2977,Z4031⟩,⟨Z789,(R u98 Z1840 98),Z3488,Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1058,Z2252,Z3902⟩,⟨(R Z404 u104 104),Z1282,(R u123 Z2634 123),(R Z3971 u109 109)⟩,⟨Z633,(R u94 Z1541 94),(R u127 (R u123 Z3063 123) 127),Z4047⟩,⟨Z811,(R u98 Z1950 98),Z3575,Z4116⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u61 Z2295 61),Z3919⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2745,Z3991⟩,⟨(R u94 Z703 94),(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3136 61) 63),Z4064⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2025 40),Z3649,(R Z4132 u109 109)⟩⟩,⟨⟨Z315,Z1192,Z2375,Z3937⟩,⟨Z528,Z1423,Z2898,Z4015⟩,⟨(R (R Z773 u95 95) u111 111),Z1768,Z3327,Z4080⟩,⟨(R u82 Z912 82),(R u34 Z2131 34),Z3762,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z999 82),Z2223,Z3861⟩,⟨Z345,Z1228,(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨Z613,(R u94 Z1527 94),Z2998,Z4035⟩,⟨Z793,Z1881,Z3505,Z4103⟩⟩,⟨⟨Z173,Z1069,Z2257,Z3906⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),Z2652,Z3975⟩,⟨Z647,(R u94 Z1552 94),(R (R Z3092 u59 59) u64 64),Z4051⟩,⟨Z815,(R (R Z2006 u104 104) u111 111),Z3613,Z4120⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),Z2331,Z3924⟩,⟨Z497,(R u123 Z1371 123),(R (R Z2752 u119 119) u125 125),Z3996⟩,⟨(R u94 Z714 94),(R u98 (R u65 Z1694 65) 98),(R u63 (R u61 Z3140 61) 63),Z4068⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2031 40),Z3684,Z4136⟩⟩,⟨⟨Z320,Z1202,(R u40 Z2446 40),Z3942⟩,⟨Z539,Z1437,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4019⟩,⟨Z777,Z1789,Z3337,(R Z4084 u109 109)⟩,⟨Z922,(R u98 Z2145 98),Z3773,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1009 82),Z2231,Z3875⟩,⟨Z349,Z1235,Z2594,Z3963⟩,⟨Z618,(R u94 Z1532 94),(R u127 (R u123 Z3049 123) 127),Z4039⟩,⟨Z797,Z1905,Z3536,Z4108⟩⟩,⟨⟨Z186,(R u18 Z1077 18),Z2266,Z3911⟩,⟨(R u1 Z423 1),(R u94 (R u82 Z1319 82) 94),Z2680,Z3979⟩,⟨Z658,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u123 Z3099 123),(R Z4055 u109 109)⟩,⟨Z820,(R u40 Z2013 40),Z3617,(R Z4124 u109 109)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),Z2341,Z3928⟩,⟨Z513,Z1395,Z2787,Z4000⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1731 98),(R u94 Z3223 94),Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,Z3716,Z4140⟩⟩,⟨⟨Z330,Z1213,(R (R Z2484 u111 111) u128 128),Z3946⟩,⟨Z545,Z1443,(R u61 Z2930 61),Z4023⟩,⟨Z781,Z1799,Z3434,Z4091⟩,⟨Z940,(R u98 Z2154 98),Z3789,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R u98 Z2163 98),Z3829⟩,⟨Z335,Z1218,Z2525,(R Z3951 u109 109)⟩,⟨Z556,(R u61 Z1466 61),(R u123 Z2953 123),Z4028⟩,⟨Z786,(R u98 Z1828 98),Z3464,Z4096⟩⟩,⟨⟨(R u65 Z125 65),Z1048,Z2241,Z3899⟩,⟨(R Z401 u104 104),Z1273,(R (R Z2620 u55 55) u59 59),Z3968⟩,⟨Z628,(R u94 Z1538 94),(R u127 (R u123 Z3057 123) 127),Z4044⟩,⟨Z808,(R u98 Z1938 98),Z3560,Z4113⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1114 82),(R u61 Z2282 61),Z3916⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2700,Z3986⟩,⟨(R Z695 u30 30),Z1659,(R u63 (R u61 Z3127 61) 63),Z4061⟩,⟨Z829,(R u40 Z2019 40),Z3639,(R Z4129 u109 109)⟩⟩,⟨⟨Z309,Z1187,Z2370,Z3934⟩,⟨Z521,Z1404,Z2805,Z4011⟩,⟨Z761,(R u98 (R Z1745 u66 66) 98),Z3323,Z4077⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3756,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3854⟩,⟨Z342,Z1225,(R u34 (R u18 Z2551 18) 34),Z3956⟩,⟨Z588,(R u94 Z1481 94),Z2990,Z4032⟩,⟨Z790,(R u98 Z1841 98),Z3491,Z4100⟩⟩,⟨⟨(R u65 Z129 65),Z1063,Z2254,Z3903⟩,⟨(R Z405 u104 104),Z1285,(R u123 Z2635 123),Z3972⟩,⟨Z634,(R u94 Z1542 94),(R u123 Z3068 123),Z4048⟩,⟨Z812,Z1958,Z3577,Z4117⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1151 u31 31) u55 55),(R u61 Z2296 61),Z3921⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z3992⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3137 61) 63),Z4065⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2027 40),Z3670,Z4133⟩⟩,⟨⟨Z316,Z1197,(R Z2377 u109 109),Z3938⟩,⟨Z529,Z1426,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4016⟩,⟨(R (R Z774 u95 95) u111 111),Z1769,Z3328,Z4081⟩,⟨(R u82 Z914 82),(R u34 Z2132 34),Z3763,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1000 82),Z2226,Z3863⟩,⟨Z346,Z1229,(R u98 (R u82 Z2583 82) 98),Z3960⟩,⟨Z615,(R u94 Z1528 94),Z3003,Z4036⟩,⟨Z794,Z1894,Z3506,(R Z4104 u109 109)⟩⟩,⟨⟨Z175,Z1070,Z2261,Z3907⟩,⟨(R u1 Z415 1),(R u18 Z1303 18),Z2664,Z3976⟩,⟨Z650,Z1606,(R (R Z3093 u59 59) u64 64),Z4052⟩,⟨Z816,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3614,Z4121⟩⟩,⟨⟨(R u65 Z238 65),Z1158,Z2332,Z3925⟩,⟨Z501,(R u123 Z1383 123),Z2753,(R Z3997 u109 109)⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),Z3177,(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3686,Z4137⟩⟩,⟨⟨Z322,Z1210,(R u40 Z2450 40),Z3943⟩,⟨Z541,Z1438,Z2912,Z4020⟩,⟨Z778,Z1790,Z3339,Z4085⟩,⟨Z934,(R u98 Z2148 98),Z3774,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1010 82),Z2233,Z3881⟩,⟨Z353,Z1247,Z2604,Z3964⟩,⟨Z619,(R u94 Z1533 94),(R u127 (R u123 Z3050 123) 127),(R Z4040 u109 109)⟩,⟨Z804,(R u40 (R u34 Z1917 34) 40),Z3539,Z4109⟩⟩,⟨⟨Z187,(R u82 Z1103 82),Z2267,Z3912⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2690,Z3980⟩,⟨(R Z666 u109 109),(R (R Z1631 u31 31) u64 64),(R u123 Z3100 123),Z4056⟩,⟨Z821,(R u40 Z2014 40),Z3618,(R Z4125 u109 109)⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),Z2343,Z3929⟩,⟨Z515,Z1397,Z2788,Z4006⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),Z4073⟩,⟨(R u82 Z901 82),Z2089,Z3719,Z4141⟩⟩,⟨⟨Z331,Z1214,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3947⟩,⟨Z546,Z1444,(R u61 Z2931 61),(R Z4024 u109 109)⟩,⟨Z782,(R u40 (R u34 Z1800 34) 40),Z3439,Z4092⟩,⟨Z948,(R u98 Z2157 98),Z3791,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,Z2170,Z3830⟩,⟨Z336,Z1222,Z2537,Z3952⟩,⟨Z557,(R u61 Z1467 61),(R Z2963 u125 125),Z4029⟩,⟨Z787,(R u98 Z1829 98),Z3465,Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1051,Z2242,Z3900⟩,⟨(R Z402 u104 104),Z1274,(R u123 Z2622 123),Z3969⟩,⟨Z630,(R u94 Z1539 94),(R u127 (R u123 Z3061 123) 127),Z4045⟩,⟨Z809,(R u98 Z1948 98),Z3561,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R u94 (R u82 Z1120 82) 94),(R u61 Z2286 61),Z3917⟩,⟨(R u65 Z446 65),Z1341,(R u61 Z2705 61),Z3987⟩,⟨(R u94 Z700 94),(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3128 61) 63),Z4062⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2020 40),Z3641,(R Z4130 u109 109)⟩⟩,⟨⟨Z310,Z1190,Z2371,Z3935⟩,⟨Z522,Z1406,Z2859,Z4012⟩,⟨(R Z771 u95 95),Z1746,Z3324,Z4078⟩,⟨(R u82 Z909 82),(R u34 Z2125 34),Z3758,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z997 82),(R (R Z2195 u47 47) u59 59),Z3858⟩,⟨Z343,Z1226,(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨Z590,Z1490,Z2992,Z4033⟩,⟨Z791,(R Z1850 u104 104),Z3493,Z4101⟩⟩,⟨⟨(R u65 Z130 65),Z1064,Z2255,Z3904⟩,⟨(R u1 Z408 1),(R u18 Z1290 18),(R Z2643 u119 119),Z3973⟩,⟨Z645,(R u94 Z1545 94),Z3071,Z4049⟩,⟨Z813,(R (R Z1984 u47 47) u55 55),Z3578,Z4118⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),Z2329,Z3922⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z3994⟩,⟨(R u94 Z705 94),(R u98 (R u65 Z1689 65) 98),(R u63 (R u61 Z3138 61) 63),Z4066⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2028 40),Z3680,Z4134⟩⟩,⟨⟨Z317,Z1199,(R Z2380 u109 109),Z3939⟩,⟨Z531,Z1428,(R (R Z2907 u119 119) u128 128),Z4017⟩,⟨(R (R Z775 u95 95) u111 111),Z1778,Z3333,Z4082⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2134 34),Z3764,Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1007 82),Z2229,Z3864⟩,⟨Z347,Z1230,(R u98 (R u82 Z2586 82) 98),Z3961⟩,⟨Z616,(R u94 Z1529 94),Z3015,Z4037⟩,⟨Z795,(R Z1900 u109 109),Z3521,Z4105⟩⟩,⟨⟨Z184,Z1072,Z2262,(R Z3908 u109 109)⟩,⟨(R u1 Z417 1),(R u18 Z1308 18),Z2678,Z3977⟩,⟨Z652,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4053⟩,⟨Z818,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3615,Z4122⟩⟩,⟨⟨(R u65 Z239 65),(R Z1176 u95 95),Z2333,Z3926⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),Z2781,(R Z3998 u109 109)⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R u61 Z3183 61),Z4070⟩,⟨(R u18 Z891 18),Z2065,Z3688,Z4138⟩⟩,⟨⟨Z328,Z1211,(R (R Z2458 u47 47) u64 64),Z3944⟩,⟨Z543,Z1440,(R u61 Z2918 61),Z4021⟩,⟨Z779,Z1791,Z3355,Z4086⟩,⟨Z935,(R u98 Z2151 98),Z3784,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1011 82),Z2235,Z3895⟩,⟨Z384,Z1260,(R (R Z2615 u55 55) u59 59),Z3965⟩,⟨Z620,(R u94 Z1534 94),(R u127 (R u123 Z3051 123) 127),Z4041⟩,⟨Z805,(R u40 (R u34 Z1918 34) 40),Z3540,Z4110⟩⟩,⟨⟨(R Z190 u66 66),(R u94 (R u82 Z1107 82) 94),Z2268,Z3913⟩,⟨(R u1 Z426 1),(R u94 (R u82 Z1325 82) 94),Z2691,Z3981⟩,⟨(R Z669 u109 109),(R (R Z1632 u30 30) u64 64),(R Z3123 u128 128),Z4058⟩,⟨Z822,(R u40 Z2015 40),Z3619,(R Z4126 u109 109)⟩⟩,⟨⟨Z303,(R (R Z1181 u95 95) u119 119),Z2345,(R Z3930 u109 109)⟩,⟨Z518,Z1400,Z2793,Z4008⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),Z3317,Z4074⟩,⟨(R u82 Z902 82),Z2100,Z3721,Z4142⟩⟩,⟨⟨Z332,Z1215,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3948⟩,⟨Z550,Z1445,(R u123 Z2940 123),Z4025⟩,⟨Z783,(R u40 (R u34 Z1810 34) 40),Z3452,Z4093⟩,⟨Z949,(R u98 Z2158 98),Z3792,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
