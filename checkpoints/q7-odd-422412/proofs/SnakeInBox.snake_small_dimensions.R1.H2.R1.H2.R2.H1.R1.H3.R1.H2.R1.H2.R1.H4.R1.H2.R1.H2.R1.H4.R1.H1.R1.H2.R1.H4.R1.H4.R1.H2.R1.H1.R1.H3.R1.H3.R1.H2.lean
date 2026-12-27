import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2575936 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9664692240) (lf 548875) (lf 548875)) (lf 30239724216359) (lf 98530627489893313900199942) (lf 9150666052579048063144)) (node (node (lf 3154370567) (lf 12483584058) (lf 3154370567) (lf 3154370567)) (lf 15906250925) (lf 1504246261309063238) (lf 1117027414004498644)) (node (node (lf 100615985488019) (lf 133053390143546) (lf 100615985488019) (lf 100615985488019)) (lf 4094074901) (lf 1540279456911474758) (lf 3440927)) (node (node (lf 1318945) (lf 16107044965) (lf 1318945) (lf 1318945)) (lf 12617998514) (lf 123709890863261) (lf 3318163))) (node (node (node (lf 581639) (lf 131951596797976) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 8486466154191170060422) (lf 62129722712109)) (node (node (lf 936845490254913672) (lf 16107462768) (lf 936845490254913672) (lf 936845490254913672)) (lf 62125695688749) (lf 123709085573325) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210772) (lf 13826023502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828646) (lf 66526963769431) (lf 3440943)) (node (node (lf 53330676293661) (lf 133057014022256) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 1013430876934635680) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 10469810204) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 14564270217) (lf 1657386792527724592)) (node (node (lf 945853788350218387) (lf 126455514972206) (lf 945853788350218387) (lf 945853788350218387)) (lf 132504104607919) (lf 8855446076609772716176) (lf 68726792364093)) (node (node (lf 7969822190145161576596) (lf 16644595832) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 123709622509721) (lf 3408193)) (node (lf 106113677893785) (lf 12953559225) (lf 1892455) (lf 3252619))) (node (node (node (lf 95118293049483) (lf 113260301500446) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 6241755211) (lf 134706483716275)) (node (node (lf 30238247673863) (lf 128655075131446) (lf 30238247673863) (lf 30238247673863)) (lf 102816485367955) (lf 5973385299) (lf 3326211)) (node (node (lf 121508719730837) (lf 126458199326806) (lf 121508719730837) (lf 121508719730837)) (lf 136901614297257) (lf 1802450) (lf 3244363)) (node (lf 1466531) (lf 696393) (lf 66528037642343) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 127007486189767) (lf 59930565173323)) (node (node (lf 9961448981879765155846) (lf 1335363) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 8707709976289488486540) (lf 13960339654) (lf 2039929)) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (lf 12416622771) (lf 119311441748167) (lf 3178789)) (node (node (lf 53328528793629) (lf 16644874360) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026805) (lf 53332555800609) (lf 3473761))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 7047028807) (lf 110016824868412175078228012)) (node (node (lf 1812111379) (lf 1015843) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 132505178595529) (lf 942187)) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957927) (lf 66526963769429) (lf 3277107)) (node (node (lf 53330676293649) (lf 16241361010) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138589) (lf 133606435250403) (lf 3342697))) (node (node (node (lf 900812294115631238) (lf 131951865233436) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 12175328511995280900106) (lf 16175177937)) (node (node (lf 10182981059645553156114) (lf 136351119769646) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751733905) (lf 14430150867) (lf 2040001)) (node (node (lf 17044376608787) (lf 123159127523406) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 123709622493337) (lf 3522881)) (node (lf 123708011454621) (lf 12953526433) (lf 1612345848116297798) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 15369224222) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 14027432139) (lf 134156727894194)) (node (node (lf 30238650327047) (lf 12214829110) (lf 30238650327047) (lf 30238650327047)) (lf 133603213631667) (lf 7852499029) (lf 3514795)) (node (node (lf 990895282853224588) (lf 136353804124246) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115288604825) (lf 1810525) (lf 3440975)) (node (lf 10773348927599370633250) (lf 1679555) (lf 66527500754985) (lf 105562780467216)))) (node (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (lf 127005338443943) (lf 127007083520135) (lf 130307900137643)) (node (node (lf 97316510998665) (lf 14362001443) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 62127843434573) (lf 1693419988130136120)) (node (node (lf 7895918115861830975622) (lf 15369502784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685090997) (lf 118761685926086) (lf 3309861)) (node (node (lf 35736342749201) (lf 131956831289446) (lf 35736342749201) (lf 35736342749201)) (lf 68723570860061) (lf 1585320401054597152) (lf 3162467))) (node (node (node (lf 891803995751907463) (lf 100066027552796) (lf 891803995751907463) (lf 891803995751907463)) (lf 7046832169) (lf 7047028745) (lf 1067481769849749676)) (node (node (lf 3422773267) (lf 105564793733166) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 132505178595473) (lf 8389566573)) (node (node (lf 119309428007063) (lf 15436636262) (lf 119309428007063) (lf 119309428007063)) (lf 101167352135846) (lf 53332287234073) (lf 3359031)) (node (lf 123705863954589) (lf 864795044384964764) (lf 827491) (lf 3375473))) (node (node (node (lf 352267) (lf 10603487262) (lf 352267) (lf 352267)) (lf 96218878664843) (lf 15772262603) (lf 16174948529)) (node (node (lf 117108525703317) (lf 12214362166) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827363070096) (lf 14295916691) (lf 136355549806784)) (node (node (lf 32437673615371) (lf 128656685744206) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023577) (lf 136903761928345) (lf 3227973)) (node (lf 8265006124671624773784) (lf 581699) (lf 128108608643271) (lf 3219847))) (node (node (node (lf 2080514059) (lf 133051511095326) (lf 2080514059) (lf 2080514059)) (lf 7315267629) (lf 14832771277) (lf 68727597867123)) (node (node (lf 100615582834835) (lf 113262180548666) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 14295916693) (lf 3178773)) (node (node (lf 2080595991) (lf 128657893703776) (lf 2080595991) (lf 2080595991)) (lf 9150418326558640242840) (lf 53332555702301) (lf 3277139)) (node (lf 1417385) (lf 1876169) (lf 108807751456828358694338600) (lf 117657408552976)))) (node (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 127008023044231) (lf 129758144315562)) (node (node (lf 792721505079361672) (lf 15436374118) (lf 792721505079361672) (lf 792721505079361672)) (lf 11812593830) (lf 62127843434513) (lf 16712114361)) (node (node (lf 7896026205551422750854) (lf 133053792796736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443220149) (lf 1777753) (lf 3244331)) (node (node (lf 35736342732825) (lf 131957099724906) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 15101305041) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 13087506460) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 13490512009) (lf 62129722499121)) (node (node (lf 14161191059) (lf 117659421818926) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 132505178546321) (lf 8389500989)) (node (node (lf 119309428007061) (lf 16107724912) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 136903762043093) (lf 3522871)) (node (lf 106113677910161) (lf 1441187618913452064) (lf 1876195) (lf 3506545))) (node (node (node (lf 13624500363) (lf 102265185058846) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 129206509461643) (lf 64329148424243)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 92487031319405306755432466) (lf 133605092909203) (lf 3227907)) (node (node (lf 121506840682645) (lf 13825441870) (lf 121506840682645) (lf 121506840682645)) (lf 106115288719529) (lf 9150593986187843141784) (lf 3211591)) (node (lf 417827) (lf 1630403) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 5301985297) (lf 11678277678) (lf 5301985297) (lf 5301985297)) (lf 11611234445) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 118208171548823) (lf 15369453626) (lf 118208171548823) (lf 118208171548823)) (lf 3825639475) (lf 16443482325) (lf 3244315)) (node (node (lf 10738720918) (lf 15033401440) (lf 10738720918) (lf 10738720918)) (lf 4094124059) (lf 15101304989) (lf 3424599)) (node (lf 1876141) (lf 1026937276964864194) (lf 132506789404841) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 98531217785703672605851654) (lf 8855486620552901755048)) (node (node (lf 5301854215) (lf 12885426211) (lf 5301854215) (lf 5301854215)) (lf 12684992653) (lf 114363102478534) (lf 1117027414004498612)) (node (node (lf 118208171532435) (lf 136351925076026) (lf 118208171532435) (lf 118208171532435)) (lf 7852236853) (lf 1540279456911474710) (lf 3473695)) (node (node (lf 18144022470681) (lf 16108003440) (lf 18144022470681) (lf 18144022470681)) (lf 12617998506) (lf 1008927826794610844) (lf 3375457))) (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 8486322024707362447522) (lf 1646665) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 16241279011) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 132505178595533) (lf 1024115)) (node (node (lf 84628054252200188107210760) (lf 14362001475) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828630) (lf 53332287348761) (lf 3506479)) (node (node (lf 35736342700049) (lf 136355548954736) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 1859683) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 15369207836) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 15638012041) (lf 1657386792259289136)) (node (node (lf 15944596496403) (lf 128654538260526) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 1728595) (lf 14020088509751603462204)) (node (node (lf 7969822186296669536392) (lf 1015875) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 136903762043081) (lf 3440961)) (node (lf 123705863938201) (lf 12953559217) (lf 57731273482311) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 117658348077086) (lf 112710479093899) (lf 112710479093899)) (lf 6862972516324592599178) (lf 6241787981) (lf 134706483585203)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 133603213615283) (lf 7852433491) (lf 3350935)) (node (node (lf 846764701413179532) (lf 128657222615126) (lf 846764701413179532) (lf 846764701413179532)) (lf 136901614297241) (lf 1802442) (lf 3293515)) (node (lf 1859747) (lf 696397) (lf 62129454243913) (lf 95667175669776)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 113812943986823) (lf 58830516477995)) (node (node (lf 9961593105863934033926) (lf 1597603) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1433647) (lf 13893189830) (lf 66528306077785)) (node (node (lf 118209782210711) (lf 113262583201856) (lf 118209782210711) (lf 118209782210711)) (lf 12685058227) (lf 119311441748119) (lf 3195173)) (node (node (lf 18144022437905) (lf 1015909) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026797) (lf 1585320401323098192) (lf 3490145))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 5973352521) (lf 132507057873101)) (node (node (lf 5570207763) (lf 1335420) (lf 5570207763) (lf 5570207763)) (lf 62125695688721) (lf 114912858284177) (lf 942139)) (node (node (lf 88520954929289) (lf 827459) (lf 88520954929289) (lf 88520954929289)) (lf 101717107957911) (lf 53332287332377) (lf 3309875)) (node (node (lf 88521357631641) (lf 16644014200) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 8634112179769926238370) (lf 3244397))) (node (node (node (lf 900812294652502150) (lf 133051376877596) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 13893214411) (lf 16175177905)) (node (node (lf 86321931657363) (lf 11677958190) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 133605092925651) (lf 1974497)) (node (node (lf 17044376608779) (lf 13825253454) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023605) (lf 136903762026649) (lf 3547567)) (node (lf 106113677861009) (lf 12953460897) (lf 1612345848116297766) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 126454441230366) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 14832738507) (lf 134156727763122)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 14564368595) (lf 3547567)) (node (node (lf 990895282651824268) (lf 14362312790) (lf 990895282651824268) (lf 990895282651824268)) (lf 136902151184537) (lf 68725987057749) (lf 3457359)) (node (lf 1384611) (lf 1745091) (lf 66528037642313) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 127008023109831) (lf 129207851638955)) (node (node (lf 114908697043081) (lf 14362632278) (lf 114908697043081) (lf 114908697043081)) (lf 96768768688294) (lf 53331750412361) (lf 1693419987324829752)) (node (node (lf 7896026205551489900690) (lf 126456722931776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416622741) (lf 118761685926038) (lf 3326245)) (node (node (lf 53328528793617) (lf 133056342933606) (lf 53328528793617) (lf 53328528793617)) (lf 35738221977629) (lf 12986944727638820388896) (lf 3260771))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 14027399367) (lf 1080994217999302828)) (node (node (lf 5570256915) (lf 11677491246) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 123709085556881) (lf 8389566557)) (node (node (lf 119307817394325) (lf 15704342595) (lf 119307817394325) (lf 119307817394325)) (lf 101167352135830) (lf 66526963769369) (lf 3424567)) (node (lf 88521357598865) (lf 1581121) (lf 860261) (lf 3441009))) (node (node (node (lf 614411) (lf 10940039198) (lf 614411) (lf 614411)) (lf 129204361732267) (lf 13758980235) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 13087719478) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 133604958691475) (lf 3162371)) (node (node (lf 10404224881745549475850) (lf 131955220676686) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 106115288719541) (lf 9150593986187843240136) (lf 3260741)) (node (lf 8265006124671490523280) (lf 614467) (lf 128108608643239) (lf 3342715))) (node (node (node (lf 2080514055) (lf 136350046027806) (lf 2080514055) (lf 2080514055)) (lf 7315365933) (lf 15906513101) (lf 66528306159669)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 14832836821) (lf 3424537)) (node (node (lf 1288047087694594070) (lf 131956428636256) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 9150449853405299277976) (lf 68725987057693) (lf 3293523)) (node (lf 1482921) (lf 1745101) (lf 108807751488355205353373736) (lf 123154966773776)))) (node (node (node (node (lf 73735) (lf 15369175064) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 8486466157489772093634) (lf 129207784521898)) (node (node (lf 936836693155217544) (lf 15704342563) (lf 936836693155217544) (lf 936836693155217544)) (lf 11745444006) (lf 62128917192781) (lf 16712016089)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 16443154581) (lf 53332287348821) (lf 3309867)) (node (node (lf 53328528777241) (lf 133056611369066) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 15101304993) (lf 3424615))) (node (node (node (lf 110510650499207) (lf 113260167282716) (lf 110510650499207) (lf 110510650499207)) (lf 12416589993) (lf 14564335817) (lf 62129454063665)) (node (node (lf 12013723795) (lf 123156980039726) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 132506252353681) (lf 8389369917)) (node (node (lf 119309428007049) (lf 16241279043) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558581) (lf 119311441764505) (lf 3277117)) (node (lf 123705863954577) (lf 1441187618913386528) (lf 1908965) (lf 3539313))) (node (node (node (lf 111062084059275) (lf 105563719991326) (lf 111062084059275) (lf 111062084059275)) (lf 102816082649227) (lf 15772246155) (lf 7718199347)) (node (node (lf 30238247673875) (lf 12214640694) (lf 30238247673875) (lf 30238247673875)) (lf 102816619602099) (lf 16309182611) (lf 3260675)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719513) (lf 9150593986187708924056) (lf 3227975)) (node (lf 811043) (lf 1663171) (lf 127558852591782) (lf 83572547584016))) (node (node (node (lf 3154370571) (lf 12214255651) (lf 3154370571) (lf 3154370571)) (lf 15906218155) (lf 15906480269) (lf 136905641320661)) (node (node (lf 100615582834823) (lf 126456320278586) (lf 100615582834823) (lf 100615582834823)) (lf 7852171315) (lf 14832803989) (lf 3326235)) (node (node (lf 1310879) (lf 15436914790) (lf 1310879) (lf 1310879)) (lf 3959840795) (lf 14832803997) (lf 3473751)) (node (lf 1876149) (lf 1630279) (lf 136904835915977) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 98531217821732469624815622) (lf 9150666052578913616040)) (node (node (lf 5301985287) (lf 12886237248) (lf 5301985287) (lf 5301985287)) (lf 15906349229) (lf 114363102478534) (lf 1103514964915290292)) (node (node (lf 118209782145171) (lf 12483264570) (lf 118209782145171) (lf 118209782145171)) (lf 7852171285) (lf 1540279456911376406) (lf 3490079)) (node (node (lf 18144022470673) (lf 16241279077) (lf 18144022470673) (lf 18144022470673)) (lf 12550815914) (lf 1843297) (lf 3408225))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 8486285992611741450374) (lf 5436416071) (lf 68727060930605)) (node (node (lf 1204243) (lf 16241680498) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 114912858316945) (lf 1024107)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 1396146674501730326) (lf 66526426882121) (lf 3522863)) (node (node (lf 53328528744465) (lf 16107143280) (lf 53328528744465) (lf 53328528744465)) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 8560262142083443769480) (lf 13577312604388730732592)) (node (node (lf 29139004497941) (lf 131953073193006) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 47834460741651) (lf 2040049)) (node (node (lf 7969822190145161576584) (lf 1597564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 119311441666201) (lf 3473729)) (node (lf 106113677893777) (lf 12953559201) (lf 57731273482279) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 7315529805) (lf 133605898215603)) (node (node (lf 30238650327059) (lf 133053121708086) (lf 30238650327059) (lf 30238650327059)) (lf 133602810945683) (lf 5704933397) (lf 3449251)) (node (node (lf 990879889489035404) (lf 131955757547606) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115288703129) (lf 14765670602) (lf 3342667)) (node (lf 434217) (lf 11953940565911115726914) (lf 62129454243881) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 127008023060679) (lf 130307900334283)) (node (node (lf 1187857) (lf 13825064995) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1712209) (lf 1693419988130267224)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 12148170901) (lf 119311441649815) (lf 3227941)) (node (node (lf 35736342749209) (lf 1876092) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 1585320401323098144) (lf 3514795))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 7047094345) (lf 132507057873069)) (node (node (lf 3422740499) (lf 100067235512366) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 132506252353743) (lf 876603)) (node (node (lf 119307817394327) (lf 1876163) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 66526426865689) (lf 3326259)) (node (lf 88521357631633) (lf 864795044787683500) (lf 8929260084949279064226) (lf 3309933))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 129206509478091) (lf 16175145169)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 118211795902611) (lf 1974465)) (node (node (lf 32437673631771) (lf 15369617486) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 136904298930377) (lf 3178821)) (node (lf 123705863905425) (lf 869298094524989600) (lf 1612345848116068390) (lf 3162491))) (node (node (node (lf 918828891648401546) (lf 128653464518686) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 15906480331) (lf 133605831098546)) (node (node (lf 47832446984199) (lf 12482797626) (lf 47832446984199) (lf 47832446984199)) (lf 133603213598867) (lf 14832804051) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 15369764960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614182553) (lf 53332555767837) (lf 3490127)) (node (lf 1417379) (lf 1679561) (lf 66528037642281) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 113259898847256) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 118211393151111) (lf 129758144512202)) (node (node (lf 114910844559501) (lf 15033720928) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688294) (lf 62128917192783) (lf 16712114409)) (node (node (lf 7896026202252887867526) (lf 128655746220096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443187381) (lf 118761685827734) (lf 3309863)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 15101305049) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 14564270279) (lf 1974385)) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 132505178579089) (lf 8389566525)) (node (node (lf 101715094446217) (lf 15705071722) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 66526426767385) (lf 3473719)) (node (lf 106113677910169) (lf 35738222010417) (lf 893029) (lf 3457393))) (node (node (node (lf 11476770955) (lf 95668115193886) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 15772278987) (lf 1990771)) (node (node (lf 954862087519248530) (lf 113261912113206) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439150206995) (lf 16309215443) (lf 3187075)) (node (node (lf 1286173) (lf 133054732320846) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 8265118743802991411352) (lf 3293509)) (node (lf 319523) (lf 680003) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 3154370577) (lf 10604216350) (lf 3154370577) (lf 3154370577)) (lf 11879686315) (lf 14027432077) (lf 68727597867093)) (node (node (lf 87421443301511) (lf 123157785346106) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273685835922) (lf 16443449557) (lf 3490073)) (node (node (lf 10738720918) (lf 133055940280416) (lf 10738720918) (lf 10738720918)) (lf 1531963) (lf 15101305045) (lf 3342675)) (node (lf 1876137) (lf 1876173) (lf 136905372803303) (lf 15369109520)))) (node (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 127005338427527) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 936845489248239752) (lf 15704809578) (lf 936845489248239752) (lf 936845489248239752)) (lf 1450033) (lf 62128917192777) (lf 16712016057)) (node (node (lf 48930482233367) (lf 12885917760) (lf 48930482233367) (lf 48930482233367)) (lf 9002857885867424759956) (lf 66526426882133) (lf 3326251)) (node (node (lf 35736342732817) (lf 136355146301546) (lf 35736342732817) (lf 35736342732817)) (lf 95509714816837451367415836) (lf 15101272273) (lf 3457383))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 15638077641) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 11677769774) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 8855446076609906966728) (lf 68727329366077)) (node (node (lf 6789122479188201341064) (lf 16241942642) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 123709622509769) (lf 3350935)) (node (lf 123708011454623) (lf 1441187618644951072) (lf 1941733) (lf 3277173))) (node (node (node (lf 86321394720907) (lf 10603749406) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 8634004080183119200394) (lf 63228563054643)) (node (node (lf 30238650343447) (lf 15369420854) (lf 30238650343447) (lf 30238650343447)) (lf 100617462112403) (lf 8929188018558074372242) (lf 3285391)) (node (node (lf 103914386137229) (lf 14362124374) (lf 103914386137229) (lf 103914386137229)) (lf 136902151184567) (lf 14832787659) (lf 3293511)) (node (lf 1368227) (lf 1728707) (lf 127008761233574) (lf 85771570872336))) (node (node (node (lf 5301854219) (lf 12215148598) (lf 5301854219) (lf 5301854219)) (lf 12685025453) (lf 1695823) (lf 136905641320629)) (node (node (lf 118207768879239) (lf 128655343566906) (lf 118207768879239) (lf 118207768879239)) (lf 3825639445) (lf 9003002018649834406036) (lf 3522845)) (node (node (lf 10738720918) (lf 15704342629) (lf 10738720918) (lf 10738720918)) (lf 103916399648939) (lf 14832738461) (lf 3490135)) (node (lf 1026919682631073954) (lf 47834058006599) (lf 136904835915945) (lf 133050571571216))))) (node (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 118211393167559) (lf 1925227)) (node (node (lf 5301985311) (lf 548899) (lf 5301985311) (lf 5301985311)) (lf 15906218125) (lf 13960339658) (lf 1117027413064843444)) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (lf 93091568025198314593337364) (lf 1540278906820018198) (lf 3522847)) (node (node (lf 35736342749213) (lf 16242221170) (lf 35736342749213) (lf 35736342749213)) (lf 1548349) (lf 53332555800657) (lf 3440993))) (node (node (node (lf 11208302727) (lf 10201563160) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 5973286983) (lf 110016382146554406048989228)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 123709085573321) (lf 1024059)) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 66526426882073) (lf 3162419)) (node (node (lf 53330676293657) (lf 136355683172466) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3309929))) (node (node (node (lf 110512261243017) (lf 128653330300956) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 1663051) (lf 16175177961)) (node (node (lf 46731190542357) (lf 133052584837166) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 12470512450370236071954) (lf 2040033)) (node (node (lf 7969822190145161560200) (lf 117661569302606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 136903762043033) (lf 3506497)) (node (lf 123705863938193) (lf 12953526449) (lf 57731273252903) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 7315628109) (lf 134156727894226)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 102816619585683) (lf 6241853525) (lf 3482023)) (node (node (lf 990895282853224596) (lf 133055269191766) (lf 990895282853224596) (lf 990895282853224596)) (lf 136901614280857) (lf 1720522) (lf 3359055)) (node (lf 434221) (lf 1646787) (lf 66527500755017) (lf 102264245534736)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 118210990497927) (lf 130307900334251)) (node (node (lf 5436088337) (lf 13825761358) (lf 5436088337) (lf 5436088337)) (lf 1360113478899417126) (lf 53331750412365) (lf 1693419988130267192)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16443154611) (lf 118211661586583) (lf 3260709)) (node (node (lf 53328528793625) (lf 128658296356966) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 1585320401323032608) (lf 3539297))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 7047159881) (lf 130307900154029)) (node (node (lf 5570224147) (lf 102266258800686) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 123709085573265) (lf 1702428836518248506)) (node (node (lf 101715094462601) (lf 15435874371) (lf 101715094462601) (lf 101715094462601)) (lf 100617327796375) (lf 66526963769417) (lf 3391797)) (node (lf 106113677910173) (lf 851282596235411612) (lf 8929278099347788546210) (lf 3285391))) (node (node (node (lf 221195) (lf 10469998620) (lf 221195) (lf 221195)) (lf 102816082665643) (lf 113813212455051) (lf 16175145137)) (node (node (lf 99516339658901) (lf 105565330604086) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 16309199059) (lf 1843393)) (node (node (lf 32437673615379) (lf 126457662455886) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023593) (lf 123709622395033) (lf 3195205)) (node (lf 123708011454609) (lf 1597507) (lf 1612345298024710182) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 131951999451166) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 13758980237) (lf 2007157)) (node (node (lf 87421443301523) (lf 13087752250) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 16443416787) (lf 3293455)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 68725987057741) (lf 3162451)) (node (lf 1482915) (lf 1745097) (lf 108807456308923179341512744) (lf 113259361976336)))) (node (node (node (node (lf 873787397950750854) (lf 117657945423896) (lf 873787397950750854) (lf 873787397950750854)) (lf 127004935774343) (lf 127007486173319) (lf 129758144512170)) (node (node (lf 114910844690577) (lf 1876131) (lf 114910844690577) (lf 114910844690577)) (lf 11812593834) (lf 53331750412305) (lf 16712114393)) (node (node (lf 7896026205551489900678) (lf 131954281152576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685058197) (lf 118211594469526) (lf 3162411)) (node (node (lf 18143888220177) (lf 15436054630) (lf 18143888220177) (lf 18143888220177)) (lf 35738221912093) (lf 123709890961569) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 15638012103) (lf 62129722695729)) (node (node (lf 12013707411) (lf 113261375242286) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 123709085524113) (lf 8389501021)) (node (node (lf 119307280490633) (lf 16107044931) (lf 119307280490633) (lf 119307280490633)) (lf 100617260679318) (lf 123709622509781) (lf 3506487)) (node (lf 123705863954585) (lf 1441187618913452080) (lf 958565) (lf 3482023))) (node (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 13893197963) (lf 7852679219)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 14430134419) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 136353267253326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 9150593986187843240088) (lf 3342661)) (node (lf 352291) (lf 811075) (lf 127558852821190) (lf 3416479))) (node (node (node (lf 5301854225) (lf 11677319203) (lf 5301854225) (lf 5301854225)) (lf 12684992683) (lf 15906611405) (lf 68727597867061)) (node (node (lf 100615985504407) (lf 12483076154) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 14564368533) (lf 3522841)) (node (node (lf 10738720918) (lf 136354475212896) (lf 10738720918) (lf 10738720918)) (lf 4094124083) (lf 15101305037) (lf 3359063)) (node (lf 1482925) (lf 1876181) (lf 132506789404873) (lf 126453501706256)))) (node (node (node (node (lf 319495) (lf 128653061865496) (lf 319495) (lf 319495)) (lf 127005875298439) (lf 8486430125394151096454) (lf 68727060930667)) (node (node (lf 936845490254913676) (lf 16107044899) (lf 936845490254913676) (lf 936845490254913676)) (lf 35737416622125) (lf 62128917192721) (lf 16711884985)) (node (node (lf 84626873552489231146975240) (lf 13825065027) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1499191) (lf 53332287348809) (lf 3359023)) (node (node (lf 53328528777233) (lf 15704490090) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187765) (lf 15101206689) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 123155772080156) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 15638143177) (lf 1657386792527921200)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 106114751783057) (lf 8855378520966094717072) (lf 68727329235005)) (node (node (lf 7969714099905612644488) (lf 16643981379) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 136904298930391) (lf 3375425)) (node (lf 88521223381137) (lf 11806208974138999439392) (lf 2007269) (lf 3309941))) (node (node (node (lf 95117487743115) (lf 13087522846) (lf 95117487743115) (lf 95117487743115)) (lf 129204361715851) (lf 1679437) (lf 134706483716307)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 133602945179827) (lf 1744981) (lf 3293443)) (node (node (lf 121506572181645) (lf 15369683030) (lf 121506572181645) (lf 121506572181645)) (lf 101717107875993) (lf 14765670602) (lf 3162443)) (node (lf 1400995) (lf 1859779) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 5301985291) (lf 12482723875) (lf 5301985291) (lf 5301985291)) (lf 11879686285) (lf 5436465223) (lf 134706483601589)) (node (node (lf 118209782161559) (lf 131953878499386) (lf 118209782161559) (lf 118209782161559)) (lf 7852204085) (lf 1761367) (lf 3359007)) (node (node (lf 1302678) (lf 15705350250) (lf 1302678) (lf 1302678)) (lf 103366643826858) (lf 123709890928797) (lf 3539287)) (node (lf 1368103) (lf 56630687948871) (lf 9150666052579048063176) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ea4d6c4d50a21 0x18a24d7c7f30556 0x22c2232c4650b6a 0x1fa2314c2ab0562) (w 0x18a631487e30552 0xfe24d8c4950901 0x123424349b38876 0x122c2198486936b)) (q (w 0x26e63148642936f 0x1cfc4ddc7d90f31 0x1bfe3ec86fe937b 0x27060b989bf8e7e) (w 0x1e6c4e1c7c70e41 0x25bc2f08976938b 0x2726299881c938f 0x20824e5c7d90e7d))) (q (q (w 0x27364d189730a66 0xef43a4c6eb0e91 0x26544e4896e939f 0x27263e387c4932b) (w 0x1f1c3d949d18e86 0x10ec2ad49d38f8a 0x275e2d485d693ab 0x1c7a4ecc54507f1)) (q (w 0x1f1c3c349db8fb2 0x16443e2c7c513bb 0x16424f0c69113bf 0x178434649e3832a) (w 0x279e37f878293cb 0x27924f4c7d90f85 0x1f643c149eb9392 0x27be4dd87c293db)))) (q (q (q (w 0x27c62f089e50b92 0x7a43aa87810e21 0x1b9c3ce49f387ca 0x1c7e4e5871e93eb) (w 0x1a3c4f4c9e90e61 0x11542af49f78642 0x27ee1fd848a93f3 0x122a4fec2390c09)) (q (w 0x13542af49ff882a 0x280e23489b29403 0x1f643d84a058912 0x129425583f8940f) (w 0x3c417583329413 0x19b42ea83369417 0x1bac3834a0d85d6 0x283e12e829a8e0f))) (q (q (w 0x8141474a118432 0x285617483329427 0x190c50bc48d0911 0x286e174837e9433) (w 0x216250ec2a90779 0xcca50fc85504ba 0x3d40be4a2181ae 0x289607e85149447)) (q (w 0x122a502ca050915 0x90c1984a2788ae 0x26e2514c2150bb6 0x6443f949b98bc2) (w 0x8742ed4a2b832a 0x7841768016945b 0x28c62578488945f 0x1c9a519c1bb02f9))))) (q (q (q (q (w 0x42c0bf47278f9e 0x28de1a18320946b 0x132c28984f50ccd 0x28ee1c783b69473) (w 0x145251ec3150d0d 0x1e6251fc4330876 0x290e31e8a41940e 0x1a4c522c9d30c7d)) (q (w 0x292618482ee948f 0x292e41d8455108d 0x2412526c21b0bb1 0x5f2527c91d0746) (w 0x3e446b4a5181f2 0x5a529c17901ee 0x1e2a52ac9251126 0x29663a38a578f1a))) (q (q (w 0x1edc3b54a5b8b1e 0x297e2a8814694bb 0x1cca530c78d0ed9 0x279c2c746e58dca) (w 0x1f543eb874094c7 0x299e52d83ba94cb 0x29a64558945002d 0x22164848885002d)) (q (w 0x225644a8929002d 0x22064778881002d 0x120a535c4a707f1 0x15dc5354a6d8826) (w 0x276629d89d894d7 0xfe2537c1b502f5 0x225c00b4a718942 0x1cc2539c3f9112f)))) (q (q (q (w 0x27443484a758fb2 0x29e653a873e94ef 0x1ba439b4a7b864a 0x29fe3e3877894fb) (w 0x1dda540c5050e02 0x2a163e18a838fb2 0x5a543c6e50e01 0x1c9243ec8d310fa)) (q (w 0x29fc3b446eb8dd6 0x2a2612882968e4b 0x243446b834312d1 0x2a3610d83369517) (w 0x236446b852111cd 0x2a465418782951f 0x1c123eac7d70fa9 0x272c3bb46e98dd2))) (q (q (w 0x243c1a189768e0b 0xacc0fe49cb91b2 0x2a4e4c688ab1196 0x1c3c16c86dd0e51) (w 0x2a4c15c88ca8dbb 0x257c44981fc9527 0x2a563a683e49127 0x22ae4c688ab03f9)) (q (w 0x1b8e0f486e30e25 0x93c1bf83290535 0x2a5e22b85628e27 0x19a254cc0ef02f1) (w 0x2a762dc8a9b8b7e 0x144a54fca590775 0x78419b4aa189ae 0x97414a4aa383ba)))))) (q (q (q (q (q (w 0xf641ee8516954b 0x2aa612e8618954f 0x185a555c10b02f9 0x86c14c4aad8b52) (w 0x2ac63ec8766955f 0x16a43364ab38f06 0x2ade2098488956b 0x1dea55cc4070911)) (q (w 0x270c3994abb93ea 0x13ec0b080d48e67 0xf6421049c3862e 0x2af63e387688843) (w 0xa6a55fc4570abd 0xba442c4ac18436 0x21d435186a710e2 0xe3c1c6884e9587))) (q (q (w 0x20bc1cd88ca958b 0x211c1cd899e958f 0xf641ef85dc9593 0x2b362f085cc9597) (w 0x2b3e43c88b5002d 0x2a8e5538aa3002d 0x223e490888f002d 0x592568c30d01a9)) (q (w 0x16fc3334ad38afa 0x96c14b4ad58b72 0x14ec266851295af 0x8960ee82248a77) (w 0x2b6607882e70665 0x232256dc6e70f69 0x186256ec8b90a42 0x18ca56fc277050a)))) (q (q (q (w 0x1302570c5bd08e6 0x1222571c3ef07e6 0x7dc1b84ae5882e 0xa9c1de4ae783e2) (w 0x2bae02a809895d3 0x5e2576c4150911 0x7dc1b74aef8356 0x10540184af183e2)) (q (w 0x2bd6169837e95e7 0x1f0c3494af78492 0x424081801695f3 0xc24188838095f7) (w 0x2bfe127829695fb 0x1c24580c7cf0da5 0x1a42581c1e90006 0x27a43484b058a66))) (q (q (w 0x2c2627b80d4960f 0x2452585c4410091 0xa586c99d0686 0x1082369c6d50da6) (w 0x6bc0bd46d58866 0x2c460168488961f 0x27a619289e90d25 0x1b5624586d5090d)) (q (w 0x160a133c27504cd 0xe1c1dc4b1389da 0xd041a18824962b 0x88e0ee8222962f) (w 0x2c6645683431161 0x122a58dc0590709 0x12a41fc4b1d8896 0x2c861a38690963f))))) (q (q (q (q (w 0x5fa582c3471609 0x11544ff4b238206 0x2c9e080817e964b 0x16b2594c2050b9d) (w 0x1cd22d6c1e30b72 0x11642454b2b8dce 0xd1c0da8818965b 0x2cbe4bb831f1396)) (q (w 0x1a4a598c4550915 0x281c3b34b338bc2 0x1b9e3738744940f 0x2bca59ac25d052d) (w 0x1ed2579c233047a 0x2f40bf46e78dce 0x2cde1a1885a8f6b 0xc8a59cc4d70acd))) (q (q (w 0x2cf61dc8b3b94f2 0x9dc59fc27d052d 0x2d0e11982969683 0x157a3cecb2b0f39) (w 0xb2404c4b2b899e 0x2d1e2548488968b 0x2d261ed83dd0acd 0x1d7a3b7c7cf0edd)) (q (w 0x15d4535475f8f9e 0x2d2e22a856694d7 0xe025a6c5df0d25 0x10dc1234b15962a) (w 0xa9c3fd4b4f8872 0x2d4614582a9118a 0x5fc2cd80bd0ac1 0xd1c48d4b5382f6)))) (q (q (q (w 0x2d5e20485d696ab 0x14525acc02b02fd 0x2d7629e8b5b880e 0x159a5afc0790fd1) (w 0x187c3204b6189aa 0x165e2cb851296c7 0x122a5b2c7c70f35 0x15dc2b14b678826)) (q (w 0x2dae2bb83f896d3 0x20d25b6c5770abd 0xbc28b43918722 0x13cc1fc4b6f8056) (w 0x11c451f851316e3 0x2dd62cd817a96e7 0xb422cbc5970ac1 0x1e44854b7783ee))) (q (q (w 0x13d422083f896f3 0x14dc29e83f896f7 0x2dfe20a851696fb 0x2daa5c0c733051d) (w 0x149c3484b838aea 0x2e1e1698384970b 0x1e762e6879d0649 0x1a3a5c4c6c7121d)) (q (w 0x129c5384b8b8cde 0x29c61ec848a894f 0xccc5c6c2350449 0x5a5c8c337171f) (w 0x29c2403c813100e 0x2c043a64a7187b6 0xdc01a83e50006 0x48409180c70186))))))) (q (q (q (q (q (q (w 0xc643434037832e 0x1841d581628187 0x7ae0f58016832f 0xcda580c5a30cd1) (w 0xba41c24b9385d2 0x2e5e1d08382972b 0xec25ccc1bb02f5 0x16e42d54b9b8632)) (q (w 0x7d402283f88b57 0x2e7621a841c808b 0x164254fca9f0b19 0x1e343dc4b9f893e) (w 0x2e8e26a85129743 0x199a5d2c9d91449 0x2ea62b08ba789f2 0x11542414bab899e))) (q (q (w 0x16325d7c4a7175b 0x10d42894bb18a46 0x29e41de4bb38a2e 0x232458c8bb58646) (w 0x7a25dbc8ad1162 0x11ac2b046dd8dba 0x37c0b94bb98ace 0x2ef6174866c9777)) (q (w 0x176a16ec2dd0665 0xee25dfc43d0866 0x29dc1dc4bc18736 0x18c623b863094ef) (w 0x2f0e2b386130709 0x12a5e2cab30b15 0x16425e3c0290872 0x2f2e2828bc99522)))) (q (q (q (w 0x15262a7854907f1 0x2f36187831906fd 0x5ca4f3c9e70b21 0x277c3494bcf829a) (w 0x145a4efc5e10a66 0x2d0c14d4bd18826 0x2f4e36783b09687 0x5f25eac6290779)) (q (w 0x2e843c54bd78366 0x2e8617486688f17 0x2f662f1849d0c79 0x2f5a5edc1ad02f5) (w 0x2acc2404bdd81f2 0x1df25f0c59117bf 0x2a1c1914a7d94fa 0x1de44ee858c97c7))) (q (q (w 0x27764f381728ef3 0x5ca4f3c4950c79 0x2f960758a819502 0x17625f3c2611729) (w 0x2fae10a8be98bf2 0x5d25f6c4930b21 0x125c3f141758372 0x2fc6119822497df)) (q (w 0x20225f9c189105d 0xd7c19a4bf5831e 0x1d5c1f24bf78426 0x2fe635388ca8eaf) (w 0x16325fdc0390279 0x2fce2b4857b17e6 0x7f4319821717d1 0x2ffe01785d897fb))))) (q (q (q (q (w 0x27b43984c018bae 0x654191858d0e63 0x300e45688b11632 0x121a602c9b50c79) (w 0x290c2e444ad895a 0x38c0d38bca9487 0x1df63c6877c980f 0x452604c261145d)) (q (w 0x1dc42a4c0b836e 0x1a9c4574c0d8fc6 0x2ec22c8016981f 0x30462888513083e) (w 0x2ea2609c4f90ac1 0x18f25d4c5670c1a 0x1d245e049d393a6 0x2c644178c158f1e))) (q (q (w 0x6d40d5858d1162 0x5ea60bc1790302 0x5ea096c17f025a 0x1d2c39c4c198302) (w 0x144401685128e73 0x307636488b09837 0x163260fcc071011 0x3ac42a4c15982a)) (q (w 0x18f43c5858a9843 0x305e07a8c169847 0x1582612c02d02fd 0x1ddc3ec878317e6) (w 0x14123bbc0eb0a0a 0x38c0cd8bf38ef2 0x15ec60b882f1012 0x1ddc42a85610ad2)))) (q (q (q (w 0x16a45d54777915a 0x306c20f8510982f 0xbc0168334984f 0x30ae24a86409853) (w 0xccc616c02b0449 0x7cc6164c2f8662 0x157a616c3310666 0x2ea41fc847708da)) (q (w 0x121a5d4c8bf116a 0x122445b4c3188e6 0x30d607581729867 0xfe423b846d0ac5) (w 0x22fc45a8ba9099e 0x30de0e688089753 0xf943c887cf0e99 0x30e626783f88e9b))) (q (q (w 0x120261dc5e10b91 0x29fc2814c3d888e 0xd641984c3f8f0e 0x310e05e83329883) (w 0x17f4622c2150bb1 0x1d463a883e4988f 0x175c2ec802f0839 0x312e20b85dc9893)) (q (w 0x27f62eb89fd0bb9 0x121a626c3190701 0x26d42c54c4f88b2 0x2fd65fa885498a3) (w 0x21e400b8afb01e6 0x6a460e4afb916a 0x22d45dc83f898a7 0x11342434c55917e)))))) (q (q (q (q (q (w 0x5f262cc4a718af 0x31641fc4c5b836a 0x2db62288b6c98b3 0x19aa62ec2390c05) (w 0x162a62fc67d05be 0x156a630c5051522 0x318e288851701fe 0x157a3aac75507c9)) (q (w 0xc3c3434c6588a2 0xee2633c6670cda 0x1a32634c3510332 0x128c2434c6b8f8a) (w 0x2ace559858e98db 0x31be0ca817b10a9 0x14e460d8c110acd 0x14642a58c1e9823))) (q (q (w 0x15a40c0858e983f 0x3ac42a856102f2 0x1a8419c832301ae 0x22bc17488ad183e) (w 0x1e7c2e486a70bbe 0x1edc3c687830e6a 0x1d9c3b5876d0fb2 0x22dc1ff84951362)) (q (w 0x168c2b3844708aa 0x19ac46582d30cce 0x22c460888b90cf6 0x1b1436488bb118a) (w 0x230445a88790d8e 0x1d9e62a867b0cd6 0xc8a3b5cbc51361 0x34427e476d81d6)))) (q (q (q (w 0x1ede07b817c89fb 0x23123ecc1ff0661 0xee243cc8c11876 0x15825e2c69313a2) (w 0x2d2c45b4c118aea 0xba43bb8a2e983f 0x159c22d86a7115e 0x232c60f88b507fe)) (q (w 0x19ac60888bb15ba 0x23043b388c918aa 0x1d9e62a8c131172 0x21e44d88abd0f35) (w 0x13cc2b04777918a 0x31543b38c270f37 0x1e623b3cb4b116a 0x15d44fc479993da))) (q (q (w 0x2af61d1838093db 0x22dc1ff84950ed5 0x158422384550ad2 0xffc4d8476b8ace) (w 0x307e20985109823 0xfe260bcc170ecd 0x22fc60b8c5588a2 0x1d9c2d48615116a)) (q (w 0xd041de47679752 0x16b61ef85ac982f 0x16aa568c0b715a1 0x78417945ab83c6) (w 0x8860ee822085e7 0x1a02114c1dd0451 0x16fc34246818b7e 0x16be0f185ae8d0b))))) (q (q (q (q (w 0x107220dc3d90835 0x784178441d87b2 0x98e0ef826285e3 0x1372132c1df04c9) (w 0x77411344dd87ba 0xbd60f082f4844f 0x1a0a20fc3d9083d 0x78417746838b7e)) (q (w 0x28f62df8a3c85df 0x1172343c5bf0d0d 0xf6c501445d87b6 0x18062dd86009407) (w 0x180a2ffc5bb0bfd 0x16ec30246038b76 0x18ce2de86328c0b 0x2dea524c1e11491))) (q (q (w 0x77c1334b7b8b7e 0x2e761ec8b9c84cf 0x17ba061c4f90185 0x16dc33c45ef8b66) (w 0x10161e884048b6f 0x932224c3d30891 0x16cc2f8424d83ae 0x17ce2d985f28be3)) (q (w 0x82216cc1d905b1 0x16d4313420983aa 0x131e1ea84c68c4f 0x100a105c1d50415) (w 0xf44200440387a2 0x16960ed85a48803 0x14ea2d3c1db0b4d 0x3ec5fb453b81e6)))) (q (q (q (w 0x2dce5538b728cf3 0x2ff25fbc523180d 0x1b7c0014bfd8012 0x1b8637080028dbf) (w 0xa36bc6d70005 0x1b6c00146d98db2 0x1b6e38481e88007 0x7a2384c70b03d1)) (q (w 0x1c3c0f4470b8e1a 0x7a638881e88e1b 0xf92183c72f060d 0x1d4c1f2470f8e9e) (w 0x1c463e986ae87cb 0xc1a357c7cd0d5d 0x1f1c37943078fae 0x1bd63c686f48de7))) (q (q (w 0x1bf237bc74b0ded 0x1f3c3c846fd8e96 0x1c5e3e787168e5f 0x1b5a357c7cf0d5d) (w 0x1f4438446d78fa2 0x1c3e3e8870e8e13 0x1b623a5c7c10eb5 0x1f0438546d98f82)) (q (w 0x1d3e3e087508e17 0xa3a8c7af0f25 0x1ebc38640038f5e 0xf963d783e48e1b) (w 0x1d72377c7810ddd 0x1e043b147538f02 0x1d763c087728eb7 0x1d5236fc7810dbd)))))))) (q (q (q (q (q (q (q (w 0x1cf437d47558f02 0x1c7639e871c8df7 0x1b82396c73d0e59 0x77400b46e18e7a) (w 0x7be0f7801683bb 0x5a0f1c1e3002d 0x78400b41df83be 0x7b60f6801683c3)) (q (w 0x5a39ec889002d 0x226400b476390a6 0x1e0645280168ee7 0x5a3c6c8a1002d) (w 0x229c00b4791905a 0x1ebe44e80168f27 0x7f200bc7e1002d 0x3c0fe40098012))) (q (q (w 0x4e00981fc801f 0x16920fec88b03f9 0xf5c2d345a587ae 0x16962d885a48b4f) (w 0x225a2d3c5b10b4d 0xf7c2d545b1925a 0x16be2dc85ae8f83 0x78a061c5bf0185)) (q (w 0xf3c39e41e387be 0x7f649681fc8e7b 0x1dca3b1c85f0ec5 0x24f43c047739262) (w 0x1e3649c878c8f03 0x1e4a3c8c8390f21 0x24d43d747939282 0x5e3f680168f5f)))) (q (q (q (w 0x17223e3c5bd17f9 0x30e43b347cd9576 0x1d523e7c8bf116a 0x169a3e8c5250a3a) (w 0x11445b447d38f2a 0xbba3f0c7cf0faf 0x114461c482d843e 0x214e3b388bf116a)) (q (w 0x2922444c5a90c2a 0x1a94465488b8656 0x8960138224912f 0x2266007800903c1) (w 0xef244ec38d0771 0x17a44f948a186a2 0x2f45c848a58bce 0x9dc13248a7800e))) (q (q (w 0x34498c3850702 0xeec37386409577 0x73e0e78c0c96d3 0x140a5fec6df0e55) (w 0x121a603c691150a 0x225c4614c0d8896 0x2e9a3f0c7e1112f 0x13bc3364ba789da)) (q (w 0xe643714c398cd2 0x18a456383ba98e3 0x41c08081e298e7 0x31de10f833498eb) (w 0x1a4a63cc10902f9 0x2b3a63dc3bd13a2 0x31f600780130012 0xcca580c2d31601))))) (q (q (q (q (w 0x2b3a63fc2eb0202 0x1582640c105021a 0x145a641c5030986 0xfec2404c858832) (w 0x301e0718c06990f 0x186c644c27b0c65 0x1b0a646c6151917 0x38c2814a6594ca)) (q (w 0x301e1a38c06991f 0x73a3d3c7550f4d 0x1d543d641cf837a 0x1e942f746278c4e) (w 0x11542b147098e12 0x1eb6083817c8f4b 0x232a4fdc9fb0a01 0x324e4638c918d46))) (q (q (w 0x188c4f94c958fc2 0x111c2af49f38c4a 0x1154646455f8986 0xef43738642991b) (w 0x229e05f88a6992f 0x22c431488a11011 0x7260c081c90386 0x722450cab10901)) (q (w 0x22fc63e41c9838e 0x3266010840498fb 0x175a64dc1a70771 0x32762d4840d0bee) (w 0xcca3aec75d0f29 0x32642404c9f86aa 0x289620c8a249933 0x1852650c5a918cd)))) (q (q (q (w 0xbfc2db4ca38b52 0x145217fc68d0d26 0x8242e74ca581fe 0x14c00e86e08413) (w 0x2bc2634ca78902 0x1dd2654c5010a0a 0x141405784c7194e 0x17dc4eb40af8a02)) (q (w 0x116c2b14cab9752 0x1d9c21183e4995b 0x140465484c30ee2 0x32be46388b3117a) (w 0x136c658c411159d 0x114430a4cb393ae 0xea40074cb58c56 0x12040298448996f))) (q (q (w 0x42407e8bf49973 0x4346424afb95f6 0x321626a856097eb 0x222265dcc6f1161) (w 0x22264eb8cab0bee 0x60402a809b0fc5 0x162c2c68acf092e 0x1e1c21c84330822)) (q (w 0x328c30d8a7f1752 0x130c26d855d0a02 0x26a65ec3fb0b52 0x29642c64cbf88f2) (w 0x1d9a661c3b91983 0x331645f8ca107de 0x10344eb843f0a21 0x116c5b04cc78ece)))))) (q (q (q (q (q (w 0x329e65387649993 0x35c075817f10a9 0x332e3c18a831906 0x186c5d482611961) (w 0x1f3a666c5a91946 0x3334228845b1962 0x331435384db115e 0x18ca444c8891196)) (q (w 0x186c5d4827b07da 0x1a32658c5a91946 0x3ac3598503150a 0x5fc66588550b16) (w 0x177c10f802b115a 0x2b3c20889d70bba 0x32c4228845b0f9e 0x232c66284c309b6))) (q (q (w 0x16a456e88b91192 0x324c44488c5092a 0x87c20885dc9113 0x10445ac85dc9997) (w 0x33362d484510f9e 0x32f46518cab1961 0x2b7445c8cc50aba 0x10dc2ec4cab8ad2)) (q (w 0x32ac4444cbd8bba 0x198c1c048899926 0x30fe61f858c9957 0x30b2444c889112d) (w 0x279244bc687147a 0x2724057850109c6 0x1e0c3c38ab11506 0x33161ff84950b16)))) (q (q (q (w 0xba433580c30701 0x333e46586a7115e 0x6040d68bef17c1 0xb4c6014bef82f6) (w 0x184c42a838501d6 0x111c3668c6717de 0xfb41f785830ace 0x1a9c46188af0ece)) (q (w 0x161445f88cb0d4a 0x231466788ad07fe 0x19544608569198a 0x22cc43b88c91172) (w 0x2b7464988890ac2 0x300e18c868697df 0xe041c286130cd2 0x282668c2e90ac6))) (q (q (w 0xedc0c08cd3853a 0x2c6434886b50772 0x1f0c3bf87491162 0x1f8c01d86cd1506) (w 0x1f3c462848d092e 0x111c2288c110902 0x32b4567856319a2 0x324c26d84cf1192)) (q (w 0x1a94461877b14ba 0x140446586a7115e 0x23041ff8bef0986 0x335656e88b91112) (w 0x335e0c086cd1975 0x29fc3c385690b1a 0x33542b48cc5118a 0xffc5f784c30a02))))) (q (q (q (q (w 0x324c32a88891182 0x22e446488771166 0x35c28b488995ba 0x106428a4bef87f6) (w 0xe0c18582f0998b 0x145266cc38519ab 0x32146494cdb881e 0x5ca66fc88919bb)) (q (w 0xb4c1914a6394c6 0x28bc1c24ce18e72 0x2e1c5db4ce3881e 0x2bec329829d0d9a) (w 0x145c21d843f01ae 0x184c3068ce30a22 0x33241f78c6716c2 0x333c35288c30ece))) (q (q (w 0x135445f88b51196 0x22b41a38322970f 0x33961a389de976f 0x145c2a28afb1012) (w 0x111c3bb83fb0a22 0x230463385a316c2 0x1d9c6638cc907de 0x333c35288ad1186)) (q (w 0x135446488bf1196 0x324c5c388c5092a 0x222466f8bf9115e 0x222613083828eef) (w 0x22ea57dc4510ac5 0x14025c3c7770d96 0x2fc55d4bf98986 0x31ce63988b09577)))) (q (q (q (w 0x31a64178ac718d1 0x20bc458819d18e5 0x31a461b4c738fc6 0x230a61bc8b118e6) (w 0x275c4604cc78c3e 0x19044eb8cc6999f 0x10cc4dc86291182 0x1f8424684b7087a)) (q (w 0x331e12b86329373 0x32820e4c1c9186d 0x30de45f8cb10aba 0x337e21f843d0b41) (w 0xfbc45f8cb31941 0x15845418bf89967 0x20241a886930f86 0x30f2673c5190a9e))) (q (q (w 0x26e43d885631562 0x178467385a1091a 0x337c65988c107fe 0x1f8445c88c9195a) (w 0x230c5c388b1118a 0x232c35188c70d4a 0xe024dcc7771176 0x2b640a382e91386)) (q (w 0xeda4e1c3391632 0x202402189c319a6 0x16543f08c6918e6 0x22c42bc8ac70b32) (w 0x186c66386149387 0x168c633855d158f 0x270c39f89bb10f2 0x26e461b88c107fe))))))) (q (q (q (q (q (q (w 0x230c45c88c9117e 0xfb435388af0d4a 0x1a8c46387e107de 0x23143bb88bb1196) (w 0x95c1c149b9970e 0x1b3c4dc4c3d8742 0xc924dcc7771176 0x22b458c8ccd1842)) (q (w 0x136c0ff8cd1159e 0x32c465085a9197a 0x32b41f788c9117e 0x31a6311863c9843) (w 0x14043e884918922 0x169c63387950986 0xffc2f088790b46 0x22f445f8c211182))) (q (q (w 0x1a9446188b91166 0x1f841f786a7115e 0x29d446586a3118e 0x2b6c39f89bb1506) (w 0x23144dc81c90e8a 0x23243bb88bb170e 0x32bc33a89e49843 0x169c3ca84910fa2)) (q (w 0x23041ff85e110f2 0x272456d8c21186e 0x1d0c3a28a831376 0x22cc45e81c90e7e) (w 0x1a9446188b91192 0x1a8c46387e107de 0x23143bb88bb1196 0x26e40e789b9170e)))) (q (q (q (w 0x33740e4c7771176 0x22bc3a489c2839f 0x168c43c86a70f42 0x26b463383fb081a) (w 0x232c46488bf09aa 0x14f436588c507de 0x72464981cf0fc2 0xe020e4c7771176)) (q (w 0x166c0e449b985d2 0x1b3c3bb88bb039e 0xcc20e4c7771176 0x15ec1fc41cf85d2) (w 0x11dc64447778afa 0x2a525c3c6150c36 0x308665c875f8ebe 0x147c1ff8c3788c2))) (q (q (w 0x31ce27384951822 0x19023d3c7a70be1 0x1b144624a07940e 0x175c01782209913) (w 0x13ac5014cb38bb2 0x331e31586149407 0x33362a1853907f1 0x33462b5851b0b15)) (q (w 0x334e2eb84351891 0x33762a8854b07f1 0x26ce27984711365 0xee266fc161028d) (w 0x8c43d34ce7871e 0x1e9e31e8641085e 0x2f2a674c38f0775 0x1d92675c18f01be))))) (q (q (q (q (w 0xb9c19b4ced8dc2 0x33c6020814499df 0xfbc64a4cf386da 0x2f565ea88b0992b) (w 0x10d466985090ecd 0x33d645a89d70b52 0x33de3b384370a21 0x33e6174825706fd)) (q (w 0x32c267bc4d519ed 0x19b2429c5fb10a6 0x1e2c2c74cfb89b6 0x31de07d8c7699fb) (w 0x230a67fc47107f1 0x150c3b38d018d4a 0x340e64981c909aa 0x1852682c4951971))) (q (q (w 0x1dec4fa85c90b46 0x328c46083ff0a02 0x2ea43e784c308a2 0x177c21f8d010ece) (w 0x340c45c8c930a32 0x341e28c876a9753 0x1adc65c8bd90ebd 0x30442c58cd108c2)) (q (w 0x29fc52e8adb0f0e 0x341c26185010ef6 0x22ec45988bd092a 0x23041ff86070a32) (w 0x11f46498ba919ea 0x19aa3afcd031172 0x32225d4c67d05c6 0x2ba3afc1c90ebe)))) (q (q (q (w 0x1d7c6804cd199a2 0x1b2465d475f9196 0xffc6674cbb8302 0x147c3a74ccf87f6) (w 0x333c65c8caf0ec2 0x195445988bd0c0e 0x33d42c38cae99eb 0x329a67ac655199e)) (q (w 0x32bc65c8501098a 0x1e0c3118ab11506 0x22cc2c58c611846 0x340e24a88c310ee) (w 0x7c0d481950111 0x1e542e6858f0dde 0x1ee42d389bb14ae 0x188c2488a430f62))) (q (q (w 0x22f460880531842 0x146c28f84951166 0x169a044c3ff1a06 0x172424886ef8e9a) (w 0x1da45588b650f62 0x1d340448c1c8e9b 0xffc681851f0a36 0x22f431a88531182)) (q (w 0x177c46586551166 0x2264618cf71172 0x2a0c52b8c7319a1 0x18f43d887b91562) (w 0x22446086b707fe 0x1b144628853092a 0x22f42ef8cf71172 0x230c32a88771166)))))) (q (q (q (q (q (w 0x338a044c8cb0d4a 0x28bc5b0866d0c26 0x332460d87670a22 0x11223a6c8b509aa) (w 0x741f184c519da 0x26c4057850100a6 0x31843c18ab11506 0xe0a00ec4950b16)) (q (w 0x31f412b805395be 0x1126350836706da 0x2e1a3dcc0650131 0x158c429c5670cbe) (w 0x31ba60ec6350892 0x111c60e4c6f8302 0x7429188091362 0x22cc43b8655199e))) (q (q (w 0x1a9c457874d1172 0x22446586a51186 0x724649875f1176 0x1e24637858e803b) (w 0x1b24458801d14ba 0x32240e488bb092a 0x32c4460401d8392 0x26c4610844717b2)) (q (w 0x22cc45e8a5d15b6 0x1d3624a86351186 0xce419d81cf1159 0xab41dc81ff0dc6) (w 0x169c45885e50b9e 0x1b2431e86410f4e 0x1d545b287b10f2a 0x16243b48ab10eae)))) (q (q (q (w 0x1dec6578cf50a3e 0x22f424a874d0e8a 0x195434488771166 0x1adc35d86a7115e) (w 0x22e4667856f0ad6 0x230c00e8569190a 0x1d7c04488cb0d4a 0x322464981c91176)) (q (w 0xba4617401d8392 0x169c39786da8113 0x724363801c8b13 0x7262098a04803b) (w 0x121a3a6cb870ac5 0x104c2eb475f88aa 0x2f6627589f88f4f 0x98a60ec44b0ac5))) (q (q (w 0x13bc4fc4c7384f6 0x148c6474c7d89f2 0x323e2e8848a9913 0x1d32667c3390d41) (w 0x1e2c3204cd188aa 0x33b63bb856299c7 0x120a5ecc4f317b1 0x130c4fd4cf58812)) (q (w 0x113466349fb93f2 0x27ee22a89fa998f 0x27f2619c01d1865 0x163267bc64d087a) (w 0x1c3c3ac47c58f8a 0x341e22a89b49a07 0x2f5232cc6590645 0x197c35086c90672))))) (q (q (q (q (w 0x1f3c21e84ab0ed6 0x121c5c384711366 0x22ec45f88b513f6 0x115465888c1118a) (w 0x22e465d801d116e 0x1d24541845516c2 0x22dc45d878f0f06 0x1d9a32fcc93003a)) (q (w 0x341c2c5476b880e 0x22ec00e88b70cbe 0x197e46488cb1a02 0x2d824fdc46b16e1) (w 0x7445b8c8108ae 0x340422a8cb097ab 0x232c00e88b71903 0x2d2a65dcc931963))) (q (q (w 0x22dc6808d0989aa 0x342e64988cb003a 0x126c24183fb195d 0x1ac433a8c23091a) (w 0x1e1c54189c913ca 0x314422a85e10f06 0x195400e88b708aa 0x22e468088c1118a)) (q (w 0x22ec4658cbb1a16 0x1a4232fc65f1926 0x232a460c66f1632 0x2f9c5674c519902) (w 0xd8c0448ad90cf2 0xcec19f81e89903 0x189431183b90eaa 0x32ac2b34caf8d72)))) (q (q (q (w 0x232c33786c3070e 0x11242ef8c049957 0x32044568caf1956 0x202436488b118de) (w 0x22e428f851b0a46 0x230c4578d0908aa 0x2b6c3ea86a50d4e 0x1e3c3c487850e92)) (q (w 0x22dc43b88b3117a 0x232428c88c5003a 0x324c32f8cb11196 0x313c56744499176) (w 0x136408285128f0b 0x22f633d866690ef 0x22e23b5c76b0a21 0x324c00e88b71a12))) (q (q (w 0x12242058784959f 0x12943e747858956 0x129622a8785090e 0x163a3c2c4db0acd) (w 0x12943f1849f18a6 0x232446284550f0a 0x22dc45d8c930892 0x11264658d01003a)) (q (w 0x197c2248521159d 0x11264658d011176 0x11343b385090905 0x197e2758766894b) (w 0xfe23f1c4a3163d 0x132c45f88b518da 0x1364289476b8ed6 0x112436288c8959f))))))))) (q (q (q (q (q (q (q (q (w 0x273e4e7878e963f 0xfcc45f88b50391 0x319c28484888393 0xfcc25281c90b56) (w 0x324c45f88b507da 0x2c7c344801d116e 0xfe426587668393 0x2812252c8bf116a)) (q (w 0x22fc25283ef086a 0x324c0e48d01116a 0x726465801d116e 0x2f4406b8bd5176d) (w 0x199c33585ab05a6 0x202426584f50e72 0x27641fc84a50f1e 0x123425184a90b16))) (q (q (w 0x22ec45f88b50392 0x7445b84491926 0x154a0e4c519163e 0x22da2d5c3ed07e6) (w 0x121c680801d08aa 0x1d9e465801d116e 0x12a4680865f0aa5 0x112464981c90ece)) (q (w 0x2c7c344801d116e 0x132c3f141c99196 0x12922a9cc1f156e 0x2ae2252c76b089a) (w 0x22dc68084a50952 0x1f3a252c8cb003a 0x7445b875f0946 0x1d9e18582ee8cbf)))) (q (q (q (w 0x1dae33583371181 0x34023e7c0f517ad 0x2d5a32fc8cb0cbe 0xe12460c5a90bee) (w 0x28f41994ab785da 0x28ba55cc2e90cd6 0xee43b583871112 0x22d455c8b190452)) (q (w 0x130c60788b10d12 0x102c282850101ae 0x232c4608c3307f6 0x7445b84a907de) (w 0x27243668d011506 0x1e3c3c187870e92 0x2b7445c88cb0b1a 0x335c252865f0d12))) (q (q (w 0x112464988bb0392 0x12c424441c9963e 0x129629085908893 0x312a32fc4170915) (w 0x136c2b0476b843e 0x158c22a8d009183 0x15a400e88b71196 0x104c59641c98392)) (q (w 0x145405e8c1e9573 0x10fc4fe4add8826 0x31ac2c84b198bae 0x2cb62058488963f) (w 0x2e7c5abc78b0c85 0x28bc1c04bb7893e 0x301620485ac97ab 0x21e2607c4071359))))) (q (q (q (q (w 0x168c4e183fb137a 0x1154646859b0906 0x314446188af0f4a 0x231446486a50d4e) (w 0xfb436786cb0d8e 0x129c64888c70fc2 0x7445b81c9192a 0x7646588b5117e)) (q (w 0x5fa0e4c4070a21 0x338c5cf47e181ae 0x19d44f94879893e 0x11bc03648af8cee) (w 0x22de2d489fc916b 0x22fe34381f70c65 0x230e01580bd03b9 0x197a462c10902fd))) (q (q (w 0x15cc474465f88aa 0x1a9422a88e09193 0xaa414c88ac9387 0x176c46f4c33853a) (w 0x2b6c32185df0bc2 0x239c54785910f12 0x23244184c5191b2 0x232624b87e5035a)) (q (w 0x1aa446b84d511c9 0x16443c18a830a06 0x238446a80d71192 0x116c22b817f02f6) (w 0x15a42b085630986 0x31ae35288e898a7 0x2394636c6a311d1 0x130c28188d709aa)))) (q (q (q (w 0x31ac470845b0ace 0x1e0c541817f01ae 0x314e43e8c530b1a 0xa7415482971159) (w 0x273e4e7859098df 0x233a640c5410a29 0xaac15388e30d9a 0x1b3462888e29923)) (q (w 0x11543c24c518d92 0x1a9435188e111ca 0x30562b98c149927 0x2ada64ac66b11c9) (w 0x233447088e504ba 0x32ae35386a50d46 0xe1c1c783811199 0x32c61a888e6995f))) (q (q (w 0x1d244718bc10d8a 0x163454f878f0552 0x20c4467839b0ae6 0x6cc0d681b91016) (w 0x335e07c880a9977 0x22b2671c25d0709 0x14cc66b4d0180f2 0x2a3e2c288e7151e)) (q (w 0x235266bc5a90c35 0x14cc65d4d0b8912 0x238c36288e911ce 0x60414c8c33115a) (w 0x6cc40581b9119e 0x17b44f94c33853a 0x2ccc46f4cbb8bd6 0x19bc3388c949667)))))) (q (q (q (q (q (w 0x343635388cc992b 0x23a41e280bb0702 0x2d8a687c17f02f6 0x96c47088ad1922) (w 0x3434688c38304c2 0x2b6c1e28d0f10fa 0x238c24f85930f12 0x15cc0dc87e50d9a)) (q (w 0x2a3c47481af1062 0x5ec0c086c902fe 0x31420d7c6cf11b2 0xb414c88ad1922) (w 0x127c0d781090056 0xf2c46c88e30fca 0x5fc36786cd0372 0x23a20d7c17b0302))) (q (q (w 0xac41dd88790d72 0x1e3c3a481af119e 0x148c0bd8181173e 0x42446b80f51016) (w 0x1dbc263459382fe 0x2ac33880c90de2 0x140c348830509ca 0x1bdc54189c90242)) (q (w 0x16443c787830f0e 0x125c68540ab8a46 0x239c1a880ab091a 0x164c47186c511d2) (w 0x35c04681d302aa 0x6bc467817b0302 0x202c08488d7005a 0x2ae2c2817f01ea)))) (q (q (q (w 0x1d241cd8351077d 0x1b143c788e911ce 0x125446488e30b1a 0x604246848911aa) (w 0x148c01681af119e 0x235c61980f51016 0x20c40bf802b0212 0x5ec05587e5035a)) (q (w 0x233c1cd83ba8193 0x20c40158c33035e 0x1d2405587e5035a 0x148c06485910f1e) (w 0x5ec0c080f51016 0x23a40bf810911ae 0x19d433b8cba8157 0x2b6c34886930c82))) (q (q (w 0x12643a187451392 0xd4415888d5077e 0x1224418839b0a4e 0x23a447388e30fca) (w 0x1b2c0dd859f0362 0x202c05588d90d8e 0x42407a802d11ae 0x5fc46d887b11a2)) (q (w 0x6bc467817b0302 0x2ec64a86908157 0x235c08a8527017a 0x1d0c4e480ab02fe) (w 0x1b1c4738351077e 0x238c15881b71016 0x6040dd87e50d96 0x6bc46788e90736))))) (q (q (q (q (w 0x3260bd81b11062 0xe12182c6230c81 0xb5446684e584c2 0xc1c01a82d30dc2) (w 0x1a2c65d80c5023e 0x14b43ab86410c86 0x238418280370a6a 0x236c43d88d116c6)) (q (w 0x1d0c379874101ae 0xd441df874515b6 0x6dc40586c711ce 0x1f9436588e30562) (w 0x23a41cd81810376 0x6c441881af119e 0x40c43e804d02f6 0xd6055817f0192))) (q (q (w 0x126446a8457090d 0x324081887d006a 0x6ec2cf88e30fca 0x2ac0bd817f0d96) (w 0xde2b48560806b 0x2fcc026c17f017a 0x148c0bd818101ae 0xd446c810311ae)) (q (w 0x21f40bf80ef1016 0x12241fd80ab08ae 0x32bc46740c9890e 0x324c629411f835e) (w 0x2364055817b0302 0x148c46b41bb806a 0xb5607781031016 0x31bc456825b1a19)))) (q (q (q (w 0x1e3c3a483bb0552 0x2ac43e81810b1e 0x6bc467803511b2 0x15a454b430582f6) (w 0x1b1418288e2860f 0xd446c82d5151e 0x34443f2430582fe 0xe3c41888cd035a)) (q (w 0x2b6c18283870736 0x21f4183858f0f12 0x2a3c36288e305aa 0x5ec0c0817f0376) (w 0x236405581af119e 0x23a4064848d006a 0xaa465588ac8193 0x47c0d788cf153e))) (q (q (w 0xb54474804d0176 0x23640bd818102fe 0xd441dc41bb806a 0x6ec47186c511ce) (w 0x47c2c6878f0e92 0xb5440588e9009a 0x6040bf80ef0176 0x23640d788cf02f6)) (q (w 0x2a3c629404d806a 0x23640bd818102fe 0x47e055804d006a 0x23841dd86e716c5) (w 0x158c3f2845b0562 0x15a42b98831035a 0x134629887d060a 0x6bc467817b0302))))))) (q (q (q (q (q (q (w 0x1b1447184950156 0x236406488d5023e 0x340201ac8e9006a 0x6b41c187e504b6) (w 0xe6c1c78831119a 0x21f401a838711d2 0x2ac06488d5009a 0xd60bd81af119e)) (q (w 0x330a026c08711a9 0x1b82055c53306a2 0xee2064c14f02a2 0x1b6a08fc34b072a) (w 0xfe20d7c29f0546 0xe120ddc5810afe 0xc161c182d58616 0x2374009800f10f9))) (q (q (w 0xefe03b8856860f 0x199a183c009060d 0xefa296c4f509d6 0x5c45e543bf806a) (w 0x14d6161829682e3 0x14b22c9c25d0705 0x3bc0bf46f18b52 0x2d0c113829a90f3)) (q (w 0x215a547c25f1193 0x2e7e0c98a97806a 0x2daa5f9c02f0535 0x99c14d4b6b89e6) (w 0xb0c14c42678532 0x314610885d89867 0x1632629c1b102f5 0x2a0c57c4c6f8ad2)))) (q (q (q (w 0x3246171837e95f3 0x15624dec9bd0b95 0xc1a2abc55707de 0xbb41c0430791ba) (w 0x27c11e8bc68ab3 0xea41834bc78136 0x178463d4c938756 0x27bc2e64c7b8552)) (q (w 0x1ac44f549ef8d26 0x17842c58c230f0e 0x328c2d48c8a9847 0x334c21f83f89917) (w 0x19a264ac5a90de2 0xa52655c2e30cfa 0xa0c0364caf8422 0xc1a036c16502ce))) (q (q (w 0xfe265dc36506d2 0xba44ba4cc38812 0x334e35386a311ea 0x20a2680c1ff0535) (w 0x7cc3434d0b833e 0x344625484829a1f 0x172a689c473189d 0x230c28a4a419482)) (q (w 0x7fc4f44d158a22 0x345e2eb85dd0bbe 0xec23cdc79b07f1 0x346e13e8d198616) (w 0xef268ec0590ac5 0x2ec0f04a7b94f6 0x158c2768cfe9a3f 0x121c2198cff8ace))))) (q (q (q (q (w 0xc3c1774d218916 0xcca691c66d0cce 0x280c28a4d2586c6 0x10545bf848b0912) (w 0x349e08181789407 0x145c2898435083d 0x19b2695c4d71a53 0xc3c3364d2d89aa)) (q (w 0x2c0a697c4d50cce 0xbbc3364d3184d6 0x3362699c4d51a5e 0x2ee43cd4d3584b6) (w 0xef414e82968f37 0x34e610d83349a6f 0x23ca69dc4571a41 0x34f61c3838f0702))) (q (q (w 0x34fe0ef81dd0535 0x88253dc34114f5 0x35062eb85dd0472 0x350e1c6819d0775) (w 0x10545bf84eb0a29 0x25cc25887f29a8b 0xbc26a3c2a9054e 0x35261c18385073e)) (q (w 0x18526a5c4770c65 0x201a639c61b18e6 0x17726a6c8170206 0x10341fc4d4f8826) (w 0x354e2098d409aa3 0x1ebc6aac4550c35 0x192632486189aaf 0x10026acc7170db5)))) (q (q (q (w 0x29ea681c3d11a06 0x11c42604d5b8552 0x16ec3d3897a9abb 0xaa460b4d5f8b72) (w 0x1c7e38f828e982f 0x358639f8a750641 0x1a826b1c0790fe5 0xa1c02d46038c06)) (q (w 0xa143194d6584f6 0x144c206879a9acf 0x14523cdcaa70a2e 0x13cc2894d698a32) (w 0x40452a44cd899a 0xb42ee4d6b820e 0x137427685629adb 0x3408a4d6f8ace))) (q (q (w 0xf141c04d71800a 0x35d624f8b629ae7 0x347a6b5cd6b02fd 0x35de19a8331020e) (w 0x9926bcc4ed09b9 0x35ee1c282771a76 0x121a6bec20512dd 0x2f433546498c92)) (q (w 0x2d1e2058b469aff 0x121a6c0c5f50bb1 0x19bc53b4d83895e 0x185c236861a9b0b) (w 0x254c03c87fa88db 0x1e404387de9b0f 0x218403a87ee9b13 0x363604e8d8b9b12)))))) (q (q (q (q (q (w 0x21926c7c4990c85 0x35f446c4d91810e 0x364e07585029afb 0x243c42d81930fd1) (w 0x21840a6883a9b2b 0x15cc2c64d9791e2 0x366e31686169b33 0x242a6cecd8b0039)) (q (w 0x359c1c14d9f8552 0x1a826b3c46d0c2e 0x216a6d0c43b087a 0x26c26d1c90b010e) (w 0x185c223861d140e 0x2462503c4950c36 0x1e026d2c7fd057e 0x369e4c3800f0012))) (q (q (w 0x36a615c82b30011 0x36ae15c82b31131 0x23e400780091101 0x77c0ee82949b5b) (w 0x36be0fe800f0012 0x36ba6d6c0131b59 0x21a457f8daf8026 0x148428988629b63)) (q (w 0x3c3b14db38a32 0x21a400988690012 0x3c00988849b6b 0x28f26dbc9110012) (w 0x1a426dcc6691872 0x2d041c147c58f8a 0xc24194836e9b77 0x2fc2b3436f846a)))) (q (q (q (w 0x36fe65e841c9b7b 0x370622184390bb5 0x24326e1c5a90bb9 0x17626e2c91307fe) (w 0xc441bf4dc78b52 0x8ec11a82949b93 0x373601f813e9b97 0x373e14d825304cd)) (q (w 0x37226ddc24f1b75 0x127c4a94dc98612 0x6dc0be4dd1892e 0x375610c82989ba7) (w 0x375e42685331005 0x23c26ecc309066d 0x13646944ddb80f2 0x159c5dc845c9bbb))) (q (q (w 0x231459181de88bb 0x2a8a6efc25b1692 0x86419b4de18216 0x379668f817e9bc7) (w 0x1ba6f3c3ff11bd 0x37a604c80a108ea 0x186a6f5c20f0531 0x148c6304ded84ba)) (q (w 0x144c60d810e9bdf 0x37ce10e82989be3 0xfe26facd61076d 0xa62259c4b3096e) (w 0x9ec6da44b78056 0x7c40fb8db09bef 0x2cfc1bf4df98502 0x37ee1298d9a967f))))) (q (q (q (q (w 0x37f630b80590c29 0x18fa6ffc4950b1d 0x380e1548e018bc2 0x72c702c043027d) (w 0x140439284809c0f 0x382661c83f88e4b 0xfe2705c6eb0efd 0x10d44eb4e0d8972)) (q (w 0x30c46514e0f887e 0x346394c31889a 0x36d410a821105de 0x199c336867d1812) (w 0xfe2708c5a910be 0x21a442f867b1862 0x11646898ca29863 0x2fc3b184591916))) (q (q (w 0x16a461886690d8a 0x1762618c409082e 0x38446da8d138bfa 0x11b42268ca30c5e) (w 0x199c33d867d07f2 0x16a4434885f1862 0x1d8a317c409082e 0x11cc63384db189e)) (q (w 0x21a41f9844d1946 0x133c4fc444d8b52 0x18bc22683f9174e 0x21a442f84170812) (w 0x1e6c20e444d8b52 0x98c1088cbd0c5f 0x11342d488691b6a 0x10dc317479b80b2)))) (q (q (q (w 0x1e6c0f882531966 0x2fc17282eb0176 0x11342d48869000e 0x19fc56182ee8f37) (w 0x11441fc84cf0cce 0x217c3cd87630822 0x1e6e02c85a910d2 0x30c62288bab07f1)) (q (w 0x10442d4886910be 0x16442f879b145e 0x106426c87628f37 0x104426d87629c27) (w 0x1e6c3368c3918aa 0x16a4434885f00b2 0x136c22d87628f37 0x385e04e8d889c2b))) (q (q (w 0x219442d82a9140d 0x104470a8c669c33 0x386e2d4886907de 0x18be00380bb0c5d) (w 0x31240f88d9b0c09 0x18bc3b184190f8e 0x116c26786670cfe 0xfe461c8617089a)) (q (w 0x21a43cd846d1c36 0xcca317c5a910be 0x19fc3e3479b9b72 0x1f1e1f984cf0cce) (w 0x1d8428e85250e9d 0x2ac45418cb90a02 0x1f7c24c863d0f62 0x319c11f84c3013a)))))))) (q (q (q (q (q (q (q (w 0x11ec239886f0c0a 0x1f1c1fc845f196a 0x312420e85df0052 0x2174434885f10c6) (w 0x21841fd860710ce 0x9ec30e8873089a 0x16a4317861b1946 0x21d228ec62f16c2)) (q (w 0x9843a7c8590d4e 0x18be2d4862f0c36 0x301a3b0c4db18cd 0x1d843b147c78a4e) (w 0x14741f784110c5e 0x322a28ec5a910d2 0xfb42088e150d8a 0x17f46fb462f8a3a))) (q (q (w 0x3154624846d1946 0x217c709862f07f2 0x19ec22685a910d2 0x3842317c51d0cfa) (w 0x36d42fe85d9005e 0x14742d48ca304f6 0x217c1fc846d08a2 0x147433e867b10d2)) (q (w 0x1a9c42c47618b52 0x1d842088a2f180f 0x16a442f862f0cda 0x32ac603462f90ea) (w 0x1a7419a47618b52 0x199c33480bf05de 0x359a6fbc5a91892 0x1d846da8df704ae)))) (q (q (q (w 0xb462485fd0bea 0x2fc3b18411005e 0x18bc33386691c26 0x11342d4885f10ea) (w 0x1b2470c45f58a3a 0xfec14b88550d8e 0x21bc30b828110c2 0x14742fa82591b36)) (q (w 0x359a317c44d0b52 0x302460347618d8a 0x1b146fe863308da 0x21d42d4885f0c5e) (w 0x18be28e85f5000a 0x215411982371c2d 0x97c02a8db515c2 0x186a6fbc86104f6))) (q (q (w 0x19b42fa80051c2a 0x37da708c5a90c5e 0x176402c8ca3089a 0x384412c8db50bfa) (w 0x18bc334867d0bea 0x147436285a90a3a 0x18ac2fb83f8889b 0x18141f68c8a8a3b)) (q (w 0x30e433e85f58a3a 0x35046da82df0cd2 0x16412f82591946 0x8e4434885f000a) (w 0x11344eb85a90bba 0x2fc10e876284b3 0x32ac333866904c6 0x874131462b8cfa))))) (q (q (q (q (w 0x19a405f82e30ec6 0x19fc2fa462f8cce 0x18446da862b0c5e 0x8e4434885f04f6) (w 0x11344eb85a90bba 0xe0413145f584b2 0x7dc317830f0632 0x16a422685dd04b2)) (q (w 0xa2c3538a1e8c23 0x1d8a308c8750c22 0x18be05f862b905a 0x30e434385fb18a9) (w 0x21a442f862f0cd2 0x95c2fa8ca304b2 0x177411c86111b6a 0x17d622689d70b52))) (q (q (w 0x18ac00382eb1a81 0x17d4336462b8bba 0x36d412982570c56 0x177411c82590c22) (w 0x96622689d70b52 0x7dc10d8df905dd 0x18ac22c8d8c8beb 0x16a412c861b089a)) (q (w 0xd146ac461190aa 0xc84028824d067a 0x1eec3758739051e 0x2743ef82ab0c7e) (w 0x18441ba82e910ae 0x19a416985f510aa 0xfbc21e84430d0e 0x219c42888730c0a)))) (q (q (q (w 0x8e40ff85df0c0e 0x187422689d70bba 0xa0413481f710de 0x185c2368633050e) (w 0x199a2fac5a904b2 0x17ec1fc867b099e 0x964236844d13ae 0x17d442f88690b52)) (q (w 0x185c22689d70c8e 0x30e22fac5a904b2 0x366c28e8db505ca 0x177411c886910be) (w 0x96430b844d13ae 0x22da28ec5f50b52 0xfe2308c3ef0cf6 0x199c3088c670bf6))) (q (q (w 0x275c434885f017e 0x16a412c846d089a 0x22fa2fac51d0bea 0x19a461c83f90bf6) (w 0x185c236851d0bea 0x16a422689d704b2 0xa5a12cc86910be 0x149c406444d8566)) (q (w 0x10f4302451d9206 0x148429388188beb 0x209429189768c23 0x14cc40b46118c22) (w 0xfcc25f462b92b6 0x18ac4b444bf87de 0x148c4a3462b8c22 0x2a8c52a462f902a)))))) (q (q (q (q (q (w 0x144421b8c26905b 0x25c4291881e90ab 0x2a8e3e0866c917f 0xcd419880bb05e5) (w 0x21cc299886485e7 0x216c40286c90d9e 0x36360da87b698ab 0x36ca6fbc253052d)) (q (w 0x148443180f309ae 0xf407e81449b67 0x384612f82969bf3 0xa62709c25910e1) (w 0x2f2a70ac23f0472 0x8446d74e1787fe 0x347a70cc5b90f82 0x386e1c0838304b6))) (q (q (w 0x28ac3ef81a910c9 0x387602b806e9457 0x387e16282c9060d 0x299a710c0cf028d) (w 0x2daa533c38d0342 0x3d443e4b6b8a7a 0xf7c2d74e2381de 0x230e1ee88c28b5f)) (q (w 0x18c245ac0571169 0x16ec62e46318b7a 0x32ee1ad8cba98bb 0x27ea515ca2b1b29) (w 0x3dc71149fb87b6 0x226600988989b2b 0x35aa6f1c10d1bc5 0x2c5d24d6b946a)))) (q (q (q (w 0x319e56a8c66974b 0x33fa675c52319d5 0x16d44f94cff9692 0x22be2da88ae93e7) (w 0x45a452c5b31149 0x2262089c113000e 0x3469a411783fa 0x2ae0d380aa9133)) (q (w 0x22e36c86ed0115 0x1bb64bc8189109d 0x19a269ac8f91b59 0x360a6d6cc390d0e) (w 0x2ffc20e4e2388aa 0x34825ffc9d70b52 0x125c4004e2588aa 0xd4c6d74e2792b2))) (q (q (w 0xffc2e64e2986b2 0x38b61ff87249c57 0x38be4ac83ff132d 0xcda718c30b0665) (w 0x16436a4e3385d6 0x176465e86049c6b 0x38e624a8e169c6f 0x38ee4cb85e11355)) (q (w 0x98a71ec6650b59 0x98e30b861500b2 0x35de6bb821903b9 0x38fe3f984991291) (w 0x26da720c02d1a3d 0x11b43194e4388aa 0x17844ce4e458c2e 0x4c69f4e47931e))))) (q (q (q (q (w 0x7f46d48e49801e 0x1e4a725c2b30572 0x2624004800f0026 0x36fe6df85dc9c9b) (w 0x393e00284590da9 0x39464b3867112d5 0x25ca729c4971c2d 0x11ec0374e558d9e)) (q (w 0x39661cf83809caf 0x36e272dc0ff0665 0x8543e04e5d85d2 0xba40e78e5f9b5a) (w 0x398e4d985609cc3 0x442732c58116f9 0x16e47144e67805a 0x3c00981e29c53))) (q (q (w 0x45a734c5b90012 0x4c0ee4e6b85b6 0x39be0fe800f1cdb 0x1cea277c4ef0d09) (w 0x1784347470d8e1a 0x36f66de83808e77 0x2b1a738cdab052d 0xfa61ef83db07d2)) (q (w 0x306a739c4d50ccd 0x5243704e7589aa 0x2b846274e778296 0x39ee22d85669cf3) (w 0xe141c183a71cd5 0x73c01583329cfb 0x39ac1994e7f85d2 0x2dc2740c02b0426)))) (q (q (q (w 0x144c28b8aa7086a 0xba416d868496e3 0x391414086168d0b 0x3a1611f8e369d07) (w 0xcca743c20d0531 0x86c1984e89820a 0x3a3626180369d17 0x39aa747c059090d)) (q (w 0x3a461998335042a 0x21c2749c2151b7d 0xae46574e958d46 0x3a5e1ff8860995f) (w 0x21b2057c3ff015d 0x21d43528c231a0e 0x3a66290886b10de 0x218c3528d0910d9))) (q (q (w 0x21cc35188711d32 0xe8c41485730d92 0x39ec3b14e9990ea 0x36cc4318df909aa) (w 0x308c28c8c550a42 0x218424a86a510da 0x21cc35188711d32 0x21ac1e086c9078a)) (q (w 0xe841cf8db50766 0x20a443a88650ae6 0x3156366886f0746 0x1a94438825910d9) (w 0x21d462a8db38d46 0x32be12e8cae98ab 0xd1c29380e313d1 0xb5e16b832293d3))))))) (q (q (q (q (q (q (w 0x37e66e48dcb1cd1 0x3a661ab83611cd1 0x90c7488e410661 0x8542ec85dd1596) (w 0x3a6e6268ba09c83 0x353274ec05916c1 0x201a6a6c4ff0212 0x2440d800f0026)) (q (w 0x243d74e9f9036 0x3a864bf8013001e 0x3a8e009800903bd 0xd741ac8e691b59) (w 0x3c004888e9d4b 0x2352753c94d0026 0x223a754c94f040a 0x27142e54eab80f2))) (q (q (w 0x376e6ed87e6938b 0xa62756c4b507f1 0x1e44aa4eaf844e 0x1aa447e4eb18ffa) (w 0x37440b4eb38d56 0x8143ce4eb581d6 0x4c00488948f3b 0x66c3ed4eb7801e)) (q (w 0x37c4794eb9833e 0x235a75dc80d10b2 0x3ad675a880b01be 0x3af60c5818f0fe5) (w 0x3ada75fc00f002d 0x243b94eb792da 0x25ee4bd800f0026 0x15826d3c0131b4d)))) (q (q (q (w 0x3b0626a8bb916e2 0x3b0e21b843f1359 0x3b16219843b1359 0x2ec0f0845710a9) (w 0x39d44d6866b0ba2 0xfe44fd84f9174e 0x2d247608b611d86 0x174626a85611772)) (q (w 0xc9242ac2a70775 0x1446984ec781d6 0x347c2894d31851e 0x3b2e35389789d93) (w 0x98430d8e3d0709 0x2e041904e3d8ace 0x25c435289789703 0x23d42e08e3d1d9b))) (q (q (w 0x8cc75b4ecf9d96 0xc2c14b829b1b76 0x25c2768c3850706 0x25e4769c6a508b6) (w 0x9745a14ecf9d9e 0x26f64de83b69dab 0x28dc2e5866f1601 0x27243728b650d1e)) (q (w 0x3b5e1698a369603 0x136c1c286131779 0x1a645d04ed98f0a 0x21c4a44edb9cba) (w 0x21945078b311176 0x2254083802b005a 0x1a944b88cd31db2 0x25e435189751d9e))))) (q (q (q (q (w 0x3a9276ececb11ea 0x3b7e1e0835319f2 0x2bf475b82570709 0x39fc76e83370426) (w 0x334c7678ed9112a 0x1a8c4ba86a512e2 0x334e76588f512f2 0x252276ec6990cd5)) (q (w 0x38944a44d639ac6 0x351c2434ee1810e 0x9241474ee388aa 0x3b4612e8ed09dcb) (w 0x3b9e26a8b6f141d 0x4246c8cd911291 0x25b45b08ec108aa 0x1412774ced11176))) (q (q (w 0x1cdc362877d0c22 0xd046ad832512e6 0x5fc06b80f51032 0x3bb615483ba9dd7) (w 0x3b86494896d1dc1 0x25c476888bb10ca 0x3b2c47a89790d4a 0x3bc607a817e9ddf)) (q (w 0x3bc440c80e314f5 0x3baa779c17b0302 0x3bcc771894907fe 0x256c777817b0302) (w 0x3b4445d82051dd2 0x25d476588f5121e 0x25e435289710d46 0x2e02768ccd311b2)))) (q (q (q (w 0x97445d89af040a 0xe041c182d30492 0x5ec1e28b2f0372 0x1a944b88ecb11ea) (w 0x1b2466988d912f2 0x26be76886cd12e6 0x25e43528ee112e1 0xa5a4d7c9af10ca)) (q (w 0x2e0612e837f0786 0x9745c082e31ce1 0x1c76889af1176 0x3b2c47a892912da) (w 0x1a944b886a312ea 0x184c33648bb92f2 0x26be3c284db156e 0x25c445d8895145e))) (q (q (w 0x25e435186a512ea 0x24a476588f51d9e 0x2e0625886529177 0x334e30b864b1d05) (w 0xcd2738c10702fd 0x35fc1994ecb9d02 0x347c6bf4ecf85d6 0x11ee23d86329aff)) (q (w 0x18a65a88629122d 0x2d4640e818d10d5 0x3b461bf83290529 0xf7c1ee83eb18cd) (w 0xe8412a8a1a9dc3 0x3ba6174866a9dc7 0x2cee1a08b3b182d 0x5ea775c0bb0a25)))))) (q (q (q (q (q (w 0x380c4864eef837a 0x3bce36586cf12ca 0x36b277ac487128d 0x23ca616cdb9185a) (w 0x3be61748ef78d4e 0x1874304861512c5 0x3bd2304c4470b46 0x1ec4320848d092a)) (q (w 0xcc40ff828f13b6 0x168c77c86690d32 0xaa44b586c712b6 0x1b2448686c512ca) (w 0x258a77ac609088e 0x168c124860b0c36 0x315c646460b888e 0x12544b18ef9928e))) (q (q (w 0x1ec432086a5091a 0x235c102828f13b6 0x168c304860b1dea 0xaa44b586c712b6) (w 0x1b2448686c512ca 0x123424a8ef88c17 0x11544a34ef592ca 0x18744d886151df3)) (q (w 0x3bd432186410b86 0x29843d886a512c6 0xaa4147872313b6 0x256c4b2890d12d6) (w 0x168c36386c50d92 0x1b6a77dc8d7040a 0x25ac19e83450c4a 0x11f42008023064a)))) (q (q (q (w 0x251a011c89112ba 0x190c212802308fe 0x2d943d885cd0c7e 0xa3c39089db0dca) (w 0x25a42f088d7040a 0x19dc16989f68047 0xbdc19e896b1b5a 0x8c15282a10dc6)) (q (w 0x814448895d0bc2 0x28da011c96911ae 0x100616987cb0e72 0xbdc33b8dad0d1e) (w 0x19542d387970dc6 0x1a8c4b349f78b46 0x22444ae89f71dfb 0x1b34486896b12d2))) (q (q (w 0xe54532811e93ef 0x1a8c2d387970dc6 0x2ace559848094cb 0x2e043298947091a) (w 0x654532861d0c12 0x22444ae817b10c6 0x24344b586cb12b6 0x1a8c2d34eff8d9a)) (q (w 0x179c2b78a950e5e 0x12344504f018a52 0x2e04329873f128e 0x20f430e86091782) (w 0x3bfc0c081bf14ca 0x248c345862b1e02 0x256c4b4889112ba 0x1b34486896b0d96))))) (q (q (q (q (w 0x1a422e1c5c30bbe 0xbdc33b8dad0802 0x259c2d387970dc6 0x8144fb85c30d46) (w 0x22444ae88d71516 0x24344b589690b46 0xba461644018d9a 0x1a8c353896711e6)) (q (w 0x1fc420085c392d6 0xa2c151829f054e 0x1b3448685c10b46 0x19dc2c44401853a) (w 0x2cd447945898ce2 0x24344b5838f0c13 0x1a9c304468b8d9a 0x228645c860992d6))) (q (q (w 0x25944b1829d0802 0x27de2b587548803 0x258a532c3511935 0x97477b4b818c12) (w 0x258c2d18b8119a6 0xc92616c96b1703 0x1cfc16c8a75015a 0x34f277fc3b71bea)) (q (w 0x1a3c3e587391dae 0x1e5c3968eff0d6a 0x1a9c2e185a711ae 0x80c2f4834f0d46) (w 0x25a42e085a303ca 0x2594366890d12d6 0x79661688b90802 0x3bfc16982f71b59)))) (q (q (q (w 0xe5463842039bea 0x814396820318e3 0x169c46b8a8b0f2e 0x1a8c35385c312ce) (w 0x17042d1889112ba 0x2594366890d12d6 0x79461688b90802 0x10ac31186ee83cb)) (q (w 0x190c31f86710cea 0x1d144e48adb0d1e 0xeda200c3b70e86 0xa5a33ac69313a2) (w 0x23cc4e8c25d19a6 0x37d276bc38f1beb 0x5ec4314df58d4e 0x2952780c181032a))) (q (q (w 0x100433a4f0381f6 0x19d6522868e8803 0x2282522c6b50d72 0x31a2782c29d0552) (w 0x19c43774c698936 0x1a4c34785290a5e 0x1bbe6fa896a8ce3 0x9a4783c0510499)) (q (w 0x170c01182491c8a 0x1d4c38e86ef1172 0x169c3ca87970e5e 0x25ac35186a712ce) (w 0x18d44b185c10b46 0x2e84728402383ca 0x363431541e58cde 0x1d4e367896913ca)))))))))) (q (q (w 0x8c784c6a512d5 0x3c2e78083bc8047 0x25aa786c2ed19f5 0x3c1c1474f0f8d4e) (w 0x19042e286251e0f 0x1e5c38e8ef50c86 0x22e477e86550b4e 0x2b6c78788f313a2)) (w 0x168c39f874513b6 0x25944b586c712b6 0x17164b180230d8a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1425454),(17,1117010362245079126),(26,12215115830),(27,1720413),(34,7822338328240803946633),(38,927841582420713503),(41,1058456975657246890),(54,66498447071048940081250442),(68,73450729886136926427529384),(69,193138595101796551330933850118),(85,4464548965583463874585),(87,465561775529117575319551556915063255744546),(97,136355885326525),(100,123615100291544634567647238),(137,963870386419859607),(139,1026919683100868776),(143,11806479223652350337056),(150,14563926169),(184,240186967199489090452979965979),(186,106113543618705),(203,7121222423158889545867),(215,117269494144196338226946082),(221,8412728729037172129949),(228,972895731106570441),(231,1094477526137757862),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,68312204856963839812345942),(244,14905419600110310195234),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(254,107214464712872),(257,3412351615863055390417941695800691973926813734),(260,7261830577983853547571568783458310),(261,10847144907794660253702),(272,819750800968704134),(273,1035927981531660455),(274,1035923583082487945),(275,1035927981128999046),(276,1035927981531652230),(294,10994736881380184383498),(300,1094503917570736158),(305,8707921672960638042284),(306,1053937981860438154),(307,1053944579131490442),(362,103916399665322),(363,11437499272096421175318),(364,11289920815357093109778),(366,828762948898046099),(375,837769598330101906),(376,1089971177462849682),(377,8929061902373466046630),(378,1089973376620322962),(383,931043344219167655751412547668),(386,12550840490),(387,819754099772031030),(439,1116998273120755879),(456,7084252354570109820987),(479,100060860170257),(498,14794739153262386675778),(500,131957167513787),(512,1393961290351249313963977416783795521472364592),(513,12027736546106405347334),(514,12027736550504451858438),(525,1035945575865450695),(526,963883583378350214),(527,1035941177416278150),(528,1035945575462789254),(548,132505044304017),(550,106114617548970),(558,128656954998922),(562,13429788191944845434924),(566,129207784546474),(573,131957301543053),(584,13577366650333038239821),(594,12987052816778589241376),(595,8412728724089973891266),(598,132506252337354),(601,8412728724089973784721),(603,96768768532615),(607,1080981022584717456),(611,1522279351851835410),(614,995413729444282515),(622,1089988771796639890),(626,129205167079563),(631,134706416476340),(638,73752592536779443454320793),(654,9150422813659485626426),(662,133605831155925),(666,132502896590993),(669,118211795427475),(676,8412728726838417309849),(681,601711705396749296539289641154),(683,1117015867454570648),(684,133603280773267),(687,14764630091),(708,2535600817310957248905853299654690),(713,129205234262191),(715,1013428127752528022),(722,194620672491619),(723,194621209395299),(725,1117015867454570701),(726,16242229475),(727,16242262243),(728,125903880405126),(731,13724936101522781667380),(737,74961887336312091037778006),(738,97024192707975730952847408),(744,133606301008087),(759,13282160193960348811304),(760,13282196222757367775272),(761,13282196226605859799080),(762,1117024664621293736),(767,1117024664621465800),(768,1117024664621465768),(769,616567892894588971334980010152),(770,1117024664621220008),(772,1058463571988832342),(773,616567589703331354363032068143),(776,1117015863091470423),(787,2271899778577775247328590166507564),(788,8855301942176215605295),(789,1117015867252736089),(791,7896134288640320413774),(792,130307833176236),(793,131957301805228),(804,1085496716705743018),(812,93696068076206599713513494),(815,129208120107143),(824,511805451490959625125371258183387267481656),(826,36574286196933771651383344),(828,100616656593031),(832,136355885498580),(833,136355885498548),(834,1103498469489172659),(835,136355885252788),(837,72846451565363140290592829),(855,1751968432419323962),(873,14351864145614343323654),(874,1035945575932575878),(875,14499438098204019736582),(876,14647012050793696149510),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,14942159955973048975366),(880,15089733908562725388294),(881,15089887040847405711394),(882,3449143),(883,3023169),(884,3514655),(885,3547439),(886,1008892086759727135),(887,1058470171608735830),(888,1094503917571219669),(889,3449113),(890,3514649),(891,3547417),(893,3350811),(894,3547421),(895,3383583),(898,2810177),(899,3547423),(900,2271889873848535090615370251567138),(901,14647165183078376472610),(902,11695686131284848214050),(903,14499591248083033849922),(904,1837536825339363386),(905,6936818046562217615533),(907,3186987),(910,3350827),(911,1445681871819456550),(914,26599578134329822517215302),(915,3186995),(918,3350835),(919,3187043),(920,2892087),(921,2548015),(924,3547447),(925,13872496542763753201720),(926,80273610948675),(932,3547457),(933,3252551),(934,131957167767754),(935,12483543070),(936,3285347),(937,62478746369369425877907701363706224726),(938,14942313105852063088706),(939,15052993570294320398402),(941,3318091),(942,2908499),(943,15772287183),(944,1121525514999652522),(945,711649014735487006),(947,851282596369686674),(949,1040455772629557383),(950,11437373169657520209951),(951,3187027),(953,1035908187906162790),(955,1026942224498704541),(956,1544788004676763680),(958,3514711),(960,1089951383434608754),(962,16309108883),(965,3023201),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,2941281),(973,9150679559526484951190),(974,31435871654542306642878486),(978,15772385487),(979,1044962122311327951),(982,100616052662407),(983,1053922586415644778),(986,14161272979),(987,100616052662425),(988,6494033124652764766344),(992,15705358563),(994,36574286124867380446691360),(995,4464634531228745654297),(998,1544791853705740358),(999,87421443252359),(1000,122408203798455938494070850),(1001,222109000089699),(1002,3416445),(1003,15772426445),(1004,101167352135719),(1008,1302551),(1009,8892357580805304344770),(1027,684627416971264024),(1046,6752183951195412414550),(1065,9039999102784299049162),(1066,11806208974138395328529),(1083,1094493471136735379),(1084,10671562899),(1086,819735405792378934),(1088,837749804301860922),(1090,864771402066083904),(1092,129205234262155),(1093,837771247530205330),(1095,927821796849270862),(1097,963869287847886934),(1098,1008886590141939808),(1099,74962440756647601322213550),(1100,1089973926376104075),(1102,11806208973589243494429),(1104,1058463571988103214),(1106,2454431560583041301546289728946210),(1107,1035943925054292115),(1109,98967590600828),(1111,2535600817311215543840439949131810),(1114,111611974123661),(1115,614091710584585833374241325254),(1117,15033229408),(1118,1121529913046376658),(1119,8634085116382599127127),(1120,16309256339),(1121,116009685147786),(1122,14429708423),(1124,1035927981598785670),(1176,1053945129088696458),(1213,1035926881885814886),(1226,9150621011629736509529),(1238,133605160050886),(1239,1094503914618110099),(1240,12322934001327489499206),(1241,1026942225639678146),(1242,13893189713),(1243,13893189833),(1244,133603280773303),(1245,3383655),(1246,257522661627068779292225044518),(1247,2629919),(1248,1445673074652561430),(1249,932356735510749238),(1250,1364647868610920486),(1251,9150621011627119288416),(1252,3449209),(1253,9150593972441799458873),(1254,9150666047626010296409),(1255,29319698112935438443741216),(1256,129207784399023),(1257,1697919189174255696),(1258,9150593986187708997784),(1259,1094503917638443206),(1260,8412692696941886718105),(1261,3383599),(1262,29319698112917294823981078),(1263,299615645461932312132019552281),(1264,36574286124865180886564896),(1265,12986944725439260139551),(1266,13872496542763753201752),(1267,13577312604388730871887),(1268,4464580488031405129753),(1269,15532703509397612847192),(1270,1058469621786099919),(1271,36573843430029008950460454),(1272,36574286196931022469922886),(1273,2535581007851665260734022372622370),(1274,3481959),(1275,1002769214442806694868157005890),(1276,129207381934287),(1277,1026942225639629000),(1278,74962256293719262832951494),(1279,118211393175687),(1280,133605428486346),(1281,1026938926433222791),(1282,8412692695292820635842),(1283,581900129045338900901715820592),(1284,8412670175645416308881),(1285,1094475876802961555),(1286,73450766883216111613165715),(1287,129205167055014),(1288,1058448729051619463),(1289,11142297321521979711530),(1290,1094477526137757846),(1291,13893156945),(1292,13577735992232330985520),(1293,1094478076094898346),(1294,11806425149669892284448),(1295,8670739917045080899614),(1296,101167352135703),(1297,87971601784967),(1298,1040450275608043655),(1299,13893157003),(1300,1040440377856114857),(1301,1008911880251637793),(1302,1044962120431952007),(1303,8965991420966902775942),(1304,123708951281809),(1305,123705729663121),(1306,14429905055),(1307,11437526296992653131814),(1308,1094498968695120022),(1309,11806479192865622130736),(1310,136355885252793),(1311,118211527385238),(1312,1661885444017373222),(1313,34156139369264188121284678),(1314,37783396483986936012668976),(1315,36574175493949131160223792),(1316,837771247731761298),(1317,914316493377355804),(1318,1044962122311065775),(1319,851266649557827642),(1320,118208238706841),(1321,720663361822048310),(1322,963850593868234838),(1323,3514721),(1324,2892097),(1325,1445708812874547232),(1326,3481935),(1327,75263048690878600000471176),(1328,3514703),(1329,29319845686869884500394006),(1330,11806461196059701379097),(1331,29319845686888028321480733),(1332,80273610948732),(1333,8412728729037776216258),(1334,1040449725382910154),(1335,12953313433),(1336,1695939),(1337,64080595611984007657504902),(1338,3383607),(1339,36574286084320138514333728),(1340,2629943),(1341,19647073926779507122053142),(1342,2810167),(1343,3449175),(1344,26599578080260235488083990),(1345,3383639),(1346,3088727),(1347,2547999),(1348,96768768712843),(1349,9150548936445525671993),(1350,1040432131183337622),(1351,8671005642625087791238),(1352,2892119),(1353,869293696008290350),(1354,14315123807345938333762),(1355,12214255646),(1356,87971601784979),(1357,133606032556210),(1358,16309330098),(1359,29319845722916825407553568),(1360,118761685434515),(1361,1094503367748239538),(1362,1058448728581857446),(1363,14430003350),(1364,1062978718233223343),(1365,118209782218911),(1366,1094504467595583658),(1367,127005875372207),(1368,3383631),(1369,29319845686895725909688352),(1370,1094503917571162290),(1371,133603213525139),(1372,1058472920455176331),(1373,1053958323832209555),(1374,106115422896285),(1375,120960373612683),(1376,127005875364010),(1377,100617327722526),(1378,85766269542459),(1379,8855495625551522644155),(1380,1053928081825734717),(1381,15503745190),(1382,13208413754460270542886),(1383,1094493471136465043),(1384,116560246309013),(1385,923325895078477964),(1386,16309330130),(1387,102816149790859),(1388,842274297670213779),(1389,3481969),(1390,1040450275608486035),(1391,129206173802669),(1392,131957301846188),(1393,1080987070167130256),(1394,127007553347719),(1395,1116994424628682904),(1396,11806208971939372072977),(1397,6494024117452704669832),(1398,118211460325511),(1399,87421711753366),(1400,1116998273120780461),(1401,7933032294136094572679),(1402,103366643761203),(1403,103366642786347),(1404,1544801199621603384),(1405,15772385485),(1406,12550873269),(1407,102816149790893),(1408,8539496118570289373311757392994342),(1409,2028404384168011861222355525255174),(1410,13872496542762679066649),(1411,1400686012351053880),(1412,977380085656101010),(1413,977373487780929670),(1414,9150639008432972570679),(1415,12953313437),(1416,114363102060679),(1417,1008927826727501980),(1418,11806758478165328724000),(1419,1116976274834137143),(1420,74962256293719262833090758),(1421,111612981035147),(1422,13893214406),(1423,36574286156395326617550880),(1424,13872496542762075086873),(1425,14429708435),(1426,129207046365319),(1427,12282224787),(1428,13208332681418425950255),(1429,133605428469962),(1430,114363102470279),(1431,74961665682618988334882871),(1432,15772278982),(1433,931000429492393648415188647990),(1434,129205167063215),(1435,7084261359569871495198),(1436,14430060691),(1437,279794095952431733781381193750),(1438,19647258430258388293386262),(1439,842270998598623402),(1440,12685009069),(1441,11745444009),(1442,7121204408759574691976),(1443,132505044328583),(1444,195),(1445,15772303567),(1446,1693481561116835896),(1447,7416487435123968778406),(1448,8486213926217247629345),(1449,15100797075),(1450,9150449786876590481433),(1451,1589832797848731696),(1452,11208482951),(1453,972895730905194646),(1454,1013428127551529110),(1455,864770298594459695),(1456,16309215434),(1457,13577366650333239574576),(1458,3449191),(1459,127008023109834),(1460,34156139261156903793066016),(1461,8412728729038313152706),(1462,129207717478605),(1463,118211594215559),(1464,8412710711340798935190),(1465,8412710711340798976150),(1466,15101304991),(1467,8855301946026721869968),(1468,927847080649941009),(1469,1103501219409182857),(1470,8412728726839155589314),(1471,968389382498336903),(1472,7895994662209069015126),(1473,1026944424931295426),(1474,13872496542762007986201),(1475,1080993118353596618),(1476,136902083346496),(1477,1693488158186733624),(1478,1035929630799093894),(1479,69519986937908557633470598),(1480,8486326530506415587462),(1481,1094477526070509718),(1482,133603213631658),(1483,106115422855338),(1484,15100797073),(1485,1103487474507022492),(1486,977398780709625990),(1487,819708462119526417),(1488,1099011914909311159),(1489,133605160050838),(1490,8412683683694915035271),(1491,133605831188693),(1492,1121529911972421813),(1493,16309305557),(1494,129206576603334),(1495,71032804631083553853587650),(1496,12986944727638752886809),(1497,118211594494102),(1498,19647110851799450076315670),(1499,34155991763778151360233489),(1500,1720525),(1501,10551929440923711389721),(1502,1094498968359362743),(1503,127007620407462),(1504,11806479192865420607517),(1505,1058470721096212658),(1506,36573843362462369485094944),(1507,7674741838960152158348),(1508,1544788004408262688),(1509,29319698144468883111936022),(1510,134702725243050),(1511,10551803340134145040406),(1512,1040449725517127830),(1513,1013413832088191132),(1514,8965991421517195460742),(1515,87421443293329),(1516,129207180632271),(1517,10671595665),(1518,118208171548817),(1519,1589814654229102662),(1520,29319698112943136233275424),(1521,1292563883072307222),(1522,26599578080272879938953242),(1523,1094503914618151051),(1524,1085494518957285542),(1525,1085494518957400233),(1526,12986944725439193096224),(1527,118211593429015),(1528,1035925232752582790),(1529,109413152407687),(1530,1040449725516931207),(1531,29319661219450040407744537),(1532,1540347076943732806),(1533,55616491349509745386070151),(1534,11326598117525976858630),(1535,73450914556265487358607560),(1536,127558852821127),(1537,136355885252797),(1538,1089995918286594247),(1539,102265185607710),(1540,73450914385104509913620614),(1541,557137701925110516157045162118),(1542,13960339661),(1543,1094493471136932041),(1544,100949475365906288218857546),(1545,16443416786),(1546,37782510927659966457446429),(1547,96718234826095207838384153),(1548,1302561),(1549,118761685926023),(1550,14765646029),(1551,1040450275608510671),(1552,55497419007051623021921723318199173186),(1553,309521583996816496009782427728),(1554,13355966599),(1555,69521204589670402503540930),(1556,109413756493959),(1557,13577312604388260962352),(1558,963866534639067222),(1559,8486331036855090659496),(1560,73450914538248339331809474),(1561,132502896558225),(1562,10551929453568162258970),(1563,454634856505789179925252620882860688588866),(1564,133605831123122),(1565,13208413754460270772294),(1566,129205569806509),(1567,29319845722928921511723030),(1568,869295345343209638),(1569,950360688727310483),(1570,1044962122311065769),(1571,1121523315976364201),(1572,70126220951341723301773506),(1573,1040455772629418119),(1574,134702725243058),(1575,129206576603275),(1576,1044962122311000233),(1577,15100797085),(1578,8265010643666361106462),(1579,129206576603341),(1580,71032804631083553853604034),(1581,106113543643286),(1582,1080992019110232231),(1583,1121529911972389045),(1584,29319845722928921377816598),(1585,614085967264501865862003212471),(1586,129207381934285),(1587,1117026313418997970),(1588,13577366650333038387277),(1589,12214689846),(1590,12214755382),(1591,1585388571379564576),(1592,123617277192009961460531234),(1593,8670987639222433071242),(1594,1022417731398590602),(1595,1040432681274515591),(1596,118208238706823),(1597,299615645461891771489036132384),(1598,134705946730703),(1599,1094475876803010707),(1600,1013428126947156118),(1601,1540352024746057750),(1602,16309256407),(1603,1504311682318065738),(1604,12618009843415447429145),(1605,8966198612941531087050),(1606,1080993118353481932),(1607,1049465722005741770),(1608,1094478076094881962),(1609,7121294492848293650486),(1610,4929207435329698817189611755372738),(1611,34155991687204313848217632),(1612,827042477460455760500823244872),(1613,11806353092076122865689),(1614,8966203116541158547657),(1615,824258249557745814),(1616,74962366992199753001500882),(1617,1094504467595583690),(1618,972895730301067417),(1619,6775144348107096136484854834585618),(1620,103375628089503363965288518),(1621,1121529913046163637),(1622,15772385419),(1623,8671010152272834715817),(1624,9150404751430072582169),(1625,8560329705972183711912),(1626,132506923581645),(1627,68915893012521213693763723),(1628,100957481266335730660638790),(1629,869296444452053046),(1630,127008761258150),(1631,8154397742012795330696),(1632,1445708812874612768),(1633,69823878752919380542677186),(1634,1040450275608019079),(1635,1085496717980852429),(1636,133606435119243),(1637,1040455772226904199),(1638,9187505488733838868674),(1639,1121530463204868153),(1640,131957167767759),(1641,129207784317098),(1642,8929066404873313271954),(1643,1094503917571096746),(1644,1089973926376063122),(1645,972895730502123655),(1646,9187505488733100589209),(1647,547234786332095281645961289864),(1648,1950157048700657686),(1649,129205167079599),(1650,299615645461932312131952443417),(1651,11806479192865622130720),(1652,11806479192865622065184),(1653,3579060207452397232153),(1654,1026931779138240669),(1655,842273746773524627),(1656,65288783422205408773849233),(1657,75263602025646816876478609),(1658,1040445877025063113),(1659,74961998039302230899302598),(1660,8966176069101918019757),(1661,133605830836371),(1662,1661881594988331040),(1663,125358352974024),(1664,11745443879),(1665,247614002861602096447494873094),(1666,827043686792193826090004348998),(1667,15772278865),(1668,133606435119311),(1669,5829873742162616893457),(1670,102266796220470),(1671,136355885252777),(1672,1085481323207401670),(1673,1121523315976249510),(1674,7969961822627082592394),(1675,571996609764109550677930729494),(1676,864795044317855900),(1677,864795044317896860),(1678,14765351051),(1679,873796744135131270),(1680,125358218756290),(1681,8966135548799832473746),(1682,1121496924475826326),(1683,118208238706835),(1684,8486470663288824971398),(1685,8486470661086043594886),(1686,133605831139506),(1687,133605831139509),(1688,3367548648892260790728930442054176270729756678),(1689,8966135551548611543186),(1690,837768498281513018),(1691,11806704430571753766944),(1692,1040432681274695830),(1693,125358218690699),(1694,7896008173006608670781),(1695,873794544776331398),(1696,8523413684433464967302),(1697,11806208973588706598929),(1698,968391031765778567),(1699,67707557569739948162424879),(1700,8929093429220057890962),(1701,131957301944492),(1702,7932816107608877383704),(1703,1040455773166624934),(1704,69823878766432928203858114),(1705,69823804979453883109982342),(1706,129207784562858),(1707,68311946525965274389201002),(1708,11031603344631304355874),(1709,279794095952418218034696757270),(1710,8855446083207178027152),(1711,125908511481958),(1712,1445686270402904102),(1713,1008919575893114927),(1714,130305685299339),(1715,1080993118353318058),(1716,118210788769881),(1717,100615985381462),(1718,1040455769877831815),(1719,133055269912722),(1720,963870386017198219),(1721,106115422896289),(1722,111225787599529899735777297),(1723,58639691477383589835980938),(1724,1089992620221554834),(1725,579424854795101851275612274862),(1726,8486511180284925698087),(1727,73753440987893553203069062),(1728,1121528813870399654),(1729,123708951314577),(1730,74051170959814380025741344),(1731,1080977169931173935),(1732,86871082917935),(1733,113260302041135),(1734,106115154305177),(1735,13577312602188029493265),(1736,1008919576832639023),(1737,12617969311018801094687),(1738,716156463526002742),(1739,7600896314770914394139),(1740,12987070831177165439005),(1741,1085496717980573866),(1742,113261375897744),(1743,7600923311624432263215),(1744,1121530461661241528),(1745,927847086958313519),(1746,8929021365024385925136),(1747,8929251051358054056050),(1748,8412584591307564245127),(1749,564559297937638673671957897362),(1750,1117026313418735794),(1751,8412526042313250930856),(1752,56523923687580202316316702),(1753,127004197232670),(1754,810742502202261534),(1755,864790096045736000),(1756,1117026313418776754),(1757,12550791341),(1758,111063292403859),(1759,8523413693231168536710),(1760,127007083249801),(1761,1094503917571063974),(1762,8486466149785069477952),(1763,1094503917638443174),(1764,102816753819818),(1765,101716571013289),(1766,65289410570967669760229511),(1767,837765749569536138),(1768,1080977166776803345),(1769,123705729687702),(1770,100617126535303),(1771,9150287705671201398812),(1772,833266548525547670),(1773,927843787483856943),(1774,73450730012249808406995078),(1775,968376735967305887),(1776,7932924197847889428614),(1777,968374537145409671),(1778,873796744672002182),(1779,8486321976872633163830),(1780,53199082463666751790989448),(1781,96768768680071),(1782,1058470170803527855),(1783,29319845718421472788291606),(1784,65289927304997658451706002),(1785,127005405601927),(1786,8670987645818764238934),(1787,129204428857517),(1788,8375664084311025746090),(1789,1085496717980590253),(1790,129758144512139),(1791,12987016787981905813536),(1792,13577348635934797389872),(1793,111225640025577860217970735),(1794,65289410570967669760229521),(1795,65289410719586457463455889),(1796,73450656274812013314064562),(1797,2810159),(1798,72846193301957052991029393),(1799,1094503917571219657),(1800,129204428857483),(1801,1058472916629209118),(1802,15637799081),(1803,255044967790932805512935505942),(1804,70730536080009972552138919),(1805,7158183480145334165638),(1806,918845935957803149),(1807,7121262966551994310710),(1808,65288783476248604570755208),(1809,129207717453969),(1810,129207918780610),(1811,927820696397815889),(1812,68613661539609205741576364),(1813,13208337187767973437478),(1814,31133086873891927057096778),(1815,1035941172315086919),(1816,851281496925184150),(1817,1094475325906272403),(1818,8486466158037581258886),(1819,9150666051479267508390),(1820,279805582297415733729370046486),(1821,1117019159747502185),(1822,1058472369826783371),(1823,8265069165717538734161),(1824,571997215260334315930247307402),(1825,15772278985),(1826,1080993118353195178),(1827,9150639029324163661929),(1828,68915929865478614002499718),(1829,1026926829993599151),(1830,1116991675178483832),(1831,1058472370632253579),(1832,1089988765688963158),(1833,255044967790932804960025493521),(1834,131954348261472),(1835,1067447680156934282),(1836,106115422920882),(1837,968375087236792473),(1838,9150679559526753444023),(1839,614091710362990689268201234599),(1840,614091710363008705866069606569),(1841,1026940026146660546),(1842,68917073748281861346967709),(1843,7896102766745155199122),(1844,124806650757288),(1845,8412557571359201657000),(1846,564559297457987292910505246854),(1847,8412526040113757872262),(1848,12282224775),(1849,134156727894231),(1850,133605160050823),(1851,123615100178952994481725446),(1852,8855504637698780790923),(1853,15772303499),(1854,8412557571358597644445),(1855,1094477526137757831),(1856,68915671629080378624761991),(1857,1080993118353236138),(1858,74962256302728111354945702),(1859,100617126535337),(1860,968375087236792467),(1861,1040432681274720431),(1862,761939),(1863,114363102224523),(1864,69823878640316744065187990),(1865,69823804974949733793865862),(1866,133051511185438),(1867,7600770183740147687454),(1868,1121521114201645228),(1869,8966135536155247419570),(1870,133605092581515),(1871,810742502202212376),(1872,1053941280395296874),(1873,68915929865476964667949194),(1874,73449364818067722708861100),(1875,927840490828922958),(1876,8486430115490425069607),(1877,7600716159789226647569),(1878,72846193301957052722593937),(1879,8486322025807343845510),(1880,1089984369185931311),(1881,15704998003),(1882,963870386016215063),(1883,1008905284121591904),(1884,684626314707345437),(1885,7896044219949998620695),(1886,1008885483583037465),(1887,564555065922452710034360025104),(1888,133605965357206),(1889,133606300901577),(1890,133605092892873),(1891,11437373169657520111647),(1892,65289927305004256930644102),(1893,68915671629080378624622727),(1894,15705309280),(1895,1099011912090706067),(1896,56826413437437686773571754),(1897,1008917926290366560),(1898,129205167055017),(1899,581900130668931617958685843517),(1900,8966176068551893729427),(1901,1094498966815842487),(1902,1121529911972405426),(1903,73450914380600910689001650),(1904,16644989123),(1905,8965986917367544127627),(1906,1360181098931675174),(1907,8966176083945324929159),(1908,1099011913835569335),(1909,972895731106341011),(1910,11806425149670160719904),(1911,15101075615),(1912,10671562887),(1913,911191878887144663699973390383),(1914,72544220164523564011798609),(1915,117660227444822),(1916,1058463573800042574),(1917,5050849884656005345968981088264234),(1918,133055269281878),(1919,50845283194418189563467149586377080870),(1920,963823652343128097),(1921,64684283546847404457279574),(1922,8670933547091925409841),(1923,747805852612901954708832616486),(1924,14362173526),(1925,96721961212530328882053168),(1926,133605830910099),(1927,14362001467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575936,get4 s2575936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a64b58f0119d1 0x38f2788cefd12d5 0x7c44618e4500b2 0x2ef404481cf142a) (w 0x1b8c1348e449e27 0x3bec19d833f0492 0x169c3cb8f1311ae 0x257478886550c16)) (q (w 0x3c2c19c85c11122 0x33a447989d11172 0x256c364890d0b8a 0x258c01186c50d8e) (w 0x37d445c45c58b46 0x24344b285c50552 0x168c4b186c50d92 0x8e784802312d6))) (q (q (w 0x15ae2b7856b0ead 0x9a42e2c2491c89 0x3904545868e8c17 0x7fc2ec8e370bbe) (w 0x37f41248257051e 0x25842d1895f0c2e 0x1b2c36389690046 0x1d0c4e4873f13b6)) (q (w 0xe642ef840099d3 0x8040ff85890bb2 0x235c54582d30642 0x19bc72881e50cd2) (w 0x2584448895d1246 0x1b1c4b483b30046 0x258c77b89d11172 0x100636589650b46)))) (q (q (q (w 0x9246fac45b0c35 0x7fc017828f14aa 0x177c78685d913ae 0x1874351863f12ce) (w 0x29d456d840119d2 0x258439f874513b6 0x274445c83b30046 0x25942d189631dee)) (q (w 0x9847814ce98d96 0x2b641348e451d22 0xd441a588170dc6 0x257419c834f1516) (w 0x25842d1889112be 0x16943cb89630766 0x1b1c4b486cb0046 0x1b94200868e9c83))) (q (q (w 0x7fc78387211392 0x1b8c11585ed1c6e 0x39041db83950732 0xdd44e888b919d2) (w 0x168c448895d1dee 0x1e5c38e896312c2 0x1b2c4b280230b4a 0x2f32200c6c712d2)) (q (w 0x73c6d688c304c2 0x2e841748bbd142a 0x14bc5f64bcd9cba 0x27de2b789f697db) (w 0x17c2674c61d1bf9 0x177c24e8cb30456 0x1ac45d0863f0c82 0x344c44945f18cde))))) (q (q (q (q (w 0x185c783825703fe 0x25842d1861d0c4a 0x16943cb871d12c6 0x1b144b283750046) (w 0x190424e89f69c83 0x25942f88e410d86 0x248c34486c51956 0x1e544b085a312ba)) (q (w 0x8c2d2872f0f46 0x1d043ea873f13b6 0x259c45c874515b6 0x7fc65e449d8d46) (w 0x2a2c2678eff07f2 0x19dc0f2866711ae 0x168c492895f0cde 0xdd41d9802312c2))) (q (q (w 0x17ba0f2c96912ce 0x1a3c101852f0402 0x2f3446b8a8b0d22 0x1b4431a8cb503ca) (w 0x1a8c4b3849d12d2 0xecc2d18b811172 0x1e8c3cb872d12c6 0x256c01185a50e5e)) (q (w 0x272477b83750802 0x26e446b41e58e86 0x1a8c78389670402 0xe541cc88b90dc6) (w 0x276c0f283871dae 0x168c448895d0e7e 0x16943cb871d12c6 0x79677b83750046)))) (q (q (q (w 0x205c56c8c7714a9 0x222419f834d11ae 0xe1c1ca83990dc6 0x257478583390776) (w 0x3bdc0f28f011122 0x258c4b0840112b6 0x79601185a50f2e 0x25944e882a91171)) (q (w 0x100645089628407 0x29dc347852f0bdd 0xa7c0d785890696 0x22444ae84010546) (w 0x8c2d2872f0f46 0x18d43a189c9053a 0x256c78086c512d2 0x258c0f282030d96))) (q (q (w 0x100635388f30b46 0x1a2c1ca81af1171 0x1a9c47982030802 0x258c2d1889112ba) (w 0xa7401185a50e5e 0x86c545440183ca 0x97434582950772 0x3c0408f81af1172)) (q (w 0x1b2c362895b12d2 0x100435388f30406 0x25842d1889112ba 0x169439789630766) (w 0x6be0f2829d0046 0x312a0f2ca5310c5 0x86c7424203843a 0x3142200caaf149a)))))) (q (q (q (q (q (w 0xb841c0449d8bf2 0x6be35281ae8be3 0x25aa0f2c1e5102d 0x69c0f241af835e) (w 0x19120f2c181032a 0x38da322c6710936 0x19c23d1c5d91c2a 0x1b8a322c6450c46)) (q (w 0x18fa19ec345067a 0xb42ef8d1f19d2 0x17742ec83350662 0x205e0438862868b) (w 0xb420b817f128e 0x7c46d68e451812 0x25842ee8e3703e6 0x274445c86c90046))) (q (q (w 0x243436689250b46 0x2b416c48a1835e 0xc8419281e7149b 0x235c45081ff1e0e) (w 0x29d43518967179a 0x1c744b586c913b6 0x8c2d287970e5a 0x23cc4b189d11172)) (q (w 0x6bc48685a31e1e 0x1cb65e68efc83cf 0x36b44b34a5392d6 0x1b9419086a305a6) (w 0x3914124828f0e42 0x235c65981f303e2 0x177c2ec81ff14a6 0x79c3d887c30c8a)))) (q (q (q (w 0x248c4b189d11172 0x8c4b085a312ba 0x25944b586cf12b6 0x243436489690d9a) (w 0x79e78788f3035e 0x7fc19e860b051d 0x259c5e688a111ae 0x22444ae89db0d46)) (q (w 0x79c364896912d6 0x22e401185a50f2e 0x23cc784896313a2 0x243436685a31e1e) (w 0x189419e4645835e 0xd142ef88d70c7e 0x2494448895d0bb2 0x25ac01189610b46))) (q (q (w 0x1b244b486cd12ca 0x182c78343458672 0xbc2eb460b851e 0x18fc13085df14aa) (w 0xcf413486251c8a 0x259c5e68f0d11ae 0x19143d883450d46 0x258c2d281e70f2e)) (q (w 0x257478788f31e12 0x8c4b085a31122 0x25a4366896512d6 0x79e0d7890d0d92) (w 0x251a1a2c17f102d 0x2b6c20b8c691a0a 0x1a3c72287c91812 0x38dc1fd85df03e2))))) (q (q (q (q (w 0xc840ff85dd0bb2 0x162417b8dad05a6 0x235c15282a10dc6 0x1e5c5e688b90eb6) (w 0x16944b389d10f2a 0x1a9435188f312c6 0x2494448895d1e1e 0x256c01189610b46)) (q (w 0x1b344b2896b0d9e 0x6bc48686c912d2 0x16265588a7503ce 0x22e446b82a10679) (w 0x259c4e88bcd0f2e 0x1a8c47989630b4a 0x257478785890d4a 0x25ac01185a31122))) (q (q (w 0x1b244b486cd12ca 0x16260f381af121a 0x2952312cc690ce1 0x23cc6458f0d08b6) (w 0x117c35186a712ce 0x162c01785290eaa 0x18ec2ec85d713ee 0x1e5431285df0bd6)) (q (w 0x257449189630b4a 0x256c01189610b46 0x1b344b2896b0d9e 0x6bc48686c912d2) (w 0x1f0c3d8878303ce 0x117e4b586a50b12 0x235c353872d11e5 0x30b445c82a1067a)))) (q (q (q (w 0x25744b185a50f2e 0x25ac01185a31122 0x1b244b486cd12ca 0x79c22f81af121a) (w 0x23ca011c96b0d4a 0x96c59f41af9e1e 0x117e352896283cf 0x230a2c4c96b0dde)) (q (w 0x3b6c50a81cf17ce 0x23cc3518967177a 0x37fc77c45a58d4e 0x17ae30e86b70c2a) (w 0x17ac312cef50c81 0x1d143a38adb14ae 0x256c31a8f010776 0x7fc7728e448bd7))) (q (q (w 0x18ee65985d903e2 0x17aa322c05d02c5 0x17f431d45eb8d8e 0x32ac102889312c2) (w 0x92412b8967051e 0x22e44ed87610d46 0x1ae4312467191ae 0x256c31a86710f62)) (q (w 0x17ac1c788f30d8e 0x10ac45745eb92c6 0x177c34786930c86 0x81410089610c76) (w 0x187430b8249051e 0x22e431a88911246 0x2b6c3a189c911ae 0x177c31d442b8e8a))))))) (q (q (q (q (q (q (w 0x10ac779863f12c2 0x22e431a874515b6 0x178431d89608857 0x10ac1db8a450bbe) (w 0x10ae45c863513b6 0x189634786bd0c7d 0xc9451b86a31499 0x1c9c39081ff0dca)) (q (w 0x258436d863b0bb2 0x18942ef85e10bda 0xedc51d83950732 0x10ac39f87b10f86) (w 0x17ac4b48a8b0da2 0x25744b185a511ae 0x22e448686351122 0x282215c6a50b12))) (q (q (w 0x8ce6598233046e 0x338a215c42b12d5 0x1a9c4b388f305d2 0x86c50745a58d46) (w 0x258c2d2896a8bd7 0x15a43d245a59172 0x190435b858e8bdb 0x1d1c52b874515b6)) (q (w 0x12543af89468ce3 0xe1c1c146bd891a 0x1af4377c6710776 0x1c9e12e895b1e02) (w 0x2b6c34786b10c7d 0xedc3a187451392 0x16a44b085e1148a 0x25a454586a312ce)))) (q (q (q (w 0x3c3c47987270d8e 0x1694215890d12d6 0x19c22d2c9631172 0x73a0f2c1e50d7a) (w 0x1ac40ff868f0672 0x25a42f08ef30b96 0x2b6c0f2895b0d8e 0x8c3a187451392)) (q (w 0x258435388f3063e 0x79635189670b52 0x39fc393cbe703c5 0x34f40f283b70672) (w 0x259c47982e91db2 0x25ac4dd86a30d4e 0x125478086ee83cb 0x2cc4363894712b6))) (q (q (w 0x17841fd824912d2 0x8142e585cf051e 0x259c47985a912c2 0x79446b86a30d4e) (w 0x10ac486802312d6 0x258c2d289bb13b6 0x251c2138cb883cb 0x163c2b785ed0ad6)) (q (w 0x258c4ae89230b22 0xe1c1c044278eca 0x7922d2c2e90776 0x121a0f2c96b0d4a) (w 0x16a477e46ef9636 0x1cb64b1896b0856 0x1af432086c10b1d 0x1b1c4ad8f010776))))) (q (q (q (q (w 0xef42d28a8a8d83 0x3b6439345a5921a 0xce454582e91cfe 0x178431f86b9076e) (w 0x25842d686c112d2 0x25ac78788f30e5a 0x1e0c39f842b121a 0x3c244b181e50f62)) (q (w 0x10ae14e860883cb 0x258c4868f0503c9 0x16a478841e59e12 0x18264b5845f0b12) (w 0xacc1bf82e31125 0x7fc14a83c30572 0x190c3d889bb0b96 0x1a9c479825d0d7a))) (q (q (w 0x25843e085ad0bc2 0x256c01185890c12 0x1b244b4896b0d9e 0x25ac22f842b03ca) (w 0x162629489f28857 0x6e467b84430141 0xfec43185d713fa 0x18d44af89b1010e)) (q (w 0x1826367895b0d92 0x17746df802d0689 0x16a421588b9068b 0x5d43f846c1928e) (w 0xac043807910c6 0x10ac45c8dfd14aa 0x1d2c202472d83ca 0x21438c8423140e)))) (q (q (q (w 0x182c11c86050492 0x1eec375863b051e 0x7fc396861d0c82 0x10ac45c86350d82) (w 0x23cc5e685c10c0e 0x251c24a85a90d92 0x10160f286cf12b6 0x18d46688345128d)) (q (w 0x25ac35189670b52 0x1a321a2c42b1172 0x272417b84230b12 0xbc3b4889313fa) (w 0x95c52a8609042e 0x185430b8dfd088e 0x248c30e86370d62 0x1b3c4ad889112be))) (q (q (w 0x33444a386c912d2 0x1a8c4b385a91e1a 0x18d44b586a711e6 0xa9615587f1054a) (w 0x7c452a86331bf9 0x2ffc659802f07da 0x1822211c5a90bae 0x1ec46458ab1088e)) (q (w 0x8e430289e707da 0xd1415284230bbe 0x251c20282ab0fe2 0x16a47868bcd19a2) (w 0x1a8c353896711e6 0x1b3c4ad86c90c6a 0x10ac45c81e512d6 0x14a42978d02854b)))))) (q (q (q (q (q (w 0x14bc19e8756868b 0x1ac4611868f0a52 0x190c31e82a10d6e 0x26ec3d887c318d2) (w 0x235c77a82050b96 0x22444ae89230b86 0x1b3c4ad86350046 0x178421588b912d6)) (q (w 0x794364896912c2 0xd144dd85c88847 0x190c61180190f62 0x1e1471e86bd14aa) (w 0x8c4ae847d08aa 0x23cc2d689610bc2 0xd1635b86230d4e 0x81419c81cf11ad))) (q (q (w 0x27242e5868f03fe 0x190c3d887b31376 0x1ac41a28947092a 0x16b44b085e10046) (w 0x73a1a2c6a711e6 0x81446b82e91dbe 0xd1431f458983fe 0x218a1a2c9610bc2)) (q (w 0x20f446b81890ea6 0xf343ab83a3067a 0x604294852f0672 0x1ac42c78c230d1e) (w 0x257449186390d6e 0x1784367895b1122 0x1a9c47986c912d2 0x1af431e452f92d6)))) (q (q (q (w 0x31a41a282a10a5e 0x26ec52b87b10f86 0x23cc2c485cb0f3e 0x178421185ad0d4e) (w 0x256c01182a512c2 0x1b244b4896b0d9e 0xa8621588b903ca 0x16a47868cd10809)) (q (w 0x258c150829d0c6a 0x23cc35189671e12 0xd12152c96b0d4e 0x108c2f085891482) (w 0x259c47982a512c2 0xa8414e86a30d4e 0x256c0118f0912c6 0x1b244b4896b0d9e))) (q (q (w 0x79621588b903ca 0x1922150c6051891 0xb8c67142a588aa 0xd1615e82b71126) (w 0xa5a202c45b1c79 0x9740f28965068a 0x25ac77e8f0f11e6 0x108e4da858e868b)) (q (w 0x1d1c52b85ed08aa 0x243478086c50b4a 0x259436686cb12b6 0x35ac46b442b83ca) (w 0xa3c043820510c6 0x109a297c24904c2 0x144042847f0dc2 0xc9414785cf015a))))) (q (q (q (q (w 0x235c5458205146e 0x25ac01188911246 0x22e430386c512d2 0x1b344868f01068a) (w 0x7944b286cb12b6 0x251c2978b950047 0x2ac44dd8a570856 0x1cfc3a389db14ea)) (q (w 0x3c3c4798f010b4a 0x256c36285a912c2 0x2594366890d0d96 0x1461a288b903ca) (w 0xa3c4a382490549 0x22e44b082050046 0x29d44ed88d7068a 0x295c39f89bb1562))) (q (q (w 0x2f345458f0b0e8e 0x1b140288f0f11e6 0x1b2c4ad86cd121a 0x30e2011c1e512ca) (w 0x17741fc84171812 0x7cc11042a5997a 0xc841698dad15ca 0xa965e682a503fe)) (q (w 0x7cc10b8a2f1b59 0x185c32385d91966 0x163c2468c4f054a 0x24944af8cc70bda) (w 0x29d446b8f01068a 0x3c2c3a38a570e7e 0x3c3c4798bcd1516 0x1b3448686c500a2)))) (q (q (q (w 0x7944b286cb12b6 0x30942ee42a58046 0x295404381ff10c6 0x109e1248261051e) (w 0x29542ec802f13ad 0x186c30b845b0c8e 0xa944a38f0d084e 0x3c2c39f89db0046)) (q (w 0x3c3c4798bcd1516 0x1b2c4ad86c500a2 0x7944b286cd121a 0x25ac77e83451172) (w 0x2cd2011c96b08be 0xd1422f4051853a 0x12c43af42a592d6 0x22e415387f1068b))) (q (q (w 0x1b344868023054a 0x2952213c1e512ca 0x10ae4928a2f135e 0x189c37186770d85) (w 0x163424785290eae 0x2fb43a087d50b1e 0x111222fc74714ae 0x177c25c803f190e)) (q (w 0xfe428c862b0b0e 0x29dc347844708a2 0x15841a58563099e 0x15a4359856b0dc6) (w 0x272452b8bed08be 0x1cfc3a187471562 0xa9c3f8892512be 0xa7c21389470856)))))))) (q (q (q (q (q (q (q (w 0x8c15288b90546 0x243436289691e02 0x2244365895b0d9a 0x25944b5892312ba) (w 0xfe0d7896303ca 0xee419c8e7f1515 0x3c04362842b007e 0x2434365895b035e)) (q (w 0x258c0f289650d9a 0xe14332861a807f 0xfc1308e7b08b6 0x230a01fc1af12c6) (w 0x1a9401f42a588ae 0x16a45f4403f92d6 0x109e0ff820512c2 0x123c29488a50bdd))) (q (q (w 0x163c2c68bed0d1e 0x1cdc53a8a570f86 0xd144a38427146e 0xe0c46b82571126) (w 0x34f416982e905c6 0x1b8c3d486b50d76 0x22e415382a30fe2 0x257449189630d16)) (q (w 0xa7436289691122 0x1b2c4ad81af1e02 0xed41cc8395070e 0x1b34486803f0046) (w 0x1a940f2896512d6 0x8e4b58efd12d6 0xfe6e58dc906e5 0x19aa0d7c6130acd)))) (q (q (q (w 0x115425641e589b6 0xed61088d12868b 0x363a213c4cf0ac1 0x84414c442b8562) (w 0x11fe2508c0c88bf 0x1b4a250c1ff146d 0xdec0b940e981d2 0x386414c44ad8dfe)) (q (w 0x161e02180a08a5f 0x16264db8d5d090d 0x251a2d2c49513bd 0x10a42f945c3810e) (w 0x3a22f6c5cb0b9e 0x169c2f640e581ca 0x16de3de85b681d3 0x218a2f6c1cb0799))) (q (q (w 0x16a46df45ef9d6a 0x182612986188be7 0x311225ac4b51c19 0xc44198460b8486) (w 0xbac67d46238616 0x18de1aa8e208c4f 0xb6231cc3431061 0x1afc348463b97fa)) (q (w 0x1cfc323c7c30772 0x1a2e12d83828c93 0xec2346c2b515fd 0x1af61c0838504ee) (w 0x1b0636c86f902a5 0x212a361c08712b1 0x1bec3ba46d98d46 0x54e05984c702a6))))) (q (q (q (q (w 0x1be61e883d50a0d 0xa3437dc2990039 0x18ea146c29d03fe 0x30d20ecc1d90162) (w 0xe7231dc0eb17c6 0x1dc4ac439d8e1a 0x1c6615a82968e1b 0x1cb635286a31335)) (q (w 0x2ca23a0c08712a1 0x20c360474b87fe 0x1774422475380fa 0x147c2498bca8eab) (w 0x21c41443fd87fa 0x1fbc24a87fa8eb7 0x1a944b847619ba2 0x1f562fe85da8f7b))) (q (q (w 0x255a3f8c08712a9 0x13e43424817810e 0xd040718b3c8d0b 0x228602688569123) (w 0x229658b8cb11015 0x22e658b8b55101d 0x13fc75a80e31009 0x243635187f091af)) (q (w 0x20524adcb790fd1 0x21c43a495d810e 0x3a1a4b3c95912bf 0x3c75149af8576) (w 0x1d43fe49d183fa 0x281e10b8cbc93e7 0xb2e16382cb022d 0x261a17dc2fb03b1)))) (q (q (q (w 0x261c6d34a3b95aa 0x2916043886e9483 0x1862526c2a91855 0x7741984a5388b6) (w 0x1d8c043888e94ab 0x29343c58dfe9517 0x12545ab8dfe9637 0x21241cd89a4967f)) (q (w 0x37fc52c8a1c96ab 0x15c42b6875696af 0x2e0603c883a96f3 0x23c45f1c08710b1) (w 0x26fe4df8bc097d3 0x1f725fec08711e1 0x8541794b819702 0x302610a81ce85e7))) (q (q (w 0x30361ef83d90bad 0x26a612ca791d8d 0x30941de4c2b80ce 0x1acc53b4c2d832a) (w 0x95473e4c458d76 0xee450e8b549897 0x240098ebe96ab 0x31a62b9884a98a3)) (q (w 0x321e4d286a711fd 0x592658c0430135 0x33a62bd8cc781a2 0x295267bc0cf0279) (w 0x17404c4a5583c2 0x33c61af8cf099f7 0x340e1aa82df1cb5 0x31ba682c0cf0281)))))) (q (q (q (q (q (w 0x17404d4c6f94ae 0x34f6020813c9a27 0x35760d081a90fb9 0x28da6b5c0f10ec5) (w 0x2a0c0574af795ee 0x1acc34840af9562 0x369e1028e2a9b1f 0x2694706c6a51331)) (q (w 0xd0c29086929c57 0x13cc27d813e9c83 0x3946171838089f7 0x2564742c0791001) (w 0x18e631c884c9d0f 0x3a8e46a834312ad 0x3afe18383431c99 0x1f7276bc0d1028d))) (q (q (w 0x4c3c84edf80f2 0x36d2772c00f0012 0x20ea779c36706da 0x8dc1124ef58342) (w 0x11ce2398288844b 0xc9a77bc2370289 0x62441a4ef985a6 0x3bfe35588ea9df7)) (q (w 0x20ca780c27513a1 0x1ab47504f038312 0x1ab44cd4f059a6a 0x21aa759ceb31202) (w 0x1aa44cf4f09810e 0x3c3e1d188469e17 0x1fe2789c0790fed 0x1ab44a84f1580ea)))) (q (q (q (w 0x1cec4814f1791e2 0x267278cc8fb11fe 0x1f7278dc9030d5a 0x254a78ec1890326) (w 0xac09f4a45948a 0x3c8635388fc9e3f 0x1ab4791c6a51209 0x1bb637688749e4b)) (q (w 0x3c9e46686ad11c1 0x3ca643686a510e9 0x342e78e8d0b0fbd 0x98a78ec6ab10e1) (w 0x1a9c4554f2b8b7a 0x1a9c4d44f2d9a6a 0x1a8c4804f2f8d56 0x12f2798cf2f120a))) (q (q (w 0x27c04c84690086 0x3cd603b88749e67 0x61441f4f379002 0xf6c22d81ea9e73) (w 0x20840d389169e77 0x6540c7880e9e7b 0x6540d388049e7f 0x3d0e03a87da9e83)) (q (w 0x63c3ed82c51d3d 0x6244014f458326 0x66c4144f47831e 0x399a7a4cf47100a) (w 0xffc4c84e678176 0x205429989569e97 0x3d3e29989029e9b 0x1f723fac7f518a1))))) (q (q (q (q (w 0x314675c8803034a 0x3ae666b827b1945 0x3d4641385331355 0x2f8a7a7cf4f1019) (w 0x21324afc95f0d4e 0x15cc4ac4be38ae6 0x148c4b54f539076 0x2f8c4d54f55904e)) (q (w 0x3d3424a89cc97c7 0x27362c2858d0b1e 0x3d5e0c981a51009 0x3d5c3ef818f0fb5) (w 0x3d663518a409eaf 0x1f027adc0871215 0x1a9c4784f5d97ce 0xb141e6495f92be))) (q (q (w 0x29027b0c1c51ebf 0x3c947904f638752 0x257c246875f1e43 0x3d9e35388329ecb) (w 0x1e0c54180df1905 0x15a47b28c070b22 0x3da60c78c069ecb 0x2cc47904f659eca)) (q (w 0x1e0c541850507f6 0x257c7b280df0b1a 0x267a4afcf69180e 0x21d43618f251c4a) (w 0x148c4af898d128a 0x266435688fe92bf 0x3d962d48bcc980f 0x2b927b4c3a119f1)))) (q (q (q (w 0xe841c04f6b891a 0x3db672c8dad1cd2 0x3dbe4af86c905d2 0x26a2486c90d0d85) (w 0x3962396c72d1e16 0x30f42dc8e691cd6 0x2434366872d19a2 0x2ff24afcf6f12be)) (q (w 0x1772735c6c30d4e 0x16a419a83311cce 0x229c2b34e67842a 0x310419982130222) (w 0x19945c34f0b86b2 0x3c2c7b7c5630ace 0x13fc08d84551cce 0x267a733c6cd06b2))) (q (q (w 0x399c785cf251e42 0x399e4af828b1cd6 0xbce0f982f30b59 0x24343668cd11d65) (w 0x257c1ac8e6705e6 0x44476c8e6085e7 0xba450a8e7f0d92 0xd640f984ff0236)) (q (w 0x44250ac2f312be 0x3a4419880bb0cbe 0x7c466885ad042a 0x46c366872d03ea) (w 0x2854486835909fe 0x34b2179c2f312be 0x38dc6508a39065e 0x197e26a8ad50b52))))))) (q (q (q (q (q (q (w 0xcd428b802f1a51 0x3dbc22d8d1e92bf 0x197c617895f021a 0x8c36484d51dc2) (w 0x197e14582f30d9a 0x362c0e284f30b05 0x362c4ea809b0b0a 0x15c27a856116f6)) (q (w 0x7742b389ad08a6 0xcc4336866b0baa 0x2fd477085851d12 0x21c6cb4a1589aa) (w 0x1e3c3bb870702e6 0xcbc2ed89cd081a 0x158476085d10ad2 0x319a4e6c4d515aa))) (q (q (w 0x145c2ea8b7b8a5a 0x273406b83351746 0x1b2477084d5142a 0xfbc27a8c26939b) (w 0x27343e08e7318ce 0x1b2426a89cd9dc2 0xbcc366865f0046 0x3b0232fc11b031e)) (q (w 0x28f250ac66b0656 0x135456a8a151826 0xbcc32f835d0046 0x170e17985c28cbf) (w 0xcd468f8e9d1c89 0x8545fa85a91882 0x285626a835903e2 0x4340828f3b0acd)))) (q (q (q (w 0x1b247708a1512be 0x27324afc4d506b2 0x170c26a895f0d92 0x46c32f83590d9a) (w 0x31f451e45c3831e 0x289c0f18b188cbf 0x2f442098c1f020a 0x347c696495f97ea)) (q (w 0x28e45d38e75157e 0x257c3e08c670a5a 0x1b3468486c91dc2 0x18624afc4d515aa) (w 0x257c01149cd95c2 0x3a922e1c2f30b86 0x3d824afc353022e 0x17d42444a158756))) (q (q (w 0x28e658c8514944f 0x13022adc4410ab5 0x397c62044c1936e 0xd4c7524abf83e6) (w 0x2f3474487269827 0x304c73f80230d92 0x78a393c2e91ed2 0x20b25e6c105021a)) (q (w 0x175410f851709b2 0x39a47718bcd1726 0x8c3648dad0f82 0x310617487271cb2) (w 0x31041ac86c91cc1 0x170c17487271cb2 0x1a9c53445c385e6 0x3d644554c419102))))) (q (q (q (q (w 0x32de1d58cb698fb 0x365e4aa84970ff9 0x240c72fc6a71355 0x104c6af8a389ccf) (w 0x3a9635389589473 0xa945364eb391e2 0x1e9c58c85f5183e 0x38dc2e084131abe)) (q (w 0x28e62e08a38854b 0x39626afc5c31e61 0x39a46b34f2585b6 0x175a7acc261187a) (w 0x1a8c4554f618b76 0x3dc62e1890c9ed3 0xa942d78ab91799 0x27545d64ab98046))) (q (q (w 0x2f4428a85af09d6 0x2ae401184131472 0x46c2c286c91ee2 0x275636685c305e6) (w 0x1cb255cc2db18f9 0x2ae66178ab9187a 0x31f439682571aa9 0x16b47b88ab906a6)) (q (w 0x357c2e1828b13aa 0xe8c0e283cc93ab 0x9844e68a6c9573 0x24346a785af08b2) (w 0x2b2c086810503d6 0x7d40f882151d22 0x9840f549cd86b2 0x41439683e91c8a)))) (q (q (q (w 0x35562d681f1021a 0x20b439684571c79 0x35541998ecb05ce 0x1b3401189cd1ee2) (w 0x27540f881f506b2 0xbce6af85c305e6 0x269a2e1c4130a29 0x98430d49cd8d46)) (q (w 0x45c0048b9093ab 0x7f40048e6c9aab 0xf6c5024d5f801e 0x39b62098b671c7b) (w 0x1d3a765c1c502cd 0x31541c04f7185e6 0x3dc474a8f7385d2 0xbce17988750b0a))) (q (q (w 0x3dc643886a310e9 0x1f0472e4f739ee6 0x14345ce4f7599f2 0x1a9c413450d805a) (w 0x3dde1798b9d901a 0x3de60e08cb70799 0x313c1f68d030541 0x3b845708633001e)) (q (w 0x17b2150c5bd0b52 0x3ae422c8d8b058a 0x7746fe82a1050a 0x3b8436685a91c6e) (w 0x3ddc7858c771416 0x39e474942a18d92 0x17b60f885a91bfa 0x3c2a570c3af0799)))))) (q (q (q (q (q (w 0x85419a80ff0bda 0x282c63b8a550542 0x1b243668ee11eee 0x17b671e848a8543) (w 0x3cc216ec0f105b9 0x1045a242a18542 0x313e1798f42968b 0x37f640086a70fcd)) (q (w 0x362c61784551edd 0x38f615086cd0516 0x7ac22c8d090da9 0x362c5058e3d0cf2) (w 0x1b2477082a1189e 0x11546394c4f9e62 0x39a479581169a13 0x295271ecc2f05be))) (q (q (w 0x19e402082c919f6 0x28540e58a0b1c7a 0x2b8267dcee10516 0x2b860f981f10592) (w 0xa0c56f84551e65 0x2b8471e82c5079a 0x161414586cd19f6 0x3ddc0e586c90542)) (q (w 0x1d3c7858f31189e 0xa841ad8b9c8543 0xaac5db42a185e6 0xbcc36488248557) (w 0x3c94771800e95c3 0x85436489890f26 0x26aa627c1cf1cfe 0x313c3648cfb939a)))) (q (q (q (w 0x2b841ad82a115b2 0x7745f38abe989f 0xba40e78e7f0112 0x1b244a0835b15b2) (w 0x313c36489ab139a 0x2506150828b15c2 0x26e44e6c6a31045 0x2b8617982a10746)) (q (w 0x3d94627c6a5103d 0x209c4a086890542 0xbcc41389cd05e6 0x172c3cc858c9c7b) (w 0x36b439385a30c22 0x2240ff81f3157e 0x27342c282e9039e 0x178457088030ae6))) (q (q (w 0x38f440e86cd1042 0x250434482a10516 0x2732308c2f3104e 0x3a7c1d08e3d1eea) (w 0xa84308835306b2 0xbcc41389410d12 0xd4c5708f4686a7 0x39a2179c2f3104e)) (q (w 0x39640ee8dad1dc6 0x3d940e78ee1157e 0x9545cb435385d2 0x3c947ac8a548c23) (w 0xd6c63b8ad907d2 0x1cb415082f30d9a 0x31dc3448ad906a6 0xa844a082f306b6))))) (q (q (q (q (w 0x32b46bc8e7a8e4f 0x3fc52a87998e5a 0x7d410a8e911596 0x31dc1a9872703e2) (w 0x250434482a115b2 0x186a1a9c2f306b6 0x210c772472783be 0x3a1c35189f295c3)) (q (w 0x38f6228874c9af3 0x3b8455f8be714a9 0x1a2417480891cfe 0xf3255fc35b15b2) (w 0x295272cc3a30382 0xfa47228e7984c2 0x11b46468d789d23 0x30bc16d8c7d04ae))) (q (q (w 0x1cb42d686cd06b6 0x25041798353157e 0x3a426bcc28b0542 0x3a4656c81f10cf2) (w 0x31f4749c3a11ebd 0x30bc6bc82db0396 0x2afc2d6872d1d22 0xa8414583530d9a)) (q (w 0xbce179835b1282 0xbcc2c28f730541 0x1f7424f88488543 0x1234244876085e7) (w 0x22fe45f896286a7 0x2506406852311e5 0x2afe40185231079 0xaae40082ab1349)))) (q (q (q (w 0x376a63ecb0f0541 0x16a46688e870d4e 0x15cc6114d798d9a 0x23fc48188fb093e) (w 0x3a4635387e71066 0x3a444d28e3b0555 0x35e463e8c510d92 0x42c5d142ab8d9a)) (q (w 0x161415585190c56 0x3cc478586c90542 0x31460dc817a8557 0xa846c682a10556) (w 0x135456a8ec08557 0x3b840f6895e95ab 0xd762d8835906ba 0x16c63ff807912ad))) (q (q (w 0x11ea4afc2871cad 0xa2c3144287850e 0x18a607c8d4c88f7 0x17c22e8c5bb0ba1) (w 0xad454445f1874a 0x235e18f88d69513 0x3a6a63ec0bb0701 0xbb476c4d4d85b6)) (q (w 0x35fe0038d7e9af3 0x1e626c6cf451e7d 0xc447184799801a 0x33b65a48cec9c63) (w 0x3aba72bc1f31cc1 0x16a43334e6183e2 0x35fe00a8d7e9d23 0x38f260ac1a11829))))))))) (q (q (q (q (q (q (q (q (w 0xba46b94e3d996a 0x39e26b9c2ab0e5a 0x4040ef43e987d2 0x3a6e0bf8e79820e) (w 0x39c41c183e91ae5 0x1b341e2838105ce 0x5ec1e482a10556 0x9ec4e842a18542)) (q (w 0xaae2f08bb684f7 0x6963f381a51019 0x25d213ac27504c9 0xa841e4c9790d46) (w 0x35ce35388f487d3 0xfa274fc3fb1759 0x22ec4b743e98d9e 0x25c447a8f651d5f))) (q (q (w 0xfa44bc86a50d4e 0x3a5c43542a18542 0x23ec1ff88f087d3 0x3ae635287f89d2f) (w 0x1b3c1504ed99002 0x3b8e1ff89568543 0xa825e7c0df179d 0x1a8c4bc42a18d92)) (q (w 0x147628e88f29dcb 0x3c961d0839f1481 0xf32795c3a30705 0x1be44914f338752) (w 0x3d0e1428e448df3 0x3d164b18527103d 0x23d27a3c2e703c1 0x3912479c8f30a42)))) (q (q (q (w 0x21227acc3a104ba 0x3d7e410886f179e 0x21924f5c52113d5 0x3ce668587f31e72) (w 0x20744228bcf10d5 0x23fa4b0c96111f6 0x21ca4b2c9651ebe 0x2094481884d179e)) (q (w 0x14844b5496992d2 0x1a8c4d24bcf92f2 0x3d9635189aa9ebf 0x318a7b9c183107d) (w 0xa4a631c3d907d6 0x1a9c5494293841a 0x375c41f4f779a6a 0x2db45be8c269ef7))) (q (q (w 0x3c244a74f7d89aa 0x28e411c82a49eff 0x25e2152c7a71a9e 0xaac47d47a79ae6) (w 0x3ada155c90311fe 0x28e64498e4d0a42 0x21626b9c9af1a69 0x13043af4f1d9e3a)) (q (w 0x1aac48144c188aa 0x3e0e24a8bca9f03 0x38e647a8e3911e1 0x1f9a7c2c8f31205) (w 0x1ab44b84f8780ee 0xa8400e4f8991ea 0x3e2e16483cc8543 0xf2c7c6cb350e59))))) (q (q (q (q (w 0x97474183cc9f1f 0x16b47c7872d1eb2 0x2742741c6cd0542 0xf1c7c64f59849e) (w 0x3db2741c2a11d06 0x3db617481cf041a 0x3db41e08f751825 0xf746314f6d85d2)) (q (w 0x3db47414c6387ce 0xb6c6d54e838542 0x86c1988aaf05ce 0x38a41278ed09edb) (w 0x16e47b683c70782 0x3a0c10d8acb0802 0x3cc4714c2a10d9a 0x3b467148f0a9d07))) (q (q (w 0x1f9c7a781a50555 0xa2c16f8f76834b 0x38ba155c2b90566 0x26944cb89f10982) (w 0x2f4353866f1772 0x148408881a51d9e 0xa1c02d44c18046 0x282c0ee845b0c32)) (q (w 0xa74367817b0982 0xccc77082bf0796 0xa4472285a30432 0x38a474182ab0662) (w 0xa8415986cd1da2 0x2eda148ce291cce 0x26944008f511c76 0x396c7ab81a50d4e)))) (q (q (q (w 0x3a0c1488aab0556 0x1b3414e83cb057e 0x3c2a0d2ce290542 0x78471482919c22) (w 0x3a0c7708dd505d6 0x159a155c2a1034a 0x38e470884551186 0xf2e01180d711f6)) (q (w 0x19bc7678e1114a9 0x200471d849f163e 0xa846ea83cb0d4e 0x3c2c2908e831dc2) (w 0xccc01181810662 0x1b3c0d283cd0556 0x38a43668c871c52 0x29521e5ce291cce))) (q (q (w 0xf2c148ce890522 0xa846ea8e290556 0xaae7418ee1034a 0xb7c0f08a891e59) (w 0x27944b243cb85d6 0x1c1c4e4896112d2 0xdc2c6878f0f0e 0x44476780bd0cde)) (q (w 0x72c36786cd0c56 0xa6410683cb0666 0x3b8415581c50372 0x37541e681811d06) (w 0xa441508e29034a 0xaac14c820d0796 0x6946ea8e831dc2 0x3a220d2ce290542)))))) (q (q (q (q (q (w 0x3a7414b41c585d6 0xaae06185608523 0x295476783cb89b6 0x3b846ea8f0b1c22) (w 0x6941e18e291d06 0x38a436787a70542 0x36ac16f8f30834b 0x100455780bb0b72)) (q (w 0x86c69c8acb0662 0x38a415086cd034a 0x36e470887c0834b 0xf1c1ae82990652) (w 0x304c6fb87c08653 0x3a0c19482eb1b72 0xca60d283c70542 0x2a821aec1df1c89))) (q (q (w 0x375419443c3820a 0x2abc0d283c70542 0x6960d283c70542 0x216a150c35118f5) (w 0x2032194cf3f1e82 0x36b2260c8eb034e 0x25963e089619a9a 0x2e4a4b4c2e917ce)) (q (w 0x2e42544c2e9171e 0x33ba550c2e7020a 0x2aae0788ad9171a 0x2212565c0ff1059) (w 0x25a43b14b1f92d2 0x295258fcb1f032a 0x2e3e77081e31cba 0x304e2c281a50da1)))) (q (q (q (w 0x34fa69cc32f0535 0x6fc3224df794e2 0xe0417381de9c53 0x3dc6b54e398706) (w 0x1c7e38f83ba9ad7 0x158c2618569187d 0x1ab448a4c3f8ace 0x32c0df813c9d07)) (q (w 0x148428980229d13 0x3bec42d4ed18a32 0x3d4614e8ad69df7 0x201a7b6c25f1be9) (w 0xb9c1c24acb9596 0xe127c7c25d1eef 0x3e465a481e103be 0x7ac0f7811b06e5))) (q (q (w 0x13fc6318acb14aa 0x245435489189597 0x6840ca88288d53 0x6544304c639df6) (w 0x2c2c09e4efb9216 0x6543b14b0b8282 0x4e41b94f93910a 0xcdc060820d0626)) (q (w 0xbac26c81c510ee 0x1a944d5420d820a 0x6ac3db4f95933a 0x3e661ff89549f2f) (w 0x782550caa11595 0x9741c2861b07b6 0x9744b24f9b9f1e 0x264a4b2c2e9070a))))) (q (q (q (q (w 0x7846d649939f32 0x2b2a7ccc1e303de 0xaf4149420d841a 0x2b2e0068d6e8527) (w 0x2d2471c838300b2 0x3e6c12e8df49f3b 0x3fc22d88069beb 0xf0c2998ed10ace)) (q (w 0x3e7e28c85210046 0x50a621c0bf1885 0x2e3a7d0c4350872 0x3714485496992d2) (w 0x136c0618ee89f47 0x3e9617489690702 0x31fc33584f91479 0x229c7c84fa785d6))) (q (q (w 0x1cb47988561195a 0x1a8c05588229f53 0x3c428289671f46 0xec27d5c0d71cf2) (w 0x9dc0608e3102c2 0x259a7d6c2e7070a 0x1e0c5418fab1dfa 0x3c43158e790b1a)) (q (w 0xe1c17383851f5a 0x38e45508f9108aa 0x1cb45a48e7b0ace 0x3ea42b4801d1e62) (w 0x264a4b3c1a50b0a 0xfec6888e2f0d46 0x3c4429087790a02 0x16f41308ced1542)))) (q (q (q (w 0x13b430a861b0b06 0x15a44b384c30aba 0x3cc42c281a51f52 0x16b4609872d196a) (w 0x16b4798872d1bea 0x319c26d89688ef3 0x1de45d587c11e16 0x3e9446049678f82)) (q (w 0x13e444b496992d2 0x116c7cc82eb0cd6 0x259c5a485610ace 0x1f8c24149938ef2) (w 0x38bc3538e968907 0x2a0c2808e4f1543 0x158c2b4858d0f06 0x3e64011845b0a42))) (q (q (w 0x2d2426184db09aa 0x13e451e8a209c9f 0x2a84541866b0a0a 0x3e64011878305d6) (w 0x116c22a858d041a 0x159c7cf89930ad2 0x6944b48e4f0ac2 0x259c3bc8b490b0a)) (q (w 0x1de63568880841b 0x1d3c5f480871d49 0x6a40d387da92cf 0xca45558b1e92d3) (w 0x3e743518a4e9327 0x114c6764a2186ea 0x293e008854513b2 0x293c6788c4b1aa9))))))) (q (q (q (q (q (q (w 0x288407f8b9105b6 0x3dc2510c9111232 0x28ac7c98a21032a 0x318c0c083290b0a) (w 0x1aac48c4a219832 0x8345108a4f91d6 0x65478e4b1f834a 0x30645108b1f1897)) (q (w 0xca2510c1a5041a 0x293c555cc191556 0x312c0d2820d1442 0x83460c8a211556) (w 0x1a9c48e4a21834a 0x1d3a58fc8eb1557 0x28844c98b1f032a 0x264e0d2820d1832))) (q (q (w 0x28862d68f9b0e59 0x357441a819f0fd1 0x21a40ca8910833f 0x27c0218eac99e3) (w 0x14d402e8aeb19d2 0x2882674c2c30022 0x318c6788ce912ca 0x306419485851456)) (q (w 0x8340c08993034a 0x69477f49659826 0x259462581a51232 0x3024b2c20d1832) (w 0x32c4b284db05d6 0x304c6748f9301e2 0x28ac19489930302 0x30646788c630b0a)))) (q (q (q (w 0x1122106c1a5041a 0x397473f496587f6 0x28860c688149327 0xa6414d823b1eb1) (w 0x33a60868a029897 0xeda678c25b0709 0x1d243d887c30c4a 0x30ea6aac7a11376)) (q (w 0x13c409f4e4f9376 0xf741ec85109d2f 0xcdc07b83729d5b 0x7ac0ee81e114aa) (w 0x4146954efd83de 0x3bfe22985629a57 0x353a58ccf611631 0x104c56e8d1503c6))) (q (q (w 0x3c4626b856095bb 0x2b2a78ec2a90c7d 0x235c2f74acb88ae 0x235e75580168bdf) (w 0x1f72755c19d0fb5 0x200a7acc1990346 0x7b41ae4eab9d56 0x3d866b8817e86bb)) (q (w 0x38da7b8c0bb02fd 0xd727c8c1dd03d6 0x3e6e22d835d83c6 0x284037c27f00dd) (w 0x3ab46a8427f8136 0x10cc2884d51935a 0x3e7e15887e69f3b 0xf7c1ee80151a45))))) (q (q (q (q (w 0x3ea605c80d29f4b 0x1852143c2870c31 0x3527d5c5b90b7a 0x3eb609f81450626) (w 0x233a755cf591d55 0x61c3ee4f599172 0x71c7c34faf8322 0x206475e88649f0f)) (q (w 0x3bec4a44ebd9eae 0x25c40ca89149df7 0x3ec60d487f89eaf 0x216a7d9cf5710d9) (w 0x60e41a880f0306 0x207a7dac18d1005 0x347a7dbc915034e 0x6b47cf4fb98212))) (q (q (w 0x3eee1a38d169f3f 0x1fa27dec18d1211 0x3ec44b84fbf80ee 0x20640d187f29f63) (w 0x16e46d6496992d2 0x2ec4454fc183f6 0x3ed60c38fb49117 0x1fba7e1c6cd1349)) (q (w 0x1fbe48588610322 0x25c25d2c40f1749 0x61c4324fb79f6e 0x318e631890f107e) (w 0x3f1606580f3027d 0xeda66dc10d19b5 0x29247104fc78552 0x3bd44854fc985de)))) (q (q (q (w 0x3f2e45283bc9deb 0x20a27e6c4951e79 0x60c7da88050332 0x213c0c3891c8307) (w 0x1fdc10287e49f9f 0xb8c12781169fa3 0x3bae7758df09fa7 0xe02345c68b17a9)) (q (w 0x24c25eac3831fa6 0x1941324fd3945e 0x247244fd580ba 0x3f5e15d845e9c93) (w 0x37fa3eac2110fa9 0xda472c4fd994ae 0x3f7612d81de9fb7 0x3f7e23b846b1551))) (q (q (w 0x3f8627684f3184d 0x2712580c3431601 0x81447149c58b46 0x56c0bd4fe39322) (w 0x20a40ce87de9fcb 0x25dc0ca88729fcf 0x23640ca88569fd3 0x3fb611a8c4a9fd7)) (q (w 0x77a7d7cfaf1fcd 0x378e19b8de3020a 0x727f3ceb1118d 0x21c4634fef852e) (w 0x3ad42f788569fe3 0x1f363e685008bdf 0x7275ac4c30a0d 0x3cc5674ff3810e)))))) (q (q (q (q (q (w 0x3fd603a801c959f 0x5927fbc6c51341 0x14c43ab4ff980ba 0xb1404c4ffb8a56) (w 0x29642c84ffd80be 0x163c23386409fff 0x126e24d87830f62 0x2552234c4690979)) (q (w 0x3408844bd8ebe 0x1b144d35001800a 0x1c4538d28a007 0x4840548172914f) (w 0x5e443840a981b2 0x212c5ed87fca00b 0x6540d081a910e2 0x3d40778780a00f))) (q (q (w 0x28541648a408f03 0x49409380cf0132 0xda41b28a40a013 0x402c55c8f30a017) (w 0x28143f8500d80ca 0x3b2c27983f9086a 0x290406783a91c42 0xafc1648091118e)) (q (w 0x194033900b201a 0x212c438893d130e 0xea45a28a40940b 0x281480481630756) (w 0x62441187fd1096 0x3064438818f0326 0x281680389190302 0x32c17883811e61)))) (q (q (q (w 0xeac50a816306b6 0x3cc21adc1f700ca 0x33c52082c91fb6 0x1047b14b4586b6) (w 0x402c5a2813d02c6 0x3e2c5204b4586b6 0x388680580cf02ba 0x1040488f331481)) (q (w 0x402c5a28e21027a 0x6243fe884b06b6 0x6040bc88710326 0xd6e50290071232) (w 0x2d1609f89b30145 0xd6c411818f2009 0x5b21adc181140a 0x1b3c4ba4a05812a))) (q (q (w 0x27cc4634e2186b6 0x1e063c0817c93e7 0x21c40c385791095 0x24641ad89751832) (w 0x1f5c3964f339c42 0x6042d08f638a92 0x25d449e89871e66 0x1746634f8b86b6)) (q (w 0x2e6443881871096 0x1a944cd4cc78302 0x38846638918a00b 0x261c7998f8b0966) (w 0x331e1ad8975127a 0xeb411a8a0f1fe1 0x24c0a383111482 0x3440b381650506))))) (q (q (q (q (w 0x61c352884b1336 0x2554663878110e2 0x3e2c2ce84b3095e 0x26a471089190302) (w 0x25d449e89871e66 0x306443843ad86b6 0x24641d687fd0322 0x314c43843ad9c42)) (q (w 0x208c0cc884b031a 0x25d47108919075a 0x12547ff435b86b6 0xc3409980d2875b) (w 0x1540b5816909ee 0x4ce00683830702 0xbfa220c4410095 0x3bb217fc757085a))) (q (q (w 0x15745c3442d8736 0x1abe3578a9489ef 0x2eb24cdc5330b19 0x31c2663c43b086a) (w 0x8b61de83b9045a 0x149c2918b891235 0x3ba418a8c4a9713 0x3cce54185029c43)) (q (w 0x34e27c5c0bd08b9 0x27d461d4d3984b6 0x40265d486bca00f 0x402e5a18dbb001d) (w 0x402a806c59f1621 0xd84199500b84b6 0x404610d85dca01f 0x404e08481031109)))) (q (q (q (w 0x7280acd1b052d 0x29f4282501780f2 0x406e12e8ff2a033 0x5fa705ce0b0a0d) (w 0x1471a501d896e 0xd9c4e84e3584ca 0x5e42f7501f86da 0x203c07188cea043)) (q (w 0x22964528f58a047 0x3122492cead1249 0x63453d4c0d981a 0x97469b4c4981ba) (w 0x180611f86009a6f 0x1c62751cea31215 0x6345dd425384a6 0x3d667078bfe8e33))) (q (q (w 0xb3e0f981f7059d 0x11327b0cf6104c9 0x84414d444d849e 0x409e1408b34a04b) (w 0x3122814cdeb1a7d 0x112c661502b8552 0x330e50484870912 0x163a816c0bf05e1)) (q (w 0x12542c8502f893e 0x40be52b902ea063 0x1c226bac2b11ae9 0xb4c25042318462) (w 0x169c3a887288943 0xc942e580ad05b2 0x3822384c2050642 0x1ca64eb85a90866)))))))) (q (q (q (q (q (q (q (w 0x1d5a3a8c9111c49 0x239a704c51b0a3e 0x13541784b339666 0x148c2c842f189ae) (w 0x40d63da845ca067 0xf8c2628ca71971 0x2ac454180af0a02 0xffc2c887830d5a)) (q (w 0x9bc1808b0287c7 0x2a4090822f0036 0x27ea117c123077a 0x9be2438489086a) (w 0xee20d2c6c90349 0x96c6e5422f845e 0x13164e083b88603 0x86c46187c11779))) (q (q (w 0x270612d825d039e 0x23aa581c5490b41 0x32c2653c9030686 0x16842bc8b8300de) (w 0x12bc22584570a92 0x61c426406f9b06 0x2d2c48a4d839236 0x243a6e5c91d0d4a)) (q (w 0x2ad44ba4f3f9e7e 0x40de45d86a312de 0xc9a81ccce30039 0x20c36f503b851a) (w 0x1a9481b8970a07b 0x40de05e80bb12f2 0x22541c182610f79 0x225427287bca07f)))) (q (q (q (w 0xa0c769805aa083 0x56c820837d1a32 0x5ec4bc903f078a 0x3b4c2b1503f912a) (w 0x3b4e44a8979207e 0x3356272826119a9 0x339a81fc2a9051d 0x131a16bc2d714f2)) (q (w 0x1386282850709c2 0x186a820c6e71499 0x392821c45904be 0x2aec22e504580fa) (w 0x2f242814abb801a 0x41068208eeca08f 0x2992702c1bf1c09 0x390c4784fff9ffe))) (q (q (w 0x412e29382a0a093 0x1f1a826ca570b1d 0x1e7232bc6570cb6 0x25c502465b8bc2) (w 0x28161a083248f8f 0x413e1aa82db0665 0x414614e82a90df5 0x2c4e2b18b130acd)) (q (w 0x414e1c382b10775 0xa5415bc2b7022d 0x29a214ac2db0526 0x78282ac7af0d4a) (w 0x3cfa173c2e71692 0xca440c8865031a 0x3cfe4e688268653 0x2b0c3968b311219))))) (q (q (q (q (w 0xb9c083802d05d2 0x74507872c85cf 0xb9e19782e905ce 0x1e62237c46f1c39) (w 0x2436173810b05d2 0x38764d282a91239 0x15826cfcd9f12a5 0xba434282db09de)) (q (w 0x13be69c82e685b7 0x176c2d68d670e59 0x1014396450d8a1a 0x17f62dd8e7d0bfa) (w 0x1a163b08e3f12e5 0x742234c43d08d1 0x11a404f809d0256 0x3464141805b1b16))) (q (q (w 0xba41c185fd1a36 0x1b1c277801d0d8a 0x4ae173890d0d92 0xba4095850d0d41) (w 0xb6c362832f0656 0x4ac130872c8257 0x16b2095c2e705d2 0x1cb422c89d5191e)) (q (w 0x74609582e705d2 0x16b42ed84130f31 0xcbc174845913aa 0x1cb40e8812b05ce) (w 0x97430b412b85d2 0x23ec353899683a3 0xaa430f891485b7 0xb9e321863d1c3a)))) (q (q (q (w 0x2132195c3611811 0xaa41d288490d8a 0x7fc10a871f13a2 0x2742234c249070e) (w 0x1412277c23515fa 0x17f6291850d81c6 0x25647a98cfd16c5 0x129c5968c588c3f)) (q (w 0x1d8610a8cee8c7b 0x25823ccc12b0669 0x16461f490d85d2 0xe9406b8a551dea) (w 0x694827831105ba 0x25244a385211dc2 0x2e5436289570d96 0xd7c72b42dd9372))) (q (q (w 0x26e413b82dd1cd2 0x252410685a9172a 0x1b1448689570d96 0x20ec1d38f7485bb) (w 0xcdc60a8e69043e 0x39fc07d833906aa 0xba448682dd0cf2 0x14844ac81a51216)) (q (w 0x255c3658949128e 0xe9c4dc42dd8d8a 0xd7c60a8e691076 0x24360d2890b0672) (w 0x2a0c77483fb17f1 0x3a9c39f866f1452 0xe9c1d28a6514ee 0xba410689b9070e)))))) (q (q (q (q (q (w 0xd4460a883b034e 0x251c29082dd102a 0x1b144ab86cb1292 0x25860d2890b12b2) (w 0x1f045ca8613187d 0x2e4c06b802d0bb6 0x242c0d382130486 0xdca5fcce7f034a)) (q (w 0x264c5fc837395fa 0xb7440a89611cfe 0x1b2c4a489470a42 0xb763628957034a) (w 0x43419b84d516dd 0x32124b0c2dd05d2 0x26e41c380ab0ad2 0x35a25fcc1a51216))) (q (q (w 0x36b419b890d0baa 0x20546818e5b01fe 0xb744b0820d17f2 0xba44a4895912ae) (w 0x2e4216ec6c50d96 0x3fc1af800f03ce 0x8344128d031cb6 0x3f0443b8b8f0aa6)) (q (w 0x34820f3cee105d2 0x1f02486cb9500b2 0x2e3c5058edb1af2 0x3b841748fc1121a) (w 0x16a4352899c921b 0x26ac5c78a0b1db6 0x188c1af800e92c3 0x122c61c85d5039e)))) (q (q (q (w 0x3a3c13b80590fc6 0x24344b089b9172a 0x79c011862b0a42 0x3b841748fc10a32) (w 0x25a45e541e78d8a 0x35c007835f101e 0x8c5c981cf0c46 0x2d9c61c83fb0baa)) (q (w 0x123425887e30916 0x3f04747827700b2 0x26e43628ee105d2 0x36124b4c2e9070a) (w 0x35fc19c880f1e82 0x2a3459381cf01e2 0x26e41c382e90436 0x2fe46bc893097f3))) (q (q (w 0x41428b4bf985d2 0x2092604c41309b2 0x25a45c78bf912c2 0x20920f3c1e70d8a) (w 0x1b140f3820d121a 0x1c4e5a0871283cf 0x3fc1af8b911d6e 0x24361748d031cb6)) (q (w 0x413c11a87131cdd 0x3f0419b83331512 0x38d2389c6c505d2 0x2e545f3825504b6) (w 0x243438980f1112a 0x3fd2389c1e71032 0x12c432887f315ae 0x3dc44a88650dde))))) (q (q (q (q (w 0x1ef2486c2e901e2 0x1c4c486879b0b52 0xba40f389791032 0x35e47e941e78d8a) (w 0x29da389cb8f1dc2 0x21943378387031a 0x18ac0808d7f18fa 0x46c1748c09151a)) (q (w 0xfa486c97706a2 0x1e6c19987c104ba 0x2e3c389890d206e 0xfe487811b05d2) (w 0x22ec4b787290f79 0xfc37784a30c9a 0x3b841748fc112f2 0x3ba201fc1e70d8a))) (q (q (w 0x154c3f184f509d6 0x3f046048b8f0dde 0x3ffa2a9cee105d2 0x26e43778387091a) (w 0x1c4e29981a705d2 0x35fc76784ef066d 0xe1c53b866f0f37 0x2e3c5ca89b904ee)) (q (w 0x3f0429983510e26 0x1e6a389c1a705d2 0x26e45ca827705d2 0x2e3c4dc83cb0f37) (w 0x1ef61748fc10797 0x7442ac74910a9 0x16443ff8ad70f1e 0xe1c24684b10ca2)))) (q (q (q (w 0x1c4c3de89b90dde 0x194636282e9034e 0x1ca4389c6a51229 0x3f0437784a30c9a) (w 0xf2c362891d1dc2 0x3f042a9862b0ca2 0x79c08d86c505d2 0x3d7461c403f807e)) (q (w 0xfc3de86ef0fc6 0x1b1477082e91f82 0x176c3268ae4807f 0x2e4a0f3c21f082e) (w 0x1f021e5c02f005a 0x79c1e589931662 0x1b2c16e803f0d8a 0x1a74302403f834a))) (q (q (w 0x79e51485db177e 0x39fc16ec7c11db5 0x12240f38b310947 0xf2c73f82e90056) (w 0x128c1e58b3083cf 0xba40f38337043e 0x176c34e837283cf 0xba476d87c11452)) (q (w 0x412c4ab4373834a 0x3a9c5148361129e 0x2e544dc8afd04ee 0x6341b98a0f003a) (w 0x41c40a894710c2 0xba45c980fb021a 0x242c4a98e7f0796 0x271481f4373834a))))))) (q (q (q (w 0x372418a82491742 0xe1c2d189bc8947 0x128c7538f751db6 0x253c19c89570bc2) (w 0x128e0d2890b0552 0x305467c83a71075 0x3a9c68a89590c5e 0xd5c34f83631292)) (q (w 0x2c00284a30d8e 0x254c73f83390796 0x7410981ff1216 0x79c1b9821f0432) (w 0x87c16e803f034a 0xfc73f81e706e6 0x3b6c67187c083cf 0x84e0f38b8d05d2))) (q (w 0xb764a886a512b1 0xb721b9cba10b52 0x26e412a8285155a 0xba45468aba8947) (w 0x2a9c1e7111e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1425454),(17,1753174),(26,12215115830),(27,1720413),(31,1094507213153034318),(34,7822338328240803946633),(38,927841582420713503),(40,129205167054897),(41,1058456975657246890),(54,66498447071048940081250442),(55,564568667629312570406059843729),(68,73450729886136926427529384),(69,193138595101796551330933850118),(84,708186330525489717430808944659),(85,4464548965583463874585),(87,68623707732133345900019043124610875426),(97,136355885326525),(100,123615100291544634567647238),(114,117570471175457090184601610),(116,59822521789457141373682874577469112358),(137,963870386419859607),(139,1026919683100868776),(143,11806479223652350337056),(149,1121499123834839191),(150,14563926169),(153,8117544776917985763467),(169,34457485285851971472023562),(184,240186967199489090452979965979),(186,106113543618705),(193,864778000343957537),(203,7121222423158889545867),(207,864776900026572833),(210,1581239),(215,129207851696299),(221,8412728729037172129949),(226,1094492919300546707),(228,972895731106570441),(231,1094477526137757862),(232,1062978719843836079),(236,282270278373146871828672757766),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,134156727500947),(243,1094477526070255694),(244,14905419600110310195234),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(254,107214464712872),(257,1040455772629491847),(260,7261830577983853547571568783458310),(261,10847144907794660253702),(262,9150620989088540336225),(265,73450729886137476183285838),(272,819750800968704134),(273,1035927981531660455),(274,126455515504777),(275,1035927981128999046),(276,1035927981531652230),(278,8296297847301297351307029557559328),(279,239478555724302879372056982676053456799775627191435274),(280,2271889873848535090615370587144226),(281,4706091024657320857554778139656337),(294,10994736881380184383498),(297,129204361732241),(300,1094503917570736158),(305,8707921672960638042284),(306,1053937981860438154),(307,1053944579131490442),(311,1026942225639669967),(314,1053939631262097546),(317,1067478468093370536),(319,62871669612204502599942280),(323,1080993116742566029),(326,401447),(328,1094492918763610251),(329,1085468127255675049),(330,596756014607177867081553363110),(336,299615645461891771488432029721),(338,9150666051479267893455),(341,136355885236413),(347,72846193157825370428661928),(357,8892357563211104788625),(359,1080969475833340078),(362,103916399665322),(363,309519768837001462063827255318),(364,11289920815357093109778),(365,15436562534),(366,15705161806),(371,911196413097157739830150037551),(375,837769598330101906),(376,968389930576674995),(377,8855139796093801996316),(378,1089973376620322962),(381,289712426013869455805281026054),(383,4549863866991713334727723922855662039916445762),(384,842274846889287819),(386,12550840490),(387,819754099772031030),(404,1008911880251703329),(405,9187573050422951600297),(414,123617129618052973334986786),(418,132506923573455),(425,1080972771884539985),(429,16241279009),(430,8855495607955443761286),(439,1116998273120755879),(441,73753441154556978670264398),(456,7084252354570109820987),(462,2515266397298923014271456770277404),(470,11843318655411645177888),(474,1121523315976298665),(479,100060860170257),(481,118761685704851),(484,16242180192),(485,1094484123408851079),(497,1271282688770091462077457424766480533688680471),(498,14794739153262386675778),(500,8486430102296889712670),(510,3579060206902842753046),(512,9150666051479267631279),(513,12027736546106405347334),(514,129208052834443),(525,1035945575865450695),(526,963883583378350214),(527,1035941177416278150),(528,1035945575462789254),(529,12987440184071574749216),(531,16309256405),(533,13577312602188029632529),(534,96718677764131256539545629),(544,977373488317800582),(548,132505044304017),(550,106115422871725),(558,128656954998922),(559,127005405601961),(562,13429788191944845434924),(564,21102972431202087181341646160575147628566088515612),(566,129207784546474),(567,111611974221965),(569,63173938086708093874684044),(573,1080969473349263407),(575,15101190349),(577,72846193301955953345216706),(584,13577366650333038239821),(589,15200626076826045120544),(590,1085494518957334697),(592,11437787561850562945079),(593,601708682159678390551392116814),(594,12987052816778589241376),(595,8412728724089973891266),(598,15237276345301798739990),(601,8412728724089973784721),(602,8892357580805304238225),(603,96768768532615),(606,1090000316399501390),(607,1080981022584717456),(608,7084387477404552478753),(610,19647258430245742634549270),(611,1522279351851835410),(614,995413729444282515),(622,1089988771796639890),(624,103375628089502813068115986),(626,129205167079563),(631,8412557572458243514535),(635,1080993118353596627),(637,8154420235271450837128),(638,73752592536779443454320793),(646,12617969311017995788313),(654,9150548933144977547322),(662,133605831155925),(663,8634098642579342352556),(666,132502896590993),(669,118211795427475),(676,8412728726838417309849),(681,4929204959448808454564783726870606),(683,1117015867454570648),(684,133603280773267),(685,9150593986187708530825),(687,14764630091),(693,123315045737123898500644930),(707,7674750854956036858001),(708,8855446083207043825808),(713,129205234262191),(715,1013428127752528022),(722,299615645461932311582263738393),(723,194621209395299),(725,1117015867454570701),(726,16242229475),(727,16242262243),(728,1117005966950203439),(731,14757953769650516557876),(737,1040450275608486038),(738,1080993118353195051),(744,16309362903),(757,1058472918575931567),(758,1026940026280861894),(759,963870386419859479),(760,102816485187731),(761,73450914551752541345202310),(762,1117024664621293736),(766,12618009843414642122777),(767,1117024664621465800),(768,1117024664621465777),(769,616567892894588971334980010152),(770,1117024664621220008),(772,1062978718233125037),(773,1040455771153162409),(776,106115422855307),(783,4178562649800603590217099876106272),(785,103916131229862),(786,7627097172625338603273428251639856),(787,133605830877331),(788,968361341193633816),(789,1117015867252736089),(791,7896134288640320413774),(792,130307833176236),(793,131957301805228),(795,65288746582760457151651976),(796,9150404801458388541468),(797,26296202859679909463449626),(798,71032804631083553853554823),(802,6936696433976766767243),(803,8357145076113027251948350610014240),(804,1020100375767547252664519032864),(811,4464630027627306311705),(812,93696068076206599713513494),(813,299615645461810701747874029590),(815,1117027413534564537),(824,97020909219052508233990176),(826,36574286196933771651383344),(828,100616656593031),(832,136355885498580),(833,136355885498548),(834,1080987069696835665),(835,136355885252788),(837,8965991421517195763846),(838,102816082665617),(852,133056612008000),(855,2515301073221988146218706173182010),(862,864793944873386140),(864,163425615864559321056148537350),(865,113258019545119),(873,14351864145614343323654),(874,1035945575932575878),(875,14499438098204019736582),(876,133051376967708),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,14942159955973048975366),(880,15089733908562725388294),(881,15089887040847405711394),(882,3449143),(883,3023169),(884,3514655),(885,3547439),(886,1008893188419584033),(887,936862534497353867),(888,1094503917571219669),(889,3449113),(890,3514649),(891,3547417),(892,188030850195478),(893,11812519982),(894,3547421),(895,3383583),(898,2810177),(899,3547423),(900,487335859328077714710117989813254317572143),(901,14647165183078376472610),(902,113258019414033),(903,14499591248083033849922),(904,1837536825339363386),(905,128655746375744),(907,3186987),(908,10551929459065653248025),(910,3350827),(911,19647258394225192691089440),(914,26599578134329822517215302),(915,71032730740514567887077510),(918,1982698),(919,3187043),(920,2892087),(921,2548015),(924,3547447),(925,13872496542763753201720),(926,80273610948675),(928,1053955569616281631),(932,3547457),(933,108202661326189092844003375),(934,131957167767754),(935,12483543070),(936,1058459724906233920),(937,195614475623089176797392363538),(938,8338820125312871612444),(939,15052993570294320398402),(941,711654508333490204),(942,2908499),(943,15772287183),(944,8523238035800787697811),(945,711649014735487006),(947,851282596369686674),(949,1040455772629557383),(950,11437373169657520209951),(951,3187027),(953,1035908187906162790),(955,1026942224498704541),(956,837749804301860971),(958,3514711),(960,8928944795037245456498),(962,16309108883),(965,3023201),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,9187320823005027131558),(973,73753441141035734158958730),(974,31435871654542306642878486),(977,9150666051479267565734),(978,15772385487),(979,15033909344),(982,100616052662407),(983,1053922586415644778),(986,14161272979),(987,100616052662425),(988,6494033124652764766344),(992,15705358563),(994,36574286124867380446691360),(995,66498631664601462463430801),(998,31435871780660690543067206),(999,87421443252359),(1000,122408203798455938494070850),(1001,222109000089699),(1002,1121523314097250473),(1003,15772426445),(1004,101167352135719),(1008,1302551),(1009,8892357580805304344770),(1015,7600923336367873310753),(1016,1089984367172116511),(1018,810742502202146832),(1027,684627416971264024),(1035,1117005965338992671),(1046,6752183951195412414550),(1065,9039999102784299049162),(1066,15975173134796753993745),(1083,1094493471136735379),(1084,10671562899),(1086,819735405792378934),(1088,837749804301860922),(1090,864771402066083904),(1092,129205234262155),(1093,102266997989527),(1095,927821796849270862),(1096,26296534923593984359268377),(1097,963869287847886934),(1098,1008886590141939808),(1099,74962440756647601322213550),(1100,1089973926376104075),(1102,11806208973589243494429),(1104,927841589400092719),(1106,1116998272919207993),(1107,69521167655635012883234963),(1109,98967590600828),(1111,2535600817311215543840439949131810),(1114,111611974123661),(1115,614091710584585833374241325254),(1116,1116998270905163831),(1117,15033229408),(1118,1121529913046376658),(1119,8634085150470546735193),(1120,16309256339),(1121,116009685147786),(1122,14429708423),(1124,1035927981598785670),(1131,7600716163088030679087),(1145,8265105217604838694970),(1170,14497112150),(1176,1053945129088696458),(1184,7896044216647773003834),(1197,927847086018789423),(1198,927825089276403736),(1199,130302598029450),(1202,132505043869767),(1203,113262181204015),(1213,1035926881885814886),(1225,9150679559526753427591),(1226,9150621011629736509529),(1229,12987052816778924392473),(1238,133605160050886),(1239,100617059377297),(1240,12322934001327489499206),(1241,1026942225639678146),(1242,13893189713),(1243,13893189833),(1244,133603280773303),(1245,3383655),(1247,10588994084000590200861),(1248,73449143452635238231269527),(1249,932356735510749238),(1251,9150621011627119288416),(1252,3449209),(1253,9150593972441799458873),(1254,133051108532248),(1255,29319698112935438443741216),(1256,1026919682631098536),(1257,1697919189174255696),(1258,1058470170803527819),(1259,1094503917638443206),(1260,8412692696941886718105),(1261,3383599),(1262,29319698112917294823981078),(1263,299615645461932312132019552281),(1264,36574286124865180886564896),(1265,12986944725439260139551),(1266,13872496542763753201752),(1267,13577312604388730871887),(1268,4464580488031405129753),(1269,127243907148985244444270679),(1270,1058469621786099919),(1271,36573843430029008950460454),(1272,36574286196931022469922886),(1273,1089966776999886879),(1274,3481959),(1275,122408351372412926619615298),(1276,129207381934287),(1277,1026942225639629000),(1278,74962256293719262832951494),(1279,118211393175687),(1280,133605428486346),(1281,1026938926433222791),(1282,11437274089914821189654),(1283,1040455772226789511),(1284,8412670175645416308881),(1285,1094475876802961555),(1286,73450766883216111613165715),(1287,129205167055014),(1288,1058448729051619463),(1289,11142297321521979711530),(1290,869295894763380881),(1291,13893156945),(1292,13577735992232330985520),(1293,1094478076094898346),(1294,11806425149669892284448),(1295,8670739917045080899614),(1296,7600743148397011410975),(1297,87971601784967),(1298,1040450275608043655),(1299,9150666052577504313512),(1300,1040440377856114857),(1301,1008911880251637793),(1302,1044962120431952007),(1303,8965991420966902775942),(1304,123708951281809),(1305,123705729663121),(1306,14429905055),(1307,11437526296992653131814),(1308,74961665921321318558793817),(1309,15369650290),(1310,136355885252793),(1311,118211527385238),(1312,1089970077414260850),(1313,34156139369264188121284678),(1314,1080977170870698031),(1315,36574175493949131160223792),(1316,837771247731761298),(1317,914316493377355804),(1318,111225344855148633803726895),(1319,133053793386560),(1320,118208238706841),(1321,129758144053387),(1322,7158165463545855164550),(1323,3514721),(1324,2892097),(1325,1445708812874547232),(1326,3481935),(1327,75263048690878600000471176),(1328,3514703),(1329,29319845686869884500394006),(1330,11806461196059701379097),(1331,29319845686888028321480733),(1332,80273610948732),(1333,8412728729037776216258),(1334,1040449725382910154),(1335,12953313433),(1336,1695939),(1337,64080595611984007657504902),(1338,3383607),(1339,36574286084320138514333728),(1340,2629943),(1341,19647073926779507122053142),(1342,2810167),(1343,3449175),(1344,26599578080260235488083990),(1345,3383639),(1346,3088727),(1347,2547999),(1349,7600770207383070752815),(1350,1040432131183337622),(1351,8671005642625087791238),(1352,2892119),(1353,869293696008290350),(1354,14315123807345938333762),(1355,12214255646),(1356,87971601784979),(1357,133606032556210),(1358,16309330098),(1359,29319845722916825407553568),(1360,1035941176475836487),(1361,1094503367748239538),(1362,1058448728581857446),(1363,14430003350),(1364,1062978718233223343),(1365,12885426235),(1366,1094504467595583658),(1367,127005875372207),(1368,3383631),(1369,29319845686895725909688352),(1370,1094503917571162290),(1371,133603213525139),(1372,7121285486749087408273),(1374,106115422896285),(1375,7895909108658951888924),(1376,127005875364010),(1377,100617327722526),(1378,85766269542459),(1379,8855495625551522644155),(1380,1053928081825734717),(1381,133055269953675),(1382,13208413754460270542886),(1383,1094493471136489619),(1384,116560246309013),(1385,923325895078477964),(1386,16309215382),(1387,102816149790859),(1388,842274297670213779),(1389,3481969),(1390,69823436044572409723961478),(1391,129206173802669),(1392,810742502202245148),(1393,1080987070167130256),(1394,127007553347719),(1395,1116994424628682904),(1396,11806208971939372072977),(1397,6494024117452704669832),(1398,118211460325511),(1399,87421711753366),(1400,1116998273120780461),(1401,7933032294136094572679),(1402,103366643761203),(1403,767579650770084912868771586086),(1404,1544801199621603384),(1405,15772385485),(1406,12550873269),(1407,102816149790893),(1408,1042418959786412277015595376678),(1409,564568668108990981562980106393),(1410,13872496542762679066649),(1411,1400686012351053880),(1412,977380085656101010),(1413,455612715245090992391564951686),(1414,9150639008432972570679),(1415,12953313437),(1416,114363102060679),(1417,123158994174108),(1418,11806758478165328724000),(1419,1116976274834137143),(1420,9150666051479267909830),(1421,279807093454708262015361998880),(1422,13893214406),(1423,12886425664),(1424,13872496542762075086873),(1425,14429708435),(1426,129207046365319),(1427,12282224787),(1428,13208332681418425950255),(1429,133605428469962),(1430,114363102470279),(1431,74961665682618988334882871),(1432,15772278982),(1433,931005871429744064899861381174),(1434,129205167063215),(1435,7084261359569871495198),(1436,14430060691),(1437,279794095952431733781381193750),(1438,19647258430258388293386262),(1439,34155991763780352463994912),(1440,12685009069),(1441,11745444009),(1442,310374242490502703344517289643383903584392),(1443,132505044328583),(1444,195),(1445,15772303567),(1446,1693481561116835896),(1447,7416487435123968778406),(1448,8486213926217247629345),(1449,15100797075),(1450,96722920708922994317451296),(1451,279803768724178326555694850080),(1452,11208482951),(1453,972895730905194646),(1454,1013428127551529110),(1455,864770298594459695),(1456,16309215434),(1457,13577366650333239574576),(1458,3449191),(1459,127008023109834),(1460,34156139261156903793066016),(1461,8412728729038313152706),(1462,129207717478605),(1463,118211594215559),(1464,8412710711340798935190),(1465,8412710711340798976150),(1466,15101304991),(1467,8855301946026721869968),(1468,123314123386407213708361757),(1469,1117026313419038930),(1470,8412728726839155589314),(1471,968389382498336903),(1472,927827294809350172),(1473,1026944424931295426),(1474,13872496542762007986201),(1475,1080993118353596618),(1476,864740062561566745),(1477,1693488158186733624),(1479,74962366776000577105117318),(1481,1094477526070509718),(1482,133603213631658),(1483,106115422855338),(1484,15100797073),(1485,1103487474507022492),(1486,12483493912),(1487,819708462119526417),(1488,1099011914909311159),(1489,133605160050838),(1490,8412683683695116361863),(1491,133605831188693),(1492,1121529911972421813),(1493,16309305557),(1494,129206576603334),(1495,71032804631083553853587650),(1496,12986944727638752886809),(1497,118211594494102),(1498,19647110851799450076315670),(1499,34155991763778151360233489),(1500,1720525),(1501,10551929440923711389721),(1502,1094498968359362743),(1503,127007620407462),(1504,11806479192865420607517),(1505,1058470721096212658),(1506,36573843362462369485094944),(1507,7674741838960152158348),(1508,1544788004408262688),(1509,29319698144468883111936022),(1510,1022435325195247754),(1511,1008923972597653593),(1512,1040449725517127830),(1513,1013413832088191132),(1514,8966144543904526360744),(1515,87421443293329),(1516,129207180632271),(1517,10671595665),(1518,118208171548817),(1519,1589814654229102662),(1520,29319698112943136233275424),(1521,1116978477548707933),(1522,26599578080272879938953242),(1523,1094503914618151051),(1524,927843788423381039),(1525,1085494518957400233),(1526,12987052816778052313120),(1527,118211593429015),(1528,1035925232752582790),(1529,109413152407687),(1530,1040449725516931207),(1531,29319661219450040407744537),(1533,55616491349509745386070151),(1534,927843781712404511),(1535,73450914556265487358607560),(1536,127558852821127),(1537,136355885252797),(1538,1089995918286594247),(1539,131957100331120),(1540,8966158069548157690003),(1541,557137701925110516157045162118),(1542,8560329705974331457736),(1543,1094493471136932041),(1544,100949475365906288218857546),(1545,136355549470817),(1546,4612122915974116999197),(1547,96718234826095207838384153),(1548,1302561),(1549,118761685926023),(1550,14765646029),(1551,1040450275608510671),(1552,55497419007051623021921723318199173186),(1553,309521583996816496009782427728),(1554,11843201539279130247199),(1555,69521204589670402503540930),(1556,109413756493959),(1557,7674768860558251925640),(1558,240186664156269352916145717279),(1559,8486331036855090659496),(1560,73450914538248339331809474),(1561,132502896558225),(1562,10551929453568162258970),(1563,454634856505789179925252620882860688588866),(1564,133605831123122),(1565,13208413754460270772294),(1566,129205569806509),(1567,7452921503326864146454),(1568,102264380407942),(1569,116010826260627),(1570,37783396393906147640672288),(1571,1121523315976364201),(1572,2398324453952576544793),(1573,8412557572458780418214),(1574,134702725243058),(1575,128653062021144),(1576,12953313425),(1577,15100797085),(1578,8265010643666361106462),(1579,129206576603341),(1580,71032804631083553853604034),(1581,106113543643286),(1582,1080992019110232231),(1583,1121529911972389045),(1584,29319845722928921377816598),(1585,1008911880251736097),(1586,129207381934285),(1587,1117026313418997970),(1588,8928926761944420720733),(1589,12214689846),(1590,12214755382),(1591,1932165742687092768),(1592,123617277192009961460531234),(1593,8670987639222433071242),(1594,1022417731398590602),(1595,1040432681274515591),(1596,118208238706823),(1597,299615645461891771489036132384),(1598,103366643605651),(1599,1094475876803010707),(1600,1013428126947156118),(1601,1540352024746057750),(1602,16309256407),(1603,16107651184),(1604,12618009843415447429145),(1605,8966198612941531087050),(1606,1080993118353481932),(1608,1094478076094881962),(1609,7121294492848293650486),(1610,4929207435329698817189611755372738),(1611,34155991687204313848217632),(1612,827042477460455760500823244872),(1613,11806353092076122865689),(1614,8966203116541158547657),(1615,824258249557745814),(1616,74962366992199753001500882),(1617,1094504467595583690),(1618,972895730301067417),(1619,9150449853946866901047),(1620,103375628089503363965288518),(1621,1121529913046163637),(1622,15772385419),(1623,8671010152272834715817),(1624,7674750846159474008204),(1625,8560329705972183711912),(1626,132506923581645),(1627,8412584596254762442891),(1628,100957481266335730660638790),(1629,869296444452053046),(1630,127008761258150),(1631,8154397742012795330696),(1632,1445708812874612768),(1633,8523422699330978988177),(1634,1040450275608019079),(1635,129207180583113),(1636,133606435119243),(1637,1040455772226904199),(1638,9187505488733838868674),(1639,1121530463204868153),(1640,131957167767759),(1641,129207784317098),(1642,8929282580404407255179),(1643,1094503917571096746),(1644,1089973926376063122),(1645,972895730502393991),(1646,9187505488733100589209),(1647,547234786332095281645961289864),(1648,1950157048700657686),(1649,129205167079599),(1650,299615645461932312131952443417),(1651,11806479192865622130720),(1652,1026938926433493127),(1653,3579060207452397232153),(1654,125357883195549),(1656,102816284008587),(1657,75263602025646816876478609),(1658,1040445877025063113),(1659,55617266144289887205113992),(1660,8966176069101918019757),(1661,16644980856),(1663,125358352974024),(1664,11745443879),(1666,65288783476248604570755222),(1667,15772278865),(1668,8670987641971212140682),(1669,711654512695975969),(1670,102266796220470),(1671,136355885252777),(1672,1085481323207401670),(1673,7674566196924947456136),(1674,7969961822627082592394),(1675,571996609764109550677930729494),(1676,864795044317855900),(1678,14765351051),(1679,873796744135131270),(1680,125358218756290),(1681,8966135548799832473746),(1682,1121496924475826326),(1683,118208238706835),(1684,8486470663288824971398),(1685,8486470661088258187398),(1686,133605831139506),(1687,133605831139509),(1688,3367548648892260790728930442054176270729756678),(1689,8966135551548611543186),(1690,837768498281513018),(1691,96722736381154319414001696),(1693,125358218690699),(1694,55616823422429918951276689),(1695,873794544776331398),(1696,8523413684433464967302),(1697,11806208973588706598929),(1698,968391031765778567),(1699,67707557569739948162424879),(1700,8929093429220057890962),(1701,131957301944492),(1702,1094498966815826101),(1703,1040455773166624934),(1704,73450766964290252902662348),(1705,69823804979453883109982342),(1706,888878731603387024313852297264),(1707,68311946525965274389201002),(1708,11031603344631304355874),(1709,279794095952418218034696757270),(1710,702640713217089569),(1711,1026919682631073959),(1712,1445686270402904102),(1713,1008919575893114927),(1714,130305685299339),(1715,1080993118353318058),(1717,6752197464743073595422),(1718,1040455769877831815),(1719,133055269912722),(1720,963870386017198219),(1721,56221802931155386057760826),(1722,111225787599529899735916561),(1723,58639691477383589835980938),(1724,1094503914618151059),(1725,579424854795101851275612274862),(1726,8486511180284925698087),(1727,1099011909875818634),(1728,1121528813870399654),(1729,9150449837458353037343),(1731,1080977169931173935),(1732,86871082917935),(1733,113260302041135),(1734,54408192786748712834834463),(1735,13872514559909699452984),(1736,1008919576832639023),(1737,12617969311018801094687),(1738,716156463526002742),(1739,8929151952371149709393),(1740,12987070831177165439005),(1741,1085496717980573866),(1742,113261375897744),(1743,8855365002462174257199),(1744,1121530461661241528),(1745,927847086958313519),(1746,8929021365024385925136),(1747,108202698242195238399959087),(1748,8412584591307564245127),(1749,564559297937638673671957897362),(1750,1117026313418735794),(1751,8412526042313250930856),(1752,56523923687580202316316702),(1753,127004197232670),(1754,810742502202261534),(1755,864790096045736000),(1756,1117026313418776754),(1757,12550791341),(1758,111063292403859),(1759,8523413693231168536710),(1760,127007083249801),(1761,1094503917571063974),(1762,8486466149785069477952),(1763,1094503917638443174),(1764,102816753819818),(1765,115462614024256),(1766,65289410570967669760229511),(1767,837765749569536138),(1768,1080977166776803345),(1769,123705729687702),(1770,100617126535303),(1771,9150287705671201398812),(1772,833266548525547670),(1773,927843787483856943),(1774,73450730012249808406995078),(1775,968376735967305887),(1776,7932924197847889428614),(1777,532372856547274895651708911754),(1778,873796744672002182),(1779,8486321976872633163830),(1780,53199082463666751790989448),(1781,96768768680071),(1782,1058470170803527855),(1783,29319845718421472788291606),(1784,65289927304997658451706002),(1785,127005405601927),(1786,8670987630975894544518),(1787,932341339932147846),(1788,8375664084311025746090),(1789,1085496717980590253),(1790,12483428368),(1791,12987016787981905813536),(1792,13577348635934797389872),(1793,111225640025577860217970735),(1794,65289410557456870878118033),(1795,65289410719586457463455889),(1796,123314123386405015691821122),(1797,1364638521352568854),(1798,131957099831408),(1799,1094503917571219657),(1800,129204428857483),(1801,1058472916629209118),(1802,15637799081),(1803,255044967790932805512935505942),(1804,70730536080009972552138919),(1805,7158183480145334165638),(1806,1080969472007086127),(1807,7121262966551994310710),(1808,601707775612887633269370511526),(1809,129207717453969),(1810,129207918780610),(1811,927820696397815889),(1812,6936682920978861400203),(1813,16108044400),(1814,31133086873891927057096778),(1815,1035941172315086919),(1816,103916131229846),(1817,1094475325906272403),(1818,70730646913613844503167147),(1819,9150666051479267508390),(1820,7158183480145870930054),(1821,1117019159747502185),(1822,15772434637),(1824,113643491624268673533354039),(1825,15772278985),(1826,1080993118353195178),(1827,9150639029324163661929),(1828,8412589094907057373352),(1829,1026926829993599151),(1830,1116991675178483832),(1831,15237555602568321450054),(1832,133603280773301),(1833,255044967790932804960025493521),(1834,131954348261472),(1835,74962366987671961165291689),(1836,7121285486749087408281),(1838,9150679559526753444023),(1839,16643981371),(1840,8486322025807343886470),(1841,1026940026146660546),(1842,68917073748281861346967709),(1843,16644522104),(1844,124806650757288),(1845,113262180294687),(1846,8523422702080295076047),(1847,8412526040113757872262),(1848,12282224775),(1849,134156727894231),(1850,133605160050823),(1851,123615100178952994481725446),(1852,7158160953350030549130),(1853,15772303499),(1855,1094477526137757831),(1856,68915671629080378624761991),(1857,128655745876027),(1858,79173159346223),(1859,113259362353199),(1860,55616380669045303061651592),(1861,1040432681274720431),(1862,761939),(1864,1099011915513651410),(1865,7121285486748886106257),(1866,133051511185438),(1867,65289853522512868277403784),(1868,1121521114201645228),(1869,873798944500736138),(1870,133605092581515),(1871,129206576603207),(1872,1053941280395296874),(1873,9150512907648506642489),(1874,13825065019),(1875,927840490828922958),(1876,8486430115490425069607),(1877,702645114417717281),(1878,14497276099),(1879,15436873824),(1880,1089984369185931311),(1881,13825949774),(1882,1540347076876484630),(1883,1008905284121591904),(1884,128652525150224),(1885,7896044219949998620695),(1886,1008893188151312417),(1887,74960116241692341310070841),(1888,133605965357206),(1889,133606300901577),(1890,133605092892873),(1891,11437373169657520111647),(1892,65289927305004256930644102),(1893,8117436690524915531921),(1894,15705309280),(1895,1099011912090706067),(1896,945838393240854617),(1897,8264983605573170806880),(1898,129205167055017),(1899,65289853400915678606860424),(1900,15704653840),(1901,1094498966815842487),(1902,1121529911972405426),(1903,702640712008982556),(1904,16644989123),(1905,9150512868060786516039),(1906,15033327712),(1907,8966176083945324929159),(1908,1099011913835569335),(1909,65289927304997659861041304),(1910,11806425149670160719904),(1911,15101075615),(1912,10671562887),(1913,9187311809207024689182),(1915,65288783422209257534333078),(1916,1396214294466838550),(1917,8265069192108837552161),(1918,614076899472173896322188918918),(1919,14765629579),(1920,1026919682966642856),(1921,6862891410292029530143),(1922,1053944579467083944),(1923,747805852612901954708832616486),(1924,1035914782559559727),(1925,1917114),(1926,133605830910099),(1927,8633945525140551712796),(1928,14765711507),(1929,1035907085978165295),(1930,1053921484755820575),(1931,128656686399566),(1932,931005871798895159290219675704),(1933,136355146842232),(1934,13577312604388730609711),(1935,65288156192370657376403591),(1936,15704998013),(1937,12483125306),(1938,8929093430319905046642),(1939,128655344189494),(1940,15704768542),(1941,106115422830749),(1942,102266662387880),(1943,1982523),(1944,1982650),(1945,1860035030454779926),(1946,86869740740625),(1947,86871083286607),(1948,1008893188419747873),(1949,1058457524204880006),(1950,8855301930079440609313),(1951,16241590296),(1952,711652310518341665),(1953,8855504637700055998634),(1954,8634040080387332194393),(1955,7158178974346951868550),(1956,711654513232846881),(1957,8855473044873370263623),(1958,9150512885652569923662),(1959,9150422813660022513722),(1960,102816082386993),(1961,927827291655610446),(1962,963853891463290969),(1963,8634085138372831223839),(1964,73450914556265487559999694),(1965,927847080649941023),(1967,16107069552),(1968,579420622632305915048553078936),(1969,8929251076100085792921),(1970,16643981427),(1971,102265051389980),(1972,98967590600819),(1973,127007485648977),(1974,129207784300683),(1975,1094506666618601651),(1976,12013789331),(1977,8264843959342521901081),(1979,102816619511955),(1980,564558995374124356240726499467),(1981,9150593952648576835612),(1982,4929207435027467398315301236441282),(1983,1035941174596911151),(1984,136351925076083),(1985,279803768576640410460558196758),(1986,9150593984536695742522),(1987,68008940267284168001929247),(1988,128657894359136),(1989,1053955572636999818),(1990,133053457760431),(1991,1058448729051619475),(1992,614090803558139176332473483398),(1993,58034269170230913495998497),(1994,16644915320),(1995,100615985537177),(1996,9150679541931815551110),(1997,8855495612906467377286),(1998,972895731106586825),(1999,460562359745172693794660237361),(2000,7416487435122425118868),(2001,8486466157489234174016),(2002,133603750527158),(2003,74962366929137810325889171),(2004,954879131560116373),(2005,15772459210),(2006,534854175943384603354314457224),(2007,711654512695713825),(2008,8634085111984552419361),(2009,8634085138376321482785),(2010,702645109115854879),(2011,8634085138375918829601),(2012,7932973748439779303562),(2013,571996609764109550677863374870),(2014,878307482668359705),(2015,864770298594459679),(2017,12953026672),(2018,65289927079803932852248712),(2019,11806425149670160793647),(2020,4381461043096104420541146531512456),(2021,96723215973969593341706272),(2022,72542633411202530060918817),(2023,864776898683871263),(2024,8486322008206566809616),(2025,73450877491616362158702726),(2026,8633859946850014077069),(2027,127005338443921),(2028,15827815375333176762400),(2029,7121285482350571135129),(2030,7158178969948368552070),(2031,1058467422225785007),(2032,69521389057112788866498754),(2033,8855473083357954695207),(2034,121508719747229),(2035,1089984371199443058),(2036,9150593953745940783137),(2037,8264961087019841667105),(2038,8412557572458780418217),(2039,11812552750),(2040,1089966774986334239),(2041,11677589535),(2042,11677196305),(2043,136905438937200),(2044,8117288054694178070667),(2045,123314123386405014953541657),(2046,7121222423158084165768),(2048,963857191877664907),(2049,133057081180274),(2050,133056611459186),(2051,15680277460337350688838),(2052,75264598334491976382431388),(2053,1026923531458699403),(2054,1013423726417600647),(2055,1121496924475957398),(2056,1040455772025577647),(2057,7932964730244871307328),(2058,7084401003052076974236),(2059,11677589521),(2060,1400667868462891030),(2061,1058448728245526559),(2062,96768768598151),(2063,9187505471138766872729),(2064,7896026206651001520151),(2065,7084369463005371957271),(2066,127005338452137),(2067,1067482316853862573),(2068,7158129430352333258890),(2069,34154552728566677006180377),(2070,1089987120515678387),(2071,15827815375333176377361),(2072,12987016787981637378080),(2073,12986944724889504055321),(2074,1053955573173870730),(2076,129205167079470),(2077,1396146124410462230),(2078,122406654118801119232802826),(2079,11142342363015744405542),(2080,279807093454649707523289243680),(2081,1058470171138973835),(2082,117570950840354147607502871),(2083,29319698144469983294652438),(2084,1058456425833545786),(2086,1932097572630560800),(2088,91267048939569),(2089,11806767449630455365649),(2090,128652659474566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575936 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c67c82851559 0xc5473784a30aa6 0xcb411a821306e6 0x31f2109c94d03ce) (w 0xe12251cf7704ee 0x79c251888f04aa 0x154e17482130666 0xba42a98c4d1d4d)) (q (w 0x1fba1b9c373042a 0x154e0c08aeb02f6 0x282c328ca2110c1 0x1c7c2a9888f1cf2) (w 0x741128bf10552 0xe1c5ca82491382 0x242c4a9892103ce 0x84c19981ff034a))) (q (q (w 0xe0401f837305d2 0x149c53b421385d2 0x21843378947031a 0x223c73c879b020a) (w 0x694485894d1242 0x255c1748381070e 0x1a7674e900086e7 0x42c4a385270a09)) (q (w 0x28a454183fb0d3a 0x3b6c77687c10e7e 0xc041308553003a 0xd8440a895706e6) (w 0x3a9c1af823b0482 0xe1c1888b9504ee 0x73c06b83390702 0x254c48582131726)))) (q (q (q (w 0x79c01f82e9034a 0x1a6474c8ba08427 0x1b446298bd28603 0x3b6c3e08b672002) (w 0x73c18089b90c46 0x18142ec842086e7 0xdcc1af80ff1cd2 0x16424589b70602)) (q (w 0x188c0e7827704c2 0x1c4c48e43019372 0xba4180838486e7 0x1f042878bbc8603) (w 0x39ba210c48b0daa 0x17543348d4d0b7e 0x1642458421042a 0xc045ca8be704ee))) (q (q (w 0x2a6a180c9b905d2 0x9dc27784219cd2 0xc4411a82e9172a 0xc042a9c3370666) (w 0x154a180c2e91372 0x2ef22a9c9b905d2 0x17560ef81e307ba 0x73a34cca1b18fa)) (q (w 0x1a765de8edb1186 0x99434fc6130da9 0x2f340e789c1042a 0xc642518e691eee) (w 0x1a742dc81e30f36 0x1ca618085530d32 0x312c13285a90d3d 0x128c18c8729065a))))) (q (q (q (q (w 0x2f340f1879b1eee 0x154c34c869d0b72 0x6940f382130602 0x1edc40f403f807e) (w 0x6040c3819910da 0x79e29089e48333 0x3512109c4151639 0x358450e4301821a)) (q (w 0x1a76290858c8d33 0x7aa34fc7990661 0x1ca60bf887901ea 0x1cb23cccb090289) (w 0x12d4329479b9372 0x1fe414e82a91332 0x66431880790e3e 0x254449a897f0ac6))) (q (q (w 0x2e5412480591a42 0x78c10d85d3003a 0x211c26787c109b6 0x2e847748e7f03fe) (w 0xc4431183a5122a 0x1e6c1c3839f0632 0x24d44bf872d03ee 0x4447f285628333)) (q (w 0x12d639683b109aa 0x188e4b18f450a05 0x8540e7835f0969 0x1cb42a982771d42) (w 0x18c602c800d000a 0x12d41b0804714bd 0x30c0b0877702b6 0x1f0433485631736)))) (q (q (q (w 0x154c49a897f0c62 0x9dc0cc8ea10e5a 0x24c402c800d000a 0xcac06185648c63) (w 0x18c47748bbd0f82 0x3a8449880590e5a 0x2e540d2819904ee 0x130c311432b8e5a)) (q (w 0x1cfc3378a831dd2 0x6347a283b914ee 0x378c48a899d103e 0xd641b0835f10da) (w 0x3a8473c833909de 0x35c127825b1382 0xe1c1958553172a 0x66449a897f0e5a))) (q (q (w 0x9920ccc72d1372 0x78c10d8f770946 0x1cb44618bbd0f82 0x25e47aa8c3e8657) (w 0x5ec07b8b750302 0x25644b5808710ea 0x16e46908e9d0ac6 0x164396801101ae)) (q (w 0x13be195825b003a 0x19a46a685bf13a1 0x664352821509de 0xccc4dc8277039e) (w 0x337a0ccc72d1cfe 0x158c0ad87770aa2 0x441d88897096a 0x2ef41128277001a)))))) (q (q (q (q (q (w 0x2240d281f51a9a 0x6643e086691872 0x73c195825b00b2 0x1cb41998e7f1372) (w 0x1cb2044c72d172a 0x10846254199972a 0x9ea112c2990476 0x9dc112427b8b7a)) (q (w 0x144dc8afd1262 0x664044832d0e5a 0xcae21089d0844b 0x159a210cf330e7d) (w 0x40473c8059096a 0x40639689b904ee 0x44626d84d50221 0x30c49880590ac9))) (q (q (w 0x4040888ee91c42 0xd841af83591dc2 0xc4413b832b03ea 0xcb40cc82251372) (w 0x1cb42a980890e5a 0x40674188ea8113 0x4463f386ad0ff1 0x211a044c0891e15)) (q (w 0xf320ccc8330d5a 0x5e2112c2c906d2 0x6143f4432b824e 0x6167d7883510b6) (w 0xae4196c6a51d41 0x3c2a1acc28b1526 0x5ec79444b58702 0x211c4b8818909df)))) (q (q (q (w 0x5ec37645658302 0x12d41d185650d4a 0x12d678581810d9e 0x6040c3817b10e9) (w 0x1f0415d8df28acb 0x1646d6893103d6 0x18c646085630d8e 0x6444bc88010af2)) (q (w 0x22ac0bd8f29032a 0x213c1d283a7070a 0x1cb44a2891d0aca 0x159625a8f0b0302) (w 0x6442bc86310ff1 0x3a840bd8f291eae 0x1cb41d283a7070a 0x245449a8f0b0302))) (q (q (w 0x18c625a85650d4a 0x18c4423818709dd 0x6042b286a5122a 0x6544bc44b5896a) (w 0x13be7ab86a5123a 0x35aa2b2c00d1afd 0x95c6cd463181f6 0x8960e582248f37)) (q (w 0x3fe23dec0071a55 0x3ab468a47ff835a 0x24361f68ba4912f 0x5ea4b0c00d1f15) (w 0x73403749698366 0x26de81381d080df 0x3f824decead184d 0x7f472449c587de))))) (q (q (q (q (w 0x8c62d9823083fb 0x8b250dc00d19a9 0x2c31e422d83aa 0x28866bd83808c7b) (w 0x2432106c6890419 0xfac4e2490d87e2 0x28a60088e24938b 0xe02453c105114d)) (q (w 0x39d225acf0b096a 0x151c73a4a5f8a82 0x2a4e36389789513 0x2a6e1b483650011) (w 0xe0255dcc6b11c1 0x1cb43358b098556 0xbdc35e4b679e16 0x8436081d902aa))) (q (q (w 0x1bfc61a80b1009e 0xe1c1dc8b3d0e7e 0xdd448e83430702 0x1b3c454894301d6) (w 0x13fc6c98507179e 0xd0c58a4b8d81d6 0x2f3c58ac6cf123a 0x1d2458a4b9189fe)) (q (w 0x2d9c2618b8d0efe 0x1cb432a8f0b1356 0x2c5625a80891576 0x1db4348801f05f5) (w 0x232a17dc04f1d8e 0x64040905504b6 0x1efc17f4ba59e16 0x15b45d286df0dc2)))) (q (q (q (w 0x2af41c2884f0292 0x118c17d8343123a 0x2c544bc858d0b22 0x1f0c61a804f1722) (w 0x1d2438387390f06 0x136c5c6877f1506 0x19544d58b670986 0x3c2c1ba84b50e5a)) (q (w 0x22a44a180891576 0x111c4d842fb9316 0xcec0ec903a85ff 0x24723dfc91d0776) (w 0x1b243df4b158d92 0x250c07583750caa 0xe041c38c35009e 0xbec25a87390f7f))) (q (q (w 0x22455d872d0d4a 0x96c8144b8d9e16 0x1b1470e88cb1723 0xe0413b89451156) (w 0x725e6c29d070a 0x174c36282991c3a 0x19f465586a10f82 0x24741dd829d179a)) (q (w 0x1dfc6c985190d92 0x1a9417d8339171a 0x1cb426d84c3096a 0x22455d8381070e) (w 0xee458a45d39e16 0x12d435282fb0ba6 0x174e7858381070e 0x2c45c6c04f0d81))))))) (q (q (q (q (q (q (w 0x28625f8c0eb167a 0x176c4cb8e2f0b8e 0x7fc14683fb15b6 0x1efc19385070e8a) (w 0x1efe0758a751506 0x1efc39f8bcd0775 0x1b040a981d9014a 0x250c1ba8655009e)) (q (w 0x55428d83871152 0x407c350867d0d7a 0xe141c08277131a 0x3d54364891d0676) (w 0x4620a9c51909fe 0x5140a384b7016a 0x232c40081bf0082 0xeec7769053053a))) (q (q (w 0x54c5f840b5870e 0x2d439f86ff186a 0x38ac45586bd02aa 0x1a8448e86c50cfa) (w 0x12d47aa901f0d92 0x250c27f816f06ea 0x1cb417d88a9131a 0xe0413b83870a32)) (q (w 0x3c2c0448abb070a 0x415205ac2fb1526 0x54e78589311be6 0x740438d2112b1) (w 0x26340a9825b00b2 0x19f67858385128a 0x19ec34a8045048d 0x2ee476e8e191cd2)))) (q (q (q (w 0x3f4c3368ba90cd6 0x19f4003800d09b6 0x9dc39682fb128a 0x19f678583850702) (w 0x1a541fc8b4f0bb5 0x3b7470c8e690cf6 0x19b45d4866b1772 0x1c00684db1fa6)) (q (w 0xe141c082770e5a 0x14bc1da47bf9e16 0x7ba297c8ab1fea 0x1d4465825b1be6) (w 0x19f440087bf0a5e 0x9dc17d8945131a 0x14be78583850702 0x147c0458b791bfd))) (q (q (w 0x364c02781491cee 0x1bfc5418a57186a 0x1d1c5d286c712f2 0xeec145808d0e7e) (w 0x213c71582cf05a2 0xe94362891d0986 0x1cb40f9839f1752 0x262c45489431e16)) (q (w 0x22e14e8277070e 0x415440084170e19 0x3c2c12d82bb0faa 0x13b450486ee859f) (w 0x21c2b1856712b2 0x24c403a80591002 0xe144a2898d003a 0xb3c455467d9e16))))) (q (q (q (q (w 0x1f52045c2770116 0x39a41fc82cf8812 0x2ee422e90090af6 0x136c2b08f0d1752) (w 0x19f412d86c90116 0x263425a872d0a5e 0xe0413b82fb128a 0x3c2c0448abb070a)) (q (w 0x1d2438385d28117 0x364c70a80b48a5f 0x415400c852f0efe 0x136c455867d04b6) (w 0x1f043368cab0986 0x1cb417d899f0116 0x2aec1c2838104ee 0x2542045cf0b0112))) (q (q (w 0x25fc78580871442 0xa2c04586a5126a 0x76437f8c34816b 0xd0c5e08b3d0e7e) (w 0x32ac1d2899d108e 0xdd4396865505ee 0xe1c352893301d6 0x141c2e3864285f7)) (q (w 0x29d45418adb064e 0xeec24f873f0e8a 0xa7436388bb1c56 0x267482a8deb0d8a) (w 0xd0c05280b10166 0x226c1ba8bf10d82 0xbec4e8825b1266 0x3ac1c3807100e6)))) (q (q (q (w 0xe141c08277096a 0x22455d80b5003a 0x22c352897f1e16 0x26743628e2a8a5f) (w 0xee41dd83430562 0x14bc61a86ff0e7e 0x263c17d86bd02aa 0x245403980710f82)) (q (w 0x2aec7858381070e 0x22c35284b50112 0xfe43bb842680e3 0x84435e85db0812) (w 0x348422581f31c2a 0x8745df8ae480e7 0x136c267905507f2 0x1cc75083190cd6))) (q (q (w 0x2544690844b00e2 0x24d44bf872d00ee 0xe1412d838104ee 0x1a9405a801d1e16) (w 0xcfc10540718116 0x1b7c59e83270e2a 0x30d4027814903b2 0xeec39f86ff14ea)) (q (w 0x41540a98019053a 0xe94335884709b6 0x12d432a82f70632 0x24cc44d80eb06ea) (w 0xe1412d8381070e 0x7478580891576 0x22c3528915016a 0x2742039c72d0b82)))))) (q (q (q (q (q (w 0x9dc4bf80731fae 0x7478583850702 0x1a9403887f9016a 0xaec6f540738116) (w 0x1cb433684db20aa 0x54e785838504b6 0x267461a8343137d 0xbec65588470296)) (q (w 0x640a98ea1074a 0x1f0433684db20aa 0x245403887f900e6 0x22c35284b50e5a) (w 0xe1412d838104ee 0x7478580891576 0xd646f54071816a 0x1f0433684db20aa))) (q (q (w 0x25fc4e8825b0e5a 0x9dc1cf808b0d4a 0x7478583850702 0xd6422f8071016a) (w 0x9dc038839f13a2 0x2d400e8381070a 0x3c2c04586a512fe 0x19ac3648b0880e3)) (q (w 0x1ce785872d09aa 0x25c2045c0710046 0x2df44ce88b90f8a 0x354428c89d9199a) (w 0x2ee42b0856909f2 0x2a7455d84b50116 0x19bc69687c107be 0x1c401184d50cd6)))) (q (q (q (w 0x25e2045c72d0112 0x2df44d588b90f8a 0x354428c89d9199a 0x2ee42b0856909f2) (w 0xf7c54e8abb096a 0x19ac3378d2d0f82 0x224038802309aa 0x1cc04586a50e5a)) (q (w 0x24c2038c0710046 0xe143968ddf1d3a 0x1ce78580711e52 0x24741a084210771) (w 0x28b2045c82701c6 0x133c82a85550822 0x19a433587c109b6 0x96c34b869b0d8e))) (q (q (w 0xe0413b80891ec2 0x3c2c0388f29070a 0x415205ac72d00e6 0x3c2c12d81539de2) (w 0x3ca409680b48417 0x187c4a840b580e2 0x38ac23d8353167e 0x10743628ed30bbe)) (q (w 0x2c4c5cd83ed0d42 0x6ac51081b50ad2 0x5ec2b181b70366 0x74498800500b2) (w 0x1cc5a484b50416 0x1cb454e901f016a 0x3ca41c2838104ee 0x3ca443c8f0b00e2))))) (q (q (q (q (w 0xb3c4e840b580e2 0x117427c87c107f2 0x19b43358bb91752 0x1cb454e8b490ac2) (w 0x22405a8f6104b6 0xe14039838104ee 0x4b678580711e52 0x2eda167cf550115)) (q (w 0x22fc53d8bf70b8e 0x207c48a87f9131e 0x305217bc2cf0d4a 0x245442388bf0682) (w 0x3b3416786a5103e 0x1b243638009074a 0x9dc1c387c10faa 0x3ca4785817f005a))) (q (q (w 0x38ac1a982f6859f 0x12dc362829d0576 0x5fc01680d70d92 0x17741c38ecd1e52) (w 0x27440bf88c3005a 0x136c82a82cf1956 0x3d8409684c304b6 0x2aec0398023016a)) (q (w 0xe0413b84b50112 0x3c2c0388f29070a 0x1af217bc72d153a 0x32ac17b81bd18a6) (w 0x136c82a817b059e 0x3d8412d812d0986 0x12d43968a9d016a 0xe141c082771576)))) (q (q (q (w 0x8c78580711e52 0x26aa05ac08900e6 0x22e413808b0a4e 0x38c1dc87050c45) (w 0x1a9440f8915133a 0x2d9a045c8b90116 0x82c045412d816a 0x2aec25a89311dde)) (q (w 0x3ca41c08387070a 0x1cc0118f0b00e2 0x136c26180b50112 0x5ea167c72d025a) (w 0x96c7b082f7836e 0xe0413b8089059e 0x3c2c0388f29070a 0x35c61f42cf80e6))) (q (q (w 0x12d4498805902fe 0x3c2c0388f29070a 0x8c05a8f950a42 0xb3e1678ecd00e6) (w 0x22c1cf83592039 0xb3c12d820b20aa 0x2d409684c309b6 0xe1c13b80730046)) (q (w 0x1c47948381070a 0x2243968f0b1576 0x2f6c45a4071896a 0x22635688ec80e7) (w 0x14843e2408b9266 0x37cc11f8a26816b 0x215a096c417145a 0x296434e420b966e)))))))) (q (q (q (q (q (q (q (w 0x13c00f81d8859f 0x30d4763876d0726 0x1d2438387390772 0xbee1468ec6803f) (w 0x225a1acc3470f89 0x353c20980051cda 0xfa456644219aa6 0x218c439886f10d6)) (q (w 0x26ec55085c888bf 0x14be2918be0896b 0x2062260c4c111e9 0x21ca2e9cf491ee6) (w 0x240a30fc8651336 0x19b2311c80d06a2 0x76233ec4d905da 0x3fa448d46ef85f2))) (q (q (w 0x82e10588728e0b 0x21ca386cca71199 0x36723dfc86b0e76 0x3cc74448978572) (w 0x22fe4ec8fc49173 0x2da43a386b7205d 0xa82465c2b10776 0x254c40a89571e9a)) (q (w 0xd1c2d242a1929e 0x20cc1cd89048b4b 0xaf415b499b958a 0x79617681e4856f) (w 0x1eb24dfc3ff0a01 0x29ac5954a19835a 0x28865d68455094e 0x9ee30a827b0c35)))) (q (q (q (w 0x5fc0168b3106e5 0x34ec6e587b5110a 0x141a3dac9111212 0x254a513c32714fa) (w 0x1aac4724a2d9e96 0x38c6f74a59919a 0x2b1668688e89527 0x1f3616d8aa10f99)) (q (w 0x2c262c68fcd0b15 0x140c46f80e31039 0x6743f94b2b937e 0x6760cf883f121e) (w 0x40820cfc4f70ccd 0x17ba27bc0d7028a 0x163c0a18685035a 0xccc27b818102b2))) (q (q (w 0x130c332850701ae 0x1a9c4a041598ad2 0x163434281bf104e 0x8c0c0858f1762) (w 0x2ec40d388ce89ef 0x2dc7e447f38bfa 0x1fce3f98b9d028e 0x51407d8f9b1edd)) (q (w 0x148c584890a966f 0x2cdc5ce8bb1034e 0x19ac27b87f31d9e 0x1e7c3c1877d02b2) (w 0x67c2d185c9096a 0x1b2436388bb0b06 0xfb41f386c50ad2 0x110c21f85df07de))))) (q (q (q (q (w 0x10f45d68aa105b6 0x3b0c01184371e16 0x23da0acc5fb1e62 0x5620cfc98b0d4e) (w 0x69c55541598d2a 0x242a21bcb9d0982 0x26b221fc917092a 0x275c55080230a86)) (q (w 0x12d67858f3107f6 0x6040ca817b0e9d 0xeec35c86408983 0x2e1c2d185cf051a) (w 0x26ec56d89b1088e 0x1e0c3c487491562 0x12542608dff0f1e 0x15a448288ff11d6))) (q (q (w 0x111c42944f79e16 0x37fc3c18ab11362 0x1a9c4d2891d0982 0x1fce785856909ee) (w 0x10dc2fe8a911761 0x347c05b8fa1173a 0x116c2ae835d0cda 0x16a464584110046)) (q (w 0x1fcc16d89d71aa2 0x1a8436486c70f4e 0x3c2c36285691e62 0xfc41f783ed07ce) (w 0x2de7598159096a 0x8c5498495190d 0x15342a18b9d0f4e 0x1b142b480b70aa2)))) (q (q (q (w 0x2de7598159096a 0x35c06f817f0e9d 0x8c3c18a830a0a 0x15442a18b09173a) (w 0x173a06fc1a50a32 0x2e1c2d186610fb2 0x2ac44dd89b1088e 0x1254260858f0f06)) (q (w 0x13dc35389a5123a 0x3c2c36285691e62 0x116c52a44c1834a 0x16a46458ccb0c4e) (w 0x37c35084c105b6 0x1b142b48f310f4e 0x12d41f683e71e16 0x2dc5628eb302b2))) (q (q (w 0x2de78586c71c86 0xf7c2dc87771625 0x315a06fc455170e 0x9ba06fc0df08e2) (w 0x1b1406f41599366 0x299a06fc0b71e16 0x1b6a260c91d1c3a 0x55c05386d305fa)) (q (w 0x5340b9807d0106 0x22a44a1819f0e9e 0xd72053c6a7109e 0x35da0abc8790f9e) (w 0x2e741a08ac518fe 0xee4053815782ae 0x1d2438386fd1c22 0xabc156878f1002)))))) (q (q (q (q (q (w 0x746ff829d0562 0x13040d0899b14ce 0x1ddc42786c9123a 0x3cc43538945131a) (w 0x125405b8f0b0ad2 0x3acc3d386c5190e 0x38440ab40a781be 0x232c14e801d0fce)) (q (w 0x1b2447583bb085a 0x23bc6438f0b1e62 0x1d244198495120a 0x55e6438dff0f1e) (w 0x2f0417ec6c911d5 0x1d24419890502ae 0x55e6438dff0f1e 0x55e0ab899b05f9))) (q (q (w 0x52e0a581492079 0x1b6c0a5904514c5 0x2f2a0a5c33b03d2 0x8c4a08ebb1542) (w 0x2abc1ae81c51416 0x38440a58ac51baa 0xa7415782ad003a 0x266c1dd80870772)) (q (w 0x55c3a786c911d6 0x3cc46ff878f0e92 0x321c24a819f1e16 0x21fc4778eb30f4e) (w 0xbf20a5c83311da 0x1ddc419814b0342 0x37c05388ef11f2 0x2dc36285690f4e)))) (q (q (q (w 0x251435388ee814f 0x163c683895881bf 0xee43a38a571bfe 0x1b2448e81a11336) (w 0x1b146438f0b0ad2 0xce43d38777109e 0x263406f8b83014e 0x55e1b58b9c8297)) (q (w 0x1ee20a5c6a70295 0x194195816304fa 0x200445581c58086 0x6a41b683670e9e) (w 0x1b2448e8437032a 0x2e72156c7a70302 0x1b7c56280d906c6 0x298c03e808301ca))) (q (q (w 0x3645ed874e81b3 0xabc0f486db1002 0xde41c4838b0562 0x250c0cf83b9077a) (w 0x125419c86a71152 0x2c546ff878f0e92 0x1e9c3538c87055a 0xfb436285690b06)) (q (w 0x3acc0a580b707de 0x3c2c0a58e430d8e 0xef47cf817a816f 0x23ac6ff878f0e92) (w 0x15a43bb9049161e 0x37c3628c871e16 0xce43d380b711f2 0x2f0447540d9814e))))) (q (q (q (q (w 0x3963c786c90e92 0x15a43af848d0b1e 0x1e9c05b89051e16 0x37fa0a5c0a70672) (w 0x20cc0a58eb301ca 0x1b14643856901b2 0xce43d380b7120a 0x55c47540d9814e)) (q (w 0x55e0d0819b0297 0xd9c3f381c51e59 0x23ac21b81a906da 0x55c41987770d92) (w 0x23e406f80d90302 0x36605387a7016e 0x52e0ca818f0295 0x20c05286c114c5))) (q (q (w 0x220406b849500fa 0x33245b88c1b1d66 0x3cc42a184d5181e 0x1b146438f0b0ad2) (w 0x1d3c0a588ed10fe 0x5543d380a701b2 0x23e406f87770afa 0x13c117407d816e)) (q (w 0x1d2438386f71776 0x3aec4a08bb10f1e 0x67c5ce807d0046 0x52c19c88ed10fe) (w 0x1b2447587a70e9e 0x2dc2b480a701b2 0xabc05886dc82af 0xee41de8323072a)))) (q (q (q (w 0x23c2058c7490e72 0x7166ff858f1a0e 0x1e3c38380b102e5 0x1f401180eb038a) (w 0x67c7858f310caa 0x52c19c890510fe 0x1b2447587a70e9e 0x15a43628c8701b2)) (q (w 0x9a41b18ac5016e 0x55c1b3836d1e5a 0x3940e2407d814e 0x1d3c0a5807d1066) (w 0x1e9c053833901b2 0x1b146438f0b0ad2 0x1f636380b7120a 0x3cb2053c49511fd))) (q (q (w 0x2c60fd81f503f2 0x114405bc07d0ac5 0x3c2c05880df19ba 0x30442af89be81b3) (w 0x3947ac82da81cb 0x40c43c18ab11506 0x3c2c03e8f311d66 0x321c34d84ff0a32)) (q (w 0x1b243d384370d8a 0x15520a5c0d90d8e 0x1b1c0a58cc717b2 0x36627f80d91e16) (w 0x8c50084511999 0x3c2c03e8f3101b2 0x14ba06cc0b101be 0x12540a5cb9d086e))))))) (q (q (q (q (q (q (w 0x292464387a706c6 0x1a8436286c90d8e 0x1f406c8c850046 0x115475984471e62) (w 0x26c43d340d99e16 0x111c36286c7190e 0x55e78584551d66 0x115475984470295)) (q (w 0x12d20a5c7a71e16 0x32140118aa10bf6 0x52a0e2cf3100fa 0x1b1c64387a7092a) (w 0x7a603e85608297 0x8c36286c90295 0x714759807d190a 0x3cc40f484cf07f2))) (q (q (w 0x1154058845101be 0x177c06c414b9e16 0xb6c0ff86630b9a 0xd8c63b83350666) (w 0x5fc3a780eb158a 0x29fc5b2850701ae 0x1b140ab835d0ed2 0x116c03e8c850046)) (q (w 0xfe40e284db0986 0x37c79881e9099e 0x3c2c22a80b108a2 0x1dc6fe407d8296) (w 0x52e353884e81b3 0x1f405b41579066 0x11841e98c2080fb 0x2a444df40b78902)))) (q (q (q (w 0x124c2b541c5a062 0x21ca0f4c58d0b22 0x8a156c80506a2 0xbf628c85211cea) (w 0xcae15a82bb1b69 0x3ca21b6c9b30141 0x1b2c4374389966a 0xdfc1718e948717)) (q (w 0xa2c43a8f29143e 0x3ca21cac32b06ea 0xcac1ca830b19c6 0x32c0b1432b8712) (w 0xe5601c87b88713 0xbac26c8c091545 0xffc075879c886f 0x514189813e88c3))) (q (q (w 0xb2402280a08627 0x12d61698070808b 0x130641c81871211 0x13de46781910fc9) (w 0x14be1fd88b71f45 0x153643781871091 0x154631c81870415 0x155643985271009)) (q (w 0xd4441881a51069 0x1944485455f868e 0x194633883bc8bf7 0x163c4f1851f16f1) (w 0x19c60038ddc8cc3 0x1c22afc55f1005 0x38da369c72d05c6 0x14b4764460b8c16))))) (q (q (q (q (w 0xfae26583eb1872 0x200c40c81a1101d 0x1bf65178ce28dbb 0x11dc319860f00a5) (w 0xe7c7284053970e 0x1ee61cf8c908c1f 0x2c6227bc4f710ad 0xfe23ecc5d70d36)) (q (w 0x1b52378c6f11c1e 0x1ddc2b046d5805e 0xe478f44d189a2 0x34c18b81688fe7) (w 0x2c7a429c00d00ba 0xfc6b748bb834a 0x22ec4a0c47d08aa 0x292623e803e943f))) (q (q (w 0x22ec50f803f0e59 0x250439648bb88fa 0x30a24a0c47d007e 0x1c4a04a1f8672) (w 0x295629085009283 0x6940c087ad1455 0x20940c688728f5b 0x232e24f88ca94cf)) (q (w 0x1f2549c94100f9 0x16ba551c47d007e 0x1dac20b8aa31662 0x2a4e6748a928ed7) (w 0x2a4c2dc83f51919 0x39cc4a04aa38d8a 0x263435388f90e5a 0x1dac55187c10b7e)))) (q (q (q (w 0xd5467b476b9526 0xa2423b816891f3 0xfc785406b80d6 0xee2144c47d0e5a) (w 0x1e3c3a48b31143e 0x15a42bd858f1336 0x1e9c79884cf13f2 0x1f8c18089411176)) (q (w 0x123425887ad1f56 0x1c1a28455090e 0x72180c2890016 0xba478543459686) (w 0x2dfa23bc72d00e2 0x2ebc36844b1821a 0x250408684151a8a 0x1eb63b5800b034a))) (q (q (w 0x6943b5863d0da1 0x1b4231ec4770602 0x3cc431e84cf13da 0xc043b581a50f5a) (w 0x11547d5430188ee 0xc0623b83010c7b 0x132430c848300a5 0x159c65682610a1e)) (q (w 0x11547d580111596 0x186c7bb81e280a7 0x159c05e81de8993 0xc0402984c91692) (w 0x14e524872d08aa 0x1dae22a8fab1451 0xf223b0c7610b59 0x33ec5f58579041a)))))) (q (q (q (q (q (w 0x1d8471e8ac70762 0x2fc7188013201e 0x159c2b18e3903be 0x95c7d581a51692) (w 0x1154029876b0992 0x14e524872d0602 0x197c19943c99e62 0x132603e84db0cd6)) (q (w 0xf24175807100a6 0x197c77081de8cbf 0x14c03e83010792 0x22043568d568793) (w 0x1324038465f83c6 0x14c1e4865f05d6 0xf260298f310602 0x13261e48a290511))) (q (q (w 0x7e42de86151e09 0x13240fd85b903ea 0xf261e4805308ae 0x3102264c0bd1695) (w 0xf2426480530602 0x210a029c2890ed6 0xa264888869030e 0x282180c1870f21)) (q (w 0x12bc005803900de 0xc0618088848793 0x197e0388ce302ad 0x282c73f8be7171d) (w 0x1b1c0c183390aa2 0x161c5c1455198c6 0x210c41c806f095e 0x168460e854880df)))) (q (q (q (w 0x210c257883900de 0x318c7da8faf0302 0x1be41d88290766 0x266c00e829d15fd) (w 0x161e1dc8b55077a 0x1d8642782e90db1 0x1eb60c0817b18c5 0x96c00e8c2f08d2)) (q (w 0x1af41c281f303ee 0x20d436386891086 0x1d841c0869f0d92 0xec462f86d883ef) (w 0x1e4446184a318fa 0x1d84199802b03ee 0x55c42786c90d3e 0xec6244883a83ef))) (q (q (w 0x6040d38a990db9 0xee401b8cc088d3 0x5fc63e80bd070e 0xd0441f8469157e) (w 0x20d40fb88311006 0x21e459186c90d8e 0x1b62251c14b1066 0x1a2642785691182)) (q (w 0x1a9400e8ce3108d 0x21241c083871dda 0x1b2441a884f0d8a 0x1d8451786d88ec3) (w 0x1a242c7878f0e92 0x1c427883f1072 0x128c36486c718c6 0x164a251c14b1066))))) (q (q (q (q (w 0x1e12344cce31a32 0x1d86351884b1496 0x20fc25184950d4a 0x213c36288490d8e) (w 0x213c26a86d88947 0x1254576883a9177 0x724a0c849091a 0xc6c3014a1f896e)) (q (w 0x180e27880d503e6 0x292610e8a0f1065 0x123424a8ae51075 0x1a945254a939092) (w 0x213c55fc48b1547 0x292480b4ac79076 0x2b2e3ee86a5108e 0xd0440187cf0eb5))) (q (q (w 0x213c363883f0ca2 0x7dc25187911062 0x20d436288490552 0x1f3c36e4aed8d92) (w 0x211a36ecc63034e 0x745248aff8d4a 0x2b1c56586dd15da 0x1b14363883f1526)) (q (w 0x1e443648835109e 0x30da524c14b0946 0x1e0c240858f0d4a 0x141c3bd8a8314ba) (w 0x20a428f851b01d6 0x210436e87cf038a 0x128c3c8884f106e 0xffc5fb88030986)))) (q (q (q (w 0x20d43628849092a 0x20fc0fb88310d92 0x71645d883d0d8e 0xe1c00e8593108d) (w 0x1f7446580790d4a 0x1b1c41f81c5033a 0x20cc3648835109e 0x71636288490296)) (q (w 0x714465cabf1075 0x7164278a49108a 0x125441d8a4b090d 0x2124363883f091a) (w 0x102c3014a498d8a 0x200c41d8143082e 0x745248bf715da 0x1b743528847141e))) (q (q (w 0x20c442786c7107e 0x20f40fb814b1066 0xa401683fb1176 0x128c3c881c5005e) (w 0x180e36286c9106a 0x35456883170701 0x2fdc401814309e2 0xb4014860305e6)) (q (w 0x20fc36281c507f6 0x20c436488350d8e 0x1e440a5883303ee 0x71645d883d0946) (w 0x20ea179c6dd0339 0x40c4423848d0ebe 0x2a0c3c186a50b22 0x1b1442483fb0a02))))))))) (q (q (q (q (q (q (q (q (w 0x20d43c882f3109e 0x130c36386c9107e 0x22ec0e28519107a 0x17b441d43178946) (w 0x1b1c41f8843092a 0x20a2301c6c51092 0x2a0c6c985030fc2 0xc5c30185910f06)) (q (w 0x20f40e2851909d6 0x7dc41884c31176 0x20d4251879105e6 0x71636386c9107e) (w 0xef419281ff20a1 0x200c41e834101c6 0x1b14424854b0a72 0x1e4417981f71062))) (q (q (w 0x1b2441f88350946 0x3f7c2c143178d8e 0x3963a580e5003a 0x35c4018b3b0039) (w 0x8c28b85471dce 0x168c169884501ca 0x211c333866b1d22 0x20ec35186a51096)) (q (w 0x2a0c4dd83170bda 0x1e0c3a487391562 0x146434b85910f1e 0x213c36288491086) (w 0x7dc0a588331062 0x20d4251879105e6 0x71436386c9107e 0x3044223856681cb)))) (q (q (q (w 0x1b1442486c7107e 0x275c34a8e90862f 0x212c4238317108a 0xc5e42786a30d4a) (w 0xffc59f86b71485 0x177c62e884520a2 0x22f43508e910b46 0x20d417983ef0cf6)) (q (w 0x212c36386c9107e 0x212435288470d46 0x1e4460d883d0d8a 0x180e42781c50946) (w 0x2ac43c180370b1d 0x20fc41a82f3062e 0x306c41e86c70d92 0x714251879101ca))) (q (q (w 0x1b62072c84f1196 0x50c30180d51752 0x200c014802d038a 0xbc82886510682) (w 0x21243c882f301ca 0x52c41984a30d8a 0x20c442786c7107e 0x52e364883503ee)) (q (w 0x106c3518dc71095 0x52c34d84350a8e 0x19441a0880308fa 0xbc82886a5108e) (w 0x21243c882f301ca 0x1b1c41f84a30d8a 0x20d40fb8831109e 0x2d2c41d40e58d92))))) (q (q (q (q (w 0x213c352884701ca 0x2a8c24340e5838a 0x52e24684951076 0x2124363883f01ca) (w 0x213a072c84f0d8a 0x335c20241c58d4a 0x1a8c0ab884b04c2 0x15a42b141f7909e)) (q (w 0x7de0fb8846862f 0x106e00e8f511065 0x7de42786a503ed 0x128e36486c70f59) (w 0x7160e2845b108d 0xaa47f7460381ca 0x180c0fb4695853a 0x339c20d40e581ca))) (q (q (w 0x213c36283bd16aa 0x39419c86c9106a 0x163c4da883a8837 0x180e3a38a571bfe) (w 0x1b1c41f84a30836 0x161a20dc6c51092 0x2124363883f0c06 0xce436488350d8a)) (q (w 0x1a340ce469781ca 0x67636486c70d2e 0x210c34bcfed15c1 0x974038469b81ca) (w 0x1b660728dc90612 0x210c36c819d0d2d 0x295c211419d81ca 0x2d5c50e883b0e8e)))) (q (q (q (w 0x39419c86c7107e 0x67400e86c9106a 0x318a211c6c51092 0x1b1c41f842308d2) (w 0x1942211c6c9106a 0xbcc5ab883b136a 0x1b1c41f84230f22 0xaa40728339109e)) (q (w 0x67400e86c9106a 0x67636288490836 0x1b1c41f86030771 0x39419c86c51092) (w 0x67436488351336 0xc5c36486c70f5a 0x674551884e833b 0x1b643468696833b))) (q (q (w 0x1dc3ee8087003a 0x20a40728843033a 0x4ac1918830833b 0x1af4169817f01ae) (w 0xce4364873f14ea 0x1a6c00e441b81ca 0x1b1420d8b550b0e 0x39419c86c9106a)) (q (w 0x128c0728afd033a 0x7140fb40e582ae 0x7160f98b76833b 0x17620fbcc1b0045) (w 0x106e10e82990c9e 0x108e26d8bab18cd 0x11a60c0817918c5 0x15aa251c0e50845)))))) (q (q (q (q (q (w 0x140451b8425045a 0xdc1c084c305a6 0x148442788371082 0x2a0c072884d107e) (w 0x1f0c1c387490e72 0x1a4453b89e10f96 0x264c4188639016a 0x128c3c8883505e6)) (q (w 0x20fc29086cd033a 0x3d9c072884d0d96 0xfec3aa422d909e 0x140472081ff0b8e) (w 0x29d454189c9146e 0x1b3441a873f0e86 0x2134365883f0a42 0x10a4118456b81ca))) (q (q (w 0x28dc2808e410b8e 0x1e1c39c8a831392 0x1afc2c6878f0f06 0x15ac1dc83bd0732) (w 0x55c4c988310c72 0x19a433382d30986 0x1484116866f0cee 0x18d4072884d1056)) (q (w 0x20d441f82f3109e 0x1b340ce84a30f22 0x2dec60d422d8d96 0x1e442b5c4d50853) (w 0x8c072819d0946 0x1194321422d845a 0x26ec3d886a71c06 0x1cbc3d585a70b96)))) (q (q (q (w 0x1ab413486db0e16 0xb7c00e8ae10552 0xccc0ff82190bc2 0x19e419a8833108a) (w 0x18e473f8c7701f6 0xce42af834b069e 0x394426882b1082 0x67425187910caa)) (q (w 0x1a4a1a5c22d1092 0x39442685e105fa 0x1d0c4e4822d1092 0x1e4441f82f30772) (w 0xd2c1d9819d0946 0x14845128022869f 0x2a4c2c885191ef6 0x1d1c52b834f108a))) (q (q (w 0x213441f82f30772 0x674251879101ca 0xd3e1a583b3045a 0x331420c88c30bb9) (w 0xac6b644658852 0x1a3c457863e8b0f 0x38dc82885df0456 0x213441b882b0bb2)) (q (w 0x1d0c4e4884901ca 0x20c2115c74515b6 0x8ac0ff821f1d8e 0x14944018dd31052) (w 0x1464232883d0a4e 0x213c11680e5109a 0x67425187910b0e 0x175a115c73f14ea))))) (q (q (q (q (w 0x394426802f169a 0x11945a685d888cb 0x21343a189c90456 0x674251879101ca) (w 0xaa410e882e8457 0x1e4411583b720a2 0x8b4424819d0946 0x37a21a7c34f0696)) (q (w 0x1a543ee809904f2 0xedc0c0829d0562 0x20c2232c19d0772 0x1d0c58081571326) (w 0x1e440ff802708ca 0x17841a5819d0946 0xd3c422822d1092 0x2a92292c0e5109a))) (q (q (w 0x38044178603853a 0x19dc35888310e12 0x55c39d88471326 0x272456d86a70d4a) (w 0x1d0c3a28a751376 0x128c3c886550e7e 0x21242f0884f033a 0x193e072884d045a)) (q (w 0x14943279051076d 0x8b4424834f108a 0xac464b434b8696 0x3944c9899a869f) (w 0xd2c0ce84a30f22 0x87610e87a28a4b 0x3802327ca0f15fd 0x1a9435c884700a2)))) (q (q (q (w 0x2124072884d0f66 0x7fc3274051909e 0x21142f080511602 0x20c4427899b043a) (w 0x1e44072884d0a4a 0x8b4424819d0946 0x1ae470040518696 0x20c41028b010f66)) (q (w 0x1e44427899b1326 0xaa41a5819d0946 0x21242f08051003a 0xd2e072884d045a) (w 0x149610f860b0669 0x182e2ec82431c6d 0xdbe305836f1b71 0x354568831b0cd1))) (q (q (w 0x20f44f488030286 0x175c1f78cc50bbe 0x9c01789fd1632 0x20c4426884303fe) (w 0x21142c3852506de 0x1e4411683b30696 0x356072819d0946 0x10ac0c08de90fb9)) (q (w 0x1f243a48adb143a 0x60450e41438f96 0x20fc401822b028a 0x1a4c72085190a4e) (w 0x8fc41d883d0286 0x105c20c85df03e2 0x17742ec8e370052 0x20c431c836f01aa))))))) (q (q (q (q (q (q (w 0xd2c42285870a4a 0x21341d98051003a 0x674251879101ca 0x3dba028c22d1092) (w 0x38dc0f98dad1862 0x20e4421802f0822 0x3940ce84a30f22 0x5fc3ad40d5845a)) (q (w 0x27f421e8ae51076 0x210c352884701aa 0x8744178587109e 0x6742518791045a) (w 0x128c3c88c0101ca 0x283c41740d5833a 0x17344238157040a 0x213c3bd89f50d4a))) (q (q (w 0x200c62d88288287 0x148428285fd01d6 0x3940d28831109a 0x8a115c6cf107e) (w 0x50c115834b8ad6 0x14441a81a51062 0x212406a88450bc2 0xfec072884d045a)) (q (w 0x128c3c8802d005e 0x3d244ef422b833a 0x250407e855f1006 0xdbe42480e5109a) (w 0xec624684950761 0x20ec1ff81430a09 0x1a9442385211662 0x39442685e1109e)))) (q (q (q (w 0x8c084836e8287 0x212401880d70286 0x1adc4e981e68287 0x21142f08c230d66) (w 0x39442685211092 0x20fc208c84f06df 0x8ac1d8834b0d9e 0x128c3c880e501aa)) (q (w 0x20fc1168849033a 0x14602888350d9e 0x35601284d50a2d 0x3cc2b284f50ab5) (w 0x1e4426c86710a22 0x674072847d01aa 0x1d82115c8cb0b0a 0x10e43c8841f08fa))) (q (q (w 0x8ac116c19d0052 0x8ae02887c10c0e 0x91622182450c09 0xd2e0cc82ed00e1) (w 0x8ac427441f8f22 0x8dc10682268457 0xa406a4443804e 0x128e2d48afe81ab)) (q (w 0x8ae028884f0456 0xd2e02885a90695 0xd2c3e086070459 0x1102116c84f00a2) (w 0x150429b85651a1e 0x136411685110a2e 0x20fc0ce80e50f22 0xb4206ac0d50456))))) (q (q (q (q (w 0x373c14c8a31047a 0xffc417883b0c9e 0x35542e58c3b040a 0x674418863920a2) (w 0x178442786cf106a 0x9c12285db108a 0x213436588490052 0x2e4c0ab422b81ca)) (q (w 0x1442d1822b045b 0x9401380d5107a 0x9142ed84108457 0x9c01486350762) (w 0x18e21d8c0e5107a 0x10460728339066a 0x8b601380250459 0x1a72220ca0f02ad))) (q (q (w 0x26ec52b87c31b1e 0x2cc441d874b0f3e 0x8b44188441105e 0x148401485c10f82) (w 0x213c072884d107a 0x1b3441a841105e6 0x8ac41f83b11092 0x9402885a301aa)) (q (w 0x128c4224027804e 0x9e028884f004e 0x674013834b0f21 0x1bdc60c81228457) (w 0x200c2938b850f96 0x35c2b280ef0cde 0x20f4019884d02fe 0x9c3c880e501aa)))) (q (q (q (w 0xffc7274033833a 0x212439d806f0f86 0x20f44268c630d96 0xef2037c83501ca) (w 0x8b63a4873905f6 0x212429086cb107d 0x20f4426873b0d22 0x90402542fb81ca)) (q (w 0x8b4418833101e2 0x19bc03782fb0f96 0x1442d180bb0aca 0x8ac42280d5107a) (w 0x20a40ce80270f22 0x1f2a1a5c8350066 0x20f403782fb045a 0x20ba037c829106a))) (q (q (w 0x1ce476382050cbe 0x316441d42fb9052 0x141c29083ff107e 0x134c17d877f1b26) (w 0x20e4421866b0986 0x9c3c880e5109a 0x20a407587c1033a 0x2114037866f107a)) (q (w 0x1be02885a301aa 0x20c403782ed02ad 0x8ac019834b1c66 0xce0ce80270f22) (w 0x20fc1b784950ec1 0x1b34367884f1092 0x8ac3e086070066 0x1e4406a883d00a2)))))) (q (q (q (q (q (w 0xe0a019c19d004e 0x7943c280c30c26 0x37043e081571182 0x1e4407280510066) (w 0x89a019c19d004e 0x1442e087c11af2 0x6740138791046e 0x674013841e80df)) (q (w 0x1bc42285a9044f 0xce0ab80510066 0x89c2d4814b06dd 0x213c06a883d00a2) (w 0x1b3c41f86cd1092 0x157c5058639106a 0x6740138791109a 0x9e01980e50672))) (q (q (w 0x12341b789ff0045 0x2a8c3b08791090e 0x20ec35288470b52 0xce31a8051033a) (w 0x15a473a85191845 0x21343c28a010f22 0x27ba037c19d01ca 0x50c102855f07f6)) (q (w 0x2dbc417851913b2 0x20e44218ee71cea 0x6944188027109a 0x211407285850da2) (w 0x35626a80510b52 0x114406a8ab70f21 0x6740ab806f0c26 0x39442688450bc2)))) (q (q (q (w 0x1442d4836f0046 0x2bfc31a8033092a 0x26b45b68b7c8067 0x20ec1ff802309aa) (w 0x20e442183fb1442 0x1be02885a9108a 0x15d43098c0306fd 0x23043c282ed03ca)) (q (w 0x1cec35a846481ab 0x18e20a1c0e5109a 0x1e440a183391cfe 0x26ec3a487c301aa) (w 0x21140378c3b0f42 0x55c35288470b52 0xcc41f86cf106a 0x168c0ce80e5109a))) (q (q (w 0x8a013c02700a2 0x14642908dd7159e 0x213a019c0e5109a 0x283428b4027804e) (w 0x154c0ab406f89b2 0x283c043882e81ab 0x55c352803f108e 0xac0838829109e)) (q (w 0x16a403840d581aa 0x3543c8820d05d6 0x20fc02880e5109a 0x67401388490d96) (w 0x1b34365846881ab 0x29da0a1c0271092 0x20fc42687c50d76 0x35431c884f0d96))))) (q (q (q (q (w 0x2124366883501ca 0x52e335866f004e 0x52c28c852103ed 0x394365883f109a) (w 0x364a0a5c0271092 0x135401141e58efe 0x1b2c41f884d0a42 0x7de013884901ca)) (q (w 0x1d1c52b86b30b19 0xe041c383b914ee 0x213c365883f109a 0x20d407280d50c72) (w 0x55c01388490d9a 0x1f120fbc14303ee 0xdc33787910066 0x21340fb866b0296))) (q (q (w 0x18e4365883f033a 0x1b3441a80e501aa 0x52e0a180271092 0x1e3c3a486b50771) (w 0x89e2c687c503ef 0x1440a58665006d 0x52c3328ed1044e 0x20fc028884d0286)) (q (w 0x35431c884f0d96 0x2124366883501ca 0x19241134037804e 0x347c19182f314ea) (w 0x20fc426883905a6 0x20c40ce884f0d96 0x20d407280d50c72 0x35c01388490d9a)))) (q (q (q (w 0x1d243234051806e 0x266a0a1c77f1506 0x1b3441a83870702 0x52e02880271092) (w 0x50c26a85031079 0x130c01b80d7109e 0x52c53b866f0cd6 0x39406a8639109a)) (q (w 0x9c42486cd106a 0x1d1c52b858d00a2 0x1b2c41f814b0772 0x20d407280d50c72) (w 0x14601388490d9a 0x69c3c880ef1005 0x20fc0ce8c6305e6 0x212436688350d96))) (q (q (w 0x1e4206ac037004e 0x375c019802301fa 0xdc06a80510a42 0x9c42486cb107e) (w 0x9e0ce80e5109a 0x9c42586a3109d 0x1af457e8140804f 0x33435e40338172)) (q (w 0x287201bc0330182 0x3d0c30b4051875a 0x3364db8e448183 0x3566a0850f1a45) (w 0x386c805825b05a9 0x1fe4158891481cb 0x357c7348d808297 0x14e426589bc833b)))))))) (q (q (q (q (w 0x3e744de422787de 0xac62dc8e6c8457 0x4a16ac1ad02ed 0x2672175c3a90756) (w 0xbee29982f38d92 0xe0a066c25d0199 0x16b412e8caf1e4a 0x6e47f3434b819a)) (q (w 0x261c3968e2502f6 0x14846cc436f927a 0x261c712872c875b 0x21c1d8c955127a) (w 0xdbe463836f10e2 0x26a2208ca291a11 0x1ad44d4441f988a 0x14cc20f87c50156))) (q (q (w 0x246441181a706a2 0x1b8c388441f86de 0x2c6c35c82730883 0xd24472805312aa) (w 0x287460b8eed069a 0x69c46389851146 0x1cb4303836f1232 0x1f41ba87491fee)) (q (w 0x26846ff84bc84e7 0x1e3c2c7848d0d8a 0x208c0d3872d04e6 0x107c4d3836f1232) (w 0x119620f900284e7 0x1102234c6bb1351 0x1c7c82086b704da 0xd2434f81ff08d2)))) (q (q (q (w 0x26144518339069a 0xdd43968607034e 0xdbc48c82a900fa 0xd360298955118e) (w 0x246415486511351 0xd3424a88c706de 0x25541b78919034e 0x1aba1a6cff700a6)) (q (w 0x1944233852b0a62 0x24ec24a8a4d2062 0x1cb430381a7130a 0x231c1b789190552) (w 0x11043d289548883 0x1d143a38adb14ae 0xd0423289a1182e 0x1f41ba834d11ca))) (w 0x269c13985690e5a 0x208c0d388c7083e 0x139c36f1232 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1425454),(15,589388002770738417019819339684221330645021),(17,1753174),(19,1277980),(25,35893435950044598006276804925927374995),(26,12215115830),(27,4381475899887696226134034614501523),(31,133603213631566),(34,524949448326766583789735116945),(38,927841582420713503),(40,279803768576604373966018437152),(41,1695927),(53,61964385023750113577926813),(54,66498447071048940081250442),(55,8966158069546546806931),(56,1917106),(57,914325293027795085),(62,2039994),(68,12483125315),(69,15704997955),(83,8855274878243026100282),(84,708186330525489717430808944659),(85,4464548965583463874585),(87,68623707732133345900019043124610875426),(88,1876154),(90,36574286124867380379582496),(91,6774587281134563385326454354542662),(96,1080993118353334442),(97,136355885326525),(100,123615100291544634567647238),(102,1080993118353318063),(106,40379986168199147558125788063388024966),(108,102264245706783),(111,1597626),(114,68915929897003809984569478),(116,59822521789457141373682874577469112358),(128,128655746875456),(136,128655343878160),(137,963870386419859607),(139,1026919683100868776),(143,11806479223652350337056),(149,1121499123834839191),(150,9150666051477992497287),(153,8117544776917985763467),(161,849264650346164774728439889952),(165,8633940996796946661425),(169,1053929734247956618),(171,12483526684),(172,1026942225639661762),(184,240186967199489090452979965979),(186,106113543618705),(193,864778000343957537),(194,864778000343892001),(203,7121222423158889545867),(204,128655343976476),(206,75264524642111064458494120),(207,1523813),(210,1581239),(215,129207851696299),(221,8412728729037172129949),(226,1080969475833340048),(228,972895731106570441),(231,1094477526137757862),(232,1062978719843836079),(236,282270278373146871828672757766),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,15938383244286520385567),(243,113643491678320666228826199),(244,8276094665860160089353458796740640),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(251,13023964330318157512736),(254,1026919682832433320),(257,1040455772629491847),(260,7261830577983853547571568783458310),(261,9150449851754554531870),(262,1035928528602734689),(265,118211393200263),(270,9150666051479267565703),(272,819750800968704134),(273,1035927981531660455),(274,869298093518168209),(275,9187573049875075080398),(276,1035927981531652230),(277,8486475169637500330190),(278,130869429999517199419834399),(279,239478555724302879372056982676053456799775627191435274),(280,277330306866150144393750085666),(281,4706091024657320857554778139656337),(290,136355549880457),(294,10994736881380184383498),(297,129204361732241),(300,1094503917570736158),(305,8707921672960638042284),(306,1053937981860438154),(307,1053944579131490442),(311,1026942225639669967),(313,1089966777536757857),(314,1053939631262097546),(317,1058470170803470504),(319,62871669612204502599942280),(323,1080993116742566029),(324,1031429878388588577),(326,401447),(328,1094492918763610251),(329,1085468127255675049),(330,596756014607177867081553363110),(336,41210936217151951820151936521968410656),(338,9150666051479267893455),(341,136355885236413),(342,9150296712868308394014),(344,8523418198480667705551),(347,8892357563211104788655),(357,8892357563211104788625),(359,11843354684208932642848),(362,87421711728785),(363,309519768837001462063827255318),(364,11289920815357093109778),(365,15436562534),(366,15705161806),(371,911196413097157739830150037551),(373,8412584596254762442899),(375,837769598330101906),(376,968389930576674995),(377,128655813443690),(378,1089973376620322962),(379,15100797081),(381,8633945479504779223065),(382,1094448934606872665),(383,12323339334091253866566),(384,58034195383254618657267743),(386,12550840490),(387,819754099772031030),(393,7969808679346279465096),(395,1654877),(404,1008911880251703329),(405,842269348190101534),(406,1053941280395296893),(414,123617129618052973334986786),(418,11409891374),(421,73148867582292473509437554),(423,34155991687204313848086545),(425,1080972771884539985),(428,299616551934913580619228512281),(429,16241279009),(430,8855495607955443761286),(438,564567459072427836701320290440),(439,133053860397170),(441,15705047104),(452,6936696433977102327948),(453,123705662242846),(456,7084252354570109820987),(458,53199119357155449502834823),(462,2515266397298923014271456770277404),(470,106390084357094681826557981),(472,16241279054),(474,1121523315976298665),(479,100060860170257),(481,118761685704851),(484,68917073685200126321238151),(485,1094484123408851079),(497,1271282688770091462077457424766480533688680471),(498,14794739153262386675778),(500,8486430102296889712670),(501,8966135551550423122054),(510,3579060206902842753046),(512,9150666051479267631279),(513,12027736546106405347334),(514,129208052834443),(520,8670996659617236730030),(525,1085494518957334663),(526,963883583378350214),(528,571997215260460432665081200814),(529,136355751149715),(531,16309256405),(532,9150679559528632696967),(533,13577312602188029632529),(534,96718677764131256539545629),(539,8966171580347039801491),(543,8855365002463449587776),(545,1035919732711039073),(548,132505044304017),(550,106115422871725),(558,128656954998922),(559,7261716728910819203424703360581662),(560,257522661221303457866307723295),(566,129207784546474),(567,111611974221965),(569,63173938086708093874684044),(571,1917111),(573,1080969473349263407),(575,15101190349),(577,72846193301955953345216706),(584,13577366650333038239821),(589,15200626076826045120544),(590,1085494518957334697),(592,11437787561850562945079),(594,12987052816778589241376),(595,8412728724089973891266),(598,15237276345301798739990),(600,968389382498607239),(601,8412728724089973784721),(602,1916979),(603,96768768532615),(606,1090000316399501390),(607,1080981022584717456),(608,878307490922766367),(610,19647258430245742634549270),(611,1522279351851835410),(612,129206509035667),(614,995413729444282515),(616,8412674674296368636051),(622,1089988771796639890),(624,103375628089502813068115986),(626,129205167079563),(631,1053965470992179231),(635,7084369466307731963937),(637,8154420235271450837128),(638,73752592536779443454320793),(646,12617969311017995788313),(654,9150548933144977547322),(662,133605831155925),(663,337600488154303128186839946537210911187008),(666,132502896590993),(669,118211795427475),(676,8412728726838417309849),(678,8855148809891133005857),(680,4929207423541159177188659803136033),(681,133603213631638),(682,9150296712869919252510),(683,1117015867454570648),(684,133603280773267),(707,127008760848519),(708,8855446083207043825808),(713,129205234262191),(715,1013428127752528022),(722,299615645461932311582196629529),(723,194621209395299),(725,1117015867454570701),(726,16242229475),(727,16242262243),(728,1117005966950203439),(731,14757953769650516557876),(737,1040450275608486038),(738,1080993118353195051),(744,16309362903),(745,8264852999535111446559),(746,73449143448125039587704966),(757,1058472918575931567),(758,1026940026280861894),(759,963870386419859479),(760,102816485187731),(761,73450914551752541345202310),(762,1117024664621293736),(765,7600923336368410181665),(766,12618009843414642122777),(767,1117024664621465800),(768,1117024664621465777),(769,1058448728514674737),(770,1117024664621220008),(772,1062978718233125037),(773,9150666051479267647654),(775,133603616317621),(776,106115422855307),(783,871584749322576784880501506073),(785,9150422813657874776121),(786,7627097172625338603273428251639856),(787,133605830877331),(788,968361341193633816),(789,1117015867252736089),(791,7896134288640320413774),(792,824242854582894622),(793,131957301805228),(795,65288746582760457151651976),(797,26296202859679909463449626),(798,15772459215),(802,6936696433976766767243),(808,309519165554777856006695551008),(811,4464630027627306311705),(812,93696068076206599713513494),(813,299615645461810701747874029590),(816,555399310875267255700511885950643375169565),(824,8966153565948462940307),(826,36574286196933771651383344),(830,1094498968694907027),(832,136355885498580),(833,136355885498548),(834,1080987069696835665),(835,136355885252788),(836,8670834508588027052188),(837,8965991421517195763846),(844,279794095989347741577211330592),(846,12987052816778924843040),(847,1121499123901980838),(852,133056612008000),(862,864793944873386140),(864,163425615864559321056148537350),(865,113258019545119),(873,15705006261),(874,8486466158039662125223),(875,14499438098204019736582),(877,14315123789751604543522),(879,14942159955973048975366),(880,15089733908562725388294),(881,15089887040847405711394),(882,3449143),(883,3023169),(884,3514655),(885,3547439),(886,1008893188419584033),(887,282270278373169389826809610246),(888,73450914551760238665105602),(889,3449113),(890,3514649),(891,3547417),(892,188030850195478),(893,11812519982),(894,73450914385104509644914822),(895,3383583),(898,9150593972440189042721),(899,3547423),(902,9150449853955188408377),(903,14499591248083033849922),(905,128655746375744),(907,3186987),(908,10551929459065653248025),(910,3350827),(911,19647258394225192691089440),(914,26599578134329822517215302),(915,71032730740514567887077510),(916,873791247113986186),(918,1982698),(920,2892087),(921,2548015),(924,3547447),(926,80273610948675),(928,1053955569616281631),(932,3547457),(933,108202661326189092844003375),(934,131957167767754),(935,12483543070),(936,1058459724906233920),(937,195614475623089176797392363538),(939,15052993570294320398402),(942,2908499),(943,15772287183),(945,711649014735487006),(947,851282596369686674),(949,15772278923),(950,11437373169657520209951),(951,3187027),(953,1035908187906162790),(955,1026942224498704541),(956,837749804301860971),(958,3514711),(960,8928944795037245456498),(962,16309108883),(965,3023201),(966,1080944184179867760),(968,702641815480746012),(969,1116972981198831736),(972,3732409073848838952774638649884808),(973,1085496717980688557),(974,31435871654542306642878486),(977,9150666051479267565734),(978,15772385487),(979,15033909344),(983,1053922586415644778),(986,113812339679296),(987,100616052662425),(988,1094480824873951402),(990,1035946125621125267),(991,931005871429635980159749652510),(992,15705358563),(994,36574286124867380446691360),(995,66498631664601462463430801),(998,569514684613642303519270297682),(999,87421443252359),(1000,122408203798455938494070850),(1001,222109000089699),(1002,1121523314097250473),(1003,15772426445),(1004,1080990919330308294),(1008,1302551),(1009,8892357580805304344770),(1015,7600923336367873310753),(1016,1089984367172116511),(1017,65288156192370657376477319),(1018,810742502202146832),(1023,8117283551094550700171),(1027,684627416971264024),(1035,1117005965338992671),(1046,6752183951195412414550),(1065,544757696257672148603311890571),(1066,15975173134796753993745),(1083,1094493471136735379),(1084,10671562899),(1086,819735405792378934),(1088,837749804301860922),(1090,864771402066083904),(1092,129205234262155),(1093,102266997989527),(1095,927821796849270862),(1096,26296534923593984359268377),(1097,963869287847886934),(1098,1008886590141939808),(1099,7600927850414539522192),(1100,1089973926376104075),(1102,11806208973589243494429),(1104,927841589400092719),(1106,1116998272919207993),(1107,8486470661088258408595),(1109,98967590600828),(1114,111611974123661),(1115,614091710584585833374241325254),(1116,64986551913254707258335368),(1118,1121529913046376658),(1119,4624921765511848427887129443590280),(1120,16309256339),(1121,116009685147786),(1122,14429708423),(1124,1035927981598785670),(1131,7600716163088030679087),(1145,8265105217604838694970),(1148,55315034689386229911437448),(1158,118210990121095),(1170,14497112150),(1176,1053945129088696458),(1197,927847086018789423),(1198,927825089276403736),(1199,130302598029450),(1200,128656686112915),(1202,132505043869767),(1203,113262181204015),(1204,10671562897),(1213,1035926881885814886),(1226,9150621011629736509529),(1229,102265050898493),(1238,133605160050886),(1239,100617059377297),(1240,12322934001327489499206),(1241,1026942225639678146),(1243,1058470169796796589),(1244,133603280773303),(1245,3383655),(1247,12618036865563303231567),(1248,73449143452635238231269527),(1249,932356735510749238),(1250,1035949424760234190),(1251,9150621011627119288416),(1252,3449209),(1253,9150593972441799458873),(1254,133051108532248),(1255,29319698112935438443741216),(1256,1026919682631098536),(1258,1058470170803527819),(1259,1094503917638443206),(1260,8412692696941886718105),(1261,3383599),(1262,29319698112917294823981078),(1265,12986944725439260139551),(1266,13872496542763753201752),(1267,13577312604388730871887),(1268,4464580488031405129753),(1269,127243907148985244444270679),(1270,1058469621786099919),(1271,36573843430029008950460454),(1272,36574286196931022469922886),(1273,1089966776999886879),(1274,3481959),(1275,122408351372412926619615298),(1276,129207381934287),(1277,1026942225639629000),(1278,74962256293719262832951494),(1279,118211393175687),(1280,133605428486346),(1281,1026938926433222791),(1282,11437274089914821189654),(1283,1040455772226789511),(1284,8412670175645416308881),(1285,1094475876802961555),(1287,129205167055014),(1288,1058448729051619463),(1289,11142297321521979711530),(1290,869295894763380881),(1291,13893156945),(1292,824246153520488583),(1293,1090000314990772363),(1294,11806425149669892284448),(1295,96767157788718),(1297,87971601784967),(1299,26297162157928486757777430),(1301,1008911880251637793),(1302,8855473096552094556231),(1303,8965991420966902775942),(1305,123705729663121),(1306,14429905055),(1307,11437526296992653131814),(1308,74961665921321318558793817),(1309,15369650290),(1310,136355885252793),(1311,118211527385238),(1312,1089970077414260850),(1314,1080977170870698031),(1315,36574175493949131160223792),(1318,111225344855148633803726895),(1319,133053793386560),(1320,118208238706841),(1321,129758144053387),(1322,12618117935304398225478),(1323,3514721),(1324,133053390700598),(1325,1445708812874547232),(1326,3481935),(1327,1094498418938814599),(1328,3514703),(1329,29319845686869884500394006),(1330,11806461196059701379097),(1331,9150296712871999447073),(1332,80273610948732),(1333,8412728729037776216258),(1334,1040449725382910154),(1335,12953313433),(1336,1695939),(1337,64080595611984007657504902),(1338,3383607),(1339,36574286084320138514333728),(1340,2629943),(1341,19647073926779507122053142),(1342,2810167),(1343,3449175),(1344,26599578080260235488083990),(1345,3383639),(1346,3088727),(1347,2547999),(1348,1121529912307687559),(1349,7600770207383070752815),(1350,1040432131183337622),(1351,8671005642625087791238),(1352,2892119),(1354,14315123807345938333762),(1355,12214255646),(1356,87971601784979),(1357,8412584594056007590023),(1358,16309330098),(1359,29319845722916825407553568),(1360,1035941176475836487),(1363,14430003350),(1364,1062978718233223343),(1365,12885426235),(1366,1094504467595583658),(1367,127005875372207),(1368,3383631),(1369,29319845686895725909688352),(1370,1094503917571162290),(1372,7121285486749087408273),(1373,15704965174),(1374,106115422896285),(1376,127005875364010),(1377,100617327722526),(1378,12483739702),(1380,1053928081825734717),(1382,13208413754460270542886),(1385,923325895078477964),(1386,16309215382),(1387,102816149790859),(1388,842274297670213779),(1389,3481969),(1390,69823436044572409723961478),(1391,129206173802669),(1392,810742502202245148),(1393,1080987070167130256),(1394,127007553347719),(1395,1116994424628682904),(1396,11806208971939372072977),(1397,6494024117452704669832),(1399,87421711753366),(1400,1116998273120780461),(1401,7933032294136094572679),(1402,103366643761203),(1403,767579650770084912868771586086),(1404,1544801199621603384),(1405,15772385485),(1406,12550873269),(1408,1042418959786412277015595376678),(1409,564568668108990981562980106393),(1410,13872496542762679066649),(1411,1400686012351053880),(1413,455612715245090992391564951686),(1414,9150639008432972570679),(1415,12953313437),(1416,114363102060679),(1417,123158994174108),(1419,1116976274834137143),(1421,279807093454708262015361998880),(1422,13893214406),(1423,12886425664),(1424,13872496542762075086873),(1425,14429708435),(1426,129207046365319),(1427,12282224787),(1428,13208332681418425950255),(1429,846820506821127387566534443087),(1430,114363102470279),(1431,74961665682618988334882871),(1432,15772278982),(1433,931005871429744064899861381174),(1434,129205167063215),(1436,14430060691),(1437,279794095952431733781381193750),(1438,19647258430258388293386262),(1440,12685009069),(1441,11745444009),(1442,310374242490502703344517289643383903584392),(1443,132505044328583),(1444,195),(1445,15772303567),(1448,8486213926217247629345),(1449,15100797075),(1450,96722920708922994317451296),(1451,279803768724178326555694850080),(1452,11208482951),(1453,972895730905194646),(1454,1013428127551529110),(1455,864770298594459695),(1456,16309215434),(1457,13577366650333239574576),(1458,3449191),(1460,34156139261156903793066016),(1461,8412728729038313152706),(1462,129207717478605),(1464,8412710711340798935190),(1465,8412710711340798976150),(1466,15101304991),(1470,8412728726839155589314),(1471,968389382498336903),(1472,927827294809350172),(1473,1026944424931295426),(1475,1080993118353596618),(1476,864740062561566745),(1477,1693488158186733624),(1478,19949415999091713996111878),(1480,58639802126322835507191954),(1481,1094477526070509718),(1482,133603213631658),(1483,106115422855338),(1484,15100797073),(1486,12483493912),(1487,819708462119526417),(1488,1099011914909311159),(1489,133605160050838),(1491,133605831188693),(1493,16309305557),(1494,129206576603334),(1496,12986944727638752886809),(1497,118211594494102),(1498,19647110851799450076315670),(1500,1720525),(1501,10551929440923711389721),(1502,1094498968359362743),(1503,127007620407462),(1505,1058470721096212658),(1506,36573843362462369485094944),(1507,7674741838960152158348),(1508,1544788004408262688),(1509,29319698144468883111936022),(1511,1008923972597653593),(1512,1040449725517127830),(1513,1013413832088191132),(1514,8966144543904526360744),(1515,87421443293329),(1516,129207180632271),(1517,10671595665),(1518,118208171548817),(1519,1589814654229102662),(1520,29319698112943136233275424),(1521,1116978477548707933),(1522,26599578080272879938953242),(1523,1094503914618151051),(1524,927843788423381039),(1526,12987052816778052313120),(1527,118211593429015),(1529,109413152407687),(1530,1040449725516931207),(1533,55616491349509745386070151),(1534,927843781712404511),(1535,73450914556265487358607560),(1537,136355885252797),(1538,1089995918286594247),(1539,131957100331120),(1541,557137701925110516157045162118),(1542,8560329705974331457736),(1543,1094493471136932041),(1545,136355549470817),(1546,4612122915974116999197),(1547,96718234826095207838384153),(1548,1302561),(1551,1040450275608510671),(1553,309521583996816496009782427728),(1554,11843201539279130247199),(1557,7674768860558251925640),(1558,240186664156269352916145717279),(1561,132502896558225),(1562,10551929453568162258970),(1564,133605831123122),(1565,13208413754460270772294),(1566,129205569806509),(1567,7452921503326864146454),(1569,116010826260627),(1570,37783396393906147640672288),(1571,1121523315976364201),(1572,2398324453952576544793),(1573,8412557572458780418214),(1575,128653062021144),(1576,12953313425),(1577,15100797085),(1578,8265010643666361106462),(1579,129206576603341),(1583,1121529911972389045),(1584,29319845722928921377816598),(1585,1008911880251736097),(1586,129207381934285),(1587,1117026313418997970),(1588,8928926761944420720733),(1590,12214755382),(1591,1932165742687092768),(1592,123617277192009961460531234),(1593,8670987639222433071242),(1594,1022417731398590602),(1596,118208238706823),(1597,299615645461891771489036132384),(1599,1094475876803010707),(1600,1013428126947156118),(1601,1540352024746057750),(1602,16309256407),(1603,16107651184),(1604,12618009843415447429145),(1606,1080993118353481932),(1609,7121294492848293650486),(1610,4929207435329698817189611755372738),(1611,34155991687204313848217632),(1612,827042477460455760500823244872),(1613,11806353092076122865689),(1614,8966203116541158547657),(1615,824258249557745814),(1616,74962366992199753001500882),(1617,1094504467595583690),(1618,972895730301067417),(1620,103375628089503363965288518),(1621,1121529913046163637),(1622,15772385419),(1624,7674750846159474008204),(1625,8560329705972183711912),(1626,132506923581645),(1627,8412584596254762442891),(1628,100957481266335730660638790),(1629,869296444452053046),(1630,127008761258150),(1631,8154397742012795330696),(1633,8523422699330978988177),(1634,1040450275608019079),(1636,133606435119243),(1638,9187505488733838868674),(1639,1121530463204868153),(1640,131957167767759),(1641,129207784317098),(1643,1094503917571096746),(1644,1089973926376063122),(1645,972895730502393991),(1646,9187505488733100589209),(1648,1950157048700657686),(1649,129205167079599),(1650,299615645461932312131952443417),(1653,3579060207452397232153),(1654,125357883195549),(1656,102816284008587),(1657,75263602025646816876478609),(1658,1040445877025063113),(1659,55617266144289887205113992),(1663,125358352974024),(1664,11745443879),(1666,65288783476248604570755222),(1669,711654512695975969),(1672,1085481323207401670),(1673,7674566196924947456136),(1675,571996609764109550677930729494),(1678,14765351051),(1679,873796744135131270),(1680,125358218756290),(1682,1121496924475826326),(1683,118208238706835),(1684,8486470663288824971398),(1686,133605831139506),(1687,133605831139509),(1688,3367548648892260790728930442054176270729756678),(1689,8966135551548611543186),(1690,837768498281513018),(1691,96722736381154319414001696),(1694,55616823422429918951276689),(1695,873794544776331398),(1696,8523413684433464967302),(1697,11806208973588706598929),(1699,67707557569739948162424879),(1700,8929093429220057890962),(1701,131957301944492),(1703,1040455773166624934),(1704,73450766964290252902662348),(1706,888878731603387024313852297264),(1708,11031603344631304355874),(1709,279794095952418218034696757270),(1710,702640713217089569),(1711,1026919682631073959),(1713,1008919575893114927),(1714,130305685299339),(1715,1080993118353318058),(1719,133055269912722),(1720,963870386017198219),(1721,56221802931155386057760826),(1722,111225787599529899735916561),(1724,1094503914618151059),(1726,8486511180284925698087),(1729,9150449837458353037343),(1731,1080977169931173935),(1732,86871082917935),(1733,113260302041135),(1734,54408192786748712834834463),(1736,1008919576832639023),(1737,12617969311018801094687),(1738,716156463526002742),(1739,8929151952371149709393),(1740,12987070831177165439005),(1741,1085496717980573866),(1742,113261375897744),(1743,8855365002462174257199),(1744,1121530461661241528),(1745,927847086958313519),(1746,8929021365024385925136),(1747,108202698242195238399959087),(1748,8412584591307564245127),(1749,564559297937638673671957897362),(1750,1117026313418735794),(1751,8412526042313250930856),(1752,56523923687580202316316702),(1753,127004197232670),(1754,810742502202261534),(1755,864790096045736000),(1756,1117026313418776754),(1757,12550791341),(1758,111063292403859),(1759,8523413693231168536710),(1761,1094503917571063974),(1762,8486466149785069477952),(1763,1094503917638443174),(1766,65289410570967669760229511),(1767,837765749569536138),(1768,1080977166776803345),(1772,833266548525547670),(1773,927843787483856943),(1776,7932924197847889428614),(1777,532372856547274895651708911754),(1778,873796744672002182),(1779,8486321976872633163830),(1780,53199082463666751790989448),(1781,96768768680071),(1782,1058470170803527855),(1784,65289927304997658451706002),(1785,127005405601927),(1786,8670987630975894544518),(1787,932341339932147846),(1788,8375664084311025746090),(1789,1085496717980590253),(1790,12483428368),(1791,12987016787981905813536),(1793,111225640025577860217970735),(1794,65289410557456870878118033),(1795,65289410719586457463455889),(1796,123314123386405015691821122),(1797,1364638521352568854),(1798,131957099831408),(1800,129204428857483),(1801,1058472916629209118),(1802,15637799081),(1803,255044967790932805512935505942),(1806,1080969472007086127),(1807,7121262966551994310710),(1809,129207717453969),(1810,129207918780610),(1811,927820696397815889),(1812,6936682920978861400203),(1813,16108044400),(1814,31133086873891927057096778),(1815,1035941172315086919),(1818,70730646913613844503167147),(1819,9150666051479267508390),(1821,1117019159747502185),(1824,113643491624268673533354039),(1827,9150639029324163661929),(1829,1026926829993599151),(1830,1116991675178483832),(1833,255044967790932804960025493521),(1834,131954348261472),(1835,74962366987671961165291689),(1836,7121285486749087408281),(1838,9150679559526753444023),(1839,16643981371),(1840,8486322025807343886470),(1841,1026940026146660546),(1842,68917073748281861346967709),(1843,16644522104),(1844,124806650757288),(1845,113262180294687),(1846,8523422702080295076047),(1848,12282224775),(1849,134156727894231),(1850,133605160050823),(1851,123615100178952994481725446),(1852,7158160953350030549130),(1853,15772303499),(1855,1094477526137757831),(1856,68915671629080378624761991),(1858,79173159346223),(1859,113259362353199),(1861,1040432681274720431),(1862,761939),(1864,1099011915513651410),(1865,7121285486748886106257),(1867,65289853522512868277403784),(1869,873798944500736138),(1870,133605092581515),(1871,129206576603207),(1872,1053941280395296874),(1873,9150512907648506642489),(1874,13825065019),(1876,8486430115490425069607),(1877,702645114417717281),(1878,14497276099),(1879,15436873824),(1880,1089984369185931311),(1881,13825949774),(1882,1540347076876484630),(1883,1008905284121591904),(1884,128652525150224),(1885,7896044219949998620695),(1886,1008893188151312417),(1887,74960116241692341310070841),(1888,133605965357206),(1890,133605092892873),(1891,11437373169657520111647),(1893,8117436690524915531921),(1894,15705309280),(1896,945838393240854617),(1898,129205167055017),(1899,65289853400915678606860424),(1900,15704653840),(1901,1094498966815842487),(1903,702640712008982556),(1904,16644989123),(1905,9150512868060786516039),(1906,15033327712),(1909,65289927304997659861041304),(1910,11806425149670160719904),(1911,15101075615),(1912,10671562887),(1913,9187311809207024689182),(1915,65288783422209257534333078),(1916,1396214294466838550),(1917,8265069192108837552161),(1918,614076899472173896322188918918),(1919,14765629579),(1920,1026919682966642856),(1921,6862891410292029530143),(1923,747805852612901954708832616486),(1924,1035914782559559727),(1925,1917114),(1926,133605830910099),(1927,8633945525140551712796),(1928,14765711507),(1929,1035907085978165295),(1930,1053921484755820575),(1931,128656686399566),(1932,931005871798895159290219675704),(1933,136355146842232),(1934,13577312604388730609711),(1936,15704998013),(1937,12483125306),(1939,128655344189494),(1940,15704768542),(1941,106115422830749),(1942,102266662387880),(1943,1982523),(1944,1982650),(1946,86869740740625),(1947,86871083286607),(1948,1008893188419747873),(1949,1058457524204880006),(1950,8855301930079440609313),(1951,16241590296),(1952,711652310518341665),(1955,7158178974346951868550),(1956,711654513232846881),(1959,9150422813660022513722),(1961,927827291655610446),(1962,963853891463290969),(1965,927847080649941023),(1967,16107069552),(1969,8929251076100085792921),(1970,16643981427),(1972,98967590600819),(1973,127007485648977),(1974,129207784300683),(1975,1094506666618601651),(1976,12013789331),(1980,564558995374124356240726499467),(1982,4929207435027467398315301236441282),(1983,1035941174596911151),(1984,136351925076083),(1985,279803768576640410460558196758),(1986,9150593984536695742522),(1987,68008940267284168001929247),(1988,128657894359136),(1990,133053457760431),(1991,1058448729051619475),(1992,614090803558139176332473483398),(1993,58034269170230913495998497),(1994,16644915320),(1995,100615985537177),(1996,9150679541931815551110),(2001,8486466157489234174016),(2002,133603750527158),(2003,74962366929137810325889171),(2004,954879131560116373),(2006,534854175943384603354314457224),(2008,8634085111984552419361),(2009,8634085138376321482785),(2011,8634085138375918829601),(2012,7932973748439779303562),(2013,571996609764109550677863374870),(2014,878307482668359705),(2015,864770298594459679),(2017,12953026672),(2018,65289927079803932852248712),(2019,11806425149670160793647),(2020,4381461043096104420541146531512456),(2021,96723215973969593341706272),(2023,864776898683871263),(2024,8486322008206566809616),(2025,73450877491616362158702726),(2026,8633859946850014077069),(2028,15827815375333176762400),(2029,7121285482350571135129),(2030,7158178969948368552070),(2033,8855473083357954695207),(2034,121508719747229),(2037,8264961087019841667105),(2039,11812552750),(2040,1089966774986334239),(2041,11677589535),(2044,8117288054694178070667),(2045,123314123386405014953541657),(2046,7121222423158084165768),(2050,133056611459186),(2051,15680277460337350688838),(2053,1026923531458699403),(2054,1013423726417600647),(2056,1040455772025577647),(2057,7932964730244871307328),(2058,7084401003052076974236),(2060,1400667868462891030),(2061,1058448728245526559),(2063,9187505471138766872729),(2065,7084369463005371957271),(2066,127005338452137),(2069,34154552728566677006180377),(2070,1089987120515678387),(2072,12987016787981637378080),(2073,12986944724889504055321),(2074,1053955573173870730),(2076,129205167079470),(2079,11142342363015744405542),(2080,279807093454649707523289243680),(2081,1058470171138973835),(2083,29319698144469983294652438),(2086,1932097572630560800),(2090,128652659474566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575936 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38921a6c6cb12e9 0x231c758893d130e 0x3fc45cc8870883f 0x11061398975083e) (w 0x25d42208e2312a9 0x9ce396841f04e6 0x7342d084af0fe1 0x9cc7b188c713e6)) (q (w 0x1e020e6c987127a 0x32b40e68871036e 0x2dd40e6c72d04e6 0x2eb46028c8c883f) (w 0x107c438808712aa 0x7342cc8b830aee 0x24f44c3872d0d96 0x3fc41d841cd918e))) (q (q (w 0x107e0af81468763 0x11061ff85210a09 0xec4438896904e5 0x11a60d5817a88cb) (w 0xdbc48c839b1096 0x128e1d8887104e6 0xec4438846904e5 0x1e3c42a87fc84e7)) (q (w 0x212c2b9858f08ca 0xd6c4ba88c704e6 0x12341b78919039a 0x7364d484a31352) (w 0x1ff439680790979 0x7360e688c708ca 0x2682139c3bb1231 0x3cbc480436f8586)))) (q (q (q (w 0x11961a383248763 0x128e3c787491139 0x9ce14e82c104e5 0x732160c5270a19) (w 0x3b54520427384e6 0xad415d8a40897b 0x86c10644cb839a 0x2cd40e644d38432)) (q (w 0x2d2a286c72d1e62 0x14963968053205a 0x7346cb849506dd 0x1adc826436f88fa) (w 0xeec5b489a90e8e 0x2341618da51342 0x143414e835b039a 0xe7c168452b870e))) (q (q (w 0x18d425e827d03e6 0x14ac13e872d039a 0x163a1cfc50d06de 0x295c1d289a918d2) (w 0x9cc15e87471482 0x7341b7839f1342 0x143413e838706b6 0x338c185852484e7)) (q (w 0x734396827312aa 0x3cc439681cd0b26 0xaf62048d1084e7 0x4012185c2730699) (w 0xd2e4d481cd0696 0x73412e83050995 0xd3481282d0869b 0x1cb412e859304fa))))) (q (q (q (q (w 0xc2c1d8834b039a 0x9f47c681cc84fb 0x1b2c066427d9e62 0x25d40e6872d1e62) (w 0x73613e85ad04e6 0x2f471281af1b7d 0x2b0412f8de3110a 0x69410d89111212)) (q (w 0x370c52741af951a 0x69454681af005a 0x293a0d7c5eb0436 0x69445881a50bd6) (w 0x36dc1408aac84e7 0xb7c557823f1e02 0x86c0d289111b8e 0x6944588273035e))) (q (q (w 0x9ce0d286a9035f 0x3a2c55782df056d 0x73c57e8c4a84fb 0xa060d2891104ce) (w 0x6bc140825b0201 0x22c410d8ac104e6 0x2e340b941af834a 0x204c62b8b7c84e7)) (q (w 0x209a140c8151036 0x129c14082d1989e 0x14dc40d8813102a 0x14f47be8f3e8503) (w 0xa0423e881b1026 0x22dc2848ca08503 0x14f429f881b139a 0x209c36582810a6e)))) (q (q (q (w 0x13b4335428185a2 0x424072430b89f2 0x204c40d817f0c52 0xd3603c88148697) (w 0x2f4a1adc62902fd 0x16c18283830506 0xa0c22b834c8507 0x98474e872c8507)) (q (w 0x1f6c0bd81b10506 0xd2c404835b1732 0x1a8c41341b1973a 0xba467888068507) (w 0x25821a5ce7510ee 0xd2c6f88eeb19c6 0x101c40a8087003a 0x26b426a8ba31706))) (q (q (w 0x6c440288131036 0x6c679f8281173a 0x6c60d88c851e7d 0x162a140cdc30399) (w 0x60463c434b97be 0x206460c8f4086b7 0xe7e69681cc86df 0x6046c683710799)) (q (w 0xc6c7654371834a 0x230427a8df08637 0x1a0c34383b189aa 0x2f6c0d286c90636) (w 0x1a0a18dc36f101e 0xea43648c030762 0x203c5ed81a50636 0x2af45ce431b86de)))))) (q (q (q (q (q (w 0x15ec3648687061e 0xc3e1b7880f0636 0x135433582e31739 0x158218dc30f1e7e) (w 0x13543358eeb06da 0x90479f88131036 0x1b241b882c9079a 0x2f6c40281a50636)) (q (w 0x20641b7880f0302 0xe8c5ce430f861e 0xc3e1b7880f061e 0x203c1878b0f1d79) (w 0x5ec7a4430f86de 0xc3e40c8181061e 0xc6e1ef83db1bd9 0x7321b6cdbd1add))) (q (q (w 0x130c70543718cda 0x168c32e83708763 0xd343ed44098986 0xe0c5a08e4c869b) (w 0x1cb225ecb43060a 0x340038071145e 0x13b633881cc8997 0x371227ac6c718c5)) (q (w 0xc0401f8b93043e 0x140c77f88cf01ae 0x14642a48d930a02 0x135425980230b42) (w 0x23040c084c3099e 0x168421384b28a13 0x3dbc1c244279dc2 0x26c13f805508b6)))) (q (q (q (w 0x16642bb8b830086 0x244c2d1900684ff 0x142465186150ef6 0x26c5b6845112be) (w 0x153c2ce85490a5e 0xc0401c8a5f084e 0x388c13f8cad1182 0x245c47586a5122a)) (q (w 0x360c0c38fcf1556 0x60c0c282890302 0x13d46318ee1004e 0x1efc3588e0284ff) (w 0x1d0c3a289c915b6 0x154400e82a9076e 0x964435874f0656 0x21cc43781851e52))) (q (q (w 0x21d442d839b09ea 0x318c365802704fe 0x9fe04382dc84b3 0x38bc144c6a5131d) (w 0x203a180c2dd07fe 0x6343ed439b86de 0x64440244278fbe 0x23ea0d1c4270346)) (q (w 0x3a42213c8ff1876 0x73227acca10cfe 0x13540e64509955a 0xb7e16f81cc89ab) (w 0x732171c2e30399 0x19fc0e642e585ca 0x149633481cc8a1b 0x732295c66b0399))))) (q (q (q (q (w 0x1954340452f8b52 0x14e651781cc8a63 0x73229fc6550b5d 0x133c0e645518cca) (w 0x137632a84dc899f 0x73226dc4db0399 0x198c0e644d989b2 0xbd632a82f48ab7)) (q (w 0x732174c2e90399 0xbb40e6455f8cf6 0x15965b081cc85db 0x7322b5c6550b59) (w 0x2eac0e6458b977a 0x16b663381cc8b53 0x7322d7cbe70399 0x317c0e645cd9726))) (q (q (w 0x185e65081cc8bd7 0x73231ccc9d0399 0x31fc0e6464793ae 0x193e5d381cc8c93) (w 0x73232ecc390399 0x1e140e6465f935a 0x14b629681cc8cc7 0x732332cc0f0399)) (q (w 0x34cc0e646679182 0x19ae69781cc8cd3 0x3522336ccab0399 0x195444c46718caa) (w 0x19ee64a81cc8cf3 0x7322acc5590399 0x39740e6467f9b72 0x1a0e6d681cc8d03)))) (q (q (q (w 0x732343cbff0399 0x39cc0e6468d9cea 0x1a5e73f81cc8d2b 0x73234dcba10399) (w 0x395c0e641cf839e 0x1abe77081cc8d53 0x73235fce9d0399 0x17440e646d99746)) (q (w 0x1b7676281cc8ba3 0x732384cec10399 0x35e40e6470b9db6 0x1cbe78681cc8e23) (w 0x73239dccd70399 0x3a440e647559416 0x1d8632a8f308eb7 0x7323c0cf7d0399))) (q (q (w 0x2b540e647859ede 0x1eb67d381cc8f57 0x732313c6270399 0xa440e647c99f32) (w 0x1a2e34581cc8523 0x7323eeca010399 0x2f540e647df9372 0x1ff66a881cc8fe3)) (q (w 0x732403cb010399 0x3f4c0e648099f4a 0x208e5ca81cc9037 0x732414cab50399) (w 0x371c0e6482b9382 0x20d632a8a1a905f 0x73201fc03f0399 0x154c0e645d58baa))))))) (q (q (q (q (q (q (w 0x20e632a8cd88aa7 0x732396c6550e59 0x2a740e6483b9512 0xf2e1e581cc907b) (w 0x35ba41fc8bd0399 0x32140e648418caa 0x211632a8a589087 0x73217ec2fd0399)) (q (w 0x10dc0e6484b9992 0x19f633e81cc886f 0x732307c60f0399 0x1bc0e647b98f72) (w 0x1bc637881cc80df 0x73206ac0d50399 0x1bf40e6484d94be 0xfae1f581cc8dfb))) (q (q (w 0x73242ac6552059 0x89c0e644298852 0x108e21181cc844f 0x73213ec27d0399) (w 0xc2c0e645f38be6 0xdb632a836c8617 0x73212cc2590399 0x135422e41cd89ea)) (q (w 0xc6c41c86fc89eb 0x13342c1431b84ba 0x3c440ad8bb90b2e 0x2c8c6f0887c899b) (w 0x2fc2664597918a 0x349c2658ce30b26 0x13d2266c0150206 0x13346fb831b0e5a)))) (q (q (q (w 0xc6e4628597063e 0x231426a8a3b01c9 0x28d433c817f0022 0xad400740e58636) (w 0x14547431b8576 0x165e24a8be0899b 0x1956423818910d9 0x2292438c6cf119d)) (q (w 0x720dec1bd036e 0x63c54b48779142 0x22760ae80989133 0x3652451cb9f11b1) (w 0x22be0bb809b00ba 0xd446c818910ad 0x2a5a458c8310d9e 0x20c445888cf030e))) (q (q (w 0x152420f85a09063 0x22b424488a0883f 0x233c1fc82bf086a 0x22bc0a38feb09e6) (w 0x19c20f80a102be 0x234c0c088310136 0x324c765443591ba 0x36547f588cf0592)) (q (w 0x22c64188181027a 0x387c4578feb119d 0x107c21a88b1019e 0x26c050806700ba) (w 0x20c40c088d311ba 0x233c5118fea883f 0x57406583cd10fa 0x576418805d0302))))) (q (q (q (q (w 0x10ec1fc84eb1cc5 0x234c46e815d028e 0x57604a84750302 0x5742a48ed70965) (w 0x60446988dd08ea 0x167476b415d9062 0xea470f44358966 0x3fac3ff8d948877)) (q (w 0x26cc3e3843b119e 0x234c46e8147027a 0x3faa21dc8310302 0x33c70f88cf1832) (w 0x57404c84350876 0x60446988dd083e 0x2d140b6415d9062 0xd941b48e1f1926))) (q (q (w 0x20c40c088d311ba 0x3faa20fc1390262 0xc44183443597ae 0x2bc4051816d0476) (w 0x237436384b30b02 0xfcc418818111a6 0x57409c8131086a 0x5f47f5443b919e)) (q (w 0x237421d854902fb 0x574098818111a6 0x152421a443b919e 0x2374467843b00ce) (w 0x574098883111a6 0x32ec032841e8263 0x4c60ae88310262 0x4fc0658a2310f9)))) (q (q (q (w 0x17409881811b2a 0x12cc2d0441f9062 0x57e068815f086b 0x12cc21dc5790b41) (w 0x60446e88d31062 0x234c46e84d088eb 0x21da268c3ef1062 0x12bc268887d096e)) (q (w 0x11d42bf85a1012a 0x107c7f5815f027e 0x1740328cbb119e 0x20c40c088d311ba) (w 0x26204ac13102ba 0x5b418883070476 0x604363857f15e2 0x2f6c7f5415f9062))) (q (q (w 0x25441883b302be 0x2620afc15d024e 0x6041b283079c3e 0xece0bd8fea8623) (w 0x233c0af809b0966 0x60446988dd0622 0x5f20aec09502ba 0x234c46e809b0966)) (q (w 0x57409f80d1012a 0x57e41881310302 0xc4c0af8307119d 0x604098809502ba) (w 0x34409b8434812b 0x2c0a098c0430376 0x10c0dd80670126 0x6ec09881650127)))))) (q (q (q (q (q (w 0x20c40c088d311ba 0x233a098c0950086 0x20c40c08c930766 0x4de09880950082) (w 0x5dc0928e291b29 0x4dc04a88310302 0x23743bb8830824b 0x57646980950086)) (q (w 0x33c09a8e1f0799 0xf320afc8310302 0x5b403280911976 0x3fac467815f02ba) (w 0x2540988137024a 0x228a048c8310302 0x25604887e50d9e 0x24404a803509ed))) (q (q (w 0x215c0c688708123 0x256048880b006a 0x202c04a889911b1 0x229411740918122) (w 0x270c2b14095919e 0x4c629780cc824b 0xefc46a812511d1 0x2a1459941258af2)) (q (w 0x153c33d88a51656 0x12cc1fc85a10a32 0x135426788d50046 0x158422889c30986) (w 0x71c2bc8abb0ac6 0x23a447181250fca 0x31b436786cb0d8e 0x24a2092c8d311ba)))) (q (q (q (w 0x4de00580111f26 0x28a0aec015117d 0x3a0afc2c700ca 0x1e420bbc36506d2) (w 0x5a0bec8950312 0x22520e3c8950326 0x3d2443242c781fa 0x540be885e860f)) (q (w 0x27a2188c00b0022 0x19bc34a43138bc2 0x138c4df43b38b46 0x2be5418495015e) (w 0x19a41cf80bb0e11 0x234c66685ac877f 0x2ee43e085a911ba 0xb2c04e441f89aa))) (q (q (w 0x125424b88e30fca 0x10d60488ab311ba 0x10d446c86c70b59 0xfec21c88d500ae) (w 0x1a3432f866510fa 0x15a422386dd083e 0x15842b28bb907f2 0x19ac26a88d30b52)) (q (w 0x1f041df839f05da 0x1ff443e8e7b11ba 0x234c5dc8ccd0d1a 0xefc1cf82ed09aa) (w 0x135432785ad11ba 0x159220fc4d50ac2 0x10d646e884313f6 0x23843788c2311bd))))) (q (q (q (q (w 0x12542b488e90d4a 0x23544698b6b11b2 0x237442183ed0a32 0x238c21a854311ce) (w 0x13c3668094886b 0x276406b880b02e6 0x236c2358709199a 0x1c1c3a488d110f6)) (q (w 0x23642c6878f0dee 0x24446988dd16d6 0x215c42185690a32 0x13542b38435006a) (w 0x234c46e8158812b 0x1f0204ac0951086 0x107c26a8c1f1696 0x1bf45624159812a))) (q (q (w 0x56446a8087115a 0x107c0f1810310ae 0x1b64469856508b6 0x25655d80950d1a) (w 0x5661f885bb1819 0x56201ec03d0279 0x18bc4a441598b72 0x10d61a183b8883f)) (q (w 0x11d60bf8a6f1ae1 0xe464cd83911239 0x10d2268c0e50039 0x12ec3fa42cf859e) (w 0x7ec14e82a70ca6 0x16f42dd81f903ea 0x93225dc2a91306 0x1b1c75f426d84da)))) (q (q (q (w 0x13ae0fc81f503f6 0x369a27bc5790ac1 0x1a1c4bd85e11aaa 0x1b2c4c18c8d129a) (w 0x7444c4801d0976 0x224c46e84eb0d8e 0x1a9434a869b12fe 0x16e44558f690162)) (q (w 0x16ec1fa85bf07e2 0x7ec0fa8db70b7a 0x1f8443444bb83f2 0x8141ff8087144e) (w 0x130c46e801d12f6 0x2534343889305a6 0x20f451d869b03a2 0x3da40588c8d0d2a))) (q (q (w 0xfd42df83f10b72 0x7ec0fa85bd0b76 0x1a944c644eb83f2 0x32ca275c4eb12fe) (w 0x1a9434d897f1eda 0x2fc53988ab0162 0xfc40fd883d1476 0xfd40fc85bf03ea)) (q (w 0x175c017892d07ee 0x3da42dc85bb0bb2 0xfc60fc81f503f6 0x7e40fa81fb1ed1) (w 0x28dc53e850087eb 0x8141ff89891472 0x224c00e894d0d8a 0x237434a81d10c7a)))))))) (q (q (q (q (q (q (q (w 0x2c4352869b12fe 0x28ec16984c31156 0xfc44bd83f5107a 0x16f42df85b909d6) (w 0x7e40fd81f51b6e 0x38b44bd40b18976 0x25340ac8447092a 0x18f430a88931472)) (q (w 0x28ec4bf84c305e2 0x1b247b486a5107a 0x2c40d285bd0b72 0x7e40fa88ab0b0a) (w 0x2c4366898303f6 0x564367896c82b3 0x35c51940b18162 0x7d67c9889482b3))) (q (q (w 0xab20fccaf90a05 0x133c1fc41fb8d8e 0x2c4458e853f177e 0x2c42ee83dd1662) (w 0xfd602b816487e3 0x3fe21fbc3dd1a41 0x65448b44bb837e 0x153e283802289d7)) (q (w 0x129c2bfc72d099d 0xb459883dd1622 0x2c402980bd0232 0xb4598872c8b03) (w 0x16e602980bd0232 0x3c5403a86a51001 0x16f600e85bb9e52 0x1b4c2ad8c4b1b41)))) (q (q (q (w 0x28242de80711e16 0xf742dc84cf07f2 0x2c4458e8b310056 0x14c05e8119005a) (w 0x2f3c4d545b98162 0x133c3f186d08b7b 0x2f408c8b1107ba 0x2c42c085b900a6)) (q (w 0xe444cd88ea8b7f 0x2cc439685be8723 0x14c05e8119005a 0x25c429090468b7f) (w 0x160476645d7933a 0x2f408c802d1662 0x14847ca45d980a6 0x1e0c54185030bb2))) (q (q (w 0x4640168b310b72 0x130c0298023017a 0x1a942de45d981ae 0x17742c88ecc8bbb) (w 0x130c06b85d70bb2 0x12342c08b310046 0x2f408c802d1622 0x1a0a2ebc5b900a6)) (q (w 0x392c13a45d99f92 0x17640588f2b1cb2 0x344093812909ba 0x60479c806d019e) (w 0x1408985bf0bae 0x157458e8581004a 0xb459887c10916 0x16e402980bd0232))))) (q (q (q (q (w 0x1b42bf8a0880db 0xb45888b3107ba 0x2c402980bd0232 0x464016802b07e2) (w 0x592036c053017a 0x71c3b141138382 0x1b42878b3089bb 0x160639684d48aff)) (q (w 0xd72036c57f00da 0x5ec036457f8d96 0x302a2cfc59f0b73 0x2c44244817b0a1e) (w 0x14c2cf806d017a 0x1ce039846e8b3f 0x11be2cf84551d99 0x2c44281848d1791))) (q (q (w 0x8c08a862b0b7f 0x167c05e84c301ae 0x322416845d780a6 0x197a2ecc4c30046) (w 0x1df42ec850b0a1e 0x1c416983230e6e 0x176623780d70e5a 0x2f4084845710f9)) (q (w 0x16fa2eec05300da 0x177401181150a46 0x130c06b85d91016 0x16fe2378053017a) (w 0x14c2df86c51149 0x8146ad45bf88aa 0x37dc43e8773003a 0x1e348098add0c52)))) (q (q (q (w 0x14c05e83dd01ae 0x115c285806d0212 0xac1f845d98b7e 0x2f40298115005a) (w 0x81453d43f18bb2 0x23a44cb891d104e 0x24541a086508bbb 0x383435288e1103e)) (q (w 0x133c504847b0bba 0x1cb4058848d07ba 0x5ac1be80708bbb 0x1cc57181d31f52) (w 0xa646dd8097038a 0x74133829b02f6 0x167c06b84890bba 0x1b4015855d08de))) (q (q (w 0xfc405e8115005a 0x14c2ec8d710b7e 0x12d4191407388aa 0x1ce42eb88d9165e) (w 0x35c31585030efe 0x8c2cf806d0986 0x11540bd86c900a6 0x11542c0806d00e6)) (q (w 0x77c1c2877880e7 0x11541ee8d1f0f5e 0x1cc05e80f508ae 0x1b605883f700da) (w 0x35c1fd850f0a9d 0x6042dc40738986 0x8dc7bc406d80da 0x70415f82990132)))))) (q (q (q (q (q (w 0x2c4128817700aa 0x3d622b8566812f 0x14420b5c06d0391 0x1b407a41c580da) (w 0x72602a828681eb 0x276403181c115a5 0x46409480b10022 0x18e0d28005021e)) (q (w 0x8f407a8d8b0df5 0x140878041046e 0x2c465b4129834a 0xbd4298831c84cf) (w 0x15940d286710cbe 0xfbc21c88b50d92 0x1740e081630092 0x58c0308055001e))) (q (q (w 0x464097812904ce 0x694002810f0382 0x5da030c0b100c6 0x7040308147032e) (w 0x18c0d28005021e 0x28546ce40618162 0x18e0e083cd0566 0x18c0078225112d)) (q (w 0x49c07a81c1079a 0x140878061019e 0x1c2031c0b1034a 0x1d9c0308161195a) (w 0x18603183a3034a 0x18e0588ccd1be1 0xfe207ac6d31e15 0x2c44ec41278162)))) (q (q (q (w 0x65e0588b728253 0x2df2133c0b1094d 0x2c44fe42878162 0xc7605885ec85eb) (w 0x185a1f8c0b10a91 0x2c400943f78162 0x3e058800e8027 0x3332004c0b10011)) (q (w 0x2c44d943f98162 0x129e058877688df 0x280a298c0b119b9 0x2c467f45498162) (w 0x16060588d208a9f 0x36aa08bc0b1022d 0x2c46d4459f8162 0x16fe058867a8b73))) (q (q (w 0x29aa259c0b10965 0x2c43f145d78162 0x177605889fa8bb3 0x3a022f6c0b11b5d) (w 0x2c45b846158162 0x18a605889d08c2f 0x1e02317c0b11cd9 0x2c4676463d8162)) (q (w 0x120e05884828ca3 0xb2a334c0b10fe1 0x2c43fe42cb8162 0x19ee0588b828ce3) (w 0x6ea37ec0b11cc9 0x2c480f41bb8162 0x7f605881fc8e13 0x9ba3b3c0b12015))))) (q (q (q (q (w 0x2c4780426f8162 0x1dde0588a088ee7 0xa523bcc0b11abd 0x2c421042958162) (w 0x1e060588a9a8843 0x330a15bc0b1056d 0x2c471247918162 0x1bc605886f08f8f)) (q (w 0xbaa0cec0b10339 0x2c41e442eb8162 0x104605884108793 0x9f20e6c0b10399) (w 0x2c418d427d8162 0x24e05880928637 0x5da0aec0b102b9 0x2c41df41778162))) (q (q (w 0x2c60588b6a877f 0x11923f1c3090cfd 0x230c0bf446581c6 0x248c07586f88fcb) (w 0x307c03685c28fe3 0x1fd6362893e8b87 0x170a3fec6a51285 0x30c29547ff87f2)) (q (w 0x20c625381668187 0x247a241cbd90905 0x13e4421483d810e 0x18e465a8695024e) (w 0x104c24144f98a5e 0x250a241c4550b86 0x128429246398d46 0x1a442ef866f105e)))) (q (q (q (w 0x2a0c39c87c31c82 0xd0c29085010efe 0x1b2c483893f124e 0xf541e886cd0d8a) (w 0x248c3fe89330a5e 0x1ff449983cf09f2 0x1a9c47644a18c72 0x3cc73d873c90d3)) (q (w 0x204426a86d90d1a 0x1b1449f85190a66 0x1faa438c6cb124e 0x194c1a582cb092e) (w 0x183448f8385060a 0x2d2c36e85ad0c26 0x129c2bd85d10aca 0xf4c1e885610ad2))) (q (q (w 0x20dc43484d5079e 0x1b144388943182a 0x1b2c49386cd120e 0x16b432785608597) (w 0x18363e0834b89aa 0x22ca165c6c50596 0x81447683b70c06 0x173c35386b503fe)) (q (w 0x1a9449983d707a2 0x1d244fa87c30d22 0x14043bf877b1506 0x1a8c16589230a42) (w 0x24fc49389430686 0x1b3436286cb120e 0x128449783d507a2 0x23b435389428597))))))) (q (q (q (q (q (q (w 0x173c0ff8a0f0943 0xf5c1e8877b13ea 0x65c06b8a628c07 0x193e03e893e832f) (w 0x173a438c5df1715 0xf4459448779a02 0x2bd451b487b87ae 0x26c43e3891e90fb)) (q (w 0x1e7c53086c7124e 0xf3c1e983d110f6 0x224e16589371166 0x1cf444bc58702fd) (w 0x14bc6b3872f04c2 0x224e1658893125e 0x21741e787c71079 0x224c45987fd1266))) (q (q (w 0x20f63fe89330c72 0x3f1c509838715ed 0x1e843a486eb0e72 0xf5c1e882051876) (w 0xd0c16589370552 0x177c18186749127 0x7fc100882f0db6 0xb2c49b88871256)) (q (w 0x1fac119882e8403 0x18fc246808f0bbe 0x21f439a8adb0c82 0xb2c49b82a9063e) (w 0x142430e81810a5e 0x8044598893125e 0x1424126861d0e2e 0xdd4000824904d6)))) (q (q (q (w 0xd0c16589370552 0x22cc4998893125e 0x8d477b4001870e 0x4744178cb31022) (w 0x1a3c34885df0a32 0x35c16985250cde 0x14bc18f83250642 0x80637289c90302)) (q (w 0x20bc2ef86251285 0x27243d8820103fe 0xb2c49b872113b6 0xc8c08e88108467) (w 0x149403982d3028a 0x1a4c33785190eb6 0x27243728a7f0d1e 0x1faa039c1810a5e))) (q (q (w 0x190c246808f0142 0x91411f80730f66 0x20bc71b860b0bbe 0x8cc14781ff0502) (w 0xb2c49b82a90002 0x224c497852f0686 0x60449988b3127e 0x177c12280728003)) (q (w 0x7fc140882f0c16 0x41db87430402 0xd0c16589370552 0x24fc449892f0a5e) (w 0x250a000c9331166 0x24dc347863f0d62 0x40fa039c93f0596 0x32cc0ff81f10b8a))))) (q (q (q (q (w 0x2b6c03985df105e 0x1d0c3a289db1392 0x14bc00083bd0e7e 0x24fc1a18893125e) (w 0x241c154831f107a 0x1ff449982cb126e 0x1592000c6391166 0x1a8c499807388aa)) (q (w 0x24fa047c9430d4a 0x14bc668411d8d92 0x21ec499892f0403 0x14043bd89f50d4a) (w 0xb2c1ea83d10a42 0x1b3c49342339286 0x1b2449f8233047f 0x250c351808f1246))) (q (q (w 0x472047c0011166 0xf4424a87250a42 0x248c11f83d507a6 0xb2c49b808f123e) (w 0x10a41f5411d8002 0x24bc2978e7b07ee 0x2d94352887b1266 0x1b3c49389b10ed2)) (q (w 0x1b244a186a309aa 0xb2c49b83d307a2 0x4047891f023a 0x1042000c4a11166) (w 0xf4452a408f8a5e 0x2c741fc411d87aa 0x1082119c5c30826 0x8fe29785c30a5a)))) (q (q (q (w 0x1f1c126c7fd1265 0x1a94499428f879e 0x1cb422a8dec876f 0x1be40ac885c8a13) (w 0x96469b41598fe2 0x1e8426a84f70e92 0x241c49f83431876 0xf5c1e886cf0d8e)) (q (w 0x407282cb126e 0x1cb2296c92f049a 0xb2c296856b019a 0x283c00040cd8002) (w 0x173c12681ff0a5b 0x249c4d8876916ca 0xf5c1e983d1019a 0x247c1658937125e))) (q (q (w 0x1faa066c4a1051e 0x1204493849902b2 0xf44530877d1362 0x247c165893707a6) (w 0x1282066c0cd051e 0x1e7c2e781ff0a5a 0x24bc1e883d7019a 0x136c5a540cd849a)) (q (w 0xb2c09884a082b3 0x33431c824d0002 0x1b468f88288003 0x14bc101904302fe) (w 0x14bc09883be819b 0x14bc2c584a0851f 0x31ca165c00111a2 0x32f41e5812708a2)))))) (q (q (q (q (q (w 0xf3c39e821f0502 0x4468852f0c4e 0xb2c2678cad0797 0xf2c2d788688597) (w 0x234416585751286 0x1b1c49f42cb8002 0xb2e165824c8797 0x1c2250c6cb126d)) (q (w 0x2344044852d85d2 0xeda044c9330002 0x1b1c4a184010a5e 0x446882cb0d96) (w 0x23b412e88228597 0x234412689430d4e 0x2e6442e43b78002 0x247c24c80870fd6))) (q (q (w 0x26ec3d880530c86 0xf5c1e88c3b0bc2 0x69448382a9125e 0xf2c459800111a2) (w 0xb2e25082cb076e 0x204449f80d71a49 0x29fc29185210df2 0x26c424a87690e4a)) (q (w 0x23441ea83d307a2 0xba401f89230002 0xb2c493800111a2 0x1c94290864e876f) (w 0xf541e983d1092a 0xf2c029891e8797 0x249c00088d1076e 0x20fa1dbc9230596)))) (q (q (q (w 0xedc49b43cb899e 0x1cf422d827a876f 0x2fd42978627188e 0x446884d50bd6) (w 0x1ef4425873c84f7 0x165a1eac00111a2 0x20ec28c8811034e 0x241c1e983d10d1a)) (q (w 0x249c00088d1034a 0x126649b83b70596 0x11f41db83d50499 0x9ec12643d58932) (w 0x1cea13dc3b707aa 0x189c39e86bf08b6 0x24bc5fa824d0a5e 0x2d9413d893f1876))) (q (q (w 0xf4c1e889b10ed2 0x249c00088d107ae 0xedc26a89370596 0x15a42468196849b) (w 0x247c03983b6832f 0x115c2b2427b849a 0x10dc258873d07a3 0x1354126891f04f6)) (q (w 0x93600088d1076e 0x1fac04385351165 0x1afc42e824d00ee 0x1eaa13dc3d1123e) (w 0x234413d83b78216 0x1bc3de427b8002 0x44688437020a 0x1cf408687aa80df))))) (q (q (q (q (w 0x41613d800111a2 0x1bc29780530f79 0x446881050c4e 0x35741d6883680df) (w 0x299440887cf15de 0x41c2a988ed071e 0x1d243c18cad1dfa 0x250c08e877f1506)) (q (w 0x2243628667127e 0x249c0d28907079e 0x248c00088d10596 0x2042082c24d00de) (w 0x6840d388371f2e 0x446881a5120e 0x474548869c84f7 0x15a413d87f5071f))) (q (q (w 0x9341658927020a 0x932082c06f1246 0x18b4304427b8d8a 0x186c1498e68879f) (w 0x50c4a14293879e 0x446881a5120e 0x50e08e838f0a42 0x24ba1c7c75f123d)) (q (w 0x14b404543cf8c06 0x50c19c827d079e 0x248c08e8195049a 0x249c082885d00de) (w 0x23440d289070596 0x21c1c7408b8002 0x123404588b30112 0x474541878313c6)))) (q (q (q (w 0x217403789230a42 0x23440d28907020a 0x616589270002 0x6000827b127d) (w 0x1002037cdf90d01 0x18e400040898a5e 0x170c2378a6c8003 0x41610c8df48117)) (q (w 0xbc0ee84590d0d 0x18cc0f88e370c0a 0x158208ec3d90a5e 0x1c644a341438b06) (w 0x19cc118424d902a 0x1b8a13dc6930d22 0x18540ef42cb8546 0x1b0a1c7c26104ae))) (q (q (w 0x16821e7c6a300a6 0x28d443a43d18966 0x352a1e7c6a3079e 0x2aa42b1829315be) (w 0xa4e12e83050b26 0xa4c22d8a1114d1 0x1cb41e7801d1f1e 0x3c42149c6a30ec2)) (q (w 0x20e405d88550c2e 0xa4c3b08385060a 0x20e21e7c72d08a2 0x1d841e78b390526) (w 0xf3e80d87608527 0x251459c88c503bd 0xa4c396876104c2 0x7404388750d46))))))))) (q (q (q (q (q (q (q (q (w 0x1cb43b0829304ba 0x27fc4ac43d38d46 0x251459c81df07a6 0x1d8414982610d46) (w 0x1b3c48e43d38e5a 0x25641e7829287ab 0x1a8c39683d308aa 0x4240818a68879f)) (q (w 0xf3c43a817f07a7 0x1cb43b0829304c2 0x34fc7f942938d46 0x3aa21e7c88f0ec6) (w 0x29c439343d79e12 0xc140fe4401911e 0x10de12e8ed51b76 0xc9c763804f0ddd))) (q (q (w 0x43838739186a 0x1fa40c5885a88b3 0x204a0c5c1a3101e 0x4da0d1c85f1f7a) (w 0x6a43f64137802a 0x1a0a24cc9291212 0xf544bc44a18a5e 0x21d40c7818d07ab)) (q (w 0x162e2658f0a8963 0x14bc41788710a49 0xc9416981ff00e2 0x171637289c90646) (w 0x17ae20c84d50a2d 0x3426c83eb07ed 0x154428b43eb8a5e 0x180e66284190fb2)))) (q (q (q (w 0x5ca302c0d71d69 0xa02304c323150e 0xae2f5802b0832 0x7403c8c510ff5) (w 0x8c618182308bd7 0x70c7e282410281 0x359a0e1c0cb0a82 0x245a120c2610a5e)) (q (w 0x21bc2a681891caa 0x63c3e243039092 0x2c44d18973068e 0x15362b485190a86) (w 0xc0c0c7857912e5 0x2f0c1b8430390de 0x321c00a80070a72 0x321c265800d09b6))) (q (q (w 0x160a305cf5f002a 0x3cc30b46158d9e 0x189677785828c3b 0x1192316c1030f55) (w 0x10e46404639840a 0x3cc7e281c30092 0xce01985128387 0x1f4231fc0f30a25)) (q (w 0x400146418002 0x193e00086de8007 0xf92339c0010dc1 0x454a43e58002) (w 0x1a3e00087568ceb 0x1b5a361c0010e1d 0x406446d78002 0x1b6e0008e768193))))) (q (q (q (q (w 0x34c236fc00113ed 0x436046e18002 0x76600081d88d83 0x3fea377c0010ea5) (w 0x411746f98002 0x1c3e0008e08845f 0x7a1f1c00107c5 0x40f4401f8002)) (q (w 0x1986000866083d3 0x2ba139c00104e5 0x3fcc01f40018002 0x39607285ea815f) (w 0x21c00e859f15ad 0xbb420c81e105c6 0x104c43789531272 0x114e22985668833))) (q (q (w 0x104c4a980e50831 0x104e1208e2a81cb 0x24e4094850b08a5 0x1afc07283848833) (w 0x43c20c84d50a22 0x1e32072c1a5001a 0x39607284198c16 0x114e20c86bf0709)) (q (w 0x104e30584130f19 0x2ee422b89c50c49 0x104c26a85670ac2 0x104e3058b0f0f1a) (w 0x2ee422b89c50c29 0x18426a85670ac2 0x394229841905da 0x32fa072c7ab0826)))) (q (q (q (w 0x3384295441388e2 0x15342c6866f0f1e 0x25cc4d18303068e 0x2c4031882110de) (w 0x3f408485690bba 0x15845dc851901ae 0x135434685670f56 0x69447180e5000e)) (q (w 0x13c0b940e59272 0x1d2438386f7045e 0x20842c68b170f1e 0x3f42b4806311c6) (w 0x15845dc80d7021a 0x24e444f89810f56 0x1a3428c860b09aa 0x39448b819502de))) (q (q (w 0x2314437406392e6 0xd0459e406380c6 0x208479e82d3070e 0x245c07c83850706) (w 0x1eac06b897301ca 0x1e3435f882311c6 0xa42181c0630c16 0x21c00e83050636)) (q (w 0xc0c43780770ff6 0x159c35f845712a6 0x182c26a80630f1a 0x33c480a868a80c7) (w 0x254c04386bf003a 0x19ec34686650f1a 0x182c49c85610162 0x39426a806309ee)))))) (q (q (q (q (q (w 0x1e3473d8e2a80c7 0x1354031886f0212 0x174a031c7ab0c16 0x3403040e582de) (w 0x396072830680c3 0x3bf2148c1a508e9 0x18d41734303834a 0x115c008858085cf)) (q (w 0xc6e03e86d0860f 0x37f43a781930f4d 0x114e1f18e528833 0x33da22bc67d077d) (w 0xb2416288ab0f02 0x247401c80670132 0x1bb40c981951002 0x11d643a818112f2))) (q (q (w 0x6440dd83d11001 0x1504367891d1f9e 0x6044a284b1104e 0x142e1f983ed10ea) (w 0x29a402082eb02d1 0x24740c084750132 0x19c0c78827032a 0x21d44bc81931002)) (q (w 0x60404f84710dda 0x25e40c9880100ce 0x142c175c6ed10ea 0x11c415f8ff288e3) (w 0x24740c9880112b2 0x21d42858979032a 0x504137816c88e3 0x22ac1d48365019e)))) (q (q (q (w 0x24740c082c9058a 0xfcc4a2877705d6 0x209c376819500ce 0x25e40c98801031e) (w 0x50623888750a16 0x2e4093840f14d1 0x29a20b6c94501a2 0x4fc09380290a76)) (q (w 0x5b6289816d1c0a 0x4a40c086ed0a2a 0x9be36789450282 0x6544bc816d1901) (w 0x604137891d1f9e 0x12c4413812910ea 0xf520a0c9450282 0x50440081910326))) (q (q (w 0x21c01f414190ea 0x1b1c354416d920a 0xe3c1d383a51156 0x25140e78ad90fbe) (w 0x9dc3ef426f9046 0x9bc1aa835f1156 0x96441389791046 0x24740b7818d032a)) (q (w 0x154c482426f834a 0xbae296890484ef 0x9741bf8b4100dd 0x2414174816d003a) (w 0x31d413b406f85d6 0xbac037887509ca 0x1be48282e90d02 0x208a0b6c2571045))))) (q (q (q (q (w 0x2bc17483331056 0x22ac0b68070815f 0x2bc037835706c2 0x1af2057c2e906ea) (w 0xba40d287df074e 0x1bc1ab83611156 0xc5c055406f86ea 0x2e644bc86c51356)) (q (w 0x1c7c03c8e1d1002 0x92412d8059003a 0x3dc1c38827070a 0xccc3ef81ff14d2) (w 0x1bc32481cf0d2e 0xba40578875007e 0x21d2037c1a5123a 0x1be037826f1832))) (q (q (w 0x2be4b58f551ca5 0x5b64b5882701c6 0x16a137c07d0b79 0x2c4c23c8a691fba) (w 0x21e44a285631de2 0x114c2c2826e80b7 0x111c02d89050d56 0xffc2c288a90902)) (q (w 0x5ec03c801d0356 0x16e4b5849702da 0x15a40bf86050ac1 0x2ac453f87830b1e) (w 0xffc24b805b0ed2 0x3cd202dcf3512d6 0x1f8479a416d82fe 0x2bc07b816c84df)))) (q (q (q (w 0x16c4748f3504de 0xd0c32c869080b7 0x389c0d489ce815f 0x21c0d7408d811a) (w 0xcd411d81fc82db 0x146e78dd90532 0x86450783350432 0x8645078760835f)) (q (w 0x3acc06c8ac284df 0x373c0fe8683135e 0x3663638219000a 0x36416f867f0661) (w 0x19ea06cc6c70432 0x158c2cc8595088a 0x283c00580d90c26 0x1b2c30080250536))) (q (q (w 0xb414086c70532 0x9bc0d781070432 0x1d5428e402580a6 0x240c2ba89f1147a) (w 0x168c26d814d0ac2 0x21da06cc66f0846 0x41e12f8f6d0b46 0x295c2818e8d0b19)) (q (w 0x6be39f87471506 0x48c054801b0d81 0xf6417a401b809e 0x3bc5eb421987ce) (w 0x9be275886e81df 0x9de475819510b1 0xbae43a81951239 0x43a17ac0d7064d))))))) (q (q (q (q (q (q (w 0xc5e5538ead0a82 0x2482198cb4903bd 0xb021aac1df14e2 0x294a1abc821145a) (w 0x35946a5425f84be 0xd7e656825f08b6 0x18221b0c0150661 0x20321eac34701ba)) (q (w 0xd664818f4f06b2 0xace15a82b31455 0x216215ac0f3058d 0x1a8c25842c79e06) (w 0x1e14309842887b3 0x22241c1853909aa 0x1b343a78f29157a 0x63c1ec885f1e92))) (q (q (w 0xf641d1874e87b3 0x1b2460c818f1e92 0xf9e1ba876087b3 0x103e0d28ae71429) (w 0xc3e2c283d9061d 0xc5618a83090a55 0x2062096c12d0039 0x384476643d98362)) (q (w 0x2d247dc4445857e 0xfae1f58eae88a7 0x1b246f581eb0526 0x3b3415f84451252) (w 0xf3426a831488e3 0x1b242078eb70752 0x23d423883e7057e 0x39476682bf166a)))) (q (q (q (w 0xc3c0c086cf1d7a 0x2af43d343159832 0xc3c2078eb70612 0x103c75b83a9079a) (w 0xc2618781810d92 0x1e9a207c30f1d99 0x3aba238c30f1572 0x11e61f38475905e)) (q (w 0x8d44bc86a308e9 0xc2420784710486 0xe02121c6cf061e 0xea402e8163061a) (w 0xc242f888948613 0xc3616282c91d6e 0x284c207c7330649 0x994015896f1afa))) (q (q (w 0x1414987b90492 0x1b244bb8347061a 0x219406e829d034a 0xf6400e86cf1d6e) (w 0x3e22186c2c50592 0x694300822308f2 0xac7c4422391ea 0x1b2447a83e70446)) (q (w 0x1b3c18682c9059a 0xc3c60c83150486 0xf660c081a50122 0x7343d5850f0501) (w 0xf9c36482231f12 0xc3447a83d90442 0xb2416286cf1d6e 0x2440c08243059a))))) (q (q (q (q (w 0xc5460c830f034a 0x90e2978cb28447 0x306411186cf01c9 0x88c3678ebc8447) (w 0x36cc31e42239832 0x1aba166c2931e52 0x13fc49285470526 0x3f403081ea861b)) (q (w 0xc3c44e813c861f 0x89402083691172 0x604111830d0592 0x34d435583be861f) (w 0x7b218ac1a51cd2 0xeac79643d9872a 0xc521f3c30f0752 0xf9c1e68365061e))) (q (q (w 0x28a238c2230302 0x58c2538135147e 0x1941ec806102d2 0xf34111830d08e2) (w 0x381a09ac18107ce 0x3cc06588310a8a 0x88c18683e7026a 0x1b2434141358302)) (q (w 0xf9e314838282c7 0x1941c4861107b1 0x39641d1836507ce 0x604111830d026a) (w 0x45c1bf4065861e 0x2fea09ac2c50ee6 0xc240f743d981fa 0x4d41b280cf07b2)))) (q (q (q (w 0x1941878181061a 0x17c400941358446 0x194162830f026a 0x22e40218830826b) (w 0x19140f74309819e 0xd9406783d90612 0x45c73481628613 0x4d41848d350d56)) (q (w 0xc3c0c08223061a 0xc5208bc065058a 0xb1408b83a30752 0x3ada032c30f00ca) (w 0x45e5708db50312 0x4d67d68e970a25 0x4d409480690131 0x6040be82b50072))) (q (q (w 0x2bac23980a280d3 0x17e02f81290276 0x6047fe812f0db1 0x1a402f82930446) (w 0x6041628223079a 0xfac2c5405f8312 0xc4402f80070526 0xb141e6836b0312)) (q (w 0x6040328225022e 0x9a02fc6cf0446 0x1d3a02fc05f00ca 0xecc3df40699b62) (w 0x29d44fa87c30b96 0xdfc16983210e6a 0x1784353885904ae 0x21cc709886b040a)))))) (q (q (q (q (q (w 0x1a400e82931e52 0xce4366886f0dda 0xf341b581a50122 0x45c0c0805f058a) (w 0x1b3c0328223044a 0x17c1d0874e80bf 0x1a462a83ae80d3 0x1a602f80650d9e)) (q (w 0x9a051c65512e1 0x1b3c3d3412f8312 0x8a40028de8826b 0x4d209dc5ff048e) (w 0x4be0348065025e 0xfb41f7843d0089 0x904114813b048e 0x6946f48005088a))) (q (q (w 0x9c0c480410592 0x604364822306d2 0x45c01381891d9a 0x194188812f0742) (w 0xa4c034805f0d9e 0x6243a740458d9a 0x1b3c03281570f4e 0x17c149860e80bf)) (q (w 0x71c42f4045808a 0x17e0058011002a 0x7cc58580f303dd 0x1a648684a680cb) (w 0x7cc585806100c9 0x59a032c0cf06ca 0x33c02f806500d2 0x3ce41d481810446)))) (q (q (q (w 0x22032c6cf008a 0xf607e8781007a 0x88c079806109b9 0x1a636780451e72) (w 0x1942014c0290a29 0x4f40238113116a 0xf403483c11616 0x3ce411181810756)) (q (w 0x59c03286cf008a 0x1b3c0228f390302 0x151407e8dcc807b 0x4fc21c8514808f) (w 0x129c2a2804700d2 0x17c79c82230302 0xf601e86cf008a 0x11e004800f09b9))) (q (q (w 0x1a611180fd00d1 0x12411e8fdb0831 0x1a40a285150872 0x11479c82230302) (w 0x6040a280290d9e 0x362a014c0690446 0x74024c045082a 0x33c18e8d8a819f)) (q (w 0xacc00e802901a2 0x11c1d58181079a 0x3ce4032803d0196 0x33e11186cf008a) (w 0x44e26e86110831 0x32c0328047019e 0x1141118f39007a 0x11420c40cf8d9e))))) (q (q (q (q (w 0x162409941178d9e 0x362c57984dd089e 0x45c72c83a31e72 0x1b3479c803d0196) (w 0x88c014812900d2 0x33c367804500be 0xae472c81168053 0x88c0678029003a)) (q (w 0xa636780451e72 0xa409c80490a29 0x44c0348223007a 0xda40238299003a) (w 0x3ce4111803d0196 0xf1c02286cf00ca 0x1ac09340498052 0x8847308251081a))) (q (q (w 0x1454024802f09ba 0x17c0d28181078e 0x4e41e0806901a2 0x32c0148369008e) (w 0x19479c8223007a 0x1a0a014c6cf008a 0xa201ec1e303c2 0xa60c0822314a2)) (q (w 0x1bf425385450651 0xa412c868d1086 0x116149835b0016 0x1dca023c27711e9) (w 0x12614c829b0476 0xca400680f30281 0xbac4bc405f8052 0x27c11e804a80cb)))) (q (q (q (w 0x14d400e404b8136 0x1ae7e7887480d3 0x1d8c00b81911109 0x26e619801c802f) (w 0x24940dd816b16b9 0x28ac0c285410b42 0xa40c084ff0316 0x32e533891a813f)) (q (w 0x592025c0670095 0x3cc27640cf90a6 0x45e161801c8227 0x1d84097c5791085) (w 0x306401483290306 0x3e607c87aa8267 0x962099c7610266 0x4be0998029025e))) (q (q (w 0x17c7d9884b03e9 0x4bc02386a70d5a 0x11401481330ec2 0x10c36e8d1280bf) (w 0x2ee430e84a703ea 0x1140c084d51086 0x4dc5158c630652 0xa403286a30052)) (q (w 0x15047568092825f 0x18dc18b81ee8127 0x604033809302ba 0x19e0978541008a) (w 0x19c1c48ead03dd 0x17c0228181074a 0x217a033c12f0a82 0xb8401940938982)))))))) (q (q (q (q (q (q (w 0x19c04981ef01e6 0x17c02280290302 0x6ea019c12f0a82 0x168409f80370086) (w 0x144c25980bf0172 0xa40c080f30a76 0x150427f892500be 0x29a42bf832c806f)) (q (w 0x13fc492803703da 0xcc0978541008a 0x249401b81ea8067 0x150402284ff0066) (w 0x70c00b4033825e 0x6042a08033030a 0x5e09780450052 0xce28986a309b1))) (q (q (w 0x12c401980bd09ed 0x5c0d880290306 0x6344424033825e 0x167402540378ec6) (w 0xdc019853d050e 0x68c0c1818b0362 0x1140148181002e 0x1bf40674017825e)) (q (w 0xce02e80110a6e 0x16840b284f10965 0x16645e340378af2 0x17401980370a22) (w 0x5c008818b0302 0x4bc014811b0306 0x8ac0b685fa808b 0x37c402285a1095e)))) (q (q (q (w 0x62c02e8033006e 0x4bc0c0811b0306 0x216c00b800d0022 0x34425940458052) (w 0x12e00884bb0b42 0x12c2cc8cb10375 0x5c008818100ba 0x962025c12f0a82)) (q (w 0x1140d8804b0526 0x1fba033c12f0052 0xa4033885b1f7e 0x1a940e489148127) (w 0x166406883f502ca 0x2474049809f04ce 0x6c403381850d96 0x4bc0148181008a))) (q (q (w 0x5a022c0170022 0x12c4004067860e 0x21d425881910362 0x114097802900d6) (w 0x3468e8838808b 0x17c2198ca51086 0xa40c58541002e 0x49a02fc12f0b32)) (q (w 0x1b2c25f805f1dfe 0x4bc2cc801100ce 0x62c2a0843b002e 0x17e09780290302) (w 0xcc02e803709ed 0x440c0805f0096 0x96200bc12f002e 0xa402280170d46))))) (q (q (q (q (w 0x114c1c240179832 0x78c3b083be8067 0x19541488728806f 0x1134750859f1fb6) (w 0x162c78586d300e2 0x3c3a014c029126a 0x167c40f83cd0336 0x3c2c36980710052)) (q (w 0xa60c089350b16 0x113414b8b911d41 0x162c78580f5078e 0x3ec2014c9350052) (w 0x24547d98fb712d2 0xa62c28029008b 0x18a2022c5850089 0x3cac30887f9044a))) (q (q (w 0x21b405181930746 0x262025c5851832 0xe0c7ea803904ea 0x28c0c983a30ff2) (w 0xa40c0858510da 0x3c2c07a804b0f5e 0x5ec49a80450b16 0x2c3c42340298302)) (q (w 0x207c0c7819b10da 0xbca014c0450052 0x12e4b180458a42 0x2dfa02ec3751e15) (w 0x1354183853901fa 0x17e49a80710e82 0x747ee859f052d 0x1b4c02f84cb01fa)))) (q (q (q (w 0x21b449a80710f56 0x17e3968f0b14de 0xae47ed404b8096 0x9e402a8ea104ca) (w 0xe8c171838302d2 0x211c78581c1157a 0x267c2b4872d0ae6 0x1e0c5418c8280ab)) (q (w 0x3ac014804b0b1a 0x694470805f12c6 0x12e02a8a6f10da 0x26742ec89e51331) (w 0xffc4a886c90912 0x3caa033c3fb126a 0x11743fc8f21012e 0x11f403b899f0b06))) (q (q (w 0x16145dc80670806 0x130c3c389c90096 0xf8426f86d70eb2 0xc3b884c709c6) (w 0x1414010889b009e 0x1c1c61a80b30e5a 0x1e0c54185030f1e 0x3ac02a80290b1a)) (q (w 0x29bc43681a511c2 0x1c2025c05f12c6 0x21c20182051df2 0x131c1f0804b003a) (w 0x1b5c00187590ee2 0x141402780210166 0x1ce45418c350a06 0x16343c787830e0e)))))) (q (q (q (q (q (w 0x258c07580291136 0x21b40d288e100be 0x11402a872d14de 0x207a001c05f12c6) (w 0x40c2010c00305f6 0xb4c4cc83230e62 0xd1c01480710d9a 0x2384001881f133a)) (q (w 0x258c0718045834a 0x84001881f11c2 0x12e0d2830712a2 0x1cb402280d70db1) (w 0x12c18389510042 0x35c3d5404b8d92 0x155c396804500ab 0x254401080030b0a))) (q (q (w 0x116364804b060e 0x1f0c34e86b31641 0xc8c39b8a7514ae 0xa44b180e3133e) (w 0x2384001881f068e 0x12e03882d3034a 0x1ebc02584d50851 0x11401087c10846)) (q (w 0x17e39686c9133a 0x1ebc02584b70c05 0x1b3407a858b0b3e 0x2674038872d00be) (w 0x24d401080450d92 0x11639c83228043 0x1bd437480a90d81 0xc8c39b804f0102)))) (q (q (q (w 0x23f455e82d307aa 0x226c43680dd00ba 0xd1c010801d0052 0x267429981a511c2) (w 0x211c001881f0d92 0x1eaa010c847161e 0x35c07189630e5a 0xc40f81a511c2)) (q (w 0x118c1f285b68097 0x1a4c06380c50862 0x16442c68d991642 0x295c3e181210246) (w 0xc8c39b8a750dea 0xd1c038872d05a6 0x84025805d8a66 0xc40f86c9133a))) (q (q (w 0x25f401481a511c2 0x86127801c8007 0x72014cdbb0039 0xb4c204404b8faa) (w 0x17e102874b064e 0x72033c3e31795 0x1ad405a406b843a 0x24e1a88c450156)) (q (w 0x1e1a04bc4370039 0x1143bf40998b8a 0x1ce42568322808b 0x140a04fc78f0f06) (w 0x27243728a7f015e 0x2be098801c8147 0x19d205cc3410645 0x7205fcca90ede))))) (q (q (q (q (w 0xd9c68240c59bda 0x1e4c12d84bc818f 0x46e3c3869c819f 0x1e5a090c0eb1589) (w 0x19fa091c5a70ce6 0x4be29787ab1116 0x32f4097841b0839 0x14bc10d827d2022)) (q (w 0x3ac3d58022825f 0x1b2c4bc413181ae 0x4d60ee8d4e8267 0x4de28c85c31f09) (w 0x4e6283822d0efd 0x7209dcbe90039 0x203a09ec0870112 0x15bc2c741418582))) (q (q (w 0x1be40f4415d891e 0x5741a486e302c7 0x5bc097813a82cb 0x31142e2811a8277) (w 0x4ec466870d0242 0x13e40118f85120a 0x23d448188ef0ec2 0x4c404c84a48237)) (q (w 0xa3c466870d0046 0x12545fe801d0112 0x240c47a811b11fe 0x4bc7f9411b8ec2) (w 0xde461a413b8ec2 0x59e3a18701086a 0x2b140b5c3430b8a 0x8c09d81211cbe)))) (q (w 0x46c3b086af09f2 0x4ec3b0813c8277 0xd0c04f903082db 0x397c2908ac5190e) (w 0x5b41df80230242 0x46c3b0852f0276 0x13f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,68623768606604394096035633998932336674),(1,128655813328993),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,1761313),(13,3189387694263515032369334541536068716932046870),(14,1425454),(15,71946777681974601931646337049015083037),(16,102815948431406),(17,1753174),(18,1058469619772547207),(19,1277980),(20,12550774830),(21,1058472920454586482),(25,7932942218294585385098),(26,12215115830),(27,7932937721291155259526),(30,74960558963535814675447922),(31,102816619053134),(34,1544765462205054998),(35,8265006138415519318049),(36,101716906598566),(37,1121523314097201198),(38,927841582420713503),(40,279803768576604373966018437152),(41,1695927),(42,14429339671),(45,64682106605837034050551825),(46,4746383458970722347661785047441430),(47,7261870192064704909931283600498710),(48,869281600038428811),(49,1080982120619196528),(50,1008911880251473953),(51,155185875094005305429377127048888541528096),(52,132502560841774),(53,9150666051479267237934),(54,14161666199),(55,102816619135090),(56,1917106),(57,129207046365298),(62,2039994),(68,74962256311735307723989106),(69,8523391175782854901954),(70,510068776465049429567603081233),(71,8671010159969348993138),(72,12214255649),(73,309521583406453126157295681561),(74,118209714733110),(75,15772114990),(76,106696226521751309313826838),(77,132502292406318),(79,2765612308428705099836079929755639216448208927),(81,1042382087327481035551121268758),(83,8855274878243026100282),(84,708186330525489717430808944659),(85,4464548965583463874585),(87,8855495628299160141870),(88,1013431426757615810),(90,36574286124867380379582496),(91,6774587281134563385326454354542662),(92,11437274089915626496022),(95,6936866365004220860874691359342662),(96,1080993118353334442),(97,9150580471538992431218),(98,1058470170803527726),(99,75263602079690012673384598),(100,15089702383366206349318),(101,9150449838560012861473),(102,71032915230473305065775218),(103,9150427329907322306680),(106,38386042735230309766337391595998986354),(108,185598013654675505841808452936069081014456590346199067),(111,1597626),(114,1008893188419813409),(116,59822521789457141373682874577469112358),(119,87421443268753),(122,1917109),(124,118208171548786),(128,128655746875456),(130,8670987630975894544551),(131,13208927198905067429958),(136,128655343878160),(137,8486470661086244921458),(139,132503030603822),(141,2765612308428705099836079929674566726104383519),(142,2765619115073187683853327991137435515696070770),(143,11806479223652350337056),(144,837769592087765015),(145,34458297014635613919461382),(146,123707273224246),(147,116561924391106),(148,977399330331181209),(149,1121499123834839191),(150,9150666051477992169518),(151,5030634339837465044396727625703538),(152,62675854024727),(153,16174252128),(154,571996610391686217032166097030),(155,74961924220789191112073274),(156,1764772678842738301465904967573526),(157,2765620475870267221688959425295179089614995487),(158,614090803705735640870824828959),(160,846809020918896792027456340023),(161,1008922878858068124),(165,8633940996796946661425),(169,1053929734247956618),(171,12483526684),(172,129206509002866),(174,12987070831176561827872),(175,72845455256526777952116872),(177,8276094665860160089348510792810521),(178,3925101312742167678799194081404364583195639833),(179,1039906206215789008688324542495),(181,38383912832128113174204519543524810774),(184,240186967199489090452979965979),(186,106113543618705),(187,869296444452053131),(197,864778000075456545),(203,547234484875516184432147161114),(204,128655343976476),(206,9187564043223227007144),(207,1523813),(210,1581239),(215,11843246592869737431062),(216,123709487775768),(222,9150598470542459920441),(226,972895730905170071),(228,1080993116742328459),(230,9150643533480057020530),(231,842274297670320242),(232,1062978719843836079),(236,34456525915544701768908806),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(242,15938383244286520385567),(243,113643491678320666228826199),(244,1010265462141132823407404638240),(251,13023964330318157512736),(252,36573843362474465589395478),(253,8301746485477669019678),(254,98967791960232),(256,1080993118689026162),(257,1040455772629491847),(260,7261830577983853547571568783458310),(261,9150449851754554531870),(262,1035928528602734689),(265,118211393200263),(268,1117024664487215299),(270,9150666051479267565703),(274,869298093518168209),(275,9187514494833447780466),(278,130869429999517199419834399),(279,29233222134314316329594321042099601097795785900042),(280,2373319253934111589751169952874530),(281,1121523315238363330),(287,71032915266509249380204658),(288,8855495628299160346738),(289,71032952232041246404968562),(290,136355549880457),(294,708166387603330048300157231130),(297,129204361732241),(300,864778000343646241),(303,129758144094347),(305,8707921672960638042284),(306,1053937981860438154),(307,1013426478418354370),(310,10994750418568285085706),(311,8855301933377975492641),(313,5800912757965985043332850650333190),(317,511804786755282129721090455014657052999714),(319,128656685260831),(320,1058472919313989746),(321,10201489432),(323,1013429227600052418),(324,128658296512614),(326,401447),(329,1761395),(330,72844680538322124993282214),(336,41210936217151951820151936521968410656),(338,9150666051479267893455),(341,136355885236413),(342,9150296712868308394014),(344,8523418198480667705551),(347,1085466478256726191),(350,1085494517682487497),(352,12618117929805699014681),(355,6862900449929494741025),(357,1012665177679242374300905603106),(358,557138005042184794979787841566),(359,299610809352780439751368302624),(360,15704719384),(362,87421711728785),(363,309519768837001462063827255318),(364,11289920815357093109778),(365,15436562534),(366,15705161806),(367,100617462112370),(369,102816485367922),(370,99517816004722),(371,111229809345525637985206319),(372,102816619585650),(374,102816350888050),(375,837769598330101906),(376,968389930576674995),(378,1396198901304148006),(379,15100797081),(382,608052477799702617),(383,12323339334091253866566),(384,1053968770467029063),(385,74960558977053760920043654),(386,12550840490),(387,1695883),(389,121510330515570),(393,36574175471421784959795225),(397,131956429291706),(404,1008911880251703329),(405,842269348190101534),(408,94018043199622),(414,123617129618052973334986786),(418,11409891374),(421,136354610208882),(422,927825095786094616),(423,34155991687204313848086545),(425,1080972771884539985),(426,770195809891303502),(427,6937178365188563638535128731017271),(428,5030498141343689653481935330533408),(430,8855495607955443761286),(431,131957167349899),(432,107213860454534),(438,963881383549689971),(439,1008889883777048600),(440,124258908258418),(441,15705047104),(453,123705662242846),(455,581890458266291085233161035922),(456,105565599793213),(458,53199119357155449502834823),(461,1008911879848075288),(462,2515266397298923014271456770277404),(463,124259243802738),(470,106390084357094681826557981),(472,1364706691409035286),(474,1121523315976298665),(475,118209782210674),(479,1017931725769457778),(481,118761685704851),(484,8301967166263362986119),(485,136904366006386),(487,7600932343567262761094),(488,68010194893609404044935313),(489,968361341193633916),(491,69520835506141546326384679),(500,8486430102296889712670),(504,1013429226861772953),(507,9150643533480191475826),(508,1121515618656944322),(510,3579060206902842753046),(512,71032730740488179071107150),(514,129208052834443),(519,1364621477110136854),(520,1058470171139063982),(521,995408228329332872),(524,1008908581716754465),(525,1085494518957334663),(527,8265105228602035347534),(528,69823804979456633566838958),(529,136354609651826),(531,886437612163849164542370693178),(532,9150602992287317287026),(533,13577312602188029632529),(534,96718677764131256539545629),(538,11806461178467179749408),(541,1013428677374115997),(543,8855365002463449587776),(544,103367622153040725921095702),(545,1035919732711039073),(548,132505044304017),(555,1017931725500735602),(556,71946777681972486200700469567958466566),(558,128656954998922),(559,7261716728910819203424703360581662),(560,257522661221303457866307723295),(562,11437526309087280939033),(564,10671595673),(566,129207784546474),(567,121510599205058),(571,1917111),(573,1080969473349263407),(575,15101190349),(577,8892389116448459055298),(584,13577366650333038239821),(588,1008913531800780833),(589,15200626076826045120544),(590,1085494518957334697),(592,9150643533478043730034),(593,13023694082454073901085),(594,12987052816778589241376),(595,121509458231453),(601,1013426478418247825),(602,1916979),(610,19647258430245742634549270),(611,1522279351851835410),(612,129206509035667),(614,1058472368484507787),(615,14295916658),(616,118210050646062),(617,824254950284402785),(618,14430134386),(621,14161174642),(624,103375628089502813068115986),(626,129205167079563),(631,1053965470992179231),(634,1053960524130238578),(635,15101214877),(637,8154420235271450837128),(638,73752592536779443454320793),(644,1017927327789998195),(646,134704470073458),(658,134155586650226),(661,134154512908402),(663,129208120270962),(664,1121515617918664857),(668,7158178972145177116786),(671,15705333875),(676,118211392749703),(679,14027407560),(680,124808731189362),(681,102816619348082),(682,9150296712869919252510),(684,103366643572850),(685,134704335839346),(687,136905641074802),(690,14430060658),(693,15436898419),(703,8670983131222074540166),(704,13893189826),(707,127008760848519),(709,15705063571),(713,129205234262191),(715,34155733468823776722993184),(722,299615645461932311582196629529),(723,194621209395299),(724,15168348274),(725,1117015867454570701),(726,1117016966630621298),(727,1058448729051324530),(728,1117005966950203439),(732,869293696008708231),(733,128653464829999),(734,1117015867252506713),(735,581901641937062285611019812978),(737,127008090284239),(738,127247965455200005283831830),(742,842273746773524594),(744,15638126706),(746,56524034345510701504708722),(747,1013431426220679362),(750,121510599155912),(758,810744701695393960),(759,963870386419859479),(761,71032915262005098922950770),(762,1117024664621293736),(765,7600923336368410181665),(766,12618009843414642122777),(772,16926990841650492131721238),(773,16107331696),(774,1117021365885132914),(775,106115422920818),(779,995413729243398294),(783,871584749322576784880501506073),(785,9150422813657874776121),(787,124257096065138),(788,98967590625448),(789,1117015867252736089),(790,118208171499634),(791,1040450825364340943),(792,824242854582894622),(793,131957301805228),(796,93696215596118192817561625),(797,26296202859679909463449626),(798,581901340000759790732437897330),(799,972895731106128019),(800,14942407690241203429452),(803,1058473471284658290),(807,1823976541990764550),(808,13557629085),(811,4464630027627306311705),(813,299615645461810701747874029590),(814,124259109585010),(815,118761685827698),(816,67797767440828522424378891775988981789),(817,13557194866),(819,14765154418),(820,846779546028277874),(821,124259243827314),(822,1121520564580032626),(824,8523368657785053610098),(825,1841990940500246534),(828,842273197621600371),(829,123709890822338),(830,1017931725836279922),(834,1080987069696835665),(835,71032952232058840738758770),(836,8670834508588027052188),(837,7158183480145334026354),(838,118761685311602),(839,1837523629186318408),(842,134155586953330),(844,279794095989347741577211330592),(845,1099002566443196530),(846,12987052816778924843040),(847,1121499123901980838),(855,16644595826),(863,118208976740466),(864,17530678889124769464139782),(865,1769969634775760968),(874,8486466158039662125223),(876,118761685434482),(877,15089589791726120427526),(879,14942425704640249831496),(880,411077715827796721407849408258558233034758),(881,15089887040847405711394),(882,3449143),(883,3023169),(884,3514655),(885,3547439),(886,1008893188419584033),(887,23878424912840908148531218),(888,8671010165468115255410),(889,3449113),(890,3514649),(891,3547417),(893,11812519982),(895,3383583),(898,9150593972440189042721),(899,3547423),(900,1121498023584948377),(901,1017916332539568242),(902,9150449853955188408377),(903,15052993577442018517068),(904,1058448729051390066),(905,128655746375744),(910,3350827),(911,19647258394225192691089440),(918,1917043),(919,124257364500594),(924,3547447),(925,1058472919582457970),(932,3547457),(933,108202661326189092844003375),(934,131957167767754),(935,12483543070),(936,1058459724906233920),(942,2908499),(943,15772287183),(944,1523827),(945,711649014735487006),(947,102816418226315),(949,15772278923),(950,11437373169657520209951),(953,98967926169768),(955,954878033860771985),(956,98967590600871),(958,3514711),(960,869296444452053127),(962,1080993116742639730),(965,3023201),(968,1040448076048253073),(972,3732409073848838952774638649884808),(973,1085496717980688557),(974,31435871654542306642878486),(977,9150666051479267565734),(978,15772385487),(979,15033909344),(981,14429634674),(982,74961555222844126186856562),(986,113812339679296),(987,100616052662425),(990,1035946125621125267),(992,15705358563),(994,36574286124867380446691360),(995,15772278978),(996,9150458839161258426482),(998,569514684613642303519270297682),(999,87421443252359),(1001,222109000089699),(1003,15772426445),(1006,120960709116018),(1007,103366643867762),(1008,1302551),(1009,1117016964818444402),(1010,116009685213322),(1015,7600923336367873310753),(1017,65288156192370657376477319),(1023,9187518998432672481474),(1027,1042382087290659613793833115686),(1028,107214867447922),(1035,1117005965338992671),(1037,70729318626425203118358642),(1041,102816619511922),(1044,1058472920119394418),(1046,6752183951195412414550),(1047,1058473471284396146),(1050,1058448728984215667),(1052,842273197286113395),(1053,1121514514984001650),(1056,117661301358707),(1057,14765711474),(1058,102266796138550),(1062,1013428123927109746),(1066,950359589014364275),(1084,10671562899),(1088,837749804301860922),(1090,864771402066083904),(1096,26296534923593984359268377),(1098,1008886590141939808),(1099,127008760914055),(1104,927841589400092719),(1106,1116998272919207993),(1107,8486470661088258408595),(1109,98967590600828),(1122,14429708423),(1124,1035927981598785670),(1131,7600716163088030679087),(1145,8265105217604838694970),(1148,55315034689386229911437448),(1176,1053945129088696458),(1197,927847086018789423),(1198,927825089276403736),(1199,130302598029450),(1200,128656686112915),(1202,132505043869767),(1203,113262181204015),(1204,10671562897),(1226,9150621011629736509529),(1239,100617059377297),(1243,1058470169796796589),(1245,3383655),(1247,12618036865563303231567),(1251,9150621011627119288416),(1252,3449209),(1253,9150593972441799458873),(1258,1058470170803527819),(1262,29319698112917294823981078),(1267,13577312604388730871887),(1268,4464580488031405129753),(1269,127243907148985244444270679),(1270,1058469621786099919),(1271,36573843430029008950460454),(1274,3481959),(1276,129207381934287),(1279,118211393175687),(1282,11437274089914821189654),(1283,1040455772226789511),(1289,11142297321521979711530),(1291,13893156945),(1292,824246153520488583),(1294,11806425149669892284448),(1295,96767157788718),(1297,87971601784967),(1299,26297162157928486757777430),(1301,1008911880251637793),(1306,14429905055),(1307,11437526296992653131814),(1314,1080977170870698031),(1315,36574175493949131160223792),(1318,111225344855148633803726895),(1323,3514721),(1325,1445708812874547232),(1326,3481935),(1328,3514703),(1329,29319845686869884500394006),(1330,11806461196059701379097),(1332,80273610948732),(1335,12953313433),(1336,1695939),(1338,3383607),(1339,36574286084320138514333728),(1340,2629943),(1341,19647073926779507122053142),(1342,2810167),(1343,3449175),(1344,26599578080260235488083990),(1345,3383639),(1349,7600770207383070752815),(1356,87971601784979),(1359,29319845722916825407553568),(1360,1035941176475836487),(1368,3383631),(1372,7121285486749087408273),(1373,15704965174),(1374,106115422896285),(1378,12483739702),(1380,1053928081825734717),(1382,13208413754460270542886),(1389,3481969),(1394,127007553347719),(1396,11806208971939372072977),(1404,1544801199621603384),(1405,15772385485),(1410,13872496542762679066649),(1411,1400686012351053880),(1414,9150639008432972570679),(1415,12953313437),(1416,114363102060679),(1417,123158994174108),(1421,279807093454708262015361998880),(1422,13893214406),(1423,12886425664),(1425,14429708435),(1426,129207046365319),(1427,12282224787),(1428,13208332681418425950255),(1429,846820506821127387566534443087),(1430,114363102470279),(1432,15772278982),(1436,14430060691),(1437,279794095952431733781381193750),(1438,19647258430258388293386262),(1443,132505044328583),(1444,195),(1448,8486213926217247629345),(1449,15100797075),(1450,96722920708922994317451296),(1451,279803768724178326555694850080),(1452,11208482951),(1453,972895730905194646),(1455,864770298594459695),(1457,13577366650333239574576),(1458,3449191),(1460,34156139261156903793066016),(1462,129207717478605),(1471,968389382498336903),(1472,927827294809350172),(1475,1080993118353596618),(1476,864740062561566745),(1483,106115422855338),(1484,15100797073),(1486,12483493912),(1494,129206576603334),(1496,12986944727638752886809),(1497,118211594494102),(1498,19647110851799450076315670),(1500,1720525),(1501,10551929440923711389721),(1506,36573843362462369485094944),(1507,7674741838960152158348),(1509,29319698144468883111936022),(1512,1040449725517127830),(1513,1013413832088191132),(1517,10671595665),(1518,118208171548817),(1521,1116978477548707933),(1522,26599578080272879938953242),(1524,927843788423381039),(1526,12987052816778052313120),(1527,118211593429015),(1529,109413152407687),(1537,136355885252797),(1539,131957100331120),(1545,136355549470817),(1546,4612122915974116999197),(1547,96718234826095207838384153),(1548,1302561),(1554,11843201539279130247199),(1557,7674768860558251925640),(1558,240186664156269352916145717279),(1561,132502896558225),(1562,10551929453568162258970),(1565,13208413754460270772294),(1566,129205569806509),(1567,7452921503326864146454),(1569,116010826260627),(1570,37783396393906147640672288),(1572,2398324453952576544793),(1576,12953313425),(1577,15100797085),(1584,29319845722928921377816598),(1586,129207381934285),(1591,1932165742687092768),(1592,123617277192009961460531234),(1593,8670987639222433071242),(1597,299615645461891771489036132384),(1603,16107651184),(1604,12618009843415447429145),(1611,34155991687204313848217632),(1612,827042477460455760500823244872),(1613,11806353092076122865689),(1615,824258249557745814),(1622,15772385419),(1625,8560329705972183711912),(1626,132506923581645),(1628,100957481266335730660638790),(1630,127008761258150),(1639,1121530463204868153),(1640,131957167767759),(1641,129207784317098),(1645,972895730502393991),(1650,299615645461932312131952443417),(1653,3579060207452397232153),(1657,75263602025646816876478609),(1658,1040445877025063113),(1669,711654512695975969),(1675,571996609764109550677930729494),(1682,1121496924475826326),(1684,8486470663288824971398),(1694,55616823422429918951276689),(1695,873794544776331398),(1696,8523413684433464967302),(1697,11806208973588706598929),(1699,67707557569739948162424879),(1701,131957301944492),(1706,888878731603387024313852297264),(1708,11031603344631304355874),(1713,1008919575893114927),(1715,1080993118353318058),(1720,963870386017198219),(1721,56221802931155386057760826),(1722,111225787599529899735916561),(1726,8486511180284925698087),(1731,1080977169931173935),(1732,86871082917935),(1733,113260302041135),(1736,1008919576832639023),(1737,12617969311018801094687),(1741,1085496717980573866),(1743,8855365002462174257199),(1745,927847086958313519),(1747,108202698242195238399959087),(1753,127004197232670),(1754,810742502202261534),(1759,8523413693231168536710),(1768,1080977166776803345),(1773,927843787483856943),(1778,873796744672002182),(1779,8486321976872633163830),(1780,53199082463666751790989448),(1781,96768768680071),(1784,65289927304997658451706002),(1785,127005405601927),(1787,932341339932147846),(1789,1085496717980590253),(1790,12483428368),(1791,12987016787981905813536),(1800,129204428857483),(1801,1058472916629209118),(1802,15637799081),(1803,255044967790932805512935505942),(1809,129207717453969),(1813,16108044400),(1815,1035941172315086919),(1818,70730646913613844503167147),(1819,9150666051479267508390),(1821,1117019159747502185),(1824,113643491624268673533354039),(1827,9150639029324163661929),(1839,16643981371),(1843,16644522104),(1845,113262180294687),(1848,12282224775),(1852,7158160953350030549130),(1853,15772303499),(1858,79173159346223),(1859,113259362353199),(1865,7121285486748886106257),(1869,873798944500736138),(1871,129206576603207),(1873,9150512907648506642489),(1874,13825065019),(1876,8486430115490425069607),(1877,702645114417717281),(1879,15436873824),(1881,13825949774),(1884,128652525150224),(1885,7896044219949998620695),(1886,1008893188151312417),(1891,11437373169657520111647),(1893,8117436690524915531921),(1894,15705309280),(1896,945838393240854617),(1900,15704653840),(1903,702640712008982556),(1905,9150512868060786516039),(1906,15033327712),(1910,11806425149670160719904),(1912,10671562887),(1913,9187311809207024689182),(1917,8265069192108837552161),(1923,747805852612901954708832616486),(1925,1917114),(1929,1035907085978165295),(1931,128656686399566),(1932,931005871798895159290219675704),(1933,136355146842232),(1934,13577312604388730609711),(1936,15704998013),(1937,12483125306),(1939,128655344189494),(1940,15704768542),(1941,106115422830749),(1942,102266662387880),(1947,86871083286607),(1949,1058457524204880006),(1955,7158178974346951868550),(1961,927827291655610446),(1962,963853891463290969),(1965,927847080649941023),(1967,16107069552),(1970,16643981427),(1973,127007485648977),(1974,129207784300683),(1976,12013789331),(1983,1035941174596911151),(1984,136351925076083),(1985,279803768576640410460558196758),(1986,9150593984536695742522),(1987,68008940267284168001929247),(1988,128657894359136),(1992,614090803558139176332473483398),(1994,16644915320),(1995,100615985537177),(2001,8486466157489234174016),(2012,7932973748439779303562),(2013,571996609764109550677863374870),(2017,12953026672),(2019,11806425149670160793647),(2021,96723215973969593341706272),(2024,8486322008206566809616),(2028,15827815375333176762400),(2030,7158178969948368552070),(2033,8855473083357954695207),(2034,121508719747229),(2039,11812552750),(2041,11677589535),(2054,1013423726417600647),(2057,7932964730244871307328),(2058,7084401003052076974236),(2060,1400667868462891030),(2065,7084369463005371957271),(2069,34154552728566677006180377),(2072,12987016787981637378080),(2073,12986944724889504055321),(2074,1053955573173870730),(2076,129205167079470),(2079,11142342363015744405542),(2080,279807093454649707523289243680),(2090,128652659474566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575936 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c42e281670045 0x4f446c89cb077e 0x46c04f89770276 0x7204fc7610a5e) (w 0x1744417411b825e 0x14bc3d5839f065e 0x27e04f8eb2825f 0x54200413b80a6)) (q (w 0x11f42418b2507be 0xe4209ec30708aa 0xb3c47441678ca2 0x1e942b481670d46) (w 0x115415e813d0046 0x4f67c0809f0276 0x8c4bc80eb05ad 0x23644e5848302cf))) (q (q (w 0x27c09e88f51252 0xf7c045413d8276 0x3ac051408b854a 0x148434e8787108a) (w 0x11542b4808b0046 0x22c0b340a38f4a 0x23d446c89cb0f4a 0x4ec09e8f810146)) (q (w 0xd52045c09f08aa 0x1cec208820302b2 0x1154183808b0a5e 0x22e58f809f08fa) (w 0x15741fb409f8d96 0x28e2978575170e 0x38dc08e81f104c5 0x114410f8281197a)))) (q (q (q (w 0x189c0978c7306ba 0x32b4044c0890a5e 0x22c5a4809f0146 0x14bc2d4409f8ec2) (w 0x4be2e28742823b 0x14640f2413b886a 0xe447c385a1045a 0x1dc3f384b30276)) (q (w 0x23c448188cd0e1a 0x2b141a1813a827b 0x49209dce5f0722 0x4f472f813b02d6) (w 0x1b2c1fb84c30146 0xefc0118121023a 0x2d243b0809f0a5e 0x175c67a409f8116))) (q (q (w 0x27c22a87a50cf6 0x22e58f808b1692 0x5bc02386a700c9 0x6446fe40478116) (w 0x1f5c2df409f8116 0x47404f84b30b42 0x9c2bc80170302 0x22c0c380471692)) (q (w 0x133c133409f8ec2 0x1d8404f89f90ebe 0x11c5a480270af2 0x11e58f808b030e) (w 0x22e2d985b513cd 0x2fb4347852903d1 0x78c1cf409f82ba 0x40fc44f412183c2))))) (q (q (q (q (w 0x2c4338413b83aa 0x3c2a09ec5750aee 0x1e8c00e4159808e 0x5ae02d880082cf) (w 0x8320b6c4d30669 0x12540b8417d821a 0x5f43d541718a42 0x7fc12388aa82fb)) (q (w 0x57c47c83390bbe 0x6fc1dc85c90b9e 0x209c3a489bb01f6 0xec3c78783053a) (w 0x1a7454f80ab0972 0x82201dc569094e 0x1dec2f489f5010e 0x158426189bf0f9a))) (q (q (w 0x1e5c38a85a70076 0x3243278aa11bfa 0x6417e802300b6 0x1ab45a4820d02fa) (w 0xc7c1bc814f02a2 0x53442788a9132e 0x26ac09980531d66 0x199c6568a688077)) (q (w 0x743688579004a 0x213c7858eb3010e 0x1d840ac80530076 0x2cf201dc905029a) (w 0x26ac56283430262 0x24141bd83790076 0x134c024403b8ec2 0xb7c19b40c982da)))) (q (q (q (w 0x327a064c4d30192 0xddc304413385be 0x134c757414f898a 0x259c00e86cb1866) (w 0x14c759816f1e6e 0x7245e3865e82a3 0x166c2cc80ff08b6 0x210c694857f0162)) (q (w 0x57e01284d50f7a 0x41c2d1862714d1 0x4cc41341079876 0x1c1c0b98bbb01ae) (w 0x8c1ff81070f42 0x94c4d7815f1e5a 0x7436880251e6e 0x3acc0a889a5010e))) (q (q (w 0x1abc4cb89ab1e16 0x1d840ac816f00a6 0x15a442141078076 0x18ec01141519bfe) (w 0x3c9c1df82d30686 0x57e3e08f1b00e2 0x15f42c684a302ad 0x25e422887dd0ad2)) (q (w 0x1b6428c85410252 0x3ac06e8023104e 0x23a41a1814f01ae 0x57c48289ab128a) (w 0x1d840ac803b020e 0x43422d88808077 0x41e3d585650f7a 0x21c064c0c90039)))))) (q (q (q (q (q (w 0x8340498b9d01f6 0x23c448187a71f0a 0x14c79081070046 0x124432087d2821b) (w 0x2d9456d8505084e 0x23dc380870314fe 0x14aa0a7c8fb0bc2 0x29426d86ef01b2)) (q (w 0x18cc16f825f079e 0x37f44d782531e5a 0x943658c8700ee 0x23ec43f816f0d5e) (w 0x41c0118aa111e2 0x3fcc79087d700a6 0x296086805311e2 0x131206cc17d1205))) (q (q (w 0x35c07f83910c46 0x210c5b686170af2 0x3c8426a80d90f4e 0x5643b0803b014a) (w 0x35c4b380c881b3 0x5bc3d38f851502 0x14c0118aa11206 0x1b2c0a78c868193)) (q (w 0x2a8447886a502e6 0x94c6b940ff80a6 0x259c6fe801d0266 0x3fc06b8ebb00ee) (w 0x29406c80230192 0x240c790805311e2 0x5bc3b0803b02b2 0xda052c03b0d4e)))) (q (q (q (w 0x2aa01bc0fd0226 0xdc5ce83590d6a 0x15a4466890311ea 0x26ec36584268193) (w 0x197c21a83fb0e7e 0x3242bc80b10722 0x168c3e0845b00e6 0xefc3d585651086)) (q (w 0x23bc3b0803b02b2 0x2c605288cd1206 0x31143e286b5059d 0x240c47a8f850193) (w 0x2a8409c40d98046 0x15842b184c308aa 0x1dd207fc0eb0af2 0x2a8410384e10db6))) (q (q (w 0x1dfc53a87c71d8e 0x10d40a4801f0e7e 0x3c8407f83911066 0x2c401180eb01b2) (w 0x21fc47787610076 0x23340ac88fb1206 0x3c6200fc0a50e1a 0x1c0435a89c90d96)) (q (w 0x3640758c35098a 0x1c3400f80b10046 0x564052803b119a 0x49a00fc03b0d4e) (w 0x2c7a01dc12916b6 0x2ecc31e401f803e 0x146421d40a589aa 0x7c0ca8eae8163))))) (q (q (q (q (w 0x30ac1f840d982b2 0x7207fc0390876 0xce4024812508c2 0x4fc0a3850d01f6) (w 0x133c06884fd0fe6 0x178407f859d0966 0x32b42bf80391cce 0x3c2c5ce8c871d66)) (q (w 0x5c01181811bfa 0x9642bc86670d96 0x3645a482db0ec2 0x7c0c8818d02de) (w 0xf242bf404982b2 0xc1c7858b9d1bfa 0x2d242bc86670092 0x5bc3b0825901b2))) (q (q (w 0x7c0c681910302 0x1ecc00089ea803f 0x2c7a000c5210f62 0xabc1de401f803e) (w 0x29e05388f08093 0x7a024c33f0091 0x150c33840d180fa 0x225206cc3ed07de)) (q (w 0x14bc7b6821d0846 0xd7207fc6cd1d9a 0x41e7b6821d0846 0x4363668f0b0a5e) (w 0x3fca092c0031f11 0x3acc3b086af021a 0x78c09a41398d92 0x3c9c086808e826b)))) (q (q (q (w 0x1d8409c81a511a6 0x1ab4001413f8d92 0x1ab40478124829f 0x4962c287610272) (w 0x5663b086af0219 0x4dc61f84551e15 0x4e42c28159024a 0x49609f802301d6)) (q (w 0x4e407f808f1f11 0x3fe36781250ec2 0x18ba092c14f1f11 0x4de2e1884309e6) (w 0x1b243b0813901fe 0x11542908c3e81ff 0x3cc07e81348273 0x4d62d586f081e7))) (q (q (w 0x1e4209fc3df0431 0x3c2a0a7c561099e 0x2024364810d011e 0x1492047c761034a) (w 0x1f8c17283cd0632 0xa6412982110bda 0x436364852f057e 0x23e0478e6b0039)) (q (w 0x14bc40486c9020d 0x1d840d2808f024a 0x47465a8126811f 0x1b3404741078a5e) (w 0x53c2bd8790811f 0xb1c3b08be911de 0x23d40c987e702de 0x53e07f801d011e))))))) (q (q (q (q (q (q (w 0x3c2c708810d1101 0x1f9c0a782bf1be6 0x60404788f50326 0x23e367876101fe) (w 0x3aa2001c00312e1 0x2fcc46440ff810e 0xdc5ce410d8916 0xb6c6438e670b4a)) (q (w 0x1eac013895900c2 0x23c0b781a500e6 0x165c4ac403780fa 0x30fc09c84471c5e) (w 0x8c03e85bd1cce 0x8c07589a5011e 0x1a9c3558125006e 0x23c7574037829a))) (q (q (w 0x18401b8ac480c3 0x31bc3cf4037834a 0xfec09485c918ca 0x1b6428b8ed1173a) (w 0x399c26a80d701ba 0x65c4fc406180fa 0x5441fd8eb3175a 0x1bfc5b287831876)) (q (w 0x399c03081730e02 0x168c16d8c871c76 0x6941df84d507be 0x3aca0a6c07d011e) (w 0xb6c73384410272 0x29fc047802300fa 0x8c0758c350e02 0x2b140478eaf029a)))) (q (q (q (w 0x69435586a7006e 0x76c0914037824a 0x2cc436a82988247 0x1f4733414d88aa) (w 0x1a4c19e8764829f 0x29743e182711972 0x2a0c3218c6108ce 0x424a89e70ef6)) (q (w 0x14845508eb30a0a 0x38ec0a6819f05b6 0xafc0a78c871152 0x3ac303816f0832) (w 0x69404880170046 0x23c757808f00fa 0x53653887c68003 0x400e816f12ce))) (q (q (w 0x49401b86ab0d4e 0xbe40ec40378d9a 0x8140408327064a 0x168c030404f809e) (w 0x8c3b08061877e 0x23c47d88ef01d6 0xdc47a81a5119a 0x4e40398022824b)) (q (w 0x240c47a81250ec2 0x8a039c03700fa 0x233407581258526 0x8c03081a5006e) (w 0x69446688ef01d6 0x23ec47f85e111ea 0xdc03e8903011e 0x172c146864280c3))))) (q (q (q (q (w 0x1e242d189bb15b6 0x6940a883bf0f06 0x178403988f111ea 0x1f4481808f11f6) (w 0x3e1470b414f806e 0x1843b0814f0046 0x23d403988f1014e 0x23c47d88ff0bc2)) (q (w 0x3c2c01b807d1206 0x4a40e2803a80c3 0x5ca01dc127080e 0x1ce3838739009e) (w 0x79c35880010039 0x2b6c3e189e7010e 0x23c4220877b1506 0x23ec47f85e1029a))) (q (q (w 0x3ac03e8903011e 0x69446680170046 0xdc47a80610ec2 0x636786cd1e16) (w 0x5e201bc6c510e5 0x285c81940618992 0xffc04580b6811f 0x147c28d84951bfe)) (q (w 0x29e03c8fd08117 0x36006845b1081 0x1d3a05bc4d70c7d 0x1ce431c414f8002) (w 0x5ec0a741598efe 0x18e453e82c082bf 0xf6c1ef861a82db 0x5400580110662)))) (q (q (q (w 0x14642e18994802b 0x19e1ff806682df 0xb6c7338ce51739 0x5cc24f8dfc82e7) (w 0x53c0da81b9190e 0x38c04c417382be 0xd1c6e880230b22 0x37f466883bf0a66)) (q (w 0x6d40dc8e67173a 0x6940b98e130a5e 0x1b24000876102be 0x172000cf0b0f4e) (w 0x2cac40a409981c6 0x5bc315415f9912 0x6366800082df 0x5ce31c85e11041))) (q (q (w 0x720c1c1e31f21 0x83c00e418584ba 0x6461458264830f 0x720c9c25b0039) (w 0x84400e41978572 0x68e15d801c8337 0x31ca0ddc28b1965 0x34fc00e41bf8516)) (q (w 0x70e33c801c8383 0x720e2c28b1a81 0x37ec00e41c78b72 0x76670a801c8393) (w 0x720edcdeb0039 0xa2c20841dd893a 0x7967b6801c83c3 0x720f3c68b0039)))))) (q (q (q (q (q (w 0xed400e41e98cd2 0x7b6145893083d7 0x38d20f7c28b1035 0xa2c45341f18516) (w 0x7f60fe801c83eb 0x72101c5930039 0x26dc00e4207a02a 0x83e3b3801c8413)) (q (w 0x720e8c1d10039 0xa2c2104211852a 0x86e195801c8433 0x35210ec2b70039) (w 0x1a2400e40d58516 0x88620d801c843f 0x72111cfdd0039 0x37dc00e4229899a))) (q (q (w 0x8ee145823e8457 0x7211fc5090039 0x41400e40cd819a 0x91e1af801c820b) (w 0x72121c28b0485 0x33c00e4025804a 0x76086801c819f 0x2e005801106c1)) (q (w 0x2008c0170045 0x2b12000c14f1832 0x63678001034a 0x436000801f0e9d) (w 0x26440b98a7d06ad 0x288c54c81c0829f 0x5ce0c081a706de 0x2c7a0e0c0010da1)))) (q (q (q (w 0x23cc064424f8002 0x37c3e342518046 0x1eac08187c884a7 0x40e3b08015118a) (w 0x40a128c34304a1 0x2fbc59441038452 0x81453a89bb064a 0x27c1cc82ca84b7)) (q (w 0x1e0c21a83bd023e 0x168c081825b0e7e 0x241412883bf09aa 0xd0c086831f10fe) (w 0x3acc0cf8761049e 0x37f204fc2db04a6 0x1bec04d829d011a 0x145c7688d29005e))) (q (q (w 0xbe3b083d309aa 0x177c0d6895f0ca5 0x110c4f780a1013a 0x123408b809b03fe) (w 0x16c71780671bfa 0x8a401780230b7a 0x22a416d8eb30ec2 0x2f6c6fe402f8d4e)) (q (w 0x1cfc21a8ae90722 0xefc26a85a304b6 0x1d841a1831f0002 0x27654180be8137) (w 0xb3c53b873f09d2 0xe4205fc343086a 0x123c24980bf17b6 0x16c71780671bfa))))) (q (q (q (q (w 0xbc04d80230b7a 0xb6c04f86a71152 0x94c3b0819f1d66 0x704086831f0002) (w 0xbe3d3824f0686 0x5cc00580690931 0x35c16a400b8452 0x131a02dc343064a)) (q (w 0x169c07384e30eba 0x1d2c28285010d22 0x29d44fa877d0f86 0x16c033c7350e6e) (w 0x8143e38eb31542 0x37c16d81571bfa 0x6840d4800b0ec2 0xc7c290824f0686))) (q (q (w 0x70408680010c0e 0x399c3d3802f0022 0xbe7d181408017 0x16e160852715f1) (w 0x1d7c6fe848d069d 0x16a034c24f1c46 0x166c421405b87fe 0x3acc02d802302f6)) (q (w 0xbdc2f08b9d00d2 0x93c1a18761190e 0x43400582db0d96 0x2e733810d1832) (w 0x16e0638cf31b69 0x13f2005c07d0015 0x157c267854b0616 0x26e351891c80d3)))) (q (q (q (w 0x35c204fc4551081 0x18b406a40bf8366 0x31e297802b0f56 0x3340e687e51b7d) (w 0x7743e4862d0026 0x4e29781c90442 0x4c03584230305 0x3aca009c52f03ca)) (q (w 0x8c2908c8700a2 0x93c0f083430f4e 0x202400980c70a5e 0x11c3b08e13063e) (w 0x31e73380010016 0x6ec0f982ef0941 0x41c1fb85f709b6 0x2024009852f023a))) (q (q (w 0x33600080471c26 0xc7c0058761018e 0x49c3f28cbc818f 0x28c65681bf08a2) (w 0x31c08e80cd07ee 0x40238e130026 0xc7c00588090a5e 0x177c41740138ec2)) (q (w 0x8dc0dd40a383fe 0x31e2978245105e 0x4a066c2350ef1 0x11c3b08e131832) (w 0x2e03e800b0002 0x1d32009c4db06e1 0xfe4288404788b6 0x152420a821300da)))))))) (q (q (q (q (q (q (q (w 0x40e2a380b681ab 0x862005c00b1e15 0x1ffc2e183f30562 0x45e2a385c2820f) (w 0x15ec2a584cf09f9 0xd208ec7910abe 0x14c42b411f80a6 0x47c000801f0016)) (q (w 0x2c01a401f8016 0x7e03e801e80a7 0x47e26d87ad0ccd 0x5420a0c0010635) (w 0x3443a7417394ae 0x47c3e440d18002 0x404012c025048e 0x92080c0011212))) (q (q (w 0x3c8c47e4015802a 0x3443b08053002a 0x1b9c6a140258282 0x664723814b0856) (w 0x435681111e2e 0x2e640808025003e 0x1d84029801518a6 0x301a012c14101a2)) (q (w 0x2c01288e3002a 0x1b1c06887610282 0x14c06840158282 0x45cc895a804b) (w 0x7c6ed4053803e 0x7c7524101802a 0x5040688b990202 0x178421588008223)))) (q (q (q (w 0x7c3a28adb0b62 0x3bb41c68ede8297 0x3c4c00a86a70296 0x314c02981010222) (w 0x50400a80d11732 0x7c0a08b991b0e 0x50436380d1002a 0x14bc0238088802b)) (q (w 0x943b08f0b002a 0x5409f81410d8e 0x70200ac1410d8e 0x3aaa023c10d1732) (w 0x604629824f0f6e 0x54086800b0122 0x2e03e80470382 0x5613786c712e5))) (q (q (w 0x5fa023c15d02c5 0x3064068405381ee 0x24c50c816a80fb 0x1e9c5ce82db041a) (w 0x7c1278eb31cce 0x1d841db862b0046 0x22606880251f2e 0x1d8406883b70049)) (q (w 0x15b42f3809c8203 0x2ac5e2873f0ae2 0x14c5ce835114ca 0x55c3d382db0a42) (w 0x93c550819f1cce 0x408080230722 0x7c0688761004a 0x600586cb0112))))) (q (q (q (q (w 0x2c00f811b1e15 0x14e3b08001004a 0x2f6c6fe82a70119 0x2e7473383510126) (w 0x18ac029824f0f4e 0xedc011801f1f2e 0x7e0688761004a 0xc0a029c45b1625)) (q (w 0x14bc65a80531ce2 0x1d8408f801f1e16 0x344012800b0002 0x603e800b0d96) (w 0x200fc16b132d 0x606f800b0d8a 0x25c000400b86ea 0x61422a801c804b))) (q (q (w 0x3142b5803f0002 0x76000847d08aa 0x14e68581890435 0x203ecf2b0001) (w 0x215422e405380a6 0x418283850386 0x23617080008113 0x204bc2e30001)) (q (w 0x984000409d84ae 0x3160c280008157 0x2068c5390001 0xdfc00040df8746) (w 0x4361c180008203 0x2088c3810001 0x2c16c411b870a 0x4fe1748000823f)))) (q (q (q (w 0x2010c0210001 0xbb400041418326 0x55e1be80008297 0x20aec2550001) (w 0x16bc0004163874e 0x6162e6800082d7 0x20c4cc3d0001 0x19b400041939ace)) (q (w 0x67e2ac80008333 0x20d0cb970001 0x1a6c00040298052 0x6ee0e780008353) (w 0x20dfc00b1e0d 0x1c2c00041c1880a 0x73e38880008393 0xe720eec72f0001))) (q (q (w 0x2c36041e18016 0x7ce55c800083cb 0x2106ce930001 0x7a400041e783ce) (w 0x7b60f6800083d3 0x20f7c1ef0001 0x208c000421393aa 0x80e10180008433)) (q (w 0x210dc4e50001 0x8240004221a072 0x83e10780008413 0x20e8c1d10001) (w 0xfc0004229906a 0x8d634f8000807f 0x2095c12b0001 0x175400042118422)))))) (q (q (q (q (q (w 0x9162a98000846f 0x2123c7df0001 0x1e6c000424f9072 0x94e33e800084a3) (w 0x212ac60f0001 0x87c0004257957a 0x9760058272843f 0x212fc3050001)) (q (w 0x88c000426186da 0x98e005826c8447 0x2132c4d10001 0x8fc00041c38386) (w 0x2be0578000847f 0x2082c1050001 0xe3c000426d9e8e 0x9c6005845884df))) (q (q (w 0x2120c2410001 0x18c000406f80de 0x6e005801a80c7 0x2067c0cf0001) (w 0x2c02740018066 0x2e00580728067 0x97c014834503f9 0x13e012872c8053)) (q (w 0x9540f481c703b5 0x4a039c0df03ce 0x76c009c22301a2 0x8412a8629032e) (w 0xd0c48e41978282 0x65c36841c78d4a 0x7f602780250f82 0x263c4cb8d750fed)))) (q (q (q (w 0x2cc28385c71226 0x2b6c0ea864304ba 0x1e2438382711506 0x298c0aa878f0f06) (w 0x15842b485830b1e 0x102c018835300da 0x3ac2c0844b024e 0x2aec7158ecd1e52)) (q (w 0x8c14e823d0346 0x6406a81db030e 0xf2c31481dd0662 0x1f040fe86c90332) (w 0x504010804f004a 0x2ce0d181da8063 0xc04290817117c9 0x3b3416e8f291f2a))) (q (q (w 0x13d40118abb1c56 0x9402781410062 0x1c240ec86a081ab 0x117416885190ab6) (w 0x12540758ceb1796 0xb7479480710602 0x18a455d8e2b1d9a 0x13d401180d50332)) (q (w 0x1f0401081410062 0xf2018c04f004a 0x135422b866b0852 0xc6018802881ab) (w 0x13bc0398053004d 0x13c0188ecd1e52 0x1a943764031804a 0x9423b803080a7))))) (q (q (q (q (w 0x1ce06280708063 0x76a0b8c0c50e59 0x34404b81e9043a 0x504039815702e2) (w 0x3fba0abc03100e7 0xc42b581d10c96 0x8747f7418782ae 0x61c08d81a3812e)) (q (w 0x1cb40c3c1570062 0x7540d1807083ab 0xc60188157030e 0x55e4bc801f12b1) (w 0x864108856b0209 0x41623b80c50442 0x87a045c08b2061 0x15840bc86cd02b6))) (q (q (w 0x97c42a80bb0c66 0x11b40e88203049e 0x1cb406282090442 0x3b3205dc0310ad6) (w 0xa743158fcb035e 0xdc40688a1f1de2 0x65c06b806d0f6a 0x8c183802902fe)) (q (w 0x2ec01287c104ca 0x3bc406741878062 0x33e13285210c56 0x22940af80d70089) (w 0x3442618ef102fe 0x94132802308ba 0x38ac366820f05a6 0x140454187832062)))) (q (q (q (w 0x16b455d83010986 0x3d42c580cf05ba 0x99401185a900e2 0xc405d80250f82) (w 0x30640128ecd030e 0x304c75740bb8062 0x8aa05dc0bb020a 0x33e00e83070b16)) (q (w 0xb4c3da80b905a1 0x5fc06b80710d92 0x12342c7878f0e72 0x15a40678ef11622) (w 0x5fc01a806d0ac2 0x2e601880bb003a 0x2240e190350445 0x33e05c80250062))) (q (q (w 0x46c0da81ab040d 0x5ec4b08223022a 0x33c0f3826502fe 0x33e05c80250062) (w 0xb4471585231f05 0x1b1406b830105ba 0x940678ef102fe 0x99401180bb0172)) (q (w 0xc205cceaf0062 0x2e605c818102f6 0x5fa067c1411d35 0x2e4067811b0256) (w 0x8fa018c0310176 0x215427b40b98ad6 0x43408d820917a6 0xc40b8808904be))))))) (q (q (q (q (q (q (w 0x49a044c0b90ad6 0x158205cc267165a 0x2e205dc575099e 0xa43e0801308fe) (w 0xc405d8307003a 0xa40a08012803b 0x4e04480250f82 0x2ec0888c030a49)) (q (w 0x22401880250f82 0x1dc75c8f368173 0x18a40598f2905ba 0x4c01080b9012e) (w 0xa4044801d004a 0x9c40418ea28027 0x1de07587391d8e 0x1cb42b58cd31fdd))) (q (q (w 0x17846aa408382e2 0x2ce0e38b0c8113 0x4e01886c70025 0xb4416980450581) (w 0x1f840388f950602 0xd40bd81b7037a 0x8c018801d004a 0x4e041801304ca)) (q (w 0x4a00ec02f1235 0x9423b80310d8e 0x18a40cd81668027 0xbe1108070804b) (w 0x14fc009806b0445 0x2340124031818a 0x14fc01080130062 0x1172012c02f018a)))) (q (q (q (w 0x344096806b0aa2 0x4c0628141004a 0xee2012c029005e 0x30c333402f984a) (w 0x1cc012403189b6 0x162c11140258052 0x116009804f015e 0x105c22e855100e1)) (q (w 0x18a40f5804b008a 0x2bc01280210282 0x3d40148013009e 0x1b14009804f015e) (w 0x1a8c7434013804a 0xda40e58d3c8043 0x40fc50983d6804b 0x368c00940298552))) (q (q (w 0x12e0438ea2808b 0x13e1358d59037d 0x4c04387c712b1 0x1a8c43a86a30e5a) (w 0x17e02f850680d7 0x12481f804f1dd9 0x1ec404540498552 0x220a027ca6114ae)) (q (w 0x1862039c1d70276 0x2c1a041c45b0156 0x22e2328527068e 0x4a046c7c70e59) (w 0xa146a540af810e 0x32b40558083021a 0x59463883b88107 0x1e0c023829f0546))))) (q (q (q (q (w 0x3c744c040b98e7e 0x8d2061c5b30b6a 0x58c08040c586c6 0x77c12740cf813a) (w 0x41651a806a8203 0x408c21f85231795 0x13fc4878fa3101e 0x35f47ec8ea8822b)) (q (w 0xaa4776871f0e8e 0x8a459181008257 0x4ee0d78c16825b 0x25e44138f5501c6) (w 0x3bc27f809b0d46 0xd400981010c16 0x184c420409b80d6 0x1c0bf824f0b0e))) (q (q (w 0x1ac114809b0283 0x40204dc12509fe 0x4c03581ed1ee2 0x5fc05f817a82c7) (w 0x2fc04d8162817f 0x225c035812509fe 0x26e035809b0a7e 0x1582092c12d00d5)) (q (w 0x5fc0e980bd02b6 0x3794080811110f2 0xa4c0a0806b02f6 0x1cb404d806b0452) (w 0x3d540718f828137 0x25644bc8e2f11d2 0x2f601186a30506 0x50630580ef1646)))) (q (q (q (w 0x1f3c46280bd1ebd 0x1ac11481410202 0x55a05ec72d0136 0x2f404d82930d46) (w 0x208421688028137 0x2f65aa8341104e 0x50608082290e59 0x46a046c08d0135)) (q (w 0x3404dc26d1d36 0x234396806b0526 0x236046806b1ce2 0x2340c0817b00d5) (w 0x20520adc6c5011b 0x4020b1cea9140a 0x1f0c13d41018452 0xc8c7e58a75053e))) (q (q (w 0x38c32b83fd035e 0x247447489591152 0x22943518f650506 0x18ac011863502cb) (w 0x21e40ad808d1646 0x1704009806b0282 0x594717816c82cf 0xd43518f650506)) (q (w 0x8c0b3816d8c6a 0x56c0468b230c56 0x4c035814110f2 0x231403541419dca) (w 0x1f3c315816482cf 0x5b20b2c0210046 0x820b6c0230c56 0x5942e0816d0f9e)))))) (q (q (q (q (q (w 0x18d4035801302ce 0x3b940ad808d0282 0xc0a082c1050283 0x3473886c5164e) (w 0x504046806b020a 0x23639687c70e5a 0x23202fc3ff00bd 0x82046c06b1832)) (q (w 0x234009806b18a2 0x50622a8b38820b 0x231404681a50259 0x982096c72d00d6) (w 0x40422a8061078a 0x23408281a5025a 0x1c04f406180d6 0x1cb4096810500c2))) (q (q (w 0x1b2c041882c800f 0xa1c092810b0786 0x1c3eb806b09fe 0x1c5a9810080c3) (w 0x184006809b00d6 0x77c08d400d80d6 0x1c5cc802080c3 0x1cb2010c01300d6)) (q (w 0x40340bd400d801a 0x1c035802102fe 0x94c0874007801a 0x2282006c52f0f56) (w 0xfec282877f00ee 0x384c2f981c503fe 0x8c00380130a5e 0x36015800c8043)))) (q (q (q (w 0x1ae0438ea92055 0x1de00380af007d 0x9340548c1503c9 0x223440a841f12b2) (w 0x21c6c886ff0de6 0x1cfc3a1807b0102 0x2352041ca45143a 0x23605788150682)) (q (w 0x384c0098f5b0106 0x1b141948007001a 0xca40418f5a8137 0x242fc86868107) (w 0x9442d681cd07de 0x8bc40a409f8a5e 0x1c1c37b894b111a 0x1dfc03d80870e92))) (q (q (w 0x11404f84c30a06 0x229431580210106 0x384c00983290136 0x1c00685ef0046) (w 0x255c0978a1c8043 0x114057895311aa 0x1ee0038e130026 0x2bec2d486f107a1)) (q (w 0x60412c818b0af2 0x1ea041c0070a5e 0x1b1c45280830d96 0x1c00685ef0042) (w 0x205403588d48043 0x544432406b810e 0x1d1c52b806b10c2 0x4c0108da3143a))))) (q (q (q (q (w 0x1ae00380630652 0x234402834110ad 0x1ae0358045011b 0x1e5c3d48b0501d1) (w 0x1cfc1dc8c710d6a 0x29d415187a10f96 0x3741928c490016 0x2354754894f12b2)) (q (w 0x252c4468949102a 0x4c3038007015e 0x29d405c409b8c6a 0xe7a04fca7b064a) (w 0x1354169825b0b46 0x1c05c8a750642 0x81443a886710a2 0x1fc33940a98026))) (q (q (w 0xef43a38a57008e 0x27c06d80e10152 0x215c4358875040a 0x219c402886110ca) (w 0x234009809b10a2 0x846d1832900d6 0x1aec5d840478026 0x2564005802f0f1e)) (q (w 0x205446a8ea9129e 0x4c00380871292 0x21d4102809e805f 0x2184432885710d6) (w 0xbc4288867100a 0x17c40e402f8026 0x29fc37280130682 0x234017405f96ca)))) (q (q (q (w 0x368c02380230bde 0xbe01080130652 0x3aa462486cb1b3d 0x4c057881511aa) (w 0x11e010802f008a 0x4c53d82a90715 0x35c05285ee80d7 0x215c435820500d6)) (q (w 0x4c0038047100a 0x11e010802f008a 0x203c48981590039 0x196c365814e803b) (w 0x745a883ff0f3a 0x17bc36388a50196 0x5c00880910bf6 0x4c010802f008e))) (q (q (w 0x3046cd819c8043 0x9bc10a83191806 0x197462181bb048e 0x14bc41481a90392) (w 0x1d1a017c007027e 0x1c0098a1d02e6 0x1b140be8872808f 0x1c01f804710de)) (q (w 0x21ba023c865005e 0x148c0288093006e 0xde0098007007e 0x1bc01b804710c5) (w 0xde4328805000e 0xaa410c82490e3d 0x1b140ff838710de 0xce415681bb048e))))))))) (q (q (q (q (q (q (q (q (w 0xca40228077006e 0xde0108013000e 0x11e010807710b5 0xb343b1853d19b5) (w 0x1c037801303ea 0x21cc2aa8c7a811b 0x5ac04688630d8e 0x21bc017886b0026)) (q (w 0x1dc0fd80070d96 0x2360108037008e 0x1f2c35c87491f8d 0xaa42f08693148e) (w 0x1dc43782ad0aaa 0x1b1c065804716a2 0xdc365808d0022 0x4c010806f005e))) (q (q (w 0x12d459d4021800e 0x11e05782dc806f 0x84794408d8042 0x39ec8094021811a) (w 0xbd2046c4d50f56 0x26e1cf87ab05a6 0xdcc003808d0041 0xa045ac81c4811b)) (q (w 0x4545e5852f07f6 0x8c29190230026 0x1b1421f880f011a 0x30644878021000e) (w 0x1a4a052c3730042 0x1ce43e183250146 0xfec2fe877f1506 0x28e291852f1f76)))) (q (q (q (w 0x229448d801d06e6 0x2340119023014a 0x203c0098007121e 0x2e645af401d919e) (w 0x7448580210026 0x46c73c8244803b 0x86c046c007027e 0x1c00e813f0042)) (q (w 0x2454352806e814b 0x7600e8007014a 0x39ec08483310001 0x626a862d0f56) (w 0x18a2052c0070042 0x2741988127140e 0x6640ee85a908a2 0x14bc120874d0326))) (q (q (w 0x1adc7aa40a9800e 0x4ac7769041035e 0xe6a05cc0230026 0x7405c80c1834e) (w 0x4441c3811b0492 0xd04207903e8173 0x2e440c88d91afa 0x74009811b0492)) (q (w 0x2cec6f38bca8173 0x2f206dc4950a46 0x1a640d6805f0e86 0x207403c82050fb6) (w 0x8c00980db1016 0x206459d88d880bf 0xb4c60c817b00be 0x84009801d0172))))) (q (q (q (q (w 0xd0404f405f81ae 0x227c7f189a51832 0x238c4b988211302 0x7400980d700be) (w 0x17e010817f0042 0x254c07181a70275 0x252440a88d5083e 0x7400980a900be)) (q (w 0x201a02fc0a50046 0x35f44b78977138e 0x27e003801311b2 0x2d5a02fc05f0da1) (w 0x15a42ee855f199e 0x210c2e88bb9024e 0x4c26a856501b2 0x1c0318017000e))) (q (q (w 0xb7400e805f1d9a 0x3f9408640a580be 0x13d45dc80590286 0x89c26a85651086) (w 0x1c02f8021014a 0x23845b188e880b3 0x1443c4834115b6 0x125415485232066)) (q (w 0x38ac76682dd05a2 0x7402f80211832 0x16602c80230026 0x1d6464c84470ac5) (w 0x119c273842f0d86 0x29348188c970ad2 0xaa427f849516ae 0x1d1c52b873f1562)))) (q (q (q (w 0x28743a28adb0186 0x15401b40a5802e 0x1c40c88d900ab 0x235205cc013002e) (w 0x2e4052881500aa 0x17c009801d0b82 0x18c00b8059114a 0x81405240b9800e)) (q (w 0x27c15080350136 0x1d0c53a80b90f82 0x5c0318a1d0e7e 0x4c00e8021000e) (w 0x26e02c88a500be 0x236404fc0e3006d 0x27c46a40a59032 0x38ac0528051102a))) (q (q (w 0x26c0118c190c56 0x4c02f8059114a 0x1b14028c01d0042 0x17e003800080b3) (w 0x2cf435f83870219 0x1eac1698fb901ae 0x5e00b800700e2 0x26e08686bf09e9)) (q (w 0x17c00bc0170069 0x8400e8059114a 0x1a54155809a813f 0x26e03880f505e2) (w 0x85c3e48f3b0425 0x49c2fb8cbd0486 0x108c00985a9196a 0xc8a052c0070a5e)))))) (q (q (q (q (q (w 0x32441240b9a032 0x1df40af40bd904e 0xc8c2d687370986 0x44430982d30b52) (w 0x30fc64d8387021a 0x2f605e80e3035e 0x25bc31c83ff00cd 0x4c40c894912ee)) (q (w 0x30405e40c9800e 0x229400e80070192 0x294303862b0046 0x1460288059013e) (w 0x2364473809311d1 0x7402880911016 0x16404f862b0046 0x213c0d68e8680a3))) (q (q (w 0x38c4c5805d02f6 0x3b347ca82d10126 0x7401180130c56 0x27c0288c1900b2) (w 0x14601080350042 0x4c0b180a70649 0x24e071834c80b3 0x60a04fc6c700a1)) (q (w 0x9042118cbd16b2 0x1f5c093852f014a 0x162053c0070176 0x11ec0498fcb14f2) (w 0x2e6400988a5003a 0x29c00380010046 0x1b2c0108051013e 0xd40108c1900a2)))) (q (q (q (w 0x1a9474240598042 0xb7416888911592 0x1c09e88428127 0x7425a8092813f) (w 0x2e6462980231832 0x144009802100b2 0x18a049c0591576 0x24c0d8809500aa)) (q (w 0x3064028801d000e 0x1b2c010801300b2 0x5ac23b401d80a2 0x1c00e8021011a) (w 0x246c1028312803b 0x203c46789171226 0x1c09b801c8043 0x156119801c80a3))) (q (q (w 0x4c02cc0371c55 0x1c100808d85a2 0x80423e803f1576 0x1542f78373000e) (w 0x74100847d007e 0x7202ac6c5000e 0x11bc3ee4093829a 0xfe420a844b090a)) (q (w 0x94c1cf8df101a2 0x1c23e803f09aa 0x23455d40a7860e 0x1f0405385ef06e6) (w 0x7423e803f0126 0x1563628055000e 0x247435287c71229 0x12946a340a7803a))))) (q (q (q (q (w 0x3f2c57286cb091a 0x171406887430f0e 0x4c0468f9500e2 0x2aec003847d007e) (w 0x14401185ef0f8e 0xfc02a88a5060e 0x29c003801d08fa 0x5044ff87c880a3)) (q (w 0x74003830708aa 0x154028860d00aa 0x295c04740bd800e 0x1b2c39b83fb1d9a) (w 0x149c169876d0172 0x2347ca82d100e2 0x8c2f780931576 0x15405388a5017a))) (q (q (w 0x1c00e847d007e 0x295c622861e811b 0xc9443287370a66 0x1ae43a887300d6) (w 0x13540a08b7f0ec5 0x35c2f78f29060e 0x215c435820500d6 0x29c028808d100a)) (q (w 0xfc0098055114a 0x146003801d08fa 0xca448e80830e25 0x1b2c010405580a2) (w 0xfc008801300aa 0x1b1c003801d08fa 0xb42010c0510652 0x62c257818d0ebe)))) (q (q (q (w 0x8400e80510652 0xb0474f8f2880ab 0x2d4431c87370efa 0x15440288751b66) (w 0x1b1c06584af0042 0x4419480910316 0x11f401f801300a2 0x1c4a010c007003a)) (q (w 0x802028c91d0402 0x16202ac0070d8a 0x154168801301c6 0x41c01186c500a2) (w 0xfc01080350026 0x146003801d08fa 0x2e2481184171f75 0x1dac2118023110a))) (q (q (w 0xd4009852f0476 0x7423e803f0042 0x1c4c48d880f000e 0x17d202ac051123a) (w 0x191c140864d0472 0x108c3e48ae5082e 0x166003852f0ed6 0x1c23e803f002d)) (q (w 0x38ac32685da802f 0xdc572841716b2 0x162c18380e3007a 0x8c00982d101ea) (w 0xd402c8055002e 0xfc0108051114a 0x5e003801d08fa 0x2aec1688b3b1c55))))))) (q (q (q (q (q (q (w 0x5fc16980d7006f 0x11f401f830703da 0x29c00386c50026 0xf600e80210126) (w 0x2d1c36584a703a5 0xb401b85610892 0x5fc071817b00da 0xd2c16980d10046)) (q (w 0x4c1688071060e 0x11f401f803d0042 0x1f040538007003a 0x24c55d80170126) (w 0x1c00e847d007e 0x4a00bc0211832 0x28c6c8401d9efe 0x1340038013068e))) (q (q (w 0x8c2f7881712ba 0x1b24709800d0d9e 0x5c0d280070026 0x863648016801b) (w 0x178401bc0af12ad 0x37400587a10b96 0x25740098205000e 0x39ec00e80d50b46)) (q (w 0x4c00681a509aa 0x1c00b86cd00c6 0x1694432401d8042 0x2014430886b10e6) (w 0x1b34031800d003a 0x2540108007002e 0x7600b81a5000e 0x2c359878f0d39)))) (q (q (q (w 0x255c4a489590116 0x1c0438ea9129e 0x694009895d0026 0x5642fe403d802e) (w 0xfa4435887310ca 0x2284009803d100a 0x7401185ef0042 0x3400b81a50026)) (q (w 0x5a006c0170d9e 0xa244cb401d8d9e 0x3ca40068046807b 0x1b34100400d801a) (w 0x1bd400d404d800e 0x182402e87010e6e 0x262c45485c50646 0x1a941a382d301ba))) (q (q (w 0x3e5403882d11d9a 0x17040b7804d0006 0x3400b86c90d9e 0x340268f29000e) (w 0x6940268abb002e 0xd7200dc00d002e 0xc1c22a814113fe 0x5c00686cd00a3)) (q (w 0x8400d80070c1a 0x1663e3800c80ab 0x1a944f48e3b1f85 0xb4401e8003040a) (w 0x15401180591f2a 0x8400d80170026 0x236200dc0170d9e 0x1b3c01185ef0272))))) (q (q (q (q (w 0x340038abb012a 0x69400d802111ce 0x225c0c1400d802e 0x1b3429782410846) (w 0x3200dc017000e 0x6e43fb405580be 0x1664a7807902f6 0xffc1a380670c71)) (q (w 0x1c0098f5317c6 0x18e4771850480bf 0x1e3c3c187391506 0x38c02c805f1762) (w 0x6c3038b0f0026 0x15431580170046 0x5d202cc00d0042 0x1e428287db01ae))) (q (q (w 0xffc1d687831506 0x209c412881d1006 0x2c3c0098059102a 0x18ac00b80230036) (w 0x166006802100aa 0x20644bb83470191 0x3400d860700b2 0x8402a862b0046)) (q (w 0x174427401b8f8e 0xb447668f951316 0x3458787ab01ae 0xc3528021000e) (w 0x213a02ac0170036 0x25e47ca898b0132 0xc352802305a2 0x2c3c010801b00aa)))) (q (q (q (w 0x6e00e8017001a 0xd200ec15d0341 0x5c0d2800d0036 0x16b42ae8eca801b) (w 0x1e1430985a901a6 0x95c03e80970296 0x1b2400380df0d9a 0x5c00680e51d7a)) (q (w 0x3b340c782d08037 0x1b3c006801b1e52 0x360068c19002e 0xe7c0158e7b01a1) (w 0x5e003852f09aa 0x6e009804b00f5 0x13a010c0ff1859 0x4a015c79f1376))) (q (q (w 0x15f457d4035948a 0x40c73d81208097 0x1c006883b09aa 0x4c3468a8a809f) (w 0x15600384d51cf6 0x31142c681f70169 0xce0198c3480b3 0x1c00986ff14ea)) (q (w 0x1c3c2c6405d81d6 0x126c77686bb18e2 0x2c3c7805d0e7e 0x253c4a5888d12b2) (w 0xaa4010833f010e 0x3ac01a80451b22 0x22840118013000e 0x86054804f0026)))))) (q (q (q (q (q (w 0x31c458d82630e3d 0x1e5c03f86df0e3a 0x169c2f185e50f2a 0xac3a582a91b4e) (w 0x21bc4308875040a 0x216c42b886510d6 0x2a4010885110ce 0x181c003804f0046)) (q (w 0x10b2010c6d10026 0x82015c57314b6 0x148402c40218f8e 0xfec3bf8504809f) (w 0xd0c2908d17045a 0x14bc362803701d6 0x4c0228d91000e 0x5c01180071c26))) (q (q (w 0x116c10940378042 0x4c01b88a080b3 0x1f2407e87aa806f 0x34003805f8226) (w 0x255a031c1c10d8a 0x2bc4ac8ea3009e 0x8c0098eaf1eb6 0x84362803700c6)) (q (w 0x13c02f802280c7 0x82c432887310ea 0xdc0e0806310b6 0x84362800d000e) (w 0x121c254854e806f 0x86010803708aa 0x3469280fb06b9 0xde3688007027e)))) (q (q (q (w 0x1b143e480fb0489 0x840e7816b006e 0xca010c00d000e 0x1c8439186e50dd2) (w 0xce07580070026 0xc9200dc0eb0035 0x1cfc0438a751d52 0xde40b8343143a)) (q (w 0x314078826f0431 0x4fc0068d2506c6 0x1b1c010405f800e 0x4c01b803480c7) (w 0x18c00d403781d6 0x8c36582011142 0x840038013002e 0x99c26789ec8037))) (q (q (w 0x1c022806b8ebe 0x39ec3e4406d8042 0x21342a084d5016e 0xda03dc00d000e) (w 0x1ac00988a10d96 0x6c036807b0046 0x6e0318021000e 0x22201bc00700d5)) (q (w 0x1b2c01a845f0552 0x1b1c105887300f6 0x216c010803710ea 0x1c709886b040a) (w 0x6e009801b10ae 0x7fc19c8d551599 0x218c0c2833307d2 0x340b5807b0c62))))) (q (q (q (q (w 0x1bc01f847d027e 0x21cc2f080130552 0x21ac00386cb10de 0x17c03b885b005e) (w 0x11200dc0210036 0x364400940218f8e 0x6c01081950f8e 0x15841d880288043)) (q (w 0x44408d81610492 0x1a40938043028e 0x3402585310026 0xa60038e1307d2) (w 0x130c52e82ff0acd 0xbe1938a270e6a 0xb4c0678ef30051 0x21ac102800d005e))) (q (q (w 0x1c70983e90026 0x1e8437581be8053 0x193c134874b0e36 0x35c073805b0246) (w 0xaa403f80850052 0x440c08607002a 0x21ac102885b10a2 0x14c400980911c26)) (q (w 0x1c00d82590096 0x1f1c77d86c5001a 0x84432801b1456 0x1f0c33b8690802b) (w 0x1d2c39589bb023e 0x1c00981230c9e 0xc9405680ed00fe 0x3bec1f48067146e)))) (q (q (q (w 0x214403286070f8e 0x384c435820510b6 0x82c0098091000e 0x4400a87050a42) (w 0x5601088650036 0x1c07880fb046d 0x4cc0664021801a 0x27401081850666)) (q (w 0x1c09f82190156 0x36243f74021801a 0xfc422a843b0966 0x15e402585630176) (w 0x8400a81810026 0x1c00d8259001a 0x11a00dc373002b 0xaa010c00d022e))) (q (q (w 0xa64cf88471ed6 0x188452b86e30cc1 0x2da43a3833f0676 0xbe07583bb167a) (w 0x177c330878b05cd 0xce419f86a10dc6 0xbc1c98397176a 0x12ac29881270abe)) (q (w 0x2b9458e8801091a 0x262c454884f00ea 0x34420b80290d4a 0xb4c154827f060e) (w 0x1c00680711c56 0x8401180eb0026 0x2002010c6c51d9a 0x340038075023a)))))))) (q (q (q (q (q (q (w 0x4743fc40298026 0xb7401486a500ea 0x4c0068007010e 0x11ac2c140218042) (w 0xf2c26a85610ace 0x5240f04029800e 0x1b8412586a5186a 0x284c02486e91dda)) (q (w 0x1cdc061873f00e6 0x1eec040805d0066 0x8c075800b064e 0x1a6419f833b0052) (w 0x38ac16982050552 0x1f040038071007a 0x9fa014c0210026 0x3426a8bb90076))) (q (q (w 0x1c3e083cb0026 0x92c35281e0805f 0x1cc50980491dda 0x17401980c30e7e) (w 0x1a643dd833f0676 0xb4c102800b0552 0x1c038803d1c56 0x4c401780230026)) (q (w 0x84003802902aa 0x6e00a801b0d8a 0x3ca400d80151575 0xaa45da401b802a) (w 0x1c4715834305a6 0x4dc13f40219f2a 0x3e52014c0070026 0x285c252402f8166)))) (q (q (q (w 0x21c3c383fb05ba 0x148401785c50172 0xb4c014802301d6 0x4c7ca80711d9a) (w 0x2aec00d8015000e 0x25944004029802a 0x13c03a80b912b2 0x8429082d3010e)) (q (w 0x3e540388ecd005e 0x2aec009837301d6 0x1f04003834b0046 0x6e00d8029002a) (w 0x390434884250461 0xa7c3c387c3094a 0x171405c8a750552 0x4c1918bb5167a))) (q (q (w 0xa629085c1000e 0x11dc00d80151e51 0x54277401b802a 0x6e00a8f290036) (w 0x8c07586cb0041 0x6c00986c7013e 0x8600a83731576 0x38aa019c6c70035)) (q (w 0xcc01786990d96 0xdcc010803d040a 0xb4c00d80131576 0x54794801500e2) (w 0x15c13c81908043 0x3f1c1c38169021a 0xdcc7ca85c50e86 0x1c009802f1c56))))) (q (q (q (q (w 0x60404885790ac6 0x1c01082590d96 0x3ac01980150036 0xce01080110122) (w 0xc040fc82670161 0x130c2678a270bc2 0x13dc102802f1f2a 0x38ac01e82d30d8e)) (q (w 0x1b2c00a801300e2 0x6c0c0800704b2 0x84008809101d6 0x11dc00a8f290066) (w 0x1b140544011802a 0x6e1838152802b 0x25a4010c0791db1 0x34009801b05ba))) (q (q (w 0x5600a858b0022 0x3e2019c0a50da1 0x8201ac00d000e 0xa406b81790366) (w 0xd4011804f1152 0x6c7ca82dd005e 0xb4c7668abb06e6 0x5401980710b16)) (q (w 0x56008800d0026 0x4c1838ef103dd 0x5200dc00d000e 0x3200ac0111832) (w 0x21e446b402992d2 0x42019c013001a 0x1d444ad40298052 0x4201ac0290026)))) (q (q (q (w 0x2e02000c0070002 0x4c015800d08d2 0x4400081571ac6 0xa434280350026) (w 0x4c0148d87002a 0x8416e40018f8e 0x4c00080290036 0x60088c190022)) (q (w 0x182010cbdd0019 0x1c01080bf01a2 0x4400680ef0f9e 0x39ec2a880588043) (w 0x3bc401940298436 0x440148021001a 0x1b140004029800e 0x7c02780228003))) (q (q (w 0xdcc04d8abb005e 0x1f047ca82dd1d9a 0x5400380290002 0x6c3e380018042) (w 0x4460c80110002 0x6006801105ee 0x4400080f70489 0x282000c00d000e)) (q (w 0xda41e382430bea 0x31c00681cb028a 0x69400980070d9a 0x14bc2c38d8b0002) (w 0x1f2409a8013000e 0x90400b86c903ba 0x1c00086cd0a5e 0x5636480008023)))))) (w 0x40038255001d 0x1f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589440),(1,128657894416490),(3,1589363),(4,98967590600839),(5,1072090532207275337998464704534),(6,1589400),(7,106664171995275),(8,8671010169316540170398),(9,1589294),(10,2040002),(14,12953428107),(17,1753174),(18,7121204404911619604625),(19,1277980),(24,1116996623383289970),(30,15705358438),(35,128656686465055),(38,1058472919918198977),(40,1080993117615284418),(41,1008893188419444769),(42,71032361864186489143017618),(62,12953403549),(75,12148170866),(104,873796743262683250),(106,74961739712808910276608114),(111,12953559197),(121,69823399115048315708956810),(122,1917109),(137,8486470661086244921458),(148,977399330331181209),(165,12013690994),(187,869296444452053131),(196,15772164269),(207,12617670770),(210,1581239),(241,124804368777350),(248,70730646913613844368941103),(249,869295894964707473),(262,869295894763405457),(274,869298093518168209),(298,12953493618),(299,12953469085),(387,1695883),(458,53199119357155449502834823),(521,995408228329332872),(611,1522279351851835410),(615,14295916658),(618,14430134386),(637,8154420235271450837128),(709,15705063571),(733,128653464829999),(817,13557194866),(877,15089589791726120427526),(943,15772287183),(953,98967926169768),(955,954878033860771985),(960,869296444452053127),(972,3732409073848838952774638649884808),(992,15705358563),(995,15772278978),(996,9150458839161258426482),(1262,29319698112917294823981078),(1276,129207381934287),(1335,12953313433),(1345,3383639),(1373,15704965174),(1394,127007553347719),(1432,15772278982),(1512,1040449725517127830),(1586,129207381934285),(1640,131957167767759),(1733,113260302041135),(1737,12617969311018801094687),(1780,53199082463666751790989448),(1813,16108044400),(1853,15772303499),(1894,15705309280),(1940,15704768542),(1994,16644915320),(2090,128652659474566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2575936 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4400bc0471e51 0x9406f87988023 0x3c0bb82250082 0x4643e48255003a) (w 0x40e581a5000e 0x104c632400f801a 0x1f2402a80390252 0x1c26a81131cf6)) (q (w 0x3400081cb0022 0xc40cf4011802a 0x37a200dc0070296 0x1e0400482c903e6) (w 0x40e580050072 0x6c0074005801a 0x62412a80050013 0x540088001000e))) (q (q (w 0x3e0098d8b002e 0x3c0068a6f0001 0x1f040798bd0801f 0x1354028801501aa) (w 0x40d2800d000e 0x364a008c00f060e 0x1b6c5418775098e 0x277426f87830292)) (q (w 0x22a424687770b22 0x3ac290801915ca 0x2aec7ca90550d4a 0x6940038f290b16) (w 0x4007804d0006 0x440118307004e 0x158200bc00f002a 0x5c76640198af6)))) (q (q (q (w 0x2b943bb84cf0032 0x3c003804d0012 0x5e0088001002a 0x133c01684fb13f1) (w 0x1d7c01c87771662 0x334422a866303c6 0x3400081cb000e 0x83200dc00f060e)) (q (w 0x143e586930672 0x3ac2f0800b0a42 0x2aec7ca80f520aa 0x3ca401e8e2b0b16) (w 0x72c0d280070026 0x3c183800d0002 0x6c00880150046 0x1600d8ecd002e))) (q (q (w 0x1ddc267801900a5 0x3c003800915ca 0x40018011002a 0xe52004c01b000a) (w 0x25c06881f10ee6 0x37c12b807d044a 0x40e580070026 0x240298307001a)) (q (w 0x4400d8003000a 0x4a001c001001e 0x3a001c0030b76 0x436680030f8e) (w 0x1b3c000800d14de 0xe1ee80018002 0x159a000c3db0001 0x10006))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h7 h59 h61 h77 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575936 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3917 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,Z922,Z1768,Z2695⟩,⟨⟨(R u7 Z317 7),Z3986,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1115 82),(R (R Z1979 u47 47) u55 55),(R Z3012 u126 126)⟩,⟨⟨Z550,Z4062,Z550,Z550⟩,(R u18 Z1305 18),(R (R Z2191 u47 47) u59 59),Z3463⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2370,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,Z1796,Z2757⟩,⟨⟨(R Z404 u71 71),Z4010,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1186,Z2039,(R Z3121 u123 123)⟩,⟨⟨Z588,Z4080,Z588,Z588⟩,(R (R Z1363 u31 31) u59 59),Z2229,Z3539⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,Z1528,(R Z2483 u111 111),Z3792⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,(R u82 Z1010 82),(R u98 Z1840 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z455 u77 77),Z4028,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1217,Z2063,Z3197⟩,⟨⟨Z614,Z4100,Z614,Z614⟩,Z1400,Z2256,Z3615⟩,⟨Z815,(R u128 Z1645 128),Z2594,Z3854⟩⟩,⟨⟨⟨Z281,Z3969,Z281,Z281⟩,Z1069,(R u34 Z1910 34),Z2947⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,Z1267,(R u34 Z2119 34),Z3327⟩,⟨⟨Z716,Z4118,Z716,Z716⟩,Z1429,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3665⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),Z2652,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z1778,Z2706⟩,⟨⟨(R u7 Z321 7),Z3991,(R u7 Z321 7),(R u7 Z321 7)⟩,Z1126,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3071⟩,⟨⟨Z556,Z4066,Z556,Z556⟩,(R u82 Z1316 82),Z2198,Z3488⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,Z1501,Z2448,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u34 Z1802 34),Z2778⟩,⟨⟨(R u1 Z411 1),(R Z4015 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2043,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z595,Z4086,Z595,Z595⟩,Z1369,Z2235,Z3559⟩,⟨⟨Z797,(R Z4166 u126 126),Z797,Z797⟩,Z1538,Z2525,Z3800⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3957,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R Z1877 u45 45),(R u128 Z2899 128)⟩,⟨⟨(R Z484 u2 2),Z4032,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1225,(R u109 Z2091 109),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z619,Z4105,Z619,Z619⟩,Z1406,Z2262,Z3619⟩,⟨Z819,(R u128 Z1651 128),(R (R Z2615 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨Z289,Z3974,Z289,Z289⟩,Z1076,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z529,(R Z4049 u126 126),Z529,Z529⟩,Z1274,(R u34 Z2134 34),Z3337⟩,⟨⟨(R Z721 u77 77),Z4122,(R Z721 u77 77),(R Z721 u77 77)⟩,Z1437,Z2329,Z3683⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),Z2656,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3926,(R u65 Z30 65),(R u65 Z30 65)⟩,Z950,Z1782,Z2736⟩,⟨⟨Z391,Z3995,Z391,Z391⟩,Z1156,Z2014,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨⟨Z785,Z4154,Z785,Z785⟩,Z1510,(R (R Z2460 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3944,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z983 18),(R u34 Z1815 34),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z423 1),Z4019,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2047,(R u61 Z3182 61)⟩,⟨⟨Z601,Z4092,Z601,Z601⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3572⟩,⟨Z807,(R Z1552 u126 126),(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3961,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1052,(R u109 Z1886 109),(R u128 Z2905 128)⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,Z1234,(R u109 Z2097 109),(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z632,Z4109,Z632,Z632⟩,Z1413,Z2269,Z3635⟩,⟨Z826,(R u34 (R u1 Z1663 1) 34),Z2623,Z3868⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3978,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1089 18),(R u98 Z1942 98),Z2966⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,Z1285,(R u98 Z2152 98),Z3412⟩,⟨⟨(R u7 Z735 7),Z4136,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1444,Z2344,Z3703⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2671,Z3907⟩⟩⟩,⟨⟨⟨⟨Z88,Z3931,Z88,Z88⟩,Z960,Z1792,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z400 u71 71),Z4006,(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2021,(R u128 Z3110 128)⟩,⟨⟨Z564,Z4076,Z564,Z564⟩,(R u82 Z1332 82),Z2223,Z3521⟩,⟨⟨Z789,Z4158,Z789,Z789⟩,Z1515,(R u128 Z2475 128),Z3784⟩⟩,⟨⟨⟨Z172,Z3948,Z172,Z172⟩,(R u82 Z1000 82),(R u98 Z1829 98),Z2875⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,Z2056,(R u61 Z3186 61)⟩,⟨⟨Z607,Z4096,Z607,Z607⟩,Z1394,Z2252,Z3579⟩,⟨Z811,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3965,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z1894,Z2922⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,Z1260,Z2106,Z3321⟩,⟨⟨Z710,(R Z4113 u126 126),Z710,Z710⟩,Z1425,Z2274,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3982,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1108 82),(R u98 Z1949 98),Z2990⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3445⟩,⟨⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R Z4140 u126 126),(R (R (R Z773 u77 77) u95 95) u111 111),(R (R (R Z773 u77 77) u95 95) u111 111)⟩,(R u61 Z1457 61),(R u109 Z2359 109),Z3719⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),Z2680,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,Z1769,Z2696⟩,⟨⟨(R u7 Z318 7),Z3987,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R Z3013 u126 126)⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3464⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,(R (R (R Z1497 u77 77) u95 95) u125 125),(R Z2381 u126 126),Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z965,Z1799,Z2767⟩,⟨⟨Z405,Z4011,Z405,Z405⟩,Z1187,Z2040,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z590,Z4081,Z590,Z590⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3542⟩,⟨⟨Z794,Z4163,Z794,Z794⟩,Z1529,Z2488,Z3793⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R u82 Z1011 82),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,Z1218,Z2064,(R Z3203 u64 64)⟩,⟨⟨Z615,(R Z4101 u126 126),Z615,Z615⟩,Z1401,Z2257,Z3616⟩,⟨Z816,(R u128 Z1647 128),Z2597,Z3858⟩⟩,⟨⟨⟨Z282,Z3970,Z282,Z282⟩,Z1070,(R u34 Z1916 34),Z2948⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,Z1268,(R u34 Z2125 34),Z3328⟩,⟨⟨(R Z718 u77 77),Z4119,(R Z718 u77 77),(R Z718 u77 77)⟩,Z1430,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3668⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1723 34),Z2653,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,Z940,Z1779,Z2719⟩,⟨⟨(R u7 Z323 7),Z3992,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1129,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3085⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,(R u82 Z1319 82),Z2200,Z3489⟩,⟨⟨Z782,(R Z4151 u126 126),Z782,Z782⟩,Z1502,(R (R Z2456 u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u34 Z1810 34),Z2782⟩,⟨⟨(R u1 Z415 1),(R Z4016 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1192,Z2044,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1370,Z2236,Z3560⟩,⟨⟨Z804,(R Z4167 u126 126),Z804,Z804⟩,Z1540,Z2537,Z3813⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3958,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,(R u109 Z1880 109),(R u128 Z2900 128)⟩,⟨⟨Z486,(R Z4033 u126 126),Z486,Z486⟩,Z1227,Z2093,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z620,Z4106,Z620,Z620⟩,Z1407,Z2265,Z3620⟩,⟨Z820,(R u128 Z1652 128),(R (R Z2616 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨Z293,Z3975,Z293,Z293⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,Z1277,(R u98 Z2145 98),Z3339⟩,⟨⟨(R Z722 u77 77),(R Z4123 u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1439,Z2341,Z3684⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),Z2664,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,Z1789,Z2745⟩,⟨⟨Z392,Z3996,Z392,Z392⟩,(R (R Z1176 u71 71) u95 95),Z2016,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z561,Z4073,Z561,Z561⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨⟨Z786,Z4155,Z786,Z786⟩,Z1512,(R Z2461 u64 64),Z3771⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u82 Z997 82),(R u98 Z1826 98),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z424 1),Z4020,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1210,Z2052,(R u61 Z3183 61)⟩,⟨⟨Z604,Z4093,Z604,Z604⟩,(R (R Z1390 u95 95) u123 123),Z2242,Z3575⟩,⟨Z808,Z1606,(R u34 (R u18 Z2557 18) 34),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3962,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1053,(R u109 Z1887 109),(R Z2908 u119 119)⟩,⟨⟨(R Z509 u66 66),Z4037,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,Z2100,Z3317⟩,⟨⟨(R Z643 u45 45),Z4110,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1421,Z2270,Z3637⟩,⟨Z829,(R u34 (R u1 Z1666 1) 34),Z2624,Z3872⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3979,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u18 Z1094 18),(R u98 Z1943 98),Z2969⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,Z1286,(R u98 Z2154 98),Z3434⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4137,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1446,Z2345,Z3704⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2673,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,Z1793,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z401 u71 71),Z4007,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2025,(R u128 Z3114 128)⟩,⟨⟨Z565,Z4077,Z565,Z565⟩,(R u82 Z1334 82),Z2224,Z3524⟩,⟨⟨Z790,Z4159,Z790,Z790⟩,Z1516,(R u128 Z2477 128),Z3787⟩⟩,⟨⟨⟨Z174,Z3949,Z174,Z174⟩,(R u82 Z1007 82),(R u98 Z1836 98),Z2878⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2057,(R u61 Z3187 61)⟩,⟨⟨Z611,Z4097,Z611,Z611⟩,Z1395,Z2253,Z3602⟩,⟨Z812,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3832⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z3966,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1063,(R u109 Z1898 109),(R u61 Z2931 61)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,Z1262,(R u109 Z2109 109),Z3323⟩,⟨⟨Z713,Z4115,Z713,Z713⟩,Z1426,Z2275,Z3645⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),(R (R Z2645 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3983,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z2994⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3449⟩,⟨⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),Z4142,(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111)⟩,(R u61 Z1466 61),(R u109 Z2362 109),Z3721⟩,⟨(R u82 Z914 82),Z1746,Z2681,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3919,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,Z1770,Z2699⟩,⟨⟨(R u7 Z319 7),Z3988,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1120 82),(R (R Z2006 u71 71) u111 111),(R Z3016 u126 126)⟩,⟨⟨Z554,(R Z4064 u126 126),Z554,Z554⟩,(R u18 Z1308 18),(R (R Z2195 u47 47) u59 59),Z3465⟩,⟨⟨Z779,Z4147,Z779,Z779⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2435,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z966,(R u34 Z1800 34),Z2768⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,Z1189,Z2041,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3543⟩,⟨⟨Z795,(R Z4164 u126 126),Z795,Z795⟩,Z1532,Z2511,Z3794⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,(R u82 Z1012 82),Z1850,(R Z2885 u64 64)⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,Z1222,Z2068,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z616,(R Z4102 u126 126),Z616,Z616⟩,Z1403,Z2258,Z3617⟩,⟨Z817,(R u128 Z1648 128),Z2598,Z3860⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,Z1072,(R u34 Z1917 34),Z2958⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,Z1271,(R u34 Z2126 34),Z3333⟩,⟨⟨(R Z719 u77 77),Z4120,(R Z719 u77 77),(R Z719 u77 77)⟩,Z1432,(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3670⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2654,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,Z1780,Z2732⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R u7 Z1135 7),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z558,Z4068,Z558,Z558⟩,(R u82 Z1322 82),Z2205,Z3491⟩,⟨⟨Z783,(R Z4152 u126 126),Z783,Z783⟩,Z1503,(R (R Z2458 u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u34 Z1811 34),Z2783⟩,⟨⟨(R u1 Z420 1),Z4017,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,Z2045,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z598,Z4090,Z598,Z598⟩,Z1375,Z2239,Z3561⟩,⟨Z805,(R Z1548 u126 126),Z2538,Z3816⟩⟩,⟨⟨⟨Z194,Z3959,Z194,Z194⟩,Z1048,Z1881,(R u128 Z2902 128)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,Z1228,Z2094,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z621,Z4107,Z621,Z621⟩,Z1411,Z2266,Z3632⟩,⟨Z821,(R Z1653 u95 95),(R (R Z2619 u55 55) u59 59),Z3865⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3976,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,Z1280,(R u98 Z2148 98),Z3385⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,Z1440,Z2342,Z3686⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),Z2665,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,Z1790,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z395,Z4000,Z395,Z395⟩,(R (R Z1177 u95 95) u119 119),Z2019,(R u128 Z3108 128)⟩,⟨⟨Z562,Z4074,Z562,Z562⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨⟨Z787,Z4156,Z787,Z787⟩,Z1513,(R u128 Z2473 128),Z3773⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,(R u82 Z998 82),(R u98 Z1827 98),Z2859⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,Z2053,(R u61 Z3184 61)⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,(R (R Z1392 u95 95) u123 123),Z2243,Z3577⟩,⟨Z809,Z1617,(R u34 (R u18 Z2560 18) 34),Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3963,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,(R u109 Z1892 109),Z2912⟩,⟨⟨(R Z510 u66 66),Z4038,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1241,(R u109 Z2102 109),Z3318⟩,⟨⟨Z671,Z4111,Z671,Z671⟩,Z1423,Z2271,Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2636,Z3874⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z3980 u126 126),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z2977⟩,⟨⟨Z543,Z4056,Z543,Z543⟩,Z1287,(R u98 Z2157 98),Z3437⟩,⟨⟨(R (R (R Z771 u71 71) u77 77) u95 95),Z4138,(R (R (R Z771 u71 71) u77 77) u95 95),(R (R (R Z771 u71 71) u77 77) u95 95)⟩,Z1447,(R u109 Z2356 109),Z3706⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2678,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z962,Z1794,Z2753⟩,⟨⟨(R Z402 u71 71),Z4008,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1182,Z2028,(R u128 Z3115 128)⟩,⟨⟨Z572,(R Z4078 u126 126),Z572,Z572⟩,Z1337,Z2226,Z3525⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1525,(R u128 Z2478 128),Z3789⟩⟩,⟨⟨⟨Z175,Z3950,Z175,Z175⟩,(R u82 Z1008 82),(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2058,Z3195⟩,⟨⟨Z612,Z4098,Z612,Z612⟩,Z1398,Z2254,Z3613⟩,⟨Z813,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3847⟩⟩,⟨⟨⟨Z275,Z3967,Z275,Z275⟩,Z1064,Z1901,Z2932⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1264,Z2114,Z3324⟩,⟨⟨Z714,Z4116,Z714,Z714⟩,Z1427,(R u109 Z2307 109),Z3649⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),(R (R Z2646 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3984,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1113 82),Z1958,Z2995⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R u18 Z1302 18),Z2166,Z3458⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z4143,(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,Z1478,(R u109 Z2364 109),Z3722⟩,⟨(R u82 (R Z916 u66 66) 82),Z1751,Z2682,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1777,Z2700⟩,⟨⟨(R u7 Z320 7),Z3989,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1121 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3017 u126 126)⟩,⟨⟨Z555,Z4065,Z555,Z555⟩,Z1311,(R (R Z2196 u47 47) u59 59),Z3467⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,Z1500,Z2446,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3939 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R u34 Z1801 34),Z2776⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,Z2042,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3553⟩,⟨⟨Z796,Z4165,Z796,Z796⟩,Z1534,Z2513,Z3799⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z1021,Z1852,(R u128 Z2896 128)⟩,⟨⟨Z472,Z4031,Z472,Z472⟩,Z1224,(R Z2089 u45 45),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z617,Z4103,Z617,Z617⟩,Z1404,Z2259,Z3618⟩,⟨Z818,(R u128 Z1650 128),Z2604,Z3861⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,Z1074,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,Z1273,(R u34 Z2128 34),Z3335⟩,⟨⟨(R Z720 u77 77),Z4121,(R Z720 u77 77),(R Z720 u77 77)⟩,Z1436,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3680⟩,⟨(R u18 Z894 18),(R u98 Z1730 98),Z2655,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,Z1781,Z2733⟩,⟨⟨(R u7 Z362 7),Z3994,(R u7 Z362 7),(R u7 Z362 7)⟩,(R (R Z1151 u31 31) u55 55),Z2013,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z559,Z4070,Z559,Z559⟩,(R u82 Z1323 82),Z2211,Z3493⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1504,(R (R Z2459 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z982 18),(R u34 Z1813 34),Z2789⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,Z2046,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1381,Z2240,Z3564⟩,⟨Z806,(R Z1551 u126 126),Z2539,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3960 u126 126),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1051,Z1882,(R u128 Z2903 128)⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,Z1230,(R u109 Z2096 109),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z630,Z4108,Z630,Z630⟩,Z1412,Z2267,Z3633⟩,⟨Z823,Z1659,(R (R Z2620 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3977,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z2965⟩,⟨⟨Z539,Z4052,Z539,Z539⟩,Z1282,(R u98 Z2151 98),Z3388⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,Z1442,Z2343,Z3697⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2670,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3929,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z953,Z1791,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z399,Z4004,Z399,Z399⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2020,(R u128 Z3109 128)⟩,⟨⟨Z563,Z4075,Z563,Z563⟩,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨⟨Z788,(R Z4157 u126 126),Z788,Z788⟩,Z1514,Z2474,Z3774⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,(R u82 Z999 82),(R u98 Z1828 98),Z2872⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,Z2055,(R u61 Z3185 61)⟩,⟨⟨Z606,Z4095,Z606,Z606⟩,(R (R Z1393 u95 95) u123 123),Z2250,Z3578⟩,⟨Z810,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3964,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,(R u109 Z1893 109),(R u61 Z2919 61)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1248,(R u109 Z2103 109),Z3319⟩,⟨⟨Z694,Z4112,Z694,Z694⟩,Z1424,Z2272,Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3981,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1107 82),(R u98 Z1948 98),Z2978⟩,⟨⟨Z544,Z4057,Z544,Z544⟩,Z1288,(R u98 Z2158 98),Z3439⟩,⟨⟨(R (R (R Z772 u71 71) u77 77) u111 111),Z4139,(R (R (R Z772 u71 71) u77 77) u111 111),(R (R (R Z772 u71 71) u77 77) u111 111)⟩,(R u61 Z1454 61),(R u109 Z2357 109),Z3716⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2679,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z963,Z1795,Z2755⟩,⟨⟨(R Z403 u71 71),Z4009,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1184,Z2031,(R u128 Z3116 128)⟩,⟨⟨Z586,Z4079,Z586,Z586⟩,Z1341,Z2228,Z3536⟩,⟨⟨Z792,(R Z4161 u126 126),Z792,Z792⟩,Z1527,(R u128 Z2481 128),Z3791⟩⟩,⟨⟨⟨Z176,Z3952,Z176,Z176⟩,(R u82 Z1009 82),(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1216,Z2060,Z3196⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,Z1399,Z2255,Z3614⟩,⟨Z814,(R Z1632 u64 64),(R u98 (R u82 Z2587 82) 98),Z3848⟩⟩,⟨⟨⟨Z276,Z3968,Z276,Z276⟩,Z1065,Z1905,Z2946⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1265,Z2117,Z3325⟩,⟨⟨Z715,Z4117,Z715,Z715⟩,Z1428,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3661⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),Z2647,Z3897⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3985,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1114 82),(R u7 Z1965 7),Z3001⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,(R u18 Z1303 18),Z2170,Z3460⟩,⟨⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),Z4144,(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111)⟩,(R (R Z1495 u95 95) u125 125),Z2368,Z3724⟩,⟨Z917,Z1763,Z2694,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
