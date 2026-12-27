import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 123709622509781) (lf 3490145)) (node (lf 113810124972175) (lf 7852171315) (lf 1612345848116297798) (lf 133051511095326)) (node (lf 118208171548823) (lf 5436416009) (lf 7852679251) (lf 138555109113976)) (node (lf 88521357615247) (lf 123709085573265) (lf 3285391) (lf 88521357615247))) (node (node (lf 11208417415) (lf 12685025453) (lf 14832787611) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 66524279136297) (lf 136905372803273) (lf 123157785346106)) (node (lf 6789122479188201341064) (lf 13893214411) (lf 68727597867123) (lf 6789122479188201341064)) (node (lf 53328528777233) (lf 47834460741651) (lf 3490079) (lf 53328528777233))) (node (node (lf 5033385995) (lf 96768768688270) (lf 16980353237) (lf 100065222246416)) (node (lf 10403094675) (lf 102816283967642) (lf 1062978719843958954) (lf 117661569302606)) (node (lf 102814874558611) (lf 15906480331) (lf 1990871) (lf 102814874558611)) (node (lf 160532187676712) (lf 14564368595) (lf 3359031) (lf 160532187676712))) (node (node (lf 1171471) (lf 1080961228892078224) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 954862087519248530) (lf 1630279) (lf 1657386792527921232) (lf 133055940280416)) (node (lf 103914386186381) (lf 113813011087502) (lf 942139) (lf 103914386186381)) (node (lf 1035927981531660455) (lf 14564384979) (lf 3440975) (lf 1035927981531660455)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 123709622509721) (lf 3228003)) (node (lf 113811198697611) (lf 12685090997) (lf 15638257891) (lf 102266795671606)) (node (lf 118208171532435) (lf 14564270279) (lf 7718199347) (lf 118208171532435)) (node (lf 87971601793174) (lf 132505178579089) (lf 3482023) (lf 87971601793174))) (node (node (lf 9740205152083657170950) (lf 15906218125) (lf 14765670554) (lf 3309941)) (node (lf 6493974569610265067656) (lf 136901614280857) (lf 1117020816129196200) (lf 133053390143546)) (node (lf 7969822190145161576584) (lf 15772278987) (lf 139104664576181) (lf 7969822190145161576584)) (node (lf 123705863954589) (lf 16309199059) (lf 3309861) (lf 123705863954589))) (node (node (lf 13624254603) (lf 26941189365777) (lf 16980353181) (lf 117657408552976)) (node (lf 14161207443) (lf 139100906021037) (lf 139104396091627) (lf 131955220676686)) (node (lf 12550643867) (lf 15906611405) (lf 1761463) (lf 12550643867)) (node (lf 12081004712) (lf 14832836821) (lf 3522871) (lf 12081004712))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 123709823844560) (lf 1277980)) (node (lf 47830836387863) (lf 118211393167559) (lf 132507057856721) (lf 131956831289446)) (node (lf 6936696433977169445004) (lf 53331750412361) (lf 139104664527069) (lf 6936696433977169445004)) (node (lf 3825606697) (lf 118211661586583) (lf 3277139) (lf 3825606697)))) (node (node (node (lf 1543626759) (lf 837765199746654346) (lf 136903762026649) (lf 3506535)) (node (lf 113811198828687) (lf 1499191) (lf 15503777959) (lf 123157516910646)) (node (lf 118209782210711) (lf 15638077641) (lf 134706483716307) (lf 118209782210711)) (node (lf 1318945) (lf 132506252353681) (lf 3457297) (lf 1318945))) (node (node (lf 92919001391241) (lf 1360113478899384334) (lf 53332555767837) (lf 3424633)) (node (lf 7674638256168252850312) (lf 103916399648939) (lf 7315742763) (lf 1753174)) (node (lf 17044376608779) (lf 1053955576194228362) (lf 1117027414004367540) (lf 17044376608779)) (node (lf 88521223381137) (lf 16309182611) (lf 3359023) (lf 88521223381137))) (node (node (lf 11476885643) (lf 97318524526737) (lf 123709890863261) (lf 133050571571216)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 139104127639725) (lf 123159664394326)) (node (lf 10671579275) (lf 1504246261309063182) (lf 1693419988130267192) (lf 10671579275)) (node (lf 10847144907794660253702) (lf 16443416725) (lf 3227973) (lf 10847144907794660253702))) (node (node (lf 43433863667727) (lf 133603213615283) (lf 123709555343520) (lf 102265185058846)) (node (lf 30238650327047) (lf 127007083520135) (lf 132506990739664) (lf 131957099724906)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 139104597410012) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 66526426882133) (lf 3473751) (lf 15637749927)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 136903761928345) (lf 3285391)) (node (lf 7600842271574581174410) (lf 12416639155) (lf 13282160193960348811304) (lf 136351656640566)) (node (lf 7896026205551422750854) (lf 15638012041) (lf 16309182643) (lf 7896026205551422750854)) (node (lf 18144022437905) (lf 8855446076609906966672) (lf 3244315) (lf 18144022437905))) (node (node (lf 1138699) (lf 97318524477583) (lf 15101305045) (lf 3244411)) (node (lf 5570224147) (lf 103366643826858) (lf 129207851638955) (lf 1966192)) (node (lf 87421711769747) (lf 6241787981) (lf 2040039) (lf 87421711769747)) (node (lf 725166411895472272) (lf 6241820755) (lf 3522863) (lf 725166411895472272))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 1843297) (lf 100065759117336)) (node (lf 117108257235091) (lf 1679561) (lf 1080994218401956012) (lf 138552827412566)) (node (lf 6862900449933387776138) (lf 114912858300559) (lf 1024115) (lf 6862900449933387776138)) (node (lf 127004935774343) (lf 1540279456911474758) (lf 3162439) (lf 127004935774343))) (node (node (lf 87420906365063) (lf 133603213598867) (lf 15705358563) (lf 123155906297886)) (node (lf 100615582834835) (lf 1035945575462789254) (lf 132506722107568) (lf 133057014022256)) (node (lf 1288047087694594062) (lf 123709085573321) (lf 1139544861982818492) (lf 1288047087694594062)) (node (lf 12416524425) (lf 66526426882073) (lf 3318163) (lf 12416524425))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 119311441764505) (lf 3514795)) (node (lf 113811198713999) (lf 12416622771) (lf 1612345848116297766) (lf 136350046027806)) (node (lf 118207768879239) (lf 5973286921) (lf 7852679219) (lf 118207768879239)) (node (lf 88521357582479) (lf 132505178595473) (lf 3293443) (lf 88521357582479))) (node (node (lf 13355901063) (lf 11879686285) (lf 14832722075) (lf 3506545)) (node (lf 97317584773263) (lf 66524279136281) (lf 136905372803241) (lf 126456320278586)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 66528306159701) (lf 7969714099905612644488)) (node (lf 53328528744465) (lf 1522279351851835410) (lf 3522847) (lf 53328528744465))) (node (node (lf 5033517067) (lf 96768768655502) (lf 14832803997) (lf 102264245534736)) (node (lf 14161191059) (lf 103916399665309) (lf 129207784521898) (lf 123159127523406)) (node (lf 10537361555) (lf 13758980237) (lf 1990839) (lf 10537361555)) (node (lf 1417385) (lf 14832804051) (lf 3424567) (lf 1417385))) (node (node (lf 25840603766799) (lf 1466419) (lf 1585320401054597152) (lf 128653061865496)) (node (lf 1237015) (lf 56630687899719) (lf 1657386792527921200) (lf 136354475212896)) (node (lf 121508719763613) (lf 1712209) (lf 876603) (lf 121508719763613)) (node (lf 1035923583082487942) (lf 119311441748119) (lf 3457359) (lf 1035923583082487942)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 119311441666201) (lf 3359079)) (node (lf 96217938911367) (lf 12416622741) (lf 15638257831) (lf 1490998)) (node (lf 118209782145171) (lf 15638012103) (lf 16443662563) (lf 118209782145171)) (node (lf 87971601793166) (lf 132506252353737) (lf 3514795) (lf 87971601793166))) (node (node (lf 84122371432583) (lf 1433647) (lf 14765605018) (lf 3342709)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 1117024664621220008) (lf 136351925076026)) (node (lf 7969822190145161560200) (lf 13893197963) (lf 139104933028053) (lf 7969822190145161560200)) (node (lf 88521357598865) (lf 14295916691) (lf 3309863) (lf 88521357598865))) (node (node (lf 10403045515) (lf 62125695688749) (lf 139103322218709) (lf 123154966773776)) (node (lf 12013756563) (lf 139100906021021) (lf 132507057873101) (lf 133054732320846)) (node (lf 102815008776339) (lf 15906480269) (lf 1117025763931635894) (lf 102815008776339)) (node (lf 1368103) (lf 16443449557) (lf 3350935) (lf 1368103))) (node (node (lf 43433863536651) (lf 11289920815357093109778) (lf 1013430876934635680) (lf 113260167282716)) (node (lf 47832447000599) (lf 127007486189767) (lf 132507057856689) (lf 133056342933606)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 139104664527037) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 14430134423) (lf 3342675) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 1053937981860438154) (lf 136904298930377) (lf 3539303)) (node (lf 6420178585566483398790) (lf 1396146674501828630) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 7896026205551489900690) (lf 14027399305) (lf 134706483585203) (lf 7896026205551489900690)) (node (lf 18144022470681) (lf 8855446076609906966728) (lf 3490065) (lf 18144022470681))) (node (node (lf 110511187435657) (lf 1360112928808026126) (lf 53332555702301) (lf 3449251)) (node (lf 7674638256168252833928) (lf 103916399648923) (lf 7181459499) (lf 1835104)) (node (lf 32437673631771) (lf 1679437) (lf 1135041812513849524) (lf 32437673631771)) (node (lf 123705863938201) (lf 1089988771796639890) (lf 3440943) (lf 123705863938201))) (node (node (lf 13624369291) (lf 132503030849709) (lf 139103322218653) (lf 136349106503696)) (node (lf 29139004497941) (lf 1135011022027194524) (lf 139104396091597) (lf 126458199326806)) (node (lf 12550660251) (lf 1504246261309030414) (lf 1693419988130136120) (lf 12550660251)) (node (lf 100617059377319) (lf 9003002018649834406036) (lf 3260741) (lf 100617059377319))) (node (node (lf 87420906365067) (lf 133602810945683) (lf 1859683) (lf 1294366)) (node (lf 47830836371463) (lf 127008023109831) (lf 132506990739632) (lf 133056611369066)) (node (lf 1302559) (lf 123709085573325) (lf 139104597409980) (lf 1302559)) (node (lf 12416589993) (lf 66526963769431) (lf 3490135) (lf 12416589993)))) (node (node (node (lf 10134610055) (lf 11879686315) (lf 9150593986187843240136) (lf 3375473)) (node (lf 7600842271574581174406) (lf 828762948696850582) (lf 136905372803303) (lf 138550679928886)) (node (lf 1253401) (lf 8560262142083443769480) (lf 133605898215603) (lf 1253401)) (node (lf 53328528793625) (lf 8855446076609906933904) (lf 3359007) (lf 53328528793625))) (node (node (lf 1812062219) (lf 96218744414351) (lf 15101305037) (lf 3383707)) (node (lf 3422773267) (lf 103366643826842) (lf 129758144512202) (lf 1982578)) (node (lf 87421711769739) (lf 7315628109) (lf 2040023) (lf 87421711769739)) (node (lf 1008894837821505688) (lf 7852433491) (lf 3277107) (lf 1008894837821505688))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 53332287299617) (lf 102264782405656)) (node (lf 99516339658901) (lf 1745097) (lf 1135037413930401964) (lf 126458870415456)) (node (lf 51129237069845) (lf 114363102478534) (lf 1024107) (lf 51129237069845)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3244363) (lf 100617059360903))) (node (node (lf 96216999387271) (lf 1089971177462849682) (lf 16242229475) (lf 126454441230366)) (node (lf 118207768879251) (lf 1646665) (lf 1085497268139327664) (lf 138554572243056)) (node (lf 1288047087694561294) (lf 132505178595529) (lf 3162371) (lf 1288047087694561294)) (node (lf 15637881001) (lf 66526963769429) (lf 3375457) (lf 15637881001))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 123709622509769) (lf 3539297)) (node (lf 96217938911371) (lf 12685058227) (lf 1612345848116068390) (lf 138549069316126)) (node (lf 118209782161559) (lf 7047028745) (lf 64329148424243) (lf 118209782161559)) (node (lf 87421577519247) (lf 132506252353741) (lf 3326211) (lf 87421577519247))) (node (node (lf 13356032135) (lf 15906250925) (lf 14161633435) (lf 3539313)) (node (lf 114909770817679) (lf 101717107974297) (lf 132506789159081) (lf 128655343566906)) (node (lf 7969822190145161576596) (lf 15772262603) (lf 13724936101522781667380) (lf 7969822190145161576596)) (node (lf 88521357631641) (lf 14430150867) (lf 3227941) (lf 88521357631641))) (node (node (lf 9597722763) (lf 96218677297294) (lf 16980353229) (lf 1179664)) (node (lf 10403111059) (lf 139100906021045) (lf 1941613) (lf 126457662455886)) (node (lf 102814874558603) (lf 14832771277) (lf 1892567) (lf 102814874558603)) (node (lf 1482921) (lf 16443416787) (lf 3473719) (lf 1482921))) (node (node (lf 43432789811215) (lf 63225610018867) (lf 123709890961569) (lf 136349643374616)) (node (lf 17044108140563) (lf 56630687948871) (lf 1657386792527724592) (lf 138553498501216)) (node (lf 121508719730837) (lf 53331750412365) (lf 1702428836518248506) (lf 121508719730837)) (node (lf 1035927981128999046) (lf 14564384967) (lf 3490127) (lf 1035927981128999046)))) (node (node (node (lf 1006706695) (lf 129204361715851) (lf 136904298930389) (lf 3424615)) (node (lf 113810124955783) (lf 12685058197) (lf 128108608413863) (lf 113261912113206)) (node (lf 100615985488007) (lf 13490512009) (lf 16443662547) (lf 100615985488007)) (node (lf 87971601760398) (lf 123709085524113) (lf 3547567) (lf 87971601760398))) (node (node (lf 92918464454791) (lf 1360113478899417126) (lf 14094516378) (lf 3252619)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 1925227) (lf 138550948364346)) (node (lf 1269787) (lf 129206509461643) (lf 139104933028021) (lf 1269787)) (node (lf 123705863954585) (lf 16309215443) (lf 3326247) (lf 123705863954585))) (node (node (lf 11476787339) (lf 62125695688745) (lf 123709890928797) (lf 128652524994576)) (node (lf 14161240211) (lf 139100905971869) (lf 132507057873069) (lf 136353267253326)) (node (lf 10671579283) (lf 1695823) (lf 2039929) (lf 10671579283)) (node (lf 30239724216359) (lf 16443482325) (lf 3547567) (lf 30239724216359))) (node (node (lf 25840603750407) (lf 102816619602099) (lf 123709823844512) (lf 136349911810076)) (node (lf 47830836371475) (lf 113812943986823) (lf 132507057660081) (lf 136354877866086)) (node (lf 8117414157133615939732) (lf 53331750412305) (lf 139104664395965) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 972895731106496662) (lf 3359063) (lf 12416524455)))) (node (node (node (lf 9597689991) (lf 1053944578930204810) (lf 123709622395033) (lf 3309929)) (node (lf 7600770206283894702214) (lf 1396146674501730326) (lf 1908841) (lf 128655075131446)) (node (lf 7896026202252887867526) (lf 15638143177) (lf 16309313747) (lf 7896026202252887867526)) (node (lf 18144022470673) (lf 8265082710607389065360) (lf 3490073) (lf 18144022470673))) (node (node (lf 110512261243017) (lf 97318524510375) (lf 68725987057693) (lf 3539321)) (node (lf 1812111379) (lf 103916399583387) (lf 130307900334283) (lf 1884262)) (node (lf 32437673615371) (lf 5436448843) (lf 1135043461982617780) (lf 32437673615371)) (node (lf 123705863938193) (lf 1744981) (lf 3457327) (lf 123705863938193))) (node (node (lf 13624500363) (lf 97318524493969) (lf 139103053717661) (lf 138548129792016)) (node (lf 46731190542357) (lf 696397) (lf 139104396091565) (lf 133055269191766)) (node (lf 12550627475) (lf 1504245711217672206) (lf 1693419987324829752) (lf 12550627475)) (node (lf 96218610196615) (lf 1761367) (lf 3293509) (lf 96218610196615))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 194621209395299) (lf 113260301500446)) (node (lf 47832447049751) (lf 118211393151111) (lf 1085497268139327664) (lf 136355146301546)) (node (lf 17044242358287) (lf 132505178595533) (lf 139104597278908) (lf 17044242358287)) (node (lf 11879653513) (lf 53332287348761) (lf 3539287) (lf 11879653513)))) (node (node (node (lf 11208351879) (lf 12684992683) (lf 9150562459341049888920) (lf 3441009)) (node (lf 7600842271574514024582) (lf 1515577) (lf 132506789404873) (lf 1523770)) (node (lf 84628054252200188107210772) (lf 1663051) (lf 1099011914909499570) (lf 84628054252200188107210772)) (node (lf 53328528793617) (lf 8855446076609772716176) (lf 3440927) (lf 53328528793617))) (node (node (lf 5033287691) (lf 792729753094504590) (lf 16980386013) (lf 85771570872336)) (node (lf 5570453523) (lf 103366643761306) (lf 129758144512170) (lf 2031736)) (node (lf 102815008792731) (lf 14027432139) (lf 2039991) (lf 102815008792731)) (node (lf 1008894837821505680) (lf 6241820693) (lf 3309875) (lf 1008894837821505680))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 1585320401323098192) (lf 1245208)) (node (lf 117108525703317) (lf 1745101) (lf 1135039063399170220) (lf 128657893703776)) (node (lf 51129237069837) (lf 114363102478478) (lf 1024059) (lf 51129237069837)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3342667) (lf 127005875364007))) (node (node (lf 113809185431687) (lf 1482805) (lf 1892455) (lf 128653464518686)) (node (lf 87421443301511) (lf 7047028807) (lf 1990771) (lf 136355683172466)) (node (lf 1288046537603203086) (lf 114912858284177) (lf 3187075) (lf 1288046537603203086)) (node (lf 1400875) (lf 66526963769417) (lf 3440993) (lf 1400875))))) (node (node (node (node (lf 1204363) (lf 129205167038635) (lf 136904298930391) (lf 3162467)) (node (lf 113810124955787) (lf 16443154611) (lf 1612345298024710182) (lf 1425454)) (node (lf 100615985488019) (lf 14027399367) (lf 7718330451) (lf 100615985488019)) (node (lf 720663361889681550) (lf 123709085556881) (lf 3449251) (lf 720663361889681550))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 14765670602) (lf 3277173)) (node (lf 114910844690577) (lf 101717107875993) (lf 136904835670185) (lf 131953878499386)) (node (lf 7969822186296669536392) (lf 13758980235) (lf 139104664576213) (lf 7969822186296669536392)) (node (lf 88521357631633) (lf 118211795902611) (lf 3260709) (lf 88521357631633))) (node (node (lf 11476770955) (lf 1450033) (lf 14832738461) (lf 113259361976336)) (node (lf 12013723795) (lf 103916399599773) (lf 13429788191944845393964) (lf 128656685744206)) (node (lf 10537361547) (lf 15906513101) (lf 1892535) (lf 10537361547)) (node (lf 1482925) (lf 14295916693) (lf 3506487) (lf 1482925))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 123709890896033) (lf 138548666662936)) (node (lf 30238650343447) (lf 12027736546106405347334) (lf 1657386792259289136) (lf 128658296356966)) (node (lf 121508719730829) (lf 62127843434573) (lf 2072701) (lf 121508719730829)) (node (lf 1384489) (lf 14430134471) (lf 3539279) (lf 1384489)))) (node (node (node (lf 2617319431) (lf 129205167022219) (lf 123709622493337) (lf 3457383)) (node (lf 113811198697607) (lf 16443220149) (lf 15504007335) (lf 117659958689846)) (node (lf 118208171532423) (lf 14564335817) (lf 16443662515) (lf 118208171532423)) (node (lf 87421510402190) (lf 132505178546321) (lf 3293449) (lf 87421510402190))) (node (node (lf 110510650499207) (lf 1360113478899417102) (lf 1810525) (lf 3375481)) (node (lf 7674638256168252850316) (lf 1531963) (lf 7315742795) (lf 1687630)) (node (lf 17044376608787) (lf 15772246155) (lf 1135043461982863540) (lf 17044376608787)) (node (lf 123705863954577) (lf 14430134419) (lf 3244331) (lf 123705863954577))) (node (node (lf 13624270987) (lf 62125695688721) (lf 139103322218701) (lf 131951059927056)) (node (lf 14161436819) (lf 139100905906333) (lf 139104127639757) (lf 138552290541646)) (node (lf 102815008776331) (lf 1504246261309063238) (lf 1693419988130267224) (lf 102815008776331)) (node (lf 56628540203047) (lf 14832803989) (lf 3178821) (lf 56628540203047))) (node (node (lf 43433863536647) (lf 102816485367955) (lf 123709823778976) (lf 100066161770526)) (node (lf 47832446984211) (lf 118210990497927) (lf 132506789224625) (lf 138553901154406)) (node (lf 8117414157133615939724) (lf 62127843434513) (lf 139104127525053) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 1777753) (lf 3424599) (lf 11342766217)))) (node (node (node (lf 11208302727) (lf 3020251149) (lf 136904298930329) (lf 3244397)) (node (lf 7600842263877932630150) (lf 1396146124410372118) (lf 66528037642343) (lf 131953610063926)) (node (lf 7896026205551489900678) (lf 14564270217) (lf 16309313715) (lf 7896026205551489900678)) (node (lf 53328528793629) (lf 8855378520966094717072) (lf 3522841) (lf 53328528793629))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 12839492372788570325020) (lf 3187075)) (node (lf 3422724115) (lf 102816351084699) (lf 130307900137643) (lf 1917034)) (node (lf 10404224881745549475850) (lf 7315497035) (lf 2040051) (lf 10404224881745549475850)) (node (lf 123705863905425) (lf 5973385299) (lf 3506479) (lf 123705863905425))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 9298167940976408625308) (lf 86871619387416)) (node (lf 86321931657363) (lf 178126521466952) (lf 139104127393965) (lf 136353804124246)) (node (lf 12550627467) (lf 114912858300615) (lf 1121530463204868280) (lf 12550627467)) (node (lf 127005338443943) (lf 48934106587159) (lf 3342661) (lf 127005338443943))) (node (node (lf 113809185431691) (lf 133603213631667) (lf 133606435250403) (lf 117658348077086)) (node (lf 87421443301523) (lf 127007486173319) (lf 132506990543024) (lf 138554169589866)) (node (lf 1288047087694594070) (lf 114912858316945) (lf 139104060407996) (lf 1288047087694594070)) (node (lf 15637815465) (lf 66526426882121) (lf 3244381) (lf 15637815465)))) (node (node (node (lf 13355835527) (lf 15906218155) (lf 14832787659) (lf 3457393)) (node (lf 82209907429036952849072140) (lf 66524279136309) (lf 132506789404841) (lf 113262180548666)) (node (lf 84628054252200188107210760) (lf 1486246156249423882) (lf 2007157) (lf 84628054252200188107210760)) (node (lf 53328528777241) (lf 1728595) (lf 3473695) (lf 53328528777241))) (node (node (lf 2885902347) (lf 96768768688294) (lf 15101304989) (lf 86871082516496)) (node (lf 10134659219) (lf 846779546229620890) (lf 129758144315562) (lf 2064508)) (node (lf 10671595675) (lf 14832738507) (lf 1990887) (lf 10671595675)) (node (lf 1008894837687255184) (lf 7852433429) (lf 3326259) (lf 1008894837687255184))) (node (node (lf 918828892453707914) (lf 797232803100295312) (lf 1585320401323098144) (lf 117657945423896)) (node (lf 954862087250813074) (lf 14228750536) (lf 1974385) (lf 131956428636256)) (node (lf 121506572230805) (lf 114363102445710) (lf 942187) (lf 121506572230805)) (node (lf 127005338427527) (lf 1540278906820018198) (lf 3359055) (lf 127005338427527))) (node (node (lf 96217938927759) (lf 3825639475) (lf 57731273252903) (lf 131951999451166)) (node (lf 100615985504407) (lf 5973352521) (lf 7852679267) (lf 138554706460786)) (node (lf 88521357615255) (lf 132506252353743) (lf 3227907) (lf 88521357615255)) (node (lf 10994736881380184383498) (lf 66526963769369) (lf 3473761) (lf 10994736881380184383498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0e322824f0d0d 0xb7a382c36b069d 0xc1c1ae4707861e 0x1c0c273470986c2) (w 0x1c36031822e8e17 0x166a387c63b0c15 0x31415d459b8c76 0x1c4e1bb835c8e23)) (q (w 0x18d238ac6330c61 0x1c5e2d185530b1a 0x16c238cc40b05bd 0x18cc2fe45b18c76) (w 0x118c318c6310e37 0x153a38fc5530e3b 0x166c2fd4721892e 0x18ba392c17b0e47))) (q (q (w 0x1c5439047278c76 0x1cae31d85fa8e53 0x1702396c5890c1d 0xca421347278e4e) (w 0x1cc61d684268e5f 0xd7c399c33d0e0d 0x1cde31d861a8e6b 0xdde1bb837d05bd)) (q (w 0x185a2d1c58d0b45 0xb5c26385d10c5a 0x164e3018592898f 0x12ea30bc20b0489) (w 0x16c430d47398a22 0x16d4310859e8e77 0x1cfe07e818c8e7b 0x1d061b881a308c5)))) (q (q (q (w 0x1c2a39ac73506c1 0x9e4004470b892e 0x1d16088818e8e87 0x5e2305c7370c15) (w 0x39c0bd47478e7a 0x10f435f47498336 0x1324278474b8d66 0x11bc1e087328e9b)) (q (w 0x1d3e215842908da 0x11c23a8c4c90975 0xb2c34e4753882a 0x2440c547558d7e) (w 0x1d6630186008eaf 0x11c23adc6210bc5 0x180c2f2475d8716 0x170a3afc5b70bcb))) (q (q (w 0x1c8c23045c38b0e 0x50c0a380088ec3 0x1a8416586e48ec7 0x1d9e1bc82de8ecb) (w 0x11b4238844f0896 0x1d9e21d87668ed3 0xb7c227837308dd 0x1da63b48415081e)) (q (w 0x1dae227844b05bd 0x1db622283210855 0x1d3a38cc4030e31 0x16242da476f887a) (w 0x1dc61b982de8b6b 0x54400447738d5e 0x18ec2e04775829a 0x1de62c585c68eef))))) (q (q (q (q (w 0x109a3bdc5a1052a 0x1df621e846f0e66 0x16743bfc6330bdd 0x17b23c1c3dd0f03) (w 0x1e1631785ed8c76 0x18923c3c5c30b39 0xa5a3c4c4e70b1a 0x16e23bcc5a10ef2)) (q (w 0x111416f458d8b1a 0x1a3c1f986988f17 0x17b42fd46918d22 0x162e2c585a08f1b) (w 0x9022d0c0870315 0x16042dd478f8122 0xb5a2c0c5a704d6 0x32421445a78b9e))) (q (q (w 0x1e4607b81888b77 0x1a7400487938296 0x1e5e0ab82bc8f2b 0x223ccc153031d) (w 0x82c11f479b810e 0x53c042818e8f3b 0x1e863cd86ae8f3f 0x63a3d1c20b097d)) (q (w 0x5340c447a58122 0x1ea621e84288f4f 0x17ec31dc63b0bbd 0x12123d6c3530f57) (w 0x1d6c2cf47af8c1a 0x161e2c387ae8f63 0xa341e7816501c1 0x1ece3c1817a8f5f)))) (q (q (q (w 0x109a3dac6330bc1 0x125c24247b78656 0xf3c0af80e08f73 0x824120415f8182) (w 0x8c439e817a8f77 0x13cc18884a88f7b 0xc5427c47bf89ee 0x162430f47c1861e)) (q (w 0x87411384be8c3f 0x11c02680a88f87 0x1f160d28188808f 0x1f1e0e181c70559) (w 0x10a4216833f0661 0x1f260f9825e867f 0xb7a3e5c1ed03c1 0xbd41b047cd874a))) (q (q (w 0x1f460fd831a8f9f 0xaea3e9c36306bd 0x15ea3eac2830512 0x148c2a947d78c6e) (w 0x1f661ff85528a47 0x15ee2be857b0001 0xd7a2bec30705f1 0x16ec0c747db8046)) (q (w 0x1c9c2aa45bb829a 0x15f41ae4727852a 0x86c10a457d86c2 0x10a23eec2450486) (w 0xdec16f47df82a6 0xd241ad84dd0fc3 0x10b421583e7074a 0x1f9615185528fc7)))))) (q (q (q (q (q (w 0x1b06360853b0d99 0x121a3ecc2a30fb1 0x16242e24487839e 0x14402984c28b13) (w 0x7f426284bc8b8b 0x1fa619483608fcf 0x130c25d821f0fc5 0x15142a0847b0652)) (q (w 0x13dc18883948fc7 0x13c26147eb89e6 0x132425e47ed809a 0x177e39b85de8fdf) (w 0x13242b8473789ce 0x1fce2b784ba8fe3 0x1fd629c853708f5 0x1fde2a1854708f5))) (q (q (w 0x109c3c5c4410f15 0x1fee1d7842c8ff3 0x1ffe00487fd82aa 0x134041807d0422) (w 0x200e06481889003 0x10a2402c3cb0a61 0xba43c5480782aa 0x15c2404c361084e)) (q (w 0x902405c577051e 0x902406c21d0442 0x840f2480f83d6 0x2046120824503d6) (w 0x183a404c3e71011 0x13142b845898b12 0x204e28f85728c1f 0xeca40ac3a9084d)))) (q (q (q (w 0xdec1af4817878a 0x206e27684d89033 0xb0240ec49d09e1 0xf342bb481f82a6) (w 0x1d9e21c87669043 0x22411c37f08d1 0xca42164825811a 0x1cfe046873e904f)) (q (w 0x63a414c2a30d79 0x63a415c08d0042 0xeb4216482d884a 0x18ce319860c905f) (w 0x1dca179c2f306c1 0xb7a3b9c6af06f2 0x2343d048318876 0x71c13047a18d5e))) (q (q (w 0x13dc0fb84a89067 0xc5c16f44a989e2 0x101416f48358796 0x88416848378802) (w 0x104e20982de9073 0xa5241dc4391061 0x1dc22c4c4850b12 0x2441b0437986f2)) (q (w 0x16e63c485b88ee3 0xb5c00087d70b9d 0x15b414785348b9f 0xe2e1c582de8a6b) (w 0x11b23c4c0730315 0xb7420e8471068a 0x9dc16047d785b2 0x11bc187846c907b))))) (q (q (q (q (w 0xf2e1e58570907f 0x188a420c37108c5 0xc9421546238c06 0xca41ad4843888a) (w 0x211e21e8574908b 0x140c2c0c5810381 0x1e041ed48498502 0xacc0ac484b82ee)) (q (w 0x151423d484d8196 0x14c198484f8a82 0x5ea428c429084e 0x14c2429c2930f0e) (w 0xe5a42ac2870a26 0xb6c234846d036a 0xd2426d485785ba 0x21660a982ba89b7))) (q (q (w 0x54c21684b90581 0xd443d5845c90b7 0x1e34231485d86d6 0xb7a430c3dd10bf) (w 0x104a431c415081e 0xe141c5440d881a 0x13c411284da8717 0xa3c15c441389f2)) (q (w 0x1c8c2314865850e 0x1552434c17910cf 0x1c7624b83ff0e3a 0xd72407c80f0489) (w 0x12ea435c0530096 0x188c300486d899e 0x188e09f818a8c03 0xd3a437c32f0985)))) (q (q (q (w 0x117a438c4630f56 0x5da2f7c5ef0e36 0xdac270471b90ce 0x1e0e3c1817690e7) (w 0x83c41e487581ea 0x21e60f581e290ef 0x130a2ebc5d705ad 0x1cac2e0487b88e6)) (q (w 0x17ce30185f28b83 0xd6a2e4c5cd0b91 0x1172395c35d003e 0x1caa43ec4e10c02) (w 0x177c270487f86fe 0xbe2440c36b0e0a 0x109a441c35b0e56 0x5da442c3490682))) (q (q (w 0xd1c234488781ea 0x125c24048898692 0x17f43bf83da9117 0x17462e882d6911b) (w 0x223e192843b084d 0x11761ee878d08b9 0x131a2eac5d505ad 0x18c42a742198432)) (q (w 0xd443d58460898f 0x18842cf81789123 0x1941a985e38bc6 0x1eb63d684629127) (w 0x218244ac1570859 0xa4a44bc0e90336 0x11042b8489981ea 0x18363da860c9137))))))) (q (q (q (q (q (q (w 0x149c3dac44b0ae1 0x11bc1e48470913b 0x228621c872e913f 0x1c12451c76b0ae1) (w 0x126c278470585ca 0x22963c283d88937 0x215a29ac3cd0a69 0x160c0004857889a)) (q (w 0x16162c280008b07 0x702000c57f0001 0x16a40e0457f8b4a 0xb5e2e982d68383) (w 0x16422b2c6390ac9 0x180c2ca45918c42 0x165e2e685968b2b 0x17622d2c6370c0d))) (q (q (w 0x18b430445a98c6e 0x631680008b9b 0x17422bfc62d0afd 0x186416b45d18c5a) (w 0x163e2fc858e85af 0x17522c1c5f90b05 0x172c2d645d38bf2 0x16fe2e585be8b5b)) (q (w 0x21522c2c5cb0b09 0xd1c40d45cb878a 0xfdc1f885d28bab 0xfde452872087e3) (w 0x4522ecc3250975 0x87416945f98036 0xaec10e82128c07 0x1c06686078582)))) (q (q (q (w 0x18662c185bc8c13 0x18862a9878507b5 0x12a2316c3211105 0x178c1aa463789a6) (w 0x15d411384d88c73 0xaea3dac7b50e43 0x6d4237481b827a 0x84a42ac451070e)) (q (w 0x178c1a848a5809a 0x229e032836f0bc7 0xd3a310c0eb0c41 0x12ea454c4e10bbe) (w 0xb2c2ba48ab898a 0x22be10f84dc915b 0x22458c4bb0986 0xa8c31048b3803a))) (q (q (w 0x22d603c818c8c43 0x2245bc1530855 0x22e6212886b0e56 0x2245dc037024d) (w 0x1c842b848bd8206 0xc74096842a8e43 0x23062958570917f 0x230e1cf831d084d)) (q (w 0x15da458c3291161 0xa3c29848c5851e 0xf2a463c5710aee 0x232646383cb8792) (w 0x232e185830709e1 0x233627b831109e5 0xd3c01e80110b09 0xe8c2f5801186a6))))) (q (q (q (q (w 0x2e61ec83dd0172 0x22198c3410661 0x17dc21b45eb8192 0x132c2ec44378ba2) (w 0xd3c01e831e8ba3 0xcec10c45d986a6 0x86624b84e109ce 0xcee0ab832f0855)) (q (w 0x462ec80110bb9 0x222fbc2870a61 0x3dc00448cf8036 0xb04164821291a3) (w 0x15d428982ba91a7 0x2236446845e91ab 0xaea46bc50b0979 0x1ce43f848d98292))) (q (q (w 0xa1413d47398992 0x237616088db857a 0x1d3246fc76102ed 0xaf218ac30f062a) (w 0x238e10788e1828a 0x239621580cd0765 0xb7421d8325111e 0x23a61c5846e91cf)) (q (w 0x1822475c2e507b1 0x10042364609819e 0x2fc07048ed91d2 0xb7a05fc1290256) (w 0x22ba095c4470886 0x22be25d84c30692 0xb7a477c56f0579 0x1c1a208c4190822)))) (q (q (q (w 0x13c220cc3c9068a 0x239421347078996 0x23c60a1842891cb 0x15da436c32510d9) (w 0x15d2479c4d10592 0x23de29688f5858a 0xae415e80cb04f5 0x22ae18e88aa91f3)) (q (w 0x15da147c28f0a65 0xe2c3a642cf859e 0x1c1e1c587068a67 0xaf247dc34505bd) (w 0x13542b948fd82a6 0x22bc16e88e491ff 0xc2444149019162 0xf04397490386b6))) (q (q (w 0x241e19088e4920b 0x22484c21f0421 0x1cba485c07d00ee 0x241a486c3cd078a) (w 0x230416f490785ba 0xca448048c18f16 0x243e095842a9203 0x244616f84cf118d)) (q (w 0xd6a482c3c91209 0x172c2bc491385d6 0x10ac06688b8922b 0x34245cc3290e5e) (w 0x18c422f40d981b2 0x141628282928c63 0x10b248bc0f502f5 0x1c4a48cc3b102aa)))))) (q (q (q (q (q (w 0xdd43f047138646 0xb6419188828fc3 0xc541e582de8647 0xb7420d491b8992) (w 0x9e4160441b85b2 0x247e1598428923b 0x149c1d485750a3a 0x138430084629243)) (q (w 0x24961f984629247 0x10a23e9c2e10fa5 0xec447849278756 0x131e263846291e3) (w 0x134e16e84d3118d 0x139a494c34705bd 0xdc4420892b8c02 0x24be24b84e6925b))) (q (q (w 0x2442498c1070311 0x39c42949118ed6 0x24d621e88229267 0x17249bc4750901) (w 0x7f4117405d8686 0x24e610582c08687 0xb0249dc4770985 0xcac1ae493d841e)) (q (w 0x2506194835c927f 0xb7a4a1c55b0d29 0x10b24a2c451089a 0xa14160494782a6) (w 0x52415e4949857a 0x253643181b89297 0x90a4a7c2cb0aed 0x5d4430495180f6)))) (q (q (q (w 0x254e10582bc82eb 0x63a4aac4ef0485 0x25524abc14d01ee 0x794122448b8916) (w 0xa142ba4955901e 0x256e012824492b3 0x109a418c3c91061 0x1eca066c42b019a)) (q (w 0xf0421447b381d2 0x2441af43c98792 0x11e428e854a92bb 0x53c0a5800892bf) (w 0x258e3d5835092c3 0x224b2c38108dd 0x7c40f249678046 0x25ae0eb823e92d3))) (q (q (w 0x25b615e80cb0571 0x14c24b7c22109ed 0x14924b8c50d078a 0x16f4314826b0aba) (w 0xcdc27045bd8502 0x18442f28367069e 0x10a219bc70f0c36 0xdec1ad43678f16)) (q (w 0x25ce143827a8c53 0x233a305c60b0905 0x94c3df48cf818e 0x16e411849758386) (w 0x25de19e83948b73 0x224bcc28505a5 0xf0c47d497b818e 0x1e9a47dc42d0856))))) (q (q (q (q (w 0x82446e47a78212 0x25fe1a484dc92fb 0x242626189090975 0x224c0c1090311) (w 0xc3409149838212 0xd7418388fa861b 0xca4261498586c2 0x26261a2839c930f)) (q (w 0x1372147c56d051d 0x3240c7498b844e 0x1124215498d829a 0x234c15d498f827e) (w 0xecc1e1842a91a7 0x1c08a4991912a 0xf0c1d949938006 0x20661768818932b))) (q (q (w 0x265e16f83a906cd 0x1136238844d06f1 0xbe226bc4d70aed 0xc2417c49998616) (w 0x266e25084f085f3 0xd0625e83410985 0x1afa449c36f1125 0x1c431f499d8aba)) (q (w 0x18c323463f80ce 0xd4a4cfc63f0cea 0xdac49149a185ca 0x258e4b184629247) (w 0x3d41ed49a386d6 0x19cc0ce8644934b 0x10ec21549a78d66 0x1574372443b864a)))) (q (q (q (w 0x10d422f49a98d42 0x26b626684bc9357 0x26be0c880b3134d 0xd42429c0f510a5) (w 0x262c15e49b186d6 0x17824c5c341097a 0xb9438285878b0e 0x1abc03886729367)) (q (w 0xf642838480936b 0x120617285ed0e1e 0x141e07e808b0319 0x22ca3c8c14d0f21) (w 0x22ce120823f0096 0x22ca4dbc14f0579 0x14c24dcc2bd12da 0x7224ddc573079a))) (q (q (w 0x22c00449bd8402 0x18c42a949bf810a 0x27061f986b08c63 0xae24e1c0cf0859) (w 0x1fdc14c84bd044e 0xb943584299840e 0x14fc2a089c58d6a 0x272614482b8938f)) (q (w 0x272e0f981ed047d 0xb2426889bb11e5 0x22d60d588b491e7 0x14c24ddc2c911f1) (w 0x80c3ee48219042 0x13544ba49cd848a 0x274626884bc939f 0x203415e49d38406)))))))) (q (q (q (q (q (q (q (w 0xa0c4e4480d8402 0x14be410852e9393 0x20861b683710d91 0x13e24eac4cd0f7d) (w 0x18ec1a849d78716 0x276e26484f293b3 0x63a4c0c14b1301 0x277e08789dd8116)) (q (w 0x63a4f0c63b06a9 0x25c0c749e3803e 0x278e08789e293cb 0x53c0c5804d0579) (w 0x62c46782ba93cf 0x27a6172868c919f 0x20ba467c9e7119d 0xd2426c49e7809e))) (q (q (w 0x27b616282b893d7 0x257a4f7c20b0985 0x200c19f495f8a7e 0x27ac2ba4803800e) (w 0x7544a849eb8ae6 0x75403d823c92a3 0xe3416f423d84aa 0x841214387870e)) (q (w 0x94c0e449f18036 0x26b24fac25713e7 0x51c21549f78406 0x3c01449f9865e) (w 0x163c0e040298606 0x27c05082170052 0xe6416c839a8053 0x70616e83948143)))) (q (q (q (w 0x138a10bc36b08c1 0x9740e44303892e 0xcc091425b84b6 0xe6e165894a8733) (w 0x163e26488c50fe1 0x1a02462c78b0aed 0xb142b946818ac2 0xe2c234494b8a5a)) (q (w 0x27f63c5857493f7 0xb7a4ffc4c90ae5 0x5242144a01871e 0x281616685749407) (w 0x1882503c75f0461 0xc44255462187f2 0xfcc1fc86608957 0x19941fa86e29413))) (q (q (w 0xffc32f46659412 0xb741cb46e38da2 0x1b8c36b4a0985b6 0xd8c23446658cca) (w 0x15244e086bc8daf 0xc4c01b46e38a7a 0xb64431875c806f 0x7dc0f882429383)) (q (w 0x282e13782ba83e3 0x11c2506c43f0e9d 0xdac2314a0f906e 0x20c620288309423) (w 0x1752509c0fd0011 0xf3414745d5844a 0x126024805c851f 0x16f202ec5271135))))) (q (q (q (q (w 0xdec4cd43cd8a06 0x226e07e88b48b7b 0x225a45ac1c711e5 0x5cc4d7489787ea) (w 0x26be0e189d491e7 0x18b2401c14d1005 0x1104490462d85b2 0x264001809a9243)) (q (w 0x44c00281168133 0x44e003897c8137 0xd4a08bc21f09b1 0x1366172836d00ce) (w 0x5622fbc50f0bed 0x26120acc003000a 0x12344b4497d8652 0xdb432a448d804a))) (q (q (w 0xdb433549d58d9e 0x87c10a463d8c7a 0x121210ac4b700aa 0xb94377421f85ca) (w 0x151c0f144858d9e 0x1542be41e3838a 0x1bbe0cf86688cd7 0x11a250ac0511165)) (q (w 0xb6c16e83c3072e 0x286607f8188942f 0x12f425d80550421 0x286e1e880de8423) (w 0x2250ec08d1031 0x1b0a50fc107021a 0x1f6a325c64b06de 0xd0426e46c3811e)))) (q (q (q (w 0xcb42be44dd897a 0x82c4dc432d8006 0x288e101823e9443 0x23fa1a5c34b00bd) (w 0x20da297c4d50a5e 0x9b40e448ff88a2 0x5544e182ba944b 0x4c409785849387)) (q (w 0x4c60a4842a825f 0x2252513c5f307bd 0x9641204a29865e 0xaf41638a249457) (w 0x1ec1224a2d8582 0x28c617283de945f 0x22ca519c7ed0c2d 0xb9433a4a3582aa))) (q (q (w 0x2e617280b88ceb 0xa3e14784650aad 0xa8c1fc80eb0e4d 0x9a613482928e4f) (w 0x28de4e489cb0391 0x20ba51cc2c50575 0x25b251dc05100aa 0x73c3464a3d8402)) (q (w 0xe2416f4a3f8d8a 0x15842af86a49483 0x3d4073865e9487 0x16260e785888cbf) (w 0x197c32c80e90d1d 0x197e2e185e08cb3 0xd42347c1cf0f79 0x1c92522c22f0ebe)))))) (q (q (q (q (q (w 0xd52392c21700e2 0x29261728a4780e2 0x1de2525c0f50529 0x293e4438a4d81ea) (w 0x154427fc4ff0905 0x274610389d08aa3 0xa5a116c1fd0459 0x3ec45e426784ce)) (q (w 0x1b942ac86e0917b 0x1b862b086e094a3 0x1ae22dfc5bf0c55 0x1144431462b8e06) (w 0x1c0e0d6875288a3 0x1b523a9c1d50485 0x82c1cd46d58ab2 0x233e467818894a7))) (q (q (w 0x1b5436c4a55827a 0x282e0a08a0a94af 0x1e5a52cc1410575 0xec44034797841e) (w 0x1eee03a87ba94b7 0x1caa52ec3290199 0xca443f4a5f8652 0x132c19284be90ff)) (q (w 0x298e012836094c3 0x218a532c3730c59 0x127c4ed4a6786e6 0x15bc466878a94d3) (w 0x25a600e896894d7 0x15d2536c34710c5 0x103c1c34a6f8a1e 0xd72538c46d08de)))) (q (q (q (w 0x1c724c4c7091312 0x189c292471d86d6 0x1b403485828c4f 0x29ce29385748b07) (w 0x11ba53ac4c909ed 0x196433b4a778722 0x11b453688c88cef 0x13e2536c43d08de)) (q (w 0x1cf41174a7986fe 0x1fb4028898494f7 0x89425f4a7d8986 0xe245004a7f8436) (w 0x28061c7881c8713 0x29c2540c4a505bd 0x156c3804a71836e 0x18641354a838dea))) (q (q (w 0x1a6e4a1869a8c33 0x1a2a4a1c55b0d6d 0xb1c0e44a85922e 0x8244704a878586) (w 0x2a262ac86ba91c3 0x292a545c1451459 0x52451647878f0e 0xfcc1b686cc945b)) (q (w 0xb02546c45f08c2 0x4da301c2bb0c06 0xb0209bc0010b32 0x1cf4119459982ae) (w 0xd8c056473d82f6 0x156437e4a8f848e 0x2a462af86f68dfb 0x1a1a549c55b0db9))))) (q (q (q (q (w 0x2ec30c4a958416 0x186645986868177 0x2a5e2ad85590de5 0x49a243c2e5090d) (w 0x20343434a998062 0xaf44bc82c09537 0x82c5174a9d8416 0x2a7e0e58616945f)) (q (w 0x117a550c08f0489 0xfcc3294aa387e6 0x2492329ca8d08be 0x249231ec66d0c7a) (w 0x18f421a870113aa 0xdac327463d8ca6 0x1932323c8210c8e 0x1704149464d8ab6))) (q (q (w 0x193e54886fe8b83 0x902329c6fd0e01 0x19f237ec20104a2 0x1972410c6850ab6) (w 0x3ac32b48299052 0x26b2546c3d50cb2 0x1c40bd49ad840e 0x722552c0e91523)) (q (w 0x2ea553c2c9058a 0x157c37c4aa98502 0x15425b83309557 0x2ab62af86f08663) (w 0x1ada557c55f0d75 0x2ace1078ab18abe 0x21ca55ac25d14d1 0x85a300c2170c02)))) (q (q (q (w 0x175a495c36b1256 0x1182218c4330862 0x15643724ab7885e 0x73c50389a09573) (w 0x212605e8848940f 0x2aee0e48a251471 0x22363c55b0d8d 0x2afe0ab8abd82aa)) (q (w 0x1b2a327ca970c9d 0x3740b54a978ac2 0x15643544ac18886 0x296613a8a589587) (w 0x2e631d85ed0171 0x1bc210fc1cf043d 0x19a2562c6fb0ab6 0x289c2e34ac78eaa))) (q (q (w 0x2b262ad86be944f 0x19a2565ca750d71 0x2abc35b4acd832e 0x2a2654486be955f) (w 0x1a72567c55d0d39 0x5140044ad18ac2 0x2b5610d81c895a7 0x290c35485630de5)) (q (w 0x1aac2b186f48d53 0x19f42b186708de7 0x1a962ae86a48cfb 0x1bd62b1855b0d59) (w 0x2b5e34485630d29 0x1bfe2b0855d0dfd 0x1ab637f8ac30d59 0x197237fc32f0011))))))) (q (q (q (q (q (q (w 0xdac4334ac38336 0x1a742b186b690cf 0x2b6e24b86b495b3 0x2b763338aa50d09) (w 0x19b638084350cd9 0x2b7636c8add0d9d 0x1a9256fcacf0d7d 0x132410846a58dea)) (q (w 0x1bd435286f68423 0x1bd603889a28d4b 0x1bde2fd836d13b1 0x17ea4d1c20f0985) (w 0x12061b584630902 0x24b2273c61b09cd 0x1d1c11749d9849e 0xc9445788e48e8f))) (q (q (w 0x5440c54ae185ba 0x2b960a6893095c7 0xd2a573c087031d 0x8ac31542298452) (w 0x18ae1618a0a8697 0x1c42505c2911519 0x112c3da4711818e 0x14be0e3852e8897)) (q (w 0xaf23dac3c1142d 0x149c2254a178846 0x2a362e88ae08897 0x2642570c36d06a1) (w 0xb6c0e04ae9809e 0x6c57480088383 0x54c0c581891262 0x2ba60038ae895d7)))) (q (q (q (w 0x282233ac6750cf5 0x20142988469121a 0x190a298c43d108e 0x196a321c6510ac2) (w 0x227c20e46518ac2 0x1f5c1cb865b88e2 0xa140f1829a8faf 0x11b420788e883c7)) (q (w 0x201621e846e850b 0x1eca44fc2750011 0xfcc39448e980ca 0x1b941f986d88e53) (w 0x1bee2ac86fa8db3 0x19c234fca970d3d 0x1b8435046818d02 0x1aae2b086aa8dc3))) (q (q (w 0x1a8635085630db9 0x62a0cec19d1081 0x22cc4f346dd8eea 0x19ca420ca3b0482) (w 0x68c32249e79586 0x2a5e4da82329477 0x62a576c14b1261 0x279c0c889bf12c2)) (q (w 0x2bb60c889e715da 0x6320d3c1a71261 0x2bbe0c880ff137e 0x2bba578c1ab0f25) (w 0x2a223c9c1910f26 0x22bc0664a898a86 0xb2455d48af8652 0x28e44de4aef857a))))) (q (q (q (q (w 0x29640044af38582 0x1662470c2cb11c2 0xcbc55845998412 0x29662a186bb1322) (w 0xcbc477c8ef097d 0x157c35b8ab30676 0x55c00485430d76 0x1fcc0664af58012)) (q (w 0x234c15d8af78652 0x1ac424086af02aa 0x2bd400382750a92 0x125c2a1847b0d76) (w 0x2bd632e83ff0d6a 0x19a44b082cb119d 0x2bd40c8819f13ce 0x1b8c4ec4af58cba))) (q (q (w 0x258450c81ab0c8a 0x2ac257cc6b5092e 0x55c52c48e391c6 0x41608280f90012) (w 0x1abc03b832d1561 0x276432286b10902 0x296635d86b5092e 0x10ac38c87af024d)) (q (w 0x1ada3d7c32b0eda 0x157c18e84c5097e 0x1ebc35786f51246 0xaf457782a70062) (w 0x4140048a591566 0x1ad424b89d90c8a 0x2bdc35741058d76 0x234c15d86b10902)))) (q (q (q (w 0x41400382750a92 0x125c2a186bb08f6 0x1ad43438af90ce6 0xa9c54c4105957e) (w 0x2bbc1028aba854f 0x41637181048903 0x9dc00488e30d75 0x19a416582bb04ea)) (q (w 0x64450c8673032e 0x19a40a08ad28deb 0x1bd44b08673032e 0x4165448af5020a) (w 0x65e174876d05bd 0x2642174c2cb14a9 0x227c15d46f58a92 0x41608286b88f5f))) (q (q (w 0x10ac1cf842f1119 0x158435d488d885a 0xfcc2a486b091c7 0x28ee51d865c94ab) (w 0x1e260c88a190f12 0x158450cc5430d75 0x4160828a598d3a 0x2a6606b81b10241)) (q (w 0x19a407f819f0cb9 0x12c0c8813b031a 0x4ee566867281ff 0x1a9c2b085430df1) (w 0x2aee12a81c88d4f 0x1aec0e98a331561 0xb0413b847b0392 0x74c2404acd8412)))))) (q (q (q (q (q (w 0xb2456644819466 0x28ce10482bd058a 0x1584566c5430dd5 0x83443746a38d46) (w 0x2a245198a5890df 0x150c3544a33820a 0x11cc30584e295a7 0x2b4c25f84c3098a)) (q (w 0x22cc12282470396 0x12c0298007092e 0x414519815700a2 0x9d4160460b8d6a) (w 0x2aba577c20b1467 0x2bde5778af58a86 0x1314321837110f9 0x15f425d842f0106))) (q (q (w 0x190e23d8329019a 0xb9449188ab10e1 0x11ec321869f06d6 0xfcc56985430c87) (w 0x1a7e24b8af70d62 0x2bbc373855f1599 0x242a4869f0d46 0x1ac234fc60b020a)) (q (w 0x150c2a486a90c86 0x5543518a55092e 0x414305869f0012 0x1e4c470813a8c17) (w 0x1124214464395da 0x190e3218a588d3f 0x182a351c1430011 0x182e0828a890c86)))) (q (q (q (w 0x11ec37c84811559 0x1a9c10482c104ee 0x1bc42a18aaa8903 0x1204353800915de) (w 0x41630581051512 0x182c0828abf0d4d 0x12060428744820b 0x1b2a082c1050d79)) (q (w 0x1d4515460b85ca 0x78e3ea81e28c87 0x1baa353caef0011 0x18dc16f460b8c16) (w 0x1fbc10e852e8d97 0x74c11f46eb8422 0x87410841d384ae 0x1c4c846f18fde))) (q (q (w 0xcbc4c846f980aa 0xaf23a2caef0d4e 0x29d237cc7af0df2 0x1e6404b80a50146) (w 0x83c50f8aeb0652 0x13243f785490976 0xa1e14389588f27 0x21f63f8858f12e1)) (q (w 0xa6a455c9c50d5d 0xb7c466887903e6 0x78c10e84b70392 0x9d406483ab0582) (w 0x10ac19d87af0012 0x193c2e886ad0852 0x22ac1ee487988f6 0x59416948e181c6))))) (q (q (q (q (w 0xb0410e80d103c6 0x1b5456e416584ea 0x17ec2d185ed11c2 0x3e450f845f0c0a) (w 0xca40b280f90cca 0x10b43d785490012 0x1a1c356864f1452 0x11640828879085e)) (q (w 0x12142ac860a81f3 0x17bc1ec82e10c52 0x243c2a48a5707e6 0xe7c20f83c308ae) (w 0x116443c842f01f2 0x11ec082864f0ba2 0x3e443786a681f3 0x3e623d86ad0c9e))) (q (q (w 0x27820b2c89f11a5 0x17ec35789b51156 0xca4371842f08be 0xc7455785490f26) (w 0x3e423d8429085a 0x2aba2f7c687020a 0x17bc07c810510fa 0x59430486f48c17)) (q (w 0x17bc305841f01f2 0x17bc305841f0ea2 0x59607c847b020a 0x4140b286eb0d51) (w 0x13e207cc0f908f6 0x1d1452c416584ae 0x150c07c8549155e 0x1afc21a866881f3)))) (q (q (q (w 0x3e42e28abc886b 0x17be356864f08f6 0x15f2305cabf01f1 0x1aa2029c0530096) (w 0x50c16846d58c16 0x108c004858f0aee 0x1bac2e284bb12ea 0x17bc30586d50992)) (q (w 0x150c07c810508f6 0x24c43c4800881f3 0x3fc00441438322 0x3fe0c88ae50286) (w 0xabc37c85590ea9 0x3fc09d86bb0a92 0x17be34f86be8287 0x50c305c8e30d39))) (q (q (w 0x4ec3b1854301f2 0x191207cc0f901fe 0x290207fc6690342 0x11c56080af0066) (w 0x964321805700ea 0x2be190840c808f 0x50e19488fb1089 0x228a0d0c2890535)) (q (w 0x2b9a321c2d9099e 0x55c4c846d582a2 0xc9c21346f5800e 0x1d160a689268df3) (w 0xc9e19381570855 0x21423aac3af100d 0x163411946f98df2 0x20dc1f0888e8ec7))))))))) (q (q (q (q (q (q (q (q (w 0x1e4e19586f48f13 0xde233bca0b0ced 0xdfc43cc3730896 0x228e0a988ce90fb) (w 0x244441b83ad111d 0x264c0c743ad8802 0x2c4111805e919f 0x8244aa40ab8156)) (q (w 0x88e3f6818a8163 0x382470c2f70fd1 0x238e09181290516 0x249e2bb82b50979) (w 0x1a2a4acc8290d15 0x19cc4da86b50d1e 0x25c603286548d1f 0x19ca4bac2590c89))) (q (q (w 0x64e334865d0326 0x1c9237bc6f708c1 0x11c2392c19b01ce 0x1aca1c6c38d036e) (w 0x1dec0bb49918276 0x35c07d81228ef7 0x282e26488cc93c3 0x26f251dca3b0d65)) (q (w 0x290615e82bb04e2 0x84a52ac7430c0d 0x2252bc05700b2 0x11cc4844a898412) (w 0x8b6123822c9213 0xd2c1b780670b71 0x23122dcc6b90c8a 0x128c2784aab8992)))) (q (q (q (w 0x2ab6120868689e3 0x196632c86770cdd 0x101c1bf80af1205 0x19de3c083de815f) (w 0x2afe00f80150635 0x79210fc60d043d 0x20ec2344ac1803a 0x8fc4b48240959b)) (q (w 0x2b4e032817a92d3 0x5e256ec1bb0151 0x29ec0bd4ae58266 0x219e4338a9094f7) (w 0x173a573c2e106bd 0x25ba1dec3bd016a 0x2d40bb45cf89aa 0x2ca05ac0e5023a))) (q (q (w 0x1ab2072c1230832 0x57c091496f9406 0x53c49e415f88da 0x193e473864e927b) (w 0x203a473c0071429 0x2bae3438a158416 0x9aa3d6c36b0f59 0x2112135c5250b7e)) (q (w 0x1c32292c30f0612 0x76c30b45bf849e 0x2a8404480088e1b 0x9d406282c095db) (w 0x2bbe0cc865c84eb 0x72257bc0f90d79 0x2be6104880d101e 0x1bda2efc5df06a1))))) (q (q (q (q (w 0x13344c546f786da 0x1e9419f44cd897a 0x2bee08789829317 0x1b2a57ec67702f9) (w 0xb741c28707093e 0x2a04299438585b2 0xd3e1b1834e893f 0x15d2299c9750d0d)) (q (w 0xc33549758512 0xc8a335c213114a 0x16f43f082df0936 0x128c0f984f88647) (w 0x206224dc4a30aae 0x1fdc4af4aff957e 0x3ac345495f8a3a 0xe1c2374b018cba))) (q (q (w 0x185c3434b03835e 0x2c1e0708122960b 0x2c2622981a908d9 0x18e2585c4a109f1) (w 0xd9c18e8b0d825a 0x13541674b0f884e 0x14b44ba8556859f 0x1aa24bac4e90392)) (q (w 0x15a424d4b1191f2 0x126a589c1c90b76 0x20640e482df0a56 0xd741958b130012) (w 0x2c42589c53b0c5a 0x19ac0e4849b0ad6 0x14f429b8b130122 0x2c4e26485390a76)))) (q (q (q (w 0x1d1616f878b0e89 0x12842ab87d50d51 0x14dc004814d0e8a 0x132429c853b0c5a) (w 0x24fa58acb130a5a 0x20b41e9493f810e 0x27f41af828d0046 0x1cac04682df0f16)) (q (w 0x2c4c2968b15143a 0x14e449f853b0c5a 0x16f62de88c087a7 0x13240e488f70d51) (w 0x1e2c26a852b0936 0x18b42de853705be 0x126c0e4472b8a76 0x2c4224dc4d50ad6))) (q (q (w 0x126c0e482570cd6 0x14f4264853b0a6e 0x34224dc4f909aa 0x1aa2068c41f0846) (w 0x10b2068c0d11386 0x241d9886b0656 0xaa42ba809b01a2 0x155c141828b0512)) (q (w 0x128457f849b0a5a 0x13241e9872b05b6 0x14ec31685bd09aa 0x34629c85370a7a) (w 0xa0e26a856f12e9 0xa0c1ba837b1181 0x1354462428381a2 0x34414181c906f6)))))) (q (q (q (q (q (w 0x7cc4ed8aae8507 0x1f8429b852b0aae 0xa0e06882830946 0xa242ab84e91181) (w 0x27f4296837506f6 0x3441bd82830a5a 0xa0e29b8aae81a3 0xf6a144c0d10d5d)) (q (w 0xa121bac3f901d2 0x11b21e9c9c1128a 0xf3c070449b887e 0xb6c1878b06879f) (w 0x84c45288ce89d3 0x139425885be8aeb 0x93c2cf861f0b6a 0x89c1128a208963))) (q (q (w 0x1aa63a980088b7b 0x1cae1208ac1047d 0x1dba3b4c1ad0ed1 0x33c13d476f82a6) (w 0x23161b8846090d7 0x1dac1c6c4150719 0xc943d1476b94e2 0x1fd425e47a3899e)) (q (w 0x24fe229846c919f 0x15ca4bac1df1541 0x1fba432c2c510ca 0x10442ab4a1d8416) (w 0xf4e0d983d29443 0x1fba550c90d0fe1 0x4ba116ca75045a 0x3c60bc817b01e2)))) (q (q (q (w 0x252560c3250261 0x90447388b30296 0x239e41d846c9167 0x204257fc15312f9) (w 0x204610481130a7e 0x12aa583c7e90fb9 0x14e424984ef03e2 0x2554248824483e3)) (q (w 0x158434444918122 0x1a2626488c68957 0xf6416a83a10021 0x158c31d85ed0172) (w 0x4617284630bf6 0x1aca16ac4050759 0x83c46d43a19586 0x14d421443ad927a))) (q (q (w 0x143c28684058576 0x15bc26d45358a6e 0x2a4c37244db844e 0x70c26a87be8ac7) (w 0xbc617884928dcb 0xa223dfc25712d5 0x132c19142899236 0x1f843c58aa08647)) (q (w 0xca453e437b86f6 0x177e2ef84e48997 0x1c0aa8609067d 0x236e22481308c13) (w 0xe6253ec7ab08c5 0x215c1c943998362 0x29d40fb874c8727 0x2a4e122868690af))))) (q (q (q (q (w 0xecc06480c3024d 0xd420882ab0a76 0x1c2201ac2db05b2 0x4f415e42ab8652) (w 0x5040b442bd8596 0x103c20a89109543 0x206e165881a9223 0x18824dbc20f136d)) (q (w 0x2882310c5030a12 0xaa44a5852d099e 0x184c31a85508553 0x3d433b8916899f) (w 0x74c4f9823e8a5b 0xe8433c426d84da 0xb2426b455193ce 0x1ec452344d7889e))) (q (q (w 0x192c36f49f39522 0x2a44d346478c8e 0x156435f40a98322 0x1b7e10584bc8c97) (w 0xfd4510c0eb07b9 0x14e0018052948f 0x2b0e1b0833d06bd 0xd7a588c37f1009)) (q (w 0x1b1c3674b138106 0x2c564a186be8d8f 0x28d258bc2570391 0x71c4dd4b19856a) (w 0x275e54089d69377 0x1f0616f87c113f5 0x1e4a269c44509a5 0x172c16047938a92)))) (q (q (q (w 0x10ac19380550e42 0xc9e0ab843d0852 0x14ae16d852b13f9 0xd9a2e5c08d031d) (w 0x13e24fec2db074a 0x107c1f644a38946 0xdac10c82169503 0x4040d581888433)) (q (w 0x4340c7410182a6 0x1a1a58dc1530116 0x10f42364b1d83b6 0x1a7c4c84b1f835a) (w 0x22fe45f83549643 0x1aca46cc2cb11b1 0x200a591c191100a 0x6c45280090eae))) (q (q (w 0xb040c4818b009a 0x644164899102a6 0xaec0a989909007 0x116446c8803164b) (w 0x1912591cad91646 0x6563348673032a 0x10f43b7819314e2 0x1dbe46c81911006)) (q (w 0x211c2bb85271251 0x1dbc592843d107e 0x2c8c0c88aaf11b2 0x1dbe4a186bf15b2) (w 0xe82383c2dd0e0d 0xb7422543a18236 0x69e09c81a68897 0x1b7a37cc7b70df1))))))) (q (q (q (q (q (q (w 0x21b454645bd8b7a 0x13a618984e88f6f 0x2be2401c4171221 0xb6c1c94911829e) (w 0xeb600383ac8727 0x902023c1b1008d 0x153407c41b18416 0x9060ab8ae881f3)) (q (w 0xb52420c0071081 0x21448842d5880e 0xe4e16e8392880f 0x1332023c147008d) (w 0x150435844cd8416 0x126443382e69223 0x2f414b847f03a2 0x18542f485a90746))) (q (q (w 0x174c16b85a70b5a 0x117c21983b90862 0x21242a942e785fa 0x10144af42fd87b6) (w 0x154c0098aa88747 0x101601d8a4b1132 0x2aba219c0710d0d 0x14d428e447f8a7e)) (q (w 0xb94032852c8933 0x16b604787528b53 0x1ad22e9c0fd13b9 0x1ae424b85e98a7e) (w 0x26f435e82570aaa 0x18561ed85ed0c5e 0x10f42b885d508d1 0x90c30a83ef0cca)))) (q (q (q (w 0xb0451c83d5155e 0xe7c58a8af512b2 0xf54557853512be 0x14dc0c7802101c6) (w 0x2bd41ea8115155e 0x15b42144615831e 0x63c30a80c912be 0xaec557853707aa)) (q (w 0xec400442bb962a 0xaec048808b067e 0xaee1608209155e 0xa041df80b704d5) (w 0xa8c3f2811d0526 0x17242cb83f901d6 0x2de2f6862f0bea 0x15d2135c1530575))) (q (q (w 0x54c42c82c10592 0xf5458a8af504d6 0x1d2c1f9888c84d7 0x38c29b82818d7a) (w 0x229402a818f0856 0x159c3b78aaf11a6 0xb0458a88590592 0xec44c5405582a6)) (q (w 0x8242e9800901ee 0x2abc0a982c100aa 0x4fc3e2405584d6 0x15602a8ad881ef) (w 0x9ae0e784970e4d 0x1af215dc2830d79 0x271c4f943bf8a6e 0x1a1c55d8b188adb))))) (q (q (q (q (w 0x15dc18e82c90ada 0x15b622288850ff2 0x1ae42bac8a70c89 0x1b2c18e812d0ada) (w 0x15b629f87f9067a 0x1904587823d0865 0x72400488a705ca 0x15b407a86970d26)) (q (w 0xcf416482b50d96 0x22143fc8577063a 0x14fc2a682df088a 0x8f60aa8157025a) (w 0x166c2fd8aa30d65 0x10bc21e868b110e 0x2bd411e82d910a2 0x149c294834d0ede))) (q (q (w 0x257c29a812d162a 0x2abc15d854d07aa 0x8f602a867315b2 0xa0634580f50501) (w 0x19ca219c0f51461 0x1dbc57a854d0502 0x108415d80550ace 0xa0611e841f162a)) (q (w 0x12c43bd81e703a1 0x7240058ad30b52 0x1ae40048645025a 0xd8c19e88fb1016) (w 0x22244fd832714e2 0x1acc2d584d708d2 0xfe41f983f10cba 0x1adc07a854d07de)))) (q (q (q (w 0x245a0e8c2df0666 0x168c2e4862f080a 0xf6c42585f50bda 0x2abc27e81d103cf) (w 0x2c543b780f5055e 0xec41cf82bb15b2 0xa04557823d0752 0x1a2a0e8caf50d16)) (q (w 0x1434390432795ea 0xa0411e8b15155e 0x1aca0e8c1d105b2 0x8f41d481d113f6) (w 0xfcc1f78281155e 0xc9c07a81e70576 0xabc3b78aaf09fa 0x8f41cf82bb15b2))) (q (q (w 0x1aa20e8c0550ce6 0x1ae42cc8af304b2 0x2a4450880610d0e 0x4b42d185fb122e) (w 0x269442585f50bda 0x3d43b586b307e6 0x19142d485e883cf 0x2564339868b03ce)) (q (w 0x8f41cf83b103a2 0x2c543b78af5155e 0xaec2a68ad900aa 0x208c43c846883a3) (w 0x19743b6886283cf 0x269442580b7025a 0x2de1f780f50ace 0x149c190894d0ef9)))))) (q (q (q (q (q (w 0x2dc1cf895f084e 0x13f421e88d903ce 0xf5458a876f155e 0x153456c82af00aa) (w 0x1abc57a868b0576 0xa8417340b783a2 0x170c2fd85530a9e 0x2c2ce859b0e2a)) (q (w 0x4b4004888710ea 0x10a437c851f0cd2 0x13f41cf895f1406 0x3d42a683d50ede) (w 0xaec1f98af50d16 0x8f65578ad914b6 0x2440c876d132d 0x67419580610d72))) (q (q (w 0x168c2fd842b122e 0x212c2fa85ed025a 0x2abc52d823d134a 0x3d456c8b150ede) (w 0x7443578af50d16 0x2dc35983f30c8a 0xe7c1d1419d8576 0x17b444389a5025a)) (q (w 0x2a8c30285fb0b46 0x1acc1f9819d085e 0xf543b78aaf016e 0x1a2c15d854d15b2) (w 0x18457340b795ea 0x168c2f6891707ba 0xddc1f986050bf6 0x10bc220874b1546)))) (q (q (q (w 0xaec58a85670ede 0x1abc57a868b01ea 0x1c5a0cec0b703a2 0x79c443895907de) (w 0x1acc28f812d0ed6 0xe7c11e895f0852 0xf5458a876f155e 0x2bd434582bb0a9a)) (q (w 0x67405b81d10d5e 0xa06176835e847b 0xcac1be80610012 0x1db42158997122e) (w 0x212c2fa812d0b46 0x3d458a876f134a 0x296c05b8af50d16 0x7443578ad9033a))) (q (q (w 0x1aca05bc23d155e 0x2dc1f783f303ce 0x2c5455786af033a 0x15433981d10576) (w 0x1c24494835c80ab 0x2abc02a8910816f 0x7464b88684833b 0x8f617285871341)) (q (w 0xab2150c2870391 0x1bf434341fb83f6 0x80e101872a8577 0xb9e4d887ab042d) (w 0x252190c92b0d5d 0x2ea193c005000e 0x5bc4c840bb84fe 0xd2c3a3427f8322))))) (q (q (q (q (w 0xcf607d8a988667 0x28121d1c71913c1 0x2bb412243f18a52 0x10ac4ca842c880b) (w 0xde43b38814888b 0x2c0a258c8450652 0x2226bc6b30e96 0x2b62286c5d312ae)) (q (w 0x1b0c416452782a6 0x6fa29ac09106ba 0x29c2ea841f129e 0x27c43ee86bf0ee2) (w 0x1e94415855b0046 0x263400485350d6e 0x298c3ee454d8122 0x242a68153084a))) (q (q (w 0x17ba2a6c091131a 0x1f7c3b381bf0ab6 0x27c435b87dd014e 0x1434413882b0d86) (w 0x15b604887a50eae 0x1fe44ce45278a4e 0x24429383290e12 0x149e2b681530d3a)) (q (w 0x15b60108023160d 0x1e9441380c70339 0x149e29387750012 0xdfc1e287211591) (w 0x107c35b854d06f2 0x8c3b88ac30fd2 0x2429a87a50a1a 0x14362938091131a)))) (q (q (q (w 0x11ec16888471161 0x9841d483c5038a 0xdce43f837906e6 0xb4428885791339) (w 0x241c1a381c50976 0xd1e34e839d04c2 0x1f8425d83a908f5 0x29c1b9834709da)) (q (w 0x9412187dd139a 0x1c241b082f505ee 0x149c21284210a6a 0x54c09f877502a2) (w 0xcac4c242f58122 0x24417a850d068f 0x1dd40a8856c85eb 0xbd40c5818d02a6))) (q (q (w 0x289c14b42f58122 0x1e3c10a84f286e7 0x7c210ac0910362 0x12f20f8c4b9046a) (w 0x13b40f88245091e 0x25742458771042a 0x3d433d41f18122 0x75434342158d26)) (q (w 0x3fe07f86b283ab 0x8d635c836b0d5d 0x128a245c02b01fd 0x197c52544a384ae) (w 0x149e29b860a8a1b 0xf644d289e90429 0x8561ec867507b6 0xf66508878d11d5)))))))) (q (q (q (q (q (q (q (w 0x64a29ac3f31221 0x524506454d8596 0x161e41d846e8adb 0x35c5504599871a) (w 0xe1c1c883928b53 0x215450788370702 0xe4e0578acc8723 0x16ae24b87371341)) (q (w 0x162617280f50b11 0x93e033824f140d 0x1ae435a892f0d79 0x4a414581228ba7) (w 0x17564a986868517 0x127e264889d093d 0x99a2f7c707106d 0x14141ed40ef81de))) (q (q (w 0x2c7a133c5ed0eee 0x9c40ce450590c6 0xb741914615955e 0xb7c3f08b0a8647) (w 0x23140ae809e8c83 0x1ae4334817906e2 0x1d642c585930ce6 0x57622a8a72813f)) (q (w 0x1afc3a582d508d1 0xdac2ac83718d66 0x246a22ac6bb06c6 0x15244ac459389a6) (w 0x1af435a865d0e3a 0x67c56388a28cbf 0x158432f819113ce 0x67e32e86bb0c16)))) (q (q (q (w 0x197e482852505bd 0x1a160308a9f0d39 0x4da354c74d0d71 0xa5413480130076) (w 0x17243a48177016a 0x154c31a85a30b2e 0x1d3435f85211356 0xe841ff846306c6)) (q (w 0x1a12361c0e708b2 0x17243a4829504d2 0x242a134c0e70b46 0xca44a08645019a) (w 0x1b0c35c82350e82 0x15541b1842f092a 0x181431a846308be 0x1a2c35e83ff04d2))) (q (q (w 0x197422c83a112b2 0x2504030893284d3 0x1afc3a682350a06 0x1f642aa8521092a) (w 0x11641d083ff0c6a 0xc041de452186c6 0xa5400980690603 0x1d240bb811f023a)) (q (w 0x14842d185970b92 0xffc231845f0672 0x4e07384590742 0x1f6429185830799) (w 0x1c543a480b50526 0x17f42d185970b92 0x9a434380130c0a 0xffc22c83a101ce))))) (q (q (q (q (w 0x256434586bd0cba 0x1a642784c28027 0x9a653a885704bd 0x18cc11984b3090d) (w 0x73c2f385e10b1a 0x156c3a588b68743 0x136418e84ad15b2 0xe8617283a106aa)) (q (w 0xefa1dec4ad08fd 0x11fe2fd83cd9546 0x672259c9170b36 0xacc53745218a32) (w 0x1adc2ad86bf0852 0x14862908ad9033a 0x12ce33989910965 0xe861d083bd0d69))) (q (q (w 0x1a1c32287a100c2 0x112425989bf00e6 0x1484217874b087a 0x20bc35f868b0d62) (w 0x67456c855b04ee 0x13c00380610d6e 0x53441342778096 0xef635787a10762)) (q (w 0x1ae445584c91401 0x12ce1a689b106aa 0x1914259863b08fd 0x62223fc3d50dee) (w 0xe7c35883df01c6 0x3fc09f842d105e 0x1dfc2fd84610322 0x271c1a985e10c76)))) (q (q (q (w 0x19141b6842f00c2 0x6c07b45218d66 0x112435f855d0f2a 0x6440d180ff0cba) (w 0x148418e804f0dee 0x1acc21780610c8a 0x1d0c42d84988347 0x73c0fe87628a43)) (q (w 0x12cc35a84bd0bce 0x14742a0853f0ad2 0x96c505451d8f16 0x1ac41f9885d0d72) (w 0x121a12dc2730a82 0x150435884b30c1a 0x147423984770d6a 0x1e2c12d85430d16))) (q (q (w 0x149c2ae86bd0d7e 0x10b418e85210d3a 0x243ba86870762 0x68c03c807300fe) (w 0x68e359842f00c2 0x87c1aa425b877a 0x2afc35a89c5092a 0x1a1c23284670a7e)) (q (w 0x6c045868b0312 0x157434e85210a86 0x96c22c883b0e96 0xc741de86b100c2) (w 0x150c345421f883e 0x1ae41b7824f04b7 0x256414a42738c8a 0x16cc0d685c31602)))))) (q (q (q (q (q (w 0x1a2c0e782330346 0x150c0fe85370312 0x6c29f86b50986 0xec44df80090d0e) (w 0x1ac4030821f085a 0xfcc1df421f877a 0x23ac1f789fb0d66 0x9cc1aa85e10efe)) (q (w 0x1e429f86b5138a 0xea44df80090d0e 0x10a418e839f0762 0x1ac4030821f0856) (w 0x26bc4bc421f877a 0x29d445b843f0a6e 0xd8c35988fd0582 0x13640fe8247063a))) (q (q (w 0x8cc118835506a6 0x184c308858d0bca 0x150c34581cf090e 0x1e435a82730c8a) (w 0x143d0808b0d0e 0x10f40d1435380c2 0x10a428887f088b3 0x1a742ae86bf08b2)) (q (w 0x1ad44e2827306a6 0xc10f847308ee 0x22c34380050f42 0x130210fc6b100f2) (w 0x26dc28d8979044e 0x1afc2ae869d127a 0x10ac0d18459087e 0xef4026804f085a)))) (q (q (q (w 0x148422c8ade8347 0x68c00483b10852 0x68e2a083bd043e 0x20fc236891b0fad) (w 0xfcc53e421f8a0a 0x3fc1b68ae104e7 0xc74192821f0d66 0x1af432286b1069a)) (q (w 0xdbc2d585e8843f 0x109c39c86b90696 0x1af435f8459043e 0x149c34386450aba) (w 0x4fc04580790d3a 0x68c3ba81530302 0x1841de85410d62 0x68e12388f28303))) (q (q (w 0x1494434812d0285 0x87e422836307de 0x7f4345883d0a4d 0x187c2df89170ba6) (w 0x18142ff858d0b46 0x18a423086b90696 0xca42158143085e 0x1ac442283630c8a)) (q (w 0x50e25886b30a82 0x1cbc0de83a911c5 0x1184293842f0262 0xfd42fd86bd0cba) (w 0x5e4434859b07e6 0x15043588143025a 0x1acc3438363043e 0x12c4047807d108a))))) (q (q (q (q (w 0x6c00280610652 0x14fc0c08673002a 0x2684488421f803e 0xd4e0bc859f0eb6) (w 0xef6213842f0799 0xe7c1e6c52d04b5 0x1a1c524831d077a 0xd4c1b6864500f6)) (q (w 0x167c2cd875b0bf6 0x604339806102f2 0x22ac35786b50d62 0xd4e10f853f0a82) (w 0x17ec0bd83d708bd 0xd542f3863b0b46 0x10b4214831d085e 0xd4c09683cd073e))) (q (q (w 0x1ac40c0867300c2 0x14fc2a088ab0d5e 0x150c5424353843e 0xc741aa85e70b46) (w 0x15043588061085a 0x4b443a825a877b 0x1841e6839f077a 0x11662a086b10ce6)) (q (w 0x169c24a85a5126d 0xcd417f883b0636 0xc744d0842706c6 0x167c31c86330eb6) (w 0xef40bd812d0b3a 0x1841cf83d7076e 0x19cc00a84ad09fa 0xfbc35986b50d62)))) (q (q (q (w 0x1504455835308b2 0x14fc0c0821f0d5e 0x87c45583cd003e 0x1ac40c0867300c2) (w 0x238a10fc53f0a82 0x10fc41d8193082a 0x5f217fc1910872 0x17c42d1875b117e)) (q (w 0x96a1a9c3dd0bea 0xfbc12dc35301ea 0x1abc45582ff08da 0x14fc35886730962) (w 0xfcc12d43538322 0x1abc35986b1077e 0x19cc4d3807d1156 0x7c29f854106a6))) (q (q (w 0x184002801b002a 0x2ea12dc21f0302 0x5f452583730082 0x10b407a81cf073e) (w 0x1a742a181490d16 0x1d6c1aa855d063a 0x17d42f885a30b92 0x1ac400584fd00c2)) (q (w 0xa940e440418a82 0x268414e850c876f 0xf741f7845b0252 0x150c34580f5039e) (w 0x96c22486bf0082 0x1ec35788ab0d0e 0x269c4c8855100fa 0x87c0c883530d66))))))) (q (q (q (q (q (q (w 0x60433985410d62 0x5400f853f0d6a 0x10603080050036 0x24e210fc04b0d45) (w 0x274567825b8e86 0x1abc1a9c041069a 0x13c34f86bf104e 0x10410f8181085a)) (q (w 0xd8c0d18230877b 0x1d6c34389a1039e 0x17c403a80330b1a 0xf7c4d385510bea) (w 0x11403080f50a5a 0x2bdc43b8526808b 0x1abc45580450d16 0x11f41ea86730082))) (q (q (w 0xb841e640458d66 0x269c03ac6870286 0x10fc02280770112 0x2402789f9121e) (w 0x87c1de839f0762 0x604339804100c2 0x65403a404588fa 0x19cc03080770112)) (q (w 0xe7c022847d0302 0x268203ac04f085a 0x167c18f875b066a 0x1de0998ae50c72) (w 0xbfc019c0331075 0x177403b81951322 0x3b4079865d0b0a 0x4cc57e80e301d2)))) (q (q (q (w 0x20ea03bc6690ce6 0x26440c980ed871a 0x20f4345852d032a 0x1abc45580770d3a) (w 0x10b4215839f00ea 0x1c01c804d009e 0x60433984ad00c2 0xe6022847d07aa)) (q (w 0x1d2c3c5813b08fd 0x10bc18e83530d7e 0x209c214842d0d5e 0x18401c80090762) (w 0xe602281810082 0x1d63a58aa30d79 0x3342ae8527085e 0x18e42cd831d0bf6))) (q (q (w 0x48a03bc69d15ca 0x223c431846d0066 0x1dc0c889910326 0x18435788ab012a) (w 0x19a423e83d50ce6 0xc3441d40338012 0x64c258888f10c6 0x1de39781911322)) (q (w 0x1a742ae852700e9 0x2b942cd85fb085e 0x1a74019872f00ee 0xec40aa80c1018a) (w 0xe4096804b0012 0x10403080450cd2 0x24442f481810ce6 0x125424b86a88067))))) (q (q (q (q (w 0xe041bf834a8073 0x3fc31189a6808b 0x204c2a740758322 0x16cc0e48715058a) (w 0x274411684c910ae 0x18cc27f854e80ef 0x1f9c43940c18e2a 0x3042d9861d152e)) (q (w 0x1ae42dc819f0202 0xdc435f803900ee 0x213c55785590c16 0x150435d853b0d7a) (w 0x1a2c2a286b5039e 0x1e6203bc6af0a92 0x2a5c03080cd95f6 0x3ce0fe820f0466))) (q (q (w 0x213c27084c5097a 0x1a2c2a286b5039e 0x15043058aaf0a92 0x18406689b48277) (w 0x1ae407987ee819b 0x3042d9861d0276 0x73c29d86bd109e 0x152434585450d6a)) (q (w 0x182c557807706c6 0x150435d85590d7e 0xc740668a448183 0x7f410784bb048e) (w 0x1ae43f784c913b6 0x1afc0608495092e 0x213c55785590c16 0x151435a853b0d7a)))) (q (q (q (w 0xd8c35785410d76 0x2bfc557407780ee 0xca455740c18a82 0x1e844b087fb019b) (w 0xd342a080c1011a 0xd2c04f85b68183 0x20044c882330c8a 0x10f40fe84c90e96)) (q (w 0x12ec21588b50892 0x156419487e30986 0x1aec427853b155e 0x151435a81cf0a82) (w 0x27e03085490d16 0x28c1fd82191595 0x4a43598191014a 0x1af414e89590ed6))) (q (q (w 0x1ae2079c3ef0d7e 0x133c24b80390712 0x16343ac861b01e6 0x7f411985b70b62) (w 0x5416f88dd05f6 0x210c4fe80050036 0x1dc3f686bf013a 0x264557855f0ab2)) (q (w 0x1aec427809f0d5e 0x18430581cf0456 0x151435a85490d16 0xe62a0853b0d7a) (w 0x115454b873b09c1 0x1ae426281fd092e 0x109434488c70986 0xfbc1f683a50842)))))) (q (q (q (q (q (w 0x1dc00f801b0d7e 0x1abc04e8aaf0ab2 0x1aec29d86bd109e 0x1ad40e7822b0a82) (w 0x12c2a4868b0a8a 0x65419940998072 0x240fe84c900fa 0x52435f84c30976)) (q (w 0x2abc2ac832902aa 0x18430586bb109e 0x12c09685410ce6 0x1afa01cc0990072) (w 0x156419487e91012 0xe42a086bb155e 0x2661b183708073 0xd4204ec4e110e6))) (q (q (w 0x186c31d89b10132 0x131435c8497013a 0x1af442784bd0fde 0x1afc2a286b50a76) (w 0x72420f880a8133 0x8d445e885707da 0xb841b183710026 0x16dc2f2835506a2)) (q (w 0x2640fe83310466 0x1abc0e7831d065e 0x1afc45a807707de 0x19cc30586bb0ab2) (w 0x1ad44da8aaf0a76 0xe42a4868b0a8a 0x186c04e40138a82 0x8cc35c85b1092e)))) (q (q (q (w 0x12ec0fe84c50992 0x156435f80130986 0xe435789b5155e 0x1aec29d86bd109e) (w 0x151435a81cf0a82 0x135a009c5490d16 0x4044fe865d07fe 0x182c03b86bf02a6)) (q (w 0x1ae424b85b90ab2 0x150435d853b0d7a 0x1a2c2a286b5039e 0xe635780130a92) (w 0xb7c34488cb1501 0x12ec10789fd15f6 0x246c3f784c902a6 0x8ac2a0853b0dd6))) (q (q (w 0xe442785d10026 0x1aec55785590d7e 0x30430540398a82 0x4e2a080130072) (w 0x2bba01cc55b0dcd 0x1d0a03bc64507a6 0x2abc30a81c912a2 0x1eec0d886fd033a)) (q (w 0x37c146816e8133 0xd8204ec00700ae 0x27e004807d019a 0xe0c2af89410d6d) (w 0x2502060c07d0d76 0xa9c1db40cd80fa 0x12ec1e384d1024e 0xb7c480865f0ff2))))) (q (q (q (q (w 0xd5c35988970cba 0x1c4c06683630702 0x30403e847b0d62 0xbdc17680190046) (w 0x2404f8aaf05c2 0x172c0a9860a813f 0x2404f8673021a 0x306095872e813f)) (q (w 0x56204fc543013d 0xb6c4be83a90182 0x336047870c8183 0x8bc35f84c90695) (w 0x12ec26181fd0ab2 0x16d42a386bb08f6 0x19cc03181790b3e 0x4b40a48153032a))) (q (q (w 0x1a1c1948543088a 0x29643228009019a 0x48a04fcaf5013e 0xc04f40cd8782) (w 0x249436d40df800a 0xa6a079c6d30dda 0x40656a8a25054a 0x33209dc01b0fb5)) (q (w 0x152406f40cd878e 0x50e407868681bf 0x56609381c501c1 0x10b20c0c2750011) (w 0x1e4c0c082b50bd6 0x150c557832901be 0x1c4406f80088303 0x2abc0c087970302)))) (q (q (q (w 0x55451941818a86 0x3e4528419f8012 0xb4c3298547087e 0x14f43fb84bb0ade) (w 0x81c21587af03c6 0x6043c9819f0416 0x150c55780df0652 0x37c2a18793157a)) (q (w 0x209a06fc5430c16 0x26a20c0c0c9018a 0x224058419f91be 0xd2427d40898006) (w 0x94c11f40b1868a 0x239a0d1c1db0402 0x71441941b1871a 0xb84030852c8433))) (q (q (w 0x8b62de84dc843f 0x9d62378a6708d9 0x8b214ec1b50721 0x209c557422d8416) (w 0xa9e1b18a5e854b 0xa164e0883b0509 0x15da17bc1510b41 0x193a17dc2c909aa)) (q (w 0x2abc43184091006 0xb941f983dc85ff 0xc742178890861b 0x109a18fc42d0852) (w 0x166c18e85fb156e 0xc7c09681790bc6 0x9a42e7852e863f 0xcce198857684d3)))))))))) (q (q (q (q (q (w 0xcd6010801b0c2d 0x25f21a2c2a30529 0xfe45104349825a 0xd5e53587f086a7) (w 0x2aaa1b8c4230aed 0x254c35643819416 0x77407c438d955e 0x12341af40f983b6)) (q (w 0x21ac41341dd8486 0x13e2121caaf01be 0x1f4c23141dd83ba 0x166c3bf85fb07ba) (w 0x77c51743918b3a 0xef621e858e876f 0xefe402822d0d59 0x18da1e6c4eb12d1))) (q (q (w 0x156c33143d785b2 0x20bc46e43df8cce 0xc541e5841c87f7 0x14fc35d43cb8992) (w 0x108629b86ba882b 0x209a22ac5410d75 0x172c1098009019e 0x54c42c88fd0daa)) (q (w 0x54c4e1844488b3 0x32c287897288b7 0x292c0f482308197 0x16d42ce85c3039a) (w 0x39c32e41cd8b3e 0x119625284fa83d3 0x15c2233c50b0d75 0xdbc127447791ae)))) (q (q (q (w 0x11fe3bc8ad2849f 0x252450a880d0391 0x293448b448d8416 0x6743a18aae894b) (w 0x1aea258c007000a 0x1dac4ce44b3923a 0x13064c88193032a 0x6540c981b11321)) (q (w 0xe1c2cc44cf8322 0x133c20781950322 0x1a1a207c1931322 0xe424244cf9272) (w 0x1a7201cc6c705ca 0x94c51144858982 0x9c613886ba8983 0x1aea268c5290d75))) (q (q (w 0x146c35d44d78e86 0x13e628a86ba89d7 0x1aea27fc5170d75 0x13f413d45058a22) (w 0xea61d486ba84f7 0x1aea1d9c4fd0765 0x146435d43b18762 0x143628986ba8a17)) (q (w 0x1aea287c4fd0a95 0x20bc35d427984f2 0x144e27e88168a23 0x1aea23dc4fd08f5) (w 0x227435d451590ee 0x112e22586ba8a2f 0x1aea28cc4fd118d 0x13f4472405d80ba))))) (w 0x147648c86ba8a37 0x2322290c8d50d75 0x52389fa 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,18943588268311194510422012578471608343),(9,1761327),(20,3033022500816123363345640462213086264139325454),(25,16309379215),(26,9187568535829147361433),(27,941344690761965702),(28,9298212981920081043527),(32,133606434529415),(34,1013424829015400495),(35,8892118859784725340299),(36,111611974123661),(41,1035945575932190859),(42,15704932439),(46,139104060350578),(52,129207046324394),(58,123154967150625),(59,8892344039765488967711),(68,8486434621845811880075),(76,842269899086766222),(77,963870386419859607),(78,4462655047742850250367179798225035),(79,963884131992879242),(80,1080987069898670224),(84,67706339863979995392180257),(85,515044717463179285298995609736),(87,9187564042676491460815),(88,1085495068377850032),(90,708186330525489717430808944659),(91,1067469673812541582),(92,1022572930636008767783925579855),(93,34456525938062699905761286),(95,534854176828936409132123234440),(96,601709891343842495853308788871),(101,134702389682331),(102,7859263322892843270280),(104,1139547611097399503),(108,64383048328715367900954771),(111,1695927),(114,4482848325663525781442146834940040),(118,123709890437265),(119,11437373171306787553299),(120,123623216840921568749264910),(121,871584749544235018415329902624),(123,87421711753366),(124,824254950284402785),(127,123155772473377),(128,3793263735438554786575352534868118),(130,9150666050926625734753),(137,8929066404873044705419),(139,1080994218401956011),(149,14832697501),(151,1841989291971141638),(152,120959836577949),(155,2139948428184489377798),(157,114363102060679),(161,93469830922286),(172,4381525416582241217224683948228744),(174,1139544310683238557),(175,557138306314228841378277933192),(178,1085495067505189033),(186,1967611635298214628990811881299983),(192,129206509035667),(201,86871888822305),(202,86871888756769),(203,9335020891779043483802),(206,1917106),(207,5111721873476265970493245769334806),(208,6973693518111768363158),(209,8892172917275381571719),(211,824246153520504977),(216,1013428674152833169),(224,1008923428546789520),(230,86743637538542289527496718),(232,9297870661063897899023),(233,1085468127255675049),(234,92919940833326),(238,72845455409661261185933454),(241,467997858884264306003884032134),(243,76473524262211140770791631),(244,83566574952471),(248,72846451641941377930354847),(253,1117020813109149876),(257,71032878224385271357874344),(264,76473450479738993033724076),(266,846820507706706249576388157522),(267,12987016787981905813536),(268,131953543487632),(271,60149335686491133622616095),(273,8670987616130876784779),(276,130302598029450),(278,9298240006267967332527),(282,131955220553809),(286,31435871731116696058249230),(288,1089988770118361227),(289,1089984921358196890),(295,34155954825249060334985233),(301,73450914353572713774268550),(307,1022573837773095336522956595222),(308,626472622208528154499984244880),(309,36574175471421784959868953),(310,72844680538322124993282214),(312,102816485367922),(313,12359863518272464486432),(314,1013430876330262681),(315,133606367420555),(316,102816350888050),(317,819754100241612915),(319,67707963312575267686416417),(320,936862535436583047),(321,2040042),(322,132506251952281),(323,139102986346675),(324,9335174030111171772494),(325,7969808679346279465096),(327,616567288136508743590943850657),(332,1058448729185902765),(334,123709487816849),(336,1139531664017686696),(338,133055001518234),(339,129206508904529),(340,76473745627647470988599449),(341,129206509445262),(349,842268247806033966),(350,1139513521471742109),(359,1139543211641249949),(362,1139539913442271447),(363,220457719136328),(371,34155733486838175232163854),(372,1139513520800653469),(376,8560329705973458714759),(377,1040449725315760270),(378,13892968607),(379,113810192195723),(380,1035947225669755014),(381,1139543211641364653),(382,511841506800300719987525046715560516452374),(383,133056008233113),(384,230281330858954635311359008774),(385,13577348635934797389872),(390,103367622153040725921095702),(394,1139543212648243401),(399,63472184558449734371762190),(400,62263849142741754590920736),(401,9187564045424532250829),(403,927828394523099279),(406,8671005660219421343883),(408,130305953980587),(409,9335043406478376927403),(410,1058448728514551943),(411,13245271208861257801798),(413,129207381745803),(414,64986551913254707258335368),(415,1053957775351300234),(416,129207784546474),(417,1360181098931675150),(418,11437526291493953937430),(419,113809789403275),(420,129206508961819),(421,131951059410991),(423,1504317179809054790),(425,12618117929805699014681),(427,9335151512113034797232),(435,139102315413658),(440,1139540461721452699),(441,26297162157928486757777430),(442,12618117929806504124441),(443,116562259992721),(444,123709286916303),(445,1139543212648177871),(448,1139543212648005808),(450,76473708761182573151494313),(451,123709286916241),(452,132505379938449),(453,132506252378321),(454,1135040159622226074),(456,710640149700285549333606301718),(457,75264524637605817443016904),(460,65289410557456870878118033),(461,139100771664029),(464,393697274468514902184093163534),(465,64987289796530653948436616),(468,14295916658),(470,73148682898672905106964619),(472,14161174642),(473,963886882650996851),(475,8671010148973494280327),(478,1139543212648308917),(479,599235523234288582669951688864),(484,14564368538),(485,76473708761182572614697112),(486,72846525437937515333279914),(487,995394484165582994),(489,132506251927705),(491,9335169526511208890573),(492,279805582297415733729571758112),(495,138554169819160),(504,1139544311152943261),(507,299616552525258930575983132742),(509,64987216131165294085488786),(514,932341341542989970),(515,842272098110136459),(518,136904298930380),(519,10604478497),(520,136903761952921),(521,9298244509318241820880),(522,1892466),(524,14832836817),(525,1117015867454570701),(528,2039922),(536,1837521980522823709),(537,103366957998188231465033759),(538,138548934877277),(539,4575211411229903487004),(541,129207717437594),(546,1089988771125084306),(549,9335133493865563725938),(550,8302030247448095752349),(552,1013431426757140633),(554,1761394),(556,62568847983097573956378774),(557,8929188013058972672159),(558,29319845722928921377816598),(562,8892393607402762928297),(563,16443531378),(571,9335147005764628611242),(573,15436898419),(575,195611150781955346336275677201),(576,7932924206644854997131),(578,102265185861665),(579,108202661326189092844003375),(581,8264843990685583466529),(582,1058448728514576526),(584,62569253788949747051257990),(588,8966135548799899549850),(589,123709554950301),(591,76473524293741836055969961),(593,1121528812326477993),(594,26296165943667166837727246),(596,9150670557827942711496),(597,102266796138550),(600,15705006227),(601,842266599142613106),(608,1085496714558021798),(611,36574286156395326617550880),(613,129207784562827),(614,76170997623352613364146330),(615,1058448728715903022),(616,139104664068210),(617,1139547061408899277),(619,842271545871089778),(620,100949106403997718168330257),(621,130307833176253),(622,9298240006267967209642),(627,1855545175863590960),(628,517519691585273118271856623762),(629,124808731189362),(632,1121528814205796521),(636,15235440754),(639,15235178610),(642,134705409843314),(643,788217906391621767),(645,14161436786),(646,134704335839346),(647,1117019165787865203),(648,118211057238130),(649,1103499570611110003),(650,8670811988389457387634),(651,1139540463198052466),(652,9335169523761758765171),(653,990909579994415219),(654,111063224967282),(656,76472675608380615521681522),(657,9335169523761758806131),(659,2039994),(661,139104932765884),(662,26297162157928485549760526),(663,9335169527061702738093),(664,5132063721132225748185070303608976),(665,132503029792784),(666,133598783742041),(678,9334903784441547784225),(680,123155906756641),(689,138554170409056),(690,1783493629810917434),(694,123707608793245),(698,43525498826112363288322074),(701,213856219643910),(702,8486466158039661658246),(703,218256548134952),(704,34456525915544702910005266),(707,123709018407072),(708,257522661221303457866307723295),(709,3514655),(710,3547439),(711,1139543212648267957),(712,3481873),(713,9335169527061703123161),(714,3514649),(715,3547417),(717,3383583),(721,3547423),(723,213310893555784),(724,56826413324833400894414988),(725,299615645461887276137289482254),(726,932341891634372743),(730,3481903),(732,8855085730906832756774),(733,120956950569102),(736,1589801458478759958),(737,3449143),(738,129207784136843),(740,3547447),(741,932332544376094855),(742,3252579),(744,132506923581645),(745,13577920662914648899632),(746,1058449279075696686),(747,224306009833544),(748,100957481266335730660638790),(751,34156139261164601313984526),(753,24181431311140196295327758),(754,3514703),(757,116008611299462),(758,3383639),(759,8892389116998886039767),(761,3514711),(763,136355885252787),(764,7896026202252887867535),(768,34156139369260889183739936),(769,9298001285247925452954),(771,8633918497494601515146),(772,1053955575053140115),(775,139104597278829),(778,15705006261),(779,1058448728514674830),(780,792727003308638254),(783,3481969),(784,4464630027627306311705),(785,87971601817742),(787,14757953769650516557876),(788,1085481323207401670),(789,102816485187731),(790,1035945575999725773),(792,36574286124867380446691360),(797,3383631),(798,7140032177226189398194071995605024),(799,711647911263723535),(800,9187564032779678744752),(801,1139544861915750605),(803,1080987069696835665),(805,2064499),(806,128652525150224),(808,102264782872600),(812,963870386419859479),(813,74961702814824861019668632),(818,1117015867252736089),(821,70730646913613844503167147),(822,9298275991627162722397),(826,8486430102296889712670),(827,1292580927314640918),(830,128655343992862),(832,133053390503966),(839,569514684466311517818929283094),(840,9150593984536427307062),(845,138554170064950),(847,139102315061402),(848,128657894359136),(850,16913350842),(851,71031291808897980798419078),(853,136351925076083),(864,113257751429198),(867,138554170261582),(875,123709823844433),(876,9298167937122211668057),(878,87971601694854),(879,1062978719843836079),(880,133055940870240),(881,12281716825),(882,9335169526511208628397),(885,626472622208528154501192302766),(887,85768416796697),(888,76473450479738993235148974),(889,136355146842232),(890,1089988771125354635),(893,138554572169328),(895,129206240559238),(897,1013424278857834649),(898,100949475365906288218857546),(900,113813011112078),(901,111227595520068409375907920),(903,3383655),(906,3449209),(908,119311441690777),(909,29319698112917294823981078),(911,36574286124865180886564896),(913,2892063),(914,279803768724178321057532600345),(915,4464580488031405129753),(916,127243907148985244444270679),(917,8486322025807343861928),(918,3481959),(919,129207381934287),(920,133605428486346),(921,119311240405195),(922,977397681265098894),(926,14206428078128464511811598),(927,932333094467477639),(930,1139522869333844115),(931,14508844018487257410519054),(933,14832074848),(934,1139543212648366288),(935,123709823385754),(936,1139543212648317130),(938,120960708993171),(940,3514721),(941,3481935),(942,1085491219751575712),(943,2744623),(944,1292586425543950368),(946,8264992611671437213754),(947,123709890896079),(948,1139534414675697817),(949,139103321661585),(950,139102114128026),(953,123709286916174),(954,10671579270),(955,3383607),(956,1292563332980850710),(957,16926990787607296603275286),(959,3449175),(960,2810143),(961,26599578080260235488083990),(962,3088727),(963,10588822942266880737311),(964,129207717535959),(965,16980353224),(968,87971601784979),(972,102815008735374),(973,932332543839166598),(974,1058448728581857446),(975,842269348257251467),(976,87420973473870),(977,1139539912099848367),(978,932341340804694166),(979,118208238706835),(980,139103322128538),(982,34155733468823776454246414),(983,6936818045460759527558),(984,2744607),(985,26599578080260235488075790),(986,8855450582408893153424),(987,1090000317608280269),(988,13208413754460270542886),(990,14508844000472858901004302),(991,1085494515534741673),(992,8892344074404670046384),(993,129206173802669),(995,136351858475181),(996,833263249520951440),(997,1035929631336022183),(998,118211661627592),(999,968387732895285383),(1000,65289669010057027776749704),(1002,102816753819802),(1007,120960373448863),(1008,132505379938511),(1010,13872496542762075086873),(1012,129206509420686),(1013,72846488503903778604712080),(1014,129207784038539),(1015,1139543212648317098),(1016,1139544862318485724),(1017,9335110971469111836861),(1018,2040035),(1019,1859767),(1020,139102315430088),(1022,118211057508499),(1023,968384983109550214),(1025,9335142501614574313625),(1026,139103322112160),(1027,120960373448851),(1032,56523997470041351514079371),(1036,1085481323139809415),(1037,1139513522008613021),(1038,1085497268072218825),(1039,102816283967647),(1040,138554169868318),(1042,932332543839166602),(1043,129206710821018),(1044,136349642858551),(1048,123709890961623),(1050,134704738697353),(1051,123709622509772),(1052,851282596235452572),(1053,15101305032),(1054,1094477526070542490),(1055,123709823721632),(1056,1094492918763610251),(1057,139103993176218),(1058,129206576603334),(1059,139104597319868),(1062,6973675491067398676618),(1064,1053963273178300620),(1065,26296202859679909463449614),(1066,123708816728209),(1067,1139543212648169641),(1070,34155733486843123370377230),(1071,1544788004408262688),(1072,29319698144468883111936022),(1073,123709622419609),(1074,1139540460647653546),(1077,1089987120515678387),(1078,139103993348301),(1079,129207784300683),(1080,29319698112943136233275424),(1081,13577312604388730871887),(1082,26599578080272879938953242),(1085,129206173646947),(1086,9335147004664445804751),(1088,34156139369260888311283782),(1089,8486466158589753508040),(1090,15906521293),(1091,10551929453568162258970),(1093,13208413754460270772294),(1094,61056435924611024069853206),(1095,129207717478605),(1097,34155069304946488477171729),(1098,115462278439051),(1099,3579060207452397232153),(1101,87421443252359),(1103,842273747645841542),(1104,1058469621786099919),(1105,103366643679391),(1108,34156139369251542462447686),(1109,126458200178759),(1110,1139544860908806301),(1111,9298240006267967496339),(1113,510087819961685794521800114310),(1114,9335169527061300076717),(1116,129207381917903),(1117,4381495706021261461097490666356870),(1120,1139547610761756872),(1121,14764630091),(1125,132506990485703),(1126,132506990485680),(1127,136905037275306),(1128,716156463526002822),(1132,139100771729565),(1133,139101778436253),(1134,8929066404872709161106),(1136,1058472919917772935),(1140,217903743965704379781087436817),(1141,12618036865563303231567),(1142,1085491220020125856),(1143,76473229055746519663460506),(1144,133605428011155),(1146,1139544860908806325),(1147,1139547609687875765),(1148,8929070911221921120426),(1150,103366643761311),(1151,1013431426757615773),(1153,8486479672687237652682),(1156,8670879544034477555811),(1158,134705946730703),(1161,1040445877025063113),(1162,76473708738656327737770163),(1163,10551929453568162258958),(1167,990907379427532979),(1168,1139544311555858619),(1169,34156139369260888915304480),(1170,12987052816778589241376),(1171,76473266012298258220015771),(1174,34155991763778151360233489),(1176,824246703410593939),(1178,1139543211977146575),(1180,1058448728716075162),(1181,1094503917571096746),(1183,1139534415279685789),(1184,129206576603278),(1185,1917053),(1186,123709890822301),(1187,115462278439071),(1188,102816485294234),(1189,1139547610761617589),(1190,68010084159073726296719504),(1192,792729753027223687),(1193,1058449279075868826),(1194,8486322025257252274310),(1195,87421443268750),(1196,136351656902713),(1197,896312544523829383),(1200,102815008776326),(1201,29319698112943136232964110),(1202,1013430876330262673),(1203,109411541598346),(1204,8597218666330316988586),(1205,1040428282691272873),(1206,103366643761299),(1207,1135040161769996445),(1210,1040445325121503367),(1211,8265082710607321956496),(1212,1135011021960085660),(1213,98416425255046),(1214,129206509060238),(1215,1135039063399309484),(1216,968376734960574611),(1217,968361341193633926),(1218,113813010727054),(1219,129207784562858),(1220,72543814313632103021019278),(1222,116009148244110),(1223,139101778206877),(1224,123155906789409),(1225,963870386017198219),(1227,1139544310079357082),(1228,1049465171377447046),(1229,1121528814205796553),(1230,2064443),(1231,927828394320977935),(1232,12322888959833724805134),(1233,1058470170803527819),(1234,12617969311018801094687),(1235,123155906691105),(1237,12987070831177165439005),(1238,1085496717980688557),(1241,279805884750272098667825020966),(1242,113260301246479),(1244,846779546095444138),(1245,9335142475223409205418),(1247,96217938935951),(1249,111063292403859),(1251,16308101191),(1252,102816753819818),(1253,101716571013289),(1255,9335169526511208620205),(1256,1139539913509134509),(1257,1139539913509036205),(1258,9298086833846011830353),(1259,8892344070006086434985),(1260,34155991763778151293124625),(1263,968370137823658119),(1264,65289927079803932852248712),(1265,968383331963191431),(1266,510083890325488161882828259462),(1269,9335151511563211866284),(1270,1139513522210095274),(1271,1058470170803527855),(1274,132503232192687),(1275,1085496717980590253),(1276,129207381500043),(1277,1085491220020134100),(1279,1139544862318485692),(1280,1085497268072161425),(1281,120960373448861),(1283,255041945181199821217651351566),(1284,1080981022584717456),(1285,1139543212648112304),(1286,123705796829338),(1287,1013428127618662560),(1288,12987016787981637378080),(1289,716156463526068362),(1290,1058448728514699406),(1291,995407130697097386),(1292,1499250),(1293,1103480874954039442),(1294,9335137998015013806255),(1295,100615985488010),(1298,842273747646120104),(1300,129206710657163),(1301,1085463728873414798),(1302,842273747042107549),(1303,8670811983992216232071),(1306,842269899086971035),(1307,842274846889312426),(1309,123155504037921),(1310,846779546028318867),(1311,8486430115490425069607),(1312,8965964399368870363290),(1313,15704998003),(1314,24181431311148993462222862),(1315,12618009843414642122777),(1316,100949106358957323512569887),(1319,26296165943667166837727258),(1321,1139539910891790493),(1322,73450877460084016599351430),(1323,8633859946850014077069),(1324,1523895),(1325,133605428256915),(1326,129207381909651),(1327,129206576603271),(1328,132506923409578),(1330,1035951623716331725),(1332,9335137998015349260457),(1333,1139543211708489904),(1334,9335169527060628766873),(1336,123709823328401),(1338,1139543212648169648),(1339,1085491220019675281),(1340,1085495068646301872),(1341,14508844018487257410486286),(1343,129206173704365),(1345,138555110015096),(1347,103916399558813),(1348,842269349062525062),(1349,6899906535768945041547),(1351,5350195369497797992497),(1352,10551893420373096783894),(1353,93469629595694),(1354,129205167022126),(1357,842268248410013742),(1358,76170997447705630625464474),(1361,12987052816778924843040),(1362,86441406191725022686732313),(1363,139100906021032),(1365,1139543212648104124),(1366,96768432914478),(1368,1917043),(1369,102815813951603),(1370,9335137998015349203089),(1372,138553498427488),(1374,102814740201606),(1375,8560262142083443318919),(1376,1058466872469971101),(1377,113813212414094),(1378,138554573144176),(1380,2064491),(1384,1523827),(1386,98967926169768),(1387,128655344189494),(1388,1917114),(1389,126451958292585),(1390,4543695553870128572376666044727432),(1391,2064570),(1393,87971601694859),(1397,1058448728111824942),(1400,842260551761551505),(1402,1917111),(1403,1117019163707097185),(1408,100065759387671),(1410,1058448727910498350),(1412,1139534415279677597),(1414,46848790428935384109146126),(1416,1139543211977072800),(1417,936862535235526801),(1418,2064618),(1419,1085466478122492076),(1420,851283145722814619),(1421,842273747377578119),(1422,100616522227758),(1424,9335061423072889487393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea292c9210d75 0x265c35d452991e2 0x44e27e81128a6f 0x1aea29fc4fd1169) (w 0x13f42974541938e 0xa3e27e828e8a5f 0x1aea2a1c4fd14d9 0x296c35d454b9276)) (q (w 0x156e27e88f88a9f 0x1eda298c4fd0a61 0x13f4120456989fa 0x160e27e86e08483) (w 0x134a2c2c4fd0dd5 0x13f434044d389fa 0x168642086ba8b33 0x1aea2d2c4fd0de9))) (q (q (w 0x290435d45b18e62 0x16de52a86ba8b67 0x1aea2dec4fd12dd 0x13f41d645bf907a) (w 0xd627e8034875b 0x23720f3c1e70d75 0x13f440145cf89fa 0x126624c86ba8bbb)) (q (w 0x11122f0c4fd1375 0x127c35d444589fa 0xfc61f886ba893f 0x1aea29ac5350d75) (w 0xcc35d415d82ba 0x9de13b86ba8067 0xbfa134c4fd04d1 0x96c35d42ff89fa)))) (q (q (q (w 0x17a627e886a84b7 0xa922fec87d0d75 0x30435d42a589fa 0x164e27e85928183) (w 0xe32020c0410d75 0x13f4121438d89fa 0xefe27e83be8487 0x1aea22dc4fd08b5)) (q (w 0x3b4538447788ee 0x17fe0a989de89fb 0x1b7c2b782271539 0x1d542a2816308f6) (w 0x2604258825b12a6 0x17fc00481530bfe 0x1e7c0428810844f 0x89e0a982270902))) (q (q (w 0xc042820d12a9 0x5f63bc817c810b 0x146a106c36b10e1 0x146a16ec2dd064a) (w 0x2562240c4270782 0x4fc506451b835a 0x10fc235413f8352 0x1144226846c8bff)) (q (w 0x119c2b9427584ea 0x1e2c26a88cd0442 0x15cc2fb8054889b 0x71c56a82210fde) (w 0x1ac446684d50386 0x11343c584d500ba 0x1054372444d88aa 0x135422685770442))))) (q (q (q (q (w 0x26b4293444d8842 0x14e4226847b1562 0x273c2c28ab088a3 0x114429782c908f6) (w 0x2ac42264467889a 0x15cc24484bc8ae7 0x88410e846709e6 0x135422684510a5e)) (q (w 0x70c100872a889b 0x197437786b288a3 0x1226224843d08cf 0x122226ac43d01fd) (w 0x3b64c884d501da 0x291418e80130889 0x13560a985cf03fa 0x115435b83a10d61))) (q (q (w 0xd2c03084d50082 0xdbc4df868709be 0x1a2c3d080790c8a 0x1ad42d586b08743) (w 0x14f42a386bd0a92 0x19141a5836f0742 0x1e8403084df00f2 0x16fa1d0c9bf0d0e)) (q (w 0x13564b085490b4a 0x13c2e7854b04ed 0x13426a8961009a 0x13ce1d08009009e) (w 0x93c297c0130d61 0x135434584f30d6a 0x1cc027804d0c8a 0x1e8434383a10012)))) (q (q (q (w 0x15bc403424f937e 0x10bc173874a8743 0x13563d48b2085cf 0xdac05c83bb11d5) (w 0x53c08943bb8bda 0x22c0ef824489e7 0x52c4a481c8848b 0x77c558820b0012)) (q (w 0x15ce2a384f303ae 0x201c35782e70d71 0x2a9c12b8947063a 0x25ec06781890322) (w 0x159c0a5896d1272 0x244030820b09e6 0x82c30b82450012 0x15cc2a384f30f3a))) (q (q (w 0x8b20a5c6871562 0x914248848f03e2 0x151c048820b0c2e 0x82c55840919562) (w 0x23f2122c23f03e3 0x16f2122c245046e 0x17a4063818902c6 0x252416085cf05a6)) (q (w 0x9140a5854702a6 0x2a1c54e41f183e2 0x22c47e8ab11166 0x8e411d81d700fe) (w 0x2460a5809103e2 0x75e55881531539 0x285455841f18586 0xe320f8c1f10392)))))) (q (q (q (q (q (w 0x2440eb81f1027a 0x1a1a048c6870296 0x10fc501414b844e 0x32400d879a83af) (w 0x89e3c2855483e3 0x67211cc6d90e01 0x6c01187e90a16 0x2ac406f80c90232)) (q (w 0x46400d80230fd2 0x8ee1f580df0192 0xd7a122c97b0339 0xde2173c3a506f2) (w 0xf0c236438d8752 0x2ac21e0c3790782 0xf040c1817f12fa 0x161a0bfc38d0476))) (q (q (w 0x32408a81ad0e06 0x11c40c182e6871b 0x5fc11d83e307d2 0x60c09d838c8307) (w 0x5fe06f817f0476 0xd8c42f41838d66 0x454332813b07b6 0x3241cf80e30d62)) (q (w 0x17aa08ac0df02fe 0x4ee195823b021e 0x4ec0c182830229 0xcac12241158652) (w 0x8ec08a80fd0652 0x8ec0f88985022b 0x61408a83608277 0x5444b3813b0476)))) (q (q (q (w 0x45611d80c90276 0x8c1b084250315 0x64411d85eb011a 0x644571413b822a) (w 0x4ec11d8087022a 0x3ae0758344822b 0xce408e8301023d 0x5fe285833e8277)) (q (w 0x60e21e850b0851 0x616558832913dd 0xb6c21e831513f5 0x21bc55e86a683e3) (w 0x158434e823b83b6 0x131a122c47d08f6 0xdac24b83d90a02 0xefc051864885cf))) (q (q (w 0x177c172836306de 0x11f423d84df06aa 0x18ec357824700c2 0x14f435e83030c36) (w 0x1b7c26286170a92 0x11f423d89ef063a 0x2b44105823f048e 0x2c3433c4301848a)) (q (w 0x1fc17286a71322 0xdac32386d100f6 0x91c18086af0bbe 0x8fc262831d00c2) (w 0x27bc2a486170736 0x2b44105822d0dbe 0x11ec26f886f048a 0x6cc50d424588fa))))) (q (q (q (q (w 0x13da0b8c16f02e2 0x68415c43018712 0x2ac410585ce8343 0x117c28185c0862b) (w 0xa8c073819b0c62 0xd1603c818e8337 0xd56030879915a1 0xfb419884250b9d)) (q (w 0x192c16d82ef0a32 0xe363aa8ab10652 0x186c2718a8f09c1 0x28fc24b87b90e1e) (w 0xefe36086c50d92 0x220445486d70cf1 0x19ec33f8683092e 0x131426483bf00e2))) (q (q (w 0x1a1c493899f00c2 0xb8401280190c2e 0xd9c50183ed00be 0x1841ea838d0f9a) (w 0x14ec2a48325063a 0x192c2a2847b13a2 0xca456887550012 0x2b7200cc3551562)) (q (w 0xe3601381e103d6 0xb441a88f50391 0x184343899f071a 0x72415089ec805b) (w 0xcc402f802d142a 0xf941f085231406 0x2400c87890e32 0xc941aa80610eaa)))) (q (q (q (w 0x274429d85490652 0x2ac4568854508f6 0xe344cf40198c96 0x18400283150d0e) (w 0x267c0dd80aa8543 0x28540f240ab80c2 0x79634381bb8c2e 0x106418b82a10156)) (q (w 0xd5403083ed0e32 0x10f421185490652 0x112402f841f0f16 0x151423d89d10032) (w 0x2ac4192864b15a2 0x2ae009868680bf 0x1e2c02f82ef0376 0x192c2a285490032))) (q (q (w 0x665588ad100c2 0x244f781df08f5 0x1064016405f8c2e 0xb62a487890e32) (w 0x3841c381270719 0x2b401683ed074a 0x7ac13d88d90452 0x15243e581e1038a)) (q (w 0x11ec43684bb13a2 0xd543e7899f0c96 0x643fe805f0d0e 0x94558806115a2) (w 0x1fe2016c545002e 0x1fe2056c3e705de 0x9c01782df074a 0x151423d886d015a))))))) (q (q (q (q (q (q (w 0x1f3c4cf864b005a 0x1ff402f868706aa 0x2ac40308ad10032 0x2b4400c87fd0012) (w 0x24e44da86868033 0x1ffc194800902aa 0x260c00c8ab112f6 0xffc0cd402d8032)) (q (w 0x19c4328842f0b06 0x3ec21487a90956 0xebc062810b0212 0x158429386ab0012) (w 0xb600c802d0c96 0x26d2017c28704f5 0x1a1c03080230fd2 0xb40878ab1066a))) (q (q (w 0xcea00ccad10032 0x2b44107815711de 0x192c5588019065e 0xb61d380d88033) (w 0x80a02fc10f0b95 0x66433940ad8386 0x1a1a062c65d0c8a 0x69c4f240d984aa)) (q (w 0x41c09c8007000a 0x1bc035857a81c3 0x42e198851880d7 0x221c030812d0919) (w 0x7e40924139922e 0x35c20481b313c2 0x25f410f8844824b 0xb741d582de8333)))) (q (q (q (w 0x3aa0cdc12b0852 0x6cc13a40eb839e 0x283c227846e834f 0x7ae4e984cc8377) (w 0x1de4d380770329 0x7e607a8677110d 0x2ac2101c4f90995 0x14442a2847b0996)) (q (w 0x9dc1a3420f8656 0xcac1078007088a 0x1c222842d0406 0x1d82101c32b041e) (w 0x6660cc891706c6 0x14419580690659 0x14a034c2030096 0x80c0ab8a4308aa))) (q (q (w 0x51c207405380d2 0x1662034c20302a2 0x51e101815702a2 0x1440a3854b0cf9) (w 0x80c029815102ae 0xfcc35041478656 0x149c37985fd10ea 0x4b42a586a515ae)) (q (w 0x1ac41ae815700a2 0xd8417080df05e6 0x80c025832b00a6 0x290a107c14700d2) (w 0x87e101820f02ae 0x1cbc450842f033d 0x3d40fc839f0ff2 0xb843848157025a))))) (q (q (q (q (w 0x1a41ae836306c2 0x2dc17986b1028e 0xcac10f8051097e 0x12ac02982030096) (w 0x37c1018157041e 0x12c52e80088097 0x14e151813a80a3 0x220a033c06712c5)) (q (w 0x6b414240698c52 0x4ee3da83b2816f 0x74c13681a10391 0x7220a3c1db0346) (w 0x51c10c89cb0532 0x82c11f807b0036 0x14c20cfc1db14b2 0x8b409d843d123e))) (q (q (w 0xa6c29e847b0a92 0x51c10c819f0a8e 0x29641058a19047e 0x1400d807b011e) (w 0x185c568414783b6 0x51e50c81db028e 0x47c05a800d026d 0xdac18f400d8076)) (q (w 0x4de30d84e0816b 0x67e081802b0515 0x3da0afc40902bd 0x68603c80ff021e) (w 0x43c0c4801502be 0x10240d0415f8322 0x43c0c8815f0516 0x644087818d002a)))) (q (q (q (w 0x122416a846c82bf 0x2ac451d81910c96 0x6440c6815f00f2 0x7ea0afc455021e) (w 0x67c094831b0a76 0xac205854905de 0x26444d381030256 0x4ae0af81910aa2)) (q (w 0x644095883108e1 0x6440dd864a8257 0x52456841a188aa 0x57c0d0899108aa) (w 0x2b041658b148347 0x5bc568815f1322 0x64438c805b0346 0x269c4c8812b08aa))) (q (q (w 0x4ae0af81a10aa2 0xb7c0e482ef0fa1 0xab20b7c05b00b2 0x2cc29d81f30a92) (w 0x48c09480dd02de 0x40c015812b033e 0x6842a88991134e 0x11b206ec15f0322)) (q (w 0x269c0ca8409128a 0xc4c0af8191018a 0xa740c9412b81ba 0x57c095802b0aa2) (w 0x64c14e80c48257 0x126a0d0c15f02df 0x68e0c881a10812 0x48c0d183cf08d9)))))) (q (q (q (q (q (w 0x68408184090516 0x48e09580050322 0xab40f989510155 0x4a40cf85490a76) (w 0x154409581910206 0x2ae0af8123134e 0x4c4081cad108a9 0x100c39984191322)) (q (w 0x37409185510156 0xddc1ae40ab82be 0x2784092803681bb 0x1024055819101f6) (w 0x27604e816a806f 0x5a2091c2590d0d 0xafa06dc0db0586 0x814545812584f6))) (q (q (w 0xb1c2d48009028a 0x6440e381c300b2 0x26442a881030156 0x49202cc455134e) (w 0x64408180db0a92 0x494165864a824b 0x26440a2800708aa 0x40c55981030aa2)) (q (w 0x7cc072412588aa 0x5ac0e48031067a 0x50407d80d701b6 0x2ac0c881250012) (w 0x269c4c885510206 0x9bc01640db80b2 0xe6401882df0392 0xe8c0a080fb01ae)))) (q (q (q (w 0x15c02d80090e32 0x26444d3805901b6 0x40c05581910aa2 0x10240c881b0805b) (w 0xdc2384031805a 0x102401881950012 0x5bc01680ab0322 0x23fc04e4037805a)) (q (w 0xe1a02cc0570802 0x10fc235816b078e 0x51402b805903ae 0x64408d8193018a) (w 0xde01b802d0206 0xc601b80310cb9 0xb4018856d0329 0xfea016c1910206))) (q (q (w 0x40c0c481111302 0x13c026802d0322 0xb40c8814f0316 0x260405580090206) (w 0xb6081802d0322 0x189a018c2670bf5 0x34c182833905ae 0x26ac3f2855501aa)) (q (w 0x47408f846308be 0x1ddc2ca87590c5e 0x2ac413182930b8e 0xde1ff82a3033a) (w 0x1a1a02bc2530d0d 0x4443040598402 0x117c007805280b7 0x17242fd811f052a))))) (q (q (q (q (w 0x17d42f681350b2e 0x3e5238875112e 0x1a1a029c1390d0d 0x56c22f409d891a) (w 0x165c2fd811d001a 0x3c2fa85ed0b46 0xa8c52388750f66 0x3e1228686801b)) (q (w 0x1a1a055c4a30d0d 0x94c22840d393de 0x2b612880ac81ab 0x36e26882cd13fd) (w 0x1a2a072c2590601 0x2a8c36640fb81ea 0x1e1c48b4111842e 0x47622a86b08237))) (q (q (w 0x197208fc2cf0391 0xf141b3412586a6 0xe0450582df06ae 0x1e2c2c7412b89a6) (w 0xdec3c588b8826b 0x20ec3b389128273 0x51656884148283 0x53e175837d06b5)) (q (w 0x6440b98a7700ed 0x56e2fe880480ef 0x6440d389650189 0x49e431812682bf) (w 0x2aac41c86e505a1 0x1420b4c1f1077a 0xe1424f416b887e 0xe1c41f865a82df)))) (q (q (q (w 0x114c3b5829d036a 0xdac0ba87ac833f 0x282c29b417587e6 0x141437841a19086) (w 0x68e26487f10aee 0x13243a6830b0951 0x248c257820c834f 0x25dc0d184268363)) (q (w 0x29d4180878b0716 0x6ee264805d1416 0xc32072c0e50d0d 0x3ec35841c381ea) (w 0x284437440fb88aa 0x22e20edc3f3061a 0x2a8c492842f06c6 0x1ee03d868683e3))) (q (q (w 0x4e41bd88cb00d1 0x1a619484550992 0x7ee0bb812d1119 0x11240d182cf162d) (w 0x19a406d81a10d3e 0x36e34e812d0266 0x16743bf830d0239 0x36c52c80fb02ee)) (q (w 0x1af434e855d0d7e 0x1acc56881450d6a 0x22ac0ba40db8d5e 0x3ee22a86af0d62) (w 0x461f980110e35 0x3ec00881030d61 0x1abc06d86b9046a 0x1ad435e869d15a2)))))))) (q (q (q (q (q (q (q (w 0x15f2008c6b3028a 0xcc19480c108aa 0xe7c0fc868a8183 0x297439786b1013e) (w 0x1f841bb89890b62 0x250409682e10182 0x12c194897d0fd2 0x2b44008803302e6)) (q (w 0x47c0b44011828a 0x26740b7843d077a 0x4456881450d3a 0x19141fc88e8813f) (w 0x19a40d981b50cba 0x36e09681330e9e 0x197407483f90f05 0x36c44986450ed6))) (q (q (w 0x10f422a86b11156 0x2b444ce86af0d3a 0x440a286bd0d3a 0x1dca04fc09f0d72) (w 0xcc1a689410182 0x5140b98011013e 0x2422008cad915a2 0xd74170888b0106)) (q (w 0x1741c4409f86b6 0x21b206dc4c910ae 0x722074c6430a0a 0x112416783f101b6) (w 0x18741dd872881b7 0x135207dc3f30c36 0x147c0b083f7073e 0xb435885710aee)))) (q (q (q (w 0x91c26280a90892 0x125c07d85d309c2 0xac06d86b9046a 0x112429489f90012) (w 0x2b642ae80330d7e 0x1a7435788ab15a2 0x15440a286b5090a 0x1acc1f98173134e)) (q (w 0x4401686b10d7a 0x3041bb89408057 0xac5688ad90066 0x440a28173134e) (w 0x2a6074888e8057 0x145c05c84c5026d 0xfbc05482df076a 0x201441f893f06c6))) (q (q (w 0x2b4456c855d0d7e 0x10fc03b86b9092e 0xb435881910d5e 0x51435a86bd0d3a) (w 0xac0b98011090a 0x1dc21f815e80ef 0x5cc00884850056 0x84410d83808023)) (q (w 0x7ea015c6f10fde 0xca40f883f30e46 0x11bc41f839680ef 0xd844ad89548173) (w 0xdf41d487f88183 0x17ec387809f06ee 0x27e025832903e2 0x20e1c1808303b9))))) (q (q (q (q (w 0x36e1cf842f0331 0x1b414b80bb0529 0x5dc0bd803b039e 0x211201dc5a30b92) (w 0xdec09c84c91196 0x2ee2e2822280db 0x1c0a8832f0889 0x17d42e480ea81d3)) (q (w 0x3ee172805a81d7 0x23b447f875d1289 0x11a425084128207 0x2be1bf80af0726) (w 0x1a1a08fc22b03c1 0x77c343408f811e 0x22e04586868267 0x24a04bc22b012d))) (q (q (w 0x8fc34340938456 0x4e612b8686826f 0x97a0a8c22b0425 0x824343415f8456) (w 0x1fe03f868682c3 0x1c2a0b7c2370d0d 0x8ac3e441738456 0x44e089868682ef)) (q (w 0x1a1a0bdc96b0d0d 0x26e434341998a0e 0x68e4fa86868343 0x1a1a0d9c9cb0d0d) (w 0x1e9434341b593ee 0x77e515868683bb 0x1a1a0f0ca530d0d 0x28dc34341fb947a)))) (q (q (q (w 0x80e51a86868403 0x1a1a104ca2f0d0d 0x168434341d383a6 0xae115802a8417) (w 0x1a1a0f1c22b03c5 0x11c343420d90de 0x83e2d98686808f 0x16da108c22b0c0d)) (q (w 0x8ac52b42138456 0x86e4b48686842f 0x1a1a10fc22b0cd5 0x101c34341eb83d6) (w 0x8a636f86868447 0x182211bca1d0d0d 0x1efc343423f8456 0x9464ba8686848b))) (q (q (w 0x1a1a129c7a30d0d 0x2c6434342559636 0x966136868684af 0x1a1a12fc5ad0d0d) (w 0x1014343426d85ea 0x9d64a8868684df 0x1a1a134c22b04d1 0x224343425b84b6)) (q (w 0x8b611686868113 0x1a1a13bca9d0d0d 0xcd434340998132 0xa1e1e68686850b) (w 0x1a1a149c3b70d0d 0x8ac22c42958982 0x3e607c86868533 0x1a1a14eca890d0d)))))) (q (q (q (q (q (w 0x21434340d581aa 0x6160c28686810b 0x38211dc23b0d0d 0x59434340e18456) (w 0x51e0a3868682cb 0x1a1a0ddc22b0375 0x2c4c34340838106 0x30606086868457)) (q (w 0x1ac2056c0ad0d0d 0x21c19642a1805a 0x38c217845c810f 0xec40a681890852) (w 0x6242fc818a8547 0x19ca156c02d0322 0x27c35840118022 0xfcc4ec409f88aa))) (q (q (w 0x115404f86b10c8a 0x33406e409f892e 0x3fc24587f90046 0x263c38483610afa) (w 0x1c9c32e83290066 0x27c0c8802d0542 0x1ae424b826d039e 0x2b4435a86bd0d66)) (q (w 0x3ec08e40238022 0x1acc11a86af0a6a 0x8c568869d0d6a 0x6345098466813f) (w 0xfcc01986230546 0x64435982351156 0x2b4404f82a1005a 0x4414880850046)))) (q (q (q (w 0x42ed40cd8d7a 0x17242f285d901de 0x1bc3098611066e 0x26cc11e87b9007a) (w 0x1abc4558497039e 0x1ad435986b9046a 0x27c01682a10d3a 0x1af40668023095a)) (q (w 0x8e56880690003 0xd8c1b6853314e9 0x1abc45583f300b6 0x8c34e86b50d66) (w 0x2b4400084550d62 0x17407280748047 0x13240118ad10066 0x169a011c6bd0002))) (q (q (w 0x23ac551806b0772 0xd941b4823101de 0x16342e485f30eb2 0xfcc309861101f6) (w 0x91c00986b1090e 0x73c03486af0376 0x1a7435a86bd0d66 0x8c015847315a2)) (q (w 0xc64013403d8002 0x69c254811f0eea 0xe2412e81870e9a 0x38c019805d0376) (w 0x17cc26c830d0c8a 0x1abc24386110bca 0x1ad435e86b300d2 0x132456880110522))))) (q (q (q (q (w 0x4011802b08e6 0x2b7c01e82a10322 0x24fc076846c8003 0xf4c1e540238322) (w 0xae58481a90206 0x1da43b585b90d5d 0x16e4558124807b 0x38c4ac822707b9)) (q (w 0x11b40c6819907de 0xd4c1fc822680bb 0x1740d6851b0cba 0x1ac445585bb0012) (w 0x10f422a826d0066 0x1ad435c8ad1092e 0x440008291010a 0x1c9c01e865c80bb))) (q (q (w 0x73c24b84550d62 0x17435a86b915a2 0x5a201ec0010022 0x44000803d0056) (w 0x64a000c6bd15be 0x105c20680c510aa 0x18406d40118046 0xca44be88270856)) (q (w 0xae1cf81f88047 0xf6443812d0045 0x266a02ec1230105 0x1d44460831d069e) (w 0x2035c5d10992 0xca422240018a4e 0x215c2c781c880df 0x6ac4c94075889a)))) (q (q (q (w 0x1f1c0f681c88107 0x204fc1290516 0x5340ee4001828a 0xf1c06b83b2819b) (w 0x35e224869f02da 0x22000c00115b1 0x3360258a1f019a 0x5ca000c0010d15)) (q (w 0x53c04940db86c6 0xca4028878b0556 0x25c4ab40518096 0x2b4450c80008127) (w 0xba072c2af0003 0x64078402f8846 0x189445584310b46 0x21cc440860107fa))) (q (q (w 0x19a456d86af1246 0x1af4359868b1322 0xc7419486b90ce6 0x8b426184c50736) (w 0x454a847b0452 0x1c3c11a84e681db 0x9412384830fd2 0x2ab40f284750396)) (q (w 0xcc2e684971526 0x1ae435e86b30d6a 0x2a5425685670aca 0xc82077c0e50002) (w 0x91c4c884350fd2 0x2ab40f28149004a 0xcc24b809d1526 0x1ae435e86b30d6a))))))) (q (q (q (q (q (q (w 0x454a80ed01de 0x91c371892c81db 0x82409b89a70c8a 0x1ad424b810501f2) (w 0x3b435c86bd0d66 0x22076c001152a 0xca4060851d011e 0x28640008a950112)) (q (w 0x419480d308f6 0x14c3d8870481a7 0x1ae433986b30d6a 0x14e00086af0d16) (w 0xbe000802f0b9d 0xbc4b680cf0741 0x14c358402f8002 0xe6c18e89910a76))) (q (q (w 0x2a5423d822d0986 0x108400080d301da 0x14e076853d01da 0x112434f83311229) (w 0x52416588db11b2 0x17a419f40ed8002 0x44a482c10226 0x3c6138800081df)) (q (w 0x207cc2c50001 0x2a5400040fb840e 0x47626b80008207 0x208fc1570001) (w 0x524000412582aa 0x5160a980008253 0x20a4c2b70001 0x4f4000414d8566)))) (q (q (q (w 0x53e15c8000827b 0x20a9c2cb0001 0x3940ff41558582 0x16602c800082af) (w 0x20b0c1610001 0xac4000416984f2 0x5ce102800082db 0x20c3c2c90001)) (q (w 0x3943b2418d856a 0x69e28a80008333 0x20d4c51d0001 0x148400041ad91ee) (w 0x77629280008377 0x20f2c8070001 0x225400041ed8966 0x44e089800083ff))) (q (q (w 0x20d0c1a10001 0x2c1400042058a7e 0x89e54d8000840f 0x2118c94b0001) (w 0x1f54000423d8736 0x9e64e4800084e3 0x2145ca250001 0x270c00042919452)) (q (w 0x7860f080008547 0x20fdc1fb0001 0x80c00042018402 0xabe2a780008407) (w 0x2104c2090001 0x285c00042b18576 0x90612080008567 0x20f1c1e30001))))) (q (q (q (q (w 0x1ebc00042b595e2 0x83e1078000856f 0x215cc6030001 0x84c00042118422) (w 0x4c609880008427 0x215dc9a30001 0x156c00042bf8b7e 0xb0e2ea80008583)) (q (w 0x2162c4cf0001 0x7ac00042c78fbe 0x88e111800083d7 0x2164ca2d0001) (w 0x219400042cb9146 0xaf615e8000859b 0x2114c2290001 0x2bac0004237846e))) (q (q (w 0x8fe11f8000859f 0x2168c3ad0001 0x39417e425384a6 0xb763aa800085af) (w 0x2175c9470001 0x2a9c00042ef91b2 0x95612a800085e7 0x212bc2570001)) (q (w 0x173c000425984b2 0xbf6072858085eb 0x2180c81b0001 0xaa40004305935a) (w 0xc2e24c80008553 0x2189c5e10001 0x15b400043158c2a 0xc662a68000862f)))) (q (q (q (w 0x218dc8ad0001 0x224000425b84b6 0x8b611680008113 0x2080c1010001) (w 0xbec000427784ee 0x26604c800085f7 0x2142c2850001 0xa4c000431f8962)) (q (w 0xc864a480008527 0x2195c45b0001 0x207c00042e985d2 0xa6614c8000865b) (w 0x214ec29d0001 0x75c00040d581aa 0x52e0a5800083af 0x2048c0910001))) (q (q (w 0x93c000432f9582 0x6160c28000849f 0x211dc23b0001 0x18ac0004335913e) (w 0xcee3fe8000866f 0x219ec8db0001 0x39401d4001813a 0xcf422483328077)) (q (w 0x50c0e4409d82a6 0xc840a1c22701cb 0x245c09680610667 0x14c558433d910e) (w 0x45c2868578868f 0xbbc224876d0d3e 0x26a08bc12902a6 0xbb40138735017e)))))) (q (q (q (q (q (w 0x7d429b81bd05b6 0x1db422a80d903e6 0x524047825f03aa 0xc540ce80090392) (w 0xd1c0298117063e 0xc2a013c16100b2 0x26e14e811d0762 0x9e02980271629)) (q (w 0x27aa05fc0d904e9 0x5240b6833f0a1a 0x5840138059033a 0x21d20f9c053068e) (w 0x2a0c01c83f302ea 0x2b142b186c71042 0x115435881f30d36 0x10840298347004e))) (q (q (w 0xacc2bb4027868e 0x3945568187044a 0x67408e808f0182 0x9c1a38053062a) (w 0xfd41c840c18096 0x13a419e80f507be 0x4a422a81bd0d62 0xd7c11382b1073a)) (q (w 0x9401080e51586 0x2084004826f011e 0xc7c18a869b0ac6 0xd1c029804b0182) (w 0xd1c22a4021804e 0x1c1446181f8804b 0x76c21786ed05ca 0x1dfc3ad85fb0222)))) (q (q (q (w 0x167c2cd86b90d5e 0x9e07a88870b3a 0x1a4424b82e50361 0x1a64349868d0d2a) (w 0x21c2060c6b10d2e 0xc7435782351156 0x4b435e83f3111a 0x304339802701ea)) (q (w 0x9421086b30d62 0x86010834700a6 0x2c5420781170479 0x96010834700a6) (w 0x1adc56480ed081d 0x96012802100a6 0x94207823d1591 0x108401080530d6e))) (q (q (w 0x860298af5068e 0x1b32012c13904bd 0xfcc34186ed0866 0x9e35882150d22) (w 0x1f8440c862d05bd 0x40c0ce4053811e 0x3b60818ab08183 0x168c34d89171041)) (q (w 0x940bf41118bea 0x5b4076811d041e 0x40c0b080c10292 0x8dc32540258042) (w 0x2ca08bc47b0183 0x2ce169816702c6 0x2cc1c4844304ed 0x7240f2813703de))))) (q (q (q (q (w 0xc8419380cf0346 0x2ce00082c305ea 0x19ca08bc1170041 0x59e2d1868b110e) (w 0x59c302863d0d65 0x4e417984550d62 0x4b409482570246 0xaea0bac14f02aa)) (q (w 0x96c37f829109f2 0x72409b861903aa 0x5d407881690346 0x8406a80d3022e) (w 0xd640b24117804a 0x724072842d0436 0xc840aa80cf0346 0x39606a82f501de))) (q (q (w 0x2ac20b2c0f90391 0x27c3304175822e 0x58c1ba8027061e 0x115c339811109ea) (w 0x29ac05884db05be 0x7fc215839f0752 0x82c02786b10232 0x1af403080090112)) (q (w 0x2ab410d81d503de 0x72409b86190342 0x67407881690346 0x354012811702ea) (w 0x2cc12d40258042 0x11c0ef807b058a 0x26444d3812903c2 0x35408180d30aa2)))) (q (q (q (w 0x1ec04c40278042 0x17419f83b10012 0x4a402381231562 0x9c2a88991134e) (w 0x302012c021004a 0x9401084210fea 0x5bc17c835e804f 0xf2432080530fc2)) (q (w 0x11e29d876d01a2 0x9421080271561 0x96423d823a804b 0x9e08182c5057e) (w 0x241428b1d0535 0x53c17982d304f2 0x49410180570516 0x74c1648027023e))) (q (q (w 0x84013caf50206 0x23c0a14021804a 0x960f683210012 0x672029c1490339) (w 0x9e4090405d829a 0x1ad203dc103050a 0x1af434586af0386 0x7240c381fa8113)) (q (w 0x27e0a5850e8133 0x22c00040b18042 0x82042c08504b6 0x88c19f408b84da) (w 0x5140ce83150a16 0x2c40a280850183 0x96a058c08b0042 0x1b6c57a800f034e))))))))) (q (q (q (q (q (q (q (q (w 0x33401386b9020a 0x2c40108255028a 0x13740e080aa801f 0x6242b7816308ae) (w 0x8a406384290392 0xbd403f85e903d6 0xb0c190847b0ad2 0x40c0428001058a)) (q (w 0x840a2800f0296 0x84141800e8043 0x27411e40218116 0x3c29e8020804f) (w 0x8623d8184801f 0x40c14e83af067d 0x25fc06c89d680ff 0x72404a87a90872))) (q (q (w 0x8a40f583af05ba 0xbd419080010682 0x143c089807f01de 0x1fe010847b001e) (w 0x21621e810b0855 0x1fc00280ed05e9 0xde414082de80ff 0x10e41d484288117)) (q (w 0x2994047808a813b 0x9423c84550136 0x3c04e804b01a6 0xa4427c820c804b) (w 0x8b427581d68117 0x4dc11081a304ee 0x60c045825b003a 0x416282c30642)))) (q (q (q (w 0x26a045c00f0206 0x142c0aa408f82c2 0x22c23c808f0137 0x13c19940ab80fe) (w 0x7b400480ab085a 0x1fc0458479011e 0x6ec0b6819c811f 0x672055c33f087a)) (q (w 0x742058c07f0116 0x1a6c29680650c9a 0x2fc41086c70072 0xe7c05880f10392) (w 0xc0558059067e 0x1154358808b011e 0x26c007807f004a 0x22c0478003067e))) (q (q (w 0x29e201cc07f004a 0x6c1f640598436 0x98418382cf0dfe 0x11a423680a7072e) (w 0x3c11b850f05aa 0x8941a084c301a6 0x11a2032c47b0452 0xa1c276850f0bde)) (q (w 0x108c2128065045a 0x3c26182290406 0xe4558812508f6 0x864169406581da) (w 0x34c029803880ff 0xc2411581b8811f 0x56c16f81e710c6 0x26e22585fd087a))))) (q (q (q (q (w 0x72c4108a4f0d35 0x1740a7826304de 0x115453286b10136 0x4b40078129024a) (w 0x34c04780650072 0x68c078819c80bb 0x34c047805d00b2 0x1aba02cc065001e)) (q (w 0x218c32c87830a82 0x13941b1846907de 0x17635881670c4a 0x23e0a780cb108d) (w 0x189433d83030d05 0x11dc262816700ba 0x10f405486b90d62 0x194096800f08aa))) (q (q (w 0x40c101824700b2 0x1dec345405d8072 0x1ea04dc65912b2 0x72c00b809b036e) (w 0xb4c10c828d0412 0x3640e4407b8442 0x15d4357409b815a 0x72401982ce8153)) (q (w 0xc7405440ab81e2 0x3c404d80ab14fe 0x1ae4081807b029e 0x174004867308aa) (w 0x4a408f81250406 0x19401c812d001e 0x81a02ec0590206 0x7a43bd81cb0082)))) (q (q (q (w 0x2534237404192b2 0x8a421184ed08d2 0x48c53081290986 0x81a03dc1030406) (w 0x1a2a00bc015002e 0xd4c32b40418082 0x10433786830cea 0x5c0b381270bea)) (q (w 0x7240a78285051a 0x1ec10084ff0012 0x4941018a610272 0x16401c812d023e) (w 0x115435880d50206 0x106032800f00ba 0x15dc286888510a1 0x47c094884d108e))) (q (q (w 0x10458a819d087a 0x3c01c806500b2 0x106094840e8073 0x103c0c88a0d001d) (w 0xe601c80410072 0x130c114802f0459 0x11ec5588103058a 0x2bc02380e48083)) (q (w 0x11e007803901a6 0x40c16287ef0165 0x2ac402380d508f6 0x6cc2ab40418082) (w 0x29c1cb831104c2 0x23c234846d0ad6 0x1864211840d044a 0x130c1a08229045a)))))) (q (q (q (q (q (w 0x8455881250206 0x10423d8039001e 0x8403d8ab08043 0x108423d800f0082) (w 0xc5c20740218072 0x27c01040398322 0x22c01280c08083 0x9601081450082)) (q (w 0x672020c05b0d79 0xbc4bc4047858a 0x7ac16282c3027e 0x1fd426188cf0842) (w 0x40c0128021001e 0x92010c021028a 0x1fb2010c0210506 0xb1415f833508f6))) (q (q (w 0x8400781470002 0x47c00440258206 0x3c0a3802f824a 0x8457a80250042) (w 0x3c0768414801f 0x36412183268043 0x4007809902f6 0x11c01082f50642)) (q (w 0x1661908242804b 0x724110848f026d 0x9411683210586 0x5ea012c00f0042) (w 0x16404a802501b2 0x408982f5000a 0x2ac40108047001e 0x6d2000c00f082a)))) (q (q (q (w 0xc840e48295091e 0x3b40078001048a 0x600784151562 0x1fa012c10300a6) (w 0x94401740478442 0x14e0128001001e 0x1aca017c02f0001 0x49a02cc647124a)) (q (w 0x6e42b8851907a2 0x4ec21380b9096a 0x59c3028059087a 0x7dc24985450d62) (w 0xc4c12982610366 0x80c0928129025a 0x5c14282930002 0x4cc549801f0d7a))) (q (q (w 0x14c017800f004a 0x11c10c82c0802f 0x80c0178293002e 0x94000800f0252) (w 0xb340e440179562 0x80c02b864b0992 0x9400b82450002 0x192a00bcab1001e)) (q (w 0x26440c981950ed6 0x105400b80010252 0x14e40078547001e 0xc4c3254001801e) (w 0x3c00080210122 0x3c2a3800f082a 0x4009850e8003 0x19cc296868a801f))))) (q (q (q (q (w 0x5e35889b51156 0x7e359876b0cb9 0x73c39e80f50a5d 0x19cc35a868b136a) (w 0x162429740218002 0x9624b80010d16 0xbe021803f0bc5 0x1e2c07380350cb9)) (q (w 0xca4030842b0e7a 0x2ac400082a512fa 0xfe29d86b0806b 0x26d439e804381ea) (w 0x7f407d81c9006a 0x73c3398ab1001e 0xd6000868b0d6a 0x5a021c0430d15))) (q (q (w 0x170c14b85090a76 0x1abc0218a910b3a 0x1a2c0e78035130e 0x11ec00086730d6a) (w 0xd63258ab1001e 0x1544021c15301ad 0xb40c880111322 0xd42ac86bf008f)) (q (w 0x91c5224035801e 0x13c418e8a0b06c6 0x1d4446081fd0392 0x43f784c90512) (w 0x11c2874053860a 0xaa202bc02d0c96 0x4c0004059892a 0x3d402ec6b100b7)))) (q (q (q (w 0x19600081cf0f7a 0x184038897d0d5d 0x4558806500e3 0xe02032c6b50ce6) (w 0x1ee558864b01f2 0xddc42281970d61 0x16432e407f8046 0x1fc35787250c02)) (q (w 0x14ac262842f0e96 0x3e40008231035a 0x110403f874a80b3 0x1aca03fc3290856) (w 0x20a4017876b046a 0x1abc010802502ae 0x16bc02c86bd00fe 0x1ae4126824b0afe))) (q (q (w 0x1ad4000834b04fa 0x156403d864b00e2 0x401a8ab10abe 0x1a2c3398065048e) (w 0x1f3c004402180ae 0x962e281250652 0x9429581cf01e5 0x17ec03e80dd0466)) (q (w 0x166c1a580450b6a 0x4b40bc87470b3e 0x6340fe83290ea2 0x261c0048a5f06c6) (w 0x96000811f024a 0x1ac4170802b0ff1 0x18400c87e90556 0x4b423d8329004a))))))) (q (q (q (q (q (q (w 0x1d440c683708033 0x5a012c7ef0992 0x1ad40e7817d0a12 0x3d432580190002) (w 0x26d4010812d0d62 0x8432580190002 0x1a2c33980010026 0x131428c40139562)) (q (w 0x8647080508033 0xae53481650701 0xd8c03a881d0f15 0x7f425f831d06a2) (w 0x1d6c0158247045e 0x1ac448b859f0b6a 0x4c00086af0a8a 0x2ac4264844d0ce6))) (q (q (w 0x3e455a81c88057 0xac4cf8a011556 0x132422680130002 0x1514009402b9562) (w 0x18841f9801e805f 0x1c5407a885305ae 0x7e48b859d0efe 0x7a01ac2351249)) (q (w 0xd2c125876b1052 0x7e35e86b90002 0x11a432283630051 0x154c32e83ef0ed6) (w 0x214c28182650c42 0x167c2c8859d0e2a 0x642724029922e 0x1914234836f1412)))) (q (q (q (w 0xa4414876b05fe 0x1d2c00f8a7b0f7a 0x187c2fd80350d66 0x245c2cf859b039a) (w 0x1af401786b101ea 0x19cc2b386af0d72 0x44da80010056 0x7e29c80128033)) (q (w 0x18401040198032 0x1394486860e8053 0x1d2c1b1834b0ee6 0x1dc52f807d0d66) (w 0x167c30f80510042 0x3d41a68567122e 0x1af400080290d72 0x640098ab100da))) (q (q (w 0x19cc01786b1003e 0x1182009c64b0d16 0x1dc3368009054e 0x151c00940198096) (w 0x862a48012803f 0xb9a014c53d0025 0x1af435986b107e6 0x7c35a86b90d5e)) (q (w 0x11a2015c0290042 0x268418e83630902 0x36c234402f9492 0x2a9432e85dd0ed6) (w 0x179c31d85a30c36 0x26d435e86b1005e 0x10f400086b50d5e 0xac0148021003e))))) (q (q (q (q (w 0x2ac4339864b0d72 0x29243af822e8043 0x7f409586b1048e 0x1fbc0128549063a) (w 0x2ac435780010ea2 0x156435a847b0d7e 0x40108013136a 0xc3200fc029003e)) (q (w 0x19ca010ca910f02 0x2bdc359401f803e 0x4c06f801e804b 0x11c09489908027) (w 0x4a4021401f8022 0x150c18b81928053 0x1542015c0130322 0x64401589910052))) (q (q (w 0x4c00f8013005a 0x97427d40138c96 0x62400d8096803f 0x25ec0c740298316) (w 0x2182015c001012e 0x1974580823507ea 0xbe1ea86b31156 0x14e401f8009056a)) (q (w 0xba01ac01305a2 0xfc00980351136 0x4c55881450a72 0xc044ab81be805f) (w 0xa401580970012 0x722015c0010026 0x23040c78abf094e 0xcc407e84110462)))) (q (q (q (w 0x9c4218445037e 0xac00282f501f6 0x4c00082d10052 0x28401f83d51562) (w 0x14f40098145005e 0x63c041818a805f 0x71c0a8403580e6 0xfe10882f504f6)) (q (w 0x25c0048109031d 0x10e00982d10002 0x1ae2017c02f0c95 0x5cc10f4045849e) (w 0x14ec00482f505a2 0x14e401780130002 0x1464578ab0808f 0xca452e87f30531))) (q (q (w 0x2ac44c3818101f6 0x4c000804700a2 0x11e29c847b005e 0x1462e581150549) (w 0x5140178013008e 0xbe01780df0026 0x119c01a82b50011 0x6c01682e901fe)) (q (w 0x4c0c881890316 0xbe017864b008f 0xbdc04088d11475 0x51429e802e80af) (w 0xb44558402f8026 0x1c7a02cc0130012 0xad4580895904ce 0x15642fd86bf0056)))))) (q (q (q (q (q (w 0x8d435e892507e6 0xbc00986b30d16 0xad40494065800e 0x19402e4071800e) (w 0xc438f405d80b2 0x1ac43328959124a 0x63c071810f01fa 0x1a2c11a86bd049e)) (q (w 0x17400286b90d66 0xd0a018c013005e 0x1814196834b0b1a 0x7c406780610102) (w 0x455882a512fa 0xc402580090026 0xbc35e805b0d62 0x4c01880510d66))) (q (q (w 0x92018c013028a 0x96018802f0a8e 0x140868045031d 0x5140188013004a) (w 0x15640cc40258026 0xc7421786af10ba 0x119c33282eb058e 0x90400480710192)) (q (w 0xb401780010596 0x6240c5801b00c2 0x4c0128191028a 0x940a280470df6) (w 0x24c4022402f8026 0xba018c1910316 0x62c00d803100ae 0x64400981450312)))) (q (q (q (w 0x1d6c0354025804a 0x156452386bf0be2 0x1a2c35788ab0cba 0x14e43fa86b10d66) (w 0x14ec038823f005f 0x4009802500b2 0x4c16880088063 0x192c53a8ab0808f)) (q (w 0x63c04b80a50146 0x14600381090f4e 0x13244218a010e89 0x1c01280130056) (w 0x143c55880590c96 0x164018802500a2 0xba003c0010026 0xae2015c0250a76))) (q (q (w 0x1840e2805304f6 0x3dc3f5818f02be 0x12dc015889b01fa 0x3ec00084450ba2) (w 0x14ec003800505ea 0xae00980250fea 0x722007c545001d 0xbe12e8a01026a)) (q (w 0x13bc1ca81d905e1 0x143c017826902be 0x3ec01280010256 0x111425b84b9064a) (w 0x19a017c00505ea 0x8e4367865513aa 0xbc32540318ab2 0x2ac40158007001e))))) (q (q (q (q (w 0x215a007c549000f 0x6fc0e482b9014a 0xcb40f1821d031e 0x24c408380e100e2) (w 0x40048335056e 0x5dc0e081588057 0x6fc3fb84bd0202 0x164c102812b04d2)) (q (w 0x14f400080270992 0x9e0098189004a 0xc7400a801d0062 0x4341a28445031e) (w 0x3c074802b000a 0x94009853d0002 0x1524074400f800e 0xae01280130056))) (q (q (w 0x5400e80271571 0x140868345031e 0x1c009800f0056 0x9c445d40079562) (w 0xb64191841b038a 0x6fc036845705a6 0x30c0c487c302c6 0xa8c04083af0756)) (q (w 0x209c0c0832914ba 0x94009804712fa 0x2344be400f800e 0x2ac40038013001e) (w 0x4c0a2800701be 0x3e0d28790800f 0xe3c24e801f0391 0x3ec25b819b066e)))) (q (q (q (w 0x324196846705d6 0x11c014897b00e2 0x94000802b01d2 0x6240c5801b005a) (w 0x5600980070322 0x66c25b838f08c9 0xcdc0e4825d05d6 0x2403880c908ce)) (q (w 0x2ec014897b02aa 0x400a847b060a 0x62c00d802d004a 0x4c00381910312) (w 0x5600981451562 0x3fc51d800f0011 0x6240c5801b0102 0x1dd2007c19105ee))) (q (q (w 0x4f407f84671136 0x4c0038015001e 0x5603c818a800f 0x1e9a00dc3290675) (w 0x4c0238043035e 0x62200ec549000e 0x32400fc097035e 0x1ea43254025931a)) (q (w 0x1c0008047004a 0x96009801d01d2 0x9450f801f031d 0x4c000801d01d2) (w 0x10f452e401d800e 0x2664147401f800e 0xae4287884504e2 0xcac0a087670312)))))))) (q (q (q (q (q (q (w 0xca452e8181019e 0x11c0038013104e 0x74023801b003e 0x37c003801d02d6) (w 0x192a00dcab1003a 0x20dc1f683a5010a 0xfc4f1805f0876 0x1417a80010006)) (q (w 0x1c009810f0a76 0x6bc00a40038036 0x7609d87a8802b 0x10f42b885130f51) (w 0xc00ec01d0992 0x1c00d8015000a 0x14037864b0026 0xe55880030036))) (q (q (w 0x142a4801d0c95 0xc08685cb002a 0x2ac400980070036 0x1084001c013028a) (w 0x1e0018a18800b 0x67a009c0030829 0x103c062831902ba 0x3ac02040158006)) (q (w 0x1af420a865d0d6a 0xc02d86b1000a 0x1b7200dc68b0002 0x1c00d401d808a) (w 0x1ad413586bc8037 0x7e32e868b0d72 0x402d86b1000a 0x9600980031432)))) (q (q (q (w 0xc00d801300d2 0x46c030835e804f 0x1af400681cf05c2 0x197434586b30d6a) (w 0x7743f089590ce6 0x401286590d62 0x2864009802708f2 0x16c33280030036)) (q (w 0x5c418d400d800a 0x1240a9812907e2 0xc241af80a30372 0x107417d87c1055e) (w 0x24d40ee843d1206 0xf5c588847900b6 0xc013800d0bfa 0x9400280130036))) (q (q (w 0x15440088014801b 0xd22006cb15001a 0xcc4be40118066 0x34008877a802b) (w 0x39c00986b5039e 0x4339865d0d16 0x6c50c800512b2 0xe42a8400d8006)) (q (w 0x51400a400d801a 0x6a441240118006 0x3200ac32912fa 0x472012c01b0022) (w 0x6740a2804b00be 0x3400f86b10006 0x14001801b1432 0x1aca00fc0010026))))) (q (q (q (q (w 0x15401b81450306 0x87c58082bd0cd2 0x7c22a844d0d62 0x4c0068001004a) (w 0x6c50c868b0cba 0x7e00286bd0006 0x7c35f80111285 0x5200dc01b001a)) (q (w 0x16c0438003028a 0xc7c0a282ac802b 0x340018a19004a 0x17ec00c400d8036) (w 0x2d200cc1290b36 0x26d43578017073e 0x111c197401b8002 0x19cc00d86b2803f))) (q (q (w 0x6e009805b0d72 0x1acc07a80770d79 0x19cc345805b0d62 0x1ad200dc0050036) (w 0x8635786bd0042 0x16c35880f50002 0x19cc3598013000a 0x6401e40258d16)) (q (w 0xc19481a90046 0x1ac403686b301ea 0x6c012867300b6 0xc50c868b000a) (w 0x92405e82fc8033 0x1a3c23f81cd053e 0x191407a89170236 0x16c27e86b1002e)))) (q (q (q (w 0x3400186af136a 0x73c00286bd0032 0x434580130d6a 0xde41d488a0802f) (w 0xc01980171282 0x125c2dc40178032 0x5c33940198d72 0x25f200bc0031432)) (q (w 0x6e00180330252 0x121c0fe831d10f5 0x1d6c39682331492 0x26d42fa85f10b1a) (w 0x73c15086af0112 0x6c00080170d16 0x1acc00986b5000a 0x6e3398017081e))) (q (q (w 0x18fc1a58a070d69 0xd8c1c384150d5e 0x27443183290bfe 0x10fc094801f0262) (w 0x1a2c15081910002 0x34003801b07a6 0x1e0018017081e 0x175c2c5812f110d)) (q (w 0xb8c19c85c7086e 0x249414b800b0772 0x244d283dd1546 0x12c2fa860504c6) (w 0x73c01d819d063e 0x1af435a802107e6 0x3d400180010d66 0x4c003805b0d62)))))) (q (q (q (q (w 0x2c543458567000a 0x2bd2005c673000e 0x8f2005c00b000e 0x4a4224827f042e) (w 0x103c0008b1502a6 0x2e00589a7000e 0x18c02d84a50d61 0x1a2c35a8645039e)) (q (w 0x1dac0ce82630002 0x1c0058013001a 0x5e3398007162a 0x2bd400b80390015) (w 0x3f42e54007800e 0x22005c04b0426 0x2a004c775006a 0x340018001028a))) (q (q (w 0x3c39f87748017 0xad400e400f8322 0x1c00681ab1136 0x1abc0e78018802f) (w 0x1434586b50d7a 0x5e00980170002 0x560038013002a 0x1c00a800b002d)) (q (w 0x226c02d8008802b 0x26003800d056a 0x1af41b6827309b1 0x1acc35a86450d5e) (w 0x24002805b0d62 0x44002c0010026 0x1c002800b000e 0xdcc1cf82ea800b)))) (q (q (w 0x13c026815504c6 0xa40c582e501c6 0x4f40e786af0312 0x644150868b001e) (w 0x2400286b501fe 0x1c00680010026 0x405b80148003 0xc50c800d000e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h61 h95 h96 h97 h109 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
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
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2250,Z3762⟩,⟨Z335,(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3978⟩,⟨Z545,(R u34 Z1812 34),(R u61 Z2918 61),Z4167⟩,⟨Z752,Z2046,Z3324,Z752⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),(R u109 Z2309 109),Z3830⟩,⟨Z378,Z1403,Z2690,Z4056⟩,⟨Z612,(R u109 Z1880 109),Z2966,Z612⟩,⟨Z792,Z2068,Z3465,Z792⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1179 u95 95) u119 119),(R u109 Z2361 109),Z3901⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z4103⟩,⟨Z650,(R u98 Z1937 98),(R u127 (R u123 Z3056 123) 127),Z650⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2145 98),Z3572,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z300,(R Z1234 u96 96),(R (R Z2459 u47 47) u64 64),Z3931⟩,⟨(R Z510 u66 66),Z1746,(R (R Z2880 u55 55) u64 64),Z4138⟩,⟨Z705,(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3137 61) 63),Z705⟩,⟨(R Z965 u81 81),(R u123 Z2199 123),Z3683,(R Z965 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,Z2256,Z3769⟩,⟨Z342,(R u82 Z1325 82),(R u123 Z2622 123),Z4034⟩,⟨Z551,(R u98 Z1827 98),(R u61 Z2931 61),Z551⟩,⟨(R (R Z773 u95 95) u111 111),Z2053,Z3335,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1121 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3848⟩,⟨Z400,Z1436,(R Z2697 u114 114),Z4062⟩,⟨Z616,(R u109 Z1892 109),Z2998,Z616⟩,⟨Z807,(R u109 Z2096 109),Z3495,Z807⟩⟩,⟨⟨(R u65 Z227 65),Z1185,(R u109 Z2365 109),Z3907⟩,⟨(R u65 Z447 65),Z1535,Z2781,Z4110⟩,⟨(R u109 Z654 109),(R u98 Z1948 98),(R u127 (R u123 Z3063 123) 127),(R u109 Z654 109)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2154 98),Z3579,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z314,Z1248,(R (R Z2482 u111 111) u128 128),(R (R Z3946 u32 32) u96 96)⟩,⟨Z519,Z1777,Z2897,Z4154⟩,⟨Z718,Z2016,Z3220,Z718⟩,⟨(R u18 Z981 18),Z2211,Z3703,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1070 u81 81),Z2265,Z3791⟩,⟨Z346,Z1341,(R u123 Z2640 123),Z4041⟩,⟨Z557,(R u98 Z1837 98),Z2946,Z557⟩,⟨Z777,Z2057,Z3395,Z777⟩⟩,⟨⟨Z184,(R (R Z1154 u31 31) u55 55),Z2342,Z3860⟩,⟨Z404,Z1478,(R u61 Z2709 61),(R (R Z4068 u32 32) u96 96)⟩,⟨Z620,(R Z1901 u97 97),(R Z3015 u114 114),Z620⟩,⟨Z814,(R u109 Z2109 109),Z3536,Z814⟩⟩,⟨⟨(R u65 Z237 65),Z1211,Z2370,Z3915⟩,⟨Z455,(R Z1547 u96 96),Z2788,Z4115⟩,⟨(R u109 Z659 109),(R (R Z1982 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),(R u109 Z659 109)⟩,⟨(R Z940 u17 17),(R u98 Z2163 98),Z3635,(R Z940 u17 17)⟩⟩,⟨⟨Z320,Z1268,(R (R Z2486 u111 111) u128 128),Z3965⟩,⟨Z529,Z1782,(R (R Z2906 u119 119) u128 128),Z4158⟩,⟨Z722,Z2031,(R (R Z3224 u125 125) u128 128),Z722⟩,⟨(R u82 Z1000 82),Z2226,Z3721,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),Z2269,Z3823⟩,⟨Z350,(R u123 Z1371 123),(R Z2670 u50 50),Z4048⟩,⟨Z564,(R u98 Z1841 98),(R u123 Z2954 123),Z564⟩,⟨Z782,Z2061,Z3445,Z782⟩⟩,⟨⟨Z194,Z1161,(R u109 Z2356 109),Z3869⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2745,(R (R Z4075 u32 32) u96 96)⟩,⟨Z645,(R u34 Z1916 34),(R u127 (R u123 Z3049 123) 127),Z645⟩,⟨(R Z824 u96 96),(R u34 Z2122 34),Z3543,(R Z824 u96 96)⟩⟩,⟨⟨Z287,Z1218,Z2435,Z3923⟩,⟨Z489,(R u98 Z1735 98),(R Z2802 u114 114),Z4123⟩,⟨Z665,Z1988,(R u63 (R u61 Z3125 61) 63),Z665⟩,⟨Z953,(R (R Z2191 u47 47) u59 59),Z3642,Z953⟩⟩,⟨⟨Z331,Z1280,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3972⟩,⟨Z541,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z4162⟩,⟨(R (R Z748 u31 31) u47 47),Z2042,(R Z3228 u125 125),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2233,Z3756,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,Z2253,Z3763⟩,⟨Z336,(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),Z3979⟩,⟨Z547,(R u34 Z1814 34),(R u61 Z2919 61),Z547⟩,⟨Z755,Z2047,Z3325,Z755⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),(R u109 Z2311 109),Z3831⟩,⟨Z387,Z1404,Z2691,Z4059⟩,⟨Z613,Z1881,Z2968,Z613⟩,⟨Z795,(R (R Z2089 u33 33) u45 45),Z3467,Z795⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1180 u95 95) u119 119),(R u109 Z2362 109),Z3902⟩,⟨(R u65 Z441 65),Z1532,(R (R Z2752 u119 119) u125 125),Z4105⟩,⟨(R u109 Z651 109),(R u98 Z1938 98),(R u127 (R u123 Z3057 123) 127),(R u109 Z651 109)⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3575,(R u82 Z906 82)⟩⟩,⟨⟨Z308,Z1235,(R (R Z2460 u47 47) u64 64),Z3935⟩,⟨Z512,Z1754,(R (R Z2881 u55 55) u64 64),Z4139⟩,⟨Z713,Z2011,(R u63 (R u61 Z3139 61) 63),Z713⟩,⟨(R Z966 u81 81),Z2200,Z3684,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1064,Z2258,Z3784⟩,⟨Z343,(R u82 Z1328 82),(R u123 Z2629 123),(R (R Z4035 u32 32) u96 96)⟩,⟨Z554,(R u98 Z1828 98),(R u123 Z2940 123),Z554⟩,⟨(R (R Z774 u95 95) u111 111),Z2054,Z3337,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z172,Z1129,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3849⟩,⟨Z401,Z1440,(R Z2699 u114 114),Z4063⟩,⟨Z617,(R u109 Z1893 109),Z3003,Z617⟩,⟨Z808,(R u109 Z2097 109),Z3505,Z808⟩⟩,⟨⟨(R u65 Z231 65),Z1186,Z2367,Z3909⟩,⟨(R u65 Z449 65),Z1536,Z2782,Z4111⟩,⟨Z656,(R u98 Z1950 98),(R u123 Z3068 123),Z656⟩,⟨Z917,(R u98 Z2157 98),Z3613,Z917⟩⟩,⟨⟨Z316,(R Z1260 u17 17),(R Z2483 u111 111),Z3949⟩,⟨Z522,Z1778,Z2898,Z4155⟩,⟨Z719,Z2019,Z3221,Z719⟩,⟨(R u82 Z997 82),(R u123 Z2212 123),Z3706,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1072 u81 81),Z2266,Z3792⟩,⟨Z347,(R (R Z1364 u31 31) u59 59),(R Z2643 u119 119),Z4044⟩,⟨Z561,(R u98 Z1838 98),Z2948,Z561⟩,⟨Z778,Z2058,Z3397,Z778⟩⟩,⟨⟨Z185,(R (R Z1155 u31 31) u55 55),Z2344,Z3861⟩,⟨Z405,Z1479,(R u61 Z2718 61),(R (R Z4070 u32 32) u96 96)⟩,⟨Z621,Z1905,(R Z3016 u114 114),Z621⟩,⟨Z816,(R Z2114 u97 97),Z3539,Z816⟩⟩,⟨⟨(R u65 Z238 65),Z1212,Z2371,Z3916⟩,⟨Z471,(R Z1552 u96 96),Z2793,Z4118⟩,⟨(R u109 Z660 109),(R (R Z1983 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),(R u109 Z660 109)⟩,⟨Z948,Z2166,Z3637,Z948⟩⟩,⟨⟨Z328,Z1271,Z2488,(R (R Z3966 u32 32) u96 96)⟩,⟨Z530,Z1789,(R (R Z2907 u119 119) u128 128),Z4159⟩,⟨Z724,Z2039,(R (R Z3225 u125 125) u128 128),Z724⟩,⟨(R u82 Z1007 82),Z2229,Z3722,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1103 82),Z2270,Z3826⟩,⟨Z351,(R Z1388 u95 95),Z2678,Z4049⟩,⟨Z565,Z1850,Z2958,Z565⟩,⟨Z784,Z2062,Z3460,Z784⟩⟩,⟨⟨(R u1 Z205 1),Z1167,(R u109 Z2357 109),Z3881⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨Z646,(R u34 Z1922 34),(R u127 (R u123 Z3050 123) 127),Z646⟩,⟨(R Z826 u96 96),(R u34 Z2125 34),Z3559,(R Z826 u96 96)⟩⟩,⟨⟨Z288,Z1224,Z2453,Z3924⟩,⟨Z497,(R u98 Z1736 98),(R Z2804 u114 114),Z4135⟩,⟨Z678,(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3126 61) 63),Z678⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3665,Z960⟩⟩,⟨⟨Z332,(R Z1285 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3975⟩,⟨Z542,Z1799,(R Z2911 u128 128),Z4164⟩,⟨(R (R Z749 u31 31) u47 47),Z2043,Z3317,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2235,Z3758,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,Z2254,Z3764⟩,⟨Z340,(R u82 Z1319 82),(R (R Z2619 u55 55) u59 59),Z3980⟩,⟨Z548,(R u34 Z1815 34),Z2922,Z548⟩,⟨Z761,Z2051,Z3327,Z761⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R u109 Z2320 109),Z3832⟩,⟨Z388,Z1423,Z2692,Z4060⟩,⟨Z614,(R u109 Z1886 109),(R Z2990 u50 50),Z614⟩,⟨Z804,(R u109 Z2091 109),Z3491,Z804⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1181 u95 95) u119 119),(R u109 Z2363 109),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1533,Z2753,Z4108⟩,⟨Z652,(R u98 Z1942 98),(R u127 (R u123 Z3061 123) 127),Z652⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3577,(R u82 Z907 82)⟩⟩,⟨⟨Z309,Z1239,Z2474,Z3938⟩,⟨Z513,Z1763,(R (R Z2883 u55 55) u64 64),Z4140⟩,⟨Z716,Z2013,(R u61 (R Z3149 u45 45) 61),Z716⟩,⟨(R Z967 u81 81),(R u123 Z2204 123),Z3686,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1065,Z2261,Z3787⟩,⟨Z344,(R u82 Z1331 82),Z2630,Z4038⟩,⟨Z555,(R u98 Z1829 98),(R u123 Z2941 123),Z555⟩,⟨(R (R Z775 u95 95) u111 111),Z2055,Z3339,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z173,(R (R Z1151 u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3854⟩,⟨Z402,(R Z1442 u96 96),Z2700,Z4064⟩,⟨Z618,Z1894,Z3004,Z618⟩,⟨Z810,(R u109 Z2102 109),Z3506,Z810⟩⟩,⟨⟨(R u65 Z232 65),Z1189,Z2368,Z3913⟩,⟨(R u65 Z450 65),Z1545,Z2783,Z4112⟩,⟨(R u109 Z657 109),Z1958,Z3071,(R u109 Z657 109)⟩,⟨Z922,(R u98 Z2160 98),Z3620,Z922⟩⟩,⟨⟨Z317,Z1262,(R (R Z2484 u111 111) u128 128),Z3959⟩,⟨Z525,Z1779,Z2901,Z4156⟩,⟨Z720,Z2020,Z3222,Z720⟩,⟨(R u82 Z998 82),(R Z2218 u111 111),Z3716,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1074 u81 81),Z2267,Z3799⟩,⟨Z348,(R (R Z1366 u31 31) u59 59),Z2647,Z4045⟩,⟨Z562,(R u98 Z1839 98),(R u123 Z2952 123),Z562⟩,⟨Z779,Z2059,Z3437,Z779⟩⟩,⟨⟨Z187,Z1156,Z2345,Z3864⟩,⟨(R u1 Z411 1),Z1481,Z2732,(R (R Z4073 u32 32) u96 96)⟩,⟨Z632,(R u34 Z1906 34),(R Z3017 u114 114),Z632⟩,⟨Z818,Z2117,Z3540,Z818⟩⟩,⟨⟨(R u65 Z239 65),Z1214,Z2374,Z3917⟩,⟨Z472,(R u34 Z1723 34),Z2794,Z4121⟩,⟨(R u109 Z663 109),(R (R Z1984 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),(R u109 Z663 109)⟩,⟨Z949,Z2170,Z3639,Z949⟩⟩,⟨⟨Z329,Z1273,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3969⟩,⟨Z531,Z1790,(R Z2908 u119 119),Z4160⟩,⟨Z735,Z2040,(R (R Z3226 u125 125) u128 128),Z735⟩,⟨(R u82 Z1008 82),Z2230,Z3724,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2273,Z3828⟩,⟨Z352,Z1394,Z2679,(R (R Z4050 u32 32) u96 96)⟩,⟨Z588,Z1852,(R Z2963 u125 125),Z588⟩,⟨Z786,Z2063,Z3463,Z786⟩⟩,⟨⟨(R u1 Z207 1),(R Z1176 u95 95),(R u109 Z2358 109),Z3896⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R (R Z4077 u32 32) u96 96)⟩,⟨Z647,(R u98 Z1932 98),(R u127 (R u123 Z3051 123) 127),Z647⟩,⟨(R Z827 u96 96),(R u34 Z2135 34),Z3560,(R Z827 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1227,(R (R Z2456 u47 47) u64 64),(R (R Z3925 u32 32) u96 96)⟩,⟨Z498,(R u98 Z1739 98),(R Z2805 u114 114),Z4136⟩,⟨Z680,(R (R Z2008 u111 111) u119 119),(R u63 (R u61 Z3128 61) 63),Z680⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3670,Z961⟩⟩,⟨⟨Z333,Z1288,Z2594,Z3976⟩,⟨Z543,(R u34 Z1802 34),Z2912,Z4165⟩,⟨(R (R Z750 u31 31) u47 47),Z2044,Z3318,(R (R Z750 u31 31) u47 47)⟩,⟨Z1023,Z2240,Z3760,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1058,Z2255,Z3765⟩,⟨Z341,(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),(R (R Z4019 u32 32) u96 96)⟩,⟨Z550,(R u98 Z1826 98),(R u61 Z2929 61),Z550⟩,⟨(R Z772 u111 111),Z2052,Z3333,(R Z772 u111 111)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3847⟩,⟨Z399,Z1428,Z2693,Z4061⟩,⟨Z615,(R u109 Z1887 109),Z2997,Z615⟩,⟨Z805,Z2094,Z3493,Z805⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u109 Z2364 109),Z3906⟩,⟨(R u65 Z446 65),Z1534,(R Z2778 u50 50),Z4109⟩,⟨(R u109 Z653 109),(R u98 Z1943 98),(R u127 (R u123 Z3062 123) 127),(R u109 Z653 109)⟩,⟨(R u82 Z910 82),(R u98 Z2152 98),Z3578,(R u82 Z910 82)⟩⟩,⟨⟨Z310,Z1247,Z2476,Z3939⟩,⟨Z518,(R Z1769 u33 33),(R (R Z2884 u55 55) u64 64),Z4153⟩,⟨Z717,Z2014,Z3177,Z717⟩,⟨Z970,(R u123 Z2210 123),Z3688,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1069,Z2262,Z3789⟩,⟨Z345,(R u82 Z1332 82),(R u123 Z2635 123),Z4039⟩,⟨Z556,(R u98 Z1836 98),(R u123 Z2942 123),Z556⟩,⟨(R (R Z776 u95 95) u111 111),Z2056,Z3357,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z174,(R (R Z1153 u31 31) u55 55),Z2329,Z3858⟩,⟨Z403,Z1447,(R u61 Z2708 61),(R (R Z4067 u32 32) u96 96)⟩,⟨Z619,(R u109 Z1898 109),(R Z3013 u114 114),Z619⟩,⟨Z812,(R u109 Z2103 109),Z3521,Z812⟩⟩,⟨⟨(R u65 Z233 65),Z1192,Z2369,Z3914⟩,⟨(R u65 Z452 65),Z1546,Z2787,Z4113⟩,⟨Z658,(R (R Z1979 u47 47) u55 55),(R (R Z3092 u59 59) u64 64),Z658⟩,⟨Z935,(R u98 Z2161 98),Z3632,Z935⟩⟩,⟨⟨Z319,Z1267,(R (R Z2485 u111 111) u128 128),Z3964⟩,⟨Z528,Z1781,Z2904,Z4157⟩,⟨Z721,Z2021,Z3223,Z721⟩,⟨(R u82 Z999 82),Z2223,Z3719,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1082 18),Z2268,Z3813⟩,⟨Z349,(R (R Z1367 u31 31) u59 59),Z2652,Z4046⟩,⟨Z563,(R u98 Z1840 98),(R u123 Z2953 123),Z563⟩,⟨Z781,Z2060,Z3439,Z781⟩⟩,⟨⟨(R Z190 u66 66),Z1158,(R Z2354 u45 45),Z3866⟩,⟨(R u1 Z414 1),Z1490,Z2736,(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z643 u45 45),(R u34 Z1911 34),(R u127 (R u123 Z3045 123) 127),(R Z643 u45 45)⟩,⟨Z821,(R u34 Z2119 34),Z3542,Z821⟩⟩,⟨⟨Z275,Z1215,Z2381,Z3919⟩,⟨Z486,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2799,Z4122⟩,⟨(R u109 Z664 109),Z1985,(R Z3123 u128 128),(R u109 Z664 109)⟩,⟨Z950,Z2174,Z3641,Z950⟩⟩,⟨⟨Z330,Z1274,Z2525,Z3970⟩,⟨Z539,Z1791,(R (R Z2909 u119 119) u128 128),Z4161⟩,⟨(R (R Z747 u31 31) u47 47),Z2041,(R (R Z3227 u125 125) u128 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2231,Z3745,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1109 82),(R u109 Z2307 109),Z3829⟩,⟨Z377,Z1398,Z2680,Z4053⟩,⟨Z590,(R (R Z1877 u33 33) u45 45),Z2965,Z590⟩,⟨Z790,Z2064,Z3464,Z790⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),(R u109 Z2359 109),Z3897⟩,⟨(R u65 Z434 65),(R Z1498 u125 125),(R (R Z2750 u119 119) u125 125),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u109 Z648 109),(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127),(R u109 Z648 109)⟩,⟨(R Z829 u96 96),(R u34 Z2137 34),Z3561,(R Z829 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1229 u96 96),(R (R Z2458 u47 47) u64 64),Z3929⟩,⟨(R Z509 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z4137⟩,⟨Z704,(R (R Z2009 u111 111) u119 119),(R u63 (R u61 Z3135 61) 63),Z704⟩,⟨Z962,(R (R Z2196 u47 47) u59 59),Z3680,Z962⟩⟩,⟨⟨Z334,(R u18 Z1290 18),Z2604,Z3977⟩,⟨Z544,(R u34 Z1810 34),(R u61 Z2917 61),Z4166⟩,⟨Z751,Z2045,Z3321,Z751⟩,⟨(R Z1048 u17 17),Z2242,Z3761,(R Z1048 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
