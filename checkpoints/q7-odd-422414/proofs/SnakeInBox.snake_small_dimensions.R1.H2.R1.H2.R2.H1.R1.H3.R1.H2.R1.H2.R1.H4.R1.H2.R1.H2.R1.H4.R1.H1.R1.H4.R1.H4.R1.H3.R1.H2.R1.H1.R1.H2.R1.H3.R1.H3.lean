import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2396633 : Store4 := (node (node (node (node (node (lf 90119) (lf 15637881001) (lf 114912858267791) (lf 974959)) (node (lf 87420906365063) (lf 7084346957107568115856) (lf 118761685926038) (lf 100065222246416)) (node (lf 118207768879251) (lf 136902151184565) (lf 1941733) (lf 12214255651)) (node (lf 87421577519247) (lf 1876173) (lf 4722875450107926216784) (lf 12885639232))) (node (node (lf 10134610055) (lf 7315365933) (lf 132505178595529) (lf 3326211)) (node (lf 7600842271574581174406) (lf 12148170901) (lf 16711885015) (lf 95667712540696)) (node (lf 7896026202252887867526) (lf 35738222026805) (lf 127008761233574) (lf 933923)) (node (lf 319523) (lf 127008023044231) (lf 65428660052019) (lf 117661569302606))) (node (node (lf 2885787659) (lf 97318524477583) (lf 63227757748243) (lf 3178821)) (node (lf 3422724115) (lf 828762948696850582) (lf 423388948615217178) (lf 95667980976156)) (node (lf 972878684850651272) (lf 4362592315) (lf 9150634525732254580904) (lf 131953073193006)) (node (lf 1876141) (lf 15638143177) (lf 8121147479) (lf 827482))) (node (node (lf 86321394720907) (lf 62126769446929) (lf 16443449557) (lf 3211625)) (node (lf 86321931657363) (lf 66524279119897) (lf 6375989279) (lf 100066161770526)) (node (lf 3394471143134332141580) (lf 106115557171377) (lf 62129722466349) (lf 12214829110)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 136904835801273) (lf 131956831289446)))) (node (node (node (lf 1138823) (lf 10994466657705893576714) (lf 114363102478478) (lf 909375)) (node (lf 113811198713999) (lf 63225610018867) (lf 1777753) (lf 113259361976336)) (node (lf 100615582834823) (lf 136902151184537) (lf 57731273252903) (lf 12886237248)) (node (lf 87421510402190) (lf 47834058006599) (lf 132507057856721) (lf 131954281152576))) (node (node (lf 13355901063) (lf 11879686285) (lf 16174948557) (lf 3178789)) (node (lf 97316511015053) (lf 16443187381) (lf 136903762043033) (lf 10201096216)) (node (lf 84122774184073) (lf 68723570860085) (lf 66528037642281) (lf 1015843)) (node (lf 1368227) (lf 1646665) (lf 531487984525656114) (lf 131955220676686))) (node (node (lf 9597722763) (lf 96768768688270) (lf 117661972979858) (lf 3342661)) (node (lf 12013707411) (lf 101167352037526) (lf 68725718605901) (lf 10469531676)) (node (lf 50029725442067) (lf 4228341815) (lf 15906660523) (lf 12214288438)) (node (lf 30239724216359) (lf 50033081294923) (lf 7986896951) (lf 933978))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 1761367) (lf 3342701)) (node (lf 117108525703317) (lf 66524279021593) (lf 1802448) (lf 113260301500446)) (node (lf 121506572230797) (lf 12953551024) (lf 132507057627309) (lf 14362001466)) (node (lf 3825541159) (lf 15906513101) (lf 1121530463204868280) (lf 16107061360)))) (node (node (node (lf 1335435) (lf 11745452171) (lf 62127843434573) (lf 8658067569)) (node (lf 96217938911367) (lf 819754100241744018) (lf 48934106505241) (lf 126453501706256)) (node (lf 118208171532435) (lf 9150418326558640242840) (lf 128108608643271) (lf 14362632278)) (node (lf 18144022437905) (lf 118211393167559) (lf 132506990739664) (lf 13825065027))) (node (node (lf 22541666230281) (lf 15906218125) (lf 14027399313) (lf 3326245)) (node (lf 114908697043081) (lf 65424767508531) (lf 16711885001) (lf 15369175064)) (node (lf 119309428007063) (lf 68723839311917) (lf 132506789404873) (lf 105564793733166)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 68727597867093) (lf 14362034262))) (node (node (lf 13624270987) (lf 35737416622125) (lf 7852433491) (lf 3342667)) (node (lf 12013756563) (lf 66524279136309) (lf 14832803997) (lf 15369207836)) (node (lf 87421711769747) (lf 4228309023) (lf 1859787) (lf 117659958689846)) (node (lf 100617059377319) (lf 13893214411) (lf 2039929) (lf 16107044965))) (node (node (lf 25840603766799) (lf 132504104607919) (lf 4353854988144777773078) (lf 3252619)) (node (lf 47830433718291) (lf 136901614297269) (lf 13060754226330580041762) (lf 15369224222)) (node (lf 121508719730829) (lf 680003) (lf 7584210991) (lf 15435874362)) (node (lf 11879653543) (lf 1695823) (lf 576529479565672540) (lf 1015922)))) (node (node (node (lf 9597689991) (lf 4094009387) (lf 14027448525) (lf 8657969217)) (node (lf 6420178585566483398790) (lf 7852171315) (lf 14564384981) (lf 9664692240)) (node (lf 118209782210711) (lf 279256166205636634) (lf 127558852821190) (lf 15435874339)) (node (lf 35736342732825) (lf 118210990497927) (lf 132506722107568) (lf 16107044931))) (node (node (lf 110511187435657) (lf 61026049810471) (lf 1728595) (lf 3309875)) (node (lf 936845489248256140) (lf 4353710854812276670486) (lf 9150562459341049888920) (lf 136349643374616)) (node (lf 828746454143238280) (lf 105565801316524) (lf 136905372803273) (lf 11677679662)) (node (lf 1417385) (lf 13490512009) (lf 136905641074869) (lf 131955757547606))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 14832804051) (lf 3318163)) (node (lf 15944596496403) (lf 66524279136297) (lf 6376087631) (lf 136349911810076)) (node (lf 85772310036618) (lf 4722659250934311747632) (lf 129757540335786) (lf 126456051843126)) (node (lf 127005875364007) (lf 1679437) (lf 4722911483303528562776) (lf 16643981413))) (node (node (lf 43433863667727) (lf 132503030833297) (lf 119311441649815) (lf 85771570872336)) (node (lf 47832447000599) (lf 101717107875993) (lf 893029) (lf 136350046027806)) (node (lf 990895282651873420) (lf 1679561) (lf 13503521126143398363182) (lf 1015866)) (node (lf 12416589993) (lf 4058707078566841466894) (lf 1056887) (lf 12416589993))))) (node (node (node (node (lf 286727) (lf 15637749897) (lf 113813078204559) (lf 974943)) (node (lf 113809185431687) (lf 8855234388183685070992) (lf 972895731106496662) (lf 9664151568)) (node (lf 87421443301511) (lf 136901614280857) (lf 2007269) (lf 12215148598)) (node (lf 10671571094) (lf 1876181) (lf 4722875450107926216752) (lf 12885729344))) (node (node (lf 11208351879) (lf 11879686315) (lf 16174948559) (lf 3350935)) (node (lf 7600842271574514024582) (lf 16443154611) (lf 14564384921) (lf 100065759117336)) (node (lf 1253401) (lf 35738222026797) (lf 1908841) (lf 1335410)) (node (lf 352291) (lf 963883583378350214) (lf 531488535422451794) (lf 13825163342))) (node (node (lf 5033287691) (lf 96218744414351) (lf 102158438002440724053245970) (lf 3195205)) (node (lf 5570453523) (lf 101167352135846) (lf 423388398255423514) (lf 100066027552796)) (node (lf 1269787) (lf 4362592311) (lf 9150666052578913616040) (lf 11677876270)) (node (lf 1876149) (lf 14564270217) (lf 8121147447) (lf 1876058))) (node (node (lf 95117487743115) (lf 106114751783085) (lf 14564368533) (lf 3342697)) (node (lf 117108257235091) (lf 35737953443865) (lf 14832836817) (lf 10603675678)) (node (lf 103914386186389) (lf 106115490054320) (lf 13429734148748914294828) (lf 12885426234)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 136905574121688) (lf 15435972710)))) (node (node (node (lf 1204359) (lf 96218878664843) (lf 114363102445710) (lf 778303)) (node (lf 96217938911371) (lf 63225878470707) (lf 66526426882133) (lf 117657408552976)) (node (lf 118207768879239) (lf 136901614182553) (lf 4353927054535982596166) (lf 548899)) (node (lf 18144022470681) (lf 56630687948871) (lf 132507057856689) (lf 12885835840))) (node (node (lf 13356032135) (lf 15906250925) (lf 14027432081) (lf 3195173)) (node (lf 97316511015049) (lf 12685058197) (lf 16711885013) (lf 113259898847256)) (node (lf 101715094462613) (lf 68723570860077) (lf 108807456308923179341512744) (lf 1335420)) (node (lf 1400995) (lf 5973286983) (lf 2007157) (lf 13825359950))) (node (node (lf 10403029131) (lf 96768768655502) (lf 14228807826) (lf 3162439)) (node (lf 10403111059) (lf 100617260679318) (lf 68725718605853) (lf 113260167282716)) (node (lf 50031738724379) (lf 4228341807) (lf 1941707) (lf 105565330604086)) (node (lf 30239724199943) (lf 50033081278475) (lf 7986798679) (lf 16643981402))) (node (node (lf 112711552868493) (lf 97318524493969) (lf 52232641470487) (lf 3162479)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 1769680) (lf 117658348077086)) (node (lf 121508719730843) (lf 12953518256) (lf 1080994217999302828) (lf 737338)) (node (lf 3825606697) (lf 14027432077) (lf 136904768684216) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 783720904639398026) (lf 62127843434569) (lf 8658067521)) (node (lf 113810124955783) (lf 98968060313746) (lf 66526426882073) (lf 131951059927056)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 128108608643239) (lf 737315)) (node (lf 35736342749209) (lf 127007486189767) (lf 132506990739632) (lf 14362001475))) (node (node (lf 40133852274697) (lf 1433647) (lf 132505178546321) (lf 3162407)) (node (lf 114910844559497) (lf 4353710855362368127014) (lf 14564270233) (lf 126454038577176)) (node (lf 119307280490633) (lf 68723839311901) (lf 132506789404841) (lf 11677491246)) (node (lf 1384611) (lf 14027399367) (lf 68727597867061) (lf 14362124374))) (node (node (lf 11476885643) (lf 62125695688745) (lf 5704933397) (lf 3293523)) (node (lf 14161240211) (lf 35737953558569) (lf 14832738461) (lf 126454307012636)) (node (lf 87421711769739) (lf 4228243487) (lf 1859755) (lf 12214550582)) (node (lf 127005338443943) (lf 113813212455051) (lf 66528440393833) (lf 16108003440))) (node (node (lf 43432789811215) (lf 132503030849681) (lf 4353854988144777674774) (lf 3187075)) (node (lf 30238650343447) (lf 106115288719529) (lf 126459139874978) (lf 126454441230366)) (node (lf 846763051944411276) (lf 811075) (lf 7449927759) (lf 16107044922)) (node (lf 12416524455) (lf 61028197556295) (lf 576529479565672508) (lf 16644014200)))) (node (node (node (lf 10134560903) (lf 3020251149) (lf 132505178595533) (lf 3162371)) (node (lf 7600770206283894702214) (lf 4094107701) (lf 136903762043093) (lf 85772107743256)) (node (lf 118209782145159) (lf 279256166205571098) (lf 127558852821158) (lf 15436374118)) (node (lf 35736342732817) (lf 127008023109831) (lf 1085497268139327664) (lf 933955))) (node (node (lf 900812294115631238) (lf 4058562945784431853582) (lf 50033618231379) (lf 3326259)) (node (lf 936845489248256136) (lf 101717107957927) (lf 51133398278171) (lf 10201563160)) (node (lf 972861642219094152) (lf 105565801316508) (lf 136905372803241) (lf 11677769774)) (node (lf 1482921) (lf 14564335817) (lf 134705476960436) (lf 14362230870))) (node (node (lf 15944059559947) (lf 35737416605713) (lf 16443416787) (lf 3162467)) (node (lf 29139004497941) (lf 66524279136281) (lf 6376087583) (lf 10469998620)) (node (lf 86871821664394) (lf 4722659250934311747616) (lf 1941613) (lf 131953610063926)) (node (lf 127005338427527) (lf 6241755211) (lf 4722911483303528562744) (lf 16644874360))) (node (node (lf 87420906365067) (lf 106114751733905) (lf 118211661586583) (lf 86871082516496)) (node (lf 47832447049751) (lf 136901614297257) (lf 958565) (lf 10604216350)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1974385) (lf 12885450816)) (node (lf 11879653513) (lf 4058707078016750108686) (lf 1056879) (lf 11879653513))))) (node (node (node (node (lf 548871) (lf 1400875) (lf 114363102478534) (lf 974911)) (node (lf 96217938927759) (lf 8855301943827363070096) (lf 118761685827734) (lf 105562780467216)) (node (lf 100615985504407) (lf 106115288604825) (lf 1892455) (lf 475171)) (node (lf 10671571086) (lf 125358554317000) (lf 4722875450107926020144) (lf 15369502784))) (node (node (lf 13355835527) (lf 12684992683) (lf 14027448465) (lf 3178773)) (node (lf 1187857) (lf 12685090997) (lf 136903762043081) (lf 10201022488)) (node (lf 3246879176145877778452) (lf 35738222026781) (lf 66528037642343) (lf 16643981347)) (node (lf 417827) (lf 1035941177416278150) (lf 531488535422451762) (lf 15369617486))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 118211795902611) (lf 3227973)) (node (lf 10134659219) (lf 101167352135830) (lf 1810525) (lf 10469457948)) (node (lf 32437673631771) (lf 4362592303) (lf 1941731) (lf 136351119769646)) (node (lf 1026919682631073954) (lf 15638012041) (lf 7986896999) (lf 15435874394))) (node (node (lf 112709673787531) (lf 97318524526737) (lf 16443482325) (lf 3244397)) (node (lf 99516339626131) (lf 66524816023593) (lf 14765719760) (lf 105563719991326)) (node (lf 121506572230805) (lf 106115490054320) (lf 16175177933) (lf 548922)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 136905574121656) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 11745468587) (lf 113813011087502) (lf 576525630872207422)) (node (lf 113810124955787) (lf 92487031301390908245950482) (lf 48934106603545) (lf 9664413712)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 4353927054535982596134) (lf 13825761358)) (node (lf 18144022470673) (lf 47834057990151) (lf 132507057660081) (lf 136352327729216))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 132505178579089) (lf 3227941)) (node (lf 114908697059465) (lf 16443220149) (lf 14564368537) (lf 117657945423896)) (node (lf 119307280507029) (lf 68723570860061) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 1466531) (lf 7047028807) (lf 68727597867123) (lf 136353267253326))) (node (node (lf 10403045515) (lf 96218677297294) (lf 14363025554) (lf 3211591)) (node (lf 12013723795) (lf 1515577) (lf 68725718556701) (lf 117658213859356)) (node (lf 50031738740763) (lf 4228341791) (lf 1941675) (lf 12214362166)) (node (lf 56628540203047) (lf 12175202411205714526218) (lf 7986798647) (lf 1015898))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 4353854988144777773126) (lf 3244399)) (node (lf 954862087519248530) (lf 106115288719541) (lf 14765719760) (lf 10603937822)) (node (lf 121506572181645) (lf 581699) (lf 7584211047) (lf 827450)) (node (lf 7046832169) (lf 15906611405) (lf 1121530463204868280) (lf 16107143280)))) (node (node (node (lf 89070240874630) (lf 1417261) (lf 62127843434513) (lf 8658034801)) (node (lf 113811198697607) (lf 1482805) (lf 66526426865689) (lf 9664610320)) (node (lf 100615985488007) (lf 33539064487963) (lf 128108608413863) (lf 1335386)) (node (lf 35736342749201) (lf 113812943986823) (lf 1085497268139327664) (lf 737347))) (node (node (lf 84122371432583) (lf 61026184060971) (lf 16174948497) (lf 3244331)) (node (lf 792713258540826760) (lf 4353710855362368126998) (lf 16711884953) (lf 131951596797976)) (node (lf 119309428007061) (lf 106115557138589) (lf 136904835915977) (lf 113261375242286)) (node (lf 1417379) (lf 14564270279) (lf 112434528969722038816768052) (lf 15369683030))) (node (node (lf 13624369291) (lf 35737416622097) (lf 6241853525) (lf 3342675)) (node (lf 14161436819) (lf 35737953558553) (lf 121510263619740) (lf 131951865233436)) (node (lf 86871888846994) (lf 1581121) (lf 15235375275) (lf 12214640694)) (node (lf 127005875314855) (lf 13893197963) (lf 66528306077753) (lf 933989))) (node (node (lf 43433863553039) (lf 106114751766673) (lf 4353854987594686316566) (lf 3219847)) (node (lf 47830836387863) (lf 106115288719513) (lf 827491) (lf 131951999451166)) (node (lf 990878240020267148) (lf 598083) (lf 7449927727) (lf 933946)) (node (lf 11342766217) (lf 4058707078566841499718) (lf 576529479565541436) (lf 11342766217)))) (node (node (node (lf 11208302727) (lf 7315234859) (lf 114912858316945) (lf 3187075)) (node (lf 7600842263877932630150) (lf 12416622771) (lf 119311441764505) (lf 86871619387416)) (node (lf 6715326495144419672198) (lf 279255615845777434) (lf 1044962122311188646) (lf 16107044899)) (node (lf 35736342700049) (lf 118211393151111) (lf 65428794531891) (lf 16643981379))) (node (node (lf 900812294652502150) (lf 4058562945784431820814) (lf 63228026216531) (lf 3211577)) (node (lf 936845489248239752) (lf 101717107957911) (lf 423388948615282762) (lf 86871887822876)) (node (lf 972878684850667668) (lf 105565801250972) (lf 9150666052579048063144) (lf 15369355310)) (node (lf 1876137) (lf 15638077641) (lf 8121147507) (lf 136353804124246))) (node (node (lf 24740957921293) (lf 62125695672337) (lf 14295916693) (lf 3309923)) (node (lf 46731190542357) (lf 35737953542169) (lf 6376054863) (lf 10940039198)) (node (lf 1286173) (lf 4722659250934311682080) (lf 68727060930637) (lf 12214747190)) (node (lf 127005875298439) (lf 7315497035) (lf 4722911483303528431672) (lf 1015909))) (node (node (lf 96216999387275) (lf 132504104607913) (lf 118761685926086) (lf 10939924496)) (node (lf 87421443301523) (lf 136901614297241) (lf 1876195) (lf 11677319203)) (node (lf 990895282651824268) (lf 1876169) (lf 62129856946281) (lf 113262583201856)) (node (lf 15637815465) (lf 114912858300615) (lf 1056863) (lf 15637815465))))) (node (node (node (node (lf 9518817198302440800262) (lf 32438747488267) (lf 936862535504150670) (lf 909407)) (node (lf 113810124972175) (lf 1466419) (lf 118211594469526) (lf 9664225296)) (node (lf 118208171548823) (lf 136902151184553) (lf 61029942616163) (lf 1335354)) (node (lf 10671538318) (lf 1630279) (lf 4722875450107657584688) (lf 126456722931776))) (node (node (lf 11208417415) (lf 12685025453) (lf 132505178595473) (lf 3326241)) (node (lf 2951695242168969052168) (lf 12416622741) (lf 119311441666201) (lf 105563317338136)) (node (lf 3246879176145877778440) (lf 68723839311931) (lf 66528037642313) (lf 16644333688)) (node (lf 811043) (lf 1035945575462789254) (lf 531488535422320690) (lf 126457662455886))) (node (node (lf 5033517067) (lf 96768768688294) (lf 14363033811) (lf 3293509)) (node (lf 10403094675) (lf 828762948696850582) (lf 68725718605909) (lf 105563585773596)) (node (lf 50029859676187) (lf 4362592287) (lf 15906660555) (lf 11677958190)) (node (lf 1368103) (lf 1663051) (lf 7986896983) (lf 16107044954))) (node (node (lf 112710479093899) (lf 132503030849709) (lf 14832803989) (lf 3309933)) (node (lf 99516339658901) (lf 66524816023577) (lf 1802456) (lf 10603749406)) (node (lf 103914386186381) (lf 12953551032) (lf 16175177901) (lf 13825065018)) (node (lf 1384489) (lf 14832771277) (lf 136905573990584) (lf 15436054630)))) (node (node (node (lf 1204363) (lf 11611234443) (lf 1712209) (lf 8658067577)) (node (lf 113811198697611) (lf 100617462112403) (lf 66526426882121) (lf 15369109520)) (node (lf 100615985488019) (lf 9150449853405433594024) (lf 4353927054535982366758) (lf 14362001443)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 132506789224625) (lf 12885917760))) (node (node (lf 13745036271623) (lf 15906349229) (lf 16174948553) (lf 3309861)) (node (lf 114910844559503) (lf 1499191) (lf 136903762026649) (lf 10201284632)) (node (lf 119307280507017) (lf 68723839311925) (lf 136905372803303) (lf 11677417518)) (node (lf 1859747) (lf 4899528713) (lf 68727329415253) (lf 13825441870))) (node (node (lf 11476787339) (lf 1450033) (lf 1744981) (lf 3162443)) (node (lf 14161207443) (lf 35737953558581) (lf 12839492372788570325020) (lf 10469720092)) (node (lf 50031738707987) (lf 4228309039) (lf 15906463915) (lf 113261912113206)) (node (lf 88859811120682653817520134) (lf 12175256454401242972170) (lf 7986667575) (lf 15436914790))) (node (node (lf 1171471) (lf 106114751783057) (lf 3468384250458863616022) (lf 3342709)) (node (lf 1237015) (lf 101717107974297) (lf 1859683) (lf 10604027934)) (node (lf 121508719730837) (lf 614467) (lf 7584211023) (lf 1876026)) (node (lf 7046897705) (lf 14832738445) (lf 68727329366077) (lf 16643981426)))) (node (node (node (lf 4764803079) (lf 3288703019) (lf 62127843418129) (lf 8658034753)) (node (lf 113811198828687) (lf 3557187605) (lf 66526426767385) (lf 136349106503696)) (node (lf 118208171532423) (lf 279256166205636650) (lf 127008828350631) (lf 1876131)) (node (lf 18143888220177) (lf 127008023060679) (lf 132506990543024) (lf 15435874371))) (node (node (lf 92919001391241) (lf 61026184060967) (lf 8855378520966094717072) (lf 3326251)) (node (lf 936828446616682632) (lf 4353710855362368028694) (lf 136903761928345) (lf 10201481240)) (node (lf 119309428007049) (lf 106115557073053) (lf 136904835915945) (lf 117659421818926)) (node (lf 1482915) (lf 15638012103) (lf 112434676557187076642734132) (lf 126458199326806))) (node (node (lf 13624500363) (lf 62126769446959) (lf 14564368595) (lf 3244381)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 6376087639) (lf 10469916700)) (node (lf 86871888846986) (lf 35738222010417) (lf 1663147) (lf 15369420854)) (node (lf 100617059360903) (lf 113263389532298) (lf 66528305946681) (lf 1876082))) (node (node (lf 43432789794823) (lf 132504104607917) (lf 119311441748119) (lf 83572547584016)) (node (lf 30238247673863) (lf 136902151184567) (lf 860261) (lf 10604134430)) (node (lf 990895282651873428) (lf 11953940565911115726914) (lf 7449731119) (lf 16643981370)) (node (lf 15637749927) (lf 4058707078566841499662) (lf 576529479028670524) (lf 15637749927)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 14027448521) (lf 3293443)) (node (lf 7600842271574581174410) (lf 12685058227) (lf 14564384969) (lf 10939990040)) (node (lf 7895918115861830975622) (lf 1548349) (lf 127558852591782) (lf 16107462768)) (node (lf 10625612834976808763408) (lf 127007486173319) (lf 64329148424243) (lf 1015875))) (node (node (lf 1138699) (lf 97318524510351) (lf 50033618214931) (lf 3350935)) (node (lf 1204243) (lf 101717107859607) (lf 423388948615282714) (lf 10940022812)) (node (lf 972878684850667656) (lf 103915929829532) (lf 8855486620552901755048) (lf 126455514972206)) (node (lf 1482925) (lf 14027399305) (lf 8121147495) (lf 14362312790))) (node (node (lf 42333143965709) (lf 35737416572945) (lf 14832836821) (lf 3342691)) (node (lf 10182981059645553156114) (lf 66524816023605) (lf 6376054815) (lf 95668115193886)) (node (lf 3394471143134332141588) (lf 4722659250934043246624) (lf 68727060930605) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 4722911483302723125304) (lf 1876092))) (node (node (lf 113809185431691) (lf 132504104607889) (lf 972895731106496662) (lf 95667175669776)) (node (lf 100615582834835) (lf 106115288703129) (lf 1908965) (lf 11678277678)) (node (lf 1302559) (lf 1745101) (lf 62129856946225) (lf 117660629778496)) (node (lf 12416524425) (lf 114912858300559) (lf 1056831) (lf 12416524425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd612c82610e61 0x1fd433f82570d09 0x15b42b787a68fef 0x1cfc04486908ff3) (w 0x142a3fdc56d0ae2 0x1432285c36d06e6 0xe12286c1a1034e 0xecc20447fd8776)) (q (w 0xe1c23e47ff881a 0x200e3fb85869003 0x20163f085710e7d 0x20142b685750e81) (w 0x201e0278098900b 0x2026044841d0811 0xb54405c26106bd 0x129e2538384901b))) (q (q (w 0x16fc407c56d0c19 0x204e16682c49023 0x102a40ac1f70a85 0xf843fe48178042) (w 0xe1240dc40b1033 0x103c2c3481d87a6 0x208612b835e903f 0x1772411c3250da9)) (q (w 0x148c2ec4825859a 0xd041a18748904f 0x16fc2e087b69053 0x1f942e587bc9057) (w 0x170439b482b9056 0x173c3af482d8e8a 0x170c3a8482f8b82 0x1032417c82f0f7a)))) (q (q (q (w 0x1494401481b9036 0xd141a0872e9007 0x1a2c1cd86909063 0x20d6212840a9067) (w 0x150241bc1190311 0xd6241cc3b70a2a 0xfa42c9483b864e 0x7401e483d8b32)) (q (w 0xecc1dd8484907f 0x210e292850e9083 0xa42422c5250bbd 0xc9c1ad4291853a) (w 0x21262978592908f 0x2062425c4230b21 0x19c4322484d88ae 0x146a322c3770cae))) (q (q (w 0x12a42f5465783b2 0x21461a3835c909f 0x502429c2ff0389 0x12cc2754855896a) (w 0x216621184ea90af 0x1d4242dc107030d 0x21760c18105020e 0x61408380970f41)) (q (w 0x25c0c2485f8306 0x218e388801490c3 0x219639680970e9d 0x1cb4381808b0029) (w 0x21a61a0835c90cf 0x1f6c18484b50bd9 0xdaa2f6c4ff0a06 0x10bc275486b84fa))))) (q (q (q (q (w 0x21be26b86ec90db 0x52438c3490dc5 0x135c3df47158e2a 0x1cac00a48738f9a) (w 0x21de384801490eb 0x54c43cc7070029 0x89c19f487b82a2 0x21fe1b3836b10fb)) (q (w 0x18c41bb86230c91 0x220e1cd84049103 0x214a442c22b06d1 0x12742534853860a) (w 0x221e0ec8246894f 0x222639c80970f45 0x222e26c84dd0f61 0x223638a808d0f45))) (q (q (w 0x5560ab800f02a9 0x1df40abc4190709 0x135c3a9488f8f0a 0x135c3e148918ea2) (w 0x1c5c00a48938f6a 0xae244ac3850e2f 0xd3437248978516 0x1c0c00a48998682)) (q (w 0xbd408281388e07 0x227610582489137 0x1ef244fc26306d1 0x22863bf875105ae) (w 0x179a451c1d90595 0x19d431548a58952 0x61231ec1b10c7a 0x98c0e248a7811a)))) (q (q (q (w 0x1f7c39587471153 0x22b604b82489157 0x214c1a782630e5d 0x1c1e383876f0e92) (w 0x214e45582690e8d 0x1c463da87110389 0x712455c64106ed 0x1fb2395c7df0e56)) (q (w 0x1be2457c8530ae2 0x20ba458c6eb0b82 0x1ba2459c4a3096a 0x18c245ac6f50ade) (w 0x612311c1b10c46 0x3f40c146318116 0x22a613488a8916f 0x1cd245cc08d10ed))) (q (q (w 0xb2a45dc08d0116 0x62245ec1a9035a 0x22e43be48bf8116 0x230604b81889173) (w 0x230e3c685bd0f15 0x23163bf85c70f15 0x1bea463c27106c9 0x183c3c648c98c1e)) (q (w 0x14bc3f648cb8c26 0x10f425f48cd8fce 0x21561848854919f 0x23463d784230fd9) (w 0x234e3a382710fd9 0x23563dc852f0f6d 0x235e0e985330a3d 0x236639f852f0e81)))))) (q (q (q (q (q (w 0x17ac15681fd0389 0x13a246dc2270bce 0x106446ec40907c6 0x9dc1b448df812e) (w 0x1aec30886b491c3 0x6a40d682c291c7 0x12d42f688db11cb 0xbd41b3836b0ba2)) (q (w 0x119c0b780ec8bdb 0x14404c48db8556 0xe1204cc40b080a 0x239e274840507c6) (w 0x239a474c29f0585 0x31446d48eb8832 0x50409f84e711db 0x1b7c1a6872e91df))) (q (q (w 0xd4c1a586e291e3 0x22a2478c8f111e7 0x239647281d911d2 0x58e063816301d9) (w 0x23bc0c184630556 0xbd41b381051136 0x21be43786ea9137 0x21bc26f84db0f61)) (q (w 0x23be0ec851e90df 0x1ba247ac1d90499 0x1f1247bc6f30ae6 0x1b6a47cc7e3087a) (w 0x1b4a47dc327064a 0x1dd247ec771064a 0x1e2a47fc6d7064a 0x1d1a480c781087a)))) (q (q (q (w 0x1df2481c6c10666 0x241e39889058aee 0x242637c84db0f95 0x242e37988430de9) (w 0x242a486c34706bd 0x242e37986f50ada 0x52175c63d05d5 0x22f400a463d8dfe)) (q (w 0x119c0b280ec8dff 0x15cc3db48bd818e 0x1c3400a490f8f42 0xa8615080ec8e1b) (w 0x242e37c85bf1215 0x1202488c3530479 0x245624e8913888a 0x150248bc1a903c1))) (q (q (w 0x24662cb8593077a 0x1eea48dc2a30525 0x1b4a48ec5cb0b8a 0x247e3b886f3028a) (w 0x248627f85030bc9 0x248e1dd83c10b31 0x15ae28083e90ad5 0xada492c5ad0bb9)) (q (w 0xe7c205492781f2 0x24ae199835a9253 0x24b60dc81bf0621 0xc62497c4930bb9) (w 0x41c0c149318516 0x24d60fc82809267 0x169249bc3330be9 0xa9419f49398516))))) (q (q (q (q (w 0x45c08880149277 0x24fe339861a927b 0x25060d880070c52 0xad24a1c5ad0df1) (w 0x11ae30585a708d6 0x1bea4a2c3c30075 0xcb42fa49439286 0x187430d8006928f)) (q (w 0x18761d983a68c37 0x102a4a4c5ad0be9 0x16b42d3494b8052 0x253e16a82b6929b) (w 0x1876206861d0811 0x254630585fd108d 0xd7a4a9c1c7056d 0xb5c35c4955849e))) (q (q (w 0xb6c2ee495785aa 0x256e210838492b3 0x13ce0d784fd09e5 0x11aa4aec093030d) (w 0x9642c3446b8b5a 0x258614582b292bf 0x16a24b1c2d70dc9 0x13c0c249658516)) (q (w 0x73411e496780a6 0x25ae07982b492d3 0xa2c15a496d85b6 0x25c613886f492df) (w 0x25ce11282270491 0x2d24bac1f10491 0x1084205497784f6 0x25ee18f831a92f3)))) (q (q (q (w 0x193a4bec5310b21 0x16b43d7464f8ce6 0x260621184e492ff 0x260e04980970c79) (w 0x177a4c2c24f0495 0xf0c05e49878a46 0x1d0412a86929313 0x263624985de9317)) (q (w 0x263e11982571315 0x21124c5c7f71315 0x178a4c8c6030bfa 0x161c3c689938a46) (w 0x1fdc2c248039006 0x265e2c88788932b 0x1e324ccc7f70479 0x26643c4499b85b6))) (q (q (w 0x267607782b89333 0x267e3bf84d70f01 0x127c4d0c3d10709 0xffc27289a38932) (w 0xe4424c8384934b 0x1e024d3c4870902 0x6244d4c6e509b6 0x26b608c89a89357)) (q (w 0x12041c884991341 0x15400a80d3090e 0x1e144d289ab135f 0x26964cf89ad0e12) (w 0x12044d5c3b50749 0x13643c049b1890e 0x26944dac77d1367 0x127c1c88484934b))))))) (q (q (q (q (q (q (w 0x13941fe8484936f 0x269c1c2845708b2 0xf8c4d249b9936e 0x26d44d687851372) (w 0x8c20549a5933e 0x121424384571032 0x2694013899f0056 0x20664d9877d0f0a)) (q (w 0x26d40158023081a 0x7dc41e8998934b 0x21c398891703e2 0x181c0c4806f012e) (w 0x269c4d281c70c16 0x1df4243839b0f0a 0x20f64cf81191366 0x266648b81f30589))) (q (q (w 0x1df445c809701a2 0x106441e84090232 0x1e1424389a70736 0x26cc3be89a51032) (w 0x61a41ec99f0232 0x269441e80d31172 0x26b64cf81191366 0x7824ddc39b0819)) (q (w 0x223c16281f31106 0x22e404b844501aa 0x26dc41e89ad0312 0x20644cf87090232) (w 0x7864d9877d134a 0x20663be841f111d 0x1b1a0f0c1e11351 0x14942ed483d865a)))) (q (q (q (w 0x269624c84e6911f 0x25d24d6c481133d 0x7940f189bd80a6 0x22e423e839b030a) (w 0x1c244d68111127a 0x1b944cf849903c2 0xfc440c878109b6 0x9c015847e935b)) (q (w 0x267c40c8499135a 0xac24349ad87e2 0x117c1c249bf804e 0xf9c42084811383) (w 0x271604b84089387 0x78438481e51352 0x271e4cf89ad1106 0x271c011802b080d))) (q (q (w 0x7924d6c9b5135a 0x102444189c50126 0x136c3be88190dca 0x267c384878109b2) (w 0x24c45c49c783c2 0x26f40c448b98efa 0x11ec43b81e503c6 0x22e4206802b0736)) (q (w 0x136426d877d0dca 0x1c244e384450f02 0x26b64d681e1133e 0x15c49e89af0311) (w 0x267c38487850492 0x78c0f889a9135a 0x267c384839b03ca 0x1d8a0f0c02b03c2))))) (q (q (q (q (w 0x7844da41e5912e 0x78420189b483c3 0x11144d041e1935a 0x1df4372893d090e) (w 0x1e143c084d909b6 0x26b4028801503c2 0x26da201c99f0e12 0x136c1eb86e5127a)) (q (w 0xde44d6899f0e12 0x26b402884030f02 0x111424c847e8807 0x1df42058819112f) (w 0x267c49e878109b2 0x1c2400a840303c2 0x1df44d683d51352 0x213424244039366))) (q (q (w 0x267c3c289bf109b 0x100c01381e1135a 0x100c01181e10816 0x148c4cb41e1936a) (w 0x1502201c5df1322 0x265e2c8859703fa 0x268624c849f0709 0xb3416d82c90e95)) (q (w 0x26be1ce8486935b 0x168a4dec4b10709 0xf444dc49bf8b5a 0x1e143c084d70efe) (w 0x27260dc8312938f 0x17c24dac9c71369 0x268424249c78ab6 0x111440c84049397)))) (q (q (q (w 0x135c3bf840d1172 0x1b9426c877d136a 0x1dfc243878109b6 0xe124e6c78109ae) (w 0xaa42dd49cf88b2 0x100a4e8c5e30bd6 0x1e344d686030bfa 0x128c25083ed0d4e)) (q (w 0x1e1427584891342 0x26d4441878703c2 0x1dfc27484d90efa 0x60a201c78109ae) (w 0x26d616589ad81a2 0x1fdc30385fd1005 0x9343c38789081e 0x1004384801500a6))) (q (q (w 0x108c21281e1139a 0x111422d81890806 0xe6c1ce8499134e 0x273420088190f0a) (w 0x267c201877d0832 0x169a201c9a91366 0xb3415a48038516 0x179c100853e9033)) (q (w 0xf5420649a98bc6 0x44445c8709127a 0x1df420184db0dca 0x161a4d9c78109b2) (w 0x17aa4e6c6070bfa 0x93c2c349d383fa 0x275e108824c93ab 0x1cc40e681e50f15)))))) (q (q (q (q (q (w 0x26cc1cd878713ae 0x24f408888b90e96 0x136c3be86e50232 0x182c301878109b2) (w 0x100c07781e10e12 0x107c0ab41e1933e 0x1094043840682af 0x15ac117888483cb)) (q (w 0x101e04b840c8807 0x218a384c4230809 0xb2a442c71509ae 0x60c06888b99332) (w 0x1a7c00a493d821e 0x1e9426c87c28d3f 0xdac15283689333 0x9ec01e80b6933f))) (q (q (w 0x19024d9c07b0172 0x19061bb8007127e 0x37406c8033005e 0x3760cb8125024e) (w 0x24fe3d684d90f95 0x12044ecc45909cd 0x6ce0d9801493b7 0x277638a84d90e19)) (q (w 0x7e418849df81a6 0xe124f0c36906ce 0x1ec0c249e3885e 0x1d4c26c874e93cb) (w 0x1aac26c86ae93cf 0x13ac1f384e693d3 0xde41bf84b913d7 0x1e8c26b87a093db)))) (q (q (q (w 0x14942c349ef9116 0x27ce12c823c93e3 0x6144fac0cb030d 0x220644081b093ef) (w 0x27e61b5822706cd 0x139a4fdc5ab0be9 0xa0a4fec4e90776 0x1cda4ffc9f903fa)) (q (w 0xae2500c73509ba 0x135c3b54a03839a 0x52c3664a058ed2 0x17f41af4a078f62) (w 0x135c3e24a098c16 0x135c39c4a0b8f6e 0x135c3574a0d8e6e 0x132c2fb4a0f8d5a))) (q (q (w 0x1ee426b87c69423 0x285619288689427 0x285e2f182010bcd 0x22a228bc51709e5) (w 0xa3c1624a1985da 0x22a64548a191437 0x28661a683270631 0x183250ec42b09d1)) (q (w 0xba40934a1f8b7a 0xf2c3204a218062 0xecc28f43cb8792 0x51418d4a23877a) (w 0x289e2508480944b 0xd6a495c6131255 0x10d43404a298c2e 0x18643064a2b833a))))) (q (q (q (q (w 0x28be13e8592945b 0x7e00f83b90079 0x53426043b983fe 0x12cc25683849463) (w 0x93c29185989467 0x28d6173835f0bbe 0x278a4dec4ab1379 0x63434d49e38852)) (q (w 0x6401e4a378cee 0x121a51cc0bd0172 0x25d41264a3b8736 0x102c011809892eb) (w 0x1540268408947b 0x29062bb860c947f 0x102a521c1ff0075 0x3bc2394a45810e))) (q (q (w 0x292607d8472948f 0x292e0ea85330a35 0x11ca526c1f1122d 0x15cc3064a4f8716) (w 0x19241bb4a518e7e 0x25ae1a8896a8c93 0x4f2529c5890bc5 0xc62071c0e3095a)) (q (w 0x120252ac32d0296 0x286252bc47d0052 0x942024a19829a 0xbf42f34a598812) (w 0x2976249895894b7 0xdaa52fc0290819 0x108c52c4a61859a 0x240e4818a2894c7)))) (q (q (q (w 0x299652b83a508f9 0x29662028a59074d 0x1392533c4a11351 0x9c48b4a698942) (w 0x11ca535c2c3058a 0x53425f4a6d81ea 0x29c61c5846c94df 0x29ce1f683e909c9)) (q (w 0xb1253ac1f90591 0x7cc2f54a77819e 0x146a53cc5370a36 0xac1d14a7b83aa) (w 0x148253ec5190a36 0x20542904a7f873e 0x53418d48158a32 0x2a0e29785e29503))) (q (q (w 0x55c542c3d114b1 0x20143064a87870a 0x2a2e0fb853e9513 0x4241624a8d8bd6) (w 0x191c1bb4a8f85fa 0x2a4624485d88c8f 0x14942df86150bb1 0x2a562508a649527)) (q (w 0x1cba54bc07307f1 0x12645324a998692 0xd92500ca011537 0x93c40f4a9d863e) (w 0x13a422f84ea903f 0x2a861cd847c953f 0x61a551c52f0b21 0x2a9e0c18aa5809a)))))))) (q (q (q (q (q (q (q (w 0xd7a554c38707f1 0xbdc2f34aab85aa 0x7d60fa883e955b 0xa4a150c0c90541) (w 0x6a40ef4293835a 0x16ee28185ba83bf 0x78a109c1ab0425 0x13fc41c41e38352)) (q (w 0x1fee3fd87f89073 0x14fa29ec4ff0a79 0x13fc2a1453f89fe 0x150627f85408a87) (w 0x246a148c1ad0521 0xd544c5483f835a 0x260e04689829237 0x14aa104c1a30411))) (q (q (w 0xdbc1e7452b89ee 0xf361b783cc879f 0x16da296c4f70a59 0x13ec2da45b789f6) (w 0xa360d2828c8b6b 0x110a2b1c4f90ac5 0x6840e7444386e2 0x73e1b6838e8343)) (q (w 0x1d221c7c1a709e1 0x40448a44f185ea 0x262e04589d6922b 0x1c1a41dc3411075) (w 0xd84472470785ea 0x11ae2e0846a91cb 0x22a2557c5c90b49 0x134427348a98026)))) (q (q (q (w 0x2ace1a482b89563 0xad255ac35112d9 0xdbc1e54ab786a2 0x28961a68a248797) (w 0x2a5a524c5cf1491 0x242c3794a9789c2 0x23ae1bc88ea9217 0x1a55cc5cf0c19)) (q (w 0x1884003461f8c3e 0x188631481b0800f 0x6c2314c62b0361 0x18bc0d8462b8c5a) (w 0xdde32183768363 0x15e2316c66d0af1 0x19cc32d45798cd6 0x190e339864a8c5f))) (q (q (w 0x15e2319c6730c65 0x19d431445798ce6 0xdde33a83768c53 0x194a315c6710c55) (w 0x196430f464b8cb2 0x191e32c86468c3f 0x18da313c63f0c4d 0x18fc31d46378c7e)) (q (w 0x1e31f80068c77 0x520d4c1a90029 0x6bc00a41b7836e 0x6ae0d58014835f) (w 0x520d6c1ad0029 0x1b7400a41b5836a 0x194e38d80148c7f 0x5232cc7230029))))) (q (q (q (q (w 0x1afc00a465b8e3e 0x19b639380148cd7 0x71200ac67d0029 0x440e2400d801a) (w 0x4e00981c48023 0x71627a8373071d 0x20ea1c7c1f71071 0x136c51846718c26)) (q (w 0x19d626f8a488ce7 0x233a33ec38111d5 0x122c32346bf89ae 0xbdc396448b891e) (w 0x1cb2247c3490e62 0xa4236ec3490232 0xd5c2ed4291857a 0x6b215ec5830be6))) (q (q (w 0x165a38dc011001a 0x192c31c471f87da 0x22e231cc28d0886 0x21a2325c00b019e) (w 0x3ec55b4723864e 0x20e655087348e4f 0x20ee20784251329 0x5d2467c32d1421)) (q (w 0x26560a981850092 0x17da508c33706d1 0xda4324831f0992 0x149c127825d0c46) (w 0x16042c2867f0a52 0x13a420784251076 0x97637e87330e76 0x5e406282ab01d5)))) (q (q (q (w 0x287241dc18302ea 0xccc1ae4a3189a6 0x25564aa85969493 0x18f2003c0070ca9) (w 0x19560088013001a 0x56255dc2e70bb9 0xa1c4094abd8016 0x2a761668a9c9027)) (q (w 0x265a55fc1f10585 0x251c39749c7938e 0x283426c88389583 0xb341b348398e72) (w 0x167e2cf84be9587 0x1cf418083070ca9 0x2b1e1278a60958b 0x2b0236ec6dd11e1))) (q (q (w 0x16b426886c1098a 0xe143a387430e8a 0x16b45604ac98e7a 0x1b7636e872e9583) (w 0x123e3978831091d 0x2952565c14b097d 0x52c19685f50b3e 0x1d0c397848f0b3f)) (q (w 0x165a566c5e70d82 0x13145664acf8ace 0x2b2439c84d10e8e 0x1cf41c2845f08ca) (w 0x2b461ea8408959b 0x108c08889830c7a 0x120452b86df1352 0x283426d88391402)))))) (q (q (q (q (q (w 0x119439c8ac9159a 0x1cf41c2845f08b2 0x28062ad85809073 0x2b2624980f508e1) (w 0x24de2d684cb126d 0x2b3608a810f0c79 0x2492569c0230351 0x15bc3064ad58b7a)) (q (w 0x2b66173884495af 0x199e2b186470ccd 0x2b6e31486610a55 0x61a538c43d14e1) (w 0x16b45494add8102 0x2b8656b874095bf 0xb341af4ae38b7a 0x2b9e08a818695cb))) (q (q (w 0x139a560c4cb1581 0x132c4a34ae99072 0x2bae0778186928f 0x60c576c1430985) (w 0x3d407886df0796 0x11c41c6838901de 0x16f437e873b08da 0x113c39a8737087a)) (q (w 0x12b435084890e8a 0x1cf41c28ae90932 0x157444040f18e86 0x149c12e8aef8abe) (w 0x17742ec82e105d2 0x1d0437e87330e76 0x113c2d684e90846 0x1a8424487450b7a)))) (q (q (q (w 0x1cf41c28ae9095a 0x182441c80f10e86 0x17544ea836a84bb 0x89c14142e1859a) (w 0x177a174c36b06ce 0x1d1a170c5d905c2 0x287c3a2425d84ba 0xc7c1b345d58e86)) (q (w 0x17742be82cd0be6 0x17543a385ad0bb2 0x1d043a187450b7a 0x17560ce835e8afb) (w 0x15f439887f505ce 0x108c33f874104ba 0x12243a280f1084a 0xe1457484ad0d42))) (q (q (w 0x1ce441c84e90e7a 0xb9c1938a2881e3 0xe144d28a0c84bb 0x3c607888390e7a) (w 0x18322bec5a114a9 0x167c39745a18b8e 0x159c2c9467f8996 0x167e265859e8dfb)) (q (w 0x1cf41c284ab15d1 0x12ac273473b81e2 0x20e617b85ea8feb 0x27560a384cb097d) (w 0x192a574c9eb0e75 0xbd41b3464b81aa 0x2bce0bf88f095e3 0x2bd60c1812d02e9))))) (q (q (q (q (w 0x2bde0bc80c701d5 0x1b04560cac10e85 0x1d1439c873b09a6 0x2b06560874495f3) (w 0xdac11381fb0505 0x2bee44d82f506ce 0x20c41a487310e5a 0x2bce57986df0e5e)) (q (w 0x61c57ec025090d 0x54c22586dd0c7a 0x27b4478883b02a2 0x10a456086c115e6) (w 0x2be4274842b07d6 0x1d1c39c873b06fe 0x209e41385908c7b 0xf9c50f856f0e82))) (q (q (w 0x16b424485bd07da 0x13a42148ae29583 0x1d0c39d87351582 0x16f42b288269583) (w 0x2b043a24ae38b5a 0x18f6574863d0e8e 0x1952320c38d0c81 0x41c24046558e7a)) (q (w 0x2bce2d685f09583 0x11f457cc0cf0895 0x19942b14aff890a 0xe5c29885188ccb) (w 0x2c0e13f83689603 0x164a582c1c50b49 0x1662583c597077a 0x4342424b0984fe)))) (q (q (q (w 0x198e31186629617 0x2c3629083b70a35 0x1212587c2cd06b5 0x3441624b118742) (w 0x2c564f184e89627 0x169c25f83150be9 0x10f431e89fd098a 0xfc43a185ad0e72)) (q (w 0x20b439b87470e8a 0x23b40a043158e5e 0x2c52476c367027e 0xecc57f49a5934a) (w 0x127c4364b1786f6 0xe5c57f463d8c7a 0xfc431e4b1986f6 0x1d0c2de8ae1062a))) (q (q (w 0xe341e543158e8a 0x2c6e16685de8c7b 0xdaa58ec37b13a1 0x18d41044b1f84fe) (w 0x45c58846358c56 0x2c8e08b84849643 0xfe21b2c2f706c9 0xac0ef4b2580de)) (q (w 0xa4a593c51b0a32 0x2ca616582c9053a 0x2aa2595c11503ba 0x2cb60c4848500de) (w 0xe12597c5390709 0x2c42598c4a50936 0x12bc1c24b338236 0xc241b544af896e))))))) (q (q (q (q (q (q (w 0x2cd623289d0896f 0x1ff259bc52f1506 0x27423fec45f07ce 0x164259cc37b0a72) (w 0xc242f54b3b8aca 0xb1e14382c6967b 0x2cfe1bd83bd13a1 0x17aa5a0c2ad0b75)) (q (w 0x2d1629b8b4385f6 0x29425a3c2230501 0x1cec1bf89d10a5e 0x171c18a873d1672) (w 0xdfc39d4a518e86 0x29445704b4986f6 0x2362528c7430b8e 0x2ba246cc5730ade))) (q (q (w 0x1cf44e88aff076e 0xc5452887371692 0x14fc0dd85ba94a3 0x29c62e28a7095d3) (w 0x1cdc2e388d90c19 0x1d0c52883150942 0x2cee4f18b3a9697 0x1cf44de8b4915c2)) (q (w 0xc5425087370b8e 0xc565a5874314a2 0x612528ca79164d 0x15941c24a79810e) (w 0x2d2e1cd851895c3 0x29625a6c43d08d9 0x179a5a7c405076a 0x2b1432a8b518b72)))) (q (q (q (w 0x205c2424b5384ee 0x116c1c24817873a 0x22ac32783cc96ab 0xdec1c88afe8c9f) (w 0x2d5e17b83669157 0x16425acc3e31381 0x106c297888307ca 0x2d6e1e8840487cb)) (q (w 0x2a124adc41b12b5 0x1540c24a8586f2 0xda25afc40d16bb 0x9dc2cb8b61845e) (w 0x2d962998a2e96c7 0xea5b3c3e3139d 0xe7c2064b698156 0x2db62d685d896d7))) (q (q (w 0x147a5b7c1dd14fd 0x112a5b8c1dd073e 0x33c5504b7388ae 0x28ea5bac39b090a) (w 0x20525bbc0d30196 0x17aa5bcc5190782 0x77a185c5370616 0xe542054b7b83e2)) (q (w 0x2dfe21e847096fb 0x2e0636f86730e5d 0x2dfa492c9250e85 0x13a25c1c5c701ea) (w 0x1cd45a48b8582ae 0x60a5c3c73d062a 0x16b44ac4b89821e 0x2e24396874312b3))))) (q (q (q (q (w 0x13145c0898302a2 0x1d1424487470e72 0x26844168a330d42 0x10141e3840b137a) (w 0x134c39d84eb076a 0x1cd45a48157170e 0x220a18ac73d062a 0x19fc39c482d87a2)) (q (w 0x1d0c18a86c10e8e 0x19fe2328384862b 0x12242508a710e6d 0x1d1429787430e7e) (w 0xc5430887410c1e 0x1cd639a873909d6 0x1cfe4de84ab1675 0x166413b8ac50bd6))) (q (q (w 0x18443a0873d0e6a 0x184c398860f0e8a 0x1afa39ac747062a 0x1cdc39789838296) (w 0x134422c86c1152a 0x1ce429784e7098a 0x1d1439e89e30956 0x1cd421787430c1e)) (q (w 0xc543a386110e82 0x2b145a986fc9703 0x18443a085eb060e 0x1d1425586130e62) (w 0x278c5c083150c1e 0x1d1c30887410e6a 0x12f237ec3150e7a 0xfb42c84735887a)))) (q (q (q (w 0x3bc15a4ac5870a 0x2a8c5a749c39386 0x2e061f18b5387da 0x1cf44de84a109d2) (w 0x1d04211860f0e8a 0x13ac37e83150c22 0x1d1c30887410846 0x2aca18ac3150dfa)) (q (w 0x10644de46fd8516 0x2e2e18385ea970f 0x179c1b384651681 0x2e3e23085ba971b) (w 0xab42f24b918bca 0x2e5608281869727 0x150a5cbc5ff1291 0x2bba5ccc3c103fa))) (q (q (w 0x161a5cdc5b30b62 0x33c0d44b9d8a46 0xe742424b9f804e 0x2e8e0a887029743) (w 0x81411d4ba5809a 0x15bc2b88864974f 0x2eae173875e9753 0x19c25d6c0530355)) (q (w 0x9bc1254baf85ce 0x149c2948aee9763 0x2e8e0a98ba29767 0xd6a5dac25706b9) (w 0xe125dbc2df065e 0x13945dcc4d309a2 0x20261e888089777 0x1d5c00980110e05)))))) (q (q (q (q (q (w 0x12cc55d86a2977b 0x17ec24482710e96 0x16b42bb872d0c02 0x1d6c3b084b10ebe) (w 0x1d6c2cc875d0ade 0x2aee1dd83c10ade 0x2dee011824116f5 0x1d2c0ca82e71219)) (q (w 0x22413886e10d02 0x1d642ba872d10ca 0x93c5bd85470a3a 0x10142fd85990b22) (w 0x2e0c3ae4bbf8e9e 0x1d6c5d486e11783 0x206c3038753177e 0x127c3af86a30ea2))) (q (q (w 0x2aec3a789bd0966 0xdec1e083b50776 0x2aee244875706f2 0x13a25dec00d1779) (w 0x1d5c2b2838508be 0x16b44134bbf9576 0x17ec2448827977e 0x2efe3b0875d0c02)) (q (w 0x2efe5df84a10ebd 0x2a145e1c5730e9d 0x26f459d852f0eb2 0x2efe5df87570956) (w 0x1d845df88270ebd 0x1d7430085fb0912 0xe142558814904f 0x1d3c20283d10aa2)))) (q (q (q (w 0x1d6c2b6856f0eb2 0x209e55d8757104e 0x209c2b784290eb5 0x17ec2448824977f) (w 0x16b41b5875f0c02 0x1d5c51948258ebe 0x1d6c1388824978b 0x20962bb872d0ade)) (q (w 0x20943a58a2b04b9 0x15bc3ad86090ebe 0x1d745e284ab0d46 0xe1441387610e92) (w 0x9763ab8abb177e 0x922412c2730491 0x108c4134a2b8aae 0x1c8a5dfc25d0e9e))) (q (q (w 0x10f45764bc584aa 0x1d744d08751030a 0x10341bf83c70ea6 0x2efc3ad8ba91036) (w 0x9743a786070eae 0x1d445e086a295db 0x12240ab8499095a 0x1d3c3ab88270c0e)) (q (w 0x1d4c57686e104ba 0x209e133824884bb 0x121c08b81110e05 0x2ea6047840c95db) (w 0x11225dfc4230811 0x78c126444988ae 0x12245a64bc192ea 0x181c300825d070e))))) (q (q (q (q (w 0x2f265a68750978f 0x180424487590736 0x1d7412e83870c0e 0x12844cb4bcb8ea6) (w 0x2f362118a850aca 0x2f344d08bc70ea1 0x1d4c3ae8abb0eae 0x2f2c2b6875b0a0a)) (q (w 0x2f1e139824a9577 0x1d5c5e5c52f0e7d 0x15bc3ad85730eb2 0x165a5e6cabb0e9e) (w 0x10a45714bcf8a9a 0x2f343af85fb0912 0x1d743b0856f0eb6 0x2f2255dcabb0e9e))) (q (q (w 0x1d743a98abb1342 0x181c30084890eae 0x102a12ec25d070e 0x1d5c5de4abb812e) (w 0x2ef621284e895c7 0xcd45e4c2ff06cd 0x284613a8a10979b 0x2f462b8834b0c19)) (q (w 0xd9a5e9ca311465 0x7ec00f4bd5866a 0x2b8a5ebc0b70172 0x28e25ecc337066a) (w 0x2f6e05e8203078a 0x265a0fbc1f703c5 0x171c5bf4bdd87da 0x5dc116806c96ff)))) (q (q (q (w 0x10543404bdf82ea 0x28fc3814be18eb6 0xc145714be38196 0x71c11e4be585fe) (w 0x2cd659a85e297cf 0x2ba64e88ae91351 0x242a5f4c4210809 0x161a5f5c24d038e)) (q (w 0x2e7c2424bed84c2 0x99c48c4b9f88fa 0x2e7428f4bef8372 0x181c305823c97e3) (w 0x2fd616a835a97e7 0x26bc5fbcb730909 0x3340d64bf9873a 0x2136426840a97f7))) (q (q (w 0x26be1ce89af080e 0xb225fec2610e45 0x6a41264bff83b2 0x45c4d74c018356) (w 0x17f455549af812e 0x182c4a74aab8c16 0x2345af494f8c06 0x1f1c213868c96bf)) (q (w 0xda2601c25704aa 0x100c2b3858d1276 0x301e08b8186980b 0x2fca50ac19b1429) (w 0x6745044bf380de 0x24c5734c0984aa 0xb24176829295cf 0x4440c14c0b8596))))))))) (q (q (q (q (q (q (q (q (w 0x303e1e0851e981b 0x304635681110d3d 0xe12609c39b0a41 0xa4c1624c15872e) (w 0x2ca448b81bb03e6 0x24c649887c8982f 0x1f6a60cc2590d05 0x2d2c3e74c1b9242)) (q (w 0x28ea60ec4fd09fe 0x21361cd89bb109a 0x1c8a60fc3d30811 0xb342f34c21849e) (w 0x120401289aa9847 0x8c59449ab890e 0x1482613cc17184b 0x1202614c023004a))) (q (q (w 0x117c2404c2b81aa 0x43c4314c2d888a 0x3c0904c2f822a 0x30bc0c44c318012) (w 0x30d6145846a9867 0x2fea61bc4931525 0x30e616482c3022a 0x146a1cac39512f1)) (q (w 0x10841d349798a5e 0x2aae0ce8aaa9877 0x13ac61ec4d102ad 0x3f40818714987f) (w 0x3a40ab84ea9883 0x13a2621cc41027a 0x12b4519815709a6 0x66c5244c439886)))) (q (q (q (w 0x1abc3e68c430d9e 0x21bc30585fd1556 0x292626b89ef1126 0x2aae0438c41030d) (w 0x2aac50780f9129d 0x27bc4378a490d1a 0x80c00f494f89ae 0x2aac2cc80bb0816)) (q (w 0x300c3468a13010e 0x253c127825504ae 0x7e26b89ef10de 0xa44a7c0cb1109) (w 0x27bc0c381850816 0x2a8c4ff4a4990de 0x8f24ffc36b0bca 0x181c3058a4900de))) (q (q (w 0xb82601c36b049e 0x12245c387cb0a4a 0x224c30186070bfa 0x108c509840f09ae) (w 0x134419f4c4593de 0xd9c1138c4509ce 0x27bc449815706d6 0x61c4a78184988b)) (q (w 0x147c4a7c401073e 0x7c40fe8c451416 0x108c21282e90376 0x7c3c0836b1806) (w 0x8cc26b89ef10de 0x27bc4a7886e803f 0x103c30385fd17e2 0x135c212868d04b2))))) (q (q (q (q (w 0x282c4f784231426 0x253e00f81c7039a 0x13aa071cc4101c5 0x283c16d87cb0956) (w 0x27fa071c86f01c6 0x21c4de83ed1682 0x292427584e906ce 0xb5416d87810f96)) (q (w 0x27fe4f7889310de 0xcfc09c81bb0075 0xdac0c18227018e 0x1f2c16b878106ce) (w 0x300e00584b50966 0x300c09e80c70305 0x1abc6208c431556 0x224c43780e313fe))) (q (q (w 0x24c49440e393de 0x27fe5ac84e89253 0x28143e58c350f91 0x221411980e3096a) (w 0x7c0e68a0b1252 0x253c3e6886f13de 0x25bc3e44aab89ae 0x2814601c6030c16)) (q (w 0x38c5558a0f01f2 0x282c49488850466 0x21bc4f7801f039a 0x303a00fc94f09ae) (w 0x7c27540e38726 0x9541ae401f929e 0x43c4d682c4929f 0x61a505c86f135b)))) (q (q (q (w 0x1c54555c093004e 0x7c3a98c391416 0x7e26b89ef10de 0x224c00680131109) (w 0x56404981849417 0x43c4424c0f8e2a 0x282a61ac86f022a 0x16b43e64a0b845e)) (q (w 0x71c5f94c438f92 0x22340c180d10596 0x61c04984d71116 0x2fce43789ef186a) (w 0xda42118a0b0b2d 0x9643c08a1305da 0x7cc5f9824f04aa 0x60c068801f0596))) (q (q (w 0x1a34049888b111a 0x27bc61a8187010e 0x2812446c4d710de 0x2922505c7c90516) (w 0x27bc4378087084a 0x1f2423587cc9493 0x1f2c235c4d71416 0x135c44882cd170e)) (q (w 0x178a5f9c9ef1126 0x119423587cb173a 0x284c12c8bf309ce 0x17f4207842302ae) (w 0x224416688930c0e 0x300a5f9c9ef09ae 0x1f2c25a8a0f01f2 0xb3426b846b140a)))))) (q (q (q (q (q (w 0x29243468bf309d6 0x2234448801f09ae 0x11ae4918ae0803f 0x2e1c274488d8b2e) (w 0x15843104a4989ce 0x36c06c85850c36 0x49c0928417005e 0xbe30385fd01ba)) (q (w 0x26f220bc3b7074d 0x11944c94561983e 0x13ac20781570b0e 0x122424987cb1492) (w 0x135c44986070bfa 0x1c4c3e0802f13de 0x234575803f0f2a 0x21bc26b89ef003e))) (q (q (w 0x179a017c259032e 0x186e0ab8b8708ca 0x292430d856109d5 0x27bc437808d1126) (w 0x89c0dd833e8ac3 0x1e041b3836b05d2 0xb342b087cb05ce 0x8cc26b857b005e)) (q (w 0xbe052815d003e 0x102422f83b51039 0x108c20584eb09d2 0x28142fe8a148ac3) (w 0x2342b08a1304b2 0x224c4f7801f10de 0x1f2c2498a208c37 0x1e0417484d705ee)))) (q (q (q (w 0x79c0c38c310c36 0x8cc0528197005e 0x48c44985611426 0x27bc00f808d15d6) (w 0x792017c86f09ae 0x1a34212856197ae 0x61402a804b005e 0x7c04684d70246)) (q (w 0x24c2017c9ef10de 0x50c4488a05065a 0x182c0c38185020a 0x27bc437808d0f9a) (w 0x7c26b802f0d5e 0x186e0a98184805f 0x7c046802f0d9e 0x7e26b89ef10de))) (q (q (w 0x28140e38a0b1565 0x4140298891049a 0x61c07786031882 0x28344458889030a) (w 0xbe26b886f003e 0x14c61888f5074d 0x6140c3800916be 0x118c4bd817c903b)) (q (w 0x303c03684d109ce 0x934102820d140a 0xbc40e8715004e 0x61406581430c16) (w 0x7c4448a0d030e 0x1064212888b10de 0x107c44984d702ae 0xa438a402f93de))))) (q (q (q (q (w 0x32c017840b147e 0x135c4448187030a 0x27bc00f886f1116 0x16c02e8940803f) (w 0x52406c815e805f 0x52629c859080bb 0x1864444c41517d9 0x1e433d488b8ade)) (q (w 0x1c4344489180ea 0xfe2448c8910dd2 0x10542c349318716 0x3ec2e784709283) (w 0x264e30c87ec92f7 0x17a61dd83bd0bd1 0x1d243b185ed0eed 0x9bc3c54a0b8d4a))) (q (q (w 0x3432c4a218d2a 0x32570c7d70022 0x1c6a575c26904c6 0x4a5f6c26904c6) (w 0x6ac1234bf38ede 0x340d48011001a 0x3443c4c038022 0x2fcc607c76f0022)) (q (w 0x31065718349183f 0x311618282ff05ea 0x61a623c34910f1 0x312e0818c498122) (w 0x1d4a623cc470e05 0x1b82626c76b0692 0xd3c54c487190e2 0x313e30584c09533)))) (q (q (q (w 0x1d74628c5ad128d 0x1d7c36187610bfe 0xbd419b830909e2 0x25243ba44f186d2) (w 0x1de43bb86c50996 0xcdc62684f10692 0xc7c18482f50bfe 0x2b4a278cc4506d2)) (q (w 0x2b4e1248247009a 0x31161a8834d0e91 0xd2c5f282630e59 0x13c438382f50692) (w 0x1c1e622887089e3 0x169a601c0131805 0x11642254c4d887a 0x34008863e98a7))) (q (q (w 0x223c3794c558de2 0x1bc40098c5498af 0x13c444c86e298ab 0x44009887698b3) (w 0x1d8a62dc785001a 0x13c444c8c59068e 0x3176048887698b3 0x317e0458091036d)) (q (w 0x3172630cc510f15 0x10f42d14c5d8116 0x82c04881aa98c7 0x319613382470496) (w 0x60c0c380d318b9 0x31a604b891698cf 0x31a2635c18712ba 0xd2c3b14c698046))))))) (q (q (q (q (q (q (w 0x31be0ec8c6d8e62 0x31c63a583490ec5 0x4140c14c6f98de 0x31d61cf802c98e7) (w 0x2e2263bcb0d0745 0x13c46364c7981a2 0x31f60c18c5898f7 0x318263fc18718b1)) (q (w 0x1d2c17e878d0bfe 0x1d8c36387810692 0x31f463f8c5d02a2 0x31862788c5918f6) (w 0x13c4630810518e1 0x7cc1234c6198b2 0x31843c74c7b83f2 0x83412644f189e2))) (q (q (w 0x3f4433818498c3 0x316463e81050206 0x31f62788343068a 0x91263fc82909e1) (w 0x932640c1f903e6 0x2e5463f4c8383ae 0x18241fc4c8598b2 0x159c48c4c878c16)) (q (w 0x2222645c1c11913 0x1dc464587730a4a 0x17fc16581d90482 0xd043b387770c12) (w 0xbe417e80d10d06 0x31fc0828097010a 0x13c41a08c7d190a 0x24404581b518b2)))) (q (q (q (w 0x13c2444cc59190a 0xd0460f88891062 0x31fc17c82ef09e2 0x2226048824a89e3) (w 0x61a62cc4cb0ef1 0x76404e4c7d8232 0x28ec6344c7f9356 0x10ac03580bc98d3)) (q (w 0x2fcc4d0806b84ea 0x1ac0784bf38ede 0xbb45f9834b0caa 0x12041da85ff05ee) (w 0x76463f84f10772 0x31f40f98c691356 0x34c24380d10596 0x31ba035c1190dfe))) (q (q (w 0x26ac0ec806b1062 0xb2c0f98c7d18d2 0x46437f80d101a6 0x3c61788c5a80d7) (w 0x12141d2837b0895 0x2a9403549ab96e6 0x182c25f406b8232 0x20c64188c6c954b)) (q (w 0xfe25f9c9e30b31 0x1ac0c14c69882a 0xa74165406b8232 0x13c4418831303ae) (w 0x7cc444883098db 0x302a642c2f303f2 0x1ac6428c6d0016 0x8c0c34c0b8232))))) (q (q (q (q (w 0x302e03581191816 0x3184607834118b5 0xbc441881d70122 0x2c6428c0b05ee) (w 0x20a4638406b80d6 0x2440458c469817 0x3216035818718e3 0x303e607834915c5)) (q (w 0x82c62381171909 0x31c46078263048a 0x1ac6058301060e 0x32361128368990b) (w 0x323e0358c0b04c6 0x4c57183490edd 0x98c64782469923 0xc041838c851922))) (q (q (w 0x289a642c06b1816 0x31c4088818301a6 0x311c131889c991f 0x61c0888027181e) (w 0xc041838c85191e 0x1d22607c06b1816 0x303c54c848f0696 0xf6406e448f80d6)) (q (w 0x1d343ab84891342 0x303e07787010eaa 0x27ac2758b19086d 0x26ec34086c3181e) (w 0x9c4137824d03c6 0x14c02a8c810492 0x45c5d18c47007e 0xb340c381850222)))) (q (q (q (w 0x1cb427886a31816 0x303e1a4806b0696 0x1d6c20a8aa915d9 0x1824152836904e2) (w 0x22c0378c0b0c16 0x4440c180d310ca 0x214340809110ce 0xd241a5872d181e)) (q (w 0xcfc1b44aed80d6 0x2e94576831104d2 0x24443381110306 0x13c44968c0b181e) (w 0x1ac1a5872d091e 0x7cc0f14aed8692 0x2e9612482470122 0x1dd206ec0f701b9))) (q (q (w 0xb3430285dd0b5a 0x17fc2478aed0eee 0xe1207bcaed0ef2 0x1dc42278c0f9632) (w 0x161c2c285251766 0xa541528369049e 0x1dbc3b286090bfe 0x3032623c7050eda)) (q (w 0x92c19f8c7102d6 0xc4413481f306d2 0x27ac275840f188e 0x1ddc278892d09ce) (w 0x302c3a48a99091e 0x311e576877900d6 0x31c4606c1511819 0x7cc1b4824b067e)))))) (q (q (q (q (q (w 0x123c496831104d2 0x2bb43a48a9909e2 0x1dca247c06b1816 0xa941b48271188e) (w 0x12243a48a99091e 0x2bb40358c0b01ee 0x13a41f5817c81ef 0x22c00a448f89a6)) (q (w 0xb2a576c091010a 0xc1c0064c4783ae 0x11141c24c818602 0x1ec04086fe990b) (w 0x25fc3d54c8f8232 0x1a642d6869492ff 0x324e2d687c89923 0x135264ac4890bb9))) (q (q (w 0x256264bc4e713d6 0x256624986050bfe 0x326630485ff0b0d 0x1b264dc45f09a9) (w 0x32760b9817707de 0x327e1bc837b09a9 0xc1c1b54ca193fa 0x131424484e69947)) (q (w 0x120452b811c994b 0x32a60ed824a994f 0x32ae21584310709 0x32b601080270495) (w 0x2a2a657c4f30ab1 0x32c62f285e70782 0x16ec230837b1519 0x15c42c34a8d9962)))) (q (q (q (w 0x32d621e8aca9967 0x2fea65bc43d0b51 0xb0c164808f012a 0x119464b4cb98496) (w 0x2c1d24cbb89ce 0x150a65ec44b15fe 0x17862f082010782 0x183265fc4c50be9)) (q (w 0x14c41c24cc18ae2 0xc44404cc38aca 0x22420440318066 0x6fc19e4881884a) (w 0xbdc161433b8676 0x3316278813c867b 0x331e3bb84930d49 0x33263af84930d45))) (q (q (w 0x313c1e5838d07f1 0x1c0430586090296 0x1d821e5c3490eaa 0x98c1b4831f0bea) (w 0xc1c18085ab15c6 0x17fc1de85eb0bc6 0x313e27584e7098a 0x332e04b8085086d)) (q (w 0x8945d289730a5e 0xc04571826306d2 0x119450b85e30bce 0x13ac2738c4f070a) (w 0x1224627c75713d6 0x1cb41a0874b0e0e 0x150a666c3490696 0x4445d64ccf877a))))) (q (q (q (q (w 0x269c55081851782 0x10dc22c89af012e 0x9bc5ec8c9f070a 0xd9c1b5826904e2) (w 0x3dc4f584eb09ce 0x1c1c6668cc90ea2 0x12243a587570e5a 0x26be1a4834b0682)) (q (w 0x61c164824106d5 0x32ba035c11900d6 0xb2c0ec8243180a 0x2e2413880d106d6) (w 0x218c61783d7086e 0x2440458097010a 0xafc1224c0580d6 0x9bc21b424586d6))) (q (q (w 0x3326029824504e2 0x61c0c28c2f103a 0x1ed41c284d1180a 0x20746004c0580d6) (w 0x33240b58158999b 0x6140878115199a 0x139c4f584eb030e 0x124c336416b8912)) (q (w 0x8bc48c4cc98d3e 0xb2c49d81d90382 0x43c5c480d102a2 0x9c41b582f71992) (w 0x22c04b8085086e 0x27ac275816b0122 0x454664416b8912 0x25c40e8187021e)))) (q (q (q (w 0x9c413782f7086e 0x30140b5836906ce 0x27ac27589af00d6 0x23a20b5c48909ce) (w 0x23944858c55038e 0xd9c1b58271044e 0x82c122481d8de2 0xafc1128246848b)) (q (w 0x315413183690902 0x11f41c3881d05da 0x2ab437c84930dd6 0x1a741c2846508b2) (w 0x26bc1a6816b0de2 0x5ae24484e713d6 0xbb462a8337193d 0x327a40ec36b06d2))) (q (q (w 0x23a61768367066a 0x207640e826318aa 0x4438880131991 0xdac11388e915d6) (w 0xb2602c37d06ce 0x3336048811503ae 0x33465c481511941 0x440c382630489)) (q (w 0x332443142458116 0xbb46668cd1048a 0x20740358839180a 0xdf41de83b3077e) (w 0x122427584e702d6 0xdaa0b5c9af069a 0x3016134881d85e6 0xa4a0b5c9af02d6)))))))) (q (q (q (q (q (q (q (w 0x6ec16482c3021e 0x1dfc249878c9993 0x74466480f705f6 0x26d608789b49993) (w 0x45443b820b0499 0x33364da8c5d030e 0x31ac03789310ef9 0x76415f8787030e)) (q (w 0x316c275840f199a 0x1dfc249878d05e2 0x182c304848901ee 0x139c1de867e999b) (w 0x1202669c4eb13d6 0x17aa633c11918ce 0x124c3c685e719a6 0x33246668c670efe))) (q (q (w 0x5ac44c87850d4e 0x5ae4d783410912 0x319e15180d50525 0xef429f858f0491) (w 0xdec1bf84369993 0x2cd44e884e5199b 0x3356203877c93a3 0x120266bc2a30585)) (q (w 0xedc5324cd981a6 0x8bc6014cdb88fa 0x337e027824699bb 0xb2416180cd0525) (w 0x91c0ec891899c3 0x338e0dc8225045e 0x124c39b81191081 0xe141de88390e8a)))) (q (q (q (w 0x12245a489eb09d6 0x20c447886a10e7a 0xd2c2ff89af02d6 0x26be1df803a82d7) (w 0xdac476826904de 0x60c0638c5c99cb 0x302c0828187198a 0x13ac67284e699cf)) (q (w 0x33962788c4b19ce 0xe14673c3bf09d5 0x1cb45a489eb1136 0x122467288310e7a) (w 0xd241a583410bfe 0x339c01d4ce582d6 0xaac66281410212 0x9a4131826f18aa))) (q (q (w 0x1224278836706d6 0xd34372887102d6 0x5ae67288f10682 0x21c619b833518a9) (w 0x21b2662ccdf0495 0x224266fc3791466 0x3152672c423086a 0x1bda673c3070602)) (q (w 0x11842354ce98b7a 0x3002230c5eb0bca 0x3324205446b8222 0xc241b34cc9882e) (w 0x33b60e98c0299d7 0x2d4a31bc6370ca1 0x9dc5714b5396b2 0x9ec5714cef84fa))))) (q (q (q (q (w 0x12640ab4cf184ea 0x26842754cf389d2 0x278c655828299eb 0xcb40a2831899ef) (w 0x3f4081870299f3 0x7e234801e99f7 0x2a2a67ec0d318a5 0x15dc46c4a8b89fe)) (q (w 0x30be08c8c2e91b3 0x33ea5f2c2f517c9 0x184c3914cfb820a 0x1c6e009871a8e47) (w 0x25220a4c4210291 0x137c4bd44218c1e 0x25ee26b8b7e9293 0x209a5bfcc710e0d))) (q (q (w 0x46c6234c71841a 0x275626d89d4988f 0x29c258bc3bb162d 0xdf459c4a7189b2) (w 0x2ede3078bb69673 0x330a619c8371865 0x15bc4a04cc38a02 0x19f61bf867c9283)) (q (w 0x2caa56ac60f15a9 0xdbc3274b2b8016 0x2ff630c8bfc8c9f 0x32c2669c4ff19a5) (w 0x6e46454cb19242 0x29762e78a5c9917 0x287a4d9c0091365 0x183c49b4cff8c1e)))) (q (q (q (w 0x2b2626f8ac8926f 0x2bba680c6130be9 0x135c2614aef89f2 0x2ece27b8bb29a07) (w 0x2e0a5cdc4f91735 0xd043064b8389b6 0x137e26f8a6c9a0b 0x11b2536c61715b1)) (q (w 0xd144104ad989ba 0x31fe0118c7e9a0f 0xaf2170c61505c1 0x185c4aa42bd8c1e) (w 0x28d630b8a3492ab 0x27e04f80090141 0x2f12050c4a51155 0x7045f74bc58c26))) (q (q (w 0x2b262e08ac897df 0x34125a6c4d71699 0x16fc5364d058c26 0x135e26b873494db) (w 0x332239ac6191a0d 0x8457e4cc992ea 0x341e0eb8b2895fb 0x1d82680c3331a01)) (q (w 0xdac16685dd0b5a 0x5ac30285ff04e2 0xd241a5872d1816 0x10842668aee9a13) (w 0x2fc2266c6c30ec2 0x18242ff824f0482 0x251c2d783ca95df 0x1b0c3b087530996)))))) (q (q (q (q (q (w 0x2bbc1b48ca317b2 0xe241c380bf0bfe 0x2dfc643838b0eb2 0x1cb44328c0b00de) (w 0xe261a487070696 0x14bc2c985450a31 0x1d641c4875b04e2 0x302c64383870716)) (q (w 0xd2c396886500de 0x313a1c4c7070692 0x1cb41c487510942 0x302c38383490696) (w 0xf2e26584208713 0xc7c5d186c30ec2 0x4441b387530306 0xa9467645af81ee))) (q (q (w 0xda428f84f1125a 0xb84577852306d6 0xe2c3ac8d090eb6 0x16bc3a88c87070e) (w 0x182430283890ebe 0x1bc605875702d6 0x1c1c0488b7f10ca 0x1d741a4834b0e5a)) (q (w 0xcd426643898692 0xa54380874d063e 0x13c40138120899b 0xdac07b836b0496) (w 0x61406582710b5f 0x32c2d74aef830e 0x1c1c6058187030a 0x149c29484cc8b5f)))) (q (q (q (w 0xd9c15685e50ebe 0xa428f44cd8a46 0x1d6407b812103b6 0x13c4180875f0a4a) (w 0x16146208523099a 0x93c13182690b0e 0x1d74577875b0b5e 0x17fc0c381850196)) (q (w 0xd241a5872d0c12 0xe261c48c0b0e0e 0xcd407281511939 0x2455e40e5801e) (w 0x2af62ab824c899b 0x2f82577c40f0812 0x92c5d1c26f04e2 0x1cb46058aef0e9e))) (q (q (w 0x2bbe1c483490696 0x1cb41c48ba30b5d 0x16be1a48c0b0696 0x2f66015851503ed) (w 0xac0c38be30309 0x2bbc2d7874f0816 0xe2420783490e0e 0x16641008cdc8b5f)) (q (w 0xdac1b4899f0b2e 0x2e8c34084150eb6 0x103c2d78865010a 0x1c1c39687570712) (w 0xd261a4834b1816 0x13fc1178c030ca9 0x1d121c4c5990b2e 0x17fc16682f70bbe))))) (q (q (q (q (w 0xbb460145af8c0a 0x26f4556486585e6 0x2e8e196842095df 0x1c6a5f0c10f1435) (w 0x30e416281d1159e 0x2f8e087800f17c2 0x16643c2853b01e2 0x2f8a078c5970ace)) (q (w 0x5ac30285ff1636 0x1e342cc85230f0a 0xd2444c883101e2 0x15342c940f18682) (w 0xa7462d82011637 0x91c61c82cb041a 0x43c00788310682 0x11b25f1c3491132))) (q (q (w 0x1dfc0b5860b0c0a 0x2fc61a0889901ee 0x1df404b8a2b0819 0x24045f883870716) (w 0x1e1c44c80f70efe 0xd04418834903b2 0x313e1f083d697e3 0x8341248caf012e)) (q (w 0x2fc45f08c5b0ace 0xd045f181d903a2 0xd2444c800f1062 0x62444c40f181e2) (w 0x182c302838b148e 0x1dfc0ec878702d6 0x75c43b8053106e 0x31741a482490496)))) (q (q (q (w 0xd0444c883101e2 0x271461d840697c7 0x2fc45f1877c97e3 0x21dc0298057106e) (w 0x92c12481d903ae 0x226441880f118ba 0x11ca078c3490682 0xb125f1c60b0c0a)) (q (w 0x3544d84c3b853e 0x321e07b82c50dfe 0x327617982ed0ca9 0x3384149800b122d) (w 0x164a676c29f19bb 0x3c2684c4ff0a02 0xbdc1b54d0b933e 0x2c1c0ec85411a1b))) (q (q (w 0x89411782470b26 0x34246858c030692 0xe2c3f34d0b81e2 0x342c1b44d0f8f5e) (w 0x3c41a4881d01e2 0x27b4217873a9a17 0x3dc17982f70712 0xdac1b4899f09e2)) (q (w 0x3c41a4834b0bfe 0x83412343899a16 0xbcc64481d91a17 0x23c41a686f110ca) (w 0xe261a480f10712 0x2fba4c3c9870b25 0x221e1178225110e 0xdaa5f7c0210591))))))) (q (q (q (q (q (q (w 0xd2468680f10712 0x76454540f181e2 0xa7c2f285e90586 0x24c43bf4389855a) (w 0x24c607b87870bd3 0x32c2545c1511711 0xe2c6344c8983b2 0xb140ec893098d3)) (q (w 0x1bc30586090596 0x10541a48c5d021e 0x25c3be80850d0a 0x24c61a088311132) (w 0x1e140ec82bb1519 0x1e244988349051e 0x22641a0883118ba 0x34461068c5a8577))) (q (q (w 0xa3c1238ce105f6 0x3c43c489310692 0x22641a0883118ba 0x344215dc0f10576) (w 0x21dc06882c505e2 0x74444c818900a6 0xd04418834903ae 0x18141c58a471263)) (q (w 0x1e1c124816b0c16 0xd2415d824b03b2 0x321a523c3411062 0x1dfc08c883700a6) (w 0x22641a083f1148e 0x92c0eb81d90492 0x291e41883490576 0x46443b80570c39)))) (q (q (q (w 0x291c3be8931021e 0x76412488990682 0xd2415d824b03ae 0xaee1a48d0d1062) (w 0xb22498c0110351 0x293c3bf4a479912 0x6b2688c0ef0232 0x92c12481d700a6)) (q (w 0x1e1a689c0d118ba 0xb1463782cd108a 0x5ac30285ff0596 0x3c43c48d130f1a) (w 0xd2444c88310576 0xf1c6814c6f8682 0x2b4a68ac4091a27 0x43c43b8d1780a6))) (q (q (w 0x22641a48c6f022a 0x3352637c3411062 0x1e1c5f183870716 0x92c12481d900ae) (w 0x43c3bf8c5d10ee 0x5ac07781150232 0xd0441888990692 0x2264637818919ab)) (q (w 0x80455488ee9a33 0xb2c278829d0626 0xd2430586090592 0x214342841500de) (w 0x3354460877d1a32 0xd043c4889918de 0x2aa641882bb01e2 0x18243c38c870bd1))))) (q (q (q (q (w 0x1df420a83490c16 0x22641a088311182 0x17a40ec8aa88bd3 0x214048808b0d0a) (w 0x31bc66a8d1900de 0xd0444c87891062 0x150a2f4c0f10692 0x2192554c51b161a)) (q (w 0xbcc55484fd041a 0x17a415d80f10592 0x3152586c2470692 0x43c17982ed041a) (w 0x845fd81ab0586 0x92c1238cc5161a 0x2c362f48349069a 0x1bd437c88450de5))) (q (q (w 0x5ac1a686050bfe 0x31be16682bb01e2 0x5ac30285ff1089 0x194a68cc2cd19ab) (w 0x34661a48d19136a 0x1f943de8c690d2d 0x182c3048d190f5a 0x31a607b806f0576)) (q (w 0x25c63489b50cb5 0xd2463780850122 0x92c6628b0d01e2 0x338414f8362961b) (w 0x17a41a48b0d0586 0x31a64a386ec961b 0x1bd415d8cd50df1 0x2c340ec86f301e2)))) (q (q (q (w 0x17a4530834d0692 0x2f865f0801294c3 0x31be3f385250fe5 0x17a266ac08b0c35) (w 0x1340d44d1986d6 0x13aa68dc183030e 0x27b421b84e91936 0x60c0a88c6b19a2)) (q (w 0x76427880f71a36 0x3c415d81d103ae 0x346415f8187010a 0x3c65308349161a) (w 0xe9a530c22d06d1 0x14c20687ff106e 0x3c64347ff80ae 0x2fdc4d84b0d821e))) (q (q (w 0x31ae0ec81d70232 0xdfc22c843709c9 0x2e5c3a14c9b86f6 0x27b439d89fd098a) (w 0xda427880f7063e 0x23c42f485ff06d6 0xd2c15d80f10e8a 0x3c61a580f10e8e)) (q (w 0x249215dc6630a59 0x1d14166816b0c0a 0x1cc42ff834905ee 0xd9c3a3834b0682) (w 0xd0439880f1044e 0x10843a2452d8696 0x2d243a18b410bca 0x1d1c1b3831f0bfe)))))) (q (q (q (q (q (w 0xd241a08731193a 0x7c467045e98696 0x13a467b81bb0cc7 0x14b464e85e9098a) (w 0x1cc407885ff1692 0xd241a5873d0682 0x52c552452d8a46 0x13143a18739087a)) (q (w 0xb1436e8737162a 0x17fc5a48367053e 0xd2c39e83410e62 0x12c4d946dd8692) (w 0x17a44f283c10e7b 0xb142628acd020a 0xd9c14f84eb09d2 0x1d041418587081e))) (q (q (w 0x17fc0dd81bf0dba 0x23c4078824f0c12 0xd241a583410e62 0x21f41b346dd8a5a) (w 0xd2c1a0873101e2 0xd240b585ae8e83 0x16be1a583410e62 0x14b42d786dd0e81)) (q (w 0x2b3236ec34b0d82 0xb2407584c5132a 0x7f40f8889b0bd2 0xd9c113865503f6) (w 0xd240788bd5135a 0x23c41a087310dba 0x16bc1a585ff1692 0x24c1ca434b8a5a)))) (q (q (q (w 0x14b614782c0872b 0x16be078824f1931 0x6a22f4c4c50841 0x93232acc3903ae) (w 0x45463646dd857e 0x30023a0c8990692 0x61c3a3c10f022a 0x45400a487d812e)) (q (w 0x26d2492c18713ee 0x24964928aed0482 0x25c12089b50e19 0x45438649fd8122) (w 0x27f443e818713ee 0x3c41a48925082a 0x45443b487d8696 0x9bc0428187021e))) (q (q (w 0x3c41a4834110fa 0xf0c275487d8696 0x1a1413580b7007a 0x4144e2877d082a) (w 0x6140c380550096 0xd040458009081e 0x24961a580f10692 0xd9c29f8b930971)) (q (w 0x117c13482ed11d2 0x1e9420a868e91d3 0x271447a88e9048a 0x614082805500a6) (w 0x61c27584e900d6 0x22c207857b0692 0x21f4492826904de 0xb02035c0f10696))))) (q (q (q (w 0x10f4681424585da 0x23a6042818690fb 0x249604a808f0c7d 0xbb437888e506cd) (w 0x27f6134826318aa 0x13aa566c0951295 0xe9e1d38b49876a 0x9040478bfb0585)) (q (w 0xbb456683a70816 0x27f4134826318aa 0xd24078834b1132 0x2b4431f49fd869a) (w 0x22a412081d7172f 0x103c23489fd0592 0x98c62a82ed0de2 0x1054374834904d2))) (q (w 0x3c444c826f0cf6 0x27f61a6806b0696 0x18fc20483d31371 0xb24454824103ae) (w 0x98c62a82ed0de2 0x3d384d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,12507189738243388162054),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,778327),(23,16616688715103144019930474951534026758),(24,16617053857904990317674203731435069449),(46,27808651428791457931272211),(53,716134468595212347),(76,62871780463815627174445190),(79,927837191354318991),(80,136903627759817),(110,1115157051948692065072375208819888735291260935),(113,1040450824827379878),(114,58337349292467098156687504),(120,11811676219),(123,118209916428351),(164,1121528814205788361),(170,10604478619),(171,125358554357967),(177,954867036932235413),(181,5973205051),(208,10847144912192706764806),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,23757373539),(231,12027736546106405347334),(239,819750800968704134),(240,12885680192),(241,1035927981128999046),(242,932356186828955793),(250,109962371203209),(251,1049465169229701254),(260,1342097980676988938),(265,95669055742090),(290,7121267470701444776086),(302,119309226336310),(326,11289920813158069854226),(328,101716839293074),(329,12081062034),(336,116560246309013),(349,2434149150677748454006948261855266),(350,2535600817613557697243831549624385),(355,828762947891413043),(368,477881429524140697277063430224),(372,8855306451275415355536),(373,2434136757675242939008448914014232),(389,1121523315305160857),(394,95663820357678),(413,12886450332),(414,1121502422369714342),(420,12214329403),(421,11677458491),(434,1121502422705299632),(443,14499591248083033849922),(452,616566682824886558957763993775),(455,136355079839911),(458,1085481323139948679),(467,1035945575999660166),(476,109413823348873),(485,4612231017210325729309),(486,1486230763086635018),(487,1486237360156401674),(489,35727221640482687318987399768831082526),(498,9187564043225576104141),(513,131957301846209),(515,932356186829086879),(523,1049465171377447046),(528,563016481593065532),(545,12470512451469814947858),(548,119311374639250),(560,75264524669134864467296432),(565,64986219880867479893917830),(581,122408203798455938494070850),(583,112712559599764),(595,1026940026482163865),(599,1121521666105114777),(603,136902151110809),(614,10470252679),(619,517964540790104138),(623,4353827965996116467737),(632,12416393279),(633,1884387),(645,531485236149411907),(646,531485236149411875),(651,15235342503),(661,13282160193960348811304),(662,6789226077373867409555),(670,1117024664621465768),(671,1080992019110232232),(672,1117020816129196200),(673,1117024664621220008),(688,515045625707084013109853143180),(689,1639371844329504812),(693,131957301846188),(700,14352071353534037737518),(702,309520979607639614095909937181),(719,316950433232094832885995364381),(720,4722884457306241294398),(727,508963937866735675),(730,13724918087124272185396),(731,13724936103172250435636),(733,16443408564),(746,38688024583651682276286481),(752,131957033476281),(756,995364245246730300),(758,136902151168153),(781,87421711663243),(782,8486466158039661658246),(783,14942159955973048975366),(784,14315123789751604543522),(785,15089887040847405711394),(787,3350817),(788,14499591230488700059682),(789,14647165183078376472610),(790,14610325770565971460142),(791,3187043),(792,96217939001483),(793,3186983),(794,247603725590029681966163705866),(795,2711851),(796,282276323961615250046836957202),(797,3350835),(798,16617195862012337906097615703833329682),(799,711649014735487006),(800,136127403826747570550662301185919206703114),(801,3187015),(802,12876277769596593307714),(803,14942313105852063088706),(804,15052993570294320398402),(805,1035943925054292115),(807,30226244894692669982834698),(809,1035908187906162790),(810,6789226074074862731402),(811,1044962122311065775),(812,80273610948722),(813,1080944184179867760),(817,828762948831158441),(818,1783487032405360684),(819,277331515718236839119298248748),(821,702641815480746012),(822,1116972981198831736),(824,562985691509096496),(825,414381198463688735),(826,396364600662482975),(830,13893214406),(831,1103507267864068296),(847,684627416971264024),(863,517964540790104090),(878,6826119562223020073102),(894,4353949547791886106646),(895,824241204979908742),(897,819735405792378934),(899,12215107647),(900,132505044336838),(902,927821796849270862),(904,963869287847886934),(906,80273610948698),(907,125903880405126),(909,1026919683100868776),(911,1085489020191482032),(913,562985691509030944),(915,4353823445353052389407),(917,98967590600828),(922,508942495779250208),(925,918844286824349742),(926,515043509754858295831762706571),(927,1121528813937524953),(928,74960485199089612400091195),(931,6752296548333794738314),(1018,16711909589),(1019,864786795631353905),(1020,126457662546031),(1021,1035906536960811024),(1022,125359158403281),(1023,569514986734718517448069439622),(1024,118761685925959),(1025,4353954082179651166263),(1026,131956831797359),(1027,6420237140058287759494),(1028,113813212225681),(1029,38689795484596856347164689),(1030,316946804609817446646217383953),(1031,4722897969754994884670),(1032,4722911480553876996158),(1033,100615380738099),(1034,74962256293719262832951494),(1035,972895730972352647),(1036,6825826766117115674646),(1037,8412692695292820635790),(1038,106115154444457),(1039,7711536230320965533800),(1040,38689795484596856347287584),(1041,8855139778499468304443),(1042,1085463728873414798),(1043,1085463729074946190),(1044,12214345791),(1045,136354878636151),(1046,1040449725382910157),(1047,136353804632183),(1048,12886327359),(1049,7637848342013284106256),(1050,113812742217870),(1051,968374535870169230),(1052,1121523865061171383),(1053,66498742214450520209424524),(1054,7084252354570109820987),(1055,16443138194),(1056,118211527385238),(1057,36574359983911165934223398),(1058,38690090871220856651710520),(1059,38690238206454625577926688),(1060,1121528814205984944),(1061,132506990739663),(1062,8523422700980246069390),(1063,1121523864993988761),(1064,4722659249833994616863),(1065,869293696008290350),(1066,1121502420356202632),(1067,13960290457),(1068,16175005903),(1069,118208171548814),(1070,716157013415608374),(1071,6457076582811758673998),(1072,113811198828698),(1073,963850593868234838),(1074,68915892994512863035252908),(1075,55011991514685236757053486),(1076,4722659249834732945440),(1077,132504104665257),(1078,16175005897),(1079,14362591327),(1080,7121294485151041167390),(1081,14362312799),(1082,80273610948732),(1083,864771402066083904),(1084,80273610948666),(1085,716158662817660986),(1086,517963990765748250),(1087,106115221586076),(1088,113813010899089),(1089,1040449725382910154),(1090,963850593868234847),(1091,74962292998031483535220909),(1092,792729752826011783),(1093,508963937799643153),(1094,8892357583554284748976),(1095,38690090871222506590363704),(1096,927828394320977935),(1097,15369683039),(1098,7822338331537795268742),(1099,968391031161798803),(1100,105563719983163),(1101,869295344068010120),(1102,792729753295634571),(1103,106115489980589),(1104,9150548936445525671993),(1105,1040432131183337622),(1106,1121530462063755417),(1107,113810125045899),(1109,118761685901513),(1110,932341891634380959),(1111,8855306449076593066095),(1112,1117010365936230430),(1113,119309226680439),(1114,1080977170870689822),(1115,87421510426771),(1116,8486326530506415587462),(1117,716150965162065966),(1118,121508115734677),(1119,788217356300238987),(1120,932341340804694166),(1121,136352327721024),(1122,117660630048832),(1123,1085473625686343855),(1124,86870076629022),(1125,136352327803005),(1126,1121524408642306150),(1127,4722929492202801815581),(1128,114907287519310),(1129,869292043183980590),(1130,9187528005075795230806),(1131,1085494517078286505),(1132,1121524411997741135),(1133,121508719665298),(1134,114363102503054),(1135,113813212225695),(1136,132504104698029),(1137,131951596937240),(1138,69823878667341090608521391),(1139,8412670175095660544198),(1140,96217938968721),(1141,1026937277166231750),(1142,8154433764214355206280),(1143,1044962120432017583),(1144,11678236735),(1145,10603716655),(1146,1040432130981970062),(1147,1035941174596984862),(1148,126450683011155),(1149,85766269542459),(1150,1035913683047817277),(1151,85769557909565),(1152,105558955417664),(1153,430850286242682140104818278432),(1154,927847083804196911),(1155,927847088032440384),(1156,136350046027871),(1157,74962256289177169828298782),(1158,4722659247634971361311),(1159,1035945575864721494),(1160,4058499894839288782862),(1161,972895731307430035),(1162,118211795427475),(1163,1035923583082487942),(1164,74962293209726508034556072),(1165,1080959577744744497),(1166,14362271847),(1167,1035914786183626779),(1168,16711983288),(1169,132505715417264),(1170,7637740263321761865758),(1171,35666521691354353029660697),(1172,1040445877024710791),(1173,4611978786491785805853),(1174,1116994424628682904),(1175,38690090871222504845148185),(1176,68915413320611904489668742),(1177,118208171557017),(1178,7084382987553988771984),(1179,4612231017210325770269),(1180,4353954082180724908087),(1181,103916265373852),(1182,8486326528306385674374),(1183,136353267253343),(1184,4722875446807444717585),(1185,1116979576859156510),(1186,977373487780929670),(1187,4722929496600848326685),(1188,396364601467789343),(1189,936862532081139847),(1190,4612231018861203963954),(1191,38688024583653881232490513),(1192,4612113896130075885600),(1193,6161743979463638966294),(1194,596758433233301061579059953696),(1195,1116976274834137143),(1196,37783396492984789552783385),(1197,1085492868750647503),(1198,113810125013127),(1199,38689795687281930933755921),(1200,35667554709024130099240998),(1201,7084261359569871495198),(1202,4353949569234174959671),(1203,11476918411),(1204,33249260347934903160397838),(1205,4353683833214512390169),(1206,36574359754197344811474969),(1207,35667554709024130099240982),(1208,7121240445803803050014),(1209,103915594293390),(1210,96218677321870),(1211,7121204400513036157064),(1212,1121528813870399654),(1213,517963990832963606),(1214,1085497268072218825),(1215,113257818792014),(1216,132505916866767),(1217,4243165518152532975645),(1218,96218408665137),(1219,596758432052740996849124180024),(1220,8006823787225169404044),(1221,96218408804491),(1222,38690090871215907775381529),(1223,1080943079768596527),(1224,4464621029226829250616),(1225,131950053392449),(1226,990879339733221515),(1227,74962293209726508034818248),(1228,15369617503),(1229,9150449786876590481433),(1230,5571448169104866164774),(1231,12953493680),(1232,125358889951436),(1233,1026940026482188491),(1234,132506453770455),(1235,8412683686994054316182),(1236,75264635363109006095352008),(1237,69521167678165653793161350),(1238,101167351980179),(1239,941344690761965702),(1240,8486470663288824971398),(1241,515043509754858294182025461899),(1242,100616455315603),(1243,118211393167510),(1244,8412683685344585539734),(1245,1040449725315760270),(1246,136904500256972),(1247,4612231018861204095058),(1248,1026942225639637192),(1249,37887480824770202606435961454060822578),(1250,936862535503962271),(1251,41210956499568206630329475438587314268),(1252,9150449853405299318936),(1253,1026938926232289430),(1254,508963938873507888),(1255,1026942225236984008),(1256,75264487753126519082958992),(1257,1121515066820534441),(1258,562999986703556637),(1259,96218408665227),(1260,14497259731),(1261,118761685950614),(1262,927821796849270879),(1263,7785453825850082377823),(1264,9150454358654328406168),(1265,132506453704913),(1266,87421510361227),(1267,113261912252470),(1268,113259898986520),(1269,1769677),(1270,136353804820632),(1271,14362984543),(1272,38690090848701209247350832),(1273,34156212967058508257304590),(1274,87421577486478),(1275,10671513742),(1276,12953518253),(1277,1103452285839310908),(1278,508954592085008443),(1279,1026940026012393672),(1280,8744333213820420685904),(1281,35667111987164161644027926),(1282,14362075194),(1283,963856087936098331),(1284,427877702486589472),(1285,540467143549304856),(1286,117659421892654),(1287,117657945497624),(1288,106114483200145),(1289,131955757547615),(1290,4722659249284238778385),(1291,136905573990569),(1292,4612095881731566354463),(1293,828762948898046099),(1294,14765629585),(1295,4722911481653858385982),(1296,797233348962942992),(1297,127007620407462),(1298,270248416054075421),(1299,136903627784342),(1300,4464404833902378024992),(1301,111612242813070),(1302,4353940568632795340862),(1303,1085497268139204777),(1304,13758603409),(1305,125358889861273),(1306,4888575734110755161662079082168345),(1307,5756068777307792465944),(1308,62871522110316104501043340),(1309,1040449725517127830),(1310,62871780463815627778539664),(1311,114363102093451),(1312,4722897959308023545903),(1313,900821639964467334),(1314,936862535235395729),(1315,75264635363083714307678358),(1316,136904500281551),(1317,1085494518957400233),(1318,1035925232752582790),(1319,35667112131297494145032214),(1320,75264192600716640590938286),(1321,9187577559523492823249),(1322,4612095880082298912797),(1323,118761685926023),(1324,8486466158589753508040),(1325,1121530462130856089),(1326,4722911482202070376473),(1327,932356183674699911),(1328,106114684657805),(1329,132505044336775),(1330,8486475169637500305608),(1331,75264635363109006095343816),(1332,136903963369680),(1333,8486331036855090659496),(1334,4464621029226359300121),(1335,3468402267056396263455),(1336,4243215057748501389391),(1337,15906570445),(1338,824256049930616982),(1339,950360688727310483),(1340,113810125045905),(1341,1044962122311065769),(1342,8560329705974331457736),(1343,1040455772629418119),(1344,3357586677581343965215),(1345,1121530463808970968),(1346,1035945575999725773),(1347,8486529212283407163592),(1348,72544035462848368702373950),(1349,100615985537171),(1350,75264487744119317680521383),(1351,1121496924475826311),(1352,8006463455270622101608),(1353,544999334170386520),(1354,9187514494833246453960),(1355,4058644027621698166801),(1356,11677458487),(1357,8486470664938361307336),(1358,106114683740217),(1359,1745104),(1360,1040450275608510671),(1361,1121528814205984976),(1362,414381199000592410),(1363,10671538315),(1364,9150666051479267508390),(1365,113810661957767),(1366,1121530462130938039),(1367,522480785270693938),(1368,14497259677),(1369,4353697344013394558998),(1370,4464643520833666670617),(1371,4353683833214512390166),(1372,4722861930511541452855),(1373,936862535235526815),(1374,111612175630478),(1375,828762948696940713),(1376,972895731106177177),(1377,12953550905),(1378,72846340947973834312122568),(1379,12952477745),(1380,544983389170819097),(1381,3468402267056396263453),(1382,936862533691826311),(1383,132505111232685),(1384,114363101986955),(1385,792729753094414482),(1386,563016481593032760),(1387,4722897969754390782014),(1388,4353827965996922167366),(1389,2271889873848535090615370251567138),(1390,87421241925767),(1391,4612231017211802476632),(1392,810742502202163314),(1393,819754099772031030),(1394,6825871803763126566944),(1395,113811735699591),(1396,75264487744119319828267208),(1397,8412584591307564245127),(1398,788217355763310608),(1399,9187577552374452461751),(1400,106115490046105),(1401,4722929499351238410332),(1402,66498926681891257304948876),(1403,544757697290793402271456731276),(1404,14228807831),(1405,72542670444344602361274512),(1406,118211594018951),(1407,118761685942470),(1408,1085494518957662409),(1409,132504104698001),(1410,13060826292721785028658),(1411,132506990485680),(1412,1085495067505336465),(1413,972895730301067417),(1414,569517405434962017292922175551),(1415,6825871803763126665248),(1416,1040450275608019079),(1417,828762947153215635),(1418,132506453770452),(1419,14430118089),(1420,127008090284233),(1421,132506721845419),(1422,1121523865866666185),(1423,132504104665233),(1424,1040450275608092807),(1425,972895730300870791),(1426,5276264252722358378566),(1427,8560329705972183711912),(1428,100616455241874),(1429,127005875232903),(1430,4381532836666137127547448691654735),(1431,9187564044325960188108),(1432,1121521666105204940),(1433,1040450275608289415),(1434,1121523865866707160),(1435,9187564043226448634072),(1436,136905372664009),(1437,1085495068847669453),(1438,1121523865061171353),(1439,1121521666038046921),(1440,16443408573),(1441,1121523865061089449),(1442,1121523315305275561),(1443,7084346957107501006992),(1444,13960290503),(1445,1044962122311327951),(1446,4353949565386287145030),(1447,8486479672687237652682),(1448,1121515068766748853),(1449,41377109994087445669221092327994007752),(1450,1103507267192979656),(1451,136902151209143),(1452,1026942225639629000),(1453,114363102503110),(1454,111611101692043),(1455,113812742332555),(1456,130305081344173),(1457,132505111371949),(1458,1085497268072095913),(1459,1026942225236975816),(1460,7379494858986439647366),(1461,1040445326933213319),(1462,38690238458686994794741848),(1463,1040455772629557383),(1464,1044962121035997319),(1465,14564352146),(1466,1040450275608486035),(1467,1040449725315375251),(1468,74962256293719262833090758),(1469,100067437764751),(1470,936862535436583047),(1471,819751349247926335),(1472,616566985499189437668005634253),(1473,4243161012903637934105),(1474,125359091253455),(1475,1121521666105155791),(1476,100615985512595),(1477,1121523865061171369),(1478,1121517817747218616),(1479,16443449524),(1480,1121523865128206516),(1481,1121523863249158325),(1482,100615985504398),(1483,62871780283656247843012638),(1484,1117024664621359281),(1485,2535600817311215543840439949131810),(1486,8596759261230744076336),(1487,972895730300936330),(1488,972895730904776839),(1489,4612231017210392829981),(1490,69520060742900351029821599),(1491,6309281903255759478798),(1492,932356186829086859),(1493,9150404751430072582169),(1494,94018647244934),(1495,4612230989720387452953),(1496,869290946491195534),(1497,2535600816102142132265419658395682),(1498,38689795484596856615723040),(1499,4612230989720588820512),(1500,125359158263965),(1501,1026939476256555165),(1502,14765645969),(1503,132505044336782),(1504,8486322025257252274310),(1505,927841586246377526),(1506,4611978784841914384401),(1507,1085463728604979342),(1508,106115490029721),(1509,1121528813870416089),(1510,106115020071065),(1511,132505111232683),(1512,4722897969754390618159),(1513,1026940022589431953),(1514,106115221594269),(1515,7674741834561635860620),(1516,128106460790951),(1517,8597119583838369095820),(1518,614091105752709613889171071176),(1519,66498447057536491931697290),(1520,68915560944106289157628051),(1521,396364600662548502),(1522,869296444452053046),(1523,6161707950666083065870),(1524,1085481323207401670),(1525,5030631862444163001636653388840990),(1526,68915892971992665942253714),(1527,828762947891355783),(1528,596756620066319953411897024646),(1529,1085495068847669424),(1530,38688024583653881769361433),(1531,968389931650171026),(1532,968387729405657223),(1533,98416425255046),(1534,4612194960923368357905),(1535,1040432681274695830),(1536,788210208669253766),(1537,8412526042313250930856),(1538,106115154436265),(1539,118208171458695),(1540,3505174138770073788433),(1541,12886392895),(1542,118208171581587),(1543,8523422701530539262156),(1544,48060409819999336426815512),(1545,1040455773166624934),(1546,8523422700980582056135),(1547,8486326528305781686406),(1548,648580472641036335),(1549,15369437304),(1550,125908511481958),(1551,98967590600762),(1552,6530723931569323991072),(1553,136905573990457),(1554,824241204979949703),(1555,8486326528305781686415),(1556,127008760782983),(1557,972895729025728659),(1558,995413729444282515),(1559,824246153117778006),(1560,963870386017198219),(1561,6752224487990373728342),(1562,963870935705796703),(1563,4464634545523806363673),(1564,828762947891486858),(1565,851281496925184150),(1566,1026942225102790813),(1567,1026942225572552861),(1568,819754099772031039),(1569,8121131098),(1570,12214329375),(1571,968374537145409671),(1572,96217938968711),(1573,96217938993287),(1574,4353954082180255375410),(1575,114912791191690),(1576,38690238458685343916318749),(1577,14832787602),(1578,810742502202261534),(1579,4665345436582389248897242509017118),(1580,51133398073373),(1581,864790096045736000),(1582,7084337941660231131200),(1583,815247750492995727),(1584,96218878623886),(1585,4353954082180725170263),(1586,8892118868581690892434),(1587,16443400371),(1588,47757292804274451101499421),(1589,532376483878158579748387938450),(1591,1117019159747502185),(1592,132502896615566),(1593,100615985512601),(1594,69823103782471361639809159),(1595,69823804974949734867583110),(1596,100617327730835),(1597,101716571013289),(1598,118209782210702),(1599,4361238061868040971532107659731082),(1600,9187505475537685807239),(1601,824254950485901447),(1602,8412683687543608770707),(1603,4665486585323208845665267998572607),(1604,75264635363083714307678375),(1605,1117025214175510701),(1606,106114684657835),(1607,7932924197847889485967),(1608,79172958330896),(1609,68727597867098),(1610,8006463455270622101560),(1611,14497251484),(1613,8855410050012246818960),(1615,14832705692),(1616,1646748),(1617,136902151110825),(1618,761945),(1619,65289927304997658451706002),(1620,1040428282691043463),(1621,125358554357905),(1622,96768768532615),(1623,129757808771242),(1624,9187577558973266985127),(1625,4722875446807511826479),(1626,34760085716187645504610333),(1627,4353949569234779168818),(1628,7637780809464317075622),(1629,16443441308),(1630,69521204589671502350762184),(1631,995365894782615612),(1632,4722897969754390642735),(1633,1085497817962438868),(1634,96768768655499),(1635,1116976276444995642),(1636,576949579437753854169768378502),(1637,72543260834744847966658703),(1638,1080981022584717456),(1639,1117024664621293736),(1641,16443580632),(1642,96217939026059),(1643,1103483076057931942),(1644,972895727415115923),(1645,8597218685024632193230),(1646,69520023853918002529812648),(1647,132506453614745),(1648,101167352152230),(1649,614091105678746976315996758189),(1650,1085482419764977679),(1651,9187347845151808798750),(1652,86869539741726),(1653,136902151209113),(1654,69520208325863988520140968),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,1026941675883913423),(1658,125358755676364),(1659,68916594078870756385980584),(1660,4611965274043233591325),(1661,716156463526002742),(1662,14832787611),(1663,4612231017211601076286),(1664,563013731270271005),(1665,409875400350056474),(1666,4612217503662865915963),(1667,824254949143756935),(1668,16175112368),(1669,96768768712870),(1670,136902151168176),(1671,1035941172315086919),(1672,31905183973506023001715855303006347328),(1673,914280757974417434),(1674,62871780211568413543907354),(1675,792729752087707787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396633,get4 s2396633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c5668925172d 0x1ba44fe86eb07a6 0x2264137867b082a 0xd241a6840f00d6) (w 0x2faa035c34b01e2 0x18fc29f883900ae 0x44c1c8839b08f2 0x9a42bd8349069a)) (q (w 0xe1c1a580f11132 0xf4c23986ea87a7 0x18142058409070e 0x3bc0b5834d0c16) (w 0xb0a1e9c34b159a 0x90449288a9851e 0x98c62a82ed07a6 0xd34078834b04d2))) (q (q (w 0xb121e9c8990692 0x242a4fec5e50546 0xb140e382a31962 0xbb45ff857b0592) (w 0x3c4134826318aa 0xd241a58899069a 0x242e1e9840b070e 0x242c120852d1249)) (q (w 0x98c62a82ed07a6 0xd34078834b04d2 0x1be21e9c8990692 0x14b629185250bca) (w 0xa3c31f8b2513ad 0x23bc16183870052 0x182c30481d917fe 0x9a41318c5505da)))) (q (q (q (w 0xd241a680f10696 0xab41b3490b9132 0x242c379852d124b 0x98c62a82ed00d6) (w 0xd24078834b04d2 0x22641a683d30dd2 0x18242ff85870a46 0xf4e078806b049e)) (q (w 0xa1c37b89430b49 0x76455482c309de 0x98c62a82ed0c0a 0x9a42bd8349069a) (w 0x14b644c80f10696 0x17fc29689f10de5 0x3c4035824f0c12 0xd9a296c34d0df2))) (q (q (w 0x15ec29683d30712 0x9a41318c5505da 0xd241a680f10696 0x14943f743899132) (w 0x4c60043d38fc6 0x9a457580110a5b 0x1ac2d7490b84c6 0x4400986528b5f)) (q (w 0x275e134826315d6 0x2c963e7878705da 0x19b25cbc2ed0025 0x1f6c00680110026) (w 0x98c17682f717d7 0x75c6304c6d83f2 0xd2c62e834910ee 0x62264cc3890682))))) (q (q (q (q (w 0x32641158caf00aa 0xd2c1118c5d11ea 0x7e41a482f118b6 0x1b741a0838901e2) (w 0x88c1c4834b18ba 0x7e41a482f118b6 0x148236ec0f10682 0x26d436e4c7798ee)) (q (w 0x2b6264cc3890692 0x344a56cc38b1202 0x1e041a08caf1202 0x9040ec81890286) (w 0x8ac36e810f1932 0x1dfc1788c5b0446 0x3dc0fc8c6d0f1a 0xd2c07883490682))) (q (q (w 0x43c58946dd8712 0x241ea861c9627 0x1d1c58988c098db 0x15aa64cc0970caa) (w 0x32bc4e28c9d8456 0x25c00487ff07aa 0x3c41a4877d1932 0xd041c4857b0696)) (q (w 0x26c46338c888fff 0x46416282c903ae 0xe242bd834b0692 0x334456c877e99a3) (w 0x181428287ff07e2 0x30e23ffc34102d6 0x1ffc3c381d91316 0xe241a583490682)))) (q (q (q (w 0x2b6608781888fff 0x1e32668c00b0ca9 0x1ffe36e83410ffe 0x1f6c5f0cbe10ca9) (w 0x344c4908be09a27 0x98c36e83890692 0x3c41a587ff04d2 0x249649285e497c3)) (q (w 0x93c30485ff173a 0x98c490801100d6 0x1b74078826917c2 0x1fba5cec34b0ffe) (w 0x1fcc2658aa5087a 0x1b745ea86d90296 0xd2408c87bd0f96 0x2e743ed80110712))) (q (q (w 0x1ffc1348be104c6 0x61a36ec0f10696 0x2f841c487ff8116 0xd2a36ec6dd0696) (w 0x1c6a552c3890ffe 0x764165851b09fa 0x16bc2918525164a 0x98c36e83490682)) (q (w 0x2e76078834b04d2 0x19541208b130311 0xe241a48b9d0592 0x61a5cec0f10696) (w 0x2e7417682c90482 0x3c41c48349154a 0x27c43c34aa58696 0x18242ff8bff173b)))))) (q (q (q (q (q (w 0x3c412783490682 0x1b74552806b0696 0xb2c0ec878697c3 0xc4c2d7829d0a4a) (w 0x2a945f084f103f2 0xd2c07883490682 0x21da552c6dd0ba2 0x2a9408781151316)) (q (w 0xd041a583490712 0x2f840ec8b9c97c3 0x93c1a086090bfe 0x1b74035834b01e2) (w 0x10ec3e24b9d8692 0x149438c87971766 0x11c414a85d118de 0x161429287cf1216))) (q (q (w 0x182430285ff0b0e 0x1ac127816b0c16 0x9045ce80ef0dba 0xd241a580f103b2) (w 0x27c43db4719954a 0x18242ff81d90e32 0x46436e806b049e 0xd2c1c48349154a)) (q (w 0x16b43df406b81e2 0xa7c1b347198f76 0x9a413187cf0022 0x3c459282c3173a) (w 0x454329806b0682 0xe241a58aa5021e 0x1b742d785250692 0x2aa44c581ae8b5f)))) (q (q (q (w 0x2e74134806b0b5e 0x1744552810f022a 0xd242bd83890dba 0x262a035c34b01e2) (w 0xbb4575438983b2 0x9c43e9865b0caa 0x16bc5cb8c388b5f 0x98c13487d30712)) (q (w 0x6da1c4c1d904e2 0xbc41658741021e 0x316c1a48c39053a 0x1ac3c4826d04ce) (w 0x16be1a080f10696 0xd240ec83891316 0xe26035834b01e2 0x1dfc1c5816b17c5))) (q (q (w 0xe243c38349106e 0x3bc0c446558682 0xd2c5f8877d0caa 0x20dc1c4806b0f12) (w 0x1df232ac3410692 0x182c30283d5149e 0xd2441b877f02d6 0xe243c3818901de)) (q (w 0x108c3c446dd8682 0x1d1a3a0c06b0682 0xd2432a81890dba 0x3dc16246558696) (w 0x1dfc4808d028dbb 0xf1c14787810dba 0x28fc4e28c010e8e 0x316c1a4877d0e82))))) (q (q (q (q (w 0x1ac3c4826d04ce 0x50c1a080f10696 0x18145a646dd8caa 0xe2c3c5874182d6) (w 0xd24643877f0f02 0xfc41a083890f0e 0xdec1d249f18dba 0xd24226844b18d6)) (q (w 0xe2c3a0444d8696 0x1d044d8877e8e83 0x9343c0878b089a 0xd2c4f8800f00a6) (w 0x19541a083890f0e 0x1b7468886dd07e2 0xd240b5860b0c0a 0x11361a083890f0e))) (q (q (w 0x904087828f0595 0x316c1a4844d18ba 0x1ac3c4826d04ce 0xd061a080f10696) (w 0xd0400481d70b5d 0x32621a0c34b0692 0x1f4c04b890b05da 0x3c41a5806b04e2)) (q (w 0x1872226c3410692 0x1134004805518fa 0xd241a580970712 0x11361a58097030a) (w 0x9122d7c6310695 0x43c122c013051e 0x61404882410cb6 0x9a413183490b5e)))) (q (q (q (w 0xd2c1a082710fa6 0x196a2d7c06b01e2 0x2441208181048a 0x9c43e9826904c6) (w 0x1fa41c58b4c848b 0x196c58687b90f8e 0xe243f0816b0c0a 0x1ac138844d0f52)) (q (w 0xd041a480f10696 0x91448582ed19a2 0xd0413887d30692 0x16bc03580f10696) (w 0x1ee2122c34b0ffe 0x9140778119149e 0x9c43f0844d0f52 0x182c30283890682))) (q (q (w 0xd2c078834902d6 0x25c444c416b80d6 0x3c41a5806b02d6 0x8404d406b869a) (w 0x1b8a078c24b198a 0xbdc443416b80d6 0xdac1b48c4510ca 0xf2122c2711a12)) (q (w 0x9140b54341878a 0xd2608682c4848b 0x1bb435e83cb0ded 0x91612288f08697) (w 0x1afa1a6c4d31341 0x11360a383898996 0x1f7a2d7c4891525 0x19563ed87d70b5a))))))) (q (q (q (q (q (q (w 0x19b443a85ad15c1 0x195400680110026 0x4400981ae8cab 0x2aa236ec4fd001a) (w 0x4c0d4474183b2 0x16ea432c0110fff 0x10543d545bb88b6 0x16b43f448878d2a)) (q (w 0x132c3e548998fda 0x132c3e449718db2 0x119457449f18dae 0x2a9604a8b6a949f) (w 0x57c06c80db005d 0x13431f402f82c2 0x121c1da89c081b3 0x148c4a049c18902))) (q (q (w 0x2d36249897a961b 0x17aa5b5c02317dd 0x47a1dec3bd0776 0x3625cbc4a1096a) (w 0xf2c37640d98042 0x96433d4b9d8666 0x2b562498ad497c3 0xb0a5f1c1130589)) (q (w 0x15c2044bef83b2 0x2e4441c404f809e 0x31ae5cd85f497e3 0x2e3e2f28b8f0bd5) (w 0x23b2643c3070a6e 0x33461b584e703f6 0x2ffa681c30506d5 0xbec36e4d118232)))) (q (q (q (w 0x2e9c6574d1385e2 0x21c35a867704b2 0x1ac4204899700de 0x1a8444186070c16) (w 0xfb426d869d138a 0x283c24f89a116b2 0x138c35886af13d2 0x136c3574ba78ba2)) (q (w 0x11645508a0e9a33 0x346e35881570ffa 0x2344d08b750d3d 0xe6c441840b07c6) (w 0x1a7468d89290d62 0x270268cca0f1a32 0xf8c5b383d51822 0x12842754d1b8d62))) (q (q (w 0xe1268fca0f1a3b 0x304434f8c2d13d6 0x10142048391011a 0x136c34e801f0d62) (w 0x2e9c50788170d5e 0x26da1c8cd1f0d72 0xe441ea8d1b1822 0x1a74507801f102e)) (q (w 0x1ae45d386af09b6 0x14c0d443919a3e 0x61c0c289f7004e 0x1a8404b82490496) (w 0x14944e6824f04b2 0x299c26d86b90d3a 0x119433b86af141e 0x108c0ab84250d6a))))) (q (q (q (q (w 0x1acc1c8840f083e 0x34021c8c6b11a32 0xe444f449cd8b5a 0x11a408b8c108723) (w 0x44009869e941f 0x2e9e358800d0d62 0x3046009800d0355 0x4c008800d0e19)) (q (w 0x1ac18d4c2d8f4a 0x1cbe035872e9a03 0x5143674d19862a 0x1ac1a787489a37) (w 0x346e0a68d1a9a3f 0x295a690cd091805 0x1d43d549cf939e 0x34962e687e29a47))) (q (q (w 0x349e07d80f30d59 0x34a60e685cd0a1d 0x34ae14585c90569 0x5f40bb804b00d9) (w 0x1ac2e489609a5b 0x258603589609a5f 0x34c60a5814d0d79 0x34ce26c84db0dd1)) (q (w 0x1a9437180f50ed1 0x1a8c07a87509a6b 0x4400a4d379a4e 0x4c00686529a73) (w 0x258269dc7cf0022 0x4c5704d3d839a 0x34fe2498b8295c3 0x1642676cced14d5)))) (q (q (q (w 0x3ec15c4d418a8e 0x351603583189a87 0x318a6a3c5371715 0x1e44884d4989de) (w 0xec429549118aee 0x352e12a890c8a57 0x5aa401c43d1005 0x18ec3374d4d868e)) (q (w 0xa3614c828d0b6a 0x16d62e485cf0f75 0x12d42f38cd30bd5 0xefc056803a8c77) (w 0x60c063813b015b 0x178a6a7c0fd030e 0x1e22281c50309fe 0xd623fbc98f0fee))) (q (q (w 0x28ca4c7c6711326 0x128c3da86cd09a6 0x1acc0c986f29aa3 0x355613783689aa7) (w 0x20926abc06b0ecd 0x9d41b44825810a 0xe2c2b983f89ab3 0x27260df89c89ab7)) (q (w 0x2df60ab809316f9 0x34aa00bc017024d 0x357603587511a6e 0x1ee41c283a918d5) (w 0x2f7c51784c509a2 0x218c10980c5010a 0x60c0c280211862 0x156c38787b50f26)))))) (q (q (q (q (q (w 0xe120f3c60f03ce 0x1ed44f187091692 0x31ae04b81869693 0x243c3064d5f820a) (w 0x312c0a98862921f 0x29fe0ed8a7e9ac3 0xb4616c82d10c45 0x22da16cc3c70ce5)) (q (w 0x1c6449c4d6382a2 0x2140c24d658f76 0x35a60a687b09acf 0x9226b5c2110491) (w 0x30a463b4d6d811e 0x35be39187be9853 0x2a026b8c15313c9 0x93c3914a8180d6))) (q (q (w 0x35d6035860c9ae7 0x179a6bbc52f0bc9 0x1ac1ad4d79896a 0x35f619386131af7) (w 0x1ee2332c62b0cc9 0x10d42cb4d7f901e 0x360e2ad868b1b03 0x108c52c837b1691)) (q (w 0x361e21a85989b0b 0x2f4c6c4c42509d5 0x139c2688caa97a7 0x28cc6c6c4eb1b17) (w 0x1a2c3668d8f9462 0x364e6b48d449b23 0x1ed40ca818f1b21 0xac615883189b23)))) (q (q (q (w 0x36460c98d910d59 0x1eec1458d930dd5 0x1da43bf83270ea2 0x1ab46b186cc9b27) (w 0x1a2c431819d0336 0x365604280910116 0x35f26cbc05310c5 0x18ec3564d9985ae)) (q (w 0xb344508d9b85aa 0x184c3a8835b1b3b 0x32b46cb4d9f8efe 0x19c26cbc0cb0492) (w 0x6146cb824f1b3a 0x1ac6cf8d95030e 0x36763bf83270ea2 0x66c3568d610d99))) (q (q (w 0x61c0c280cb033a 0x36743b44d619b2a 0xcdc3884d939b26 0xcdc18287109b3b) (w 0x367e5e6836906d6 0x91a6d0c2a71a59 0x328c6ce4da3838e 0x35126d2c369133e)) (q (w 0x5343a88da78516 0x98c3884da98ed2 0x36ae6cf8bcd04d2 0x1ec26cec3351b39) (w 0x36a63dd86eb1b52 0x1b346d58ac31ab9 0x1bac6d4831f065a 0x368a6aec7690f76))))) (q (q (q (q (w 0xb3449d82b3044a 0x364a159c36906d6 0x1ac1594d5d9aba 0x36a61028d009b47) (w 0x56455981c71315 0x217c0c380ef01fa 0x1e8404b8769179a 0x14842a9824c90bf)) (q (w 0x61c0908029004e 0x1e8404b885f13ee 0x35742b6856f0f6e 0x98c38882710f72) (w 0xa2c2da8d9304d2 0x217e3b487510f76 0x71c559c0ef1565 0xe145be89ee9b5b))) (q (q (w 0x34b409084d10c1a 0xa9c62f89ed030e 0x36745ea80e50602 0x351262fc7110f6a) (w 0x36be3668a07065a 0x317c6d74db1979a 0x16d4145885f1b62 0x1ee438886110f76)) (q (w 0x9c4134826f04c6 0x364c3b4875100d6 0x79c2fb485f9aba 0x1b40628175098a) (w 0x218c0a889ed0306 0x1ef404280910c1e 0x31ec1008cc50496 0x367419b81f3060e)))) (q (q (q (w 0x79e1b4831f06d6 0x1da43dd828b1b45 0xaca62fc5b51b3e 0x16d462f828b03ce) (w 0x1d44035885f0f76 0x79e6ae8d930ed2 0x28ca159ccab09d5 0x9cc6cb485f8832)) (q (w 0x35840c281870d16 0x1ac67c4c5f9b2a 0xf141df859899f3 0x4e400e8944878b) (w 0x7615282ab027a 0x16da0fbc02303ed 0x1fd458a445188a2 0x5f6231817c8b6f))) (q (q (w 0x139c27484ad1955 0x364e13088689abb 0x1efa158c2b106b5 0x95c39141e783ce) (w 0x184c0358b0e9b2f 0x15145284da3864e 0x1e84211873f1546 0x15dc3dc87b711aa)) (q (w 0x1cdc3da85710aea 0x32fe65f84e894a3 0x10d454f888d09d5 0x9543dc868b1b5f) (w 0x19c43da824f04ae 0x79c3df877f0e6e 0xe12450c8a10ed2 0x36c62cb892307da)))))))) (q (q (q (q (q (q (q (w 0x366e33882cd1b35 0xfbc6d9cbdb0b35 0x13a44de84b507da 0x1ee4345843509d6) (w 0x1ed4127825704aa 0x1dfc4508d9b1b6b 0x1efc0f387370ea2 0x18044b048a18ed2)) (q (w 0x1ac18b4d9b846e 0x350451e851c862f 0x2d2413f85310726 0x35442698db10972) (w 0x1b3454f84eb09d2 0x108c2ba87b70f6a 0x15c43dc85770f42 0x5146d34b498e6e))) (q (q (w 0x1efc5a4832d1a83 0x1d4452887bb0dd6 0x223654f888c9693 0x35d26dbcceb1a6d) (w 0x16d43df860f10de 0x36dc561896e9b73 0xc6418f875100d6 0xa2c2da806b1ad2)) (q (w 0x1d446dc87bd0f76 0x369a18cc6eb1692 0xc643b4496f865a 0xd9a18cc8a103ce) (w 0x36743888b498602 0x35a66d2827d04ee 0x3bc11e8ac7056d 0x2b1e0c2818300de)))) (q (q (q (w 0x13aa129c2531735 0x134c0ab8b9b937a 0x134c4de4da589a2 0x35d26dbc4e909d6) (w 0x2acc0c34db98aea 0x108c44688589567 0x1a2c12782590f72 0x2acc0378087047a)) (q (w 0x1ac3da8db913de 0x16d4446c1cd0aea 0x2ace3a887bb0516 0x1e8421185e909d1) (w 0x1eec2b885770f72 0x16d4035860d0f7e 0x2b1a6dcc7bf0c1e 0x36e46a286070286))) (q (q (w 0x1eec14585b500d6 0x53e0a787b0958f 0x187c32e81c5155d 0x1e4c18b8207029e) (w 0x1eec6d3828b0e1e 0x1d445598ac70396 0x1ef438c87bf0c1e 0xc7c5618960829f)) (q (w 0x35920e5c7bb0b6a 0x188c32f85b5038a 0x2b0c69e81cb0392 0x53c18f832b0652) (w 0x1efc38787b30f7a 0x53e3a887bb0b6a 0x35146b48a070ed1 0x1efc44686110f72))))) (q (q (q (q (w 0x1d443dd828b0b6a 0xc643b48737029e 0x1b320e5c1e71142 0x27bc5248da514aa) (w 0x1ac3da87b11aea 0x16d40a78a510516 0x1efc45083190f76 0x79c39b87510ed2)) (q (w 0x187e59a84e6840f 0x18443dc88d50e7e 0x1efc3da81cb040e 0xc643b48737029e) (w 0x16120e5c1e71142 0x71430885a50bde 0x18bc3da8db7081e 0x25840e681c90c42))) (q (q (w 0x93c1668d690f72 0xca41b483670d9a 0x72c18f832d0656 0x16d4145814f14a2) (w 0x1efc45083190f76 0x1d443b4870f0f66 0x16a20a7c1e70e6e 0x19bc0e285a508a2)) (q (w 0x72631086230c5e 0x13a20e5ca2312f9 0x34dc37541e7886a 0xc6622f8db0840f) (w 0x1662194c2770f71 0x15dc6ba44518846 0x18be1848d788bdf 0x1082337c31f1b4d)))) (q (q (q (w 0x15a4597470f864e 0x2fea2b4c5970b32 0x2ffc1618cc5195a 0x2474682475183b2) (w 0xa8c546488d8f6e 0x1ac50f48a19962 0x25862de87ba91ab 0x25f2503c20114f5)) (q (w 0x10cc2cc4a518866 0x149465944338a62 0x216253dc7bd0f6e 0x28a417386ad1466) (w 0x1ac3da8423150a 0x2abe3bf8769064e 0xb0a559c06b101d 0x243a561c29f054a))) (q (q (w 0x1efc309806b155e 0x2a4a557c77f0ed2 0x35fa563c421194a 0x1efc309806b155e) (w 0x20ac3db877f0ed2 0xb343a84aaf8f7a 0x1ac391835b049e 0x1da2597c3270c26)) (q (w 0x2aba69ec77f0e46 0x1dfc3b487bf165e 0x357c4f74aaf829e 0xd6c17386ad10de) (w 0x1da4193861300d6 0x1efc0a787bd0efe 0xb9c4a84aaf955e 0x2abe557873692a3)))))) (q (q (q (q (q (w 0x17ca6afc3271a01 0x1c8c12782551b06 0x184c38c8d970f72 0x1dfc3b487bf064e) (w 0x3612557caaf0f7a 0x108c54285970a96 0x1efc309806b121e 0x35bc12787b7123a)) (q (w 0x1efc59787690efe 0x243e0a7877f0ed2 0x184c035891d101d 0x359459787b69acb) (w 0x1da43df890f0f72 0x3262487c14f0efe 0x184c0358c6d161e 0x25c3bf87bf064e))) (q (q (w 0x53c487886f13de 0x261469e4b2f8ed2 0x27bc04b8b2f03b2 0x53c3df890f10de) (w 0x1efc6da8722921f 0x1cdc557877f0ed2 0x744670490f921e 0x2abe4de84e6930b)) (q (w 0x1eea597c4e90856 0xc9c3de8c998842 0x13a426287690f7e 0x26f269ec77f0846) (w 0x108c2748d3d1702 0x1ab25c0c7b510b2 0x1a2c2568d3d833a 0x1ed40f384e7162a)))) (q (q (q (w 0x364462f86ea9acb 0x1da41938c9898bf 0x22343b44c998efe 0x14bc39f8b36911b) (w 0x35943df87b5111a 0x243c62f87370aee 0x22365c087a10efe 0x2e0626889e31b6d)) (q (w 0x131464c888d0f79 0x1dfc3df890f1aca 0x54c0cc86cc911b 0x6146ae8c2f0d5a) (w 0x35846ca868b030e 0x317e6c886eb0f6a 0x2a2c0a98b2b10c5 0x66c35686cd10ba))) (q (q (w 0x364437582af033a 0x35860a7877f121e 0x1a2c6ae8baf0d59 0x1ed43de8a7b1ac2) (w 0x103c3df86190ed2 0x243c62f873709d2 0x22343dc814f0efe 0x12d469e868a94f7)) (q (w 0x29ec27387b5165e 0x1cdc12b877f121e 0x243c3bf814f18be 0x3262446c88d0f72) (w 0xbf431d4a7b898a 0x13446558db6975f 0x6740cc868b0d9a 0x317e3da8baf0d5a))))) (q (q (q (q (w 0x223462f8a7b0f79 0x1efc487877f029e 0x4be09780b6911b 0x1ed4519841913dd) (w 0x27ba53dc4e709d2 0x1ab40ce868b084a 0x1b3253dc4e914f6 0x218c3458a8b0336)) (q (w 0x61c4ae804d010e 0x1bac157810510ba 0x206a62fc9ef1b22 0x134453c816917ae) (w 0x1b342128d89010e 0x1ab40ce81990d16 0x1bac53d89ef18be 0x53c3da888d1b22))) (q (q (w 0xb020b4c90f0efe 0x7614f81bb003a 0x1c42160c4610b25 0xbb41798d9d1ab2) (w 0x3672230c14f02d2 0x11841b3836b04f6 0x9c4535446182d2 0x1b6a446c2f70a5e)) (q (w 0xd6a487c6d70b5a 0xb5c3614a7b85ae 0x17042e387ee97af 0x32661c3851e98bf) (w 0x34f61b6837108e9 0x25226b0c25510a1 0x359621e89498912 0x21226b4c5cf0e4d)))) (q (q (q (w 0x9326b7c22f044e 0x15d43d34d7f812a 0x1f3a6c2c5771b07 0x13fc3d28a7d0ae6) (w 0x360a6c8c4fd06fa 0x922520c60d1482 0x2eac3514d8384ca 0x266c3534bab92ae)) (q (w 0x71c64c499b92ae 0x34dc07c869c9b2b 0x28d43f64db188d2 0x30460088c109b6b) (w 0x25a26dcc0fb12f5 0xb5c39349698aea 0x193632681ce9b77 0x2b826dec2d71041))) (q (q (w 0x15c43d44ae18fae 0xb5c3404dbf8aee 0x6a41614dc18d2e 0x1df403a86849b87) (w 0x371e19988509b8b 0x1fb26e4c4c502f5 0x1be26e5c6d50666 0x21a253dc6e114f6)) (q (w 0x8d60a6831b046a 0x338218dc6011899 0xc9c11a486983aa 0x13dc2ec42358c1a) (w 0x14bc2f54c4d89f6 0x1ec407d87529b9b 0x8de11b82b69b9f 0x42404181dd18e9))))))) (q (q (q (q (q (q (w 0x4c69c4c75806a 0x2c0ad4d39801a 0x5343a44dd18012 0x370e0d68dc29ba7) (w 0x1eaa6eac2cd06b1 0x12244bd4dd78b7a 0x36f630b8dbc9bb3 0x32ca6ddc5c11b75)) (q (w 0x184c11a4bb39766 0x25843de4235868e 0x119c09d496198be 0x2f5c36c4c5f88be) (w 0x2b8c16b8bea97af 0x34009866a9bb7 0x171c3f14ddd8022 0xd7248ec91d0f6e))) (q (q (w 0x16fc3794ddf868a 0x4c32d4de18df2 0x29f26f1c011001a 0x25ec3c04a7d89de) (w 0x379e11785929bcb 0x19626f4c2231821 0x3400880130b92 0x17243704deb95c6)) (q (w 0x17143ac4ded8dee 0x34943ae4def8b92 0xc244274d259bde 0x1dcc4478776909f) (w 0x2f8437a488f8ee2 0x6ec0df828297c3 0x306660c87729be3 0x196a68fcd1f1a31)))) (q (q (q (w 0x114c1464df38ae2 0x27542cf85f50182 0xcb40c6815f14aa 0x9ec1768bea8183) (w 0x57e1b4836704ea 0x4c008800d0e29 0x378e3e98de29beb 0x34e26fac7c31be9)) (q (w 0x9fc6f14d398d1e 0xbcc4354df784ea 0x37e667f8ae090d7 0x17d26fdcac319c1) (w 0x1c663df87bd0e32 0x5cc0bc846701d5 0xb140ee811e82f3 0x1c6a6feca6b0586))) (q (q (w 0x9d41b14dff9836 0x380e479860c9c03 0x1f32700c3371c01 0x24c2702c779029a) (w 0x24c67008367066a 0xf41dc83c30909 0x44c08d81ae8773 0x381e03f89ba9c03)) (q (w 0x37e63958df917d5 0x38262de85bf0fc5 0x1a5a705c5c50fdd 0x383e34a8e0d8b7a) (w 0x384617b89fd17e1 0x144c05a80510ab1 0x18c10785670b26 0x83e13f8d090022))))) (q (q (q (q (w 0x10b41c788970709 0x4c2b385970b26 0x10cc1dc820f0352 0x9fc68482ed03ba) (w 0x1fb467f87e8841f 0x2de458c88148773 0x2056282839b183a 0x225e59481dd0dfd)) (q (w 0x1f92434c1bb10d1 0x1faa5bcce091c16 0x2de430643b98772 0x382e17988689c13) (w 0x1fa4709c5bd0fd5 0x375e6eb87ac9c2b 0x2bfa70bc5c50fc1 0x38661cd8aa108b6))) (q (q (w 0x1ffa70dc39b0909 0x206a3ffc011001a 0xcdc6f14e1d8736 0x8ac1414e1f979a) (w 0x388e2b88a1e9c43 0x287c3f84e2595c2 0x38a64b08e029c4f 0x161250dc0ff1435)) (q (w 0x14bc41c4bb39766 0x1f2c0a280c09c57 0x1fcc3bb86970db2 0x2ece2b88bb28183) (w 0x120409e845d0541 0x3382150c10d0692 0x29aa546c921151a 0x1b446ee4cdd99ba)))) (q (q (q (w 0x38b62df87ce9bbb 0x307a717c3d51b85 0x54c4534e319aea 0x259e4b382129c67) (w 0x38d66e181dd1871 0x2b725aec07b16b9 0xf2c3b54e37822a 0x323c63e4e398d8a)) (q (w 0x9dc6f38368991f 0x2745bb86fe9bcf 0x245c4da4b77809a 0xefc01e4e3b8016) (w 0x2aa271ec0b50172 0x38fe08782bf035e 0x21d4720c06b19fd 0x21d632c866d10f2))) (q (q (w 0x1b643f7859f0f95 0x2382721c7770fe6 0x2ddc0c34e45866e 0x21d25bbc1190306) (w 0x1ac6fc48759be6 0x5e46df8337183e 0x54c0c28049011a 0x61a6f9ca8b10ea)) (q (w 0x37e608c8e3b184e 0x1eb2723c10f0369 0x1a52724c69700ea 0x80c1a04d239a46) (w 0x2b600c80ac8407 0x3621a0c2330fed 0x41c50740d98302 0x283e1578db08fef)))))) (q (q (q (q (q (w 0xc726d8c27b1bed 0x1ac52a431d80d6 0x275e3e789d694ab 0x15f226ec4dd1ab5) (w 0xe0459d457d80d6 0x27f617889fc9677 0x24ba072c1bf01c9 0x6ec643492f8b82)) (q (w 0x33461828cd0990f 0x2232410c6191041 0x342448c488d8a76 0x2cfe1be8b3e9233) (w 0xaea61dc2a51875 0x115c64d42bb89ee 0x199e27c86669937 0x353a4c7c06b131d))) (q (q (w 0x13e43324d4f8016 0x76152801c89f3 0x3582332c34f12d1 0x6546a54969832a) (w 0x356e1a78dbc9a97 0xd626b0c1151c8d 0x7042b44dbd868a 0x37de2df85de8ad3)) (q (w 0x167a5f8c2f717e1 0xdec5be459f80d6 0x228649088a096fb 0xb0256bc4e115ad) (w 0x5ac53d42c19a12 0x2ece3078bb294f7 0x362017c197005d 0x182c68f40d98196)))) (q (q (q (w 0x337e1be8cde9a3f 0x2cfa695c06b1a55 0x173c4014b3f8776 0xc6668483189007) (w 0x391e08a810f0355 0x1ea43d3897f1525 0x393604681ac9c97 0x2bf657e802517ed)) (q (w 0x26b240ec27b1039 0x61c6fc8c2705e6 0x2dac37f4bf78232 0x60c0c3804d135a) (w 0x87418b4df98232 0x2e0e5c187c69c9f 0x1af44a18c690dc5 0xe243694c698df6))) (q (q (w 0x247e48f87c50fce 0x28f4728c5510a41 0x1aba384c4230e12 0x132c38c4a3d928e) (w 0x1b343b487b1065a 0xcb45124e538f7e 0x38d64d68e349cab 0x1fa424983d30bbd)) (q (w 0x2a7c25c4e578fde 0x10dc72dc4eb1cb3 0x1f3272fc9ed1cbb 0x1084730c6bb169a) (w 0xba46f886629cc7 0x3062331c23306d6 0x5640c24c199c82 0xf541ff8e3b1ccb))))) (q (q (q (q (w 0xa0c1118e3b8ab2 0x24ec1128e3a9ccf 0x10dc2018e6706d2 0x2bec4f68ca11cb6) (w 0x2b9c0da4e3b85e6 0x5e40a9855907ae 0xa0c71082290446 0x33fc3954e2186d2)) (q (w 0xcdc60f8beb00d6 0x27b471d8a8b1c42 0x8cc40284f315f6 0x388633182ed05e6) (w 0x1eea71dccc70ed1 0xb3471086b71cae 0x8cc57d89610cc6 0x388643482e88cc7))) (q (q (w 0x3584650808d1cb9 0x27b40c2818302f2 0x5e61b4822905da 0x124c6638a3d0d35) (w 0x35862d685dd147b 0x2f443bb4e579cc2 0x3bc72b8e5d8fd6 0x54c72bc04d030e)) (q (w 0x399e5958875059a 0x399c3dc8bd10ed1 0xa0c57d896102f2 0x198c71082f306d2) (w 0x16b451e41798466 0x399e2cf87c6947b 0x15c4734c06b0479 0x35843f587771cd7)))) (q (q (q (w 0x1de44578e689cdb 0xcb41e548af849e 0x1da43d886cd1cd3 0x1bc4578e6d0f7a) (w 0x26d454589f7038e 0x25841b4824f02f2 0x388417682cd15f6 0x32820bcc6630466)) (q (w 0x23436e8e5f066e 0x60c15f8e3f1552 0x22be17682f3030a 0x1fca6b0cd611cb9) (w 0x395c0ac4e3f9cc2 0xf2c3664df39be6 0x1ef43d88d9d1caf 0x398618f8e5d8f7e))) (q (q (w 0x1de43f682591cd5 0x71c6b0806f0d32 0x37cc4da8a8b13ee 0x25840bc88af1cc2) (w 0xbcc1668b2b15f6 0x198c1198e2105da 0x1dd45e887e882f3 0x1c420bcc96102f2)) (q (w 0x2e9c32a8beb125e 0x61c055836a8cc7 0x2ae08282f51136 0x3372457c14b0db5) (w 0x38dc11989171586 0x24be0bc8367103a 0x2bee19f8d711c69 0x2f463b584cb0d89))))))))) (q (q (q (q (q (q (q (q (w 0x398e7318df39aea 0x1f2c4b88cb50eed 0x38fc73186d9196b 0x1fa271fc31f1cc2) (w 0x1c843f787f11766 0xe142278e3f0f36 0x3bc20784251b7e 0xa7c65082c51cb6)) (q (w 0x2bec0e1829517aa 0x27b440e8961125e 0x89c12781790156 0x38c2497c36706d6) (w 0x36c42b88afb92c2 0xfda6acc3691ab2 0x177c29383f90c7a 0x1fb43e687af0926))) (q (q (w 0x1ca43ee87f30d76 0x2fc1c2844f1ac2 0x1ec043840f10ea 0x328471e8a3900de) (w 0x2bec0e08a11045a 0xd844f68e3712c2 0xb341768d591cc2 0x5e4055881d125e)) (q (w 0x21c1168e3c8a4f 0x18f62b88dbf1bc6 0x18f42938d750ee9 0x24bc1768d5906c2) (w 0x5e471b881d0156 0x2ac01d417992c2 0x337c44d81870032 0x198a293c86b020a)))) (q (q (q (w 0xda416682ed04ee 0x149c31ec86b06ce 0x13404e466382f2 0x6a428e865290eb) (w 0x2df41e083b50022 0x21642118e5b06fa 0x287c2bb8575185a 0xcfc60f8a8b00d6)) (q (w 0x149c43586dd17d6 0x1902497c36b044e 0xf7c38987a30882 0x11c4239803f075a) (w 0x31342f9897b1a7a 0x12e422781b70bb2 0x43c21084c509ce 0xfe51e85ad01de))) (q (q (w 0x328401f88d50ef1 0x1b6465a87f2807f 0xc7c01f8c3a8883 0x2dac0c3403f8882) (w 0x251c3654473822a 0x1d9c3d1897f0973 0x15dc3d687af0c83 0x1ec201fc961007e)) (q (w 0xfc3df87bd1cae 0x2f546508e5b0846 0x11cc18f8527125e 0x1eaa01fc1790cc6) (w 0x328472d84230bde 0x1dd45708bd50bdf 0x25841b58227007e 0x198c0bc852710d6))))) (q (q (q (q (w 0x23566f98420807f 0x235435d8493130d 0x2bec722822f0882 0x1eb246ac31f12c2) (w 0x396c21188d10c82 0x3962320c57b1942 0x216421189239246 0x15dc3208e45185a)) (q (w 0x235618f8e5d11aa 0x1dd45708e450bdd 0xb34176836111aa 0x5e4293886b12c2) (w 0x31ba01fc03f0cc6 0x139a0bcc5df19fe 0x19e20bec4d102fa 0xbcc57d45ef8322))) (q (q (w 0x235601f8e288cc7 0x1fa435a8d3f0f8d 0x15c43f586f50f72 0x36c2497c03f11aa) (w 0xd9c1b586d5066a 0x1dcc434894705d2 0x1fac3f687c71132 0xbd446a8571100a)) (q (w 0x1a72497c233125e 0x62c36a4987946e 0xcd45f54a378dea 0x28cc2754a3d9422) (w 0x261c0c585ee989b 0x139c2568b148bdf 0x18f631e892e996b 0x31a637b887118d1)))) (q (q (q (w 0x10d413f892309d5 0xed400680989247 0x21642118e5b06fa 0x248c7228335185a) (w 0xfc119863d0c82 0x23542bb892f10d6 0x18f62118cbe8133 0x18f43b384b90f45)) (q (w 0x25ec3e644b98b5a 0x1224077831f0972 0x74084803b0282 0x89c19f82ab19be) (w 0x15dc1b38e5306d6 0x26417a8b1f10d6 0x2b0a25cc92f11aa 0xe1433e8b3b071e))) (q (q (w 0x50425684b90f56 0xaac00e81090076 0x2c7c435833f0386 0xd9c1b5822719be) (w 0x23542bb809905ea 0x18f461644b9925e 0xc7c5e6872b0caa 0x13a426280c08c7b)) (q (w 0x18f425c87ad0846 0xd9c1b58c69044e 0x15dc04c82f5163e 0x23cc497886b11aa) (w 0x2fc201fc2af007e 0x24c204cc1bb03fa 0xcfc670800d0026 0x32ac03289b28973)))))) (q (q (q (q (q (w 0x248443c863d95de 0xbdc2f384ab0bda 0x248431e8c2e8c83 0xbdc2f384ab0bda) (w 0x26b4320806b0b42 0x2b0c29a82c503ba 0xa7c53582ad0bca 0x248411382e90972)) (q (w 0xbdc1b5809916ae 0x2da2d0c03f0466 0x28741f7867d0146 0x37f40078aef1956) (w 0x17b42f282031242 0x28e17b85e70956 0x1964655873d13c9 0x36fc71781e48407))) (q (q (w 0x28c4d682030b42 0x77428a85350956 0x2b0c53585e50bce 0xba425c829f055a) (w 0x89c49082330bda 0xbdc1b5809916ae 0x22342f240a3807e 0x80e17b829f055a)) (q (w 0x80c5f8852f19b9 0x2d5c1b580990146 0xfe119803f05ee 0x28e0c388750305) (w 0x12e627589891471 0x1f122d0c1a918ed 0x1ea231ec6d30296 0x19063fc87e10ae6)))) (q (q (q (w 0x1ddc3f58ab30fc9 0x21d62d68c368ff3 0x5e62ef817907a5 0xf4e3db84930d65) (w 0x2b7a446c5ad0d75 0x1dd43b98771198e 0x235603587690ef2 0x1dd43b988750ee1)) (q (w 0x1ddc35287690ef2 0x1f8c48f87b68ed3 0x1b52407c80f0f6f 0x203c3f487ed1cce) (w 0x2e8c35d480f80d6 0x1c6243ac69b0d6e 0x124c3df86cd065a 0x103c27284c510ea))) (q (q (w 0x12242b685250b0e 0x1da44b0880e923f 0x5e42b687b6901f 0x1da63b4806b12c2) (w 0xea3dbc5730f5d 0x132c48743c5878a 0x17cc64985f70be6 0x248e2b68de2921f)) (q (w 0xd541768b2515f6 0xd9a497c26304d2 0x13f436e88e505da 0x24c613182690e82) (w 0x26262b687cf1805 0x396c27583b51575 0xb844a0840f1c96 0x1fb257dc9610a4a))))) (q (q (q (q (w 0x247c27387e90bd2 0x2bec648491f8912 0x399c3b94afb9526 0x2bec3f487ed0daa) (w 0x3464498824f04de 0x31b46004afb807e 0x2c7e320809713ee 0x1f9c3f18e410ee1)) (q (w 0x24bc2398b1f15f6 0x203c01f8d191262 0x11ce01f8d191262 0x131448f8cc70e31) (w 0x11cc1e9848909ce 0x24bc1b3831f049e 0x11ce01f8d191262 0x11cc3f784410f79))) (q (q (w 0x2fac32a8c368883 0x36744eb8ba71bc6 0x24bc1b38441066a 0x3464498826304d2) (w 0x2b7c3b94441807e 0x2d62239c7790eea 0x13a42758b4f0966 0xb844a0840f1c96)) (q (w 0x14942b68a931922 0x247e0478c6c901f 0x203c32d860d0c82 0x502239c47300d6) (w 0x1902407c4eb135e 0x1dc4035860d150e 0x122425684b308e6 0x7407f8109101e)))) (q (q (q (w 0x93c19f81c30556 0xd9c131826f04d2 0x2b1c570401d85ea 0x387c42989d70caa) (w 0x9a44b0801d066a 0xfc68c893104c6 0x110417a8367063e 0x1f945598a0a803b)) (q (w 0x1104091801d0fd6 0x25841aa82af1262 0xee200ec03f1a32 0x2e0c37a444182f2) (w 0x1fa43dc86b5012e 0x1104320856d12e6 0x124c43a444192c2 0x139c2628719198e))) (q (q (w 0xc7c46a84410912 0x25cc04b87688883 0x1f841e98cff0c82 0x235422087e70fc6) (w 0x26246f143d3867e 0x1fe2220c2f30cc6 0x2584220833707a6 0xda44cf803f1a32)) (q (w 0x741b582f5059a 0x7642a9824687a7 0xdac17983d30e82 0x7601f8d19003a) (w 0x3464138899f1a41 0x338c68c43d390d6 0xf4c0e0827706d2 0x378a00ec03f003a))))))) (q (q (q (q (q (q (w 0xd9c1348263066a 0xcdc44f403f86d6 0x11ce122860c8883 0x1a5a331ca370d69) (w 0x149469d47698322 0x2de46f186550bb6 0xa8625182a08ff3 0x214e67081f119b9)) (q (w 0x1be243ac0f711e1 0x1c6037807118fa 0x227e657823f0811 0x26e440b81131c5d) (w 0x1d9c44f83d11342 0x1dbc2c38941081e 0x156c12787710ada 0x17c43b987710a4a))) (q (q (w 0x9bc3418bd10b5a 0x7c419f829f14d6 0xd9c1b58dfb044e 0x382246ac01d0eea) (w 0x262646a892f80d6 0x1f124d7c4cb0be9 0x1f8c4ebc6d318a2 0x262646a89890ada)) (q (w 0x1b5419689af0f8d 0x23544c48899135f 0x1fb440887e691ab 0x204646a877900d6) (w 0xb343ba85ad111d 0x2046497881116f2 0x223e3f189d70ee1 0x15b444c89af0ee5)))) (q (q (q (w 0x1602408c811111e 0x14342ed8cb304a6 0x17a2129c5250a16 0x2acc3bc450b865a) (w 0x2de440887ed0fce 0x13ac20782528a1b 0x16fc4228489092e 0x125e0dd898484a7)) (q (w 0x2b8432a8ac71a75 0xcdc19a885304d2 0x14341b3836b063e 0x11041298d188b03) (w 0xb343b886a5183e 0x70458b838484a7 0x13ac27387f909a2 0x1ac0bc848913d6))) (q (q (w 0x742868b7904a6 0xbcc17a82ed059a 0x110469d41798b02 0xbcc0bc88050ada) (w 0x5e6286858105da 0xdac01f833510a5 0x1104544403f86ce 0xfc17682f31bc6)) (q (w 0x14340bc877300d6 0x9a4395403f96f2 0xdac19b833510a6 0x207c1b4417986ce) (w 0x1fe4244833709d6 0xb3417682f30bbe 0x1f9c637856d02f2 0x14345bc803f0fda))))) (q (q (q (q (w 0x134c57b848e807f 0x15b470441799342 0x1ddc03587eb0fca 0x174c4a0403f807e) (w 0x96419684cb0bea 0x375c3ba86d70f92 0x2b5a129c5bd1c1e 0x1fc43d786fb0b7a)) (q (w 0x389c1298cc08a1b 0x16062d685a484a7 0x174e70189111bad 0x204635b818b0dad) (w 0x20547178e071c01 0x174c1a586fa903f 0x30ec5f1881f1b7e 0xcfc0e381dd053e))) (q (q (w 0x89c7108d191bf6 0xd9c1b5831f049e 0xd2e01f801d1bf2 0x10ac65589a113b5) (w 0x207e1168a388ba7 0x147c33e82bf1395 0x214e282839b183a 0x150c42982530771)) (q (w 0x32842a142539942 0x37d2447cdbf10a6 0x2b8460f88d59cd2 0xfe43d5492f9bba) (w 0x1bc27384c50842 0x147c71e838708f2 0x103c2e982bf0236 0xda418f822d0972)))) (q (q (q (w 0xbb449781c104ea 0x214c71382f305ea 0x223c1298ca10a86 0xd2c1798d1910ea) (w 0x24ea129c03f003a 0xdac1b48247044a 0xfc12981d91262 0x60c0a986fe84a7)) (q (w 0xafe59581191516 0xd2e60c82590d29 0x15442028ccf10a5 0x303a23cc39b102a) (w 0x8a40be817913d6 0x13f436e833706d2 0xd2c11e41799552 0xbb417a8179038e))) (q (q (w 0x382c15f88f31c42 0x36fc47983b91a32 0x382c71084791122 0xfc12982bf1a32) (w 0x14343f6434b803a 0x382c71084790696 0xfc12982bf11e6 0x36c21a5cd19003a)) (q (w 0xd9c1b583351c4a 0x378a1dcca111c16 0xee41768ae11c46 0xafc479834b1422) (w 0x94c01f801d1c16 0x27ac60a42539a32 0x9a43a8434b890a 0x24c412343b985e6)))))) (q (q (q (q (q (w 0x7641dc87410aa6 0x94e129803f08f3 0x5e2286cb2b16ed 0x1c4721823d038e) (w 0x1a5c17682f504b2 0x382c3f585711c42 0xfc3a2877700d6 0x24ea038c253003a)) (q (w 0x174c1b08ca1103e 0x4646fc82bf0156 0x15f44ea40ab9c16 0xa820bcc06b0c1a) (w 0x5e436c42a185ea 0x1fbc3f585710fe6 0x2ac37c87cb0eee 0x7401f87db02be))) (q (q (w 0x1c40af8a3d04a6 0x94c3a2803f1c16 0x11ca01fc03f08f2 0xbb45ea407196f2) (w 0xcb42f489a48157 0x1af437886f70df6 0x1c401f415f8dc6 0x1352038c01d17ee)) (q (w 0x126427485411676 0x1e9c42c84231942 0x21ac03885750aee 0x5e668c801d007e) (w 0x94e1b3833519b9 0xbb469d857500e1 0x21ac0bc8e4504a6 0x18e2038c03f1a32)))) (q (q (q (w 0x27542fa85b10b66 0x33e43e484cb00ba 0x1b5c3ba86f7065a 0x1c2202ec7f10d6e) (w 0x83c4da41798736 0xbd4026850d112e 0x4646fc8183030e 0x16f4239420f9c16)) (q (w 0x17bc50f805c84a7 0x57c1508469055e 0x8c449d405d848a 0x10d41b58a390b2e) (w 0x57e581827f0866 0x1eac3b38e690d95 0x15dc0bc87a30f5e 0x382c150815f00ba))) (q (q (w 0xfc00e8071041e 0x307424c88e680bb 0x30b442c839b0846 0x1b7458082530aee) (w 0x17472280ab15c2 0x1c41078e0b0a0a 0x30202ec01d007e 0x131415782a102be)) (q (w 0xfc3ed801d134a 0x39140558bea8183 0xc5402e86f90182 0x1c4705820f048a) (w 0x1f9a00ec03f003a 0x2d841e9405d8f6e 0x9c41198c051232 0x300a038c03f003a))))) (q (q (q (q (w 0xee43a882ed191a 0x342403881d9048e 0x7601f801d04e2 0x1be201fcabf14d5) (w 0x65c33d407198ae 0x3062f789870d7a 0x57e3b9856d0ee1 0x1bb20bcc26906d5)) (q (w 0x37e2107cd311a36 0x15b43f2423181ee 0x1f46b542538fd6 0xafe2928df68543) (w 0x1cd21dcc9231a75 0x3274204447385ce 0xf540478249195e 0x15b432944798422))) (q (q (w 0x354594450d8cb6 0xa1c18e45438596 0x4f44a281388afb 0x17a66cb87f28b67) (w 0x1d9a2f7c9ab1361 0x29da31cc7710ae6 0xffc1eb470981aa 0x1e9e063813a87ff)) (q (w 0xd6c3dbc8131a89 0x207e0c38dd09027 0x34cc37684e10f45 0x214e0c986aa89c3) (w 0x24c00f881f1865 0x2461a886f13de 0x1f1426d86f290eb 0x1f3426d86fa911f)))) (q (q (q (w 0x1bc426d87c29123 0x46c40f88369247 0x2c5fc481f90ea 0x24c60058afc925f) (w 0x25164bf84d91885 0x207c27049858bba 0x21d408d892f1262 0x21d60cd866a903f)) (q (w 0x1c524c3c0971801 0x1bd231fc63f09b6 0x1b7a38ac7c709b6 0x102a36fc73909b6) (w 0x93c662473980a2 0x242c44e80109313 0x26dc64289a6913b 0x26ae26d868c934f))) (q (q (w 0x17c24d7c4a10a05 0x127c45549d78bfa 0x1f2426d86f693b7 0x12245b688909417) (w 0x149450586030bfa 0x28046574a37911e 0xf5423c840d100e 0x149440f86070bfa)) (q (w 0x1394212840f111e 0x201e2708715146e 0x11e4403847b182d 0x55c43784450c7e) (w 0x138438a8a3709ca 0x2f8223dc923103e 0x161c38a82591356 0x17f436fc4790dbe)))))))) (q (q (q (q (q (q (q (w 0x103c44785250c0e 0x18fc27084e5084a 0x11ec240881f0226 0x11ee4378715146e) (w 0x149430185fd1521 0x90c65748078b5a 0x44c3258a730a86 0x11642258409070a)) (q (w 0x156c4eb424396ce 0x18fc02783d5195e 0x16b412184810226 0x11ec44884c5100e) (w 0x248c50589db103e 0x21bc44784e10e2a 0x44c36f863e8487 0x10940ab84590902))) (q (q (w 0x22444038243081e 0x181c2fe852508f6 0x282c4918715111e 0x90e40f886f09c2) (w 0x299c57484651491 0x128449184e113b6 0x90e43782431212 0x370c16581050625)) (q (w 0x6dc0d981a9035a 0x150e59f843688f7 0x18fe121808d18d9 0x207c0c380971279) (w 0x18fc617881f10c6 0x90a31fc243003e 0x31ac45c46df9712 0x207c37f86df01a2)))) (q (q (q (w 0x1b7e121863f0232 0x46436f808d030d 0x2e2231fc2430c7e 0x4644d885ef01a6) (w 0x207c121863f13de 0x26842b289968487 0x108c250849f0c7f 0x2164491886f0486)) (q (w 0x2a2c26a46df8486 0x2212403c4e908be 0x21645a7880707aa 0x90c211881f150a) (w 0x14042c848078dbe 0x128431f493d89fe 0x4644db8423127a 0x26ae12188070dbe))) (q (q (w 0x102445c864b1c99 0x26042408b67138a 0x4644db893d1356 0x207c21186df100e) (w 0x201e4f786df8486 0x1daa4d5c6df09c1 0x1eba4dbc76709b2 0x18fa4ebc7cd09b2)) (q (w 0x139424f8a691332 0x280636f88070486 0x128424f8bdd1341 0x90c4cc8a0109d6) (w 0x2682500c8070dbe 0x26ac08c84851332 0x28042178429074a 0x207c12186df100e))))) (q (q (q (q (w 0x1b7e0468ad08487 0x2a2c17a8c9f1cb5 0x5a436f88851c6a 0x21bc12184e9103e) (w 0xbdc0b44807803e 0x2d64204808d1c6a 0x13ac27488070962 0x90c437801f1126)) (q (w 0x6bc609480793de 0x22161cd8b75173e 0x1444428b5b1341 0x3074441839b0816) (w 0x201c1218505103e 0x156411189669357 0x76428b8c7f0972 0x121c37f89b503aa))) (q (q (w 0x1345ac83ed07de 0x128c24f89a119fa 0x207c2758183030e 0x26ac27081191332) (w 0x88e2748243100e 0x61c069804d13b9 0x136436746ff8306 0x268427348078d96)) (q (w 0x10641218505183a 0x26ae437822309c2 0x90c5ba8c531541 0x1384437822309c6) (w 0x26d44ee49ab9356 0x61c5bb804d03b2 0x207c24c8cab0306 0x90c4d581190446)))) (q (q (q (w 0x207c37f49dd9332 0x4644ee84811356 0xe6c4e546ff9356 0x46437f8419183a) (w 0x26ac11182430a0a 0x21a24e5c9ef0dff 0x39a44394869940e 0x1ec44ca86cd140a)) (q (w 0xe1427384630f76 0x29243de8419083e 0x224c4e589ab0446 0x28323d8c6ff003e) (w 0x71c0ec806f13e6 0x218c61789b5030e 0x207c303860b0f62 0x90c00f84250d16))) (q (q (w 0x272c21186ff1426 0x1c62121c9ab0446 0x28140b4832d155a 0x119427184c50bfa) (w 0x90c26886cd10e6 0x1064449841f070a 0x7c37f82231396 0x1b8426d87528447)) (q (w 0x220c31f42438446 0x136e4c0849f1346 0xf544d188171109 0x16bc27246079106) (w 0x136c38a8607111e 0x16b449184e110de 0x18fe4488a0b1212 0x139c49189a110dd)))))) (q (q (q (q (q (w 0x18fe270863f0832 0x139a2a8c5511375 0x21bc31f86ff8942 0x81e50782068c7f) (w 0x220c38cc3d51109 0x1f6c1c247b1902e 0x377a40bc4a1093e 0x220c4cb481f8666)) (q (w 0x271a439c3e307da 0x108c43989a10f62 0x16b443784c50bfa 0x242431f89231122) (w 0x16bc275489389c2 0x1c5444788910b5a 0x224c48489230c0e 0x282c43784e113b6))) (q (q (w 0x784668880e8b5f 0xb3416d82d70722 0x14942ed82430c7e 0x11642338aa1111e) (w 0x138c2128157139e 0x224c38a85af0832 0x17f44ed88910b5a 0x1384437863f0c06)) (q (w 0x90e50589091246 0x90a2d7ca4f1351 0x26a2303c86f1a3a 0x1c5622c84651542) (w 0x181c211841f02ae 0x138449182430942 0x372121c63f10de 0x66451440dd8002)))) (q (q (q (w 0x19da270c6b51b96 0x45c56e46078336 0x21be0a8883a8c7f 0x1b6c34d89510d89) (w 0x224611189e6911f 0x2612001c00301b9 0xb6c24486030bfa 0x22442518391127e)) (q (w 0x60a06ec4eb09d2 0x3744f7489199fa 0x224e24986aa81bb 0x24260cc819d0cf1) (w 0x1ad2303c6070d35 0x1d12491c693033a 0x1d1635c86971812 0x223c481847309c1))) (q (q (w 0x2ee443989090c16 0x88c5d580dd0722 0x21c4e289a109d2 0x3744d182430812) (w 0x88c5d587450946 0x102404389c50946 0x11ce06e82431346 0x259c0df892d10fd)) (q (w 0x13a45dc83ed0ab2 0x2714279847303c2 0x88c4d189a11106 0x11ce25180dd0486) (w 0x2d2c16d89910f9d 0x1d5c49e86b11bc6 0x6f40e084ff0fb6 0x128c23981c309fa))))) (q (q (q (q (w 0x37411184eb0912 0x90c08889a681bb 0x7c111814e88e7 0x257206ec0dd09c3) (w 0x6cc55447458206 0x6bc49488738352 0x13643e4488f9252 0x127c27544d98f56)) (q (w 0x7c111814f01ba 0xe661cc847e81bb 0xc223fc19d0029 0xc6092812701b6) (w 0x36e121839d1645 0x70c0de830d1241 0x13ac25084e0861b 0x2ee427340dd81ba))) (q (q (w 0x1284281871489c3 0x107c5dc8a488e2b 0x27dc09081869207 0xda4496893a92a3) (w 0x3e4695498586d6 0x268e08181869323 0x201c196842109b1 0x2ee2403c9d7098a)) (q (w 0x24fc4db8807162e 0x201e06e89ef1332 0xe1461184591385 0x2cd458b828b19a6) (w 0x26644f389b709b2 0x88c301860b13de 0x201c06e83e709c6 0x251464a84e689b3)))) (q (q (q (w 0x180c2fe893f05b6 0x88c4f389e909b2 0x136626c89ef0dfe 0x7845d589091411) (w 0x32bc39d84030682 0x6140ac805308f2 0x2a8423e840107fa 0x55c5dc847308b2)) (q (w 0x108c20c82430bfa 0x7c0a7841f084a 0x37427184d90446 0x32c44a41e18722) (w 0x10040c281870c36 0x7841c18c9715fe 0x106412184e301b6 0x7c0a780dd083e))) (q (q (w 0x1fe206dc4d90446 0x1d5c35882db102a 0x70c27e81bd0382 0x139c24c89a1102e) (w 0x108c20c85fd01b6 0x7c0a780dd09b2 0x24c0c440db8446 0x55c38a8a4883c3)) (q (w 0x53c06d84a10a06 0x107c2118223003e 0x277a06dc0dd09b2 0x1342518ac11262) (w 0x27bc0838183030e 0x12121c8c0db0486 0x128c083885b0802 0xe4412180db01ba))))))) (q (q (w 0x7e00f8223029e 0xd6206dc9090c0d 0x66436240dd91f6 0x7c30642238d4a) (w 0xd664cd874a8487 0xe4630a860f0fd9 0x12121fec8af0f99 0x1faa239c0250042)) (w 0x19e226cc60f0c22 0x29ba2fec195031e 0x11cc1d24603803e 0xe9608c8837090a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16617134987543405071979388957238632455),(3,12507189738243388162054),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,26598987721399481596559367),(14,1116998822741934174),(15,95),(23,136128234229114510654125435729395507666950),(24,9135366580454382876364234625415968725275754283025),(31,8486331036855090684078),(39,114363102224523),(46,126457662636143),(53,516155),(56,5030607081880978312814629250072606),(76,1121502422369706153),(79,927837191354318991),(80,136903627759817),(81,7600842272124739649670),(85,106115154485405),(86,114910240563337),(96,711654513233231905),(108,85222285762590),(109,702645114417717281),(110,47152829624221472058179632),(113,1040450824827379878),(114,7121258451406152687760),(120,62266173752288553118916752),(123,118209916428351),(151,65591900248762061748813964),(164,1121528814205788361),(167,14362787926),(170,10604478619),(171,125358554357967),(175,131956831281210),(177,954867036932235413),(180,14362869846),(181,10603716638),(188,106115221545129),(190,117110606110860),(208,10847144912192706764806),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,23757373539),(228,168799994806331341887158093083520920780834),(229,1085497268072161446),(231,12027736546106405347334),(239,819750800968704134),(240,932332544376094855),(241,1035927981128999046),(242,932356186828955793),(243,16175038609),(250,109962371203209),(251,1049465169229701263),(257,75264524470952838343073969),(259,7896026205551489114135),(260,1342097980676988938),(263,86871888060443),(265,95669055742090),(273,702645109116059681),(280,118209782210623),(282,2535593382718844513869897874538527),(283,292187399250492547794767044630),(289,70376663924798),(290,132504104452159),(297,1117024664419237999),(302,119309226336310),(326,36272091640008663909163026),(328,101716839293074),(329,12081062034),(336,96768768483467),(344,2596443078644095970021955156049946),(345,125358822817937),(349,297137347494716228791800496162),(350,2535600817613557697243831549624385),(351,4722911480553876947000),(352,1121528813937164464),(355,828762947891413043),(360,123617129618052973334986786),(364,914281307998478367),(368,477881429524140697277063430224),(372,8855306451275415355536),(373,2434136757675242939008448914014232),(389,1121523315305160857),(390,1121522214183026840),(394,95663820357678),(395,32989308665898),(396,1085489020795486384),(397,4280162600086766542898),(398,32438948806682),(404,7896075755594160406614),(413,12886450332),(414,1121502422369714342),(416,1080969473349263407),(420,968375087236792473),(421,8523422701530539262102),(422,1026942225639727261),(428,9150449851754151936057),(434,1121502422705299632),(443,14499591248083033849922),(452,4612203982418153283610),(455,136355079839911),(456,16107184249),(458,1085481323139948679),(460,7969961829224621981831),(466,569517707998561919610821795994),(467,1035945575999660166),(476,8855473082262470590575),(478,136903225057464),(482,8892123369431062618246),(485,4612231017210325729309),(486,1486230763086635018),(487,1486237360156401674),(489,8892199938872943820846),(498,9187564043225576104141),(510,85770228949019),(511,941364485930737802),(513,131957301846209),(515,932356186829086879),(523,1049465171377447046),(528,563016481593065532),(537,1085494517279621265),(544,106114617548957),(545,12470512451469814947858),(548,119311374639250),(550,4612203982418153299997),(552,132506722099376),(560,117658281451606),(565,64986219880867479893917830),(569,118761685377159),(572,1080990368299081867),(573,74960485190077466081837190),(575,44131105699797613446176793),(581,122408203798455938494070850),(583,112712559599764),(587,101167352111273),(595,1026940026482163865),(599,1121521666105114777),(603,136902151110809),(604,7674638260566769148044),(614,10470252679),(619,517964540790104138),(620,136355549028477),(621,74962293173692212585300175),(622,463918595744325646),(623,4353827965996116467737),(624,125358822719645),(632,12416393279),(633,1884387),(636,33853944681719847509622818),(641,16711983320),(645,8154023897061214609437),(646,8855473063568490938479),(651,15235342503),(659,1085473625350594713),(661,13282160193960348950568),(662,564555066033151200969620537478),(670,1117024664621465768),(671,1080992019110232232),(672,1117020816129196200),(673,9187559527530716823696),(680,1040456322922438798),(688,515045625707084013109853143180),(689,1639371844329504812),(692,9187564032779745624237),(693,131957301846188),(700,14352071353534037737518),(702,98410250453018),(704,4612231018861204095026),(719,38690238431652201280004125),(720,69823804974949731310583942),(727,75264487744119320163844296),(729,55616786497414924738887814),(730,14362271799),(731,136905372762332),(733,16443400372),(745,1026938926567440529),(746,38688024583651682276286481),(752,131957033476281),(756,74957828543627195104747552),(758,136902151168153),(759,8486470661086043586694),(766,702640711069343775),(769,414381199000559647),(781,87421711663243),(782,8486466158039661658246),(783,136904768782552),(784,14315123789751604543522),(785,15089887040847405711394),(787,3350817),(788,14499591230488700059682),(789,14647165183078376472610),(790,14610325770565971460142),(791,136905573802137),(792,96217939001483),(793,3186983),(794,247603725590029681966163705866),(795,2711851),(796,126457662529594),(797,16711614617),(798,1035913683047768091),(799,118208171483271),(800,131956832059503),(801,3187015),(802,12876277769596593307714),(803,14942313105852063088706),(804,15052993570294320398402),(805,1035943925054292115),(806,14462706763836066160646),(807,30226244894692669982834698),(809,1035908187906162790),(810,1116991675178483829),(811,1044962122311065775),(812,80273610948722),(813,1080944184179867760),(817,8855148809893817745441),(818,463901001410535438),(819,33853944717761840547381292),(821,702641815480746012),(822,1116972981198831736),(823,851243555451494426),(824,562985691509096496),(825,414381198463688735),(826,396364600662482975),(830,13893214406),(831,1103507267864068296),(847,684627416971264024),(863,517964540790104090),(878,124806650757288),(879,114363102126219),(894,4353949547791886106646),(897,819735405792378934),(899,12215107647),(900,116010826260627),(902,927821796849270862),(903,4612231017210392879163),(904,963869287847886934),(906,75264487703579776154984648),(907,125903880405126),(908,8523368657784718057606),(909,1026919683100868776),(911,1085489020191482032),(913,562985691509030944),(915,4353823445353052389407),(917,98967590600828),(919,11677458478),(922,508942495779250208),(924,936862535571259531),(926,515043509754858295831762706571),(927,1121528813937524953),(928,74962256293718160435437736),(930,113810125037703),(931,6752296548333794738314),(936,1040432681274704047),(948,9150233644879191466009),(979,7969691581907475783816),(984,1040450275608494287),(987,6752183903911110189082),(1018,16711909589),(1019,968361341193633816),(1021,1035906536960811024),(1022,125359158403281),(1023,1026919682631073959),(1024,118761685925959),(1025,4280162589091381600311),(1026,131956831797359),(1028,113813212225681),(1029,38689795484596856347164689),(1030,316946804609817446646217383953),(1031,65288783417697960520188038),(1032,702645112404189215),(1033,3712052378168065885318698760405018),(1034,9150666051479267893455),(1035,977399330868134008),(1036,6825826766117115674646),(1037,8412692695292820635790),(1038,106115154387089),(1039,38690238206446928191029277),(1040,4169256928722756689952),(1041,8855139778499468304443),(1042,1085463728873529489),(1043,1085463729074946190),(1044,12214345791),(1045,136354878636151),(1046,1040449725382910157),(1047,136353804632183),(1048,12886327359),(1049,7637848342013284106256),(1050,113812742217870),(1051,968374535870169230),(1052,1121523865061171383),(1053,66498742214450520209424524),(1054,7084252354570109820987),(1055,16443138194),(1056,118211527385238),(1057,36574359983911165934223398),(1058,38690090871220856651710520),(1059,38690238206454625577926688),(1060,1121528814205984944),(1061,132506990739663),(1062,8523422700980246069390),(1063,1121523864994062489),(1064,4722659249833994616863),(1065,7600743148397011410975),(1066,1121502420356202632),(1067,13960290457),(1068,16175005903),(1069,118208171548814),(1070,716157013415608374),(1071,1026940026079535257),(1072,113811198828698),(1073,963850593868234838),(1074,8412526040113757872262),(1075,55011991514685236757053486),(1076,127008761110697),(1077,132504104657065),(1078,16175005897),(1079,66498742214450520075165836),(1080,7121294485151041167390),(1081,74962256293718157952106630),(1082,47153494035810481221148689),(1083,864771402066083904),(1084,80273610948666),(1085,716158662817660986),(1086,517963990765748250),(1087,106115221586076),(1088,113813010899089),(1089,1040449725382910154),(1090,8523368657784717525126),(1091,927820695726858321),(1092,792729752826011783),(1093,508963937799643153),(1094,684613671666475032),(1095,614090803558058118686878875786),(1096,121510196142230),(1097,7600743172038122463310),(1099,1040432129304051850),(1100,131949516464240),(1101,869295344068010120),(1102,68915892971990466314748043),(1103,71335109796399563205386415),(1104,9187559539074112315559),(1105,1040432131183337622),(1106,1121530462063755417),(1107,113810125045899),(1108,828762948898177171),(1109,118761685901513),(1110,932341891634380959),(1112,1117010365936230430),(1113,119309226680439),(1114,1080977170870689822),(1115,87421510426771),(1116,8486326530506415587462),(1117,716150965162065966),(1118,121508115734677),(1119,788217356300238987),(1120,932341340804694166),(1121,136352327721024),(1122,117660630048832),(1123,1085473625686343855),(1124,86870076629022),(1125,136352327803005),(1126,1121524408642306150),(1127,4722929492202801815581),(1128,114907287519310),(1129,869292043183980590),(1130,445710404151649353266199224349),(1131,1085494517078286505),(1132,1121524411997741135),(1133,121508719665298),(1134,114363102503054),(1135,113813212225695),(1136,132504104698029),(1137,131951596937240),(1138,69823878667341090608521391),(1139,8412670175095660544198),(1140,96217938968721),(1141,1026937277166231750),(1142,8154433764214355206280),(1143,1044962120432017583),(1144,11678236735),(1145,10603716655),(1146,1040432130981970062),(1147,1035941174596984862),(1148,126450683011155),(1149,85766269542459),(1150,1035913683047817277),(1151,85769557909565),(1152,105558955417664),(1153,1121521665568268445),(1154,927847083804196911),(1155,927847088032440384),(1156,702640711069343769),(1157,8412584591307564245134),(1158,4722659247634971361311),(1159,5755960680477281321020),(1160,355810761995763743),(1161,972895731307430035),(1162,118211795427475),(1163,1035923583082487942),(1164,9150670557827942449320),(1165,1080959577744744497),(1166,15436791927),(1167,1035945575932354699),(1168,16711983288),(1169,8855121781696299016225),(1170,1121523863517593781),(1171,35666521691354353029660697),(1172,1040445877024710791),(1173,4611978786491785805853),(1174,1116994424628682904),(1175,118211392749703),(1176,118207567487111),(1177,118208171557017),(1178,7084382987553988771984),(1179,4612231017210325770269),(1180,4353954082180724908087),(1181,103916265373852),(1182,16175112400),(1184,4722875446807444717585),(1185,1116979576859156510),(1187,4722929496600848326685),(1188,977328953398583327),(1189,936862532081139847),(1190,4612231018861203963954),(1191,38688024583653881232490513),(1192,7896026206101245640838),(1193,6161743979463638966294),(1194,596758433233301061579059953696),(1195,1116976274834137143),(1196,37783396492984789552783385),(1197,1085492868750647503),(1198,113810125013127),(1199,38689795687281930933755921),(1200,16644751479),(1201,7084261359569871495198),(1202,4353949569234174959671),(1203,95669055742111),(1204,4722659249833927499793),(1205,4353683833214512390169),(1206,36574359754197344811474969),(1207,4612203964823819755546),(1208,1116978477884440669),(1209,103915594293390),(1210,96218677321870),(1211,7121204400513036157064),(1212,1121528813870399654),(1213,517963990832963606),(1214,1085497268072218825),(1215,113257818792014),(1216,132505916866767),(1217,4243165518152532975645),(1218,9150454355355390673048),(1219,7637740263871517638790),(1220,96218408640561),(1221,96218408804491),(1222,38690090871215907775381529),(1223,8854729922345672572976),(1224,4243142982560129671193),(1225,131950053392449),(1226,990879339733221515),(1227,74962293209726508034818248),(1230,5571448169104866164774),(1231,12953493680),(1232,125358889951436),(1233,87421443227783),(1234,132506453770455),(1235,8412683685344585105555),(1238,101167351980179),(1239,16711983319),(1240,8486470663288824971398),(1241,515043509754858294182025461899),(1242,100616455315603),(1244,8412683685344585539734),(1245,1040449725315760270),(1246,136904500256972),(1247,4612231018861204095058),(1248,8412710711340798935190),(1250,936862535503962271),(1252,1116998273120706712),(1254,4612231017210392879133),(1255,68916926151810173283926151),(1256,75264487753126519082958992),(1257,1121515066820534441),(1258,562999986703556637),(1260,14497259731),(1264,9150454358654328406168),(1265,132506453704913),(1266,87421510361227),(1269,1769677),(1270,136353804820632),(1272,85770296508509),(1274,87421577486478),(1275,10671513742),(1276,12953518253),(1277,1103452285839310908),(1278,1121523862846480534),(1279,1026940026012393672),(1281,35667111987164161644027926),(1283,1040455771153162409),(1288,106114483200145),(1290,4722659249284238778385),(1291,136905573990569),(1292,4612095881731566354463),(1293,828762948898070675),(1294,14765629585),(1295,4722911481653858385982),(1296,797233348962942992),(1297,127007620407462),(1298,270248416054075421),(1299,136903627784342),(1300,4464404833902378024992),(1301,111612242813070),(1302,4353940568632795340862),(1303,1085497268139204777),(1304,13758603409),(1305,125358889861273),(1306,4888575734110755161662079082168345),(1308,62871522110316104501043340),(1309,1040449725517127830),(1311,114363102093451),(1312,69520835262925175679074351),(1313,900821639964467334),(1314,936862535235395729),(1315,75264635363083714307678358),(1317,1085494518957400233),(1318,1035925232752582790),(1320,1085497268072161425),(1321,9187577559523492823249),(1322,562999985160208413),(1323,118761685926023),(1324,8486466158589753508040),(1325,1121530462130856089),(1326,4722911482202070376473),(1327,932356183674699911),(1328,106114684657805),(1329,132505044336775),(1330,8486475169637500305608),(1331,75264635363109006095343816),(1332,136903963369680),(1333,8486331036855090659496),(1334,4464621029226359300121),(1336,4243215057748501389391),(1338,824256049930616982),(1340,113810125045905),(1341,614073271440088705760091176990),(1342,8560329699376724770915),(1343,1040455772629491847),(1344,409860555399315487),(1345,1121530463808970968),(1346,1035945575999725773),(1347,8486529212283407163592),(1349,100615985537171),(1350,9187559539074112348340),(1351,1121496924475826311),(1353,544999334170386520),(1354,9187514494833246453960),(1355,4058644027621698166801),(1356,11677458487),(1357,8486470664938361307336),(1358,106114683740217),(1359,1745104),(1360,1040450275608510671),(1361,1121528814205984976),(1362,1040445326933483655),(1363,10671538315),(1364,9150666051479267508390),(1365,113810661957767),(1366,1121530462130938039),(1367,136904500281548),(1368,14497259677),(1370,4464643520833666670617),(1371,4353683833214512390166),(1372,4722861930511541452855),(1373,936862535235526815),(1374,111612175630478),(1376,972895731106177177),(1377,103916131229862),(1378,72846340947973834312122568),(1380,544983389170819097),(1381,3468402267056396263453),(1382,936862533691826311),(1383,132505111232685),(1385,792729753094414482),(1386,4612231017210057261081),(1387,4722897969753384009759),(1388,824246153319178382),(1389,2271889873848535090615370251567138),(1392,98967590600818),(1393,819754099772031030),(1394,6825871803763126566944),(1395,113811735699591),(1396,75264487744119319828267208),(1397,8412584591307564245127),(1398,788217355763310608),(1399,9187577552374452461751),(1400,106115490046105),(1401,4722929499351238410332),(1402,66498926681891257304948876),(1404,14228807831),(1407,118761685942470),(1409,132504104698001),(1410,13060826292721785028658),(1411,132506990485680),(1412,1085495067505336465),(1413,972895730301067417),(1414,8596759261228663439377),(1415,6825871803763126665248),(1416,1040450275608019079),(1417,828762947421692051),(1418,132506453770452),(1419,14430118089),(1420,127008090284233),(1421,132506721845419),(1422,1121523865866666185),(1424,1040450275608092807),(1427,8560329705972183711912),(1428,100616455241874),(1429,127005875232903),(1430,4381532836666137127547448691654735),(1431,136904500281489),(1432,1121521666105204940),(1433,1040450275608289415),(1434,1121523865866707160),(1435,9187564043226448634072),(1436,136905372664009),(1437,132506722140365),(1438,1121523865061171353),(1439,16711819465),(1440,16443408573),(1441,1121523865061089449),(1442,1121523315305275561),(1443,7084346957107501006992),(1444,136902151209141),(1445,1044962122311327951),(1446,4464630029828476837910),(1447,8486479672687237652682),(1448,1121515068766748853),(1449,41377109994087445669221092327994007752),(1450,1103507267192979656),(1451,136902151209143),(1452,1026942225639629000),(1453,114363102503110),(1454,111611101716619),(1455,113812742332555),(1457,132505111371949),(1458,1085497268072095913),(1459,1026942225236975816),(1460,7379494858986439647366),(1461,101167351849095),(1462,38690238458686994794741848),(1463,1040455772629557383),(1464,1044962121035997319),(1465,14564352146),(1467,69823399006950929938382982),(1468,16644882551),(1469,100067437764751),(1470,1026934527984132231),(1471,819751349247926335),(1472,1121528813669032093),(1474,125359091253455),(1475,1121521666105155791),(1476,100615985512595),(1477,1121523865061171369),(1478,1121517817747218616),(1479,136904768422068),(1480,1121523865128206516),(1481,1121523863249158325),(1482,100615985504398),(1483,9187455916698049331334),(1484,1117024664621359281),(1485,136904500183244),(1486,47757182105795060981547037),(1488,972895730904776839),(1489,4612231017210392829981),(1490,69520060742900351029821599),(1492,932356186829086859),(1493,1116992773347090489),(1494,94018647244934),(1495,16711606425),(1496,869290946491195534),(1497,20771641885501191638727450233615540258),(1498,38689795484596856615723040),(1499,4612230989720588820512),(1500,125359158263965),(1501,1026939476256555165),(1502,14765645969),(1503,132505044336782),(1504,8486322025257252274310),(1505,927841586246377526),(1506,4611978784841914384401),(1507,1085463728604979342),(1508,106115490029721),(1509,1121528813870416089),(1510,106115020071065),(1511,132505111232683),(1512,85770296336442),(1513,1026934525031293073),(1514,106115221594269),(1515,9150404801458388541468),(1516,128106460790951),(1517,8597119583838369095820),(1518,614091105752709613889171071176),(1519,66498447057536491931697290),(1521,968375087236792467),(1522,869296444452053046),(1523,6161707950666083065870),(1524,1085481323207401670),(1525,1116991675178483832),(1526,68915892971992665942253714),(1527,1040432681274720431),(1528,1121523863517585588),(1529,1085495068847669424),(1530,38688024583653881769361433),(1533,98416425255046),(1534,4612194960923368357905),(1535,1040432681274695830),(1536,788210208669253766),(1537,8412526042313250930856),(1539,118208171458695),(1541,12886392895),(1542,118208171581587),(1544,1026919682631098536),(1547,8486326528305781686406),(1549,15369437304),(1550,125908511481958),(1551,98967590600762),(1552,6530723931569323991072),(1554,824241204979949703),(1555,8486326528305781686415),(1556,8523413693231168536719),(1557,972895729025728659),(1558,927840490828922958),(1559,824246153117778006),(1560,963870386017198219),(1564,828762947891486858),(1566,1026942225102790813),(1567,1026942225572552861),(1568,819754099772031039),(1570,12214329375),(1571,968374537145409671),(1572,96217938968711),(1573,96217938993287),(1574,125358285881497),(1575,114912791191690),(1578,810742502202261534),(1580,51133398073373),(1581,864790096045736000),(1582,7084337941660231131200),(1583,995412625906122888),(1584,96218878623886),(1585,4353954082180725170263),(1586,8892118868581690892434),(1587,16443400371),(1591,1117019159747502185),(1592,132502896615566),(1593,100615985512601),(1594,8523328107792261324935),(1595,8523413693231168536710),(1596,100617327730835),(1597,101716571013289),(1600,9187505475537685807239),(1601,824254950485901447),(1603,136904701386921),(1604,75264635363083714307678375),(1605,1117025214175510701),(1607,968374535870103697),(1611,14497251484),(1612,127558852329543),(1613,1080981022718935184),(1615,14832705692),(1616,1646748),(1617,136902151110825),(1618,761945),(1619,65289927304997658451706002),(1620,1040428282691043463),(1621,125358554357905),(1622,96768768532615),(1623,129757808771242),(1624,9187577558973266985127),(1625,4722875446807511826479),(1626,132506453770393),(1627,4353949569234779168818),(1628,7637780809464317075622),(1629,16443441308),(1630,69521204589671502350762184),(1633,1085497817962438868),(1634,96768768655499),(1636,576949579437753854169768378502),(1637,72543260834744847966658703),(1638,1080981022584717456),(1639,1117024664621293736),(1640,118760209195161),(1641,16443580632),(1642,96217939026059),(1643,1103483076057931942),(1644,972895727415115923),(1645,8597218685024632193230),(1647,16174882969),(1648,101167352152230),(1650,1085482419764977679),(1651,9187347845151808798750),(1652,86869539741726),(1653,136902151209113),(1654,8486353555403318870184),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,1026941675883913423),(1658,125358755676364),(1659,68916594078870756385980584),(1660,562982392370028573),(1661,716156463526002742),(1663,4612231017211601076286),(1664,32989308600346),(1665,106114684625049),(1666,4612217503662865915963),(1667,824254949143756935),(1668,16175112368),(1669,96768768712870),(1670,136902151168176),(1671,1035941172315086919),(1672,8523364137141049614495),(1673,1121521114201645228),(1674,62871780211568413543907354),(1675,792729752087707787),(1676,11677712430),(1677,85765866643483),(1678,16711868624),(1679,12215238719),(1681,927820695726317583),(1682,15436529783),(1683,963853886832238615),(1684,4058752127206894788655),(1685,517946396499173398),(1686,66498447197157976588845200),(1687,517946396499173414),(1688,711654509138894875),(1690,963857191876902935),(1691,963870386016215063),(1692,810742502202146832),(1693,1035926881885814886),(1695,4464630029828476887065),(1696,4243021385370123362333),(1697,35666521691353802938302495),(1698,32989308665882),(1699,1121523315305357481),(1700,8375353297999558828119),(1701,4722659247634904244241),(1702,10603733055),(1703,7969934784534295027859),(1704,995414824928854044),(1705,8486213926217247629345),(1706,106115489980561),(1707,13825065023),(1709,4464621008333423632416),(1710,125359090770065),(1711,562985691508981786),(1713,87421711753363),(1714,8006404891980710993951),(1715,96217939001489),(1716,391843957598208031),(1718,932341891634380939),(1719,1121528813870096557),(1720,87421711687819),(1721,797205857883873312),(1722,576525630872207419),(1723,1121530463808970936),(1724,136905573728409),(1725,4722659249834733010976),(1726,562985691509096480),(1727,932341341542989959),(1728,132506990280849),(1729,788225053955334286),(1730,126457662529583),(1731,132506721845393),(1732,14497210513),(1733,1026939476323311761),(1734,125358822367377),(1735,125354862911633),(1736,125908444364911),(1737,38689795484595757036863505),(1738,127558851551271),(1739,4612194960923368480800),(1740,4612230989720387510304),(1741,34760712756848120325087279),(1742,7896075762190894997590),(1743,7896075755043331186774),(1744,544755279439176704206725947536),(1745,833234654902837280),(1746,1121521666373574813),(1747,517946946456313882),(1748,94012271190042),(1749,7896075754493575372886),(1750,6161892629037869097010),(1751,132506453409937),(1753,72846488431829688402452620),(1754,34562443208815822453839236129127399449),(1755,136904500183197),(1756,4243161012903638130719),(1757,4464503914743112024095),(1758,4722659249834531618863),(1759,131955220668463),(1760,9150404794861318774800),(1761,828762946549137542),(1762,7600923328665922953231),(1763,38690238206446927184388125),(1764,6936682921528617173085),(1766,1121528813870317752),(1767,963870381855465495),(1769,819705163584626715),(1770,6825871803763126665264),(1771,136353267245134),(1772,977344347165614102),(1773,74960116241692341310070841),(1774,810742502202245148),(1775,4722659249833994739744),(1776,1117019162029252638),(1777,1080962878159519856),(1778,7084067686645966045206),(1779,132506721984685),(1780,1026919682966642856),(1781,8412535051711327567991),(1782,100066162303006),(1783,126456051982451),(1784,1080963428250927248),(1786,98967590600794),(1788,118209849516191),(1789,103916198355110),(1791,6789212565475876470904),(1792,1022435325195247754),(1794,8321753115),(1798,1116971880411979792),(1799,136349106495504),(1800,1121523863517585558),(1801,1117024656970113136),(1802,136355548946544),(1803,1080990362393010288),(1804,1103508916796055759),(1805,1040450275608486038),(1806,69823878775441777262977166),(1808,72544072441935699729825936),(1813,9187564043225643098295),(1814,126459206115447),(1817,113810125070475),(1818,1040432681274564746),(1819,100615985438855),(1820,5755947167478972907578),(1821,1117010365533331514),(1822,53198934853679317580349574),(1826,132504104575133),(1827,824252750724522122),(1828,9150512881256066572303),(1831,490925348692049965),(1832,127007217729702),(1834,562982391833157661),(1837,1117010369292337304),(1839,74962256217145972794523792),(1842,716158112457932938),(1844,4612231017210325721117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a25ec01f0979 0xcd45a4460780d6 0x1bb40c786ce8c17 0x1a9c0c586e48c1b) (w 0x64c34d46798d8e 0x1cee4368bb88dff 0x165a3fcc01f1ae9 0x9f465148079ae6)) (q (w 0x1c7e1f3871e908f 0x22563be85730f0d 0x22be3d185730f89 0x2d0a49fc3e717b9) (w 0x16fc3c349458a76 0x10c427549998f1a 0xa4606682909337 0x1a424d4c22512cd))) (q (q (w 0xbf41a449ab84c2 0x184430987888693 0xf9c1f78bda936f 0xc1c4e98ca29387) (w 0x272e1c887f2938f 0x328a37fc18f0dfd 0xc140bc49d384d2 0x2f3422086dd02f3)) (q (w 0x12fe00f84be93af 0x1df437481950d11 0x6f427f8b2693b7 0x1ec05b49dd89fa) (w 0x279e5878bfe93bf 0x4ea4f4c2730865 0x35ea4f7c0e10202 0xe1c54b49f3864a)))) (q (q (q (w 0x281616f86209403 0x1a32504ce2d0fb5 0x63400a4a0b8336 0x208e4118788941b) (w 0x232c3f986170f1d 0x1a740cc86bc9197 0x2a6a33cc6790dfe 0x63c3c74a0f88b2)) (q (w 0xd145da4a138db6 0x136626c89ca946f 0x272e3e686130f01 0x13aa51eccad1621) (w 0x76c2904a498946 0x264c3c743a18742 0x7c5204993936e 0x2906130890c936f))) (q (q (w 0x293e35e819b0cf5 0x293a537c53b0b21 0x224424045fd8bfa 0x29945078cbc9123) (w 0x25fe4bf87ac949f 0x29ce2e185c90fdd 0x29cc3ae85bd0ebd 0x2ee41a68b1894ef)) (q (w 0x311c08981aa9513 0x7c2364a918596 0x130600f84c088db 0x11c223ac01f08e9) (w 0x7c2614471803e 0x11be00f846e8987 0xfe21fbc01f07ed 0x7c1fa43f9803e))))) (q (q (q (q (w 0xfee00f83fa87eb 0x2ae254dc01f19fd 0x7c2cf4ab3803e 0x287e00f8a1e8b3f) (w 0xc5255cc01f1659 0x7c6824315803e 0x2b1e00f8aca957f 0x8d2565c01f1a31)) (q (w 0x7c5164235803e 0xf4e00f83d2945b 0x320a00ec01f0039 0x2a8c52c401f8042) (w 0x2d4c4de4ad187da 0x108c3eb88590942 0x2b7e5518a8695bb 0x2b762118add09d1))) (q (q (w 0x2b7457bc4b11671 0x2bee59b8a4e95bb 0x1eec2508a691672 0x259c6574afd8fae) (w 0x1f8c1c584df0dee 0x1adc13882771546 0x12d418c8b5907da 0x13a424489bd0962)) (q (w 0x1eac3eb85f909d6 0x2bf43f886130f16 0x182c5704aa395ba 0x278a580c8471c8a) (w 0x10bc3eb8bb90fea 0x2c4612483148feb 0x91c0118d0d03c5 0x6e46b7822512e6)))) (q (q (q (w 0x2c7e3f886130f16 0x2c8e570893b16a1 0x2c8a29dc53b1715 0x1e2c29d87f5163e) (w 0x278c25587f10c26 0x2d423fac7d71546 0xe2c6944b1f8602 0x1d742738a0f0f76)) (q (w 0x164c291836b05ee 0x1eac2fd87f50e86 0x1f8c117842f15ba 0x14ec58f8ae11ade) (w 0x1f5c55189e30956 0x9dc3f886130f16 0x12ac29d8b1f15c2 0x1e2c3eb8aa313c6))) (q (q (w 0x2b823fac7f10c26 0x12ac29d8b1f11c2 0x1e2c3fa87d713c6 0x14ee55187f10c26) (w 0x1b823fac5f908e1 0x1dfa103cd37040e 0x11c2470c7bf0c26 0x81c2384aa381f2)) (q (w 0x1f9c309878695bb 0x11b62fc846c9647 0x1f7e3ef86130f09 0x184c3d780750d31) (w 0x184c3be4b259b8a 0x92c18a4b2d8f5e 0x1bc67281c71687 0x17ec2fc84dd0a1e)))))) (q (q (q (q (q (w 0x2d461c5840f0bfe 0x2d4e369832d0ee1 0x1d9a5b0c02303c5 0x1ebc36586e91caa) (w 0x1bcc51286d296eb 0x2d443f38b530ee2 0x300a5a8c14f16ea 0x2fcc4de8b1f0ace)) (q (w 0x321c424859907d2 0x300a5a9cd090a5e 0x9225bac3070602 0x11d20fbc24703ee) (w 0x2e2e1c58b83887a 0x2b1a5cfc4cb0c05 0x1caa5d3c43d0996 0xc045dacde30c22))) (q (q (w 0x88415d4307860e 0x22122c2c5870b0a 0x220c20e807f1662 0x257c3f4441d9376) (w 0x77c28f85230a5e 0xe6c30085f90e86 0x107434a8883081e 0x29cc2da82af1a4a)) (q (w 0x1284442441d8fae 0x29cc643841d1752 0x16d41578d250736 0x24c60108930883b) (w 0xabc69289bb083a 0x9c728441d8b6a 0x34942da839b125e 0x290434a495f855e)))) (q (q (q (w 0x16d42508a7297bb 0x2f844af871897c3 0x1c661578d250b6a 0x47451d441d883a) (w 0x126e24d84a90896 0x4746a582cd1af1 0x1e2c24d8e19090a 0x1d0c6f68695083a)) (q (w 0x3c5d4808d00fe 0x26ec1cd85f90012 0x29cc1578d250e32 0x11cc442441d8b6a) (w 0x1c644dd8be1083a 0x10761578d250b6a 0x93c12b84b70f15 0x1c661568dea8937))) (q (q (w 0x13aa4afcd8f0dad 0x17e42c34be1881e 0x2f8424d8bf78c02 0x37343f48b3d0a46) (w 0x34942da84a90612 0x1c6224dca73055e 0x351c25b836704c6 0xc242f382af1a4a)) (q (w 0xc5453985b50952 0x126e30287d70936 0x51430285f90561 0xac63ba86d711fe) (w 0x98438cc7230ee9 0x2fe624d878b167b 0x301624d87190f15 0x301412b88e90629))))) (q (q (q (q (w 0x1e2c3028bf90d2a 0x2fe62da81070936 0xd2e27384590695 0x2a0c6e682a90b75) (w 0x2b045fc87e90b77 0x16d425482af1a4a 0x2ee41584bf994e6 0x37b427384eb167e)) (q (w 0x12a415787d717f2 0x126c3c58a730b6a 0x13432c4bf98fe2 0x30160c3818301a6) (w 0x302659081071582 0x95c2f382cd131d 0xabc6048d24931f 0x302653985b50952))) (q (q (w 0x6540c7895f0d29 0x1e2c5fc8c091bda 0x126e15787d70936 0xfe25fcc7d71511) (w 0x2fe427348019002 0x12841578d251813 0x64c15885b514e6 0xd7a158c49b0d6e)) (q (w 0x37b2607c6050bf2 0x2002158c2af0562 0x128457e85bb081e 0x16d4539860100e6) (w 0x1eac1578d250b9e 0x159c6f54801883a 0x10b41c28b31163e 0x9fc58484331092)))) (q (q (q (w 0x14bc42388010d2a 0x34942da8a730fae 0x1dc003442d855e 0x13041fc84430086) (w 0x51c05f8387097e 0x11643e4811d08fa 0x139c36b84c5139e 0xe14558844f0ba6)) (q (w 0x1804390879b0fae 0x10743d585cf0b6a 0x103c1578ded0936 0x29cc34a8b3f0856) (w 0x28e45ed8b1c800f 0x179c5a083628087 0x29846f58301163e 0x351c24d87d70086))) (q (q (w 0x10e1578d2514e6 0xc042f5852317ed 0x10c12782751bd6 0x34945398d470fae) (w 0x10b43f48be1055e 0xac4003878b0d2a 0x29cc25082af1bda 0x326c57c40078b6a)) (q (w 0x29cc250847d090a 0xfe41c380a50b6a 0x1fa4003841500e6 0x37b4158878b085a) (w 0x10743d58601055e 0x45c0888658800f 0x2032021c61b030e 0x2d203bc6050bf2))))))) (q (q (q (q (q (q (w 0x1964031827500f6 0xf458f81111bd6 0x2c641c284370ba6 0x27ac2758b21138e) (w 0xabc69287d70942 0x16d4003849b083a 0x38f205ac57b14e6 0x1ec4f2824f0096)) (q (w 0x44429b865906be 0x13ac27385d3166a 0xb5430285f90fae 0x126c35b80b50f16) (w 0x1c53984a11642 0x1e2da82af1a4a 0x1e2c00380770d29 0x1e24d86b7016a))) (q (q (w 0x66436b84a11811 0x1dc05a878a80ef 0x349424d86b7000e 0x1e53985b5055e) (w 0x1fa42508b371349 0x29cc2da8d25000e 0x1a52003c7d7055e 0x212412782790baa)) (q (w 0xbf457086b70ace 0x25143c582cd0552 0x17e471585eb1506 0x14bc003875d0c0a) (w 0x1de29787d70e7e 0x108c4f18a0f1349 0x24742508b390fae 0x247425084eb00ee)))) (q (q (q (w 0xbdc546407780ee 0x2fe3eb85ae816b 0xaa620f871502ad 0x1f5c25084e709d6) (w 0xb3440542b180ee 0x2ab42f3818d0f16 0x1a5426884650dae 0x2e1c212815709ce)) (q (w 0x1d7430285f90fae 0xd8e03b87e9000e 0x93c216c7510629 0x214451b8443859a) (w 0x33e224dc3331256 0xc7c2fa8775051a 0x10fc24d878b16ae 0x20443e489d50876))) (q (q (w 0x1fc426284b50dae 0xd8c27484eb1b6e 0x1d7430285f90fae 0x1dc3f485d1000e) (w 0x93c12c842c851b 0x28dc221835a86c7 0x22a4670442d86ba 0x1eec146891c887f)) (q (w 0xfe2146c6f70562 0xb8c2c280a7075e 0x17e452089690536 0x29e12b80790c02) (w 0x17ac158c5231115 0x29c35b82fd096a 0x1d743908695110e 0x1dc3f485d1000e))))) (q (q (q (q (w 0x29e37b828d0f56 0x1234237843b079d 0xfec20984110c92 0x684000838d07f2) (w 0x188c31086510c66 0x7a414d823b0432 0x3d44888851121a 0xbaa0d0c25700f2)) (q (w 0xd7c11081e90536 0x95c2c1823d06ba 0xbf425a85eb0a46 0x1e6c3ea81a10d6e) (w 0x180430285f90e42 0x1fa42e880070eba 0xa343d5807900ee 0x68628287bb0dee))) (q (q (w 0x64c0c7895f0d6d 0x68637b87d70342 0x68434a8195014d 0x1b5a053c5050dee) (w 0x6860c784e717f2 0x1fc45fc8dc70dad 0x1fa412b85f909ce 0x29c25081a100ee)) (q (w 0x12844e840a78dee 0x1fa43eb86950562 0x68614687ab00ee 0x179c1618113107d) (w 0x30aa0f4c1d917fe 0x91c32c8a910226 0x866003875d198a 0x7a413282f115c1)))) (q (q (q (w 0x2ccc5a282190342 0x29c18a81d90942 0x686003875d0c0a 0x7a61788cd70bcd) (w 0x148211dc2651a15 0x7c014829b8aa6 0x7a45ff84b5023e 0xc540ec82f11152)) (q (w 0x1c3ae8605014e 0x9ac3a8401f8342 0x76411d8ae105f6 0x33820d0c0070eba) (w 0xb34520423b83b2 0x7c0d086950476 0x1fa4003875d0bf2 0x29c18a86f700ee))) (q (q (w 0x994570401f8c0a 0x12d4185875103d2 0x65435b869505fa 0xc540ec801f0326) (w 0x1c3ae8605014e 0x2c342f2401f8dee 0x93c51082a3014f 0x7643a88ce1067a)) (q (w 0x1d743c582f70bf2 0x71c48841a1800e 0x2d5c1b58ac3049e 0x1e2c0d0874305ee) (w 0x1fa400f80070eba 0x1bdc14687ab00ee 0xdac1138ae08343 0x8ee17b881d16ae)))))) (q (q (q (q (q (w 0x2fc2158c2f71c41 0x1a541b189410a46 0x1eac17b81a10476 0x181403b87e9051a) (w 0x1d7400f878b0bf2 0x1c24225401f800e 0x1284556845b05ee 0x336c003875d123a)) (q (w 0xa34003875d1072 0x68600f891d0942 0xbae3eb83bd15d1 0x2fc1b1c3b715fd) (w 0x336c22d82eb14d2 0xa3403b85e70bd6 0xbae00f891d0942 0xe363f8892b0dad))) (q (q (w 0x128405f837b06c5 0x2cd403b801f123a 0x7c48e84a10fae 0x17e42188bdc817f) (w 0x32ac405869486c7 0xd8c54a8a6708b6 0x1adc0c980bf14d2 0x1e2c17582cd05fa)) (q (w 0xa3400f891d0342 0x18142fc87d70dee 0x1dc3f480070eba 0xe94069844a803f) (w 0x2104533845b02ae 0x46424080770fae 0x128400f80070eba 0x247425084eb123a)))) (q (q (q (w 0x6861a58480817f 0x1dd2146c7d70c3d 0x1b5c3c58333131e 0x1d0c5dc8aad0fe2) (w 0x1f5c47484e719a6 0x1c3ae80770fd2 0xbae05f8535003e 0xbf41af819d0d6d)) (q (w 0x1d7430285f9059a 0x8f21a5c261000e 0x2ffc0e387431a46 0x1814130834b0592) (w 0x1a54003875d0c02 0x1e2c6698aac8697 0x1fa414682eb0696 0x2fc003875d00ee))) (q (q (w 0x2ffc0ee80a2851b 0x7c03b85e10592 0xa3405f80070eba 0x61c0268e3485d7) (w 0x2e421a5c2f70306 0x1c3ae82eb13fa 0x9840ce8ae5051a 0x1fa430285f90d2a)) (q (w 0xa3425a86b700ee 0x7c05f834b0f16 0x207a175c0070eba 0x1b5c12b87f10332) (w 0xbac4748a310e86 0x26f435b834b0f16 0x17e43eb828d096a 0x1dc3f480070eba))))) (q (q (q (q (w 0x1d0a146c0bf003e 0x66447f88f5146e 0x279403d86d700a6 0x1dc3f485f91ae2) (w 0x4540878659017e 0x1c3ae81050d6e 0x1c643f842eb803e 0x1dc3f482610697)) (q (w 0x1adc1758695033a 0x1c3ae828d020a 0x10ac4d94363803e 0xab41bdcca115de) (w 0x35c44f2823b0096 0x2d5c1b588e50562 0x19641b1878b05ee 0xa3408a810f020a))) (q (q (w 0x1c3ae80770fae 0x28fa11dc0bf003e 0x2341588185084a 0x2d5c1b58e3511ca) (w 0x61a146c7d705ee 0xa343c5808705d6 0x1dc00f80bf0476 0x1d0a158c0070eba)) (q (w 0x1dd447a8cbb131e 0x28fc02988ff170e 0x45408786590c36 0x1fa43eb8187030a) (w 0x2fc11d828d0f16 0x1c3ae8077003e 0x242447f8dde85d7 0x196417e8a8b0d6e)))) (q (q (q (w 0x23404987431c6a 0x9842fc82eb012e 0xa343c582b10d2a 0x1d7400f80bf0476) (w 0x7e03b87e9000e 0x164a03bc8ff06b9 0x139a05fc51b0a8a 0x323a11dc4a31122)) (q (w 0x37546fc428d936a 0x17e400e878b0c0a 0x7c4b080070eba 0xa742998c028563) (w 0x8ec16580bf1392 0x1fa418a81d91a22 0x18143eb826104aa 0x17e400e878b16f2))) (q (q (w 0x2584003875d0232 0x1fa205fc24f003e 0x95c24c838f17e6 0x30143a18481090e) (w 0x1a5471b88e9051a 0x1e2c3eb824f017e 0x1d7408c85f9003a 0x2fe00f8961000e)) (q (w 0x8ee6478a8b11fd 0x2c4da81d916ed 0x61c0c1804d112e 0xac411d811916f2) (w 0x17e400e878b017e 0x1c3ae801f12c2 0x65430387f0817f 0xb9c3ba80bf0dee)))))))) (q (q (q (q (q (q (q (w 0x17e400e878b0d6e 0x7c3f780070eba 0x43425181a08477 0x7c11d8e0e8343) (w 0x25845bc87d70342 0x8ee003875d003e 0x25845bc87d70341 0x686003875d003e)) (q (w 0x93c12b8d870fd1 0x8ec302838f06be 0xb9c05f86f70326 0x1fbc2fc801d0f16) (w 0x7c5bc81d90e86 0xe32146c0070eba 0x1bdc0c986051462 0x743c582e7017e))) (q (q (w 0x1c3ae87ef0bf2 0x12143eb823b1342 0x7c4b086b7051a 0x12425c428d8342) (w 0x10cc21a81f50176 0x303c12782570fd2 0x1d0c14681130cb2 0x2de40ec81dd03aa)) (q (w 0x2fc37b81930476 0x1e2c0d086b705ce 0x1d742fc8961003a 0x7d600f87ef000e) (w 0x18142fc88ff06b5 0xb9c05f86f70326 0x1d742fc801d0f16 0xa3600f87ef000e)))) (q (q (q (w 0x1f5c1468bf91349 0x1adc00f896116f2 0x2fe427442b18342 0xa3400f896116f2) (w 0xc52146c1a10d6e 0x126423987350432 0x1fa41468cab015e 0x8ec30287d70562)) (q (w 0xb9c05f86f70326 0x743c581a10d6e 0x1c3ae85f912c2 0x8660fa801f0fde) (w 0xd7c39a824f1685 0x64c30282b10fd2 0x1adc17380bf0dee 0x17e400e878b0342))) (q (q (w 0x7c3f780070eba 0x13aa003c21903ea 0xa3c5f1401f8632 0x6860898912817f) (w 0x2d520fac11b1741 0x8662f585e70a72 0x125a11dc07907f1 0x335c6bb428d83f2)) (q (w 0x3c08f42b185e2 0x192c4d8411f8012 0x159c42442cb8016 0x7be0f782ba85d7) (w 0xaee040807b0cb1 0x90a1b1c5710485 0x3f432c438d800e 0x25dc57043a58206))))) (q (q (q (q (w 0x59e19b833502ce 0x2b821d7c27b15c1 0x2f21dbc30505fe 0x1d0a1e7c13b0ffa) (w 0x54415d443386c6 0xdaa21dc1870306 0xebe5088bd5075e 0x2a6054836102e5)) (q (w 0x5ce1a786110485 0x10d40f381710179 0x110c0b987e88887 0x267c57087f103fe) (w 0x15dc3ae80a906d2 0x1d0c3d580c5021e 0x60404280870576 0x2a61d78a11000e))) (q (q (w 0x15c40b9c6150485 0x2c0c6aa87e90e86 0x320403581670fde 0x27dc32c87750036) (w 0x10ec1d780a9030a 0x1f5c37b8d711422 0x9bc21940a9800e 0x60618c84e882cf)) (q (w 0x10ca15dc27f086a 0x1c05e81711aaa 0x396c27483c302ce 0x740548c45000e) (w 0x268415d87e90c2a 0x28c46c689bd0fde 0x15bc12141678fae 0x59c21281718f56)))) (q (q (q (w 0x185400e8c45000e 0x26f43f782bb0fd2 0x2a43eb8a311b1a 0x59e03584328153) (w 0xaee00387f90ee9 0x36dc3f7857b0722 0x2aec3d543918fae 0x18242b8856f062a)) (q (w 0x13a45dc83b50722 0x1a540c886f70fae 0x242a1c8c6b70152 0x4846968cad066a) (w 0x27dc0c383af88c6 0x10640ab801d0086 0x1eac2208b87012e 0x18242b8856f062a))) (q (q (w 0x1a540c886f70bf6 0xe443fe86b70152 0x1d1c1d7443b8fae 0x55c4fb81870c36) (w 0x11043fe80970832 0x182c4e98ae0875f 0xebc72f44438882 0x21bc32c43af8776)) (q (w 0x1264045809107d6 0x110c1d780431342 0x2a434a81910dee 0xe443fe857b0d6e) (w 0x5cc3f740438fae 0xebe21d800702e7 0x259c5708c87195d 0x544075848f066e)))))) (q (q (q (q (q (w 0xf841f483eb1076 0x1bdc30589bd0956 0xe443fe86b70322 0x2a434a80430fae) (w 0x3ae03587748087 0x2aca021c043075e 0xc521c8c06b0aee 0x1d740f983911112)) (q (w 0x9f4435860f06d6 0x1ac57087f10cb2 0x2f7c3ba833502a2 0x108c4ca8d2d0f56) (w 0x13a43dd89ed08c6 0x39143eb89a5162a 0x10c3f48b010fde 0x2a434a81910dee))) (q (q (w 0x9f418c43918d6e 0xeee2bb8242875f 0x110e003843b8f56 0x19621a7c34f0c1e) (w 0x1d0c1a7839516be 0x2b84072899f04e2 0x183c00e875d075e 0x138c5dc87f1076a)) (q (w 0x2c0472287ef0722 0x1bdc3eb80430fd2 0x1adc05486950322 0x142428f87e28087) (w 0x8f44a083f9038e 0x15bc34a82591a46 0x18441c640a98f56 0x3ac3d5856f0fe2)))) (q (q (q (w 0x2ee439d841f0fd2 0x1f5c02184e709d6 0x1eac2b782ba8087 0xe3630887f0869f) (w 0x1f8c70e8c31111d 0x743ae82db108a 0x1adc00387d70fde 0x15821c8c4890af6)) (q (w 0xe444de83e307de 0x2ef44fb8187153e 0xd3c04384251b12 0x204437b87d7071a) (w 0x10c36b81970d2a 0x8b425c438d8d6e 0x267c27583af15c2 0x9fc21a81e71606))) (q (q (w 0x65c34a838d0fd2 0x10e35b80430dae 0xec04683a50271 0xaac22187450812) (w 0x1d0c0c686f706ce 0x9c434a83b715c2 0x165c13f827704fa 0x1b5c3f8860f01d6)) (q (w 0x2ee45ac87ef07da 0x13ac27484b51466 0xe360218cdf0fae 0xe4609e8103101d) (w 0x1d0a1cac08b104d 0xebe1d283950886 0xebc0c380ad0275 0x9dc3078369044a))))) (q (q (q (q (w 0xe4418483b70fde 0x63437b8cd101d6 0x2ee423386d70fe2 0x108c34a84ad09ce) (w 0x337c1c6843513c6 0x5ca1c6c0430fae 0x1c1c687e90612 0x5c20b9c04309e2)) (q (w 0x1fbc30a84f1000e 0xe343f480430612 0x196451987a6875f 0x2b41d787450832) (w 0x60c02680430fae 0x1eaa1d7c1b9030e 0x15c42b78315138a 0x215c2748b5902e6))) (q (q (w 0xe343f487d709d6 0x5ce1d7804309e2 0xebe27388bd0275 0xda4219c2630865) (w 0xc5445d889c88b7 0x6e40df85710ade 0x18540b983a50486 0x1f5c27883090fde)) (q (w 0xe343f48043000e 0x134c4ca417393f2 0x334419f8a33025a 0x279431882831be2) (w 0x93428b840c8507 0x156c18a87ab0ab2 0x90c2fb85710ade 0x14c36b87c90996)))) (q (q (q (w 0xa0c026805502a6 0xc7c1b580070fae 0x5cc1db836701d6 0x1fc41c687e90c2a) (w 0xa0e3f78043074a 0x23b446d80b30721 0x12d427384eb19a2 0xd9c1b580fd0506)) (q (w 0xa0e0218173076e 0x13ac66880ad11d9 0x645b4439189ce 0x11be57082ab0272) (w 0x6ec0fd81630271 0xe4425984ad08de 0xd9c14181870306 0x10c0b983b706d6))) (q (q (w 0x13a420c844282c7 0x1b5c30a816f02e7 0x4e40c687ef06a6 0x1a5425a8a330e86) (w 0x9ec668826903f6 0xe343f480430fae 0xd9c1b581630dee 0x1844510816684f7)) (q (w 0x1dd436b87f1031a 0x9ec570833502cf 0x1c1b58367044e 0x1bdc1c687e906aa) (w 0x63436b427b82c6 0xd8413a848f0d2a 0x4d43eb8a33076e 0xf3c6ae42838086))))))) (q (q (q (q (q (q (w 0xcdc36b818d0d2a 0x4dc1418369045a 0x58c37b87d7026a 0x4d6021827b076e) (w 0x63434a8d8902e1 0x1c141c3370dae 0x185409a845b0dee 0x13c418483b70fde)) (q (w 0x1fa4021800704f6 0x10ca09ac163071a 0x18541db84f1000e 0x1fa402183090fde) (w 0xa0c1b4427b871a 0x4c43f7861504f6 0x1c2788309076e 0x1bdc1c687e90086))) (q (q (w 0x59a098c13502c6 0xe343f48355000e 0x4c41b581630dee 0x1d0c2698172826b) (w 0x334413486111466 0x1dd457087f100d6 0xd9c1138135179a 0x10c3eb813106d6)) (q (w 0x266a021c38d0fd2 0x2afc3ba41318966 0x4d63c587f1000e 0x1eac0b1c56f0086) (w 0x337c3f48857083e 0x1f5c0cd86d71772 0x59e34a80430f16 0xe94025812f1b11)))) (q (q (q (w 0x21c2128185030e 0x4be0b381630f56 0x4bc37b818f12bd 0x1f5c0b380430f16) (w 0x13471a8996825f 0x1d746398105030e 0xfb466f82cd05ae 0x13ac25a87ef1466)) (q (w 0x1b5c0c786f7086a 0x1f5c09787e91b1e 0x58e0b380430f16 0x93c1398dbd0e85) (w 0xccc1f681630b2e 0x363c27586d71466 0x59c09787e9086a 0x1e2c3eb87f10c26))) (q (q (w 0x3c68b412f8086 0x4bc3eb8d5c82c7 0x1bdc1f58af482cf 0x1a540cd86d7032a) (w 0x139c3eb8a3302ce 0x13a4021878b025e 0xe1c0544173825e 0x348c44583f90a46)) (q (w 0x185c3f48dbf0f56 0x28cc3f784290832 0x13a4273840f096a 0x1dd4035812f0fae) (w 0x54c32c8c4b0e86 0x66c36b817302a2 0x59c34a81950dee 0x1962054c0430f16))))) (q (q (q (q (w 0x23a46b380cb195a 0x67434a81930dee 0x1e2c12780a90d6e 0xc6439d412f8086) (w 0x95c3f4843503ce 0x1f5c127812f0e86 0x66436b819d0d2a 0x10c3c580a90d6e)) (q (w 0x1e2c3388774825f 0x59e3f782e70086 0x1f5c2688cab1b6e 0x66436b819d0d2a) (w 0x10c3c580a90d6e 0x139c4de816682e7 0x1a5451887d702e6 0x1adc0cc86d7033a))) (q (q (w 0x1fc4021878b0152 0x1844ef412f825e 0x2ee427183c3025e 0x1a540cc86d71b1a) (w 0x1adc0c986f7033a 0x1f5c021878b0152 0x1840a9817482cf 0x13a46558463025e)) (q (w 0x1a5436b8d8d02ce 0x64c0ce81990dee 0x10c3c580a90d6e 0xd1451640438fae) (w 0x2a61e1803c80c3 0x13b2097cbf50d6d 0x17b400e41679466 0x5d61f083fe82e7)))) (q (q (q (w 0x6b2030c57100c1 0x1a9a13dcd7f011e 0x10541fc42838322 0xd8608d887686a7) (w 0x11d21c6c44d0d8d 0x3e45a64391870e 0x45c0888876874b 0xf3e03587628787)) (q (w 0xffe297873f1505 0x137a219ca7d0b45 0xf444de4443870e 0x2c541f18ad088b7) (w 0x10a425584b10942 0x264c3ef88cb137a 0x272c21e846c87c7 0x128447084890a76))) (q (q (w 0x238468789931196 0x2f2c46583e30942 0xf8e46589930fbe 0x1e1c5438a711659) (w 0x14ec39f89cb0a5e 0x238425584b10912 0x264c3ef88cb0942 0x26021f1c3e30c26)) (q (w 0xf8c46587df166a 0xf1c26b446d9326 0x11b429c8a591396 0x108c4c084c5166e) (w 0x232c4c9853b0fbe 0x1de2236c8e107c6 0x1b1a237c7630c26 0x264c29d843d158e)))))) (q (q (q (q (q (w 0x2b1c36d449b9196 0x272c21e849b0c26 0x11bc46589930a76 0x23841f184e5098a) (w 0x11bc59c8bb888df 0x264c1f187df09ca 0x1374591446f9196 0x11b459688e10937)) (q (w 0x10ca26bc06f081e 0x17e426b8a830b56 0x11b41f188cb0a76 0x10ce4c9846f085e) (w 0x14ec219843d1395 0x10ce47088cb1326 0x1bc219852f0935 0x11b459688e11196))) (q (q (w 0x10ce4c9846f081e 0x2d442668cad0311 0x81460882f103c6 0xc546578c710496) (w 0x13741fa8b25078e 0x294c2f385230b1e 0x17fc2fd8b35142e 0x2ee42198435081e)) (q (w 0x2c8c1c589e308ca 0x11b459683e3166e 0x2384237842f0fbe 0x14b20f1c8cb1326) (w 0x31c41c5c011001a 0xf8c0f184e687eb 0x269459b8a0e83c7 0x2ce43ef842313c6)))) (q (q (q (w 0x264c46583e303c6 0x2e0a0f1c3e309d6 0x256c56f43e381f6 0x108c49e41498292) (w 0x124432284ce8867 0x1a9c07c874a88db 0x88410e8d0088df 0xd665d58358843b)) (q (w 0x1fd224dc3251b4d 0x13a2267c43d0912 0x32c43b44d79956 0x14260a684c289bb) (w 0x90a296cd4d079d 0x454594456183c6 0x83460845838016 0xf3431b82088b0b))) (q (q (w 0xf3630887ae8413 0x1b2a2d7c20d1b05 0x131425f45b5831e 0x181e5a687768bab) (w 0xbdc3de860f0039 0x53c13f87bf06d6 0x5cc356460982d2 0x1844366814f0316)) (q (w 0xdea309c7b90f7e 0x218c15689e50096 0x2d5c17b89ad10fe 0x1bac00e81731c6e) (w 0x11843df86110c26 0x18243dc87b5029e 0x226c0a7437b82d2 0x61c00c816908c3))))) (q (q (q (q (w 0x740a746098206 0x1ef458a87b90c2a 0x1ed425a84ad1aa2 0x20bc121461382ba) (w 0x33ac20f84d91b7e 0x36745dc827715e2 0x334427584e70e22 0x367c39b88f30c26)) (q (w 0x6543bf8dab179a 0x1a2c3da86090dd6 0x64230460986f6 0x1dfc3758103030e) (w 0x1824366819b031a 0xca200cc37b0d16 0x1ef400e87110c2a 0xd9c5ab82f30653))) (q (q (w 0x1dfc0a780ab06d2 0x1ab40cb86cd033a 0x11861bd868b0032 0x11846ce82f316d5) (w 0x1bac0a78c2f030e 0x65c0c8877f0d9a 0x2400c86ad033a 0x20ea00cc37b0d16)) (q (w 0x17ac2718461999a 0x124046801d1b6e 0x218c308861b009a 0x65c3668a8b0f7e) (w 0x1a2c3da889b0d5a 0x21ac3dc801906f6 0xbcc1b581fd03f6 0x1ab43098cd08033)))) (q (q (q (w 0x1bac0c681910d9a 0x661bd868b0032 0x149c2f684d902e5 0x6340cb86eb0d5a) (w 0x1a2c00c8d9d0d9a 0xbb4194401986f6 0xda41b38b5705e6 0x32d200cc14f0032)) (q (w 0x5a20b9ccdf1772 0x14cc2cc40198032 0x3b623380ec83fb 0xe8a194c2a51725) (w 0x2d841234025804a 0x15b4121437b8492 0x7b60f68ada8a4f 0x92c28e83b30049))) (q (q (w 0x9629981d303fa 0x90a304c2d71451 0x232437c46138aea 0x187e03587488c2f) (w 0x104620984110c91 0xda41b381f91bd1 0x18861308a148827 0x90a311c3550ac1)) (q (w 0x24460346338ae6 0x96c12f8a048c6f 0x2d62322c35d06b6 0x10242058649876a) (w 0x13a432484ea8c97 0x78a324c4090816 0x1284527465193f2 0x12c4275468b94d2))))))))) (q (q (q (q (q (q (q (q (w 0x93403e82848d5b 0x46c32d4709998a 0xab464447158226 0x183630687808e33) (w 0x22439bc64b1b11 0x1e9e21284e9084a 0x1f7e3bb82d70ec5 0x1fd637b86750eb9)) (q (w 0x36242598b591779 0x1fac49b87e89003 0x1fb43c486d50f8e 0x203628885589017) (w 0x9e613c8b3b0426 0x78c13c83631015 0x128c4b0852d062a 0x20045428b5b096a))) (q (q (w 0x128c2128a9f17a6 0x35746c48a3307da 0x9e63d3808700fe 0xd8e3c6818f0db1) (w 0x641b185c10ac1 0x9e4204480b8a5a 0x90a13cc801084a 0x19d437a48119a3e)) (q (w 0xe1c408857104ba 0xc542048087080a 0x7468f88b3029e 0x122425184b509b2) (w 0x200413c827f1b12 0x1dca13cc4250f4e 0x1fe233ac7c7029a 0x184429347a78b92)))) (q (q (q (w 0x207e2e280069023 0x17940dd83c10a7d 0x15940a445e5951a 0x1fbc2578dcc8293) (w 0xb3416a82d70d6e 0x11d2257c35b0fae 0x14ec3f7484581f6 0x2126308860f0fd2)) (q (w 0x25aa428c35102d5 0x1440ba486385aa 0xbe41778df482eb 0x22263fe831890df) (w 0x1a447c2670e35 0x28c455748918b8e 0x224412148979772 0x1e2c6f2877e9137))) (q (q (w 0xd161a283ce913b 0x179a454c1e30486 0x18c71e48bb8942 0x9c468440638012) (w 0xace28182b2917b 0x90a464c26f06d5 0x1daa428c17f10a2 0xf2c3ba48cb80d6)) (q (w 0xc7c19487770ef2 0xf3c17f806b06ce 0x2f644dd81210686 0x1b14485824d1782) (w 0x300430d816300a6 0x21840c380cb0052 0x25c1a183cf055e 0x1ac3b788cb080e))))) (q (q (q (q (w 0x2aac43c48cb82d6 0x21e2470c06b07aa 0x21840c38055004e 0x3682479c09700d6) (w 0x21840ac8bd5066a 0x23cc126805707a2 0x25c3b7890b04c6 0x1ac1a183cf04de)) (q (w 0x25c4fa886080af 0x25c4fb80568687 0x50c260876a80af 0xf1c02b84c510c2) (w 0x2384125405780d6 0x232c4fb809700ae 0x2a646ab816b012e 0x2dac026887880af))) (q (q (w 0x61c17b8b1300d6 0x792465c5ff003a 0xca448b8df10a2a 0x21fc0dd8ac30406) (w 0x1d9c43c815300aa 0x232c08a8b5706d6 0x7417b806b1626 0x229c43c41e58bfe)) (q (w 0x1ac08a810f0ece 0xd140f2818303ca 0x15e02b861e83cb 0x7960b5872f03ca) (w 0x1d1c48f821111e9 0x61c397c0970232 0x7940b58057012e 0x7202bc06b0ece)))) (q (q (q (w 0x5fc29685ff067a 0x2e1c56641e580ae 0x3345f681e9172e 0x1d9c3b781e51972) (w 0x7417b88f100d6 0x15c0bf852d0bfe 0x7961568b56819b 0x7412282f71912)) (q (w 0x2a3447885ff0a5a 0x7417b80cd03b2 0x17fc29688f1048a 0x1ac3a4805702fe) (w 0x15a066c05706a2 0xa8c54648a7988a 0xbdc5238bff058a 0x33445388f1003a))) (q (q (w 0x15c0bf852d048a 0x33612180578bfe 0x2b0c5ab4245903e 0x32240f28a8c914f) (w 0x79600e82f703b2 0x794465cdfb16ad 0x2d5a0f2c01d05ee 0x24840f88865044e)) (q (w 0xdac013801d05ee 0xba2470c01d05ee 0x23ce0dd801d05ee 0x23cc21287371779) (w 0x7417b892111c2 0xbdc526836a8e6f 0x75417448e1804e 0x10120eac8e105ee)))))) (q (q (q (q (q (w 0x14544cf80af13fe 0xab41948aad0782 0xbdc49081bb122e 0x1cdc0ea8b57004e) (w 0x89c4324737803a 0x1cdc470c81d06d6 0x248401381d516ae 0xbdc465801d05ee)) (q (w 0x89c6ff41d5803a 0xdac0f882e88e6f 0x23ce54f88e69197 0x145446588ff884a) (w 0x24844508e110a6a 0xbdc0ea82c50592 0xa7c39b41d5803a 0x17445ab836b103a))) (q (q (w 0x232c6fd42c985ee 0x740f282f716ae 0x128444d87a08e6f 0x89c61682ad155a) (w 0x1cdc5ab836b103a 0x79418a81d51b7e 0x75602b801d05ee 0x23fa0f2c3cd0f51)) (q (w 0xfc25883290a2a 0x2d5c1b58d8911c2 0xb1401389211192 0x7540f2833d05ee) (w 0xfe0ea84d90592 0x74617981d11195 0xfc0e881bb19c1 0x13640ea41d185e6)))) (q (q (q (w 0xf3617b86508593 0x2d5c17487191585 0x75417b83cd1bc6 0xf3616481d1007e) (w 0x143c291845b1071 0x9042058409070e 0xab42dc836502ae 0xbdc49081c71962)) (q (w 0xa8c2f2445b8fce 0x2d422d833d03d2 0x2d617b85fb0bf2 0x2d43a888e516ad) (w 0x79417482f71242 0xb2417b83cd0c22 0xfe0ea803f03a2 0xcf445386511bfd))) (q (q (w 0xd9a05ac5d105ee 0x1caa0e8c2ed1586 0x7440eacbeb0c1e 0x2164274831904ee) (w 0x2d601f80b50846 0x7441b582771bfd 0x742e882f7067a 0x219205ac03f016a)) (q (w 0xb1453580271ade 0x37fc6b78cec83cb 0x24842e8836503ca 0x9dc3ff41e585ee) (w 0x79617b892103ca 0x7945ab820306d5 0x14542c841e585ee 0x328426a88e707da))))) (q (q (q (q (w 0x8c52688650156 0x216454f84e90c96 0x8e13b8423127a 0x165c1c7854b0809) (w 0x794211802308a2 0x1fc2011c03f016a 0x21ac01140b59092 0x183c3d64023807e)) (q (w 0x30b2151c01d03cb 0x2d5c1b5820304ee 0x1ebc15182f710d6 0x8e01182a3807e) (w 0xbcc6018423159d 0xdac1388d0905da 0xfc01182710546 0xfe69f87be8047))) (q (q (w 0x622151c8530dd1 0x63434242c9822a 0xbce2fe86c70dca 0x2cea18cc5c90839) (w 0x126440b433d86fe 0xe3e20f86ac86cb 0x8ea1e6c2ef1435 0xc1c0f1423b8aee)) (q (w 0x82e1058394860f 0x210a1a9c56f06a5 0x16f44a643958ada 0x116e6848888883b) (w 0x2cd2031c1b900c5 0x108c26d450f8a06 0xade1a882b689b7 0x29021a8c379127d)))) (q (q (q (w 0x171c121454b8c32 0x68e0d186348bcb 0x7b2311c06b0c45 0x172c31941ed89ee) (w 0x10b630c842c89ef 0x2ba2012c26d0049 0x183c48746198a06 0x37603580dc8c6b)) (q (w 0x279a356c06b1025 0x65c018471980d6 0x109404384088063 0x1cde28985588813) (w 0x209c0288caf0b26 0x99c10682470ace 0xd540f1835c8f43 0x13621a3c3470f53))) (q (q (w 0x16fc1ca4307860e 0x204e1be8b7c872b 0xd4215fc615057d 0x6542a543518702) (w 0x20e63078af2902f 0xa165c1130595 0x93c1a34003800a 0xb0629782c0800b)) (q (w 0x1b82421c8ad0629 0x9440f6484992c6 0x214e0e382b684a3 0x752432cbcd0825) (w 0xd9c1b482ed04ee 0xfc35d42ed89b2 0x10f4301403f8fe6 0x1ef44b887771113))))))) (q (q (q (q (q (q (w 0x1f3201fc03f0c1e 0x1a5a450c7cb0c1e 0x752453c6990c1e 0x2c0c05c899f045a) (w 0x136440e843504fe 0xf4c03a88a6903b 0x22b6037881d0046 0x1d411288270629)) (q (w 0x21ac45688a705da 0x1bc40e85ff0046 0x1cc62a42ed89b2 0x25cc1b4481d9a72) (w 0xbb400e482784c6 0x21ac0ea801c85db 0x36ca456c27f133e 0xbd4456822d045e))) (q (q (w 0x10d413f8b0306d6 0x1ddc3078778915b 0x11f435f87bc9197 0x13041e385590a22) (w 0x1efa3dec6d90296 0x1564288847d0d7e 0x183c1fe84c1078e 0x228411280b50f7a)) (q (w 0x379c22c84c51196 0x10a426a84e31232 0x8bc7228b63003a 0x138e435827706d2) (w 0x1f7435d80310db5 0xc436c47bd8e52 0x183c39287d90d72 0xfc30b40318f7a)))) (q (q (q (w 0xf24018403f9142 0x183c36c403186de 0xf26450814b07fa 0x103c17683f70045) (w 0xfde00e85fb16c6 0xfc07789b51651 0x379c05a85130062 0x26946458559089e)) (q (w 0x12241fb83c713c6 0x229c45084e309ce 0x7044568023003a 0x21fc17a82cd042a) (w 0x8bc1128e45037e 0xc65b1827706d2 0x15dc1768be703a1 0xf4c4cf824f0046))) (q (q (w 0xc443581d50bfe 0x136400e4031803a 0x1ffc161401d8062 0xbdc2e88c1b1bfe) (w 0xfbc26b4031803a 0x17ec11e403f816e 0x1bc01f42158bfe 0xc541748cf7042a)) (q (w 0x322401384ab0152 0x71c1628aad15de 0x6ec0e8829f055a 0x1944127887f0bda) (w 0x306c0ae8b5706d6 0x17fc00e82f70ba2 0x1b6c30886d4807f 0x7c401880ab0153))))) (q (q (q (q (w 0x7417b836b0ca2 0x2ac6704215807e 0xbdc10a803f0152 0x33dc39e403f803a) (w 0x226c37581851c6a 0x174460d806f00f2 0x8c46c85ed007e 0x2b2c25584a10782)) (q (w 0x7446588c8905d2 0xc41568aad0652 0x2d5c17b836b044e 0x2364565823d003a) (w 0x71c19482ad1912 0x2d5c113803103a2 0x7417b836b049e 0xfbc4d940238046))) (q (q (w 0x135c71a8cf7137a 0x17b42e88c1b11e2 0x2ab425583290782 0xdac1138031055a) (w 0x8c00e8b5705ee 0xab46588c8905d2 0xdac113803103a2 0x26400e8b5705ee)) (q (w 0x8e00e82f706d6 0xdac11382030061 0x7417b8b57108e 0x14b4383801d8046) (w 0x1a9417387768047 0xfe2e182428063 0x1ba43d1814d0ecd 0x2ae106837a8133)))) (q (q (q (w 0x56a0e8c1f114e9 0x3c04d415b809a 0x212437c41f18016 0x8563ef87488407) (w 0x1d6c3c482d70fd5 0x1d242e68770853f 0xb1652a86bc8587 0x1b9437a82610cf5)) (q (w 0xbb658785e685d3 0x23ec36283330ef1 0x1240ad817a85eb 0x5ee6da86ba82b7) (w 0x1f9217bc26d111d 0x932194c7ad0ae6 0x3fc5fd821104f6 0x9ee5ff8bef03b2))) (q (q (w 0x193c1bb80010c99 0x130c4bd84750922 0x53430184c70992 0x10244ff8d888003) (w 0x13a1bbcca1084a 0xf3c2b0404f8846 0x21dc0138abc87a7 0x61c1a1840716be)) (q (w 0xc6437e43f7812e 0x262c3b181c70f16 0x1d2c1fb802910ee 0x61c07783430e5e) (w 0x19fc2724319812e 0xcf41ff873f071e 0x5ca1c7c52f0846 0x15b43c343f7927a)))))) (q (q (q (q (q (w 0x15b43f343ff8f12 0x27c43f844918fda 0x117c3fe8ac489c7 0x5a400e814e8a5b) (w 0x15862b28a6e82d3 0x68a2e6c2110e11 0x351418b8045042e 0x1a7417386f8808b)) (q (w 0x36dc2188896862f 0x17b640088808863 0x362a326c1db0499 0x19fe5188cf51342) (w 0x22a2383c28b14a9 0x1ce444147098aea 0xe6c550845902ae 0x14bc2968b368e73))) (q (q (w 0x12d433c842c8e7b 0x74372833302d6 0x1bd437d8bb90d7a 0x19e23dec6f10e7a) (w 0x17d421685ab14b6 0x1b9419981e302d6 0x1bd43de86bd003a 0x1bec5dc84c50e7a)) (q (w 0x273437245ab8de2 0x1be437d86bd003a 0x1bc45dc85ab0dee 0x220c22345ab898a) (w 0x1ef622c8b6702ae 0x36223dfc4a11541 0x1f662fe8679096a 0x1bac21e8ac70dc5)))) (q (q (q (w 0x1b8a3dfc6bd0f7e 0x200637c87df9cd2 0x1bb426287bd0f7e 0x1bec37b8bb90d7a) (w 0x22d412147bd8de2 0x16ac6f6816b0f7a 0x16ae37d86f50c22 0x1bdc2d5873d1001)) (q (w 0x2ee435e86fb0dda 0x1f7c37645ab8de2 0x1be45dc86bd0df6 0x27ea3dec6f70de2) (w 0x1b9419981e3098a 0x1bc437d8bb90d7a 0x1f7e17e8d788f7f 0x1bac5388b4f0dd1))) (q (q (w 0x122425087fd16b2 0x16ac37986f10dda 0x19e417687bd0dee 0x1ef40b587bf0fbe) (w 0x74372833303c6 0x1bc437d8bb90d7a 0x5ac40886f485db 0x34c46d3416b8df6)) (q (w 0x1bec37686e3065a 0x1bdc3788bb90d7a 0x293a176c2ed0dc2 0x26aa199c4a110b2) (w 0x15cc35545ab8ada 0x1ef6506866a8dd7 0x4fe09f82a70275 0x1dac0a38d310d89))))) (q (q (q (q (w 0xc943be41479a36 0x124c51a47bf8d96 0x7f613e81fc9003 0x21266958a9d1b4d) (w 0x1a02435c1951b25 0x1a32447c74b032a 0x1d4a44bc781032a 0x63c36a48ad9ba6)) (q (w 0x268458c48d98dea 0x1be4249869c91c3 0x73c321862491cb 0x114c14b803301be) (w 0x2b240618125024e 0x3cc4b580170926 0x5e16d84930b9e 0x1b4c18a839b11dd))) (q (q (w 0x1df2019c56d0ae2 0xdfc0a440c38546 0x17e40ca894e81bf 0x2ee427441258c0a) (w 0x312c07e8bac824f 0x5264748d67104a 0x1bd20e7c6130f0d 0xa5e3c48693032a)) (q (w 0xa0a151c88f0dc1 0xa0e3c2868502e6 0x65433b868f02e5 0x2ea2141c2830326) (w 0x22141cd845387aa 0x16b4145831a8c0b 0x18960488ca88c27 0x332321c01d1189)))) (q (q (q (w 0x20c41a40cd87e2 0xc52347c01d10ee 0x1e1c1ff8575178e 0x1a3c1cf802b0486) (w 0x20c0f183f100ae 0x1a3e00e88770c86 0x534372811503c1 0x35fa412c01d0286)) (q (w 0x7443b81d70aae 0x8142be8762911f 0x7443b81d71afe 0x7453182848afb) (w 0x9b45f783fe91e3 0x90c2be88f103f2 0x92c0f183f100ae 0x75c6bf820d012a))) (q (q (w 0x15f6447801d10ee 0x15f400e88250f01 0x15f600e876310ee 0x15c18a81e3039d) (w 0x10320e7c01d07e2 0x73c0ee839f1ca2 0x73c0108c24839f 0x1a3c00e88770afa)) (q (w 0x115c09d41cf8c86 0x15041e088588afb 0x318c3d943c18a7a 0x13ec27a87c10faa) (w 0x190e44b86ec8a7b 0x1be2038c94300e1 0x1f9a3d9c6b90326 0x7445448259b2e)))))))) (q (q (q (q (q (q (w 0x225e2978b70911f 0x2dbc0048e01125d 0x1bd411a88cc91e3 0x246c65987730f8e) (w 0x148c1f88057062a 0x8340f4838a919b 0x14dc0ee80951afe 0xa5a29bcb7109fe)) (q (w 0xc5448d88cd1966 0x15c5c384250a6e 0x141400e81e307e2 0x73c5b884ff0a46) (w 0x7742c180090016 0x225c47881691122 0x14d427f88f3081e 0x2a3a0eec39f16e2))) (q (q (w 0x2c17e8d79107e 0x14d607a8dd8873f 0x1bc428187c30fae 0x12ac54345378d62) (w 0x7a41fa44ab8962 0x1fa404a81d7128a 0x1f8c2ba856d062a 0x12c60ee83f100ae)) (q (w 0x298c20680951009 0x21f423a83c7070e 0x5a425584b1087a 0x247400e81e30486) (w 0x11d61f8805703ba 0x21f435a83c714c5 0x3d435986b70ada 0xfc402b824308ea)))) (q (q (q (w 0x24740b4801d03c6 0x2c683447583ba 0x11d60a684748957 0x35fc255855714bd) (w 0x223a258c09503ae 0x12c418a81dd123a 0x1f1241fc3f100ae 0x14dc0ee86f308ea)) (q (w 0x20fa1cfc39f02d2 0x12c418a839f0aea 0x1dc21cfc3f100ae 0x247400e839f0e12) (w 0x15c258831503ba 0x12840fa41dd87e2 0x7d457381dc83eb 0x7d6010894a83bb))) (q (q (w 0x5a21cfc2350f89 0xe7c37944759122 0x78c1f88244873f 0x11742be4245803a) (w 0xf9c1f6859a8a6f 0xe361c6878a87db 0x15f628185d309d5 0x1e14384c18f0da1)) (q (w 0x13ac27385d305da 0x19e425182f30262 0x1e1438486f0907f 0x19e4086883e8de3) (w 0xa1c20e4709803a 0x20fc0aa80d6907f 0x183405e843d0266 0x12d41f7844706c6))))) (q (q (q (q (w 0x642758a33095a 0x9e407f84250e12 0xbcc33c86f11426 0x19e46ae8043003a) (w 0x35e00e82f30de2 0x4ce347818f0cd5 0x20c01a82790175 0x1946264083884a)) (q (w 0x4cc03f82790172 0x19e421280d70106 0x1c2400e86f105e6 0xc542b8880a81af) (w 0x11a46c485ed096a 0x1bfc36885fd00ae 0x4ce36586bd06aa 0x15b418a81d90da5))) (q (q (w 0x4345ff41558ae2 0x111e21086da86c7 0x17f628d82011551 0x15bc36986050d95) (w 0x424255468f8ada 0x1bc654d86d88da3 0x154c3478b99048d 0x1b040aa80330962)) (q (w 0x1b2c2bd88150ae2 0xce2b686d30ade 0xcc36189390d89 0x1b642de881509de) (w 0x1b4c2bd856f0d96 0x184c36740338ada 0x4cc6be41558d9a 0x228c5f7872f059a)))) (q (q (q (w 0x1b042d6831b050e 0x1b4c2b786cb0ae2 0x1b3c00e86c70ada 0x1b3436281550d86) (w 0x1b642d686f10066 0x13a442f84e68067 0x12c62e4800682ab 0x25e2347c4a1029d)) (q (w 0x61a360c7ff0dba 0x11ae0428d7108d6 0x4a031c07b00c5 0x2ca2366c335066e) (w 0xa6c63b800b0052 0x2cac63b429b8aa6 0x24443c46f183b2 0x312237fc1850c62))) (q (q (w 0x1ac0a98879022a 0x21e2405c02302a2 0x1ac0118ad90592 0x2a2c43c42c99016) (w 0x1ac01182c90122 0x202c31883cf1052 0xb261e780231052 0x1dd2318cb890dfd)) (q (w 0x2f4431881430d7e 0x8c11881690592 0x20c403583cf1052 0x8c400e8d1e8463) (w 0x18c664c83f88593 0x30c237fc06f0482 0x741b38bc901ee 0xf2c42a87769017)))))) (q (q (q (q (w 0xec362801d0242 0x8444ba81531942 0x202c155831f04de 0x21e40b1890b030e) (w 0x1dbc011818513ee 0xf2e164823100d6 0xf2c21088bb0eed 0x202c18f893b055a)) (q (w 0x54c0b18bd11216 0x27dc0c3876f10f2 0x8c3ba8185104e 0xf2e11882c900d6) (w 0x53c30586070d49 0x301c57584cd1896 0x743ba83cb195a 0x61c07781850ede))) (q (q (w 0x8c118806b0592 0x53c4ac86a48797 0x1dd43a480f709e2 0x8c40358023003a) (w 0xc7c3668e3889e3 0x13c41b5836704d2 0x2dfc3ba876f0eee 0xb2403583cb003a)) (q (w 0xab405344f18462 0x1dcc60f830106ce 0x93c138826904c6 0x1562053c0850d06) (w 0x178428989eb07ae 0xf5c6ec89d087af 0x3e41bd82471ade 0x1a940a7822f041a)))) (q (q (q (w 0x12dc65180f716ea 0x13c4053836b06d2 0xf2c042808b0eea 0x17fc035876f0e92) (w 0x7402b83f10046 0x91a011c2c90462 0x330c2ac40a790a6 0x239c5ac852d0a22)) (q (w 0x2a7c274885901c6 0x151c28e40e38846 0x199407187e281ef 0x13a4325806f16f6) (w 0x93c3eb842310b2 0x22c32c422f8eba 0x2d2420942318122 0xaee05a82ba8593))) (q (w 0x1bda1e5c4b519a1 0xf5e0a1814d030a 0x116c1968da9045d 0x108c42c84e90fe2) (w 0x15c42bb87e90f56 0x3ac00386d70486 0x1bdc3e4814d003a 0x9e3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93546884646184802912468017012613659616143288947646486),(1,2028458860783738125051241265504263),(2,797172872199274527),(3,974962),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,164713615011443249617939263883297801052177),(12,14362001441),(14,1581239),(15,132505983910064),(17,8389353535),(18,72846304045474638944657577),(23,136128234229114510654125435729395507666950),(24,1116976274834145337),(25,74959156763271189135605788),(31,576527280139386935),(33,933921),(34,247606143921320289786875199528),(39,132505044082827),(43,639039),(46,126457662636143),(48,64878769872943),(49,6494033124102673408139),(53,516155),(56,5030607081880978312814079494258718),(59,47152829844899503268036640),(65,1026934524762792071),(76,113260301500443),(79,927837191354318991),(80,136903627759817),(81,7600842272124739649670),(83,435807790605486437398179209238),(84,131951865372700),(85,8486322025807343886504),(86,114910240563337),(90,1056882),(95,968375087236817043),(96,711654513233231905),(97,7600923336368410181665),(102,113808044376174),(107,7637776292119451017247),(108,85222285762590),(109,702645114417717281),(110,5755960647487771312176),(111,9187564041576241553613),(113,8892371100400144957606),(114,7121258451406152687760),(117,933951),(118,995394484165582994),(120,62266173752288553118916752),(123,8744801653059095150758),(143,963857191877664907),(146,4390617856507155570705),(147,125358285848733),(151,376372461775133688573368655904),(152,13490135185),(153,391236204690501154117192523804),(154,12885835886),(159,972877035583225992),(163,86871887831067),(164,1085463728135282833),(167,14362787926),(170,125359091212441),(171,125358554357967),(173,544750442628967482334200848523),(175,131956831281210),(177,96768768565387),(179,1026941675279843481),(180,1753174),(181,1080950779907203102),(184,7600635083999476064318),(185,132506453254297),(186,14027415695),(188,106114617516185),(189,34563011123713271852157127193595985952),(190,117110606110860),(192,132505715474608),(208,972895731307700371),(209,30225064158939170161885194),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,23757373539),(228,168799994806331341887158093083520920780834),(229,1085497268072161446),(231,7896138809285666750528),(232,100617193595030),(234,1116991675178483841),(238,136903090692231),(239,819750800968704134),(240,932332544376094855),(241,1572993),(242,1117005965943611470),(243,16175038609),(244,1121515066753458342),(246,277330306866150144393750085666),(247,297137347494716231541116469282),(248,927828394523099279),(250,114363102060679),(251,8597218666330316988586),(254,1085494517749522601),(257,9150449851754554531870),(259,963870386419859479),(260,23576857725379736531984394),(261,1085463729074856075),(263,86871888060443),(265,95669055742090),(266,1116998272918437945),(268,75264524628593670587252920),(270,59927343505434),(273,702645109116059681),(279,72845418403580373900345391),(280,788217355763310706),(282,309520676490623888115099762719),(283,292187399250492547794767044630),(285,360331405596942367),(289,70376663924798),(290,113811735298151),(296,2271889873847502041422045460684834),(297,1117024664419237999),(302,119309226336310),(316,1026934526373470353),(317,69823103863554299089068166),(321,8892195420977785741343),(326,100617193644201),(328,12416606359),(329,12081062034),(331,8855301933380123099169),(333,8523359645636050116774),(335,9150666030035837517881),(336,96768768483467),(337,7084369466307731963937),(340,75264487735108272215695567),(344,9187564043223428407462),(345,136903694909585),(347,4353683833213707083798),(349,933998),(350,2535600817613557697243831549624385),(351,544997684231733304),(352,1121528813870055600),(353,126456051982394),(354,47758325821928834941206558),(355,828762947891413043),(356,1121521664494370987),(357,8486470661088258408595),(360,123617129618052973334986786),(364,914281307998478367),(368,477881429524140697277063430224),(372,8855301933380122583070),(373,1121528813869990061),(374,121509457936414),(377,864778000343892001),(378,10469515325),(379,8892357563211104788655),(387,131953811882113),(389,1121523315305160857),(390,1121522214183026840),(394,11677450286),(395,9150296712868308394014),(396,932350687727312960),(397,4280162600086766542898),(398,32438948806682),(404,1117019165250486383),(409,9187564042676223008968),(413,12886450332),(414,16175136973),(416,1080969473349263407),(417,113811198828691),(418,12885418031),(419,292766964349403167),(420,1121514516997619865),(421,62676525252640),(422,1026942225639727261),(423,113258288529521),(424,1117025214175879373),(425,508950193299922958),(428,1116998272919207993),(432,64986847178252377344000064),(433,8523364137141049614489),(434,119311441690744),(443,1026934525165535377),(445,8486322025807343861928),(452,4612203982418153283610),(453,8412526041763293757582),(454,58034195288653184805371935),(455,1121528813870416079),(456,896281202871910422),(458,544997684231585830),(460,7969961829224621981831),(463,4665345435675584131636193162289184),(464,1040455773166362759),(466,4464630029828477083673),(467,1035945575999660166),(471,7969804172997873025160),(475,869296444452053106),(476,8855473082262470590575),(477,576525628791570479),(478,136903225057464),(480,1117020816129253544),(481,7932964730244871307328),(482,8892123369431062618246),(484,1116978478152376347),(485,136902151053465),(486,100617461899411),(487,12885426239),(489,105561036013632),(491,639573825356783643),(497,35667554839643913395298335),(498,9187564043225576104141),(502,1085495068377850032),(506,8892357563210836279438),(507,132505111077017),(508,495439944778039310),(509,495439394686681102),(510,85770228949019),(511,1080990367291924544),(513,131957301846209),(515,932356186829086879),(516,113813010768017),(520,123314603015258981840576578),(521,1026926830530494635),(523,1049465171377447046),(526,563016481592983602),(528,563016481593065532),(534,69822218100018308717183008),(536,136904499765393),(537,16175112399),(541,7600635083999475646511),(543,101167352037523),(544,106114617548957),(545,7342335614476781608985),(547,5755929149780385038364),(548,119311374639250),(550,4612203982418153299997),(552,132506722099376),(553,113812742463627),(557,132505983983792),(560,39881302521181481522378353767756202124),(565,7932888169051608719494),(566,20605062405910310313730373769880633369),(567,7084369463005371957271),(568,531473140380483606),(569,118761685377159),(570,1753207),(572,1080990368299081867),(573,74960485190077466081837190),(575,44131105699797613446176793),(581,122408203798455938494070850),(583,112712559599764),(584,131956831387759),(587,101167352111273),(589,4243043903368260198426),(595,1026940026482163865),(597,100617059221639),(599,40047679114757260067908356668870025248),(600,974903),(603,136902151110809),(604,7674638260566769148044),(606,50583642456138),(607,50583642456090),(608,50583642390554),(609,50033282596890),(614,10470252679),(615,8006467955569902411798),(619,125359091253393),(620,16644964481),(621,9150670553429225169103),(622,7084247865269100265536),(623,4353827965996116467737),(624,125358822719645),(625,10469916765),(632,58336500670165068162752559),(633,1884387),(635,576517382991372350),(636,33853944681719847509622818),(641,16711983320),(644,409872651033993247),(645,8154023897061214609437),(646,8855473063568490938479),(647,136904768725208),(651,15235342503),(659,576525631073607742),(661,13282160193960348950568),(662,8892375604000712237256),(666,8006404891980710797337),(667,959382729375531144),(669,136905371951218),(670,14362263653),(671,1080992019110232232),(672,1117020816129196200),(673,9187559527530716823696),(677,4169256925422611062801),(680,1040456322922438798),(688,1121528812326723753),(689,1639371844329504812),(692,9187564032779745624237),(693,131957301846188),(700,14352071353534037737518),(702,1121515068900688017),(704,4612231018861204095026),(705,100616455315591),(706,1026919682832425128),(719,4722929496051092512797),(720,69823804974949731310583942),(725,8486150854382591680561),(727,96218878451854),(729,55616786497414924738887814),(730,7600761162795520892959),(731,136905372762332),(733,1121528813870317779),(742,72542633514826559015665803),(745,1026938926567440529),(746,121502142447642),(752,131957033476281),(754,576523981604708414),(756,74957828543627195104747552),(758,1026934526239252625),(759,8486470661086043586694),(766,9150666051479267647654),(769,414381199000559647),(770,8523368657784717828230),(772,4464404833902378016800),(773,136902151151773),(774,864778000343449633),(777,309521584070639497802768932919),(779,136350046101534),(780,9187559539076260069576),(781,87421711663243),(782,8486466158039661658246),(783,12214329398),(784,4722875425365625643025),(785,64878568546363),(786,1040428282691182727),(787,3350817),(788,14499591230488700059682),(789,14647165183078376472610),(790,14610325770565971460142),(791,136905573802137),(792,70126220681068562598191118),(793,576525630402322494),(794,702630269467590716),(795,118209245339783),(796,126457662529594),(797,16711614617),(798,1035913683047768091),(799,118208171483271),(800,131956832059503),(801,864777999538143265),(802,64470154243609402300557285673486516241),(803,14942313105852063088706),(804,125358285906062),(805,8412710712440176369806),(806,1040427732599685255),(807,30226244894692669982834698),(808,12349448321),(809,1035908187906162790),(810,1116991675178483829),(811,1044962122311065775),(812,80273610948722),(813,1080944184179867760),(817,8855148809893817745441),(818,463901001410535438),(819,33853944717761840547381292),(821,702641815480746012),(822,1116972981198831736),(823,851243555451494426),(824,562985691509096496),(825,414381198463688735),(826,131948911779867),(828,864778000343957537),(830,13893214406),(831,125358755258513),(837,9187514494833112236232),(839,136903761772630),(847,684627416971264024),(854,453131393819343979041863761946),(863,517964540790104090),(864,75264524642111064458494120),(872,100617059246215),(878,124806650757288),(879,114363102126219),(885,927825093571960856),(888,69823804974949733793915039),(894,4353949547791886106646),(895,574474000225434803038468046927),(897,819735405792378934),(899,4612203982416274448413),(900,968374535803076641),(902,927821796849270862),(903,4612231017210392879163),(904,963869287847886934),(906,8855405529915917942896),(907,125903880405126),(908,4685689757393953524971057843757088),(909,1026919683100868776),(911,132505983885488),(913,562985691509030944),(915,4353823445353052389407),(917,98967590600828),(919,932345739924988055),(922,508942495779250208),(923,8707912668511236079783),(924,69823878793456725729599627),(925,1085492869354684573),(926,9187564043226448634056),(927,1121528813937524953),(928,74962256293718160435437736),(930,113810125037703),(931,6752296548333794738314),(936,1040432681274704047),(948,9150233644879191466009),(976,132502896615563),(979,576523981604479031),(980,292768064666468384),(984,1040450275608494287),(985,9150296712871999447073),(987,6752183903911110189082),(990,47153494062834282639138847),(991,7600923335263932358715),(1004,75263270087835182223073313),(1007,136905573720217),(1018,6715326474249470402630),(1019,968361341193633816),(1020,70376663924795),(1021,1035906536960811024),(1022,125359158403281),(1023,1026919682631073959),(1024,4888575734110755157158479454797849),(1025,4280162589091381600311),(1026,131956831797359),(1027,72846488431801645016768544),(1028,113813212225681),(1030,8707912668511236317354),(1031,65288783417697960520188038),(1032,563014832191496254),(1033,113812943659143),(1034,9150666051479267893455),(1035,508942495779119121),(1036,6825826766117115674646),(1037,8412692695292820635790),(1038,54408008319311277428695055),(1039,974951),(1040,4169256928722756689952),(1041,8855301932278463569979),(1042,69517404051404735983771680),(1043,106114617548942),(1045,136354878636151),(1046,1040449725382910157),(1047,136353804632183),(1049,7637848342013284106256),(1050,113812742217870),(1051,968374535870169230),(1052,563016481593196636),(1053,66498742214450520209424524),(1054,7084252354570109820987),(1056,118211527385238),(1057,7637744773519330754606),(1058,4353823459647710224415),(1059,136905372475561),(1060,58337164568266199873568790),(1061,132506990739663),(1062,8523422700980246069390),(1063,1121523864994062489),(1064,576525630871887903),(1066,1121502420356202632),(1067,13960290457),(1068,16175005903),(1069,118208171548814),(1070,716157013415608374),(1072,113811198828698),(1073,4353724365611158724633),(1074,8412584595705207955609),(1075,55011991514685236757053486),(1076,127008761110697),(1077,38689795484595757036855313),(1078,16175005897),(1079,833266547921461338),(1080,7121294485151041167390),(1081,74962256293718157952106630),(1082,47153494035810481221148689),(1083,864771402066083904),(1085,716158662817660986),(1086,517963990765748250),(1087,106115221586076),(1088,113813010899089),(1089,1040449725382910154),(1090,8523368657784717525126),(1091,927820695726858321),(1092,4243165518152532975647),(1093,508963937799643153),(1094,684613671666475032),(1095,100613233688623),(1097,7600743172038122463310),(1098,1035941176878686272),(1100,131949516464240),(1101,70376126865470),(1102,963875879279656982),(1103,71335109796399563205386415),(1104,16644055130),(1105,1040432131183337622),(1106,1121530462063755417),(1107,136349106577424),(1108,105561036013615),(1109,118761685901513),(1110,100059182260251),(1111,126457662529626),(1112,1117010365936230430),(1113,119309226680439),(1114,1080977170870689822),(1115,87421510426771),(1116,8486326530506415587462),(1118,132506520658095),(1119,788217356300238987),(1120,932341340804694166),(1121,136352327721024),(1122,117660630048832),(1123,1085473625686343855),(1124,106115221545105),(1125,16644055098),(1127,4722929492202801815581),(1128,114907287519310),(1129,869292043183980590),(1130,445710404151649353266199224349),(1131,1085494517078286505),(1132,8855148809891133005857),(1133,121508719665298),(1134,114363102503054),(1135,113813212225695),(1136,1040456872678228169),(1137,131951596937240),(1138,9150296712869919252510),(1139,8412670175095660544198),(1140,96217938968721),(1141,1026937277166231750),(1142,8154433764214355206280),(1143,1044962120432017583),(1146,1040432130981970062),(1147,1035941174596984862),(1148,126450683011155),(1150,1035913683047817277),(1152,105558955417664),(1153,1121521665568268445),(1154,927847083804196911),(1155,927847088032440384),(1156,702640711069343769),(1158,4722659247634971361311),(1161,972895731307430035),(1162,118211795427475),(1163,1035923583082487942),(1165,1080959577744744497),(1166,15436791927),(1167,1035945575932354699),(1168,16711983288),(1169,8855121781696299016225),(1170,1121523863517593781),(1171,35666521691354353029660697),(1172,1040445877024710791),(1174,1116994424628682904),(1176,14429577351),(1177,118208171557017),(1178,7084382987553988771984),(1179,4612231017210325770269),(1181,103916265373852),(1182,16175112400),(1184,4722875446807444717585),(1185,1116979576859156510),(1186,1121528812863414441),(1187,4722929496600848326685),(1188,977328953398583327),(1191,38688024583653881232490513),(1192,7896026206101245640838),(1193,6161743979463638966294),(1194,596758433233301061579059953696),(1195,1116976274834137143),(1197,1085492868750647503),(1198,113810125013127),(1200,16644751479),(1202,4353949569234174959671),(1203,95669055742111),(1205,4353683833214512390169),(1206,36574359754197344811474969),(1207,4612203964823819755546),(1209,103915594293390),(1212,1121528813870399654),(1213,517963990832963606),(1214,1085497268072218825),(1215,136353267228750),(1216,132505916866767),(1217,4243165518152532975645),(1218,9150454355355390673048),(1219,7637740263871517638790),(1220,96218408640561),(1221,96218408804491),(1222,38690090871215907775381529),(1224,4243142982560129671193),(1228,1117019164310954048),(1229,14497161361),(1230,5571448169104866164774),(1231,12953493680),(1232,125358889951436),(1233,87421443227783),(1234,132506453770455),(1235,8412683685344585105555),(1236,103915527168159),(1238,101167351980179),(1239,16711983319),(1241,515043509754858294182025461899),(1242,100616455315603),(1243,8486430085806295597103),(1244,8412683685344585539734),(1245,1040449725315760270),(1246,136904500256972),(1247,4612231018861204095058),(1248,8412710711340798935190),(1249,8597178146578054185105),(1250,936862535503962271),(1251,136903694753961),(1252,1116998273120706712),(1254,4612231017210392879133),(1255,68916926151810173283926151),(1257,136902151102633),(1258,562999986703556637),(1259,1022423230030520473),(1260,14497259731),(1261,7600923336367873310753),(1262,127008962429102),(1264,9150454358654328406168),(1265,132506453704913),(1266,87421510361227),(1268,1085494517279613073),(1269,1769677),(1271,7969961800084342595720),(1273,4722659249284775673885),(1275,10671513742),(1280,7342299581281179262993),(1281,35667111987164161644027926),(1283,1040455771153162409),(1284,136354878759031),(1285,648567828726947869),(1290,4722659249284238778385),(1292,4612095881731566354463),(1294,14765629585),(1295,576527280475324478),(1296,797233348962942992),(1297,127007620407462),(1298,270248416054075421),(1299,136903627784342),(1300,4464404833902378024992),(1301,111612242813070),(1303,1085497268139204777),(1305,125358889861273),(1309,1040449725517127830),(1310,8523368657782637453447),(1313,900821639964467334),(1314,936862535235395729),(1316,14430109849),(1317,1085494518957400233),(1319,8486497688185728516296),(1320,1085497268072161425),(1322,562999985160208413),(1323,118761685926023),(1326,4722911482202070376473),(1330,8486475169637500305608),(1331,75264635363109006095343816),(1332,136903963369680),(1334,4464621029226359300121),(1339,16644489335),(1340,113810125045905),(1341,614073271440088705760091176990),(1343,1040455772629491847),(1344,409860555399315487),(1346,1035945575999725773),(1348,1040456873080971421),(1349,100615985537171),(1352,64986515114354248252702858),(1353,544999334170386520),(1354,9187514494833246453960),(1355,4058644027621698166801),(1357,563016481593212990),(1359,1745104),(1360,1040450275608510671),(1361,4353827965996921970713),(1362,1040445326933483655),(1363,10671538315),(1364,9150666051479267508390),(1368,14497259677),(1370,4464643520833666670617),(1371,4353683833214512390166),(1372,534855082600846817327569305679),(1373,936862535235526815),(1376,972895731106177177),(1377,103916131229862),(1379,414381199000559645),(1381,1425454),(1385,792729753094414482),(1386,4612231017210057261081),(1387,4722897969753384009759),(1390,529893348768790962596945256530),(1392,98967590600818),(1393,819754099772031030),(1395,113811735699591),(1397,8412584591307564245127),(1398,788217355763310608),(1403,16712081609),(1405,616566985757461870198430220488),(1407,118761685942470),(1410,13060826292721785028658),(1411,132506990485680),(1413,972895730301067417),(1416,792727002435534894),(1418,132506453770452),(1419,14430118089),(1420,127008090284233),(1421,132506721845419),(1423,1121515068766822581),(1427,8560329705972183711912),(1428,100616455241874),(1429,127005875232903),(1431,136904500281489),(1432,1121521666105204940),(1433,1040450275608289415),(1435,9187564043226448634072),(1436,136905372664009),(1438,4612199490911677448209),(1439,16711819465),(1442,1121523315305275561),(1443,7084346957107501006992),(1445,1044962122311327951),(1446,4464630029828476837910),(1447,8486479672687237652682),(1449,9187564043224099455151),(1452,1026942225639629000),(1453,114363102503110),(1454,111611101716619),(1455,113812742332555),(1457,132505111371949),(1458,1085497268072095913),(1461,101167351849095),(1462,38690238458686994794741848),(1465,14564352146),(1466,75264044855604722401665196),(1468,16644882551),(1472,1121528813669032093),(1474,125359091253455),(1476,100615985512595),(1477,35667554893689309088047126),(1478,1121517817747218616),(1479,136904768422068),(1482,100615985504398),(1485,136904500183244),(1486,47757182105795060981547037),(1487,4612095891077415034909),(1489,4612231017210392829981),(1490,69520060742900351029821599),(1491,4612203982418153529373),(1495,16711606425),(1496,869290946491195534),(1497,20771641885501191638727450233615540258),(1498,1080962878159519873),(1499,4612230989720588820512),(1500,125359158263965),(1501,1026939476256555165),(1502,14765645969),(1503,132505044336782),(1504,8486322025257252274310),(1505,927841586246377526),(1506,4611978784841914384401),(1507,1085463728604979342),(1508,106115490029721),(1510,106115020071065),(1511,132505111232683),(1512,85770296336442),(1514,106115221594269),(1515,9150404801458388541468),(1516,128106460790951),(1522,869296444452053046),(1523,6161707950666083065870),(1524,1085481323207401670),(1525,1116991675178483832),(1527,1040432681274720431),(1533,98416425255046),(1534,4612194960923368357905),(1535,1040432681274695830),(1536,788210208669253766),(1537,8412526042313250930856),(1539,118208171458695),(1541,12886392895),(1542,118208171581587),(1544,1026919682631098536),(1547,8486326528305781686406),(1550,125908511481958),(1551,98967590600762),(1552,6530723931569323991072),(1555,8486326528305781686415),(1556,8523413693231168536719),(1557,972895729025728659),(1558,927840490828922958),(1560,963870386017198219),(1564,828762947891486858),(1566,1026942225102790813),(1567,1026942225572552861),(1568,819754099772031039),(1571,968374537145409671),(1572,96217938968711),(1573,96217938993287),(1574,125358285881497),(1575,114912791191690),(1578,810742502202261534),(1580,51133398073373),(1581,864790096045736000),(1582,7084337941660231131200),(1583,995412625906122888),(1584,96218878623886),(1586,8892118868581690892434),(1587,16443400371),(1591,1117019159747502185),(1593,100615985512601),(1594,8523328107792261324935),(1595,8523413693231168536710),(1596,100617327730835),(1597,101716571013289),(1603,136904701386921),(1607,968374535870103697),(1611,14497251484),(1613,1080981022718935184),(1615,14832705692),(1616,1646748),(1617,136902151110825),(1618,761945),(1619,65289927304997658451706002),(1621,125358554357905),(1622,96768768532615),(1623,129757808771242),(1625,4722875446807511826479),(1626,132506453770393),(1627,4353949569234779168818),(1634,96768768655499),(1636,576949579437753854169768378502),(1637,72543260834744847966658703),(1638,1080981022584717456),(1639,1117024664621293736),(1640,118760209195161),(1642,96217939026059),(1644,972895727415115923),(1645,8597218685024632193230),(1647,16174882969),(1648,101167352152230),(1651,9187347845151808798750),(1652,86869539741726),(1653,136902151209113),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,1026941675883913423),(1658,125358755676364),(1660,562982392370028573),(1661,716156463526002742),(1664,32989308600346),(1665,106114684625049),(1668,16175112368),(1669,96768768712870),(1673,1121521114201645228),(1674,62871780211568413543907354),(1678,16711868624),(1682,15436529783),(1683,963853886832238615),(1685,517946396499173398),(1686,66498447197157976588845200),(1687,517946396499173414),(1688,711654509138894875),(1690,963857191876902935),(1692,810742502202146832),(1693,1035926881885814886),(1695,4464630029828476887065),(1696,4243021385370123362333),(1697,35666521691353802938302495),(1698,32989308665882),(1699,1121523315305357481),(1700,8375353297999558828119),(1701,4722659247634904244241),(1703,7969934784534295027859),(1705,8486213926217247629345),(1706,106115489980561),(1709,4464621008333423632416),(1710,125359090770065),(1711,562985691508981786),(1713,87421711753363),(1714,8006404891980710993951),(1715,96217939001489),(1716,391843957598208031),(1718,932341891634380939),(1719,1121528813870096557),(1720,87421711687819),(1726,562985691509096480),(1727,932341341542989959),(1728,132506990280849),(1730,126457662529583),(1732,14497210513),(1734,125358822367377),(1735,125354862911633),(1736,125908444364911),(1738,127558851551271),(1739,4612194960923368480800),(1740,4612230989720387510304),(1741,34760712756848120325087279),(1745,833234654902837280),(1746,1121521666373574813),(1747,517946946456313882),(1748,94012271190042),(1750,6161892629037869097010),(1751,132506453409937),(1755,136904500183197),(1756,4243161012903638130719),(1757,4464503914743112024095),(1758,4722659249834531618863),(1759,131955220668463),(1760,9150404794861318774800),(1761,828762946549137542),(1764,6936682921528617173085),(1766,1121528813870317752),(1767,963870381855465495),(1771,136353267245134),(1772,977344347165614102),(1773,74960116241692341310070841),(1774,810742502202245148),(1776,1117019162029252638),(1777,1080962878159519856),(1778,7084067686645966045206),(1779,132506721984685),(1780,1026919682966642856),(1783,126456051982451),(1789,103916198355110),(1794,8321753115),(1798,1116971880411979792),(1801,1117024656970113136),(1802,136355548946544),(1803,1080990362393010288),(1805,1040450275608486038),(1817,113810125070475),(1818,1040432681274564746),(1819,100615985438855),(1820,5755947167478972907578),(1821,1117010365533331514),(1822,53198934853679317580349574),(1826,132504104575133),(1827,824252750724522122),(1828,9150512881256066572303),(1831,490925348692049965),(1837,1117010369292337304),(1839,74962256217145972794523792),(1842,716158112457932938),(1844,4612231017210325721117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec00bc0170fe9 0xd343f780430d6e 0xe3c27483f70912 0x1f8c3d5842310b2) (w 0x15c42ba85770fd2 0x57437b875d0fae 0x3ac00384f10486 0x6021fbc695003a)) (q (w 0x21645b18967045e 0x15dc3f487ab0846 0x2d41fb801d0ae2 0x2d412187430eea) (w 0x28a117c0eb000e 0x28e0778183099a 0xfde07580070775 0x15c43f4827f08b5))) (q (q (w 0x1eac6c48bbd0486 0x3ac003822f07ee 0x301a117c0b50e86 0x8bc09a43f78126) (w 0x9541a5878a826b 0x1adc34a819d0e86 0xd7a1a5c22f0f16 0x1e2c02181e301d6)) (q (w 0x60442c44f1845e 0x7e00f84e88303 0xd2c21a84f1049e 0x13c439a87e889e3) (w 0x8bc3c580430e86 0x1fc411a877489e3 0x10c3a180070f92 0x10ea289c22f0f16)))) (q (q (q (w 0x38dc32c8b5d0812 0x1d7428986f7135a 0xd2c27882cd05aa 0x78c3a180eb000e) (w 0xd2e117878b0d6e 0x9543f48daf0d29 0x1d0c3eb824f04ae 0x116a21dc22f0f16)) (q (w 0x13c66ae8d8904f2 0x1e2c0f18a150ee9 0x5cc36b843b045e 0x15dc3d584f10d2a) (w 0xd2c3a185710fd2 0x1e2a09ac1350fae 0xb9c6be422f86ba 0x1fbc30a834e8697))) (q (q (w 0xd762ab840c869f 0x9340108029069e 0x1962206c1350042 0x4d4206811d1316) (w 0x2f041ea89ba881b 0x4841188211069e 0x1034013811d0cb2 0x1c8c3c5411d826a)) (q (w 0x8be138822e8463 0x8ba206c14b0f91 0x17c104422f849e 0x3404260821b0082) (w 0x192c275404182c2 0xafc00b86f680bf 0x33d424480970f76 0x2ee420f84eb00be))))) (q (q (q (q (w 0xd3c1f8848f1a5a 0x1adc18082a70fde 0xb341db87e915c2 0x98c13882691442) (w 0xda41b38d550dae 0x1d74680831f065a 0x4d43eb8355003a 0x8262118648802f)) (q (w 0x5e00b8d5f0f15 0x86e09a80eb045d 0x1fe2117c0170fe1 0x5c3ba443b8ade) (w 0xa744514017840a 0x10c6be87748a27 0x102a2a3c2d70a3b 0x15aa303c24b17b2))) (q (q (w 0x145c2ac822b0b1a 0x1662115c407138a 0x152401244078c0e 0x1476166851c804b) (w 0x924102822f0ee9 0x2fa2117c043026a 0xd8c35b46078726 0x4d416b82e70eba)) (q (w 0x12846e64363859a 0xd7c16683630fde 0x3ac13881e30f16 0x93c3dd8043026a) (w 0x93c021823086c7 0x23845dc8d2c8c93 0xcd41b382a7091e 0x1924131826915c2)))) (q (q (q (w 0x1eec09a87d70cfe 0x1ce44e788848cb3 0x268467a84e7086e 0x14a4001802e8d9b) (w 0x1eac443856f05c2 0x1c3ea879b0e42 0xe00e875d05b6 0x1fbc001839b0cf9)) (q (w 0x122425184a10d6e 0x288436683d913d6 0x4d43eb835504de 0x19241b187e90f76) (w 0x138c0a5832d1942 0x1fc43e486590dae 0x26943dd40038eea 0x156c31a402f8fae))) (q (q (w 0x91c0ba85170ab2 0xcb42758017045e 0x1b5c23e87750296 0xe143f78bb908b2) (w 0x116c59b87c91632 0x10c3eb802f0e3e 0x1fc400187bb026a 0x15bc30287aa805f)) (q (w 0x1eec51e802f0fd2 0xe15d81350006 0x15bc3d5839b11d5 0xc4d084990576) (w 0x1f5c3dd802f0fd2 0x1bdc13083468007 0x20241e889c50d2a 0xc9c2b787ab02ae)))))) (q (q (q (q (q (w 0x1dd409a80430576 0xbe3eb837f0fe2 0x2d6c4e283870fe9 0x4d43eb815707a2) (w 0x1e2c00e817106fe 0x1c3f78615005e 0xbe244800301d6 0x5c605a80eb1135)) (q (w 0x5c2170c3270859 0x1bda0b8c0030ade 0x2d6c4e2838709be 0x5c43d5815707a2) (w 0x122401784b50d6e 0xdfc09a80070fae 0x179a017c9eb0006 0x2cfc1c284650a3a))) (q (q (w 0x1f5c4de84e709d6 0x5d439b41718fe2 0x834413824706c7 0x100c1808ae104c6) (w 0x139c275850f171a 0x26f40b8878b1a8e 0x1fa401781350fae 0x3bc15b86f682e3)) (q (w 0x32840e38c5f1996 0x8342208247192e 0x1c0568ae10622 0x13ac273801d0eba) (w 0xf6609a899f059a 0x7cc63d85530bf9 0x147c200843689bf 0xf64120826f1446)))) (q (q (q (w 0x137c66787e9005e 0x9060b884eb026a 0x61a1ecc34f0fd1 0x1bdc1ec8343023a) (w 0x1adc0e380f9056e 0x209c00b83b7049a 0x10c003824107ae 0x1fa43ba8003026a)) (q (w 0x743ae87f102e2 0x25c1a7411d859a 0xfc402042418dee 0x325c0a58ccd056f) (w 0xc7c57083350dae 0x2324510826304d2 0x131408e836b06ce 0x10c11984e709d6))) (q (q (w 0x4761aa8775026a 0x32840a582b71cbd 0x2b8419a86d709c6 0x28841318269063e) (w 0x8cc1b583671192 0x28cc1aa8043026a 0xcb402042b78fae 0x4d411986d709c6)) (q (w 0x1061f887f10086 0x25c20282d90ded 0x1ff45dc805f076a 0x1f5c0208d2d098a) (w 0x2884137834f026a 0x2b844cf82a5054e 0x4d4021801718f6 0xadc49683550fe2))))) (q (q (q (q (w 0x5c400184690eea 0xbc3eb811d1466 0x902017c01d0fd2 0x4d401783d7029a) (w 0x1f240b887e90eea 0x10c075842c805f 0x1042a3875c8083 0x1fc4017878b064e)) (q (w 0x1fa40b887ef0eea 0xcec0b9812e805f 0x10c07587d70eba 0x1e2c0f1831f005e) (w 0x5cc6b789c88083 0x37ec561833b0672 0x4d43eb804103b2 0x11440124041805e))) (q (q (w 0xdac63d853316ca 0x11a4722833515c2 0x4d402082710006 0x1562001c33f005e) (w 0xd8c2cb402582ea 0x4be123811d8b26 0xc106856712e6 0x4d40208271133e)) (q (w 0x15942574003805e 0x9240ec875d023a 0x2d402180eb048e 0x1b5c3ba87f1065a) (w 0xc01783690f16 0x103400b4041826a 0x1dd402187f10082 0x1dc3c540178dae)))) (q (q (q (w 0x5c127827103c6 0xbc021813501d6 0x93c1388230802f 0x1de22d873a8083) (w 0x8342b3812f045d 0x10d40bb8d2d0286 0x13a4273837f08c6 0x4d43eb8077162a)) (q (w 0x10400b8003005e 0x1dd402181350fe2 0x13dc3d54003805e 0xb6c15f40178f76) (w 0x101467a8416805f 0x2540fb85650a9e 0x9c420384510b2e 0x108c15781350fae))) (q (q (w 0x15b43f485730f56 0x10600187e30576 0x15342cb8557113d 0x15cc3d58423026a) (w 0xc3f1856d0fd2 0x10c10d8596812b 0x15cc3d584230bf6 0x1f8c15d856d0fd2)) (q (w 0x162c0fb40b58006 0x4bc6108598825f 0x1eac2118135055e 0x1f8c2b687e90ae6) (w 0x25405a85fb0006 0x1043c587f1064e 0x10602187750576 0x28cc3f78a6d0d6d))))))) (q (q (q (q (q (q (w 0xc3f187d7137a 0x1043ae801d0f16 0x149c3f440958912 0x15cc54287aa816b) (w 0x1bda097c0030fc6 0x1adc04b82e7121a 0xd443d58a3300be 0x1f8c02187d70ae6)) (q (w 0x743c581e30006 0x116c12780410eba 0x90c3f784e9026a 0x740f180eb000e) (w 0x90a09ac0410eba 0x4d45cd84a1025e 0x78c07580070fae 0x4be020875d003a))) (q (q (w 0x4bc3f4856d0575 0x1a52097c0030fc6 0x1fa404a842b167a 0x1d7400e878b0086) (w 0x10e09787f10082 0x10c21189a5002d 0x3ac3eb812f0ffa 0x740f180030fc6)) (q (w 0x1eaa00bc0410eba 0x1f8c15d857310b2 0x1f8c05a80170006 0x1d7400e81e30006) (w 0xe07580070082 0x56a003c04d09b9 0x2b0c153811f1512 0x228c0ec878505de)))) (q (q (q (w 0x5e00e8c5d17de 0x10544a085230dfd 0x99c3c480418ade 0x167c363801718b6) (w 0x1a14001878f0f02 0x21dc047807d0efa 0x2fbc63d876303c6 0x23d40ec8247049e)) (q (w 0x8a46e44017803a 0x4c1c68603044e 0x1e045a6878d05e2 0x1e1448080030f1e) (w 0x1dfc3538043803a 0x44c07f80c50dca 0x31ec0038017021e 0x1d8c0ec88f5048e))) (q (q (w 0x228c0778bef003a 0x1e041f88000800f 0x240400188c50f1e 0x14143c1877b0536) (w 0x2a443bf80ef0ec6 0x1a9c72386e503b2 0x1c108887701fe 0x1e32000c01d1146)) (q (w 0x23142918d13131a 0x147c29086a70efe 0x840848c4718c2 0x2fbc16680010052) (w 0x76400e81e31146 0x78c5b6878e8003 0xa428f8523003a 0xc0ec8b2910ee))))) (q (q (q (q (w 0x23ba003c01d118a 0x338418982010886 0x40ec801d051e 0x47c00340178246) (w 0x7640bf80171652 0x48c00e88c50efe 0xd4c3c440078ba2 0xe8c34283b30b2a)) (q (w 0x23bc0378085070e 0x31ec3be85490496 0x230450381d10402 0x11ec14e80d10626) (w 0x2cac4c58bfb1872 0x7642e880070dca 0x1e091801d0002 0x227200bc24f0081))) (q (q (w 0x1df404b86e501ea 0x9943c48685002e 0x834630824705ee 0xa3c67082fb18b6) (w 0x40ec878503c6 0x74003878d0efe 0x73c21d877c8083 0x6fc15887890b9a)) (q (w 0x1e3402082930376 0x1d8c0ec81e3000e 0x1e00e88c50002 0x25c37280f50085) (w 0x1e2434280170efa 0x318412382f704ca 0x316c06880c9041a 0x7a45a28ce10526)))) (q (q (q (w 0x1c24484930f1a 0x1d8c0ec878503c6 0x1e00e877f0002 0x17f42778cb70f01) (w 0xa3c67082f705fa 0x414381d90f0a 0x10600e87310006 0x1e343c784ef0b01)) (q (w 0x173413d82b118ee 0xa4c0d681bf05de 0xa1c0ec828d0082 0x2314001877f0002) (w 0x1cc400386a70da2 0xbe42c24041803a 0x1043a88247053a 0x7643c280070d4e))) (q (q (w 0x1e00e87310002 0xa4c14885e11855 0x1060df826719c2 0x1734028858b0ab1) (w 0x10438d828f036e 0x743c286570742 0x23d4146800103b2 0x230c2c0878e8083)) (q (w 0x2fec2e682b10f1a 0xa3c14e8b2916d6 0xa1c0ec87850e36 0x10e00e80030002) (w 0x35451d80170ef9 0xa4c3c486850522 0x6fc133826519c2 0x23d402084ef0086)))))) (q (q (q (q (q (w 0x7400081d903c6 0xd845944017851a 0x5c1088de9051e 0x76400e8785051a) (w 0x154c50340178002 0x91c14e820d0e36 0x400380170ea2 0x7439881d90f0a)) (q (w 0x15ec2b883ff0003 0x1aac2b786b4800f 0x1ae44468a92802f 0xf4444186b30006) (w 0x128435889a10912 0xd4426d40418d56 0x10c02086b48087 0x1aac0ab83d11106))) (q (q (w 0x126435889a10942 0x16b430785d88083 0x122400185bd0d76 0xcf429184a10d72) (w 0xa021c6b11342 0x128435c80519536 0x10402186b50ade 0x1ac35240418d76)) (q (w 0x2164020c0410087 0x1f431986aa80fb 0x1acc35c85bf0c1e 0x1f635286bb00d6) (w 0x293a04ac04109cd 0x1f402080951672 0x1ec203ec04110b2 0x116457f40b58846)))) (q (q (q (w 0x20e2062c4e508fa 0xeec35040c98ab6 0x8c49b86a704e2 0x165a06ac5bd0c1e) (w 0x2cdc35c80d50192 0x2ee434d86af0006 0x139426280c5072e 0x2d435586bb0d62)) (q (w 0x2fba05ac04100fa 0xcb435240c5850e 0x1314268869b0842 0x1ac44f186b9134a) (w 0x2d635d8003016a 0x2d4064cb3709cd 0x1f6020807d0d62 0x2d633b86210d35))) (q (q (w 0x1acc18a86050d55 0x3562b685710ade 0xc94075cda70005 0x6140a181530d36) (w 0x47e35286a70d46 0x20dc64781530169 0x1a9435381e3023e 0x2d603e86b5001e)) (q (w 0xd4a08fc1191571 0x32cc291823d1b2a 0x47c35186650d66 0x1aac350891b082a) (w 0x234045804d0cee 0x35405a806f00f6 0x1f435a80410012 0x2d635381e30086))))) (q (q (q (q (w 0x47e05a87f70305 0x61a097ccd90d3d 0x4ba09ac0b50fee 0x1fdc08f813508e6) (w 0x90a05ac041016a 0x259208fc1e30086 0xe8421c86a309de 0x1acc18a8a571666)) (q (w 0x3562b6857101aa 0x1ac433c8a8909cd 0x47a097c0b50082 0x1f435a804101aa) (w 0x1aea08fc0030086 0x10c03e86b505c2 0x4bc2e486a30d4e 0xc08f85c50d66))) (q (q (w 0x68c680411f8d4a 0x4d62258ca6825f 0x1aea0adc3e70a85 0x19fc34d86af0e0e) (w 0x1ac4001809502b6 0x1a9408f801d0d46 0x25602084eb00fa 0x139a0b8c04109d5)) (q (w 0x1f404a81710552 0x1fe204ac0410d62 0x10c020800301aa 0x1f435a86150d4a) (w 0x1a8c04a86b90b86 0x169a021c11f003a 0xa2c2108da70976 0x6aa03ec5c30b5a)))) (q (q (q (w 0x1a7a04ac15302a2 0xd5445440d582a2 0x5d637586b282e3 0x1ce34080730e9d) (w 0x5de35a80f90eb5 0x7520e8c43d0ba9 0x1eba10dc1c3037a 0x140c57d41e583ca)) (q (w 0x1d84308875a844f 0x2162114c1e3003a 0x184437a422f8912 0x183c35c42318df6) (w 0x183c3af42418d76 0x184435d42658ec2 0xa3e0798042851b 0x12e2148cc670901))) (q (q (w 0xa4e1598cab096a 0x9960f1801d04c9 0x1f9215bc927029d 0x60215dc7e70c1e) (w 0xda40f141818846 0xb8630887c6857f 0x740bb80f90519 0x2ed2146c22903c6)) (q (w 0xbde0e181bd0382 0x1de2189c9f71cc9 0x12fa19cc7730c22 0x16dc5dc84c50c7a) (w 0x1f3c3e288f915ee 0x17e407c828b1406 0x740a780030bfe 0x260c361433b83c6)))))))) (q (q (q (q (q (q (q (w 0x1d4c2db84c51702 0x53c001833b0eae 0x2e2a19dc1e3003a 0x1dac3b3877101f2) (w 0xc2fc833b0e92 0xcee0f1801d029e 0x14bc4ee873f0191 0x32611981e3003a)) (q (w 0x2164542893d1379 0xcee064833b0846 0x21644368a4f09cd 0x326064833b0942) (w 0x8b428880251c79 0x11641b4847d044a 0x56c1c289cf04ea 0xaa459f83070a7e))) (q (q (w 0x271c5c6850f0806 0x128427389eb09d6 0x2e32012c2f703c6 0x17fc2fc84e71032) (w 0xc114828b03c6 0xb8617087cc8677 0xa3417084cf0675 0x32419c8025029e)) (q (w 0x960f1801d0006 0x2e043528ac70d35 0x1abc21e85b7098a 0x74021814f0d62) (w 0x238c012853b03c6 0x13d42d24025804a 0x131430140c989f6 0x7541888650851b)))) (q (q (q (w 0xd3e0f1801d0677 0x1bc03a820903c9 0x93c13f88a7047a 0x78c2ff85fb133e) (w 0x1d601284d90386 0x259c07180a31a55 0x2ee4145896d0c2e 0x17e40e588cb0006)) (q (w 0x99416d82330bfe 0x53a051c0250482 0x78c00e89a51322 0x28a071c26505b6) (w 0x3602051c1bf0386 0x38a0e5c1e304fe 0x71c0e188cb0146 0x73415d80030482))) (q (q (w 0x28e0e5802504ca 0x9fc071c435003d 0x16242c5801e8413 0x78c00e8b26847b) (w 0x28c11ec23d0a8a 0x9940e682bb0466 0x8f2051c02500ea 0x9940e682bb0466)) (q (w 0x1b6211ec02500ea 0x163c450812714aa 0x70c0f1828b133e 0x232c01287f304ca) (w 0x73415d80030a62 0x18c21b0c02504ca 0x73415d81c70bf6 0x39240f2840f04ca))))) (q (q (q (q (w 0x1d41b085910846 0x28c012823d0396 0x7419d802509b2 0xada03ac02503c6) (w 0x99400e85ff0bf2 0x9f41b582cd0482 0x9426c807503c6 0x269403b833e8147)) (q (w 0x6f40dc81bb0146 0x1d401284d904fa 0x151428d40a383c6 0x164c05181cd0576) (w 0x9941b581f30402 0x78c01284d904fa 0x136413e82bf00ea 0x960f1802500ea))) (q (q (w 0x3aa03ac4d9196a 0x2f245e6831f0792 0x940f188cb04ca 0x13640f18b6503aa) (w 0xc33782be8147 0x9dc5838bb90792 0x232c13280750146 0x86a03ac4d903c6)) (q (w 0x267c0ea40a38382 0x78c6268cd10b1a 0x340a0ddc0a31466 0x159c0dd41cd84fa) (w 0x9405180750aca 0x6c407407589b2 0x75417f813d0282 0xe140e5846703c6)))) (q (q (q (w 0x28c0dd8cb51466 0x379c0f18cdf039a 0x1d466f8541067a 0x78c01284d9039a) (w 0x6c46d813c80eb 0x2cc1df803b0016 0x334427384eb11da 0xc2425a8ceb096e)) (q (w 0x78c01280750037 0x1d61478d26804b 0xdac1008b1b18f5 0x9418a84d904e2) (w 0xd3a0ddc1e30bfe 0xc5426c8271133e 0x6ec0f185ff004a 0x110469880ea8397))) (q (q (w 0x232c18f81d51142 0x9940bf8369133e 0xc5426c81e304e2 0x3ae0dd85ff004a) (w 0x317c12380fd0351 0x13541e282250416 0x5cc62581d50e3e 0x267c0e58cb501c6)) (q (w 0x6ec0758617057e 0xc5426c80a304e2 0x28e0f185ff004a 0x203a071c1e3096e) (w 0x12d467582ab1896 0x98c1378231176a 0xc24071827104d2 0x78c2ff8025062a)))))) (q (q (q (q (q (w 0x179c05140e38146 0x3ae0f18367055a 0x3e4244897b0005 0x7405184a1029e) (w 0x3ac170822903c6 0x9a41318bb5060e 0x17fc012831504e2 0xc5413888e303c6)) (q (w 0x38c0f185ff004a 0x17fc0128b108377 0x8a42fc89528397 0x3bc0eac2470bfe) (w 0x9418a836b059a 0x7520f2c1e30bfe 0x34c513814f01f2 0x22c0da81e50306))) (q (q (w 0xb3418381cb0122 0x238c114823106d6 0x17fc0128315003a 0x6ec07180a303c6) (w 0x2dd46b7837a81c7 0x72e1b58369108e 0x342405181e3003a 0x9418a80e30376)) (q (w 0x34240e540e38bfe 0x9418a801d04e2 0x6ee05181e30bfe 0x12dc1668075014d) (w 0x9418a85f906d6 0x38c05181e30bfe 0x2f52053c1bb0452 0x6ec1318bb5060e)))) (q (q (q (w 0xc540f180a704d2 0xce20e5c5ff004a 0x2a4114831f1a82 0x6ec00180e30396) (w 0x29c131830706ce 0x17fc012831503c6 0x3ac6f440a78376 0x894183836b04d2)) (q (w 0x78c2ff8025062a 0xb22071c2f7014e 0x28c07180a705ee 0x8945ba40e383c6) (w 0x29c051836b06d2 0xc540f182711a12 0x38c075c5ff004a 0x61c618831281c7))) (q (q (w 0xce451282310377 0x81418f83350152 0x12d40f1801d014e 0x78a054c0a301c6) (w 0x89415f41cb86d6 0x29c07581cb060e 0x8fc054836681d7 0xc1c05382691822)) (q (w 0x38c25082f704c6 0xc5407582710146 0x960f185ff004a 0x2ef41c0838309a9) (w 0x9406640a386ee 0x2a60128242814f 0x1832066c0250ff1 0x1b1c3c780030b3e))))) (q (q (q (q (w 0x16d43be40e3804a 0x337c1768d5c81d7 0x75601283ba8397 0x1ebc3d182350ecd) (w 0x8c3bc41e383aa 0x1a440ca87868047 0x38e071876283cb 0x82e012856f0b0d)) (q (w 0x86e33d81930ced 0x86c0ce81950d39 0x8a61938da68437 0x2142118ccf90d9d) (w 0x444a423d804a 0x90621e89be847f 0x7ac14582cf0089 0x7ae1338d0a808b))) (q (q (w 0xaca121c0250f4d 0x26da132c4a1163e 0x9401f428f804a 0xade012835e807f) (w 0x177a15dc0250bb9 0x942ec42bf804a 0xb3e01285da8593 0x17da170c0250be1)) (q (w 0x942f942f7804a 0xce601285f4860f 0x161a19dc02506b5 0x94486433d804a) (w 0xd6e0128946869f 0x167a1afc02514b9 0x944674361804a 0xdee0128a1e86c7)))) (q (q (q (w 0x32ca1bfc0251429 0x946de4381804a 0xe360128ad68707 0x352a1cbc02514f5) (w 0x9435643a1804a 0xede0128718876b 0x179206ec02501b9 0x944f943bb804a)) (q (w 0xf260128644878b 0x253a1ebc02510d5 0x9403843d9804a 0x1c66e08684804b) (w 0x1dca10bc2170f51 0x12a414844019046 0xbf44528349021a 0xd2664d844a8523))) (q (q (w 0x2a2201c6410151 0x37bc054440d8b92 0xc38386c6882f 0x1e3c3c0818302a2) (w 0x61a21dc3c30ec6 0xf0e1e1843b18ba 0x10ee3c08a550d8d 0x1d8c14588bf02a6)) (q (w 0x12c43c7828b133a 0xf0c4c581c70ec6 0x2f021e1cc0b0006 0x110e004808b0422) (w 0x37222dc8950151 0x19ac6b38163049e 0x2d40cc890905aa 0x45c08381110446))))))) (q (q (q (q (q (q (w 0x674235801481bb 0x45c06e8cd50fee 0x5cc34f40dd8222 0x6cc569819d050a) (w 0x2545768717036a 0x2440458085181a 0x34c43a8aec812b 0x242405a84a30902)) (q (w 0x2140458091012a 0x25606e8183030e 0xa6a05ac25d0775 0x29dc05440dd83b2) (w 0x1ac011876a822f 0xa162e280a88047 0x2a2231c5c50199 0xc1a235c61f04ba))) (q (q (w 0x29dc23544738ab6 0x187c05a44a98942 0x2a205ac4a9029e 0xfac41d44a99166) (w 0x9ac042824a87d7 0x974254426b83a6 0x12be05a80028953 0x210c3a744b793d6)) (q (w 0x11aa25cc56f0ae2 0x139c26b8499105e 0x139a235c757165e 0x1a040cb86a31466) (w 0x12dc361875708d6 0x12ee317882e88d7 0x9d40598be50281 0x15bc25d80a88167)))) (q (q (q (w 0x11943ad8ac104eb 0x28cc1c2843508b2 0x1d5c098861f189a 0x4dc05e41318e9e) (w 0x10445d940bd86d6 0x1cb418f83390b62 0x9bc3ad82951792 0x2f4127827f19e2)) (q (w 0xfbc4f584b50ebe 0x189c3a7813107ce 0x1d54091819f0146 0xd543b0874d0e02) (w 0x2940bf846b098a 0x2f61dd8002814b 0x4442be4131829e 0xc4c04087030262))) (q (q (w 0x1d3c3ad80630ade 0x328c212843515c6 0x187c3ab8b9b137a 0x18e4cf84b7014a) (w 0x1d84040c4210005 0xda418f846b098a 0x2eca031c0630ebe 0x13542278a9f081e)) (q (w 0x11ac3b0874d0e02 0x9fc3ad824f096e 0x9bc3968cf1052a 0x6ea098c75f00c6) (w 0x4c45cd8265015e 0x29425b806319e2 0x2b44d140638eae 0x13ac47683bf0076))))) (q (q (q (q (w 0x2961e584b50612 0x1d6c39685710179 0x2be30f8cef04c6 0x187c3ad84b90179) (w 0x1d72098c053029e 0x1d3c2bb81378776 0x924396813110b2 0x23b417f8be5015e)) (q (w 0x1d5c3fe8cd10076 0x40c42d814f0c3e 0x61c67d8c9f00a6 0x18c34081970d46) (w 0x2be361846b030a 0x2be05784af09d5 0x1a8c30f84a909d5 0x1b0c0318681032e))) (q (q (w 0x219c0ea874e8263 0x33ec07e8103011a 0x2b430f8c9718be 0x4c43fe80af19a2) (w 0x1a8c052882f0eae 0x11ac0318681032e 0xebc42e40a58d86 0xbfc0528469020e)) (q (w 0x1ff466880ad11da 0x65c35180af0262 0x11ac3ab80630d02 0x2e8c3a440638d86) (w 0x2cc1b583090ebe 0xc2758cab08ce 0x13143b087570946 0x1d3c13a875a814b)))) (q (q (q (w 0x32ac212843508ca 0x1a04052861f0eae 0x13ac0c586a3031a 0x18c37086c308d6) (w 0x1b840c586a30952 0x18e30f86c300c6 0x53c3ad856f026d 0x116454f8ac1086a)) (q (w 0x1d3c6ae861f08be 0x1d5c0c786e106ee 0x664351819b0d02 0x29636180630e96) (w 0x187c05284a9192d 0x18c3a581990d46 0x1d5c6c740638d86 0x2c40b340a580c6))) (q (q (w 0xe601c8bb900d2 0x1d22034c4af09cd 0x9840a082cd0ce2 0x1d6c2598857077e) (w 0x1d5c3a581731772 0x29434080630ec2 0x1443af40af80d2 0x10dc2b783bf10aa)) (q (w 0x2bc3b0861f0eb6 0x1d3c03483e7014a 0x30f43ab806302e6 0x14603480630eae) (w 0x144057c4d31899 0x146031875700d2 0x33ec0c1816500d1 0x1d7a034c06300a2)))))) (q (q (q (q (q (w 0xc9c00184210c76 0x1d8427384c50e92 0x1440c1812b025a 0x139a058c06302a6) (w 0x4ac058874b11da 0x54c0c18129025a 0x1a6028806300d2 0x27c3a482d900b1)) (q (w 0x2b8c43287530882 0x13140b7816d02ca 0x14407384e719a2 0x18c03486e10546) (w 0x16625780a50eae 0x27c12c8be70059 0x2f9409584410e5a 0x2ee41b383b3077e))) (q (q (w 0x187c27384eb02de 0x1d6c2b782a300e6 0x1d5c03486e102e6 0x1c0c05286810e9e) (w 0x18c02880e100b2 0x1d5c5c2402d895e 0xb4031805101d2 0x3a43ab8157015e)) (q (w 0xb6016806300a2 0x13ac028cb3f09c1 0x16603184af0eae 0x1d2c4f0831f0101) (w 0x1d7c34084c5033a 0x1d5c02c8d8d09ce 0xb435180630ec2 0x15c40544059895e)))) (q (q (q (w 0x1a0405a8d8c80d3 0x1a8c0318757033a 0x15bc54d402d805a 0x107c217874f0eb6) (w 0x1d5c27384eb1772 0xc043af87610c3e 0x1d2c031833506ce 0xc05a8059005a)) (q (w 0x16667984e6805b 0x2ee4269841f19e9 0x974273405980b2 0x18e3ab825d187e) (w 0x18e0318a77014d 0x1d6c3a7856f022d 0x2ee426889e3083e 0x187c3ab84e709d6))) (q (q (w 0x2d40284073895e 0x1d5c0398db70006 0x1ce61f84e680a3 0x187c3ad856d0151) (w 0x27e6f780818eb2 0x1d82052c5730151 0x2be6e682cd1afa 0x2a2058c9031b6d)) (q (w 0x52c3e540b38aea 0x3f61078da681cf 0x317a073c0e70db1 0x40e233813d1486) (w 0x45e17f83050021 0x1aba094c5710479 0x4ae34686cf032e 0x316c69c819b1bb9))))) (q (q (q (q (w 0x4c66df80a8825b 0x1b62094c5c90251 0xf4a09bc6970336 0x1ac05241418aee) (w 0x5962b78772814b 0xaea0b3c5ad06bd 0x15bc36a416d8b5a 0x62e2b7875a82df)) (q (w 0xb3a0cfc0910c99 0x59c3bc41bb8a46 0x9965e884be84b3 0x1dac3bc843d10f6) (w 0x2d213acc4b0286 0xd9c2f3831f1b4e 0x25bc36c42958612 0xa5614a875f0fe6))) (q (q (w 0xa8e1b382ad10fd 0xa8c17f830917d5 0x377214ac179052a 0xa8e17f872b11aa) (w 0x16cc0778dd9101d 0x1d4a156cacb02f2 0x262c0e382ad0dfa 0x16cc07780cb02b2)) (q (w 0x23241b3887f0556 0x50c2e382950546 0xa5656581791896 0x54c6b189870b41) (w 0x9d4625829513ae 0x1e3a13ac1691596 0x1e9214ac2f5107a 0x70c62042a39096)))) (q (q (q (w 0x1dba155c1c1037a 0xb6605482ad80d6 0x34e217fcd910151 0x93c12a859b086a) (w 0x13fc0e081bd0386 0x16f400142558a02 0x9543e943058fb6 0xc9c1c1425584ae)) (q (w 0x2484166872b0ede 0x195c18a8255060a 0xab462d84ff09fa 0x9560e181c1037a) (w 0x28242e589af0f69 0x70c12a83059a76 0x1f4a12ac1c1037a 0x13fc2b685730546))) (q (q (w 0x95416c42a38a02 0x6f40e08d3b0546 0x10d414042d98386 0x7040de85911a12) (w 0x1f4a140c50109fe 0x195c18a828100d2 0x13fc27e825505b2 0x24846ed4255855a)) (q (w 0x7040de81c3059a 0xc3425a85028503 0x1d5c01f87da85b3 0xab6156825505b2) (w 0x13f4151851b0f9d 0x128c56042d989fe 0xc697876e8613 0x70c62d82810eae))))))))) (q (q (q (q (q (q (q (q (w 0x95416c81c70382 0xc5212ac2ad037a 0x70c18242819b7e 0x12aa156c1c1037a) (w 0x22f412a43058236 0x7415580a8861b 0x173c5a587b486ef 0x1d5c27f84fd055a)) (q (w 0xddc156c255003a 0x350c388437784aa 0xa8c16c8c1d038e 0x1dbc001828b06ee) (w 0x95400e82ab0eae 0x7040de8c55055a 0xaac03443838386 0xab421987d3003a))) (q (q (w 0x9d44a842ad84aa 0xb643e78c1d03b6 0x25c43083770546 0xaac0e082ad062a) (w 0xc12a8383003a 0xa8c0ea87a48547 0x95400e82ab062a 0x1ed44d787da855b)) (q (w 0x743ab85cf0b86 0x128c18842d984aa 0x103c69c84eb1192 0x1f4c1c383f906a6) (w 0x13f40e1830d0a32 0x7427f81c1037a 0xab415187a504aa 0xab21a9c9af05b2)))) (q (q (q (w 0x2992186c2d9061a 0x10e44f083530946 0x195403e85a7063e 0x1dbc3e180030516) (w 0x6f41be81c30e56 0xb6400e87570382 0x15bc4d787db04aa 0xa8c3d2830d0fa6)) (q (w 0x2784184881c861b 0x169c18f84391aaa 0xc145865500fa 0x70c395876f0f86) (w 0x743ab81c1037a 0x1f6c12a82d9055a 0xc3415187a5135e 0xaac15182d905fe))) (q (q (w 0xa1203ec255003a 0x1f40ab41bd8aea 0x15d41ea86528383 0xfc402b80b28387) (w 0x2ce03e8d5c80af 0x1d8a12ac91b0f51 0x1f12142c29505ea 0xe0214ac7c70ada)) (q (w 0x2014054425784ae 0x13ac22c81568547 0x2762155c07d02aa 0x55e03e815708ae) (w 0x33e067844909d5 0x55c067847709d5 0x55e03e8bba819f 0x300a156c07d0cfd))))) (q (q (q (q (w 0x6d216cc07d0882 0x1f41c242f58216 0xc3603e84a685ff 0x26e21a9c07d11cd) (w 0x1f44d0437780fa 0xe0603e89e286fb 0x299a1c1c07d1035 0x1f44de438580fa)) (q (w 0xf2e03e8a328767 0x42009c07d0025 0x1f4006401180fa 0xf4e03e8b36801b) (w 0x26921f7c07d1661 0x1f439f43f980fa 0x108603e884c8823 0x2baa219c07d0e35))) (q (q (w 0x1f4655444980fa 0x115e03e895a889f 0x300a22fc07d16b1 0x1f44e0446b80fa) (w 0x129e03e89ce88ef 0x36da254c07d1b49 0x1f46c744af80fa 0x12e603e8c10896f)) (q (w 0x269a25dc07d0ba5 0x1f426d44cf80fa 0xd3603e834c89a3 0xfd226bc07d1771) (w 0x1f41c543f580fa 0x136603e8b748717 0x5ca10cc07d0431 0x1f4325417380fa)))) (q (q (q (w 0x137603e8cf489b7 0x104a13cc07d04f1 0x1f46f4441380fa 0x138603e87fe89bf) (w 0xe3a271c07d0a59 0x1f4218438f80fa 0x13de03e85ec8863 0x17a06fc07d01bd)) (q (w 0x1f439e405f80fa 0x13f603e86c089f7 0x13c2093c07d024d 0x1f40aa44f180fa) (w 0x20e03e808282ab 0x16da27fc07d165d 0x1f4544450180fa 0x72e03e81ca8a07))) (q (q (w 0xa4a03bc07d00ed 0x1f45cd429380fa 0xaa603e82a88a23 0x313228bc07d1701) (w 0x1f401c451980fa 0x16603e80588073 0x2c2039c07d00e5 0x1f408b40b180fa)) (q (w 0xdc41b989be80fb 0x33c70d41178f3e 0xf941f780cf9542 0x5e45e682d887cb) (w 0x9c45a942d984e2 0xdc41b989648a37 0xdc41b785088a3b 0xc2e4851c8a3f)))))) (q (q (q (q (q (w 0x1284067451d8eca 0x149e33e837c8a43 0x130c37381430309 0x130e1b8836f0a3e) (w 0x1d32294c26d0495 0x1b9a296c51d111e 0xdb41fd45338a12 0xdcc2d4453b86de)) (q (w 0x1e4a29fc00306e2 0x1b9c0c38119017a 0xd1429d806f00f2 0x1e628e874d003a) (w 0xe6c06784990705 0x741a280bc8707 0x94205ec51d0e9a 0xadc41082bf0532))) (q (q (w 0x16f4173853f0b46 0x1284251879d0d52 0x2f43c980cf0912 0x1c2c1b980790f22) (w 0xc3bd837506e2 0x14743a6801d068a 0x15f434340798a0a 0x1b24384819b0232)) (q (w 0x1dec25084e70a06 0x2f628e874d003a 0x2f43ce85bd0a59 0x14b203cc0790006) (w 0x1ccc03c87930b8e 0x131427440798006 0xdc41b78795097a 0x15dc3cc87910846)))) (q (q (q (w 0x1e639980790ae2 0xd1403c81bd0f2d 0x14743a6801d0e66 0x16f408b40798006) (w 0x1b9a08bc0030f3a 0x171c053851f0de2 0xc28e874d0f26 0x2f421641bd80f2)) (q (w 0x1ac00e877b037a 0x1b9a035c51d0e9a 0x1e428f84c3012e 0x1ac2b780bd8f22) (w 0xdbc04b853280d7 0xfea0dec07906e2 0x1bc0de87910ade 0xdb4035855311ea))) (q (q (w 0x1e428e874d06de 0xac46898b8e80d7 0x1e644bc81eb0a5e 0x1e7c193879500d6) (w 0x1d9408b801d0ef6 0x1e428e874d03b2 0xc2e280a480d7 0x1ac3cb8765017a)) (q (w 0xf4417f406b8f2a 0xf3c22d40798726 0x2f60e98528814b 0x2a2c71b8d7110ed) (w 0x5060a0877c822f 0x2aa0dec2250971 0x64437240ab8372 0x74e10d86a70d0a))))) (q (q (q (q (w 0xf12128ca1d06f9 0x8cc15142998332 0x53c2518e1a857f 0x3bc07980fb0d6a) (w 0x8dc1a743458eb6 0xa7c3ad8171068a 0x1dda0b8c2bf06aa 0x8c054423795aa)) (q (w 0xd560118416868b 0xa5a15ac0230569 0x7fc09e436d896e 0x38607084a313de) (w 0x22e20ffc8a30629 0x15d41a2436f8466 0xdce01183ba86e3 0x1ad21bac0230805))) (q (q (w 0x8c09843bb8326 0xf3e44c87ea8263 0x7fa1fdc10108ed 0x7fe01186411b7e) (w 0x95220bc2db1a55 0x12cc26b42559182 0x12ce52a87ec88b7 0x1b543e384cb0fd9)) (q (w 0x1f1a25cc8b702a2 0xc243dc44bd8d7e 0x34c0a18003097a 0x1ca25cc4b9116e) (w 0x2e240bb87c71bb2 0x12f600184b902a2 0x1ad43dc81670fd9 0x150c1f383ea8987)))) (q (q (q (w 0x130c3f584af199a 0x5445c4875b097a 0xf9e25c80030f72 0xa066b38a790501) (w 0x546011815107ce 0x10245228a9f00f1 0xc544028dbf084a 0xa06011828080f3)) (q (w 0xa0406588e900f1 0x9543c440798046 0x27212ac023003a 0x100412a8641076e) (w 0x43c3c481890ee6 0x65c007800b003a 0x1b5425c86b50d26 0xf1204ec15100f2))) (q (q (w 0x19bc1b3418985aa 0x6243c48d2b059a 0x1d6c34981970296 0x1ad404e81770ee6) (w 0x1b543e387b90972 0x1e6001815100f2 0x1e40a183890fd9 0x1f1c3dc81510daa)) (q (w 0x20b440240798006 0x133c20c88dd012e 0x7fa04ec0790222 0x1e4088809d18f2) (w 0x369c19687ec813b 0x30340c186d50286 0x1e43b981110006 0x1b5203cc09d0eb6))))))) (q (q (q (q (q (q (w 0x385c1a2409d8966 0x52c3db829882a3 0x743c486d50802 0x8c03c80a88297) (w 0x2a2c3ad41898962 0x43c0a541898312 0x1f1c0c484b90d6a 0x2a4258875a8297)) (q (w 0x1dcc011814b00f2 0x2a6011860880f3 0x9e405d80390171 0x116c0aa4039884a) (w 0x52e19387ec8177 0xc5205dc0bb00e5 0xab41db869307b2 0x171c70b87b90e2a))) (q (q (w 0x743c48003001e 0x1c541da41898046 0x19d400e8789001e 0x7fe3b980790dea) (w 0x1e437a86750769 0x743c48773064e 0xb7410b81a284ab 0x142435a804705c6)) (q (w 0x95407f8a810676 0x1f440ff87b9087a 0xc9c0c482350006 0x1e243b980790dea) (w 0x3fe01187c7003a 0x11b20c4c0230545 0x14241ed8471091a 0x171c21e80f50c06)))) (q (q (q (w 0x1dcc37a87c70fa2 0x1fb20d1c06b0d6a 0xdb435a40ff81fe 0x1bd407f81ff8326) (w 0x3fe00e878900f2 0x1d6c03c89490de9 0x1f1c001843d01fe 0xa3210bc4a30f72)) (q (w 0x1f1c0018255887a 0x139c03c86f50ee6 0xefc26e4279842e 0x27bc070803b06f2) (w 0x85c13c87b90202 0x1dca070c00b096e 0x1fac16d896b0516 0x100a080c5c90942))) (q (q (w 0x40427380730a06 0x3fc3ad80030b92 0x1e437a80e10d6a 0x180c3b940738046) (w 0x10f403c86f5098a 0x1f1c00180730f72 0x3fc29a84e681ff 0xc3e380730f72)) (q (w 0x1e437a80e10d6a 0x1dcc14582b480e7 0xd843b940e18b92 0x1cc36a87c70fda) (w 0x3fe6df823c80e7 0xada080c0730005 0x8c3d442178046 0xa06011833a84f3))))) (q (q (q (q (w 0x28a2146c0230571 0x8c4aa42998046 0xade035848a8547 0xdea15cc06b0c8d) (w 0x8c5db42dd8046 0x1ae035866685c7 0x10b218ac0230719 0x8c1e4433b8046)) (q (w 0xde6011881086db 0x5ea1bdc02307b1 0x8c01f417b8046 0xce0118032807f) (w 0x7520f1c02303c5 0x8c40041d58046 0x1a60118068871b 0x1032147c023051d))) (q (q (w 0x8c15f43c98046 0x8e0118170857f 0x51a003c01d000d 0x5fc06b414782fe) (w 0x45e00e811681af 0xaa20b8c01d12a1 0x145c28042a98846 0xf9e00e847a87b3)) (q (w 0x2612120c5c10481 0x17041c643eb803a 0x100648f8804871b 0x1a62141c28305e5) (w 0x3321bdc78f06f6 0x24741a24403800e 0x10665bc8344881b 0x10b617984f70cf1)))) (q (q (q (w 0xac222dc5c50689 0x1741a242b183b2 0x11c6166828088db 0x13a223dc0690fd9) (w 0xfc4468848b80be 0x1714115846c891b 0x1f9c0b1824d0006 0x154029808b11ea)) (q (w 0x1d84121877888db 0x1a62236c46d0006 0x234c139878f06fe 0x1ebc236856f0fda) (w 0x262c0b1824f0456 0x1de402a80530466 0x2f1a029c1530db6 0x85a0b1c1d90112))) (q (q (w 0x15cc1a2446d849e 0x12e631c83448967 0xd120eac1d50f5d 0x8425544bd8ade) (w 0x130e391805c8043 0x132e0ee829b0c71 0x1de42658031046d 0x8de0b481d70d4a)) (q (w 0x75c010846d0495 0x77414d84c28997 0x1aec17387f28537 0x8dc265829b0e46) (w 0x5a42e38345049a 0x93c255811b0212 0x8de0eb80210496 0x8dc0e7c1cf047d)))))) (q (q (q (q (q (w 0x2c004801d068a 0x46c0b485c70466 0x740e742378956 0xeea004c00b0012) (w 0x30c00488b50ade 0x2f1c41a8373003a 0x8cc00e823703a6 0x5a40848029022a)) (q (w 0x75c01084ab0236 0x7fc46c40098006 0x5a2010c7890dea 0x3846b480ef0842) (w 0x1dca070c7730516 0x1dcc0a586751b4e 0xcac10e82f68297 0x1eb416d86aa839f))) (q (q (w 0x7fe4cf846a83af 0x267c2cc82010621 0x1df210ec27106d6 0x15bc32d42378632) (w 0xcd469c423f8e1a 0x8dc565429b866e 0x8de3c485710ade 0x38cc3a28343130d)) (q (w 0x25fc2b783ce85b7 0xcde5ff8aca85ef 0xeee3d1856f0f8d 0xf3e3f6856f0f5d) (w 0x2ffa0b7c16f0d95 0xa2c55a44218a26 0x12ae193829888d7 0x2b2a261cdd70689)))) (q (q (q (w 0x5343b144cb8b5e 0x12c41a244cf8f02 0x144e0348aca89ef 0x12c41f5827f0261) (w 0x21c06c80d3144e 0xab40bf831302b2 0x13da06cc01d005a 0x444043870d0aee)) (q (w 0xb406c8183030a 0x13da06cc63f003a 0x32844d984351b7e 0x35c44f284090096) (w 0x7401680d916ba 0x1a0c0cb86c48097 0x1a244198b5e81b3 0x1b4c4dd86ca8627))) (q (q (w 0x15dc2ba8313032e 0x154026815308d2 0x10c00e802d09ee 0x13dc01643138096) (w 0x20ea28bc01d0813 0x1b2a24cc499069a 0x1a241fc81970a06 0x145c2bb8dbf1b0a)) (q (w 0x10c1898185011a 0x2d6c26e43138096 0x1476211839b0a2f 0x147e36586d50da6) (w 0x1c34294c931180d 0x14b602c8c0d0aee 0x1a4c41984230a2d 0x14b428f81970d12))))) (q (q (q (q (w 0x11a42bb85710aea 0x9f444183c088d3 0x127c25084e308be 0x108c42c83f9003e) (w 0x1a4c0cb86d48783 0xc4c23484f68a2f 0x12c021801d005a 0x1a640cb86da8097)) (q (w 0x1b640cb86968627 0x6bc0d5855888d3 0x49c1f483e10c6e 0x3354606849f06fa) (w 0xf8658b84d6824f 0x49e09384e709d6 0x89e59f822702b5 0x9c428b8ba30065))) (q (q (w 0xc4c113846907d6 0x2b2c09380d90006 0x131427580430096 0x11e44c3422789ce) (w 0xf0406783f70686 0x89e0258acb044e 0x4ac1f4ce690065 0x4ae18985170006)) (q (w 0x128423480d9043a 0x89c021801d024e 0x4aa189c04b1596 0xdf423483130852) (w 0x49c06c82270942 0x3660258acb0086 0xab449d82250491 0x23246aa826f010a)))) (q (q (q (w 0x12e0258acb01b2 0x178c23e8515048d 0x266c527846508b2 0x128414984ff1b12) (w 0xfac0dc8225045a 0x3554152826f067e 0x1a3206cc2ad1192 0x91c1028d01029a)) (q (w 0xdac0f98683063e 0x82a093c29b04d2 0x103c28186910a4a 0x1a5c24784dd1a5a) (w 0x34e43498301054e 0xd9c127826904e2 0x644344812706d2 0x30402180590882))) (q (q (w 0x92093c04b01b2 0x123c69680030a06 0x315437a84b1054e 0x9a413882cd19ce) (w 0x96220836906ce 0xd1445a807707f1 0x9443882690962 0x3640608059024e)) (q (w 0x96025801d005a 0x127c1be82ed1439 0x139c4cd82ec81b3 0x94427340d981b2) (w 0xc2e4823c824f 0xb40128acb0ae2 0x4ae02580d9003a 0x10d426e89c307d9)))))))) (q (q (q (q (q (q (w 0x49c095866304fe 0xa3a093c04b055a 0xb400185030b92 0x49c0608059003a) (w 0x4ae02580251596 0x4c20c8c7690df1 0xfe425081910b86 0x30402c812b09ce)) (q (w 0x12c0128acb024e 0x9600e802d0086 0xc58c85c906e9 0x139c02c817309ae) (w 0xcc36a404b8946 0x39a434140338db6 0x63434b868d0d32 0xbb421b82a90066))) (q (q (w 0x139c27589eb193e 0xb4012804b0946 0x21243b340c1803a 0x9dc565823d0aee) (w 0x1ef4077807d0f42 0x129c1fd8477101e 0x11641e085c913d6 0x13ac0a3838108ce)) (q (w 0xbb400e802d0096 0x334427380c119be 0x1f600180250946 0x9bc49d82a105e9) (w 0x13ac25d88c91aaa 0x172407f40c18946 0x3fc0608aca81ff 0x24546c4800301b2)))) (q (q (q (w 0x128c2758435089e 0x74016802500fa 0x1f6012807d096e 0xc22060c4890575) (w 0x1f449980d381a6 0x5cc1a440d9804a 0x564156830900b2 0x24cc42d804d01b2)) (q (w 0x104a012c02500fa 0x2dcc243407d9352 0x65c36340d9890a 0x74a07fc0db0d0a) (w 0x2924093c679055a 0x636294812b804a 0xbcc25184d709cd 0xefc294802503a6))) (q (q (w 0xab433c418d831a 0x14a4012818d006a 0x14a40128126806b 0x9340fc84de824f) (w 0x112c1cc418d8496 0x2c07484e709ae 0x49c251810b0276 0x3b427340e9806a)) (q (w 0x128c09f813b01d2 0xd400581270216 0xd61b88aca8017 0x2dc05c81fb0079) (w 0x2de1f084e6807b 0x116417f40b986fa 0x3a608383091082 0x3a4076c0ff0085))))) (q (q (q (q (w 0xdf427380250172 0x1a0c0ce876281d3 0x54c03384988217 0x11fc43b40678946) (w 0x13b4251804100ce 0x2c01284d3181a 0x128c07f804080cf 0x940764127804a)) (q (w 0x49e09384ea81db 0x19e093806709b9 0x24cc42d80ad075d 0x67408f87f70946) (w 0x21dc00a81b70366 0x56606800b004a 0x2b649983f908c1 0x12405684d301d1))) (q (q (w 0x540a98e330c36 0x34c0ac401580ce 0x41c42d8183009a 0xc3a00ac01501da) (w 0x4f401b8c8f036e 0x2b0422e8537088a 0x15f40058025089e 0x128c27581070946)) (q (w 0x1e345d1878e806f 0x1b62024c7630d8e 0xa140248199088e 0x9427484c5069a) (w 0x10c27580030942 0x4444894037806e 0x6d42b58558809b 0x113c02681af0356)))) (q (q (q (w 0x313c1be84350016 0x5401b84250856 0x9404a83c2806f 0x1360078c8f005a) (w 0xdc0078c8f0811 0x1345658dbf002a 0x3e00a8435006e 0x127c1be80650079)) (q (w 0x1ec0058a4909d6 0x2c212800e8017 0x1b8a005c015006e 0x3aa007c6c5031e) (w 0x3a00ac8b50ade 0xa14384802d01fa 0x94156800301c6 0x1cc32d400f8016))) (q (q (w 0xbcc25180b6806f 0x94005800f03a6 0x962b782dc801f 0x2b2a01ec56d0689) (w 0x2c095404d8112 0x1ecc3c6400b801e 0x1bc3328aca801f 0x19e1398aca80cb)) (q (w 0x1be2b78101047d 0x1ee03881950405 0x2b2a04ac0b909b9 0xb4416740ad8686) (w 0x2e61338aca816f 0x2112069cda31b99 0x1eb421e850907e6 0xae432e40e98f96)))))) (q (q (q (q (q (w 0x3f64b0834481db 0x241a083c4ab0df5 0x47e3008acb03c6 0x30b427e856f1bc5) (w 0x7413180aa824f 0x1161ab80448157 0x4ae36e84e11851 0x1d6209dc8690e81)) (q (w 0x5ac379413d9786 0x1c8c0228d7c827f 0x1dda0a9cd97008b 0x1b0a074c60101d2) (w 0xc9c7348da700a2 0x360068c7682d7 0x6463ad856d0eb1 0x2ffa0cbc3250675))) (q (q (w 0xc9c1cb418d831a 0x6ce17487228357 0x1bea0dac8b10689 0xedc56541ab8356) (w 0x764210818c836f 0x6e616e8776831b 0x44c1a389890cd9 0x44e0ec83b70236)) (q (w 0x383415683610db1 0xc9c0898acb024a 0x25844618a770fe6 0x8a43f941138b7a) (w 0x1d208dc78d0ebe 0x44c066412582e6 0x2c07e41138372 0x44e001811303c7)))) (q (q (q (w 0x18340c981730d5d 0xa0f9c78102fe 0x44e08987cb05ba 0x154c14e8a4b0865) (w 0xa843a882471522 0x7e60ec81eb04e6 0x3120fdc1f11651 0x3166be8a19059a)) (q (w 0xaec1d881ed069d 0x1c142bd8505059e 0xa04198832f0b5a 0x1b120f6c7770062) (w 0x1de40f68173126e 0xa146a241ed8eee 0x2fbc35d828702e6 0x26a101c2cd05ce))) (q (q (w 0x91c66280dd03f2 0x85a04dc1d90496 0x1fcc04d824f0406 0x7b40a68009018a) (w 0x18041f8817f0002 0x26e08985771596 0xb3c15d86610a55 0xa2412d825f0c52)) (q (w 0xab43418863069e 0x5cc352835f02d2 0x376382876d0af6 0x1b140f6cbd11399) (w 0x1de42d680dd03f3 0x1d8c3bb8749042a 0x26c08986010a0a 0x46e0a6811a81bb))))) (q (q (q (w 0x53416b816b0ec1 0x82e14282808407 0x14414581250569 0x46c30082030416) (w 0x1a9c0b986c6824b 0x11ac105ce690407 0x46c092874b0f1e 0x44c300809b01ba)) (q (w 0x376139801e8137 0x5fc04d8283086a 0xc08985771596 0x21bc00287508137) (w 0x141a586ae800b 0x7640f587cd064e 0x1f32002c7cb0ed6 0x1dac00287531b32))) (q (q (w 0x26c3c081f30f96 0x1608985771596 0x147407e409b8986 0x36643d7409b8136) (w 0x1df43b387ad0e9e 0x3146d3874e8227 0x2643d7811f064e 0x47e0bf877d0ece)) (w 0x2ec3528d351699 0x5a421e89d50d8a 0x1de43bb817f0a3a 0x496002809b023e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,9150670555076612448287),(3,100612898152512),(4,12282355847),(5,1761313),(6,571996610354788217590283305126),(7,9150449838560012861473),(8,98967590600843),(9,98967590600851),(10,594273485620954064169160532001),(11,1080977170468036632),(12,14362001441),(13,16711688345),(14,1581239),(15,16174940336),(16,1080969474289303585),(17,41210936160199455203795705935687843871),(18,66528171925583),(22,12214255649),(23,4464621029226359218201),(24,1116976274834145337),(25,1117024659453141020),(26,11677909095),(27,1080939785864765552),(28,932331444797317262),(30,7919771751),(31,8121073719),(32,119311441264664),(33,14429650968),(34,309519770128300570470527647776),(36,9150449837458017976384),(37,118208037330999),(38,113809185431598),(39,132505044082827),(40,12215099446),(41,788217356367257724),(43,113807373164591),(44,14430101661),(46,126457662636143),(47,121509995208846),(48,64878769872943),(49,1117006519256457270),(50,783704957156515888),(51,132503030603822),(52,7919771695),(53,4132561611054912176172),(55,8855364972779118911567),(56,9150449851753615007760),(57,131951261278320),(58,83566574952471),(59,132505983647901),(60,131952066846832),(61,614076294640216609290952581153),(62,869293695807348895),(64,1080990366620893238),(65,113809722318983),(74,14430077085),(76,113260301500443),(77,9150670555076612702239),(78,8855139778501213118514),(79,1080990366620868662),(80,136903627759817),(81,113810125062289),(82,1035941176878743616),(83,13892501614),(84,544971293066715168),(85,126456790638765),(86,113810124988462),(87,5050916748231637384730914582872096),(88,16711803037),(89,14765203601),(90,119309226369078),(91,8295805145050632057106953153118242),(92,132503030833198),(93,13892821145),(94,1085494515534733454),(95,968375087236817043),(96,977347647512674360),(97,7600923336368410181665),(98,4685689757393031021134186086137887),(100,64878904385586),(102,7919747131),(103,127008090284239),(105,616566985868119766604704079904),(106,48060594305462168882036760),(107,932345738648887327),(108,118210788769938),(109,702645114417717281),(110,132505111224465),(111,1121528812729393357),(112,4868350295741701305783870565048351),(113,864778000343236641),(114,7121258451406152687760),(115,1116978477548396571),(116,614080523592995322428637241375),(117,7600923335263932129311),(118,1598832848935682120),(120,62266173752288553118916752),(123,8744801653059095150758),(126,16644751470),(127,7084252369418885275673),(128,16107331696),(129,547234787217611050929297162374),(131,47757034279610105242845214),(133,864770297184919577),(137,9150512907648506642464),(139,824246153520488512),(141,614076294640045456563938746399),(142,72846488535412481040113807),(143,4685746707772404037193818720960543),(146,5030634338627099968864547823157279),(147,75264155594613210767229039),(148,517976083245948959),(149,69823362217048873356296335),(150,58035080944080241179099169),(151,2028389531003455795916933943214090),(152,131955220725807),(153,391236204690501154117192523804),(154,65289927314004857706446994),(155,9150287701274698194977),(157,9150666051479267631279),(158,1035941176207597622),(159,1080990365010280478),(160,927847084273958959),(163,10469236763),(164,1085463728135282833),(165,8854955130914746064927),(167,14362787926),(168,1080990362124550254),(169,309519770608073545672737349664),(170,14765645977),(171,118761216082077),(173,9187559534127987933328),(175,131956831281210),(177,8892371088853662294161),(178,131948845064250),(179,4612231017210057252889),(180,1753174),(181,450647957696371407051991506970),(182,4612231018861204013112),(183,1080977170736472092),(184,7896075745697146716294),(185,16174522521),(186,1035941174194331672),(187,8855256894083166822423),(188,106114617516185),(189,4219117568812655255390274315624480),(190,117110606110860),(192,16174932144),(196,131956831797366),(197,1080963973576777782),(198,1040432130981806222),(200,1080990366620835894),(203,69822218100018308515627037),(207,1040427732599824519),(208,972895731307700371),(209,594258977035226017794913656860),(212,91819019944070),(213,74960116142554318320697374),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,4868253721609369587829673833005086),(218,1117010365936156702),(219,571983612040409045366091399200),(220,136347160264762),(221,1049405241550602296),(222,103915929821352),(224,14228791503),(225,69520872494198690998509615),(226,23757373539),(228,168799994806331341887158093083520920780834),(229,1085454381883727902),(230,132504104542361),(231,563000534915981338),(232,995358745675096090),(233,864778000075456545),(234,113258020126767),(235,9150512885651294593079),(238,136903090692231),(239,819750800968704134),(240,932332544376094855),(241,16643899425),(242,8486367044206531452959),(243,16175038609),(244,1121515066753458342),(245,132502896615590),(246,47152719195987746394423325),(247,297137347494716231541116469282),(248,927828394523099279),(249,1085473069352624159),(250,114363102060679),(251,8597218666330316988586),(252,5755947167478972948538),(253,62266431966168789822865551),(254,1085494517749522601),(255,869291496851210408),(257,1085473067607752728),(259,963870386419859479),(260,16174817425),(261,4888536121238534651183837466812440),(263,86871888060443),(265,95669055742090),(266,1116998272918437945),(267,35737886392352),(268,9187564034978970435768),(269,711652313672458273),(270,74962293083605374416052376),(273,702645109116059681),(276,4612203968122623287322),(277,62569364446896191171780767),(279,16174932057),(280,5755947150432784498719),(282,309520676490623888115099762719),(283,1080969474356404288),(285,360331405596942367),(287,8855364977177434046575),(288,4612231017210795745367),(289,63229301055543),(290,113811735298151),(297,1117024664419237999),(298,8153978844570387439647),(299,508963937866752047),(300,4464630027627507671065),(302,119309226336310),(306,5755947150984083882010),(309,1040427732532715665),(314,38385799291844494922913524235138654254),(316,35738154827808),(317,69823103863554299089068166),(320,35738154893344),(321,8892195421527541555231),(322,12886179901),(326,531454995955236886),(327,126457662586927),(328,136903627563161),(330,131956831281242),(331,8855301933380123099169),(332,544971293066723360),(335,9150666030035837517881),(337,72846488431799445993488416),(341,118761417466009),(342,14429692049),(344,9187564043223428407471),(345,136903694909585),(346,531455546046693398),(347,14942407690241203429452),(349,545000433883217976),(350,2535600817613557697243831549624385),(351,131956831338543),(352,1121528813870055600),(353,126456051982394),(354,47758325821928834941206558),(355,828762947891413043),(356,545000433883349080),(357,8486470661088258408595),(359,545000433883349048),(360,123617129618052973334986786),(364,1085473624813707417),(365,932341340804718745),(366,8121114734),(368,68727262249052),(369,563016478237302816),(373,1121528813869990061),(374,121509457936414),(377,864778000343892001),(379,1117024662808600687),(383,14228750536),(386,118209782341767),(387,68727262249020),(389,1121523315305160857),(390,119311441690777),(394,64878769987615),(395,9150296712868308394014),(396,932350687727312960),(397,4280162600086766542898),(398,32438948806682),(404,1117019165250486383),(409,9187564042676223008968),(411,1040432681274490926),(412,68727262117948),(413,8523219982912391184416),(414,508967238012370992),(416,1080969473349263407),(417,113811198828691),(418,966766),(420,1080979922871271568),(421,4612230989720387321881),(422,121510599254173),(424,1117025214175879373),(425,954877484105007302),(426,126456051949678),(428,1116998272919207993),(429,563013731203112989),(430,113812742430862),(431,544999332425162777),(432,563013181447299101),(433,563009333156601885),(434,119311441690744),(438,960678044181140017559575461905),(439,8486326530504804843567),(440,7919689775),(441,7718420567),(442,131956832059510),(443,968387733030002838),(444,68727396507751),(445,7084198310824557010976),(447,292766414593564689),(448,16174973137),(449,127008023109774),(450,9187577558973267239112),(452,4612203982418153283610),(453,810744151738220686),(454,72845455022299458979495961),(455,136905372786895),(456,896281202871910422),(458,544997684231585830),(463,4665345435675584131636193162289184),(464,292764765259030545),(466,4464630029828477083673),(467,1035945575999660166),(473,16711885004),(474,55313890563358362695893018),(476,8855473082262470590575),(477,131955220668506),(478,136903225057464),(480,132505581248705),(482,292766415130460189),(484,7718420535),(485,14564294809),(486,100617461899411),(487,131955220775023),(489,1121528813870358744),(491,4169256927623446257681),(492,16712081565),(497,35667554839643913395298335),(498,1121528813870309583),(499,9150409306712719835270),(500,614065412204744604099581534267),(501,1116998822272401560),(503,136903762043084),(506,1085466477988216974),(508,16175038679),(510,85770228949019),(511,1080990367291924544),(512,8855473100956516835439),(513,824223610578665531),(515,72845455409661261185933454),(518,15436791918),(520,136905372795097),(523,4464630012234143309846),(524,16644882542),(526,563016481592983602),(534,7637816833862081413153),(536,16711393425),(541,7084252354570109804594),(543,101167352037523),(544,106114617548957),(545,1035927981598695563),(548,869293696008708231),(550,4612203982418153299997),(552,132506722099376),(553,113812742463627),(555,132505379938511),(557,7718420583),(559,121510599155912),(561,63229301415995),(565,36574359992890324420911129),(566,97311141593120),(567,7084369463005371957271),(568,101709188136992),(569,130300517449788),(570,1753207),(572,1080990368299081867),(573,131949717798959),(581,13960339598),(582,113808983949424),(584,131956831387759),(587,101167352111273),(589,4243043903368260198426),(596,136904030412957),(597,4612230989720387518496),(599,16711811229),(600,974903),(601,7919689807),(604,126457662586938),(606,7919771727),(607,50583642456090),(608,50583642390554),(613,95117487751214),(614,10470252679),(615,105557411487771),(616,1117025213504741583),(619,14832697501),(620,9187347845152077373612),(621,995414828620832910),(623,98967926169768),(624,98967590600871),(625,1085495068377948360),(632,132505043935377),(633,1884387),(635,901175),(636,33853944681719847509622818),(637,1121528813870358728),(638,9187564043223227007144),(640,16712081628),(641,127008425828509),(644,409872651033993247),(645,8154023897061214609437),(646,8855473063568490938479),(647,136904768725208),(648,16711811276),(649,11677909105),(652,13960315033),(653,1121528813870129327),(654,132506655056079),(656,136904701567183),(659,119311441715398),(670,14362263653),(677,4169256925422611062801),(680,1040456322922438798),(688,1121528812326723753),(689,1639371844329504812),(692,9187564032779745624237),(700,14352071353534037737518),(705,100616455315591),(725,8486150854382591680561),(733,1121528813870317779),(756,74957828543627195104747552),(759,8486470661086043586694),(769,414381199000559647),(771,1085494517682487497),(773,136902151151773),(774,864778000343449633),(777,309521584070639497802768932919),(780,9187559539076260069576),(782,8486466158039661658246),(785,64878568546363),(786,1040428282691182727),(789,14647165183078376472610),(790,14610325770565971460142),(795,118209245339783),(796,126457662529594),(797,16711614617),(798,1035913683047768091),(800,131956832059503),(801,864777999538143265),(807,30226244894692669982834698),(809,1035908187906162790),(811,1044962122311065775),(813,1080944184179867760),(822,1116972981198831736),(824,562985691509096496),(825,414381198463688735),(826,131948911779867),(828,864778000343957537),(830,13893214406),(837,9187514494833112236232),(839,136903761772630),(847,684627416971264024),(878,124806650757288),(879,114363102126219),(902,927821796849270862),(903,4612231017210392879163),(913,562985691509030944),(915,4353823445353052389407),(919,932345739924988055),(930,113810125037703),(931,6752296548333794738314),(976,132502896615563),(991,7600923335263932358715),(1004,75263270087835182223073313),(1007,136905573720217),(1021,1035906536960811024),(1025,4280162589091381600311),(1026,131956831797359),(1027,72846488431801645016768544),(1030,8707912668511236317354),(1033,113812943659143),(1034,9150666051479267893455),(1035,508942495779119121),(1039,974951),(1042,69517404051404735983771680),(1043,106114617548942),(1045,136354878636151),(1047,136353804632183),(1050,113812742217870),(1051,968374535870169230),(1058,4353823459647710224415),(1059,136905372475561),(1060,58337164568266199873568790),(1063,1121523864994062489),(1068,16175005903),(1072,113811198828698),(1076,127008761110697),(1078,16175005897),(1081,74962256293718157952106630),(1083,864771402066083904),(1086,517963990765748250),(1088,113813010899089),(1092,4243165518152532975647),(1093,508963937799643153),(1097,7600743172038122463310),(1098,1035941176878686272),(1100,131949516464240),(1103,71335109796399563205386415),(1105,1040432131183337622),(1108,105561036013615),(1109,118761685901513),(1110,100059182260251),(1111,126457662529626),(1112,1117010365936230430),(1114,1080977170870689822),(1121,136352327721024),(1122,117660630048832),(1123,1085473625686343855),(1131,1085494517078286505),(1132,8855148809891133005857),(1135,113813212225695),(1138,9150296712869919252510),(1140,96217938968721),(1146,1040432130981970062),(1147,1035941174596984862),(1150,1035913683047817277),(1154,927847083804196911),(1163,1035923583082487942),(1166,15436791927),(1169,8855121781696299016225),(1170,1121523863517593781),(1172,1040445877024710791),(1178,7084382987553988771984),(1181,103916265373852),(1185,1116979576859156510),(1186,1121528812863414441),(1195,1116976274834137143),(1198,113810125013127),(1200,16644751479),(1203,95669055742111),(1213,517963990832963606),(1214,1085497268072218825),(1215,136353267228750),(1216,132505916866767),(1219,7637740263871517638790),(1221,96218408804491),(1224,4243142982560129671193),(1228,1117019164310954048),(1231,12953493680),(1242,100616455315603),(1252,1116998273120706712),(1257,136902151102633),(1261,7600923336367873310753),(1268,1085494517279613073),(1269,1769677),(1280,7342299581281179262993),(1285,648567828726947869),(1292,4612095881731566354463),(1299,136903627784342),(1301,111612242813070),(1303,1085497268139204777),(1320,1085497268072161425),(1322,562999985160208413),(1332,136903963369680),(1339,16644489335),(1343,1040455772629491847),(1344,409860555399315487),(1346,1035945575999725773),(1349,100615985537171),(1353,544999334170386520),(1354,9187514494833246453960),(1355,4058644027621698166801),(1359,1745104),(1361,4353827965996921970713),(1362,1040445326933483655),(1363,10671538315),(1364,9150666051479267508390),(1368,14497259677),(1370,4464643520833666670617),(1371,4353683833214512390166),(1373,936862535235526815),(1381,1425454),(1390,529893348768790962596945256530),(1395,113811735699591),(1398,788217355763310608),(1410,13060826292721785028658),(1413,972895730301067417),(1423,1121515068766822581),(1428,100616455241874),(1429,127005875232903),(1436,136905372664009),(1439,16711819465),(1443,7084346957107501006992),(1446,4464630029828476837910),(1447,8486479672687237652682),(1453,114363102503110),(1457,132505111371949),(1468,16644882551),(1482,100615985504398),(1486,47757182105795060981547037),(1487,4612095891077415034909),(1490,69520060742900351029821599),(1491,4612203982418153529373),(1495,16711606425),(1496,869290946491195534),(1502,14765645969),(1503,132505044336782),(1504,8486322025257252274310),(1506,4611978784841914384401),(1508,106115490029721),(1510,106115020071065),(1511,132505111232683),(1512,85770296336442),(1515,9150404801458388541468),(1516,128106460790951),(1534,4612194960923368357905),(1536,788210208669253766),(1542,118208171581587),(1547,8486326528305781686406),(1551,98967590600762),(1555,8486326528305781686415),(1556,8523413693231168536719),(1558,927840490828922958),(1560,963870386017198219),(1564,828762947891486858),(1572,96217938968711),(1573,96217938993287),(1580,51133398073373),(1586,8892118868581690892434),(1591,1117019159747502185),(1593,100615985512601),(1594,8523328107792261324935),(1603,136904701386921),(1607,968374535870103697),(1615,14832705692),(1618,761945),(1622,96768768532615),(1623,129757808771242),(1636,576949579437753854169768378502),(1638,1080981022584717456),(1642,96217939026059),(1645,8597218685024632193230),(1647,16174882969),(1648,101167352152230),(1652,86869539741726),(1653,136902151209113),(1660,562982392370028573),(1674,62871780211568413543907354),(1678,16711868624),(1682,15436529783),(1685,517946396499173398),(1693,1035926881885814886),(1695,4464630029828476887065),(1700,8375353297999558828119),(1703,7969934784534295027859),(1705,8486213926217247629345),(1709,4464621008333423632416),(1713,87421711753363),(1714,8006404891980710993951),(1715,96217939001489),(1716,391843957598208031),(1718,932341891634380939),(1720,87421711687819),(1726,562985691509096480),(1727,932341341542989959),(1730,126457662529583),(1739,4612194960923368480800),(1740,4612230989720387510304),(1741,34760712756848120325087279),(1747,517946946456313882),(1748,94012271190042),(1750,6161892629037869097010),(1756,4243161012903638130719),(1757,4464503914743112024095),(1759,131955220668463),(1761,828762946549137542),(1766,1121528813870317752),(1767,963870381855465495),(1771,136353267245134),(1776,1117019162029252638),(1778,7084067686645966045206),(1779,132506721984685),(1783,126456051982451),(1794,8321753115),(1801,1117024656970113136),(1802,136355548946544),(1803,1080990362393010288),(1817,113810125070475),(1818,1040432681274564746),(1819,100615985438855),(1820,5755947167478972907578),(1821,1117010365533331514),(1826,132504104575133),(1831,490925348692049965),(1837,1117010369292337304),(1844,4612231017210325721117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2396633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d4062c0c51595 0x89e3c687f3044b 0xa141bd857906d9 0x1aec27881730d32) (w 0x141411287290fba 0x1e3a116c6010af6 0x5a469f822d0416 0x180409282270a3a)) (q (w 0x82e002809b023e 0x1274186845716b5 0x1a9a11ec6bb045b 0x11ac11e8229045a) (w 0x1804067839b04ba 0x1d841458dba845b 0x1e3a0b5c14d02d6 0x5a40b5874b0c26))) (q (q (w 0x4940a6811b045a 0x1404d811f0416 0x5cc35d409b8006 0x4962d68472823f) (w 0x108c0b5c327100e 0x1f343b587cb0417 0x1e0400287a30006 0x5cc075409b8136)) (q (w 0x1a92061c17f0186 0x49452840eb82e6 0x3c35d8e5b064e 0x2c0c980eb02e6) (w 0x35c0bf8283084e 0x3e04d80050186 0x3c26781d109d1 0x109c0f9800b0032)))) (q (q (q (w 0x14061817f0506 0x1a92007c0030136 0x64c27884e904aa 0x109c0f9800b0032) (w 0x14061817f0506 0xe4420240eb8136 0x3ac267887d078e 0x30c21381f3087a)) (q (w 0x20bc0bf8283000a 0x64007802d01f6 0x16001809b0016 0x1d9c3bb80250ee5) (w 0x1d9c25e8772801f 0x1fac2b780cc8137 0xeec1a240eb94ee 0x7ce002800e824b))) (q (q (w 0xc8444583ad03dd 0x2a5c1eb82170646 0x1c9434b8261082a 0x65c36c41ef8ade) (w 0xd144b081ef055a 0x65e28287eb0ade 0x8941a2856f0fd9 0x1eba0cbc1970b7a)) (q (w 0x7cc0cb8dd7044a 0x8a43f64197800a 0x65c007814d0eb6 0x3c0758025000a) (w 0x1eba012c005032e 0x534012874f0452 0x3e0028197001e 0x3c1dd82dd0f95))))) (q (q (q (q (w 0x155447a400f800a 0x96440813b0112 0x85c166827b0061 0x24012868304c2) (w 0x1dcc0dc85711596 0x5a2075c00f000a 0x8943f64197819e 0x19f41b241b99c26)) (q (w 0x16f44b080cf0736 0x7ce007834503df 0xb34173827b0d75 0x89c34c8261042e) (w 0x15c456580250012 0x3ac0dc822503e6 0x6e6002800f03de 0x943468bfd0f99))) (q (q (w 0x1f1c1a285711596 0x1407581ef0372 0x97c31540eb801e 0x1a4c06682170c5a) (w 0x38419183210112 0x8c14f8da71596 0x1dcc38e87d10cea 0xfc400285050eb6)) (q (w 0x8e0758a77001e 0x85a070c28b0391 0xc8c19080e105a6 0x386282826104f2) (w 0x1dda0dcc0750569 0xe6c293411b8236 0xf8c0b441c9819e 0x2242058383070e)))) (q (q (q (w 0x2b2c40b8683084a 0x29dc3a482151ab6 0x3c07580230236 0x9841bf86c283df) (w 0xb5c038805103e7 0xa2c0dc40718236 0x33e06780b50946 0x46e02881f30d01)) (q (w 0x5a408d828b0e4d 0x1c653b8071019e 0xe0c0b4843d1a29 0xd142b88acb0112) (w 0x7bc0a68071084a 0x3ac53b800f0046 0x1c640b87c68047 0x2241c18dcf1a55))) (q (q (w 0x356c56580710d1a 0x1f2c3e3875305ae 0x3c07580230ed6 0x5fc010400f800a) (w 0x1d9a011c00f000a 0x78c0074071897a 0x13bc4bf85a2819f 0x15c42b78acb0276)) (q (w 0x64002843d019e 0x8c007800b12c2 0x2c4b08005024a 0x25fc40140eb801e) (w 0x258403883450ade 0xf22038c00b0032 0x3ac01680710776 0x8e00780050046)))))) (q (q (q (q (q (w 0xe463a807f0cb5 0x1c614b81010d6a 0x74a075c57106e5 0x15c456580250176) (w 0x5fc06b8071019e 0x3c0118193000a 0x20c03f803680e3 0xa5c46c86b50072)) (q (w 0xe40448512806f 0x33e34186a500ff 0x1ee016807b1a55 0x1ec21280891a29) (w 0x33c0a681291596 0xb407d80370266 0x140bf843d00e2 0x64c0c781950032))) (q (q (w 0xfc4007800b12c2 0x1fc35740378046 0xdc3e3860d0c86 0x2c0c989610046) (w 0x3e002817f001e 0x1d8a011c4bd0ef9 0x175c40140378806 0x5a4038cdb91ad2)) (q (w 0xdc3a5828b0392 0xde3b187810046 0x1e2203dc0071151 0x3c3c688c3006e) (w 0x2b2a002c003000a 0x7ec0c6400f831a 0x2f143d7403783b2 0x33e09d8aca80ff)))) (q (q (q (w 0xcea06bc0690ee5 0x5ac3d7411b850a 0x4a60c5874e824b 0x8c3c44133868a) (w 0x76421f8dc28047 0x62e03487ea8277 0x63605d8bbd03a5 0x1aca0dcc0050831)) (q (w 0x34aa0f1c6d302e6 0x22ac0ab41ef80ea 0xe340bd81690912 0x15ec5bc81730d76) (w 0x16c097417b8846 0x2604262814502c2 0x96c2cb85650796 0x13c434c8279049e))) (q (q (w 0xb7c17382e50d76 0x1de436d84230fba 0x15d40bd82850502 0x2de43f3834500ba) (w 0x6e202dc7f3000a 0x16e002805b0922 0x16c391824f0301 0x6e400283290eee)) (q (w 0x93c0dd8450825f 0x5162d68031042e 0x18e40a2817303f1 0x4bc0dc800516f2) (w 0x1314387414580b6 0x6940d385a482c3 0xce41ef821f09f2 0x15ec5bc8723060e))))) (q (q (q (q (w 0x16c0a283270b5a 0x4bc17282df000a 0x16c09781450956 0x1f941bc87ea825f) (w 0x71c163414596f2 0xe1c21c8395083a 0x5a40868b0b0902 0x15742af81b1056e)) (q (w 0xb3410a803105ca 0x122416782bd05c6 0x57c3b98a930a4a 0x2de43b687050ee2) (w 0xd8c019410d8b5a 0x15fc2d580890072 0x15b414a86b30e46 0x2423c850d00e6))) (q (q (w 0x51416b82e70322 0x6e425588050c82 0x16c0978145021a 0x4363c7805b800a) (w 0x22aa097c3ff0689 0x5a426884d7069a 0xd842d186c7087a 0x2de43c685ad0ec6)) (q (w 0x141ff8895021a 0x1aa0a2c05b0372 0xb8433981cf07ba 0x1a9c26283a9092a) (w 0x12240b9898102ae 0x16b41b082c90d8e 0x2de40a285070846 0x15b43c6810d0ec6)))) (q (q (q (w 0xffc44a84cf0f0e 0x1e0402d81b9000a 0x1b2a02dc00300b6 0x15d41cf406b8ae6) (w 0x15cc0f1410d8c02 0x64c0c786410186 0xe43fd87e08187 0x7940f186d31aa6)) (q (w 0x64c0c7819502fe 0x109406e40398186 0xa0a0a2c1d30d6a 0x196a0bdc17f09e2) (w 0x100403982970106 0x15d4565814502f6 0x6e406180390ada 0x64c005800502fe))) (q (q (w 0x2b2a01cc00300b6 0xa0c213808381ba 0x6e41ff88950aea 0x1402d80390f0e) (w 0xbc405f403982fe 0x2fe161834480b7 0x30e27d84a507a5 0x35f412782cd0581)) (q (w 0x129459c40dd8e46 0x5ee17d8496828b 0x336a057c0b5015d 0x13520c7c5eb0432) (w 0x139c4f5809508b2 0x295204ac0ef0902 0x1d820c9c35b0b3a 0x1d240cac6c306c2))))))) (q (q (q (q (q (q (w 0x741e480510ea6 0x224c3d641a58006 0xcac7278306834f 0x1d9a0d8cab705a2) (w 0x197c582416582ca 0xfe20d8c28b0362 0x73461641b98a06 0xa320ddcbcd1c8a)) (q (w 0x1d9c300831d0472 0x2660bf85770132 0x73e4c081d102d1 0x1f340d8c5ad0361) (w 0x7960e4816883a3 0x7ce3618e690ec1 0x1d243af875300c6 0x105c3574063803a))) (q (q (w 0x1f3467c86cf0176 0x1f2c0fcc0fb0516 0xf6c22a80ec83f7 0x180c1d584f5038a) (w 0x36e442285a90a12 0xa2c0fd821f887a 0x180428281e503f7 0x12fa031c1a500c6)) (q (w 0x55405d84c5028e 0x55469f86a482ab 0x1dac0e48169087a 0x18e00180630eee) (w 0x1c6145807101d1 0x11ac0eb83150fd5 0x12c03a8041056a 0x106145850309ce)))) (q (q (q (w 0x12e04a84a300e9 0x1040198cf9079d 0x1804145807102d2 0x18c00e81290776) (w 0x18c0d28165034a 0x1d4c02881f28083 0x74204ac01d0ebe 0x3a403887130f82)) (q (w 0x694300850501f6 0x6c2038c09500c6 0x1f043e587cd0096 0x3a630085050e26) (w 0x21220aac04b0131 0x55456582710096 0x1c40b480e9029a 0x18c0d280950516))) (q (q (w 0x51c13240718082 0x10f41af86a505b2 0x16b400e87490ed6 0x19a429180b6812b) (w 0x156c11085630b26 0x1304170833907ba 0x5a40dc814717a2 0x9c43bc85ad012a)) (q (w 0x1d9c3a485771596 0x1db438287770ed6 0x74020857b00e2 0xc03181a50c02) (w 0xeac07681c48083 0x10f45cf86c280c7 0x743a980510ec2 0x1f34058823080e3))))) (q (q (q (q (w 0x1414038828b043e 0x14840b481a50c02 0x316425f40718082 0x2c421e81470d8a) (w 0x14840b480710ed6 0x329430140718082 0x4d204ac43d1b72 0x2c7c675824d03e2)) (q (w 0x49c18f8205038e 0x98c6d3831d051a 0x1284025884904de 0x534145809502d2) (w 0x4a41dd860102fe 0x36fc5658c87003a 0x59402081a500e2 0x1aaa05bc1a500e2))) (q (q (w 0x3ec0798169109e 0x1d9c3a7828b0132 0x2b2a04cc01d0aee 0x14bc03880990a36) (w 0xc02081a5016e 0xfe01f87768083 0x17a038c09d0f8d 0x2260448bbd084a)) (q (w 0xb40058d650031 0x27605881468133 0x2de3f5856f0f59 0xd52074c0bb0d9d) (w 0x3ce02080ed803a 0x1d3a093cda903ed 0x15d41aa41358966 0x10405f41558eb2)))) (q (q (q (w 0xe7408140bf803a 0x1040af80be834b 0x7040d28482817f 0x13ac27382ab083e) (w 0x1d40b480890946 0x37bc04080ef01f6 0x2f2207dc041003a 0xd141dc8da7063e)) (q (w 0x37bc0bc80bb028e 0x94a0bcc041003a 0x51a0d2c345156a 0x16e430c414780b2) (w 0x2841c284a10772 0xd1442481a504d2 0x746f78043028e 0x2ac07d81790516))) (q (q (w 0x1ad2021c0bf0082 0x7ec06681a50ada 0xa2c020801d1bde 0x11541d5864e81f7) (w 0xc7429e83db008e 0x10f42848603108a 0x2741a282951b72 0x5e4021816901f6)) (q (w 0x37bc1f880bf0516 0x20402080ab003a 0x624020801d1bde 0xc020801d1bde) (w 0x10c32080ec8087 0x1d62021c0030082 0x2f3c0fb4047826a 0x108c00e827108a2)))))) (q (q (q (q (q (w 0x10c3b880350103 0xd6020801d1bde 0x9c4196812708a1 0xd142ba8acb0ec2) (w 0x51c02c87590d86 0x37bc0bf820700ea 0x146401a8041003a 0x5a203ac0430846)) (q (w 0x2740a387cb03f2 0x27600e814d115a 0xb3411c88c71595 0x7bc18e828d063e) (w 0x65205fc28b1b4e 0x73a076c01d00b2 0x2fc3a980ed016a 0x108c28c8075068a))) (q (q (w 0x274020801d1bde 0x84a01ac043006a 0x165c6578277009e 0xd42b283d10102) (w 0xd602184230082 0x874127806500bd 0x74058801f09d2 0xd4001404f8846)) (q (w 0x746f784b8806b 0x22ba02fc0350082 0x5a41a28041012a 0x534138884880cb) (w 0x3cc6c288af1596 0x37bc03280410096 0x17c0238041003a 0xd4020801d1bde)))) (q (q (q (w 0xfaa01ac0030086 0xbc3bb404184e2 0xbe3b887730d4a 0x10e1a18443130d) (w 0x29fa023c5511029 0x9d4090819f0aa6 0x2184119801d008e 0x25c0c388270686)) (q (w 0xf54108822a808f 0x267c30581591316 0x209c0238c870716 0x11e43080970686) (w 0x9c441380bd03fd 0x171c0cb404b812e 0x23dc1a2405f816a 0x9c426c836a80cb))) (q (q (w 0x6fc4b340758156 0x2145d8407d80fa 0x1ebc73487ac812b 0x1e4606856f0066) (w 0x1ebc52a86ca813b 0x9c431240bd8ade 0x13f41808924817f 0x3b6423852f1bce)) (q (w 0x741388ba506d5 0x267c0de836881e7 0x1b4a07dc27101e6 0x18f46d3406b80d6) (w 0xf601e86f28243 0x49e02184cd10c1 0x5f2017ce3b005d 0x112403682ff066a))))) (q (q (q (q (w 0x49c409895d195a 0x10c055844311be 0x2b2a036c01d0112 0x56c273408984de) (w 0x5c2055c4a11a3a 0x1352093c185099a 0x13a454283cb009e 0x108c1e08859153e)) (q (w 0x34ec0728652809f 0x9f402784d50126 0x2a7c2748a8509b6 0x21640c08b630dbe) (w 0x13e10484230782 0xdac100854d145d 0x24e13880f301f6 0x135a072c57509ed))) (q (q (w 0x3ce1fc834d10da 0x3342ba80811595 0xd437986e30962 0x206258803500ca) (w 0x3ee21180df0a21 0x2b2c64f8333051e 0x20404983d90a02 0xd7c0b441358962)) (q (w 0x22d405d80590d3a 0x250c37683c907d2 0x1be437a86e30df6 0xca02cc0350dee) (w 0xd7c73486b50176 0x1fac44c87c70fda 0x2b2c27b85710ee6 0xc0e48169008e)))) (q (q (q (w 0x5360d78872828f 0x2b2a0adc23303bd 0x83456541718422 0x5f60ed8aca82f3) (w 0x2b2a048c0911595 0x9b4565417f8496 0x6261388aca830b 0x2b2a0cac24d1595)) (q (w 0x8cc402419783b2 0x22e0458aca833f 0x2b2a042c0851595 0x25c565408f811e) (w 0x6961198916812f 0x2b2a0d8c2331269 0x235c56541bd9316 0x7065e08aca837f))) (q (q (w 0x2b2a0e2c233182d 0x8cc61341c79802 0x7466258aca839f 0x2b2a0ebcc651595) (w 0x220456541d995da 0x77e3a38aca83b7 0x2b2a0f2ccad1595 0x23d456541ef9576)) (q (w 0x7ce4748aca83e3 0x2b2a0fbccc91595 0x35fc56541f98cae 0x7fe44f8aca83f7) (w 0x2b2a100c4411595 0x28ac565420788f2 0x8364f48aca8413 0x2b2a108c233168d)))))))) (q (q (q (q (q (q (q (w 0x8cc165421387ea 0x87e1c58aca843b 0x2b2a110c8611595 0x1e8456542259146) (w 0x8b66b68aca844f 0x2b2a118c8271595 0x9ec56542398e5e 0x91e18c8aca847b)) (q (w 0x2b2a0a4c1491595 0x359c565424999aa 0x8ae1158aca8497 0x2b2a126c4071595) (w 0x9ac56541eb83d6 0x9562298aca84a3 0x2b2a12dc6371595 0x14c565425d930e))) (q (q (w 0x97e2168aca80a7 0x2b2a0b1c1631595 0x312456542638562 0x99e46f8aca84cb) (w 0x2b2a004c0091595 0x104565426985b6 0x12e0258aca8083 0x2b2a03ec23300f9)) (q (w 0x5ec5654037806e 0x25604a8aca82f7 0x2b2a078c0f11595 0x10c565413b8276) (w 0x8ce5528aca8087 0x2b2a03ac0751595 0xc145654025804a 0x11e0238aca84d7)))) (q (q (q (w 0x2b2a05fc0bf1595 0x274c565406d80da 0x24e0498aca84db 0x200a00cc00b0031) (w 0xd740ca426f9286 0x1382013c0270052 0x21404a899f0462 0x87a044c2510112)) (q (w 0x9b430582010256 0x3636e800c812b 0x27aa095cd250199 0x295437d4195896a) (w 0x16437680b10d7a 0x1b8c00188b50516 0xa02cc4f7006a 0x1dcc0b28571008e))) (q (q (w 0x80602c84f702be 0x1b6320819f00d9 0x8fc5538dad0379 0xa2c300809d04b6) (w 0x53a04ec3bb1b7e 0xbdc1dd809d0636 0x164036801d028e 0x276100828b09ee)) (q (w 0x244045806f0d95 0x2ac04a812714aa 0x11c04483cf0776 0x22652a86d480df) (w 0x36fc3f687c70162 0x6c001806f0ae2 0xc145809d00da 0x6e27b80590402))))) (q (q (q (q (w 0x337c34e40598102 0x53c274835f05da 0xd400e81c90846 0x304273406d8036) (w 0x7c166842f05da 0x1ba42bb818906d6 0x6c27b860100da 0x1be44a18059006a)) (q (w 0x16601a86f7006a 0x13dc049804f1b09 0x2032027c0590036 0x138c22f83530aca) (w 0x13a442c8cdf0796 0x3da036c423153e 0x14c4303897d0726 0x1f40ad806d1cb6))) (q (q (w 0x108c025892903fa 0x472025c01d0392 0x84c0f581790ace 0xdac0b981cd1276) (w 0x1be0c4899f06d2 0xc440dc83a3037d 0x7c217806f0082 0x62405f836b133e)) (q (w 0x1aaa020c04b003a 0x6e40dd814f06be 0x1ebc3d18e690d96 0x15dc3b387ad12fe) (w 0x74027804b0082 0xc02c801b09ee 0x10441e984e68083 0x10409a804b8a5e)))) (q (q (q (w 0x142c3b0401b8036 0x1b0c3a480b509ce 0x7400d80510083 0x7400d875f0006) (w 0x7400d809e809f 0x15d423140598006 0x16403a800300df 0x7400d87590e92)) (q (w 0x15c40664059809e 0x3b43ad804700be 0x1b8402c804f0006 0x6c00e8749006a) (w 0x4a40c980cc806b 0xc3a98761006a 0x3b402886c30e92 0x16400e801b009e))) (q (q (w 0x760c987528037 0xd600d84b1025d 0x13da023c19f09ed 0xf1436c404f84a6) (w 0x17e00d88a880b3 0x1d616b83c50db5 0x1f625883710ee1 0x1b943718d990df5)) (q (w 0x86a040c01b0072 0x97c0c0817300ce 0xf437a834511ee 0xe425880810dca) (w 0xabc0d5403d8036 0x1bcc1b8803c8103 0xf600d80390962 0x3cc0b9846f029d)))))) (q (q (q (q (q (w 0x61c01380428127 0x67c3208097055e 0x6c1238894804f 0x25c236824c812b) (w 0xb5c15786390846 0x17404b848c813b 0x108c04b848a813f 0x15ec6cc809e817f)) (q (w 0x13dc0138095013a 0xd4426a4095807a 0x27621184e9153e 0x1dc43c38d990fcd) (w 0x6c27b80950aea 0x19c4637833c812b 0x20d4207824f1246 0xa40fa81e5005e))) (q (q (w 0x10c0c38745004e 0x25400582af012e 0xdd401a82d7007a 0x6c05240298962) (w 0x1a22017c0bf0962 0x5cc0a486cb0336 0x79c03380768087 0x66434486cb00cf)) (q (w 0x15cc02186ab033a 0x10e05f84b1068a 0x5240f1819b0d21 0x19c36940778246) (w 0x1acc0ce81990d22 0xa4017804300ee 0x11c014c03d012a 0x6c0728786805f)))) (q (q (q (w 0x39401440438052 0x19e21a8690808f 0x21c0f1819d0d21 0x108c04e848b02ba) (w 0x10c02383451b0a 0xa404a803d0962 0xbe0278029805e 0x12c41a280bf0651)) (q (w 0xa400d80390df2 0x1f942588371005e 0x15b437a40298052 0xb544c8402f8de6) (w 0x1dc41bc8778807b 0x1bea021c7730962 0x62023c6f51b2e 0x28643f3404f86e6))) (q (q (w 0xa54145814b0ada 0xd42588345005e 0x9c1a2402f8086 0x632013c02f0962) (w 0xd612f802f8952 0x10e6cb82350f8d 0x165a013c0270005 0x159420d83d103fe)) (q (w 0x2561b8878680ef 0x27e37288890f01 0x1de21180770a21 0x78205fc029004e) (w 0x1e1a060c1f5099a 0x3961a28575021a 0x482076c00b01f5 0xa1403e83450aea))))) (q (q (q (q (w 0x2fc258801b0162 0x86203ec0030052 0x1a2c54a842908e2 0x1b2c0b986aa817f) (w 0x1aa07bc1e30ae6 0x22bc1458a5507b2 0x60a07dc63900ba 0x3ec27b410d81de)) (q (w 0xc014802700fa 0xa6606814c804f 0x1b9437781530df5 0x6c00286f50dc6) (w 0x924014407d804e 0x39a41e7402984b6 0xcc1a283bb016e 0x72403e809b0052))) (q (q (w 0x2b72014c0270962 0x10f40a780bb11ca 0xabc0a784b10dda 0x83c24d86bc80fb) (w 0x1b941a288b500fa 0x9c00284b10dc6 0x1a9203ec0290036 0x1de207dc26904b2)) (q (w 0x59407d86c503da 0xa40a784b1068a 0xabc3b1877700fa 0x124c6f240fb8036) (w 0x48611b8344823b 0x8cc0be855703f5 0x8fa093c0ad04ba 0x4a612481d11ac6)))) (q (q (q (w 0x4d60d38aa30d55 0x15bc35a81771699 0xeec21e8129026a 0xabc1248127016e) (w 0x35f403a4135868a 0x1fca02cc13500b2 0x2dc1348bd714aa 0x1644ab82d70f96)) (q (w 0x3ec1458121068a 0x6c01384b100fa 0xa61578029029e 0x6402cc26f0dd9) (w 0x6c01380050dc6 0x8ac11640758052 0x49c02a8171037a 0x59401f40558442))) (q (q (w 0x1f6013807500aa 0x4a417b835f002d 0x32c0ac40b7816e 0x36c0f9824b1862) (w 0xd6c01940cb8016 0x2dc1dd82f7079e 0x1d402a807d09ee 0xa60148019004e)) (q (w 0x86c21a820d1cb5 0x72c17940558016 0x20402a807582e6 0x9c00286e30dca) (w 0x53a03ec0290036 0x3cc3bc86a502ce 0x1ddc01482af02e6 0x20414282988103))))))) (q (q (q (q (q (q (w 0x6c3bb8763042a 0x47435340b7855e 0x1f32049c78d0126 0x43207dc11f074a) (w 0x3ec1148d2b0286 0x43401e86b8821b 0x3cc1ac814f0126 0x1e02086c2af02e6)) (q (w 0x476363878f1cd2 0x2dc08682850152 0x2a600d802900fa 0x1b643f98a550f95) (w 0x2dc145810d0152 0x2a603e80290036 0x1b140a4819b0d05 0x6c3b180810446))) (q (q (w 0x206054807d0052 0x1e3408e81730125 0x352049c019055e 0x3bc07c818304ca) (w 0x5cc1ac8d2b0492 0x66c34c40b7855e 0x282c36740d58db6 0x3bc309834481df)) (q (w 0x32c0a4813701aa 0x640408093016e 0x12c4157807d0152 0x1dca014c0290036) (w 0xa43bb87631ab6 0x1a43c4407d8036 0x20601484b10036 0xb5c10b8d9b0485)))) (q (q (q (w 0x1f6040807d0052 0x20403e80610fd5 0x35a03ec0290962 0x1f1a040c0290962) (w 0xd142b888990636 0xa425880810516 0x12c40c5807d0032 0xd7c101407d8052)) (q (w 0x1e3c2d687811cd2 0x24140e4814f0103 0xabc3b1878d0792 0x1f4014801b004e) (w 0xabc00d81128127 0xf2c42c40a98aee 0x59c15186a50aca 0x724211814f0ef2))) (q (q (w 0x15dc01382af0ece 0xb5c03e802909ee 0xff46d340b78126 0x5ac00d80fb050a) (w 0x2a40e48423029e 0xa401382af016e 0x2a627b809300fa 0x295435c81730db1)) (q (w 0x53c3e587f3007a 0x1ddc3d6828b0392 0x24c27b85770152 0x1f40148027055e) (w 0x1de4244816c8127 0xfc2bb876710b2 0x12c41578777042a 0xfe03e80290036))))) (q (q (q (q (w 0x123407d808701a9 0x2a600c857b0f5e 0xc6c15d822f0f45 0x20416b80a90b5a) (w 0xa2c00c84b100b2 0xd6433840598aee 0x93c043813702e6 0x1eb421181810916)) (q (w 0x1643c686f90fe6 0x24c01f84f70aee 0x9c00282af00fa 0x1600180290036) (w 0x1bec3e68e0510f9 0x1f0402287cc8053 0x1160308772807f 0x3243e381530f99))) (q (q (w 0x1fb202cc5c90516 0x8a03ec5c900c2 0x1a92011c5c90036 0x1d8c16682d50c76) (w 0x2c414282810036 0x206002801b0ec6 0x131c26480631089 0x27c21e8db90b52)) (q (w 0x1e0c3c787810dca 0x53c2e485050036 0xabc01380050a42 0x76c34c40638516) (w 0xa407083c70127 0x174439487dd0fda 0x14290814f0b92 0x20403182af004e)))) (q (q (q (w 0x33e407486ae8053 0x2ec162409f9432 0xf404f86ed0d3a 0x14840a780630052) (w 0xa2c1578027000a 0x10ec3c740298102 0x984104809280c7 0x24e3f68279049e)) (q (w 0x18ec3578a550d35 0x24c01e8d7d059a 0x25c058828500c6 0x6c040828b0052) (w 0x9c0028521029e 0x3ac3c44029855e 0x18c030807080c7 0xa4040828b0162))) (q (q (w 0x14840a785c90036 0xa61578027000a 0x1c600d802f01c5 0x841e485710069) (w 0x18c12340818036 0x6f45ec850e80c7 0xecc0ac84e704aa 0x99c05682210162)) (q (w 0x1b540cd86928127 0xf2405885710146 0xa404080630126 0x14290814f0036) (w 0x9c1c782af004e 0x8e0118029800a 0x18e01485c90135 0xd141e78a191169)))))) (q (q (q (q (q (w 0x1724031828b007e 0x11a040c0230052 0x18c02c807d046a 0x1662e480230102) (w 0x10dc01e868f13d5 0x12bc2188017167e 0x2f201ec2af0252 0xf3c01e80890516)) (q (w 0x4c4145803f0792 0x172402c802300c6 0x9a01ec029000a 0xf601e80050096) (w 0x276c04c8ab10565 0xeec45a80150ade 0xabc00d80210792 0x5601e8029000a))) (q (q (w 0x42c21b81950d49 0x6c2578431167e 0x353c0ec84ca8043 0x13ac31d8303183e) (w 0x95a01fc683096a 0x143c01f840f0a46 0xc2c273819b09d6 0x8411186c5096a)) (q (w 0x8600d87630ee6 0x5c2b7819d0d11 0x5bc09484311246 0xf241dd83cf14aa) (w 0xf400a80210516 0x8c01380050052 0x546df83c8802b 0x9c002804b0052)))) (q (q (q (w 0x56021847a800b 0x250a002c0050005 0x1bea00bc01b0072 0x2e42b440218366) (w 0x9e21a80828047 0xa602a817305e5 0xf6344819d0d55 0x2de400d8039027d)) (q (w 0xcdc084823c807f 0x3a021c2cd062e 0xbc409d40558472 0x7c40bf817109be) (w 0x1a0a02cc19702f6 0x18e3b986e30a96 0x143a481910255 0x2840d0861880fb))) (q (q (w 0x85c09740818942 0x93c0fb85eb059a 0xf4410485570766 0x71c040891d0c3a) (w 0xfc10380090036 0x57c22d408380fa 0x143423140898ee2 0x16ac39140938ca6)) (q (w 0x6c06683ff0922 0x20448e8073009a 0x81c04180890126 0xfe03e803f0012) (w 0x20601c8de1027d 0x61a01fc03f0005 0x1f4041c239012e 0xd4040403f807e))))) (q (q (q (q (w 0x6c01f802d0106 0x2e9c3b0403f800a 0x7240b480030ea6 0x1443618749007e) (w 0x94010407d800a 0x400d80390dc6 0x68a010c03f00fa 0x35f410b869904c2)) (q (w 0xb3417e8063078a 0x164026808f0276 0x2400080210006 0xfc03e81c902d2) (w 0x9604b80548043 0x8603e803f0042 0x1bb406780171a91 0xd401c80031162))) (q (q (w 0x64005801b0106 0xfc0028021005a 0x1b8403b8038802f 0x8600280170036) (w 0x2efc06085570381 0x8404b842300a2 0xa010c017000a 0x6c3a58017015e)) (q (w 0x8601080050e92 0x1d7c001820b0ec1 0x6c3a580170042 0x1bea010c0050e92) (w 0x1b8c01ac42302d6 0x6c01c86f90dca 0x68417f403f802e 0xfa026c14507de)))) (q (q (q (w 0xe9a01fc01700ee 0x2efc0f783d106ee 0x5c11c84230012 0xc01f80970042) (w 0x1b8c0218106807f 0x6c01c80010df2 0x840128021007e 0x2e41754025807e)) (q (w 0x94131817b09fa 0x86010803f002e 0x86a012c4230915 0x9c42c8a850796) (w 0x2c04186e50846 0x14010802d002e 0xa201fc01b0072 0xfc00081630106))) (q (q (w 0x8401680170036 0x3b400b4029800a 0x71200bc0210052 0x46441b836f01a2) (w 0x5c0cf84188043 0xfe15f80168053 0x5c6f080570de5 0x252021c01b0072)) (q (w 0x15600b801b1332 0x108c001816b0fcd 0x29c2ba87710fca 0x154014801716f2) (w 0x2a2c0e1834480ab 0x108c42c8b4f013a 0xa400b804315ce 0x154016800b1056))))))))) (q (q (q (q (q (q (q (w 0xd437a4029800a 0x1b9437b8ce900c2 0xe400b86f90dc6 0x1a400b40358036) (w 0xe401a800b1162 0x58437d40358036 0xd437a842309d2 0x1b9437186f90dee)) (q (w 0x1d2a01ac01b0072 0x10e002801b00c2 0x6c3c480070689 0x10c42c875a800f) (w 0x1d740028017016a 0x38cc0d44043800a 0x1b1c4348aa91516 0x1e3c1208e6909de))) (q (q (w 0xd4595801b0f02 0x2345ca40558052 0x15e039865b0d6a 0x15403087ed0696) (w 0x5c0e4816901ae 0x10c01a80291656 0x1b417c84de80b3 0x1b7c1e68e350302)) (q (w 0xc414c40638846 0x1a6a018c01b0ec6 0xe3435d86af1cd2 0x2a2c1428031023a) (w 0x1b7c0b483e700c6 0x2cac02c84230a3a 0xa402180350036 0x39c1c440318006)))) (q (q (q (w 0x1b7c3368a8b0db2 0xc2118b2b0f96 0x1fcc0b48d970fd6 0x1e343bb80170392) (w 0xc43af80290036 0x2582018c035000a 0xc601880290392 0x2b9c5458e330299)) (q (w 0xa1471c87788087 0x1a402b40598036 0x5c02c80550332 0x2c4b08ae70032) (w 0xd402180030066 0xa40028031005a 0xcc07587ea8067 0xc40018019002e))) (q (q (w 0x18c4e481b08067 0x1b7c04383e71c6a 0xcc21180250302 0x140168ae7002e) (w 0x6c01480350062 0xa66cb8760804b 0xb4018c7490e96 0x5c002875b0036)) (q (w 0xe3c0aa80028067 0xcc0028025002e 0x1dc42e280688067 0x1e1a01ac0170ee6) (w 0x67c021c01b08b6 0x17144124055802e 0x15400b803f1c2e 0xca01ac003006a))))) (q (q (q (q (w 0x14840b485c7000e 0x5a003c035004a 0x14840b485c7008a 0x11a022c025007f) (w 0x171c0038045002a 0x942908169002e 0x1f6200ac003006a 0x54017c071005e)) (q (w 0x1f9a00ac0250036 0x1bea022c01700de 0x15d4122404781ba 0xce00b80330ee2) (w 0x5c01980e50089 0x55c36940558036 0x1f1425081450326 0x11402a85c5123a))) (q (q (w 0x9400a84230066 0xc00a8025071e 0x56012801b005e 0x15842cb8211195d) (w 0x1341e885650836 0x46401081c5010e 0x77400b801b07ca 0x552010c025002a)) (q (w 0x10a017c017000a 0x5c00d87870aea 0x6942388c388067 0xa1406f83b3128a) (w 0x5c00d86df0042 0xcc0ee83d90846 0xd4012802f002a 0x1ec3c440218006)))) (q (q (q (w 0x9401f8020805f 0x2e9c36a4033800e 0x5c03087ed0f8e 0x5a42e38033000e) (w 0x2c401280210a42 0xa43ad4007804a 0x1400d874b0e92 0x1e00380028053)) (q (w 0x1c012838f0041 0x28c5d780da800f 0xc2e3802f0162 0x1c002802d0032) (w 0x5c00d8025002a 0x1e012800701da 0x4ca00ac01b0281 0x17ba00bc005000e))) (q (q (w 0x9ac08c8b29032e 0x50c1da4021800e 0xbe0038374804b 0x894048808b0359) (w 0x2de4017400f801e 0x1c320845a8067 0xf5c1568690806b 0x1f9c0c983270da6)) (q (w 0x1dc43e28345007f 0x6c01a86f30f0e 0x190420680070c82 0x1c3208151000e) (w 0x18f447e83b48087 0x247401081191516 0x1d643c38771068a 0x1904002801b006a)))))) (q (q (q (q (q (w 0xd60018043000e 0xf9c021c11504c9 0xd2022ca8b0492 0x207c3c340298052) (w 0x1f12026c02f0036 0x385c48e8771007e 0xbc02680030b8a 0xfc40f86f2807f)) (q (w 0xac594403f805e 0x46410e80d90bde 0xbc01a891d000e 0x1bea014c029007e) (w 0x1b94371833b064e 0xe400286e10dea 0x46a015c0290036 0x10c4142402f8036))) (q (q (w 0x3143d740358036 0x59445a856f0f46 0x5c0008007068a 0x3143e3403f8052) (w 0x1dcc37a804d8fda 0xa400b8001007e 0x71c0d78c28807f 0x1c54582490042)) (q (w 0x6da02ac1970b06 0x15438687bf021e 0x5942b78009037a 0xfc003801b068a) (w 0xa400b8001032e 0x4540de865a80af 0x65c02b8079001e 0x4c4014803f002e)))) (q (q (q (w 0xc940db4017800e 0x25843bb86d90232 0x11401480010b7a 0x29dc00180170056) (w 0x6c018402b802e 0x6c4614031800a 0x17a43bb403f802e 0xac01f80030b7a)) (q (w 0xae00b8e15002e 0x1d243a981930ec1 0x5c00280510d86 0xd419d403f8006) (w 0xac01f80290002 0xdc23680f0806b 0xb340008007006a 0x5a425081e919c2))) (q (q (w 0x65c01580170b8e 0xd60018029007e 0x1d8c3c081930f1d 0xde218801b0d8e) (w 0xdc218802f0061 0x5c01a802f8052 0x171c0b480ab0056 0xc0158017000e)) (q (w 0x1d6c02680288063 0x1dcc00d8789000a 0x1fb2014c0310dea 0x1dcc21886d506c2) (w 0xc401587c70006 0xd0439187ec806b 0x1e243b98029006a 0x1d22014c01b0062))))) (q (q (q (q (w 0x56402986c3003a 0x92c21881190222 0x171c0b4800503e6 0x5a401480070156) (w 0x7601580170b8e 0x74015802f002d 0x1c2e381690156 0x76001802b002e)) (q (w 0x40400b8c8f08e9 0xa4002801d0eb6 0x5a408c8a26805f 0xc00385c70692) (w 0x743ad8101005e 0x1400b802b0052 0x5c00581b4802f 0x1c00d8039116a))) (q (q (w 0x2a2c6b883e6803b 0x2140de81de8053 0xa015c1f3032e 0xac6df801906e6) (w 0xb400e80330057 0xbe0038005002e 0x26d406d8105001d 0x3e0cb8001008a)) (q (w 0x1c6df804f002d 0xb400e8033001e 0xc0178017000a 0x2cc23282b2801f) (w 0x10c433c84b50fbe 0xef44f582fe803b 0x12bc25a82fd199a 0x1c00d82f303a6)))) (q (q (q (w 0x1400b802d001e 0xb4007801b003a 0x13a00ec005002e 0xc00b80070c82) (w 0xb4003802b005f 0xae00b801d000a 0x642e3813100a9 0x5c002802d003a)) (q (w 0x76001802f000e 0x7406d80ff0d4d 0x6c007802b175e 0x3e0028017005a) (w 0x1c032401782e6 0x1b8c08386f8803b 0x6c01c86e5062e 0x33a41a24017802e))) (q (q (w 0x1c37485770df2 0xc5ce86fa8057 0x5c35e86e50df2 0x3a00bc01b0072) (w 0x5c00d803900ea 0x6c01381d2805f 0xac00b802f001e 0x4f200bc01b0072)) (q (w 0xd12015c007000a 0xbe0028759103e 0xbc14884750689 0x11340b44031802e) (w 0xc02e8291115e 0x1c01880f70056 0xc6091800f002e 0x207c00d80070149))))))) (q (q (q (q (q (q (w 0x143a019c01b0f0e 0x1c534868b0a72 0x2fa01ac4a1001e 0x18e402e8b39064e) (w 0x3c00384a1068a 0x139201bc033002e 0x13142f585590b12 0x180c24482cd078e)) (q (w 0x25ec6be82050a12 0xc9c4578a81087a 0xc07a84f300ba 0x5a41a2863902ea) (w 0x3c00b8007006e 0x42018c0330062 0x63c32982f1044e 0xd41c084290342))) (q (q (w 0x3c2508945000e 0x5c01785c504d6 0x11d400180310c02 0x2f1403340118062) (w 0x1dc40a287e70d16 0x1c00d85c50f0e 0x5c0188003001e 0x2474454402f8022)) (q (w 0x1c0088d850036 0x171400e4011805e 0x4600880030de6 0x1d2a00ec1eb0db9) (w 0x6002801b0002 0x98c0cb817b0039 0x2bc3a4401d83f2 0x74000800f000a)))) (q (q (q (w 0x1a1200ec00f0a5e 0x103c21a847d1402 0x30c2508a690b76 0x1c482877d001e) (w 0x5c008801d0036 0xbc462805e805f 0x74003801b120a 0x1a22017c0170022)) (q (w 0x11f41c383a10476 0x16ec2078435059a 0x30c2508a691b9a 0x5c008801d000e) (w 0x1d9a018c02f001e 0x17c2bb841101a6 0xc40b485c703aa 0x14bc003801d005e))) (q (q (w 0xc0078011002e 0x44023800e805f 0x6c37286e3002e 0x9c1414011805e) (w 0xbe007801b0022 0xbc6c2804f0021 0x23dc1b9402f800e 0x1c0088019005e)) (q (w 0x4402580168023 0x122008c003001e 0x79c262801b022e 0x4421a84eb016a) (w 0x1fca00bc005001e 0x1f2c36c80198326 0x38dc2de80290eee 0x3c21a84eb016a))))) (q (q (q (q (w 0x1eb2017c011000a 0xd142bb8767024a 0x9c21a8017005e 0x225200bc00f000e) (w 0x6003801b0002 0xe04256810309cd 0x7e0828cdf003e 0xbe00780f301f9)) (q (w 0xbc36c80190c45 0xb743bb878d0f96 0x11402840198036 0x102017c011000a) (w 0x39a402e4031800a 0x1c31c88af00d6 0xa14238813a8067 0x65c595801b037a))) (q (q (w 0x4401880010066 0x19b2018c019005e 0x65c0db81bd021e 0x1d7c19483250012) (w 0xbc01886d90eee 0x4400380050002 0x1fc34440098032 0x2448285770ece)) (q (w 0x1c00d80170032 0x5cc0ce869e8013 0x9240e3887703b2 0x10c007801b1516) (w 0x5e0088005005a 0x2c4b080010689 0xbbc09c40018012 0x564096803b018e)))) (q (q (q (w 0x7c04580b9030a 0x4146398cdf172a 0x5c000802701b6 0x44007801b0086) (w 0x60028009005a 0x1c00589610029 0xa3a00ac0090002 0x24003800b12c2)) (q (w 0x258402f40178002 0x642bb803c8033 0x2c00b8b2b0052 0x5cc00a8011000e) (w 0x14004802d001e 0xd6c3d140158002 0x1d9c365897f0f5e 0x5400080070aee))) (q (q (w 0x2c4b080011152 0x3a000c01b0012 0xd52004c00107b2 0xb400e80158056) (w 0xe040114005800a 0x128402d81a10026 0x140bd800f0042 0x1034009c0010022)) (q (w 0x1745d388ae802f 0x1c00b806b0c72 0x4e00981690012 0x2c00689b503ad) (w 0x4c00e819704c6 0x3c003800502f6 0xa3c002c0010022 0x9441b400d800e)))))) (q (q (w 0x1e1c3b888fd039e 0x24742e28119043a 0x24003801b001a 0x360088015000a) (w 0x3614006800b0819 0x138a002c005000e 0x14bc28083d3193e 0x3c0008009000a)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h80 h95 h97 h112 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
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
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2396633 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1011 82),Z1991,(R u63 Z3241 63)⟩,⟨Z331,Z1229,(R (R Z2219 u111 111) u123 123),Z3901⟩,⟨Z542,Z1433,(R u98 (R u82 Z2586 82) 98),Z3983⟩,⟨Z761,(R u98 Z1740 98),(R Z2880 u184 184),(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2043,Z3327⟩,⟨Z351,(R u82 Z1322 82),(R u112 Z2255 112),Z3922⟩,⟨Z562,Z1501,(R (R Z2646 u119 119) u123 123),(R Z4011 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2928,Z4103⟩⟩,⟨⟨(R u1 Z200 1),Z1161,Z2080,Z3632⟩,⟨(R u1 Z414 1),(R Z1388 u95 95),(R (R Z2300 u61 61) u173 173),Z3943⟩,⟨(R Z617 u80 80),(R u63 Z1557 63),Z2697,Z4030⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u63 Z3024 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z275,Z1202,(R u98 Z2157 98),Z3794⟩,⟨Z486,Z1410,(R u63 Z2402 63),Z3964⟩,⟨(R Z695 u142 142),Z1643,Z2769,(R Z4049 u126 126)⟩,⟨Z966,(R u98 Z1932 98),Z3117,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1046 u53 53),(R (R Z2008 u111 111) u119 119),(R u63 Z3245 63)⟩,⟨Z336,Z1239,Z2223,Z3906⟩,⟨Z546,Z1439,Z2604,Z3988⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,Z2897,Z4075⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),(R u112 Z2051 112),Z3488⟩,⟨Z382,(R u82 Z1329 82),Z2259,Z3926⟩,⟨Z593,Z1507,Z2665,(R Z4015 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R (R Z2938 u61 61) u185 185),Z4110⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1179 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z3641⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),Z2337,Z3947⟩,⟨Z625,(R u63 Z1566 63),(R u117 Z2733 117),(R Z4034 u93 93)⟩,⟨Z922,Z1854,(R u63 Z3031 63),(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨Z288,Z1213,Z2170,Z3817⟩,⟨Z498,Z1414,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3969⟩,⟨Z706,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2795,(R Z4054 u93 93)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R Z3121 u123 123),(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z1065 117),Z2014,(R u63 Z3266 63)⟩,⟨Z343,(R Z1282 u93 93),Z2232,Z3912⟩,⟨Z551,Z1444,Z2623,Z3996⟩,⟨Z782,Z1777,(R (R Z2906 u119 119) u128 128),Z4079⟩⟩,⟨⟨Z158,(R u82 Z1121 82),(R u112 Z2055 112),Z3496⟩,⟨Z392,Z1345,(R u112 Z2266 112),Z3933⟩,⟨Z601,Z1515,Z2679,Z4019⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2977,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1184,(R u34 Z2125 34),Z3670⟩,⟨(R u65 Z449 65),Z1398,(R u112 Z2368 112),Z3954⟩,⟨Z645,(R u63 Z1572 63),(R u125 (R u117 Z2743 117) 125),Z4039⟩,⟨Z948,(R u117 Z1881 117),Z3071,Z4145⟩⟩,⟨⟨Z308,Z1217,(R Z2193 u171 171),Z3854⟩,⟨Z516,Z1424,(R Z2511 u53 53),Z3974⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R u63 Z2815 63),(R Z4059 u93 93)⟩,⟨(R u82 Z997 82),Z1958,(R (R Z3198 u61 61) u190 190),(R (R Z4166 u121 121) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1081 18),(R u112 Z2039 112),(R u63 Z3273 63)⟩,⟨Z347,(R u18 Z1297 18),(R u112 Z2250 112),(R Z3917 u126 126)⟩,⟨Z557,(R (R Z1470 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z4005⟩,⟨Z789,Z1781,(R (R Z2910 u119 119) u128 128),Z4095⟩⟩,⟨⟨Z185,Z1142,Z2064,Z3560⟩,⟨(R Z403 u80 80),(R Z1367 u155 155),Z2273,Z3938⟩,⟨(R Z612 u80 80),(R (R Z1548 u93 93) u126 126),Z2690,(R Z4024 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3007,Z4120⟩⟩,⟨⟨Z244,Z1192,(R u98 Z2148 98),Z3756⟩,⟨Z460,Z1403,(R u63 Z2396 63),Z3959⟩,⟨(R (R Z669 u93 93) u109 109),(R Z1628 u160 160),(R (R u117 Z2749 117) u119 119),Z4044⟩,⟨Z961,Z1905,(R Z3092 u188 188),Z4149⟩⟩,⟨⟨Z320,Z1224,Z2205,Z3896⟩,⟨Z522,Z1428,(R u34 (R u18 Z2560 18) 34),Z3979⟩,⟨(R Z721 u80 80),(R u98 Z1735 98),(R Z2829 u53 53),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 Z1007 82),(R Z1983 u167 167),(R u63 Z3233 63),(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u82 Z1012 82),Z1997,(R u63 Z3242 63)⟩,⟨Z333,Z1231,(R Z2220 u123 123),(R Z3902 u93 93)⟩,⟨Z543,Z1436,(R u98 (R u82 Z2587 82) 98),Z3984⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1742 98),(R Z2881 u184 184),Z4071⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u112 Z2045 112),Z3328⟩,⟨Z352,(R u82 Z1323 82),(R u112 Z2256 112),Z3923⟩,⟨Z565,Z1502,Z2647,(R Z4012 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),(R (R Z2933 u61 61) u185 185),(R Z4104 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1167,Z2088,Z3633⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R (R Z2302 u61 61) u173 173),Z3944⟩,⟨Z618,(R u63 Z1560 63),Z2699,(R Z4031 u121 121)⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R u63 Z3025 63),(R Z4126 u109 109)⟩⟩,⟨⟨Z276,Z1210,(R u98 Z2158 98),Z3800⟩,⟨Z489,Z1411,(R u112 Z2472 112),(R Z3965 u93 93)⟩,⟨Z703,(R (R Z1653 u80 80) u95 95),(R Z2776 u53 53),(R Z4050 u93 93)⟩,⟨Z967,(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R Z4155 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1052,(R (R Z2009 u111 111) u119 119),(R u63 Z3246 63)⟩,⟨Z340,Z1248,Z2226,Z3907⟩,⟨Z547,Z1440,(R Z2615 u179 179),Z3989⟩,⟨Z778,Z1763,Z2898,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R u112 Z2052 112),Z3489⟩,⟨Z385,(R u82 Z1331 82),(R u112 Z2261 112),Z3928⟩,⟨Z594,Z1509,Z2670,(R Z4016 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2965,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1180 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3642⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2339,Z3949⟩,⟨Z628,(R u63 Z1568 63),(R u125 (R u117 Z2734 117) 125),Z4035⟩,⟨Z934,Z1867,(R u63 Z3035 63),(R Z4131 u109 109)⟩⟩,⟨⟨Z289,Z1214,Z2183,Z3818⟩,⟨(R Z509 u66 66),Z1418,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3970⟩,⟨Z707,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2805 u126 126),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1070 u93 93),Z2017,(R u63 Z3268 63)⟩,⟨Z344,(R (R Z1286 u93 93) u121 121),Z2233,Z3914⟩,⟨Z554,Z1446,Z2624,(R Z3997 u109 109)⟩,⟨Z783,Z1778,(R (R Z2907 u119 119) u128 128),Z4081⟩⟩,⟨⟨Z159,Z1129,Z2056,Z3498⟩,⟨Z398,(R Z1363 u155 155),(R u112 Z2267 112),Z3934⟩,⟨Z606,Z1516,Z2680,Z4020⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2978,Z4116⟩⟩,⟨⟨(R u65 Z237 65),Z1189,(R u34 Z2126 34),Z3704⟩,⟨(R u65 Z450 65),Z1399,(R u112 Z2370 112),Z3955⟩,⟨Z646,(R u63 Z1573 63),(R u125 (R u117 Z2744 117) 125),(R Z4040 u109 109)⟩,⟨Z950,Z1882,Z3073,Z4146⟩⟩,⟨⟨Z309,Z1218,(R Z2195 u171 171),Z3866⟩,⟨Z518,Z1425,(R (R Z2538 u97 97) u121 121),Z3975⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),(R Z4061 u93 93)⟩,⟨(R u82 Z998 82),Z1970,(R (R Z3199 u61 61) u190 190),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1082 18),Z2040,Z3317⟩,⟨Z348,(R u18 Z1299 18),Z2252,Z3918⟩,⟨Z558,(R (R Z1471 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨Z791,Z1789,(R Z2911 u128 128),(R Z4097 u121 121)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1153 u151 151),Z2065,Z3561⟩,⟨(R Z404 u80 80),Z1369,Z2283,(R Z3939 u126 126)⟩,⟨(R Z613 u80 80),(R (R Z1549 u93 93) u126 126),Z2691,Z4026⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z3016 u121 121) u126 126),(R Z4121 u121 121)⟩⟩,⟨⟨Z249,Z1196,(R u98 Z2151 98),Z3765⟩,⟨Z471,Z1404,(R u63 Z2398 63),(R Z3960 u126 126)⟩,⟨(R (R Z670 u93 93) u109 109),(R Z1629 u160 160),Z2753,Z4046⟩,⟨Z962,(R u34 Z1910 34),(R Z3093 u188 188),Z4150⟩⟩,⟨⟨Z328,Z1225,Z2211,Z3897⟩,⟨Z531,Z1429,(R u34 (R u18 Z2561 18) 34),(R Z3980 u126 126)⟩,⟨Z722,(R u98 Z1736 98),Z2859,Z4065⟩,⟨(R u82 Z1008 82),(R Z1984 u167 167),(R u63 Z3234 63),(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1023,(R (R Z2005 u111 111) u119 119),(R u63 Z3243 63)⟩,⟨Z334,Z1234,(R (R Z2221 u111 111) u123 123),Z3903⟩,⟨Z544,Z1437,Z2594,(R Z3985 u93 93)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2883 u184 184),Z4072⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u112 Z2046 112),Z3412⟩,⟨Z353,(R u82 Z1325 82),Z2257,(R Z3924 u93 93)⟩,⟨(R Z588 u140 140),Z1503,Z2652,Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),(R (R Z2934 u61 61) u185 185),Z4107⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),Z2094,Z3635⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),Z2329,(R Z3945 u93 93)⟩,⟨Z621,(R u63 Z1562 63),(R u125 (R u117 Z2731 117) 125),Z4032⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R u63 Z3029 63),(R Z4127 u109 109)⟩⟩,⟨⟨Z277,Z1211,(R u98 Z2160 98),Z3813⟩,⟨Z491,Z1412,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3966⟩,⟨Z704,(R (R Z1654 u95 95) u128 128),(R u117 Z2782 117),(R Z4051 u93 93)⟩,⟨Z969,(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u117 Z1053 117),(R (R Z2010 u111 111) u119 119),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z341,Z1259,Z2227,(R Z3908 u109 109)⟩,⟨Z548,Z1441,(R Z2616 u179 179),Z3994⟩,⟨Z779,Z1764,Z2901,Z4077⟩⟩,⟨⟨Z139,(R u82 Z1119 82),Z2053,Z3491⟩,⟨Z386,(R u82 Z1332 82),(R u112 Z2262 112),Z3929⟩,⟨Z595,Z1510,Z2671,Z4017⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2966,Z4112⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3644⟩,⟨(R u65 Z446 65),Z1394,Z2348,Z3950⟩,⟨Z634,(R u63 Z1569 63),(R u125 (R u117 Z2735 117) 125),Z4036⟩,⟨Z935,(R Z1875 u53 53),(R u63 Z3036 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R Z2191 u171 171),Z3821⟩,⟨(R Z510 u66 66),Z1421,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z3971 u109 109)⟩,⟨Z715,(R u34 (R u1 Z1663 1) 34),(R u63 Z2811 63),(R Z4057 u93 93)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R Z3123 u128 128),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1076,Z2021,(R u63 Z3269 63)⟩,⟨Z345,Z1288,Z2239,(R Z3915 u121 121)⟩,⟨Z555,Z1453,Z2630,(R Z3998 u109 109)⟩,⟨Z785,Z1779,(R Z2908 u119 119),(R Z4083 u109 109)⟩⟩,⟨⟨Z172,Z1133,(R u112 Z2057 112),Z3521⟩,⟨(R Z400 u80 80),(R Z1364 u155 155),(R u112 Z2268 112),Z3936⟩,⟨Z607,Z1538,Z2681,Z4022⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2989,Z4117⟩⟩,⟨⟨(R u65 Z238 65),Z1190,(R u34 Z2128 34),Z3706⟩,⟨(R u65 Z452 65),Z1400,(R (R Z2380 u109 109) u126 126),Z3957⟩,⟨(R (R Z667 u93 93) u109 109),Z1606,(R u117 Z2745 117),Z4042⟩,⟨Z952,(R u117 Z1894 117),Z3086,(R Z4147 u121 121)⟩⟩,⟨⟨Z310,Z1222,(R Z2196 u171 171),Z3868⟩,⟨Z519,Z1426,(R u34 (R u18 Z2551 18) 34),Z3977⟩,⟨(R Z719 u80 80),(R u34 Z1714 34),(R u63 Z2824 63),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 Z999 82),(R Z1979 u167 167),(R (R Z3200 u61 61) u190 190),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1083 18),Z2041,Z3318⟩,⟨Z349,(R u82 Z1316 82),Z2253,Z3919⟩,⟨Z559,(R (R Z1473 u61 61) u157 157),(R Z2643 u119 119),Z4009⟩,⟨Z794,Z1790,Z2916,Z4099⟩⟩,⟨⟨(R Z191 u66 66),(R Z1154 u151 151),Z2076,Z3582⟩,⟨(R Z405 u80 80),Z1370,(R (R Z2297 u61 61) u173 173),Z3940⟩,⟨(R Z614 u80 80),(R (R Z1550 u93 93) u126 126),Z2695,Z4027⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R u63 Z3019 63),Z4122⟩⟩,⟨⟨Z261,Z1198,(R u98 Z2152 98),Z3773⟩,⟨Z472,Z1406,(R u63 Z2399 63),Z3962⟩,⟨Z671,(R Z1630 u160 160),Z2767,(R Z4047 u121 121)⟩,⟨Z963,(R u34 Z1911 34),(R Z3094 u188 188),(R Z4151 u126 126)⟩⟩,⟨⟨Z329,Z1226,(R (R Z2217 u111 111) u123 123),Z3899⟩,⟨Z539,Z1430,(R u98 (R u82 Z2577 82) 98),Z3981⟩,⟨(R Z723 u80 80),(R u98 Z1737 98),Z2860,Z4067⟩,⟨(R u82 Z1009 82),Z1985,(R u63 Z3235 63),(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1037,(R Z2006 u111 111),(R u63 Z3244 63)⟩,⟨Z335,Z1235,(R (R Z2222 u111 111) u123 123),Z3904⟩,⟨Z545,Z1438,Z2595,(R Z3986 u93 93)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1746,(R Z2884 u184 184),Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),Z2047,Z3475⟩,⟨(R Z378 u136 136),(R u82 Z1328 82),Z2258,Z3925⟩,⟨(R Z590 u140 140),Z1504,Z2664,Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),(R (R Z2935 u61 61) u185 185),Z4108⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1177 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3639⟩,⟨(R u65 Z437 65),(R Z1391 u123 123),Z2335,Z3946⟩,⟨Z622,(R u63 Z1563 63),(R u117 Z2732 117),(R Z4033 u126 126)⟩,⟨Z917,Z1852,(R u63 Z3030 63),(R Z4129 u109 109)⟩⟩,⟨⟨Z282,Z1212,(R u98 Z2161 98),Z3816⟩,⟨Z497,Z1413,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3967⟩,⟨Z705,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u117 Z2783 117),(R Z4053 u93 93)⟩,⟨Z970,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z1059 117),Z2011,(R u63 Z3265 63)⟩,⟨Z342,Z1264,Z2231,Z3911⟩,⟨Z550,Z1442,(R Z2619 u179 179),Z3995⟩,⟨Z780,Z1769,Z2904,(R Z4078 u126 126)⟩⟩,⟨⟨Z146,(R u82 Z1120 82),(R u112 Z2054 112),Z3495⟩,⟨Z389,Z1341,Z2265,(R Z3930 u109 109)⟩,⟨Z600,Z1513,Z2678,(R Z4018 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1803 34),Z2971,(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2117,Z3661⟩,⟨(R u65 Z447 65),Z1395,(R Z2355 u48 48),(R Z3951 u109 109)⟩,⟨Z637,(R u63 Z1571 63),(R u117 Z2736 117),Z4038⟩,⟨Z941,(R Z1877 u53 53),(R u63 Z3037 63),Z4142⟩⟩,⟨⟨Z300,Z1216,(R Z2192 u171 171),Z3849⟩,⟨Z512,Z1423,Z2488,Z3973⟩,⟨Z716,(R u34 (R u1 Z1666 1) 34),(R u63 Z2814 63),(R Z4058 u93 93)⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z3195,(R Z4165 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1077 18),Z2027,(R u63 Z3271 63)⟩,⟨Z346,(R u18 Z1296 18),Z2243,Z3916⟩,⟨Z556,(R (R Z1469 u61 61) u157 157),Z2636,Z4004⟩,⟨Z788,Z1780,(R (R Z2909 u119 119) u128 128),Z4091⟩⟩,⟨⟨Z184,Z1136,Z2060,Z3525⟩,⟨(R Z401 u80 80),(R Z1366 u155 155),Z2269,(R Z3937 u121 121)⟩,⟨Z611,Z1540,Z2682,Z4023⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2991,Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1191,(R u98 Z2145 98),Z3745⟩,⟨Z455,Z1401,(R u63 Z2394 63),(R Z3958 u121 121)⟩,⟨(R (R Z668 u93 93) u109 109),Z1617,(R u125 (R u117 Z2746 117) 125),Z4043⟩,⟨Z960,(R (R Z1900 u97 97) u109 109),Z3087,(R Z4148 u121 121)⟩⟩,⟨⟨Z318,Z1223,Z2200,Z3895⟩,⟨Z520,Z1427,(R u34 (R u18 Z2557 18) 34),(R Z3978 u121 121)⟩,⟨(R Z720 u80 80),(R u34 (R Z1729 u2 2) 34),(R u63 Z2826 63),(R Z4063 u93 93)⟩,⟨(R u82 Z1000 82),(R Z1982 u167 167),(R (R Z3201 u61 61) u190 190),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u112 Z2042 112),Z3325⟩,⟨Z350,(R u82 Z1319 82),(R u112 Z2254 112),Z3921⟩,⟨Z560,Z1500,(R (R Z2645 u119 119) u123 123),Z4010⟩,⟨(R Z802 u48 48),Z1791,Z2922,(R Z4101 u126 126)⟩⟩,⟨⟨Z194,Z1158,Z2077,Z3613⟩,⟨Z406,Z1375,(R (R Z2299 u61 61) u173 173),Z3942⟩,⟨(R Z616 u80 80),(R (R Z1551 u93 93) u126 126),Z2696,Z4028⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R u63 Z3023 63),(R Z4123 u126 126)⟩⟩,⟨⟨Z262,Z1199,(R u98 Z2154 98),Z3774⟩,⟨(R Z484 u2 2),Z1407,(R u63 Z2401 63),Z3963⟩,⟨(R Z694 u142 142),(R Z1631 u160 160),Z2768,Z4048⟩,⟨Z964,(R u34 Z1922 34),(R Z3096 u188 188),(R Z4152 u126 126)⟩⟩,⟨⟨Z330,Z1228,(R Z2218 u111 111),Z3900⟩,⟨Z541,Z1432,(R u98 (R u82 Z2583 82) 98),Z3982⟩,⟨Z724,(R u98 Z1739 98),Z2863,Z4068⟩,⟨(R u82 Z1010 82),Z1988,(R u63 Z3236 63),(R u82 Z1010 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
