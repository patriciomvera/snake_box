import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094107701) (lf 6376087583) (lf 10200834072)) (node (lf 2951695242168969052172) (lf 614467) (lf 4501501009324950503466) (lf 16241279011)) (node (lf 3394471143134332141588) (lf 13758980237) (lf 8121131061) (lf 136354072559706)) (node (lf 3825541159) (lf 1089990970819895442) (lf 8657969217) (lf 3825541159))) (node (node (lf 11208417415) (lf 12416606359) (lf 133606435250403) (lf 10469228572)) (node (lf 5570256915) (lf 13490512007) (lf 132507057873101) (lf 16643981358)) (node (lf 53328528793629) (lf 114363102478534) (lf 66528440295481) (lf 16644874360)) (node (lf 90068884478223274941366282) (lf 1622166) (lf 3211577) (lf 90068884478223274941366282))) (node (node (lf 9597722763) (lf 11511308765289616048152) (lf 4353927054535982596166) (lf 1335326)) (node (lf 1237015) (lf 15638012041) (lf 110620845065368920025317422) (lf 15033172032)) (node (lf 123705863905425) (lf 123709085573325) (lf 1007707) (lf 123705863905425)) (node (lf 15906349229) (lf 121510733373595) (lf 3211625) (lf 15906349229))) (node (node (lf 774704907479523466) (lf 35738222026781) (lf 108807456308923179341512744) (lf 475171)) (node (lf 720660063086346376) (lf 129206509461643) (lf 64329148424243) (lf 119860592590926)) (node (lf 1417385) (lf 8855446076609906966728) (lf 1056863) (lf 1417385)) (node (lf 62126769446957) (lf 123709890978005) (lf 9663922192) (lf 62126769446957)))) (node (node (node (lf 1204359) (lf 7852236853) (lf 4722803383716721393744) (lf 10201071640)) (node (lf 97316510998665) (lf 1679561) (lf 129758144512202) (lf 475182)) (node (lf 121506840682637) (lf 15906611405) (lf 134706483601589) (lf 128657893703776)) (node (lf 12416524455) (lf 7852466261) (lf 3350935) (lf 12416524455))) (node (node (lf 22541666230281) (lf 1466535) (lf 827491) (lf 10469507100)) (node (lf 10403111059) (lf 15503777927) (lf 1067481769849749676) (lf 14630469690)) (node (lf 35736342749201) (lf 113813011087502) (lf 4722911483303528562776) (lf 136354877866086)) (node (lf 4094009387) (lf 66526963769417) (lf 3227973) (lf 4094009387))) (node (node (lf 10403045515) (lf 16711622825) (lf 127008828350631) (lf 548894)) (node (lf 1253527) (lf 58829979639883) (lf 4722875450107926216752) (lf 15704342592)) (node (lf 1335331) (lf 132505178595529) (lf 8255332411) (lf 1335331)) (node (lf 495422350444281894) (lf 120960977617050) (lf 3309933) (lf 495422350444281894))) (node (node (lf 43432789811215) (lf 4094124061) (lf 132506789404841) (lf 1335363)) (node (lf 1269787) (lf 1053962173263995018) (lf 134706483716307) (lf 126457662455886)) (node (lf 1876141) (lf 1728595) (lf 974959) (lf 1876141)) (node (lf 132503030833297) (lf 121510733389981) (lf 9664200720) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 123709890896033) (lf 123155503644696)) (node (lf 114910844690577) (lf 1876173) (lf 129207784521898) (lf 14630469678)) (node (lf 8117414157133615939732) (lf 4058707078566841499718) (lf 8121147507) (lf 15435874405)) (node (lf 15637815465) (lf 14295916693) (lf 3227941) (lf 15637815465))) (node (node (lf 110511187370119) (lf 101167016493206) (lf 1876195) (lf 123155772080156)) (node (lf 14161240211) (lf 7047028807) (lf 7584211023) (lf 15435874362)) (node (lf 35736342732817) (lf 62128917192783) (lf 136905641238713) (lf 133057014022256)) (node (lf 7315267629) (lf 12691900403601361141784) (lf 3162439) (lf 7315267629))) (node (node (lf 13624369291) (lf 33539064422427) (lf 127008761233574) (lf 827422)) (node (lf 48932092846089) (lf 120410416455883) (lf 132506990739664) (lf 13825065027)) (node (lf 811043) (lf 132505178595473) (lf 8255283293) (lf 811043)) (node (lf 1450033) (lf 53332555817045) (lf 3252619) (lf 1450033))) (node (node (lf 43433863667727) (lf 4362575901) (lf 136905372803241) (lf 14631067738)) (node (lf 50029859659795) (lf 6241787981) (lf 134156727894194) (lf 136353267253326)) (node (lf 56628003282983) (lf 16309199059) (lf 1056889) (lf 56628003282983)) (node (lf 63225878454323) (lf 1008927827197329564) (lf 15369109520) (lf 63225878454323)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 15101198496) (lf 128653061865496)) (node (lf 7674638256168252850316) (lf 12027736542807803314182) (lf 7315742797) (lf 15435874350)) (node (lf 1318945) (lf 4058707078016750108686) (lf 2039929) (lf 16108003440)) (node (lf 8560118009301034123400) (lf 14161600663) (lf 3211559) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 35737953443865) (lf 1892455) (lf 131951865233436)) (node (lf 86321931657363) (lf 15638012103) (lf 7449960495) (lf 16643981370)) (node (lf 53330676293649) (lf 53331750395921) (lf 136905574121656) (lf 53330676293649)) (node (lf 15906218155) (lf 4501428942933745877018) (lf 3277145) (lf 15906218155))) (node (node (lf 95117487743115) (lf 549471593488007194) (lf 62129454243881) (lf 16107044894)) (node (lf 84122774184073) (lf 120410282221707) (lf 132506722107568) (lf 15704342595)) (node (lf 1859747) (lf 132506252353737) (lf 576527829761228860) (lf 1859747)) (node (lf 62125695688745) (lf 6241869853) (lf 3187075) (lf 62125695688745))) (node (node (lf 113259362508938) (lf 576496490458316832) (lf 1925227) (lf 15436374118)) (node (lf 85772310036618) (lf 7315496973) (lf 2007157) (lf 126458467762266)) (node (lf 127004935774343) (lf 16309248211) (lf 8658034801) (lf 127004935774343)) (node (lf 1089970077883973778) (lf 6510338139) (lf 133050571571216) (lf 1089970077883973778))))) (node (node (node (node (lf 155659) (lf 3825639445) (lf 6375989279) (lf 10939990040)) (node (lf 2951695242168969052168) (lf 680003) (lf 4501501008774590709802) (lf 16241680498)) (node (lf 3394471143134332141580) (lf 14832771277) (lf 112434528969722038816768052) (lf 15033213024)) (node (lf 3825606697) (lf 1744981) (lf 8657838145) (lf 3825606697))) (node (node (lf 13355901063) (lf 1515687) (lf 1053968771944571042) (lf 10940022812)) (node (lf 5570453523) (lf 15503843527) (lf 132507057873069) (lf 524346)) (node (lf 18144022437905) (lf 936862535504150670) (lf 66528440164409) (lf 128658296356966)) (node (lf 90068884532266470469812234) (lf 14094483606) (lf 3277113) (lf 90068884532266470469812234))) (node (node (lf 10403029131) (lf 12416622745) (lf 4353927054535982596134) (lf 376862)) (node (lf 10268893331) (lf 1044949476249747592) (lf 1974385) (lf 827456)) (node (lf 88521156264080) (lf 132505178595533) (lf 1007675) (lf 88521156264080)) (node (lf 15906218125) (lf 120410684874907) (lf 3309929) (lf 15906218125))) (node (node (lf 1171471) (lf 4362575931) (lf 108807751456828358694338600) (lf 1335354)) (node (lf 828750302635278484) (lf 129207314768011) (lf 65428660052019) (lf 123159127523406)) (node (lf 1482921) (lf 8265082710607389065360) (lf 1007735) (lf 1482921)) (node (lf 35737416572945) (lf 123709890977997) (lf 10939924496) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 12416622771) (lf 4722803383716721393696) (lf 10201096216)) (node (lf 97317584773261) (lf 1745097) (lf 129758144512170) (lf 524334)) (node (lf 121506572181645) (lf 8707854109071898132620) (lf 136905641074869) (lf 131956428636256)) (node (lf 15637749927) (lf 5973385237) (lf 3293449) (lf 15637749927))) (node (node (lf 40133852274697) (lf 1466519) (lf 860261) (lf 10469531676)) (node (lf 12013723795) (lf 1035941177416278150) (lf 1080994217999302828) (lf 15033172026)) (node (lf 53328528793617) (lf 1712209) (lf 4722911483303528562744) (lf 131957099724906)) (node (lf 7315234859) (lf 53332287234073) (lf 3260741) (lf 7315234859))) (node (node (lf 11476787339) (lf 16711622809) (lf 127558852821190) (lf 13825064990)) (node (lf 1237139) (lf 99739700883462732043010058) (lf 4722875450107926020144) (lf 16107044928)) (node (lf 319523) (lf 114912858284177) (lf 8255266907) (lf 319523)) (node (lf 495422350444281870) (lf 120960977551514) (lf 3211631) (lf 495422350444281870))) (node (node (lf 43433863553039) (lf 4362575925) (lf 136904835915977) (lf 13825064995)) (node (lf 32437673631771) (lf 1679437) (lf 134706483716275) (lf 128656685744206)) (node (lf 1876149) (lf 63228026200147) (lf 974943) (lf 1876149)) (node (lf 132503030800529) (lf 123709890928797) (lf 113259361976336) (lf 132503030800529)))) (node (node (node (lf 89070240874630) (lf 12685090997) (lf 15101296848) (lf 10201374744)) (node (lf 6493974569610265067656) (lf 1876181) (lf 1941613) (lf 15033172014)) (node (lf 8117414157133615939724) (lf 3468348217263261270030) (lf 8121147495) (lf 15436914790)) (node (lf 12416524425) (lf 16443482325) (lf 3260709) (lf 12416524425))) (node (node (lf 92919001391241) (lf 1515577) (lf 1908965) (lf 15369207836)) (node (lf 14161436819) (lf 5973352521) (lf 7584210991) (lf 15704342586)) (node (lf 53330676293661) (lf 53331750412305) (lf 16712106216) (lf 136355548954736)) (node (lf 4094009357) (lf 1794139) (lf 3162443) (lf 4094009357))) (node (node (lf 13624500363) (lf 549472143847866410) (lf 1908841) (lf 1875998)) (node (lf 3246771085906328846344) (lf 129206509478091) (lf 132506990739632) (lf 14630469699)) (node (lf 1368227) (lf 132506252353741) (lf 576527830298230876) (lf 1368227)) (node (lf 35737416622125) (lf 53332555817037) (lf 3277175) (lf 35737416622125))) (node (node (lf 113809185431691) (lf 12685050028) (lf 8855486620552901755048) (lf 15033720928)) (node (lf 50031738740763) (lf 7315529805) (lf 134156727763122) (lf 123159932829786)) (node (lf 56628003266567) (lf 14295916691) (lf 1056881) (lf 56628003266567)) (node (lf 11289920812058490978322) (lf 1008927827197264028) (lf 126453501706256) (lf 11289920812058490978322)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 1859683) (lf 131951596797976)) (node (lf 7674638256168252850312) (lf 13893181639) (lf 7584194637) (lf 15704342574)) (node (lf 18144022470681) (lf 114912858300615) (lf 66528440393817) (lf 16241279077)) (node (lf 1400875) (lf 1720518) (lf 3162411) (lf 1400875))) (node (node (lf 900812294652502150) (lf 66524816023593) (lf 65427989127267) (lf 133051376877596)) (node (lf 99516339658901) (lf 13490512009) (lf 7449927759) (lf 548928)) (node (lf 88521223381137) (lf 62128917192777) (lf 16712007864) (lf 88521223381137)) (node (lf 12685025453) (lf 4501428942933745811482) (lf 3318163) (lf 12685025453))) (node (node (lf 112709673787531) (lf 1548349) (lf 66527500755017) (lf 16241279006)) (node (lf 101715631349911) (lf 129206375243915) (lf 1085497268139327664) (lf 16107044931)) (node (lf 10773348927599370633250) (lf 123709085524113) (lf 1056891) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 6510321749) (lf 3219847) (lf 35737416622097))) (node (node (lf 113259362508934) (lf 576496490458251296) (lf 59930564976683) (lf 15704809578)) (node (lf 119857237680274) (lf 14027432139) (lf 8121131123) (lf 128657491050586)) (node (lf 15503515783) (lf 14698569875) (lf 8658034785) (lf 15503515783)) (node (lf 1482805) (lf 6510338127) (lf 136349106503696) (lf 1482805))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 1843297) (lf 10200924184)) (node (lf 88520417992841) (lf 811075) (lf 130307900334283) (lf 16643981347)) (node (lf 88521223397517) (lf 15906513101) (lf 136905641320661) (lf 15369764960)) (node (lf 7046832169) (lf 5973385299) (lf 3162371) (lf 7046832169))) (node (node (lf 13356032135) (lf 1515671) (lf 1089997568963535010) (lf 10469359644)) (node (lf 10403094675) (lf 13893165191) (lf 130307900154029) (lf 548922)) (node (lf 35736342749209) (lf 114363102478478) (lf 66528305946681) (lf 131956831289446)) (node (lf 129204227498123) (lf 66526963769429) (lf 3178821) (lf 129204227498123))) (node (node (lf 11476770955) (lf 16711622837) (lf 128108608643271) (lf 475166)) (node (lf 10268893331) (lf 1663051) (lf 62129856716849) (lf 1876032)) (node (lf 123156108116120) (lf 114912858316945) (lf 8255332459) (lf 123156108116120)) (node (lf 26941189349415) (lf 120960977617098) (lf 3342697) (lf 26941189349415))) (node (node (lf 43431850270727) (lf 4094124085) (lf 136905372803303) (lf 524323)) (node (lf 828746454143238280) (lf 981897982156300426) (lf 4501537042520553046098) (lf 13825253454)) (node (lf 1876137) (lf 8855378520966094717072) (lf 1007727) (lf 1876137)) (node (lf 62126769446953) (lf 123709890977949) (lf 9664053264) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 4722803383716721328160) (lf 113259898847256)) (node (lf 114910844559501) (lf 1876169) (lf 129758144315562) (lf 548910)) (node (lf 6936696433977169445004) (lf 1695823) (lf 1103514964915290292) (lf 133055940280416)) (node (lf 12416589993) (lf 14832804051) (lf 3178789) (lf 12416589993))) (node (node (lf 9740205152083120300038) (lf 12013854871) (lf 893029) (lf 113260167282716)) (node (lf 14161207443) (lf 1646665) (lf 7584211051) (lf 827450)) (node (lf 53330676293663) (lf 53331750412365) (lf 4722911483303528431672) (lf 133056611369066)) (node (lf 4094042157) (lf 66526963769369) (lf 3293509) (lf 4094042157))) (node (node (lf 13624270987) (lf 136901614280857) (lf 127558852821158) (lf 14630469662)) (node (lf 1237127) (lf 99740291179273090748661770) (lf 4722875450107657584688) (lf 16241279040)) (node (lf 352291) (lf 132506252353743) (lf 8255266875) (lf 352291)) (node (lf 495422350444249102) (lf 120410617757850) (lf 3285391) (lf 495422350444249102))) (node (node (lf 25840603750411) (lf 35738221912093) (lf 136904835915945) (lf 13825761358)) (node (lf 50029859676187) (lf 5436448843) (lf 134706483585203) (lf 131955220676686)) (node (lf 1026919682631073954) (lf 12470512450370236071954) (lf 909407) (lf 1026919682631073954)) (node (lf 97318323159184) (lf 123709890863261) (lf 119856431841296) (lf 97318323159184)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 123709823778976) (lf 15369175064)) (node (lf 7674566190327676371080) (lf 125358554317000) (lf 7584194667) (lf 827438)) (node (lf 8117414155484147122316) (lf 4058707078566841499662) (lf 7986896999) (lf 15705350250)) (node (lf 15637881001) (lf 16443416725) (lf 3309861) (lf 15637881001))) (node (node (lf 110511187435657) (lf 35737953542169) (lf 1941733) (lf 126454307012636)) (node (lf 7748434236364146507923) (lf 7047159881) (lf 7449960551) (lf 16107044922)) (node (lf 35736342700049) (lf 62127843434513) (lf 136905574121656) (lf 136355683172466)) (node (lf 7315365933) (lf 67626206978123) (lf 3162451) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 549472143847866394) (lf 66528037642343) (lf 15435874334)) (node (lf 3246879176145877778452) (lf 113813212455051) (lf 1085497268139327664) (lf 15033172035)) (node (lf 1400995) (lf 123709085556881) (lf 576527830298230844) (lf 1400995)) (node (lf 62125695688749) (lf 6510321755) (lf 3309943) (lf 62125695688749))) (node (node (lf 113809185431687) (lf 35738222010417) (lf 9150634525732254580904) (lf 1876131)) (node (lf 120407060603027) (lf 5436448781) (lf 1099011914909499570) (lf 14630559834)) (node (lf 10847144904496058220550) (lf 133605361361107) (lf 1056865) (lf 10847144904496058220550)) (node (lf 16308936883) (lf 995415378645057692) (lf 128652524994576) (lf 16308936883)))) (node (node (node (lf 11208351879) (lf 1515699) (lf 63229100089443) (lf 133051108442136)) (node (lf 7674638256168252833928) (lf 127007486189767) (lf 7584194605) (lf 16107044910)) (node (lf 18144022470673) (lf 114912858267791) (lf 66528440393785) (lf 16242221170)) (node (lf 58827026571307) (lf 14094483606) (lf 3244331) (lf 58827026571307))) (node (node (lf 1138699) (lf 66524816023577) (lf 65427989127207) (lf 136349911810076)) (node (lf 117108525703317) (lf 15638077641) (lf 7449927727) (lf 13825065024)) (node (lf 123705863938201) (lf 53331750363153) (lf 1007731) (lf 123705863938201)) (node (lf 15906250925) (lf 4501428942383386017818) (lf 3195235) (lf 15906250925))) (node (node (lf 95118293082253) (lf 35738222026805) (lf 66527500754985) (lf 16643981342)) (node (lf 101715094462601) (lf 129207314800843) (lf 1990771) (lf 16241279043)) (node (lf 1417379) (lf 132505178546321) (lf 1056887) (lf 1417379)) (node (lf 62126769446959) (lf 6510321741) (lf 83572547584016) (lf 62126769446959))) (node (node (lf 113259295359110) (lf 576496490189815840) (lf 4501501009324950700106) (lf 16107044899)) (node (lf 119857237680266) (lf 14832738507) (lf 7852679221) (lf 131956025983066)) (node (lf 1035920284480454790) (lf 16309182611) (lf 8658034753) (lf 1035920284480454790)) (node (lf 3825639475) (lf 6510338079) (lf 85772107743256) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 4094074901) (lf 53332555800609) (lf 10201022488)) (node (lf 97317584773263) (lf 11953940565911115726914) (lf 130307900334251) (lf 16644333688)) (node (lf 121506840682651) (lf 14027432077) (lf 136905641320629) (lf 126458870415456)) (node (lf 7046897705) (lf 6241853525) (lf 3293443) (lf 7046897705))) (node (node (lf 13745036271623) (lf 12416508055) (lf 1089999767986790562) (lf 10469457948)) (node (lf 12013707411) (lf 127007486173319) (lf 132507057627309) (lf 13825065018)) (node (lf 53328528793625) (lf 114363102445710) (lf 66527500640313) (lf 133056342933606)) (node (lf 94569476931722) (lf 53332287332377) (lf 3195205) (lf 94569476931722))) (node (node (lf 13624254603) (lf 12416524441) (lf 128108608413863) (lf 524318)) (node (lf 10268893319) (lf 50033081294923) (lf 4722875450107926216784) (lf 15435874368)) (node (lf 123156108083344) (lf 123709085573321) (lf 8255332443) (lf 123156108083344)) (node (lf 61026184060971) (lf 990912328639266970) (lf 3244397) (lf 61026184060971))) (node (node (lf 25840603766799) (lf 4094124077) (lf 132506789404873) (lf 1335360)) (node (lf 828750302635278472) (lf 1053955576194228362) (lf 4501537042520553046066) (lf 15369617486)) (node (lf 1482925) (lf 8855446076609772716176) (lf 1007711) (lf 1482925)) (node (lf 62126769446929) (lf 121510733455517) (lf 9664151568) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 4722803383716452892704) (lf 119856968712216)) (node (lf 114910844559497) (lf 1745101) (lf 1062978719843958954) (lf 13825065006)) (node (lf 8117288054694580748428) (lf 61028331806795) (lf 1117027413064843444) (lf 136354475212896)) (node (lf 11879653513) (lf 16443416787) (lf 3195173) (lf 11879653513))) (node (node (lf 84122371432583) (lf 1368215) (lf 958565) (lf 119857237147676)) (node (lf 12013756563) (lf 5973286983) (lf 7584211047) (lf 1876026)) (node (lf 35736342732825) (lf 53331750412361) (lf 4722911483302723125304) (lf 136355146301546)) (node (lf 3288702989) (lf 66526426767385) (lf 3342661) (lf 3288702989))) (node (node (lf 11476885643) (lf 136901614182553) (lf 127558852591782) (lf 15033171998)) (node (lf 1253401) (lf 99740291233316286277107722) (lf 132507057856721) (lf 16643981376)) (node (lf 417827) (lf 123709085573265) (lf 8255135803) (lf 417827)) (node (lf 495421800352890894) (lf 1810525) (lf 3309941) (lf 495421800352890894))) (node (node (lf 25840603750407) (lf 4362575917) (lf 136905372803273) (lf 14630469667)) (node (lf 50031738724379) (lf 6241755211) (lf 134156727894226) (lf 133054732320846)) (node (lf 1368103) (lf 14698586323) (lf 576527830432464990) (lf 1368103)) (node (lf 1466419) (lf 1008927827197329612) (lf 123154966773776) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 15101296800) (lf 126454038577176)) (node (lf 7674638247921714299016) (lf 1630279) (lf 62129722712109) (lf 1876014)) (node (lf 8117414157133615890572) (lf 4058707078566841466894) (lf 1684412239321120870) (lf 16107044965)) (node (lf 15637749897) (lf 1098999269653364884) (lf 3326245) (lf 15637749897))) (node (node (lf 756688309946753158) (lf 66524816023605) (lf 2007269) (lf 128653330300956)) (node (lf 46730922074131) (lf 14027399367) (lf 7449960527) (lf 16241279034)) (node (lf 53330676293657) (lf 62128917192781) (lf 16712106168) (lf 53330676293657)) (node (lf 11879686315) (lf 4501428942933745877066) (lf 3277139) (lf 11879686315))) (node (node (lf 86321394720907) (lf 549472143847800858) (lf 62129454243913) (lf 15704342558)) (node (lf 3246879176145877778440) (lf 129207314784459) (lf 132506990543024) (lf 15435874371)) (node (lf 1466531) (lf 132505178579089) (lf 576527830298099772) (lf 1466531)) (node (lf 35737416622121) (lf 53332555816989) (lf 3342711) (lf 35737416622121))) (node (node (lf 79174434898054) (lf 576496490458316848) (lf 9150666052578913616040) (lf 15435874339)) (node (lf 120407060603019) (lf 7315628109) (lf 133605831098546) (lf 15369715802)) (node (lf 15503532199) (lf 133604958691475) (lf 1056833) (lf 15503532199)) (node (lf 16308920467) (lf 1008927826794610844) (lf 131951059927056) (lf 16308920467)))) (node (node (node (lf 13355835527) (lf 12416606375) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 3422773267) (lf 15503794375) (lf 110016382146554406048989228) (lf 16241279022)) (node (lf 35736342749213) (lf 113813078204559) (lf 66528440295513) (lf 16643981413)) (node (lf 58827831894059) (lf 1720470) (lf 3162419) (lf 58827831894059))) (node (node (lf 5033517067) (lf 11511056563710483300376) (lf 65427854647335) (lf 286750)) (node (lf 954862087519248530) (lf 14027399305) (lf 7449731119) (lf 14630469696)) (node (lf 123705863938193) (lf 62128917192721) (lf 1007723) (lf 123705863938193)) (node (lf 12684992653) (lf 121510733439179) (lf 3178857) (lf 12684992653))) (node (node (lf 112710479126669) (lf 35738222026797) (lf 66528037642281) (lf 1335342)) (node (lf 101715631349897) (lf 120410416439435) (lf 65428794531891) (lf 16643981379)) (node (lf 1482915) (lf 132506252353681) (lf 1056879) (lf 1482915)) (node (lf 62125695688721) (lf 6510321693) (lf 85771570872336) (lf 62125695688721))) (node (node (lf 1187857) (lf 581699) (lf 4501501009324950700074) (lf 16107462768)) (node (lf 119857170497674) (lf 15906480331) (lf 8121131093) (lf 133055537627226)) (node (lf 3288670247) (lf 133605361344659) (lf 8657969249) (lf 3288670247)) (node (lf 4094074931) (lf 6376087631) (lf 10200793112) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4a39bc3790735 0x1a2a39cc5ef03be 0x17a239dc1df03ce 0x1cf639d85e503ba) (w 0xcc425883fb0621 0x12bc25886e88e7f 0x1d0e25986988e83 0x1d1613f82850881)) (q (w 0x1d1e0a581510885 0x1d2619482b70649 0x13323a5c5130881 0x1d0c392474d8e7a) (w 0x12bc25e869c8e87 0x19c0e547438e86 0x1d460ed827c8e9f 0x1d4e38384550e1d))) (q (q (w 0x11543aac3ad0c2d 0x1d66130827a8eaf 0x1ccc38583ad0c35 0x1d7602580768eb7) (w 0x1d5639487550e0d 0x1aaa3afc1e704f9 0x1084225476181e6 0x115428985288ec7)) (q (w 0x1d9e11e827c8ecb 0x1da609683fd081d 0x1dae37c80f30d61 0xf123b6c54f0add) (w 0x62c23b476f85ba 0x1dce00d83268ee3 0xa9414a82d50025 0xd2c14a47758536)))) (q (q (q (w 0x13a42444777868a 0x1dee19584cc8ef3 0x18e23bec1dd04f9 0x31c1d0477f84c2) (w 0x152c2a686a88f03 0x1e1602483ca8f07 0x19323a6c4550e99 0x193a3c3c3f907fa)) (q (w 0x1e1e3c386f30802 0x19143c4c19f0395 0x4a42f7478b8c86 0x149c266478d825a) (w 0x167a293c27d081e 0x56c0f9858d0bb2 0x167e131827683e7 0x13223c7c2170a1d))) (q (q (w 0xe8222fc1d908be 0x11542974791856e 0xaac1a182948f27 0x98c13c4795856e) (w 0x1e662ba812d0f2f 0x10623cdc34d0831 0xff4206479d86b2 0x3d407b80128f3f)) (q (w 0x1e8e2a086a88f43 0x1e9633187a10d51 0x4a338c6710025 0x19cc00947a78cce) (w 0x198e33180128f53 0x165c14385890b5d 0x1eb61a382948f57 0x1eb23d7c2a30641))))) (q (q (q (q (w 0x3407d47ad87c6 0xd0414a40fb81fa 0x1ec636286bd01fb 0xa5433ac6750025) (w 0x1ed60f782548f67 0x163a3dbc27b0c8d 0x16860ad85a10bb6 0xa1a3dcc53d0aad)) (q (w 0x16242cb47bb8b4a 0x80c2d7858982b6 0xdec1cf4203850e 0x1b3c28886cc8b2f) (w 0x1efe05780128f7b 0x1b3a3e0c4210915 0xc9a3e1c5770ae2 0x119434e47c58546))) (q (q (w 0x15f434547c78d32 0x1f2e02680768f93 0x1bea3e6c3270642 0x1e0e3c186b30a9e) (w 0x1f3e34784030c85 0x195a3e8c2df0789 0x192a3e9c659095a 0x195a3eac6550976)) (q (w 0x19123ebc64b096e 0x98435b47d98a86 0x9c431247db8c76 0x1f7e25f86bc8fbb) (w 0x100438047e18d16 0x100c37847e38cba 0x168412047e58cba 0x4a2d0c71f0483)))) (q (q (q (w 0x19b400947e78cbe 0x1c1c1fe86548cdb 0x196c20e86568fd3 0x1c3420e87088fd7) (w 0x2fa3f5c7eb07fa 0xff4382420f841e 0xff432047ed8ca6 0x10dc27746738ce6)) (q (w 0xdcc1cf47ef8862 0x5f60a9817c8fe3 0x1ac432a80eb0c69 0x10cc21b85348fe7) (w 0x1cac25c869c8feb 0x12cc256869a8fef 0x123421347f78fee 0xf6437947f980a2))) (q (q (w 0xc1425547fb8c62 0xa3c1b347fd886a 0xa9c19347ff8516 0x200e13882789003) (w 0x9a4402c19f04ad 0x125422a84c6900f 0x202e0c681ec9013 0xb0a406c4950aa5)) (q (w 0x7440e5480f832a 0xcfc0ef84ca9023 0x205621a84a89027 0x205e2b685611011) (w 0x73a40cc2690ab1 0x17642c2481b833e 0x16160ad80050b1a 0x72a40ec4fb0cb9)))))) (q (q (q (q (q (w 0x20862b6881f83b6 0x1562411c2690f71 0x66c12b4825892a 0x20a61c683f6904f) (w 0x9f2415c1d104f5 0x1074241482d83a2 0x1ae40cf86a0905f 0x20ce02581a69063)) (q (w 0x4a41ac3490529 0x156241bc01b0152 0x9a42ab48398926 0x159c2b083df1077) (w 0x5642188424907b 0x13c0288490884b 0x21064118630907f 0x1232421c4930aa9))) (q (q (w 0x13424848459072 0x77c26648478096 0x21262b68561067e 0x212e1fd83fd0c95) (w 0x212c37184030c9d 0x21363c382dd1097 0x1842427c26104f1 0x132a428c5ff07fa)) (q (w 0x19cc00948538926 0x2156062839c8ce7 0x1a4c42bc3fd0c85 0x1c241fe865690b3) (w 0x16942ec85b490b7 0x16ce2ec85b28b6b 0xb2e14382cb0b4a 0x10642d2c3e10f59)))) (q (q (q (w 0xd3420947ad882e 0x217e16e83cc90bb 0x17da430c5610ebd 0x774431c69d03b6) (w 0x218e39e886290cb 0x1af4433c4030c8d 0x21ae1fe864690d3 0xf32436c29b0741)) (q (w 0x1254265486f86f2 0x21ce151832890e3 0x1ec635e83470f61 0xc9243ac3e30795) (w 0xa6c14a48778092 0x21ee1f1829490f3 0xf1243ec3e10789 0x32c1cf487f87c6))) (q (q (w 0x220e13486289103 0x1afc442c4010c8d 0x8401283a2910f 0x21ae43586c09113) (w 0xc82445c86d0d79 0x1af43d8888d8536 0x1af43d88326911f 0x20ee27d883a9123)) (q (w 0x134426b819108e9 0x225615283a29127 0xdbc1bd87750741 0x1af41cf86670d8a) (w 0x1b1a333c88710ce 0xbf41e44775905e 0x225e2498552905f 0x21a2433c8670f61))))) (q (q (q (q (w 0x1a8a44cc8670646 0xc8435e489b833e 0x219c33386470806 0x221c43583a306de) (w 0x22761c6829490cf 0x14cc29d82170a19 0x191c201888a913f 0x2286058839e9117)) (q (w 0xc9400f80490f4e 0x21ea433c8670cce 0x219c434487b87c2 0xf8c445829490cf) (w 0xf2c35f86c507c2 0x199e33386bf10ce 0x199a433c4fb0a55 0x1ac0e54667910a))) (q (q (w 0x1ec41b7839e910b 0x191c20084030d7e 0x223a333c86b0cce 0xc3414d839b077e) (w 0x21ac1f183e1052a 0xe6a445c8690d8a 0x8e05487a70046 0xf22447c31b0735)) (q (w 0x8e44586670046 0xf12451c88b0791 0x222c01188a300a2 0x14402488988047) (w 0xf2c16f88689133 0xe64445886b1132 0x21a6011836f0cce 0x191c00d84031121)))) (q (q (q (w 0x2b41b788690f4e 0x199c43580230732 0x8cc229853a8047 0x21a622a84c88ccf) (w 0x14cc29b819508e5 0x8e011888690d7 0x3f2443c495098d 0xd3419040fd868e)) (q (w 0x180e30180129117 0x22461cf838d082d 0x227a44cc3590529 0x105a451c533086e) (w 0x14d2452c4190606 0x77c0e648a788a6 0x1eae3d5815a9153 0x14cc455c4f90aad))) (q (q (w 0x22be1ec8558915b 0xfca211c4310845 0xe7a1f8c3f1051e 0xe4c27743f386f2) (w 0x22ce1ba83c91163 0x14da45ac2dd0641 0x4a45bc533032a 0x102a45cc0cb019a)) (q (w 0x20bc1e648bb879e 0x22f61318254905f 0x15ba45fc5110add 0x113a460c3f90aea) (w 0x95a461c2bd056e 0x14417348c581d6 0x200a173c3c9078a 0x15f413c48038aee))))))) (q (q (q (q (q (q (w 0x105c09f8364918f 0x2326147828b0826 0x15ba254c3090951 0xe641cb48cb8b02) (w 0x12b424a847c872f 0xaec01d48cd8a7e 0x23460c988cf8032 0xeea469c46509b1)) (q (w 0xd4c44c48d581e6 0xb2407683ba9133 0x6f425448d78a96 0x103a254c4d909a2) (w 0x111427a48d98666 0xa8c1d144f58a66 0x15041ea83ba91b7 0x21de028887691bb))) (q (q (w 0x9f246fc4bf0add 0x144c2b748e18e7a 0x1d0c472c69911c7 0x115c19d84c691cf) (w 0x5b4251847691d3 0x131a475c5090a0a 0x128c0b648ed8662 0x14dc45b886b0416)) (q (w 0x22de22a88ec8417 0x1132476c5410add 0x23c60bb88ef88d2 0x102a479c32f081d) (w 0x114c22048f587aa 0x23e6093860491ef 0xf6412d81150c49 0x102a47dc5530aaa)))) (q (q (q (w 0x12ec2b748fd87be 0x16bc14348ff8d32 0x24062a1856e8b5f 0x5b4255817911dd) (w 0x112c012844c82f3 0x14240bc816111d6 0x5e6147842109de 0x13cc475c22b073d)) (q (w 0x23d2481c50511df 0x24163218401024e 0x1a4c42e87650d39 0x23b23b2c699120a) (w 0x1a4c209834d0e86 0x190c2008765075a 0xe4c1cf80c90c0a 0x1a64350851309f2))) (q (q (w 0x1d2e22a874a8ecb 0x1812482c69d0e86 0x1d9447749078192 0x241434c47659206) (w 0x2426195840c920b 0x14ca3b2c7650d21 0x98c34444cf899e 0x22de25d88b69217)) (q (w 0x1d94486c2ab0735 0x243e13482548ecb 0x3a40f786890a86 0x13cc32f87a10c4a) (w 0x1d941e683c50726 0x2ac17080128ecb 0x1e861cd839f0556 0x11c028854111f5))))) (q (q (q (q (w 0x197c3d084f691f7 0x9523b2c765090a 0x131a488c26901de 0x3341cf49138656) (w 0x22f23b2c765122b 0x7c190491781e6 0x92c29b4919864a 0xa9400d83289237)) (q (w 0x22dc350491d912a 0x247e4808688916f 0x231a490c34d1231 0x23c40b649238fba) (w 0x249621081b90956 0x4c49288fb0921 0xa3c249839f0156 0x13e432f869702f2))) (q (q (w 0x13dc1c983950a12 0x1a443b2842109de 0xf1402887be91f7 0x13dc1c988fb1166) (w 0x1d94210817909de 0x82a0bcc6970cbe 0x141427784f30842 0x197c0bc87c90d42)) (q (w 0x245448641798d2e 0x1d9627c85528417 0x10323dfc57309de 0x179419f88fb8256) (w 0x246400980730c86 0x24361fc865f064a 0xcc412488a7098d 0x1a3c34c88b70d1e)))) (q (q (q (w 0x7dc0fa816d121a 0x15cc34b865f09d6 0x229e1ea87430d3a 0x1efc453876509e5) (w 0x129418282ff0926 0x1504250869d0ae6 0x1a5c0bc829507aa 0x229e19884ca8f7f)) (q (w 0x1a8245bc453098d 0x104c349490d91c6 0xa5418483050f7e 0x104a3dfc1790d2e) (w 0xa54492c3050612 0x1efc1e28690924f 0x5e414a830905fe 0x5dc22647bf8d2e))) (q (q (w 0x5b4287892988da 0x108427784f70422 0x5e414a84a50f7e 0xee20bcc6970cbe) (w 0x1a2432187bf81e6 0x15041ea892b87f2 0x190a496c17906d2 0x150c344492f8256)) (q (w 0x24ce1bc86909263 0x1812493c371124d 0xb141db49358282 0x24e61b88294926f) (w 0x24aa49dc21d0a6d 0x7d4278493d86d2 0x249c0bc493f8a0e 0xa1a4a0c6930d2e)))))) (q (q (q (q (q (w 0x147c26345a98b52 0x112c3b884509287 0x251607982568ee3 0x25040bc892d1265) (w 0x24b6232853282f3 0x1032489c9130825 0x49c195893387aa 0x12c3218605064a)) (q (w 0xfe432f88b90192 0x190a4a0c2d3091a 0x4c06288f991f2 0x25041cf49478cbe) (w 0x1a5c14a820b02f2 0x21dc41b839e9283 0x1a2a41bc65f064a 0x20dc10549499006))) (q (q (w 0x20bc16b83c50606 0x1a5c14a89410d22 0x123402588b8906f 0x82c07e82d3064a) (w 0x197c41b8693073e 0x20de34b829502f2 0x1a2445cc0f304b1 0x252e01780949283)) (q (w 0x20da43fc2d710fd 0x13ca41bc69d0ae6 0xa1a4a6c50703ea 0x84428745ad8b5a) (w 0x9e24a7c4ef09ee 0x14a24a8c23d025e 0x254e22a85130af2 0xc9426b81b71065)))) (q (q (q (w 0x25561698343091a 0x102c4abc1370d15 0x20dc4aa820a92b3 0x197c34b8179052a) (w 0xe7c0628604906f 0x6dc26b4955875a 0x257647b84d092b7 0xa1a4afc069062d)) (q (w 0x4b434545b58b6a 0x10324b1c64312c3 0xd444b2c5e5125e 0x24ec27949678656) (w 0x25ae481883692d3 0x25b61cf82250a6d 0x1a2a4b7c8f70a65 0x153c46a49718aee))) (q (q (w 0x153c07783ba91ab 0x24543d0848892e7 0x13ae0bc865f09d6 0x190c2f283d511f5) (w 0x2414449832b06a2 0x1a8434b839b052e 0x13dc20d896b02f2 0x82a275c20b09d6)) (q (w 0x13ac34883c505ba 0x1a42275c8370726 0x217447385410ede 0x1a2c11e89228f43) (w 0x23241b281410c0a 0x105c08c8413051e 0x1a3c25d891e91cf 0x144c27586930f42))))) (q (q (q (q (w 0xe4c34c896b0d42 0x100434844eb906e 0x104c18d8643078a 0xe6c10588570d26) (w 0x13ae41b839309d6 0x1e860f7819b1281 0x190a41bc49b098d 0x1a223d0c5410f42)) (q (w 0x13ac477485781de 0x23ee200864289d7 0x14c17249058d22 0x241a48fc48b0912) (w 0x13aa491c68b047a 0x13ae4b586a10f92 0x1f2605789150025 0xbf44a0c2fb0825))) (q (q (w 0x197c3e488b292d7 0xa3c02982e509ee 0x1f26151839a8cbf 0xb743d0c7a10d21) (w 0x122427b87c10cbe 0x197e27581790842 0x197c14a82d70f41 0x108427b84890d2e)) (q (w 0x13ae0bc84eb0f82 0xee232fc46509a1 0x150431283ff01da 0xee442b86248f43) (w 0x29e053820e90af 0x7e2107c1590845 0x10dc28641f982ae 0x109e0ac84268847)))) (q (q (q (w 0x1e3a0d3c155034d 0x10dc287450d886e 0x11ce21984728a1f 0x12aa23bc43308ed) (w 0x10cc23a44ab886a 0x6860a681a088eb 0x1da2230c42b08c1 0x9fc14c47698b06)) (q (w 0xb3e14082ce8533 0x68a166c2810599 0x10ac23141a3829a 0x140e217850288c7) (w 0xdb224fc42d093d 0x52c0ba436d8506 0x107e0a8841e82eb 0x23723c7c0c50fe1))) (q (q (w 0x15e422f48dd87f2 0x7ce0a781f288bf 0x20ca2d0c6850b41 0x150c403483382aa) (w 0x23062a088c0900f 0x1d32464c3eb1191 0x5643fc474d895e 0x25d62a083b68ff3)) (q (w 0x22f24bbc5830815 0x100c46c49798a86 0x25ee1fc88f491b3 0x131a4bec57f098d) (w 0x100c4af497f895e 0x250e2b4894292bf 0x12293c57d0a4d 0x16340ad40058b0e)))))))) (q (q (q (q (q (q (q (w 0x161e2c7815a8afb 0x56a2c6c59102b5 0x16540ad458f8b26 0x16462d3828682b7) (w 0x1302143c5ab050d 0x174c28b44c18b96 0x16562ea85168b27 0x16c228bc5d70a2d)) (q (w 0x17642cd45a78bb2 0x16ae2ed85bc8b37 0x16422c3c5db0b0d 0x17442c645918bb6) (w 0x16a62e885a88b1b 0xa1a2c7c5cd0b1d 0x16ec2c542878b9a 0x162dd80048b17))) (q (q (w 0x4a2d6c5bb0b59 0x57c009415382a6 0x5660ac801282bf 0x4a0a4c1490025) (w 0x55c009415582aa 0x5760ae801282af 0x4a2d8c6690025 0x19e400945bb8c82)) (q (w 0x172e34180128b7b 0x4a2e6c67f0025 0x1a1c00945d18c46 0x175633d80128ba7) (w 0x5b2009c5e30025 0x3c0b6400b8016 0x46008816c801f 0x5b62148285083d)))) (q (q (q (w 0x117a20fc431084d 0x15dc2cf44278966 0x167e1b7887c88bf 0x1d322ebc40111a9) (w 0x13c3fc45d98af2 0x178e09588d88bb7 0x250a311c57512f5 0x24e427546418af2)) (q (w 0x25ac24446698d2e 0xfb442b467989d2 0x19fe2a0867b879e 0x104c1a9886b1219) (w 0x150434c86970cfe 0x1a0e275866906d2 0x13ac33481790cf1 0xc9402587e68cf3))) (q (q (w 0xb4c24686879232 0x1d0c25d83530d1e 0x19e4341474d8d32 0x19a4275837d0e9a) (w 0x1a444b888fb02f2 0x179403486428cf3 0x13ac1bc86788d07 0x1d360bd84508cf3)) (q (w 0xb940aa87f9854e 0x14c14a837506ee 0x1d36154874c90af 0x13ac3e0896b10ad) (w 0x5e421084890d2e 0x11d426c46798cf2 0x11d640a81bd02c2 0x83c27748579126))))) (q (q (q (q (w 0x202434e487d8cf2 0x15c4195820b10ba 0x14141c986a10826 0xa5434c84b510fa) (w 0xdc433c869b0d2e 0x15ba404c697052a 0x1a6c2a588d5896a 0x236647d85130cf2)) (q (w 0x1a42486c54b0add 0x200a46cc69911b2 0x23643504939847a 0x250e16483b691b3) (w 0x23ec1a9867f0825 0x202434b886b06d2 0x19fe34888d910fa 0x19fa43ec30909ad))) (q (q (w 0x11743d5467f92e2 0x9c4345445b88b6 0xfb422ec6250aae 0x1a6c348854b079e) (w 0x202433c867f09f2 0x104c1a0820a91b3 0x19ea46cc80911b2 0xda434d86910a96)) (q (w 0x120233dc69111f6 0x152c2aa83bd04a2 0x25ee131827a91f7 0xffc16488fb0d11) (w 0xd0434e868f092a 0x12d433d841306a6 0x1a6c34888090d32 0x23641b484f90cf2)))) (q (q (q (w 0x235c321467b8cfe 0x19ee4b8867a8cff 0xde41f189410789 0x19ee33d880911b3) (w 0x13da404c38d1161 0x2332458c4f1071e 0x12dc48648fb8592 0x260625b856e9283)) (q (w 0xc9c190804d05d1 0x260e1c988ee85d3 0x1a0c18a4985871a 0xc34473835f0d07) (w 0xcac33c869b096e 0x23bc28286a10826 0xc3417386910592 0x1a5c14a89850d36))) (q (q (w 0x1cec26548e78cf2 0x1a743fb85e5092a 0x104c42e832b069e 0x2052477c6790d36) (w 0x205626884d9037a 0x23ba4c3c23d04f1 0x1a3c34b8295130a 0x233434e48e791ce)) (q (w 0xdc447348ef8d36 0x1a42473c697052a 0x1a3c1ff837105ce 0x262e1b887c89313) (w 0x19e44c288e71312 0x239e34b82950cf6 0x16224c2c53f0add 0x1f7413d498984de)))))) (q (q (q (q (q (w 0x9a4457498d8e7a 0x263e4c0869a915f 0x235a4c8c5051259 0x19fc312499387b2) (w 0x1a0a33fc3cf07da 0x19fc209832b06aa 0x1a6c47382c9096e 0x87427a46838cf2)) (q (w 0xbf43d744f58a6e 0x1d9a4cac3410826 0x1a3a4cbc6050e7a 0x239c33d8683132a) (w 0x1a0e138827a8cf7 0x24324cac90b04f5 0x1f9a486c69b0fee 0x266600780110016))) (q (q (w 0x12a24cdc36909e5 0x20ac26c499d88ca 0x125434e482b88ca 0x32c06687e6933f) (w 0x1fdc43188709343 0xcac1aa83530d3a 0xf8c34584130d36 0x239c33c867b0d22)) (q (w 0x19ee15483a28cf3 0xde41e282d10f9d 0x239c33c890507c6 0x1074272467992e2) (w 0x239e2a3856e90c7 0x208c34449a38a22 0x151c1e7845c934b 0x26a620d84e4934f)))) (q (q (q (w 0x1a4435084fb134d 0x1a5c14a83eb07c2 0x25d24d3c6790d3e 0x13841dc49ab8592) (w 0x26be112839e935b 0x25b61c9838d12d9 0x269e4d38697052a 0x7442ac849309ad)) (q (w 0x26ce07783b89363 0x151c2ab89ad1221 0x131a4d6c0ef04d2 0x12c42b749b58962) (w 0x155a4dcc68f136f 0x151c1ec89bb84e2 0x1a2a4dfc4fb137b 0x26e24dec4fb137a))) (q (q (w 0x19e434f85470a22 0x265c34549b98d3a 0x26f43128997827a 0x105c08c89b9069e) (w 0x1a7c35089a70826 0x12aa4dcc69d0cf2 0x270e24889c18372 0x4fc39e49c58912)) (q (w 0x27264d38416938f 0x13924e5c8bf0d41 0x16b42e149cd89f2 0x8f448588c68b87) (w 0xe7c49188029217 0x4f434589238c4a 0x16b42e449cf8232 0x27460da85c9893e))))) (q (q (q (q (w 0xc4c23082c70b85 0x1a413e81e30a56 0x82c14b84390c86 0xe0c34686950736) (w 0x1a7c2888697052a 0x217434784c30cf2 0x104c1af85e50656 0x13ec345823d134e)) (q (w 0xda44e786050232 0x35a0f1c6790d3e 0xac1d7839f0182 0x273c302823d03c6) (w 0x1794345811906d2 0x35e4d3841306be 0x78e07683d90771 0xb1e09e86430c4a))) (q (q (w 0x35c163890b0c09 0x19e434f85470d16 0x1a844dc89c90232 0xb1e02687e681af) (w 0x1f9a189c4fb12a5 0xebe1cf89150152 0x14ae1e283c900a2 0x1a5c14a890b86de)) (q (w 0x1a724e7c9a71373 0x8cc13e49d3936e 0x21dc48c87e693ab 0x273c34849d78786) (w 0x15242b740d781ae 0x215406387e6939f 0x8f44304855873a 0x179434588550c0a)))) (q (q (q (w 0x21741a7831b0d3a 0xf141e480510f9e 0x104c20b8119120a 0x155242ac90506de) (w 0x215406b4861892a 0x1a844d38697052a 0x12dc164831081af 0x208e1ec88228623)) (q (w 0x126e24e849b0f55 0x231a42ac13504f9 0x138c48848c784c6 0x1a243d084e38a8e) (w 0x189432183d911ce 0x1a7c34e88c90962 0x1a5c14a868f0cf2 0xe3c4d7853a8f43))) (q (q (w 0x276634c892d08ca 0x1a7c2a3856f0976 0x1a443d0868f0cf2 0x276e06b8697052a) (w 0x1e844ed851513b1 0xa5406b86790d3e 0x200a3d0c6910d2e 0x4644ca49d98466)) (q (w 0xe3c4ea8536932b 0x1a7439e899493b7 0x2174209834f0d16 0x242c4d387a11392) (w 0x1e8634b8295134e 0xe7a4cac2dd1389 0xf644d649c5844e 0x2386470868a935b))))))) (q (q (q (q (q (q (w 0x269c3d089b91209 0x14442a389b68f43 0xfb44de8624934f 0x19e434f86910f42) (w 0x265e08c89969373 0x151c3d0835313a5 0x19e434f86a10a22 0x1a8434789b90826)) (q (w 0x4fc4cb49b98d22 0x26f62a383b6932f 0x26624e4c4b1117d 0x16d41b649998d2e) (w 0x269e4d386a08b6b 0x11824e5c5471395 0xda41db4461830e 0x277e0f4899893bb))) (q (q (w 0x13aa4f0c4fb0aa5 0x1a6c4e4869f127a 0x1a742a083d50d42 0xe6c0568380927b) (w 0x278e14f89c98742 0x154c3dc81b5093d 0x127e2e3849e93cb 0x279e14f84670895)) (q (w 0x10324f4c3690771 0x171c4f249eb92c6 0x1a5419689ed8b52 0x13ec4f584b70d1a) (w 0x272c1d283a9134e 0xdac1db49ef8d42 0xcb44f285c70b52 0x13ec25b830f065e)))) (q (q (q (w 0x1a8434686950812 0xf544f789cb134e 0xdae14f844a861f 0x247a2d4c29f0741) (w 0x1a6c210893d0512 0x190434c8493092a 0x1a8418689d30a26 0xcc4187869f0766)) (q (w 0x10844f345c78d3a 0x286050836c8c83 0x1a7c0bc864111fd 0x13421b6c9810d36) (w 0x134a49ec2b9056e 0x69a4d3c4d7057a 0xb6c17d84d7036e 0x1f042108489123e))) (q (q (w 0xdb42b784bb0d32 0xecc18689810d36 0xdb62e3830f0d3e 0xb6c1be874d0fcd) (w 0x1904244891f09d6 0x2841db42db8842 0x126414385b711ba 0xb2434686950aa6)) (q (w 0x225c16d869b0143 0xdb4289851b0d32 0xe941d483b3061a 0x171c350830f0d3e) (w 0xc3e154878085b7 0x102a1b6c421129d 0xb6e16d85b792c6 0x1a6a2e3c4210911))))) (q (q (q (q (w 0x3241d047c18c82 0xb6e1ea82da9303 0x170429484610a59 0x3d43f344618b22) (w 0x118627d84608a5b 0x16461bc864109d5 0xf141e482e3075d 0x128416b8488875f)) (q (w 0xaa4444844e8b83 0xf2417180f50fce 0xd5c26a4889878a 0x69c2f181b70bca) (w 0x12341e5804f0c86 0xdbc14a84a105ae 0xab429484531112 0xf7427d862508c2))) (q (q (w 0x1a3434a869707be 0x1a6c2c8869f079e 0x1a64258869d096e 0x1a841ed86910976) (w 0x3dc3f3446185b6 0x13561e283cb06f6 0x23e2180c3010129 0x15ba2c8c947018e)) (q (w 0x33433d446188c2 0x14ae1bc852a8bc7 0x1a8423085110d3e 0x118616d8691079e) (w 0xa543f3829f0f01 0x19ee34b82d705c6 0xdec33d830f09a9 0x1a6434d83af1216)))) (q (q (q (w 0x1f9a187c4bb096e 0xc3c2b743af86f6 0xf3c34883df0c4a 0x1a8423083ad0c0a) (w 0x14ac34f851105b6 0xb6c34886a1079e 0x11862c485c4861f 0x171643780f707ed)) (q (w 0x16da33dc29f0735 0x98c2ab4889861e 0x9e247cc68b0d12 0x8bc2274947825a) (w 0x272e14f8467073e 0x18924f2c67b09d5 0xb8c1e680f7134a 0x13ec4aa89150fce))) (q (q (w 0xa544d489e6934b 0xda41b789ed05d6 0x1a5434b8479134a 0x1a441d283a90d1a) (w 0x1a7c4c784fb0986 0xa2c2e249a591fe 0xde427582e30512 0x24543f3898f0b8b)) (q (w 0x26941bc852b12aa 0xb6c348830f080a 0x2032187c6a11112 0x3dc43749a589f6) (w 0xc3e18789d293df 0x144434f80c907e5 0x22241d68605061e 0xb6e35082db0d22)))))) (q (q (q (q (q (w 0x12420ccc0330331 0xb8c187c3cb009e 0xb6e49882da9113 0x27c622882b90899) (w 0x9e24f9c331081d 0x86428749f58466 0x171c17e891e93ef 0xaa41d049f98842)) (q (w 0x27f6150829493f7 0x104a4ffc0b90169 0xa5c2254a019132 0x281629285569407) (w 0x25424c6c98d0d15 0x26324a8c6250fba 0x1794312868b0262 0x26344a88934931b))) (q (q (w 0x125434d49358d16 0x1cf434c84cb0ec6 0xd6c15e82b70bb2 0x9da2ecc6790656) (w 0x13fc24d823b03ca 0x25462ac85570a02 0x18249ac9971269 0x176c082808b036e)) (q (w 0xc2c24684d70912 0xd4c16b84a10796 0x35c1ac841280c3 0x274c34b841700c2) (w 0x14f428882db0d26 0x1e82030c6a10d3e 0x22e209835906a6 0x14f42888061131d)))) (q (q (q (w 0x1ee2030c6a10d3e 0x1841e783e50fba 0x13ec34582db0d26 0x2722030c6a10d3e) (w 0x278a06bc28b056e 0x26e447f81058516 0x144416d8693061a 0x184350869f0a7a)) (q (w 0x176449a841480c3 0x1a84045869d0962 0x263616d869300c2 0x10624c7c8ed0d21) (w 0x1e7434e84b10bb2 0x1a4c03086790d42 0xf9449145d985b6 0x18434586a106f2))) (q (q (w 0x1a4c4c685d90232 0x1f0434c492385b6 0x23923e0c4bb096e 0x119c40a46418c82) (w 0x190447289978512 0x248c34885410f82 0x104403086790d42 0xb6c349898d0bb2)) (q (w 0x18449a869c80c3 0xb6c34986a10bb2 0x5b60b684e480c3 0xa5216dc2c90629) (w 0x227a2ecc3e907ce 0xf9c2ec864188d6 0xc244e047c18c4a 0x20aa472c4890922))))) (q (q (q (q (w 0x16740d0482b9212 0x14542b741a18b1a 0x1032491c6990b3b 0x263634e89358662) (w 0x26e634c8515136d 0x118a4e0c2a10741 0x267434e45c38b86 0x274e34b832b0662)) (q (w 0x1194496838f113d 0x1134111853a93c7 0x6344ef8362940f 0x12144efc4d309a2) (w 0xa2c147850b078a 0x24b444f853b13c6 0x1a7434b8465140e 0xc3425d84b10d32))) (q (q (w 0x128424449e380c2 0x282e23782949413 0x278e34889e30add 0x1244252804f034d) (w 0x210c2ed4a0d8912 0x33429b87e709f2 0x283422283a1044a 0xb5c1e283cb06f6)) (q (w 0x242c44f846b052a 0x1a2c34482630d2e 0x278c28a86991087 0x278e348869f00c2) (w 0x27ea1b5c46b06d5 0xf9c44f4a0f819a 0x2584345882b0fba 0x18423283cf0d2e)))) (q (q (q (w 0x28461c9889e8fbb 0x227a509c465125a 0x82a50ac28b08de 0x1f7447f4a17913a) (w 0x23fe25084d08fbb 0x1f7428a8a130d31 0x1f7634f80610d2e 0x103434b81210f81)) (q (w 0x1f7434e8331079e 0x1a744dc869300c2 0x278c349869f0fba 0x26623e0c6910c86) (w 0x8941d047dd831a 0x11341b789c49373 0x278e232889f0a76 0x170a1d7c3af0735))) (q (q (w 0x131c26582b5030a 0x103420783db07ba 0x10e428c868d0d2a 0x1a744b080610662) (w 0x170e030869713c6 0xdec50cc0f50791 0x286e26a82d90fce 0x278c34e84950b85)) (q (w 0x107c03084b70d2e 0x1a4434f89230d36 0x1a6c25b86430d26 0x119450345c38f82) (w 0x1a7c29e85c28f83 0xa2c15e889e8b87 0x184421869093c7 0x1a74258869f1246))))))))) (q (q (q (q (q (q (q (q (w 0x227a421c5c30116 0x278c3d0828f116e 0x184209832b0d2e 0x210c34d84950962) (w 0x210e2e1808b0d3a 0x1a6425d859d0d3d 0xf841f187a10c82 0x1842e186911086)) (q (w 0x167634f853d0d2e 0x277a2e1c8e70d3d 0x13e4285828f112e 0x1194496889f0a76) (w 0x12c434c869d020a 0x15bc18686970976 0x1a7c2a3869307aa 0x210e030859d0766))) (q (q (w 0x1a2c131882b1319 0x145434c89610d12 0x1a7c03086431086 0x210e349859d07aa) (w 0x26f244bc2450a6d 0x92429d48b7858a 0x1e824b0c46d1247 0x1f1a4c6c28b051e)) (q (w 0x12223e3c4bb0962 0x128417e89bd884a 0xae43d0808b08ca 0x25ac222848893bf) (w 0x272415c87a1124a 0x1a5c44f859d0766 0x28764218061131a 0x21ac23981630845)))) (q (q (q (w 0xae44ef8a1d143f 0xecc34b889f1392 0x210c4c680610b3a 0x287620d848a93bf) (w 0x26d2510c331110d 0x125433f84130656 0x1e8422984650d3a 0x1a6c34b8641113e)) (q (w 0x2634030859d13be 0xa5c4e446419086 0x226423e849312ba 0x1a6428a841d11de) (w 0x151c1d986970c82 0x1a6c16484b70d3e 0x210c4c6859d13be 0x167644c88fe88fb))) (q (q (w 0xda427582b90735 0x225a320c5631256 0x158c1db467f8a0e 0x11f41ea86409087) (w 0x14cc27c88f88c83 0x1841ea86410ac6 0x17144d0839e8c83 0x13da44bc52b06f2)) (q (w 0x108450348f986fe 0x190444b869091ff 0x25f2320c47d0d26 0x136a44bc331092a) (w 0x98c41544db83d2 0x210e1b488429257 0xf54421830d0415 0x288434e846508de))))) (q (q (q (q (w 0x1a6c164856900c2 0x158c406484388a6 0x129c4cc480d87aa 0x181440a84d1049e) (w 0x18420489590656 0xe9c050495987aa 0xf5423e84dd0756 0x28412586048143)) (q (w 0x14ec283856312b2 0x14cc27c880d0d3a 0x18423e869b1086 0x13ca050c6410d26) (w 0xbfc1e2480d843a 0x221c34e48438612 0xae410589d308ca 0xe6c34d830d08a6))) (q (q (w 0xf3c3b28532910f 0xa523b2c4950a56 0xa7c4ce89598606 0x25f611084f692bb) (w 0x14ec282895d041e 0x221c3b2869d0a66 0x14ac1bc839f0736 0x1a6c2b185690d2e)) (q (w 0x284348806108fa 0x1a6a050c6930c82 0x2842b74641930a 0x1a6447f869a8143) (w 0x28425d84b70f8e 0x1f72050c06108fa 0x1d9626884d90946 0xfd2050c9310141)))) (q (q (q (w 0x1f1e2098419138e 0xa244c683b3099a 0x19e415e84530962 0x1a423eec47d0142) (w 0x19e415c87dd0e6e 0xfd2443c47d0142 0x25762098419027e 0x46409f89490c49)) (q (w 0x221c19a85e50832 0x19e415e85370466 0x221e030847d0142 0x1f7419a895d0bc9) (w 0xaf4144898d0766 0x1f7623e80a10cf2 0x104c22ec3e508b9 0x221c27c87dd0d22))) (q (q (w 0x11f40508679057a 0x10841b547dd9262 0x106408c827c910f 0x1a2c4dc82b70f8e) (w 0x11f433c8289131a 0x18429d82330142 0x117429547c78fba 0x11f43ee853309f2)) (q (w 0x117605087c700c2 0x11723e3c11911c1 0x1d9440a445d9262 0x14cc29d85070fbb) (w 0x117434e889908de 0x19e4144898d0d2e 0x117603080a108fa 0x104c20b835b0f8d)))))) (q (q (q (q (q (w 0x50a3e3c53b0466 0xaf43e348e18496 0xf3c045869d0826 0x28423e867908ba) (w 0x28243a1406180c2 0x22e16987af084a 0x12d43fb84650d31 0xa8c22540a18d36)) (q (w 0xb2e01f82ca88bb 0xc8419480730ffd 0x89c228841f05c2 0xe3c4d08537125a) (w 0x1f2415189c90742 0x11f634f85150d32 0x69a3e3c4f90f71 0x107422049318372))) (q (q (w 0xc843d782970d32 0xb3401f82589293 0x1eec4f685b309c2 0x3cc2eb83b905da) (w 0x1a3434a86430a8e 0xe0c20682b300c2 0x1a3c190829b052a 0x12bc344869700c2)) (q (w 0x1a7c3d789630d32 0x28404584790b6e 0xfe2e180610d1e 0x22e15287730741) (w 0xb1432185d70d11 0x1f743a1403f807e 0xe3c14787c90b86 0x14cc29d889f0a16)))) (q (q (q (w 0x1843478697007e 0x12d422e8698807f 0xb3634d841f0142 0x170a176c38f0529) (w 0x18434783b308fa 0x1dce15189808b87 0x1f7603a80730fcd 0x1ffc3ee89370651)) (q (w 0x27241c78373125a 0xecc3e482a306d2 0x1a3a49bc69f0a8e 0x24dc3a1806112ce) (w 0x184347847d007e 0xfe2e183b30d26 0x181419089571211 0xe843f380c905be))) (q (q (w 0x1f241518a0f06f6 0x18434785150d32 0xcac3ee896488fb 0x1a3c16e83210652) (w 0x24244a445c380c2 0xa54229895705a2 0x1dcc1b5845d0c0a 0x170c34d841f059a)) (q (w 0x1f24151837b06de 0x1a3c34f847d0d2e 0xe3c3b7493780c2 0x92c29d49578726) (w 0x1a4449b869292bb 0x20cc1924937807e 0xa541c9890a9067 0x1a5c3fe89e3099e))))) (q (q (q (q (w 0x12440dc8833060a 0x267a419c2dd0912 0x13e41478553102a 0x151434b8533113e) (w 0xeba4b2c69f0d36 0x252422082df052e 0x25921d7c08b083a 0x1a6c16683af08a6)) (q (w 0x164420542cd8d3e 0x27ac19582cc875f 0x11f4030868f1066 0x1a64212869f0d22) (w 0xfe349803f126e 0x1ebc04582c7064d 0x1d0c47342cd8546 0x16462ec83ca88fb))) (q (q (w 0xe82419c8d50d31 0x1f2415182cd015a 0x239e030868f059b 0xdcc3ee88b70651) (w 0xa8c1b489c90ffe 0x239c348869f0f92 0x144423e80610d1e 0x1a4434f803f0d42)) (q (w 0x13042d5816c88fb 0x1f241b484fb1346 0x1a3c23c85110872 0x1a7c348854700c2) (w 0xa6c4e4416d8986 0x12c19244c18516 0x16ae17084910a8f 0xdcc1cf8955075d)))) (q (q (q (w 0x128414a85ab0fce 0x1a8434b808b1126 0x259c21280610d1e 0x1a3c350816d0982) (w 0xfc349847d00c2 0x1f241bd85c282db 0xebe030868f0546 0x1a4a23ec29d0641)) (q (w 0x14f44f043af875e 0xebc21284890926 0xb7434f803f0d42 0x5b6030868f02da) (w 0x1f9a1d7c2d31411 0x275a2e1c5ab0116 0xb743b783cb0162 0xcac20486928fff))) (q (q (w 0x241c1d048b791ce 0xa8c45b88e7875a 0x1a3c01f86a10d26 0x13ec3dc48b780c2) (w 0x1a842888832920f 0x22dc34f869b0a8a 0x162201fc03f02da 0x7ca0b6c1e103ca)) (q (w 0xb1419248b783fa 0x255614d84ea926f 0x140a2dbc5b70d25 0xa52281c5ad0b9e) (w 0x17941a2834b1316 0x173e34b892f059a 0xa2c2e2852d07ed 0x1dbc48e83cd0512))))))) (q (q (q (q (q (q (w 0x13ae1bc82dd09d6 0x1dc41be82bd0b85 0x1a5c21089e50ec6 0x173c206452d8546) (w 0x18434782cd0656 0x8241c485028b87 0x171617083248413 0x22022e7c7dd0fce)) (q (w 0x173c2f2488186fa 0x1034195833f0116 0x141427745cf92c6 0xb5443c492f86e2) (w 0x1f9c3ee8325064e 0xcac19f808b0bca 0x258e34b8963081a 0x8262ac82090aa5))) (q (q (w 0x173c107892f12c5 0x173e350869d1102 0x263a4aac9550735 0xfc030868f09d6) (w 0x23063a188c089d7 0x1a4c01f85c30b9d 0x1a622e1c0610d1e 0x24322e7c5130ee6)) (q (w 0xa8c39b86910a5a 0x14641d686050b9e 0x13aa296c0610d1e 0x1a3c1d686050b9e) (w 0x170c296874300c2 0x1904349803f0b6e 0x1a3c1d686050b9e 0x16dc296874300c2)))) (q (q (q (w 0x13ae2e18693007e 0x20d2296c2ff09a1 0x13a422e45c38686 0x173e232892d0f92) (w 0xa541a4846f1029 0x12341a186868c0b 0xdc434b8179052a 0x22320bcc95506fa)) (q (w 0x119447f46418692 0x14ec28387648d0f 0xb840bc47658a66 0x22c3b287e708de) (w 0xdc42e1895506fa 0x9623b2c69712aa 0x16d410480a308f6 0xeec20683850566))) (q (q (w 0x190c09580f30772 0xc9434880730bca 0x21dc16a82eb10de 0x24bc3f386890c0a) (w 0x1a3434a86971102 0x14fc2e7820f09ba 0x22c35087650d36 0x181212cc0610d1e)) (q (w 0x83c12c8343125e 0x1a3c34b85cf0eca 0x25d212cc6a100c2 0x9642db45cf858a) (w 0x966275803f0d26 0x170a2dbc18d09b1 0x1a5c3e482cd06e2 0x5e416986688bcb))))) (q (q (q (q (w 0xc9c163832082f3 0x5e41a4829b0116 0x23520bcc95506fa 0x144c0bc869b0a7e) (w 0x18434785e50d32 0xb1e17f847482f3 0x224a23ac52d1029 0x5e401f42c7858e)) (q (w 0x227201fc25909d6 0x23a4165417985fa 0x1a5420e88ef08fe 0x1fdc29e80610d1a) (w 0x96634d869d092a 0x1a64165c46508b9 0x13ae28885150d42 0xb4422084531029))) (q (q (w 0x14b61938325052e 0x26522f2c2a311cd 0x6c4fd8425141a 0xf2c26a82a50652) (w 0x286c14a44d585ba 0xe8422882bd0042 0xa8c22e890b059a 0x135420f82590d32)) (q (w 0xf741ed83cf0d2e 0xf5434883df0c4a 0x1843478693007e 0xdbc14a42598d3e) (w 0x1ffc3b783430692 0xf5434883cf0d2e 0x1843478693007e 0x1a8427d8528859b)))) (q (q (q (w 0x13ac22e82cb08a6 0x13ac34d853d1066 0x1a8226ac0610d1e 0x135441982cb0bca) (w 0x184347869309d6 0xb3420f869b0a7a 0x14aa12cc69f04b2 0xf543488259079e)) (q (w 0x113a01fc693007e 0xdfc50c425982f6 0x5ec153844e859b 0xe8405687c889ab) (w 0x2a446d44eb8546 0x89c29b452b8162 0x263407e84188bcb 0x4fc34b80610d1e))) (q (q (w 0xdf41cd4669807e 0x104a349c29b0d13 0xfc4c6869581fa 0x1d9634b80610d1e) (w 0x1f323f3c4dd0981 0xfb43d0829b0116 0xfc4c680fd0eca 0x19a434b80610d1e)) (q (w 0x1a84229889e8cd3 0x122434d89a51292 0xf6429e869d0e86 0x109449286250d22) (w 0x1ebc34c851509ba 0x104c33483f505fa 0xfc34b898d01fa 0x26f2312c0610d1e)))))) (q (q (q (q (q (w 0x263407e87af09ba 0x1843478697007e 0x1a6c05089488ecb 0x134444984530eca) (w 0x1ebc34c85150c4a 0xfd417e89250512 0x263407e84130cd2 0xfc030868f0d2e)) (q (w 0x18961df839a8143 0x263407e829b0642 0x1e8434b80610d1e 0x104c34cc03f07c6) (w 0x1a3c34b898d01fa 0x286050803f00c2 0x263407e83f50825 0x19a434b80610d1e))) (q (q (w 0x28434f86790512 0x3f42098699007e 0x1843478697131a 0xa6c1cd403f807e) (w 0xa52050c37900c3 0x25c401f46698726 0x19e61ef8556807f 0x1a3e28084ff0935)) (q (w 0x12aa34bc4210ee1 0x54a34cc50f02ce 0xe82010c021015a 0xe2c101469b854a) (w 0x4040c181af05ea 0x66c0e541018206 0x80e0ee8526835f 0x188a17ac3d70819)))) (q (q (q (w 0x1084248438b875a 0x1dc625688708ecb 0x20923d0c1e704f5 0x1c40e547ff8a7e) (w 0x20ce0ee827a904b 0x20d611b826b04f1 0x9ac13c82050aad 0xfb41f5829490e3)) (q (w 0x56a46ac413113b 0x14ea473c1d303ae 0x233e46788d1032e 0x2392477c1db12f5) (w 0x2c41e248ff8b82 0x29408b490b8796 0x10844e140a58226 0x15d447a490d8b8e))) (q (q (w 0x25262ba840a925f 0xeea4aac0ef100d 0x212432c49638592 0x216414a84530686) (w 0xdbc3c8844f0bc2 0x247400d801d00ea 0xa8c19480490ce6 0x212c3f6852b0f5e)) (q (w 0x212a00ec3fd0f0e 0x1ffc42d452b8d36 0x13c3228269108a 0x2a448a86210ce6) (w 0xf141e683cf0bb2 0xe7c32c85670ac2 0x1fb43c3829506de 0x21260668672908b))))) (q (q (q (q (w 0xdbc425888f1089 0xd443c387ed052a 0x211642583450696 0x11fa4b2c0a90ce5) (w 0x1cc1924967833e 0xc8a4b8c8451096 0x1e1a4bac2a500ea 0x209c2464985879a)) (q (w 0x2636054839e904f 0x263e3c3837b130a 0x25d44c789710ce5 0xc9a4b8c8451096) (w 0x26324bac2a500ea 0x25d4339898f86f6 0x1e1c4b882df108a 0x15b429649959096))) (q (q (w 0x22cc3f5852d8ad6 0x213410782d1052a 0xa6c4ca82a30fd2 0x212c4b88845064e) (w 0xe6a4cac7ed0f0e 0x19cc1bd8995063e 0x25c416f884512ea 0x7324cac84b0f0e)) (q (w 0x32c424499982de 0x267e22982c29093 0x23324d0c8490745 0xa544c788b30fd6) (w 0xa6c3f4820f0ce6 0xb143f682a3054a 0x212c3c382df05a2 0x213442d89950cb2)))) (q (q (q (w 0x22cc4a748cd92e2 0xeb4189865b06f2 0xdec4d048b38cba 0x1e1c42589750ce6) (w 0x21144b882df119a 0x20f2422c7871096 0x2a41e6483d903a 0xa943c38673073e)) (q (w 0x14ca466c84b0736 0x114c41e89719422 0xa5c2b5856d0882 0x212c14d85d90c42) (w 0x196c32787ed0f0e 0x191414a88090fd6 0x1fb44c288770606 0xe6c14d8439041e))) (q (q (w 0x23343e888cd1096 0x22ca220c7871096 0x14b421c865910d6 0xf0440483930fd6) (w 0xc7c18d8439041e 0xb4414a878f10a2 0xb7c33987ed0536 0xe6c15287870882)) (q (w 0xf2218fc64f1096 0xb7c339831f131a 0xe6c15287870882 0x287c44f431f9096) (w 0x110640e84e48783 0xc82296c5670ad6 0x23dc254483d8692 0xa5416a88770796)))))))) (q (q (q (q (q (q (q (w 0xa9414d86730f2a 0x1fb42b5856d052e 0x1fac1b7837b0872 0x212c3c3831f06f2) (w 0xb4430284408f2b 0x1fb42b3856b0642 0x1e542e1884b0f0e 0xdbc1b4884b0fda)) (q (w 0xc7c1bc87eb0cb6 0x278c14a44418f0e 0x14ae00d852a8f2b 0x1fb43ca82890781) (w 0x1e563c3837906de 0x1e1c42582d10641 0xcfc2b0897e90a3 0x125432788450bc2))) (q (q (w 0xc8416f86729167 0xe84459899f002e 0x1fb43ca8851052a 0xdbc1bd84391096) (w 0x110432c885b0a5a 0x1e1c1bc865b0fd6 0xf0200bc31f06d2 0x110429680170536)) (q (w 0xde41b7865b0fd6 0x212c3f6831f06d2 0x16aa00bc4390f0e 0xa6c3398295060a) (w 0x212c24487ed054a 0x190414a431f909a 0xc7c45a83050ffa 0x109424484910372)))) (q (q (q (w 0x1fb41bd837906de 0x110642687871096 0x123432284931031 0xe7c0548673009e) (w 0xf3c48e85670ac2 0x1764310884d079a 0x212c3b7839b0536 0x5c22087ed0f0e)) (q (w 0x273429940178872 0x1e560f384cc8a5b 0x19623fec8530919 0x841d048519152) (w 0x107c22880218736 0x213400b86550546 0x214e425878705be 0x214c1bc884911b5))) (q (q (w 0x5c32a878705be 0xdec33948539096 0xa8c194839b0a56 0x214c00b86551096) (w 0x17641fb452b8f0e 0x12341e5836f0612 0x230c228841f0736 0x7443787af0fda)) (q (w 0x14ac02587870c9e 0x195415188530652 0x2142295c84b002e 0xf2c18182950c82) (w 0xa8c19480630f5e 0x21142f087ed0ada 0x21643c3864f003a 0x212c00b865510a6))))) (q (q (q (q (w 0x1f2200ec52b02de 0x195400e852b86de 0x5e3c3884b002e 0x22aa00ec7c91095) (w 0x2bc35584f304d2 0x176443b86310ce6 0x20bc1e283cf0606 0x1fb42b3856105a2)) (q (w 0xa6c152801707fa 0x21163c3884b0736 0x18c40f7890f0d55 0x21bc1f384f301d2) (w 0x159c426876f12ae 0xa6c42282950f0e 0xff43f6884b0736 0x1f443394851802e))) (q (q (w 0x22c4404839f0156 0x211414a8851041e 0xa9400e87870fda 0x2116425839b0536) (w 0x120a428c849073d 0xf9c4204483833e 0x15844304841879e 0x2082429c2690ace)) (q (w 0x2164011819f00ce 0x214c38583510bde 0xf1c07b88770c62 0x2114299897109f2) (w 0x5c1fe884b05be 0x216c42887ed0f0e 0xa5c2b5856d11ee 0x743f488450fd6)))) (q (q (q (w 0x158442048538736 0x13ec00b83fd0f0e 0x1aac429870f0fa2 0x1c34425878710a2) (w 0x210600b83fd108a 0xf341cf804f12c9 0x1e1c420884d0922 0x1094425839b054a)) (q (w 0x1dba420c01d108a 0x2162428c2d111fe 0x1094428885b100e 0x18c4074801d108a) (w 0xf341e286ab0bb2 0xa6c420829505a2 0x5c1fe87ed0736 0x19ca00ec7871096))) (q (q (w 0x71423f484180e6 0x15b42b084c90886 0xf2a0e2c5670ad6 0x216a422c787109a) (w 0x12442287390ee2 0xe84194801b0ce6 0x1e1c00e837b0ac2 0xd0c38583450656)) (q (w 0x211600b83fd1096 0x25fc229889f0ea5 0xdbc3f68561092a 0xff43c3801d06f2) (w 0xc7c42d87e9002e 0x1c2c42282a3084a 0xdec425832b0686 0x741b7829506f2)))))) (q (q (q (q (q (w 0x5c1fe87ed0f0e 0x19ce3c28672863f 0x212c18f808b064a 0xc7e3c3801d06f6) (w 0xe84194801b0ce5 0xdec425831f0536 0xe8218fc787003a 0xb4414a829b1092)) (q (w 0x212c16f87ed06de 0xc7e18f8787003a 0xdec42580751081 0x2082339c787003a) (w 0x1aac0118785833e 0x18c33985ef07fa 0x212c3d7844110b6 0x1e1c00e831f077e))) (q (q (w 0xc9442c801707fa 0x7418f83bf1096 0x266446146738f0e 0x133429687529043) (w 0x20843f484410fd6 0x159c2b5856d0ac2 0xcac1bc870d06d2 0xd243858739057a)) (q (w 0xd2c2f7885900ce 0xdbc18f8303052a 0x19cc3f68787003a 0x5e00b83fd1096) (w 0x256200ec0ab02ad 0xc7e1e683cb071a 0x25ea1a4c37909ed 0x4c43ac444183ce)))) (q (q (q (w 0x1c2c1a885ee8a5b 0x1222339c1dd03b6 0x114239cc4911262 0xadc18f47538546) (w 0xa523acc329064a 0x5c42c24787853e 0x114c264417382e6 0x1fd439045858a76)) (q (w 0x1fae2cd857c8fd3 0x1c4a3f6c30306cd 0x1176218843308ba 0x113a3fac2a30741) (w 0x98c33148218546 0x21161a881ec9083 0x152424c2b90741 0x72a425c1b90386))) (q (q (w 0x1e14395484d83ba 0x1a7635a85f70d3a 0x11323c2c32b126d 0xfac07e485188ca) (w 0x9ea429c4170832 0x107423f485983b6 0x21864ea853a90b7 0x124244fc46f09a1)) (q (w 0x1e52459c48b05fe 0x1e562588581066a 0x233603580710bc1 0x233432580670bd5) (w 0x23fe3e7803e91ef 0x27ca487c3350999 0x9c441949378afe 0x4ac2f449598ae6))))) (q (q (q (q (w 0x21d24b2c6c10c8e 0x3ac316487585ae 0x18e24c2c6a70c96 0x263635a865901d6) (w 0x9f24c7c4a30915 0x15cc26349958aee 0x106408383f4898f 0x1c432341078826)) (q (w 0x2c2e549998d7a 0x198a4cfc71d001e 0x44357800f0016 0x2c00785ba9343) (w 0x26d632980110ca6 0x2c00780110f4d 0x115443349b98d8a 0x26f6199840c90cf))) (q (q (w 0x11424e1c2c911b9 0x108422649c78842 0xc601880e0939b 0x274e199833f0dd9) (w 0xe7a4ebc89909b1 0xdcc14a49df86fa 0xf541ef862e86e7 0x279627d86ee93c3)) (q (w 0x27ae20b88a507e9 0x266a19fc33f1265 0xa2c1fa499b89f2 0x27843fd49ed8512) (w 0xd541ad82948ff7 0x27ce251848c93c3 0xb8c4fdc0f70795 0x28461ea85569413)))) (q (q (q (w 0xd8a50cc4b30999 0x1d42dd4a1b851e 0x21ec3264a1f80e6 0x21a2510c6530a82) (w 0x26d2511c4bd03ba 0x382512c1e903d6 0x22644cb4a27806a 0x119426949978516)) (q (w 0x28ae02880f89453 0xa524d9c54f1365 0x241554a2d86ba 0x13c2517c3811392) (w 0x1216242893b9276 0x28c6278842110d5 0x69c022877b0615 0x171c246847302c2))) (q (q (w 0x160432181dd0966 0x1dee22986590c8e 0x19342098a110c9d 0x16043bd82d705f6) (w 0x150c32382630cb2 0xf3c2ab477b8c8a 0xa5413185430ef6 0x194c51884f90a0a)) (q (w 0x196432385810c8a 0x28c61ea864c9423 0x13bc28381771369 0x24a44da4a338842) (w 0x26d4236844c946b 0x96c08a446d9466 0x23c44da4a338c42 0x171c248890d0372))))))) (q (q (q (q (q (q (w 0x45431048f18842 0x12ac45781c30382 0x16ea457c5410926 0xaa42dd4a3783ee) (w 0x28ee02981f71473 0x28f6154837d0b75 0x10840298a3b09ee 0x28e4055839e9477)) (q (w 0xa5445882e306ea 0x194c51d88b3053e 0xf645194a398842 0x15c42a085530aaa) (w 0xdc427784f9072a 0x1934172804700a2 0xa7c14a88091472 0x28ec24588b30926))) (q (q (w 0x197415184210ca6 0x13bc28488f085cb 0x1426210828f06e2 0x9a40ee81330f6d) (w 0x2494310864f0c8e 0x13c410c821b022a 0x15e4184864303ea 0x191a3dbc65d0cb2)) (q (w 0x65c04b88cd109a 0x26d40bb844d0322 0x128418286590f6e 0x191425f8509052a) (w 0x211c02780450c86 0x6e4151864b0ca6 0xb94248819b0b8e 0x14244a747b78842)))) (q (q (q (w 0xb942108653147a 0x74404b45098f6e 0x12fc0e781c911ee 0x192c42380450c86) (w 0xadc17284910336 0x27c40b782a30576 0xb9439c84210a12 0x6e423642e58842)) (q (w 0x11b617284210b8e 0x14262268025146d 0xbf417f865f0ef6 0xa54459846d05f6) (w 0x141c28284f90ca6 0x11b621084f705ca 0x11b423584210a11 0xb942108a3d09ee))) (q (q (w 0x11b4210893a88db 0x1214248446d85ca 0xb9423681a50916 0x87c29d44858842) (w 0x141414a846b13e2 0x26d40d288b3090a 0x11b432981f51252 0x1e1a10fc42105ca)) (q (w 0x87c45886531166 0x104c00b44858842 0x12140d28a348a13 0x11b410f84f10a0e) (w 0xa5210fc42105ca 0x2432172c4a108ce 0x141c17284770512 0x26d40fa84f11162))))) (q (q (q (q (w 0x194c02981a50b8e 0x1d8c21084510316 0x1216498846d843e 0x1dee2368167034d) (w 0x143c23584651421 0x1dec242838f09da 0x16ea242c21f0ec6 0x1ede059877b82f6)) (q (w 0x11b43db848509e1 0x121610f842108a2 0x1dee22881f70ef5 0x11b43bd848509ed) (w 0x22a2236c21f0842 0xb8404b85e111ee 0x11440b7877b108e 0x10842368491043e))) (q (q (w 0x143c27886430966 0x11dc14582bd0582 0x87c3b184510316 0x70c0de81670cb2) (w 0x11b424588b30956 0x14445744858842 0xe4432686450ef6 0x202445884ef06ea)) (q (w 0x121423582950a0a 0x1d8c32986590ae6 0x1244459848b043e 0x22c2242c42108da) (w 0x263c17289b503ea 0x11440c58653090a 0x11b4245821f0ec6 0x11ac14a421f8842)))) (q (q (q (w 0x114602880fe85cb 0xc92236c22f0741 0x14ec32e448585ba 0x15d42bb86c08c87) (w 0x1dee15e84768ec7 0x84427680b303f1 0xa2c14783648167 0xe6c15c820a8423)) (q (w 0x22c41b888ea89db 0x22a610f865a8f6f 0x22be28985110caa 0x14ea466c1e70995) (w 0x14ca478c39b0572 0x193a498c4370866 0x1e363c685e10272 0x201a49dc50b0529))) (q (q (w 0x3ac12a4a1181d6 0x1e22519c54304d2 0x1e344b247898972 0x25962bb897a8f1b) (w 0x241a3b8c5730ee1 0x15cc3ff49078ae2 0x176e21885da8fff 0x23a246bc3ff11ad)) (q (w 0x10040f148e9895e 0x24462a0891083c7 0x28524c9c3ff1325 0x15c441a4a15851a) (w 0x24d62bf8934906b 0x259a487c4b1121d 0x15e451149678a9a 0x253e3f7894e9447)))))) (q (q (q (q (w 0x26922dac2830b69 0x10bc28149a58a8a 0x11062c08440885f 0x26fa281c571117d) (w 0x15dc2ab48bf8ae2 0x28d62b984cc937f 0x261a24dc42d0935 0xfe420649878af6)) (q (w 0x21c62bb8870946f 0x5ca347c42d0d1d 0x10ac22d41738296 0x1e4003807a88b7) (w 0x1ee2bf88e880f3 0x24d20f1c54103c5 0x12e44b348e987f6 0x259e2bc89a4926b))) (q (q (w 0x24da44bc4b7112d 0x15dc477493787f6 0x140e29e850291df 0x25ea4a0c3ff1281) (w 0x4dc4c3497b8b06 0x1df62c0877c930f 0x20aa495c5831255 0x1abc4d0482b8b06)) (q (w 0x22c428784f09343 0x1c00480f88a1f 0x28e613889be934b 0x1ae24ecc9d90a75) (w 0x181c08c89d91272 0x4fc0a086a30c4e 0x12bc3a549398572 0x276616e87588e97)))) (q (q (q (w 0xa4451dc435123d 0x10d42694a3d8862 0xaac1d044d38866 0x11344f88476947f) (w 0x29061ec87fe88ef 0x122c2448053034d 0x19603280829487 0x1b8a230c46108c5)) (q (w 0x12aa522c5ef066a 0x1cd2245c48b1166 0x174a523c72708aa 0x1c84005800f0022) (w 0xb06160803a9493 0x562525c3350ee1 0x10c4005800f0022 0x293e0088152949b))) (q (q (w 0xf02528c38f0845 0xde42774a538726 0x29561bc891489df 0x14da52bc2710ffd) (w 0xaf429d4a599156 0x297606485fe94b7 0x178252fc1df121d 0x124c4494a6183be)) (w 0xee44cd855694c7 0x299625786549337 0x195a533c5410aad 0x29ae32d8a69843e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1835103),(14,98416425255046),(16,13288923274),(17,778304),(24,7416311777694326096007),(31,770094),(48,14094557385),(50,24181431194046605044023303),(60,13825605775),(61,508966138433773641),(69,13960339591),(80,133605361311945),(82,8117414157133615882380),(83,116560246309013),(89,16443400371),(107,133055538405577),(125,14631010459),(126,1026944424327389391),(128,9135411188751258165245873797788206449078548275226),(130,133056410894537),(131,8302016734450257854619),(164,80273610948643),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,95117554827398),(175,99515601338502),(182,123616834470152191827386402),(185,2089335797133173826439968242941962),(186,1324114368224616454),(188,1026942225236975816),(190,126455112851590),(204,70124486732194071539032209),(208,2150183021712667094620374800023562),(209,10994736881380184383498),(211,11544125578),(215,770176012641493006),(226,279807093823697199881435996207),(241,50033282244637),(249,34458075442046894512341010),(252,133052988022930),(257,2454451369739769748374696365514784),(260,174244845024627648672153992428910467940418),(261,126457931743432),(263,15705358563),(264,1080981022584717456),(271,133606435250206),(288,297135834677144667480610062360),(300,127558852591751),(323,14794739153262386675778),(332,1468229558448218118),(352,1049431082355728518),(355,614091105900292577526392905928),(357,1121528813870399695),(358,1094495670428213395),(359,12175328519691929477130),(365,33249408066022474269712398),(370,9187528014429429596364),(371,8634067138824709456076),(372,8634058125577939419334),(374,1103507267192979656),(378,38689205319406831364472861),(384,62871706699349633019265160),(391,8670987649120252543115),(392,3948026620171965292614),(393,544998784414572632),(399,8412701700842472407194),(415,38689795628729638957875217),(420,133605831172274),(437,136904701657289),(438,74962366992199753001500882),(441,1026936727209050259),(453,544988887332945945),(459,9003002016999626956948),(471,1085496717980852429),(480,75264561576132711257112776),(504,123160135155868),(505,16309248150),(527,16242262243),(529,134706416484532),(530,16242229475),(531,544997684566941737),(535,297140974714950986839901093940),(544,508942495980453905),(552,119860391796882),(557,2454431560583041301546289728946210),(558,15369625702),(559,35738087784496),(560,2434149150677748454006948261855266),(561,13282196222757367775272),(566,1622183),(569,1080992019110232232),(570,1085496168627699915),(571,9150666051479267508390),(574,1040445877025063113),(577,36876296263881447094837295),(578,1058466322915647630),(581,1080993118353195178),(589,279807395206457740615961870370),(591,14610325769466728251436),(596,8892384613399460028624),(597,131957301805228),(608,133055538389193),(611,508967238281003088),(615,1121530463809020113),(617,16175112368),(618,127558852665479),(621,8892393620597372199057),(625,4390843053533370474525),(629,15503843475),(630,128108541395150),(631,134156727894235),(634,9187577560622601748679),(641,66528171901022),(644,14765654111),(646,136355885252793),(647,1117026313418735794),(651,1837534626651717734),(659,2454451369739769748374696365522976),(661,127008291594447),(662,4722659249284238778385),(675,936862535503929483),(702,14315123789751604543522),(706,75262421249352673333706800),(707,14499591230488700059682),(708,15089887040847405711394),(709,3318025),(710,14647165183078376472610),(711,14794739135668052885538),(712,8412701696994047139994),(713,1801505829632753766),(714,1819520228142235750),(715,14698070163),(717,3186987),(718,72846451646456524242059469),(719,123709756711114),(720,74957828291418468139728920),(722,8412728729038447321295),(723,3187015),(724,15503794326),(725,1058470171206344843),(726,14942313105852063088706),(727,15052993570294320398402),(728,80273610948675),(729,3187019),(730,34458075586179676921987090),(731,1085495067505270953),(733,80273610948638),(734,1035908187906162790),(736,1085496717980950733),(737,1085492868750647503),(738,1058460275534053515),(739,1094504467595583690),(740,2271899778577775247328590166507564),(741,1089951383434608754),(742,1080944184179867760),(743,914282407577477202),(744,702641815480746012),(745,1116972981198831736),(746,1053922586415644778),(747,414381198463688735),(748,1026942225773822109),(749,1090000867430719627),(753,15503868039),(754,136905573589143),(769,684627416971264024),(770,75264524655621865488376012),(785,53332421574688),(786,121510733373638),(800,132505044336841),(801,127555697836062),(815,1121528814205984976),(817,80273610948666),(819,16710967353),(820,1103507267864068296),(822,927821796849270862),(824,981864992377716826),(825,67707557569739948162424879),(826,125903880405126),(828,4722915985802368876573),(829,15503868105),(831,16712097973),(833,576496489652813853),(835,1121529914053189863),(836,16309076115),(839,299616854756740847033538379810),(841,133604555956371),(842,1026944424864284879),(843,614091710584585833374241325254),(844,9150688574425945243852),(845,13892763783),(846,72544182901684171920908302),(923,16309248198),(924,129207784521866),(925,7583703057),(926,9664602161),(927,508960089509019718),(928,126457662546031),(929,16108011631),(930,531485236149411907),(931,531485236149411875),(932,113813011112078),(933,544997684231815238),(934,15503999111),(935,4058499894839557218321),(936,4722659247634904252433),(937,127008761307302),(938,9150621011629736509529),(939,69518842983037269615321177),(940,8412701699742960402574),(941,9150666047626010296409),(942,94017909022854),(943,4722875425365424341009),(944,1008859099196284955),(945,1835137),(946,1094503917571096746),(947,4722911454161906434073),(948,436897547735801887),(949,1035947767907999771),(950,4722897968105123438651),(951,1058466873409683663),(952,62129588273200),(953,15503843481),(954,569489294552019764384471973930),(955,1026937277300465809),(956,9039999100585275711690),(957,1117024664621293736),(958,508942495779250208),(959,8855139778499468304443),(960,13288808583),(961,15705260155),(962,113808983597131),(963,1040456872476901575),(964,481917598943272974),(965,495454786104311822),(966,15033565217),(967,14295441555),(968,14027399318),(969,38690090871220856651710520),(970,508963937799643153),(971,576496490391207968),(972,436884901942722591),(973,132506252337312),(974,132506252288160),(975,4722803382616404000799),(976,4722875425365692776465),(977,14630740026),(978,707150362641645626),(979,80273610948672),(980,1008886590141939808),(981,2028448957264014187371642338213922),(982,1026944424797135008),(983,127007553347786),(984,1013426478417297472),(985,7822338331537795268742),(986,806211407535628314),(987,16309305557),(988,576524531696107580),(989,14315123807345938333762),(990,136355683164224),(991,36875705900513246224801823),(992,136905372786914),(993,2031745),(994,127007553347726),(995,1103452285168222268),(996,15503868111),(997,111610095067270),(998,936862535235272838),(999,13825204270),(1000,990912328639307915),(1001,131957099716638),(1002,126457662529566),(1003,128656685785118),(1004,1007646),(1005,1089956879381569597),(1006,932325396946477102),(1007,113257147269167),(1008,13825335360),(1009,136354072559711),(1010,136353267253343),(1011,119860660609139),(1012,15369437304),(1013,11031603344631304355874),(1014,8855446083207178027152),(1015,16309330130),(1016,14295416979),(1017,126454307012635),(1018,15503843478),(1019,16108044399),(1020,127008761307271),(1021,123159933321309),(1022,581892875490488775919251619888),(1023,62129588371516),(1024,1040445877024571527),(1025,35737886261277),(1026,4501487472134567878682),(1027,481917598876016666),(1028,133605831188693),(1029,101716705247376),(1030,134156727763129),(1031,7674750867052342616200),(1032,797197610338566158),(1033,38689795687284131097862161),(1034,1085496168627699916),(1035,4464621031426389434448),(1036,4722915981403986812957),(1037,4058765613814977445902),(1038,136347294523422),(1039,4058576456033222402062),(1040,127558852665510),(1041,4722888963654446178333),(1042,4058639506978097152031),(1043,71335294236771963762073626),(1044,1008927826727501980),(1045,5050916748227246663339448310661152),(1046,797207507151290400),(1047,120410617782426),(1048,136347495784491),(1049,4722875425365692899360),(1050,66524815990816),(1051,4722875450107657584717),(1052,1067423488619020348),(1053,38690127778220901726117917),(1054,1085481323207401670),(1055,129207784136843),(1056,657601420891529277),(1057,130306826453197),(1058,8892272009661457465512),(1059,129207784038539),(1060,15638012054),(1061,8744666513181148037259),(1062,4169459592354651783182),(1063,4722659249284775673885),(1064,1121528813870399654),(1065,1026944423991443613),(1066,4722659247634971303953),(1067,614091105900292577526392914120),(1068,4722659249833927507985),(1069,36876480744838482845556778),(1070,132506252443855),(1071,1058466323049865370),(1072,9187523454194013306912),(1073,36876591452328371157786706),(1074,1080943079768596527),(1075,38690090871221956834549816),(1076,38690090848701209583083568),(1077,9187577558973267345608),(1078,13893181590),(1079,133605361270938),(1080,549489736436588576),(1081,127007486197902),(1082,1058469622188712090),(1083,114363102093451),(1084,1026937277166223559),(1085,1026944424931451080),(1086,1085489020191482032),(1087,1058469622188753101),(1088,1990803),(1089,85766202433595),(1090,4058639506978097152017),(1091,1121529913650503881),(1092,1058470172011749515),(1093,1085491219147604166),(1094,114363102478537),(1095,115462748365003),(1096,123709353623702),(1097,74962293209726508034818248),(1098,115462613680263),(1099,508965588745068623),(1100,1085492869623087313),(1101,58828167438379),(1102,1026944424931295389),(1103,1121528814205796553),(1104,10403102867),(1105,136905439903956),(1106,15101173920),(1107,38689795687284131098124336),(1108,129208119345182),(1109,1103452285637984316),(1110,9187523454197838872636),(1111,129200737411102),(1112,133605831123122),(1113,129207784546474),(1114,1058466322915647686),(1115,34458075464564892649193490),(1116,4501415413990170116127),(1117,8154037394664548139040),(1118,549474892626935834),(1119,544998782937866269),(1120,1080990362325753947),(1121,127007620407462),(1122,4501275802401184669725),(1123,544971292999614496),(1124,1080987619922919581),(1125,4501537040870950027329),(1126,38689795687284129957158929),(1127,136902553567369),(1128,109413823348873),(1129,1121528813870252208),(1130,1026944424058880157),(1131,3948017612972643049501),(1132,133605764063437),(1133,127007687565462),(1134,53332421459994),(1135,4722915986901679333423),(1136,1121498022846627984),(1137,4722915988552020713566),(1138,1080993118353596618),(1139,122105197422654854925770786),(1140,508960090381475872),(1141,1720499),(1142,576525630872207451),(1143,292766414526480401),(1144,136903292166328),(1145,38689205319405182030258208),(1146,4722803383716654284832),(1147,113259361722383),(1148,1094498968963268755),(1149,508965588342366287),(1150,4722803383716452499485),(1151,1687598),(1152,576525630872207419),(1153,136905506857170),(1154,14630510638),(1155,66528171753532),(1156,7711315536895518933024),(1157,120960977551507),(1158,8966198612941531087050),(1159,4722875446807444717585),(1160,50031738896413),(1161,68010194497238205373186152),(1162,1720455),(1163,4501415417289309044767),(1164,114363102478471),(1165,16712106137),(1166,115462614106247),(1167,8707921672962785788108),(1168,1085491219147604103),(1169,16712007849),(1170,15906644173),(1171,8966185098293955682504),(1172,136904701657257),(1173,5050916748227246663339448310652960),(1174,136905574195431),(1175,436900847009071136),(1176,2040037),(1177,4722803383716654219296),(1178,486447590205251631),(1179,508960090113040416),(1180,8301940166106612375610),(1181,9187582055974079889589),(1182,132506990485703),(1183,136905506963637),(1184,576525630670856271),(1185,36876185524866912287866959),(1186,4501415414540529909791),(1187,4722803367771655045151),(1188,436900847076180000),(1189,62870046267194771252543623),(1190,136905506832565),(1191,1117026313418997970),(1192,174244845044907579977580214873232549314594),(1193,544999334170386520),(1194,481935191867514909),(1195,1103511116020621519),(1196,508942495175147549),(1197,1085497266528428203),(1198,16712007833),(1199,4058644027621698166801),(1200,16711999657),(1201,36876185524866912287842330),(1202,35738087718944),(1203,544998784414605404),(1204,136905574211794),(1205,15101173963),(1206,16711917781),(1207,75264634813603872468910150),(1208,1121529363693338845),(1209,3468402267055859392541),(1210,114363102011527),(1211,3579091739248066830368),(1212,35738087735322),(1213,436884901942657056),(1214,1094498968359346327),(1215,4722875449008146145360),(1216,1622169),(1217,133605495578834),(1218,113260167282715),(1219,544988885588344857),(1220,123616354697178089397747746),(1221,133606166667471),(1222,131951865233435),(1223,1085496717980573866),(1224,1121529914053157077),(1225,481935193209561117),(1226,35737886392352),(1227,8892384612849704247497),(1228,113253993013263),(1229,4929066279031469165008113487020058),(1230,75264524655623515829674192),(1231,8929034874177625145458),(1232,98967590600762),(1233,4722911481653858386011),(1234,10470252679),(1235,132506990485680),(1236,8375371313497647243346),(1237,3948026620722459328591),(1238,4722884448509946716189),(1239,1720505),(1240,72845455053843899636744241),(1241,3468402267056396263453),(1242,98967590600734),(1243,4722915986902954524751),(1244,98967590600768),(1245,4722915985802033373213),(1246,38689205319407381053177873),(1247,549502932388159548),(1248,13490110599),(1249,481938492550144026),(1250,14094377127),(1251,1094503917571063974),(1252,133055538430150),(1253,132506655015113),(1254,1094503917638443174),(1255,4722897970854976274491),(1256,2271899778577775247328590166507581),(1257,1080977166776803345),(1258,833236304170188832),(1259,8892375604000980631728),(1260,8670996655768945770638),(1261,75263491534315960876269600),(1262,7785075489943191248970),(1263,16308682899),(1264,1026944424327389329),(1265,1121529363424747721),(1266,1089984367642452046),(1267,132506655146185),(1268,7785075489943191248922),(1269,1013429777154179228),(1270,121510666248348),(1271,1094495119531548811),(1272,127008761258150),(1273,1085496716369961130),(1274,833236304170287136),(1275,136355885252797),(1276,73450951463264434129682638),(1277,990912328102027403),(1278,1026937276964855943),(1279,63475173277808086433841299),(1280,1085492869623152852),(1281,127558852821063),(1282,38690127778208257141080121),(1283,136904768807138),(1284,1058466873409249419),(1285,9187564044325960188108),(1286,1058470171004977307),(1287,1892487),(1288,481917598876033053),(1289,9187568552323835527389),(1290,136905439977673),(1291,8486529216131295183048),(1292,4722875446807511826479),(1293,8265100726655300206736),(1294,129758144053347),(1295,932325396946477086),(1296,1013431425616011294),(1297,4464621031976145002543),(1298,1085466478122246174),(1299,7416311777694326096017),(1300,1121528814205984944),(1301,111610900471954),(1302,8892357580805304320145),(1303,73148498570860252624437448),(1304,119853277749278),(1305,32438948716573),(1306,508967238012370992),(1307,4722803382617142591520),(1308,549502932388159517),(1309,8671001163217602461900),(1310,129207985979598),(1311,1035941177415876742),(1312,508965587872350237),(1313,129758144512172),(1314,8265069165717538734161),(1315,9150675058121249792105),(1316,1116991675178483832),(1317,508965587066945553),(1318,124806650757288),(1319,68915413320611904489603206),(1320,134706416476340),(1321,616568195199875894981846343880),(1322,16309248135),(1323,508965587939500061),(1324,9187307281415725088828),(1325,136903225057464),(1326,10133684248),(1327,4722875446807444709393),(1328,648580472037040158),(1329,74962293182703809416724589),(1330,126451421405214),(1331,576524530152595516),(1332,133606165790750),(1333,127001244287006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12542b984fb0aa9 0x9141248a4c94db 0x13c029886e8493 0x25462b8895094df) (w 0x29c6008800b02a9 0x29ce25e84b90e45 0x73253ac0eb0c5d 0x3ac31b4a7780ce)) (q (w 0x18de1298255033e 0x15340cf84b90901 0x1b8c16486f28903 0x29ee2a6825694f3) (w 0x175a53ac0f314e9 0x15143594a7d8592 0x3cc31045458a92 0x100432540ef81de))) (q (q (w 0x444cf4a7f87fe 0x12e40cf874e933f 0x2a0e1a884d89503 0x1cda542c2b90e6d) (w 0xb7c2764a87856e 0x13cc22280ab02ae 0xe4c4048a550e6e 0xfcc4378a85052a)) (q (w 0x2ae1bc83c9105e 0xe7a18cc4030631 0x1c4371482f803a 0x2a2e25e856e9513) (w 0x2a36432873d0d95 0x2a3e25f84b90dd5 0x16b2548c54f0775 0x101c2ab4a9387b6)))) (q (q (q (w 0x26261358988952b 0x132241bc337106d 0xf6c2d7443b8876 0xea44794a9787ba) (w 0x2a4e1ee8a9291e7 0x200254cc51d0aa9 0xb74485480180ea 0x2a5c502840a9537)) (q (w 0x20d413c88f30b12 0x2a7e16e8918953b 0x155a550c51d04f1 0xc92550caa10ac6) (w 0x2592551c07305be 0x15dc13c4aa583a2 0x127a554c263154f 0xd7c26b449f8b1a))) (q (q (w 0x2aae02780f88b1b 0x2ab625082d30919 0x2abe25082d70919 0x2782558c34f0831) (w 0x2ace20c841707d6 0x26fa55ac1290881 0xacc2da4ab787aa 0x264444c4ab9870a)) (q (w 0xcfe2b9833e9577 0x1062134c2691481 0xf3c4554a4193c2 0x15d41fe8932957b) (w 0x24ce23789d687fb 0x1fb63a487ed0649 0x197a4ebc1dd12c9 0x15dc4fa4abf8656))))) (q (q (q (q (w 0xa52561c2631583 0xea42044ac58612 0x251e2c18946958f 0x1242564c071039d) (w 0x1b400243c38786 0x3cc4cd400580de 0x1d62036c54307aa 0x2b2e2488847009e)) (q (w 0x2a72566c2dd0e72 0x2a4c4734a9d83a6 0x2b461318906959f 0x150c07987b500d9) (w 0x2b4e143859280db 0x2b560db81bd0919 0x2b5e2c182631065 0x25a6282837512d1))) (q (q (w 0x135c26c84a71415 0xd5e1ab8a2c9417 0x27c45b4a2d9416 0x26204fc25704a6) (w 0xd7426c425380ba 0x11ac29d48b788ce 0xf3c4744ad98496 0x2b760a0841895b7)) (q (w 0x23e256fc9f50a75 0x10f40e648f983ee 0x2b8e0a0841695c3 0x2b961f588990831) (w 0x1bfa573c4fb0c75 0x15044cd4ae98a7a 0xce619c85ae9337 0x1f4c32c821f14c9)))) (q (q (q (w 0x29960ed874e8fa7 0x299a575c0450229 0x15045744a6787aa 0x14fc29e872c95d3) (w 0x1f5c10f87d495db 0x2bbe17582948faf 0x2bc60e081bb1451 0x12b625b84ad0dd9)) (q (w 0x274c2f583310bed 0x12fc25e86e893a7 0x2bd60f584d895e7 0x29c257bc35108e2) (w 0x2fc0724a71801e 0x2bee539856e95f3 0x267a57ec1a90395 0x774453499f8e3a))) (q (q (w 0x22160ed8884914f 0x2bfe25f84b30dd9 0x28da580c9410cad 0x9c431c4a3787aa) (w 0x2c16291827c9607 0x9ea583c271120d 0x71e2b28257038e 0x153c2b7826301e6)) (q (w 0x2c26232853a8acb 0x154c2ab82f313a1 0x94e0f4825285e7 0x27463a184210fed) (w 0x1ad2585c35104a5 0x150c35a4b0d92ca 0x24ee49d8536961f 0x1ad2588c05f021d)))))) (q (q (q (q (q (w 0x2942284b139202 0x2f408740a58616 0x3d43364b1587ce 0x20c43974b1781ee) (w 0x2c6e23484d89633 0x159258ec5110ddd 0x8142aa45658aee 0x2c8602b8094963f)) (q (w 0x71a591c5811065 0x29408941c78abe 0x4cc09c85de814b 0x2b1e1978ac6964b) (w 0x2c9e12685070a6d 0x2ca637584950dd9 0x2cae32e85130ca9 0x1eaa4e7c9cf0cb5))) (q (q (w 0x1eae37a866f0da6 0x43a596c3d50df5 0x1b1a0dfc273037e 0x144c5454b2f9516) (w 0x2cce09086289663 0x1a8a45cc19f1171 0x6dc5384b358a92 0x231259cc191166f)) (q (w 0x15343974b3b833e 0x15343224b3d8d72 0x298432c4b3f8cae 0x18f4508865c94c3) (w 0x150c3594a118d72 0x23c044830a9683 0x1ad40cf872a8113 0x17d43b885f6811f)))) (q (q (q (w 0x298e53185589687 0x19125a2c3310ee1 0x19625a3c6a700e2 0x14543914b498ee2) (w 0x2d362a4865a9697 0x15bc3d1c5430f45 0x19142a7864c969f 0x2d4e2a189a096a3)) (q (w 0x2d562a1853d0d6d 0x2d5e32a88e30cb9 0x24ba4a2c19f1289 0x49c304412b8256) (w 0x4dc2ff4127825a 0x2c338492f825a 0x1bc25acc011001e 0x258a5adc60d075a))) (q (q (w 0x1bdc5ac49638a96 0x181c1d686b896b3 0x2d7e1ef862c96bb 0x25a5b0c3df0c71) (w 0xcc43ad41c38386 0x1014205840d16b6 0x2ca6594855896b7 0x1ce25a0c53f1681)) (q (w 0xf544744b6385ba 0x112622483a296cb 0xfba5b3c2ff09ad 0x144c35c4b698606) (w 0x16404b4b6b8d62 0x32c066815880b3 0x1444289872696db 0x2846508872e96df))))) (q (q (q (q (w 0xf1a5b8c5150e69 0x14442fd4b7381ee 0x1cc25bbc5f916eb 0x2dc43944b798a06) (w 0x2de43994b6f96de 0x2de65b7856e96e3 0x1bc25bdc5110e65 0x14543924b1d963a)) (q (w 0x1ba428a86ee96fb 0x1f241c789c896ff 0x2c5274b818546 0x2dbc57d4a4f801e) (w 0x2e1650785d29707 0x15ba5c3c0f50ba5 0x940be4b8996aa 0xa1c24e807a804b))) (q (q (w 0x140411f85a30b1e 0x20dc4a9852f09fe 0x196203dc51308aa 0x273c322423f8ffe) (w 0x5dc0c8844c893b 0x163e0aa84908323 0x1bf22d1c5130e25 0xf7c48349cf8ffe)) (q (w 0x1be428987009717 0x2e3e289872e971b 0xb024d9c3691365 0x10cc05542c1832e) (w 0x265e14689968157 0x1672188c3ff0621 0x15cc41b459d8522 0x23ce1fd88f2906f)))) (q (q (q (w 0xcfa2bcc57910d1 0x15ec563433f87f2 0x20662a1881890d3 0x11824f1c28d13c5) (w 0x10b42e444618856 0x127e216849e8b93 0x24ca095c3f90255 0x4ec55949338516)) (q (w 0x229e25f88a6958f 0x21625c8c4bf1109 0x4a43a84b938252 0x152e2a588b8972b) (w 0x282a45cc4bf0395 0x5a45164a0b82d2 0x299e2ba8a66945b 0xbd246fc40311bd))) (q (q (w 0x157455042f587f2 0x1b61fc806c9543 0x15e21fcc57b11e5 0xfec4344579895e) (w 0xffe1ff896287f7 0x28b2434c581114d 0x48417a48a783d2 0xbd629f8a6c8243)) (q (w 0x286a036c57500d9 0xf5c2ef45758516 0x6e453848f38bda 0x258e0ef87888373) (w 0x181a50dc1df1495 0x28aa516c61d0a92 0x13dc1e483c503ee 0x258e03389629497))))))) (q (q (q (q (q (q (w 0x732536cae114bd 0x12ec3764a718966 0x15bc3a0c7410e4a 0x14bc2818a46972f) (w 0x1c1c25d86e28a5f 0x2e661e78966948f 0x1ac2297c52f16e1 0x179a5b8c6b3096a)) (q (w 0xde41e2433f867e 0x192c19a8b489737 0x196432b8a610bc2 0x224644889e09693) (w 0x1e1a33dc67b0529 0xfa5cec3a1114a 0xda41054afb95f6 0x2e86404894e973f))) (q (q (w 0x5d2525c3791496 0x161c0f985990002 0x10b449a4001829e 0x7fc0bf80010852) (w 0x152c53d81cf035a 0x3cc25c819f0f12 0x5d625b86e88003 0x19120bfc78b0cad)) (q (w 0xf3c3b741ad969a 0x1cd42a486b883ff 0x3bc53a864c885b 0x166603880008b0f) (w 0x18723c5c0a902a9 0xeb43aa875b10ce 0x122a433cb6f0a5e 0x12bc3ad448b82aa)))) (q (q (q (w 0x32c2cb49358eaa 0x180c11e877c8b2f 0x191a5a6c7a70b9a 0x512497c127125e) (w 0x2e8e04d809700ae 0x18225d2c3130d99 0x1b2a5d3c61b13ae 0x18725d2c6c7174a)) (q (w 0x8f430d86170626 0xc4e3a1852f174a 0x14be35181370c0d 0x188c35489d70d7d) (w 0x2c4e3a18b12974b 0x2a525d4c263130d 0x14943048ba704c6 0xfc43383ad16ba))) (q (q (w 0x2dbc20287430626 0x1445a6431396aa 0xde444083c9078a 0x2c4c2058ba5079e) (w 0x185a189c03f0626 0x2dac28986c71752 0xe4c27943138626 0xc4e497831290cf)) (q (w 0x101c4b2883502d9 0x98c41b89510b5e 0x180430586090a86 0x1d6c49a87570c26) (w 0xeb41d283a916ba 0x2de2189c4050626 0x1ada1d2cb550e86 0x180613c840784c6))))) (q (q (q (q (w 0x2872305c52509f6 0x72422186c90336 0x5c40ec8493092a 0x144c22a807b084e) (w 0x1aec36186650d8e 0x232c56b8b6a80f7 0x1a3a213c0cf00f6 0x254c2bc84cd0676)) (q (w 0x8ec22a87450e8e 0x4b432a85130f26 0x33c03d81dd084e 0x15444bb4427807e) (w 0x7742a186b10af2 0x109c01f80cf00f6 0x1f62221c3130e86 0x1ec2138443025a))) (q (q (w 0xc4c0678743007e 0x109e07b859080f7 0x1ec39285131625 0x1e8c47186c680f7) (w 0x98c55b86f88887 0x232c5b585130a36 0xde43a184430f46 0xe9403d80c9073e)) (q (w 0x144c460407b8626 0xde403d86fd0e4a 0xc4c1d280c9073e 0xc4e03985c480f7) (w 0x180a1d2cb330c8d 0x1d42221c0a90192 0x1484266451b847a 0x131413e452184fa)))) (q (q (q (w 0x153c35f44c5881e 0x13142b745518d46 0x4cc0968620898b 0x4b432543a5874a) (w 0x4b432a45c58d7a 0x4b42dd46138d8e 0x4b42a8468f8f4e 0x1d1e58c82568e8b)) (q (w 0x1a8436789d70d71 0x9e23abc07b0e66 0x4b432e4793963e 0x1ec3678757106f) (w 0xe041458a3e80f7 0x1b1c25a86c88eaf 0x151e02985469183 0xfa471c4bd0a05))) (q (q (w 0x1d5c1cf49359706 0x254e1318aa08eaf 0x25de28986c707aa 0x12d430c4a1d96d6) (w 0x2a2c35847558eaa 0x195251fc03f16d6 0x15bc25e86c70aca 0x28fc4bb8a3f007e)) (q (w 0x57c0ab850e92ef 0xbfc449415f82b2 0xba419082890522 0x28fe59886f885d3) (w 0x14a42aa81b108b5 0x13ec1318965106a 0x103c20582f107b6 0x28fc01f445b8a26)))))) (q (q (q (q (q (w 0x155a4bbc9770a53 0x9e447385251526 0xea41318965106a 0x25de3d189768a4b) (w 0x28fe2de88e30b95 0x2b3a54acb2f007d 0x19dc3588965106a 0xdec1718a3e956f)) (q (w 0x24d445d83c90796 0x1aca567c977007e 0x98c35886b710c6 0x1492431c60b0aae) (w 0x1adc38d86dd0d02 0xa142148ab68a4b 0x218c29284e511c6 0x2d72214c3a90c16))) (q (q (w 0xf3c064890704c6 0x10a41b483c9073e 0x180a214cb6f0a4a 0xe7c1e680c905c6) (w 0x1ba2272c597075a 0x10d425e84bf0eb2 0xb8c42384890ade 0x2b3c2cb8429147e)) (q (w 0x2dbc54a803f084a 0xccc2f3442992ee 0x1ac425d86a68a4b 0x10a41bc83c88c17) (w 0x254c363486392ee 0x15bc471cb6b0a26 0x1d524a9c863079e 0xeb4272839f0192)))) (q (q (q (w 0x1d564bb84051176 0x1d520bac1750e45 0x10a4431895306f2 0x1d565aa842992ee) (w 0x5940b481ed09a5 0x10a65a0842890c7 0x10a41e484e51175 0x170c190442992ee)) (q (w 0x25dc1bc842889cb 0x2bb449a44298eaa 0x22ee1ef86288eab 0x16c42de814908b5) (w 0x52633185cb0f4e 0x1d54212883f0851 0x2d5447a852888b7 0xe7c05880fe91eb))) (q (q (w 0x116c47a83ad0886 0x2d540a4445b8852 0x18a445d883a8293 0x20ee5aa86a30d9a) (w 0x155a33cc2710cf1 0x12ec131862d03fe 0x7fe33c86350c4e 0x2d540ff88fd15cd)) (q (w 0x2c407a8b891076 0x526212883f0292 0x165c1cf81550785 0x20fc0a483ad0886) (w 0x1094214875508b6 0x12ec375414996de 0x2bea0bac175096a 0x1e0c2948a1d0f06))))) (q (q (q (q (w 0x238c1ea86f883ff 0x2c427b43c38a26 0x3dc5254443815e 0x7fc221834902ae) (w 0x7fe2148149041e 0xde41e2898307ed 0x13c07b848d0942 0x10a4202815f00a2)) (q (w 0x25dc0a481ff00f6 0x1ec05488a080f7 0x1d145a8407b8852 0xc4a0a4c6131662) (w 0x52403d41ff86a2 0x140c3664149807e 0x1ec01f8613097a 0x10a4096849c8853))) (q (q (w 0xfc30984bd0a26 0x83c4a7442980f6 0x2c541bc83cd05c6 0x1e34497811900ae) (w 0x27fa221c3a5080a 0x1a3c1bf81f70186 0xe9449784290886 0x1a3a061c07b0292)) (q (w 0xe9406180f701ea 0xfba03dc07b0292 0x4b436240c39012 0xd4455141498ca6) (w 0x110e54586a08853 0x10b403d8b6f0e52 0x98c036442d80f6 0x197438086b908b7)))) (q (q (q (w 0x1276216807b0d9e 0x1c40e7843f0631 0xb8c16f8b190de2 0x1a8425e886f058a) (w 0x150c221443f8e52 0x10b424e86b9087e 0x1ec2e9865d0e52 0x10fc440842c887f)) (q (w 0x10fe06583f2885b 0x1a0a221c11912c9 0x5a24ec1dd0ac2 0x275c32c45038f5a) (w 0xb7418f88b48a53 0x193420186e08cf3 0xe8415286a194fe 0x1d162298a34854b))) (q (q (w 0x12545114755889e 0x1a6e066869a8f5b 0x20ee32984030dcd 0x24541d0836f13f9) (w 0x195420186e89143 0x2d0c22086a691c7 0x2a3401184030d3a 0xcac4f08b4911ee)) (q (w 0x5c45284130232 0xf8c3e7828f1076 0x5c34d883b1142 0x100c376469d819a) (w 0x218c45048a58cb2 0x24841a682d112ea 0x2802431c017019a 0x33445083e3051e)))))))) (q (q (q (q (q (q (q (w 0x1a7443180171076 0x21fc3f788a08d3b 0x123a431c01706f2 0x10d441d81a705ba) (w 0xb5c50648f582d2 0x5c47a88a110ea 0x1a744318425000e 0x195234eca0f019a)) (q (w 0xa92431c6f90802 0x1bda152c0cd0d3a 0x189a34ec6530802 0x26fa43ac5671472) (w 0x8ac27b48a184c6 0xde41cf837911eb 0x16ec201866c91fb 0x21d64508874926b))) (q (q (w 0x123427988f10d31 0xf8414a822b044a 0x5641718a6f078a 0x83c43f8881073e) (w 0x5c1bc87ef11fa 0x10043384699854a 0x100432c487f8b76 0x258c2f648a18dfa)) (q (w 0x100437d86910d52 0x23f607e83208d23 0x1a524a9c04d064d 0x17fa4b1c01706e2) (w 0x23d24bbc60f0802 0x1a6434e86a112c6 0xdc41cc88fc92c7 0x1d9c3f148fd802e)))) (q (q (q (w 0x46407e81dd0a0a 0x104c011890509e6 0xb8447e822b082e 0x5c2b08963041e) (w 0xa94065887f0d42 0x3244bb869d1142 0x254c47e47678d32 0x1d9c40480fd0732)) (q (w 0x32c43f80170d42 0x23d434c869d054a 0x106446a814291eb 0x13cc1c980fd0626) (w 0x23f41cd829b0456 0x1d9c47a820f05c2 0x32c43f86a1002e 0x1a64064869d054a))) (q (q (w 0x23d6282886a8ecf 0x195c3228a610f11 0x1a4648288a10d22 0x1a4247ec4010d51) (w 0xb54192806300e6 0x220443f8371052a 0x1d9c436869d054a 0x21fc2d5839f0d32)) (q (w 0xa9434c87671102 0x258e1b8839e8d23 0x249c00b497781fa 0xb842a3848d073e) (w 0x220443f8691041e 0x1a744bb886d054a 0x1a4600b86990ece 0x1d9e0fb837d09ed))))) (q (q (q (q (w 0x1a4634c86910d41 0xe7a34cc7ad0045 0x8a1b9c86d06e6 0x158427d85551082) (w 0x17542e684950ace 0x223c1e247ad854a 0x5c20980fd06de 0x8c24e87dc9083)) (q (w 0xefc08c81430646 0xd1c1cd85030192 0xf042e882b910da 0x21041f083e512e2) (w 0x19d449a87ad0ba6 0xa9400b85cb0b9a 0x241224ec5970d22 0x195a281c8630d32))) (q (q (w 0x22822e8c6fb0802 0x140e24e85d10a06 0xa3c28183c10fc5 0x21fc065886d06e6) (w 0xa9424e86a10d3a 0xb742c7449d8d22 0x10941528597126a 0x1ce2281c49d0d22)) (q (w 0x21fc065837305a6 0x127428186a10d3a 0x12763488425054a 0x1c643298ab50d5d) (w 0x8c1a780fd0be2 0xf2c1b7801710ee 0x140e24e82df0fa2 0x19d607e888d0529)))) (q (q (q (w 0x259c3904699802e 0x1a6438c871d0e2a 0x19d234cc3cf0d22 0x127416f86991262) (w 0x5c28183e107c6 0x19d616c83c48a07 0x1baa34cc4030ddd 0x196a3d6c6570806)) (q (w 0x205c3d646998d32 0x21061b7820a902f 0x205c3f289e30782 0x20ec00b84130656) (w 0x140c34888a511c6 0x22940e287ce902f 0x1eb43488699083a 0x12544b8845311c6))) (q (q (w 0xf3c4b387e51076 0x1eb43488699102e 0xc3a0e2c503114a 0x71434882e3084a) (w 0x159c43a430f893a 0xb8c472830e8a07 0x12743488425038a 0x15b42b08912838b)) (q (w 0xc3e24a8455002e 0x1f8a22ac39101c1 0x17444508863061e 0x100432d430f838a) (w 0x2e6418744018dfe 0x1a4420088a10fc6 0x14ea187c1c50ba2 0xcac4bf8453044a)))))) (q (q (q (q (q (w 0xe4c1c78413073e 0xc3c43583c1092a 0x228443185610ba2 0x5c35084c10d3a) (w 0x12aa187c691038a 0x20fc24483411096 0xc3c17085ab108e 0x5c24e81c50d42)) (q (w 0xd920e2c691084a 0x10cc23a430f93c6 0xa6c31242c7858e 0x205421982950c82) (w 0xd3442e83e307c2 0x10c42d54341802e 0x21741f182950f66 0xb74320859f0b2e))) (q (q (w 0x5c1a682a50682 0x10cc42b4341838a 0x23f43224365902a 0x224c18483648803) (w 0x204224ec2e90536 0x249419284d700c6 0x12744b6860512d6 0xd342b685d1033e)) (q (w 0x100442e89050d3a 0x127600b81c50682 0x130406582e102bd 0x1584531886d0c82) (w 0xf3c34e834d0ace 0xa94200826310ba 0x5c0e280230682 0x4fc3e64401893a)))) (q (q (q (w 0x158600b829b13da 0xc9426b80870eb9 0xa544b58925155a 0x1274200896d0ac2) (w 0xd0434e879b10ba 0x71400b834d054a 0x3c0f480588683 0x10d4268405980e6)) (q (w 0x13e428144018866 0xe7c011822b09e6 0x12761a086a106f2 0x8a053c0a70461) (w 0x28543f284fb0a06 0xa540e2849d0d32 0xf9441d83e107c6 0x1a8400b8509079e))) (q (q (w 0x210444c449d8682 0xd641a0883b0d42 0x71600b81c5093a 0x13ac01081590ea5) (w 0xc9c02680218546 0xa943d782a30683 0x100c322449d838a 0x19d417344038d4e)) (q (w 0x22944b387ac89d7 0x2392281c6990fca 0xefc27d85031352 0x1cdc1cd869906d2) (w 0xf8c1f08295053e 0x20ec3f28509079e 0x71400b85670ad6 0x1cdc4b84503893a))))) (q (q (q (q (w 0xf8414a829f08d6 0x140c498841307c6 0x127435081c5002e 0x1586236844e8a07) (w 0xa542b3c467053e 0x1a8428483e307c2 0x5c24e85030802 0xb8c1e2449d838a)) (q (w 0xdbc2cb893505ce 0x20ec350829507c2 0x5c1a6835906a6 0x100a152c49d054a) (w 0x1f3c01181dd0886 0x5c20b82a5114a 0x100e15e85608047 0xf8c1f08295053e))) (q (q (w 0x5c41d86a10046 0x3f2011c49d038a 0x117400b849d0a56 0x1d52221c1c50872) (w 0x22841d0822f0e7a 0xcac2b682a30886 0x8c1a781c5054a 0xa5200bc017093a)) (q (w 0x8e1bc87ef0142 0x21aa050c3bf0645 0xdd417341c594a6 0x18c3c442a5851e) (w 0x17dc09a861a8647 0x5760ae848a877f 0x5721cec2a10739 0x63c01b415d82b2)))) (q (q (q (w 0x1cda0c7c4d90586 0x2841cd44438f0e 0x1acc52b86b48143 0xdc4105448b8c4e) (w 0x21aa281c991093b 0x24c41c683930f92 0x14ae15b839a8a13 0x12222b5c87b0549)) (q (w 0x2fa2b6c431086a 0x2fe07080e7042a 0x1caa2cfc0170add 0x1bea2e8c4ad0962) (w 0x67c45c4675939e 0x7c00d83a08d23 0x1afc13486c8803f 0x196234cc6cb0c52))) (q (q (w 0x193432b862104d2 0x1a7607783fe84d3 0x1a862b885730e65 0x177e094811f0bbd) (w 0x1b9c3298a7d0e29 0x191a39ec8990dee 0x2c0432547558882 0x5c3df47878c9a)) (q (w 0x1e1e59587868f5b 0x1ba637885130dd1 0x1e1c2cf87ad1719 0xe6c3e1817506d2) (w 0x227415c846f08ce 0xf3c20884010952 0x1ece1b487ac8f0f 0xf3c39e87870831))))))) (q (q (q (q (q (q (w 0x15d45b4473d87d6 0x29e42eb864e8f0f 0x25ec32347bf8e12 0x1bac54085ea8f9f) (w 0x171437147e38c96 0x1c2409686c88b8b 0x204609686be8fcb 0x205e35e82631651)) (q (w 0x1efc379483b8ec6 0x212e00b840c8f7f 0x8fa42bca7d0cb1 0x191a11fc263025a) (w 0xb2411f88638bae 0x2046408864c847f 0x8fc43ac7e50cad 0x1a64362889c847f))) (q (q (w 0x182408d86468d33 0x4942fe411b8c52 0x223600b897290ff 0x19d2447c0170815) (w 0x223a33ac6bf04c6 0x8fe2028675047e 0x23a242bc8570df9 0x5c47648a1825a)) (q (w 0xc2440483f4914b 0x2e4245cc9f90842 0x1afc2f688e3833e 0xda40f148ed8df6) (w 0x1834064839f11fb 0x78a482c6f1047a 0x241429d8465173e 0x1af408f8aa90466)))) (q (q (q (w 0x2416370864b0c5a 0x195c31b81ef1335 0x15dc13180ef0d3a 0x1e8c31bc03f002e) (w 0x5c1e789ed120a 0x244e1ff86c88d3b 0x27b448280ef0d3a 0x29d4403469d879e)) (q (w 0x193437d862f007e 0x2932317c0170d3a 0x13a40db8537048a 0x122424684d708e2) (w 0x249417e859d1126 0x27ac1fa84110522 0x18bc45c820b071a 0x3cc2f041b793da))) (q (q (w 0x67c1648a911722 0x18be1648863002e 0x18bc36488ef0be9 0x1e8c39e462f91da) (w 0x1cf62188a3a8d3b 0x266a431c8ef0bc1 0x15dc43180f30f6a 0x152431c01704c6)) (q (w 0x24f43d384f7090e 0xe7c1cd89150456 0x175c3d682c506d2 0x121e44088630c8e) (w 0x98c431c5771725 0x121c32686bf0bda 0x4641e788ff00f2 0x22743ce8109027e))))) (q (q (q (q (w 0x41c3d183ed0e7a 0x1a7439e83eb1132 0xfba03cc1b707da 0x26f2083c2890516) (w 0x141c4964109802e 0x121e55284d6836f 0x1a761f783030612 0x1af42f581db0fc5)) (q (w 0x1b22317c78d0c5e 0xfa39ec6bd096e 0x5c1e780790c5e 0x1f8e55086f08c5f) (w 0x23b63238a7d0d91 0x116c38449058d7a 0xf3c4d88964924f 0x202434e49358f46))) (q (q (w 0x75c54e469d841e 0x18fc325865d12ca 0x98c32786510c92 0x1664493493d802e) (w 0x137449e85650fc6 0x1f8e01f801704c6 0x10e41e78401133a 0x26443f14927802e)) (q (w 0x10e4493830307de 0x5c03c87a3079e 0x1a7603c87630d3a 0x5c2058a05128d) (w 0x249e0cf88248fc7 0xe2421782050f31 0x10342058557065e 0xfbc175801704c6)))) (q (q (q (w 0x1c04495820f1012 0x1b4c32686e10fc6 0xf3c131869d0de6 0x1e43b187a309ba) (w 0x241435f4205802e 0x9da102c3cf040a 0x13fc28085ad11ce 0x19744a083fb0a3a)) (q (w 0x156427c8499125a 0x18fc32b88ff0aae 0xf3c32786510c92 0x8142e287630f46) (w 0x1f921fdc26300f2 0x2892217c3cf14fa 0xc2426b8893127e 0x83c40483ef0606))) (q (q (w 0x41c217865307f6 0x1e410285c50c5e 0x39c00c82aa87f7 0xfec47640198742) (w 0x1e410285c5079e 0x10be40886f287f7 0x81603c820507f6 0x27e421083090185)) (q (w 0xfee3da84f28187 0x12663d183cf1071 0x13fe13187871269 0x5c3b1893d007d) (w 0x11c425189b48a03 0x242428ec4d909ae 0x193c280867f144a 0x1d8c27f87a3079e)))))) (q (q (q (q (q (w 0xe4c1fd44ff802e 0x135c18183ef071a 0x98c03c87a3154a 0x1d8c27f849901e6) (w 0x12661318079040a 0x289227fc01716ad 0xc0c28e45018cfe 0x82c1c6867f07de)) (q (w 0x41c3d184ff0a02 0x1e3410280c30ec6 0x6227fc0790932 0x144c387824b0192) (w 0x49445287070c22 0x126408c84ff025a 0x8140618763020e 0x1ecc105401980f2))) (q (q (w 0x126608387a3079e 0x191c03c82050186 0x8cc52c40198032 0x21f2280c94709ff) (w 0x1404380451d8606 0x1afc40882630fc6 0xf3c00c86f30c9a 0x6603c87630f46)) (q (w 0x140635e84bb0d8d 0x116c37084bb0df1 0x643ea8a470a02 0x6603c82050186) (w 0x2e8203cc9dd073d 0x26445b442058836 0xc24449441b933a 0x2b5428e462f8606)))) (q (q (q (w 0x11c4491469d85fa 0x5c350856e8f0f 0x19ee3f7867a8f33 0x19ea3dac0171355) (w 0xfac1f687b506d2 0xf3c32582690cae 0xf3c40b42698032 0x1ecc33d47e58d42)) (q (w 0x18da3f7c3eb07da 0x1fbc00b87a3079e 0x1f9448987a3079e 0x1e8c1e7826901e6) (w 0x144c36342698032 0x1eb459547e58d9e 0x20244a783690f32 0x1e8c1e78269041e))) (q (q (w 0x641e786750032 0x12b42e886ea84d3 0x17463508b4e895b 0x20ea3ccc017095a) (w 0x147c26347ef8f46 0x197424a83310a3f 0x8fc22d86570cb2 0x12b435087ef0f7e)) (q (w 0x8fa3f7c3cf0f32 0x1b2419884950a3e 0x1af436086cb0d9e 0x1a841e787990fde) (w 0xf3c1348675095a 0x173a11fc019095a 0x253c472826986d2 0xf3c3a084211012))))) (q (q (q (q (w 0x642e8451f802e 0x26cc31a45cf802e 0xf3c4f688b90416 0x8fc28f85cf0a26) (w 0x24322e8c0170032 0x1c941b6826984d2 0x1e6600b83cf0e32 0x5c1e782690cf5)) (q (w 0x1b5c388895084d3 0x227415686c70cee 0x1e8c1e782690e26 0x17441f583ed0f32) (w 0x8fc28f85cf0a26 0x8b428742698032 0x12ac4f883a102ce 0x1e664fc8421053e))) (q (q (w 0x98c36286c7113a 0x144c2e883ed04d2 0x6411f851f0b9e 0x1ecc07983fa84d3) (w 0x155c1e7826309f2 0x1b3c32e8263079e 0x6435087a304d2 0xfee00b8b9684d3)) (q (w 0x144c38386130785 0xf0e35087a307f6 0x1c3c367845b0cb9 0x6413480c30786) (w 0x26dc3704269847e 0x20e44fc43c3802e 0x98c1e185130df2 0x1bf435087a3079e)))) (q (q (q (w 0x8fc13486bf0e02 0xb94299423f8032 0x9a61f583ed1262 0x1e5c172c1190831) (w 0x205a15ec233057a 0x22e434c86370f46 0x643d183cf13da 0x13a422543c3802e)) (q (w 0x227433d846b053e 0xfac1fdc3ed04d2 0xf0e11f89310786 0x16d2225c2b508c1) (w 0xe161c2832d065e 0x102444b81850895 0x1b2436083310ee2 0x99c33286bd0d96))) (q (q (w 0x61600b826304ca 0x195a204c7ff10ad 0x102439586c91142 0x30c0c287bf1076) (w 0x1e8c1e784390786 0x61611f85190032 0xf0e1cf897d11e1 0x22ac29b82bd0a65)) (q (w 0x3bc4f4820a857b 0x5c3d183cf13da 0x22741e782bc81df 0x1ecc27642bd9262) (w 0xaf432388ad0813 0x6143d183cf01de 0x27a44d740ef847e 0x191c07984090a76))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c1e780ef04c6 0x3be00b8185047e 0x643d18abd10d5 0xe341f78291047e) (w 0x61407781070416 0xaf6498886a8523 0xa4413184990c8d 0x1b2a077c18501de)) (q (w 0x3bc0c2c5730aee 0x13d41cd40ef8032 0x19d2148c38d0726 0xa441fd83cf1172) (w 0x3bc37b823f0032 0xa4406186748523 0xa460778019079e 0xf3c4f688ab0579))) (q (q (w 0x6437e85730f46 0x3bc14886bf04c6 0x11042f64291847e 0x117a1fdc119027e) (w 0x296c2f6823303ce 0x22741fd841913c2 0x1bdc11f829107d6 0x3bc35f80190dfa)) (q (w 0x1bf42b9840c847f 0x7c4a54291802e 0xf3c408829087f7 0x1b8411f86f30662) (w 0x6600c80ef0dfa 0x1c92077c11f10fd 0xcc437e423f8a26 0x67c53d42918dc2)))) (q (q (q (w 0xee600b83b88813 0x2b72206cb8f0e45 0xa843c0444186b6 0x117e18184d08897) (w 0x193a24cc01716b5 0xe943608631023e 0x1b8c25b8708874b 0x8fe11f87328a3f)) (q (w 0x16d605c80c501c1 0x257a2e7c0170ed9 0x168c39045d1852e 0x18de06689c08b47) (w 0x1b2a33ac54f0f59 0x235c32246998efe 0xf3c35386b30c4e 0x122c35146a18032))) (q (q (w 0x17fc09786208917 0x1962077c11b01de 0x18bc50b411b94ae 0x1e8c2cf462f947a) (w 0x1c861c6820a8def 0x1f0c00c8b6b0ded 0x1a8445c862f0e82 0x2a340e5462f93da)) (q (w 0x18bc35446a191ee 0x250c359462f8032 0x5c3c186a90d4e 0x1c8e2bb86be8def) (w 0xda400c83cf0ded 0x140c44c899d0416 0x18bc1f889ed1262 0x641e7848a87e3))))) (q (q (q (q (w 0x15cc2a943f187e2 0x92429b448b892a 0x122428e84e915aa 0xc24498820b02f2) (w 0xfc445c872107ea 0xaf237bc62f13da 0xfd418486f70ef2 0x22e4105872102f2)) (q (w 0x27b4317893107e2 0x1044200829487e3 0x18be1f583ed132e 0x1a9c2f381090d55) (w 0x106e498841a8def 0x46400c83cf0ded 0x1db61f8862f0ec6 0x5c3558b5d0815))) (q (q (w 0x1dfe1c688668ef3 0xf3c3b6813b0ef1 0x106c3b181190032 0x2272317c3f10c5e) (w 0x15dc37b876d932e 0x641e786af0d46 0x7ac4d046f787e2 0x2ec071478183d2)) (q (w 0xe341cf42438486 0x1e0428e82950f67 0xf3c3bc80c90486 0x1a8c2bb86f70c5e) (w 0xfc4357876d020e 0x1abc3b6841b0032 0x102a121c3f10032 0x5c1db8315070a)))) (q (q (q (w 0x1e600b8078870b 0x19121dbc6af0ed9 0x102e35186ab025a 0x641f883b70486) (w 0x1acc5b589408487 0x90c00c87c30d4e 0x179c1198b94876f 0x11bc09f86450a76)) (q (w 0x1abc44e88990832 0xffc07883848837 0x1aac3228b47025a 0xfc16485770836) (w 0x1a9c35986ad0d46 0xfc400c84dd079e 0x83c40481750f06 0x1aa400b83b70486))) (q (q (w 0x81447d40f18032 0x1acc35a87b506d2 0x6407883cf0d4e 0x13a41b5889c840b) (w 0xfb4134867b1262 0x7745a2424387d6 0x1a8c35a86ab007e 0x9a600b86a70d66)) (q (w 0xfc400c82050486 0xdae00c86a901e2 0x81600c82050d51 0xf3c44e89dd0785) (w 0x1acc1648269002e 0x6410786af0d4e 0xdac078878307e2 0x3c600c86a9040a)))))) (q (q (q (q (q (w 0x4fc303851b0bcd 0x1ae43ce8119027a 0x9a63cc80f0840b 0x9ac0d181710fd5) (w 0x25440e581cd04de 0x77413486b1168e 0x198c01e82050d6a 0x227415686371102)) (q (w 0x11e41f883cf07da 0x1ab433086af01e2 0x1ae42b887a30d4a 0x1a8c353803f097e) (w 0x15ba0b8c0170032 0xfc25f857116d6 0x30c00b86b90d4e 0x5c400c87a301e2))) (q (q (w 0x816094827c82e3 0x14ec09f84a31015 0x11bc3ce889f1266 0x15ba134c9311132) (w 0x77409f85e714da 0x8cc102426b802e 0x24c44f08a5b0bce 0x8141358418840b)) (q (w 0x15dc13486b503ba 0x1e8c35383eb0d46 0x191444e86b10c16 0x24c4078803f168e) (w 0x640b883f10486 0x13a415e4205802e 0xe4c15e42438416 0x9ae08383ef04d3)))) (q (q (q (w 0x2b54238867f1341 0xc2417e851d09a2 0x6439083ef0606 0x814061810702e2) (w 0x2d1c0d7426f81e2 0x7743058243091e 0x1a8c00b86b5007e 0x9bc135830905fa)) (q (w 0x30c08381710032 0x178200cc20501e2 0x1c3a061c6210262 0xb2403c40f1906e) (w 0x30e2ef80c280f3 0x641058721145d 0x5c64f286f0820f 0x6be37884b70e5d))) (q (q (w 0x103a102c1051139 0x5c1dd4243802e 0x9be00b83bc84d7 0xc521b5c0170a4d) (w 0x5c18b4315802e 0xe1600b89ac862f 0x24aa1dbc0171345 0x5c41543bb802e)) (q (w 0xfe00b803e877b 0x24021e1c0171335 0x5c4a443eb802e 0xfc600b856487db) (w 0xb6a207c0171195 0x5c03d42db802e 0x106e00b84c480f7 0x10b2101c0170405))))) (q (q (q (q (w 0xb141354017802e 0x15dc366442d8ab6 0x131643d8106891f 0x1c742098a151426) (w 0x15962bb86c48a4f 0x15be16483d91119 0x1af22efc9311401 0x2b5426b460b8aee)) (q (w 0x15dc323462f8946 0xa2c42e85028cc3 0x20322efc48f0bbe 0x48c2f4467b86ea) (w 0x11bc14d818e8def 0x63e44e813f027a 0x1db644581790735 0x10b633080ed0859))) (q (q (w 0x1e9c3bcc0730285 0xda41cf88810192 0x156c33080ed0772 0x22c20c83250c52) (w 0x63c2bb8629085a 0x123c00c84190116 0x1c8c2b285df079e 0xd342818898831f)) (q (w 0x1594247818f06b2 0x6f42bb89b8831f 0x1594499889f031a 0x14cc29d850706b2) (w 0x15940c7887b08de 0x104a0c7c5df091e 0x29d412b442d90f6 0x280428e83f4891f)))) (q (q (q (w 0x140e3af85f887eb 0x2e722efc01f0041 0x85c528475f871a 0x212a3ccc92d1612) (w 0x15c08747b5879e 0x8161f282048f7f 0xeac2d747eb8e3a 0x271422647ef874e)) (q (w 0x7a442a85f88fff 0x107c2518a2903a2 0x92c4cf861d0ffe 0x1e643668233042e) (w 0x157429d892d0f0e 0x157430047ff88ca 0x14dc08c86cd0466 0x82c390838f082e))) (q (q (w 0x285438e834d1132 0x1de419246018ffe 0x3242e5826b058a 0x3b447e839f0196) (w 0x21ec31d86ff0cb6 0x106446a808b079e 0x285430085270826 0x2be2076c5630e3a)) (q (w 0x11cc1c78163032e 0x21b41cf85370a76 0x1dc064824b001a 0xf02135c01f0286) (w 0x165c06587f10982 0x3b438e80730b96 0x9ae076826b003e 0x1cc293c0c90285))))))) (q (q (q (q (q (q (w 0x9ac15185df0742 0x3241a7814284d7 0x9ac15187f5064e 0xe3c293839e8bbf) (w 0x1c741a380fd10d6 0x712293c5df01da 0x28426046018e3a 0x28620986010536)) (q (w 0x177c050834f0a4d 0x126a050c0ed04d6 0x9f422c8457046a 0x15a42ae84cd0996) (w 0x1c7419580fd0706 0x187408c86810dba 0x17e436681e7027a 0x1c9c0768731027e))) (q (q (w 0x23541f284c084d7 0x1f2222cc71d0826 0x116407e826b13b6 0x4fc36685f903ce) (w 0x157438e81190142 0x3f2050c0ed0e62 0x105c20c83470a12 0x286076871d0142)) (q (w 0x902135c833007d 0x9f40da81810402 0x77426481cd04f6 0x1874125853b08a6) (w 0x105c3f5863a8483 0x18ea22cc119023e 0x157420b87eb0d06 0x1164076873103ba)))) (q (q (q (w 0x8e42c4449b8cb6 0x9ec13e820104da 0x18ec120826d8aba 0x1574340871b0fd6) (w 0x28437780710ad2 0x145c076873103ba 0x196c22c84390a32 0x111c05380e48483)) (q (w 0x14ec1d080390422 0x2b64064824b0282 0x1c6c31d826d0c3a 0x1cc40ee80a10d02) (w 0x10e428c851701da 0x196c22c8961141e 0x29e12084130936 0x17e43ca845310c1))) (q (q (w 0x116424d80a7027e 0x3b4398855d03ba 0xfc05086ef0cb6 0x296c1e040a78d9a) (w 0x26ec31d40e58e3a 0x180415c89c907ca 0xe3c0728413079e 0x14dc29d84f909da)) (q (w 0x28407685630aba 0x18ea072c6cd014e 0xae44e483e51006 0x92c30e81250466) (w 0xa2c366865b01ca 0x25c407680a70c02 0xd6c28142118e3a 0x278428142418aba))))) (q (q (q (q (w 0x904105886b071e 0x187409282110826 0x1b3407282330496 0x1c7432d80a1014e) (w 0x28607687310aba 0x1872053c1350ea1 0x4a439a80e58a36 0x1b345bb869f0cb6)) (q (w 0x18ea076c55d0142 0x76c076813d0a5a 0x1b345bb86b70d3e 0xe7a076c55d0142) (w 0x84606484170ebe 0x2dbc38e869f01ca 0x1b345bb81290e6a 0x3b432d855d0142))) (q (q (w 0x3b6039832681cb 0x9f20a0c1410421 0x187411e865b024a 0x1c745b780e50282) (w 0x28439a855d0d9a 0x4fc3ed82788423 0x774398835f0832 0x1874092823d0422)) (q (w 0x196c072869f0282 0x2845b787350d9a 0x1bba050c55d0e3a 0x39603180710f8a) (w 0x263c250893b133d 0x1c740cd819f0e5a 0x1c6c1198275013e 0x74c0eb86b70ac6)))) (q (q (q (w 0x1b3434f81dd0e62 0x1b3435b855d0f2e 0x23440e1899e813f 0xe3c29b82450496) (w 0x1fc20e1c39f0742 0x77436642118196 0x25c02e81448483 0x9b6038803e828b)) (q (w 0xcdc42582f70995 0xec42dc82870573 0x15a436e871b019e 0x196c2ae86cd025a) (w 0xd6e28c80a10e1a 0x8e40ad81b50b09 0x20cc2d68233046a 0x1b7438d82b90efa))) (q (q (w 0x157436685690d02 0xd6c30e80a10e1a 0x1c3432d86cd025a 0x1dcc377435b8142) (w 0x80c1d683310c3a 0x15a41ad8b6f0e6a 0x1c3432d86cd025a 0x2c1439a435b8142)) (q (w 0x196c2ae86cd025a 0x1166050870d0783 0x16e41c78aef050d 0xec429b839f08de) (w 0x33c12580c90a76 0x11bc17640cf8a32 0x2754176c53b0a6e 0x1b34096871d05d6)))))) (q (q (q (q (q (w 0xe7c050870d0aba 0xc5e03883168763 0x9f413d82391311 0x126e2ae86810e36) (w 0x2ce29b80b30461 0x4b41d8849b0b5d 0x1874386865b0d9a 0xd6c3988459019e)) (q (w 0x1c7438d86dd0142 0x1b3409689d48763 0x132e050870d0aba 0x7a414a850b133d) (w 0xd441928ba305aa 0x1c7403180710dde 0x7a45d145038cb6 0x142c1a88073133e))) (q (q (w 0xbac176829509da 0x1c6c38e849b0b5e 0x196c366812d0dba 0x18743c380a10e1a) (w 0x14ec23785371612 0x20c24d833883d3 0x17e40338b9501a2 0x132c29d82c103d2)) (q (w 0xec406680cb0b96 0x196c2ae86cd025a 0x1164067861d0e1a 0x1b74050835b0e62) (w 0x172a067c71d0e36 0x11ca068c0cd0196 0x24bc13e41e99092 0x284386855d0192)))) (q (q (q (w 0xeac06742ed8d9a 0xa5412083830486 0x196a19cc3450e62 0x2843868345825a) (w 0x914584435b8d9a 0xd441a583388707 0x157419cc71d0656 0x18741ad80a10e1a)) (q (w 0x1a7c03886ef0192 0xe9c067434b8cb6 0x1a7c050870d0756 0xec62ae8242819f) (w 0x67424b843b08fd 0x6762b185690aba 0x16b401680b701a5 0x8e40ad858b000a))) (q (q (w 0xcdc0ce827d046a 0x90406783b10676 0x157434086dd0e36 0x30436680a10e1a) (w 0x32430e807f06b6 0xd2c189872d00de 0x1a7c03886ef01a2 0x132c29b402d8cb6)) (q (w 0xec5d1850303a2 0x1cc42148af70982 0x2843938b6f005a 0x18c06480cd01a2) (w 0x196c34f80710dde 0x1a7c1a580e50696 0xce4193402d8cb6 0x1c342ae80730546))))) (q (q (q (q (w 0x1874068869f0142 0x2b4a01dc35b0192 0xeb41d5806f874e 0xc54121884b05de) (w 0x1ba03fc5690aba 0x81c473406f875a 0x261c17680b781aa 0x1b343408595047a)) (q (w 0xcbc196806f0d3e 0xd6c01680c100fe 0x187421c803b0dde 0x1b74050870d0192) (w 0x1bc4478a930e36 0x1bbc03f832f065a 0x1b7438d84390076 0x1874050870d0aba))) (q (q (w 0xee1ad802d0192 0x1c342ae83db111d 0x9ea037c35b0142 0x8e4473815b15fa) (w 0x2dc13c407f846a 0x1a0438d807f05da 0x1a7c36685690aba 0x30401680c90c3a)) (q (w 0xf5437f407f86b6 0x1bbc3988429016f 0x1fc2d6832f0676 0x90c44782f100de) (w 0x1c342ae86dd0e36 0x1be1ad80d10142 0x162427c8a970aad 0x8cc11a82750a6e)))) (q (q (q (w 0x157434086dd0e36 0x28438683ab0ac6 0x33c36681d303ae 0x1a7c064861d00de) (w 0x2e8a01dc03b16de 0x1bbc03984d90582 0x284386832b065a 0xc5421486ee80ff)) (q (w 0x212c1e982ef0dfe 0x1c342b4855d00fe 0xb406680d10142 0x90439881d106b6) (w 0x32430e806f019e 0x26243f7402d8d3e 0x75c01d8279005a 0x32430e806f019e))) (q (q (w 0x157434086dd0e36 0x1a7c36680a10e1a 0xcf4549402d86b6 0x18740678243111e) (w 0x28438686dd0192 0x7340c0820102b6 0x1d3c0d48681172a 0x1b345c9856903b6)) (q (w 0x17e4033871b0aba 0x196c1ad869f005a 0xbfc0e18294805b 0xc9419384d70536) (w 0x1c743fa8b6f15ee 0x17e41a881d1005a 0xee366869f03b6 0x1c32037c37b11b5)))))))) (q (q (q (q (q (q (q (w 0x2a8203fc0a10762 0x9405940c1952e 0x27e04f84d681a3 0x11bc0e888d3084a) (w 0x26243c940d388e2 0x1c6c2498a970b12 0x158c2ae86810dba 0x135c36680a10e1a)) (q (w 0x1b3434f81d303ae 0x284386855d111e 0x1bbc197832b03a2 0x356050870d00fe) (w 0x39636689650d6d 0x157444740d581aa 0x2da0cec0a10e1a 0xb4050870d00de))) (q (q (w 0x34c26c40b78b96 0x1cc03a80b716de 0x7440ed803b0bf2 0xcac06a819d01ca) (w 0x1d634f86cd00fe 0x74401d831d013d 0x2cc125861d019e 0x10945b7878702fa)) (q (w 0xe841cf829b0546 0xee03a802d0d36 0x136203fc1450135 0x1fc00f82ab08de) (w 0x914125899f119e 0xe841cf80250166 0x2dbc3c3802d0142 0x1a7c0ed85f903a2)))) (q (q (q (w 0xe7a012c03b0d9a 0x92c03fc3a101a2 0x1e1c01280cf0c3a 0x9603a802d16de) (w 0x1c341cf87990781 0x1e204fc02d0142 0x1cb41b786ff07aa 0x1c7425384a3052a)) (q (w 0xe7c050870d0ac6 0x101c06040b7805a 0x1c6c4cf81fb0b12 0x28438686810dba) (w 0x2dc26b40c18d9a 0xe8414f803b0dde 0x94016809f03a2 0x91c0cc40b780ea))) (q (q (w 0x302067c17708d2 0x33c1d481d303ae 0x234c39a83ad0c3a 0x76c2fc80a10e1a) (w 0x27c0e886cd0d3e 0x9605b802500ea 0x15a41d08297062d 0xcac32d869f005a)) (q (w 0x96012803b0dde 0xb632f81bd11a5 0x118201dc4a31451 0x101c3664075830e) (w 0x1cc4366855d1066 0x7a2012c69f004a 0xe7c29d80b30316 0xd14012409f8496))))) (q (q (q (q (w 0x96050870d0d9a 0x1b32050c4b30b3d 0x23408b40b7868a 0x30625f859e811b) (w 0x196a068c4b10b3d 0x34e2fc86cd0252 0x196a06ac0731641 0x1c74563863b023e)) (q (w 0x34c36680b70e1a 0x1874092865a816f 0xc6205bc6cd016e 0x12cc20740d380e2) (w 0x516091860881cb 0x1b220c3c34d0059 0x15dc2f4418b8aee 0xc5403486608333))) (q (q (w 0x664195855f0592 0xdbc391860b06be 0x63c26e8a150416 0x15940c28899069a) (w 0x62a0cec7c30ec6 0xe3c267819d123e 0x2854212820b06de 0xd4c3e1818f09ba)) (q (w 0x15940c28899069a 0x157c4af418b8ec6 0x1e641cd82970cc2 0x1f0c0c784dd0316) (w 0x182c1af81990656 0x62e3b18185069a 0x131404585770f4d 0x137450a84131426)))) (q (q (q (w 0x1d8c0c28565031e 0x91402c818b0f86 0x23444b884710422 0x50c50984c50eda) (w 0x10641c6839f01b6 0x235420983930a6e 0x137450a85650316 0x1d8c0c287c3031e)) (q (w 0x108c0b381ec80b3 0x21c47080870a6e 0xfd414a896b064a 0x106446a887b00b2) (w 0x25c42388a13098a 0x28542b2818b0826 0x1f0c3b1818f09ba 0x11c42db4059830a))) (q (q (w 0x120401f40db8a76 0x6d40d58256830b 0x66627685328317 0x676209832b0629) (w 0x6720dac0f304dd 0x67616483ff079e 0x247a0e1c0590b3d 0x105a0f4c48905f6)) (q (w 0x43a103c79d113a 0x12bc2cf42418172 0x81e09e8206848f 0x1972137c4b90b3d) (w 0x21ec20b42758ae2 0xbb613182568583 0x1562178c4bb0b3d 0x21ea19cc2630a86)))))) (q (q (q (q (q (w 0x28ac1e4434586b2 0x1314209434b878a 0x5406f803686a7 0x113c1938189010a) (w 0xa7420c853b0586 0x47c427401588d6 0x32c06685cc806f 0x16413e8646810b)) (q (w 0x1bf407986b481bf 0x49e09386c08313 0x91a13ec2f7093d 0x145401242478ae6) (w 0x306060803e8587 0x16405b840704f5 0x28602c80a086b7 0xd6e1ad81dd0d3d))) (q (q (w 0xfc2137c05904dd 0x1adc32d80b7004a 0x2a9454143a9807e 0x2d8c45a8425088a) (w 0x10a41a886b7016e 0xeac137872c8757 0x9401f83a90dfe 0xfa1adc35b0e62)) (q (w 0xd6c2fc80b711de 0x9406040b78d6e 0x9605b86ef00b2 0x1b3205bc29d1079) (w 0x150c35b4025804a 0xb745654025804a 0xc0617d830086b7 0xc521d4c13b144d)))) (q (q (q (w 0x24404643ab876a 0xf2c41483cc811b 0x160409487a08123 0x167c16187068763) (w 0x193c0928126876b 0xe02093c92f0c22 0x2c0c13d43c1871e 0xf0429b43d38d96)) (q (w 0x101e518864e87ff 0x103e37688330d79 0x1c2a0a4c1490e09 0x1a82211c9d3148a) (w 0xb8420f443b95fe 0x1aa2222c75310e6 0x290219fc6b5067e 0x2aec01644599262))) (q (q (w 0xbec193446182d2 0x15cc37642fb8652 0x1eb42708a6688d3 0x11fe1ea80f304aa) (w 0x12062e1895309c9 0x125e15187c906e2 0xa5224dc2a30d11 0x10d40dc44a78c6e)) (q (w 0x1a8c2a686c88373 0xde4224820e8983 0x3b43e644498692 0x191c08e85e88997) (w 0x167208ec0c30c52 0xd1c00a44cf851e 0x13861468932802b 0x33a18bc4bf062d))))) (q (q (q (q (w 0x12fc06940cf83d6 0x1ee2bd807a89db 0x1422275c7d109d5 0x15fc15c45038516) (w 0x14262a781b48573 0x224a254c4010951 0x24c44b844018802 0x157e14588f48a4f)) (q (w 0x6822b2c28b0e41 0x1c26541a1829a 0x9ae2c0826a800f 0x11fa1e9c05907a5) (w 0x160c20d447f8a92 0x71649881c48837 0x672265c5830fc5 0x11a4207419d896e))) (q (q (w 0x11a602c827a881f 0x157a03dc51900f5 0x15dc19c42938526 0x27e064809e8673) (w 0x204a290c5690a41 0x744234455f8afe 0x1b642a686a48ae7 0x15de274839a8a9b)) (q (w 0x189a2bdc5430d55 0xf3c1ef83cb0f4a 0x14bc355457f8766 0x13d628284f48a5f) (w 0x7a426b8b3909a1 0x45a2c0c8b30942 0x10e07f80fb0086 0x1ae207dc1bf0221)))) (q (q (q (w 0x19120dfc607047a 0x12407f45838f9e 0x16160ee892681ff 0x162e08c81130749) (w 0x167a078c0f10d9d 0x2d7431145518aa2 0x17822cec5190d52 0x16be323865903ce)) (q (w 0x1642a845838b06 0x2a2432745518fca 0x196403886ec8b6f 0x2d606280b48b73) (w 0x14da2e5c3ad0c11 0x9c431345df93ea 0x98c26545f984c6 0x10e02181108c03))) (q (q (w 0x1ff2305c3d50dc1 0x211c025873b13a2 0xcac3bb87a70bd2 0x1641948321003e) (w 0xdf41b886cb0d8a 0x124230ec6bd0736 0x109a0dcc4890372 0xd342a3442785be)) (q (w 0x5433484128913 0x11941a684cf125a 0x12462518b52802b 0x138429d889f031a) (w 0x1e8c237828d068a 0x2a1c26843459682 0x2d540c68b53037a 0x14ba267c7a308de))))))) (q (q (q (q (q (w 0x133c29d452f8a86 0xa3414585c309b2 0x2bd45a9428d88de 0x11bc14588a706ba) (w 0x179c08486a68c6f 0x269a084c55b0a86 0x14ec267824f0922 0x11bc14681090a5e)) (q (w 0xd1431b857b1682 0x141c2994109879e 0x4265aa846f0212 0x14141fb830908bd) (w 0x24c4299887b0bb2 0x2d4a127c7a316aa 0x141428382950d3a 0x11c42198b4116aa))) (q (q (w 0x9242e0428d849e 0xd163d18b410d3a 0x14dc1a2867b0529 0xa343d1824f0866) (w 0x181a084c10916aa 0x2a143d1424f8a86 0xcc435e428d96aa 0xb8c4f743458d96)) (q (w 0x12462a186a688bf 0x1232146c28d0a75 0x2bc0b084ab1556 0xe4c29c84f308e6) (w 0x108414a809106ea 0xb7447284310bb2 0x21bc3c5839e8123 0x123448c854706f2)))) (q (q (q (w 0xb7404883090606 0x2d043d1810916aa 0x23a45874091851a 0x1a8a0b0c4910af6) (w 0x176431381610266 0x15ec04885430d5e 0xa343d18109079e 0x4ce3be803e8123)) (q (w 0x1a8a0b0c12d0d45 0x8cc0848b0f0266 0x15ec04887d902c2 0x200c35140918a86) (w 0xa3411983e50c4e 0x1abc3d1809110f6 0x4c435141098a86 0x42408c84590bce))) (q (q (w 0x2441f283e10c4e 0x1ad2048c7a30a86 0x5a45a941098662 0x24fa099c16b02ca) (w 0x56427b41618842 0xe7c1e4801d0152 0x2e6c1bc891505c6 0x1e8c5a08091051b)) (q (w 0xcbc54b409196aa 0x682121c88f0486 0x1972001c1f30006 0x4020d0c5ff047a) (w 0x254c32041018566 0x122a0f9c29b0b86 0x14442cf42b389f2 0x12f40e1445995da))))) (q (q (q (q (w 0x17840cf881e88e7 0x191c0318a1f007e 0x126c10784f68917 0x122a248c1f706fa) (w 0x21b2245c03f0972 0x30c09a889d14ba 0x216224dc5e10ca6 0x14be01f84cf80b2)) (q (w 0x22742fc85e10936 0x3f432380070536 0x1a6c2dd8a1f0ca6 0xbf443c40079102) (w 0x194c07e8325064e 0x63e0c7827485fb 0x87c5958503000d 0x12442458644800f))) (q (q (w 0x1e003821f8cae 0x1f2213ac50305f9 0x21cc193834702f2 0x194c13a8b2b0546) (w 0x28e43234007800e 0x2cac29984f902f3 0xf9454284430c42 0x6443d83e307c2)) (q (w 0x158c1e78653000e 0x18841e7811a800f 0x46e3238653113a 0x119423089231369) (w 0x46e534811b036e 0x9ac27c891b01dd 0x191c13880590aae 0x111c05942758c42)))) (q (q (w 0x32412583a1073e 0x284c13a8658888f 0x227451083cf0236 0x2c1c323411b8ca6) (w 0x191213ac65d0c42 0x1884326803f12aa 0x46c13a865b14d2 0xf3c329887b113a)) (w 0x237 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049010348046),(1,2312457168329683110406533138440232),(2,122406174417886809864421391),(3,8966198607443301163038),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,75264524660127115457077455),(11,9150620973145621790817),(12,133605495619790),(14,98416425255046),(15,1171591),(16,127007485673606),(17,1094495120203047116),(18,1982578),(22,1121528813870252205),(24,7416311777694326096007),(27,4722659249284775665693),(29,9187564045425672847533),(31,46),(33,66498963705985443386523794),(44,129),(48,14094557385),(50,24181431194046605044023303),(54,8965554519018503102495),(55,1040451924338589843),(58,297137347494716231541116469282),(60,5534572720097451532367),(61,126452830773345),(63,1121522763401855126),(66,131951529902192),(68,71334740848004539675189385),(69,13960339591),(70,66498631664601462463430801),(71,1080992560945946667),(72,2039931),(79,136905305669785),(80,67078129066031),(82,4787193425973211725245748555784332),(83,4722659247634904195089),(85,133606300934298),(89,1121512318041374870),(90,7748434236364347834515),(91,1085494517682487497),(95,64078972100324597892792456),(96,70376932425807),(97,85771571175457),(103,1085494515131949201),(104,576527830432489551),(105,4058639521273291857951),(106,62871780292669494613074056),(107,133055538405577),(109,1121528813937361065),(111,30789547065374),(114,549504033309073455),(118,936862535235281035),(119,10470228001),(120,136354475212833),(125,8117378128336596975764),(126,1026944424327389391),(127,119857170497679),(128,1115162498626862554142646482961081441754259482),(130,133056410894537),(131,1035949424961503432),(132,1080917242319331386),(141,1040455223813406750),(142,10470162465),(144,4722803382066648178717),(147,15033630753),(149,436899197539835921),(153,1876091),(160,1040456873348898961),(162,684582329947250705),(164,15369764897),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,1080993112984207494),(175,1117026308049682566),(176,1121529913650503861),(182,123616834470152191827386402),(184,1117025762320228430),(185,2089335797133173826439968242941962),(186,128658297176175),(188,549502932387872797),(190,126455112851590),(191,1053902789165694990),(194,59380809154619),(195,9187564043226247192749),(196,1080983764852793371),(197,549499081882705946),(199,1085491213912391710),(200,127008761061545),(204,1121530463070601422),(206,8301516768362507747342),(208,1116976274834137118),(209,10994736881380184383498),(211,11544125578),(214,16241352734),(215,1117021364273741935),(218,4501415426636164587551),(219,1121529914053157045),(220,1058470170803470504),(223,1116976274834145337),(225,8188248174),(226,9187568551774012547272),(227,33550089841283958229434394),(241,50033282244637),(244,8707921672962785812686),(249,8892357580805170077835),(252,133052988022930),(255,1085496716705276043),(257,299615645720186729164557377568),(258,8929264588548772438173),(259,1085492869622636697),(260,174244845024627648672153992428910467940418),(261,126457931743432),(263,15705358563),(264,1745043),(271,1094503366204186654),(287,1117024664419229808),(288,66496823744058005826723980),(289,1010197761372883684740854988832),(291,67078129066087),(292,136904432885932),(295,10201554968),(297,72845455256526777952116878),(300,127558852591751),(308,9187559539076595622088),(309,62126769537056),(310,5301854223),(311,67078129016879),(318,277331515939638287204440408098),(323,14794739153262386675778),(326,133606435160283),(328,8855419053355559501905),(329,1121529913986040021),(332,1468229558448218118),(338,8966171583096624423118),(345,1103448986499244124),(348,4169459609948851142688),(350,1121530463741853896),(352,1026944424797077664),(353,16241320039),(355,74962293200719307437859016),(357,1121528813870399695),(358,1094495670428213395),(359,12175328519691929477130),(365,4058765631409378418702),(370,15101198369),(371,8634067138824709456076),(372,614091105900292572028834799814),(374,549474892626870298),(376,576527830432407631),(377,174244844943493057892927259401958835421250),(378,544998784414605372),(381,113813212414094),(382,8302030245249072349214),(384,7564079388915934544008),(391,75264561576121164908560528),(392,481935193277063238),(393,1058460275534078091),(394,495439944778072078),(395,360331405596942367),(396,4058639521273291726862),(399,8412701700842472407194),(401,644073574545883183),(412,59379802447931),(415,8855419019270698778656),(416,8523332624589384106118),(418,1080977166776803392),(420,133605831172274),(421,990912328638890130),(425,8486529218330452672712),(427,1085492868750647441),(429,8670996659618042208395),(434,74962293200719307437867208),(437,299615645720186729164557385760),(438,74962366992199753001500882),(441,1026934528185385107),(449,136905372786869),(450,576523980329410589),(453,544988887332945945),(459,9003002016999626956948),(462,115462211027079),(466,15033663521),(468,7416298266895443984529),(469,37178527655730861717446670),(471,1085496717980852429),(472,508942496047554577),(474,73148498597835664926818400),(475,576527280475324507),(476,549489738181656602),(477,616566985867583820107105132576),(478,616566985867583820107105140768),(479,8855121781696299016225),(480,1103514964244193426),(481,73448811158990298909474842),(489,1080949679992471584),(501,70376663924795),(502,53332488683552),(504,35666669278819390318706719),(505,16309248150),(506,72846193360508796485894300),(508,544988886527975456),(509,7674566194725924208775),(510,436899197002973215),(511,9187568539678109270162),(512,9150670557827942711496),(513,127007620407494),(515,123159932805150),(516,481918149437284378),(517,15032860705),(518,1117021365884346474),(519,8855364939788803498016),(525,302093037066712476841127903264),(527,16242262243),(529,1080987069696835665),(530,16242229475),(531,8412701699742826209419),(532,1085487920612253835),(534,1026944424797143240),(535,123159932780577),(541,1080977169930641450),(543,16309248147),(544,123708548259985),(545,8966158076695788814540),(546,8929264576999940276363),(547,136904835915929),(548,8966171582544116768918),(549,13490135175),(552,119860391796882),(554,7859263322892843270280),(556,8929278044365092970606),(557,8965554519018838646815),(558,15369625702),(559,1094503916765421707),(561,13282196222757367775272),(564,35738154827808),(566,1622183),(569,67078128984111),(570,1085496168627699915),(571,9150666051479267508390),(574,1040445877025063113),(575,4243188036148857888799),(576,8892357580805170053259),(577,36876296263881447094837295),(578,1058466322915647630),(579,8892393607393635164192),(580,1085491219147350155),(583,65892213102620431249391647),(584,133606367944851),(587,8966203114341933899915),(588,614090802635468669987398058016),(590,1094501167584100552),(591,277331515939561726010775109666),(595,125358554316935),(596,1085496168627806416),(597,131957301805228),(598,131957100494959),(608,15704481856),(610,8486529218331325087944),(611,508967238281003088),(613,302093943170758846811446968351),(615,292766964282294289),(617,16175112368),(618,127558852665479),(621,8892393620597372199057),(624,1121528813467541680),(625,4390843053533370474525),(626,8892357580805170086086),(629,1053963273782313099),(630,355825057190502431),(631,134156727894235),(634,9187573050424696651975),(639,9187055076536043929657),(640,126457662529600),(644,409872651033993247),(646,136355885252793),(647,1117026313418735794),(651,1837534626651717734),(653,38690090632493787752112145),(654,132505983885488),(655,1053965471932342368),(656,316949224453934733192304394272),(658,648571678091763770),(659,136905439903965),(660,8854729921795111256094),(661,14094573769),(662,4722659249284238778385),(663,35738154696721),(674,15704481907),(675,114363102224523),(677,3948013091778883608607),(678,15704481859),(680,1117019166055710784),(687,4169459615997507264529),(688,15571148998),(690,126458669998286),(691,16175128777),(693,601709589665870997346227699912),(694,15772459210),(695,481935193209790493),(697,97311141625888),(698,1008923428546789520),(699,134706483716294),(700,544997684567400496),(701,15033393248),(702,14315123789751604543522),(703,8080583705083301830714),(704,596758131740188882953326665908),(705,1080943081915940894),(706,279807698286494396312000520223),(707,119857236893723),(708,15089887040847405711394),(709,8265132240304329556001),(710,1085497267669303441),(711,8670987639219748421766),(712,8412701696994047139994),(713,1801505829632753766),(714,1819520228142235750),(715,1794195),(716,282282671486287056044932063263),(717,3186987),(718,8043465029807688335392),(719,70376932425838),(720,74957828291418468139728920),(721,136354878759031),(722,8412728729038447321295),(723,3187015),(724,15503794326),(725,1058470171206344843),(726,14942313105852063088706),(727,131951059410974),(728,80273610948675),(729,3187019),(730,720662262310920328),(731,1008919572671488015),(732,1080977167783157775),(733,80273610948638),(734,1035908187906162790),(736,1085496717980950733),(737,1085492868750647503),(738,123159127375905),(739,1094504467595583690),(740,277331515939597768003812868140),(741,684613670324084800),(742,1080944184179867760),(743,576525630872182843),(744,7342299581281179262993),(745,1116972981198831736),(746,1053922586415644778),(747,414381198463688735),(748,1026942225773822109),(749,1090000867430719627),(751,9187577497389541851168),(753,15503868039),(754,136905573589143),(764,10469515325),(768,302093943170758846811379859487),(769,684627416971264024),(770,75264524655621865488376012),(773,981897974974750798),(777,126450683093025),(782,73451099037201079342841920),(785,53332421574688),(786,121510733373638),(791,1085496716772851885),(800,132505044336841),(801,127555697836062),(815,1121528814205984976),(817,80273610948666),(819,16710967353),(822,927821796849270862),(824,981864992377716826),(825,67707557569739948162424879),(826,414381199000559647),(828,71032804604059206840533146),(831,16712097973),(835,1121529914053189863),(839,657601420891791393),(840,3947959048583220944910),(841,133604555956371),(842,1026944424864284879),(843,614091710584585833374241325254),(844,1080949679992578107),(845,1695879),(846,1085496717645291693),(848,8855364976076042657834),(884,1117019165250478158),(891,648553532928286745),(923,16309248198),(924,129207784521866),(926,128656685785152),(927,508960089509019718),(928,131956832059503),(929,16108011631),(930,1049400842966925360),(931,74962034441838634165821466),(932,113813011112078),(933,544997684231815238),(934,15503999111),(935,4058499894839557218321),(936,4722659247634904252433),(937,127008761307302),(938,508939195633614865),(939,73148498570856949995421830),(940,8412701699742960402574),(941,9150666047626010296409),(942,94017909022854),(944,1008859099196284955),(946,1094503917571096746),(947,16309305491),(948,436897547735801887),(949,1035947767907999771),(951,1058466873409683663),(952,62129588273200),(954,569489294552019764384471973930),(955,1026937277300465809),(957,1117024664621293736),(958,508942495779250208),(959,133605495578802),(960,1085466478122246202),(961,15705260155),(962,113808983597131),(963,16712081577),(964,481917598943272974),(966,15033565217),(967,14295441555),(968,14027399318),(970,508963937799643153),(972,1121529364297343187),(973,132506252337312),(974,132506252288160),(975,4722803382616404000799),(977,1785979),(978,707150362641645626),(979,80273610948672),(980,1008886590141939808),(981,539769061058762446553242501160),(983,127007553347786),(984,1013426478417297472),(985,14832803990),(986,995365892903272480),(987,16309305557),(988,576524531696107580),(989,14315123807345938333762),(990,136355683164224),(991,66496823744058005491163275),(992,136905372786914),(995,1103452285168222268),(996,15503868111),(997,111610095067270),(1000,990912328639307915),(1001,133606769811486),(1002,126457662529566),(1003,133604488110110),(1004,1007646),(1006,932325396946477102),(1007,113257147269167),(1008,13825335360),(1010,136354877857856),(1011,119860660609139),(1012,15369437304),(1014,72543814313632103021019278),(1015,123314123386405014953541657),(1017,126454307012635),(1018,15503843478),(1019,16108044399),(1020,127008761307271),(1021,123159933321309),(1024,1040445877024596103),(1025,35737886261277),(1026,4501487472134567878682),(1027,481917598876016666),(1028,133605831188693),(1029,101716705247376),(1031,7674750867052342616200),(1034,1085496168627699916),(1036,576520132105822237),(1037,4058765613814977445902),(1038,136347294523422),(1040,127558852665510),(1041,4722888963654446178333),(1042,4058639506978097152031),(1043,71335294236771963762073626),(1046,797207507151290400),(1047,115460734533766),(1048,136347495784491),(1050,66524815990816),(1055,129207784136843),(1056,1035948325114331336),(1057,130306826453197),(1058,8892272009661457465512),(1059,129207784038539),(1061,576514084792041504),(1062,4169459592354651783182),(1063,4722659249284775673885),(1064,1121528813870399654),(1065,1026944423991443613),(1069,36876480744838482845556778),(1070,132506252443855),(1071,1058466323049865370),(1073,292766964282286097),(1074,1080943079768596527),(1076,4169450602749730758703),(1078,13893181590),(1079,133605361270938),(1080,549489736436588576),(1081,127007486197902),(1082,128657893703713),(1083,114363102093451),(1085,1026944424931451080),(1088,1990803),(1089,85766202433595),(1090,4058639516323945988113),(1091,1121529913650503881),(1092,1058470172011749515),(1093,1085491219147604166),(1095,576514084792107040),(1096,8412728722437417648273),(1098,115462613680263),(1100,1085492869623087313),(1101,58828167438379),(1102,1026944424931295389),(1104,4169401060405050613791),(1105,136905439903956),(1106,70376663924827),(1107,1121528812594897041),(1108,129208119345182),(1111,129200737411102),(1112,133605831123122),(1113,129207784546474),(1115,1085494517279621265),(1117,85768417288256),(1118,549474892626935834),(1119,544998782937866269),(1120,128658296397888),(1121,127007620407462),(1122,4501275802401184669725),(1123,544971292999614496),(1124,1080987619922919581),(1126,38689795687284129957158929),(1129,1121528813870252208),(1130,1026944424058880157),(1132,133605764063437),(1133,127007687565462),(1134,53332421459994),(1135,4722915986900672438303),(1137,3947959051882494025745),(1140,508960090381475872),(1141,1720499),(1143,292766414526480401),(1145,8043483056850581823504),(1147,113259361722383),(1148,133605831172243),(1153,136905506857170),(1155,66528171753532),(1157,120960977551507),(1159,4722875446807444717585),(1160,50031738896413),(1163,4501415417289309044767),(1165,16712106137),(1166,115462614106247),(1167,8707921672962785788108),(1168,1085491219147604103),(1170,15906644173),(1172,136904701657257),(1174,136905574195431),(1176,2040037),(1179,508960090113040416),(1180,8301940166106612375610),(1183,136905506963637),(1186,36876185511338519071940639),(1190,136905506832565),(1191,1117026313418997970),(1195,1103511116020621519),(1196,508942495175147549),(1197,1085497266528428203),(1198,16712007833),(1199,4058644027621698166801),(1200,16711999657),(1201,16309198998),(1202,35738087718944),(1204,136905506906325),(1205,15101173963),(1207,75264634813603872468910150),(1210,114363102011527),(1212,35738087735322),(1216,1622169),(1218,113260167282715),(1219,544988885588344857),(1221,133606166667471),(1222,131951865233435),(1224,1121529914053157077),(1225,481935193209561117),(1226,35737886392352),(1228,113253993013263),(1232,98967590600762),(1234,10470252679),(1242,98967590600734),(1244,98967590600768),(1249,481938492550144026),(1251,1094503917571063974),(1252,133055538430150),(1253,132506655015113),(1254,1094503917638443174),(1259,508942495980576800),(1260,8670996655768945770638),(1263,16308682899),(1264,1026944424327389329),(1267,132506655146185),(1272,127008761258150),(1273,1085496716369961130),(1275,136355885252797),(1276,73450951463264434129682638),(1277,990912328102027403),(1280,1085492869623152852),(1281,127558852821063),(1283,136904768807138),(1284,1058466873409249419),(1285,9187564032779745624237),(1287,1892487),(1288,1117021360918298671),(1289,9187568552323835527389),(1290,136905439977673),(1292,4722875446807511826479),(1293,508965587066937361),(1296,1013431425616011294),(1300,1121528814205984944),(1302,133051108515864),(1303,73148498570860252624437448),(1305,32438948716573),(1306,508967238012370992),(1307,576514084724932640),(1313,129758144512172),(1316,1116991675178483832),(1318,124806650757288),(1319,1026919682631073959),(1322,16309248135),(1326,10133684248),(1327,4722875446807444709393),(1330,4058576456033222516753),(1333,127001244287006),(1335,133605361016971),(1336,508933149326360590),(1337,128658296397871),(1339,4058499894839288782865),(1341,481918149437243418),(1346,133606300934345),(1350,131951059410991),(1351,128656685785135),(1353,14942313113000029519938),(1356,38690127778223101823123513),(1357,1058466873409659027),(1359,1058466322915647623),(1360,4464648044775266025504),(1362,97311141617696),(1363,35738154893344),(1364,35738087784480),(1366,1085496716705767594),(1367,1085496717511073962),(1368,123708950970513),(1369,1026944420837302417),(1372,34458075608697675394416658),(1375,1121528814205984849),(1376,101709188136992),(1377,101709188128800),(1378,1067478470845169864),(1379,1026944420635943057),(1380,4058639506428005761055),(1382,1058471271926030543),(1384,544998783004975163),(1387,4169401045560301314080),(1389,995357646566055968),(1391,9187523454194013405216),(1392,35969601890166022993207310),(1393,123709823328401),(1394,8892357587952934846621),(1396,16242131067),(1397,66497856824778177679360139),(1400,1121528813870096557),(1401,126457662529583),(1403,1121528812259319953),(1407,131955220668463),(1409,1080949679992610877),(1412,136905372786872),(1413,72845418363038630533013646),(1414,1080925487582543904),(1416,66498483964537087903039633),(1418,66196547657538609962229900),(1419,8080601732130087682126),(1420,136355146301483),(1421,1085494517749383337),(1422,1117025762320244814),(1425,508942496047685664),(1426,702640713217089569),(1427,136905506594969),(1429,136354877857822),(1430,1053962166686457949),(1434,8255332416),(1435,1026919682966642856),(1437,36876185371726380062203933),(1438,136355146326136),(1439,15704481822),(1440,1917051),(1443,113253590360079),(1445,1053968764628787306),(1448,14630739998),(1450,1982587),(1452,981883686357368922),(1454,1116976276981882938),(1455,927827291655610446),(1456,1080949679992873053),(1458,508960090314367008),(1459,1085481873164558512),(1461,136354877857850),(1462,15234949258),(1463,136355684073591),(1464,128658296397882),(1465,8117553796212875042955),(1466,1116971880411979792),(1469,1117024656970113136),(1470,1080990362393010288),(1471,1089997567486255182),(1472,1103514965116666063),(1474,1117019710979915896),(1475,74961481197161656525832312),(1477,544998783340478493),(1480,355820107844632593),(1481,4722659249833927499793),(1482,4722659247634904244241),(1485,133605428519114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c0e8858d0185 0x1642ac827704f2 0x1882061c64704e2 0x288444e83cf02f2) (w 0x5e632d8653103a 0x16432d83cf0f8d 0x2274310864704e2 0x3bc2ef42758ca6)) (q (w 0x1640bc82751236 0x2274310864704e2 0x8cc06141798ca6 0x22743108a21079e) (w 0x1a744da40c38ca6 0x14142838471052a 0x194c06185370a76 0x87c17e40c382f2))) (q (q (w 0x30c10788090032 0x5e408d865310f6 0x28843ea859e8187 0x2cac0bc84dd031e) (w 0x87e3cd811b0186 0x18841e788190c89 0x5e426e818f113a 0x46c06184010926)) (q (w 0x30e10f84110ca6 0x288408d82470ca9 0x5e406180070cb2 0x39c10a80e08237) (w 0x18b413086bc82f3 0x8560cf86ea831f 0x167a10fc26104d5 0x13418542758122)))) (q (q (q (w 0x196408f863884ef 0x104619a88cc85fb 0xd0604583410f5d 0x9e44258101111d) (w 0x62080c26104f6 0x137450a427990de 0x28a418288d284f7 0x122e4b485c288c3)) (q (w 0x2e4a24dc43d00e9 0x20bc45845038aba 0x17042c0453386e2 0x18a440c86a28ab7) (w 0x124c42e88d5079e 0xd343628059091a 0x69c250895a8abb 0x12240aa80cb06e6))) (q (q (w 0x1b141a689210aba 0x122625e803e86e7 0xfaa2aec7e50b3d 0x110443d43eb80b2) (w 0x1342cb87a68b03 0xfca2c6c01f10de 0x163402487a70152 0x32c3d3458d803e)) (q (w 0xdf41cf801f0bbf 0x2b1231bc01f0f4e 0x15e4367841304d2 0x1b2c546861d063a) (w 0xc3436386c506e6 0x187218ec03f0926 0xc3418e86410536 0x12f42af86ca863b))))) (q (q (q (q (w 0xdce2f486c7007e 0xa542afc3711205 0x15042ae86c50af3 0x1b041b98aad0c82) (w 0x1342468493063a 0x7c02c80770eba 0xfc25e858d0d7e 0x1cc31b431d8d8e)) (q (w 0xd34546431d863a 0x9a44f04373869e 0x4c430b85f30882 0x4be2618713025e) (w 0x106408c89590c69 0x4c409789588263 0x2b7a097c3e50c6a 0x1c943ce846f0232))) (q (q (w 0x21ec31a8271025e 0x4be02c871307ca 0x1b2c2fb81290cb1 0x17a410381448263) (w 0x17c410341458d8a 0x51409281290bba 0x9a6260859e828b 0xdd44d285d90edd)) (q (w 0x9a2138c28b13b2 0x275c358426980b2 0x1aac4eb870a8a83 0x17c604881c28abb) (w 0x187632a83f10df1 0x9d602c82c304e9 0x2e6a31bc0cd1129 0xfcc5aa463b85be)))) (q (q (q (w 0x151c24646418f46 0x2a442f465b85c2 0x56439c40a9815a 0x1e8c05482dd0d36) (w 0x1e7c2bd46618c82 0x3bc43b832b0b4a 0x324437845f0fb2 0x190402c863b079e)) (q (w 0x19843d182dd0ada 0x12420186788adb 0xb7443982a30f5e 0x2d042b68b548807) (w 0x47e08f86328adb 0x105c448811b0d8a 0x47408c84410832 0x194a319c3a501de))) (q (q (w 0x18ca08fc6c5023e 0xe9231dc0ef0192 0xe9408e834f05ca 0x16c2a380548c83) (w 0x156039887705aa 0xb0202dc4bf0385 0x1d5432c42d58882 0xcac20984228883)) (q (w 0xadc2bb89e68847 0xa544438815052a 0x134c2308991125a 0x2934428454788ca) (w 0xbec14a4577949e 0xd0615183408ca7 0x262c2e146618032 0x69a334c0190cc2)))))) (q (q (q (q (q (w 0xd0c55682d30c5e 0x36e23880da834f 0x19e644c83590939 0x82a24ec28b0939) (w 0x1174329452b8a56 0xa8e3e483710546 0x2aca013c02700c9 0x20c453d4065827e)) (q (w 0x1e74160445d8e5e 0x4de09b851a8583 0xc5416287b50789 0xeb61d6841a8a37) (w 0x1afa20dc26304d5 0x3342ef42db85b6 0x194e57882728bbf 0xfa33dc4b30d15))) (q (q (w 0x116401244b98972 0x1a06131880488b3 0x1832341c0650bb9 0xdc429542f185e2) (w 0x1a2642e84131402 0x1a4e34981f30c05 0x50a0f9c28b03e5 0x2274492836503fe)) (q (w 0x220430181f30802 0xd3434d879b0c2a 0xd94483802486cb 0x181c30482630c3e) (w 0x144c2b882f1079e 0xd9612786170c3e 0x93c1b2885d05e1 0x185c30f85710a26)))) (q (q (q (w 0xb0c516859e849f 0x12ec30a868900b2 0x1822161c6170c1a 0x17f4178c1191006) (w 0x14ec119801907ca 0x13142378a150f3a 0xb0e12786150586 0x185414586931429)) (q (w 0x14dc11982f086cb 0xbc63cd885d0726 0x25ac19280870285 0x17f4178829507ea) (w 0x22c1b2842d113a 0xb0c42e879b069a 0xd02045c615049e 0x1cdc334424f869a))) (q (q (w 0x21ec23385608587 0xe6c1c682c31392 0x22fc30442c38826 0x19840128a130c3e) (w 0x227443d85fd0c1e 0x185420982c3053e 0x30430642c38116 0x15c4516808b049e)) (q (w 0x306012861f0a22 0x4643048aa90c0d 0x2c245098233082e 0x30604586150182) (w 0x18642b583110c1d 0x1eda178c60d0c2a 0xe6c14b82f10842 0x22641ac80c106e2))))) (q (q (q (q (w 0x22c12782c30656 0x12cc01f408b8c2a 0x1a0a127c1c30183 0x182430a80ef0252) (w 0x16456f42c38bfe 0x181c20d860885e3 0x22e045861b0586 0xb0e13184ff1551)) (q (w 0xc3a110c2210a75 0x271c012430f8606 0xfa41f3844286b3 0xd261a4802486cb) (w 0x216a036c06d0049 0x1a43784393896a 0x11ec18a40698bf6 0x10061a6832487eb))) (q (q (w 0x73a23dc4f70049 0x2a1443d41cf82de 0x27e401244c58032 0x13fe4ef802489ef) (w 0x2ac416a801915c5 0xe9408e811f01de 0x6dc2bb411f8232 0xd7c20c42d5805a)) (q (w 0x15c602c88a48ad7 0x16c37083f10d4d 0x4d4220459f8f46 0x17fc32385e10c8a) (w 0x16425884cc8883 0x34602c80d0899b 0x17762f081250bb9 0x177409a81290bfd)))) (q (q (q (w 0x4d602c88de8253 0xfa2eec26308fd 0x17645b945fd897e 0xde4012460d85be) (w 0x7e626e81f886f3 0x920fac1f50049 0x13c401245078a0e 0x13ce279802489e3)) (q (w 0x107a210c4210049 0x13a4012441f89ba 0xe0626e838089d3 0x921b8c3710049) (w 0xddc012437586ea 0xdfe1bf802486ef 0x154a1bec37d0049 0x1642ac455380b2))) (q (q (w 0x132602c84c88ab3 0x212a2aac0590aa9 0x1642ab461580b2 0x141628280248aaf) (w 0x1e7a0fbc1f70049 0x1643dc461780b2 0x198626e87bc8c33 0x922edc4dd0bb5)) (q (w 0x1374212466990de 0x1a0e26e88a2884b 0x92349c94f0049 0x2364012469d929a) (w 0xdb61b680248d3f 0x9235bc4dd1391 0x16441146c59322 0x1b7640480248d9b))))))) (q (q (q (q (q (q (w 0xeda1c2c0590709 0x137450943b780b2 0x1bfe44380248ddf 0x92343c6870049) (w 0x137408245c78b8e 0x82602c8208820b 0x35a382c7370049 0x220401240d789ba)) (q (w 0x19fe33f80248e1b 0x9234bc6970049 0x16429642cd859a 0x149e26e85268a5b) (w 0x28622e7c0590b9d 0x164487471380b2 0x143e28780248e37 0x9238eca550049))) (q (q (w 0x1edc01244ef89de 0x1c8e53780248e43 0x92055c0ab0049 0x24fc01243f387e6) (w 0x1641e180248e4b 0x1c9e3b280248787 0x92396c7d70049 0x1643a847318fa6)) (q (w 0xbce02c82f28e6b 0x126239bc0591729 0x164090449980b2 0x1cee26e8b6e8243) (w 0x2c723a8c4dd16fd 0x16452f475589ba 0x1d8e26e8b548ebf 0x923b2c4dd1701)))) (q (q (q (w 0x1d9c01242938526 0x1db647c80248ecf 0x92290c0590a41 0x57c01240238046) (w 0x1d5e26e875682bf 0x5a0d6c4dd0359 0x10fc012401780b2 0x6600c8024887f)) (q (w 0x92152c2a50049 0x110c01247739736 0x71626e81c48887 0x1e620b8c4dd02e1) (w 0x1374517477989ba 0x29e02c80a68f17 0x213a01bc059006d 0x2734012479380b2))) (q (q (w 0x137402c83b48f2f 0x6de0db8024876b 0x921ffc4dd07fd 0x11240124497892e) (w 0x1e6626e8ae88893 0xf02222c4dd0889 0x13d401243c189ba 0x1e003802489eb)) (q (w 0x92146c28d0049 0x164208427984f2 0x90e02c82428823 0x9222fc45f0049) (w 0x1244012448b8916 0x40602c81008923 0x20b222dc45b0049 0x16451b479b80b2))))) (q (q (q (q (w 0x4de02c81368f3b 0x922c6c58d0049 0xa8c01246798cf2 0x157e2af80248547) (w 0x92299c5330049 0x151c012479f92c6 0x127624e80248a8f 0x9213ac4dd04e9)) (q (w 0xc74012427184e2 0x146e02c851a863b 0x1162102c4dd0409 0x2a6222cc4dd00b2) (w 0x1a2401247a180b2 0x1dfe3bf80248d13 0xc3a02cc0590585 0x15e401242c389ba))) (q (q (w 0xd961b28024861f 0x92262c4c50049 0x2c9c01242d585aa 0x47e08f802489bb) (w 0x2b8a012c1610049 0x1a6435a41618b02 0x16062ae86c08af3 0x191c351854b0d91)) (q (w 0x111c29d454b8d7e 0x27e125809f0d33 0x18523d6c4930ab1 0x12dc35947af8656) (w 0x13c57547b58d4e 0x1ee626f85548f6f 0x1b2435e856f0c51 0x6dc10787248adf)))) (q (q (q (w 0x1f0e28a81c28f7b 0x70a3e2c4930aa9 0xf3c30a47c78a8a 0x2be05784f28f9b) (w 0x2652139c1bb04e5 0x15cc23047cf8466 0xf9400c457384c6 0x280436286888fa7)) (q (w 0xd7426d47d78fa6 0x2d741f6435d88de 0x1f6e5b881c289b7 0x1f8e01f8aff0385) (w 0xfb447483a705e5 0xf3c2ab42f38c2a 0x1fc62fc88828fd7 0x7b22d1c9310b45))) (q (q (w 0x59426884d306be 0x1ff621a843302d2 0x70a3ffc56d0385 0x168c0e148058a22) (w 0x1fa417a84f08b47 0x1c54111822904c6 0x1c64521844d0d5e 0x10dc21885a30ffa)) (q (w 0x5944dc84350866 0x1c62114c16b02d2 0xbd601f87fd0966 0x4ce17a81330451) (w 0x134426988450dcd 0x10cc0b48165097e 0x26d2114c03f086a 0x290c38a819f104a)))))) (q (q (q (q (q (w 0x7440f683510dce 0x10cc21884d109a6 0x5a40b286af086a 0x8a6114803f02d6) (w 0x1abc01f814913ad 0x5a40b581651372 0x4ce11487190266 0x1cc0a4c68f0f51)) (q (w 0x1f0c1bc41658f1a 0x5ae25e87c282d3 0x5ac1b884e50b05 0x16ec026856d0732) (w 0x191c2f08139007e 0x4cc00d80ad0caa 0x8943b2853682d7 0x4dc32e81330806))) (q (q (w 0x191c2dd85e114ba 0x2b40b5801b007e 0x5bc53886588453 0x107a165c7530596) (w 0x4dc32e82cb0452 0x191c0ed816b14ba 0x4de031803f0bc2 0x5ac09b84970b05)) (q (w 0x16ec2f086470272 0x6e09980ad0036 0x1a09bc473007d 0x4cc209811b03e6) (w 0x4e639881c2800f 0x4cc0f980c31401 0x15b400381388187 0x1a6c2dd80c301fa)))) (q (q (q (w 0x12bc3e18133015a 0xd0432a80c30cb2 0x1a6c2dd856d01fa 0x682003c133015a) (w 0x16bc06f82330a6e 0x2174209834f0252 0x191c003838f071a 0x179422240078192)) (q (w 0x24b41b380730187 0x144432a865d0682 0x30c15e40df8a2a 0xeb209cc0730187) (w 0x30a0b5c65d0342 0x19640b581390036 0x193c52e86470ada 0xe3c06f80c9024e))) (q (q (w 0x1c145828f06e2 0x30e056869b0b76 0x43c31083d70c29 0xc9c02380510656) (w 0xe6400d81470652 0x193c056869b0b76 0xe440648007024e 0x1e1b7864d071a)) (q (w 0xe64003835101d9 0x30c056869b0b76 0x6e3bb80ec800f 0x6a061c1330901) (w 0x30c06484410266 0x2b434d85bb000e 0x275c04240078732 0x14541b8866309ca))))) (q (q (q (q (w 0x16f409284bd0386 0x1f743d380210c06 0x15b4056832900e6 0x6e09980c90d36) (w 0x166c26484950345 0x1ab4358857d087a 0x6040d4814b12ca 0x72c0e18201007a)) (q (w 0x1df45918077039a 0x30e03188650966 0x30c36083fd0d7d 0x15b419580fd024e) (w 0x4cc27280c90d36 0x2c32061c03f0642 0x32406186cb077e 0x4cc272803f151a))) (q (q (w 0x37e3a288208187 0x7340e5816f011e 0xd04393832b0fee 0x1d7403183790186) (w 0x6c01f8a8d0d36 0x30e09984e5000e 0x4cc1a088c3063d 0x2b340cf8b4a81db)) (q (w 0x4cc21285150d62 0x70c0b780ed0273 0x3b62b681cd0396 0x3b43a184030fed) (w 0x2a3406180490d6e 0x1a6c272803f00ee 0x4cc03180070036 0x3b62fc84688187)))) (q (q (q (w 0x43c3fd86150d82 0x1cca0a5c32b028e 0x2654119823d0a6e 0x52c045888b0d96) (w 0xfc06484b30642 0x18f40f187008297 0x96c11981150a6e 0x1c1b48469132a)) (q (w 0x1b2c06f86c6822b 0x7340b7888b022a 0x70c2888515007e 0xe3402480410296) (w 0x6c1b78391071e 0xdc403180070ada 0x48431440df8186 0x3b408ac6bf0d82))) (q (q (w 0xcac06f8147021e 0xe3402480410192 0x6c061836f0722 0x47206fc321000e) (w 0x1852076c119021e 0x45433981db11e6 0xc840a3832b021e 0x3b406f8a8d1116)) (q (w 0x3240248041007e 0xe441b780070036 0x1a6c03b80c3071a 0x6e19480070036) (w 0xb7c2f681b50bcd 0x106162856d0026 0x2d2c28a87890d61 0x28d4290849a80ef)))))))) (q (q (q (q (q (q (q (w 0xa542e182ad011e 0x534195807706e2 0x142433840778266 0x1dc17082dd0cc6) (w 0xda45328a770386 0x1cdc10082c50ada 0xcac03380810366 0x16f2033c86303b6)) (q (w 0x1de25e8a7305c2 0x1dc1b480670081 0x1afc28486a28083 0xda402087a705be) (w 0x1bdc0454041858a 0xa8a033c78d0252 0x20621c84451186 0x19c020802108da))) (q (q (w 0x32400d82fb064e 0xfc05680070d36 0x10600d869b0f96 0xfc04080170b01) (w 0x49c1b8822f07fe 0xc9c1a7877706a2 0x894064869b015a 0x14416f804100e6)) (q (w 0x19c200bc1330036 0x1dc33181b502d2 0x5c01085bd007e 0xda434d801b058a) (w 0x1e003856d015a 0x43a00bc56d08e5 0x1efa00dc04700a2 0x4b436540218276)))) (q (q (q (w 0x1e1cc80068083 0x70a023cb410385 0x17e435140678a7e 0x1e8c0e140778fe2) (w 0x46400d83a48103 0x2b63d783248037 0x2352061c00700c1 0xe0400c40df8266)) (q (w 0x196099806481db 0x70a08ac4710a75 0x4cc2ad41218ec6 0x4cc14a4147875e) (w 0x3f609980fc8297 0xdb20a6c1331131 0x4cc00841698266 0x3e099800e8023))) (q (q (w 0x1812005c1330015 0x4cc377416b8266 0x68e09985d88303 0x1d620d4c1330d2d) (w 0x4cc4f041b38266 0x78e0998a00839b 0x170a114c1330b49 0x4cc563422f8266)) (q (w 0xa2e099859084b7 0x21ea14ac1330885 0x4cc44e42a38266 0xbd609983568597) (w 0x81a0a0c1330281 0x4cc59b42078266 0xc7e099835285f7 0xd6a193c1330eed))))) (q (q (q (q (w 0x4cc52743298266 0xd4e09984a68683 0x521abc1330859 0x4cc55940158266) (w 0xd9e099842686b7 0x27621b6c1330915 0x4cc2bb438d8266 0xe460998694871f)) (q (w 0xb021ccc1330cf1 0x4cc56642c18266 0x9c60998270875b 0x1a220b0c13302c1) (w 0x4cc26243af8266 0xc3e099830e877f 0x8121b2c13306c9 0x4cc16a42058266))) (q (q (w 0xf5e0998ae485ab 0x7ca1ffc1330c19 0x4cc42941f38266 0x4ce09987d68807) (w 0xa0401f84b90905 0x1a9423c854d050a 0x1f2400387f4884f 0xa0c14081b4885b)) (q (w 0xa0413f84ec836b 0x19a218c6d10507 0x153c0da4067896a 0x1d2a0dac6a50c92) (w 0x1922142c28504fe 0x1cfc36a443381a6 0x7bc0748978886b 0x1aec23d83c90d4a)))) (q (q (q (w 0xb5c39c44378842 0x16c40bd89f10296 0x222421ec4210eda 0x10de210843706ea) (w 0x1a942e384930671 0xf3c1f0843d05c6 0x11a219cc6bb086e 0x47c352862b04c2)) (q (w 0x1b6221bc6bb01ee 0x1b5a19cc339084e 0x10cc3684285850a 0x1b7c149869f0046) (w 0xa0413f84c3050a 0xce436b868d097a 0xdcc27083568047 0xa0c4b286d103a2))) (q (q (w 0x1a3435d82c10232 0x8c36d86490d4a 0x1a3425e83ea8047 0x8c36f85130d4a) (w 0x10d4011c3390dae 0xa0e36d827f0502 0xa161e7832b0c2d 0xa1443b870d0b61)) (q (w 0x217c48e8649025a 0x1b5435d82dd0ede 0xa0c36883790046 0x1a340ee84368583) (w 0x18dc2d882df0cd2 0xa0c36882c10922 0xa0e35d86db06f2 0x2c9443b82850c91)))))) (q (q (q (q (q (w 0xb7c3e883670cd2 0x1b5435d81f30852 0x8e1bc82830046 0x12dc36b87270db1) (w 0x1c434642838976 0x14414182858632 0x146324828104fe 0xb8c36c84b70509)) (q (w 0x9fc32480510cd2 0x8c36887230502 0x1c742cb85b08047 0x19fc52640238046) (w 0xb741d6862f0f0e 0xf54265405186da 0x8c0da86d284ff 0x1b5c25e868c8047))) (q (q (w 0x8c2a486a4836b 0x1b5c28a81b50386 0x1924218842d0046 0xa8c42e40238d1a) (w 0xa060bd8358836b 0x52a141c46d06b1 0x3f40f44285853e 0xa74169814a83d3)) (q (w 0xa7427b8412853b 0x171c141842103d2 0x247c18d841283d3 0x171c0f4828f0dba) (w 0x1c820f4c2830842 0x5dc0dc429d8842 0x5de210879703ea 0xa740f489250295)))) (q (q (q (w 0x7a414f828283d3 0x1b04099855083d3 0x191c079856f11ba 0x104a099c4790766) (w 0x1b042f48283839a 0x1b2c24e88dd1436 0x191c07980190266 0x67c3ba83b3061a)) (q (w 0x4ce2a784bf0592 0xc3a14ec2f509ad 0x24402d42c18dfe 0xb4e345842d0d7a) (w 0x18a41ec84e30771 0xc66351864701e6 0x1b0404f812716c9 0x4140a583191192))) (q (q (w 0x1b2c04883b305a6 0x10b416086bd0946 0x11ac2934105894a 0x16a169ca090346) (w 0x18a403b8a330f72 0x1afc2cb87a705a6 0x1a8c2498647020a 0x10b435e8a0f0122)) (q (w 0x26e434584a50582 0xd14263410592c2 0x12ac22989250d82 0x2c2429d87e10d96) (w 0x9140b38493085a 0xdbc0a54105820a 0xd2c1b781cc82cf 0x9161a88974839b))))) (q (q (q (q (w 0x191a160c7b307dd 0x4a430485e90246 0x4a63a085f08247 0x52a037c0cb00dd) (w 0xaa414040cb8b52 0xdf429981688503 0x32a169c421001a 0x25c35040cb8f3e)) (q (w 0x3c0bb8191032e 0x2bfc21088470a1e 0x2b242074097807e 0x86c2c587b700ee) (w 0x11dc278816f13ee 0x22a404b816303ea 0x9e401f84a115fe 0x171c18285ab008a))) (q (q (w 0x5540278053034a 0x66c147828105a6 0x7a421080cb1166 0x24a4392800e808b) (w 0x32c45981a50842 0x552022c0450842 0x22cc14080450ece 0x1161f984210196)) (q (w 0x14541a4876702ad 0x16d40c980e280a7 0x156204bc0b9027a 0xbe424f40cb9606) (w 0x19f4065810310e2 0x18e440181831606 0xf4c06581b107a6 0x40e0e381c28197)))) (q (q (q (w 0x341bd8085073d 0x5be4c680ca82ab 0x12b20bbc0c509fd 0x100a0c1c74103d2) (w 0xfc401f413d827a 0xe415f84188327 0xa1a01cc5b5012e 0x8c2d640978046)) (q (w 0x66e01187ba832f 0x5ca0d2c0230411 0x8c2e441738046 0x7d60118a92838f) (w 0x1fba002c0230009 0x8c12142098046 0x40601181008437 0x1042011c02305e5))) (q (q (w 0xf5c20b42438962 0xb4e1a68398850f 0x58c0ca81f90461 0x17e413541638ef6) (w 0x1a8c59d8628832b 0x72a0fcc6c90c8e 0x1ffa128c46904a2 0xb7c0d942f38cf6)) (q (w 0xbe616f86688367 0xbe402482df0e91 0xd2c18188768633 0xbe407b8379001a) (w 0x52c475877e8637 0x3dc1a583190636 0xbe617c8379001a 0xc662fa84cf0d91))))))) (q (q (q (q (q (q (w 0xc6e01f8a730ffd 0x5163c681450239 0xc6a19cca73007d 0x140c01f431b885a) (w 0x1b1c2f982630caa 0xbe418d85150d62 0x17ba18dc42d0852 0x10921b6c6c1099e)) (q (w 0xbe418d8329085a 0x21cc2a08b7c8637 0xca602482df0a2a 0xca407281030d69) (w 0x3a418d82f90ada 0x1b1a081c077007e 0x1b2c179851510e6 0xc6c17c82df0206))) (q (q (w 0x1952024c6410092 0x19640728515085a 0x10b409c41038c8e 0xbe42b680e50396) (w 0x41409c42f38966 0x67c36481c3091a 0xbcc35185e90e9e 0x12cc17c856d05be)) (q (w 0xbce33081c28273 0x2dd435c852d0c79 0x4e417980e50a22 0x4e617c856d0966) (w 0x1ad431c852d0bed 0x40c09c82f38d96 0x1cc025803f151a 0xc6c17c856d00c6)))) (q (q (q (w 0x4e626785f28207 0x12602481030365 0xc82030c06107fd 0x1c1b3829b0f22) (w 0x12602482df00c2 0x29ca030c73b0385 0x163a081c03f075a 0x1240ac80491536)) (q (w 0xde41e441b39216 0x966154825885bf 0xd0c250865b034d 0xaa65708712834f) (w 0x70a17cc0f70515 0x2bcc0e1431b8a26 0xca659a81c28643 0x494385825b0c35))) (q (q (w 0x196417e8131025a 0x62c2ac41258d96 0x226c364412d84ce 0x2a7c16e81b28263) (w 0x96e202878c8317 0x7fc1a888010d1d 0x106020865885fb 0x96e12d82fd0182)) (q (w 0x101412d85fd0b89 0xbf6198851a84b7 0xdac11984530c85 0x1d21b3c995099a) (w 0x265449b8201056a 0x14542b8420188d2 0x1b8425886fc856b 0xdce3a881c286d7))))) (q (q (q (q (w 0x28d20f5c1eb1635 0x3cc351439983ba 0xbc0bc43d38d7e 0x241c0784179818e) (w 0xf66045861087af 0xe7a1f5c19f007d 0xc205fc0bf08aa 0xb641454031818e)) (q (w 0x2be1be80ae8517 0x24a1becb6b0385 0x1a4a04dc09b060e 0xa8440743ef841e) (w 0x17c02e814b0016 0xa8608c83fa8017 0x46415084190f19 0xfc620c81268543))) (q (q (w 0xfc2150c1190542 0x42c01843f18232 0x2a018c4150596 0x5e407380e1017a) (w 0x31c018878d005e 0x2e08c82a107e2 0x46400584190749 0xc630987068017)) (q (w 0x42e07780650245 0xb2c20b42a1824e 0xafc08c878d023a 0x19407742bf8016) (w 0xbe15f802f024e 0xf9416580ed0739 0x2405e80fd082e 0x42c06380e10016)))) (q (q (q (w 0x31c05f802f0232 0xbc00481190216 0x1dc424688748013 0x74418283010656) (w 0x5e4073818d05f6 0x7c225814b0136 0x38405e82f5024a 0xe94093802f018e)) (q (w 0x2408c878d0016 0xdec07a83c68013 0x2c4fd81488017 0x70a00fc3a50012) (w 0x1242e2802f8bfa 0x16a204dc0090292 0x26c28a80310192 0x68c02480f704f2))) (q (q (w 0xe9409380090292 0xea40d1409b803e 0x7c04d80c50172 0x7e3c683a5024e) (w 0x8408980bb04e5 0xadc312809b80ae 0x52c01a80950126 0x15c02682d9162a)) (q (w 0x1e341d281270232 0x68c01a85b48127 0x44410680fa817f 0x2e41bd80b5017e) (w 0x2408c80930292 0x24e3c683a5024e 0x24c07b80f50291 0x7e00483a5003e)))))) (q (q (q (q (q (w 0x7c1f28119082d 0x3bc0b0811c8127 0xb2a00fc01f0126 0x100c20b801901ae) (w 0x2d600086c88127 0x2fe31d811906b5 0x47400f81190125 0x9041c04093817e)) (q (w 0x2fe1478303060e 0x84405e80210291 0x46405f814b0582 0x3243c683a50012) (w 0xc5c20340bf824e 0xfc3bc80f1120e 0x2c41c0828f06c2 0xc4443a8045017e))) (q (q (w 0x10bc205832b04c6 0xaac14b85c5003e 0x49c06482b70012 0x12c41db40bf8126) (w 0x32405f839e818f 0x48205fc093024e 0xdc41cd40d78962 0x49c05f898081c3)) (q (w 0x3241cf40bf8126 0x102c093867506d2 0x1b0421783d50c8e 0x96c39e40ed803e) (w 0x24c05f80ec81df 0x1454064879e8127 0x2fc1238040817f 0x106093842d0062)))) (q (q (q (w 0x1c2a076c50509e5 0xc405f8041048e 0x1e341a88327085a 0x472020c093024e) (w 0x1041a78123027a 0x30c43640418126 0x2fe02082e48127 0xc40788513026d)) (q (w 0xacc09240c3817e 0xd40078b0b057a 0xc4c06a88750066 0xe94093811900e6) (w 0x52207dc3cf0f1a 0x6426e80fb02ee 0x46420c81270012 0x229c12680108217))) (q (q (w 0x31405c878f01c6 0x142c12685368023 0xc4c07d805502d6 0x71457b80110292) (w 0x1e341d280090fce 0x42c08c8419024e 0x3ee06487568023 0x4408380350b6a)) (q (w 0x1e341d280090216 0x4608c8419024e 0x1e2a07dc00901f5 0x2e43c7839f0752) (w 0x1e341d280fb018a 0x2c458840fb824e 0x2e43c7839f0296 0xa5c4b74107818a))))) (q (q (q (q (w 0x14541cf83a10782 0x10c10c82728217 0x42c06e80d90a6e 0x26443a84b5083a) (w 0x59402b831301aa 0x3ec3f381070292 0xc43c683a50012 0x46420c8011024e)) (q (w 0xc600f80410186 0x6f405e80890295 0x26c007811708a2 0x264019803504e6) (w 0x5240b2805701aa 0x1e341d281270232 0x9cc07f80988113 0x8602b80430042))) (q (q (w 0x27404a80ff0135 0x3241d082ab0576 0x5dc0a4808900ae 0x24008803109ba) (w 0x49c3c683a5003e 0x30c08c80410832 0x9cc03e80988023 0x38c058810d0426)) (q (w 0x1040048119073e 0x10b405c80c5001a 0x443c7814b00be 0xc2c24981848063) (w 0x3141d4803080bf 0xe43c640318172 0x31400481190062 0x149a018c0c50c66)))) (q (q (q (w 0xf3c1eb8039888e 0x10b400c840b04c6 0x22605f8011003e 0x3bc01c83b701e1) (w 0xc400c80890d82 0x10b405f801f085e 0x92c34c40398022 0x10c10980208113)) (q (w 0xe7c1c080bd01c6 0x10400f81190192 0x2fc0a4878d074a 0x8601c80090062) (w 0x52a04dc39701c1 0x84c071809b00be 0x21d400782c90432 0x1c9c01980350376))) (q (q (w 0x3fc02780950132 0x464087801b0086 0x7c217840b0082 0x15c008842d0b8a) (w 0xe9400480310292 0x8401c80bf0f1a 0x1c9c34888748037 0x18c026804b007e)) (q (w 0x36404e809503a2 0x171420580410232 0x52402b8011085a 0x843c680090062) (w 0x8605f83a50036 0xcc04e818d01cd 0x70413b80988087 0x52c021800f04e6))))))))) (q (q (q (q (q (q (q (q (w 0x46401083a1053e 0x52402b80110082 0xe43c680090062 0xe9400d80bd0176) (w 0x6f40524011817e 0xcc01a800f0296 0x162c07f80950132 0x6c05d80bd0022)) (q (w 0x1e340a480570072 0x2408c80bf074a 0xa840188041003e 0x2d041f2828c8013) (w 0x3e004811f0f46 0x1d8c00785430815 0x2b0c58440098012 0x4612f8468801f))) (q (q (w 0x15a401f859f0fc1 0x7e20d870a8037 0x1bca010c2330f35 0x5542e640318ec2) (w 0xd655284d88067 0x1ae201cc3cf0785 0x1984380870f0bba 0x1063cc81c30a22)) (q (w 0x32402280790d65 0x3cc35c83d50b3a 0x1672018c5630062 0x1aac35c80450192) (w 0x13622d86ce8087 0x32422d838b0c11 0xf6202bc04d008a 0x11455480c9047a)))) (q (q (q (w 0x10c02b86c10e1e 0x1aac4e186b28087 0x1cbc596860080af 0x15c2cc87090d92) (w 0x158c01f80310086 0x2404080410872 0x3244c3860e8063 0xfe441a87aa8087)) (q (w 0x67c0e581d703a6 0x1c402180450df6 0x2a841ed83dd007e 0x20438086a904c6) (w 0xc4379842f0d7e 0xedc35c40318082 0x1941c2863c8083 0x98c01f850316ea))) (q (q (w 0x1042e785110cc2 0x29c2f340418062 0x81c0328607037e 0x1acc01f89930c4e) (w 0xc402081e90d46 0x8f40a0808a8087 0x1cbc1318aa90632 0x10c01f85990d92)) (q (w 0xc402081e90872 0x4642b581448083 0x2012020c0310082 0x1942f640438f32) (w 0xfc0cf848f1722 0x1e0c35f86a904c6 0x1c0402181e90df6 0x2a9a018c0410062))))) (q (q (q (q (w 0x17f4018404180ee 0x10e547803e8063 0xda02bc60b1541 0x504316808b047a) (w 0x17ac02b86e300ca 0x1bc40c9803f099e 0xc435386bd04c6 0x1f142434037885a)) (q (w 0x1b8202bc4fb04c6 0x2401b8031085a 0x1ae406386b48063 0x2bfc10140378d4e) (w 0x80203cc03f00bf 0x21a438981cb0356 0x2dec342833103ba 0x12fc038805b0a22))) (q (q (w 0x93a040c439007e 0x20604086ed0eaa 0x1c2c04ac51101a1 0x20604086e30e1e) (w 0x20204cc33100f1 0xda040c7990062 0xac403a40378062 0x265412f825d0f2a)) (q (w 0x79c19a895f0762 0x1d625886850bf6 0x1d4032821f0c79 0xba03ac4390e66) (w 0x1d63cc80750a22 0x1bb437880c1076d 0x204018803700ea 0xdac4028700806f)))) (q (q (q (w 0xde3cc8031006e 0xda03ac0c10b9d 0x70a01bc009085a 0xc436587990cf6) (w 0xfa01bc0370cc2 0x26e39580818b32 0x1c2c37e875b0c45 0x11404d409d8062)) (q (w 0x1bb421c809d0192 0xdc01886fd0d6a 0x1cac21c80808137 0x1ad437e809b03d2) (w 0x20601b80310dda 0x1a9c35c80990d55 0xcc41008a348137 0x2740b68516813b))) (q (q (w 0x10e4135825f04ba 0x1a14378870f0ad2 0x3241ec40a58e3e 0x1df4384823d008a) (w 0x10e404c803f0b32 0x65a04cc09b014a 0x8ec1f6815b07a2 0x1df419b833b0a46)) (q (w 0x97c12e803f00be 0x1b8c33586e504d6 0x17e04d80a50132 0x1c04379829100f1) (w 0x228202fc05f00f3 0xbc01f8b470756 0x12c402f86ab0662 0xbe02f84b10b9e)))))) (q (q (q (q (q (w 0x17c01780750d4d 0x20401b803100f2 0xa5c4c081be805f 0xfc0ee80d3132a) (w 0xb2401881830102 0xdc01781e90d66 0x17c20d808080bf 0x1d620d86a680bf)) (q (w 0xfa02fc08100be 0x1b8435486fb0b0a 0xc40c1808100be 0xbe01b802f03d2) (w 0x60318001007d 0x172a017c42d005d 0x11436089370192 0x1a2c2cc86c903d2))) (q (q (w 0x1af435186bf0872 0xbc36586cf006e 0xbe004842d0062 0x2e12018c2610a5d) (w 0xc431e87cd1412 0x1a4199851b06f6 0x1d545ba86b90e1e 0xc601781c30a22)) (q (w 0xb8c1e787ad0919 0xde03e804b1412 0x12e19683dd0c29 0x8d42c482090435) (w 0x2c5417a405f8096 0x292409d805d04a6 0x187c2d080cf03f6 0x98c554803700be)))) (q (q (q (w 0x1c7c12881d703a6 0x283c074803f0d0a 0x14443aa80eb0c7a 0x7c402f85a0806f) (w 0x2aa412a81d703a6 0x1d5401b826312ca 0x144401f86850e3e 0x1ae4387803f00e2)) (q (w 0xc401785110eaa 0x189c03b8b8a8063 0xc601881c2806f 0x1d8c01885fd0d4d) (w 0x186441a827c80bb 0x25940eb81d30aaa 0x19ac378817104c6 0xc402e803f097e))) (q (q (w 0xc626184790ec6 0x1ae202ec54900b5 0x1d8c35a86a7012a 0x12c404e40638062) (w 0x1e61bd85d280d3 0x1cca03ec5490141 0x144402e408193ae 0x18c018803f0102)) (q (w 0x1d5403e803e80bb 0x18c018805d0dda 0xde439081688063 0xc402ec02f0842) (w 0x4600880688063 0x743cb883f0155 0x1141408349045a 0x10b401840458842))))) (q (q (q (q (w 0x18e05086b48063 0x2cd4034c05b0d79 0x174018868b0cc2 0xdbc1e24031885a) (w 0x1f62b382a303c6 0x20617185971709 0x20403e841b0e65 0x20601780310d72)) (q (w 0x198c33685490269 0xfc1718597141e 0x35c35a407d80fa 0x1f8a04ac5110d4e) (w 0x144403e80950a92 0x17401780310102 0x20605b81b480fb 0x256151822908f9))) (q (q (w 0x62c54d808102c5 0x5ec26a876f000e 0x6a416e80950366 0x6cc1a382a7069a) (w 0x1f416e80950316 0x1af2018c02f0062 0xc43308b35026a 0x10b402e80310d16)) (q (w 0xdc35540318012 0x3ac3a340378d72 0x1762a285110c7a 0x1743e38907035d) (w 0xf3c018803700ee 0xc420f89e6806f 0x15744c0849880fb 0x68c03e829f007e)))) (q (q (q (w 0xde1e7802f006e 0xdc2058ad101e1 0x116435c4037879e 0x1740e1407d8062) (w 0xc42a2807d00ee 0xf24145816680bb 0x2e1c1e4407d81ee 0x1e603e80790bc6)) (q (w 0x1e2040c05f1551 0x70c20f85110e9a 0xc401b805d0a8a 0xc420f89e7005e) (w 0x460ee8010806f 0x1bc435c870f0e66 0x10e422c803f0d0a 0x40201bc0370062))) (q (q (w 0xda02ec0eb07be 0xde00480310086 0x1e6330873d0385 0xde0188545006e) (w 0x1243a9806f02a5 0xc420f806f8ff2 0xfb201bc02f006e 0x7d42ab80970712)) (q (w 0xcb40e185930b2a 0xfc038851b065e 0x1c7c21c837904c6 0x1bc43878b3d0d72) (w 0x3c40178037035e 0x2db446d40958062 0x1be024837900de 0xdc04a8097805e))))))) (q (q (q (q (q (q (w 0x1dc1ef84ca812b 0x1aac04a86271682 0xf3c26d40998062 0x1e941f982df0192) (w 0x2641d983790bc6 0x266355802f006e 0x146c04dcb47007d 0x2763da86a706f2)) (q (w 0xf3c3b98b6705cd 0x744553852307da 0x1c428d84690656 0x2540188077007e) (w 0xbc01b856906f2 0x63c1f58256812b 0xc404a86eb130a 0x1a4a04ac5630132))) (q (q (w 0xa9416684eb02b2 0xde42f18365014b 0xbc0188095014f 0xc40234095806e) (w 0x11e04a80310086 0x18c40758807007d 0xa7c0e7844e812b 0x68c2db819f08ce)) (q (w 0x147c04a80a5007e 0xde42f180470e12 0x26401b802f0062 0xd2c1e78100808f) (w 0x1c5c0aa8639131a 0x1c428d83310cfa 0x63c59186ec8163 0x126205bc4ad0162)))) (q (q (q (w 0x2941e7839f0192 0xfc1bc85e3016e 0x26401b802f0062 0x67c42640b7808e) (w 0x1c2c05cc03f0b6e 0x11c25680b70e12 0x25c00480310132 0x23143144047806e)) (q (w 0xbc01b80a700ee 0x1b24351819f0982 0x1bc023868b0062 0x284201bc02f006e) (w 0x2c645c88b75027e 0x279c1518417007e 0x11e2888755083e 0xfc58c80711099))) (q (q (w 0x14443aa80470e66 0x151401b802f0386 0x1e401880430062 0xa52021c0310a8a) (w 0x8c2023c3e107c6 0x7dc05784490a1a 0x294349834b16da 0x11c15282df09d6)) (q (w 0xdc01883790bc6 0xbe216802f0086 0xfa018c76300c2 0xde017803115e6) (w 0x10e01784890e51 0x11e01784890d61 0x10c017869b00f5 0x1c1a01bc0370062))))) (q (q (q (q (w 0xbc01880370912 0x10e0218030806f 0x15a037c0470061 0x54427340578a7a) (w 0xbdc0d8849f029e 0x1cec4b285550c32 0x13ec23c84c30a7a 0x8dc017806f04c6)) (q (w 0x1bc46380430476 0x19c39740438086 0x10c017873b0e52 0x14f439d87da80cf) (w 0x5d41a6805680df 0x10c033806f0062 0xc201bc037005e 0xc601780370e86))) (q (q (w 0xc40178b3500c1 0xbc01886c70912 0xde04982ca8063 0x1be2021c02f06f9) (w 0x3cc38080578636 0x19e066807a80c3 0xfca037c2c509d9 0x55c1a4406780ce)) (q (w 0x1db402483790c6e 0x11ec275815680f3 0xebc026870e812f 0x13618680190e02) (w 0x7f40f081e50005 0x95c48b89651646 0xe07982631552 0xbc02680998e66)))) (q (q (q (w 0x1c0438f84790f46 0x2172026c0310d72 0x245c38781ef0072 0x1e8c079826300da) (w 0x1bc404c86b90e02 0x1c7c0188479009a 0xe63d186b90e02 0x1c1a026c7a306f9)) (q (w 0x1b6131827f0636 0x641d787a300ae 0xa02bc04d061a 0x11e411f85130e22) (w 0x2660e185130df2 0xe43d1804d00ae 0x57a02bc02f0062 0x17cc12281ff0e1a))) (q (q (w 0x133c0e185130dd2 0x13413187a3007e 0xbc02b804d0132 0xe601880390f46) (w 0x10a026c2c70801 0x1e8c03040578f46 0x266131845c80c3 0x125413187a11551)) (q (w 0xc3400c83af047e 0xa6c000804c814f 0x637c834d05d2 0x1ba4000826b047d) (w 0x144c37c806d014e 0x98c3d1840d0132 0xbc02b81c300c2 0x601880390f46)))))) (q (q (q (q (q (w 0x2a9a01cc0670d71 0xf940648077037e 0xe42bd828d073e 0x40218b4106f2) (w 0xfba01cc02f0062 0x18f42e983e705c6 0x1c1c01b87d28087 0x19c0e185130fe6)) (q (w 0x19a416f80cd0086 0x3a41bc843f07e6 0x4018802f01d6 0xa32021c0390a86) (w 0x13cc10784f90fd6 0x150c12a81ef0692 0x10c131804d86f2 0x4018802f0072))) (q (q (w 0x187201cc0470003 0xfc021c569097a 0x11e01780010072 0xd2c557856507ed) (w 0xde4006872308be 0x15e1a88138801b 0x5641bf80a9073d 0x1240818057153e)) (q (w 0x98c01f8af3097a 0xc40008039008e 0x40178339005e 0x6000802f0e86) (w 0x175a01cc02f0aa2 0xc741ea83fd0f0a 0x1b1c2448038808f 0x70a01cc001005e)))) (q (q (q (w 0x150c000802f0fca 0x1e9a02bc0010d46 0x1241388957015e 0x1dca030c58d071a) (w 0x18411783270fda 0x19e2c682dd090a 0x19c02bc50100ad 0xe401780010062)) (q (w 0x121403087b080cf 0x19c02b858d061a 0xe40008031005e 0xc446082688063) (w 0x2401780010fca 0x234c4058b088003 0x15d4341402f805a 0xc60008465005e))) (q (q (w 0xb40f58383071d 0x23401d838e8073 0xe5402086530f0e 0x2c244968233042e) (w 0x401c82f50302 0x107c3e040318062 0xd02018c0010062 0x51c48f89290946)) (q (w 0x119401284210f2e 0xee06d82d4804b 0x8458440418002 0xd8c11188c28043) (w 0x104584802108c2 0x14d2010c0010062 0x7441c785070f9e 0x119401688d303d6))))) (q (q (q (q (w 0xb601080010062 0x8401686c505e9 0x1bf2010c0010062 0x177435a402d8f3a) (w 0x1d437640318662 0xc614880310083 0x1aa202bc01f0d55 0x2b5c01f40618f3a)) (q (w 0xc4016c061005a 0x1a9a018c02100ae 0xa4422d80618212 0x840188057005a) (w 0x404883728043 0x2443e186b0805b 0x19e00085dd0063 0x1b63c3867f1341))) (q (q (w 0x1a9c19985e7114e 0x116c1ea8615093a 0x19e000802100ce 0x8437c82750001) (w 0x11bc187407580ce 0x23626b84d90942 0x76c04682f50bd9 0x1aa424e896503a2)) (q (w 0x2cc1cf4099807e 0x1fe08a807e814f 0x17c30780a98192 0x2aa437a866f0466) (w 0x67c0e581d703a6 0x1aa4370803f00e2 0x8403a80990df6 0xfa033c0670002)))) (q (q (q (w 0x244358851500c6 0x2df433b801080eb 0x146401f805b0a2a 0x173a04cc0750122) (w 0x8403a80990ea2 0x1be203ac0670002 0x8404880750f86 0xaa403140758002)) (q (w 0x18e35a8b4703ba 0x2443588061007e 0x19c010845b0002 0x774154407580ea) (w 0xfc04cc0710142 0x1be414886e10dfa 0x19c03a80010122 0xbd404640678042))) (q (q (w 0x98c4b2836d03a2 0x2441da803f093a 0x19c01086ab0002 0x70c28a800280eb) (w 0x24423c80750e16 0x8438386ab0002 0xe03386f30e06 0x2441318945007d)) (q (w 0x438486f30d56 0xf22001c0670006 0x1e92010c1810ef2 0x19e1de8077141e) (w 0xf7c31382590f49 0x11941d9802100ce 0x434380678002 0x2743c0852480eb)))))))) (q (q (q (q (q (q (q (w 0x2760db86a70a8e 0x272057c4e91259 0x19e000807500ce 0x18541628a0f0afd) (w 0x184353809b062a 0x1582030c00300ce 0xba033c317052e 0xfc033832b0072)) (q (w 0x2c5a017c00108ca 0x2d7c232802104b2 0xc01780398776 0x18e2017c0610002) (w 0x1d64c680678202 0x26e1e781a302dd 0x2764c68b610195 0x27403e8a0f0065))) (q (q (w 0x11ac23c80910136 0xcc41cc803e8137 0x26e00084530136 0x89c29c84f90045) (w 0x68c14f85a9089e 0x2824011c479079e 0x17344ae861b013a 0xcc419781550e2e)) (q (w 0x2ce12c84790122 0x282417c82ad0045 0xb8c4ae861b013a 0x2440aa87170b9a) (w 0x8e000825908f2 0xb3c1c385b30335 0x1da430a82af05de 0x57401e8317062a)))) (q (q (q (w 0xe6417e842b06f6 0x2cc011803f00e2 0x41d9809b04b2 0x8e0018479005e) (w 0x19f41e781a300e9 0x2d8403340758e2e 0x19e38b867d131a 0x19c03e874d0065)) (q (w 0x4235841f00ea 0xc030802f0046 0x19c198839880cf 0x202033c453007e) (w 0x186c0e581d703a6 0x1c433e8717011e 0xcc4501831680eb 0x107c01f895d00ea))) (q (q (w 0x184000802300ce 0x106c3764023805e 0x184017802300cf 0x210c55f851a8047) (w 0x272c01f830f00e2 0x1c5c02e402f86f2 0xd9456d86390cfa 0xcc13682fc80bb)) (q (w 0x178c017805d09d6 0x116000804506f2 0x27c40a5837509e9 0x1a1c0ae817b06b2) (w 0x1c940dc82d705c6 0x17621089290eda 0xc03080230089 0x1d62b9814a808b))))) (q (q (q (q (w 0xa2417380af0f81 0xeec1e782a500ea 0x8c022806700ba 0x8e001800100c2) (w 0x402018c0310001 0x1c4433b86350fe6 0x1141ef8634808b 0xf2c17f829c808b)) (q (w 0x29ec074814b0346 0x2e440e585f303a2 0x2d2c0cf8263008a 0x21040a585c10a2a) (w 0xfc038842504f6 0xc400080910386 0xfa030c0030046 0x14545be86770022))) (q (q (w 0x18401880010a32 0x404881c30046 0x882008c023005a 0x82a016c3f30156) (w 0x154c249806d06ba 0x1c7404b40318122 0x13bc27c8031079e 0x179c3c0808d041e)) (q (w 0x146c35a832b0666 0xde4386869d05fa 0xa5c382403180e2 0xde41e682c501a6) (w 0xcac552808c80c3 0x11ec0f788bc80cf 0xde40488067041e 0xa5c037877280cf)))) (q (q (q (w 0x1b61a983a307d2 0x2c407b8033010a 0x146c03080e900ce 0x1c41bc849d05fa) (w 0x11bc01a40318062 0xc401f40358346 0xc00880230002 0x19b4006820e8063)) (q (w 0xfcc01680cd0692 0x234375402d8e1a 0x95c234819f03a2 0x17ac17a86a70122) (w 0x98c01680e9099e 0x10424e86a7007e 0x8c00880310002 0x92429d40118006))) (q (q (w 0x13c171883f13e6 0x8412c85970f52 0x73c428402388ca 0x1c2420f819f005b) (w 0xc01f85b70046 0x7c00886ab0002 0x2441da80110d56 0xa9200fc0110002)) (q (w 0x234c45b82f50346 0x72c5c881d10bde 0xfc04a85b7033e 0x8e02e87090dc6) (w 0x1c2c02e80b90e11 0x1c22011c6ab0046 0x25940cf81d1011a 0x3a41b682f504ae)))))) (q (q (q (q (q (w 0x1b8c048849d00c2 0x7c011803f04c6 0x4435580010006 0x2442001c01100ae) (w 0xa12008c6cd09be 0x7e1cf83a106de 0x76003801d08f5 0x8e01f8687151d)) (q (w 0x2b82018c26f0d65 0x1063af81df00d6 0x17ca027c7d50385 0xf5402c405786be) (w 0x1be0e381a480cf 0x10e25e80430d8d 0x1912033c0670c99 0x102c038c6a30006))) (q (q (w 0xfb203ac6a7097e 0xcd41fa407d834a 0x1ae442824300d6 0x2060ac815310a1) (w 0x21613d82110295 0x1952046c37701d9 0x401f8b2b002e 0x14540504017885a)) (q (w 0x5c04886b50d62 0x1f0c3634095807e 0x1d0c00b8091012f 0x2763a187fe8137) (w 0xfc04e89d716f9 0x198a050c0950136 0x2ae34d80490b2e 0xb840568073067d)))) (q (q (q (w 0x198a039c6a907aa 0x1aac05580730e1a 0x1632039c0a10d36 0xfdc18183251646) (w 0x23442f80f500ee 0xcc0ae81f706fe 0xfc02482dd0366 0x1afa046c0170d36)) (q (w 0x11e32386c1008e 0x284039808d0836 0x1c2c22d86fc8157 0x23402380ab0cb2) (w 0x11e21680a100e6 0x104c267834f0be5 0x14543f381c504c6 0x26c04a8017013a))) (q (q (w 0x11c01f8425075a 0xc3c184865a80e7 0x24c1c880fd02ba 0x1a6c03982930e1a) (w 0x242168017008e 0x1ce3fb87fe808f 0x1db401980e50f4d 0x5c34d80910092)) (q (w 0x16f2019c20f007e 0x124029c76d00a6 0x284023820f0d36 0x140ec815a811b) (w 0x160b9881b0392 0x1a8c33a80a30a95 0x99400280958d7e 0x12541ea855904ce))))) (q (q (q (q (w 0x1afc24887a7007a 0x1b1c36481310d82 0x1a8c33286c30d96 0x1fdc00b869b0122) (w 0x284039808d007e 0xae403e4005808e 0x12541ea84c908ae 0x1ac435586a903ba)) (q (w 0x146435686b30d6a 0xfc3fb80170122 0x234002841b007b 0x1f602380a100e6) (w 0x1cac0c4826314f5 0x1401e807d011e 0x11c01f8073011a 0x14a432340058142))) (q (q (w 0xfc002803d8c8a 0x10b40504005885a 0x124029803280e7 0x11c10780730d36) (w 0xdc03b85588067 0x12541498391079e 0x1cc04886cb0d92 0x14e00b8047000a)) (q (w 0xdc03ec0771645 0xfc00b82930722 0x16029800500e6 0x1ad4047818905d9) (w 0x2440198053000a 0x10b400b8047007e 0x16004803f007a 0x1ac435484bd0569)))) (q (q (q (w 0xce212803f075a 0x1454383847f0df1 0x10c04b82630ffe 0x24401f83ad0066) (w 0x17c2019c425002e 0x5c01f803314e6 0x11e1a18084806f 0xd4402388ef0025)) (q (w 0xd400540138d36 0x2141a182d1008a 0x1ac438386c70b7a 0x1a6c02480370a2a) (w 0x1a02005c005002e 0x14545a586b10ed6 0x29cc0058097006e 0x5c048803f0066))) (q (q (w 0x244018803e8017 0x10b40054031802e 0x1402880168017 0x56400e83a08067) (w 0xc3c38681f30536 0x69c00b80050d36 0xd6005801d800a 0x5aa01bc20f00f1)) (q (w 0x8ac23d40458abe 0x14c42784007800e 0x134400380a7043a 0x6943c3849302fa) (w 0x179c3ce833d0c46 0x114175834300aa 0x1aa41ea84910cc6 0x24428c86ad0d56))))))) (q (q (q (q (w 0x2c01b820f0d36 0x1e0028017006a 0x4ac3ce8ab90771 0xf5402a80950bd2) (w 0x1b041e986bf0f4e 0xd0c17580910d86 0xd401b8491008a 0x5c34d80050016)) (q (w 0x7443a74047807e 0x67c02a8a0b0bda 0xa3c37d867116b2 0x15418c40518686) (w 0xd0c20480538baa 0x1e1c028407384c6 0x114023807301e6 0xdc3de80070922))) (q (q (w 0x5c34d803514e6 0x10b40058005007e 0x10941d68066800f 0x191c32280170122) (w 0x19a005c0070c9e 0x5c048800b0066 0x1c32786470c8a 0x12400984868017)) (q (w 0x2441c9849300ce 0x193c3238017000a 0x2c32b819f0caa 0x4e0038645007e) (w 0x2c009803700cd 0x191c32280170122 0x191a005c0070c9e 0x1c322800b001e)))) (w 0xd5a003c005002e 0x5c34d04f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,8265069147022619312159),(2,1966287),(3,15034081312),(4,33),(5,9187564039927309656179),(6,596758131813966852598665404530),(7,9187564043215508561952),(8,535991583683076125),(10,9187564045425673248975),(11,2031823),(12,121510666289266),(13,981897975913775135),(14,15772278898),(15,127008291520662),(16,9187564043225844105331),(17,9187564043224971362415),(18,75264524660127114785833074),(19,24181431194046605580967943),(22,616566985868164794353432477710),(23,41377110001514477641525852085900541983),(24,128656752951354),(28,338961285132406628644858098864357812690976),(29,1121528813870252146),(30,131944549711902),(31,46),(32,35969712593148465467744273),(33,8486484119652015661088),(34,9187564044874306650226),(37,53331616178208),(38,8486488624900977680410),(39,1035941172181123102),(41,38884138130475487929340031246308597792),(42,936862535705043083),(43,8892366595151383805968),(44,9187028038443793342496),(45,67078128787503),(46,1121525515335458930),(47,16617317536657175978114537074037358617),(48,66194370734546485818810399),(49,4868288373048882724277751124541487),(50,15100780689),(52,927808601366986799),(53,34156213169738085487206417),(54,36391916775430318547782455485211729951),(55,1360508811590260894380316279002610123709939756),(56,1008919573611102240),(58,123159127212079),(59,1278013),(61,126452830773345),(62,702623668639227936),(63,1121528813802946710),(64,9187564043220945027206),(68,16711999641),(69,15100739608),(71,1080992560945946667),(72,2039931),(73,1695945),(76,2474733779343642716676583592419359),(79,16712073369),(82,5030617004143000521685642484170866),(84,1121528813802946713),(90,4746366128414413941763607793754126),(111,123709018407069),(114,549504033309073455),(130,1121526615115620416),(141,123709890822174),(148,1121528264047313014),(150,549489736033869850),(151,616563661100777467167625453615),(152,128647155802155),(153,69517182640943952485113903),(166,132506252378321),(174,1080993112984207494),(191,1053902789165694990),(192,1121528813870358643),(195,9187564043226247192749),(196,1080983764852793371),(200,127008761061545),(202,85769490800672),(204,1121530463070601422),(206,8301516768362507747342),(208,1116976274834137118),(214,8255332382),(225,8188248174),(230,68010194907118551109353617),(244,1058472921126355058),(252,8633778855112444706863),(258,1040455223813054579),(259,132506251927705),(260,15052993577442018426905),(266,8634004010904221769771),(300,15571148935),(314,136896916078695),(317,136905372541043),(321,123709823811729),(323,132506251952285),(329,1121528264047370354),(332,1468229558448218118),(337,123709890977992),(340,294663885563072229661584252942),(353,75264487703576477149823091),(361,1085493969134690418),(365,65890515934622652018720782),(376,1121523854926643232),(377,1080949682140479536),(382,542281209981985938386473713678),(395,360331405596942367),(399,1035951623313670344),(400,1035941172181123119),(401,644073574545883183),(404,64878904459328),(418,1080977166776803392),(435,2292184661340684502093176129191966),(444,14698569842),(450,63228025987101),(471,1085493969134780530),(472,508942496047554577),(479,1049462423068196978),(489,119851062648859),(502,53332488683552),(505,14698070130),(512,1085491219147604110),(515,123159932805150),(527,15705333875),(529,1080984870673580113),(541,1080977169930641450),(561,13282196222757367775272),(570,1085496168627699915),(584,128656753188978),(590,126458133069938),(596,1085496168627806416),(598,131957100494959),(641,4390617856507155570705),(653,542281209871246917803211751438),(654,132505983885488),(659,136904768725107),(661,126457931768014),(674,15704481907),(682,67077994807356),(683,67077994676284),(700,131951865233469),(707,119857236893723),(708,15089887040847405711394),(715,1794195),(723,3187015),(724,15503794326),(732,1080977167783157775),(744,7342299581281179262993),(749,1062974317032202355),(751,10134569024),(760,16711073902),(815,1121528814205984976),(817,80273610948666),(819,16710967353),(845,1695879),(848,8855364976076042657834),(866,1121528813870293106),(898,14698463346),(902,1204338),(905,508963937866612783),(909,508963937799503889),(910,14697947250),(918,113257348980766),(922,292764765259038737),(923,292764765259030545),(925,136354877857907),(928,131956832059503),(935,4058499894839557218321),(952,62129588273200),(956,1121528813870276723),(958,508942495779250208),(969,292766415130460189),(974,53332421509152),(979,80273610948672),(1001,1013431426018943090),(1002,126457662529566),(1004,1007646),(1007,113257147269167),(1027,481917598876016666),(1043,71335294236771963762073626),(1108,129208119345182),(1111,129200737411102),(1117,85768417288256),(1129,1121528813870252208),(1137,3947959051882494025745),(1140,508960090381475872),(1143,292766414526480401),(1147,113259361722383),(1179,508960090113040416),(1180,8301940166106612375610),(1199,4058644027621698166801),(1202,35738087718944),(1205,15101173963),(1222,131951865233435),(1228,113253993013263),(1283,136904768807138),(1284,1058466873409249419),(1287,1892487),(1326,10133684248),(1333,127001244287006),(1341,481918149437243418),(1350,131951059410991),(1360,4464648044775266025504),(1364,35738087784480),(1376,101709188136992),(1389,995357646566055968),(1401,126457662529583),(1407,131955220668463),(1412,136905372786872),(1425,508942496047685664),(1429,136354877857822),(1439,15704481822),(1448,14630739998),(1470,1080990362393010288),(1480,355820107844632593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9d2009c08703d9 0xfc00b86b1097a 0xf3c02c83288067 0x10c1a680910826) (w 0x5c00280070016 0x18d201ac03f0066 0x1be413d801101be 0xd3401980350a2a)) (q (w 0x5c00280070016 0x100400984168017 0x11d4254841f0322 0x11940c3801511a6) (w 0x1c1a680170016 0x74018400b800a 0x140c2f340138016 0x37c331807700aa))) (q (q (w 0x4c24880450126 0x741a6869b0d46 0xfc0058007002e 0xc8c0294013800a) (w 0x147403b840103a2 0x11404980df12d6 0x7400984910826 0xd3400b803f0d36)) (q (w 0x2e0058005000e 0x2c20980930235 0x240038005069a 0x1e38e8b50800b) (w 0x2822005c00500d1 0x22ec474401395b6 0x1b04365815d0026 0x1454363837b141e)))) (q (q (q (w 0x1e7435f851b0016 0x1af436083451332 0xfc03a854915fe 0x7741b3400b800a) (w 0x193c32583310027 0x2c00ac0030cb2 0x2e002803f15fe 0x1afc00bc37905f9)) (q (w 0x1b041a289990f3a 0xfc57f86cb0d7a 0x2bfc00a800b000a 0x1af2005c005007e) (w 0x155200ac00505b6 0x762c484fd04ca 0x182400e804b0411 0x7640ea8937013e))) (q (q (w 0x434584950ee2 0x1af436086c9068a 0x199436186cb0c8e 0x2c25680710a8a) (w 0x4c01f401d800a 0x192c32c864f0662 0x2c256801d0006 0x5c00a4013800a)) (q (w 0x1b0436483451332 0x12b400186cb0d7a 0xfc00980050016 0x1c4a005c03f007a) (w 0x1a9a009c77d0cce 0x4a200ac005042a 0x1942f94017800a 0x4413186350762))))) (q (q (q (q (w 0xa4c00c8282803b 0x19640d680e48063 0xfc000873b0c8e 0x4a00bc0170067) (w 0x4bc20981dd0656 0x5c28a8b7d0d8e 0x5e01f800b0066 0xce01f80010079)) (q (w 0x143a080358be2 0xf60008b2a806f 0x3dc1e780770aad 0x14ac2ef84f90826) (w 0xde41f980610332 0x158c00286470d7a 0xcd40314043807a 0x1ad435386b10bce))) (q (q (w 0x11601f80050e82 0x158c0328a8d12ca 0xfc00b80370086 0x11e00580050e82) (w 0xc7c20c89390e09 0x1ac402280990656 0x158c35a86450d4e 0xfc00b80370086)) (q (w 0x12600580050e82 0x5c2bc898d0099 0x10c03e8049008e 0x1d0401f8017006e) (w 0x5e023800b000a 0x145401880410bd1 0x2c36586bd0d8e 0x5c01f80050e82)))) (q (q (q (w 0x1be2020c037007a 0x14545be86b1003a 0xc4022401d8016 0x158c00b800b000a) (w 0x1160208037007a 0x7400580050061 0x5c01b803d0082 0x744b28044808f)) (q (w 0x2a3400b80370082 0xaa200ec03f008e 0x64018842311ee 0x195432c851503ba) (w 0xdc01e8041003a 0x143a0800b002e 0x22a459f4017807e 0x1ac359401d835a))) (q (q (w 0x2bfc01a40318bce 0x104a01ac005007e 0x16a400f82a306aa 0xb8c03b8826803f) (w 0x18a407585970f4e 0x1afa01bc6a30c8e 0x158c08280370022 0x19431486a3141e)) (q (w 0x4440386c88023 0x1a8c323862901d6 0x734209401180ca 0x89429d846b0546) (w 0x7e0328597003e 0x5c00880650329 0x2c0198035007e 0x169c14c895e8023)))))) (q (q (q (q (q (w 0xac01484630b7e 0xcd404180270e36 0x1432386bd0bd2 0xa61028a08804f) (w 0xae20c82c3082d 0x283c2cb802902b9 0x4a014c0170016 0xac0a182050846)) (q (w 0x4454688f7004e 0x10e400280890116 0x146401a8569002e 0x46005803f0066) (w 0x7e2009c05d03d1 0xd42b180771646 0xcc01f80110026 0x2c032800b002e))) (q (q (w 0x1409886a0804f 0x543a785ea8057 0x15a44b28031000a 0x2a3447b802b02fe) (w 0xd42b48005004e 0xcc01f80110026 0x1afa008c00b002e 0x1a8c3238999016a)) (q (w 0x2a341794015800a 0x5c005801f0052 0x7e008803f0066 0x1944c6857904ad) (w 0xd435a85630016 0xfc008801f011e 0xfc00f808f0876 0x263200fc0050022)))) (q (q (q (w 0x2e4453d85f700ca 0x4c047872b04c6 0xcc00b800b003e 0xfc37686b50d96) (w 0x18e2009c0050022 0x7a435a8065070a 0x1bb40c4819d0e56 0x1bf4002803f0b72)) (q (w 0x5c00580110cb2 0x2a344b2400b8026 0x1b2c35a803f0016 0x13a005c0090022) (w 0x1f640028001007a 0xde405240118002 0x98c55083cf080e 0x191c322865d0386))) (q (q (w 0x22bc00280010e5a 0xa1c32e80138a22 0x192c01f84bf0386 0x2c008801d000a) (w 0x5e0088a0f0002 0x192c25f80130385 0xfc32e801d000a 0x400b813f0022)) (q (w 0x1a009c011141e 0x193c03d81c3035a 0x143ea803d0cba 0x68439a40078002) (w 0x2c01f8007040e 0x400985e10c8e 0x14444718a6a800f 0x74322865d0386))))) (q (q (q (q (w 0x1432584bf000e 0x4c2f08647007e 0x6843c940078002 0x402d864a8027) (w 0xfcc2c34017800a 0x29ac064819f04ae 0x98432e80170a22 0x7432286470c42)) (q (w 0xfc00880130002 0x191c32280070c42 0xa000c0090002 0x92c03f4003800a) (w 0x2c12580a8800f 0x1457985f08023 0x2009c001007e 0x11bc29340118022))) (q (q (w 0x14209831f0fa6 0x1419040178016 0x1e9c2ef806c803b 0x1b2200fc37901ee) (w 0x18a407c8807001a 0x1a8c03080e9003e 0x1454386849d0d7a 0x2c3638091003a)) (q (w 0x1401f8af30006 0xe9c037400d8002 0xfb4096832d065e 0x1afc09983d50f3a) (w 0x7428a800d07a6 0x24428c800b0986 0x1b0435e86c30d46 0xc36380110c12)))) (q (q (q (w 0x4002803f15e6 0xc7c4778056801b 0x145436386b104f6 0x10a008c00b000a) (w 0xefc03b853b1582 0xb4c1d780170032 0x2c00080130022 0x34002803f15e6)) (q (w 0x143ea85f0801b 0x17fc52e80068023 0x17c0e98964800f 0x194431f8aa90472) (w 0x192c32386450c9e 0x3401f8007000a 0x42003c00b0002 0xbc2008c6550a2a))) (q (q (w 0x441d783bf04c6 0x19140058005000e 0x1e000800d0c8e 0x8404085db140d) (w 0xcac3ce86bf0b2e 0x119408282590cbe 0x4c4016400d8016 0x26643ef800d083e)) (q (w 0x1c01f800b0d82 0x1b8a006c0050002 0xc00d84bf0072 0x1401f8075001a) (w 0x3600580070002 0x2c00280250029 0x1af4360802f0872 0x3401f80230006))))))) (q (q (q (w 0x1c000800b000a 0xe6c2e885e88007 0x104c3bc832b06be 0x1af400580030302) (w 0x1c01f80050fbe 0xc5c2f5400d8002 0x8cc1cd82970e6e 0x2c243bc832b06be)) (q (w 0xfc00281810826 0x2c00080070006 0x53401d4005801a 0x400180050d8a) (w 0x2a001c00b000e 0x19140008007001e 0x480030c8e 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h62 h91 h95 h97 h107 h108 h126 h143
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1299 18),(R u63 Z2398 63),Z3920⟩,⟨(R Z377 u136 136),(R u34 (R u1 Z1666 1) 34),(R Z2724 u181 181),Z4011⟩,⟨(R Z694 u142 142),(R u98 Z1938 98),(R u62 Z2978 62),Z4131⟩,⟨(R u18 Z972 18),(R Z2115 u97 97),(R u63 Z3273 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1370 91),Z2525,(R Z3940 u79 79)⟩,⟨(R u1 Z424 1),(R u107 Z1781 107),Z2782,(R Z4032 u87 87)⟩,⟨Z781,(R (R Z2005 u111 111) u119 119),Z3080,Z4150⟩,⟨Z1046,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3582,Z1046⟩⟩,⟨⟨(R u65 Z221 65),(R Z1418 u27 27),(R Z2615 u179 179),(R Z3962 u79 79)⟩,⟨Z512,(R u98 Z1841 98),Z2829,(R Z4070 u96 96)⟩,⟨Z821,Z2039,(R u63 (R u62 Z3127 62) 63),Z821⟩,⟨(R u82 Z1120 82),Z2311,Z3794,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1503,Z2670,(R Z3985 u93 93)⟩,⟨(R Z613 u108 108),Z1894,Z2922,Z4104⟩,⟨(R u82 Z906 82),Z2058,(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1197,Z2356,(R Z3897 u79 79),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),(R Z2456 u176 176),(R Z3925 u96 96)⟩,⟨Z391,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),(R (R Z4018 u87 87) u93 93)⟩,⟨Z712,(R u98 Z1948 98),Z3001,Z4136⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3328,(R u82 Z998 82)⟩⟩,⟨⟨Z158,(R u95 (R u91 Z1378 91) 95),(R u34 (R u18 Z2551 18) 34),(R Z3946 u96 96)⟩,⟨(R u65 Z443 65),(R u107 Z1792 107),(R Z2804 u126 126),(R Z4055 u93 93)⟩,⟨Z785,(R (R Z2010 u111 111) u119 119),(R Z3092 u188 188),Z4156⟩,⟨(R u18 Z1081 18),Z2240,Z3635,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u91 Z1429 91),Z2636,(R Z3967 u79 79)⟩,⟨(R u107 (R u91 Z548 91) 107),Z1866,(R Z2881 u184 184),(R Z4074 u96 96)⟩,⟨Z830,Z2043,(R u63 Z3137 63),Z830⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2325 u111 111) u125 125),Z3816,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z309,(R u62 Z1510 62),Z2680,Z3991⟩,⟨Z618,(R Z1903 u97 97),Z2946,Z4108⟩,⟨(R u82 Z912 82),Z2064,(R u63 Z3241 63),(R u82 Z912 82)⟩,⟨Z1224,Z2364,(R Z3903 u96 96),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),Z2476,Z3931⟩,⟨Z399,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),(R Z4024 u87 87)⟩,⟨Z720,(R Z1979 u167 167),(R u63 Z3019 63),Z4141⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3491,(R u82 Z1009 82)⟩⟩,⟨⟨Z176,(R (R u91 Z1391 91) u123 123),(R u98 (R u82 Z2577 82) 98),Z3952⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),(R u63 Z2814 63),(R Z4059 u93 93)⟩,⟨Z791,Z2019,Z3112,Z4162⟩,⟨(R u18 Z1089 18),(R Z2247 u43 43),Z3642,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,(R (R Z2646 u119 119) u123 123),(R Z3973 u79 79)⟩,⟨Z585,Z1880,(R (R Z2906 u119 119) u128 128),Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),Z2047,(R u62 Z3185 62),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2330,Z3854,Z1182⟩⟩,⟨⟨Z320,(R u62 Z1516 62),Z2691,Z3998⟩,⟨Z631,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨Z924,(R u107 Z2093 107),(R u63 (R u62 Z3265 62) 63),Z924⟩,⟨Z1242,(R Z2378 u126 126),Z3911,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3935⟩,⟨Z403,(R Z1770 u43 43),(R u62 Z2761 62),(R Z4028 u87 87)⟩,⟨Z777,(R Z1984 u167 167),Z3071,Z4146⟩,⟨Z1021,(R u107 Z2211 107),Z3500,Z1021⟩⟩,⟨⟨(R Z190 u66 66),Z1411,Z2594,Z3957⟩,⟨Z486,(R u98 Z1828 98),(R u63 Z2821 63),(R Z4063 u93 93)⟩,⟨Z797,Z2026,(R (R Z3121 u108 108) u123 123),Z797⟩,⟨(R u82 Z1109 82),(R Z2299 u173 173),Z3729,(R u82 Z1109 82)⟩⟩,⟨⟨Z276,(R (R Z1473 u31 31) u157 157),Z2654,(R Z3977 u79 79)⟩,⟨Z593,Z1887,(R (R Z2910 u119 119) u128 128),Z4093⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,(R (R u62 Z3201 62) u190 190),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,(R u62 Z2339 62),Z3866,Z1189⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z1629 u31 31) u160 160),Z2700,Z4006⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1924 34),Z2965,Z4127⟩,⟨Z953,(R u107 Z2102 107),(R u63 Z3269 63),Z953⟩,⟨(R Z1286 u93 93),(R u63 Z2385 63),Z3915,(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1302 18),(R u63 Z2402 63),Z3921⟩,⟨(R Z378 u136 136),(R u34 (R u1 Z1668 1) 34),(R Z2726 u181 181),Z4012⟩,⟨(R Z695 u142 142),(R u98 Z1942 98),Z2989,Z4133⟩,⟨(R u18 Z981 18),Z2117,(R u63 Z3274 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u95 (R u91 Z1372 91) 95),(R Z2537 u97 97),Z3942⟩,⟨(R u1 Z426 1),(R u107 Z1789 107),Z2783,(R (R Z4050 u93 93) u96 96)⟩,⟨Z782,(R Z2006 u111 111),Z3081,Z4153⟩,⟨Z1048,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3585,Z1048⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1423 91),(R Z2616 u179 179),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u91 Z541 91),(R Z1850 u108 108),Z2859,(R Z4071 u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z2040,(R u63 (R u62 Z3128 62) 63),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),Z2320,Z3799,(R u82 Z1121 82)⟩⟩,⟨⟨Z300,(R u62 Z1504 62),Z2671,(R Z3986 u93 93)⟩,⟨(R Z614 u108 108),Z1898,Z2928,Z4105⟩,⟨(R u82 Z907 82),Z2059,(R u63 Z3237 63),(R u82 Z907 82)⟩,⟨Z1199,Z2357,Z3899,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),(R Z2458 u176 176),Z3926⟩,⟨Z393,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),(R (R Z4019 u87 87) u96 96)⟩,⟨Z715,Z1955,Z3007,Z4137⟩,⟨(R u82 Z1000 82),(R u34 Z2132 34),Z3357,(R u82 Z1000 82)⟩⟩,⟨⟨Z159,(R u95 (R u91 Z1379 91) 95),(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨(R u65 Z446 65),(R Z1795 u97 97),(R Z2805 u126 126),(R Z4056 u93 93)⟩,⟨Z786,Z2011,(R Z3093 u188 188),Z4158⟩,⟨(R u18 Z1083 18),Z2241,Z3637,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1430 91),(R (R Z2641 u119 119) u123 123),(R Z3969 u79 79)⟩,⟨(R u107 (R u91 Z554 91) 107),Z1874,(R Z2883 u184 184),(R Z4075 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2044,(R u63 Z3138 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2326 u111 111) u125 125),Z3820,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z310,(R u62 Z1513 62),Z2681,Z3993⟩,⟨Z621,Z1905,Z2947,Z4109⟩,⟨(R u82 Z914 82),Z2070,(R u63 Z3242 63),(R u82 Z914 82)⟩,⟨Z1227,Z2368,Z3906,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1325 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3932⟩,⟨Z400,(R u98 Z1742 98),Z2753,(R Z4025 u87 87)⟩,⟨Z721,(R Z1980 u167 167),(R u63 Z3023 63),Z4142⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3493,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,Z1394,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),(R u63 Z2815 63),(R Z4060 u93 93)⟩,⟨Z793,Z2020,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4163⟩,⟨(R u18 Z1093 18),Z2276,Z3661,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u157 157),Z2647,(R Z3974 u79 79)⟩,⟨(R Z587 u140 140),Z1881,(R (R Z2907 u119 119) u128 128),Z4083⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,(R (R u62 Z3198 62) u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1184,Z2331,Z3855,Z1184⟩⟩,⟨⟨Z330,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2696,Z4000⟩,⟨Z634,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z4124⟩,⟨Z936,(R u107 Z2094 107),(R u63 (R u62 Z3266 62) 63),Z936⟩,⟨(R Z1259 u27 27),(R Z2379 u126 126),Z3912,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),Z2488,Z3936⟩,⟨Z404,(R u107 Z1777 107),(R u62 Z2767 62),(R Z4029 u87 87)⟩,⟨Z778,Z1985,Z3074,Z4147⟩,⟨Z1023,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3517,Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1412,Z2596,Z3958⟩,⟨Z497,(R u98 Z1829 98),(R u63 Z2823 63),(R Z4065 u96 96)⟩,⟨Z814,Z2028,(R (R (R Z3122 u108 108) u123 123) u128 128),Z814⟩,⟨(R u82 Z1113 82),(R Z2300 u173 173),Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨Z277,Z1500,Z2655,(R Z3978 u79 79)⟩,⟨Z597,Z1888,(R Z2911 u128 128),Z4095⟩,⟨(R u18 (R Z900 u2 2) 18),Z2055,(R u63 Z3232 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u62 Z2341 62),Z3868,Z1190⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z1630 u31 31) u160 160),Z2710,Z4008⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1932 98),(R u62 Z2966 62),Z4128⟩,⟨(R u91 Z963 91),(R u107 Z2103 107),(R u63 Z3270 63),(R u91 Z963 91)⟩,⟨Z1288,(R u63 Z2390 63),Z3916,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),Z2435,(R Z3922 u87 87)⟩,⟨Z384,(R u34 (R u1 Z1669 1) 34),Z2732,Z4013⟩,⟨Z699,(R u98 Z1943 98),Z2994,Z4134⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),Z3317,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 (R u91 Z1373 91) 95),(R Z2538 u97 97),(R Z3943 u87 87)⟩,⟨(R u65 Z437 65),(R u107 Z1790 107),Z2789,(R Z4051 u93 93)⟩,⟨Z783,(R (R Z2008 u111 111) u119 119),Z3087,Z4154⟩,⟨Z1059,Z2235,Z3632,Z1059⟩⟩,⟨⟨(R u65 Z226 65),(R u91 Z1424 91),Z2623,(R (R Z3965 u79 79) u93 93)⟩,⟨(R u107 Z542 107),Z1852,Z2869,(R Z4072 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),Z2041,(R u63 Z3135 63),(R (R Z826 u79 79) u96 96)⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),Z3800,Z1130⟩⟩,⟨⟨Z307,(R u62 Z1507 62),Z2678,(R Z3987 u96 96)⟩,⟨(R Z615 u108 108),(R Z1900 u97 97),(R Z2933 u185 185),Z4106⟩,⟨(R u82 Z909 82),Z2060,(R u63 Z3238 63),(R u82 Z909 82)⟩,⟨Z1200,Z2359,(R Z3900 u87 87),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),(R Z2459 u176 176),Z3928⟩,⟨Z395,(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),(R Z4020 u87 87)⟩,⟨Z718,Z1958,(R Z3016 u126 126),Z4138⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3488,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u91 Z1381 91),(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨(R u65 Z447 65),Z1799,(R u63 Z2808 63),(R Z4057 u93 93)⟩,⟨Z787,Z2013,(R Z3094 u188 188),Z4159⟩,⟨(R u18 Z1087 18),Z2242,Z3639,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1436,(R (R Z2642 u119 119) u123 123),(R Z3971 u79 79)⟩,⟨(R u107 (R u91 Z558 91) 107),Z1875,(R Z2884 u184 184),(R Z4076 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2045,(R u63 Z3139 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2328 u111 111) u125 125),Z3823,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z314,Z1514,Z2682,Z3994⟩,⟨Z622,(R u34 Z1906 34),Z2948,Z4110⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2088 u43 43),(R u63 Z3244 63),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2370,Z3908,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),(R (R Z2483 u108 108) u111 111),Z3933⟩,⟨Z401,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2755 62),(R Z4026 u87 87)⟩,⟨Z722,(R Z1982 u167 167),(R u63 Z3029 63),Z4144⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3495,(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1406,(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨Z455,(R u34 Z1813 34),(R u63 Z2817 63),(R Z4061 u93 93)⟩,⟨Z794,Z2021,(R (R Z3119 u123 123) u128 128),Z4165⟩,⟨(R u18 Z1094 18),Z2284,Z3697,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,(R (R Z1470 u31 31) u157 157),Z2652,(R Z3975 u79 79)⟩,⟨(R Z588 u140 140),Z1882,(R Z2908 u119 119),Z4085⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,(R (R u62 Z3199 62) u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1186,(R u62 Z2332 62),Z3856,Z1186⟩⟩,⟨⟨Z333,Z1617,Z2697,Z4004⟩,⟨Z651,(R u34 Z1918 34),(R Z2962 u123 123),Z4125⟩,⟨(R Z941 u27 27),Z2096,(R u63 (R u62 Z3267 62) 63),(R Z941 u27 27)⟩,⟨(R u91 Z1265 91),(R Z2380 u126 126),Z3913,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u95 (R u91 Z1368 91) 95),Z2499,Z3937⟩,⟨Z405,Z1778,(R u62 Z2768 62),(R Z4030 u87 87)⟩,⟨Z779,Z1991,Z3075,Z4148⟩,⟨Z1027,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3521,Z1027⟩⟩,⟨⟨Z194,Z1413,Z2603,Z3959⟩,⟨Z498,(R u98 Z1837 98),(R u63 Z2824 63),(R Z4067 u96 96)⟩,⟨Z816,Z2029,(R u63 (R u62 Z3125 62) 63),Z816⟩,⟨(R u82 Z1115 82),(R Z2302 u173 173),Z3767,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,Z1501,Z2656,(R Z3979 u79 79)⟩,⟨Z599,Z1892,Z2912,Z4097⟩,⟨(R u82 Z902 82),Z2056,(R u63 Z3233 63),(R u82 Z902 82)⟩,⟨Z1191,(R u62 Z2343 62),Z3895,Z1191⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z1631 u31 31) u160 160),(R Z2721 u181 181),Z4009⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1936 98),(R u62 Z2972 62),Z4129⟩,⟨(R Z966 u87 87),(R u107 Z2106 107),(R u63 Z3271 63),(R Z966 u87 87)⟩,⟨(R u18 Z1290 18),(R u63 Z2392 63),Z3918,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1305 18),Z2448,(R Z3924 u93 93)⟩,⟨Z387,(R u34 (R Z1729 u2 2) 34),Z2733,Z4014⟩,⟨Z701,(R u98 Z1944 98),Z2995,Z4135⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3325,(R u18 Z985 18)⟩⟩,⟨⟨Z146,(R u91 Z1375 91),(R Z2539 u97 97),(R Z3945 u93 93)⟩,⟨(R u65 Z440 65),Z1791,Z2795,(R Z4053 u93 93)⟩,⟨Z784,(R (R Z2009 u111 111) u119 119),Z3091,Z4155⟩,⟨(R (R Z1070 u87 87) u93 93),Z2236,Z3633,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u91 Z1428 91),Z2630,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u107 Z547 107),Z1854,(R Z2880 u184 184),(R Z4073 u96 96)⟩,⟨(R (R Z828 u79 79) u96 96),Z2042,(R u63 Z3136 63),(R (R Z828 u79 79) u96 96)⟩,⟨Z1133,(R Z2324 u111 111),Z3813,Z1133⟩⟩,⟨⟨Z308,(R u62 Z1509 62),Z2679,(R Z3988 u96 96)⟩,⟨(R Z616 u108 108),(R Z1901 u97 97),(R Z2934 u185 185),Z4107⟩,⟨(R u82 Z910 82),Z2063,(R u63 Z3239 63),(R u82 Z910 82)⟩,⟨Z1202,Z2362,(R Z3902 u93 93),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),(R Z2460 u176 176),Z3930⟩,⟨Z398,(R u98 Z1739 98),(R Z2751 u125 125),(R Z4022 u87 87)⟩,⟨Z719,Z1961,(R Z3017 u126 126),Z4139⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3489,(R u82 Z1008 82)⟩⟩,⟨⟨Z172,(R u95 (R u91 Z1384 91) 95),(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨(R u65 Z449 65),(R u34 Z1801 34),(R u63 Z2811 63),(R Z4058 u93 93)⟩,⟨Z789,Z2016,(R Z3096 u188 188),Z4160⟩,⟨(R u18 Z1088 18),Z2243,Z3641,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1440,(R (R Z2645 u119 119) u123 123),(R Z3972 u79 79)⟩,⟨Z565,Z1877,Z2897,(R Z4077 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2046,(R u63 Z3140 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2329,Z3848,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z317,(R u62 Z1515 62),Z2690,Z3997⟩,⟨Z628,(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4111⟩,⟨Z917,(R u107 Z2091 107),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z917⟩,⟨Z1235,(R Z2376 u126 126),Z3909,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3934⟩,⟨Z402,Z1746,Z2757,(R Z4027 u87 87)⟩,⟨Z723,(R Z1983 u167 167),(R (R Z3042 u27 27) u43 43),Z4145⟩,⟨(R u82 Z1012 82),(R Z2166 u108 108),Z3496,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1407,(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨Z463,(R u98 Z1826 98),(R u63 Z2820 63),(R Z4062 u93 93)⟩,⟨Z796,Z2025,(R (R (R Z3120 u108 108) u123 123) u128 128),Z796⟩,⟨(R u82 Z1103 82),(R Z2297 u173 173),Z3703,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R (R Z1471 u31 31) u157 157),Z2653,(R Z3976 u79 79)⟩,⟨(R Z590 u140 140),Z1886,(R (R Z2909 u119 119) u128 128),Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,(R (R u62 Z3200 62) u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1187,Z2333,Z3857,Z1187⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1628 u31 31) u160 160),Z2699,Z4005⟩,⟨Z653,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z4126⟩,⟨(R u91 Z952 91),Z2100,(R u63 (R u62 Z3268 62) 63),(R u91 Z952 91)⟩,⟨(R u91 Z1277 91),(R Z2381 u126 126),Z3914,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u91 Z1369 91),Z2511,Z3938⟩,⟨(R u1 Z423 1),(R u107 Z1780 107),Z2776,(R Z4031 u87 87)⟩,⟨Z780,Z1997,Z3079,Z4149⟩,⟨Z1038,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3553,Z1038⟩⟩,⟨⟨(R u1 Z213 1),(R Z1415 u27 27),Z2614,(R Z3961 u79 79)⟩,⟨(R Z510 u66 66),(R u98 Z1838 98),(R u63 Z2826 63),(R Z4069 u96 96)⟩,⟨Z818,Z2031,(R u63 (R u62 Z3126 62) 63),Z818⟩,⟨(R u82 Z1119 82),Z2307,Z3793,(R u82 Z1119 82)⟩⟩,⟨⟨Z288,Z1502,Z2665,(R Z3982 u87 87)⟩,⟨Z608,Z1893,Z2916,Z4099⟩,⟨(R u82 Z903 82),Z2057,(R u63 Z3234 63),(R u82 Z903 82)⟩,⟨Z1192,(R u62 Z2345 62),Z3896,Z1192⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1663 1) 34),(R Z2722 u181 181),Z4010⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1937 98),(R u62 Z2977 62),Z4130⟩,⟨(R u18 Z971 18),Z2109,(R u63 Z3272 63),(R u18 Z971 18)⟩,⟨(R u18 Z1293 18),(R u63 Z2396 63),(R Z3919 u79 79),(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
