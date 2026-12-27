import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825639475) (lf 68726792478797) (lf 15704342563)) (node (lf 97317584773263) (lf 680003) (lf 66528440393785) (lf 128656685744206)) (node (lf 119857237680266) (lf 15101206673) (lf 3227941) (lf 119857237680266)) (node (lf 3288670247) (lf 16913219740) (lf 113259898847256) (lf 3288670247))) (node (node (lf 10134610055) (lf 1466519) (lf 7449960527) (lf 15033172014)) (node (lf 12013723795) (lf 1712327) (lf 8389615675) (lf 126458467762266)) (node (lf 53328528793629) (lf 1089990970954113170) (lf 3162443) (lf 53328528793629)) (node (lf 32438747488267) (lf 4722803383716452892704) (lf 10469507100) (lf 32438747488267))) (node (node (lf 2885804043) (lf 136901614182553) (lf 4501537042520552914994) (lf 15704342586)) (node (lf 10256777027746147745798) (lf 129206509461643) (lf 1056891) (lf 16241279077)) (node (lf 88521223381137) (lf 4353854988144777674774) (lf 3211639) (lf 88521223381137)) (node (lf 12685025453) (lf 4353927054535982596166) (lf 475166) (lf 12685025453))) (node (node (lf 25840603766799) (lf 68723570860085) (lf 139104933028083) (lf 16912449600)) (node (lf 828746454143238280) (lf 114363102445710) (lf 8658034753) (lf 138554706460786)) (node (lf 1384611) (lf 12691900407449987481624) (lf 119856431841296) (lf 1384611)) (node (lf 62126769446959) (lf 16712016041) (lf 475171) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 7852236853) (lf 110016824881924623227781164) (lf 16241279011)) (node (lf 7674638256168252850312) (lf 56630687948871) (lf 4722911483303528562744) (lf 138552290541646)) (node (lf 12684861589) (lf 63228026216531) (lf 3211559) (lf 12684861589)) (node (lf 12416524455) (lf 6510338127) (lf 10201374744) (lf 12416524455))) (node (node (lf 13355901063) (lf 1515577) (lf 7449731119) (lf 16107044910)) (node (lf 14161436819) (lf 1712265) (lf 8255266907) (lf 136354072559706)) (node (lf 35736342749201) (lf 1761367) (lf 3277139) (lf 35736342749201)) (node (lf 129204227498123) (lf 63229100089443) (lf 119857237147676) (lf 129204227498123))) (node (node (lf 5033517067) (lf 67624059232299) (lf 134706483585203) (lf 16912449594)) (node (lf 118207768879239) (lf 128657491845258) (lf 1007727) (lf 131956831289446)) (node (lf 88521156264080) (lf 118211594469526) (lf 3219847) (lf 88521156264080)) (node (lf 15906218125) (lf 127558852591782) (lf 14362001438) (lf 15906218125))) (node (node (lf 43433863536651) (lf 35738221912093) (lf 136355885498548) (lf 15033172035)) (node (lf 17044376608787) (lf 62128917192783) (lf 3162371) (lf 17044376608787)) (node (lf 1482921) (lf 549490837693218842) (lf 131951059927056) (lf 1482921)) (node (lf 132503030833297) (lf 4501501009324950700074) (lf 1335363) (lf 132503030833297)))) (node (node (node (lf 89070240874630) (lf 16443187381) (lf 139104396091565) (lf 16912449571)) (node (lf 1812127763) (lf 13893165191) (lf 16712106216) (lf 126458199326806)) (node (lf 423355959239458838) (lf 102158438020455122562727954) (lf 3309875) (lf 423355959239458838)) (node (lf 11879653513) (lf 6376087583) (lf 133051108442136) (lf 11879653513))) (node (node (lf 84122371432583) (lf 66524816023593) (lf 132506990739632) (lf 524346)) (node (lf 98966516703378) (lf 50033081294923) (lf 2072701) (lf 128657893703776)) (node (lf 35736342732825) (lf 65426915254343) (lf 3318163) (lf 35736342732825)) (node (lf 3288703019) (lf 128658297348258) (lf 128653330300956) (lf 3288703019))) (node (node (lf 13624270987) (lf 549472143847866394) (lf 134156727763122) (lf 14630469696)) (node (lf 963853893275631750) (lf 4058707078566841499718) (lf 909407) (lf 131957099724906)) (node (lf 352291) (lf 53332287348821) (lf 9663922192) (lf 352291)) (node (lf 495422350444281870) (lf 136905372803303) (lf 15435874334) (lf 495422350444281870))) (node (node (lf 113809185431691) (lf 35738222010401) (lf 8121147495) (lf 16241279043)) (node (lf 50031738724379) (lf 62128917192721) (lf 3293443) (lf 50031738724379)) (node (lf 56628003282983) (lf 120410684874907) (lf 85772107743256) (lf 56628003282983)) (node (lf 131953274978448) (lf 129758144512170) (lf 14362632278) (lf 131953274978448)))) (node (node (node (lf 4764852231) (lf 12416606359) (lf 7584211047) (lf 548910)) (node (lf 5570256915) (lf 127008023109831) (lf 136905574121656) (lf 136353804124246)) (node (lf 1318945) (lf 133605361344659) (lf 3260741) (lf 1318945)) (node (lf 8560118009301034123400) (lf 1843297) (lf 10469269532) (lf 8560118009301034123400))) (node (node (lf 10268844169) (lf 12416524441) (lf 1085497268139327664) (lf 14630469690)) (node (lf 47830836387863) (lf 99740291179273090748661770) (lf 576529479968325692) (lf 138553498501216)) (node (lf 35736342700049) (lf 65426781003799) (lf 3244397) (lf 35736342700049)) (node (lf 11879686315) (lf 893029) (lf 138548935098396) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 35738222026805) (lf 68727597867123) (lf 15704342592)) (node (lf 101715631349897) (lf 113813078204559) (lf 8658067553) (lf 133057014022256)) (node (lf 1400995) (lf 66526963769429) (lf 9664200720) (lf 1400995)) (node (lf 35737416622125) (lf 136904835915945) (lf 16643981342) (lf 35737416622125))) (node (node (lf 113259295359110) (lf 576496490458251296) (lf 7986798679) (lf 119860592590926)) (node (lf 50031738740763) (lf 132506252353743) (lf 3162391) (lf 50031738740763)) (node (lf 15503532199) (lf 16980336797) (lf 10200924184) (lf 15503532199)) (node (lf 16308936883) (lf 1941613) (lf 15033720928) (lf 16308936883))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094074931) (lf 68727060930637) (lf 15704809578)) (node (lf 7674566190327676371080) (lf 811075) (lf 66528440164409) (lf 131955220676686)) (node (lf 119857170497674) (lf 16174948497) (lf 3309861) (lf 119857170497674)) (node (lf 3825541159) (lf 16913268892) (lf 117657945423896) (lf 3825541159))) (node (node (lf 11208351879) (lf 12013854871) (lf 7449960495) (lf 827438)) (node (lf 14161207443) (lf 1908935) (lf 8255332459) (lf 128657491050586)) (node (lf 18144022437905) (lf 5973385299) (lf 3244363) (lf 18144022437905)) (node (lf 58827831894059) (lf 15101206689) (lf 10469531676) (lf 58827831894059))) (node (node (lf 5033287691) (lf 1116994424494424216) (lf 4501537041969656250418) (lf 16107044922)) (node (lf 10268893331) (lf 129207314768011) (lf 1056887) (lf 16643981413)) (node (lf 123705863938201) (lf 4353854987594686316566) (lf 3252619) (lf 123705863938201)) (node (lf 15906250925) (lf 128108608643271) (lf 524318) (lf 15906250925))) (node (node (lf 43432789811215) (lf 68723570860077) (lf 136905641320629) (lf 13825065027)) (node (lf 828750302635278472) (lf 113813011087502) (lf 8657969249) (lf 138555109113976)) (node (lf 1417379) (lf 1794139) (lf 123154966773776) (lf 1417379)) (node (lf 62125695688721) (lf 1117024664621465768) (lf 1335354) (lf 62125695688721)))) (node (node (node (lf 1204363) (lf 16443154611) (lf 139104396091627) (lf 16241680498)) (node (lf 7674638256168252833928) (lf 12027736546106338197510) (lf 4722911483303528431672) (lf 119861129461846)) (node (lf 6936696433977169445004) (lf 63228026183699) (lf 3309863) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 6510338079) (lf 126454038577176) (lf 11342766217))) (node (node (lf 13356032135) (lf 35737953542169) (lf 1974385) (lf 16241279022)) (node (lf 7748434236364146507923) (lf 1908873) (lf 8255266875) (lf 138553095848026)) (node (lf 53328528793617) (lf 48934106587207) (lf 3342675) (lf 53328528793617)) (node (lf 94569476931722) (lf 106994141352965631956762658) (lf 123155772080156) (lf 94569476931722))) (node (node (lf 11476770955) (lf 67624059232283) (lf 133605898215603) (lf 548928)) (node (lf 14429659287) (lf 5436448843) (lf 1007711) (lf 133056342933606)) (node (lf 123156108116112) (lf 14430126230) (lf 3342715) (lf 123156108116112)) (node (lf 26941189349391) (lf 127008761233574) (lf 14630469662) (lf 26941189349391))) (node (node (lf 25840603750407) (lf 68723839311901) (lf 138554908754100) (lf 15435874371)) (node (lf 17044376608779) (lf 53331750412305) (lf 3187075) (lf 17044376608779)) (node (lf 1482925) (lf 4501428942383386017818) (lf 133050571571216) (lf 1482925)) (node (lf 132503030800529) (lf 4501501008774590709802) (lf 13825064995) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 16443154581) (lf 138554371817644) (lf 16912769148)) (node (lf 3422740499) (lf 15503909063) (lf 136905574121656) (lf 128657222615126)) (node (lf 423355959239458830) (lf 133605361377491) (lf 3350935) (lf 423355959239458830)) (node (lf 15637815465) (lf 6376054863) (lf 136349643374616) (lf 15637815465))) (node (node (lf 92919001325703) (lf 66524816023577) (lf 1085497268139327664) (lf 548922)) (node (lf 1237015) (lf 58829979639883) (lf 576529479968391276) (lf 131956428636256)) (node (lf 35736342732817) (lf 48934106488855) (lf 3195235) (lf 35736342732817)) (node (lf 4094009387) (lf 133056343859362) (lf 131951865233436) (lf 4094009387))) (node (node (lf 11476885643) (lf 549472143847800858) (lf 1099011914909499570) (lf 15033172032)) (node (lf 1253401) (lf 4058707078566841499662) (lf 576527830432464990) (lf 133056611369066)) (node (lf 417827) (lf 66526963769431) (lf 10939924496) (lf 417827)) (node (lf 495422350444249102) (lf 16175145191) (lf 15704342558) (lf 495422350444249102))) (node (node (lf 113809185431687) (lf 35738221944865) (lf 8121147479) (lf 16643981379)) (node (lf 32437673615379) (lf 15101206735) (lf 3326211) (lf 32437673615379)) (node (lf 56628003266567) (lf 120410617757850) (lf 10200793112) (lf 56628003266567)) (node (lf 1466419) (lf 129758144315562) (lf 14630469667) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 1515687) (lf 7584211023) (lf 13825065006)) (node (lf 5570453523) (lf 118211393151111) (lf 8389615731) (lf 138552827412566)) (node (lf 18144022470681) (lf 119861130453138) (lf 3293509) (lf 18144022470681)) (node (lf 1400875) (lf 576514084926324816) (lf 10940022812) (lf 1400875))) (node (node (lf 756688309946753158) (lf 16711622825) (lf 1990771) (lf 15033172026)) (node (lf 47830836371475) (lf 99740291233316286277107722) (lf 16980549869) (lf 15435874405)) (node (lf 53328528744465) (lf 65426780905495) (lf 3342701) (lf 53328528744465)) (node (lf 12684992683) (lf 958565) (lf 286750) (lf 12684992683))) (node (node (lf 86321394720907) (lf 35738222026797) (lf 68727597867093) (lf 16107044928)) (node (lf 6789122479188201341064) (lf 114363102478534) (lf 8658067521) (lf 136355548954736)) (node (lf 1466531) (lf 53332287332377) (lf 9664225296) (lf 1466531)) (node (lf 35737416622121) (lf 16712081641) (lf 16912449566) (lf 35737416622121))) (node (node (lf 1187857) (lf 576496490189815840) (lf 13798705064518622167126) (lf 123159127523406)) (node (lf 120407060603027) (lf 123709085573265) (lf 3277079) (lf 120407060603027)) (node (lf 15503515783) (lf 16980385949) (lf 10201022488) (lf 15503515783)) (node (lf 16308920467) (lf 68727060930667) (lf 1335397) (lf 16308920467))))) (node (node (node (node (lf 1138823) (lf 7852171315) (lf 68727060930605) (lf 16107044899)) (node (lf 7674638247921714299016) (lf 1459221260487196738) (lf 66528305946681) (lf 133054732320846)) (node (lf 10805813397) (lf 132506252353681) (lf 3326245) (lf 10805813397)) (node (lf 3825606697) (lf 6510338139) (lf 119856968712216) (lf 3825606697))) (node (node (lf 13355835527) (lf 1368215) (lf 7449927759) (lf 15435874350)) (node (lf 12013756563) (lf 1630345) (lf 8255332443) (lf 131956025983066)) (node (lf 35736342749209) (lf 7852433491) (lf 3342667) (lf 35736342749209)) (node (lf 58827831861259) (lf 15101198496) (lf 113260167282716) (lf 58827831861259))) (node (node (lf 2885902347) (lf 33539064487963) (lf 134706483716307) (lf 16241279034)) (node (lf 118207768879251) (lf 119860593516682) (lf 1056863) (lf 16912449637)) (node (lf 123705863938193) (lf 118211661586583) (lf 3342711) (lf 123705863938193)) (node (lf 12684992653) (lf 127558852821190) (lf 548894) (lf 12684992653))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 139104664576181) (lf 14362001475)) (node (lf 828750302635262088) (lf 1712209) (lf 8657969217) (lf 828750302635262088)) (node (lf 1482915) (lf 549490837693284426) (lf 126453501706256) (lf 1482915)) (node (lf 62126769446953) (lf 1925227) (lf 524323) (lf 62126769446953)))) (node (node (node (lf 1335435) (lf 12685090997) (lf 132507057873069) (lf 16643981347)) (node (lf 1204243) (lf 14430101703) (lf 4722911483302723125304) (lf 123159664394326)) (node (lf 18144022421519) (lf 102157552558725185994768402) (lf 3244331) (lf 18144022421519)) (node (lf 15637749927) (lf 6376087639) (lf 128653061865496) (lf 15637749927))) (node (node (lf 7305658333200028598407) (lf 66524816023605) (lf 132507057856721) (lf 16643981358)) (node (lf 86321931657363) (lf 127557309087880) (lf 8255135803) (lf 15033213024)) (node (lf 53330676293663) (lf 65426915254355) (lf 3178841) (lf 53330676293663)) (node (lf 128654404575394) (lf 106994141370980030466244642) (lf 10469810204) (lf 128654404575394))) (node (node (lf 10403045515) (lf 67623924883483) (lf 134156727894226) (lf 13825065024)) (node (lf 14429642899) (lf 7315497035) (lf 974959) (lf 136354877866086)) (node (lf 1335331) (lf 14430027926) (lf 83572547584016) (lf 1335331)) (node (lf 61026184060943) (lf 1908841) (lf 15033171998) (lf 61026184060943))) (node (node (lf 43432789794823) (lf 139100905971869) (lf 138555110105268) (lf 15704342595)) (node (lf 32437673631771) (lf 62127843434513) (lf 3227907) (lf 32437673631771)) (node (lf 98967590600866) (lf 14698569931) (lf 136349106503696) (lf 98967590600866)) (node (lf 97318323159184) (lf 130307900137643) (lf 13825761358) (lf 97318323159184)))) (node (node (node (lf 1543626759) (lf 1515699) (lf 138554573168812) (lf 475182)) (node (lf 5570224147) (lf 14430036103) (lf 16712106168) (lf 131955757547606)) (node (lf 423355959239426062) (lf 120410953375891) (lf 3178821) (lf 423355959239426062)) (node (lf 15637881001) (lf 6376054815) (lf 138548666662936) (lf 15637881001))) (node (node (lf 10268778631) (lf 12416622745) (lf 132506990543024) (lf 13825065018)) (node (lf 17044108140563) (lf 50033081278475) (lf 4722929499901061333052) (lf 133055940280416)) (node (lf 53328528777233) (lf 65426915254295) (lf 3309923) (lf 53328528777233)) (node (lf 4094042157) (lf 133056612294818) (lf 133051376877596) (lf 4094042157))) (node (node (lf 13624369291) (lf 549471593488007194) (lf 133605831098546) (lf 827456)) (node (lf 48932092846103) (lf 4058707078566841466894) (lf 8658067577) (lf 136355146301546)) (node (lf 811043) (lf 53332287348761) (lf 9664053264) (lf 811043)) (node (lf 495421800352890894) (lf 132506789404841) (lf 16107044894) (lf 495421800352890894))) (node (node (lf 79174434898054) (lf 576496490458316848) (lf 7986896999) (lf 16912449603)) (node (lf 50029859659795) (lf 16174948559) (lf 3350935) (lf 50029859659795)) (node (lf 10847144904496058220550) (lf 16980386011) (lf 10200834072) (lf 10847144904496058220550)) (node (lf 63225878454323) (lf 1062978719843958954) (lf 14631067738) (lf 63225878454323)))) (node (node (node (lf 9597689991) (lf 1515671) (lf 7584210991) (lf 14362001454)) (node (lf 10403094675) (lf 127007486173319) (lf 8389615723) (lf 123159932829786)) (node (lf 18144022470673) (lf 133055269986450) (lf 3342661) (lf 18144022470673)) (node (lf 32438747504683) (lf 576514084926324768) (lf 10469359644) (lf 32438747504683))) (node (node (lf 1138699) (lf 16711622809) (lf 4501537042520553046098) (lf 827450)) (node (lf 47830836371463) (lf 129207314800843) (lf 16980484285) (lf 15704342629)) (node (lf 53330676293657) (lf 4353854988144777773126) (lf 3285391) (lf 53330676293657)) (node (lf 11611234445) (lf 1892455) (lf 1335326) (lf 11611234445))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 68727597867061) (lf 16241279040)) (node (lf 720660063086346376) (lf 936862535504150670) (lf 8658034801) (lf 138554572243056)) (node (lf 1859747) (lf 66526963769369) (lf 113259361976336) (lf 1859747)) (node (lf 62125695688745) (lf 136905372803241) (lf 376867) (lf 62125695688745))) (node (node (lf 97316511015053) (lf 581699) (lf 2039929) (lf 13825253454)) (node (lf 120407060603019) (lf 132505178595473) (lf 3178789) (lf 120407060603019)) (node (lf 1035920284480454790) (lf 16913268954) (lf 10201071640) (lf 1035920284480454790)) (node (lf 1089970077883973778) (lf 62129722712141) (lf 15435874339) (lf 1089970077883973778))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 110016382146554406048989228) (lf 16107462768)) (node (lf 7674638256168252850316) (lf 1630279) (lf 4722911483303528562776) (lf 136353267253326)) (node (lf 10537312397) (lf 1728595) (lf 3162407) (lf 10537312397)) (node (lf 11879653543) (lf 6510338135) (lf 123155503644696) (lf 11879653543))) (node (node (lf 11208417415) (lf 101167016493206) (lf 7449927727) (lf 15704342574)) (node (lf 14161240211) (lf 1908945) (lf 8255332411) (lf 133055537627226)) (node (lf 53328528793625) (lf 7852466261) (lf 3162451) (lf 53328528793625)) (node (lf 90068884478223274941366282) (lf 1859683) (lf 117658213859356) (lf 90068884478223274941366282))) (node (node (lf 5033385995) (lf 33539064422427) (lf 134706483716275) (lf 16643981370)) (node (lf 10268893319) (lf 128656686538890) (lf 1007735) (lf 128658296356966)) (node (lf 123705863905425) (lf 14430126278) (lf 3187075) (lf 123705863905425)) (node (lf 15906349229) (lf 127558852821158) (lf 13825064990) (lf 15906349229))) (node (node (lf 25840603750411) (lf 68723839311925) (lf 139104933028021) (lf 14630469699)) (node (lf 1269787) (lf 53331750412365) (lf 8657838145) (lf 1269787)) (node (lf 1417385) (lf 549490837693284378) (lf 128652524994576) (lf 1417385)) (node (lf 62126769446929) (lf 4501501009324950700106) (lf 1335360) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 12416622741) (lf 139104127639725) (lf 16644333688)) (node (lf 1812111379) (lf 15503843527) (lf 136905641238713) (lf 14362124374)) (node (lf 17044242358287) (lf 102158438002440724053245970) (lf 3162419) (lf 17044242358287)) (node (lf 12416589993) (lf 6376087631) (lf 131951596797976) (lf 12416589993))) (node (node (lf 1188972292932182022) (lf 35737953443865) (lf 132506990739664) (lf 16912449582)) (node (lf 99516339658901) (lf 1663051) (lf 114248065300118170422165562) (lf 126458870415456)) (node (lf 18143888220177) (lf 48934106587159) (lf 3293529) (lf 18143888220177)) (node (lf 1053936882281627786) (lf 133606435250403) (lf 126454307012636) (lf 1053936882281627786))) (node (node (lf 11476787339) (lf 549472143847866410) (lf 134156727894194) (lf 14362001472)) (node (lf 14429642887) (lf 1695823) (lf 974943) (lf 138553901154406)) (node (lf 319523) (lf 118211594469526) (lf 85771570872336) (lf 319523)) (node (lf 495422350444281894) (lf 66528037642343) (lf 827422) (lf 495422350444281894))) (node (node (lf 43433863667727) (lf 139100905906333) (lf 8121147507) (lf 16107044931)) (node (lf 50029859676187) (lf 62128917192781) (lf 3260675) (lf 50029859676187)) (node (lf 1368103) (lf 14698504347) (lf 138548129792016) (lf 1368103)) (node (lf 131953275011216) (lf 129758144512202) (lf 14362001443) (lf 131953275011216)))) (node (node (node (lf 2617368583) (lf 12416606375) (lf 7584211051) (lf 524334)) (node (lf 3422773267) (lf 15503777927) (lf 16712007864) (lf 133055269191766)) (node (lf 423355409148067854) (lf 133605092909203) (lf 3227973) (lf 423355409148067854)) (node (lf 15637749897) (lf 6375989279) (lf 10469228572) (lf 15637749897))) (node (node (lf 92919001391241) (lf 16711622837) (lf 132506722107568) (lf 14362001466)) (node (lf 17044108140551) (lf 99739700883462732043010058) (lf 576529479968391228) (lf 136354475212896)) (node (lf 53330676293661) (lf 47834326425623) (lf 3178861) (lf 53330676293661)) (node (lf 7315365933) (lf 827491) (lf 136349911810076) (lf 7315365933))) (node (node (lf 13624500363) (lf 1548349) (lf 2007157) (lf 15435874368)) (node (lf 3246771085906328846344) (lf 4058707078016750108686) (lf 8658067569) (lf 138554169589866)) (node (lf 1368227) (lf 66526426882073) (lf 9664151568) (lf 1368227)) (node (lf 1450033) (lf 16712016103) (lf 16241279006) (lf 1450033))) (node (node (lf 927820697673220230) (lf 576496490458316832) (lf 7986896983) (lf 117661569302606)) (node (lf 32437673615371) (lf 14027448465) (lf 3293449) (lf 32437673615371)) (node (lf 11342766215) (lf 15101288605) (lf 10939990040) (lf 11342766215)) (node (lf 11289920812058490978322) (lf 129207784521898) (lf 15033172003) (lf 11289920812058490978322)))) (node (node (node (lf 11208302727) (lf 1466535) (lf 7449960551) (lf 14630469678)) (node (lf 10403111059) (lf 127008023044231) (lf 8389615707) (lf 14630559834)) (node (lf 35736342749213) (lf 133055538421906) (lf 3342663) (lf 35736342749213)) (node (lf 58827831877675) (lf 576514084926259232) (lf 10469457948) (lf 58827831877675))) (node (node (lf 1812062219) (lf 136901614280857) (lf 4501537042520553046066) (lf 15435874362)) (node (lf 10256524826167014998022) (lf 120410416439435) (lf 139104597409980) (lf 16107044965)) (node (lf 53330676293649) (lf 4353854988144777773078) (lf 3309941) (lf 53330676293649)) (node (lf 15906218155) (lf 65427854647335) (lf 376862) (lf 15906218155))) (node (node (lf 1171471) (lf 68723839311931) (lf 112434528969722038816768052) (lf 16643981376)) (node (lf 828750302635278484) (lf 114363102478478) (lf 8658034785) (lf 136355683172466)) (node (lf 10773348927599370633250) (lf 12691900403601495457816) (lf 117657408552976) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 16175145129) (lf 1335342) (lf 35737416622097))) (node (node (lf 88520417992841) (lf 614467) (lf 66528440393817) (lf 126457662455886)) (node (lf 119857237680274) (lf 16175079633) (lf 3195173) (lf 119857237680274)) (node (lf 1384489) (lf 15034171548) (lf 10201096216) (lf 1384489)) (node (lf 1482805) (lf 62129722712109) (lf 15436374118) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1882372c313068d 0x185a373c56303c6 0x1562374c1e303ce 0x1ba6374855503c2) (w 0xb42375c41b05a1 0x1bb6174841b0712 0x1bbe20c841b0cfd 0x1bc613e82830781)) (q (w 0xb7a379c2e505bd 0xf0237ac2e30542 0x107431246f788e2 0x109c31446f98d92) (w 0x74237cc6f90832 0x77c13d46fb80c2 0x1bfe1ae858a8dfb 0x4b4380c0f90221))) (q (q (w 0x17643238703870a 0xd742c747058d52 0x1d2383c6db0d66 0x1bfc3574709809e) (w 0x3e431d46ff8d9a 0x1c361d783c48e17 0x1592387c4ad09a5 0x1542388c6c905e2)) (q (w 0x134a389c5d505e2 0x8417047158832 0x1c660f0827a8e2f 0xd3238dc25d0b65) (w 0x12ac31c471d8192 0x11cc348471f8952 0x107c364472188e2 0x11e434c4723882e)))) (q (q (q (w 0x44a392c7210d9a 0x1ca6096872781f2 0x1cae31684730c39 0x1cb61c2838b0b95) (w 0x1cb434e83910b99 0x1cbe0d181d08e5b 0x1cce2df87318b82 0x1cd609681290ac5)) (q (w 0x18ec32383530741 0xbec17047378c6e 0x13f42a3850e8e73 0x9d2287c15f03ee) (w 0x844236473b84be 0x1cfe0f081ce8e7b 0x12fa3a0c2a10699 0x9da3a1c1bb037e))) (q (q (w 0xdd4330474584be 0x10ba3a3c6510ca6 0x102c1f947498816 0x1d3623084508e97) (w 0x12423a7c2f90749 0x17c4008475187b6 0x1d5617f83a48ea7 0x1d5e2e684e70b85)) (q (w 0x1d662be84e70b0d 0x19223adc38d0b95 0x18ea3aec639093e 0x1ae23afc63109ce) (w 0x139c328476189b6 0x17d400847638d3a 0x1d9630980108beb 0x422f3c5e70021))))) (q (q (q (q (w 0x178c00847678bf2 0xa1427a851c8bc7 0xbcc1d247698a0a 0x1db614c82da8ed7) (w 0x3fe080800b01fd 0x4062ed83950d35 0x1dbe2e383950ced 0x1dc62e183950c9d)) (q (w 0x1dbc1cb83930b91 0x1dce0f982508edf 0x1dd634d84730dc5 0x1ada3bbc41d03a5) (w 0x12da3bcc68d08e6 0x17c40b6477b8936 0x1df628a82848be3 0x191a309c61302d9))) (q (q (w 0x17623bfc63708e6 0x171a3c0c5c908e6 0x14123c1c5d50836 0x125227ac15f09ea) (w 0xe1c2e6450588c2 0xe1c31b4785872a 0xc541a543878c76 0x197c237865c8f0f)) (q (w 0x193c23b865c8f13 0x1e36230844e8f17 0x197a3c7c3af07e1 0x17623c8c4db09aa) (w 0x125a3c9c5c309c2 0xa34170479587b6 0x1e6618483668f2f 0x197a3cdc4610921)))) (q (q (q (w 0x1ada3cec4dd09ca 0x197a3cfc4dd09c6 0x1ada3d0c65309be 0x1e863d084e709c2) (w 0x1e8e31283d10c51 0x18723d2c1150b7d 0x1d23d3c5bf072a 0x1ea617082db00a2)) (q (w 0x1c7c32084ad0d45 0x186c1cb85be8e3f 0x1d6e3ad85c88f57 0x1d6c1ca83910d15) (w 0x175420b85d28eb7 0x174421285c68f5b 0x171c21085d28f5f 0x176c25085c08f63))) (q (q (w 0x97c12e85b88f67 0x16d412e86448f6b 0x1674135862e8f6f 0x1eee214864c8f73) (w 0xe5c34347bd8c2e 0x177c00847bf8bb2 0x17b62f680108bbf 0x1e14346838b0b91)) (q (w 0x1abc1c585d08f0b 0x175c1d485d28f83 0x1ad41d486b08f87 0x16f23e2c7c30716) (w 0x5f22fcc5f90716 0xa9c218417d82ae 0x106436847c7886a 0x11d434b47c9883e)))))) (q (q (q (q (q (w 0x3b42d747cb88f2 0x1b6a3e6c63f0ba2 0x1e7e3cf86b309be 0x1f3e36884230c51) (w 0x1f3c20e84170c4d 0x18741a9862c8f9f 0x188421186b08fa3 0x6ec0e383f28fa7)) (q (w 0x1f5614e82e0838f 0x94a3ebc26b04ed 0x1f6e13287d98346 0x12ca3eec18f03d9) (w 0x68c0ea47df87f6 0x1f8e2a384e88fc3 0x1f960af800309fa 0x1f9e2ed84590bb1))) (q (q (w 0x7423f4c26b04f1 0x1dea3f5c4d103be 0x13a400147ed84ca 0xfec25c44e989d6) (w 0x1fbe01482e089d7 0x9e23f8c11904ed 0x75c13d47f383ae 0x191c0d1862c8feb)) (q (w 0xece0ae83b28fef 0x1fe6029805507ed 0xfda3fdc2bd05c5 0xfc23fec04f00a2) (w 0xe2c2e347ff8816 0xe5c2e648018712 0xaf4400c8010cf6 0x97413b48038e5a)))) (q (q (q (w 0x201e0f181ce900b 0xd222fcc5f90021 0xe2c2df4809818a 0xe2c2e9480b8c42) (w 0xbd4170480d8d62 0x20461e9842e901f 0x10ba409c25704f1 0x151c293481587f2)) (q (w 0x151c29045278a2a 0x205e15e83728a43 0x15a240cc3cd0919 0x78440dc62903be) (w 0x206e374881a903b 0xdca40fc28d0699 0xa6417148218626 0x2096179864c9047))) (q (q (w 0x1682413c0cd0695 0xa3416d482984ca 0x20b632688251057 0xd3a417c09f0695) (w 0xe442e148318536 0xe5c32648338ca2 0xe2c2e148358b86 0xfe425948378ca6)) (q (w 0x20ee1b683489073 0x196241ec1a30c61 0x844235483f87e6 0xd2a235c491092e) (w 0x59c0f74841814e 0x1940e841ef83e2 0xd1c1b6882c83e3 0x20d441b82cf051a))))) (q (q (q (q (w 0x1cba3b8c7711066 0xbe416d482d89a2 0x15de2bb80109067 0xa1400187e30a29) (w 0x5860b080108a2b 0x57a3f1c1e303a5 0x115c25b47698ed2 0x198241bc491106b)) (q (w 0xe82421c4d909ce 0xc4c1a5484585e2 0x212612e8278908f 0xb6a425c4c104ed) (w 0x213e179884d857a 0xebc31282890c36 0xd541ce4851850e 0x215626584c110a7))) (q (q (w 0x44242bc3e10921 0x2e4088485981ce 0x11bc269485b872a 0xe1426c84d290bb) (w 0x2186256879890bf 0xac615882b50a29 0xad615382a10791 0x216a28ac3af0899)) (q (w 0x136c3eb486381da 0x219627082768faf 0xf9a433c4e509a5 0x21a624e841707f6) (w 0xda2435c3d1086d 0x3bc1b4486d81f2 0x104a437c4a90566 0x104e21b842f0386)))) (q (q (q (w 0x44a438c2b307d5 0x3b4088487380c6 0x153408e857090eb 0x21e614c834e90ef) (w 0x1ea243dc49f06d1 0x149243ec2e10046 0xc15c84f30a26 0x149623884d28573)) (q (w 0x155443fc0630229 0x5e41ea83c69103 0x22161e683c09107 0x134a443c18702f9) (w 0x222e3128889884a 0x15e228ec51d0509 0x1284269488d81be 0x22461e786f6911f))) (q (q (w 0x15e2449c6290df2 0x224c31248958196 0x225e172839e9127 0x226630b825f0c29) (w 0x185244dc49f09a5 0x11e4269489d8e1e 0x228637c84d2913f 0xd2a451c0f104a1)) (q (w 0xe72452c3470052 0x227c30e48a7827a 0xb7c01282da913f 0x22ae172839a9153) (w 0x22a2456c23d0929 0x115c25948af85f2 0x22ce26b84d29163 0xf1a45ac2e90735))))))) (q (q (q (q (q (q (w 0xd9a45bc3d902f2 0x18542df88b981f2 0x15e245ec3851177 0xa2419e48bf847a) (w 0x230e09585be9183 0xe7a462c49f06c9 0x128430a48c78242 0x232e15783649193)) (q (w 0x229a466c4ad0c29 0x229e2bc861706aa 0x1252467c7d10739 0x7e422748d1842a) (w 0xd5445f48d388c6 0x145e28b828491ab 0x124246bc0f904a5 0x8c17048d987a2))) (q (q (w 0x237609e83a091b7 0x20a12ac0f904a9 0x7e422848df8062 0x146c14248e188c6) (w 0x1154105846c8a37 0x137424348e3889a 0x185a472c3cf08e2 0x3142bc48e7827a)) (q (w 0xb4a474c35d0696 0x149c14248eb80c6 0x23b613c86168a4f 0x16fc477c12d0c2d) (w 0x23ce13d861691e3 0x23d62aa88c3073d 0x21b247bc2e505fa 0x3c41b4486d895a)))) (q (q (q (w 0x11c445048f9895a 0x23f6078861491f7 0xfc41f780570589 0x185c119889491ff) (w 0x231e463859c9203 0xd1a481c1210221 0xf4421749058532 0x230623c88c0920f)) (q (w 0x1672484c23310c9 0xec2485c36711fa 0x56c0fe43b182ba 0xed60ae83b483fb) (w 0x6b20d5c1590355 0x5640d741ad82b2 0x69e0a881a6835f 0xada15dc27f0575))) (q (q (w 0xeec22f42b784fe 0x7de0a981f688bf 0x101a204c3b90811 0xa0418844078772) (w 0xc36140830c8623 0x5d2187c281061d 0x9f41454175829e 0xeae0aa83aa8517)) (q (w 0x1c021d6c1550759 0xe1443d490d8722 0x2116271884490f7 0x143a394c38b0e51) (w 0x12843ed450f82a6 0x217e24f885e8fb7 0xac215cc27f0571 0x139c1ce42b184fe))))) (q (q (q (q (w 0x21ce1cb8872921f 0x442488c3850739 0xe141b349138716 0x13c62788002922b) (w 0xa279c4f30005 0x13bc00144ed89da 0x13be27e815e8007 0x57a27ec4ff02bd)) (q (w 0x140c0af44ff8a02 0xa1628c828482bf 0x11ea280c54108f5 0x152c257447b8a8a) (w 0x13e62a384f8895f 0x14ca281c5470a0d 0x152427e45078a92 0x13b62a184ec89fb))) (q (q (w 0x145a27fc54309fd 0x14f400145178a86 0xa1629e82848007 0x14ba27bc53109ed) (w 0x14c427845198a62 0x146e298851a89e3 0x42279c51309e5 0x594008415782ae)) (q (w 0x5760ae801082cb 0x420a6c14d0021 0x56c008415982b2 0x58e0b1801082b7) (w 0x42289c5e90021 0x16f4008452f8bf6 0x14ce2ff80108a63 0x4229ec60b0021)))) (q (q (q (w 0x166c00845418c0e 0x151630780108a87 0x422a3c6030021 0x240b640118aa6) (w 0x36006816c8013 0xeaa007c00f02d9 0xa0c1d6416d8506 0x5b61db816c8757)) (q (w 0x1cea1d5c3b70755 0xe4443643ad89b6 0x152e20e873e8a93 0x24422a9c11b10c5) (w 0xe34430459b89b2 0x17a61c988c08b7b 0x185a1c3c3870e6d 0xa1c16d45fb89b6))) (q (q (w 0xa740bd83ca8bff 0x181e20f84d28c07 0x5f2305c4e10c2d 0x240ad401f803e) (w 0x3e442d460f801a 0x1cee11988048e6f 0xd9239fc4a909a5 0x2a422748618566)) (q (w 0x97c13c48638636 0x182e305862c90db 0x1cfa460c2b310d1 0x1f3c26949178842) (w 0x246e21084d29233 0xb2248ec1130b7d 0xb8416d891f80a2 0x248e23984d29243)))))) (q (q (q (q (q (w 0x21d2492c23304ed 0x1cfc31349278172 0x2ec279473f8f9e 0x9e2494c115017a) (w 0xbb4475492b8f72 0x24b63a2861491d7 0x14aa497c7f50869 0x242ef493189e6)) (q (w 0x1142499c00d001e 0x3bc42d4935860e 0x24e6092885a926f 0x1fce1e887f3086d) (w 0x24ee06680cf0bbd 0x24f61f48049056d 0x10f249fc0cb0695 0x129426949418752))) (q (q (w 0x185c3dc84b69287 0x251e08e8872928b 0xd9c1b4830b0561 0x1e62158c38f094a) (w 0x1f7c3134799894a 0x252e20d84d29293 0x1e624a6c3a70879 0xacc462494f91fa)) (q (w 0x254e10e834a92a3 0xd9a4aac7ed0c29 0x2e419f495781e2 0x50c2bc85bf06ae) (w 0x256e13584b692b3 0x25761fb81bf0829 0x8cc446495f87de 0x223630b82291202)))) (q (q (q (w 0xd324b0c1450dd1 0x115c21e49638166 0x102c47f4965874e 0x25a6077811292cf) (w 0x134a4b5c0510bbd 0x126c42e496d8946 0x25c6114827a92df 0x25ce316846f1295)) (q (w 0x177a4bac4a709a5 0x20261a488090192 0x1da24bbc46f1235 0x2192201c4050806) (w 0x24043eb440584be 0x219613589088ed3 0x10f24bcc94b0c51 0x2e408a497b8612))) (q (q (w 0x13cc28f828a92fb 0x147e23a84d28517 0xd2a4bfc2bd12bd 0x246c3134981860e) (w 0x261607783669307 0x243a1a7c025069d 0x167430b8987826e 0x262e252891a9313)) (q (w 0x18844c6c8f10739 0x223410984be931f 0x185c13c827b04ae 0x75c0f581e91266) (w 0xb9417584350aaa 0xc1c1b24213873e 0xba4478839e911b 0x167413684be9323))))) (q (q (q (q (w 0x185c243813708ae 0x7ac0f483cd1266 0xbac2aa8435085e 0x18bc1ce839b05ca) (w 0xc1c1a3499388de 0x26563768365050e 0xd341a380a3063d 0x84a4ccc293132f)) (q (w 0x6dc20342138816 0x18bc22c84b30ef6 0xb9c28b85390426 0x186431188f1073e) (w 0x18b41ac87d10c52 0x5415841b78c4e 0x16fc07781110226 0xbac2aa81410b3a))) (q (q (w 0x17743118119073e 0xac61e983c48427 0x25dc31644078526 0x84c48d81b68a2f) (w 0x11bc1ac835d0af2 0x264a0dbc62d12e6 0x2052109c62f0816 0x116424384b3079a)) (q (w 0xe6c172846f0426 0x18b423781b71306 0xd9a0dbc9730c52 0xa4c1e24213860e) (w 0x2056065834c8a73 0x11c431289738526 0xd1c18388ba92ef 0x264e149834c9177)))) (q (q (q (w 0x15e43e8897712f1 0x101a4cdc62d06ba 0x264187499d875e 0x102c42f862e861f) (w 0x1894212891b0c4e 0x246c313862b133a 0xa8c150842e9237 0x266c48d88bb133f)) (q (w 0x6aa0dbc1b70fa2 0xebc47f48bb8372 0x23ce0eb88f29237 0x14a443d830f06c9) (w 0x188c2598401050a 0xd32142c2b30c32 0x25dc0db430f933e 0x18b41ae85790fa2))) (q (q (w 0xebc47141b7931a 0x25de1d783ee8a53 0x7e44cdc465089d 0x10c00a84f29343) (w 0x57a4d1c2d505a2 0x9ec0ff82690462 0x7ac30b893304f2 0x7fe2ee862303ae)) (q (w 0x25418889a30a55 0x7fa134c33d0682 0xc320ffc55503d2 0x26e21f843d0136) (w 0xc3641080fd0705 0x12da21fc293068d 0x14ae30b861504be 0xf224d1c12d04ed)))))))) (q (q (q (q (q (q (q (w 0xa4c1e9834b044a 0x3f44aa859c934b 0x22942ef82c306e6 0x101a4aac45911d2) (w 0x187c4aa8307129a 0x269e315898308b2 0xfe41f7836d12a9 0x26a4aac4590966)) (q (w 0x189c1d484010a4e 0x18941d984b312aa 0x188c3158459134e 0xd641a9861f0c32) (w 0xc36161830c8137 0x23a445285df1306 0xe64258809b0626 0x26340db861f0fa2))) (q (q (w 0x267c404409b8c5a 0xecc1f782c306da 0x1f444c1840b12e6 0x18b44c6835d0af2) (w 0x26c31781b70c3e 0x10e427881fe86b3 0x12ec074806300da 0x4842268111022a)) (q (w 0x16743a4803d0762 0xa8c2ef85bf0526 0x22941bc80b30542 0xc4c474834b068e) (w 0x186404d862f06b2 0x6dc30f87d10bba 0x1f7a04dc62d131a 0x26c4bc41ff88b2)))) (q (q (q (w 0xd6607e88208137 0x18ac200c0cb108d 0xd742bc809b08de 0x6dc30f898d0fa2) (w 0x129c30a409b8c5a 0x662293c62b036f 0x115c47247df806e 0x23a6464862e9013)) (q (w 0x25561d7895d12ed 0x25761e582a3078d 0x26224d3c2e90741 0x26c3e888e906f2) (w 0x26a6466861e9313 0xd324c4c09b1312 0xa541a649ab853e 0x102c4cf8346935b))) (q (q (w 0x240e0768902935f 0x16741a580b30b7e 0x18ac317831306f2 0x26c30a84a70942) (w 0x26e04d89a91312 0x2aa4c4c445097d 0x262447f40ab815a 0xddc3f6859c9313)) (q (w 0x26c310862d08b2 0x12da3f6c62f0c56 0xc242208367048a 0x1cac30e87ed0c3e) (w 0x18b4317862b08b2 0x8c41d644418c2a 0x46447647ed83ca 0xfe43e381d7074a))))) (q (q (q (q (w 0x167417f82650972 0x18bc04d862106ee 0x1fb430b48ed8c2a 0x12dc22e845b0806) (w 0x99447686290972 0x186431183770b3a 0x1854317862d0bba 0xe922eec09b0c42)) (q (w 0x18b4294830712b2 0x222c17f872b0c3a 0x18842ee872b0702 0x1cac4c184410136) (w 0xc6a220c72b12f2 0x10e22eec2c50016 0x121425b47ed87f2 0x8c40f2827491db))) (q (q (w 0x12dc22e845b0806 0x232422041e58972 0xdb429444038c5e 0x1ee43bd444192aa) (w 0x185c04d862106ee 0x18b4317862b08b2 0x1176150899688b7 0x12cc0eb83cd0fd9)) (q (w 0x15e4119827b0912 0x4641d183810286 0x11bc04d86210eaa 0x18bc31584590936) (w 0x106c4b747b98c5a 0x18ac22d87b90c52 0x116e30b862f0c5a 0x240413d81391129)))) (q (q (q (w 0xc043a085550dd2 0x1d5431483a50c2e 0x26c31084030c5a 0xd2c3b4859c8f73) (w 0x18bc316831306ee 0x464201845b0c2e 0x100e04d86210f72 0x104a22dc2331259)) (q (w 0x2cc4c0476987a6 0x50c22d85788fdb 0x18bc31684030702 0x18843dc81190c2e) (w 0x266445044038136 0x12944a7861d0eaa 0xdec1ba859d0c3e 0x11bc04d86210806))) (q (q (w 0xeca22dc62d0c56 0x102c3a488ff07a6 0x187c25285168f73 0x100c04d862106ea) (w 0x1ee44bc45178c56 0x187c25285170c4e 0xb3c22d83750746 0x11bc04d86210806)) (q (w 0x188222dc62d0c56 0x25e428bc09b0eaa 0x18841ba861f119a 0x23aa480c4030136) (w 0x15542df86270566 0xe9415383010e1a 0x11c439586250526 0x145c314841b1202)))))) (q (q (q (q (q (w 0x100c31683750c3e 0x116e04d862108b6 0x189c28bc3d30e91 0x18a421284210c4a) (w 0x248c31648eb8836 0x116c20183a311d6 0xd9a475c09b0c42 0x3bc08887ed8fda)) (q (w 0xdec2ce81190b7e 0x188422d83750c3e 0x23ac30e84030136 0x18841ba861f119a) (w 0x11aa04dc4030136 0x8a413b440387b6 0x23ae1eb846a88b7 0x69a3f9c8970fe5))) (q (q (w 0xe7a0d3c4ff0a1a 0x2406314850d85d2 0x222631284751111 0x248e31284751295) (w 0x1d22496c18f092d 0xb94174862907b6 0x8a447984389297 0xf6c24884970976)) (q (w 0xe7c17282e90c52 0xf4423544398136 0x253e10d849691e7 0xf5c1e24959878e) (w 0x14e61eb853892df 0x26a4c1c0cf1355 0x1892445c88b11e6 0x26c445847511e6)))) (q (q (q (w 0x23ac04d488b8c56 0x26c607682529357 0x222c31489ab1245 0x63c499488b8c56) (w 0x24ce10e834c9247 0x222c1bc894b118d 0x16fc310861f0136 0x147e210851e918f)) (q (w 0x25624a5c6250c4e 0x8dc24949b387a2 0x26ac4a549b588ce 0x48421c494b8c56) (w 0x231c4a583790b3a 0x149c2df86210c3e 0x149e153846a8873 0x187c21c83751115))) (q (q (w 0x18a20dbc62b036e 0x26c42f841b0806 0x18ac0db84770c5e 0x250c31544398c42) (w 0x1892463c1b71117 0x134c21289439332 0x18ac25284390c3a 0x240221cc1b706c6)) (q (w 0x185430b825f0fe6 0x10e423a862511de 0x18bc315809b0b7e 0x8dc24a44398c42) (w 0xb9418188f491df 0x102c1e8842f1203 0x125a4a5c09b0c42 0x264431449ab8476))))) (q (q (q (q (w 0x10e621c86211296 0x102c1ee892d0861 0xde01b80e2925b 0x6dc25284391111) (w 0x100c04d44398c56 0x18ac23b84a512f2 0x106c3d14889836e 0x3e443947a3884a)) (q (w 0x25e615189969297 0xd8c444861d08d6 0x23ba444c09b036e 0xdec485499188ce) (w 0x6dc18484a51217 0x26de44484390c56 0x18740db836312f1 0xbfc3a44979936e))) (q (q (w 0x18a420d88c69373 0x10e444489791372 0x10e423a89428873 0xd8c31589b70c3a) (w 0x262c0db4439836e 0x222621c86270c56 0x222423b89990c39 0x22260db862b06c6)) (q (w 0x1294444851f0c49 0x6dc21c86270c56 0x10e61518346836f 0x147e26388bd060e) (w 0x1872444c46311dd 0xf5c312851f08f2 0x115c29548c78136 0x26c46384c70922)))) (q (q (q (w 0xc4c21c452b8c5e 0x11e41eb8624918f 0xd2a477c8c70c3a 0xc36189830d1276) (w 0x256249dc31908a9 0x11e43128943875e 0x23bc18689798c3a 0x188404d852b0c3e)) (q (w 0x147c248430d836e 0x11e430e84610c42 0x118424883d70c4a 0x14ae47784908a3f) (w 0xc34230851f0c3e 0x1132186c09b036e 0x97c3f9451f911a 0x23be15989948fe7))) (q (q (w 0x18a24c5c0f910f5 0x26c47789b787b6 0x23ba4ddc627098e 0xb9420948ef898e) (w 0xa124dfc39b137b 0x22fc0db843b06b6 0x125c19484c7137e 0x124422b88ef0c52)) (q (w 0x26c313862f1376 0x22d419886ea850b 0xacc1e8862905d2 0x229a198c4790c4a) (w 0xcc404d8497047a 0x189c04d82850c3a 0x185c09e839e850b 0x1254174823d0af2))))))) (q (q (q (q (q (q (w 0xcc604d81b708c2 0x18a41e883b10a3d 0x189c15984c70662 0x6dc14284610922) (w 0xa1618686210136 0x22c2198c0b31225 0x86422a451f87f6 0x125c14983b10dd7)) (q (w 0xc4c1a583470872 0x185c1aa88dc914f 0x12d2458c23d0af2 0x22c424a84571132) (w 0xf4431482e907f6 0x26a44cc6250136 0xba424b88b19162 0x229c30e84791132))) (q (q (w 0x189c317809b036e 0x26f445848b5898e 0x226445a8629092e 0x18bc453861d08f2) (w 0x189c263809b036e 0x2264230852a9133 0x6dc18682850c3e 0x134c142c6210136)) (q (w 0x18944a18626861b 0xc3421284210f46 0x248a186c1b70136 0x14ae2178437081a) (w 0xe7a186c8e90619 0x185c1bc859d026e 0x188417484d31352 0x118424887a3050a)))) (q (q (q (w 0xa1604d830d036e 0x26da44cc411097d 0xc342308491050a 0x16fa142c09b036e) (w 0x2cc08c81451102 0x18741a683a50702 0x25841c0430d88f2 0x218c2264881874a)) (q (w 0xd8c18684d290c7 0x189415382a30836 0xc3604d828507ae 0xc3430f86e5113d) (w 0xf5c31282a30836 0x18bc464809b036e 0x14e61d78538861b 0x22041d2811904f5))) (q (q (w 0xa1430b89330542 0x6dc24b89790452 0x115c31789490136 0x134c04d830d0922) (w 0xddc4a248818836 0xc3424884570c5e 0x232414288810136 0x14ac209430d8c5e)) (q (w 0xf6c248849708c6 0x6dc186862905fe 0x522186c09b050a 0x242c30f4881847a) (w 0xc1c142830d06ea 0x6dc23084910872 0x1e8c44f830d0136 0x118424883d70c4a))))) (q (q (q (q (w 0x2334186809b036e 0xc3414283750c3e 0xd9415785fe8137 0xf4431241b7867a) (w 0xa16313841f0f9e 0x2472186c2990789 0xa644cb436580be 0x11d430e86250bff)) (q (w 0x16fa3d1c62b08ee 0x227e16f805f0e4e 0x186a453c1bf0355 0x23c430a809b113e) (w 0xa6c38b834c913f 0x18562a486148e2f 0x227e44f82af0b7e 0x186c1b187a31115))) (q (q (w 0x1c42ef48b18136 0xd8c2ff48b580e6 0x22fc48086f8917f 0x188404d861b113e) (w 0xa3c16d489f9162 0x12444b289589163 0x18ac18484a507ae 0xd8c3d1889f0c3a)) (q (w 0x1be245fc09b0c36 0x6aa46ec88b0806 0xfbc21a81b90582 0x186c46e840b07e2) (w 0x222c37c83b30136 0x222c45f86f911ee 0x26c30d83630f46 0xd5419e48bf8c42)))) (q (q (q (w 0xf14143823d0af2 0xa1420f84970c4a 0x222c45f8627076a 0x1e8c44f861d0612) (w 0x188404d861b06c6 0x239c44b47a38c56 0x32c15f857905b6 0x260c18a834d0bbe)) (q (w 0x187431289050532 0x26c30d847708ea 0xb9445a88f49117 0x186c15e82db05c6) (w 0xaf4458489f8136 0xad41eb894e917f 0x187c04d861b117e 0x8f424b48dd8f46))) (q (q (w 0x128c44584d291cf 0xa144ac48e98c4e 0x188446e83b511d2 0xa163d1861f0c56) (w 0x149c25d82a70921 0x124425d846a8a4f 0xaf41f782db0546 0xaf41f785270766)) (q (w 0x128c30345278766 0x1894293862711bb 0x1e8c30f888b050a 0x18ac310809b0c36) (w 0x1c5c4b582e0850b 0xd92293c2990eda 0xc240db47a381ce 0x149c051834c9117)))))) (q (q (q (q (q (w 0x1e92293c9050532 0x265a3d2c05f0166 0x13c16f48e9851a 0x23d616083f711df) (w 0x23de04d88e90c35 0x1f4418488ab036d 0x187c25288f70c3a 0xa14316846f0c42)) (q (w 0x6de04d861b0c56 0x227a455c2bd1055 0xa343a083470146 0x227e04d861b1156) (w 0xa14455c7d11319 0x6dc310889f0c42 0x23d438b85de836f 0x222e252888a8bbf))) (q (q (w 0x227e04d85270c35 0x227c172839b0c41 0xd7444a834c913f 0x18b43108299113e) (w 0x225604d861b050a 0x1dea44fc46f1231 0x2254455477b88b2 0x189244ac2850c42)) (q (w 0x189c25188950c0e 0xa14316846f036e 0x80428741b78c56 0x146c29f845e850b) (w 0x149c17b855488bf 0xaf44aa453f9186 0xc5c15385de8c0f 0xa641d7843f0e1a)))) (q (q (q (w 0x1c3415382da8bbf 0x187a44ac2bd051e 0x127424f86270c0e 0x14fc1cf46078c5e) (w 0x1c32293c52705ca 0x21a229fc28f07ae 0x14d4290816d127a 0xe7c177851b0efa)) (q (w 0x188c19688bd11e2 0xd441de843b0c32 0x26c30d85270c3a 0x189c48c862f07f6) (w 0x18b430386290a7e 0x1f3a196c09b0c36 0x26c30d832d0a7e 0x26041b3432d8c5a))) (q (q (w 0x824193845e8a37 0xc9e15182da8413 0x209a22fc2c105bd 0x22d43cb4521862e) (w 0xe7c17282f10aaa 0x824259453f91e2 0x148429f42098972 0x189431484790c3a)) (q (w 0x14fe14683468967 0x26c30d84b31141 0x263c317832d1192 0x1872196c621036e) (w 0x189423c82a31266 0x218a259c491092a 0x11841d78539112a 0x155644e861e8a73))))) (q (q (q (q (w 0xa8c15382db057a 0x186c29c86f90966 0xcb423084910136 0x186a259c62d036e) (w 0x149e310809b0a4e 0xa8c22782190699 0x187429385398762 0x124424a862111aa)) (q (w 0x263c0db832d08c2 0x2052196c4b30c5a 0x12ce23886250532 0x1b9430f85df0e7d) (w 0xd742bc84b30532 0x26c30d847d0fa2 0x14fc18985548a4f 0x1b922aac09b0c36))) (q (q (w 0x1be42aa45df851a 0x1f442bc84b30a4e 0x263c196847d06ba 0x6dc310809b0c36) (w 0xbd41ed8412865b 0x149e17a882a8967 0x250a2aac3170695 0x118c295460787a2)) (q (w 0xf6c295c491092e 0x186c31684b305ea 0xabc46246238136 0xcb431181b68e7f) (w 0x1df60c784368c47 0x188c3e8c4610ea1 0x188e19681b70c5a 0xa643b6891f05c1)))) (q (q (q (w 0x21a61468920904f 0x1c5c170896b05b5 0x14fc18b82f5051a 0x233a44ac09b0c36) (w 0x1884478889508fa 0x6de311832d036e 0xc32196c40b0f8d 0xa741e4462387a2)) (q (w 0x28c482489582f6 0x25ba44ec299069a 0x8ec24948a1851e 0xa4417043d987b2) (w 0x22f6184833e9157 0x230e04d876b0c35 0x134a462c1b7028a 0xc5c1a348cf8e4a))) (q (q (w 0x1872478c28d11ab 0x230c0db48f592fa 0xb7c15786149187 0x6dc04d861b05e6) (w 0xa3438b87a88c2b 0x15e430a805f11ea 0x230c08c81430b7e 0x6dc17983770c3e)) (q (w 0x1856462809b0c36 0xaf444f48c38702 0x20ea44fc62d05b6 0xa3417082db0f4a) (w 0x46404d861b05e6 0x25fc48c47a5836e 0x187423b843b0766 0x186c17983a50f4a))))))))) (q (q (q (q (q (q (q (q (w 0x126c46181b70136 0xa3c44f483b8c5e 0x126c21d883b11d6 0x26c30d82f30c5e) (w 0x185a41dc1b71186 0x10ec201489f9256 0xb6c41c899e918b 0x116424d82f3057a)) (q (w 0x10f419584869073 0xf3420f83a90dee 0x189c3b484130c4a 0x231431684591072) (w 0x20ec3d2861d08ee 0x6dc17988c3074a 0x18bc24d809b0c36 0xe943d288c28657))) (q (q (w 0x6dc04d861b05e6 0x125c10d83c8890f 0x18941eb8627851e 0x189630e84790e56) (w 0x124422287a306e5 0x25fc16d82df0546 0xbcc1d28119057a 0x26c30d81b71186)) (q (w 0x189448c832b0c56 0x1bde04d861b090e 0x25fc1d388511125 0xcac31588c30882) (w 0x18740db809b0c36 0x246437b862d090e 0x26c30d84870c4a 0xf6c29584b28883)))) (q (q (q (w 0x10dc0eb889e890f 0x46417982db0546 0x18961d888e28a57 0x14ac15e836d0ed2) (w 0x230c30a8441090e 0xbcc1d2832b0c56 0x23240db809b0c36 0x12ec248432b8c5e)) (q (w 0x121e1ed842f0883 0xda4157836505bd 0x16741d2811911fa 0x26c30d82f306f6) (w 0x233430f832b036e 0x6dc19583750c3e 0x6de23384948137 0xcae31084e70c2d))) (q (q (w 0xd9631785fb0135 0x185a295c0f10b79 0x16f604d862909ca 0xd9404d84870c15) (w 0xcac2de82ff0b7a 0x5ac20a409b8136 0x28c0ab432b88da 0xa6c1a64027804e)) (q (w 0xaf418c837286cb 0x17ee1d783f68b7b 0x44a275c49d09d5 0x78413c460b80de) (w 0x3cc07b84f28c2b 0x8b413382768c3f 0x7640ed84ee84cf 0x7640ed815e8c43))))) (q (q (q (q (w 0x18be23a89748c53 0x21b237bc1290229 0x10c15c472b83be 0xae60e084348087) (w 0xda23d1c4771179 0xe4408947a58566 0x1d04426483981de 0x214617b88009077)) (q (w 0xb7a449c1a307d1 0x227e428880100e2 0x22f614d807305b9 0xc5441783730e59) (w 0x17e2417c7850e5a 0x1e1445e882f113e 0xb82417c8511002 0x1e5a44fc29b00e6))) (q (q (w 0x22f63c2880110a2 0xc5445e82d9068d 0x21443c2889f0bf2 0x2004396882f057e) (w 0x20be0b781d285b3 0x21463c2853f1001 0x22f6400828d0f09 0x17e2461c2f505b5)) (q (w 0x20ec1718021009e 0xc4c1d983f7117a 0x1e14401853f062a 0x12fa41dc72d1002) (w 0x1cca45ec27904ae 0x202c17a85d503c6 0x134416d82e300be 0x203416c85511002)))) (q (q (q (w 0x148a464c3bd1076 0xffc15b820509fe 0x10f4221817107fa 0x13440e783e907d6) (w 0x2322102c4cb099e 0xdb43c28801051a 0x20043c2853f0e5a 0xadc48285d0856f)) (q (w 0x17521fec7851002 0x149c405816f0fc6 0x1db4171805f056a 0xa6416c855109a2) (w 0x1e1440082b70ba2 0xed4013895c85b3 0xd3416c8803057e 0xa6439683fd0626))) (q (q (w 0x1e1440082b70ba2 0xd1c013834c856f 0xff60d183ea85b3 0x200403980710bf1) (w 0x1e143968851062a 0x1dc40d187ea87ff 0xffc2b1838b0c76 0x1db441d880d00be)) (q (w 0x1cb4428836d1002 0x202c15b838b0f0a 0x21441b6880105be 0x20bc15a43ff8e5a) (w 0x8140d1863a89ff 0x17dc3568363059e 0x17e401e86b5060e 0x20ec3e2880d062a)))))) (q (q (q (q (q (w 0x1d0401084ff0f82 0xbdc373856300c2 0x200417a86b31016 0x1cb4428831307fe) (w 0x134415b838b0f0a 0x2144146836d05c6 0x816400872d0f0a 0x1152050c0a102b5)) (q (w 0x6cc3f242b78626 0xffe0f3886c8367 0x212227fc2990699 0x2b406f45f98266) (w 0x1cb617e85628dcf 0x125a3c2c2af07d5 0x229c1f747c1854e 0xa641e547c587ee))) (q (q (w 0x200615280dc8fd7 0x1f92401c2bd07ed 0x124a0b8c17302e2 0x178a0b9c1fd0416) (w 0xa8c1a6449384be 0x202e0d1824e8fcb 0x203601180250795 0x20b2417c16f039d)) (q (w 0xa44407482d80be 0x20ee1e883c6901f 0x9e2424c2fb0749 0x133c4a0485183be) (w 0xf6c21748c98996 0x23ae26b888e919b 0x23d6032806f0aa1 0x23d42e380610ab9)))) (q (q (q (w 0x1eae3d5809a91eb 0x45247bc4e3134d 0x9ac30a48fd80de 0x4ac2ac490189ae) (w 0x1692485c6530b86 0x246631a85c701da 0x190c2ea80ed0b65 0x22c39a890a923b)) (q (w 0x139436e491f8232 0x193403785c29247 0x34004853c9257 0x3400485e2927b) (w 0x342984943801e 0x179a4a2c00f0012 0x2526004800d001e 0xe7a4a7c3070bd1))) (q (q (w 0xa74016495985d6 0x25961d783ca92c3 0x25ae32b82890c9d 0x3724b7c3af078d) (w 0x103c1f84979806a 0xbac17886829303 0x16dc1ae8570931b 0x1aa41ae8584931f)) (q (w 0x26de17f84369353 0xdca4ddc40b0861 0x118425f42c7858e 0x24d622b8934937b) (w 0x14c24dfc23d0f01 0x25124e0c07100e6 0xeca4e1c1e903d6 0xe406e49c5888e))))) (q (q (q (q (w 0x1da617f8768938f 0x27262e984ab0b81 0xe7a4e5c3d10861 0xb942e1813f09ce) (w 0x154417f85cd040a 0x12b44ab49cd8606 0x273e27384d292af 0x12fa4e8c3dd1355)) (q (w 0xf6c4da49d38816 0x275e4e8894513ab 0x243a3c2c1a30f09 0x113a4ecc399040a) (w 0x22dc4a248d191a2 0x7ec14b853093b7 0x14c24efc05713bb 0x14c214fc29f062e))) (q (q (w 0x115414b88ff0632 0xebc1f6805713be 0xb0c29849df851e 0x238a2eec5dd0632) (w 0xa5c2ee844d0976 0x277c1f8828f0526 0x75c04249df875e 0x10a40ea81cf11ea)) (q (w 0x171c3fe804b0b7e 0xa844ef83f70336 0x25740b7828f054a 0xebc4ef87c5075e) (w 0xfdc0df89da8097 0xebc14b85dd12ee 0xa7c0258463051e 0xa5c4ee8454852f)))) (q (q (q (w 0xebc4684297875e 0x125a14bc04b052e 0x12c1eb895d042e 0xa4c2ee429f875e) (w 0xa5c002828f07ee 0x17761d7829f08aa 0x118c2ee81a913b5 0x12c14b829f089e)) (q (w 0xf4c4aa404b875e 0x25140fc844f08ca 0xf2c0c680570352 0xa5e025870d075e) (w 0x5ac0d5429f914e 0x14c2453c2970bbb 0x23461e581fb02f6 0xc1c14f88cb12ed))) (q (q (w 0x172c25683170eb6 0xa5c46884550632 0x232e02583af0b82 0x15424edc9cd0869) (w 0x14c44068085100e 0x232c20e82a70556 0x6f42df89db0baa 0xa7c45389450372)) (q (w 0x6340b7819b052e 0x12c38683af0796 0x103c4d08944852f 0x12c38683cb031a) (w 0xa7e1d7829707e2 0x2142a888f50fc5 0x5bc46887fd0582 0xa5c1fb804b0796))))))) (q (q (q (q (q (q (w 0x113c2df841d075e 0x1c3415382ab08da 0x70c0b585d50096 0xfc414f84150392) (w 0x1c341eb83af052e 0x12c38683d30096 0x726112834c8097 0x194a112c2bd05bd)) (q (w 0x15ea14bc8430ec2 0x161a14fc64706ae 0x1ada2dfc35306ae 0x16fe2df859306aa) (w 0x1d86346835d0b05 0x82c22480a903f9 0x16fc3b086988153 0x16441aa86b48893))) (q (q (w 0x1d8606585c88b7f 0x17443f1c04b0bad 0x125a403c47108de 0x1732406c3470546) (w 0x1cd639a8551027e 0x13ca421c0af01c9 0x1cba453c51d00ce 0x4dc13c48cb8846)) (q (w 0x8fc42148d184ba 0x276e15580e4928b 0x21b2485c7351215 0x3c30749dd89b6) (w 0x277e17a88cc8c1f 0x13aa3bdc4d50ef5 0xe343d144eb89ae 0x21be1c7886e8f47)))) (q (q (q (w 0x1c9a4c2c3911309 0x46c49b47278722 0x99e26a8266926f 0x143247bc38911ed) (w 0x12ac449450d89c6 0x1e661c687989127 0xffa0ffc4a303fd 0x136c25b43ff89ca)) (q (w 0x278e26b886c93c3 0xdaa492c4df1249 0x53c0b849e5871a 0x25f61ca897c82e3) (w 0xcf24f3c4171165 0x137c1d049e98726 0x24a61ca892893d7 0x24ba1c3c79f070d))) (q (q (w 0x127c4c2479f89c2 0xe261c4850c925f 0x7fa286c4231125 0xe144c341ff89ba) (w 0x1cae26d872a9127 0x245a438c42110e1 0x139c4364917871e 0x249609e892490db)) (q (w 0x23724c2c49d13cd 0x139438c48dd88ea 0xe361c6888a93cf 0x25b23f9c4e70fe5) (w 0x11b4227488b88ee 0xd3e010834e92db 0x19244f6c26b13c1 0x125c11487d693df))))) (q (q (q (q (w 0x27c4432864693e3 0x15ec08c83750c92 0x51c318859f01fe 0x224207fc2a3028a) (w 0xaf437a48658832 0x27a614489e89123 0x27c634482890d9d 0x27ce16f82af13c9)) (q (w 0x6aa4fac2e905a9 0xfc44fbc3ef00ae 0x25dc02b88ba93f3 0xc244f248bb8f1e) (w 0x27ee20a83f093cb 0x24006800f0a89 0xabc159883e93fb 0x27fe16086f4907f))) (q (q (w 0x22623b0c7610ae5 0xdb41a34a0188d2 0x34007815c9407 0x3c0ab4a058012) (w 0x15ac1768684940f 0xc9e15383269413 0x13ca452c3131149 0x24fa074c0eb01d2)) (q (w 0xe242ea40eb860e 0x282e0268530927f 0x282a3d1c3570f45 0x32c2b94a0b8042) (w 0x283e0f18550941b 0x24d61b38935096d 0x9a2508c4190ba1 0xd4c1ce42698512)))) (q (q (q (w 0x285602585d29427 0x8ec5024a178bae 0x15c4104a19846e 0x115c4644a1b80a6) (w 0xcee19d81149193 0x3c00680090a8d 0x3c0048158943b 0x3400485ec943f)) (q (w 0x108c3634a21801e 0x3b42d44a23884e 0x289e0898727144b 0x1a72514c06103a5) (w 0x94a515c67b0566 0x216c2c54a2d8956 0x289607c8a24945f 0x1902518c2b30a91))) (q (q (w 0xe7a519c4a70946 0x243b34a3589be 0x165a51bc00d001e 0x171a51cc0f101f2) (w 0x18da51dc38f0722 0x28f62bd85c10172 0x3400780090a65 0x24f6007893c947f)) (q (w 0x1c9a520c0611195 0x10da521c0610256 0xa843724a4585fa 0x29261cb82d6948f) (w 0x292e119812513cd 0x10ca526c2891491 0x3240ac443385fa 0x119c3d04a4f818a)))))) (q (q (q (q (q (w 0x1bc33d4a51852e 0x2956030811494a7 0x134a52bc3d1092d 0x1ba432d4a59840a) (w 0x248c13a481d903a 0x108c3404a5b875a 0x138436d4a5d8852 0xfec2864a5f89ca)) (q (w 0xa2421282d494c3 0x964116827494c7 0x139c4094a658986 0x3e4030811294cf) (w 0x29ae02f872694d3 0x5d2536c0610b91 0x5e0e781d1002e 0x892537c2af0a91))) (q (q (w 0x140c00b4a7180be 0x277431b401789de 0x29ce12b827489df 0x1f5253ac22913cd) (w 0x105c4754a7780e6 0x29ee0cd882e94f3 0x22a253ec2bf004d 0x120413b4a7f857a)) (q (w 0x120426384b68903 0x1c415f82de8903 0x97c25088d69503 0x2a0e07b84e891af) (w 0x22ba542c1d713b9 0x136c13b48af857a 0x1fc41d24a8784be 0x2a2607685a68fe3)))) (q (q (q (w 0x1a2a545c3050869 0x262e15782bd1316 0x2a363b782bd0eb5 0xe92547c3010749) (w 0x4a41ff4a918232 0x1a34547855e9527 0x2a5608c812d0252 0x1c0254bc31b08a9)) (q (w 0x10443e3438b8716 0x2a6e27382789533 0x215a54ec4e504f5 0x139c4684a9f88c2) (w 0x8141ba875a9543 0x2a961ed89b69547 0x169a553c4ab0d25 0x129c34b48d191a2))) (q (q (w 0x2aae21384d29553 0x116a556c1e113b9 0x1432557c25f09b6 0xfe42864ab1874e) (w 0x2ad61eb84969567 0x17ea55bc3050749 0x3cc541498b9316 0x268e27389a29507)) (q (w 0xe9c1d7850d0d25 0x26f41fc837910c6 0xfda55cc69108c2 0x19c278437186e2) (w 0x102c21a4abb80d6 0x2afe1d7895c957b 0x24d2560c2f9086d 0x1a5249ac4a101f2))))) (q (q (q (q (w 0x139c52c4ac3955a 0x12042694a598d1a 0x1a4c0cd898a958b 0x19dc21386910846) (w 0x1ff437a498b8852 0x2b2615e87c5158f 0xebc4c588d70d16 0x10a434986910cee)) (q (w 0x187431b8423084e 0x4b410284a1158a 0x139c12f86990b92 0x235e34d868d0c6e) (w 0x18dc4c5c25f0ef5 0x1a6c46b86970d32 0x3e43b9893491af 0x8ec2f849358942))) (q (q (w 0xf6c21b423b846e 0x6e40e183f2958b 0x139c12f86149597 0x172409689dc959b) (w 0x2b3e31b868d0d36 0x77c56283030abd 0x235c30e8acf03ae 0x2b3e1818ac491af)) (q (w 0x187446b86150d29 0x1a6c12f85c9025a 0x235e31b868d09ce 0x94c12780970509) (w 0x93e059890c812f 0x18ba043c05d010d 0x235c3274285884e 0x2b4609685c891af)))) (q (q (q (w 0x846108820d097d 0x25d242ec85d0d2d 0x1fd24bac69708de 0x1f2c26947f589ce) (w 0x2b56237869695a7 0x1a5a56bc0c30ea5 0x8a43fa4ad98c5e 0x28023fac40b0f8e)) (q (w 0x1a5256dc5f10382 0x139c11487f50e32 0x119445e47f58d1a 0x27dc3ff48bd89ce) (w 0x1f1c0eb88bd0766 0x102c327868d02d6 0x299c34648bd91ae 0x2b761728a3493ef))) (q (q (w 0x8142f881930e92 0x89a56fc8d70d1a 0x45405981d302de 0x23461bc88d095c3) (w 0x111c2e4806115c1 0x7a43ff88990abe 0x75c56f81b90382 0x1a4421388d7040a)) (q (w 0x1fd434c87c70c3a 0x187446b840b0c9e 0x6ec5004447917a 0x1ffc1f780570356) (w 0x102c45e84470766 0xebc4d0444791ae 0x22f618188108feb 0x2af256fc40b03da)))))))) (q (q (q (q (q (q (q (w 0x5a40b58adf15ba 0x2b7646b868d040a 0x22ee20588bb0f8d 0xf540c382b50e91) (w 0x2b743e388bb15b6 0x235c34c840b088e 0x22ee0f089f6888f 0x1a2c34684e711a1)) (q (w 0x1c940f089cf095a 0x111c34a8637083a 0x81434688d70c3a 0x5e44ae48d18c9e) (w 0x27de3fa83af0be2 0x103c4ae8a7b0f1d 0x78420e83af13ee 0x107446889750d2a))) (q (q (w 0x81431b84470d2a 0x235c327868d09ce 0x233a223c6990c3a 0x12ac34684e7040a) (w 0x234634984230c6e 0x108c31b84ab14b1 0x299c55984be92eb 0x18dc23289a1074e)) (q (w 0xfac16684089343 0x96c00b49f78a1a 0x26842f8817f1536 0x17bc347897514ca) (w 0x68c21186990d1a 0x7420bfc3bd0c6e 0x2a640f4855f14da 0x18dc0d1842302fe)))) (q (q (q (w 0x1a34273820510ba 0x18dc21184ab0d32 0xf1c1fc8ab082ff 0x10c61ea81790862) (w 0x21761e98303086d 0x5fc0eb81df0abe 0x5a0bfc8d10d26 0x9ea4bac1a30846)) (q (w 0x96c0f089750462 0x139c1de861504b2 0x17bc31b86990d2a 0x1a4c468817f0d1e) (w 0x235c346864f088e 0x204c4de417f8c3a 0x18dc56c840b09ce 0x2af2223c69109ce))) (q (q (w 0x139c22381d7112e 0x8ea223c691084e 0x226623085051132 0x109c13c825715a6) (w 0x1412468c6370956 0x14ec204497588b6 0x14341f584f5059a 0x1a5c1d4880b03ea)) (q (w 0x12c42f7868f12ea 0x68c25584270856 0x23440ec81db0c6e 0x1a5c1d489f683eb) (w 0x96427a88990a76 0x76c0ec81f504ae 0x1a4c25581a311a2 0x1a3c3488427088e))))) (q (q (q (q (w 0x12c427386370bde 0x225c3a441f58856 0xb360fa83d109ce 0x272c20884310be1) (w 0x26d431b827903ae 0x267a218c69307a2 0x22dc1e285f10822 0x9742d38ab9076a)) (q (w 0x26d4166843104ae 0x18dc0fa83bd07a2 0x7d634684e7040a 0x5fc0fa88bb0d29) (w 0xb3646b861d0c9e 0x18dc11d850515b1 0x1a4434684e7040a 0x103c4de8ad88477))) (q (q (w 0x81431b86910476 0x1a5420e868d09ce 0x78454d423b83ea 0x78427389708863) (w 0xb3411d83d7092e 0x5fc0fa86950d1a 0x8ee30e864f11ae 0x218a166c1e114cd)) (q (w 0x169c56c846106f2 0x1a441d8827904ba 0x111e34a81e1083a 0x78420e882f078d) (w 0xed41eb81f50d2a 0x10c412e85a71572 0x68c1668447077a 0x7d434a823b0d26)))) (q (q (q (w 0x81431b861d02fe 0x235c327868d09ce 0x7d611e8ab482ff 0x193c3468ad102fd) (w 0x8ee277864e82ff 0x160c166c1470749 0x9dc2af8233060a 0x1a5412f84db0e56)) (q (w 0x18dc34d817f155a 0xf1e30e86990c9e 0x125a218c06f0e4d 0x5141d2444788b6) (w 0x8ec34d445b85f6 0x157c1828ac48477 0x193c11d81d703be 0x2b0c30e83c702fe))) (q (q (w 0x187432786370d36 0xf1e0fd893a8477 0x157c17d8a6f05bd 0x17c03780610cee) (w 0x18dc2e487270c3a 0x5fc1ba817f0d16 0x2a542e4417f8476 0x210a0bfc64f02fe)) (q (w 0x1f24363423b846a 0x127c35144ef8e46 0x11dc36f449f893a 0xf5452244f588e6) (w 0x160e211888a8a77 0x1eb42ea804b1421 0x127424d86d28bdf 0x1ec402587ae8c3b)))))) (q (q (q (q (q (w 0x1ec61f084968e47 0x170c04d892b0229 0x108420b86828f93 0x157417485689017) (w 0x109c33f482f931a 0x7ac21b48978852 0x22ee17e83dd1133 0x287a468c8f70c99)) (q (w 0x8fc24a48d7801a 0x1184431493b88ce 0xcbe197836692eb 0xc8c165806b114d) (w 0xd9c1b488390616 0x1294077839f073a 0x7a40f5860e8617 0xe741978110914f))) (q (q (w 0x26360f086b2865f 0x1a0a0f8c1df03e1 0x10da4d0c429083a 0x1942ac49cb87be) (w 0x245c2e949f78c9a 0x287e41c85a09423 0x29662d9826b0db9 0x29962d980ef0d49)) (q (w 0x125a29bc4e90a6d 0x139c3274a678fba 0x20e42db4a7b8d1a 0x3e4256832e952b) (w 0x2a6e50b85d0865f 0x3c633c80f10b49 0x1aaa451c25d1145 0x1843934ab18942)))) (q (q (q (w 0x94c0e587269567 0x12b407c825f13ba 0x24ac39386508397 0x73a55cc6310b86) (w 0x7a40434ac38306 0xe7c1658368810f 0x1cc0bd896095a3 0x166a4b0c031018e)) (q (w 0x1c6452c4ad386a6 0x82c307471984ee 0x1b74250864294b3 0x2b6e253868495b3) (w 0x36a56ec88f0c85 0x77c5204adf815e 0x2ac62568ab095c3 0x10da3fbc7f70da9))) (q (q (w 0x11bc3424ae387aa 0xde11c803695cb 0x2b9e207826f1379 0x14ea057c0af01bd) (w 0xf7c522453b83d6 0x16c04143df83d6 0x2bae272861495d3 0x153a576c5250d5d)) (q (w 0x1a62577c137027e 0x14c256ac4f515aa 0x12a436b4af18186 0x1a0a24fc49f0d56) (w 0xe22579c68107f6 0x9b44a14af5826e 0x11dc3654af784de 0x17423e5c7cb0d22))))) (q (q (q (q (w 0x150257cc5d908e2 0x2bee0068009001e 0x7a57ec03915d1 0x109c292401f8316) (w 0x2bfe09085a08317 0x18c212ac1a304a9 0x6e446b4b01894e 0x250c2558a1c9607)) (q (w 0x191425586d2960b 0x128c36b4b079466 0x174c53485669613 0x29a42ae4b0b8c82) (w 0x12ac3404a698b8e 0x12ac36a4b0d8c6a 0x283c2ea4b0f8c8e 0x2c463078a96941f))) (q (q (w 0x1922589c4a10c81 0x1a0258ac4ab093a 0x1b4258bc6351196 0x176a58cc6430346) (w 0x176a58dc6490e4e 0x170258ec5d3093a 0x170258fc63500de 0x11d43634b219196)) (q (w 0x2c9625385d69647 0x134c3aecab10eb9 0x167c41c86389563 0x170425685ca9073) (w 0x250c2508612964f 0x129c25086e09653 0x192424d86449657 0x11cc3434b2d9656)))) (q (q (q (w 0x2a265448636965f 0x2432585cb0b0d45 0x4f432d4b318232 0x12b43224b338b1e) (w 0x49c2be4b35894a 0x129c3534b37825a 0x15ca59acb350c72 0x15ea59cc12d027a)) (q (w 0x2c4259dc585095a 0x17d2588c00f140a 0x2cf6007800d0012 0x44259fc0b90b25) (w 0x1bc4be4b419232 0x16041ae86869687 0x1e9625487a4968b 0x191a5a3c4310d49))) (q (q (w 0x6fc4bb4b4986ba 0xd743714b4b8bf6 0x2d242bd4b4d8b2a 0x160448c885a9693) (w 0x17c623985f0969f 0x35a5a8c3890d49 0xba4383402f805e 0xe641ce839f168a)) (q (w 0x19de597867681af 0x2cbe34584790d41 0x2d4e34d84790d9d 0x1a2a5aac3550b15) (w 0x1b6a345c6a908e6 0x2c4a5abc69508e6 0xaf43e24b13962a 0x2d6e307878c96b3))))))) (q (q (q (q (q (q (w 0x190a5a0c8fd1681 0x27e25aec6d10956 0x1ff44ff49f98816 0x187458486e096bf) (w 0x2c5458986d68c3b 0x18fc25586c69613 0x216642c837296c3 0xe2e5a4838b1351)) (q (w 0x1aaa58dcb1b0d55 0x263a5b1c64901f2 0x191a481cb491206 0x155a4c7c63f08e2) (w 0x444030856101f2 0x33c0ae4b65822a 0x11c43654b67819a 0x11d436f4b6988de))) (q (q (w 0x2db6237856c96d7 0x29f43b64b6f8ad6 0xc3415389051332 0x1bc4fa430d92ba) (w 0x2da45b586cc94fb 0x1b6a5b8c4d316d7 0x2b943434b7388de 0x2dd623a86c895cb)) (q (w 0x2dde33f84750d09 0x281a553caa70c6d 0x134a503c00d0012 0x2dee5b58b799446) (w 0x2df631a84ad0cf1 0x7f25bfc29312c5 0x14942e8420b8416 0x2e0e52a854c9703)))) (q (q (q (w 0xb525c2cb2d09a5 0x109c26981d3077e 0xac0be43bf83c6 0x21d448685a88057) (w 0x2e265548636970f 0x17225c5c15907ed 0x13ac3524b8d88ee 0x1b2423c869489d7)) (q (w 0x16bc23c85a6971f 0x1a8423886a89723 0x2e5623886d49727 0x298a589c4b11625) (w 0x12a44384a638726 0xcee267833a90e3 0x2122500c16b1401 0x50454748498282))) (q (q (w 0x7c621481f0972f 0x2952428c12910a1 0x12a412a4a558252 0x2e6621481d084ab) (w 0xe325cdc39711f9 0x130c240438d88ee 0x22ce24d88b28903 0x9a249ac3851269)) (q (w 0x13940f242698726 0xc2e1c2830a83cb 0x1e921c2c09f1415 0x7a4567438f871e) (w 0x136626c89348727 0xc2a134c47904d1 0x6fc46b430b8242 0x17c62f889fc8f4b))))) (q (q (q (q (w 0x24d62b683570a99 0x282e31f82890c69 0x2b3e2b584a70aad 0x2e762c884a70af5) (w 0x2e7e2c684ab0af5 0x2e862ab84ad0ac1 0x1dea14fc29f0c6d 0x48c2a7426584ca)) (q (w 0x21de43b85729747 0x2e962ea811b0b65 0x2e8e43b811b1745 0x16325d3c0a308a9) (w 0x18ea5d4c69306ae 0x1a0a5d5c63706a6 0x1bbe37786c9084a 0x2eb636b841f0d9d))) (q (q (w 0x2ebe35784250cf5 0x2ec603184250ac9 0x23924bec06312f9 0x249c2e848e586a6) (w 0x1a4431f858b0b5e 0x1ae41a9869a924f 0x190420f863e8d37 0x2ed603085669767)) (q (w 0x258a5d2cba50b1d 0x11c44754bb7850e 0xc3618684fe91d7 0x23d42e98a0f1641) (w 0x78e0f186fa941f 0x1bee1a580b31735 0x18fa5dccb790135 0x15942e886a11566)))) (q (q (q (w 0x40ba4bbb884e 0x54c27e850f0a12 0xedc1dc850c8003 0x6d410181810002) (w 0x232c12a8a2d03aa 0x108433f40018346 0x80e39985d2836b 0xee631f84ad0d41)) (q (w 0x21dc2cb812f0aa1 0x1064357412f9746 0x2d3c2e344fd8d66 0x1cce59285c08a13) (w 0x21de4a184a71279 0x2c9636584a70c7d 0x2d3e31d84a70d69 0x1b645d1c4a70c85))) (q (q (w 0x1a541a986b2977b 0x129c3234bbf8db6 0x2aa45d54bc18dbe 0x2aa65a78bc106a6) (w 0x2ea25d5cbab0c8d 0xa7e14f8b0f0956 0x18ec5d4c4ab0d61 0x1abc23886b69787)) (q (w 0x28e451285ca978b 0x2e1e0598b86978f 0x216618982c310b1 0x1c1a4fdc15913f5) (w 0x1e1a5e4c6ff0832 0x10644674bcb819a 0x8cc4f348cf8d9a 0x2cdc59c85c2979b)))))) (q (q (q (q (q (w 0x4ee09d8558966f 0x15ea59cc6f91709 0x5f25c2c631027a 0x1cf4236822702d2) (w 0x2ce65b58b388e7b 0x23aa5e7cb370739 0x1bfc5a687071792 0x1c1e1cc8bcf1692)) (q (w 0x195c33088eb0c61 0x11c456686ce91d7 0x2b3647584d3131e 0x23ac566812d1701) (w 0x1c44ff4acd8136 0x1be448788ea969b 0x2f3e09687b29793 0x1be44758acd1792))) (q (q (w 0x2f262928656959b 0x1b2423886f915b9 0x2782566cacd0dba 0x134c4c7847f04be) (w 0x11c4367447f8eba 0x1be447584d308fe 0x32c1a583130eba 0x2ce4566835302fe)) (q (w 0x1be442f447f8e0e 0x1b7435286c908e2 0x32c1a5831308fe 0x2ce4566835302fe) (w 0x269c326447f8e0e 0x23ae17b82dc8e0f 0x1c415f8373068a 0x2114119854c934f)))) (q (q (q (w 0x2f342c54acd93ce 0x2ce61ae8b8295bb 0x149256bc0cb15ad 0x1be432b8b83895a) (w 0x8cc59d852497a3 0x269c3834bd393ce 0x21142ac87010ca2 0x18c42be85c306ba)) (q (w 0x1c0435047078166 0x2f565e9863f0ba2 0x15cc4d388fd0b01 0x2cc56689e70466) (w 0x23f44d38b44959b 0x2cc1ae85731672 0x3443838bd5159a 0x2cc005809b0df2))) (q (q (w 0x18d438086788e0f 0x2ce6509817e959b 0x1942383c7070196 0x1be432b86311706) (w 0x2b745e9809a968b 0x1c422f4add8136 0xb941748b7d1707 0x219c5d0871f0742)) (q (w 0x2df25e9c471108a 0x1494593828d14fa 0xd4c0bf834d050e 0x50457e4a7d97a6) (w 0x19fc172871100e2 0x224c2d783a105d2 0x134c24189e69127 0x1a84256889317ab))))) (q (q (q (q (w 0x2d1456e8a7d0c7e 0x224e383809b0df2 0xa3449589f50c99 0xd4c0bf834d050e) (w 0x261c2d249f5873a 0x2b6e56d863495bb 0xb0c3fe83890dea 0xd2c18983b3160e)) (q (w 0xe741a9817f0a4a 0x1b2c2538bd497af 0xd4c0bf834b0626 0x27d45eb863f121e) (w 0x26c37c87071126 0x4b45938b808e0f 0x15f2449c6f9168a 0xde42d0413b8276))) (q (q (w 0x224c2e1812113eb 0x4b41bc8596968b 0x1c1c4498b45026e 0x32c3c3470788fe) (w 0xd4c1ae817f0afa 0x19642de865c8f0f 0x234429284ab094e 0x18c438786510f0e)) (q (w 0x42a3c3c5e708e2 0x8e4007805d04de 0x2b401c80db046a 0x170c06181210b42) (w 0x1e1c08c8b371216 0x11fc1cc86570bce 0x17d206dc7070df2 0xec23c3c5e3095a)))) (q (q (q (w 0x7ec18c8455102e 0x2cd429087869127 0x2b5c423887691a3 0x15dc0b0816302ca) (w 0xd740bf88d11796 0x2346292839d06a6 0x219c390852116d1 0xd4c290817e968b)) (q (w 0x2d1425386cb121e 0x1be4468863f0a66 0x2c9a365c0db0e0e 0x4b42cb8b8106f2) (w 0x11fc06d86cb026e 0x2e0c32640db8df2 0x15641d082e505d2 0x10042be46cb908a))) (q (q (w 0x1b2c1a9835d02fe 0x129c32886590cba 0x18c45e484ad0956 0x1b2e1a5817e8803) (w 0x2024228470786a6 0x1c1c29284a70cba 0x179c052809f014e 0x100632b86310802)) (q (w 0x168407e8bd10ca1 0x100431885c30242 0x2bfc2e141218df2 0x1942422c0fb1013) (w 0x4842f388450e1e 0x195c31884710802 0x36c48781218df2 0x48404d86f917aa)))))))))) (q (q (q (q (q (w 0x32c53e440181b6 0xd4c1ae817f1676 0x2b721dcc3b917a6 0xe8417282e905be) (w 0x10041dc80fd00aa 0x1be404d8121009a 0x21645cf470f81b6 0x2cc0658573173a)) (q (w 0xecc1fb8b06908b 0x5fc422834b0626 0xee4387835306ba 0x1be402a80530802) (w 0xee606d81210136 0x27c05387070739 0x15da422c7870e1f 0x14f2468c09f15ae))) (q (q (w 0x29c18985e3094e 0xd740bf88d10e0e 0x1004422890f06a6 0xee606d81210772) (w 0xee409686f91701 0x165a200c0db0242 0x165a422cb2701fa 0x2114593853101f6)) (q (w 0xee409b812d0802 0xe7206dc0db0242 0x1b641618821177e 0x12ac25386a50da2) (w 0x1be41cc8525095a 0x48606d86c90c86 0x1b421dcc8fb0d91 0x100632184ab13fe)))) (q (q (q (w 0x1754200860b0d05 0x484073804d0772 0x5fa090c0db0136 0x30c14483b9908e) (w 0x2494037858f1492 0x1a0c2d9825d0baa 0xdcc15782bd06f2 0x1a9436886d90632)) (q (w 0x149425684ab094e 0x1c3c2a086430cb6 0x1be423f81210a82 0x48606d86c90136) (w 0x196c090812d0ba9 0x240c2b940db81b6 0x15ca090c0b30196 0xe2e05980cb0716))) (q (q (w 0x100605981110ec1 0x11fe31884ad0ca1 0x1c3e1d883c7160d 0x165a3b0c4a70c69) (w 0x20264048137025a 0x2116326812d0b8d 0x23ee32b812d0ba1 0x240e2f3812d0a61)) (q (w 0x1a9253ec12d08fd 0x1b8a56bc643095a 0x1c5436d4add955a 0x18b40f08aa095ff) (w 0xbdc53782dc968b 0x7442b6805f051a 0x106436a87f71482 0x1b6c31681e10d9a))))) (q (q (q (w 0x29be32387250cbe 0x1bd25b4cab30ad9 0x29bc1608b6900e2 0x191c57f84310d0e) (w 0x1aa42ec86cd0c5a 0x1bc5cc4a6f81b6 0xb0c34387f70bb2 0x2dac5378821057e)) (q (w 0x7843668aff0e4a 0x36c32f86db0c5a 0x197c20c886694df 0x1c942908b6a90cf) (w 0x1b6c537854510ce 0x146a433c0db0d9a 0x12b4323451b8662 0xde45a285b694df))) (q (q (w 0x1aa432384a10dc6 0x1aa257fc65f14de 0x2bfc36d4a6f94de 0x1762433c86701b6) (w 0x233c07386a90a36 0x146e06d86db10ce 0x16dc12e86150db5 0x191c28d80fd0c5a)) (w 0x146e43380db0cbe 0x1b6c467809f1081 0x219c06d851b0a8a 0xa37)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943730269941452245670596312761057294),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,18278953995425891386640759308260016162),(15,15436406921),(19,116009685147786),(21,126457193234599),(23,5354774024901394119219552398213126),(27,761196308224721041),(33,262466865186225991416331493382),(37,133606435250206),(67,72845455256526777952116878),(75,2474736252199820223822533220450344),(77,770094),(80,98416425255046),(84,16443400371),(85,63475173277808086433841299),(87,6789217058629136621718),(107,614090802635468669987398074400),(109,614090803520831320733774520414),(116,123615100178952994481725446),(117,14429659219),(120,8043708243427744768027),(127,8301931138016234053690),(128,138552827412575),(144,614083245004417150541842030616),(151,85772108693537),(157,684626314707599393),(166,80273610948643),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(184,2089335797133173826439968242941962),(185,9187568547372878684306),(186,1324114368224616454),(190,126455112851590),(191,1753174),(197,4722915988551550877743),(211,2150183021712667094620374800023562),(213,11544125578),(214,15704883371),(215,128654404575370),(217,16616688737389691836617105506075492358),(218,1035941171442835558),(219,139104932528309),(227,129206173802669),(228,14430027943),(229,37782289463144991374442527),(241,4169459582458711498769),(242,2535603294400219893679923673923618),(247,16107577488),(248,355820107844632593),(250,16711999641),(251,1378164161628233746),(254,133052988022930),(255,563016481593237611),(257,1053902789165694990),(258,1835103),(260,21270183535852751991829224868612243522),(261,134706416214162),(264,139104060121269),(265,950326597893447706),(274,1058466322915647630),(285,815239504021627016),(295,680093575471693855),(298,3948013091778883608607),(306,563016481592795165),(307,563016478237302816),(308,155187038290201026915322813789035655872546),(322,4722884453457950367791),(325,252563344687434976083396608006),(331,16913268865),(335,9150639020530688024665),(344,132506655146182),(346,15503859878),(347,1094498968963571890),(348,1085497266528559277),(349,12175328519691929477130),(355,8634062630277010899082),(358,123709018022033),(364,118210788909194),(389,21269980657280401574366061467044929565),(390,1089998118585032911),(391,132506990600342),(392,12470512453668838203410),(403,15638061258),(405,1135043461982847213),(406,139104396075184),(407,316941969976580766387864338463),(408,680096872194629658),(413,4390716941745265041422),(423,118211594018951),(428,8966104026352293486731),(434,118211392749703),(440,8670987648569959596187),(450,85222285762590),(451,74962256262186359060906016),(452,62128917176352),(453,614084153875497662211114139672),(454,7674777843014065389655),(455,58829979639834),(457,136905372311697),(469,194621209395299),(470,562985691509096496),(472,15705358563),(473,16242229475),(474,16242262243),(476,133605360844886),(479,21270122666335881656951870619042062350),(483,133605831172243),(492,136905574113449),(495,132505044066449),(510,36876296263881447094837295),(511,4612194960923368357905),(512,5571340095906405105688),(513,138555177189617),(514,4612230989720387518496),(515,132506655146199),(516,13429788193594314162220),(521,1135039612953886928),(536,3357663238224448061471),(537,8892393620597305114769),(540,15638126802),(543,15503909074),(544,139104932962536),(547,9187523454194013405216),(548,1117015867252736089),(557,123708950945937),(558,133055538454737),(559,1058460275534053515),(565,138555177189608),(573,15053083661530871677014),(575,14630740032),(576,4612231019407604154400),(579,139104932995280),(585,5387070839947434401853),(591,138554170359931),(599,123315008947227889232461882),(601,1135044011470176463),(620,73446855664506345412321311),(628,14351864145614343323654),(629,8855419008826009665596),(630,14647012050793696149510),(631,131957100691567),(632,14942159955973048975366),(633,15089733908562725388294),(634,136355683164247),(635,3318025),(636,3186967),(638,1080990369439408224),(639,127008023109782),(640,14462787851172166025302),(641,3186983),(642,139104933011640),(643,3219811),(644,7600761203478927884320),(646,486447590205251631),(647,34458075442046894512341010),(649,80273610948675),(650,1099011915513651410),(651,1139543212648358096),(652,3318105),(653,5030631862442650179451630627045408),(654,1837523629186318402),(655,9039481125597648658539),(656,16309215379),(658,4722915988552020713566),(659,132505581248714),(660,9298276039463637147858),(661,517963990765625373),(663,80273610948709),(664,80273610948638),(665,1035908187906162790),(667,13466420430076284846086),(668,73753441168082623845294265),(669,1085494517682217105),(670,1089951383434608754),(671,14430126287),(672,1080944184179867760),(673,702641815480746012),(674,1116972981198831736),(675,1053922586415644778),(676,50032745603103),(677,508942495175229478),(681,391845605254864921),(682,133605092409491),(699,684627416971264024),(705,4722884455656973852719),(717,563003285842886688),(734,8966176086145690189971),(735,8929233021562488823895),(750,12148105354),(751,133605361377487),(753,80273610948666),(755,80273610948672),(756,463919145969926223),(758,927821796849270862),(759,133606769811486),(760,9150548929847785488503),(762,981864992377716826),(764,4722659249284238778385),(765,1094503917571096746),(767,1089998118048161999),(769,127008761307271),(771,1121529914053189863),(773,3468343696068628963354),(775,98968060395688),(777,1135006073687965820),(778,4722875425365692899360),(782,138554707361915),(783,123615100291544634567647238),(784,117269494144196338226946082),(785,9187564043226314367183),(786,9298276039463570030802),(787,136904768807119),(788,122105197422654854925770786),(791,4722884457306845331515),(827,1117010369157455950),(837,1117012568717582426),(845,9298167937122211668057),(869,14094090326),(882,133605361377478),(883,6789122481387425939603),(884,9664602161),(885,1094498968359346327),(886,508960089509019718),(887,131956832059503),(888,531485236149411907),(889,113813010628689),(890,13893189774),(891,3468280636877081550862),(892,16108011631),(893,7933045751050718674975),(894,4722659247634904252433),(895,9150621011629736509529),(896,3468397745861227175958),(897,3579078213603831308310),(898,9150566911255912128534),(899,945838393240854617),(900,94017909022854),(901,1008859099196284955),(902,1094503917638443206),(903,1053968771339935867),(904,8855473062466563088465),(905,1080943081916342302),(906,4722915986902954598494),(907,118211460325511),(908,623994321104969183787210891296),(909,8855139778499468304443),(910,118210788794503),(911,15705260155),(912,126458199482487),(913,133604488110110),(914,136354878636151),(915,409860003831472142),(916,3579078213603831308302),(917,4611978784841914384401),(918,8892339564757392293904),(919,4058765613815044628494),(920,4058765607767663427598),(921,16241352734),(922,123154966519841),(923,3357699267020460384281),(924,1013423728900579470),(925,38690090632500384821911577),(926,76171477324290562433663110),(927,914299450141925458),(928,14430118038),(929,139104596893867),(930,4722929468561154310176),(931,68176164110400),(932,1139543212648366288),(933,1139543212648120490),(934,1139547611231568050),(935,132506252337312),(936,16712106225),(937,963850593868234838),(938,16175079584),(939,15033442334),(940,123155503915032),(941,14631485535),(942,16913219707),(943,15033442362),(944,113257952993358),(945,123159933100122),(946,1134987379708313724),(947,1008886590141939808),(948,1135039612953878753),(949,15101190304),(950,1040449725382910154),(951,14362984543),(952,778304),(953,806211407535628314),(954,1135043459901522039),(955,508933149326360590),(956,1117015867252465760),(957,68727597850684),(958,1085495067505270953),(959,136353804116026),(960,136353804115998),(961,131955220668446),(962,61357486846451205206925359),(963,981864992377716859),(964,136355683164224),(965,133055269232704),(966,1139547611231699122),(967,1094504467595583658),(968,16644055165),(969,16644055070),(970,16712081592),(971,118211460325518),(972,63228026216474),(973,139104933011688),(974,16644055153),(975,72846488431799445993488416),(976,16644833409),(977,4464630029828476837910),(978,130304208887976),(979,14362075182),(980,936862535235272838),(981,1687598),(982,131957099716638),(983,126457662529566),(984,16711614633),(985,16912441374),(986,1134992872366907451),(987,1089956879381569597),(988,76473487400253688167137486),(989,113257147269167),(990,13825335360),(991,136353267253343),(992,16711819448),(993,1089999759597133854),(994,129207784521866),(995,16175169712),(996,927793204580057110),(997,133056343752823),(998,126454307012635),(999,16108044399),(1000,139104933011697),(1001,128657893744736),(1002,1040445877024571527),(1003,562985691307573277),(1004,4501487472134567878682),(1005,4612167936026263920666),(1006,101716705247376),(1007,70124486732194071539032209),(1008,4058765613814977445902),(1009,129208119345182),(1010,15638126742),(1011,1135043453391888414),(1012,4722929468560415916061),(1013,1040455773166624934),(1014,7932649442532800020503),(1015,936862532081139847),(1016,8301971652264898035768),(1017,5050916748228279694519474439282720),(1018,1139544312159985845),(1019,136355146301483),(1020,129207784136843),(1021,1058466322848465038),(1022,129207784038539),(1023,1139543212648317098),(1024,896304297045835924),(1025,1058470171944542378),(1026,4722659249284775673885),(1027,129200737411102),(1028,10469777441),(1029,131955220668523),(1030,136903627784376),(1031,132505043845255),(1032,132506990731472),(1033,851250702679670816),(1034,14430027929),(1035,1058466323049865370),(1036,8596759265629327523896),(1037,131951059542065),(1038,131951059410991),(1039,14430101654),(1040,1094495120404332698),(1041,1040449725315760270),(1042,123709084516416),(1043,8634116677871190278351),(1044,702630265642000443),(1045,118211460325578),(1046,5276250742471822540847),(1047,1080977169931051089),(1048,968389382498336903),(1049,1085491219147604166),(1050,1103452285839556668),(1051,9187523454198040444988),(1052,8043483009567219245070),(1053,1121528813870399654),(1054,58828167438379),(1055,8707628864760642625600),(1057,6789217058629136621704),(1058,113256207859745),(1059,133605361377430),(1060,1013423726149181585),(1061,553978492321464352),(1062,1058466322915647686),(1063,1058469622188728518),(1064,4722659249833927499793),(1065,4722803383716385390617),(1066,553996086319251481),(1067,16712106153),(1068,4929207431702441391653054471987222),(1069,391830761847865369),(1070,132506654736529),(1071,563014831990120539),(1072,4501487490828413321295),(1073,1099011914909565142),(1074,544997684231815238),(1075,5030631862443388076239475308216352),(1076,1053962174002233551),(1077,1121528813870252208),(1078,4612122903329330561056),(1079,481935193209561117),(1080,481939042305957930),(1081,355801964828901393),(1082,3468253615829677219862),(1083,1089970077414260859),(1084,1040449725517127830),(1085,563003285842771994),(1086,936862535235461264),(1087,3468343687822224572433),(1088,1121498022846627984),(1089,132506655146153),(1090,8596714223584733315142),(1091,126455716831366),(1092,16712097973),(1093,4722884457307113766999),(1094,950326597893447754),(1095,4722929497701635309627),(1096,129207314800782),(1097,8966153568147553337491),(1098,127558852665479),(1099,126457662529583),(1100,1085495067505139857),(1101,4722929497701635309659),(1102,127008023109779),(1103,968388282986668167),(1104,136904701657295),(1105,4501415417289309044765),(1106,133605361377415),(1107,1085466478256726161),(1108,114363102478471),(1109,114363101986951),(1110,16712106137),(1111,8892389113150192607367),(1112,127007553347786),(1113,4612217506412920422494),(1114,932325396946477102),(1115,136904701657257),(1116,4501428942383385894943),(1117,1121528812259319953),(1118,132506990731409),(1119,1058472920723620047),(1120,4612194984015730270287),(1121,132505044336838),(1122,138555177181299),(1123,133606300934359),(1124,9039422568905612976210),(1125,481917598943272974),(1126,136905372827856),(1128,5719170782268989554712),(1129,136905506963637),(1130,133605092802707),(1131,98967590625448),(1132,136905574195431),(1133,936862535235461255),(1134,576523981403512926),(1135,62870046267194771252543623),(1136,136905506832565),(1137,1135043461848514770),(1138,4464634545523806445655),(1139,16712007833),(1140,133055538454735),(1141,932356186828841102),(1142,38690238463192241944363065),(1143,936862535503929483),(1144,133605092876435),(1145,1135044011537342695),(1146,113259361722383),(1147,508960090113040416),(1148,423388397718429725),(1149,126450683093025),(1150,3468343696068628963350),(1151,1062978719844090062),(1152,4612194960922563051549),(1153,657601420891791393),(1154,127008023134415),(1155,1121528814205984976),(1156,544971293066526745),(1157,15033565217),(1158,409860003831472150),(1159,436900846807556128),(1160,576514084724998176),(1161,436866758121570326),(1162,549492486960726042),(1163,576525630670856271),(1164,113260167282715),(1165,8966180598543021719758),(1166,131951865233435),(1167,67707520536664406315245599),(1168,1053962173532463302),(1169,1135039056150757441),(1170,544988885588344857),(1171,69521130536949836833079328),(1172,1012661248707141040763291418634),(1173,113253993013263),(1174,1139547611097555113),(1175,562999986703556637),(1176,12507189738243388162054),(1177,14430027961),(1178,9150269686874108518416),(1179,409875396927135769),(1180,391848903789723673),(1181,139104932503705),(1182,1089970077414260850),(1183,1080917242184728606),(1184,36876591452328371157786706),(1185,98967590600762),(1186,9187293788211378331784),(1187,355801414938869777),(1188,98967590600768),(1189,3357663238223441420305),(1190,8375371313497647243346),(1191,950316152130297935),(1192,4612167955270670630991),(1193,14430126265),(1194,9298253519816232853706),(1195,423388398255300637),(1196,4722803383715848519697),(1197,4722929499901060980765),(1198,15503999142),(1199,1135039063265132746),(1200,1040445323644903559),(1201,14430027799),(1202,1094503917571063974),(1203,9335137998015014060238),(1204,3468397731017753075726),(1205,1035945567341568064),(1206,9298276039463032750258),(1207,1094503917638443174),(1208,833236304170188832),(1209,15503909017),(1210,9335174031210079535318),(1211,1094504467595583690),(1212,720660063086346375),(1213,36876591452328370553708631),(1214,3210089270790290874385),(1215,9298240006267967594703),(1216,1139539913509019818),(1217,15503908999),(1218,563014832191529054),(1219,436900846807556125),(1220,626471110829865676385589772476),(1221,563016481592844347),(1222,8855446014478036377647),(1223,136354877857850),(1224,16980582581),(1225,15503909014),(1226,532351093299612825901819617354),(1227,133055538454726),(1228,133056410894551),(1229,1139544311555596466),(1230,1094507216374653143),(1231,16175169735),(1232,131955220668463),(1233,436884902009831455),(1234,132506655056082),(1235,66196621656182437818015883),(1236,9150566928848098377817),(1237,16712007849),(1238,14429634695),(1239,1139543212648227026),(1240,4501275802401184669725),(1241,136905372786914),(1242,139104932921525),(1243,132506722246832),(1244,1139543212648366305),(1245,1139543212648366256),(1246,1139547611231781052),(1247,963872035351486494),(1248,932325396946477086),(1249,1085466478122246174),(1250,134705611301043),(1251,720660063086346385),(1252,15704481822),(1253,132505111232681),(1254,16174948382),(1255,4501537039220810170433),(1256,16712081577),(1257,1139544862318485692),(1258,139104932995253),(1259,1139547611097038878),(1260,53332220059680),(1261,1049439878985752724),(1262,562985691509030944),(1263,136905372827855),(1264,563017031415767100),(1265,4612194960923368488992),(1266,4501523517975896342554),(1267,508942495779250208),(1268,4353895520541424107599),(1269,4464548966684519170080),(1270,563017031415767069),(1271,9297708516080190177309),(1272,9298194954321929101383),(1273,515045623493308057539496787994),(1274,139102918279196),(1275,927820692370874383),(1276,1139543212648317100),(1277,623994324019996159026714984582),(1278,1116991675178483832),(1279,129206508961931),(1280,9335169527061702738093),(1281,120410953310406),(1282,124806650757288),(1283,98967590600871),(1284,8929151952371149840465),(1285,1035941169831927866),(1286,118207633670168),(1287,8855491110952751194142),(1288,8633652752125667172382),(1289,4722911471757179936800),(1290,133606165790750),(1291,127001244287006),(1292,136904432885932),(1293,1094495120404078731),(1294,1053941280395296874),(1295,5755794013749990645774),(1296,927840490828922958),(1297,128658296397871),(1298,981870484633411611),(1299,65892212976519090115174414),(1300,4058499894839288782865),(1301,8265123242997524987979),(1302,481918149437243418),(1303,69518842897454578144632858),(1304,481935193209790495),(1305,15704481907),(1306,544988887534665760),(1307,1008905284121591904),(1308,85768014356507),(1309,13825204315),(1310,117657945194519),(1311,1035926881885814886),(1312,3947868970543292342289),(1313,3579078210304491118609),(1314,1085495067438088337),(1315,133605361377489),(1316,4058639521273291726862),(1317,4464621008332886630425),(1318,33249260460538089728892942),(1319,968367938397724810),(1320,134705208270977),(1321,8265069139324829949967),(1322,3468280645673778593809),(1323,136905372786872),(1324,134702188298408),(1325,76171181365643983679062064),(1326,128656685785135),(1327,136355549028417),(1328,4612194984015730008111),(1329,463918595744325646),(1330,8855419025868774957083),(1331,1121523862443753616),(1332,510074820983480556217128312864),(1333,644064778452729887),(1334,963817602411536399),(1335,136354072584312),(1336,1058466322915647503),(1337,851250702679736368),(1338,833228057832972320),(1339,1040445877024596103),(1340,4612217505313006010427),(1341,123159664664662),(1342,981852345241706527),(1343,1058466322915647623),(1344,986402681496150155),(1345,117570471193471488694116358),(1346,797205857883873312),(1347,562985691509096480),(1348,963856087935868955),(1349,1085497267669303441),(1350,129206979223647),(1351,15100805265),(1352,15101198369),(1353,4612194960923368349713),(1354,74959156740739991423148046),(1355,8966135553199758000274),(1356,139104395591853),(1357,62679277158430),(1358,508942495779258400),(1359,139104933011625),(1360,436884901942657053),(1361,16980295775),(1362,136905372737712),(1363,128657222754390),(1364,9150675054829425877081),(1365,4722915986902283436079),(1366,4612194960923368480800),(1367,833234654902837280),(1368,9298140868245044707422),(1369,3357573159633824243729),(1370,16711999672),(1371,132506251952273),(1372,981897972759781408),(1373,122406174417886809864421391),(1374,1139543212648169648),(1375,133606435250342),(1376,1085495068646301872),(1377,4058540427786295001129),(1378,136905372598448),(1379,1058470171139195019),(1380,129207784661199),(1381,129206173704365),(1382,65894057650936906430799894),(1383,133050571644944),(1384,316949525873647335261576888346),(1385,4612231007314721300512),(1386,136355683942519),(1387,131956026073200),(1388,138554572234864),(1389,133054732394574),(1390,623996737628375285744263356448),(1391,55617266144289887205113992),(1392,3947895998188370518033),(1393,1085494517749383337),(1394,1117025762320244814),(1395,9335174031210683146397),(1396,62870046285209169762017416),(1397,508942496047685664),(1398,569520122640089334239401345118),(1399,702640713217089569),(1400,689133765377703966),(1401,8855491110951476633678),(1402,508960089508945949),(1403,1139514620849135674),(1404,136354877857822),(1405,1080962878159519856),(1406,62870046285213568009879691),(1408,8255332416),(1409,98967926169768),(1410,1053941280395296891),(1411,16242262139),(1412,16913350779),(1413,70730203876448570851057696),(1414,128656685883470),(1415,136355146326136),(1416,8966099522201434030248),(1417,15704498299),(1418,16912441451),(1419,8634004010903483572238),(1420,1080992560945946667),(1421,1135026961186553870),(1422,138554169581598),(1423,113253590360079),(1424,481911551562072078),(1425,1053968764628787306),(1426,133056343007334),(1427,14630739998),(1428,1135006073687965819),(1429,138554706452539),(1430,16913416315),(1431,1035947775424913498),(1432,725129571745390614),(1433,1080947480969617441),(1434,16242131067),(1435,10201341985),(1436,7895782990826955325472),(1437,119856968982552),(1438,981883686357368922),(1439,9150269673679834308631),(1440,62265435517668605521289238),(1441,3210089279036695240729),(1443,594277109446578018561850343455),(1444,1116976276981882938),(1445,1094503917571096749),(1446,129206508986507),(1447,133055940354144),(1448,8855418993431705935904),(1449,1135033564296872055),(1450,8486186877131357364311),(1451,1117024663345487984),(1452,1058470171944542346),(1453,76473745663672969002844328),(1454,131957099815024),(1455,129207784562827),(1456,128658296496230),(1457,1135026961186545691),(1458,65891770254654724016168982),(1459,124808999395466),(1461,136355684073591),(1462,1116971880411979792),(1463,1117025758159495184),(1464,74962330076136975482339422),(1465,1117024656970113136),(1466,1080990362393010288),(1467,1089997567486255182),(1468,70730646526257543546388527),(1469,614091408131747426202332938287),(1470,119860592861262),(1471,15503908887),(1473,1058460275534078091),(1474,83569393745953),(1475,65892213233243512140726303),(1476,133055269265494),(1477,8670987639219748421766),(1478,117655731068958),(1479,1080990368768385136),(1480,1035945572509343772),(1481,1117019166055784538),(1482,1117021358435156071),(1483,123705595469969),(1484,355810761995796494),(1485,355810211233259542),(1486,133051108515864),(1487,128653062004760),(1488,119856432111632),(1489,131949650665584),(1490,1080949682677350433),(1491,1094498966211584147),(1492,1053965466362183739),(1493,1117015867252219962),(1494,1135035764393869423),(1495,1035951073422860384),(1496,8486150853280932290575),(1497,128658296397882),(1498,8633724803119682150415),(1499,14428987415),(1500,8634112124787297796190),(1501,8486484137797447180320),(1502,133057014095984),(1503,9150666047630171045977),(1504,136355683197048),(1505,128657893843040),(1506,1117019166458437728),(1507,119857236893723),(1509,14698602643),(1510,4464621008332886638617),(1511,1134974732572565537),(1514,21270122686145945190425857842619998240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba4316806f14c5 0x1b3434c89ff0d0e 0xd2c05988588d33 0x1342ec86990626) (w 0x185431646998db6 0x3ec2db825d0cbe 0x12b435486990a8a 0x146c3238b0f1782)) (q (w 0x36c32f86db10ce 0x18b609685d88a37 0x36e06d865f0a36 0x5560a981550885) (w 0x146e32b841f0cb1 0x151a02bc05711dd 0x170a34cc533083e 0xd2a420c6310e02))) (q (q (w 0x1c945dc4859863e 0x120612f848090cf 0x10c433f82f510d1 0x233e4c7847115f2) (w 0x36c04d88671772 0x263c555863e91df 0x72c2e84aff8136 0x26c42f84270cae)) (q (w 0x2aac367485f95fe 0xc3a42fc85f0136 0xd4c1ae817f0716 0x36c42f840b073a) (w 0x32c187485f91de 0x102c1ce86ff061f 0x11c432b84810d9e 0xe6457f885f0e42)))) (q (q (q (w 0x2802240c0db11de 0x6ee4fc87ff0376 0x5940ad87ff12d9 0x1a8242fc15d02b2) (w 0x1204477c09b0316 0x89c443832c8903 0x2eac1878b48910f 0x1d7438f840b073a)) (q (w 0x120406d8399095a 0x243e487865093f3 0xd4c4d4830f02fd 0x1d7438f840b121e) (w 0xc3e06d848113f2 0x120632b89410cb1 0x1f1a0c5c18b0a65 0xa1432e490f897a))) (q (q (w 0xb0c2bb42858c62 0xd7438383730196 0x26a61a9817f1796 0x109c21486f50cfd) (w 0x62c16187fd09a6 0xd4c0bf8bcb16f6 0x2dac04d83b3073a 0xde4090418b861e)) (q (w 0xd4c0bf835d0e0e 0x25ae4b5864c8243 0x5fc18989a90c49 0xc3c0c5839d06a6) (w 0x6d60da86c693f3 0xd4c0bf83130241 0xc3c0c589f9073a 0xbd44cf82da8243))))) (q (q (q (q (w 0x4820c5c40b057a 0x6ec58349f9965a 0x27e41d9812101b6 0x2cc5a089c893f3) (w 0xafc509817f108e 0xdcc22a837902b6 0x1c3e387809b0762 0x1c3c509c3131671)) (q (w 0x27e418781211612 0x4844d4839c8243 0x12845054121861e 0x284c090470f93e2) (w 0x5fa090c9f9061e 0xd4c1ae87070716 0x26c30e8b788717 0x1fe4090461d96d6))) (q (q (w 0x40a4d4c61d0766 0xd744688707014e 0x4844d4839d06a6 0x26a615e8b8a8207) (w 0x2f2c383815906e1 0xd4c1ae817f11a2 0x187408187f9073a 0x1a02081c3b30242)) (q (w 0x6d60da841f084a 0x26a1b8cab30ac9 0x2c1c5b8461d9446 0x15402686f48e0f) (w 0x6ec30e87068ff3 0x40e06d83b30206 0x1c9430ec71f1771 0x36c467861c8e0f)))) (q (q (q (w 0x1c7c477809b0e0e 0x39c30589c88c3b 0x151c25585e28c17 0x1fe43058b0c8e0f) (w 0x48404d88670e0e 0x29405384548c17 0x15f423889ce8e0f 0xe741ae86ff173e)) (q (w 0x26c511834b0196 0x1c1c1cc860b0626 0x48408183b10c3a 0x187625086888c17) (w 0x1bfe3d98b1f00de 0x3f41f9840b0705 0xe6442f805500a6 0x40c30580db0242))) (q (q (w 0xdbc5654053861e 0x221c196818f140a 0x1c1c228873d08ca 0x14c052809f014e) (w 0x40c305812101b6 0x4f42a64053861e 0x29f45934055827e 0x109c23884d3014b)) (q (w 0xbf45c140a791f6 0x26c05380528207 0xbf415f82da814f 0xc3e143896b0243) (w 0x14c04d828511f5 0xa2409085c6850b 0x18bc2e04121850e 0x109c142812d0bae)))))) (q (q (q (q (q (w 0xa16029809b11f6 0xdcc1bc82c30c49 0x5fc187833c86df 0x4b4090833c861f) (w 0xc4c0bf8353061e 0xe64485836f060e 0x48647d84711012 0xc640fd80c30155)) (q (w 0x36c14281211206 0x14c0538809166e 0x3f407d89028243 0x14c05388090242) (w 0x168409a855880a7 0xbf417040a795de 0x4d617e8a808243 0x211a142c1d70865))) (q (q (w 0x13143f4430f819a 0x1dac102436f83c2 0x174c1ca869288cb 0x18dc3ed85a68c17) (w 0xf222d3c3951512 0x18960bd829d07ae 0x19e231bc0cf1359 0x1a4e51d85cb072e)) (q (w 0x1bf214dc34d0536 0xa741d947078466 0x1415e87fb0f8a 0x1fa617988aa8fb7) (w 0x80a3fdc76f040a 0x17c039855103be 0x1dc43b784d10ff6 0x80e0bf83950f4e)))) (q (q (q (w 0x80c15e82f31151 0xd92101c76f040a 0xdd410244d1819e 0x17441cb867e8ff7) (w 0x221e092858090cf 0x1a0a101c6370405 0x1d6a467c5d5072e 0x80c14d48d18406)) (q (w 0x167a101c8d1019e 0x1bd214dc4cb13de 0x14c40f082bf105a 0x1e9c1ca85c10baa) (w 0x80c305877102fe 0x20b63b783b1078e 0xe540ae83850b79 0x16f6101817f16b2))) (q (q (w 0x23461ca89dd0b81 0x1dc40bf881d0232 0xdd43d3810108ca 0x22442de8b4d040a) (w 0x1ed44f045bd905a 0x1dc403a80ff11df 0x40422b884d08ca 0x11441ba82f306ee)) (q (w 0x5740fd831906e6 0x224410284cb16b2 0x3fe41682bd0406 0xe5411483ad0b81) (w 0x1dc40bf881d044e 0x1054080816702fa 0xdcc1f9844b06ea 0x2d7c5a6804f0f4e))))) (q (q (q (q (w 0xaf42de80ff0ff2 0x20b410182051122 0x88422a40ff8ede 0xc4c1a583130897) (w 0x14c41cb85ec8b7b 0x176c1cb8688905b 0xa6e477829a935b 0xfcc228880d0655)) (q (w 0x286c1ba8221043a 0x14841a5815d0586 0x3fc18985bd0762 0x17d207fc203040a) (w 0xb6a195c5310722 0x144170439185e6 0x8141a283908b7b 0xbcc1a285bd0723))) (q (q (w 0xcac10286930beb 0x3fc3ad8203019a 0xe4429f444b8896 0x1a4c22583b10582) (w 0x1d6c10180cd0656 0x17d4102439181fe 0x1d6c1c8881e8897 0xc5c22a439181fe)) (q (w 0xe4434945f583f6 0xe5429840ff81fe 0xe542e843918ea6 0xe542ea46918d22) (w 0x2a8c08048ef8d2a 0x17043e187a714c2 0x1a4407f817f072a 0x25fa348c60b11de)))) (q (q (q (w 0x3fc1d986911546 0x207a348c76f0eb6 0x1a4434987c3819a 0x25fe10187fb0656) (w 0x116425a84930ee1 0x1d941fd84cb098a 0x124e10185470a82 0xb743b8836f1169)) (q (w 0x32c1b681190292 0x207c179834708ca 0xddc23585430546 0x20b43b284930a8a) (w 0x80c102853d0a82 0x2f2c4bf869101fe 0x1f0c195436f8d22 0x80c1b784658d26))) (q (q (w 0x26a4416436f8d22 0x3fc1d982031796 0x80c232836f0d22 0xbcc415436f8d22) (w 0xdbc15f8691040a 0x124e1cb868488cb 0xe5e2e983970d01 0x1252249c4930bad)) (q (w 0x3fc249821d1192 0x1f941838867072e 0x7fc3df846b0872 0x26b41cb80ff0926) (w 0x119434888cf0ff6 0xa6e265829a88cb 0x119416187fb12bd 0xdbe1b780ff0766))))))) (q (q (q (q (q (q (w 0x1a441b788e90d25 0x23440bf40ff81fe 0xdd40eb81010ee2 0xa8c3a789b70232) (w 0x80c1c882bf1066 0xdbe3ad80ff040a 0xddc2eb87e70535 0x27c39e4391840a)) (q (w 0x7ec18c889308a2 0x4041b782030722 0x2a8c0bf83950ee2 0x270c533436f8eb6) (w 0x2a9425983db081a 0xdbc4ef84031112 0x5fc1ca8aa3040a 0xa34501436f81fe))) (q (q (w 0xe461b780ff0a4e 0x3341a3844b0655 0x80c1b7881f051a 0xdbe160885e8657) (w 0x1dbc195c3910655 0x114422b829a8723 0xc4c1a587710442 0xcac4d686930722)) (q (w 0x116414d87708723 0xe4424984030f7e 0xdd44d6837701fe 0x3fe1958693040a) (w 0x1dc40f085a71641 0x182c02f88ef0f4e 0x404147884d05c2 0x1d6c102837506ee)))) (q (q (q (w 0x230a080c0ff0ede 0xdd43b4828f151a 0x8143b7875b0202 0x5743f5410181fe) (w 0xa6e14c889d05b2 0xa6416cc2e100a2 0x40407f82030eda 0x233c0ff83968407)) (q (w 0x257a0ffc4930f7e 0xdb422c81ff129a 0x1b941a38493060e 0x1efc1ba89ad0526) (w 0x3fc10284cb099e 0x11aa0ffc2030202 0xdd414983d70dca 0x3fc10281ff0657))) (q (q (w 0x7fe10186930202 0xa4c101c1c90791 0x7fc1cac3d30723 0x2772080c0ff0202) (w 0xa9c10141ff8232 0x3fc3b782930407 0xbcc10240ff8202 0xb7207fc0ff0202)) (q (w 0x8cc3cf410186da 0xb760b189fa840b 0xb721a4c2950691 0xa4c37242dd82ba) (w 0x4060808346872f 0x374071820f0161 0x119607f84d28897 0x124e405841b0da1))))) (q (q (q (q (w 0x2e62262c4eb0d45 0x841a644cb8346 0x135c36d44cf804a 0x2e1c1a544eb89aa) (w 0x4a408f854e8b4f 0x1a461ff85c28c17 0x1c0408a80630ac1 0x28442e3469381fe)) (q (w 0x1a4c566475b8b96 0x3fc45c469381fe 0x1dc657c875a8edf 0x1e9e34384710cfd) (w 0xd2c3dfc3070edd 0x15242e647e78166 0x170a2a4c6b11456 0x211433d47fb90da))) (q (q (w 0x1ac409686589057 0x21160968650905b 0x19ec326813f0ab9 0x211642285ca90cf) (w 0x16a2436c82d0ba5 0x170a449c5cb023e 0x46e2d0857d0236 0x23e244ec1250ae1)) (q (w 0x3fc1ce48b581fe 0x194412f84c49173 0x226e07f889a898b 0x1eaa464c9570b61) (w 0x1d5408c814514d2 0x1542467c0ff0cf2 0x170a468c4310e56 0x2142468c8d10862)))) (q (q (q (w 0x19442b0825f09b6 0x4643d588d10b96 0x15ba3d5c755028a 0x1aac2ed88519296) (w 0x51408c88cf0f56 0x25623d5c3810eaa 0x118c46c48cf81fe 0x161c09c856291a3)) (q (w 0x2a1421a405580aa 0x1934210865891df 0x1eae3d5837c91f3 0x3fc1ce88ed1345) (w 0x2536422869c91db 0x195a3b9c77308a1 0xd2a4acc64d084a 0xe9c471497f911a))) (q (q (w 0x26a6275889a9347 0x10fa4a8c0ff12a1 0x171c2e98951060e 0x1d743df843e935b) (w 0x11c432b49ad935a 0x1dbc57c49e18cbe 0xec447183071352 0x13143d5875d135a)) (q (w 0x124c34044c58f56 0x1eac26284939016 0x202e3b7875a898b 0x257c39fc3070e7d) (w 0x1bbc4d4c3af11c6 0x13ac55849ad81fe 0x25524f7c0ff0f56 0x26a4364473f8e7e)))))) (q (q (q (q (q (w 0x1cfc21f49a981fe 0x1aec0f2473f81fe 0x1cfc32b85fd0cd6 0x27bc23889a90eba) (w 0x1cfe3d584c5135a 0xd340b5822312d9 0xebc149841512ba 0x97c32b84159236)) (q (w 0x26b44f784710e7e 0x1dca262c7ab098a 0x97c22b87bf01f2 0x197c2ec825f096e) (w 0x1eac275875d098a 0x1a7c33381e4898b 0x1a943ae825f0be6 0x1eac26286510d52))) (q (q (w 0x13161eb849083cb 0x8a41538a910e89 0xa4c22283c489d7 0x1316262843f07ae) (w 0x1bae1a586eb1019 0x20d424a84eb0921 0x2cc59883a489d7 0x20dc39fc7e5054e)) (q (w 0x7943ae84eb0b86 0x125c109895289d7 0x97c2e180f90e7e 0x3fc0f2875d09d6) (w 0x136c32d421386fa 0x1eac10984eb89ae 0x1cfe09383888427 0x4640a283ff0ac1)))) (q (q (q (w 0x8a40f38a5a87ff 0xe9418087c10ac2 0x1a940f2838107fe 0x84c328825f0f56) (w 0x1a9426b839e83cb 0x133c46f43ff81fe 0xba442283fe89af 0x1a9433c81e50d3a)) (q (w 0x26520f2c7ab0426 0x514428421381fe 0x4a44a543ff8232 0xffc1d283010ade) (w 0x1aac34483810bb6 0x7961be81e50cc2 0x22721cfc0ff073d 0x1dbc3b843ff823e))) (q (q (w 0x1dc643085d28e8b 0x1dce33c82e90d49 0x1eae34e84310b99 0x203607f89171191) (w 0x1a4a41ac0ff06cd 0x19e407885c70fda 0x24342e340f181fe 0x28e41b346938cf2)) (q (w 0x172a41bc0ff0fdb 0x1a4c04d883711fa 0xa4c183834d0166 0x20de07f871f087e) (w 0x1a1c2d2873b0b01 0x169c2e948518c9a 0x28e4406838f060e 0x1cec2d445a781fe))))) (q (q (q (q (w 0x169c35485850ca2 0x1b1e5ca86c68e77 0x2894363838f1725 0x214439d838f95f2) (w 0x2a3c097473b906e 0x21ca097c73b0232 0x169c2e58561144a 0x3c638f80f1071e)) (q (w 0x3c21c7c3010599 0x4a42ae40f192e6 0x1d022d3c64d0b8e 0x4641d2873b8196) (w 0xdec097838f01e2 0x138434340f183ca 0x1384328412f8c9a 0x297c32d480d8d52))) (q (q (w 0x93c3f2479d8f3a 0x3fc218809a906f 0xa5614a871c90a3 0x1d5408c88510f25) (w 0x3c4097880d0f3a 0x16ac08f85cc81e3 0x1d1238ec8090ca6 0x1c143e447458e3e)) (q (w 0xc1c1a580b30716 0x15241ce83950e8a 0xe2e07f80f10f42 0xe7657c8a310d8d) (w 0x2cdc1ca80eb0e89 0xe2c07887a10a92 0x11c41ca86a08717 0x1aa4351842108ca)))) (q (q (q (w 0x1e8438f838b0cf2 0x1c7c405438b81e2 0x152406b80eb0d8f 0x2dfc34940d781fe) (w 0x3fc3b787708e8b 0x10fc18387450ee3 0xe743d347458e3e 0x1dc206bc0d70e8a)) (q (w 0x2cda1cec43f060e 0x3ae2a486c701d6 0x2be44f0812d1789 0x35c415839d01d6) (w 0xe2c07887a10e3e 0x1a94422838881af 0xe2c06b86790d3a 0x108435840d781e2))) (q (q (w 0x3fc08840eb8cf6 0x2b406280dc81e3 0xe7607f89ce8717 0xa4c127c24f0699) (w 0x1002025c04b087f 0x176412e82770466 0x2cc42087010b2e 0xca41b383070696)) (q (w 0x100607f8a39095a 0x1e743c988371371 0x35c0f284010f42 0x3fc25683668803) (w 0x15265d78aec86cf 0x173407c87e70221 0x12b40f2840106f6 0x1efc28a411181fe)))))))) (q (q (q (q (q (q (q (w 0x12b40f2891b0976 0x145605980f08803 0x2e82363c293069a 0x8cc59d838f10e6) (w 0x10942388465100a 0x172c51286c70d42 0x1a74406837b0b52 0x44433c86a90ca2)) (q (w 0x28e41b3411183ca 0x1b1e5a8867886cf 0x79448d804b0816 0x1c0625684648097) (w 0x1d1607f88970135 0xcb44c481d71025 0x19445a8840b135e 0x1e843a287010cf2))) (q (q (w 0x44402581e50732 0x267c127477181ae 0x36c02986a90816 0x12c3b88af90c6e) (w 0xe643d080d703ca 0x1dba025c0ff0222 0x1d541bf4111895a 0xd1c18387ec849f)) (q (w 0x4641bf83a50542 0x1dbe07f84ad0096 0x1adc2a484010b99 0x35c0f2876f06f6) (w 0x93a200c0ff095a 0x93e3d0879d06f6 0x16a418081330ac1 0x194434e837b074a)))) (q (q (q (w 0x12c08c824f0802 0x2024025440183ca 0x15409d45498802 0x63c0c881eb01ca) (w 0x9b4084826f140a 0x23fc4d7832d1312 0x3961cc81190816 0x85c30780391085)) (q (w 0x242c59b870d031a 0xf2c20784bb089e 0x46448d83af0526 0x2be426941098732) (w 0x4ee07f86ef025a 0x3fc25689e109a5 0x46412784ad0276 0x152407281090dde))) (q (q (w 0x79406b804b0802 0x12e0258401108a 0x124428283d70a71 0x21d42e540d788c2) (w 0x2cc08c83670b52 0x124415387e5074a 0xc1c1bf80ff08c2 0x138c273865a81cb)) (q (w 0x1a7448685cc8277 0x243449f8692831b 0x2cc0c686c70166 0x1a7408885cc831b) (w 0x64411e8b368323 0xdec1ed87e5031a 0x141421c830701ca 0x79402584610922))))) (q (q (q (q (w 0x3960d188708097 0x2cca0c6c71b0cb5 0x1384330419185d2 0x165a0f2c7910dc6) (w 0x46c1ff85730262 0x93e07f87148237 0x15ba089c0ff0225 0x250a136c689119e)) (q (w 0x2ba1b3c1e903d6 0x3fc4bf43ff846a 0x18ec09685c08803 0x2cc52a45398c62) (w 0x5142e085570802 0xdf407f82ff074a 0x1904318809b0566 0x127c1c0804b0c6a))) (q (q (w 0x1526025863901fe 0x254418389a31181 0x18d432086490c86 0xfa2307c04b0a92) (w 0x124c344868115e6 0x18e4262860e87d3 0x39c08946938096 0x1c56417839e8d8f)) (q (w 0x1a9435189850d55 0x1a8407f86a908e2 0x152634985490c1e 0xacc07f888d0dd5) (w 0x183e1d886350c82 0x13ae27589230cc1 0x1a4c24f804b0c1d 0x127e02586390a92)))) (q (q (q (w 0x2674269c98f09a5 0x105424f454981fe 0x1d7424f854909a6 0x10a4324864709aa) (w 0x3fc02586350136 0x51420687dc882b 0x1d544668aa5092e 0x21ca269c2ff07b6)) (q (w 0x2cc37b45498252 0x3fc18087410aae 0x155c17683be8603 0x190c18083a5028a) (w 0x18d431884db09a6 0x170431f875d0c92 0x131424f809b163e 0x3fc02584150702))) (q (q (w 0xc0615383a485db 0xdf21dfc8891285 0xe2432142ed85da 0x18d443785c0882b) (w 0x26740848414893f 0x426176804b0c6a 0x2a52262c06f0225 0x3fc43f44d389c2)) (q (w 0x165c09985508c1f 0x18b631686b68d27 0x26a375ca0516b5 0x167a37bc0ff13ce) (w 0x12c3208639093e 0x18dc1ca8052893f 0x191c31884e101fe 0x84c321471b8c76)))))) (q (q (q (q (q (w 0x1904159863b0e36 0x18d438f849f06f6 0x84e176804b0c72 0x170458f811f12d1) (w 0x26c2cf86310c72 0x14a24fc0ff0096 0xdec31d81090c6e 0x138410982ed093e)) (q (w 0x3fc02586470c62 0x35e17680d70213 0x11845738857077d 0x42402580d7093e) (w 0x182c349404b85da 0x1a1c21086d481af 0x45607f81148213 0xe82109c0ff0679))) (q (q (w 0x3fc08b42ed81fe 0xcf607f8368822f 0xd021b4c0ff0735 0x3fc1a1434181fe) (w 0xcfe07f833e8687 0xb4a1b5c0ff06d5 0x3fc16a42d381fe 0xb4607f82d085ab)) (q (w 0x21d216bc0ff05ad 0x3fc3f9439b81fe 0xefe07f862e8743 0x255a04dc0ff0135) (w 0x3fc46e449f81fe 0x18be07f89ea8c17 0x261a31bc0ff1115 0x3fc513469381fe)))) (q (q (q (w 0x1dbe07f8a348e37 0x22ca3b8c0ff14f1 0x3fc447479181fe 0x160e07f85828f7f) (w 0x1f22197c0ff065d 0x3fc56847c981fe 0x1fb607f8a548fcf 0x14923f9c0ff10a5)) (q (w 0x3fc585452581fe 0x202e07f8b649013 0x2d02409c0ff124d 0x3fc029482f81fe) (w 0x36e07f80da80a7 0x1a9a07fc0ff17a9 0x3c241bc68510de 0x136c32e484181de))) (q (q (w 0xf6c22048538dc2 0xbfc24388528883 0x2186076811290a7 0x10d2438c28905ad) (w 0x156243ac40d1596 0x136c309487f8246 0x23340c781c31292 0x452309c2ff154a)) (q (w 0x74156488b8166 0x118c309488d804a 0x214c1ed8491092e 0x20e638d88388c27) (w 0xd02169c2af05a5 0x18408a48538512 0x157e536855e911f 0x117244ecbb705a9))))) (q (q (q (q (w 0x16d2459c3a506ea 0xddc4cc48c1972e 0x23761ad851c9193 0x241a46fc8c90b69) (w 0x274449e82ff0822 0x23f61e888f3136a 0x1ee436988370bad 0xdec1ba85b513be)) (q (w 0x1e5411b893d0822 0x1f2c45983a313a2 0x14541a548b391fa 0x22ce45984028a2b) (w 0x52447ec0cb103d 0x1c43e1853c9247 0x23a2267c923099e 0x133c179828d0202))) (q (q (w 0x4041bb88e88203 0x17c08a41018ed6 0x1f0e30a809a899f 0x1b64261865d0f6e) (w 0x248e3b581191166 0x15ac05c87ed0c55 0x50c0a2865d0b22 0x40434b876b1246)) (q (w 0xcec16a41018bae 0x1b642668a090677 0x404342806f1166 0x7d42c849238bae) (w 0x4043428b43124f 0x164249fc6970bae 0x24fc092811f1182 0x4a449148c18bae)))) (q (q (q (w 0x175c34b88c10ad6 0x237e08f88de9183 0xa1c524804903a1 0x2dc05a834d09e6) (w 0x1bc26681150166 0x1a143048671124e 0x22cc36c81e10202 0xef423e832908f6)) (q (w 0x26c2eb88c111be 0x256c2da40498cba 0x265c1ba83770dc2 0x125424b84570546) (w 0x1243e584c70986 0x1f5c2da48b38cba 0x265c1ba83770dc2 0x164409282290546))) (q (q (w 0x19742eb88b3047a 0x1b4a459c0490f96 0xdec2da883711fe 0x124423584bb06ea) (w 0x1241d981011166 0x1c1c2c840498bae 0x1b7c5b5862b12e6 0x2b5432e8b6f0252)) (q (w 0x4062eb84c30092 0x45241bc07105c1 0x9ea459c4cd113a 0x164411985d7024a) (w 0x2b5432e8b6b12e6 0x230602486df0986 0xe940a287b704ed 0x23040f086d9060a))))))) (q (q (q (q (q (q (w 0x25cc2c881250466 0x19742eb81010c56 0x1245b58ad50dbe 0x78432e40498986) (w 0x1f5415f853c8203 0x4ac08a48c185be 0x237c030809a91bf 0x23fe02486b50ad6)) (q (w 0x1a14491c06f0135 0x1f2c17b88c0924f 0x197438186449183 0x1a9c02483350d6a) (w 0xca419a88ff1182 0x4b432e47038bae 0x230608a80490d6a 0x230402f8703124d))) (q (q (w 0x1b9a381c3350bae 0xe6c2da86e78282 0x30c32e812d0c8a 0xe6e02486b5047a) (w 0xe6c2b5806111bd 0x16fc19a87030c56 0x175c02486b509ea 0x6c04880c08737)) (q (w 0x30608a81d30226 0x304037828d0d09 0xd7c1a6852d09f2 0x1a5c26680d30196) (w 0x175c32e812d0736 0x30623e80490d6a 0x1a121afc0b501e1 0x13d62eb806f103e)))) (q (q (q (w 0x15ac48689a70d4d 0x1a5c037868500c2 0x4b405980f101ce 0x191402486b50cba) (w 0x134427a80cd0a7a 0x1a5c2eb806f0d0a 0x45406a827a89eb 0xe6c060859109ea)) (q (w 0x175c261865d025a 0x1b7a060c0490d6a 0x131c26680c101fe 0x175c261865d025a) (w 0x9ea060c0490d6a 0x197409686df0906 0x12435a85d70986 0x13d611e87948907))) (q (q (w 0x197409689710f29 0x13e602486b50986 0x89a296c06f05a9 0x175a2dfc4950152) (w 0x30436c848309f2 0x120e066853c8183 0x120a27ccaa10b69 0x23c0174483819e)) (q (w 0x23e05a84f2805f 0x34205aca850dc1 0x175a29ec0050016 0x12435a8703825a) (w 0x130c45c48c18cba 0x1ad4460839b11bf 0x30247fc6970092 0x18ac02486b506b6))))) (q (q (q (q (w 0x13dc0178aba8183 0x96c322402f80d6 0x81c117802f02be 0x1b0413d827901e2) (w 0x197426186090ce2 0x1ec46080b30c56 0x23fc06585910182 0xbe31581010bae)) (q (w 0xbc36c813511d1 0x18ac03786850906 0x2cc08a88ff0bae 0x15aa017c5d71182) (w 0x23042eb802f111e 0x6ca017c62b0166 0x244022801b0306 0x45408981d303a2))) (q (q (w 0xc5443c4101840e 0x12446f86b48307 0x81e01585be8367 0x40613d810104f1) (w 0x24400d804509e5 0x2e6c08981d303a2 0x104415c422f80de 0x1a5c017881e8573)) (q (w 0x2daa1adc1b30736 0xd2a241c1d7158a 0x164411e834d040e 0x2dac4e884830182) (w 0x6cc1cd8697005e 0xf5411c87de8183 0xbc4c9420782f2 0xf560d9839b0d2e)))) (q (q (q (w 0x22cc34b40c18182 0x175c315806f0736 0x6cc1ad868505ca 0x70c43540c18182) (w 0x3fc17641b3920e 0x5e561801681ff 0x197453a87e5092d 0x30436c802f0c56)) (q (w 0xbe1ea87cb16d6 0xba060c06f0201 0x12435a865d0e06 0x1261728368805f) (w 0x11921adc41d08c9 0x3e408b439b8852 0x120e381865c87ab 0x15ac32e81290bad))) (q (q (w 0x16fe0388ae889ef 0x2e5c2da811f0bad 0x13dc32e84830d6a 0x13de272835a8907) (w 0x120c2c881250bad 0x1bc52444838cba 0x78e20e81e28b6b 0x197a304c1230af9)) (q (w 0xabc16b467180a6 0x1f7e172862e8e07 0x18c2252c4a508c9 0x71404548b381f2) (w 0x131404d41c58382 0xe411e80e29183 0x2cc2c78569028e 0x21ce078893710e6)))))) (q (q (q (q (q (w 0x1682204c5370811 0x23143094537893e 0x7960f284eb052e 0xa5e4a484e7146d) (w 0x149c146836f1241 0x1c5c1ba88e911e2 0xdbe0f287a105f2 0x13ae1ba87d111d1)) (q (w 0x10442488a51052d 0x184e0f289df07b6 0x1e540f284eb031e 0xdbc17a8ac506de) (w 0x150427285e686df 0x1c5c17082db00a2 0xd1e1a3834d0146 0x4ec35984e50ca5))) (q (q (w 0x13ac179834689d7 0x18c21a3c36f051a 0x1c9c1b7c64709c2 0x267c170805f0f26) (w 0x20343a7811905f2 0x7943d0879d06ea 0x197427086de8f2b 0x114e183830908a6)) (q (w 0x14dc270849f0b6d 0x7941ba880d06f6 0x218c32e449f8f42 0x20341d8817f0612) (w 0x138445185b68a6f 0x127c22981f30a6e 0x20341bd84c102fe 0xdd4490828f0762)))) (q (q (q (w 0x1e743d082f903ca 0x102c25d834706de 0xdbe3ce81e50f2a 0x6be0dc8057035d) (w 0x6be0d782f503dd 0x114e17a82f309d5 0x127e36c84e50cb9 0x1d1a29bc49106dd)) (q (w 0x1a9236fc64f0612 0x1b7c27286950612 0x1b7e09d81e50962 0x130436889410d91) (w 0x139424047958986 0x14dc22b86df0f2a 0x2484151879b093e 0x114c56284c30982))) (q (q (w 0x7941a3836f035e 0x12061478920835f 0x1d0a0d7c453035e 0xf8446b80e1091e) (w 0x8400e893b0162 0x1ea40a48007111a 0x123e1b781e505c2 0x123c1518881092d)) (q (w 0x7941bd83a506de 0x123e27582f309d6 0x123c20589df06dd 0x1df20d7c1af03ca) (w 0x11044ef448f87ba 0x127e0f2836f0883 0xdbc24b82a31241 0xfc455a83b28a6f))))) (q (q (q (q (w 0x14140d78537081e 0x25220d7c1e506de 0x6bc3d88afb09ca 0xdbc0db849f06de) (w 0x22041b741af83ca 0x7941bd81af074a 0x27920d7c49f09d6 0xbcc0d74537855e)) (q (w 0x125a0d7c49f09d6 0x11040f246df891e 0x1df41ba84ea8efb 0x8fc24c477d83ca) (w 0x2234407423f94a2 0xdbc3be81ae8933 0x16cc27285a0835f 0x194427286a486df))) (q (q (w 0x175427285c28efb 0x163c272857c8f2b 0x193c27286948f63 0x184a440c85b0fa3) (w 0x1e840d784eb1176 0xd1c44087b08c27 0xe3c08c879501de 0x127c1b7877d074a)) (q (w 0x794309837506f6 0x19ea0d7c453035e 0xd1e0d7864d09ce 0x67e0d2819f0811) (w 0x2d0a0d2c1e9052d 0x13943414297824a 0x1ec2204c1af0c9a 0xdec1b7838f126e)))) (q (q (q (w 0x251a229c1e509d6 0x15641bd836f01de 0x114e27581e508a6 0x127e07784c11069) (w 0x127c28ac3070a29 0xdbc1d280ef0232 0x7941bd804b08ba 0x1f441b184eb035e)) (q (w 0x4ec3a3445388a6 0x1e540f284530962 0x299408f88728277 0x13943ce87d10f2a) (w 0xdbc1ba877d0276 0xdbe0f284eb06f6 0x11741d281190a29 0x29941b781af0096))) (q (q (w 0x4ec27283750f2a 0x20d40f284eb06f6 0x1df4260879514ca 0x1394275837506f6) (w 0x124209dc1e50276 0xbfc217436f8872 0x114e17f89068873 0x1d1a24fc4bb1021)) (q (w 0xe643c984b1143e 0x4ec3d087550232 0x26c03784d303ca 0x1e4c1ba837b101a) (w 0x4ec3d087550232 0x139c2ac44d383ca 0x248c3ab44eb8ac6 0x124425d84388a2b))))))))) (q (q (q (q (q (q (q (q (w 0x79428a861387b6 0x4ea28ac4d30276 0x121e0f284d3090e 0x29ec11e897d0eb1) (w 0xa8427587c11266 0x1d5c38e84870606 0x134c09d837506f2 0x494329448783ca)) (q (w 0x1d5c3ac84eb966e 0x22dc49683b48eb3 0x4ea3bec3dd0f36 0x4ea3c9c4d313a2) (w 0x10da3cac1190eaa 0xf6c181823f034a 0x242c3c984d30276 0x1d7a0d2c7950eb2))) (q (q (w 0x1d5c0d285150e4e 0x10e211fc4870ec6 0x134c11f843987b6 0x1d5e09d81e50822) (w 0x6943ab872713ad 0x79426985150276 0x3bc1bd859e8eb3 0x1d5c4eb87590226)) (q (w 0x8fc0d2851503ca 0x134a0d2c13b09a6 0x14560f2813b13aa 0x145459e84110871) (w 0x4ec269823f0f26 0x4ee24381a503ca 0x4bc1a3861303c9 0x4be09d8409035e)))) (q (q (q (w 0x157443386fd0c35 0x2884208839308a6 0x119c3be812f0c9a 0x4ee52b822911b2) (w 0xbd40d98a051141 0x23643be84670276 0x69609784648277 0x1a6425181af88ea)) (q (w 0x2450e893d147e 0x123c233800f001a 0x10bc24b84910822 0x44a0f2c79b0e92) (w 0xf6c0f2423f80c2 0x186a0f2c2f50276 0x129c2324347912e 0x1a141a386350813))) (q (q (w 0x4ec3a8846116ee 0xfd209dc1e5025e 0x2df4207874306da 0x113411b81951442) (w 0xd1e282879b08c2 0x286221ccb0d15b6 0x29cc4de4487881e 0x193409781e1090e)) (q (w 0x141430d82290766 0x1a0c58684390766 0xebc1a344398276 0xd1e21c8b0d15b6) (w 0xf1221cc47908c9 0x2df423243c58542 0x123e08f85a4890f 0xb5a19cc33901e1))))) (q (q (q (q (w 0x10d219bc117066e 0x17c08944a385fa 0x145601080dc89a7 0xb82166c2fb0599) (w 0x1d52309c2f7051e 0x108c232461b8286 0x11923a1c49d0d33 0xd4428e4757884e)) (q (w 0x147609782ec86a3 0x12e23acc42508c9 0x1b423afc25f0942 0x36401d47639196) (w 0xb840c4807f003a 0xe9424b82ad0792 0x150201dc3d7051e 0x194203fc0cd019e))) (q (q (w 0x3bc19e40d99126 0xcf621181a48313 0xf2635280f90c85 0x9fc14183e70cd9) (w 0x1e4e23a802e8efb 0x2c1a3cac2bf0de9 0x1d5a3cecb35044a 0xbc0d247a1825e)) (q (w 0x1f461a988b88f63 0x203659683751669 0x20341bc84f90d69 0x26a27cc645166a) (w 0x1ad6097802f06b6 0x1b4c439c40b133d 0x1b8417e82e1067a 0x1ad436c809b0396)))) (q (q (q (w 0xbc24185d70c8a 0x19142eb848314d6 0x29143a480b49103 0x2d6442683b30786) (w 0x4d417e86450906 0x2d419e86d2816b 0xbc04d88810d4e 0x26a353c6b50db2)) (q (w 0xbc3698881867a 0x20441d981ba8da7 0x1b8420582f513be 0x1914241809b0e56) (w 0x1b64353856b0da6 0x10a43d8456b8d6a 0x19742b586850136 0x1e7445487088ad7))) (q (q (w 0xfcc32e80b505ea 0x2c1c2058b35057a 0x74205ac56b165a 0x92413c46a78992) (w 0x926260806f0d4e 0x93408946b58c56 0x120c0eb86b48da7 0x19742b587330c8a)) (q (w 0x2cac19680b50d0a 0x2d62b58b070c8a 0x92235ac24b1095 0xaf456346e183c2) (w 0x18563db86148e13 0x2cac31581e109f1 0x1b6432e856b0c8a 0xd4c47b40b5816a)))))) (q (q (q (q (q (w 0x15ae01a80e089f3 0x1d22315c141138d 0x18d2322cabd0326 0x3023cec09b098a) (w 0x402060c4c90982 0x13041cf47b180c2 0x21141bd869c8f6f 0xd4c176484581b2)) (q (w 0x223637c84649097 0x224e0e188cd03dd 0x2cdc2c384eb0b99 0xbe23b802e89d7) (w 0x19242dc88610bb5 0x93e238824e9147 0x12b435c83790d39 0x2dac23248bb8942))) (q (q (w 0x18fc25086ce91af 0x23fe256869c91bf 0x24ba483c145151d 0x175219cc0ef0672) (w 0x8a419c87c314ae 0x1762493c7d704d6 0x249e23989270672 0x11e449383390ba1)) (q (w 0x249c19c85c2924f 0x7c0714339825e 0x8f448680b3044e 0xca439287370b16) (w 0x131c12881f308f2 0x11e432b825f01f2 0x7c0a18a2e803f 0xcbc35783391722)))) (q (q (q (w 0x174419484c301f2 0x11e459786cf08f2 0x155c51485c0803f 0x5f401588da8673) (w 0x18449a855e8057 0xbd42de88c28abf 0xa6446a48db8532 0x221e44385c691ab)) (q (w 0x1562493c2fb0ab1 0x8f42b5488f911e 0xcc148802c925b 0x24ce039880e805b) (w 0x24d631884ab0cb1 0x5fc1a98ba91755 0x131c19f493d88fa 0x122c587493f8172))) (q (q (w 0x122e228845708c2 0x131c260893f060e 0x24fe4e48b09160e 0x24fc0bf83130915) (w 0x2c2458384c70982 0x122e1148b9f0e3e 0xadc37282930761 0xec2372c71f160e)) (q (w 0xa7c3c6879b07ae 0x2c24583848b0dca 0x2c242828b068917 0x8cc49f448b8916) (w 0x2c3c5cf8aa7053e 0x122e372848b126a 0x2c1c49fc23d0a09 0x1ea2245c48b1612))))) (q (q (q (q (w 0x12ac31d4941906e 0x251e49a882d025a 0x252e2ab84ab0acd 0x2c3c1ba86e51279) (w 0x122e584871f0916 0x2f0c24584c11171 0x1c7c4e48375128e 0x12ac2d8448b9612)) (q (w 0x4dc49a46e58b3e 0x170c08e8558928f 0x2bc208ec0d70b42 0x11842264951818e) (w 0xee179803a889b 0x81a296c4290a59 0x10a42da420783d6 0x14e26f80528b6b))) (q (q (w 0xbb224cc2f50931 0x11dc25244e389c6 0x19c60978670894b 0x214a0d3c151034d) (w 0x144a0485388f2 0x49e09387f29283 0x1f0a3f9c4dd0919 0x5440cf44e589ca)) (q (w 0x8be214822e833f 0x23b2134c42504d1 0x138423244e789ce 0x1f0e097827889c3) (w 0x93a029c47d00a5 0x136c3af424f89ba 0x1376063892c89b7 0x2185c4df0615)))) (q (q (q (w 0x12ac319400181f2 0xcc0cc44df8cda 0x23b626782e08ebf 0x191a496c0e709a5) (w 0x2e42c2495390c2 0x204e23c881292af 0x256e35c84a10c75 0x25a62e884790b91)) (q (w 0x25c623c801f0c7d 0x18ea4becbbb08c9 0x1fec2ed497f970a 0x3e431a47fb8b82) (w 0x18fa4c2c5c70cf2 0x1c524c3c6a10862 0x18b432f47159216 0x17040728a148c5b))) (q (q (w 0x1ae2072c5c70b96 0x79c2a8498993ba 0x79e3fd85c30baa 0x1fee21a8193085d) (w 0x1a0a4caca530b99 0x19224d1c5d500de 0x1ed63da859f04d6 0x1582273c25f09cd)) (q (w 0xc741b949a783be 0x170c4858114863b 0xb6c02f82f305ee 0x19341a680b305c6) (w 0xfbc3d283f69353 0x1e96152808487df 0x195a4d6c4170349 0x2cd24d7c65b0832))))))) (q (q (q (q (q (q (w 0x2e124e7cb2d06f2 0x2ef41c484830812 0xa9c151884d15b6 0x8341ba89d3169e) (w 0x130449d81b70922 0x2c1c59a84c70992 0x21da0dbcb2d08ce 0xecc5968b071302)) (q (w 0x2e7439f8732841b 0x2b6c5de87e5149e 0x2b3a233cb070352 0x298c02f8065010a) (w 0x2c0c0de84671712 0x2b6c174809b041a 0xf84592884d10ee 0xf5c15382a30556))) (q (q (w 0x2c1c59a880d169e 0x18c2032cbbd036e 0x19720dec59f15ea 0x6f2106c4830c2a) (w 0x273c260820d094e 0x2cd45968375169e 0x6f604d8adb177a 0x6f45ac86270765)) (q (w 0x6dc43b80650352 0x19720d4cb35160e 0x6f2106c631094e 0x103c0d483f3057a) (w 0x2c1c59681b710ee 0x1944d541a9966a 0x2bbc1cf40658352 0x26e41728303169e)))) (q (q (q (w 0x102c10683db119a 0x2c1c59689cf00ca 0xf6c3cd80658982 0x6de2068b288353) (w 0x2a9424b88cd031e 0x6a458483db05fe 0x119e45d863a837b 0x119c3db82d110cd)) (q (w 0xb94523817f0e1e 0x1e3c4ef842f055e 0x2c0c0f481c31596 0x194264818f1652) (w 0x63e584875d07b6 0x1544bf84a10cc1 0x9b6260826c80ab 0xbd421b818f092d))) (q (q (w 0x226459442d187b6 0x119e1ed83930606 0x12842ab88cf0c69 0x1f1a136c4c104da) (w 0x125c0c78241036e 0xf6c168826d00aa 0xe0c233895b1612 0x124202ac1a9037a)) (q (w 0x1941ed805508c6 0x215c11b86ea80ab 0x1c7c207818f8a0a 0x6de03281a988c2) (w 0x63e0328461031d 0x64645c819106d1 0xee20c7c40f031d 0x251c245821910aa))))) (q (q (q (q (w 0x6dc1ba8bc30dca 0x141403289bd031e 0x1944de818f173e 0x6a20c7c065127e) (w 0x1944de818f06f2 0x21341c48346831f 0x12c432d8747126a 0x6a6260827706c6)) (q (w 0x16ac32981330ac5 0x6a408c81c5014e 0x8a412b805506ea 0x1e6c15582a3054e) (w 0x118442b86eb04de 0x63c03284bd0422 0xdfc3f8847e814f 0xa9c375826f014e))) (q (q (w 0x8a4108879b10ae 0x95c03284610982 0x194282818f097a 0x1654250857a814f) (w 0x4f40c8864c831f 0x1541aa84c110aa 0xa8c58482a7109a 0x1943ae88c702fe)) (q (w 0x1eca0c8c0a7031e 0xa8c4268119105e 0x26c15383a50eba 0x2e43d941a99612) (w 0x6444ad83770352 0x1d74463817f031e 0xd820c8c0a700ca 0x2cc1a183410646)))) (q (q (q (w 0x14d4058851901c2 0xf041d383ab078e 0x131c264839906ee 0xf3458a843b08fa) (w 0x213438788df0556 0x231c0bf82a3054e 0x34c23183d70eba 0x29c58484950322)) (q (w 0x130438a41a980ca 0x58c16183f4836f 0x22c06381c31606 0x6dc0a0805d01c6) (w 0x13241e083a7078e 0x2ca4584875d098e 0x1540d4838312b6 0x237c1f082ab079a))) (q (q (w 0x2c24153884d0e1e 0x1d74463817f0546 0x19423183d7014e 0x18f20c8c191092a) (w 0x19320d4c6c50942 0xd620dbc65b05d2 0x187431a41bd8586 0x6460c88496838b)) (q (w 0x8de4ad8bcf0cc1 0x256c2508ad90712 0x90605381c500aa 0x63c04d81310e31) (w 0xddc2dc823d0cc2 0x29c3ae84c10482 0x64411484a100aa 0xe9408c88a28483)))))) (q (q (q (q (q (w 0x17c250837705e6 0x9043ae82bd0dea 0x1982120c0a71612 0x8dc11484a10dee) (w 0x2b6425081910482 0x18c211bc055014e 0xb941124241825a 0x17c1c4839f0c6a)) (q (w 0x9be059884684db 0x2cc423823d1479 0x9043ae8065022a 0x8dc4ad81910f66) (w 0x1ecc120826d014e 0x2c243ae84c112b6 0x29c11b805515b2 0x19243eb863080ab))) (q (q (w 0xddc2cf81910452 0x29c11b80550eba 0x155c099863080cb 0x167c0328119151e) (w 0x1d7411b805506ee 0x71c4de4055814e 0xa1c1094065881e 0x155c250856e814f)) (q (w 0x4ae095823e8323 0x1e1a0e3c05514dd 0x360068009001e 0x8de2b982330bb1) (w 0xa3417a85bd0a4d 0xd4c452817e8483 0x23541d8845484db 0x2502168c1fb062e)))) (q (q (q (w 0x134429882f3051a 0xbcc17043478a42 0x115c4f685c286b3 0xe5c2cb8af90922) (w 0xdd41bb85db118e 0xd1e26383470096 0x1e6c248851f0bb5 0x285426384c307ae)) (q (w 0x17541a389690f02 0xd8620e809a868f 0x26a1b4c4230135 0x109c04d43ab89ee) (w 0xf06511809a8773 0xf8617c82a30e92 0x1a842d781890ba1 0xf861f086f88313))) (q (q (w 0x1be41f088730369 0xee4264818887c3 0xdec3a28833055e 0x62637c83e106ea) (w 0x12921f0c1190ed5 0x2cd40d243f5825e 0x7040e189bd005e 0x118e1ba83d70312)) (q (w 0xa8c231899702fd 0xdd40e081c3137a 0x62401781a488c7 0x70c4de8375166a) (w 0x106c0d244678382 0xec36c86850907 0xdd459a846708a6 0x7040e189bd005e))))) (q (q (q (q (w 0x46c39b859688cf 0xdd41bd85a90ae2 0x2012252c46311ce 0x14ac2c286510262) (w 0x239c24b8229094a 0xdd42338463025e 0x13061ba8638894b 0xc2441a80ef0b81)) (q (w 0x26f41ba8b350982 0xdec2cf81c10386 0x119e0bf8467094a 0x6943c9827b0cad) (w 0xdd40c48b35025e 0x8a414983a50232 0x119c4cb84970542 0x70c0eb89bd08c6))) (q (q (w 0x235a231c3750382 0xdd459a89990312 0x21a2233c463025e 0xbcc29f844507e2) (w 0x70c233804b097e 0x119e1ba81b90382 0x1296232879f038d 0x1d1c2d088b50c61)) (q (w 0x2c42b58229094a 0x5243d480070042 0xa8c41982e1055e 0x127c21781890e4a) (w 0xe643a782f90232 0x4bc1ba837b0962 0x20fc16b44a5897e 0x1d1c32689f712d6)))) (q (q (q (w 0x18fc58f8a4c8983 0x1902261c5c102fe 0x130c15782b307e6 0x1c9409787010136) (w 0x15842fc86388987 0x130c24345198b52 0x12c41cc84c10a32 0x26c097837506f6)) (q (w 0x12fc24f87250312 0x7a417f816b094a 0x6e40e081c303ae 0x3720e1c46708c6) (w 0x167a107c0e3041e 0x289431c80ef1472 0x118e42d8b3a81df 0x119e2d2825d0c99))) (q (q (w 0x14b2243c1a30d01 0x4a42b0449f850e 0x2a7c37544a58ca2 0x15a40948100897f) (w 0x1afc337812f103a 0x15f2260c65b0c0a 0x16ca261c64d1686 0xdaa28cc5d5023e)) (q (w 0x1bc25482b3066e 0x17641ab8572866f 0x1c5c16c876c8953 0x147e11985a085b3) (w 0x12a295c8870c99 0x147c2b845359042 0x16f617a8ac48a3f 0x16ac32985f90c75)))))))) (q (q (q (q (q (q (q (w 0x31406485e68c2b 0x2af432281ec8c3b 0x4bc21c86568c4f 0x11e43d044398c9e) (w 0x11fc04d86570c9e 0x1916011802512ca 0x170a342c3b90cad 0x278423244d389a6)) (q (w 0x841a686448db3 0xb941cf4645804a 0x4bc4278653109a 0xd3a375c645004a) (w 0xd444f4434f8626 0xb9c53146f788f2 0x1954318861f0dee 0xdca30fc5e50c96))) (q (q (w 0x39c30f83070e06 0x170c009805f09a6 0x193432b864f0d0a 0x2594322834f12d6) (w 0x134e3758023004a 0xddc30fc8610b41 0x194c37bc6310dd7 0x19142e1805f09a6)) (q (w 0xddc225811a89a7 0x128421c47018232 0x1c741bc86610c62 0x19141a784d30e02) (w 0x7401289650d0a 0x7600380210046 0x193400e82cf00f1 0x1542324023902e)))) (q (q (q (w 0x194c04d84270ce2 0xef400e812f06ee 0x2184318402588f2 0x1c7401c8700869f) (w 0x2e42be8861023a 0x170c07681170166 0x17c00586310b42 0xc640114117804a)) (q (w 0x8e00e81170bce 0xd3c08c89c70235 0x16842e1805f00ee 0x46c400884e80ef) (w 0x1dc43081190e3a 0x179c04e809f0c62 0x942d08023009a 0x8e2e1801d00be))) (q (q (w 0xebc3fe83c70bcd 0x8e00e80230cae 0x45427583770235 0x208405980510c3a) (w 0x193c2e1805f108e 0x27c42340258046 0x74012804d0bce 0x18c2011c0230c9e)) (q (w 0x17c05985c307aa 0x1b62012c0230ca2 0x941a54077825e 0x9600e85e7062e) (w 0x13c038874b1039 0xa344d4409d80a2 0x7403a8051059e 0x45c0388024822f))))) (q (q (q (q (w 0x162c1c78564804b 0x24040988133022f 0xddc2d783750d9e 0xf6c08c84468263) (w 0x9ac09886c90eaa 0xdd41bb86cf0b5e 0x242c1cf4131825e 0x242a099c399025e)) (q (w 0x4a42ea426b8602 0x9aa180c65b0ad2 0x186c304426b8232 0x186c2a643178ab2) (w 0xc5e18b81250252 0xa3c490887d12c9 0x212c32f434f85e6 0xd4c3ef43d5825e))) (q (q (w 0x26c3748a408873 0x259432c85590c62 0xf4432d829d02f6 0x197c23c8657112a) (w 0x1e1404d444788e6 0xf2c1d382e30c62 0x111c039829d02f6 0xa744b286590b86)) (q (w 0x1e2c23c865702f6 0x179c32784cd098e 0x134e49a8464888f 0x159632c89350d31) (w 0x182603982f71155 0x179a30ec12f0ac9 0x3e41b546098c12 0x194415783090c8b)))) (q (q (q (w 0x8342324685857a 0x119604d8427025e 0x242a269c12f09a5 0xaf432887270fd2) (w 0x170c2ac80610c62 0x26c21384d3003a 0x134c00e86f508ca 0x7604d842708ca)) (q (w 0x44c32880e70639 0x26c030826b0e4e 0x18ba135c5c30ab2 0x9ac318446586a6) (w 0x5ec1e583af112a 0x182400e8657053a 0x83434285e7088e 0x18c432783af0cba))) (q (q (w 0xa740bd83cb0b86 0x111c304801d0cae 0x4bc04d85650bce 0x77c3d8401d888e) (w 0x1a5c49c8590841b 0x25ec347426b8bae 0xeec1db869f0d82 0xd4c109429d966a)) (q (w 0xeee25285ca876f 0x111e2b480610ba9 0xd6a252c12f1119 0x4b4359435b825e) (w 0x7f22b2c35b0baa 0x7f6003893b0a0a 0x6922c8c9890c75 0x41407145d788f2)))))) (q (q (q (q (q (w 0x31c1c182ab09ba 0x89c0fe8497047a 0xaa0fec23d018e 0x5ec11e802b8f82) (w 0x1b3a0fec1fd02ee 0x11e431f82ab955a 0x1aca26ec17f171e 0x1540d2460989ee)) (q (w 0x193e02a84a48c5f 0x197627182e50fa9 0x10ac32e850509b9 0xbc0028007003a) (w 0xd560bf83550136 0x2a7232ecaad0add 0x5dc01546858452 0x8f40638625044e))) (q (q (w 0xe940a183808057 0x2a4105844d05e6 0x8f424a802b138a 0x25f2015c625000e) (w 0x116c4b8809b025e 0x1541d281190702 0x118431282f302fe 0xf6c4b884a48153)) (q (w 0xe9408c814906f6 0xbcc3f480730922 0x5fc01580550c4a 0xabc45440a98152) (w 0x8fc2a682fb13ca 0x3e4135885b0136 0x14003801d00aa 0x241c405420b82fe)))) (q (q (q (w 0x18ba135c0f101de 0x125605486250f96 0x18942e8820b0d41 0x1252054c02b0152) (w 0x2a604d80a9084e 0x2a451e826b0b81 0x13441f0809b0056 0x11e4098809a8057)) (q (w 0x189437c862f02fe 0x1c268801d0056 0x1842b740a9800a 0x22bc0f284b28417) (w 0xae167802b0152 0x1f74113850502e5 0x24cc449887d0042 0x16f414883db101e))) (q (q (w 0x22a415e80070966 0x5ce01087ee8153 0x1aac2ed87370b29 0x9ae0e586a083cb) (w 0x174224ac97102fd 0x49c2e0426b84d6 0xac097857b0c76 0x7943ab826a824f)) (q (w 0x2a42208495024e 0x7f402a809b09d6 0x1c002801d02fe 0x13440158625025e) (w 0x7f45aa40a985ea 0xac31284d102fe 0x2a4388812f05da 0x13440bf41278c4a))))) (q (q (q (q (w 0x2a4327812708f2 0x279c5c741278c4a 0x8a431280a90c9e 0xd542c541e589a2) (w 0x193c5c7817f08f2 0xac31284d103fa 0x49c0f280730152 0x1a3423c864e824f)) (q (w 0xac09386af09a2 0x2a631280a90136 0x1405484d10039 0x7f427540a9800e) (w 0x2b7a015c02b0152 0xbdc04140a9846a 0xdc004412780ba 0xc438e80a9024e))) (q (q (w 0x31c08c890b00e6 0x49e126823e8013 0x2c842e941e58d4e 0xd5617a892083fb) (w 0x1a9a0f7c07303dd 0x18962e6863b0da6 0x1a3645c86d31755 0x4bc34687130265)) (q (w 0x26c02f881b0c4a 0x191c09385d88267 0xd4c4ec41278ada 0x2af2312c6a7024e) (w 0x77c0c8894b05ea 0x79431d468d83ae 0x252a0f2c5cd0ac6 0x5fc05c87ed1266)))) (q (q (q (w 0x26c11089c906ca 0x1a3e2458935173e 0x1a5e15e82f51151 0x1d7417a89330c4d) (w 0x18940f246998d2e 0x1a3402f81c30252 0x24cc407832d1742 0x26c268817f0d32)) (q (w 0xac3ae847f164e 0x18945e141c38d2e 0x252c1ba812900c2 0xbd421a81d7114e) (w 0x122c208836502fe 0x1fea1b2c9c91612 0x64c24c443585ea 0x272c21681988933))) (q (q (w 0x2c1401984350932 0x26c10f821506ca 0x1a3c0fc80c7126a 0x70c38f8b070916) (w 0x41405840338056 0x1c063856b01c6 0x7e45828195032e 0xa7a082cb070916)) (q (w 0x292c5cf419789a2 0x2c3c49a89c9020a 0x4160198b5d0056 0x1fcc0cbc02b032d) (w 0x24d42638b9f0466 0x2d740158b0f079e 0x8e43af41998066 0x41444a8b610332))))))) (q (q (q (q (w 0x7e458281770136 0xb2082cb070916 0x6640f78177018e 0x4140c9889516c2) (w 0x122c0fc8033160a 0x206444a402d960e 0x65c119819916c2 0x24d4263812f173e)) (q (w 0x2c2082c02b161e 0x31c003856b06f2 0x252c4e481290d0a 0x2c240fc871f12c2) (w 0x2d7449a809b03c2 0x4140198b070916 0xa4401a82ac82ef 0x4643b580088327))) (q (q (w 0x2f0c49e84e2832f 0x64c5ae82e505e6 0x5dc0b383e309a2 0x65c019802b161e) (w 0x20c2016c02d020a 0x23fc31d4105819e 0x2600484ea82ef 0x5fc0e3846502ed)) (q (w 0x49c35341998012 0xbdc02f809b1036 0xcc015826d1122 0x240028007003a) (w 0xb417284d10332 0x206c0f2412785da 0x224417b805f0136 0x241728199024e)))) (q (q (q (w 0x1400384d1003a 0xbcc0978033005a 0xac554851c824f 0x20342688b4f0012) (w 0x662093c2e5024e 0x1845d0419989a2 0x1dac0a1838f1072 0x71c54e82331676)) (q (w 0x65c59d41c383c2 0x2c9c0e18197824a 0xcc56b81990136 0xb40938a7f08fe) (w 0x29fc0cb847e8333 0x2c20cbc02d024e 0xf8c0ca80e102d2 0xe3c1a78193006a))) (q (w 0x2f3459d876b0286 0x1c04d8b27032e 0x71c0198ad70056 0x5cc53f8b3508fe) (w 0x1ac02d024e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312467073967462432332836463960078),(1,14794586003383372562438),(4,123159194951713),(6,981883686357368955),(7,98967590600851),(8,657604719695413264),(11,18278953995427402691493735433433858082),(14,963884129509785664),(15,623991301078203751611106811936),(17,1094503916765306944),(18,8966176083946666844224),(19,116009685147786),(21,16711803015),(22,128656753090683),(23,16241320023),(25,132505043787899),(26,123708950765691),(27,761196308224721041),(29,136904701649103),(33,262466865186225991416331493382),(36,114907555831896),(37,133605294268622),(41,126452830773345),(42,2039931),(43,114363102224523),(50,9335174031210683383981),(59,1117019159613259840),(63,1080982118203474032),(67,72845455256526777952116878),(71,1012654900665982928595003195398),(75,2474736252199820223822533220450344),(77,46),(78,76473228992663686065037359),(80,98416425255046),(82,119855022612513),(83,896281202939060306),(84,6678442016945168629896),(85,63475173277808086433841299),(87,6789217058629136621718),(90,1982578),(96,20438908871767922594345081297543888927),(107,85771571175457),(108,119857237147681),(109,9150666050923337351265),(114,73450766919248751217729566),(116,123615100178952994481725446),(117,1053965471932342368),(119,119857236664347),(120,17594266632214),(127,21270122686145945190439363693699784736),(128,174242850776866923983668606799832529756174),(129,1085496716705276043),(130,118211594543239),(132,1117021364273741935),(136,50033282474015),(137,17594266632206),(138,17594266599438),(139,1035951616198639632),(141,10470228001),(142,10470162465),(144,1085481322938507406),(147,114912857743483),(149,436875004458778641),(151,129),(152,75264118786714892046442543),(153,41210936202299088905425887624046141472),(154,1085487920612253835),(157,139104932995150),(166,80273610948643),(170,549504033443430435),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(184,2089335797133173826439968242941962),(185,114363102060679),(186,1324114368224616454),(187,123159933050976),(190,126455112851590),(191,1753174),(193,8523382168583599734931),(196,139103657795695),(197,1139543212648259791),(198,1080949679992578107),(199,138548666654744),(200,138548129783824),(204,113808514179152),(207,20605305834445075151186452002658992134),(210,8188248174),(211,262473513392659557448776220682),(212,16912441445),(213,11544125578),(214,15704883371),(215,67077927714919),(217,1121528813870252205),(218,128658297176175),(219,1080977166776803392),(221,9335169527061703123170),(222,8966176086146227085451),(225,4564081965245203844229675073404959),(226,138552290533454),(227,14630740088),(228,14430027943),(229,37782289463144991374442527),(241,508932599234945041),(243,9298239956231529955358),(248,355820107844632593),(250,16711999641),(251,1378164161628233746),(254,1053868704238125070),(255,725148263845945392),(257,127008023126214),(258,72846488431799445993291801),(259,1085494515131949201),(260,21270183535852751991829224868612243522),(261,9297807599668830658575),(262,21269879245223013181595660981908004881),(263,815239503753166984),(264,139104060121269),(265,531473140380483654),(274,1058466322915647630),(279,1012658830855564870146263875615),(283,1116976274834137118),(285,815239504021627016),(287,211686776753045521),(288,132505581248651),(292,304557128347483404903075020831),(295,67078330392679),(298,3948013091778883608607),(306,563016481592795165),(307,563016478237302816),(308,18943588250980033960444703679491620898),(309,569518309140589345071086034976),(310,8966103982366392066137),(311,133605361377303),(322,8892393620597304860721),(325,252563344687434976083396608006),(330,14429659271),(331,3210089288933306523673),(333,1040449725315235974),(334,1089990970953351269),(341,623991297203883063285142380576),(344,132506655146182),(346,15503859878),(347,1094498968963571890),(348,1139543210836074669),(349,12175328519691929477130),(355,8634062630277010899082),(358,123708950913169),(360,1094503366741581971),(361,914291202865094670),(362,495439944778039310),(363,495439394686681102),(364,1040449725382910150),(366,9298240006262598221958),(384,131951059927073),(389,20106906160968600185575230289299628061),(390,1089998118585032911),(391,133605361377427),(392,12470512453668838203410),(395,8892344039765488967711),(398,8929210537655118545042),(403,15638061258),(405,1121523315909550295),(406,139104396075184),(407,38689205305893832049819679),(408,680096872194629658),(411,272379150766157629824814014490),(412,5313157721076420436006),(413,294662978020053707956804640782),(414,67078129016879),(415,531473140380483606),(416,531473140380385302),(417,531472590289027094),(419,1094506665946832926),(420,118211594076295),(424,123314123386405015691821122),(426,1085496167688167622),(428,123708951281806),(429,67078129066031),(431,144132232251121683),(432,925807),(435,1085466478122246202),(436,909419),(437,549489187821797402),(439,136905573982418),(440,569495943164326704145473208351),(450,85222285762590),(451,74962256262186359060906016),(452,62128917176352),(453,7932820613957418115208),(454,7674777843014065389655),(455,15100747921),(456,15571149015),(457,136905372311697),(458,16175128791),(459,133606166716631),(461,576527830432210991),(462,549504033108009025),(463,70375254392864),(464,616566985867709923645450575904),(469,67078129066049),(470,562985691509096496),(472,15705358563),(473,16242229475),(474,16242262243),(475,4464643543925894299718),(476,909415),(477,119856431841313),(479,576523981604839483),(480,15705358447),(482,127558852821201),(483,133605831172243),(484,1080983764852793371),(490,9150021957557917581344),(492,136905574113449),(495,132505044066449),(496,15101190177),(500,623994323983012571395736059946),(503,1058470170803470504),(506,63229301317719),(510,36876296263881447094837295),(511,815239504021627030),(512,968356391444766794),(513,138555177189617),(514,4612230989720387518496),(515,132506655146199),(516,576525631207882811),(521,1135039612953886928),(522,1080917242184941600),(536,3357663238224448061471),(537,8892393620597305114769),(540,941318849084186656),(543,8523364086005436252191),(544,139104932995279),(547,1080943082922696719),(548,1117015867252736089),(549,5903660749251633365128),(550,1139547611231699154),(553,1121528814205984993),(557,123708950945937),(558,133055538454737),(559,1058460275534053515),(561,65892065533186282795294746),(563,927827290380279867),(565,138555177189608),(573,15053083661530871677014),(575,14630740032),(576,1053969321029140687),(577,67078129066063),(579,8634004010904221769771),(581,15704932475),(583,7600761162795520892959),(585,131957100494959),(586,9298194960925038927904),(591,896260311613825055),(593,1085497266461343889),(594,131956831371382),(596,1116976276444995614),(599,123315008947227889232461882),(601,1135044011470176463),(607,1139547611231322284),(608,72540862343634613392629774),(609,62265287912200165308760095),(610,355810211233259546),(613,3947959048583220944910),(615,78617229123606),(616,14430101639),(617,128650780196928),(619,64987437370481044064665735),(620,73446855664506345412321311),(621,68726725025851),(622,623994323835474645951596322848),(623,15704481859),(624,549505682912428097),(626,62126769537056),(627,309521886523392265654263611423),(628,14351864145614343323654),(629,15033630753),(630,14647012050793696149510),(631,131957100691567),(632,14942159955973048975366),(633,15089733908562725388294),(634,16712081561),(635,549504033309073455),(636,4464621025927757422624),(638,1080990369439408224),(639,127008023109782),(640,14462787851172166025302),(641,3186983),(642,139104933011640),(643,3219811),(644,7600761203478927884320),(646,486447590205251631),(647,34458075442046894512341010),(649,80273610948675),(650,5903647235703502340231),(651,1139543212648358096),(652,1080949679992610849),(653,128658296397888),(654,53332220182560),(655,702645112874147868),(656,16309215379),(658,576527830633791591),(659,132505581248714),(660,9298276039463637147858),(661,113259898847265),(662,360331405596942367),(663,80273610948709),(664,80273610948638),(665,1035908187906162790),(666,1094492920777097370),(667,7489927596308643373082),(668,15032860705),(669,1085494517682217105),(670,117657945956491),(671,14430126287),(672,1080944184179867760),(673,702641815480746012),(674,1116972981198831736),(675,1053922586415644778),(676,355820106770759697),(677,508942495175229478),(681,391845605254864921),(682,133605092409491),(687,614082942625356764696279244815),(690,72543813867726802449195041),(699,684627416971264024),(705,576523981403381807),(712,9298167872247065608224),(717,563003285842886688),(723,113259361976353),(730,355825057190502431),(734,136905372590256),(735,62871780292669494613074056),(747,67077592113239),(750,12148105354),(751,133605361377487),(753,80273610948666),(755,80273610948672),(756,463919145969926223),(758,927821796849270862),(759,133606769811486),(760,9150548929847785488503),(762,133605831139475),(764,4722659249284238778385),(765,1094503917571096746),(767,1089998118048161999),(769,127008761307271),(771,1121529914053189863),(772,72543813867726804529717295),(773,70376462573671),(775,355801964828868625),(777,127007485730958),(778,8264843976938935943185),(781,132506251927705),(782,128650779820079),(783,5755672413811272572942),(784,117269494144196338226946082),(785,9187564043226314367183),(786,41208988840877887225914498848221560846),(787,9335137998013805723792),(788,122105197422654854925770786),(789,707149264204234897),(790,136354475212833),(791,16711073902),(795,576523981604872279),(802,4501415426636164587551),(807,136905305669750),(814,623965305298594712272333176848),(824,1117019160418459712),(827,1117010369157455950),(837,1117012568717582426),(840,4612194957623021518865),(841,53332220059677),(845,9298167937122211668057),(851,553969145600098318),(858,4538191808547680157723),(867,85214298890254),(869,14094090326),(879,1121528813937361065),(880,304567404733485990960005644319),(882,128653330440220),(883,6789108968389319221393),(885,68010157315489989753298958),(886,508960089509019718),(887,131956832059503),(888,531485236149411907),(889,113813010628689),(890,13893189774),(891,8302021156674212192270),(892,16108011631),(893,7933045751050718674975),(894,4722659247634904252433),(895,1135020364049801231),(898,9150566911255912128534),(899,38690090632493787752112145),(900,1058470171944542347),(901,1008859099196284955),(902,1094503917638443206),(903,9298194954321861992519),(905,1080943081916342302),(907,118211460325511),(909,8043483010116975058958),(910,15033663521),(911,15705260155),(912,126458199482487),(913,133604488110110),(914,136354878636151),(915,409860003831472142),(916,3579078213603831308302),(917,4611978784841914384401),(918,8892339564757392293904),(919,4058765613815044628494),(920,4058765607767663427598),(921,16241352734),(922,123154966519841),(924,1013423728900579470),(925,14430118041),(926,76171477324290562433663110),(928,14430118038),(929,576529479699882031),(930,15436726383),(932,1139543212648366288),(934,1139547611231568050),(935,132506252337312),(936,16712106225),(937,963850593868234838),(938,16175079584),(940,576527830432407631),(941,8634058124473125486622),(942,16913219707),(944,113257952993358),(945,72544182757539843632652302),(946,1134987379708313724),(947,1008886590141939808),(948,1135039612953878753),(949,15101190304),(950,1040449725382910154),(951,66526963695648),(952,563014832191529019),(953,8855419053355559501905),(954,1135043459901522039),(955,508933149326360590),(956,1117015867252465760),(957,68727597850684),(958,1053909390396850243),(959,136353804116026),(960,136353804115998),(961,131955220668446),(963,981864992377716859),(964,136355683164224),(965,133055269232704),(966,1139547611231699122),(967,1094504467595583658),(968,563014832325795950),(970,120410415939723),(971,118211460325518),(972,63228026216474),(973,139104933011688),(974,927773411223265306),(976,67078128984111),(977,4464630029828476837910),(978,7674741847755775393932),(979,1117019165250478158),(980,936862535235272838),(981,67707889111224370044723232),(982,131957099716638),(983,126457662529566),(985,16912441374),(986,138548934615101),(988,76473487400253688167137486),(989,113257147269167),(990,13825335360),(991,576529479699906619),(992,16711819448),(993,35738154827808),(994,129207784521866),(996,113253992890390),(997,133056343752823),(998,126454307012635),(999,16108044399),(1000,576527279267176480),(1001,128657893744736),(1004,4501487472134567878682),(1005,8929282597998270988423),(1008,4058765613814977445902),(1009,129208119345182),(1010,15638126742),(1011,38690127670121315522838554),(1013,1040455773166624934),(1014,292759816382890001),(1018,1139544312159985845),(1019,136355146301483),(1020,13892804747),(1022,129207784038539),(1023,1139543212648317098),(1025,1058470171944542378),(1026,4722659249284775673885),(1027,129200737411102),(1028,8634058090386788048928),(1029,8043428960324376846358),(1030,16242188411),(1031,132505043845255),(1032,132506990731472),(1033,69521130536949837973872672),(1034,14430027929),(1035,1058466323049865370),(1037,131951059542065),(1038,131951059410991),(1039,14430101654),(1040,1094495120404332698),(1041,1040449725315760270),(1042,123709084516416),(1043,8634116677871190278351),(1044,702630265642000443),(1045,123159127375905),(1046,1053965465220816927),(1047,7600761145750876053526),(1049,1085491219147604166),(1050,67076316872730),(1051,936862535235281035),(1052,981870482821472270),(1053,1121528813870399654),(1054,58828167438379),(1056,409845160357371926),(1057,6789217058629136621704),(1058,139102851383329),(1059,133605361377430),(1060,1013423726149181585),(1062,1058466322915647686),(1064,409871000759697439),(1065,463919145969901590),(1068,1089990971020722322),(1069,391830761847865369),(1070,132506654736529),(1071,74962367019223544285446278),(1072,265729972281516046),(1073,1099011914909565142),(1074,544997684231815238),(1077,1121528813870252208),(1078,128657893703713),(1079,481935193209561117),(1080,4058747614811778531342),(1082,1085496716772851885),(1084,1040449725517127830),(1085,563003285842771994),(1087,648553532928286745),(1088,8188248171),(1089,132506655146153),(1090,8596714223584733315142),(1092,16712097973),(1093,83015275634702),(1095,5312950549445173567510),(1096,129207314800782),(1099,126457662529583),(1101,576529479699906651),(1102,7932595391639884849166),(1103,968388282986668167),(1104,136904701657295),(1109,114363101986951),(1110,16712106137),(1112,127007553347786),(1113,50032074285083),(1115,136904701657257),(1116,70375254458400),(1118,132506990731409),(1119,1058472920723620047),(1120,43432857034778),(1121,132505044336838),(1122,138555177181299),(1123,133606300934359),(1124,1089998118517923997),(1125,481917598943272974),(1128,1121529914053157045),(1129,136905506963637),(1130,1094501717474140307),(1132,136905574195431),(1133,1085494518219399307),(1134,123314123386405014953541657),(1136,136905506832565),(1137,1135043461848514770),(1138,4464634545523806445655),(1139,16712007833),(1140,133055538454735),(1141,932356186828841102),(1142,7674777888639838052374),(1143,72846488431801645016768544),(1144,133605092876435),(1145,1135044011537342695),(1146,113259361722383),(1147,508960090113040416),(1148,128656685785152),(1149,126450683093025),(1150,14430101657),(1153,657601420891791393),(1154,127008023134415),(1155,15100780689),(1156,544971293066526745),(1157,15033565217),(1158,409860003831472150),(1159,139104395698352),(1160,576514084724998176),(1161,436866758121570326),(1162,549492486960726042),(1163,576525630670856271),(1164,113260167282715),(1165,8966180598543021719758),(1166,131951865233435),(1167,67707520536664406315245599),(1169,5301854223),(1170,544988885588344857),(1171,1013424829015523344),(1172,1012661248707141040763291418634),(1173,113253993013263),(1174,85221747982367),(1175,562999986703556637),(1176,12507189738243388162054),(1178,15704481856),(1179,409875396927135769),(1184,114363102445707),(1185,98967590600762),(1186,9187293788211378331784),(1188,98967590600768),(1190,123159932780577),(1191,950316152130297935),(1192,84122774093854),(1193,9150125510109488717838),(1194,9298253519816232853706),(1195,8043465012764586795031),(1196,126457662529600),(1197,138553498493024),(1198,15503999142),(1199,1135039063265132746),(1201,14430027799),(1202,1094503917571063974),(1203,9335137998015014060238),(1204,126458199466014),(1206,9298276039463032750258),(1207,1094503917638443174),(1209,15503909017),(1210,9335174031210079535318),(1211,1094504467595583690),(1212,720660063086346375),(1217,15503908999),(1218,119860592492571),(1219,69521277867667910765576223),(1221,563016481592844347),(1222,8855446014478036377647),(1223,136354877857850),(1224,16980582581),(1225,15503909014),(1226,1008919572671488015),(1228,133056410894551),(1229,1139544311555596466),(1230,1094507216374653143),(1231,16175169735),(1232,131955220668463),(1233,1080977167783157775),(1234,132506655056082),(1235,8043428983966091583535),(1238,67078129066091),(1239,131956831281216),(1240,4501275802401184669725),(1241,136905372786914),(1242,139104932921525),(1243,132506722246832),(1245,1139543212648366256),(1246,1139547611231781052),(1247,963872035351486494),(1248,932325396946477086),(1249,1085466478122246174),(1252,15704481822),(1253,132505111232681),(1254,16174948382),(1255,16241631355),(1256,16712081577),(1257,1139544862318485692),(1259,1139547611097038878),(1260,53332220059680),(1261,1049439878985752724),(1262,562985691509030944),(1263,136905372827855),(1264,136354877857856),(1265,4612194960923368488992),(1266,4501523517975896342554),(1267,508942495779250208),(1268,4353895520541424107599),(1273,515045623493308057539496787994),(1274,139102918279196),(1278,1116991675178483832),(1279,129206508961931),(1280,9335169527061702738093),(1281,120410953310406),(1282,124806650757288),(1283,98967590600871),(1286,118207633670168),(1287,8855491110952751194142),(1291,127001244287006),(1292,136904432885932),(1296,927840490828922958),(1297,128658296397871),(1302,481918149437243418),(1305,15704481907),(1307,1008905284121591904),(1310,117657945194519),(1313,3579078210304491118609),(1317,4464621008332886630425),(1323,136905372786872),(1324,134702188298408),(1326,128656685785135),(1328,4612194984015730008111),(1329,463918595744325646),(1330,8855419025868774957083),(1333,644064778452729887),(1336,1058466322915647503),(1338,833228057832972320),(1339,1040445877024596103),(1343,1058466322915647623),(1345,117570471193471488694116358),(1346,797205857883873312),(1347,562985691509096480),(1349,1085497267669303441),(1351,15100805265),(1352,15101198369),(1353,4612194960923368349713),(1355,8966135553199758000274),(1356,139104395591853),(1357,62679277158430),(1359,139104933011625),(1362,136905372737712),(1364,9150675054829425877081),(1366,4612194960923368480800),(1367,833234654902837280),(1369,3357573159633824243729),(1371,132506251952273),(1372,981897972759781408),(1373,122406174417886809864421391),(1374,1139543212648169648),(1375,133606435250342),(1376,1085495068646301872),(1378,136905372598448),(1380,129207784661199),(1381,129206173704365),(1385,4612231007314721300512),(1386,136355683942519),(1387,131956026073200),(1388,138554572234864),(1390,623996737628375285744263356448),(1392,3947895998188370518033),(1393,1085494517749383337),(1394,1117025762320244814),(1395,9335174031210683146397),(1397,508942496047685664),(1403,1139514620849135674),(1404,136354877857822),(1406,62870046285213568009879691),(1408,8255332416),(1409,98967926169768),(1411,16242262139),(1412,16913350779),(1414,128656685883470),(1415,136355146326136),(1416,8966099522201434030248),(1417,15704498299),(1419,8634004010903483572238),(1420,1080992560945946667),(1421,1135026961186553870),(1422,138554169581598),(1423,113253590360079),(1425,1053968764628787306),(1427,14630739998),(1430,16913416315),(1431,1035947775424913498),(1434,16242131067),(1437,119856968982552),(1439,9150269673679834308631),(1441,3210089279036695240729),(1443,594277109446578018561850343455),(1445,1094503917571096749),(1446,129206508986507),(1447,133055940354144),(1449,1135033564296872055),(1451,1117024663345487984),(1452,1058470171944542346),(1455,129207784562827),(1457,1135026961186545691),(1459,124808999395466),(1461,136355684073591),(1462,1116971880411979792),(1465,1117024656970113136),(1466,1080990362393010288),(1467,1089997567486255182),(1470,119860592861262),(1473,1058460275534078091),(1478,117655731068958),(1479,1080990368768385136),(1483,123705595469969),(1485,355810211233259542),(1488,119856432111632),(1489,131949650665584),(1490,1080949682677350433),(1491,1094498966211584147),(1493,1117015867252219962),(1494,1135035764393869423),(1496,8486150853280932290575),(1497,128658296397882),(1498,8633724803119682150415),(1503,9150666047630171045977),(1504,136355683197048),(1505,128657893843040),(1507,119857236893723),(1509,14698602643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc45d080731155 0x2b5c0cc803502ee 0xb40938a7f0066 0x2aa4024884c805b) (w 0x2d3c029829b051e 0x2c1c59a8bc1101a 0xce02a802d025e 0x2a6406d898d03a1)) (q (w 0x6ac02f80231596 0x4bc1ba88910136 0x66c02a802d0992 0x122c15e83c7075e) (w 0x11b201ac03303f6 0xc6422880350bba 0xd601981fb00aa 0x257456b816f0a95))) (q (q (w 0x7ec24583af065a 0x279a024c75d08fe 0x89c56b822907c2 0x14c0be8a9902ee) (w 0x6ac0b381b90092 0x71c23f875d0136 0x66c01681fb006a 0xce01681590066)) (q (w 0x178c25588030a8d 0x1cf201ac78702ba 0x11441d783f30976 0x15418c83c7057a) (w 0xcc01a81fb0916 0xe3c2314049805a 0x5fc1f0823f1742 0x5dc1bd881f01de)))) (q (q (q (w 0xb40298b270136 0x2c61d7875d038e 0xcc01a81fb0916 0xfc2070c049005a) (w 0x1d74070844f0976 0xd40fd848b0092 0x1d201ac02d0066 0xa3c37a884d05ee)) (q (w 0xaf41fb83b30093 0xcc01a8b07166a 0x13fc18e4033805a 0xafc0058891009a) (w 0xcc58387090766 0x206c312817e806b 0x17c03884ff0136 0x14c14786f51186))) (q (q (w 0xdd43728bc3026e 0x24d45848b0f06f2 0xcc15f8055005a 0x35c09986a681c3) (w 0xde41ba809d0816 0x26c038805f00aa 0x27615f804f07e6 0x256c1bb87b504f1)) (q (w 0x6440ef81290c4a 0x211c0bf809d0f66 0x17c03880230136 0x3844488055025e) (w 0x1c7a01ac0350066 0xce019803516be 0x4a420581c315ad 0x2d340278ba107e6))))) (q (q (q (q (w 0xb043ae847f13fe 0x2cd4058803281c3 0x2afa019c0350e3e 0x2cd43fa800d02f2) (w 0x363ae871f081e 0x2e841c78a4b1675 0x5dc04d8b270fda 0x102c56b800d00a6)) (q (w 0x71c01980b3005a 0x3638f875d08fe 0x2cec06180e10f0d 0x26c019847f1496) (w 0xb40298177164e 0xfca01ac1c70e3e 0x81202bc2c100ae 0xd459d8ad7024a))) (q (q (w 0x2c9c02b87870186 0xb4029817705e6 0x3423f81c70066 0x2845d340358e3e) (w 0xebc4bb82c10f0e 0x2cd438f800d006a 0x205a006c033005a 0x1f1201ac0a3013e)) (q (w 0xd415e802d02ba 0x272016c033001a 0x15e44880230bbe 0x64401187ed0f65) (w 0x15c5a689ff0136 0xb400680330166 0xa64101876c80af 0x134448409d857a)))) (q (q (q (w 0x15c1d9809d063a 0xaf401a802d0e12 0xca006c00d0066 0x36006848b0442) (w 0x474016c119151d 0x1c7202bc71d0067 0x1c7408e82fb1522 0x179c08f85428163)) (q (w 0x49e237879081c3 0x16dc093841d0b39 0x4ce34885d4824f 0x4de5038a051075) (w 0x1b7a0b3c29905b1 0x2ab42f3417d87ba 0x2a5a0c8c7650a82 0x4f4383419383f2))) (q (q (w 0x65609786fc827b 0xdaa0cbc12f04f5 0x66607a80f1012a 0x70e36382d306e5) (w 0x79631382b91401 0xb520f7c25f1459 0x7e647b82e90666 0x230a047c08f11b9)) (q (w 0x11cc1a04203851e 0x3342f3420586ae 0x107430b4221819e 0x8e612f87d8844f) (w 0x153213cc9070a99 0x1d642c0427b83be 0x23c412085768523 0x2d214fc4d10537)))))) (q (q (q (q (q (w 0x97c2c9829f0ef6 0xa442bd85950afa 0x162c2c9847109aa 0x15e20c7c595031e) (w 0x2cc08c85811736 0x1d542b9804b108e 0x100a148c18f0806 0xa4417c87170536)) (q (w 0xbe40b3418f831e 0x63e1ca818e8523 0xe8c02587170535 0xa6e0c7875506ea) (w 0x2cc08c88410ae5 0xdec2b885850eaa 0xacc200818f06ea 0x23a42c087b90b1a))) (q (q (w 0xdd459a858505fe 0x1e6a0c7c29b031e 0x232408d429b87ae 0x163c1b08408853f) (w 0xab605a812f031e 0x26a15cc25f09c9 0x15d4483854d041a 0x15f409785890afe)) (q (w 0x1392169c29f0ae6 0xb4c2b882d584ba 0x133423a858b053e 0x15f40c7858f055a) (w 0x9e20c7c57b016a 0x15cc2be811b0252 0x2e6c137858484f3 0xc1c088426f8862)))) (q (q (q (w 0x161448680b30696 0x177c13c857b0ae6 0x86424b429f831e 0x1604137809a855b) (w 0x9e42bd8573053e 0x2274307418f831e 0x259405a406380c6 0x9e61fc84da84df)) (q (w 0x2d214fc2b70169 0x44c2e342b789b2 0xbb61ba848085a7 0x2d21a0c2f905bd) (w 0xa8c1aa434f88aa 0xd5e463804a86ab 0x2d21b2c91b0169 0x4bc48b436b8e9a))) (q (q (w 0xf3e2aa80b48747 0x4da1eec12f0f7d 0x19321f1c1b311a2 0x4bc44d43f1891e) (w 0x19e40e5863487ef 0x100e26284018d12 0x15442e081390265 0x4ce2b985c30bb6)) (q (w 0x10b62a881250a99 0x10b409c81290ae5 0x10b654986388273 0xba21ac4290135) (w 0x2d2017c72512ea 0x4bc20444558f1e 0xe6e097839a8813 0x2d2189c3130169))))) (q (q (q (q (w 0x114405a444f889e 0xebe1d780b488a3 0x2d21dac43b0769 0x4bc13a4445888a) (w 0xc7e21d831e84eb 0x2d2231c12f1171 0x4bc246446188c2 0x11b6097848888cb)) (q (w 0x2d2190c43b0641 0x4bc25c43198632 0x122e09784b48913 0x12da1cfc12f073d) (w 0x7ec05a448d825e 0x9de097827683f7 0x1e22247c43b0f15 0x208405a44998876))) (q (q (w 0xece21d83b2896b 0x2d2235c43b08d5 0x238405a44b791c6 0x132629480b48973) (w 0x2d226ac99d0169 0x10ec47944d98e1a 0x138e30380b489b7 0x2662294c9770169)) (q (w 0x4bc10445438876 0x117621d845c8413 0x2d22a3c8630169 0x222405a45218a42) (w 0x155621d88e88a9b 0x2d21dfc12f077d 0x4bc488456b8bbe 0x15d64aa80b48ae7)))) (q (q (q (w 0x11a22bcc12f0bf1 0x4bc30544698876 0x16763c680b48b13 0x18da2eec96d0169) (w 0x10ec50045df825e 0x181e4de80b48bf3 0x2d2305c99b0169 0x211c05a460f918e)) (q (w 0x141628280b48c4b 0x2d2313c7f50169 0x2a5c05a463791a6 0x17ee2fd80b48d0b) (w 0x2d22c1c12f0b05 0x17bc05a468d8e46 0xcbe097832e8bdf 0x2b52347c12f0fcd))) (q (q (w 0x10ec3e546918876 0x1a665a580b48d2f 0x2daa292c12f0a49 0x10ec18646c18876) (w 0x1b1e21d8b76861b 0x2cb2364c43b15c9 0x10ec2ff46d38876 0x36e09780da8bff)) (q (w 0x2d22fac5f50169 0x10ec0dd43c7878e 0x1b6642f80b48377 0x1cca36fc43b10b1) (w 0x10ec3ed46e98876 0xc3e18780b48dfb 0x2d2025c04b0169 0xe5c05a470195ce))))))) (q (q (q (q (q (q (w 0x1c0e097875a872f 0x2d2080c12f0201 0x25d405a47079622 0x113622680b48e1b) (w 0x2032388c79b0169 0x4bc40247158876 0x1c664b780b48e2f 0x1f42391c12f0e85)) (q (w 0x234405a4733825e 0x1cf621d8b348e6f 0xc7239fc8d50169 0xd1c05a431d8876) (w 0x39607280b4868f 0x2d2032c0650169 0x14d405a44bf897e 0x1d0e54f80b48a6b))) (q (q (w 0x18523a3c43b139d 0x9b405a4615825e 0x6f60de80b484db 0x832168c2d10169) (w 0x64c05a420d825e 0x4f6097813c8327 0x792011c0230169 0x4bc07f41e58876)) (q (w 0x4be21d829c81ff 0x2d2012c0250169 0xa6c05a429d957e 0xd5e1ab80b48537) (w 0x69205ac3e30169 0x95432c43e39342 0x95632885c30c62 0x69221dc46f0349)))) (q (q (q (w 0x28cc0d2474b836a 0x1d5e22b848c8e9b 0xe7a3acc3f90911 0x1084320475b85ca) (w 0x1cf40d2475f8c6a 0x1a741a986a88ecb 0x1e1623b81a48edb 0x122a3c3c7cf0349)) (q (w 0xbcc16c448b87f2 0x1e261bb804a85b3 0x243a3c5c1430ed5 0x70620886070382) (w 0x210a158c99f0561 0x181e01c81190422 0x20ac38183a31059 0x102c1d8802f0747))) (q (q (w 0x5fc1bc88450c0e 0x46448580390716 0x1f421b402f89d6 0x27c08586f506aa) (w 0x12f4164800f041e 0xde4005840b0822 0xf7c01c80ad0606 0x276c108800e80fb)) (q (w 0x1f4251842f03d2 0x242c181811907be 0xe8a03ec4eb015a 0x18b445e84730816) (w 0xde44228945005e 0x242c01c838b02fe 0xbe03e811909d6 0x1760f4805d0115))))) (q (q (q (q (w 0x17400781eb1395 0x13ac1818039005e 0xbe38e81191216 0x16c48180210c55) (w 0x46448f8089020e 0x13ac01c871d005e 0x8ec4a4407d9216 0x174096807d03d6)) (q (w 0x1c7448584eb0072 0x8ec51b407d8232 0x1c7401c805d03d6 0x843b3409f8232) (w 0x224083805b01ba 0xe408c809f123e 0x242c181807d09d6 0x1e203ec71d005e))) (q (q (w 0x41c02d89c10a2a 0x270a044c08b0112 0xc0c01c80890476 0xbc08c890b09d6) (w 0x1752017c71d00fa 0x2c9c0d2407d86b6 0x22e1f1809a8113 0xba4134832513d1)) (q (w 0xebc20582b0813f 0x42e230875081bb 0x1982107c2e50a39 0x692108c7b51052) (w 0xd6c04d423b8832 0xac64b481a484d3 0x1c4164c9030ecd 0x1c4c1cf43259216)))) (q (q (q (w 0x14c402883451186 0x28c2e18551027e 0x174421382b10042 0x285a1aac09b001a) (w 0x77c0d28b8d0e62 0xc821d1c5c30aa2 0xe8c1b48a17063a 0x14c4028838500be)) (q (w 0xc8604d80210146 0x34190809d0bfd 0x1ddc2ea409d86aa 0xe163f5862302de) (w 0x17641c2809d0769 0x341908a0d027a 0x15442e181df06aa 0x141204ec05f0136))) (q (q (w 0x27446d81e7043a 0xc84506813d0bb2 0x170c006813f06aa 0x8404d85310aa2) (w 0x109c15840218146 0x2762e8800d0136 0x14c44a8802b0951 0x4fe3d0809a827b)) (q (w 0xcfa0f3c5d1001a 0x34409e802b0f02 0x172418380b30a7a 0x28c18d413d8146) (w 0x250417c807c8643 0xd0c143800d0136 0xc1c2e4813d12a2 0x2704010407d8166)))))) (q (q (q (q (q (w 0xafc1a1828705c6 0x2cc03e85cd0642 0x25442e480a3060e 0xbdc010407d827a) (w 0xafc2e6894105c6 0xa3c09e832112a2 0x295c1a34321813a 0x2e343c089bf0642)) (q (w 0x1f604e813d00fa 0x69204ec241068d 0x904006809d0bde 0x1f405184d10a62) (w 0x9042ea8419035e 0x3417981670ba2 0x28c03e84d10a62 0x141410c859c813b))) (q (q (w 0x86617b8836827b 0x36e06d83b10279 0x26c38880ff0bb1 0x4cc06d8167054e) (w 0xc7c3d682190e26 0x170c00682bf0582 0x32c04e84eb0b9a 0x134429882410baa)) (q (w 0x36e03e83450146 0x2742e6802105c5 0x8603e834501b6 0x8404ec07111d5) (w 0x13441a2853101b6 0x452010c0a300fa 0x32c05982f309d6 0x1f601082db00be)))) (q (q (q (w 0x18fc56481a31645 0xb8a06dc3b308ea 0xafc405407d80fa 0x4ce44787ed0022) (w 0x242c09c887f031d 0x1344065807d0266 0x26c05980a30042 0x18fc23a835a80fb)) (q (w 0xbdc17041338c86 0x59e10c807c827b 0x15dc09282f711d9 0x32c03e81670bce) (w 0x8405180b309a2 0x157c17d844880fb 0x5fc04d8115067e 0x34401581730e4a))) (q (q (w 0x8405183070166 0x4f4008416780fa 0x109c08a820d00be 0x144c0a6852f003a) (w 0x59c063809b0a66 0x1f401080a30166 0x57415a8172827b 0x9c051813d0796)) (q (w 0x46c4838138804f 0x2124008413d89d6 0x4f406380e10ece 0x74013812d0252) (w 0x4603e80210146 0x2c41bb832505c5 0x9e18d8005057e 0x386051807d0635))))) (q (q (q (q (w 0x9c05984cf05c5 0xafc03e80a30042 0x1bd2008c01101c2 0x242a03ec2bf099e) (w 0xddc15082a50b7e 0x1f603e81190162 0x38604d83691769 0x1f209ec4770685)) (q (w 0xc6c00880210166 0x8600883450146 0x239a0a6c5f10685 0xd1401480d10546) (w 0x5940a680a30022 0x840b0875302c6 0x4414383450052 0x4605183070166))) (q (q (w 0x1b8a010cb1d0349 0x2c240d240298d36 0x3461ea86528147 0x53610887b50c61) (w 0x6920b0c7050cbd 0x81432f41638eba 0xdb418d41658afa 0x5ce3ad82de82cf)) (q (w 0x12a102c0110a7d 0x1d1c0d24211863e 0x119422c80288433 0x24c4188402988da) (w 0x214c1a183230132 0x3c401f806d0512 0x109c54d406d822a 0x18ca04cc09b06d2)))) (q (q (q (w 0xda41fe42e39196 0x137c141827f0136 0x13fa188c63307ca 0x199418fc9050022) (w 0xc8e0eb87c28643 0x191219fc5b50c31 0x16d21a2c28104fe 0x198c1aac27f04fa)) (q (w 0xa0413e83b6870b 0xd1625683448747 0x1712198c3310695 0xf2e31983b7868a) (w 0x156c334838f0afd 0xf56094812d024a 0x21921efc35b0cdd 0x1bb21f1c28304fa))) (q (q (w 0x19a21fec27f04fa 0xebc56444498dda 0xa04141844288cb 0x11b60bd895c8887) (w 0x128e1d783c70a26 0x18cc13cc2790a51 0xdd433a84a30586 0xc4433644a38c96)) (q (w 0x19d2251c4a30953 0xf8c33541ff83fe 0x12f602a84f687c7 0xf8c33986190c96) (w 0x15c5cd43e38946 0x2cc1bb86630b8a 0x1994189834b0ad6 0x19ac30c83e308f2)))))))) (q (q (q (q (q (q (q (w 0x75c55243e38946 0x1d5433a811913ba 0x19bc319864b0216 0xf7433a410b87c6) (w 0x18cc30c842706ea 0x19ac085867308e2 0x1b84331410b8946 0x1714096823b001a)) (q (w 0x42c334864b0c32 0x1194336423b8c66 0xff433143dd8622 0x19ac085866907ba) (w 0x1c240ac423b8476 0xebc15e85fb078e 0x184309855a82b3 0x18640f082e300be))) (q (q (w 0xac0ac866d0b8a 0x11cc339864b0cc6 0x19bc11d84790cd6 0x42c22441598cca) (w 0x56411dc27d04fe 0x8ec33741598cde 0x171409683308477 0x19a4325881701ce)) (q (w 0x198c0ac83130216 0x1c7419842e38476 0x12d407380fd0b8a 0xb440828513057e) (w 0xc4c11d866305c6 0x566085866902b2 0x2e6c30c423b8482 0x171409686250166)))) (q (q (q (w 0x198c08586690c96 0x33c312423b8476 0x8ee290823b0a26 0x8ec33284730745) (w 0x2812085c10b0cd2 0x2b2443a89d10a9a 0x198c11dc2f5057a 0x171418883550cda)) (q (w 0x42c339861902b2 0x1ffc5818abc8217 0x5661d788830c4e 0x42e08583cb0ccd) (w 0xb8e13f827d05ad 0x18ca198c4430215 0xe8e325827704ba 0x19b43318ac90ccd))) (q (q (w 0x18cc1888355068a 0x171408583b30c32 0x156c17e83de8623 0x171402f8061044a) (w 0xa3c461866e868b 0xd14089824509ca 0x192c2e2812d0662 0x199c15e83110cd2)) (q (w 0x11dc1904245876e 0x18cc188810b048a 0x4f2122c5c5070a 0x4f6085828104fa) (w 0x91630c82450951 0x914006833f0cc5 0x91613f827d0b8a 0x9fe171806f0b89))))) (q (q (q (q (w 0x6542d189070ab5 0x656122864b0746 0x35433988ad0afd 0x115c1098195090a) (w 0x9f423b813d087a 0x3408582810506 0x198c190827f0cc6 0xf542e240d584fe)) (q (w 0x35630c80d50c96 0x4f612282f9117d 0x18cc09e83b70ccd 0x10a4337866d0cc6) (w 0x186406a841d0846 0x18cc0ff83a481ab 0x75c1fc877d0e92 0x192c17c8ac1085e))) (q (q (w 0x19ca09ec00d048a 0x4f433788650922 0x10f422b86f1079a 0xa04141827d001a) (w 0x19ac213810b08ea 0x171206ac61901aa 0x354331861906aa 0x42e0bd826e81ab)) (q (w 0xd3a09ec3590589 0x65613783af043e 0x9bc0ca81c90635 0x20e43f141958016) (w 0x17743b5811906f6 0xb1409e816b00be 0x55c3e281ab03f6 0x654137810b075e)))) (q (q (q (w 0x1ea209ec4d907ae 0x151c25d8381120e 0x17ec16282d905e6 0x42c0ca813d08aa) (w 0x103c264410b875e 0x5e410b8a59092e 0xc6c1d7895d08aa 0xb142a3800b0d0a)) (q (w 0x17ec14782a30526 0x151a09ec10b075e 0xebc14784bb0096 0x42c14783650216) (w 0x42c147836482d7 0x1a1400581aa832b 0x26dc2a3818714b2 0x257415182930aea))) (q (q (w 0xfb40b5810b075e 0x42e09e8195037e 0x170a09ec2fd113d 0x4e42be85590246) (w 0x33606681828247 0x4e632989150ca1 0xfc07a80190515 0x11dc08a80f10686)) (q (w 0x175a00cc0d50612 0xe9c442403f884a 0x5ae3e6811281eb 0x5fc14f85f502b5) (w 0x6920c1c47908ea 0x1fc1a541879746 0x65623b8695062a 0x97c22b84c70919)))))) (q (q (q (q (q (w 0x7ec22884610dba 0x196c1878b570632 0x61404b41ab8c86 0x6aa04bc7c304ee) (w 0x1aca0c2c00b032a 0x97c3ab419586ee 0xc640fd865b08a2 0x6ae3218ad90dba)) (q (w 0xdd43598bbf08c5 0x7ec18781ab06d6 0x4b40ca41ab8632 0x196c0d585d500ae) (w 0x6ae391809a832b 0x1e1a0dfc22904ed 0x21842d941c9830a 0x84e223809a83ff))) (q (q (w 0x224210bc7630135 0x1c40e821700ea 0x84c321809b0016 0x6545d181c88427) (w 0x213414783b28393 0x84c17b81c916b2 0x26a0e4c1950016 0x268404d42139736)) (q (w 0x6540e48185030e 0x16743058242830b 0x65606283ce830f 0x726377810b0925) (w 0xf2448385490ad1 0x17540c2876b0d06 0x8fc04d42178cb6 0x90e2b485d5043f)))) (q (q (q (w 0x4640c285d50792 0x26a0a2c217028a 0x146410f42178396 0x6140a28a650cb6) (w 0x2e42c7838f0ad2 0x175453280f10baa 0x51432d8519030a 0x299441a86a4848b)) (q (w 0x61439e85d5028a 0x2c03f834b060e 0x87a03fc2450d2a 0x6142ea814514ca) (w 0x51402b838f0ad2 0x91623088ac843f 0x3c434a80b3079d 0x29942d986a5126e))) (q (q (w 0x163c03f81850baa 0x1fe10f8145174a 0x1a520a2c12d065d 0x1a9432181450a42) (w 0x1fc35985d5030a 0x354276421f8cb6 0xe06a800284df 0x13ca13ec0d509e1)) (q (w 0x354494427f81aa 0xa0e06a84e88503 0x5c2104c0d50411 0x354074417181aa) (w 0xa2e06a8aba81d3 0xc2a149c0d51505 0x35408042c581aa 0x67e06a819e8203))))) (q (q (q (q (w 0xd42117c0d5045d 0x35406042d981aa 0x83606a820c8183 0x27a047c0d5011d) (w 0x354036409f81aa 0x356108831a80db 0x5fa108c41f035d 0x1a44014401f803e)) (q (w 0xb8e21083368053 0x80a0fcc41b03f1 0x187c318430b857e 0x83218ac5c30623) (w 0x16642d7831b884e 0xc6a190c54f0b5a 0x155c31e863f0bc2 0xc8619088610637))) (q (q (w 0xc5419080990561 0x176a04cc09b00ae 0x26c2a885c10e56 0x1f0c12381d08643) (w 0x158c029856c848f 0x140eb81df0b7a 0x91e12381128663 0x91c21389dd0d9d)) (q (w 0x26c19083310636 0xc6c01184128637 0x2641bb8379064a 0x1bd402f830b0546) (w 0x1409a82f51186 0xafc25a800d0016 0x5405d827e826b 0x1564140809d00fa)))) (q (q (q (w 0x118c17782f105b2 0x12d40bf803d073e 0x170c32a85e5057e 0x1f632981350cb6) (w 0x11e432f803b0cad 0x5fc00681a508e6 0x196c11382bf096a 0xa940414281826a)) (q (w 0x9c19282f700b6 0x1f408c890b00ae 0x12d400580050502 0x2bf2013c2bf06e6) (w 0x1cd4275832505ee 0x1408c805706ee 0x6e40d6407d8016 0x16c1528059010a))) (q (q (w 0x1c417b8b4d013a 0xbc42ab4059857e 0x841cf84c1048e 0xa3c3ad82da8043) (w 0x1f3c2c8802109ba 0x1292010c81b0136 0x111419384910e4a 0x17c0108ac90aea)) (q (w 0x341bc80590f2a 0x9c03e8135096a 0x16da010c2bf06e6 0x63412e89e70a3e) (w 0x112c0b783390f86 0xa9c15482b50e22 0xa3c2fd82db0f9e 0x13c04d80991036))))))) (q (q (q (q (q (q (w 0x52c006800b00be 0x841c1879500e2 0x1f409a8011096a 0x8615f8373004e) (w 0x1c404c828f1281 0xddc179879500be 0x3415f84b50042 0x8402687948043)) (q (w 0xca43fc831c8043 0x9e01082bf0016 0x13648583170239 0x9c0bf82bf0a4d) (w 0x15bc11f85da804f 0x2e3418f85d080b3 0x170c2ea84f708ea 0x21618f817e80fb))) (q (q (w 0x13dc0e8847701b6 0xc4420e8021001a 0x16cc2bc8568813b 0x1f404e865b0c86) (w 0x17c038809b103a 0x15c0138021001a 0x1d0416d40278f2a 0xafc29f8011051a)) (q (w 0x8415f800b063a 0x692010c02701fa 0x5343bd40278d82 0x2764e481a480fb) (w 0x36e04d8ac91445 0x176c35c812d0cc1 0x52e39e81ae826b 0x6920c6cbad0349)))) (q (q (q (w 0xa5c2bd41ad8e4a 0x58a0dcc6350b82 0x109448c42818e4a 0x2e5c2c742978f9a) (w 0xc0409681250d66 0xa9632d85d50a32 0x1962153c7e50e21 0x28141f742bf907a)) (q (w 0xc2e17481c28603 0x21c2188c00d0349 0x106c3524317884a 0x1b240d2431b8cf2) (w 0xc9636381a48643 0xe7a193c14b0cfd 0x7ac57142e785ce 0xcc60f0810083d7))) (q (q (w 0x194219bc09b00de 0x63c2c343399166 0xcfe22e8788831f 0x49e2dc81270b65) (w 0x25e21a1c41d0811 0xec425b43458192 0xd5608c84d686a3 0x4641aa83a51215)) (q (w 0xd661d284ea86ab 0xd621aac11906aa 0x41c1a243598232 0x41e08c835506b2) (w 0x46408383a50e39 0xd1647d86ae820f 0xd5608d89070245 0xd22154c2a9020d))))) (q (q (q (q (w 0x1c179837701aa 0x112c1aa80c9020e 0x1c08c83550192 0xa5427540c98552) (w 0x2940bb40c98192 0x35621a8408814b 0x14d441581078a72 0x32416480fd0042)) (q (w 0x25cc1a241778e3a 0x3f429a817708ea 0x13ac06482c90042 0x2b431540fd8e3a) (w 0x13ac07e80c502ef 0x280a062c90b0e3a 0x14401c80830542 0x1c74275811900b6))) (q (q (w 0xe41c540519216 0x32408c80510592 0x314485871d09d6 0x144019837700a3) (w 0x20e3b5833e80a3 0x3162cf811f0b81 0x47402881190105 0x4a42b3402d805a)) (q (w 0x1cec2754083942e 0x81440f402d805a 0x46401c85be81fb 0x476485871d09d6) (w 0x12c08e81950591 0x4641d284eb0192 0xe2c06586de8193 0x242c38e80c90072)))) (q (q (q (w 0x14408c83a509d6 0x12640d2402d805a 0x129c0628b0080a3 0x107419840c58e8e) (w 0x9bc29182ba8193 0x6565578a56823b 0x1a82102c6910349 0x9be2f98b2f00da)) (q (w 0x69214ac4730349 0xde42d542a188fe 0xaee3bc81a48553 0x259a19fc71f0349) (w 0x1a340d24349875e 0x1ef4214840086ab 0x9f428543598136 0xe06385869c86cb))) (q (q (w 0x1a3c4f280430225 0xe160c285408087 0xe2e35885890d5d 0xb6405d80bd04fd) (w 0x9fe23180190d1e 0xb66366841f0da9 0x172c355842d0ac1 0xede13e86288747)) (q (w 0xf2e0a8814f03a9 0x1a8a1eac3f502fd 0x26bc0d243dd867a 0x2f0c07581a487bf) (w 0x30c07d80aa81d7 0xd12055c31903f6 0xcd428e43e38bae 0xfb60ec8096866b)))))) (q (q (q (q (q (w 0x10da1fec9dd0346 0xf7404d4401950a 0x11a40b481ec87bb 0x17e419689d3117a) (w 0x214432341698816 0x69423786a90c5a 0x12c3bf41ed8e7a 0x44c0f682cf01f2)) (q (w 0xcfc209c09b00de 0x107e16781ed0692 0x58e20f841302c5 0xb414ac29502fd) (w 0x58c052862d0827 0x107e167804a82c7 0x1a2a216c3ed03a1 0xd2419f441f883e))) (q (q (w 0x7b40b1841f059e 0x1d7427386aa83db 0x18e432886a903da 0x58e0b1869d129a) (w 0x1cf40f6c43b0c8d 0x2adc026433f90a2 0x58c19f841f8232 0x10be1068556867f)) (q (w 0x26c437859f120e 0x18f42f086310c82 0x21440b1833f0216 0x10ea19fc163083e) (w 0x186c2c2441f8e7a 0x10de32880d9024a 0x1c6c0f889070ac1 0x18e404d806f0346)))) (q (q (q (w 0x42c35184370ca2 0xcfc0b186a9083e 0x15f430d85a082c7 0x10dc4a6426584ca) (w 0x58e21a8162867f 0x18d439388bd11e9 0x14ec57b441f8816 0x167c10681690aae)) (q (w 0x17843188647058a 0xb1604d863b0c7a 0x243405984ff07a9 0x2042162c2c5086f) (w 0x26c20f82c505f2 0xc82162c1630816 0x209a190c73d02c6 0x2eac231441f85fa))) (q (q (w 0x8342ab841f087b 0x18f42f086310c76 0x110e16283210136 0x1b54570841f16d9) (w 0x107e04d846f0d22 0xabc13f872d05bd 0x4bc18489e502aa 0x19c03084ff02fe)) (q (w 0x243439380b300be 0x4be07c873d077a 0x110c097841f0931 0xb14190809b02c6) (w 0x27941578340825f 0xc7c0bf872700be 0xc8409781ed01f2 0x100c04d412f8e7a))))) (q (q (q (q (w 0x5560b1864d130a 0x694162c31f0d21 0x4be09781550e7a 0x5a20aacbab0b35) (w 0x5a60e687c304ae 0x4bc04d864d05a6 0x26a12bc163130a 0x4bc12b82d394ba)) (q (w 0x18ec5d5857284af 0x26c0b487268643 0x197c1a9857282d3 0x5fc19081690ca6) (w 0x5a612b812f063e 0x382190c3690c81 0xa64393805f0242 0xc2448a87d281c3))) (q (q (w 0xc8407c80e102fe 0x95c097873d02d2 0xf0c040873881c3 0x6ec3a48abd03ca) (w 0xb34404408185f2 0x5fc07c885b0b1a 0x26c1b4831f0c82 0x95c070876b0102)) (q (w 0x55431d40e1825e 0x15ec51e87a28243 0x24bc2cf81210f16 0x191c18f817f0612) (w 0x4bc07083590c92 0x197c10b86e28243 0xbf4105811282ab 0xb8402f8b1a82d3)))) (q (q (q (w 0x3e404d81cb02d2 0x88443c41cb8532 0x4e42ac83070206 0x72c30b86531486) (w 0x4e614880f90e7a 0x17c4f981690135 0xc2407c872715a6 0xb3402c809a82d3)) (q (w 0x3e410b86b90b2a 0x194c132866080b3 0x5fc42d816900b2 0x16607c873d0272) (w 0x4e632c82170dad 0x4840aa805906d2 0x16609780e106b2 0x3860b1843f0c69))) (q (q (w 0xcf2090c28b0a21 0x2df404d80e10cee 0x58c02c83490d02 0x4be17a815881c3) (w 0xbd402c80e10902 0x11cc19e40e181c2 0x193410b868882ab 0x56607081630c6a)) (q (w 0xb040c986990601 0x1362005c3af0016 0x178a0b4c28f07a6 0x10bc17e813d106e) (w 0xa6439f809b06d2 0x190431885e10c7a 0x4f602c815902d2 0x190409e877f0355))))))))) (q (q (q (q (q (q (q (q (w 0x3840ac81690c92 0xc7c0ac413d80b2 0x85c3ba833c8327 0xb3405c857c8357) (w 0x15641978653121a 0x4e439381ab00c2 0x4f40c9817f0136 0x3840ac81690eba)) (q (w 0x10e428b405980b2 0x1daa070c6a90d3a 0x4e607080818102 0x26c09c85830d45) (w 0x16433c831f02fe 0x1a2c1ee413982c6 0x3409c831f025e 0x4be0b180590cf2))) (q (q (w 0x3447784590915 0x122c477413984be 0x1aa209ec45904be 0x1a7421c86390272) (w 0x4e618f817f0d52 0x4e40acc2f90279 0x1aac31c800d0d52 0x1a8c1fe809a8273)) (q (w 0x1aac12f813902d2 0x19e434f800d025e 0x164328863902c6 0x20ac30d83f080b3) (w 0x1dac017412f8a56 0x58c097802f8232 0x186c2bd413980b2 0xf3401441938a72)))) (q (q (q (w 0x3c20681e90866 0x30c06f8229046a 0x46408182c9015a 0x81c01682fd14ee) (w 0x21b2007c62d09d6 0x4d412f800f0fb2 0x64c07c83a50136 0xcfc08c81250272)) (q (w 0x4bc058804d05fa 0x3e39e805902c6 0x5fc00783390f31 0x3e02c833f005a) (w 0x26c09a823910d9 0x3e40178169074a 0xcfc08c81250326 0x3c02680b105fa))) (q (q (w 0x58c02c812f001a 0x21ec30d86528053 0xb7c14382af02ca 0x402f810d05c2) (w 0x5a433086590846 0xa419c8631005e 0xef4058809b001e 0xbf419f802d02fe)) (q (w 0x58c02c812f009a 0xba407f809a8003 0x191c31d86430836 0x3fa007c73d0c6a) (w 0x1b2413440299342 0x26a017c8510d06 0x13617480298052 0x19e435486a50d3a))))) (q (q (q (q (w 0x4007802f0e7a 0x120c321400f8e7a 0x16618d81a4805f 0x18d4323846f005d) (w 0x23d2017c73d0002 0x1394233809b120e 0xbc42886830e4e 0x1aa2007c00f0002)) (q (w 0x4007831b0876 0x9fc0bf400f8e7a 0x26c059806709fe 0x190c1b081ec805f) (w 0x2d9a033c73d0002 0x29ac27f88230582 0x1a44354830d076a 0x2b6033800f08de))) (q (q (w 0xef4393802f1219 0x90a017c0f9059e 0x1afc01740df81f2 0x40e39e86b30c0a) (w 0x10da09cc3530109 0x3c000810306c2 0x2b43b2410380ce 0x408186a506c2)) (q (w 0x1f3c5c18540815b 0x69406f82fb14ee 0x19a06fcb7300fe 0x37c1b0800f086e) (w 0x3c05680670e7a 0xdec2d4400f8002 0x139412f825d0d56 0x19c056800f0d4a)))) (q (q (q (w 0x14dc0bf400f8002 0x1c9c02f831f05be 0x4152406781f2 0x106c1fa40ad801e) (w 0xb40bf882b129a 0xf5206fc0ad001e 0xd840078103805a 0x2e5c2c240ad815a)) (q (w 0x2b406c81638776 0x36606f800f024a 0x4b435983610205 0x37e0078001129a) (w 0x40e2ab8b970af5 0x2b41dd82cd0b09 0x3c09280d901be 0x1cf4241864c801f))) (q (q (w 0x1cf40178652815b 0x18c432886550bca 0x18449340d9815a 0x18c430b872700ce) (w 0x194439e80ad01b2 0x5fc11383f480cf 0x196c3288067005a 0x3e00784990002)) (q (w 0x435288510c85 0x1a0a033c0010d06 0x18ea056c3c91182 0x131c31a8647009a) (w 0x3664288686809b 0x364239843f02fd 0x1dcc014404d809a 0x131c02686a90d3a)))))) (q (q (q (q (q (w 0x21441c4863a8053 0x1345be8268809b 0x1b8404d404d8052 0x19e431c805901b3) (w 0x19c0008029009a 0x13658f83308053 0x19c31e85e10136 0x3c01480010392)) (q (w 0xdec344405990a2 0x18d4272825f08ce 0x166014806700b2 0x17cc34f83370cf1) (w 0x40e4806700b2 0x244a014c00f0052 0x2d5c359829912c6 0x1cc2f140598792))) (q (q (w 0xbc417089410aae 0x1cfc04d80ff05ca 0x191c31d877f0532 0x212033c4cd001a) (w 0xcbc0bf40df88e6 0x58405984ff02cb 0xa402c80670d6e 0xa406f8001001e)) (q (w 0x19e18f8b5680b3 0x16da0b0c31f0efd 0x97c12e86e306f6 0x19c0b080df09ca) (w 0x166014800100b2 0xa402c831f0d15 0x180c5af854080b3 0x1b42033c21f075e)))) (q (q (q (w 0x19e00680671102 0x19a06fc00d04d1 0x34007800104d2 0x2302014c0590052) (w 0x166014864d0672 0x1982033c32f0ca5 0xe3c033416194c2 0x18405c85590afa)) (q (w 0xc7c0bf8727121a 0xa431886510c2e 0x40c29c402980b2 0xa4092812900ae) (w 0x74c0b7829c80b3 0x26c20d81e100de 0x4b4085882b0d66 0x21b4171809a80cf))) (q (q (w 0x3e4016817f1056 0x20c5cb858c8207 0x169a041c12500ae 0x20c171852b071e) (w 0x3e403381030136 0xb40bf800100b2 0x253202cc029001e 0x49402b805902c6)) (q (w 0x23428740598052 0x94c0f9819d0d0a 0x9c4116823104a2 0x103c22a4067805a) (w 0x5e42a58a070336 0xa7409a862702de 0x26c0f08067075a 0x18b435983810d5a))))) (q (q (q (q (w 0x408583af0a72 0x34014812d001e 0x26b4436406780b2 0xb400086b30ef2) (w 0x1640068029025a 0x16401483e100ce 0x5fc239848280b3 0x196c23f864d005a)) (q (w 0xa402c865f0002 0x240c061817680cf 0x2414e81790016 0x242c2758057005a) (w 0x3c08586530216 0x2e033802900b2 0x2c32c84170825 0x16423f865f0cb6))) (q (q (w 0xe7a000c0010052 0x1b245b686b705d6 0xfca005c1a508de 0x1e402782c30eb2) (w 0x5041818086801f 0x8ac31487c28053 0x97c05b827d150e 0xa41ff89fc809f)) (q (w 0x164c1038141001e 0xde4371825f009e 0x16dc4c181150166 0x1b0c07680f701e6) (w 0x11bc348809b0c1a 0x191c04d806f0226 0x2c000846f0d92 0x13e03e86488017)))) (q (q (q (w 0x302005c00b0349 0x178404d832d03ae 0x129c36987610c7a 0x2c21a863480b3) (w 0x1cac344406780b2 0x77c2bc85a506f2 0x404d84290aba 0x1e603380590016)) (q (w 0x288203ec40b1179 0x4c0078029015e 0x160413e82070282 0x2a1c49286290452) (w 0x17ac33e809b04ce 0x3cc48c80b304be 0x734089811501ee 0x19ec03e868913ba))) (q (q (w 0x1e404d84290d0e 0x402c800b00ce 0x15b4214820c8017 0x3e361860d0d0e) (w 0x18ea014c4a70735 0x1660058635082a 0x974033c3790b6d 0x247203cc6db09ca)) (q (w 0x4460807d86f2 0x1e423784830016 0x164253800b0002 0x1b241a1809a80f3) (w 0x2c03c80838d06 0x2b7436d407980b2 0x21c2378028810f 0x120c36d40878136))))))) (q (q (q (q (q (q (w 0x2c043408d894e 0x2c041807900b2 0x1140ea400b80b2 0x2ec281828302ea) (w 0x44c0ed8621017a 0xe6c06082671736 0xef404d8b1f0852 0x192432385e10c7a)) (q (w 0x135406e817f0efe 0x18f402640458016 0x190c04d841b0bc2 0x16c3d24045808a) (w 0x77c3fe856d0706 0x5ec3e186d903ae 0xf4c4ae84d9078a 0x97c06e83af078e))) (q (q (w 0x13606e86e30136 0x45202cc4730735 0x18840898293017a 0x1e6037822d00b7) (w 0x184403c86b50225 0x1640d484a10492 0x114026809b00de 0x406e84d502fe)) (q (w 0xcc436d404d8016 0x1e603786c30c1a 0x164370807d0225 0x1bc000839702fe) (w 0xc4c264407d8136 0x1643708ad88107 0x1e403e808302fe 0x2c000809b1342)))) (q (q (q (w 0x322022c04d008a 0x16a026c09b00de 0x139c344405b839a 0x3740e2868700f3) (w 0x183c38c407d8c6a 0xebc4c9829f0446 0x19dc13486828107 0xde423340878106)) (q (w 0x21c0e2868309ca 0x431a867b00fa 0x22c2005c00b008a 0x1d2022c2bd05fa) (w 0x39c448831d000e 0x8415e856d047e 0x1e18f80450136 0xc7c022c73302fd))) (q (q (w 0x1ae44c5863a80eb 0x4003818b00ea 0x10741ce40078016 0x1b6c18f86910136) (w 0x1c005800d0d6e 0x3fc02f86f280fb 0x178432180c9083a 0x24b437e40878c7a)) (q (w 0xaf40c28385063a 0xb9453840af8042 0x10740f080ff048e 0xaf418f8087015e) (w 0x1c04d807d001a 0x26c30480010016 0x34003807d08de 0x400584650016))))) (q (q (q (q (w 0x19340148630800f 0x2e003809b0932 0x185c250839b0c99 0x1354330817f08e6) (w 0x197c318800b01ba 0x127c40a400b800e 0xd740bf857d0c2e 0x6dc32f88f701a2)) (q (w 0x1934005865b0ca6 0x1d432f400b800e 0x1e003800b0ca6 0xddc1ba814d09c9) (w 0xe5436d80070002 0xddc1ba804e8017 0xa4253808a8053 0x1c005846f072a))) (q (q (w 0xe3c59f400b8002 0x5fc343800f1736 0x27742148688801f 0xf4c4db81d7034a) (w 0x26c01484a706ea 0x2c348809b001e 0x191a007c0070002 0x2302027c687011a)) (q (w 0x1f6093807581da 0x53403e84e50d05 0xa4000837706ea 0x2c348800f009e) (w 0x190a005c001000e 0x18f42f08635009a 0x53419189b6801f 0x2c06e837707a6)))) (q (q (q (w 0x1322014c001000e 0xdd41d7895f02ce 0x1c04183c70052 0x2e00583af0002) (w 0xa615e82f31161 0x2e00080070016 0x1c000892b0ded 0xa400586170016)) (q (w 0x41a003c001000e 0x20ac096802d0ef2 0xaf4101400b800e 0xa3c17b82da8053) (w 0x4005804f857a 0x9e2005c0071216 0xde4264813506da 0x1c29c80010e3a))) (q (q (w 0xddc019400b8016 0x1c000800b0067 0x1ef423984088017 0x2c318865f02fe) (w 0x40278007005a 0x1362027c0071216 0xdb42ba83d3014e 0x11cc1bc84c9060e)) (q (w 0x197c016817f06a6 0x1c32980570002 0x15c1bb804f0016 0x812003c001000e) (w 0xed404d840714ba 0x1dba005c0071466 0x191c31d864305d2 0x1d42db404f8c6a)))))) (q (q (q (q (q (w 0x13c204846f0d92 0x1d6003800b0926 0x11bc5b982b90dc5 0x28cc249804f034a) (w 0x403a83790016 0x262c35c400b800e 0x18b438e812d06f2 0x2e000800b0a72)) (q (w 0x60400d836502e9 0x13e17580628037 0x1c72031c2d50c8d 0x1d601686910432) (w 0x3cc465801b0fc1 0x23044958b9b01ee 0x19342f283bd0c2e 0x2c47c80508037))) (q (q (w 0x5fa005c0071466 0x151406680518bbe 0x401083b50c06 0x5d203ec0070daa) (w 0x3340ab40838a16 0x21e30180210fd6 0x28cc005843b00f9 0xda436a407d800e)) (q (w 0x2361bc85b08117 0x29e02d87c304ba 0x29c36b805b13b9 0x5fc116809b06d2) (w 0x16a053c3b5010e 0x26c13b819704b2 0x21c0bf8321014e 0x1af202dc08b076a)))) (q (q (q (w 0xda4300408b86d2 0x1c03e808b00b6 0x1d202dc0010016 0x16c003886d06d2) (w 0x21c211805080b7 0x2c32c83b50c2e 0x2e02d80070002 0x10b2028c3131349)) (q (w 0x97c04d87f700de 0x254c033405b8dc6 0x16c343809b00de 0x1a1c58786470d86) (w 0x1c005862d0212 0x2d9c43c405b8002 0x1d60108313010e 0xfe41e18285048d))) (q (q (w 0xb7c28682db00be 0xfac2b682af05fa 0x26c3fb8369041a 0x191c30686c3074e) (w 0x1f600386d5161e 0x841e386030a89 0x2ab41bc86e2810f 0x1b6c03185b70136)) (q (w 0x402d808700fa 0x16e323862d0016 0x2c00080510879 0x75c08040518c76) (w 0x1f658f809a80c7 0x1d7c31a83130386 0x14432182e9070e 0x2c00386350c76))))) (q (q (q (q (w 0x246407840518002 0x2cc31240878426 0x21e0058001010e 0x22e23387d90135) (w 0x1e2053c3130df5 0x21c04d80a706f2 0x4028805b098e 0x246404540878016)) (q (w 0x692045cb0d0d02 0x26c52e80a7161a 0x2c0008007010e 0x2654445834a810f) (w 0x418980870136 0x218437240878016 0x1c04d805900de 0x5fc1bc80070116))) (q (q (w 0x402d8051010e 0x2c2402c80788117 0x144003809b0116 0x3ac02d808702fe) (w 0x1c043817f08e6 0xb415d405180b6 0x20ac09684210956 0x1c028853910da)) (q (w 0x11cc00684e080a3 0x11202cc07502fe 0x25a03cc00100ea 0x16400040878346) (w 0x1f4c005805b00a2 0x16c005800700f2 0x152c302405980a2 0x2ac164405b829e)))) (q (q (q (w 0x13ac38e800900f3 0x144010800b00b2 0x2c05340098002 0x2430b864d0002) (w 0x108c49a865f052a 0x2430b80070cb2 0xb40aa817e80a3 0x185c49a865f00a2)) (q (w 0x14600380090cb2 0xdcc07d871d0e65 0xf1c1d383eb055e 0x1d400e817f0632) (w 0x108c0d180510042 0x18c4000800b0c2e 0x1c32c89350cbe 0x101a004c0090ca6))) (q (q (w 0x1b6a005c691076a 0x1b0c306800b066e 0x322005c46f0d92 0x18f42f08643163e) (w 0x28cc00581a4803b 0x2e00382d3000e 0x18c432c88f90035 0x22005c0070016)) (q (w 0x1da400dc00106ea 0x1dd2028c009000e 0x1663bf8b570572 0x2c028801b072e) (w 0x6c051408b8002 0x20a045c0070116 0x1f840e8827d0302 0x2e6c07b80f3017a)))))))) (q (q (q (q (q (q (q (w 0x24ac1cb817f1182 0x196430b864d0346 0xb4c04585e50c62 0x1c00083bd0016) (w 0x2401980008017 0xb143c3400b8016 0x2c003800d00a2 0xc4403a80588107)) (q (w 0x4005808300a2 0x14400387cf0036 0x277412f83ec80b3 0x1afc36e8b190117) (w 0x11cc3b840978c86 0x197c32c865b0cc2 0x14400d80590c62 0x2c03a817f000e))) (q (q (w 0x2c2003c0010106 0x4005800706ee 0xecc0dd40018012 0x1b043a540078002) (w 0x2600080071466 0x28cc005cbb30349 0x6e00086c1000e 0xfac1f38199033d)) (q (w 0x564868727002a 0x5415782f505bd 0x1c9c1d4868f00be 0x1b3436a82d901f2) (w 0x28cc21580010d52 0x1c9c4d38246802b 0x288c407805f00e6 0x400a80530136)))) (q (q (q (w 0x6c00380090962 0x5600380010716 0x28cc00dc001004d 0x5400083b301b6) (w 0x10a004c009000e 0x1cf400d40158176 0x9e00480010df2 0xecc5648009001d)) (q (w 0x1b042048001004e 0x3b415440278002 0x437c80268087 0x13bc3a640278012) (w 0x43608009004e 0x24369801a8013 0x1460008745004f 0x402cc3b90d99))) (q (q (w 0x41dc863e80e7 0x20e1dc86ce80eb 0x2600480270002 0x5fc56983b90d41) (w 0x4004805309a2 0x36c028802700e6 0x9c02880010766 0x241dc86ae8013)) (q (w 0x2a004c001004e 0x186c2c5400b8d82 0x4fc36740278b5e 0x1e00086c1000e) (w 0x2400081890035 0x43608007031a 0x1c37c801a800f 0x1e00487150002))))) (q (q (q (q (w 0x6e003849b0035 0x1d400d405180e6 0x10940ac858080e7 0x101424d82330b16) (w 0x2ae24d813c8147 0x1040d8867d034d 0xa5c08982531762 0x2ac17c8305112e)) (q (w 0x97c1f2849b13ba 0x24003801b00e6 0x144118822d0002 0x1cc051861b080a) (w 0x24000801b00a2 0x126c0054041800e 0x6d417c80aa8017 0x104028800b0036))) (q (q (w 0x1e00380090002 0x400386f90035 0x1c58081a4800f 0x195c1dc80010d82) (w 0x692003c001000e 0x1a82004c001131e 0x2407c86a90a4a 0x19c371400b8002)) (q (w 0xde43e6401b81da 0xaa2020c4710d9e 0x1040d2405186ea 0x400580090036) (w 0x6e006804a8017 0x1060e38007008a 0x1d74020837b0c75 0x6a020c00b01de)))) (q (q (q (w 0x1db4107401b800e 0x75c5458abd0702 0x7c403786a71742 0x93400689850136) (w 0x1c7c205817f095a 0x36435240678eba 0x6c0068067130a 0x6e0058041095a)) (q (w 0x18ec020c0cf00a5 0x19e324862506ea 0x12bc1f2894f058d 0xd8c073859f01d2) (w 0x3431a863f0bc2 0x14033817f06a6 0x19241bc80530026 0x141ba863a800b))) (q (q (w 0x2c00d86470c92 0x1892002c001000e 0xcb404640418082 0x3b425587c303ae) (w 0x10402240678496 0x1141bb86b8808b 0x3b403386e30b72 0x1a1c06c86da808b)) (q (w 0x13e42d94067801a 0x1040bf83791232 0x3b4033805101da 0x3640e24067801a) (w 0x3402280670dba 0x6c00580070002 0x343ce4005800a 0x6e17b87968017)))))) (q (q (q (q (q (w 0x2e00480050015 0x3f404d84c50d0d 0xe3c19786b6808b 0x83405c856d0b26) (w 0x26c022817f01e2 0x14354860d0d86 0x10c4350400b8016 0x19e08b86ae808b)) (q (w 0x694039c9230f4d 0x23600280010226 0x1c8407880b3103d 0x140058001034a) (w 0x3d43a4400b811a 0x23045be408d92ce 0x2e002800b001a 0xc4c082815b053d))) (q (q (w 0x44a051c3c70042 0x2d9c1e7407380e6 0x8408280a302ba 0x694392831300e6) (w 0x2c00280070002 0x2764136805280e7 0x1bc3438375132a 0x1cc006809b0226)) (q (w 0x400380050016 0x44c37f809a8017 0x14005800d0147 0x1d74004400580e6) (w 0xe8a005c0050962 0x50c07183c90072 0x26a01cc0ef0c36 0xe040298013076e)))) (q (q (q (w 0x8cc2c280cb0072 0x277413b8229045a 0x3cc35485f30d3e 0x97c25880f901ee) (w 0x44c090809a8073 0x54c049820103ee 0xe413b80f104a2 0x1d74000800b04be)) (q (w 0x2e00380050962 0x400584b10501 0xb0c2f1400b800a 0x189425a8bcb019e) (w 0x3410986348073 0xb2c023811c80e7 0x2f4049ca6305ae 0x1c3c0398091021e))) (q (q (w 0x12c4073803902fe 0x2c4c31f85e106c6 0x28c0068635093a 0x12c40008009001a) (w 0x260058007000a 0xe62a282c306a1 0xe40208909031d 0x189425a80cb019e)) (q (w 0x6b40738313061e 0x2c00384b10002 0x14004825f0942 0x7cc3ab84508073) (w 0x97c18984a104a2 0x242508039035a 0x2c00280070002 0x203a004c075000b))))) (q (q (q (q (w 0x3e4029811300be 0x26c21386a10d5e 0x1640c486f90e8a 0x20c00080050012) (w 0x12005c001000a 0x36a01cc0010e8a 0x1401c818b0762 0x13f2020c00b0002)) (q (w 0x15ac0bf83750e66 0x1402c80410dde 0x20c003800b0002 0xada005c0050002) (w 0x109c135404184be 0x14004800b0136 0x6f41c140738002 0xc6401a86ca80eb))) (q (q (w 0xbd453f815d0e66 0x109c01080db0d5e 0x1cc02c809b112e 0xf040008007000a) (w 0x2b0202cc0050002 0xaf441982a3150a 0x1cc00580090072 0x36c0da400980b2)) (q (w 0x1400080090762 0x1400086f900e6 0x144f082a0800b 0x432b83b90002) (w 0x403b4009800a 0x3b44fa400b800a 0x128433088c10c62 0x24318864d0016)))) (q (q (q (w 0x8c448400b800a 0xe44ac800a8073 0x240008005000e 0xb3c4128224800f) (w 0x146c26940098046 0x400289e1000e 0x1e01681ac800b 0x1094013400b8002)) (q (w 0x49408f86ef025e 0x294005402787c2 0x41a283b9000a 0x1c002400b800a) (w 0x2e5c59d40078002 0x9c00340399742 0x402b800b0072 0x2e00281250252))) (q (q (w 0x4b408f805112b5 0xddc00280070016 0x9e005800500ae 0x9c01983b90689) (w 0x2e00280010016 0x2c00087250541 0x2522013c005005a 0xc402e80a9006e)) (q (w 0x298c33882e5036e 0x46442980b3021a 0xd4c48584eb0cae 0x19340bf865f0ca6) (w 0x27c4724037805a 0xdc02b403986a6 0xde002800b0002 0x24d401182f70449))))))) (q (q (w 0x9c01b8007018a 0x1e00580051216 0x1402b8377004d 0x2c32b83b9000e) (w 0x11743a440018002 0xf4423b817f08d6 0x402a81a50002 0x1e1818748800b)) (q (w 0x6cc0f589b5026d 0x26ca005c30307a2 0x40028023876a 0x9e0be80b4800b) (w 0x378002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031647),(1,1805962143481282566),(2,8892371094896412311583),(3,1139543212648366225),(4,8670983144970063331392),(5,1139547611097522321),(6,1695867),(7,8855364932641843576863),(8,14161666199),(10,11145232421792892571975234841137797478884422377478),(11,18278953995427402691493735433433858082),(12,2332729671694228797331117286088726),(13,118211392708750),(14,72543149528201983588302879),(15,76170813119897918897610784),(16,14698537099),(17,1121528814071767155),(18,8670938102372424892480),(19,1121528813870252146),(20,1085496718316495055),(21,16711803015),(22,1761313),(23,314455303284076803019633521035463023132703),(25,15101288481),(26,1058466322848080019),(27,1085494517748875295),(28,20106967042864568386717101345462673442),(29,136904701649103),(31,67077122220111),(32,37783138157505163483897887),(33,76472823218311416091238427),(34,569518308291935531589676826655),(36,71032915284523649231569030),(37,119861197521010),(38,34155844108748123067908127),(39,64983821524875130953785361),(41,126452830773345),(42,2039931),(45,1080899647851282467),(49,3590258876880532227482329226141710),(50,9335174026810422042738),(51,1035883995830878224),(54,19608425387565177549578421801301827606),(58,76170997614363008979525746),(60,554663332081441029865205547041),(62,13824901135),(63,131956496031856),(64,626472622171607642556918784115),(66,15503843414),(67,20273039395364177303120110212333535264),(68,119854687174686),(69,2535603292284119936378569713074208),(70,42041724009310157129226137126516351046),(71,16617317561419300461217300369379508230),(73,1226685282758394828713539193094746416206692358),(75,5111761502065739895848385288462368),(76,69521130536945440128909326),(77,46),(78,128650780196894),(80,98416425255046),(83,66196621237306433806270495),(84,6678442016945168629896),(86,8855419053356565659679),(88,13892812833),(98,8255332385),(100,279804674422274725315143262222),(106,64878904205371),(107,85771571175457),(111,13892501617),(112,42041866001037801945708377388228468768),(114,69823509790965174181945374),(119,119857236664347),(120,17594266632214),(126,1761487),(128,2231312664056356490545854004060174),(133,1058472921126355058),(136,50033282474015),(137,17594266632206),(138,17594266599438),(141,10470228001),(145,10201727009),(149,436875004458778641),(152,75264118786714892046442543),(153,8855473050372807278639),(155,9187564043223227007144),(156,1040445321497026649),(157,139104932995150),(158,4888575735319828703875573628756000),(162,3579078225698862096415),(165,119854485848167),(166,16912711741),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,76166496081821336859009071),(178,7895643362743281778719),(181,8486204891525504294926),(182,194621209362531),(184,255045873156951779398740230154),(185,932356183070351392),(191,1753174),(193,8338914685510407348327),(195,76472896852210410891444338),(197,1139543212648259791),(200,623994320736079376242646048800),(202,75264524642054431891218464),(210,8188248174),(215,67077927714919),(217,1121528813870252205),(219,1080977166776803392),(220,7600743153344813940783),(223,101709188136992),(224,1139547611097047154),(225,542281209871170356056636514318),(241,508932599234945041),(243,126457729695774),(247,4612167939325604216858),(248,355820107844632593),(250,16711999641),(252,34155733464320174276665358),(253,12013690994),(254,1053868704238125070),(255,72541305065464343868727310),(259,1085494515131949201),(260,309521886486575362342761734220),(262,272377034186562443665748516881),(264,67077927690343),(271,131951261270128),(272,118207634554944),(279,123615579857358102141861919),(283,1116976274834137118),(285,9187564045424867795058),(288,132505581248651),(290,139104932274290),(291,272366455864284397522408169486),(295,67078330392679),(298,1053962163867500591),(310,8080281956762583310425),(311,38219726973982721930944437940302110742),(314,35738154893360),(317,5608458752491461664792),(325,14942074387581001416719),(333,139104932913266),(335,1017933926738837618),(339,1139547609352028274),(341,623991297203883063285142380576),(342,136904768381079),(344,1035945570227568670),(346,15503859878),(348,563012080190840864),(351,128647155802155),(356,1008886590141939745),(360,1053960524197421170),(366,9298240006262598221958),(371,53331616178208),(374,9335106470618532020431),(389,4442367672172428807261992662589454),(392,13892501614),(393,120410953375858),(394,85766202195982),(395,463918595677175822),(396,120410684416114),(399,15503909071),(402,8486430082507559780430),(403,8486484171882576592974),(405,1121523315909550295),(406,139104396075184),(407,3579078225698459222047),(408,2292184662246825320349705143836686),(410,4390761986540853002263),(412,119851062648859),(413,294662978020053707956804640782),(414,67078129016879),(418,126458870415393),(419,1080987613613932574),(423,124258908258418),(426,927808601367396382),(427,128107534729330),(429,67078129066031),(431,144132232251121683),(435,1085466478122246202),(437,1139547609016713330),(439,136905573982418),(440,569495943164326704145473208351),(450,1080984316354281584),(452,62128917176352),(454,7674777843014065389655),(455,15100747921),(456,15571149015),(457,136905372311697),(459,127008291610738),(461,67078128787503),(463,6510215200),(464,616566985867709923645450575904),(469,67078129066049),(471,129208120270962),(472,15705358563),(473,15436898419),(474,15705333875),(479,63229301415995),(482,127558852821201),(483,124259511984242),(484,1080983764852793371),(485,60476293931022),(492,136905574113449),(495,1080990362594361408),(496,15101190177),(497,8486511147300516716577),(500,623994323983012571395736059946),(503,1058470170803470504),(507,68727396483163),(512,72846340857849055340355616),(516,64878904459323),(544,139104932995279),(546,134705409843314),(547,1080943082922696719),(550,1139547610090717298),(551,134155586650226),(553,1121528814205984993),(557,123708950945937),(559,1058460275534053515),(560,139104933027954),(561,6510280736),(566,15503999111),(573,15053083661530871677014),(579,8634004010904221769771),(580,68727664902204),(583,117655731068992),(586,9298194960925038927904),(594,131956831371382),(601,1135044011470176463),(604,136903292002418),(606,1121461185985126447),(607,1139547607003398258),(609,62265287912200165308760095),(610,355810211233259546),(613,3947959048583220944910),(621,1135044011470151795),(625,1121528814138876018),(629,15033630753),(631,131957100691567),(634,16712081561),(635,549504033309073455),(640,14462787851172166025302),(642,139104932528242),(643,3219811),(644,7600761203478927884320),(654,53332220182560),(656,14429610098),(662,360331405596942367),(665,1035908187906162790),(668,15032860705),(672,1080944184179867760),(673,127008224501875),(675,1099002568523825266),(678,16711590002),(681,391845605254864921),(682,119861197529203),(690,72543813867726802449195041),(697,53332421574688),(718,1139547610090455154),(747,67077592113239),(753,80273610948666),(755,80273610948672),(756,463919145969926223),(758,927821796849270862),(775,128107803238514),(777,127007485730958),(778,1008892084880801809),(781,132506251927705),(782,128650779820079),(786,120410952876146),(791,16711073902),(795,136904365744242),(807,136905305669750),(814,623965305298594712272333176848),(841,53332220059677),(843,126458199466099),(867,1035941171979771982),(883,6789108968389319221393),(884,8255332382),(885,68010157315489989753298958),(887,131956832059503),(890,13893189774),(892,16108011631),(896,9335174026808475754610),(899,8043744285425212391538),(902,9335174021863693795442),(904,139104932921458),(907,292766415130460189),(910,15033663521),(915,409860003831472142),(916,3579078213603831308302),(919,4058765613815044628494),(923,1121528813870030962),(929,139104932405362),(935,132506252337312),(938,16175079584),(960,136353804115998),(961,131955220668446),(962,67077927714903),(964,1013428127484059762),(981,67707889111224370044723232),(983,126457662529566),(985,16912441374),(989,113257147269167),(992,16711819448),(993,35738154827808),(996,113253992890390),(999,16108044399),(1008,4058765613814977445902),(1009,129208119345182),(1027,129200737411102),(1033,69521130536949837973872672),(1035,1058466323049865370),(1038,131951059410991),(1039,14430101654),(1045,123159127375905),(1047,7600761145750876053526),(1050,67076316872730),(1064,409871000759697439),(1065,463919145969901590),(1070,132506654736529),(1072,265729972281516046),(1077,1121528813870252208),(1078,128657893703713),(1099,126457662529583),(1104,136904701657295),(1110,16712106137),(1115,136904701657257),(1122,138555177181299),(1132,136905574195431),(1146,113259361722383),(1150,14430101657),(1155,15100780689),(1157,15033565217),(1166,131951865233435),(1173,113253993013263),(1184,114363102445707),(1185,98967590600762),(1195,8043465012764586795031),(1204,126458199466014),(1219,69521277867667910765576223),(1221,563016481592844347),(1224,16980582581),(1226,1008919572671488015),(1232,131955220668463),(1233,1080977167783157775),(1240,4501275802401184669725),(1241,136905372786914),(1242,139104932921525),(1245,1139543212648366256),(1249,1085466478122246174),(1252,15704481822),(1254,16174948382),(1256,16712081577),(1259,1139547611097038878),(1262,562985691509030944),(1263,136905372827855),(1265,4612194960923368488992),(1267,508942495779250208),(1287,8855491110952751194142),(1291,127001244287006),(1292,136904432885932),(1323,136905372786872),(1326,128656685785135),(1338,833228057832972320),(1351,15100805265),(1366,4612194960923368480800),(1369,3357573159633824243729),(1372,981897972759781408),(1378,136905372598448),(1380,129207784661199),(1397,508942496047685664),(1404,136354877857822),(1419,8634004010903483572238),(1420,1080992560945946667),(1423,113253590360079),(1425,1053968764628787306),(1427,14630739998),(1431,1035947775424913498),(1441,3210089279036695240729),(1443,594277109446578018561850343455),(1446,129206508986507),(1449,1135033564296872055),(1457,1135026961186545691),(1466,1080990362393010288),(1478,117655731068958),(1479,1080990368768385136),(1507,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdc52b821b0569 0x5fa002c001000a 0xf2c08040378f0a 0x15e1eb800080a3) (w 0x19ec31d87ab0135 0x26c4f380ac80b3 0x15c24b8229000a 0xae434440058002)) (q (w 0x17615c86aa80af 0x142039c04b02c9 0x52c31f407783c2 0x402a83248107) (w 0x1902041c08310a2 0xc5c17282b3011a 0x2c7c23c8289073e 0x5fc197863f0c6a))) (q (q (w 0x250a046c09b0096 0x155c1c989d10a9a 0x2461cf863505d6 0x10404688510d11) (w 0x400280830122 0x20e0a586a08083 0x1612046c041000a 0x5fc13780b9048a)) (q (w 0x1582048c6790096 0x75c0ef8ac50606 0x18e404886ab13ba 0x4002808d0136) (w 0x214400740418082 0x20c0208005064e 0x1cc0074005800a 0x1a92002c0050082)))) (q (q (q (w 0x17cc34f8679009a 0x1602c8041000a 0x3e4ca81e10e5d 0x178431e80631375) (w 0x2020c09b07a2 0x138c000804109b6 0x106000809b163e 0x10602080230001)) (q (w 0x11840e083d9026d 0x111446c404d8e6e 0x16617283c50386 0x9c22282e50385) (w 0x18f4031407391b2 0x16443540638bc2 0x10404d8b1f00c6 0x10631a800107a2))) (q (q (w 0x178431e83310135 0x14020807d0c86 0x1661d086888083 0x7844f186c500a1) (w 0xf5c1c8406380de 0x402a803700fb 0x138c23682dc806f 0x18dc1f782c30536)) (q (w 0x20e1d788b7078e 0x26c03780731365 0x23614d800080e7 0x26c03180970135) (w 0x1cc046808300aa 0x1402080370002 0x136026805880c7 0x134341829b00ad))))) (q (q (q (q (w 0x4020803700c6 0x1540d7863e806f 0xefc0b540418002 0x26c037804106f2) (w 0x10446280008083 0x5aa020c005006e 0x1bc03b404d86f2 0x2dd435d809b00af)) (q (w 0x69401b804108ea 0x452020c00100aa 0xefc31a406383f2 0x10601b80410cfe) (w 0xab2046c3350229 0x2b12048c6250c1e 0xb94175855706ce 0x12e418581c30c86))) (q (q (w 0x175c0bf40978626 0x15431f8097013f 0x11841b7409780de 0xf6c20040a38626) (w 0x2d4c037808d05ca 0x2341748b8f009a 0x5fc04b806f08f2 0x26c02a81a5014e)) (q (w 0x1402080370002 0x17b403a83b0809b 0x189404880cf053e 0x27c00080a30a42) (w 0xdc020804d0cfe 0xde000800500aa 0x75c2b183790c29 0x8c1e889bb000e)))) (q (q (q (w 0x400284db0002 0x1ab403b4007806e 0x1acc04d89950136 0x1aba003c037000e) (w 0xdc31d8007077e 0x75c42e8562800f 0x26540d181d103e2 0x20c358867b0136)) (q (w 0x1ac4007809a8047 0x18ec01186b30106 0x18ec02184c4801f 0x29c33d40238cf6) (w 0xdc00280070136 0x76404380928083 0x277426280bb017a 0x5fc23c828900da))) (q (q (w 0x8c35c825f0082 0xd8c02a809b132a 0x19ec35685f70c76 0x14003800f0d5e) (w 0xd3a002c0370002 0x2972003c0110142 0x212007c09b09c6 0xb40bf402388ee)) (q (w 0x1061df85c0806f 0x10e2e884190ba9 0x1362ea8aad0bb5 0x14e431880050b81) (w 0x16a036c6350852 0xe242e3405b82a2 0x1b5a03ac5cd0baa 0x12a03bc6d1155a)))))) (q (q (q (q (q (w 0x10c1df40858146 0x10e00085d10b82 0xa9a043c4ef0c5d 0x8c0d2408d8022) (w 0x45439389568123 0x25e43085708127 0x27e0008af903cd 0x5fc0c5857301c1)) (q (w 0x17542e68139063e 0x26c006880709ee 0x404f85d90b86 0x2844c585da8143) (w 0x17642e085c30fc6 0x1f8a050c001013e 0x206000809f0102 0xbe4040813d0bb5))) (q (q (w 0x1f8c40384f70baa 0x17642e085c3001a 0x284000809b013e 0x28618f87808103) (w 0x2042e984230621 0x27c05080010136 0x1e0406f40818002 0x2860008081005a)) (q (w 0xa409c838d0b95 0x176448585cd05fa 0x27c3f18081006e 0x1d3c00080a10baa) (w 0x46400080a10baa 0xcf42e940298102 0xb43c0809b0052 0x36000800d0102)))) (q (q (q (w 0x26c00680550265 0x195c23a83de8053 0x1292040c00d00aa 0x3402a85550d2e) (w 0xeaa04fc3b31592 0x12fa050c00d00aa 0xc42052c37f0e02 0x17c02840a78df2)) (q (w 0x18c432181e10c7a 0x2ae16081730136 0x5fc05585210bc5 0x170431d80a708f2) (w 0x1be4006802b0c7e 0x286428240ab813e 0x3456482bd00ca 0x194052800c80cb))) (q (q (w 0x29604f800d1322 0xc6440b80fb0705 0x34015802105ba 0x2acc00d8558815b) (w 0x694328801f004a 0x3402a809b0b86 0x1c4095856e815f 0x3e4160809b0dea)) (q (w 0xac29082dd00ba 0x7844ee800d015a 0xae435c405d8136 0x2bc053801f00ba) (w 0x29405580ad0df2 0x6c223405d813e 0x1acc352872900be 0x2bc053801f00ba))))) (q (q (q (q (w 0x27c056809b0df2 0x176a00dc0a50156 0x2bc00d85d50572 0x2ac04f80ad0df2) (w 0xaf4024401b814a 0xbc32840498042 0x179432a85c30ca6 0x17600680550c62)) (q (w 0x64035810f0029 0x170431d86390192 0xb3c2f0863d0c86 0x5600680550136) (w 0xc7c0bf84770979 0x1a9200cc09b001a 0x1afc2ea86b3005e 0x17400a80190c0a))) (q (q (w 0x154024831f02fe 0xef41f2800d0056 0xc7c24740158036 0x541d788a08033) (w 0x20d200ac00d0036 0x13dc4b48b2f01de 0x574183831500fe 0xb844a0836b00be)) (q (w 0x85410e881f030e 0x14143a182a306f6 0x19417988ad0e22 0xac02a809b08c2) (w 0x6e04f800d002a 0x207c27b847902fd 0xe140ae8131006a 0x26c56480210012)))) (q (q (q (w 0x54006802b00aa 0x117c1104009813e 0x7c012881f05e6 0x18c4330865107ee) (w 0x6c04f86f9002a 0x28432140258012 0xbc07e8494805f 0x9601280090036)) (q (w 0x9405380fd003d 0x3401d801b0012 0x30c3734009802a 0x1c740158b4d0592) (w 0x34275823d1216 0x2600483e10012 0x2400ac7cf0621 0x96c00b89e68037))) (q (q (w 0x17f435d87c304b2 0x2c8c23a81e10346 0x243e7801b16ea 0x5e04080290136) (w 0xf1c1c284f70bcd 0x3401580550042 0x3200dc3b10136 0xcf403b401f810e)) (q (w 0xf1c0c18532804b 0x3401580210053 0xd600b80090762 0x26c2ce81f304a9) (w 0x3400480170762 0xa2c0ee815e8093 0x1760b887e1039e 0x194431880950221))))))) (q (q (q (q (q (q (w 0x98402e833901e2 0x19841fd848904c6 0xb442f3803d0092 0x196415f847902fe) (w 0x179432a865b0cae 0x3401580550c62 0x7c01a809b0f9e 0x1132024c009002e)) (q (w 0x5fc1d88065811a 0x1ae006863f08f2 0xe7c177820908c5 0x18ec035864907f6) (w 0x11f431e86410c86 0x1ae00f800d00aa 0x34226808d0e19 0x5c00f80350762))) (q (q (w 0x277436b40718012 0x23f41af859480ef 0x1b14308803d00ba 0x1f0c12c825b0346) (w 0x2ab404d81e116c6 0x1f3c006802b0322 0x1dc15582d10136 0x26c0f08071092a)) (q (w 0x7c01a804900d6 0x1b7201ec009002e 0xf245c7806503de 0x1ac01e8b190da2) (w 0x26c00f80350092 0x5c00483b1001a 0x84153870c803f 0x167400881fb02b6)))) (q (q (q (w 0x175455685db089a 0x5c00f85c10b86 0x24006802b0762 0x2430e401f8136) (w 0xdac0b040358136 0x7ec1e38319074e 0xf601580210bce 0xf4328831f02c9)) (q (w 0x196432980350032 0x2400686310cb6 0x5200cc01f0136 0x56004801f0046) (w 0x83402f86130aad 0x178404d81e100a2 0x7c00487cf0c7a 0xc641b540238032))) (q (q (w 0x56c227403583f6 0xac010803502ba 0x29d4282403588c2 0x64006809b007b) (w 0x184c32e4049802a 0x68c0e8805f00c2 0x26c0f087cf00ee 0x7c00c80230092)) (q (w 0x5140bf40238012 0x190c01086a5063e 0x12410f85408093 0x6400a80230d66) (w 0x5600f800d0056 0x13dc01e831f1719 0x170c2ea8aad0bb6 0x15400f80150b82))))) (q (q (q (q (w 0x168200ac09b001a 0x156422d814d1362 0x26c31882bf03c6 0x5a00cc00d00aa) (w 0x1f3c00680550122 0x4440f40178012 0x11841d8844d0a8e 0x4601a82f305da)) (q (w 0xac01080290035 0x241d88017001a 0x4400c865a8037 0x340048015002e) (w 0x7e0a68aea8033 0x3f424a8025005d 0x5c008809b00aa 0x6c0068009002a))) (q (q (w 0xec00640198032 0x13200cc0150032 0x17042e180170022 0x2400680150032) (w 0x15410840118136 0x244368345001a 0xed400688a10022 0x8403c40098012)) (q (w 0x9141be401589d6 0xac008801509d6 0x440588009001a 0x2312004c01107c2) (w 0x4600680090882 0x5600684410011 0x5e004823b0019 0xa340ae80070699)))) (q (q (q (w 0x2401585210482 0x10344ef4007801a 0x1c4e8854d0e0e 0x12cc004800d002e) (w 0x240088015001a 0xa1c1a6817e800f 0x1f2429680630166 0x1c495864d0b86)) (q (w 0x26c32d8653036e 0x1403a4009800e 0x1c04d89a10012 0x1c24386348013) (w 0x4612785d8801b 0x15a00ac64f0085 0x1b1c2e886570d76 0x1bbc00a847516ea))) (q (q (w 0x13200ac09b000e 0x42e085c306ea 0x1bbc317809b0012 0x457c4017800e) (w 0x170c49586ea8033 0x170200dc0070c62 0x7604d8007003a 0x6a010c3770011)) (q (w 0x8e004809b003a 0x5fa00fc0a3003d 0x9600c801f1026 0x26c00389a303fd) (w 0x262011c0230042 0x7c012838f11ea 0x6c00c84c70046 0x1c04d8015002e)))))) (q (q (q (q (q (w 0x5c1a380210012 0xd6a00ac009002a 0x26c00085d5164e 0x6e0038ab8802f) (w 0x1c377862f002d 0x6c04d4017802a 0x261c363401f802a 0x8604d800708ea)) (q (w 0x19fa00ec01d003d 0x5fc23c80671686 0xe64003807b0096 0x5c010809b0012) (w 0x84025401f802a 0x860038015002e 0x5fc597847906e1 0x26c00e801f0042))) (q (q (w 0x12a00ec017002a 0x742e8896908ea 0x560038015002e 0x5e37487e31391) (w 0x26c00085c309ee 0x18bc00085d5002a 0x76003809b1342 0x8dc2cb825d04e9)) (q (w 0x132a00fc38f120e 0x78450b801f11ea 0x17042e185c708de 0x2400385d90baa) (w 0x26c000801d002a 0x5fc1958542803f 0x7c00e801508ee 0x341f440218012)))) (q (q (q (w 0x78402d80e5045e 0x42c2838ab902da 0xe5c280847b0536 0x541de80070652) (w 0x7c23e801d098e 0x3601080090136 0x1682011c0830215 0x18c42e1857d0aa6)) (q (w 0x2d0c0378096804b 0x53457580248053 0x84006817f0536 0xe3c00a801f0136) (w 0x2c5a012c009120e 0x340bf8a0f0676 0x9400388f5103a 0x5400f80210046))) (q (q (w 0x74266809b0012 0xddc0fa81488057 0x5401582e5074a 0xae0128009003e) (w 0x23d404980070371 0x5fc0fa81fd000e 0xac00d81e1001a 0x84004801f0046)) (q (w 0x26c01288f5002a 0xcac004400d800e 0x11dc0bf801f002a 0x241c48e401d803a) (w 0x2c640f881130ad2 0x54004801d0046 0x1754341865b003e 0x1c006809b1346))))) (q (q (q (q (w 0x1a0c2ea809b168e 0x26003800d0c86 0x159406284ad0071 0x1e0401b85cd0136) (w 0x16ec2e08009005a 0x174400385c70b86 0x42006c0010bb2 0x17440048033164e)) (q (w 0x1f8a006c00d0002 0x1c2e087830812 0x240168781013a 0x3400380010f06) (w 0x463c28036801b 0x3600680010ba9 0x15400483e3006d 0x2a3c00386ef001a))) (q (q (w 0x1f0200ac0090232 0x242c09183a5047a 0x76004800d0232 0x13aa008c0550021) (w 0x24006801503ea 0x46400e8a8f003a 0xcb44e440098012 0x11bc06a400d8f66)) (q (w 0x1c2e385c10bb2 0x22c2ed40158002 0x42e185cf0b82 0x7e0038354803b) (w 0x7c3c083790095 0x285c04d81a3003a 0x1eca00ac007002a 0x640d28b2706f2)))) (q (q (q (w 0x7600080070f5e 0x170400e80170029 0x51c3aa40158002 0x7e11b8716803b) (w 0x1c000839b0b8d 0x14c13686928043 0x2c9c3d983750b9a 0x542cb85d90dd2)) (q (w 0x6401080010b86 0x18945e340198136 0x285c06581a304a6 0x1764010846f0f02) (w 0x17042e1859704ba 0x6400f8001002e 0x170400a85970136 0x94a00ac0010b86))) (q (q (w 0x74418b8273008e 0x13ec00181a100d2 0x214c2f48095017e 0x270c0068429006e) (w 0x4c06380310152 0x242c2e6805306a6 0x17042ec80090e3a 0x1c2e385c30b76)) (q (w 0x26c00a80370232 0xe06980010ba2 0xc30d801d01ad 0x5400085c30012) (w 0x46c1bb80888007 0xb43c0800309d6 0x171c04d8429002a 0x692001c0070002)))))))) (q (q (q (q (q (w 0x10a40168781002e 0x5400080070b8e 0x12000c0030136 0x225c3174003800e) (w 0x16000809b000e 0x3600484f50001 0x1c3c4837b1189 0x23c23140138012)) (q (w 0x131417380b701ee 0x19542f286310f92 0x15f400386530c9a 0x26c44b8003001a) (w 0x4c432b4015800e 0x1b1c23a863f008a 0x2cc4174017800e 0x5c009804b0c4a))) (q (q (w 0x1c04d8001000a 0x1c2614005802a 0x91c483827a8027 0x5e03780291686) (w 0x142410689070ab9 0x6e400b85eb0cfa 0x225c00a80070026 0x5fc006809b000e)) (q (w 0x1ebc0204005800a 0x125a006c5d1000e 0x176c1ab825f037e 0x1704003800d010a) (w 0xac400080050b86 0x15400380050f5e 0xccc0bf40058002 0x1f24027851d0a5a)))) (q (q (q (w 0x1c32682eb0f76 0x194c004800b0ab2 0x3600080050136 0x1400684db0011) (w 0x10a409d400d8002 0x1e14000809b0012 0x1402a807d02fe 0x16433d40138002)) (q (w 0x3400980030852 0x4003809b00da 0x6a006c009000a 0x3c001864d00e6) (w 0x24003800d0136 0x4da001c0050002 0x26d44e884530822 0x2400184db07a2))) (q (q (w 0x9a006c001000a 0x4001800d05fe 0x6ca001c009000a 0x3600489d7139a) (w 0x2400681950bb5 0x170c2e08001000a 0x4400040038006 0x1c04d88970006)) (q (w 0x400584da800b 0x242a002c009000a 0x2e08c80090eaa 0x4da006c03f0689) (w 0x3439b8393040e 0x143aa882b09d6 0xc08c80370016 0x24003800100aa))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h91 h95 h97 h100 h108 h110 h114 h184
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1290 18),Z2761,Z4007⟩,⟨Z387,(R u34 (R u1 Z1668 1) 34),Z3075,Z4109⟩,⟨(R (R Z668 u79 79) u93 93),(R u100 Z2055 100),Z3491,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z971 18),(R u110 (R (R Z2380 u102 102) u106 106) 110),Z3928,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u95 (R u91 Z1379 91) 95),(R u63 Z2820 63),(R Z4025 u87 87)⟩,⟨(R u65 Z446 65),(R u100 (R u98 Z1826 98) 100),(R u63 Z3128 63),Z4127⟩,⟨Z781,(R Z2116 u97 97),Z3661,Z781⟩,⟨Z1037,(R Z2460 u176 176),(R Z3946 u96 96),Z1037⟩⟩,⟨⟨(R u1 Z206 1),Z1440,(R Z2935 u185 185),(R Z4060 u93 93)⟩,⟨(R Z536 u27 27),Z1894,(R u63 Z3232 63),Z4147⟩,⟨Z814,(R Z2195 u171 171),Z3852,Z814⟩,⟨(R u82 Z1113 82),(R Z2615 u179 179),(R (R Z3965 u79 79) u93 93),(R u82 Z1113 82)⟩⟩,⟨⟨Z308,Z1507,Z2992,(R Z4078 u96 96)⟩,⟨(R Z615 u108 108),(R (R Z2009 u111 111) u119 119),(R u63 Z3271 63),Z4166⟩,⟨(R u82 Z901 82),(R Z2249 u36 36),Z3908,(R u82 Z901 82)⟩,⟨Z1191,(R u100 Z2693 100),(R Z3985 u93 93),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1306 18),Z2779,Z4011⟩,⟨Z404,Z1763,(R Z3093 u188 188),Z4113⟩,⟨(R u110 Z716 110),Z2076,Z3500,(R u110 Z716 110)⟩,⟨(R u82 Z998 82),(R u63 Z2390 63),Z3932,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R u63 Z2826 63),(R Z4030 u87 87)⟩,⟨(R u65 Z452 65),(R u100 (R u98 Z1838 98) 100),(R u63 Z3138 63),Z4131⟩,⟨Z785,Z2170,Z3703,Z785⟩,⟨Z1059,Z2499,Z3951,Z1059⟩⟩,⟨⟨(R u1 Z213 1),Z1456,Z2948,(R Z4064 u93 93)⟩,⟨Z547,(R (R Z1903 u97 97) u102 102),(R u63 Z3238 63),Z4154⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z2218 u108 108) u111 111),Z3868,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2645 u119 119) u123 123),(R Z3970 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨Z316,Z1514,(R (R Z3015 u106 106) u114 114),Z4085⟩,⟨Z619,Z2019,Z3317,Z619⟩,⟨(R u82 Z907 82),(R (R Z2300 u46 46) u173 173),Z3914,(R u82 Z907 82)⟩,⟨Z1224,(R Z2722 u181 181),Z3991,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1329 82),Z2794,Z4015⟩,⟨(R u1 Z417 1),(R u100 Z1779 100),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4118⟩,⟨(R (R Z747 u31 31) u143 143),Z2089,Z3560,(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1008 82),(R u63 Z2398 63),Z3937,(R u82 Z1008 82)⟩⟩,⟨⟨Z172,Z1412,(R (R Z2907 u119 119) u128 128),(R (R Z4050 u93 93) u96 96)⟩,⟨(R (R Z510 u66 66) u106 106),Z1854,Z3177,Z4136⟩,⟨Z789,Z2178,Z3756,Z789⟩,⟨(R u18 Z1077 18),(R (R Z2537 u97 97) u114 114),Z3956,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u157 157),(R (R Z2961 u123 123) u125 125),(R Z4069 u96 96)⟩,⟨(R Z560 u79 79),(R Z1979 u167 167),(R u63 Z3244 63),Z4158⟩,⟨(R u18 (R u1 Z836 1) 18),Z2224,(R Z3897 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2678,(R Z3975 u79 79),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z330,Z1618,(R u63 Z3023 63),Z4097⟩,⟨Z628,Z2031,Z3325,Z628⟩,⟨Z924,Z2320,Z3918,Z924⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z2748 u119 119) u125 125),Z3996,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u91 Z1370 91),(R u63 Z2811 63),(R Z4020 u87 87)⟩,⟨(R u1 Z424 1),Z1789,(R (R Z3123 u108 108) u128 128),Z4122⟩,⟨Z777,Z2109,Z3637,Z777⟩,⟨Z1021,Z2435,Z3941,Z1021⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1428 91),(R Z2911 u128 128),(R Z4055 u93 93)⟩,⟨Z519,Z1875,(R (R Z3201 u46 46) u190 190),Z4140⟩,⟨Z794,Z2186,Z3813,Z794⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2560 18) 34),Z3960,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,Z1501,Z2966,(R Z4074 u96 96)⟩,⟨Z608,Z1997,(R u63 Z3267 63),Z4162⟩,⟨(R u82 (R u65 Z862 65) 82),Z2235,(R Z3903 u96 96),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1184,Z2682,(R Z3979 u79 79),Z1184⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z1630 u31 31) u160 160),(R u63 Z3035 63),Z4104⟩,⟨Z634,Z2045,Z3422,Z634⟩,⟨(R u91 Z952 91),(R u110 Z2365 110),(R Z3922 u87 87),(R u91 Z952 91)⟩,⟨(R u91 Z1265 91),Z2753,Z4000,(R u91 Z1265 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1293 18),Z2767,Z4008⟩,⟨Z401,(R u34 (R u1 Z1669 1) 34),Z3081,Z4110⟩,⟨(R (R Z670 u79 79) u93 93),(R u100 Z2056 100),Z3495,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z972 18),(R u110 (R (R Z2381 u102 102) u106 106) 110),Z3929,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1381 91),(R u63 Z2821 63),(R Z4026 u87 87)⟩,⟨(R u65 Z447 65),(R u100 (R u98 Z1828 98) 100),(R u63 Z3135 63),Z4128⟩,⟨Z782,(R u34 Z2119 34),Z3665,Z782⟩,⟨Z1038,(R u110 Z2476 110),Z3947,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R Z1446 u96 96),(R Z2938 u185 185),(R Z4061 u93 93)⟩,⟨(R u91 Z541 91),Z1898,(R u63 Z3233 63),Z4149⟩,⟨Z816,(R Z2196 u171 171),Z3854,Z816⟩,⟨(R u82 Z1115 82),Z2623,(R (R Z3966 u79 79) u96 96),(R u82 Z1115 82)⟩⟩,⟨⟨Z309,Z1509,Z2995,Z4079⟩,⟨(R Z616 u108 108),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63),Z4167⟩,⟨(R u82 Z902 82),Z2276,Z3909,(R u82 Z902 82)⟩,⟨Z1192,(R Z2695 u114 114),(R Z3986 u93 93),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),Z2781,Z4012⟩,⟨Z405,(R Z1769 u36 36),(R Z3094 u188 188),Z4114⟩,⟨Z718,Z2083,Z3505,Z718⟩,⟨(R u82 Z999 82),(R u63 Z2392 63),Z3934,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1406,Z2859,(R Z4031 u87 87)⟩,⟨Z455,(R u100 (R u98 Z1841 98) 100),(R u63 Z3139 63),Z4132⟩,⟨Z786,Z2172,Z3706,Z786⟩,⟨(R (R Z1070 u87 87) u93 93),Z2512,Z3952,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z226 65),Z1457,Z2958,(R Z4065 u96 96)⟩,⟨(R u91 Z548 91),(R u34 Z1906 34),(R u63 Z3239 63),Z4155⟩,⟨(R (R Z827 u79 79) u96 96),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3872,(R (R Z827 u79 79) u96 96)⟩,⟨Z1132,(R (R Z2646 u119 119) u123 123),(R Z3971 u79 79),Z1132⟩⟩,⟨⟨Z317,Z1516,(R (R Z3016 u106 106) u114 114),Z4091⟩,⟨Z620,Z2020,Z3318,Z620⟩,⟨(R u82 Z910 82),(R Z2302 u173 173),Z3915,(R u82 Z910 82)⟩,⟨Z1227,(R Z2726 u181 181),Z3993,Z1227⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1334 82),(R (R Z2804 u102 102) u114 114),Z4016⟩,⟨(R u1 Z420 1),(R u100 Z1780 100),(R (R Z3119 u123 123) u128 128),Z4119⟩,⟨(R (R Z748 u31 31) u143 143),Z2102,Z3613,(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1009 82),(R u63 Z2399 63),Z3938,(R u82 Z1009 82)⟩⟩,⟨⟨Z175,Z1413,(R Z2908 u119 119),(R Z4051 u93 93)⟩,⟨Z512,Z1866,(R (R Z3198 u46 46) u190 190),Z4137⟩,⟨Z791,Z2179,Z3767,Z791⟩,⟨(R u18 Z1081 18),(R (R Z2538 u97 97) u114 114),Z3957,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u157 157),(R Z2963 u125 125),(R Z4070 u96 96)⟩,⟨Z565,(R Z1982 u167 167),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z4159⟩,⟨(R u18 (R u1 Z838 1) 18),Z2229,Z3899,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u100 Z2679 100),(R Z3976 u79 79),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z333,Z1620,(R u63 Z3024 63),Z4099⟩,⟨Z630,(R u100 Z2042 100),Z3327,Z630⟩,⟨Z936,(R (R Z2328 u111 111) u125 125),(R Z3919 u79 79),Z936⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z3997,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 (R u91 Z1372 91) 95),(R u63 Z2814 63),(R Z4022 u87 87)⟩,⟨(R u1 Z426 1),Z1790,(R u63 Z3125 63),Z4123⟩,⟨Z778,(R (R Z2112 u97 97) u106 106),Z3639,Z778⟩,⟨Z1023,(R (R Z2456 u46 46) u176 176),Z3942,Z1023⟩⟩,⟨⟨(R Z188 u66 66),(R u91 Z1429 91),Z2912,(R Z4056 u93 93)⟩,⟨Z525,Z1877,(R u110 Z3220 110),Z4141⟩,⟨Z795,Z2190,Z3817,Z795⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2561 18) 34),(R Z3961 u79 79),(R u82 Z1107 82)⟩⟩,⟨⟨Z275,Z1502,Z2977,(R Z4075 u96 96)⟩,⟨Z612,(R (R Z2005 u111 111) u119 119),(R u63 Z3268 63),Z4163⟩,⟨(R u82 (R u65 Z864 65) 82),Z2236,Z3904,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1187,(R u100 Z2690 100),(R Z3980 u79 79),Z1187⟩⟩,⟨⟨Z353,(R (R Z1631 u31 31) u160 160),(R Z3042 u27 27),Z4105⟩,⟨Z651,Z2046,Z3427,Z651⟩,⟨(R u91 Z963 91),(R u110 Z2371 110),(R Z3924 u93 93),(R u91 Z963 91)⟩,⟨(R u91 Z1277 91),Z2755,Z4003,(R u91 Z1277 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1297 18),Z2768,Z4009⟩,⟨Z402,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3087,Z4111⟩,⟨(R u110 Z710 110),Z2057,Z3496,(R u110 Z710 110)⟩,⟨(R u18 Z981 18),(R u63 Z2385 63),Z3930,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u95 (R u91 Z1384 91) 95),(R u63 Z2823 63),(R Z4028 u87 87)⟩,⟨(R u65 Z449 65),(R u100 (R u98 Z1829 98) 100),(R u63 Z3136 63),Z4129⟩,⟨Z783,(R u34 Z2125 34),Z3670,Z783⟩,⟨Z1043,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3949,Z1043⟩⟩,⟨⟨(R u1 Z211 1),Z1453,Z2946,(R Z4062 u93 93)⟩,⟨Z542,(R (R Z1900 u97 97) u102 102),(R u63 Z3235 63),Z4151⟩,⟨Z818,Z2211,Z3857,Z818⟩,⟨(R u82 Z1119 82),(R (R Z2641 u119 119) u123 123),(R Z3967 u79 79),(R u82 Z1119 82)⟩⟩,⟨⟨Z310,Z1510,Z2998,Z4081⟩,⟨(R Z617 u108 108),Z2011,(R u63 Z3273 63),(R Z617 u108 108)⟩,⟨(R u82 Z903 82),(R (R Z2297 u46 46) u173 173),Z3912,(R u82 Z903 82)⟩,⟨Z1200,Z2700,(R Z3987 u96 96),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1325 82),Z2783,Z4013⟩,⟨Z406,(R u100 Z1777 100),(R Z3096 u188 188),Z4115⟩,⟨Z729,Z2086,Z3521,Z729⟩,⟨(R u82 Z1000 82),(R u63 Z2394 63),Z3935,(R u82 Z1000 82)⟩⟩,⟨⟨Z139,Z1407,Z2897,(R Z4032 u87 87)⟩,⟨Z486,(R (R u100 Z1850 100) u108 108),(R u63 Z3140 63),Z4133⟩,⟨Z787,Z2173,Z3725,Z787⟩,⟨(R (R Z1071 u87 87) u93 93),Z2513,Z3953,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1467,(R (R Z2959 u123 123) u125 125),(R Z4067 u96 96)⟩,⟨(R u91 Z554 91),(R u34 Z1911 34),(R u63 Z3241 63),Z4156⟩,⟨Z830,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3895,Z830⟩,⟨Z1139,Z2647,(R Z3972 u79 79),Z1139⟩⟩,⟨⟨Z318,Z1545,(R (R Z3017 u106 106) u114 114),Z4093⟩,⟨Z621,Z2021,Z3321,Z621⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u110 Z2307 110),Z3916,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2736,Z3994,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 (R u91 Z1368 91) 95),(R (R Z2805 u102 102) u114 114),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u1 Z421 1),(R u100 Z1781 100),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4120⟩,⟨(R (R Z749 u31 31) u143 143),Z2103,Z3632,(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R u63 Z2401 63),Z3939,(R u82 Z1011 82)⟩⟩,⟨⟨(R u100 Z176 100),(R u91 Z1423 91),(R (R Z2909 u119 119) u128 128),(R Z4053 u93 93)⟩,⟨Z513,Z1867,(R Z3199 u190 190),Z4138⟩,⟨Z792,Z2180,Z3773,Z792⟩,⟨(R u18 Z1087 18),(R (R Z2539 u97 97) u114 114),Z3958,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u157 157),(R (R Z2964 u123 123) u125 125),(R Z4071 u96 96)⟩,⟨Z575,(R Z1983 u167 167),(R u63 Z3265 63),Z4160⟩,⟨(R u18 (R u1 Z840 1) 18),Z2230,(R Z3900 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2680,(R Z3977 u79 79),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1628 u31 31) u160 160),(R u63 Z3029 63),Z4101⟩,⟨Z631,(R u100 Z2043 100),Z3328,Z631⟩,⟨(R Z941 u27 27),(R u110 Z2358 110),Z3920,(R Z941 u27 27)⟩,⟨Z1242,(R Z2751 u125 125),Z3998,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 (R u91 Z1373 91) 95),(R u63 Z2815 63),(R Z4023 u87 87)⟩,⟨(R u65 Z437 65),Z1791,(R u63 Z3126 63),Z4124⟩,⟨Z779,(R (R Z2114 u97 97) u106 106),Z3641,Z779⟩,⟨Z1025,(R (R Z2458 u46 46) u176 176),(R Z3943 u87 87),Z1025⟩⟩,⟨⟨Z194,(R u91 Z1430 91),(R Z2933 u185 185),(R Z4057 u93 93)⟩,⟨Z530,Z1892,(R u110 Z3223 110),Z4143⟩,⟨Z796,(R Z2191 u171 171),Z3823,Z796⟩,⟨(R u82 Z1108 82),Z2594,(R Z3962 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨Z287,Z1503,Z2978,(R Z4076 u96 96)⟩,⟨(R Z613 u108 108),(R Z2006 u111 111),(R u63 Z3269 63),Z4164⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,Z3906,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,Z2691,(R Z3981 u87 87),Z1189⟩⟩,⟨⟨Z382,(R u34 (R u1 Z1663 1) 34),Z3071,Z4106⟩,⟨Z653,Z2047,Z3488,Z653⟩,⟨(R Z966 u87 87),(R u110 (R (R Z2376 u102 102) u106 106) 110),(R Z3925 u96 96),(R Z966 u87 87)⟩,⟨(R Z1286 u93 93),Z2756,Z4005,(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),Z2776,Z4010⟩,⟨Z403,Z1746,(R Z3092 u188 188),Z4112⟩,⟨(R u110 Z715 110),Z2064,Z3498,(R u110 Z715 110)⟩,⟨(R u82 Z997 82),(R u63 Z2388 63),Z3931,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1391 91) u123 123),(R u63 Z2824 63),(R Z4029 u87 87)⟩,⟨(R u65 Z450 65),(R u100 (R u98 Z1837 98) 100),(R u63 Z3137 63),Z4130⟩,⟨Z784,(R u34 Z2131 34),Z3697,Z784⟩,⟨Z1046,Z2488,Z3950,Z1046⟩⟩,⟨⟨(R u1 Z212 1),Z1455,Z2947,(R Z4063 u93 93)⟩,⟨(R u91 Z546 91),(R (R Z1901 u97 97) u102 102),(R u63 Z3237 63),Z4153⟩,⟨Z821,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3866,Z821⟩,⟨(R u82 Z1120 82),(R (R Z2642 u119 119) u123 123),(R Z3969 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨Z314,Z1513,Z3004,Z4083⟩,⟨Z618,Z2013,(R u63 Z3274 63),Z618⟩,⟨(R u82 Z906 82),(R (R Z2299 u46 46) u173 173),Z3913,(R u82 Z906 82)⟩,⟨Z1202,(R Z2721 u181 181),(R Z3988 u96 96),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1328 82),Z2788,Z4014⟩,⟨(R u1 Z411 1),(R u100 Z1778 100),Z3112,Z4116⟩,⟨Z735,Z2088,Z3553,Z735⟩,⟨(R u82 Z1007 82),(R u63 Z2396 63),Z3936,(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),Z1411,(R (R Z2906 u119 119) u128 128),(R Z4033 u87 87)⟩,⟨Z497,Z1852,Z3149,Z4135⟩,⟨Z788,Z2174,Z3730,Z788⟩,⟨(R Z1074 u93 93),Z2525,Z3955,(R Z1074 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u157 157),(R (R Z2960 u123 123) u125 125),(R Z4068 u96 96)⟩,⟨(R u91 Z558 91),Z1958,(R u63 Z3242 63),Z4157⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2222 u111 111) u123 123),Z3896,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2652,(R Z3973 u79 79),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z320,Z1546,(R u63 Z3019 63),Z4095⟩,⟨Z622,Z2025,Z3323,Z622⟩,⟨Z917,(R u110 Z2311 110),Z3917,Z917⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z2747 u119 119) u125 125),Z3995,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1369 91),(R u63 Z2808 63),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u1 Z423 1),(R u100 Z1782 100),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4121⟩,⟨(R (R Z750 u31 31) u143 143),Z2106,Z3635,(R (R Z750 u31 31) u143 143)⟩,⟨(R u82 Z1012 82),(R u63 Z2402 63),(R Z3940 u79 79),(R u82 Z1012 82)⟩⟩,⟨⟨Z184,(R u91 Z1424 91),(R (R Z2910 u119 119) u128 128),(R Z4054 u93 93)⟩,⟨Z517,Z1874,(R (R Z3200 u46 46) u190 190),Z4139⟩,⟨Z793,Z2185,Z3810,Z793⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2551 18) 34),Z3959,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,Z2965,(R Z4073 u96 96)⟩,⟨(R Z587 u140 140),(R Z1984 u167 167),(R u63 Z3266 63),Z4161⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,(R Z3902 u93 93),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R u100 Z2681 100),(R Z3978 u79 79),Z1182⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1629 u31 31) u160 160),(R u63 Z3030 63),Z4103⟩,⟨Z632,(R u100 Z2044 100),Z3357,Z632⟩,⟨(R u91 Z951 91),(R u110 Z2359 110),Z3921,(R u91 Z951 91)⟩,⟨(R Z1259 u27 27),(R (R Z2752 u119 119) u125 125),Z3999,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u95 (R u91 Z1378 91) 95),(R u63 Z2817 63),(R Z4024 u87 87)⟩,⟨(R u65 Z443 65),Z1792,(R u63 Z3127 63),Z4125⟩,⟨Z780,(R (R Z2115 u97 97) u106 106),Z3651,Z780⟩,⟨Z1032,(R (R Z2459 u46 46) u176 176),(R Z3945 u93 93),Z1032⟩⟩,⟨⟨(R u1 Z205 1),Z1436,(R Z2934 u185 185),(R Z4059 u93 93)⟩,⟨(R Z533 u27 27),Z1893,(R (R Z3225 u125 125) u128 128),Z4145⟩,⟨Z797,(R Z2193 u171 171),Z3848,Z797⟩,⟨(R u82 Z1109 82),Z2614,(R (R Z3963 u79 79) u87 87),(R u82 Z1109 82)⟩⟩,⟨⟨Z300,Z1504,Z2989,(R Z4077 u96 96)⟩,⟨(R Z614 u108 108),(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63),Z4165⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2247 u36 36),Z3907,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u100 Z2692 100),(R Z3982 u87 87),Z1190⟩⟩,⟨⟨Z384,(R u34 (R u1 Z1666 1) 34),Z3074,Z4108⟩,⟨(R (R Z667 u79 79) u93 93),(R u100 Z2054 100),Z3489,(R (R Z667 u79 79) u93 93)⟩,⟨Z970,(R u110 (R (R Z2377 u102 102) u106 106) 110),Z3926,Z970⟩,⟨Z1288,Z2757,Z4006,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
