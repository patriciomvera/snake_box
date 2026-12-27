import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2576201 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12885426211) (lf 90119) (lf 90119)) (lf 1384611) (lf 1026937276964864194) (lf 134156727894226)) (node (node (lf 792713258540826760) (lf 15369453626) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992653) (lf 102158438020455122562727954) (lf 3449251)) (node (node (lf 84628054252200188107210772) (lf 15369715802) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852171315) (lf 136903762043081) (lf 3473751)) (node (lf 17044242358287) (lf 3959840795) (lf 1892455) (lf 10939990040))) (node (node (node (lf 110512261243017) (lf 16107044899) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 7047028745) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 96768768655502) (lf 5973385299) (lf 3440927)) (node (node (lf 7969822190145161560200) (lf 15705350250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3539303)) (node (lf 35736342749213) (lf 68723839311925) (lf 108807456308923179341512744) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 11342766217) (lf 1053962173398212802) (lf 1024115)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524493969) (lf 48934106587159) (lf 3506479)) (node (node (lf 120409073885339) (lf 15704490090) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 123709890977949) (lf 3375481)) (node (lf 53330676293649) (lf 1581121) (lf 130307900137643) (lf 15369207836))) (node (node (node (lf 113811198828687) (lf 12214640694) (lf 113811198828687) (lf 113811198828687)) (lf 837765199746654370) (lf 13893189830) (lf 68727329235005)) (node (node (lf 87421443301523) (lf 15369617486) (lf 87421443301523) (lf 87421443301523)) (lf 102816619602099) (lf 66526426882133) (lf 3178821)) (node (lf 121506572230797) (lf 136902151184567) (lf 15101272225) (lf 105562780467216)) (node (lf 123708011454621) (lf 680003) (lf 7584161841) (lf 117658348077086)))) (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 127007486189767) (lf 133605831098546)) (node (node (lf 1204243) (lf 133053390143546) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 133605361361107) (lf 3383707)) (node (node (lf 101715094462601) (lf 133055537627226) (lf 101715094462601) (lf 101715094462601)) (lf 4094074901) (lf 123709622395033) (lf 3375457)) (node (lf 1288046537603203086) (lf 103916399583387) (lf 1612345298024710182) (lf 105563317338136))) (node (node (node (lf 1812062219) (lf 16644333688) (lf 1812062219) (lf 1812062219)) (lf 819750800968704162) (lf 15638143177) (lf 1693419988130267224)) (node (node (lf 14161207443) (lf 12885917760) (lf 14161207443) (lf 14161207443)) (lf 62125695688749) (lf 5973385237) (lf 3178789)) (node (node (lf 32437673631771) (lf 16242221170) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501730326) (lf 120410617757850) (lf 3342697)) (node (lf 53328528793625) (lf 106115557187765) (lf 132506789404873) (lf 10940022812))) (node (node (node (lf 43432789811215) (lf 131953073193006) (lf 43432789811215) (lf 43432789811215)) (lf 15637815465) (lf 893005) (lf 942187)) (node (node (lf 30238247673875) (lf 16107044931) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849681) (lf 1540278906820018198) (lf 3359031)) (node (node (lf 120409073868947) (lf 136355683172466) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 123709890863261) (lf 3539321)) (node (lf 123705863954589) (lf 1441187618644951072) (lf 129758144315562) (lf 133051376877596))) (node (node (node (lf 113261375897743) (lf 131953610063926) (lf 113261375897743) (lf 113261375897743)) (lf 3288703019) (lf 6510207053) (lf 1974497)) (node (node (lf 118208171548823) (lf 133054732320846) (lf 118208171548823) (lf 118208171548823)) (lf 133603213615283) (lf 66526426882121) (lf 3244363)) (node (lf 121508719763613) (lf 106115288703129) (lf 133606435250403) (lf 119856431841296)) (node (lf 8265006124671490523280) (lf 1728707) (lf 16175145137) (lf 15369224222)))) (node (node (node (node (lf 1006706695) (lf 14362632278) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 1035941177416278210) (lf 68727597867061)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 1360113478899384334) (lf 120410953375891) (lf 3490073)) (node (node (lf 119307280490633) (lf 126458870415456) (lf 119307280490633) (lf 119307280490633)) (lf 12148170901) (lf 6241869907) (lf 3539297)) (node (lf 720663361889681550) (lf 103366643826842) (lf 127558852821158) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 102266258800686) (lf 5033517067) (lf 5033517067)) (lf 1384489) (lf 99740291233316286277107722) (lf 16712114409)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 16443416787) (lf 3309861)) (node (node (lf 50029859659787) (lf 128658296356966) (lf 50029859659787) (lf 50029859659787)) (lf 101717107859607) (lf 68725987057755) (lf 3441009)) (node (lf 35736342732825) (lf 103916399599773) (lf 132506789159081) (lf 105563585773596))) (node (node (node (lf 43433863536651) (lf 102266795671606) (lf 43433863536651) (lf 43433863536651)) (lf 8560118009301034123400) (lf 13758980237) (lf 876603)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 118761685926086) (lf 3522871)) (node (lf 1286173) (lf 66524816023605) (lf 995415378645057692) (lf 3383707)) (node (lf 106113677910161) (lf 12953559201) (lf 132507057873101) (lf 10940039198))) (node (node (node (lf 82208726765350394861289480) (lf 105565599039546) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3288702989) (lf 6510206993) (lf 3162371)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 133602945163411) (lf 53332287234073) (lf 3457359)) (node (lf 121508719730829) (lf 136901614182553) (lf 827491) (lf 128652524994576)) (node (lf 417827) (lf 1679555) (lf 7852679219) (lf 133051511095326)))) (node (node (node (node (lf 1122313) (lf 1876131) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 7047028807) (lf 136905641320629)) (node (node (lf 5570256915) (lf 123158187999296) (lf 5570256915) (lf 5570256915)) (lf 97318524477583) (lf 8929188018558074372242) (lf 3391773)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443187381) (lf 6107521051) (lf 3359079)) (node (lf 87421510402190) (lf 35738222026781) (lf 66528037642343) (lf 15369175064))) (node (node (node (lf 112711552966797) (lf 113261375242286) (lf 112711552966797) (lf 112711552966797)) (lf 7046832169) (lf 129207314800843) (lf 136905641107641)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 14564368533) (lf 3244331)) (node (node (lf 102815008792731) (lf 15436054630) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 68725987057741) (lf 3178869)) (node (lf 53330676293661) (lf 864795044787683484) (lf 9150666052578913616040) (lf 117658213859356))) (node (node (node (lf 43433863667727) (lf 113261912113206) (lf 43433863667727) (lf 43433863667727)) (lf 102816082665643) (lf 1062970472097464460) (lf 8389566525)) (node (node (lf 30238650327047) (lf 117661569302606) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 118761685827734) (lf 3473729)) (node (lf 86322065875085) (lf 101717107974297) (lf 1585320401323098144) (lf 10939924496)) (node (lf 106113677893785) (lf 869298094524989600) (lf 1080994218402152620) (lf 105563719991326))) (node (node (node (lf 97316511015049) (lf 117660227125306) (lf 97316511015049) (lf 97316511015049)) (lf 15906218155) (lf 7584096273) (lf 3285391)) (node (node (lf 963870386017198226) (lf 133055269191766) (lf 963870386017198226) (lf 963870386017198226)) (lf 8929061900174174208146) (lf 119311441764505) (lf 3293523)) (node (lf 8117414157133615939724) (lf 4094124083) (lf 1876195) (lf 9664692240)) (node (lf 1466531) (lf 1876169) (lf 134706483716307) (lf 12214255651))))) (node (node (node (node (node (lf 155659) (lf 12886237248) (lf 155659) (lf 155659)) (lf 1417379) (lf 1630279) (lf 134156727894194)) (node (node (lf 792721505079378060) (lf 126456320278586) (lf 792721505079378060) (lf 792721505079378060)) (lf 15906349229) (lf 120410953392339) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094107701) (lf 119311441666201) (lf 3490135)) (node (lf 1288047087694594070) (lf 3959775259) (lf 1612345848116297798) (lf 95667712540696))) (node (node (node (lf 109961364504713) (lf 16107462768) (lf 109961364504713) (lf 109961364504713)) (lf 127005338443943) (lf 14564270279) (lf 1117027413064843444)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 96218677297294) (lf 6241820755) (lf 3473695)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 120960977617098) (lf 3178857)) (node (lf 53328528793629) (lf 35738221912093) (lf 108807751456828358694338600) (lf 136349643374616))) (node (node (node (lf 17043571204107) (lf 15369355310) (lf 17043571204107) (lf 17043571204107)) (lf 15637749927) (lf 1679437) (lf 1024107)) (node (node (lf 954862087519273109) (lf 15436636262) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849705) (lf 1540279456911474758) (lf 3522863)) (node (node (lf 102815008776339) (lf 133057014022256) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 121510733455517) (lf 3424633)) (node (lf 88521357631641) (lf 1441187618913452080) (lf 129207851638955) (lf 126454307012636))) (node (node (node (lf 95668115996815) (lf 15369420854) (lf 95668115996815) (lf 95668115996815)) (lf 1053937981860438178) (lf 13893189774) (lf 2040049)) (node (node (lf 100615582834835) (lf 126457662455886) (lf 100615582834835) (lf 100615582834835)) (lf 100617462112403) (lf 53332287348809) (lf 3260741)) (node (lf 121508719730843) (lf 101717107875993) (lf 123709823844512) (lf 9664225296)) (node (lf 106113677861009) (lf 811075) (lf 1657386792527921200) (lf 119857371365406)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 127008023060679) (lf 2007157)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 26941189316623) (lf 120410819158163) (lf 3211529)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (lf 7852236853) (lf 9150593986187843240136) (lf 3440993)) (node (lf 88521357615255) (lf 102816351084699) (lf 128108608643239) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 1015843) (lf 2885804043) (lf 2885804043)) (lf 1035923583082487970) (lf 14564270217) (lf 1693419988130267192)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 7852499029) (lf 3195173)) (node (node (lf 50029859676187) (lf 16644874360) (lf 50029859676187) (lf 50029859676187)) (lf 1396146124410372118) (lf 1810525) (lf 3244397)) (node (lf 35736342749201) (lf 106115557187757) (lf 132506789404841) (lf 95667980976156))) (node (node (node (lf 43433863553039) (lf 133052584837166) (lf 43433863553039) (lf 43433863553039)) (lf 12416524425) (lf 630797) (lf 942171)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 119311441748167) (lf 3424567)) (node (node (lf 837756402579759250) (lf 16241361010) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 1008927827197329612) (lf 3187075)) (node (lf 88521357598865) (lf 11806208974138999439392) (lf 129207784521898) (lf 136349911810076))) (node (node (node (lf 1187857) (lf 133053121708086) (lf 1187857) (lf 1187857)) (lf 4094009387) (lf 7583948877) (lf 1974465)) (node (node (lf 118209782161559) (lf 136353267253326) (lf 118209782161559) (lf 118209782161559)) (lf 133602810945683) (lf 66526426882073) (lf 3342667)) (node (lf 103914386137229) (lf 136901614280857) (lf 8634112179769926238370) (lf 123154966773776)) (node (lf 1335331) (lf 1859779) (lf 132506990739632) (lf 126454441230366)))) (node (node (node (node (lf 1543626759) (lf 14631067738) (lf 1543626759) (lf 1543626759)) (lf 1026919682631073954) (lf 1035945575462789314) (lf 66528305913909)) (node (node (lf 3422740499) (lf 113262583201856) (lf 3422740499) (lf 3422740499)) (lf 1360112928808026126) (lf 133605092909203) (lf 3522841)) (node (node (lf 119309428007061) (lf 128657893703776) (lf 119309428007061) (lf 119309428007061)) (lf 16443154611) (lf 6241869851) (lf 3162467)) (node (lf 87971601793174) (lf 103366643761306) (lf 127558852591782) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 105564793733166) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 120410416455883) (lf 16712114393)) (node (node (lf 1220629) (lf 14630469699) (lf 1220629) (lf 1220629)) (lf 62125695688721) (lf 14295916693) (lf 3326245)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 53332555816989) (lf 3457393)) (node (lf 53328528777241) (lf 106115557138589) (lf 9150666052579048063176) (lf 10469531676))) (node (node (node (lf 25840603750407) (lf 105565330604086) (lf 25840603750407) (lf 25840603750407)) (lf 1400875) (lf 15906611405) (lf 745531)) (node (node (lf 30238650327059) (lf 16644595832) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607889) (lf 972895731106496662) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 66524816023593) (lf 1008927826794610844) (lf 83572547584016)) (node (lf 123705863954577) (lf 12953526449) (lf 132507057873069) (lf 95668115193886))) (node (node (node (lf 79724190736521) (lf 12482797626) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 7583948817) (lf 3187075)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 133603213598867) (lf 66526963769369) (lf 3490127)) (node (lf 6936696433977169445004) (lf 9150449853405433594024) (lf 860261) (lf 131951059927056)) (node (lf 811043) (lf 1745091) (lf 64329148424243) (lf 136350046027806)))) (node (node (node (node (lf 9740205152083657170950) (lf 15436374118) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540203047) (lf 729161) (lf 134706483601589)) (node (node (lf 5570453523) (lf 12885729344) (lf 5570453523) (lf 5570453523)) (lf 96218744414351) (lf 8929206032956583854226) (lf 3522845)) (node (node (lf 7969822190145161576596) (lf 15033401440) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058197) (lf 121510733439179) (lf 3424615)) (node (lf 1318945) (lf 68723839311931) (lf 66527500755017) (lf 126454038577176))) (node (node (node (lf 94568470151309) (lf 117659421818926) (lf 94568470151309) (lf 94568470151309)) (lf 7046897705) (lf 981897982156300482) (lf 16712016089)) (node (node (lf 99516071190675) (lf 827459) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526737) (lf 16443482325) (lf 3359023)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 68725987057693) (lf 3277173)) (node (lf 35736342700049) (lf 864795044787617948) (lf 1925227) (lf 119857237147676))) (node (node (node (lf 96217938927759) (lf 117659958689846) (lf 96217938927759) (lf 96217938927759)) (lf 129204361732267) (lf 1695823) (lf 8389500989)) (node (node (lf 47830836371463) (lf 119860592590926) (lf 47830836371463) (lf 47830836371463)) (lf 63225610018867) (lf 118211594469526) (lf 3506497)) (node (lf 103914386186389) (lf 136901614297269) (lf 15101305049) (lf 95667175669776)) (node (lf 123705863938201) (lf 1597507) (lf 1067481769849749676) (lf 10603749406))) (node (node (node (lf 97316510998665) (lf 119859250413626) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 1728595) (lf 3293443)) (node (node (lf 963870386419851410) (lf 136353804124246) (lf 963870386419851410) (lf 963870386419851410)) (lf 1482805) (lf 123709622509769) (lf 3342675)) (node (lf 8117414157133615890572) (lf 4094124075) (lf 1908965) (lf 85772107743256)) (node (lf 1859747) (lf 1745101) (lf 134706483716275) (lf 12215148598))))) (node (node (node (node (node (lf 548875) (lf 548899) (lf 548875) (lf 548875)) (lf 1482915) (lf 56630687948871) (lf 134156727763122)) (node (node (lf 792721505079378056) (lf 128655343566906) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218125) (lf 133605092925651) (lf 3514795)) (node (node (lf 84122774184073) (lf 128657491050586) (lf 84122774184073) (lf 84122774184073)) (lf 3825639445) (lf 136903762043033) (lf 3539287)) (node (lf 1288047087694594062) (lf 103916399648939) (lf 1612345848116297766) (lf 100065759117336))) (node (node (node (lf 109962438246537) (lf 16241279011) (lf 109962438246537) (lf 109962438246537)) (lf 127005875314855) (lf 15638012103) (lf 2039929)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 7852433491) (lf 3490079)) (node (node (lf 17044376608787) (lf 16108003440) (lf 17044376608787) (lf 17044376608787)) (lf 1396146674501828646) (lf 120960977617050) (lf 3211625)) (node (lf 18144022437905) (lf 68723839311917) (lf 108807751488355205353373736) (lf 10201563160))) (node (node (node (lf 17043571204103) (lf 126455514972206) (lf 17043571204103) (lf 17043571204103)) (lf 12416589993) (lf 630859) (lf 1024091)) (node (node (lf 1237015) (lf 15704342595) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 1540279456911474710) (lf 3277107)) (node (node (lf 120407194820755) (lf 136355548954736) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 121510733389981) (lf 3449251)) (node (lf 88521357631633) (lf 1441187618913452064) (lf 129758144512202) (lf 128653330300956))) (node (node (node (lf 113260302041231) (lf 126456051843126) (lf 113260302041231) (lf 113260302041231)) (lf 1053944578930204834) (lf 13893157006) (lf 2040033)) (node (node (lf 118207768879251) (lf 128656685744206) (lf 118207768879251) (lf 118207768879251)) (lf 133602945179827) (lf 66526963769431) (lf 3293509)) (node (lf 103914654638229) (lf 136901614297257) (lf 1859683) (lf 13087408144)) (node (lf 123705863905425) (lf 1630403) (lf 16175177961) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 127008023109831) (lf 68727597867123)) (node (node (lf 1812111379) (lf 12483264570) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417126) (lf 133604958691475) (lf 3457297)) (node (node (lf 119307817394325) (lf 14630748250) (lf 119307817394325) (lf 119307817394325)) (lf 12416622771) (lf 9150593986187708924056) (lf 3490145)) (node (lf 88521357615247) (lf 846779546229620890) (lf 127008828350631) (lf 13087473688))) (node (node (node (lf 2885902347) (lf 1335420) (lf 2885902347) (lf 2885902347)) (lf 1035927981128999074) (lf 15638012041) (lf 1693419988130136120)) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 14564368595) (lf 3227941)) (node (node (lf 32437673615379) (lf 1015909) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 53332555817045) (lf 3285391)) (node (lf 53328528793617) (lf 106115557187741) (lf 136904835915977) (lf 100066027552796))) (node (node (node (lf 25840603750411) (lf 136351119769646) (lf 25840603750411) (lf 25840603750411)) (lf 15637881001) (lf 14832738507) (lf 942139)) (node (node (lf 47830836387863) (lf 16241279043) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 119311441748119) (lf 3473719)) (node (node (lf 981871590655615122) (lf 16644014200) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 1008927827197329564) (lf 3219847)) (node (lf 106113677910169) (lf 12953559225) (lf 1941613) (lf 10469998620))) (node (node (node (lf 2214731791) (lf 136351656640566) (lf 2214731791) (lf 2214731791)) (lf 3020251149) (lf 6510207049) (lf 1843393)) (node (node (lf 100615985488019) (lf 13825441870) (lf 100615985488019) (lf 100615985488019)) (lf 102816619585683) (lf 66526963769429) (lf 3359055)) (node (lf 121506572181645) (lf 106115288604825) (lf 8929260084949279064226) (lf 15369109520)) (node (lf 319523) (lf 11953940565911115726914) (lf 1990771) (lf 128653464518686)))) (node (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 1646665) (lf 112434676543674628493180980)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 97318524510375) (lf 133605361344659) (lf 3244315)) (node (node (lf 119309428007049) (lf 131956428636256) (lf 119309428007049) (lf 119309428007049)) (lf 12685090997) (lf 6107586635) (lf 3309923)) (node (lf 87971601793166) (lf 102816283967642) (lf 127008761233574) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 11677491246) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 129206509478091) (lf 16712114361)) (node (node (lf 29139004497941) (lf 14631329882) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 14832836821) (lf 3162407)) (node (node (lf 85232590957988797898440714) (lf 133056342933606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101167352135846) (lf 68725718605853) (lf 3482023)) (node (lf 35736342732817) (lf 106115557073053) (lf 8855486620552901755048) (lf 13087506460))) (node (node (node (lf 43432789794823) (lf 12214362166) (lf 43432789794823) (lf 43432789794823)) (lf 25841543503883) (lf 14832738445) (lf 8389566573)) (node (node (lf 47830836371475) (lf 1015875) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320616) (lf 118761685926038) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 66524816023577) (lf 1843297) (lf 85771570872336)) (node (lf 123708011454623) (lf 12953526433) (lf 130307900154029) (lf 100066161770526))) (node (node (node (lf 97316511015053) (lf 13087752250) (lf 97316511015053) (lf 97316511015053)) (lf 12684992683) (lf 7584096333) (lf 3195139)) (node (node (lf 819742003801809042) (lf 128657222615126) (lf 819742003801809042) (lf 819742003801809042)) (lf 6863008549520194945170) (lf 123709622509781) (lf 3539279)) (node (lf 8117288054694580748428) (lf 9150449853405299277976) (lf 893029) (lf 133050571571216)) (node (lf 1368227) (lf 1679561) (lf 7718199347) (lf 10604216350)))) (node (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137479) (lf 860233) (lf 1117027414004498644)) (node (node (lf 10134659219) (lf 15369502784) (lf 10134659219) (lf 10134659219)) (lf 96768768688294) (lf 8929206034056095482002) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 15435874405) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443220149) (lf 121510733439131) (lf 3457383)) (node (lf 18144022470681) (lf 68723570860061) (lf 66527500754985) (lf 128653061865496))) (node (node (node (lf 112161729937549) (lf 119858445107246) (lf 112161729937549) (lf 112161729937549)) (lf 11879653543) (lf 1053955576194228418) (lf 16712016057)) (node (node (lf 99516339658901) (lf 1597541) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 14832803989) (lf 3440943)) (node (node (lf 102814874558611) (lf 133056611369066) (lf 102814874558611) (lf 102814874558611)) (lf 100617260679318) (lf 123709890978005) (lf 3309941)) (node (lf 53328528744465) (lf 851282596235411612) (lf 130307900334283) (lf 123155772080156))) (node (node (node (lf 113810124972175) (lf 119858981978166) (lf 113810124972175) (lf 113810124972175)) (lf 129205167038635) (lf 1504245711217672206) (lf 8389369917)) (node (node (lf 47832447049751) (lf 123159127523406) (lf 47832447049751) (lf 47832447049751)) (lf 63225878470707) (lf 1777753) (lf 3522881)) (node (lf 121506572230805) (lf 106115288719529) (lf 123709890961569) (lf 100065222246416)) (node (lf 106113677893777) (lf 581699) (lf 1080994217999302828) (lf 13087522846))) (node (node (node (lf 6493974569610265067656) (lf 123157785346106) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 63228026216531) (lf 3326211)) (node (node (lf 1253401) (lf 14362312790) (lf 1253401) (lf 1253401)) (lf 3825639475) (lf 136904298930391) (lf 3359063)) (node (lf 1302559) (lf 4094124059) (lf 1941733) (lf 86871619387416)) (node (lf 368681) (lf 1876173) (lf 134706483585203) (lf 12482723875))))) (node (node (node (node (node (lf 548883) (lf 1597475) (lf 548883) (lf 548883)) (lf 1417385) (lf 118211393167559) (lf 1099011914909499570)) (node (node (lf 792721505079361672) (lf 131953878499386) (lf 792721505079361672) (lf 792721505079361672)) (lf 8707709976289488486540) (lf 118211795902611) (lf 3547567)) (node (node (lf 101715094462613) (lf 131956025983066) (lf 101715094462613) (lf 101715094462613)) (lf 7852204085) (lf 123709622493337) (lf 3318163)) (node (lf 1288047087694561294) (lf 103916399648923) (lf 1612345848116068390) (lf 102264782405656))) (node (node (node (lf 109962438312073) (lf 16241680498) (lf 109962438312073) (lf 109962438312073)) (lf 127005875364007) (lf 13490512009) (lf 66527500640313)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 35737416622125) (lf 5704933397) (lf 3522847)) (node (node (lf 17044376608779) (lf 16241279077) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828630) (lf 120960977551514) (lf 3309929)) (node (lf 35736342749209) (lf 68723839311901) (lf 136905372803303) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 128654538260526) (lf 25840603766799) (lf 25840603766799)) (lf 11879653513) (lf 761933) (lf 1024059)) (node (node (lf 17044108140563) (lf 15705071722) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 1540279456911376406) (lf 3309875)) (node (node (lf 120409073901723) (lf 16107143280) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 123709890928797) (lf 3506553)) (node (lf 106113677910173) (lf 1441187618913386528) (lf 129758144512170) (lf 131951865233436))) (node (node (node (lf 113261375783055) (lf 128655075131446) (lf 113261375783055) (lf 113261375783055)) (lf 1053944579064422562) (lf 113813011087502) (lf 2040001)) (node (node (lf 100615985504407) (lf 131955220676686) (lf 100615985504407) (lf 100615985504407)) (lf 102816485367955) (lf 53332287348761) (lf 3342661)) (node (lf 121506840682645) (lf 136901614297241) (lf 106994141370980030466244642) (lf 113259361976336)) (node (lf 123708011454609) (lf 1663171) (lf 16175177905) (lf 10604027934)))) (node (node (node (node (lf 13020446866) (lf 13825761358) (lf 13020446866) (lf 13020446866)) (lf 1876141) (lf 963883583378350274) (lf 66528306159669)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 1360113478899417102) (lf 133605361377491) (lf 3424537)) (node (node (lf 101715094446217) (lf 15369764960) (lf 101715094446217) (lf 101715094446217)) (lf 12685058227) (lf 1794139) (lf 3514795)) (node (lf 87421577519247) (lf 103366643826858) (lf 127558852821190) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 100067235512366) (lf 5033385995) (lf 5033385995)) (lf 1035927981531652258) (lf 1663051) (lf 1693419987324829752)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 35737416622097) (lf 14832804051) (lf 3260709)) (node (node (lf 32437673615371) (lf 1876092) (lf 32437673615371) (lf 32437673615371)) (lf 101717107957911) (lf 53332555817037) (lf 3375473)) (node (lf 53330676293663) (lf 103916399665309) (lf 136904835915945) (lf 102265050841116))) (node (node (node (lf 43432789794827) (lf 11677958190) (lf 43432789794827) (lf 43432789794827)) (lf 15637749897) (lf 15906480331) (lf 876635)) (node (node (lf 30238247673863) (lf 16241942642) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 118211661586583) (lf 3506487)) (node (lf 981886983952629915) (lf 35737953542169) (lf 1008927827197264028) (lf 3416479)) (node (lf 123705863954585) (lf 12953559217) (lf 110016824868412175078228012) (lf 10603487262))) (node (node (node (lf 3288604689) (lf 12214829110) (lf 3288604689) (lf 3288604689)) (lf 4094042157) (lf 7584096335) (lf 136355549806784)) (node (node (lf 118208171532435) (lf 119861129461846) (lf 118208171532435) (lf 118208171532435)) (lf 133603213631667) (lf 53332287332377) (lf 3440975)) (node (lf 121508719730837) (lf 136902151184537) (lf 8929278099347788546210) (lf 126453501706256)) (node (lf 352291) (lf 1646787) (lf 7852679251) (lf 131951999451166)))) (node (node (node (node (lf 2617434119) (lf 1335397) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 598087) (lf 136905641320661)) (node (node (lf 3422773267) (lf 119859653066816) (lf 3422773267) (lf 3422773267)) (lf 97318524510351) (lf 8043744303020015894674) (lf 3326235)) (node (node (lf 6789122479188201341064) (lf 133055940280416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622741) (lf 6107586587) (lf 3342691)) (node (lf 87971601760398) (lf 1548349) (lf 1908841) (lf 10201374744))) (node (node (node (lf 112711552868493) (lf 13087653934) (lf 112711552868493) (lf 112711552868493)) (lf 3288670217) (lf 129207314784459) (lf 136905641238713)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 16443449557) (lf 3162411)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 101167352135830) (lf 68725987057749) (lf 3539313)) (node (lf 53328528777233) (lf 864795044787683500) (lf 9150634525732254580904) (lf 113260167282716))) (node (node (node (lf 43433863536647) (lf 13087719478) (lf 43433863536647) (lf 43433863536647)) (lf 90068884532266470469812234) (lf 15906480269) (lf 8389566557)) (node (node (lf 47832446984211) (lf 1597564) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3440961)) (node (lf 121506840682651) (lf 106115288719541) (lf 6510288929) (lf 86871082516496)) (node (lf 88521223381137) (lf 12953460897) (lf 132507057627309) (lf 102265185058846))) (node (node (node (lf 88520417992841) (lf 113262180548666) (lf 88520417992841) (lf 88520417992841)) (lf 11611234445) (lf 7584096329) (lf 3227907)) (node (node (lf 963857191877664914) (lf 131955757547606) (lf 963857191877664914) (lf 963857191877664914)) (lf 8929043885775664726162) (lf 136903762043093) (lf 3162451)) (node (lf 8117414157133615939732) (lf 1531963) (lf 958565) (lf 136349106503696)) (node (lf 1400995) (lf 1745097) (lf 63228563054643) (lf 11678277678)))) (node (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120682653817520134) (lf 7047159881) (lf 1117027414004498612)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 96768768688270) (lf 1744981) (lf 3408159)) (node (node (lf 7969822190145161576584) (lf 15436914790) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443154581) (lf 121510733373595) (lf 3506535)) (node (lf 18144022470673) (lf 35738221977629) (lf 66528037642281) (lf 131951596797976))) (node (node (node (lf 112161730035853) (lf 123156980039726) (lf 112161730035853) (lf 112161730035853)) (lf 12416524455) (lf 1053962173263995074) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 1876163) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 1761367) (lf 3457327)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 123709890977997) (lf 3252619)) (node (lf 53330676293657) (lf 864795044384964764) (lf 130307900334251) (lf 10469810204))) (node (node (node (lf 113811198713999) (lf 123157516910646) (lf 113811198713999) (lf 113811198713999)) (lf 129205167055019) (lf 113813078204559) (lf 68727329366077)) (node (node (lf 47832446984199) (lf 13825253454) (lf 47832446984199) (lf 47832446984199)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3547567)) (node (lf 103914386186381) (lf 106115288719513) (lf 15101304993) (lf 102264245534736)) (node (lf 123705863938193) (lf 614467) (lf 1974385) (lf 113260301500446))) (node (node (node (lf 720655664502898824) (lf 12483076154) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906250925) (lf 50033618214931) (lf 3350935)) (node (node (lf 48930482233367) (lf 123159932829786) (lf 48930482233367) (lf 48930482233367)) (lf 4094074931) (lf 123709622509721) (lf 3424599)) (node (lf 18144022454287) (lf 3959840811) (lf 2007269) (lf 10200834072)) (node (lf 10773348927599370633250) (lf 1876181) (lf 133605898215603) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x173a4a7c48f09a1 0x20ca224c4490aea 0x1d822e7c2b3056e 0x173e2e7875b0562) (w 0x24644a8c46f11d5 0x11c1474953928a 0x255e3a8871892ab 0x1b5434ec7510d39)) (q (w 0x1af24adc18312b3 0x257e38d895d8e8a 0x258648885991231 0x1b524b1c4f30f35) (w 0x13cc3cf49658ea2 0x60a4b3c945122a 0x2941c849698266 0x25b602f846292d7))) (q (q (w 0x1a8236ec6870db9 0x24424b7c71b0e8a 0x1b6a4b1c93712c6 0x25c635283c90d0a) (w 0x1d0a4b9c1230721 0x25de36b89758e8a 0x1d1439849798c56 0x15a42c7497b8e86)) (q (w 0x25fe281840092fb 0x1d024c0c7510d75 0x1d1438549838d3a 0x18a23a1c743130b) (w 0x1a7438449878b32 0x222a4c5c1871313 0x1f5a4c6c90b0ca6 0x1d024c7c7e30ca6)))) (q (q (q (w 0x1d4438449918ea2 0x26564ab87409327 0x265e2cc89870b06 0x7fc37287070d61) (w 0x221a4cdc3ed1333 0x1b5a4cec9070ca6 0x1a0c38e499f8e8a 0x25964b286ba9343)) (q (w 0x148a4c8c9910d91 0x100c23049a38872 0x269e2068460934b 0x148a4d4c2430b71) (w 0xbc419b49ab891e 0x163419e49ad81c6 0x118a4d7c2f10c12 0x1a1c35349b1886a))) (q (q (w 0x26d612f82a29367 0x1dda4dbc21b0519 0xbbc19b49b988f2 0x26f6177838e9377) (w 0x1a8a4dfc2b10791 0x25a24e0c6bf0e6a 0x100c232496981ba 0xbcc0a183909387)) (q (w 0x1f4c12f87d6938b 0x272602e8464938f 0x23fa4e5c0411385 0x31419b49cd8ca6) (w 0x162410a833c939f 0x193c328887a93a3 0x27560a2852493a7 0x8942c9824d0669))))) (q (q (q (q (w 0x6bc0d5876a93af 0x7e4179800e93b3 0x27760e9819693b7 0x18024efc3490649) (w 0x278624284d5096e 0x188a4f1c39b0785 0x167c2f149e58632 0x25ec2f142ad855a)) (q (w 0x6124bdc62f0b3f 0xe5c4b949e79382 0x1b5435183c5030a 0x1aec35f86890d06) (w 0x6a406581868d13 0x25ce18682f48d77 0x1eec3db84390f89 0x27ae113859093d3))) (q (q (w 0x27b61e38959030d 0x3a4f7c0e9032d 0x2162408c8b11022 0x1c324f8c82f00c2) (w 0x27d636d89f38e1e 0x1bca378c7350de1 0x1a0436546f38e1e 0x27de09f800e8d03)) (q (w 0x27e643d86451119 0x21d43ff89f710f5 0x22d4409800e93ef 0x27dc0a0813d1027) (w 0x20b446b800e93ef 0x2244401800e93f7 0x205445c800e9007 0x21d43ff800e902b)))) (q (q (q (w 0x25fe27c897e8fff 0xa4435fc6830d7d 0x340a549fd8db2 0x206640c800e93ff) (w 0x5140074a018802 0xf9c1f485229407 0x281e3a886c8940b 0x1b52504c9770c59)) (q (w 0x28361948a0b940e 0xca4507c6850d9d 0x1d1437f4a118d4a 0x131c50ac6a11427) (w 0x28663a886fc942f 0x1a043504a1b8e82 0x1a94507832a943b 0x288605280fa943f))) (q (q (w 0x3a511c6bd0521 0x1b0a3fdc8570ff6 0x284c37746878d0e 0x2896113833c8d87) (w 0x217c42d84e510d9 0x28a650c8708944f 0x2462342c6850d49 0x1a9642f88990692)) (q (w 0x20b442782b90425 0x19e43624a2b925e 0x213a33cc6af05be 0xfb2357ca2b057e) (w 0x20b410946c58dc2 0x19fc359482d925e 0xc144cc467f83fe 0x3840c9430587da)))))) (q (q (q (q (q (w 0x180a4ccc1430d67 0x28b62bc8a2b8afe 0x1352517c9f5078d 0x7e419e4a318922) (w 0x50c4094a3383ea 0x97c14e4a35828e 0xf941f484da946f 0x28ee12f85c89473)) (q (w 0x3a51ec0610331 0x15a42e34a3f8156 0x290e4fe83c69483 0x1bb2522c1450325) (w 0x15a430446ed8ea2 0x29262068464948f 0x164a525c6f10d45 0x1c02526c2230b56))) (q (q (w 0x25743654a4f9342 0x29461f2841292bb 0x2412529ca17030d 0x274e4e988850ca6) (w 0xa8a52ac7450ddd 0xe643e64a57844e 0xe9c4274a598736 0xe9c4a04a5b8f56)) (q (w 0xfac2ca4a5d8f8a 0x16642c34a5f87ca 0x298e4b8818694c3 0x29963fb8837001d) (w 0x28ce51c8a33001d 0x27c25e815d0181 0x22b4407800e94cf 0xc4618880c0901f)))) (q (q (q (w 0x29a62bc857f0c01 0x29ae14889c1030d 0x13522ebc5d70bd5 0x8aa536c4f9090e) (w 0xb841c7422b83ea 0xbb419b4a6f8752 0x1a0c3994a7181c6 0x20ec272884c94e7)) (q (w 0x246c29a88fe94eb 0xa0c2e445358f7a 0xabc1e44a7784ea 0x29ee23d852894f3) (w 0x3a453ec1c30325 0x81c106837294ff 0xf941f384609503 0x217410d89029507))) (q (q (w 0x2a1e4bf84d2950b 0x94c544c2d9071d 0x2a3609b81929517 0x176a547c7410c5d) (w 0xc541c845db8afa 0x25741494a91861a 0x1aa43a586709527 0x18b254ac1ff0012)) (q (w 0x26443164a9789e6 0x2a6e21580249533 0x2a7649f83491141 0x2a7e1478965078d) (w 0x19c633986710011 0x18ba339c1451029 0x9924c8c3291322 0x12bc2a9426584e6))))) (q (q (q (q (w 0xd1c1a487a29543 0x20bc1a488329547 0x2a9e0a38524954b 0x18b2554c0a5001d) (w 0xd3454b4aab869a 0x2ab60628198952f 0x15b2557c21b0b11 0x1b322b6c1fb0af2)) (q (w 0x10e42314ab18d06 0x2ad61a483c89567 0x18ba55bc47911cd 0x1a0c36c4ab98b32) (w 0x2aee12f829e8d07 0x1a0e1e486830e65 0x14a2399c3490fb1 0x64a55ec1490922))) (q (q (w 0x101c2304abf8152 0x2b0e50583269583 0x3942694ac5878a 0x1492563c00d12fe) (w 0x9ec14f4ac98292 0x8f414f4acb84ea 0x1c76558871c959b 0x1b2e365899f0789)) (q (w 0x14a24cfc21b0649 0x1bda558c3e707d2 0x1b8637086f78e96 0x1dca567c4390a51) (w 0xac4568c849055e 0x173c5684ad38512 0x2b561a688a695a3 0x13ec56bc40709b1)))) (q (q (q (w 0x2b6e247852895b3 0x1c6a2aec55d09a9 0x15840c94add8e8a 0x8ac11f83368ac3) (w 0x2b8629f852695bf 0x148a571c53f0801 0xe743d84ae58a7e 0x2b9e25a8400873b)) (q (w 0x1d822aec55d0a49 0x108c26a4ae988e6 0x2ba657488a295d7 0x1492576c1450331) (w 0x83416b4aef814a 0x13d427d840095e3 0x2bd6257840095e7 0x18b257bc53d15c5))) (q (q (w 0xb641ca4af989d6 0x2bf62af819495f7 0x1c762c3871d0651 0x164257fc60b0c55) (w 0x1842334b018452 0x2c161f284609607 0xcf2583c23f0455 0x64c0558b0995be)) (q (w 0x1e040074b0b81da 0xc7431147818f1a 0x806100800e961b 0xcf2587c5650c05) (w 0xbbc1ca4b1185de 0x2c5610d879a9627 0x103a2b5c5790ad5 0x28bc2ac4b178846))))))) (q (q (q (q (q (q (w 0x15341fd854e9633 0x153e24784d48a9b 0x149458dc4bb0c01 0x73c4cc4b1d8912) (w 0x2c8621c8460963f 0x15a442284051072 0x15042924b238806 0x2c9e2738558964b)) (q (w 0xf22575caeb09b5 0x2cae1938b299416 0x17c433cc67903fd 0x28542624b2d8602) (w 0x12dc3114b2f8306 0x1562598c60509aa 0x2cce29581831312 0x123c56d85230246))) (q (q (w 0x14a42268524966b 0x2ce60668182966f 0x15b259dc2ef0c11 0xb8c19b4b3d8b1a) (w 0x2cfe21e852285c7 0x2d061938a1d030d 0xf125a1c3a70789 0x51c1c84a099412)) (q (w 0x2d1e2e18394968b 0x9a5a4c1470a52 0x141c2004b4b884e 0xc741c74b4d8a12) (w 0x4a40c14b4f8626 0x3342738a1696a3 0x103426d4b539672 0x2b3656682a296ab)))) (q (q (q (w 0x27225abc66d077d 0x72c0cb4b598806 0x180a5aec05d16b7 0x4e40ca4b5f85de) (w 0x6525b0c05d038a 0x11bc41f4b638276 0x283e507870296cb 0xc9a5b3c4710eb5)) (q (w 0x26142ac4b69943a 0x145c26246ff8dfe 0x1d4435386fd0306 0x1a9e38887090dbe) (w 0x26162628a15030d 0x60a5b5c46f1091 0x213a50bc0dd142e 0x16ac2c84b6d8c8a))) (q (q (w 0x8f41154b6f844a 0x1b9e37383ec96e3 0x172a5b9c647109d 0x264c3644b758aca) (w 0x6bc19385590d93 0x2dde4178833154a 0x2daa5bccb6d1079 0x199441f4b6b8cc6)) (q (w 0x1c0a5b5cb6b16f7 0x191c41847038e1e 0x1fdc41b8a3e96fb 0x14a429184bb0c0a) (w 0x29c0074b7f96f2 0x2e0e322883c9703 0x12ec5bc8a3f0a49 0x20dc3fb86010c12))))) (q (q (q (q (w 0x2d0a51fcb7f0b7a 0x20e25bfc7110dba 0x1b7c3684b8588de 0x2e1e0f285628da3) (w 0x15625b2cb651071 0x6bc5044b7f96fe 0x51c0a087d314b6 0x20cc3fb8aa505ea)) (q (w 0x2e2e5b988309713 0x11825c6c41109a1 0x8ac19a44138826 0x2e46104822a971f) (w 0x148c41e4b93866a 0x1004229844f16da 0x28fe4218837147e 0x1d6a5cac0dd0305))) (q (q (w 0x7943c14b9788e6 0x10042448b789733 0x1b94383873c9737 0x160a5cec3ed0c2a) (w 0x7943ad4b9f8b32 0x1c2c50984c49743 0x2e961ae83349747 0x3a5d3c0a9066d)) (q (w 0x1fdc5b6883d092a 0x163a51fca3f106e 0x26a42ca4ba9881e 0xc741c849a98b1e) (w 0x181431984d49757 0x21225d6c2f101e2 0x32c3c14baf970a 0x1374282882f166a)))) (q (q (q (w 0x1f4c26a8bad0346 0x1fdc5018aa9001e 0x148c2a287ab106e 0x2db441e8b37086e) (w 0x2dec42188370802 0x2aa621a84129407 0x20dc2008b85106e 0x100259ac8491086)) (q (w 0x10dc5724bad9552 0x16d25d8c83d15cb 0x280c59a4bb38486 0x3ac2864a0396f6) (w 0x188a59ac4d109b6 0x2ac1308605041a 0x20f459b800f0292 0x1fdc21a85c90c8a))) (q (q (w 0x210c41b8401147e 0x1b9637283ec96f7 0x2e125dac4370a45 0x280c424883f16f6) (w 0x182418986229407 0x19145d84b7b8c02 0x210c41b84011406 0xd540d883c49407)) (q (w 0x280e501884e9763 0x17aa5dbc1a30ab1 0x8345984bb98b6e 0x52405580a504c2) (w 0x2cdc3fb8663001e 0x10dc5018a3f0b92 0x20f442188370802 0x1b841f64b3196da)))))) (q (q (q (q (q (w 0x22c25384810dc3 0x54c26184c70b36 0x1c7c34d86fd0b06 0x1c2438786df0ea2) (w 0x1564202870d0e22 0x20ec2098a751072 0x20cc1d381b91662 0x213c33587ab107e)) (q (w 0x48c29585450a7e 0x210441a8b370a46 0x17142b284430bda 0x20f4331884d086e) (w 0x20dc2008a0316da 0x22e4228a3f1086 0x2df2221cb8109a9 0x172429484a78716))) (q (q (w 0x1a6c21c8b848d37 0x212430b8605109e 0x20f43328663107e 0x1bf60458a3f16da) (w 0x2e32386c0dd064d 0x170c209475189ea 0x2cc621d85c49407 0x2df64228b9f1091)) (q (w 0x181441b87f70885 0x18bc4bb83c48887 0x191c4ed88309703 0x18144278b85906e) (w 0x11cc5d085629777 0xd5452d8a089743 0x1e0c0cd81df09d6 0x11cc5d085630eb6)))) (q (q (q (w 0x19a433688491066 0x81c13d8bb89743 0x20c41c78141077e 0x2e1430486470b86) (w 0x213c37e8a3f1086 0x21245b6883d0cd6 0x20e45d0883f08de 0x12ec29185251346)) (q (w 0x22c5dd860b0c36 0x2db441e86fd109a 0x295438d4b859076 0x2e1425b8bba8e37) (w 0x268c5c64a558116 0x2e8627a853d170b 0x2db441e8a5516ca 0x2d9642488370116))) (q (q (w 0x2d9421c869b109d 0x18145b6883d147e 0x32c32b8b768d37 0x51c4178b890fa6) (w 0x191c41882e905de 0x25fc29287830156 0x210c5c684dd096a 0x213c16c83fb106e)) (q (w 0x268c25a844296cb 0x181434d866b16ca 0x2e8441f86fd109a 0x22c5b6883d14aa) (w 0x12ec5c24443906e 0x20f452a8443096e 0x22e045883716da 0xe42221c9930e31))))) (q (q (q (q (w 0x1bf609c869b875a 0xbc410385b91601 0x185c4ed800f04c2 0x1fdc33486090c02) (w 0x2dea38cc8371086 0x15a442187190cca 0x1c6651f808b1482 0x213c30484a71639)) (q (w 0x129e1fd88370876 0x2e0a3fbc40d09a1 0x290442784a70872 0x22c51f85690b8a) (w 0x2ebc3318b7a894f 0x20fc2538401086a 0x171441b88430e32 0x22e51f808b0ad2))) (q (q (w 0x612253c3551411 0xd1c1e447198092 0x15b61f5856c9327 0x2cf2188c0a10621) (w 0x7ec2b54a5587ca 0xbe60fc82f88ad7 0x8ba114c1f50451 0x15fc30e422f83ea)) (q (w 0x125e1f484968c3b 0x15ba310c57f0c41 0xf94207456f83f6 0xbde0fc82f6881f) (w 0x98224dc3e90935 0x7dc131426183ee 0x10ee1f3843a84c7 0x127224cc3e90931)))) (q (q (q (w 0x7d4116449d87d2 0x10461f28410845b 0xbd230fc57f0c3d 0x15fc4f242f583f2) (w 0x188e2bf862293cb 0x10fa133c1f704cd 0xf9c21e443f87ce 0x11061f38440887b)) (q (w 0x16d22d9c57b0b65 0x15ec2dc45b58af6 0x17762be85dc8b73 0x16da2ecc57d0bb1) (w 0x7e44b945b78af6 0x2b461e08ad092e7 0x2c5a132c1f704c9 0x12ec5864b0187ca))) (q (q (w 0x16862b985a0961b 0x10c230ac5770c29 0x7bc12b443187be 0x168e2b985a284af) (w 0xb7a2d2c5730b49 0xf8424042df83e2 0x87e0f6821e8903 0x29b22b3c1f30acd)) (q (w 0x15dc5964a6d81ca 0x19ee33d8008962f 0x2233ec67d0011 0x19dc00446758cea) (w 0x19de35481fe8013 0x7fa354c6ab03fd 0x1ac40ff46ab8d5a 0xfb637183ec83ff)))))))) (q (q (q (q (q (q (q (w 0x1a3a34cc74f0d31 0x1cd4346468f8e8a 0x1a4638786908d1b 0x1c4a349c6df0d25) (w 0x1d2c35a46ad8e96 0x1ad63a586b68d63 0x1aa233ac74d0ce9 0x1cfc00446a98e9a)) (q (w 0x1aae39f86aa8013 0x1be21f6c72d07d9 0x1c1c33d46b78e0e 0x1b7e38386e48cf7) (w 0x19f234bc6d30d2d 0x7d4007467d8da6 0x816102800e83eb 0x3a0fdc1fb001d))) (q (q (w 0x7dc00741eb83d6 0x7e60fc800e83ef 0x3a101c203001d 0x205c00746d39012) (w 0x1b963e8800e8dc7 0x3a37cc81b001d 0x208c0074707904e 0x1c4e3d4800e8e1f)) (q (w 0x3a396c829001d 0x1d640074735903e 0x2e0058212801f 0x159a109c80b0425) (w 0x20622b3c57107c6 0xfac2b54571917e 0x15be2bc856e8e7f 0x7ea3a2c57f1619)))) (q (q (q (w 0x201c0f541fb87d6 0x1b4e1ed86d283d7 0x84a371c8bd0dc5 0x1f743724213917e) (w 0x1be646186f88dcb 0x1c3a383c8cf0e0d 0x1ed4389470f9196 0x1cb6469872c8e27)) (q (w 0x3a39ac8c70e69 0x7c458b400f8eca 0x1d360d48b528e97 0x210c41b8b9b0115) (w 0x13a427086de8e9f 0x1ea638a85668eb3 0x158c3c181e50075 0x130c26e84eb08b2))) (q (q (w 0x20c4381814104ba 0x21345be86470e3e 0x14fc29386690cca 0x10dc2e285650b92) (w 0x20ec2e28b23109e 0x28fc5bc848f086e 0xee3a7808b08f6 0x1d3e200848d03ed)) (q (w 0x7d23e8c0af03f1 0x9841c88591015a 0x824106831d0b72 0x19943e886030c46) (w 0x20dc3a783fb0cd2 0x15a4520808b1086 0x25ca01dc03b147e 0x190c427474f865e))))) (q (q (q (q (w 0xe661cc83c4900f 0x266a404c3550791 0x2c22405c59b0b3a 0x9d413148178152) (w 0x2b440cc3950722 0x207e33d86c69037 0x208e3168a1b0989 0xec403c807108d)) (q (w 0x131c361845c8077 0x2c6a413c0c50082 0x12c43044829895e 0x292c0c248bd8c06) (w 0x10fc23048c388ba 0x36c06a867c9337 0xe9433f4b0d830e 0x173c52d83c6962f))) (q (q (w 0x2c8e07681fa9637 0x125a0f3c1e7172d 0x25dc3174b2d815e 0xb6458749778792) (w 0xbc40768336961f 0x208e0688822967b 0x17725a9c9590789 0x2db62e58b6584f2)) (q (w 0x31426c4b858b8a 0x2e5e06884c49713 0x1c9a411c34d1045 0x1c942d04b9b8dbe) (w 0x10e42934ba18d52 0x14940528a64975f 0x19044274bb989aa 0x2ef6012811c9777)))) (q (q (q (w 0x2e125dfc1cf13dd 0x48c5ca4bc18872 0x205e05788169787 0x20cc2e788090f05) (w 0x77c0cd81e103b6 0x2f1611d85a09013 0xf125e3c0e909a9 0x16a42c74bc9837e)) (q (w 0x1c525e5c5690816 0xd6419b4bcd8d6e 0x2f462b48b7a979f 0x18525e9c5690b89) (w 0xc1e314862f060e 0x130c26380950901 0x2f5624a8a64812b 0x2f163148bc50c59))) (q (q (w 0x2f5e2e884370b89 0x1ca25dcc48f1771 0x27d42ac4bd98cfe 0x22a5eec3c517b7) (w 0x2f7e4218bd107ee 0x9425ddcbbb1095 0x2f545ef4251803a 0x9e41fa85dc97bf)) (q (w 0x15a45e985cb147e 0x2f7e5ef8bba947f 0x2f862ca84250b21 0x15625efcbdf100d) (w 0xfdc3114ba39746 0x15ac2e18b4f0116 0x20dc1778b3b0c0a 0x15ac50b882e8ad7)))))) (q (q (q (q (q (w 0x51c3d587d30346 0x149429181230282 0x2f7c5c58845080a 0x15ae41d8a751776) (w 0x2e2e31189e51725 0x154c3a281410721 0xbbc1fa83f70c0a 0x191c42388310116)) (q (w 0x2e4e2aa884f0c86 0x209e0ca88270325 0x209e41381c516cd 0xe5406e82d916ed) (w 0x2dec41385c30fa6 0x504294842f0cd6 0x22c1fa83f70aa6 0x190c32388471062))) (q (q (w 0x10142aa8843109e 0x11bc4248b93105e 0x213441d88450a56 0x29d45dd8bdf0ad6) (w 0x209e18e86228ad7 0x1eac3e9853b176d 0x2eea53ac141028e 0x15ae5bc856b17aa)) (q (w 0x15a45e9844d1661 0xe4c18782f696cf 0x1c2453a4b77872a 0x3140c1884f0d3a) (w 0x1374045842309b6 0x1eac0d181231772 0x14940a387d30282 0x2dcc4188807091e)))) (q (q (q (w 0xc9a403c56b1776 0x276c1ca4a758be2 0x50456d85c31727 0xfd41fb8b7b0aa6) (w 0x213c32188470116 0x123c2aa8843106e 0x201c5b988311776 0x2c2045cb790ad6)) (q (w 0x2b424c456b8172 0x10dc57288078a4e 0x20fa41bc3fb0a7e 0x130a5b9c08b0cd2) (w 0x2bc40d4b7988f6 0x2c6e58d88329037 0x296e3d58a5b1761 0x1eac41981b51635))) (q (q (w 0x296c5cc475b8eb6 0x17723adc8330eb6 0x20243ad4b1b84ba 0x28fc28d8bd08eb7) (w 0x1b7452d48099086 0x142431787830e92 0x2f545e84a3f89ba 0x2de25ccc3f71086)) (q (w 0x5043a085251432 0x1e0c1aa8a3f0c5e 0x16642b184dd0a12 0x21345cc8845080a) (w 0xec32388311076 0x211c5b988331092 0x20f4320884b0c86 0x22c41f884f0c8a))))) (q (q (q (q (w 0x2a945388a64947f 0x2c7c5324aa5867e 0x2a945a181a10fa6 0x1eac4278a5b0f06) (w 0x17123c1c8330a82 0x146c52dc5cb1636 0x255c5be856516f6 0x211420287830daa)) (q (w 0x21344218a3f1012 0x211c322883d1076 0xfd432388310c86 0x1904425803b07ee) (w 0x2dcc045883f109e 0x2026045883f0cda 0x11ec261846b0eb1 0x15942b38b7b0e2a))) (q (q (w 0x2e64422840516fa 0x20ec41a88411086 0x191441e8643108e 0x1904425803b07ee) (w 0x1b544ab8a19109e 0x2dcc42488090eb6 0x79c426808b107e 0x20fc5b988491012)) (q (w 0x2ee45c141e78116 0x2eec01d84fb109e 0x1c56045883f03ce 0x1c8441886dd0f05) (w 0x102c2b28b7d0c8e 0x123c4a78b7b0806 0xfdc427884d1086 0x2e0c01d84fb0cd2)))) (q (q (q (w 0x20fc0f38bbb0e2a 0x20fc336884f0116 0x10f4293408b8116 0x1c56177833483cf) (w 0x47c090809d0181 0x15142a184008eb7 0x172c2298b648f07 0x8a42c848098b8a)) (q (w 0x20fe2e885c49077 0x13de28084f70801 0x2ea2420c5ad0b1d 0x10c2421c58f0846) (w 0x201c29148458dd6 0x21261cd83c4900f 0xf1a426c13f0a49 0x2ac17b4a3f8736))) (q (q (w 0x298a552c38f0726 0x2dac0454b1b8092 0x2d96176833c8117 0xe3a5b5c31d0c41) (w 0x18225b9c2ef04ba 0x32c0c14b7d892a 0x2e6606284da9707 0x18125d8c2ef0721)) (q (w 0x1f25dbc61905d2 0x2cb43014bb98066 0xbbc5c74b2d8c02 0x2f7e356867697ab) (w 0x6525f1c43508c1 0x201a5f2c05d038a 0x2f9e5e0880907f6 0x104a5f4c40d0b1d))))))) (q (q (q (q (q (q (w 0x268a5f5c4610846 0x10cc4d34bed895a 0x2fc613c826097df 0x2fce25d84b11345) (w 0x2c325cbc4e7172d 0x2f9a5fac185024e 0x1e0c2934be78872 0x2fb625a8bec97ef)) (q (w 0x269a5fcc40908c1 0x10d441f4bfb8872 0x1d0e3a18558907f 0x16762ce82190b09) (w 0x61a2f9c5f3064d 0x12342004bfd81ba 0x211e321884697ff 0x2b9a600c04108c9))) (q (q (w 0x10e44d24c03889a 0x124c07884d4934b 0x301e30b8600980b 0x5242944c09890a) (w 0x10e45328c0b892a 0x191c3228831107a 0x22c41c8bbb109e 0x1352045c84f108e)) (q (w 0xfd455448318926 0xfd41fd850a9073 0x213e18782f4908f 0x2bd2532c2f30729) (w 0x12544264aa9889a 0x136405487f6909b 0x2945aa4af5881a 0x10a44d44bbb815a)))) (q (q (q (w 0x10244204c0d8b1e 0x18bc2f083c89083 0x13122f0c9750daa 0x276c1c8447d88fa) (w 0x30460768192981f 0x15b2609c3b302e5 0x3441944c158812 0x3066203894e982f)) (q (w 0x2d0260dc40709a1 0x9242dc4c1d8196 0x114401e4c1f8852 0x30862b489a8807b) (w 0x308e311820d0bb9 0x219a612c0a903e9 0x1914321885d0872 0x30a607087fa984f))) (q (q (w 0x6bc0df87d50f0a 0x30b65a486089857 0x191c320885110d6 0x21742948b37087a) (w 0x2a4053886f0c8a 0x30be0c7805d0ff6 0x30c6428865310b9 0x21ba619c64310dd)) (q (w 0xe4c4284c358c82 0x30e623c875c986f 0x217461dc64510dd 0x30fe2378858987b) (w 0x9c422584a90609 0x5560aa8153046a 0x1f543fd8c2b1519 0x66c0dc81af0f5a))))) (q (q (q (q (w 0xc1609b87fa84e3 0x112e334847310d1 0x2172254c47110be 0x191c3228851028e) (w 0x30ae27f84d8951b 0x21ac21c84950a51 0x190c320885d10ce 0x157c55f4c418c8a)) (q (w 0x3102621c5270a52 0x1fec4378c41951a 0x30c2622c4a910b2 0x217a618c1450286) (w 0x2dfa623c86908de 0x1eb41aa8b7f8a76 0x64c0e581c50f0a 0x21bc4368271185e))) (q (q (w 0x19a4331885f144e 0x94c61b4a27897e 0x30de2378868985f 0x21643fd8c31144e) (w 0x3126622875d00ba 0x1904305860510d5 0x31363a48c4b8c5a 0x278c1478397185d)) (q (w 0x313436e86870786 0x29c3c284eb06aa 0x21b40c980e10152 0x217c33281d310de) (w 0x289c43482b11892 0x31143ae87fb1862 0x14ec58c49e38082 0x97c5324a27874e)))) (q (q (q (w 0x2a34428886710d6 0x30be32386430c82 0x16c3ae84a913e1 0x278e4f184a9905e) (w 0x217c4f8c66b186d 0x30c64f188530cda 0x30c442c805d1871 0x19b442f866b10d2)) (q (w 0x21424f1c9e310a6 0x30c61cb839b0722 0xa240358c4100cd 0x30de1aa886c80d7) (w 0x1b744348b430cc6 0x156458c87110562 0x1eb442983a70a76 0x72c0e281d10f0a))) (q (q (w 0x310454681929883 0x9c44f888529883 0x1d7402e88591882 0x278c42d80ef00d6) (w 0x192c42e406b90de 0x1354249886b0922 0x216c07784dd13e3 0x27c2035c06b13c6)) (q (w 0x21bc54680ef0ac2 0x278c42d806b10be 0x97c1ca406b8ff6 0x1ae03584a88ac3) (w 0x21ba254c5690b95 0x119442c49e3951a 0x21a24f8c86908de 0x2ae44324a8d987e)))))) (q (q (q (q (q (w 0x217c61c88689573 0x654336866b03a2 0x312a61cc06b13c6 0x3e427580a9014e) (w 0x1b5c4ba819910b6 0x199443683550796 0x21a415b81cf0f0a 0x66c0e9875d0cd2)) (q (w 0x30e4429886f074e 0x278c0ca81c90f5a 0x3bc3fd43cb80d6 0x1ac4f181990796) (w 0x14c44ea885c8797 0x2a41e5885f0a56 0x30fe03589e30332 0x30e442989e31861))) (q (q (w 0x1e14273885a9863 0x2142620c0e101de 0x30bc4174c458c8e 0x30e44298b190562) (w 0x21bc61f80a71862 0x6540cd81991882 0xf2c42f806b13c6 0x21b41aa83c49633)) (q (w 0x1b7458c88690cc6 0x30fc61885590e22 0x29c620878510de 0x6540cd819901c2) (w 0x30e4429806b13c6 0x1ae3fd83cb10be 0xf2e279835517b9 0xf124f1c965051d)))) (q (q (q (w 0x19da58cc3510742 0x10025eec2a70556 0x7fa617c5490a8e 0x25b20ffc2a70556) (w 0x51c2944c31886a 0xe4c18783949873 0x218c00587fa987f 0x312633488689883)) (q (w 0x1802625c1410725 0x217a626c4b7095a 0x97c1c94c4f8cd2 0x31362b48c4c98a3) (w 0x314e566822d0545 0xa8a571c4b515c5 0x148a132c2a104ca 0x294a62ac527015a))) (q (q (w 0x88c2c84a53819a 0x4e40e4819498af 0x316e295855898b3 0xe3a547ca19151d) (w 0x113c21d4c5d85d2 0x31862e58c5f8b8e 0x2d2a631c2f30721 0x2d2e03f8083048e)) (q (w 0x31961da83b31881 0x25de158859912ed 0x265631789950b0d 0x5e60bc809f02f5) (w 0x2db65e9856916d9 0x313442184290801 0x276c5be48438ad2 0x180a633c8570ff6))))) (q (q (q (q (w 0xa72634c2e90c32 0x2ac1c74c6b8446 0x2943fd4c6d8726 0xda41b68c4098df) (w 0xb7c323861498e3 0x1cf618086c70e7a 0xd1c35285050f29 0x31d60db87a698e7)) (q (w 0x149263bc06308c5 0x188a63cc401096a 0x2942944c7b8412 0x134461284d898fb) (w 0x165c10a899098ff 0x7e2640c58f0b2a 0x3bc5764c83814e 0x321618783be95db))) (q (q (w 0x28341e44c8784f6 0x180418982f4941b 0x3bc5224c898c12 0x13542118410948b) (w 0x32362488c8b89b6 0x1822647c4730ed5 0xc4c3044c91891e 0x2a52649c48f0c02)) (q (w 0xbd43044c9584d6 0x31e2649c48f1926 0x89c19d4c79966e 0x7dc0fa82a2992f) (w 0xf941f38b029933 0x12dc31986229607 0x28361a38a0c8c67 0x8a264dc0ef1025)))) (q (q (q (w 0x32762c785950486 0x1712639cc7310bd 0x64a5f8c5cb17e2 0x10a42c94c9f81de) (w 0x328e07787809943 0x10342ca4ca58f22 0x32a62018588994f 0x3272655c40b0801)) (q (w 0x10e42e54cad881a 0x19da658c735195f 0x2fa448f4cb38d6a 0x264a48fc5790af6) (w 0x259414649938562 0x10a421284d892cb 0x32d614185dc97d3 0x136c26a840b18f1))) (q (q (w 0x102c26c4c799472 0x32e61cb8a9e996f 0x13622d9cbe90b65 0x12d426a4be989ba) (w 0x2a40cc4487890e 0x320c19a4cbb828a 0x126265fc33b197b 0x86c4884cc1895e)) (q (w 0x331605486049987 0x118a2d3c5a70b21 0x10246504cc7889a 0x33262118a509943) (w 0x172a665c60b1411 0x224a227c5c7089e 0x333e44c8ccd88de 0x217a668c46f1131))))))))) (q (q (q (q (q (q (q (q (w 0x334e2378cc39986 0x1ef266ac0dd0989 0x333c4514cd7874e 0x1f640d68760999f) (w 0x11bc3f24cd99132 0x2b8266ec7df19b7 0x4e40c94ae1886e 0x3386623885899bf)) (q (w 0x1562671c46f1265 0x32c5314ce58a76 0x33a62e985c699cf 0x2d02675ccdd0fdd) (w 0x11bc3ef4ced81ba 0x2362678c7ef19df 0x224a679c8f708de 0x32d41c94cf58562))) (q (q (w 0x1f6265ac44f0b8e 0xe5267bc89300b2 0x5143594cf9828e 0x33f60fa829c99f7) (w 0x34061098cff83ee 0x33f2681c00b0ffd 0x2c6804d0598da 0x340412c8d049a03)) (q (w 0x126a683c7dd0fd2 0x1b92684c51d095e 0x200a685c7e90016 0x2792686c89d0016) (w 0x662687c603117a 0x224a688c0e10286 0x344e3b0889908e2 0x200a68ac7430c59)))) (q (q (q (w 0x2bc2944d178286 0x346e5f0840e9a33 0x347619e80ab1821 0x347e21684270b25) (w 0x2252690c5690b29 0x1642691c89f080a 0xc541c74d258ad2 0x91411f829c9a4f)) (q (w 0x34ae25784969a53 0x34b612c8acb0725 0x2ada693c30d1a4d 0x11e43aa4ab788e2) (w 0x14cc3e64d2f8f8e 0x50c40a45338a62 0x11e43af4d3190fa 0x11cc3874d33910e))) (q (q (w 0x34de23789069a6b 0x13cc3bd4d3991b6 0x13cc3c94d3b8f96 0x18e43024d3d9216) (w 0x4dc64f463989aa 0x35062498c8a9a7f 0x3a64fc143193d 0x33344514d4380b6)) (q (w 0x1dce2378772999b 0x35162948b370879 0xe4a079c0f31465 0x51c1c94d47831a) (w 0x352e5708af29a93 0x24326a6c0670331 0x14ce29987bb0a76 0x1dd26a7c47111b5))))) (q (q (q (q (w 0x26e44a24d5188f2 0x354e64183909373 0x1e3a6aac40510b1 0x740424d5788e6) (w 0x356e07c81929ab3 0x172a630c25f18c1 0x323c48a4d5d84be 0x1dcc3b34c8f91ba)) (q (w 0x1dce6478767956e 0x351255bc2410109 0xfdc2a84c8f957e 0x14cc29a4d5f87ea) (w 0x358607a84d48a6b 0x1f7467e87dd03ed 0xb0c15e8d0a9ac7 0x81c1068d069acb))) (q (q (w 0x33a26b3c28304fe 0x2bdc3f14d6984b6 0x1fa43ee87f50c8a 0x35b660586e49ad7) (w 0xac46b7c5990bc5 0x35ce00f81189ae3 0x192c3f14d7583c6 0x5042924d778fe2)) (q (w 0x35ee29887e29af3 0x35f6214842312f9 0x342c6bfc22317e1 0x1804304861913b6) (w 0x32e26c0c5690fba 0x2b463182b10336 0x1b945f887d3010e 0x88c120804100c6)))) (q (q (q (w 0x115c23187d9047a 0x1fbc5e986670b22 0x342c41f84350b5e 0x1f7430b86190802) (w 0x1b923e9c5690fd2 0x36163018d83815e 0x94c20485690fa6 0x1b9421a8bfe8fa7)) (q (w 0x1f743e9827917a6 0x1b923e9c4090fd2 0x113c2008bff891a 0x15a43f487dd0fa6) (w 0x16bc2c847d38812 0x2f4c2ea8d811a16 0x185c30c8401086a 0x1fa43ee87d30c02))) (q (q (w 0x1f8a2eac4090ad2 0x1b9424a87d38c8a 0x1fa41fd87f516f6 0x35fc2c84d818ad2) (w 0x9e44ed8d0b0b56 0x1f745e985cb16da 0x19143fa4d7f8ad2 0x36262dc883a9b0f)) (q (w 0x1f8a6c5c20704b6 0x2ffc4d18d879b0e 0x17546c084011052 0x15a43f487dd0812) (w 0x194c63c87e28bab 0x9841118be1081e 0x17542b487e91a16 0xfec5bd4bff8fae)))))) (q (q (q (q (q (w 0x10942078c790876 0x2ffc103825b1076 0xbac17880ab014e 0x17542b487e9015e) (w 0x2ffe3ee89db0dca 0x1b926c0c4930dc9 0xfd45988d8d892a 0x2ffc3048d81081e)) (q (w 0x17542b487dd0b82 0x2dec6c6843a9663 0x113c2ea87e907ee 0x103a5ffc5691662) (w 0x1b9405580a718f2 0x100445e85d50912 0x1fa4598844f17fe 0x2cc66c385690fba))) (q (q (w 0x1214300861b1afd 0x2dec2b483fb117a 0x2cc42b487e91b02 0x1fd2598c5d5081e) (w 0x2dea5ffc7d70c8e 0x13ac4114d7f892a 0x208c19b87d49b03 0x28c08e877d09d6)) (q (w 0x279423d80af184a 0x35fc596860b16f6 0x109c5f087e10dca 0x2cc41fb84230816) (w 0x15a43f487dd0fe6 0x1f7c3328cda9047 0x208c2ea86630fde 0x208e1fd843a8bab)))) (q (q (q (w 0x2cc62e885a90801 0x2cc42dc83f516d9 0x35fe6c2860099b7 0x186c66d4d858c32) (w 0x17046858d851afe 0x90c3f487dd04f2 0x17544be85690b2a 0xe4429087d299b7)) (q (w 0xc7466d8bd304c2 0x1fa430d8b7b0fea 0x8346c28d7f0626 0x191c4e34cdb8ad2) (w 0x336e3fa8cdb0512 0x188c31b83371939 0x342c12d84b10bfa 0x30944be824319b6))) (q (q (w 0x1f742b485d50b2a 0x12c62b48d830c06 0x17f637282f11939 0x96c2fe84b10c11) (w 0x16541218cdb1a16 0x12c62ea897d0ad2 0x8341138d6705e9 0x15a42ea85fc8c6f)) (q (w 0xfdc31186030c6e 0x25f42ca82430b72 0x113c2ee820d0baa 0x17f62b484b10b8e) (w 0x185c30084890fa5 0x17544be85ad0802 0x1fa42b484b1089e 0x17943fa85fd0fba))))) (q (q (q (q (w 0x12c42e385d512fa 0xbac45e45e58ad2 0x1f746748b311a16 0x25f42ca82430fd2) (w 0x15a425885c70baa 0x185c61045fd8bca 0x16b4200463787ee 0x2bc300863716f6)) (q (w 0x17544be87e90fba 0x17942b484b1089e 0x16b461145e58bfa 0x179430188bd0802) (w 0x12c42e3844f0bfa 0x1f742b485d512fa 0x8341dd44b18fd2 0x13ac3c343b98772))) (q (q (w 0x13ac39643bb9116 0x13ac3ca45d58f02 0x139c48c45e589ca 0x1e422fec5e50f46) (w 0x347231bc8f109e6 0x5140fa47d381da 0x17f431b88fa91e3 0x1e3c27388d899b7)) (q (w 0x28ce51988109a3b 0x245a6b3c0ad09a9 0x18226bfc7a109ce 0x11bc3f74d838e7e) (w 0xcd405382f89b0b 0x12c43f842f98676 0x92412182a09b1b 0xfd421f84629b1f)))) (q (q (q (w 0x2e0e0ce8b829b23 0x203a6c9c46f1159 0x14d26cac1f51606 0x926cbc52b0a4a) (w 0x7043f24d99884e 0x31024ecc9d90eae 0x4826cdc2cb059e 0x16442c4d9d817a)) (q (w 0x2b8e27d8ae29b3f 0x30922b7c3eb0add 0x12ec5b54c2587d2 0x34260568d0896d7) (w 0x31c25d9c57b1765 0x276466c4c7186be 0x17962f2863693b3 0x2aa231bc3e71805))) (q (q (w 0x1743724aa987d2 0x30a60738c289807 0x7e2621c1451885 0x17c439e4cd98016) (w 0x1f461f487d08e7b 0x2cc2639c3c118e5 0x281459f4b318afa 0x2dee5348b7a967f)) (q (w 0x323a513c1b9144d 0x15cc4054c8f828a 0x368621d85c49017 0xf2a66cc21319b1) (w 0x1d1463143cb837e 0x36961d486229b47 0x1f326d3c51f087d 0x340a6d4c91b0346))))))) (q (q (q (q (q (q (w 0x188c3014d039102 0x2946b34dab917a 0x36b621c896c9acf 0x25f26d7c52b0a49) (w 0x11c43bc4db1881e 0x11c43db4db391da 0xd5c6804db58eaa 0x344014db786ba)) (q (w 0x36ee20285869b73 0x24e26dec57d1b41 0xcda6dfc8ed080a 0x4dc6084dc1861e) (w 0x3716178833c9b87 0x80c6864dc781da 0x36e66dc82e505e2 0x1ec26c8cd9114a1))) (q (q (w 0x2f842dc4dc98366 0x11c44754dcb8b22 0x238c23789109b9b 0x374633687e49b9f) (w 0x374e14f82770105 0x375649c85991299 0x168a6ebc0e70325 0x7d465f45a397b2)) (q (w 0x376602d89dc97b3 0x376e2e3844f0bb9 0x84c6eec00b1931 0x24ac005872c9bbf) (w 0x346e68d85949bc3 0x5326f1c6651131 0x96c14e4de5814a 0x115e22b803e9bcf)))) (q (q (q (w 0x37a61d583a91a01 0x29be106826314dd 0x343a6f5c0eb066d 0x89439f4ded85de) (w 0xbbc38a8def9b56 0x37ce2a48af29be3 0x24ba6dbc5791b6d 0x24ae49589290c1a)) (q (w 0x1cb44fd860d0e0d 0x23a2495c92b0016 0x23b26fac77508e6 0x2c0fd4df788e6) (w 0xb8466c4df98af2 0x84c00581f49bf7 0x37de6fb87789bfb 0x52456480af0721))) (q (q (w 0x31b40a683929bff 0x2c165828bea9c03 0xe425f5c5990c55 0x341268cc1491a32) (w 0xfc452d4e0384be 0x1802702c3eb07ce 0x49433e4e07891e 0x5042934e09824e)) (q (w 0x3836164829e9c17 0xe541c983b11bf5 0xb2c1678dfa9c1f 0xeb409e838c9c23) (w 0x384e0528394871b 0x136c51c842315cd 0x147c7004e1589aa 0x386613d829c9c2f))))) (q (q (q (q (w 0x386e6ed827f0b8d 0xcd270ec0f1066d 0x11ec6d74e1f844e 0xcec1128dfa9b5f) (w 0x16642c24e21866e 0x389632087f09c47 0x33f2713c2bf18d5 0x10143ef4e298292)) (q (w 0x2c841f284129c57 0x10e46b64e2d8872 0x190c32287ed0fc6 0x33bc3fa86410fe2) (w 0x33be33587ef0fca 0x190c3f884b10fd9 0x97c7134d6d8c82 0x13ac06889909c5f))) (q (q (w 0xb741934991869a 0x349c6948df89c63 0x2eae5d58b5e9c67 0x1e0271ac9fd0785) (w 0x1cd271bc7990016 0x31b271cc9210016 0x2c0fb4e3b84b2 0x38fe6fc8daa9c7b)) (q (w 0x203a720c36106ba 0x2162721c8e10016 0xa42722c8e30436 0x2e6c2d24e4792be) (w 0x392602588e89737 0x392e32686491109 0x1e4606e80cb0f21 0x205238ec21b0e39)))) (q (q (q (w 0x6cc3a94e4d8016 0x33443c4e4f836e 0x216a728c7870fae 0x1e463c88785019a) (w 0x216e0d281a90ed5 0x1c1a487c90f1c99 0x86c5354e4d8016 0x21b410d89369ca7)) (q (w 0x2cdc70a85249cab 0x10a44a74e57891e 0x320c3024e59884a 0x395c72c84010976) (w 0x123c2928b371562 0x397602c845c9cb7 0x3741944e5f880a 0x398e323891a9cc3))) (q (q (w 0x399648986431235 0x1a0e15886831ae1 0x399e47f86451235 0x277c2c2860b161d) (w 0x25d43408add0c56 0xe542e18b3a961f 0x39a60a48c0b092a 0x39ae6f6863516bd)) (q (w 0xf341ab8b731c81 0x181425b89e49cdb 0x2dd62178b749cdf 0xf1a70cce191c65) (w 0x3445064e718562 0x39d621b85c89ce7 0x125453285c30c11 0x276c73bc1491816)))))) (q (q (q (q (q (w 0x23fc48b8913102a 0x246c32286410c86 0x398e45c8e6310fa 0x39e62e385e71c35) (w 0x39ee1788cc5066d 0x7da662cc831989 0x16446e4e7d81ca 0x3a0602c8a6a9cff)) (q (w 0x152a30ec4b70c39 0x3a0e0bb8173006a 0x173e56985cf1145 0x1faa569c24505a9) (w 0xa72742c79b034e 0x2dea743c38f065a 0x3a261f583e907e6 0x264a745c2ef0c09))) (q (q (w 0x1352561c3471586 0x3a3e0578e8d814e 0x612748c05b1c19 0x190447c4e93808e) (w 0x3a5e29b86de9d2b 0x21e274cc3551791 0xe8458b4e9b8c8e 0x354e6a98192962f)) (q (w 0x2df22cfc59f0c55 0xac12b4e9d85e6 0x3a8674a88fc9d3f 0x14de29c85370dcd) (w 0xa42751c2531bb5 0x1c5274fc28d1d3e 0x2cec4dd8ea5984a 0x14e474b4ea79bda)))) (q (q (q (w 0x3a5e2d58c568a73 0x3aa609e82e70721 0x3aae2c88d8f1b95 0x93465eccbd192d) (w 0x3ab64f582271b96 0x3abe09c81c91aa5 0x178a5d7c141175d 0x2aca32fc62b0cbe)) (q (w 0x4dc3594eb18082 0x3ad60628b109d67 0x2b2275bc0a50ac1 0x34640fd4eb9892a) (w 0x3af602d81949d77 0x315274dce9b11f9 0x39dc4084ebf8872 0x191447788b113b6))) (q (q (w 0x190c47a8e9b11fa 0x23be47e8e9511fa 0xeb409c81c71aa5 0x3a6e2e185289cef) (w 0x19c2760c4950c09 0x10d42e44ec3825e 0x174473a4ec58ba2 0x3b1e24485249ceb)) (q (w 0x125a764c0611565 0x277a765c609117a 0x3643384ecd842a 0x1a741c081829d9f) (w 0x3b4e21c8bf09da3 0x16142c484190b49 0x16960968ec28833 0x1062069c0d31d9d))))) (q (q (q (q (w 0x1cec30a44198ace 0x1cee3c887e08c2b 0x346a761c9c1051d 0x96c2e44ecf8ad2) (w 0x9cc13f85c89dab 0x32f61138cbc9daf 0xcd276cc05d08c5 0x2df276dc30f062a)) (q (w 0xd646ce4b7d85e2 0x190c32289049dbb 0x3b7e3228896920b 0xd243d64ee19152) (w 0x37362728dcc9dc7 0xb7a772c6411211 0x1984316481f903e 0x3102330c741078a))) (q (q (w 0x2ad2773c3af0762 0x11e44a34ab5855e 0x37366e685589dd3 0xe441ca8275077d) (w 0x2434a81349dd7 0x27064e082928d2b 0x1a5c37d4eed830e 0x4d604c8481026a)) (q (w 0x1a5e1ee83e10991 0xa2c777c2a10115 0xa2e1528041042a 0x207e0f88097103d) (w 0x2da606e8b691729 0x250a288c511165d 0x19147724ef188de 0x190c320893c9dcb)))) (q (q (q (w 0x3bd62028aae9de7 0x3bde02780550d29 0x37342ac84e50eed 0x36d429d8db29b9b) (w 0x10b40124db59b9a 0x2434325894a9b9b 0x11c43ba4ee59dca 0x16bc2c94ef991d2)) (q (w 0x353e2988d4e9df7 0x3bf61a380d11589 0xa7a6a7cd4f0ab1 0x3c0612c8eff8576) (w 0x251c781c46f11d9 0x367e6cf87d49e0b 0x30de5518c370f09 0x2a8e5518ad50f11))) (q (q (w 0x12fc3c880d10ef9 0x3c1e02c818695ab 0x8841504f09819a 0x84c71e4f0b8582) (w 0x38f6005814c8427 0x3c3616682d119b1 0x3932787ca691251 0x193c4724e4d9252)) (q (w 0xd243ae4f1191b6 0x19244a14f138eee 0x3c5e0fa83349e2b 0x3c663bc85310ed1) (w 0x251a6bdcd7b0fe9 0xe5278dc7c7074e 0x277a78eccd90426 0x161a78fc29312ba)))))))) (q (q (q (q (q (q (q (w 0x26c3a545879c8e 0x391e323890c8137 0x18a217cc22505f1 0xcea2bbc5770ae6) (w 0xf2410a8f21867e 0xf942c74f238522 0x282c7304f2587d6 0x144628985109e4f)) (q (w 0x3ca60d78f270791 0x3cae32e86571411 0x144635385110ab1 0x3c6a353c01d00f9) (w 0x203a796c3c5137e 0x43c0434f2f8292 0x3cce005800e9e63 0x221a79ac397050d))) (q (q (w 0x3ce64a38f378c8e 0x391a79dc03502e9 0x257c1494e478ca6 0xd641728dea92bf) (w 0x14de23685369e7b 0x205262dc9f318b5 0x2a4c1954f3f827a 0x9742e982869527)) (q (w 0x7043aa42878066 0x3bc44744f418372 0x3d1623788869e87 0x277a7a3c0e30dc9) (w 0x86c6dd4a8b9516 0x251c321893a9b77 0x243432789409e93 0x13943174905920a)))) (q (q (q (w 0xba41c84f4b8692 0x251c32289069e9b 0xec41d78d0a9e9f 0x3b8e77187ca9ea3) (w 0x3d4e42c834911d5 0x21da7aac00b0e25 0x2c3874f579e8a 0xedc14081749eb3)) (q (w 0xfac1f38bf09eb7 0x3d7e23788e89ebb 0x47a7b0c46f101d 0x68c3d84f638482) (w 0x3d9e32688709ecb 0x84a7b4c64710e1 0x68c3d74f6b84e6 0x2224328893c9edb))) (q (q (w 0x19244a0493d9c96 0x33640058eca8c93 0x221c5f5888a9c97 0x194449f4f6f9106) (w 0x19443eb4f719116 0x6b43aa4f738fda 0x33647654f758346 0x221632388849eef)) (q (w 0x3de632886431119 0x219a6d4cda90fe9 0x1fd27bdc8510ca2 0x1d5a7bec7ed0c86) (w 0x1f5a63acf7518ea 0x1fc27bac87700b2 0x391c4fc4f7f8c9a 0x3e060d18b5093f3))))) (q (q (q (q (w 0x3e0e68186471059 0x19347c2c6471295 0x223432088889f0f 0x19143b44f899f0e) (w 0x3e3632289029f17 0x1ef27c5cf8b0ef1 0xf9c1004f8f833e 0x3e4e23c8f8a9f23)) (q (w 0x3e5632586531111 0x3e5e0d781a90f11 0x3e5443d864d1211 0x6bc0df877c9f2b) (w 0x144627385109f33 0x37e47bb4f9b819a 0x2c4094f778016 0x6a40d1877a9f3b))) (q (q (w 0x1df40d987a69f3f 0x29c07b4fa19f3e 0x3d664928f589f47 0x23aa7d2c4051265) (w 0x11bc7d3c78f09e6 0x24047ce496792ce 0x3ea6279888a9f3b 0x11c43bb84f30ea5)) (q (w 0x3cca7d3c5591f4e 0x6f43aa4f338eda 0x2f4a727ce4f0ef6 0x25327d5c4a904f2) (w 0x1e1a7d6c7a509e6 0x3c243fa4fa99f52 0x3c243c34faf8f4a 0x26cc7d786470fae)))) (q (q (q (w 0x14ec4764fb18e22 0x14c46d94fb38f6e 0x14ec3e34fb58ab2 0x14c47d64fb7928e) (w 0x23b27dacfb51f4e 0x15627d7c8fd1f5e 0x1df24b3c55512ce 0x1d4a7dcc1ad037a)) (q (w 0x3ee67dc87570352 0xcda7ddc6411c99 0x191c43b4fbd81ee 0x11bc3358f369f7f) (w 0x3ec47df4f379f7e 0xb2c1ec4fb181fa 0xecc7264fbf83ba 0x22167bc88849f83))) (q (q (w 0x221421c89f70a4d 0x3cdc295850f0c8e 0x3f0c32387ae9f87 0x191c3eb4fc38a76) (w 0x3f0c7d885589f8b 0x3f1e4e184c69f63 0x1042ac87091432 0x1c444d980cd030e)) (q (w 0x3f147d88fc30ab2 0x3ec40d48fc49f63 0x3f0e33589469f63 0x27ea7e2c8ed08de) (w 0x3de44a0843918aa 0x250475881869f93 0x15643888f791366 0x3347e28fc90a56)))))) (q (q (q (q (q (w 0x3ec67d887f50352 0x3312671cce311c5 0x3ef40a48eb91b46 0x27e26d1c2ef066e) (w 0x294a7d8c4e71f62 0x15a47534fc9880a 0x3f361d58b729f97 0x3a241778e6d1b45)) (q (w 0x5240fd4da38cce 0x36ac6fc83ab0722 0x199c1778da314de 0xa2407e84bf1f62) (w 0x3f2c7368b8e9b47 0x199c6d1890505de 0x3d0a6d1cfb10512 0x1647e44e6d8c82))) (q (q (w 0x3f143358e6c9f93 0x3bcc324894a9cdb 0xea44b58fbc8c93 0x15e46fc8dfb1c42) (w 0x3bcc1d58eba9de7 0x7e41c74ebb8872 0xf3468c8df904ba 0x38142b68ebb06ae)) (q (w 0x19ac324843917ce 0x3ec425f80fd1cda 0x368e6d18ee51b46 0x34e2708ce11171d) (w 0x3f1275dc1a91f36 0x3e8c19a4ef39e6e 0x3e8e112833b1e6f 0xcdc07b881718f9)))) (q (q (q (w 0x17fc4044c7d86ba 0x1d327d8c5270a52 0x31f47d88123134a 0x12fc07e84391f46) (w 0x25023a6c66b06ba 0x1d344a0cf79110a 0x27e46d182891de6 0x82417c856c8e9b)) (q (w 0x19ac5f3893c85f3 0x1d3417c84bf1cda 0xbe64fc8da306ba 0x3aec6d283f70825) (w 0x39a4662896b0b86 0x36ac6f880a514ca 0x199c11280f71d12 0xbbc4dd87150cd6))) (q (q (w 0xd7410484bf01fa 0x38823a6c2f91b46 0x2f9c2b682251e6e 0x19ac324820b040e) (w 0x3b941ae84bf01fa 0xbe46d1874d1cda 0x27841998c9085f3 0x29a42b48dcb17a2)) (q (w 0x26244b34333891e 0x148c091852b0306 0x387478b474d8a52 0x7e263ece8912cf) (w 0x3a2463e8da385e2 0x12dc5c64c7d8cce 0x31f44774da587ee 0x36944f24c7d85f2))))) (q (q (q (q (w 0x18141978c8a9b4b 0x36962478e891b4a 0x27941fd84bb167d 0x2cfc6d18604967f) (w 0x23bc2478da50666 0x19ac63e83611d12 0x19ac6794b3f85f2 0x320c19d4c7d85f2)) (q (w 0xd741128ba519e7 0x3c47c8874c9b4b 0x3a246d28c8b018a 0x19ac63e848f0cce) (w 0x1d360d480fd167e 0x8ae1158cf3171d 0x80a59fcbf313c9 0x37e459f860505e2))) (q (q (w 0x2024744822b06ae 0x10e44d186670666 0x3032115c48f0cd6 0x10343fb80f103f6) (w 0x320c648433396aa 0x278639f8b7b13c2 0x8ac3338e890666 0x8ae2478a690cd6)) (q (w 0x7ea5f9cbf30c45 0x268c4048bf31cf6 0xccc4f0848f0872 0x8241ae86671d12) (w 0x23bc2478a690456 0xbe4144874d0cd6 0x243469e8d4e8457 0xcce7d38fb51e32)))) (q (q (q (w 0x1d361ab8cd91c81 0x3efa115c22b13f1 0x163426d49e1876a 0x31f62378f3894d3) (w 0x33ce44681331219 0x14326a7cc0d09b1 0x37bc5d24da58856 0xd5c7204ba58412)) (q (w 0x3a9c70e81fa9bdf 0x3f346f788ef0cce 0x3c40fd4e4185de 0x136c2498a329d4f) (w 0x1cfc7538b110b1a 0x29bc47786671b56 0xa2411582ef1c82 0x3eec416422b85f2))) (q (q (w 0x3aee323894c94df 0x19044a14ef39116 0x11bc7d94f17928e 0x19044764f198ab2) (w 0x103448f8d4e9e6f 0x303461287f69a9f 0x372c2c0840d123e 0x3de64a88944923f)) (q (w 0x3e226a7c5811a9d 0x19044a44f918456 0x19044164fa3929a 0xcec51c81f49f4f) (w 0x163a7d9c33705da 0x8ac7364fb58af6 0x23bc753891e9cdb 0x38041c6849a923f))))))) (q (q (q (q (q (q (w 0x1184590832d0b86 0x3ecc28683cd1942 0x2d5426c856f095a 0x247c477840d1a9e) (w 0x3f42aa86671cda 0x19ac7c8822b05f2 0xe367028202865b 0x192224dc2e114dd)) (q (w 0xbb424d838d871a 0x3c41c6449b971e 0x2c24176838c895b 0x126c1ab8a6f095a) (w 0xa24335832d11de 0xcb67c8822b05f2 0xe361d681dd07b1 0x126e19b82ed1465))) (q (q (w 0x3c43248e050401 0xd7433588ef0936 0x3e4411582f9065a 0xbe620684d88457) (w 0x135426d84230a19 0x126e0ee8176865b 0x3612256c2cf1c21 0x2ffa48fc7df0cd6)) (q (w 0x2940fb4a6f8456 0x15546778a6e9943 0x19043fa422b8456 0x353e6b687f494df) (w 0x36165b9873f1bd9 0x1e92700c4790ef1 0x8ac708c7870c8e 0x336423c876c9cdb)))) (q (q (q (w 0x39b44d68bd88edb 0xb8a736c6671d12 0x39b47c442e381c6 0x46c25983109cdb) (w 0x12ce0758deb09aa 0x3c127c8c66b0f3d 0x1d7a7d9cf570c8e 0x38427ddc7790c8e)) (q (w 0x39b61158e6d06be 0x3ef611586670f45 0x39b453886670e59 0x242a7decfbd06be) (w 0x12b41c64fbf8c8a 0x3f3632087a0895b 0x3f2c7e7c6430f39 0x1e947de86251cda))) (q (q (w 0x8ac3d28fcd0456 0x11e425687529f97 0x1e7c3cc8e6d0512 0x1562256c22b0cd6) (w 0x15942fe85850886 0x8245d28dab1c82 0xbbc38a8bd5042a 0x1dec29d8fcd0aaa)) (q (w 0x19ac3cf8599095a 0x39b41448fcb0f36 0x8ac3d28fbd0c4a 0x3f2c6c28fcc8887) (w 0xd5c1ae8e370756 0x3ef43128e6d0886 0x1e02221c22b0f4a 0xeb41778391027a))))) (q (q (q (q (w 0x110c3d28fcd1f3e 0x7d2115ce6d0456 0x2f62221c7151d12 0xd7c53884ad9c0a) (w 0x17f6736822b0cd6 0x19225d2c2cb0105 0x189453884430bfa 0x39b47de822b06be)) (q (w 0x110e0fb85ca8457 0x3d522fec9e7051d 0x2a8429449e78f82 0x190447e4aa18a4e) (w 0x10dc40488069c83 0x3a245ec4f5587f6 0xeb40ec83d89f3f 0x3a2453881f49f7b))) (q (q (w 0x8ac6774fcb8e2a 0x1de2115c5551cda 0x139c43c4e6d9dd2 0x191c6994ee98f0e) (w 0x3f463358e6d9cda 0x3e7e59e86671f3d 0x27ea7e9cf890456 0x3f5e3838fd58c82)) (q (w 0x1d327ecc6451025 0xd741b08e890406 0x51460845718ae2 0x27e40e885710e9b) (w 0x3e247e9822b1fa2 0x392672487749fa3 0x115a6d3c44d1b4d 0xa242e74285850a)))) (q (q (q (w 0x63e0c786e488af 0x396a2e7c0e91945 0xebc7544ca38af6 0x3aa60e18eb29cb7) (w 0x20e256ac32315a9 0x29c4b5483987e2 0x2eae1708baa92d7 0xa1a734c2f31cd1)) (q (w 0xc546e04287859a 0x168e2b985a29b83 0xe4a5fbcab117ed 0x8246f84e179c2e) (w 0x3f4e2b486009be3 0x63a7edc1c716c5 0x34662418f814a 0xa1e1d88286998b))) (q (q (w 0x3d525bfc1b916fd 0xf441c84f5597ae 0xf5417783370316 0x3f7e07681f69fbb) (w 0x126425783fb03cd 0x12b432441e79a8a 0x3f741e8839105da 0x12b61158fd10cd6)) (q (w 0x12b47f0c1471dc9 0xf541158fd11fba 0x3f7c0fc8394895b 0x51c55881931822) (w 0x8ac7e884ad1dca 0x3e7e1158f9f1fbb 0x354c4de814303ed 0xbbc6f78e890756)))))) (q (q (q (q (q (w 0x12b47cf83611fba 0x241a115cfd10456 0x9e410943619ade 0x9ce1398262895b) (w 0x3e7e48d8641122d 0x36fa7e8c64710f9 0x1a6a7eec4031642 0x8ac7314fe38282)) (q (w 0x38ae71587ea9fcb 0x3f9e441840510ed 0x1da27f2c66d1fc9 0x2d427f4c75f0ca6) (w 0xfa43004b51819a 0x3fb6320891a9fd7 0x21e27f7c64b11fd 0xea46f043bb8776))) (q (q (w 0xea47264ff18756 0xeb46254ff38756 0x3fd61d983d89897 0x22ba6abcd570ea5) (w 0xa0c6ed46978d2e 0x23d4275879c9fef 0x3fee1108a369ff3 0x372a7fec2ed03f1)) (q (w 0x139443e4fff844e 0x3814682487990f2 0x97c6ed4e0584be 0x2d443e350018756) (w 0x32f2801c79f0fde 0x1c1a802c22714be 0x3e3c3f2500798aa 0x1faa7c7cc750ed6)))) (q (q (q (w 0x220c3cd87c316a2 0x400c44348f391e6 0x2d443f948f791ee 0x23ec3d1888b0f96) (w 0x246c27288fc96a3 0x40263208946a007 0x1ef2805c6411299 0xfcc59a500d833a)) (q (w 0x2bcc5c64b3587ca 0x246a807c48f15ca 0x34d44074fd19fa2 0xd861b0890a9a6b) (w 0x3d863878f611029 0x1e52808cf0b1a05 0x3dfc3eb501388de 0x4056326888a9eff))) (q (q (w 0x22a80bc8791115 0xb3c1ec4fe59fca 0x406e4b580f6a033 0xf5c80ece050c91) (w 0xf6280fc66b07a2 0x1924800825f1c36 0x19ac7f2856d203e 0x407e12c8212a003)) (q (w 0x40041e983cd2039 0x2f62800cfe50cd6 0x38fa80ec391014a 0x88480e83a90756) (w 0x3a2417789bb0e2a 0xf346c28dee9c7f 0x2cd26c2c2ef1c7e 0x400259ac3ef07d2))))) (q (q (q (q (w 0x3a1a6c2cfe51b0a 0xf4c1e68db704b2 0x89c52f8ead197a 0x32f67f2866b1b0a) (w 0x32f44a04d859f12 0xb943b68f589c7f 0x1db615f82c50572 0x36fa478c8f10329)) (q (w 0x251c49c89971566 0x34cc73d86470c16 0x27e447784e501ee 0x3a1c4d681f49d0f) (w 0xb141eb89f911e2 0x159414c83371d12 0x1db419a82951bb6 0x19ac71f8cbd1b0a))) (q (q (w 0x19ac4dc8fe50572 0x259a14acfe5058a 0x361474482950eda 0x380214acfe50cd6) (w 0x32f43358d330c8e 0xf5e65e866b1e72 0x23cc5a8898711ed 0x1c4438589b312ea)) (q (w 0x2943058d970ab2 0x336c07b8e7b0152 0xcdc0f1866d0cd6 0xf5c0ee81d11b46) (w 0xf640cd8d851d12 0x368c4b38cbd052a 0x387214acd851d12 0x2bbc19b476d85e2)))) (q (q (q (w 0x39ec17884950e8a 0x361474489f917b2 0x19b47e88295197a 0xa567f29005197a) (w 0x27cc7d08f1911ed 0x1d243a3884d1366 0x182c4f2862d0976 0x16c4fc84950c0a)) (q (w 0x96c14f83d700be 0xbc46878def0e7e 0x19ac66d8d850ae2 0xcfc65e8fe50cda) (w 0xf5e14a835f07a6 0xa523a3c1f71bb5 0xcb2478cd850ae2 0xbc40788605096e))) (q (q (w 0x23c4479c493180a 0xd7c33683d71b0a 0x3c451843d7852a 0x23de33589b891e3) (w 0x23dc6e9805f1ef1 0x37841ea83d31fca 0x19ac14a835d06ae 0x365c68a435787ae)) (q (w 0x33140b9860b1f42 0x336c05480a5013a 0xbc447987d3067a 0xd7c1ea833f0cda) (w 0x96c2b78277079a 0xf4c113829d1b6e 0xd747f283571ffe 0x15bc2b8866b052a)))))))))) (q (q (q (q (q (q (w 0x89c14e8db704b6 0x3f941ab8fff07a6 0x3bcc335829506ba 0x19b465e8fd1197a) (w 0x1e041aa8976813b 0xa5637c88030e1e 0xd5e7cb8f990fb1 0x350a1afc1bd0ec1)) (q (w 0x1e021eac8030382 0x6fc3c343d7837e 0x2eac6d5457190e2 0x2b7c58847d38e7e) (w 0x2e4419c48f385de 0x304219ccb3f17e6 0x364423248f7838a 0xbb40788b0892cf))) (q (q (w 0x39c1ea8196930f 0x2c1c5b249b98336 0x2662518c0e314e2 0x3ac5194aef8396) (w 0x2d460d786e49467 0x37b45ec4b919006 0x2d6a5f9ce8903f6 0x202462a4b5b80b6)) (q (w 0x2743374cbd8872 0x2d926c2c5551a67 0x326256fc2ed15be 0x192c44b4d919606) (w 0x4f44014da3914a 0x345c3ec81a30f62 0x36de12580849a2f 0xe4465cc2531971)))) (q (q (q (w 0xbb40fb4dd3872a 0x3b2a6f7c3930722 0x39c7a34e0185de 0x50c09c87129c3b) (w 0x25964b283c69c7f 0x149c23d852b1745 0x194c44b4ba38a52 0x1e22756c8711d0f)) (q (w 0x194c409435f86be 0x75c08b4f198ffe 0x38740c94f478172 0x23ba7bcc7810dca) (w 0x3ffe26e84e509aa 0x3c627b2cf650fb1 0x28cc3c050019616 0x40760eb81729467))) (q (q (w 0x97c810c2ed0729 0x192c7008706a047 0xe52700c1fb1026 0x2ac40fc902583ee) (w 0x3f41ba4e019c02 0x28cc5ec8201040a 0x2cba519c4bf166a 0xfa423d81f51d6a)) (q (w 0x1e9a597c1fb1676 0x2cd67b281b9035e 0x3ad644981af0fbd 0x3d9644f81af0fd5) (w 0x45a7bcc1bf1ef1 0x2d4254dc11b1536 0x2d4659a8d17027a 0xf5e40189b907ad))))) (q (q (q (q (w 0x1fa4dcc1af1d59 0x3b451e5027803e 0xc5c0898374a053 0x301419e80b10442) (w 0x3c417884930eda 0x242c322894c8edb 0x24fc321894ca057 0x40be0a1872ca05b)) (q (w 0x28ca818c40511d1 0xf9c0fc4987930e 0x408c12f83950b96 0xe5412f87d2a067) (w 0x40c449a47d385de 0x8140fc8daaa063 0x19144fd503583f6 0xaf42e985eaa06f))) (q (q (w 0x1db63b68a32a073 0x40ee16182210539 0xcfc1aa89ad0f25 0x1fd428887a4a07b) (w 0x261c7ef8a3111fa 0x155404e89fb11ae 0x31417783950c8a 0x3b944fc87d311e6)) (q (w 0x331469e8cca8a23 0x23cc4098a31207a 0xbbc1c883970fa6 0x144444b8ee513f2) (w 0x3ac3c04511813a 0x23bc47884f31ffe 0x2e9a478c4dd09ca 0x348c4494ba7815e)))) (q (q (q (w 0x12543a28e8a9a47 0x40f61778bf30722 0x2cf430284bb13c9 0x205c7004b3d85e2) (w 0x40fe7c48525130e 0x348c32083cb0f41 0x3f7c07184c71f5e 0x5bc1df5041818a)) (q (w 0xe5413a80b11b82 0x3a547d7504385da 0x1c244d98a192082 0x38c7ef85590e22) (w 0xe5482180e319b6 0x380421c839705da 0x2ac42948def130e 0x14ac0458f890c92))) (q (q (w 0x2742aa8511207e 0x36fc32090309c03 0x1bfc261840308c2 0x146c4c38ea109ca) (w 0x40fc2958e0108f6 0x14447c48555013a 0x15b47c486492066 0x2dec24a8bf28dff)) (q (w 0x144458e873f1282 0x3ae2700c73f0dfe 0x2e2a74acbf3207a 0x40d417886050976) (w 0x144437f8ab10a4a 0x36fc3238fe69717 0x2ac424a90349d43 0x12ec4f289ce9f5f)))))) (q (q (q (q (q (w 0x3a8450c8605098e 0x40d4477870905e2 0x14ac21c85590eda 0x149429488f11716) (w 0x155404e8e951f5e 0x380437f85111562 0x3b940a48fd68a23 0x110a37fcf890a22)) (q (w 0x28cc4084443940a 0x2b451984968edb 0x2741778b3b117a 0x1cfc37f85110aaa) (w 0x2b4304449793a6 0x139459748f18156 0x2740a3876d0dca 0x125c28881230aaa))) (q (q (w 0x1cfc47889410dfe 0x27e224bc5110dfe 0x27e23b6c6ff17e6 0x14443b680a515be) (w 0x37e42db90388edb 0xc644f2822107ee 0x23c419b833d0c0a 0x40d405580a5015a)) (q (w 0x14443b689cf9d12 0x1db637f84971b0a 0x164519c64711d9 0x40d256fcbff1eea) (w 0x1bfc24b8bf31eba 0x120422386e0965f 0x156420e83e10946 0x1c242bb86290986)))) (q (q (q (w 0x1a8434e89751426 0x3a845ff8adf030a 0x182c045850f0672 0x3ffc19c8c8b11de) (w 0x2b40a481450c0a 0x2cbc04480ab014a 0x125c2f685110246 0x125c4e7876d0dfe)) (q (w 0xce66c285110dfe 0x125e0e081bf0ea5 0x128e6bb81af1b45 0x5f46088f791005) (w 0xce425185118336 0x6e471f44a3813a 0x28c45c845779a2e 0x26e44c746e186ae))) (q (q (w 0x27428886e10dff 0x15dc800476d8672 0x1bfa4c7c19b013a 0x27419c86ff96a2) (w 0x1db619c876d131e 0x4ec4c7c1b90e25 0x66c3a685111006 0x21c432688a49373)) (q (w 0x28c60d78f7e939f 0x21c4597c6471151 0x2e2c0d78bfe9717 0xce43b689b90dc2) (w 0x4fc5c846e1813a 0x345e414854a8edb 0x35de2b690330c91 0x152c1fa85b70bd5))))) (q (w 0xedc019828302ea 0x123411083591d06 0xbc4058833d066e 0x38c05c84a30fa6) (w 0x276459a82c91722 0x155404e851106ae 0x361437083390336 0x947)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(7,9799073808),(29,1094498417932353582),(30,111611974123661),(53,12215115830),(69,1425454),(74,846853145309220565352855535686),(77,4316911943906366947368),(78,16644579511),(105,117570471175457090184601610),(121,118209782210706),(154,282277532887434866873424109578),(170,25942769225122153478127861994331950864809295323162),(188,8117414157133615882380),(199,85222285762590),(243,73148646149317541103878290),(245,1196067),(250,13020487826),(251,13020520594),(252,13020586130),(253,1859730),(255,122105197422654854925770786),(256,13020504210),(257,13020536978),(258,13020602514),(265,1026919682631098536),(271,10847144912192706764806),(276,100067236446375),(277,106115153797167),(278,126456052383911),(279,126456052433063),(296,70124486732194071539032209),(299,10994736881380184383498),(304,102266259734699),(305,128654538801323),(306,1053944579131490446),(307,128655344124075),(312,819708462857895969),(313,128654740144299),(322,15906078861),(323,8892389092256384262289),(325,3288653839),(330,4868347815328519985966473950912544),(342,13577348635934796931113),(367,11289920815357093109778),(369,828762948898070675),(378,837769598330101906),(379,1089971177462849682),(380,1040450275608486038),(386,819742553893199926),(387,931043344219167655751412547668),(392,116560246309013),(406,74961665925842512922214550),(409,871584749101432061770966245408),(412,9150620989087667724320),(427,864778000075071521),(431,7084234350619175419937),(432,911198831170274988814479605808),(454,7121285486749087408273),(460,11806208973589243494429),(462,7084252354570109820987),(476,105565801365660),(477,9150548933144977547322),(485,4464548965583463874585),(490,58034896418080613427060769),(491,58035191638050533844721697),(502,14794739153262386675778),(519,117661570236615),(520,126457663258823),(521,8486466158039662133442),(524,59822521789457141373682874577469112358),(536,12175328519691929477130),(541,119860593524939),(542,128656686547147),(543,128657491853515),(544,128657491869899),(545,8670987649120252543122),(548,1639378441399517228),(549,1013409977018531857),(551,129207784546474),(555,1080969473349263407),(574,12618090910408166268950),(576,12470512453668838203410),(579,995413729444282515),(587,684626314707607585),(588,1089988771796639890),(589,66498041368780108440174737),(590,1089990970954113170),(593,74961887300266249641992289),(595,36574286084320138514137113),(596,1094503917571096746),(598,1067478468093370536),(600,1094503917570736158),(601,65289927187904618030137497),(635,9187505488733838868674),(665,119857237205085),(666,123159933321309),(667,123315045737123898500702274),(668,122408351372412926619615298),(678,123160135155868),(679,1094495120471548054),(686,68010157995616555272192150),(688,1058448728716075162),(691,194621209395299),(693,63475173277808086433841299),(694,16242229475),(695,16242262243),(696,7084387477404552478753),(699,7084391984856363180065),(707,31435871654537908059422734),(718,13208413748962376736809),(719,36574286196933771651383344),(720,13282160193960348811304),(721,297137347494716228791800496162),(722,117570471193471488694116358),(723,1121528813870399654),(729,9150666052579047956630),(730,1080992019110232232),(731,1117020816129196200),(732,1117024664621220008),(743,118208171532312),(746,1116976280270217303),(747,1085495067303870637),(748,131957302050988),(749,130307833036972),(750,131957301805228),(752,1042470036902331519248535846944),(754,1008923974476701785),(761,93696068076206599713513494),(766,14508844018487257410519054),(778,14757953769650516557876),(782,136355885498585),(783,136355885498548),(784,134706416484532),(785,136355885252788),(793,16443449524),(795,1026942225639629000),(796,75264598357019869989716118),(804,1982698),(815,7627097172625338603273428251639856),(816,8357145076113027251948350610014240),(824,14351864145614343323654),(825,1008926723725811808),(826,14499438098204019736582),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,3449143),(833,299615645646426766220542205984),(834,3514655),(835,3547439),(836,750248187656341085507639566350),(838,3481873),(839,3449113),(840,3514649),(841,3547417),(842,1825580289944514897476308764278790),(843,188030850195478),(844,3416349),(845,869297544366366874),(846,3383583),(850,9150593972441799458873),(851,53198971783200660266270860),(852,14499591230488700059682),(853,14647165183078376472610),(854,3187043),(855,869293696008290350),(856,3186983),(857,720663361889706131),(858,3186987),(859,3318099),(861,10551974489564368805902),(863,3481903),(865,2810191),(866,14315123807345938333762),(868,2892087),(869,1400655222267117600),(872,3547447),(873,1196099),(878,3547457),(879,14942313105852063088706),(880,9150620989091224690785),(881,1196133),(882,10604396574),(883,15052993570294320398402),(886,3383631),(888,3481935),(889,3514703),(891,3187027),(892,15436234854),(894,869297544366383261),(895,8043645194137640902689),(897,3514711),(899,16241541234),(902,11437373169657520209951),(903,16107323504),(905,10470178844),(906,1094477526137757862),(908,10551893412126692425745),(909,2941263),(910,31435871654542306642878486),(918,16644194424),(921,7084261359569871495198),(922,15704670314),(925,7896026205551489368087),(926,1819518576525467666),(927,15705358563),(929,1697910392007360544),(930,136355885326525),(931,8855495625550851309714),(933,4316799350066922192914),(934,986388934446801043),(935,837771247530205330),(936,569520428081687583222958457026),(940,122408203798455938494070850),(941,534854176828936409132123234440),(947,131955220938849),(950,66195772885280314972971041),(953,131956429406352),(960,10201743384),(961,8412710713539151020189),(968,963870386016215063),(980,222109000089699),(1000,1728691),(1001,74962366969657562588635290),(1019,1040450275608510671),(1021,12215009334),(1023,12483444794),(1025,12886097984),(1027,8929215044004330766538),(1028,1080993118353596618),(1029,2454431560583041301546289728946210),(1031,13825622094),(1032,14362493014),(1033,14630928474),(1034,15033581664),(1035,1035943925054292115),(1036,1053945129088696474),(1037,1053958323832209555),(1039,282270278373146871828672757766),(1041,119861063303371),(1043,136355885252797),(1044,133605831188693),(1046,98967590600828),(1048,1094493471136465043),(1051,8929282601297611768013),(1052,1058472370632253645),(1053,8560329705972183711912),(1055,1085496717980852429),(1056,1121523315976560841),(1057,4929207435329698817189611755372738),(1058,15053020595190619529226),(1059,1117015867454570701),(1060,11806479192865622130720),(1062,1094495670428213395),(1063,851282596369686674),(1069,1008885483583037465),(1084,8265105217604838694970),(1090,15704998013),(1118,133605831123122),(1121,23879015370781403396653070),(1143,1753174),(1144,133605830647955),(1145,8966153550553756844182),(1147,6752224489640446550161),(1154,1917146),(1159,1008905284121591904),(1167,927847636714397726),(1173,9150675030637351862389),(1182,16242262202),(1184,1917114),(1191,1094495120471548102),(1192,1117005965339533409),(1193,1117024664017289336),(1194,11142049619144025038865),(1195,3383655),(1196,2629919),(1197,1445673074652561430),(1198,2548015),(1199,1616818107568144398),(1200,9150621011627119288416),(1201,9150621011629736509529),(1202,19647258394225192691089440),(1203,8634112174271495790734),(1204,86441553801713007995387935),(1205,103366643605651),(1206,113813010899089),(1207,2941215),(1208,1292568830941724704),(1209,837771247731761298),(1210,3449209),(1211,299615645461891771489036132384),(1212,1445722008624889912),(1213,36574175493949131160223792),(1214,1094503917638443206),(1215,8412692696941886718105),(1216,3383599),(1217,3088671),(1218,26599578134303431016497166),(1219,614087780985286182034942124206),(1220,2892063),(1221,1589788262728384526),(1222,136354073100408),(1223,702641812728717345),(1224,4464580488031405129753),(1225,96718234826095207838384153),(1226,36573843430029008950460454),(1227,36574286196931022469922886),(1228,842261101920067731),(1229,1053962173465329862),(1230,131956026589296),(1231,11437445227251558137903),(1232,3481959),(1233,1058466873409683663),(1234,129207314800711),(1235,127008023109834),(1236,74962256293719262832951494),(1237,1094495670428688586),(1238,1094475876802961555),(1239,73450766883216111613165715),(1240,129206509478030),(1241,3547423),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,8080538696029223788577),(1245,1094477526137757846),(1246,1094478076094898346),(1247,11806425149669892284448),(1248,1292558934397468686),(1249,13892698183),(1250,1094478076094701715),(1251,8670739917045080899614),(1252,113812742332561),(1253,13892116495),(1254,123159932829755),(1255,133053793386560),(1256,108205613165563492789141574),(1257,15705260218),(1258,990912328638914707),(1259,1040440377856114857),(1260,1008911880251637793),(1261,133603683426483),(1262,1013397337400287374),(1263,11437526296992653131814),(1264,869295894763380881),(1265,1445681871819456526),(1266,136355885252793),(1267,810742502202245148),(1268,7490080713748104462364),(1269,1044962122311065775),(1270,19647258394216945615552526),(1271,968361891486441614),(1272,8855328968171892514870),(1273,3514721),(1274,2892097),(1275,86322065391674),(1276,1786042),(1277,1196156),(1278,1445681871819423758),(1279,878304192523108507),(1280,954875284611940498),(1281,581901340074542263977404547243),(1282,14765744323),(1283,3383607),(1284,36574286084320138514333728),(1285,2629943),(1286,19647073926779507122053142),(1287,2810167),(1288,1292563883072208918),(1289,3449175),(1290,2810143),(1291,26599578080272879938953242),(1292,3383639),(1293,3088727),(1294,2547999),(1295,1292563332980850710),(1296,963870386419884183),(1297,1891538234929102862),(1298,1040432131183337622),(1299,4612122915974116933661),(1300,2892119),(1301,133606032556210),(1302,16309330098),(1303,1589806406616612896),(1304,8929061888074042581025),(1305,13825065019),(1306,102815008776282),(1307,1058448728581857446),(1308,14430003350),(1309,1062978718233223343),(1310,932341340804694166),(1311,11806479192865622065184),(1312,1094504467595583658),(1313,19647258394225192422604814),(1314,986406526632845459),(1315,1094503917571162290),(1316,127008023109774),(1317,2744607),(1318,1085494517078286505),(1319,2941271),(1320,126458200129735),(1321,26599578080260235488075790),(1322,133056142303399),(1323,1040432130981970062),(1324,85766269542459),(1325,8855495625551522644155),(1326,1053928081825734717),(1327,15503745190),(1328,13208413754460270542886),(1329,19647110820264355939139598),(1330,1094477525197996179),(1331,121508115734677),(1332,8523418197380820164758),(1333,14508844000472858901004302),(1334,118211795427475),(1335,10604142622),(1336,842274297670213779),(1337,3481969),(1338,11437508310082001494038),(1339,129206173802669),(1340,11806208971939372072977),(1341,120410080493651),(1342,716158662750707862),(1343,968361341596418201),(1344,1116998273120780461),(1345,1695939),(1346,8486484158686758821927),(1347,564565645425489045818807885974),(1348,103366643761203),(1349,767579650770084912868771586086),(1350,1080977172481187894),(1351,1544801199621603384),(1352,102816753819802),(1353,16624574905800796888285198),(1354,2028404384168011861222355525255174),(1355,13872496542762679066649),(1356,1400686012351053880),(1357,55616786528941771532173456),(1358,9150639008432972570679),(1359,19647258394225192691040270),(1360,8265127745504016564378),(1361,1116998270905163831),(1362,8929070911221921120426),(1363,990912328639144095),(1364,1026942225236975816),(1365,13872496542762075086873),(1366,87421510336535),(1367,13208332681418425950255),(1368,14698438810),(1369,129207314800782),(1370,96718529974000387191210001),(1371,6494015114102747308174),(1372,931000429492393648415188647990),(1373,1058448728581857422),(1374,986406529451647123),(1375,950347492976967827),(1376,118211393175753),(1377,279794095952431733781381193750),(1378,19647258430258388293386262),(1379,68916704763853643288092819),(1380,990912328639144083),(1381,103915594293390),(1382,96218677321870),(1383,1058466323049865370),(1384,1080959577744744497),(1385,8855301948225745174700),(1386,711652309847171095),(1387,972895730905194646),(1388,1013428127551529110),(1389,1094495120404332698),(1390,3449191),(1391,927843788423290895),(1392,1058469622188712090),(1393,68917073748282960992985282),(1394,1058469622188753101),(1395,8412710712439907877058),(1396,1080969473349509184),(1397,118211594494102),(1398,986406526565638286),(1399,842260551761551505),(1400,8855301946026721869968),(1401,8412728726839155589314),(1402,1040450275608486035),(1403,8412728729038447247554),(1404,13872496542762007986201),(1405,102815746965555),(1406,1013431422864801934),(1407,1693488158186733624),(1408,119311374598343),(1409,113812541137055),(1410,1035947225669820618),(1411,126456253759655),(1412,1035928531555958934),(1413,8486326528306452881555),(1414,8296213655892576140887563882840074),(1415,8539496118570289373311757392994342),(1416,1094477526070509718),(1417,1094477526070542490),(1418,8486186851289478258712),(1419,123617277192009961460531234),(1420,11806479223652350337056),(1421,195614173317910347790000766993),(1422,1094498968963555482),(1423,1013412731167121555),(1424,129207314800838),(1425,124806851977367),(1426,1013430326775750810),(1427,12986944727638752886809),(1428,1400655221998616608),(1429,19647110851799450076315670),(1430,9003105606939157643476),(1431,12885426235),(1432,72846525446946367144100034),(1433,66796730598392923030765590),(1434,864778000343506977),(1435,120410617782426),(1436,10551929440923711389721),(1437,1094498968359362743),(1438,74962366929137810325889171),(1439,9150688571675958173881),(1440,16926990841650492131688462),(1441,11806479192865420607517),(1442,986391685037965471),(1443,8670992143371883397274),(1444,71032767710572707816292511),(1445,7342524800849396482188),(1446,8412728726838417309849),(1447,134702725243050),(1448,7084391984306607366177),(1449,1292568831210225696),(1450,1040449725517127830),(1451,1013413832088191132),(1452,113810124972103),(1453,788217356233130129),(1454,932332544308986001),(1455,1099011914909311159),(1456,932347937874485393),(1457,986376289995956366),(1458,842273746773524627),(1459,601710194387062244390360170690),(1460,26296202859679909463449626),(1461,134706416558269),(1462,8966198612941531087050),(1463,1085494518957400233),(1464,126455716888743),(1465,8966176069101918019757),(1466,129204025581643),(1467,8929066404872709161106),(1468,1540347076943732806),(1469,1117026313418997970),(1470,1094498968963309715),(1471,4612122915974116999197),(1472,36573843362462369485094944),(1473,10551785325185745502233),(1474,1080993118353457354),(1475,1013430876934185105),(1476,118761685827607),(1477,12886425664),(1478,69521204589670402503540930),(1479,8486331036855090659496),(1480,864777999672418337),(1481,1094481374629675162),(1482,10551929453568162258970),(1483,12618009843415447429145),(1484,118211594469399),(1485,2434166482744992868098160277864488),(1486,2515308503280075497729613917339700),(1487,13208413754460270772294),(1488,2271889873848535090615370251567138),(1489,542278793642921171429886263318),(1490,7121222423158084190348),(1491,116010826260627),(1492,70126220951341723301773506),(1493,8966135536155247419546),(1494,581901340111435754874072531138),(1495,8670960626971927077021),(1496,1094478076094898330),(1497,1080992019110232231),(1498,1058466873409683661),(1499,1121529911972421813),(1500,53199119357155448965939336),(1501,1040449725315375251),(1502,534850550051423518200377278608),(1503,1013428124329910414),(1504,8855495625552529318092),(1505,10552235715936553009183),(1506,931039717331005828323848421448),(1507,972895731106177177),(1508,11806353092076122865689),(1509,8966203116541158547657),(1510,2908499),(1511,824258249557745814),(1512,74962366992199753001500882),(1513,1094504467595583690),(1514,73450729886136926427529384),(1515,1085496717980950733),(1516,106664977424530),(1517,1445708812874612768),(1518,117269494144196338226946082),(1519,13097638680886774136866),(1520,127008761258150),(1521,129206509478086),(1522,932332544577454225),(1523,73148867582310617599099087),(1524,118210788769881),(1525,13872496542763753201720),(1526,1058466323519676623),(1527,1040451924875927757),(1528,1058470170803519662),(1529,1117026310801514642),(1530,8296213655892576140887563882962958),(1531,8412701696994047139994),(1532,127007486197961),(1533,1058472920723677391),(1534,10551929453568162258958),(1535,12483543070),(1536,13893156879),(1537,932325396946477086),(1538,1094493471136735379),(1539,1121529913046376658),(1540,1121529913046393045),(1541,1094495119531794579),(1542,74962256293719262833090758),(1543,1094481374696923290),(1544,824246703410593939),(1545,58337349238422802915295372),(1546,1089995918286594247),(1547,11437373169657520111641),(1548,8966104026902922125513),(1549,972895731106570441),(1550,16926990841650492131713038),(1551,1117024664621359281),(1552,614091710584585833374241325254),(1553,9150688574425945243852),(1554,14161338519),(1555,932356735510749238),(1556,87421443301430),(1557,1013428126947156118),(1558,73450914497707145518530719),(1559,8412728729037172129949),(1560,1058459725644292241),(1561,12214689846),(1562,12214755382),(1563,1116992773347090489),(1564,986403780672577695),(1565,12214558774),(1566,14631223350),(1567,102816485294234),(1568,819754099772031030),(1569,1013430326238896275),(1570,102266796220470),(1571,1080987068085690422),(1572,123707272855606),(1573,986394433816969373),(1574,1094503917571219669),(1575,132503365746742),(1576,1058449279075868826),(1577,1035927981598785678),(1578,120960977551507),(1579,1044962122311000233),(1580,1013412731167154318),(1581,1932165742687092768),(1582,1094478076094881962),(1583,8670987648019868508330),(1584,8670987648019868377263),(1585,1094478076094660755),(1586,7121294492848293650486),(1587,8966135553747701907510),(1588,1121529913046163637),(1589,1040428282691272873),(1590,103366643761299),(1591,100065961238582),(1592,869296444452053046),(1593,67707852753721205614714937),(1594,711654512695975969),(1595,932356185218334864),(1596,69823878784448976383066262),(1597,136355885252777),(1598,131953878376527),(1599,972895730301157543),(1600,571996609764109550677930729494),(1601,13020586135),(1602,864795044317855900),(1603,864795044317896860),(1604,8966135548799832473746),(1605,1035946125889749142),(1606,8486488680436113522835),(1607,8634062628074900676755),(1608,1094498968963571890),(1609,73450582456316567458594962),(1610,16616688737389691836617105506075492358),(1611,1040432681274695830),(1612,106664373141646),(1613,981902926938300506),(1614,1040455772025569454),(1615,968376734960574611),(1616,106664104779927),(1617,1094502817254269082),(1618,716155913769762840),(1619,1040455773166624934),(1620,1612398074918617126),(1621,69823878766432928203858114),(1622,8523413693780991590574),(1623,1058470171944542378),(1624,8338914723445974646890),(1625,11031603344631304355874),(1626,8855495625550381531290),(1627,1040450275608436886),(1628,57128054056024804384047118),(1629,986404327542382734),(1630,8855495625552529318035),(1631,106664977424550),(1632,1089992620221554834),(1633,8486511180284925698087),(1634,134156727279763),(1635,121509928083598),(1636,126458401571015),(1637,74051170959814380025741344),(1638,1080977173152276544),(1639,1080987069697228864),(1640,1008911877231206464),(1641,69521499588903459315114023),(1642,12617969311018801094687),(1643,8264843975289668640829),(1644,1026919683100868776),(1645,1117015867252736089),(1646,1008919576832778270),(1647,842261101920100502),(1648,1080987069697146934),(1649,1080990368231374945),(1650,12987070831177165439005),(1651,160949132097932079029763121166),(1652,1085496717980573866),(1653,1080987069696950302),(1654,26296202859679909463449614),(1655,1008912431953723422),(1656,1080977170870575134),(1657,981886981669904411),(1658,7600923311624432263215),(1659,7600923336362504347663),(1660,986391134678106271),(1661,986376289995923603),(1662,873795096478564498),(1663,106664440488082),(1664,8412526042313250930856),(1665,837768498281513018),(1666,7158183480145401471146),(1667,465521978694990563564387024926),(1668,133055739748507),(1669,810742502202261534),(1670,864790096045736000),(1671,1117026313418776754),(1672,842260551761551502),(1673,1008919579114733632),(1674,36574286124867380446691360),(1675,8966135556498762973388),(1676,986399381686542483),(1677,1040455773099507878),(1678,7896134288640320413774),(1679,127007083249801),(1680,1094503917571063974),(1681,8486466157489234174016),(1682,1094503917638443174),(1683,102816753819818),(1684,101716571013289),(1685,995415378779332754),(1686,842269349196808334),(1687,1080949682140356636),(1688,1008893738108059706),(1689,136355549806775),(1690,131955220955153),(1691,1080983763846643791),(1692,1080983771161567322),(1693,9150287705671201398812),(1694,9150566928848098377817),(1695,968361891486474387),(1696,8966153565948462940307),(1697,788217355763310608),(1698,1053962723422486682),(1699,6936818038314403881103),(1700,986391685037899935),(1701,581900735537868003864680611994),(1702,7600842272125008134288),(1703,15503441950),(1704,1089950282312196193),(1705,7158183480144327598234),(1706,7600878270131204579382),(1707,927825095786635288),(1708,6494015110253986848910),(1709,64684246684888853013266578),(1710,1058470170803527855),(1711,121510666248348),(1712,65289927304997658451706002),(1713,792729752289034270),(1714,8892141388779454971934),(1715,118761685475475),(1716,1085496717980590253),(1717,1013431425616298014),(1718,127004197232670),(1719,13577348635934797389872),(1720,111225640025577860217970735),(1721,65289410570967669760229521),(1722,65289410719586457463455889),(1723,8929260062406337749146),(1724,990912328639144093),(1725,981871586695684126),(1726,1094503917571219657),(1727,8929233021562488823895),(1728,4464634531228745654297),(1729,1094503367748239538),(1731,14631026718),(1732,614090803558139179633424580776),(1733,5030631863957386563715866889134251),(1734,1058472916629209118),(1735,128104850071694),(1736,932341340804628622),(1737,113262784815201),(1738,788221754682261582),(1739,1008921775722152029),(1740,109412682432649),(1741,7121262966551994310710),(1742,65288783476248604570755208),(1743,7600878300365559554063),(1744,8707921672962785788108),(1745,133055538266176),(1746,9150593986187708530825),(1747,128657693171867),(1748,1008893188419584033),(1749,1117026313418735794),(1750,1058466322848276625),(1751,120406858768467),(1752,73450914556265487358607560),(1753,113259362353249),(1754,871584748658485019619367772192),(1755,6826088033726422458510),(1756,8965982411568625025088),(1757,108202698242195238399959087),(1758,8671001163217602461900),(1759,1035941172315086919),(1760,103916131229846),(1761,824246703410618515),(1762,1094475325906272403),(1763,1094475325906346131),(1764,7084252339176946802713),(1765,9150666051479267508390),(1766,128104380104841),(1767,1035951073422876774),(1768,106113476067358),(1769,463043377573595008880301309966),(1770,1117019159747502185),(1771,824246703410593945),(1772,1013406134097330321),(1773,1080993118353195178),(1774,68915929865478614002499726),(1775,8412526041763293757582),(1776,1116991675178483832),(1777,136902083346496),(1778,981871590655615127),(1779,1058442681200779430),(1780,68915893012529460567990440),(1781,968375087236792473),(1782,9150679559526753444023),(1783,873801694353744026),(1784,74962366987671961165291689),(1785,68917073748281861346967709),(1786,1089984369185931377),(1787,113259362353265),(1788,124806650757288),(1789,8412557571359201657000),(1790,1026919682631073959),(1791,990912327162749075),(1793,8670843516337842946223),(1794,8855495604659660652719),(1795,1099011914909573335),(1796,123615100178952994481725446),(1797,990912328102273181),(1798,1085463728873414798),(1799,68915671624569631903293594),(1800,12483493912),(1801,842270998262898835),(1802,8412710711340798935190),(1803,66800641758581733673123996),(1804,68613513974664914764382374),(1805,1080993118353236138),(1806,100615582834718),(1807,1040432681274720431),(1808,69823878640316744065187990),(1809,13208413754460270772262),(1810,133051511185438),(1811,1040437628540108969),(1812,66195846802871445708161179),(1813,8486430102296889712670),(1814,8671005662968670707912),(1815,8671010152272834715817),(1816,11437499272096421175318),(1817,8375664084311025746090),(1818,19647258430254539801411598),(1819,810742502202212376),(1820,1053941280395296874),(1821,846779546028318867),(1822,564566551012904980684949651611),(1823,102815008776220),(1824,14362239062),(1825,927840490828922958),(1826,8486430115490425069607),(1827,1785915),(1828,8929151952371149299727),(1829,601707776203323071159241900200),(1830,1089970077414260850),(1831,702645114417979425),(1832,7896044219949998620695),(1833,255032272593907155633241767950),(1834,9150620988537844391975),(1835,8966144560948835467414),(1836,1094502817254269129),(1837,102816485187731),(1838,12322780866295170981919),(1839,100949106358957323512569887),(1840,11437373169657520111647),(1841,1835104),(1842,15705309280),(1843,15034171488),(1844,8966176086144348250259),(1845,1094498966815842487),(1846,131953878761569),(1847,9150679554580494622898),(1848,11806425149670160719904),(1849,26296534901072137126412313),(1850,1085496717511073962),(1851,873804443132616861),(1852,129207784317098),(1853,1099011912090706067),(1854,968380583989420183),(1855,8265069139324829949967),(1856,23878056036510077672480790),(1858,8486213926217247629345),(1859,119859652853819),(1860,16644989123),(1861,1099011913835569335),(1862,972895731106341011),(1863,118761685672083),(1864,1085463728873529489),(1865,10551749296938616569873),(1867,1085494518957334697),(1868,11806461196059701379097),(1869,8670992152169519866010),(1870,1094498968963342483),(1871,747805852612901954708832616486),(1872,1035941176475836487),(1873,1080993118353195051),(1874,8966067982160903987351),(1875,124808999657623),(1876,87421711753363),(1877,74962256293718159898493070),(1878,119859653853248),(1879,8301908634863651774621),(1880,129207314800655),(1881,720663362091032723),(1882,7600923336364719194145),(1883,8670811985642087702675),(1884,1094495670428459155),(1885,16643981371),(1886,788217906391629969),(1887,1058466873409659027),(1888,1099011914439475347),(1889,1292559484488859662),(1890,1085496716705767594),(1891,1094495670428672154),(1892,1058466322848276639),(1893,8966135553199758000274),(1894,11437733493362508881970),(1895,8966176092743230144678),(1896,15237276345301798739990),(1897,8670987648569691291822),(1898,1062978718233125037),(1899,129206173704365),(1900,113813010768017),(1901,103916131229862),(1902,65288746582760457151651976),(1903,119859653353536),(1904,14631305280),(1905,9150404801458388541468),(1906,1982682),(1907,6973711533059362496566),(1908,7896044216647773003834),(1909,7084391996402779259034),(1910,14206428078128464511811598),(1911,96768164479022),(1912,1090003058870198351),(1913,16644522104),(1914,108202661326189092844003375),(1915,14955417426364607916704153666395979791),(1916,1089984369185931361),(1917,1121523314097201318),(1918,26296534923593984359268377),(1919,788225053955334286),(1920,842269349196734606),(1921,113258020085857),(1922,131955220775009),(1923,10551893420373096783894),(1924,86441406191725022686732313),(1925,824254950418817166),(1926,8892357563211104788625),(1927,15369650290),(1928,128657491869774),(1929,9150404794861318774800),(1930,133057014005867),(1931,16242311280),(1932,14631256210),(1933,1080949679992610877),(1934,8412557569709464420506),(1935,299601136580997818180438376462),(1936,100616455241785),(1937,6491118844266153468700924303376398),(1938,15571148995),(1939,11843201539279130247199),(1940,240186664156269352916145717279),(1941,37783396393906147640672288),(1942,96722920708922994317451296),(1943,986401580642426958),(1944,55919313131750608111542412),(1945,810742502202146832),(1946,8707655931444491026493),(1947,13825368142),(1948,16107651184),(1949,66498483964537087903039633),(1950,1094492919233421465),(1951,1008909131405549664),(1952,702640713217089569),(1953,1090003065044353121),(1954,1080966171660509242),(1955,55616380669045303061651592),(1956,16108044400),(1957,113643491624268673533354039),(1958,1094478076094881946),(1959,16107913328),(1960,6973711525362110013470),(1961,9150512902143969075257),(1962,8929282601847367581901),(1963,1080977172749623354),(1964,1080962878159519856),(1965,4462605538907061055616509398958228),(1967,1089984367172657249),(1968,131956429406354),(1969,65288783422209257534333078),(1970,8486367051903113371681),(1971,105565599457344),(1972,105565599539264),(1973,1026919682966642856),(1974,6862891410292029530143),(1975,931005871798895159290219675704),(1976,136355146842232),(1977,128655343992862),(1978,7600896314764337471503),(1979,73450656238788712510881960),(1981,128655344189494),(1982,15704768542),(1984,10551974491763392094230),(1985,102266662387880),(1986,16241279035),(1987,1982523),(1988,1982650),(1989,14630912016),(1990,126458467950694),(1991,1008893188419747873),(1992,106113073545240),(1993,119856432029793),(1994,16242131130),(1995,864774697848676383),(1996,711652310518341665),(1997,3579078225696647274521),(1998,981883686357368922),(1999,16242180192),(2000,711654513232846881),(2001,16644980856),(2002,8855473044873370263623),(2003,98967590600819),(2004,9150422813660022513722),(2005,1094503917571096749),(2006,1116976278793887833),(2008,73451099037210425460940954),(2009,131955221282913),(2010,127008962789574),(2011,1080949679992873053),(2012,711652313672720417),(2013,12483428368),(2014,7121285486749087408281),(2015,136354072600696),(2016,73147133381172415805235314),(2017,12953026672),(2018,113262650687585),(2019,12618505269611430862870),(2020,255042247670909137507758366745),(2021,9150679538086075359385),(2022,133051108532248),(2023,128653062021144),(2024,15033909344),(2025,1099011915513651410),(2026,1196147),(2028,14630928509),(2029,986394431937814670),(2030,8671005662962629926983),(2031,873798944500736151),(2032,133053457621147),(2033,986394433817034909),(2034,12953510062),(2036,119859250855952),(2037,134156727894211),(2038,15033327712),(2039,123159932985440),(2040,9150454359204419666040),(2041,8929093430319905046642),(2042,7121271974300937879709),(2043,8855504637700055998634),(2044,8634040080387332194393),(2045,8670811988390934077609),(2046,106665178751155),(2047,945838393240854617),(2049,1008923972597653593),(2050,127005942538415),(2051,1089992070801211506),(2052,16107069552),(2053,16643981427),(2054,8264843959342521901081),(2055,40380067307745012927016967075641491650),(2056,460569009612024922585177374778),(2057,1008889886998650904),(2058,136351925076083),(2059,9150593984536695742522),(2060,7121289990348245041297),(2061,7896053243092575387799),(2062,56825306493165181198278796),(2063,8412557569709665771688),(2064,842273747041992851),(2065,8670811988390866796691),(2066,873801143993712786),(2067,7416311777693990502540),(2068,7637776301465502171283),(2069,16644784248),(2070,16644915320),(2071,1116995522596659320),(2073,8670987630975894544538),(2074,136355750887570),(2075,1196123),(2077,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576201,get4 s2576201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d043d881b70ec1 0x4dc0cb805b0a23 0xf5e0cd83d7014a 0x1bfa6c2c05f1c19) (w 0xce404e84a307ae 0x1f4c6bb43d78dc2 0x2747b344a38dc2 0x128c518809d114a)) (q (w 0x27419c83d71372 0x125417880b08947 0x2e4407180b90946 0xf5c4dc8b3506ae) (w 0x2cd43b6809d0672 0x27419c83d71372 0x1e3a1ebd02b0673 0x66c2b144a3834e))) (q (q (w 0xa8c122901e8dc3 0x1846c846ff8542 0x1d0432f83c28edb 0x1c844ab86dd0e5e) (w 0x26e64ab8b9e8fa7 0x28c61f483e509a1 0x2f6419e80e706e9 0x81410081f503f2)) (q (w 0x32360788c8c9aef 0x36464df82b113f9 0x329a606cfb51819 0x103457a8c7f03f6) (w 0x329e2488ac895eb 0x265a700c2b10bc5 0x2b5439d4e0d8806 0x2b5627e8a308e77)))) (q (q (q (w 0x20a45bd8aa91011 0x3a560a38d529d07 0x1d527aec1b50ea5 0x20c27b3c1b10376) (w 0x3d743bd4f7981de 0x1d1e10187469ebb 0x3dfe0fa82011b95 0x1d1a7d7c49513a9)) (q (w 0x9f401f474783f6 0x3a7dac07f010a 0x28c46554fd78376 0x50c3874cab929e) (w 0x119e21f84669fcf 0xfac1f4800d1911 0x15e42be85c4a003 0x3d767b38f5ca03f))) (q (q (w 0x214a7b3caa310a5 0x1f6467b889f1ca6 0x6ac0d087549ca7 0x1f8c32787eca063) (w 0x40f60248778a073 0xadc06583471635 0x77c43887870ebe 0x7860cd81e103b6)) (q (w 0x246a58dc41109b1 0x216c3f2503f9b66 0x237242dcfb90f2a 0x6bc4504eb59d6a) (w 0x6bc44b4fb99226 0x22640d38794a083 0x410682087e2a087 0x1eea822c46f128d))))) (q (q (q (q (w 0x1f62823c7e30342 0x6763d88789033a 0x21a824c1a70ef5 0x3202825c01d059e) (w 0x69c4484c81869a 0x114c4148550a09b 0x36f2414cb670ad2 0xfdc2a54dbd8af2)) (q (w 0x6ec3b5504f87ea 0x205224bc4970f2a 0x410447f5051837e 0x15a42298d16a0a7) (w 0x15e46d54b6796ce 0x29c3a74d178422 0x4156237891a8e9f 0x23fa824c1a12091))) (q (q (w 0x3ca69bc6631a6e 0x12c00750579b86 0x3f167e2891aa0b3 0x15e4105857b1075) (w 0x1ef40d087e4a0b7 0xa8282ecb351132 0x28440c1505f8592 0x2e40728118a0c3)) (q (w 0x419615883c2a0c7 0xd7e24b835f1131 0x102e2b4840b1939 0x25ce17a89731b39) (w 0x152a833cc370791 0xfc41f98e8915aa 0x1c4c0d8878095ab 0x1df40d887a6a0d3)))) (q (q (q (w 0x41a664f9068a0d7 0x6760ce904920d5 0x1d42835c55f0a99 0x7dc2e44751895e) (w 0x94c2fe506d993e 0x1724095805920df 0x22a4158906d1ad6 0x19147a788ed0f9a)) (q (w 0x27e451d803b0cd2 0x1d442a88453089a 0x357c2a689051052 0x6844545071a0d6) (w 0x19146b590738f9a 0x27e4835907120da 0x1d442a88453089a 0x15346af89051052))) (q (q (w 0x3a451a81929ad7 0x6840d887e30f26 0x7941aa8792a0d7 0x11cc32a87690c56) (w 0x1b644ba8a731ade 0x16640cd8e710dae 0x12cc3c947698562 0xcfc1a4835510ba)) (q (w 0x1954314862b09ba 0x1b644ba8a731ade 0x1da48358e710dae 0x113451d803b0562) (w 0x241c2a8859908a6 0x20a433487511206 0x1eec44b83a7120a 0x236c486887b1216)))))) (q (q (q (q (q (w 0x15346af8e471ad6 0x21a201dc54d0cda 0x1d72259c79f068e 0xea3a8c76f0436) (w 0x358201dc54d0cca 0x4f467f454d9d1a 0x1dbe4ed88188ed3 0x26f45d8813d03ed)) (q (w 0x33fe09c8a7e9053 0x4826b5c13d03f5 0x88c77d4d6f803a 0x4f40fb838e9d1b) (w 0x264a607cc0f13b6 0x1e3c0df8bdb97b6 0x237444988e710b2 0x20a40b190249df7))) (q (q (w 0x12d45c6506b85de 0x4e45c9506d895e 0xa941cb8d04a0e3 0x840905075878a) (w 0x38cc83585ff0a9a 0x32d453283951bf2 0x58c1d7816f0762 0x10042af9071181e)) (q (w 0x15243348dbd15e6 0x241412f803b0a8e 0x114c2268a3a82c7 0x5bc836854a82df) (w 0x24140b1904f16ce 0x102c7414a3b93f2 0x2c3a6dec56920b6 0x3abc3fa4b0f8692)))) (q (q (q (w 0xf0c148839700b2 0xd2458786d70d7a 0x25346ea82b10436 0x23b4454893910de) (w 0x27e404586451e9e 0x241451d86691b7a 0x2fca6dec66d0076 0x345c6f98eaf980a)) (q (w 0x27e401d8dbd05de 0x2e3424990349b7b 0x3c7c16c8688971b 0x1640d7905b8526) (w 0x2e342868cff0fea 0x21bc4a6821b0692 0x23b445489391236 0x11342e482530c8a))) (q (q (w 0xec836854b08a6 0x28ec045904f13f2 0x19ac4828dbd16ce 0x415682a88ec971b) (w 0x2e34835c6451e9e 0x2d9c4c34b8d9b7a 0x12ec7454987920a 0x3f944c35071895e)) (q (w 0x27e451d8dbd171a 0x21a25c6c6651477 0x41aa6dec9330436 0x28ee5c68a3b0cc6) (w 0x1cc41e1865b06c1 0xac42cc8b0f0dae 0x20f448389030436 0x30bc0b186690816))))) (q (q (q (q (w 0x21ec48089050076 0x225c1a4890d1c8e 0x58e51d890b10ba 0x33fc64d850d1635) (w 0x16482d4361a0da 0x86c1b087e32082 0x5bc2e4883d04a6 0x41b42a58453089a)) (q (w 0x413c5b388ff1206 0xec44b834902c6 0x391c43d88db120a 0x58e51d890b10ba) (w 0x86c02c895f0b09 0x5bc2e4883d04a6 0x15942a58453089a 0x1f8c481906d0b32))) (q (q (w 0x413c5b389071d06 0x58c336866b1cee 0x2404482803b1216 0x2174723887b11b6) (w 0xd8633281639476 0x102e2378663120d 0x28ec46d83611a6d 0x3014409416382c6)) (q (w 0x261a1b0c9011be6 0x5bc46d88ff0816 0x41c401d83610a96 0x2414723887b02c6) (w 0x5bc41e822b1476 0x41c41b088ff0a96 0x241451d887b02c6 0x5ca01dce470076)))) (q (q (q (w 0x28447834163820e 0x1e9c0da875682df 0xd8683a83c88457 0x102e48c81af0fe5) (w 0x143642f81af0fa9 0xea2a5c9591ce1 0x40c4115403b95aa 0xcf407881f68457)) (q (w 0x20f633289168e63 0x3faa43dc29f0115 0x1cec3ea490187d6 0x86c549473b8f22) (w 0x2cb430c8e4a92bf 0x20c607288308c33 0x3a024c3ca150991 0x38f478e4a118436))) (q (q (w 0x2b5602481869477 0x250a58dc46f122d 0x13c43734b678cc6 0x96c2b744ef89de) (w 0x13c615d829d1a36 0x2e366fa86691285 0x383a69bc9590309 0x3b0c0c34df38282)) (q (w 0x392e33189489c8f 0xb400b82331929 0x614148828f0122 0xc0c4d98687030e) (w 0x5c016867c992b 0x614148828f0122 0x16434e89811e0e 0x16ac1b182509d07))))))) (q (q (q (q (q (q (w 0x205c6454ec3844a 0x3f9619f8b7e9e3b 0x3fae09c81c50325 0xf1a2d1c23b0b45) (w 0x325636e83c9192a 0x31c080808d0305 0x1b743438f22811b 0x3c8e09b8706818f)) (q (w 0x58403f50418326 0x410682087c8a0b7 0x66c0d787f10372 0x41b60708706a0d7) (w 0x6fc3f887a120d6 0x19ac778506b835e 0x2945f28ef191d2 0x1e840de87750e0e))) (q (q (w 0x41c683588a520da 0x1e827c2cf851111 0x41c43e481b320da 0x27841678e4ca0e3) (w 0x41408380bd00fa 0x41d61b48e4c80fb 0x41d283bc4651ebd 0x294383507586da)) (q (w 0xecc6ac8e4ca0f3 0x3566019907507b2 0x12d4200842320ed 0x2f41d98d9d0936) (w 0xb3c03d89431c9a 0xd483a8d5905a6 0x1f2446789290066 0x393416786a69ab3)))) (q (q (q (w 0x1f40b983b50766 0x3e1203ec7c91ab2 0x304a353d075071a 0x1d41678e4d017a) (w 0x58c4f046a78d4e 0x1f43538033076a 0x1e843ba87c920f2 0x1fc40d481ad0346)) (q (w 0x41ac452819b20e2 0x2784798817280fb 0x58e1658033076a 0x58c05e904b1c99) (w 0x5cc00e8fc08d4f 0x58c83a86a7022e 0x304e80c8e4c8d4f 0x5ae83a80bd02d6))) (q (q (w 0x7403d8ff51c99 0x41d4353816b022e 0x68c3ba87c902c6 0x66c0c987f1035a) (w 0x58e03e906b114a 0x5641ec807b022d 0x118c7af415f82be 0xf640bd80790c6e)) (q (w 0x7400f8e4d0766 0x250c49481170236 0x304a0b5d0750cd6 0x57c0b5815b017a) (w 0x1e0c772415ba0ea 0x3cc40bd8087003e 0xb2c01983b513c2 0x1f24467892902b6))))) (q (q (q (q (w 0x66c0d681a30eea 0x58c03e906b114a 0x1dd402e8ef082b7 0x65c79187c9036e) (w 0x66c0b1815b0fe2 0x56e03e906b114a 0x6a40d990410fe1 0x66c03e815b0f42)) (q (w 0x56e0b8808680fb 0x1f40afc66d122d 0x50c0a28f9482c7 0x66c83687070326) (w 0x1f242a08ee482d7 0x245c0b587f10342 0x5ae0b188a500fa 0x6de32488371dc9))) (q (q (w 0x158c353c4ff169a 0x233c494816b0336 0x21a0b5c07d122e 0x1c1a41bc1750222) (w 0x3fac2a08d790152 0x69c3f88f891dca 0x6c43e481bb0eea 0x58c452816b0f42)) (q (w 0x9a03ec07d122e 0xe9c73841638856 0x278628d880882d7 0x1562609c1cd0325) (w 0x29542324d5989e6 0x97c02f82a30b8e 0x1a843408e609de3 0x3cc62118b209e47)))) (q (q (q (w 0x337a159c2b312a9 0x51c29349558392 0x139c6f188a699bf 0xc6437f4de389d6) (w 0x11f444b4fc19d16 0x3fd6140808688fb 0x3512709c2ed1c25 0x119280cc1490152)) (q (w 0xce445350418536 0x41ae12f8c52a097 0xcda838cbb71dd5 0x89c2ca507586ca) (w 0x171c2e98cb4a0ef 0x41ee0778802a0f3 0x131a83ec9870311 0x9ec7fa507f941e))) (q (q (w 0x42066938aa49feb 0x214a841c1930e75 0x3d9a842c78901a2 0x69c7844f67986e) (w 0x27ae4f5808aa10f 0x2ea2458ca311161 0x69c5064ba99e4a 0x3e3449c50898196)) (q (w 0xd8612f83609f1b 0x3bfa7a9cf531125 0x69c59c4eff84b6 0x423602c8188a117) (w 0x15622a4c5491e75 0x25c40c24f3b8a62 0x1a8434e85e092e3 0x82410682d48bc3)))))) (q (q (q (q (q (w 0xeac15c8d04a11f 0x1644f142b984b2 0x374a4f1c2b1137e 0xe5c0208ac505b2) (w 0x64c6a98195018a 0x354e116829c9a0b 0xbda848c2b12111 0xbfc33c5093815e)) (q (w 0x8e611c8ba0a12b 0x2eba5d0c2d91d99 0x98c1c74baf8f06 0x33f40a180649d9b) (w 0xebc6805097853e 0x6b43ea4d018762 0x426e0c387d4a133 0x1b9a84ecb9f113d))) (q (q (w 0x21b2271c4df09c6 0xc2454a4ab99572 0x40411b801104de 0x61c08183c9011a) (w 0x11942118636846f 0xc5419b426f88c6 0x8844928dfb1eb2 0x6140208aca8613)) (q (w 0xcfc5a186d50d3a 0x3f9c3f781a1066e 0x228c4a38123070e 0xc241d887c70756) (w 0x2a545898f16952b 0x37ba184c30904ea 0x3d3a184c3091196 0xc26184870f0292)))) (q (q (q (w 0xa74694827b1eb1 0x199c04e4a95862a 0x3c5e176870e813b 0x3f9e1ac83631eb1) (w 0xc261848f170679 0x1c3a11bc2370789 0x2d4a78bc30901da 0x1cc480d8187072e)) (q (w 0x232c37f8d290082 0x69c19f80c5124a 0x228c3cf8f170fde 0xc24198832f06ba) (w 0x406a37fcfe71eb2 0xc5469387311fbe 0xcbc19888cb0dfe 0xf1237fcfe70612))) (q (q (w 0x2a541c7492592b6 0xcc419786ff04b2 0x384c387432f8612 0x1cfc59d46ff8612) (w 0x97c38a8227184a 0xc241978f1512b7 0xc2637f825f1276 0x7c6ce8a9113f1)) (q (w 0x7c01f807e865f 0xc3405846ff889a 0x320c190430d8236 0x3bc41dc830d0212) (w 0x8145368a511fa6 0xc3602f8465087e 0x24121dcd047112d 0x349c08d493b886a))))) (q (q (q (q (w 0x2a56618825f169a 0x2d4e3e281a11141 0x65c07082051bb9 0x349e5a68562832f) (w 0x21c26cec51f0866 0x2d32778c88b0692 0x409c617493b9276 0x27c54a416182c2)) (q (w 0x5840a6814f1bca 0x25b42b18da71bba 0x53e4b6893b00be 0x1fa0b0c93b12d9) (w 0x2aa425d84bd061a 0x17c37f8551007e 0xcbc617430d889a 0x11346ee85dd061a))) (q (q (w 0x25b40a781610ac6 0xb0415d82c900be 0x1bfc57b414f858a 0x10cc5a685630a82) (w 0x5840cb814e82c3 0x25b402f82c10576 0x80c10082d4829f 0x29447e98ee482c3)) (q (w 0x2aa420084bb14da 0x65e2b1844d087e 0x1fc090827d15a5 0x65c6af801f0172) (w 0x1d1c336814f08be 0x158c226843f0cd2 0x38c54041979276 0x9f6090811915a6)))) (q (q (q (w 0x9f425e80b90aa1 0x1d1c0cb846500f2 0x1994336844d087e 0x53c49d86690ac6) (w 0x9ec1c98940832f 0x423c00f875b15a6 0x19b42a0853d15ee 0x9cc5a686690ac6)) (q (w 0x65c21c84331b3a 0x2ac2944197829e 0x80c0718817067a 0x10245698a8116e2) (w 0x156c29e8af70eb6 0x9ce334908f0cca 0x7e431186030931 0x315427f850703f6))) (q (q (w 0x1e413985630a46 0x19942318461211e 0x9ce0cb814f0cd2 0x1ffc3a386510e69) (w 0x9cc2a08e0b18aa 0x9ce0cb86690cda 0x3d1c05c80a50a91 0x9fc16a8ad30402)) (q (w 0xc362b18b4d08b2 0x156c0b080b904f9 0x118c03c8075061a 0x53c33286690cda) (w 0x3bac4fc430d832e 0x156c13e8a670142 0x9f6334908f0cca 0x8f42c885691dc9)))))))) (q (q (q (q (q (q (q (w 0x116413f82d50bb2 0x13fc5a68c1f1992 0x1d40b0827d0ac6 0x1994231846100f2) (w 0x9cc0cb814f0cd2 0x6843e5414f861a 0x19b40a74161914e 0x1fc403e8bfc829f)) (q (w 0x2b3c4a0419790d6 0x3e5c44c427393f2 0x9fe158828c84fb 0x212216ac2c318d5) (w 0x24f2186ce311416 0x1202197cf951566 0x10fe26384c90942 0x116606e8a4911f1))) (q (q (w 0x11862fe837d153d 0xe0c24ccd37078d 0x128602c846106f6 0x1282291cab311d1) (w 0xdec2a545d98562 0x11861588461030a 0x17f60a4881b1a89 0x339a37fc1d71ae5)) (q (w 0x1840cb4817868e 0xa7c11e89b49037 0xd244b8493b84be 0xd2459489de927b) (w 0x28d651a8ebc94a3 0x299e1a381a71839 0x45c08d842b15cd 0x2a560688ac28857)))) (q (q (q (w 0x374c1c7812320dd 0x2b4e09e81729553 0x48c1cb854b0309 0x152e1588dd31552) (w 0x2aa62f885f51b01 0x1c72573c96b0331 0x55c82d4b298b32 0x1bac018843082af)) (q (w 0x3a0c72e846b13c6 0x278e1a383288dd7 0xf2436a86ed0dd5 0xb8419b46eb8562) (w 0x261c5fe4b7186b2 0x33ec3d2498781ba 0x1f340cd81b31b52 0xaf466c4cc99236))) (q (q (w 0xb8481d829d19cf 0x1c1c32088d685c3 0x34de17681f905de 0x1fac48881a90f35) (w 0x1f940d3827c9abf 0x1e9213ec3570f2a 0x19f427143579f9a 0x1146228803e9ae7)) (q (w 0x11f6452847d1129 0x36064518f1b078d 0x36764a382b11151 0x1f9267accf511cd) (w 0x292c72e4d7b9af6 0x191446d4a4b9e0e 0x22626eec8ed1b4f 0x97c2e34cd799ae))))) (q (q (q (q (w 0x220c32389389c63 0x27364e6887c9d07 0x289278aca831159 0x10742d14f179bca) (w 0x41d430c441d8bc6 0x15fc0548ba713ca 0x2d7c59d8ecb117a 0x2a44109457f85de)) (q (w 0x34426345a3847e 0x2d927f3c4e71f2b 0x2ac0fb501b844a 0x36ac7978baaa04f) (w 0xb8c5ec4bab85de 0x2ec43318e89062a 0xd8c6f842e39e5e 0x2ec413a82e31bf2))) (q (q (w 0xce479785691626 0x2eac475866911ba 0xec441442e38cc6 0xd8c5bf8df90f6e) (w 0x2eae04e8893067e 0x2f662b4864311c9 0x37c647682ef1b56 0x37c41068bd90afd)) (q (w 0x237447682e30672 0xb8e33188eb0cd2 0x2864745840316f1 0x390c36a860b13ae) (w 0xec41d78e991412 0xbbc19c8829072e 0x2dfc3db81bf1d12 0x1394171878f06aa)))) (q (q (q (w 0x23ac33488dd11b2 0x27444988ed0cc6 0x236c2478d7885c7 0xe5c1e5852b0a62) (w 0xd545bf87b71052 0x275e04e889309e6 0xcf45d5858d17d1 0x3cf46f580eb1b56)) (q (w 0xb8c19c89d70f1e 0xbbc46e88ed11d6 0xb8e3318e890cd2 0x39ac39f8e691f7d) (w 0x275e4a68bf3135a 0x39ac2b48643127d 0x2de64a68bf3135a 0x23bc66d84e513ae))) (q (q (w 0x2eae33184dd1d5e 0xc641ba8d1516f1 0x3a2c112833f0c16 0xcf419b8533166a) (w 0x23c46b58143015a 0x2fcc17780a50292 0x1e247cc8cca86eb 0x1c540718cc5067e)) (q (w 0xbbc1138a252052 0x15fa59acbb1072e 0x2cd440c8e690ad2 0x2ec413a82ef097e) (w 0x3c426d457f9626 0x1e8a59ac40d0926 0x2cd4477857f16f2 0x2eac3318bf306ea)))))) (q (q (q (q (q (w 0xce44eb87a28aff 0x15fe73186630afe 0xcf24ebcb3517e5 0x2de66628e7b0b46) (w 0x9d41cb8a090c16 0x2fcc1ba8b131762 0xbbc68b84f306aa 0xbbc5bc4bab837e)) (q (w 0x2de65d88b1304ea 0x1d143228eb91215 0xdd45d88b7917b3 0x25341778d1717e6) (w 0x3b7a5d5c6631756 0x2ec45bc87451d72 0x2eac4548bf306ea 0xbbc68b89d719b6))) (q (q (w 0x398c2bf80fd0cc6 0x3a2c0568b7886eb 0x1f2c7f2833693af 0xbbc5ec882912d6) (w 0x13746028cda96f3 0x345c5f989d716f2 0xce44a68e8905de 0x3f473183752096)) (q (w 0x19a417186630afe 0x3cbc6d342e3813a 0x39ac476873f0ac2 0x23b21bacb0705de) (w 0x15a42bfc8e50c86 0x17f47884b0796be 0x2de640782ef144a 0x9745b982831481)))) (q (q (q (w 0x2c1c18c8dfd16f2 0x2384198823f06ea 0x384c13a896a86eb 0x2de6709880e960f) (w 0x26b4251c4a30fbd 0xac44b2880f1fbe 0x2de4129895b0116 0x224c47388ad072e)) (q (w 0xdd419b8215013a 0x203a5d5c2e305de 0xcdc5d58bd992d6 0x28221bac2ef06ea) (w 0x182c46c81a709d6 0x3f7c4eb80f10fbe 0x224c47088ad101e 0x23ac5ec8397013a))) (q (q (w 0x390c1b183650f1e 0x2f6418a8b7904ea 0xdd45888715067e 0x23866fc8a2a86eb) (w 0xbbc58982750b46 0x119a515c315047e 0x2b2c4798a470b1a 0x8fc18c8df90bf2)) (q (w 0xfec19e8a2b0292 0x7ec4eb863513ca 0x119e17783370af2 0x361a4cdca471335) (w 0x2de636a869d030a 0x2de65bc83c51dc1 0x12dc23380410dc2 0x5240a1866f13ca))))) (q (q (q (q (w 0xe5c51587450246 0x7ec4eb8635067e 0xbbc19e83370af2 0x27941fd899a88cf) (w 0x524479858d0c6a 0x37e42338bb11c76 0x7ec4eb83190bf2 0xcf419b823f0af2)) (q (w 0xbbc19b8e6b05de 0x7ec1f48b3a88cf 0x26f44b586e183ee 0x2cec7358ea491e7) (w 0x61c7cb90429337 0xfdc31186651b0e 0xa4c36086850826 0x39a42e184630082))) (q (q (w 0x854112808b04c6 0xfac062871512b6 0x94c07680e31d4e 0xc745838df91c26) (w 0x266c2bc81fb13ae 0x280a5d5c46711e6 0x280e1f582630ad2 0xfdc501825f1209)) (q (w 0x18d43a286231d72 0x384c583831d1756 0x15e475381fb13ae 0xdd423388f31336) (w 0x2ec2171c2e3013a 0xbbc19b833d1456 0x119e4bc89be86eb 0x152a31ac3891c51)))) (q (q (q (w 0x524383497980b2 0x280e27285589337 0xcd2515c0591929 0x72c0c94bab9a6e) (w 0xcda5ecc14701d2 0x275c0fd4be992b6 0x3b345f4831916be 0x8344908649137a)) (q (w 0x3a2c24a81fa93af 0x275c18e890516be 0x3fe426249d78c92 0xe2440c48f591ea) (w 0x2c4c0a4873497d3 0x2fa6482864917d2 0x4f40a18f170e7d 0x1cd4324814911e2))) (q (q (w 0x11ec47a4bf397d2 0x1b543058a191d16 0x69c7fc83c51412 0x1cc4450893f0f3a) (w 0xd741b283630fda 0x38e47ef833f0b46 0x2c4c062825912b6 0xe5c5f48bf306ea)) (q (w 0x275c46389210c92 0x8844798b108b47 0x26f44eb82591c72 0x192247ac6490b46) (w 0x50448249d791e6 0xa4c34481a10f8a 0x27445082e300b2 0x85419f82531762))))))) (q (q (q (q (q (q (w 0x22c4de89d71622 0x1a2632485a311ea 0x1fb447ac1471209 0x19242d18bb10d12) (w 0x1a2447983368d13 0x98a2d1c6490b46 0x7ec1138e13160e 0x19246128b3b0e7e)) (q (w 0x1a263248715066e 0x1f8c44b83b91249 0x1fb670989fa8fc7 0x12b24ebc5a30c86) (w 0x238410944ad8afa 0x125424780f68afb 0x3dc7e0881881ef 0x1b5434e81870082))) (q (q (w 0x3f7c7be81a7078a 0x3a2448287a51152 0x82c1b2836306ba 0xc541c482750afa) (w 0xcc44eb88f3072e 0x168c3218649018a 0x7d207bc689067e 0x235c48283318292)) (q (w 0xdd458885a30c86 0x1cfa07bc64901ee 0xd76648848f14d2 0x22c8188ad11485) (w 0x3de07b89408afb 0x168e38289b30311 0x1a263d786510f89 0x2386167836d07b1)))) (q (q (q (w 0x1ec43ec819f0ec1 0x190c71c49d78456 0xa2435782bf1487 0x1f140d189128d5f) (w 0x5047be8da90c86 0x24140cd83911d2a 0x199c744866d1282 0x33ec1004a698c92)) (q (w 0x6cc0d1879d1efa 0x24140cd87c51226 0x33240a3902495a3 0x37e456886431b52) (w 0xea41d583ad1b56 0x19b43338e8914d2 0x29a648289410c92 0x1de40a38a351031))) (q (q (w 0x66c0d081b50fea 0x323c1004a358a1e 0x2b465b1826300c2 0x2c1e2a08eb90401) (w 0x2b447be81af1236 0xebc1d88395105a 0x22a451a87cd0282 0x25040cd864911ae)) (q (w 0x3ee251aca69120a 0x38e45688f7d160e 0x5041d783b1072a 0x24144a0819b0c92) (w 0x29a451a8643118e 0x1e7467d873495a3 0x1f140d081b11efa 0x28d432188a115a2))))) (q (q (q (q (w 0x28d653489050336 0x1cd639a864313f5 0x2382568c25d19d1 0x4dc47b48e183c6) (w 0x2c1e1688ec291ef 0x31fa2a4c1df0a91 0x7940a74be99462 0x205e0d38816829f)) (q (w 0x41a25f9ca3115e9 0x15cc11c4c7f8336 0x33260d48f9a8473 0x3c7219cc6250671) (w 0x97c83c4ccb81e2 0x250451a83909a2f 0x41cc3218b529a6f 0x2d147be8d370282))) (q (q (w 0x25045348a35120a 0x11c1578498946b 0x29a60a487348933 0x246a5a9c9051282) (w 0x26c3164d378cda 0x30cc433409b898a 0xe443a2852490cf 0x250432486051867)) (q (w 0x125439a4deb920a 0x24143248deb1be3 0xa45fe4deb96a6 0x1b5404b869d0d2a) (w 0x38ee06e83c5158a 0x206274cc0590115 0x3a32752c94116a6 0x37e42008e8d8812)))) (q (q (q (w 0x2cdc6a290710a86 0x12545648e9d176e 0x192475286670e6a 0x37ac46b892f120a) (w 0x2d4c1ca839104ea 0x37c43044deb9282 0x24146f58ea78e7e 0xa247524deb8c92)) (q (w 0xd24331893e9d4b 0xa0c2ed4eaf878a 0x1b547578f488bb7 0x61c4f6869d056e) (w 0x207c34e8b949d5f 0xd245a18ac50daa 0x31a41d7893f0f8a 0xddc32485ed05f6))) (q (q (w 0xe5c32188c501ba 0x398c23c8f4885f7 0xd2449f86630cca 0x207428783771c76) (w 0x3abc0228905118a 0xe4451a80dd072e 0x250407b886716a6 0x3d2240ecdeb0c86)) (q (w 0xd2415b893f0cc6 0x1a7436a83c5078e 0x3bac0a8881d172a 0x114021873f05f6) (w 0xe441cb88a11d5e 0x219c06e894116a6 0x37ac3218a3501ee 0x10043c18ec68087)))))) (q (q (q (q (q (w 0x88c77585930812 0x118c21982091b1e 0xc746f88604808b 0x10c0228e3905f7) (w 0x3abc020804911ca 0x3744828a350c92 0x9d41cb88c71242 0x219c5a983950722)) (q (w 0x3a94045894101ee 0x10e6f586431142 0x2d4c1c882fb1209 0x3512022c6491282) (w 0xa8439a805f092a 0x11410982230582 0x9d449089050c92 0x25045a983950722))) (q (q (w 0x10c3b88ea50116 0x19247538deb0c86 0x3a9c3244043920a 0x199c49f4045920a) (w 0x19b44898ce509ca 0x1040c3869d0e12 0x1abc02282230542 0x1a6c1d487c50426)) (q (w 0xe441ca82750086 0x190c4908ea50116 0x28d45a980dd1bd6 0x10e07b88671282) (w 0x18143338a691865 0x25043248905091e 0x12602188ef008b 0x24fc5518d151225)))) (q (q (q (w 0x13744bf84f715e6 0x149429584bb1956 0x28d40248b53166e 0x1cfc1f58a2d10ce) (w 0x123c302860b1922 0x3dc02188ef120a 0x345448d40498c92 0x13dc579894d1546)) (q (w 0x12ec65584dd12fe 0x2d4c59b85250a56 0xfac5168867146a 0x18143058c910e7e) (w 0x10c4778905091e 0x124321864901ee 0x10e02188ef008a 0x1cfc2008e8d0425))) (q (q (w 0x2cdc5db8d450976 0x2ac455386090c0a 0x9d41318649145a 0x3df40a38395168a) (w 0x37c44a089050086 0x1812022c9050c92 0x2d143248aa70e8a 0x24140218f7d1282)) (q (w 0x19244828df1008a 0x11612685928087 0x1cf2024c13b14f9 0x194443942fb8dbe) (w 0xbea39ec8c50d5f 0x139468a42fb811e 0x22d432788c68ee3 0x1cce39987d4903b))))) (q (q (q (q (w 0xd4445ac2a70471 0x244e4fa8a0291cb 0x24863ec87e5078a 0x207a49fc9cb098d) (w 0x1c341cf8029002a 0xf145fe8b951cc2 0x5636e89b30da2 0x3452145c28b1cc1)) (q (w 0xbbc4e9439f869a 0x38ac53040f781ee 0x1f843f987ef0fd6 0x272e81e87f48e1b) (w 0x160a4e9c4051495 0x21f251ac9571d42 0x40343ca45718ae2 0x35643f94a699f42))) (q (q (w 0x17746d04a7d8fca 0x1e4c065885c9547 0x2ede7ad817696a7 0x30ce3c383551115) (w 0x47408d81e30049 0x315c1248c6a83c7 0x3566780808a9957 0x18226f5c25b1aa5)) (q (w 0x207a6f8c49305e6 0x102c4534e3985fa 0x1cce39987f28817 0x1fca71dcef110a1) (w 0x188a746c7eb17d6 0x3947a34ea5896e 0x3abe4bf90629d4f 0x8847fd82450e29)))) (q (q (q (w 0x39fe73f87e49d87 0x239a763c53111d9 0x2232766c7ef00b2 0x3bc652c87af074e) (w 0x3e3410d8c3b1509 0x3b1e76388da950b 0x3b02673c2c319cd 0x10142614ec185e6)) (q (w 0x149c66085289e23 0x171425685ca9983 0x3c5e8258898895b 0x365278ec1451005) (w 0x239a6cac9b50286 0x3743f54f479f4a 0x19344674f5b90ca 0x31144374f9790ea))) (q (q (w 0x2194068879a988b 0x38527cdcf11098a 0x6d43b54fa5891e 0x144628887bd1132) (w 0x420a300c9e10c01 0x1cea4f0c0c5023e 0x59c08e8773038a 0x1324062833713c2)) (q (w 0x47623d851d0bfe 0x75c3d286471dd1 0x66c59385590ee6 0x6fc429416791de) (w 0x25ca28ecfe7164e 0x147470881210142 0x147473d87468a3b 0x1c0c08e860502ce))))))))) (q (q (q (q (q (q (q (q (w 0x160c51a871f0e12 0x398c2a986010aca 0x198c29586670cca 0x165c1fb83f507de) (w 0x3a84741842d0852 0x23bc21289411642 0x16b44fc8f891cb2 0x59e2ab84c6823b)) (q (w 0x21fa212ca7b0991 0x472214c92d0c8e 0x6fc597411d8c62 0x21da28ece110ae2) (w 0x41147e845579466 0x16b43238f448b5b 0x16b62ab86631fa2 0x17e4567813f0e8d))) (q (q (w 0x16b47988bc10c7e 0xfdc08e86650aa6 0x198c7c483ef07ea 0xbd208ec94113f2) (w 0x2ecc0558209197e 0x12ec31f86050b6a 0x15a42008aa10912 0x20241f585790f06)) (q (w 0x328426a45b58872 0x20e42e4848f15b6 0x15a41f585b508a6 0x6122dac4391012) (w 0x2ffc7d085591312 0x2b6c0918747028a 0x9bc58280410a0a 0x15a43c185b509ba)))) (q (q (q (w 0x10e440483eb0af2 0x27e4331852b1f12 0x16b47e8811d1282 0x155c2378fd08b6b) (w 0x235c32388748bf3 0x11bc71688ec8c03 0x3f4c302874f1c2a 0x3e242a984890976)) (q (w 0x1e0c3318f391282 0x180457b85b51fa2 0x18e24b9c92f13f2 0x2b6c3a380a50156) (w 0x18e65e98e2d091e 0x155a4f0c36f1c21 0x114c31c8a3388de 0x3f442da8973086e))) (q (q (w 0x25044fc8f8915ee 0x24bc30086631e72 0x41c024492f8c8e 0x38d40208bb892e7) (w 0x25cc0b9839704f6 0x3af404582b10436 0x311409d801f0066 0xdac5ff8779105a)) (q (w 0x6bc0e0837106ce 0x66c33388a90a3a 0x3f4419f8f3913f2 0xdc633285ac86d7) (w 0x4bc06d84751ae5 0x6140c38559025a 0x1b5436d869d13e6 0xadc02f8778825b))))) (q (q (q (q (w 0x4be4df83c90116 0x33b45938ed10e11 0xdbc6228e110e76 0x4b409788a9013a) (w 0x20ac46a842902fa 0x23bc020833f0c8e 0x9cc24a89fa825b 0xdac0968bff0276)) (q (w 0x3a0c3328fd10aa6 0x3cc42318b6d1832 0xfdc08e83710872 0x3e24323892f07ea) (w 0x3ce44a089f90a56 0x12543a3411d8cc6 0x18044a089f904e6 0x4b40a28746825b))) (q (q (w 0x25044fc8f891466 0x27e2096c6011e72 0x198c096412f9566 0x2784438412d9fa2) (w 0x2c9a139c1af0352 0x23bc0208bfd1312 0x10e47988c1908c6 0xdbc62285f91c22)) (q (w 0x25044fc8f89013a 0xade7e88bff04e6 0x23bc728898b164d 0x147660c8a3286d7) (w 0xdac2808f8913f2 0x9cc3318f390a56 0x3f442da812d17fe 0x47444086010f06)))) (q (q (q (w 0x14721b5ce1113f2 0x198c79c8f890a02 0x220430087831fa2 0x8da280c9f9023a) (w 0x26cc3498b390052 0x3ba459387110dba 0xdac28088ef1ca2 0x21cc3fe84291c22)) (q (w 0x3f445ff8273067e 0x18043c182b710e2 0x16d409689f91102 0x47429586631e72) (w 0x11bc559887686d7 0x250428ec0410a03 0x198c79c89f91fa2 0x3147d245ad823a))) (q (q (w 0x17e65fe818711de 0x22c43b805f0ebd 0x26fc23784790a02 0x16b42fc869d0daa) (w 0x21c41b58367188a 0x3e242a28783056e 0x3ce44a089f90a56 0xcfc44086010cc6)) (q (w 0x16d40968bff04e6 0x38521b5c11d1fa2 0x1ffc229848f014a 0x10e431c8ee915b6) (w 0x21c443b836f056e 0x1c245a1846f19ca 0x27e42958f890daa 0x18043318f391282)))))) (q (q (q (q (q (w 0x9cc19f888d1102 0x3f442da812d17fe 0xade08e836b0f5e 0x17e4477843715b5) (w 0xdae0c2812317fa 0x395c62283671ca1 0x61c09180c506d6 0x25044fc8f89030a)) (q (w 0x4b45ff82731102 0x1a7408e8fd10b6a 0x27e47e8851d056e 0x4743318f391282) (w 0x6a47e4411d8cca 0x2940fd8608825b 0x123c26a85251906 0x250421c837084e7))) (q (q (w 0x191c3e642b793f2 0x1d1a1b8c7af06d7 0x27e462a89410c02 0x47633182b7023a) (w 0x130c66a8d551eb5 0xade2618e2b098a 0x1562280c11d1319 0xd543f9451d8a6e)) (q (w 0x106c0aa45378efa 0xaec1608d0a82ab 0x358c7148a648837 0x3df432089c70fe2) (w 0x1f7414487f51b0e 0x2ffc2d6c3770836 0x17e63368cee8b6b 0x1f9413e83ad1f41)))) (q (q (q (w 0x6741d785ac8c73 0x16d231cc6390cda 0xba477245b58412 0x314420d8141071e) (w 0xa247be89c71c06 0x18e4440c3770fba 0x6747d08dd08c73 0x181471246398c72)) (q (w 0x271c2b08cfd015a 0xddc3ee82891efa 0x1144041492f8fea 0xc3c18e892e92e7) (w 0x3c044b945ad8b5a 0x10f2497c96d00be 0x1b9201bc451006e 0x7c2208af71bfe))) (q (q (w 0x1f7470187e9010e 0x1f74701892f006e 0x10f633487ee806f 0x11063ee8e032071) (w 0xdc2208d190dc9 0x18e42fc905d0b5a 0xba471240378336 0x1fd47be89c7071e)) (q (w 0x110620d83770512 0x1fc430280ad0dc9 0x3df42b087f50c82 0x106c220830f063a) (w 0x3d444404037806e 0x2b4a20dc0370b6a 0x2cd46c144418172 0x1c72228c2f10926))))) (q (q (q (q (w 0x4622d6c40501ba 0x10a18bc11f062e 0x68444845b585b2 0x6ac3ae45f98f6a) (w 0x11438a463990a6 0x6843994045844a 0x145c0c448819dc6 0x1bbc4d98a130992)) (q (w 0x13ac3be45178dea 0x2743d8492f8fe6 0x25ce1a683550f5a 0x26f2251c4a31125) (w 0x1dea13bc28104ee 0xf9c2e5428192e6 0xd844b9c25f07d6 0x192417480429317))) (q (q (w 0xbc40528a24931b 0x27862b488f0938f 0x135251ac19b0105 0x1e2253dc48509f2) (w 0x2b4e3bd87950372 0x314a582c1b10f79 0x3cc42004b3580c2 0x2f8c4bf4bb397da)) (q (w 0x200a5dcc2f9081a 0x3840fb4c5381ca 0x2d6e5ad8e911943 0x30b265fc6411151) (w 0x12545c58c2d93b6 0x15626aac8911006 0x26cc38481870982 0x14ac22e86f50dda)))) (q (q (q (w 0x11ec2948525085e 0x59e06e81668983 0x3da46b1c9db0ac1 0x224c448845b00d2) (w 0x200c24a88a9159e 0x5245c54d559aaa 0x3d326aacd551006 0xea462e4d738752)) (q (w 0x360e1278dcc98bb 0x303231cc6390fa9 0x10022c7c58f0c76 0x2afa31dcc4d1afa) (w 0x2744014abf826e 0x35f622d82e2989b 0x130a31ec63d1755 0x3dc7724dcd89ca))) (q (q (w 0xcf41268dfa81ef 0x1fca19ec57b0676 0xeda6e8c7a3034e 0x10d45f843b79fea) (w 0xf141528f349bff 0xb8c4a04e258792 0x2502716c45b0c92 0x3966324804305de)) (q (w 0xdd2566cacd0115 0x2cec76580ad0152 0x19143d24b3b85de 0x129a768c7931cf7) (w 0x384c0fd44a78bca 0x2a40fb45e58b96 0x17941c48ab10a52 0x35f43248ee50872))))))) (q (q (q (q (q (q (w 0x384e78a81f68713 0x3b9421c845b0bca 0xe244b58d7d0c92 0x7ec0a490208713) (w 0x406c2b645e58b96 0x150419c8f9e9dd3 0x296c1df8fa316de 0x2c83a8ee91eaa)) (q (w 0x7dc24880af1b82 0x2ac429485271bde 0x179412e901f013a 0x192477284390712) (w 0x52470943899afa 0x3b9421c85e50712 0xe2622d8d7d0c92 0x2cfc19b45e59f12))) (q (q (w 0x2cfe08e84950c0a 0x179417880430712 0x7da6bec38913f2 0x4742f28d7d1d12) (w 0x194465845e58712 0x194678c81fb0ffe 0x19441788b3f0085 0x280a2f2c3890bca)) (q (w 0x1622328c71f13e6 0xe244fc4b3f8e42 0xe242f289f89963 0x2b3a2f2c3891f12) (w 0x27ea6bec0a9014a 0x35f41c487ff0c8e 0xe2671685e51962 0x22743f481a10f81)))) (q (q (q (w 0x200c0d087128bcb 0x158482381490fd3 0x1ec4021864506e2 0x2202658c17d20e6) (w 0x19940ce833f1f96 0x2a043ad4881a0ba 0x7c043803f041a 0x156c57b853d0a7e)) (q (w 0x19943e087b5029e 0x2d342198c54807f 0x1ed401f85630e26 0x19143dd403f8f82) (w 0x41cc0cd803f0eb7 0x41741c490490456 0xfe3db87a70782 0x8ae2b08c8518a1))) (q (q (w 0x1f243dd89e91815 0x190c642c6410c8a 0x1f1c33287bd08de 0xdac3d787cd0cc6) (w 0x190c4f4436b8e26 0xac443d49e98c8a 0x190c3e2487b854a 0x2bc61048af09c5b)) (q (w 0x2dea2f4c5e90b21 0x3ba64788495163a 0x3c060cd819320b9 0x3cc63dd86450f99) (w 0x1eba79ac36b1dd2 0x3cd43894f4d8ca6 0x3d56247875a9e6b 0x372a51bc2a5146d))))) (q (q (q (q (w 0x36927adc591049a 0x36960728cc5096e 0x3da63238c850f5d 0x109c389841108b6) (w 0x13446d284da9f3f 0x16ec7cf87130926 0xdac2aa8f350e7e 0x10b412785b89b4b)) (q (w 0x1a241798042849f 0x1a266d287cc885b 0x8b26d2c6530f75 0x38b27d2c2410672) (w 0x3cd43e686890ad2 0x3cd42b4842c8d13 0x1cfc2dd8f9e9c5b 0x3e7e3e68f351c5a))) (q (q (w 0x13d46628c7b02c5 0x3e7c26884db09fe 0x1ef41b587130926 0x38b438941638d12) (w 0x374c15787548d13 0x1040cd80770f56 0x38fc0cc81931ac6 0xdec78f4c7b8f6a)) (q (w 0x86c1578e3506f2 0x11cc2f587c69c5b 0x18414e87b70b7e 0xdac3e58e2d0f56) (w 0x3cd4344873f0f86 0x1ebc3898dc70f5a 0x91c6c187550082 0x5146d245bf804a)))) (q (q (q (w 0x16fc03b81930eab 0x66203bc7af0e26 0x1c4c3d780770eaa 0x1dc1798c7a80ef) (w 0x3cd438986890e7e 0x86c75e87aa80ef 0x1b4408183290336 0x13ac57c87490d26)) (q (w 0x384305877b0046 0x1dc06280a5198a 0x643e58dc70f5a 0x1f0c1b581630f72) (w 0x26e200cc7130d12 0x2fac01f8741080a 0x1f2c82e86690f8e 0x8e3d8836b0f72))) (q (q (w 0x1b441e4828b17f9 0x1ef201fc6dd1366 0x18b43e384e50cd2 0xdac3dc87cb17d6) (w 0x38c125802680ef 0x1d2401f87ad066a 0x3314305802300ee 0x1ee479a8565014e)) (q (w 0x1c4c34487c302c6 0x9e3d880190f4e 0x8c03b803f0e91 0x8e3d387b10f72) (w 0x398410d8cb10f55 0x1e9c3d886d1007e 0x10145d687b680ef 0x123403b87050992)))))) (q (q (q (q (q (w 0x1ed43e0860508f6 0x1e9c06e873f0e26 0x1f0c011860b0f72 0x8e79a856502c6) (w 0x1eb401182f306e1 0x1ec400c80271b8a 0x3da200cc7130d12 0x1f343e387bd08de)) (q (w 0x16ec00c866b0cda 0x1c4c79a86890e7e 0x1d142e18e168033 0x3ae47608c0b1692) (w 0xbcc32287bb092a 0x347c39f87cd06e2 0x1c4c1b58f350032 0x8b4734875a8033))) (q (q (w 0x90479a85810e7e 0x1c4a011c7130f9a 0x1f0c2b48027885a 0xdc479a80190046) (w 0x1edc4f484128033 0x15a4697846f003e 0x58c79a87b5004e 0x1ef433587c70f9a)) (q (w 0x26b477187b10cda 0xcfc38987cb0502 0x1c4a00cc01906d6 0x11bc3218371190a) (w 0x170c413838e8047 0x302c1798ec10a7a 0x1f143dd87131d72 0x1ef41b886430c8a)))) (q (q (q (w 0x8e79a836b0046 0x139469d883111dd 0x9e1b587cb09ba 0x136a011c0230f99) (w 0x10a03bc493135e 0x1c4c19c82f10ad2 0x1ef479a836b0f96 0x58e01187c70cd2)) (q (w 0x2b408b8e6f0231 0x1c4c3bd80ab013e 0xdac0cd81bf1e02 0x1ec433487bd0032) (w 0x6601187c70cd6 0x14ac29a8eb91de1 0x18143058d151412 0x1ef43e58027015a))) (q (q (w 0xdac0b18ee30cd2 0x8c3e3866b0f62 0x345432e8a08845b 0x1f3433487bd0f96) (w 0x1ec41b581631dc6 0x182c01187c70cd6 0x1c1466a42818c0a 0x1e9c3dc803f0517)) (q (w 0x1eb47988147091e 0x1ec41b581631dc6 0x11ec01187c70cd6 0x13947aa88ee866b) (w 0x6411687128827 0x1ef420987ca845b 0x1f1c1b587cd0cd2 0x195c2ac44138046))))) (q (q (q (q (w 0xf1450486db13e6 0x1ef43e58391072e 0x58c77187cd0cd2 0x1f1c33587b106d6) (w 0x6420983710046 0x9c68a4413845a 0x18146cb860b0e26 0x1ef43e5822d0826)) (q (w 0xdac0b18ee30cd2 0x8c3e3866b0f62 0x19641e2422d8032 0x3454209c7110dba) (w 0x2ac389442d8ab2 0x8c3e386691b2e 0x10b479a822d0bfe 0x6411685ff1ffe))) (q (q (w 0x19a43de8f350f96 0xdac0b18ee30f9a 0x8c3e3866b0f62 0x643da8c828033) (w 0x286436e8660845b 0xcd414045bf8e0a 0x1ec41cb8ef10722 0x8b401187c70cd6)) (q (w 0x123c26287b88503 0x1f3433485350b7e 0x181423d8019018a 0x1f2c1408a090c16) (w 0x1ec41b581631dc6 0x8b401187c70cd6 0xf1436d89f30ab2 0x3b8c33487bd0502)))) (q (q (q (w 0x19ac3d8836b02c6 0x1dea0b1c0230f8e 0x41740df871301c2 0x19ac3d886690f7a) (w 0x6600c80230f8e 0x640b180270e25 0x8c3e386690f7a 0x1f2432087cc8033)) (q (w 0x2a4408d40198032 0x8e05680a31dd6 0x8c05880bb1dd5 0x2ee2048af6804f) (w 0x304a0b1cff70b8d 0x19943b9422d81d2 0x37f46fc85a68503 0x124c0778b54866b))) (q (q (w 0xed4005436b83f6 0x7246e145a78766 0x1a260e78dd68cc3 0x24620e3c1c71a7d) (w 0x1d5642f87951322 0x1d6e1a682d91839 0x97c0b18e1b1c09 0x1eae4cd8ee48f4f)) (q (w 0x3fcc3d8c25f0726 0x1ed63d3856d1c5e 0x1ede3248acf1dc9 0x245c4a1846f11d2) (w 0x2ac057866d0cd6 0x19242918ee48f73 0x139467245238082 0x1ee63dc87068f83)))))))) (q (q (q (q (q (q (w 0x3b923e1cc1f0b25 0x1ee41d683910282 0x1dd40598d6e8f8b 0xf34159815309ba) (w 0x33941cb8ff307a2 0x252c1c882530a76 0x1f41ca89171286 0x1a64336866b0f56)) (q (w 0x1c2435186bf0d3e 0x212c3e287c90d3a 0x67c74940b38f72 0xf341e7825082a7) (w 0x1eac1c8419f9fe6 0x29242d9822f033e 0x16447c80c511d2 0x6145ca81830082))) (q (q (w 0x54c3ba866b00fa 0x1ee404e886b1096 0x4f438340b38166 0x1ee405987c90d36) (w 0x2cdc24880c08167 0x47c08b897f09f2 0x65c0c388f9018a 0x1f40be88cf1252)) (q (w 0x23e45fd893482a7 0x11bc3e0821b11d2 0x1a7435f87090526 0x206402081530d46) (w 0x1dd4484801d010a 0xf3c12984790256 0x3fcc1d483d1079a 0xe5448b89430f92)))) (q (q (q (w 0x19ac03e869b0722 0x2cc091894b0cda 0x1ee404e886b1096 0x266438340b39292) (w 0x199c05987f1039a 0x11dc23a82fa8167 0x2a5c2ac81010956 0x30740af834d09e6)) (q (w 0x1c243338949069a 0x1a8434e89750d1e 0x249c46680cb030e 0x54e3d0809d10d6) (w 0xc9c154808f0e95 0x1a4c368828f0202 0x14ec3888d150d0e 0x252c129823119ca))) (q (q (w 0x2d143e483951fe6 0x13cc77286fd028e 0x25241a6866d122e 0x1ee41bb809d10d6) (w 0x2cc0a987f10f42 0x23e4a186671096 0x35420afcfe10325 0x19b448b815f03a2)) (q (w 0x54c3f8808f018a 0x23e03e89430166 0x65455981d11c91 0x1043248ee5028e) (w 0x148a059c08f1096 0x23c05987f100b2 0x1c1a047c66b1096 0x4ec53f40b399f6))))) (q (q (q (q (w 0x57e072870682a7 0x137427288f905f2 0x23c7c4419f9292 0x8be21c9006811f) (w 0x252a118cf2b1295 0x34541e582518cb2 0x6fc1aa84f30462 0x8c604788a50f42)) (q (w 0x3d7a154c0cb1e0d 0x264c43582fb8712 0x1c4436e86631286 0x22940df884b0ab2) (w 0x32f43834477811e 0x11bc4748bf30ada 0x35fc47c86631286 0x1554324847709ba))) (q (q (w 0x11de11889490f42 0x2d9a27cc2311c95 0x48c5c142fb85f6 0x382c29387f10f92) (w 0x11bc474843919be 0x250c4c986d50d3a 0x47417d886b09f2 0x252423b852b0c92)) (q (w 0x1e840df884b0462 0x8c6772808f114a 0x8c417dc669122d 0xd54332894888ef) (w 0x245c04788a50f42 0x2ec11744f98462 0x104148821b126a 0xe245598b2110d6)))) (q (q (q (w 0x245c46789291dca 0x1b544c082af0462 0x1e840dd84f914f2 0x1dd4425808f114a) (w 0x2ee1188917171a 0x100c0918d4b1711 0x3c1c375818511f2 0x23344128059210e)) (q (w 0x143c2dd88cf1252 0x26fc36a869d1dca 0x1f442584771286 0x22943d08231122e) (w 0x34147c444f9811e 0x233c0a2874d10d6 0x1f44258ee50562 0x74c383808f114a))) (q (q (w 0x250c05d84f90fe2 0x13e6118891708ee 0x3b6402088170fe1 0xe2421c8ab310d6) (w 0xac477284f911d2 0x1e8442584771286 0x2ee05d808f114a 0xd544a482311079)) (q (w 0x23c45287a10176 0x6c03840bb8c92 0x1a2c12b81fd04da 0x49c00486750d72) (w 0x12642be80170122 0xac402382b313da 0x250c1178df4802f 0x2e1c77286490cd2)))))) (q (q (q (q (q (w 0x24a446780bb0d4e 0x157c05980ba8037 0x1dd2038cee50036 0x3f44668825002e) (w 0x3e1c32485bb0176 0x24a44678af7082a 0x1a3436a8981074e 0x15043e4816b0db2)) (q (w 0x250c425894b0036 0x1f404788a50cd2 0x5e03887f11dca 0x3c1c18880c50231) (w 0x30545e0412792f2 0x7c09388e91642 0x1a7403887f1002e 0x14fc3e4816b0daa))) (q (q (w 0x157c57b853d0a82 0x252c7c489430036 0x3b9403e86a70cd2 0x212c46789290c92) (w 0x5e05d808f114a 0x261c47c401b9636 0x100c3db849108f6 0x2c84020899b0e0e)) (q (w 0x3b94324807d1566 0x6c474838910d6 0x178422c8f8080e3 0x11841a4819f0082) (w 0x3b4c09489490ada 0x2ec4258889023a 0x229400b807d122e 0x21ac7728649011e)))) (q (q (q (w 0x1c400d88e90712 0x2c8460a8a5a8037 0x24a421c8baf07ea 0x3e247728649119e) (w 0x245c00d87c91ebe 0x48200dc5df002e 0x1e0c0ba407182da 0x2e408c86ff00e6)) (q (w 0x75c41b412783ae 0x75e0728bb8833f 0x3cec295822f1211 0x245c272807d1406) (w 0xa1c71041fd802e 0xcfc1a4888910d6 0x1c4436e83c9147e 0x139451387c903fa))) (q (q (w 0x23c452807d122e 0x5c38381d711f2 0x252c49488cf0176 0x3e1c3a541d79292) (w 0xa9c1558ced0ee2 0x212c4d381d711f2 0x10e4312807d122e 0x8bc2958ab30082)) (q (w 0x22941c4886b0692 0x1c1c6be8089011e 0x3b9400d8943002e 0x49c55041d78c92) (w 0x2fc441f899b1766 0x1c1c6be81d70ada 0x233c4948ab30872 0x192477280bb002e))))) (q (q (q (w 0x3bb2093c01b1286 0x124410d88f901ba 0x52419c852910d6 0x5c03e89171096) (w 0x172c12989351dca 0x16438386490ada 0x3e24425812711d2 0x101454388f883af)) (q (w 0x48c29088c30806 0x2ec03e88cf1252 0x2f5c49a884b00b2 0x250c77286490ada) (w 0x3c42117c42f0036 0x13942608e5f0d86 0x160a118c059080a 0x159c27684691016))) (q (w 0x2f7433f86ad0a3a 0x1c2458c82a70556 0x1bd437686dd1456 0x249c466882508ba) (w 0x229400b807d122e 0x16432485bb011e 0x26d9096 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(7,9799073808),(10,589388002770738417019819339684221330645021),(11,133056007880818),(12,1277980),(13,1089966774986612767),(17,35893435950044598006276804925927374995),(19,35893050571880007484490012111953641619),(27,56523739139064225023139870),(29,1094496220117393614),(30,111611974123661),(31,130869429999517199419834399),(33,1917106),(34,8966158060200966676649),(36,986375740105891990),(53,12215115830),(56,547234786147519752868272906376),(59,8966158069546546806931),(62,16241279009),(69,1425454),(70,708186330525489717430808944659),(71,133053860397170),(74,846853145309220565352855535686),(77,511841506800300719987525046715560516452374),(78,1581239),(89,8929210507965418905714),(93,133052585148530),(99,1072111387911702669827462397966),(105,117570471175457090184601610),(121,118209782210706),(123,15705260215),(142,2039994),(147,73147649822437638700679199),(150,255044967790932804961032200217),(151,129206509322382),(154,282277532887434866873424109578),(167,68917073685218819629588625),(169,986406526565720217),(170,3166841946426044110890936057734487742502641690),(171,8154168030943002083464),(173,66800125195689629997736072),(175,1089989317592539250),(176,9150449837458353037343),(177,1080993118353334442),(179,103366736637252748269854751),(181,96718677764131256539545629),(183,195611453197918226425913270294),(188,8117414157133615882380),(199,85222285762590),(203,86447125146319662665621518),(206,864778000343957537),(207,544759208005242478348265988236),(219,133056008208589),(227,968380033428332691),(235,599232499702020206065257168927),(240,4564002723181297032928555589623839),(241,534850550383536977367725686932),(243,73148646149317541103878290),(245,1196067),(250,13020487826),(251,13020520594),(252,13020586130),(253,1859730),(254,7140007414496431751383526157467735),(255,122105197422654854925770786),(256,13020504210),(257,13020536978),(258,13020602514),(265,1026919682631098536),(271,10847144912192706764806),(276,100067236446375),(277,71031476294353117611524250),(278,968380033428308121),(279,4908912637861181028042183214227487),(280,298112943516087560634075678979024570548255),(283,239478555724302879372056982676053456799775627191435274),(284,277330306866150144393750085666),(295,136355549880457),(296,133048759631933),(299,10994736881380184383498),(304,102266259734699),(305,128654538801323),(306,1053944579131490446),(307,128655344124075),(310,487324562107105166004132141746947671769119),(311,1026942225639661710),(312,819708462857895969),(313,8966108532151884112066),(315,1094477526070567053),(318,1008911880251703329),(319,11142342363015744405542),(320,136905305473168),(322,15906078861),(323,8892389092256384262289),(325,15938383244286520385567),(330,4868347815328519985966473950912544),(340,86441110935733452277014553),(342,13577348635934796931113),(347,846820507706706249576388157522),(348,873804443132747949),(362,1085494515534741673),(367,11289920815357093109778),(368,596756014607177867081553363110),(369,133603213631566),(378,837769598330101906),(379,1089971177462849682),(380,1040450275608486038),(381,133057081131104),(386,819742553893199926),(387,931043344219167655751412547668),(388,1080966727188471920),(390,309519768837001462063827255318),(395,7969808679346279465096),(406,74961665925842512922214550),(407,133054800019598),(408,986394983572758683),(409,871584749101432061770966245408),(410,75264524642111064458494120),(412,126456119107681),(414,8597025012095827361942),(427,16241590296),(430,73450877604221746274427030),(431,1008911879848984609),(432,792352656692724705340707766304),(437,8966158076145764524191),(440,12483526684),(442,1094477526070411414),(452,1695927),(454,7121285486749087408273),(460,11806208973589243494429),(462,7084252354570109820987),(463,299616551934913580619228512281),(475,58035413048530560072425608),(476,8043645194137707954209),(477,9150548933144977547322),(485,4464548965583463874585),(490,58034896418080613427060769),(491,1117019166056308833),(502,14794739153262386675778),(517,9150593972440189042721),(519,117661570236615),(520,126457663258823),(521,13023964330318157512736),(524,59822521789457141373682874577469112358),(525,6899870500373311791134),(526,61146921975065661993044060364001869858),(530,103371238160766872184209430),(532,1523813),(533,4624936620792319960538468557439124),(534,309521583406471141105561174048),(536,12175328519691929477130),(541,119860593524939),(542,123705662242846),(543,846853145309220564801958363154),(544,56826413324833400894414988),(545,8670987649120252543122),(548,1639378441399517228),(549,1013409977018531857),(551,129207784546474),(552,8966171580347039801491),(555,1080969473349263407),(563,299616552525263421529146122272),(574,846824134927031085112714854422),(576,12470512453668838203410),(579,995413729444282515),(587,1008889889078911009),(589,66498041368780108440174737),(590,1089990970954113170),(592,23878683279857277890461727),(593,7600923336368410181665),(595,4543789635498434097596882393235481),(596,1094503917571096746),(598,1058470170803470504),(600,1094503917570736158),(601,8855256894083166642233),(625,123314123386405015691821122),(631,123314123386405014953541657),(632,599232802376341099175820443793),(635,9187505488733838868674),(640,14631256184),(646,8264961087019841667105),(648,1008911880117420065),(651,101250895091998261088796686),(654,8276094665860160089353458796740640),(665,119857237205085),(666,123159933321309),(667,9150296712868308394014),(668,122408351372412926619615298),(676,8301958157414907936913),(677,463043376060961994285355622414),(678,65289927304997659861041304),(679,1094495120471548054),(683,13825949774),(686,68010157995616555272192150),(688,1058448728716075162),(691,194621209395299),(693,63475173277808086433841299),(694,16242229475),(695,16242262243),(696,8265006138415116664865),(699,7084391984856363180065),(703,15705161806),(707,31435871654537908059422734),(711,1080990919330308294),(718,13208413748962376736809),(719,36574286196933771651383344),(720,13282160193960348811304),(721,1544751716363321358),(722,117570471193471488694116358),(723,8412584596254762442899),(726,257522661221303457866307723295),(730,1916979),(731,1117020816129196200),(732,1117024664621220008),(735,849264650346164774728439889952),(743,118208171532312),(746,1116976280270217303),(747,1085495067303870637),(748,34155069282443334821085215),(749,130307833036989),(750,131957301805228),(754,1031429878388588577),(756,1085494518957351078),(761,93696068076206599713513494),(764,878307490922766367),(766,8634062628076712738963),(768,1597626),(778,14757953769650516557876),(780,5050921699085469258634026959601832),(782,136355885498585),(783,136355885498548),(784,134706416484532),(785,136355885252788),(793,16443449524),(794,66195846811884692344004763),(795,1026942225639629000),(796,7084369466307731963937),(797,73450914551760238665105602),(798,1121524412870746278),(804,1982698),(808,13245307233810858565664),(815,7627097172625338603273428251639856),(816,1013410532143898771),(824,14351864145614343323654),(825,1008926723725811808),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,3449143),(833,299615645646426766220542205984),(834,3514655),(835,3547439),(836,1013410532143874201),(839,3449113),(840,3514649),(841,3547417),(842,1825580289944514897476308764278790),(843,188030850195478),(844,3416349),(845,869297544366366874),(846,3383583),(850,9150593972441799458873),(851,8929251076100085792921),(852,14499591230488700059682),(853,14647165183078376472610),(855,12483125315),(856,3186983),(857,720663361889706131),(858,3186987),(859,3318099),(861,10551974489564368805902),(863,3481903),(865,2810191),(866,14315123807345938333762),(868,2892087),(869,1400655222267117600),(872,3547447),(873,1196099),(878,3547457),(879,14942313105852063088706),(880,1094477526070550674),(881,1196133),(882,10604396574),(883,15052993570294320398402),(886,3383631),(888,3481935),(889,3514703),(891,3187027),(892,15436234854),(895,65289410557456870878118033),(897,3514711),(899,16241541234),(902,7261716728910819203424703360581662),(903,16107323504),(905,10470178844),(906,1094477526137757862),(908,10551893412126692425745),(909,2941263),(910,31435871654542306642878486),(918,16644194424),(920,7932973750640077791398),(921,9150449851754554531870),(922,1917074),(925,963870386419859479),(926,15704997955),(927,15705358563),(929,1697910392007360544),(930,136355885326525),(931,131957167505554),(935,102266997989527),(936,8486322008206566809616),(938,614085966046746482738434072614),(940,122408203798455938494070850),(941,54103894787536067051593742),(947,131955220938849),(948,7158178970498392891547),(950,113811198828690),(951,8966171568800825458842),(952,36574286124867380379582496),(953,131956429406352),(960,10201743384),(961,8412710713539151020189),(968,963870386016215063),(979,1080993118353318063),(980,222109000089699),(984,8929282580954498850930),(986,73148867582292473509437554),(987,133055001518234),(992,106390084357094681826557981),(993,74962256293713213639762086),(1000,1728691),(1001,888878731603387024313852297264),(1009,4422040710329475402731867395538966),(1012,864776900160266271),(1014,842273747041968252),(1019,1040450275608510671),(1021,12215009334),(1023,12483444794),(1025,12886097984),(1027,8929215044004330766538),(1028,1080993118353596618),(1031,13825622094),(1032,14362493014),(1033,14630928474),(1034,15033581664),(1035,2398324453952106733582),(1036,1053945129088696474),(1037,5801368372192018433410412634103822),(1038,15705260227),(1039,282270278373146871828672757766),(1041,119861063303371),(1043,136355885252797),(1044,8965991421517195829405),(1046,98967590600828),(1052,1058472370632253645),(1053,8560329705972183711912),(1055,1085496717980852429),(1056,1121523315976560841),(1057,4929207435329698817189611755372738),(1058,15053020595190619529226),(1059,1117015867454570701),(1060,11806479192865622130720),(1062,1094495670428213395),(1063,851282596369686674),(1069,1008893188151312417),(1075,15704965174),(1084,8265105217604838694970),(1085,765690009562390577),(1088,601696894431830253876126621729),(1090,15704998013),(1112,14497112150),(1114,2271889873847502041422045460684834),(1118,133605831123122),(1121,23879015370781403396653070),(1136,869298093518168209),(1138,20106845326120700079711506580979965986),(1143,1753174),(1144,133605830647955),(1145,1094478076094898327),(1146,128655411110043),(1147,824246153520504977),(1152,16376553667),(1154,1917146),(1159,1008905284121591904),(1161,11843354684208932642848),(1167,927847636714397726),(1168,37222278495847171376844260680000602142),(1170,19647258430245742634549270),(1173,9150675030637351862389),(1175,9150296712869919252510),(1181,1058448728514699406),(1182,299601136580988802734108131342),(1183,12618505239924549271567),(1184,1917114),(1191,1094495120471548102),(1192,1117005965339533409),(1193,1117024664017289336),(1194,1013412731167154326),(1195,3383655),(1196,2629919),(1197,73449143452635238231269527),(1198,2548015),(1199,31131869222130632009891854),(1200,9150621011627119288416),(1201,9150621011629736509529),(1202,19647258394225192691089440),(1203,8634112174271495790734),(1204,86441553801713007995387935),(1205,103366643605651),(1206,113813010899089),(1207,2941215),(1208,19647110820264355939172366),(1209,129205704024239),(1210,3449209),(1211,299615645461891771489036132384),(1212,463043376061025054576750100511),(1213,36574175493949131160223792),(1214,1094503917638443206),(1215,8412692696941886718105),(1216,3383599),(1217,3088671),(1218,26599578134303431016497166),(1219,26297162157928485549760526),(1220,2892063),(1221,96722736381154319414001696),(1222,15705006261),(1223,702641812728717345),(1224,4464580488031405129753),(1225,96718234826095207838384153),(1226,36573843430029008950460454),(1227,36574286196931022469922886),(1228,842261101920067731),(1229,1089991518897528946),(1230,131956026589296),(1231,11437445227251558137903),(1232,3481959),(1233,1058466873409683663),(1234,129207314800711),(1235,127008023109834),(1236,74962256293719262832951494),(1237,1094495670428688586),(1238,1094475876802961555),(1240,129206509478030),(1241,3547423),(1242,1058448728514674830),(1243,11142297321521979711530),(1245,1094477526137757846),(1246,1094478076094898346),(1247,11806425149669892284448),(1248,1292558934397468686),(1249,13892698183),(1250,1094478076094701715),(1251,8966158051953823932563),(1252,113812742332561),(1253,711647914283884559),(1254,123159933567072),(1255,133053793386560),(1256,108205613165563492789141574),(1257,255041945144283810672975011862),(1258,990912328638914707),(1259,864778000343892001),(1260,1008911880251637793),(1261,133603683426483),(1262,1013397337400287374),(1263,11437526296992653131814),(1264,1094503917570711699),(1265,11437274089914821189654),(1266,136355885252793),(1267,810742502202245148),(1269,1044962122311065646),(1270,19647258394216945615552526),(1271,968361891486441614),(1272,8855328968171892514870),(1273,3514721),(1274,2892097),(1275,86322065391674),(1276,1786042),(1277,1196156),(1278,1445681871819423758),(1279,878304192523108507),(1280,954875284611940498),(1281,12987052816778924843040),(1282,14765744323),(1283,3383607),(1284,36574286084320138514333728),(1285,2629943),(1286,19647073926779507122053142),(1287,2810167),(1288,255039526407083772286255489046),(1289,3449175),(1290,2810143),(1291,26599578080272879938953242),(1292,3383639),(1293,3088727),(1294,2547999),(1295,1292563332980850710),(1296,963870386419884183),(1297,1891538234929102862),(1298,1040432131183337622),(1299,4612122915974116933661),(1300,2892119),(1301,71946493708433412669367604883407241247),(1302,16309330098),(1303,1589806406616612896),(1304,14497276099),(1305,113262180835425),(1306,792713258540826657),(1307,1058448728514674737),(1308,14430003350),(1309,564566551271195428713596698780),(1310,932341340804694166),(1312,1094504467595583658),(1313,1053941280395296893),(1314,986406526632845459),(1315,1094503917571162290),(1316,127008023109774),(1317,23879015370789649801011222),(1318,1085494517078286505),(1319,2941271),(1320,36572404367797585294180384),(1321,26599578080260235488075790),(1322,133056142303399),(1323,1040432130981970062),(1324,85766269542459),(1326,1053928081825734717),(1327,15503745190),(1328,13208413754460270542886),(1329,19647110820264355939139598),(1330,1094477525197996179),(1331,2398324455051618361358),(1332,8264852999535111446559),(1333,14508844000472858901004302),(1334,118211795427475),(1335,10604142622),(1336,842274297670213779),(1337,3481969),(1338,11437508310082001494038),(1339,129206173802669),(1340,11806208971939372072977),(1341,1094492921246458006),(1342,871584749322576784880501506073),(1344,1116998273120780461),(1345,1695939),(1346,1035947773276839975),(1348,103366643761203),(1349,767579650770084912868771586086),(1350,1080977172481187894),(1351,1544801199621603384),(1352,102816753819802),(1353,16624574905800796888285198),(1354,279800745413397015364444094489),(1355,13872496542762679066649),(1356,1400686012351053880),(1357,55616786528941771532173456),(1358,9150639008432972570679),(1359,19647258394225192691040270),(1361,72544220164525770350887084),(1362,8929070911221921120426),(1363,990912328639144095),(1364,4464630027627306311705),(1365,13872496542762075086873),(1366,87421510336535),(1367,13208332681418425950255),(1368,14698438810),(1369,129207314800782),(1370,96718529974000387191210001),(1371,6494015114102747308174),(1372,931005871429744064899861381174),(1373,1058448728581857422),(1374,986406529451647123),(1375,950347492976992403),(1376,118211393175753),(1377,279794095952431733781381193750),(1378,19647258430258388293386262),(1379,68916704763853643288092819),(1380,990912328639144083),(1381,103915594293390),(1382,93469830922286),(1383,1058466323049865370),(1384,1085496717980688557),(1385,8265006121922442043416),(1386,10551893412126692392977),(1387,972895730905194646),(1388,1013428127551529110),(1389,1094495120404332698),(1390,3449191),(1391,927843788423290895),(1392,1058469622188712090),(1393,68917073748282960992985282),(1394,1058469622188753101),(1395,6936818032266620067982),(1396,1080969473349509184),(1397,118211594494102),(1398,986406526565638286),(1399,842260551761551505),(1400,1080969475833340048),(1401,8412728726839155589314),(1402,1040450275608486082),(1403,8412728729038447247554),(1405,102815746965555),(1406,1013431422864801934),(1407,1693488158186733624),(1408,119311374598343),(1409,113812541137055),(1410,8264843959344669401113),(1411,8892371075658583056529),(1412,1035928531555958934),(1413,8486326528306452881555),(1414,8296213655892576140887563882840074),(1415,1042418959786412277015595376678),(1416,1094477526070509718),(1417,1094477526070542490),(1418,8486186851289478258712),(1419,123617277192009961460531234),(1420,11806479223652350337056),(1422,1094498968963555482),(1423,1013412731167121555),(1424,129207314800838),(1425,124806851977367),(1426,1013430326775750810),(1427,12986944727638752886809),(1428,299615645461810701747874029590),(1429,19647110851799450076315670),(1430,9003105606939157643476),(1431,12885426235),(1432,72846525446946367144100034),(1433,66796730598392923030765590),(1434,8486434619096563007647),(1435,120410617782426),(1436,10551929440923711389721),(1437,8966135553199758074039),(1438,74962366929137810325889171),(1439,1945611670450126886),(1440,16926990841650492131688462),(1441,11806479192865420607517),(1442,986391685037965471),(1443,8670992143371883397274),(1444,71032767710572707816292511),(1445,7342524800849396482188),(1446,8412728726838417309849),(1447,134702725243050),(1448,7084391984306607366177),(1449,8043600154838469697559),(1450,1040449725517127830),(1451,1013413832088191132),(1452,113810124972103),(1453,8892204438073652748433),(1454,932332544308986001),(1455,1099011914909311159),(1456,932347937874485393),(1457,986376289995956366),(1458,842273746773524627),(1460,26296202859679909463449626),(1461,134706416558269),(1462,8966198612941531087050),(1463,1085494518957400233),(1464,842273747780182166),(1465,8966176069101918019757),(1466,129204025581643),(1467,8929066404872709161106),(1468,539799891397208676114737872910),(1469,1117026313418997970),(1470,1094498968963309715),(1471,4612122915974116999197),(1472,36573843362462369485094944),(1474,1080993118353457354),(1475,1013430876934185105),(1477,12886425664),(1479,8486331036855090659496),(1480,864777999672418337),(1481,1094481374629675162),(1482,10551929453568162258970),(1483,12618009843415447429145),(1484,118211594469399),(1485,2434166482744992868098160277864488),(1486,2515308503280075497729613917339700),(1487,13208413754460270772294),(1488,11437787561850562945079),(1489,542278793642921171429886263318),(1490,7121222423158084190348),(1491,116010826260627),(1492,8560329705974331457736),(1493,102816686727334),(1496,1094478076094898330),(1498,1058466873409683661),(1499,544751652587908354480348020884),(1501,1040449725315375251),(1502,534850550051423518200377278608),(1503,1013428124329910414),(1505,10552235715936553009183),(1506,931039717331005828323848421448),(1507,972895731106177177),(1508,11806353092076122865689),(1509,8966203116541158547657),(1510,2908499),(1511,824258249557745814),(1512,74962366992199753001500882),(1513,1094504467595583690),(1514,73450729886136926427529384),(1515,1085496717980950733),(1516,8080642281019677024401),(1517,2292152473388800892537029227970585),(1518,117269494144196338226946082),(1519,13097638680886774136866),(1520,127008761258150),(1521,129206509478086),(1522,932332544577454225),(1523,73148867582310617599099087),(1524,118761685827751),(1526,1058466323519676623),(1527,1040451924875927757),(1528,1058470170803519662),(1529,127008090284239),(1530,8296213655892576140887563882962958),(1531,8412701696994047139994),(1532,127007486197961),(1533,1058472920723677391),(1534,10551929453568162258958),(1535,12483543070),(1536,13893156879),(1537,932325396946477086),(1538,1094493471136735379),(1539,1121529913046376658),(1540,1121529913046393045),(1541,1094495119531794579),(1542,9150666051479267909830),(1543,1094481374696923293),(1544,824246703410593939),(1547,11437373169657520111641),(1548,8966104026902922125513),(1549,972895731106570441),(1550,16926990841650492131713038),(1552,614091710584585833374241325254),(1553,9150688574425945243852),(1554,14161338519),(1555,932356735510749238),(1556,87421443301430),(1557,1013428126947156118),(1558,73450914497707145988366495),(1559,8412728729037172129949),(1560,1058459725644292241),(1561,9150422813657874776121),(1562,12214755382),(1563,1116992773347090489),(1564,986403780672577695),(1565,12214558774),(1566,14631223350),(1567,102816485294234),(1568,819754099772031030),(1569,1013430326238896275),(1570,12483739702),(1571,1080987068085690422),(1572,123707272855606),(1573,986394433816969373),(1574,12282118208),(1575,132503365746742),(1576,1058449279075868826),(1577,968379483269816384),(1578,120960977551507),(1579,1044962122311000233),(1580,1013412731167154318),(1581,1932165742687092768),(1582,1094480824873951402),(1583,8670987648019868508330),(1584,8670987648019868377263),(1585,1094478076094660755),(1586,7121294492848293650486),(1587,8966135553747701907510),(1588,1121529913046163637),(1589,1040428282691272873),(1590,103366643761299),(1591,100065961238582),(1592,869296444452053046),(1593,67707852753721205614714937),(1594,711654512695975969),(1595,932356185218334864),(1596,69823878784448976383066262),(1598,131953878376527),(1599,64986662602727998372716577),(1600,571996609764109550677863374870),(1601,13020586135),(1603,864795044317896860),(1604,8966135548799832473746),(1605,1035946125889749142),(1606,8486488680436113793171),(1607,8634062628074900676755),(1608,1094498968963571890),(1609,73450582456316567458594962),(1610,71946493676246668789299004826024402958),(1611,1040432681274695830),(1612,106664373141646),(1613,981902926938300506),(1614,1040455772025569454),(1615,968376734960574611),(1616,873792346625613975),(1617,1094502817254269082),(1618,716155913769762840),(1619,990912328974688403),(1620,1612398074918617126),(1621,1040455770481967273),(1622,8523413693780991590574),(1623,1058470171944542378),(1625,11031603344631304355874),(1626,8855495625550381531290),(1627,1040450275608436886),(1628,57128054056024804384047118),(1629,986404327542382734),(1630,8855495625552529318035),(1631,12885844032),(1632,8929210537655118545042),(1633,8486511180284925698087),(1634,134156727279763),(1635,121509928083598),(1636,436899197472727065),(1637,8486470661088258408595),(1638,1080977173152276544),(1639,1080987069697228864),(1640,1008911877231206464),(1641,69521499588903459315114023),(1643,8265006121920630620221),(1644,1026919683100868776),(1645,1117015867252736089),(1646,1008919576832778270),(1648,1080987069697146934),(1649,1080990368231374945),(1650,12987070831177165439005),(1651,8892357563211104788655),(1652,1085496717980573866),(1653,1080987069696950302),(1654,26296202859679909463449614),(1655,1008912431953723422),(1656,1080977170870575134),(1657,981886981669904411),(1658,8855365002462174257199),(1659,7600923336362504347663),(1660,986391134678106271),(1661,986376289995923603),(1662,873795096478564498),(1663,968376734893449369),(1664,68915745429563624255717533),(1665,837768498281513018),(1667,465521978694990563564387024926),(1668,133055739748507),(1669,810742502202261534),(1670,864790096045736000),(1671,1117026313418776754),(1672,842260551761551502),(1673,1008919579114733632),(1674,36574286124867380446691360),(1675,8670987630975357657242),(1676,986399381686542483),(1677,1040455773099507878),(1678,7896134288640320413774),(1680,1094503917571063974),(1681,8486466157489234174016),(1682,1094503917638443174),(1683,68917073743771113484451993),(1684,101716571013289),(1685,995415378779332754),(1686,842269349196808334),(1688,1008893738108059706),(1689,136355549806775),(1690,131955220955153),(1691,12953026656),(1692,1080983771161567322),(1694,9150566928848098377817),(1695,968361891486474387),(1696,8966153565948462940307),(1697,788217355763310608),(1698,1053962723422486682),(1699,6936818038314403881103),(1700,986391685037899935),(1702,7600842272125008134288),(1703,15503441950),(1704,1089950282312196193),(1705,8486322025807343861928),(1706,8966176086144683466816),(1707,927825095786635288),(1708,842268247806033966),(1709,64684246684888853013266578),(1710,1058470170803527855),(1711,8486511167094544711713),(1712,65289927304997658451706002),(1713,8966176072400452837530),(1714,8892141388779454971934),(1715,118761685475475),(1716,1085496717980590253),(1717,124807120396443),(1718,127004197232670),(1720,111225640025577860217970735),(1721,1094480824873951386),(1722,65289410719586457463455889),(1723,9150458864453045969042),(1724,990912328639144093),(1725,1008926173902381086),(1726,1058466322848080019),(1728,96722920871102612439957536),(1730,1085481321395208337),(1731,14631026718),(1732,614090803558139179633424580776),(1733,5030631863957386563715866889134251),(1734,1058472916629209118),(1735,128104850071694),(1736,34154552733070276633559054),(1737,113262784815201),(1738,71031291772860387753574478),(1739,1008921775722152029),(1740,109412682432649),(1741,7121262966551994310710),(1742,1080969472007086127),(1743,7600878300365559554063),(1744,8707921672962785788108),(1745,133055538266176),(1747,119860592877646),(1748,1008893188419584033),(1749,1117026313418735794),(1750,1058466322848276625),(1751,120406858768467),(1752,73450914556265487358607560),(1753,113259362353249),(1754,871584748658485019619367772192),(1755,6826088033726422458510),(1756,8965982411568625025088),(1757,108202698242195238399959087),(1758,8855473083357954695207),(1759,1035941172315086919),(1760,103916131229846),(1763,1094475325906346131),(1764,7084252339176946802713),(1765,9150666051479267508390),(1766,12618117935304398225478),(1767,1035951073422876774),(1768,9150296712871999447073),(1769,463043377573595008880301309966),(1770,1117019159747502185),(1771,824246703410593945),(1772,1013406134097330321),(1773,1080993118353195178),(1774,14631419982),(1775,8412526041763293757582),(1776,1116991675178483832),(1777,864740062561566745),(1778,981871590655615127),(1779,1058442681200779430),(1780,68915893012529460567990440),(1781,71032878224385271357874344),(1782,9150679559526753444023),(1783,873801694353744026),(1784,1094498968694907027),(1785,68916852234211894783967389),(1786,1089984369185931377),(1787,113259362353265),(1788,124806650757288),(1789,8412557571359201657000),(1790,1026919682631073959),(1791,8670987641972487307438),(1792,13577312604388730609711),(1793,8670843516337842946223),(1795,1099011914909573335),(1796,123615100178952994481725446),(1797,990912328102273181),(1798,60148524160373325248086104),(1799,68915671624569631903293594),(1800,12483493912),(1801,11476811854),(1802,8412710711340798935190),(1804,68613513974664914764382374),(1805,1080993118353236138),(1806,100615582834718),(1807,1040432681274720431),(1809,13208413754460270772262),(1810,792352958149339777467081490464),(1811,1040437628540108969),(1812,66195846802871445708161179),(1813,8486430102296889712670),(1815,8671010152272834715817),(1816,1062978719843836079),(1817,8375664084311025746090),(1819,810742502202212376),(1820,282270278373169389826809610246),(1821,9150449853955188408377),(1822,564566551012904980684949651611),(1823,102815008776220),(1824,14362239062),(1825,927840490828922958),(1826,8486430115490425069607),(1827,14508844018487257410486286),(1829,133057081180274),(1830,1089970077414260850),(1831,702645114417979425),(1832,7896044219949998620695),(1833,38219483530618670629929661365341126678),(1834,9150620988537844391975),(1835,8966144560948835467414),(1836,1917111),(1837,102816485187731),(1838,12322780866295170981919),(1839,100949106358957323512569887),(1840,11437373169657520111647),(1841,1835104),(1842,15705309280),(1843,15034171488),(1844,8966176086144348250259),(1845,1094498966815842487),(1846,131953878761569),(1848,11806425149670160719904),(1849,26296534901072137126412313),(1850,1085496717511073962),(1851,873804443132616861),(1852,129207784317098),(1853,10201292824),(1854,968380583989420183),(1855,8265069173412978876431),(1856,23878056036510077672480790),(1857,15436562534),(1858,8486213926217247629345),(1859,119859652853819),(1860,16644989123),(1861,1099011913835569335),(1862,931005871429635980159749652510),(1863,118761685672083),(1864,1085463728873529489),(1866,8080547705979137163423),(1867,1085494518957334697),(1868,95662813470735),(1869,8670992152169519866010),(1870,1094498968963342483),(1871,747805852612901954708832616486),(1872,1035941176475836487),(1873,1080993118353195051),(1874,136355885293748),(1875,64986551913254707258335368),(1876,87421711753363),(1877,74962256293718159898493070),(1878,119859653853248),(1879,4624921765511848427887129443590280),(1880,129207314800655),(1881,720663362091032723),(1882,8265069192108837552161),(1883,8670811985642087702675),(1884,1094495670428459155),(1885,16643981371),(1886,788217906391629969),(1887,1058466873409659027),(1888,1099011914439549075),(1889,8966176068551893704873),(1890,1085496716705767594),(1891,981897974974750798),(1892,1058466322848276639),(1893,8966135553199758000274),(1894,8855364983772758269967),(1895,8966176092743230144678),(1896,14630977560),(1897,8670987648569691291822),(1898,1062978718233125037),(1899,129206173704365),(1900,113813010768017),(1901,103916131229862),(1902,65288746582760457151651976),(1903,119859653353536),(1904,14631305280),(1906,1982682),(1907,6973711533059362496566),(1908,1117026313419055251),(1909,7084391996402779259034),(1910,14206428078128464511811598),(1911,96768164479022),(1912,102265050898493),(1913,16644522104),(1914,108202661326189092844003375),(1915,14955417426364607916704153666395979791),(1916,1089984369185931361),(1917,39881383643388025501506792008601681967),(1918,26296534923593984359268377),(1919,1058442131310518414),(1920,8265006121922577219617),(1921,113258020085857),(1922,131955220775009),(1923,10551893420373096783894),(1924,86441406191725022686732313),(1925,824254950418817166),(1926,8892357563211104788625),(1927,15369650290),(1928,12618036865563303231567),(1929,9150404794861318774800),(1930,1597518),(1931,9150621011632421527616),(1932,14631256210),(1933,1080949679992610877),(1934,986393882181984320),(1935,299601136580997818180438376462),(1936,100616455241785),(1937,10588822942266880737311),(1938,15571148995),(1939,11843201539279130247199),(1940,240186664156269352916145717279),(1941,37783396393906147640672288),(1942,96722920708922994317451296),(1943,986401580642426958),(1945,810742502202146832),(1947,13825368142),(1948,16107651184),(1949,12987070831177367224352),(1950,1094492919233421465),(1951,1008909131405549664),(1952,702640713217089569),(1953,1090003065044353121),(1954,1080966171660509242),(1955,8855473096552094556231),(1956,16108044400),(1957,113643491624268673533354039),(1958,102265051111452),(1959,16107913328),(1960,6973711525362110013470),(1961,9150512907648506642489),(1963,1080977172749623354),(1964,1080962878159519856),(1965,9150666051479267647654),(1966,702645114417717281),(1967,1089984367172657249),(1968,131956429406354),(1969,65288783422209257534333078),(1970,8486367051903113371681),(1971,1116998272919207993),(1973,1026919682966642856),(1974,6862891410292029530143),(1975,931005871798895159290219675704),(1976,136355146842232),(1977,128655343992862),(1978,7600896314764337471503),(1979,73450656238788712510881960),(1980,1094493471136538771),(1981,128655344189494),(1982,15704768542),(1983,9150666051479267721362),(1985,102266662387880),(1986,16241868914),(1988,1982650),(1989,14630912016),(1990,15436824678),(1991,1008893188419747873),(1992,106113073545240),(1993,119856432029793),(1994,12617969311017995788313),(1995,16241942714),(1996,711652310518341665),(1997,846820506821127387566534443087),(1998,981883686357368922),(2000,711654513232846881),(2001,16644980856),(2002,1035919732711039073),(2003,98967590600819),(2004,9150422813660022513722),(2005,1094503917571096749),(2006,1116976278793887833),(2007,1094495670428229779),(2008,73451099037210425460940954),(2009,131955221282913),(2010,7526992243785515253896),(2011,1080949679992873053),(2013,12483428368),(2014,7121285486749087408281),(2017,12953026672),(2018,123159128318076),(2019,12618505269611430862870),(2020,255042247670909137507758366745),(2022,133051108532248),(2023,128653062021144),(2024,15033909344),(2025,1099011915513651410),(2026,1196147),(2027,657604714795638809),(2028,14630928509),(2029,986394431937814670),(2030,8671005662962629926983),(2031,873798944500736151),(2033,986394433817034909),(2035,12618009843414642122777),(2036,119859250855952),(2037,842260552030011537),(2038,15033327712),(2039,123159932985440),(2040,9150454359204419666040),(2046,106665178751155),(2047,945838393240854617),(2048,133603750527158),(2049,1008923972597653593),(2050,127005942538415),(2052,16107069552),(2053,16643981427),(2055,40380067307745012927016967075641491650),(2056,460569009612024922585177374778),(2057,1008889886998650904),(2058,136351925076083),(2059,9150593984536695742522),(2060,8634062628076712550547),(2062,56825306493165181198278796),(2065,8670811988390866796691),(2067,106664641781915),(2069,16644784248),(2070,16644915320),(2071,1116995522596659320),(2073,8670987630975894544538),(2074,136355750887570),(2075,1196123),(2077,1085468127255675049),(2079,123159127916668),(2080,932353986262294695),(2086,878307482668359705),(2087,123160135155913),(2088,1008886585242165273),(2089,8265123235304366096417),(2090,123159127752817),(2091,968374535937319069),(2092,657604715735277583),(2094,1008911880251736097),(2095,1085463728604979342),(2096,16926990787607296603275286),(2097,65289927079803932852248712),(2098,11806425149670160793647),(2099,96723215973969593341706272),(2101,8671005645374336917646),(2102,1089958531266961522),(2105,864776898683871263),(2107,1040455772025577647),(2109,968379483672469568),(2110,26297162157915291007500302),(2111,1400667868462891030),(2112,8929070911222122463402),(2114,7084369463005371957271),(2116,2398324453952576544793),(2117,10551929459065653248025),(2118,10551893420373029634070),(2120,34154552728566677006180377),(2121,1089987120515678387),(2122,2312442301262406305528384630046738),(2123,510089935987702996093879148688),(2124,6715326464901339422737),(2125,86444911428887246354432014),(2126,886434588447054839993682411584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b2159c4910e0d 0x134c201845d0e36 0x8c447c897f0566 0x252c0eb842f045e) (w 0x1f448b88cf1252 0x23a402c80bb002e 0x2f5c49a884b024e 0x250c77286490ada)) (q (w 0x139426341d78036 0x57c47c422f880a 0x3c1c3508a13045e 0x2ec49a81d7018a) (w 0x23a400b807d122e 0x18aa0afc84b024e 0x94417f82a70472 0xd245a083c50792))) (q (q (w 0x160402c801b104a 0x1b54350897502be 0x212c783869d08da 0x1f409388e9122e) (w 0x75e04788a5002e 0x75c43580e30e0d 0x2d0a118c0bb018a 0x17ac3e4858b1e42)) (q (w 0x174c166828715a2 0x252c7c48b711c9a 0x1a7443586d5160e 0x1f44258f0703ae) (w 0x192405d808f114a 0x49c474801b1286 0x1c1a093c23102be 0x2b442f5858b16ca)))) (q (q (q (w 0x2dc472685d3059a 0x192405d8b071f12 0xd24795842c83af 0x137415984d484a3) (w 0x1f448b894b04a2 0x23c4528ee5002e 0x75c43580dd11f2 0x49c00d89430462)) (q (w 0x6c4a18e4b02be 0x3be40318ab28037 0x6c0be8017122e 0x2ca00dcee50c92) (w 0x6c3f880bb0396 0x70c836819280c7 0xe9c44487c90272 0x2ec04788a50736))) (q (q (w 0x2522093c01b0fe2 0x124433188f903fa 0x2acc0c68707159e 0x11e477c89430166) (w 0xf1c36d89f30c92 0x212c0318775055e 0x2ec04788a500fa 0x245c093801b0fe2)) (q (w 0x5e4a58ee5002e 0x8ec20f86271735 0x11bc16489428037 0x320c75b40639df2) (w 0x5c46786490e0e 0x2ce1a68328811f 0x3e5205dc08f1f09 0x17c197412789d6))))) (q (q (q (q (w 0x6361b3833682bf 0x5c15d82c11c99 0xd84424888883af 0xd2403e8017119e) (w 0x8c61138b6483fb 0x5a11dc2270671 0x10440d42518f6a 0x57c6a8426d802e)) (q (w 0x5c335894304a2 0x57e3358f430c92 0x19241c49093159d 0xc3c7af82519dca) (w 0x380c12f8e290ac2 0x192477288cf1f12 0xd2436542b3802e 0xb6443582ff93be))) (q (q (w 0xa742b082150476 0x380c12f8e29072e 0x1924772807d119e 0x198c4a48f89002e) (w 0x57c45282b31286 0x116c031801680fb 0xc3c128406380fa 0x18c474899b0ac2)) (q (w 0x18e00b86491dca 0x5c031899b18a1 0x18e7c28ee50c92 0x3f1a03ec04113d9) (w 0xbea0afc6a11426 0x8f42c9423b80c6 0x266c61f42b38492 0x37d400b825f03ae)))) (q (q (q (w 0x3e144a186491dca 0x13f43e141d78476 0x103452482f90532 0x245c7c2808f03ae) (w 0x8ec47c801700c6 0xbe66ec8df483af 0x1e9c12f8a550539 0x156c05d8f8909b2)) (q (w 0x23e400b8063122e 0x2ee324823b03ae 0x3b947c48ca70e0d 0x65a05dc8f90176) (w 0x5c020826d05f2 0x65e0478063122e 0xb5c7308dd90fe1 0x26d449d8acb042a))) (q (q (w 0x1a7450381971576 0x25240fe83490daa 0x18c48b886b0cca 0x252c04789430176) (w 0x3e2400b87b5114a 0x65e13d8e328177 0x2ec1138e19192d 0x3e243d3825f011e)) (q (w 0x5c7c487b1002e 0x192403189170cd2 0x2ee0308d1a811f 0x19247c486690f4d) (w 0x15b40318917002e 0x65c1c74017811e 0x18e113829d1c3e 0x274176889103f1)))))) (q (q (q (q (q (w 0x15840528802811f 0x23e04e808f144a 0xaec0328d7d1d0d 0x11f409985a2832f) (w 0x18144e74133912e 0x2a40cb8d0d0632 0xa746948c4d01da 0x23c438822714ae)) (q (w 0x65e5128e1f013a 0x1cc45678e9b1a35 0x200c05280a9044e 0x27451281971122) (w 0x2746f1889483af 0x7f4523813283fb 0x314047887103ae 0x1f6405482270e62))) (q (q (w 0x38c3c488911fbe 0x27451281971006 0x75c6d141338082 0x91410983191fa6) (w 0x200c05481330542 0x89c44e819704b6 0x4ce70f8a25013a 0x274802824d1b71)) (q (w 0x273c09982271a4a 0x23e04e8833011e 0xbc402141338c92 0x27404781331006) (w 0x2740788802811f 0x132c5728ed08267 0x1e643c68af317c6 0x3f3c3d241978f1e)))) (q (q (q (w 0x3b420cbc19703af 0x1e3427d8357201e 0x65e0cb845b0f32 0x3f3461084cb17a1) (w 0x13d427d84fd0f32 0x75c3d28669032e 0x12ec2578604832f 0x8ee32087a483fb)) (q (w 0x1e040cb8f7906ad 0x96e57d832a849b 0xa9412f8e291ac5 0x39c41e3879d0116) (w 0x60c34e86d50c86 0x153c2a080c5033a 0x19a43cf81970f1a 0x3844126877d0f12))) (q (q (w 0x9b61ab87a51da2 0x1e0217cc5411da1 0x158480c42fb980a 0x22c17d8d610a9a) (w 0x314217878f1496 0x2bdc56d8403080e 0x1e4c4a7848f0a9e 0x1e643bd819d0256)) (q (w 0x3844126877d0f1a 0xd5c17c81970246 0xbe43bd412b84da 0x1e243d2812b074e) (w 0xd5c1398ed08257 0x4ae0cb812b0f1a 0x348400b41978cda 0x14b429786c4849b))))) (q (q (q (q (w 0xbe669f878084db 0xbee20084071391 0x39ec3c9813b17c9 0x1e547cc83c115a6) (w 0x30b47084311892e 0x1e943c68641002e 0x64c3c080a9191e 0x66c73d87930276)) (q (w 0x1e547cc83c115a6 0x11bc7c843118622 0xcbe64880168633 0x1e0220fc63b04e5) (w 0xc7e18f849b027e 0x123c42684b71ac1 0xc7c30f8623085b 0x66c17c809d0cce))) (q (q (w 0x187a18fc3110f12 0xecc3338827085a 0x66c17c809d063e 0x384218fc3110f12) (w 0x199c31183131fc6 0xc443c4831f0a86 0x181405380f48627 0x2743cc848f1c2a)) (q (w 0xbe62a282f906ae 0xd5c2478d791c21 0x1e240cd831305f2 0x29143c042f98622) (w 0x66c17c885b0627 0xbe41898fa085f3 0x1d5217cc7950336 0x330c48889150b32)))) (q (q (q (w 0x34443443139232 0x3464660431f8f3e 0x8d41484357828e 0x1a8434082171cc2) (w 0x65a11ac6a30d7e 0x5a216c73b0196 0x16c42f544598c12 0x15942fb845888c3)) (q (w 0x19b448c447788f6 0x5863e581610346 0x1fca23ec1492055 0x125e0918183205e) (w 0x10403081870fe5 0x1a7424b83948933 0x37841e3830f0daa 0xe5c14f8acb054a))) (q (q (w 0x96a24bcff1114e 0x1a04152829d042a 0x1fcc350847d13da 0x10403084990e5a) (w 0x229c1cb886d092e 0x96e1c983891fe2 0x96c24bc47d0e59 0x824128839484b7)) (q (w 0x1266396847d14ca 0x2d5412d80dd11f5 0xec43f98d5302c2 0x37844368a3d04f6) (w 0x30fc1768c83015e 0x234c23e8c6d072a 0x2e4a0b0c72d0932 0x96e12f8fa311a6))))))) (q (q (q (q (q (q (w 0x276c32442ed892e 0xbb4816447d8086 0x125e532801685db 0x318a24ccd41002d) (w 0x23c430188bd104e 0x190c45044af85e6 0x62265c8a90983 0x199482e44d38342)) (q (w 0x2bdc00f8fb489eb 0x3ae43f444f98a7e 0x22841dc8d5509f2 0x2cbc43886430c8a) (w 0x17940cd81a120e6 0x3a2400c819d13ae 0x35c21dcc4f520ba 0x25d45398e8d0caa))) (q (q (w 0xac41e186d70db2 0x2ffc01b88810116 0x275c7be84b10fd6 0xe9c27a87f30fde) (w 0x641dc87f50fb2 0x15fa01bd05d0cd2 0x39941dccf4908de 0x13d632189308963)) (q (w 0x13e62bf84051b7e 0x1d4a27dc3110f11 0x1df2290c757034e 0x148629081bb0356) (w 0x7bc0f881ed1525 0x148e84e88a283e3 0x14ee4438b9f1105 0x14fe5e8861b1fa5)))) (q (q (q (w 0x203a2a6c2bd1bcd 0x19b43b9455ba0b2 0x164e52080168afb 0x168e3ee80591159) (w 0x5a247c48f002d 0xba400b42e585ca 0xbae175801685d3 0x5a2d8c603002d)) (q (w 0x181c00b45b38c0a 0x15a62b480168bc3 0x5a2f2c5ed0c41 0x17b42b745f793b6) (w 0x17ee2fd80168adf 0xbda2ffc5ff002d 0x121400b42f78bda 0x12262448016890b))) (q (q (w 0x1272246c48d002d 0x125400b449d8bda 0x124e2498016892b 0x5a177c2ef002d) (w 0xbcc00b46038c2e 0xbc6178801685e7 0x5a302c9c5002d 0x17b42b6460795b6)) (q (w 0x182658e80168adb 0x5a30bcb7b002d 0x2f4400b461b9622 0x18865e580168c3f) (w 0x5a313c97d002d 0x302400b4675917a 0x1a365e980168d17 0x201a356c94f002d))))) (q (q (q (q (w 0x2cb400b46cb8bda 0x1bf65ea80168dd7 0x5a383cc0b002d 0x17b45f3471b9832) (w 0x1d3642680168e97 0x5a3aacc93002d 0x31a400b475796da 0x1e7663380168eeb)) (q (w 0x5a3d0c5ed16d5 0x17b468447ab9086 0x1ed663180168f63 0x5a3dccd0f002d) (w 0x36ac00b47c39bda 0x1f1e6d880168f8b 0x24aa3e4ce07002d 0x2d7c00b47cb8bda))) (q (q (w 0x1fc64de80168fd3 0x5a38ac715002d 0x3a2c00b48079d12 0x206e64480169017) (w 0x5a412c9bb002d 0x153c00b483196e6 0x20ce65180168a9f 0x5a41bce57002d)) (q (w 0x39a400b483d9cd6 0x212674e80169087 0x5a425ccc5002d 0x12a400b484d9d96) (w 0x21ae75c80168953 0x5a440c9ad002d 0x3eac00b48899e7a 0x22967e98016913b)))) (q (q (q (w 0x5a456c5ed1f11 0x3ec400b48bda01e 0x233e59e8016919b 0x5a474cb7d002d) (w 0x23c400b48f9a06a 0xee01d801691e3 0x5a47dcc0f002d 0x20a400b49099356)) (q (w 0x245e58780169053 0x5a493d001002d 0x3ebc00b476f8ede 0x6de2f681b69253) (w 0x79a495cb13002d 0x3ddc00b41e78bda 0x24d62f690809263 0x5a4a1c5ed1549))) (q (q (w 0x240400b46198c32 0x13c62f684f09203 0x5a4a4ca47002d 0x349400b494b92b6) (w 0x256e5d88016929f 0x1872171c2e3002d 0x1b8400b461d8bda 0xdd61ba80168dc3)) (q (w 0x2dda479c8f3002d 0xd7400b497d8bda 0x266e2f68ee486bb 0x5a324c5ed0c91) (w 0x301c00b49ab945a 0x1160228016935b 0x5a139c273002d 0x37c400b445188a2)))))) (q (q (q (q (q (w 0x26e67608016935f 0x3e5a13bc277002d 0x3b0c00b49bb8bda 0x27166b98016937b) (w 0x5a4e4cc5d002d 0x1dc00b49cf93c2 0x18ee31d801680ef 0x5a1b5c36b002d)) (q (w 0x17b435349db9aaa 0x27866b180168d4f 0x5a4f4ca7b002d 0x17b484949c7938e) (w 0x1ede2f687b6944b 0x5a516cb3b002d 0x371c00b4a3f9dd2 0x9462f682509483))) (q (q (w 0x5a523cecf002d 0x107c00b41fd83fa 0xd5e2f68356883f 0x5a257c4af002d) (w 0x14fc00b4037806e 0x14fe7898760802f 0x33f40fd82c70f4d 0x17b64b9825f0286)) (q (w 0x37e4717856d13c1 0x17b461f89730572 0x3eb448d45ed84be 0x1db463088f494ab) (w 0x23d60a181fb028e 0x278252dc48f1a89 0x299612f897312fa 0x2cdc2ae84870aa5)))) (q (q (q (w 0x30a243cca702d2 0x43425c81650636 0x1ed424984d50162 0x2c60778c9f05e6) (w 0x1aa061c0f30ff5 0x30c006847d2046 0x2bc24340c391ea 0x27842b08c511336)) (q (w 0x340778c9f08fa 0x192452d410d91ea 0x4343b68a65120a 0x30e47a80c30646) (w 0x4360a2849118f1 0x242a0b2d0130f3d 0x62218dc8ff09ca 0x199c4294487943e))) (q (q (w 0x157603587d48973 0x3d9a3b6c66d10a5 0x12e20eac1d5039e 0x6a42ae44b9835e) (w 0xb0402d82a091eb 0x30a40c84a1f8446 0x217c0d187d48323 0x21a532c66d00d6)) (q (w 0x29943d64a7b9b36 0xfec25e842a94cb 0x214c0d0855c897b 0x158a2aec7ad14ca) (w 0x27c2038cb4d00e2 0x214c20082d30846 0x644090850d096a 0x217c042815702da))))) (q (q (q (q (w 0x157403f803500e2 0x55e43188570336 0xb3c6328a210935 0x25fc614850d10a6) (w 0x215c4318121022e 0x214a169c55d0336 0x5646cd81910a1a 0x1c40ab82d3017a)) (q (w 0x218c03f8085006a 0x1c62ae819b10ae 0x366a03fc0b90ff5 0x15245a641578766) (w 0x21c0ab901c82b3 0x31120abc55d0336 0x214c0ab8075071a 0x1fec05281590a1a))) (q (q (w 0x157442b88631852 0x1c40cd81170242 0x2172038c55d00fe 0xda453d40758c8a) (w 0xc541db41218336 0x42c7f58137203a 0x2ac2d9410b8226 0x27940acc0ad02af)) (q (w 0x14343328549186a 0x44c2ae819b0216 0x44e1fd885300e2 0xb4e12283151881) (w 0x1fea089c1130ff5 0x44c5a6850d0216 0x15740cd885710c6 0x217a085c85300e2)))) (q (q (q (w 0x42c01a8b4d04e2 0x157442b886310a6 0x31c401981208217 0x42e038855d0216) (w 0x30a4089c07f0231 0x4862ae810b0336 0x1d20b6c16d0ac5 0x157443785630a82)) (q (w 0x151c2b143b78336 0x4841db850c8a8f 0x15740198c7110a6 0x5ca090c10b00e2) (w 0xdb463283b798de 0x27c6083855d0336 0x407454082d3010d 0x1fec28680a50cca))) (q (q (w 0x41c2ae819b1852 0x1c409089f110a6 0x1574085819b0226 0x66c03f817280e3) (w 0x9c4429407f8aba 0x217c2ae807f18ca 0x16cc25d862280ff 0x5ec42e83690c96)) (q (w 0x4fc0558c6507b2 0x1fec42980b9015a 0x66c03f83050a1a 0x1cc03c801d0aba) (w 0xc14359407f80e2 0x199c429850d0ff6 0x1fe2ae819b00fe 0x5ec41381590ff5)))))))) (q (q (q (q (q (q (q (w 0x44461a819f0a0e 0x1fc3328c2f0ac6 0x215c431807900e6 0x1c400f855d0336) (w 0x1fe18a837280e7 0xc3c2d980ad0ff5 0x9ec6208c35063a 0x1c4039801d146a)) (q (w 0x30bc0888562820f 0xd4693410b803e 0x5d2088c01f185e 0x42c088817b020e) (w 0x66c42b8863185e 0x41e038801f0aba 0x214c28683050329 0x742ae819b18ca))) (q (q (w 0x42e083807300e2 0x15740cd83050321 0x1ec1db411380e6 0x214c084810507b2) (w 0x66c08381130a1a 0x416038855d0216 0x4260cd8ba518e1 0x4240f184bd0a15)) (q (w 0x4260cd885710c6 0xec4f48cc70801 0x1cc00e8c350212 0x214c42f87d50972) (w 0x1e0c08381130a1a 0x1c400f88630aba 0x10aa039c10510ae 0x1cc01a803318e2)))) (q (q (q (w 0x15740cd885710c6 0x41c089850d10a6 0x366c1ec4073820a 0x15740cd80bd021e) (w 0x1ec63883d8820b 0x414039817b0066 0x42c089850d10a6 0x15740cd8071020e)) (q (w 0x1ac84c885e80e3 0x1ce038875d0cda 0x1c4039806b0c71 0x2d340b6811880e3) (w 0x69c3b64073806a 0x1c43c2806b0faa 0x41447a885e820b 0x8da038c0710f0a))) (q (q (w 0xea082c8531ece 0x150461e41078a82 0x309c705885c8213 0x10dc705410b8c8a) (w 0x44e2b487a6821f 0x112c42c810b10dd 0x2ae2085cc450212 0x1eac7b38f9b1436)) (q (w 0x10042b184dd0a12 0x123c244885911de 0x35e421b8c2708f6 0x1914433885d1c16) (w 0x42c3ae81df0212 0x19a4332886f10d2 0x218c61a8c450cda 0x7047f4410990ae))))) (q (q (q (q (w 0x3a085cead139a 0x9646a94121836a 0x347574159840e 0x20540d6800e82db) (w 0x67e69f88028323 0x22620dac1bf1609 0x6d627d81b51b92 0x23fa0efcfa10fc9)) (q (w 0x1f220f1c7bb0346 0x20da11bc5650c16 0x1d5419788f1014e 0xb4e431879d04e3) (w 0x1046cf8265105d 0x10dc42c835d1186 0x108c25b84010866 0x136c2a785b30806))) (q (q (w 0x51405280ab0faa 0x10bc09187fb10d6 0x215c03889090a4a 0x311a132c48f10c6) (w 0x215c431826515c6 0x19ac082430590b2 0x1e140c181870052 0x20dc27b897f018a)) (q (w 0x1fe4430851f089a 0x1a4c4d986dd10aa 0x2b8c42f85590e22 0x1374038885710c6) (w 0x1ac3ea82650a56 0x1c1c0fd4105860a 0x4161698c45020a 0x7ec06280ef2135)))) (q (q (q (w 0x26cc169851f106e 0x2b8c42f85590e22 0x1374038885710c6 0xc1602082650a56) (w 0x6140fd81450fa9 0x10418286070246 0x1c444d982d304de 0x218c571885f0ab2)) (q (w 0x14ac26e807110ae 0x2b3a082c10504ca 0x123c3fb873f18de 0x996082854f05a6) (w 0xc160828c6f0a9d 0x292c41789e11889 0x10bc0fd80ef0faa 0x215c03883050c0e))) (q (q (w 0x314356840305a6 0x99442c81050a9e 0x1c9c5e2410590ce 0xb4e6c78dde84cb) (w 0x2ea2182c3d51029 0x280a187c3f90af6 0x263c401435d8d92 0x20540e08802876f)) (q (w 0x7ec68d43d5801e 0xc3e2bc830e8847 0x3aaa219cd1d11b9 0xa6c57340bb8176) (w 0xf12225c14318da 0x50c61f44b78692 0x24ec73c8c991bf2 0x2c0c324825f1576)))))) (q (q (q (q (q (w 0x11cc7ac44b980c2 0x15f225ece431e66 0xb1625c82c7058a 0xb161628abb0c91) (w 0x38bc111856f0175 0x16c25c84bd0cce 0x2ee16283a90cd6 0xf621d4c5ed0add)) (q (w 0x351c25ec09d126a 0xea468d829b0532 0x2ee25c82c50176 0x97c162c56f1a35) (w 0xfdc2f2863e8753 0x724580840f0cde 0x339c0c982490566 0x30fc1158c831bf2))) (q (q (w 0x7ec0a18e330ac2 0xc3c68d8a5f0ade 0xea405d829d0972 0x25cc70142b38972) (w 0x8aa1d4c2990c92 0x34043248973212e 0xa6c14c830f0752 0x12e402d82b30446)) (q (w 0x51c11542998176 0x1922159c6491336 0xea60a18c9912e6 0x1e62159c3af0565) (w 0x1f2c6f08ddf094e 0x24ec32444a79a1a 0xefc62c81c3094e 0xea40ca819b0566)))) (q (q (q (w 0x112c0fa42b3872e 0xacc3248973136a 0x30fa05dc0bb0532 0x26d449d8dfd0752) (w 0x12e4187864904be 0x1ffa14cc08b0532 0xe7445442b3828a 0x30c045430f9de2)) (q (w 0xea648984b6873b 0x35e2225c4ff178d 0x15042b144a78a82 0x3c3c0578a008973) (w 0xffc1fe83f91356 0x82c1088fa7117e 0x3146ec420b841e 0x27fc2a08a04841f))) (q (q (w 0xfe65c888148423 0x23ba1fec1af1145 0x2a407d43ff8992 0x400c4a640fb8712) (w 0xc3c77888708a0f 0x2a481b8812861f 0x5d60ec81748a13 0x14220ecc1910dc9)) (q (w 0x142607d84cf1642 0x142407d8649091d 0x10a07dc509120a 0x19a43a345099906) (w 0x143628d8d2a8a17 0x147e1c480a901f1 0x133426786ad1209 0x326a266c6490a3e))))) (q (q (q (q (w 0x133421c851f206e 0x2832266c0fb0152 0x814498451f8436 0x10e424e82030402) (w 0x133407480a907d2 0xfa4284820b01f6 0x7ec256804281f7 0xfa41008c83040a)) (q (w 0xffa07dc0fb0152 0x11ec0628403099e 0x127607d8c1a87ff 0xea256c0fb09a1) (w 0x183428344cd9336 0x1b2a267c62b0c5e 0x2502284c3fb086e 0x82c200455d931a))) (q (q (w 0x15e6105897e8803 0x2bca2bdc20b158d 0x82c4d4457d8416 0x17b61058b4c8bcb) (w 0x2a306c20b0c3d 0x82c27b400b8416 0x187e105878289ef 0x31e231cc20b19b1)) (q (w 0x82c31b464b8416 0x1a4e1058dfa8c6f 0x37a2359c20b1c1d 0x82c70a46c98416) (w 0x1c9e10588368d97 0x84a3aac20b1c79 0x82c45e42138416 0x1db61058bf68ebb)))) (q (q (q (w 0x2bda3c1c20b1e19 0x82c61747998416 0x1eae1058dde8f3b 0x28ea3e5c20b1261) (w 0x82c30c47f78416 0x20be1058df28c33 0x9ba41bc20b1a01 0x82c0a7426f8416)) (q (w 0x218e1058f6a829f 0x37f2215c20b0855 0x82c17048bd8416 0x22fe1058ce685c3) (w 0xcd231dc20b0c75 0x82c2d343358416 0x1a9e10586a68b4f 0x5a20fc20b083d))) (q (q (w 0x82c08640178416 0x4461058110821b 0x5b2039c20b00e5 0x82c17d416d8416) (w 0x9c6105827085f7 0xb4a478c20b15c5 0x344059420b8416 0xb4e58b83c48167)) (q (w 0x23d6006847d1ee5 0x1a5a489c64311a9 0x2342498c8af01ba 0x13dc5f949358cc6) (w 0x1d163a285b289ef 0x1d8a4bfc6531165 0x4fc0bb498d88e2 0x12ec20f498f8c3e))))))) (q (q (q (q (q (q (w 0x18845eb87c90802 0x191446a441f8ad2 0x188620f84bb9166 0x16c23e4c64111a9) (w 0x165c305894f1742 0x1b443a08f4b0c5a 0x139426187051432 0x223c46888b70692)) (q (w 0xf7433586630cd2 0x244c462856907c2 0x23141ed8621115e 0x21ca310c7c91226) (w 0x39436949a98c8e 0x1e2c32288b30a9e 0x198c46884dd09e6 0x26ae46a8669116e))) (q (q (w 0x30fc2f587831319 0x170c2de88ab072a 0x20cc3038acf0c2e 0x123c6bc81410a86) (w 0x1ecc32288b31352 0x198c4d588d516fe 0x19a445b866b111e 0xcbc2fb82708a87)) (q (w 0x1cfc32288b30b7b 0x150e46a83db0a86 0x21cc1e18a371069 0x191c32c82150436) (w 0x23141f183dd0b12 0x26843a0862d0c86 0x1c143808a190dba 0x150c45784e50986)))) (q (q (q (w 0x22dc46a83490c82 0x198c334888f11a2 0xc8c1f083dd0cd6 0x22ca2a1c6211182) (w 0x26d4559887312d2 0xf841ee89870082 0x1e0e55988b28c43 0x20ce439864711a9)) (q (w 0x1e0a4b4c59715fd 0xf7455747838c8a 0x2a244ef498787c6 0x6bc33288b6931b) (w 0x22aa4d4c88f0fb6 0x22dc23788d50f06 0x1a1c14880410cca 0x20d410d89870e42))) (q (q (w 0x1b4a3c1c5431192 0x235432288b31092 0x1f243c188c10ad2 0x223c1588913118a) (w 0x1e0e2a188c9106a 0x41944db83971515 0x1c8436e86870da2 0xf8c1ee821b173e)) (q (w 0xd242a188c90562 0x165c185859e930f 0x85410b894f0cee 0x150c46488051176) (w 0x20ec11e8ab6842f 0x1b42cb8763129e 0x1b340208a730bc6 0xac4191898d0522))))) (q (q (q (q (w 0x66c2b485431192 0x261c46085930b9a 0xab484a423d906a 0x2604340872f064a) (w 0x1ad410b823d0d7a 0x9ac2c982570b9a 0x1440288bb04a6 0x23241588377000e)) (q (w 0x261c46083490a86 0x161cb8835118a 0x20ec3c5823f1ec5 0x165c26e80ff129e) (w 0x16c4305862b0c5a 0xca419280c505b2 0x25d40cd85690646 0x197c46a40078d02))) (q (q (w 0x1c10a894f0b2e 0x1af44c089750e5e 0x1e2a10bc5431192 0xb6408f832701fe) (w 0x137445285b107fe 0x284c315862f0c16 0x66c2b489750d02 0x1b4042876281ff)) (q (w 0x253c6e5824f0492 0xa3414782150082 0x23241588005042e 0x23042b483490a86) (w 0x231441a88d1130e 0x93c07f40058336 0x9344a78f5b0b2e 0xf0c36b8007042a)))) (q (q (q (w 0x150c46482b1000a 0x261c46085690692 0x16462883511a2 0x18ac2f1865511a9) (w 0x1e46885431192 0x8541038ea304fd 0x1c2cb894f1076 0x1b644c0897514e6)) (q (w 0x141e486d50dae 0xd244c388c10ad2 0xac4191878311a2 0x23142a188c9111e) (w 0x163e488351226 0x1b4a003c46f116d 0x231445984390e0e 0x235432186410c8a))) (q (q (w 0x11bc33688b681ff 0x150c46480ff1156 0x19344394005800a 0x16002883281ff) (w 0x32b210bc4fd17e5 0xf746e6423d8ad2 0x187c0a5424987c2 0x1c6c1398acf1afa)) (q (w 0x5f41ed848f0a9e 0x1b4a0a5c87312fe 0xf6c0a589e11ace 0x26bc369414b800a) (w 0x52c127c73d0e7e 0x16cc5a786328297 0x278436985f7015a 0xab600283db04be)))))) (q (q (q (q (q (w 0x1d8c27e8479116d 0x10044cb8c3111a2 0x136c2d984070c16 0xf6c1ee80a50156) (w 0x2324460800507c6 0x52c12784dd0a86 0x2fb42498acf0926 0xab443986531166)) (q (w 0x52e369814b049e 0x21cc4bf8aed0da5 0x52c3ed80610186 0x41ac462414b800a) (w 0x22cc32988730c9e 0x93e00280610646 0x2acc156c9131189 0x93e127800500c2))) (q (q (w 0x235431086431189 0x1f6c00286671352 0x2e7c2c488d1042a 0x1c1438089b31342) (w 0x22bc12787db1262 0x23041f183dd0296 0x35720a5c5431192 0x93e324899b0872)) (q (w 0x52c2b680ff000a 0x1a5c10787da81ff 0xd820a5c0051262 0x123c25386dd006e) (w 0xd245cf88b30e42 0x235444788d10c8a 0xf6c1ee866d0cca 0x30c2a188c907c6)))) (q (q (q (w 0x83e46082ad000a 0x83c2b687a70c91 0x232400380050a86 0x20cc07f88ab0a86) (w 0x11cc0a58762800f 0x2324381846f116e 0x1c07f88ab0a86 0x1b4c0a189e08297)) (q (w 0x1bbc50989310fb6 0xf7c4da804108ba 0x3fc455800507b6 0x162410a80071066) (w 0xf741f1814b0e3e 0x190c32088c51182 0x1254567400791aa 0x44c41940ff939e))) (q (q (w 0x1f2415680050a86 0x320c4a44005800e 0x1b4a003ca3d01f6 0x1442a856911d2) (w 0x52e33288d081f7 0x232207dc0fb0559 0xbbc021420f8cd2 0x1442a86af06c3)) (q (w 0xdc1e343e1918a 0x20bc67c8397054a 0x26f442187f119fa 0x191c439825f05de) (w 0x23545cf87210dba 0x2324156866511a2 0xf8c1ed83dd0cd2 0x1442a809d111e))))) (q (q (q (q (w 0x1b4a156c0fb1182 0x1d8c3ed81d31616 0xe2445584731cba 0xf745cf871f0de6) (w 0x215446083e307be 0xab40a58835000a 0x22aa07dc20f01f6 0x1442a846f0712)) (q (w 0x52e46480fb116e 0x114407880771919 0x323203bc00510aa 0x23a403b85690712) (w 0x1de00288550da6 0xf6c33189291aed 0x52c0028855013a 0x1e2c0738048841f))) (q (q (w 0x223c0dc81bf0f66 0x1260028855013a 0xab61248a291405 0x83c2958049126a) (w 0x22bc0a580fb116e 0x198c0a5404980ee 0x83e2e98ed48297 0x83c2e5903b1bf1)) (q (w 0x223c2df88d4841f 0x13940028855013a 0x21521edc249055a 0xcfc80280050672) (w 0x1dc45781af07b6 0x3ec45b80490fb6 0x1442a809d111e 0x22ac75f86d287b7)))) (q (q (q (w 0xf6c41a83e11cba 0x92429587010de2 0x22bc1ef83dd055a 0x1243ed81af00ee) (w 0x1442a809d111e 0x2342002c0fb116e 0xa82002c0050296 0x38cc3e140498586)) (q (w 0x1600284ba80ef 0x3af207dc04116c5 0x1f24002414b838a 0x25cc1989032800b) (w 0x19a42c78be88493 0x171a156c569049a 0x1bac21d8c232082 0x16e41fa83f70eae))) (q (q (w 0x189c12186690cca 0xab42b48c9d049a 0xbc410687c4855b 0xfbc51681f504c2) (w 0x15a460685b917d2 0xab411386270486 0xcc63328669049a 0xfcc33a82f103e9)) (q (w 0x2bd461186ea87b7 0xf9c21d863b1662 0xcc42c984a9089e 0x189c15683db0cca) (w 0x10ea126c569049a 0x113c25484010812 0xab612683e50ad2 0x177410381f51b95))))))))) (q (q (q (q (q (q (q (q (w 0x164c33483e50ad2 0x19942b4824d089e 0xa7c1038d8883eb 0x117c33485dd1c36) (w 0x164c0fa82f10876 0xfdc126844f0952 0x19942b482ad0cea 0x102421a840083eb)) (q (w 0x124c102429f87ca 0x18343e8840f0f8a 0xa7c6d083f50cca 0x1a3412683e50ad2) (w 0x84c1058c56853f 0xbc41758d8b04c2 0x117c2fb850b0cca 0xfec33a8da10cd2))) (q (q (w 0x15a4346829f07ee 0x82e0fa824d07ca 0xfec14fc6690ead 0xab60fa820b0b82) (w 0x1834207849303ed 0x7d412683e50cca 0xfd414f42eb855a 0xa7e0fa820b0b82)) (q (w 0x8a410486650c45 0x100414d8dff145a 0x118c2b4840d0dd6 0x9341f2829f05d6) (w 0xab40fa820b0b82 0x8242d786228453 0xcc430c8dca8663 0x103411486eb0b22)))) (q (q (q (w 0xa7c20082eb107e 0x7d41058279055a 0x7d62b4824d07ca 0x13e02781310309) (w 0x3cea024c2230091 0x3b1c77d41319312 0xddc81b89f68417 0x422c46c4229827a)) (q (w 0x183c11c424d8f1e 0x18aa13cc62f0c5a 0xa7e4ba868114ea 0xab633681a91235) (w 0x266c175c14913f5 0x192a198c641115a 0x27ec665849101e2 0xe2414483311336))) (q (q (w 0x408c4fd40f18c82 0x192419880f10116 0x329a078c641115a 0x25f40538a250d96) (w 0x3c44568395187e 0xcc6324899b086e 0xcc21edc66d1151 0x19044cd88ad05d6)) (q (w 0xbac55e8fd485d7 0x1002175c99b115a 0x34dc45443318906 0x266c55e81f687bb) (w 0x22b4175864111ae 0x86c2ca893887bf 0x69c1ed43e1842a 0x292c20183e087c7))))) (q (q (q (q (w 0x246a1f0c0591dda 0xf841fdc1a907c6 0x39f436543e18196 0x329c24883e10f4a) (w 0x3c443788d713f6 0x22b412f808b04a6 0xbac2e18437085e 0x266c1ef843911da)) (q (w 0x322a078c6410c92 0x10e44fd8491021a 0x1fd44cd864907be 0x27ea086c64101e2) (w 0x1fd408682eb81de 0x3a62078c64101e2 0x10440786e51932 0x34b461f87aa821b))) (q (q (w 0x181a1efc25f1276 0x71482b43e18872 0x135425a832c87ff 0x1b2c51c8330865b) (w 0x10ee1038dea8663 0xcac73080291c71 0x26cc3688b9517fa 0x6943ec4451800a)) (q (w 0x69629087890ec2 0x117e3ee904d0f19 0x22e444881c10ec9 0x246c47d8cd688c7) (w 0x215a23cc3971172 0x246a25dc7dd17fa 0x13f63228ed11992 0x3b445428c1710dd)))) (q (q (q (w 0x14b45ce45218c8a 0x3532296c0050a5e 0x4de076813711ee 0x41f2297c5690f89) (w 0x145c22e85150a32 0x6c41ee451780b2 0x64a28cc7cd0366 0x27e40cd813905d6)) (q (w 0xfee1fd87f48a87 0x22a228cc5190a86 0xe5c33582a50786 0x97c1c78947053a) (w 0x85416c808b1baa 0x2cc19385210c5e 0x286436e86d10e82 0x13ac09380d10e0a))) (q (q (w 0x241428c88fd1b7e 0x3f4191890d13f2 0x27ea1e1c94d069a 0x150409d8525157e) (w 0x69c3e6891b0fea 0x14860cd81b1037e 0x36fc22e86c3024d 0x23b42948949085e)) (q (w 0x3e46418d7d0152 0x22b44a08193129a 0x39dc09d8041023a 0x3f419188d71fb6) (w 0xab43fa40f991fa 0x1484454819b01f2 0x1f340d98d3681f3 0x3e629088a901f2)))))) (q (q (q (q (q (w 0x6c43e6813b1649 0xfec247866d1152 0x22a40e389fa855b 0x246c0d981bf0f9a) (w 0x3e407883fb055a 0x19945b083c281f3 0x6c40dd87cd1f16 0x266c0fa866d1152)) (q (w 0x71e07c890513f2 0x6fc3e68e771151 0x235c0e3891b0366 0x13f20e3c0f913f2) (w 0x23f40e387f507c6 0x3f407c890d0a32 0x9cc572857c81f3 0x11f44a040fd891e))) (q (q (w 0xab60fa8904838f 0x15a44a789690b61 0xca416c82150086 0xf0e3408975064e) (w 0x10c39380ab03f1 0x32da27eca39120a 0x148651c84010c76 0x18ec290848509a9)) (q (w 0x409c19745219472 0x7da2a1ca390e4e 0x113c2a189f9135e 0x148651c85690a42) (w 0x150e16c860b0b61 0x2e54020812307bd 0x28740c1458f97fa 0xc2c11c459f864e)))) (q (q (q (w 0x46a185c2a70473 0x13fc0ed90630496 0x9744a141db8172 0x52479c424b8762) (w 0x171e2b480428b7f 0x342fb8b4708b1 0x16fc24a85291e72 0x11f679c800d08fa)) (q (w 0x11f2294c1d10325 0x394365447da012 0x1ce08880728b7f 0x1494284848b0801) (w 0x3d3a284c00d0c3e 0x89c520447d88fa 0x181e07785208bc7 0x2ff2307c21b0165))) (q (q (w 0x20a30cc4b712b2 0x53e0a780850222 0x76c01284271855 0x13520edc0e520c6) (w 0xc0429640238046 0x1c2431685591e76 0x1a8434e841712ea 0x105e5ca8a1716d2)) (q (w 0x1d62310c0e509a9 0x140044627800a 0x18ce002867a8013 0x2c3232fc0050cf9) (w 0x141f6467b800a 0x19f600286de87db 0x1b9a346c0050d89 0x143384697800a))))) (q (q (q (q (w 0x1abe0028e088ce3 0x34a29cc0050a71 0x142d240d3800a 0x1a5600286948b4b) (w 0x2fd2361c005103d 0x1477b46c5800a 0x1b660028c948da7 0x138a277c00509dd)) (q (w 0x1400a44e3800a 0x1b7e0028a2a802b 0x14720aac00502a9 0x1400d451d800a) (w 0x16002826c8037 0x1c3a136c2291255 0x5f453446e788fa 0x15cc00d41df83be))) (q (q (w 0x15de2bb8b508037 0x92a216c17d0859 0x2746bb424b841a 0x1bbe6ca83de8dd7) (w 0x2ea096c4e70259 0x16dc2eb40bb8186 0x1ccc49087f28b6f 0x2ffc0d68fd08baf)) (q (w 0x3afc221470f9f76 0x61a221cc5503f6 0x123c292471b818a 0x13fc09f8da88e5f) (w 0x1e94393854f13f6 0x209c0ab473d87f6 0x1d5e05c817b02ea 0x1d5c3acc26f0075)))) (q (q (q (w 0x6bc3bc88a9006a 0x141448d8da9035a 0x2bac26a840109fe 0x66c46b89fb0926) (w 0xfec3d289e90fea 0x1a1c14947618e7a 0x16242e4872104a6 0x185c2c4c5650e7e)) (q (w 0x25b449c808b0436 0xec226845316aa 0xd404e875710de 0x6b40d787791152) (w 0x13fc282891b1b52 0x136c26a84010806 0x66c46b849315d6 0xfec3d289e90fea))) (q (q (w 0x1cf43b089fb0082 0x41cc3ce8562889b 0xfec3d284ff0cda 0xfd43fa819b11ae) (w 0x6bc7e288a888a7 0x1cf63fa84531236 0x45c0bd807904dd 0xecc1b480bd0236)) (q (w 0x66c16782cb105a 0x1ec426a426f9152 0x5e41ec8173022a 0x744fd80b90b4e) (w 0x11340cd826f010e 0x36a40d788a9006a 0x6b43bc81a90f4a 0x1cf43fa84531236))))))) (q (q (q (q (q (q (w 0x113605189fa84df 0x1bfc2008a6d13f5 0x36a4226c4d5089a 0x19b446b826f0af2) (w 0x114c226907288a7 0xfec3d285790fea 0xf72137c8d704de 0x9bc3bc81ab035a)) (q (w 0x6ac1ed426f8fea 0x66c2a3907287bb 0x235c2f6866d0fea 0x1fd41ee8778889b) (w 0xdcc35989f887bb 0x574043824510c6 0x46418b811f00e6 0x41cc25c86650ac6))) (q (q (w 0x10041ee866d003e 0x235c2f687f50336 0xf8c3d24073889a 0xa3a039c7f500e6) (w 0x16da08fc2af0096 0x98433182071dae 0x10d41fa8ec5134e 0x374c091897082bb)) (q (w 0xdce2c08338862f 0x25341b985c71271 0x20f418b8d9d0cc6 0x27445482ef067e) (w 0xc5e44682e300b2 0x85477682530fd9 0xc5c4128715018a 0xc5e44682e300b2)))) (q (q (q (w 0x246c334854b128d 0x27445482ef062e 0xc5e44682e300b2 0x9b446b8a7103ed) (w 0x20b413a882886e7 0x9b41b9835906c6 0x235c0d380370f4a 0x9d604e88a902fa)) (q (w 0xb8a1b9c3170115 0x10455d808b00b2 0x50c4fd43dd830a 0xd861b0888c87c7) (w 0x48c565804116f1 0x1dc1cb827b0c6a 0x22c12f838f0ac2 0x27446b817d062e))) (q (q (w 0xd8419f888d05de 0xc5e1f1837480ef 0x1f0c03b87f51646 0xf8c4954077911a) (w 0xd841ee87f486c3 0x48c1e286d50d3a 0x20c4495839704f6 0xd8604e88a904ba)) (q (w 0xcda1b9c37706e5 0x1fb21eec2ef11e6 0xdcc17783371296 0x20b41b0804286e7) (w 0xcfc03b835b06ca 0x1de177837706e6 0xc5e03b83170fe9 0x1fd418b80ed13f5))))) (q (q (q (q (w 0x3f7c1ba407780ee 0x1fd417788d7072a 0x1fd41f1807704ea 0x18b203bc07704ea) (w 0x158a13ac3490be6 0x22041dd43178bda 0x222c29e899713ca 0x125409181290a4a)) (q (w 0xd863058a3f0aca 0x23a4178856513a1 0x13146d7855885e3 0x1b5436d8a1913e6) (w 0x234008869486e7 0x13ea008c0290206 0x110a18cc5550632 0xf942f243bb8872))) (q (q (w 0x15a440d43e387de 0xff61fe87ee889b 0x114e43881af0fad 0x151e3fa81af1151) (w 0x7da2dbc92703ed 0x2fc413345c79376 0x99c44e82608bcb 0x7ec2e385b720ee)) (q (w 0x9860fb83e707ca 0x99e1308fd50dc1 0x165412c82431179 0x90e1f28c9d1e4a) (w 0x82433286690b71 0x154c1f782431e4a 0x7ec5588a050282 0x98413383f107e6)))) (q (q (q (w 0x90e4fd8fd903ee 0x28e451884ff01e9 0x10142738a5284c3 0x20741c58ab087cb) (w 0x7dc1f385e50086 0x11fc26443ef83f6 0x30e4319881301ae 0x7ac2d1805100ae)) (q (w 0x15e22d83e707d2 0x234c28a86271e21 0x1b8c61c86651026 0x10fa0f5c3e707d2) (w 0x145c4af8189012e 0x11140f586e501ba 0x1a1435b805708ba 0x15e20287030de6))) (q (q (w 0x31640e982850105 0xa9402085a30ab6 0x1c8434389b70526 0x191446b40838436) (w 0xfa404bcc391026 0x15c3d441eb87ce 0x7ac13088111dea 0xfbc2e280830b76)) (q (w 0x179437087fb08b6 0x22c7ea81fb07ce 0x94c0fb82430df2 0xa4c0f585a280af) (w 0x86c12980570d82 0x90c37c86e10ff6 0x3f542f2845b0116 0x15e0fb83e703f6)))))) (q (q (q (q (q (w 0x20e20281670975 0x116406282d912bd 0x1a1404188111472 0xa4c35e86c11426) (w 0xfa40fd86e50b46 0x116c04587fb0436 0x94c02b8097102a 0xf9c2f286e107d2)) (q (w 0x1be47ea81fb03ee 0x15e0fb8f150486 0x7da041c2111561 0x25cc39a40978c02) (w 0x15e02b81f7012e 0x25e3cf8f47024d 0x1cc40b3c00d00ad 0x11b4069800483d7))) (q (q (w 0x20ac4968685009e 0xe7c3c340058a62 0x22a108c88b1f52 0x7fe0ff8243a00a) (w 0x1a321cfc6d90e21 0x39440a43ef89da 0xfce7b687d687e3 0x9c223fc1a9123d)) (q (w 0x291404e8e7703f6 0x66c52288070e26 0x191473b87ba8977 0x12ec28c89f9100e) (w 0x1c4a23fc47f0366 0x3c423f44bb948a 0x1eec71f8f4c88ff 0x393c02e84bb032a)))) (q (q (q (w 0x6cc2aa819b03be 0x3f6c78c44bb88fe 0x3c69f805d16c2 0x6f60de819b1a7e) (w 0x361c248813f159d 0x12ec0de81a911ea 0x6f40d486e508fe 0x6f6333847f0976)) (q (w 0x15540de82f91da1 0xbe618c878e837b 0x205218cc1970f29 0x327c40a447f9a7e) (w 0x14565588c828977 0x6f60de866d1cc5 0x201a28bc95d0651 0x12fc458850501e2))) (q (q (w 0xdb475382008a33 0x14c60de8519003a 0x2746fc88ad04e1 0xecc1da8f828aab) (w 0x14c42aa455b8a62 0x66c2ad83d906d2 0x6f428c8203037a 0x263c2818d748b2b)) (q (w 0x156c2ca80e50172 0x156e0cd81bd0a32 0x21c056811509a9 0x2e40058033203a) (w 0xf641b48f1901ca 0x156c298819b037a 0x193433387c4822b 0x169c4278d031bf2))))) (q (q (q (q (w 0x27408a83b3076a 0x12f43dc41158a62 0x12f66fc82130c72 0x12f401984410405) (w 0x3ef433383ad06d2 0x66c0de8519022a 0x18e41c740338a62 0x146410282cb10c6)) (q (w 0x4560de80330a62 0x14c408a8e5b0015 0x1d6208ac0330596 0x5cc05583210c3a) (w 0x1ec282898f02f2 0x3a9c08d801f00f2 0xda410280bd01ca 0x2c2aa8f1880f7))) (q (q (w 0x6f428c811500f6 0xcc16585310336 0xeb41d98f8280f7 0x14c401982cb00f6) (w 0x342c0d1890e8067 0x19140f1407b93ce 0x4560d18e628157 0xcc00c411b8cda)) (q (w 0x341c5ff411b8236 0x3a3411b8d8682f3 0x281c4d087410b0a 0xe3c16c83250d9a) (w 0x166432387d704ba 0x1fcc6c687eb0436 0x5e404586411efa 0xcfc33587ef1b52)))) (q (q (q (w 0xf641b7809d00e2 0x1ec0cd811b0596 0x19b401981bd11c2 0x46c1d58bfe8237) (w 0x19b467783bc82f3 0x5e60bc811b0066 0x3f420f1c1a30031 0x5e401981e30cda)) (q (w 0x1c9c0a480c083c7 0x2ac1f889e9022e 0xdb400c81a3003a 0x36a403d819b037a) (w 0x19b401981e30756 0x7607881790236 0xdc47e881a317fd 0x15a03dc66d0066))) (q (q (w 0x361c4e289c90292 0x45400e807b01e2 0x7633680330032 0xce00681910fb9) (w 0x82454d80e50409 0xcc05e836900f7 0x747c7819b037a 0x3940ec40ab8cda)) (q (w 0x2f6336801d037a 0xdb408b824707b1 0x5b46cc857a8183 0x2b4060800b0072) (w 0x5dc0bd80bd03b2 0x747c781bd0336 0x27e201cc0ab0cda 0x747c78039075a)))))))) (q (q (q (q (q (q (q (w 0x4fc0ec40398cda 0xf43b640ab9f1e 0x45c01080ab02ea 0xed405e83cd1536) (w 0x747c781bd0336 0x5da010c0390cda 0x66c01c80210156 0x86336801d1f1e)) (q (w 0x2f408c842709b1 0x6f40cd861f0a06 0x19b400e80331f1e 0x3ef44fc40398042) (w 0x413c012836d048e 0x19b400e8f8f037a 0x27e2012c0390042 0x18dc01c8c770ed2))) (q (q (w 0x15e422a81730a06 0x3e3c01080330232 0x2f40128117079a 0x66c0de866d003a) (w 0xf4c0108039099a 0x66c05e8025022e 0x2e40ec4021837a 0x19b47c781bd0042)) (q (w 0x124c0ab401d803a 0x7ec0fc87c48043 0x27a43118021004b 0x8b40748a390cce) (w 0xf62019c1bd003a 0x45c03d831d00f2 0x28e4102809f0042 0x66c4f7803306d2)))) (q (q (q (w 0x6f400e80e9045a 0x148427e401d81e2 0xce3d881928043 0x3d3a01ccf651221) (w 0x114c43e403d8b32 0xa8c122886280f3 0x394137407b8542 0x246a04fc01d04fa)) (q (w 0x6c483d40ab8a8e 0x3a40cb8b250032 0x2e600e819b0326 0x1c4c0d8844b0255) (w 0x7405c813b1e3a 0xaca05cc19b148a 0x2f605c848f0c9a 0x1c4c0d885cf0325))) (q (q (w 0x74401819b148a 0x2eda060c19b148a 0x8140a98541017e 0xfa424180bd0182) (w 0x66c522801d0172 0x4ec1db86728173 0x30602b85ca817b 0x28e422581bb1949)) (q (w 0x12fc1f488910eca 0xcc2254115803a 0x13fc2b18b5d0076 0x22a019c19b01d2) (w 0x6ac401403b9d22 0x245208dc6e5001e 0x1214268413f87fa 0x55e24e8ad882a7))))) (q (q (q (q (w 0x22a0b9cd850115 0x3744453417580be 0x5e6072849882ef 0x33320bdc66319e1) (w 0xb2404541918cc6 0x25042a080fc837b 0x117c0ce88ad13f2 0x27e20ecc01d04fa)) (q (w 0x78e0ec80b98172 0xffc32380f900e1 0x13ec1af81b50ae2 0x76600e81d903c6) (w 0x66c52280bd0e4d 0x26c417d40bd803a 0x5e478c41e380ba 0x2f4482810b03c6))) (q (q (w 0x744f480211472 0x2e445681d901d2 0x27e42a082728043 0x7425f80371162) (w 0x2e60ec84ff0042 0x1e4323809f07f1 0x7401088ad0172 0x2cdc2df83f88043)) (q (w 0x9f40a0848f0e5e 0x27e010801d20ba 0x27c82986450155 0x740558641003a) (w 0x13fc5188110813f 0x3b7413082048173 0x66c01a80b902da 0x81201ac09f09fe)))) (q (q (q (w 0xebc01a84411462 0x27c27f80210336 0x2e62fc87dc806b 0x81407282e70045) (w 0x740cd80350172 0x8e04f84ff0042 0x464013801f0f39 0x2b405780a30ac6)) (q (w 0x740cd80e509aa 0x13fc25f88b10042 0x27ec2858a42803f 0x12fc458801f0406) (w 0x8e011809f09fe 0x8c458801f0401 0x7e04f84ff097e 0x7c4eb81db0235))) (q (q (w 0x27c00e819b09fe 0x13543208492803f 0x56c14b80688047 0x5c40ab84271696) (w 0x13441ca85630f3a 0x3a3c1c880230152 0x65c1fd8021027a 0x69404f845f0336)) (q (w 0x8e00e801f033a 0x9e37281a71005 0x28c05080f10b65 0x8c2be8ea50a92) (w 0x1994013813d1cb6 0x117c0ce81a5032e 0x27c010801d003e 0x6ec5df8e36803f)))))) (q (q (q (q (q (w 0x19c10282010406 0x200c0618115001e 0x66c010801f193e 0x2f64019400f803a) (w 0x1cba011c01f0042 0x19140788c9b020e 0x31fc4aa813905d6 0x74401800f0046)) (q (w 0x8400f819b193e 0x2d847eb85ce801f 0x327c007880312aa 0x740cd8021003e) (w 0x1c4c0118120801f 0x74401800f18fe 0x66c010801f193e 0x12ec2bb8192801f))) (q (q (w 0x740cd81b501d2 0x8e0078021003e 0x13ec23f81bf033d 0x7c007802319fe) (w 0x3e0cd801d0042 0x3f6400ec51519f1 0x327c02b82eb0272 0x3c6200fcfeb038a)) (q (w 0x860fd88ad04e2 0x7c1ff81c51a7e 0x8e46381c6803f 0x2600486e90861) (w 0x2502013c6d1064d 0xfb430a403386ee 0x2dc05a8421088e 0x15646728aab0c5e)))) (q (q (q (w 0x27cc3a081010206 0xc9c3678a070d22 0xd34021864905b2 0x289c47f403589e6) (w 0x27e3dd8897121a 0x22a05ac2bd0115 0x96404540b78572 0x2f6696808a8173)) (q (w 0x3bd419582d908ed 0x3c1c04540c38436 0xf2c32c87708203 0x1c12081c3551e56) (w 0x163c0454027804e 0x42e1ef808a820f 0x1312080c58f0201 0x25d43408a1304ea))) (q (q (w 0x44e089808a8223 0x261208ac98b0115 0x1bdc346411988f6 0x35740454095812a) (w 0x163c4ac898a8237 0x341f380c08243 0x55e15e81588183 0x5660f781ed0525)) (q (w 0x105a0adc70b1405 0xaec21d416d8692 0x6ee06e8c44833f 0x1c5a0eccf2317f9) (w 0x1ee20edc5670cbe 0x103c2b485210e9e 0x89c802907717c2 0x19a448d41e38ad2))))) (q (q (q (q (w 0x246c0b6886e845b 0x5b64a6892d0a0e 0x8de0be86691d69 0x91626e8bf3202d) (w 0x966264803f0e09 0x1472130c1270f11 0xd3c33f826f89de 0x14e4132427388d2)) (q (w 0x1d242368a030cae 0xb414942658e22 0x3543588671043e 0x6141558bdd01b6) (w 0x26cc36f8b191e0e 0x3dd413286dd0d0e 0x5f419181e30116 0x222c3fe887f0b02))) (q (q (w 0x56a016c88d0bbe 0x38ec0dd8f2b0786 0x405c446802d10a2 0x22b44fc841f11de) (w 0x3d1443e888b10ea 0x464306402d90fa 0x48c2d2860901b6 0x12ac50141198ad2)) (q (w 0x25d4384867d178a 0x1a8434e846d08d2 0x1aa43928119030a 0xcfc1a881ff17ba) (w 0xaac27280590b02 0x1684183415b854e 0x1b5c309841512ea 0x1c8c39c86770802)))) (q (q (q (w 0x46430483c51412 0x15a42c0812306fa 0x466323882b100e 0x18b431782390789) (w 0x1a7423689750daa 0x56c08c81850d42 0x128441582ab054e 0x16427284290c8e)) (q (w 0x160475d81e30116 0x15a45eb85df005a 0x27e4403841f11de 0xdf45ca4119915a) (w 0xf0c36b86a1096e 0x3aec622815b8692 0x107c47781190376 0xb445689f9100e))) (q (q (w 0xb62ab8fd10cde 0x1a845e141198712 0x23bc06e81111746 0x10e4122885117f6) (w 0xd240918b6883c7 0xc3c437876d05ba 0xea443741ff8736 0xeea0ffc1ff0c82)) (q (w 0x23bc0ff82398a56 0x2fe408c81e317f6 0x405401689f90872 0x246c06e830c83c7) (w 0x217c3528bfb11de 0x27e401681e310fa 0x37408841198232 0x12a407f8e128223))))))) (q (q (w 0xb422d84390232 0x19a4016cb8b13f2 0x2024286860c81ff 0x1d1a08cc5690a7a) (w 0x3fc0f1c56911d2 0x5f44fc802d0106 0x273c22640ff915a 0x7fe2b486090912)) (q (w 0x12dc122c3c30dad 0xfc26e828a84cb 0x99418781e10ac6 0x222c44388511c76) (w 0x3f90ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8701393908445070944922853961883671),(3,581901641568037315098830913650),(4,262470491963684835303855570950),(5,98967590600851),(7,1761313),(8,214036185039945389884543622185169514101459907418177551),(10,71946777681974601931646337049015083037),(11,9150643533480057020530),(12,1277980),(13,4132543599405718667321),(14,8080516170884261822615),(15,118208171581585),(16,118209983725714),(17,1917034),(18,1116999372296568946),(19,1544765462205054998),(22,614089292400855649749922218015),(25,1916987),(26,4746383458970722347661785047441430),(27,864778000343646241),(28,8486511185786645037089),(29,1085460979356147758),(30,1080983765457379431),(31,102033336005440981887321230596667824955871495130220231267585351702),(33,1917106),(34,8523287577596651708530),(36,1085494515534733454),(39,10551947481160811274251),(43,1400978),(49,69823841746828046554751146),(53,12215115830),(56,12214255649),(57,8301953654364767748129),(58,119858982264886),(59,102816619135090),(60,8265006138415519318049),(61,833264898855452814),(62,43221496398194943306489878),(63,9150449855604658192552),(65,1013430325769355422),(69,1425454),(70,708186330525489717430808944659),(71,127005874454574),(74,56826809262115181792102282274938617926),(75,6937178365188563638535128731017271),(77,511841506800300719987525046715560516452374),(78,1581239),(79,67707889543612267550670896),(85,1008911880251473953),(88,7932942212246935855218),(89,11437526309087280939033),(90,132503030833198),(91,873804443132731438),(92,102815948431406),(93,74961924054138411774369907),(94,842268248410013742),(96,15772434627),(97,7261870192064704909931283600498710),(99,1072111387911702669827462397966),(105,14351814606019314769930),(120,1761395),(121,118209782210706),(123,15705260215),(124,68173412179993),(125,986376289995956239),(126,71032693928104962286960754),(127,614089292400711531263110152223),(128,5801351034983334026245465115451414),(129,309521583406453126157295681561),(130,986406528108871734),(131,708172733762614003680923615263),(132,123707273224246),(133,1058448727105191982),(134,927848186470613007),(135,8670960626971792859293),(136,1042382087327481035551121268767),(137,8855495628299160141870),(138,96722736381093845670412320),(140,41210936229538910693161489344259833970),(141,1058470170803527726),(142,2039994),(143,11142189240628413808657),(144,4766829299326549916224033975959583),(147,12618117929805699014681),(149,1013428126544494616),(150,31133418915283602346598425),(151,129206509322382),(152,10588994101595125514272),(153,118209782145088),(154,282277532887434866873424109578),(155,7600882812768327278739),(159,8855446067260836151329),(165,788217356501598353),(167,557135586747643543626013876366),(169,972895731307823218),(170,386577386038335460941741772061737450971162),(171,8892366574258851537069),(172,166029410197518),(173,38383912832128113174204519543524810774),(174,72846451569883784362279086),(175,10589363421503380185110),(176,9150517408498885935224),(177,1080993118353334442),(178,1080987066072424472),(179,1597611),(181,96718677764131256539545629),(182,2765597333179099023251643939983248378749509658),(183,195611453197918226425913270294),(185,1085481321059459118),(186,113809185431598),(187,9150449838560012861473),(188,8486470661086244921458),(189,1121509567516909598),(198,1121496924475826326),(199,85222285762590),(200,1121509569798611008),(203,123709487775768),(206,864778000343957537),(207,8671005642625088069777),(210,864778000075456545),(218,1008911880117485601),(219,123709421101171),(221,837769592087765015),(222,132503030603822),(227,1917122),(234,9150598470542459920441),(235,15704719384),(236,26296202859673312393682958),(237,34458297014635613919461382),(239,1008893188419813409),(241,72544220187044317438074994),(243,70730241085243671794827379),(245,968374537145376934),(248,247723820377620494),(250,1058472921126355058),(251,13020520594),(252,13020586130),(253,1859730),(254,121510330515570),(255,71032915284526946693070962),(256,13020504210),(257,13020536978),(258,13020602514),(261,326708295050058285496685299771450795343919),(263,72846451511323793389117610),(264,5030498141343689653481935330533408),(265,98967590625448),(267,1121523315909517519),(271,10847144912192706764806),(276,12550643867),(277,71031476294353117611524250),(278,16174252128),(279,103367622153040725921095702),(280,8523238035801190350995),(282,86743637538542289527496718),(283,8892258490609593229343),(284,129207314800733),(285,10201489432),(286,71032915266509249380204658),(289,127005942538286),(290,97024819964834275916177430),(292,71032730817071915745009831),(293,8670811987840976789619),(294,708166387603330048300157231130),(295,1017927327789998195),(296,932344090925940851),(299,10994736881380184383498),(300,1764772678842738301465904967573526),(301,9150643509288452178040),(304,846809020918896792027456340023),(305,128654538801323),(306,4685536234389827135951622015025174),(307,127005875331218),(310,842273747042017394),(311,8276094665860160089348510792810521),(312,8338914727845095194738),(313,3925101312742167678799194081404364583195639833),(315,842273747243212914),(316,511804786755282129721090455014657052999714),(318,1008911880251703329),(319,11142342363015744405542),(320,136905305473168),(322,15906078861),(323,8892389092256384262289),(330,4868347815328519985966473950912544),(332,69823362131476081516896302),(335,127243907144476693860114454),(340,86441110935733452277014553),(342,127008694288498),(345,986390583647100986),(347,846820507706706249576388157522),(354,8634116675671562698867),(361,8296297847301297351307029624668192),(362,1085494515534741673),(367,11289920815357093109778),(368,72844680538322124993282214),(369,102816619053134),(370,100617462112370),(372,102816485367922),(373,118208171532412),(374,136351992635512),(375,102816619585650),(376,886431263569140129518645469254),(377,102816350888050),(378,837769598330101906),(379,819754100241612915),(380,927825092631863320),(383,36572404390318332344320032),(386,67706930236360894014677025),(388,1080966727188471920),(389,19442231328228242143259605249863049250),(391,105565599793213),(392,1008889883777048600),(393,5030631862445970836595770831593519),(395,8302025737250526199961),(396,118207701319704),(397,9150593986729276547159),(399,8855256894083166822423),(406,74961665952865759953879190),(407,1017933926738837618),(408,8154447287109207785622),(409,871584749101432061770966245408),(410,9187564043223227007144),(412,126456119107681),(414,8597025012095827361942),(427,66196584740194986375766131),(430,11474419802734741610528),(431,1008911879848984609),(432,1520418927859157533831215458902109078969913754629659926555),(437,8523418197380618772594),(440,12483526684),(441,794823699591872109683300106262),(442,842273745968218226),(452,1695927),(454,7121285486749087408273),(460,11806208973589243494429),(462,118210050646062),(463,7159938197743712403565036066562062),(468,299610809352780439751368302624),(476,131957100494945),(477,129207382008015),(481,127247965455200005283831830),(485,4464548965583463874585),(490,1008911879446331425),(491,1117019166056308833),(493,15100510272),(494,846779546632380530),(496,8670956121173276180594),(497,1117024664487215299),(498,255044967754003262176997089294),(503,117270269065098162682298440),(505,6862900449929494741025),(508,1008911880251654177),(512,116561924391106),(517,9150593972440189042721),(519,117661570236615),(520,126457663258823),(521,13023964330318157512736),(524,59822521789457141373682874577469112358),(525,6899870500373311791134),(526,61146921975065661993044060364001869858),(529,1040449175492542610),(530,103371238160766872184209430),(532,1523813),(533,547231159739103878495264227476),(534,8301854571868054609943),(537,8265105228602035347534),(541,8671005642625155195053),(542,123705662242846),(543,846853145309220564801958363154),(545,1058466873409659082),(548,1639378441399517228),(551,129207784546474),(552,71946777681972486200700469567958466566),(555,1080969473349263407),(556,124258908258418),(560,1085497266058690729),(561,1008913531800780833),(563,299616552525263421529146122272),(572,8265006138962322653245),(574,16107331696),(576,12470512453668838203410),(579,16624574865262352122691598),(580,120410819158130),(582,117112149532786),(583,120410953375858),(585,118211661160562),(586,120410684416114),(587,842266599142613106),(588,8486470661086043594866),(589,66498041368780108440174737),(593,7600923336368410181665),(595,1013430326775996573),(596,1058472919582457970),(598,972895730905170071),(599,1117016964952383602),(600,131957100642510),(601,8855256894083166642233),(603,11806461178467179749408),(604,1013430327178428573),(608,128655746375744),(613,15705047104),(615,931005871208527255603281461304),(617,85766269313055),(625,15052993577442018517068),(632,571992983282041853086264336499),(634,128658296512614),(635,9187518998432672481474),(636,1053968770467029063),(637,1008911879848075288),(640,14631256184),(643,1117015867252506713),(644,581898015048859899945064489075),(645,129207717347474),(648,1008911880117420065),(651,1364621477110136854),(654,1010265462141132823407404638240),(655,255035295166715121084143968278),(656,1058472920454709362),(657,886437612163876186140134916160),(660,869282149592907921),(662,2515308503280075556285756197109812),(663,9150643533478043730034),(665,119857237205085),(666,123159933321309),(667,9150296712868308394014),(669,886437612163849164542370693178),(671,9150449851753615007760),(673,124252666609715),(677,463043376060961994285355622414),(678,1085496714558021798),(679,986407080079573106),(683,13825949774),(686,1917109),(688,1058448728716075162),(691,194621209395299),(692,129208120270962),(693,63475173277808086433841299),(694,15436898419),(695,15705333875),(699,864793943195000865),(700,977399330331181209),(703,15705161806),(707,31435871654537908059422734),(708,4787218187493858706623236904632334),(713,1062978720179241074),(718,13208413748962376736809),(719,16926990841650492131721238),(726,257522661221303457866307723295),(728,134155586650226),(729,134154512908402),(730,1916979),(734,8338914727845632065650),(746,1116976280270217303),(747,41210611604507597074156980532410581022),(748,34155069282443334821085215),(749,130307833036989),(750,131957301805228),(752,1099002567986659442),(753,8523220017003560591474),(756,1085494518957351078),(758,1013429226861772953),(763,106665178718322),(765,134705409581170),(766,8634062628076712738963),(767,124808731189362),(768,1597626),(769,136905641074802),(770,846779544954364018),(771,8671010164365583343730),(772,1017933926604423282),(774,9150643533480191475826),(775,93696215596118192817561625),(779,1117016966630621298),(780,299607786041985620508739362830),(781,842273746773524594),(784,972895731106128019),(787,14942407690241203429452),(793,1823976541990764550),(794,66195846811884692344004763),(796,98968060395688),(797,8671010165468115255410),(798,1121524412870746278),(804,1917043),(805,8523382168583801094294),(808,13245307233810858565664),(815,1841990940500246534),(816,1013410532143898771),(826,124259109585010),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,1012721393541430119660534218762),(831,15089887040847405711394),(832,3449143),(833,299615645646426766220542205984),(834,3514655),(835,3547439),(836,1013410532143874201),(837,1121520566459342962),(839,3449113),(840,3514649),(841,842273747646120104),(842,222846737750257574251306500102),(843,1837523629186318408),(844,3416349),(845,869297544366366874),(846,3383583),(850,9150593972441799458873),(851,1013429226190348403),(853,14647165183078376472610),(854,986407080079966322),(855,15089589791726120427526),(856,3186983),(857,6899906535768945041562),(858,3186987),(861,10551974489564368805902),(863,3481903),(865,34456525915544701768908806),(866,1012721393541430119660534341646),(868,7121294495597609738408),(869,995413729243398294),(872,3547447),(873,1825612476385536330874805383479311),(876,8782530966035846037480816169443342),(878,3547457),(879,8782530970267713599941270992846879),(880,842273747109036146),(882,10604396574),(883,1966192),(885,1116999372498002066),(886,3383631),(887,8670811983991746445390),(888,3481935),(889,3514703),(892,15436234854),(894,69520134538887693346340978),(897,3514711),(899,986399381619105906),(902,7261716728910819203424703360581662),(903,1008908581716754465),(906,842274297670320242),(908,10551893412126692425745),(909,1288112508703596558),(910,31435871654542306642878486),(915,986406526230118514),(918,16644194424),(919,990912328974418034),(921,9150449851754554531870),(922,1917074),(925,963870386419859479),(927,15705358563),(929,1697910392007360544),(930,9150580471538992431218),(931,131957167505554),(933,72544220164526320643596403),(934,990912325082046578),(936,8486322008206566809616),(938,65893098771575330949005467),(941,54103894787536067051593742),(942,4766935777286371820168416515866738),(947,131955220938849),(951,8633950027639795433586),(952,36574286124867380379582496),(953,131956429406352),(954,1121520564580032626),(960,10201743384),(968,963870386016215063),(972,1013431426891710658),(976,134705007009907),(979,1080993118353318063),(980,222109000089699),(981,810744151738220686),(986,846779544618819698),(987,115462613713011),(992,106390084357094681826557981),(993,9150602976892477169778),(994,1117016964482875506),(995,71032952232058840738758770),(997,8043744285425212391538),(1001,888878731603387024313852297264),(1009,4422040710329475402731867395538966),(1012,1099002566443196530),(1016,846779546565165170),(1019,65893357062023359596052636),(1021,12215009334),(1023,12483444794),(1025,12886097984),(1027,16644595826),(1028,1080993118353596618),(1029,1098993770350174322),(1033,14630928474),(1034,15033581664),(1035,2398324453952106733582),(1036,1053945129088696474),(1041,119861063303371),(1043,136355885252797),(1046,98967590600828),(1047,8080516178031825715357),(1048,8670816494190054449266),(1051,6973711529761297465501),(1052,1058472370632253645),(1053,8560329705972183711912),(1054,1017916332539568242),(1055,1085496717980852429),(1056,1121523315976560841),(1057,8670956105778502721650),(1058,15053020595190619529226),(1059,1117015867454570701),(1060,1017933924859535474),(1061,134150553231474),(1062,8338910223695174844530),(1069,1008893188151312417),(1075,15704965174),(1077,990912327095312498),(1084,8265105217604838694970),(1085,765690009562390577),(1090,15704998013),(1092,968374537346556018),(1110,1523827),(1114,2271889873847502041422045460684834),(1118,98967590600871),(1119,1085466478256726191),(1121,23879015370781403396653070),(1126,72544220132991775053922418),(1127,74961555222844126186856562),(1136,869298093518168209),(1138,20106845326120700079711506580979965986),(1140,1017933924591100018),(1143,1753174),(1144,8302030249098034733250),(1145,846779546565009522),(1148,136352462159986),(1152,16376160370),(1154,1917146),(1156,990912328974811250),(1163,1042382087290659613793833115686),(1170,19647258430245742634549270),(1171,107214867447922),(1172,990912325216264306),(1173,842273747041992818),(1175,9150296712869919252510),(1182,299601136580988802734108131342),(1183,12618505239924549271567),(1184,1917114),(1185,6936818044912748806259),(1188,1058472920119394418),(1191,1058473471284396146),(1192,1117005965339533409),(1193,1117024664017289336),(1195,3383655),(1197,846779546565034098),(1199,31131869222130632009891854),(1200,9150621011627119288416),(1201,9150621011629736509529),(1202,19647258394225192691089440),(1203,8634112174271495790734),(1205,103366643605651),(1207,2941215),(1208,19647110820264355939172366),(1210,3449209),(1211,299615645461891771489036132384),(1212,463043376061025054576750100511),(1213,36574175493949131160223792),(1214,6899902032168378056819),(1216,3383599),(1217,3088671),(1218,26599578134303431016497166),(1220,2892063),(1224,4464580488031405129753),(1225,96718234826095207838384153),(1226,36573843430029008950460454),(1228,842261101920067731),(1229,1785971),(1230,131956026589296),(1231,11437445227251558137903),(1232,3481959),(1233,1058466873409683663),(1234,129207314800711),(1238,1121520566325100658),(1239,1017931725836279922),(1240,129206509478030),(1241,3547423),(1242,1058448728514674830),(1243,11142297321521979711530),(1244,1098998718152204402),(1246,8670811988390866919538),(1247,11806425149669892284448),(1248,1292558934397468686),(1249,13892698183),(1250,869297544567668850),(1251,8523220017003292156018),(1252,869297544567799922),(1253,711647914283884559),(1255,1058472916428152946),(1257,255041945144283810672975011862),(1258,990912328638914707),(1259,864778000343892001),(1260,1008911880251637793),(1261,8670956108524597166144),(1262,1013397337400287374),(1263,11437526296992653131814),(1264,8670843515787281645682),(1265,11437274089914821189654),(1266,136355885252793),(1268,968391028141899890),(1269,1044962122311065646),(1270,19647258394216945615552526),(1273,3514721),(1274,2892097),(1275,86322065391674),(1276,1786042),(1277,1196156),(1278,1445681871819423758),(1281,12987052816778924843040),(1283,3383607),(1284,36574286084320138514333728),(1285,2629943),(1286,19647073926779507122053142),(1287,2810167),(1288,255039526407083772286255489046),(1289,3449175),(1290,2810143),(1292,3383639),(1295,1040427732532715665),(1297,1891538234929102862),(1298,950359589014364275),(1302,8338910223695779127410),(1303,1589806406616612896),(1305,113262180835425),(1311,1117016967099867250),(1314,986406526632845459),(1315,8671010163818981802098),(1316,127008023109774),(1318,1085494517078286505),(1319,2941271),(1320,36572404367797585294180384),(1321,26599578080260235488075790),(1322,1117015863091757145),(1323,1040432130981970062),(1324,85766269542459),(1325,8634062633025789968498),(1326,1053928081825734717),(1328,13208413754460270542886),(1329,19647110820264355939139598),(1331,2398324455051618361358),(1333,14508844000472858901004302),(1335,10604142622),(1337,3481969),(1339,129206173802669),(1340,11806208971939372072977),(1342,871584749322576784880501506073),(1345,1695939),(1346,1035947773276839975),(1350,1080977172481187894),(1351,1544801199621603384),(1352,102816753819802),(1354,279800745413397015364444094489),(1355,13872496542762679066649),(1356,1400686012351053880),(1358,9150639008432972570679),(1359,19647258394225192691040270),(1361,72544220164525770350887084),(1363,990912328639144095),(1364,4464630027627306311705),(1366,87421510336535),(1367,13208332681418425950255),(1369,129207314800782),(1370,96718529974000387191210001),(1374,986406529451647123),(1375,950347492976992403),(1376,118211393175753),(1377,279794095952431733781381193750),(1378,19647258430258388293386262),(1380,990912328639144083),(1381,103915594293390),(1382,93469830922286),(1383,1058466323049865370),(1384,1085496717980688557),(1386,10551893412126692392977),(1387,972895730905194646),(1390,3449191),(1391,927843788423290895),(1392,1058469622188712090),(1394,1058469622188753101),(1396,1080969473349509184),(1397,118211594494102),(1399,842260551761551505),(1400,1080969475833340048),(1406,1013431422864801934),(1411,8892371075658583056529),(1412,1035928531555958934),(1418,8486186851289478258712),(1419,123617277192009961460531234),(1423,1013412731167121555),(1424,129207314800838),(1425,124806851977367),(1427,12986944727638752886809),(1428,299615645461810701747874029590),(1429,19647110851799450076315670),(1433,66796730598392923030765590),(1434,8486434619096563007647),(1435,120410617782426),(1436,10551929440923711389721),(1439,1945611670450126886),(1441,11806479192865420607517),(1442,986391685037965471),(1444,71032767710572707816292511),(1448,7084391984306607366177),(1449,8043600154838469697559),(1451,1013413832088191132),(1452,113810124972103),(1453,8892204438073652748433),(1457,986376289995956366),(1458,842273746773524627),(1460,26296202859679909463449626),(1463,1085494518957400233),(1464,842273747780182166),(1466,129204025581643),(1471,4612122915974116999197),(1472,36573843362462369485094944),(1474,1080993118353457354),(1475,1013430876934185105),(1477,12886425664),(1479,8486331036855090659496),(1482,10551929453568162258970),(1483,12618009843415447429145),(1484,118211594469399),(1487,13208413754460270772294),(1489,542278793642921171429886263318),(1491,116010826260627),(1493,102816686727334),(1498,1058466873409683661),(1501,1040449725315375251),(1502,534850550051423518200377278608),(1508,11806353092076122865689),(1510,2908499),(1511,824258249557745814),(1515,1085496717980950733),(1517,2292152473388800892537029227970585),(1519,13097638680886774136866),(1521,129206509478086),(1527,1040451924875927757),(1528,1058470170803519662),(1529,127008090284239),(1532,127007486197961),(1534,10551929453568162258958),(1535,12483543070),(1536,13893156879),(1537,932325396946477086),(1544,824246703410593939),(1550,16926990841650492131713038),(1554,14161338519),(1561,9150422813657874776121),(1562,12214755382),(1563,1116992773347090489),(1564,986403780672577695),(1565,12214558774),(1566,14631223350),(1567,102816485294234),(1568,819754099772031030),(1569,1013430326238896275),(1570,12483739702),(1572,123707272855606),(1573,986394433816969373),(1575,132503365746742),(1576,1058449279075868826),(1577,968379483269816384),(1581,1932165742687092768),(1583,8670987648019868508330),(1584,8670987648019868377263),(1589,1040428282691272873),(1590,103366643761299),(1593,67707852753721205614714937),(1594,711654512695975969),(1598,131953878376527),(1600,571996609764109550677863374870),(1601,13020586135),(1603,864795044317896860),(1605,1035946125889749142),(1606,8486488680436113793171),(1607,8634062628074900676755),(1612,106664373141646),(1614,1040455772025569454),(1615,968376734960574611),(1616,873792346625613975),(1620,1612398074918617126),(1621,1040455770481967273),(1622,8523413693780991590574),(1623,1058470171944542378),(1625,11031603344631304355874),(1626,8855495625550381531290),(1628,57128054056024804384047118),(1629,986404327542382734),(1630,8855495625552529318035),(1631,12885844032),(1633,8486511180284925698087),(1636,436899197472727065),(1637,8486470661088258408595),(1638,1080977173152276544),(1639,1080987069697228864),(1640,1008911877231206464),(1641,69521499588903459315114023),(1645,1117015867252736089),(1646,1008919576832778270),(1648,1080987069697146934),(1649,1080990368231374945),(1650,12987070831177165439005),(1652,1085496717980573866),(1653,1080987069696950302),(1654,26296202859679909463449614),(1656,1080977170870575134),(1657,981886981669904411),(1658,8855365002462174257199),(1659,7600923336362504347663),(1660,986391134678106271),(1661,986376289995923603),(1662,873795096478564498),(1670,864790096045736000),(1672,842260551761551502),(1673,1008919579114733632),(1674,36574286124867380446691360),(1675,8670987630975357657242),(1676,986399381686542483),(1677,1040455773099507878),(1681,8486466157489234174016),(1684,101716571013289),(1688,1008893738108059706),(1689,136355549806775),(1690,131955220955153),(1691,12953026656),(1692,1080983771161567322),(1694,9150566928848098377817),(1697,788217355763310608),(1698,1053962723422486682),(1700,986391685037899935),(1703,15503441950),(1705,8486322025807343861928),(1707,927825095786635288),(1708,842268247806033966),(1709,64684246684888853013266578),(1711,8486511167094544711713),(1714,8892141388779454971934),(1716,1085496717980590253),(1717,124807120396443),(1718,127004197232670),(1725,1008926173902381086),(1726,1058466322848080019),(1728,96722920871102612439957536),(1731,14631026718),(1734,1058472916629209118),(1736,34154552733070276633559054),(1737,113262784815201),(1739,1008921775722152029),(1742,1080969472007086127),(1743,7600878300365559554063),(1747,119860592877646),(1750,1058466322848276625),(1753,113259362353249),(1754,871584748658485019619367772192),(1755,6826088033726422458510),(1757,108202698242195238399959087),(1758,8855473083357954695207),(1759,1035941172315086919),(1760,103916131229846),(1767,1035951073422876774),(1770,1117019159747502185),(1771,824246703410593945),(1773,1080993118353195178),(1774,14631419982),(1778,981871590655615127),(1783,873801694353744026),(1787,113259362353265),(1788,124806650757288),(1792,13577312604388730609711),(1793,8670843516337842946223),(1798,60148524160373325248086104),(1800,12483493912),(1806,100615582834718),(1807,1040432681274720431),(1809,13208413754460270772262),(1810,792352958149339777467081490464),(1811,1040437628540108969),(1812,66195846802871445708161179),(1813,8486430102296889712670),(1816,1062978719843836079),(1817,8375664084311025746090),(1821,9150449853955188408377),(1824,14362239062),(1826,8486430115490425069607),(1827,14508844018487257410486286),(1832,7896044219949998620695),(1833,38219483530618670629929661365341126678),(1834,9150620988537844391975),(1836,1917111),(1837,102816485187731),(1839,100949106358957323512569887),(1840,11437373169657520111647),(1841,1835104),(1842,15705309280),(1843,15034171488),(1846,131953878761569),(1848,11806425149670160719904),(1849,26296534901072137126412313),(1850,1085496717511073962),(1851,873804443132616861),(1852,129207784317098),(1855,8265069173412978876431),(1856,23878056036510077672480790),(1857,15436562534),(1858,8486213926217247629345),(1866,8080547705979137163423),(1867,1085494518957334697),(1871,747805852612901954708832616486),(1872,1035941176475836487),(1876,87421711753363),(1880,129207314800655),(1881,720663362091032723),(1882,8265069192108837552161),(1885,16643981371),(1886,788217906391629969),(1887,1058466873409659027),(1890,1085496716705767594),(1892,1058466322848276639),(1894,8855364983772758269967),(1896,14630977560),(1897,8670987648569691291822),(1900,113813010768017),(1901,103916131229862),(1903,119859653353536),(1904,14631305280),(1907,6973711533059362496566),(1909,7084391996402779259034),(1910,14206428078128464511811598),(1911,96768164479022),(1913,16644522104),(1914,108202661326189092844003375),(1917,39881383643388025501506792008601681967),(1918,26296534923593984359268377),(1919,1058442131310518414),(1920,8265006121922577219617),(1921,113258020085857),(1922,131955220775009),(1923,10551893420373096783894),(1924,86441406191725022686732313),(1925,824254950418817166),(1931,9150621011632421527616),(1933,1080949679992610877),(1935,299601136580997818180438376462),(1936,100616455241785),(1939,11843201539279130247199),(1940,240186664156269352916145717279),(1941,37783396393906147640672288),(1942,96722920708922994317451296),(1943,986401580642426958),(1947,13825368142),(1948,16107651184),(1949,12987070831177367224352),(1951,1008909131405549664),(1952,702640713217089569),(1955,8855473096552094556231),(1956,16108044400),(1957,113643491624268673533354039),(1959,16107913328),(1960,6973711525362110013470),(1961,9150512907648506642489),(1963,1080977172749623354),(1965,9150666051479267647654),(1966,702645114417717281),(1968,131956429406354),(1971,1116998272919207993),(1975,931005871798895159290219675704),(1976,136355146842232),(1981,128655344189494),(1982,15704768542),(1983,9150666051479267721362),(1985,102266662387880),(1989,14630912016),(1990,15436824678),(1993,119856432029793),(1997,846820506821127387566534443087),(1998,981883686357368922),(2002,1035919732711039073),(2003,98967590600819),(2009,131955221282913),(2011,1080949679992873053),(2013,12483428368),(2017,12953026672),(2020,255042247670909137507758366745),(2024,15033909344),(2030,8671005662962629926983),(2031,873798944500736151),(2033,986394433817034909),(2035,12618009843414642122777),(2038,15033327712),(2039,123159932985440),(2046,106665178751155),(2047,945838393240854617),(2049,1008923972597653593),(2052,16107069552),(2053,16643981427),(2056,460569009612024922585177374778),(2059,9150593984536695742522),(2069,16644784248),(2070,16644915320),(2077,1085468127255675049),(2079,123159127916668),(2088,1008886585242165273),(2090,123159127752817),(2094,1008911880251736097),(2095,1085463728604979342),(2096,16926990787607296603275286),(2098,11806425149670160793647),(2099,96723215973969593341706272),(2101,8671005645374336917646),(2109,968379483672469568),(2111,1400667868462891030),(2114,7084369463005371957271),(2116,2398324453952576544793),(2118,10551893420373029634070),(2120,34154552728566677006180377),(2122,2312442301262406305528384630046738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c622834904c9 0x56c08441e19d76 0x46401f8ebb03c2 0x19a4306847b092a) (w 0x9c447781bb03fe 0x27e445680ff0ad2 0x2fe43cc403f805a 0x20c01f84390776)) (q (w 0x2e2c0be89f9005a 0x1e432380aa805b 0xc5a01fc02d02fa 0x1d3428540798a82) (w 0xfc04180190a82 0x27e40be802d0342 0x1472016cb8b115a 0x11a4236869709da))) (q (q (w 0x7e40fd832e807f 0x36606c818681ff 0x208208cc72711dd 0x25020adc1ed04fe) (w 0x3ac40c241bb805a 0x8b619c822c83c3 0x1d344fd4265929a 0x9943e6866f0a82)) (q (w 0x4a44fc88ad0376 0x37408c4129911a 0x31141a48ac5018a 0xe041be8129129a) (w 0x22b409189f9111a 0x4a648b86d68233 0x2f3a13ac9b10801 0xde42cf428b85ca)))) (q (q (q (w 0x32342854297924a 0x172c47480568543 0x230c5cf842f0aca 0x2b7415088ef080a) (w 0xe242ab81850d42 0x23a44fd42b99282 0x1e9215dcb9f0aca 0x60c59c80c50516)) (q (w 0x101415d87211366 0x3c2c1508f8311de 0xae402089cb1dfe 0x251c2ec808b0cde) (w 0x25344a08557045a 0xe24403888d1272 0x46445681bb02fa 0x374117422d93f2))) (q (q (w 0x8e611c8a028543 0x8e438889b303c1 0xd245b488ee83c3 0x10c7bd827105b2) (w 0xe6215cc73f1ee2 0x15641b887110dba 0x10dc484852b0a8a 0x137427f85791236)) (q (w 0x32c47787a50a9e 0xd2414b80c501ba 0x22344a688d710de 0x4644fc822d0572) (w 0x1ffa08cc8ad0376 0xce47e8422d991a 0x189c3d442979116 0x2b74263853b08d6))))) (q (q (q (q (w 0xae643f86a11426 0x125436983610b65 0x3e0c172810d0112 0x1047dd8f0b1dfe) (w 0x3ce415c818715aa 0x5f4403850f0cd2 0x190c441888b0ffa 0x8b44778ea110ee)) (q (w 0x1092086c8850712 0x274c350842f1426 0x220c086808b1e0e 0x8b44778ea110ee) (w 0x1ffa086c3890246 0x211215dc88305e2 0x1bcc22e802f0cf6 0x1c8438f846b1366))) (q (q (w 0x143c3348f390576 0x23bc75088770ffa 0x22116c389045a 0x2622e8445005e) (w 0x43406281810459 0x222a017c643052e 0x30cc492410d8672 0x150406280eb061e)) (q (w 0x3f4407e8ae50d96 0x2214403848f021a 0x22b408c89f9005e 0xae479c410d8376) (w 0x21dc32181830cd2 0xaea0c0c3891d42 0x4042116c6a115ba 0x3eec045828b1dfe)))) (q (q (q (w 0x61438c804115be 0x6040628e51045a 0x4344778ea1052e 0x22141c48877005e) (w 0x22b408c81bb1116 0x22017c17d13f2 0x191c017400981b6 0x5e4010402f8232)) (q (w 0x84432c83ca8043 0x222c43e80211c22 0x14ea010c52b10a2 0x100c36a89570cd2) (w 0x23c418786ad096e 0x1cfc1f080210a82 0x6ec138872f0aca 0x21d445689f90232))) (q (q (w 0x48c01788511116 0x345432c83a88043 0x21f480b810d9e56 0x9620c0c8ef1116) (w 0x149c23d84391d42 0x84606e85410a4a 0x87421f86af0df5 0x281c5598e611d42)) (q (w 0x5436a80410e0a 0x1ebc25b8619024a 0x6044428211061e 0x48c01088ef01ba) (w 0x22b44fc850f0232 0x6ec441888b0ffa 0x560178e3b10a2 0x86433c808911f1)))))) (q (q (q (q (q (w 0x41842cf83a1074a 0x21fc43a8119124a 0x38ec42888830ffa 0x6ec01788ad002a) (w 0x24242a287ae8043 0x15e443e843716fe 0x153c3c384dd09fe 0x1cfc01080c50196)) (q (w 0x46445681bb04e2 0x38ec428887513f2 0x19a47b74021805e 0x2494350865912ea) (w 0x23bc0c080dd172a 0x214471d80150042 0x191c0dd802f0232 0x5b447740158232))) (q (q (w 0x15e456b84008043 0xb941108638805f 0x2e8a044c3370676 0x2ff208cc1830246) (w 0x545c541259d62 0x5b64ed8ab2802b 0x6062478aeb0eb9 0x6ee26384dd0971)) (q (w 0x84600a81af1cc5 0x15043a6850b1281 0x84404188ad006e 0x2e2c00a817d13f2) (w 0xd1415a83c8802b 0x15602a80d88107 0x3662b48a3f0e8d 0x846403866b1282)))) (q (q (q (w 0x84208cc9890231 0x84633389f9115a 0x10e411c84e50231 0x8661f583e28233) (w 0x121c0c4837f1381 0x7fc5eb84008313 0x37408c421d8ad2 0xf8463e88ec845b)) (q (w 0x3bcc08c8f0284b3 0x3744a388ef023a 0x27e4091825911de 0x3114323864d0066) (w 0x1c7a12cc09d1cc6 0x15e42c18bb518b6 0x136c7ff8e110806 0x123c06280cb0a9e))) (q (q (w 0x155a14bc11d1de6 0x2e7c23784031642 0xa5c0c186a115ba 0x3a0c79c8dd51de6) (w 0x27413883eb0aca 0x155a15ac11d0422 0x3a0c779822f0232 0x284c10888ef023a)) (q (w 0x23bc06e8b950d42 0xad673189f9056a 0x21b447781e11519 0xad442f885d020a) (w 0x474329864704b2 0x786019809d0c9a 0x32a20edc1f303b5 0x11bc72241f38436))))) (q (q (q (q (w 0x17c5598cf284b3 0x5f43878f391466 0xad60f086470066 0xad4045895f1d05) (w 0x3c47780dd0422 0x7840bf809d00e2 0x5fe73183830702 0x3ce44868dad1465)) (q (w 0xad6731817d0e1e 0x298215cc2111d05 0x119420184c7149e 0x2acc4ce85010636) (w 0x86c0c4804115be 0x23bc06e817d0572 0x47404e8071001e 0x191c15a808b02fe))) (q (q (w 0x19ac01981e10ca6 0xca417e86c28067 0xa410d80530656 0x9c42b282968053) (w 0x37447788ad13f2 0x2144108888310ea 0x5fe019887d013a 0x48c0528fff1665)) (q (w 0xf8424789090ffe 0x27e421c811911de 0x222c43e817f115a 0x21f47ab8033023a) (w 0x84444188870b32 0x2504019811d1116 0x15e4256802e814b 0x61a017c401080e)))) (q (q (q (w 0x26cc36881830052 0x1d7c02f812e82ff 0x4be019887d035a 0x131423d89f7159d) (w 0x15942c2871f0e06 0x86c4fc850f1da6 0x221c2cc812f0116 0x405c44582111106)) (q (w 0x3c47780dd023a 0x2941f9809d10a2 0x3d5c019817d10fa 0x19ac4a0803310fa) (w 0x15b45f840338cda 0x2acc601805f092a 0x241a02fc439159e 0x296481890b1c46))) (q (q (w 0x4be0a28d7d0325 0x27e44a0866b0e8e 0x1d1a0a2c03317fe 0x1244310417d948a) (w 0x78652287fe8313 0x84638286d10c1d 0x51673181451f65 0xa5e3078a0f024d)) (q (w 0x364a0a2c66b0289 0x51446588b91506 0x2fcc4b141458cd6 0xcc5ff42b589ba) (w 0xcc0e88e6c8067 0x1e3a019cfd1028a 0x336a0a2cb971f36 0x19ac01941d1856a))))))) (q (q (q (q (q (q (w 0xad667d87468067 0xae630785990f3d 0x22a15dc1fb1efd 0x97c04542218442) (w 0x19e144806684bf 0x22a14ec29d0115 0xb1c04542bd8586 0x98e14482628587)) (q (w 0x22a151c2a30115 0xafc0454227844e 0x16e02d808a857f 0x1a214dc29b0115) (w 0x18404540698512 0x88e111808a80c3 0x22a160c2c10115 0xa2441d42c79596))) (q (q (w 0xb2e14486fc8593 0x22a16eca4d0115 0xa2464e42e59932 0xbee635808a85e3) (w 0x22a17ecd650115 0x34a4045430799fa 0xc5e630808a861b 0x22a18dcd690115)) (q (w 0x350c0454321936a 0xd8652b808a869f 0x2e3a1b4c6c90115 0x38cc045436d8512) (w 0xdf674b808a86df 0x3b4a1c0ce290115 0x40ec04543838512 0xe8614488188737)))) (q (q (q (w 0x22a1d2c2890edd 0xa2458443b39d7a 0xede1448cca876b 0x22a1ddc7ab0115) (w 0x158404543bd98a2 0xf4e68b808a879b 0x22a1ecc4f10115 0xc2404543df906e)) (q (w 0xf8e718808a8613 0x22a1f3ce030115 0xa242fe43e99aa6 0xb5616a808a87db) (w 0x22a1f8c6350115 0xb8404543f39c3e 0xfee1448cac85c3 0x22a1fec41b0115))) (q (q (w 0x1bbc04543ff917e 0x1056655808a880f 0x22a20bc9bd0115 0x2d6c045441b966a) (w 0x108682f808a883f 0x22a212c9e10115 0x1e9c0454427938e 0x8ae115808a8863)) (q (w 0x22a118c2310115 0x18c045425b84b6 0xbb6176808a80c7 0x22a0b0c1610115) (w 0x287c04544378a9a 0x55e0ab808a887f 0x22a05dc0bb0115 0xa2411e4305860a))))) (q (q (q (q (w 0x93e127808a847b 0x22a003c0070115 0x924045420f841e 0x126024808a8493) (w 0x22a220d06b0115 0xa2409b443b8876 0x11162f1808a826f 0x5720a5c14b0115)) (q (w 0x1ec045415d8512 0xa26713808a80f7 0x22a090c1210115 0x22404544479d92) (w 0x22e0cf808a8113 0xa420cfc00f11dd 0x302036c06f00da 0x66c6ad406f87d6))) (q (q (w 0x19b401940c1801e 0xfae00a8bfe8067 0xc14172444b8066 0xae45078096860b) (w 0x3acc18240979266 0x6fc188841f1e82 0x100c5cc42b98336 0x107e4f98238860b)) (q (w 0xba226c0330cdd 0xcc5c5445393d2 0x1b6c20f853488ab 0x1f3452c83990752) (w 0xacc1f043998692 0x23bc43c810c8567 0xd2444682b307c3 0x2422159c9f9115a)))) (q (q (q (w 0xbac0ae8ac10662 0x29e47dd415d8872 0x4ec388805f0dba 0x57447783990472) (w 0x27e422382b30c8e 0x112c0198015115a 0x57622a8349089a 0x1bc39380ef11f1)) (q (w 0x3ffc5bf837081df 0x123c077818b0276 0x22344fc88ad03c2 0x62e1a483e081df) (w 0x255c1948305155d 0x62a0f0c21b140e 0xd24225888d01de 0x123c64540ef88aa))) (q (q (w 0x62e4fc88ad05d6 0x165c0e282850bd5 0x3e944ca80850102 0x6f402d8421042a) (w 0x141c2388dbf1f76 0x3a0c2ab818b11de 0x7c7dd40818c8e 0x1b5425b8a79061e)) (q (w 0x9c4247856503c2 0x22b41a483230066 0x286404a408593f2 0xea450486d50956) (w 0x3c7a04ac349096e 0xde41bd81c501f6 0x11a42368095061e 0x141c2388dbf1f76)))))) (q (q (q (q (q (w 0x20410d808511de 0x27e428780ef0c8e 0x22b421485571d06 0x1134225803302ba) (w 0x2067e884550692 0xae40b3803b08c5 0x21624a856a8077 0xca416c80c513f6)) (q (w 0x25609d834913be 0x35c2528bcd0901 0x131c261862d0ace 0x268438187411dea) (w 0x35e36686cf140e 0x31432380850ffd 0x277c194809505b2 0x17c2ab8ea101ae))) (q (q (w 0x3eec10d850f0276 0x22b474189f906e2 0x7040df83110076 0x139422a83490372) (w 0x112c01980150b76 0x3f44040819f089a 0x73c15a40159de6 0x17e69182608077)) (q (w 0x20609384eb151d 0x24c44381db1c45 0xca41bf80130056 0x86c4db8a510522) (w 0x1b544ab8a071302 0x27e2009c3490792 0x10140404085888e 0x5f42af80fc8103)))) (q (q (q (w 0x2142ab808111de 0x3ce401d85991c22 0xd244fc8601115a 0x4a01dc66908aa) (w 0x11544568f390562 0x16ec741803b0cd2 0x155a009c44b002a 0x166470884470102)) (q (w 0x115479c82b50692 0x66c3008e8313f2 0x19a42258013033e 0x1a1c036403b802a) (w 0x3b642c28fbb0e42 0x27e41c184390aca 0x31402089dc80db 0x11cc59485871f76))) (q (q (w 0x166403685571d42 0x3ce410d83490562 0x112c00a8e8308aa 0x19a401d8013033e) (w 0x110a009cef3002a 0x4a00ac4391012 0x114c3d24013823a 0x6e26f801a8077)) (q (w 0x4ec2928abf0a15 0x12a2036c1c90a82 0x66414d808598be 0x1c00b8d1b184a) (w 0x181c4e78a3f0016 0x15a418d837d11f2 0xaec51f81f4800f 0x1e2b480070cde))))) (q (q (q (q (w 0x27e200bcfb31fa1 0x1c2b480170706 0x22b46c68323124e 0x5e0198013005a) (w 0xb2410482f50a5d 0x87430685a9092a 0x249c003856903fe 0x27e4019802d1b1a)) (q (w 0xc8c00988ad002e 0x183424a88f8802f 0x249c00b81f503fe 0x4e45683230026) (w 0x25d419285430c59 0x5e388870b0da2 0xb610a8597129d 0x4a04ac23f1179))) (q (q (w 0x173420e4013823a 0x3ee24689ac81df 0x62207ec49508b1 0x4c4a0413b8a0a) (w 0x5761b583fa8027 0x205a0b3c50517e5 0x1e943fa84650082 0xc8c0b3815d081a)) (q (w 0x5f6204840082cf 0x24a2009c01300d5 0x16c20c5c495119e 0x6e648081fb03f2) (w 0x706019811d0cdd 0xce019811d07d5 0x1bc08ec18b11f1 0x1cfc47486ea8317)))) (q (q (q (w 0xcc45680130316 0x70433288ad100e 0x4e00980328317 0x2d8a0c5c18b13f1) (w 0x7d20e4c1c900ce 0x25040c581c103c6 0x62c10c8013115a 0x3ad20c5c1c10cca)) (q (w 0x11a413741c199a2 0x7fe82884fa83c7 0x229c44c87c11151 0xcc456811c8433) (w 0x62c33189f90026 0xce1bb80138c02 0x476009856d0861 0x10e438381fb0235))) (q (q (w 0x10e408d856d0026 0x1094009418b8026 0x8740a48746843b 0xff208ec013023a) (w 0x4a11ccc750346 0x8e4009423f9896 0xe545128d448473 0x4a130c013187e)) (q (w 0xba4009426f85ce 0xa161d7801284e3 0x4a12ec25d0025 0x17dc009425f84be) (w 0x5260a480128567 0x4a0a0c1410025 0xe2c0094147828e 0xae61c38012856b)))))))) (q (q (q (q (q (q (q (w 0x4a09cc1390025 0xeb400941438286 0x4f609e80128593 0x4a173c38f0025) (w 0xe4400942e98726 0xbd61ca801285d7 0xb7a12bc03304ad 0xbbc00942df8066)) (q (w 0x2e605c801285df 0x4a182c3ab0025 0xe1400942f385e6 0xc461d88012861f) (w 0x4a198c9990025 0x2d24009436b963e 0xdde30d801286e3 0x4a165c2cb0025))) (q (q (w 0x2b2400943798e0e 0xdf624b801286f7 0x4a1bfcc6d0025 0x1dd40094383996a) (w 0xe1e6a48012870b 0x34c21c5cb650025 0x3444009438f8066 0xe4e3da80128723)) (q (w 0x4a18bc3170025 0x2f400943218642 0xe5664f8012817b 0x4a1ccca910025) (w 0x1a4c00943a98f86 0xeb635980128757 0x4a1d7c96b0025 0x1fc400943b18fd2)))) (q (q (q (w 0xfae38a801287c3 0x4a1b4c3690025 0xcc74f43fb9a32 0x103640580128813) (w 0x4a20fc8310025 0xdbc0094421907a 0x109672d801286df 0x4a214c8430025)) (q (w 0xe0400944439092 0x111e43580128703 0x4a225c0330d29 0xcc09a444d9e5e) (w 0x11566ac8012826b 0x4a143c2870025 0x3d44009445d9e7e 0xe361c6801288bf))) (q (q (w 0x4a231caef0025 0x37bc009446b96a2 0x11fe6b5801288ef 0x4a240ceeb0025) (w 0xe8400944839cee 0xe961d280128743 0x4a242c92b0025 0x250c00944878fee)) (q (w 0xef61de8012891b 0x4a1e6c3cd0025 0xf4c0094497954e 0x1276417801287a7) (w 0x4a250ce950025 0x1a6c00943df87be 0x12a67738012894b 0x4a184c3090025))))) (q (q (q (q (w 0xf9c00943e387c6 0x12ae4ad801287cf 0x4a1f6c3ed0025 0xcc04d40b7816e) (w 0x12b661c80128137 0x4a171c2e30025 0x2eac00943f187e2 0xb8617080128977)) (q (w 0x4a25ec6e10025 0x23cc009437586ea 0x130e4be8012897f 0x4a262c0330cf1) (w 0x2b44009411b8236 0x13465b88012899b 0x4a26acb450025 0x25e400944d98a96))) (q (q (w 0xff61fe801289bf 0x4a022c0450025 0x26bc0094115822a 0x13be4dc801289db) (w 0x4a13bc2770025 0x105c0094407880e 0x13c64e28012882f 0x4a27ec9c90025)) (q (w 0x10c4009433d867a 0x14067f180128863 0x4a115c22b0025 0x28b400945038c7a) (w 0x8c611880128a0f 0x4a12dc25b0025 0x18c00944af895e 0x143661f801280c7)))) (q (q (q (w 0x4a1abc3570025 0x58400942ed85da 0x145667c801282c3 0x4a28cc5770025) (w 0x129c009415782ae 0x2c60588012894f 0x4a1cec39d0025 0xa6400940bb8176)) (q (w 0x43e08780128533 0x4a127c24f0025 0x92400941138226 0x14767fe80128493) (w 0x4a114c2290025 0x2af4009426d84da 0x110622080128a5f 0x1142085c10b0025))) (q (q (w 0x11e400944518066 0x41e083801288f3 0x4a125c24b0025 0xf74009407780ee) (w 0x14c6302801287bb 0x4a008c0330021 0x7400941018202 0x4e0908012803b)) (q (w 0x4252014c0330051 0xcc0bf41218066 0x5fe56683ba8067 0x3f205ec50d017a) (w 0x22a207ec1f70566 0x3f229cc6430692 0x110c02b40fd8e7e 0x150e08e81c68a77)))))) (q (q (q (q (q (w 0xb8a2a3c2b30085 0x88425d454988de 0x97c021422186ca 0x152e12f864886cb) (w 0xd961b2854d8566 0xb9c17a85e707e1 0x21a2aac56d07c6 0x19ac1df817102d2)) (q (w 0x2c1bd829d0482 0x143403280af07fe 0x21e08583bd0986 0x155404385e70701) (w 0x150c0ab856d07c6 0x1f62043c18b06ca 0x26cc1e38853172a 0x8141df41718dba))) (q (q (w 0x5241f882c30aab 0xfc617382f50282 0x9c417983ff060d 0x150c0ab808707e2) (w 0x10449e408786ca 0x5fc17e8d0d1882 0xb0e15e82c3054a 0x18e217ec0870c91)) (q (w 0x10c13882f30402 0x150c0ab808705fa 0x55e33389d8810f 0x1214170856d0491) (w 0xb9a124c25f079a 0xe0405a83ab0aaa 0xe6c24e82490292 0x92672c809d04be)))) (q (q (q (w 0x266c043c0870a86 0xdf40fc82f485fb 0xe6e15a804283f3 0x3e4a1d5c2b305cd) (w 0xae402143f182ea 0xffe23f8de48573 0x21c7a783f10881 0x34e21f8c087120a)) (q (w 0x21c24ecf050c8a 0x10408543f187e2 0x60e0c181870246 0xfc604383f11ccd) (w 0x60c062845316a5 0x4c36a88ef0d3a 0x19ac44b8349022a 0x150e12f8ec510ba))) (q (q (w 0x60c06280cb0075 0xd2408a86d50d3a 0x19ac45480211152 0x150c091864510de) (w 0xfc4762899b03f2 0x361c12f8161010e 0x861f88663010e 0x84335817313b1)) (q (w 0xc5a010c25f07e2 0xfbc2ac403b8ada 0x11b4234800501a6 0x1a744f98183009e) (w 0xd2408a86d50db6 0x24b4476894d1152 0x16437882b121a 0x60c06284991025))))) (q (q (q (q (w 0x4c36a88ef0d3a 0x242c44b8349022a 0x361c002864510ba 0xfc4010866b0076) (w 0x21c3318e67010e 0x11fc10e400587e2 0x19ac002905d062e 0xfc404380210076)) (q (w 0x227a002c087120a 0x229c42988930542 0xc5c19c81608027 0x21c7f7402184be) (w 0x14043856d0042 0x2794411820e8043 0x2b419b840d062a 0x116c33788f91bca))) (q (q (w 0xbbc24283e104da 0x21c12f802105c6 0x812010c005013a 0x8407b404f827a) (w 0x1152010c005010e 0xd6c25d40ad82ea 0x88405c829b0426 0xf1c020887a81a7)) (q (w 0x15241844115830a 0x1401082fd0cc6 0x23fc32280768043 0x1417e80870042) (w 0x19ac0b4822a800b 0x29c2ee89d50326 0xef4261850d144a 0xf4c1e6844f07c6)))) (q (q (q (w 0x15b4324814704be 0x1842034021800a 0x844cd408788b6 0x51c10e85468043) (w 0x120b9c0050042 0x7ec18b4183810e 0x1410e81430306 0x2132010c1730042)) (q (w 0x844824183856a 0x14641c7402182e6 0x841248d3282e7 0x8ae28e83cc841f) (w 0x83c1eb80f7071e 0x71a010c021000a 0x198c6ed40f78316 0x97c10e856d07a6))) (q (q (w 0x83e00281470042 0x3dc10786630771 0x83c73240f78042 0x42c4b340f781ee) (w 0x872107c39d00c2 0x14482820f0076 0x1d1c482403b81ee 0x8401d81430cc6)) (q (w 0x2132002c0f7000a 0x15b412740218566 0x2d5c51284a68077 0x143424682f507a6) (w 0x15b4002854b04c2 0x1224292403b8076 0x3f40fc40f78a7a 0x3f2124c18b01fb))))))) (q (q (q (q (q (q (w 0x16c201dc03b043a 0x13ac52940fd904e 0x15b43348430849f 0xa86336800484c3) (w 0x266a15ac6690009 0x1547a942fd8076 0x3743688e6108a2 0x3f618780fc80ab)) (q (w 0xec48282fd0439 0x15b473c83808077 0xec2a5864905fb 0xc561308004861f) (w 0xa72187c30f1335 0x1102120c2470482 0xec09181850082 0x13f415f8754848f))) (q (q (w 0xe3c57883be871f 0xa740ba827b0452 0x16642c282150642 0x1a8456e8f8d1e9e) (w 0x62c187803b048e 0x10c42b2825f02c2 0x91c1bf8746848f 0x19a40c58d8704be)) (q (w 0xe6c01d418b800a 0xae41d542478316 0x62c123830f0076 0x22c16086388317) (w 0x229c69185228117 0x23bc0b88721078e 0x91e2cc87d282e3 0xc8601d81490e8d)))) (q (q (q (w 0x97c18383ff0931 0x12640a6437f862e 0xec18b847f07fe 0x536190818b061e) (w 0xfa409e8209077d 0x97c21d83e7060e 0x3e2c2398f52871f 0xb64138808b16d2)) (q (w 0x1b540b8839705ce 0x23bc12f81070d3a 0x30f46c382a50dce 0x15940a682a1071e) (w 0xec0918321062e 0x14334818b061e 0x41e01d839b0117 0x219c5b485391539))) (q (q (w 0xae417382d9205a 0x41c15088ef0246 0xc3c045873f0b7a 0x24140458f7d0076) (w 0x19a40b1403b8116 0x142b682fd077a 0xc5410e408b84be 0x19b423f8036820f)) (q (w 0xec00282b50862 0x192401dc107062a 0x5c625788f8829b 0x19940a6803b0e7e) (w 0x22c324403b800a 0x34d41a7408b9336 0x5360a38195191e 0x49a0c5c0d10f01))))) (q (q (q (q (w 0x13e40eb82d9004e 0x7540c58043205a 0x19a451f814d039e 0x92410e873f00d6) (w 0xe744778005028e 0x106a013c08b0076 0x50c043873f0306 0x22c01d839d041e)) (q (w 0x50c0fd4087804e 0xec10e8317029b 0xee04380270116 0x9e01d80271209) (w 0x80c10282010f95 0x17e02f88a68077 0x9a043c3cd0085 0xb8a013c0050cca))) (q (q (w 0x9c002845b04c2 0x222413d84868117 0x97c1f0847f06fe 0x22c18b856d082e) (w 0x4520c1c027020e 0x2e7c39086dd1366 0x191420288971216 0x2744778d871f1a)) (q (w 0x1dc1f0839705c6 0x242c1aa87e2822b 0x2240628645112e 0x60c13d819706de) (w 0xe5c03b811506fe 0x11fc1f08665006e 0x47418b85650ada 0x9c002809d0612)))) (q (q (q (w 0x41c091808b04be 0xb5a044c0050cd2 0x3962045c3df0622 0x1be2044c0270112) (w 0xa6c1c541078292 0x9c7ef81f70332 0x9c28e82f50112 0x4760a3899a822b)) (q (w 0x4540c1c1430dd5 0x143328089004e 0x111c24a8744800b 0xc4414288bc804f) (w 0x45608b81a48113 0x2a08bc54d010d 0xa2428684c3016e 0x65e08b818b800a))) (q (q (w 0x1fd20d2c50d04a1 0x3d9c320886f03b2 0x2b84292855f0856 0x136c337899b11de) (w 0x9ec14e82150b1a 0x42c020807f0016 0x2842868a25077a 0x65c21884c3014e)) (q (w 0x1fe0028087022e 0x1fc0eac2c105f5 0x1408581a500ca 0x1fe3248117010e) (w 0x2c0ba831113ad 0xba428680bd0986 0x69608b807f032e 0x92c00c81a1197d)))))) (q (q (q (q (q (w 0x14340328df907fa 0xff2107c10b0862 0x194265831109a6 0x143405e84c30016) (w 0x45c0d2820f05d2 0x4520d2c07f032e 0xbdc16080a1014e 0x82417d830d0482)) (q (w 0x65c03f819b034a 0x1fe08b8087000a 0xba413d837d060d 0x6e2050c07f022e) (w 0x28431c84150bf6 0x1fc043827106fa 0xda203fc005022e 0xf12043c289079e))) (q (q (w 0x18642eb40a19e4e 0x365c61a88ef197e 0x19a42c684db20ba 0x18e412584370636) (w 0x10405780a7072e 0xef428684c30316 0xb5412d810b079a 0x1fe2a5800500fe)) (q (w 0xa94151807d1a19 0x22422f828501ba 0xe5c254831107be 0x42e1a481d880fb) (w 0x17aa03fc07f0c91 0x97c2a341158bb6 0x1fe03f81f900fe 0x12da08bc25f0736)))) (q (q (q (w 0x1c2410c8a0308f2 0x40ac5ca869d0daa 0x19b411c8e64832f 0x46a0d2c0370032) (w 0x266c21c814903f6 0xaec002411b80fe 0x83e03f81f98292 0x8663208df72011)) (q (w 0xb92107c20f1335 0x5241c081bd00ca 0x46c08b820f00fe 0x80c161411b9336) (w 0x48c0a48381040a 0x46e08d8648841f 0xb9a10ec46b08b9 0x13f405b80870c72))) (q (q (w 0x2412043c0050512 0x14089807f03f2 0x39e418340b78236 0x7e600289cf0ad2) (w 0x14d42eb81971879 0x4f41cb88ef0032 0x83c47c83ab1776 0x19a4043812302c2)) (q (w 0x45c08d8005016e 0xe04482416180fe 0x1fc08b811b03f2 0x1942ae83ba832f) (w 0xb540cb81bd016a 0x46c00280b703f2 0x5860b0807f022e 0x7e40b0821d0349))))) (q (q (q (q (w 0x46c04380b70cd2 0x90a03fc07f022e 0x18a05bc2271eb6 0x2dc2b7825f0a3a) (w 0x212a08bc00500fe 0x103c13383f7104e 0x12ac1cc8213008a 0xb8c22d83eb06ee)) (q (w 0x89c17781eb0172 0x45c2b48e58808b 0x2de002807f016e 0xcf476d83af0409) (w 0x15bc5b785910426 0x2dc113825f0172 0x17a208bc00500fe 0xb8405a83f306de))) (q (q (w 0x2dc1138117053a 0x99a05bc00500fe 0xea40318045084e 0x1fc05b82ef0486) (w 0x33b43fa4045800a 0x18fc19f864110de 0xf642a9858b096a 0x10c40ea863900fa)) (q (w 0x23bc1288d4500ca 0x149459b864b0f42 0x29c16c8a250082 0xbd417480bd0cca) (w 0x1140c5850d0986 0x18e4cd854b000a 0x12341018667077d 0x266c032c1410292)))) (q (q (q (w 0x1f6031854b008a 0x266c03fc1490409 0x192031c06300fa 0x18e2032c99b00fe) (w 0x3c044ec824b03aa 0xf3426180a70cca 0x5d40bf407d8cce 0x19940ab407f815a)) (q (w 0xba203fc04500fe 0x199c82e40898112 0x346c04480ad8cca 0x1f42b7841500fe) (w 0x1142a58063001e 0x1142a58065000a 0x1f62a5850d00cb 0x19403e804f0159))) (q (q (w 0x71a027c04500c6 0x1402780638226 0x321a027c0450cc6 0x2741e683bd075a) (w 0x15bc28189ea80cb 0x1214110829d00ca 0x12ec1ad807b01a6 0x13c0028045044e)) (q (w 0x1b9203ec22900cb 0x6744b8818f0462 0x274032812300fa 0x1041b3833f011e) (w 0x1ec069829d054a 0x89c02284bb06b6 0x1d9a022c005009e 0x19b47778e6500c2))))))))) (q (q (q (q (q (q (q (q (w 0x84c21f8223057e 0x114002825f0172 0x13c0c58086809f 0x83405d84f0809f) (w 0x13e0228005009e 0x81c0a5808b05d1 0x18416382e880cb 0x1f617f8cbe80f7)) (q (w 0x9ec16c829d042a 0x12341e6806b072e 0xd941ce829904b6 0x19240028045009e) (w 0xdac7ae84ca80ff 0x14446418203079a 0x1fc0cd83b30326 0x13c1ce829900ca))) (q (q (w 0x13e022800506ca 0xd94027837d0575 0x44c2ae404f800a 0x14027820d0176) (w 0x50c101404f808a 0x50c15d4065808a 0x13e0228005009e 0x13a02dc05b08a9)) (q (w 0x2e4032807b0502 0x1141ce829900b6 0x13e0028063000a 0xb6403e40638cd6) (w 0x12341e6806b072e 0x2d414e8215041a 0x19241ce82990172 0x3d7465f407b85da)))) (q (q (q (w 0x66c19882e90622 0x198c101806300f6 0xa6405c806500b6 0x13c022839d000a) (w 0xfd408a853080b7 0xb74030840f03ee 0x84c02485ab057a 0x19ac003839d0172)) (q (w 0x114002805b0cc6 0x50c1be4049809e 0x198c0228049004a 0x1c2ae804f00b6) (w 0x13c02d86630cd6 0xb12003c045000a 0x1941b0822b00c2 0x1141ce82990172))) (q (q (w 0x960028007044e 0xb8c222845b0845 0xe740038227004a 0x266a002c005008a) (w 0x98a003c56d002a 0xbdc00382eb060a 0x32f44cd4007800a 0x1e00386490ada)) (q (w 0x9632090552011 0x974003804596ae 0x192417b82eb094a 0x7746db838c8093) (w 0x97400582cf00d2 0x974022404f8432 0x140038049009e 0x24e409688ec808b))))) (q (q (q (q (w 0xc4c320823b0fea 0xfdc20884d711de 0xdec59b8553096a 0x2c470804f1336) (w 0x28941d7821904ba 0x1c022866d05d6 0x199c3248049000a 0x1c2b68382800f)) (q (w 0x267c49c40078c92 0xd242d6400b90de 0x24e44548dd511da 0x1904804886f0fea) (w 0x54078900b1c82 0x1162b6899b0c92 0x1022024c007000a 0x2842027c26b1966))) (q (q (w 0x1fd449c88ed01ba 0x190400a886f1b3a 0x15b44cd80f11c82 0x16e00380050c92) (w 0x2aa030c25305e9 0x16c32080638cca 0x402a003c0070092 0x3c472088a90216)) (q (w 0x2acc47640498c82 0x12402dc04100b2 0x1904324899b000a 0x1410d866b0cc6) (w 0x30d43fa86411272 0x2aa024c0070c82 0x19633586410cd2 0x1432003c0070092)))) (q (q (q (w 0x3740028eed04a6 0x1402d80f11c82 0x86c32086491336 0x1400386411272) (w 0x190443786410fea 0x3c0a024c065000f 0x19048048e630e96 0x16e2b6866d1336)) (q (w 0x16c32080630089 0x140248007001e 0x30c26440078c92 0x17d47ee84c8808b) (w 0x1a843408a130656 0x21bc06e821b172a 0x3c472089390fea 0x48c002899b0c82))) (q (q (w 0x13c7384007800e 0x126158808304fe 0x13e0f7815b1001 0x22d2003c0070c91) (w 0x2514316862b09d2 0x298c4df85f105b6 0x1a844ba80dd19da 0x16e5fe869d0daa)) (q (w 0x95a031c46f0631 0x1ac435a821f0002 0x8cc1a8826b0cee 0x3a0453189ed1c8e) (w 0x199c3328cce8003 0x1074395844880cb 0xa3c1a0826b0d56 0x24b46ce89bf1ce2)))))) (q (q (q (q (q (w 0x402453986bf0daa 0x1a8c34e82350c82 0xf0406e8bfd03e2 0x1a407888ee80d3) (w 0x16ec2c0862500ca 0x11bc7f64065800a 0x4024454866d11da 0xd2402d40698c82)) (q (w 0x3c4805882b11fa 0x1403280690c82 0x1c6a780070b02 0x16c3358cbe80b7) (w 0x13a416d88b480cb 0x4446768a63053e 0x7c4350900b0692 0x3c447780dd17fa))) (q (q (w 0x198c2ef8581000a 0x353c02d800700ca 0xd3454c405b800e 0x3cda032c0b309d6) (w 0x353c002805b00b2 0x172202dc649000e 0xd04129826b01de 0x39c44df828f0692)) (q (w 0x1a641588a91b3a 0x199c80581191a6d 0x29cc35f86d500d2 0x145fe86a30d3a) (w 0x266c21c90090b02 0x190447e80dd0c92 0x266c3248eb101e2 0x402a034c00700b6)))) (q (q (q (w 0x198c477891b045a 0x19044cd80f10cd2 0x1cb202dc05b00d2 0x16c32440698232) (w 0x1e61a80071a9e 0x1c02dc09d197d 0x23b428e84de80f7 0x1ec80480050c82)) (q (w 0x2e1203dcd4f000e 0x1b7c37a8e5f085e 0x24b447688a91b3a 0x39040db89391056) (w 0x942b680050c82 0x1ec003809d01e2 0x1c6c063407b94de 0x1ec324407d9366))) (q (q (w 0xaac13982d280f7 0x1c2403fc1e3054e 0x198c03d40838daa 0x18a4472862c810f) (w 0x261435085ef12ea 0x22602c846d030e 0x1a5c26789830d89 0x100419d849f067e)) (q (w 0x17ac2cb85a90b16 0x39d43e6846d08d2 0x97426685d3050e 0x8ec58384d1105a) (w 0x1de404480c5019a 0x1642c082a5055e 0x266c47785df00b6 0x400c48d892d1056))))) (q (q (q (q (w 0x402c00280f10c82 0x162c79084ce8113 0x174c16685eb0b2e 0x2c1c268882d099a) (w 0x314066823b1b66 0x22403e80010e92 0x402c415892d1236 0x1642c083230c82)) (q (w 0x3c4477805b0b76 0x1ec0438649000a 0x3cdc03d8669000e 0x3c1c50a822e8003) (w 0x1ec132800680fb 0x22000c001010e 0x2004c091080a 0x248a000ca6f0c82))) (q (q (w 0x1ee2b985751c02 0x2043c09d1e2d 0x812000c0070712 0x23841258fa704de) (w 0x1de43d285010592 0x68c0d688a90032 0x1904000891b0352 0x1e4cd864107b6)) (q (w 0x2ac11d86a70971 0x64000819b0c82 0x1c0d381a10782 0x1e324899b0002) (w 0x1904055405b80b6 0x38c4fd4089813a 0x190411d81b700e6 0x16c0d38089001e)))) (q (q (q (w 0x17aa000c0070002 0x4537400785a2 0x16e0fb84c28003 0x330a039c0670329) (w 0xbaa044c96504b2 0x222045c5151972 0x10404540898562 0x22a46ce8ab3015e)) (q (w 0x19044cd86490f6e 0x9402d8001000a 0x92047c001023a 0x3bea047c08f0712) (w 0x14ac73184e708de 0x118c05484fb092e 0x1402d807308fa 0x40cd8193033e))) (q (q (w 0x3841ea40919336 0xe42056c05d06be 0x242057c46300ce 0x246000808f023a) (w 0x30446eb81ff1005 0x2b404840b38336 0x4740c981950166 0x23e047819b0002)) (q (w 0x278c3c740918cc6 0x1d0413c40ad9c8a 0xc9c8338a07054e 0x344554846d06e6) (w 0x22a443788ed1056 0x3d9c320900b0476 0x336c47785df0167 0x2bc048808f01e2))))))) (q (q (q (q (q (q (w 0x1604002800100b6 0x36fc14b40b59336 0x1904805823b0166 0x2d42ef899b00d6) (w 0x23c0788cdb11de 0x402d80af0122 0x1202048cfed000a 0x11dc07681371b82)) (q (w 0x198c00286eb0a3a 0x244059c08f0002 0x8241cc8bbc8123 0xefc1fa8663108e) (w 0x29dc0b481e90aa6 0x124424580a30326 0x10e475f83fb00ba 0x266c5598acf1afa))) (q (q (w 0x244047800100b6 0xe2404840a38c92 0x101402240918146 0x408e80908147) (w 0x16a400382128123 0x9742e08509084a 0x2a428a81b5095a 0x16c0398c83015e)) (q (w 0x3c04780050166 0x4048819b0326 0x170423040079336 0x266c16884ad0a12) (w 0x2a40da84250426 0x320c17a81f7015e 0x1c2b684cd00e6 0x64c007808f000a)))) (q (q (q (w 0x1e00080910336 0x1c4cd83ed03cd 0x4740028091001e 0x3aa41ea40078002) (w 0x65402e851106be 0x23e0b9805d8336 0x1e0008091000e 0x96003866b0049)) (q (w 0xd5a048c4390a5d 0x266c21c812f07a2 0x9404e80f100b6 0x4743248001000e) (w 0x74c0c940078002 0x32ec054802580ce 0x32fc158808a815f 0x320c020866908fa))) (q (q (w 0x16c0e98193032a 0x2ce0008005000e 0x125c059806715f9 0x1c002805b015e) (w 0x940cc40678002 0x19c28e82f51fbe 0x266c0038001000a 0x19e0fb82f4804b)) (q (w 0x10e462140af8a3a 0x266c02d80070002 0x37045ab4025804a 0xbd433080ed04ba) (w 0x9428e8477015e 0x9632480070002 0x1c344836b00b5 0x19b4003405b8002))))) (q (q (q (q (w 0x640d8823a815f 0x94003806d197e 0x266c057805b0002 0x64c0028c830742) (w 0x405780250336 0x3d2000c001023a 0x1e2b4852109da 0x26cc02a8d9f030d)) (q (w 0x85420184c70e0a 0x15a46c68a4705e2 0x964778001000a 0x227c065821b02dd) (w 0x1563ec88531126 0x16e1548e452121 0x1b62ea82950e59 0x2b202ac0550f11))) (q (q (w 0x298c5038d9f00b2 0x2be4df82b10daa 0x614062812306e9 0x417180051e0e) (w 0x4171800500b2 0x33dc12788948167 0x1f643c48d23114e 0x2345bf844a816b)) (q (w 0x10cc4768cc9049a 0x1a74347880d0f1e 0x13402980591cfe 0x26fc53186d50dae) (w 0x23639d88ef0562 0x2ff4531869d0105 0x248c410894710d2 0x3b3448a88e70f3e)))) (q (q (q (w 0x23639d88ef011a 0xc0c53980ef0b25 0x1a8c0f6825304d6 0x3c1c7408e4713da) (w 0xac42c0800100b2 0xd1c42c40b7800a 0x2dc25940b98f1e 0x14667808d0172)) (q (w 0x4003873b1b1a 0x236312866304fa 0x229c08083c30d41 0x46c688531126) (w 0x23466d80248177 0x4003873b04fa 0x25141e18868811b 0x3c1c53186a10562))) (q (q (w 0x2f6000800500b2 0x23ac061c245137d 0x2ec05e88e710b2 0x2ee0008d8d000a) (w 0x1504087863b0ac5 0x40fa819b006e 0x2f433480ba817b 0x1cec04686651ece)) (q (w 0x236000800711de 0x2ee02c8cd31b21 0x2ec3c7805b10b1 0x33ac4df86d50d3a) (w 0x9f4002808d00aa 0x334c740405b8dce 0x11bc63940bb800a 0xd1c61d40bd8a9e)))))) (q (q (q (q (q (w 0x31405e8ed116a6 0x1415880010176 0x1f5205dc0b90dce 0x2ec05ec77d068e) (w 0x9f4046805b199e 0x9a433f81e280b7 0x1a747298eed0e12 0xd2c1a180cb0436)) (q (w 0x33dc44f80550d76 0x214c44987891152 0x1f64400889b1132 0x1fc49c40bb84fa) (w 0x330c10d879b123a 0x1b5402c8a6302de 0x31e783869d0e12 0x217c3c2807f10dd))) (q (q (w 0x1c240ac80c710c2 0x1a8c34e86bf0daa 0x1fe02c8a631e0e 0x13740a08b7f0ef5) (w 0x1e94768854f0e4e 0x31400080cb0f2a 0x4143228b52818f 0x1fc00080c710de)) (q (w 0x2a5c20c40c7800a 0x2c5c32c87170e52 0x1c843a486d5078a 0x42240198a070556) (w 0x238c47680cb0652 0x23743c788591c8a 0x406388df101a 0x31e2ef80050b76)))) (q (q (q (w 0x28341948a070105 0x7842b2832e819b 0x361c192848f05b2 0x1f3c0008083140e) (w 0x1410d87f50fce 0x78c028865e81a7 0x1b6c4c089f30522 0x33c06983c90daa)) (q (w 0x1fd410d80cd0192 0x1f7c3f287d50fd6 0x31c3e787e70efa 0x198c61b40c7800a) (w 0x2ec13e805b018e 0x2c9a02dc005011a 0xcc05087110cba 0x216472288e311da))) (q (q (w 0x403f88dd0f1e 0x86c066407f800a 0x1f943ea87eb0fea 0x1f3c3f3877d0fbe) (w 0x1e6a03fc00500fe 0x1a0400283470146 0x2192050cadd1426 0x28442f8785025a)) (q (w 0x2f40028f070d42 0x23bc39d807f0172 0x1413e80bb00b6 0xc12b405b811a) (w 0x1aac19586b9098a 0x1a8477682690d02 0xd0c154821b1ca6 0x227c02a834b085a))))) (q (q (q (q (w 0x214c449878919ee 0x43ec88011136 0x2d0c3d64003800a 0x36f202ac86f0212) (w 0x1b5402a816f0cd2 0x15678380af0d3a 0x1e44437810500e9 0x40028055085a)) (q (w 0x42243348cf480ab 0x1543c788591c8a 0x23402d8003000a 0xac421e40558b76) (w 0x361a03ac005141a 0x1d4062873b0302 0x1df43ea87eb0436 0xc002800100aa))) (q (q (w 0x1562dd808d00b6 0xc02a8665186d 0xe02d85bb011a 0x1e2444f821100bd) (w 0x2ca4334809680ab 0x15474284050e3a 0x1cec3328f6702ee 0x3c0cf80710946)) (q (w 0x14046805b0006 0x58c67483348007 0x7dc112831d104e 0x19d45d383eb07ba) (w 0x15a44a483b10842 0x200a02dc00105de 0xb8c1f28895076e 0x33dc44f80050002)))) (q (q (q (w 0x143ec88990f12 0x17e13e800300b6 0x1ef43bd87bf0105 0xf241cb84ab0452) (w 0x1a7436a8b43078a 0x2cc35186bf02b2 0x1400082e300b2 0xa4c129826c80ff)) (q (w 0x8241038215077e 0x416583eb07ba 0xcfc03f4083800a 0x2cc35186bf0106) (w 0x4171807700b2 0x1fca03fc05b000a 0x11bc3f786630672 0x1f9402d800105c6))) (q (q (w 0xc13e805f00fe 0x4099818080bf 0x1fc33280b480ff 0x17c03b8645112e) (w 0xc02d80050002 0xcfc4df86e680ff 0x1a7435f86d50106 0x1402c80b30d46)) (q (w 0x1b92046c00105c6 0x25da04bc005076e 0x1f8433287f3125e 0x16c3f58005012e) (w 0x14da04bc6690fde 0x1fc04680970cca 0xc02f866900b6 0x149c2e180fc80ff)))))))) (q (q (q (q (q (q (w 0x8a42a084ab01ee 0x1994001826d1dc2 0x1fc02f8001006e 0xdd406281ba811b) (w 0x1af41148ed11426 0x69c3cf82b1051e 0x66c00282e300b2 0x41368253033e)) (q (w 0x196c36e9064812f 0x1664317897b0e92 0x1fbc29b892f0562 0x2347428405012e) (w 0x67c01b866502ee 0x16c02f866900fe 0x1400182e300ee 0x17e26580038002))) (q (q (w 0x299a03fc5b51585 0x219c02181d705b2 0xc002857f00b2 0xc7be405f80be) (w 0xe0018e5900be 0x3b840a3907b0e4d 0x226202fc0010006 0x4e41d2408d8322)) (q (w 0x25e0008005036a 0x1d04194802d0c5d 0x3f9c3828a190da2 0x139c2b48c810806) (w 0x229c02a84cb005b 0x23bc842808d1ece 0x14000889900be 0x199402fc8530f12)))) (q (q (q (w 0x74c1ca8802811b 0x28fc28540a195d2 0x23bc02a81f50ad2 0xc00080050142) (w 0x229c02f88531126 0x132c02f8669011a 0x14547ef837480ab 0x17e00082ef028e)) (q (w 0x15602a80031dc2 0x2c439380570039 0x10465c401d828e 0x140cc82eb05ea) (w 0x1b9c2378e66811b 0x4001801d0143 0x4001801d1bba 0x15a429d83828147))) (q (q (w 0x22400240af8002 0x2d60df84fa8113 0x145412980550112 0x22600184d5072e) (w 0x330c1a3851704fd 0x94c044879510be 0x15400180050a2a 0x1e54561885e8113)) (q (w 0xb6405380c108de 0x51c00280550112 0x332044c0c50006 0x251c06080a7868e) (w 0x1e7c49188211b7a 0x22423e8869122a 0x51c02a8005018a 0x2a5442f40898006))))) (q (q (q (q (w 0x23416c846f0f2a 0x66c47780050562 0x251a05cc1470326 0x208418f8dbd014e) (w 0x21a448a879f1246 0x2240c9819b0172 0x51c4778055000a 0xdcc4c940898006)) (q (w 0x10cc47380d1037e 0x22446e878f10b2 0x1540028147015e 0x22600180a311de) (w 0x84c1fa85af0f8d 0x15a41c2825d1546 0x82a042c569010a 0x22405088dd0866))) (q (q (w 0x198c25880050146 0x430388f88113 0x7e00f85348143 0xabc4f98f8b0ab2) (w 0x3c1948a0d0d9e 0xc042cd852c8147 0x282417f83cb1702 0x322c2ff82ea814f)) (q (w 0x2c2ce81208173 0x1c4438486d112ae 0x14cc00c85590746 0x142b280b90272) (w 0x24b4035800f0002 0xcca005c3971056 0x2c00b8559003e 0x28c06280c9014e)))) (q (q (q (w 0x2534496890d14aa 0x3e340358001001e 0x2e7688005150a 0x3cac1e586591a29) (w 0x2c322890b1a7a 0x74050800f1da2 0x400e8e670002 0x24140a38a5a8017)) (q (w 0x15400180010016 0x5c2005c0891ece 0xc9a00bc0010ad2 0x4343d1401fa0fe) (w 0x1c0c0a240a18f4a 0xc9c30b86cf08f6 0x13542e182d90c12 0x2e8c5e48397070e))) (q (q (w 0x51c05080d106e6 0x183c20280d68143 0x1e5446e89191222 0x282051c001000a) (w 0x15400080a3016a 0x16ec66d88ef1ece 0xc044800b002e 0x40c43740a18a1e)) (q (w 0x1c43c2885f10da 0x336c47780550142 0x369a050c0890016 0x1c0c2638dbf080a) (w 0x3b4406883290d9e 0x3d9c0028a851f1a 0x2c00b8cdb11de 0xc03580a10112)))))) (q (q (q (q (q (w 0x1f340e2903e8143 0x24b41cb80350942 0xb6408180d11dfa 0x10c732902d03ae) (w 0x22402a88ef19b6 0xc00580a1012e 0x284482800300d6 0x1d44025808a8017)) (q (w 0xc9c056832905b2 0x355a044c147000a 0x39ca045c31f01a2 0x3d3c5428ed10562) (w 0x286332800a812f 0x222053c4af0575 0x115c04590671416 0x140018f6700aa))) (q (q (w 0x22e41384ee8113 0x2240e984a100da 0x23bc0a380f7000a 0x28400b8001003a) (w 0x356a036c0030016 0x19a4036408983a6 0x19146ea406d8016 0xac0ed80a50b0a)) (q (w 0xa346c880c9019e 0x255c5428f8d141a 0xac44df86d51302 0x140fa85bb0dce) (w 0x15409586690002 0x1b40508f670016 0x19a404b80048057 0x1b40fa802b11de)))) (q (q (q (w 0xae00580550002 0x128407b808b0181 0x1b60cd8001028e 0x236c48585990101) (w 0x3e47a78f8d0c8a 0x2067b38ed1033e 0x7d404086690015 0xc000802b00da)) (q (w 0xc03580a10016 0x1de435f811e8057 0xe1c32186cd04a6 0x3441cb8a5d064e) (w 0x16d42bf81d71dfa 0x2847b380c100aa 0x51c04481c911de 0x14001802b07da))) (q (q (w 0x1b601588670016 0x1b9c39380c500fd 0x4036812b020a 0xfb4060800b00aa) (w 0xc0a380050056 0x2412005c00b0cd2 0x3ca005c00b0056 0xed2015c005076e)) (q (w 0x17c01585071646 0x400282ef00b6 0xe00580031cb2 0x225c4ed815f0249) (w 0x214c44c8cc909ce 0x1cec47787d90f12 0x4001845b05c6 0x32c09881868017))))) (q (q (q (w 0x214c44c88971152 0x3cea015c7d90f12 0x1dfc3c98055873e 0x59c40b87950f2e) (w 0x13dc5f78217000a 0x137452480410002 0x154437405f97e6 0x1fe4430885d10be)) (q (w 0x116c171800500be 0x427b8bef042e 0x2fcc26e8a490082 0x35ec5ed87e480ab) (w 0xac402a877d0faa 0x2fbc02084dd0056 0x13dc5248bf30dce 0x116c1718005042e))) (q (q (w 0x52015c0010006 0x1fc7a440558ad2 0x1b60eb800500bf 0xb8c433800100aa) (w 0x132c000805508b6 0x116c171802b0e76 0x1fe000800300aa 0xb64020867504e9)) (w 0x3d3c1588ac3102e 0x2067688001000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,113262718353560),(2,1589294),(3,71032915266495503874064498),(4,454634856566628982002629188409702001860622),(5,4766920918680431950852019087474720),(7,1761313),(8,26127463994133958685521289706493861065037524942863),(9,56829527426901544016257403370200367135),(10,1080993118353580239),(11,136355214319810),(12,1277980),(13,33853797202363193859080249),(14,120410952949874),(15,26599578080273431238426646),(16,8338910223696248586354),(17,1917034),(18,2765612308428502275740648097704985343616614422),(19,9150571452794127147122),(20,6287829258592844106737360927113231),(21,5050914272351521974595238526910496),(22,39050757912416294774398501925100396566),(23,7933054828629255012505),(25,1072090532207275337998464704534),(26,4746383458970722347661785047441430),(27,864778000343646241),(28,8486511185786645037089),(29,981902379531255922),(30,1080983765457379431),(31,1010265462141227400649450840096),(33,1917106),(34,59489890163013391590610494728813535254),(36,3568530311641635819797157393001582385713922080),(39,1360219041746509859),(42,8855495628301308387442),(43,1400978),(45,129208120000695),(46,8265073695708532654113),(47,594281943415754441160717967382),(48,11946639403),(49,968357490352316440),(50,4464634531226933575705),(51,106664574533778),(52,41210834777869554707615430456297906198),(53,12215115830),(54,594281948175451271238785433622),(55,1925315),(56,12214255649),(57,7600779221730224898095),(58,37388472560122566837543726417436680214),(59,12281938034),(60,68010157946068163211010201),(61,1657456611046203439),(62,2454426607009606124568040807063574),(63,5050914272351669548547828203323424),(64,21925145205175856479641935476188839477204882808854),(65,91282385756982302259732494),(66,616566683784306420668788490354),(67,1117019166458961984),(70,480374538308458649909121646624),(71,1008920128870670369),(72,1058466323385409683),(74,101716906573991),(77,62480652685583583982843168605641965590),(78,1581239),(79,67707889543612267550670896),(81,22655840269254058571034545282057880528418939273271),(83,9150666051479267721330),(85,1008911880251473953),(87,8855495628301308280986),(88,968361341395034226),(89,1288136158337040415),(91,319903810299145047974324064368704555835414),(96,6715330999843625779233),(97,38383912832135971192018503835284930582),(107,28409287425890310251487321304264585782441577734191),(108,74962256311735310140063858),(125,1121520566324584562),(127,986406528914440306),(130,986406528108871734),(131,126458535305318),(132,123707273224246),(135,1058466873409642653),(140,4766908537161725260207902129643542),(147,12618117929805699014681),(148,794794079433583558814008270886),(150,31133418915283602346598425),(154,34457706651298199509360650),(156,10671595675),(157,1121516718168154259),(158,10537361555),(159,8855446067260836151329),(160,14698127515),(161,10671579283),(163,14698143899),(164,14698111123),(166,15235014811),(167,557135586747643543626013876366),(169,972895731307823218),(170,386577386038335460941741772061737450971162),(174,69823399115041719041540143),(178,1080987066072424472),(181,96718677764131256539545629),(182,8670956116774222708800),(183,195611453197918226425913270294),(187,9150449838560012861473),(188,8486470661086244921458),(189,1121509567516909598),(190,8523350638987960705218),(193,1116999372498002075),(196,986407080079597715),(198,1121496924475826326),(207,704545),(218,1008911880117485601),(220,16375758962),(224,67707446821755599576367137),(227,1917122),(232,9150593980686123450457),(235,15704719384),(236,26296202859673312393682958),(237,4206335084793312657414),(239,1008893188419813409),(248,247723820377620494),(249,13208765029733311635503),(250,1058472921126355058),(251,13020520594),(253,1859730),(254,121510330515570),(256,13020504210),(257,13020536978),(258,13020602514),(264,103669853607938883508887577),(282,86743637538542289527496718),(283,8892258490609593229343),(286,71032915266509249379713071),(287,120409476645021),(291,888878731603387023764096483376),(302,15772000427),(310,100616723734642),(312,12148170866),(315,100616924930162),(318,1008911880251703329),(325,824258247879999602),(342,127008694288498),(345,13020586098),(347,846820507706706249576388157522),(356,12953559197),(367,1378164161628233746),(369,12281856078),(371,12617924778),(375,12282388594),(376,1040455772025569327),(377,12013690994),(378,11946770586),(380,927825092631863320),(389,19442231328228242143259605249863049250),(393,5030631862445970836595770831593519),(406,74961665952865759953879190),(407,1017933926738837618),(408,87971601784979),(430,11474419802734741610528),(437,123705729687699),(438,8486331036855090610223),(440,8670992152169519923359),(442,100615649935474),(443,100616455241842),(444,120410080436338),(457,103364428980338),(466,1053948975768289327),(468,1117016964818460786),(481,127247965455200005283831830),(498,255044967754003262176997089294),(508,1008911880251654177),(512,116561924391106),(517,9150593972440189042721),(521,13023964330318157512736),(527,1058449278807416946),(528,124257230577778),(532,1058466321237434482),(534,8301854571868054609943),(545,124259511984242),(550,120410348937294),(553,64987400675173820775186546),(555,1080969473349263407),(556,124258908258418),(561,87421443268753),(563,299616552525263421529146122272),(574,16107331696),(577,106665581207709),(583,120410953375858),(585,118211661160562),(589,66498041368780108440174737),(590,131956026753121),(594,106114818744474),(599,136354609651826),(600,131957100642510),(606,100616790753394),(607,103366375170162),(608,128655746375744),(613,15705047104),(620,53801368229771473083162638),(625,15052993577442018517068),(630,124259243548786),(632,106115020046450),(634,128658296512614),(640,120409476710557),(648,1008911880117420065),(650,120408470012063),(655,255035295166715121084143968278),(657,886437612163876186140134916160),(660,869282149592907921),(666,123159933321309),(671,9150449851753615007760),(679,986407080079573106),(691,194621209395299),(692,129208120270962),(703,15705161806),(708,4787218187493858706623236904632334),(719,16926990841650492131721238),(728,134155586650226),(729,134154512908402),(734,8338914727845632065650),(752,1099002567986659442),(758,1013429226861772953),(769,136905641074802),(772,1017933926604423282),(775,93696215596118192817561625),(779,1117016966630621298),(780,299607786041985620508739362830),(784,972895731106128019),(793,1823976541990764550),(808,13245307233810858565664),(815,1841990940500246534),(826,124259109585010),(831,15089887040847405711394),(832,3449143),(833,299615645646426766220542205984),(834,3514655),(835,3547439),(837,1121520566459342962),(840,3514649),(844,3416349),(846,3383583),(850,9150593972441799458873),(863,3481903),(876,8782530966035846037480816169443342),(882,10604396574),(883,1966192),(886,3383631),(888,3481935),(897,3514711),(902,7261716728910819203424703360581662),(918,16644194424),(921,9150449851754554531870),(922,1917074),(925,963870386419859479),(927,15705358563),(929,1697910392007360544),(931,131957167505554),(934,990912325082046578),(941,54103894787536067051593742),(952,36574286124867380379582496),(953,131956429406352),(992,106390084357094681826557981),(994,1117016964482875506),(1001,888878731603387024313852297264),(1021,12215009334),(1025,12886097984),(1034,15033581664),(1052,1058472370632253645),(1055,1085496717980852429),(1056,1121523315976560841),(1069,1008893188151312417),(1075,15704965174),(1126,72544220132991775053922418),(1143,1753174),(1148,136352462159986),(1154,1917146),(1163,1042382087290659613793833115686),(1183,12618505239924549271567),(1191,1058473471284396146),(1192,1117005965339533409),(1193,1117024664017289336),(1195,3383655),(1200,9150621011627119288416),(1207,2941215),(1210,3449209),(1224,4464580488031405129753),(1232,3481959),(1233,1058466873409683663),(1234,129207314800711),(1240,129206509478030),(1241,3547423),(1247,11806425149669892284448),(1249,13892698183),(1261,8670956108524597166144),(1263,11437526296992653131814),(1270,19647258394216945615552526),(1273,3514721),(1274,2892097),(1277,1196156),(1278,1445681871819423758),(1281,12987052816778924843040),(1283,3383607),(1286,19647073926779507122053142),(1287,2810167),(1289,3449175),(1292,3383639),(1297,1891538234929102862),(1303,1589806406616612896),(1320,36572404367797585294180384),(1321,26599578080260235488075790),(1328,13208413754460270542886),(1329,19647110820264355939139598),(1333,14508844000472858901004302),(1337,3481969),(1342,871584749322576784880501506073),(1346,1035947773276839975),(1355,13872496542762679066649),(1359,19647258394225192691040270),(1366,87421510336535),(1367,13208332681418425950255),(1369,129207314800782),(1370,96718529974000387191210001),(1377,279794095952431733781381193750),(1390,3449191),(1418,8486186851289478258712),(1419,123617277192009961460531234),(1428,299615645461810701747874029590),(1429,19647110851799450076315670),(1439,1945611670450126886),(1449,8043600154838469697559),(1452,113810124972103),(1466,129204025581643),(1475,1013430876934185105),(1482,10551929453568162258970),(1483,12618009843415447429145),(1489,542278793642921171429886263318),(1519,13097638680886774136866),(1521,129206509478086),(1534,10551929453568162258958),(1536,13893156879),(1550,16926990841650492131713038),(1565,12214558774),(1566,14631223350),(1572,123707272855606),(1575,132503365746742),(1577,968379483269816384),(1600,571996609764109550677863374870),(1616,873792346625613975),(1623,1058470171944542378),(1633,8486511180284925698087),(1636,436899197472727065),(1638,1080977173152276544),(1639,1080987069697228864),(1645,1117015867252736089),(1646,1008919576832778270),(1648,1080987069697146934),(1649,1080990368231374945),(1650,12987070831177165439005),(1653,1080987069696950302),(1654,26296202859679909463449614),(1656,1080977170870575134),(1659,7600923336362504347663),(1673,1008919579114733632),(1681,8486466157489234174016),(1711,8486511167094544711713),(1718,127004197232670),(1728,96722920871102612439957536),(1731,14631026718),(1734,1058472916629209118),(1736,34154552733070276633559054),(1743,7600878300365559554063),(1754,871584748658485019619367772192),(1757,108202698242195238399959087),(1758,8855473083357954695207),(1767,1035951073422876774),(1770,1117019159747502185),(1774,14631419982),(1788,124806650757288),(1798,60148524160373325248086104),(1806,100615582834718),(1810,792352958149339777467081490464),(1813,8486430102296889712670),(1826,8486430115490425069607),(1834,9150620988537844391975),(1839,100949106358957323512569887),(1840,11437373169657520111647),(1841,1835104),(1842,15705309280),(1843,15034171488),(1848,11806425149670160719904),(1855,8265069173412978876431),(1856,23878056036510077672480790),(1858,8486213926217247629345),(1882,8265069192108837552161),(1894,8855364983772758269967),(1896,14630977560),(1903,119859653353536),(1904,14631305280),(1910,14206428078128464511811598),(1914,108202661326189092844003375),(1923,10551893420373096783894),(1924,86441406191725022686732313),(1933,1080949679992610877),(1940,240186664156269352916145717279),(1941,37783396393906147640672288),(1942,96722920708922994317451296),(1955,8855473096552094556231),(1956,16108044400),(1957,113643491624268673533354039),(1959,16107913328),(1961,9150512907648506642489),(1968,131956429406354),(1971,1116998272919207993),(1982,15704768542),(1989,14630912016),(1990,15436824678),(1993,119856432029793),(1998,981883686357368922),(2011,1080949679992873053),(2017,12953026672),(2020,255042247670909137507758366745),(2035,12618009843414642122777),(2047,945838393240854617),(2069,16644784248),(2070,16644915320),(2079,123159127916668),(2096,16926990787607296603275286),(2116,2398324453952576544793),(2118,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576201 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e1442e8cc910bd 0x7d4420800b0102 0x1cec4778d8d0ad2 0x116c171802b00fe) (w 0x1fc48280010006 0xde43a3400b8cc6 0x1fe000802b8872 0xacc19740818006)) (q (w 0x1b443340898002 0x1cfc044873b0996 0xc22d82e30102 0x1b6331800b0002) (w 0x2a1484440819dc2 0x30f40028ed10562 0x422d82e30113 0x30ec0658ed08117))) (q (q (w 0x1b4045409796a6 0x2c04086e70006 0x1faa005c06d1b0e 0x2243be87d50a3e) (w 0x1439d8f4f0562 0x2e331800a80db 0x190c44b816d1141 0xc45480010c8a)) (q (w 0x10e41bc88f88103 0x2c0e380010113 0x7d4337408b8006 0x19d40be40a18002) (w 0xb8c00282b305e2 0x29641f800108b6 0x400185690142 0x22e005808b120a)))) (q (q (q (w 0xc000809111f1 0x15940f98c008143 0x23e434284ed030e 0xcc19487210d9e) (w 0xb8c0028f8d150a 0x30f4056c00108b6 0x2c0458f670142 0x4001845b05c6)) (q (w 0x10b419689a28143 0x116c1718105091e 0x2c0508097018a 0x4001845b05c6) (w 0x1cfc2de8904812f 0xb8c04580970143 0x25e000800308b6 0x25d450984eb0135))) (q (q (w 0x1a8411a8e55054e 0x2ff467681d914c6 0x1040ec8b150137 0x23bc7b380051566) (w 0x4001845b05c6 0xb8c21c83790ff6 0x2d6000800308b6 0x1324557809903b5)) (q (w 0x1c1439084650806 0x41840208053009a 0x3e34542809b0066 0x422d82e31da2) (w 0x3324627404d800a 0x1b4026878510ba 0x23bc04585bb016a 0x2c7b380970e76))))) (q (q (q (q (w 0x4001845b05c6 0x270c00f404d8102 0x26c27582d90082 0x1481681d70086) (w 0x219c000845b05c6 0x25c477873b009a 0x2c04580811ece 0x4001845b05c6)) (q (w 0x27cc7958a7c803f 0xca43f286cf09e6 0x1363fa87f300ea 0x3df46c380910dc9) (w 0x1fac10d804d0e76 0x22c00f877d0faa 0x140058f670102 0x4001845b05c6))) (q (q (w 0x15043a688f88017 0xdc0d38ed10002 0x4005827d0cca 0x26946c3401f8102) (w 0x1b3c38181271efa 0x1fd46b68e850c1e 0x5dc040801f0efa 0x67c13e80710cca)) (q (w 0x116c17180050016 0x1302005c0010006 0x7e4548ee100aa 0x8542d88631129d) (w 0xac45618a0d05b2 0x3440008569000a 0x198c02a8f4f1da2 0x17a026c00111de)))) (q (q (q (w 0x1340eb800501a2 0x5744778663003e 0xb8c005806b000a 0x7e000800308b6) (w 0x7c026c017038d 0x14e000816c803f 0x7ea02fc8a91dbe 0x5621c801506f2)) (q (w 0x10455681430e8d 0xac41a38d91141a 0x147a78ed1150a 0x116c171806b003e) (w 0xc005807f0002 0x1b6001866300be 0x400281470749 0x2414005806d00eb))) (q (q (w 0x2c447c406d80da 0x50c47c408b8002 0x4036800b0116 0x7ec0fb8cae812f) (w 0x266000843906f2 0x1c0c7c58b59024d 0x183c50686cf055e 0x3b44542902b01a2)) (q (w 0x25c47780991f1a 0x7c036800b000a 0x4001845b05c6 0xb8c005806b0102) (w 0x71c000800308b6 0x17409c81b4803f 0x174332804c80bb 0x1b6001800b003e)))))) (q (q (q (q (q (w 0x2c00f866500b9 0xf44c840818006 0x3e347688a850cd2 0x67c00280992056) (w 0x422d82e300e2 0xc005801f00ba 0xe0e3808100da 0x1e3a005c0630f1d)) (q (w 0x39fc529401f82ca 0x32041a68403005a 0x42b48d8d000a 0x336c4a9801f19c2) (w 0x1c33688ef0e76 0x27400086670cd6 0x199c00140078006 0x16644a88960803f))) (q (q (w 0x32c01987210b0a 0x2c002821b0002 0x2746e785bd0aca 0xc33586e7000e) (w 0x5ba005c01f0002 0x2a146ee902b069a 0x2c76880050196 0xc04e8007003e)) (q (w 0xc33586e719ba 0xc04e866b19c2 0x21941f2885e8017 0xb66cf88590f0a) (w 0x1c245018657152d 0x24e4488893712ea 0x3c247e486a10d3a 0x195c3888a02807b)))) (q (q (q (w 0x237447680650066 0xf472288e311d6 0x1e5201ec0050002 0x1e3c3d1879b00fa) (w 0xc04e8005007a 0x1f941088fe6807b 0x1df471587eb0fe6 0x1f5201ec005007a)) (q (w 0x7c66d803d005a 0x1400588ef0e76 0x19b40038003013a 0x19b400140078006) (w 0xb627a89388017 0x40b4021875b03ad 0x1c433800500b2 0x15fc001809d003e))) (q (q (w 0x1e0038f7d000e 0x154010c4af0041 0x274002823d0ad2 0xf600086670cd6) (w 0x1a8436786910021 0x3074193859f006a 0x32c496882b0786 0x193c321834d05b2)) (q (w 0x40b402181d71cca 0x16040e8803d0046 0x1c00186670cda 0x1c01e8f7d0002) (w 0x27401e88670006 0x1d22008c0070006 0x2443a340358066 0x32c01a862e80ab))))) (q (q (q (q (w 0x3b442cc834d09e6 0x398c02a8f8d2056 0x1b9c008801f000a 0x400180070cd6) (w 0xc04e80010142 0x46466140358022 0xde403440559caa 0x76202ec0010872)) (q (w 0x24641a68ab30082 0x1402a805d0f2a 0x1cec4778011000e 0x15600f8003013a) (w 0xd34382893f03b1 0x40ac7688a850066 0x400280551f1a 0x1cec4778011000e))) (q (q (w 0xd466d8003013a 0x37547e14055803e 0x8c10d86431322 0x15481681d7005a) (w 0xc002803511de 0x52008c01f0022 0x4200ac0010cd2 0x1b92008c0030cda)) (q (w 0x361c011c43906f2 0x1c00080111efa 0x1cec08c885e8023 0x2174082801511de) (w 0x1c00088670c8a 0x21bc00f886d0faa 0x1e001809d0022 0x43358569014d)))) (q (q (q (w 0x1d0c31740118006 0x399c2cc834d09e6 0x3e348158ed10a6a 0x120c00e866b1e9e) (w 0x7c00880030002 0x283c5cb4015800e 0x185c16c847b0656 0xd606886090f8a)) (q (w 0x170c02ac2b30a29 0x40a384f1006a 0xc0028ce30436 0x1c0a380d11746) (w 0xc47780110cd6 0xd600f801519b6 0x131c3a980c50a51 0x1f043848a1908e2))) (q (q (w 0x1e8c3cd877b080a 0x120c01a878f0f4a 0x336c00188ef0022 0x1c0a3801f002a) (w 0x24641a680a2806b 0x442dd80350f2a 0x7c00a8cdb11de 0x183a01ac0990a1e)) (q (w 0x3b4429a8e6706ba 0x23bc01a8f8d2056 0x120c0028011002a 0x71c00f8003000e) (w 0x1c03580030cda 0x126a003c003013a 0x182405f86170a36 0x9c417988cd0b86))))))) (q (q (q (q (q (q (w 0x19ac280823f0282 0x4b46ee40118592 0xc4c0088d8705f2 0x400280171abe) (w 0x199c335809d033e 0xc00381df10b6 0x39940d481d6802b 0x1c00a801f9efa)) (q (w 0x361c0d48ed0802b 0x1401e80110626 0x19ac04e819f0002 0xc33381df10b6) (w 0x1c00f8015000e 0x1162008c0030cda 0x64c17980a906e2 0x560cd81470182))) (q (q (w 0x15a433384af0e8d 0x7e00180010cd6 0x6418981b31da1 0x67c00286670cd6) (w 0x1c00880150906 0x7c0008003013a 0x29aa001c1c70016 0x330c73f89150562)) (q (w 0x3912003c7e51132 0x2e7948a6300b2 0x24cc5fe896f155d 0x463f78ecd1e8e) (w 0x159c134834117bd 0x8d47768e8102de 0x248c00880dd17fa 0x3b3441088e71b7a)))) (q (q (q (w 0x1400087ef1146 0x562a2810e8023 0x4001813b01fd 0x1c843408044803f) (w 0x2ff401986a10e0a 0x33dc449889f1a46 0xd606e8001000a 0x224c453807d113d)) (q (w 0x2c185862c80bb 0xd2427286191e96 0x1640f8846d126e 0x37478386a112ea) (w 0x5bc00d84c680c7 0x18c10d84051b76 0x1a845098add08d2 0x23bc06e80051e0e))) (q (q (w 0x156420987708037 0x240c240639e56 0x1c244d986ed0013 0x95454f40658e22) (w 0x3c6c0aa8ce480d3 0x1b64a38d811f6e 0x1b40b580b711d9 0x146668f2d00f6)) (q (w 0x24540b5891a80db 0x1c24027806d1132 0x1a6453986bf0daa 0x2e5434f86a30d3a) (w 0x338400c800501ba 0x363405781230282 0x7c47786250002 0xa60148b9480db))))) (q (q (q (q (w 0x4002869d140e 0x138c2ac408181ba 0x11d4738865d162e 0xcc38880810daa) (w 0x237c40688ed14d6 0xd142378e4511c6 0xd400382b10016 0x16ec00080dd0022)) (q (w 0x7c67088ef000a 0xac3378ceb00da 0x139401240078002 0x7e27280628017) (w 0x15a4012c44311f1 0xae00386630002 0x401ac17911f1 0x198c036c00300c7))) (q (q (w 0x3d4c00f88ea8123 0x398c02e801b11da 0x6e477800501ba 0x197c33f82a700d1) (w 0xfc1a98351162e 0x35406d8065003e 0x21946cf886f00fa 0x214c42f886d10b2)) (q (w 0x23bc00d87f910c2 0x177c28785bb0122 0x1c331802b000a 0x7c01a88ee8037) (w 0x1ccc3f287f30fea 0x4015801b0fb2 0x22400386630006 0x1e00080070cc6)))) (q (q (q (w 0x10a43a3866311f1 0x399a003c001000e 0x13b43a3401b893a 0x1362015c0010ad2) (w 0xd600280010566 0x100430180fb0371 0x3d3c01a80411362 0x15a401580851082)) (q (w 0x3b840008d8d0002 0x1c770403f800e 0x100c0198b3e80bb 0x1a2c0a980c50aca) (w 0x1044d8802f08a6 0x145428f8d006a 0x1b9c00185050002 0xfc003801b187a))) (q (q (w 0x1a14014402f80ba 0x1435e86c10d02 0x122014c0dd0002 0x20436a8029009e) (w 0x3ca4535807b0682 0x3d3c01982b10e6e 0x47338a851f1a 0x23bc61e80dd000a)) (q (w 0x1c2dd805d005e 0xa60038d87007e 0x1481583490185 0xac47780dd0002) (w 0xa40008d8d00ba 0x3d3c0038c3d000e 0x3a04475402b800e 0x3914194402f9caa)))))) (q (q (q (q (q (w 0x298c36a8059140e 0xac40178349137e 0xd62898a02805f 0x2a147c685990251) (w 0x148158349137e 0x1b9c61e8ee10002 0xa600380290056 0x824103826d077d)) (q (w 0x38c25f836d03ee 0xc002818d06ce 0xae02d800105de 0x198c014c0290cde) (w 0x15a427688f8807f 0x2c81540498002 0x23bc01f80071cce 0xfc02488ef01ba))) (q (q (w 0x15a40528007187a 0x23e2005c0290002 0x1f46ee40498002 0x374733902b1f1a) (w 0x1461e806d11de 0x13e01f800b000e 0x10d402084030b11 0x174441f89b117c6)) (q (w 0xd2405680c508a6 0x40ac0008003000a 0x145428c3d1f1a 0x2c01480071dc2) (w 0x2432027c04f007e 0x418400f8711006a 0x1406e83490066 0x40ac7c68c3d0002)))) (q (q (q (w 0x3b840028e67150a 0x1c005804f11de 0x2e0038d87007e 0x9742e98e25010d) (w 0xd642108df904ee 0x1b54041833f06c6 0x164351869d0d7e 0xb8c00180050166)) (q (w 0xa4000805b0cc6 0x1e0038d870016 0xbc008400b8cca 0x362014c0dd000a) (w 0x1c334800b0002 0x13fc629854e805f 0x36ea019c0030002 0xcc4778bfd12de))) (q (q (w 0x214c44f88a30b32 0x224c67b8669000a 0xbc00588a7000e 0x44ed8ab3000a) (w 0x13fc0c488f88067 0xa201ac0030002 0x1a7400440298cd2 0x27b436c86d50dea)) (q (w 0x31241d382b102d6 0x21946cf88590f5a 0x1fe4430886f0212 0x2628780050052) (w 0xde402b81fb195d 0xd447780090872 0x16ec000802f0066 0x3b84004c00b000e))))) (q (q (q (q (w 0xd2402c8d908053 0x1b9c542902b1bba 0x240fa80050cd2 0xa400580070002) (w 0x3952017c009187a 0xce5318a6b0692 0x400184930c41 0x19a400184ff0e8e)) (q (w 0x53c2a8403f800e 0xac401981fd0082 0x1d1c2f6847d170e 0xc0f288390566) (w 0x447780dd03ea 0x11c7c5404f800a 0x1402784570066 0xa4017800103ea))) (q (q (w 0x374003800b0012 0x1c334803f11de 0x8a004c009187a 0xac4123400b8002) (w 0x23bc33480110e1a 0x199439987f3006a 0x1c2dd800b0fea 0x36343f5821b0fb2)) (q (w 0x1400487d50002 0x153a004c0091b0e 0x348c77084ff01d6 0xa0c71288a70a46) (w 0x159413b825d083e 0xd8c1ac83a91bf2 0x1afc36a8083067e 0x1a84351869d15ba)))) (q (q (q (w 0x19a400180b300b2 0x1400082e308b6 0x2982008c02b00b6 0x38ac10a833f0fa6) (w 0x38743f08377066e 0x116c1778003006a 0x14158807705c6 0x19a43f787f30b32)) (q (w 0x361c02d87eb0002 0x2401580110fb2 0x5040574007800e 0x401b8ee10013) (w 0xfe2008c663000e 0x40038569095e 0x112008c0110047 0x702014ca1315ba))) (q (q (w 0x4fa015c00700be 0x1c015802f8cc6 0x3b840298cce8057 0x3bd41298b748067) (w 0x1bc44d082931cbe 0x33dc38287010d0e 0x86c0cf82370026 0x17c002800700e2)) (q (w 0x4401c802b0066 0x399a008c0071132 0x440d780370012 0x8c3318001000e) (w 0x1af434080288013 0x3ad473f84050522 0xfe2009c005033e 0x1c000843906f2)))))))) (q (q (q (q (q (q (w 0xac40098e670047 0x330c038819f01ba 0x2401c8011035e 0x1c0178005000e) (w 0xc427081348027 0x423414984c70992 0x3ad473f84051cbe 0x1c0c73386450046)) (q (w 0x1b3c35f86f10d0a 0x102c3528e610d9a 0x2401c8cc30026 0x1406e8011035e) (w 0x1c4000803702a2 0x2600380ab033e 0x243f2802302f5 0xa4a008c0091b0e))) (q (q (w 0xb64002821b00c2 0x11ec2b285e08027 0x18b415b8ef50c16 0x144ba8a1315ba) (w 0x184431640298002 0x1b1c4ab82df0e82 0x140ed86331dea 0x144009402b8002)) (q (w 0x37c01486bd0056 0x277c19482d90126 0x8c75a8e2b01ae 0xdc2dd850f0282) (w 0x86c3ec87cf0156 0x1c40008d8d0fd6 0x102c2728733000a 0x1f94003819f0022)))) (q (q (q (w 0x260048d870012 0xc00080e30979 0xcdc14580948023 0x9b412e801106ee) (w 0x46001800105de 0xdc00886650011 0x1e2009c001000e 0x44004819b002a)) (q (w 0x400380370006 0x8e0fa8f8c802b 0xdc0088009002a 0x2ca2014c0070002) (w 0x10148158f4f0692 0xa46ee819f01ba 0x4c00a80051dc2 0x4403880090cd2))) (q (q (w 0xa60038001006e 0x288a011c0010045 0x53c15889170082 0x40ac7c58f4f0b32) (w 0x86c00180010cd2 0x6ac0148023000a 0x2403880151dc2 0x1c01b819b0022)) (q (w 0x361a00ac0130002 0x16643e9870d0016 0x1fbc3f9821b0562 0x36343f587f50e66) (w 0x19a400980150fb2 0xdc00880710012 0x40028007001e 0xac45954007838e))))) (q (q (q (q (w 0x10c7a4834905b2 0x51c0574009a05a 0xcc43a3400b8cc6 0x72c7c940118006) (w 0x2c7338f4f0022 0x71c00380030cc6 0x464fa8ab48017 0xea005c00b0099)) (q (w 0xbd2009c001028e 0xacc001808d1942 0x8e0a380158002 0x1c00184630e8d) (w 0x399a015c7730053 0xac03f80291f26 0xa6015807f1e9e 0x241200ac1390029))) (q (q (w 0x1c01480750052 0xc23188f88053 0x19a015c0010cc6 0xa2009c0130566) (w 0x27f2015c0070056 0x37745428ab50096 0xbe7c582af2056 0x1400e806b1a26)) (q (w 0xac00380010cc6 0x7a00ec00b0052 0x7e3b587770a7e 0x398c1d38a2f1b69) (w 0x344c00f82af0032 0x40fc4778663000a 0x70c014802b003a 0xc002814700e6)))) (q (q (q (w 0x3b8200ec02b000e 0x198c00e806b005e 0x140158029000e 0x7602f800b8016) (w 0x114c045814d107d 0x4331800301d2 0x280c008886e803f 0x5404f85350c8a)) (q (w 0x40ac73382af09ca 0x198c01580051f16 0x7c04c88ef003a 0x2e003800b0052) (w 0x1c00580751209 0x23c09c80728017 0xac00585110336 0x200a005c007000a))) (q (q (w 0x199400b401186d6 0x5e332800a802b 0x119c341865513f5 0x3e3481585990692) (w 0x1b9c1588023187a 0x4400a836b000a 0x5c00180070016 0x219a00ac00b0cd2)) (q (w 0x51c0c980c50012 0x5c00a81cf000a 0xc003800b0022 0x19a4000800b055a) (w 0xac452840098016 0x219c816821b05b2 0x199401680431e92 0x1c00180050022)))))) (q (q (q (q (w 0x19a400480150016 0x400940098016 0x24007800306d6 0x60a004c0070016) (w 0xbbc0738375031a 0xc00080070012 0x15a43338024800f 0x1a004c001000e)) (q (w 0x19ac258400b8cce 0x18c004c009000e 0xe4a007c00b0006 0x12400082f3004e) (w 0x1cb406e807c8023 0x41c3fd844d102a 0x1c04e88ef000a 0x2c00780110292))) (q (q (w 0x1c3358ceb0012 0x398c0d18cf08013 0x2c00881410032 0x6c003866b0012) (w 0x152004c0070cd6 0x734198800103ee 0x3d82007c003000e 0x2400181cd0662)) (q (w 0x26003866b000e 0x2412008c1c700fe 0x440038009007a 0x3ffc3058e0c8013) (w 0x3942d9856509b6 0xacc47c849309da 0x3e3481580010006 0x4437380090016)))) (q (q (q (w 0x1612009c0111cce 0x40ac7a785990ca2 0x2740028f8d150a 0x440058009000e) (w 0x82002c01311de 0x142b280010016 0x440098e670a6a 0xb9c09e81f6800b)) (q (w 0xb2400082b3094a 0x160028001800e 0x6473381a31b0d 0x19ac0008011000a) (w 0x19147ce4001800e 0x80410289fb001e 0x40e683310406 0x1c33680070006))) (w 0x2001c00d0003 0x1873500de 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h40 h59 h61 h67 h69 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576201 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3987,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z402 u104 104),Z4058,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1119 82),Z2089,Z3333⟩,⟨⟨Z588,Z4126,Z588,Z588⟩,(R u18 Z1297 18),Z2257,Z3721⟩,⟨Z735,(R u61 Z1466 61),Z2594,Z3921⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,Z948,(R u34 Z1815 34),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3463⟩,⟨⟨Z617,Z4144,Z617,Z617⟩,Z1337,Z2320,Z3792⟩,⟨Z780,Z1513,Z2670,Z3937⟩⟩,⟨⟨⟨Z300,Z4026,Z300,Z300⟩,(R u82 Z999 82),(R Z1904 u69 69),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1214,Z2174,Z3542⟩,⟨⟨Z654,(R Z4161 u126 126),Z654,Z654⟩,Z1395,Z2359,Z3858⟩,⟨Z797,Z1606,Z2736,Z3954⟩⟩,⟨⟨⟨Z346,Z4042,Z346,Z346⟩,(R Z1070 u69 69),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3196⟩,⟨⟨Z539,Z4107,Z539,Z539⟩,Z1262,Z2226,Z3632⟩,⟨Z706,Z1427,(R u128 Z2480 128),Z3903⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R u40 Z2878 40),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),Z1778,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,Z1129,Z2096,Z3341⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,(R u18 Z1305 18),Z2267,Z3758⟩,⟨(R (R Z750 u31 31) u47 47),Z1481,(R (R Z2620 u55 55) u59 59),Z3925⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4014,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z964 u67 67),(R u98 Z1839 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4078 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1186,(R u34 Z2132 34),Z3488⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z784,Z1527,Z2679,Z3942⟩⟩,⟨⟨⟨Z309,Z4030,Z309,Z309⟩,(R u82 Z1009 82),(R u40 (R u34 Z1917 34) 40),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z515,Z4095,Z515,Z515⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨⟨Z663,Z4165,Z663,Z663⟩,Z1401,Z2370,Z3864⟩,⟨Z807,(R (R Z1631 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4046,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u18 Z1077 18),(R u40 Z2013 40),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z545,Z4111,Z545,Z545⟩,Z1268,Z2231,Z3665⟩,⟨Z713,Z1432,Z2525,Z3908⟩,⟨Z829,(R u98 (R u65 Z1694 65) 98),(R u128 Z2903 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3996,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R Z1795 u67 67),Z2978⟩,⟨⟨(R u1 Z417 1),Z4066,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1154 u31 31) u55 55),Z2103,Z3437⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,(R u82 Z1322 82),(R u61 Z2282 61),Z3764⟩,⟨(R Z772 u111 111),(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,Z970,Z1877,(R u128 Z3108 128)⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,Z1191,(R u98 Z2151 98),Z3495⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,Z1375,Z2332,Z3828⟩,⟨Z789,Z1534,Z2692,Z3946⟩⟩,⟨⟨⟨Z316,Z4034,Z316,Z316⟩,Z1021,(R u98 Z1938 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1227,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z671,Z1407,(R Z2380 u126 126),Z3881⟩,⟨Z811,(R u128 Z1648 128),Z2782,Z3962⟩⟩,⟨⟨⟨Z374,Z4050,Z374,Z374⟩,(R u18 Z1088 18),(R u40 Z2020 40),Z3317⟩,⟨⟨Z554,Z4115,Z554,Z554⟩,Z1277,Z2241,Z3684⟩,⟨Z717,Z1440,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),(R u61 Z2919 61),Z3978⟩⟩⟩,⟨⟨⟨⟨Z141,Z4004,Z141,Z141⟩,Z926,(R u34 Z1802 34),Z2995⟩,⟨⟨(R u1 Z424 1),Z4070,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1161,Z2114,Z3452⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,(R u82 Z1329 82),(R u61 Z2296 61),Z3784⟩,⟨(R (R Z776 u95 95) u111 111),Z1503,Z2652,Z3933⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,(R u18 Z983 18),Z1892,Z3113⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,Z1210,(R u98 Z2158 98),Z3521⟩,⟨⟨Z647,(R Z4157 u126 126),Z647,Z647⟩,(R Z1391 u123 123),Z2343,Z3842⟩,⟨Z793,(R Z1549 u126 126),Z2699,Z3950⟩⟩,⟨⟨⟨Z320,Z4038,Z320,Z320⟩,Z1051,(R Z1955 u104 104),(R u61 Z3184 61)⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z702,Z1423,(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z815,(R Z1653 u95 95),(R Z2801 u126 126),Z3966⟩⟩,⟨⟨⟨Z385,Z4054,Z385,Z385⟩,(R u82 Z1109 82),(R u40 Z2031 40),Z3324⟩,⟨⟨(R Z562 u67 67),Z4121,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1286,Z2253,Z3704⟩,⟨Z721,(R u61 Z1454 61),(R u98 (R u82 Z2577 82) 98),(R Z3917 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2946,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3988,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z902 82),Z1746,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z403 u104 104),Z4059,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1120 82),Z2091,Z3335⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,(R u18 Z1299 18),Z2258,Z3722⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1467 61),(R (R Z2615 u55 55) u59 59),Z3922⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4010,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z950,(R u98 Z1827 98),(R Z3017 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3464⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨Z781,Z1514,Z2671,Z3938⟩⟩,⟨⟨⟨Z302,Z4027,Z302,Z302⟩,(R u82 Z1000 82),Z1905,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R Z511 u66 66),Z4092,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1215,(R (R Z2191 u47 47) u59 59),Z3543⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,Z1397,Z2362,Z3860⟩,⟨Z804,(R (R Z1628 u31 31) u64 64),Z2745,Z3955⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4043,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z1072 u69 69),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,Z1264,Z2228,Z3637⟩,⟨Z707,Z1428,(R (R Z2483 u104 104) u111 111),Z3904⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u55 55) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),Z1780,Z2965⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1135,Z2097,Z3352⟩,⟨⟨Z601,Z4131,Z601,Z601⟩,(R u18 Z1306 18),Z2270,Z3760⟩,⟨Z751,Z1490,Z2624,Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4015 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z966 u67 67),(R u98 Z1840 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,(R u34 Z2134 34),Z3489⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3813⟩,⟨Z785,Z1528,Z2680,Z3943⟩⟩,⟨⟨⟨Z310,Z4031,Z310,Z310⟩,(R u82 Z1010 82),(R u40 (R u34 Z1918 34) 40),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z518,Z4096,Z518,Z518⟩,Z1222,Z2198,Z3575⟩,⟨⟨(R Z665 u69 69),(R Z4166 u126 126),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1402,(R Z2376 u126 126),Z3866⟩,⟨Z808,(R Z1632 u64 64),(R (R Z2752 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨Z353,Z4047,Z353,Z353⟩,(R u18 Z1081 18),(R u40 Z2014 40),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,Z1271,Z2233,Z3670⟩,⟨Z714,Z1436,Z2537,Z3909⟩,⟨Z830,(R u98 (R u65 Z1695 65) 98),(R (R Z2908 u104 104) u119 119),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R Z916 u66 66) 82),(R Z1796 u67 67),Z2981⟩,⟨⟨(R u1 Z420 1),Z4067,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1155 u31 31) u55 55),Z2106,Z3439⟩,⟨⟨Z607,Z4136,Z607,Z607⟩,(R u82 Z1323 82),(R u61 Z2286 61),Z3765⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3930⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,(R u18 Z972 18),Z1880,(R u128 Z3109 128)⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,Z1192,(R u98 Z2152 98),Z3496⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,Z1381,Z2333,Z3829⟩,⟨Z790,Z1538,Z2694,Z3947⟩⟩,⟨⟨⟨Z317,Z4035,Z317,Z317⟩,Z1023,(R u98 Z1948 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,Z1228,(R Z2218 u111 111),Z3613⟩,⟨Z694,Z1412,(R Z2381 u126 126),Z3895⟩,⟨Z812,(R u128 Z1650 128),Z2783,Z3963⟩⟩,⟨⟨⟨Z380,Z4051,Z380,Z380⟩,(R u82 Z1103 82),(R u40 Z2021 40),Z3318⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,Z1280,Z2242,Z3686⟩,⟨Z718,Z1442,(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),Z2922,Z3979⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4006,(R Z165 u2 2),(R Z165 u2 2)⟩,Z935,(R u40 (R u34 Z1810 34) 40),Z3001⟩,⟨⟨(R u1 Z426 1),Z4071,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1167,Z2115,Z3458⟩,⟨⟨Z614,(R Z4140 u126 126),Z614,Z614⟩,(R u82 Z1331 82),Z2307,Z3787⟩,⟨Z777,Z1504,Z2655,Z3934⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4023,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u18 Z985 18),(R Z1900 u69 69),(R u128 Z3114 128)⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,Z1211,(R u98 Z2160 98),Z3536⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R (R Z1392 u95 95) u123 123),Z2345,Z3847⟩,⟨Z794,(R Z1550 u126 126),Z2700,Z3951⟩⟩,⟨⟨⟨Z334,Z4039,Z334,Z334⟩,Z1053,Z1958,(R u61 Z3186 61)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,Z1239,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z703,Z1424,(R u128 Z2473 128),Z3900⟩,⟨Z816,Z1659,(R Z2804 u126 126),Z3967⟩⟩,⟨⟨⟨Z391,Z4055,Z391,Z391⟩,(R u82 Z1113 82),Z2064,Z3325⟩,⟨⟨(R Z564 u67 67),Z4122,(R Z564 u67 67),(R Z564 u67 67)⟩,Z1288,Z2254,Z3706⟩,⟨Z723,(R u61 Z1456 61),(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2947,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3989,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z903 82),Z1763,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z404 u104 104),Z4060,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1121 82),Z2093,Z3337⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,(R u18 Z1302 18),Z2259,Z3724⟩,⟨(R (R Z748 u31 31) u47 47),Z1478,(R (R Z2616 u55 55) u59 59),Z3923⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4011,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z952,(R u98 Z1828 98),Z3071⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u34 Z2125 34),Z3465⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨Z782,Z1515,Z2673,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z305,Z4028,Z305,Z305⟩,(R u82 Z1007 82),(R u40 (R u34 Z1906 34) 40),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1216,(R (R Z2193 u47 47) u59 59),Z3559⟩,⟨⟨Z657,Z4163,Z657,Z657⟩,Z1399,Z2364,Z3861⟩,⟨Z805,(R (R Z1629 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4044,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1074 u69 69),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,Z1265,Z2229,Z3639⟩,⟨Z709,Z1429,Z2488,Z3905⟩,⟨Z821,(R u98 (R u65 Z1689 65) 98),(R u128 Z2896 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),Z1789,Z2966⟩,⟨⟨(R u1 Z411 1),(R Z4064 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1151 u31 31) u55 55),Z2100,Z3395⟩,⟨⟨Z604,(R Z4132 u126 126),Z604,Z604⟩,(R u82 Z1316 82),Z2275,Z3762⟩,⟨Z752,(R Z1494 u95 95),Z2636,Z3927⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4016 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z967 u67 67),(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,(R u98 Z2145 98),Z3491⟩,⟨⟨Z630,(R Z4151 u126 126),Z630,Z630⟩,Z1369,Z2330,Z3823⟩,⟨Z786,Z1529,Z2681,Z3944⟩⟩,⟨⟨⟨Z314,Z4032,Z314,Z314⟩,(R u82 Z1011 82),(R u98 Z1936 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,Z1224,Z2200,Z3577⟩,⟨⟨(R Z666 u69 69),(R Z4167 u126 126),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1404,(R Z2378 u126 126),Z3868⟩,⟨Z809,(R u128 Z1645 128),Z2753,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4048,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1082 18),(R u40 Z2016 40),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z550,(R Z4113 u126 126),Z550,Z550⟩,Z1273,Z2235,Z3680⟩,⟨Z715,Z1437,Z2538,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2912,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,Z1799,Z2990⟩,⟨⟨(R u1 Z421 1),Z4068,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1156,Z2109,Z3445⟩,⟨⟨Z611,Z4137,Z611,Z611⟩,(R u82 Z1325 82),(R u61 Z2293 61),Z3773⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3931⟩⟩,⟨⟨⟨Z288,Z4020,Z288,Z288⟩,(R u18 Z981 18),Z1881,(R u128 Z3110 128)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1200,(R u98 Z2154 98),Z3498⟩,⟨⟨Z643,Z4155,Z643,Z643⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3830⟩,⟨Z791,Z1540,Z2696,Z3948⟩⟩,⟨⟨⟨Z318,Z4036,Z318,Z318⟩,Z1026,(R u98 Z1949 98),(R u61 Z3182 61)⟩,⟨⟨Z525,(R Z4101 u126 126),Z525,Z525⟩,Z1230,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z695,Z1413,Z2435,Z3896⟩,⟨Z813,(R u128 Z1651 128),Z2789,Z3964⟩⟩,⟨⟨⟨Z382,Z4052,Z382,Z382⟩,(R u82 Z1107 82),(R u40 Z2025 40),Z3319⟩,⟨⟨(R Z559 u67 67),Z4119,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1282,Z2250,Z3688⟩,⟨Z719,Z1446,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),(R u61 Z2931 61),(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z937,(R u40 (R u34 Z1811 34) 40),(R Z3012 u126 126)⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1177 u95 95) u119 119),Z2116,Z3460⟩,⟨⟨Z615,Z4141,Z615,Z615⟩,(R u82 Z1332 82),Z2309,Z3789⟩,⟨Z778,Z1510,Z2656,Z3935⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4024,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z997 82),(R Z1901 u69 69),(R u128 Z3115 128)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,Z1212,(R u98 Z2161 98),Z3539⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,(R (R Z1393 u95 95) u123 123),Z2356,Z3848⟩,⟨Z795,(R Z1551 u126 126),Z2732,Z3952⟩⟩,⟨⟨⟨Z335,Z4040,Z335,Z335⟩,Z1058,(R (R Z1984 u47 47) u55 55),(R u61 Z3187 61)⟩,⟨⟨Z531,Z4105,Z531,Z531⟩,Z1248,Z2223,Z3619⟩,⟨Z704,Z1425,Z2474,Z3901⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R Z2805 u126 126),Z3968⟩⟩,⟨⟨⟨Z400,Z4056,Z400,Z400⟩,(R u82 Z1114 82),Z2076,Z3327⟩,⟨⟨Z565,(R Z4123 u126 126),Z565,Z565⟩,(R u18 Z1290 18),Z2255,Z3716⟩,⟨Z724,(R u61 Z1457 61),(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),Z2948,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z906 82),Z1777,(R Z2963 u125 125)⟩,⟨⟨(R Z405 u104 104),Z4061,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1126,Z2094,Z3339⟩,⟨⟨Z594,Z4129,Z594,Z594⟩,(R u18 Z1303 18),Z2262,Z3756⟩,⟨(R (R Z749 u31 31) u47 47),Z1479,(R (R Z2619 u55 55) u59 59),Z3924⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4012,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z961,(R u98 Z1829 98),Z3091⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1184,(R u34 Z2126 34),Z3467⟩,⟨⟨Z620,Z4147,Z620,Z620⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨Z783,Z1516,Z2678,Z3940⟩⟩,⟨⟨⟨Z308,Z4029,Z308,Z308⟩,(R u82 Z1008 82),(R u40 (R u34 Z1916 34) 40),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z513,Z4094,Z513,Z513⟩,Z1217,(R (R Z2195 u47 47) u59 59),Z3560⟩,⟨⟨Z660,(R Z4164 u126 126),Z660,Z660⟩,Z1400,Z2368,Z3863⟩,⟨Z806,(R (R Z1630 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4045,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1075 u69 69),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z544,Z4110,Z544,Z544⟩,Z1267,Z2230,Z3641⟩,⟨Z710,Z1430,Z2513,Z3906⟩,⟨Z823,(R u98 (R u65 Z1692 65) 98),(R u128 Z2900 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3994,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u82 Z912 82),(R Z1794 u67 67),Z2969⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1153 u31 31) u55 55),Z2102,Z3434⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u82 Z1319 82),Z2276,Z3763⟩,⟨Z761,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4017,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z969 u67 67),Z1852,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1190,(R u98 Z2148 98),Z3493⟩,⟨⟨Z632,(R Z4152 u126 126),Z632,Z632⟩,Z1370,Z2331,Z3826⟩,⟨Z787,Z1532,Z2682,Z3945⟩⟩,⟨⟨⟨Z315,(R Z4033 u126 126),Z315,Z315⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z520,Z4098,Z520,Z520⟩,Z1225,Z2211,Z3578⟩,⟨(R Z668 u69 69),Z1406,(R Z2379 u126 126),Z3875⟩,⟨Z810,(R u128 Z1647 128),Z2778,Z3961⟩⟩,⟨⟨⟨(R u40 Z373 40),(R Z4049 u126 126),(R u40 Z373 40),(R u40 Z373 40)⟩,(R u18 Z1087 18),(R u40 Z2019 40),(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z551,Z4114,Z551,Z551⟩,Z1274,Z2236,Z3683⟩,⟨Z716,Z1439,Z2539,Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),(R u61 Z2918 61),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R u40 (R u34 Z1800 34) 40),Z2994⟩,⟨⟨(R u1 Z423 1),Z4069,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1158,Z2112,Z3449⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,(R u82 Z1328 82),(R u61 Z2295 61),Z3774⟩,⟨(R (R Z775 u95 95) u111 111),Z1500,Z2647,Z3932⟩⟩,⟨⟨⟨Z289,Z4021,Z289,Z289⟩,(R u18 Z982 18),Z1886,Z3112⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1202,(R u98 Z2157 98),Z3517⟩,⟨⟨Z645,Z4156,Z645,Z645⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3832⟩,⟨Z792,(R Z1548 u126 126),Z2697,Z3949⟩⟩,⟨⟨⟨Z319,Z4037,Z319,Z319⟩,Z1048,(R u98 Z1950 98),(R u61 Z3183 61)⟩,⟨⟨Z528,(R Z4102 u126 126),Z528,Z528⟩,Z1234,(R Z2220 u123 123),Z3616⟩,⟨Z701,Z1421,(R u40 Z2453 40),Z3897⟩,⟨Z814,(R u128 Z1652 128),Z2795,Z3965⟩⟩,⟨⟨⟨Z384,Z4053,Z384,Z384⟩,(R u82 Z1108 82),(R u40 Z2028 40),Z3321⟩,⟨⟨(R Z560 u67 67),Z4120,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1285,Z2252,Z3697⟩,⟨Z720,Z1447,(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z2932,Z3982⟩⟩⟩,⟨⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z941,(R u34 Z1813 34),(R Z3013 u126 126)⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3462⟩,⟨⟨Z616,Z4142,Z616,Z616⟩,(R u82 Z1334 82),Z2311,Z3791⟩,⟨Z779,Z1512,Z2665,Z3936⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4025,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z998 82),(R Z1903 u69 69),(R Z3121 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4090,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1213,Z2170,Z3540⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,Z1394,Z2357,Z3854⟩,⟨Z796,(R Z1552 u126 126),Z2733,Z3953⟩⟩,⟨⟨⟨Z336,Z4041,Z336,Z336⟩,Z1064,Z1997,Z3195⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,Z1260,Z2224,Z3620⟩,⟨Z705,Z1426,(R u128 Z2477 128),Z3902⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),Z2859,Z3969⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4057,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1115 82),Z2077,Z3328⟩,⟨⟨Z572,Z4124,Z572,Z572⟩,(R u18 Z1293 18),Z2256,Z3719⟩,⟨Z726,(R u61 Z1465 61),(R u98 (R u82 Z2587 82) 98),Z3920⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2958,Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
