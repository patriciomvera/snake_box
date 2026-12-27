import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2541169 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241328242) (lf 155655) (lf 155655)) (lf 129204361715851) (lf 132505178579089) (lf 3211535)) (node (lf 113811198697607) (lf 1466419) (lf 51133398229021) (lf 3440993)) (node (lf 8043492070650799079562) (lf 35738222026797) (lf 1908841) (lf 15704342552)) (node (lf 123708011454609) (lf 14564270279) (lf 64329148424243) (lf 12214796342))) (node (node (lf 10134610055) (lf 12685025453) (lf 6241820693) (lf 3178789)) (node (lf 10134659219) (lf 4094107701) (lf 123709890863261) (lf 3342701)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 130307900137643) (lf 128653330300956)) (node (lf 1417379) (lf 129206509461643) (lf 134706483601589) (lf 123158187999296))) (node (node (lf 13624254603) (lf 1071953480082833550) (lf 5839052823) (lf 3211577)) (node (lf 100615985488019) (lf 100617327796375) (lf 1585320401323032608) (lf 3391869)) (node (lf 999887088878043278) (lf 1441187618644951072) (lf 139104127639757) (lf 133051511095326)) (node (lf 100617059360903) (lf 15906513101) (lf 8121032761) (lf 14630469718))) (node (node (lf 25840603750411) (lf 132503030849709) (lf 122610379350219) (lf 3342661)) (node (lf 50029859659787) (lf 106115288719529) (lf 827491) (lf 15369109520)) (node (lf 35736342732817) (lf 1876169) (lf 16040943791) (lf 16107462768)) (node (lf 15637815465) (lf 8781650092566125297806) (lf 1958111) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 8633913990596238000266) (lf 132506252353681) (lf 3424537)) (node (lf 1187857) (lf 133603213615283) (lf 68725987057741) (lf 3539297)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 13282196222757233557544) (lf 86871887822876)) (node (lf 1008911880453062800) (lf 14027399305) (lf 134156727894226) (lf 12482953274))) (node (node (lf 13355901063) (lf 1433647) (lf 16443416787) (lf 3162407)) (node (lf 14161207443) (lf 12416622771) (lf 8265136760400524181660) (lf 3482023)) (node (lf 1302559) (lf 106115557073053) (lf 1071986469458493610) (lf 138548935098396)) (node (lf 1876137) (lf 5436448843) (lf 1135041811574325428) (lf 133053792796736))) (node (node (lf 11476885643) (lf 35737416622121) (lf 53332287348761) (lf 3506491)) (node (lf 84628054252200188107210772) (lf 100617260679318) (lf 123710025212113) (lf 3383707)) (node (lf 18144022470673) (lf 106115490054304) (lf 139104127393965) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 1695823) (lf 2072701) (lf 15704342614))) (node (node (lf 81605370723237347941498886) (lf 106114751783057) (lf 122610245066907) (lf 3359055)) (node (lf 102815008792731) (lf 105565532881064) (lf 1876195) (lf 138548129792016)) (node (lf 53328528744465) (lf 125358554317000) (lf 1974385) (lf 16912769148)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 3195139) (lf 16108003440)))) (node (node (node (lf 89070240874630) (lf 7315234859) (lf 63228026216531) (lf 3490077)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 139103053766869) (lf 3309929)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 1925227) (lf 102265050841116)) (node (lf 811043) (lf 1663051) (lf 133605831098546) (lf 15369453626))) (node (node (lf 109962438189190) (lf 1360112928808026126) (lf 16443482325) (lf 3359023)) (node (lf 1220629) (lf 16443187381) (lf 15101321375) (lf 3252619)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 62129722712141) (lf 105563719991326)) (node (lf 1026919682631073954) (lf 7315628109) (lf 942167) (lf 983107))) (node (node (lf 9887797121271134789642) (lf 62126769446959) (lf 66526963769369) (lf 3408193)) (node (lf 17044376608787) (lf 66524279136281) (lf 1013431976714764448) (lf 10939924496)) (node (lf 35736342749209) (lf 614467) (lf 9298226494919463764140) (lf 13825761358)) (node (lf 3825606697) (lf 1504246261309030414) (lf 1711436585126035516) (lf 16912449622))) (node (node (lf 113809185431687) (lf 132504104607917) (lf 990912328639266970) (lf 3539279)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 15638225063) (lf 12214255640)) (node (lf 106113677910173) (lf 113812943986823) (lf 132507057856689) (lf 131953073193006)) (node (lf 102816082665643) (lf 62127843434513) (lf 3326211) (lf 16913309820)))) (node (node (node (lf 2617368583) (lf 11879686315) (lf 133605361344659) (lf 3440927)) (node (lf 1204243) (lf 1482805) (lf 139103053766813) (lf 3457387)) (node (lf 103914386186381) (lf 139101174472891) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 1859747) (lf 99739700883462732043010058) (lf 68727597867061) (lf 138550948364346))) (node (node (lf 5033287691) (lf 96218744414351) (lf 5973401671) (lf 3522863)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 1008928926708908190) (lf 3539321)) (node (lf 122606352326799) (lf 35738222010417) (lf 110016824881924623227781164) (lf 123155906297886)) (node (lf 11745435815) (lf 14832738507) (lf 8121131113) (lf 128656685744206))) (node (node (lf 1171471) (lf 62126769446953) (lf 1558296054712647706) (lf 3522881)) (node (lf 32437539397651) (lf 66524816023593) (lf 1859683) (lf 113259361976336)) (node (lf 53330676293663) (lf 696397) (lf 16175194319) (lf 15033720928)) (node (lf 11879653543) (lf 113813078204559) (lf 139104597409980) (lf 131956025983066))) (node (node (lf 96217938911371) (lf 132503030800529) (lf 53332555817037) (lf 3490139)) (node (lf 120407194820747) (lf 103366643761306) (lf 130857454813350) (lf 704536)) (node (lf 123708011454623) (lf 7047094345) (lf 1085498367650955440) (lf 12214517814)) (node (lf 129205167038635) (lf 132506252353743) (lf 3547567) (lf 138554169589866))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554706460786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 132506252353737) (lf 3522833)) (node (lf 113811198828687) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3473761)) (node (lf 8043618172539944263826) (lf 35738222026781) (lf 66528037642313) (lf 16107044888)) (node (lf 1008894837821505680) (lf 15638012103) (lf 134706483716275) (lf 105565599039546))) (node (node (lf 11208351879) (lf 15906250925) (lf 7852433429) (lf 3195173)) (node (lf 14161191059) (lf 3825639445) (lf 139103322218653) (lf 3285391)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 131407411962027) (lf 131951865233436)) (node (lf 1482915) (lf 981897982156300426) (lf 139104664330421) (lf 15369502784))) (node (node (lf 10403045515) (lf 1071952929991475342) (lf 53332287348821) (lf 3359035)) (node (lf 100615985488007) (lf 101167352135846) (lf 1585320401054597152) (lf 3416479)) (node (lf 999887088878010510) (lf 106115557171377) (lf 139104127639725) (lf 10604183582)) (node (lf 12282355879) (lf 14027432077) (lf 8120901689) (lf 15033172054))) (node (node (lf 25840603750407) (lf 106114751783081) (lf 122610379350171) (lf 3342663)) (node (lf 50031738740763) (lf 105565532897460) (lf 860261) (lf 128652524994576)) (node (lf 53328528777233) (lf 1745101) (lf 1958095) (lf 16241680498)) (node (lf 12416524425) (lf 8781650092566125265038) (lf 1949918) (lf 15033368672)))) (node (node (node (lf 1204363) (lf 8633913991695749628042) (lf 8265082710607389065360) (lf 3522841)) (node (lf 82209907356971112272592904) (lf 133602810945683) (lf 68725987057693) (lf 3162467)) (node (lf 1286173) (lf 35738221977629) (lf 16175145161) (lf 10469269532)) (node (lf 319523) (lf 15638143177) (lf 134156727894194) (lf 119859250413626))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 14295916693) (lf 3211559)) (node (lf 12013756563) (lf 12685058227) (lf 9298167940976408625308) (lf 3506545)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 1071985919098699946) (lf 10940039198)) (node (lf 1482925) (lf 6241755211) (lf 991347) (lf 12885884992))) (node (node (lf 13624369291) (lf 26941189333009) (lf 66526426882073) (lf 3522875)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 123710025212065) (lf 9663873040)) (node (lf 35736342749213) (lf 106115489988768) (lf 9298240007368016167116) (lf 12482723875)) (node (lf 1384489) (lf 44535523139599) (lf 1711436585663037532) (lf 16107044950))) (node (node (lf 87420906365067) (lf 132504104607919) (lf 999920078253867210) (lf 3408207)) (node (lf 120407194837147) (lf 1531963) (lf 1908965) (lf 10469212184)) (node (lf 53330676293657) (lf 1630279) (lf 1657386792527921200) (lf 105564793733166)) (node (lf 1400875) (lf 44535523123217) (lf 3227907) (lf 16242221170)))) (node (node (node (lf 1105927) (lf 4094042157) (lf 102158438002440724053245970) (lf 3522845)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 121510733455517) (lf 3342697)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 1368227) (lf 50033081294923) (lf 2007157) (lf 128655343566906))) (node (node (lf 2885787659) (lf 97318524510375) (lf 14832803989) (lf 3408175)) (node (lf 10182981059645553156114) (lf 12685058197) (lf 14967070927) (lf 3342711)) (node (lf 88521357615255) (lf 9298010295745849426076) (lf 62129722712109) (lf 113260301500446)) (node (lf 1368103) (lf 6241755149) (lf 942135) (lf 13825130574))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 14564360392) (lf 3440961)) (node (lf 17044376608779) (lf 35737953542169) (lf 1013431976714698912) (lf 95667175669776)) (node (lf 53328528793625) (lf 680003) (lf 9298240007367613317292) (lf 704547)) (node (lf 3288670217) (lf 1504245711217672206) (lf 139104664527069) (lf 123159932829786))) (node (node (lf 96217938927759) (lf 132503030833297) (lf 999919527894007962) (lf 3277139)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 15637995687) (lf 12482723864)) (node (lf 123705863954589) (lf 13893165191) (lf 1085498367919587536) (lf 11677925422)) (node (lf 96218878664843) (lf 62128917192781) (lf 3350935) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 12684992683) (lf 119860996235410) (lf 3473695)) (node (lf 1812111379) (lf 3825639475) (lf 139103322218709) (lf 3506539)) (node (lf 121508719763613) (lf 103916399665309) (lf 131407546245291) (lf 123155772080156)) (node (lf 434217) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 113262583201856))) (node (node (lf 9597722763) (lf 131403384971407) (lf 5973401623) (lf 3162419)) (node (lf 17044108140551) (lf 1499191) (lf 1843297) (lf 3187075)) (node (lf 122606218076311) (lf 1441187618913452080) (lf 139104396091627) (lf 15369224222)) (node (lf 100616656707719) (lf 15906480331) (lf 8121131097) (lf 131955220676686))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 1558296054712582170) (lf 3547567)) (node (lf 50031738724379) (lf 66524816023577) (lf 13060808269526108487714) (lf 9664380944)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 16175194287) (lf 1876131)) (node (lf 12416524455) (lf 122609439662223) (lf 139104597278908) (lf 14630715482))) (node (node (lf 113811198697611) (lf 132504104607889) (lf 68725987057755) (lf 3318163)) (node (lf 120409073901723) (lf 102816283967642) (lf 127558517047462) (lf 14630469656)) (node (lf 106113677893777) (lf 5436416009) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 129204227498123) (lf 132505178595473) (lf 3383707) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 16912449656) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 123709085524113) (lf 3178773)) (node (lf 7600770206283894702214) (lf 102816619602099) (lf 68725987057749) (lf 3490145)) (node (lf 8043618172539944263818) (lf 68723839311931) (lf 66528037642281) (lf 983064)) (node (lf 1008911880453079196) (lf 14564335817) (lf 134706483585203) (lf 12482797626))) (node (node (lf 13355835527) (lf 12684992653) (lf 14564368595) (lf 3309861)) (node (lf 10403111059) (lf 7852204085) (lf 139103053717661) (lf 3375473)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 1071986469458690250) (lf 133051376877596)) (node (lf 1417385) (lf 1053955576194228362) (lf 1135041812513980596) (lf 128655746220096))) (node (node (lf 11476787339) (lf 1450033) (lf 53332287348809) (lf 3391803)) (node (lf 86871553228934) (lf 101167352135830) (lf 12986944727638820388896) (lf 3506557)) (node (lf 1318945) (lf 106115557171361) (lf 139104396091597) (lf 138549069316126)) (node (lf 11745419399) (lf 15906611405) (lf 66527500640313) (lf 827478))) (node (node (lf 43432789794823) (lf 97318524493969) (lf 121510733439179) (lf 3162443)) (node (lf 87421711769747) (lf 101717040857256) (lf 893029) (lf 131951059927056)) (node (lf 53330676293661) (lf 1876173) (lf 1958063) (lf 983075)) (node (lf 15637881001) (lf 1712209) (lf 3162371) (lf 138553498501216)))) (node (node (node (lf 1335435) (lf 1417261) (lf 8855378520966094717072) (lf 3375389)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 139103322218715) (lf 3309923)) (node (lf 85835946946058649289785356) (lf 68723839311925) (lf 16175145129) (lf 10940022812)) (node (lf 352291) (lf 14564270217) (lf 134156727763122) (lf 123157785346106))) (node (node (lf 40133852274697) (lf 1360113478899417102) (lf 16443449557) (lf 3309863)) (node (lf 14161240211) (lf 16443154611) (lf 15101321435) (lf 3539313)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 1941613) (lf 100066161770526)) (node (lf 1876141) (lf 7315497035) (lf 991319) (lf 138551351017536))) (node (node (lf 13624500363) (lf 62125695688745) (lf 66526963769429) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 123710025113761) (lf 85771570872336)) (node (lf 53328528793629) (lf 106115221553312) (lf 9298240007368016167084) (lf 12483584058)) (node (lf 3288670247) (lf 1504246261309063238) (lf 1711436585663037500) (lf 16241279062))) (node (node (lf 87420906365063) (lf 132503030849681) (lf 999920078253867162) (lf 3457359)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 1941733) (lf 10603446296)) (node (lf 53330676293649) (lf 12027664485213765386246) (lf 1657386792527724592) (lf 11677646894)) (node (lf 58827831877675) (lf 62128917192783) (lf 3260675) (lf 983141)))) (node (node (node (lf 1006706695) (lf 7315267629) (lf 133605361361107) (lf 3359007)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 139103053766861) (lf 3359083)) (node (lf 103914654638235) (lf 106115557187757) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 1400995) (lf 58829979639883) (lf 68727597867123) (lf 131953878499386))) (node (node (lf 1812062219) (lf 97318524510351) (lf 16443416725) (lf 3457327)) (node (lf 116560313360530) (lf 16443220149) (lf 14967070879) (lf 3424633)) (node (lf 122606352326811) (lf 9298023808193998979228) (lf 68726792478765) (lf 10603905054)) (node (lf 10846928731713944436742) (lf 7315496973) (lf 712759) (lf 119860592590926))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 1794139) (lf 3473729)) (node (lf 32437673631771) (lf 66524816023605) (lf 1013431976446263456) (lf 102264245534736)) (node (lf 35736342749201) (lf 811075) (lf 16175194347) (lf 1335382)) (node (lf 7046832169) (lf 114912858300615) (lf 139104664395965) (lf 15369715802))) (node (node (lf 113810124972175) (lf 106114751733905) (lf 1810525) (lf 3359067)) (node (lf 120407194820755) (lf 103366643826858) (lf 16040878247) (lf 12885426200)) (node (lf 106113677910161) (lf 113263121064070) (lf 1085498367919587504) (lf 102266795671606)) (node (lf 129204361732267) (lf 62128917192777) (lf 3482023) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 11611234445) (lf 7852433491) (lf 3490079)) (node (lf 3422773267) (lf 4094074931) (lf 123709890928797) (lf 3539307)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 130307900334283) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 139104664576213) (lf 12885606464))) (node (node (lf 10403029131) (lf 1071953480082866342) (lf 5839151175) (lf 3309875)) (node (lf 47830836387863) (lf 101717107957927) (lf 1585320401323098192) (lf 3219847)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 132507057873101) (lf 128653464518686)) (node (lf 12282306727) (lf 13758980237) (lf 8121131065) (lf 13825409102))) (node (node (lf 43432789811215) (lf 106114751783085) (lf 1558295504352788506) (lf 3178821)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 16309379299) (lf 119856431841296)) (node (lf 35736342732825) (lf 1679561) (lf 1958123) (lf 15704809578)) (node (lf 15637749927) (lf 8191291231262545068174) (lf 139104060407996) (lf 138553095848026))) (node (node (lf 96217938911367) (lf 8855301943827497320616) (lf 53332555816989) (lf 3375457)) (node (lf 120409073868947) (lf 1548349) (lf 130857454583974) (lf 15033171992)) (node (lf 123705863938193) (lf 7047159881) (lf 1990771) (lf 15369420854)) (node (lf 102816082649227) (lf 132506252353741) (lf 3178765) (lf 16107110512))))) (node (node (node (node (lf 1204359) (lf 8633859947400709554314) (lf 132505178546321) (lf 3375385)) (node (lf 7600842263877932630150) (lf 133602945179827) (lf 53332555767837) (lf 3514795)) (node (lf 8043618171440365453450) (lf 68723570860085) (lf 62129453998121) (lf 16912449560)) (node (lf 1008911880453079184) (lf 15638077641) (lf 133605898215603) (lf 113262180548666))) (node (node (lf 11208417415) (lf 15906349229) (lf 14832804051) (lf 3326245)) (node (lf 12013723795) (lf 4094074901) (lf 139103053652125) (lf 3457393)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 1071986469458690218) (lf 10469965852)) (node (lf 1482921) (lf 1053962173263995018) (lf 1103514964915290292) (lf 131954281152576))) (node (node (lf 13624270987) (lf 35737416622125) (lf 66526963769431) (lf 3473723)) (node (lf 48932092846101) (lf 101167352037526) (lf 123710025212121) (lf 3539325)) (node (lf 18144022470681) (lf 106115490054320) (lf 139104396091565) (lf 11678277678)) (node (lf 12282290311) (lf 15906480269) (lf 13872496542763149099064) (lf 1876054))) (node (node (lf 43433863667727) (lf 132503030849705) (lf 121510733439131) (lf 3195211)) (node (lf 87421711769739) (lf 105565532897448) (lf 958565) (lf 9664659472)) (node (lf 35736342700049) (lf 1876181) (lf 16040714415) (lf 1335416)) (node (lf 15637749897) (lf 53331750412365) (lf 3187075) (lf 15705350250)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 1728595) (lf 3391773)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 123709890977949) (lf 3342691)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 1080992018976014504) (lf 100066027552796)) (node (lf 417827) (lf 15638012041) (lf 1099011914909499570) (lf 12483076154))) (node (node (lf 92918464454791) (lf 1360113478899384334) (lf 14564368533) (lf 3326247)) (node (lf 14161436819) (lf 12685090997) (lf 15101321423) (lf 3342709)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 68727060930667) (lf 102265185058846)) (node (lf 1876149) (lf 7315529805) (lf 991287) (lf 704579))) (node (node (lf 9887797121270329483274) (lf 35737416622097) (lf 66526963769417) (lf 3375425)) (node (lf 1269787) (lf 66524816023607) (lf 1013431976714764496) (lf 86871082516496)) (node (lf 18144022437905) (lf 581699) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 3825541159) (lf 1504246261309063182) (lf 1711436585662906428) (lf 983126))) (node (node (lf 96216999387271) (lf 106114751766673) (lf 999920078253801626) (lf 3490127)) (node (lf 102814874558603) (lf 1414163272303001626) (lf 2007269) (lf 1335320)) (node (lf 88521357631633) (lf 13893181639) (lf 1657386792259289136) (lf 15369355310)) (node (lf 58827831894059) (lf 53331750412305) (lf 3293443) (lf 1876088)))) (node (node (node (lf 1543626759) (lf 7315234829) (lf 133604958691475) (lf 3408159)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 121510733389981) (lf 3391851)) (node (lf 121506840682651) (lf 106115557187741) (lf 1630362445917274154) (lf 10469687324)) (node (lf 1466531) (lf 58829174300683) (lf 68727597867093) (lf 12483231802))) (node (node (lf 2885804043) (lf 97318524477583) (lf 5973401683) (lf 3506479)) (node (lf 1237015) (lf 16443154581) (lf 14966972575) (lf 3449251)) (node (lf 122606352326807) (lf 1581121) (lf 110016824868412175078228012) (lf 119857371365406)) (node (lf 100617059377319) (lf 14027432139) (lf 1684412238985347126) (lf 15369617486))) (node (node (lf 918828892453707914) (lf 35737416572945) (lf 1558296054712647754) (lf 3506497)) (node (lf 50029859676187) (lf 35737953443865) (lf 1013430876934635680) (lf 105562780467216)) (node (lf 53328528793617) (lf 630857) (lf 1974511) (lf 14631067738)) (node (lf 7046897705) (lf 122609573945543) (lf 139104597410012) (lf 128657491050586))) (node (node (lf 113811198713999) (lf 132504104607913) (lf 53332555817045) (lf 3391835)) (node (lf 102815008776331) (lf 103366643826842) (lf 130857454813382) (lf 13825064984)) (node (lf 123705863954577) (lf 1646665) (lf 1085498367919390896) (lf 105565330604086)) (node (lf 102815948431499) (lf 62128917192721) (lf 3514795) (lf 15704457322)))) (node (node (node (lf 9597689991) (lf 15906218155) (lf 5704933397) (lf 3522847)) (node (lf 5570453523) (lf 7852171315) (lf 139103322218701) (lf 3309933)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 130307900334251) (lf 15369207836)) (node (lf 1384611) (lf 129207314784459) (lf 139104664576181) (lf 119859653066816))) (node (node (lf 11476770955) (lf 1071953480082866318) (lf 5839151127) (lf 3326259)) (node (lf 47830836371475) (lf 101717107957911) (lf 1585320401323098144) (lf 3375485)) (node (lf 999887088878043286) (lf 1441187618913386528) (lf 132507057873069) (lf 131951999451166)) (node (lf 11342766215) (lf 14832771277) (lf 8121032793) (lf 138552290541646))) (node (node (lf 43433863553039) (lf 97318524526737) (lf 122610379350227) (lf 3293509)) (node (lf 32437673615371) (lf 106115288719541) (lf 1089999767986790562) (lf 123154966773776)) (node (lf 53328528777241) (lf 1745097) (lf 16040943823) (lf 16107044899)) (node (lf 12416589993) (lf 8781587041621250719886) (lf 1139544861982818492) (lf 15369764960))) (node (node (lf 113810124955783) (lf 8855234388183685070992) (lf 51133398294557) (lf 3408225)) (node (lf 120409073868939) (lf 35738222026805) (lf 130857051930790) (lf 1875992)) (node (lf 123708011454621) (lf 14027399367) (lf 7852679267) (lf 133053121708086)) (node (lf 129205167055019) (lf 123709085556881) (lf 3244301) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1daa29bc4e50a6d 0x1b5a3b5c25304b6 0x1b4e3b586d304a2 0x1f8c3de83ed0799) (w 0x1b2430a476b8ffa 0x4ac404c64f100f 0x2036364864e9017 0x1c0a407c809067d)) (q (w 0x20463fe87e108a2 0x564409c0e30255 0x20563ed87430f2e 0xd0432cc5f90cb1) (w 0xd042fb8656902f 0x33c17b48198c3a 0x1ad635b86b49037 0x18c240ec4dd09ed))) (q (q (w 0x201c33e481f8d92 0x190a411c12f1043 0x76c16246438d92 0x203431848258592) (w 0x209e22886f88c63 0x143a414c2cb0589 0xb6c380482b83ba 0x20be2d687f6905b)) (q (w 0x1a9230fc5f90c3d 0x112c37e4831903e 0x20d612883409067 0x20de3ec847d0e45) (w 0x186a41cc2e90589 0x1ff241dc6350d52 0x16b43f1483d8b5a 0x210605b82c4907f)))) (q (q (q (w 0x130a421c5ad0f55 0x4b2422c3f702d2 0x21260ac884781c6 0x212e3b985ad0ed9) (w 0x21362d685b50f01 0x21343e785af0ef1 0x213e0f7822c8ef3 0xd0426185c50add)) (q (w 0x1716327867d0d4a 0x18ea428c1770285 0x67414186210d76 0x214e182833a8c77) (w 0x173242ac2b10b51 0x15aa183c599060e 0x4b2126c24d0a0a 0x87c2ec48579076))) (q (q (w 0x190c32748598436 0xc1419e82ed10b7 0x14ec2b9485d82b2 0x17d431a822e90bf) (w 0x13e2430c12f0c36 0x202409748638386 0x4ba433c33f10cb 0x19fa30ac5fb0c2a)) (q (w 0x42434c6c10d86 0x16b437c486b8eaa 0x1a1c342486d8e0a 0x19b2438c65710df) (w 0x9dc1a6466d8d52 0x19be343866e90e7 0x208426048758c6e 0x1b04361865090ef))))) (q (q (q (q (w 0x21ee364867490f3 0x17dc324487d8cfa 0x2206361864490ff 0x21fc33c48838c2e) (w 0x1d5e3ab801090ff 0x42442c87b0d7d 0x1d64008474f8e9e 0x1d363a680108eb3)) (q (w 0x189c1ad85f30cc1 0x127c24d8368910f 0x1774111834a893f 0x70c11e48898656) (w 0x2236438833e9117 0x40a31ac5f50c69 0x42081c1050016 0xa0417741058eb6))) (q (q (w 0x13b427785d68eb7 0x1f442d68804911f 0x1e742da87769123 0x1cb42da87349127) (w 0x1d263a480108e5b 0xd2a31cc5f90c71 0x225e195889584ba 0x178a44cc1c30591)) (q (w 0x12541b4489b8aca 0x1b0636186c0892b 0x188a2fbc5f70c39 0x18760ce86410d7a) (w 0x6c2320c83f0f85 0x1d540d8483f84ba 0x19741ad47558f8e 0x13b427785d8913b)))) (q (q (q (w 0x1fc43b481b0913f 0x1e242d687968ed3 0x1cd42d687429143 0x6742f986269147) (w 0x189e131883e8be7 0xc541a3821905e9 0x2296277858a907f 0x229e17b804905e9)) (q (w 0x22a60c981970591 0x1ea63d585ab0f51 0x1312455c26b068d 0x137429348ad90d2) (w 0x22c625785e2915f 0x3d606080f5027d 0x19a2459c1c30481 0x22d633e86698d92))) (q (q (w 0x1b0c33b48b787a2 0x22ee336861a9173 0x15142bb48bd87a2 0x2306138834a917f) (w 0x230e0c981970585 0xb0a45ec8bd025d 0x230c0e186270556 0x1fbc2d687c68c4f)) (q (w 0x70c2b284fc9187 0x231e0e18242918b 0x232618283030e51 0xb72465c819025d) (w 0x4216ec7ed0c3a 0x22a4008461d8e8e 0x1d463a880108e8f 0x22a627484ef0b11)))))) (q (q (q (q (q (w 0x2336189828505e9 0x1f4a467c5f50d4d 0x1f9638d87e50906 0x234610d82270a51) (w 0xf8a364c6c90d29 0x7bc17843e386e6 0xb8a46ac30911a7 0x1a52171c2e7034e)) (q (w 0x235e19e82e7901a 0x11b423983b90749 0x236e43c833c91b3 0x154246ec2af0665) (w 0xabc17b455189da 0x193c19e48df8552 0xcf442d82ee91c3 0x23960b586f891c7))) (q (q (w 0xc31086bb0bc9 0x18c419f48e7833a 0x179400148e9845a 0x1a5428a45e58bce) (w 0x86410445e78bf6 0x1a5636186328bf7 0xb6c37c48eb8c8a 0xb34167870491db)) (q (w 0x216e42d82f0859f 0x1dce3cb81ef0ee5 0x1afa2fcc5f90c95 0x1fc0a1464b8c86) (w 0x124025852a80ff 0x23c6296852691df 0x15d42bb83870815 0x114023852a91e7)))) (q (q (q (w 0x23de29d852691eb 0x17d635385f50ca9 0x502353c53b0bad 0x125247cc049008a) (w 0x1aa434c44958922 0x177415a85d68d33 0x86c110823e8d53 0x23f6024824291f7)) (q (w 0x1a5a47fc1ef0a2d 0xb841a349018d86 0x241629685dc9207 0x8b2483c50b0ae5) (w 0x1a5434b49099062 0x1a5e29685728d2b 0x1992485c4310bb9 0xfe426746658d76))) (q (q (w 0x24362bc87a687f3 0x9443b8824f0dc9 0x14bc2e847718452 0xb4616887aa921f) (w 0x1c4a488c52f0ad9 0x159c1f049138612 0x10b41b440838106 0x245e14082c8922b)) (q (w 0xda248cc1a505d1 0x1b0c335491b884e 0x80412146458c8a 0x1bbe37780108cd7) (w 0x24761a682af0695 0x247e2ea82b50b51 0xb920cfc19f0021 0xb961a5834903be))))) (q (q (q (q (w 0x502201c40306d1 0xa3c164492180d6 0x249614782fa9247 0x672493c31505f1) (w 0xe142684887910e 0x36c38b438589a6 0x5dc0a049298f82 0x223425f492b80d6)) (q (w 0x24b61fb84c2911b 0x1622355c6870d55 0x112425f492f8862 0x22be2ae88ae9263) (w 0x4ac499c821097d 0x24de05e812a926b 0x185a49cc28f0b21 0x220c096493b8d86))) (q (q (w 0x24f6182815505de 0x24fe1c3837f09f9 0x24dc441c88305e1 0x12c1d2494181aa) (w 0xcf21d2c46d08d6 0x16142d3446b8622 0x3ec17b446d855a 0x250e29785128b0b)) (q (w 0x204c33bc93b0ced 0x100a49dc0e308b6 0x35c22d43fd87fa 0x20842614403872a) (w 0xfbc4a3c12d128b 0x354095494980ba 0x1b2c0a486ea9297 0x24c00f8030929b)))) (q (q (q (w 0x10c1f0401f812e 0x21f425f404b8096 0x1aac34243e188b2 0x1aae147858a8d0b) (w 0xf324a7c0eb0281 0x4aa4a8c4c3116a 0x80c4924953928a 0x255628684f88407)) (q (w 0xfa42614957837a 0x256e13a834c92b3 0xd6a4aec32d0691 0x6fc4aa46618cc2) (w 0x17420dfc1b10aa6 0x2084095487990f2 0x1a2432c846a92ab 0xc24177495f897e))) (q (q (w 0x258e01482c692c3 0x19724b2c3ed0ad9 0x19761ad868b0d76 0xb0a4b3c5550bc5) (w 0x2a4162496985c2 0x25b62ae85e292d7 0xdd24b7c1bd09f1 0x106a4b8c3a3000a)) (q (w 0xdd24b9c58b015e 0x13dc4bac4f90056 0x25e61b984fe92ef 0x20ae27b882b09fd) (w 0xbca2afc55f0bc5 0x38c22d497b81c6 0xd6e32f835a92fb 0x16242c882ad0b51))))))) (q (q (q (q (q (q (w 0x22de45b84c28cbf 0x19d233cc6870cf1 0x12442eb4675901a 0x149402683a28923) (w 0x126c2eb480d8a4e 0x3a418b82f692ff 0x260e23a84bc9303 0x4b21fcc4af07f1)) (q (w 0x9c161498580ba 0x65c14b4987858a 0x7260c981c8852f 0x137a2d3c4ef0b4d) (w 0x65410244df8332 0x8260ca8208840b 0x1692103c195040d 0x65c14a45a589de))) (q (q (w 0x21562778854852b 0x82a2d4c4ef0b51 0x13b42a7420b832a 0x143e275850e8a9f) (w 0x152a2a9c4ed0aa5 0x13b42a6454b89da 0x20e25b80828a9b 0x11b22fdc1950bf5)) (q (w 0x10c448f446d89de 0xd3e1a7836c923f 0xe621b6c3510735 0x138c284435186a2) (w 0xe6e273859a8733 0x14e2141c18f0505 0xd4c209450989ca 0x6d60c581b486a7)))) (q (q (q (w 0x24aa0c8c19109b5 0x1e433544138962 0x14e60c7863a89b7 0xb722cdc3430c4d) (w 0x240df42dd8eca 0x17be2f78002837f 0xa2f8c5f10005 0x17ac00145e98bd2)) (q (w 0xe2f680028bd7 0x6722f6c6210339 0x18940ce46218c46 0x16de35985b6833b) (w 0x1822307c6c30c1d 0x1a1c30846098d6e 0x180e32d86028c23 0x184a305c65b0c15))) (q (q (w 0x1aec34546138cb6 0x189635d86288c47 0x17a2313c6bd0ccd 0x1af431045e98d7a) (w 0x17ae35885ea8c43 0x17ba001c6a30005 0x19ec1ad45ef8cf6 0x18a6326862e86b7)) (q (w 0x17c2317c64d0c7d 0x64c00845f18c9a 0x68e0d180108327 0x420ccc1990021) (w 0x65c0084195832a 0x6860d08010832f 0x4231dc72b0021 0x1d84008463f8ec6))))) (q (q (q (q (w 0x196e38680108c9b 0x42333c7670021 0x1b44008466b8eba 0x2600481b08023) (w 0x6c2006c00d0361 0xd540c8400f801e 0x13a426f419189c2 0xd56214846c8363)) (q (w 0x136a236c4ef123d 0x51c4a044db8ac2 0x19ee0ab894889bf 0x25820dfc4ed037d) (w 0x240cb468781b6 0x38c49b468b801a 0x1ac623a84d28d47 0x81a359c3030679))) (q (q (w 0x86c10346b78092 0x2b435dc2fb05ee 0x109c49746bd8016 0x162c21485908d87) (w 0x1b4645d812c8853 0x158c2f1470d87a6 0x1d762ab85e28e57 0x15cc2bc82230aa1)) (q (w 0x1d8e33b845c8ec3 0x25fc2ed82270a9d 0x247e07482f68ecf 0x36c2e8888508b5) (w 0x47a495c3090906 0x24be07381410076 0x250606180c10331 0x221a4a4c3290695)))) (q (q (q (w 0x100a4b0c5050a06 0x2a420d44038906 0x28415980b492ff 0x28609f811f0246) (w 0x12841ff817d09a5 0xace0228206823f 0x3400780090c39 0x2626207858c8943)) (q (w 0x1b441e7498b8502 0x1b424c6c05d0da3 0x24da4c7c05d07e2 0x304162499181ae) (w 0xa0441449938522 0x265618c85dc9053 0x11624cbc6590679 0x202419e49998cee))) (q (q (w 0x87c2a9499b8256 0x8c0c9499d8a56 0x21061408840933f 0x50a4d0c53b1019) (w 0x53c49b406d80da 0xd24110827e9347 0xc541a549a5869a 0x12bc2af49a784e2)) (q (w 0x35c24184588abf 0x26ae15a85dc9353 0x20344d6c3b90a49 0x12863b784a0935f) (w 0xda23b7c1651119 0x1774446c4a5094e 0x26ce0b5833c9363 0x13da2e5c52f0b95)))))) (q (q (q (q (q (w 0x9ec1a549b58a16 0xe0c1bf8572936f 0x15dc1c385749373 0x20762ae881c9377) (w 0x14924dec4dd0cbd 0x27062ae89bf89ba 0xb1a4e1c59f0b15 0x5ec1a549c5837a)) (q (w 0x14f41cf8524938f 0x217e2aa885e873f 0xeae1d883ab0a25 0x12fa349c5f30d25) (w 0x12fa4e4c5cf10d2 0x1a224e5c33d10e2 0x13e24cbc305132e 0xbda4e6c4ff0706))) (q (q (w 0xc0c3b749cf81e2 0x26fc1dc880c8edf 0x21dc09549d189ba 0x275605582c493a7) (w 0x217a35ec0af0d79 0xa3c16149d78a16 0x22ee45d83ce93b3 0x1aba4ccc9990255)) (q (w 0xb2c19e49db8be6 0x125c249836893bb 0x130443485d08927 0x72224bc48b0612) (w 0x277e27c84f70056 0x27862a188d10bb9 0xcfa4f1c3050679 0xc842ee49e5860a)))) (q (q (q (w 0xa1417b49e78a86 0xcc42ee49e98636 0x173a4f6c54313d7 0x7e417a48db91b6) (w 0xe2c40e49ef851e 0xa3c40d43818702 0x197632e81908717 0x1a5a40dc28f05ed)) (q (w 0x151c2ec469787ca 0x25ce4b9858893e3 0x13da4f9c315068d 0x87c10249f586fe) (w 0x27e6342856c93ef 0x17ca4fdc5950b9d 0x14e212ac25504b2 0x140427e42598536))) (q (q (w 0x276e4ed839a8537 0xbea40bc8170d11 0xa042c549fd8526 0x280622384c293ff) (w 0x13f24bcc1c712f1 0x812501c1c706e6 0x12cc3954a058742 0x28261b1854e940f)) (q (w 0x24b4505c6850add 0x30409f4a0d87ee 0x21fe43f82f0941f 0xb0a508c0bd025d) (w 0x167c2ed4a138502 0x285e337869a942b 0x24b250cc245068d 0x130a4fcc3f713f2))))) (q (q (q (q (w 0x36c22c4a0b9416 0x287626e882a9437 0x130a50fc1c50481 0x257a40bc2db102e) (w 0xb6c3c0495f8916 0x288e02481949443 0x272a512c4dd0a55 0x17c2513c45105b6)) (q (w 0x173a514c0dd01be 0xa96186833d054a 0xc3612382490bd9 0x28ae182885b13c9) (w 0x1dba1d7c3af0a11 0xb4c19e476f88fa 0x100445f4a2d85fe 0x91c124819c917f))) (q (q (w 0x3c0068748945f 0xb642f947498efa 0x28ce07882f89463 0x1d2251ac47d07c1) (w 0x10942c447498012 0x28de26e842d885a 0x90a51cc2ab0bb5 0x9022fdc2410bf6)) (q (w 0x6e427c4a3b84da 0x28fe23a84be947b 0x115a212c42512fd 0xe8a22bc4bf10fa) (w 0x21f629585270776 0x12fc45ac8b5079d 0x1d263be87489483 0xbda3bec26f1291)))) (q (q (q (w 0xc941a449498526 0x79c1c7801e9487 0x13744ce401f812e 0x5d41a6438f937e) (w 0x26fe0dc823c933b 0x291617c80ab05e9 0x8b2523c2210aed 0x36c46a4a4984a6)) (q (w 0x293606b812c9497 0xc2446a864b121d 0x293e0d9822e8c97 0x22b61fb88ad121d) (w 0x2422528c52d0ad9 0xcfa484c91103de 0x29c0cb485b90b6 0x90c02485fa94a7))) (q (q (w 0x295e0e182c694ab 0xbf418282f70f11 0x6540c9824294b3 0x13fc0ee81c894b7) (w 0x23ac17841c989ee 0xf8e2b183e289ef 0x23ae29589f70a49 0x50234ac6950a2d)) (q (w 0x1a1426240f981f2 0x18c411544c59222 0x17ac2ff804e8c63 0x27de18487228d0b) (w 0x2976011802509fd 0x297e06180c110d5 0x284a530c02909fd 0x8ac1768a638366)))))))) (q (q (q (q (q (q (q (w 0x294a532c6390bf2 0x299e16382c30186 0x14aa2a4c5490bb9 0x1b3a1ddc5270776) (w 0x1b62534c05f00ce 0x29ae534873300b6 0x130a536c3f10add 0x1c6a45ac3ed116a)) (q (w 0x35438a4a6f8622 0x1c8a538c7870e66 0x29ce3ca873f01aa 0x149a53ac48b097d) (w 0x1cc229fc5550a7e 0x18fa53bc79b00ce 0x18fe3f5800d0012 0x29e6131825d0011))) (q (q (w 0x29ee11e821b0411 0x1e4400680090e99 0x29f607d82fa8e9b 0x8f253fc565047d) (w 0x3400481950326 0x8f4021899e9503 0x3c3a6499f847e 0x1fe25b807e8e9b)) (q (w 0x2a02522ca45133d 0x291417c4a81801e 0x24006863a948b 0x2a0e39d800f0e76) (w 0x2a162ec84310b4d 0x24006800f0e9d 0x10a442a47a38f46 0x156c11e4a878b16)))) (q (q (q (w 0x15e41e085509513 0x1f40d143c18aea 0x1f40ca455180f2 0x2a242ad824103e6) (w 0x3dc3a74a8b84c2 0x86c17b4a8d81e6 0x27341ba4a8f85f6 0x2a4e26e84fe9523)) (q (w 0x8f254ac2af05e9 0x279a54bc1df03b6 0x279e1908543150a 0x169a542c4270835) (w 0x2ac164490b9216 0x7d42a185269533 0xaa454a4a9b8ac2 0x169648585a4952b))) (q (q (w 0x1eee1f783f70f75 0x1ca623d847d0e51 0xf3a1fec3fd0af1 0x14ec2ba490b8cd2) (w 0x17cc3478190953b 0xf361ca83cc953f 0x1ca438c848b0fb9 0x1fd62ca87f48fbb)) (q (w 0x3dc0a0804505f1 0x2a8e18983489543 0x26221e2c3c50a9d 0x13ac4bb49898b26) (w 0x1f743f24aa586c2 0x2524056858c8fbb 0x17641e285da8fcb 0x25262338a84878b))))) (q (q (q (q (w 0x27e2553c4ad0835 0x287a554c45102d2 0x10141b44aab94ba 0x9c12043ff87fe) (w 0x2abe2f08aad8042 0x2ac616382c314a6 0xefc24f84950951 0x2164218c431111a)) (q (w 0x216610d821f0bba 0x2a22559c1f50a7d 0x88c11e485990b2 0x130255ac5e1043e) (w 0x1141044ab787da 0x69454b8ab98482 0x28ca55dc1df03b6 0x16b439a4a338646))) (q (q (w 0x2afe2d88740957b 0x1a9e29d89ab0d4d 0x12a2483c557120d 0x10c42ee49ab877e) (w 0x155c2bb44318bb2 0x2b0e2ab85789583 0x116a562c3950e6d 0x101c1b44ac7872a)) (q (w 0x2b2e19785da9593 0x18f40da819b0505 0x6404e85ef0c5a 0x8ac11682ed05e2) (w 0xcec327881f0c86 0xd4178419b83de 0xd640f8643045a 0x7bc19d819b0c9e)))) (q (q (q (w 0xd60f780348337 0x1bb219dc1ef0a29 0x277a31ec70902be 0x7841204acd8a1e) (w 0x7941634acf89f2 0xdd4003841a95a3 0x2b5654382c495a7 0xda2568cad109f1)) (q (w 0x16a256bc53d0a16 0x177256cc58b0852 0x17841ef4adb88ea 0x15642bc43dd87ba) (w 0x1e5c22586f287bf 0x2b761c3850e8ab3 0x1fba56fc19314cd 0x20ca570c7df088e))) (q (q (w 0x11243f14833888e 0x1f0a571c8330e0a 0xb841a64827904e 0x283a573c26315cb) (w 0x1f3a54cc0c11532 0x1eca574cae3104e 0x231a575c6f70892 0xcac1a348c78aca)) (q (w 0x11411e4aed84ba 0xb0c053829695df 0x153c2ef4297858e 0x178a2a7c3630936) (w 0xc9454145df8ac2 0x2bbc1204af18652 0xf41e3805495df 0x2bce09081270bba)))))) (q (q (q (q (q (w 0x2bd613b82711505 0x2bde0f081dd0481 0x2c414085930571 0x1b0408882ef0b9e) (w 0x183e184860f1102 0x2be603383ed128d 0xda257dc3ed0985 0x15541cf45a38b46)) (q (w 0x209e4198826873f 0x253a248c59d0921 0x3c3454833896a 0x253e2b289be8d17) (w 0x26424dfc5551539 0x6ac4f34991828e 0x2a762768ad693cf 0x287a32fc8a90cbd))) (q (q (w 0xa4c3f248a98aca 0xe3e2ae838e8527 0x289a3f2c55d13a1 0x157450e49d182d6) (w 0x1d363c8874c943b 0x179418782d70bd9 0x207426e8974861f 0x25d643784be8f23)) (q (w 0x287e16f8327068d 0x289e3df83ef0dd1 0x2b5e36683ef0e29 0x8f4577821f0411) (w 0x2bfe16f834695fb 0x13b44064b019502 0x2c162748b0386ca 0x1c5c3e184970fa1)))) (q (q (q (w 0xb8416f84a0892f 0x13ac27685748943 0x222e10d888a960f 0x841634b098ab6) (w 0x2c360728a0e9617 0x2c3e06082910591 0x1c4a588c52f0a29 0x1244cf4b1382be)) (q (w 0x13e44e6850e933f 0x3044ea8a0e962b 0x2c5e23e86dc93ab 0x25ca58cc4b50bc5) (w 0x1341024b1b8d86 0x81258ec5270a4a 0x22bc4e0804d0432 0x25760b8895c963f))) (q (q (w 0x2d2349c6930731 0x13d42c54b21886a 0x104c01e808e9647 0x5c4521408f80d6) (w 0x2b7e0618ade964b 0x2c9e06080c314b5 0x176a428c07310a1 0x5a43764b298946)) (q (w 0x2cb60e182c29657 0xeec2a94b2f850e 0x3c52d4b318a4e 0x98c53c800d14b7) (w 0x3c3334a7984ba 0x2cce3f78009001a 0x1462548ca9109fd 0x16842c74b35872a))))) (q (q (q (q (w 0x2cde05281008b1f 0x11ba45dc3951175 0xf1c02b4b39895a 0xc541898a8080af) (w 0x2cf605282f69677 0x233459fc6b705ed 0x240a466c3130356 0x16744d5490384ee)) (q (w 0x7dc08049ab8aee 0x2d0617b82f50d7a 0x16325a1c28f150d 0x27625a0c28f1682) (w 0x112c3764b45837a 0x151c2d289f0968f 0x2d2e10f82f49693 0x24006800f0331))) (q (q (w 0xa143454b4d89d2 0x2d460078192969f 0x1f6a5a9c25d13e5 0xd1a5aac7270906) (w 0x159c4584b5784c6 0x7fc2b08a4496b3 0x2d6e0378242948b 0x2d761378275169d)) (q (w 0xb125afc28f05e9 0x9e14789d9004e 0x279a5b0c5a50bb1 0x279e18a81f916be) (w 0x169a5b1c3f11221 0x28261e28b611412 0xf72585c0231615 0x294162437186e2)))) (q (q (q (w 0x28241118b6096cb 0x2cc411185269413 0x2da60f08b1496cf 0x173a5b5c1bd1521) (w 0x27ea22cc4591312 0x22c2434c4bf10d2 0x2a5c5a649898ac6 0x146c10349fb952a)) (q (w 0xbda28dc21f0aca 0x3c3774a97863a 0x1bfc00486ff001a 0x2dbe220812e96db) (w 0x19aa555c5e11555 0x1f9c007800d0012 0x3c00481948cd7 0x2dc65a68ad88fcf))) (q (q (w 0x243a84b7385c2 0x2dd63db800f001a 0x290602f83951481 0x211c5bbc0d50e31) (w 0x1a544274b79825a 0x11f4520469583de 0x1e343c586d50f0e 0x2dda520c7930e22)) (q (w 0xe5449d4b7781c6 0x2dee18c82f49277 0x2a025bec55511ed 0x243ac4b7f960e) (w 0x1b2a5c0c00d001e 0x1525c1c16302be 0x1560938121007a 0x1e025c2c1db09f1))))))) (q (q (q (q (q (q (w 0x1dfa2d9c8010b66 0x16ce2d985ab0b5e 0x1dfe06d80e30e11 0x1e225c3c0d70e21) (w 0x2e26379872f017a 0x2e2e0a781530dbd 0x2e36116883b108d 0x2e02008c00d0021)) (q (w 0xc9c1a447df8fbe 0x2e3e007863e9703 0x21d61168875079d 0x29025c6c05b1719) (w 0x58c25d878707de 0xf7a0b1c7110daa 0x19c1e943df87f6 0x2e460ba834a9483))) (q (q (w 0x4fa5c9c1eb0455 0x94419f4b958042 0x2e660338860972f 0x2e6e127805b1195) (w 0xa0c1cd862f0d5d 0x1b4c3d34283853e 0x21e4429439b8ee2 0x1abe297833a8c5f)) (q (w 0xd2a369c00b0529 0xaf411e477184d2 0x7dc5af487985ea 0xa3c2c64b9d862a) (w 0x15942918206973f 0x2e86137834a8a47 0x116a48cc1ab1231 0x16b43e0487f90fe)))) (q (q (q (w 0x1d6c1644ba381c6 0x201c321812b016e 0x28b4174864f03b6 0xb8c0a8829905fe) (w 0x2cc06642e3866e 0x1794330860506f6 0xbc426180370be2 0x190c304886f025a)) (q (w 0x11f423c8477100e 0x274432786530cae 0x2ec05c8151067a 0xde40e58886806f) (w 0x164c15885c705d2 0x11d423c84770bb6 0x1ad443784bf0986 0xcdc16586530cae))) (q (q (w 0x15e428187ca8167 0x13f40ce83d706b6 0xba428081d503b6 0x176c2c982b10b8e) (w 0x178423a847908ee 0x1f143d783370596 0x1a20eac2450ea6 0x17b4186860104ae)) (q (w 0x2ec01c85e50bd2 0x4ac096897d0172 0x1a2433e861f10f6 0x1db201cc151097e) (w 0x17b412085e500c2 0x76c05c80bb00b2 0xba4095812d0396 0x176c35c82b10c3e))))) (q (q (q (q (w 0x91401c847503aa 0xc043e880b30682 0xb2c2f082fd060a 0x1ebc1e48151066e) (w 0x202a01cc7530f8a 0x1f0401c833d006e 0x1ebc3e287530f86 0x4a425c882702a2)) (q (w 0x16b41658ba305c6 0x1f445948716806f 0x2ad201cc3050606 0xb540cd40698386) (w 0x2ce2d585af05fe 0x188c35281910bcd 0xb642e085ed0ad6 0x6cc58a41d58b56))) (q (q (w 0x7ac102822b034a 0x15744e088af009a 0x205a12bc22909ba 0x1be43e187cf15d2) (w 0xb8e02d812c85ab 0x7bc5c6430d81c6 0xf5e242835a86f3 0x1d522d7c2db1365)) (q (w 0x19822f3c25f04ca 0x27fa2f4c489090a 0x113c4ac46018b26 0xf5e24483d6889f) (w 0x17342ca8599153d 0x218c0e18b688b2b 0x181647683408b33 0x8ac11680190369)))) (q (q (q (w 0x15fc1fa865c8033 0x17344888489090a 0x195436088cf121e 0x15fe297833f0ca2) (w 0x28c229bc2110a6d 0xcfc41a830105fe 0x2bdc58a462384a2 0x19c39a465389f2)) (q (w 0x1ae632c86048cbb 0x15ac0f6859712c1 0x14541d585cd060e 0x195436486c1119e) (w 0x214c317864f0ca2 0x1be20f6c52f060a 0x27341b4430782a2 0x17b431280188757))) (q (q (w 0x1a7c29b80188a2b 0xec4330835b0c52 0x13042828503089a 0x21bc2b7856d0986) (w 0xec632a8657119e 0x1f3c2d584dd0f99 0x15bc2df84c28a07 0x195432b88cf10de)) (q (w 0x14de47287c28a0b 0x8222cbc0730281 0x297454846259232 0x18be24587168c53) (w 0x1cd23adc9d10df1 0x4b240bc7c101c6 0x39c490482780ce 0x1b142e1897490a7)))))) (q (q (q (q (q (w 0x272a362c5cf11b6 0x16ee36285bd0b76 0x1b1611e8aef0c49 0x15da443c0df0bc9) (w 0x35438b48db953a 0x1b6c20485769243 0x99c130875492b3 0x272e0ae86f892c3)) (q (w 0x10a420d49ff8e2e 0x22e422c4a318b22 0xca43aa44598d82 0x2a7e02c8240953b) (w 0x2a7255ac8fb11b9 0x51c37c4a9d864a 0x5a437c4af78e2e 0xcc43aa4b298db6))) (q (q (w 0x14344df4b69865e 0x13042968ada9747 0x195c467886f0ada 0x11343304adb8caa) (w 0x147428987c8889b 0x147629684d90722 0x28565b48a150ea9 0x14762c5851d0bad)) (q (w 0x1d525d2c47d1435 0x11c4354ba78a8e 0x2eae21781269753 0x7942ad89bf1575) (w 0x2ebe4c786da975b 0x1eca5d3cbad174d 0xcac3aa4bb1896e 0xc142bf86ae9767)))) (q (q (q (w 0x19c3d9457f84a2 0x7e00f857a8d5f 0x1b6a2bdc27b07bd 0x5ec36d49c7938e) (w 0x221e06e8886976b 0x2eca5dbc2531221 0x16742ed4bb3864e 0x14ec2aa85769773)) (q (w 0x1f2c36d84091777 0x2ef61228251049e 0x157426e859d0755 0x2efe24f84d08757) (w 0x28aa5e0c83b0459 0x231c443824503d6 0x2a4452e80131556 0x70c3c487530f5e))) (q (q (w 0x28a2555c5650ef2 0x2f0e095812f00ca 0x4c23a8ba908e1 0x7ac0678a29118e) (w 0xa442c3885d05de 0x2f0c05b82c90502 0x113c2f4889d1556 0x1f0444d84b30f66)) (q (w 0x70c23d8489090a 0x201c321886f0b76 0x56419e864f0cae 0x1f0c3a987c50f5e) (w 0x1de43e78789060a 0x1f0423d875a90bb 0x1f0c2b28b190eb7 0x1cd43e78789060a))))) (q (q (q (q (w 0x12d43ad485d90ba 0x1f242bf87ca8eb7 0x1f143d7896d0eba 0x1b2442e876d0f12) (w 0xc140ac833d0c9e 0x15fe3e187890fa2 0x8c41e981ef06d9 0x28a4332801b003a)) (q (w 0x4bc2f4889d01be 0x1ecc033844f025a 0x122424287c10966 0x21bc2bf85bb08f6) (w 0x195c403881f0cd2 0x1ebc0ac833d0c9e 0xc143e187530f8a 0x21743b687cf0f12))) (q (q (w 0xe5443f401b8fa2 0x9443ae87ca803b 0x1ebc4b687c90336 0x1e2418282bb0ea6) (w 0x21743b687790afa 0x1f0c00d87350eb6 0x1f3c3c487d1060a 0x1f342d587ce8037)) (q (w 0x2a4200dc01b06db 0x23b400d444f89ba 0x88c294401b8f9e 0x1004564457f8432) (w 0x199652782c68b77 0x9623adc1ef05d9 0x96617882ed013a 0x231a42ec0b71025)))) (q (q (q (w 0x294a476c05903d6 0x295c1618aef155a 0x23c42e64a538386 0x6e00d879c91e3) (w 0xbc2555c5570f95 0x23b6071884711da 0x204c420c84105dd 0xcfc32788070c86)) (q (w 0xabc2ec4ac981c6 0x2eb25e1c59f1753 0x70c5444bad84ce 0x2ea25e2c26103ea) (w 0x2f143aa8ba98562 0x117c01b4bc78a76 0xabc2c685db0df2 0xde3c482b10552))) (q (q (w 0x15dc4dd81c310b1 0x1d542a3826110b3 0x1f3c3e385e3006e 0x1f325e4c779175a) (w 0x1f3c5e48bcb8b56 0x109c4bf4bc98e6a 0x167c2c682c508be 0x2bbc558445f850e)) (q (w 0x2cbc4b08a5292ff 0x2f245e6cbcb1563 0x2f263e587cf0ef2 0x1ecc3e6851d0105) (w 0xf941f785ab08ea 0xb54364886f097e 0xaa4327865715d2 0x25841a086db0562))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c3e1824504da 0x70c57e40838596 0x2e9c42c451d9786 0x2f1c3e3851d0eaa) (w 0x20c5e58779175a 0x2f343bc40838f9e 0x1e745e480830f9e 0x2b6a041c7cb0036)) (q (w 0x97c11086db07ee 0xd040ef80370eaa 0x178c3e182cb048a 0xfb4282451d9796) (w 0x147439a84b70f66 0xb2c12283410bc6 0xdc5e5451d8f86 0x140c43140378f9e))) (q (q (w 0x7d401b875503ca 0x1f3c28e81c3047a 0x2a4242cc7790bc6 0x70c120807d0a06) (w 0x178c42c8735096e 0x14763e7851d0ef2 0x97c39a80370ea9 0x226c3d986db096e)) (q (w 0xd0428283ed07ee 0xb2c3e787c3048a 0x1de40e186c4806f 0x1e7428e8abb006e) (w 0xde3b680830036 0x1db452985030b31 0x283228ec5690ef2 0x14141a085c10b86)))) (q (q (q (w 0x2cbc2f386db07ee 0x294c12285990362 0x14743bc87cf0ad2 0x20c3e1879d006e) (w 0x8845a440378eda 0x77c58f80838eaa 0x23da282c53b1752 0x10c43aa821b0a06)) (q (w 0x14145dd89bb1746 0x8a43e3853b1752 0x176c5748a3e8a0b 0x25ba28ec2b1055e) (w 0x2e4c457459983ca 0x1d5458a85430366 0x2f2c3bc84dd0b32 0x195c40f886f0a3a))) (q (q (w 0x1f2c12888350c9e 0x1f3c3e182cb0a0a 0x147614389c28a0b 0x101c48346c589ba) (w 0x1de43628bca90b3 0x86c21848638036 0x2eec5d189bb0eaa 0x14ec3e38b1f115e)) (q (w 0xb561f282d492c3 0x20c122850d10be 0xa5a041c22912c2 0x10c410d88f709e2) (w 0x26fc5d189bb0eaa 0x218c4b080831776 0x8a43bc87c70a76 0x6c01b85050f9e))))) (q (q (q (q (w 0x28144e040838f3a 0xfb429687b3115e 0x207c46783b10ad6 0x1f143d7864f0caa) (w 0x144411487790576 0xeae2a083aa8763 0x1c5c44685dd0bb6 0xec419f82fd0606)) (q (w 0x6f427c89cd0a02 0x17243c487c70eaa 0x1de436284dd04a2 0xfcc1fa844c8763) (w 0x193c2e284bf0c46 0x18dc40f847510de 0x7ac10d822b0bba 0x150c58a88af0366))) (q (q (w 0x1ebc26e83b1034a 0x1f3c3c487530f8a 0x20c5e587cb04a2 0xdc00d879d0f86) (w 0x189c1a840838f9e 0x146431583a90796 0x21bc00c84c30ede 0x170c40f86c9006a)) (q (w 0x1c5c327865705b2 0x2da419f88e90336 0xaec3a987af05fa 0xd63c481ef0ef2) (w 0x21bc1a085c3097d 0xcec34e869b0cb2 0x17642ed852d08ea 0x167c28e84d9006a)))) (q (q (q (w 0x15f43bc8789034e 0x130c34b833a806b 0x195c2e186c910de 0xd4619f819b0c9e) (w 0xcec28c83ad0a11 0x6431989010753 0x17cc31086a10c56 0x13e426c83510602)) (q (w 0x1d540e5850d037a 0x1f143d780b3006a 0x17243e182bb0ea6 0x1de43c481ef0f9e) (w 0x96201ac57d0ad2 0x66c32782d90c86 0x241a059c1ef067e 0x177438b888d05aa))) (q (q (w 0x151c05982fd0606 0x1ebc2be8035041a 0xaec3a987c70f8a 0x2f2c3c487cf0ef2) (w 0x36429c40358f9e 0xea206cc2ed05e2 0x1a8406c86470d32 0xcbc2f984d90e2e)) (q (w 0x1d4c3e282990a3a 0x7bc2e487790576 0x277206cc57d0f12 0xbc34e81e90cb2) (w 0x24fc1ba84d90676 0xf7c27c84fd0a5a 0x14340de85750af2 0x142c2038578805f)))))) (q (q (q (q (q (w 0x176c2a2891a83d3 0x167c06c858d0bb2 0x1f1c0178755050e 0x7a42b487790f12) (w 0x15142ce8368805f 0x1c5c44685dd0bb6 0x3663e382fd0606 0x1f0449484750039)) (q (w 0xda42ce84910bae 0xfec20083310f66 0xbc2a385770862 0x1e240f787c701b2) (w 0x10d42d3402f83d2 0x1b6c0178bca81b3 0x9141278249048e 0xd63e487cf006a))) (q (q (w 0x66c29985c10ad5 0x19542d588cf0166 0x177214cc251067e 0xd0429685c3147e) (w 0x2404437864f0676 0x643198637103e 0x1884347862b0322 0x662be81ef0be6)) (q (w 0x14641b7839107b9 0x2c542ee84d9111a 0x1ecc02c81b30a5a 0xfb4427822b049a) (w 0x207c36488cf07ca 0xd04327865515b6 0x1f1c00c81cb05b2 0xc0417e825103de)))) (q (q (q (w 0xa64181871705fe 0x1de415d87cf0f96 0x1ebc3e287530f12 0x20c3e480351796) (w 0x6c3e1879d0f9e 0x245c1794019806e 0x1640d9813d019e 0xd60f7884f0456)) (q (w 0xd201bc8591361 0x6201ac6390bf2 0x663ce87c311ca 0x1f2a041c5650ed9) (w 0x1ebc04185570532 0xaec3c487530f8a 0x18120e5c7cf0ef2 0x1ecc12883ed15b6))) (q (q (w 0x20c2ab85630f96 0x1f243e781cb05fa 0x6c3ce87c30aba 0x1e743e188e50032) (w 0xaac15782c28033 0x20e25689668037 0xcf412282cb14a5 0x1f020e5c30513ca)) (q (w 0x12c4256873511da 0x190c2f187790f12 0x640e5864f100e 0x1e743c487d1060a) (w 0x23c20e5c76d0ef2 0xbc419e81eb0b7a 0x201c44086c10c9e 0x38c033812d0c2e))))) (q (q (q (q (w 0x12c43d987c10e6a 0x643ae855f0106 0x13743ce8789060a 0x17342dc856a8107) (w 0x1b0446782570a5a 0x193c3288655103e 0x20c3e5825113ca 0x1f3c3ce8789060a)) (q (w 0x12c425688168107 0x9141278958849b 0x1ebc29685350166 0x1de415d87530f8a) (w 0x1e743c483050032 0x1e2412685e28167 0x165419d42d58032 0x92412386990d7e))) (q (q (w 0xbc451586470c86 0x2cc16a81ef060a 0x20c3e482990f96 0x1d4c3e287af0afa) (w 0x1e2418287790576 0x1f440e587cf0f3a 0x211a041c7cf1796 0x120c22c40b380ce)) (q (w 0xb2415485e68397 0x1db40e18a570482 0x16403380b70db6 0x201c4238813130a) (w 0x1e243e087b30ef2 0xd46529877885ab 0x1f2c36d802f0f99 0x93c12385ab0f92)))) (q (q (q (w 0xd443b68bbd04a2 0xcf412282cb05b2 0xb543278083067e 0x12c439a879d0f9e) (w 0x12b42578789049a 0x2852017c5e30032 0x2f2c3bc8ab11576 0xb563e7853b0a8e)) (q (w 0x2bf41ca8265175d 0x1f1c50a83ab0f92 0x1a45e587790386 0x1ecc3bc82d50f96) (w 0x12c439a87cf0f82 0xe425684af049a 0xc0c38b84a30bba 0x20c00c879d0f12))) (q (q (w 0xb562f1802f05fa 0xeaa16cc39511fd 0xb643e48bbd149e 0x185c30d89010c6a) (w 0x19c2d5812d0f9a 0x177429682d50eda 0xc0c01c87170946 0x1f1c3e7802f05fa)) (q (w 0x1cd412680830f3a 0x1f0425787b30962 0x1e2400c85e3095a 0x1db414c87c8805f) (w 0x1f143d785650aba 0xc143bc82bb0ea6 0xbc2ab87cb0f12 0xe63e887cf0f3a))))))) (q (q (q (q (q (q (w 0x4bc0d980b7058d 0xb6435c869c8107 0x1c5c25185dd0a5a 0x1ecc14c82fd0606) (w 0x1db42ae87c90ac6 0x1f3c2ab87cb0aca 0xaec3a987c50f5e 0xbc00c879d0ef2)) (q (w 0x9363c487c10072 0x2aaa16ac565005d 0xb541a8c76d04a2 0x936126802f0f3a) (w 0x15b216ac56506a1 0x233c42785170796 0x193c32a881f0d92 0x177429681d50682))) (q (q (w 0xa6417e830105fe 0x1f240f785630f66 0x1db42ab87cb0aba 0x1d4c3e287af0aca) (w 0xbc3bc82bb0f12 0xe400c824d091a 0x1e7416a879d0f9e 0x13dc427402f805e)) (q (w 0xc1c39a403983de 0x642f184b103ab 0x27fa126c79d005e 0x1b44354299891e) (w 0x1c5c4978b0d14be 0x59c0ae842f0db6 0xe1426886f908a6 0x1cd40a280190ef2)))) (q (q (q (w 0x1e7412685e1060e 0x140c3e442d5805e 0x1db43e5825103da 0x197c26c85650aae) (w 0x1f3c16d85ab0f9a 0x2c3424e87d10836 0x1be40ae87170946 0x1f143d782d50532)) (q (w 0x643bc87890ea6 0x17841838735028a 0x66017879d049a 0xed401982170d09) (w 0xbc42e880b90176 0x17e4360894b0226 0x1a2433f861f0c26 0x1d52017c0d50612))) (q (q (w 0xb7c1708a9d1742 0x2a72019c7790032 0xcc1a4834d04ea 0x2ecc5d040338032) (w 0x6416f82e10eaa 0x9d45d941138ef2 0x640898349069a 0x7b602f822c8227)) (q (w 0x85e2d685b11001 0x936402847b0fb5 0x2cca14cc8230985 0xfbc3de42d58b5a) (w 0xc1e25f84c1088e 0xbdc17d821b0669 0x4bc41d823086a3 0xeb610f82f88753))))) (q (q (q (q (w 0x12cc36e43b1844e 0x25521dac05b14d6 0xf2e1f084bf087e 0xf2c21b843b1331) (w 0x19a45b783d08797 0xf76344867d0c3e 0x130c21d84391179 0x16c43343dd87ba)) (q (w 0xfce0ff8b5a87bf 0x100638484b50e31 0x90a203c7290916 0x93c1ef442f8102) (w 0x12fc22386e687bf 0x2b5c5004307860e 0x289c50044318e4e 0xc1c218848b100a))) (q (q (w 0x1b641f686e4860f 0x86449344318f76 0x2d145a6443593e6 0x35c49a44399462) (w 0x11361478abe888f 0x13de1678a210de1 0xb3e16782d10de9 0x672168c2d3145d)) (q (w 0x19c097419d85ae 0x902282c0bd0a07 0x18fa284c265036e 0x343f3451d8b62) (w 0x3c00681008a67 0x15ae2a385768a83 0x16563fe853b0fed 0x111a2d3c3211695)))) (q (q (q (w 0x2cfc17a444788fa 0x177423182f68b7b 0x17163f58b8e88c7 0x17845a685330a4d) (w 0xeb619083ac8baf 0x179e127805f11d1 0x11c40268521040d 0xbdc2ee8355075a)) (q (w 0x126419180f10bb6 0x9444b243559466 0x188e0c982c28c0b 0x2d82313c009001a) (w 0xbdc345828f075a 0x12a444743ad913e 0xeb2254c36506ce 0x1f6231fc1a50642))) (q (q (w 0x1b7232ac7ff08f6 0x1ffa32fc6e908f6 0xbea342c7230622 0x13022a0c5330a82) (w 0x38c1e5468f88ea 0x1a860de82968d2f 0x2e9235cc1d90ae9 0x229c0cc46f1887a)) (q (w 0x1db614780271462 0x1dbe17a85a70a65 0xa3c01381991461 0x1f9e02981228f77) (w 0x200600280070201 0x1a1619e88350d09 0x205e0068b4f152d 0x1d422a0c68b0a81)))))) (q (q (q (q (q (w 0x4207fc0ff01fa 0x1c92008c009001e 0xab434547258916 0x1f9e19887e68ea3) (w 0x129e19884a70a91 0x189a2a4c24f06f1 0x65c31146278d16 0x208e23d86968c47)) (q (w 0x1fda41dc7db100a 0xec45a748598ee6 0x178445f43b18aee 0x229c4c3819490c7) (w 0x298c118486b85ea 0x13745b548bd85da 0x7945c248bf8bc2 0x12dc39b48e58bc2))) (q (q (w 0x12d43da48e98966 0x18a2476c8e90e66 0x178443e46298bc2 0x176c28f8b1a90fb) (w 0x71c0d048f18bb2 0xbdc45385bd01e6 0xdb247bc28f1246 0x71c0cc4217842e)) (q (w 0x229c0798a3111ff 0x12d4147892305ee 0x245e5a6887c920f 0x245a48dc31b0ea9) (w 0x12d425b8533001a 0x24007865a922f 0xec02b4927801a 0x15e2bb8097012a)))) (q (q (q (w 0x256198832f0e99 0x34004800f0c99 0x1fe423d87d6812f 0x149c10d8b1c8c9b) (w 0x36c39347d78bc2 0xbd42c185d8925f 0x146428981eb0a5a 0x1b5a49ac4d90362)) (q (w 0xf941f7857704e6 0xd7450e493f8bc2 0x1f5c23085dc92ab 0x25ea230c5e10a4a) (w 0x151c49f495983de 0x14ca49fc3ed0f4e 0x25960f089618432 0xbdc17d83150a65))) (q (q (w 0x25ee06a812c92df 0x35c4c74999829a 0x3c51849b1872a 0xc3436c49bf8d16) (w 0x19c4cc49c38e66 0x1e4c3dc873d0e42 0x19c0a68b789333 0x1e2c3da87370e32)) (q (w 0xcac1938b4c93e7 0xcac1938b3293ff 0x227c3b784629403 0x1dbe3458a3088c7) (w 0x162a4dfc4b5137d 0x1f6a502c2ab056a 0x1fdc40287271496 0x29344f94a158f2e))))) (q (q (q (q (w 0x1e540f787f293e7 0x1ba448486e49443 0x1d82513c6d50dc6 0xd94275840b8816) (w 0x2d344df436186c2 0x1d863458b7086cb 0x176a313c00f0c4d 0x117e10b859f08be)) (q (w 0x117c4dfc8c30c4d 0x69c0d5827e9457 0x1a3e34785dc9467 0x189c00d84f11409) (w 0x28fe2f08b070782 0x298e16184f115b1 0x1cba1b0c5e106c1 0xb1a54bc78700ce))) (q (q (w 0x7bc45e4aab83b2 0x186c31a86171102 0xbf450c884e917b 0x22f630d88bd0c6a) (w 0x245c5a684ed0fad 0x2cc427685329433 0x2ac62f08b4d0fae 0x1c4255fc14d1295)) (q (w 0x13b458e49f393e6 0x245e2f08b4d122e 0x178443e8b030a65 0x13b43134adb969a) (w 0x118619389ff08c2 0x11824ffc5ad0f79 0x24843c444618656 0x18745cc863a9243)))) (q (q (q (w 0x229c05b81b301fe 0xb14161898705ee 0x2ac61948ab081ff 0x2bf60d5859f0789) (w 0x189a581c3151741 0x40258dc32b064e 0xf2a58fc2f7114e 0x228a597c697170e)) (q (w 0x54c37a4b3f896e 0x2cc3764b4b82b2 0x2d6e37b86fb0de6 0x2cca5b0c8430f39) (w 0xd24137827505be 0x2cca5b4c17b0696 0x176c2a3859f1206 0x211423a87fd0bba))) (q (q (w 0x4bc30f8689097e 0x16b45b486e700b6 0x14ca5b7c32d017a 0x2d7c137827505be) (w 0x5ec089834b0692 0x240c3aa4113865a 0x17742ed85470b3e 0x12fc42284750f96)) (q (w 0x4b41c58788908b 0x2114344861f108e 0x1f0408986db00b6 0xcb410b88c316de) (w 0x1dba089c4bb15d2 0x1d5a1c5c00f169a 0x1d5e007800d0012 0x21b23b7c5ad0e09)))))))) (q (q (q (q (q (q (q (w 0x44e45184b30226 0x54c365826f16d9 0xb7c451884582ae 0x5141a5834903be) (w 0x44e19681131207 0x2dbe3ed84470e4d 0x16b438b84470f81 0x271458d4b6f96de)) (q (w 0x28042d68bb296e3 0x2dc65b882e1170b 0x6f40c1826f1455 0x2e1e16383470692) (w 0x16b45c9c0bd0e09 0x107c027810e9733 0x17fc339835306b2 0x16c03085eb0006))) (q (q (w 0x1a2430f8613149a 0x11f410684bf07c2 0x1d5405c80bb01ae 0x1c5c3e087530f5e) (w 0xb7c1708b990df2 0x2dbc05b8b71170e 0x12a457482170afa 0x2cdc16240038976)) (q (w 0x60c5ae82f7114e 0xa087c3470692 0xe45184b30226 0x18f40a9814d0dd5) (w 0xe089800306a7 0xd241a3827b0305 0xd6644f86268227 0x2d8204bc7e9012d)))) (q (q (q (w 0x1dcc26f40038006 0x25121f0c5ad1142 0x1c5220fc50507da 0x107c4ff45eb87c2) (w 0x3544a345ff907a 0x1bdc379806707da 0x17fc309c6eb0e06 0x18f625d8ae90bff)) (q (w 0x1ecc3e5892115f1 0x18f625d8ae90c7a 0x19c28288bd1141 0x17ae114876f0bd6) (w 0x9dc2f0850d0af1 0x209e49088268ce7 0x26642f589478f66 0x130c344861f1746))) (q (q (w 0x18f413b867307ca 0xc6417e84bb15d2 0x19ac45e85048bd7 0x11843a68b6d00ce) (w 0xc9c2f58b751766 0x12e411483190656 0x2cf407f44618976 0xd1c1228b5d058a)) (q (w 0x9bc13a8a2a81ff 0x11841a483470306 0x9c42b544618976 0x16b41ee8b3307ca) (w 0x17842ff89ff00ce 0x15ae147821687bb 0x12e41ee846388c6 0xb845c284bb15d2))))) (q (q (q (q (w 0x1f2a1eec46105be 0x11d41f685dd0a8e 0x201c33e84bf0986 0x19c2318921025a) (w 0x2e141ee87b30eaa 0x118416f82e115d2 0xd4c45184bb0972 0x1ef42d687b287bb)) (q (w 0x1b6c129856c88c3 0x1a0c2d688cf0f96 0xca231c4310986 0x118c0bd85eb8b5a) (w 0x118e19685dd0a5a 0x1c143e7841f0ff9 0x118c2ffc4bb15d2 0x118e23084bb15d2))) (q (q (w 0x18f659985ad0ea9 0xd542ee84630a8e 0x12ec11484b90932 0x5ec5d04355865a) (w 0x1b5405986dc88c7 0x1d5e3ea87569333 0x118c2a3827111e5 0x129e19685e1094e)) (q (w 0xf7416f82e106a9 0x187c041822e86ab 0x10c434740838c72 0xcb425d84a70446) (w 0xd6619683588d1f 0xfbc37384510d95 0x23ce25f84c115d6 0x1a24347845f06b1)))) (q (q (q (w 0xcb41a3834902f6 0x1774528881086b3 0x10c426184c108ea 0x1a24356835904ee) (w 0x5ec1228a6b0106 0x12ec1aa8349068e 0x211213bc3dd065a 0xd241a582df05c2)) (q (w 0xf741968277028a 0x24144fc42779146 0xd66282879c86ab 0x117e34483dd8c3e) (w 0x130c356c4490f39 0x117e49f845f120b 0x17841f283ed1219 0x1bd422f879a921b))) (q (q (w 0xc13b87311696 0x176c2cf87a8927f 0x1ab43d4c4bf08ea 0xcbc1ac88070cfa) (w 0x1cc45a586f50f36 0x24324fcc00304ee 0x1e9c36b82790a1a 0x1e6c26183ed07de)) (q (w 0x1a2435687311696 0x24fc4fc87a307ba 0x1cc45a586f50f36 0x1bd21eec00304ee) (w 0x234a22fcb4b08be 0x1a9c3c187a501aa 0x11d417e831d0f4e 0x130c25f87a907da)))))) (q (q (q (q (q (w 0x201c33e86171102 0x2d2c1ee871306b2 0x9dc398879b0dea 0x9dc37a86ad0006) (w 0x79c02b46ad8006 0x1e9c36b8279121a 0x17841f283ed07de 0x19f435687a3120a)) (q (w 0x61422f8359100e 0x1e6c37a8b4b07ba 0x12ec00182770e62 0x288414d856e8007) (w 0x2d7c1b583910afe 0x17642d283d1079e 0x118c25382230862 0x19f433485e10976))) (q (q (w 0x6cc1968683119e 0x91411681eb045e 0x15e31e86890c72 0x1b9c0c2c5ad0db5) (w 0x18f4196846303cf 0x5c41a5805700be 0x95a13bc4b7065a 0x1f243e682530a86)) (q (w 0x2e4214dc6db0f96 0x16b43e4829b0afe 0xe4419585e10b56 0xa6e33483cf072a) (w 0x1c9c3cb86f10f9d 0x19a41e8887b0536 0x241c504834a8537 0xeb44f3813b026a)))) (q (q (q (w 0x1a2431c867d0536 0x177214dc32b04ee 0x27c41388b491356 0xd6619585e10a8e) (w 0x1f041eec5ad0fb5 0x9dc1ac829b08bf 0x2e4214dc4bb096a 0xd64218457f84de)) (q (w 0x12dc25a84bb0536 0xa6e195857f04ee 0xd1c09b82450cc9 0x3c28e46658692) (w 0x79a28ec75506ca 0xa6c2bf86ad80be 0x9dc254851d0656 0xd2a13bc4b50976))) (q (q (w 0x15fc25b81710d1e 0x10c4261429b8656 0xa6c25d8ae906b2 0x12dc25a832b0afe) (w 0x11d4447851c8537 0x2db43aa8449097e 0x12dc23082770536 0xb7c1938a2a84ef)) (q (w 0x2dea13bc2770356 0x227c5a7829b8a66 0xd1c09b8aaa86b3 0xbba28ec2e10692) (w 0x1bc63c4868f9252 0x17e417785ad125d 0x22fc0b147a58d12 0xf723d3c4b7096a))))) (q (q (q (q (w 0xa0437887a70f4a 0xd340ec82c3052e 0x12d45b881370186 0xb844ae81a9034e) (w 0x9dc28e831905fa 0x256a1eec6890bf2 0xb841ee87a782ea 0x12dc23043dd84ee)) (q (w 0xfbc58b8ad68f53 0x1ea41ee88f30986 0xb843d3895d096a 0x12ec57484b704ee) (w 0xb7c356805684ef 0x10c44c1888880af 0x1b8400843dd84fe 0x129c5b681690023))) (q (q (w 0x2ba416f805707ba 0xcb41a584bb0452 0x17ac5b44057828a 0x51419684b700ae) (w 0x3a41d6405784ee 0x5a423186d8875b 0xeb402b86f716ea 0xb7c13b84b7065a)) (q (w 0x1bac0b486cc80af 0x57c49343ad9706 0xcac2bf43dd96da 0x12a41d683dd094f) (w 0x12d425d82df00ae 0x12a458d405784ee 0x12ec02b895d0692 0x15e13b8145096a)))) (q (q (q (w 0xb844ae87a70759 0xc5b0827700ae 0x12d44c9876c8007 0x289410f89c080af) (w 0xd3c016808a84ef 0x1b542fe866300a2 0x118c1c985e50be2 0x2e405d80e1041a)) (q (w 0x1d2c3c283cf07a2 0x19c097812d0e9a 0x187c08588a30166 0x19f433486890c06) (w 0x2a0c23186ce81c3 0x2664231874c8727 0x3841f783930166 0x38622a86890c3e))) (q (q (w 0x197c23d84630ed1 0x115426184bf07de 0x38430f8b5a8953 0x11541e484a90d12) (w 0x12a618686da81c3 0x1f422f5c9c3167e 0x19f42f8c4bf08f6 0x1d5423185eb100e)) (q (w 0x2282070c0e11142 0x1b2a356c5ad1076 0x1b523b6cb6d08c6 0x2cfa3c2c12f00b6) (w 0x3843d4c4b90d5a 0x2012070c4550976 0x3823e6c70708a2 0x38616f84bb15d2))))))) (q (q (q (q (q (q (w 0x1a2430f80b31145 0x1cbc54b89f29077 0x115425d84b891a7 0x1c5c186802e91e7) (w 0x1be43e887530f5e 0x12ec3ee8b3f0f12 0x23cc344861f08aa 0x115425d87dd097e)) (q (w 0x20ec30f88d2805f 0x2ba241dc4550d12 0x2cbc59f48f38976 0x1f74479802f0972) (w 0x38625d845501c2 0xd5c01680510115 0xf4433185fd069e 0x2ec1f78a290bca))) (q (q (w 0x4bc36d80dd01be 0x19c1068463025a 0x1be43a987af0eaa 0x180c30f810b0e6a) (w 0x14633e86690d12 0x22e3aa84630db5 0xfbc26180511141 0x1c12028c7b30116)) (q (w 0x8362d688a30a0a 0x4ba1a7c6890c3e 0x2dd405e846314d6 0x187c1a788ed0dee) (w 0x2da437343578d12 0x130c301c3ef0b5a 0xb7c070805106ae 0x14616f805113fe)))) (q (q (q (w 0x2cfc1abc6ad0f81 0x38402886638966 0x1ecc413873480a3 0x18be31787d0904f) (w 0x209e41384b30f81 0x18bc25f86890c3e 0x1bdc5388936920b 0x1c6405e8abe920f)) (q (w 0x241c25986fb0f16 0x1a2430f834f11da 0x1c9a483c8f3120a 0x16b4486c8910916) (w 0x1c5424587be925f 0x256e49784be927f 0x23cc0288905120e 0xe4c384405181c2))) (q (q (w 0x2114376815f02d2 0xb7c02881450696 0x29a404188a280a3 0x17ac3c440e18d12) (w 0x17c4344861f01c2 0xc3449b86ca81c3 0x16c097430d81c6 0xc345c487848bd7)) (q (w 0x12ec3d480e0861b 0x38625d8ae908aa 0x12a63c484a90e69 0x1cd2070c24501c1) (w 0x284437b45f18106 0x29ac2f8834f11da 0x28421a7c6890c3e 0x2cfc37d87c1076a))))) (q (q (q (q (w 0x1a2430f834f0966 0xfbc36d434f848a 0x180c4ff45f18f66 0x130c1a4817b0be2) (w 0xd3c1a4814511e6 0xd240a2817b01c2 0x3843318051068e 0xd1c1a4814502f6)) (q (w 0x122c39140e180a2 0x184c49f841f0ffe 0x101c55b434f897e 0x101e3a287330e7e) (w 0xd3e25d8ae9069d 0x1e5404b860f0e45 0x2adc30b87ff14e6 0xd3c31788270f66))) (q (q (w 0x24c43e0434f880e 0xd3c25986fb0fba 0x12fa1a7c9070976 0x1d52203c72911e6) (w 0x1f4438b89210c1e 0x180e3948b2f0f12 0x1c24541877f0c1d 0x19fc30187450e5e)) (q (w 0x9bc1a78729080e 0x51407081130306 0x12ec0288349068e 0x197c496865480a3) (w 0x130c25f84310966 0x44e1d3837081c3 0x29c062802909f9 0x7640f082c70586)))) (q (q (q (w 0x178402882e1068e 0x2dd41f786e080a3 0x12e407889e90c4e 0x23cc261434f8976) (w 0x12e21a7c271069e 0xd3c13f843501e2 0xd3e25d82290306 0x24fc07f83ed0fd1)) (q (w 0x12ec26184bf0fba 0xd1c13d834902f6 0x3fe07f810e86e3 0x8a41a788f306e1) (w 0xd3e1a3834900a2 0x2d3c4f480ed10d5 0x384138875706e3 0x1f04087844902f6))) (q (q (w 0xd2425d87d50df6 0xdc43b443a7868e 0x2ba425f43718fe2 0x9c41b8847b0c07) (w 0x3821b8c3470976 0xd240c1837115d2 0x1441a784b3074e 0x2b843e343718976)) (q (w 0x5ec394810f097e 0xd3c25983a706e2 0xd3e02884bb0692 0xdc62f08b070761) (w 0xbdc1b8827105a9 0x17c418384b901e2 0xf9416f84bb01c2 0x9ec04b42d58986)))))) (q (q (q (q (q (w 0xd2c5ba841f060f 0x118c3b683930116 0xc1a045c08902f6 0x24bc317430784de) (w 0x23cc25f82d50116 0x22e1a782df00a2 0x117c16ac47b1121 0x22c2598ae9097e)) (q (w 0x27a4313408b8976 0x12e439d80f1086a 0xd3e53581830106 0x3fe1a4817b01fd) (w 0x1cec3db80670105 0xd1c122822901fe 0x3fe22a84b88107 0x9141a48083069d))) (q (q (w 0xed40974083868e 0x1f0408780bd02f6 0xd2447487d50df6 0x261c062434f8966) (w 0x27a414280ed058a 0xe4e05e85ea86e3 0x189c57a8b6d0dc2 0x1b2a1d3c2710eaa)) (q (w 0xec6096893700b6 0xb8e36d82e30e69 0x33c17183b10899 0xe9c13f883f086a) (w 0x12ec114818306e2 0x1c7c4c887c68307 0x5ec087873b0dfe 0x20c259834f0306)))) (q (q (q (w 0x187c25d8349068e 0x2dd428287548107 0xbda087ca8316da 0x2f43d941838ad6) (w 0x4b409580670dee 0x187c0c180cf1146 0xd3e028808b0d12 0xdc609680cf0305)) (q (w 0x1f443e585cb0f91 0x164c278857b0796 0x27bc5a18b411246 0x2dc10b84bb0fba) (w 0x118c0c180cf0256 0x18f41b8805b03ce 0xd3c2598b3f08be 0x187c360808305be))) (q (q (w 0x8a404586890cfe 0x276410b408380a2 0xb841a381d90117 0x14648180510106) (w 0x20e479895b1209 0x20ec399434f880e 0x187c22a88d31026 0x2dc1a78689120e)) (q (w 0x14419282ab058a 0x19ac45e810e869f 0x2dd427680670fae 0x189c5418b4d0e9a) (w 0x241c041410f8452 0x43c194808381fe 0x3fe02884bb069e 0x2a4087c58d042d))))) (q (q (q (q (w 0xad41628987018a 0x12fa1a7c0510556 0x1d5c19487dd120e 0x1ab454e43718976) (w 0x1f74597802e874f 0x2cfc5748371074e 0x3fc259834f005f 0x1faa07fc0510976)) (q (w 0x1aac245845110d2 0x2d34277871f0fde 0xc54313876916da 0xbf407f8313062e) (w 0xca431e40ff80a2 0x20e25d8083069f 0x12ec04184b3005d 0x20e2d585c4805f))) (q (q (w 0xdc65a68b331686 0x3fc16f802f062a 0x54c5b6402f80a2 0xd4c1928af10652) (w 0x19cc017c051005e 0x3fe47984c307ca 0xc9613a817b0699 0xb8419280ff01c1)) (q (w 0x271207fc8f3005e 0x1a2430f812f016e 0xb841928a6b01fe 0x12a207fc8a3005e) (w 0xb5425f430d861a 0xd5c18688070cfa 0x3fc2598b3f15d2 0x14425d8317064a)))) (q (q (q (w 0x85a07fc02f05c2 0xccc170830d968a 0xbc0d281a701fe 0xfb4408405180a2) (w 0x12ec25f84c115d6 0x55e0ab8b2a81ff 0x55c36781530d95 0x1441a9832502af)) (q (w 0x189a017c02f05c2 0xca41838a1906c2 0xd24592834d062e 0x1462b48171096e) (w 0x18f2183c4b508bd 0xd3c1a5832584e2 0x15ac4c0434f82e2 0x14416f834e86af))) (q (q (w 0x14601784bb0452 0x1441a7c2e110e5 0x1312028c02f02e2 0x2dd41f6866b08f6) (w 0x2ac412287690eae 0xd3418b8329012e 0x12dc25a8349164a 0x22b43fb43a782e2)) (q (w 0x1f2a1d8c6e70ffa 0x16b42dc86db14da 0x1fda1dac5cf0762 0x1f221e5c7fd098a) (w 0xf2c2d687cb098a 0x10c4122822304ae 0xca423186390696 0x85c07f83650d12)))))))))) (q (q (w 0xc1c448847b1186 0x12ec57484b702e2 0x2ba41d382df06ae 0xbc02884bb0452) (w 0xed40f7864c860f 0x224423082ed117e 0x17e446786c11142 0x38434486830cfe)) (q (w 0xa5c57480c30502 0x9140ec82c70586 0x1e9c1a682fd062e 0xc1c0d382e10a3a) (w 0x12d425d817100a2 0x28c02f096e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335056904625760763951),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(12,12886425686),(13,103916131229862),(14,264946977058585754074440089626),(15,72846488431829688939323532),(19,1094477526137757831),(23,76170554752873856466952239),(25,837757502158413910),(26,8782736492798451267549151449448495),(27,76473450484243692306800785),(28,32340979549718945017839630),(37,8781650092566124912779),(40,623989184535542631627516928032),(42,544755279439118145865691332752),(43,73450471636225143455801503),(52,1067475719515660461),(54,8191075032088662122631),(63,932333094467453063),(65,1089970077414260857),(69,102816686727334),(71,68009751919520915536306312),(74,9334903783892463099962),(75,1080962878159519856),(80,549711876184927797274760921228),(89,86441553765684210439553055),(108,134706416222357),(122,8191340757661487718547),(124,8191340745017036750987),(127,12987588805058301231136),(129,981886983952629915),(130,125903880405126),(135,16376283314),(137,4746623651983399795855580090941575),(143,1013431975707648145),(171,86871083065377),(177,38884340952089902338810253204984905775),(193,103366643867802),(194,9664667664),(200,23757471843),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,155186539079191546771280519075977541050402),(206,1000285777286411091199117246489),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,16242262243),(218,1324087979945549830),(223,623993719630873345601433862279),(228,8781668101465398689926),(229,1032515441575152628214060523546),(234,86867190489121),(243,1179664),(244,1085498365570318481),(246,11142189231282564972561),(257,8966176068551893532811),(258,837765199746654346),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(262,10552249226737045856288),(267,242),(294,1135026960918650973),(298,123616834470152191827386402),(299,747789234827411408859177549871),(300,52174511276858908223245567086349860904),(315,1094505567106973869),(321,36272091640008663909163026),(329,1099011912359174291),(330,837769598330101906),(332,29319698112917294823948302),(333,626466575771405937512113602728),(338,114859759342597481028821024),(345,1053937981860438159),(359,12885368887),(360,1000285777286411089550051131417),(362,138544975421531),(364,109411771653779054783848495),(366,36269877760486248263516184),(369,86444025922138906705526810),(370,869298094390804640),(371,2974017),(390,102816686727337),(391,1115127105272613118710286232465629873531076614),(402,1085473625149415592),(413,13355929156955920621615),(423,1085473625350676640),(424,76169411027718040785748122),(425,86871888371745),(426,5131994380164841107525385347923985),(428,626455997486016870419141066920),(429,14942313105852063088706),(432,623994626214571113927941931152),(434,73450656261288018413158559),(438,1982550),(440,76169226551271753837281448),(444,264946673646399610962649014289),(448,133606435135689),(450,1013431976714641568),(453,8966144560396730990760),(455,9298253519816232632522),(457,86441406047601588206510097),(460,1621361843598065704),(461,8855301942176215605295),(463,1085496717980950733),(466,70730351792736862400528588),(468,14206428078128464511811598),(469,76473598089726430331830438),(470,85771571437601),(471,13429788193594314203180),(472,39881586313959245351701369235456884768),(477,1071985919098724522),(480,76171219038350535755694252),(482,9335151511563211866284),(486,12322906976431257542726),(491,122408351372412926619615298),(494,68915413320611903751069729),(495,19647258389713345988182033),(496,460566286835309776560428654617),(497,999913480378237063),(505,71939757079054428111249543),(508,1085491220020134095),(510,72846562326920966499369136),(511,1026944424327389329),(512,1004388484850630684),(513,104576695564619044209549341),(517,41875570517269519469628730126246674576),(521,1013397337668722827),(530,119861331779735),(532,133605831123122),(534,133605831155925),(535,8781582520427289559175),(536,1080977169931051089),(540,4929165332068555631879776915259538),(547,29319808829410534100279318),(551,8966189605740598313094),(555,29319845736440270149992480),(556,1032515441575152628765896966170),(559,1785946),(560,1687630),(565,11806479192865420607517),(566,16443482301),(584,1139544312226996437),(585,1026942225773822109),(586,1139536064883155144),(587,623989485401600664824447459360),(591,1139536065151606984),(592,7121276478999942758446),(595,1139516820207952017),(610,2535581007247682056356713288040480),(621,1058442130840871051),(623,26296350451642499535708185),(635,12214345785),(641,10551893420373096783894),(642,86441406191725022686732313),(644,8781474434036165386382),(647,131957033337000),(650,50180385215554181418736295569766285346),(653,131407545720970),(654,8228117154968917844127),(657,1076485117055426698),(665,1026919682631098536),(667,123151074205729),(668,282280554095039643588122443794),(671,1085496717980573866),(672,564566551271195428713596698780),(676,264946673867810079443064709137),(677,1135039063399416012),(678,1135039063399415980),(679,626471413208890032881357258924),(680,815247750492995727),(681,1135039063399170220),(684,102260554784826),(687,15772426447),(693,12550856883),(703,869298093786652817),(706,986391685037965471),(711,8966135550450710519986),(714,1139541005906608234),(715,8191142586633432547473),(716,1071980968544755881),(717,8412584596255769239727),(721,9335156008563756302517),(722,1103514965451964596),(723,1139541010403442861),(724,138554908508340),(727,11806461196059701379097),(729,1982646),(731,1837534626315943990),(733,1085492868750647441),(734,8633923006042299809964),(738,1089970077414260850),(747,71335294353921087464898728),(751,15772401839),(754,14351864145614343323654),(755,23878683284360327426474001),(756,123315045737123898500644930),(758,14315123789751604543522),(759,14942159955973048975366),(761,15089887040847405711394),(762,3023169),(763,3514655),(764,3547451),(765,71939720181062681064751242),(767,72539976832348038493372447),(768,133605830336563),(769,1585390220647039008),(770,111225344855148633803726895),(772,3449113),(773,3547417),(776,3514653),(778,1860004240370614286),(782,783706608773414958),(783,3547423),(784,14499591230488700059682),(785,828762946549137542),(786,8633941019891523215498),(787,8412544060560386654376),(788,1017936125158015119),(791,1134992874514653270),(792,1445681871819456550),(794,3481903),(796,3547439),(797,711649014735487006),(798,12081004712),(799,9334894775044746354842),(800,1835104),(801,3383611),(802,2744635),(805,309519165923766777377276010522),(809,8855509136348458303630),(812,3547457),(813,702641815480746012),(814,711616025426518031),(816,15052993570294320398402),(818,6125839879897933348575194789568526),(819,80273610948728),(820,3383631),(821,1053941280395296874),(822,3481935),(823,3514703),(826,2842945),(827,2842911),(828,3514715),(829,3579064710499651502097),(834,792357796324418850233786949664),(835,11585118278274758623261),(837,1026919683100868776),(839,94908720322773352475746354),(841,297137347420929252496962289698),(842,32644945066125572801159182),(843,29319845736439718850330655),(844,3481963),(848,8929061902373466046633),(849,86441553801713006451875865),(851,1139543212648267957),(852,139104060407989),(853,1099011914909311159),(855,927788805392687119),(856,1013431975908999261),(857,11806208973589243494429),(858,3449209),(859,1053937981860438171),(860,8892402629997260775591),(861,8633918497494601515146),(862,1053958323832209555),(864,3416445),(865,133605831188693),(866,1139544312159592629),(868,3383659),(872,24181431311140196295327758),(873,837769598330101899),(887,80273610948632),(888,94908720457919825948672050),(902,23879015370781403396653070),(914,8928926761944420720733),(917,1818831),(918,12215107614),(931,824241204979908742),(932,819754099772031030),(934,837768498281513018),(935,864771402066083904),(936,1103507265045233832),(938,98967590600790),(939,981883686357368922),(940,1008886590141939808),(941,11585037196439035723823),(942,1974494),(944,9298253513215471616168),(945,1292583126337929242),(947,626471413208890032881827225804),(949,100954161383896490955063366),(951,712728),(952,869298093920878737),(953,837765196256469035),(956,182),(958,869289846577012881),(959,711654509138894875),(968,8966189605742343471304),(977,864790096045736000),(978,106693459375017420921462834),(979,869295894494961809),(989,73450287164279157398061194),(998,138546787393625),(1003,71335294344913888814252206),(1006,1135030266030686301),(1007,1008905284121591904),(1010,8966180598542350631118),(1011,76472675437228434505547921),(1018,8929278042715825545322),(1024,981871590655615111),(1027,3383583),(1028,2629919),(1029,1445673074652561430),(1030,71939794188743398680805580),(1031,1292568831210160160),(1032,131956428636249),(1033,10551947470165694996502),(1034,708167595791306944670606041110),(1035,626466575550026989830371754123),(1036,1292568830941724704),(1037,1094478076094898330),(1038,133606435258566),(1039,3383599),(1040,2892063),(1041,37782510941182860168790047),(1042,100617260703894),(1044,100615380738099),(1045,8855509137451392762054),(1046,1053908840372248633),(1047,15704342615),(1048,3023151),(1049,986376289995956366),(1050,11806425149669892284448),(1051,8855419025868775497821),(1052,7084373982004269875350),(1054,16107044951),(1055,869297544769192109),(1056,94907466065759236446699543),(1057,12885614656),(1059,10551947470165694996494),(1060,86441775180659589822799886),(1061,1425454),(1062,1491031),(1063,11142315338119512449038),(1064,8302034728504513446033),(1065,8191075032089131884683),(1066,138554908508345),(1067,1364608281359892494),(1068,1053944579064004651),(1069,19647258443765338347929626),(1070,10552217703737335218207),(1071,1139543212648366288),(1072,14508844000472858901004302),(1073,9335137991416534663313),(1074,1445673074652528654),(1075,19647258394216945615552526),(1078,24),(1079,3514721),(1080,2892097),(1082,24181431311148993462222862),(1083,1292586425543950368),(1084,589316285113278448538756702378),(1085,3383643),(1086,71032730835103358228185226),(1087,27808651491857247890653210),(1088,3416379),(1089,1292566082363932698),(1090,3121499),(1091,117570471193471488694116358),(1092,1139531664957218976),(1093,8781501460032446128301),(1094,1139536064882999453),(1095,16980418780),(1096,2064508),(1097,12886392896),(1098,869298093920985248),(1099,1139516820342284448),(1100,100617260753046),(1101,1818799),(1102,14315123807345938333762),(1103,16980418748),(1104,1523770),(1105,1294366),(1106,133606032556210),(1107,103366643826827),(1108,96768768458887),(1109,1085473625686343855),(1111,133606502391978),(1112,15973753039),(1113,1071957328440713358),(1114,34155733468823776722681870),(1115,29319698112943135964528654),(1116,3416411),(1117,10588913033502559690766),(1119,73450914515719344736247942),(1120,1085473625686253728),(1121,229),(1122,127556637876399),(1123,100617059385486),(1124,1134992872366907451),(1125,19647110820264355939139598),(1126,70729281732942006387622062),(1127,3481969),(1128,1071985917487980717),(1130,94905289007684416478355482),(1131,1634842402890383392),(1132,70730351788228314701971594),(1133,72846562340434513288102064),(1134,9298010295746184970396),(1135,102816753819802),(1136,1855518784631537696),(1137,19647258443769736931311642),(1138,124259780731049),(1139,2028404384168011861222355525255174),(1141,71939757254709658328088714),(1143,1071985919098314891),(1144,76473561196237182259921067),(1145,794713),(1146,1071985919098216587),(1147,601709588189960314869796561046),(1148,999893136259145867),(1149,1071960626908471438),(1150,8781438400290404548747),(1151,1022417731935420554),(1152,3416427),(1156,309519165923712734181814820878),(1157,1860030631871332366),(1158,1134992876058189917),(1159,14020088508102268911676),(1160,13577366650333239574576),(1161,7084252354570109820987),(1162,1103507267595632840),(1163,581899222941571783801013862559),(1164,12886417581),(1165,6973711527561804357718),(1166,106115020226720),(1167,846779546229530781),(1168,837755298369495067),(1169,1094477526070509718),(1170,1094477526070542490),(1171,8412526040113757782044),(1172,981870486445580315),(1173,4612172457219889520669),(1174,12987016787981636993041),(1177,1292586425544015904),(1178,896345061634804591300392607818),(1179,10551929440923711389721),(1180,1094498968359362743),(1181,264946977058585753522872246294),(1182,309504657042854804172140847118),(1183,9298086840441269624910),(1184,1022417731398590602),(1185,13356005721448725102666),(1186,1292586425275514912),(1187,708163969013839074888773795871),(1188,121510196109458),(1189,10551803340134145040406),(1190,702640708921843736),(1191,96768768688297),(1192,29319698112943136233275424),(1193,29319698112917294823981078),(1194,8966198612941329768646),(1195,1085498367248097449),(1196,94904624852840169098043423),(1198,1139516820946149533),(1199,37782510927659966457446429),(1200,1026919682966642856),(1201,896317493198766215),(1202,1049464069583937707),(1203,16175161566),(1204,869295345343209638),(1205,950360688727310483),(1206,1925342),(1207,68915893003518413156712602),(1208,8043708269824413597895),(1209,1099011914909565140),(1210,1932097572630626336),(1211,1071984269831291080),(1212,1071980970021150855),(1213,10551803340134145040398),(1214,12765561280205473407007),(1215,71939314343690258917744806),(1218,10551893412126692425745),(1219,101167352135815),(1220,1843407),(1221,134156726722611),(1222,24181431311140196295327761),(1223,34155069322960886986653713),(1225,1094475876803010707),(1226,1139540462862344379),(1227,13023964301730452537376),(1229,19647258430245742634549270),(1230,869295894964723857),(1231,8781442908837834277003),(1232,626470506440742849764356899020),(1233,10551929440373620023313),(1234,72542670448848202592682128),(1235,1085473625619144864),(1236,12765709898993713274909),(1238,8781713157805590683853),(1239,71939794188743398882230478),(1240,279806791001833856837592784913),(1241,11806353092076122865689),(1242,1085498367248244934),(1243,1085473625686147217),(1244,1085498367919333575),(1245,1085498367919333552),(1246,9298253517066983866578),(1247,828762948831117480),(1248,133606502392010),(1251,7121289985949392617488),(1252,37783211944482009621430304),(1253,47283362340893),(1254,130857051955366),(1255,986391685037965469),(1256,4464548965583463874585),(1257,29319845686869884500394006),(1258,8191183131674529751187),(1259,1139543212648169673),(1260,1094477526137757862),(1261,2434178864865468816020628893401122),(1262,1441253589946695712),(1263,8781695138456325701800),(1264,9335124487215729164461),(1265,11806479192865622130720),(1266,11806479192865622065184),(1268,842273747780214938),(1269,1139540462862180509),(1270,1139539913106366621),(1271,8966176069101918019757),(1274,1071984269831315657),(1275,8855139785649448001595),(1277,71939461931154746920763562),(1278,1094477525197996179),(1279,13825138766),(1280,1139516821281767544),(1281,1071984268556034183),(1282,133605830926517),(1283,1794255),(1285,34155991763778153507848224),(1286,34155991763778151360233489),(1287,8191178615430451511443),(1289,101167352037427),(1290,777502515631912647754544775215),(1291,2974031),(1293,12765561280206010277917),(1294,8966198612941329727686),(1295,1139516820879220912),(1296,8855491099955487432747),(1297,94018647244934),(1298,1094505567106973866),(1299,41875550224941885146564326238527291406),(1302,11806208973589042167833),(1303,122105197422654854925770786),(1304,1094498968896159890),(1305,1080963428250927248),(1306,29319808829438021958082586),(1307,133606435135701),(1308,1139544860908757171),(1309,8892402596457726746766),(1310,1071984269831037097),(1311,343045006045318075813747329109005985743016),(1312,12322780866295170981919),(1313,869295895300276381),(1314,1058449279075877039),(1315,8892402629995650326701),(1316,11142342353119804006414),(1317,94905289007702009469853725),(1318,10551947455322220896270),(1319,1360178899908419598),(1321,1071957878666297519),(1322,71939720181062681064857742),(1323,101167352111254),(1324,6567734513308464062525),(1325,4827778040735130712100415426609286),(1326,130857051480199),(1327,824246153117778006),(1328,1071980967269425287),(1329,76171292802781341378052274),(1330,1072111691360620170398830813226),(1331,828762947891486858),(1333,927828394320977935),(1335,8264843975289668640829),(1338,12987070831177165439005),(1339,7600923336362504347663),(1340,71939498851661743459262606),(1341,589330187833995492820373520522),(1342,986391134678106271),(1343,96768768688270),(1344,71939498793112749145948328),(1345,810742502202261534),(1346,121510666330258),(1347,1135040711928258738),(1348,1085464278964977830),(1349,8892118868581690892434),(1350,7084391984856363483200),(1351,102816283992218),(1352,1071980969953902726),(1353,1094505567106941094),(1354,102816753819818),(1355,7600896314764337471503),(1356,8191178618729053544595),(1357,1139539913509036205),(1358,869298643206905942),(1359,1071953480082833423),(1360,8191201148272062488715),(1361,869297544769216672),(1362,130857253486798),(1363,1013432525933666450),(1364,36574175493945280184918033),(1366,1071953480082710663),(1367,1004399485672153223),(1369,1085496717980590253),(1370,623993717859805760094525948046),(1371,12987016787981905813536),(1372,589330187723269991831885406374),(1373,8781704123665549222057),(1374,10604191774),(1376,132506990543024),(1377,132506722107568),(1378,8043492043707663343646),(1379,12765628834750780792858),(1380,3732416480631746550397719739105311),(1381,1139544860908757149),(1382,72544330844980315392688296),(1383,8781668088820142489742),(1384,8781668093218189000854),(1385,8043735295270669844679),(1386,9298253512116161364118),(1388,1135040711928217778),(1389,581899224122280501407271682186),(1390,131957033410728),(1391,6789226065278232838282),(1393,15033114711),(1394,869295345208991904),(1395,869295345141883040),(1396,1835097),(1398,1139516820946280621),(1399,1071953480082833547),(1401,626464157735231702525732356240),(1403,85767678599199),(1405,12987016787981637378080),(1406,9335147007963584495797),(1407,869298094457921712),(1408,4827778044664619290737872855204008),(1409,869297544030847121),(1410,1071985919300157646),(1411,132507124932784),(1412,8892181924474703437997),(1413,101167351849095),(1414,8191178615430451536019),(1415,1094475325906346131),(1416,13356005721448725102634),(1417,7084252339176946802713),(1418,1080994767620604070),(1420,15973703839),(1422,71939794188743396533059756),(1423,65893393987040002270527634),(1424,134702255218834),(1425,1099011915781652647),(1426,869295895300268189),(1427,71937838563618769689755786),(1428,79171347464225),(1430,101167352135855),(1432,76171182144862937689718954),(1433,98967590600824),(1434,13355924648408021327914),(1436,1013430877135913114),(1437,589328374592853540312551121064),(1438,846779546229465235),(1441,9298253512116429856951),(1443,711635267551420446),(1446,124806650757288),(1447,8412557571359201657000),(1448,68915413320611904489603206),(1449,869297544769167533),(1450,981870489063325789),(1451,869298094524981417),(1452,15101190319),(1455,1094478076094898346),(1456,1572928),(1457,111225787599529898527817745),(1458,828762948696760467),(1459,76171182144862937689759914),(1461,8781668105863512268934),(1462,98967590600728),(1465,623995229164649726271867469996),(1467,981870484633411611),(1468,86446239585456102966550542),(1470,1139543212648317098),(1471,72846562092705195218010280),(1472,1139516820946329760),(1474,139101174472872),(1476,102265185058839),(1477,1008885483583037465),(1478,225322920576877649162462814225),(1479,8929251051358054056050),(1481,65976536391703),(1482,8191075032088930541703),(1483,11806425149670160719904),(1484,5838725143),(1485,19647110815760756311769105),(1486,8965986917367544127627),(1487,1099011913835569335),(1488,869298093786661009),(1492,139104060121269),(1493,66498926925102680015872140),(1496,122606217510990),(1498,869283249305337872),(1499,111225787599529898594918417),(1500,1139544311153205436),(1501,1139543212648169648),(1503,76472970819354883301900448),(1504,1292559484488859662),(1506,1085496715094909101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541169,get4 s2541169 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541169 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c3b0891706c1 0x4dc0ba8271058a 0x38625b8349068e 0x9ec1af83630815) (w 0x16342788a3f0836 0x6c50282b509ba 0x12d42f081ab0556 0x1a3a14bc993096e)) (q (w 0x28540b182810b5a 0x15d4457817514c6 0x884113821b069a 0x38417e82970666) (w 0x17e425b85e1042e 0x8a457484bf0d12 0x12d425d80510fba 0x13a400640e1805e))) (q (q (w 0x1eec41f8a310626 0x12d44c9828f00ae 0xbc10b80e100af 0x58e461876081c3) (w 0x16b429683e5092d 0x13c450a85750af2 0x228456a82c909ba 0x1c9c2d68716852f)) (q (w 0xa0422f8687060f 0x4dc4508891052e 0x1a242fc85e10696 0x1f745748217097e) (w 0x12d413884bb00a2 0x292c3e44297805e 0x2284448845f0e2e 0x22bc1abca150b5a)))) (q (q (q (w 0xa5c113821b06c3 0x58c25f86890bf2 0x1f7410b80e105be 0x12d425d8ae900a2) (w 0x4d417b4297805e 0xa5c18a89a7051e 0x85c07082df02c6 0xa0434340e1805e)) (q (w 0x5d402f82c50d9a 0x58e1a48665026e 0x1a242fc87a50de1 0x24a42d68a14852f) (w 0xa04518845909ba 0x264c0b182fd052e 0x1a242fc86390cfe 0x12dc23088911142))) (q (q (w 0x2c520b1c4b508be 0x137456c8297857a 0x17840b182df06ae 0x3fc34485f9042e) (w 0x12dc25a80510fba 0x38625d80e1005e 0x27bc4b7813b11ed 0xb7c5b984e9062a)) (q (w 0x38402b828f1686 0x15e0178229042e 0x85c4c9828f0871 0x694170851d0666) (w 0x12d40288057034e 0x2c944df4051805e 0x18d4510822a80af 0xd5c25e864707da))))) (q (q (q (q (w 0x914574846102c6 0xeb413d84b50fba 0x6c0d984b70976 0x8841998a0509ba) (w 0x1440a28349069a 0x57c38a40e1805e 0x38410b40ff8dee 0xd241a6822100ae)) (q (w 0x15e0178051028a 0x16ac070c761171d 0x1c140b486e682c7 0x15fc15ecb290b5a) (w 0x58c59943a78c7a 0x17e41b0821682c7 0x15dc1f284bd0d12 0xca4113821b0fba))) (q (q (w 0x12d42f08b0702c6 0x58e1d384bb15d2 0xfb41b0c83d0f95 0xd5c324886f097a) (w 0xed625d87dd115e 0xf2e381815f0e45 0x86c07f83b5042d 0x58c31e8329044e)) (q (w 0x15c16f83a70686 0x12dc25a84bb15d2 0xbe202bc051005e 0x15fc10c83ad01d2) (w 0xd241a582df06e2 0x57c38f4163828a 0xc4c18a83dd16da 0xbc02b8163062e)))) (q (q (q (w 0x1e9c15e405780a2 0xbc028805705c2 0x8c40e681b4805f 0x19dc5634051845a) (w 0x10cc05a4057825a 0x2d8205ac11d0246 0x17fa001c003005e 0x10c2017c7430eba)) (q (w 0xba08ec26f04e2 0xbe39589ff0b5a 0xbe01781531145 0x48e19b80030eb9) (w 0xbe19b8003005d 0x58e19b80030e55 0x2c7218bc1a70d41 0x248a1b8c5550a76))) (q (q (w 0xc4b643a78042 0x2a744e343dd866e 0x242424b824504a6 0x25b41f687c90a5e) (w 0x1e243d987cb00ce 0xc3ae84bb0fa2 0x101e0178153066e 0x9141298bb50699)) (q (w 0x1f242978909092e 0x1f2c03383ed07ba 0x12ec3e887890f66 0x101c3ae82e102a6) (w 0x101e19b8003005e 0xca205c2531211 0x58c203403382f6 0xb7c3458b72880f)))))) (q (q (q (q (q (w 0x10ce12984c4883f 0x25a221ac17b0ef9 0xb7c5b94439837a 0x1f2c5748afa889b) (w 0x4ac403867d0f66 0x2d3418a82f7019e 0x12ec05b875d15b2 0x118e147896d119a)) (q (w 0xb1449184f51685 0x1cac2314497851e 0xa3c21c85e3092e 0xcdc0018229080e) (w 0x2cca203c02f02a6 0x1c9440144638106 0x13162d587fa8953 0x1fe228ec0671169))) (q (q (w 0x200a2bac79903de 0xfb414c45798b56 0x1f2c3d9857b80ce 0xa1614288cc8aff) (w 0xdb6017840706d9 0x242a203c4c50ff9 0x2002262c67d07de 0x2d4208bc11708ce)) (q (w 0x1ed2233c00d0012 0x4ac0338a9701c6 0x18b402845cb825e 0xe5c34485ef0c72) (w 0x19c1f6851d0986 0x1ecc05c80bb03de 0x1f2c2bf87890f92 0x1cac0a987530f5e)))) (q (q (q (w 0x48c01782bb12da 0x14647983370006 0x4b205dc9750c91 0x12fc344861f0d5e) (w 0x178c28d899508ea 0x12406783370006 0xc645af828f05ee 0xe5e0a984bb15d2)) (q (w 0x26541a581170329 0x178c2b18396822f 0x14401783370006 0x2a1a017c21706da) (w 0x1dfc1774051852e 0xbe01788a2852f 0xbd416280a51445 0x2b408b436d85ee))) (q (q (w 0x24e417b8219043e 0xc641478b9d16be 0xb8e49082e2822f 0xe5e30b888111a9) (w 0x21b228dc52f0fe9 0x94c506402f805e 0xa1427a8ad88a3b 0x25b414789d90bc6)) (q (w 0x2b645ce8b4c850b 0x276421c88cd0326 0x8b221cc28f12da 0x1c7c493457f90ae) (w 0xd5c57480ba8bd7 0x12a205dc4bb0fba 0x1f22254c90d0b56 0x213c42c85ab8b5a))))) (q (q (q (q (w 0x1a2402c863914ca 0x10c407384c30282 0xbf44b6872b14ce 0x22841a682450692) (w 0xbc0b889a5037a 0x17c619b80030452 0x1c1c38089090e05 0x289c2f881690de6)) (q (w 0x12ec574824512da 0x50402c872b0862 0x6f41a68a6701ce 0x5c41148123134a) (w 0x17c619b8003005e 0x102a2ffc52f1551 0x1b34391840b80be 0x183e218848b127e))) (q (q (w 0x7bc532891113ed 0x14d412585388c27 0x139c14f809d0dca 0x1d6c178890f0ba2) (w 0x9141a382fd0b9e 0xaec0f7860f0c26 0x2762fc84310afa 0x1c443ca848b0865)) (q (w 0x276218809d0daa 0x1efc3ff805f1491 0x1c8a125c6e90aea 0x173a14fc6cd07ee) (w 0x147424583090b72 0x1fcc37187210fee 0x233c344809d0f26 0x130c33f86c10d06)))) (q (q (q (w 0x1a2431c824b0862 0x58c57484310986 0xc4b681230976 0x2762f883ad066e) (w 0x1c8439182530c25 0x94c2ff424b8d9a 0x1b543c987950f2e 0x23e410244338de6)) (q (w 0x92e14f824a8917 0x173c1d8851b0ba1 0x233c360824b0612 0x12fc34486830cfe) (w 0xeb421984070952 0x92c2bc88048497 0x17c41ee84bb15d2 0x188a04ec123013a))) (q (q (w 0x4fc0a180e71616 0x1fdc4678bb68497 0x16b434186e70ffa 0x92a14fc4c31122) (w 0x5d4429899315be 0xec65918b188497 0x12f434485f906ad 0x504083804b07ca)) (q (w 0xed407f80750ac6 0x12ec3ee8ae90176 0xad44b6854d0762 0xccc24582870036) (w 0xd241a6826f04f6 0x92c4c981750452 0xcdc001802f013a 0x27603580f88097))))))) (q (q (q (q (q (q (w 0x3e631181c714cd 0x85a036c0c300d9 0x16b452f404b8096 0x5c458687470cce) (w 0x41e01783370006 0xca4125c8c30019 0x39c0a0803b016a 0x5c458682e105be)) (q (w 0xa7c01a87c88077 0x9c425e82bd0d12 0xca41a58245023a 0x117c4b6800908f6) (w 0xb7c44888a11186 0x4fc075807f05c2 0x5c401d81070186 0x2ba401783370006))) (q (q (w 0x14201ac04b0976 0x102c3e4403b89ba 0x118414f86db0f96 0x58c21888911142) (w 0xeb419b800312da 0x48c25d8ae9006a 0xb840d0841e806b 0x2c344298051820a)) (q (w 0x14203fc17500da 0x5d4036809d01ea 0xee2ae803a816b 0x2ba405d83b501fd) (w 0x21541b1854b0976 0x2b40a1858d00ea 0x1440608291141e 0x5d403682290416)))) (q (q (q (w 0xbc01a807f016a 0x48c01d83370006 0xc201dc04b05c2 0x14604680930712) (w 0xafc01e844d04de 0xec03581430282 0x5d4036804b05c2 0xcdc001802f006a)) (q (w 0xca44604035842e 0x1b9c02f87bc8077 0x1d6114839a8097 0x289203fc55712ad) (w 0x157413b40938aba 0x25619180948177 0x7a2019c0330031 0x159c21740ff8aae))) (q (q (w 0x41e0b78852820b 0x1e4204ec4b50139 0x29c59e411d8aba 0x50e2b289fa814f) (w 0x25fa0b1c56514a5 0x6ac31f41e98bc2 0x9de24d87668417 0xeaa14fc4e30d25)) (q (w 0x5541ef42bd89de 0xd5e0aa8b9a857f 0x24d21c4c1491361 0x13742c4439b8a22) (w 0xec625888508757 0x9da1dac56107e5 0x53422342778b3a 0x5960b2895e87bb))))) (q (q (q (q (w 0x178c17b8133092d 0x85c1478285068a 0x8a419b8003006a 0x3040ca43df805e) (w 0x9c21c43f38186 0xc11482171326 0x101e01a802f066e 0xc545af82190695)) (q (w 0x101c10b828f089a 0x14ca01ac03507be 0x1a2c14d43df843e 0x101e06d8a348537) (w 0x102e1938a3315fd 0x3cc16484f51461 0xa3c17b813301f6 0x17c0c241338632))) (q (q (w 0x13ea025c4610096 0xd1c1e281e10b06 0x16ac3fb4185834a 0x61417e875b078b) (w 0x118402583d106d6 0x213a0c2c2811142 0x1f243e583d184a6 0x1ff41e887f6883f)) (q (w 0x12c0f3841f0b5a 0x1a2431c83d19142 0x1cac21884c3083f 0x4cc0ba8145085f) (w 0x85c19b80030bc6 0x12ec0178ae9006a 0xcdc001896d0246 0x2a8410c82068247)))) (q (q (q (w 0x4ce18c8b5f0696 0xd410b8123085e 0x8a419b8003005e 0x9d613a8ae482eb) (w 0xeb2217c2df1701 0x107c25e443392ba 0x222423a872b0862 0xeb4196834b04fe)) (q (w 0x2ba40ba843305c2 0x85c09181330976 0xcdc001802f006a 0xcdc001875d0452) (w 0x129c13a863c8267 0x48c217802f0266 0xcdc001896d006a 0xd62fc82ee8007))) (q (q (w 0x48e00181790c81 0x2d8a099c0030c81 0x1ff43de817584a6 0x186c467875d1312) (w 0x16b45cc87f7025e 0x1eca13fc05b12da 0x1d744c487cb02ea 0x233c0bac96d0f92)) (q (w 0x125a19bc8910c36 0xb8c09785e3016e 0x79c02d827f066e 0x5fc0c088a31122) (w 0x48c0a282170266 0xcde246897284ff 0x29408b84f50591 0x87c4ca848d0202)))))) (q (q (q (q (q (w 0x2d7c17b8049040e 0xb8a080c319051e 0x118431b85f7041a 0x4043ae898907a2) (w 0x25b40bf81810bc6 0x9fc32088a3042e 0x51400182290246 0x45e05e894a8203)) (q (w 0x2a8a091c9d501f1 0x15643c4420d85be 0xb8e16f863c84ff 0x107e24e8bab09a1) (w 0x1bb2218c14f0d99 0x51c2184433929a 0xb841a444318866 0x86422644398202))) (q (q (w 0x2422223c28f16be 0x122e230804b07e2 0x22843e484979312 0x12760f3896d1122) (w 0x12742d684970fed 0x79c4b688911142 0x190431e826f06c2 0x91416f84390006)) (q (w 0x4041a4834b088e 0xb7c1924447842e 0x10e422383490696 0x2c8c2f143258202) (w 0x5d42d688588873 0x207c44086a505da 0xa0439583d10c66 0x9d40ec81e712d2)))) (q (q (q (w 0x6a176c8a10452 0x18f414382b50872 0xc320889105da 0xa1411082fd0202) (w 0x8a410b83250686 0xc54226428592da 0x20c41e842ed851e 0x5d60f3872b02ea)) (q (w 0x117c49484830c95 0x3542bf44398e2e 0x2d44518067028e 0x10e4395817508c2) (w 0x1be43e4871703de 0x79a0bac8911142 0x36c32544478916 0x1136393845f16aa))) (q (q (w 0x113405a872b088d 0x1fdc39383e10e86 0x8a40ba85ad0e0a 0x251a0bac8911142) (w 0x228c0a380d5072e 0x1c5c21c80b50e56 0x224445086f90f92 0xf8405a8742872f)) (q (w 0x1c143fb8727089a 0x94c0f383970b5a 0x18f4194836102ea 0x8a432088a11122) (w 0xb8448e82fd0006 0x404142834d05da 0x2d64b68217064a 0x2d20bac2271661))))) (q (q (q (q (w 0x112c38040b58eba 0xe541e242858f92 0x19bc0c242ed879e 0xfc431986371102) (w 0x79c395846107a2 0xc640ec896906c2 0xb8413a8349069a 0x61610b80b50202)) (q (w 0x2d7c1a5821906b1 0xbb210cc42f0632 0xfc431b845f0cde 0x12c1e881e7091a) (w 0x1cac137888908c2 0xd2c320863d06c2 0x61410c842f0006 0x12e0808217016a))) (q (q (w 0x614025832b0c79 0x25b405a8101085e 0xd9c19b888e8097 0x155c02540b589de) (w 0x159458a404b8bc6 0x58c42541018386 0x166c16f8348830b 0x98c08084e9169a)) (q (w 0x159411e421984ba 0x24745bf426f8386 0xd3c425826b0ab6 0xc962b2884a85db) (w 0x12e02583378bc6 0x22521acc47b097d 0x2bbc53d43298652 0x8640e185650696)))) (q (q (q (w 0xbbc4c58a1a8433 0x15fa1b3c64310f6 0x33c59c439780b6 0xf8616f8a4287a3) (w 0x293221cc245149d 0x1e2c38886d500b6 0x18ac00081b4888f 0x60c786210a72)) (q (w 0x427084e50675 0x8c4109829d039a 0x7bc427895905e2 0x186c44089010c6a) (w 0x1b3a000c0e30c2e 0x10c4219870902b6 0x6d655c823c831f 0x2ca0e6c4470e5d))) (q (q (w 0x2e82000c0670002 0x8cc17a42318656 0x7c4299429d8586 0xa765a7829c8677) (w 0x283a0b4c1690dad 0xc8440b443182de 0x7dc40b443385f2 0x3a432d41f78866)) (q (w 0x18c419f443381e6 0x170432c8834888f 0x9442618a0b0d12 0x15bc2fa8834889b) (w 0x122e12885bf0b86 0xba20b4c1690de9 0x125e311819f0346 0xbc224ec2fd13b9)))))))) (q (q (q (q (q (q (q (w 0x126439344a790b2 0xa4420c85908953 0x65c5be8ad8897b 0x65e0cc81950346) (w 0x28e2057c0af12d5 0x61c02a44e1855a 0x2ac056859080ab 0x5b40b586ca830f)) (q (w 0x1cf4563873282db 0xcf441482ee89cb 0x1d6a27dc6570c92 0x159c2fd451b8502) (w 0xcea28ec1c10102 0xcee120824303be 0x163a29ac2071529 0x13b42b9454b850e))) (q (q (w 0x584365454d89d6 0xd8c20a83a482c3 0x5740b386cc874b 0x15640b086ea8ab3) (w 0x1bcc0ae871082c3 0xb3e16787768ab3 0x20143fe864b0e4d 0x7bc43a455b8fee)) (q (w 0x2e2c39c4575872a 0x1c620abc1570dfa 0x21fa2bcc6fb02ba 0x1cc22bfc3950efe) (w 0x163e38986f5028e 0x21fa2cdc1510dd5 0x15fa2dcc0db0612 0x1314260457f83de)))) (q (q (q (w 0x1b7a262c3ef00be 0x5b60b686fd02ce 0x722dfc16b0eb1 0x261200ec7f710b2) (w 0x1b2a2e0c3ef10ee 0x17c60aa85c382a2 0x17d617786010b9d 0x17fe4878885158d)) (q (w 0xb622cdc14b0b35 0xfb43ec46018a5e 0xe544a1460f8f6a 0x188602488c68c27) (w 0x28ea315c30311c1 0xd4344462d8386 0x5b40b487a0806b 0x5b62e9858c82d3))) (q (q (w 0x55e0a2877102ad 0xd9a318c8c51095 0x574384436781b6 0x163e2c7859b0dda) (w 0x166e14481f10d15 0xbda31fc28705d1 0x6522cdc2f90b36 0x2d7c40d804901da)) (q (w 0x3bc07681988c97 0x10140bb84d48333 0x1f8c0ac87428c9b 0x19f4364839a82b3) (w 0x1956562873c8737 0x2d7a32dc919004d 0x238a024c81b0092 0x295c16482cb0502))))) (q (q (q (q (w 0xe5428b465f8386 0x199619d884a8cc7 0x16e2339c23f1095 0x36c43f45b98906) (w 0x1a1e02e812e8cef 0x612347c3110b9d 0x612349c2cb048a 0xcf2350c24504a6)) (q (w 0x1a4e19f8b970d26 0x1ab61f384790981 0x16c357cbc1025d 0x1400580c48d97) (w 0x73e0e7822a8dbf 0x4fa370c547148d 0x1132371c0e902de 0x75c14f444d8916))) (q (q (w 0x73e0e78514853f 0x2e4064809b0255 0x2e6005899e8137 0xcea245c0fb08dd) (w 0x29417d45158562 0x53c37a46e5851a 0x1bc645c845c8dd3 0x178402c80670cc9)) (q (w 0x1bd615785da8ccb 0x15cc2bb81e11665 0xe543fb46e18dc2 0xee61dc83a28def) (w 0x1bf6006800914b5 0x134a167c4f7059d 0x141227bc17707fe 0x5f426846ff82a2)))) (q (q (q (w 0x19345df47038946 0x151c4f5464d82ee 0x1c4e1f283ce8e0f 0x20320fbc0f703ed) (w 0x19321dbc525076e 0x27d44bb464d8962 0x1c7e25784608e33 0x1f9424d85d312e5)) (q (w 0x1c8626e84ad095e 0x2b3a391c0ed1461 0x1c962f08b150c52 0x1ca62f08a790481) (w 0x1eea39cc151126d 0x4aa39dc28f16ca 0x5fc444473f887e 0xaac2c6475b8946))) (q (q (w 0xb845ab42ab856a 0xad414e8346856b 0xa760d7831316a6 0x1d541c585b10b89) (w 0x17165a68aa5068f 0x1a1a3b0c17f07c1 0x60436686eb017a 0x57c37c4767828a)) (q (w 0x12a3b4c0330e2e 0x1da43e1876d8962 0x1de40198af70e6a 0x9d410687548067) (w 0x1de40a280331606 0xcc4e5879c8067 0x1b8c52f87788ed3 0xcc00c84b10826)))))) (q (q (q (q (q (w 0x1e740ea87690e2e 0x3a40ea46e38066 0xcc3ce80190dc6 0x1e7429b87690e2e) (w 0x2ca43e140338066 0x1db43bc41d58066 0x1e740ea814f0e6a 0xcc36d86f902ce)) (q (w 0x75618f891a8067 0x9f229bc50d1585 0x106a13ec1a70356 0x164421480ad08d2) (w 0xbde1448a0505ee 0x1b8e11382231489 0x197638f84b10cb9 0x116a3b4c3f70981))) (q (q (w 0x714082477d88fa 0x126c28583fc8f0b 0x14ec35b450b893e 0x1ade5d48a9511be) (w 0xa242cd89490b19 0x17d22cdc293034e 0x19822fac30909ba 0x2582221c443088a)) (q (w 0x1e461a5834903be 0x1df23c9c4490985 0xa9c473477d81b6 0x3240e980150426) (w 0x4bc06583410136 0x26e26e887c802b 0x149a0a5c14b0d65 0x5419e42138ac2)))) (q (q (q (w 0xa9e4dd8492802b 0x2c02115c2510455 0xa72249c5e11676 0xc5443c429d85be) (w 0x17845a9825d03e2 0x1c4e38984d28ac3 0x2c07e86bd11b1 0x1e5621581248d7b)) (q (w 0x1e965dd81e110bd 0x247a3d3c1730709 0x98434547a98646 0x1ede53787a084c3) (w 0x189a109c1ff0425 0x187214ec29d036e 0x229c05387590006 0x18762b58987058a))) (q (q (w 0x187418981bd0c4d 0x15ac161883f053a 0x20e3558082853b 0x6a40d784ef09d2) (w 0x15ac14e883f0fde 0x6b404187ee8353 0xb8416f84e909de 0xd0c17a40838352)) (q (w 0xb7c2b084930a66 0xc250429d85c2 0xe17082df0fbe 0x1e4409a802f0c81) (w 0xbd417082df12de 0x20c14e8003062a 0xa7442581a90ad6 0xe2b581a90106))))) (q (q (q (q (w 0x17645d482ad1659 0x20e5768626805f 0x2dc09b812f1145 0x18f444c8897026b) (w 0x16428084f90b06 0x187c35a87290b8e 0x12fc34486810386 0x20c16585930bc2)) (q (w 0x55c44b83648107 0x16945748083028a 0x17642ee8475005e 0x7a2017c89f056a) (w 0x20e13181b705c2 0x178454083430c4d 0xbc0418b8482af 0xc9c0418156805f))) (q (q (w 0x2db20abc4ed0656 0x9a404b80111552 0x1784540824504d6 0x6a61438216812f) (w 0x98e0e182df0586 0xad429684ed012e 0xbc034802f02ae 0x1d0c35187da805f)) (q (w 0x12a204bc4b70966 0x25c3a184b9022e 0x70c39441578f9e 0x187c0ab813904d7) (w 0x1e5c3f784bf0d12 0x1c1444b81450006 0x6ac574802f08ea 0x55e19580690bba)))) (q (q (q (w 0x2dc09b812b0e85 0x1a2430f8a57028a 0x9a43fe86e70ed2 0xb7c50f81451156) (w 0xbc15a8b33085e 0x20c500413782ae 0xc9e2708b2c853b 0x2ccc16f813708ea)) (q (w 0xbc0ab829d056a 0x1d0c4ae8726826f 0x1e5c09b80e301b6 0xa7415a8b3305be) (w 0xd0e01781570006 0xd5624c88f306a9 0xd5439380d5026d 0xd0c3ed84b50e86))) (q (q (w 0x91413487fd0dce 0xb7c50f81451156 0xa7415a8b33085e 0xc017879702ae) (w 0x45c4108a74805f 0x5343e7870511e6 0x4de3ed84b50e86 0xf8457383291665)) (q (w 0x17405e8298829b 0x1b9c38288f307de 0x1c9c0a6814502f6 0x1d0c3de87cf026e) (w 0x4de3ed84b50966 0x1f3c5748933012d 0x1d0c07185c10f7a 0x5ec0b886e70e0a))))))) (q (q (q (q (q (q (w 0x4dc23d814d028a 0xbc40280030f2e 0x10742c08282812f 0x11ec20389c9013e) (w 0x2ba453a80350612 0x36c40283090576 0xd600187970e4e 0x1c9c01a815f0e09)) (q (w 0x1e5c4028137012e 0x267201ac02f0006 0x9a40398771156a 0x5142f083ad06a6) (w 0xbb45a68100812f 0x2b9c04b83e10652 0x22ca04fc84b028a 0x18f209bc26900b2))) (q (q (w 0x212c131814d8106 0x6b40d5826a82af 0xd42d6878882bf 0xd2a0b8c0031096) (w 0x5ee12e85e11116 0x5ee0bd813902bd 0x13041f280690aed 0x2af442388070cfa)) (q (w 0x2c42135c25d0bc2 0x20443e6870103d6 0x40405d823d09b2 0x12fc1c884510386) (w 0x22e4480867d12fa 0x17844238617100e 0x9ac10b825d0106 0xd40bd815f00b2)))) (q (q (q (w 0xd42d68735005e 0x5c401782d502f6 0x212c017809f02ae 0xa9c238409f8006) (w 0x1464588839106c2 0x136406789210b0e 0x4d4314812d0592 0x12cc45187d10f92)) (q (w 0x6b422f81390bc2 0x8f40fa81eb00d2 0x187c36485e10386 0x51425f86890cfa) (w 0x23cc10d834b00b2 0x85c0e1815f047a 0x2ee12e85e10b5a 0x25e0a28329012d))) (q (q (w 0xc01780bb0069 0x4d6259845e8177 0x2c4016860b0199 0x130c092889d0d12) (w 0x19ec1f780cf110e 0x1be40f38489090a 0x22443e287530f5e 0x21400988a31142)) (q (w 0x18bc21a81350f66 0xd2c47981390b5a 0x7a410d821d0596 0x70c3948aef047a) (w 0x9740d681ab0bc2 0x27c05d8475012e 0x8a4001802f006a 0xe442dc40038c82))))) (q (q (q (q (w 0x1784293852503d6 0x98c001814c8027 0xc099884a8007 0xb64b982168007) (w 0x201c06b873f1351 0x193c3a1802f90f6 0x108c4ed40358b5a 0x44434782a5048e)) (q (w 0x58c30686bf1096 0x1fb43b280d7005e 0x16c42da87430f02 0x91416584830b5a) (w 0x11ac188833f03a2 0xbe2d680350f56 0xc7c32582e9004d 0x85c01785ad0e4e))) (q (q (w 0x16d43c081a50356 0x201c49b40358b5a 0x237c382864f019e 0xcec12283410e86) (w 0x70c4ec82410596 0x2ba04bc4e90aca 0x24e4518842910aa 0x25a04fc28f0d56)) (q (w 0x85a04bc2170b5a 0xc6c39340b189ba 0x248a05dc1bd0a66 0x1aec49280bb0dbe) (w 0x85c14785bd0b5a 0xcf44058742819b 0x276449182cb016e 0x71c0cc87268267)))) (q (q (q (w 0x3340678133026b 0x25c05885bd05fa 0x85c14785ad00b2 0x16b409a409789d2) (w 0x33610b85c9013e 0x9142918aad040d 0x1245af84dd0332 0xbf43a187271196)) (q (w 0x248c09982cb016e 0x16b406780cd13b2 0x85c2e4809f012e 0xcf44328742819b) (w 0x276449182cb016e 0x76c46f85328267 0xbf405d8132826b 0x25c066881b124a))) (q (q (w 0xd4426809f09d2 0x172422a85ad042e 0xb2201ac843005e 0xd43cb40978b06) (w 0x22bc3fb40358b5a 0x16c5c488608177 0x1c5a066c6d50e5e 0x1c2436686eb0726)) (q (w 0xd340ec89a48267 0xb7c00d83488273 0x17dc4bd8132829b 0xe5a099c22f0c6e) (w 0xde43e4415781aa 0x1a9a0afc7350db6 0x5c6001842f0996 0x5ee025871f0005)))))) (q (q (q (q (q (w 0x66601580291245 0x29a10ec023074d 0x2292131c6e50436 0x249410d8135169a) (w 0x4d615781db051e 0x9ae5af80a70329 0x2a413185231271 0x206a131c00b0dca)) (q (w 0xa3c16282c9026a 0x4d427a8186826b 0x98e14782630592 0xa0e2f1856308c1) (w 0x1fda14cc8190e71 0x12d4062429d905a 0x13b41ef42a588de 0x167420a858c854f))) (q (q (w 0xb5619189ce856b 0x10ca07ac4b501e9 0x12d4245434381ee 0xd560fc853e86a7) (w 0x45a13bc36304ed 0x3942184117828e 0xd9625887a6828f 0x28f2135c04904d5)) (q (w 0x13a405a43938aca 0x84e3718212816b 0x13da1cbc1290b95 0x155c28543a78962) (w 0xf7e0d586b6875b 0x57a1f0c0430c41 0x63c099415f8066 0x101e25b80c48267)))) (q (q (q (w 0x4b220ec5551341 0x16e02d824f101e 0x2d32211c24f0d95 0x2a7a218c321063a) (w 0xc0254433848a 0xc256804a8007 0xc0bc88a288a3 0x5fc3b3871682f3)) (q (w 0x2282235c145149a 0x85c26e85f51272 0x100c4d4840f078a 0x2244183848301ae) (w 0x185c44088b90d82 0x117c0f3805d08d6 0x6040bf845102f6 0xd6a201c00302f2))) (q (q (w 0xeba237c48108fe 0x175a108c5130422 0x5c42ee87a50656 0x14ec4b384cb099a) (w 0x2cca1d7c7c70f96 0x11ba238c2df05c2 0xe5402b898d07d6 0x1b842ee43eb81ae)) (q (w 0x17843fe859502e2 0xc5c2eb41718a22 0x14b435489951382 0x278423886a10ada) (w 0x5c41f8898f0722 0x35c526861b119e 0x5ec39386e70fb6 0x6040bf814508a2))))) (q (q (q (q (w 0x223c26685e102f2 0x12c20180030996 0x2c7426e831682e3 0xcac1a286270106) (w 0x223c2f089950bba 0x12c20180030996 0x137453082c68107 0xe2c17081bd117e)) (q (w 0x1784228817b0792 0x12c00184cb111e 0x85c20180830a86 0xb7c193840a8107) (w 0x100c0c085690106 0x20e001804b0996 0x5c404185ad075d 0x2cd2041c4030006))) (q (q (w 0x1a7c48081910422 0xfac30b898d0d1a 0x1f2423580d7072a 0x1f0436d87c50e2e) (w 0x11440bd85ad0f5e 0x5e40c0817f028a 0x20c00184030b92 0x1bc20b8c5690afa)) (q (w 0xe5430b870d087a 0x1f3c3fb80d7149a 0x1f220c8c7270fb6 0x79c18385ad0712) (w 0x6440c0845f06c2 0x6440b8814502fe 0xc0bf81790106 0x85c0bd8451028a)))) (q (q (q (w 0x20c02e81e68107 0xc0c0817902f6 0x4402e8a828107 0x5c40e1814c82e3) (w 0x12c4535884b15ce 0xc025817b0792 0x23ec1a541718106 0x29ac425817104ba)) (q (w 0x164041817b0792 0xc02584b10bc2 0x12c2f0813682e3 0x19c451413782e2) (w 0x12c40bd81371096 0xb2209bc0030096 0x119c004868b018a 0x12c2f0854d001e))) (q (q (w 0x24740018409069e 0xc3b6808304f6 0x894113801e801f 0x102413d89b7001e) (w 0x2b02007c0830006 0x7e138834b044e 0x20c1388b090695 0xe5446883c482e3)) (q (w 0x2de445141798722 0x606338861f039a 0x6041e7817908bd 0x212c2f084b1031e) (w 0x7c1f281710096 0xec4d382710696 0x4dc228800302f6 0x228a00fc00f0106))))))))) (q (q (q (q (q (q (q (q (w 0x9140d980cd0266 0x2374199834d029a 0x20c00f82ed026e 0xc02584b1031e) (w 0xb8c1a4403b801e 0x20c00f834f0076 0x2d3404f84628077 0x11441a482df013f)) (q (w 0x33600f8083069e 0xec0668313013d 0x7c041834f08a2 0x19b425887128077) (w 0x137c32384751506 0x27e06d82f10cee 0x22e425886b1158d 0xde41f286331506))) (q (q (w 0xd2c1228575109e 0xe540f7809f05fa 0x1d341b880db0cd6 0x27e0ad8b4d0452) (w 0x33618c889f0535 0x2db4066809f0ea9 0x10bc00887570bd6 0x4dc22880030076)) (q (w 0x7c176800f069e 0x18f2007c17b0106 0xd3c001800f0ec2 0x32007c01f0106) (w 0x1712006cadb160a 0x5ec1e4804b0bc2 0x2d7c10b401f88a2 0x6b418a87910077)))) (q (q (q (w 0x22a04fc083041a 0xb8413a8ae70272 0x20c106809f003e 0x14b412b401f801e) (w 0x94c30087f70ada 0x2404467863507e2 0xd840f388a10b5a 0xe5c22f86170c36)) (q (w 0x53c0f3409f8792 0x27e3b780bd013e 0x263c0f583910125 0x38c0af8b8d019b) (w 0x1f2c3c4803304a6 0x27c099c7c10db6 0x7c00780030962 0x228c10b817b08a2))) (q (q (w 0x171204fc0030962 0x5ec1e487610652 0x2b9c00185e108a2 0x137408041398106) (w 0x2b9c00f800f0432 0x27c425815b8106 0x222c199409f842e 0x9a43b88139123a)) (q (w 0x27c00f85c90bc2 0x10d42e241398106 0x11440bd83c90ec2 0x27c13a80030bc2) (w 0x10e40a6409f8106 0x4de09b8083123a 0x16a20a6c5ab0ab5 0xd9c1c7813706c6))))) (q (q (q (q (w 0x1b1c35f83910c72 0x4c29685d11256 0x120c2bf814d09ba 0x22841838b770612) (w 0x12c40bd88a308be 0x11442e4800f0006 0x27c00f81391096 0x17840064013842e)) (q (w 0x20c2178890801b 0x8c41c5409f8026 0x2d4041845104ea 0xe243fb41378006) (w 0x4dc09981e70b5a 0x228c22f8361060e 0x3c228809f1122 0x4c00184b1003e))) (q (q (w 0x55a04fc21702f6 0x79c1298149019a 0xc1c362813716ee 0x224445183611142) (w 0x12c400f800f08a2 0x85c0bd80130006 0x56c10b400f813e 0x362007c00f1096)) (q (w 0x176c57981df0716 0x1d6c1a58349113e 0x1144448832d0946 0x3c3b080130106) (w 0x10d431e40138006 0x3c3b0801304ea 0xe02580830006 0x17842cc81db012d)))) (q (q (q (w 0x4e270868a801f 0x2acc006850d0725 0x26c3698ad8803f 0x4040fa82131536) (w 0x7e26e801f001a 0x15ca025c5531019 0x14f41db857712ca 0x23bc17c40838776)) (q (w 0x49a04bc5e110fa 0x27e0848103007a 0x33637982db0f2d 0x36628686b909f1) (w 0x40e1c981e1129d 0x49e19085a70bb9 0x1ccc3da80e30f0d 0x4de00188388267))) (q (q (w 0x149209cc1f50135 0x5262f083c7077a 0x90a084c8ef0211 0x5362f085fb03e6) (w 0x216003800b0109 0x55e00182e90c4d 0x10720acc1590f55 0x285c1e740838106)) (q (w 0x33c09a415b8a26 0x167c402415f816e 0xabc1498b1e82e3 0x1e620bcc2890562) (w 0x5ee46487110622 0x4820c0c59f1595 0x99c130409f813e 0x6460b7806c831f)))))) (q (q (q (q (q (w 0x6b629282a70a55 0x13542f089af09ad 0x7ce0018778839b 0xfa42f440198032) (w 0xa5a0fac4bf0986 0x1772106c7090606 0x84644683690a8a 0x84e024820716bd)) (q (w 0x86619180270c95 0x128c38183851229 0x1e7c14c8736844b 0x2bf447882f4844f) (w 0x14a2118c31d0512 0xe443a081eb02da 0x104427282f10502 0xc0c106845b081e))) (q (q (w 0x1cbc3988a1b01b6 0x21ec32184750e12 0x29e0538b1e82db 0x1cc4397816d0c55) (w 0x1dfc388416d8e12 0x8365bb878b01ae 0x1cea129c4b11145 0xba43bc820b0092)) (q (w 0x12b40f9838b0642 0x1fda105c217016a 0x117c5cc88a11276 0x1c7c12bc0190b5a) (w 0x7cc2c7847504bb 0x12b425182530416 0x13740e6420b8962 0x1324257820b0a86)))) (q (q (q (w 0x2d41c584c70996 0x97205ac4ad042e 0x7cc2c78475095a 0x73625884a304a6) (w 0x6f420d80a91245 0x126c2568779173e 0x82e10b80b5039a 0x84c05381b70591)) (q (w 0x82c2ea8779051e 0x128c25684b1039a 0x2d610b80b5034a 0x2d605a8721042d) (w 0x127a0dbc59f0461 0x2d40d784c913ae 0x7340db8216839b 0x16f20dbc0b5095a))) (q (q (w 0x85c2cf82890b36 0x6bc0d5831d036e 0x95c23041b7816a 0x642c7847502da) (w 0x5b411386fa82db 0x228a0b6c0190b1e 0xae4165816d041a 0x167c2c6841b0146)) (q (w 0x5b4143877882db 0x178457e83ad048a 0x128c25881f3095e 0x12b405a81b7035e) (w 0x2bc3bc416d8936 0x5b415782ab0836 0x1c8405a849b095a 0x26431140af842e))))) (q (q (q (q (w 0x1b7c1408539130e 0x13ec19f8297041e 0x1f6c393830309be 0x17dc16780cd0fda) (w 0x201c32786171102 0x163c1068019126e 0xb5c16982cd0596 0x26625884ad05b6)) (q (w 0x16b4393814b0f2d 0x24dc403864f0132 0x163c256820d0032 0x210c00c85b10962) (w 0x1dbc00c40998032 0xc0c3cd40998132 0x19c33940b58e2a 0x1a4a0a5c5e100b2))) (q (q (w 0x88c0a5416d8606 0x228a0a5c38b054e 0x2660f984b10132 0xcbc2ed82b70241) (w 0x5f428487e70eae 0x4bc42586dd00b2 0x1e7c0a886ff0d0e 0x4cc071877b0006)) (q (w 0x12b425785e1019e 0x2642588019015e 0x4845b28776836f 0xac415b8349013e) (w 0x1d2204fc32f0bb6 0x4c04f87a30006 0x1424425409f911e 0x1643bb8a770dae)))) (q (q (q (w 0xc19682e48243 0x27c0a589ea839b 0x5140e6879b0242 0x1ce449b81311346) (w 0x12bc2f080bd036e 0x12c400c888f095a 0x2bc04c82170302 0x5fc0e6409f84a6)) (q (w 0xb1a090c0af0302 0x198a007c1bd001e 0x27b403487f70ee6 0x136408140698a5a) (w 0xe5428b851310b2 0xaf436f87f70412 0x1a41c581bd001e 0x14b43bc846108be))) (q (q (w 0x60444785dd0bb6 0xbba007c0190b5a 0x117c07181bd1426 0xcf41c582cb0ef2) (w 0x193c00782fd0662 0x185c40388811202 0x12c4257809f02a2 0x48442182530302)) (q (w 0x223c00c82170132 0x16b438284ad015e 0x228400c85b50032 0x14cc04a82f4801f) (w 0xbac44785410026 0x25603f877880d3 0xb0c05b82cb1335 0x6f406b88250133))))))) (q (q (q (q (q (q (w 0xc1c3bc845f051e 0x85c2c78b611146 0xc74034832305fa 0x3c18c84ad015e) (w 0x6641ba409f8962 0x4860f284fc8207 0x2092098c1bd13b2 0x1de4053c28f014e)) (q (w 0x206a0a5c4b1095a 0x52c3bc828f0e46 0x176c2cf80690a3e 0x12c4256800f042e) (w 0x52e057809f0bba 0x25e17a8583012d 0x3c25684af0296 0x85c057809f0bb6))) (q (q (w 0x192c0ef8aac8297 0x209410980a70432 0x1a40a58779051e 0x85c04f85db0b3e) (w 0x2bc25684b10bc2 0x15ac0934069801e 0x1de4057800f00d2 0x652034c96d001f)) (q (w 0x2d7c02482630cb6 0x3c19082170bc6 0x2d1c3a1409f8006 0x2be15886f4814f) (w 0x1e5c3e781170e09 0x574382414b8e4e 0x5be0b786e682ff 0x29444c41b78e4e)))) (q (q (q (w 0x1f40cb41cd8522 0x2a2405c82410412 0x23f459340b99516 0x18f414385511132) (w 0x85c54580b904ce 0x7343bc81c30aae 0x61a05cc2170ef2 0x5fc35941e589ba)) (q (w 0x216417886430c9e 0xc1c165830303ca 0x33c10b80e51326 0x642d687ab1142) (w 0x1420bfc7790006 0x193c37386b3028a 0x66c3218245049e 0xf4183830305e2))) (q (q (w 0x64c16580e70086 0xb2416281db038e 0x33c10b857d0576 0xc3d587b11142) (w 0x5fc42587790eca 0x642d688590fee 0x155c09d85e2807b 0x254383801280a3)) (q (w 0x136423a824d0e4e 0xe5459a8ac70efa 0x12c4230845f0c82 0x16b446184b7096a) (w 0x19e432386990032 0x228414082f30c92 0x2164028803d0eba 0x642d680cf0fee))))) (q (q (q (q (w 0x18fc16440138172 0x65c07c80c3038e 0x4c26e88ef012a 0x85c2ab80b902fe) (w 0x2c52009c7790006 0x1de400980f90b32 0xf65688b148027 0x1de40e384ff0052)) (q (w 0x13742ae88ef0cce 0xbca014c21703ca 0x212c0f58a410c8a 0x6b4559853f0722) (w 0x10a42a582810d16 0x2541cf8369082a 0x4c45181090052 0x6641b988a108c2))) (q (q (w 0x71c4e684ff06d6 0x157447781e50cce 0x230c10b877909ba 0x55402d4013819e) (w 0x190c420812a8053 0x1de445080d5100e 0x17f41d9804e80a3 0xa8c2f2810d0222)) (q (w 0xb740318061017e 0x1ec439c812d0256 0x1734402404f8eca 0x2ea031c52d0b2a) (w 0x162c2c9806303d6 0x7bc42c828109ba 0x185c44082f105de 0x2e5c1248247009e)))) (q (q (q (w 0x183435f833f067a 0x35401480510c9e 0xc3d582bb042e 0x228442587cf0ef2) (w 0x13e43886928053 0x1c6a028c4a51771 0x1574549406382ba 0x14ec4d6841c812b)) (q (w 0x1ba436b40b98aaa 0xe041b440bb8be2 0x2e5441940d5946e 0x280a084c0eb096a) (w 0xc5b0410d8ac6 0x5fe2b189788277 0x5e400d836300a9 0xcec20d84270856))) (q (q (w 0x9c5cf8b59096e 0x159c00183c90506 0x70408281f10102 0x2042b380270a2a) (w 0x1ce438040558382 0x44a040c7c90e7a 0x416002835d070e 0x4c448c853502ad)) (q (w 0x5fc27581b1004e 0x140018373021a 0x55e39581138bc2 0x5fc27580550361) (w 0x281c0038157021a 0x25604a821680ab 0x15602a81c706e6 0x55e38281510e85)))))) (q (q (q (q (q (w 0xfec56e8131042d 0x1541b9810d0ac6 0xf8c04a811282f3 0x1c40e3837302f2) (w 0x414287411380aa 0x159c2848a3b021a 0x1c408981c1076a 0x204a02aca0700aa)) (q (w 0x1472038c9e31012 0x9445054105800a 0x2b40548134821b 0x2a614789391462) (w 0x44e52e81c50ca5 0x2bea01ec1c70079 0x149a0bcc83510e2 0xaec3bc417582ea))) (q (q (w 0x7600e8796832f 0x39607380e50ccd 0x165a073c44908ad 0xa1c518419982ee) (w 0x76e0cb87808383 0x4020f2c1670e09 0xb240d882a9031e 0x199c0ef80c1161e)) (q (w 0x1f411b807914ce 0x1fbc0cb8781118e 0x9bc3c041018e86 0x21640f58101032e) (w 0x7c61918b5e8203 0x153a104c1570f55 0xffc112841f00a6 0x128c00784d3023e)))) (q (q (q (w 0x47e154889880a7 0x2cb417a82210285 0x82e2b281c3047a 0xba2106c8af042d) (w 0x53c343420f8552 0x8660018624829f 0x2cb40b18287031d 0x8862468b38831f)) (q (w 0xba2111c0031085 0x58c001821911be 0x8962ae844e8433 0x1342113c2811659) (w 0x83c16442318946 0x11dc23c889c841f 0x8f62778750846f 0x85a12bc591042d))) (q (q (w 0x22643bc417182e2 0x1de2052c0a50156 0x2ae3c2866707c2 0x1ec12ec8c70ef1) (w 0x1e144fe866684c3 0x85a130c2610b66 0x9861308269924a 0x29613080a50155)) (q (w 0x199a021c04304b9 0x85c055c1cd043a 0x10e3bc8043118e 0x10e02182690ef1) (w 0x30444c41cd83fe 0x1e403e8667051a 0x193c24e407d83b6 0x201c11a881b02c6))))) (q (q (q (q (w 0x4bc0218217109a 0x12b43e781591726 0x1d0c0f987ab01fa 0x85a060c05900fa) (w 0x3f406088d90832 0x652060c1cd0016 0x10c42681fd043a 0x30407ec7cf042e)) (q (w 0x22404280fc8183 0x1f4104408580fa 0x11043e7408983e6 0x187c337812f07a6) (w 0x136459a869d0d36 0x7ac11d82391522 0x1b9c03780890086 0x3043ed8395010a))) (q (q (w 0x7343fb80590f7a 0x862021c07d0e86 0x7343bc80ab0262 0x29410b82350ace) (w 0xa0a037c04300f6 0x10c1e4806f07b6 0x1c5401787b28087 0x1b6a037c7bf0f6a)) (q (w 0x1743e5884b0c5a 0x15c2ff805900ce 0xc4424187790f92 0x178444880d7005e) (w 0x1bc5b0845f001e 0x163c25784ad001e 0xbc3a24057860e 0xbe38487350e6e)))) (q (q (q (w 0x3c256858f00ae 0x12b42c7802e80af 0xa4183402f801e 0xcf412282cb02c6) (w 0x52c403864f067e 0x5ec00c858f0b5a 0x1374054800f16c2 0xa601784ad00ae)) (q (w 0x20ac406857114fd 0xd7c1b1820111ea 0xab414589730346 0x13742f08b05003e) (w 0x7e11284f30372 0x178458289550095 0x14341c5402f89ba 0x12e26e82f706aa))) (q (q (w 0x1bf2014c0290ef1 0x1be2f0826504be 0x12c418f83150051 0x12bc0fc809700f7) (w 0x17445d407d895a 0x170c3674085829e 0x59c0aa86ec8113 0xb2c59640898112)) (q (w 0xa04425864f13c6 0x261449e805b100e 0x117a02dc30500ba 0x64421805b01c6) (w 0x554421405b8006 0x79c001801900b6 0x12b400782531122 0x1de445084af08c2)))))))) (q (q (q (q (q (q (w 0x2140af898c80b7 0x137437c87c9072a 0x85c44880a9006a 0x16c0f3800305d6) (w 0x1de438f813b0112 0x12c4256800f07ca 0x16e12984ad08be 0x17600c80a90ef1)) (q (w 0x13cc1ba88e512c5 0x230c38c882b0a1e 0x102425785e10ef2 0xbba042c05b080a) (w 0x212044c0e3060a 0x197431840978162 0x14bc098815b15ba 0x1f2c3e48103072a))) (q (q (w 0x101400c87790f82 0x16c204871f09b2 0x178425784ad07ca 0x29604280970362) (w 0x192c03d831b1699 0x4c456e84fd038e 0x178400181030052 0x101420484af0962)) (q (w 0x1ee04281b100b6 0x19e422e843d0799 0x228434d80e30cde 0x1ec4178613072a) (w 0x1c7c12984d90ef2 0x294042809707ca 0x10241b084ad08be 0x16e007889100b6)))) (q (q (q (w 0x1ee4de85a10755 0x85a042c28b042d 0x162410b40978b3e 0x2ae2ce8216814b) (w 0x85a060c415042d 0xa4410b40d7882e 0x40e101821681fb 0x85a098c923042d)) (q (w 0x26f410b414b84ee 0x55640e8216829f 0x85a0adc993042d 0x10a410b415f8d86) (w 0x6c6248821682cf 0x85a0dcc9c1042d 0x10b410b41cd943a 0x7e61c7821683b7))) (q (q (w 0x85a0ffca87042d 0x47410b42019686 0x9e0138216823b 0x85a101cb9f042d) (w 0x28c410b42198d8a 0x8e622c8216846b 0x85a049c093042d 0x22fc10b423b8afa)) (q (w 0x97e25e821684bb 0x85a0c3c187042d 0x12410b4261874a 0x99632582168093) (w 0x85a137c73b042d 0x166c10b409b8136 0x72e0e5821684e3 0x85a09ac135042d))))) (q (q (q (q (w 0x98c10b426b84d6 0x9d615a821684c7 0x85a10ec21d042d 0x60410b41398272) (w 0x84e10982168303 0x85a028c051042d 0x70410b41f183e2 0x35606a82168383)) (q (w 0x85a054c0a9042d 0x63c10b4277961e 0x8961128216831f 0x85a00fc01f042d) (w 0x12c10b402f805e 0xa601482168097 0x85a03ec07d042d 0x1ec10b405d80ba))) (q (q (w 0xac411e82c280f7 0x168a0d5c1ab034e 0x6bc2ee85db0a8a 0x85e0b5886c835f) (w 0x28213dc3ed12a1 0x2512050c3690786 0x362140c5050892 0x26e44da40d98aae)) (q (w 0x1c9c06d87da850f 0x18e0b5806281b7 0x21b40318b130f41 0xa2610e889280c7) (w 0x1144498a8d04d1 0x95a022c2890e9e 0xa1c1b440a38146 0x2c41cf853b0362)))) (q (q (q (w 0x5ec48987ac8363 0x204c071876284af 0xa2625388a0850f 0x5ee12b817b0f05) (w 0x2a1212bc8150f55 0x230c1b4428b88ca 0xa3e4618494851b 0x220a7c8c3029d)) (q (w 0x230c0e640099186 0xa4646183fe839b 0x2a02149c8c307f9 0x230c01b42979186) (w 0xa664618532806f 0xcea070c8c301c1 0x230c332429b9186 0xa9e46185ba8547))) (q (q (w 0x1932155c8c3068d 0x230c1d342b59186 0x7de46181f6856f 0x9c215cc8c312c1) (w 0x230c23342719186 0x8464618210857b 0x352041c8c30105 0x230c02940d59186)) (q (w 0x12e461804a80a7 0x1ea037c8c300dd 0x230c0c7407b9186 0x28646180a0831f) (w 0x226a0d8c8c30361 0x16b43d742cd801e 0x2aec17442cf8f62 0x50e0a1820085bb)))))) (q (q (q (q (q (w 0x187c1a08433025d 0x1f414a42018cb2 0x23aa03ec2ad047a 0xd8c0e683a30096) (w 0x8d403e802d06be 0x2c42ae855f0bc6 0x7140e3815503ba 0x1e0028007012a)) (q (w 0x157405885df0391 0x7c11a407d800e 0x236c017401f8162 0x34119808502ce) (w 0x7c005813910fa 0x1f402d84af001e 0x774058855d0392 0x36003809502aa))) (q (q (w 0x3f40c380a30249 0x14840ca81490fae 0x23ac43e83a30772 0xa2c3ca401f8152) (w 0x2c84092402f954e 0x1f40af85a880fb 0x14fc0ba802f014a 0x6b415e8041009a)) (q (w 0x7c00588ef0382 0x12c4257800f0052 0x5540ee80b10aba 0x340e18003000e) (w 0x133a003c96d012a 0x106c0a7800f0ba6 0xdfc1d1802d0016 0x24c106828d06de)))) (q (q (q (w 0x2c42ae83bb01aa 0xe8408e400d800e 0x2c54287802b0326 0x2c42ae8553034a) (w 0x7c1fc8970803f 0x354049820d01ae 0xd7c003855d0776 0xbe058800d02be)) (q (w 0x14fc1fc81bf06e9 0x15741dd80d5041a 0x340af835f000e 0x7c017807b0162) (w 0x15741dd8093041a 0x2c4006835f000e 0x8fc0d28acc803f 0xf641fc855316ce))) (q (q (w 0x7c00580fd0746 0xeec06a8093041a 0x59c1af80070aba 0x1a4058800d02be) (w 0xdbc1ce828c801b 0xbe569814e803f 0x157400f880d06ba 0x6e403480070162)) (q (w 0x12bc1ea84ce803f 0xd8c0ed815f101a 0x2c42ae81b9003e 0x904475401f800e) (w 0x297401585710096 0x133c1ba811d000a 0xfe41af80070aba 0x1484034836303f2))))) (q (q (q (q (w 0x76c0af800d003e 0x16c2f1402b8162 0x1a015c55d0056 0xbe0158069005e) (w 0x8d4054800b0409 0x764119823d13be 0xe0c0fc8293005a 0x2c42ae835d139a)) (q (w 0x87c2908069000e 0x1e015800d003e 0x157400388b1005d 0x644083874e800f) (w 0xa9c2bb400b828e 0x7e2d68018801b 0x54404c402b8f56 0x1d3c37781930e8e))) (q (q (w 0x3bc07680cf0c76 0xb62b5800301d2 0x4ec45182bf03cd 0x212c098808d016e) (w 0x50c0dd81df03c6 0xb410e80270012 0x45408c831b063e 0x3a401d81f105fa)) (q (w 0xb640c812c8013 0x21bc08880c7097d 0x36c18184fb0c22 0xbe39380030f56) (w 0x1aca01dc8830255 0x1b2459a404182ba 0x2bc0568a848097 0x25c0d482c5021e)))) (q (q (q (w 0x1ee05c86a680d3 0x99418d831f0555 0x1a5c080825880fb 0x642d685f90576) (w 0x8540e885cf09ce 0x11ec33f86c10ba2 0x1a2432c833d067e 0x216450813b042e)) (q (w 0x4ec04283051141 0x84c10e88a8810b 0x914183891904ca 0x60c13782cb0682) (w 0xc17e83110092 0xf041b0404988aa 0x33c0458a8f09e2 0x8e434982cb048a))) (q (q (w 0x2a4024833d067e 0x19fc32c80850ad6 0x172422a85e10d12 0x180c09d821708f6) (w 0x11ec25d813b042e 0x1942f7819c8093 0x37c51680150602 0x4ec349812f01ba)) (w 0x1c2c38780bd12a6 0x1154200871d0e22 0x182c30f86590032 0x21616784c30d12))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459641490674747247342876098591),(1,1581239),(3,15772426458),(4,842273747042017435),(5,67102467362582377184501824),(6,8892402629995918655633),(7,16980386015),(8,810742502202146832),(9,15771852920),(10,239478555724302879372056982676053456799775627191435274),(12,1523798),(13,103916131229862),(14,4746544413541805826861177466486810),(15,1523833),(19,102816686727303),(20,1013432524591055004),(21,12886425664),(22,19647110820264355939172366),(23,296756633209889236543455203638026761928729),(25,704545),(26,58034269075629479643529248),(27,9335137998562219237521),(28,32340979549718945017839630),(29,18136064199188913963876374),(30,8855509136348995043463),(32,11806208973589243469849),(33,102816082419832),(34,7084391984855759577152),(36,70730388519540140117074011),(37,15237492543926395592746),(39,13024225536897521778720),(40,139102516641949),(41,626470204061668936626499461265),(42,113812004331655),(43,8634089659020661211292),(45,15101321425),(46,15168389206),(49,123158188490785),(52,9335034386633261801622),(54,8191178615430451437703),(55,8228058602125911007374),(56,309512515282083774287235506198),(58,1080969473349263407),(61,76473450479738995181469877),(62,8043622689884272304262),(63,132506319249577),(64,10552591539343200886810),(65,626470506440742849764356898996),(66,20372121255094701752946350372986369816015201861657),(68,94905288935630121780789279),(69,102816686727334),(71,68009751919520915536306312),(77,8670974137220986126474),(78,986376289995858059),(79,1139534413333717165),(80,4503239689708736480843299328073882),(83,86867391995934),(84,124259445203127),(85,16980549845),(87,139102986379445),(88,1925347),(89,86441553765684210439553055),(90,7600923335263932358715),(93,105562780213279),(96,14698586323),(102,102258943934521),(108,132506990690473),(109,981870488727281691),(112,1135006073687965810),(114,716158662817661048),(115,240188176272914189469111025689),(122,986388934446801043),(124,828762947421618314),(126,12282388627),(127,132504641470609),(129,1058448729051447435),(130,8634008573885799587975),(131,999886538987937931),(132,986376289995956359),(134,279805884528870633537433624608),(135,16376283314),(137,1080994767620661383),(139,10551929455767118389273),(143,833266548525621398),(144,1071965575381852326),(145,8191183131674529751178),(147,1139531664554606765),(152,102816619479190),(153,8043708259925788049435),(154,102816619380886),(155,824257699802054806),(157,1499200),(163,8191178614880561422481),(165,1139542662825386197),(166,70730388533078430749868174),(171,86869472190497),(172,1008911880251441185),(173,101167351980179),(176,85771571175457),(177,101167352119471),(178,4612122915974116999197),(180,123158188392481),(182,96720817586443807652839453),(183,725166961718132752),(184,134702322122872),(188,279803768576604373966018437152),(189,1135012671697158205),(191,124258706972807),(192,139102986346653),(193,103366643867802),(194,101167352119342),(199,132503500677295),(200,8191178614880561406087),(203,55),(204,8302034728504513478801),(205,155186539079191546771280519075977541050402),(207,92918531571846),(208,95117554827398),(209,99515601338502),(212,12282405043),(213,134702456807590),(214,8781708649256550039720),(215,9335137989766931775669),(216,1139543212849717467),(218,71939720181063231424790694),(219,725166959234351120),(224,1017933374835564690),(229,126037084298715317290639386),(231,50180385222982426264936842372453842978),(234,851283145185796182),(242,65975060013073),(243,1179664),(244,8228076619823022727334),(246,11142189231282564972561),(249,193),(250,8276094665860160089353458796740640),(251,9334894775043940933771),(255,138553633218738),(256,8782872670736502354517274006904854),(257,134154512982199),(259,1053937981860438154),(260,105563720450081),(261,8375664083211715469482),(262,15839617194),(263,7084382990852120952982),(264,9335137985368885264541),(265,8633923006042635354284),(268,139103992996021),(270,102816619290759),(272,1139534415481356442),(273,12281634880),(274,129206442049670),(275,101167352111155),(277,11142342363015744405542),(280,9335065933273478987933),(282,124259445129362),(283,117269494288334069109948482),(285,115),(293,98967590600843),(294,1135026960918650973),(297,15101321246),(298,123616834470152191827386402),(299,708167596012793995236951728150),(302,8670974130622372847750),(303,124259512279187),(304,8634076146574324048078),(305,131404190376083),(306,846779546565058694),(308,102816619511962),(309,846779546565009542),(312,9003006506854553919663),(314,139102919499954),(315,100616455315603),(317,34155733468823776722993184),(318,1080969475833340078),(319,12482977850),(320,240186664709775253519741476889),(321,1818702),(322,128650981490777),(323,27506087995559712257204246),(324,94909310753740082540675098),(326,14228750536),(327,139103053766856),(328,123709286916241),(331,8781460923787441963176),(332,98967590625448),(333,71937986182618902122774670),(334,128649974521913),(335,36271648728984866989113378),(337,552177781629452632989154664463),(338,66499000662520686651261062),(341,119858848432296),(345,1053937981860438159),(346,1139534415279677585),(347,1013430876665798801),(348,98967926169768),(350,98967590600871),(358,16980385967),(359,67),(360,1000285777286411089550051131417),(362,1139531114798792861),(364,109411771653779054783848495),(366,71939720208090327418306735),(371,2974017),(387,1277980),(390,102816686727337),(391,1115127105272613118710286232465629873531076614),(402,1957934),(411,1818670),(417,842260551895662620),(424,76169411027718040785748122),(425,990912328102273183),(427,2398328957001978265617),(428,12987070831177367224352),(429,14942313105852063088706),(432,1966192),(434,1013430875927601309),(438,6936818046012461826182),(450,1013431976714641568),(460,1621361843598065704),(461,106697038655912803757285450),(468,14206428078128464511811598),(472,1013406134097330321),(485,1080949679992872993),(488,1013430877135912987),(491,122408351372412926619615298),(494,3579078226246335963158),(495,9335137971623983227054),(505,824252750724522122),(515,1004416526491730054),(521,1013397337668722827),(529,19646778751849431402987537),(530,119861331779735),(536,1139535512979595432),(545,123314123386405015691821122),(547,19647258394225192691089440),(550,36574175444396339576037408),(555,29319845736440270149992480),(559,1785946),(560,1687630),(566,16443482301),(587,864791743568101510),(610,29319845682389375690997777),(621,1058442130840871051),(641,10551893420373096783894),(642,86441406191725022686732313),(653,11585361481450796834863),(667,132505111232681),(676,264946673867810079443064709137),(684,837755296960430113),(693,12550856883),(698,264946674421302480245042307086),(700,981870486714064929),(701,279803768576604364068803043350),(706,986391685037965471),(711,105563720744993),(727,11806461196059701379097),(731,1837534626315943990),(735,67705232969259177191153689),(754,14351864145614343323654),(755,23878683284360327426474001),(758,14315123789751604543522),(761,15089887040847405711394),(765,71939720181062681064751242),(768,896306371543924372040243961903),(770,111225344855148633803726895),(772,3449113),(773,3547417),(775,8855419053355559501905),(778,1860004240370614286),(783,3547423),(794,3481903),(796,3547439),(798,12081004712),(800,1835104),(801,3383611),(810,8634058098081557733406),(812,3547457),(815,453138950417373309717425946650),(816,15052993570294320398402),(819,80273610948728),(820,3383631),(826,2842945),(834,792357796324418850233786949664),(835,10551893412126692392977),(841,11806740428032691372064),(842,32644945066125572801159182),(843,29319845736439718850330655),(854,12986944727088460570656),(855,14508844018487257410486286),(861,8633918497494601515146),(862,70730351788226114403811475),(868,3383659),(872,24181431311140196295327758),(879,10604437643),(891,1053908289609916491),(899,1139543211641249949),(914,8855455091505742864550),(917,1818831),(918,12215107614),(940,1008886590141939808),(942,1974494),(949,100954161383896490955063366),(951,712728),(956,182),(958,12765583798203610259485),(969,12986944724889504055321),(980,1139513522008613021),(987,8265006121920630620221),(1006,1135030266030686301),(1027,3383583),(1032,131956428636249),(1033,10551947470165694996502),(1039,3383599),(1041,37782510941182860168790047),(1042,100617260703894),(1047,15704342615),(1049,986376289995956366),(1050,11806425149669892284448),(1051,8855419025868775497821),(1057,12885614656),(1059,10551947470165694996494),(1060,86441775180659589822799886),(1061,1425454),(1062,1491031),(1068,1053944579064004651),(1069,19647258443765338347929626),(1070,10552217703737335218207),(1073,9335137991416534663313),(1075,19647258394216945615552526),(1078,24),(1079,3514721),(1085,3383643),(1088,3416379),(1096,2064508),(1100,100617260753046),(1101,1818799),(1104,1523770),(1105,1294366),(1115,29319698112943135964528654),(1125,19647110820264355939139598),(1127,3481969),(1131,1634842402890383392),(1132,70730351788228314701971594),(1135,102816753819802),(1146,1071985919098216587),(1151,1022417731935420554),(1158,1134992876058189917),(1164,12886417581),(1174,12987016787981636993041),(1184,1022417731398590602),(1192,29319698112943136233275424),(1193,29319698112917294823981078),(1206,1925342),(1227,13023964301730452537376),(1229,19647258430245742634549270),(1241,11806353092076122865689),(1256,4464548965583463874585),(1257,29319845686869884500394006),(1266,11806479192865622065184),(1268,842273747780214938),(1270,1139539913106366621),(1283,1794255),(1287,8191178615430451511443),(1302,11806208973589042167833),(1303,122105197422654854925770786),(1322,71939720181062681064857742),(1323,101167352111254),(1324,6567734513308464062525),(1342,986391134678106271),(1346,121510666330258),(1350,7084391984856363483200),(1352,1071980969953902726),(1356,8191178618729053544595),(1367,1004399485672153223),(1371,12987016787981905813536),(1373,8781704123665549222057),(1380,3732416480631746550397719739105311),(1393,15033114711),(1396,1835097),(1405,12987016787981637378080),(1413,101167351849095),(1427,71937838563618769689755786),(1430,101167352135855),(1433,98967590600824),(1434,13355924648408021327914),(1450,981870489063325789),(1452,15101190319),(1456,1572928),(1461,8781668105863512268934),(1462,98967590600728),(1476,102265185058839),(1483,11806425149670160719904),(1484,5838725143),(1492,139104060121269),(1496,122606217510990),(1506,1085496715094909101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541169 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x45c396816d0275 0x54185830e811b 0x1a4c06880d300ca 0x1dd44a9812f0276) (w 0x1e3c397874b1712 0x182c32c8085011a 0x187c25a80190b6a 0x19616784c30d12)) (q (w 0x9da03dc07b0105 0xf2c25f40838386 0x2163f08811106e 0x1982046c2cf06b5) (w 0xb3c2f24093859e 0x25e167819a812b 0x5204cc2cf07ad 0xb3c2214015859e))) (q (q (w 0x29616781f48147 0x60a05cc2cf046d 0x2413440c785fa 0x3460ea80188013) (w 0x662069c00f0709 0x12c401440d58962 0x2e001800a8053 0x125a06bc1530501)) (q (w 0x159408940dd8006 0x3be12781ec81db 0x82c0fe83f31131 0x15ac013836c8203) (w 0xe640468690804f 0x15bc2b681d70a62 0x8c1078b0a8223 0x44e0d280030042)))) (q (q (q (w 0xaa408981210555 0x940108b0b0592 0x8625685e10046 0x55a011c2230031) (w 0x9600c84b10b5a 0x1c01d85fb10b1 0x1401285ad1732 0x8400c84ad0bc2)) (q (w 0xc1412980e3038e 0x228400780231122 0x1462010c4ad08be 0x4ac04087330caa) (w 0xd0432788070d92 0x9c421284d7028a 0x27a40d580cf021e 0x2abc14d82450036))) (q (q (w 0x12bc02d84b10bc2 0x1c10e856b0276 0x22c1658131016e 0x12b405484d9038e) (w 0xa4010800903d6 0x246410340238006 0xa400380090046 0x1400181c70116)) (q (w 0x134a010c021095a 0x2c40ff4023895a 0xee4658b60804b 0x2bec150837d053d) (w 0x193c33e833f0682 0x20608f8a5680b7 0x612089c26d0dcd 0xa5a08ac245145e))))) (q (q (q (q (w 0x4208bc5e10a6e 0x4608b826d04ce 0x43e15882a9021d 0x90412181df0571) (w 0x67c0ae8b6c822f 0x92a08cc1a30342 0x24a08ec331065e 0x154082411f8be6)) (q (w 0x7640f084fc820b 0x9cc13c82aa8243 0x4ae0018034824b 0x2c4327804b0509) (w 0xb6c0f582fd067a 0xa43ce800904ca 0x1ecc001802109b2 0x1f3c00c87c100ba))) (q (q (w 0x2ba425784ad0ef2 0x1c37b82868053 0x12c4053827f086e 0x12b43ed84af0f7a) (w 0x12c4095413995d2 0x112c3ed800f100a 0x4e442682eb095a 0xa422580a7017a)) (q (w 0xa64368ae90962 0x824053c0031099 0xcc2258ae90962 0x1dbc019412b8052) (w 0x52014c12b0052 0x37c32c861f0c16 0x563c989530d12 0xba206fc32304c9)))) (q (q (q (w 0x4d441282c500d2 0x37c38b83dd016e 0x15405880490fa2 0xc01484b90e6a) (w 0x642b587c100ba 0xbf41cd40698476 0x1c5c23e89d1097e 0x1f243e883950f52)) (q (w 0x1f3c01480b10092 0x642b580030f3a 0x1743e080691762 0x3f420340698476) (w 0x18f40de82c70586 0x60405889ed02fe 0xce418081ce8257 0x2284425828910b2))) (q (q (w 0x31209cc7650fda 0x41452b8b2d01fa 0xaec165812b0272 0xdec0e9811e818b) (w 0x266c06583410602 0x18d43278a2d018a 0x11e423b88810c12 0x1c9c4a9889108ea)) (q (w 0x185c30c861b100e 0xf7407188230d2e 0x2d843f6876504ae 0xa42d6845f1142) (w 0x1a405e84b90006 0x224406f8726818b 0x16b422f803507ba 0x31402a82eb0006)))))) (q (q (q (q (q (w 0xa425c88a3017a 0x7ec106405580d2 0x89412e82bd0a86 0xcfa062c0050432) (w 0x17cc51780df8602 0xfa423b8093011a 0x19f43c984bf0d5a 0x24e16982d70c9e)) (q (w 0x4f411a82c11521 0x1b9c0db84d900d6 0x207c36480ef166a 0x178442588590126) (w 0x1fdc3b287ed096e 0x3e4002872701ca 0x482035c2cb02b6 0x53414c827b06d6))) (q (q (w 0x1e412187fd0352 0x70c0c78163165a 0x1e60ad80f90bc2 0x1ac049887b0ef9) (w 0x1fdc1ca80791096 0x1ae16587650fda 0xbc262816f0279 0x934160884b0722)) (q (w 0x70411a81c3035a 0x23d4112825d018a 0x1403580b10026 0x1784165815b01f2) (w 0x228425b846108be 0x3f409b40138b5a 0xfcc01e825d0cce 0x31410c807b0136)))) (q (q (q (w 0xbe25b85e10162 0x2ccc0878a850301 0x20c03c89191576 0xf600180290bc2) (w 0x1ab408a84210119 0x28b41a080c9097e 0x1ae32786070cfa 0xb64373852d006d)) (q (w 0x1ac40f86c901de 0x1fb4028821106ee 0x136402540378eca 0x4744d98b6b0c9e) (w 0x3e400285e105fa 0x1ff425b815b006e 0xdec046403782f2 0x12fc3568a2f0842))) (q (q (w 0xd0406480cb0f26 0x193c303867d145a 0x2ea406c82e88097 0xb6459a852d09b2) (w 0x1ff401b804b0d92 0xf4425885902f2 0x1d943f680030052 0x10201bc7f7072a)) (q (w 0x14da020c77d0cea 0x1c1c3738b33024a 0x11d41f283ef0302 0x5e407389510ffa) (w 0xdc425843f0882 0xe540208727007a 0x117c2d6802f0fee 0x4c45084b708c2))))) (q (q (q (q (w 0x1a402a800316c2 0x265c1ac402f8052 0x2d84009802f100a 0xa42d6845f1142) (w 0x4e02a80690006 0x2ac29681250019 0x80c3b5851302e2 0x103c21e86690d92)) (q (w 0x131422b867d0dce 0x1ea4393847d097e 0x12442583951122 0x118405881010fee) (w 0xa42f085ad08be 0x2a426c856b096e 0x8ec03480550026 0x15ec076884a801b))) (q (q (w 0x6c412f87fd0cce 0x1ef42f080b1018a 0x2f425a87430966 0x4e3e784b50e86) (w 0x540da83ef0225 0x70c0c782cb1232 0x1eac3b287ed0bc2 0xa405e87970006)) (q (w 0x6c0d7402f8f9e 0x3fc2a3863d051e 0x6cc12285770a6e 0xea435783e50dce) (w 0x216403380d70846 0x1eac2f0802f1096 0x12cc3de80130006 0xa425a8743017a)))) (q (q (q (w 0x16403740378f9e 0x4bc0c081630dce 0x187c24c82cb0d0e 0x1a244258065002a) (w 0x1ff457d857b07da 0x1d943f68029006e 0x12cc3de80030f56 0x3425a8743017a)) (q (w 0x9200ac7970f9e 0x2f140c780e10352 0x292012c0b100fe 0x193c33e8a2d0be6) (w 0x219c40382470492 0xc1405e80670a0a 0x2c40128724806f 0x13c57d40258386))) (q (q (w 0x212c012802f0ffa 0x544488305006e 0x1fb411d80290f2e 0x1ef400187ab0eca) (w 0x3425a87430966 0x6ac13840158f9e 0x2cb414d82af015e 0x15ac2f080430386)) (q (w 0x219c16889b2804b 0x49c17e8212805f 0x11d4243808d005e 0xfa4327867d097e) (w 0x141406b880707ce 0x1c9c012884b00ce 0x1d943f6801305aa 0x12cc3de80030f56))))))) (q (q (q (q (q (q (w 0x1f3c25a8743017a 0x11a408740138ad6 0x70c596829b11be 0x962b585e10086) (w 0x26407880c7005d 0x193c33e84bf121a 0x141406b880707d2 0x2244012884b00ce)) (q (w 0x1d0c05e80150026 0x1fb43b287ab0f7a 0x12cc00180290f9e 0x42009c00d096a) (w 0xfbc23a8361015e 0x130c25f8afb07ca 0x2dc48c82010d12 0x17840e18899165a))) (q (q (w 0xa32008c0030052 0x1b6c122886301fe 0x563ce83570076 0xb1441283df026d) (w 0x5e41b08015016e 0x9d4008884b00ce 0x1cd4001879d0052 0x15ac25987b3096a)) (q (w 0xa8c30a40118032 0x16bc0de830d0c9e 0x29644f480b701a2 0x1c5c07881350306) (w 0xa4008889102ca 0x12cc3d984b50e6a 0xc3ce82db001a 0x16b400c856b0026)))) (q (q (q (w 0x1902006c6410026 0x1de4006813b02d6 0x342568006801b 0xbf446b8b348023) (w 0x2413284d903d6 0x1e7416d805d00ae 0x1ecc3e480030042 0x1de43e780190f82)) (q (w 0x12bc25884ad0066 0x3400885b10013 0x9140e181e88027 0xc140008ac91096) (w 0x1e5c186807c802b 0x20143fb87db002a 0x1c401a40158f02 0x1e0401080150596))) (q (q (w 0x3c40284ad0fb6 0x1d0c05e84af0f7a 0x16d425880570f56 0x2425880130412) (w 0x24053800d0022 0x242d6800d0022 0x26436800d0022 0x22da006c11714ad)) (q (w 0x32007c43b0882 0x1d72006c1c30102 0x2dc32f40118012 0x22416582268027) (w 0x204c30b888100e2 0x4e07183050026 0x14a00ac00912d9 0x86004817d12da))))) (q (q (q (q (w 0x164403885d0019 0x38c1a0802d0c9e 0x295c04082dc804b 0xd82014c84b0aca) (w 0x2444d402d8022 0x113401ac84b005f 0x1e1c3cb878d07da 0xfb402d856e806f)) (q (w 0x95405185b68077 0x1a4c18082ff0076 0x201c23c88cf0c9e 0x204c4e989530c36) (w 0xf61f680e30576 0x164020c5650019 0xe5400086d11096 0x212a021c0e30576))) (q (q (w 0x3c02c8067001a 0x10c3fb855d0032 0x1f8c1f6803d016e 0x7c3f687650f7a) (w 0xcda006c779006e 0x1f6c3e9860f089a 0x8ec0088009001a 0xb34448400d805a)) (q (w 0x3e450800d0026 0x212c000829d1069 0xb4403864f001e 0xaec11d800d000e) (w 0x2dc02040019142 0x211c409884b00b2 0x645080010166 0x1b64007c5491095)))) (q (q (q (w 0x2d43df80211136 0x4e00482fd060a 0xbc405b81ef0051 0x193c40386431026) (w 0x4cc3dc80130d26 0x4409480010f0e 0x117c0068007005a 0x111408840018ef2)) (q (w 0x96c1fb892d004a 0x201c33e861b119e 0x17ea006c69708ee 0x1b9c03b80410dbe) (w 0x4a40e18019001a 0x363fb87ed0ac6 0x216412881cf1069 0xc0417f800d1096))) (q (q (w 0x201c31a864f0d26 0x1d943f682bb0c36 0xfd4283810c801b 0xc0417f80b90bda) (w 0x944030885b012a 0x216421d8697017e 0x5c02080191096 0x95c42480b700b2)) (q (w 0x1fb43b287e3001a 0x41b088a101c6 0x7c00a81290022 0x2d6400786e6801b) (w 0xc0c40287270042 0x2162007c2fd060a 0xbc402c80b70082 0x201c32188471026)))))) (q (q (q (q (q (w 0x1fdc00786930c9e 0xd84450801f01c6 0x4008800d000e 0x6015877908be) (w 0x3601985ad0411 0xea000c0010252 0x242f1400f8d4a 0x193c06f800e8027)) (q (w 0x2ec2048022801f 0x207c1164017828a 0x21640338251001e 0x1ef43cb87e30ffa) (w 0x4444d884b0eca 0x2400a812902b2 0x86004872a801f 0x7c0078a070001))) (q (q (w 0x62c115875e801f 0x3e007802a8047 0x94442c8b990d5d 0x11841b085ad00ce) (w 0x54017884b0032 0x8c2012c02b0022 0x123c0a280d308a6 0xf42014c0090b1e)) (q (w 0x94434a80390722 0xbc297884b00ce 0x22841b087f7060a 0x123c2d6889108c2) (w 0x98401480170066 0x3c012858f091e 0x2400a81290002 0x8401280331086)))) (q (q (q (w 0x3e0be80528003 0x2426983850819 0xc00f8780802f 0x242694003832e) (w 0x960048472803f 0x502014c009027d 0x24507402f8012 0xe60048a98806f)) (q (w 0x48a01dc00911b1 0x24083403d8012 0x10e004806c8083 0x1af2024c009028d) (w 0x24141404b8012 0x1460048190809f 0x2a029c0090141 0x8a404340098012))) (q (q (w 0x1560e1884a8017 0x212a02bc0731095 0x2c9c425405989b6 0x1761d8884a80b7) (w 0x1aea030c2290565 0x8a402540658452 0x1a6114827c8097 0x72035c2290425)) (q (w 0x354425401d8452 0x1be52a884a80db 0x228a011c18d0045 0x1c6a000c0030002) (w 0x1c60b487590082 0x20ba015c0030055 0x73c0f581ef041a 0x181415083010a5a))))) (q (q (q (q (w 0x18e44678b970046 0x1a2434184e30cb2 0x5e457d810d019a 0x65c02783ed15c6) (w 0xd401582510032 0x1802011c64106c2 0x1ce12889e505ce 0x6cc321851b0585)) (q (w 0x25c223864f0596 0x1de0f78251172e 0xd9400f836300a5 0x5cc24780eb002e) (w 0x27402180dc802f 0x2a00fc17701ea 0x42401482a5008e 0x5cc24780eb1066))) (q (q (w 0xc0c00783068017 0x1cc03b889105fa 0x117c2d687650fee 0x65c00f801908c2) (w 0x8ec45087790042 0x8c01a80010056 0x5c183400f802a 0x15d403b87db0606)) (q (w 0xfc402f87650fee 0x6423081e70b5a 0x8ec4508015001e 0x65c3bc802b04a2) (w 0x401a80230042 0x10406e400f86c2 0xc03140178092 0x40a28043002e)))) (q (q (q (w 0x1ba00cc00f0ef2 0x15402b805b00b2 0x8e192805d00da 0x400c801f000d) (w 0x6f415e40078ef2 0xdc0568919021e 0x23c06e803d0072 0x52c1488453071a)) (q (w 0x72014c043056a 0x118444880db16aa 0x15e4014817b0b5a 0x8c003802b0ab2) (w 0x10c00b8019003e 0xcc0a280210006 0x600787790002 0xac2d681e503cd))) (q (q (w 0x600780330002 0x124004816b00e1 0x10c43680630216 0x2001c169028a) (w 0x1042df40018022 0x5140b4886d0086 0x260288016800f 0x2007c0fb0001)) (q (w 0x3a4000401781ee 0x7607980008033 0x200fc2fb0001 0x40c00040238ad6) (w 0xae09880008053 0x2019ca8d0001 0x80c00040398116 0x1061a18000807b)))))))) (q (q (q (q (q (w 0x2023c3510001 0x9a4000404980ca 0x14e1a9800080a3 0x202ac1f70001) (w 0x12c00040578306 0x16621880008097 0x202dc1350001 0x1614000405d84d6)) (q (w 0x196131800080bf 0x2036c09f0001 0x2a4000406b80d6 0x1c653e800080df) (w 0x2022c0450001 0x1c0314001804e 0x94026801e800f 0x1c022401f8076))) (q (q (w 0x1e0a2802f006e 0x5c02081190065 0x33c02d4025803a 0xd4281812d016e) (w 0x13c01a8067009e 0xb2c0d98038804f 0xd41288835045e 0x186c40386350c9e)) (q (w 0x13c01a802700ce 0x2d843bc800d005a 0xfcc02d400d9146 0x9e011800f00e2) (w 0xb6320817906c1 0x2ba40de80390596 0xce01a804f00aa 0x69c03480310121)))) (q (q (q (w 0x12ac19a835d077e 0x30408d81890066 0xfc00f8053005e 0xa410d804d00c2) (w 0x1c402f8007000a 0x3401a800f004e 0x163bc802316c2 0x162003cae90059)) (q (w 0xb2c01c8001037a 0x2d8401a806f000e 0x60028779009e 0x1c6c3e987b70395) (w 0x195c4378085156e 0xb2c3ee86850ca2 0x16c16280cf0032 0x22440278023006a))) (q (q (w 0x2d843bc80050002 0x240f34007801a 0x4c27a801b008e 0x5c02881eb0bce) (w 0x30c02e894105fa 0x34000806f000e 0x1de4027802316c2 0x340018005006a)) (q (w 0x179c0f340018ef2 0x600880008007 0x9c038804d0441 0x179a002c023001e) (w 0x5c02881e703d6 0xac2368941056e 0x1bc20d84f5007a 0x52c03582fd000a))))) (q (q (q (w 0x4c0368065002a 0x1de40278b61001a 0x6a002c001006a 0x1d419a84470366) (w 0x7ac10d82fd0016 0x1c402f804b0826 0xd4011800f004e 0x104c0014007802a)) (q (w 0x15c02481eb05fa 0xd4027802300a2 0x250447f802a8007 0x1bc0018017003a) (w 0x340028015000e 0x6000877916c2 0x15c017821b00c1 0x582001c03500a2))) (q (w 0xc00c80250086 0x440008145002a 0x840068b610ef2 0x3e6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h76 h95 h97 h107 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2541169 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4165 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1065,Z2053,Z3384⟩,⟨Z345,Z1235,Z2338,Z3760⟩,⟨Z666,Z1502,Z2647,(R Z3935 u76 76)⟩,⟨Z823,(R u98 Z1827 98),Z2922,(R Z4048 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1113 82),(R u34 Z2135 34),Z3488⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2370,Z3817⟩,⟨Z720,Z1535,Z2736,Z3956⟩,⟨(R u82 Z902 82),Z1894,Z3001,Z4070⟩⟩,⟨⟨(R u65 Z227 65),(R Z1180 u95 95),(R u59 Z2190 59),Z3582⟩,⟨Z550,Z1381,(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨(R Z774 u95 95),(R (R Z1631 u31 31) u64 64),Z2787,Z3978⟩,⟨Z960,(R u98 Z1943 98),(R u59 Z3080 59),(R Z4114 u107 107)⟩⟩,⟨⟨Z314,Z1212,Z2304,Z3641⟩,⟨Z633,Z1425,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z791,(R u98 Z1737 98),(R u127 Z2847 127),Z4010⟩,⟨(R u82 Z1009 82),Z2008,(R u127 Z3260 127),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1074,Z2057,Z3434⟩,⟨Z353,Z1268,Z2343,Z3764⟩,⟨Z670,Z1510,(R Z2671 u51 51),Z3940⟩,⟨(R Z829 u76 76),(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u98 Z2151 98),Z3498⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2377,Z3830⟩,⟨Z724,Z1540,(R Z2750 u125 125),Z3960⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R Z3017 u124 124),Z4076⟩⟩,⟨⟨(R u65 Z237 65),Z1187,Z2230,Z3595⟩,⟨Z588,(R (R Z1393 u95 95) u123 123),Z2463,Z3881⟩,⟨Z779,(R (R Z1655 u95 95) u128 128),Z2799,Z3984⟩,⟨Z964,Z1958,Z3177,(R Z4119 u107 107)⟩⟩,⟨⟨Z323,Z1216,Z2315,Z3680⟩,⟨Z647,(R (R Z1446 u76 76) u124 124),(R u98 (R u82 Z2577 82) 98),Z3917⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,Z4016⟩,⟨Z1021,Z2016,Z3319,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1083 18),Z2076,Z3456⟩,⟨Z402,Z1277,Z2361,Z3799⟩,⟨Z694,Z1516,Z2700,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z2964 u123 123) u125 125),Z4058⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3536⟩,⟨Z459,(R u82 Z1329 82),(R u127 Z2418 127),Z3854⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,Z2756,Z3966⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R u63 (R u59 Z3030 59) 63),(R Z4099 u124 124)⟩⟩,⟨⟨(R Z272 u2 2),Z1191,Z2242,Z3615⟩,⟨Z619,Z1404,(R Z2484 u128 128),Z3899⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),Z2804,Z3994⟩,⟨(R u18 Z981 18),(R (R Z1983 u47 47) u55 55),(R (R Z3201 u61 61) u64 64),(R Z4123 u107 107)⟩⟩,⟨⟨Z333,Z1223,(R Z2327 u125 125),Z3688⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),(R u115 Z2624 115),(R Z3923 u76 76)⟩,⟨Z806,Z1779,Z2898,Z4030⟩,⟨Z1051,Z2021,Z3327,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1103 82),Z2109,Z3463⟩,⟨Z406,Z1288,Z2365,Z3806⟩,⟨Z705,Z1530,(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨(R u82 (R u65 Z866 65) 82),Z1874,Z2978,Z4064⟩⟩,⟨⟨(R u1 Z207 1),Z1167,(R u59 Z2178 59),Z3543⟩,⟨Z513,Z1337,(R Z2430 u107 107),Z3864⟩,⟨Z759,Z1617,Z2779,Z3972⟩,⟨(R u115 Z950 115),(R u98 Z1936 98),(R u59 Z3073 59),Z4109⟩⟩,⟨⟨Z300,Z1200,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z624,Z1412,Z2488,Z3906⟩,⟨Z787,(R u34 Z1723 34),(R u127 Z2840 127),Z4000⟩,⟨(R u82 Z997 82),Z1997,(R (R Z3225 u125 125) u128 128),Z4129⟩⟩,⟨⟨Z340,Z1227,Z2331,Z3739⟩,⟨Z659,(R (R Z1497 u95 95) u125 125),(R (R u115 Z2642 115) u123 123),(R (R Z3929 u76 76) u107 107)⟩,⟨Z813,(R u34 Z1811 34),(R Z2910 u128 128),(R Z4039 u107 107)⟩,⟨Z1058,Z2045,Z3339,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4166,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,Z2054,Z3399⟩,⟨Z346,Z1259,Z2339,Z3761⟩,⟨Z667,Z1503,Z2664,(R Z3936 u76 76)⟩,⟨(R Z825 u76 76),(R u98 Z1828 98),Z2947,Z4050⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),(R u34 Z2137 34),Z3489⟩,⟨(R u65 Z441 65),(R u18 Z1302 18),Z2371,Z3823⟩,⟨Z721,Z1536,Z2739,Z3957⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),Z3010,Z4072⟩⟩,⟨⟨(R u65 Z231 65),(R Z1181 u95 95),Z2224,Z3589⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R Z775 u95 95),Z1643,Z2788,(R Z3979 u124 124)⟩,⟨(R u115 Z961 115),(R u98 Z1944 98),(R u59 Z3081 59),(R Z4115 u107 107)⟩⟩,⟨⟨Z317,Z1213,Z2306,Z3651⟩,⟨Z634,(R (R Z1443 u76 76) u124 124),(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨Z792,(R u98 Z1739 98),(R u127 (R u115 Z2849 115) 127),Z4012⟩,⟨(R u82 Z1010 82),Z2009,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4139 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1075,Z2059,Z3439⟩,⟨Z375,Z1271,Z2345,Z3765⟩,⟨Z671,Z1512,(R u115 Z2679 115),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3500⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2381,Z3831⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,(R Z2752 u125 125),Z3962⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63),(R Z4077 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1188,Z2233,Z3596⟩,⟨Z590,Z1394,Z2465,(R Z3895 u76 76)⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),Z2800,Z3985⟩,⟨Z970,Z1962,(R (R Z3198 u61 61) u64 64),(R Z4120 u107 107)⟩⟩,⟨⟨Z328,Z1217,(R Z2323 u125 125),Z3682⟩,⟨Z648,Z1447,(R u98 (R u82 Z2583 82) 98),(R Z3918 u76 76)⟩,⟨Z796,Z1746,(R (R Z2881 u55 55) u64 64),Z4019⟩,⟨Z1023,Z2018,Z3321,Z4148⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1087 18),Z2088,Z3458⟩,⟨Z403,Z1280,Z2362,Z3800⟩,⟨Z695,Z1527,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,Z2965,Z4060⟩⟩,⟨⟨(R u1 Z200 1),Z1156,(R u98 Z2161 98),Z3538⟩,⟨(R Z484 u2 2),(R u82 Z1331 82),(R u127 Z2422 127),Z3857⟩,⟨Z751,Z1551,Z2757,Z3969⟩,⟨Z917,(R u34 Z1923 34),(R u63 (R u59 Z3031 59) 63),(R Z4103 u107 107)⟩⟩,⟨⟨Z287,Z1192,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3616⟩,⟨Z620,Z1406,(R Z2485 u128 128),Z3900⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),Z2805,(R Z3995 u107 107)⟩,⟨(R u18 Z982 18),(R (R Z1984 u47 47) u55 55),Z3220,Z4124⟩⟩,⟨⟨Z334,Z1224,(R Z2328 u125 125),Z3703⟩,⟨Z656,(R (R Z1473 u31 31) u61 61),(R u115 Z2630 115),(R Z3924 u76 76)⟩,⟨Z807,(R u115 Z1791 115),(R Z2906 u128 128),(R Z4032 u124 124)⟩,⟨Z1052,Z2025,Z3328,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1107 82),(R (R Z2112 u97 97) u107 107),Z3464⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2367,Z3808⟩,⟨Z713,Z1532,Z2730,Z3952⟩,⟨(R u18 Z891 18),Z1877,Z2989,Z4067⟩⟩,⟨⟨(R u65 Z221 65),Z1171,(R u59 Z2180 59),Z3553⟩,⟨Z517,Z1341,Z2435,Z3866⟩,⟨Z763,(R (R Z1628 u31 31) u64 64),Z2781,Z3974⟩,⟨Z951,(R u98 Z1937 98),(R u59 Z3074 59),Z4110⟩⟩,⟨⟨Z308,Z1202,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z628,Z1413,(R Z2512 u51 51),(R Z3907 u107 107)⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u127 Z2841 127),Z4004⟩,⟨(R u82 Z998 82),Z2002,(R (R Z3226 u125 125) u128 128),(R Z4131 u124 124)⟩⟩,⟨⟨Z342,Z1228,Z2332,Z3756⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),(R (R u115 Z2644 115) u123 123),(R Z3930 u76 76)⟩,⟨Z817,(R u34 Z1812 34),(R Z2911 u128 128),Z4040⟩,⟨Z1059,Z2047,Z3341,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4167 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2055,Z3412⟩,⟨Z348,Z1262,Z2341,Z3762⟩,⟨Z668,Z1504,Z2665,(R (R Z3938 u76 76) u124 124)⟩,⟨(R Z826 u76 76),(R u98 Z1836 98),Z2948,Z4051⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1119 82),(R u98 Z2145 98),Z3495⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2374,Z3826⟩,⟨Z722,Z1538,(R Z2747 u125 125),Z3958⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),(R Z3013 u124 124),Z4074⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2228,Z3591⟩,⟨(R (R Z560 u76 76) u107 107),(R (R Z1390 u95 95) u123 123),(R Z2461 u64 64),Z3878⟩,⟨Z777,Z1644,Z2793,Z3980⟩,⟨(R u115 Z962 115),(R u98 Z1948 98),Z3091,(R Z4116 u107 107)⟩⟩,⟨⟨Z318,Z1214,Z2307,Z3661⟩,⟨Z645,(R (R Z1444 u76 76) u124 124),(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨Z793,(R u98 Z1740 98),(R u127 (R u115 Z2850 115) 127),(R Z4013 u124 124)⟩,⟨(R u82 Z1011 82),Z2011,Z3317,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1076,Z2060,Z3451⟩,⟨Z400,Z1273,Z2358,Z3773⟩,⟨Z692,Z1513,(R u115 Z2680 115),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z4056⟩⟩,⟨⟨Z159,(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3505⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),(R u127 Z2411 127),Z3832⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,Z2753,Z3964⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R u63 (R u59 Z3024 59) 63),Z4078⟩⟩,⟨⟨(R u65 Z239 65),Z1189,Z2235,Z3613⟩,⟨Z591,Z1400,Z2470,Z3896⟩,⟨Z781,(R (R Z1657 u95 95) u128 128),Z2801,Z3986⟩,⟨(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),(R Z4121 u107 107)⟩⟩,⟨⟨Z331,Z1218,(R Z2325 u125 125),Z3684⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),(R Z3919 u76 76)⟩,⟨Z797,(R Z1770 u51 51),(R (R Z2883 u55 55) u64 64),(R Z4023 u107 107)⟩,⟨Z1032,Z2019,Z3323,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1089 18),Z2096,Z3460⟩,⟨Z404,Z1282,Z2363,Z3801⟩,⟨Z700,Z1528,(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z2966,Z4061⟩⟩,⟨⟨(R u1 Z205 1),Z1158,(R u98 Z2163 98),Z3540⟩,⟨(R (R Z509 u66 66) u76 76),(R u82 Z1332 82),(R u127 Z2424 127),Z3860⟩,⟨Z754,Z1552,Z2762,(R Z3970 u107 107)⟩,⟨(R Z941 u51 51),(R u34 Z1924 34),(R u63 (R u59 Z3037 59) 63),Z4104⟩⟩,⟨⟨(R Z296 u66 66),Z1197,Z2276,Z3617⟩,⟨Z621,Z1407,(R Z2486 u128 128),Z3902⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R u127 Z2834 127),(R Z3996 u107 107)⟩,⟨(R u18 Z983 18),Z1985,Z3222,Z4126⟩⟩,⟨⟨Z335,Z1225,Z2329,Z3733⟩,⟨Z657,(R (R Z1495 u95 95) u125 125),(R u115 Z2633 115),(R Z3925 u76 76)⟩,⟨Z811,(R (R Z1794 u97 97) u107 107),(R Z2907 u128 128),Z4034⟩,⟨Z1053,Z2028,Z3335,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1108 82),(R u34 Z2125 34),Z3465⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2368,Z3809⟩,⟨Z718,Z1533,Z2732,Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2997,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1177 u95 95),(R u59 Z2184 59),Z3560⟩,⟨Z519,Z1369,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨(R Z771 u95 95),(R (R Z1629 u31 31) u64 64),Z2782,Z3976⟩,⟨(R u115 Z952 115),(R u98 Z1938 98),(R u59 Z3075 59),(R Z4112 u124 124)⟩⟩,⟨⟨Z309,Z1210,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z630,Z1418,(R u115 Z2525 115),Z3908⟩,⟨Z789,(R u98 Z1735 98),(R u127 (R u115 Z2843 115) 127),Z4008⟩,⟨(R u82 Z1000 82),Z2006,(R (R Z3227 u125 125) u128 128),Z4132⟩⟩,⟨⟨Z343,Z1230,Z2333,Z3758⟩,⟨Z663,Z1500,(R (R u115 Z2645 115) u123 123),(R Z3931 u76 76)⟩,⟨Z818,(R u34 Z1813 34),Z2912,Z4043⟩,⟨Z1063,Z2051,Z3372,(R Z4163 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1072,Z2056,Z3432⟩,⟨Z349,Z1265,Z2342,Z3763⟩,⟨Z669,Z1507,Z2666,(R Z3939 u76 76)⟩,⟨(R Z828 u76 76),(R u98 Z1837 98),Z2958,Z4053⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),(R u98 Z2148 98),Z3496⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),Z2375,Z3829⟩,⟨Z723,Z1539,(R Z2748 u125 125),(R Z3959 u124 124)⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),(R Z3015 u124 124),Z4075⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2229,Z3594⟩,⟨Z581,(R (R Z1392 u95 95) u123 123),Z2462,Z3879⟩,⟨Z778,(R (R Z1654 u95 95) u128 128),Z2794,Z3982⟩,⟨(R u115 Z963 115),(R u98 Z1950 98),(R Z3097 u64 64),(R Z4117 u107 107)⟩⟩,⟨⟨Z320,Z1215,Z2309,Z3663⟩,⟨Z646,(R (R Z1445 u76 76) u124 124),(R u34 (R u18 Z2561 18) 34),(R Z3916 u124 124)⟩,⟨Z794,(R u98 Z1742 98),(R u127 Z2852 127),(R Z4014 u124 124)⟩,⟨(R u82 Z1012 82),Z2013,Z3318,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),Z2064,Z3452⟩,⟨Z401,Z1274,Z2359,Z3774⟩,⟨Z693,Z1514,(R Z2699 u124 124),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R Z2962 u123 123),Z4057⟩⟩,⟨⟨Z173,(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3506⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),(R u127 Z2416 127),Z3849⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,Z2755,Z3965⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R u63 (R u59 Z3025 59) 63),(R Z4081 u107 107)⟩⟩,⟨⟨(R Z270 u2 2),Z1190,Z2240,Z3614⟩,⟨Z618,Z1401,(R Z2482 u128 128),Z3897⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2802,Z3988⟩,⟨(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨Z332,Z1222,(R Z2326 u125 125),Z3686⟩,⟨Z652,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3921 u76 76)⟩,⟨Z805,(R u115 Z1778 115),(R (R Z2884 u55 55) u64 64),Z4027⟩,⟨Z1038,Z2020,Z3325,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1095 18),Z2100,Z3462⟩,⟨Z405,Z1286,Z2364,Z3803⟩,⟨Z701,Z1529,(R (R Z2724 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,Z2977,(R Z4063 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z1161,(R u59 Z2173 59),Z3542⟩,⟨Z512,(R u82 Z1334 82),(R u127 Z2428 127),Z3861⟩,⟨Z757,Z1606,Z2778,Z3971⟩,⟨Z948,(R u98 Z1932 98),(R u59 (R Z3042 u51 51) 59),Z4107⟩⟩,⟨⟨(R Z298 u66 66),Z1199,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z622,Z1411,(R Z2487 u128 128),Z3903⟩,⟨Z786,(R u34 Z1719 34),(R u127 (R u115 Z2837 115) 127),Z3998⟩,⟨(R u18 Z985 18),Z1989,(R (R Z3224 u125 125) u128 128),Z4128⟩⟩,⟨⟨Z336,Z1226,Z2330,Z3735⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),(R (R u115 Z2641 115) u123 123),(R Z3928 u76 76)⟩,⟨Z812,Z1799,(R Z2909 u128 128),Z4035⟩,⟨Z1057,Z2031,Z3337,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1109 82),(R u34 Z2126 34),Z3467⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2369,Z3816⟩,⟨Z719,Z1534,Z2733,Z3954⟩,⟨(R u82 Z901 82),Z1886,Z2998,Z4069⟩⟩,⟨⟨(R u65 Z226 65),(R Z1179 u95 95),(R u59 Z2186 59),Z3561⟩,⟨Z525,Z1370,(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨(R Z773 u95 95),(R (R Z1630 u31 31) u64 64),Z2783,Z3977⟩,⟨(R u115 Z953 115),(R u98 Z1942 98),(R u59 Z3079 59),Z4113⟩⟩,⟨⟨Z310,Z1211,Z2303,Z3639⟩,⟨Z632,Z1421,(R Z2539 u97 97),Z3909⟩,⟨Z790,(R u98 Z1736 98),(R u127 Z2846 127),Z4009⟩,⟨(R u82 Z1007 82),Z2007,(R Z3229 u128 128),Z4134⟩⟩,⟨⟨Z344,Z1231,Z2336,Z3759⟩,⟨Z664,Z1501,(R (R u115 Z2646 115) u123 123),(R Z3933 u76 76)⟩,⟨Z819,(R u98 Z1826 98),(R u59 Z2914 59),Z4047⟩,⟨Z1064,Z2052,Z3375,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
