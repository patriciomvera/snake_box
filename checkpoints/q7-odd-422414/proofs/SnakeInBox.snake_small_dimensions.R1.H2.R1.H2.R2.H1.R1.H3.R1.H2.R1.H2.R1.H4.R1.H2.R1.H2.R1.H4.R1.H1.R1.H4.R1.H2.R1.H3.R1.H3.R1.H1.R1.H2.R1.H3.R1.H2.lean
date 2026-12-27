import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2554944 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879702695) (lf 123709890977949) (lf 126454307012636)) (node (lf 97316511015053) (lf 1414163272302936090) (lf 129758144512170) (lf 97316511015053)) (node (lf 7969822190145161560200) (lf 129206375243915) (lf 1693419988130136120) (lf 7969822190145161560200)) (node (lf 88521357598865) (lf 1540279456911474710) (lf 3342663) (lf 88521357598865))) (node (node (lf 11208417415) (lf 1466419) (lf 1843297) (lf 128654538260526)) (node (lf 14161207443) (lf 139100905971869) (lf 1135039063399170220) (lf 14161207443)) (node (lf 120407060603019) (lf 15906480269) (lf 139104597410012) (lf 120407060603019)) (node (lf 30239724199943) (lf 66526963769369) (lf 3408225) (lf 30239724199943))) (node (node (lf 13624254603) (lf 12685090997) (lf 1892455) (lf 1753174)) (node (lf 47830836387863) (lf 14228750536) (lf 1666395641519816786) (lf 47830836387863)) (node (lf 121508719730837) (lf 12470512451469814947858) (lf 3424537) (lf 121508719730837)) (node (lf 11879653513) (lf 136903761928345) (lf 3375481) (lf 11879653513))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 132506789404873) (lf 128657491050586)) (node (lf 6715326495144419672198) (lf 7047094345) (lf 136905641320661) (lf 6715326495144419672198)) (node (lf 10671546511) (lf 6241820755) (lf 3359031) (lf 10671546511)) (node (lf 7315365933) (lf 120410617757850) (lf 119856431841296) (lf 7315365933)))) (node (node (node (lf 9799024774) (lf 96218744414351) (lf 121510733389981) (lf 138548935098396)) (node (lf 720655664502898824) (lf 12550824107) (lf 129207784521898) (lf 720655664502898824)) (node (lf 50031738724379) (lf 129207314768011) (lf 136904835801273) (lf 50031738724379)) (node (lf 123705863938201) (lf 119311441748119) (lf 3359063) (lf 123705863938201))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 1585320401054597152) (lf 119858981978166)) (node (lf 7748434236364146507923) (lf 1532087) (lf 876647) (lf 7748434236364146507923)) (node (lf 6862900449933387776138) (lf 1622158) (lf 1139544861982818492) (lf 6862900449933387776138)) (node (lf 127005338427527) (lf 123709622509769) (lf 3539297) (lf 127005338427527))) (node (node (lf 11476885643) (lf 16443220149) (lf 6913024039) (lf 1917034)) (node (lf 47830836371463) (lf 15503794375) (lf 134706483716307) (lf 47830836371463)) (node (lf 8117414157133615939724) (lf 133605361361107) (lf 3490077) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 9150593986187708924056) (lf 3539321) (lf 15637749897))) (node (node (lf 9731956875) (lf 66524279136281) (lf 136905372803273) (lf 126458870415456)) (node (lf 1253401) (lf 13490512009) (lf 134706483601589) (lf 1253401)) (node (lf 18144022470673) (lf 14564368595) (lf 3522871) (lf 18144022470673)) (node (lf 12685025453) (lf 68725987057755) (lf 1245208) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 139103322218701) (lf 123155906297886)) (node (lf 1204243) (lf 68723570860085) (lf 132507057873101) (lf 1204243)) (node (lf 50031738740763) (lf 7315497035) (lf 136904768684216) (lf 50031738740763)) (node (lf 1008894837821472912) (lf 118761685827734) (lf 3539287) (lf 1008894837821472912))) (node (node (lf 756688309946753158) (lf 133603213598867) (lf 15101296800) (lf 131953610063926)) (node (lf 99516339626131) (lf 1499295) (lf 7584161873) (lf 99516339626131)) (node (lf 8043618172539877081226) (lf 62128917192721) (lf 3293443) (lf 8043618172539877081226)) (node (lf 1035927981128999046) (lf 119311441666201) (lf 3309933) (lf 1035927981128999046))) (node (node (lf 86321394720907) (lf 1396146674501828630) (lf 128108608413863) (lf 2064508)) (node (lf 118207768879251) (lf 14430036103) (lf 134156727894194) (lf 118207768879251)) (node (lf 1288047087694594070) (lf 120410953375891) (lf 3490079) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 1558296054712582170) (lf 3391869) (lf 129204361732267))) (node (node (lf 10671480971) (lf 136901614297257) (lf 1117020816129196200) (lf 138553498501216)) (node (lf 84628054252200188107210772) (lf 1044953874296258696) (lf 1135043461982863540) (lf 84628054252200188107210772)) (node (lf 53328528793617) (lf 14832836821) (lf 3440955) (lf 53328528793617)) (node (lf 15906349229) (lf 68725718605853) (lf 126454038577176) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 139103053652125) (lf 138549069316126)) (node (lf 10134659219) (lf 103916399665309) (lf 130307900154029) (lf 10134659219)) (node (lf 120407194837147) (lf 14832738507) (lf 1711436585662906428) (lf 120407194837147)) (node (lf 1482925) (lf 66526963769431) (lf 3490139) (lf 1482925))) (node (node (lf 1812062219) (lf 7852236853) (lf 133606435250403) (lf 119859250413626)) (node (lf 954862087519248530) (lf 178126521466952) (lf 16175169712) (lf 954862087519248530)) (node (lf 121506840682651) (lf 63228026200147) (lf 3514795) (lf 121506840682651)) (node (lf 11879653543) (lf 136903762026649) (lf 3506547) (lf 11879653543))) (node (node (lf 112710479126669) (lf 12416639143) (lf 127558852591782) (lf 131955757547606)) (node (lf 118208171532435) (lf 1646665) (lf 68727597867123) (lf 118208171532435)) (node (lf 10805829787) (lf 1089988771796639890) (lf 3227941) (lf 10805829787)) (node (lf 837765199746654346) (lf 120960977617098) (lf 85771570872336) (lf 837765199746654346))) (node (node (lf 11745353871) (lf 833265998702641304) (lf 59930564976683) (lf 131957099724906)) (node (lf 7969714099905612644488) (lf 15772262603) (lf 2039929) (lf 7969714099905612644488)) (node (lf 53328528744465) (lf 16443416725) (lf 3547567) (lf 53328528744465)) (node (lf 3154436111) (lf 68725987057693) (lf 102265050841116) (lf 3154436111))))) (node (node (node (node (lf 1138823) (lf 97318524477583) (lf 139103053766869) (lf 128653330300956)) (node (lf 88520417992841) (lf 1414162721943142426) (lf 1062978719843958954) (lf 88520417992841)) (node (lf 1269787) (lf 15772377291) (lf 1693419987324829752) (lf 1269787)) (node (lf 123705863954585) (lf 1540279456911376406) (lf 3162443) (lf 123705863954585))) (node (node (lf 13355901063) (lf 63225878454323) (lf 1585320401323098192) (lf 131953073193006)) (node (lf 12013756563) (lf 139100905906333) (lf 925803) (lf 12013756563)) (node (lf 120409073885339) (lf 13624729743) (lf 139104597409980) (lf 120409073885339)) (node (lf 127005338443943) (lf 123709622509781) (lf 3440993) (lf 127005338443943))) (node (node (lf 10403045515) (lf 12416622741) (lf 7047274595) (lf 1785946)) (node (lf 47832447000599) (lf 1630279) (lf 1666395641519816754) (lf 47832447000599)) (node (lf 6936696433977169445004) (lf 120410953392339) (lf 3522841) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 9150593986187843240136) (lf 3408249) (lf 15637815465))) (node (node (lf 25840603750411) (lf 1515577) (lf 132506789404841) (lf 131956025983066)) (node (lf 7895918115861830975622) (lf 5436416009) (lf 136905641320629) (lf 7895918115861830975622)) (node (lf 720663361889681550) (lf 7852466261) (lf 3408183) (lf 720663361889681550)) (node (lf 11879686315) (lf 1810525) (lf 85772107743256) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 11745452175) (lf 139103053766813) (lf 102265185058846)) (node (lf 792721505079378060) (lf 12550824091) (lf 1941613) (lf 792721505079378060)) (node (lf 32437673615379) (lf 1053962173263995018) (lf 136905574121688) (lf 32437673615379)) (node (lf 123705863938193) (lf 118211661586583) (lf 3408215) (lf 123705863938193))) (node (node (lf 110511187370119) (lf 133603213615283) (lf 15101296856) (lf 123157516910646)) (node (lf 46731190542357) (lf 1532079) (lf 876591) (lf 46731190542357)) (node (lf 8043618172539944263826) (lf 13557612686) (lf 3162371) (lf 8043618172539944263826)) (node (lf 127005875298439) (lf 136904298930391) (lf 3162467) (lf 127005875298439))) (node (node (lf 13624369291) (lf 16443154581) (lf 6912794663) (lf 1966192)) (node (lf 47832447049751) (lf 127008023060679) (lf 134706483716275) (lf 47832447049751)) (node (lf 8117414155484147122316) (lf 120410819158163) (lf 3359007) (lf 8117414155484147122316)) (node (lf 1400875) (lf 1794139) (lf 3187075) (lf 1400875))) (node (node (lf 9731956871) (lf 11511025036863824265240) (lf 136905372803241) (lf 128657893703776)) (node (lf 48932092846103) (lf 15638143177) (lf 139104933028053) (lf 48932092846103)) (node (lf 53328528793629) (lf 14832804051) (lf 3211577) (lf 53328528793629)) (node (lf 11879686285) (lf 53332555816989) (lf 117657945423896) (lf 11879686285)))) (node (node (node (lf 79187223900077411688054791) (lf 132503030849709) (lf 123709890863261) (lf 126454441230366)) (node (lf 1543675923) (lf 33539064438813) (lf 132507057873069) (lf 1543675923)) (node (lf 85232590957988797898440714) (lf 6241787981) (lf 2072701) (lf 85232590957988797898440714)) (node (lf 160532187676712) (lf 118211594469526) (lf 3359067) (lf 160532187676712))) (node (node (lf 900812294115631238) (lf 837769598330101906) (lf 15101264032) (lf 136351656640566)) (node (lf 99516339658901) (lf 1433759) (lf 132507057856689) (lf 99516339658901)) (node (lf 85837127537679366701088780) (lf 1728595) (lf 3326211) (lf 85837127537679366701088780)) (node (lf 3825541159) (lf 136903762043033) (lf 3359091) (lf 3825541159))) (node (node (lf 112709673787531) (lf 1396146674501730326) (lf 127558852821190) (lf 119861129461846)) (node (lf 87421443301511) (lf 15503777927) (lf 134156727763122) (lf 87421443301511)) (node (lf 1288047087694594062) (lf 133605092909203) (lf 3522847) (lf 1288047087694594062)) (node (lf 102815948431499) (lf 1558295504352788506) (lf 3416479) (lf 102815948431499))) (node (node (lf 11745222795) (lf 136901614297241) (lf 1117024664621220008) (lf 128658296356966)) (node (lf 84628054252200188107210760) (lf 1663051) (lf 1117027414004367540) (lf 84628054252200188107210760)) (node (lf 18143888220177) (lf 16443449557) (lf 3506491) (lf 18143888220177)) (node (lf 15906218125) (lf 53332555767837) (lf 131951596797976) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 132503030833297) (lf 8265136760400524181660) (lf 1425454)) (node (lf 10403094675) (lf 103916399599773) (lf 139104396091597) (lf 10403094675)) (node (lf 102814874558611) (lf 15906480331) (lf 1711436585126035516) (lf 102814874558611)) (node (lf 12081004712) (lf 53332287348761) (lf 3539291) (lf 12081004712))) (node (node (lf 2885804043) (lf 12416622771) (lf 15705358563) (lf 123157785346106)) (node (lf 1237015) (lf 1679561) (lf 16175136944) (lf 1237015)) (node (lf 103914386186389) (lf 63228026216531) (lf 3547567) (lf 103914386186389)) (node (lf 12416524455) (lf 136904298930377) (lf 3539315) (lf 12416524455))) (node (node (lf 918828891648401546) (lf 12282388647) (lf 127008761233574) (lf 136353804124246)) (node (lf 118209782145171) (lf 5436416071) (lf 13724918087124272185396) (lf 118209782145171)) (node (lf 88521357582479) (lf 1089990970819895442) (lf 3326245) (lf 88521357582479)) (node (lf 1053944578930204810) (lf 990912328639266970) (lf 86871082516496) (lf 1053944578930204810))) (node (node (lf 6420178585566483398790) (lf 1116994424628740264) (lf 130307900334283) (lf 136355146301546)) (node (lf 7969822190145161576596) (lf 13758980235) (lf 66528305946681) (lf 7969822190145161576596)) (node (lf 88521357631641) (lf 9003002018649834406036) (lf 3178821) (lf 88521357631641)) (node (lf 97318524510375) (lf 123709890978005) (lf 1277980) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 11879702671) (lf 121510733455517) (lf 131951865233436)) (node (lf 97317584773263) (lf 12685107379) (lf 129758144315562) (lf 97317584773263)) (node (lf 32437673631771) (lf 14698504331) (lf 136905641238745) (lf 32437673631771)) (node (lf 123705863954577) (lf 1540278906820018198) (lf 3342667) (lf 123705863954577))) (node (node (lf 13356032135) (lf 63225878470707) (lf 1585320401323098144) (lf 1490998)) (node (lf 14161240211) (lf 851282596235411612) (lf 925799) (lf 14161240211)) (node (lf 120407194820755) (lf 1654982) (lf 139104597278908) (lf 120407194820755)) (node (lf 127005875314855) (lf 136903762043093) (lf 3490145) (lf 127005875314855))) (node (node (lf 11476787339) (lf 16443187381) (lf 7047274567) (lf 1835104)) (node (lf 47830836371475) (lf 1468229558448218118) (lf 1666395641519685682) (lf 47830836371475)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 3244315) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 8265118743802991411352) (lf 3424633) (lf 12416524425))) (node (node (lf 25840603750407) (lf 66524279136309) (lf 136904835915977) (lf 136354072559706)) (node (lf 7896026202252887867526) (lf 14564270279) (lf 139104664576213) (lf 7896026202252887867526)) (node (lf 1318945) (lf 6241820693) (lf 3424567) (lf 1318945)) (node (lf 12684992683) (lf 53332555817045) (lf 86871619387416) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 11745419407) (lf 139103322218709) (lf 1294366)) (node (lf 792721505079378056) (lf 846779546229620890) (lf 13429734148749316948012) (lf 792721505079378056)) (node (lf 32437673615371) (lf 5436448843) (lf 136905574121656) (lf 32437673615371)) (node (lf 123705863905425) (lf 118761685926086) (lf 3424599) (lf 123705863905425))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 123709823844512) (lf 126456051843126)) (node (lf 86321931657363) (lf 1532063) (lf 843823) (lf 86321931657363)) (node (lf 8043618172539944263818) (lf 53331750395921) (lf 3187075) (lf 8043618172539944263818)) (node (lf 819750800968704134) (lf 123709622509721) (lf 3309923) (lf 819750800968704134))) (node (node (lf 13624500363) (lf 1499191) (lf 128108608643271) (lf 1982578)) (node (lf 87421443301523) (lf 118210990497927) (lf 133605898215603) (lf 87421443301523)) (node (lf 8117414157133615890572) (lf 133604958691475) (lf 3408159) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 1558296054712647754) (lf 3219847) (lf 58827831894059))) (node (node (lf 10671497359) (lf 11511308765289616048152) (lf 132506789159081) (lf 131956428636256)) (node (lf 48932092911641) (lf 14564270217) (lf 139104933028021) (lf 48932092911641)) (node (lf 18144022437905) (lf 16443416787) (lf 3359035) (lf 18144022437905)) (node (lf 15906250925) (lf 68725718605909) (lf 119856968712216) (lf 15906250925)))) (node (node (node (lf 9597689991) (lf 97318524493969) (lf 139103322218653) (lf 128653464518686)) (node (lf 1812111379) (lf 68723570860077) (lf 139104127639757) (lf 1812111379)) (node (lf 87421711769747) (lf 7315529805) (lf 1711436585663037532) (lf 87421711769747)) (node (lf 1417385) (lf 1777753) (lf 3391835) (lf 1417385))) (node (node (lf 900812294652502150) (lf 1089971177462849682) (lf 1859683) (lf 1523770)) (node (lf 117108525703317) (lf 102266796621982) (lf 16175169768) (lf 117108525703317)) (node (lf 85837127663781805736280084) (lf 50033618231379) (lf 3350935) (lf 85837127663781805736280084)) (node (lf 3825541129) (lf 136904298930389) (lf 3391859) (lf 3825541129))) (node (node (lf 112710479093899) (lf 1396146124410372118) (lf 127558852821158) (lf 123159664394326)) (node (lf 118208171548823) (lf 127008023044231) (lf 133605831098546) (lf 118208171548823)) (node (lf 1288047087694561294) (lf 133605361344659) (lf 3178789) (lf 1288047087694561294)) (node (lf 129205167038635) (lf 121510733439179) (lf 3383707) (lf 129205167038635))) (node (node (lf 10671480967) (lf 136901614280857) (lf 1925227) (lf 131956831289446)) (node (lf 101715631349897) (lf 1486246156249423882) (lf 1135041812513849524) (lf 101715631349897)) (node (lf 53328528777241) (lf 16443482325) (lf 3522875) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 68725987057741) (lf 136349643374616) (lf 8707709976289488486540)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 9298154428528259072156) (lf 123156980039726)) (node (lf 10403111059) (lf 139100906021037) (lf 139104396091565) (lf 10403111059)) (node (lf 120407060603027) (lf 13758980237) (lf 139104664527069) (lf 120407060603027)) (node (lf 1368103) (lf 66526426882073) (lf 3318163) (lf 1368103))) (node (node (lf 5033385995) (lf 12685058227) (lf 16242229475) (lf 128655343566906)) (node (lf 17044108140563) (lf 1745097) (lf 1990771) (lf 17044108140563)) (node (lf 121506572230797) (lf 63227757748243) (lf 3522823) (lf 121506572230797)) (node (lf 15637749927) (lf 123709622395033) (lf 3309941) (lf 15637749927))) (node (node (lf 918828892453707914) (lf 12282388631) (lf 1908841) (lf 123159932829786)) (node (lf 118208171532423) (lf 5973286983) (lf 13724936101522781667380) (lf 118208171532423)) (node (lf 10805829783) (lf 1089990970954113170) (lf 3244331) (lf 10805829783)) (node (lf 4094009387) (lf 120960977617050) (lf 102264245534736) (lf 4094009387))) (node (node (lf 1187857) (lf 1414163272303001642) (lf 130307900137643) (lf 138555109113976)) (node (lf 7969822186296669536392) (lf 129207314784459) (lf 1693419988130267224) (lf 7969822186296669536392)) (node (lf 88521357631633) (lf 1761367) (lf 3293509) (lf 88521357631633)) (node (lf 11879702699) (lf 123709890977997) (lf 119857237147676) (lf 11879702699))))) (node (node (node (node (lf 1204363) (lf 11745452199) (lf 139103053766861) (lf 136349911810076)) (node (lf 6493974569610265067656) (lf 103916399648939) (lf 1062978719843958954) (lf 6493974569610265067656)) (node (lf 50029859676187) (lf 15772246155) (lf 136905641107641) (lf 50029859676187)) (node (lf 88521223381137) (lf 119311441748167) (lf 3162451) (lf 88521223381137))) (node (node (lf 9740205152083657228297) (lf 133602945179827) (lf 1585320401323032608) (lf 117659958689846)) (node (lf 14161436819) (lf 1135011022429913260) (lf 925743) (lf 14161436819)) (node (lf 120409073868947) (lf 1654926) (lf 139104060407996) (lf 120409073868947)) (node (lf 127005875364007) (lf 119311441764505) (lf 3514795) (lf 127005875364007))) (node (node (lf 13624270987) (lf 12685058197) (lf 6913024071) (lf 1884262)) (node (lf 30238650327047) (lf 14430052551) (lf 1666395090623021106) (lf 30238650327047)) (node (lf 8117414157133615939732) (lf 118211795902611) (lf 3391773) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 9150562459341049888920) (lf 3449251) (lf 15637881001))) (node (node (lf 87420906365067) (lf 66524279136297) (lf 136904835915945) (lf 138553095848026)) (node (lf 7896026205551422750854) (lf 15638012103) (lf 139104664576181) (lf 7896026205551422750854)) (node (lf 18144022470681) (lf 7852433429) (lf 3506487) (lf 18144022470681)) (node (lf 15906218155) (lf 53332555817037) (lf 102264782405656) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 123709890928797) (lf 119857371365406)) (node (lf 792721505079361672) (lf 1548349) (lf 139104396091627) (lf 792721505079361672)) (node (lf 50029859659787) (lf 6241755211) (lf 136905573990584) (lf 50029859659787)) (node (lf 725166411895472272) (lf 118761685926038) (lf 3490135) (lf 725166411895472272))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 123709823844512) (lf 128655075131446)) (node (lf 117108257235091) (lf 1499311) (lf 1974385) (lf 117108257235091)) (node (lf 8043618171440365453450) (lf 53331750363153) (lf 3227907) (lf 8043618171440365453450)) (node (lf 1035923583082487942) (lf 136903762043081) (lf 3342691) (lf 1035923583082487942))) (node (node (lf 7453250302387237781643) (lf 1396146674501828646) (lf 128108608643239) (lf 2031736)) (node (lf 100615582834835) (lf 15503909063) (lf 134156727894226) (lf 100615582834835)) (node (lf 1302559) (lf 133605361377491) (lf 3440927) (lf 1302559)) (node (lf 10994736874783114616842) (lf 1558296054712647706) (lf 3375485) (lf 10994736874783114616842))) (node (node (lf 11745239183) (lf 136901614297269) (lf 1080992019110232232) (lf 136354475212896)) (node (lf 84628054144109948558278664) (lf 15638012041) (lf 139104664330421) (lf 84628054144109948558278664)) (node (lf 53328528793625) (lf 14295916693) (lf 3391803) (lf 53328528793625)) (node (lf 12684992653) (lf 68725718605901) (lf 123155503644696) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 132503030849705) (lf 139103053717661) (lf 131951999451166)) (node (lf 1812127763) (lf 68723570860061) (lf 139104127639725) (lf 1812127763)) (node (lf 87421711769739) (lf 5436448781) (lf 1711436585663037500) (lf 87421711769739)) (node (lf 1482921) (lf 53332287348821) (lf 3440987) (lf 1482921))) (node (node (lf 1006739467) (lf 7852171315) (lf 194620672491619) (lf 117660227125306)) (node (lf 954862087250813074) (lf 630857) (lf 132506990739632) (lf 954862087250813074)) (node (lf 85837127663781805736280076) (lf 63227757764691) (lf 3449251) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 123709622493337) (lf 3424627) (lf 7046897705))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 1044962122311188646) (lf 126458199326806)) (node (lf 118207768879239) (lf 1035945575462789254) (lf 2007157) (lf 118207768879239)) (node (lf 1288046537603203086) (lf 981902380739747986) (lf 3195173) (lf 1288046537603203086)) (node (lf 129204361715851) (lf 120410684874907) (lf 83572547584016) (lf 129204361715851))) (node (node (lf 11745222791) (lf 136901614182553) (lf 7315742763) (lf 138553901154406)) (node (lf 6789122479188201341064) (lf 14698520779) (lf 1135043461982617780) (lf 6789122479188201341064)) (node (lf 53328528777233) (lf 14832803989) (lf 3350935) (lf 53328528777233)) (node (lf 1433647) (lf 53332555702301) (lf 86871887822876) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 797232803100295312) (lf 9298167940976408625308) (lf 126455514972206)) (node (lf 12013723795) (lf 139100906021021) (lf 1135037413930401964) (lf 12013723795)) (node (lf 102814874558603) (lf 15906611405) (lf 139104127525053) (lf 102814874558603)) (node (lf 30239724216359) (lf 66526426865689) (lf 3375457) (lf 30239724216359))) (node (node (lf 5033517067) (lf 16443154611) (lf 16242262243) (lf 138550948364346)) (node (lf 30238650343447) (lf 1745101) (lf 64329148424243) (lf 30238650343447)) (node (lf 121506572181645) (lf 63228026183699) (lf 3293449) (lf 121506572181645)) (node (lf 12416589993) (lf 136904298930329) (lf 3252619) (lf 12416589993))) (node (node (lf 1171471) (lf 12282290327) (lf 136905372803303) (lf 126458467762266)) (node (lf 118209782145159) (lf 5973352521) (lf 139104933028083) (lf 118209782145159)) (node (lf 10805829775) (lf 5973385299) (lf 3326251) (lf 10805829775)) (node (lf 7315234859) (lf 120960977551514) (lf 1179664) (lf 7315234859))) (node (node (lf 44531361882121) (lf 1414163272303001626) (lf 129758144512202) (lf 44531361882121)) (node (lf 7969822190145161576584) (lf 120410282221707) (lf 1693419988130267192) (lf 7969822190145161576584)) (node (lf 123705863954589) (lf 1540279456911474758) (lf 3342661) (lf 123705863954589)) (node (lf 97318524510351) (lf 139103322218715) (lf 123155772080156) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187a33fc34f0719 0x188a30fc675094e 0x187e30f84a5095a 0x5422a5c5d50a95) (w 0x11403d46758222 0x1a0e03783268d03 0x114a342c5c70b89 0xec416046878872)) (q (w 0x1a2e2e385a28d13 0x152c2cf45c58b8a 0x1a3e2ea85c08d1b 0x15822b6c5d50ad9) (w 0xc0c1ec468f8d1e 0x1a4e0de84728d23 0xb0234ac01b0651 0x14ec2a9469785f6))) (q (q (w 0x1a6608881530aa7 0xca234dc0cb0ce9 0x1294323469d8586 0x5e4214469f8c96) (w 0x4440a946a18662 0x1a9611880088d47 0x552353c24509ed 0x8ca354c16f017e)) (q (w 0x62432246ab8476 0x19141ff86508d5b 0x123c25a46af8c86 0x1ace1d985108d63) (w 0x11fa35ac4df09a5 0xef421946b7891e 0x17442e985a08d73 0x16962d385a48d77)))) (q (q (q (w 0x109a29bc5370ac9 0x48400445658d1a 0x17542c946bd823a 0x15ca35fc59f0b27) (w 0x174c2b746c18a72 0x1662361c54d0adf 0x164c2e746c18d82 0x1b1e16783248d8b)) (q (w 0xedc16084110861 0xb02364c433077a 0xf7a365c411081a 0x1a22366c40705ee) (w 0x1c0954689874e 0x17542b0412b825a 0x158629c8566825b 0x153c367c5c70b19))) (q (q (w 0x1622369c3830da3 0x1b562e085898baa 0xb0236bc5370a9d 0xe6431946d9880e) (w 0x167a313c62b0c4e 0x174c2e846db8b12 0x14e629c85508ba3 0x155a2a8c3b30a1d)) (q (w 0x1b760c9856b0b9a 0x156a36fc57b0571 0xf7229ac1930a6a 0x1c4004455b8142) (w 0x1b8e21c84808dc3 0x162c372c5d30b29 0x1ba619d83ce8dcf 0x195a375c4df0a15))))) (q (q (q (q (w 0x1162376c65908be 0x2e2377c1a308c6 0x2e612383770282 0xca4192804700f5) (w 0x91e18283d88283 0xbe40e884990905 0xe9c1a3838e86ef 0x6e40de84ba8907)) (q (w 0x1bce17584ba8de3 0x188e33c84ab0c45 0x188c25384a30c41 0x1874255866a8c43) (w 0x19c41f8865c8c3b 0x118417846238bfe 0x7940f884848cd7 0x19e616983288ce3))) (q (q (w 0x15c42dbc5c70b6d 0x16ce2ea85b28ae3 0x17560ca819904f5 0x158a37ac1bf043d) (w 0xbc237bc5b50ba6 0x172c29546f9838e 0x1bf61d085008df7 0xca2dac5d30b69)) (q (w 0x14ac00046ff85da 0x8c194452b8a5a 0x1c0626c84c48a5b 0x1c0e129868f0a05) (w 0x146229dc53b0ae9 0x9a437e457589b2 0x1c162b685ce8dfb 0x1c1e024804b0911)))) (q (q (q (w 0x1222384c3030655 0x1202385c045008e 0x123c290470d891e 0x100e20186d88e1f) (w 0x92429046d987b2 0x89413f47118a4e 0x1c5608c82a48e27 0x149a38bc4610969)) (q (w 0x172c2c3471986ea 0x172c2c145878af6 0x1c6e18183e08b07 0xca238ec2690c9d) (w 0xb1c1c8471f8592 0xf82391c3a90e43 0xff41604725869e 0x1ca61fd83d88e4f))) (q (q (w 0xb02395c2970bf5 0x1e4193472d86e2 0x1cc616383248e5f 0x11c2399c0750dc1) (w 0x1cd625a84b90386 0xe8e1d183a90581 0xb0239bc2d10725 0xb9416047398776)) (q (w 0x1cf61b582c08e77 0x142c288824509e9 0x1d061fd87268e7f 0x142c28781c708dd) (w 0x437d857a8e87 0xf1c219457b8572 0x148237dc2bb057e 0xcc4214474586e6)))))) (q (q (q (q (q (w 0x1d26025832a8e8f 0xe3a3a5c07102c6 0xdd4267474d869e 0x1d461a483dd0e9f) (w 0x143a3a9c3030649 0xe3a3aac50b038e 0xe023abc39305ca 0x1a3421247598da2)) (q (w 0xf8418c83dc8eb7 0x1d7e06081508ebb 0x133a3b0c5d30a99 0x1b0c14047638872) (w 0x1d9e1d5838e8ecb 0x1da612886d702a9 0xd23b5c31f093d 0x12ea00cc01905d2))) (q (q (w 0x1d842ca476d88be 0x4441e886750b2b 0xef41db82c08ec3 0xed61da8738876f) (w 0x12ec25a81ed0ed5 0x1dae34684288e73 0x4140a8476f82a6 0x175c0b485e28ee3)) (q (w 0x178e16783928baf 0xc9a3b9c3e907a1 0x1dde02587758086 0x1de61e786bf0849) (w 0x166426085a70b71 0x14cc2bb85848ef7 0x11fa3bec00105ea 0x1e0617c877f892a)))) (q (q (q (w 0x163a3c1c06d0651 0x1b5c12845618ac2 0x10923c3c1510f0b 0x5522c6c58d0d16) (w 0x1e261c0868b8da2 0x5423b5c76b02a1 0x1152369c0cb0da6 0xae23c5c1a508c6)) (q (w 0x1aec28a457f8afe 0x163e2d3858e8f1b 0x8cc3c7c00703b1 0x1e4e18380088f23) (w 0xe3a2b4c5790ad1 0xc923cac38d0046 0x7c19247978586 0xa5c13f4799864e))) (q (q (w 0xc943cc82d68f37 0x1e7e06581508f3b 0x13742be859d0b79 0x1b3c1c044dd8572) (w 0xbcc24447a18b46 0x11540dd85108f47 0x69422a47a588ce 0x89c26847a788ce)) (q (w 0xb4c22d47a989c6 0x114c349845a8f57 0x1eb63cc80088d27 0xca23d7c45f0a15) (w 0x1ec6169845b003a 0x1e723d9c4df0a41 0xff41ec47b585f2 0x4441e847b785fa))))) (q (q (q (q (w 0x15f62be82b88f73 0x133c26a823f09ed 0xae62c382b88f77 0x9422c3c5a70b31) (w 0x11419345998196 0x14823dfc4850f7b 0x10ca3e0c4e5081a 0xb023e1c43106e2)) (q (w 0xb3c1c647c585f2 0x1f2638285188f8f 0x120a3e5c45f0969 0xb24335448381a2) (w 0x14c629880008cd7 0x2299c5330001 0x14f400940018a5e 0x14be2aa81928027))) (q (q (w 0x64a29ec5570325 0x174c2a341938ab2 0x15062e385408a8f 0x150a2a4c5a70a91) (w 0x15e400945438af2 0x15562e585aa8027 0x229ec5cd0a79 0x16fc0c940018b7e)) (q (w 0x14fe2ce853e8327 0x15f2298c59d0a61 0x15dc2af45578b3a 0x14ce2bb85328ab3) (w 0x1e6a2afc3430e51 0x95c35545778212 0x15e618f84b884af 0xe022bec59502a5)))) (q (q (q (w 0x140a2cec5010daa 0x1e7a2d3c54f0d0a 0x126c39a45ab820e 0x171e1b5874e8b7f) (w 0x172e268836d09a9 0xc942e6c0470615 0x7b424f45d38652 0xf4a24fc4b50976)) (q (w 0x2841ab46d58b2a 0x1d3e05383568e53 0x1e6e209818b0861 0x1ce23e6c1070ebd) (w 0x37c00447cf88be 0x122c28a47d181b6 0x1b1636283ce8fa7 0x3041e786e70701))) (q (q (w 0x16723eac33b073a 0x16541e7459d8186 0x42436285188faf 0x12fc1e746c5852e) (w 0x128225fc5190aee 0x1f6e24487d983ce 0x13022cec2690b39 0xe023eec43509ae)) (q (w 0x155c2d847df8182 0x111c260448d891a 0x1f8602380088b63 0x1eb23f1c05f0d39) (w 0x1df21ebc3d70eee 0xfc436247e58622 0x1f9e27585208d8b 0x12fe1f88109097d))))))) (q (q (q (q (q (q (w 0x1fa608383f1079d 0x13ca3f5c2490a4d 0x16dc2cb47ed8492 0x14843f685268fdf) (w 0xae615c83408fdb 0xb021a0c6db06fd 0x149c36dc4170832 0x12e40f485268fe3)) (q (w 0x1d161b887448fe7 0x2841ad47f58fda 0xf423fbc391071a 0x114a3fcc1070afa) (w 0xb9c25a47fb8596 0x1ffe21c87ba8ffb 0x133a400c43908fd 0x1342401c4e5068a))) (q (q (w 0x474004480589ce 0x124417e847e900f 0x202e35d84249013 0xb9c22a480d8a32) (w 0x1e84212480f88b6 0x204616a83908f43 0x1ac2409c56502a1 0x344004481585d6)) (q (w 0x2941ac481781ae 0xbf43db881987be 0x10aa40dc2bf07fa 0xea4219481d8746) (w 0xaec230849e903f 0x208e24d87ec9043 0x209620484050581 0x11fc244831f0fb1)))) (q (q (q (w 0x64c2ae81ce8fb3 0x157624787ca8327 0x115422980250359 0xb2c1d78390904f) (w 0x144412c88269053 0x12d212cc4550f4a 0x124423f482b8922 0xebc1d282c0905b)) (q (w 0x20c62328452905f 0xb023fdc4650ff5 0x1cfa419c3c10772 0x117c3d7883586ea) (w 0xaf4234873e906f 0x206640c83d89073 0x19c624b86710a4d 0x96241dc11d07b9))) (q (q (w 0x9bc286483d88be 0xbf43bf483f89da 0x21061ff842a8eff 0x143a421c1bf0975) (w 0xa8c293484584de 0x1442424c497108f 0x6fc288484b84e2 0x2136247846b096e)) (q (w 0x66a427c45d0d61 0x78c10f485189da 0x2116271884490a7 0x148a12cc43904b1) (w 0x1d3c2684855893a 0xbcc3cb474f899e 0x12fe14b84be90af 0x164c1bf88570799))))) (q (q (q (q (w 0xb3c22948578b12 0xc94172879c90b3 0x21761b4869090b7 0xb1242fc2f71031) (w 0x14cc3be8581056e 0xf3c008803d012e 0x461c0837f079a 0x12e201ec1e703b1)) (q (w 0x1a541c8409788fa 0x1a419542b785a2 0x14ce0348008858b 0x904152458180d6) (w 0x1b7c2c182f48d2b 0x100c3f382c08b07 0xadc3f083288dbf 0xf7a3f0c2cf0d8e))) (q (q (w 0x2841c847e7904a 0x1f863e382cf0fc2 0x1222008c33b0021 0x218e18388618f7a) (w 0x123c40a87450785 0x219e167875290cb 0xc9242ec37110b9 0xbe441648698592)) (q (w 0xf7c05283d6905b 0x14621ebc3030d22 0x2bc05446bb8d76 0x17162e28424815f) (w 0x552435c2bd0835 0xcec42b486d8196 0x21be179832690af 0x136e2ab85bd09b5)))) (q (q (q (w 0x136a2dec3190e59 0xc9a11cc23906c6 0x36c1c74363860e 0x138426744db86a6) (w 0x1452439c34510e3 0xc9a11cc51b0472 0x21de160887585f2 0x1b1c43cc31b0969)) (q (w 0xbe4192487b88be 0x96622f825890fb 0xb023dac2bb0f69 0x1d1624788150e8a) (w 0xb3c36385cd0651 0xaec15f83c28b9b 0x21e643c849e8787 0x4243fc3190e79))) (q (q (w 0x10942cf85890b26 0x15f62be83ce8023 0xcaa440c3990851 0x6ac3d5488385a6) (w 0x20ee1aa883a910b 0x221e0d582d308b1 0x1f1a444c36906b5 0x1f1e16783910142)) (q (w 0x178a445c1b908b1 0x762446c0a5013a 0x223e23f8481060e 0x1a4e22982eb0d25) (w 0x208a448c58f0b71 0x12740cd4823857e 0x119c13b85109127 0x20c61648830912b)))))) (q (q (q (q (q (w 0x6b244bc2610569 0x6f40cd48998372 0x119c138850c9137 0x227e19d8380913b) (w 0xdfa450c11502c5 0x229616188a38676 0xd4c1c648a7864a 0xff442f48a9858e)) (q (w 0x22ae17285d290bf 0xaec17288150ba5 0x22be276850e915b 0x12d2458c3750581) (w 0x12d2459c2c1063e 0x4241e748b58a0a 0x840508008916f 0x22e616883908043))) (q (q (w 0x1212316c4a50c59 0x10e424448bb83ae 0x22fe14b851a917b 0x18ba460c2d10651) (w 0x103c160462f8956 0x230e215840f8826 0x2262462c2f90d05 0x12e244cc01d0406)) (q (w 0x17c19448c7840a 0xdcc1b484ce9193 0x19d2466c4391197 0xcaa3acc33b0eb2) (w 0x1cc19348cf80e6 0x234e1b4835691a3 0x108a46ac23d0a49 0x11dc28b442387d2)))) (q (q (q (w 0x145e1b8872688ef 0xf6235dc4d90d75 0x1492393c3df014a 0x20ac1da48d78542) (w 0x236e24887ca91b3 0xca246ec1a308a9 0xda439448df80f2 0x109435f83cc8e53)) (q (w 0xf4c373837e8d7f 0x2c408d814686ff 0x6c60de81b08dcf 0x1f6e40084390fb5) (w 0x1342470c2eb0581 0x12e2471c22b09c6 0x41c0a948e583d2 0x23a616482c091cf))) (q (q (w 0x1ac19446cd8d9a 0x100c1ee48eb85a2 0x23be182832491db 0x94a41ac8350a15) (w 0x135c13184c10dee 0x1c0a37bc50b0a22 0x114c22d845d033a 0x23c610984b88e07)) (q (w 0x23ce160837107b9 0x8ca47ac09f0011 0x135426788f7847e 0x23ee1a784d491f3) (w 0xd3c267823f09a9 0x23f411984d491fb 0x1d7447948fd869e 0x116c0de81ac91e7))))) (q (q (q (q (w 0x45c0b148ff88a6 0x1cdc1b483909203 0xf423f490385a2 0xbac22c403d8912) (w 0xe3c3ab88f2920b 0x241e167845a91e7 0xb02484c2e901f1 0xb3c47f490b8596)) (q (w 0x243e2b884c4921b 0x93a262c2250989 0xb3c1944911844a 0x24561c383289227) (w 0x3f248bc2cf08b1 0x7c22d49198382 0xb2c1c8491b803a 0x247e191803c923b))) (q (q (w 0x2486001800701c9 0x1152491c36b06b1 0x1d433c492588be 0x24a62de8430924f) (w 0x1b2a482c2c91209 0xb9c16b492b8592 0x24be17282d6925b 0x66a498c4690969)) (q (w 0x8ec1448481092e 0x24ce28787550d56 0x14941ea882f0e9d 0x134414482850912) (w 0x1432142c4df099e 0xa14470c6ab11c2 0x134426780a71266 0xa1c119428589be)))) (q (q (q (w 0x148c18c823d090e 0x148a143c4950a42 0x8ec0cd8497053a 0xa7628787550d56) (w 0xa1c14e88cb0509 0x137c26884cf014e 0x6fc25d84a0850b 0xbac2868279032a)) (q (w 0x238c24088330582 0x29c14288e10512 0xa1e46584d1099e 0xa76240831b0911) (w 0xc6c43180a70f59 0x12e422d846e890f 0x7641c381fd040e 0x11fc17e83010e9e))) (q (q (w 0x65c0cc850d090e 0xa7414482330d56 0x133c05382870576 0xe020fec8cb09a2) (w 0x5c42ef42878196 0xf7a144c6450c1a 0x1092180c2fd07fa 0x124c240438187f2)) (q (w 0x1bb43cf861688df 0x129c32544878c62 0x121c36b824e8ddb 0x116c0ce84a70c62) (w 0x884183800905a6 0x41c30244878882 0x121c25386630c2e 0x8400b80f902ca)))))))) (q (q (q (q (q (q (q (w 0xc1c00482d308b6 0xa2c30d82790296 0xd241b782ad0556 0x1d0c16088730b8e) (w 0x122414e846f04c6 0x75424081f303e2 0x143c11d819b0d56 0x29c0fe850b0eaa)) (q (w 0xa22010c4d1099e 0x1da2145c165011e 0xaac30f44878196 0x134426780a70d56) (w 0x754237802108ca 0x143c11d819b0d56 0x29c0fe850b0eaa 0x1a9a010c4d1099e))) (q (q (w 0x14020fec4d10b96 0x10e422d423b8b8a 0x1a9e21c84548b8b 0x13ca36bc36b06ad) (w 0xac07c44f38e32 0x1c6624e88f08057 0x1d0e0e884970901 0x1822278c4f309e1)) (q (w 0x12da279c3e907d6 0x104c2184609891e 0x1da61f487788eab 0x13cc2fe83f90ccd) (w 0x21ce26f852289e7 0x188a2c6c58d113d 0x84c0cd44f389e6 0x7442374623842e)))) (q (q (q (w 0x238e09083de91c3 0x10aa499c06b0011 0x66a49ac8cb0b8e 0x3e249bc21b043a) (w 0x1fac3874939805e 0x11ac42147eb891e 0x210e42185109277 0xf7249ec4ed0a41)) (q (w 0xbac239493f8246 0x183a4a0c509038e 0xb94343494387d2 0x119c22a494585d6) (w 0x25264318008928f 0xb022cec39d0b39 0x7624a5c49108c2 0xb024a6c1a70552))) (q (q (w 0x97c1c8494f88ca 0x254e181832692a3 0x17be1cc839d0bdd 0x17bc2fa839b0cdd) (w 0x19541d085ea8bdf 0x23da2f5c5ef0cb6 0xe3c267809f04ba 0x9762e588cb068a)) (q (w 0xcec44f8891098d 0x17d623584ba8bdf 0x149a2acc5590b09 0x10042184585892a) (w 0x196e1d184328cab 0xb02337c0b30201 0x9d433744ef89de 0xea428b48919066))))) (q (q (q (q (w 0xbac17781008a2f 0xafc1e248f788e2 0xe2439443c58576 0x1b9e14c86e68e53) (w 0xa2a3e6c1670f99 0x2534130428b829e 0x172c27b84d0929b 0x9422881b092ab)) (q (w 0xb0c179837e804b 0x5d42fd41b1864e 0x1154407847282eb 0x14f42b5826a88a3) (w 0x926124850c84d7 0x1dc29ec0730011 0x255e14b85748ad7 0x256625a8321093d))) (q (q (w 0x13c624e84f110a9 0x13d242ac4130745 0x1dc44144f586da 0x256e1a787949107) (w 0xe3c1c982e50e59 0x25761ce889e8e5b 0x1e7235dc6bb0849 0x894128495f8606)) (q (w 0xccc487828284a3 0x243e1ef83d90206 0x19ce25684ab0ce5 0x1a8c4b0c1050bf9) (w 0x117c413496382a6 0x259e2db854e92cb 0x25824b4c4df0a19 0x1cf43ca49618222)))) (q (q (q (w 0x42408885f68e7b 0x25b608385f892d7 0x179c30580c10c6d 0x25c61a788f292df) (w 0x25ce17382eb0cfd 0x27c4bac3050011 0x16f41ba895b09a6 0x25c439289730582)) (q (w 0x1d761a783dd0eba 0xe3a4adc0cb04a5 0xc84250497391ea 0x25de2ca87e88643) (w 0x1ae2262c33b0989 0x1840a949798306 0x6a43d5497b8222 0x99c13285348353))) (q (q (w 0x1eae0cb82328a6b 0x1c9a4bec06b0cf1 0x6e4413497f8606 0x260e18187989303) (w 0x1a44c2c305064d 0x14ae086852a930f 0x251a4c4c45f0a19 0x262e21c89478346)) (q (w 0x263624882f90909 0x263e26a85cb06ad 0x11e628d847907a1 0x217a4c8c1d70911) (w 0x118425d485f857e 0x2c16f857a9327 0xc5c01b83670126 0x54421284270a32)))))) (q (q (q (q (q (w 0x173c09b813502a6 0x15b42a485390b4a 0x4141fc827f0ae6 0x118c304400b852e) (w 0x24e24e84b8806f 0x12ea09ac48f0971 0xfac45b413788da 0xd9e23484ba862f)) (q (w 0x11b618188610079 0x12e4379831f0581 0x99c0cf824e8a93 0x42e085852a833f) (w 0x104c127c3b50865 0x10da295c4310827 0xa122aac52f0aaa 0x17c4a942858872))) (q (q (w 0x19403185308b4b 0x1396272852480cb 0x10c22a4c3710a91 0x11e4140460987fe) (w 0x78c0f6848488f3 0x265602b808a916f 0x265e12282410a45 0x10e44ccc2271009)) (q (w 0x1fc638b87f09337 0x9cc23283c10a21 0x26760c684308783 0x25ee1f4875b12f5) (w 0x12ea2d3c45d0b4d 0x1514089499f88c6 0x12b430d40018002 0x1516255861a8227)))) (q (q (q (w 0x1e1606587850f3d 0x121228cc3e90a31 0x1d6c43644998932 0x2686251864a8eb7) (w 0xca4d1c5450c91 0xcec3f449a585de 0x269e23384588fd3 0x1d6e1ca875b0c49)) (q (w 0x16324d4c4ab0c91 0x87425d458d87d2 0x1c742f449ab88d6 0x11be0ea846e8e3b) (w 0x143a4d6c2af0c35 0x11fa4d7c4ed04ea 0x123c32449b18f8a 0x26ce25384ab0c96))) (q (q (w 0x12ac30b848f0c29 0xc2424249b5894e 0x250e4a186188613 0x26de30281070cc5) (w 0xfce1fb83f30afd 0xfde38985710989 0x192a25bc1b9096d 0x117c2884571909e)) (q (w 0x194c06586288aff 0x194e10d89948c53 0x4c2427c23f0335 0x1882098c003000a) (w 0x5124cac61f0872 0x267a202c405016a 0x87409b49b9843a 0x26ee0288088826f))))) (q (q (q (q (w 0x15c0ea849303e9 0x26f6256861283ab 0x26fe13a84e30a1d 0xee44e0c0b501f5) (w 0x89419d84c68773 0x7d602b81f49387 0x7be15381ef0289 0x133c26880a70d55)) (q (w 0x9de13b819a854f 0x191a355c1130c8d 0x1b7413649c5895a 0xcde19b857a84db) (w 0x17ea36ec16b0bf5 0xe5445249c787d6 0x272624d87ca914b 0x117c28888db1065))) (q (q (w 0x78c0cd48db84e6 0x239a4e6c1c31397 0x1dc22b2c3eb0aca 0x5c44bd49cf82d6) (w 0x5be0b785e882e3 0x25ee45e81e71001 0x13a4e8c48f111d 0x44433349d38632)) (q (w 0x4442ee49d58c7e 0x5540a880610bc2 0x275e15f83c88bc3 0x174a4ecc2cf0721) (w 0xb3c36384b90636 0x6de0db826a93b7 0x9ae3b886750bf9 0x27760d281c308a9)))) (q (q (q (w 0x18de2f3839b0c6d 0x752190c1f30641 0x66427841d58436 0x2e0b5800a89e3) (w 0x15920eac29b03a9 0x79c0cd416b82d6 0x10cc3e183c68acb 0x17660b685d893bf)) (q (w 0x17622ebc5d70bc9 0x277a2ecc5d702ce 0x179637d84331156 0x1bee24281ff064d) (w 0x9fa455c34f07b1 0x255a4f0c297020a 0x184473495787e2 0x177631c85f90bba))) (q (q (w 0x175c2fb81730bb5 0x258430745d78bb2 0x177430545d992d6 0x17760b7860c8bb7) (w 0x192a0bcc1790bbd 0x202c28c49e3894a 0x1a41b1451987d2 0x279609087e69017)) (q (w 0xf7c19983e30f41 0x5e42f447a187c2 0x2b40c380f693cf 0x1b7636e860c93d3) (w 0xf724e3c9c70c85 0x1bfc07b49eb8816 0xbc04446ff81f6 0x27be157861e93db))))))) (q (q (q (q (q (q (w 0x186a4f8c4a90c91 0x27c432349f38ce6 0x1ef602687bc93eb 0x1efa2dfc5bf0581) (w 0xabc35547bf860e 0x1c340f284f093ef 0x124439a49f993a2 0xaec18d873493f7)) (q (w 0x1a8a4fec5d3064a 0x12b44d649ff8daa 0x8fe11f88d49403 0x3f246ac48b0ff9) (w 0xc9207ec2e505d2 0xfe42fd4a038ffa 0xa5c35d4a058ca2 0x282607e82d6940f))) (q (q (w 0x282e05180a509a9 0x177a506c3690581 0xcda0bbc5fb02ee 0xbdc1da4337867a) (w 0xf4169843c867b 0x283e00183030e12 0x14481835b0e6d 0x11644a0826086b7)) (q (w 0xca24a0c907099a 0xd4c26a4a11808e 0xc6c40c4a13845e 0x1c41b14a15857e) (w 0x1f1e3e3800886c7 0xe8a50bc2f70745 0x12441d14a1985f2 0xea450c86c70e6a)))) (q (q (q (w 0xc1c3e34a1b8856 0x6b250ec2b70d8e 0xbc43788201002e 0x5e23084bb08b2) (w 0x171c3dd887f0fb1 0x287e03881628f77 0x22404681eb00b9 0x7ae485867e80bb)) (q (w 0x117c22a81b90be9 0x1c74312467f92ca 0x242e4d086488e3b 0x259600f801b0721) (w 0x1654510c111079d 0x59c3064a238cea 0x1eba0b3c5fb0bd2 0x11ac4254a2589c6))) (q (q (w 0x95e04f82569097 0x1212513c2b30c35 0x6342194a2983b2 0x1b7636e86449457) (w 0xe3c47c809f09a9 0x264e10c8992945b 0x28be05680d101f1 0x1912435c2bb10d5)) (q (w 0x25dc2ed49e793ce 0x18e431f85f90c16 0x182e0d189a68bb7 0x10ca0c2c1850865) (w 0x1c142bb497782ca 0x1c142ba495792ae 0x16541e8457584fe 0xeac19e885a8e0b))))) (q (q (q (q (w 0x1d3c271819a867b 0x124c45b84b8934f 0x28c63688384916f 0x25b2519c7410855) (w 0x1b1a4b6c1510cea 0x91427a4a3585ee 0x51227ac7af0afe 0x91413c4a3780a2)) (q (w 0x9e61d68432848b 0x22e251cc0690651 0x4140a948b981be 0xc00380e29477) (w 0xd9404a857a947b 0x15ee1a885e286cb 0x1db2472c49d11c9 0x5420f6c7cb03da))) (q (q (w 0x25605e80f1012a 0x22205ec06d02c5 0x1a44dd413d827a 0xc840f8814c9377) (w 0x59421841f18942 0x61417287828643 0x29062268324947f 0x190a521c2e50ea5)) (q (w 0x5b42f44a45913e 0x29260d3845a948f 0x1e12525ca3102ad 0x228a526c225020a) (w 0xcec1e94a4f8b1e 0x143c120852494a3 0x23643d74a5389da 0x7fc4294a5588be)))) (q (q (q (w 0xc0c4a98489010a 0x214e49585d283ff 0x24c416087cb0f69 0x41c36a85aa9257) (w 0x2966042832894af 0x296e2f480c30c49 0x77e0f081df0501 0x9520f0c4111045)) (q (w 0x12744234a5d844a 0x1e94426843e908f 0x27fa3d2c46b0dd6 0x7b40cd484d8222) (w 0x1ebc3d284ed13ff 0x127449d885094bf 0x214625a85110a16 0x224e428846b1125))) (q (q (w 0x2146428846b0335 0x10f4386821313e5 0x21440f188e510e6 0x27d2428c8930972) (w 0x100c2924893891e 0x143c44989969277 0x214652f885109da 0x9ae135896d0c71)) (q (w 0x73a3efc39d0fbd 0xfc18782f50ab2 0x9fc51083d303ba 0x16e429d85870506) (w 0x73e08884c70b76 0x10c20eec2ab0c35 0x109217ac6b9081e 0x6fc047430f87d2)))))) (q (q (q (q (q (w 0x224e02c808e8ab3 0x94a4b6c9ed0581 0x90412441f983f2 0x27b6226850a8493) (w 0x14423c6c78d061d 0x1b22122c50b048a 0xb243a94a5f8306 0x28ae1de8a2a94c3)) (q (w 0x29964ce8a638d96 0xca217ac18905e9 0x115e22b8a679132 0xa1c12884fb0989) (w 0x1b3c2cd85690196 0x16de19d85970b6e 0xa0424581cb0909 0x18c2534c297117e))) (q (q (w 0x1364362462d8c5a 0xca417285bc8c63 0x26dc1e846c5864e 0x26de1f183ff0cc6) (w 0x4ca535c54d0dca 0x3ba099c0ab06c2 0x2ac099835f00fe 0x5407a803080ff)) (q (w 0x116419481bb0106 0xb24219851105e2 0x10ca00ac3bb08ca 0x10c403780318d8a) (w 0xe0c314860e8107 0xef449440ab9146 0x17f43dc85f881df 0x3bc21940f58bee)))) (q (q (q (w 0x113441586ec81df 0x28ac3da887d1362 0xedc18f83ad0f86 0x20c30d899d0866) (w 0x20e041861b1352 0x9f2099c16f0c89 0x5be2b785d108ee 0x94213ec6c313c1)) (q (w 0xd7e1c182f18ac2 0x1d1442843618186 0x79c23e81da8777 0x24aa0edc20f0f7a) (w 0x79424043bd8922 0x28c40a844778a4e 0xca401281da8bef 0x1bc25d84b9064e))) (q (q (w 0x2642012c2af0432 0xc0c43041db860e 0x156e04e855a8bfb 0x1ac2307c1871271) (w 0x50a314c1350386 0x4e409e46c38236 0x13ac39d85108273 0x28c4436413d8a1a)) (q (w 0x4cc308473b8196 0x291432045dd8bba 0x1f0e4a186108f6b 0x21e0b280870511) (w 0x9be13784e31311 0x218613983bf0a21 0xe6c494c0c30705 0x9f613e87709257))))) (q (q (q (q (w 0xf4407a82970ccd 0x15342b786e504fe 0x1b2a07ac96112c6 0x10cc3048431115a) (w 0xd4c06d839284ff 0x128c3244771859e 0x250e199873a9273 0x258e15e84eb1275)) (q (w 0x23b24c8c3990849 0x502476c2bd0686 0x27ac36e49b19472 0x18340b485de93c3) (w 0x3a40994a458bf6 0x208e20388228267 0x20a50ac31f1429 0xc4d84083831a))) (q (q (w 0x2ae1be80aa831b 0x1fa4a0c9410bc5 0x1b4193407f82e6 0x250616789409363) (w 0x244a11dc3990475 0xcec511491b9236 0x95e12b84d294db 0x12d2537c23f0335)) (q (w 0xa7424884b9139a 0x7be0f78146939b 0x118e23184b708a9 0x8c61a9823109a9) (w 0x28ba25bc0d113d1 0x3440544a718d12 0x29d627388d694e7 0x248e1ef892307c1)))) (q (q (q (w 0x80e101844f0975 0x1212186c30d0b05 0x16840ec85d10fa6 0x1944187819507d2) (w 0xabc2ee81af09ae 0xe5413084d30d6a 0x1dc411782b101b6 0xd4c00284db0552)) (q (w 0x12220d7c6430c8a 0x1632227c47f0aca 0xc144f245658736 0xf4c36082828b07) (w 0x10aa35ac33b044a 0x295446c80151162 0x1942360c45f1056 0x1c3e1f183e90e1e))) (q (q (w 0x22ca3e9c2b10511 0x5dc322482b86e2 0x17d610b85f482ef 0x8627187a90041) (w 0x113a458c2110511 0x283426948b38042 0x8fe0cd84e7047e 0x23661638a110e61)) (q (w 0x1b6c160849b0a4d 0x84410a819a93cb 0x3be07786828423 0x196a10ac0ad0d85) (w 0xa5c23c46c38f36 0xcf619e8a3288f3 0xd4c3b8843b09a9 0x15ac2a24771845e))))))))) (q (q (q (q (q (q (q (q (w 0x20da2b5c6150ee2 0x26b23b8c45f1056 0x8944ab479b894e 0x167619d859c941b) (w 0x1c12508c4ad03b9 0x195c2f887cd020e 0x17c6309865f0c02 0x17cc4db85950f99)) (q (w 0x185c30286590cc6 0xb1c0c285f1094a 0x28ac19486c505e6 0x10541f1806f0d06) (w 0x616365861f07fe 0x1b2c17386b113e9 0x17c6102861a8b2b 0x184a2cac5950d3d))) (q (q (w 0x17ce32f86010ff2 0x57c2f984ad0be1 0xbcc02f827f02ca 0x174c1928329026a) (w 0xffc208841507c6 0x29ac47346018b2a 0x129430286630c2e 0xffc20a83e30be6)) (q (w 0xc94179861f11be 0x18042ca832900be 0x59436485d68be7 0x187c0c288df0be6) (w 0x61620a85950c02 0x90e07f824301f1 0x18e4083896b0bf1 0x1b443ef410792c2)))) (q (q (q (w 0x175e3eb81508b2b 0x1b2a2f9c49d0e2d 0x85c01b45f988ca 0xca402387c6842f) (w 0x20e2300c2b70d8e 0x125c23b4605897a 0xef615f83bc88ef 0x282a309c3670581)) (q (w 0xe9c1c746178872 0x232c4b943a7868a 0x139230fc3450b96 0xc6436344e5882e) (w 0xa9e153850e8caf 0x196642e8a430581 0x19d432fc2ab0c69 0x12c428146638aa6))) (q (q (w 0x198c2d485c90852 0x129c30d864f0e3a 0x1b442b886508da3 0x16a42e4830f0a06) (w 0x1c7432783a10cc6 0x189405f84210266 0xe400045718bd2 0x2541298251001a)) (q (w 0x150c2b486a902a2 0xe0428085c90aa6 0xe84358865109b2 0x605f84210266) (w 0x2fc2b482510cbd 0x177c39385808073 0x192c350830312a6 0x140c1f1845d0002))))) (q (q (q (q (w 0xe42d485c9084a 0x193c1d085710c86 0x1084099871d0c4a 0x12c432540018bd2) (w 0x136422e86510d62 0xe842e486fd0a06 0x18c17183648073 0x3cc0788253001a)) (q (w 0x150c2b486a902a2 0x109418980390aa6 0x108409983a10852 0x7e43544039817e) (w 0xe42d485530ad2 0x17a405f80010c36 0x638e86250c9e 0xb3c01cc87d0d11))) (q (q (w 0x27ea078c9d9012b 0x3c434483b10766 0x22fc508863481e3 0x1834473854d0ba2) (w 0x17ec321838f02b6 0x157c0b283e306d6 0x196c328842b1186 0x124424783a30582)) (q (w 0xc9c02f84850916 0x44a079c6c70c8e 0x1b1c32383270416 0x1f2414040f381e6) (w 0x4d4314821e83f3 0xd54092871a8503 0x1dc30d43138e66 0x7c2e28647095a)))) (q (q (q (w 0x10c403401f803a 0x10a600f871b06cb 0x24258c0730225 0x10a600f842906aa) (w 0x1c6a2a1ca2b0e81 0x7c258800906aa 0xedc48487408963 0x1b740b387530f6e)) (q (w 0x19422afc69102ca 0xe54327885114d2 0x22fa2b8c4251322 0x1abc3a9874111aa) (w 0x167c34f85710c8a 0x15342a5856f0ba2 0x1a441f1855f1476 0x26c04e86350606))) (q (q (w 0x10c0048355024e 0x10a42fd84b10206 0x18341e5801f00be 0x1c6a214c4410626) (w 0x1c2c00483550c2e 0x7c21486470872 0x19041a7871a8853 0xa5c40644b18852)) (q (w 0x100c1f186450ca2 0x290c348855f0f6e 0x1d3426b83950cb2 0x26c04e863509a6) (w 0x242fd81270146 0x7c258804306ca 0x10a4320834f0626 0xe8c45488c28087)))))) (q (q (q (q (q (w 0x7ba04dc20b131a 0x138c10286130af2 0x1bf432784df09c2 0x17a404d86450322) (w 0xae2051c06f09ae 0xc5c196832f00fe 0x1534372854702d6 0x4440ab854f0a82)) (q (w 0x196c105898c80ff 0x17ec0c7807f0c8a 0x12f403785df0146 0x1a142f4809106fa) (w 0x18d408881570a9e 0x183402f80430c86 0x2844256869f0c36 0x26406d84d30c4a))) (q (q (w 0x2ec06c881711ea 0x7c00483530c8e 0xdcc26f85be80ff 0x1094187870f0ca2) (w 0x2661ca80f30c8a 0xb1c1c7816d0d3e 0x1bc08940a38726 0x152c2cf80a30bbe)) (q (w 0xc8c323805f02ae 0x7c00483530726 0x18d402186430222 0x141c0d740a38bd2) (w 0xd4c11784d30792 0x36c07989e281b7 0x8bc05484d306f2 0x17a405180bf0c4a)))) (q (q (q (w 0xc8c163838f0c8e 0x241a9807f0726 0x1a7a051c043003e 0x1fc1c780a301e2) (w 0x1fe00f800906a6 0x1fc30680790d55 0x192a03fc6471422 0x152c198859f0132)) (q (w 0x191414481530ede 0x2662ef860d072a 0x10c095809b13c5 0xc8c04c82ab00f2) (w 0xe4c03c806f05ca 0x29404e8103071e 0x17c039800900fe 0x191c0218643003e))) (q (q (w 0x269200fc6470226 0xbd452340798392 0x254c321407f8bbe 0x32c436867500be) (w 0x26e26c84c48133 0x28e46689450581 0x268a04cc0990c69 0x19e432340a9855e)) (q (w 0xabc30d806b095a 0x1fc52240db8012 0xcec42687d300ff 0x1eb417983030c86) (w 0x18d432084390c9a 0xabc30d80610552 0x116c158860d0bbe 0x280432382d30356))))) (q (q (q (q (w 0x186c4d4800901b6 0xda407c40db855e 0x3ce17c803c81e3 0x2652093c45f110d) (w 0x4ae0938885055e 0xb4c0958753087d 0x25041ad412b910a 0x6ac00187d11022)) (q (w 0x6ae15885dc82d7 0x6be001800501b5 0x49e093812b02d6 0x4ae0d783ab1171) (w 0x15aa0b5c01b0a59 0x88427985db01ea 0x4c405b8261028a 0x1ecc15487a90a12))) (q (q (w 0x186c444843b096a 0x21f418d831d0356 0x740c882f305ee 0x21fc02f807500ee) (w 0x20bc1d983af0666 0x240c46088eb0f32 0x22e406f82d10e6e 0x4ac0938005035e)) (q (w 0x192a05bc12713de 0x37e32285df0e8e 0x22ea078c36f01e1 0x27438d40f5860e) (w 0x1fa42fd41278142 0x4c61d689768257 0x29120c8c6dd02ce 0x6ae0b386dd0106)))) (q (q (q (w 0xbec02987bd009d 0x1cea029c0690eee 0x11ca0d7c2c300be 0x58a0e4c2ef0392) (w 0x244a130c11700ce 0xe2c47c429780da 0x299c48342b991fe 0x95c28742ef859e)) (q (w 0x95e1a284e1071e 0x22dc25c86fb03b1 0xc4e4c682f90922 0x19d21adc46b1085) (w 0x5f41304365817e 0xc5e18b860284c3 0x28b21b9c9ed0719 0xe4a1bec38d089a))) (q (q (w 0x133c269844d013e 0xdf422682308793 0xdf61e48505071a 0x263a1e4c5870799) (w 0x62c3614429844e 0xe061cc838088b7 0xa0614088e509e1 0x24a2235c26904a5)) (q (w 0x1dc19544b1873a 0xe0a168c30305a2 0x133e2a786cf0d3a 0x73a0e1c1c31115) (w 0xb3c43e44df8676 0x13ce46c800889c3 0x10aa283c72f031d 0x1b2c2154509830a))))))) (q (q (q (q (q (q (w 0x12d423d84548a5b 0x113425984808a83 0xab404681d90a82 0xac44dc8019035a) (w 0x25f403683270ca6 0x193200cc7831016 0x95c16044b38b8a 0xb1c3c14547905e)) (q (w 0x23ec326455f8582 0x15c61ff88528ad7 0xf722bcc0bf0bd1 0x1d9451d45c587fe) (w 0x5a6030810502d2 0x27f226ac4d50c99 0x1152238c47105ce 0xb9422c45db9302))) (q (q (w 0x10442b8465388ca 0x7b4512819a8ae3 0x11cc0e381008cbf 0x17d430d41c78392) (w 0x1ffc27487628393 0x17d6371864c89d3 0x1932010c4390041 0x89c326434f869e)) (q (w 0x8ae115864c844f 0x1932116c22d0c99 0x139c32644e389c6 0x1346268864c89cf) (w 0x1932269c4d30c99 0x1a9432644398872 0x10fe25e843e8cc7 0x1932265c4cb0c99)))) (q (q (q (w 0x132432644cd899a 0x8d625e82348993 0x19321a2c3450c99 0xd3432643498692) (w 0xd6625e8358869b 0x19321aec4bd06b9 0xd4c326435586aa 0x8be117864c86a7)) (q (w 0x10f234ec7250c99 0x12f439f443d897a 0x1a963a8864c8d43 0x1932354c7c10c99) (w 0x12f43f646c38ffe 0x1b8e25e87f68da3 0x193237ec8030c99 0x171c32646878d0e))) (q (q (w 0x172e2e5864c8b8f 0x1932382c4bd106d 0x2004326425984b2 0x1cde25e88188e4b) (w 0x193239fc74f0c99 0x211432644db89b6 0x1d3625e881a8e8f 0x19323a7c4bd0fe9)) (q (w 0x23f432647519076 0x1dbe3ed864c8ecb 0x19323d6c4bd1069 0x7f432647b3926a) (w 0x1ede4aa864c83fb 0x1932278c4bd09e1 0x97432647c190e6 0x1f26402864c84bb))))) (q (q (q (q (w 0x19323e6c9690c99 0x1d7432647d791f2 0x1f6e4b8864c8ebb 0x19323efc99b0c99) (w 0x1ea432647e99332 0x1fb64c7864c8f53 0x217a142c2850c99 0x22f432647f5897a)) (q (w 0x1fe64c5864c8fef 0x19323ffc97b0c99 0x284c32647638ec6 0x1eee3dd864c9003) (w 0x2852401c4bd13f1 0x12f44114805897a 0x203625e8a0e900f 0x1932408ca0b0c99))) (q (q (w 0x7ac32648199156 0x13d625e84f483d7 0x19320f0c4bd03c1 0x1bac326481b934e) (w 0x1a9e353864c8dd7 0x1932137c26f0c99 0x12f4491482390e2 0x20de53a864c906b)) (q (w 0x1932118c2310c99 0x22cc326423f847e 0x1396272864c9073 0x19323b8c4bd0ee1) (w 0x185c32644298852 0x28e051864c8c2f 0xa02021c0430c99 0xae43264281897a)))) (q (q (q (w 0x95e12b864c8573 0x193225ec61f0c99 0xa9c32643a7874e 0xdf61be864c854f) (w 0x193200fc01f0c99 0x197c32645478a8e 0x197e4df864c8c3f 0x1932274c4e90c99)) (q (w 0x150c4ce40218042 0x4241f884788a87 0x149424d84ee87e3 0xe6433244798a4e) (w 0x2c40a544ef8cba 0x1d7c19d85948163 0x165615d89d68a4b 0xafc17e84070e6d))) (q (q (w 0xf641b487368c9b 0x14a645a852886d3 0x197a120c24104f5 0x62c219427b877e) (w 0xd6c23482448cbf 0x186c38689a88ccb 0x12e43afc2131396 0x10ea231c46309ce)) (q (w 0x12743fe87170ea6 0x6643af47fd8806 0x1ff424e84b9032a 0x13c23afc49d0fe6) (w 0xa8c27847fd91ca 0x20ee20882c089e3 0x1b6a421c4ab144d 0x210c32448459262)))))) (q (q (q (q (q (w 0x214424e85289087 0x14a624e88450546 0x13c238cc71913e5 0x1c5c4f244f18a52) (w 0xa8c27884e50e32 0x17d44e244e5893a 0x4d410989cb0c36 0x13c40ca819909ca)) (q (w 0x23c430d44e5893a 0x191c24e84ad09e3 0x1ff424e87ca8a53 0x290423145298a52) (w 0x1f0439a84b50632 0xdd420d852910d6 0x7a4293875f0a46 0x24e272849d0126))) (q (q (w 0x17cc3654185830a 0x12743f98093030a 0x11c404084ba8127 0x19ac04e8143064e) (w 0x66c44888ad0486 0x123c24e851f0616 0xbc056840b000e 0x27636d81370832)) (q (w 0x86c47b89970335 0x1c5c25c84b51262 0x1b6c0b28137013a 0x2762ee80ad0512) (w 0x23e10d8057011d 0x24ca04ec09d0db9 0x594145808d00a2 0x177401786dd013a)))) (q (q (q (w 0x26cc4cb41378512 0x66c05988ad0202 0x4dc10c821d0c36 0x1774017808f0816) (w 0xb040b286dd0512 0x23e36e8419082e 0x185414482190a89 0x106416086f3102a)) (q (w 0x4de04786dd082e 0x265a046c5810119 0x24dc30d866f136a 0xbc09b808d0432) (w 0x2740b282890bba 0x105c20c808f0582 0x119422a408d8dba 0xb0421a84490c8e))) (q (q (w 0x1c74076819d0bde 0x93412882550c86 0x20c4334408f844a 0x270c1c28435088e) (w 0x17ac32e82c10676 0x163c2da87b50736 0x296c04785670ac6 0x1892047c641049a)) (q (w 0x18d4047809d8562 0x105c20584190bd2 0x1772047c4150bba 0x23e20a808f055a) (w 0x17a4322855f02f1 0x106420b84150bba 0x5d4322408f811e 0x28fc2ef40ed8bd2))))) (q (q (q (q (w 0x17ec2f486cb02e6 0x23e04780ed02ce 0x23c0b286b91075 0x23a09bc177081a) (w 0x4de36e813714c6 0x1f6a0bac5c513c1 0x1d942b58811013e 0x61610c876c82f3)) (q (w 0x9120f4c2750335 0x1cac32842198f4a 0xa2e299828884a3 0xc6646c86970649) (w 0x1b52206c2af00f5 0x1e4c33944178222 0x105e20b86748833 0x22e419480470819))) (q (q (w 0x18d2206c3250712 0x103220bc643082e 0x106430d440d9472 0x10343e382af0833) (w 0x2841c488b9064a 0x106e0b58008881b 0x36e20680a101b5 0x6ac32a828b0655)) (q (w 0x118e0b28003060a 0xa2402887490289 0x6ac0b280030516 0x104025814488e3) (w 0x5942168470893b 0x234c36b835706de 0xbcc20b446388c6 0x183423183330176)))) (q (q (q (w 0x28420680db0552 0x118e2a2863c882f 0x2712238c8cf1345 0x11c419586810fee) (w 0x233c30d8003058a 0x103406d835d082e 0x36e06d88ef0142 0xc9c1c2805f0d15)) (q (w 0x190418282c30666 0xba44dd8288881b 0x5940d585830802 0x6ac2fb42e9881a) (w 0xba41ef81030242 0x190418282c30666 0x36c1c5860d0176 0xba60c38a368243))) (q (q (w 0x40c17482a904d5 0x1fdc054440d82a2 0x6ac24e82e90092 0x16442a9840d02ca) (w 0xb0c1998641070a 0xb5c1ae836f0dae 0x10aa024c357057a 0x1782174c6d711a6)) (q (w 0xabc320861b1462 0xaa414482c30666 0x2ec090804905d2 0x28401180e30c1a) (w 0x8c00480db0716 0x18d2011c0a101b6 0x5ac073404984a2 0x1afa06dc0230142)))))))) (q (q (q (q (q (q (q (w 0x160419440e38732 0x48606d838b0142 0x4840a080a10a79 0x48606d838b01ae) (w 0xca2128c3190011 0x48606d838b0242 0x28409082b701c1 0x8e06d83890046)) (q (w 0x183206dc1f70281 0x28420d40018002 0xbec020896c81c3 0x234a020c069058a) (w 0x25e421984310e82 0x48605080e50306 0xe2c219815b0651 0x4820adc0230712))) (q (q (w 0xac4011815b02d6 0xac401141218046 0x60e1ea86d682b7 0x23fa072c16b01c9) (w 0xacc486416b8566 0xade0ad802301ba 0x3960ad80a101c9 0x10fc15b88df0831)) (q (w 0x3941c580dd0142 0xd1412842b78046 0x39406e838b056e 0xca2128c0230142) (w 0x37400442b78716 0x284128830701ca 0xbdc1ab40dd8046 0x4241e940e5857e)))) (q (q (q (w 0x42632e85ff0c76 0x37406980a10f25 0xfac07142518046 0x151433086030cf6) (w 0x1ebc31040e38c3a 0x127407182a70876 0xdb415682b302ba 0xd741ab830b06de)) (q (w 0xbcc09083330e52 0x3940c1815b0c82 0x28401180dd01aa 0x374069897504a2) (w 0xc9a06ec0230142 0xc9a071c02302c2 0x6c37040dd81ba 0x6e01180a101ba))) (q (q (w 0xb0c1c583850c81 0x44a06ec3330176 0xadc49040e58566 0x8c070807102b6) (w 0x38e18280e28227 0x4242a283170c85 0xab42c586350dca 0xbcc24e82b301ba)) (q (w 0xdbc1b183270652 0x35407183570dae 0xccc07080710226 0x59409080230142) (w 0x274c0a4401b8036 0x30c235402380aa 0x2861c3892e80ab 0x21ec06ec82f0fc1))))) (q (q (q (q (w 0x10e441680a281c3 0x1d1443d874e81c7 0x11b2084c7e1091e 0xeac3f041138872) (w 0x52603b88c08243 0x10aa0adc0e304b1 0x272c09a415d8ae2 0x10e43c587df0e1a)) (q (w 0x89c0fe894c82c3 0x21a43f341838332 0x287450c86c683fb 0x96621c87b084a3) (w 0x208a153c4390f65 0x83419442b7869a 0x10e447f820d8966 0x96c26a42c584b2))) (q (q (w 0x172a174c4b30872 0xb14259843904b6 0xc2c4a883568617 0x10e414e80a305d2) (w 0xba600382c50966 0x252c23982bb0edd 0x89c3d487e90b96 0xba40268725089e)) (q (w 0x12cc34381bd0872 0x15f4321404d858a 0xf8c20a860d020e 0x10cc29382b102ca) (w 0x135402f87b70666 0xca423e819903ca 0x2401e81d9045e 0x96421c86930552)))) (q (q (q (w 0x13425982c5034e 0x141443f842a83cb 0x20e412d84d109aa 0x6f60de843908ca) (w 0x96c0b081830f6d 0x10e40de81e504be 0x13416286870966 0x172c11780088307)) (q (w 0x107432f8140837b 0x1cfc21582b10a3a 0x17d414e80a30c02 0x69c02681bd0306) (w 0x10e42598259058a 0x10e414e88e8809b 0x28c2154141809a 0x10e40a085c7053a))) (q (q (w 0xb243d982c08283 0x60e02684950872 0x1c940d3c2c90f89 0x60e02681830d52) (w 0x1ecc39281a70099 0xaa43c741bd8872 0x7ec42788270fda 0x1dbc25d873f0372)) (q (w 0xaec40782e70596 0x11f40c1804d0872 0xa9c0a081bd03ce 0x183439d86248373) (w 0xaa4218815f02ca 0xc7c161820901e6 0xb3c32082c110c6 0x6e4193805f0872)))))) (q (q (q (q (q (w 0x5040de847d009a 0x119c27b415f854e 0x206c22841e5832e 0x79639f845503ca) (w 0x3cc199866309a9 0x218c0f2820902be 0x20b416982cf064e 0x79c15381b90582)) (q (w 0x5040c181bd08fa 0x912026c439009a 0xd4447940f388ca 0xf7c39381288283) (w 0x57e03a88c08253 0x186a057c347015d 0x5b430641838ff2 0x1e320b6c5e90bbe))) (q (q (w 0xf9426e41b987d2 0x10e43db41bd87ce 0xb04051891c83cb 0x7ee21c891a83cf) (w 0x79c24a82f90e49 0x1b0a104c4390dfa 0x10e40038353097a 0x9661a2838e844f)) (q (w 0x25220f3c0a303ce 0x89e21c81fb044e 0x96e21c870b1225 0x81c0d681950f21) (w 0xdf426a86a7045a 0x241a982311002 0xa740fd822704b6 0x79e104843903ce)))) (q (q (q (w 0x82632287690c85 0x1d8a0bec17d1141 0x7d2113c4e909ce 0xfe450341f58546) (w 0x96e16786928463 0x62451781c501f5 0x264207dc0ad075a 0x1a3c28041898d1a)) (q (w 0x6bc3a941c58b32 0x60405e41af92a6 0x60648f816a817b 0x10c212fc0d903cd) (w 0x16d426240318062 0x3ec40f8032853b 0x21542184033945e 0x8dc17081bc81f7))) (q (q (w 0x14042818425061e 0x153c2a586850b3e 0x8de0a8876b0f0e 0x92151c35314e5) (w 0x53c08340258556 0xa9e0a781aa820f 0x5a2155c3050ee9 0x183431a85fb039a)) (q (w 0x160c02485df0c92 0xaa43fb86cd0592 0xc943de89870562 0x1cc30d83e10692) (w 0x1cc3558305064e 0x192a0b4c305064e 0xb240c641cd8f36 0x5a61558168831b))))) (q (q (q (q (w 0x23ba155c2af08c5 0x1fc14442bb859e 0xaec3bb883480ff 0x1c05485fd087a) (w 0x59a0b4c169060a 0x59436e8a4501de 0xaee039898481df 0xb160658a310f3d)) (q (w 0x1c400380030515 0x59432a42e9930a 0x1a452282e90617 0x1d02174c98500e2) (w 0xf7a0c6c2bb031a 0x2841924317860a 0x26f439d862c8143 0x23bc16183330c82))) (q (q (w 0x17c03882e9031a 0x5a415d861b130a 0x2e407e4319862e 0x63c15a86f5051a) (w 0x12ec2fe88b7099a 0x23bc1738319093e 0xc141ac80a10866 0x100402280690576)) (q (w 0xffc1fe83fb0e82 0x1c0738317031a 0x261403881690006 0x1a438d867280d3) (w 0xc5c0c682bb0c36 0x1d04398898500e2 0x19ca034c305062e 0x1a74363843d0bfa)))) (q (q (q (w 0x28615d861b060a 0xc94161873b0c5d 0x261402f82bb0c36 0x2840b4864105d2) (w 0x183418283e10666 0x264205cc98500e2 0x142c31986270682 0xc940d782c3125a)) (q (w 0xc7c32c860d0c82 0x12143fb85fd0992 0xf7c1f180b9008a 0x1c41a83e10666) (w 0x1c417480690142 0xc1828169130a 0xc0d7862a8007 0xf8419980b90c1a))) (q (q (w 0xba403480a10c82 0x5a4182898500e2 0x22001c3050eea 0xf72034c00312fe) (w 0x1c1c0b140a1869e 0x12443df83128173 0xa540ef851a81cf 0x108415985dc81fb)) (q (w 0x3a42ee416981d2 0x192400c8646831b 0x3a40b280ed0c96 0x186c25684a70a8a) (w 0x279c2108169031a 0x289a00cc42101d2 0xa240b4c64b094e 0xac40c0418d8842))))))) (q (q (q (q (q (q (w 0x1bd425d4181855a 0x77e191844d116e 0x3e40a386f50a91 0x117c03c82410baa) (w 0x6b437f81df08b2 0x5e164801680f3 0xbcc4e187ef14a1 0xcac32081030c86)) (q (w 0x1d40af8163101a 0x267a03ac63502ca 0x2b40b180790386 0x10d403a8009022a) (w 0x1d2c15986250872 0xab40bb828902ca 0x267a03ac2890fa6 0x1e40ef80f70382))) (q (q (w 0xacc08a80ad02c6 0xb4c0b2828902ee 0x24399890080f3 0x1f4c03a82d300f2) (w 0x1d60bb828902ca 0x58a038c0710171 0x1c400481150302 0x1e60b282b305a6)) (q (w 0x1f4c03c892702d5 0x1d60bb828900ea 0x2203cc0e50c8d 0x1d406980cd06c6) (w 0xa240c680791086 0x1d600c84210bd2 0x2203cc4390fad 0x19f205cc80b12fa)))) (q (q (q (w 0x200c29d86070aee 0x29441bf859b0732 0x113430b833b044a 0x18d4081854108be) (w 0x2406682ad017a 0x174321802d035a 0x202c158862510ea 0x642f481650566)) (q (w 0xbcc1618953124e 0xb3c320806d064e 0x17603a81690f06 0x17400480cd02f9) (w 0x1d4036880b124e 0x1d202ec0190bd2 0x75c18440758172 0x9a405f87868173))) (q (q (w 0x1b6c23c40cd844a 0x44431a40e58542 0xa412140f78c86 0x2d4160411581ae) (w 0x6361d2825682d7 0x130a0e1c3b3135d 0xaa0cfc19f0aaa 0x1c02015c3b101ae)) (q (w 0x17ea0ebc3cf0fde 0x2220b9c5df02e6 0x594344805900d6 0x1ae14480290dba) (w 0xb040cd82cd0df1 0x2220efc05900ae 0x9060b2802912ca 0x59412084330511))))) (q (q (q (q (w 0x10cc2ee424182be 0x57c0b282410487 0x57c0b282428483 0x103c09f802a8487) (w 0x2d40ef402b885a 0xa408a80ff01f2 0x90c06b802b0512 0xae0af81650482)) (q (w 0x59401584330db9 0xeb4035402b82be 0x5b2015c15f0056 0x59c2ee806b88b6) (w 0x59a015c15f0056 0x4741ed406b80d6 0x238c00440d786a2 0x3e636e802b01ae))) (q (q (w 0xac07fc0030011 0x2094344860e822b 0x102408a80d1015a 0xa2436e85dd01f2) (w 0x4740ba865081f3 0xac07f86dd06a2 0xbfc202896c81ff 0x17740b28051008e)) (q (w 0x29c208ac2890dba 0x4fe2048825005e 0x4fc0a3823d03dd 0x24056835114e6) (w 0x17740158165022a 0x1af428982890dba 0xac36e80f901fe 0x291207fc30b01f3)))) (q (q (q (w 0x3fc08ac1670a86 0x4940a040f981f2 0xac00440d981b2 0x36600180f901b2) (w 0x19ca07cc06d02ed 0x120c160829710ea 0xacc30d80f90eae 0x29407680d502ee)) (q (w 0x5dc05e80d9025e 0xc9a052c0ed01aa 0x29403381630096 0x59407680d502ee) (w 0x12b414b86688097 0x17a2033c2b30c36 0x6603380d50032 0x64130817d0011))) (q (q (w 0x66025802b00da 0x22404581c10069 0x19e08b8a1e806b 0xb3c1a98039087d) (w 0x191c2f1890d0fc2 0x279c015824d095a 0xac004809d0c36 0x279c06a80670566)) (q (w 0x66025801902ca 0xeb42f4875502e5 0x196c00c81650866 0xd2025c01902ca) (w 0x5941d483a3063a 0x1b44d884330056 0x12c00c813102ca 0xd6107861a8033)))))) (q (q (q (q (q (w 0xe32025c1b304d9 0x1c8c16380678036 0x5b413c82888117 0x1bc30d409d82ca) (w 0x2f6012861a814b 0x27425284ad0c96 0xb0204ec0190c8e 0x35604e84830cae)) (q (w 0x51206cc3b10c1d 0xb0406a8059111a 0x120c068816501b2 0xca06ac0ad013a) (w 0x59406a8289075a 0x64406880190056 0xabc31240338032 0x3663f0809c81ab))) (q (q (w 0x1b1a07cc2110c35 0xcc14540ff8b7a 0x6406c83ad0056 0x25da019c09d1226) (w 0xcc2ee816701f6 0xa8a00cc1650032 0x24331811b015a 0x1b742ee80190056)) (q (w 0xac145804e8067 0xcc028811f000e 0x13e36e80190512 0x27605982990285) (w 0x66c044c02d0111 0x14404e81d3008a 0x1b74019811f0512 0x1160b280190bba)))) (q (q (q (w 0x2d402082c70581 0xa6c0a180230083 0x13c02380890336 0x47c028809d008a) (w 0x177400c81650066 0xa32011c2890dba 0x47c0e982a9046a 0x15c14d82150012)) (q (w 0x6401581650332 0x8c14486dd0bba 0xce10e88928047 0x192c251880b0c91) (w 0x59434480338066 0x1774011819b005a 0xca022c6dd0512 0x8c0cd85dd005a))) (q (q (w 0xce0b286dd0512 0x4040df828b010d 0x1774016800702ca 0x11401980410512) (w 0x2740cd82890056 0x642ee86dd023e 0x12da019c02302ca 0x2740cd802d0ab2)) (q (w 0x59401980090236 0x1b742ee80190056 0x2ba019c0230512 0xb4160819b0452) (w 0x46c06880ad0c1e 0x164004868914e2 0xa24011803300a2 0xac0b285dd0dba))))) (q (q (q (q (w 0x3a403540238032 0x4c42f4402b8046 0x6415680230056 0xe4448a83928033) (w 0x2644148804a8047 0x167c38980fd04aa 0x152c2b785d10a6e 0x1e7c3c2854d0a9e)) (q (w 0x952015c2250196 0x152c096886d001a 0x259c04d400d8196 0x182c30d402d8d36) (w 0xb1422381ce8067 0x1162ab85ac8083 0x1492000c0010c89 0x227a023c64301ee))) (q (q (w 0x44411b404b85e2 0x442d888a2809f 0x16241f4833b09b2 0x146187859f0b66) (w 0x15e31c858d0c7d 0x1ae19d83e91445 0x190c06087590c69 0x22602b863a810f)) (q (w 0x1304112833b0c71 0x1b3c3da40af8986 0x32c3ac86428167 0x1a3c48840b58c82) (w 0x2972068c45d0a06 0xe6402840d98196 0x3a6065875880a3 0x1a6a055c3950155)))) (q (q (q (w 0x4061f480fb8312 0x103a08bc2c30e05 0x123c3f8411f88d2 0x211c388819a824b) (w 0x4be17a85fa825b 0x79c32041318bd2 0x3fa09fc0bb0196 0x3fe3f08109102a)) (q (w 0x4b401b81bf1231 0x271c05d86d106f2 0x443ac83e30e1e 0x193c02385e90732) (w 0x190443286350c8a 0x110423a848f01fe 0xb3c52489a2806f 0xbcc36788a6808f))) (q (q (w 0xcec351884d0a9e 0x1df4161837e8213 0xf9c08480631192 0x1d643bc80c50192) (w 0x18742a2867b0732 0x190419d82af0c36 0x10fc1558111008e 0x113452c4037806e)) (q (w 0x200c35881350502 0xdc13f80a9055e 0x193c1cc80b4806f 0x11e07f86250c8a) (w 0x78438b87450a59 0x3fc3208635008e 0x276a023c037091e 0xca2031c43f05de)))))))))) (q (q (q (q (q (w 0x2d6084805f0362 0x1914062c39901d1 0x1892064c64f0c4a 0x3240ae839501d2) (w 0x11c31a80630c82 0x1f442f14037806e 0x8242ef83331016 0x26b4322865102e2)) (q (w 0x9443f083950222 0x4441cc80b4808f 0x18c409740638676 0x18c32286510bd2) (w 0x11c320833b0a4a 0x18d432780a90222 0xe42f44047806e 0x1f841678625019a))) (q (q (w 0x1894016865080c7 0x1a642e4402d8c82 0x136448984fd00be 0x10fc42c845d0ca2) (w 0xb43f08063072a 0x11c31a81110c9e 0x5844d1402d806e 0x276a01bc02d055e)) (q (w 0xb3c0718329040a 0x8b43e440478fc2 0x6a40cd800900c7 0x10e410b88e103b6) (w 0xca424d88c6816b 0x57432240c98ba6 0xb0c36983950732 0x2d4312864f0192)))) (q (q (q (w 0xdc15a80470c82 0xb40a786350222 0x10a43ff819a806f 0x1e21c8007060e) (w 0xb0416484610d0d 0x1c004822f0b96 0x221441680a30fc2 0x17a2003c4390f16)) (q (w 0x1c05440478182 0x205c2f140b5805a 0xbcc02f884d0666 0x1b1c194859505f6) (w 0x30616787e10b9a 0x1c7443c85a706c9 0x3041d683250bd2 0x38c31a86250c9e))) (q (q (w 0xb43f082cf072a 0x267a060c0b5006e 0xd34113819b0c46 0x238410682c90582) (w 0x6a40ed8009105a 0x40432240c98872 0x38e31286510c9e 0x12c415f82c30ba5)) (q (w 0xbd446185e9078e 0x174436783f10bf6 0x15342a7856f0dca 0x194432786490d36) (w 0xdc07188210c4a 0x32431a80b50c82 0x53c15a802d0182 0x674068402d816a))))) (q (q (q (q (w 0x1f844838859072a 0xb60168642806f 0x2344d4848f0259 0x186c0b2827f1372) (w 0x3f40db40b5855e 0x88c29d850109fa 0x75c2cd85c10b9e 0xfa41cc86e910ae)) (q (w 0x190419d81330c8a 0x1f52060c4d90032 0xbd421885e907c6 0x193c05a86510182) (w 0x19040b280f70c6a 0x53c03f86430032 0x2d601682a7049a 0x23441b88470335))) (q (q (w 0x2360b2827f1372 0x186c05a80071351 0xb0c5254007855e 0xbcc193832500be) (w 0x18d432785b714a2 0x32c321833b01ee 0x6432080070c4a 0x8b40f740b5805a)) (q (w 0x2b40d385c70b96 0x2447f803d0c2e 0x25f421c80c91016 0x13404185e4807b) (w 0x32601285448183 0x1774046803d0c92 0x1c05a81ab0182 0xb40b2801900fe)))) (q (q (q (w 0x1f843204007829e 0xf61ca8399005b 0x31432080950fc1 0x3342f484a30c92) (w 0x190c322879b0c4a 0xa72046c63501ee 0x1a6c3c2854d09f6 0x1924128864101d2)) (q (w 0x1e6c31282250946 0x18d407b8643011a 0x25600381cc811b 0x16ba05ac6830511) (w 0x15a421b85990a6a 0x128c2dd8295039e 0x194426c809b07ee 0x2d4341816d0d92))) (q (w 0x129c528861b05e6 0x25431282250b6e 0x59400c86410676 0x18d4327864b011a) (w 0x11040a7864301ee 0x8d800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74962071794728035014606963),(1,1794187),(3,9150670555078358155295),(5,4612122900030191558685),(6,124824800856404757194203143),(8,2332739578539458082276755523690528),(9,130868802688602808906743815),(10,136904701649097),(11,1085494518286459062),(12,1761313),(13,1728663),(15,1058472370698838130),(16,1121525515335147634),(17,118210788769934),(18,16174669969),(21,170160293080530178715114377170296498241560),(22,15503917142),(24,15100805262),(25,1121523314097201198),(26,792727004046802990),(27,571996610391298864027663794231),(28,1058465223873708185),(30,127001713975385),(32,10505725098022843752266862011004689251791003705370),(33,129207314276466),(34,195168951697480),(35,83568722436119),(36,138550948626493),(37,284753715345052498620337020950),(38,1058472921126355058),(39,164715609056293214607369159134857245483030),(40,309521584070616983103435628576),(41,13758505099),(42,11437526309087280939033),(43,41875103893066900871162440650368221206),(46,1058472916696178721),(49,1139534962686582898),(50,1823983689688825871),(51,118761685827735),(52,129207382007942),(53,2535585955985303265378411156332566),(56,8670987616130876752011),(58,1058472915823763489),(60,71032915243979706371031154),(63,86871082541087),(65,15100747921),(67,539798076422185381663951020057),(68,41875225666774144392830268248814780438),(69,123709555400905),(70,9150625511933110804511),(71,1139532211961094177),(73,16980517037),(74,9150625511933111361567),(75,1085496716437094571),(76,86446866909877992618721311),(78,56523960509000859153277068),(80,990912328974418034),(81,1058472920589369458),(82,9731956782),(84,1917111),(85,846816881335075775312286113862),(87,916141522391061676920597569591),(88,66497856869814173953056908),(89,15533140412437671641110),(91,16711606407),(92,1062978719373975691),(94,16174424110),(100,16174424171),(106,1433654),(107,8117553798961654112403),(108,93695994163116321102151711),(109,891799597302726703),(110,136904701567180),(111,12987588814957059964960),(112,136905372786903),(114,1139543210299138205),(115,132506923409594),(116,284753715345052498620269723679),(118,123155772538913),(119,96217871908897),(120,7859263322892843270280),(121,75264155639660752584114328),(122,129758144094347),(123,119859249930267),(124,98967925956654),(125,2454411750218125035474440857845791),(126,114859537981668596111482906),(127,9335137998015349579891),(131,981886983817388059),(133,1751932692720738310),(137,8671010166566418759794),(138,1013430323286081569),(139,571996606923162335193107718166),(143,9187564044325758935197),(144,136904701649111),(146,9335137998015349358749),(147,129207314342035),(148,66499000662538279307149450),(149,104577839343829602439716895),(152,15099723800),(153,123147517157401),(154,139104396075184),(155,9335047883686570516513),(156,8154168030943002083464),(158,9335174025161289031864),(159,8671010108833265868823),(164,14429839495),(173,9187564045425672831090),(179,86871888822305),(180,1966239),(181,918844285683703957),(183,126035128903319903525101618),(188,8338914727845095194738),(192,581901642268923509110079570054),(193,9187537021624724111406),(194,1121528813869981841),(198,1121514519010951282),(201,32038452888361113923944458),(207,4126059831970073725397927969633190445918314540),(212,127008761045127),(213,10604478497),(215,71032471968122000046817311),(220,37783211994024354503131168),(222,307044495029292585181373857844),(225,1139547609352282265),(226,299616551602849651702133833759),(227,614090803631881119930512515220),(228,136905372278830),(230,1966263),(231,2332739577330310856679650824142879),(234,8892389092256384262289),(235,309521584070553929409513275418),(237,129207784300683),(238,1531950),(240,9335169526510873321587),(242,76171477279255116050219122),(243,1058472920454709362),(244,1121498023584923801),(245,69823546729544850863652978),(246,136905372786861),(248,623994324093756131316914692244),(250,76473265746556739791331473),(252,37783211921946417352228890),(253,1058472920454586482),(254,1040451924003102874),(255,8670987648567677878433),(257,8892371099848241635471),(268,626472924403049035414726164632),(277,102816485367922),(280,309521584070576445756839034909),(283,164715609056293214607258474154170909933590),(284,7707625170669437038695704552898632),(285,36574286124867380379582496),(287,626464158805286995980201558130),(290,9187523502580377649304),(291,120960977617035),(292,136904768463029),(295,136904298823840),(296,129208120254679),(300,972895731307430002),(301,9150666051479267909847),(302,1017931727581429874),(303,8671010164365583343730),(309,86446239720617418101612566),(311,9187564043223428407410),(315,1121498024121827481),(317,1121520014421336178),(318,37781108803955435071840278),(320,76473708761182569728442483),(322,9335174026812368273522),(323,12617969311018801094687),(324,123155906691105),(347,1121520566324584562),(348,38386042735230309766337391595998986354),(354,26297162157928485549760538),(360,1058466323385147527),(378,15100780697),(384,1058469622188712090),(389,123709756252193),(390,3911088090530378743818),(391,12987070831177367224352),(400,15101296673),(411,34759827421229969580310534),(414,1121522766153736392),(420,120410819158130),(423,120410953375858),(426,120410684416114),(428,963886882650996851),(429,136905372663977),(431,284752808613717738307371589654),(432,284752808613717738307371589657),(434,86441553675610017862246425),(435,136905372541104),(436,8117553800061971415155),(441,75264635322574959376261330),(443,1058470171004756141),(448,106390084357094681826557981),(465,123709622509772),(467,968391028141899890),(474,136904298930380),(475,123709622419609),(476,75263491412736369298186390),(477,1139547611097555148),(478,1121528814138736845),(480,1121523314298642585),(481,1117015867454570701),(482,1008925627905581208),(484,1932094823784398922),(491,15772385499),(505,1837521980522823709),(513,139103053766856),(519,123709890822301),(521,1121520017105748125),(525,10134634634),(529,12987070831177367224400),(540,129208120270962),(542,15436898419),(543,15705333875),(555,8560329705973257519281),(566,1058470171944370350),(567,1085496717980688557),(571,1139539913509404845),(577,118211795427475),(579,26296202859679909463449614),(582,33853944816845430664527916),(588,1058458625931321514),(591,1135039612953886924),(600,12618117929805699014681),(601,1058472919313989746),(607,940939013525403965817992208413),(613,134705409581170),(615,1292611164287197206),(616,134155586650226),(617,134154512908402),(618,124258908258418),(621,972895729294139506),(623,2332739577330310879197648960995359),(624,129208120172749),(625,136905640812658),(627,139104664068210),(631,9150593986729276547159),(632,132506990256174),(633,118210990063750),(634,76171514199764863649734771),(643,7453272824234604953744),(644,139103657795800),(651,1013431426891849943),(652,37783211944481459865616416),(661,136904298463389),(663,213308745809960),(664,222652312666118),(666,1842038771873669164),(667,3449143),(668,3514655),(669,3547451),(671,3318025),(674,1425515),(675,9187446934790850691186),(676,132505983983792),(677,3383583),(680,1121530462063755417),(681,3547423),(685,120960977133715),(686,1139547611097555175),(688,2810167),(690,309519770017737215010201083926),(692,3547447),(694,3383611),(695,3416379),(698,309521584070553912365539541018),(699,11585118278274758623261),(700,83566574952471),(701,1040451924875460755),(703,1121528813870317752),(706,1139539913106628796),(707,3514715),(708,3383639),(711,3514711),(713,3383643),(718,36574286205931623916429337),(722,15772377103),(725,86441553801710807428620317),(729,3383667),(730,3416435),(735,9335169526511208923336),(741,124259109585010),(744,3416445),(747,27808651527870649867649046),(748,981871590654828571),(749,8560329705972183736494),(750,123155906756641),(760,11879440430),(762,1062978720179241074),(764,9335174025712856998109),(770,9298280541962477576307),(772,139103322202272),(777,1121528812595151024),(779,1058472916428152946),(783,9187564043225642893426),(788,139104396075177),(792,37783396492986989851140125),(795,7896044216647773003834),(806,9335110967620351402099),(809,1121523315372531878),(812,129207314882764),(813,123709488201888),(817,842271545871089778),(818,9187564034978299166872),(824,1139539913106604205),(825,15705358383),(826,10551947470165694996502),(828,15503310983),(831,9187564043226314096814),(834,3449209),(835,1058473471284658290),(836,119311441690777),(840,129207382008018),(842,851282596570955932),(845,86441553801713007995387935),(847,1966310),(848,9298280537014675341427),(850,1017933926604423282),(851,1058473471284396146),(852,1139540463198052466),(854,88521223381088),(855,121504357154906),(856,139104396075240),(857,1121523864993988761),(858,284753715308100463677694885914),(859,1139543212648317130),(861,309521584070576447957808676896),(864,1121528814138876129),(865,76171477279255118197964914),(866,14832836750),(867,15503909066),(869,139103322218696),(870,9335092953221707653274),(871,3449175),(872,9335169523761758765171),(873,26599578080272879938953242),(876,1139531116342493384),(878,123155906789409),(879,9335174027361318961352),(881,8043753311868605218931),(882,3416411),(883,8117409665079062012051),(885,1139547610493419634),(886,1966127),(887,1085494517078286505),(888,16174620839),(891,5050894460773731803735194545209366),(893,1062978718233141423),(894,1139534964968824946),(898,76171514199764863985320051),(900,129207314727054),(902,1139543212648317098),(904,139104060407989),(905,11585073225236054728730),(906,66195662330929307807113371),(907,132506990731465),(909,129207314825370),(910,136351656902713),(911,15503794318),(912,118761685852310),(918,995413729243398294),(919,13557424287),(920,14430060745),(922,1117025214578606280),(923,8117553798412569755763),(924,1135039612953886941),(925,26297162157928485549760526),(926,8154433776310325674119),(928,123709890977992),(929,1139539913509036205),(930,1139543212648243404),(931,1121515066753458290),(934,8670983144970533838963),(936,990912325082046578),(941,537320986753730234229943689230),(942,1049459124130234482),(943,139104395944109),(944,27808651491856696322809878),(945,1099007517198532722),(947,1121520016703504534),(949,29319698112917294823981078),(950,136905372786864),(952,76171514199764863985188979),(953,12765709902292852490266),(957,1562812850090295378),(959,1139539913509396685),(960,139103993348301),(962,26296202859679909463449626),(963,16926990841650492131721238),(964,26599578134303431016497166),(965,1085494518957400233),(970,118761685926023),(971,1654855),(972,1654919),(974,126458200146120),(975,10551929453568162258970),(976,542278793642921171429886263318),(977,129207784259659),(979,1121523315976364201),(981,837769598262911122),(982,9298280537015010918515),(983,1121530463808970968),(988,12765561280205473407007),(989,623996742056143391110653870194),(993,9298167939323516395550),(997,136905372827879),(998,1139547610493157490),(999,9298280541963685781725),(1004,9298240006267967611082),(1006,1666466567536140370),(1008,15503917271),(1009,581647),(1010,4021867630862077607942),(1011,986399382491603098),(1013,1139543212648267957),(1014,8338910223695174844530),(1018,1013430327044579443),(1021,1121523315976626377),(1025,626472622171607639805522198643),(1026,1067473522573025395),(1027,9335169526510470668403),(1028,1085496717980950733),(1029,15771771019),(1031,127008761258150),(1033,29319845686869884500394006),(1035,118207768879242),(1036,990912328974811250),(1037,616562451916671906465533198450),(1038,123709823836364),(1040,1135039612953878729),(1042,121510733349021),(1043,8560329705972183711912),(1044,1121523315238314134),(1045,1085495068377948360),(1046,132506923581645),(1047,136903762043084),(1048,136904701657289),(1049,136903761952921),(1050,8080637785666051260531),(1054,9187564043226314375342),(1055,1139547610493149365),(1056,139103322202328),(1060,1139539913106366621),(1061,1121528812863414441),(1066,1013431426757615773),(1069,126458401571018),(1072,1121523865665069209),(1073,15772434571),(1075,129208120205527),(1076,15503802569),(1078,10551929453568162258958),(1079,1163339),(1083,129206844981390),(1084,1135039612953886923),(1086,15772262598),(1088,12987052816778589241376),(1089,127007150432391),(1094,127008022683795),(1095,8707921672960638042284),(1098,1121523315305160857),(1099,56221839815635784063762582),(1100,100067437764751),(1101,128105185640615),(1102,1121530463137489065),(1103,12618090910408166268950),(1106,12618550336945597931607),(1111,1139547609419415733),(1112,8264938578374802260001),(1115,132506923385005),(1121,123709555277981),(1122,129206375014545),(1128,13557424267),(1131,1139544860908757149),(1133,9187564045425672904857),(1134,1044962122311000233),(1140,127007821758663),(1142,1139531116678127770),(1146,98416425255046),(1151,8523413684433464967302),(1154,127008157278374),(1155,127008761372838),(1157,1966314),(1158,8523413693779313803398),(1159,544759813427198308464242081834),(1160,11437499272096421175334),(1161,15503909006),(1163,127558852731046),(1170,1121528813870399654),(1171,15503450247),(1173,12618009843414642122777),(1176,136905372827849),(1180,1917041),(1181,1139544860841803964),(1182,1139547610761887925),(1183,990912328639144093),(1185,63774047033422727061168142),(1187,1121523315976298665),(1191,1121524415823773900),(1193,15772377230),(1195,37783396492986988307562525),(1196,1135039612953886861),(1197,11437373169657520111647),(1198,103367622207080622914215958),(1199,1058472370967855304),(1201,1139547609620979900),(1207,7896044219949998620695),(1214,15503335559),(1215,129207382007955),(1217,15772377223),(1220,1121530463808970936),(1224,12987052816778924843040),(1225,1085494517279613073),(1232,1966187),(1236,1916975),(1237,136905372278929),(1238,1499182),(1239,1139547609419391129),(1244,132506654679185),(1248,65289853400915678606860438),(1249,111829881506892948957519927),(1250,1884207),(1252,1139547611097522381),(1254,1085496717980836020),(1255,10551974491763392094230),(1256,76473450479738993033724076),(1258,9298140900131283918875),(1262,1040455771018895529),(1263,9150598488137263218840),(1267,123155504037921),(1268,55616380669045303061651592),(1269,1139531116342124698),(1272,1917031),(1274,1917158),(1275,1884343),(1278,9150670556728431165638),(1279,1121528813870022824),(1281,132506990493897),(1282,138548934877277),(1284,569517102945257196904988704902),(1286,37783396492986988307603485),(1291,1013430327245988043),(1293,9150670557277851451607),(1296,12765561280206010277919),(1297,27808651527885493341773846),(1299,1302574),(1300,71335294236807155785498762),(1305,123709756735688),(1306,127008291610829),(1310,963857191877664907),(1318,284752505349182113926925770781),(1319,15827824379233628250182),(1321,1139547609688113333),(1323,225331384312115152915699851293),(1325,100065759387671),(1327,139103321710745),(1328,129208120205513),(1330,139103321661585),(1334,284754017687187866718277197846),(1335,1139531664017686696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554944,get4 s2554944 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554944 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x177a04dc25b0fc1 0x1dac267833100de 0xe6430d81110cea 0x191404d8641094e) (w 0x2340268439027e 0x192c32786350c86 0x24e404a8625000e 0x71a04ac0070c96)) (q (w 0x10e4353880f02d6 0x18c0cd409b8146 0x7c2031c4390e86 0x81c38f85f50f76) (w 0x1bc04d81a300c6 0x1d430d80ad118a 0x17741448645094e 0x6ac0b2804d0872))) (q (q (w 0x1c325808d029e 0x1c3258939012a 0xabc45b8a28800f 0x18e0018303091e) (w 0xf8c41280490d75 0x20941eb406f87ae 0x23620183d680eb 0x1b4204ac333035d)) (q (w 0xe64037409b891e 0x21a403186410ca2 0x193c0e6830310ce 0x1b4a031c0070c8a) (w 0x32c3d081030f2e 0x189443386410732 0xc0c322864f00c6 0x10c1934063800e)))) (q (q (q (w 0x18e003830300c6 0x1a941a4861700f1 0x21a4519406f8872 0x3064348740816b) (w 0x1c031830307ae 0x1abc13e85fa80c7 0x31621083cb0802 0x6c014c02901e1)) (q (w 0x209434880690e6e 0x594003830310d2 0xa2436e85dd0032 0x1a2066c14f00c6) (w 0x11b44348883104a 0x1b7406684390606 0x3360318007029e 0x18c0a7830b0229))) (q (q (w 0x254a031c0cd000e 0x115c25d40438086 0xd2c16086cd08c2 0xa22066c11d13d6) (w 0x205c38e40c98192 0x193c00180370af6 0x14d41f940378c4a 0x167c38989910526)) (q (w 0x15342a582db0ade 0x29344e786d30ed6 0x3460658399020a 0x42a066c8070199) (w 0x1094015859f001a 0x7cc25c400d844a 0x51c0c3805b0426 0x14bc00683e30296))))) (q (q (q (q (w 0xe64001828f052a 0x9a41328267023a 0x3606885fb015a 0x43400782e1066d) (w 0x21b444082870706 0x162c1fa84fd0f3e 0x1aec2e1854d0b42 0x32c1cc822502de)) (q (w 0x17c4a1400f89b2 0xc9419383db0586 0x1c72015c2f70812 0x17ec08e802b001a) (w 0x714312864f01a2 0x33432884d9001e 0x19041cc80d10bf6 0x15140d48009006e))) (q (q (w 0x10fc0548625044a 0x193c31a80070006 0x32432280630c92 0x26840318649029e) (w 0x19e2006c0630c92 0x1f8c1c1400f80ee 0x167c2a9858902aa 0x223420d402b8b52)) (q (w 0x2a603180a880b7 0x28448b82030d89 0xd3c1c9805b0eba 0xc0bc87e1059e) (w 0x2a4251864b0a8a 0x18c3248007001a 0xca402f875a80b7 0xf8c20182c9002e)))) (q (q (q (w 0x66c27384d2802f 0x1b4c16186ef14de 0x2863af83dd0206 0x1e24004805f0cf1) (w 0x326001833306aa 0x5e31280170141 0xe641f1802b1321 0x243a88a048057)) (q (w 0x133c2cf8077084a 0xf74081879f0a96 0x32c06480170056 0x192c02d86410732) (w 0x193c00685450946 0x189432280630c92 0x3600380030152 0x151425180250c95))) (q (q (w 0x53c324800d0512 0x145c0f5400d80c6 0x1d0200bc3fb07fa 0x121a015c3211042) (w 0xeda02dc35f0fc6 0xc094818f05ee 0x33650b881880ef 0x1dc3a8800f0011)) (q (w 0x1d04012842b0862 0x3e0018821056a 0x5e3f080170199 0x190438e857900b5) (w 0x210440e8395076e 0x189431a8225100e 0x1c00683ff0152 0x16e03186491342)))))) (q (q (q (q (q (w 0xe5438e811706bd 0x32c21f842b05ea 0x32c062827d0bf6 0x6a400480370c82) (w 0x16c32884ab0c36 0xc006843f044a 0x19243278635000e 0xde054862500c6)) (q (w 0x268406580c90141 0xffc2158395056a 0x5c3208649029e 0x3c4d040178c4a) (w 0x53c3248037002e 0x2a40068063000e 0x1824015890a801f 0x5940068063000e))) (q (q (w 0xaf439a4007801e 0x161c3dc83e30136 0x72c08882830ae6 0x1adc24782f30e1a) (w 0x1a2006c225087a 0x3406a400f8802 0x1adc40183030c86 0x18d4003843d13ea)) (q (w 0x36003869f0ca2 0x1894161873b0c81 0x1f9c4fb83250e62 0xc0c2fd833300be) (w 0x3dc082871b12a6 0x1c4fa86350206 0x31c01d87e4802f 0x54c14187730a2a)))) (q (q (q (w 0x14ec2c385cf02a2 0x16ec2dc85b30aa6 0x99c0c9402b87d2 0x1dcc27f8037807e) (w 0x15bc37286850506 0xe3a01dc54d0a9e 0x1dca01fc1b9072a 0x164c4888283006e)) (q (w 0x16a42cf85690a76 0x8942ba82950522 0xb7c246403787d2 0xdc2138425062a) (w 0xec0a880bb007e 0xac26184490886 0xa54199833f0672 0x8942ba81d70522))) (q (q (w 0x14432082af0c4a 0x12a426c863507d2 0x191c256861b094a 0x15b42e785148057) (w 0x894487828307c6 0x72c24582af0c4a 0x190c181848908fe 0x18d421e80170056)) (q (w 0x27d4327800d09b2 0x1c32384ad0c36 0x260c00785fa802f 0xae31a80f7020a) (w 0x286c20788550115 0x17ec19d8641006f 0x16d42e884bf0982 0x136431a856f0dca))))) (q (q (q (q (w 0x1cb450d403b8c9e 0xfe199833b0c82 0xbe401f877b07a5 0x2ec02f832705e6) (w 0xec2a6815102a6 0xac327800d09b2 0x1a7c4fa80170c8a 0xc44246403b800e)) (q (w 0xe7c28a87b901fa 0x230c2f483e305b2 0x17ec1ca82f50856 0x174434284bf09fa) (w 0x15342a7856f0dca 0x3ac27e405b89b2 0xbd434285e909fe 0x18c41e985fb0b2e))) (q (q (w 0xc9c17982f9007e 0x5440a980bb00be 0x18d401d844300b6 0x12a4327800d09b2) (w 0x19140158647094a 0x1c34f89f5002e 0x1240e581f88077 0xf5c007848907c6)) (q (w 0xec32189830606 0x27d400b86450056 0x193c006851309b2 0x36003843d0c6a) (w 0x1bf44fe82c70b7d 0x964160400f8876 0x8c07382c70e8a 0x52430d400f801e)))) (q (q (q (w 0xae17e86d8802f 0x16fa01dca030119 0x1aa428486b105d6 0x123c01d403f891e) (w 0xe9c43b403b8606 0x1c84160405b858e 0x234400440778d12 0x63c39a848308f6)) (q (w 0x1cf420e802504ba 0x286c1d1865b0116 0x8da012c0e7006e 0x205c2f4871d0742) (w 0x3d400f800f0176 0x123c327864301ee 0x12b430d82af0c4a 0x3e00680070c8e))) (q (q (w 0x11144c881bd09f9 0x1a142cf826505b6 0x152c02786d30ed6 0x1a6c1cc80cb0a9e) (w 0xabc312800f0c82 0x18d400684ad0c36 0x190c00386470c9e 0x1912007c65101ee)) (q (w 0x34328800f007e 0x21bc3b0400f800e 0x16c2f4403787d2 0xdc05d80bf0046) (w 0x3ec320401f803e 0x186c1578625003e 0x191c31a83e9095a 0xbd42f4401f8c86))))))) (q (q (q (q (q (q (w 0xaf421584b1083a 0xc943ce885b0586 0x17a422580548047 0x10ac1ca83b70da6) (w 0x8c17983d107c6 0x153c37285370d9e 0x1904312869b0a9a 0x12b430d8025055e)) (q (w 0x144c00f864501ce 0x193c31a814f001e 0x3dc32180070c8e 0x27d4003869f001a) (w 0x34021400f800e 0x3600389f5001e 0x3e0a7808300fd 0x1fa00fc0290011))) (q (q (w 0x191c34f84ad017a 0x1e0a78007001a 0x1db43788201043d 0x20ac11f400d83da) (w 0x272400681bf120a 0x1f3437581ed0eda 0xd6c30f402388be 0x138c13a850c804b)) (q (w 0xfe26588968053 0x4d2027c4eb0581 0x15638689d103c6 0x1bda02dc3af0c09) (w 0xe3405d819d0666 0x1194165882908b2 0x143c09d86948107 0x23b41a1837b092e)))) (q (q (q (w 0xb0436f84eb12c6 0x1dfc3fd808b8806 0xebc015882e811b 0x131c26b833306e6) (w 0xae21a843f0986 0x2363bf882f0119 0xdd42ad82470011 0xd0c1b9838f0f2a)) (q (w 0x26c4a786a08137 0x2861e180a28137 0x2a600d88f509a9 0x1e600d809f00f1) (w 0x11616e8045086d 0x1dc432c84f50d21 0xc0c4338869077a 0x3162b480d8813f))) (q (q (w 0x2092063c40b026d 0x202416040c994c2 0x1da066c43900de 0xb04163868900ce) (w 0x1de397861a80cf 0x186a068c1f70359 0x7dc03d40d583a2 0x3660fb81d880f7)) (q (w 0xad2071c1f7043d 0x82c30d40eb83ee 0x1ce039861a81e3 0x209a07ac3770c35) (w 0x231430d40fb83ee 0x4160fb883c8203 0x2432084c1f711fd 0x7dc447410b83ee))))) (q (q (q (q (w 0x45637d861a821b 0x19fa02ac1f700a9 0x251c30d411783ee 0x4be4c9861a825b) (w 0x186a09ac7430c35 0x237430d413783b6 0x4fe0fb82808277 0x176a0a0c1f70571)) (q (w 0x141c30d414383ee 0x526168861a828b 0x186a0a5c1a90c35 0x7dc0ad414f830a) (w 0x3be077861a82a3 0x186a05cc0b90c35 0x7dc0c041539162 0xfe0fb803e82ab))) (q (q (w 0x186a089c1f70225 0x64320415b9106 0x1194027850e82bb 0x10d44e18438809f) (w 0xe541cd802c82bf 0x1e003860c805b 0x5ae4e28161944e 0x1a204cc0990c19)) (q (w 0x5b618189830fb2 0x5be0b284130641 0x1c6a0b8c17f0a55 0x5bc0d54095812a) (w 0x5d63c083ba82e7 0xc9a0bbc10f0619 0x19c332417988f6 0x19e0c6882f0a8e)))) (q (q (q (w 0x124417c81150971 0x1964302895e822b 0x13c20bec43d02ea 0xe3a0bfc19b0926) (w 0x5241a18009024e 0x5c00441278006 0x3c43d140178906 0xfa405f80370ec2)) (q (w 0x183432286430bd2 0x16c1608127002e 0x5d4328882f02ea 0x5ac34f81150c6a) (w 0x10200bc43d026e 0x19dc33389d50676 0x190a01bc2250c32 0x32c020c64500d6))) (q (q (w 0x5f401b805b8c1a 0x11d408a80170c82 0x5ac34f843d02ea 0x22200bc9c50c6a) (w 0x19042f386370186 0x289c00b40378c76 0xaf43094017938a 0x39c4a9895f0be2)) (q (w 0xc3c246823880d7 0xcd4197832d01fa 0x204c2b785d10b3e 0x15342a580cb1446) (w 0x26430680f70bbe 0x190425784f908ea 0x5ac34f80e700ce 0x2f451383e9049a)))))) (q (q (q (q (q (w 0x934073806700d6 0x190c322816b0d3e 0xeec03586510c6a 0x1a7c00b80e700ce) (w 0x5e4e2824d02d6 0x2f4033ca270511 0x5e00b869f138a 0x72419e81ff06cd)) (q (w 0x29b2035c115049e 0x22630686430196 0x15cc065853904d5 0x3f62ec87130c1a) (w 0x1e1c32080bb0ecd 0x98c31a822501fa 0x41c1ba836b0a1e 0x183446182c10092))) (q (q (w 0xed421583bb0c0a 0x1ac08a824f02ca 0x5ac34f8017087a 0x47c1224049944e) (w 0x9ec0bf406b831e 0x12451380bd00d6 0x7241da824f0856 0x5c0b5824d022a)) (q (w 0x26200bc9c50d3e 0xc0c3638641144e 0x289c3064049802e 0x26600b806300d7) (w 0x1912064c0c912fd 0x12c35740fd80ba 0x296c0cd839d0fd6 0x24c289824d0bd2)))) (q (q (q (w 0x41e37680988097 0x66a08ac3031069 0x47e04986290fd6 0x167c2b485b3033d) (w 0xc3c14882950b52 0x194432184d90a32 0x110423a80ff10ce 0xf8c08f40ff844a)) (q (w 0x11d401d86430022 0x4600b803d0882 0x17ec181811903f9 0x194402882310c86) (w 0xf407f86410022 0x41c04c84750c8a 0x18c306864f0c6a 0x1c740254011802e))) (q (q (w 0x193c1268a5f0c52 0x196405a403d8842 0x12e128874d0606 0x255c05ac59d0261) (w 0x194426c804b0c86 0x441288641007a 0x18d4327860d044a 0x46083801700c6)) (q (w 0x18c00880fd0c19 0x1d14219403d802e 0x283405a40fd83c2 0x194402584d90c86) (w 0x193c0b280fd02ba 0x41c008803d0c6a 0x97c0a04011802e 0xf621c81fb03ce))))) (q (q (q (q (w 0x34c1c182c30211 0x15437640b58176 0x5c00880990872 0x65c11981e480ab) (w 0x1b0c230835501f6 0x289c21c806f019a 0x1eaa037c0630c1a 0x1d8c26880fb014e)) (q (w 0x8ec28184d708ba 0x270204cc3990872 0x8842bb85fb02f6 0xb2408440a78b96) (w 0x29c05dc2c1124e 0x264131871d016a 0x168c29d85890d0a 0xfa418785a90b3e))) (q (q (w 0x19443218399105a 0x190421c86350c8a 0x1834513803d0142 0x2ea01ec06f00c6) (w 0xf4083406f905a 0x15412680170022 0x44c026403d8c9e 0x18c3068a27007a)) (q (w 0x94a01ec011002e 0x5540b1404d8ac2 0x59403880050c2e 0x249c00440558872) (w 0x172c03c807100aa 0x289c0b2843900de 0x41c01e80630c1a 0x4612680170022)))) (q (q (q (w 0x29342fd840b11ad 0x18d400b808d0c82 0x17a201ec01109da 0x1e1c32080bf0386) (w 0x4401e80f70f0a 0x17a201ec635044a 0x20cc32c8641010e 0x22bc1ca878101ba)) (q (w 0x4d40cd803d04c6 0xf600b8011025a 0x1262dd85530091 0x1e142fd810313d5) (w 0xac1998641149a 0x5c0088049098e 0x15621a8635044a 0x2fc2f483b30fc1))) (q (q (w 0x3dc3c287870c82 0x894008801700aa 0x196428740558c6a 0x130c01584d70c9a) (w 0x89400b80110092 0x1b8a015c4350c6a 0x154435984eb089a 0x40406f40498766)) (q (w 0x152c2cf802d01ba 0x190c02485e906ca 0xb426f8640805b 0x154131802b0c86) (w 0x1834112803d086a 0x5c07584750c6a 0x26ba015c24d0022 0x20c045402d9066)))))))) (q (q (q (q (q (q (q (w 0xf600b8011105e 0x240cd82d50065 0x1c4409480d70ce2 0x125420382fd0172) (w 0x4400b80eb007a 0x144201ec435049a 0x148a024c833009e 0x13b4150802d092a)) (q (w 0xcc4528894809f 0x1574015864480ab 0xae0b480170022 0x115422981bb0279) (w 0x1574015406388ce 0x3aa015c0170022 0x13c0cd405d80ba 0x4b409a85dd0dba))) (q (q (w 0x93402e406f944e 0x5c008806f002e 0x212413b406f8056 0x6432680c70092) (w 0x3540fa4049809e 0x163c02a819b092e 0x124321815f0b72 0x177436e804f01f2)) (q (w 0x4451386350512 0x13e015815d002e 0xb4076808f11ad 0x174027405589da) (w 0xac00b824d00de 0x1563c08054809f 0x4d202ec78100c5 0x15402e819b094e)))) (q (q (q (w 0x19b401580170022 0x12436e4055809e 0x5c00881690bba 0x73c30840498056) (w 0x197419d84a7144e 0x89402a84350092 0x11d4027863b0cda 0x442ae802b02ba)) (q (w 0x17e4285402b802e 0x18c0cd84ed14a6 0x4b40cd4049876a 0x1254208810d0e22) (w 0x17e407d40498092 0x1240ca813508ee 0x1c4424a83b48093 0xed4215404f94a6))) (q (q (w 0x161438a803c80ab 0x12402a874d0602 0xac1ff804f049a 0x15201ec011002e) (w 0xffc01e867105fa 0x3ca01ec0110056 0x104436583b5005a 0x1b2a016c19b009e)) (q (w 0x440158055002a 0x484015404f802e 0x10aa02ac0170022 0x3ac01982c30156) (w 0x190405785b90b1e 0x104424a852109ae 0x12421a803d009e 0x4412680170056))))) (q (q (q (q (w 0x65c2c282a502e2 0x44016804f0822 0x154015824d002e 0x104417c8670805b) (w 0xae015802d009e 0xac008809f02da 0x364242402d802e 0x26a019c0030606)) (q (w 0x11343d6403d905e 0x56c07880690e12 0x12841818659090a 0x5c008802b005a) (w 0x12601584a10066 0x13e27a870507b1 0x20ac097800d0ca5 0x1f2c23d804f06d2))) (q (q (w 0x122006c03d08be 0x15600b80110f96 0x34409c80051069 0x1bc40718899083e) (w 0x15241b8865305da 0x11ec02783691056 0x117c01e800d00aa 0xac008824d0092)) (q (w 0xc9a006c02d002e 0x3417e848501e2 0xf651a8804805b 0xcc0068017005a) (w 0x360068017007a 0xac016c05b0ca1 0xb601686408067 0x444306403d944e)))) (q (q (q (w 0x1f0c1e440498d6a 0x10d40af81cf0b72 0xcec02481cb0902 0x289c11284750c86) (w 0x3401582f30c6a 0x1832024c641002e 0x289c321833b039e 0x11fc21a8635044a)) (q (w 0x11d406e86410092 0x128400680170022 0x138401640498056 0x340248635002e) (w 0x1b1c00b402d8056 0x19c513802c809f 0xb637680490202 0x20cc2bf889503d1))) (q (q (w 0x3401580370093 0x4401680e1077a 0x340194037802e 0xb400880e10c82) (w 0x19c5138037002e 0x440168017029e 0x17a452d85648067 0x194401bc6450c86)) (q (w 0x3841de86410092 0xb4006802b049a 0x1f2a006c0170022 0x12ec036814302f2) (w 0xef402485dd13ce 0xcc006801908be 0x4400b824d005a 0x2c08e85fa801b)))))) (q (q (q (q (q (w 0x19440358225012a 0x2401586350c8a 0xc00b830302b6 0xc0c24c80dd0c82) (w 0x3406a8011002e 0x37417c804e8017 0x18d401e8011002e 0x7b4376800b0056)) (q (w 0x2e00680170022 0x56c36e80c90011 0xc00586ed144e 0xac008809f0606) (w 0x674062402d802e 0x29451080350b36 0xcec14481530c1a 0x19443218a2707d2))) (q (q (w 0x57401586350c8a 0x3406a802d0016 0x2c0f686ec8017 0x2e00680170022) (w 0x1a40ac80eb02b5 0xed406083df085e 0x3609087f50606 0xfb41f780450589)) (q (w 0xcec07480f7039e 0x1944321860d0112 0x1904015844108ea 0x44005800d0242) (w 0x18d4112824d002e 0x3ba006c6ed144e 0x5a432584a702de 0x1b04008800b001a)))) (q (q (q (w 0x2e0058011002e 0xadc40d80f50581 0x4dc00480a903ce 0x20c40b681830296) (w 0x4414286ed0872 0x3612680170016 0x844e680a30049 0x440058439001a)) (q (w 0x36485800b802e 0x51c1b780ad06b1 0x66a008c40b13d6 0x12ac0b0401781ca) (w 0x2622010c00b0c92 0x674276891104c6 0x10fc09684550336 0x27d2015c45f0126))) (q (q (w 0x134495402d8016 0xce31d85e70186 0xd842b38a4f0bd9 0x20bc32080330056) (w 0x24ec415893d0936 0xe54172826304ea 0x13b412487af1312 0x4ec0ce82c30336)) (q (w 0x10fc22a811708a6 0x117c049800b049a 0x8a015c00d0042 0x34016802b017a) (w 0x8e00589a90042 0x27241da80490431 0x934011802d08be 0x8e010800d0126))))) (q (q (q (q (w 0x1db443c8899064d 0x8c21f892508be 0xb400680210016 0xa41e2402b849a) (w 0x940e4849f0336 0x384015845f03da 0x34010800b0046 0xa600589a9005a)) (q (w 0x2c408186d30c19 0x1cc0cd80090492 0x7b40e4814500ee 0x5944ac80e10c82) (w 0x10ac1df83950f32 0x1f3c2188327010a 0x21e419282c30976 0x34011802908be))) (q (q (w 0x26a40058021005a 0x26b4005c6250016 0x2c1588006801b 0x86075800c800f) (w 0x82011c4e101b9 0x21f41604029839a 0x2b41dc802f1412 0x202c00480cf13d2)) (q (w 0x1b7400c8165016e 0xae2ee82730512 0xeea016c9c50019 0x1e9c4ff402f877a) (w 0x117c41f802f087e 0x27c4d4403381c2 0xa4006802d0066 0x15a01ac0070042)))) (q (q (q (w 0x190431d896f0c6e 0x19440238040807b 0x38432088db007a 0x84014802d0066) (w 0x344d48035000e 0x151c26d84f2806b 0x1c01080b7105e 0xd40a889a8807b)) (q (w 0xa4003802d001a 0x21407140358c1a 0x10fc4ee83270862 0x1db401988790e72) (w 0xb422f81ed0d82 0xd4003800d0042 0x86c06d402d8052 0x124c49884b905ae))) (q (q (w 0xf442587470336 0x8405b80e7076a 0x19cc0148007001a 0xce0168035001a) (w 0x227403d8a3d007d 0x2143c58271034a 0xc6c193819b0862 0x9bc430882b076a)) (q (w 0x5401287cb0eda 0xcc22f80e103da 0x3401080b7005a 0x360148035000e) (w 0x56323802b13e1 0x92c02c82490299 0x262441580490336 0x117c0f683c10afe))))))) (q (q (q (q (q (w 0xa2413989ab002a 0xa401085dd0dba 0x5cc0068165000e 0x2c1588007001a) (w 0x190c4ae85e8800f 0x19141c086508017 0x8a4003400d8c9e 0x861158006802b)) (q (w 0x1a012c299000d 0x48c00340298cc6 0xb608d80068057 0x1a019c28d000d) (w 0xaa40034035853e 0xfe0ee8006807b 0x1a020c2ad000d 0x24fc00340458dce))) (q (q (w 0x1360ea8006808f 0x1a027c46f000d 0x16ac3214007813a 0xd400840558c4a) (w 0x15e4e2803e8023 0x42a02cc9a9007d 0x764898907003a 0xfa01ac0350249)) (q (w 0x8c017805b8dda 0x2011c05700b2 0x94401180018072 0x15c3f082cf00b2) (w 0x1914532813e805f 0xfc1ce83990bd2 0x5c2fd40398c9e 0x177c02a89b90e2e)))) (q (q (q (w 0x1e2405980610a9e 0xec321833b0072 0xfc02d8093091e 0x32c011805700b2) (w 0x1894306802f0c82 0xf340bb8426802f 0x8e1f483970bae 0xbe02f891300ad)) (q (w 0xb3c3f080e10001 0x602b805b04a2 0xe5408287dd0f5d 0x27c321833b113e) (w 0x15342da80cb007e 0xe6436854f0d9e 0x21a403a800d0bf5 0x152c2cf83030096))) (q (q (w 0x36320803910da 0x1cec16e80230c89 0x1b9432884ef0676 0x2cc2a6854b0b3e) (w 0x1904436854f0196 0x2c356812a8047 0x10cc32886430c9e 0x2cc1ca80230842)) (q (w 0x1b943678039001a 0x32c436854d0a9e 0x16c23a80010c82 0x122000c057002e) (w 0x27c328803703da 0x2e32086c1077a 0x190c32280510c9d 0x62c2fd400d8ca2))))) (q (q (q (q (w 0x190c2ef833b14ae 0x34193803105e6 0xbc320800b0b4a 0xfc000805f00c2) (w 0x15c00b805b08ea 0x1894306803f1352 0xac0084001807a 0x40b286088017)) (q (w 0x1b7400585dc801b 0x400c8165001a 0x3601581fc8017 0x11c1a5801b003d) (w 0xc0b288250582 0xe2ee86dd0512 0x400c80c90229 0x11400440118056))) (q (q (w 0x1240cd8053063e 0x25f44d587cb03da 0xbdc4108002802f 0x16c005800d0022) (w 0x108a001c0010dba 0x1914013839905c6 0x684009895b036a 0x10dc2d6853f0a62)) (q (w 0x15a42da859f0982 0xe142c8858b0b12 0x136425580cb0676 0xcc04080968017) (w 0x66c0128007002a 0xca4016804d1372 0x2a003c165064a 0x16b40328157021e)))) (q (q (q (w 0x154c2da84c1086e 0xb0c1c285910b16 0xd432884d9000e 0x26a440580090122) (w 0xfc31280cb0956 0x25f4220813300fa 0x1b742ee80170c9e 0x190c19d816500fe)) (q (w 0x40ae805b0006 0xe01f89c5007a 0x1b3c143803d0c49 0xcec17983cd0b2e) (w 0x10041728643064a 0x59c4ef839507c6 0x3c21981730862 0x57400c81650006))) (q (q (w 0x6020860d0002 0x172c47440038086 0xf401f80290212 0x8444d40078002) (w 0xb4c3f686870966 0x20b44318007000a 0xfc21c804f003a 0x15c02d80030002)) (w 0x1f89a9007a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h103 h104
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2554944 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1160 95),Z2359,Z3955⟩,⟨Z382,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z382⟩,⟨Z617,Z1888,(R (R Z3094 u59 59) u64 64),Z617⟩,⟨Z808,(R (R Z2193 u47 47) u59 59),Z3651,Z808⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2435,Z4029⟩,⟨(R u65 Z447 65),Z1545,(R Z2805 u114 114),(R u65 Z447 65)⟩,⟨Z653,(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128),Z653⟩,⟨Z934,Z2242,Z3759,Z934⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2594,(R (R Z4068 u32 32) u96 96)⟩,⟨Z519,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2933 u59 59) u61 61),Z519⟩,⟨Z716,(R Z2088 u33 33),Z3434,Z716⟩,⟨(R u82 Z1008 82),Z2269,Z3858,(R u82 Z1008 82)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),Z2679,Z4128⟩,⟨Z559,(R u34 Z1811 34),Z2994,Z559⟩,⟨(R u95 Z767 95),(R u34 Z2122 34),Z3572,(R u95 Z767 95)⟩,⟨(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3908,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1167,Z2364,Z3960⟩,⟨(R Z401 u104 104),(R u95 Z1484 95),(R (R Z2752 u119 119) u125 125),(R Z401 u104 104)⟩,⟨Z628,Z1898,Z3117,Z628⟩,⟨Z816,Z2200,Z3716,Z816⟩⟩,⟨⟨Z172,Z1267,(R (R Z2460 u47 47) u64 64),Z4040⟩,⟨Z455,(R u127 (R u95 Z1592 95) 127),(R u63 (R u55 Z2817 55) 63),Z455⟩,⟨Z665,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R Z3229 u128 128),Z665⟩,⟨Z962,Z2254,Z3764,Z962⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R u55 Z2607 55),(R (R Z4074 u32 32) u96 96)⟩,⟨Z530,(R u103 Z1778 103),Z2946,Z530⟩,⟨Z721,Z2096,Z3456,Z721⟩,⟨(R u82 Z1012 82),Z2275,Z3864,(R u82 Z1012 82)⟩⟩,⟨⟨(R u103 Z330 103),Z1404,Z2690,Z4135⟩,⟨Z565,(R u98 Z1829 98),Z3001,Z565⟩,⟨Z779,(R u98 Z2145 98),Z3579,Z779⟩,⟨(R u82 Z1113 82),Z2332,(R (R Z3925 u32 32) u96 96),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,Z2369,Z3972⟩,⟨Z406,Z1507,Z2782,Z406⟩,⟨Z634,(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),Z634⟩,⟨(R Z828 u96 96),(R (R Z2221 u111 111) u123 123),Z3724,(R Z828 u96 96)⟩⟩,⟨⟨(R Z188 u66 66),Z1280,(R (R (R Z2485 u104 104) u111 111) u128 128),Z4046⟩,⟨Z491,(R u127 (R u95 Z1598 95) 127),(R u55 Z2865 55),Z491⟩,⟨Z670,Z2031,Z3325,Z670⟩,⟨(R Z967 u81 81),Z2258,Z3816,(R Z967 u81 81)⟩⟩,⟨⟨Z275,(R (R Z1364 u31 31) u59 59),Z2630,(R (R Z4078 u32 32) u96 96)⟩,⟨Z542,(R u103 Z1790 103),(R (R Z2960 u123 123) u125 125),Z542⟩,⟨(R (R Z747 u31 31) u47 47),Z2103,Z3465,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,(R (R Z2300 u47 47) u61 61),Z3874,Z1053⟩⟩,⟨⟨(R u103 Z341 103),Z1429,(R Z2697 u114 114),Z4140⟩,⟨Z588,(R Z1850 u104 104),(R Z3013 u114 114),Z588⟩,⟨Z786,(R u98 Z2154 98),Z3593,Z786⟩,⟨(R u82 Z1120 82),Z2339,Z3934,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2375,Z3980⟩,⟨(R u65 Z434 65),Z1532,Z2789,(R u65 Z434 65)⟩,⟨Z648,(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64),Z648⟩,⟨(R u82 Z910 82),Z2229,Z3739,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),Z2525,Z4055⟩,⟨(R Z510 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z510 u66 66)⟩,⟨Z701,Z2070,Z3337,Z701⟩,⟨(R u82 Z997 82),Z2265,Z3840,(R u82 Z997 82)⟩⟩,⟨⟨Z288,(R u95 Z1372 95),(R (R Z2645 u119 119) u123 123),Z4120⟩,⟨Z551,Z1799,Z2966,Z551⟩,⟨(R u95 Z753 95),(R Z2114 u97 97),Z3491,(R u95 Z753 95)⟩,⟨(R Z1070 u81 81),(R (R Z2323 u111 111) u125 125),Z3896,(R Z1070 u81 81)⟩⟩,⟨⟨(R u103 Z346 103),(R Z1441 u96 96),Z2710,Z4158⟩,⟨Z613,(R u103 Z1881 103),Z3071,Z613⟩,⟨Z795,(R u98 Z2163 98),Z3620,Z795⟩,⟨(R u55 Z1148 55),Z2345,Z3945,(R u55 Z1148 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1161,Z2361,Z3956⟩,⟨Z384,(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z384⟩,⟨Z618,(R u103 Z1892 103),(R (R Z3096 u59 59) u64 64),Z618⟩,⟨Z810,(R (R Z2195 u47 47) u59 59),Z3661,Z810⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R (R Z2456 u47 47) u64 64),Z4030⟩,⟨(R u65 Z449 65),Z1546,(R u63 (R u55 Z2808 55) 63),(R u65 Z449 65)⟩,⟨Z654,(R u103 Z1997 103),(R (R Z3225 u125 125) u128 128),Z654⟩,⟨Z950,Z2250,Z3760,Z950⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R u55 Z2595 55),(R (R Z4069 u32 32) u96 96)⟩,⟨Z522,Z1746,(R (R Z2934 u59 59) u61 61),Z522⟩,⟨Z718,Z2091,Z3439,Z718⟩,⟨(R u82 Z1009 82),Z2270,Z3859,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1394,Z2680,Z4129⟩,⟨Z560,(R u34 Z1812 34),Z2995,Z560⟩,⟨(R Z772 u111 111),(R u34 Z2131 34),Z3574,(R Z772 u111 111)⟩,⟨(R u82 Z1103 82),Z2329,Z3918,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 Z1169 95),Z2365,Z3965⟩,⟨(R Z403 u104 104),(R u95 Z1485 95),Z2753,(R Z403 u104 104)⟩,⟨Z630,(R Z1903 u97 97),(R (R Z3118 u123 123) u128 128),Z630⟩,⟨Z818,Z2211,Z3718,Z818⟩⟩,⟨⟨Z176,Z1268,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4041⟩,⟨Z472,(R u127 (R u95 Z1594 95) 127),(R u63 (R u55 Z2821 55) 63),Z472⟩,⟨Z667,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3317,Z667⟩,⟨Z963,Z2255,Z3765,Z963⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1334 82),(R u55 Z2613 55),(R (R Z4075 u32 32) u96 96)⟩,⟨Z531,Z1780,Z2947,Z531⟩,⟨Z722,Z2097,Z3460,Z722⟩,⟨Z1023,Z2276,Z3866,Z1023⟩⟩,⟨⟨(R u103 Z333 103),(R Z1415 u32 32),Z2691,Z4136⟩,⟨Z575,(R u98 Z1839 98),Z3003,Z575⟩,⟨Z781,(R u98 Z2148 98),Z3582,Z781⟩,⟨(R u82 Z1114 82),Z2333,Z3929,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z113,Z1212,Z2370,Z3975⟩,⟨(R u1 Z408 1),Z1508,Z2783,(R u1 Z408 1)⟩,⟨Z643,(R u34 Z1916 34),Z3177,Z643⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2222 u111 111) u123 123),Z3733,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1282 u81 81),(R (R (R Z2486 u104 104) u111 111) u128 128),Z4048⟩,⟨Z497,(R u127 (R u95 Z1599 95) 127),Z2898,Z497⟩,⟨Z693,Z2064,Z3327,Z693⟩,⟨(R u18 Z972 18),Z2259,Z3833,(R u18 Z972 18)⟩⟩,⟨⟨Z277,(R (R Z1366 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z4114⟩,⟨Z543,(R u103 Z1791 103),(R (R Z2961 u123 123) u125 125),Z543⟩,⟨(R (R Z748 u31 31) u47 47),Z2106,Z3467,(R (R Z748 u31 31) u47 47)⟩,⟨Z1057,(R (R Z2302 u47 47) u61 61),Z3875,Z1057⟩⟩,⟨⟨(R u103 Z342 103),Z1430,(R Z2699 u114 114),Z4153⟩,⟨Z590,Z1852,(R Z3015 u114 114),Z590⟩,⟨Z788,(R u98 Z2157 98),Z3595,Z788⟩,⟨(R u82 Z1121 82),Z2342,Z3936,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1224,Z2377,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u65 Z437 65),Z1534,Z2793,(R u65 Z437 65)⟩,⟨Z650,(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64),Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2230,Z3741,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4056⟩,⟨Z512,(R u98 Z1735 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z512⟩,⟨Z703,Z2076,Z3339,Z703⟩,⟨(R u82 Z998 82),Z2266,Z3841,(R u82 Z998 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1378 95),(R (R Z2646 u119 119) u123 123),Z4122⟩,⟨Z554,(R u34 Z1800 34),(R Z2989 u50 50),Z554⟩,⟨Z755,(R Z2115 u97 97),Z3496,Z755⟩,⟨(R Z1074 u81 81),(R Z2324 u111 111),Z3897,(R Z1074 u81 81)⟩⟩,⟨⟨Z347,(R Z1442 u96 96),Z2732,Z4160⟩,⟨Z614,(R u103 Z1882 103),Z3087,Z614⟩,⟨Z804,Z2166,Z3632,Z804⟩,⟨Z1156,Z2356,(R (R Z3946 u32 32) u96 96),Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1163 95),Z2362,Z3957⟩,⟨Z387,(R u95 Z1474 95),(R (R Z2750 u119 119) u125 125),Z387⟩,⟨Z621,(R u103 Z1893 103),Z3111,Z621⟩,⟨Z812,(R (R Z2196 u47 47) u59 59),Z3670,Z812⟩⟩,⟨⟨(R u65 Z130 65),Z1248,(R (R Z2458 u47 47) u64 64),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),(R u63 (R u55 Z2811 55) 63),(R u65 Z450 65)⟩,⟨Z657,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3226 u125 125) u128 128),Z657⟩,⟨Z952,Z2252,Z3762,Z952⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R u55 Z2600 55),(R (R Z4070 u32 32) u96 96)⟩,⟨Z525,(R (R Z1769 u33 33) u39 39),(R (R Z2935 u59 59) u61 61),Z525⟩,⟨Z719,Z2093,Z3445,Z719⟩,⟨(R u82 Z1010 82),Z2271,Z3860,(R u82 Z1010 82)⟩⟩,⟨⟨Z317,Z1398,Z2681,Z4131⟩,⟨Z562,(R u98 Z1827 98),Z2997,Z562⟩,⟨Z777,(R u34 Z2135 34),Z3575,Z777⟩,⟨(R u82 Z1107 82),Z2330,Z3919,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1172 95),Z2367,(R (R Z3966 u32 32) u96 96)⟩,⟨(R Z404 u104 104),(R Z1498 u125 125),(R Z2776 u50 50),(R Z404 u104 104)⟩,⟨Z632,(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),Z632⟩,⟨Z821,(R (R Z2217 u111 111) u123 123),Z3719,Z821⟩⟩,⟨⟨Z184,Z1271,(R (R Z2483 u104 104) u111 111),Z4044⟩,⟨Z486,(R u127 (R u95 Z1595 95) 127),(R u63 (R u55 Z2824 55) 63),Z486⟩,⟨Z668,Z2026,Z3318,Z668⟩,⟨(R Z964 u81 81),Z2256,Z3773,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2623,(R (R Z4076 u32 32) u96 96)⟩,⟨Z539,Z1781,Z2958,Z539⟩,⟨Z723,Z2100,Z3462,Z723⟩,⟨Z1038,(R (R Z2297 u47 47) u61 61),Z3868,Z1038⟩⟩,⟨⟨(R u103 Z335 103),(R Z1420 u32 32),Z2692,Z4137⟩,⟨Z584,(R u98 Z1840 98),Z3004,Z584⟩,⟨Z782,(R u98 Z2151 98),Z3589,Z782⟩,⟨(R u82 Z1115 82),Z2335,Z3930,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1214,Z2371,Z3976⟩,⟨(R u1 Z411 1),Z1509,Z2787,(R u1 Z411 1)⟩,⟨Z645,(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),Z645⟩,⟨(R u82 Z906 82),Z2223,Z3735,(R u82 Z906 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1285 u81 81),Z2488,(R (R Z4050 u32 32) u96 96)⟩,⟨Z498,(R (R u95 Z1600 95) u96 96),(R (R (R Z2906 u104 104) u119 119) u128 128),Z498⟩,⟨Z694,Z2065,Z3328,Z694⟩,⟨(R u18 Z984 18),Z2261,Z3835,(R u18 Z984 18)⟩⟩,⟨⟨Z282,(R (R Z1367 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z4115⟩,⟨Z545,Z1792,(R (R Z2964 u123 123) u125 125),Z545⟩,⟨(R (R Z749 u31 31) u47 47),Z2109,Z3488,(R (R Z749 u31 31) u47 47)⟩,⟨Z1058,Z2307,Z3881,Z1058⟩⟩,⟨⟨(R u103 Z344 103),Z1436,Z2700,Z4154⟩,⟨Z608,(R (R Z1875 u33 33) u39 39),(R Z3016 u114 114),Z608⟩,⟨Z790,(R u98 Z2160 98),Z3596,Z790⟩,⟨Z1126,Z2343,Z3938,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,Z2380,Z4025⟩,⟨(R u65 Z443 65),Z1535,Z2794,(R u65 Z443 65)⟩,⟨Z651,(R u98 Z1938 98),Z3220,Z651⟩,⟨Z917,Z2233,Z3756,Z917⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4060⟩,⟨Z513,(R u98 Z1736 98),Z2912,Z513⟩,⟨Z706,Z2080,Z3349,Z706⟩,⟨(R u82 Z1000 82),Z2267,Z3848,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1379 95),Z2647,Z4124⟩,⟨Z556,(R u34 Z1801 34),(R Z2990 u50 50),Z556⟩,⟨(R u95 Z756 95),(R Z2116 u97 97),Z3521,(R u95 Z756 95)⟩,⟨(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z3902,(R u18 Z1081 18)⟩⟩,⟨⟨Z353,(R (R Z1469 u31 31) u61 61),Z2736,Z4167⟩,⟨Z615,Z1886,(R (R Z3092 u59 59) u64 64),Z615⟩,⟨Z805,Z2170,Z3639,Z805⟩,⟨(R u95 Z1157 95),Z2357,Z3951,(R u95 Z1157 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u95 Z1166 95),Z2363,Z3959⟩,⟨Z400,Z1478,(R Z2751 u125 125),Z400⟩,⟨Z622,(R u103 Z1894 103),Z3113,Z622⟩,⟨Z814,Z2198,Z3697,Z814⟩⟩,⟨⟨(R Z167 u2 2),Z1265,(R (R Z2459 u47 47) u64 64),Z4039⟩,⟨(R u65 Z452 65),(R Z1548 u96 96),(R u63 (R u55 Z2815 55) 63),(R u65 Z452 65)⟩,⟨Z663,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z663⟩,⟨Z961,Z2253,Z3763,Z961⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R u55 Z2606 55),(R (R Z4073 u32 32) u96 96)⟩,⟨Z529,(R u103 Z1777 103),(R (R Z2938 u59 59) u61 61),Z529⟩,⟨Z720,Z2094,Z3452,Z720⟩,⟨(R u82 Z1011 82),Z2273,Z3861,(R u82 Z1011 82)⟩⟩,⟨⟨Z328,Z1403,Z2682,Z4132⟩,⟨Z564,(R u98 Z1828 98),Z2998,Z564⟩,⟨Z778,(R u34 Z2137 34),Z3578,Z778⟩,⟨(R u82 Z1109 82),Z2331,Z3924,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1178 u119 119),Z2368,Z3971⟩,⟨(R Z405 u104 104),Z1500,Z2781,(R Z405 u104 104)⟩,⟨Z633,(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),Z633⟩,⟨(R Z824 u96 96),(R (R Z2219 u111 111) u123 123),Z3722,(R Z824 u96 96)⟩⟩,⟨⟨Z185,Z1277,(R (R Z2484 u111 111) u128 128),Z4045⟩,⟨Z489,(R u127 (R u95 Z1597 95) 127),Z2859,Z489⟩,⟨Z669,Z2029,Z3321,Z669⟩,⟨(R Z966 u81 81),Z2257,Z3774,(R Z966 u81 81)⟩⟩,⟨⟨Z244,(R (R Z1363 u31 31) u59 59),Z2624,(R (R Z4077 u32 32) u96 96)⟩,⟨Z541,(R u103 Z1789 103),(R (R Z2959 u123 123) u125 125),Z541⟩,⟨Z724,Z2102,Z3463,Z724⟩,⟨(R Z1046 u17 17),(R (R Z2299 u47 47) u61 61),Z3873,(R Z1046 u17 17)⟩⟩,⟨⟨(R u103 Z336 103),Z1424,(R Z2696 u114 114),Z4139⟩,⟨Z587,(R u98 Z1841 98),Z3010,Z587⟩,⟨Z784,(R u98 Z2152 98),Z3591,Z784⟩,⟨(R u82 Z1119 82),Z2337,Z3931,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1215,Z2374,Z3977⟩,⟨(R u1 Z417 1),Z1510,Z2788,(R u1 Z417 1)⟩,⟨Z646,(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),Z646⟩,⟨(R u82 Z907 82),Z2224,Z3737,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1297 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4054⟩,⟨(R Z509 u66 66),(R u34 Z1719 34),(R (R Z2907 u119 119) u128 128),(R Z509 u66 66)⟩,⟨Z695,Z2067,Z3333,Z695⟩,⟨(R u18 Z985 18),Z2262,Z3837,(R u18 Z985 18)⟩⟩,⟨⟨Z287,Z1370,(R Z2643 u119 119),Z4118⟩,⟨Z547,(R Z1796 u97 97),Z2965,Z547⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2112 u97 97),Z3489,(R (R Z750 u31 31) u47 47)⟩,⟨Z1065,Z2320,Z3895,Z1065⟩⟩,⟨⟨(R u103 Z345 103),Z1440,(R u55 Z2704 55),Z4157⟩,⟨Z612,(R u103 Z1880 103),(R Z3017 u114 114),Z612⟩,⟨Z792,(R u98 Z2161 98),Z3613,Z792⟩,⟨Z1129,Z2344,Z3940,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1229 u96 96),Z2381,Z4028⟩,⟨(R u65 Z446 65),Z1536,(R Z2804 u114 114),(R u65 Z446 65)⟩,⟨Z652,(R u98 Z1948 98),Z3223,Z652⟩,⟨Z922,Z2239,Z3758,Z922⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4064⟩,⟨Z518,(R u98 Z1739 98),Z2922,Z518⟩,⟨Z715,Z2083,Z3357,Z715⟩,⟨(R u82 Z1007 82),Z2268,Z3854,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R u95 Z1384 95),Z2678,Z4127⟩,⟨Z558,(R u34 Z1810 34),Z2992,Z558⟩,⟨(R u95 Z758 95),(R u34 Z2119 34),Z3525,(R u95 Z758 95)⟩,⟨(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),(R (R Z3903 u32 32) u96 96),(R u18 Z1083 18)⟩⟩,⟨⟨Z366,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z366⟩,⟨Z616,Z1887,(R (R Z3093 u59 59) u64 64),Z616⟩,⟨Z807,(R (R Z2191 u47 47) u59 59),Z3641,Z807⟩,⟨Z1158,Z2358,Z3952,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
