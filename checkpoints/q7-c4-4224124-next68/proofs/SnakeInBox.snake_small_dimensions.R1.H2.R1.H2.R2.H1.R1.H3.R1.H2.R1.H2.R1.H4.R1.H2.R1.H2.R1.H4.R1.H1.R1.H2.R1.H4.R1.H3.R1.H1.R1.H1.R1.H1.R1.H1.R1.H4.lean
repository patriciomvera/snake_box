import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1238586 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1026937276964864194) (lf 136905641238745) (lf 16108003440)) (node (lf 972865490711117960) (lf 14564368595) (lf 3490135) (lf 972865490711117960)) (node (lf 1876141) (lf 9298154428528259072156) (lf 95667712540696) (lf 1876141)) (node (lf 16308986035) (lf 59930564976683) (lf 123156980039726) (lf 16308986035))) (node (node (lf 900803498022609030) (lf 14564270217) (lf 2072701) (lf 900803498022609030)) (node (lf 14832345237) (lf 53332287348761) (lf 3506535) (lf 14832345237)) (node (lf 15637749927) (lf 123709890896033) (lf 12886179868) (lf 15637749927)) (node (lf 11946737814) (lf 132507057873101) (lf 15369453626) (lf 11946737814))) (node (node (lf 11745222791) (lf 14966939847) (lf 3350935) (lf 11745222791)) (node (lf 53328528793617) (lf 1558296054712647754) (lf 3375481) (lf 53328528793617)) (node (lf 1941677) (lf 893029) (lf 119857371365406) (lf 1941677)) (node (lf 16980123835) (lf 1666395641519816786) (lf 16913006716) (lf 16980123835))) (node (node (lf 47830433718291) (lf 16174948553) (lf 3162419) (lf 47830433718291)) (node (lf 123708011454609) (lf 68725987057741) (lf 3383707) (lf 123708011454609)) (node (lf 106114751783081) (lf 66528037642343) (lf 1335382) (lf 106114751783081)) (node (lf 614467) (lf 68727597867093) (lf 16643981398) (lf 614467)))) (node (node (node (lf 4764917767) (lf 13490512007) (lf 16712007896) (lf 138553901154406)) (node (lf 50031738724379) (lf 16443449557) (lf 3318163) (lf 50031738724379)) (node (lf 11745435815) (lf 15101321375) (lf 10201251864) (lf 11745435815)) (node (lf 7852204085) (lf 138004616012003) (lf 128654538260526) (lf 7852204085))) (node (node (lf 15944059559947) (lf 58829979607051) (lf 208915598770268) (lf 15944059559947)) (node (lf 88521357615247) (lf 136904298930389) (lf 3441003) (lf 88521357615247)) (node (lf 102816082665643) (lf 1013431976714698912) (lf 123155772080156) (lf 102816082665643)) (node (lf 3959840811) (lf 9298240007367613317292) (lf 133053390143546) (lf 3959840811))) (node (node (lf 44533509398537) (lf 122059750981774) (lf 3547567) (lf 44533509398537)) (node (lf 106113677910173) (lf 9224371956933029675210) (lf 3473785) (lf 106113677910173)) (node (lf 97318524510351) (lf 2007269) (lf 126454441230366) (lf 97318524510351)) (node (lf 12953428125) (lf 138005152948403) (lf 1876163) (lf 12953428125))) (node (node (lf 87421443301511) (lf 132506252353741) (lf 3350935) (lf 87421443301511)) (node (lf 1368227) (lf 123709890978005) (lf 10939924496) (lf 1368227)) (node (lf 132504104607919) (lf 132506789404873) (lf 15436374118) (lf 132504104607919)) (node (lf 1663171) (lf 136905641320629) (lf 128657491050586) (lf 1663171)))) (node (node (node (lf 11208351879) (lf 14027399367) (lf 16980599003) (lf 133057014022256)) (node (lf 102265185861787) (lf 16443416725) (lf 3473761) (lf 102265185861787)) (node (lf 15503581351) (lf 1843297) (lf 128653061865496) (lf 15503581351)) (node (lf 1482901) (lf 1126029664987136170) (lf 138550143057966) (lf 1482901))) (node (node (lf 1171471) (lf 1053962173263995074) (lf 16980484317) (lf 1171471)) (node (lf 122606218043535) (lf 123709622395033) (lf 3457393) (lf 122606218043535)) (node (lf 1053944579064422562) (lf 63229100089443) (lf 10603487262) (lf 1053944579064422562)) (node (lf 16845856947) (lf 1657386792527724592) (lf 1572950) (lf 16845856947))) (node (node (lf 7674638247921714299016) (lf 62127843418129) (lf 3522845) (lf 7674638247921714299016)) (node (lf 106113677910161) (lf 9224371956382669815962) (lf 3219847) (lf 106113677910161)) (node (lf 96768768655502) (lf 128108608643239) (lf 136350046027806) (lf 96768768655502)) (node (lf 1135012671697354908) (lf 1126034063570518226) (lf 16241942642) (lf 1135012671697354908))) (node (node (lf 86871620378758) (lf 50033618231379) (lf 3342661) (lf 86871620378758)) (node (lf 10773348927599370633250) (lf 139103053766861) (lf 13087408144) (lf 10773348927599370633250)) (node (lf 132504104607913) (lf 136905372803273) (lf 16644333688) (lf 132504104607913)) (node (lf 1646787) (lf 9298262528114529304756) (lf 126458870415456) (lf 1646787)))) (node (node (node (lf 13356032135) (lf 14564335817) (lf 16846315707) (lf 13356032135)) (node (lf 10478164982626875818004) (lf 1540279456911376406) (lf 3162467) (lf 10478164982626875818004)) (node (lf 3825606697) (lf 1585320401054597152) (lf 86871887822876) (lf 3825606697)) (node (lf 11946737814) (lf 68727060930667) (lf 12482953274) (lf 11946737814))) (node (node (lf 10671497359) (lf 14832771277) (lf 3162371) (lf 10671497359)) (node (lf 999886538786652302) (lf 1117015867454554264) (lf 3391859) (lf 999886538786652302)) (node (lf 15906218155) (lf 8634112179769926238370) (lf 12886196254) (lf 15906218155)) (node (lf 1126002723126591642) (lf 132506990739632) (lf 15436611686) (lf 1126002723126591642))) (node (node (lf 29139004497941) (lf 62128917192721) (lf 3227941) (lf 29139004497941)) (node (lf 106113677893777) (lf 68725718605901) (lf 3441021) (lf 106113677893777)) (node (lf 62125695672337) (lf 1044962122311188646) (lf 12482723875) (lf 62125695672337)) (node (lf 483359) (lf 1126033512673722546) (lf 1876054) (lf 483359))) (node (node (lf 720660063086346376) (lf 119860996235458) (lf 3359063) (lf 720660063086346376)) (node (lf 1417385) (lf 123709890863261) (lf 138548129792016) (lf 1417385)) (node (lf 11289668610479358230546) (lf 8855486620552901755048) (lf 11677491246) (lf 11289668610479358230546)) (node (lf 1876169) (lf 1693419988130267224) (lf 136354475212896) (lf 1876169))))) (node (node (node (node (lf 1335431) (lf 1630279) (lf 136905574121688) (lf 16242221170)) (node (lf 1269787) (lf 14832804051) (lf 3359067) (lf 1269787)) (node (lf 1876149) (lf 9298167940976408625308) (lf 102264782405656) (lf 1876149)) (node (lf 1089973376486105250) (lf 1630362445917470794) (lf 11677769774) (lf 1089973376486105250))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 1711436585663037532) (lf 900812294115631238)) (node (lf 1302559) (lf 66526426882073) (lf 3539303) (lf 1302559)) (node (lf 11879653513) (lf 123709622460577) (lf 13087506460) (lf 11879653513)) (node (lf 66524279119897) (lf 132507057873069) (lf 126456320278586) (lf 66524279119897))) (node (node (lf 11745353871) (lf 122059750981830) (lf 3449251) (lf 11745353871)) (node (lf 53328528777241) (lf 1558296054712647706) (lf 3408249) (lf 53328528777241)) (node (lf 1433647) (lf 1876195) (lf 123155906297886) (lf 1433647)) (node (lf 16980074653) (lf 1666395641519816754) (lf 1597526) (lf 16980074653))) (node (node (lf 47830836387863) (lf 16175079633) (lf 3309875) (lf 47830836387863)) (node (lf 8264866511433774596240) (lf 53332555702301) (lf 83572547584016) (lf 8264866511433774596240)) (node (lf 97318524493969) (lf 66528037642313) (lf 14631067738) (lf 97318524493969)) (node (lf 680003) (lf 68727597867061) (lf 16912449622) (lf 680003)))) (node (node (node (lf 9597689991) (lf 15503777927) (lf 136905574121688) (lf 133056611369066)) (node (lf 102815008792731) (lf 14564368533) (lf 3375457) (lf 102815008792731)) (node (lf 11342766215) (lf 1827035) (lf 123155503644696) (lf 11342766215)) (node (lf 1482931) (lf 130307900137643) (lf 131953073193006) (lf 1482931))) (node (node (lf 24740957921293) (lf 12175328511995280900106) (lf 16980599029) (lf 24740957921293)) (node (lf 88521357582479) (lf 123709622493337) (lf 3375473) (lf 88521357582479)) (node (lf 129205167055019) (lf 1013431976446263456) (lf 15369207836) (lf 129205167055019)) (node (lf 1414162721943142426) (lf 1974385) (lf 136351925076026) (lf 1414162721943142426))) (node (node (lf 97316511015049) (lf 122059750949006) (lf 3383707) (lf 97316511015049)) (node (lf 123705863954589) (lf 8191345281055680184474) (lf 3506553) (lf 123705863954589)) (node (lf 792729753094504590) (lf 57731273482311) (lf 128653464518686) (lf 792729753094504590)) (node (lf 16980123821) (lf 134706483585203) (lf 15436636262) (lf 16980123821))) (node (node (lf 10671562903) (lf 132506252353737) (lf 3547567) (lf 10671562903)) (node (lf 1400995) (lf 123709890977997) (lf 95667175669776) (lf 1400995)) (node (lf 106114751766673) (lf 132506789404841) (lf 15704809578) (lf 106114751766673)) (node (lf 1728707) (lf 139104933028053) (lf 131956025983066) (lf 1728707)))) (node (node (node (lf 13355835527) (lf 14564270279) (lf 16980598971) (lf 136355548954736)) (node (lf 119859250954395) (lf 9003002018649834406036) (lf 3490145) (lf 119859250954395)) (node (lf 15503515783) (lf 1585320401323098192) (lf 133051108442136) (lf 15503515783)) (node (lf 2007221) (lf 1062978719843958954) (lf 12886425658) (lf 2007221))) (node (node (lf 87420906365063) (lf 14027432139) (lf 1139548161054703836) (lf 87420906365063)) (node (lf 999887088878043286) (lf 136904298930329) (lf 3482023) (lf 999887088878043286)) (node (lf 1417261) (lf 106993846205060452603936802) (lf 10940039198) (lf 1417261)) (node (lf 12550758555) (lf 1657386792259289136) (lf 14631305306) (lf 12550758555))) (node (node (lf 1812127763) (lf 62128917192777) (lf 3359007) (lf 1812127763)) (node (lf 123705863954577) (lf 1810525) (lf 3375485) (lf 123705863954577)) (node (lf 96218677297294) (lf 128108608413863) (lf 138549069316126) (lf 96218677297294)) (node (lf 1135012671697289372) (lf 1126034063570518194) (lf 16644595832) (lf 1135012671697289372))) (node (node (lf 31337759301653) (lf 63227757764691) (lf 3162443) (lf 31337759301653)) (node (lf 1384611) (lf 139103322218709) (lf 119856431841296) (lf 1384611)) (node (lf 132504104607889) (lf 136905372803241) (lf 16912769148) (lf 132504104607889)) (node (lf 1745091) (lf 9298276040562678857908) (lf 128657893703776) (lf 1745091)))) (node (node (node (lf 7305658333200028598407) (lf 15638077641) (lf 16846250203) (lf 7305658333200028598407)) (node (lf 10478164982626875817996) (lf 1540278906820018198) (lf 3359079) (lf 10478164982626875817996)) (node (lf 89464347826477860678582280) (lf 12986944727638820388896) (lf 10940022812) (lf 89464347826477860678582280)) (node (lf 1458342) (lf 68727060930637) (lf 119859250413626) (lf 1458342))) (node (node (lf 11745239183) (lf 15906513101) (lf 3195139) (lf 11745239183)) (node (lf 1318945) (lf 1117012018828214424) (lf 3424627) (lf 1318945)) (node (lf 1450157) (lf 8929260084949279064226) (lf 10603749406) (lf 1450157)) (node (lf 12953542837) (lf 132506990543024) (lf 16107700336) (lf 12953542837))) (node (node (lf 98966516727957) (lf 15101206733) (lf 3309861) (lf 98966516727957)) (node (lf 123708011454621) (lf 68725718605853) (lf 3473789) (lf 123708011454621)) (node (lf 62125695639569) (lf 127558852591782) (lf 12483584058) (lf 62125695639569)) (node (lf 385055) (lf 2007157) (lf 15435874390) (lf 385055))) (node (node (lf 972865490711134356) (lf 133055135768770) (lf 3408215) (lf 972865490711134356)) (node (lf 1482921) (lf 8265136760400524181660) (lf 85772107743256) (lf 1482921)) (node (lf 11289920812058490978322) (lf 9150634525732254580904) (lf 13087653934) (lf 11289920812058490978322)) (node (lf 1745101) (lf 1693419988130267192) (lf 138553498501216) (lf 1745101))))) (node (node (node (node (lf 1597575) (lf 56630687899719) (lf 16712106216) (lf 16644874360)) (node (lf 50029859676187) (lf 16443416787) (lf 3391835) (lf 50029859676187)) (node (lf 1026919682631073954) (lf 15101321435) (lf 12886147096) (lf 1026919682631073954)) (node (lf 3825639475) (lf 1630362445917470762) (lf 15369355310) (lf 3825639475))) (node (node (lf 900812294652502150) (lf 1663051) (lf 208915598835820) (lf 900812294652502150)) (node (lf 10551681742394114621454) (lf 66526963769417) (lf 3359083) (lf 10551681742394114621454)) (node (lf 15637815465) (lf 1013431976714764496) (lf 10469687324) (lf 15637815465)) (node (lf 66524279021593) (lf 139104396091565) (lf 128655343566906) (lf 66524279021593))) (node (node (lf 783713206245908614) (lf 999913480043151502) (lf 3482023) (lf 783713206245908614)) (node (lf 53328528777233) (lf 1558296054712582170) (lf 3424633) (lf 53328528777233)) (node (lf 3154468903) (lf 1908965) (lf 10604027934) (lf 3154468903)) (node (lf 12953493661) (lf 1666395641519685682) (lf 14631329882) (lf 12953493661))) (node (node (lf 47830433718279) (lf 15101206673) (lf 3326259) (lf 47830433718279)) (node (lf 417827) (lf 68725987057693) (lf 85771570872336) (lf 417827)) (node (lf 132503030849705) (lf 66528037642281) (lf 15033720928) (lf 132503030849705)) (node (lf 811075) (lf 139104933028083) (lf 123159932829786) (lf 811075)))) (node (node (node (lf 11208302727) (lf 1035937878814244998) (lf 16980599027) (lf 136355146301546)) (node (lf 120407194837147) (lf 16443482325) (lf 3408225) (lf 120407194837147)) (node (lf 15503532199) (lf 14967070879) (lf 15369175064) (lf 15503532199)) (node (lf 12148170901) (lf 129207851638955) (lf 133052584837166) (lf 12148170901))) (node (node (lf 42333143965709) (lf 14698520779) (lf 16980599021) (lf 42333143965709)) (node (lf 122606352326807) (lf 136903762026649) (lf 3408241) (lf 122606352326807)) (node (lf 1053937981860438178) (lf 1013430876934635680) (lf 136349911810076) (lf 1053937981860438178)) (node (lf 12550824107) (lf 1657386792527921232) (lf 138550948364346) (lf 12550824107))) (node (node (lf 114909770817679) (lf 122059348295822) (lf 3211543) (lf 114909770817679)) (node (lf 106113677910169) (lf 9224371956933029675162) (lf 3539321) (lf 106113677910169)) (node (lf 96768768688294) (lf 1612345848116297766) (lf 131951999451166) (lf 96768768688294)) (node (lf 16980123805) (lf 138005018599603) (lf 15705071722) (lf 16980123805))) (node (node (lf 10268893319) (lf 8855446076609772716176) (lf 3178821) (lf 10268893319)) (node (lf 1466531) (lf 123709890977949) (lf 102264245534736) (lf 1466531)) (node (lf 132504104607917) (lf 136904835915977) (lf 16107462768) (lf 132504104607917)) (node (lf 1859779) (lf 139104933028021) (lf 138553095848026) (lf 1859779)))) (node (node (node (lf 11208417415) (lf 15638012103) (lf 16846315755) (lf 138554572243056)) (node (lf 1286173) (lf 1540279456911474758) (lf 3514795) (lf 1286173)) (node (lf 8486285992611741450374) (lf 1585320401323098144) (lf 136349643374616) (lf 8486285992611741450374)) (node (lf 16443154581) (lf 1126029114627145898) (lf 12482797626) (lf 16443154581))) (node (node (lf 96216999387271) (lf 14832738507) (lf 2056415) (lf 96216999387271)) (node (lf 999887088878043278) (lf 1117015867454554312) (lf 3506545) (lf 999887088878043278)) (node (lf 11879686315) (lf 106994141370980030466244642) (lf 95668115193886) (lf 11879686315)) (node (lf 16845856923) (lf 132507057856721) (lf 15033958496) (lf 16845856923))) (node (node (lf 3422740499) (lf 53331750363153) (lf 3522847) (lf 3422740499)) (node (lf 123708011454623) (lf 68725987057755) (lf 3391869) (lf 123708011454623)) (node (lf 1450033) (lf 127558852821190) (lf 11677319203) (lf 1450033)) (node (lf 1135009372759752860) (lf 1126034063570387122) (lf 16913031292) (lf 1135009372759752860))) (node (node (lf 84628054252200188107210760) (lf 63228026216531) (lf 3244363) (lf 84628054252200188107210760)) (node (lf 1417379) (lf 123709890928797) (lf 15369109520) (lf 1417379)) (node (lf 8855234388183685070992) (lf 132506789159081) (lf 102266258800686) (lf 8855234388183685070992)) (node (lf 1679561) (lf 2039929) (lf 131956428636256) (lf 1679561)))) (node (node (node (lf 22541666230281) (lf 14027399305) (lf 16846250171) (lf 22541666230281)) (node (lf 10478164982626875768844) (lf 1777753) (lf 3408231) (lf 10478164982626875768844)) (node (lf 11879653543) (lf 123710025179297) (lf 95667980976156) (lf 11879653543)) (node (lf 1458326) (lf 68727060930605) (lf 123157785346106) (lf 1458326))) (node (node (lf 96217938911367) (lf 15906611405) (lf 3293443) (lf 96217938911367)) (node (lf 53328528793629) (lf 1117015867454455960) (lf 3506547) (lf 53328528793629)) (node (lf 15906250925) (lf 8929278099347788546210) (lf 13087522846) (lf 15906250925)) (node (lf 12953542829) (lf 132506722107568) (lf 16241918066) (lf 12953542829))) (node (node (lf 116560313417877) (lf 16174948557) (lf 3326245) (lf 116560313417877)) (node (lf 106113677861009) (lf 68725987057749) (lf 3506557) (lf 106113677861009)) (node (lf 106114751783085) (lf 127008761233574) (lf 1573027) (lf 106114751783085)) (node (lf 12953460897) (lf 68727597867123) (lf 15704342614) (lf 12953460897))) (node (node (lf 972861642219094152) (lf 1744981) (lf 3424599) (lf 972861642219094152)) (node (lf 1876137) (lf 9298167940976811344028) (lf 86871619387416) (lf 1876137)) (node (lf 12550840499) (lf 9150666052578913616040) (lf 11677646894) (lf 12550840499)) (node (lf 1876173) (lf 1693419988130136120) (lf 15436914790) (lf 1876173))))) (node (node (node (node (lf 13020446854) (lf 56630687883271) (lf 16712106200) (lf 16913309820)) (node (lf 50029725442067) (lf 14832836821) (lf 3440987) (lf 50029725442067)) (node (lf 1368103) (lf 1843423) (lf 13087473688) (lf 1368103)) (node (lf 7852171315) (lf 1630361895557480490) (lf 126455514972206) (lf 7852171315))) (node (node (lf 5033385995) (lf 58829979623499) (lf 208915598835804) (lf 5033385995)) (node (lf 88521357615255) (lf 66526963769369) (lf 3391851) (lf 88521357615255)) (node (lf 1044931881915957384) (lf 1013431976714764448) (lf 119857237147676) (lf 1044931881915957384)) (node (lf 1531963) (lf 9298226494919463764140) (lf 131953878499386) (lf 1531963))) (node (node (lf 44533509398541) (lf 114362766901390) (lf 3514795) (lf 44533509398541)) (node (lf 53328528744465) (lf 1558295504352788506) (lf 3449251) (lf 53328528744465)) (node (lf 97318524510375) (lf 1941733) (lf 15369224222) (lf 97318524510375)) (node (lf 16980123829) (lf 1666395090623021106) (lf 15033983072) (lf 16980123829))) (node (node (lf 10256524826167014998022) (lf 16174948497) (lf 3522875) (lf 10256524826167014998022)) (node (lf 811043) (lf 68725718556701) (lf 86871082516496) (lf 811043)) (node (lf 106114751783057) (lf 136905372803303) (lf 1876131) (lf 106114751783057)) (node (lf 1630403) (lf 136905641320661) (lf 15369715802) (lf 1630403)))) (node (node (node (lf 10134610055) (lf 5973352521) (lf 16980599019) (lf 138554169589866)) (node (lf 120409073901723) (lf 14832803989) (lf 3440993) (lf 120409073901723)) (node (lf 11745419399) (lf 1826975) (lf 126454038577176) (lf 11745419399)) (node (lf 16443154611) (lf 1126029664987136202) (lf 136351119769646) (lf 16443154611))) (node (node (lf 112161730035853) (lf 15772377291) (lf 16980549869) (lf 112161730035853)) (node (lf 122606352326799) (lf 136904298930377) (lf 3441009) (lf 122606352326799)) (node (lf 1053944578930204834) (lf 1859683) (lf 138548935098396) (lf 1053944578930204834)) (node (lf 12550824091) (lf 1657386792527921200) (lf 1597632) (lf 12550824091))) (node (node (lf 114910844559503) (lf 1712209) (lf 3522841) (lf 114910844559503)) (node (lf 123705863954585) (lf 9224371956933029609626) (lf 3187075) (lf 123705863954585)) (node (lf 96768768688270) (lf 1612345848116068390) (lf 133051511095326) (lf 96768768688270)) (node (lf 1135012671697354924) (lf 138005018468531) (lf 16107724912) (lf 1135012671697354924))) (node (node (lf 10671546503) (lf 1728595) (lf 3293509) (lf 10671546503)) (node (lf 1859747) (lf 139103053766869) (lf 12886081552) (lf 1859747)) (node (lf 106114751733905) (lf 136904835915945) (lf 16241680498) (lf 106114751733905)) (node (lf 11953940565911115726914) (lf 136905641074869) (lf 15369764960) (lf 11953940565911115726914)))) (node (node (node (lf 13355901063) (lf 13490512009) (lf 16846315739) (lf 138555109113976)) (node (lf 10477894764999764770828) (lf 1540279456911474710) (lf 3539297) (lf 10477894764999764770828)) (node (lf 1384489) (lf 1585320401323032608) (lf 138548666662936) (lf 1384489)) (node (lf 12013854871) (lf 1941613) (lf 13087752250) (lf 12013854871))) (node (node (lf 96217938927759) (lf 15906480331) (lf 2048222) (lf 96217938927759)) (node (lf 999887088878010510) (lf 1008925627771322520) (lf 3359091) (lf 999887088878010510)) (node (lf 1417387) (lf 133606435250403) (lf 102265185058846) (lf 1417387)) (node (lf 138001260109979) (lf 132506990739664) (lf 1876160) (lf 138001260109979))) (node (node (lf 15944596496403) (lf 62127843385361) (lf 3178789) (lf 15944596496403)) (node (lf 106113677893785) (lf 53332555816989) (lf 3416479) (lf 106113677893785)) (node (lf 62125695688721) (lf 127558852821158) (lf 11678277678) (lf 62125695688721)) (node (lf 483375) (lf 1099011914909499570) (lf 15033172054) (lf 483375))) (node (node (lf 119307817394327) (lf 50033618214931) (lf 3342667) (lf 119307817394327)) (node (lf 1482915) (lf 139103322218701) (lf 136349106503696) (lf 1482915)) (node (lf 1466419) (lf 136904835670185) (lf 12886327342) (lf 1466419)) (node (lf 1745097) (lf 66528306077753) (lf 133055940280416) (lf 1745097)))) (node (node (node (lf 92918464454791) (lf 15638143177) (lf 16846119099) (lf 92918464454791)) (node (lf 10537361557) (lf 66526963769431) (lf 3457383) (lf 10537361557)) (node (lf 11342766217) (lf 123710025113761) (lf 102265050841116) (lf 11342766217)) (node (lf 1360022) (lf 139104396091627) (lf 12483076154) (lf 1360022))) (node (node (lf 10671480967) (lf 14027415695) (lf 3326211) (lf 10671480967)) (node (lf 53328528793625) (lf 1794139) (lf 3252619) (lf 53328528793625)) (node (lf 1417357) (lf 827491) (lf 10603905054) (lf 1417357)) (node (lf 12953542813) (lf 1085497268139327664) (lf 16644571256) (lf 12953542813))) (node (node (lf 1237015) (lf 15101206729) (lf 3457321) (lf 1237015)) (node (lf 123708011454617) (lf 53332555767837) (lf 3539325) (lf 123708011454617)) (node (lf 132503030849709) (lf 1908841) (lf 1597603) (lf 132503030849709)) (node (lf 12953452704) (lf 68727329415221) (lf 16241279062) (lf 12953452704))) (node (node (lf 972865490711134344) (lf 5704933397) (lf 3473751) (lf 972865490711134344)) (node (lf 1482925) (lf 9298167940976811278492) (lf 10939990040) (lf 1482925)) (node (lf 16308936883) (lf 59930565173323) (lf 119858445107246) (lf 16308936883)) (node (lf 1876181) (lf 1693419987324829752) (lf 15705350250) (lf 1876181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92230cc2190401 0x126a30dc24d0422 0x1384229449b89c2 0x187e26384c48c3b) (w 0x12be26284c7095d 0x123a310c33706a9 0x18962628623898e 0x1302313c36107f1)) (q (w 0x96427346298936 0x127e222849e8c57 0xdf2316c22f0591 0x8cc30c462f8242) (w 0x115622484548c33 0x67a318c1810339 0x18d60368633821e 0xe3a31bc05f0339))) (q (q (w 0x2da31cc1e903da 0xc62034c04100d2 0x15da31dc259018e 0x3b4003463d83ae) (w 0x115c26784608c7f 0xeba0bdc0f102f6 0xe641b083ff095e 0xc2406a80b688c3)) (q (w 0x190e1b383b88c83 0x16b2322c11106ad 0x164a323c5c1037e 0x191e32381cd0386) (w 0x192626a84d70919 0x1584003464b862e 0x175400345c38b86 0x112c26945d58ae6)))) (q (q (q (w 0x193624a84928897 0xd2430282b30815 0x5c40ef464f868a 0x194e135832a8ca3) (w 0x120a229c44b08a5 0x1956245848389c2 0x156e2cb855b000d 0x158e2e28563000d)) (q (w 0x1a2e2c48309a5 0x1a32bc5af0aba 0x7522b2c5650b8e 0x196e0ef86598276) (w 0x11740f7844108e1 0x197e12d83288cbb 0x802330c1110299 0x159c003466384b6))) (q (q (w 0x7a40f582c88acf 0xd1c1a484328ccb 0x19a6263847c8ccf 0x14e223cc4e108f1) (w 0x1ac03c466b83b2 0xbc617882008cdb 0x1352337c4790915 0x48408244d589ae)) (q (w 0x111c24983168ce3 0x6ec0b08104888f 0x16642ec85610afa 0x57408246738276) (w 0x181c2b985910ceb 0x19e6021814e8cef 0x19de33b81610b21 0x15862ec85610209))))) (q (q (q (q (w 0x4122ecc46d03dd 0x11722b9c6070ae6 0x19d2220c0f10882 0xfa4338445d82c2) (w 0x3a420384090692 0x19d604785628ce3 0x2e233dc12b0299 0xc6a33ec043061e)) (q (w 0x104421b431b8c92 0x1a0618384368cff 0x11ec242c4d70909 0x11fa341c2c308f7) (w 0x11fe14c834f093e 0x10240c981250209 0x66a24fc13b080e 0x127c342c0e901da))) (q (q (w 0x77c1fa82b30c9e 0x28402e449f81be 0x92a050c191051e 0x79c1064045808a) (w 0x193e0c5819a851f 0x1a1e04080a1064d 0x1a2629a81d90ae9 0x1a240ed81d70a6d)) (q (w 0x444327845c8d13 0x27c02e445d8d0a 0x1a1c059828b0322 0x37c184806b0cda) (w 0xd6e088835a813f 0x1a336c11102a5 0x76c2bb46858a7a 0x7b41ae46878a72)))) (q (q (q (w 0xd841a7468b83ce 0x155c2bd80068d1b 0x153c198854a8d1f 0xd0c1a483d08d23) (w 0x45607481148d27 0xdea34ac1210779 0x1a5e1dd83b90436 0x1a660c783c90305)) (q (w 0x1a6e084816102a1 0x1a761a283490809 0x163a222c4450961 0x1792258c57d053e) (w 0x14a629485fb05b6 0x9b60fb81fb04d9 0x92a252c4e10949 0x131c25d469f8416))) (q (q (w 0x131e27084b68977 0x112c25b44e18956 0x109c22184d88897 0xd1c1d34443898a) (w 0xef41dc825d074f 0x131626a84c2896f 0x115c21cc4cf0871 0x1542350c0f10002)) (q (w 0x135c25c46a387ba 0x6ec145805c8973 0x8a145c07900fe 0x1a8c2a946a58442) (w 0x1a9e108828e8d47 0x4b2354c06f000d 0x12b2096c131037a 0x43c0a9413189aa)))))) (q (q (q (q (q (w 0x93435382488d57 0x4d609a812e8d4f 0x1ab607c80fb03a9 0x119a357c2610401) (w 0xd0c19d44498892 0xfc05b433b81de 0x1ac6172842288cf 0xbc2359c3db0865)) (q (w 0xe5c35942f185de 0x4ec0a746b38782 0x135c25346b5826e 0x135e1b483b6894f) (w 0x1ade0f481eb05a1 0x2ca239c4cf08e5 0x98c19246b981aa 0xfc021868e8d77))) (q (q (w 0x85c10a81268d7b 0x1afe1cc8428842f 0xec2360c03f0cad 0xbac10046c38732) (w 0x1b16021824885d7 0x802363c2630775 0x1b0405c46c9855e 0x1b3609b814a8d97)) (q (w 0x1022359c6b30705 0x16bc35446cf824a 0x97c331455d8aba 0x99401c824484bf) (w 0x198e021824c848b 0x13fe28384ff000d 0x7bc000843908d9 0x3ce07980068873)))) (q (q (q (w 0xc9a135c26b0401 0xaec11cc32b0472 0x6e2236c1f503f6 0x197407845078302) (w 0x1aa609d81de8cbb 0x1b461948219064d 0xce210bc2170419 0x7ec17f43398686)) (q (w 0x96418c42fd85fa 0x12d624a84b485ff 0x8d616882350599 0xb4620c818107b1) (w 0x9c613b82710871 0x9de15882ab0401 0x9aa21cc2a90d91 0x106421b426b84d2))) (q (q (w 0x92c00880448d93 0xb0c32a8314808b 0x124e25a84928da7 0x11f623e86230629) (w 0x12d6086836b06ad 0x77a311c2a70629 0x47408a46d582de 0x16440e1851c8daf)) (q (w 0x1a220e1c2d505ae 0x42c0cf46d98302 0x11c623881ee8db7 0x10da240c4950901) (w 0x840934495882a 0x1b7606786868043 0xd8431384af0759 0x90a257c5870b16))))) (q (q (q (q (w 0x90c10682490026 0x9261878688841b 0x1b7e34480d50aed 0x66c0ce80150229) (w 0x195632a83168dc3 0x8ee11e823b0649 0x1b8e34381c10d11 0x1b962478669052d)) (q (w 0x1022373c30f0a69 0x4c421146e986de 0x18bc1ae46eb875a 0x4841bc462f86aa) (w 0x1bbe0bf83d48ddb 0x1a378c3db0809 0x6040ce819b002a 0x15ec2ab830f0d12))) (q (q (w 0x11bc0f74557892a 0xf640c783f283df 0x35411c446f87a2 0x189631283f88de7) (w 0x164236ec0df0db9 0xa1c19544338866 0xc1c35d46f58652 0x1bde07086868d77)) (q (w 0x1be636c86f30aed 0x1a0237dc10b0341 0x7b419d46fd882a 0xce607783388677) (w 0x9e20c1c0ed0305 0xd241f8427983d6 0xcf6077833c87e3 0x9ea097c0eb025d)))) (q (q (q (w 0xd241f9427b83d6 0x8c60f4823087e7 0xde230cc1e90c31 0xd141be4379868a) (w 0xea61a383a886fb 0x1a621bdc34506f5 0xc3c36240ed81da 0x4d607581348d33)) (q (w 0x1bca331c30f0cc5 0x78411546c58612 0x5e6072817883c3 0xcd2115c0e70665) (w 0xc1c12240e781ce 0xcce03686da848b 0x4b219ac30b0c59 0x3940bd412d81d6))) (q (q (w 0x5ee0f3821681cb 0x9c210bc5330d09 0x3d400341e383c6 0x9c621e800081eb) (w 0x221ec43f0001 0x115c07840018876 0x10fe22c80f08877 0x46a078c45b01e1)) (q (w 0x113a08dc4b308be 0x11ac228444f88d6 0x115e267849888a3 0x10fa000c4d10001) (w 0x1224138443f897e 0x7be24481ee84e3 0x10f222cc46908c9 0x3a4003443d88d2))))))) (q (q (q (q (q (q (w 0x3de07b800681d3 0x1a077c0ef000d 0x15a400340eb81d6 0x117e2b7800688b7) (w 0x1a232c56d000d 0x15c400344698a36 0x12262b5800688d7 0x412003c4e9000d)) (q (w 0x157c08240038006 0x8ae0f2822a820b 0x8aa073c1e501cd 0xcfc07341e5867e) (w 0x8ae2e4856681cf 0xcf219fc1ed0671 0x7b4077433d8686 0x4162e4810481df))) (q (q (w 0x116a19ac41b0669 0x174422f445b8b96 0x11962e7846488bf 0x11aa234c52308d1) (w 0x1734244446b8ba6 0x1e27880068913 0x140224cc2030485 0x1b7a259c2a30dba)) (q (w 0x1bc34744bf8302 0x1b7c35e80b7099f 0xf4420c83d70db2 0x134637e857b0672) (w 0x13a619386c90dbd 0x8042688289051a 0x10da268c57b0b0a 0xa0c27444f1881a)))) (q (q (q (w 0x161410084d10502 0x105c21b42838af6 0x48c006811489a3 0x1ac04f819f03be) (w 0x12fc36c85770576 0x15ec19c83d70df2 0x9e414181fb0dfa 0x18fa274c28303f6)) (q (w 0x49409d851b8006 0x15dc0ef840502fe 0x16142bd83d7097e 0x15ec19c84e904f2) (w 0x13a614181fb0dfa 0x148e14181fb04f1 0xbdc299c4bf0cbd 0xce42c283d908de))) (q (q (w 0x1bf414181fb0af6 0x10340c983f285ef 0x13a414181fb05ee 0x1aa40c081d485ef) (w 0x12fc299857705f2 0xce41ec83e507d2 0xbdc37e82830af6 0x1bc36b42f789d2)) (q (w 0x15dc0ef819d0336 0x10641e486df0d12 0xbde29184e905ee 0x832138c27108c5) (w 0xbdc2bd825b045a 0xa141ec422d8506 0xc1c116428387a6 0xbde1188242845b))))) (q (q (q (q (w 0xe9a069c0d30ded 0x4f61db83bd027a 0x22421485c50589 0x5540ef42f985b6) (w 0x18bc105868e8673 0x11c416c84288417 0xd941b181590882 0x9941d683b109d6)) (q (w 0x15e42c18329049e 0x44c0cf42d98aaa 0xf6634783b780de 0x1a3a231c1310849) (w 0x9bc1ea44bf8006 0xf661ec868889d3 0x8b611686810832 0x148e0cd81130d1d))) (q (q (w 0x6740cd811300e1 0x157e13782968a67 0xca22b3c305086d 0x112c211456984c6) (w 0xf7419883990782 0x15b626a849c8ad7 0xa5a2b7c5c50585 0xa8c03182c308f6)) (q (w 0x9d42be447b84ea 0x80c02f829a8ae3 0xcbc29a862f0166 0xb0c1e08083010a) (w 0x15da14dc58504ea 0x136c22283b30672 0xf742c38361084e 0x15bc21343398b16)))) (q (q (q (w 0x131c14d45c58112 0x108c26984790906 0x15d420e85890732 0xf7421a82750b8a) (w 0xce42be858b0b1e 0x163c169824f0642 0x15d214dc22d0b1a 0x15ac2e28589083a)) (q (w 0x162c2c3857107ba 0x11e425982948643 0x18bc211820309a6 0x10742c4833d0732) (w 0x15ec13a85c50aea 0x16342c783dd0b0a 0xc842be858b045a 0x163c21a829b0656))) (q (q (w 0xa1c169822d0b1a 0xba42bf82f50a3a 0x80417985910d02 0x108a14dc57b0b0a) (w 0x135416083c106fe 0x13042618483098e 0x12cc1fc432187ba 0xcac09e835f0642)) (q (w 0x15d420e858904c6 0xb4c2be82750b8a 0x15fc17a851d050e 0xf74340843505d2) (w 0x1644116858d0b1e 0x15ec2c2820105e6 0xa1c14684070536 0xa6e2bd85850402)))))) (q (q (q (q (q (w 0xea2174c08508f5 0xe3c1ca82f38272 0xf741cc84ae85eb 0xa5c0bb86368643) (w 0x110c1fe4339878a 0x14d416d82e886ff 0x15dc06d80d50a3a 0x10da174c6dd0a02)) (q (w 0xc842c54443863a 0xce01980b68643 0x1a3a23dc24f0651 0x4940ef44af8d3e) (w 0xba420985908967 0xc9c2be82e98dbe 0x8b42c6858f086a 0x10922b5c6810536))) (q (q (w 0x107c36f45cb89a6 0xa6c193856b0afe 0x17122b5c681086a 0xe6c32e45c585b6) (w 0xd8c16c85cd873a 0xff41fc81a3034a 0x160c25584c109a6 0x98c2c585550af2)) (q (w 0x131c19c42d98652 0x9f41ee82d908f2 0xaac280829d0b1e 0x8042b5857d04ea) (w 0x8b42c6857b0b0a 0xb6614d8681086a 0xfdc0ef81550765 0x77c09d81748673)))) (q (q (q (w 0x161c1ab810d07ef 0x162c2c7835f06c2 0x130419c83fe8ba3 0x81423843398956) (w 0x89c317843d0b0e 0x80c03080650452 0x120c14a8297058e 0x15e42c1858508f2)) (q (w 0xce41fc42c78aaa 0x17c05943398982 0x11e416382970106 0xcf434485d10672) (w 0x164420784130b12 0xa742c7827d05b2 0x9d412782ab0a02 0x1614100856b0afa))) (q (q (w 0x994116858d0af6 0x10d419482630b16 0x9962bb829b0d02 0x1644131820b0641) (w 0x106c2088589067a 0xca412782650afe 0x8b42c6858f0536 0x15ac14e8681086a)) (q (w 0x15fa105c57b0b0a 0x82c36f82e9083e 0x8b42c6858f0afa 0xfac203420b8d02) (w 0x9f611782f484cb 0xb6c1af83db0dd5 0x36c28e8409080e 0x1712155c3990aee))))) (q (q (q (q (w 0x147420383db0ae2 0xb1e2bb82a901b6 0x15d420e82ab0b11 0xaa42c5824f058e) (w 0xaac13285908557 0xc9c116858d0d76 0xa6c3408435064a 0x15ec2c282010552)) (q (w 0x118c1d6422d8416 0x101c1af83db04cb 0x1aec2c583990812 0x106c20885890b22) (w 0xc94127822d0afe 0xaa414d8681086a 0x15ec2c282010416 0x21416d82c28417))) (q (q (w 0xf6c1ee8432845b 0x4ec09181748537 0x12fa155c09f03be 0xb6609d82c78b0a) (w 0xd941d9811907f5 0xbd61cc842285d3 0xee20f2c1e50785 0xe3a190c3bb0436)) (q (w 0x192418a4325866e 0xf7417a4337884e 0xd7410a835685eb 0x10ce37283148673) (w 0x4f2050c0a10101 0x66a09ec1f506d2 0xb9418b43698302 0xe5411e82f2887b)))) (q (q (q (w 0x1924214423d871e 0x12fe172831705e7 0xb3c13782250d65 0x101a2b5c411059a) (w 0xd9c20445c5853a 0x18b61f884068ba3 0xfc213dc27b0591 0x7ec10542c98326)) (q (w 0x3ec1f8462f83ee 0x93c223464986f2 0x107421b444789ba 0xfa61f484068cbb) (w 0x10ea32fc2190279 0x1262073c0e708ae 0x120c14a82c1044a 0x7ec13d443b88f2))) (q (q (w 0xde211ec27d047a 0x106c21b427d824a 0x1a1606385008933 0x782207c40f086d) (w 0x101a239c5d908e6 0xd9c08a469f87b6 0x1a7c21346b386e6 0xa3414283348d3f)) (q (w 0x9640628316850b 0x1aee0bb819a866b 0xec211ec22f0479 0xf7421346d78926) (w 0x72c0e382c68db7 0x1bce26283f88dcb 0x109a21dc2750875 0x135420286f787b6)))))))) (q (q (q (q (q (q (q (w 0x1aba37cc315091a 0xbcc18a425d84ba 0xf52357c39905e7 0xc2c21b43d58dee) (w 0x189631283188def 0x12f237ec25306c6 0x124c1d944bd8902 0xa5a37fc25905fe)) (q (w 0x9d414a470184ea 0x8f620d823c8e07 0x1012382c307081d 0xd9c1aa4707885e) (w 0x1c2612d843886ab 0xde4163818b0a45 0x87c0ef81250276 0x163421d857c8a47))) (q (q (w 0x10a41cc8589082a 0xc54245848d09aa 0x10ee14e858b05aa 0x13ac28e8259097d) (w 0x1a241cc80d10192 0x2ec20d841f0b12 0x11dc01481e08e17 0x22422082c50136)) (q (w 0x324275851d02b6 0x15d434483df01a2 0x162420a841d0b1a 0xe641ce839b0766) (w 0x10ec2148427049e 0x1144241844509aa 0x125c2458491091a 0x1c2c2bf82d5062a)))) (q (q (q (w 0xa742c585550b06 0x1a221cdc0bb06be 0x11de064843b837e 0x10da179c2e505e5) (w 0x16042c885230736 0xb1c0dd82488737 0x77c092813b0a47 0x6f40dd82c68e17)) (q (w 0x1c3e36c858c8e1b 0x484116819b04ea 0x120c23b870d0a3a 0x15fc0e183150916) (w 0xc2c2be85350d12 0xe6c38580bb061e 0x70e14e85810b22 0x10141cdc28907e1))) (q (q (w 0x1c4636c819a8e17 0xbfa389c65d0d11 0x101236bc2590dae 0x60c0cd47158326) (w 0x147417286f88e2f 0x1c662c880bb08ee 0x147417280c50df1 0x5bc38b84eb037e)) (q (w 0x77c09d82c7023a 0x1c5414e85910e32 0x1c6617283368df3 0x2ec23b871b8a3a) (w 0xb9406283368e3b 0x1c7e267819e866f 0x4ec163811d0e22 0x10141ed871d03be))))) (q (q (q (q (w 0x16042c887150df2 0x1c4a37cc1c3053a 0x1c4e05d871b0192 0x1c4c1ee84950b19) (w 0x1c4e1cc8589053a 0xb1c390c11d0e2d 0x1c8e09d81bf038a 0xe4392c06b016d)) (q (w 0x30c34487278a02 0x193416383150376 0x109c27584dd02de 0x1c8c28e82e5066e) (w 0x125409d858d07ba 0x1b5a394c1df053a 0x67c275806b0d0a 0x1a24163811d02de))) (q (q (w 0x4ec0aa81bf038a 0x14d401c84ae8d0b 0x96405e858709d6 0xec418a8361049e) (w 0x1374222864d075e 0x1474172842909b6 0x1ca42c483990d0a 0xec614e81df02aa)) (q (w 0x123426a87130851 0x11dc28e82e5062a 0xa742c083b10176 0xb7421343b18b1e) (w 0xff417481a30b9a 0x123c22284d50c3e 0x96417f8491091a 0x36406b84eb0a02)))) (q (q (q (w 0x1bf42aa85790b06 0xf7438d80bb07ba 0x90419242e98176 0x148a120c4350c42) (w 0x147419b84eb02de 0x4ec2c6872307ba 0x12be0df8248864b 0xc92140c28104f1)) (q (w 0x160414e858f0aae 0xc5405e86e6864b 0xe6421484dd0c9a 0x147417283250b12) (w 0xc9614e8581095e 0xf4c083832f0699 0xd8418786d90e22 0xe642c482410b0e))) (q (q (w 0x126c26a8429072e 0x163418a848b091a 0x14741ed83dd05ca 0x77c05d84770e3a) (w 0x162c1d88435064a 0x1be42c7829d0b02 0x2ca0e1c5910386 0x1732046c08d099e)) (q (w 0x1b6a120c3e307c2 0xec6246832589aa 0x1c9a257c7250a01 0x9642e684eb034a) (w 0xecc1d783ff04a6 0x148e2aa85790b06 0x173422b818503c9 0xb841b183990bb2)))))) (q (q (q (q (q (w 0xfe4313842505ba 0x131c1ee842707fa 0x187c24684d50916 0x46429141e5891e) (w 0x108a16ec36507fe 0xffa170c3dd05d2 0x1632174c365034a 0x102c2c783dd0e22)) (q (w 0x6ec1638125023a 0xf6c0ef813b0d12 0x94c1b183b286cb 0x90418782dc84a7) (w 0x163c1f183e104a6 0x10a41ed8365080e 0x111426a861f084e 0x160c248848d091e))) (q (q (w 0x77c0aa85550af2 0xe406184ae84a7 0x714344851d061e 0x13ac0b782c70376) (w 0x94c18a831304b2 0x232129c1df0276 0x14740df8689061a 0x23616a82e50afe)) (q (w 0x101c0c986cf058d 0xfda16ec1df0276 0x1fc05b81230096 0x94c16e84b08627) (w 0xb0a046c58b011a 0x155c2c642538112 0x1624203858f05c2 0x1c7421483db0732)))) (q (q (q (w 0x162c18a848d09aa 0x16040e1808d0176 0xa842be42dd8b22 0x13ac06e850105c3) (w 0x1374326831704b2 0x10a21b1c0bb0d3e 0x123426a84270482 0x9643868317022e)) (q (w 0x37406684eb0d12 0x163c15282a70a02 0x15e42c182dd06c6 0x23405d858b0aaa) (w 0xa962c885810386 0xa9417284770a39 0x70c2c08591011a 0x70e00a80e8811b))) (q (q (w 0x1b4a152c12b0371 0x9d434142dd85ae 0xa1c17543638e06 0x54409a8152850f) (w 0xbae097814c826b 0xaf2119c2330461 0xd3a15cc2b903ee 0x189a15ec3ff0c52)) (q (w 0x3440ef434f8c3e 0xff6062851886cb 0xc6e12c831b0d7d 0x102e2048649080d) (w 0x1a5a21fc43f08e9 0x10da22bc0f902be 0x8cc1254475883e 0x3c60ac80f08467))))) (q (q (q (q (w 0x170a0acc111033d 0x3a40a944af80de 0x7a433144b181d6 0x60c0ce452383ce) (w 0x118c1d7455581f6 0x1024203835f07b6 0x15e634e86048aaf 0xe1a00ec01d0235)) (q (w 0x5041d4411b844a 0x44009835c870f 0x1766037863e8027 0x66a310c4af0171) (w 0x60a2ecc19f0bb2 0x1bc2b2462987ca 0x131626284248c93 0x752341c289056d))) (q (q (w 0x1ab408a468581f2 0x1a7e0ce819b00de 0xfda367c261051d 0x62c0c146e7824a) (w 0x1c2414684068df3 0xac35046fd84be 0x15c04c46a18052 0x8dc1ca4057810e)) (q (w 0xe1c1c843958722 0x19541624387872a 0x28c387465585ae 0xc22f470383b6) (w 0x57400147098c06 0x57428d470f82c2 0x4dc097471382c2 0xc2ad471b829a)))) (q (q (q (w 0x3a40a6471d8b42 0x1c8e082800301d6 0x1b4a392c29f0da5 0xc3c23346d384ea) (w 0x151c001821688cf 0xfee26283fa8e4f 0x16dc09480030cad 0x43c03681a08e53)) (q (w 0x1cb602086568e57 0xfee1cc836107f5 0x452397c03d0cad 0x164a398c0110086) (w 0x43c32b463d8c7a 0x1cd624d834c8e67 0x9d439247378662 0xb5416b852e8e4b))) (q (q (w 0xc2406780b68a5f 0x1b5e0ab86d68e73 0x147a39dc1c90e39 0x3c239ec59d05ae) (w 0xdc00340f183de 0xe6436b4037807a 0x149c17285ec83df 0xf7430545278a5e)) (q (w 0x11f623e87008a5f 0xc02274c3db09d1 0x14a22f6c1f503ee 0x17b436845278a4e) (w 0x106419e83568a53 0x540a845ed883a 0x66c31f860b801e 0x57c39346d7833e))))))) (q (q (q (q (q (q (w 0x87c376415f82ca 0x102239fc405080e 0xfc414481f70dda 0xd841d747418e7e) (w 0x61402a81788e87 0x7c4135813c80ab 0x71c29c413d83ee 0x1d160e3866a830b)) (q (w 0x6161b981850e4d 0x14da3a3c26701c5 0x44436b47458e8a 0x75c29a853d0e93) (w 0x1d3608782168e97 0x69c344853d0dae 0x9ae135840a8e9f 0xfbc0ea83070cb9))) (q (q (w 0x151c210840104d6 0x86c1bc80f90a7a 0x1bac1cc854b012a 0xd7c1ed824f05b6) (w 0xe64132426b8a9a 0x9ac2a082850a96 0x15341af83db049e 0xf9c1f5855304c6)) (q (w 0x9962a3853d04be 0x99428c80db0a71 0x14f418386fd064e 0x1c9a132c4010a8e) (w 0x10410b426b8276 0x8bc183824d050b 0xa7c2048550845f 0x74a37ec29d07df)))) (q (q (q (w 0x109a0e8c1d101fe 0xbda0e9c2e50c96 0x93c1bc81f5042a 0x15342a58399075a) (w 0x1d2c29b421586be 0x111410a813b0832 0x15341cc842509b6 0x152c20b843501f2)) (q (w 0x9741dd4215882a 0x14f41f3821505ef 0x4ec0a083db0a8e 0x66a10ac42b0aa6) (w 0x1d2e31f864b81d2 0xa8c2814751820a 0xa8c2be47538b56 0x1bc27f47558b1e))) (q (q (w 0x1d6610d837c8eaf 0x1bc3adc5230961 0xa8c235475d8c82 0x50434b475f89fe) (w 0x10c3ae47618202 0x1544151853e8ebb 0x80414684070ec7 0x1d7429e854709fa)) (q (w 0xa74193823903b2 0x13f420487628473 0x43c00d428d853a 0x170a00dc03d00de) (w 0xa34204801b0ebe 0x8e410d8211043a 0x6e0ec829d0656 0x101c0ef819304d5))))) (q (q (q (q (w 0x13f429f82a30aa2 0x76414e801b0612 0x41407485d88037 0x64c09d870f0e4e) (w 0x84634e840703be 0x8e62f7829f0af1 0x9ae14f82a30a15 0x9ac28a82a10bf1)) (q (w 0x175c153850884d7 0x844146c26b0bc2 0x6e0ec829d0036 0x6c108c16103bd) (w 0x1cbc2ae80b68037 0x16c415085b50612 0x6e00d866b0a0a 0xf2e0c783cb0305))) (q (q (w 0x1574284c733033d 0x98c1de450b8cd6 0x29c31985c28a2b 0x13fa3aec2a10a7e) (w 0x1d7e27e80a70c66 0x150c05386330ac9 0x242319c75f0eba 0x69c31980d501b6)) (q (w 0x246285801b03b2 0x13f2319c44b0849 0x1c23aec1d90ec6 0x1d7e0ce819b021e) (w 0x105c34847658796 0x1d9e1a68499086e 0x6a408dc11b0595 0x1a4421383c305a6)))) (q (q (q (w 0x106c2a9854f0a96 0x76421b867f082e 0x127425384b909aa 0x41c08885490ece) (w 0x3b421b42cb83b2 0xc143b282cb0336 0xd7c20383db034e 0xa8429f42cb8812)) (q (w 0x1d7416587658a86 0x2440ec829d09fa 0x15b62b6834c8597 0x177c1728331084e) (w 0x14942ee85db0bc6 0xa8428845258bae 0xb9421345118be6 0x145e15084fb0a2e))) (q (q (w 0xf040d4826f0235 0x109c16983310786 0x135428b85fb0bee 0x17da08dc4a70972) (w 0x134a0d4c5130542 0xa8428b850f0e6e 0xcc424e834c894f 0x6a425385f10236)) (q (w 0x105c20d85250a22 0x101c1ed84370cfe 0xa74146840906be 0xc3406481070222) (w 0x6c16580d50122 0xf9c181411b8a16 0x60c166823507ca 0x66c0c783cb01da)))))) (q (q (q (q (q (w 0x101c18680c90236 0x3540d38091051a 0xa74285801b0596 0x46e02180b881db) (w 0xf940ee86cd03a9 0x6a60cb818f0306 0x1c8a11ac6b50ce1 0x1a743a081690d6a)) (q (w 0xc0e0f880e88597 0x8d408481930595 0x3240d4819b0222 0x101c08d80ab034e) (w 0x6c06a8091051a 0x10da048c29d0a16 0xa3420380910856 0xa74285801b01aa))) (q (q (w 0x6a60c786288123 0x63c0d482350595 0x1a6c0cf819d0222 0x101c04880af015a) (w 0x69c14e80d5051a 0x13f2048c50b0036 0x10fc0f041a98eca 0x1bac1d9839902b6)) (q (w 0x11cc1cc855683c3 0xa740f0820f008e 0x11e21384db088a 0x7540a082650775) (w 0x15340b483670326 0xac02c827f008e 0x94c162802d0052 0x1144241809b0132)))) (q (q (q (w 0xb6c21384df09a6 0x14ec29881a70842 0x76428c80890a8a 0x612014c35f07b6) (w 0x72c393402b8396 0xfb438b8109005b 0x1024014855307ca 0x13f405d829d080e)) (q (w 0x38427380db0a82 0x142c0d380ed0352 0x6e04881d90036 0xa638b81090e4d) (w 0x24427e801b0ec5 0x10243aa401b83b2 0x1b1419582010436 0xa7406a862f0612))) (q (q (w 0x1602023c5850af6 0x1a24280804705c2 0x75c0d3801b0c7a 0x64409182c68037) (w 0x1ec03f81df0276 0xa7431e80cd00d6 0x1660358508808f 0x4142b082390e25)) (q (w 0x1ac03d819d031a 0x77c0ae8161053a 0x69c0238059019a 0x8a023c01b03ae) (w 0x2840b08167043a 0x1cbc39c405983be 0x164193409180d6 0xc2403480910656))))) (q (q (q (q (w 0x8741954059819e 0x18bc362809f0402 0x16431e857b0b0a 0xa740238309019e) (w 0x11e00d81d7034e 0xcac19683050601 0x8c0fa81f7043a 0x64403d808100da)) (q (w 0x59c39381c5038e 0x37c0ef816102ba 0x14fc11183ee80b3 0x1ec040806d0046) (w 0x5740b387270322 0x1642a181df02c2 0xa7c29f4069853a 0x109c22383ba8123))) (q (q (w 0x154c0ea82e50282 0x14640b4802b0326 0x74c2a9409987b6 0xf6c0c987270396) (w 0xa41f281d48137 0x96404d80fb01f2 0x154420380990a9a 0x146429f829f0dfa)) (q (w 0x2ec06e80d709ce 0xa7402c854300d2 0x1a240ec85390036 0x10f200dc1a7008e) (w 0x35c273851904b2 0x1c9a023c0bb01ba 0x194a02cc1c9038a 0x1c9a034c1f504ee)))) (q (q (q (w 0x83204cc17102da 0x10d40b483bb046e 0x151c21c8269055e 0x66a067c5390a7a) (w 0xf1a076c7170362 0x61613a8701097a 0x6a6092812102a1 0x74e0fa82310c35)) (q (w 0x78614e84090519 0x100a100c52301d1 0xd240ff8345056e 0x7b419e420d83f2) (w 0x8760f581c2841f 0x10da11ac3450dd9 0xc2c24c42378826 0x996349846e8473))) (q (q (w 0x1732134c69d0e7d 0xd0412042778682 0x9fe20c83d48483 0x115a157c1050a35) (w 0xc2c11e41018202 0x11e0668046847b 0x61c0bc802704e1 0xb0c160805300ca)) (q (w 0x9d438083c70782 0xfcc1e940538662 0xb9c13b41798506 0x9c613a82dc830f) (w 0x1b4a141c1930e45 0xb2e16b82c58112 0x2e2162c01b0589 0x1c8c16342e18126))))))))) (q (q (q (q (q (q (q (q (w 0xef41dd83450282 0x1644216843685cf 0x147418782f30603 0x32405d801b0b02) (w 0x77c06a83bb072e 0x4ba182c24f03ae 0x53c1c581398272 0xc14196c0430d32)) (q (w 0xc1612781a70776 0x53219ec01b05e5 0xa1434d41398272 0x2ec19e851900b2) (w 0x1a241dd839703be 0xc142a9824f034e 0x193c0ea434183b2 0xeec1d1874d0693))) (q (q (w 0xe8e0ec81a70d12 0xdea1e5c1f5074d 0xe9c0fa823b019e 0x1d3409c40cf8282) (w 0xd042a180db0746 0x1a241dd81df03b2 0x7d612781a7060a 0x1d1409c81090e45)) (q (w 0xeec0fa83a5073e 0x69c18286890a8e 0xeea09cc24f03b2 0x18f4335824f065a) (w 0x54209cc139034e 0x198a0fac72f0e66 0x18f211dc6990d9e 0x7d60d3866b03ea)))) (q (q (q (w 0x1c8c182c18b0339 0xd0606481de865b 0x6aa1cfc0d503bd 0x195407281ab8702) (w 0x15fc0d2808900ae 0x105420b83ff0b12 0xf7421b835f0b1a 0xcf4172833707c6)) (q (w 0x72c0a085910772 0x11442c181f50266 0x123c30f84970892 0x163c09c801b0632) (w 0x157c1eb405783ae 0x17c1a8858d0afa 0x16440ce819b07ba 0xb1c37286970316))) (q (q (w 0x75c2c785850036 0x3960fa83b907b6 0x15fc17880050d1d 0xa6c169857d058a) (w 0x754278858d01da 0xc8407280fb0242 0x11e42c281a70772 0x4e400d83190916)) (q (w 0x34427580570b1e 0x77c05d80cd0a02 0xd0428e839f0b02 0x39618781d703ea) (w 0xa6e1cb84bf0601 0x147418783f901ca 0x2ec18c848f0c3e 0x4e400d834103be))))) (q (q (q (q (w 0x163c0fa839f0b02 0x75c14d40e583ae 0x2240d586548537 0x125420b85890afe) (w 0x1a7c19e81770df2 0xdcc21b86e50b22 0xee41af80e506ce 0xc6424b84490536)) (q (w 0x14742c081df0176 0x4e400d81a70682 0x75c0fa839f061e 0x544087875a8113) (w 0xd141a383b881cb 0x22607280888357 0x2ac0cf40e58086 0x7d404481df05e3))) (q (q (w 0xc861cf81f48603 0xb1c090829b0771 0x2ec0eb851d0272 0x147402b81f503be) (w 0x7d40ef80bb03ae 0x10b409083b880af 0x45214dc1d5058e 0xa6c07c81410c86)) (q (w 0x13ac1828057086e 0x34405780ab0a02 0xc040ef8011019a 0x3941a083210b02) (w 0x2240fa81d7034e 0x4dc330810080af 0x42434b40898282 0x3c0cf40e58222)))) (q (q (q (w 0x4560a882170203 0x1a22072c54701ca 0x69c0ec8057022a 0xc061e5837a8537) (w 0x1d1408883bd0746 0x16407285470e46 0x1a24044829b0212 0x7d40ec8057034e)) (q (w 0x154c25f854304c6 0x16439185190e8a 0x3941cb829b0212 0x4e40ef80bb0112) (w 0x1a240ec854703ea 0xe4a044c1a700ae 0xd3415686910c32 0xcec04d835f080e))) (q (q (w 0x146407183b90a92 0x4dc0838111009a 0x3e435a81c90282 0x1a242a380290e2e) (w 0xc64245849b034e 0x76402b82630a86 0x77c05d81390036 0x1d1a014c1f50112)) (q (w 0x714196840700ee 0xa407d80ff0326 0x1a240ec854704c6 0x2240ef81a700ae) (w 0xe8c067402983ea 0x101c2a1831d086e 0x154c28c8193067a 0xac1cb805905ce)))))) (q (q (q (q (q (w 0xef41dd837306ce 0x15c34481d703b2 0x2240ef80bb034e 0x8540ea404d83ea) (w 0x101c1f484370056 0x36c191831f0812 0x4dc3a6814c8057 0x69c34483730e4e)) (q (w 0x16604481d900ae 0xf6c1f284250aa5 0x26e1dc8405072e 0xf4c1eb84170501) (w 0x66c083834d065e 0x15240c9818b07d2 0x26c1af836700b2 0x122c246849b09aa))) (q (q (w 0xa401585430632 0x2240ef80bb009a 0x69c09c81f500ae 0x1d3a014c01b03b2) (w 0xcdc2b2402b83b2 0x1ad401b803d0baa 0x7440ef80d5011a 0x75c0d3809503aa)) (q (w 0xf6c01580290036 0x11a201bc19307ca 0x2340ea86b5007a 0xf60ef80d50192) (w 0x18f40e780430d69 0xf940c98037007a 0xac01481d7034e 0x123426a86be806f)))) (q (q (q (w 0x10e0888268807b 0x13602182f102a1 0x48421b80ad033d 0x13404686e5081a) (w 0x7d420281df01aa 0xac01481d7006e 0x1a6c35a82828057 0x69c34481150086)) (q (w 0x7d42bc802903b2 0xa0c026403787ea 0xfd42bc869b0d6a 0x484202404d83be) (w 0x1b940e3842b0e2e 0xc3c21b804d011a 0x75c0d3803701aa 0x7d40ef802b0052))) (q (q (w 0x10ac0868268806f 0x23421b819f0dca 0x1a2436f80af0156 0x46a026c1d7034e) (w 0x77c05780a90156 0x64c016874080af 0x45402181110212 0x77c01b804d00ae)) (q (w 0x76401581f50af2 0xb12015c3f50052 0x16342be857f05ae 0xb60eb851d0b02) (w 0x67a01bc10501d1 0xce41be404d8086 0x148c10b405786ae 0x5440ec804101d6))))) (q (q (q (q (w 0xc2435c4059829a 0x256169847a8113 0x39a04dc1df03e9 0x187c31381e50312) (w 0xd8430b40a9891e 0x43c10040cf8c12 0xf7419b40e580b2 0x72c0e3872681cf)) (q (w 0x150420b82cc822b 0xb4c16d80830a9e 0x27404b826f0d46 0x130435082950c4e) (w 0x19403984510902 0x128c250849b00c2 0x14ec00d868d08fe 0x6941b085450a62))) (q (q (w 0x7642a985510346 0xebc12880f080c3 0x189c1f08241075a 0x1961b084ab0982) (w 0x89c11481e304a5 0x15042a582db05f2 0x9042a78767092a 0x1514298853b0d46)) (q (w 0x7642a9855106c2 0x10940c3842680e7 0x1cc31384c309aa 0x81403284830936) (w 0x4542a98061040e 0x41c00d81a50346 0x14c429d80bb0212 0x1544014854d0a8a)))) (q (q (q (w 0x16408885490056 0x139c06f84fd060e 0x7d406d851901c2 0x18607281d90136) (w 0x152c16d822f0a81 0x154c03983fb06fe 0x8141038203060e 0x130424d8483057a)) (q (w 0x15441b0801b07fe 0x1034348406583b2 0x4442a484370e0a 0x56c00e4073860e) (w 0x126c1a6807300ca 0x1841ff84c10992 0x36c27e84e70a32 0x7d400d80df01c2))) (q (q (w 0x15441b0809b020e 0x16408885490056 0x76401480e50a9a 0xb5c1858540803b) (w 0x36401d85190496 0xbfc18a824f09ce 0x132c101864d0632 0x6c0ec83ff057a)) (q (w 0x92a030c3610176 0xb5c01d85410616 0xc54101824f09ce 0x1934346831905fe) (w 0x76426084cb0936 0x2a439a40658036 0xc541cc839d0916 0xd8400d82e5067a))))))) (q (q (q (q (q (q (w 0x37431583b280e7 0x46424884fd088a 0xb94039831505d2 0x14ec05d801b00ca) (w 0xd840ec85450a62 0x814120406580c2 0x126c222868d075a 0x694312848b0922)) (q (w 0x139c27e82590c76 0x19428c80d901ae 0x150c03081150aa6 0x41c0fa801b003a) (w 0x14ec04d80bb0212 0xac2a883610a62 0x153402c81110a92 0x14fc0ec802901ca))) (q (q (w 0xb200dc1d901ca 0xd0421b867f081a 0x77c36f80bb0d12 0x75c00d81a703ea) (w 0x6c0d38248803b 0xe7c046401d803a 0x7d400d8689003a 0x6e0eb81a70052)) (q (w 0xf6200ec11d0e3d 0x3b2014c1d7034e 0xd9c202402b823a 0x1b940c5869e805b) (w 0x1a2202cc0fb038a 0x75c0d3801b003a 0x15dc014805905b2 0x69c0eb801b0d12)))) (q (q (q (w 0x176408780e8803b 0x16600e80298a46 0x193c0ec874d0039 0x740b0815d0e4e) (w 0x6e33581d90036 0x85a00ec06d042d 0xe541d44061802e 0x1c3c25840658722)) (q (w 0x1ce0ae8161020a 0x66204bc70f08b5 0x11aa04dc10f00de 0x6a04ec6050006) (w 0x1c042eb401b80b2 0x66202cc5f70bca 0x5a40ef40a9835a 0x6c0de855a81cb))) (q (q (w 0x156a078c1690c16 0x5a430581158036 0x5340d6819a8233 0x4640dd87230212) (w 0x3c60b481ab01e2 0x466133826301c5 0x1c8a028c03b00a1 0x42408dc1bd0376)) (q (w 0x4de0b481ab029a 0x6b408d81090331 0x3c40b481ab026e 0x6c087855a81e3) (w 0x8fc1c7413981e2 0x1042ad415b8776 0x5a40c3c1510036 0xb22078c13901e2))))) (q (q (q (q (w 0x4e620484050512 0xabc0e0818986e6 0x6f434e817d0302 0x1c20e7c0f10d12) (w 0x77c20481d180ee 0x2640ed82c683af 0x75c0b881bd0133 0x6740cd80150d66)) (q (w 0x6ec0788689039e 0x85a0e7c0f10d12 0x1c920ebc68f03b6 0x14742c0857d010a) (w 0x76c2c6858f0afe 0x66c00a81d683c7 0x3c4344817d033a 0x7d6078843a83cb))) (q (q (w 0x3c40b681710131 0xc0eb409983ca 0x78e38881e28403 0x1c64153833309f9) (w 0x150c1b4854f0d46 0x78c2a985510a32 0x149c34481d70216 0x1a8c048871883c7)) (q (w 0x154428c85430a9e 0x78c10040918aa6 0x73c0788689037a 0x2ec04c81ab03ca) (w 0x3c434481c103ea 0x1b6c15186f283c7 0x13f429f82db0d46 0x15442a085190a9e)))) (q (q (q (w 0xdd410581db0aa6 0x1b1c1d0851506be 0x70436e80db039e 0x2640d581bd0402) (w 0x3c434481e303ca 0xda418f869483eb 0x6f410081f50d92 0x794078868903c6)) (q (w 0x2640ef80990356 0x7d60ed872683c7 0xb1a100c09903bd 0x3c434481bd03ea) (w 0x48407641f583ca 0x3e420c84b70407 0x120c2b8822c840f 0x76c1ee842709a6))) (q (q (w 0x43419f421585b6 0x1c0c0bcc36902f2 0x164428e82150b1a 0x8560ed858f0afe) (w 0x12da0bcc18102f1 0x14fa113c0f90242 0x66c0bb83c504ea 0x1a8c21384d3098e)) (q (w 0x14642a082db0a9e 0x8540bc82270aa6 0x7d40e08477040e 0x73c078868903c6) (w 0x266100809903ca 0x1a2404c841f0ded 0x15b4212409981e2 0x75a078c3990662)))))) (q (q (q (q (q (w 0x2541d941798226 0x180c1ee8606812b 0xf7438441cf8c0a 0x73c001846b0baa) (w 0xd0c00180ee839f 0x75e0be82ae81df 0x18420f1c44b0789 0x2920f2c61507ba)) (q (w 0x13841d741f5810a 0x80619883610786 0x5ac103c1bb0e4d 0x14e410ac1df02de) (w 0x14dc0238214844f 0xcd427385390036 0x4440bc403d807a 0x14fc14f85510e82))) (q (q (w 0x5f40c085470842 0x6740cf801b0a6e 0x150c27e83ab003a 0x2ec11384e6803b) (w 0x6c29b8719066e 0x31410a84e6808f 0x19a0bcc5390176 0x21c0048001089a)) (q (w 0x10cc14a82c1004e 0x122c241847905ba 0x9fc2a74001862a 0x14ec000826f04ea) (w 0x14fc00d85370a62 0x618a848d09aa 0x5e400082390a81 0x6c29b803d0a96)))) (q (q (q (w 0x44c3a0400189fa 0x154410b806d033e 0x153c0bc83150762 0x74000818102fa) (w 0x6c29b84210756 0x627e85430a8e 0x14e2004c635042d 0x6000854d0132)) (q (w 0x7635f81310d85 0x1a1a004c00909f9 0x14640048027837e 0x600d85370002) (w 0x2600d80270a6d 0x9e0b5816f03ad 0x9dc23c82050531 0xbcc13983df0916))) (q (q (w 0xa842198047062a 0x2441b7853f0a92 0x7c0cf812700be 0x6f40eb81170216) (w 0x14ec2a38421004e 0x153c04c854d0a62 0x30c00d85370302 0x600085430a32)) (q (w 0x1b6c21386f10aa1 0x111426a83b306be 0x55c12c8491091a 0x146400084e7066a) (w 0x153429a85430012 0x6042a786870132 0x66a000c01b0a6e 0x6ec0de80030216))))) (q (q (q (q (w 0x85c2a3801b0a6e 0x634382170002 0x672004c017033d 0x7e0c08369002a) (w 0x5408581d70339 0xc5c24986c2804f 0xa140a9403d84b2 0x19e0eb819a808f)) (q (w 0x1a1a023c129008d 0x1a1a043c09902be 0x24600d8537037a 0x11e00d8537008e) (w 0xcc41c284a50b95 0x49e1518700822f 0x1022008c0110201 0x91a080c21b0432))) (q (q (w 0x70429c41318412 0xfc20afc01b0a6e 0x66a0b5c18102fa 0xe6c0b580ff004e) (w 0x85c00f84050512 0x57c00d85370a8e 0x9a404c868682f3 0xada102c10f0226)) (q (w 0xb9400042098886 0x146410482a90a86 0x4940ef80ed037e 0x87c34380470e4e) (w 0x5f40cf806d003e 0x14dc20082050336 0x21c13e40018036 0x5f4000866d0296)))) (q (q (q (w 0x14dc00882050336 0x10040af85530036 0x610b8179043e 0x7e10b80110d55) (w 0xe640788145022d 0xcec07680650a96 0x4842a483690a9e 0x14dc07d80f90dd2)) (q (w 0x14d40af85530036 0x101c1ed80990a9a 0x7c343840906be 0x7c04840018002) (w 0x1a1c00d8537040e 0x85a000c001003e 0x1b6a023c19d002a 0x21e13a82db0ade))) (q (q (w 0x85a023c0470335 0x159c2a040918216 0x1b6c17282db0a86 0xcbc1e184c709a6) (w 0x1a1c04c8551070e 0x42a786a30aa6 0x1841ae41178a32 0xf0c3488549033e)) (q (w 0xe6421284d3098e 0x24408b854b041e 0x154c351854d03ae 0x1b8c04c81bf037a) (w 0x6042a7801f0d0e 0x14dc2a3804702ee 0x3c2000c0010036 0x11a00fc3dd06c2)))))))) (q (q (q (q (q (q (q (w 0x6c29b80010362 0x18618084b68003 0x75a048c1110335 0x6b402340f1837a) (w 0x6000801b0a6e 0x75a023c479024d 0x45e0ce819f021a 0x51616184e9084d)) (q (w 0xdcc0afc70b0811 0xc9c09180a082f3 0x77a050c0df03be 0x18cc1e1412381be) (w 0x143400184fe840b 0x17fc0018488840f 0x85600d85748413 0xabc10bc0030c95))) (q (q (w 0x4141fa85790433 0x89e0e381cb0437 0xdcc0b887070771 0xc2b24227844e) (w 0x11a406280068453 0x138a11cc003045f 0x166211fc0c50186 0x18e281853700c6)) (q (w 0x116a114c5ef0451 0x1c72120c5fd0006 0x5c4124c01b038e 0x99e00d859a84a7) (w 0x70e0cd81c30339 0x992139c1db0001 0x9960f681eb03e6 0x101a13bc0c30e31)))) (q (q (q (w 0x12140a2427d8566 0x34352414589aa 0x1e60c8807b00f2 0x1d0213fc30f086d) (w 0x1c5a141c269031e 0x1e40cc42858212 0x1b8203cc18b01f6 0x1b5a14ac36702d2)) (q (w 0x54a14cc005021e 0x78c36d40418082 0x18520f1c3dd04ea 0xec419a429b84b2) (w 0xa8428242a985ca 0xace1878686855b 0x7f40ff82fb0ccd 0xa4402e41fd886a))) (q (q (w 0x13e416a84f280bb 0xb8c16f847083ff 0xaf608687168523 0x202160c1d70dc1) (w 0x48438b40818046 0x47e08f819e858b 0x1192164c00308d1 0xb542f442d78006)) (q (w 0x47c03f42d98c1e 0xb7e0a083b8823f 0xb8e05e80c109c9 0x5d210cc1050431) (w 0x139a07fc0fb01fe 0x8a20bac2e307fa 0x26404642e38376 0xba6187827285cf))))) (q (q (q (q (w 0xb9a178c30f0dc5 0xbc618782f104e6 0xc2b142b38566 0x2fc05e84fa85f3) (w 0x13f40618518817b 0x180416b40bd817a 0xb5e2f382f8817f 0x1392153c2a70b55)) (q (w 0x8fe11f84fb018e 0x14b2153c2a70a05 0x57a17cc61705ca 0x3ec08e812506d2) (w 0x184c18d860c85f7 0x14cc370430189ee 0xc6e2bc82ae862f 0x17aa18ec0d90d51))) (q (q (w 0xb540ff82d903de 0xba421b42d98842 0xb7e0b682de863f 0xc540ff82d90535) (w 0x71401b41ff8632 0x6c2d54037863a 0xaf607d82bc8537 0x10dc0d8c1b10339)) (q (w 0x1a740de82c085b3 0xc760de81168583 0xde40fb821f0c59 0x87e370817d02be) (w 0x434190c0ed086d 0x60a196c0fb0647 0x60c370432f838e 0xfb438b81210667)))) (q (q (q (w 0x166a19cc409080e 0xba411b433d8e7a 0x5c41b584b68683 0xb141df434581f2) (w 0xb060c482c0858b 0xd360e281c90431 0xd9c016819302bd 0xd3634e834c86a3)) (q (w 0x11aa1b5c2e90929 0x12cc1a6436f853e 0xdd60e2815f01ae 0xde634e87410e2d) (w 0xd8412c81570765 0xdfe39081de86f7 0xcca1c0c1c507ee 0x6c27643858316))) (q (q (w 0xe3e00d85a2870f 0x103a1c8c3990a5d 0x55c37f439385d2 0xe760b782c8872b) (w 0xd5a1cfc0dd09ed 0xbd21d0c10d024a 0x117c234848905ca 0xb2217ac5d508ca)) (q (w 0x6f41ce42c98a56 0xe7629581df0376 0xb432f83e7056d 0x1cea1d1c4950ba2) (w 0x1bc3a543a5838a 0x10ca1d3c17f033a 0xa4c13783cf0c6e 0x5041ed83bb04ba)))))) (q (q (q (q (q (w 0xb7c0b6835f07f2 0xbf41d3805b0e3a 0x188c247861f074a 0x16642d580c705aa) (w 0x165c2d684ed0b36 0xae400d85a10a06 0x105c1a283a3051a 0x12541398311086e)) (q (w 0x6c38e405b85d2 0x77c0e4817102db 0x3d212ec0c9038a 0x1cc417040f580de) (w 0x10dc20b80f5033e 0x1a1400d871d0b2e 0xba412e869f02fe 0x16e02d82730286))) (q (q (w 0x3d60e281c90ea1 0x84c26b838906a9 0xb414482b70202 0x7a43a542138ba2) (w 0xa261ee871884bb 0x147c2d485ab054e 0x8fc109801b0b5a 0x9cc1db831101ea)) (q (w 0xba402d832d086e 0x84e00d83a481eb 0x1744016865f0d05 0xd7c0748356805b) (w 0x188c247861f07f2 0x16ac15382e507ba 0x165c2d6851f0b52 0x8fc016801b0a06)))) (q (q (q (w 0xcb407a820f0426 0x9cc1748311076e 0x5c419940e980b6 0x3d606481c503be) (w 0x3d434f86ad0709 0x3a402d82730286 0x3a61e683a080b7 0x169c0ab82e50079)) (q (w 0x16b427685a50a3e 0x31c0f7403d8036 0x140c2d685a50b4e 0x7841b583870036) (w 0x3240ef83f7024a 0x50c02d82730622 0x8fc1b5803c81eb 0xe0201ec05b01ea))) (q (q (w 0x16c13981430192 0xaa42d540f5807a 0xecc1af81390036 0x55c19a8491088a) (w 0x16a42d382e504b2 0x6c2d684ed0a3e 0x13e41ca861483c3 0xf407a81e083df)) (q (w 0x33c0f7403d80b6 0x44c2ec405b8c2a 0x1bc01940cf8e96 0x34407ac1150067) (w 0xf61748273007a 0x7861a6811d03bd 0x47e03f811f0045 0xad40ef81e10cb1))))) (q (q (q (q (w 0x5fc0f881f3023e 0x6740cf80110e96 0x47e066806b016e 0x7c40f982b500f5) (w 0x443a58183031a 0xdd403580b7033a 0x1e432c407b819a 0x33408f807b03be)) (q (w 0x1ac05b803900d6 0xba4188803d019a 0xf34009403984e6 0x19740164013886e) (w 0x11f42b1402d8582 0xf602f845f095e 0x334016828d00de 0x10dc20f80c90a4e))) (q (q (w 0xba401c86c90176 0xb613981430622 0x1d5a02ec19500b9 0x7e409e407b80d6) (w 0x25e2fe8096823f 0xa52034c1f100d1 0x89c0c4413d86e6 0x6360d586968313)) (q (w 0xa0a0cac69d0e81 0x6c02941e18d3a 0x1a60fc806880a7 0x17520f7c3510581) (w 0x11a4003846b01ce 0xfc31f400788be 0x6c418f40e78372 0x1c62016c039005a)))) (q (q (q (w 0xa7c19b84f50472 0x2740e782c90ac2 0x6ec0b881730ae6 0x7bc0de81df037e) (w 0xb40a182e90d92 0xa8401e402d8072 0x5c6037807b0c42 0x73c16483990d61)) (q (w 0x5ce10480bf0ae6 0x7920d8c06f01d5 0xc0421384290722 0x1adc09680e683cb) (w 0x123426a81e481cf 0x149c146831500b6 0x3ec101412d8622 0x2ec0968139043e))) (q (q (w 0x1b2406680d10192 0x50c1748273005a 0xe418f841f083a 0x3b4086817283df) (w 0x135420e81bd0376 0x2ec1468315091a 0x107c29386c9019a 0x5c2086c3110192)) (q (w 0x107c29380bb0156 0xba401c86c90192 0xc74139831f0622 0xb4066810d041a) (w 0x9cc01c831f05d2 0x672086c1ef0622 0xc7c08680a7036e 0xf2086c03904e6))))))) (q (q (q (q (q (w 0x174a01ec06b051a 0x33c002817185ea 0x7fc24684d5025a 0xc440168273051a) (w 0xb40f2805a800b 0x33c008817080b7 0x7fc24684d500b6 0x2dc1888527005a)) (q (w 0x170a02dc27305d2 0x1fc005846b053e 0x1ac05b805b053a 0x43413982e9000a) (w 0x23c07380b4800b 0x8bc005828a80b7 0x1411f806b016e 0xba40a181bf00b6))) (q (q (w 0x16086803904e6 0x77c1fb81bb0055 0x4e437381de8057 0xe40a1802b000a) (w 0x2ca002c10d005a 0xf60198311007a 0x11ac2e1872508bd 0xcc01e80830cea)) (q (w 0x1ec061846880ff 0x15ba03dc0330166 0x170c22f82f504ea 0x1ec041867508d6) (w 0x6fc02d852700fe 0xf202dc0330622 0x6d40df807b0a4e 0xf6188805b083e)))) (q (q (q (w 0x87c02dc105019d 0xf40ef81bb05f6 0xba40a18005037a 0x434016803904e6) (w 0x1601c82e90cba 0x3c0d8863f0371 0x23c35b80b50166 0xba43648004805b)) (q (w 0x107c01640058072 0xe61a08004805b 0x1c2416482cb0e39 0x1c8201ec2d70ac2) (w 0xd8437f407b81fe 0x16ac276815700ff 0x6c15e85a70b46 0xdec27640b7807a))) (q (q (w 0x11142d385a30b56 0x30e18a84910036 0x14a073c67f016d 0x122c23c8483098e) (w 0x140c2cd833d0c46 0x168c2d485590b56 0x6c2d285990b2a 0x83c25a8311051a)) (q (w 0xbbc21882f680a7 0x1adc25284c70ad6 0x3fe2d183310822 0x12ec14b8055078d) (w 0xd7c25483ff0cd2 0xe5c1de84590706 0xb14148822504de 0x93c12a82cf059a))))) (q (q (q (w 0x130418a831905a6 0x13b419880ff0916 0x16a42cf85ab0a3e 0x16942cc85950b46) (w 0x104410784b501fa 0x39c0ee80530036 0x33414681c70396 0x9cc06480d10622)) (q (w 0xba400280390176 0x14c33f803c80a7 0x32405d803905d2 0xc4413980cd051a) (w 0x14e00281cb038e 0x14e02983930009 0x19940c186fb01e5 0x2dc061841105a6))) (q (q (w 0x15607d80f9057a 0x9cc02980a70aa9 0x71c01e40538072 0x33414680c90176) (w 0x72c01c82730622 0xba433f8053000a 0x5bc01e4053800a 0x77c0e68039016e)) (w 0x1402981cb038e 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1294366),(1,1026919682631073927),(2,138551417905199),(3,623996742129574537949113753688),(4,13356023943),(8,1171591),(9,8966158073394569011335),(13,59),(14,4612194984015327526960),(15,37783396492999086157127718),(16,574464631013412292564383563910),(19,1026923530921762951),(20,1433759),(21,621519048588654035989112815760),(22,999919526350160031),(25,999887088877969543),(27,7121199909009043366022),(28,106115422232623),(30,5030636817228221215733917644349472),(32,96218677297287),(33,1121530463741403303),(34,67103057725954977309114512),(35,124826055505240290765250582),(38,1121530463741403286),(40,7674638264414590042248),(41,9150675037783438663727),(42,189339732067391346391964006344971894109339141211021344),(43,9150666051479267508390),(44,103372086810108639601950742),(45,1040430481513185439),(46,16442949781),(48,5111781311226231937892171847663784),(49,837756402310529047),(50,76171551088751611135492266),(51,1026923530921771174),(52,8892344075503443116185),(57,8412584591307564245134),(60,815239503753166992),(61,73148867361607294802796688),(63,299615645461932316529529192465),(64,534850549461091679044518412422),(67,37783396492986990186438682),(68,1013416029702013078),(70,9298240000218438680622),(72,15503605935),(74,911191879182468212013639901232),(75,8486371567602402451558),(76,16174817438),(77,97868280225927),(78,1116991675178483832),(79,1013416029702004872),(80,8302034751046783672473),(84,102815814172822),(94,711654513232846881),(95,1080962878159519856),(97,41210936217145906895905965894866952224),(103,15503736991),(105,123706736386193),(114,132504104591520),(116,9261360026717252886697),(117,13020520582),(118,138004951105702),(119,124806650757288),(120,1026926830463377576),(121,13020504198),(122,999901382596354193),(123,13020602502),(128,16711819465),(130,107214464712872),(138,1523846),(139,1040456870798917782),(140,8892271984371414827160),(141,8412584595155787833512),(143,9298244509318174744777),(145,123708011577497),(147,103367622207080622914215958),(151,128655344107691),(152,936859786657513607),(154,1053944579131490446),(155,1085473625619161258),(158,9187564044323611099313),(162,1032517559593652392871454269466),(172,15503581334),(173,75566756119536571266760847),(175,1135044011537268916),(181,1135041810500378803),(182,102266662387880),(185,517271073432330506543137326257404762095713),(186,711654512695975969),(188,9298280542513910939817),(189,8486398587000606474374),(194,34760233285634986286137366),(195,102266393976998),(196,1121529364297031849),(198,9150670557827942449320),(202,76171514204273412018700455),(212,128104850071694),(213,16175112368),(225,1589426),(231,76171477310752275358351477),(232,977369640429871238),(233,1053964373226758286),(235,1026923531391565992),(240,76171514204273412018692263),(241,37783396492987540211163186),(250,86441553553999633582309390),(254,9335083948771970334876),(256,2454458798891753094050231674617904),(258,4612208499213330038834),(259,810742502202212376),(260,1053941280395296874),(261,1013422079767593006),(263,16242262243),(264,106114617516192),(265,106115355705501),(266,12483674158),(267,8412589094907258699944),(268,125356406571176),(269,136901278662824),(270,14161338519),(271,623997044361407791257663946920),(275,139104932995265),(276,1008905284121591904),(277,1876102),(278,12765709898993713274909),(280,128657491853515),(281,8634076145473738555534),(282,1080992019110232231),(283,16980361403),(285,8892366582504718852230),(286,9298249016216605442267),(287,702645114417979425),(288,1035926881885814886),(290,1013420980121624721),(292,1139516821080473768),(297,9335137974922585186476),(302,1663110),(303,1026944424327389378),(306,1135044561695826115),(307,14631256154),(308,1121530463741853863),(309,1117015863091470423),(310,1080987070167130256),(312,284755528844466903997535723546),(313,1294383),(315,4612208489316382646297),(316,14631469267),(317,75566792949966077096001738),(318,136905574064281),(319,2048159),(320,14631510227),(322,1089973376486072489),(323,68917073748282960992862402),(324,37783396492990288788455453),(326,136354475475033),(327,126457260597382),(332,11812593799),(333,16644522104),(338,9224430485583491883162),(340,37783396492999085485432849),(341,594279228055562781601308024976),(342,864774697849135191),(343,1026919683100868776),(345,15034212526),(350,133056410632361),(355,810743601982406702),(356,810742502202245148),(360,133605831098555),(363,981883686357368922),(364,14899699862),(366,29319808829438021958082586),(369,8265010642565842927712),(371,9298167925580695322670),(372,1826863),(373,8633913992795529773222),(376,123160269168814),(377,4612172460519363706909),(380,9298275991627162722397),(381,1135044007845830825),(383,12987016787981636993041),(385,13490249862),(386,1482902),(393,39881343103327921030960129112242593942),(395,801736402459148440),(397,810746350761476216),(400,133055806603430),(401,1089998118316310697),(402,1878069772211347548),(407,1139543759585231027),(409,8929260061856380600488),(410,12987016787981905403921),(412,76473745659171570814763182),(413,16242229475),(415,15705358563),(420,1135009372222832796),(423,15532703509397612847192),(429,127558852591791),(433,34760011924706101771681818),(434,106114684543121),(436,16308986022),(439,1116966381377232983),(444,76171514204273412018749620),(446,1117024664621220008),(447,8929093428670167851168),(455,15436562534),(461,1135041812513890484),(462,7121285473553605599260),(463,9150454343808974782480),(466,869296993939464250),(475,15503450247),(507,8855306445777454497936),(517,623997044361407791259610415304),(544,15089887040847405711394),(546,3481969),(551,3547417),(553,3121439),(554,3547423),(557,15436136550),(558,1040456871201611951),(559,16241442930),(560,309521583996834513706558095408),(561,202868284883052),(562,16107225200),(563,87971601760391),(565,16644096120),(566,9150598492535645274264),(568,15052993570294320398402),(570,14899962043),(572,3383639),(577,3383643),(580,15704572010),(586,16309379294),(591,136904298733721),(599,10671546454),(601,128106058031264),(603,9298244509318241452204),(605,3449203),(610,207266331394156),(615,95668183162926),(616,16309272795),(618,3416445),(632,16980533470),(643,1126033510056149146),(659,1135030266030686301),(660,76170628670473784838586524),(685,12483346490),(686,12886204567),(688,98967590600790),(689,14630830170),(690,15033483360),(692,1085491220154384544),(697,1135006073687965820),(700,1876088),(737,1097814),(738,16712106073),(758,9261310487122358526118),(773,96768768532615),(780,1026940026280878283),(782,3383583),(783,3449209),(787,13872496542763753201752),(791,123709353738286),(792,16308986006),(794,11745304711),(796,137454793089219),(799,13020586118),(800,1013416029701980302),(802,127558852821167),(803,10537107514),(804,123155973857376),(806,3514721),(807,1482918),(808,132504104542368),(811,1572998),(813,9298028310144358809756),(814,15772401851),(818,1126021967399051459),(823,2892119),(825,869292040633401390),(827,9298028306845622304814),(828,96768768688287),(829,1058448728581857446),(830,96217939001494),(832,2048225),(835,12886327454),(836,12483674270),(837,15503745190),(839,11678040110),(845,106114617516174),(846,2040037),(851,1035949973643051142),(853,96218677100679),(854,138550948733084),(855,37783101309056312685559840),(858,11745468558),(861,1359923),(862,10671480878),(863,1711436585461702748),(864,12886204559),(868,16309272763),(869,999904681064087702),(872,1013431976714641568),(874,106114214789265),(875,106664440488102),(876,133602676687006),(877,1711436585998639196),(878,123706736386201),(880,126455783997608),(884,136904701575337),(887,1126034063570387125),(890,1013431976244936864),(896,12618090910408166268950),(900,1089970077414260850),(902,869297544098021422),(905,68915929924028158407221423),(906,16712007861),(907,133053390684326),(908,4612208489316382670877),(909,1053944579198673062),(910,837768498281513018),(913,8412526042313250930856),(916,7084391996402578055336),(917,97868280176775),(918,12886335631),(921,12886335655),(924,1013397337601654926),(929,13577348635934797389872),(932,127006613569711),(937,9150422813659485626426),(940,1117024664621293736),(943,97868280217752),(944,9150670554525783662760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1238586,get4 s1238586 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1238586 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa3403580930165 0xe41748311007a 0x1413981cd00a6 0x1bc33280f2807b) (w 0xaf4061805505a6 0x73401c82e902de 0x104402981df04e6 0xe40b68005007a)) (q (w 0xf600281cb038e 0xa74146806b0625 0xcbc0cc405583be 0x5bc08e823f00d6) (w 0xf40b681df039a 0xc440e381cb00aa 0x14c002827305d2 0x140a01ec1430072))) (q (q (w 0x77a049c4ed018e 0x14c01e81cb04a6 0xada01ec039000a 0xce408583eb0606) (w 0x3ec15e871704d2 0x14e11380cd0622 0x14c19981cb00b5 0x9cc0028039007a)) (q (w 0xf600281c70286 0x1c5c08e805b0665 0xf40ef81c70396 0x1413981430072) (w 0xe600282e909e2 0x167201ec0d50c91 0xf416c40538036 0xe406a80530072)))) (q (q (q (w 0xfe41a583c0807b 0xd8c243861f0976 0x9ca02dc2750586 0x7ac1e8403d807a) (w 0x17c23385648167 0x189c260847900b2 0x2de008856480b3 0x17e4016805500b1)) (q (w 0x17ec1ee80530bea 0x33a02ac5f90bee 0xf402a85f10b8e 0xb8a02ac0390286) (w 0xe40298651037a 0x10da02ac03d00aa 0x1bd415d40598056 0x50c02c40c38656))) (q (q (w 0x11c2cd4059807a 0x1b6c00d84d30a06 0xaec0f980f2808f 0xfda063c3270da2) (w 0x16401e81df00f6 0x1d4c2cc40598286 0x2d4041808680f7 0xb5c2b080c3009e)) (q (w 0xe743848573013a 0x77c0df81bb0a52 0xf401686d5037a 0x77a027c05500b2) (w 0x1ac04f87390096 0x166c16d851e8097 0x12c02780f4816b 0x13e01e805500b2))))) (q (q (q (q (w 0xb0c02f80830111 0x134c23c8483024e 0x158416d82750db6 0x15cc103809d05ae) (w 0x6fc0dd82c90e12 0x2c025802280b3 0x1ac034809f0e72 0xb402c400b8ca2)) (q (w 0x8e0058651037a 0x77c09d865102d9 0x44320402d807a 0x98c061405980de) (w 0xb40e2852900d3 0xf402780230016 0xbb42b4402d80aa 0x30c0f880f6813f))) (q (q (w 0x4ec04f81d504c6 0xb400581df00b2 0xf402a804f0046 0x7140e4809c8047) (w 0x6f40dd809c805b 0x6f40dd8708809f 0xca430c827a80ab 0x8c139409f850e)) (q (w 0x6ec17d82288047 0x77c01c80530276 0x85a067c03d0046 0x6ec17d81050636) (w 0x34609d869d07ea 0x39e07d812502bd 0x75438b8003006d 0xde24f83168007)))) (q (q (q (w 0xd4c01b825d0489 0x193c37084050226 0xfdc001818b0326 0x4ec34e8143019e) (w 0xf40ef80e701a2 0x4f420240038046 0xcca01bc18b0326 0xc01b815f06ce)) (q (w 0x8c0ef80d101ce 0xdfa001c03d0286 0xf400181c70382 0x71c0e081cb02da) (w 0xb4c06340038006 0x135434486bf00b2 0x16941cc8743095a 0x5541c7801b0b5a))) (q (q (w 0x1b24029803d0536 0x8e01c81430006 0x66c01180e9086d 0x169a011c003023a) (w 0xaac13940378036 0x1b5402980370046 0xc364803d0072 0x93c06140238286)) (q (w 0x16b405a8529003a 0x740258272803b 0x1c742d281c509a2 0x1b2409d8155007a) (w 0xf41fb801b0006 0x50c364802300a6 0x1b2401b80390006 0x77c00184950006)))))) (q (q (q (q (q (w 0x2c1394023807a 0x5fc370811f00d2 0x16740ef813b0e3a 0x194436484950072) (w 0x50c0018023007a 0xe00184f10036 0x80400b83590b0d 0x1b7406a817700e2)) (q (w 0xf741cc819b033e 0x162c046858f0b12 0x19dc08e81250b1a 0x83c07d815502c2) (w 0x23408483208017 0x812011c00301f6 0xe6419881070d76 0x16442c3801f07ba))) (q (q (w 0x16342c5858f0b12 0x52c0088070806f 0x4240cd819f035a 0x36c06a81d5006e) (w 0x3e407d80230246 0x3ec19180030016 0x11ac14f80068017 0x189a011c5650b86)) (q (w 0x2140434037898a 0x58432e8214807b 0x11a025c00b0006 0x1674031859b05aa) (w 0x6c2cc86470b52 0x35c064823d0536 0x4240a6812b03aa 0xcec07c80fb011a)))) (q (q (q (w 0x147401e857e808f 0x19ea01ec58d0b22 0x8f401e40698212 0x1a42c7857d0a6a) (w 0x11c06d80d503aa 0x3e407d80030676 0xaf2023c04b0016 0x2e00580470cba)) (q (w 0x1672023c11100ad 0x169c2d184ed00fe 0xa7c2ce404b8036 0x8f42cd40698b32) (w 0x189c26084790e02 0x168c03182a307ba 0x16642d685a90b4e 0x1fe19d85ab0a06))) (q (q (w 0x167427682a90a3d 0x6c2d685a90b4e 0x30e1cc82f2810f 0x73c2b9829f0e31) (w 0x6f411482c90ac2 0x30a063c1bf0376 0x169c2ce851f053e 0x6c2d285990b5a)) (q (w 0x31c10980bb0187 0xe7c13540cf8176 0x137432682f3066a 0x2ec17c852d0852) (w 0xe6401686170bf2 0x178430b86130c1a 0xa7c144402d819e 0x16b42d4859d0a3e))))) (q (q (q (q (w 0x31e00d80c70b32 0x10740de812b00c9 0x31e05d80c6819f 0x32403fc01b00fd) (w 0x33c14d80c701ae 0x3b2016c33b005a 0x31e08884370c9e 0x2c001808d005a)) (q (w 0x187c3138240805b 0xe64151842509b2 0x73c2b980bf040e 0x6ec0de82090ac2) (w 0x1d4c1ee80368193 0x16a42d385a30732 0x6c2d285990b5a 0x13c14d40378192))) (q (q (w 0x33c1634037806e 0xdc03f81bb037a 0x1c3410a40378676 0x444345874880ff) (w 0x35401b807f01cf 0x2c0ee802d01be 0xf7413b400b8006 0x16442c085010a3a)) (q (w 0x2ac054402d8b1a 0x46c084869b029a 0x163a054c1dd0356 0x1c40cc402d805a) (w 0x1a6c0a68035035a 0x6ac071811b0212 0xc146802d0152 0xb60df81dd0016)))) (q (q (q (w 0x6b40cc860b0045 0x6ac08d8109029a 0x77406e80cd05ce 0x2c001802d037e) (w 0xb6030818c8047 0xc10a838b0475 0x26c00182150cf2 0xd2201ac003042a)) (q (w 0xe2c35340618282 0x43c071803b029e 0x62c016803500c2 0x7740c6814103aa) (w 0x8c3568003042a 0x98401040358016 0x56c1c58243076a 0x534008812f02f6))) (q (q (w 0x1c8c084869b01da 0xd406c81c50392 0x31c19d81dd0356 0x2c0018023042a) (w 0x1e00385648043 0x1a01ac1510022 0x1592003c035021e 0x61c08785c306de)) (q (w 0x8406e80d7000e 0xc0ee8023042a 0x1c06a8098800f 0x32402740078016) (w 0xd3a005c161019e 0x73c04b84d9053e 0x2fc1148173013a 0x5840dd80cf0ce6))))))) (q (q (q (q (q (q (w 0x23419d81df037a 0x12cc02b4021834e 0x1a2c21b820f0bda 0x82011c65d0222) (w 0x2340038023037e 0x21c14d40218006 0xd0c22e403582ce 0x77a01dc161008e)) (q (w 0x7140b64035806a 0x5740b0803500af 0xc046802103be 0xc942614021800e) (w 0xa8c368862705a6 0x161c280820b07ba 0x162c2c785910afa 0x8423680030b1a))) (q (q (w 0x2e19d800b000e 0x8c10584750a51 0x1c001846d0016 0x27c01e400b8042) (w 0xaac01582b10a6a 0x18bc03f86d50142 0xc2bd85850b1e 0x1d0a015c0070042)) (q (w 0x33c104839908c6 0x2fc0aa833b012e 0x8c09d81bb02c2 0xac0b0804f039e) (w 0x4ec0dd86730cee 0x69c00380030016 0x2e00381df037e 0x135422280950db5)))) (q (q (q (w 0xd8431384c30992 0x169c2d1875307ba 0x6c2cc85ad0b52 0x85401d81550042) (w 0x8e00380030016 0x8c01b805908d5 0x85401d81610042 0x452010c0030016)) (q (w 0x59c0ea807900da 0x5740b0805702ba 0x84001800b042a 0x2e00381df000e) (w 0x8632880e500fd 0x1e00180070016 0xeb2005c17f0ebd 0x1d423083990092))) (q (q (w 0x125422784450b4a 0xd841ff84cd0992 0x140c03184ed0ea6 0x16642d685a70b46) (w 0x1b5a011c01b0b56 0x7140e4871d0212 0xae00d85970186 0x1ad42cd803103e9)) (q (w 0x11c201ac61d09a2 0x189c12b825107c2 0xd425584c1075a 0x16542cf81330882) (w 0x12542d283990ab2 0x2c0ea403586c2 0x13b40d181a5006a 0x147c00080630046))))) (q (q (q (q (w 0xac06d80d501c2 0x169c2d1850300f6 0x2ec00d85ab0b5a 0x1b2410a849503ba) (w 0x16aa005c0070006 0x35c06f801b0186 0x1c36484950016 0x8540ee80e70176)) (q (w 0x2e00380030d92 0x13442cd82d50d5d 0x72011c4950b4a 0x16940ef815509a2) (w 0x5841d2401d892a 0x6c2d381df003a 0x24c0b381de803b 0x85400e859d0046))) (q (q (w 0x1ec2d385ad0016 0xc00386c90036 0xec088871a803b 0xa040fb80808047) (w 0x1cac1eb84d104f2 0x5840c9817f0322 0x5740b681df02ce 0xcfc00e81df02c2)) (q (w 0x85424a800b0046 0x2e00380030d92 0x5a435687610059 0xb409082ea803b) (w 0x72400e4023896e 0x1b2410a81690046 0x1c00584950006 0x182c00981a0803b)))) (q (q (q (w 0x3ac0b4811102a2 0x5a4088814d0d16 0xc00e86c9042a 0x812003c0070016) (w 0xa12005c3dd0662 0x8dc003401381f6 0x740018214803b 0x72c00982488007)) (q (w 0xe001801d000e 0xa00ec0690b55 0x12a001c00709e2 0xbfa003c15502ce) (w 0xc32b40238182 0xb620c85068057 0x8c201ac1090299 0x64126824b04b6))) (q (q (w 0x54a01bc1b70342 0xee0cb863f001e 0x2ca01ec00f0d55 0x32c290404983da) (w 0x66c01380708097 0x62434e81d7033a 0x7040684027837a 0xd741c6820e80af)) (q (w 0x8840124059848e 0x5240a38058804b 0x1f402e840680b3 0x342d88271053a) (w 0x1b0405c80830cae 0x360358521033e 0x2ec062803309dd 0x17639986868067)))))) (q (q (q (q (q (w 0x13bc14b866f0045 0x58c13a82a10b76 0x16f4394850502ca 0x5f401d86350dae) (w 0x164c2d7863f0302 0x16c434385390036 0x67c2d9819b00be 0x8e18585b500ba)) (q (w 0x8a01dc03d00e1 0x8cc1264023860e 0x424020865680bb 0x1cb434340618d0e) (w 0x1914004828e80d3 0x1a40d481d300ba 0xafc030812b041e 0x1a1c08483690046))) (q (q (w 0x10da004c01b0b26 0x6c2c9841f0046 0x19a004c0090b66 0x16dc08780410252) (w 0x6c2c986870012 0xb6c02540098cae 0x107415240238b6a 0x8e16a80228083)) (q (w 0x1b2a025c55d0011 0x12c004808f061a 0x1862d9801b0b26 0x22033c29f05b9) (w 0x12c365406984fe 0x16a03ac009061e 0x8c2dc85050546 0x1b0423383b70e72)))) (q (q (q (w 0xf7403a80830cae 0x164c03484130b82 0x24030804b0036 0x22c03385208047) (w 0x119c05c80bb0106 0x12c00d8593007e 0xac004830f00c2 0xfd418780230b6a)) (q (w 0x8e03082750012 0xba402586cb0011 0x34156402b8aee 0x1484019800d84e2) (w 0xac04186570116 0x6c2c9857705d2 0xae2da80610012 0xc3c23380bb0019))) (q (q (w 0x20c32b808b0a42 0x12c004801b0b26 0xac33e85b500c2 0x8c2df804b0012) (w 0x6600c805c801b 0xafc21b865d006d 0xc2405c865700c2 0x2400d85930096)) (q (w 0x2600486c1001a 0x16f400d86310b25 0x262d8804b0012 0x1bba006c07302a1) (w 0x1192011c4350326 0xce0cf802b821e 0x44410e833f05a1 0x119201bc12b06d2))))) (q (q (q (q (w 0x16ea019c033001e 0x5440cd817d0e26 0xac01985cf0c02 0xce0c980428057) (w 0x1c201fc0d103bd 0x76c046404b84fa 0x7cc31f405b8002 0x1ba41bb81c10816)) (q (w 0x102400781810312 0x1840de82ae80c3 0x3c2030c69d02fa 0x12c02d40678d3a) (w 0x6240be81c10736 0x604007806100ce 0x12c0e882108097 0x195c007806100ce))) (q (q (w 0x5ac2e28184801f 0x10dc23a84130ac6 0x60422f805f02ee 0x116c198863f03e6) (w 0x117c31f81970d16 0x12e25780b10302 0x2c4025865d0911 0x127c004400f801e)) (q (w 0x22025c2b300e2 0x65c0be804b001a 0x932006c00f0456 0x3c31f81e903ce) (w 0xc24159400d801a 0x18fc0f481e7049a 0x32007c00d001e 0xf2006c00f0052)))) (q (q (q (w 0x9ca007c00d035a 0x23201ec00d00de 0xf434380270382 0x1b4183800f0302) (w 0x11d4007c00d00de 0x4432e805c804f 0x34013800f002e 0x67c08b81e0801b)) (q (w 0x5f40c082af02f2 0x149c0f1400f801a 0x17ec18685d70bca 0x6b409b82b2804f) (w 0x8241cc800a807b 0xc6c02380650bfa 0xabc2b9870901de 0xd2005c177086a))) (q (q (w 0x604015800b02c2 0x9c139400b82fa 0x23400285f90bee 0x6b40df803d0016) (w 0x7040de818102ee 0xfd42bc800e800b 0x160de81c1000a 0xacc0dd81090431)) (q (w 0x2e002819b037a 0x1400585c90385 0x1e00e8006800b 0x53436b8639025d) (w 0x2e21a81610212 0x2c10c830b03f9 0x140e581cd038e 0x4c02486d6804f)))))))) (q (q (q (q (q (q (w 0x71c10c81610212 0xd1c21a81cb085e 0x9e0028027006b 0x16ac18781d90aa1) (w 0x59c1b2403d800a 0x6740358174808f 0x77c32d81670316 0x11c05e40498176)) (q (w 0x84c023c049047e 0x12610a80bb0422 0x42400982650dad 0x4e0b6843502c2) (w 0x1410a8027038a 0x16a413a85988097 0x147c116826f0046 0x122c24180130096))) (q (q (w 0x6c2d682d5062a 0x1410a80270092 0x4c18785368027 0x6c00e80050036) (w 0x1400e4013800a 0x29401886b4803b 0x8e04280a300c6 0x8c31a863f0289)) (q (w 0x21411682750b52 0x165c21a81c90a3e 0x166424b8455091a 0x7418a848b0906) (w 0x12400985ad05aa 0x760028215004e 0x5740ef80af0d69 0x4c00e85370047)))) (q (q (q (w 0x4e00d8005042a 0x99a00ec1c9008d 0x50c00980050616 0x88c02884ec804f) (w 0x193411a83350202 0x109c14e84dd0812 0x10c2d383db0e32 0x16b428f809905ca)) (q (w 0x1d2436b813f003a 0x9c0e581c90046 0x574002801b0b2e 0x46200ec00500a6) (w 0x5a41dd8077015a 0x50c13484070042 0x12600280528047 0xf40b4801b000d))) (q (q (w 0x9c0244007800a 0x8c1da8050804f 0x38c0fd802f04d2 0xdc403b8025056e) (w 0x9c38a8269080e 0xc1405680fb003a 0x64c32781c50532 0x18d407b402383ba)) (q (w 0x9601181110d16 0xbe1be87590261 0xdb415b826d00b1 0xd741c6802f080e) (w 0x4400b813506b6 0x3ec00280710076 0x2440bf818f02d2 0x59c18280ad004a))))) (q (q (q (q (w 0x8c088868b0e92 0x11741348006802f 0x77c023864f0326 0x5c0e381c50042) (w 0x1240a180050206 0x1c00e821a800f 0x4c18582d6802f 0x1c1088143002e)) (q (w 0x1c2009c049003a 0xa640cf80b101ae 0x1a6c005803503aa 0x9c00b81610212) (w 0x1400e80070026 0x2e2005c2f1000f 0x4e18786bd099e 0x68200bc27f0001))) (q (q (w 0x5c20e81b70032 0x23c267868f0d7a 0x4187801b0aea 0x156a009c0010026) (w 0x4600d8011035e 0x4432081af0b39 0x156a008c01b033a 0x1bc05381df00ae)) (q (w 0x46001801b0022 0x159200bc1c1007d 0x1bc2ad801701aa 0x2da00cc0030036) (w 0x4400c80b90112 0x4c0048039061e 0xa400040118002 0x76c34740018022)))) (q (q (q (w 0x10da008c0150002 0x44009c681000e 0x1fa00ac009036a 0x57c0ca81210222) (w 0x6e421a81bb0006 0x76c0e08015005a 0x405180090132 0x7c0274015832e)) (q (w 0x15cc12080550412 0x4240208037032a 0x6ec008802b0222 0x2640e081b3037a) (w 0x41c00080a30012 0x2a008c015032e 0x240068003060e 0x2c008819a8017))) (q (q (w 0x1b5c32787128017 0x6c2d085970336 0x28c004800b0d12 0x264019400d8002) (w 0x4634480090006 0x21421184530149 0x16942cd80b50732 0x1ad424a84170062)) (q (w 0x16b41bc851f0176 0x5740e581c903be 0x10c1ed80110e3a 0x10dc00681110212) (w 0x2642d3805f0006 0x2400586890036 0x1a006c0010146 0x2c344800d060e)))))) (q (q (q (w 0x2e00080a30012 0x104c11b8681000d 0x6740c78194800f 0xc0268159033e) (w 0x1c00984350832 0x28c004800b0132 0xc1c00240078002 0x360048003000b)) (q (w 0xb9a002c0050011 0xd4c0af4011846e 0x10dc2098045043e 0x704007401581f2) (w 0x18bc069825f002a 0x1b640be80050022 0x3400b819f033a 0x76c00385850af6))) (q (w 0x28c004800b0132 0x72c1bc40058002 0x63c08483c90e3a 0x1340ac819f033a) (w 0x1a2400984350006 0x2404c800b000a 0xd80010146 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1238586 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R Z1745 u66 66) 98),Z3111,Z4146⟩,⟨(R Z617 u92 92),(R u98 Z2145 98),Z3722,(R Z617 u92 92)⟩,⟨(R u82 Z912 82),Z2380,Z3922,(R u82 Z912 82)⟩,⟨(R u91 Z1274 91),Z2710,Z4025,(R u91 Z1274 91)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1840 98),Z3177,(R Z189 u66 66)⟩,⟨(R u94 Z716 94),Z2230,Z3791,(R u94 Z716 94)⟩,⟨(R u82 Z1000 82),Z2476,(R Z3946 u32 32),(R u82 Z1000 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2782,Z4058,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u103 Z345 103),(R u103 Z1995 103),Z3328,(R u103 Z345 103)⟩,⟨Z786,(R (R Z2297 u47 47) u61 61),Z3858,Z786⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 (R u18 Z2560 18) 34),Z3971,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1530 94),(R (R Z2933 u59 59) u61 61),(R Z4078 u32 32),(R u94 Z1530 94)⟩⟩,⟨⟨Z516,(R u103 Z2043 103),Z3553,Z516⟩,⟨Z823,Z2343,Z3881,Z823⟩,⟨Z1213,Z2652,(R Z3996 u107 107),Z1213⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2977,(R Z4122 u107 107),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u103 Z1779 103),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4157⟩,⟨Z628,(R u98 Z2157 98),Z3756,Z628⟩,⟨(R u91 Z948 91),(R u127 Z2418 127),(R Z3929 u107 107),(R u91 Z948 91)⟩,⟨(R u18 Z1303 18),Z2731,Z4029,(R u18 Z1303 18)⟩⟩,⟨⟨Z249,Z1872,(R (R (R Z3201 u30 30) u61 61) u64 64),Z249⟩,⟨Z752,Z2261,Z3805,Z752⟩,⟨Z1051,(R Z2485 u128 128),Z3952,Z1051⟩,⟨(R u31 Z1458 31),Z2805,Z4062,(R u31 Z1458 31)⟩⟩,⟨⟨Z372,(R (R u103 Z2008 103) u119 119),Z3339,Z372⟩,⟨Z806,Z2323,Z3862,Z806⟩,⟨Z1158,(R u98 (R u82 Z2587 82) 98),Z3975,Z1158⟩,⟨(R u94 Z1540 94),Z2945,Z4090,(R u94 Z1540 94)⟩⟩,⟨⟨Z543,Z2051,Z3613,Z543⟩,⟨(R u82 (R u65 Z859 65) 82),Z2356,Z3899,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,Z2679,Z4006,Z1217⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2995,Z4128,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1826 98),(R u127 Z3153 127),Z4162⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z2163 98),Z3761,(R (R Z665 u69 69) u73 73)⟩,⟨(R u91 Z961 91),Z2435,Z3935,(R u91 Z961 91)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R Z2748 u119 119),Z4033,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z300,(R Z1903 u69 69),(R u94 Z3223 94),Z300⟩,⟨Z768,Z2267,Z3829,Z768⟩,⟨(R Z1075 u69 69),Z2499,Z3961,(R Z1075 u69 69)⟩,⟨(R u94 Z1480 94),(R (R Z2883 u55 55) u64 64),(R (R Z4068 u32 32) u107 107),(R u94 Z1480 94)⟩⟩,⟨⟨Z402,Z2027,Z3458,Z402⟩,⟨Z811,Z2328,Z3868,Z811⟩,⟨(R (R Z1180 u95 95) u119 119),Z2624,Z3979,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u94 Z1549 94),(R Z2959 u123 123),Z4098,(R u94 Z1549 94)⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z2065,Z3641,(R (R Z560 u73 73) u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2363,Z3905,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1226,Z2690,Z4014,Z1226⟩,⟨(R u98 Z1730 98),Z3016,Z4135,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1836 98),(R u127 Z3163 127),(R u65 Z130 65)⟩,⟨(R Z694 u30 30),(R (R Z2195 u47 47) u59 59),Z3765,(R Z694 u30 30)⟩,⟨(R u18 Z981 18),(R (R Z2460 u47 47) u64 64),Z3940,(R u18 Z981 18)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),Z2755,(R Z4054 u107 107),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨(R u103 Z335 103),(R u98 Z1942 98),Z3317,(R u103 Z335 103)⟩,⟨(R Z776 u95 95),(R Z2272 u107 107),Z3835,(R Z776 u95 95)⟩,⟨(R u82 Z1109 82),Z2537,(R Z3966 u32 32),(R u82 Z1109 82)⟩,⟨(R Z1499 u95 95),(R (R Z2907 u119 119) u128 128),(R Z4073 u32 32),(R Z1499 u95 95)⟩⟩,⟨⟨Z471,Z2031,Z3491,Z471⟩,⟨Z817,Z2337,Z3876,Z817⟩,⟨Z1198,(R Z2644 u123 123),Z3985,Z1198⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z2964 u123 123),(R Z4117 u107 107),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z2112 u73 73) u107 107),Z3716,(R Z612 u92 92)⟩,⟨(R u82 Z906 82),Z2370,Z3917,(R u82 Z906 82)⟩,⟨(R Z1256 u27 27),Z2696,Z4020,(R Z1256 u27 27)⟩,⟨(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4139,(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1746,(R (R Z3118 u123 123) u128 128),Z4148⟩,⟨Z618,(R u98 Z2148 98),Z3733,Z618⟩,⟨(R u82 Z914 82),Z2381,Z3924,(R u82 Z914 82)⟩,⟨(R Z1286 u73 73),(R (R Z2721 u55 55) u61 61),Z4026,(R Z1286 u73 73)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),(R (R Z3198 u61 61) u64 64),(R Z190 u66 66)⟩,⟨Z724,Z2233,Z3792,Z724⟩,⟨(R u82 Z1008 82),Z2479,Z3948,(R u82 Z1008 82)⟩,⟨Z1410,Z2783,Z4059,Z1410⟩⟩,⟨⟨(R u103 Z346 103),(R (R u103 Z2005 103) u119 119),Z3333,(R u103 Z346 103)⟩,⟨Z790,(R (R Z2299 u47 47) u61 61),Z3859,Z790⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),Z3972,Z1129⟩,⟨(R u94 Z1536 94),(R (R Z2934 u59 59) u61 61),(R Z4082 u107 107),(R u94 Z1536 94)⟩⟩,⟨⟨Z519,(R u103 Z2045 103),Z3560,Z519⟩,⟨Z825,Z2344,Z3895,Z825⟩,⟨Z1214,Z2664,Z3998,Z1214⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2978,(R Z4123 u107 107),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u103 Z1791 103),(R (R Z3123 u92 92) u128 128),Z4159⟩,⟨Z647,(R u98 Z2158 98),Z3758,Z647⟩,⟨(R u91 Z951 91),(R u127 (R u103 Z2422 103) 127),Z3931,(R u91 Z951 91)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2736,Z4030,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z261,(R Z1875 u39 39),(R u94 Z3210 94),Z261⟩,⟨Z755,Z2262,Z3826,Z755⟩,⟨Z1064,(R Z2486 u128 128),Z3954,Z1064⟩,⟨(R (R Z1472 u30 30) u61 61),Z2859,Z4063,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨Z385,(R (R u103 Z2009 103) u119 119),Z3341,Z385⟩,⟨Z807,Z2324,Z3863,Z807⟩,⟨(R Z1176 u95 95),Z2597,Z3976,(R Z1176 u95 95)⟩,⟨(R u94 Z1541 94),Z2948,Z4092,(R u94 Z1541 94)⟩⟩,⟨⟨(R u91 Z544 91),Z2054,Z3620,(R u91 Z544 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2357,Z3900,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1222,Z2680,Z4008,Z1222⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3003,Z4129,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1827 98),(R u127 Z3154 127),Z4163⟩,⟨(R (R Z669 u69 69) u73 73),Z2166,Z3762,(R (R Z669 u69 69) u73 73)⟩,⟨(R u91 Z963 91),(R (R Z2456 u47 47) u64 64),Z3937,(R u91 Z963 91)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z2749 u119 119),(R Z4050 u32 32),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z331,(R u98 Z1932 98),(R Z3224 u128 128),Z331⟩,⟨(R Z773 u95 95),Z2268,Z3830,(R Z773 u95 95)⟩,⟨Z1076,Z2511,Z3962,Z1076⟩,⟨(R u94 Z1481 94),(R (R Z2884 u55 55) u64 64),(R Z4069 u32 32),(R u94 Z1481 94)⟩⟩,⟨⟨(R u1 Z417 1),Z2028,Z3460,(R u1 Z417 1)⟩,⟨Z812,Z2329,Z3873,Z812⟩,⟨(R (R Z1181 u95 95) u119 119),Z2630,Z3980,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u94 Z1550 94),(R Z2960 u123 123),Z4100,(R u94 Z1550 94)⟩⟩,⟨⟨Z568,Z2067,Z3661,Z568⟩,⟨(R u82 Z901 82),Z2367,Z3908,(R u82 Z901 82)⟩,⟨Z1228,Z2691,Z4016,Z1228⟩,⟨(R u98 Z1732 98),Z3017,Z4136,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1837 98),(R u127 Z3164 127),Z139⟩,⟨(R Z695 u30 30),(R (R Z2196 u47 47) u59 59),Z3784,(R Z695 u30 30)⟩,⟨Z995,(R Z2461 u64 64),Z3942,Z995⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2767,Z4055,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u103 Z336 103),(R u98 Z1943 98),Z3319,(R u103 Z336 103)⟩,⟨Z777,(R Z2273 u107 107),Z3837,Z777⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2538,Z3967,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u94 Z1527 94),(R (R Z2909 u119 119) u128 128),(R Z4075 u32 32),(R u94 Z1527 94)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u103 Z2039 103),Z3495,(R (R Z506 u66 66) u73 73)⟩,⟨Z819,Z2339,Z3877,Z819⟩,⟨Z1201,(R (R Z2645 u119 119) u123 123),Z3986,Z1201⟩,⟨(R u63 (R u31 Z1573 31) 63),Z2965,(R Z4118 u107 107),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z2114 u73 73) u107 107),Z3718,(R Z614 u92 92)⟩,⟨(R u82 Z907 82),Z2377,Z3918,(R u82 Z907 82)⟩,⟨(R Z1259 u27 27),Z2697,Z4021,(R Z1259 u27 27)⟩,⟨(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),Z4140,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1754,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4150⟩,⟨Z622,(R u98 Z2151 98),Z3735,Z622⟩,⟨(R u82 (R Z916 u66 66) 82),(R u127 Z2411 127),(R Z3925 u32 32),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1290 18),(R (R Z2722 u55 55) u61 61),Z4027,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1852,(R (R (R Z3199 u30 30) u61 61) u64 64),(R Z191 u66 66)⟩,⟨(R Z746 u47 47),Z2240,Z3801,(R Z746 u47 47)⟩,⟨(R u82 Z1009 82),(R Z2482 u128 128),(R Z3950 u107 107),(R u82 Z1009 82)⟩,⟨Z1414,Z2794,Z4060,Z1414⟩⟩,⟨⟨(R Z347 u69 69),(R u103 Z2006 103),Z3335,(R Z347 u69 69)⟩,⟨Z792,(R (R Z2300 u47 47) u61 61),Z3860,Z792⟩,⟨(R u31 Z1140 31),(R u98 (R u82 Z2583 82) 98),Z3973,(R u31 Z1140 31)⟩,⟨(R u94 Z1538 94),(R (R Z2935 u59 59) u61 61),Z4084,(R u94 Z1538 94)⟩⟩,⟨⟨Z521,(R u103 Z2046 103),Z3561,Z521⟩,⟨(R u18 (R u1 Z838 1) 18),Z2345,Z3896,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1215,Z2665,Z4000,Z1215⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2992,Z4124,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1796 u107 107),(R u127 Z3151 127),Z4160⟩,⟨Z648,(R u98 Z2160 98),Z3759,Z648⟩,⟨(R u91 Z952 91),(R u127 Z2424 127),Z3933,(R u91 Z952 91)⟩,⟨(R u82 Z1322 82),Z2745,Z4031,(R u82 Z1322 82)⟩⟩,⟨⟨Z262,(R u103 Z1880 103),(R u94 Z3212 94),Z262⟩,⟨Z757,Z2265,Z3827,Z757⟩,⟨(R Z1072 u69 69),(R Z2487 u128 128),Z3959,(R Z1072 u69 69)⟩,⟨(R u94 Z1478 94),(R (R Z2880 u55 55) u64 64),Z4064,(R u94 Z1478 94)⟩⟩,⟨⟨Z388,(R (R u103 Z2010 103) u119 119),Z3424,Z388⟩,⟨Z809,Z2325,Z3864,Z809⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z3977,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u94 Z1542 94),Z2956,Z4094,(R u94 Z1542 94)⟩⟩,⟨⟨(R u91 Z546 91),Z2063,Z3632,(R u91 Z546 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2359,Z3902,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,Z2681,Z4010,Z1223⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3004,Z4132,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1828 98),(R u127 Z3161 127),Z4164⟩,⟨Z671,(R (R Z2191 u47 47) u59 59),Z3763,Z671⟩,⟨Z966,(R (R Z2458 u47 47) u64 64),Z3938,Z966⟩,⟨(R u82 Z1334 82),(R Z2752 u119 119),Z4051,(R u82 Z1334 82)⟩⟩,⟨⟨Z332,(R u98 Z1936 98),(R u127 Z3255 127),Z332⟩,⟨(R Z774 u95 95),(R Z2270 u107 107),Z3831,(R Z774 u95 95)⟩,⟨(R u82 Z1103 82),Z2513,Z3963,(R u82 Z1103 82)⟩,⟨(R u94 Z1483 94),Z2897,(R Z4070 u32 32),(R u94 Z1483 94)⟩⟩,⟨⟨(R u1 Z420 1),Z2029,Z3467,(R u1 Z420 1)⟩,⟨Z813,Z2332,Z3874,Z813⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z3981,Z1182⟩,⟨(R u94 Z1551 94),(R Z2961 u123 123),Z4102,(R u94 Z1551 94)⟩⟩,⟨⟨Z590,Z2076,Z3665,Z590⟩,⟨(R u82 Z902 82),Z2368,Z3911,(R u82 Z902 82)⟩,⟨Z1231,Z2692,Z4018,Z1231⟩,⟨(R u98 Z1735 98),Z3071,Z4137,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z1838 98),(R u127 Z3165 127),Z158⟩,⟨(R Z697 u30 30),Z2223,Z3786,(R Z697 u30 30)⟩,⟨(R u82 Z997 82),Z2468,Z3943,(R u82 Z997 82)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2768,Z4056,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z343,(R u98 Z1948 98),Z3325,Z343⟩,⟨Z781,(R Z2274 u107 107),Z3840,Z781⟩,⟨(R u82 Z1115 82),Z2539,Z3968,(R u82 Z1115 82)⟩,⟨(R u94 Z1528 94),(R (R Z2910 u119 119) u128 128),(R Z4076 u32 32),(R u94 Z1528 94)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u103 Z2040 103),Z3496,(R (R Z510 u66 66) u73 73)⟩,⟨Z820,Z2341,Z3878,Z820⟩,⟨Z1210,(R (R Z2646 u119 119) u123 123),(R Z3988 u32 32),Z1210⟩,⟨(R u94 Z1646 94),Z2966,(R Z4119 u107 107),(R u94 Z1646 94)⟩⟩,⟨⟨(R Z615 u92 92),Z2117,Z3719,(R Z615 u92 92)⟩,⟨(R u82 Z909 82),Z2378,Z3919,(R u82 Z909 82)⟩,⟨(R u91 Z1262 91),Z2699,(R Z4023 u107 107),(R u91 Z1262 91)⟩,⟨(R u98 Z1740 98),(R (R Z3094 u59 59) u64 64),Z4142,(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1766,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4152⟩,⟨Z625,(R u98 Z2154 98),Z3737,Z625⟩,⟨Z917,(R u127 (R u103 Z2416 103) 127),Z3927,Z917⟩,⟨(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),Z4028,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1860,(R (R (R Z3200 u30 30) u61 61) u64 64),(R u1 Z212 1)⟩,⟨Z751,Z2242,Z3803,Z751⟩,⟨(R Z1021 u92 92),(R Z2484 u128 128),Z3951,(R Z1021 u92 92)⟩,⟨Z1447,Z2804,Z4061,Z1447⟩⟩,⟨⟨Z369,(R (R u103 Z2007 103) u119 119),Z3337,Z369⟩,⟨Z795,(R (R Z2302 u47 47) u61 61),Z3861,Z795⟩,⟨Z1156,(R u98 (R u82 Z2586 82) 98),Z3974,Z1156⟩,⟨(R u94 Z1539 94),(R (R Z2938 u59 59) u61 61),Z4086,(R u94 Z1539 94)⟩⟩,⟨⟨(R Z533 u27 27),(R u103 Z2047 103),Z3596,(R Z533 u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2348,Z3897,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1216,Z2678,Z4004,Z1216⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2994,Z4126,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1810 34),(R u127 Z3152 127),Z4161⟩,⟨Z660,(R u98 Z2161 98),Z3760,Z660⟩,⟨(R u91 Z960 91),(R u127 (R u103 Z2428 103) 127),Z3934,(R u91 Z960 91)⟩,⟨(R u82 Z1323 82),(R Z2747 u119 119),Z4032,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u103 Z1892 103),(R u94 Z3221 94),(R (R Z298 u66 66) u69 69)⟩,⟨Z759,Z2266,Z3828,Z759⟩,⟨(R Z1074 u69 69),Z2488,Z3960,(R Z1074 u69 69)⟩,⟨(R u94 Z1479 94),(R (R Z2881 u55 55) u64 64),(R Z4066 u32 32),(R u94 Z1479 94)⟩⟩,⟨⟨Z389,Z2011,Z3439,Z389⟩,⟨Z810,Z2326,Z3866,Z810⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z3978,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u94 Z1548 94),Z2957,Z4096,(R u94 Z1548 94)⟩⟩,⟨⟨(R u91 Z555 91),Z2064,Z3639,(R u91 Z555 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2361,(R Z3903 u32 32),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1225,Z2682,Z4012,Z1225⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3007,Z4134,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1829 98),(R u127 Z3162 127),Z4167⟩,⟨(R Z692 u30 30),(R (R Z2193 u47 47) u59 59),Z3764,(R Z692 u30 30)⟩,⟨Z970,(R (R Z2459 u47 47) u64 64),Z3939,Z970⟩,⟨(R u91 Z1381 91),Z2753,Z4052,(R u91 Z1381 91)⟩⟩,⟨⟨Z334,(R u98 Z1937 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z334⟩,⟨(R Z775 u95 95),(R Z2271 u107 107),Z3833,(R Z775 u95 95)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2525,Z3965,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1492,(R (R Z2906 u119 119) u128 128),(R Z4072 u32 32),Z1492⟩⟩,⟨⟨Z460,Z2030,Z3488,Z460⟩,⟨Z815,Z2333,Z3875,Z815⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),Z3982,Z1192⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z2962 u123 123),(R Z4115 u107 107),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z598,Z2077,Z3670,Z598⟩,⟨(R u82 Z903 82),Z2369,Z3916,(R u82 Z903 82)⟩,⟨Z1235,Z2693,(R Z4019 u32 32),Z1235⟩,⟨(R u98 Z1736 98),Z3086,Z4138,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨Z173,(R u98 Z1839 98),(R u127 Z3166 127),Z173⟩,⟨(R u94 Z703 94),Z2229,Z3789,(R u94 Z703 94)⟩,⟨(R u82 Z999 82),Z2470,Z3945,(R u82 Z999 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2781,Z4057,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u103 Z344 103),(R u103 Z1988 103),Z3327,(R u103 Z344 103)⟩,⟨Z784,Z2276,Z3854,Z784⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 (R u18 Z2551 18) 34),(R Z3970 u107 107),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u94 Z1529 94),(R Z2911 u128 128),(R Z4077 u32 32),(R u94 Z1529 94)⟩⟩,⟨⟨Z512,(R u103 Z2042 103),Z3512,Z512⟩,⟨Z822,Z2342,Z3879,Z822⟩,⟨Z1212,Z2647,Z3992,Z1212⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z2972,(R Z4121 u107 107),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R u34 Z2126 34),Z3721,(R Z616 u92 92)⟩,⟨(R u82 Z910 82),Z2379,Z3921,(R u82 Z910 82)⟩,⟨(R u91 Z1265 91),Z2706,Z4024,(R u91 Z1265 91)⟩,⟨(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4144,(R u98 Z1742 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
