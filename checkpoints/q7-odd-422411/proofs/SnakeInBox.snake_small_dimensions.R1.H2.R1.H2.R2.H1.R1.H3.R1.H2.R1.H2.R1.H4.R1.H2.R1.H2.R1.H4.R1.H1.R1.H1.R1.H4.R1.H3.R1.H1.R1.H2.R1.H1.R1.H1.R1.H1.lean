import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2014478 : Store4 := (node (node (node (node (node (lf 90119) (lf 12416622741) (lf 958549) (lf 90119)) (node (lf 14161240211) (lf 14228750536) (lf 3350935) (lf 14161240211)) (node (lf 8043618172539877081226) (lf 114912791199944) (lf 85772107743256) (lf 8043618172539877081226)) (node (lf 11342766217) (lf 6241869853) (lf 11342766217) (lf 11342766217))) (node (node (lf 40133852274697) (lf 3825655849) (lf 3187075) (lf 40133852274697)) (node (lf 30238247673863) (lf 5436416071) (lf 3359067) (lf 30238247673863)) (node (lf 86441664369572614550765582) (lf 6241820755) (lf 1277980) (lf 86441664369572614550765582)) (node (lf 12684992683) (lf 6375989279) (lf 12684992683) (lf 12684992683))) (node (node (lf 13624369291) (lf 103366643761306) (lf 3490073) (lf 13624369291)) (node (lf 972878684850651272) (lf 1486230763086635018) (lf 3375473) (lf 972878684850651272)) (node (lf 10805829785) (lf 12617996333166656798742) (lf 113262180548666) (lf 10805829785)) (node (lf 3288719401) (lf 127558852821158) (lf 3288719401) (lf 3288719401))) (node (node (lf 82209907429036952849072136) (lf 4228341807) (lf 3359023) (lf 82209907429036952849072136)) (node (lf 102815008792731) (lf 12322848423588720623686) (lf 3383707) (lf 102815008792731)) (node (lf 10847144912192706764806) (lf 1794139) (lf 133056342933606) (lf 10847144912192706764806)) (node (lf 100617462112403) (lf 202317388120144) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1204363) (lf 34638441930803) (lf 206715971502168) (lf 1204363)) (node (lf 46731190542357) (lf 118211393167559) (lf 3260741) (lf 46731190542357)) (node (lf 85837127663781805736230924) (lf 63227623530515) (lf 113259898847256) (lf 85837127663781805736230924)) (node (lf 15637881001) (lf 121510733455517) (lf 15637881001) (lf 15637881001))) (node (node (lf 110511187435657) (lf 101717107974297) (lf 3293443) (lf 110511187435657)) (node (lf 47832447049751) (lf 7047028745) (lf 3318163) (lf 47832447049751)) (node (lf 1302682) (lf 14564368595) (lf 102265185058846) (lf 1302682)) (node (lf 15906218125) (lf 1585318751787155488) (lf 15906218125) (lf 15906218125))) (node (node (lf 95118293049483) (lf 4094124061) (lf 3522845) (lf 95118293049483)) (node (lf 50029859676187) (lf 120410416439435) (lf 3359091) (lf 50029859676187)) (node (lf 10805813393) (lf 1777753) (lf 1523770) (lf 10805813393)) (node (lf 11879702697) (lf 1908841) (lf 11879702697) (lf 11879702697))) (node (node (lf 936845489248239752) (lf 4228243487) (lf 3162419) (lf 936845489248239752)) (node (lf 102814874558603) (lf 13960339658) (lf 3506559) (lf 102814874558603)) (node (lf 127005875314855) (lf 12765570287955624935450) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816619585683) (lf 1990771) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 7852630109) (lf 1543626759)) (node (lf 117108525703317) (lf 127008023109831) (lf 3162443) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 133605361361107) (lf 1245208) (lf 8117414157133615939732)) (node (lf 1342097980676988938) (lf 121510666272924) (lf 1342097980676988938) (lf 1342097980676988938))) (node (node (lf 1006739467) (lf 12416622745) (lf 3482023) (lf 1006739467)) (node (lf 84628054252200188107210760) (lf 13490512009) (lf 3473761) (lf 84628054252200188107210760)) (node (lf 2214846481) (lf 14832836821) (lf 1294366) (lf 2214846481)) (node (lf 11142112670088899674126) (lf 1982691) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 43431850270727) (lf 12685107373) (lf 3490079) (lf 43431850270727)) (node (lf 32437673615379) (lf 7315529805) (lf 3424633) (lf 32437673615379)) (node (lf 1417385) (lf 5973401625) (lf 126457662455886) (lf 1417385)) (node (lf 797232803100295312) (lf 860201) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 1543675923) (lf 1515697) (lf 3506487) (lf 1543675923)) (node (lf 120407194820755) (lf 5436465225) (lf 86871082516496) (lf 120407194820755)) (node (lf 127005875298439) (lf 120960977617098) (lf 127005875298439) (lf 127005875298439)) (node (lf 837769598330101906) (lf 133605898215603) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 13355786375) (lf 12282380454) (lf 208914457788476) (lf 13355786375)) (node (lf 30238247673875) (lf 963883583378350214) (lf 3359063) (lf 30238247673875)) (node (lf 1302559) (lf 133605361344659) (lf 113260167282716) (lf 1302559)) (node (lf 102816082649227) (lf 778271) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 10403029131) (lf 11584834533905444192282) (lf 3522833) (lf 10403029131)) (node (lf 119309428007049) (lf 14564270217) (lf 3162467) (lf 119309428007049)) (node (lf 2214797329) (lf 1761367) (lf 117659958689846) (lf 2214797329)) (node (lf 11812593834) (lf 1612345848116068390) (lf 11812593834) (lf 11812593834))) (node (node (lf 43432789794827) (lf 12685058205) (lf 3309861) (lf 43432789794827)) (node (lf 50031738740763) (lf 14832771277) (lf 3375485) (lf 50031738740763)) (node (lf 1368103) (lf 119311441764505) (lf 126458467762266) (lf 1368103)) (node (lf 32439284424723) (lf 892973) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 5570453523) (lf 178126521466952) (lf 3359035) (lf 5570453523)) (node (lf 120409073868947) (lf 663625) (lf 119856431841296) (lf 120409073868947)) (node (lf 3825606697) (lf 1810525) (lf 3825606697) (lf 3825606697)) (node (lf 12416622771) (lf 133605831098546) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 141838208024582) (lf 16443187381) (lf 958517) (lf 141838208024582)) (node (lf 14161436819) (lf 1630279) (lf 3547567) (lf 14161436819)) (node (lf 33537051025429) (lf 114912656949392) (lf 86871619387416) (lf 33537051025429)) (node (lf 15637749927) (lf 761941) (lf 15637749927) (lf 15637749927))) (node (node (lf 84122371432583) (lf 3825655833) (lf 3195139) (lf 84122371432583)) (node (lf 47832447000599) (lf 5973286983) (lf 3391835) (lf 47832447000599)) (node (lf 86441664369572064459407374) (lf 7852433491) (lf 133051376877596) (lf 86441664369572064459407374)) (node (lf 11611234445) (lf 1585318752055656528) (lf 11611234445) (lf 11611234445))) (node (node (lf 13624500363) (lf 102816283967642) (lf 3522841) (lf 13624500363)) (node (lf 972878685320454280) (lf 120410416455883) (lf 3457393) (lf 972878685320454280)) (node (lf 10805829777) (lf 14497276114) (lf 117660227125306) (lf 10805829777)) (node (lf 3288719377) (lf 1044962122311188646) (lf 3288719377) (lf 3288719377))) (node (node (lf 97316510998665) (lf 4228341791) (lf 3457327) (lf 97316510998665)) (node (lf 120407194837147) (lf 12322848423588720623630) (lf 3408255) (lf 120407194837147)) (node (lf 100617059377319) (lf 51133398212635) (lf 1982578) (lf 100617059377319)) (node (lf 133602945179827) (lf 202317388120112) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 11437260579666835947542) (lf 206715971502136) (lf 9799024774)) (node (lf 10182981059645553156114) (lf 127007486189767) (lf 3293509) (lf 10182981059645553156114)) (node (lf 103914386137229) (lf 63228026216531) (lf 117657945423896) (lf 103914386137229)) (node (lf 1400875) (lf 121510733389981) (lf 1400875) (lf 1400875))) (node (node (lf 900812294115631238) (lf 12416639145) (lf 3326211) (lf 900812294115631238)) (node (lf 1253401) (lf 14027399367) (lf 3375457) (lf 1253401)) (node (lf 1318945) (lf 14832804051) (lf 113260301500446) (lf 1318945)) (node (lf 8707709976289488486540) (lf 23757373539) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 4094074909) (lf 3359007) (lf 95118293082253)) (node (lf 50029725442067) (lf 113263389532298) (lf 3391859) (lf 50029725442067)) (node (lf 10805780625) (lf 5973401685) (lf 133053390143546) (lf 10805780625)) (node (lf 11879702673) (lf 860263) (lf 11879702673) (lf 11879702673))) (node (node (lf 936845490254913676) (lf 1548473) (lf 3359031) (lf 936845490254913676)) (node (lf 120407060603019) (lf 13960339654) (lf 3539327) (lf 120407060603019)) (node (lf 100617059360903) (lf 121510733439131) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 1666395641519816786) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 7852499005) (lf 2617368583)) (node (lf 954862087250813074) (lf 118211393151111) (lf 3359055) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 133605361377491) (lf 133051108442136) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 778331) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 1812062219) (lf 12416524441) (lf 3514795) (lf 1812062219)) (node (lf 84628054252200188107194376) (lf 14564335817) (lf 3490145) (lf 84628054252200188107194376)) (node (lf 18143888220177) (lf 16443449557) (lf 100067235512366) (lf 18143888220177)) (node (lf 11142112670088899641358) (lf 1892455) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 25840603766799) (lf 12685107357) (lf 3522847) (lf 25840603766799)) (node (lf 50029859659795) (lf 5436448781) (lf 3449251) (lf 50029859659795)) (node (lf 1482921) (lf 729173) (lf 1687630) (lf 1482921)) (node (lf 1466419) (lf 7047028777) (lf 1466419) (lf 1466419))) (node (node (lf 1812111379) (lf 1515681) (lf 3522871) (lf 1812111379)) (node (lf 102815008776331) (lf 663631) (lf 102264245534736) (lf 102815008776331)) (node (lf 1035923583082487942) (lf 120960977617050) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089971177462849682) (lf 134156727894226) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 778303) (lf 13356032135)) (node (lf 17044108140551) (lf 1035941177416278150) (lf 3424599) (lf 17044108140551)) (node (lf 17044242358287) (lf 981902380739747986) (lf 117658213859356) (lf 17044242358287)) (node (lf 95669055742090) (lf 6376087639) (lf 95669055742090) (lf 95669055742090))) (node (node (lf 11476770955) (lf 102816351084699) (lf 3178773) (lf 11476770955)) (node (lf 828750302635262088) (lf 1663051) (lf 3309923) (lf 828750302635262088)) (node (lf 88521357631633) (lf 12617996333166656897094) (lf 119858981978166) (lf 88521357631633)) (node (lf 11812593830) (lf 128108608643271) (lf 11812593830) (lf 11812593830))) (node (node (lf 25840603750407) (lf 12684992669) (lf 3326245) (lf 25840603750407)) (node (lf 85232590957988797898440714) (lf 14832738445) (lf 3391869) (lf 85232590957988797898440714)) (node (lf 30239724216359) (lf 119311441666201) (lf 1785946) (lf 30239724216359)) (node (lf 63225878470707) (lf 1941708) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10403094675) (lf 1679561) (lf 3391803) (lf 10403094675)) (node (lf 120409073868939) (lf 663569) (lf 126453501706256) (lf 120409073868939)) (node (lf 7046832169) (lf 6241869909) (lf 7046832169) (lf 7046832169)) (node (lf 12685058227) (lf 2007157) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 16443654356) (lf 1138823)) (node (lf 15944596496403) (lf 56630687948871) (lf 3178821) (lf 15944596496403)) (node (lf 85837127663781805736280084) (lf 1728595) (lf 100065759117336) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 761933) (lf 15637815465) (lf 15637815465))) (node (node (lf 110511187370119) (lf 11511025036863824265240) (lf 3227907) (lf 110511187370119)) (node (lf 30238650327059) (lf 5973352521) (lf 3440987) (lf 30238650327059)) (node (lf 10738720922) (lf 6241820693) (lf 95668115193886) (lf 10738720922)) (node (lf 12685025453) (lf 1585318752055656480) (lf 12685025453) (lf 12685025453))) (node (node (lf 86321394720907) (lf 4094124085) (lf 3244315) (lf 86321394720907)) (node (lf 1269787) (lf 113813212455051) (lf 3482023) (lf 1269787)) (node (lf 88521223381137) (lf 14497276102) (lf 119859250413626) (lf 88521223381137)) (node (lf 3288670225) (lf 127558852591782) (lf 3288670225) (lf 3288670225))) (node (node (lf 114910844559497) (lf 4228309039) (lf 3506479) (lf 114910844559497)) (node (lf 102814874558611) (lf 12322848423588720590862) (lf 3441023) (lf 102814874558611)) (node (lf 127005338443943) (lf 12765570287955625001034) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816485367955) (lf 202317387923504) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 1105927) (lf 11437260579666835849238) (lf 206715971371064) (lf 1105927)) (node (lf 86321931657363) (lf 127008023060679) (lf 3342661) (lf 86321931657363)) (node (lf 121506572181645) (lf 12470512451469814947858) (lf 119856968712216) (lf 121506572181645)) (node (lf 32438747504683) (lf 121510666338508) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 900812294652502150) (lf 12416639129) (lf 3350935) (lf 900812294652502150)) (node (lf 84628054144109948558278664) (lf 14564270279) (lf 3408225) (lf 84628054144109948558278664)) (node (lf 2214846493) (lf 16443416787) (lf 117658348077086) (lf 2214846493)) (node (lf 1433647) (lf 23757471843) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 4094009373) (lf 3408159) (lf 112710479126669)) (node (lf 50029725442059) (lf 119860459298954) (lf 3252619) (lf 50029725442059)) (node (lf 434221) (lf 5973401673) (lf 117661569302606) (lf 434221)) (node (lf 11879686289) (lf 7047274569) (lf 11879686289) (lf 11879686289))) (node (node (lf 936845490254913672) (lf 1548465) (lf 3408183) (lf 936845490254913672)) (node (lf 120409073885339) (lf 13893189830) (lf 83572547584016) (lf 120409073885339)) (node (lf 127005875364007) (lf 121510733373595) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945163411) (lf 1666395641519816754) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 12349530290) (lf 208914994790492) (lf 4764852231)) (node (lf 954862087519248530) (lf 127007486173319) (lf 3490127) (lf 954862087519248530)) (node (lf 8117414155484147122316) (lf 120410953375891) (lf 86871887822876) (lf 8117414155484147122316)) (node (lf 96218878664843) (lf 778327) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 2885902347) (lf 11584834534455804051482) (lf 3547567) (lf 2885902347)) (node (lf 101715094446217) (lf 15638077641) (lf 3514795) (lf 101715094446217)) (node (lf 2214830105) (lf 16443482325) (lf 1425454) (lf 2214830105)) (node (lf 11142112669538808283150) (lf 1612345848116297798) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 43433863553039) (lf 103916399665309) (lf 3178789) (lf 43433863553039)) (node (lf 32437673615371) (lf 14027432139) (lf 3187075) (lf 32437673615371)) (node (lf 1482925) (lf 729161) (lf 133054732320846) (lf 1482925)) (node (lf 32439284441139) (lf 15638003880) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 5570224147) (lf 1450145) (lf 3277113) (lf 5570224147)) (node (lf 120407194820747) (lf 5436465169) (lf 113259361976336) (lf 120407194820747)) (node (lf 1035927981128999046) (lf 120960977551514) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089973376486105234) (lf 134156727894194) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 13745036271623) (lf 3825655861) (lf 25636356158) (lf 13745036271623)) (node (lf 30238650343447) (lf 1035945575462789254) (lf 3490135) (lf 30238650343447)) (node (lf 86441664369572614550798358) (lf 1089988771796639890) (lf 119857237147676) (lf 86441664369572614550798358)) (node (lf 1417261) (lf 6376087583) (lf 1417261) (lf 1417261))) (node (node (lf 13624254603) (lf 103366643826858) (lf 3375385) (lf 13624254603)) (node (lf 972865490711117960) (lf 50033081294923) (lf 3342691) (lf 972865490711117960)) (node (lf 10805829789) (lf 103366625961301253300994070) (lf 126456051843126) (lf 10805829789)) (node (lf 11745444006) (lf 127008828350631) (lf 11745444006) (lf 11745444006))) (node (node (lf 43433863667727) (lf 851282596235411612) (lf 3211559) (lf 43433863667727)) (node (lf 87421711769747) (lf 1695823) (lf 3416479) (lf 87421711769747)) (node (lf 30239724199943) (lf 119311374647496) (lf 133055537627226) (lf 30239724199943)) (node (lf 11289668611578937106450) (lf 7315726417) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 12013707411) (lf 1745097) (lf 3506491) (lf 12013707411)) (node (lf 8043618172539944263826) (lf 114912858316945) (lf 1179664) (lf 8043618172539944263826)) (node (lf 11879653543) (lf 6241869901) (lf 11879653543) (lf 11879653543)) (node (lf 12148170901) (lf 958579) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 16443408564) (lf 1204359)) (node (lf 29139004497941) (lf 12027664488512367419398) (lf 3195205) (lf 29139004497941)) (node (lf 85837127663781805736280076) (lf 50033483997203) (lf 102264782405656) (lf 85837127663781805736280076)) (node (lf 12416524425) (lf 761885) (lf 12416524425) (lf 12416524425))) (node (node (lf 92919001391241) (lf 12416639157) (lf 3285391) (lf 92919001391241)) (node (lf 30238650327047) (lf 5436416009) (lf 3490139) (lf 30238650327047)) (node (lf 1310879) (lf 7852433429) (lf 100066161770526) (lf 1310879)) (node (lf 15906250925) (lf 1585318752055590944) (lf 15906250925) (lf 15906250925))) (node (node (lf 95117487743115) (lf 4094124077) (lf 3490077) (lf 95117487743115)) (node (lf 32437673631771) (lf 120410282221707) (lf 3506545) (lf 32437673631771)) (node (lf 10805813401) (lf 14430126278) (lf 126456320278586) (lf 10805813401)) (node (lf 11879702701) (lf 127008761233574) (lf 11879702701) (lf 11879702701))) (node (node (lf 792721505079361672) (lf 4228309023) (lf 3522863) (lf 792721505079361672)) (node (lf 120407060603027) (lf 114363102478534) (lf 3473791) (lf 120407060603027)) (node (lf 100616656707719) (lf 12765570287955625000986) (lf 100616656707719) (lf 100616656707719)) (node (lf 133603213615283) (lf 202317119488048) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 2617319431) (lf 11437260579116744491030) (lf 206715166064696) (lf 2617319431)) (node (lf 99516339658901) (lf 118210990497927) (lf 3211591) (lf 99516339658901)) (node (lf 6936696433977169445004) (lf 133605092925651) (lf 126454038577176) (lf 6936696433977169445004)) (node (lf 32438747488267) (lf 121510666338460) (lf 32438747488267) (lf 32438747488267))) (node (node (lf 1138699) (lf 101717107875993) (lf 3449251) (lf 1138699)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 3440993) (lf 84628054252200188107210772)) (node (lf 2214846489) (lf 14295916693) (lf 119857371365406) (lf 2214846489)) (node (lf 25841409253391) (lf 1884387) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 43431850270731) (lf 12685107381) (lf 3440927) (lf 43431850270731)) (node (lf 50031738724379) (lf 6241787981) (lf 3375481) (lf 50031738724379)) (node (lf 160532187676712) (lf 729175) (lf 119860592590926) (lf 160532187676712)) (node (lf 11879653521) (lf 860233) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638256168252833928) (lf 1548449) (lf 3424567) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 1712209) (lf 85771570872336) (lf 102815008776339)) (node (lf 127005338427527) (lf 120410684874907) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213598867) (lf 1666395641519685682) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 4765048839) (lf 12349530278) (lf 208914994659388) (lf 4765048839)) (node (lf 17044108140563) (lf 127008023044231) (lf 3162451) (lf 17044108140563)) (node (lf 8117414157133615890572) (lf 133605092909203) (lf 102265050841116) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 778319) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 5033385995) (lf 11584834534455803985946) (lf 3383707) (lf 5033385995)) (node (lf 119309428007061) (lf 15638143177) (lf 3539297) (lf 119309428007061)) (node (lf 2214830097) (lf 14832803989) (lf 113261912113206) (lf 2214830097)) (node (lf 97318524510375) (lf 1612345848116297766) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 103916399599773) (lf 3260709) (lf 25840603750411)) (node (lf 50029859659787) (lf 14832738507) (lf 3219847) (lf 50029859659787)) (node (lf 12081004712) (lf 729113) (lf 1753174) (lf 12081004712)) (node (lf 63225878454323) (lf 893005) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 5570256915) (lf 103366442483872) (lf 3309881) (lf 5570256915)) (node (lf 120409073901723) (lf 663629) (lf 117657408552976) (lf 120409073901723)) (node (lf 3825541159) (lf 120410617757850) (lf 3825541159) (lf 3825541159)) (node (lf 1089973376620322962) (lf 134156727763122) (lf 1089973376620322962) (lf 1089973376620322962)))) (node (node (node (lf 22541666230281) (lf 31339772715033) (lf 3162371) (lf 22541666230281)) (node (lf 47830836387863) (lf 1646665) (lf 3539287) (lf 47830836387863)) (node (lf 86441664369572614550798350) (lf 1089990970819895442) (lf 126454307012636) (lf 86441664369572614550798350)) (node (lf 11879686315) (lf 6376054815) (lf 11879686315) (lf 11879686315))) (node (node (lf 11476885643) (lf 103366643826842) (lf 3424537) (lf 11476885643)) (node (lf 972878685320454292) (lf 50033081278475) (lf 3424615) (lf 972878685320454292)) (node (lf 88521357598865) (lf 12617996333166656897046) (lf 1490998) (lf 88521357598865)) (node (lf 1450033) (lf 127558852821190) (lf 1450033) (lf 1450033))) (node (node (lf 26939175837705) (lf 4228341815) (lf 3326251) (lf 26939175837705)) (node (lf 87421711769739) (lf 44535523106831) (lf 3359103) (lf 87421711769739)) (node (lf 56628540203047) (lf 119311240331416) (lf 1884262) (lf 56628540203047)) (node (lf 102816619602099) (lf 7315726385) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 12013756563) (lf 1745101) (lf 3522875) (lf 12013756563)) (node (lf 8043618172539944263818) (lf 114912858284177) (lf 133050571571216) (lf 8043618172539944263818)) (node (lf 12416524455) (lf 761947) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 7852679221) (lf 16443154611) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def p2014478 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba22b2c2b30501 0x112a2b3c2ed0556 0xd5c287444b89c2 0x15ae26984d08ad3) (w 0xa022b6c2b306bd 0x1384230456f86b6 0x15c626984ae88c3 0x15ce1d484d189a2)) (q (w 0x12aa2bac3cb0811 0x15e609085778896 0x10de21b84df0839 0x12aa2bdc4e1099d) (w 0x138426f457d89c2 0x160620e84ab0aff 0x138423c45838752 0x13ea2c2c4ab08f3))) (q (q (w 0x15fc26744fb85f6 0x11ae2bd846a8aff 0xf5215ac2b507a9 0x10dc267457b8306) (w 0x162616a85648b0f 0xbfc140458b85d6 0x7b410a42ff85fa 0x163e21a84528b1b)) (q (w 0x13aa2c8c4e90839 0x114e229841d086a 0x47a2c9c28305d5 0x162c176459581b2) (w 0x165e0b783c48b17 0x11a22ccc1ef0015 0xccc1f9446989aa 0x101a2cdc30f0686)))) (q (q (q (w 0xf441f142038406 0xacc1a241c18382 0x7e40f842b38556 0x109c22b814e87c7) (w 0x1626194858888af 0x9e22cec16d0781 0x2a213c4270912 0x137425644898332)) (q (w 0x12d4259459f89b6 0x125625a84948b43 0x10bc237446588ca 0x11be074800a885f) (w 0x138425045a381ca 0x11f22d2c4ab0943 0x137423d45a78866 0x129a2d4c44d08f7))) (q (q (w 0x10b424644a78b4e 0x10722d3c45b04f2 0xd642b744e589ca 0x108424882c086b3) (w 0x118a160c279090a 0x2407e44918862 0x3d400540fd81fe 0x74c11a40ff81e2)) (q (w 0x16ae21984708adf 0x126a2d6c451041a 0x16c622785af89a6 0x113a24cc4e10931) (w 0x131427345b3885e 0x119a231c41d08c6 0x6540dc4467886a 0x131624c84aa832b))))) (q (q (q (q (w 0x11422dac4dd09b5 0x12cc1d344518866 0x71c0ab44338866 0x16e624282788b6f) (w 0x10b60a7842d08b5 0x116e07980ef0015 0x16da2ddc2c906e9 0x93c0ab45b78392)) (q (w 0x8fc01f823c8b7b 0x6cc23084aa8b7f 0x170616b82ca88c3 0x4a22e1c0f30251) (w 0xfc00545c588b6 0x124e27084928b8f 0x172e17285c98956 0xbaa2e6c4dd0945))) (q (q (w 0xb241b842898512 0x17461e583b88b9f 0x2522e9c3990a61 0x12d4274409583fa) (w 0x114e229812089d3 0x175612781df0479 0x130a2ebc1e90429 0x9fc18144318862)) (q (w 0xa54175430384fa 0xb5616a82cc8987 0xdda264c4e10991 0x11b2270c3730b82) (w 0x133c207446d89ba 0x17661cb85528b83 0x8fc12181a10335 0x177626a841e8bb7)))) (q (q (q (w 0x177e0a7800308aa 0x132a2f0c3570819 0x107c00144cb89ba 0xaac14e441f8842) (w 0xfbe1fe83ee8843 0x11ae106846b081d 0x1086176842105d1 0x11fa2f1c3930ab5)) (q (w 0x88c2f04435886a 0x17861c3841488ff 0x6860d081a50371 0x8d20d2c17d0371) (w 0x135424b45e583b6 0xab414d4497890a 0x12fa2f3c3470686 0x7d410a44bf89a6))) (q (q (w 0x17ae14882ec8bd3 0xa022f6c01b068d 0x16241a245ef8662 0x17c614983468b13) (w 0xba2236c46d0945 0x5fc0b944a38082 0x12122f9c219042a 0x121613c80030bba)) (q (w 0x2240428021003a 0x8609980af0162 0x4ce0ea81d90bbd 0x9020eac1eb0431) (w 0x169c0a741d984a2 0xe3c13f83908b4f 0xe4617d83a8871f 0xd0a263c4b5098d)))))) (q (q (q (q (q (w 0xcd41f945dd8626 0x4742bb83a48bbf 0xddc16b83728beb 0xe7c04f811c8bef) (w 0x17ee0f082148bf3 0x15fe20e857f0819 0x16041d245fd87fa 0x18062e684e28bff)) (q (w 0xe4c1bf841d06ca 0xd9c236820a8c07 0x11b612f830b03b6 0xdcc1b880410595) (w 0x82c2d981208c0b 0x182607b823e8c0f 0xbcc17185c90745 0x64158802c8c17))) (q (q (w 0x4720c3c1870033 0xea2306c0d904c6 0x15cc20745778aee 0x49a2b9c3cb06ae) (w 0xa441a3413b8276 0x6960d281bc8c1f 0x18461b385a50749 0x12ca09fc13f024d)) (q (w 0x7ac1fa44b3898e 0xf3417c83e0898f 0x38e0718124879b 0x4961d485c905c1) (w 0x82a2d5c5ab0939 0x15c41d245c98b66 0x15dc08e449b8936 0x184e1ab83a48ae3)))) (q (q (q (w 0xd0420e84e90939 0x1856271841c89d3 0x85a30bc3870bfd 0x17fa30cc167045e) (w 0x1374271461b86fe 0x105426dc41d09b6 0x1236246827889bb 0x14ca271c0230175)) (q (w 0x15f41d1453384ce 0x12d424e44df89be 0x2a413384e8893b 0x8e421a84ea89d3) (w 0x120c2394239883a 0x15f6124823488e7 0xe9a30ec473041d 0x2a408e461f8b4a))) (q (q (w 0x12bc2d7833e8c43 0x189611582128c47 0x15ee1df857b078d 0xe8a313c0d906d1) (w 0x9e2314c341098a 0x7fc203448b8916 0x1022315c3f307f2 0x137c20e462d89a2)) (q (w 0x125e24b827889bf 0xdc22e5c5cb0751 0x2a4105462f8662 0x149629985248c63) (w 0x14ce20e860106cd 0x252300c253047d 0xe74306409580fa 0x188613386208c1b))))) (q (q (q (q (w 0x492303c2670c0d 0xe4c30d4125872e 0x18a61ca86288c37 0x18422b8c3990ae1) (w 0x10a400146118726 0x10ae21580028853 0xa211c4230005 0x11540a74003884a)) (q (w 0x53e22c814e884b 0x107213cc48704f1 0x139c20e445589d6 0x10fe269843e883b) (w 0x111a220c4b50881 0x120c21c4447896a 0x110e24184428873 0x12e2224c4830891))) (q (q (w 0x135c211445989aa 0x9e626b82788847 0x10a2001c4cd0005 0x12a424544298952) (w 0x117e240845e8907 0x1882215c4810855 0xe5c3054481873e 0x122e1cf84e8890f)) (q (w 0x15f21cdc39b08d9 0xfc0cd446d819e 0x12d600385f28953 0xfe225cc32b0bbd) (w 0xfda196c3f5065a 0xc141b944cd860a 0xd1a269c33f018a 0x114408e44d5852e)))) (q (q (q (w 0x164c1a044d78b22 0x13a612c815689cf 0x13ae1ec83d70b4d 0x12d22bec3050685) (w 0x125c18644b58106 0xf240ac83c0861b 0x137e17984de892f 0xe922c9c1cf02ad)) (q (w 0x25406045a78b3e 0xf1c15783c08bbf 0x182e31183a4855f 0xd12310c2030429) (w 0x3a41204623852e 0x18d61eb83e08c67 0x84a165c2cb06e9 0xe24140463783d6))) (q (q (w 0x10cc2c843898716 0x10662cf84188717 0x86410b81f903e9 0xcc416c856483f3) (w 0x159607383728867 0xa022cfc0270185 0x7ac11f463985b2 0x18f602580668c77)) (q (w 0xd9a31fc1eb0429 0xa4c17546418236 0xbec09b83a68c87 0xf9625983e48c8b) (w 0xe92323c3fd082d 0x9e424744d189a2 0x123e054812084f3 0xdca324c2d70bdd))))))) (q (q (q (q (q (q (w 0x9fc1ae464b80fe 0x2a4306464d84f6 0x19460fd81f08c9f 0x194e1f084b30751) (w 0xc7a2b2c3190ac9 0xadc2bd46558652 0x18b41d44657877e 0x196600e80ac8c5b)) (q (w 0xcfa259c4b307cd 0x166411f465b8616 0x197e04e86068cbb 0x10661c384190749) (w 0xf9617d83e50721 0xfb4184820903b9 0x12f423483ab07d6 0xf3c275842d084a))) (q (q (w 0x934125824907a2 0x105420684090aea 0x12ac26483fd082e 0x12bc2b584ad0b6a) (w 0x33e067836683bb 0xd1c1a482830b95 0xbb2104c3970686 0xc262f8829306de)) (q (w 0xa4c1a283290b15 0xf44275436f8be2 0x35421543eb879e 0x35c214446981a2) (w 0xe0430844bd81a6 0xccc19483f28993 0x6940ba81bc8b17 0xe942d2836482eb)))) (q (q (q (w 0x13a612d84e886cb 0x45a0f7c1ef047d 0x16f203dc11300f6 0xe7408f45a584a2) (w 0xa2c14045bd8192 0x198609b85148517 0xf1c1e4815908d5 0x3c409443c9877e)) (q (w 0x11ae32a834481e3 0xddc1ba832b0c71 0xbb416a82ea86ef 0x16262c482ea85ab) (w 0xc4c1f981ff07f1 0x7fc0f883f883ff 0xaac1bb41f18626 0x17c4194834483ff))) (q (q (w 0x7fc17442ab8526 0x5fc2f441ff85da 0x5fe0fc817302a6 0x3fe2e980ff0bc5) (w 0x3fe07f83090bc5 0x183a13cc279050d 0xa1e14885eb0b12 0x4a2162c2c505d1)) (q (w 0x3fe2ec85d301fe 0xd0a184c3fd0815 0xacc144437786be 0xe5407f85568513) (w 0xe5616481fe81ff 0x5822c4c3e90761 0xa720b0c42308ba 0x214082429d855a))))) (q (q (q (q (w 0x17427844238196 0x14c27a445d80aa 0x194a22ec45d0a56 0x99429345d385e6) (w 0x174229452784d2 0x178e054833e8bb3 0xe922f4c04d00dd 0x2a430345f1870e)) (q (w 0xe0430f83688c0f 0x149c292461f8836 0x14d4132853e8a4b 0x18e60c981568a4f) (w 0x64e0ab81930371 0x194e1fa832d0405 0xa62268c4d10819 0xcac18d4299855e))) (q (q (w 0x3ce07985488cc7 0x3cc00580ef0a91 0x19961ab850081e7 0x15ca333c3570a19) (w 0x14fa09cc13905f6 0x284010425f84be 0x17b400d846a8cd3 0x386070812888d7)) (q (w 0xdda335c2650a69 0xdde13d827f063e 0x19b6115822702ad 0x19be1bf83870a39) (w 0x13fa338c3fd0ac5 0x9cc09344ff87fa 0x19d62c5862a8ce7 0x182a24dc49b0cb5)))) (q (q (q (w 0x99c298460b8836 0x49c33bc53f0cb7 0x13361fd84cc8cf3 0xe9a33dc16f0375) (w 0xa405e467d85e6 0xf52340c14b0cff 0x142a0c4c189056e 0x14c215bc34f06ae)) (q (w 0x6840ab468384c6 0x1a1613a81b88343 0x6ea343c141024d 0x55a344c1850306) (w 0x19ba345c3af02ca 0xaa346c37906e6 0xd14061801b0562 0x161e2c385748563))) (q (q (w 0x189a2c9c1cd0b25 0xe7c2f14627873a 0xe761ce85948bc7 0x174a247c39f091d) (w 0x98c1ce4595872e 0x123e133848e873b 0x137a2e9c3970cf9 0xdb416644df872e)) (q (w 0x101c1fa42cd8082 0xde41b9432d865a 0xfd620d841886db 0x106627782f50a31) (w 0x6e214dc29b0689 0x85c03f816b0b8e 0x6e22e3c673042a 0xabc1ea4673807e)))))) (q (q (q (q (q (w 0x171c09442af8782 0x14d4131853104be 0x17c084425f84c2 0x144030405f8166) (w 0x4260f183b080a3 0x157a130c3cb0ac1 0xa641e342638796 0x97c13a81268533)) (q (w 0x58c0dd425f8d06 0x171e072800a8ac3 0x8fa33ec25f0a91 0x93c0aa85d50952) (w 0x93e0f5865282ab 0x12a61968169075d 0x14c22eac1eb0c6e 0x77c0ab463784d2))) (q (q (w 0x1a3e00d82ea8d07 0x1a0a20dc41b0c89 0x90e121824104ae 0x95e0e681cf0d05) (w 0x8f2322c1dd0749 0x1a0c10a469183d6 0xab42f7469382ce 0x13c234ac343068e)) (q (w 0xc141b646978386 0x85c0b4868286db 0x136c3234699842a 0xd9c266841689b7) (w 0x1a6e201814e899b 0x14da34ec1db0415 0x147234fc55102be 0x1a8608f839d018e)))) (q (q (q (w 0x142e054809d0a15 0x148409b813509d9 0x141404f85388d47 0xe8a282c5310a16) (w 0x1a541b9450b86ae 0x85a29cc3130bee 0xccc20245f78d26 0x43c026838c8667)) (q (w 0x65c34844058222 0x20c1a1469384a2 0x6a40d3806a8d2b 0x6a6029811e834f) (w 0xe0c24146a581b2 0xbde17b86348907 0xe0e1c283830919 0x85a241c3850905))) (q (q (w 0x5b40dd463582e2 0x3940f2823e8d4f 0xabc0c286a683cb 0xaba2cec59d02da) (w 0x10b2354c3c10d12 0xe0a355c221043a 0x5ac0dd442b8856 0x1abe06a841e8d5b)) (q (w 0x1332358c0c70a35 0xe2a266c5b50b9a 0x1ace07f82fb070e 0x1212053c0a7083d) (w 0xc9c0388011054a 0xe9c20b82d30062 0x41408f811d074a 0x11442d084d9020e))))) (q (q (q (q (w 0x8d423e8479088e 0x97c12480c7070e 0x97c2f240118732 0x1c62c7839c8063) (w 0x4160da811b041d 0x29a083c0d10d5d 0x56c09940a5814a 0x29e0c6818f02ba)) (q (w 0xfb208dc3550745 0x12ec0a783ab07fe 0xdfc06c84cc8267 0x576329821482b7) (w 0x97c06c856f02b5 0x6360f1821482b7 0x148a0c7c05d0739 0xcb42b142a587fa))) (q (q (w 0xc9e2bc83a885a7 0x36a0ccc1990c65 0x14fa001c003088a 0x172424040db8152) (w 0xdfc20b43998152 0xeae17d84fc873b 0x17d21f6c3870a41 0x77420d40c98192)) (q (w 0xbd42a743ff870e 0x105e1d283a906fe 0x111604f805d0241 0x174a064c3810191) (w 0x13e21c0c2f30966 0xd4c2dc444786fe 0x11f602984fc88f3 0x85a259c18d02ad)))) (q (q (q (w 0x1a9427e44bb82d2 0x148e0b8800a899b 0x632117c22f0b3d 0x3bc291418d8452) (w 0x46e178811a8453 0x2a2b7c37f0ab5 0xbbc035459f808a 0x152426685308b93)) (q (w 0x17409686a0899b 0x15142a7852f0a3a 0x151609884fc8a5f 0x17960c2817d0781) (w 0x17d6096813109dd 0x163c0d9811f0d2d 0x16f4297463388ce 0x1a5e1a785568b7b))) (q (q (w 0x13c22efc5df0429 0x14a2278c5f50cc2 0x13d22fac54100ba 0x16f428b46618386) (w 0x150a350c6a10b7b 0x13342ad46a58d62 0x1abe0968520899b 0x1434283818f0a05)) (q (w 0x4b428046b18a12 0x4d428a46b5825e 0x15da281c6b50a06 0x1422222c44505e6) (w 0x18dc350451586ae 0x13cc0c784f88aef 0x6cc1e88160831f 0x5862b981c307ce)))))))) (q (q (q (q (q (q (q (w 0x13b2350c3570d61 0xe9c28a82f506ae 0x17d42de42f5874a 0xd5c28345298a52) (w 0x14661c385188b7b 0x14b22fac37f05e9 0x1a6a0d4c4f70352 0x48408f809b097a)) (q (w 0xe9c1798514897b 0x15427c43a7874a 0x70c0d940558a9e 0xaba02ac4f900aa) (w 0x7742ae44f98422 0x4e42a841dd8a3a 0x24a09cc50909ea 0x13d60878113066e))) (q (q (w 0x15c02d80d10855 0x114e22984d705f2 0x18dc2958541013e 0x10da284c3a905e6) (w 0x142428ac4ab0c6e 0x5240e682768a13 0x135c2d784d28a57 0x139a296c09f09ca)) (q (w 0x27c273c4e50b5e 0x27c26985f88aa3 0x12ac24c84b70b1e 0xbbc2a844d38752) (w 0x18dc284837909a6 0x4bc29844d38a62 0xe92269c4d30a13 0x1022269c4d30a2a)))) (q (q (q (w 0x13942b584dd07ba 0x134e28484d287bb 0x13762c182ef09cd 0xc9a269c4d30add) (w 0xc9e31b845d0756 0x14b2269c4d30bfd 0x134a273c5ff06f2 0x134e1a8812f0c6e)) (q (w 0x139e1a8812f09cd 0xd4409784450aa5 0x2c17784c2888b 0x8fc06280f90ae2) (w 0xebc0ab82510d26 0x18dc2228155065a 0x7ac04f8351025e 0x153a07cc1ad09a6))) (q (q (w 0xd44097861b0bb2 0x18dc07c84dd013e 0x3e604f8351025e 0x126a222c63709cd) (w 0x126e2ad85630ade 0xd4409780f9088a 0x54c2ea40f9813e 0x3e626980f90456)) (q (w 0x18dc07c84e70935 0x27e04f8351025e 0x85c1a3801b0bcd 0xd1c1de867481f3) (w 0x111618982170bba 0x181224dc58b06bd 0x80e101827f066a 0x155c189844501f1))))) (q (q (q (q (w 0xbcc2c14445813e 0x134e2a682b70987 0xa34020862f06bd 0x14e41a383430016) (w 0xfdc1d781ed09aa 0x134c189820307e6 0x4bc0558637088a 0x166c3154203813e)) (q (w 0x155c189860f075e 0x14ba101c09f0406 0x12dc2c785290c1a 0xfce31b866f074e) (w 0x6cc222c1c3031d 0xea425b84670b1e 0x18dc22e83ab0272 0x15dc320852e89a7))) (q (q (w 0x12dc255858f0942 0x18dc33783f3074e 0xea42fa866687e7 0xeac08f844b0956) (w 0x45c062814908ba 0x4e208ac637022a 0x135622e83ab0b96 0x17d42238667082d)) (q (w 0xb94330441785ea 0x7340a4806a89bb 0x11742bc841689cf 0x13a413b45298c6e) (w 0xeac26e81b28a5b 0xa0c273863708ba 0x12ac2bd84670926 0xb641d3827b096e)))) (q (q (q (w 0x12408a8379071a 0x96c0ac81710016 0xfc40ab8093055e 0xc3c18b821503c6) (w 0xc141f9809f0aae 0x1376055812f0406 0xd7c08a827b0719 0xef400583450092)) (q (w 0x24c329821902e2 0x12618b830f044e 0x55c02483f109f1 0xfcc26e822704d6) (w 0x80c2ab80ab060a 0x14aa024c12f013e 0xef41a3411584b6 0xa3424d44dd842e))) (q (q (w 0x126e1a3834309ba 0x12dc2a080710a9d 0x11741d584170412 0xd7c13f830100da) (w 0xd1c1a1828d0032 0x12424d827304e2 0x27c10185570156 0x12f42c34049825e)) (q (w 0x134c06c81790a8e 0x1a8408f80550366 0x85c233858f02b2 0x67422e8417096e) (w 0x18dc1f98157022a 0x3e202ac12f0156 0x8540f18055060a 0x12404f82030aae)))))) (q (q (q (q (q (w 0x1c61d7865280ab 0x63c171803702c1 0x163c2498431023e 0x12c404b809b08ce) (w 0x14a409c84b70956 0x18dc22e83ab082e 0x6aa09cc12f0156 0xfc1c682d9034e)) (q (w 0x12c20281170202 0xfcc0ab80930272 0x81c1828317061e 0x27c10185570156) (w 0x89c10d8049025e 0x154135827104e6 0x9fc180806c8127 0xa3c1a4835f09aa))) (q (q (w 0xd1c1a182830032 0x9cc13880930bce 0x2ac02480550436 0x126097809f0aae) (w 0x198202ac22b0975 0x119c2c781b3088a 0x18dc22e8417096e 0xacc2b6829a8127)) (q (w 0x24c0a4804500de 0xc14187800b07e6 0x5640c0816702fa 0x85410b80f903da) (w 0x155c02480550456 0x80c04f812f0156 0x1562b783a48093 0xd12049c2b505d5)))) (q (q (q (w 0xa441f880f98cae 0x15b417541398c1e 0xa4c155834502c3 0x85410b813902e6) (w 0x27c05581ad0aae 0x11f408f41798092 0x6761ab8054831f 0x12dc2c786370999)) (q (w 0x676101812f033a 0xb40c382b90689 0xb40238068805b 0xdbc2f941878016) (w 0xb40238066834f 0x7b40ab836f0016 0xc5c00541b38156 0x57414383ae8407))) (q (q (w 0x9cc138819d0366 0x27c0bc82270aae 0x12a4312415d8092 0xbf4162417982a6) (w 0xebc0ce859b0502 0x4e414481670016 0x155c0bc81ed042e 0x27c024815d0456)) (q (w 0x5c410183468093 0x55c34981d5077a 0x5542ab832d075e 0x8ac2ea415d83d6) (w 0x1240f5815502ba 0x111a024c09f035a 0x16041d283a905f6 0xea4179851882bb))))) (q (q (q (q (w 0x17f42aa419d874a 0x3e614880f88367 0x80e15285750a3d 0xea417984530a81) (w 0x82631b8515074a 0xea4144c2f90855 0x7e2147c581074a 0xb4036429b8a46)) (q (w 0x1b2016c27304e2 0x640a4811104da 0x1fc03e83470d1a 0xeac01682150106) (w 0xe941d4837905de 0x6d401a811e805b 0x12dc233858f006b 0xbc02b829b005a))) (q (q (w 0x82404b809b051e 0x18dc2ab812f0156 0xabc0b88159013e 0x3e41ab80490762) (w 0x27c2ab80490762 0x11442338034805b 0xd602b859108aa 0x85c2a5821b0bf9)) (q (w 0xd408f815901aa 0x26c228828900ae 0x16442c185ff012e 0x15e09786370412) (w 0x1f410b826b0221 0x5fc2f9817300fe 0x57433786430292 0x17fc1bc858305de)))) (q (q (q (w 0x1a3c0bf415d835a 0x192c2f9420983f2 0x5741048007096a 0x160c2ff82ef06f2) (w 0x155c024812f00ae 0x6b4016809f0c6e 0x7e400d817e80af 0xd241a18345096a)) (q (w 0x6b42ab802d00ae 0x15ba016c049013e 0x5fc03f84b506e6 0x59c2ff8379042a) (w 0x12ec0978637042e 0x6b4024802d0456 0x77c0aa402d86ae 0x188c0c483c280af))) (q (q (w 0x8440cb800b052e 0x57611f824103d2 0x3140c581d90d31 0x12dc2338633036a) (w 0x18dc22e83ab0752 0xf6a0b3c21702b2 0x7640d580fb06ee 0x9440e68197008e)) (q (w 0x5c4005816702ae 0x85410b81df03d2 0x3141d8815c82cf 0xea425b858f023e) (w 0x55c0d9805d05e6 0x59c10d822704d6 0x12401686370aae 0x576055812f013e))))))) (q (q (q (q (q (q (w 0x5742ab83b101f1 0x14620aec049013e 0xa2408a80970bb2 0x160c2ff80350756) (w 0x5640b98157001a 0x4bc10a821703be 0x130c0d94035835a 0x4bc31b80350436)) (q (w 0xd60ae8049005a 0x59e27d84ff0ae9 0x62610b836f02e5 0x133c0b38643030d) (w 0x160c21b82ef05f6 0x9c40ab81a703d2 0xd42ab8189044e 0x2ac31b81ad02ba))) (q (q (w 0xb4024809f025e 0x27e2dd866e806b 0x2ae129814904ed 0x2ac0aec5810339) (w 0x2ae31b8327039e 0x8ac0c3c1510d31 0x2c017828e8313 0x26c10a85f703d2)) (q (w 0x8ac0a880ab012e 0x4bc01680350c6e 0x59c01e8068805f 0xf6177805305d2) (w 0x62c1208253013d 0x133c251803d036a 0x10dc177837908ce 0x2c2c185ff08aa)))) (q (q (q (w 0x5640c0817d03d2 0xbc10b82150bee 0xd40a8822b0312 0xb4024812f0c6e) (w 0x10dc2e0402d86ae 0x14c201ac3cb005f 0xf741d1402d805a 0x93a01ec5910b42)) (q (w 0xb42884049875e 0xe440e184608137 0x51c296409f80a6 0x85c0ac809e8157) (w 0x62631b84fd013f 0x11c31b85c90b05 0x73431a858d0016 0x26c0c4814b0966))) (q (q (w 0xfec1bc803c808f 0x78c0478205022e 0x2ae055826d02ae 0x2aa0c4c18d02ad) (w 0x4542c6800b008a 0x4b42a285210c6a 0x26c31b80470256 0x2ae12e8276808f)) (q (w 0x6a2023c4bb008d 0x4ca0c6c6370d4a 0x11dc112814d03ae 0x10241e783d10906) (w 0x185401e84cf0996 0x144c1fe85fd086e 0x18c05d41338a0e 0x2a0cec117029b))))) (q (q (q (q (w 0x155410284a303c2 0x137c01e83fb07fa 0x10dc25583a305de 0x18dc1d58582807b) (w 0x6740478156834f 0x69c08a85ff06f2 0x4cc0a384bb04ee 0x18dc01683b3008e)) (q (w 0x67625d84e9040e 0x69e1bc859f022d 0x69c01e859f021d 0x4540ab808f0bf6) (w 0x4c40a384bb09fa 0x18d425d819d09d2 0xb41d980470266 0x17fa01ec2070c6e))) (q (q (w 0x1abc31b803d07da 0x23c0fa403d807a 0x11e10a80bf0d2a 0x7d401581fd0181) (w 0x2fc19780948267 0x177a04ac2150686 0xac414681470056 0x85c1a2830f02d2)) (q (w 0x14442ab86230686 0x6220cec349069e 0x52c1a4822f022a 0x25604a86968313) (w 0x67404d814b0312 0x62601e8349005a 0xd0c14680830265 0x155c10a8623068a)))) (q (q (q (w 0x12ec1a48511069e 0xd2402386968267 0x14440a580950296 0xf41a481890266) (w 0x70c1f3403d805a 0x5fa023c3cb05f6 0xd0c10b801b0106 0x13ba041c215068a)) (q (w 0x27e04f85ff070e 0xd1410b801b02e5 0xd241a785570267 0xc3c0c085de82e7) (w 0x6320bfc343042e 0xf320c4c4f1069e 0x11d422b842707b2 0xbc2008403044a))) (q (q (w 0xf2c17b84cf0aea 0x2aa0c6c4370982 0x2ae0a98151039e 0x10dc260804709f9) (w 0x5f410b41518abe 0x2c022806682a7 0x12cc30c8027039e 0x51c0a881150b1a)) (q (w 0x54604d803d0c6e 0x462a380110a3d 0x18dc0d68173013d 0x5f60a884f1007a) (w 0x11441a4817f0311 0x13c40be8591013e 0x27e0a8809b0c6e 0x17fc0c684110381)))))) (q (q (q (q (q (w 0xb410381730aea 0x10dc26784c1035a 0x27c0a580ab0abe 0xf431b81510136) (w 0x155a04fc1510d5e 0x20e1a4834f0106 0x157c04186710ae9 0x18dc21b84cf035a)) (q (w 0xf6298809f007a 0xb401e822d0a21 0x2c3498156805b 0xf60f5817902aa) (w 0x20e0cb80e903b1 0x27e0b481850781 0x55c0cf846f03b1 0x6b402b825304ee))) (q (q (w 0x51c13b83b1013e 0x27e11685d704a6 0x11741a780f909ed 0x734035405580aa) (w 0xe2c02a82ef0296 0x3ec08f866f00a6 0x65c0ec80c50072 0x12ac22881570016)) (q (w 0x15c1d884370b22 0x6b42eb803d013e 0xb404d822d0c6a 0x8b401681870c6e) (w 0x3140c7403d8136 0x160c17d816680a7 0x15e21b84cf00ab 0xd3c27b86b30a35)))) (q (q (q (w 0x8b431f409f80ae 0x94c0a382768157 0x15c1a4813282a3 0x14c1214133813e) (w 0x8b40a881d1033e 0x11441168133035a 0x26c01e80ab0b22 0x14e0d68637005a)) (q (w 0xb4116815302a1 0x302099c09b00a6 0xd0c0c085df065e 0x27c02b8349042e) (w 0x2ac11680530266 0x18dc016809b007a 0x95c1288276807b 0x14e10a81df02ae))) (q (q (w 0x1b204fc14b045a 0x252055c58305de 0x9c0a880ab0692 0xf40a5809f039e) (w 0x18dc016809b045a 0x14a04ac545007b 0x1482029c02d0256 0x25402981cf02a2)) (q (w 0x26c116803d025a 0x1062016c531005a 0xf62ff8583070e 0xf417a83870cc9) (w 0xf621b84ab0d46 0x160c30b82fb09dd 0x25635182b700a7 0x11e1ab804709d9))))) (q (q (q (q (w 0x49a04dc6a300a5 0x26c04fc02d027a 0x105c2c2846c8157 0x17740e981390cce) (w 0x19942de82b7042a 0x27c35180ab0692 0x11b425380ce8157 0x152402986650cce)) (q (w 0x74c18283130cde 0xebc2cd82150c56 0x27c35180ab012a 0x3e401e40958cfa) (w 0x27c1d8809b056e 0x11c2b4403d812a 0x10c404f86a300ae 0x19f404a803d083a))) (q (q (w 0x11e0a18126807b 0xb4343803d005a 0x49c016403d84e6 0xb3201ec03d012b) (w 0x9540f2409b85ae 0x2ae12f8234813f 0x181a060c25f046d 0x99c1cc40cf873e)) (q (w 0x4e612f82388267 0x1762064c3930191 0x97c07941538742 0x416134810481e7) (w 0x38a0aac39302b5 0x97c34e40e3827a 0x46e1cb811a82b7 0x3220b3c2670c61)))) (q (q (q (w 0x9a40a940c9825a 0x5a6139863e82a7 0xc74195827f0595 0x4a4016417389c2) (w 0x1844185856282f3 0xadc02983a503ba 0x5040a1812b0aae 0x3dc3378169018a)) (q (w 0xb409e803d02f2 0x5a61d583e680a7 0x1712029c0530129 0x7a409480f708d6) (w 0xb41398217042a 0xb40938053007a 0x124114823e80a7 0x85433682510d26))) (q (q (w 0xf402981eb03aa 0xd3c2a1402d805a 0xbc2fe8260807b 0x13cc1ff8516805f) (w 0x80a024c25f0a96 0x14e21b84cf0c2e 0x9e204ac3cb02d1 0x18b20b4c3b7002e)) (q (w 0xff41e5835705f6 0x152c2a3850709e6 0x92406380aa82f3 0xb601685348157) (w 0x1742063c1410a21 0xd1410b828302b2 0xd5c1a48511045a 0x5f612f84e5097e))))))))) (q (q (q (q (q (q (q (q (w 0x5fe09683870c89 0x9d435684890d09 0x9c411381928303 0x6dc11e41878456) (w 0x71c0e486830426 0x9dc2eb81808313 0x15842d241818312 0xb40c3818104da)) (q (w 0x10c404a855e8303 0x6fc0c0867d083a 0x12204ac02d0396 0x97c01e8179028e) (w 0xd3c02a403d8256 0xf4272856b0256 0x5f42af403d8aae 0x97c01e812b00ae))) (q (q (w 0x25413b85490302 0x5fc28b403d8302 0x14c024c25f0a96 0x16f40244053856e) (w 0x5840ae404984be 0xd141a383490652 0x139425f83b90506 0x14c0dd81590092)) (q (w 0x52c29880110796 0x74c01e81490286 0x25413b812b005a 0x55a008c2150302) (w 0x2c0dd8163032a 0x440f186ad03da 0x4610a802d012a 0x58c10a81fb0341)))) (q (q (q (w 0xb4008826d0376 0x1a9c08485b68023 0x440b682130b3a 0x8440384011805a) (w 0xf2c184403d8376 0xd5c2b484cf0a26 0x60433e802f086e 0xbe008822d0436)) (q (w 0x44138803d0059 0x9c4353402f805e 0x46008802d005e 0xe72016c12b024d) (w 0x14c2017c37f0b4e 0x51405d403d825a 0x5140874049811a 0x106020842080a7))) (q (q (w 0x15603f808107f1 0xdc202bc24f0c7d 0x19a2038c605058e 0xacc14040018002) (w 0x3fc06c8366812b 0x52611183c88213 0x56613d827d0719 0x6d209fc13f0a21)) (q (w 0x57607f815f08c6 0xbcc28586870a21 0x3fc12f85910b42 0x48c02e819082bf) (w 0x1e403a845f0272 0xaf4123830d091a 0x4240aa8353057e 0x137c08d80d90c4e))))) (q (q (q (q (w 0x16842a9815f0a62 0x16442c784350b9a 0xfa419c84550c2a 0x156c1bc80ff04be) (w 0x1684309851080eb 0x47203cc0ff0b22 0x188206cc0ff0b5a 0x18e2084c4c703d6)) (q (w 0x66432e411b83ce 0x90408d823e82ab 0x57e2cc85da8237 0x171a0b0c17103a9) (w 0x58e348863b007e 0x5560cc85c702a9 0x5b607f82f305c9 0x5b60b684650361))) (q (q (w 0xf520afc5a302bd 0xa5c0b783c50d12 0x5562a4825302aa 0xd1c22e828302d9) (w 0x8cc0a881bf039e 0x154c1a1833106be 0x9040c5823f07e2 0x5b6292853504a6)) (q (w 0x5c6095814700f1 0x13d411985e502a1 0x57c120803b03de 0x94c2d1823f03ce) (w 0x168c1bc816d02e2 0x94c0b180e10a4a 0x57c120819702ae 0x94c2d1823f03ce)))) (q (q (q (w 0x1d40ac81550a92 0xc14299415f871e 0xde414b80c5068e 0xfc42bd416381fe) (w 0x14941298163047e 0xd1c03a854902c2 0x15240708159052e 0x1d41c7815902aa)) (q (w 0x5420aac55b02be 0x4ac03c41598466 0x79c2db815909ea 0xd9c062823f0236) (w 0x15c33b86150b9a 0x15e07f8253075e 0x1e634f81050a6d 0x1742af815d0a7d))) (q (q (w 0x8fc0c581d300f2 0x12441b380c50482 0x139420e85cd085e 0x19dc29885350c2a) (w 0x94c07080570212 0xde42a4838d05b6 0xc5c182838f00ea 0x5541d784b90c56)) (q (w 0x14ca02bc55b01fe 0x3fc268405d81fe 0x1e607f811c80eb 0xcea082c0ff0241) (w 0x3fc1d4410981fe 0x48607f83a4823b 0x48a08fc0ff023d 0x3fc1b4412381fe)))))) (q (q (q (q (q (w 0x57607f836682ab 0xd020afc0ff0745 0x3fc19f416181fe 0x5b607f833c82c7) (w 0xb820b8c0ff05c5 0x3fc2ff417981fe 0x5fe07f857282fb 0x15fa0c0c0ff086d)) (q (w 0x3fc22a418781fe 0x62e07f84e48313 0x16420c6c0ff0c29 0x3fc09c418f81fe) (w 0x64607f84d68273 0x160a0c9c0ff07c9 0x3fc1c5419581fe 0x66607f8586832f))) (q (q (w 0xe9a0cec0ff09b5 0x3fc32f419f81fe 0xd607f80348343 0x185a0d3c0ff0be1) (w 0x3fc00841a981fe 0xbe07f802e8023 0xd920d5c0ff0985 0x1dc24240ff81fe)) (q (w 0x1cc24241ad8642 0xc5430741b1864a 0x2bc03980788367 0x10cc0374073812e) (w 0x163c0c44097817a 0x540d641238246 0x69c2628160835b 0x26c17341b586a2)))) (q (q (q (w 0x6fe2d88162836f 0x482060c5a90181 0xb0c14541c186fe 0x70e17f82e905d6) (w 0xcac1b580810635 0xd2c1a6848c83a3 0xbac156864883ab 0x93421241d785d2)) (q (w 0x9bc33c41d98496 0x18740c441dd8022 0x4e60ed813883bf 0x7860b085ab02b5) (w 0x17ba0f1c1450cfd 0x79605d80bf0572 0x5fa072c0e5021d 0xdb40b1417f85e6))) (q (q (w 0x7a60c585af02fa 0x48e08c865b0245 0x5820dac0a30369 0x6ea0f5c3510146) (w 0x2c00d81ed84ea 0xbb409485c301de 0x19f429882070cf2 0x14740da850c83df)) (q (w 0x140420d84ec836b 0x12842d784ab03d6 0x19bc0da8155094a 0xaec14182930aae) (w 0x31410386790256 0x3dc077800b05aa 0x4f40a081290b86 0x19f410386790286))))) (q (q (q (q (w 0x19ac2a9853103de 0x55621982e681df 0x14fa0dac0110a4d 0x1402040ef81de) (w 0x3be00880ee8083 0x4640f5c0110ced 0xd3c09040ef81de 0x73c11982768233)) (q (w 0x173c038414b8296 0x36613380d880e3 0x1d20d3c34f034d 0x6140494075869e) (w 0x24e14a85970cf6 0x40407e8039022d 0x3f611181868073 0x5fa0c2c015083d))) (q (q (w 0xe4088417f8446 0x42614281088073 0x1ac03481450031 0x14f4051850e8033) (w 0x392034c10902c6 0x80405e40e5811a 0x5a41da40bd8186 0x51615381b08213)) (q (w 0x6f20b1c16f0d51 0x5ac09482190476 0xd44051860a82d3 0x224242416b826a) (w 0x2c4059804f0132 0x400f83d300c2 0x440638678803f 0x28432c404f83d6)))) (q (q (q (w 0x3340c24061883e 0x49424380ff00ee 0x123203bc0ef0c3e 0x182044c323079e) (w 0x22426480cb0206 0x10b403b82bd057e 0x934125817b084a 0x4ac1fa8193082a)) (q (w 0x13c1ab80ef0756 0x16d425b84430a7e 0x13f4290841b095a 0x19e409e866f0286) (w 0x1861b081eb0022 0xba00ec01d00a1 0x107c21281d90806 0xc1c15484ea805f))) (q (q (w 0x2640ae824b015a 0x4ac0658423010a 0x110c29f804f06ae 0x12ac25084b70892) (w 0x50c27e85210836 0x4433c813d0cde 0x146030836103d6 0x3bc15f80cd0c3d)) (q (w 0xd5c028802e80ef 0x1841ef801d07b2 0x19bc20d84b70872 0x1dc02784fd06c2) (w 0x50c1d5813d0a42 0x19e409581eb01de 0x87c00f401d8022 0x1841eb83df003a))))))) (q (q (q (q (q (q (w 0x106c25b84390886 0x4ac29f852109fa 0xeac1b0813d0cde 0x4433c80ef0286) (w 0x76027835703d6 0x10940ec808700bd 0x40108099083e 0x71422184490446)) (q (w 0xe0425b83d907ae 0x13f420d859500ee 0xd5c00e853f0a42 0x4ac07783ab009e) (w 0x19e409e866f0286 0x61b081eb0022 0x83200ec0ed0c01 0x10c16a401f8446))) (q (q (w 0x4286402185da 0xdec1be85b8805f 0x13e008853e8087 0x77a028c3f90ac5) (w 0x99409c81db035e 0x186189856280bf 0x158a03bc1e70ac5 0xfc42b1408587ee)) (q (w 0x2261f481f2810f 0x158a04cc3e9063d 0xc642b140a18622 0x2ce1f481f6815b) (w 0x158a063c5650ac5 0x17742b140cb83e2 0x3fe29c8562819b 0x158a02ac0550ac5)))) (q (q (q (w 0x46c2b1405780ae 0x46e1f481728207 0x1952092c3e90665 0xa4c16a413987d2) (w 0x14340bf855882e7 0x12ac250815d0a76 0x140b9415d833e 0xd1409c85ec82e7)) (q (w 0x1e00d80f7000e 0xd24308815d0a9d 0x1441a283050cde 0x3140dc823b000e) (w 0x38434381690256 0x49c00d816f075e 0x9d409480f702e6 0x1e09381ed024e))) (q (q (w 0x156a00dc0010a75 0x1c22d40518002 0x40408940078252 0xf429040e180f6) (w 0x9fc19b81e4807b 0x49e1bf81968203 0xd2094c411032d 0x6fc0824139869e)) (q (w 0x32c02a80fe82bb 0x7f403e808880ab 0x14c203ec23f0222 0x13140b640898a8a) (w 0xb0c18d40cb823a 0x26402b40ff84fe 0x7e051801e8133 0xb3c05781450161))))) (q (q (q (q (w 0xe240738110828b 0x16406b811e82d3 0x306060807880b3 0xa0c148848b0aad) (w 0x6d400381ea81af 0x3c408d411f8cfa 0x170c07b80ef05ba 0x14408f81eb0cfa)) (q (w 0x1694079810281e3 0xf1c0c180f382de 0x3ca081c0f1077e 0x18a2079c0f102ca) (w 0xbc33780a306a2 0x21c304401b8036 0x3dc2e184e103ba 0xf14141801b005f))) (q (q (w 0xeac09e81410782 0x155c0a180ef05ba 0x4433c80f1000e 0x58c14c408781e6) (w 0x46e07782dd0776 0x21c08d802f0205 0x1c07782dd01e6 0x1382017c05101e2)) (q (w 0x156418280f70b86 0x143c000838702d6 0xb74142853d0a3e 0x19e409e814101de) (w 0xbc00880070aae 0x47426280688003 0x138418282b701de 0x400d80f70b86)))) (q (q (q (w 0xeac09e81410256 0x19e40a180ef05ba 0xbc00880070aae 0x633e81b503d6) (w 0x29402140078312 0x5f422882f100b2 0x6e000818f032a 0x410585b300f1)) (q (w 0x14619a8406805f 0x412034c00100f1 0x410540798002 0x3be000820c810f) (w 0x5f2078c001041d 0x430140f38002 0x40e000861a81ef 0x137a082c0010301))) (q (q (w 0x40c5411b8002 0x4f6000818c823f 0x6420a0c001031d 0x40cb41438002) (w 0x596000819882c7 0x3220b5c0010339 0x401a40c98002 0x5b600081a8806b)) (q (w 0x5220b7c0010355 0x402e41498002 0x1ce000807280bb 0x3f20b9c00103d1) (w 0x409c40fd8002 0x49e00081268273 0x572094c0010251 0x400f415d8002)))))) (q (q (q (q (q (w 0x1660008058803f 0x21a000c0010181 0x26433140c183a6 0x4401f81748133) (w 0x7fc00282c90bd6 0xd3c06541758592 0x16dc1ae80bd0a0a 0xdc4182855704ea)) (q (w 0xbfc16c84f10056 0xbbc14185670502 0x4407a80eb05d2 0xbb401f8673034a) (w 0x16164800502ea 0xba400281cb0605 0xb240ff82c90ce6 0xae14e8154800b))) (q (q (w 0x50a01fc0550081 0xebc01f404181b6 0xfe008839501f6 0x152429081db0155) (w 0xfc0038435009e 0x14c41ca80fb01d6 0x145a003c39501ea 0x314091805f025a)) (q (w 0x1429a80eb01f6 0x17ac2ab853f0152 0x441ca82c9000e 0x4041f18084800b) (w 0x70c0508071066a 0x3ac00484f10a06 0x4ac07a801101f6 0x14c201fc007072a)))) (q (q (q (w 0xe5407a803f000a 0xe5407a8530800b 0x140628040807f 0x1c2f58557007e) (w 0x1600883950592 0x103a003c06106e5 0x11cc267801f092e 0xa0c0b0849f0932)) (q (w 0x88c05185890292 0x88c04e802e803f 0xa8c20f8042807f 0xd8c0bc8171002a) (w 0x6a00ac05901a6 0x114402c80a508f2 0xb4284401b8282 0x10e1ab80fc8083))) (q (q (w 0x16fa020c0410a21 0x964022810f03fa 0x2ec0858066809f 0x73c0a580270466) (w 0x25202cc12b0082 0x2d4033806d009a 0x17e13b80390122 0x55a036c05909d1)) (q (w 0x1b413b823100b2 0x18f2038c0410256 0x1ba04ac00b0046 0x43c1c480b50566) (w 0x12c04a80eb0226 0x1b413b804100e2 0xd6c34040718256 0x1b4038808d02d2))))) (q (q (q (q (w 0xd0a036c12b0082 0x14c04b80810172 0x2340ab804b01c2 0x13400c40098012) (w 0xcac04c828105fe 0xe41a1834503c6 0x2e421985e88033 0x6601c801906b2)) (q (w 0x43404c82ff00dd 0x2dc05a834300be 0x8c400480190122 0x164095804104ee) (w 0x2602c84e900da 0x12c07280830129 0x544129823102ae 0x16409580410012))) (q (q (w 0x2c074804e8013 0x164c118808f09c6 0x6602080090256 0x16400c809f02ad) (w 0x15a00cc009039a 0x1fc102812503ae 0x1940b4807b021e 0x12405f802900c6)) (q (w 0x128c02b4029811e 0x49410240398866 0x45c07580390166 0x2c02280bf021e) (w 0x8c404784e30052 0x10400c81570022 0x240e680590256 0x5aa004c05909d2)))) (q (q (q (w 0x2401e40198496 0x19a004c02d0112 0x9640ab81cf004e 0x2ea014c12b04b6) (w 0x8cc01380290216 0x4ac12c825b02ae 0xa61758552804f 0x8c4047814d04ed)) (q (w 0x52c095804b02ae 0x35c0db402d804e 0x11c01185310056 0x26c008853f0176) (w 0x8c08d85528047 0xde405f83490866 0x55c0478053022e 0x52c004812b022a))) (q (q (w 0x212011c02d004e 0x15241f180a902b6 0x14fc06f80e90a62 0x10341fd80950436) (w 0x12dc25784730ad6 0x74403582ef02be 0x4ac029811706f2 0xd3c10d802d0022)) (q (w 0x55c0e680090aae 0x9c0a580230462 0xac05a863c8057 0x8c1188157039a) (w 0x8e013814b0256 0x8c41cd80510109 0xde4008853f0436 0xae02980c503a2)))))))) (q (q (q (q (q (q (w 0xac0f2864d017d 0x1fc298855b0152 0x14c2a480dd01ce 0x8c04680e500f6) (w 0x155c0958027005a 0x8e008853f0012 0x1444097813b0a61 0x38c2b740238046)) (q (w 0x5042d082fb02be 0x8c27e81310a62 0x260048557069e 0x4dc27e8135027d) (w 0x260048521007a 0xe0c1ec86ab0815 0x98c1aa83e10252 0x15f402e40238012))) (q (q (w 0xd0c18283ee804f 0x15240ed813d0996 0xfba015c0110a7e 0xb6182813d0996) (w 0xb4401b85d30581 0x3dc013835506a6 0xff40818127082a 0x74c00e855b0ade)) (q (w 0x241a18305005a 0xac08284d90956 0xfac110840a804f 0x17841aa835309d6) (w 0x133c00483fd02da 0xe1c00c810509b2 0x4429f80270a42 0x9e0b785528033)))) (q (q (q (w 0xd242c4800901f2 0xff40b2402b8032 0x641a4802b0abe 0x15407680068033) (w 0x5b41bc856f0a42 0x174a003c00901e6 0xeb408482f30046 0xd541a985b908b2)) (q (w 0x14fc004800705ee 0x12ac13183af0672 0x12fc08284cf0982 0x64008855f023e) (w 0x183c1a48026800f 0x640048061019a 0x6c0a14019800e 0x114424a837d002a))) (q (q (w 0xbcc0a0835502c6 0xa1c004855302de 0x14fc00380190ab6 0x1e34385310022) (w 0x31414180210481 0x163c24c848102c2 0x94c0e084b70956 0x156c06485210012)) (q (w 0x14fc00385570152 0x5634385310022 0x112c255856f0241 0x2400a85490c9e) (w 0x4429f80070aae 0xd3c2ad86870a62 0x58a00ac0070aae 0x542a9856f05e6))))) (q (q (q (q (w 0x12ac08c40158012 0x6e24080198896 0x10a2010c10509b1 0x11cc0a780f10026) (w 0x87432384b7048e 0x123c01081190442 0x6c06880d50032 0x155c054854903b6)) (q (w 0x14fc3438531000e 0x462009c0090022 0x4c0b384710b42 0x14fc2a481db0012) (w 0x155c34385310022 0xa840d64013800e 0x7842f18019823a 0x4cc06780330152))) (q (q (w 0x59c23885a1093a 0x1524004834f03b6 0x1a1c29880110a7e 0x4c1c280070aae) (w 0x8600386968037 0xa0c16f82ef0051 0x16bc2558161023a 0x8e004844f0896)) (q (w 0x16842f1801902c1 0x120406a8141093a 0x2a400480210046 0x1a1c29880070aae) (w 0xe14008853f0a92 0xa8408e40198026 0xe141c181d502c2 0x5c1a781608043)))) (q (q (q (w 0x14fc00385570152 0x5e34385310022 0xc412382450859 0x5dc010801708d2) (w 0x10bc2d784ab01e2 0x1134227844b08f6 0x4c00d8019091e 0x2a4004854903b6)) (q (w 0x4429f80070aae 0x462009c6870a62 0x94c076807d06f2 0x155c0088009028e) (w 0x5e00a8013000e 0x12ac00b81a70a41 0x155c00484810896 0x1a1c29880110a7e))) (q (q (w 0xd3c0794017800e 0x6600385570012 0x14840a3825300f9 0x31400c8379070e) (w 0x4e0088013002e 0x55c0cd81c902b1 0x90408981a30076 0x7412980ed00ee)) (q (w 0x72413b4017828e 0x68c0dc40198466 0x51c00c8157038e 0xe0c23481428033) (w 0x2c140800d053e 0xdd42a982c901fe 0x6429a815306e6 0x44c0478091011a)))))) (q (q (q (q (q (w 0x155c05480090222 0x14c4008853f000e 0x5c2a481470d0e 0x4c1bc83870a42) (w 0x8c2404019802a 0xe0c1a4846902ba 0x34012829f0186 0xb2407f800b0502)) (q (w 0xdd42a983050142 0x14d40a980c706e6 0xde42ab80a90012 0xb4a006c3870a42) (w 0x6ec063868b0ca2 0x55c119800d0392 0x14fc00c825b04b2 0x1c34385310022))) (q (q (w 0x148400b8549028e 0x540098379070e 0x340628142801b 0x1c2ab80a90012) (w 0x1a1c29880110a7e 0x12040628172801b 0x48400a84b70b1e 0x14fc054800d0012)) (q (w 0x155c34385310022 0x1c2ab834f000e 0x1c1ab8510800f 0x34004816e801b) (w 0x2a002c0050aa6 0x154c2af80930366 0x34004816f006a 0x1c2888223000a)))) (q (q (q (w 0x212009c0110a7e 0x12dc1fd84730182 0x148200ac12100ea 0x541bc8387018e) (w 0x154c049800b015a 0x34004801f02de 0x155c0518223000a 0x14fc00385110026)) (q (w 0x4e42af40058022 0x88c0098557000a 0x4429f80070a22 0x2e0048102800b) (w 0x1600680050ab6 0x1c28883570015 0x11fc20981208017 0x112c000856b0956))) (q (q (w 0x36403480a7089e 0x2741ab8223005e 0x44021853e8003 0x10f2006c0070a22) (w 0x10ec04580af020a 0x14d4004805b020e 0x2741ab8223000a 0x1c28880110a7e)) (q (w 0x3c0a2401381a2 0x2c4077811d0242 0x112c21f842f0956 0x3e1ab8223089e) (w 0x3420184010025 0x406a800f00f2 0x14c404e80050a6a 0x1c28880110a7e))))) (q (q (w 0x1cc00140018012 0xcc02d844108a2 0xfc04381a108e2 0x42a4801d03a6) (w 0x14d40048531013a 0x4429f8223000a 0x1484003851106ae 0x156c071800b0ab6)) (w 0x5b2000c5210016 0x144400083570012 0xe 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2014478 : (runProg 5 (evenMask 217) (s2014478,get4 s2014478 0) p2014478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h53 h55 h59 h61 h71 h75 h95 h117 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u96 := (R (R (R Z4074 u32 32) u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u56 := (R (R (R Z4158 u53 53) u117 117) u120 120)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have u62 := (R (R (R Z4161 u53 53) u117 117) u126 126)
  have good : Claims4 f s2014478 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1328 82),(R u62 (R u60 Z2977 60) 62),(R u1 Z8 1)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3613,(R u65 Z450 65)⟩,⟨Z670,(R (R Z2058 u112 112) u120 120),Z3918,Z670⟩,⟨(R u82 Z999 82),(R u48 Z2333 48),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨Z159,(R u60 Z1403 60),Z3318,Z159⟩,⟨Z520,(R u34 Z1800 34),Z3733,Z520⟩,⟨Z749,(R u34 Z2122 34),(R (R Z3956 u53 53) u117 117),Z749⟩,⟨(R u82 Z1107 82),(R u63 Z2402 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),Z3437,(R u65 Z238 65)⟩,⟨(R Z615 u75 75),(R (R Z1875 u33 33) u53 53),Z3826,(R Z615 u75 75)⟩,⟨(R u96 Z809 96),(R Z2195 u59 59),Z4053,(R u96 Z809 96)⟩,⟨(R u56 Z1189 56),(R (R Z2642 u119 119) u123 123),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z378,(R u63 Z1568 63),Z3536,Z378⟩,⟨Z647,(R Z1979 u55 55),Z3881,Z647⟩,⟨(R Z941 u17 17),Z2276,Z4155,(R Z941 u17 17)⟩,⟨Z1264,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1342,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u65 Z28 65)⟩,⟨Z472,Z1777,Z3637,Z472⟩,⟨Z697,Z2074,Z3928,Z697⟩,⟨(R u82 Z1011 82),Z2362,(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1423,Z3325,Z185⟩,⟨Z531,(R u34 Z1815 34),Z3756,Z531⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),(R u98 Z2145 98),Z3965,(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),(R (R u48 Z2460 48) u64 64),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z281,(R u62 Z1510 62),Z3458,Z281⟩,⟨Z622,Z1893,Z3833,Z622⟩,⟨(R u96 Z817 96),Z2223,(R (R Z4060 u53 53) u117 117),(R u96 Z817 96)⟩,⟨(R u96 Z1213 96),Z2647,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R Z402 u71 71),(R u63 Z1573 63),Z3553,(R Z402 u71 71)⟩,⟨Z652,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3885,Z652⟩,⟨Z952,(R Z2300 u61 61),Z952,Z952⟩,⟨Z1273,Z2912,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R u62 Z3194 62),(R u1 Z99 1)⟩,⟨Z498,Z1789,Z3661,Z498⟩,⟨Z720,Z2096,(R (R Z3935 u53 53) u117 117),Z720⟩,⟨(R (R Z1046 u17 17) u53 53),(R (R Z2379 u112 112) u126 126),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1432 96),Z3335,(R u1 Z195 1)⟩,⟨Z590,(R u98 Z1829 98),Z3761,Z590⟩,⟨(R u48 Z786 48),(R u98 Z2154 98),(R (R Z3976 u53 53) u117 117),(R u48 Z786 48)⟩,⟨(R Z1153 u55 55),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z307,(R u96 Z1528 96),Z3465,Z307⟩,⟨Z630,(R u34 Z1917 34),Z3860,Z630⟩,⟨(R u82 Z906 82),(R u48 Z2230 48),Z4108,(R u82 Z906 82)⟩,⟨(R Z1231 u120 120),(R u60 (R u56 Z2665 56) 60),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R u128 (R u96 Z1650 96) 128),Z3578,(R u1 Z408 1)⟩,⟨Z657,(R u48 Z2016 48),Z3897,Z657⟩,⟨Z963,(R (R Z2323 u111 111) u125 125),Z963,Z963⟩,⟨(R Z1282 u81 81),Z2958,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u65 Z118 65)⟩,⟨Z515,(R Z1794 u97 97),Z3716,Z515⟩,⟨Z724,Z2109,Z3949,Z724⟩,⟨Z1063,(R u63 (R u48 Z2392 48) 63),Z1063,Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R Z1473 u61 61),Z3399,(R u65 Z225 65)⟩,⟨Z611,(R u98 Z1840 98),Z3765,Z611⟩,⟨(R u48 Z795 48),Z2170,Z4039,(R u48 Z795 48)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2619 u55 55) u59 59),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z315,(R u96 Z1538 96),Z3495,Z315⟩,⟨Z634,(R u98 Z1942 98),Z3873,Z634⟩,⟨Z917,Z2253,Z4127,Z917⟩,⟨Z1247,(R u62 (R u56 Z2768 56) 62),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z426 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3589,(R u1 Z426 1)⟩,⟨Z663,(R u56 (R u48 Z2028 48) 56),Z3908,Z663⟩,⟨(R u18 Z981 18),Z2329,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1329 82),(R u62 (R u60 Z2978 60) 62),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z452 65),Z1746,Z3620,(R u65 Z452 65)⟩,⟨Z677,(R (R Z2063 u112 112) u120 120),Z3919,Z677⟩,⟨(R u82 Z1000 82),(R u62 (R u48 Z2341 48) 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R u60 Z1404 60),Z3319,Z172⟩,⟨Z522,(R u34 Z1801 34),Z3735,Z522⟩,⟨Z750,(R u34 Z2125 34),Z3958,Z750⟩,⟨(R u82 Z1108 82),(R (R u48 Z2456 48) u64 64),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),Z3439,(R u65 Z239 65)⟩,⟨(R Z616 u75 75),Z1880,Z3829,(R Z616 u75 75)⟩,⟨(R u96 Z811 96),(R (R (R Z2219 u75 75) u111 111) u123 123),Z4054,(R u96 Z811 96)⟩,⟨(R u56 Z1192 56),(R Z2644 u123 123),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z391,(R u63 Z1569 63),Z3540,Z391⟩,⟨Z648,(R Z1982 u55 55),Z3882,Z648⟩,⟨Z948,Z2285,(R (R Z4159 u53 53) u117 117),Z948⟩,⟨Z1265,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1364 u59 59),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z484 u2 2),Z1778,Z3639,(R Z484 u2 2)⟩,⟨Z714,Z2076,Z3929,Z714⟩,⟨Z1023,Z2364,Z1023,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1425 96),Z3327,(R Z190 u66 66)⟩,⟨Z565,(R u98 Z1826 98),Z3758,Z565⟩,⟨Z777,(R u98 Z2148 98),Z3969,Z777⟩,⟨Z1126,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z1126,Z1126⟩⟩,⟨⟨Z287,(R u62 Z1519 62),Z3460,Z287⟩,⟨Z625,(R (R Z1901 u97 97) u117 117),Z3835,Z625⟩,⟨(R u96 Z820 96),(R u48 Z2224 48),Z4062,(R u96 Z820 96)⟩,⟨(R u96 Z1216 96),(R u60 (R u56 Z2652 56) 60),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R Z403 u71 71),(R u128 (R u96 Z1645 96) 128),Z3572,(R Z403 u71 71)⟩,⟨Z653,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3886,Z653⟩,⟨Z960,Z2309,Z960,Z960⟩,⟨Z1274,(R (R Z2933 u59 59) u61 61),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R u62 Z3196 62),(R u1 Z100 1)⟩,⟨(R Z509 u66 66),Z1790,Z3680,(R Z509 u66 66)⟩,⟨Z721,Z2102,Z3937,Z721⟩,⟨Z1051,(R u63 (R u48 Z2385 48) 63),Z1051,Z1051⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1437 96),Z3337,(R u1 Z205 1)⟩,⟨Z591,(R u98 Z1836 98),Z3762,Z591⟩,⟨Z788,(R u98 Z2157 98),Z4017,Z788⟩,⟨(R Z1154 u55 55),Z2594,(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z308,(R u96 Z1529 96),Z3467,Z308⟩,⟨Z631,(R u34 Z1918 34),Z3861,Z631⟩,⟨(R u82 Z907 82),(R u60 (R u48 Z2235 48) 60),(R (R Z4109 u53 53) u117 117),(R u82 Z907 82)⟩,⟨Z1235,(R u56 Z2666 56),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z411 1),(R u128 (R u96 Z1651 96) 128),Z3579,(R u1 Z411 1)⟩,⟨Z658,(R u56 (R u48 Z2019 48) 56),Z3902,Z658⟩,⟨(R Z966 u81 81),(R (R Z2325 u111 111) u125 125),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1285 u81 81),(R (R Z2959 u123 123) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,(R u63 Z3246 63),(R u65 Z130 65)⟩,⟨Z517,(R Z1795 u97 97),Z3719,Z517⟩,⟨Z735,(R Z2112 u97 97),Z3950,Z735⟩,⟨(R (R Z1072 u81 81) u117 117),(R u63 Z2394 63),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1490,Z3412,(R u65 Z226 65)⟩,⟨(R Z612 u75 75),Z1852,Z3773,(R Z612 u75 75)⟩,⟨Z805,(R Z2191 u59 59),Z4040,Z805⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2623,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z317,(R u96 Z1540 96),Z3496,Z317⟩,⟨Z643,(R u98 Z1949 98),Z3874,Z643⟩,⟨Z922,Z2258,(R (R Z4128 u53 53) u117 117),Z922⟩,⟨Z1248,(R (R (R (R Z2800 u114 114) u117 117) u120 120) u126 126),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1735 98),Z3591,(R u65 Z437 65)⟩,⟨Z664,(R u56 (R u48 Z2031 48) 56),Z3912,Z664⟩,⟨(R u18 Z983 18),(R u48 Z2330 48),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z2965,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,(R (R (R Z3012 u114 114) u124 124) u126 126),(R u65 Z24 65)⟩,⟨Z460,Z1763,Z3632,Z460⟩,⟨Z694,Z2064,Z3923,Z694⟩,⟨(R u82 Z1009 82),(R u62 (R u48 Z2343 48) 62),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨Z176,(R Z1415 u32 32),Z3321,Z176⟩,⟨Z524,(R u34 Z1810 34),Z3737,Z524⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z2135 34),Z3963,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R u48 Z2458 48) u64 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z275,(R u62 Z1507 62),Z3445,Z275⟩,⟨Z618,Z1882,Z3830,Z618⟩,⟨Z814,(R (R (R Z2221 u75 75) u111 111) u123 123),Z4055,Z814⟩,⟨(R u56 Z1201 56),(R (R Z2645 u119 119) u123 123),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z398,(R u63 Z1571 63),Z3542,Z398⟩,⟨Z650,(R Z1983 u55 55),Z3883,Z650⟩,⟨Z950,(R Z2297 u61 61),Z950,Z950⟩,⟨Z1267,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1267,Z1267⟩⟩⟩,⟨⟨⟨Z88,(R Z1366 u59 59),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z88⟩,⟨Z486,Z1780,Z3641,Z486⟩,⟨Z715,(R Z2088 u33 33),Z3930,Z715⟩,⟨Z1025,(R (R Z2376 u112 112) u126 126),Z1025,Z1025⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1426 96),Z3328,(R Z191 u66 66)⟩,⟨Z587,(R u98 Z1827 98),Z3759,Z587⟩,⟨(R u48 Z781 48),(R u98 Z2151 98),Z3970,(R u48 Z781 48)⟩,⟨Z1129,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z1129,Z1129⟩⟩,⟨⟨Z288,(R u62 Z1520 62),Z3462,Z288⟩,⟨Z627,(R (R Z1903 u97 97) u117 117),Z3854,Z627⟩,⟨(R u18 Z894 18),(R u48 Z2228 48),Z4103,(R u18 Z894 18)⟩,⟨(R u96 Z1222 96),(R u56 Z2653 56),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R Z404 u71 71),(R u128 (R u96 Z1647 96) 128),Z3574,(R Z404 u71 71)⟩,⟨Z654,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3895,Z654⟩,⟨Z961,Z2311,Z961,Z961⟩,⟨Z1277,(R (R Z2934 u59 59) u61 61),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u1 Z101 1)⟩,⟨(R Z510 u66 66),Z1791,Z3686,(R Z510 u66 66)⟩,⟨Z722,Z2103,Z3940,Z722⟩,⟨Z1052,(R u63 (R u48 Z2388 48) 63),Z1052,Z1052⟩⟩,⟨⟨(R u1 Z211 1),(R Z1470 u61 61),Z3339,(R u1 Z211 1)⟩,⟨Z605,(R u98 Z1837 98),Z3763,Z605⟩,⟨(R u48 Z790 48),(R u98 Z2160 98),(R (R Z4029 u53 53) u117 117),(R u48 Z790 48)⟩,⟨(R Z1155 u55 55),(R (R Z2615 u55 55) u59 59),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z310,Z1532,Z3488,Z310⟩,⟨Z632,(R u98 Z1932 98),Z3866,Z632⟩,⟨(R u82 Z910 82),(R u60 (R u48 Z2240 48) 60),Z4111,(R u82 Z910 82)⟩,⟨Z1236,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z421 1),(R u128 (R u96 Z1652 96) 128),Z3585,(R u1 Z421 1)⟩,⟨Z659,(R u48 Z2020 48),Z3906,Z659⟩,⟨(R Z967 u81 81),(R (R Z2326 u111 111) u125 125),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1286 u81 81),(R (R Z2960 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z146,(R u60 Z1398 60),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z146⟩,⟨Z518,(R Z1796 u97 97),Z3722,Z518⟩,⟨Z747,(R Z2114 u97 97),Z3951,Z747⟩,⟨Z1076,(R u63 Z2398 63),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),Z3432,(R u65 Z227 65)⟩,⟨(R Z613 u75 75),Z1854,Z3774,(R Z613 u75 75)⟩,⟨(R u96 Z806 96),Z2192,Z4044,(R u96 Z806 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2636,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z320,(R Z1551 u126 126),Z3500,Z320⟩,⟨Z645,Z1958,Z3875,Z645⟩,⟨Z934,(R (R Z2270 u112 112) u124 124),Z4130,Z934⟩,⟨(R Z1256 u17 17),(R u56 Z2871 56),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),Z3595,(R u65 Z440 65)⟩,⟨Z667,Z2041,(R (R Z3913 u53 53) u117 117),Z667⟩,⟨(R u82 Z997 82),(R u48 Z2331 48),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R u62 (R u60 Z2966 60) 62),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R (R (R Z3017 u114 114) u124 124) u126 126),(R u65 Z25 65)⟩,⟨Z471,(R Z1768 u33 33),Z3633,Z471⟩,⟨Z695,Z2071,Z3924,Z695⟩,⟨(R u82 Z1010 82),(R u62 (R u48 Z2345 48) 62),(R u82 Z1010 82),(R u82 Z1010 82)⟩⟩,⟨⟨Z184,(R u96 Z1421 96),Z3324,Z184⟩,⟨Z529,(R u34 Z1812 34),Z3739,Z529⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),(R u34 Z2137 34),Z3964,(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R u48 Z2459 48) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z276,(R u62 Z1509 62),Z3456,Z276⟩,⟨Z621,Z1887,Z3831,Z621⟩,⟨(R u96 Z815 96),(R (R (R Z2222 u75 75) u111 111) u123 123),Z4059,(R u96 Z815 96)⟩,⟨(R u96 Z1210 96),(R (R Z2646 u119 119) u123 123),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R Z400 u71 71),(R u63 Z1572 63),Z3543,(R Z400 u71 71)⟩,⟨Z651,(R (R Z2006 u71 71) u111 111),Z3884,Z651⟩,⟨Z951,(R Z2299 u61 61),Z951,Z951⟩,⟨Z1268,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1367 u59 59),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u1 Z91 1)⟩,⟨Z497,Z1781,Z3644,Z497⟩,⟨Z718,Z2093,Z3934,Z718⟩,⟨Z1037,(R (R Z2378 u112 112) u126 126),Z1037,Z1037⟩⟩,⟨⟨Z194,Z1428,Z3333,Z194⟩,⟨Z588,(R u98 Z1828 98),Z3760,Z588⟩,⟨(R u48 Z784 48),(R u98 Z2152 98),Z3971,(R u48 Z784 48)⟩,⟨Z1141,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z1141,Z1141⟩⟩,⟨⟨Z304,(R u96 Z1527 96),Z3463,Z304⟩,⟨Z628,(R u34 Z1916 34),Z3858,Z628⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u60 (R u48 Z2229 48) 60),Z4104,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1225 96),(R u60 (R u56 Z2664 56) 60),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z405,(R u128 (R u96 Z1648 96) 128),Z3575,Z405⟩,⟨Z656,Z2011,Z3896,Z656⟩,⟨Z962,Z2320,Z962,Z962⟩,⟨Z1280,(R (R Z2935 u59 59) u61 61),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u1 Z104 1)⟩,⟨Z513,Z1792,Z3697,Z513⟩,⟨Z723,Z2106,Z3945,Z723⟩,⟨Z1057,(R u63 (R u48 Z2390 48) 63),Z1057,Z1057⟩⟩,⟨⟨(R u1 Z212 1),(R Z1471 u61 61),Z3341,(R u1 Z212 1)⟩,⟨Z607,(R u98 Z1839 98),Z3764,Z607⟩,⟨(R u48 Z792 48),(R u98 Z2161 98),Z4038,(R u48 Z792 48)⟩,⟨Z1156,(R (R Z2616 u55 55) u59 59),Z1156,Z1156⟩⟩,⟨⟨Z314,Z1534,Z3493,Z314⟩,⟨Z633,(R u98 Z1936 98),Z3868,Z633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u60 (R u48 Z2242 48) 60),(R (R Z4119 u53 53) u117 117),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1242,(R u62 (R u56 Z2767 56) 62),Z1242,Z1242⟩⟩,⟨⟨(R u1 Z424 1),(R u96 (R Z1653 u95 95) 96),Z3586,(R u1 Z424 1)⟩,⟨Z660,(R u56 (R u48 Z2025 48) 56),Z3907,Z660⟩,⟨(R u18 Z972 18),(R (R Z2328 u111 111) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1287 u81 81),(R (R Z2961 u123 123) u125 125),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨Z158,Z1402,Z3317,Z158⟩,⟨Z519,Z1799,Z3724,Z519⟩,⟨Z748,(R Z2115 u97 97),Z3955,Z748⟩,⟨(R u82 Z1103 82),(R u63 Z2401 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),Z3434,(R u65 Z237 65)⟩,⟨(R Z614 u75 75),Z1867,Z3787,(R Z614 u75 75)⟩,⟨Z808,(R Z2193 u59 59),(R (R Z4045 u53 53) u117 117),Z808⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z1182,Z1182⟩⟩,⟨⟨Z365,(R u63 Z1566 63),Z3525,Z365⟩,⟨Z646,Z1965,Z3880,Z646⟩,⟨Z935,(R (R Z2275 u112 112) u124 124),(R (R Z4153 u53 53) u117 117),Z935⟩,⟨Z1262,(R u56 Z2872 56),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1739 98),Z3596,(R u65 Z449 65)⟩,⟨Z668,Z2044,Z3915,Z668⟩,⟨(R u82 Z998 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u60 Z2969 60),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2014478 ok2014478)
