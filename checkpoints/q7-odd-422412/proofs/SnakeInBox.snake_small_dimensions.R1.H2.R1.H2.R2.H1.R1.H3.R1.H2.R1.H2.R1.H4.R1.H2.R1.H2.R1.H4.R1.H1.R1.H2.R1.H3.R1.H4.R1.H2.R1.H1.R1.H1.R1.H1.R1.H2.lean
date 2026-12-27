import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133055940280416) (lf 141838208024582) (lf 141838208024582)) (lf 62125695688745) (lf 53332287348761) (lf 3359007)) (node (lf 30238650343447) (lf 12685058197) (lf 778327) (lf 3408207)) (node (lf 10551960966121102983182) (lf 35738221977629) (lf 16108069036) (lf 3424633)) (node (lf 10846928735012546469894) (lf 6241755211) (lf 13872528070710125068344) (lf 123155906297886))) (node (node (lf 80396297311661228071944203) (lf 97318524493969) (lf 1117015867454570648) (lf 3162411)) (node (lf 117659959230615) (lf 35737953558553) (lf 123709823844560) (lf 3391835)) (node (lf 35736342749209) (lf 106115557138589) (lf 132506990543024) (lf 83572547584016)) (node (lf 12416524455) (lf 5436448785) (lf 139104664527069) (lf 123157516910646))) (node (node (lf 3154239499) (lf 32439150206995) (lf 1794202) (lf 3359031)) (node (lf 50031738724379) (lf 106115288719513) (lf 66528037642343) (lf 3342691)) (node (lf 88521357631641) (lf 11806492703664302850080) (lf 66528306159669) (lf 86871619387416)) (node (lf 10994520702001000833034) (lf 63227757764691) (lf 8658034785) (lf 1572928))) (node (node (lf 114910844559497) (lf 133053390700723) (lf 68725718491165) (lf 3178813)) (node (lf 119859250954395) (lf 1414163272302936090) (lf 7315480619) (lf 3375473)) (node (lf 123708011454617) (lf 6912794631) (lf 2040023) (lf 105563585773596)) (node (lf 25841409253391) (lf 7852499029) (lf 3514795) (lf 2064508)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 53332287332377) (lf 3490079)) (node (lf 47830836371475) (lf 31339772796967) (lf 53332555800657) (lf 3162451)) (node (lf 88521357615247) (lf 68723570810909) (lf 62129722499121) (lf 3219847)) (node (lf 127005875364007) (lf 7315628109) (lf 16712016089) (lf 136350046027806))) (node (node (lf 11543904397) (lf 132503030849681) (lf 51133398278219) (lf 3408175)) (node (lf 48932092911641) (lf 35737953542169) (lf 1013430876934635680) (lf 3539291)) (node (lf 53330676293663) (lf 139101174472861) (lf 64329148555315) (lf 102264245534736)) (node (lf 15637815465) (lf 6510223377) (lf 139104597410012) (lf 136351656640566))) (node (node (lf 3154370575) (lf 63225878470707) (lf 68725987057755) (lf 3506487)) (node (lf 50029859659787) (lf 106115288604825) (lf 66527500754985) (lf 3506535)) (node (lf 88521357598865) (lf 106115288670369) (lf 66528305913909) (lf 1245208)) (node (lf 7315234859) (lf 50033618214931) (lf 8657838145) (lf 126456722931776))) (node (node (lf 3422740499) (lf 3557187605) (lf 139103053766813) (lf 3375425)) (node (lf 121506840682651) (lf 12617998514) (lf 199018852991018) (lf 3506545)) (node (lf 1417385) (lf 5973286983) (lf 1990839) (lf 123155772080156)) (node (lf 1360112928808026126) (lf 48934106488855) (lf 3391755) (lf 131955757547606)))) (node (node (node (node (lf 22541666230281) (lf 136355548954736) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 66526963769369) (lf 3195173)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 106390194929471084095537232) (lf 3359063)) (node (lf 87971601760398) (lf 106115557187757) (lf 13577380161132188991536) (lf 3441021)) (node (lf 1384489) (lf 5033746447) (lf 1121530463204868280) (lf 131953073193006))) (node (node (lf 1140973579) (lf 106114751733905) (lf 12765570287955625000986) (lf 3522863)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 57731273482311) (lf 3375457)) (node (lf 35736342732817) (lf 1581121) (lf 1666395641519816754) (lf 119856431841296)) (node (lf 32438747504683) (lf 62127843418129) (lf 1139544861982818492) (lf 117660227125306))) (node (node (lf 11678236815) (lf 11289920815357093109778) (lf 51133398229021) (lf 3309881)) (node (lf 85232590831888008332066826) (lf 9150418326558640242840) (lf 13282196222757367775272) (lf 3391851)) (node (lf 123705863954577) (lf 106115489988768) (lf 139104933028083) (lf 126454038577176)) (node (lf 12685025453) (lf 12470512451469814947858) (lf 3227907) (lf 138551351017536))) (node (node (lf 5570453523) (lf 7852236853) (lf 138553499295900) (lf 3178821)) (node (lf 6936696433977169445004) (lf 1548349) (lf 7584194637) (lf 3506547)) (node (lf 1368103) (lf 7047159881) (lf 1117025763931635894) (lf 136349911810076)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 3277077) (lf 123159932829786)))) (node (node (node (node (lf 5033287691) (lf 138555109113976) (lf 5033287691) (lf 5033287691)) (lf 106114751783085) (lf 123709622509721) (lf 3326245)) (node (lf 100615985504407) (lf 1515577) (lf 123709890961617) (lf 3490135)) (node (lf 18144022470673) (lf 139100906021045) (lf 132507057660081) (lf 3441023)) (node (lf 3825606697) (lf 1504253957554880526) (lf 14020102025498824900700) (lf 105565330604086))) (node (node (lf 2080514063) (lf 8855301943827363070096) (lf 14765744282) (lf 3277107)) (node (lf 17044376608779) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 3514795)) (node (lf 53328528744465) (lf 35737953509409) (lf 16376553650) (lf 133050571571216)) (node (lf 32438747488267) (lf 132506252353681) (lf 8658067569) (lf 131953878499386))) (node (node (lf 82208726765350394861289480) (lf 102266796671155) (lf 68725987057741) (lf 3440955)) (node (lf 120409073885339) (lf 33539064422427) (lf 136905372803241) (lf 3178861)) (node (lf 106113677893777) (lf 5839069255) (lf 138554908754100) (lf 138548666662936)) (node (lf 15906349229) (lf 7852433491) (lf 3326211) (lf 1884262))) (node (node (lf 12080873621) (lf 16443154611) (lf 6510338079) (lf 3293509)) (node (lf 18144022454287) (lf 68723839311931) (lf 68727060930637) (lf 3342709)) (node (lf 30239724199943) (lf 6107521035) (lf 66528305946681) (lf 105563719991326)) (node (lf 26941189365777) (lf 53332287348821) (lf 3162395) (lf 136354072559706))))) (node (node (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 66526426882121) (lf 3408159)) (node (lf 47830836387863) (lf 16443220149) (lf 6376054815) (lf 3440975)) (node (lf 10551960966121102950414) (lf 68723839311925) (lf 16913375404) (lf 3449251)) (node (lf 10847144907794660253702) (lf 7315497035) (lf 13872528070709319761976) (lf 126454441230366))) (node (node (lf 15944059559947) (lf 132503030849705) (lf 136354006220952) (lf 3244331)) (node (lf 1253401) (lf 66524816023607) (lf 123709823844512) (lf 3440987)) (node (lf 53328528793625) (lf 139101174472885) (lf 132506722107568) (lf 85771570872336)) (node (lf 15637749927) (lf 6510223433) (lf 139104664527037) (lf 126456051843126))) (node (node (lf 25840603750407) (lf 63225878454323) (lf 1810525) (lf 3408183)) (node (lf 32437673615379) (lf 136902151184567) (lf 62129454243913) (lf 3408231)) (node (lf 88521357631633) (lf 106115557171377) (lf 68727329415221) (lf 100065759117336)) (node (lf 1417261) (lf 63228026200147) (lf 8658034753) (lf 117660629778496))) (node (node (lf 6493974569610265067656) (lf 1482805) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 1286173) (lf 1414162721943142426) (lf 6644391979) (lf 3441009)) (node (lf 123708011454609) (lf 56630687883271) (lf 2039991) (lf 1277980)) (node (lf 1360113478899417126) (lf 1761367) (lf 3547567) (lf 119861129461846)))) (node (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 66526426865689) (lf 3522847)) (node (lf 47832446984211) (lf 31339772796951) (lf 53332555800609) (lf 3277139)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 70926084153393) (lf 3375485)) (node (lf 100067236446375) (lf 5436432455) (lf 16712016057) (lf 138549069316126))) (node (node (lf 11544002701) (lf 106114751766673) (lf 51133398278171) (lf 3440943)) (node (lf 84628054252200188107210772) (lf 66524816023605) (lf 7718363235) (lf 3244381)) (node (lf 18143888220177) (lf 139100905971869) (lf 64329148424243) (lf 105562780467216)) (node (lf 12416524425) (lf 7583965201) (lf 139104597409980) (lf 138550679928886))) (node (node (lf 96217938927759) (lf 63225610002451) (lf 53332555816989) (lf 3522871)) (node (lf 50031738740763) (lf 136902151184553) (lf 66528037642313) (lf 3211625)) (node (lf 106113677910169) (lf 869298094524989600) (lf 13724918087124272185396) (lf 117657945423896)) (node (lf 4094042157) (lf 63227757748243) (lf 3162371) (lf 131954281152576))) (node (node (lf 5570224147) (lf 7852171315) (lf 139103322218653) (lf 3408193)) (node (lf 103914386186389) (lf 103366643826842) (lf 199018181902378) (lf 3359091)) (node (lf 1482921) (lf 7047028807) (lf 1892567) (lf 126454307012636)) (node (lf 96768768655502) (lf 47834326425623) (lf 3490065) (lf 133055269191766)))) (node (node (node (node (lf 11275468937) (lf 138554572243056) (lf 11275468937) (lf 11275468937)) (lf 62126769446929) (lf 66526426767385) (lf 3227941)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 106390194929471084095537184) (lf 3408215)) (node (lf 87421510402190) (lf 106115557187741) (lf 13577380161132188794928) (lf 3359103)) (node (lf 3288670247) (lf 1504253957957566534) (lf 2072701) (lf 136351119769646))) (node (node (lf 17043571204103) (lf 132504104607913) (lf 12765570287955624935450) (lf 3178801)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 1612345848116297798) (lf 3408225)) (node (lf 53328528777233) (lf 35738222010417) (lf 1666395641519685682) (lf 123154966773776)) (node (lf 25841543503883) (lf 62128917192777) (lf 1056863) (lf 119859250413626))) (node (node (lf 1187857) (lf 102816619602099) (lf 68725718605853) (lf 3326265)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 13282196226605859799080) (lf 3441003)) (node (lf 123708011454623) (lf 106115221553312) (lf 139104664576181) (lf 131951596797976)) (node (lf 11879686285) (lf 12470512453668838203410) (lf 3260675) (lf 1753174))) (node (node (lf 46732801122323) (lf 93091568025198314593337364) (lf 6510338139) (lf 3195205)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 7584194605) (lf 3178869)) (node (lf 30239724216359) (lf 6107537483) (lf 2039929) (lf 138548935098396)) (node (lf 11745411214) (lf 12617996332616565440534) (lf 3162391) (lf 126458467762266)))) (node (node (node (lf 2885902347) (lf 97318524526737) (lf 136903762043033) (lf 3162407)) (node (lf 118208171548823) (lf 35737953558581) (lf 123709890961569) (lf 3539287)) (node (lf 35736342749213) (lf 103916399599773) (lf 132506789224625) (lf 3473791)) (node (lf 7046832169) (lf 1712209) (lf 14020102025498824900668) (lf 1490998))) (node (node (lf 3154255887) (lf 1466419) (lf 14765744282) (lf 3309875)) (node (lf 32437673631771) (lf 94300641436780481642561560) (lf 15638257831) (lf 3539297)) (node (lf 53330676293657) (lf 11806492703664571351088) (lf 2007157) (lf 136349106503696)) (node (lf 3959808043) (lf 15034097808) (lf 8658067553) (lf 133053390143546))) (node (node (lf 82209907429036952849072136) (lf 1089973376620331187) (lf 53332555702301) (lf 3473723)) (node (lf 120409073901723) (lf 32439015923739) (lf 131957033582760) (lf 3244397)) (node (lf 123708011454621) (lf 6912811079) (lf 138555110105268) (lf 86871887822876)) (node (lf 1062952877965025420) (lf 5704933397) (lf 3350935) (lf 1966192))) (node (node (lf 1237015) (lf 12685090997) (lf 6376087639) (lf 3342661)) (node (lf 18144022421519) (lf 68723570860085) (lf 68727060930605) (lf 3252619)) (node (lf 56628540203047) (lf 614411) (lf 66527500640313) (lf 1294366)) (node (lf 62125695688749) (lf 66526426882133) (lf 3244315) (lf 138553095848026))))) (node (node (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (lf 62126769446959) (lf 66526426882073) (lf 3440927)) (node (lf 47832447000599) (lf 16443154581) (lf 778271) (lf 3457359)) (node (lf 10551960965571011592206) (lf 68723839311917) (lf 1974385) (lf 3539321)) (node (lf 100617059377319) (lf 6241787981) (lf 16712114409) (lf 131951999451166))) (node (node (lf 24740957921293) (lf 106114751783057) (lf 136354476007576) (lf 3309867)) (node (lf 31337759301641) (lf 66524279136297) (lf 123709823778976) (lf 3473755)) (node (lf 35736342749201) (lf 106115557073053) (lf 1085497268139327664) (lf 86871082516496)) (node (lf 12416589993) (lf 7583965257) (lf 139104664395965) (lf 131953610063926))) (node (node (lf 2080497671) (lf 63225475784723) (lf 53332555817045) (lf 3424567)) (node (lf 50029859659795) (lf 106115288703129) (lf 62129454243881) (lf 3424615)) (node (lf 106113677910173) (lf 106115557171361) (lf 68727597867093) (lf 102264782405656)) (node (lf 3288703019) (lf 63227623530515) (lf 8657969249) (lf 119859653066816))) (node (node (lf 7674638256168252850316) (lf 3825639475) (lf 139103322218715) (lf 3309885)) (node (lf 33537319477275) (lf 103916399648923) (lf 199018853187658) (lf 3457393)) (node (lf 8264866511433774596240) (lf 12027736550504451858438) (lf 1990887) (lf 117658213859356)) (node (lf 1360113478899417102) (lf 48934106587207) (lf 3383707) (lf 123159664394326)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138553901154406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62125695672337) (lf 66526963769417) (lf 3326241)) (node (lf 30238650327047) (lf 30239992635415) (lf 53332555735073) (lf 3293523)) (node (lf 87971601793174) (lf 95509714830349899516968988) (lf 62129454063665) (lf 3391869)) (node (lf 126455515512999) (lf 5436432399) (lf 136905641238745) (lf 100067235512366))) (node (node (lf 1171471) (lf 132504104607917) (lf 51133398212635) (lf 3457327)) (node (lf 84628054252200188107210760) (lf 66524279119897) (lf 194621209362531) (lf 3342685)) (node (lf 35736342732825) (lf 139100905906333) (lf 63228563054643) (lf 1179664)) (node (lf 15637881001) (lf 62128917192781) (lf 139104597278908) (lf 105565599039546))) (node (node (lf 10604380303) (lf 63225878437907) (lf 68725718605909) (lf 3178809)) (node (lf 50031738707987) (lf 136902151184537) (lf 66528037642281) (lf 3309929)) (node (lf 123705863954585) (lf 106115490054320) (lf 13724936101522781667380) (lf 119856968712216)) (node (lf 7315267629) (lf 63228026183699) (lf 3187075) (lf 133053792796736))) (node (node (lf 3422773267) (lf 4094107701) (lf 123160135155868) (lf 3522881)) (node (lf 121508719730843) (lf 12617998490) (lf 1941613) (lf 3391859)) (node (lf 1482925) (lf 5973352521) (lf 1892535) (lf 131951865233436)) (node (lf 11812593830) (lf 12617996333166656897094) (lf 3522833) (lf 136353804124246)))) (node (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 91882494582086001678942224) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 84023517438318590189256710) (lf 1396146124410372118) (lf 106390194929471084095471648) (lf 3424599)) (node (lf 1318945) (lf 139101174472891) (lf 13577380161131920359472) (lf 3383707)) (node (lf 3825541159) (lf 1504253957957566478) (lf 68727329366109) (lf 138550143057966))) (node (node (lf 1140973575) (lf 132504104607889) (lf 12765570287405265141786) (lf 3211569)) (node (lf 1269787) (lf 66524279021593) (lf 1612345848116297766) (lf 3440993)) (node (lf 53330676293661) (lf 35738222010401) (lf 1666395090623021106) (lf 126453501706256)) (node (lf 3154485291) (lf 62127843385361) (lf 25636634718) (lf 123157785346106))) (node (node (lf 44532435656719) (lf 133603213615283) (lf 68725987057749) (lf 3359035)) (node (lf 102815008792731) (lf 33539064487979) (lf 136905372803303) (lf 3457387)) (node (lf 106113677893785) (lf 630857) (lf 139104933028021) (lf 133051108442136)) (node (lf 15906250925) (lf 5973385299) (lf 3285391) (lf 1785946))) (node (node (lf 10182981059645553156114) (lf 12416622771) (lf 6510338135) (lf 3227973)) (node (lf 1302559) (lf 35738222026797) (lf 8389501005) (lf 3277173)) (node (lf 56628003282983) (lf 630859) (lf 66528306077785) (lf 100066161770526)) (node (lf 1450033) (lf 14497276054) (lf 3211543) (lf 131956025983066)))) (node (node (node (lf 5033385995) (lf 132503030849709) (lf 136904298930329) (lf 3211559)) (node (lf 118209782161559) (lf 66524279136309) (lf 123709890896033) (lf 3211609)) (node (lf 53328528793629) (lf 139100906021037) (lf 132506990739664) (lf 3506559)) (node (lf 7046897705) (lf 6510223437) (lf 14020102025498824769596) (lf 117659958689846))) (node (node (lf 25840603750411) (lf 32439284441139) (lf 14765744282) (lf 3326259)) (node (lf 50029859676187) (lf 106115288719541) (lf 15571148966) (lf 3162467)) (node (lf 53330676293649) (lf 11806492703664571351072) (lf 68727597867123) (lf 138548129792016)) (node (lf 3154468875) (lf 16107839632) (lf 8658067521) (lf 136351925076026))) (node (node (lf 97316511015053) (lf 133053122248883) (lf 68725987057693) (lf 3506491)) (node (lf 102265185861787) (lf 1414163272303001642) (lf 136355080093864) (lf 3342701)) (node (lf 106113677861009) (lf 6912925767) (lf 2040051) (lf 100066027552796)) (node (lf 1433647) (lf 6241853525) (lf 3449251) (lf 1982578))) (node (node (lf 17044108140563) (lf 12416622741) (lf 778331) (lf 3211591)) (node (lf 17044242358287) (lf 68723570860077) (lf 13429788193594314162220) (lf 3375481)) (node (lf 56628003266567) (lf 6107521035) (lf 13872528070710125199448) (lf 117658348077086)) (node (lf 35737416622121) (lf 53332287348809) (lf 3277083) (lf 126458870415456))))) (node (node (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 62125695688721) (lf 66526963769429) (lf 3473695)) (node (lf 30238650327059) (lf 1499191) (lf 1843297) (lf 3490127)) (node (lf 88521357615255) (lf 68723839311901) (lf 62129722695729) (lf 3187075)) (node (lf 127005338443943) (lf 7315529805) (lf 16712114361) (lf 133051511095326))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 1794139) (lf 3359023)) (node (lf 48929945346057) (lf 66524279136281) (lf 123709555343520) (lf 3490139)) (node (lf 53328528793617) (lf 139101174472877) (lf 1990771) (lf 100065222246416)) (node (lf 11879653513) (lf 7584096337) (lf 139104127525053) (lf 133053121708086))) (node (node (lf 3154239495) (lf 32439284424723) (lf 53332555817037) (lf 3473719)) (node (lf 32437673615371) (lf 136902151184565) (lf 66527500755017) (lf 3457383)) (node (lf 123705863954589) (lf 106115557105825) (lf 68727597867061) (lf 105563317338136)) (node (lf 4094009387) (lf 63228026216531) (lf 8657969217) (lf 123158187999296))) (node (node (lf 1812127763) (lf 4094074931) (lf 123709890977949) (lf 3350935)) (node (lf 51131384569883) (lf 103366643826842) (lf 199018853187626) (lf 3482023)) (node (lf 160532187676712) (lf 5436416071) (lf 1990871) (lf 119857237147676)) (node (lf 1360113478899384334) (lf 48934106587159) (lf 3424519) (lf 126458199326806)))) (node (node (node (node (lf 13745036271623) (lf 133057014022256) (lf 13745036271623) (lf 13745036271623)) (lf 35737416572945) (lf 53332287234073) (lf 3178789)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 53332287299617) (lf 3342675)) (node (lf 87971601793166) (lf 106115557187765) (lf 13577380161132188991568) (lf 3416479)) (node (lf 126456052383911) (lf 5436399631) (lf 136905641107641) (lf 1425454))) (node (node (lf 17043571204107) (lf 132503030833297) (lf 12765570287955625001034) (lf 3506479)) (node (lf 6789122479188201341064) (lf 35737953443865) (lf 1892455) (lf 3318163)) (node (lf 53328528777241) (lf 9298010295745849426076) (lf 1666395641519816786) (lf 117657408552976)) (node (lf 15637749897) (lf 53331750395921) (lf 139104060407996) (lf 1523770))) (node (node (lf 11678122127) (lf 11289668611578937106450) (lf 68725718605901) (lf 3211577)) (node (lf 50031738707979) (lf 7084382990303170461848) (lf 13282160193960348811304) (lf 3342697)) (node (lf 106113677910161) (lf 106115490054304) (lf 13724936103172250435636) (lf 123155503644696)) (node (lf 7315365933) (lf 12470404365078758055954) (lf 3195139) (lf 136352327729216))) (node (node (lf 5570256915) (lf 7852204085) (lf 138553297944732) (lf 3547567)) (node (lf 121508719730837) (lf 12550815898) (lf 8389533805) (lf 3424627)) (node (lf 12081004712) (lf 7047094345) (lf 1761463) (lf 133051376877596)) (node (lf 11812593806) (lf 12617996333166656897046) (lf 3178773) (lf 138552827412566)))) (node (node (node (node (lf 2885804043) (lf 138554706460786) (lf 2885804043) (lf 2885804043)) (lf 91882494649641645356941328) (lf 136904298930391) (lf 3309861)) (node (lf 84023517546404981246148614) (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3473751)) (node (lf 18144022470681) (lf 103916399665309) (lf 132507057856689) (lf 3408255)) (node (lf 7046766631) (lf 1504253957957533710) (lf 68727329235005) (lf 102266795671606))) (node (node (lf 25840603766799) (lf 8855234388183685070992) (lf 1802459) (lf 3244337)) (node (lf 17044376608787) (lf 94298575369917379513745432) (lf 1612345848116068390) (lf 3490145)) (node (lf 35736342700049) (lf 35738221944865) (lf 16443662515) (lf 131951059927056)) (node (lf 3959791659) (lf 62128917192721) (lf 8658067577) (lf 126456320278586))) (node (node (lf 44533509398543) (lf 133603213631667) (lf 53332555767837) (lf 3391803)) (node (lf 120407194837147) (lf 33539064487963) (lf 132506789404841) (lf 3506539)) (node (lf 123705863938201) (lf 178126521466952) (lf 136355885498548) (lf 136349643374616)) (node (lf 12684992653) (lf 6241820755) (lf 3293443) (lf 1835104))) (node (node (lf 12080840853) (lf 12685058227) (lf 794719) (lf 3260741)) (node (lf 18144022454295) (lf 35738222026781) (lf 8389500973) (lf 3309941)) (node (lf 56628540153895) (lf 745547) (lf 66528306077753) (lf 102265185058846)) (node (lf 35737416622125) (lf 1777753) (lf 3424537) (lf 133055537627226)))) (node (node (node (lf 5033517067) (lf 106114751783081) (lf 123159866687640) (lf 3309863)) (node (lf 118209782210711) (lf 35737953558569) (lf 123709622460577) (lf 3359067)) (node (lf 18144022437905) (lf 139100906021021) (lf 132506990739632) (lf 3539327)) (node (lf 11879653543) (lf 7583965261) (lf 14020102025498287898684) (lf 119858981978166))) (node (node (lf 2080497675) (lf 63225610018867) (lf 14765744282) (lf 3391797)) (node (lf 50029725442067) (lf 106115288719529) (lf 1908841) (lf 3309923)) (node (lf 87046200935750735069642768) (lf 11806492703664571285536) (lf 66528306159701) (lf 85772107743256)) (node (lf 3959775243) (lf 50033618231379) (lf 8658034801) (lf 138550948364346))) (node (node (lf 97316511015049) (lf 133053390684339) (lf 68725718556701) (lf 3522875)) (node (lf 119857371906203) (lf 1414163272303001626) (lf 136355549880488) (lf 3285391)) (node (lf 123705863905425) (lf 5839052807) (lf 2040039) (lf 102265050841116)) (node (lf 26941189349415) (lf 7852466261) (lf 3482023) (lf 2031736))) (node (node (lf 17044108140551) (lf 16443187381) (lf 6376087583) (lf 3359055)) (node (lf 10551960966121102983190) (lf 68723570860061) (lf 139104396091565) (lf 3408249)) (node (lf 56628540137479) (lf 5436448843) (lf 13872528070710125199416) (lf 119857371365406)) (node (lf 26941189333009) (lf 66526963769431) (lf 3293467) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x206e1d384770725 0x18aa300c7150c01 0x207e362881d8e06 0x20863fe84c11005) (w 0x19a2411c4110ea1 0x10443a948258e2a 0x19b2413c8110ffe 0x208c3fe466d8bc6)) (q (w 0x1c0c38048239016 0x1c0438186e29053 0x20ae06587b48dc7 0x1ad2313c7150c4d) (w 0x125c35ac7010e06 0x125a416c5810e03 0x15f2417c12908f2 0x32c3db48318982))) (q (q (w 0x180435848338fe6 0x179438985b4906b 0x20e638a86fc906f 0x1c4a41dc7150d61) (w 0x16d4358883d8e2a 0x1952420c497107f 0xedc39a46558e2a 0xedc3924843900e)) (q (w 0x177c36348458f0a 0x1cd2423c4b90d8f 0x20f437e4849806e 0x1902425c5b5107b) (w 0x1c5437048399072 0x1ad42c0484d8e26 0x182e2f1860a909f 0x78a2f5c6b90bd5)))) (q (q (q (w 0x189c370485182f6 0x214e10283408c4f 0x21563fa844b0ed9 0x178442bc71d0b69) (w 0xbdc3b848598c12 0x18b4373860690b7 0x217e17b876c90bb 0x792430c0cb0201)) (q (w 0x49439948638376 0x15ec28a48658252 0x1b841a084970af7 0x442433c6690d62) (w 0xa8c147486982a2 0x21b617c833a90d7 0x16dc2a382fb0b35 0x21c642e810090df))) (q (q (w 0x19a2439c27504b1 0x54c08846558caa 0x5540ab87c690eb 0x21e6162816e90ef) (w 0x21ee386870f0d65 0x1c2a43ec09b0221 0xca43c545e58bca 0x1ae435b487f8ef2)) (q (w 0x1a1637386849103 0xd4a441c41d0b21 0x1ae434348858466 0x1912443c62f0d0f) (w 0x1c3c33548898bba 0x1a7a335c33f0e1a 0x1f5234fc6b10e2a 0x178432e488b81b2))))) (q (q (q (q (w 0x223e3878656911b 0x1eba446c88d0d4d 0x744197488b9116 0x224e1a783531123) (w 0x18641ab85db0cf5 0x1c6638c85b4912b 0xc9c2d781d506a1 0x22661648878912f)) (q (w 0x1f4a44dc5df0c59 0x1c54320489d8902 0xa4c2f086488c83 0x1c0c34a489f8c12) (w 0xfc4450c6050d2b 0x1a4638a86909147 0x1c6a452c8890c09 0x18b62da862d0dce))) (q (q (w 0x26405748a783ce 0x178c31848a98582 0x22ae34d81e70c63 0xd42456c6950d05) (w 0x22c619388af8432 0x1e843ce83ff0f51 0x22d6387870c9167 0x200a304c5e10c11)) (q (w 0x22de3d087c70546 0x59c32787090c21 0x178435b84949173 0x22ee10f816e8bc3) (w 0x1e5445ec21902dd 0x9442ea8638917f 0x87c3ca42518c2a 0x19c41ab45d5917e)))) (q (q (q (w 0x22fe19383508f2b 0x176e0b385db0c31 0x1f5230cc21f1179 0x89c1a648bd81b6) (w 0xb7c44786429183 0x1c5433f48c3852a 0x231638786a08cff 0x16dc3c546938d26)) (q (w 0x232636284b6918f 0x2322465c6850c0d 0x16dc40145dd8bba 0x17043c448c98b76) (w 0x171440148cd8f02 0x17043d448cf8b7e 0x186445f48d18f42 0x207432248bf82de))) (q (q (w 0x207611683508c8b 0x3bc03c48d3864e 0x228c08140ef8502 0xa04075807891ab) (w 0xd3c04c88a9021a 0x7ca454c2c102c2 0xf1c3f948d78312 0x1dca46dc80911b3)) (q (w 0x1c4a46ec2f905ee 0x20962da833f104a 0x237e3db82f70ed5 0xae2470c4c1096d) (w 0x12ac3c342b99172 0x1ff42e0880a91c7 0x79c42e810291cb 0x23a626e851e91cf)))))) (q (q (q (q (q (w 0x1edc3c180bb0ed5 0x1c7635c871c91d7 0x2042476c8590205 0x233e46787ff0b82) (w 0x23be187825305d1 0x1fc22efc5df0dc9 0x1b963b4880508a6 0xbfc478c1bb05c1)) (q (w 0x5a40b682d091e7 0x23de101834091eb 0x1bba47cc0d905d9 0x23f632c88fb8e06) (w 0x1baa47fc5030a3d 0x13b428f47158e2a 0x240e0d688fe9203 0x50604d81410219))) (q (q (w 0x24163cf817b0fe5 0x1bb4483c70f0c85 0x242e11d82e89213 0x14c42ce85e50dd5) (w 0x16ce2d9824905fe 0x1bfa2f2c6fd0b05 0x11dc3eb46eb916a 0x7a4322828e8dff)) (q (w 0x243638385ca8c8b 0x243e0b380010c1e 0x1602488c1b5037a 0x14f43c449138a7e) (w 0x1bb638786ec922b 0x7a2484c9090521 0x15ac3f649178376 0x15843f349199016)))) (q (q (q (w 0x1e2a48cc9190abe 0x15a43f54915922a 0x159c3d3491b8f3a 0x23d3c91b0ade) (w 0x1b0a2e5c5cd0b96 0x14f429945cd911e 0x246e38786288d87 0xa8c3ab46578cae)) (q (w 0xcbc1a6491d8542 0x247e0b4816b0466 0x1e4e3de81bb0f25 0x12e22f1c5e30cbd) (w 0x13b42cd465f82f6 0x248e0b881f29243 0x14ec492c2f10b59 0x13041db8514924f))) (q (q (w 0x24ae15187789253 0x1f04496c2a30fbd 0x1b5637386d4925f 0x7440f746e78cb6) (w 0x24ce0cf81ee9263 0x7bc0f9819f031d 0x16a41418556926b 0x92416f49378b5e)) (q (w 0x24ee0dd84e89273 0x1b9e27486e705c1 0x190c49ec70f0da1 0x250615f834c927f) (w 0x16ba4a1c5190a01 0x1c0c369494589da 0x1bbe29784e50dde 0x7924a3c5e305b9))))) (q (q (q (q (w 0x246c36846278c4e 0x19c438386888da3 0x246e042874e8d13 0x160a4a4c1530219) (w 0x16b24a5c523097e 0x7d4289494d862a 0x1e441018736929f 0xa4a101c1dd040a)) (q (w 0x13bc2cf479182e2 0x254e15387ce92a3 0x1b124aac4ef0a25 0xbfc3b046c58e06) (w 0x14840d484dc92af 0x51c25249598a3a 0x241e48386a092b7 0x1f224aec4050b01))) (q (q (w 0x1b54274495f8956 0x258623e87d489d3 0x258e1a9827b06a1 0xd5c000890d0ce1) (w 0x96413b834e8ce3 0x91c487490d90e6 0xa0c2ad4965847a 0x6940b7455b8b4a)) (q (w 0xd3c0d282d092cf 0xc44176496986a2 0x225644a816692d7 0x25b61a981d1069d) (w 0x125a4b7c465086d 0x1ae43744971876e 0x25ce23285ac8dd3 0x25d63c680370e4d)))) (q (q (q (w 0x3fa128c25102cd 0x180a4bbc4830106 0x20f42c049798e1e 0x25ee29e883d8b6a) (w 0x1c5a41fc83f0925 0x16d4217897d918a 0x4415a80ac92ff 0x10c448382908023)) (q (w 0x19c2056c3c70492 0x40a483c37306f2 0x147a4c0c291114a 0x13bc27249838466) (w 0x261e06580fe930b 0x1a824c4c155069d 0xefc33846a192f2 0x2f421949798792))) (q (q (w 0x754281498b86ee 0xba24c6c5230a3a 0x125a4c7c2790506 0xe41d48101106a) (w 0x264605d80fe906b 0x130420887010b05 0x20c20088a28e03 0x46439f48a392ee)) (q (w 0x112421949938e42 0x14bc35c86f0932b 0x52408846f18d4e 0x1ade37486b68293) (w 0x1ba626183b30a1d 0xa424cbc0d7021d 0x22840814999914a 0xe8c24b48a187de))))))) (q (q (q (q (q (q (w 0x6360cf818c9337 0x1a624cec329069d 0xfc438ec5b50e3a 0x268638b85b4933f) (w 0x20fa4d1c45d107d 0xc4c4c449a58892 0x1c343878716934f 0x1c5e2cc870d8b6a)) (q (w 0x166a33dc67b06ad 0x20ec24849a98e16 0x1ae434c47138e26 0x20ee048899e8d33) (w 0xb8c4cfc5e30e3d 0x19bc32549ab8b6a 0x16d4148871f0c97 0x26be04282a7135b))) (q (q (w 0xd3a4d8c29906a5 0x192c14a49b382c2 0x26de1d38512936b 0x16d24dcc09101fd) (w 0x1304259484d909a 0x19d633a83569377 0x10ca4dec0cb05c5 0x19e41ab49bf8196)) (q (w 0x12e40cb84d28cf3 0x1c4c2da41978966 0x1a2634483568e27 0x16d2353c6b90d4d) (w 0x24414846b9933e 0x270635c82de933f 0x10c24e1c2f10699 0xe4a4bec5b512fa)))) (q (q (q (w 0xd7440d49c586ba 0x271e01c81009037 0x20c24e4c2a10681 0x172441748318b7e) (w 0x261e23f8986905f 0x25c24cac4731329 0x121441a49718b8a 0x269623989a4906b)) (q (w 0x1c02451c4791145 0x170c43347018b82 0x272e08f898690cf 0x22ebc5d70001) (w 0x173c00045d98bb2 0x17462e880008b9f 0x32000c5d30001 0x17a4010400d8bce))) (q (q (w 0x174e30781668043 0x59a2f3c61102cd 0x18540b345e98c26 0x59e30b81668c1f) (w 0xd5a139c63f04e5 0x19dc1ab46118ce6 0x184e38f85b486af 0x822dac71b0b69)) (q (w 0x1c3c13940218e1e 0x17de38185f684e7 0x17b2006c7030019 0x1c1c35e45ed8cde) (w 0x17ce38385f28c2b 0x186a2fcc7070bf1 0x1c1c31046178e0e 0x173e38485ce8c37))))) (q (q (q (q (w 0x18422f3c7090bcd 0x1bec2e846118e12 0x17a637d85e88ba3 0x2310c6fb0ce9) (w 0x1b7c30740018dbe 0xd5e36f83568c1f 0x1a322ffc6af0bfd 0x1abc2eb463f8d5e)) (q (w 0x19be35786788baf 0x18f2306c6670c19 0x199c329463d8cce 0x176633385d88ca7) (w 0x26e2333c5bd10d9 0x49c41a46738906 0x19de2dd89a48ceb 0x20ea33cc1231145))) (q (q (w 0x11ec056468d8906 0x100c1fd866e815b 0xfcc07e83988d5f 0x231434a8685086a) (w 0x1af64d087190b6a 0x1a0236fc3771389 0x137429146fb918a 0x256428181d502d2)) (q (w 0x166c199857e8e07 0x177c45a86fd0a22 0x1c1e2da89a1106e 0x2252384c2f70679) (w 0x132444a470f86da 0x20dc334471b898e 0x20d642685128e3f 0xe6241dc14d0845)))) (q (q (q (w 0x232c080486d915a 0x16b40ec85009147 0x269618285da9197 0x26e61af83590ce1) (w 0xd024e2c32506a1 0x176434749cd8e3e 0xeac4518394939f 0x6dc44a48a38072)) (q (w 0x274e05e897693a3 0x270a4eac3150b5d 0x13bc41a49c38532 0x10ee05a843a906b) (w 0x275e42b860901fd 0x27660fa82f106a1 0x276e29788fb0d05 0x277601a8361072d))) (q (q (w 0x1b224efc66d0679 0xd74259842f0d4e 0x1c7c19e46c986ee 0x26c60fa89b093c3) (w 0x16724a7c4ed129d 0x14f422983070cd6 0xd64483466b8262 0x19bc36649e386be)) (q (w 0x20c08f88a08d9b 0x1b2c26748a1880a 0x1b5434b44cf8bce 0xd7425583ed09ca) (w 0x25da4f2c3c706ee 0x13e444a49e7823e 0x74411b49e989f6 0xd424f5c353069e)))))) (q (q (q (q (q (w 0x143a4f6c22d0622 0x13bc28749ef909a 0x232e46585a893e3 0x27ce05e84530861) (w 0x27d605a823b05d5 0x2622378c6f1085d 0x69c11b49f78582 0xb041a7835303a2)) (q (w 0x12fc28e49f99152 0xf4634483d093f7 0xd92344c37712fd 0xe9c3894365800e) (w 0x25fe2ed86dc8e27 0xd424fec4ef0b31 0xd941c949ff846a 0x9bc2a64365872a))) (q (q (w 0xe4a500c57d0b06 0x1762501c3850702 0xe5c1c980190006 0xfc403583d2940b) (w 0x1aac2314a0787da 0x1c41e746ab8c42 0x1392504c5310a5e 0x1b3a505c3890702)) (q (w 0x21ec2494a0d8bb6 0x14f44fe4a0f8b3a 0x284630f818293fb 0x2842509c31505d9) (w 0x27ec2594a118bae 0xbb413b825c93f7 0x8ec1484a1585de 0x19a41a04a178c96)))) (q (q (q (w 0x84415886669433 0x287617c88249437 0x167250fc35d07d9 0x20c4764a218af2) (w 0x289630a84ac9447 0x27a415882110675 0x167c2ce85470a8a 0xd3c07780b2944f)) (q (w 0x28a627c850e81df 0xcf203cc0790165 0xd4a493c83d124e 0x178442b4a2b846a) (w 0x21ee43d859e8bc3 0xfca516c02d021d 0xd4a517c3cb0112 0x29c0814a31859a))) (q (q (w 0xbe419e405b80b6 0x28ce19485ae814f 0x70251ac25d05d1 0x14ba30dc5d30c36) (w 0x156251bc71911f6 0xe6c2914a398506 0x287e1e38a1e9477 0x7642d6471d8e3a)) (q (w 0x28fe04080fe947b 0x16aa4f8c3a713e1 0xc441a64a4189fe 0x8542f386349487) (w 0x14d4135854e842b 0x1adc28946358a5e 0x150c11f8530948b 0x292629e859c948f))))) (q (q (q (q (w 0x176a35ac6b50925 0x12d2525c20b0422 0xa42526c4c902ee 0x244081452b8a56) (w 0x2946161834e949f 0x294e33786f70a95 0xd3c1a8822b1131 0x9dc12c4a55862a)) (q (w 0x29660a2835094af 0x1bda52dc4d71305 0x1adc24b4a5d8cde 0xffc24b4a5f8a1e) (w 0x298e1b784b294c3 0x13aa532c05f0025 0x67c0c54a67837e 0x160c286834094d3))) (q (q (w 0x22044148669092e 0x29ae42b8719106e 0xfb2536c3c707dd 0x22341704a6f878e) (w 0x21406080ac911b 0x29ce040898094e3 0xb8253ac5530b55 0x2140564a778bc6)) (q (w 0x21ee43d8492815b 0x29161db8a4512e1 0x283e22e8133141d 0x145253cc0990221) (w 0x15144f44a7b874e 0x17c4f54a7d8a8e 0x2c60588111034e 0x1252218c0c10861)))) (q (q (q (w 0xacc3d44a7f874e 0x132c26689e89503 0x30c06385d89507 0xaac181833c950b) (w 0x7dc0fe85d2950f 0x7dc0fe81669513 0x2a3606d84409517 0x2a3e176827705dd)) (q (w 0x7ba548c22703d9 0x9dc2d64a93843a 0x235604188d4952b 0x2a5e06a8147021d) (w 0x21b61ae886d143d 0x280254cc25505d1 0xb241a94a0194ba 0xb141a74a9b8462))) (q (q (w 0x271254fc321153b 0xc841a749c58456 0x2a8e2e488569543 0x2a960e881d50b5d) (w 0x7b2553c1a3031d 0x7442904aa9830e 0x2ab61bb84329557 0x2abe05e847f0201)) (q (w 0x27ea558c1330eb5 0x92429849fb8d8e 0x2ad613c825c9567 0x2ade0b4821d11d1) (w 0x189e4aa81bb0c4d 0x148a55cc9851009 0x13dc2cd43bb8776 0x2af60e3890e9577)))))))) (q (q (q (q (q (q (q (w 0x97255fc1bb0f69 0x2b0617682ef061e 0x1f62561c65705b9 0x5d44874ac582f6) (w 0x11b42d6417582fa 0x2b1e103872882fb 0x14ca564c2490a65 0x18c40f14acb8dda)) (q (w 0x2b3e124828e959b 0x290a4e4c2051391 0x169451c4ad1845a 0x28e656181e88b4b) (w 0x10f2561c2a7051d 0x2b5606b8ad388d2 0x2b5e2d581d50a01 0x1ff2375c6eb0b35))) (q (q (w 0xbec16e4ad982f6 0x13bc2cd4adb847a 0x8c012890e95bb 0x2b7e2558530804b) (w 0x2b8601d80490e49 0x297a571c3ab0a29 0x23b252fc5c5074e 0x2b643d04ae58092)) (q (w 0x2b9e04883ee95b3 0x1f1c3bc81270e55 0x1e1405d876c95d3 0x2444c04aeb8f72) (w 0x2bbe1d3839495db 0x184a2eec5dd0d05 0x2bc617c8947928e 0x18960e085d70c49)))) (q (q (q (w 0x16aa579c0db05dd 0x1ad42c04af58aae 0x2bde13d82e88d6b 0x2be60d281a103d9) (w 0x2ada57dc31d1469 0x24c41764ab789fe 0x2bde13a8af695fb 0x2bfe224844b0ee5)) (q (w 0x1cfa580c14d0221 0x1c02581c7710822 0x1d7a380c1390756 0x1e6a582c7b50896) (w 0x6840c74b078ade 0x1b042564b0983da 0xddc1c94b0b8bb6 0x2c3e1bb8394961b))) (q (q (w 0x1cb2588c22503dd 0xc440b74b138096 0x2c5e06d82ec962b 0x2bfc3b3845d0ff5) (w 0x2c661d4873a95ff 0x2c6e39e853d0e71 0xb9a58ec46f0945 0x15442d54b1f84ea)) (q (w 0x2c8e25587a29643 0xd3a015c02b00c5 0xdcc4bc4063861e 0xc3c0b7437386f2) (w 0x2c9657b834e86f3 0x1b92593caf902dd 0xb2c1a946e595fe 0x2cae28085aa9653))))) (q (q (q (q (w 0xfdc2514b2d84fe 0xc3c5924b2f8886 0x9b41c2870e964b 0x166428781cb0332) (w 0x16662dc85110b36 0x23e2387c4c10a21 0xc541a648f9863e 0x2cce26a851e9663)) (q (w 0x65a59ac8fb0a69 0x15542d4419787ca 0x16e427789ee87cb 0xcae19585ac93df) (w 0x79a59bc1bb09cd 0x170440c4887910e 0x2732464c8c9100a 0x2ce609d85c90542))) (q (q (w 0x211e25588470b69 0x2cee3de84050e89 0x2cf63a484050fbd 0x2cfe3a1856f0e95) (w 0x2d063d484050e85 0x2d0e1ff84050e9d 0x2d0c3ab84011005 0x1f94208874a968b)) (q (w 0x2d262088740968f 0x87c5a5c2bf06a5 0x2d145a387ec969b 0x2d462b787d2969f) (w 0x1dea5a9c6e10a1d 0xd7425b4b5582a6 0x2d5e2218438896f 0x2d6610c83270699)))) (q (q (q (w 0x7640f6818911d1 0x4c0594b5b82d2 0x3ce01480f296bb 0x23fa5afc3b915c1) (w 0x45c51f4b6189b2 0x2d8e16689b2947f 0xd3a129c25302dd 0x1e025b2c2cd0626)) (q (w 0x21964328725027a 0x250a425c84b1061 0x27c3e9494383aa 0x21964328ae896cf) (w 0x2a6a54fc155153d 0x2d0c5a34a9b82ba 0x2d0e0aa8b6495d3 0x25524dfc47f137d))) (q (q (w 0x16dc52449558b72 0x25462dc89509493 0x29b2573c48315cd 0x11f44c54a6d88f6) (w 0x1b7e23e86de9317 0x271a4f9c47f13e5 0x11fc43049c7890a 0x287e23e8a1e90c3)) (q (w 0x274a517c483145d 0x16dc54349d3822e 0x293e2418a4e950f 0x297a551c4791545) (w 0x171453f4a5f88ee 0x27c62e289f094ff 0x2d8238ec47d0e39 0x16fc4254b4782d2)))))) (q (q (q (q (q (w 0x25ee2db897a9097 0x228a389c5c50e25 0x16dc33548a3890a 0x228624188a08cd7) (w 0x283a522c5c51489 0x120c46a4a0f8b76 0x1b2624086c891ab 0x1c1a35ec4850d79)) (q (w 0x171437447078b6e 0x11ee23d8a6e8dd3 0x29fa537c47715dd 0x16fc4fe4a7f88ee) (w 0x27262e389c893fb 0x1a22389c4770e25 0x89c3c7468988fa 0x21b6240886c95df))) (q (q (w 0x2bc250ec5bd1439 0x12044f24af18b7a 0x189e2dc862693cb 0xe5a5b0c2f71049) (w 0x11d41ae83a90076 0x290e47a8a4296cb 0x12d25b4c3bd0949 0x23d41a64b6b8956)) (q (w 0x2dbe0c281ec96db 0x2dc615e83230699 0x1c8a5b9c3a90e79 0xaf41a64b758752) (w 0x5ba5bcc16f16ef 0x2df615f8b7b857a 0x2dfe0f6818502dd 0x2032436c37710d9)))) (q (q (q (w 0x6144744b8186ba 0x22d44a84b838312 0xc9c0b746b38d66 0x11c62388436970b) (w 0x76a5c3c12f0ec1 0x130440c4027804e 0xc940b741db901a 0x2c4c4984b898642)) (q (w 0x2e3621184a69717 0xe9c3ed4b8f877a 0x2e4e1d587329723 0x283a5cac44b0e61) (w 0x2640864a0f8a7a 0x2e6630e8180972f 0x16aa4cec1451339 0x283426843438686))) (q (q (w 0x174c51284e689a3 0x2e6e0a28aa0944b 0x29225cec04b10d1 0x130440a4b9f85fe) (w 0x29b43f24ba19012 0x1fba5d1c8010fe2 0x1f825d2c7eb0a7a 0x13aa5d3c7dd0a7a)) (q (w 0x1340f74ba986ee 0x2eb618883789757 0x25025d7c46513a9 0x13fc2d749418466) (w 0x2ece22184369763 0xd3a5dac5571481 0x2e9c3ef4bb782c6 0x204c29e880e974f))))) (q (q (q (q (w 0x7b40c28bac9773 0x2eee0e3861a830b 0x1e1a331c60f0cc5 0x87c1a64bbd922a) (w 0x13042bf4bbf8596 0x2f0e06f82ec9783 0x17622fec0010bf9 0x7ba5e2c0b9016e)) (q (w 0x95c1744bc78452 0x1ade35b895484af 0x37a026c04d03e5 0x2cb25e4c46508d6) (w 0x126c2104b2d82da 0x2f2e2028a6c8843 0x14c25e6c50115e9 0x75457a4bcf8dda))) (q (q (w 0x81c3924bd1979a 0x2f561e386c897a7 0x29225ebc4ed12b1 0x2aa25ecc5b70e1a) (w 0x69c0774bdb843e 0x3be0b083530946 0x2f76164816106a5 0x126e2d2849b0b21)) (q (w 0x5ba5efc2490521 0x207c0f34be189fe 0x12ac1ae803b0972 0x1f643ee87d302f6) (w 0x157c3cd855d0ac2 0x1cb43c781f50ac6 0x2f8e05d8766903f 0x2f525f2c10110c2)))) (q (q (q (w 0x230440f4bd58956 0x2e1240fc34d046a 0x2f9e40f8b858646 0x1edc3d9886d0f61) (w 0x13641dd486d8f76 0x1b9a1ddcbe70466 0xddc3f846e78376 0x2f8e0658be297d3)) (q (w 0x5742c88561083d 0x8cc26c8b290776 0x168c4c143bb97ce 0x2f9c26c881f0776) (w 0x168c24f85908777 0x2ca41dd851f0a46 0x207c5f3823309b2 0xb2c1638be08777))) (q (q (w 0xd0c28f441f8776 0xeec2c58587083e 0x2cdc49f828e8687 0xeee12484ab02f6) (w 0x1b3220fc31505d1 0x66c269838307b2 0x13ac29a853106d6 0xeec0f184b50972)) (q (w 0x1b1c44d84ab0376 0x190c37686470daa 0xeee0bd8249051e 0xb1c321c2cb02dd) (w 0x207e18a85aa8d9b 0x1d2a49fc17103d9 0x1e5a5f3c0910102 0x17042f04beb8376))))))) (q (q (q (q (q (q (w 0x1f5c22587d497db 0x4cc3964bef8ec6 0x4bc3904bf18ec6 0x17044204bf38266) (w 0x304065875a97eb 0x2fe605e875e97ef 0x1d143bb80830f61 0x1d0c041879c97f7)) (q (w 0x2043a8479d97ce 0x48c3994be782f6 0x21744304bfd823e 0xc8c1a74bff83ca) (w 0x300e0dd87ae9803 0x20401b817b11cd 0x1d1439487b70eee 0x301e2428be4980b))) (q (q (w 0x184a5ffc03717fd 0x5ec4054acd959a 0x16e42da4c098f52 0x303604882929817) (w 0x28fa607c2990695 0x53c1a84c118176 0x3056102833e9827 0x59a60bc2470529)) (q (w 0x239a60cc19504de 0x4541a74c1b8092 0x2e8e34c8ba2983b 0x2cda564c3c71591) (w 0xa8c4e64c1f89de 0x30861128350939b 0xd42611c04b178d 0xd741cb4c258456)))) (q (q (q (w 0x16e41d58834984f 0x223644684329853 0x32c615c0370201 0x30be0a9810e985b) (w 0x19ba5ffc1bb17fd 0xc0c4d24c3188aa 0x28a61d68a28934b 0x30ce22c84550cf5)) (q (w 0x30c24cdc40d1335 0x1afc2564c3188b2 0x14f42a38b0a986b 0x30de0ce84d09617) (w 0x240c14c398766 0x29ee3708a7a9877 0x30f628885770b35 0x60a61fc04b021d))) (q (q (w 0x139a620c5d30c2e 0x31c2e54c438daa 0x311e05d8764988b 0x31262778c431815) (w 0x184a625c3b90a41 0x4a44f04a7794ee 0x12fc48049e188f2 0x31361098ae29203)) (q (w 0x1782627c0b50881 0x31463b2845d0752 0x13862cf84e10865 0x7ba494c9290e5d) (w 0x11742f04c53805a 0x16e437f87e5076e 0x315e04685ca98ab 0x230262cc27502dd))))) (q (q (q (q (w 0x2ba62dc27704ea 0x9ec1408c5d8026 0x3186350898a98bf 0x153a631c44b0861) (w 0x185c2e9454f87b2 0x1bfc5a7883c98cb 0x31a62a885ac98cf 0x2f024d9c2c51365)) (q (w 0x21644e34c6b8b7e 0x12e41b584d290b3 0x3f414a4c6d896a 0x5cc4874c6f83d2) (w 0x3112639c17918e3 0x31d62e98c458186 0x31bc17e817902e6 0x18c44d582dd15b6))) (q (q (w 0x31de30985e30c96 0xd3a62bc08718ad 0x251a63cc16f058e 0x153c29a49478376) (w 0xf42eb454f8a62 0xee42524c7b8086 0x1df263fc15118fb 0x163c2514c818f3a)) (q (w 0x321642e81e49907 0x1056308869d0829 0x312234ec1bb05b9 0x9ec2d54c878956) (w 0x12ac29a4c8984fe 0x160c1ef854c9917 0x25fc27e43df8afe 0x25fe1c184fc8a9b)))) (q (q (q (w 0x442646c6f90a9d 0x323e3188863005a 0x12ac4d0893d09d5 0x176c3678c6c9923) (w 0x2f64597884a9927 0x325e1028a1c992b 0x2a2a64cc04910c1 0xddc49d4c9b98f6)) (q (w 0x218c32b82e09277 0x5ac62f46578376 0x1dbc29e877298bf 0x327e151875c993b) (w 0x328640c84490ff1 0x1f52651c1ef0f1d 0xffc3ef4ca58892 0x32a61d48494994f))) (q (q (w 0x34a655ca7f1021 0x7a2069c5d10bf6 0x211a2e8c10310ba 0x7b43c745fb86ba) (w 0x32b6107834090bb 0x32be04889990ce5 0x99c185c6630615 0x32c61ae865e8cc7)) (q (w 0x1e3a659c29b0ba5 0x1140694afd95fa 0x74459940d3807e 0x23043c74b3383b2) (w 0x124c1ff873a996b 0x2dd45304ca99952 0x2dcc5304cb78ee2 0x32a465b845d1032)))))) (q (q (q (q (q (w 0x32a65ed8bac94c3 0x32de1d483a70e6d 0x27ca65cc8ef02dd 0xffc4084cbb878e) (w 0x32f624a8493076e 0x7ca65fc5b90ffd 0x86c0f749339266 0x330602487748437)) (q (w 0x2a0648e8a810e85 0x247648e89530e8d 0xf8c3ce80850e81 0x330e024810292a7) (w 0x19ea662c2051049 0x213428a4cc7978a 0x229e0bd88a69993 0x25e04b85cf0be9))) (q (q (w 0x275c34c842b07dd 0x1f022fac857107e 0x2ec2665c7d70b92 0xa8c3934bb1863a) (w 0x11b42d74ccd8e76 0x3346657877a999f 0x26da51dc4bf1475 0x17ec40549b7840a)) (q (w 0x112439845fb902a 0x1c7c47b4cd38e7a 0x23de2e586d88e3f 0x19ea630cc61155d) (w 0x1e5222bc45b08ae 0x182c5574cd5880e 0x336606589d699af 0x221e0bd8887184d)))) (q (q (q (w 0x29da66dc67f16c9 0xb640f24cdd8376 0x337e062867085b3 0x1784462837f0865) (w 0x30ca670c4471342 0x9e40b74ce3934a 0x339e065879699cb 0x2732674c36f14a5)) (q (w 0x1452675c5c3040a 0x171c6624ced9506 0x33be12489c0998b 0x1c8a678c0d505d9) (w 0x12da679c135027a 0xffc2c144b782f6 0x5ba67ac5c90546 0x327c3b84cf7862e))) (q (q (w 0x33e623485ae993f 0x33ee12483c70a69 0x252a67ec2f90fc1 0x76447f494b8736) (w 0x33c2eb4cff8a3e 0x22e415d40cd819a 0xba411d8294819f 0x34061e086709173)) (q (w 0x26f2681c11d0ec1 0x112c4c549bd8376 0x341e0ec851e9a0b 0xdf6064837d0869) (w 0x2daa684cd050ebd 0x8cc0b74d0b82f6 0x2f3618a8bcd1a1b 0x2ed2687c0910fa5))))) (q (q (q (q (w 0x92c4884d11864e 0x3456024877a9a27 0x31463978c510fdd 0x341408e8cd70d51) (w 0x345e2dd87e099af 0x228e1bb80bd1145 0x2f9268cc22d02dd 0x1dfc3b38049023a)) (q (w 0x17043ef4d1b8f66 0x47409387229a3b 0x5b41918b2a9a3f 0x2f4e5e987849a43) (w 0x1dc43c480bb11e5 0x346a479c7bd1032 0x16ec4094d1b955e 0x6ec3dc4d238b8a))) (q (q (w 0x2a761918a9c9a4b 0x8da0bec27902f9 0x28aa693c16b02da 0x2ac43924d2982ba) (w 0x2a7c0b74ab19a3e 0x34ae02487769a3f 0x1ee251cc1bb1471 0x2c541a74ac7958e)) (q (w 0x34b60cf816e962b 0x1d7a697c11d1321 0x284a68dcbe51a36 0x4643b44d31816a) (w 0x311e62387b09a67 0x2cda69ac0bb14ed 0x34e63b58d378956 0x2cc2612c3111849)))) (q (q (q (w 0x8b41a64d3b8466 0x4a409187469a7b 0x4a409d87408e8f 0x100404185f49a7f) (w 0x48c08e873e8beb 0x1d04097875a9a83 0x20c5724d439a82 0x351e20887bc9a8b)) (q (w 0xea439d84110e41 0x16a6a4c493092a 0x304a02dc60b0bda 0x94c20f45ed8456) (w 0xea45ca8b749a97 0x353e65b88409a9b 0x2fcc39f81390e45 0x3546097876297e7))) (q (q (w 0xc9c2f64d538e92 0x1d6420888189aab 0x351e6a387449aaf 0x40a6acc45d0ee1) (w 0x11743b64d5b806e 0x10043f74d5d9026 0x356440c4d5f8eb2 0x356e0418d5a9ab3)) (q (w 0x4044bb80370e41 0x1cbc615877c9ac3 0x1fbc4e987729857 0xe9c4134d638eb2) (w 0x35962438493092a 0x359e09381390e81 0x359c39281230e41 0x221615f88849acf))))))))) (q (q (q (q (q (q (q (q (w 0x1d42678c31319e1 0xec3984d698802 0x35b65cd816e9ad7 0x4e43a684490eb1) (w 0x2e942ce4d6f99a6 0x3c22cec7ef0fda 0x8ac1a5407780ee 0x28aa6b9c1591ae3)) (q (w 0xbf44904d7582b2 0x15f425f871b0a3a 0x2486091877a8a3b 0x23526bbc15913fd) (w 0x48c6a24d7986ba 0x28061f08a009a8b 0x95a688c16d1a21 0x94c1744d7b862a))) (q (q (w 0xc541a18d111afb 0x36061d388409aff 0xdc1db82070c4d 0x35ce1928d728c4f) (w 0x360e3df80cb0ff5 0x5bc4e2c1591389 0x361e01b88ec9b0b 0x2e944254d898e5e)) (q (w 0x2d3c6c5c7e90fce 0x25ec4074d8d8fda 0x11740ed4d8f9026 0x20a441e8583193a) (w 0x20c43b54d918e32 0x6ec3df4d93993a 0x35646c88d8e9b2b 0x115428e4d918926)))) (q (q (q (w 0xe1437e870b055a 0x20dc41e883f0736 0x1f9c6c6853d1082 0x1fbc3d887ed169e) (w 0x15bc2b1856d0f4e 0x48c0518487050e 0x204228ec5691a8a 0x20544058793190e)) (q (w 0x14f42cd48159032 0x1ca42778d36990f 0x365e39b87390e7a 0x36662b785630fd9) (w 0x20c26cdcd8f1021 0x1cec42187371636 0x117435984929b3b 0x94a359c8170ede))) (q (q (w 0x3641a682eb0466 0x1f8c56887650626 0x19dc14c87e908ba 0x2e9441e884b107e) (w 0x15b46cc87ef0fce 0x15a46a281230ade 0x10446cc42eb8a3a 0xbae6a282eb0a3b)) (q (w 0xb8240bc3271a79 0x1ef43c987710176 0x179641b85e49a7b 0x34ee6bf82bf1a75) (w 0x24f41cd8bd709cd 0x268442081bb0956 0x1e9c3f38d3b0f62 0xa1c2b785690ada))))) (q (q (q (q (w 0xbac1a18d450246 0x1792175cd450a3a 0x36043ed47a78982 0x3514091851d17af) (w 0x2c143d942eb85d6 0x2c1615f816e8a3b 0x1c4c41b859516a5 0x2d4e1d384c11096)) (q (w 0x8cc47fc4d711fd 0xecc5004d3b82d2 0x20fc42586fd075a 0x2806260883717ea) (w 0x1d24175c2eb0ef5 0x35fe093872c9a8b 0x30aa6ccc1d5046d 0x2b8468d4d9f988e))) (q (q (w 0x1d7c05e87b29a37 0x33b667685129b43 0x23ca6d1c11d0ec5 0x8c40b746b98d72) (w 0x81c4268ae29b4b 0xedc10385149b4f 0xc946864da98982 0x29846cf4dab86a6)) (q (w 0x20dc42b86b10c12 0x13046644dad9562 0x203431387349993 0x1c3a313c8070f6e) (w 0x36be39e873709de 0x36c64078bb915bd 0x2034404853d15b9 0xf0438d4db3900e)))) (q (q (q (w 0x15f4132838309ee 0x324459b8a370a62 0x6ec255853d12f6 0x2cfc5a787550eae) (w 0x1bf43a287590ea2 0x2684376893d106e 0x36a469281e4967f 0x20543138daf006e)) (q (w 0x1b840ee8b890466 0x7d43098631106e 0x324654d816e8c4f 0x26241a983250c4e) (w 0x36b4313c155153e 0xa1c24382eb167e 0x158c2b6856f0ad2 0x1efc6ca8d349b5b))) (q (q (w 0x20fc3ed8d9308ba 0x34d617888370dfa 0x34d408e8d930ed9 0x1fba69ac8370dfa) (w 0xffc3b2859d08ba 0x34a41a782f11a6a 0x189c35c8dad02ba 0x158c41b870b167e)) (q (w 0xa1c2b6856f0ad2 0x2552313c2eb090e 0x189c3bd46b9876e 0x2cfe16087488c4f) (w 0x1d22313c2eb0c4e 0xbac313832913ee 0xdc0ae873a8c4f 0x2ec1788101069e)))))) (q (q (q (q (q (w 0x158c3de87711a7a 0x215c30986090bc6 0x3514160862703ba 0x346c21d810093ef) (w 0x337268dc44315c2 0xbc45f787af0876 0x110c68d815d069e 0x15bc3e983ff107e)) (q (w 0x121c4fb88570c12 0x368c6a282c10c4e 0x20fa313c77b0c4e 0x13bc38b49f79aba) (w 0x2c666948b1899bb 0x178458c83a71021 0x189c4d385631ab2 0x294258ccd450582))) (q (q (w 0x4546a087570626 0x1f7c5a187629a37 0xbac58c811d1a36 0x29846284b198c4e) (w 0x792530c8370d62 0x2b4465c487190e2 0x2d0e6a282c10c4e 0x21046ce83b71ab9)) (q (w 0x314641b86fd107e 0x1fa43b28c550fdd 0x121c62883ff0e5e 0x57458a4c558ae6) (w 0xb044d388ef18aa 0x2c642b486271a8a 0x2c562b68b430ade 0x15cc31389a714c1)))) (q (q (q (w 0x2c5454d856f1632 0x1ac258acd450582 0xc446b84b1999b6 0x1d8c16089a69687) (w 0x189c6a28b15023a 0x2c565688d4a934f 0x349c6cc856315e9 0x2cc40ee8d7b162a)) (q (w 0x2c5631389a7062a 0x8cc2b4856317a1 0xc545988b1502d6 0x1d2258ac627134e) (w 0xbac1a78b1502ba 0x2cfc4d38627062a 0xd3a175c77b05d6 0x189e0a28b9b1b56))) (q (q (w 0x158c3138bf314c1 0x11745ba46278ade 0x20fc42089a796e6 0x355c22e8b0294c3) (w 0x1ac45f98a611a92 0x189c1754b15906e 0x1c8c1db876c8c4f 0x1d1420087b0967f)) (q (w 0x1cfc200876496eb 0x36cc5b28dae9973 0x26842ef8685116a 0x20542438d8d0b6a) (w 0xa5c2b1809f03ba 0xbc40fa856d033e 0xd3c1a989eb04be 0xbac0ee81451736))))) (q (q (q (q (w 0x365a04fc5690c4e 0x209c2ef86d51b52 0x314440a85b51046 0x27c5f9856d0ac6) (w 0x121c0ee86270ad2 0xd4c5cd8da4813f 0x212a0cfc14f1ae6 0x1f7c5a787d90a7a)) (q (w 0x1f842b785630ada 0x121c6ba87dd0fb6 0x2f62313c569013e 0x1f843b187df08ba) (w 0x158c1a782f10fba 0x27c0a785690c4e 0x63414b409f85d6 0x15b454f835304be))) (q (q (w 0x22420c6c14b0132 0x6341a7835318be 0x63604c814b0ad2 0x6340cf847101c1) (w 0x27c0a58099021a 0x27e175848703ba 0x5bc1168d0706a1 0x1f7c3d387da831b)) (q (w 0x25ec3f0419f8fb2 0x3562238c7dd0fbe 0x20fc42086fd1296 0xc9440e4627906e) (w 0x2e9c208883c903b 0xb0414c87490fbe 0x27e04f82c30ad2 0x1d22448c09b0e91)))) (q (q (q (w 0xa1c4a9494b8132 0x12062408c2692a7 0x2c32596c27b1659 0x171c6264b0d88fa) (w 0x11ce2398c62984f 0xdf223cc4791a5d 0xd0c688437d88fe 0x306e2428c1a989b)) (q (w 0x214a077c2c901dd 0x16e451448538b8e 0x11de23b899a9453 0x2ed2387c5bf0e1d) (w 0x120c576499b82da 0x228e08c88a28907 0x2782416c5c11059 0x121457249e18b92))) (q (q (w 0x11d623a8cbc95cb 0x16a42cc48510b1 0x16dc676405b823e 0x289e2e38a2695db) (w 0x2ab223bc5c108ed 0x11fc616447d88fa 0x26de2e389b688ff 0x20d24e6c5c31399)) (q (w 0xde41a748358b72 0x53c0a28b14955b 0x2c56175814b0ac6 0x1cb43ef8a0f0fc1) (w 0xe52507c7dd0ec6 0xc3c6864bb58752 0x2df44f6834f06a6 0x2c5604f8b1513da))))))) (q (q (q (q (q (q (w 0x2df64088db1100d 0x2572616c3b71b39 0x1d4c40887e91772 0x13bc29e87169773) (w 0x1f7c3ed87e10fba 0x121c6788a8d0dca 0x2c5404f82eb0ac6 0x7545e6409f8ad2)) (q (w 0x2c5618a88ef15ea 0x2f362b1809f1662 0x215459f83b71729 0x94c27f883f1082) (w 0x2bd45a782e9162e 0x2f3415f82bd0586 0x4540a2814f0296 0x27c18a82eb090e))) (q (q (w 0xd445288b1484a7 0x94e04f831504a6 0x1fda161cd390edd 0xb0c22587f31a6e) (w 0x14744d0893d0587 0x121c66784ed107e 0x4542208a518ada 0xbac0a58b4f028a)) (q (w 0x2c56129809f090e 0xe6c29084ed0585 0x2684420851d127a 0x15b42438b4f107e) (w 0x2f5c1a384410587 0x121c0a58b4f162a 0x94c08a82eb028a 0x2c5625587d88a3b)))) (q (q (q (w 0x353a59fc99b02dd 0x52c5a7814f022a 0x2f361758b95890e 0x68c4c185a7086d) (w 0xb0c1a6825f052e 0x51408a816b0466 0xbac28e81070296 0x97e129809f179a)) (q (w 0x4540b7832314a1 0x121c0a58b4f028a 0x2f3440b825305d6 0x20fa12fc25f013e) (w 0x45412f82c39766 0xbac243814b169e 0xaf41a28b3e84bf 0x27c5e6825f057e))) (q (q (w 0x2d3c04c80b084bf 0x184a058c35307ee 0x354c3d78099191e 0xd4c0fa80b117ae) (w 0x27c1758487133a 0x2c60ee825304be 0x2f5a28ec5570b61 0x1d124c1c487169e)) (q (w 0x1242528c7290272 0x1ac428e8443196e 0xca41a88d99106e 0x35540b7451d97e6) (w 0xb045a789830a3a 0x77405882bf057a 0x97c04f82eb090e 0x2d451688628163))))) (q (q (q (q (w 0x6ec3098a770c62 0xd4c17881f50f5e 0x234c0b74487869e 0x2c424382bf057a) (w 0x94c04f82eb04be 0x8c45a5409f8ac6 0x94e15e8c008163 0x5ba04fc569013d)) (q (w 0x5ba12fc8d3110a 0x15bc04f42eb8162 0x15f4541859a813f 0xab441488b508be) (w 0x25ec38c89a117b2 0x1f5a243c53d05fe 0x260e0a9851d813e 0x11ec2be84b10a5d))) (q (q (w 0x1c4434887151052 0x1c6a258c3c70e16 0x13d427b83c10486 0x12ac59b8a370a62) (w 0x23ec2da86d50a7a 0x21dc3b4452f8e32 0x1c4604180bb0e9e 0x1d62184c309049d)) (q (w 0x2c6c29e80371446 0x356c3c24715922a 0x27f243bc7530e6e 0x1e0c6d98d6101ce) (w 0x27f643b81db1b26 0x1cfc516c0371445 0x28b43a84a838e46 0x28b43f64b3f8e6a)))) (q (q (q (w 0x28b63c4873b0eae 0x15f443b84c113f9 0x1c5437e870b0c16 0x21de51688370c26) (w 0x1d5440480371af1 0x362c43b87870e72 0x2cea43bca2d0ada 0x2d405d823b05de)) (q (w 0x23ec1f38d610a66 0x184c38c88ed0c16 0x1d64390853d006e 0x101439f87410eaa) (w 0xec46638c2a85df 0x362402d860b00fe 0x104c01b82070c26 0x1df439787e90816))) (q (q (w 0x21dc177874b0eca 0x23c476405b945a 0x18e431d800118f6 0x23ec2988265049e) (w 0x15b459f84ab0e32 0x358405b80b90176 0x182c41e877b1506 0x2de14386130e2a)) (q (w 0x2b9231cc35d1011 0x1e1c3aa88778106 0x243a05bc2ef016e 0x16461581f90172) (w 0x2942f58609004a 0xab415a807f00fa 0xdc4bd88ed10ae 0x167202cc77d0e5e)))))) (q (q (q (q (q (w 0xf3c23085330612 0x175c347867b0c76 0x2abc05c80bb178a 0x23ec20584131856) (w 0x1fc03e86090e16 0x215c41b871900b2 0x1fac397803711da 0x1fbc5d287650efa)) (q (w 0x16614380b70e96 0x1e243ab88770fd9 0x56c0b1816100b2 0x15a44c181150a3a) (w 0x2961ae878280ff 0x1dea05bc4050eb1 0x358461542ad9306 0x284c05a88570c12))) (q (q (w 0x14740b08163022a 0x1fe4c1807f055a 0x2ec5fd8d870e51 0x367c6b08a8305df) (w 0x1fc184c8570c12 0x14740ad816302c2 0x1fe1568983022a 0x45447687110201)) (q (w 0x25ca156c8570c12 0xbbc6b044138aae 0xbbe42b8a830c12 0x1fa230c0831321) (w 0x2134387407f8ac6 0xaf403145eb89de 0x114c2588a488c77 0x14f42f5876d0fea)))) (q (q (q (w 0x7744fc8b8e8963 0x128a388c07f0a3a 0x17ac3f444238846 0x25ea2f5c7ef0fce) (w 0x1ec2426cbd9165e 0x2cf423848779676 0x2f62238c7d30532 0x1f8c5c4876508a6)) (q (w 0x260e17887ef0fda 0x17b24fccb431559 0x2dec4fc45ed8622 0x1c442f6807f0162) (w 0x2c0402f835293f3 0x17e04c82c11152 0x1d8a4fec0c10ee5 0x1ebc59e84871ada))) (q (q (w 0x1d243ef87db0fc2 0xd4c0e887dd0fa6 0x17c4fc80b1069e 0x11c403f851d0e22) (w 0x147403f871100be 0x1c46229876288e3 0x4a4fccb7b1559 0x17e44288a900be)) (q (w 0xd3c1a882bd1a31 0x108a556c8851507 0x12fc28f4b2f8886 0x2d0e2338422967f) (w 0x1f843ef8bd90fb9 0xd3c17884230886 0x2cfc2c1442380be 0x21343ac87ef080a))))) (q (q (q (q (w 0x1f7441b86fd0fbe 0x8b41a882f103b2 0x108c14c82bd02de 0x1474238888500be) (w 0x2e8c42b405f80fe 0x1e045a7874f0106 0x25ec0ed44238fca 0x47c51644718bca)) (q (w 0x28b639d87570f12 0x25ec48a89e70eb1 0x1d544f38786967f 0x20f45d28b1b167e) (w 0xfdc2378077016a 0xaf414c84a7094a 0x11be42b8609069e 0x279e3c58d630ff5))) (q (q (w 0x74c51683bd08dd 0xd4415f81dd046e 0x27c02f8423069e 0x20c5e541d380fe) (w 0x11be115816e877b 0xaf415f835103a6 0x1d320e9c07f069e 0x2cfe3bf8731023e)) (q (w 0x1fac3c389d30edd 0x47c39149d38eaa 0x114c3ad873f1697 0x16c59f89d317b2) (w 0x215c30489e7145a 0xc44189830f05d6 0x17c03f81d305e2 0x279e160834e93a7)))) (q (q (q (w 0x200440286e517b1 0x15b46d94b3f9006 0x20dc38583f70962 0x2e3e08c8aae8963) (w 0x1fec3b98ba3806e 0x1d925e2c78b0e7a 0x2f6425887e308a6 0x12c642b8609178a)) (q (w 0x1ce43fb8ba30edd 0x32ec3c44ba38f0e 0x12c43f687710ff2 0x27ac0778bc51746) (w 0x2314160835303ea 0x2cfc42b86091342 0x279c178831303ba 0x27c02f807f13a6))) (q (q (w 0x279c187831105d6 0x2bb2175c07f13a6 0xbec25384b18736 0x21341fb8b3b07f6) (w 0x20c4e549d392f6 0x1d643df87fb1397 0x1f8c08f847e93cf 0x1d2c3be872f0f62)) (q (w 0x1eec4e587f688ff 0x272e3aa87870e72 0x20c42be852f0f71 0x14f422184a307ee) (w 0x279c3c5452f97b2 0x15b46d98d970a5e 0x24f441b870b0dfa 0xbc442b86091342)))))))) (q (q (q (q (q (q (q (w 0xbac516847f1396 0x182403f809f0846 0x108e0e9805f10ae 0x1d2223fcb2f17b1) (w 0x1a543bd87d5077a 0x1f744c187df0e32 0x1fc0e984230162 0x32c32b41d380be)) (q (w 0x1e2c3df87fb006e 0x17ac6d98d970a5e 0x1bf40ee856d102a 0x268449e88370e16) (w 0xbc41a987d703ea 0x74c03f82c1069e 0xbae04f805f05d6 0x1f543f0871117b1))) (q (q (w 0x2c43ef8d1f05e2 0xd3c1a981d105d6 0x1f740e9807f0582 0xbae4c9874083a7) (w 0xef63c581170ee5 0x10143be81170ec9 0x16c17583bd12f6 0xafc11b896b01b2)) (q (w 0x7741a783510532 0x17c51681d300fe 0xbac23f83bc8847 0x108c178831300b6) (w 0x147402f807f145a 0xd4415e846e80b7 0x2eb4211c0b1069e 0x1f7403f805b0162)))) (q (q (q (w 0x1f845ec87de80b7 0xd3c17884370886 0x16c3ee846f8582 0x12c202dc1d300fe) (w 0x1ec4253840b05f6 0x25ec4e983f70e96 0x1c544ae440b909a 0x1fbc39e8759023e)) (q (w 0x7d45dc840b0f16 0x1b841a783510532 0x102e51688370dfa 0xcbc258c467086d) (w 0x7741a981d11a4e 0x16c28e840b03a6 0xc22297c07f00be 0xc943c58759077a))) (q (q (w 0xa6415e8b05109a 0x28b420582f10a5e 0x1fc02f805b0a3a 0x102e178847e8613) (w 0xc843b983bd1321 0x1d643df816f0106 0x744205878b0fde 0x1182205c8570c12)) (q (w 0x1d643df8773077a 0x21344e2878b0fde 0x258c1a98299160a 0x182421182f10816) (w 0x17c02d851d10ae 0xc2603f83090162 0x1f7a1dec1171321 0x2d0c3b743098612))))) (q (q (q (q (w 0x1e1c3dd8083077a 0xc2440087550fd6 0x18240e9807f013e 0x16e02f805b10ae) (w 0x1fc02d846f03a5 0x8d402c405b8fba 0x1dec3ef8749022e 0xd3c1a983130ec6)) (q (w 0x16c44289ed16f6 0x1dea0e9c07f00be 0x45c5a5430980be 0x16602f805905d6) (w 0x1fc44283091712 0x8d4516805b046a 0x1fc02f805b155a 0x16602c830885d7))) (q (q (w 0x1e2439d811f05dd 0xee402c87ed0eae 0xd4c582881d171a 0x1f5c0e982eb12c6) (w 0x16c02f807f013e 0x74e08c899080b3 0x4141cb835f1889 0x2d7c3d787d30c9a)) (q (w 0x67425282b70736 0x2f644bd857d0886 0x74c3b742eb8a7a 0x1f8417587bb0e72) (w 0x1ec00980b307ee 0xcbc131828118be 0x34a40518331050e 0x16d434288370dfa)))) (q (q (q (w 0x7441bc88570c12 0x1f5c3bd888506a6 0xb041a782f1013e 0x1fc02f805b00b2) (w 0x164160834f1712 0x1f7c03f805b110a 0x15dc28a40598ac6 0x1f6c3ec839b1096)) (q (w 0x1f7c5c68b3d033e 0x16e41b86e10fa6 0xfc4536835d0fe5 0x27e027887480bf) (w 0x16a0e9c39b0901 0x14741a9856d03ea 0x18245f2405b80fe 0x37422042eb90ae))) (q (q (w 0xdc08c82eb05df 0x1dec3d7872d0ec6 0x2c40d3805b1152 0xc5428e832906a6) (w 0x2e1403f8059069e 0x16e03f8059069e 0xd420d3c46b0ec5 0x16403f825317a2)) (q (w 0x16402d82bf170a 0x1fc02c825304be 0x13bc38740598ac6 0x1fe1d5848080b7) (w 0x179202cc56900b1 0x1fca12fcae91042 0x1e3a175c76b0182 0x1b8c4184309843e)))))) (q (q (q (q (q (w 0x2dbc3c743bd8e1e 0x20c2184c0590612 0xedc35b440b8dd6 0x2064408873b08ea) (w 0xef2211c8030fda 0x1ff41dec4ef0a7a 0x353c40288010ffe 0x8940fa8115169e)) (q (w 0x1ff4370805a88df 0x315441b88050ffe 0x7d408a846f1312 0x1643c7834d044a) (w 0x29140aa8b4480b7 0x1cec21184ef1ab2 0x200c3f688191022 0xd340fa822500b6))) (q (q (w 0x16e02c878f022a 0x21046c786fd1859 0x2d3c14c8115106e 0x20dc3588d908847) (w 0xa6408a842302b2 0x1f7c3eb82c1169e 0x1ed202dc56d00b6 0x2002211c7b107fe)) (q (w 0x35f2237c80512f6 0x11c45d0447f8432 0x10143a844718bca 0x14f43ac451d8fce) (w 0x15fc5d284050eaa 0x2ee4238851d0982 0x11fc1a682990a5f 0x1e3c18488370dfa)))) (q (q (q (w 0x1f7c02c805b02c2 0x1edc20283bc88ff 0x1ec43df87bb0f72 0x2ec4bb43bd8e8a) (w 0x2e943c587590aef 0x17ae387884b09de 0x17ac40682ff1b65 0x2dc3f745eb9b26)) (q (w 0x17ac28e870f09de 0x2bac4bb8784816f 0x182405b87e90ea6 0x215c37086fd0e16) (w 0x14ba05bc3bd106e 0xd3414c88370dfa 0x275a1dec0b703ea 0x1e243b880830176))) (q (q (w 0xef43f687570f7a 0x5840ad811508fe 0x2b8a02dc05b02a6 0x212c41b8b1b0dc2) (w 0x2e7c3ac43bd8982 0x167223fc73f0eaa 0x10143f7876505fe 0xe6c250844308fe)) (q (w 0x20dc370870b0a2a 0x16a297c3f70982 0x121c3da405b8ada 0x20043ff874f0ed2) (w 0x2d3c5d68c55100a 0x17ac62888028bd7 0x5140a5814f169e 0x1acc40045eb822a))))) (q (q (q (q (w 0x1d642bb87be8c9b 0x212c326853d122a 0x27dc3ff45779b26 0x1bf45a78d8d0aee) (w 0x1c2c6d988570c12 0x16642bf4577906e 0x14f4277845f1096 0x1ffc3b4882117b2)) (q (w 0x57462a88051002 0x1bf43858db30aee 0x2e2408a88370dc2 0x1f7c2f582f1175a) (w 0x117e02d83090ada 0x13bc59d853d0815 0x1efc3dd87b90f6e 0x11845de440b8f62))) (q (q (w 0x8342f3864f056e 0x6645d28b1b04de 0x1bf4238884b1b26 0x83642b8609106e) (w 0x264425583e91375 0x101439f87410eaa 0x2e9456e87ee8aef 0x20dc385820d0aee)) (q (w 0x215c30487190d8a 0x1e14230876c841b 0x8343f485998ea6 0x215c38586091b66) (w 0x2eb405b840b106e 0x15b43ef82f10662 0x56c0b0815302c6 0xa1c184805b08be)))) (q (q (q (w 0xb0465a405b822a 0x836313846e816f 0x51410685fb0fd9 0x8360b88b4f022a) (w 0x148c1cd884108dd 0x1e22184c5e5097e 0xc243f687571446 0x7b40f7802d041a)) (q (w 0x1e3c46082270532 0x16c05b8b4f022a 0x62454840b780b2 0x16c05b80590f1e) (w 0x1640c2878e816f 0x20020c2c0b7068e 0x29843858805190e 0x21ea106c4ed106e))) (q (q (w 0xc2640188191ab2 0x13b4184814f0419 0x32742cd420d822a 0x102e41b89a30e16) (w 0x1f943c082ad0f69 0x4540f7802d0816 0x2e0433c42ad89da 0x1e2c3ac87bf0176)) (q (w 0xab440287ef0ee6 0x23a42768309041a 0xd1c17881150662 0x247c5a780590f1e) (w 0x16c05b8345030a 0xc841928b7e830b 0x1e3c2b68347030a 0x1f5a0c2c0b700b2))))))) (q (q (q (q (q (q (w 0x1f5a106c2f1141e 0x55410687d3194e 0x2de05b818502ba 0x1e3c11381631755) (w 0x16c05b805902a6 0x2e0401c88d480b7 0x1fbc3c5873d0eb2 0x2dec1a740b7880a)) (q (w 0x87c5d68219043e 0xd4c1888b04830b 0x1e3c0c2896306a2 0x2dea0c2c05900b6) (w 0x1e02106c219043e 0xab655887331a66 0x2e9c3ec83ff1095 0x1f4c3ed87d70fbe))) (q (q (w 0x1643c743098ada 0x204c2218a488817 0xfdc29784a3101e 0x204c5978a4888bf) (w 0x20dc38583bd101e 0xd3c0fa82f1044a 0x1643c7805b041a 0x121c3db446f8612)) (q (w 0x202440387510ed6 0x6142b6846f101a 0x117c59d859c88df 0x1c341fb84a30886) (w 0x7d4184846f0a3a 0x15b4106834f05e2 0x16c02c81850f1e 0x8341a78b890fbe)))) (q (q (q (w 0x16c02c878f043e 0x1f641de87da841b 0xcbc1408b5d07ee 0x864112821f03ea) (w 0x1f72197c2c1069e 0x17543ec8ba7192a 0xc2419783210fb6 0x1640c2878f0ada)) (q (w 0x834160834f05e2 0x366a106c7df00b6 0x101423f432f88e2 0x110c386859d1676) (w 0xbc419783f70946 0xc2458283250fbe 0xa641a88963030a 0x16c10683530582))) (q (q (w 0x258c0b741858ada 0x836442878f044e 0x8b41a88b5b0f1d 0x16402d8185041a) (w 0x16e30c878e80b3 0x1d443b584610f05 0x1ee20c2c7e70f6e 0x1e22184c7e90b32)) (q (w 0x1d5c3de877108c2 0xed4337432f8fda 0x20141ff87ee876b 0xc9619288ae877b) (w 0x1da202cc56900b1 0x47c396445f822e 0x1662b78058823f 0xec60b383b10769))))) (q (q (q (q (w 0xb7a1dacb030ed1 0xaf455044618176 0x102e2b7840a88df 0x11c61a8863b17a1) (w 0xc5423fc8ef17a1 0x284c08481ee890f 0x16223fc31508fe 0x130452f4487890e)) (q (w 0x1f6c3ec87df0fae 0x37a297c115169e 0x13b4297815b0826 0x2ddc1608af51426) (w 0xc5423f84871662 0x15bc238840b00b2 0x2de2209c059062a 0x11c64a08227156e))) (q (q (w 0x102c23882570825 0x1dea209c059062a 0x26ea238c763022e 0xd4a23fc4ab06ba) (w 0x1f5a243c2531176 0x121c297c153172a 0x121e205805916b2 0xaf415f852f117d)) (q (w 0x121e2058059090e 0xec2297c21f16dd 0xad428a853f09e6 0x1ccc410884b0e1e) (w 0x1ff4401874f04be 0x16d42ef8d4f1002 0x353c3ff42b5969e 0xca41a681f5056a)))) (q (q (q (w 0x2d3c0b7826302ca 0x45402c8b590a5e 0xd3215ac40b090e 0x5bc15a8323044a) (w 0x102c02c8b590a5e 0xecc3298456856b 0x150425a8195056e 0x13043d388410926)) (q (w 0x1f643eb84ab1062 0x1d8c3ee87db0fbe 0x1b1441488571102 0xade19882870e32) (w 0x1f9a1d8c3ff0fad 0x17622ccc3ff1252 0x23c0448457005e 0x2ec23c84750202))) (q (q (w 0x1dc43c4873b07fa 0x1fa2017c7ed0f7a 0xbe01783ff0b32 0x12ac4c883e90965) (w 0x1ff43b487811042 0x1ed43f287ff1002 0xc8c1a681f5005e 0x5740aa82b702de)) (q (w 0x45424382b50146 0x1b1442b88810c12 0x14bc2da85df0e32 0x104c205805916b2) (w 0x14ec1a38ad6805f 0xd3438c88291062 0x614184852f170a 0x182408a816102b6)))))) (q (q (q (q (q (w 0x2b8c39742b590ae 0x7d415a88770aee 0x6142608b85069a 0x5840b18309065e) (w 0x164297802f02b6 0x182408a84870816 0x177c38c86c510ae 0x612017c4130b6a)) (q (w 0xad6184832f0f4e 0x97c3d389710e69 0x97e5a788571102 0x150442083af1129) (w 0x1cdc26384c91226 0x97c403880f0ffe 0x1c644148c670bca 0x25c439d425f969e))) (q (q (w 0x56412f88111006 0x2d3c0b781c3056a 0x215c4408609022a 0x1cbc62388588387) (w 0xad443b85770efa 0x58c184832f030a 0xb0415f81c302b6 0x1b140178299057a)) (q (w 0x104c42b87190c12 0x1ffa017c115090e 0x61640887e907fe 0xba0e1c4230f79) (w 0x14bc0b7402f8ad2 0xad610f835284bf 0x22c4129c25302dd 0x102c0178b4d00b2)))) (q (q (q (w 0xade22587f8805f 0x11f2017c56f005d 0x3042258a7f0d3e 0x2fdc5f1877e857f) (w 0x2adc5b8825e8583 0x164017840b044e 0xd444a185ae805f 0x1662358329094a)) (q (w 0xba12fcc990f01 0x49c4b8402f8ada 0xcbe1d384808613 0xebe3e082b30e91) (w 0x102e3a38d3f0ef1 0x104e3e0813d1625 0x1f04211c13b0e91 0x264209811088eb))) (q (q (w 0x4a43bd4479822a 0x12c0a444878f82 0x130441b8a7a8aef 0x11d22ccc2050fb2) (w 0x2643bd447988f2 0x17ae06a87628b3b 0x4322fdc3ff16a1 0x4ec3a4877b0b3a)) (q (w 0x18ee68187788c4f 0x1e3a2cec59d0e91 0x1f6c01787c10b32 0x20940e7870e8b33) (w 0xf8433d8a4b0bb6 0x1e9c42582b10556 0xeb41d988370dc2 0x1f042fd8bf5107e))))) (q (q (q (q (w 0x1d6a1d6c7d9005e 0x18ee31d81350252 0x19363e481290f05 0xbc1d68479090d) (w 0xeb63ef87db0b32 0xfc223cc3c71915 0x32b22ccca6d0c72 0x88c5b746398562)) (q (w 0x20dc33489268c9f 0x19e613c8a948ca7 0x1f743ec871d16a1 0x17ec16185fb0faa) (w 0x189c3e042c38ad2 0x17aa2fdc11501ea 0xe62313c7c1026a 0x1a14016835d06ee))) (q (q (w 0x4ec2ce85b50222 0x2d443e087d90faa 0x167608a802f01ea 0x167401784870585) (w 0x4d43b1459d8586 0x121c2fd87c101ae 0xb0e01782c30b3a 0x33cc3b081330e55)) (q (w 0x167616187de8267 0x1622fdc3cb1a01 0x237434e405982b6 0x1216242877a8d3f) (w 0x1442359c56f1139 0x23f449c46b7840a 0x1ec14c8bde8dc7 0x1c364a98c808dd7)))) (q (q (q (w 0x21aa387c4170fbd 0x26c2bb4711847e 0x1ce618389508e2b 0x128a3a5c171159d) (w 0x54c251477d829a 0x1eee2ae8a348f63 0x1d8a3f2c49d086d 0x110c25587af0b66)) (q (w 0x1e6c06d80d70a7a 0x11043ee84370fb2 0x258424286b30fbe 0x25bc3f0856b0ace) (w 0x22742b089610dfe 0x6e40d88964890b 0x1ace48e87988b67 0x1bfe2df85b71025))) (q (q (w 0x20423f3c9fd0ff5 0x1e023f6c5b70b72 0x20066b3874f17fa 0x20263bf81290f89) (w 0x2e6a40ac9d912a1 0x20544aa4831858e 0x21361198b28902b 0x2882350c6a108f9)) (q (w 0x268441f89e1116a 0x18b40f44875890a 0x1fc2316c48502f6 0x1bfc40c48099012) (w 0x21de27787fe8dff 0x24ea43dc03b0e59 0xe9c3fa489d89de 0xad616482b49153)))))))))) (q (q (q (q (q (q (w 0x1fc2457c3771309 0x1304613425f84be 0x1da408d87809177 0x3fa31dc63b0f8e) (w 0x1e1245fc485113e 0xaac2e948fd874e 0x247609887309227 0x1fd2493c2050675)) (q (w 0x1f5a494c7f90b7e 0x16fc3c249539a3a 0x464396495d8f12 0x260e0dd878e92c3) (w 0x264e40585bf100d 0x272e2df83ab0e75 0x274e08a8c211001 0x1f2a0acc1591841))) (q (q (w 0x8c4594485f90be 0x279e096874893b3 0x1fb437f49f78ec6 0x1cd40bd87268dff) (w 0x23fe0b488fe93fb 0x1a8624286a10201 0x20120a0c0d50281 0x3b4174487790ee)) (q (w 0x288609289c6941f 0x288e403817b0f49 0x28b66918cbf1009 0x227e242889f1985) (w 0x522524c0870bb1 0x4a43c441498136 0x2b5c5214a5f9006 0x25f2521c3151656)))) (q (q (q (w 0x121435a497d890a 0x3fe24280fe8d6b 0xfb2081c4850205 0x121424b43ed890a) (w 0x124e2428492892f 0x412080c4850201 0x12142194105890a 0x10be242842e8867)) (q (w 0x124224ac4850929 0x12141f84491890a 0xfce24283f287e3 0x10d21f7c48507dd) (w 0x12144334435890a 0xe56242839490cf 0xe4a1cbc485072d 0x12141cc4393890a))) (q (q (w 0x23b624288ec8733 0x2602473c48511cd 0x121441f4981890a 0x25c62428970907f) (w 0x26424bdc48512f5 0x12144d64991890a 0x26be24289ae935b 0x20f241bc485106d)) (q (w 0x1214383483d890a 0x184e24286128e0f 0x268238cc4850e31 0x121442b49a1890a) (w 0x16d624285b490af 0xd92378c4850de1 0x12145024365890a 0x26ae24289aa940b))))) (q (q (q (q (w 0x275a503c485140d 0x12144ee49d7890a 0x280e2428a0293bb 0x2872522c4851489) (w 0x12144204a1d890a 0x29862428af09083 0x27ba218c4850861 0x121442349ef890a)) (q (w 0x28de2428a36908f 0x1c02416c4851059 0x121459c4701890a 0x2a562428b6094f7) (w 0x212a2f0c4850bc1 0x121451f484b890a 0x2ab62428b0e947f 0x301238bc4850e2d))) (q (q (w 0x12145ec4ab1890a 0x270624289c0956f 0x3042446c4851119 0x12144e64add890a) (w 0x2b8e2428c28939b 0x2fb2574c48517e9 0x12146054aed890a 0x2c162428c4895e3)) (q (w 0x251a270c48509c1 0x121441a4947890a 0x2c3e2428c96906b 0x31da412c4851049) (w 0x12145664b1b890a 0x229e24288a6959b 0x3382443c485110d 0x121453b4b2f890a)))) (q (q (q (w 0x2ce62428d4894ef 0x17d259dc4851ac9 0x121467545f5890a 0x29ce2428a72967f) (w 0x33ba5a1c4851989 0x12145004b45890a 0x21c624288709403 0x33723d3c4850f4d)) (q (w 0x12145a94b4b890a 0x2d4e2428da6969b 0x17a2e8c4850ba1 0x12145da405f890a) (w 0x67e242819e96b3 0x268a2f2c4850bc9 0x121401749a3890a 0xb0e24282c2805f))) (q (q (w 0x166238fc4850e3d 0x12141d64599890a 0x2d6e2428d80875b 0x3322535c48514d5) (w 0x121466c4b5d890a 0x2dbe2428cc296c3 0x194a184c4850611 0x12142ce4653890a)) (q (w 0x16763538856890b 0x1e3a5bbc17b11cd 0xec6514b7983e6 0x1a641f84b7b805a) (w 0x1e74386877496ff 0x2e560ec85208e1b 0x1f02558cab10f2d 0xfc25cdc7e10b7a)))))) (q (q (q (q (w 0x22ae042817b1156 0x1d0a5cfc55d0fb9 0x1d7a241c7410906 0xbba5d0c7b318c2) (w 0x2dda5d1c43708ce 0x1dec3ec879b15c2 0x58c0fa878f0e1a 0xd34460811502a6)) (q (w 0x15842b18b63069e 0x7641bc4b778abe 0x127426c852105de 0xd1c0ad81530936) (w 0x2e7c2938b77086e 0x169428d859089b3 0x13641a98437094e 0x13665cf852716ee))) (q (q (w 0xd0c21b84991319 0x148a26cc4d90b12 0x13642c583490fca 0xb2c163858b031a) (w 0xec455418d89b2 0x158c3ba44d986ba 0x10c435485e31272 0xf1c5fb845305fe)) (q (w 0x1dfc3ad878b0eee 0x6343ea45898686 0x3fc4c38bf88b17 0xd744f9876a8d53) (w 0x1a541f983c71702 0x1aa43018605118a 0x16241a183c70abe 0x54c0ad8b9f031a)))) (q (q (w 0x158c3864589822a 0x54c1f1858b0b12 0x15843e9458982c2 0x5ba2c4c5890b17) (w 0xd0c1a3830f168e 0x56c5e147e58b12 0x1f942c48153031a 0x28d23f2c58915a2)) (w 0x158c3f282c7068a 0x16265cf85270b12 0x2cc418a82c71469 0xfcb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,127242025229758921382625287),(8,693282995252667918627511648273),(16,126033247002113479417102347),(18,15717511525130361974661126),(19,8707709976289488380049),(21,53199082463666751791022216),(23,136352395354240),(38,96218408796304),(44,139103321989277),(45,106114953125934),(47,103371644061172647422779414),(49,869297544769216672),(59,56826155070416369027842188),(60,65288783471745004876275848),(63,12322934004626560786446),(75,25993897478173524536410118),(79,8301904123565563887760),(82,1035914781552861214),(83,96718788498638895130804256),(86,2332704912893443004169322554933273),(88,869295344739156113),(91,343042845502011677680793605797802391371801),(102,1824007880823758854),(103,36270136028414079079350296),(105,27202970903268690162237455),(119,1013428676367556761),(121,66497856829283426775498896),(127,1288047087694594070),(128,1288047087694594062),(129,1288047087694561294),(130,1288046537603203086),(143,79167052046361),(153,864776900026572833),(160,968376734893449369),(164,968361341327909006),(172,869298093920854161),(179,222104838832168),(186,31131758528153741401669642),(190,76472823213858402187239580),(194,9150666047630171045977),(198,1121528813467689153),(203,59822521210098784730594247303014015048),(207,9150666050922934370360),(211,139103322218524),(225,9150593984536695742522),(233,1504317181419773966),(237,9298276032309361516649),(257,1080943079768596527),(262,8892199938872944361518),(266,33851841631294956146851856),(269,96218878451854),(296,34456525915544702910005266),(297,9334921796641973665952),(299,133603280773303),(303,708169410360627974135089586208),(313,126034796609696959604080660),(342,1008893188419747873),(346,869290946692645017),(347,9150566911255912357917),(348,36269877760486248263516184),(351,4169401059853952352285),(352,981871590654828571),(353,9150620989088137683041),(364,91276150149420264703877134),(373,8486484144393913065499),(375,120409006784668),(388,12987016787981636984849),(389,37478951172067865624117276),(402,869290946961080477),(405,1139544860908757149),(407,12322934004627232448526),(417,139104932995265),(427,220457719136328),(434,100957333674372041076719688),(441,3357699280217485934598),(444,869298644482097320),(446,1558295504352436235),(457,183623811153990),(458,183623811153934),(459,183623811121166),(460,183623408467982),(470,9150666050926625685601),(471,105563317805113),(472,123153423212631),(474,9150593952648576835612),(477,297140370178339762276472905775),(478,9298167937122211668057),(488,34457559077345613054541842),(495,7627107077052457967525339045756980),(498,1139547610761887925),(502,1540279456911474758),(503,1540279456911474710),(504,1540279456911376406),(505,1540278906820018198),(517,864778000075071521),(521,7084337941660029427745),(522,36271058496239748084465688),(527,139101174456498),(528,9150580475388960710808),(529,83569393803297),(535,1558296054712647754),(536,12765561280206010277917),(537,1558296054712582170),(538,1558295504352788506),(541,14765744155),(555,1837521980522823709),(559,8264843959342521901081),(560,11584825526706189361181),(567,869295345544462493),(568,86871887847449),(569,12765583798204147130397),(570,105563317608481),(571,1585333595798052896),(572,13651108585133172252722),(573,12618090910408166268998),(574,190221686366234),(575,13208413755560453529687),(576,1504258906229702670),(577,3691789782859409328379071029248014),(578,1117019163707048033),(579,105563720261665),(584,12987084341976316444752),(585,12987084341976316444704),(586,12987084341976316379168),(587,12987084341976047943712),(589,616567288136508743590943850657),(600,15101288605),(603,13208337187767973240879),(615,33853797224871843798024232),(616,36271648864101102147436584),(620,255042247670801051667463872529),(624,7708172342585058572317944185184282),(628,233653469265962),(654,8486466127797655748697),(661,93696068076206599713513494),(663,106115154436265),(678,37480832969660159670714408),(679,921139219441970303187357696050),(685,136355885326525),(699,788217356233130129),(701,911162559004888571988586995760),(708,1121528813467476129),(709,2039894),(716,103372086837060417840930838),(718,2842752),(722,134706416558269),(729,17833685210873310782750726),(730,3473536),(741,213856219643910),(742,2941243),(743,216055242899462),(744,14206428078128464511811598),(745,213308745809960),(746,9298028306845622304814),(747,222652312666118),(748,224851335921670),(749,224853617901608),(750,1508763056686546982),(751,3481969),(752,576514084792041504),(753,3547451),(754,576527279736946744),(755,216057524879400),(756,218256548134952),(757,102815008776220),(758,869297544030838929),(761,3186967),(762,38689205305893830237872153),(763,3449113),(764,3186971),(765,34759827421229969580310534),(766,155582103371782),(767,3318043),(768,3383583),(772,3514655),(773,3547423),(774,3350817),(775,220455571390504),(776,216059672625224),(777,3539072),(778,3187043),(779,3186983),(780,106114953126063),(781,17531343052985563827470346),(784,218258695880776),(786,17531121683048928624328710),(787,7084391984856363180065),(790,4722830383870988599310),(792,3547439),(794,921139219441970303187357958226),(796,96718788480624495413166097),(797,1008911880251736097),(798,3350835),(799,3318099),(800,3383607),(801,1121502422503948460),(802,16926990841658739207225358),(805,3547447),(806,8486367051903113371681),(807,132503433502889),(809,626464155521392690510996897824),(810,2629947),(811,2213875027614594449422),(815,13208332681418425950255),(817,37478951172067315868303388),(819,11806479192865622130736),(821,309521584070549411513952870417),(822,3547457),(823,222656742391880),(824,3099395317538511470598),(825,10551929453568162258970),(826,4722803380414092361745),(827,563003285842886688),(828,139102986346675),(829,224306009833544),(831,3383631),(834,3481935),(835,3514703),(836,70374918938706),(838,4722762847470307696671),(840,3383639),(841,2842967),(842,3449175),(844,3514711),(846,1414163272303001647),(847,94909974701358819785981999),(848,3394610754722914844686),(851,3514715),(852,86445058993852977741291542),(853,37480131907821365445066780),(855,1824024375511933004),(857,9150449851754151936057),(858,316949224343182217754622492704),(859,111225898279994892218802223),(860,13577366650332568223761),(862,38688983926947801253593119),(865,13651153631026661179442),(866,3449191),(867,3481959),(868,31435871780662889834799186),(870,136902151184556),(872,2973999),(874,3481963),(879,1504258906498195536),(881,13688002049638943612954),(882,1135030266030686301),(883,3984830019282997207066),(884,13577312604388663763017),(885,11437814574651831443511),(886,3416435),(887,4280162598437968822346),(888,35063091961364546388115530),(893,2842959),(895,138555110064257),(896,36574175471427282584936465),(897,1135043461714329808),(899,37783396497502685851615297),(900,96718788228419618752167965),(902,963870386419859479),(903,123709622509688),(904,93696215650149293718151206),(905,62128917282904),(906,968370137823649937),(907,576529479565672540),(908,3440768),(909,36573880323514957748928556),(910,4722884453457749278807),(911,4722659247634904252433),(924,14020088508101262057501),(931,864774697848676383),(933,11437733490063571353655),(958,1013430876934234265),(968,1396207697464320022),(969,1116994973847191595),(970,213310893555784),(974,963870386016215063),(979,4722911480553876947000),(984,1013430876934512799),(989,1121499673859113140),(1010,76473745659151227903459504),(1011,9298140883638609731611),(1014,136355549028477),(1024,1008893188151312417),(1028,8265123235304366096417),(1034,940945658153457411926734372944),(1035,1139543209829400749),(1037,12322934004627232448586),(1038,1085473624679514269),(1039,1139544861982597307),(1040,9150621011627119288416),(1041,9150621011629736509529),(1042,576496490458251296),(1043,9150666047626010296409),(1044,3449209),(1045,8264979067335235330075),(1046,36574286124865180886564896),(1047,12986944725439260139551),(1048,1121502422235340957),(1049,8486484160886587252763),(1050,68727060693040),(1051,3383424),(1052,3088695),(1053,9150598489787470192799),(1054,576527280542253112),(1055,576514084792107040),(1056,576514084523606048),(1057,8855473062466563088465),(1058,8855148803293056737310),(1059,576523981134807078),(1060,8486150848330982481935),(1061,544999334170386520),(1062,1121528811319795872),(1063,13023977843319485694008),(1064,11142297321521979711530),(1065,11806425149669892284448),(1066,8855419025868775497821),(1067,3506304),(1068,576478346570055697),(1069,9150287688076867641403),(1070,11812519982),(1071,8855301932278463569979),(1072,10551947470165694996494),(1073,1360119526280519694),(1074,1008911880251637793),(1075,1020099166546597742856454406176),(1076,1013397337400287374),(1077,11437526296992653131814),(1078,599232500292496182946830958606),(1079,14020088512500382261301),(1080,14508844018487257410519054),(1081,102266998014131),(1082,2596457950850820285393709006323743),(1083,1135039062525976672),(1084,869296444452176025),(1085,9664061455),(1086,968361891486441614),(1087,6973580914923319853086),(1088,3514721),(1089,9187577554574884929689),(1090,1085473625350676640),(1091,31133049948863736691679246),(1092,3449143),(1093,86322065391674),(1094,27808651491857247890653210),(1095,3416379),(1096,118208171532312),(1097,76169447916704787734986908),(1098,3099395317540793450536),(1099,1139531664957218976),(1100,106115288629401),(1101,3481903),(1102,13356005721447651041327),(1103,16926990828142991851642902),(1104,36573216146123571549315086),(1105,508956787752542225),(1106,2547999),(1107,4722830383871055749134),(1108,1080983763846643793),(1110,2810191),(1111,1630371792168960091),(1112,1139516820342284448),(1113,9150593984536427307062),(1114,3416445),(1115,9150593972441799458873),(1116,11437828105237896151062),(1117,13577348635934461534225),(1118,102815008776282),(1119,16926990787607296603275286),(1120,1085473625686343855),(1121,18136064257745605194104854),(1122,3416411),(1123,1134993976173994014),(1124,138555109933185),(1125,139104597442780),(1126,1117015863494451230),(1127,136355549806721),(1128,1117015865105063990),(1129,1139543209829310624),(1130,26599578080260235488075790),(1131,127005875363982),(1132,8486484121853924925523),(1133,8929260079443331440723),(1134,1134992872366907451),(1135,8486340029205837258813),(1136,13208413754460270542886),(1137,1089957978155278366),(1138,1117019166458519654),(1139,14508844000472858901004302),(1140,9150670557827942449320),(1141,8486340030308973068315),(1142,576478346570022926),(1143,106115422937269),(1144,1414163272302977050),(1145,777502516148277351237173575727),(1146,1116994424628682904),(1147,200662080110598),(1148,139102919286941),(1149,3449203),(1150,1080950778497736734),(1151,1135039612752101545),(1152,132502963200105),(1153,9298244482376448442537),(1154,8486484158686758821927),(1155,3357685765020355543046),(1156,1670866251771428886),(1157,12617998387),(1158,869296994879168672),(1159,1918659564040838266886),(1160,1918673076490464280582),(1161,14315218372491477352488),(1162,9298275992726473170974),(1163,1360119526213337102),(1164,8053899350),(1165,8264825944947636494359),(1166,8043428983966091452445),(1167,76171218835662161023672476),(1168,86867928424473),(1169,11745214503),(1170,139104597278781),(1171,96718788444595699669467183),(1172,1117024663614005338),(1173,7084261359569871495198),(1174,136343804387383),(1175,136352327213111),(1176,103915594293390),(1177,11745435790),(1178,126456052441230),(1179,1139547061408858332),(1180,11585073225236054728730),(1181,1630362444843409455),(1182,3416427),(1183,11812593703),(1184,1085473625686335657),(1185,15906513073),(1186,139102986403949),(1187,576493741612089391),(1188,1013416029702013078),(1189,100615985487896),(1190,1139544860908855483),(1191,13577871088677286715472),(1192,1711436585461579836),(1193,16644833409),(1194,1657393389933035568),(1195,7084252354570109820987),(1196,1117025214578606288),(1197,1013430876397363357),(1198,1117024659587473438),(1199,1035933475129811008),(1200,79167052046365),(1201,106115020226720),(1202,17833685210871661313736710),(1203,101716906614956),(1204,74960522106096258303393944),(1205,106115422855322),(1206,106115221528736),(1207,16980386011),(1208,12987016787981636993041),(1209,1139544861244612796),(1210,6715398548333900587023),(1211,10551929440923711389721),(1212,27506272503542194532073478),(1213,563016481593032760),(1214,576511335945879578),(1215,13429788193594314154028),(1216,16926990841650492131688462),(1217,11677425707),(1218,1630371792168960074),(1220,869298094524833945),(1221,1558296054712229917),(1223,16443203765),(1224,10551803340134145040406),(1225,1117024664419311718),(1226,12765709902292852490266),(1227,986376289995956366),(1228,1292563883072307222),(1229,9335169527061702738093),(1230,1139516820946149533),(1231,11437373169657520209951),(1232,3408000),(1233,4722929486155286315037),(1234,1842040971433844776),(1235,9297861653862831333457),(1236,15200693646216236204092),(1237,576493191252230170),(1238,576491542320398358),(1239,4722911466257004249113),(1240,106113609965617),(1241,1013416031648391321),(1242,1950088878576943126),(1243,13577312604388260847663),(1244,3210111812980367835146),(1245,13208413754460270772294),(1246,11584965138294637977631),(1247,12765561280205473407007),(1248,576493741612089370),(1249,106114683740217),(1250,106114483200145),(1251,1288047087694594065),(1252,96718234826095207838384153),(1253,1116971881083052113),(1254,544971292731113504),(1255,186368428949510),(1256,25390246441298028774383656),(1257,67706967188404633487999009),(1258,1139540462862344379),(1259,576478346570055702),(1260,1121502421430042769),(1261,1508769654561849426),(1262,1504258905759424519),(1263,15975456864322930016288),(1264,436884902009831455),(1265,3357699280767241740306),(1266,4243237582343909343319),(1267,83567246057501),(1268,37783101318056363772248104),(1269,72542670448848202592682128),(1270,1085473625619144864),(1271,68727060889680),(1272,1657393389933232225),(1274,103366642786331),(1275,85772108046369),(1276,7121285486199063249056),(1277,128457260727661745998151750),(1278,8486322008206566809616),(1279,1085473625686147217),(1280,2596455474971368998528150712025120),(1281,183624683593798),(1282,15090940898555117887506),(1283,846853145309220565352855535686),(1284,916177787583101432530488442964),(1285,199018182058061),(1286,198465338834984),(1287,995398333932740763),(1288,30829305680793252013359110),(1289,139101174456474),(1290,133053457809562),(1291,1950157048700657686),(1292,15200693613226860347424),(1293,96718677800186443045756969),(1294,562985691509030944),(1295,12618090917005437370455),(1296,1288065229636452369),(1297,8855473083357954695207),(1298,896303046813430451631955460136),(1299,7708107968796173888456230609363004),(1300,13577366650333038387277),(1301,1085473625417711761),(1302,138554573062273),(1303,12618090908207934595091),(1304,1121502421899804825),(1305,1139540462862344349),(1306,1089974476467519668),(1307,576524531696156754),(1308,2213875028714106175502),(1309,132502963167313),(1310,1139544862049927341),(1311,10551785325185745502233),(1312,1139544862318100653),(1313,626472622282310604104041676952),(1314,34156139337730741036646417),(1315,13651153627726985224245),(1316,15089684367317892415494),(1317,1842034374364004401),(1318,13208413748962376736809),(1319,10551929453568162258958),(1320,6862873421734660751393),(1321,36272091640008665385730100),(1322,9334921798840191492241),(1323,103916332564659),(1324,869298093987979421),(1325,1085497268072095913),(1326,205064556347464),(1327,9150593953745940783137),(1328,562985691509047338),(1329,13208332681419164295238),(1330,97318054518921),(1331,1630356946144419851),(1332,100067437822119),(1333,316949224232501751111798423584),(1334,12618090910408166268950),(1335,1504264404458881038),(1336,2332704912893443004169322554957849),(1337,16926990841650492131713038),(1338,1139544312226742453),(1339,576493741612023834),(1340,824246703410585742),(1341,436884901674221593),(1342,37783396502006285545832488),(1343,1585329197751697440),(1344,1116992773347090489),(1345,8892199941622461694112),(1346,1842004685268148230),(1347,11806479223652350337056),(1348,1747432393037717551),(1349,1819489987075645487),(1350,14698373279),(1351,12550840474),(1352,132504104591526),(1353,132502896615566),(1354,4722659249284238802973),(1355,1013412731167154318),(1356,133603280773301),(1357,106114214731921),(1358,1139516820744831129),(1359,106115020071065),(1360,869295895300276381),(1361,235301998436383),(1362,139102986313901),(1363,128108541165735),(1364,127005405601961),(1365,1085497266528559277),(1366,183624549400590),(1367,10551947455322220896270),(1368,38219077857660543034895253730585075744),(1369,13651113095330338922551),(1370,134706416238771),(1371,563016481593065532),(1372,109417084843005535440339018),(1373,14020102025498824507437),(1374,18438037404183536125165574),(1375,1008908577555210283),(1376,1089977225246589082),(1377,11437526291494759350297),(1378,126447528566823),(1379,8855274904080005603375),(1380,111829918476942290041921591),(1381,1878064824006098994),(1382,576487143736950822),(1383,11437499272096421175334),(1384,1085473625619234989),(1385,139102919041178),(1386,139102919057565),(1387,1139544862250991793),(1388,8486511180284925698087),(1389,11585118260682304167978),(1390,10551803352778528759833),(1391,1666395641519857714),(1392,86871082655759),(1393,68727060430865),(1394,576486592974413846),(1395,12617969311018801094687),(1396,544988887132012576),(1397,8855274911783164182555),(1398,544988887400448032),(1399,132504104607790),(1400,28455182449),(1401,120409074057375),(1402,9335169527061367193780),(1403,12550873269),(1404,12416573609),(1405,9335142475223409262765),(1406,842268248410013742),(1407,1135026963334570077),(1408,1013397337601654926),(1409,9150287705671201398812),(1410,68727060840490),(1411,1761334),(1412,1035929631336038575),(1413,37783396502000237560561704),(1414,183624549400646),(1415,4612194960923368480800),(1416,106114617319566),(1417,96217938911248),(1418,15435980899),(1419,120409141239967),(1420,13023865240132715405329),(1421,316950431165883833704062992415),(1422,9298172442927036629148),(1423,846779546699473050),(1424,1139547611231781052),(1425,1035927977571672118),(1426,106115422920864),(1427,101716906598572),(1428,1121502421899878560),(1429,1139544862250991788),(1430,139104328556725),(1431,4722803382066446860314),(1432,1139516821147680944),(1433,1121528813870096557),(1434,1896078671618916402),(1435,1630362445313171503),(1436,871584746666182607667114770464),(1437,871584749912845593437014818848),(1438,136349643120727),(1439,4464621008333423632416),(1440,9150404799260976144438),(1441,508942496047685664),(1442,4722884429816101527578),(1443,1135044011469701289),(1444,5829855740962542395422),(1445,576529479565713500),(1446,38690238458684245210308696),(1447,1117015867252736089),(1448,1499222),(1449,576522881690099729),(1450,123708011454494),(1451,14698102877),(1452,1504255606821888014),(1453,576522881220673568),(1454,4722911480553876881456),(1455,8892344068353730928655),(1456,4722776342873476685846),(1457,1121520015226929305),(1458,12322888965331752443921),(1459,100615985487958),(1460,1080987620392304784),(1461,1612351895497400358),(1462,74960522106096258035064984),(1463,1288055334098952214),(1464,1139516820879220912),(1465,1134986279256858705),(1466,7896044216647773003834),(1468,11141234734),(1469,11811299343),(1470,916151800548492188689950965810),(1471,1932092624492609558),(1472,1135033558256771143),(1473,74962293209700666021634215),(1474,139101174472872),(1475,7084252339176946802713),(1476,106115557032093),(1477,851276548451590160),(1478,9150598488137800089752),(1479,10551947454772330766350),(1480,16106922065),(1481,1008885488952279121),(1482,1085481872090595501),(1483,824246703410593945),(1484,14462490573459618586630),(1485,16913006721),(1486,1013406134097330321),(1487,2039922),(1488,539798077934836394163725131790),(1489,123709756489886),(1492,199018182041642),(1494,106115557187752),(1495,9335115474518849102011),(1496,1139543211641364653),(1497,1794141),(1499,1013416031648415889),(1501,18438258805648117498970122),(1503,1121502422705234089),(1504,113643749955257346237980728),(1507,132502896386190),(1508,1139534415615213723),(1511,1878064824006230066),(1513,8855148803289835233310),(1514,4243219567945466994775),(1517,127006546452649),(1518,1013416030842986649),(1519,11437499272096421175318),(1520,1139543212782157992),(1521,981870484633411611),(1523,69518842685763405895426071),(1524,123159932829771),(1525,837769589873303595),(1527,123159933321309),(1528,85771571437601),(1529,702645114417979425),(1531,711654509138894875),(1533,7896044219949998620695),(1535,27505239328232134236430353),(1537,12482633771),(1539,86446239585456102966550542),(1540,9150620988537844391975),(1542,11437373169657520111647),(1543,869298093987987513),(1545,869298093987979409),(1546,96718788444595699669393440),(1547,11437247068317056942099),(1548,1819518574713471015),(1549,1771099121151472033814),(1550,106115490054177),(1551,13356005721448120803375),(1552,869298093920878737),(1553,132502896500881),(1554,869297544030847121),(1559,1013416029702013070),(1560,1824026575072108616),(1561,1837537373954220104),(1562,222109000056931),(1563,36271648864101102483046444),(1564,2434168958625145284384547842457644),(1565,10847144907794660253719),(1566,63145794043468081231188187460934246448),(1567,788217906391629969),(1568,30829527068746484547903494),(1569,233653469462570),(1570,1751932692720738310),(1573,1085497267669303441),(1574,1139543762806513837),(1575,1794075),(1577,11812593679),(1579,1751930493697449994),(1580,101716839465128),(1581,1085473625216540847),(1582,55616786528941771532173456),(1586,162181455118376),(1588,1139547611231649980),(1589,13872496542763753201720),(1590,891425031574052344718489354278),(1591,6288294709540321106910483858055195),(1592,136189122091238943172161781766),(1593,16624648692778191305195530),(1594,17833574498879822037737478),(1596,9187347846801076322464),(1597,1823983689688825871),(1598,1085491220019675281),(1599,1085491220019667089),(1601,9187582054325886066848),(1602,1292559484488859662),(1604,139104060121269),(1606,1010270902270517682980094640178),(1607,130872123647542003302268975),(1608,869293695672983697),(1609,7261399777570449922909246547361830),(1613,19646963250823612227272719),(1615,9150404801458388541468),(1616,9298276025712023183453),(1617,11812323374),(1618,119855156830301),(1619,136345952133207),(1620,1040437629479772335),(1621,106394622792077815088644128),(1623,26296202859679909463449626),(1624,13208332681419566800943),(1625,14314966166514163875880),(1627,131951059804241),(1628,7895909108658951888924),(1632,819741997224288271),(1637,15033958529),(1638,9150404794861318774800),(1640,47755779860478496921092122),(1641,9298140877039728304144),(1642,14315218390085811142728),(1643,436899193714614286),(1647,225330477396380492665574211590),(1649,37782510950181813489213480),(1650,134702188298408),(1651,6863008500583537827867),(1652,297140974715045566830726447156),(1658,113643491624268673533354039),(1659,851283145454321821),(1660,1139540462795194525),(1661,111829881506892948957519927),(1662,138542827675707),(1663,1135039612819316912),(1666,1558298803491299357),(1668,104578946288075717856411679),(1669,13208386727914703872047),(1670,1085473625149415596),(1671,117651435413527),(1673,284742833684348257466149306374),(1674,10603585551),(1675,16912490593),(1680,1139544862251032757),(1682,1080966172666880043),(1683,1080963428250927248),(1684,1085473625417654417),(1685,837756396002205711),(1686,98967926177959),(1688,139101174456347),(1693,1135039612752240809),(1697,711654513232846881),(1699,9150422813660022513722),(1702,8043483056850581823569),(1704,85768416796697),(1705,85772108308513),(1706,1139516820207952017),(1707,9298275989428407902297),(1710,9298239962829606887517),(1711,9298122867041077305433),(1716,8486186877131357364311),(1717,981863889644150799),(1719,76170370100764090078830625),(1723,1085473625686122641),(1724,31133086873864435977625614),(1727,79171347030047),(1729,9298140900131283918875),(1730,869293695404581009),(1738,1135009369000632363),(1740,8855504605810728960144),(1744,8043618171433854951451),(1745,85768416796703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d2455c0390205 0x16e43ed49878aaa 0x1024207867a931b 0x27ce02483968813) (w 0x2dde1ce84470929 0x17625d2c0bb0201 0x3214081407d80fa 0x125a5d5c037174f)) (q (w 0x2dbc1d386010d62 0xf5c0378670976b 0x2ef60ca81e29773 0x6c00481951579) (w 0x4040f381e500ce 0x9b430586310206 0x2aae27f8aaa957b 0x2f0e06a81430219))) (q (q (w 0x19b41a08abd067d 0xa6c179833a957b 0x6c40dc85d702ce 0x79c0f2817302f2) (w 0x12420d8c66d0c62 0x17041ff88571102 0x2f1630586128373 0x1c2c5134bcb820a)) (q (w 0xbe430988370cda 0x22d44d04a278b7a 0x2f460dd89aa979b 0xe525ebc14b0219) (w 0x22b450f46fb8df6 0xf1c4be48ad8902 0x2f6634c847a92fb 0x16b25f2c3c70869)))) (q (q (q (w 0x171c3ed4bed84f6 0x1b8c5644bf58f82 0x2fe62e187de8dc7 0x13f2364c4ab0d91) (w 0x2bdc51a48f791ee 0x300612487b897fb 0x30163ef85c30f81 0x287c27689fb0d2d)) (q (w 0x27ee255835d13ca 0x23da50fc3cd0869 0x1bba47bc1bf036e 0x23ec215863507c2) (w 0x2fe2215c4e50da6 0x2e6c2d487c10b1a 0x163628f8ccb0932 0x88c60283e502dd))) (q (q (w 0x12645cd858d043a 0x157c3ec43e59996 0x10dc3ea89e50b1b 0xfdc5cf84170fa6) (w 0x332c1f284ed0932 0x10dc3ea43e5980a 0xec2af87d9115a 0xe6c1fb87d30e5a)) (q (w 0x1c3c1f2878f0772 0x12643e085c3180a 0x30121f2c7dd1996 0x18d62938499973e) (w 0x72417043e587ca 0x2a0435941cf839e 0x1f544fd87d88d67 0xf941fb87d30abe))))) (q (q (q (q (w 0x332c60284170fba 0x18d46658b9b12de 0x92414a43e597ea 0x1b7c25589da8c6b) (w 0x12ac37846ef878e 0x51c25146f186ee 0x158460248ad88d6 0x126624c83c70fa6)) (q (w 0x12645cd896f0fa9 0x74428f44999996 0xd8400a85ca93b7 0x12841cd8b0d072a) (w 0x1b421584430de6 0x1a9c29a8435085e 0x1b4c36b88fb0d0e 0xddc2b984ab09ca))) (q (q (w 0x157c27685930fb2 0xf9424c8ccb173e 0x2e6c4b787d51736 0x1bbc3ea406d9996) (w 0x1f642b084370fa6 0x12841cd85a90a76 0x1bc43ea442b973e 0x2e7c24c853b0fb2)) (q (w 0x1b421584650886 0x10ae5cd8ccb07ca 0x16ac28f89db12cd 0x2e6c21585911912) (w 0x157c0368bf507ca 0x1f6436487d287cb 0x16a422184650faa 0x161426a84bf0ac2)))) (q (q (q (w 0x332c5cf806d07ca 0x30145cd8bf50932 0xf9601c872c80db 0x10ae1ca83770fa9) (w 0xe5224cc0cb0f5d 0x110c34284a10736 0xddc08086a10c0e 0x161641b8a1889ab)) (q (w 0x218c3db88a70f2d 0x1b2642487828d43 0x1da2369c3c707e5 0x1b43e387b50e12) (w 0x1bbe22184948daf 0x15ea378c2130a25 0x15ee2da85850bbe 0xfca424c12112ed))) (q (q (w 0x262c3b149778d32 0x276e56589a09317 0x113421a837d19bd 0xd7c1ac88c5089e) (w 0xddc35e89a10d12 0x56c237437d878e 0x11be0248104889f 0x1c8c39f80831155)) (q (w 0x279608a816302c2 0x10d4082839107e5 0x216608c885893f7 0x16d24efc9df0c25) (w 0x112424944e989d2 0xc6e18d8cf69433 0x1dfa26bc4d70a45 0x1ddc3c08785057e)))))) (q (q (q (q (q (w 0x1b542da4a818eb6 0x16e441b89a89597 0x63c0f649a989de 0x2fd62248a7e9737) (w 0x2ff25fcc3b70929 0x125a602c1d51642 0x15545954c0b874e 0x84c35c455582da)) (q (w 0xc644c785aa8d73 0x133e0cd84ce9823 0x215a613c28918d9 0x2d42194c298d0e) (w 0x13a61bb84e89857 0x10d2463c8c70f11 0x311e1e38c2d86ee 0x19c25e6cbcd0b3d))) (q (q (w 0x26fc03583d50032 0xc3538b2f0862 0x275c42b86090202 0x178441f836d0176) (w 0xc0db890e965f 0x275c08082e1002e 0x268444788570c12 0xfe41fe867a9893)) (q (w 0x1b7e61486de98a3 0x31561d2839f0cf5 0x10ca62fc1cb099d 0x11742f04c618182) (w 0x1b44124c638b76 0x319e198813105ee 0xd745bfcb7f10ad 0x32061098a1c98ef)))) (q (q (q (w 0x1c5a5e6c2f91799 0x83c48947178a7a 0x82619f833d0412 0x32107c97907d9) (w 0x25b4036400d801e 0x25b6232843c801f 0x1532642c11b0e11 0x1b44d04c878706)) (q (w 0x13ae56584ea9917 0x2b2e3de82a30f59 0x32563fa80cb0f71 0x184a3a3c7470f8d) (w 0x1b1c65849b5936a 0x32665cd878e992f 0x32760b484ff11d1 0x78a656c2491355))) (q (q (w 0xa9c39d4cb5840a 0xf842a54cbb8e42 0x1c2c17c8bcd0b36 0x31d4080454b906e) (w 0x23414d829f05ea 0x23b42c288250c16 0x31d6198806d0c26 0x315c16f82f30ba5)) (q (w 0x311465940fd81fa 0x259407e89d7135a 0xcc403686130bc6 0x32ce01f804501fb) (w 0xd0463a82f5053e 0x1b441b8669067e 0xc7c1764c758662 0x58c1a84cbd81aa))))) (q (q (q (q (w 0x21c601b8870997f 0x330e23581570949 0x1d1a662c0490731 0x102c3a787810242) (w 0x1d1e25587fc8817 0x331e3c289f10f15 0x20fa664c4010e41 0x8144aa4ccb96ae)) (q (w 0x1b4e1ae86d2999f 0x215a66ccadf0fed 0x21dc35b4cdb80da 0x1ade03687c70ffe) (w 0x14ce29983c719b1 0x336640982050fa1 0x2e4e65b8b930ffd 0x1e0c4718bcf1915))) (q (q (w 0x170435a47878f0e 0x238e44088568d6b 0x21825e7c0830205 0x17043da4861978a) (w 0x1e2a4c1c7931306 0xdbc61b4cdd8b76 0x3386112835299bf 0x2141f84ceb82c6)) (q (w 0x33be2b1802e99db 0x2f3a2a8c55115ad 0x1c8c39f8765006e 0x16fc3ef47658eb6) (w 0x16dc3ef4bcf8fb6 0x2fec5d2876499e3 0x232401747658206 0x33ce1a1895297f7)))) (q (q (q (w 0x1f12438c0bb10e1 0x1f243e187cd08f2 0x1f360b68afa8f87 0x349257dc3ff0925) (w 0xb241a54cf7840a 0x16240364d018462 0x34060ae8d008b13 0x3052053c5bd014d)) (q (w 0x11ac4ad45c78b8e 0x6360c6806c92b7 0x28625fcc5c517f1 0x33cc0364a198b76) (w 0x302e2e28c0a982b 0x1f4a161c5c10585 0x170c31c41498292 0x1eee2b187ba8c73))) (q (q (w 0x1b2602c1d11809 0x48c2fa49f993f2 0x2d2e2dc8b4a8beb 0x2d724d1c5bb1345) (w 0x17145da4b5d8b7e 0x2d362e28b4c976b 0x21d2535c5c914d5 0x170c32945c98b92)) (q (w 0xcc4036833e8b87 0xb0e2b982c2867f 0x1e9a1bcc37900d9 0x16dc38b46538b7e) (w 0x16f62de8bcc8e2f 0x1ad23d3c5c516b5 0x24ac3ba46b587fe 0xbf617e8aba90eb))))))) (q (q (q (q (q (q (w 0x233c5fd8c15005d 0x2a0c37f492b805e 0x1d6405b87ee9507 0x16dc3f040b78b6e) (w 0x24ac01784650fdf 0x58c05b4abb8fbe 0x2de08a816102a6 0xbc3f7c7ef0fbd)) (q (w 0x272e4e587da96b7 0x2f3639d85bf0e6d 0x24aa55dcabb086d 0x3043734bfb96aa) (w 0x3056678802e8dcf 0x33c63fc85b70ff5 0x340e39e85b70e75 0x305440c856d016d))) (q (q (w 0x2de495802f0ade 0x1014041856d0b31 0x1a542b487eb0eaa 0x1dba041caaf0c0a) (w 0x15a43fb45998ad2 0x45455d85990106 0x2fec495815b02c2 0x2f8c47840838ade)) (q (w 0x149c25083f710da 0x16642d385208b33 0x223c342842b0736 0x2aec3b286030c0e) (w 0x56c0a98161022a 0x15b45fd892b02c6 0x14bc3c782f10466 0x20c05b8941062a)))) (q (q (q (w 0x218c5d0452f8ade 0x1e3c3b286071136 0x1ec02f87d28b33 0x19e4250829707ee) (w 0x5c41cd85990886 0x226c34281e70856 0x1d9430286070d2a 0x23040fa878f11de)) (q (w 0x5bc15e832316e2 0x31342b6852f0ade 0x54c0b081151576 0x2fec495816302b6) (w 0x1f6c0418527016e 0xf9401787df0b7e 0x20e495816317f6 0x1944b181d702dd))) (q (q (w 0x2c41dc823513fe 0x196041892b179e 0xb4032887b0419 0x2a4c3c740b18106) (w 0x234c681803b016f 0xb403280830162 0x24c41a84065979e 0x19401740b18432)) (q (w 0x1ef42db87be80cb 0xa5e37d843283af 0x3043f385b70ee1 0x234c5ad42bd99e2) (w 0xaf432b43e58106 0x5bc4b181f503ae 0x27e454182f100ca 0x8346778abb110a))))) (q (q (q (q (w 0x2214129808307ca 0x5ba032c08307ca 0x22144958065089e 0x1fca032c3e50106) (w 0x1f8c39887f500fe 0x1dc42df876c8107 0x1945e7802e841b 0x1ee42df87bc805f)) (q (w 0x94e2e287d680cb 0x21046af8c631971 0xf96614807e857b 0x1202227c35d07e1) (w 0x28aa297c35d0bba 0x158c017459982c6 0x169e4a387ae805f 0x177642089a7107d))) (q (q (w 0x372297c52f0fb1 0x37621b844101da 0x276c376853311b5 0x357c224874c81db) (w 0xf8c24b84950802 0x350c22f874e8a67 0x195e33c816e88bf 0x19e63a680810f3d)) (q (w 0x1bee3a282b30f79 0x20f2192c1550649 0x86c3c74755854e 0x1d960658c2c8437) (w 0x4023b7ca3d0b51 0x17423f3cc071b42 0x8142c247eb8102 0x21b65e281008fef)))) (q (q (q (w 0x2fa2442c3770ff5 0x1e0246dc8850b76 0xea42f048ef99ba 0x20408148f1824e) (w 0xf541e8492b8092 0x297c3e743d180de 0x250643a87889263 0x20424d3cacb0f2d)) (q (w 0x27e63d287cb0546 0x28ae3c18bc10f11 0x253e2d7894f0699 0x29ca51ec44b165d) (w 0x1e9c4084a5f8092 0x238e4718b3a9507 0x227a549c2a3014d 0xc1c3df489f8102))) (q (q (w 0xcaa46ec8dd0ebe 0xbe42e4432b8aa6 0xfb61ae83ec955f 0xab64008a9f0559) (w 0x20063d180910f05 0x1da43e381310e65 0xe9c3e541338266 0x2b2e1d588869577)) (q (w 0x30ca597c3a70f71 0x2cee24984970746 0x1d8a5adc08b121d 0x5ba4b0c77b12c2) (w 0x2e864588b71856a 0x2f0601d8207110d 0x136a5fdcc830b61 0x228c393451b8a36)))))) (q (q (q (q (q (w 0x1f62603c7a50eba 0x1f543ee858b17aa 0x2c84221855f097e 0x2a9423281d103aa) (w 0x75459087dc97ab 0x24245644c1583a2 0x1d9c3ae80850492 0xec03f49098e7e)) (q (w 0x2b243d187a50e4e 0x1a94351868511f6 0x1cc203fc3c70862 0x1fcc3cf8d6b1596) (w 0x1d2203fc07f0fea 0x1a8e3ea879b14e2 0x7440ea85870b55 0x1fe0fa807e8b0f))) (q (q (w 0x1c8c3b38bff0eb5 0x27ac08a815300fe 0x161c2c8853b0abe 0xd0c11582190f1e) (w 0x110c0b481f5005e 0x119460a8bd508d6 0xa84484407f954a 0x161e3b0873f0eba)) (q (w 0x1f0417b89e71049 0xb3c2c8853b0b0e 0xb3e036846508d6 0x1e425380610025) (w 0xcec41b866880c3 0x5b40fa80610532 0x186552846b02d2 0xbdc03081151049)))) (q (q (q (w 0xb3c03687c103ea 0x5b40b48aa517aa 0x2a94235876303ea 0x18660a807f0ac6) (w 0x1e655284650fa9 0xf1c017806d0d11 0x1e6552844300f2 0x7440ea8b210f99)) (q (w 0x305403080790f5e 0x2bd2030c5610fa6 0x75403cc16d0ace 0x11f203fc06103a2) (w 0x6b40b742cf8b3a 0x2f45fb875e8b0f 0x24265e3878e8b3b 0x279e5f1859d0f65))) (q (q (w 0x2445e589cb052d 0x275a14bcc0706ee 0x46c3b149cb816a 0x271c39349eb8f82) (w 0x275c42b80910c12 0x2a960dd8a7694e3 0x24e2564c23309ad 0x180c4478bdf1386)) (q (w 0x12a24e1c6051112 0x32c3ea4acb8736 0x2f8e017879a97ab 0x2ffe017832912d1) (w 0x301e3a682a10f89 0x1f6a60acce70f3d 0x30b6276839b0a1e 0x1d52641c9eb0ef5))))) (q (q (q (q (w 0x2294082475592ba 0x1bc61d586f0820b 0x203c3fa8479100d 0x81428947e98fd2) (w 0x5b42b18556901f 0x11f445e476f8ede 0x2d403688570d4e 0xbb422180df005e)) (q (w 0x1f8c23f87f299bb 0xc7466e47e38ff2 0x95c3b7846508d6 0x7e40f24257863a) (w 0x172c30781830366 0x1d42f785f10c2e 0x4414983db04d2 0xd741af80710156))) (q (q (w 0x22842fb88891136 0x181430388d514e6 0x1c8c08a89e50072 0x54c3ad808102c6) (w 0xbc3ae82a7080a 0x1d74017876080eb 0x2fb2055c2a70566 0x2a0c401426984fe)) (q (w 0x20bc1fe845687b7 0x1a4c21845ef892a 0x29da218c3c714da 0x1cea2f8c0c105ee) (w 0x432349c803027a 0x3534420476f822a 0x2ac39f482f907e 0x27961b4867a8157)))) (q (q (q (w 0x305a031c2c700c5 0x14ac1f74a838116 0x1392295c6910c82 0x12d21c3c37f070e) (w 0x199a25ac19d032a 0x251c56686690512 0x190617c81bb106e 0x1eda348c12d0ed1)) (q (w 0xffc4204bed8956 0x1e846578780982f 0x339e0dd885099bb 0x19c2677c6870731) (w 0x2ea400d8cf186c2 0xe1c1b383cd0786 0x1a24255847d0732 0x1b543428377155a))) (q (q (w 0x341e42b86a70b6a 0x4a54cc30f1531 0x4943964013835e 0x11240dc41258f82) (w 0x2e0e5c181f0835f 0x34461d481391081 0x2ae63ff87471571 0x1cd2076c0ed1341)) (q (w 0x11e43bf4d1988f2 0x17d43994d1b8f06 0x1cbc39887250e42 0x1ffc58788048e5f) (w 0x1a641f74d1d8f6a 0x178428485bc87df 0x141c2cd4d1f943a 0x31ec61a4d238676)))))))) (q (q (q (q (q (q (q (w 0x30d60dd886310a2 0x185463d862d0959 0x7ec10085d302ce 0x18560dd8c1f186a) (w 0x2d45ebc09b17ad 0x30d620b84a6983f 0x30fa697cd690ff9 0x5345cb4d3382a2)) (q (w 0x258c4f68586829b 0x1be42a5458786a6 0x298452585290a97 0x1b542778adb09ce) (w 0x26a430985e315e2 0x292c2a54b9785f2 0x270407b82908a97 0x19b414d823d014e))) (q (q (w 0x34d617c86130c96 0x2e5c2948ce90a21 0x177c56d84e714c2 0x184c2f18af10daa) (w 0xe1417c89a907c2 0x2742294c4ef0b7a 0xa7c1c2852906de 0x177c33388350a22)) (q (w 0xf84309866d15e2 0x13bc2de82f91352 0x1a1c27183928a53 0xe5c00183f093a3) (w 0x10a403783cf0bae 0xdc44e88535130a 0x1a64343867b06d6 0x1bb457886d510ae)))) (q (q (q (w 0xf8428287ed1342 0x13bc2de82f91352 0xe34787bd037e 0xd5450584ab09a1) (w 0x2bc436a850d0006 0x13bc2a58a4b0b7a 0x59c3de85050fda 0x27ba001c2110416)) (q (w 0x92449c800318aa 0x14a45cb8a4b0a96 0x14143f686130bc6 0x16f417c89a907c2) (w 0x1dba001c7bd09de 0x27043c4807b016a 0x8f469a80a70522 0x192c33680030536))) (q (q (w 0xbe428287ed0c26 0xcc62240038f7a 0x1a22019c10301fe 0x26621aac44d077e) (w 0xefe0408a3f054e 0x3ba214c3131aed 0xe8c33d444d883a 0x102441f8841088a)) (q (w 0x134642b888116ee 0xabe0fe82af0b09 0x3144eb806b0869 0xfc23f6c8570d4e) (w 0x10da4ccc35d07fe 0x40430086b10dde 0x318a377c441016a 0x101467649d1874e))))) (q (q (q (q (w 0x68e0d181ec947f 0x27ea12bc2570f99 0x10221e4c3c90112 0x9bc4ef407d80fa) (w 0x269652589a51352 0x26b24fdc1550569 0x1b44eb89df05ae 0xf1429a42d78662)) (q (w 0x1b6c2e58621048a 0x141c27e854d0db2 0x6400381cd0336 0x2dac0f48acd06d6) (w 0x16d436386130c62 0x13ac1c189a10dda 0x14f44d442458956 0xf166148b0c8707))) (q (q (w 0x22ba27ec46b0945 0x13b449d46d98956 0x192c49f8ace8db7 0x123c1b983929277) (w 0xd7463b83f307fa 0x123e42b86990d0e 0xbc436a86db0b55 0xddc23e888d0d4a)) (q (w 0x111c3ca46a58376 0x77c16e4447888a 0x2c6a36dc249159e 0x91c30a488d8376) (w 0x18c436a8249047a 0x185630985b5111a 0x17143ab83430ea5 0x10ec6564b0d8b82)))) (q (q (q (w 0xd4c4b18b268877 0x16ec58687589637 0x2e5e03d83f4964f 0x1c9a614c26d0ba5) (w 0xe439d4ce98072 0x2a6654c816e99db 0x34d618a834d15f2 0x52c05a823b19a1)) (q (w 0xa6447a82ed05d2 0x34d4017879b022a 0x1f4c1a683510aba 0x86454c4cd1862a) (w 0x2caa54cccd1043e 0xa5a668c227062a 0x10143c487f919da 0x263c66842978fa6))) (q (q (w 0x20fa10fc21f02de 0x263e3ef87d70b82 0x87c668cbfd0699 0x1f3454c8315005e) (w 0x1d3a10fc02f1532 0xbc3e64a99964e 0x1e243aa8774964f 0x16406f47558e82)) (q (w 0x30144b440df92d6 0xc54017834f06a2 0x36645b64c0582da 0xc5401789d518d2) (w 0x119406f4b6d82d2 0x87c602816316da 0x2f2444b40df964e 0x2f2618a816105da)))))) (q (q (q (q (q (w 0x37c1a188f515a1 0x16aa06fc02f1792 0xd440ea82e90a6e 0x2c9c18a80df02a6) (w 0xbb406d846c81bf 0x52c65e889701b7 0x1e225e4c0df062a 0x337435a87a9195e)) (q (w 0x1cec09388028d6b 0x20e44cf4c698f12 0x49c1ff87270b02 0x24401b81049073) (w 0x20e43d08733133e 0xffc4278490820b 0x31a40828781108a 0x16ac11d853b0d6a))) (q (q (w 0x2d422182e9119e 0x225c14c82cd03aa 0xd444f682ed184a 0x37c18a87d3069e) (w 0x2f2410f802f0f1e 0x12464ba8100820b 0x21143828caf0c16 0x110c41685811762)) (q (w 0x337435a85c107fe 0x87c18a87d31216 0x57408a8bc901be 0xbc1668299020a) (w 0x32bc24846b59a62 0x1c9452287848e0b 0x1aec305870517a6 0x2d466e8afb07fe)))) (q (q (q (w 0x110c467823b12d6 0x2534520853909da 0x1f4c35a853b103e 0x1e3c06f8b27062a) (w 0x4545e4821f005e 0xb3414c810502ba 0x1c1648589808d6b 0x1e2439d8091006e)) (q (w 0xa6416686b50f52 0xbc3c783150fa6 0x57408a8bc9043e 0x233c5e246b5820a) (w 0x20e433984909073 0x21142f04491805e 0x110c46784910f02 0x25ac4ea8b21016a))) (q (q (w 0x1ad4598881703aa 0x2f24082811502ba 0x2c9c10f83150fa6 0x26bc3a7410581be) (w 0x3a406d816483ab 0x2cc440b822b16da 0x25ac60280df043e 0x36e18a8b27020a)) (q (w 0x41406d855d05a1 0xbc0b68169164e 0xc54017898681b7 0xc5406d8b2b0aba) (w 0x35e43d140df8686 0x1f4c5a089750e86 0xbc10f811501be 0x181444488b881d3))))) (q (q (q (q (w 0x2b84082c17b0206 0x45418a80e90fb2 0x54c386821f0f1e 0x3a60a9877b005e) (w 0x12461a78af712d1 0x37c18a802f01d2 0x3a40b1849081d3 0x3a606f8315005e)) (q (w 0x37c18a802f0921 0x154c12a85388d6b 0x20e629b8570902f 0x454422cb19092d) (w 0x2c34386814f0e42 0x2d3c35a878f0ea2 0xbc3e980e901be 0x53c39083a9043e))) (q (q (w 0x213e35a802f0e1a 0x1e8c39383a91089 0x454427808511a2 0x3a406f8b4f0f1e) (w 0x1c340a7821f0fa6 0x1e82422c6b5005e 0xbc3e988451236 0x1a64227484581d2)) (q (w 0x1d3c15382930c92 0x200c56c87fd0f42 0x3a406f8b4f0f1e 0x211410f802f0fa6) (w 0x1241538704889f 0x1e3c18a87831016 0x182c495877a8e0b 0x1c141ae83f10d36)))) (q (q (q (w 0x2d3c35a878f022a 0x87c3e980e901be 0x2d9465d4705908a 0x1a5c32586850526) (w 0x5ec1ae83f10d36 0x37c5a7878f0d2f 0x211410f87d301d2 0x1ad4382814f089e)) (q (w 0xba450b86ba8d37 0x1cd415383a9092e 0x53c34d880b11ca 0x1ad408a83150e0a) (w 0x211407480df169e 0x53c34b469b889e 0x1a6c3a8844f108a 0x37c5a786b50f1e))) (q (q (w 0x113e10f87d301d2 0x113c3a080490209 0x45418a869b0ea2 0x211410f86b50f1e) (w 0x1f4c5a78c76889f 0x37c07488d1108a 0x3a6017844f0f46 0x19fc5568a8d0f3d)) (q (w 0x23441d484970d62 0x1f4c5a081530f42 0xbc3c6803b01be 0x125a227c115043e) (w 0x25bc3d0467f8b82 0xe2c1b9879f0cfe 0x59a1b9c35f06b2 0x2e401180210366))))))) (q (q (q (q (q (q (w 0xf042fd82630cde 0x159456487dd02de 0xeac0ad80750f4a 0xe543d0839b0742) (w 0x1ac4008837316b2 0xd641af85f70d0a 0x180c30286070c02 0x1dd445588d51142)) (q (w 0x36c08a844f0e1a 0x1ea43e98b4101d2 0x1e3401d874301be 0x1c9c248821f005e) (w 0x4606f8315005e 0xe6c57b8ac902dd 0x1ac411a8497069a 0x2dbc5da86010f4a))) (q (q (w 0x1e84468870d0eea 0x1ad408a8163029e 0x1f4c5a0878d0022 0x36c10f8315005e) (w 0x12f2008c0e901be 0x8c41a681a1035a 0x272c5094023862a 0x45438680df119e)) (q (w 0x1d60b1814f005e 0x20b424b852b0d61 0x1e243c082a711fa 0x1f7446780750e82) (w 0x1c34011816f102e 0x4540b1814f169e 0x1f4c06f80e90022 0xd3203ac0db005e)))) (q (q (q (w 0x5bc03a823515ee 0x3a406d83150046 0x1d648582908047 0xf1c3a684050ff1) (w 0x12f205cc3f107e6 0x9e440f85170316 0xbc0b58af71662 0xc5410f82e901d2)) (q (w 0xbc2b282e904ba 0x1e22074c0e9062a 0x6862418981080a 0x1cfc3a088a30e99) (w 0x68414b8cbb0ea6 0x24a20d0c70d0fa6 0x6843aa8a7109aa 0x110c21082ed016a))) (q (q (w 0x140457089d5175e 0xc543e98b2b0a76 0x8c08a80df01b6 0x440ad815301d2) (w 0x8ec017821f0f1e 0x6ce05e83be8343 0x68618a81a105d1 0x200a14bcb170ef5)) (q (w 0xba411d882f03aa 0x1f4c14b877b197a 0x8c08a8011062a 0x37c0d088cf169e) (w 0xdc476401181d2 0x1e7407a88cf0e5e 0x37c07481150f1e 0x684008821f005e))))) (q (q (q (q (w 0x3d40b288f90046 0x124401181a10022 0x4618a802f01be 0x2264598802f14d1) (w 0x8e008821f01b6 0x15c460885170979 0xd0c119816f102e 0x22640118b31005e)) (q (w 0x2caa011c01101b6 0x28d42b282e91072 0x2cc40178d270f76 0x36c44c834f02ba) (w 0x8c008821f062a 0x8e29b8ab48023 0xd0c69285c5157d 0x365206dc78f1306))) (q (q (w 0x1b406d87b50b76 0x30ba06dc1bb03ba 0x106403f40df809e 0x6940b78c0500ff) (w 0xd3c1a88bfd04aa 0x300c18a8011083e 0x1fba074c06d005e 0x1f820d0c0e9082e)) (q (w 0xb1c3f741d5931a 0x87e036830f069e 0xa5e1498c970c8d 0x2143ec817b0956) (w 0x2e7c3a4879b0abe 0x1fbc20e806d005e 0x3a40d087d30532 0x157c26c87d886e7)))) (q (q (q (w 0x16643cd87490e5a 0x1f4c1fb841d03aa 0x7d4074802f0342 0x686036837306a6) (w 0x3c0d08d0d0dfd 0x1b410f837306a6 0x21343f7400f81d2 0xa5a10fc06d0343)) (q (w 0x1d24255817b010a 0xa64166879b0fb2 0x129a14bc06d005e 0xd4c2d285910a36) (w 0x221a1b9c06d069e 0x1f6401d83731596 0x16640fa879b0e5a 0x1b4017829706a6))) (q (q (w 0x1fbc2af8b9f0a4e 0x3e00780e9043e 0x3a4007858b0fdd 0x1cf42dc8736801f) (w 0x92c11f8910843f 0xa4c148817302f2 0x1eac2dc87a4852f 0x7521b9c06d005e)) (q (w 0x6ec3d780e9001e 0x2134031816e801f 0x259a031c06d13da 0xc541a7835115ee) (w 0x1b44f680631192 0xd442a88a3481d3 0x28b446783150aaa 0xbc00780db01d2)))))) (q (q (q (q (q (w 0x1584008400f80da 0x1b451688cf01d3 0xe86074806c8717 0xefe3c585b90f09) (w 0x7521e0c0810e91 0x16fc3d443a18742 0xfc6036802f0f4a 0x1bfc5218023083d)) (q (w 0xbc1c581610742 0x6ec3d7800f00da 0x30242db880c8717 0x5942c483791a76) (w 0x107c17483130622 0x29cc149823b02f6 0x300c07a838b005e 0x1814444805300da))) (q (q (w 0x3c08a80370206 0xa9c3ef43a18146 0x16ec40644058742 0x113e2af84218ffa) (w 0x7d4473848382f6 0x16240b28313069a 0xe8414c84050686 0x3d41c5800f022a)) (q (w 0xdc029806d1806 0x15943ee41658146 0xa4c14b8ad90743 0x179a202c06d005e) (w 0xa54248c6cb04ca 0x1d1c56c84b518da 0x15743ee855f0ffa 0x14140da802f080a)))) (q (q (q (w 0x16242b986c51112 0x1016036838b001e 0xa540ce849118d9 0x20340bd8d0b0956) (w 0x6d43ee82970abe 0xe2c1a185730a0a 0x2d942c5419d80da 0x16ec0ce8565101a)) (q (w 0x1b41c58343080a 0x1d5a14bc6c51112 0x23240b087590b6e 0x5843a4440580da) (w 0x12442b588e48923 0x101418a8011020a 0x181c3428165052e 0x45401b81030c0a))) (q (q (w 0x4160368c03001e 0x1cec0b085c10e65 0xa6459882351976 0x3fc30288890522) (w 0x284c1a1823b016a 0x59608a806d083e 0x232214bc4831191 0x16ec39944b58abe)) (q (w 0xd340ce823509ab 0xe2c036830f0aba 0x306a0cec6c51112 0x6442f48637042e) (w 0xa54132819d02de 0xcc456882970526 0x141408a81b500da 0x300c08281651192))))) (q (q (q (q (w 0x676444800f0716 0x67414c834500e9 0x3c601806d1112 0x67626a873c80eb) (w 0x45403a860516dd 0x16246814075801e 0x4140b2807502c6 0xe2c007806d1806)) (q (w 0x4165f1806c80eb 0x263a0b2c5611191 0x195c22183f507ee 0x4545688b310466) (w 0x13560368343083e 0x12414788a50201 0x2ff42b288e502f6 0x8ec05a84d50532))) (q (q (w 0xc5420f8a130686 0x1ec08a849102ca 0x1d404887d30102 0xbc007838b020a) (w 0x5843a2449180da 0x1d4040849101b6 0x6ec007810500da 0x3c5aa806c80eb)) (q (w 0x5f40b7449180ea 0x32f41c58233045a 0x232418a8b17083e 0x1d4466806d01b6) (w 0x159c5fe417d8922 0xc54008817d1662 0x124406d802f1192 0xb94668417d80da)))) (q (q (q (w 0x36c50a806d005e 0x1574036802f0922 0x15740be44d582fa 0x13944808d0a89b3) (w 0x1a04341893d0d8a 0x1b2280c7dd0956 0xd742c5451b975a 0x14ac28083988a57)) (q (w 0x67408288db0076 0x157c210800f029e 0x23bc26a8af309b2 0x1d41c5817d0686) (w 0x135624880db00da 0x33c226cca9900d9 0x2fc1e184f506d6 0x10bc2728d0b0972))) (q (q (w 0x24f4362874708fa 0x18a431587dd118a 0x1b943f888db0aba 0x12d458b81e70842) (w 0xec0fa8347052e 0x36c08281bd09aa 0x5143b4814f033a 0x2014007807511de)) (q (w 0xe2c0be83430922 0x5f41a18d1700da 0x1eaa007c06d0716 0x1b401787a10b76) (w 0x15841f587d280eb 0x1bb425585350972 0x222414a86c50c52 0x36e0bd88510c56))))))))) (q (q (q (q (q (q (q (q (w 0x157c2108075173e 0x33cc0fa823b1192 0x1e6a0bec06d001e 0x7d40178ba70782) (w 0xa5e0368161022a 0x1c8c39d81b30e61 0xa5c4ba80370e42 0xd0c11a81dd005e)) (q (w 0x25cc036815b02c2 0x1b40a9823b0ef6 0x6cc62c834e8367 0x8b4672817d001e) (w 0x31620d9c06d0466 0xa5e036822d0466 0xe2e3d585b70f51 0x231c6818bab0102))) (q (q (w 0x4540a98589080a 0xd3c217c06d005e 0x8d40be81b3052e 0x5f60fa800f00da) (w 0x18ac44483c10521 0x21ca0d9c03703ca 0x5f40ea4297805e 0xb1c5db8d268923)) (q (w 0x1b4017855104b6 0x8344388bcc84b7 0x1b408a815b02c6 0x46608c8870896b) (w 0x1944ae84b51219 0x774036802f04b6 0x12440be81f5001e 0x25a403f889884b7)))) (q (q (q (w 0x1b4008802f069e 0xf045d58bcc80ff 0x1fc08a816102c6 0x7d4036895d07e2) (w 0x4456b82790ac2 0x5f4007806d04b6 0x3a403f425b8922 0x54c1a78275052e)) (q (w 0x1fe248806d04b6 0x1b401785551469 0x233c2a882610aa2 0x5f4036802f00fe) (w 0xbc12e407f8922 0x21ca0bec27500da 0xbc0be85670022 0x5f603f806d069a))) (q (q (w 0xdc1038a730ea5 0x2d44b641b38366 0x4545c789c70f3e 0x56c3ae81630e4e) (w 0x1b401781530eea 0xdc539838a84b7 0xbc4638d03080a 0x1b40b18153022a)) (q (w 0xefc0d9821e84c3 0x58c130858906e6 0x454036816102a6 0x87e52f80748367) (w 0x23bc0a7803b0339 0x232416684d9043e 0xd3414c81b3022a 0x5f4036807f06a2))))) (q (q (q (q (w 0x191210fc00f0476 0x232403a821f0906 0xd441a682990366 0x1fc11d800f00da) (w 0xc5452b407f82fa 0x87e293825c82fb 0x9dc036802f173e 0xe2a12ec7ef00fe)) (q (w 0x972130c06d005e 0x1fc036802f02fa 0x5f602488ee80ff 0x9763da85bb0f7d) (w 0x2d1a0b2c1650fa5 0x9d603688c90466 0x28e213cc55d1191 0x9e43ee82490076))) (q (q (w 0xbc4036814f033a 0x146c12e807502f6 0x26c4567427984ea 0x196444d888910a2) (w 0x1b412482dd0cb6 0x9e45cf829782f6 0xbc403a88c9001e 0x113c13a851b04ba)) (q (w 0x21431a42799192 0x158417487d304ba 0x136403f855d0fba 0x22240bd834f0296) (w 0x157c21088510c56 0x2324163834d03ea 0x1d4007806d04f2 0xeec5fe825c858f)))) (q (q (q (w 0x5bc116834d0532 0x157421087dd04ea 0xbc13c82c70abe 0x15cc03a850500da) (w 0x227c26c42759192 0xd3408a8299059a 0x5ec13a88ef06a2 0x9e603688c900ea)) (q (w 0xab40b2ca4f02c9 0x67401b807500da 0x1da2156c27511de 0xab2163c7730b76) (w 0x21440b7862f0c12 0x7d41198235045a 0x1d4007806d04f2 0x9e609187d6845b))) (q (q (w 0x10840bd817d0ba2 0x20400788c90abe 0x9d4477807509b2 0xc8408c82c6855b) (w 0x18c0b7819d04ba 0xd1c0e88233046a 0x18e464806d03ea 0x18241a9811502c9)) (q (w 0x18c0be81e90c5e 0x5ec11682ad059a 0x9d4477855f0842 0x3c03688c900ea) (w 0x5bc0ec88e880c7 0x5845ee8a3112c6 0x1d6257806300da 0xbc16888f51205)))))) (q (q (q (q (q (w 0xa5c3cd416580da 0x3c0178165173e 0x9ec036834505e2 0x1faa03ac0750f5e) (w 0x340c463817b006e 0x1624202815304c2 0xd4a0b2c06d022a 0x18c0b2806d00ea)) (q (w 0xc443214075801e 0x59403a8353061e 0x5f6036800f00c6 0x231a04fc09f00d9) (w 0xa4c03d809f0782 0xec0f4862b1112 0xde4681817b17ba 0xd4c14c817d04c2))) (q (q (w 0x1b40b280750622 0x1d6031800f03ba 0x27e40685b71015 0x1d63f780750b19) (w 0x5f6036816312c5 0x5f40b781d91895 0x6820bec06300ea 0x18c03a806d02c6)) (q (w 0x59404f407582fa 0x34ec1a881630b12 0x1d4031800f00da 0x75c1248a24813f) (w 0x321a0bec261001e 0xba4479817d0b6e 0x140c290839b072a 0x181c447893d0d0a)))) (q (q (q (w 0xdc04081030c06 0x7e40ff81b304c6 0x59413082d1118e 0x10bc14c88f51a06) (w 0x58c2c4840502a6 0xd3408a816102b6 0x3c036802f06a2 0x1d4031850500fe)) (q (w 0x2043a24075813e 0x16340bd879a813f 0x1f520b2c06d005e 0x2e7c255818d1752) (w 0x1f640f18629127a 0x18c0fa855f02ca 0x18e3f7800f00ea 0xb7203ac9c301fd))) (q (q (w 0x5961248b6b0b9a 0x5f603685670021 0x12ac0f486d109cd 0x33cc031418d82f6) (w 0x584168419d80da 0x1b40178351069a 0x29d403683430343 0x464617877a8367)) (q (w 0x1d8c3d7804f01c2 0x6cc0fa82350e5a 0x119423585670022 0x4660ee806d0b5e) (w 0x1fc0b785530a71 0x3c0ce811909fe 0x2f84031411980c6 0x16b413f834c8367))))) (q (q (q (q (w 0x1a920ebc06300da 0x1d8c20f87af0182 0x18c03f806d0faa 0x1b40a9835083b3) (w 0x7fe2d081d883c7 0x75c221846508d6 0x6ce0d9819d00c6 0x62c25e818d0fb1)) (q (w 0x774036802f0f36 0x13b457087dd001e 0x129422181fe8317 0x4640c5815312b6) (w 0x6cc11a85171286 0x25bc0368063033a 0x1eba0c5c19d00c6 0x27fa0c6c07f05d2))) (q (q (w 0x11f20d9c06d02c6 0x18243f3877f17ee 0x794314862f118a 0x4540a981f515c2) (w 0x155c644834f069a 0x16ac02c844308ca 0x6cc1a1800f0b5e 0x1fc03182e9033a)) (q (w 0x62c08c818d00da 0x4660368063170a 0x110c232855b03b1 0x18c194819d0686) (w 0xddc373418b80da 0x13b43ea87af0ec6 0xca418a82f10b52 0x6360c5806d00c6)))) (q (q (q (w 0xe6c5af84bf0a5d 0x312c28f87d301be 0x3840bd85670a42 0xbc3cd87d9126e) (w 0x296c119834303ba 0x6740c685a300da 0x18c19483150232 0x96a06fc18b00da)) (q (w 0x18bc30487491256 0x1b40b0811503d2 0x6ce4958748831b 0x37e0c5843701bd) (w 0x62e036823306a1 0x2594012837b0041 0x7e4148823d048e 0x2f9c3db876b11d6))) (q (q (w 0x5ec0c8802f13fa 0x180c14c818d02f2 0x226c0f286051112 0xd3417481b30c0e) (w 0x58411981e300fe 0x454036815b02c6 0x46406f81050316 0x3c024819d00c6)) (q (w 0x5c41a681ad097a 0x3c024818b031a 0x4641198063033a 0x78c3bd80df00da) (w 0x67408c823301be 0x17143da402180da 0xa6460e40258f72 0x20412482910206))))))) (q (q (q (q (q (q (w 0x2d8c2a8873f0fba 0x8343af875d0eb6 0x27a031c06d005e 0x1943cb877716c6) (w 0xb72032c06d005e 0x14b45cf409f92ca 0x46612987da81bf 0x36a0c5c3230aa9)) (q (w 0x171440340db8492 0x9406d855f0ffa 0x1f74036807f083e 0x8400781f50aa2) (w 0x6360108ad6804b 0x54c55880db0d91 0x676036802f022a 0x6942c78061046d))) (q (q (w 0x3c0c6819d069e 0x1fc20f87dd03ea 0x942af806d16c6 0x6360ee80210aa2) (w 0x1d8c3e986a30f5d 0x110c232846b082e 0x366411b8bfb00c2 0xbc14c8349034a)) (q (w 0x2e943c1406180da 0x56c558806301b6 0x1841a7811502a6 0x18ac31788890c12) (w 0xbc2af818d03ca 0x15443ee81f5001e 0x77403f841f0042 0x186036802516c6)))) (q (q (q (w 0x58c115823118f1 0x96036802500c2 0x3c3c18bd301b5 0x182456e40618042) (w 0x2ec171865d0e92 0x1c8c10380da80c7 0x184031876d0ed6 0x8400782490abe)) (q (w 0x58c0f1834d059a 0x1b4012835102b6 0x2b1c0328baa80c3 0x8400787290eee) (w 0x58c0f1811500c2 0x1f74036802506a2 0x46403680e90aba 0x1b4017879b0042))) (q (q (w 0x36c2858164804b 0x1f6c3d787d902f6 0xc541788021001e 0x157c082806d004a) (w 0x154c690400f973e 0x840078bce804b 0x1862b587d2801f 0x3e010800f03a9)) (q (w 0x863ab85bf0ea5 0x2e6a031cd170fad 0x1b4007878f005e 0x9fc0be855680cb) (w 0x1fe036834d129a 0x1e3c1a68af90341 0x36e4a9806d001e 0x279c3cd83c1117d))))) (q (q (q (q (w 0x5c43bd806d005e 0x36c13f897303da 0xd3414c81e300fe 0xd440ad8161022a) (w 0x254c036800f0f1e 0x7b425d806480ff 0x12741a68523035a 0x1b4007878f06a2)) (q (w 0x22fa032c95300fe 0x24a408a80bd127e 0x56c106807f08ca 0x84040834d0532) (w 0x3c3c7835102c2 0x254c0f1895d00da 0x2f3a032c06507e2 0x3c3c78065044e))) (q (q (w 0xd0c2aa406580da 0x19410c8bbf02de 0x1fe036800f0f1e 0x19406dc3430231) (w 0x157403240e980da 0x1aa44e187ae820b 0x1f7408a82cd0782 0xd3408287e50b3a)) (q (w 0x3a40ad8065005e 0x3d4036807f06a2 0x1fe036802f0f36 0x1d344f389c315b9) (w 0x1e7c3b386790f66 0x56e07a806d005e 0x4143f287dd12de 0x2d8c03f802f0432)))) (q (q (q (w 0x3c3c7805900ca 0x62c5df816f00da 0x3c3c780650686 0x1941a1811900da) (w 0x2d54458405980da 0x164007878f00da 0x1643bd407f81d2 0x1640a98c7880b3)) (q (w 0x1e3c5df80e900fe 0x1660368065001e 0x164191800f00b5 0x2e1402c405b80da) (w 0x56c3bf406580da 0xca417882c10dc6 0x16c0368059062a 0x1f4c465853b01ba))) (q (q (w 0x68c3ee849b0ac2 0xd0c02c83150aba 0x2ca40a982cb089a 0x3c3c7805b00ca) (w 0x2be43c7407f80da 0xd8c00640dd801e 0x1f4c0b8802d12ca 0x6dc2b381ed03de)) (q (w 0x223c17082df037e 0x2ec07f86030c0a 0x845e6895d0782 0xca4178820d1326) (w 0x33ac2b2819100b2 0x3741a98153022a 0x1e3c03f806517ba 0x36036805b001e)))))) (q (q (q (q (q (w 0x5c4160823b1185 0x168c0f684370a72 0x148c28f870d093a 0x54c00681a30ace) (w 0xbc401780dd06a6 0x1945ee80590652 0x16c036800f0f1e 0x230c5cb8570801b)) (q (w 0x10dc0b881870582 0x148c24f849d03da 0x3c3c7802f0346 0x19402c832905e2) (w 0x1f74124805b00fe 0x860368153001a 0x25741e080bb00e9 0x4540a98021041a))) (q (q (w 0x1945ee80590652 0x1f7402d806d00fe 0x2be41a9400d801a 0x3c3c78065001a) (w 0x254c006c05b00da 0x1e6c036800d01b6 0xc543d7806d005e 0x33fa006c06d00b2)) (q (w 0x1fba010c3510b0e 0x89c0ea4059801a 0x34036800f0f1e 0x19600681d480b7) (w 0x21343668b331735 0x1b4017835306a2 0x1e3c032805b00b2 0x1624031400f801e)))) (q (q (q (w 0x1640068065001e 0x3e1d58bc0801b 0xf1202cc2250e75 0x188c1b0862114c6) (w 0xddc27581c10c4a 0x16e00687190d8a 0xe9428a83390bc9 0x3441b86e10996)) (q (w 0xac44f48c3c80c7 0x292c006833b0556 0x12443640658cf6 0x4f43e0406d801a) (w 0x1fe1128a3080eb 0x1de43c586670eed 0x376006892681b7 0xf22074c00d10ad))) (q (q (w 0x278c1ca4105818a 0x1eba08cc04913e6 0x7844da413d883e 0x56e0068cad0492) (w 0x1f720b0cb490f11 0x159c3ee41658ad2 0x62e12a87dc82fb 0x155a0c6c5390fb9)) (q (w 0x149c2ac41918a4e 0x6860068340833b 0x125a0d1c00d0675 0x3424941a5801a) (w 0x6ce0068580835b 0x15f20e0c00d0b05 0x342bf41d5801a 0x766006851283af))))) (q (q (q (q (w 0x167a0f1c00d0a1d 0x3428841f9801a 0x836006859a83ff 0xcf210cc00d0929) (w 0x3428a422d801a 0x8de00688ec8467 0x19d2129c00d107d 0x344d64255801a)) (q (w 0x976006868c84b7 0x1af2130c527126d 0x3441b4263801a 0x9ee006883c84eb) (w 0x1c6213fc00d0c25 0x344d04297801a 0xb0600685b4855b 0x26aa163c00d0d11))) (q (q (w 0x344eb42cb801a 0xb8e006871c85a3 0x2b02190c00d1081 0x3442343238a4e) (w 0xcf60068a368677 0x17821a0c00d1529 0x149c4cd4345801a 0xd262938af4868f)) (q (w 0x13821b9c00d1381 0x344a34379801a 0xeee00688248717 0x2b321dfc00d07bd) (w 0x3445343c9801a 0xfc60068ae487bf 0x2ce2202c00d14ed 0x342fa4421801a)))) (q (q (q (w 0x11360068b44885f 0x2d4a227c00d1401 0x340cf4483801a 0x12462938c4c833f) (w 0x1792249c52716f9 0x3438f4495801a 0xeb600683ac892f 0x121224dc00d16c1)) (q (w 0x343164485801a 0x127e0068b76893b 0x25f225ac00d1579 0x149c5fe44b9801a) (w 0x13562938a348977 0x6c226cc00d0b09 0x3435041b1801a 0x13d60068c8489c3))) (q (q (w 0x3122280c00d1959 0x3442c4503801a 0x143e00687088a17 0x822288c00d0af5) (w 0x3463b4209801a 0xdf6006837c8a27 0x13a2275c00d09d5 0x3451e44e9801a)) (q (w 0x145e00686de8a2b 0x332a28dc00d15f5 0x345e5451f801a 0x14b60068b7e8a57) (w 0x1f0a297c00d0a65 0x342d345338a4e 0xaf600682bc8a6f 0x1e1a29cc5271429)))))))) (q (q (q (q (q (q (q (w 0x342ee45518a4e 0x155600689da8aa7 0xbf21f2c00d07c9 0x149c3e642fd801a) (w 0x156629387e88aaf 0x238a2adc00d105d 0xcac3ee455d801a 0x159600685f08657)) (q (w 0x1bc22b3c00d13bd 0x345e84569801a 0x15ee0068a2a8ae3 0x2cea2bec00d10c1) (w 0x342f7457f801a 0x160e006894e8b03 0xaba2c2c00d1859 0x3455242af801a))) (q (q (w 0xb3e00682ce8b0f 0x341a2c4c00d0fed 0x3468f458d801a 0x166600688f08b1f) (w 0x3b2294c00d0a51 0x1342076c527001a 0x3469144d1801a 0x1676006880e8b37)) (q (w 0x34422cfc00d0c81 0x342a545a1801a 0xd5600683548a97 0x1fb22d1c00d0ddd) (w 0x149c12b45a5801a 0x149e00689a484af 0x9122d3c00d182d 0x341e24245801a)))) (q (q (q (w 0x16d60068c3c878b 0x2232247c00d091d 0x3430a45b7801a 0x36006843a8b73) (w 0x1ee2012c0250fb9 0x34743e3443b90be 0x1de44de87ac8b77 0x300c0f445bf8f8a)) (q (w 0xa5a2e0c111005a 0xadc40145c59112 0x17362558ba8856f 0xfd2010c2270041) (w 0x5a44814425884a 0x17465f48ab882d3 0xc8e0be802f0645 0xb3a2eec4490689))) (q (q (w 0xbc26a45e188a6 0x41c21244d5862a 0x2c942b081530296 0x2d42f087e109aa) (w 0x5f419188bd0bd6 0x15844978566820f 0x24d2212cb130262 0x1e6c21284d58ad6)) (q (w 0x10962f581070f82 0x17962b782e905e2 0x163226ac56f09a9 0x8c3ec85ad0886) (w 0x1354016856b02fa 0xb9421283070fc2 0x22f42f587c10bca 0xa1c29c81070ade))))) (q (q (q (q (w 0x2d64402402382fa 0x2c1a183c8850e7a 0xde417040238046 0xb86060845305fe) (w 0x1ebc1bcc24904b5 0xb042558c42884b 0x1fc41ff87f889ab 0x17a619d87b68bcb)) (q (w 0x7fa2f7c4c116d5 0x32322f8c1d919be 0x342c3cb45f59496 0x9e43a445f78f6e) (w 0x1f0421187d684f3 0x180e68587988c03 0x1f22302c6f50a9d 0x1e9c3da46038c06))) (q (q (w 0x9242b846078f72 0x63429d827a8c27 0x185609789a2831b 0x29b4310c695052d) (w 0x40400c8be48c47 0xd9c22385cb0192 0x2240478ae904a6 0x3a435386090c46)) (q (w 0x88402581f08113 0x6745cf4221830e 0xe6c0dc419d8b22 0x1f4c3ef83a112b2) (w 0x110c23287d702fa 0xe8464e436789fe 0x2e7c1b384368c53 0x1ebc627844c86cf)))) (q (q (q (w 0xd9c52082f1063a 0x1b2c0cb8a088c57 0xf541ab86110d16 0x23ec36a833d070e) (w 0x12ac129836d0d8a 0x4d41a282970582 0x1d8c3e087d70fb2 0x14ec2b985050abe)) (q (w 0x110c23484650c56 0x65e1b38491084e 0x10fc1abc0b50899 0x16bc5d882f10f5e) (w 0x65e1b384ff032e 0x24ea21fc2490715 0xd1c0e887df0546 0x862315c367032e))) (q (q (w 0x11943b187d7026a 0x18ac35d82610886 0x2aac1cd84ff065a 0x18ae1b38197068e) (w 0xbc431585370f1d 0x9240cb8347063a 0xd9c24887c106ce 0x65c1a3831d0f5e)) (q (w 0xc741a4419786ce 0x2e2c3bd434782da 0x1d8c4f5878f0262 0x1f04178832d0716) (w 0xd9e22182c68693 0xf1c12483490b62 0x5b43ea87af0322 0x45446987d3032e)))))) (q (q (q (q (q (w 0x1f3a0b6c4ff068e 0xec40d941918d26 0x14ec3e982971052 0x234c0c884ff0b56) (w 0x13fc0134191822a 0x65c2d7846d045e 0x1f5a013c19109fe 0x1dec0c8c7c10252)) (q (w 0xd26098872c868f 0x11b63e083b1834e 0x8bc23644918772 0x234c01384910a42) (w 0x9e08a84ff0b5e 0x5b401381d10c51 0x1ebc0608586804f 0x308c3c787d50ec6))) (q (q (w 0xc7417881330c76 0xd22099c327065a 0x14843e087630772 0xcb419381d10266) (w 0x1e2099c19709fe 0x9e013813309fe 0x9c08a88d3125d 0x1e64fb87c0804f)) (q (w 0x4ce3de8ce71015 0x1dda01bc03707bd 0x1dc20b6cc0d159e 0x65e1a285a7056e) (w 0x1bd43678c270a9d 0xa6c14f860f0bb6 0xade0fe8c92845f 0x1b5a18ec2f70899)))) (q (q (q (w 0x2fc50f4327916e 0x41e0838010865b 0xa461488c3b051d 0x1e5c3cf857d0ee9) (w 0x11b66d187d68693 0x21e41a544918ef6 0x1f5a27fc2351a02 0x45427f85219afe)) (q (w 0xd0c01384910652 0xd1c13c802f0f36 0xffc32940278ef6 0x13fe25d834e84f3) (w 0x1e3c0adc15b0a55 0x1ed419480cb13a6 0x11ac234840b0fe2 0x45c3a4453781ea))) (q (q (w 0x45e07a845f034e 0x20409184ff0a6d 0x102c01783290f36 0x45407a811708d6) (w 0x9243d941178e92 0x1ed222fc25b0c46 0x188c3bf44ff94a2 0x21414c80a9133a)) (q (w 0x1ed229bc02f0f36 0x14dc22f8bdf0802 0x1e6c042827f0c96 0x1f4c3a4802f0022) (w 0x180408b846b08d2 0x15ac3ec445f88d6 0x192c567817b0a6f 0x1e3c65e87af04fe))))) (q (q (q (q (w 0x267414c83291842 0x18a6309878e8c47 0x25a431482271659 0x2d40784629805e) (w 0x23d4314827d0052 0xca4017856112d2 0x29642358cbd09fe 0x1e6c311899d0652)) (q (w 0x1dec08a845f005e 0xa62358601022e 0x1f1a078c13b0d21 0x3c63a480f1170e) (w 0x10c213ec02900f1 0x30404280ad0152 0x5ec56187de8153 0x192c2b587d90ac2))) (q (q (w 0x382056c78f04fe 0x2b60568c3f0046 0x1f4c00880a90f5d 0x2a6017879b0886) (w 0x2b411d82490279 0x1d8c3a480a908ca 0xbc3cd8029022a 0x2a623287d504fa)) (q (w 0x2a40d3812b0e59 0x2a608b877b0e92 0x2a43eb80291aa1 0x4ac3b440298e92) (w 0x2a65f987330e9e 0x26c056c41907e9 0x3a4353898a8183 0x1dec23287d50886)))) (q (q (q (w 0x1f0209ec491022f 0x104c3eb427d840a 0x2a7c1928b708827 0x117e153897a8863) (w 0x5ba27fc2cd0e91 0x22c43c74325864a 0x18a6497879a8c47 0x1d639680750fad)) (q (w 0x18ae3da8b750c0d 0x1d62316ccc90e65 0x14ec2aa462f8cee 0x190665088028c6f) (w 0xddc14789f517c9 0xab43ea8889118a 0x5bc5468319052e 0x157c0c38171125e))) (q (q (w 0x273218cc56d0f36 0x1f0458987630262 0x22f2321c1f5197a 0xab2322c0b5188e) (w 0x7b2322c645118a 0x190e00887df0c86 0x7ca323c2a30459 0x157c3cd83190c86)) (q (w 0x443c7856d0fa6 0x43c32287d28633 0x44e32281128c87 0x52c01787d30142) (w 0x316c17346438c86 0xd4408488ff02de 0x5ba32bcca9044e 0x1f6a32cc30f1552))))))) (q (q (q (q (w 0x1754396865b95c6 0x12c187865903ea 0x175618c86430cae 0xbb425d8109069d) (w 0x42632185d5005e 0x1f5429e83c70aa9 0x12ee32287e10882 0x17ac3f0866b1625)) (q (w 0x1f7c29c87c1117a 0x7b40fa856d0abe 0x12ea2eac1090632 0xb9e32282e70476) (w 0x1f4c173855f0fbd 0x1d842298ab685cf 0x191a25dc7d10f8a 0x2c4c3cd87630262))) (q (q (w 0x1f7c25d827f0cda 0xc6c13b8af30abe 0x6240b782e705e2 0x42418c85d5030e) (w 0x9fc33681a2830f 0x9de2e282928313 0x18a403d81710f36 0x61c0f987d30226)) (q (w 0x15b42af81098212 0x255c3e841138f1e 0x165c2aa418791ba 0x9241e3844d0972) (w 0x254445a82ac85cf 0xc6e27784d48633 0x78a25dc4430b61 0xfdc0ea45558736)))) (q (w 0xa8c1ff8a6a8b2f 0xde10380368b8b 0x1eb2103c31306a1 0x3a22eac7b90b12) (w 0xef440c464392ee 0x1f1c2d387ce877b 0x61c46e87ac8c8b 0x30f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,74960263567918360487796791),(6,8117553743976475320362),(7,4169428079252425007121),(8,139102583791803),(9,15637545097),(16,9298244486775233175712),(17,118210050777247),(18,1139542660073562226),(19,1139543211909562401),(20,1139532211961094177),(21,53199082463666751791022216),(23,1581239),(25,117578587760862821385158673),(27,4169428061659701960721),(38,96218408796304),(44,9150454352606544199696),(45,17115798347202427123655513250004615178),(47,103371644061172647422779414),(48,1892438),(49,4464621020979015458849),(50,4237642536536581450522740695042061408007585844),(54,25840670990362),(58,123158188392481),(59,56826155070416369027842188),(60,105563586494497),(62,240187269024894923367306575878),(63,9187347839653445312657),(65,827016490278295077665666449422),(68,2454456317570696588201617558601759),(75,25993897478173524536410118),(79,6368825186185023938097789209231366),(82,1035914781552861214),(83,11806479192865622130720),(84,1008892088639684641),(85,702645112874147868),(86,123709487784086),(88,869290946961080462),(91,132502762143790),(92,846825948315481241548315213846),(96,123709487833241),(102,1824007880823758854),(103,36270136028414079079350296),(105,27202970903268690162237455),(109,792357794553666578273781809182),(110,11806425149670160793647),(111,136895842115635),(116,428),(118,8486484122404553154610),(119,1013428676367556761),(120,1008911880117485601),(121,66497856829283426775498896),(126,10801174264105760897189694540706037766),(127,1288047087694594070),(128,1288047087694594062),(129,1288047087694561294),(130,104584702257691367991140371),(131,139101174456479),(132,41210753635845696407498759588218298414),(137,69823362131476081516896302),(139,1139534415615213724),(140,826971452515142071624120131602),(143,79167052046361),(146,105562780213279),(153,747790745615525802459376517167),(158,1139532212364083233),(160,968376734893449369),(164,716156463123382358),(166,1013410532143874201),(172,869298093920854161),(173,34758794277445106609111062),(176,9150296712870456139806),(178,1499250),(179,222104838832168),(180,1135039609665093801),(182,767579045237236939775961128998),(186,31131758528153741401669642),(190,1761394),(194,9150666047630171045977),(195,1135012671697158205),(196,35738154893360),(197,102816485367922),(198,801707261776560184),(200,123158187483167),(203,614085967374930066595136536608),(206,9298280537014675112116),(207,1117024664418975800),(208,1441187618644951072),(209,1441187618913452080),(210,1585320401054597152),(211,139103322218524),(214,1585320401323098144),(215,4612231007314721300560),(216,1072075721242671580855396352014),(217,1693419988130136120),(220,544988887400505424),(224,1693419987324829752),(225,9150593984536695742522),(231,1414190210337841178),(233,1504317181419773966),(234,1693419988130267224),(235,1693419988130267192),(236,1657386792527724592),(237,9298276032309361516649),(241,1657386792527921232),(252,1711436585126035516),(255,1657386792527921200),(257,1080943079768596527),(259,869297544232173725),(260,117277610963797497126060049),(262,1711436585663037500),(263,6936809416135599331503817682403334),(266,33851841631294956146851856),(268,1585320401323032608),(269,95117487751214),(271,100067639189619),(272,1040427732532715665),(278,1441187618913452064),(279,4126125166683064173642484422395012804478689324),(281,1657386792259289136),(283,17594266599438),(290,307043890381942346629874270246),(296,34456525915544702910005266),(297,53332488683552),(298,436897544447148049),(299,1139534413333635187),(301,30790016974870),(302,396364600662482975),(303,708169410360627974135089586208),(304,1139547061006073971),(305,3357699279667662995487),(308,139102986379445),(313,126034796609696959604080660),(314,413),(315,30790016876566),(316,4464621029226963460152),(317,66528238829624),(318,105560699969583),(319,432),(328,767611684168065468537604784168),(331,420),(342,416),(343,292759817054060569),(346,869290946692645017),(347,487304290122605574295806762269036482232358),(348,36269877760486248263516184),(350,76170222544830296958304288),(351,4169401059853952352285),(352,424),(353,126456119107681),(355,6174761042),(357,32438948806682),(359,6174760986),(360,17594266632214),(363,19647221536770239666315286),(364,91276150149420264703877134),(368,114860719424487787185266717),(369,517970588104065111),(371,37783175023969513712836634),(373,8486484144393913065499),(375,120409006784668),(382,1711436585662636077),(387,100954604105760858665091086),(388,12987016787981636984849),(389,37478951172067865624117276),(396,68727060791356),(397,563013182924054570),(398,4243043903368260198426),(400,53332220182560),(401,118210453528730),(402,7121253956603356618905),(403,6490985159134950370192605347315744),(405,1139531664151781490),(406,12765664862996902682643),(407,12322934004627232448526),(413,63228831383590),(414,63779392733266),(415,1441187618913386528),(416,292766414593589277),(417,139104932995265),(418,53332488618016),(419,123158188507169),(420,65893320177534707198853134),(426,68725584355413),(427,698121168188039223),(434,100957333674372041076719688),(435,14831804498),(441,32989308665882),(444,517946396499173398),(446,563013181447528479),(449,563016481593237564),(451,199018181959757),(453,32989308665903),(457,183623811153990),(458,183623811153934),(459,183623811121166),(460,183623408467982),(464,1892466),(470,1117024664419754081),(471,105563317805113),(472,9335065932718890557473),(474,9150593952648576835612),(477,35738154827808),(478,9298276029016866521177),(479,931043344219167655751412285492),(480,83566574952471),(482,6107562054),(484,26391433527334),(488,34457669766817254566592539),(493,9150666047623862616096),(495,463901001410535438),(498,508963388580306958),(502,1540287703315832914),(503,1932092624492707862),(504,25840670990358),(505,1540278906820018198),(514,32989308600346),(516,1837521980254421017),(517,1008911880251703329),(521,8265006132368273170465),(522,36271058496239748084465688),(527,139101174456498),(528,106394622395774242019573792),(529,83569393803297),(530,837732756368056342),(532,1085473625619013777),(533,183633072226318),(535,436899197472727065),(536,869290946088640665),(537,1558296054712582170),(538,1558295504352788506),(541,8855301948774091194429),(543,517946946456313903),(547,1747449987975569480),(550,517946946456313882),(551,307045703955184262902547415072),(555,1837521980522823709),(559,4612231017210124361753),(560,11584825526706189361181),(566,123155771564063),(567,1288055334031802390),(568,86871887847449),(569,12765583798204147130397),(570,105563317608481),(571,1585333595798052896),(572,13651108585133172252722),(573,12618090910408166268998),(574,190221686366234),(575,13208413755560453529687),(576,1504258906229702670),(577,62129386676241),(578,136354878382177),(579,105563720261665),(583,31133418933302397962993670),(584,123155906789409),(585,916151800548483175985420566578),(586,66527433523256),(587,292764765259038737),(588,102260688543771),(589,409860003831472150),(590,463901001343385614),(591,1585320401255899168),(600,15101288605),(602,130868618266211813188427790),(603,13208337187767973240879),(604,517964540790104090),(605,1139544861982556253),(615,33853797224871843798065196),(616,1837521980388278297),(618,63229167198250),(619,1085494517749383337),(620,35737886392352),(624,91282385720947998554710030),(628,7248502826),(629,6577274922),(634,11806208973589243486237),(638,1139534415279685789),(639,136902151184408),(640,517946396431958042),(641,148570638288726494013376643090),(645,17044376600593),(647,11806208973589243494429),(648,36574175408367542557081632),(649,56630755123222),(650,3579078210303484485661),(651,56630956449872),(653,12987052816778924843040),(654,8486466127797655748697),(655,986372987299758112),(656,123154966257695),(659,123617277250556755811041312),(660,309521281765190434673444421680),(661,17044175241230),(662,48384350666774),(663,871585958027008451779867836448),(665,916145150349553536621353631794),(667,1761382),(668,102816552271987),(677,2535598340524442603861469882122289),(678,37480832969660159670714408),(679,921139219441970303187357696050),(680,69520318889198002530304030),(681,9297861653862831292448),(682,1657439569421631592),(683,1139513522277163123),(684,916148173106842457456457416754),(685,8043483056850581782560),(686,9150666008039900545056),(690,409863304178384925),(691,35738154893344),(692,1657386792527601681),(696,32438948847642),(699,788217356233130129),(701,931005871429635980159749652510),(702,409860003831472142),(703,15054128499941815549984),(704,8276094657397199660131296922034205),(705,911200341589567198147782778960),(706,1657456620174188648),(707,32989308641306),(708,508942495779250208),(709,2039894),(710,517970588171198478),(711,37783101264017565820608544),(715,1693472765024043112),(716,53332488216593),(717,7708107968795989421022639869624376),(718,13577312604387119996975),(719,4611978784842451386415),(720,53332219731985),(721,8080110797431251394574),(722,409868250168680467),(723,544988887064903712),(729,17833685210873310782750726),(730,7708226811039945284971416212938800),(731,4611951761045328355359),(732,4612194957624565162015),(733,623994323614014674710999457824),(734,563009333223759931),(735,777492238212775290627544203311),(736,91280762290363284263919654),(737,76472675203001665288863776),(738,36574175444400187866800160),(739,11806425149670160719904),(740,309521583406471128460841713695),(741,213856219643910),(742,1630366293939675178),(743,216055242899462),(744,896344759624724147119785402464),(745,213308745809960),(746,72542633564303475236790304),(747,222652312666118),(748,224851335921670),(749,224853617901608),(750,563003285842821152),(751,3481969),(752,68725583880218),(753,3547451),(754,9150593986729276547159),(755,216057524879400),(756,8486340006663701348390),(757,102815008776220),(758,869297544030838929),(759,13208413755560453529638),(760,7464223873909382567510261274902572),(761,3186967),(762,61479310120983582144144381721146966065),(763,886434588225968631786351575087),(764,3186971),(765,34759827421229969580310534),(766,155582103371782),(767,3318043),(768,123158188458017),(769,886434588447329560670866243631),(770,990463861641951598581708652594),(771,8855446063957603205152),(772,3514655),(773,3547423),(774,3350817),(775,220455571390504),(776,216059672625224),(777,517946396431999002),(778,563003285641076761),(779,3186983),(780,106114953126063),(781,17531343052985563827470346),(784,343),(785,1139516820207960110),(786,17531121683048928624328710),(787,7084391984856363180065),(788,136352328237113),(789,72543814282095357401186336),(790,8264825971336050040848),(791,76167934882819243250024472),(792,3547439),(794,11437499272096353927190),(795,134697892593714),(796,11806461178465904492561),(797,1008911880251736097),(798,3350835),(799,3318099),(800,9298276029017134923869),(801,47834259308566),(802,74961665822190993291083808),(803,11806461178467179749408),(805,3547447),(806,8486367051903113371681),(807,132503433502889),(809,544997684231733304),(810,2629947),(813,131949784334353),(815,13208332681418425950255),(817,37478951172067315868303388),(819,11806479192865622130736),(822,3547457),(823,222656742391880),(824,3099395317538511470598),(825,10551929453568162258970),(827,563003285842886688),(828,8043600154838469697559),(829,224306009833544),(831,12987052816778656350240),(834,3481935),(835,3514703),(842,3449175),(844,3514711),(846,1414163272303001647),(847,94909974701358819785981999),(851,3514715),(853,37480131907821365445066780),(855,1824024375511933004),(857,1116998272919207993),(859,911200040096121671220974059567),(860,13577366650332568363025),(865,13651153631026661179442),(866,3449191),(867,3481959),(873,12618090917005437362198),(875,792349332072929274772731658272),(876,13356005722548639424603),(877,6369444173129812637842476311650351),(882,1135030266030686301),(884,13577312604388663763017),(885,11437814574651831443511),(886,3416435),(893,9150422813657874776121),(896,36574175471427282584936465),(897,1135043461714329808),(899,37783396497502685851615297),(902,963870386419859479),(903,123709622509688),(904,93696215650149293718151206),(905,62128917282904),(906,968370137823649937),(907,563016481593196636),(909,36573880323514957748928556),(924,14020088508101262057501),(931,1035951067315855456),(933,11437733490063571353655),(946,1558295504352665631),(951,87421510402081),(958,1013430876934234265),(968,1396207697464320022),(969,1116994973847191595),(970,213310893555784),(979,62128917250080),(984,1013430876934512799),(1009,886440030015632560117227855962),(1024,8486322015906839584791),(1028,8265123235304366096417),(1034,940945658153457411926734372944),(1037,12322934004627232448586),(1038,1085473624679514269),(1040,9150621011627119288416),(1041,9150621011629736509529),(1043,9150666047626010296409),(1045,8264979067335235330075),(1048,1121502422235340957),(1049,8486484160886587252763),(1050,68727060693040),(1053,9150598489787470192799),(1057,8855473062466563088465),(1060,10551929459065653248025),(1061,544999334170386520),(1064,11142297321521979711530),(1065,11806425149669892284448),(1066,8855419025868775497821),(1069,9150287688076867641403),(1070,11812519982),(1073,1360119526280519694),(1074,1008911880251637793),(1075,1020099166546597742856454406176),(1076,1013397337400287374),(1077,11437526296992653131814),(1079,14020088512500382261301),(1082,7084369466306188484638),(1083,1135039062525976672),(1085,9664061455),(1086,968361891486441614),(1087,6973580914923319853086),(1088,3514721),(1089,9187577554574884929689),(1092,3449143),(1093,86322065391674),(1095,3416379),(1096,118208171532312),(1097,76169447916704787734986908),(1098,3099395317540793450536),(1099,1139531664957218976),(1101,3481903),(1102,13356005721447651041327),(1108,1080983763846643793),(1110,1139534415279677597),(1111,1630371792168960091),(1112,1139516820342284448),(1113,9150593984536427307062),(1114,3416445),(1115,9150593972441799458873),(1117,13577348635934461534225),(1118,102815008776282),(1120,1085473625686343855),(1125,139104597442780),(1131,127005875363982),(1132,8486484121853924925523),(1135,8486340029205837258813),(1136,13208413754460270542886),(1141,8486340030308973068315),(1147,307042983687456031870715838470),(1149,3449203),(1150,1080950778497736734),(1152,132502963200105),(1154,8486484158686758821927),(1155,3357685765020355543046),(1156,132500883095598),(1159,1918659564040838266886),(1160,1918673076490464280582),(1161,14315218372491477352488),(1162,9298275992726473170974),(1163,1360119526213337102),(1164,8053899350),(1166,8043428983966091452445),(1167,76171218835662161023672476),(1168,86867928424473),(1169,11745214503),(1170,139104597278781),(1174,136343804387383),(1175,136352327213111),(1176,9150593972440189042721),(1177,11745435790),(1178,126456052441230),(1180,11585073225236054728730),(1181,130872714015390714592428087),(1182,3416427),(1183,11812593703),(1184,9150449851754554531870),(1186,139102986403949),(1188,1013416029702013078),(1189,100615985487896),(1192,1711436585461579836),(1194,1657393389933035568),(1197,1139534414742806685),(1199,1035933475129811008),(1200,86871888756769),(1201,106115020226720),(1202,17833685210871661313736710),(1207,16980386011),(1208,12987016787981636993041),(1212,27506272503542194532073478),(1213,563016481593032760),(1215,13429788193594314154028),(1218,1630371792168960074),(1220,869298094524833945),(1224,10551803340134145040406),(1226,12765709902292852490266),(1227,986376289995956366),(1228,12618117938603604238358),(1230,1139516820946149533),(1231,11437373169657520209951),(1235,9150449853955188408377),(1236,68727262289980),(1241,1013416031648391321),(1243,13577312604388260847663),(1244,3210111812980367835146),(1245,13208413754460270772294),(1246,11584965138294637977631),(1247,12765561280205473407007),(1250,106114483200145),(1251,1288047087694594065),(1252,96718234826095207838384153),(1254,544971292731113504),(1255,186368428949510),(1256,563012082338103325),(1260,1121502421430042769),(1262,1504258905759424519),(1264,436884902009831455),(1266,1837517581872365639),(1267,8043618172539943247899),(1269,105563585519647),(1271,68727060889680),(1272,1657393389933232225),(1275,85772108046369),(1276,9150666030035837517881),(1277,869290946692620441),(1278,8486322008206566809616),(1281,183624683593798),(1282,15090940898555117887506),(1283,846853145309220565352855535686),(1285,199018182058061),(1286,198465338834984),(1287,995398333932740763),(1288,30829305680793252013359110),(1289,139101174456474),(1292,12987070831177367224352),(1293,96718677800186443045756969),(1294,562985691509030944),(1296,1288065229636452369),(1297,8855473083357954695207),(1299,37783396483980339681173563),(1300,13577366650333038387277),(1303,12618090908207934595091),(1304,1121502421899804825),(1305,1139540462862344349),(1309,132502963167313),(1311,12618117929805699014681),(1315,13651153627726985224245),(1316,15089684367317892415494),(1317,1842034374364004401),(1318,13208413748962376736809),(1319,10551929453568162258958),(1321,36272091640008665385730100),(1322,9334921798840191492241),(1324,869298093987979421),(1326,205064556347464),(1328,562985691509047338),(1330,97318054518921),(1331,1630356946144419851),(1333,36574175444400737622622240),(1335,1504264404458881038),(1340,824246703410585742),(1341,436884901674221593),(1342,37783396502006285545832488),(1343,1585329197751697440),(1344,594278926746499123725306429470),(1345,11437373171306787553299),(1346,1842004685268148230),(1347,11806479223652350337056),(1348,1747432393037717551),(1349,1819489987075645487),(1350,14698373279),(1351,12550840474),(1352,132504104591526),(1353,96718677800160054364004384),(1355,1013412731167154318),(1357,106114214731921),(1358,1139516820744831129),(1359,106115020071065),(1360,869295895300276381),(1361,235301998436383),(1363,128108541165735),(1366,183624549400590),(1367,309521583406471128460774604831),(1369,13651113095330338922551),(1371,563016481593065532),(1373,1080969470195408960),(1378,126447528566823),(1383,11437499272096421175334),(1385,139102919041178),(1386,139102919057565),(1388,8486511180284925698087),(1389,11585118260682304167978),(1391,1666395641519857714),(1395,12617969311018801094687),(1397,8855274911783164182555),(1398,544988887400448032),(1399,132504104607790),(1400,28455182449),(1403,12550873269),(1404,12416573609),(1406,842268248410013742),(1407,1135026963334570077),(1408,1013397337601654926),(1409,9150287705671201398812),(1410,68727060840490),(1411,1761334),(1412,1035929631336038575),(1413,37783396502000237560561704),(1415,4612194960923368480800),(1416,106114617319566),(1417,96217938911248),(1418,15435980899),(1421,869291496851210400),(1422,9298172442927036629148),(1423,846779546699473050),(1425,1035927977571672118),(1431,1080966171660525626),(1434,1896078671618916402),(1435,1630362445313171503),(1438,136349643120727),(1439,4464621008333423632416),(1441,508942496047685664),(1443,1135044011469701289),(1445,68727262290012),(1446,4612231016111619711064),(1447,1117015867252736089),(1448,1499222),(1451,14698102877),(1452,1504255606821888014),(1453,215418191484335433024773636102),(1454,544997684231667760),(1455,8892344068353730928655),(1459,100615985487958),(1460,1080987620392304784),(1461,1612351895497400358),(1465,1134986279256858705),(1468,11141234734),(1469,11811299343),(1472,1135033558256771143),(1473,74962293209700666021634190),(1476,106115557032093),(1478,9150598488137800089752),(1480,16106922065),(1481,131956428898385),(1482,1085481872090595501),(1483,14497275927),(1484,14462490573459618586630),(1485,1035927981665935528),(1486,1013406134097330321),(1487,2039922),(1488,9334921794992907485337),(1489,123709756489886),(1490,10551803340134145040398),(1492,199018182041642),(1497,1794141),(1500,28110587807869520008265734),(1501,18438258805648117498970122),(1502,11142090152090762821673),(1505,842260552030011537),(1507,132502896386190),(1514,119850727104539),(1515,968380033428308121),(1516,15827824379233628250182),(1517,127006546452649),(1519,11437499272096421175318),(1521,1581110),(1522,12765664862997775466522),(1524,123159932829771),(1525,837769589873303595),(1526,1035930176594927674),(1527,123159933321309),(1528,85771571437601),(1530,12987070839973862924320),(1532,12987016787981905428497),(1535,76473708544979550105477272),(1536,8855274888140710928435),(1539,8043645190834743615543),(1541,1585329197751664672),(1542,11437373169657520111647),(1543,869298093987987513),(1545,869298093987979409),(1546,8043618185727237677083),(1548,1819518574713471015),(1551,968380033428299803),(1553,132502896500881),(1554,869297544030847121),(1556,1747430194349965352),(1557,1558330689396105290),(1560,1824026575072108616),(1561,1837537373954220104),(1562,1121520016703488160),(1563,36271648864101102483046444),(1564,2434168958625145284384547842457644),(1567,788217906391629969),(1568,30829527068746484547903494),(1570,1751932692720738310),(1576,1837521980254511180),(1577,11812593679),(1578,224307956056145),(1579,1751930493697449994),(1580,101716839465128),(1582,55616786528941771532173456),(1583,33853797224871844402069553),(1584,12765561280205473407005),(1585,563003285104230429),(1586,162181455118376),(1587,292766414593564689),(1589,13872496542763753201720),(1591,6288294709540321106910483858055195),(1592,136189122091238943172161781766),(1593,16624648692778191305195530),(1594,2398342472200047820831),(1597,1823983689688825871),(1598,1085491220019675281),(1599,1085491220019667089),(1600,4612194960923368357905),(1601,105563720744993),(1605,3408064),(1607,130872123647542003302268975),(1608,869293695672983697),(1609,7261399777570449922909246547361830),(1610,8855419042361449373723),(1612,1035927981665878062),(1613,19646963250823612227272719),(1615,9150404801458388541468),(1617,11812323374),(1618,119855156830301),(1619,136345952133207),(1621,106394622792077815088644128),(1624,13208332681419566800943),(1625,160950038792278780001248337935),(1626,11142342363015744405542),(1627,131951059804241),(1628,7895909108658951888924),(1629,9150269686871960772624),(1630,139100771573917),(1631,1013416031648350353),(1632,819741997224288271),(1633,1139534414742790297),(1634,1504242962169978911),(1635,111230473644509812654612510),(1638,9150404794861318774800),(1639,13577366650331427512367),(1641,9298140877039728304144),(1642,14315218390085811142728),(1643,436899193714614286),(1644,9298239982621621100591),(1645,3506368),(1648,869295894897623185),(1649,37782510950181813489213480),(1651,11142297323721472737327),(1652,819734300642762767),(1653,1013416031379906705),(1654,1116971880478400527),(1655,235850210787342),(1658,113643491624268673533354039),(1659,8855274860648692310059),(1660,1139540462795194525),(1661,111829881506892948957519927),(1662,138542827675707),(1666,1558298803491299357),(1668,104578946288075717856411679),(1669,13208386727914703872047),(1671,117651435413527),(1673,284742833684348257466149306374),(1674,10603585551),(1676,916145147618989501822013947920),(1677,916145150349301292709144051742),(1682,1080966172666880043),(1684,1085473625417654417),(1685,837756396002205711),(1686,98967926177959),(1687,8486511163792654278743),(1689,1013406134097363089),(1699,9150422813660022513722),(1704,85768416796697),(1705,85772108308513),(1706,1139516820207952017),(1707,9298275989428407902297),(1710,9298239962829606887517),(1719,76170370100764090078830625),(1729,9298140900131283918875),(1730,869293695404581009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd2290c5210ef5 0x1ebc25582970492 0x159c3d646578fb2 0x1de44a085888cb3) (w 0x6ec24e466b8f0a 0x70429e83bc8ceb 0x2d42c343bd83ae 0x16d2341c2f10d03)) (q (w 0xd4c1a781f505e2 0xc5401045b58532 0xf4a010c22706a2 0x190c1ea806f139e) (w 0x54022835d0a26 0xc921e9c23705a2 0x1182192c9fb153e 0x32408043d585ee))) (q (q (w 0x15042674461807e 0x8620d9c1c10366 0x4843bd41c1873a 0x1e6a344c7490f82) (w 0x21412d468d949e 0x99c2ed40858e9e 0x96c2b382af03ee 0x4ec1508a7b09a2)) (q (w 0x1a46096850e855f 0x1e944088a930f71 0x159a349c8130f96 0x9d433485c713f2) (w 0xcc431485888d2f 0x11c02085ca8d37 0xb5417487b88d43 0x99c54486a103d2)))) (q (q (q (w 0xa3c4e6823b00d2 0x288c40889f90526 0xa5c444869b0f4a 0x1a5c17882c11136) (w 0xda40ea469b8662 0x1892263c4c70966 0x1a1416041c98392 0x15402b81a08c4b)) (q (w 0x1a141bb83c50732 0x15613f866d0582 0xaf42a983a90c59 0x18b61ff867e80af) (w 0x1fa351c4010349 0x315c223407f82ba 0x94c30483a308c2 0xf12352c0e90642))) (q (q (w 0x1aa6244844706d2 0x1ad61fe83f9120d 0x1af63e5843b0acd 0x14b6296838f0641) (w 0xa5460c817f0bad 0xf22364c091133e 0xb0444d89171936 0xd7450183448d97)) (q (w 0x187c6288183073a 0x11429685d70bb2 0xfc41688237018e 0xb7230fc0e90d0e) (w 0x50c61f46cd85e2 0x1e3c51182768d9f 0x3d44f342778f4a 0x121e31384868da3))))) (q (q (q (q (w 0x42228ac11d0a29 0xb6419f41098046 0x182433686310202 0x3332313ccdb04fe) (w 0x19b41dd822d0426 0x5a448f46d584fe 0x1d6c631878a82d3 0x13b40ec46df8f02)) (q (w 0xe8c1388c5e8dc7 0x9ec24a89e109b2 0x1392373c1290b4e 0x7261bb8ba90392) (w 0x1bbe5b586c70581 0xfa45028a0318a1 0x6a40ce43e98116 0xd4c1a781d102de))) (q (q (w 0x4a0cec2cd0296 0x2cc2af84db1a52 0x5ac14182810b22 0xb340a5834f033a) (w 0xd7451780d28027 0xdec53340b38da6 0x1cc120827281a7 0x179c17982ab0a92)) (q (w 0x60430e85cf0c22 0xb7400d82de80e7 0xdcc14582d08303 0x1b1c47d822e833b) (w 0xa5c26c84ab05ea 0x273450e83bb0582 0x746611878e8353 0x9063d681290eed)))) (q (q (q (w 0x9ce3c581290fa1 0x178c5ef833505b9 0x92414b827f1112 0xa2e22184b88507) (w 0x135225cc3a70b45 0x1ad413144db848a 0xd7417183c7020a 0x3a435386990c12)) (q (w 0x15262b087de84c7 0x1d8a2c8c1470221 0x2d406b840505fe 0x10dc23482ee8b47) (w 0x1bc605a81008d6b 0x1bfe1ae8cef01d1 0x30da382cc010f49 0x684605826d06e2))) (q (q (w 0x9b633486b1067e 0x1d6c0ec887f1289 0x9d4221844b0dc2 0x164c3c288fd068a) (w 0x24e432a864686e3 0xf0c20686708cab 0x6b410c837f0032 0x220408089bf08e6)) (q (w 0x6622586090d4e 0x7b414c8171051d 0x197449c82f1069a 0x170a0d6c2490c92) (w 0xe041a2434d8886 0x3a4343839d072a 0x1141b0839886ff 0x27604e83f488e7)))))) (q (q (q (q (q (w 0x1c1b485cb088d 0x3142168393072a 0x3354352436988c2 0x3a4304846118ae) (w 0xbd40c98214885b 0x191c4e6886b05e6 0x1d5c0918788888f 0x32ec20884948c93)) (q (w 0x32943f0465d8e76 0x26741348bfe8ce3 0xa608a802904d3 0x1f7c3f0841108bd) (w 0x2484017879b0052 0x4be097876302fa 0x1da22fcce10f1d 0x361202eca5900ba))) (q (q (w 0x45403bc83113b2 0x4e43968d51025e 0x1f5c3a481230ef6 0x1ebc309817c825f) (w 0xbc05a879b0273 0x96c15385488e13 0x1ec3d7817d0492 0xbc3cd87091292)) (q (w 0x1522384c12f0e92 0xbc40be8453156e 0x1f5420f87e105d2 0x107e19185eb151a) (w 0x304c1a7823118b1 0x17b4191841f05ca 0x1d8a172c1150e12 0xde2095c72d0256)))) (q (q (q (w 0x1f7c03d8323854e 0xf8c2c583f502fa 0x25ec3f0441f8f5e 0xa9c0be802908a7) (w 0x107c1fb84170e1e 0x4bc3a4802f0f36 0xb7c2d984048053 0x43a097c27f0bc6)) (q (w 0x35409542df809e 0xb940ee874905be 0xde216fc1150e12 0xb961fa817d00f6) (w 0x7ba014c0290255 0xa4095c2250096 0xb7c3c780230e92 0x47e08f877a8053))) (q (q (w 0x1ebc0be80810645 0x454103877b0a92 0xa43a4802f0f36 0x2a8457b87ae83df) (w 0x5f404082a706f2 0x8ac3bd854902de 0x1e6c08a81ef0462 0x11c40148749005e)) (q (w 0xa408f80290e92 0x20743ed40298e92 0x14f4077816f1696 0x15243f0817d153e) (w 0x1064251844308d6 0x3be08a802912c2 0x47e0ad8d2b0a55 0x1f843ed853d1695))))) (q (q (q (q (w 0x128c22181170a92 0x3bc0be84a70772 0x45e08a80290832 0x7be54f89c51921) (w 0x3be01480ef022e 0xa4a08bc1ef0051 0x45c24841ef80f6 0x4743b6411781de)) (q (w 0xf22115c7ff0f0a 0x45c290423195b2 0x13c43e40ef81de 0x2e8408a802901de) (w 0x13e08a8029153a 0x15dc52a81390f1d 0x26c017879b009e 0x3bc5eb80b5022a))) (q (q (w 0x3ac62e404f8052 0x299405740eb9312 0x21f44b1834f0502 0x5ac077809b022a) (w 0x224a057c029058a 0x117c01182b501d6 0x15ac3ec83df0f1e 0xb404d835303ea)) (q (w 0x1f5a075cbd710fa 0x110c24583f70efa 0xa641788ab712f6 0x2c4a08bc2cd0fbe) (w 0xf7c3c782270cb6 0x1f6408b835103ea 0x1e6c01681150fc2 0x3ac43e856b005e)))) (q (q (q (w 0x3bc027817d015e 0xa408a802f0f36 0x13e32687fc8053 0xd1a057c2410f69) (w 0x9cc40240eb8052 0x45e233843881df 0x11d209cc1870899 0x17020b5c0290136)) (q (w 0x9fc318856b158a 0x108c2bb878f022a 0x15bc3cd80290f82 0xa403a87d702d6) (w 0x1d2444880ac82d7 0xa43e0872d026e 0x2ada139c16b0483 0x454253428185f2))) (q (q (w 0x1d8c4ad87e0858b 0x1f7c359812d12f6 0x105c0be856f0f82 0x1d2401482c507ee) (w 0x107c3cd412d8182 0x14da162c7490ade 0x1c3c3ed83af0ca6 0x4b41dc82c507ee)) (q (w 0x9cc0b580290182 0x5ae102859e825b 0x9ce09680291905 0xbe43f081a70b5d) (w 0xcdc37182f101c6 0x1dea162c7af0736 0xb7e19c837901ee 0x1522001c0031031))))))) (q (q (q (q (q (q (w 0x113416f81a30546 0x9d433486e1058a 0xa43e0812d0f5e 0xee42b7879b0fb6) (w 0x1dea139c27302fa 0xcd41bc42c5824a 0x9cc16242df889a 0x1e3a139c12d0052)) (q (w 0x9cc1a342c583d6 0x1a22139c029025a 0x129a191c12d0052 0xc8c13981150832) (w 0x4b60968029068e 0x96a114c2290f1d 0x1ec3cd82e90476 0x162c1fa809d0c52))) (q (q (w 0x4b401483e3062e 0xa464180eb0832 0x14e450789ea84e7 0x5f4251877b043e) (w 0x4b401481150ade 0x3ae13980eb0832 0x1a2210fc59b03ad 0x904075c02901d6)) (q (w 0x30606080ea8483 0x1e3c10283df0a6d 0xb458387db0046 0x1f0406089f7152e) (w 0x9ce075812d0052 0xfdc3ef86b308a5 0x30d44fb846b02fa 0xee40608c7f094e)))) (q (q (q (w 0xa43e0856f0482 0x30613980eb022a 0x26c3eb84870219 0x3ac014811501e2) (w 0x180204dc0c1025a 0x3ac060809b0282 0x1f52014c029025a 0x8c3c7809b855e)) (q (w 0x1e6c0a0874900f6 0x2f0c06a84410ade 0x17458f834e8183 0x43c06087c10626) (w 0x50c0a080d50fae 0xa9c1bc817c80bb 0x1dc3d7879b0fbe 0x50c2b7807b1122))) (q (q (w 0x18c40fa886280ef 0x11340be40c184fe 0x1e6c0608c1305e2 0xb4025878f0ade) (w 0x1dc0868111016a 0x224203bc1430f5e 0x4444cb807b0136 0x30633a87d88137)) (q (w 0x1ebc060802d0135 0x1f043cd878f0ad6 0x26e2b7814300ee 0xa4c0fa817103d5) (w 0xa8453d807b0c96 0x12c3a4811104fe 0x1dc3e0809b0e2a 0x15bc0a187d70f36))))) (q (q (q (q (w 0x12d413f405d80ba 0x72c0fc409b840a 0x78c0ff8167091a 0x15145148a7d0cde) (w 0x6e42ca81e28183 0xa740ea80c10766 0x22d437086fd054a 0xffc1568275092a)) (q (w 0x3ae15281d68183 0x1ac424d849f0859 0x1fc3c740f184ea 0x4b60228a8480ff) (w 0x192c01689230529 0x12520a0c27f046e 0xa9c0dcc3211476 0x14003833a83ab))) (q (q (w 0x6c00e84ea800f 0x7ae0cc8bbc8037 0x187a10ec21d0f1d 0x2f7c14a80c3032a) (w 0x2f7c3d742418ce6 0x32c406f829484e7 0xd3412940df82f6 0xabe2968236854f)) (q (w 0xcfa189c6491005 0x11a43b4431785ea 0x2a8c0448bd88647 0xcfe1ae87d88113) (w 0xd3628982af0ff9 0x1bfa1d9c7a71025 0x17ec01f8101003a 0x1a1450183a307da)))) (q (q (q (w 0xc84047860b0d2a 0x9fc14b82c104a6 0x1fc21f6c35d0a26 0x31c29544059056) (w 0x60c30e85cf007e 0x9245ef8295054a 0xd5a152c27f0c96 0xbd4104435785e2)) (q (w 0x23c2eb85cb02ce 0x19b430586390206 0x19fc06180c70d76 0x33a439383a904aa) (w 0x95604886348413 0x1e1220bc1f50371 0x1de43c4894114d6 0x108e3d38806883f))) (q (q (w 0x6142f283771035 0x1bb4382855888a7 0x130c33d445f855a 0x11d636987d488e3) (w 0xfdc07b828b0951 0x1a6408a847b0c86 0x3de3ea83c701d2 0x113a145c5fb0c85)) (q (w 0x1304060447b87fe 0x202c1d385168183 0x1ea2243c7f91022 0x1e643cb88b30412) (w 0xffc15742098fa6 0x8240488a4f19da 0x8263e980e90c12 0x2a1c3d48ced149d)))))) (q (q (q (q (q (w 0x19b407486090412 0x8263bd87d304fe 0x82439583a90c89 0x152c29442098fa6) (w 0x8dc1ff8cec8917 0x3194148434d869a 0x7a467b81e68923 0x7a6064897883cf)) (q (w 0x1e5c3ae85150f3d 0xd141c684328953 0x12d61598690871b 0x235a254c4a90f41) (w 0x3a43048101005a 0x1e5c23b842c8a2b 0x3a4440849f0f7a 0x1a9462b86a88a5b))) (q (q (w 0x182423087a90a6f 0x10b43cd455981d2 0x127c1c6855908ee 0x3a430481011102) (w 0x924223442d85a2 0x1e8454988048ab3 0x14b629687b48b2b 0x1ea440c82f91271)) (q (w 0x64c248459b8f9e 0x170617c86548b67 0x2442f6c17d0fa5 0x269c4bd87be8c03) (w 0x88c26b461f8f7a 0x18b41b781b28447 0xa8c3f885e519ea 0x14543c741b38ff2)))) (q (q (q (w 0x315c2e944d780da 0xbd417980170422 0xb2c63a857d0936 0x1ea4408824906e6) (w 0x103435242cb8196 0x32c26b40f181e2 0x1d2c0f944d78f5e 0x192c016879b125e)) (q (w 0x1b43c7827f0afa 0x1f5426b87af0196 0x84c1db886683e7 0x1ebc06582de89af) (w 0x145601487d30122 0x1ecc3fc82a306f1 0x15b43cd80910a2a 0x1f040f980290fa6))) (q (q (w 0x3c6078849a83e7 0x9b61d3826d0465 0x8620f9c1f30741 0x15fa10cc39d08b2) (w 0x86415485db0812 0x102612182b90553 0x1eaa28ac0f50d69 0xca2f2ca1d139a)) (q (w 0x15ac104403398ae 0x1b84136420981ea 0xbcc10884908c53 0x3114489449185ea) (w 0x23c0fe81f70dce 0x124157806d0c4e 0x864628462787fe 0xb4402286b1150a))))) (q (q (q (q (w 0xabe11b82af04ea 0x189e1ff87a70c4d 0x8dc10582111965 0xc5c314463598ea) (w 0x31f409243178cd2 0xe9c5764125822a 0x18a63de87b50f72 0x24e42cd8ab70f55)) (q (w 0x159c2f18c9f0176 0x3d4177463984fe 0x2abc3f042ef83e6 0x19163d787df0fae) (w 0x32aa324c1c30c3d 0x11a4322464d8a36 0xbbe22181f305de 0x4a423482811009))) (q (q (w 0xbbc05789310c76 0xa060f980f50886 0x1ea43b8824907a9 0x14c10442ef8f7a) (w 0x66414d81b7042a 0xbe4053838b14c2 0x200c40c824918ea 0x19a428287bd0f52)) (q (w 0x1eaa029c56d04ea 0xac410a42098ab2 0x14f40538a8705fa 0x189c2d383a90412) (w 0x222413a870b0cd2 0x19242ca85e5052e 0x15ac3e986b500a6 0x14142b682750cd2)))) (q (q (q (w 0x14e0f984af01ea 0x82622b83011495 0x8243af888b0879 0x18a423b89cd0c8e) (w 0x109c3da87b90f2e 0x82613a86b10cd2 0x185c622806d0521 0xbcc04681930ba6)) (q (w 0x191c16b8acf05ea 0x1e944fc8705139a 0xa5c44482750cd2 0x1e9c1ff80608523) (w 0x191a2acc4af0522 0x273412484918922 0x15643d088b7167e 0x22243ef82090522))) (q (q (w 0x15b413a82970cd2 0xa040f984af00a6 0x22dc048837880a7 0x3d405787d30f36) (w 0x14c094856d0052 0x19ec203857e80a7 0x315a104c21908ee 0x1e545d28991007e)) (q (w 0x14c3e042818d56 0xa460db82dc80a7 0x2ec17b819d09e9 0x176a0cec2750cd2) (w 0x12521bcca5305fa 0x23408144f5899e 0xb4405a851e8207 0x14e02983a08ab3)))))))) (q (q (q (q (q (q (q (w 0x4b611b812d05a1 0x1656096808d1491 0x1e3a30bc2db0529 0x189e0168b5f1706) (w 0x26a314c0490135 0x191607a87b91a56 0x3d409284671905 0x61c31c87ae824b)) (q (w 0x7cc221846708ca 0x170231cc56d00a6 0x1e6c3f08439016a 0x18e43d7896f0fbe) (w 0x10e62b6805303e6 0xe822e0c09100c1 0x1a428144398872 0x2ec1ea899104ca))) (q (q (w 0x159c1dd8c9f0332 0x178c0748609030e 0x10e43e0426584fe 0x27e415180028873) (w 0x25bc3cd84250c73 0x1e6c01487d30122 0x14c21c81250ada 0x14e1d087c103e6)) (q (w 0x4963d98d090f69 0x2f920f9c2cf0fe1 0x23da167c7f117d2 0x2ea42d284e5008a) (w 0x14c24244258afa 0x10e420282ce8873 0x15bc3e980e90d4e 0x1e8460a842c859f)))) (q (q (q (w 0x3a435382cf0f3e 0x3c43b342cf8a2a 0x49419382ef033a 0x1a9c13a8669050e) (w 0x3c613f85e301d2 0x293412d81c50cc5 0x14b44e686470b9a 0x1ef44d387b717da)) (q (w 0x9d433482870f66 0x322c49e82970d8a 0x3c607880e300a6 0x3a435380cb0859) (w 0x16641bf8280824b 0x111c23b853f0072 0x4943fc87f315be 0x9d43588669050e))) (q (q (w 0x23ec44480e90c12 0x19d20e2c249052e 0x4940e287f30092 0x271c2234125850e) (w 0x494202880304be 0x9d433480f10492 0xa5c44480e90c12 0x702092c05301ea)) (q (w 0x59c2ed866f08ae 0x99c29841c18602 0x101c0e0830b0a82 0x11dc1538a4d0396) (w 0x1edc5f689cd0c8e 0x164c3de87b5134e 0x9d43588669050e 0x71614b88fb0d8a))))) (q (q (q (q (w 0x5fc0698087121d 0xb5c17982f502ee 0x327c323886b0956 0x19a414382ef0ed6) (w 0x178c14b888904ea 0x11a40ce824904fe 0x24f409281c5086e 0x164c02982cf1916)) (q (w 0xe24212419d8a0a 0xb120e2c4e5137e 0x9242be89bd005a 0x1fe212fc27f0bc6) (w 0xfc08042678596 0x2341798c408503 0x191c435820b0422 0x1e8c12489cd0c6a))) (q (q (w 0xa5c44482750cd2 0x67402983ac858b 0x99e13387bc8597 0x3c62c980f10f2d) (w 0x6742c981250f49 0x1cc62b812c824b 0x282c1b087950cf6 0x82c10880d30966)) (q (w 0x144420384c10956 0x1e9c53f82c50bde 0x11dc0788125074e 0x1ac4165869b04ce) (w 0x24f414b86c504ea 0x1ce029819d1916 0x16942e583c30f29 0x34c3b2835b1416)))) (q (q (q (w 0x3a435381f317d2 0x26ec2f7800b0fe2 0x1ed440187fd0ffe 0x1b140398747080a) (w 0x674645893d052e 0x2cfc248407380a6 0x1e8c12489cd0546 0x222413a8669100e)) (q (w 0x1ad403940f1852e 0x18f4104407381ea 0x1c6c1c38344824b 0x75c1828ce3080e) (w 0xa8c3238a4d0c3e 0x1c4092824f050e 0x24f454384c70a62 0x220437e86c511f6))) (q (q (w 0x9d414b8c8b0cda 0x9fc29e80e9067a 0x1ef43df87b717da 0x97c34783ce80e3) (w 0x5c404383d90bb6 0x14d429882f305ea 0x29340fa825b133e 0x9241518647159e)) (q (w 0x23ec16187ab0bca 0xa5c336864b0d8a 0x203440c827f0956 0x496029807300e2) (w 0x4b617e84090a61 0x6760db84f709cd 0x4b415485430571 0x90c0ba86ca825b)))))) (q (q (q (q (q (w 0x161c1c580c70186 0x4b20bac78f0f26 0x66414b88fb050e 0x4b650e82f90ace) (w 0x31c2e980330429 0x4b43d4859b0536 0x6640ce817503ba 0x220438585e3127a)) (q (w 0x322c50e85670c12 0x3a413a84ab04fe 0x49417c85051016 0xce029807300e2) (w 0x2c8c3d184c71129 0xa8c15582b105fa 0x1c2c362845908aa 0xa5c2e485670dfa))) (q (q (w 0xb0c29e82f904ea 0x1cc03881250066 0xb0c40c403380a6 0x1ec1fb83f4824b) (w 0xa8c12d8a6b077a 0x76c09287ab0492 0x9d437e88191026 0x13bc3748c32824b)) (q (w 0x202c40889510a4e 0x4b613a870b0dc2 0x201c44a84ab098d 0x116422a81cd0706) (w 0x14f454385c9041a 0x28740538199025a 0x1c2c362812505f2 0x9d414b86690dfa)))) (q (q (q (w 0x1cc02980710066 0x1c61eb88948067 0x131c17e81991416 0x24f42b38ab7150e) (w 0x19a437e870b0d8a 0x322c17c8a1d067a 0x201429e8275052e 0x1d1c3da88030ffa)) (q (w 0xce02980730066 0xb54273897f09d5 0x176c36e86f90a9e 0xa5c47d82f305ea) (w 0x6dc0e684e680e7 0x66c0c986ee824b 0x12ac2b384d900e6 0x5d61e08bde825b))) (q (q (w 0x1f5425583770389 0x1a9c28287d912de 0x322c49e803301d2 0x140a0e2c7af00a6) (w 0x7143f041f3849a 0x8262768554838b 0x1f643ed84c10465 0x1d243b18cc30736)) (q (w 0x9d437082b30666 0x2c5cc423385ee 0x12ac2f384b30017 0x130442982110bde) (w 0x16c2126c43b11be 0xfdc29d84a10412 0x1f64260865318d6 0x5d4126846b0fb6))))) (q (q (q (q (w 0x9d437e86e10cd2 0xbc414b86c51112 0x8cc26c82f505e6 0xfdc32987da82eb) (w 0x11ac0ab84a30fb2 0xbdc11981750ec6 0x179c00589ba82eb 0x12ac2f78125040a)) (q (w 0xf52005c7530ea2 0x178c3b180bb03e6 0x159c15882ab04fe 0x13042c2826083e7) (w 0x11ac66187d90fb6 0xacc158800b03e6 0x159c1dd86470556 0x1f7c01987af02ea))) (q (q (w 0x9d43708669038a 0x322c49e82970d8a 0x165a005c7e100a6 0x5d629284a1097e) (w 0x31c24089dd012d 0x40403387d90e46 0x9943138237174a 0x1a1c304805301ea)) (q (w 0x7161dc839b01d2 0x189c24084190fa5 0x55c3cd87d90946 0x1d240ba839b038a) (w 0xacc221820d09da 0x1c2c34381f50546 0x28742b38ab70dfa 0x14f42c9827501d2)))) (q (q (q (w 0xcc3ef87af05f2 0xce00580f500a6 0x59c357809d0fa5 0x1bec15884f909f6) (w 0x75c3838a87134e 0x13041fb86690dfa 0x1edc3dc884b04ea 0x131c038409d8a7a)) (q (w 0x13bc40384ab067a 0xaac1068389039a 0x1bf438586c50332 0xa5c50e8567156e) (w 0x27417c853d04ea 0x2c02980330fbe 0xda453f400b8f82 0x1c65ea87ae8067))) (q (q (w 0x1c20bac4650645 0xe32038c0b50882 0x66607486a70896 0x7162ed86f9077d) (w 0x5f43e986730f35 0x2c0b280e90c12 0x7361fb85c28017 0x194a005c0710015)) (q (w 0x1b4c3fc407187ee 0x14c3ec41d79016 0x8261bb86fe83e7 0xfc289840312f1) (w 0x10d437f80fb008a 0xddc50180290fa6 0xa43e9835d08fa 0x78e1c281e281f7))))))) (q (q (q (q (q (q (w 0x18a0c8c1910015 0x18e01487d30806 0x8361558547043d 0x3a4353868701f5) (w 0x2c0f987df0932 0x3d45d1400b8faa 0x157c005c00b0322 0x6462b6879a81f7)) (q (w 0x7ce356837f08c5 0x68614f82110341 0x18d2081c0450205 0x158c005421f8122) (w 0xe941cf89788467 0x158413187d2849b 0x1edc3d987970206 0x93e00580e90c12))) (q (q (w 0x1e6c23085370719 0x1824065849b0afa 0x1f5412780e90d4e 0x2c5cf823301f6) (w 0x8ba127c5150fae 0x97e255812d024a 0x17642fd839d0b01 0x28bc321803f0166)) (q (w 0x293c339810307fa 0x1e5c1f6835d0122 0x182413a86b10f6e 0x902059c0e90d32) (w 0x3a430482490122 0x2032081c2971112 0xa042ec424194c2 0x3144517808f150a)))) (q (q (q (w 0xfb41ae8219055e 0x1ac408187a30f56 0x3a434c860904ea 0x93c2b087d30166) (w 0x23e119800b01f6 0x31c02182f501f9 0x684309809b1686 0x7ca059c2750cd2)) (q (w 0x97c0d440fb87ba 0x14c429d88ca81fb 0x7ce0ca8a108207 0x6960d28a191151) (w 0x106c33c862f0e9d 0xa9402c425f87ee 0x1e3c14a817103e2 0xb401c80450186))) (q (q (w 0x8dc16883f11112 0x1ebc2578249052e 0xffc2ac40598b82 0x16602c83a083e3) (w 0x2f7c06181f30529 0x157c02c41f38492 0x894290405997c6 0x4f2130c11506a6)) (q (w 0x454218413d88d2 0x77c366834a84c7 0x954431826583ea 0x222431885e30532) (w 0xa5c13f825b01f2 0x45407a8249023e 0x1f4c017879b0122 0x2ee2133c0590052))))) (q (q (q (q (w 0xd641af8ae70702 0x3a434c825d0e26 0x157c0e1401d803a 0x3a43438a6f003a) (w 0x1ee469587b5023e 0x1e6c04880f504ce 0x16401487d3005e 0x98414c8272823f)) (q (w 0x24407a82971112 0xa43e9802f0f36 0x47e08f878f00b2 0x13212ec2670f5d) (w 0xa6412a8ceb02e2 0x3d414b825b1112 0x1e3c01487d30122 0x164017879b0492))) (q (q (w 0x1363d7825d023e 0x56c08fc0f905b1 0x18c408a8265087e 0x96c14c827f0bc6) (w 0x222412a82490122 0x1e6c01487d3052e 0x2a443c7415b805e 0x9540b8815b04bb)) (q (w 0xa43e982971112 0x13402c802f0f36 0x30a44cf404d8f5e 0x5e44b2809f188a) (w 0x79448b819303f6 0xa5c44480f9018e 0x1f4c13f85e30c62 0x360a02cc1bb0052)))) (q (q (q (w 0x267a0c9cc950b72 0x5e41a589650532 0xca40fa820103f6 0x32540c98863122e) (w 0x222408a80f9018e 0x1f4c13f8631052e 0x64e017879b0052 0x10f423480590455)) (q (w 0x16623780f5016a 0xa520c9c1930da1 0x8ae14b8889127e 0x72026c04d0741) (w 0x314537811907f2 0x244074852b0d0e 0x2fac58287aa803b 0x203208ccb230f4a))) (q (q (w 0x184c637817b0b6e 0x22240dd81190492 0x46613f8631052e 0x13b43ae84691465) (w 0x1e8c66084d5174a 0x9960dd80f5005e 0x108c53f804901f5 0x2b64511817b0b2a)) (q (w 0x184c63780bb018e 0x1ac40dd82650492 0x2224074860904ea 0x164c13f8631052e) (w 0x109c017804d0232 0xc342eb86648093 0x10c01e80690486 0x126c4de8587039e)))))) (q (q (q (q (q (w 0x30541a484d501c6 0xcc43d184a90f3e 0x9fc2f181bb01ea 0xf6026802f02b6) (w 0x184c4de890518dd 0x56c024803d0492 0x18c42f181190b26 0xbc14b827f1112)) (q (w 0x203201ec1bb009a 0x259414a40498b72 0x339c0bd820103f6 0xaea07dc0c70092) (w 0x7ac56d86510802 0x204c63d851f03e2 0xcc407d87ff04ee 0xa5c44481bb005e))) (q (q (w 0x24413f85e30c62 0x10c33980c3016a 0x1e3c0748609149e 0x8040fd896481f7) (w 0x5ec14a8aeb0233 0x3ec569876b19ce 0x264405a80c70086 0x2f8c0488673149e)) (q (w 0xf40be87d301ea 0x222407486090f1e 0x13413f8631052e 0x126024880681f7) (w 0xa4a0adc1bb093a 0x339c0bd81f5181e 0x161c1788049039f 0xa5c444815b01f2)))) (q (q (q (w 0x1e6c08a827f0c62 0x24402c8049805e 0x3a430480fb0f36 0x134017817d0fa6) (w 0x17b202cc78f007a 0x10c08c40fb8ce6 0x339c0bd849d18de 0x6ec41980c7192a)) (q (w 0x9fc31882971112 0x2f8c074860901f6 0x1643c7803d009a 0x2cdc279830c8087) (w 0x1ff440384ad023a 0x31ec0e786bf0cca 0x2224318893d0b26 0x14ac11e824705e2))) (q (q (w 0xa5c13f82ad0092 0x64c04885710b0e 0x45401487d30f36 0x1e3c01e80590086) (w 0xf6026802f0662 0xf3a021c04d0fb1 0x12629a853107b2 0x2a1434780430956)) (q (w 0xa5c47d8091011a 0x16612480c30196 0x306427981b709a9 0x175c0f984ab0a62) (w 0x8dc5ef8295000a 0x23ec44481dd00b2 0x92406180c7052e 0x14c4364858a80b3))))) (q (q (q (q (w 0x204c24984ab033a 0x22241248059100e 0xab449e829711f6 0x16606180c7009a) (w 0x10c04880cb07a5 0xf402c817d0fa6 0x1334075404397c6 0xbec2e989190a7a)) (q (w 0x1242558807101a 0x6fc2e580010d16 0x11341248501038e 0x9d437e842702fa) (w 0x1663e9829711f6 0x2d2c0be853d1231 0x1fcc40688070892 0x2934320825281d7))) (q (q (w 0x2e5c2e983f704be 0x6fc2988c5704e2 0x92428084ab038e 0xa5c47d86c5089a) (w 0xbc0be82d10102 0x23402c80eb0fae 0x19cc16887d3010e 0x3a430487d70086)) (q (w 0x2e7a021c04d17c6 0x1aac3fc8a0b0956 0x13b414c86e918d6 0x16b42d785830a76) (w 0x2fe4184844307ba 0xca40ac8731076e 0x14544198c950da2 0x1b8435880bb0196)))) (q (q (q (w 0xab449e82750dfa 0x12202cc593009a 0x1a2c2a7830d0032 0x413886610de6) (w 0x71c0df853118ae 0x113412485010956 0x1824339829711f6 0xb44046808701d2)) (q (w 0x19cc3e987d902fa 0x1824021859300b2 0x1341988be301d2 0x982000c03d0fae) (w 0x1dc200cc0f509fe 0x9e400c831304c6 0x1f4c07a82610532 0x1f6c091811d0052))) (q (q (w 0xf400087d70fb2 0x185c24e4001809a 0x1f4c04880f902f6 0x3043e940198052) (w 0xc943a8403d8052 0x1a3c02484ab11d6 0x2440468081150a 0x32c124804d01ea)) (q (w 0xa5c47d81410186 0x314c08040438492 0x89c02181ad0c12 0x126017879b0002) (w 0x5f43e98b9f0699 0x2f8c02680490c02 0x1660168bc68093 0x10c0d686090202))))))))) (q (q (q (q (q (q (q (q (w 0x8da021cbe3044e 0x10c3cd860100b2 0x10e000802f0092 0x23ac2db8ad31019) (w 0x32c637890502f6 0xbc3098249016a 0xa5c44481bb01ea 0x126026827f0c62)) (q (w 0x1e3c024860107e1 0x1f603e809680b3 0x1f5c021805917c5 0x4113822a8087) (w 0x1e6c01487d30122 0x1e3a02cc02f0086 0x1e6c12480590092 0x2c241304049805e))) (q (q (w 0x13407a802f044e 0x85c256819c80b3 0x2a1440686330d82 0x5cc0bc8ad3188a) (w 0x79448b88eb1066 0xcc405a80f90032 0x22240dd879b01ea 0x24f413f8631052e)) (q (w 0x11bc026802f055a 0x1643c780e90c12 0x1f4c04880010a0a 0x49c017879b0052) (w 0x1ebc3eb80490086 0x6618d84da8003 0x8fc00c83631221 0xa542f484c50496)))) (q (q (q (w 0x1e5c3db817b0bee 0x6614b86c51112 0x10e1e080ad0fa5 0x18843db86d30f65) (w 0x1f5408b87628093 0x13605a80cb0176 0xb44339807b0085 0x1ebc02680e90c12)) (q (w 0x1e3c588872c8087 0x166016846f0072 0xa43e980910a56 0x3a4304804d0086) (w 0xbc00087af0f36 0x434375834e8003 0x184c34e80b505e2 0x91432f40818492))) (q (q (w 0xd3c1ab810c810f 0x2b3c14a829900f6 0x1a0c1a8408d8492 0xf2401681f5021e) (w 0x6ec13f8631122e 0x306000877a812f 0x15741a287151725 0x3ae6a386068197)) (q (w 0xeca07ccb0906a5 0x193432083ff034a 0xff400385fa81f7 0x14d42b087d3065e) (w 0x29fc25580d31416 0x1e0c3c282490f4e 0x3a444086870eee 0xab449e829711f6))))) (q (q (q (q (w 0xdec003828a8233 0x29fc1fe83e91406 0x2cbc1ae881b065e 0x1a1c3db87b90c0e) (w 0x2cda08ec0e91102 0x89c07c4087810e 0x48e3c780f9805e 0x2c6a093c0810f5d)) (q (w 0x5c45484159844e 0x56e040808d0f1e 0x9fc32585e30f5e 0xb2413441938182) (w 0x7d41b841a5933a 0x1dfc540832906a2 0x65a0d6c0010662 0x5bc0d28855074e))) (q (q (w 0x1f4c3268443112e 0x94074888102fa 0xbf40b34197835a 0x13342ba8c3110de) (w 0x1e9c23b8a7f09de 0x1e143c4878b198e 0x1b8407488810eee 0x29fa0d2c2750e16)) (q (w 0x6b607488810ce2 0xddc4138c1f1329 0x6b440987f50cee 0x1a9c44080fb0fa6) (w 0x3ee00080e9034a 0x1dc5c986710689 0x204c170876c80ef 0xd1453f8b2f1152)))) (q (q (q (w 0x3a444086a715fe 0x9d4385827f0bc6 0xd3c4ec8b88834b 0xfdc00941ad859a) (w 0x4e0d68b930642 0x1f4c0098b910a5d 0x3a444081a500ee 0x25a009c0fb0182)) (q (w 0x25e3c7807782f6 0x30407c87af0fb2 0xfa43e940fb8742 0xd4c14c82e517be) (w 0x192c37081d903ea 0x9d41a283f70d0e 0x1ebc3d380e904fe 0x168c22041ad874e))) (q (q (w 0x186414280f2837f 0x296445882250b62 0x2fbc3c784ed0652 0x192c21b8081035a) (w 0x29fc221827f0bc6 0x1dec07488810fae 0x3ce3ed87af0002 0x3cc3f084ef0359)) (q (w 0x65a079c7db0fae 0x29fc2218b9f086e 0x1f6c07488810fae 0x10dc00940f381e6) (w 0x220453f844301e6 0x4e3eb87db01d2 0x4e00980fb0326 0x3ce3b189d11aad)))))) (q (q (q (q (q (w 0x40c255856b1045 0x52c0758b4f0492 0x110c190829711f6 0x3040a78b93068a) (w 0x158431540eb8026 0xd94271800c81f7 0x116c20786110cfa 0x12ac697876b0ea2)) (q (w 0x23ec07486870206 0x9241ee8443052e 0x65e2b08cb88327 0xafc3a686a30b15) (w 0x220407d8193032e 0x157c190834501d2 0x53c5c981450296 0x3ee07580130182))) (q (q (w 0x1ee442a855f0325 0x5140a580eb01f6 0x53c5c983450642 0xaf2075c0130182) (w 0xc846ae80f30ac2 0x5140a580eb068a 0x4c060814f1726 0x2ac38040eb8fae)) (q (w 0x1c8c39f876b0ee2 0xc846318d568157 0x1c84260865c81e7 0x3cc42183b70e76) (w 0x209c30a40ab8156 0x2ac3a9876d1026 0x3ce0be8b4e8157 0x25c4421844f0e75)))) (q (q (q (w 0x3a444080f30642 0x4c060814f0296 0x168207dc0eb0b26 0x3ec3a98737104e) (w 0x4c060814f0296 0x52c0a781450156 0x3ac1d080130182 0x2ae3eb80eb173e)) (q (w 0x240202bc0570fa5 0x339c68584d503ea 0xea436f40eb8376 0x3ee0ae81550e4a) (w 0x1d143948d470b41 0x116c14e871a82ab 0xf740db87df0dde 0xc8416e88231606))) (q (q (w 0x148c460839b05e2 0x63c5538acf15f2 0xbc11381ed02e2 0x9fc2f1864b028a) (w 0x92407488810842 0x53c055834302aa 0x63e00980c10296 0xe2c07580e70ed5)) (q (w 0x5140c7878f0c26 0xa5c362827f0c62 0x92407488810842 0x53c055834302aa) (w 0x3ae00980c10296 0x1cfc39183b50b41 0x63e21b855a82ab 0x108422180eb01e6))))) (q (q (q (q (w 0x53c0a580e91102 0xd0c00980c1028a 0xea463140eb8156 0x3ce3df87290ebe) (w 0x5546ab845d0841 0x2dcc1a241558aa6 0x140416e82ff01ce 0x39e124827f0bc6)) (q (w 0x89c01781691735 0x65a0b4c1bb0f1e 0x15a073c55301ce 0x5540b480e702fa) (w 0x3ac074888101e6 0x3040a5814f028a 0x75202bc0ab0026 0x8d40ae874102c2))) (q (q (w 0x63c2b58b4e81cf 0x3a444084210886 0x5140a7814b0686 0x2ac02b80c10026) (w 0x5842d0872481d7 0x157c3a0878901ce 0x3ac009800101f6 0x552055c0ab00ae)) (q (w 0x3ac2af80e91102 0x5140a7814b00ae 0x28fa009c0130156 0x4c3eb405786ba) (w 0x192c5cb8bde8027 0x192c04040ab84fe 0x1f7a073c27f0bc6 0x17da075c7d908fe)))) (q (q (q (w 0x1ee43db87bd0982 0xa5c362802f01ce 0x110c63081a681e7 0x1f540958b6906ee) (w 0x3ee3c781530f5e 0x3040a9896f01e6 0x5f4079c0e90d4e 0x1f541d58516828b)) (q (w 0x52e3ec87db0e5a 0x53e0a58d551921 0x1d243ef80570fb1 0x25bc0a287d3029e) (w 0x3a434c80f3004a 0x1f4a02bc0130182 0x1f542a4824908f2 0x2e7c4b787af0fb2))) (q (q (w 0x15c2b9829711f6 0x245455940578026 0x3ce3bb87830956 0xa5c36280eb0fb5) (w 0x13041d589ee81d7 0x53e112878e828b 0x2e043fd83ab0789 0x20520aac8130e7a)) (q (w 0x2da439684430756 0x1dc3c7812b02bb 0x1f6c3ec87e102a6 0x1b84385877b0f5e) (w 0x4c000805704ea 0x25e07c809680af 0x1dec3d787d902a6 0x15e02b80130002))))))) (q (q (q (q (q (q (w 0x142025c04b0f1d 0x24d43c7405183ba 0x586589878e81f3 0x1e3a0b4cb9d0f1d) (w 0x193c3c7418f9266 0x65e61f878e8327 0x1e3a0d6c2b50f1d 0x2c43c741cf8e2a)) (q (w 0x7562bb878e8163 0x1e3a0eccd330f1d 0x8843c741dd9276 0x8e011878e83cb) (w 0x1e3a084c1090f1d 0x843c741eb8826 0x7b6367878e8043 0x1e3a0a0c1410f1d))) (q (q (w 0xc943c741f197b6 0x4ae095878e83e7 0x1e3a065c0cb0f1d 0x5643c741fb8446) (w 0x80601487d282b3 0x9a210bcbef0865 0x2a608a80a908d2 0x1f6c3ef8ca71699)) (q (w 0x88610087e10fae 0x802111c0d70881 0x6b40b740eb81d6 0x3ac012812b0152) (w 0x454060862302b2 0x8843ec40258026 0x4c01281150246 0x2a61118bf0804b)))) (q (q (q (w 0x1fc0cb80d71aa5 0x176423840eb822a 0xf641e587db06ea 0x14c429a84b30726) (w 0x12ac1ae817f01a6 0x24f414b88fb0d8a 0x9240748687055a 0x2e7c13f864b011a)) (q (w 0x1ebc0758b930fb2 0x1f5c10080250246 0x9600981150182 0x94100812b0295) (w 0x4c08a862302b2 0xf43fa40eb8182 0x5545c981af0fe6 0x943eb84870256))) (q (q (w 0x30407581230402 0x4420a5c013022a 0xbc03f804b0142 0x1f6a03fc029022a) (w 0x28c40fa819792aa 0x35bc40a87da835b 0x1fc0aa8b93035a 0x1b843eb81230296)) (q (w 0x30401282750e16 0x3ac0098201022a 0x45403b87ae804b 0x1f6400980250182) (w 0x258c058816e804b 0x1fe0f2814f0096 0x32dc01680a90855 0x2340ac817116f2))))) (q (q (q (q (w 0x9fc32583a10c46 0x45403f80e90d0e 0x45403f80a88163 0x7d40cb83068153) (w 0x2de442e8cb7005a 0x1b84046817104ba 0x1a1c13f864b04ea 0x1ebc05880a901d2)) (q (w 0x1f5c060811500fe 0x941d08013004a 0x192c2f1812680ff 0x1fc060811504fe) (w 0x28408640138026 0x286014811500ff 0x1e6c01280130741 0x48c07d4013805e))) (q (q (w 0x1dec3ec896f00ee 0x407486a70f5e 0x9602b81150026 0x48c39681450fb5) (w 0x1f643f080770256 0x943d7877b0fbe 0x960008057022a 0xee1d5803b1559)) (q (w 0x940f884df0979 0x2040b8862302b2 0x1dec0a983a1011a 0x9fc2f1864b0f5e) (w 0x15e01280130002 0x25ec22183f70f61 0x192c0ad40778e2e 0xe82040c27f0bc6)))) (q (q (q (w 0x1f6c27785b500ee 0x1de0a987e10fbe 0x54c03b80810741 0x9402b87af0ef6) (w 0x413a86e10e16 0x39c07d40258026 0x54c3d7896f173e 0x3a435380010ef6)) (q (w 0x1f6a02bc013004a 0x6fc3ea407782ba 0x1dc09581bb113a 0x1ebc3ed80570fc2) (w 0x1b84000877b02a6 0xab449e82750e16 0x25c3ec40578026 0x1dec0a980570abe))) (q (q (w 0x4c00080250f5e 0x1dea000c02f0f36 0x9600080138016 0x1ed43db82790f71) (w 0x2cfc0e7872880af 0x8043e984d71a8e 0x1ed402b82750ca6 0x1eb43de87b90f6e)) (q (w 0x15e0008287134e 0x84410582f30389 0x9d44e685670dfa 0x43e040778546) (w 0x23617883ba8103 0x1f1c3e5803d0fa1 0x70a01ec0010f92 0xb424e409780ba)))))) (q (q (q (q (q (w 0x2a605a82db0216 0x4ba03ac1d100e9 0x1ec04980b18152 0x192c0bd886b0526) (w 0xa8c0c481fd04fe 0x18fc0d78a068183 0x133c545836b06de 0x15142a381f70182)) (q (w 0x25ec13d81890d32 0xa8c1ff80e9092a 0x7f405840e785f2 0x624147807b0126) (w 0x2c613f864b0526 0x3ae08a84fd1905 0x83453e81e300c9 0x1bf41088a270af6))) (q (q (w 0x100c2ef88b50cd2 0x322c13a818907f6 0x1e0c260865315e2 0x732032c77905f2) (w 0x1f0207dc8ad08d6 0x1074344410b967e 0x1e2a093c0eb0247 0x3e2095c785161e)) (q (w 0x1ec3b7412f83d6 0x360c04882de828b 0x1dea0a5c2010f16 0x55617c844d009a) (w 0x1f4455d85dd0f89 0x24c2fe80d082b3 0x96c1b981810116 0x1eda0adc27f0bc6)))) (q (q (q (w 0xffc20f415d9962 0x1e020cbc7890f02 0xbcc2d941ad883e 0x159c26c8acf05ea) (w 0x6be124827f0c96 0x173c2f382f50301 0x15040b681830c3a 0x192c049808b099a)) (q (w 0x96c24a827b111e 0x9240008c8b04fe 0x1b0c075878a82db 0x5b437683f707ce) (w 0x21d41008c8b04b6 0x9240008779050e 0x2d40ec40eb8eee 0x38607081d882db))) (q (q (w 0x68a0c1c91d0ecd 0x68e33681dd03ea 0x140419b81e10361 0x2b3c3b780b506e6) (w 0x96c325807b0116 0x6c6124820104fe 0x192c2f186db0ccd 0xa520dfc2f90cda)) (q (w 0x1e2a0e2c09302f2 0x6fe13f81b1037e 0x6140fb82f309e9 0xa8c2c489cd0ace) (w 0x169c1b78494839b 0x16240e687ff030a 0x7fa0e6c2a30fa6 0x23c3bb41cf840a))))) (q (q (q (q (w 0x2bc00087ad0f6a 0x5643e3408f8002 0x1f4c1fb80aa815f 0x1ddc4a08197035a) (w 0x2ae14380010016 0x1e020a0c0910281 0x9240a080ab0232 0x2ac2b087d3011e)) (q (w 0x33c06382de8157 0x9544cf81950d92 0x80413f864b0122 0xce40ad40cf8492) (w 0x1de43c282f90a52 0x14f40ce8543019e 0x14c467d82ad127a 0x23ec25585350796))) (q (q (w 0x4661008249052e 0x464077813d0205 0x38c0518cfb1012 0x18ec20584ab0492) (w 0x2ac100804f0f5e 0x2ae14b88fb0002 0x15c3da811d0b15 0xc743b140578156)) (q (w 0x40e21e80b501ae 0x32e065864d0fa5 0xc9a08ec0f11015 0x40c22184690196) (w 0x9d43588669050e 0x405580570f82 0xf9c1378bde827b 0x158437b87d30a9e)))) (q (q (q (w 0x94c1c3836d0cde 0x40c1ec8443068a 0x9fc32585350a62 0x23ec12482ad127a) (w 0x2c542b98593052e 0xd0414d85f48283 0x40c23481750dae 0x15cc0a087ff0e8e)) (q (w 0x19a400087c1027a 0xa5c47d824904ea 0x40e05580570b26 0x1ac10582f3121d) (w 0x2f7c26c856702fe 0x68413f864b159e 0xf1209ec2750cd2 0xa843fc841506b6))) (q (q (w 0xe9c069813d0af2 0xf6413a86b11816 0xa5c47d85310a6a 0xab449e8a0b0492) (w 0x506143811d0956 0x5060a085c5090d 0x150423b81251129 0x50440881a9149a)) (q (w 0x9d435880cb1416 0xf64156893d0d8a 0x47425585310a6a 0x92414b88fb050e) (w 0x566069813c8283 0x14d40a088b70ffe 0x23ec143811d0956 0x924156893d052e)))))))) (q (q (q (q (q (w 0x5d602e8b928283 0x1f4c2a783fd14b9 0x282c09e85610536 0xf646058a7f01a6) (w 0x1ac425585350a62 0x924156893d04ea 0x6562b9829711f6 0x127c1e2844513c9)) (q (w 0xa6c1d38a7f1496 0x6bc21183170fe6 0x15cc13a86b1032a 0x1b1407e8806832b) (w 0xa5c47d82ad127a 0x1fc423c858a81fb 0x15cc07e81950ffa 0x164c08187c10282))) (q (q (w 0x2ac14b88fb0002 0x4e207ec0570492 0x40e00080b501ae 0x1f2c09ccb5714fd) (w 0x50613a86b10f8e 0x4e613a86b10271 0x172c2bf836d13b9 0xf640378895042a)) (q (w 0xa6c14f85d30bb6 0x14d429880d3089a 0xbe405381250432 0x201c40981a90956) (w 0x9d435886690272 0xab449e80e90d0e 0x40c0a0829711f6 0x3f400082490156)))) (q (q (q (w 0x2d5c2de412580ae 0x5040928877100a 0x15c05580010206 0x2d40f6412581fa) (w 0x163c669844d0dca 0x1b843f086b905f2 0x49405780ab04ea 0x15e02b80fd0002)) (q (w 0x1fd40d281750bb9 0xa1c02b845f1026 0x174407e81250156 0xab449e80fd024a) (w 0x1ec16f87c080af 0x7ac2208111016a 0x2d416f40af822a 0x454088810f00f6))) (q (q (w 0x12c5c9842a81fb 0x1a1c29980fd005a 0xa414b88fb01d2 0x15c3d780af0492) (w 0x25bc02bc0010156 0x2be1818bba8157 0xeec14d820b0c35 0x261400f80af0cb2)) (q (w 0x68405587bf0636 0x1edc5f687ad0f72 0x24f413a86690002 0x12ac403401f855a) (w 0x10e021877a815f 0x496000800b1229 0x47431a85611a1d 0xa1c05784ab0f06))))) (q (q (q (q (w 0x10e0218056815f 0x4e64068c810e69 0xa1c000863902b1 0x12ac29a82ad127a) (w 0x506124829711f6 0x2ac02181030881 0x2342d8401f803e 0x11f41ca84430a12)) (q (w 0x14ec02d801b002e 0x14d429883d9079a 0x23ec07486a70d0e 0x13cc27685cd052e) (w 0x24f41bb84e509e2 0xf5c62a405b855a 0x5c23e8435072a 0x8fc30d85db0036))) (q (q (w 0xddc27284f300b6 0x3a435386870b9a 0x2fb43db82ad127a 0x1ee40d0801f0f66) (w 0x43d682750cd2 0x5c36c87be802f 0x24f43db87b90f66 0x346a00bc01f055a)) (q (w 0x23ec12487d3043e 0xa8c0ac401b852e 0x24f430786f50a9e 0x9d433481a1055a) (w 0xa5c47d84ab0a6a 0x16e17a82f30492 0x9d433486470fbd 0xa1c08e805b011b)))) (q (q (q (w 0x301c25f888280b7 0xd7409e84b30532 0x15843e9847901a6 0x12ac29a85310a76) (w 0x24f414b88fb0d8a 0xd9a055c249055a 0x1f4c20e877d11b2 0x1fcc15085610ea2)) (q (w 0x164c02d80ab035e 0x15c00f80170f82 0x10e3ed80430002 0x1f443e586d90f89) (w 0x1584092405b8f92 0x23ec057801b0a62 0x7c02d8249052e 0x10c00082ad127a))) (q (q (w 0x50408e401b802e 0x5b417340af850e 0x1f4c40687f30272 0x6c05785610156) (w 0x24f400f805b00ae 0x5c0218001055a 0x117c2b08692802f 0x400f8043002e)) (q (w 0x5e13a8669050e 0x43d682490a65 0x11e414685e88037 0x1edc3d9804906ba) (w 0x3f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,76171477058517706916503607),(3,63228830932999),(5,136352328269855),(6,8117553743976475320362),(7,4169428079252425007121),(8,139102583791803),(9,136352328269982),(11,72544035516884413176987680),(12,4665414777544866411527301457371158),(13,916145150349553533322818748471),(14,2292152473086532611699218925740046),(15,916145150349427393498710491191),(16,1085473625619038254),(17,118210050646062),(18,16644522142),(19,1139543211909562401),(20,1761313),(21,53199082463666751791022216),(23,1581239),(25,479173073694554327207190252340259489832987),(27,4169428061659701960721),(29,1504264404056006673),(30,5111761500860577536288913768243233),(37,87420906364974),(38,123699017801755),(39,8486511185786645037089),(40,10604372015),(41,1117019714067316767),(42,409866053360222225),(43,72544035688060235706458158),(44,10552406821934121271311),(46,1008924524702572689),(47,103371644061172647422779414),(48,1892438),(49,544997682218278945),(50,337598327185063642823944980567627525455902),(54,25840670990362),(56,977347647177023544),(57,60150082125198666234347086514051571752),(58,8892339555408321822753),(59,2515318406800869486183673919627296),(60,105563586494497),(62,16118694796295488297672461342904238086),(63,7896026206651471315096),(64,1523776),(65,827016490278295077665666449422),(66,67705454141011038229159986),(67,492788352769633818275577329617599933530150),(68,2454456317570696588201617155948575),(70,1116928445742768160),(71,1008908581716516922),(75,614085966194351989665848565818),(77,4169256920474808737806),(78,337599989490874137266487351415016740306976),(79,6368825186185023938097789209231366),(80,819742553691848737),(82,1035914781552861214),(83,11806479192865622130720),(84,3245579246855278549329374353940507),(86,123709487784086),(88,217807135325120452209749865525791324233766),(89,284760363588384048700964732959),(91,132502762143790),(92,846825948315481241548315213846),(96,26587785118437920630616887835947884591),(101,7140022271288687572194228020035616),(102,1824007880823758854),(103,1338203983169298061383935035075206598963167250),(105,199018181779467),(109,792357794553666578273781809182),(110,11806425149670160793647),(111,7261870236191087639692204715663382),(112,68010120971495980777218094),(115,217807135771417657619001586350408939790383),(116,428),(117,306285037984666950038339886691582979874846),(118,8486484122404553154610),(119,9298167925029865488417),(120,4868347812305061599175295669592096),(121,7505115550092805044656347187437598),(123,557138911809953617448402165791),(124,126456052170798),(125,626465667822527489095984676896),(126,48060040722948138442612769),(127,1288047087694594070),(128,1288047087694594062),(129,623987975351360512477048037431),(130,104584702257691367991140371),(131,139101174456479),(132,614088081851533394453029871662),(133,7084094721985477992480),(137,69823362131476081516896302),(139,123709756252314),(140,326702976920930000052992195498724435394584),(143,747734222024050808454564274203),(145,9187491977933412876321),(147,9335174021312192692257),(149,623994321178472430006385770526),(150,60150082125198666234369604512054181920),(151,69521499633977394108678177),(153,747790745615525802459376517167),(156,623991298347630755792403521568),(162,87421509443607),(164,716156463123382358),(165,41875103893079897819969062989690495009),(166,1013410532143874201),(167,106114751537198),(170,68007907087463362998001719),(173,1825632284031550256575039469240348),(174,886434588225590314021402632239),(176,87420771352592),(178,1499250),(179,222104838832168),(180,1013397337400287278),(181,4612194960923368546351),(190,1761394),(192,1414163272303001611),(193,8043483056850111832097),(194,9150666047630171045977),(195,1135012671697158205),(196,35738154893360),(197,102816485367922),(198,801707261776560184),(199,11342561326),(200,1892406),(201,132503433453614),(204,3579078195459876143119),(206,1630371791162007597),(207,1117024664418975800),(208,11806425149669825126432),(209,1072090833036800216650649886766),(211,139103322218524),(215,284757039042380109021027090464),(216,393699691508407320756967825441),(217,2305136713789156526455048811058514265880364059068893331488),(220,72844274430684240670031904),(223,5111451965976478121068174795612190),(224,58487999416263542282847056395359223837),(225,9150593984536695742522),(226,11437373169107428827143),(228,896298210482764532925247602694),(230,337599989369234129360412514405947936202784),(231,13577312604388730609711),(232,132501822644270),(233,1504317181419773966),(234,716156463458951214),(235,846825948758500339643409162262),(236,1013397337668722734),(237,9298276032309361516649),(243,91282754655765151248334862),(244,225331384349017657608155389958),(245,8265006123571105611809),(247,1396198901371297830),(249,106113409425454),(252,1711436585126035516),(253,1085494517749325870),(256,704545),(257,1080943079768596527),(259,869297544232173725),(260,56630956449806),(262,7708246677015855167253122675867701),(263,6936809416135599331503817682403334),(267,104580348519880932272455706),(268,1585335794821341216),(269,95117487751214),(270,132503030833198),(276,132503030603822),(278,1441187618913452064),(279,4126125166683064173642484422395012804478689324),(280,69521499588894111385903146),(281,105565600014367),(283,17594266599438),(288,76170812597398444479758378),(294,34155512103393492073529350),(295,9335061413179162886175),(296,34456525915544702910005266),(297,53332488683552),(299,1139534413333635187),(301,30790016974870),(310,68462706006797076615730131380839219232),(314,413),(316,4464621029226963460152),(317,66528238829624),(318,105560699969583),(319,432),(321,34759015656392788417978390),(328,1414163272303001645),(331,420),(339,76469022639588679740751904),(342,416),(347,487304290122605574295806762269036482232358),(352,424),(353,126456119107681),(355,6174761042),(360,17594266632214),(369,517970588104065111),(373,8486484144393913065499),(389,37478951172067865624117276),(395,8356649896469834682721456196288544),(396,68727060791356),(400,53332220182560),(405,1139531664151781490),(406,12765664862996902682643),(407,12322934004627232448526),(413,63228831383590),(414,63779392733266),(415,15435751495),(418,53332488618016),(419,123158188507169),(426,68725584355413),(444,556765093148053450253416337187591053279272),(446,563013181447528479),(451,199018181959757),(453,32989308665903),(459,183623811121166),(460,183623408467982),(464,1892466),(470,1117024664419754081),(471,105563317805113),(472,9335065932718890557473),(477,35738154827808),(480,83566574952471),(484,26391433527334),(488,34457669766817254566592539),(493,9150666047623862616096),(495,463901001410535438),(498,508963388580306958),(503,1932092624492707862),(505,1540278906820018198),(517,1008911880251703329),(523,72842245180744791612596256),(532,1085473625619013777),(533,183633072226318),(535,436899197472727065),(537,1558296054712582170),(538,1558295504352788506),(550,517946946456313882),(553,55500299455880870054624277959367401559),(559,594280740135354661853543161968),(566,123155771564063),(567,1288055334031802390),(569,1504258905356886023),(570,12618554794364931596310),(572,13651108585133172252722),(573,307045703955184262902547406880),(574,190221686366234),(575,13208413755560453529687),(576,1504258906229702670),(577,62129386676241),(581,2535598340524442603861469882146868),(583,31133418933302397962993670),(586,66527433523256),(587,292764765259038737),(590,463901001343385614),(591,1585320401255899168),(600,15101288605),(602,11806461178467112427545),(603,13208337187767973240879),(604,8080182864371138158606),(605,1139544861982556253),(616,1837521980388278297),(620,35737886392352),(624,91282385720947998554710030),(628,7248502826),(638,1139534415279685789),(640,517946396431958042),(645,17044376600593),(647,11806208973589243494429),(649,56630755123222),(651,56630956449872),(653,12987052816778924843040),(654,8486466127797655748697),(660,309521281765190434673444421680),(661,17044175241230),(668,102816552271987),(676,1761400),(677,2535598340524442603861469882122289),(678,37480832969660159670714408),(680,69520318889198002530304030),(683,1139513522277163123),(690,409863304178384925),(691,35738154893344),(692,1657386792527601681),(696,32438948847642),(707,32989308641306),(708,508942495779250208),(710,517970588171198478),(712,1013397337870090382),(718,13577312604387119996975),(719,4611978784842451386415),(722,409868250168680467),(731,4611951761045328355359),(732,4612194957624565162015),(733,623994323614014674710999457824),(735,777492238212775290627544203311),(738,36574175444400187866800160),(739,11806425149670160719904),(741,213856219643910),(745,213308745809960),(746,72542633564303475236790304),(748,224851335921670),(751,3481969),(752,68725583880218),(753,3547451),(757,102815008776220),(758,933974),(760,7464223873909382567510261274902572),(761,3186967),(763,886434588225968631786351575087),(764,3186971),(767,3318043),(769,886434588447329560670866243631),(770,990463861641951598581708652594),(772,3514655),(773,3547423),(774,3350817),(775,220455571390504),(777,517946396431999002),(786,335),(788,508942495175147551),(790,12987052816778589241376),(792,3547439),(795,134697892593714),(796,5111781310922340059822702851465271),(797,1008911880251736097),(801,47834259308566),(802,72542411658439035206238239),(803,11806461178467179749408),(805,3547447),(811,1035930176594788407),(815,13208332681418425950255),(819,11806479192865622130736),(821,614090802119094960401670209566),(822,3547457),(823,222656742391880),(827,563003285842886688),(829,224306009833544),(832,85216178167855),(834,3481935),(835,3514703),(838,10552357313124948500494),(841,6490995069910590485377454237941792),(843,614090802119094909275252056096),(844,3514711),(845,74962256289190363632361504),(846,1414163272303001647),(847,94909974701358819785981999),(848,213858165866511),(851,3514715),(852,1747449987975569497),(855,1824024375511933004),(859,911200040096121671220974059567),(862,72542633564357355064721440),(866,3449191),(867,3481959),(873,12618090917005437362198),(874,74960116079530312219459616),(875,792349332072929274772731658272),(888,1288114707726852110),(895,56630687907854),(897,1135043461714329808),(902,963870386419859479),(904,93696215650149293718151206),(905,62128917282904),(909,36573880323514957748928556),(924,14020088508101262057501),(958,1013430876934234265),(968,1396207697464320022),(979,62128917250080),(1009,886440030015632560117227855962),(1024,8486322015906839584791),(1037,12322934004627232448586),(1040,9150621011627119288416),(1050,68727060693040),(1053,9150598489787470192799),(1060,10551929459065653248025),(1064,11142297321521979711530),(1065,11806425149669892284448),(1069,9150287688076867641403),(1070,11812519982),(1073,1360119526280519694),(1074,1008911880251637793),(1076,1013397337400287374),(1077,11437526296992653131814),(1083,1135039062525976672),(1085,9664061455),(1088,3514721),(1110,1139534415279677597),(1111,1630371792168960091),(1114,3416445),(1115,9150593972441799458873),(1117,13577348635934461534225),(1118,102815008776282),(1135,8486340029205837258813),(1136,13208413754460270542886),(1149,3449203),(1154,8486484158686758821927),(1156,132500883095598),(1160,1918673076490464280582),(1163,1360119526213337102),(1170,139104597278781),(1174,136343804387383),(1175,136352327213111),(1176,9150593972440189042721),(1182,3416427),(1184,9150449851754554531870),(1189,100615985487896),(1192,1711436585461579836),(1194,1657393389933035568),(1197,1139534414742806685),(1199,1035933475129811008),(1201,106115020226720),(1202,17833685210871661313736710),(1207,16980386011),(1212,27506272503542194532073478),(1218,1630371792168960074),(1228,12618117938603604238358),(1231,11437373169657520209951),(1236,68727262289980),(1241,1013416031648391321),(1243,13577312604388260847663),(1244,3210111812980367835146),(1252,96718234826095207838384153),(1254,544971292731113504),(1269,105563585519647),(1272,1657393389933232225),(1276,9150666030035837517881),(1278,8486322008206566809616),(1285,199018182058061),(1286,198465338834984),(1289,139101174456474),(1293,96718677800186443045756969),(1294,562985691509030944),(1296,1288065229636452369),(1315,13651153627726985224245),(1317,1842034374364004401),(1318,13208413748962376736809),(1328,562985691509047338),(1335,1504264404458881038),(1340,824246703410585742),(1341,436884901674221593),(1345,11437373171306787553299),(1348,1747432393037717551),(1350,14698373279),(1351,12550840474),(1355,1013412731167154318),(1357,106114214731921),(1363,128108541165735),(1366,183624549400590),(1378,126447528566823),(1383,11437499272096421175334),(1385,139102919041178),(1386,139102919057565),(1388,8486511180284925698087),(1399,132504104607790),(1406,842268248410013742),(1408,1013397337601654926),(1411,1761334),(1413,37783396502000237560561704),(1415,4612194960923368480800),(1422,9298172442927036629148),(1435,1630362445313171503),(1438,136349643120727),(1439,4464621008333423632416),(1441,508942496047685664),(1443,1135044011469701289),(1448,1499222),(1452,1504255606821888014),(1453,215418191484335433024773636102),(1454,544997684231667760),(1459,100615985487958),(1461,1612351895497400358),(1468,11141234734),(1469,11811299343),(1478,9150598488137800089752),(1480,16106922065),(1482,1085481872090595501),(1487,2039922),(1497,1794141),(1500,28110587807869520008265734),(1519,11437499272096421175318),(1522,12765664862997775466522),(1526,1035930176594927674),(1527,123159933321309),(1530,12987070839973862924320),(1542,11437373169657520111647),(1545,869298093987979409),(1548,1819518574713471015),(1554,869297544030847121),(1557,1558330689396105290),(1564,2434168958625145284384547842457644),(1576,1837521980254511180),(1578,224307956056145),(1579,1751930493697449994),(1587,292766414593564689),(1591,6288294709540321106910483858055195),(1592,136189122091238943172161781766),(1593,16624648692778191305195530),(1599,1085491220019667089),(1600,4612194960923368357905),(1605,3408064),(1607,130872123647542003302268975),(1609,7261399777570449922909246547361830),(1612,1035927981665878062),(1617,11812323374),(1626,11142342363015744405542),(1630,139100771573917),(1631,1013416031648350353),(1634,1504242962169978911),(1639,13577366650331427512367),(1643,436899193714614286),(1644,9298239982621621100591),(1645,3506368),(1651,11142297323721472737327),(1658,113643491624268673533354039),(1660,1139540462795194525),(1661,111829881506892948957519927),(1662,138542827675707),(1666,1558298803491299357),(1669,13208386727914703872047),(1673,284742833684348257466149306374),(1674,10603585551),(1676,916145147618989501822013947920),(1677,916145150349301292709144051742),(1682,1080966172666880043),(1686,98967926177959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2ab4021c3ab1a31 0x346c07e802d0096 0x1a1c000800b0fc6 0x6c10086c501d2) (w 0x92414b88fb0052 0x10ac02180828093 0x10e07e802d0096 0x7c1248049024e)) (q (w 0x44b7845f0036 0x23ec0748687050e 0x8040148057052e 0x40c0a2401f802e) (w 0x18e4079804997be 0x9fc32582870016 0x1ebc14b88fb0f82 0x16e0008017003e))) (q (q (w 0x46c09081190fc1 0x5fc2618bb88107 0x12cc226895106ea 0x34c17c89850676) (w 0x14d4041878b014a 0x1b1413a870b0956 0x92410082ad127a 0x1f643ed829711f6)) (q (w 0xf9439e40838f82 0xce414d8529101a 0xb403d87db17be 0x40c07e81d9021a) (w 0x192c02d85730106 0x15c3e0811504fe 0x5c100801f0f5e 0x4643f940578002)))) (q (q (q (w 0x346c08d812106fa 0x410087c10296 0xa5c47d801f0492 0x10c00b80570f5e) (w 0x9243e0805708be 0x5c01482010f5e 0x3a434382870002 0x181200bc29711f6)) (q (w 0x1c488860f0496 0xa6c0f38cb5038e 0x5ec26084c50b8e 0x17dc3d687b90baa) (w 0xa1c00087b717da 0x9fc31882750cd2 0x5c14b88fb0d8a 0x339c2838b36800f))) (q (q (w 0x1f243e5895f0c06 0xccc567401f850e 0x9241c5817b19ce 0x33467c89048087) (w 0x17c40b3817909da 0x8142c481a1196a 0x10c40380f111be 0xe2c17882f305ea)) (q (w 0x92400f81bb0c26 0x19a41438001000e 0x192c31882750dc2 0x24f414b86c504fe) (w 0x1e2c98017055a 0x18c4000801f0f59 0x24f414b86c504fe 0xcf200fc017055a))))) (q (q (q (q (w 0xfac488853504d6 0x1314049808b196a 0x1ee400c817b0cbe 0xa1c3db8bed0bee) (w 0x23ec362827f0c62 0x6600f8017052e 0xa0c05a81451001 0x640dd86130086)) (q (w 0x18c414380070402 0x7c00b827f0c96 0x26141c881e6800f 0x1ee43df817b0cbe) (w 0x9fc31887b717da 0xab449e82970d8a 0x66003801f002e 0x9240dd80430481))) (q (q (w 0x7c003801900af 0x9fc318864b002e 0x12bc49681ae800f 0x660ea8732802f) (w 0x1c3d7855f002d 0x3ac3c4401f8102 0xd1a02dc7db00a6 0x16a041c01f0002)) (q (w 0x12bc0008083024e 0x96a052c01f000e 0x2ae1248145125a 0x1a9c28084e317c9) (w 0x23ec1008cfb01d2 0x2d405540af852e 0x157c055c7d5015e 0x29407e81eb12de)))) (q (q (q (w 0x20400380010f5e 0x402d40a5803e 0x20c00f8007095e 0x110c09184a280b7) (w 0x1f6c3f082f912a2 0x1ebc041808100b6 0x7c08a80a50002 0x1f0202dc2750e16)) (q (w 0x43d781eb01fa 0x18e402480aa8107 0x9fc32582870002 0x1ebc00f805b0102) (w 0x7e003855f014a 0x1f443b084690019 0x6ec30980bb0b7e 0x1f2c3bc82490b72))) (q (q (w 0x9fc2f180010f5a 0x14c335400d803e 0x412740498002 0x14c18b878080a7) (w 0x3413a84af040a 0x1c00f80490ae6 0x1e12029c08f050e 0x14e0008053049e)) (q (w 0x73c14d83051871 0x13bc4298b43199e 0x19a425787b90f7e 0x15cc00682750dc2) (w 0x16ec14380070092 0x16e000801f00a6 0x4ac05985b71025 0x14c02d808f8492)))))) (q (q (q (q (q (w 0x13f2029c00d003e 0x1d043ad841d02ae 0x2d0c4e482f70166 0x31ca02dc2750cd2) (w 0x31c06182f305ea 0x1e14309838b18de 0x1ebc124805b1a4a 0xa1c00380490c96)) (q (w 0x9fc318800d00a6 0x19143bb4049803e 0x124047800d003e 0x22da006c01f001a) (w 0x8144298b3f04da 0x9d43708669095e 0x126143869705ea 0x27340e6805d0405))) (q (q (w 0xbdc024876d1022 0x12625782870d2e 0x172c03786370b55 0x17c40bc801509da) (w 0x214c65a88630ba6 0x1b8433482050342 0x6ec13f863104ea 0xbd417982f10c26)) (q (w 0x1f6c59f82490716 0x7c00384af0102 0x15cc13640538f5e 0x1c25785bb0092) (w 0x9d4409800d0dc2 0x298466c838b05ea 0x20400082490376 0x1e00f87af00a6)))) (q (q (q (w 0x1d64233841d0ef9 0x3343fd80070c72 0x272465a816702f2 0xbd440981a110a6) (w 0xe2c34f8a6105e6 0x14c04081bb0c26 0x400687af0492 0x18c413a8669050e)) (q (w 0x1e00f827f0bc6 0xbcc17a808b18e1 0xe2c00a8283196a 0x18c443181bb0c26) (w 0x9fc3258249038a 0x1e12006c2050402 0x2d419b811f028a 0x3494309838b0506))) (q (q (w 0x2043d78249001a 0x1c00f827f0c62 0x3620e84a6800f 0x17c200ac007173d) (w 0x9d414d83050dc2 0x2cfc10285891686 0x1263c88b78803f 0x130403b405380f6)) (q (w 0x1de43c1878900b7 0x1f3c23d85ec811f 0x164c00087c90f8e 0x84c02d8734814b) (w 0x1c2f6405b939a 0x17144108076815f 0x114c5d980ca8167 0x2cc405880307b6))))) (q (q (q (q (w 0x23c05280af07c6 0x1ac400385930f5e 0x2c074868704ea 0x1c0be408f8002) (w 0xe141f0871a814b 0x146c3168cf504f6 0xbcc05287d3030a 0x27e44e686470396)) (q (w 0x201c3e587ff1022 0x19a43d78287011e 0x413a86fd0d62 0x2cfc1028132811f) (w 0x23c13f86310f82 0x1a6c3e540a58002 0x4143808f014a 0x44403d8998811f))) (q (q (w 0x1f1c3e7877903d6 0x454000800b0f92 0x250413c40a58402 0x8043c087831262) (w 0x192c1518048815f 0x3a434c80a504fe 0x4540f5811100f6 0x4143800b015e)) (q (w 0x1263ed808f0fbe 0x12ea052c0af0f09 0xbc44db871309da 0xa8c13d80dd0a76) (w 0x814118813307fe 0x1b8433482870f82 0x413f863104ea 0x1ebc02481bb0402)))) (q (q (q (w 0xcdc67340af811e 0x201c3e588110182 0x80402480a5015e 0x9fc318808f022a) (w 0x400587af050e 0x22e04586a08093 0xcdc34e823b0319 0x96a047c27f0bc6)) (q (w 0x22e4b285d30116 0x5400383a10091 0x29c0ed80768093 0x1a4c00386390006) (w 0x1ebc14382750cd2 0x13044f840778002 0x1f243e887c70f9e 0x19a4370869300ee))) (q (q (w 0x4024828704ea 0x44203bc0070742 0x45400081eb00a6 0x192c04086390ef6) (w 0x2c024828704fe 0x1f3a029c0770002 0x1dc0248001007a 0x8142cf880c807b)) (q (w 0x2042001c00304f2 0x1ebc001881301ce 0xe00082870c72 0xc3ff88210d6d) (w 0x45414380a5007a 0x9d437080770402 0x4005804900a6 0x1ffc0b588048007))))))) (q (q (q (q (q (q (w 0x1c1d08002807b 0x14e02487e08007 0x31441fe83f906f1 0x1dc5c8832080ef) (w 0xa7c10c817d0fa6 0x159c358870b0536 0xc2b9800704ea 0x2043d7805305f2)) (q (w 0x8f40ad40538fae 0x112441a83390a96 0x4a42778319091a 0x1f6c10082f9026a) (w 0x1e02052c7e100ef 0x267c109807b0032 0x8f4333825b010a 0x21dc402848b0536))) (q (q (w 0x19a432580a50ffe 0x66100827504fe 0xcd41798b5b04b5 0x104279809f12ca) (w 0x218c0b98179136e 0x6ec4098cd9196a 0x18c42f182750dc2 0x15cc00c820104fe)) (q (w 0x1c3d780490006 0x1dc02980010102 0x1ebc00185730102 0x6401e8053000e) (w 0xc2b9808100a6 0xe3d780070092 0x24bc3ef82590319 0x11ac456832b07ee)))) (q (q (q (w 0xc003800b0ef6 0x1b5200cc001050e 0xf6143805b10b6 0x38401e89f90d79) (w 0xe842c9896f0032 0x1ebc040800b0ef6 0x1c0018001050e 0xf61f780e88033)) (q (w 0x159a00cc0150031 0x4143863919fa 0x2e7c3d780810032 0x2cfc3ef4019800e) (w 0x6404080498fb6 0x540094019802a 0x145c39a40138002 0x4c428b876a802b))) (q (q (w 0x3e200ac201002a 0x1f5428b83ab02c2 0xe844b787db0fb2 0xc00382870026) (w 0x1252009c0190402 0x282c357867b0996 0x292c0b383e11616 0x2544257820b1352)) (q (w 0x36c50d82f9041a 0x1de43c2878b00ca 0xa1c00589410f12 0x322c45a893d0f5e) (w 0x9d437e86690002 0x1c32029c0190402 0x8f4251825b083a 0x26a4245844304de))))) (q (q (q (q (w 0x1f8417c84ef03f2 0x14c2b987db0f82 0xa1c0008c8b116a 0x45400187af000e) (w 0xe00980190052 0x15a40fa81611945 0x1b843f084ef0cce 0xc3d782750cd2)) (q (w 0x4c00082870c72 0x1c5cf87db0102 0xe8467387d88007 0x9fc31887af000e) (w 0xc04082050006 0xffc04a40038fb6 0x7d42e981b90be6 0x2c04689cd05ea))) (q (q (w 0x192c43580090002 0xc124825b04fe 0x14d40358027000f 0x1e0c2a084ab02ee) (w 0x250412d87810aa2 0x21ac14b88fb050e 0x1e24001827f0c96 0x92404080010016)) (q (w 0x8a442e40098f5e 0x21ac0b8801710ca 0x1e24001827f0c96 0x4e12480010016) (w 0x4ec53d8411082d 0xc04080130012 0xa1c4a087810f5e 0x26000800b0f12)))) (q (q (q (w 0x4e0b881f510b9 0x4b200cc86b139a 0x6440584ab045e 0x164c282808d05ea) (w 0x1b1413f864b0102 0xa5c47d82ad127a 0x6600187af0492 0x62013c1eb01f9)) (q (w 0x40138017802e 0x2600487af0102 0x5e3d780170101 0x9400b896f0155) (w 0x2604087af0012 0x148c1cd862d0fad 0x1ac40fa885d154e 0x1f4c1d08275139a))) (q (q (w 0xa1c001800902fa 0x4ba00bc7df0102 0xa1c00b877b0742 0x5e00480010016) (w 0x6607d850f0ec5 0x9d433480810546 0x1f7c3d78017004a 0x328c016842a80a7)) (q (w 0x9ec29d85a90a32 0x256c456839b07ee 0x3a4343896f08d6 0xec4252405b8006) (w 0x3840c180150736 0x16a00ac11512de 0x1dec1d080150546 0x14c000800b0012)))))) (q (q (q (q (q (w 0x263ef8081002e 0x1edc185817b0e21 0x50c05a810c802f 0x1ec0ef89fd0a02) (w 0xa1c00b8bdf159e 0x159c24b80250b26 0x7dc13f864b0546 0x20400489cd03fa)) (q (w 0x25c0dc401781c6 0x6ca029c7b50e52 0x3342b587d315aa 0x5e40ef81670a02) (w 0x12bc02982f3159e 0x125c0128505002e 0x1bf40008cdb1102 0x7d413f864b04ea))) (q (q (w 0x244e681fd03ee 0x20415180030ace 0x14e0e0875e802f 0x2f7c3098067000d) (w 0x101c206805305e6 0x5c36b81b90822 0x336c44082a30ace 0x192c13a86690002)) (q (w 0x7dc0fa800304fe 0x20400489cd03fa 0x1ca404b82a6800f 0xffc15340178f6a) (w 0x245c54186a080a7 0x1f4c0298ad91512 0x18c44e6828702fa 0x5c179827f0c96)))) (q (q (q (w 0x940048497000e 0xe8404082a30ace 0x1a8448b4017800e 0x1b5c02985ec80b7) (w 0x9d43348007002e 0x1e04082a30002 0x2a24123828900b5 0x9fc31883bb0716)) (q (w 0x1c3ef40178536 0x14e5f6815c800f 0xf2202dc2010362 0x24c128891103ee) (w 0x21ac149826b00d2 0x33d40bd827b0992 0xa8c3da87b70386 0x9fc32582750dfa))) (q (q (w 0xa8c047818880cb 0xffc06087fc80cf 0x19e100811500ce 0x1402081730115) (w 0xbd417988630792 0xa8c1008067066e 0x19e0dd827f0c62 0x1a619b8ce711bd)) (q (w 0x1b1402d806700c9 0x8040148025052e 0x2041518009000e 0x19e0d883a080cb) (w 0x20415180650f5e 0x1f7c0048007004a 0x9400c87ae800f 0x1c13a86690546))))) (q (q (q (q (w 0x1f6200cc7df0102 0x14ec2d682f10182 0x11ac45683f704f6 0x7bc05440658546) (w 0xe2c2c382eb02f6 0x243d7806500d2 0x4544b78201004a 0x18c404082a30032)) (q (w 0x19c003827f0c96 0x9400c87af0012 0x1e3ef80810546 0x2142004ca0d09a5) (w 0x34200cc1b503ee 0xa44117406580de 0x2b3c00984d880cf 0x19a009c27f0c96))) (q (q (w 0x9fc2f184ab00e6 0x924156893d0d8a 0x19e14f829711f6 0x15cc2c985050fb2) (w 0x2040098003000e 0x157c0038b9f0f5e 0x5ec0434013800e 0x1b143e4895f0376)) (q (w 0x1a614b82ad127a 0x9fc3258ac5159d 0x10a035c7af0026 0x10e13f864b0c62) (w 0x140668ad30fe5 0x237c0b388630792 0xe2c05a82f50666 0xa7c02181bb0ae2)))) (q (q (q (w 0x924034806b0536 0x9fc31885930002 0x1c5cf80130f5e 0x9a002c0070abe) (w 0x267c3bd808100b6 0x1b1413f864b0002 0x9240028201052e 0x19c02740138f5e)) (q (w 0x1f0419a838b004e 0x43d782490026 0x15cc2c980030a0a 0x2492009c005000e) (w 0x6c400a81a308d6 0x924076853b04fe 0xa5c47d801b0f5e 0x1c00081270052))) (q (q (w 0x14009896f0402 0x256c1cd842a804f 0x1a1c5bc8015005a 0x51414a817101d2) (w 0x9c19a844d016a 0x23ec00d87af0492 0x49c014896f052e 0x9fc32580130002)) (q (w 0x138200ac007000a 0x51414a801503c2 0xcd422682dd016a 0x1ebc12480270672) (w 0x192c2f188fb0036 0xa1c13f82970c62 0x1c00081270052 0x2e7c002801312de)))))))) (q (q (q (q (q (q (q (w 0x16003855f000e 0x1ebc3e08cfd0119 0x1f02003c0050002 0x19c406401380ae) (w 0x6e5a38c98802b 0x5600a8a1d03ea 0x19a4053812d035d 0x54156893d04ea)) (q (w 0x141414387af0102 0x1c2b980050006 0x136418182b6802b 0x1b1413a8669045a) (w 0xa7c6494027852e 0x5ec00c80270536 0x1eb45f687b70f7e 0x18c400185050002))) (q (q (w 0x1414b86c504fe 0x1c2b980150026 0x413f86310c96 0x17fc0684019800a) (w 0x56c19d844d1832 0x34c1ae82f9019e 0x1f0429e85430796 0x28c0ce85310a6a)) (q (w 0x102c255847901c6 0x20c077804f0c76 0x23ec00c82010002 0x14156893d052e) (w 0x1ebc00987af0492 0x413f86310c96 0x5543f04027800a 0x1ebc0408005004e)))) (q (q (q (w 0x1b4c0988064804f 0x17e43ec872d0cae 0xa7c0a281b70ba6 0x6040d180b50536) (w 0x1f8417c8a61089a 0x9c07a80fd0096 0x5410087af0492 0x1a6413f85e30102)) (q (w 0x14a00ac00501d2 0x80400a82970d8a 0x192c00a80130032 0x14000827f0c62) (w 0x5600287e08027 0x7d4001801b000d 0x540028287143a 0x29a00cc0810f5e))) (q (q (w 0x20400a82f9002e 0x9d433487af0032 0x4540bd80b0802b 0xcfc1cb40178402) (w 0x1c0c07c839b005a 0x8040748687050e 0x2e7c0018005002a 0x2e7c01240038026)) (q (w 0xce400b40138026 0x1f843ec859f05f2 0xc00980810f5e 0xe82001c005002a) (w 0xbe400182a30346 0x1413f87e10f5e 0xe82009c7df0102 0x2c15187af037e))))) (q (q (q (q (w 0x20400980070002 0x157c3ef80050006 0x8cc3bd40038006 0xc3cd40058002) (w 0x1c2b683ac800f 0x752009c0070ac6 0x4c3eb40158132 0x5e2b780068027)) (q (w 0x11fa00cc165000d 0x1f3c00dc2c10d8e 0x9e3e980010f92 0x1ef404e896f0f7d) (w 0x2062014c0130002 0x4e400d873b1902 0x4c013802912de 0xa6003856f0fa6))) (q (q (w 0x1ec3ec8b3d0a25 0x1f4c0148169002a 0x9400380130ade 0x1edc45d87288053) (w 0x16443b840438f7a 0x84c1f28c67005a 0x1f640b4801b0e76 0xb042ef81690086)) (q (w 0x75c28e805e8037 0x1ec04c80b906ba 0x5c3e980270036 0x4c01480e90d32) (w 0x5e3ed8025000e 0x5c00dc563000d 0x18a43bd40178032 0x5c00087c10fb6)))) (q (q (q (w 0x2d745cf87de8033 0x256c1fb839b05c6 0x2d0c17b8763115a 0x1f4c3f0896f0faa) (w 0x1f642b78205161e 0x643e087af0fb6 0x4c0008017000e 0x1672003c0030322)) (q (w 0x1e6a009c4ed0736 0x9fa002c003000a 0x26400a827d191e 0x1f6c3d78001022a) (w 0x1c001879b000a 0xebc2b6819e802b 0x8043ef8015167a 0x400380030f36))) (q (q (w 0xf942b687d8802b 0x4dc3a48a79005a 0x5e10081150e5a 0x5200cc0d7022d) (w 0x1f6c00280170ac6 0x43e080030f36 0x158c3ef4005800e 0xc3cd856d0586)) (q (w 0x57c00640078fae 0x212439687490772 0x9fc3e9860b1442 0x1f04005804d0ac2) (w 0x1c00287af0002 0x148c5bd81d28017 0xb04633868503ea 0x43e080190ec6)))))) (q (q (q (q (q (w 0x1f6400380050f5e 0x2c3bd856f0fa6 0x2c02006c0030f36 0xacc1d7802d1296) (w 0x1f541bb80550dfe 0x74426e872d001a 0x43e080050326 0x15bc3e9835d000e)) (q (w 0xc3cd800b0ef6 0x532002c7df0fb2 0x19a425a87490d02 0x643b1818704ea) (w 0x1ebc00087c112de 0x1e6c005877b000e 0x3600287df0006 0xb40a38a791719))) (q (q (w 0x159437f839b0ec6 0x1f540dd83770a2e 0x43e08005001a 0x1f4c3ec80070f5e) (w 0x1e6c005877b0ade 0x642000c01b0006 0xb4c000c0010006 0x14e4378877a8007)) (q (w 0x62c00040058002 0x2e1878000800f 0x2006c0d90001 0xc7c000401581aa) (w 0x6618a8000802f 0x200dc3110001 0x2a5c0004025917a 0xa65098000804f)))) (q (q (q (w 0x2021c2ed0001 0x3094000404d95fa 0x14e2f58000809f 0x202ac2e90001) (w 0x2a340004057997a 0x17e29c800080b7 0x2032c5570001 0x4400040678852)) (q (w 0x1a612b80008023 0x2035ca8f0001 0x42400040238046 0x1ce089800080df) (w 0x203bc2070001 0x840004081820e 0xe00181c88003 0x182c1d380330f4d))) (q (q (w 0x1a1c13a86b104fe 0xffc044402181d2 0x12ac23980028067 0x1784012400386ee) (w 0x1f62012c0b500a6 0x34b45bc405388ea 0x136035804d1946 0x1f4a005c00b1365)) (q (w 0x20e07486090d1a 0x2d9a042c1530001 0x5ba029c07b00a6 0x2e52032c06500d6) (w 0x12c10d406b843a 0x8fc14e828e8097 0x66c0da8008810f 0xfca004c3df093a))))) (q (q (q (q (w 0x344c298408981be 0x1274004853d149a 0xdac14b88fb148e 0x1b1c685817b0676) (w 0xe7c4dc40098582 0x1f6c5fa87d68117 0x1f6a046c7d50fc2 0x23e3ef879b0216)) (q (w 0x1f8200dc01b0085 0x54403f4025804a 0x1f5c23684b880ff 0x1b2049c441001a) (w 0x110405a877b0402 0x254048852a812b 0x25622080b50ef6 0xb44304805913d5))) (q (q (w 0x1f4c04880e90a56 0x342b6879b0ad6 0x1663bd8441016a 0xe9c3bd801d00c1) (w 0x1f543ed87d70322 0x16ba00ecd1500b2 0x5c3e084a50026 0x4e3b18029034e)) (q (w 0x2ab41aa808b1989 0x45400987e106ee 0x2d405e80c50192 0x14ac04186870bbe) (w 0x1f4c04880e90582 0x1dec3ed82870ad6 0x80404d40138faa 0x740098190802f)))) (q (q (q (w 0xf2009c0591a2a 0x26e40f482c707ba 0x3241d2839f06be 0xddc2958aad0732) (w 0x182408286870122 0x7607486a70d32 0x5c4606855f125d 0x328c5bc872d029e)) (q (w 0x192c00e802d0072 0x15ac3cd87d304fe 0x1643ea80130ada 0x29ba009c7db0ef6) (w 0x1d22014c3770c4a 0x1f044e48049083a 0xf63ed8011094e 0x2c54d801b02dd))) (q (q (w 0x13bc03f801f0f82 0x12bc01e87e1004a 0x9fc33683e3050e 0x1a1c01d872d02a2) (w 0x1f543ed806101d2 0x372005c01300b6 0x110c497847d01ca 0x1f043b18079083a)) (q (w 0x4402b84a7094a 0x12b200dc05b0faa 0x176435f813f065a 0x19bc05181bd0c1a) (w 0xd5405084e918aa 0x1f8401288af09de 0x1cb40a8800b0036 0xe6c1d2839f06be))))))) (q (q (q (q (q (q (w 0x24f455683990076 0xab434386a70cda 0x1841f180e904fe 0x1f6c14380290fae) (w 0x1f541bb80f5095e 0x1292005c01300b6 0x1f5c1cd872d02a2 0x110c5378aad0076)) (q (w 0xf1c07482c70d0e 0x2c1c3cd87d302ca 0x1f541bb87db0016 0x2fba005c01300b6) (w 0x6e1a2808d00ae 0x22043ed87d7074e 0x7e009805b01d2 0x43c05a8015042d))) (q (q (w 0x1a9c00f81150077 0x16c3ea837701d2 0xf6005802d0026 0x1f7c047806312f1) (w 0x445cf84510f82 0x1a9c5f284350866 0x43c07480b5004a 0x9c0a883e30ec6)) (q (w 0x1f6c143803d00c2 0x4c02d87d506ee 0x11c020887b005a 0x54400f40118016) (w 0x2f9405a810f022a 0x1f4c0b280e90d4e 0x21ec0088b070f36 0x1f541bb800b005a)))) (q (q (q (w 0xea005c01300b6 0x7c5378115005a 0x1f541bb87db0fae 0x16c07486a70d0e) (w 0x1cc1d040118026 0x8e200fc0230096 0x1f8404083a100d2 0x2dec0c781f512aa)) (q (w 0x1cb41d58aad005a 0x1a1c2ef8011003e 0x1f5400580e90582 0x2e3ed801300b6) (w 0x1f5c04980290fa9 0x6ac0b740118fb6 0x1dc4b183530056 0x8143e08163009e))) (q (q (w 0xdc1ef872d03ea 0xe6c25880f68027 0x18a41ae848113d6 0xbc0b287c1002e) (w 0x3a434380130f36 0x1f6c68a80510022 0x463bd800b0fb2 0x1f5c1d380930855)) (q (w 0x110c23683448027 0x1f5c2208437001a 0x1aa462b807c802f 0x127c01080ff0b4a) (w 0x145c10087a7068a 0x11400b87d506ee 0x1a1c4408013007e 0x1f5c1d380e90c12))))) (q (q (q (q (w 0x1dec00587d90fb6 0x1f040a78cbe8027 0xc6439c872d05e2 0x1d8c3f084430a16) (w 0x12c44b78437016a 0x2b41e040178882 0x8043e9823700f6 0xc0be401d803a)) (q (w 0x1dec10087d30b4a 0xab449e80e90d0e 0x934321400386ee 0xc048835d0a2e) (w 0x1f5400e803f008a 0x1dec15688b5002e 0x1f7c23f8b508007 0xc3cd81650ac6))) (q (q (w 0x4400982970d8a 0xe00587d90fb6 0x1f5c1d3805b0035 0x1f6c00180e91102) (w 0x44403d848e8023 0x804197802d008e 0x3a43438011022a 0x2c3ec87db0fae)) (q (w 0x46001805b0faa 0x6414c80711639 0x16c609835300ee 0xe3c5ae401382a6) (w 0x1cb400981f507be 0x130447087c10906 0x1f4c2b085490092 0x4400187db0402)))) (q (q (q (w 0x1f640bd82970d8a 0x14341ef40138016 0x1ec04440178902 0x54400b802d0222) (w 0x3c260872d0fbe 0x1f6c00984b706ba 0x1a6434380110006 0x1b1413f864b01d2)) (q (w 0x3e00587d9052e 0xe6c3968151094d 0x21ea009c48107ca 0xfdc009802d10d2) (w 0x1f4c0b2805305c6 0x1a640078b070f36 0x1f6c00880e90d0e 0x16c3ea800b0fb2))) (q (q (w 0x110c250400f8006 0x2d4289847d07ee 0x1cb40b481d900f6 0x206c1cd83ab0fae) (w 0xddc28b86870d4e 0x3c01187d301d2 0x1f64001805b0faa 0x1cb2001c7db0016)) (q (w 0x15bc02f400b9212 0x1f4c03680b502fa 0x11b4036400f8402 0x4622080b5001a) (w 0x1f041a380330741 0x2d643b1872d00ce 0x157c3ef83771a0a 0x1a1c68a87d70006)))))) (q (q (q (q (q (w 0x1f5400780e90d4e 0x1f62009c77b0022 0x4400987d50412 0x3e3bd8d15001e) (w 0x18242b7800502f9 0x163e9820101d2 0xc01680390015 0x3423681008017)) (q (w 0x1a32006c441016a 0x7cc3ec83470ada 0x335c3a486ff0ec6 0x343ea842f06ee) (w 0x2c00280e90c12 0x363bd87d7001e 0x27aa007cd150009 0x2d43cd806d005e))) (q (q (w 0x1dec22080950962 0x17a008cd15001a 0x2441d0846f016a 0x1bfc3ec856d0f36) (w 0x182400887d506ee 0x1dec68a800f01d2 0x3c0058004801f 0x44f540058ef6)) (q (w 0x12c405a8101022a 0x2d403240018882 0xe841be8be50fc2 0xe6c3ec81fb0ada) (w 0x1f541bb8aad0dfe 0x182434386a70002 0x3c005800501d2 0x6001877b001a)))) (q (q (q (w 0xb1c21983d104a5 0x1743ec8bef0b1a 0x1a9c10087d30ad6 0x1cb4556839d0746) (w 0xddc074868716b2 0x1f5c000805b0faa 0x2fbc02b87e0800b 0x16c3ea851b0cee)) (q (w 0xffc07488810002 0xf1c1d0400b8fae 0x1f7c005848d058e 0x1437f87d90abe) (w 0xddc0748687155a 0x1f5c000805b0faa 0x66405f85d8800b 0x1743a4876309a2))) (q (q (w 0x1f5410087d30292 0xb43eb800100b6 0x83c24482c6801b 0xd7428b83a312f2) (w 0x2c3ef855f0fb2 0x402d87d5093e 0x1f5c07488810d32 0x545f7847c8017)) (q (w 0x2c08a810f016a 0x21ec0208047001a 0x16c3ea8005005a 0x1607486a70002) (w 0x2427283870a99 0x2dac25580870992 0x1b1413f864b0a0a 0x2ab4156893d052e))))) (q (q (q (q (w 0xddc1cc83610a92 0x3a4343805b0faa 0x1f6424e81b502f6 0xc0008b070ad6) (w 0x20ec252400982fa 0xf1c16384430942 0x1bfc3ec855f0742 0x2ab41cd80090fa6)) (q (w 0x402d87d506ee 0x2600280e90d0e 0x31fc08784431855 0x24016887b02a2) (w 0xddc07486a7000a 0xc000805b0faa 0x2bbc03a800a800b 0x2d645bd80350062))) (q (q (w 0x16c3ea83770fae 0x3a434381d10e5a 0x400280230fa6 0x2d402140098006) (w 0xe840378be500d6 0xe6c3ec855f0ada 0x1f541bb8aad0dfe 0x3a4353868700b6)) (q (w 0x400280230fa6 0x2f94003400b8006 0xbc40268055016a 0x5bc3b181310776) (w 0x2dc0c7802703ea 0x1f04005802d16f6 0x3a43538009010a 0x744011872d0fa6)))) (q (w 0x16c3ea8377000a 0x30002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h67 h85 h95 h97 h101 h103 h105 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u117 := (R (R (R (R (R Z2752 u85 85) u101 101) u113 113) u119 119) u125 125)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4138,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1189,Z2230,Z3460⟩,⟨Z518,(R u82 Z1331 82),(R u63 (R u39 Z2399 39) 63),Z3682⟩,⟨(R Z748 u31 31),Z1512,(R (R (R Z2802 u102 102) u114 114) u117 117),Z3860⟩,⟨(R Z938 u17 17),(R u34 Z1910 34),(R Z3094 u59 59),Z3972⟩⟩,⟨⟨Z218,Z1214,(R Z2272 u106 106),Z3517⟩,⟨(R (R Z562 u67 67) u73 73),Z1400,(R (R Z2482 u111 111) u128 128),Z3735⟩,⟨Z783,Z1538,(R (R Z2909 u119 119) u128 128),Z3895⟩,⟨(R u82 Z998 82),(R u39 Z2015 39),Z3220,Z4041⟩⟩,⟨⟨(R u39 Z316 39),Z1241,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3572⟩,⟨Z628,Z1426,Z2652,Z3774⟩,⟨Z804,(R Z1631 u31 31),Z2969,Z3919⟩,⟨(R Z1044 u17 17),Z2067,(R u63 Z3270 63),(R u97 Z4066 97)⟩⟩,⟨⟨Z398,(R (R Z1287 u73 73) u81 81),Z2349,Z3598⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1471 u31 31) u61 61),(R u53 Z2710 53),Z3826⟩,⟨Z822,(R u39 Z1765 39),(R u127 (R u123 Z3050 123) 127),Z3946⟩,⟨Z1141,(R u34 Z2134 34),Z3337,(R u97 Z4102 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,Z2236,Z3465⟩,⟨Z525,Z1343,Z2446,Z3697⟩,⟨Z752,Z1519,Z2875,Z3868⟩,⟨Z961,(R u34 Z1922 34),(R u123 Z3105 123),Z3979⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1218,Z2281,Z3538⟩,⟨Z584,Z1406,(R Z2487 u128 128),Z3741⟩,⟨Z787,Z1542,Z2921,Z3902⟩,⟨(R u82 Z1009 82),(R u39 Z2020 39),(R (R Z3224 u125 125) u128 128),Z4048⟩⟩,⟨⟨(R u39 Z320 39),Z1248,Z2332,Z3578⟩,⟨Z633,Z1437,Z2656,Z3791⟩,⟨Z808,Z1649,Z2981,(R u97 Z3927 97)⟩,⟨(R u18 Z1083 18),Z2077,(R u63 Z3274 63),Z4073⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1296 18),Z2365,Z3614⟩,⟨Z701,(R (R (R Z1495 u85 85) u95 95) u125 125),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3831⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u127 (R u123 Z3057 123) 127),Z3952⟩,⟨(R (R Z1155 u31 31) u55 55),Z2179,Z3363,Z4120⟩⟩⟩,⟨⟨⟨⟨Z158,Z4163,Z158,Z158⟩,Z1200,Z2242,Z3489⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),Z2456,Z3716⟩,⟨(R (R Z775 u95 95) u111 111),Z1528,(R Z2881 u55 55),Z3876⟩,⟨Z970,(R u39 Z1971 39),(R Z3123 u128 128),Z4030⟩⟩,⟨⟨(R u39 Z304 39),Z1225,(R Z2299 u61 61),Z3543⟩,⟨Z616,Z1412,Z2597,Z3758⟩,⟨Z791,Z1606,(R (R Z2934 u59 59) u61 61),Z3908⟩,⟨Z1025,Z2027,(R Z3229 u128 128),Z4054⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R Z1260 u17 17),Z2338,Z3586⟩,⟨Z640,Z1444,(R Z2671 u50 50),Z3803⟩,⟨Z812,(R (R Z1656 u95 95) u128 128),Z2992,Z3934⟩,⟨(R u82 Z1113 82),(R Z2088 u33 33),Z3321,Z4078⟩⟩,⟨⟨(R u1 Z426 1),(R u18 Z1306 18),(R (R Z2381 u102 102) u106 106),Z3632⟩,⟨Z718,Z1500,(R u53 Z2756 53),Z3840⟩,⟨Z917,(R u34 Z1813 34),(R u123 Z3068 123),Z3959⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3417,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4167,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1210,Z2256,Z3496⟩,⟨Z544,Z1394,Z2472,Z3722⟩,⟨Z779,Z1533,Z2901,Z3883⟩,⟨(R u18 Z981 18),(R (R u39 Z1984 39) u55 55),(R Z3198 u61 61),Z4035⟩⟩,⟨⟨(R u39 Z309 39),Z1234,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3559⟩,⟨Z620,Z1418,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨Z795,Z1623,(R (R (R Z2963 u105 105) u113 113) u125 125),Z3915⟩,⟨Z1037,Z2057,(R u63 Z3266 63),Z4061⟩⟩,⟨⟨Z374,(R (R Z1282 u73 73) u81 81),Z2343,Z3593⟩,⟨Z654,Z1455,Z2691,Z3810⟩,⟨Z817,(R u39 Z1751 39),(R (R Z3016 u106 106) u114 114),Z3939⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3327,(R u97 Z4092 97)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u82 Z1323 82),(R u63 Z2392 63),Z3639⟩,⟨Z726,Z1504,Z2767,Z3849⟩,⟨Z934,(R u39 Z1867 39),Z3087,Z3966⟩,⟨Z1185,Z2224,Z3441,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4139,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,Z2231,Z3462⟩,⟨Z519,(R u82 Z1332 82),(R u63 Z2401 63),Z3683⟩,⟨(R Z749 u31 31),Z1513,(R (R (R Z2804 u102 102) u114 114) u117 117),Z3861⟩,⟨(R Z940 u17 17),(R u34 Z1911 34),(R Z3096 u59 59),Z3975⟩⟩,⟨⟨Z249,Z1215,(R (R Z2273 u100 100) u106 106),Z3521⟩,⟨Z565,Z1401,(R (R Z2484 u111 111) u128 128),Z3737⟩,⟨Z784,Z1539,(R (R Z2910 u119 119) u128 128),Z3896⟩,⟨(R u82 Z1000 82),(R u39 Z2016 39),Z3221,Z4044⟩⟩,⟨⟨Z317,Z1242,Z2329,Z3574⟩,⟨Z630,Z1427,Z2653,Z3786⟩,⟨Z805,Z1643,Z2972,Z3923⟩,⟨Z1076,Z2070,(R u63 Z3271 63),Z4068⟩⟩,⟨⟨Z400,Z1288,Z2354,Z3602⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),(R u53 Z2719 53),Z3828⟩,⟨Z823,Z1766,(R u127 (R u123 Z3051 123) 127),(R u97 Z3948 97)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3339,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,Z2239,Z3467⟩,⟨Z528,Z1344,Z2448,Z3703⟩,⟨(R Z772 u111 111),Z1525,Z2877,Z3873⟩,⟨(R (R Z964 u67 67) u81 81),(R u39 Z1959 39),(R u123 Z3106 123),Z3980⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1222,Z2283,Z3539⟩,⟨Z588,Z1407,(R u53 Z2499 53),Z3745⟩,⟨Z788,Z1545,Z2922,Z3903⟩,⟨(R u82 Z1010 82),(R u39 Z2021 39),(R (R Z3225 u125 125) u128 128),Z4049⟩⟩,⟨⟨Z334,Z1251,Z2333,Z3579⟩,⟨Z634,Z1438,Z2664,Z3794⟩,⟨Z809,(R Z1653 u95 95),(R Z2989 u50 50),Z3929⟩,⟨(R u18 Z1087 18),Z2080,Z3317,Z4075⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1297 18),Z2371,Z3615⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3833⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u127 (R u123 Z3061 123) 127),Z3955⟩,⟨(R (R Z1176 u85 85) u95 95),Z2185,Z3397,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4164,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1202,Z2243,Z3491⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),Z2458,Z3718⟩,⟨(R (R Z776 u95 95) u111 111),Z1529,(R Z2883 u55 55),Z3880⟩,⟨(R u18 Z971 18),(R (R u39 Z1979 39) u55 55),Z3177,Z4032⟩⟩,⟨⟨Z305,Z1226,(R Z2300 u61 61),Z3545⟩,⟨Z617,Z1413,(R (R Z2615 u55 55) u59 59),Z3759⟩,⟨Z792,Z1617,(R (R Z2935 u59 59) u61 61),Z3909⟩,⟨Z1026,Z2028,(R u63 Z3235 63),Z4055⟩⟩,⟨⟨Z353,Z1262,Z2339,Z3587⟩,⟨Z643,Z1447,(R Z2673 u50 50),Z3805⟩,⟨Z813,(R (R Z1657 u95 95) u128 128),Z2998,Z3936⟩,⟨(R u82 Z1114 82),(R Z2089 u33 33),Z3323,(R u97 Z4082 97)⟩⟩,⟨⟨Z469,Z1311,(R u63 Z2385 63),Z3633⟩,⟨Z723,Z1501,(R u53 Z2757 53),Z3842⟩,⟨Z922,(R u39 Z1854 39),Z3071,Z3960⟩,⟨(R (R (R Z1181 u85 85) u95 95) u119 119),(R Z2196 u59 59),Z3422,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1211,Z2259,Z3498⟩,⟨Z545,Z1395,Z2474,Z3724⟩,⟨Z780,Z1534,Z2904,Z3884⟩,⟨(R u18 Z983 18),Z2011,(R Z3199 u61 61),(R u97 Z4037 97)⟩⟩,⟨⟨(R u39 Z310 39),Z1235,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3560⟩,⟨Z621,Z1420,(R u123 Z2629 123),Z3764⟩,⟨Z796,(R Z1628 u31 31),Z2965,Z3916⟩,⟨(R u53 Z1038 53),(R (R (R Z2059 u100 100) u102 102) u103 103),(R u63 Z3267 63),Z4062⟩⟩,⟨⟨Z378,(R Z1283 u81 81),Z2344,Z3594⟩,⟨Z660,Z1464,(R (R Z2696 u100 100) u114 114),Z3813⟩,⟨Z819,(R u39 Z1752 39),(R (R Z3017 u106 106) u114 114),Z3940⟩,⟨(R Z1126 u85 85),(R u34 Z2126 34),Z3328,(R u97 Z4096 97)⟩⟩,⟨⟨Z512,(R u82 Z1325 82),(R u63 Z2394 63),Z3641⟩,⟨Z729,Z1507,Z2768,Z3854⟩,⟨Z935,(R u53 (R u39 Z1868 39) 53),Z3091,(R u97 Z3968 97)⟩,⟨Z1186,Z2226,Z3445,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1191,Z2233,Z3463⟩,⟨Z522,(R u82 Z1334 82),(R u63 (R u39 Z2402 39) 63),Z3684⟩,⟨(R Z750 u31 31),Z1515,Z2859,Z3864⟩,⟨Z948,(R u34 Z1916 34),(R u123 Z3099 123),Z3977⟩⟩,⟨⟨Z261,Z1216,(R (R Z2275 u100 100) u106 106),Z3524⟩,⟨Z573,Z1403,(R (R Z2485 u111 111) u128 128),Z3738⟩,⟨Z785,Z1540,(R Z2911 u128 128),Z3897⟩,⟨(R u82 Z1007 82),(R u39 Z2017 39),Z3222,Z4046⟩⟩,⟨⟨(R u39 Z318 39),Z1245,Z2330,Z3575⟩,⟨Z631,Z1432,Z2654,Z3787⟩,⟨Z806,Z1644,Z2977,Z3924⟩,⟨(R u18 Z1077 18),Z2074,(R u63 Z3272 63),Z4069⟩⟩,⟨⟨Z403,(R u18 Z1290 18),Z2358,Z3603⟩,⟨Z674,Z1479,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3829⟩,⟨Z825,(R Z1770 u33 33),(R u127 (R u123 Z3055 123) 127),Z3950⟩,⟨(R (R Z1153 u31 31) u55 55),Z2172,Z3341,Z4115⟩⟩⟩,⟨⟨⟨⟨Z113,Z4157,Z113,Z113⟩,Z1198,Z2240,Z3475⟩,⟨Z529,Z1355,Z2450,Z3704⟩,⟨(R (R Z773 u95 95) u111 111),Z1526,Z2878,Z3874⟩,⟨(R (R Z966 u67 67) u81 81),(R u39 Z1962 39),Z3111,Z4017⟩⟩,⟨⟨Z300,Z1223,Z2285,Z3540⟩,⟨Z590,Z1410,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3749⟩,⟨Z789,Z1546,Z2932,(R u97 Z3905 97)⟩,⟨(R u82 Z1011 82),Z2025,(R (R Z3226 u125 125) u128 128),Z4050⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1254,Z2335,Z3581⟩,⟨Z637,Z1439,Z2665,Z3799⟩,⟨Z810,(R (R Z1654 u95 95) u128 128),(R Z2990 u50 50),Z3930⟩,⟨(R u18 Z1089 18),Z2083,Z3318,Z4076⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R Z2377 u102 102) u106 106),Z3619⟩,⟨Z707,(R (R (R Z1497 u85 85) u95 95) u125 125),Z2753,Z3835⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R u127 (R u123 Z3062 123) 127),Z3957⟩,⟨(R (R (R Z1177 u85 85) u95 95) u119 119),(R Z2191 u59 59),Z3399,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1205,Z2247,Z3493⟩,⟨Z534,(R (R Z1367 u31 31) u59 59),Z2459,Z3719⟩,⟨Z777,Z1530,(R Z2884 u55 55),Z3881⟩,⟨(R u18 Z972 18),(R (R u39 Z1982 39) u55 55),Z3194,Z4033⟩⟩,⟨⟨(R u39 Z307 39),Z1228,(R Z2302 u61 61),Z3546⟩,⟨Z618,Z1414,(R (R Z2616 u55 55) u59 59),Z3760⟩,⟨Z793,Z1618,(R (R Z2938 u59 59) u61 61),Z3912⟩,⟨(R u53 Z1027 53),Z2030,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4056⟩⟩,⟨⟨Z362,Z1268,Z2341,Z3589⟩,⟨Z647,Z1452,Z2678,Z3806⟩,⟨Z815,(R u34 Z1719 34),Z3004,Z3937⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3324,(R u97 Z4084 97)⟩⟩,⟨⟨(R Z484 u2 2),(R u82 Z1316 82),(R u63 Z2388 63),Z3635⟩,⟨Z724,Z1502,(R u53 Z2761 53),Z3847⟩,⟨Z924,(R u53 (R u39 Z1855 39) 53),Z3085,Z3964⟩,⟨Z1182,(R (R (R Z2218 u99 99) u105 105) u111 111),Z3424,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1212,Z2268,Z3500⟩,⟨Z548,Z1398,Z2476,Z3726⟩,⟨Z781,Z1535,(R (R Z2906 u119 119) u128 128),Z3885⟩,⟨(R u18 Z985 18),(R u39 Z2013 39),(R Z3200 u61 61),Z4039⟩⟩,⟨⟨Z314,Z1236,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3561⟩,⟨Z622,Z1421,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3765⟩,⟨Z797,(R Z1629 u31 31),Z2966,Z3917⟩,⟨(R u53 Z1039 53),(R (R (R Z2060 u100 100) u102 102) u103 103),(R u63 Z3268 63),Z4063⟩⟩,⟨⟨Z382,(R (R Z1285 u73 73) u81 81),Z2345,Z3595⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1469 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3817⟩,⟨Z820,(R u39 Z1763 39),(R u127 (R u123 Z3045 123) 127),Z3944⟩,⟨Z1129,(R u34 Z2128 34),Z3333,(R u97 Z4098 97)⟩⟩,⟨⟨Z513,(R u82 Z1328 82),(R u63 (R u39 Z2396 39) 63),Z3644⟩,⟨Z735,Z1509,(R Z2779 u50 50),Z3858⟩,⟨Z936,(R u53 Z1872 53),(R Z3092 u59 59),Z3970⟩,⟨Z1187,Z2228,Z3446,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1192,Z2235,Z3464⟩,⟨Z524,Z1341,Z2435,Z3686⟩,⟨Z751,Z1516,Z2872,Z3866⟩,⟨Z950,(R u34 Z1917 34),(R u123 Z3101 123),Z3978⟩⟩,⟨⟨Z287,Z1217,Z2276,Z3536⟩,⟨Z574,Z1404,(R (R Z2486 u111 111) u128 128),Z3739⟩,⟨Z786,Z1541,Z2912,Z3901⟩,⟨(R u82 Z1008 82),(R u39 Z2019 39),Z3223,Z4047⟩⟩,⟨⟨(R u39 Z319 39),Z1247,Z2331,Z3577⟩,⟨Z632,Z1433,Z2655,Z3789⟩,⟨Z807,Z1646,Z2978,Z3925⟩,⟨(R u18 Z1081 18),Z2076,(R u63 Z3273 63),Z4070⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1293 18),Z2359,Z3613⟩,⟨Z681,(R (R Z1494 u85 85) u95 95),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3830⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),(R u127 (R u123 Z3056 123) 127),Z3951⟩,⟨(R (R Z1154 u31 31) u55 55),Z2174,Z3343,Z4118⟩⟩⟩,⟨⟨⟨⟨Z146,Z4162,Z146,Z146⟩,Z1199,Z2241,Z3488⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),Z2453,Z3706⟩,⟨(R (R Z774 u95 95) u111 111),Z1527,(R Z2880 u55 55),Z3875⟩,⟨(R (R Z967 u67 67) u81 81),(R u39 Z1965 39),Z3113,(R u97 Z4021 97)⟩⟩,⟨⟨Z302,Z1224,(R Z2297 u61 61),Z3542⟩,⟨Z612,Z1411,Z2594,Z3756⟩,⟨Z790,Z1551,(R (R Z2933 u59 59) u61 61),Z3907⟩,⟨(R u82 Z1012 82),Z2026,(R (R Z3227 u125 125) u128 128),(R u97 Z4052 97)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z1256 u17 17),Z2337,Z3582⟩,⟨Z638,Z1441,(R Z2670 u50 50),Z3800⟩,⟨Z811,(R (R Z1655 u95 95) u128 128),(R Z2991 u50 50),Z3931⟩,⟨(R u18 Z1094 18),(R Z2086 u33 33),Z3319,Z4077⟩⟩,⟨⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R Z2380 u102 102) u106 106),Z3620⟩,⟨Z716,(R (R (R Z1499 u85 85) u95 95) u125 125),(R u53 Z2755 53),Z3837⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R u127 (R u123 Z3063 123) 127),Z3958⟩,⟨(R (R (R Z1179 u85 85) u95 95) u119 119),(R Z2193 u59 59),Z3412,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4166,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1208,Z2255,Z3495⟩,⟨Z536,(R Z1388 u95 95),Z2460,Z3721⟩,⟨Z778,Z1532,Z2898,Z3882⟩,⟨(R u18 Z974 18),(R (R u39 Z1983 39) u55 55),Z3196,Z4034⟩⟩,⟨⟨Z308,Z1231,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3547⟩,⟨Z619,Z1415,(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨Z794,Z1620,(R u123 Z2942 123),Z3914⟩,⟨(R u53 Z1032 53),Z2031,(R u63 Z3265 63),Z4059⟩⟩,⟨⟨Z363,Z1274,Z2342,Z3591⟩,⟨Z648,Z1453,Z2680,Z3808⟩,⟨Z816,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3015 u106 106) u114 114),Z3938⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3325,(R u97 Z4086 97)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u82 Z1319 82),(R u63 (R u39 Z2390 39) 63),Z3637⟩,⟨Z725,Z1503,(R u53 Z2762 53),Z3848⟩,⟨Z926,(R u53 (R u39 Z1866 39) 53),Z3086,Z3965⟩,⟨Z1184,Z2223,Z3434,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1213,(R (R Z2271 u100 100) u106 106),Z3505⟩,⟨Z557,Z1399,Z2479,Z3733⟩,⟨Z782,Z1536,(R (R Z2907 u119 119) u128 128),Z3886⟩,⟨(R u82 Z997 82),(R u39 Z2014 39),(R Z3201 u61 61),Z4040⟩⟩,⟨⟨(R u39 Z315 39),Z1239,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3564⟩,⟨Z625,Z1425,Z2647,Z3773⟩,⟨Z799,(R Z1630 u31 31),Z2968,Z3918⟩,⟨(R u53 Z1043 53),Z2065,(R u63 Z3269 63),Z4064⟩⟩,⟨⟨Z385,(R (R Z1286 u73 73) u81 81),Z2348,Z3596⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1470 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3823⟩,⟨Z821,(R u39 Z1764 39),(R u127 (R u123 Z3049 123) 127),Z3945⟩,⟨Z1130,(R u34 Z2131 34),Z3335,(R u97 Z4100 97)⟩⟩,⟨⟨Z517,(R u82 Z1329 82),(R u63 Z2398 63),Z3680⟩,⟨(R Z747 u31 31),Z1510,Z2794,Z3859⟩,⟨Z937,(R u34 Z1906 34),(R Z3093 u59 59),Z3971⟩,⟨Z1188,Z2229,Z3447,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
