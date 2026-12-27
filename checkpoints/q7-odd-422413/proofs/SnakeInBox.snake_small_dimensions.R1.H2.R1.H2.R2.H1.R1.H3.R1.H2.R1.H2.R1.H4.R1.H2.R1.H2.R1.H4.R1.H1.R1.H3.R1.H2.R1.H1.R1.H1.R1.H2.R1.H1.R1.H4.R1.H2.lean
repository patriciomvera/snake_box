import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2082519 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360112928808026126) (lf 990912328639266970) (lf 3416479)) (node (lf 43431850270727) (lf 1414163272302936090) (lf 1941709) (lf 827422)) (node (lf 10330320810210796666888) (lf 14027399367) (lf 3187075) (lf 14362001475)) (node (lf 53330676293663) (lf 133605361361107) (lf 3440961) (lf 53330676293663))) (node (node (lf 11208302727) (lf 62125695639569) (lf 139103053766813) (lf 9664462864)) (node (lf 44531361898509) (lf 68723839311925) (lf 7852679251) (lf 16912449571)) (node (lf 50029725442067) (lf 14698504331) (lf 3244301) (lf 14362083414)) (node (lf 105563922038928) (lf 14295916693) (lf 3244363) (lf 105563922038928))) (node (node (lf 110511187435657) (lf 63225878437907) (lf 893029) (lf 10201333784)) (node (lf 5570453523) (lf 175926222913568) (lf 139104933028053) (lf 12214362166)) (node (lf 981870491076804746) (lf 15906611405) (lf 3408159) (lf 16912449632)) (node (lf 2751782921) (lf 972895731106496662) (lf 3473755) (lf 2751782921))) (node (node (lf 11476787339) (lf 12282388647) (lf 136905372803273) (lf 10469769244)) (node (lf 30238650343447) (lf 14228750536) (lf 136905641238745) (lf 12483076154)) (node (lf 8117414157133615890572) (lf 62128917192781) (lf 3457327) (lf 8117414157133615890572)) (node (lf 1450155) (lf 136903762043033) (lf 3285391) (lf 1450155)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 68725987057755) (lf 83572547584016)) (node (lf 25840603750411) (lf 103366643826858) (lf 1974385) (lf 16912449566)) (node (lf 10268893333) (lf 14564335817) (lf 3293443) (lf 16241279043)) (node (lf 53328528777233) (lf 981902380739747986) (lf 3547567) (lf 53328528777233))) (node (node (lf 13355835527) (lf 11879702673) (lf 995415378645057692) (lf 136349106503696)) (node (lf 82209907356971112272592904) (lf 106115557187741) (lf 133605898215603) (lf 11677491246)) (node (lf 50029859659795) (lf 6241755211) (lf 3522833) (lf 136353804124246)) (node (lf 434217) (lf 14832803989) (lf 3457359) (lf 434217))) (node (node (lf 1006739467) (lf 133603213598867) (lf 15571108038) (lf 136349643374616)) (node (lf 14161207443) (lf 581699) (lf 138555110105300) (lf 12214599734)) (node (lf 51131384569883) (lf 1504246261309063238) (lf 3522847) (lf 16912449637)) (node (lf 1342097980609806346) (lf 66526963769431) (lf 3318163) (lf 1342097980609806346))) (node (node (lf 13624500363) (lf 12953510041) (lf 15839543498) (lf 136349911810076)) (node (lf 47830836371475) (lf 14430052551) (lf 2072701) (lf 138550948364346)) (node (lf 1288047087694561294) (lf 62128917192721) (lf 3359031) (lf 1288047087694561294)) (node (lf 1548465) (lf 51133398212635) (lf 3482023) (lf 1548465)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 53332555767837) (lf 95667175669776)) (node (lf 43432789794823) (lf 1548349) (lf 1657386792259289136) (lf 12885426211)) (node (lf 14563942553) (lf 15638012041) (lf 3482023) (lf 14630469710)) (node (lf 53330676293649) (lf 5704933397) (lf 3260741) (lf 53330676293649))) (node (node (lf 22541129293831) (lf 12953460881) (lf 1786070) (lf 10200834072)) (node (lf 7674566190327676371080) (lf 12953559197) (lf 133605831098546) (lf 11677728814)) (node (lf 85232590957988797898440714) (lf 6241755149) (lf 3277079) (lf 131956025983066)) (node (lf 1368103) (lf 5973401671) (lf 3162451) (lf 1368103))) (node (node (lf 5033287691) (lf 7852171315) (lf 1908841) (lf 95667980976156)) (node (lf 10182981059645284720658) (lf 827465) (lf 942167) (lf 136351656640566)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3326245) (lf 136355683172466)) (node (lf 1433771) (lf 53332287332377) (lf 3473761) (lf 1433771))) (node (node (lf 9731940491) (lf 12886392984) (lf 1941613) (lf 12214255646)) (node (lf 84023517546404981246148614) (lf 1646665) (lf 1711436585126035516) (lf 119859653066816)) (node (lf 18144022470673) (lf 131955422757064) (lf 3391803) (lf 18144022470673)) (node (lf 1941693) (lf 1558296054712582170) (lf 3252619) (lf 1941693)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 105181121517887267174711324) (lf 9664225296)) (node (lf 96216999387271) (lf 33539064504349) (lf 132506990543024) (lf 786467)) (node (lf 17044376608779) (lf 12175202411205714526218) (lf 3178761) (lf 16241279054)) (node (lf 106113677861009) (lf 7852433429) (lf 3211591) (lf 106113677861009))) (node (node (lf 40133852274697) (lf 1466419) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 7674638256168252833928) (lf 1581121) (lf 112434528969722038816768052) (lf 136351119769646)) (node (lf 120407060603019) (lf 13758980237) (lf 3391773) (lf 827488)) (node (lf 11745419399) (lf 119311441748167) (lf 3211609) (lf 11745419399))) (node (node (lf 9597722763) (lf 1499191) (lf 13282196222757233557544) (lf 10469531676)) (node (lf 116558434312338) (lf 11953940565911115726914) (lf 2039929) (lf 12482887738)) (node (lf 6936696433977169445004) (lf 44535523123217) (lf 3244331) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 103972048106303450790821912) (lf 3211625) (lf 102816082649227))) (node (node (lf 13758603405) (lf 1531963) (lf 16175177933) (lf 639006)) (node (lf 118209782145171) (lf 4899528713) (lf 139104597409980) (lf 133053792796736)) (node (lf 35736342749209) (lf 63228026183699) (lf 3326269) (lf 35736342749209)) (node (lf 26941189349391) (lf 14832853147) (lf 3187075) (lf 26941189349391))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524477583) (lf 1810525) (lf 3506557)) (node (lf 25840603766799) (lf 1414162721943142426) (lf 139104396091597) (lf 16107044894)) (node (lf 10330573015638421454868) (lf 14564270279) (lf 3195139) (lf 14630469699)) (node (lf 35736342732825) (lf 133605361377491) (lf 3473729) (lf 35736342732825))) (node (node (lf 13355786375) (lf 62126769446929) (lf 139103053717661) (lf 9664503824)) (node (lf 26940249612303) (lf 68723839311901) (lf 7718199347) (lf 100067235512366)) (node (lf 32437539397643) (lf 119860459298954) (lf 3326221) (lf 14362124374)) (node (lf 319523) (lf 14832836821) (lf 3293515) (lf 319523))) (node (node (lf 109960827576454) (lf 102816619585683) (lf 958565) (lf 10201374744)) (node (lf 10403094675) (lf 12953559217) (lf 138555110105330) (lf 12214452278)) (node (lf 981886983751221386) (lf 14832738445) (lf 3440927) (lf 16107044965)) (node (lf 3288670217) (lf 1777753) (lf 3490139) (lf 3288670217))) (node (node (lf 13624270987) (lf 12282388631) (lf 136355549880520) (lf 10469810204)) (node (lf 47830836387863) (lf 1630279) (lf 16712114409) (lf 131953878499386)) (node (lf 17044242358287) (lf 53331750395921) (lf 3506479) (lf 17044242358287)) (node (lf 1548459) (lf 136903762026649) (lf 3375473) (lf 1548459)))) (node (node (node (lf 9799024774) (lf 96768768688270) (lf 53332555816989) (lf 85771570872336)) (node (lf 43432789794827) (lf 103366643826842) (lf 1657386792527921232) (lf 11677319203)) (node (lf 10805780629) (lf 15638077641) (lf 3326211) (lf 16643981379)) (node (lf 53330676293661) (lf 1089990970819895442) (lf 3178821) (lf 53330676293661))) (node (node (lf 13355901063) (lf 16174686383) (lf 1135028616763703452) (lf 138548129792016)) (node (lf 82209907429036952849072140) (lf 12685107357) (lf 134156727894226) (lf 11677581358)) (node (lf 32437673615371) (lf 7315529805) (lf 3178773) (lf 138552827412566)) (node (lf 827433) (lf 16443416725) (lf 3490127) (lf 827433))) (node (node (lf 5033271307) (lf 102266796662930) (lf 15571108006) (lf 138548666662936)) (node (lf 12013756563) (lf 614467) (lf 991347) (lf 12214640694)) (node (lf 51131384569869) (lf 1504246261309063182) (lf 3178789) (lf 133057014022256)) (node (lf 1342104577679573002) (lf 53332287348761) (lf 3375457) (lf 1342104577679573002))) (node (node (lf 7453250302387237781643) (lf 16711688375) (lf 15839543466) (lf 138548935098396)) (node (lf 30238650327047) (lf 13490512007) (lf 1711436585663037532) (lf 12885450816)) (node (lf 1288046537603203086) (lf 101553901283135817486237712) (lf 3424567) (lf 1288046537603203086)) (node (lf 1450125) (lf 50033349713947) (lf 3506545) (lf 1450125)))) (node (node (node (lf 4764803079) (lf 35737416622121) (lf 68725987057741) (lf 100065222246416)) (node (lf 43433863536647) (lf 35738222026805) (lf 132507057856721) (lf 639011)) (node (lf 7969714099905612644488) (lf 1663051) (lf 3514795) (lf 786510)) (node (lf 88521223381137) (lf 6241853525) (lf 3293509) (lf 88521223381137))) (node (node (lf 22541666164743) (lf 16174817457) (lf 53332555800657) (lf 95667712540696)) (node (lf 7674638247921714299016) (lf 16980123837) (lf 2007157) (lf 11677769774)) (node (lf 102814874558611) (lf 14027432139) (lf 3424537) (lf 133055537627226)) (node (lf 10846928731713944436742) (lf 48934106488855) (lf 3277139) (lf 10846928731713944436742))) (node (node (lf 2885902347) (lf 4094074901) (lf 66528037642281) (lf 100066027552796)) (node (lf 10182981059645553156114) (lf 696397) (lf 942135) (lf 138550679928886)) (node (lf 85837127663781805736280076) (lf 53331750412365) (lf 3162407) (lf 138554706460786)) (node (lf 12550758539) (lf 66526963769417) (lf 3490145) (lf 12550758539))) (node (node (lf 10537246859) (lf 16644571318) (lf 1639371844329701452) (lf 12482723870)) (node (lf 118207768879251) (lf 5436416071) (lf 139104664527069) (lf 12885688384)) (node (lf 35736342749213) (lf 114912656949392) (lf 3473723) (lf 35736342749213)) (node (lf 1941645) (lf 1558295504352788506) (lf 3342711) (lf 1941645)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 139103053766869) (lf 9664315408)) (node (lf 79174434898054) (lf 68723570860085) (lf 132506722107568) (lf 16107044899)) (node (lf 32437673631771) (lf 12175256454401242972170) (lf 3211529) (lf 16643981390)) (node (lf 88521156264080) (lf 14564368595) (lf 3342663) (lf 88521156264080))) (node (node (lf 9740205152083120300038) (lf 32439284441139) (lf 1585320401054597152) (lf 10201186328)) (node (lf 1543675923) (lf 175926223011888) (lf 139104933028083) (lf 138550143057966)) (node (lf 120409073885339) (lf 14832771277) (lf 3490077) (lf 16107044960)) (node (lf 12282290311) (lf 14564384967) (lf 3277145) (lf 12282290311))) (node (node (lf 10403029131) (lf 3691405335) (lf 16712081641) (lf 10469621788)) (node (lf 1237015) (lf 1679561) (lf 8121131097) (lf 117660227125306)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 3309867) (lf 8117288054694580748428)) (node (lf 12550791339) (lf 136903762043093) (lf 3309929) (lf 12550791339))) (node (node (lf 1171471) (lf 33539064422427) (lf 1974509) (lf 14362001438)) (node (lf 118209782145159) (lf 5973352521) (lf 139104597278908) (lf 136352327729216)) (node (lf 53328528793625) (lf 102158438002440724053245970) (lf 3350935) (lf 53328528793625)) (node (lf 1360113478899417126) (lf 14698569931) (lf 3219847) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 53332555817045) (lf 3539325)) (node (lf 43432789811215) (lf 103916399648923) (lf 16980517101) (lf 16241279006)) (node (lf 10330573015638421454856) (lf 15638012103) (lf 3227907) (lf 786499)) (node (lf 53328528777241) (lf 133605092909203) (lf 3506497) (lf 53328528777241))) (node (node (lf 10134610055) (lf 11216124826914795094032) (lf 139103053652125) (lf 131951059927056)) (node (lf 44532435656719) (lf 11658900734477227950108) (lf 134706483716307) (lf 102266258800686)) (node (lf 50031738724379) (lf 1679437) (lf 3457297) (lf 131955757547606)) (node (lf 352291) (lf 16443449557) (lf 3359055) (lf 352291))) (node (node (lf 109961364447366) (lf 133603213631667) (lf 15638225095) (lf 131951596797976)) (node (lf 12013707411) (lf 12953460897) (lf 136355885498580) (lf 117659958689846)) (node (lf 1286173) (lf 8707854109071898132620) (lf 3473695) (lf 16241279077)) (node (lf 1400875) (lf 53332287348821) (lf 3539291) (lf 1400875))) (node (node (lf 11476885643) (lf 12282290327) (lf 15906660555) (lf 131951865233436)) (node (lf 47832447000599) (lf 43435608825863) (lf 16712016089) (lf 133053390143546)) (node (lf 1288047087694594070) (lf 62128917192777) (lf 3522863) (lf 1288047087694594070)) (node (lf 1400973) (lf 136903761928345) (lf 3408241) (lf 1400973)))) (node (node (node (lf 1105927) (lf 96768768655502) (lf 68725718605853) (lf 9663922192)) (node (lf 43433863536651) (lf 103366643761306) (lf 1657386792527921200) (lf 12214255651)) (node (lf 10268876937) (lf 14027399305) (lf 3350935) (lf 16912449603)) (node (lf 53328528744465) (lf 1744981) (lf 3195205) (lf 53328528744465))) (node (node (lf 13356032135) (lf 106114751783057) (lf 1135028616763637916) (lf 85772107743256)) (node (lf 82209907429036952849072136) (lf 16980091067) (lf 134156727894194) (lf 117659421818926)) (node (lf 50029859659787) (lf 5436448781) (lf 3326229) (lf 14630518874)) (node (lf 827445) (lf 9003002018649834406036) (lf 3539279) (lf 827445))) (node (node (lf 1812062219) (lf 133053122240658) (lf 15570878630) (lf 10469228572)) (node (lf 14161436819) (lf 680003) (lf 991319) (lf 131953610063926)) (node (lf 85835946946058649289785356) (lf 1504246261309030414) (lf 3227941) (lf 136355548954736)) (node (lf 12550791339) (lf 66526426882073) (lf 3408225) (lf 12550791339))) (node (node (lf 1207006482650996746) (lf 16711606425) (lf 15839346858) (lf 286750)) (node (lf 47830836371463) (lf 14430036103) (lf 1711436585663037500) (lf 12885540928)) (node (lf 1318945) (lf 132505178579089) (lf 3506487) (lf 1318945)) (node (lf 1941681) (lf 1558296054712647754) (lf 3539313) (lf 1941681)))) (node (node (node (lf 1543626759) (lf 62125695688745) (lf 53332555702301) (lf 102264245534736)) (node (lf 43433863667727) (lf 35738222026781) (lf 132506990739664) (lf 14362001443)) (node (lf 1269787) (lf 50033081294923) (lf 3547567) (lf 827470)) (node (lf 106113677893785) (lf 7852466261) (lf 3342661) (lf 106113677893785))) (node (node (lf 40133852209159) (lf 16174686353) (lf 1585320401323098192) (lf 100065759117336)) (node (lf 7674638256168252850316) (lf 139101174472861) (lf 68727597867093) (lf 131953073193006)) (node (lf 120407060603027) (lf 14832738507) (lf 3522841) (lf 136354072559706)) (node (lf 100617059360903) (lf 5973401623) (lf 3342675) (lf 100617059360903))) (node (node (lf 5033385995) (lf 7852236853) (lf 62129453998121) (lf 102265050841116)) (node (lf 86321931657363) (lf 827469) (lf 712759) (lf 105565599039546)) (node (lf 121506840682651) (lf 44535523155985) (lf 3211559) (lf 138555109113976)) (node (lf 1532075) (lf 53332287234073) (lf 3514795) (lf 1532075))) (node (node (lf 13758472331) (lf 16644489368) (lf 1639378441399468108) (lf 12885426206)) (node (lf 118207768879239) (lf 5973286983) (lf 139104664395965) (lf 12885729344)) (node (lf 53328528793629) (lf 1728595) (lf 3506491) (lf 53328528793629)) (node (lf 1062952877965000844) (lf 14832853203) (lf 3424633) (lf 1062952877965000844)))) (node (node (node (lf 4765048839) (lf 35737416572945) (lf 121510733455517) (lf 117657408552976)) (node (lf 95667109314694) (lf 68723570860061) (lf 1085497268139327664) (lf 16241279011)) (node (lf 50029859676187) (lf 14698520779) (lf 3227913) (lf 16912449614)) (node (lf 105563922071704) (lf 14832804051) (lf 3424585) (lf 105563922071704))) (node (node (lf 9740205152083657170950) (lf 63225878454323) (lf 1990883) (lf 117657945423896)) (node (lf 1812111379) (lf 175926223011872) (lf 136905641320661) (lf 102266795671606)) (node (lf 120409073868947) (lf 15906513101) (lf 3522845) (lf 16241279072)) (node (lf 100067236438150) (lf 14430134471) (lf 3359067) (lf 100067236438150))) (node (node (lf 13624254603) (lf 3691307031) (lf 16175145161) (lf 117658213859356)) (node (lf 17044108140563) (lf 1745097) (lf 8121032793) (lf 119859250413626)) (node (lf 8117414157133615939724) (lf 53331750412305) (lf 3326251) (lf 8117414157133615939724)) (node (lf 11745452171) (lf 119311441764505) (lf 3244397) (lf 11745452171))) (node (node (lf 17043571204107) (lf 1414163272303001642) (lf 16980484301) (lf 14630469662)) (node (lf 1253401) (lf 5973286921) (lf 139104060407996) (lf 138551351017536)) (node (lf 35736342749201) (lf 120410953392339) (lf 3375425) (lf 35736342749201)) (node (lf 1360113478899417102) (lf 14698569883) (lf 3375485) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 53332555817037) (lf 3383707)) (node (lf 43433863553039) (lf 846779546229620890) (lf 16175177933) (lf 16643981342)) (node (lf 10330573015638421438472) (lf 13490512009) (lf 3260675) (lf 16107044931)) (node (lf 35736342732817) (lf 133605361344659) (lf 3522881) (lf 35736342732817))) (node (node (lf 11208351879) (lf 12953460911) (lf 1135028616763703500) (lf 133050571571216)) (node (lf 44533509398541) (lf 12953559227) (lf 134706483716275) (lf 105564793733166)) (node (lf 32437673615379) (lf 5436448843) (lf 3490065) (lf 133055269191766)) (node (lf 434211) (lf 16443482325) (lf 3408207) (lf 434211))) (node (node (lf 1138699) (lf 133602945163411) (lf 15235342503) (lf 133051108442136)) (node (lf 10403111059) (lf 106115489988768) (lf 138554908754132) (lf 119858981978166)) (node (lf 51129237069837) (lf 44535523139599) (lf 3490079) (lf 16643981413)) (node (lf 32438747488267) (lf 53332287348809) (lf 3244381) (lf 32438747488267))) (node (node (lf 13624369291) (lf 100617260679318) (lf 15906463915) (lf 133051376877596)) (node (lf 30238650327059) (lf 12027664485213765386246) (lf 136905574121688) (lf 136351925076026)) (node (lf 1288047087694594062) (lf 53331750363153) (lf 3326257) (lf 1288047087694594062)) (node (lf 1941675) (lf 1794139) (lf 3457393) (lf 1941675)))) (node (node (node (lf 1006706695) (lf 96218677297294) (lf 68725987057749) (lf 9663963152)) (node (lf 25840603750407) (lf 102816283967642) (lf 1657386792527724592) (lf 12482723875)) (node (lf 10805780617) (lf 15638143177) (lf 3449251) (lf 14362001486)) (node (lf 53330676293657) (lf 5973385299) (lf 3227973) (lf 53330676293657))) (node (node (lf 13745036271623) (lf 132503030849681) (lf 1794263) (lf 10200793112)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 134156727763122) (lf 119858445107246)) (node (lf 50031738740763) (lf 7315628109) (lf 3211543) (lf 14630559834)) (node (lf 1315106070263562274) (lf 1761367) (lf 3211601) (lf 1315106070263562274))) (node (node (lf 2885804043) (lf 133053390676114) (lf 15168225446) (lf 10469269532)) (node (lf 46731190542357) (lf 630857) (lf 991287) (lf 133053121708086)) (node (lf 85837127537679366701088780) (lf 1504245711217672206) (lf 3309861) (lf 138554572243056)) (node (lf 11745452171) (lf 66526963769429) (lf 3440993) (lf 11745452171))) (node (node (lf 1207006483456303114) (lf 16711688345) (lf 15168258218) (lf 11677319198)) (node (lf 47832447049751) (lf 117661167575174) (lf 1711436585662906428) (lf 117660629778496)) (node (lf 18144022470681) (lf 132505178546321) (lf 3359035) (lf 18144022470681)) (node (lf 1548429) (lf 1558296054712647706) (lf 3309941) (lf 1548429)))) (node (node (node (lf 4764852231) (lf 35737416622097) (lf 68725987057693) (lf 105562780467216)) (node (lf 96216999387275) (lf 68723839311931) (lf 132506990739632) (lf 14630469667)) (node (lf 17044376608787) (lf 50033081278475) (lf 3383707) (lf 16107044942)) (node (lf 106113677893777) (lf 5973385237) (lf 3162439) (lf 106113677893777))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 1585320401323098144) (lf 102264782405656)) (node (lf 7674638256168252850312) (lf 16980091037) (lf 68727597867061) (lf 133052584837166)) (node (lf 102814874558603) (lf 15906480331) (lf 3244315) (lf 138553095848026)) (node (lf 12282355879) (lf 5839052823) (lf 3178841) (lf 12282355879))) (node (node (lf 5033517067) (lf 7852171285) (lf 13282160193960214593576) (lf 105563585773596)) (node (lf 117108525703317) (lf 827477) (lf 1684412238985347126) (lf 12482797626)) (node (lf 121508719763613) (lf 53331750412361) (lf 3162411) (lf 121508719763613)) (node (lf 1400971) (lf 66526963769369) (lf 3539297) (lf 1400971))) (node (node (lf 10537279629) (lf 16644571288) (lf 16980517101) (lf 548894)) (node (lf 118209782161559) (lf 7047028807) (lf 139104597410012) (lf 131954281152576)) (node (lf 18144022437905) (lf 63228026200147) (lf 3522875) (lf 18144022437905)) (node (lf 1433647) (lf 14832853195) (lf 3449251) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 62126769446953) (lf 139103053766861) (lf 119856431841296)) (node (lf 1187857) (lf 35738221977629) (lf 1990771) (lf 16643981347)) (node (lf 32437539397651) (lf 13758980235) (lf 3178765) (lf 119861129461846)) (node (lf 105563922071696) (lf 16443416787) (lf 3162443) (lf 105563922071696))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 860261) (lf 119856968712216)) (node (lf 1812127763) (lf 1441187618913386528) (lf 139104664576213) (lf 105565330604086)) (node (lf 120409073868939) (lf 14027432077) (lf 3359007) (lf 16643981408)) (node (lf 3288670247) (lf 14430036119) (lf 3391835) (lf 3288670247))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 16712016073) (lf 119857237147676)) (node (lf 17044108140551) (lf 1745101) (lf 1693419988130267224) (lf 12483035194)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 3359023) (lf 8117414155484147122316)) (node (lf 12550758539) (lf 136903762043081) (lf 3309933) (lf 12550758539))) (node (node (lf 43431850270731) (lf 1414163272303001626) (lf 2072813) (lf 786462)) (node (lf 48929945346057) (lf 99135754527527676485877768) (lf 3162371) (lf 639043)) (node (lf 53328528793617) (lf 133605092925651) (lf 3408193) (lf 53328528793617)) (node (lf 1360113478899384334) (lf 14698504347) (lf 3391869) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a3abc44108e9 0x185a3acc21b0446 0x1d663ac86110432 0xb823adc35b0691) (w 0x181c29f475d8612 0x15f23b0c57d0ebf 0xf5c32247638c0e 0x5923b2c74d0e76)) (q (w 0x14542c34767825e 0x16123b4c2c10b0f 0x1dae2a382c10a26 0x17d23b6c1150515) (w 0x10f422445f58bee 0x1dc6303855e8edf 0x172a3b9c1810875 0x1dde0b487758ebe))) (q (q (w 0x157a2b7c6070add 0x1de616087638ec6 0x178a3bdc3330eb9 0x14542a4477d8c0e) (w 0x163c2f885dc8a93 0x149a23ac2d908ea 0x76c10745278baa 0x4540e2828c8eff)) (q (w 0x14fc2af816703fa 0x129423447818a2e 0x1e163b885e28f07 0xb023c3c1150519) (w 0x102c33247898432 0x17a42a2478b8e62 0x1de40fd478d8ac2 0x1e4609781668f1f)))) (q (q (q (w 0x133435647938302 0x135436847958d72 0x133c3624797899a 0x1e6e3cb87998e52) (w 0x2a3cec57d0581 0x10f4399479f8492 0xa5c15d47a18996 0x12dc14d84ec8f47)) (q (w 0x8601080448f4b 0x11ec105806308d9 0x1db23d3c1d10456 0x151415e81670522) (w 0x158428b85110afa 0x3840b4455f8abe 0x79c27c476d82f6 0x15bc2be47a983c6))) (q (q (w 0xa5c15e827d0f57 0x11dc24a47ad8302 0x1ec625d84ae8f5f 0x1ece15f876102d1) (w 0x1ed637e82a90dd1 0x1ed415a82af0da9 0x17fc30085cc8f6b 0x139a3dcc4390f6f)) (q (w 0x145c2fe47bb88c2 0x1ef62ea85d28a2f 0x1f0621c87bf8b0a 0x17a42d447c3857e) (w 0x16ae2ea85aa8b53 0x14fa287c50f0ad5 0x1dd421c45178a2e 0x17fc300857e8a7f))))) (q (q (q (q (w 0x1f1630385bc8ad7 0x144c2ba47c78b96 0x15c630085708f93 0x1f242e147cb8a82) (w 0x1f363e285fc8f93 0x154416c850d0b29 0x13f40f682c68f9f 0x6dc10347d18566)) (q (w 0x1f563df82be8fa7 0x7fc2b0c5110ac1 0x181c2b447d78b06 0x1f6611c827e8ad3) (w 0x1f6e39584cd0ea9 0x1f7624885150bd9 0x1c6c3efc4cf0d85 0x1f8e26a86be8fc3))) (q (q (w 0x135433d47e58dde 0x14542b247e78ce2 0x1fae11382c68fd3 0x135436947ed8566) (w 0x1fc60db82668fdf 0x17fa20fc41f05c1 0x144c2a347f38c02 0x1c84266873e8a27)) (q (w 0x1fd62c582d88a8f 0x1fde36d84cd0dcd 0x1fe633d84cd0d0d 0x1fee33884cf0d0d) (w 0x14360d7850d0aa1 0x2c2a8c05f041d 0xa3414480cb04c2 0x19414447fd839a)))) (q (q (q (w 0x1dc42e547ff8516 0x200e0ed82069003 0x1bec402c4cb0df1 0x1afc26786fa900f) (w 0x1b24267873e9013 0x1bbc26886f89017 0x203e21e846a901b 0x1692408c7d7057d)) (q (w 0x20562e588138c0e 0x18042df4817869a 0x206e21e84b09033 0x139a40ec45b0e9d) (w 0x16a42a2481f8976 0x1c92411c34d1043 0x120c24c482588b6 0xacc11982c6904f))) (q (q (w 0x20ae41181689053 0x83a416c1b70899 0xa54335482f836e 0xa543724831852e) (w 0xa8c35d48338cce 0x1dac0b448358ca2 0x7642a8828c906f 0x198408e872c8aa3)) (q (w 0x7fc3c681689073 0x109415b815e9077 0xc24187849a907b 0x210628885e6907f) (w 0x1ae2421c06708d9 0x1cb2422c6ad0792 0x211e3308741081a 0x21260f181f108d9)))))) (q (q (q (q (q (w 0xb02425c2170581 0x1e14246484d8fae 0x213e121828a8f0b 0x9fa428c56b0579) (w 0x17e427f48538f56 0x6bc001854b10ab 0x7f43b182be90af 0x140427f800290b3)) (q (w 0x14063f985e489ff 0x15da2f2c7ab0501 0x19c23745158a2a 0x18c237457780ca) (w 0x1df42d247ab80c2 0x160a3bec4910b4b 0xe9c21445118a22 0x144628885e690b7))) (q (q (w 0x107a42ec47709ed 0x1e140fe441f8836 0x78c0f4820a90bf 0x218e11f827e90c3) (w 0x1252432c47109f9 0xe9c27e486788ba 0x162c2fc85b090d3 0x167e2fc859e8b63)) (q (w 0x21ae35a82170c49 0x21aa436c1f70432 0x1e140ff486b8eb2 0x21be14e86568f0b) (w 0x11b2438c23904cd 0x131c273487388e2 0x114425984e690eb 0x15963ee856490ef)))) (q (q (q (w 0xb6400188550b15 0x1f7612282668b17 0x10da3e7c7cf035d 0xb7c21647d58faa) (w 0xda421d442b8856 0x21562ea85ea885b 0x91443cc1d5051d 0x21f61d384aa90f7)) (q (w 0xd0e19d83430165 0x21fe07c80fb0015 0x10da440c57d0579 0x22160b288838eea) (w 0x1502443c0e302c9 0xc5c2c548898c02 0xa8c440488b862a 0xc04226488d82e6))) (q (q (w 0x10f4255488f8616 0x224e0f884f69123 0x11244ac2a30579 0x126a011c023060e) (w 0xa5c369489788b6 0x16fe44485be9133 0x222609783f10ece 0xb8244dc5e90b81)) (q (w 0x20fe41f8497090e 0x59c3bac7750875 0x227e042835d113b 0xc8a450c11b02c9) (w 0x1121bec2e106fa 0x228e05c80b5003e 0x10da452c40907e1 0x174a453c3ef0f8e))))) (q (q (q (q (w 0x11fc26445d390aa 0x12c413081bc90ab 0xb7418283890896 0x118a454c43d05de) (w 0x12b2455c4bd08f6 0x22b617088ab04c2 0x4bc2f3889b07e5 0x21ec1ad86a50916)) (q (w 0x1abc1ba866f0d62 0x21ee42a84aa8bcf 0x117422f86b50bce 0x11440de88ad05ba) (w 0x11c421e8449089e 0x1a9c0b682bc8bcf 0xa34154815b0522 0x4bc08e86a50ca2))) (q (q (w 0x181c2bf85bd114a 0x13ac2ff85fd0c02 0xeac1d386bb0812 0x1ac417084b3097e) (w 0xef4174866f0956 0x1aac35785e71152 0xc7c02e806708e2 0x11bc23583130642)) (q (w 0xf022dec009087a 0x1dd40b245e787b6 0x181e1ad848a8bff 0x10ea2dec1d70b79) (w 0x79c237489b86ae 0x1a8a456c43d1153 0x1ae40058247099e 0x119425584b1097a)))) (q (q (q (w 0x1942232c5bd115a 0x165416c45bd855e 0x22b616f83228b2b 0x22ac224802d0895) (w 0x1196232843d0956 0xaf4455c56b09e1 0x22be3528297031e 0x1e7a458c3510871)) (q (w 0x161c44a48b383be 0x22de21b88b58bae 0x22e624585d30869 0x5b410880b50c21) (w 0x123a051c07b0146 0xd6c45c48bb86b6 0x22fe24082e0917b 0x1f1c21c446588ca))) (q (q (w 0x230e13686329183 0x22f2462c0ef02c9 0xef422486ab08a2 0x1a9c4578632917b) (w 0x12b4135826d048a 0x135435188bf073e 0x11c420488bd0d5a 0x22fa457c43d08ca)) (q (w 0x13ea45ec4650702 0xb841ce88bf9126 0x1a8a463c47d0976 0x1ab426a83cb1186) (w 0x22bc24082e106fe 0x1abc46386bb0d62 0x22be35a8465117a 0x13aa2c7c58f05b1))))))) (q (q (q (q (q (q (w 0x136c280c48b0a02 0xb417748bd89ba 0x1122463c4490896 0xef43ca48c988c6) (w 0x10f445788c908ca 0x22be22d84e688cb 0xaf2232c47b08c9 0x12ec27b48cb8b0a)) (q (w 0x233e189846c919b 0xfc2461c17b1185 0x164c16c48d1825e 0x234e26484aa8b27) (w 0x4bc08e85bd0d49 0x16c62d882d88b7b 0x170a40bc8170875 0x35c1d645c38baa))) (q (q (w 0xeb620d84f681af 0x11ac23480690645 0x235621787948837 0xb7c25e80690646) (w 0x10f4234880f0956 0x91c0de48d788ca 0x2366225802d0016 0x13f446984e30892)) (q (w 0x12c403481e30956 0x235c1708335101e 0x235e232843d08d2 0x59a46dc45b0929) (w 0x208c0b348dd810a 0xc8a470c08511bf 0xae443548e380ce 0x7260d281c890d7)))) (q (q (q (w 0xb9a22bc43f08ad 0xb2c18d42e78592 0xc6616583188637 0x11620e5c1a50395) (w 0x110c25c4459887e 0x11ce22084728973 0x6ca1bdc2cd06f5 0x1e441e41b38346)) (q (w 0x222e165888a907b 0xa472c1770ecd 0x142c00145098a12 0x140e28180028a17) (w 0xa282c5050005 0x152c0d740038a0e 0x152e2a681ae8a0f 0xb620d7c54f035d))) (q (q (w 0x164416c454d8b1a 0xbfe2ce82fe85b3 0x14e226bc5f309ad 0x17dc29945398c02) (w 0xbfe2fb82fe8a67 0x14ea292c5e90a49 0x1624294453b8baa 0x14d62c485348a53)) (q (w 0x165a29ec5890a79 0x17e42a9454f8bf2 0x155e2fc85568aa7 0x1532281c5fb0a05) (w 0x17c428e454d8bf6 0x14162f885048a3b 0x163a2a5c5f10a95 0x178400145898be2))))) (q (q (q (q (w 0xb662f082d88007 0x14222c6c5c90b45 0x17242c945098b92 0x148e2bd85228b1f) (w 0x1572296c57b0a59 0x15ec2b3455d8af6 0x15e62bd85788acf 0x210a285c57b0a15)) (q (w 0x5fc44f406580ca 0x16460dd824a8af7 0x9fa2c9c8190b4d 0xa5415e45978ae2) (w 0x165e2cb85408b3b 0x12c21cec39d10f9 0x59a2d1c4ad073e 0x17561a785c99042))) (q (q (w 0x5a407680e90a15 0x13c43e683f08bc3 0x17a614e840d024a 0xb1a2f8c4bd115d) (w 0x144415f45f38562 0x22ac15f45f7852e 0x17ee06683888bf3 0xafa300c29109e1)) (q (w 0xdd425747cd8422 0xd7c2e4834a9043 0x8442fc45c9810a 0x116c24a849b08e2) (w 0x210e3f984ee8bf3 0xaf243ec3791115 0x1d8415e489f8b0e 0x239e23d84989157)))) (q (q (q (w 0x177a474c0270015 0x125a475c4730b1e 0x144424848ed88f6 0x10341f748ef8582) (w 0x131427b440d823a 0x1a9c134863291e3 0x1942479c18102f6 0x100c20584fd056e)) (q (w 0x23de0c587d491eb 0xb9a2d8c5b106f5 0xd6c1a5875b002e 0x23ee26586b891f3) (w 0x13400b850b0b35 0x1d6c1a588f906f2 0x5e1ad83ed07e2 0x136211842505c1))) (q (q (w 0x1a9c15a88f989fa 0x19bc0ba81810ca2 0x8dc16086a691fb 0xd7424c86110422) (w 0x23fe47e843906a2 0x4742de88f90ca1 0x23f647e84388b7b 0xdd4234831307d9)) (q (w 0x23f2480c8d7087a 0x119448088190b9a 0x23fa47ec6af06b6 0x171440c85870b9a) (w 0x23f435a84651202 0x23ec35b86af0d56 0x119447a48fd8d76 0xdfc06b48f58d6e)))))) (q (q (q (q (q (w 0x23d447e40d7897e 0x1aec35786b111f6 0x23f60c782bc91eb 0x1e5421e83bd1191) (w 0x1ae426586b711ae 0x11ce2ee847291ff 0xba42eec45d0891 0x24161ba83ee9207)) (q (w 0x19ba483c2e90891 0x17ac3de843911e6 0x133c26e86a30916 0x23d22f5c35b08e2) (w 0x10f420d48f587ce 0xf9c2f588f505b6 0x1ad435c88fb0d6e 0x23d616d841a8bd7))) (q (q (w 0x22f4238843d11fe 0x1adc1f386b90bd6 0x17ae35a835b11f6 0x125245ec43d1205) (w 0x125a47fc3050602 0x1192481c4990616 0x242e35b8909917a 0x2c17681bb089d)) (q (w 0x106c46b831f070a 0x22f621e88bd08d2 0xf9c26786a31216 0x1ae447d86b7108a) (w 0x84416045eb8bd6 0xba4228876e908b 0xd6c23884651172 0x10f447a89009173)))) (q (q (q (w 0x172c3e288b907ce 0x1adc1ad84350f2a 0x126a2f5c5eb11f6 0x242445e48b9846e) (w 0x1ad426787950d46 0x1adc1f386b90bd6 0x10f423445eb91f6 0x12fc1bf84aa8d73)) (q (w 0x102423f86ba8f2b 0xadc27e48bd8bd6 0x227e44f85d691f7 0x1aec32888bd11f5) (w 0x17ac20184090816 0xb841c088d68bd7 0x16242e38418917b 0x11e418e84688833))) (q (q (w 0x2c619c80b08b8f 0x22f2484c00105cd 0x1efc21b48bd863a 0x2354357490b857a) (w 0x22a435c45eb8bd6 0x112a486c43d11ab 0x13f2182c44f060a 0x1e0c42e490f88ee)) (q (w 0xcd420d478388ee 0x592488c43d0d72 0xc3c3d749138a7e 0x4dc14649158612) (w 0x241c4491783be 0x75414649198646 0x215a48ec2a71237 0x87c06e80df0116))))) (q (q (q (q (w 0xb040b28167053e 0x247e2c38549057a 0x21d22f5c5eb0d61 0x22a4234492185ba) (w 0x227e44f84389153 0x123a2fcc5f906a2 0x1edc27845a58b4a 0x248e11b84988f6f)) (q (w 0x112c224802d0379 0x24961278266805b 0x125c24a823506e5 0x24a623082e0924f) (w 0x24ae1ef83db05c1 0x231a483c45f120d 0xb82496c4490606 0x1ab21f1c3e507c6))) (q (q (w 0x1abc35b842f09a2 0x24be1d3887487cb 0x1d72498c45b115e 0x21d21d1c3a30676) (w 0x12523aec2dd08c2 0x117c43a447988f2 0x13f40f484969267 0x13f249ac47708b6)) (q (w 0x1a9a49bc47f1092 0x240c10882c10466 0x2b407f81689273 0x24ee14b82bc81ff) (w 0x13f249ec297057d 0x93249fc47f055a 0xa244a0c28d0196 0xb7418588749287)))) (q (q (q (w 0x251e26886b6928b 0x99a427c84f0015 0xd4444b49498486 0xb7c23d89269297) (w 0x17ac22d875d10ea 0x13ac43b848a8ebb 0x17343f985d11082 0x36c1ba85e690ef)) (q (w 0x2a2f3c16507de 0x3ec07c8291122e 0xdd425083c109de 0x246a4a6c4d30d46) (w 0x4bc352894f8556 0x179c08a811d0ca2 0x7540fa45e7888a 0x21ac352821100ee))) (q (q (w 0xa4414b88350582 0x12cc13584ef0d4e 0x19bc35d85e709ce 0x179c49982e08bcf) (w 0xf941f385eb0836 0x19444a686a48bcf 0x1d6c08e812f05c6 0x204c20483ed07e2)) (q (w 0x17343f985cb0f8a 0x36c1ba83c0906b 0x1a92499c16507de 0x1114499812f03aa) (w 0x20d4189846d08d2 0x11c42f382df10ea 0x15243e287f310ee 0x175c2e585cd0b0e)))))))) (q (q (q (q (q (q (q (w 0x134c35184090872 0x19bc2f586b506b6 0x230c35b86bb07ca 0x19bc3ae84d30d46) (w 0x1adc35889470d5a 0x11fc47d45e78bd6 0x10e43df89388ebb 0x8cc30886a70322)) (q (w 0xd4419d892706de 0x116c24b84950806 0x17ac3588477126a 0x102c3ae8650906b) (w 0x247c32848778806 0x1acc17085bd084a 0xa4427e868b0d52 0x24ca461c587057a))) (q (q (w 0xbc4174801707d6 0x9ac46186a6802f 0x111407884e70982 0xc4c00184690a62) (w 0x24cc1f8808b0122 0x5c2de816502ce 0x152434586a906f2 0x172c3e288130bae)) (q (w 0x19bc479843908fe 0xf944a386ad10ee 0xd6c35b84d30d46 0x179c41a86b50d62) (w 0x75423640178bd6 0x4bc18986a51187 0x11fc00b83ef07da 0x23cc21c85cb0f8a)))) (q (q (q (w 0x21dc26986a30cde 0xf9441a86b506b6 0x5e2f386b10d6e 0x21f22f3c5f70921) (w 0x13942f545f786ee 0x11e44954835802e 0xd441ad86b508f3 0xa4448b884e90fb)) (q (w 0x128432886a509de 0x6ec08e812f022a 0x113433788a507da 0x1a8c26886ad0776) (w 0x172c3e286b709a6 0x102421a85cd0fe6 0x115417f46518786 0x16242a5803505ca))) (q (q (w 0xa6c0e485590a0a 0x128c1f584ef0506 0x1acc250837706f2 0xd618b868b0d52) (w 0x11b414684710c01 0x1a9423888c285cb 0xc4c250803509d6 0x1a940ea82e4806b)) (q (w 0x11e2172c115025e 0xd430886b506da 0x5ec17283ef11ba 0x1fcc32883130cde) (w 0x173c2a485150f8a 0x10d42eb85cb0b9a 0xc94319883510fa 0x1344356892b07c2))))) (q (q (q (q (w 0xf0c35b83e50812 0xfc201ac5eb002e 0x16f443b84370f8e 0xf9433788f308fa) (w 0x1ac401a86bb0786 0xf7c49584d30d46 0x17ac35b84d10d5a 0x27405942e5802e)) (q (w 0x7840eb81e50746 0x113401081bb126e 0x16f42bd861109ca 0x11f423683bb0cde) (w 0xf7c1f082e50626 0x134c35686a31256 0xf0c1f286b709a2 0x1ac401a86bb002e))) (q (q (w 0xee446b40178bd6 0x1dbc21e8303125a 0x17ac00b803589ca 0x1244051843885cb) (w 0x16a442085cd0696 0x170440c83390666 0x24041ad83130836 0x117c35a890d08ca)) (q (w 0x10241f3843d08b6 0x1262051c4510d76 0x28c2f542ff86a2 0x214427740a3802e) (w 0xdde0ea82888673 0xa5c35283a3848a 0x18cc0c783390522 0xee6135826d0d4e)))) (q (q (q (w 0x12cc1dc843d0059 0x17ac20480a309ce 0x28e35d82e5002e 0xb9622f88bd1219) (w 0xfec00581d708dd 0xee613084b1070e 0xee21efc3870961 0x1a8c21e844b0376)) (q (w 0xb9421786ad09aa 0x1ac42f580a30d5e 0x244446640a3802e 0xd4273845f08ca) (w 0x233201ac4bb07ce 0xee623282e5883e 0xc0e181830f0edd 0xee4181845f09cd))) (q (q (w 0x28c25d80350d5e 0x127200bc5eb002e 0xa5c2fc4035846a 0xc0e07081648147) (w 0xa2a1dcc13902b5 0x212414643e5848a 0x121427c43eb83aa 0x12ac2fd84ac886b)) (q (w 0x119621e890688ab 0x13e223cc1bf0f9d 0x8d424c449d88fe 0xb22dec47b0ab3) (w 0x4642f045c184da 0x174c24745cf82ce 0x17ee16e84288bd7 0x5a2300c11502cd)))))) (q (q (q (q (q (w 0x17bc25c461181de 0x8c416346338b1e 0x9541ca86328ca3 0x1a2e25e84aa84ab) (w 0x95427546a386fe 0x1da42eb425589e2 0x1abe11984988d4b 0x10ea358c45b0b81)) (q (w 0xf2421d46b38ba6 0x1aee2e984908d6b 0x125200bc0170d55 0x125624184f709c2) (w 0x10b2270c7b7086d 0xfba2f5c3690bd6 0x10f446447b7824a 0x20d60c086708f8f))) (q (q (w 0x10e2427c417116d 0x204c1a648518bae 0x11ba43bc2e30afa 0xa74278487d887a) (w 0x13fc29580d0916f 0x115e22b84de81a3 0x1f3a26fc76303f9 0x4ac285452b879e)) (q (w 0xa8415e48bd824e 0x235e10985069187 0x179614b85e51279 0x23ce094812d0a11) (w 0x209a480c2930579 0x84c0d7482786da 0x247e09d828c922f 0xa32493c0990419)))) (q (q (q (w 0x8ac105492d83b6 0xe6e1cd83889267 0x11bc23583370645 0x205640a834a926b) (w 0x58249cc2310be5 0x228a061c15d0186 0x194a4a3c0b90622 0xd6c361494d882e)) (q (w 0xa34065828892a3 0x25560f4849892a7 0x19324abc11d02cd 0x24bc27349598312) (w 0x15962b281fe925f 0x12c24adc33306e5 0x6f4227495d8496 0xa540c382be92bf))) (q (q (w 0x21ce1898872830f 0x113a3b1c76303f5 0x24f24b0c0270052 0x6c4438493d842e) (w 0x140c2aa81b290e3 0x11fc15684f892c7 0x12b425580cd0496 0xcdc23749658976)) (q (w 0x86442f433788d6 0x21c04a860c90bf 0x19e4041861a92cf 0xd7c248496992ce) (w 0x205640a843a92d7 0xa8c330496d86b6 0x19e408d865a92df 0x135439049718db2))))) (q (q (q (q (w 0x25d620b843692e7 0xa324bbc47b08d5 0x7c423788e391c6 0xcdc170838108d6) (w 0x12b4066824b03aa 0xfec22a49798956 0xe0c47144558956 0x7c44bc82dd08aa)) (q (w 0x75419b846f08d6 0x12b425580cd0496 0x11561ad834a8707 0x12341ad82190dd9) (w 0x7c414648e38916 0x25433a497988d6 0x16943ad497b8dda 0x11bc235831308e2))) (q (q (w 0x8b437c45a586b6 0x17c474497d8c4e 0x254c474c20b040e 0x26060e6897f851a) (w 0x260e27c83a70989 0x7b4235498589fa 0x23a611588e8930f 0x262625685a30991)) (q (w 0x113a4c5c30505dd 0x260c49f498d887a 0x250a4c1c2ad08fe 0x21a4262498f855a) (w 0x83e0e8820e90d3 0x7444c8c47f08d5 0x734430828c9327 0x130e43484c2932b)))) (q (q (q (w 0x21a61ae83690e2d 0x265e204840b0cd5 0x266633483d70c59 0x266e39a83d70c7d) (w 0x267636f840b0ca9 0x99a4cfc477092d 0xd7421d49a1836a 0x197c20b87369347)) (q (w 0x12ec27c49a5932e 0x20862598820934f 0x832423c9a5108d 0x1a124d2c9610372) (w 0x19ec3fc84d1119a 0xc2c24983709353 0x107c2144493867a 0x26ae1d3804d0676))) (q (q (w 0x26024d6c47b08d9 0x25da4d7c1f103da 0x4401e49b183a2 0xb7c1b942fd85fa) (w 0x79c0f682069367 0x26de1ad8438936b 0x247a4dcc0410225 0x8cc481491f855e)) (q (w 0x26ee0c88675090a 0x26f60d889691099 0x19d24dfc48510cd 0x8ac119866f137a) (w 0x113448189bb0422 0xc2c180836f0c1a 0x13f24ddc485137e 0x227a4d5c4f91356))))))) (q (q (q (q (q (q (w 0x19d433f818b0816 0x125e22d8496913f 0x10bc44fc89f0cf9 0xa441a884f51352) (w 0x107c44f44f59356 0xacc32684f509ee 0xd444d58291056e 0x12144aa44f5890a)) (q (w 0x11b244fc4f509ef 0xcd424c895583c2 0x13e427e83a705c2 0x13d624284f5113e) (w 0x13d627a89bb0cfd 0xb8244fc8cf0695 0x24ac1cd48cf86de 0x139418784628737))) (q (q (w 0x26a6204867c861f 0x7cc0f8815f0c99 0x17a634484710bd2 0x1fe24ddc2470ff5) (w 0x1a44dd800b05da 0xbbc00383889377 0xbb41c2800a8713 0xb8418e8388937b)) (q (w 0x106c1c3800a8713 0x26f41c482db05d6 0x1a44dd84b10b46 0x2a034c43d08ce) (w 0x119e48c83870642 0xb7417482eb10f6 0x10f4034833708d6 0x1c21782ee90f7)))) (q (q (q (w 0x231c4bb84629233 0xc8448c800b05da 0x231e21e806910f6 0x19cc4d782450059) (w 0x11ac4bb84630bd2 0xcdc17085a3073a 0x1e5425583ab087a 0x1403382ef06fe)) (q (w 0xb84463867d0646 0xc4c034833710f6 0x79c35c4069887a 0x10f403488d490f7) (w 0xbac23388d480d3 0x1a425e843d05b6 0xe2443d8336918f 0x10f44de88c705c2))) (q (q (w 0x236243dc069097a 0xb8419b81d109c6 0x10f42588069097a 0x235626a8670918f) (w 0xbac33d800b048e 0x21ec25888c705d2 0xfec456487b887a 0x10f425588a90712)) (q (w 0x26f4066800b05d6 0x10f443d84ab095a 0xef422f82ee85d7 0x14255839b09ce) (w 0x11bc19083370012 0x10f403482eb03ae 0x86c2d2867e85df 0x2cc0db860d0cde))))) (q (q (q (q (w 0xb841808307060a 0x7b434182ef097a 0x11ac19b897700ba 0x19e417181d708de) (w 0x10f403482eb0f56 0x117c4d7802c80bb 0x22cc235833705c2 0x1421e84bd0496)) (q (w 0x17403482eb0012 0x17621e805d0706 0xcdc17082e908cd 0x12c4175800508de) (w 0x75c21e805d0b46 0x138c264405d85d6 0x1a602e876f073e 0x334175c5910015))) (q (q (w 0xbbc03484ac85df 0x113c27481d503ae 0x257a034c05d087a 0x113c1758007048e) (w 0xbbe20184fc85d7 0x12ec0f388f508c5 0xe1c25680690d12 0x75c0e882eb0962)) (q (w 0x1743b7843d03aa 0x178c4b58678860f 0x183410d81fb0ee2 0xc4400589610166) (w 0x1a0c23183070616 0x1a434484bb09ea 0x19bc17584ad0962 0x7840f281d103aa)))) (q (q (q (w 0x6c422881c503ae 0x1743b7843d089e 0xc1e21e899100d3 0xe1e0db89af0495) (w 0x18344b4821b0f09 0x114417587ab0166 0x17422781b10ede 0x10f4034846b08e2)) (q (w 0x9143fd43898cde 0x132425683870712 0x118c16e830b0622 0x1a0c02e876f089e) (w 0x11ac18381f303da 0x1f9a1c4c43d00d2 0x1dbc22f82e10d46 0x10f4034833700ba))) (q (q (w 0xbac03385e88737 0x19f41cd82450ce6 0x12ac1c383810742 0xb8425e839d0b46) (w 0x113c3b7838908be 0xc4c19b846b00ba 0xc1c21e806908de 0xbae21e806912ee)) (q (w 0xc1e21e806912ed 0xe1e16e84bd0f8d 0xe1c469845f05c1 0x1dbc06684ab08fe) (w 0x1a419b846b00ba 0xbae18382eb087a 0x168c170845f10a9 0x11ac19b82eb095a)))))) (q (q (q (q (q (w 0x10f402e876f00d2 0x1a6033814280bb 0x19020a1c30b08c5 0x1cfa175c3c9079a) (w 0xbae17586490796 0x1ca439083d70c79 0xf2c387430785d6 0xf2c39e430b8c76)) (q (w 0x18410343878c8e 0x1743424389841a 0xc0a1d0c4cb0737 0x2194247430382de) (w 0xd7436143cd8806 0x164623e84fc88cf 0x10ea2d2c17f0d91 0x2544b645e386b6))) (q (q (w 0x16962d286708bd3 0x19be14a818b0f85 0xeb20e0c1c105f9 0x7444d642fd897e) (w 0x12fe07d89a0875b 0x16c206bc3dd01ad 0x110c31943dd859a 0x35e21180d68b63)) (q (w 0x1b32211c1b51249 0xd74315463388ee 0xd7432d47858e3a 0xccc19147c38c16) (w 0x91c0e7800a8f8f 0x112c182846290ab 0x21960e8820688c7 0x203a43dc35b0cfd)))) (q (q (q (w 0x33c3e748ad83c2 0x18841af8712819f 0x23664c5844e918f 0x11247ac4d10e41) (w 0x130c21a43118622 0x79c1444919890a 0x814130828892d7 0x262e1cf84c6840b)) (q (w 0x2686313835f0e31 0x5024d6c0850d85 0x26ee4a9828d00ce 0x26f608c81170a15) (w 0x82a4dfc0df0a15 0xaac14649c1845e 0x271612282889387 0x1a0a143c133050d))) (q (q (w 0x27144c1487b90f6 0x21824c1c2a703aa 0x2186144828f00be 0x18324e3c1e90711) (w 0x208427749c98436 0x8cc476482187de 0xefc226826504e2 0x1f5c15d43bf88b6)) (q (w 0xede1db81688faf 0x1c424e5c1cd12a5 0x29c21c49cd885e 0x46c32f49cf82a6) (w 0x274e0b3879113a3 0x267a4e8c12f13a1 0x38431e49d589c6 0x275427c49d781de))))) (q (q (q (q (w 0x275623b82b30466 0x18dc33980e30db5 0x18d407186c493b3 0x5ec31049d793ae) (w 0x1e343c849db82ee 0x20040fe478d83fa 0x26dc04a87769003 0x277e04a834e93bb)) (q (w 0x19fa4f0c11b0605 0x1d8c15d49e382e6 0x1d8e0ea89908577 0x1c4a4c8c2ad0745) (w 0x81a4f2c67f012a 0x5e415e49e783d2 0x3cc07a800a93d3 0x20ee04a883a93d7))) (q (q (w 0x27b610b8083106d 0x27be26984d50e4d 0x27c6030805903e9 0x1d6643687590ded) (w 0xb1a436c0090495 0x98410349f3845a 0x91425749f58512 0x27e623b892293ef)) (q (w 0x2d24fdc1b71369 0x18724fec1f303da 0x5b41a880a5016a 0x4bc0418166814b) (w 0x28061ad870e93ff 0x1c84501c1810cf5 0x103c2c74a058dde 0x2826150850c940f)))) (q (q (q (w 0x282e209840f0b29 0x11ba506c3950b61 0xf4c44d4a0f8642 0x281e2098a069137) (w 0x163a508c4550e1d 0xc4c5084a13879e 0x7660ec88609423 0x1c3a430c31311a1)) (q (w 0x1ec0524a15812a 0x285e4db870e814b 0x27ba50cc1c50505 0xcbc23a4a1b887a) (w 0x11d63de8a16865f 0x19ea50bc4090871 0x142c5054a1d82fe 0x142c2cd82e6943f))) (q (q (w 0x1e963d2850c9443 0x1972511c31308a9 0x2540b34a25882e 0x13b444d88ea944f) (w 0x15fc2c287f30f7a 0xce426d890a9453 0x28ae11c87ac9217 0x1b12516c12b09fd)) (q (w 0x152c2394a2f93de 0x152e08d865c88e7 0xaf41a480a5069d 0x1dbc2c3881305c6) (w 0x17f40f981ed0e1e 0xb84276845f0c0a 0x168c25984710626 0xe0c19b846b08de))))))))) (q (q (q (q (q (q (q (q (w 0xa5c362879b1436 0x1b6c0e88a2f0dde 0x28c60c08720814b 0x952519c2fb07b9) (w 0xbec2d84a3591d6 0x10dc11d8327071e 0x22941f784ef0872 0x20643f985cb04fe)) (q (w 0x10242a0875f0ae2 0x1fcc40c8820946f 0x28e603d820c9043 0x17ca51dc1950be5) (w 0x21430e8a3d832e 0x1bc01780a8947f 0x104c5058523117a 0xd3421c843b05ea))) (q (q (w 0xb1c0cb861d06ba 0x14942d485cb0562 0x28fc3b685450ebe 0x19741138a3b0c7a) (w 0x1c8c380811b0256 0x29436d86c50d2a 0x290e137879a9483 0x13b2522c16513ae)) (q (w 0x10e423884130b62 0xd744f883d507a2 0x65c30e809b0af6 0x28ec158863d058e) (w 0x1c3c24f867b0e02 0xbec1cc85b093e3 0x10e40a884ef0656 0x16c620b843709e2)))) (q (q (q (w 0x81c0dc89f10cba 0x133c11d81c50416 0x1fcc2e5827f0502 0x15043af85390ae2) (w 0x1c3c5208227148a 0x19ec36287010e42 0x8ee36d80a5093e 0xdc054804b00dd)) (q (w 0x282c20981af0a46 0xf5421c834b140e 0x16a42e5857b06ba 0x15143af861d0a4a) (w 0x28ec0b381970c7a 0x29041138a3f058e 0x1c8c38087210e1e 0xa4432e80a50d2a))) (q (q (w 0x8ec36d829d0536 0x89c51d40378cf6 0x16542ae81c88097 0xde01b8a2e8477) (w 0x5ec32e804b0c79 0x1f2c0b5429b82ea 0xa6c39047cb8502 0xde052867b006e)) (q (w 0x261a052c369142d 0x3ac27f49f19436 0x139c2538448942f 0xcf41b983e30602) (w 0xc0644b849708b6 0xafc22888770edd 0xc0439282230bce 0x1e6c387808506ba))))) (q (q (q (q (w 0xc0630e8721052e 0x1ec0d881c50411 0x15bc0b4825f04fa 0x27a42be875f0ad2) (w 0xa5c362863d13ae 0x7144f886c48413 0xafc2be856f04fa 0xdc11c82970422)) (q (w 0x17c417045698db6 0x225c1b6836f07c6 0x1ec511846e8bcf 0x9f40e2820b1436) (w 0xa5c2be856f1026 0x1c3c2f38725057a 0x8e436283010f36 0x15a401b867b052e))) (q (q (w 0x28c439086ef0db6 0x822180c67b0dde 0xc0431e81790ad2 0x1bbc01b82390db6) (w 0x82636289ef0cf6 0x54180c2fb0b15 0xcb402483990176 0x59421b843909de)) (q (w 0x17f40a9815102ce 0x15bc29d85130f7a 0x46c20b827f0aea 0x8b451e4015853a) (w 0x83c0d8825e8733 0x1c004850f0136 0x2143b6824b0a86 0x1b141cc861d0e1e)))) (q (q (q (w 0x197402589d70c7a 0xdc11c829b002a 0x1c0439186950db6 0xde390867b0412) (w 0xb02104c2bd0ddd 0x240c02643998f82 0x1caa2b4c48509fa 0x11c417745f1856e)) (q (w 0x21043de848f0872 0xb04177c5830b0a 0x8ac39283690bfb 0xdc39582110be2) (w 0x2414257476f8dde 0x24160f684fc90ef 0x1c843b782290c39 0x17c601b85f08edf))) (q (q (w 0x13ec4f8c4bb0f35 0x28ee01b872b1447 0x165251ec9a70f35 0x206443b4a3f879e) (w 0x82c03d87910a82 0x13cc3d4c12f0f52 0x100c210871f147a 0x1b6c3b785f11476)) (q (w 0x17c633d80370e56 0x1241b283970b15 0xd843ea80e701d6 0x1c84450816705de) (w 0x1d7c34a87230e02 0x46c0a881530afa 0xa5415f857f0a72 0x284337476f8806)))))) (q (q (q (q (q (w 0xafc2bf853902a6 0x237438740a1852a 0x1c943b789048cdf 0x1b1410881e90456) (w 0x197437780370e56 0x1dbe36d867b0be2 0x21de01b88930e55 0x224e01b89f10e55)) (q (w 0x107a482c5e70f35 0x11d42c249f19206 0x288c2018721057a 0x11d6377865d052a) (w 0x1c7c1fac3f5095d 0x224c43b84030f52 0x12be36d80370e56 0x19ea3d4c75f02cd))) (q (q (w 0x59a257c76f095e 0x14e43de89cf0142 0x1614201861d0ebe 0x243c482857d0afe) (w 0x1c8408d8295057a 0x11d439240a18dde 0x1dbc257865d0142 0xdc39586db0be2)) (q (w 0x15f44f440a18cf6 0xa5408d83030ebe 0x28431e85f10cba 0x19ec37786c50db6) (w 0x11d602080b68143 0x96e2b7825b04fd 0x125a257c40b0f6d 0xadc27d45f188ee)))) (q (q (q (w 0x7c427d476f8976 0x1e643dbc4bb119a 0x21de01b872b145e 0x8e411f80a10e4d) (w 0x162a050c6c50db6 0x144449c38f064e 0x10dc21c80e701d6 0x1d9c3c888d107de)) (q (w 0x15d428985c30f7a 0xbc4390812f04fe 0x1c04210804d0e3e 0x100c33d86950e46) (w 0x82408d8852920b 0x19ec36289050cba 0x3ac02788928413 0xfbc21b843901ce))) (q (q (w 0x5940b3828311a2 0x1d7c2b787c50f7a 0x214e097857d0b0a 0x14414187c911a1) (w 0x39c07584ff009e 0x13e097816502ce 0x1c940c9836f08e9 0x141c10e821f0c3a)) (q (w 0x1c040b3804f00f6 0x84409786950e46 0xe3c193823a809f 0xfbc21b843900ae) (w 0x20642e5828311a2 0x13c2a0875f0ae2 0x1c8409788530582 0x1084026871f05e2))))) (q (q (q (q (w 0x82414a82930cba 0x1b1434a87230e02 0x100c33d86ef03ee 0x10dc1c78478809f) (w 0xb0419383ef04be 0x206428785cb1202 0x150c3af88531226 0x4bc3b388890a82)) (q (w 0x13438f82f10e42 0x1a5439187010842 0x165c4f040518806 0x14432e82950236) (w 0x21dc027863d13ae 0x1cac36286db0142 0x28c433d86ef006e 0x2a027c6ef0cf6))) (q (q (w 0x12ec27d405180c6 0x275c472871e8143 0x12e02584210c7a 0x12c32e811b0cdd) (w 0x12e21c85d70a92 0xc6a104c8b10931 0xacc395423b9212 0x12a23ac04f006e)) (q (w 0x100c116861d06d2 0x1c8414d89d50e4a 0xda4489404b8cf6 0x65c38f861d025e) (w 0x8b633d84030842 0x197408d8a011225 0xb1c13789d7045a 0x1c8414d804b08ea)))) (q (q (q (w 0x1e644ea87250db6 0x21dc33d8403009e 0x236a01bc0370e56 0x13e238804b86a2) (w 0x1dcc25983c3115d 0x126c238835109da 0x8b63928825092e 0x286c1c184e30059)) (q (w 0xa6e3cd86c5145e 0xdb420d4037806e 0x112e271844a88eb 0x285a23cc1271459) (w 0x158410044ed81ce 0xa043e5857304ba 0x141e20484ee89f7 0xb822b9c43d12c9))) (q (q (w 0x223c43345978906 0x23c04485088cdf 0x1f2623b84988f33 0x1f5a3e5c9d70cf5) (w 0x2082412c2170106 0x1792410c409025e 0x20bc23c8211038a 0x23644b0800d134a)) (q (w 0x6dc36d86950e02 0x24445e4479806e 0x10022f2c16502d2 0x20bc006840300a2) (w 0x9fc0e28115117a 0x8e412384a90f5a 0x11e42f280db04ce 0x1c3c44d8a0b0fea))))))) (q (q (q (q (q (q (w 0x1024209840f0e3e 0x15bc3de890b036e 0xaf42be85850ebe 0x1a5439187010302) (w 0x1ca436d82970e42 0xd3a028c67b006e 0x22f42cf801b0636 0x5a450587f50256)) (q (w 0x1c3c04a889b02ce 0x242c2048413081e 0x16143af88130f7a 0x1c040c082bd0afa) (w 0xa5c39086950e46 0x14435687290db6 0x1c9a028c67b0e56 0x1ca4028831b8996))) (q (q (w 0x1006503891680a3 0x11e639384cb0e51 0x12a609787d91041 0x282c2f280df1179) (w 0x744236459f87aa 0x15342dc83d88bcb 0x7840f6846c8b73 0x126c24389288f5b)) (q (w 0xdb446747d98932 0x822429c7d91043 0x1fcc3de84f108e2 0x2832104c57f0b0a) (w 0x230c277835706a6 0x8b243bc439086e 0x15fc2c287f30f7a 0xaf424482970e42)))) (q (q (q (w 0x1b6c39582970456 0x8b633d86ad00a2 0x11b438780851421 0x1c8411481ed0c3a) (w 0x15f440987d303a2 0x1cac14b82bd03a2 0x1c9401b86ad0db6 0x1dc05a422d845a)) (q (w 0x8b6116867a9113 0x19740ae84030145 0x20c0b381150236 0x7a40f5861d0342) (w 0x14401b826d046a 0x15f43af867b045a 0x1cac14b8211057e 0x1c9437787210db6))) (q (q (w 0x224e23d8496911f 0x1bbc392888f00a2 0x233e50a8a10911f 0x26dc0b3859f0875) (w 0x18f4387809506b6 0xdc391870104da 0x16143de875f00a2 0x86415f857d0d2a)) (q (w 0x8b436d872b052e 0x19ec377888f0e42 0x14639086ef1406 0x8ac116c1d10fa5) (w 0x223e39280370b3f 0xbba472c9031355 0x8a40f4861d06d2 0x8b439082110582))))) (q (q (q (q (w 0x223c02886ef006e 0xd6c17746ad8d5a 0x219a447c70f0582 0x78c4d5486786de) (w 0x203c482c7c91206 0x1ca418d8477115a 0x7143c748ad80a2 0x118c407878f8362)) (q (w 0x1c9410c843d08fe 0x14437788ad0636 0x126a18dc7290d5a 0xe6222ec45d06de) (w 0x8440f484fd0806 0x11dc3d7899f06a2 0x22b639087af88b6 0x19ea484c1e3101d))) (q (q (w 0x15f44098849119e 0x8643908291057e 0x1bbc18d88ad0e4a 0x223a467c0510d5a) (w 0x1c9439088cf0432 0x1bbc028831b115a 0x219c47c431b8d5a 0x1c84501831a8d5b)) (q (w 0x2543c8431b8dde 0x223e49c831a90cf 0x1d42456c2bd0df9 0x10c2467c4cd09a2) (w 0xd7438d48f9875e 0x259609d84309253 0x270a3bbc7770875 0x75443e499f839a)))) (q (q (q (w 0x2786266871a939f 0xd324f4c4cd0df5 0x13343144a018762 0x7344b289c29407) (w 0x270c0f2815e92cb 0x2832508c115141b 0xf244944a0d8556 0x23e2494c4370872)) (q (w 0x42c0cf8a0d0276 0x141429b8130942b 0x14de0ef800a8263 0x7c450bc1e70519) (w 0x288e1a880b29437 0x3a419680490b15 0x5940b3815301da 0x233c1228879022a))) (q (q (w 0x14e43de84390f2e 0x16141e383c50ebe 0xa8c427857d0afe 0x19a43438895082e) (w 0x1d1c34f86fb0eaa 0x28540c984cd0e16 0xaac1454a1582da 0x1d863b08166945b)) (q (w 0x12dc25a804901a1 0xa8c19c815302a2 0x12644a857f0a72 0x3461d78a150a8d) (w 0x5a233c4670c25 0xedc1a644b583b6 0x175c2e585491026 0xed41d8882a942b)))))) (q (q (q (q (q (w 0x214415ca150876 0x135430984670d86 0x5b426a867108cf 0x20c3d94a2f8326) (w 0x3441368a2e9463 0x28ee21e8336945f 0x11ba51ec48108d9 0x1344367446f894e)) (q (w 0xa8c32d4a4189aa 0x2544ca8016948b 0x7c4235499580f6 0x29260ea8978948f) (w 0x17e436688b5136d 0x194c15184170d86 0x3440b684d5116b 0x16f43664a2f945e))) (q (q (w 0x1ef421c835112a2 0x19324a8c8950b0a 0x7a424b4a4b882e 0x28bc3f74a4d83e2) (w 0x293e2688666945f 0x28ba429c23510a5 0x28f2517c0d104da 0x28bc3f14a3d83aa)) (q (w 0x34613680d08fc7 0x85c51847e38fc6 0x28c626a86c8945f 0x134439e47e38fc6) (w 0x3443f14a51848a 0x1f8e0b6846681a3 0x18a2529c8d50332 0xf2649484370792)))) (q (q (q (w 0x24a633487c30d69 0x105c3aa87850d69 0x1b321e4c3c91252 0xd6c31246b588b6) (w 0x21f2434c8690c36 0x91446749298626 0x221608e888494ab 0x344529c26914a5)) (q (w 0x34606882691462 0x1afa52bc3630b15 0x64c0b684d5116a 0x23543cb87ef0fc6) (w 0x55c0aa828a8fc7 0x1afc4a8865282af 0xfe443c48b589aa 0x1f8a215c1570856))) (q (q (w 0x10ac3f18a5504da 0x1b223f1ca5301a2 0x10ac3f184d514a2 0x8a410540d181a2) (w 0x18d23f1c1cd0857 0x344138495189aa 0x4c634b813094a3 0xebc4eb80e50c5d)) (q (w 0x1d2c422889681cb 0x172c21d835106b6 0x5a2529c2450afa 0x296e0718a59812a) (w 0x1c64529875f0d0a 0xebc406816d002e 0x191c4b2824509a2 0x294412284d1070e))))) (q (q (q (q (w 0x3440ce83af01a2 0x25965288245119e 0x4cc0aa80a10499 0x79c27e4155855e) (w 0x294e15687fe94a3 0x175c52ec5871095 0x14ba052c0a514bf 0x1d32297c0f10a06)) (q (w 0x11dc3124a6188ee 0x25ae156896a94c7 0x295a442c40b1109 0x10e409683cf07a6) (w 0x1d7c3de8167086e 0x15f42c280eb01ce 0x20e041884b13da 0x247c21082af14a1))) (q (q (w 0x79c4a0491f833e 0x295e23f80d09283 0x246a532c2ad134d 0x93409e8a67855a) (w 0xebc2188a5714ca 0x25ac0684a5781a2 0xfe41454a6594ae 0xfd44664a6989fa)) (q (w 0x295c5328a410976 0xfd606883af0862 0x10e250bc2ad142d 0xd443e448019002) (w 0x130447287d894af 0x285c146843503c2 0xab44874a65855a 0x29b653283f914d7)))) (q (q (q (w 0x1e22537c35b0d99 0x29c610c835b05de 0x22ea1fac3f50f2d 0xc8423648bb8432) (w 0x29d613683f494e7 0xa2c1228a171309 0x24fa50bc2ad130b 0x26164c283f987f2)) (q (w 0xfd453a88f9055a 0x174c30340d181a2 0x134c38c43f5936e 0x1aec4db45d38d86) (w 0x11bc12646bb86b6 0x11be14489531376 0x29d631584090c3d 0x10e253bc2190d75))) (q (q (w 0x1ef425984eb009e 0x15fc2c288af0fe6 0x1024052884b0e2e 0x273438e86ed0c36) (w 0xb040b38674809f 0x10e42eb85870a92 0x5c4b488690eb2 0x16541c687d8814b)) (q (w 0xd441ab83531412 0x186430786230c56 0xaf421c82110426 0x15f42e582c11096) (w 0xd743e0884a8fb3 0x59c53cc60d0f83 0x14fa3ecc7d90ebe 0x19d430b816706ba)))))))) (q (q (q (q (q (q (q (w 0x25a408a80a50fb2 0x1d6440040a5802e 0xdca3ecc01710d2 0x1f6448184990676) (w 0x7140f081e502be 0xaac0528a1b051a 0x1a22052c01712d2 0x1bd416c433b9352)) (q (w 0xd2c42585bb0652 0xe4c2d4857d07b2 0x15143af82c905ea 0xd740b388e10af6) (w 0x100c53a833b1422 0x1364218804f014a 0x200600b89690556 0x2940f2840302bd))) (q (q (w 0x10bc09d870f051a 0x7fa052c2ab1002 0x20062be877104ba 0x188410b884b13da) (w 0x29433f86f30d92 0x3440b680fd12d2 0x67c0858111002e 0x1c9450d8558814b)) (q (w 0x10e44db811506a2 0x16143af87bd02ce 0x105c04a88950afa 0x1c3c395867b0cba) (w 0x95c2d841118dde 0x1fcc3de849f02a2 0x15fc2c285d30a72 0x47415188950672)))) (q (q (q (w 0x19e437686ff0cb6 0x95e26c89cd0e3a 0x1ef445283470871 0x22542be85850f8a) (w 0x254344867d0c9a 0xa8c3a7434792f6 0x17c0a045b18cca 0x7cc4a988e18166)) (q (w 0xd442d8849903ce 0xb0421c82910422 0x15f42e582bd0f12 0x12844e786849353) (w 0xfbc15183390626 0x1a2433e864d114a 0x26a43af87c502ce 0xd5c51a49a9822a))) (q (q (w 0x26dc21b838f062a 0x134c20688a50872 0x1d7c40c87f30b96 0x195c35f81670a82) (w 0x1bac37e86750de2 0x4541a389a90dea 0xd5c21c49a989b2 0x16dc1ca87bd07b2)) (q (w 0x225427f83390b0a 0x193409082a3109e 0x1a2433686770cfa 0x2654049808d068e) (w 0x16c410882fe811b 0xaf43c482c10872 0x1cc2049c57d0b96 0x1e22090c665023a))))) (q (q (q (q (w 0x125a17fc9b70f7e 0x59a1a3ca1b046a 0xbfc1a386830242 0x136404680930ebe) (w 0x10bc12b89a91436 0x2360b680170222 0x172c1a389b70ded 0x25ec32b89570ebe)) (q (w 0x26a404686750de2 0x444217884704ae 0x2252046c01702da 0x10bc41c80950ec2) (w 0x19fc37987130cc2 0x64c04687210e82 0x5b407e810f014a 0xe62046c01701a2))) (q (q (w 0x24e00b88690eb2 0xe6a052c2f50b71 0x20a12bc67109a6 0x1a4c38a861b0812) (w 0x1b0c376871b0dfe 0x20e4e6871d0cf2 0x175c14685490c01 0x21a43ec8439038a)) (q (w 0x1d8626786288b6f 0x29743b047d986ba 0x1f663ec84390bae 0x7f41a581c51251) (w 0x172c36787e91026 0x85c21c84cb0bae 0x1f6430986d106ba 0x133c36347d992d2)))) (q (q (q (w 0x10244cac7351253 0x1d5426786d29353 0x20243ec89a9139f 0x5b4218880b0106) (w 0x20c217879a8107 0x3ac1a9858a8107 0x5a421c81170232 0xf4c3af87bd02ce)) (q (w 0x45e2be8585079e 0x25444a8417109e 0x1cac33d87290cba 0x1a54377870f0d8a) (w 0x1221e9c7010e46 0x59c0b2808f01ce 0x47444a857d0ebe 0x1c6c37f86930cb6))) (q (q (w 0x1c7433c86c30dda 0x45c44a4049939a 0x1a5c381865f109e 0x21da073c7350e5e) (w 0x1d7c3f9857d0b96 0xa8c4ab84d30a82 0x133c04a870b0cd2 0x242a073c09501ce)) (q (w 0x194c36881178546 0xd4c29540e781ce 0x10dc109829f853e 0xb04456889b0872) (w 0x255c3af857d0b96 0x1a843aa87370cd6 0x254073870d0e92 0x1a1c08b864c81cf)))))) (q (q (q (q (q (w 0x2024073852b8d12 0xf4c21788470092 0x20c0c9880b0093 0x3440b680fd011a) (w 0x247c2184083802e 0x12ec457408d8106 0xf4e269871901cf 0x21a438b83cd0b6d)) (q (w 0x85c52e85ed07a6 0x19e436186ed0c36 0xabc00b896902da 0x134c0738626879b) (w 0x1f0430940e78f82 0x5c07385b687a7 0x5c4b483d314f2 0x59c08a8a6481cf))) (q (q (w 0xd7421c85d70a92 0x39c33a86170b6e 0x1d12073c01712d2 0xf642dd82d909a6) (w 0xb2c194839305ea 0x175c1a5834d0876 0xf4e1ae8a5d0b5a 0x162e1578a510519)) (q (w 0x13f42c5815512d5 0xabc1e680e70806 0x5b404683e1033e 0x1f64404408d8106) (w 0x1062073c7e1002e 0x133c53041558e5e 0x11c452e85ed1176 0xf345388a62879b)))) (q (q (q (w 0x18ca1e6c40309fa 0x162e23885ed1176 0x13f41e6861314ba 0x1f8407388090806) (w 0x5c0b6819f055e 0x15f2046c083011a 0xabc42580e78f02 0x21c10b819f0cfe)) (q (w 0x23437987130c42 0x236041801702da 0x6c417184510899 0x21040ff834d0922) (w 0x15f42c187711026 0x8645388291057e 0x254536872506b6 0x1bbc38784310cf6))) (q (q (w 0x16de4a0896a879b 0x123422884e70976 0x11bc27c463388e2 0x10a2237c47f03aa) (w 0x11ba214c49906da 0x134c37c446f885e 0x11be156846e8f03 0x1f660c9816d079a)) (q (w 0x64c3ec846f0e41 0x8d44f88a6a88df 0x39c16047d9890a 0x22b61a98a3e81cf) (w 0x226c21c8437137a 0x16143af87bd02ce 0x27c427e491f8afa 0x1c94073821108ee))))) (q (q (q (q (w 0x250600b809514e2 0x26a620a84110b29 0x26a421c88ad086d 0x59c44d80eb137a) (w 0x16143af87bd02d2 0x250414882bd0afa 0x10c433d865d012a 0x1bbc38786c50e52)) (q (w 0x1c0439186950e42 0x1dac4ab40eb802e 0xa7c21b48ad8ca6 0x84c15e889b0872) (w 0x1d7c073857d0b96 0x1d0c3a681670816 0x1c1c09087310d36 0x10a214fc0950cca))) (q (q (w 0x10d42428a6b074e 0x13e41b6885a874f 0xdb623b87c909fa 0x10bc07384298422) (w 0xe9a4a0c017012a 0x250414f43a7846a 0x1fec00b842f14e2 0x26dc1d386f6853f)) (q (w 0x102c4ab875f0b96 0x195c33a897b0de2 0xa7e00b842f053e 0x210422a88731175) (w 0x15f42c181c51026 0x25410c82bf10b2 0x2506455816690e7 0xab414f49bd8242)))) (q (q (q (w 0xa44214873a853f 0x15f415e87890582 0x47404a81670ebe 0x1bcc330867f0e5a) (w 0x3ac21787e1053e 0x20c046819308de 0x20e068816d002e 0x20a046c4030871)) (q (w 0x21c07340eb84da 0x5b433d82ab042e 0x1874377819f0e1e 0x2622043c0d1002e) (w 0x27b6122846f887a 0x27c639484cb0e4e 0x254508c29101cd 0x1dc400c81fe946b))) (q (q (w 0xafc3d9857d123e 0x1c9248fc095146a 0x247c51fc2190fb2 0x1a54391870102da) (w 0x5c33d81930cba 0x6428589a894a3 0x7fc44d80bf0232 0x1d7c3b887bd02ce)) (q (w 0xafc3d9857d0b0a 0x28fc4d4c095146a 0x10c433d89f114a2 0x1ca404381930cba) (w 0x1a5439086ef0e1e 0x20c0b687010e46 0x21e07580d1002e 0x85c2048a111215))))))) (q (q (q (q (q (q (w 0x186c4e686790e3a 0x214251fc9690e36 0x1cd41ae8a5d0812 0x1e12428c7550c52) (w 0x16143de84391216 0x25a407382c10522 0x7140d8820094a3 0x9144e287dd0abe)) (q (w 0x299626586268abf 0x18ac48582910abe 0x25a407b8a51042e 0xfa40984a51802e) (w 0x1d7c02b8167017e 0xa442be801b10b2 0xb2407382c1106e 0x29742d6834d0696))) (q (q (w 0x294453a835d042e 0x5c4b4842f04f2 0x10bc51f88510742 0x4cc0054057802e) (w 0x28b40dd8131826e 0x132c39e82450fba 0x3dc02b88518e7e 0x85c0734057828a)) (q (w 0x5c4b4861b0cf2 0xca420285b8945b 0xd2c21c843b05ea 0x29742d685d7069a) (w 0x1cfc314873506ba 0x157a51fc70b0e8e 0x85c532455f81ee 0x5c4b4855f01ce)))) (q (q (q (w 0x1cf2528c3a1055e 0x294451f4a658996 0x3f402b82af145a 0x10bc075808302da) (w 0x5c0438969033e 0x454506405781a2 0x55c0b3810b01a3 0x201c2eb82450a92)) (q (w 0x19d40b684090872 0xf92085c42f0de2 0x132c0b386f9022a 0x20120abc5d70a92) (w 0x100c27e896b048a 0x1bf43da81570872 0x185c33a835d0216 0x15c37986ed0df6))) (q (q (w 0x9e40b6819f12d2 0x20c04380eb002e 0x196c08b871c80af 0x10bc42387130e36) (w 0x13bc25088768217 0x1fcc2be85cb081a 0x255c2a0875f1032 0x1d5439a86690546)) (q (w 0x45e423870b0e7e 0x21e42be81150f51 0x9142af8291057a 0x1ea6265866682af) (w 0x1d4a3dac90b0546 0x29943da88058996 0x211c04a811702ae 0x14ac33f4157885e))))) (q (q (q (q (w 0x10bc423810b02ae 0x7841a1885a8a57 0x271427e84f900f6 0x25ac08782ad0abe) (w 0x19e42658719048a 0x64c00b816d0e36 0x29842ac410f885e 0x10e44db83510e9a)) (q (w 0x102c4ab875f0b96 0x25439f87350cd2 0xab42af4343802e 0x1cc4156836c8f6b) (w 0x197c48f82110432 0xdb639786970e06 0x1d143a58429123d 0x132c4db869d0e12))) (q (q (w 0x1ea44ab875f0b96 0xdb61b682ad012a 0x26a410c8a6b0e61 0x1cbc34b87030cbe) (w 0x2543da836d0806 0x102c3d44429885e 0x2543da836d0852 0xd0c3da8a65085e)) (q (w 0xd0e00b842f012a 0x1a1c4c884cb0d09 0x5b4295810f0686 0x20c04380eb002e) (w 0x239a087c0570326 0x7fc1a886f70422 0x172c0d88439136e 0x15143af87dd0ac2)))) (q (q (q (w 0x132c4ab840b0df2 0x195c33a897b0de2 0x43c37986ed0df6 0x10bc07b80570326) (w 0x20c00b80eb010e 0x3bc517405782da 0x1b2431086df052e 0x20e18d84670e82)) (q (w 0xc6c0b684671461 0x21e02b831b11aa 0x2502075c4d50d79 0x43e14a80ef8236) (w 0x1b0c3388653012a 0x5c0b680eb09aa 0x15c18d80870326 0x1dca043c26d0fca))) (q (q (w 0x1dac0b483b5142a 0x179c38c436d86ba 0x1c44092865a8853 0xd7452f8772824b) (w 0x1c6a42dc16d0c2a 0x25a4266862906da 0x85c501436d82da 0x5c043831b06da)) (q (w 0x1334334436d80ae 0x21da46ac29510ef 0x15f43af81670236 0x2544f04877857e) (w 0x21de46a88771283 0x1c5a077c0ef0cd1 0x133407749918f92 0xdb40c988d51282)))))) (q (w 0xc6c00b816d0fee 0x21c2a3808700ae 0x1562077c0870ff2 0x21c4f4436d890a) (w 0x21e02b80ef0636 0x11b43e4890312b5 0xef88ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(10,20771215915279992755492794126762762269),(11,1425454),(16,109962371203209),(17,13355909257),(22,127558516916398),(26,1085497268139327633),(27,117660227911766),(36,41875712380230542576934599949252034584),(37,136905372827729),(38,139103053611165),(39,41875732722071243080692346321321189408),(40,1135024766727962710),(43,864793944470593689),(46,1990686),(50,15838961803),(52,981896331680506002),(65,41875022778305228305402149842394021919),(67,963875885051814041),(70,1585388571379499040),(73,594269253716439543481719332896),(80,1139547611231649980),(81,616566981956874076480680189984),(82,2434136767347830231678982065504280),(88,62871706699349633019265160),(97,8117414157133615882380),(103,16616891588724640790009755555990806549),(104,990894732896010267),(107,9335146994218279608473),(114,819738700904062999),(115,465521974451662895481014706190),(117,102266795909178),(119,1139543208688435344),(127,47525417885100442990887960881211252750),(133,76171477189141884970737696),(135,2398342459554523226126),(136,41875022778305529577630882861221797920),(139,41875712444595565273700229508111785998),(144,8855419025868774957083),(146,981870485908709403),(152,102814874558598),(161,136355549880529),(170,4421872330836653025046226767724572),(171,2810231490849639737237961247097016558704394271),(195,11806208973588706598929),(215,1819509228529057826),(217,1324087979945549830),(224,1188999232510689289),(228,163830319898634),(229,163831125205002),(236,102816284008587),(258,56826413428426639160983694),(260,794830349495662835124685733920),(263,11745411214),(278,12282364079),(285,817138956703450858333309304903),(298,517249969341432039186687935647780430217282),(299,1490974),(301,15237280853301016084503),(323,6936818042713054355603),(333,117659959410774),(335,2821381863449006470768126471806070015472033824),(349,2398346971951317467174),(364,14794739153262386675778),(370,9335174031210750632136),(371,1468220762355195910),(373,136349643120727),(375,794833976715789493584905240608),(382,1139544312226996437),(383,34155733486838174628306976),(384,16617155289764583561958757454873444358),(385,10551785325185745502233),(386,15168250022),(387,136353804386393),(389,963853889651286094),(391,16108036313),(392,128103306305670),(396,1486230763086635018),(397,117660630597718),(407,37480722248672668763619394),(411,15168282794),(412,4612208486566060326944),(413,1135026959375114270),(417,23112760225373430159885675589102644166976747077663),(419,1121528810917019793),(438,139104395853969),(443,12617998514),(445,12470512451469814947858),(446,7933050323380293140618),(449,134156727894198),(451,1089954680358510679),(452,96768768655499),(460,3579082725450198679584),(461,933918),(462,133605831188693),(464,991262),(465,133603280773303),(467,76473450403156908714459281),(470,16174891183),(475,10551929462364255281166),(476,66499000473371151367766155),(479,1121528812796051607),(484,871585959133831136440144814112),(486,5132066188548052477968982057803808),(489,22106550441386830860477188796066662830094258675726),(494,282280555275775397087943393298),(495,1094498968963268755),(497,136903761952921),(498,1094478076094898330),(501,13557522586),(506,34156139369260889183739936),(508,139102919286939),(512,170157800778040553344717729201773397532706),(518,12765709898993713274909),(524,2515266406971510306941989988876316),(525,129757540466892),(527,139103053766856),(529,73146875099735434166681735),(532,75264524394371850917789774),(533,96218677125262),(534,12987016787981636993041),(538,139104597450940),(549,136905641181350),(554,12322934001327489499150),(555,931039717331005828322908766248),(556,1621361843598065704),(558,132504641470609),(561,136355549823142),(562,136905506873545),(563,6715263414508770820127),(567,138555110088882),(569,33853944789819433242918946),(570,8892393617299508699281),(572,136355683942486),(585,15906709713),(586,76473745654662473696542925),(587,136905372827824),(590,16980541628),(596,8458542304514273450104985848602655),(599,12765583798204147130397),(602,12550758446),(604,13724918087124272185396),(607,968374537145409671),(609,1117027414004564156),(619,1837534626315943990),(623,1445681871819456526),(624,37782916796576830268604448),(630,117570471175457090184601610),(634,16980516894),(635,139104395854013),(637,148570638399438489150583685134),(639,14351864145614343323654),(640,37783212016548400826384464),(641,14499438098204019736582),(642,14647012050793696149510),(643,14020088509750865256508),(644,14942159955973048975366),(645,15089733908562725388294),(646,1842027226665910306),(647,3449143),(648,3023169),(649,3514655),(650,3547451),(651,3121439),(654,3252489),(657,3350797),(658,3481873),(659,3514641),(660,3547409),(661,41875712437177296537726540074258391072),(662,3350805),(663,1744450650320982378149293051691014),(665,3449113),(666,3547417),(667,102815814008966),(668,3416349),(669,3514653),(670,3547421),(671,1292586425543950368),(675,16644751456),(676,3547423),(677,7895909072372517560347),(678,14499591248083033849922),(679,3187015),(680,846779546028261515),(681,3186983),(683,3186987),(686,3350827),(687,330790187463094956475692423978975565701134),(688,3481903),(690,34155991687194967395319822),(691,3350833),(692,1139543209493790877),(693,3121473),(695,3383611),(696,3416379),(697,139104933011638),(699,15167873163),(700,3350845),(701,3579064710499651502097),(707,3547457),(708,14647165200672710262850),(709,8762627418072969889466519317299247),(710,3318091),(711,14942313105852063088706),(712,139102986543292),(713,2842959),(714,15052993570294320398402),(715,1139543212782420168),(718,1441187618846146589),(719,16174735535),(721,133605831123122),(722,100059182276625),(724,3481935),(725,3514703),(728,9298239962829606625341),(731,9335142502711602667702),(732,2434136767347830231678982132613144),(734,16174940305),(735,2842911),(736,1121523865732104345),(737,3514715),(739,132506319544525),(740,34155069322960886986653713),(743,8296213655892576140887563882962958),(745,16241836110),(746,23879015370781403396653070),(750,132506319397062),(752,8296213655892576140887563882840074),(753,12987016787981637378080),(754,15839346863),(755,9187573055919771295889),(756,279803768576604378913216659487),(757,34156139337730741036646417),(760,139104932995248),(761,106114684551325),(762,3449209),(763,2332724719933924086383570313297926),(764,616566981956874076480680198176),(765,995415378108162204),(766,626454483561325360477209231392),(767,29319698112917294823981078),(768,1288114707726852110),(771,13577312604388730871887),(776,10551929453568162258958),(793,61149619872301630414964146494860304432),(808,106115489857681),(823,132506990485670),(837,1121529913046376658),(849,1121529913046393045),(850,194068164771872),(854,9335137998562219237521),(855,132506990543041),(856,1121528813534429337),(857,1661881594719895584),(858,1121524412534620214),(860,16309387466),(861,34155991763780352463994912),(939,200119438647372),(940,8855301942176215605295),(941,12322934001327489499206),(942,16980344989),(943,3383583),(944,136349105971216),(945,16980394171),(946,1117024659184681049),(947,10551947470165694996502),(948,238048629882912),(949,157784281055264),(950,10551974489564368805902),(951,1139547611231649949),(952,3383599),(953,12986944725439260139551),(954,1292586425275514912),(955,29319698112917294823948302),(956,166580374077472),(957,119311240405195),(958,1508768004556062768),(959,102816082608270),(960,133053792387127),(961,9335147008512400974026),(962,1134986279256858705),(963,103366643761179),(964,1441214007527989280),(965,8855419025868775497821),(966,225322920576877649162462814222),(967,6309538610083787038752),(968,10551947470165694996494),(969,86441775180659589822799886),(970,1139544311555875029),(971,16644489303),(972,122406174417886809864421391),(973,16644751542),(974,226503757791264),(975,1094477525801844870),(976,124809200476250),(977,1441220604597854256),(978,8296446400106786553870087828602914),(979,16174669963),(980,133051376934940),(981,15167774859),(982,1654961),(983,9335174030101909610528),(984,1139547611231568050),(985,19647258394216945615552526),(986,344406134985542801518377673047533060087822),(987,139104933011676),(988,1715924790516776992),(989,1121530463808848073),(990,3514721),(991,2892097),(992,29319845682384427888672785),(993,702640713217220636),(994,3383643),(995,119860794843274),(996,139104395854000),(997,963870386016665623),(998,1441249191900184608),(999,247613398103517356856889901090),(1000,139102986444960),(1001,100617126535338),(1002,29319845722916825407553568),(1003,2398346971951317434382),(1004,1139543211574255761),(1005,138555109851260),(1006,1094477526070509718),(1007,12214804558),(1008,16644489294),(1009,102816082436238),(1010,117660630564928),(1011,14362787870),(1012,3547439),(1013,106115489980576),(1014,139101174358176),(1015,138550679928919),(1016,100617260753046),(1017,3416445),(1018,14315123807345938333762),(1019,136353804664890),(1020,16644751390),(1021,16644489246),(1022,846779546565206150),(1023,103366643826827),(1024,11843057419692470886414),(1025,102816149790886),(1026,138554706460793),(1027,136355683762240),(1028,136352328237120),(1029,16644489312),(1030,133055269830720),(1031,16309387434),(1032,19647258394225192422604814),(1033,3383631),(1034,29319698112943136232964110),(1035,29319698112943135964528654),(1036,3416411),(1037,16309174450),(1038,1135044010932404336),(1039,1139547611231748312),(1040,132505379938449),(1041,1292577078822617102),(1042,2398346971400957583377),(1043,1139543210634641553),(1044,139104395731104),(1045,29319661219454985995280398),(1046,127556637876399),(1047,100617059385486),(1048,1134992872366907451),(1049,8929061886975671803965),(1050,819708462857895969),(1051,2398292919958622093326),(1052,981870487116439579),(1053,23878056036510077672480790),(1054,1139523416203935892),(1055,1085495068109471920),(1056,3481969),(1057,1878069771875614780),(1058,175933739245600),(1059,138553096110173),(1060,1654973),(1061,1441187618040840209),(1062,2398292928205429145614),(1063,4612122915974116802589),(1064,9150427334306107146336),(1065,136905372631185),(1066,8965941876972687024262),(1067,247607957051741242705001398278),(1068,19647258394225192691040270),(1069,30907816726501532976249720668873416735),(1070,139104597450972),(1071,34156139369243293977493518),(1072,12766061180315008196639),(1073,11585073225236054728730),(1074,11812593830),(1075,86441553765684210439553055),(1076,131951059804241),(1077,1080959577744744497),(1078,102266796662923),(1079,7084252354570109820987),(1080,100615380688935),(1081,279803768244499927495080149023),(1082,9298280542513307254996),(1083,5030423845294406222871223085563935),(1084,12550815898),(1085,131946831798302),(1086,16309108906),(1087,118209782145162),(1088,226503757889568),(1089,1292586425544015904),(1090,29319808829410534100279318),(1091,10551929440923711389721),(1092,7674638256169058181262),(1093,2028466290842674116885172300431366),(1094,1855551770315710493),(1095,7896044221049846505558),(1096,16376553682),(1097,16712081584),(1098,1441220604597633053),(1099,136905372598448),(1100,9297978704020017471542),(1101,12987052816778052313120),(1102,29319698112917294823981070),(1103,12323487984213897633806),(1104,10551803340134145040406),(1105,62871522110311706454532236),(1106,12765709902292852490266),(1107,29319845736440270149648410),(1108,1851594),(1109,157784281153568),(1110,3691784812662321771987334531899406),(1111,136905574195416),(1112,1585381974309830688),(1113,1094477525802115206),(1114,3894673301228877683573135021629472),(1115,14020088505352482938909),(1116,1085495067505336465),(1117,111225344855148633803726895),(1118,123615100291544634567647238),(1119,16980541660),(1120,1562802403186180128),(1121,1441220604597805088),(1122,10551929453568162258970),(1123,79172421288017),(1124,1117024664151457990),(1125,235299850911776),(1126,1139547611231781084),(1127,16644980823),(1128,12765561280205473407007),(1129,9298276039463033012434),(1131,117269494144196338226946082),(1132,124259176595590),(1133,136905372827856),(1134,10551893412126692425745),(1135,24181431293125797785845774),(1136,4422080329850899015947756206391432),(1137,111228259463236327041671215),(1138,9335137998563628777648),(1139,16174940336),(1140,1085463728873496722),(1141,33853944789823832900304962),(1142,16175136944),(1143,4169432579004432777248),(1144,9335169527061367455956),(1145,122407096840658888262115334),(1146,14362239072),(1147,29319845722916825407553565),(1148,1785943),(1149,139104060407965),(1150,1441205211435073561),(1151,132506990485703),(1152,1441187618846318624),(1153,132506990485680),(1154,1139543212715016363),(1155,136904366022857),(1156,16309387453),(1157,37783396411922745173442592),(1158,1990858),(1159,139104395952316),(1160,133606502277338),(1161,29319845686869884500394006),(1162,139104395927753),(1163,122105197422654854925770786),(1164,1139547061408899260),(1165,12617998490),(1166,12953542810),(1167,139941066485911588726433422503697942999701344047325213),(1168,9298280542513307254985),(1169,1085497266528592017),(1170,8929061901822569136274),(1171,792729752825897095),(1172,119858982232154),(1173,136903762043084),(1174,103366643802266),(1175,9298280542513307295960),(1176,9298280542513911275736),(1177,132502896590990),(1178,124259445063818),(1179,16980345034),(1180,106113610784913),(1181,1441220604597854240),(1182,96718677547955175890878481),(1183,16980345019),(1185,1089974476467519658),(1186,9298280542512233455817),(1187,70427603630808318149271692),(1188,842273746773524627),(1189,136905372336209),(1190,6715317473098133643318),(1191,12550643866),(1192,100065759387672),(1193,103366643761299),(1194,15839346865),(1195,10551947455322220896270),(1196,702614870398582801),(1197,114912589840528),(1198,8966135548799832473746),(1199,1017922379652120710),(1200,15167774855),(1201,163424407160150178755680223238),(1202,76169411027717489888600151),(1203,79170139185167),(1204,9664061455),(1205,139104127246514),(1206,34155733468823776722681870),(1207,702630267789516861),(1208,102265051004955),(1209,14362083383),(1210,12987070831177165439005),(1211,16175087786),(1212,124257364689050),(1213,105557411618831),(1214,8929021365024385925136),(1215,846779546095444138),(1216,103366643810479),(1217,1139547058120122551),(1218,9335169514413762240695),(1219,15168053418),(1220,1135043461848514738),(1221,138554908754131),(1222,16309076134),(1223,1139543759182545066),(1224,1139525066746101838),(1225,16980394159),(1226,136354073067610),(1227,1134992874514653275),(1228,9150287705671201398812),(1229,9150566928848098377817),(1230,837755298839748666),(1231,102816082534554),(1232,1089950282312196177),(1233,12986944725439192760337),(1234,124256626532487),(1235,1139547611231781052),(1236,139941066485911588892586921976812427112677226582368285),(1237,1139540462124204220),(1238,819684821075894287),(1239,15906332847),(1240,16175087791),(1241,117112015749264),(1242,15906234534),(1243,12987016787981905813536),(1244,65289410570967669760229521),(1245,8043694750228364476572),(1246,4868318093885768655957208355561486),(1247,1012654900665982928595003260938),(1248,1085463728873414798),(1249,102815746990234),(1250,1094478076094898346),(1251,103915594236043),(1252,648580472037040158),(1253,103366643802259),(1254,14429143118),(1255,138555109589116),(1256,981870484633411611),(1257,86446239585456102966550542),(1258,139104932995265),(1259,963870386016215063),(1260,963872585039691799),(1261,79167052046361),(1262,279803768724178316658479456278),(1263,12322780866295170981919),(1264,16643711054),(1265,52780920479773),(1266,6442835983),(1267,103915594268838),(1269,118207768879242),(1270,1135043461848195255),(1271,16242098231),(1272,9298276023517496926294),(1273,869298093920878737),(1274,6936818045462236225706),(1275,1099011913835569335),(1276,1139543210836107409),(1277,15906300079),(1278,1067467471634702478),(1279,86441553675605619815735313),(1280,12322825909438941618190),(1281,136349106233360),(1282,117660629778465),(1283,122408351372412926619615298),(1284,123617277192009961460531234),(1285,123315045737123898500644930),(1287,124259512172683),(1288,463009221988019936151711506446),(1289,1002768005516987078039959044162),(1291,1139547057717436570),(1292,1414224295198343194),(1293,15906332826),(1294,963823652342865937),(1295,20771215915288153484462596383238602758),(1296,212947450041573385342862573574),(1297,6493907013966452818001),(1298,7895909093815544946774),(1299,10551893420373096783898),(1300,29322770560242089627958363471587581826160243736608),(1301,54104042550657984898613279),(1303,19647258389713345988182033),(1304,12214599767),(1305,2312442309725920209139147519655954),(1306,463013453376021087289417662495),(1307,3200327097113337261698534762414663941807669274),(1308,96768768655375),(1309,16309133482),(1310,13758972091),(1311,337596332369420209243293271667076495507470),(1312,16241836119),(1313,117660697673881),(1314,702630266581557309),(1315,15168151722),(1316,15168135322),(1317,702630267856855070),(1318,16712081597),(1319,133051376656412),(1321,139100771729547),(1322,1116995524207468631),(1323,139104395591761),(1324,10551893420373096783894),(1325,86441406191725022686732313),(1326,1950094375933706257),(1327,1589806405744066577),(1328,1139547061072363632),(1329,1139541007517220880),(1330,16241336416),(1331,16980074650),(1332,9335115471218233794738),(1334,1139547611097424059),(1335,8855256863844516618294),(1336,626454483561325359927453409312),(1337,129757070311563),(1338,9298140877039728304144),(1339,279805884528888647386187292704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082519,get4 s2082519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10241e9876f0dd1 0x1b7407e87c10806 0x9b435e455989b2 0x10bc1d7855911ab) (w 0x10241cc45598db2 0x1244371494182da 0x100c1e084dd0f06 0x10e437282e30626)) (q (w 0x17b4265834d0696 0x29741e185ad0bae 0x3dc4a086e910b6 0x156437384cf0d7a) (w 0x1b7430a821706ba 0x25a4217816d0db2 0x15f44254559833e 0x186c3c987838ebe))) (q (q (w 0x21ca42dc969139a 0x250639b8731052e 0xa5c517825d1049 0x219a412c6c70e6e) (w 0x209641287838f06 0x1f04201876f07a5 0x162c44f43d389b2 0x15142a481c50b52)) (q (w 0xf4c36388670f1a 0x3f410b835d104a 0x162e14b8a3687a7 0x189c2c585730c55) (w 0x1864097886709a6 0x216c1e986130c3e 0x13644b4842f075e 0x5521e9c01704da)))) (q (q (q (w 0x1dcc1948155879e 0x16b42eb834b1136 0x1cd438187c114ba 0x147429043cf86ba) (w 0x10e4198806f0382 0x172c05680ab03fe 0x1d7c0e385250ac2 0x219c3c6857b0a8a)) (q (w 0x209427483cf025e 0x184a056c21706ba 0x10bc42d80ad0ec2 0x136c3b940ad92d2) (w 0x103c20987bd1452 0x24f4244890b0b0a 0xd7439b8941052e 0x5520e0c7030e5e))) (q (q (w 0x226c21c87730662 0x14942e581558156 0x1c0c1ae85450ebe 0x149c3de8154838f) (w 0x7f20aac70306ba 0x16142b182bf04f6 0x13a40e3816702aa 0x55610b87350382)) (q (w 0xa5c25441c18f06 0x256c35c41c78ae2 0x18ac53189030932 0x84410c886b038e) (w 0x15f426586270582 0x18a443385410ebe 0xf4c42d81c10c3e 0x25a4217816d0ab2))))) (q (q (q (q (w 0x67c0a28057002e 0x134c39e41c7810e 0x1e0c31043cf8ae6 0x71c36f87130e5a) (w 0x10bc02b801702da 0x21143e441c7810e 0xd44371888d0dd2 0x15f42e58439136e)) (q (w 0x2544ce89570ebe 0x12a636c86dd0caa 0x15d415f81f90501 0xcb418041f98b0a) (w 0x10e421b83970176 0x1ef40a881530ece 0x102c0fc853b0a26 0x2734092865b052a))) (q (q (w 0x22437f86930e2a 0x2ee217808f012a 0x30419684a31465 0x9fc21c8437071e) (w 0xa5420584af02a6 0x1c544e681250cb6 0x197a092c42f075e 0x274c3af857d0b3a)) (q (w 0x19aa0a8c42f0176 0x134c333858b0ae6 0x167426c86590ca6 0x9b40a9c75f0afa) (w 0x2ec4e98151025e 0x492140c42f002e 0x150440c85710a72 0x2ec4e9875f0b96)))) (q (q (q (w 0x133c3344125885e 0x84452b43018ca6 0x21cc15f8439137a 0x12418082950816) (w 0x274c3af85cb0afa 0x10dc18a8a128093 0xe5e44d88d1065b 0xe5c20384050b1d)) (q (w 0x240448b43979136 0x198c3278669072e 0xb042ce84db8cb2 0x172c1408151024a) (w 0x15043af88190afa 0x5b425480bb13a6 0x21c2178057002e 0x22aa05dc1c70326))) (q (q (w 0x1cb43308867052a 0x64c05d86df0e26 0x15c00b816d038e 0x1a1a05dc087085e) (w 0x9b412b41c78742 0x2ee05d8281838e 0x100c204875d0df9 0x185c0cf835d0872)) (q (w 0x1bc437686f302da 0x286443e419f885e 0x132c40383dd0182 0xb642dd83d909b2) (w 0x10e421b8357071e 0x102c09786eb0dea 0x12bc4688313062a 0x67c0c986570816)))))) (q (q (q (q (q (w 0x1d7c2b888190b96 0x25ec37887910a82 0x1bcc36a86750dda 0x21c1d7842f0176) (w 0x3f40b68057002e 0x21e0c0846680af 0x22b205dc26d13c1 0xcac47540c18302)) (q (w 0x7544a1419f89d6 0x16dc27e42d98ae6 0x8d4444432b8142 0x1d7c2be8788871f) (w 0xf6626a86c28743 0x74c14643dd8e1e 0x12be03b815c88cf 0xb0228ec5371385))) (q (q (w 0x1c0a04527922e 0x1e242d84537800a 0x2ec387453b857a 0x2943b940bb87ba) (w 0xaac23340a5869a 0x119e09d894e87bb 0x132c31445598862 0x105420880a48b17)) (q (w 0x29743e085ad0bae 0x1c8c30e865d06ba 0x60407e80870e02 0x156405d8017012a) (w 0x1ec452040a589b2 0x16de20b86668823 0x25322ddc1e7092d 0x19660c088b509aa)))) (q (q (q (w 0x1d7c30882ad0da5 0x60414882bd0afa 0x20ac4a586cc8ec3 0x39c108821909aa) (w 0x2540c086590ec2 0x2942ac80bb002e 0x19641e681108cb3 0x156400b8181014a)) (q (w 0x256c24c40a58f36 0x9b405241119206 0x19a444a8754879b 0x59c3af857d099a) (w 0x261232cc181022a 0x15f432c82bd0522 0x60408a81670ebe 0x21e232cc017012a))) (q (q (w 0x2941e6865914aa 0xf3605d84310ab2 0x19660c089a9123d 0x85c39287d90c39) (w 0x1ca44f886590432 0x1c8c34a865d04da 0x156405283cd0e02 0x29600b80bb0862)) (q (w 0x23b205dc29103e9 0xf6418d43cd846a 0xf8c4dc4559814a 0x3540618425009a) (w 0x12ba06ac077056e 0xd4441544af856e 0xfc16082110172 0x1dc04a81810016))))) (q (q (q (q (w 0x1354537882a807f 0x15f402b803e8cb3 0x25408a81670ebe 0x6040418139026a) (w 0x29418d85590862 0xecc0b4403f802e 0x204c3de834d0ee6 0x15f42c283510ebe)) (q (w 0x7a408682bd0172 0x6040ae815b0522 0x60432c410d80ee 0x254086841d10a6) (w 0x20c01f80170862 0x156400b818100ae 0x104201fc0a50636 0x12bc09a83fd0496))) (q (q (w 0x10c401f8421010e 0xfe052831b00ae 0x1a61a280c300d1 0x20e15b84250b21) (w 0x194a01fc26d007d 0x25407584d5021e 0xc6c0c0801707b2 0xfe136803f014a)) (q (w 0x21e04a8181106d 0xa5c3aa8421095d 0x1f54201810c8187 0x1dac0b381150186) (w 0xd743148087076a 0x2540c088771056 0x1d52043c0170e36 0x1d3414b80c3890a)))) (q (q (q (w 0x145c12a40eb8432 0x13441da843302d2 0x178450584e0821b 0x43445581670256) (w 0x11c407580c30302 0xd441a983570932 0x84410c874d1056 0x1a7c38d8095010e)) (q (w 0x1fdc0c0870b0e8e 0xd444c84087802e 0x10c426680868187 0x15c052831b007e) (w 0x11c40ea880e807f 0x1bfc1b08255010f 0x29617d87190e2a 0xd44052838f0e2d))) (q (q (w 0x1fcc3de84370872 0x39c2bf858500f6 0x196c26982c1009e 0x5c38e84090546) (w 0x1b0c4e683e10302 0x1ec073404f8522 0x124c0f68093016a 0x22bc273840303e6)) (q (w 0x1c6425d80a1134e 0x15c148804f09a6 0x1b0c1f08181002e 0x29438b404f807e) (w 0x10242fc87d50872 0x16143de857f0fe6 0x18cc4d34093857e 0x12ec45782ad0e2e))))))) (q (q (q (q (q (q (w 0x1c6442080930e3a 0x13c15f84d30b06 0x1b0c4e683e10302 0x134c214404f807e) (w 0x86410b87170c36 0x5c361804f0422 0x200441b404f84da 0x604052c2c10127)) (q (w 0x60450840eb812a 0x17e4366410d812a 0x1b1c204810d10e6 0x43600b818101d6) (w 0x1b4c06082af01cd 0x10bc0c080eb0d8e 0x5c217810d012a 0x134c2f387328183))) (q (q (w 0x1cc4087c61f021b 0x4d601f842f0d8e 0xd4c1ab847304a9 0x1fcc2e584370872) (w 0x4e620485410ebe 0x5a40b3812d09d9 0x1c1c46b81398272 0x2540c087430d36)) (q (w 0x56e15082130432 0x172c12ac94b0871 0x1ef412a42fb8ebe 0xa340e282010ac6) (w 0x5a40b3825d022a 0x604269815b05f6 0xa4404a84090422 0x1b3420482fa82b7)))) (q (q (q (w 0x59c08a891a84ab 0x604148815b04aa 0x56e04a82190422 0x82414682ab0241) (w 0x15f43b88201038a 0x59c12e8115057a 0x2540c088ab02d2 0xaf212ac2190422)) (q (w 0x95436682098412 0x10bc0c0840902b6 0x12620adc2190422 0xaac33542559436) (w 0xb643a742fb855a 0x126c3e4881c85b3 0x1d7c2e5843906a2 0x23b4195881c868b))) (q (q (w 0xcac20183448657 0xd44046434585b2 0x1ef416c82550656 0x5c12e82010ac6) (w 0x93216cc28d038a 0x194c21a84bb01aa 0xb6436986cd0c26 0x255c06d81150516)) (q (w 0x2541a2816902ce 0x255c17d40d5802e 0xa4415e857d0ebe 0x60409a815b01aa) (w 0x85c10c8211012a 0x15c01f804f0182 0x12ec21a404f802e 0x13e136804e8183))))) (q (q (q (q (w 0xa8446b84d30271 0x1a7c3a3870b0302 0x84c10c871b012a 0x8440c084090412) (w 0xb8206ac2190e9a 0x1ab43a8848301ae 0x4d636884d308ba 0x1d54314829f055e)) (q (w 0x8643a680d5042e 0x1cd40c080eb0422 0x5c01f871b085e 0x39a09cc04f0da2) (w 0x19a4155871b012a 0x1cd40c0876b12ae 0x56e38d8095085e 0x1654238839509d5))) (q (q (w 0xd441a983570932 0x1fcc2e58439086e 0x1472104c5410ebe 0x23cc145800d0486) (w 0x245c1048167022a 0x10241508a090a56 0x1a7c3a3870b09d2 0x1c6c04a842f0e6a)) (q (w 0x1d3410982110302 0xd0a126c2910432 0xa4412687550ad2 0x56c10c874d0422) (w 0x1c6c04a842f147e 0x4e407e8181075e 0x56e0278017007e 0x804126c0190a5d)))) (q (q (q (w 0x4b4094828d038a 0x1dc40b48167022a 0x3f415e857d0ebe 0x1cd434f870b075e) (w 0x96438d8095085e 0xaac156811685b3 0x254217815b05b2 0xfc09c81810e36)) (q (w 0x1f72027c04f002e 0x132c38c89c50f1e 0x45e07b81810522 0x4e615682ab0215) (w 0x6c415d81c5138a 0x136426587190fba 0x132c38c415b81ee 0x60408b815a8577))) (q (q (w 0x56e2b483a6822f 0x56c00581330215 0x4e4217828b0ffe 0x1c6412287dd0376) (w 0x186c07b84d90996 0x84410c82170e2e 0x60426786c3022e 0x11742cb86ac8217)) (q (w 0x4ce2178928822f 0x5a09cc03f009e 0x13a16cc181146a 0x226c19642fb899e) (w 0xcae2d587bd069e 0x6c0e282010ac6 0x4544798019051a 0x82448b816702d2)))))) (q (q (q (q (q (w 0x60420482a11412 0x84c1088291012a 0xd0e06b8116865b 0xa7c1a2c4cb0d9e) (w 0x13640c0832d0da6 0x1a3436582110522 0x184c10c86cd0d82 0x4e416c821705f6)) (q (w 0x5c027803f0216 0x4b4094824c85b3 0x1d7c3b8816703fe 0xbee15f87b30afa) (w 0xd121b0c4091215 0xd84369829f055e 0x84443986cd09b2 0x1b0417d82170c26))) (q (q (w 0x3f40c080950d1a 0x42c09c82d9099e 0x5c01f83af009e 0xa7e26587328273) (w 0x1d2a16cc18101cd 0x132c3848745065a 0x10bc14f82d90432 0x25414881810abe)) (q (w 0x24643a9432d802e 0x136419684cb0e96 0x6042af82d90432 0xb6600b80950522) (w 0x157c16c84cb0d39 0x5c0c080950522 0x6042af829e85b3 0xaac295429f885e)))) (q (q (q (w 0x132c39987b5065b 0x25426c8181053e 0x13c00b810b0272 0x80214fc03f085e) (w 0x285a0d2c1a50346 0x15f43af8167022a 0x13642af8805057a 0xb641b08017012a)) (q (w 0xab419642d98302 0x4e426c818105b2 0xfc02780170216 0x434398404f853e) (w 0xf4c07582110432 0x60400b82950cbe 0x42e21789cd0dba 0x3ac1088217021d))) (q (q (w 0x5c08588730e62 0x1b1c21789cd0302 0x10bc39a826d085e 0x139c24989fc8217) (w 0x134c38c84bb134e 0x30438b410d80f6 0x1e4c26983a10e32 0xa4414b871d021a)) (q (w 0x3063618181002e 0x1d9c086c25b1101 0x4bc0c081f90a26 0x43c4558792821f) (w 0x216c36183e10182 0x60400b86d90e36 0xf4c14a860a8183 0x1b8a087c1810c2a))))) (q (q (q (q (w 0x1d4a09cc6e50bce 0x4e414b874f0bce 0x84410c8217021e 0x43e00b80eb09a6) (w 0x43e08788990d79 0x8642b985f10e95 0x5c07584d30422 0x1ad41e6425b821e)) (q (w 0x54c1e98a710d9a 0x96c35e812f10ce 0x42c0608181021e 0x5c02b803f009e) (w 0x4d43a6410f8522 0xe8405687550422 0x219c14a829701d6 0x43c37386d10092))) (q (q (w 0xebc0c080fd0522 0x42c0608095085e 0x5c02b803f009e 0x43e09c8614815b) (w 0x43c09ac8ab10cd 0x3ac2698211042e 0x1af2087c181002e 0x21cc0874139826a)) (q (w 0xb82087c181002e 0x35c0e281539476 0x4bc27d845d0eaa 0x3543a886290092) (w 0x85c08786e70e9a 0x4e407584d30422 0x60407e80ad10e6 0x30404a842f075e)))) (q (q (q (w 0x15c01f804f0216 0x15a43aa4049802e 0xa4414a82970cd2 0x84410c874d057a) (w 0x219c3af876b0afa 0x12413686e70e36 0xfc0c080170216 0x133c35e4049809e)) (q (w 0x1b041cb8526815b 0x172c26786cb0d1a 0x15043af88190afa 0x1f7c05688670526) (w 0x4e2056c1330302 0x4cc05687df099e 0x7f2056c0170302 0x1dac0b3827b0ef2))) (q (q (w 0x1cc2060c181012a 0x3041088219022e 0x187c265873301ae 0xa5c0aa865f0e6e) (w 0x13640c08291052a 0x3064e68095085e 0x21640e287a112ed 0x6044398731012a)) (q (w 0x282c47587a481ab 0x1fcc4858413081e 0x3ae0c082bd0afe 0x35e06b882705c1) (w 0x1ef444d80eb0e6e 0x54422e82bd0b0a 0x84410b82130c3e 0x1cc4265873301aa)))))))) (q (q (q (q (q (q (q (w 0x1a5c38180c110e6 0x60436e89cd0e5e 0x9340ff40c1885e 0x4a4160857d0ee2) (w 0x1dac0b38169025a 0x9641d7818101fa 0x25436b868f0182 0x72c10040d58db2)) (q (w 0x6c00c832b0ac6 0x5a42ab88f3025a 0x82446b891702ce 0x60420482a11412) (w 0x3ae1098211012a 0x1b9407583430dd1 0x85c37186150996 0x12a406a82110432))) (q (q (w 0x1a3c36b86e10db2 0x2b4060842f0302 0x244206ac291002e 0x42e3ae80eb88fe) (w 0x43e0fd88710505 0x43c0e2847f101d 0xb042be87710ade 0x1c7409784cb0e32)) (q (w 0x43e0c080f7052e 0x1c5c26583430e31 0x216c08782110432 0xa440c081250e3a) (w 0x43e14b80170182 0x1c3408bc397122d 0x150440c86a10e92 0x604433875f0b96)))) (q (q (q (w 0x150440c81168267 0x604433875f0b96 0x1d0c1a18744822f 0xb2c2ea41398c46) (w 0x69408b41518592 0x136c099813902a2 0x172c26582110432 0x1dac40c85610afa)) (q (w 0x7042a085450ebe 0xa5c087809510ce 0x35409782950526 0x136421781810522) (w 0x13c02480ad0182 0x35a06ac017007e 0x185426586e508ba 0x1b8c3748211042e))) (q (q (w 0x254439836105f6 0x1a3c36b86d90952 0x10bc1d7818101fa 0x5c05680c104b2) (w 0x132c0858718815b 0xd8421781250e3a 0x35405681350302 0x1240c080170182)) (q (w 0x1b2201fc03f009e 0x13e26a804984da 0xfc39f8721007e 0x2b601f8721099a) (w 0x85c39d85e70c41 0x7d2060c2110432 0x9743eb40d588f6 0x25407388370522))))) (q (q (q (q (w 0x45412e816a81af 0x1fa42a4828d03fe 0x123442f85ed038a 0x27ac17683c081cf) (w 0x129414587ff0262 0xf84273802d094e 0x1cec04380e68217 0x254085845108b6)) (q (w 0x134c39e80170e26 0xaac36484cf0e7e 0x1c4c06b81730cc2 0xfc3648017015a) (w 0x1cfc060873c810f 0x352060c4cf09a6 0x21a06ac07703aa 0xfc36480170182))) (q (q (w 0xbea043c03f0dbe 0x1c1434c80fd1422 0x254217872d075e 0x35e12c80170e26) (w 0x5cc330826d10a1 0x2b407b803f01ae 0x35e01f80870dbe 0x132c39e82ab0abd)) (q (w 0x1b7c389809502ae 0xaac06a40e78e7e 0x9b407381730cc2 0x1cec10b86210422) (w 0x2b400b80d70432 0x21e01f86df010e 0x188404382ad02b5 0x84410c82170e76)))) (q (q (q (w 0x2b4217801701ae 0x11b2043c03f0dbe 0x75406bc47f0646 0x572041c42f0106) (w 0x1ae4488833300d2 0x1a8c170848100f2 0x1a621e842f08ca 0x211c25981730671)) (q (w 0x10f403483830cc2 0x1b2440584d30e7a 0x1d0414b827900ae 0xfc056842f010e) (w 0x15bc2be87a280af 0x1cf411c846e80d3 0x1cfc03484cb04fe 0x4bc3a0829704da))) (q (q (w 0xcda034c42f0e5a 0x10f435182e103c6 0x15c269873d08ca 0x2b403486c91016) (w 0x11d202bc087007e 0x10bc23d85bd087a 0x1e60f8890880d3 0x1cfc26580690e79)) (q (w 0x188406086c904da 0x15c10c82170e76 0x15e01f80ad002e 0x1a636483cf1015) (w 0x10bc23f891109f9 0x1982043c73f14ca 0xa4417d8173056e 0x1a412c826d010e)))))) (q (q (q (q (q (w 0xebc382869901fa 0x1cb400b8713012a 0x15c01f80ad085e 0x1214472836c80d3) (w 0x188410882190e76 0x1e45324087842e 0x304364826d0e7e 0x15c0348087002e)) (q (w 0x11e201fc017007e 0x17dc1f74057919e 0xfc140406987e2 0x1e63df89b6807f) (w 0x1972043c7ef0e55 0x1c1c3e740ad949e 0x11aa060c69b0e86 0xcd427e40e783c6))) (q (q (w 0x3de20d80e708d2 0xd7424c82350c2d 0x164c468410b86a2 0x1ae436a831308aa) (w 0x140419b847103aa 0x1bf425982e10812 0x1be42b983830d46 0xd6c48386bf09a6)) (q (w 0x1ac422886f70dda 0x1bcc1f384310b82 0xfc353897b0cea 0x1bc421787e4821f) (w 0x1e02087c03f021e 0xfc35f810f087a 0x45e4598336821f 0x43e01f810f1011)))) (q (q (q (w 0xfdc27e412584da 0x4d623480e70267 0x42a09cc1750cad 0x5461ad86f7090a) (w 0x55601f8125100d 0x10f423f813501ed 0x1bec26686ee81ef 0x115209ac03f024a)) (q (w 0xc4c37b88a50b26 0x55e21e887d12ee 0x15d418985c31149 0x7140f382830d72) (w 0x1b5411c812f02ae 0x3dc37e89ed1312 0x10bc33a897b0de2 0x1bcc0aa843d026a))) (q (q (w 0x1bb4092810f0d4e 0x134c338403f807e 0x2462087c68501ef 0x46c0b341258566) (w 0x19e44ff861a826b 0x2540ba89d282ab 0x1b74388867d0cbe 0x102c29f895682af)) (q (w 0x5d40bf860a82b7 0x7064b58a68834b 0x55a104c9c90d05 0x974309424d92ae) (w 0x7fc0b3816b02fe 0x13f20b5c7e90a92 0x2564306408d811a 0x25433941a5834a))))) (q (q (q (q (w 0x5d4450425b8db2 0x11ec08888488503 0xa7e12686548223 0x241407742d993a6) (w 0x11dc4148199058a 0x10bc0ba824c81df 0x16b42a4879b0602 0x174c126c0950696)) (q (w 0xd44189843d0ff6 0x16f40f1884912ee 0x8dc163826f0be6 0x44416341e38332) (w 0x211c29f89d28223 0x1fec3cb8037085e 0x1af426786e6858b 0x12641a882c505f7))) (q (q (w 0x6540b6896908f6 0x5c13781e30222 0xfc119803f01de 0x3be01f826f1016) (w 0x2bc199804106e1 0x50c2264041816a 0x9c00f80290172 0x21240208063013a)) (q (w 0x3bc0cc82c703de 0x130a00fc03f04de 0x1f82020c4f9087a 0x202c43487fb049a) (w 0x5c15888490626 0x1e6c21789948173 0x95c0ad83008223 0x202c43489690222)))) (q (q (q (w 0x2e4163816d032a 0x9bc0778017003e 0xb0c020401f807e 0x7c0f681e108d6) (w 0x1712020c03f04de 0xbec468812f02d6 0x273c21789950812 0x25a4108879b04ae)) (q (w 0xc4c020880b002e 0xfc13782310f5a 0x654163401f803e 0x203c4a140418552) (w 0xa9c02081d503da 0x21f2020c03f003e 0x2e60ea89431376 0x250c05c83ff10f9))) (q (q (w 0xa9c020891d03aa 0x198200fc01f007e 0x6c4226404182e2 0x152c36d40b988a2) (w 0xfc134801e81df 0xfe1538650803f 0x4460c0817b0c71 0x50e0c0818f0c5d)) (q (w 0x18fc31b88670c5d 0x65c328416b8c76 0x5ec118860882e3 0x1b40a7419582fe) (w 0x16cc1bd82d30722 0x22428280030a42 0x5ec0ba862c80db 0x18bc0c2864c829f))))))) (q (q (q (q (q (q (w 0xd6c3ba414f829e 0x9364f081e394b6 0x93612684cd0e99 0x2541ad811b1139) (w 0x18b4322863b0c6e 0x289a126c24d04af 0x7c126426981de 0x8cc061424d83ee)) (q (w 0x18ec4b880e30bfe 0x8cc3e440c38912 0x30c04a882b06a2 0x26140fb801f049a) (w 0x7dc00f83070862 0x1c92061c26b0566 0x100c1ad84fd090a 0x1d7c2e584370876))) (q (q (w 0x2544c180ef02ce 0xc1c15980c30e1e 0x30e0fb801f04d6 0x3be31d83d70e35) (w 0x14f44ab89ff00d9 0x10dc45385d70a92 0x102c26580dd01be 0x1c6c4b889cd110a)) (q (w 0x1b6434986ff0cb6 0xd6c3c5406d875e 0x1d7c2e584370876 0x95c036809505b2) (w 0x93621781f7003e 0x7dc00f806d0c75 0x10dc201890e80db 0x25416c875f0b96)))) (q (q (q (w 0x936217824d00da 0x182212bca610d5d 0x1d9412b83d713f2 0x56c4db835106ba) (w 0x1d7c2e5899b0816 0x2664077809505b2 0x7dc00f8983049a 0x9ac15980c3085e)) (q (w 0x30c13581c68187 0x30e0fb801f029e 0x93621884210eb9 0x95e3e8819710d1) (w 0x95a161c26b1305 0x95e21b843b0806 0x95c162c2330ad1 0x25a40b3875f0b96))) (q (q (w 0x1b644e6812f02e2 0x219c30f42d3856a 0x68c4b142d98c2a 0x86c24881ff08a6) (w 0x1b8c43387308347 0x1cd409786e685f7 0xb2c16c82fb0346 0xd2c06e80df00aa)) (q (w 0x21040b5816902ce 0x17443f485491026 0x95c43485d70b96 0xad40fb801f02e2) (w 0x934169842f012a 0x95e15a82c48347 0xf5c37341a38346 0x3bc0b58867058b))))) (q (q (q (q (w 0x100c49b42d39336 0x1d941a589b70626 0xad40b8825710d2 0x1d7c2d485cb01de) (w 0x3bc04a82d30a8a 0x93421782c30346 0x7dc00f825904d6 0xf5c30441a38186)) (q (w 0x10e4077835d0c52 0x654163424d886e 0x7dc00f81a302da 0x130a0d1c0c3056a) (w 0x17ac23884f900ba 0xf5c30682090d06 0x9ac343817104ae 0x7c31780c3056a))) (q (q (w 0x1832104c1a303ee 0x5b40c682c70462 0x68c317820904af 0x7dc00f80c3056a) (w 0x152429480fe8187 0x1e4453386d481ff 0x1bbc08a842f0de2 0x175c2a48a5b02ce)) (q (w 0x10e4201875c8347 0x44431c81510346 0x1bba104c1f7003e 0x82437642b5885e) (w 0x826061867512f6 0x10ec37883cb0569 0x18e40a8815b0346 0x195c0fb801f0222)))) (q (q (q (w 0x19d4376897b0412 0xb8c22640c38186 0xb9c01c80a882a3 0x185428f859b00de) (w 0x5c418a84ff0a16 0xd3406e80df025a 0x59c34786d70696 0x71c433809502d2)) (q (w 0x175c2948549028a 0x18320d1c5cb1026 0x5c416c420982e2 0x15240d1835d0412) (w 0x29d20d1c3e70bae 0x10ec21b835d02e2 0x15240b5420987ce 0x8240b5c5d70346))) (q (q (w 0x68e1f381f7003e 0x10dc15ac4090e39 0x5c40aa875f0b96 0xf9c47c81a30db2) (w 0x7dc00f816a82ab 0xf5c3aa416b87ce 0x5ac12641a38c96 0x3bc0d1840902e2)) (q (w 0x7dc00f815505d6 0x219c0e3415584d6 0xa7a0b5c5d70a92 0x19e214fc67304b6) (w 0x10c414f816b00da 0x10dc2eb854907ce 0xa7a036c3e7108e 0xf9c2eb816b0a92)))))) (q (q (q (q (q (w 0x152416981c682d7 0xf9c14e84f10c0a 0xb1431b429f9332 0xd4449187648587) (w 0x93421c89b708e2 0xb0c077816b053e 0x7c0d181f7003e 0x1b41f3884703ee)) (q (w 0x556135815500db 0xe4037c06f0151 0x166c28f82e7059e 0xd7445e84ff069a) (w 0xe6093812b01be 0x5c40b3816905b2 0x1a5c31f8703012a 0x5140fb801f0cfa))) (q (q (w 0x204c2eb85290a92 0xe430e41278b96 0x2540b8816702d2 0x19ec31e86950e02) (w 0x7dc00f8127085e 0x175c2948549028a 0x1c3a01cc5cb1026 0x5c430f4127939a)) (q (w 0x10bc0b8861c82d7 0x10bc36e416b82d6 0xd7421d80390fee 0x192201cc12702d6) (w 0xebc26687f914b6 0x5a20b5c5d70a92 0x18ec071817112d2 0x175c2a4816b0cf2)))) (q (q (q (w 0x21a411988e6853f 0xa7c21d835102e2 0x9ac0fb801f0072 0x10bc4cd403982aa) (w 0x9a433d429f860e 0x55e0938157085e 0x211c2178a250e55 0x175c2a4815684d3)) (q (w 0x221a0abc269086e 0xb1633c863b12e2 0x55c2eb854902d6 0x5ae0fb801f053e) (w 0x1f6c167c4170cd1 0x1c72169c3af099a 0x10da16cc65b082e 0x55c0b582eb85a6))) (q (q (w 0x7c0aa829f0072 0x18ba01cc26b03ee 0x5b4163819504ae 0x7dc00f803902ab) (w 0x10dc20487848073 0x10bc30e41958876 0x95e093835d0c3e 0x10ea17dc3cb1345)) (q (w 0x10240d1430190d2 0xf2c395424d849a 0x8cc12a432b8c96 0xebc1e484310276) (w 0xd44135830104ae 0xb3c3aa42558876 0x5c4169826884af 0x7c14f843704aa))))) (q (q (q (q (w 0x956135803903ee 0x1c720cac24d0329 0x10dc4cb84090412 0x254c18888e08413) (w 0x286c0f381f30a6e 0x8c41a888b90932 0x265c4db84390eca 0x654104817101de)) (q (w 0x7dc00f825507ce 0x1c6a0cac26b0072 0x59c0e342098576 0x9ac2a4891d022a) (w 0x25a401c81950bae 0x38c093417182e2 0x59c0b280950c76 0x19f421787f8849b))) (q (q (w 0x7c48e8115049a 0x175c135854903ee 0x1ea2126c039032a 0x454334828b048a) (w 0x132212ac16712ae 0x132c4fb837b071a 0x16d41ba871b0412 0x221420680dd0a16)) (q (w 0x18ec34986ff01de 0x224047865b0e3a 0x7dc00f8255012a 0xf9c21881c7075e) (w 0x1f142a48171049a 0x6542eb826b0b96 0x7dc00f81550072 0xa7c17581568073)))) (q (q (q (w 0x1b40fb801f02d6 0xe413582a70562 0x1b4158814e80db 0xe601c81f7003e) (w 0x1b60bf818d0c5d 0x1b4306817b0c11 0x3be4f0870e80db 0x55632281850cc9)) (q (w 0xd440abc1ed112d 0x1334415810b0df6 0x1bb44bd81e30dee 0x44431c842f00a2) (w 0x1460fb801f0cea 0x175c2a488670dd9 0x1443788409086e 0x19d408886d50dfa))) (q (q (w 0x185a028c1f7003e 0xd441ae86f70b7a 0x172c085c439136e 0x1bb420488670ebe) (w 0xf2c377842f0de2 0x1bf436a863900a2 0x7dc00f86750222 0x296a028c0c30072)) (q (w 0x1bbc37683cb1106 0x19d40888639085e 0x5720b5c1f7003e 0xa2c146896503ca) (w 0x10bc155813b0dde 0x102420b86f10cae 0x6ca0b8c6fd0806 0x7140fe8201037e))))))))) (q (q (q (q (q (q (q (q (w 0x140c155828d0aaa 0x37c32b8115025a 0x5a44ab8167017e 0x10dc2eb87e90a92) (w 0x1bc4375869104b2 0x7c31c811102e2 0x616061803903ee 0x222c2ca83530695)) (q (w 0x2fc06f812d0a16 0x1524409816902ce 0xf5408585d70b96 0x1bb44bd818507a2) (w 0x4440b8816b0de2 0x7dc00f86390cea 0xe437a86eb0d22 0x36201cc0510186))) (q (q (w 0x1460ac815d0752 0xe2061c54914b5 0x943ee410b8572 0x5760cb888e804b) (w 0x1d2a0b5c1971271 0xd74313417186b6 0xd6c3bb41858e32 0x152452c418d812a)) (q (w 0x11f415984fc832b 0x71e159849c837f 0x78e32a811d0db9 0x19ea126c4cb0c91) (w 0x105c3e1425589a2 0xf2c392428b8f0a 0xc34022429f8c8a 0x1d62022c0af016a)))) (q (q (q (w 0x96407240b583ee 0xaee09b83dc81cb 0x4920aec15d0635 0xaec041412593aa) (w 0x35611a80d48107 0x52167c441065d 0x5dc07f401582ea 0x35615580d481ff)) (q (w 0x213a169c3091289 0x5d40ad42eb8316 0xc061ae834a82b7 0x182a184c2dd1365) (w 0x1872186c61f0816 0x38c45043119406 0xcbe532873e865b 0xd0e341816f0cc9))) (q (q (w 0x118a1a2c2430015 0xcb43324361836e 0x19fa1bdc6450d06 0x1060d286210082) (w 0x696392837b0dc5 0x1912158c2b10fd5 0x5bc33043438686 0xe3e0e4828286f7)) (q (w 0xe4610581e50089 0xe5608881430ce9 0x33613380cd1249 0x74c1cbc2ad0519) (w 0xe9e35984908743 0x1c5a09cc1390ce9 0x77450743a9812a 0xf3e07c89488767))))) (q (q (q (q (w 0x4e40c581810c99 0x62e12383de8273 0xc8a1e9c1810d0d 0x230c2004335866a) (w 0xe761ce842687b3 0x182a072c0e50f95 0x4bc1f743dd810a 0xff6042862a87bf)) (q (w 0x1b432089db0cfd 0x1bb40c8861a80db 0x5bc33a44018e26 0x18b2208c6570c72) (w 0xd041ce441d82f2 0x24ea1a0c911087a 0xe7621c85d70b0e 0x2372024c0490e7d))) (q (q (w 0x2772210c35d0a7e 0x2342212c17b01c2 0x1072213c1811182 0xd6c398441d82e6) (w 0x278c33044298e22 0x83209cc1390de6 0x3ac1a04435845e 0xd0616d85fa81d7)) (q (w 0x114e33c835b0d05 0x11563c4851111c5 0x71a22ec19713e5 0x60c32641c78976) (w 0x60e208841d0c5e 0x19e2208ca450e39 0x19e2206c65b081a 0x249a20ec65b12ae)))) (q (q (q (w 0x6e422744658372 0xa444bf446f85da 0x9c2239c2bd0422 0x96c0fe4475803e) (w 0x11cc160425b8432 0xf4e1e9873e88e7 0x56223cc8350d91 0x134c3a84137826e)) (q (w 0x132c3684159899e 0x12060ac86cf08fb 0x99c25f80f90015 0x120e4e3855081f3) (w 0x5a246c77f002d 0x39433844938416 0x2140b440e593ae 0x127621787328937))) (q (q (w 0x1c641ad8913023a 0x43c333864701c2 0x27bc0cb81990e7a 0x1e22252c16d04b2) (w 0x562049c2190126 0x60439e44a784de 0x24e04a80928953 0x124412e81950bd9)) (q (w 0x189c4d0821b0aca 0x1cf20cac719012a 0x102c24e425d86b6 0x22ac08688a08923) (w 0x1b9433388330236 0x27bc3c8849c821b 0x12bc4cf86e4895f 0x1c6404288dd022a)))))) (q (q (q (q (q (w 0xca41c985b8895f 0xd2c3b9843905ea 0x1d7c2d485cb069a 0x43c04284af0a8a) (w 0x64c39e8627030a 0x133c12c87090e8a 0x1be407e871909aa 0x1d2a0c9c16d094e)) (q (w 0x293439e8847136e 0x7344c78943085e 0x73423985850f7a 0x129c37c8719021a) (w 0xbd60ac89ef04b2 0x5b40c983938d0a 0x125c10880a48327 0x254049874b08f6))) (q (q (w 0x9640c986b7021e 0x129c37c81590e32 0x1dc021419382da 0xa44176811302c2) (w 0x24bc1e082dd0756 0x138c4c584c70672 0x27bc1f084e90966 0x2604372404382b2)) (q (w 0x161c15e893b0522 0x26dc35d85d70422 0x22bc273874b08a2 0x1ccc20482f50086) (w 0xf8438c842f003e 0x129c37c815913de 0x10e12c810f0326 0x17e415e80790e95)))) (q (q (q (w 0xee203cc71902b2 0x1024333873300e6 0x4da089c403082e 0xa5c33386e500e6) (w 0x44c03c82910546 0x64c25386f90212 0x10c07a80f30016 0x5c2021c73d13de)) (q (w 0xc4c19184270f4e 0x744041846d0dca 0x10bc00f87330682 0x117c273810f09e6) (w 0x129c37c871905b6 0x10c3a9873d04b2 0x100c4f7815907c2 0x1cc026839280e7))) (q (q (w 0x12a03cc0430ea6 0x2543a5815b08ee 0x1e435b810f0126 0x107c02687330cce) (w 0x1be438c825900e6 0x10c3a9873d094e 0xab4086404b82b2 0x129c37c84fd056e)) (q (w 0x11fc02187530096 0x10e34280430ea6 0x1be402184a9021d 0x9c2021c259094e) (w 0x964021804b8572 0xf441ea859480e7 0x10e4204849c80f3 0x1d4c38c89ef06ba))))) (q (q (q (q (w 0x5a43af85cb0e7a 0x38438c808502ee 0x224a049c0430c8e 0x27540498627046e) (w 0x1be41b8809382b2 0x3ce12c810f00e6 0x5c4be84650089 0x3d6313807b012a)) (q (w 0x15342d085990475 0x103c20483d50b12 0xd341a589b70876 0x15143af85a90b96) (w 0x1292084c17b02d2 0x3d4086c1970b6e 0xc9419f873d0212 0x1d141a882d301e6))) (q (q (w 0x38438c84d50e12 0x24c3a580430c8e 0x9640ac8627021e 0x3ce3a980730df2) (w 0x25f407ac4650721 0x189c03d8095002e 0x228c4a389208213 0x25f44f981ef0227)) (q (w 0x109209bc6270df2 0x1dc333873d082e 0x10c32387190226 0x1d4c0ac80930e96) (w 0x4dc00b41138462 0x56431380430226 0x43439e41138df2 0x1d2c3a980f30226)))) (q (q (q (w 0x43c03986f90126 0x199a079c62704b2 0x129439e810d8922 0x24c3a589ef032e) (w 0x96408780730df2 0x11643ab86068227 0x5a09bc83b042a 0xb9c00e81370fda)) (q (w 0x15342ed85df0b32 0xca41e883d50b1e 0xd341a589b70876 0x1d7c42085a90b96) (w 0x1cf43b6817b0a8a 0x13a4089825d0212 0x133c384874501e6 0x191c070871909aa))) (q (q (w 0x1be4049874b0086 0x189c12c810f00e6 0x65c08684a481e7 0x175c2a4876d0212) (w 0x1cf40bd835b0876 0x27bc31380f30786 0x1d2c02186470e32 0x43c03986f90126)) (q (w 0x4c03740f384b2 0x148c2cc82e70002 0xf5419485950a9a 0x10ec4db814507a2) (w 0x1c243a2873d0336 0x4e1af809f0c8e 0x26dc24882b10ccd 0x13544f7873d0026))))))) (q (q (q (q (q (q (w 0xd2c3af85cb0a4a 0x5a42a285a9069a 0x10c32380e102ee 0x1d2c079835f010a) (w 0x43c03986f90126 0x20ea009c71904b2 0x1adc10d81950172 0x16a41a682e30026)) (q (w 0xd7c0bb81690a8a 0x1d2c079809f010a 0x1c6403986f90126 0x191c12c810f01c2) (w 0x8a443240138086 0x10e00986cf036e 0x1d4a039c1510699 0x86437c40938f92))) (q (q (w 0x1cf400986cf0216 0x2cc03b819c8173 0x1b3c13683868167 0x2ba079c8cf0026) (w 0xd6c38c40af833a 0x43604a834c8213 0x43e08a81c51385 0x59c0fe86670dca)) (q (w 0x1d7c3b889570f26 0x1b3c08586f90302 0x10e2089c73d0026 0x1e7209bc353080e) (w 0x1c6439980950226 0x42c37c8181085e 0x1a1439e80130d9e 0x2192089c0f30e4e)))) (q (q (q (w 0x5c0a2c1b7044e 0x4c36786f90216 0x208c3c841518e7a 0x1c64399868506b6) (w 0xf0403d842f05c6 0x191c0c7892b041e 0x1b940a8873d04da 0x1b3c1318261019a)) (q (w 0x1a9421640cd8026 0xe1c02186270446 0x191c0c780cd0e4e 0x1b3c0a8873d04da) (w 0x8ac2f840cd8026 0x9fc08d868482b3 0x20cc47e857d0ade 0x1d2c066883d0cce))) (q (q (w 0x93c06580c502b2 0x191c0a8873d0472 0x1b9400986cf04da 0x81c2dd874a819b) (w 0x20dc31382110446 0x83c342807b0086 0x191c0c7826701b6 0x1cf400986cf04da)) (q (w 0x6dc367415982a2 0x7cc0af41718026 0x3340b881588327 0x81404c8626819b) (w 0xd6c2fe82110446 0x23a4005874b0e32 0x734156828d1396 0x9b4323818f019a))))) (q (q (q (q (w 0x54439e80130d9e 0x1415687fc819b 0xbba0acc0130d9e 0x8a4160874b030a) (w 0x191c0c782110456 0x1cf400986cf04da 0x73c3e9417182a2 0x3340b880130d9e)) (q (w 0x1ec09a868482e3 0x199c2be875f105e 0x5c414882b711fa 0x3340e781590dca) (w 0x1b3c1368647031e 0x3360a8873d0026 0x4c36781cf105d 0x199c148805082b3))) (q (q (w 0x191c0c78895057a 0x287a028c1510e7a 0x10e406e80df07aa 0x1d7c3de849b0876) (w 0x1a14028857d0b0a 0x189c0d08719030a 0x56404b805f00b2 0x1c243a28009008e)) (q (w 0x191c0c782b90d3a 0x1cf400986cf04da 0x11e066875302a2 0x282c028c0dd0a15) (w 0x59c0b4805507aa 0x1a141a5843b0872 0x3404c8719030a 0x63c34e87090e8a)))) (q (q (q (w 0x1d7c03d81510e7a 0x16143de857d1026 0x34021809a801b 0x4c367826d0c8e) (w 0x3602380cd0ea6 0x81a021c243050d 0x734021800b004e 0x84433386e50522)) (q (w 0xb0444a893b057a 0x9b4323818f001a 0x54439e80130d9e 0x3602380cd0ea6) (w 0x34009882f0d9d 0x4ec4e1400d83a2 0x13743de843a808f 0xda416088ef0b0a))) (q (q (w 0x8a43a586270322 0x1cf410382110456 0x340db875102a2 0x360e880130d9e) (w 0x1ada02cc1810d09 0x542066c00d0226 0x175c2c381138582 0xea0acc73d0876)) (q (w 0xaf4129810705f2 0x146446b853101e2 0x6c02a84ff0006 0xd2c0b380bf076e) (w 0x1c6404a8a59021a 0x204c0ac82170426 0x172c2c385490a6a 0x1c243a2843b0bae)))))) (q (q (q (q (q (w 0x54439e80130d3a 0x24a001c00d0d6e 0x84400183510542 0x6cc100403b82a2) (w 0x1fa404a850900a6 0x154c2a48a59017e 0x80413d81ca81e3 0x155c07880010032)) (q (w 0xaf401d891711ae 0x4c34e87090e8a 0x1fa40a88213012a 0x3435b854914b2) (w 0x84444b403b8e32 0x10dc1ec809281e3 0x1c243a2803b0bae 0x3435b81510d3a))) (q (q (w 0xc38c835706a2 0x1f2201dc2110e7a 0x12dc22b40938422 0x282c503850d0bb6) (w 0x1d143a880930ea6 0x122439e869d0e12 0x54400686b70426 0x1ef421b88970127)) (q (w 0xec2c085850bea 0xc38c835706a2 0x24a01dc2110e7a 0x17d42e5843701e2) (w 0xec0b385430ebe 0x3435b809506a2 0x1cf4001871906ae 0x64029850a8077)))) (q (q (q (w 0x59c0ff81fd017e 0x2543af877114b2 0x1d4c505879d0033 0x1a74384874508ee) (w 0xd5c00686b702a2 0xec39e80030e32 0x1d4c46d88f08127 0x642ca8a0b071a)) (q (w 0x100c04981130afa 0xd4434e87090e8a 0xd4c1ab800d0d6e 0xec39e80030e32) (w 0xc35284368007 0x1a140a8873d0076 0x6605980b68007 0x1d441eb801f0c8d))) (q (q (w 0x34001873d092e 0x28242fc403b890a 0xf5c204875109ae 0x7c21786470e66) (w 0x1cf4009869d0e8a 0x33410980f30e4e 0x54400686b70006 0x24e26088ae8027)) (q (w 0x844009803b0ea5 0x236a001c003019a 0x2e40ac401382ae 0x3435b80030e96) (w 0xc3a5873d0212 0x2ce0d8884c8077 0xc3a580b90199 0xe01d800d0d6e))))) (q (q (q (q (w 0x37408180bd02c9 0x54402c8002801b 0xd6c40b40038e7a 0x1eb40f481328077) (w 0x10241f6405988fe 0x120c13081d8816f 0x10e15580428173 0x123205ec0390de5)) (q (w 0x24ca066c07b012a 0xabc05040f183a2 0x3ce24288fa8143 0x41e1ca81790de5) (w 0x212c2c287bd0119 0x1c4c200822b0d56 0x293424b83510c36 0x1bb4242801310a6))) (q (q (w 0x1674330408d8126 0x106a084c6f30dbe 0x2602086c4690666 0x86447741138456) (w 0x54611f86c28267 0xc120abc1d10855 0x744523415984c2 0x18b4071849a82e3)) (q (w 0x61608e830282f3 0x1c820c7c2a908b9 0x57433d865d02ea 0xfe502816d007e) (w 0xfc30e8a1d0e41 0x5762048436807f 0x25e04b89cb0015 0xfc38780950149)))) (q (q (q (w 0x2922052c67b0d8a 0x28432e4195887a 0x100c204840b0e56 0x1c3c35289b68143) (w 0x225a0cbc721007e 0xfc21c83510456 0xfc0cb87250d4a 0x1c8405280170f36)) (q (w 0x18740ed89c0832f 0xdc0b388dd00f6 0x6520d0c67b007e 0x15f43af81a1022a) (w 0x5c387803f0582 0x1b144f78037014a 0x6863b485ec814b 0x2334134813b0329))) (q (q (w 0xd6c201848f08e2 0x1e6c050871f0e1e 0x68436289ef006e 0x1c840cb80a50e4a) (w 0x89c4bf40a1807e 0x54a052c1cd054e 0x294016845f03aa 0x12f401b80a10dde)) (q (w 0x1b144f7843d0706 0x7c4407402d8f36 0x11940e687e3012e 0xb410882230c3a) (w 0x1b144f780a50dde 0x2934089402d806e 0x25c0168724812f 0xb614d80370f36)))))))) (q (q (q (q (q (q (w 0x137a01bc1ed101d 0x28610c8789012a 0x16520a9c3690871 0x215a0cac3c5078e) (w 0x40c0e1800f04a6 0x5a408282c1001a 0x3e21e8934801b 0x191437b818f003d)) (q (w 0x5ec0c086250cca 0x40e39d817f02ea 0x2372082c1730b39 0xb042be875f0f0e) (w 0x1c5c10389e70422 0x264312868302fa 0x90c00581b70efe 0x76c05286f70172))) (q (q (w 0xaf20b9c1b704ce 0x279c144400d801a 0x5cc1328263039a 0x197c468865482e7) (w 0x4bc371418f8c9a 0xa9c4fa41978e62 0x2c20d0c227039a 0xb0c2f140b18666)) (q (w 0x73e11582068367 0xe5432081070cfd 0x107c026814083b3 0x141a0a0c93f14ce) (w 0x18220ffc2bf0ad6 0x134400142058796 0x86e2858194842b 0x1cea118c4d10ddd)))) (q (q (q (w 0x74c0fa423b853e 0x19fc53b867483eb 0x19fc19d86830cf2 0x90e19d867e847f) (w 0x1bb4388821903fd 0x7fe38b871d0e26 0x1cea12cc96f0de5 0x25e212ec869118e)) (q (w 0x1120efc1df0aee 0x2122022c00500e2 0x18402f828d00c6 0x7b4032828c80c3) (w 0x7d2032c1d303d2 0x121c03a806b050a 0x674022837312b6 0x74c03082d300ca))) (q (q (w 0x914136826b0576 0x14ec05e40458026 0x286c53940618306 0x259a032c1d3027e) (w 0x18c1a783491446 0x7bc0f488490626 0x1c6057896680d7 0x1c40b3887b0699)) (q (w 0x45402f805b0f5a 0x74c035828d1376 0xb8c03282bb0306 0x1284206405b8046) (w 0x1c74208812703fe 0x4844db883880d7 0x8fc42380cd02ce 0x1ac02d844d08a2))))) (q (q (q (q (w 0x1940018215017a 0x1d7c40987c50f7a 0x5c030857d0b0a 0x984136826b0306) (w 0x91402280b90576 0x42c135832e808b 0x16e0d08245002e 0xdda030c1db08d5)) (q (w 0x3aa02dc05b054e 0x5b41584065885e 0x8ec1ad830a80d7 0x19ac09a868880e3) (w 0x126422940758dd2 0x10bc2a340af86a2 0x3ae085867e8173 0x211c159847f09f9))) (q (q (w 0x194486831311a2 0x10bc39684cb0e7a 0x4d42a088190a8e 0x190436f866102de) (w 0x48638980950e7e 0x132c189890d0e79 0x1884396812f0b92 0x4840b5806d0172)) (q (w 0x1cfc00f86df0e26 0x3ac085873b002e 0x16c0a2801704d6 0x11ec086849880b7) (w 0x10bc39e843d0466 0x9ac39f85470996 0x51400b810b00b6 0x5c3f1861280b7)))) (q (q (q (w 0x2e603d8095010a 0x6dc46c8961041d 0xbcc17b848a81d7 0x63c14e87368217) (w 0x15c440c827f07e2 0x4364e889d30a82 0xc12012c0270049 0x275404640278372)) (q (w 0x41e07e8106811b 0x182090c16f0659 0xd0c0d24061935e 0x5be0bf8420828b) (w 0x28e20bfc2b908a9 0xff434441838422 0x53c1bd8640831f 0x69602d86708343))) (q (q (w 0x1eac40781ed0415 0xe14237800b03ba 0x26220e9c891087a 0x1844c9800f10da) (w 0x10f44d8836103a2 0x12643e3846c80c3 0x11ec0e887a70456 0xfbc2df816683df)) (q (w 0x7fe4c3820a83eb 0xb7c217847b0835 0x1b7c2eb81b2841f 0x4343b484110b62) (w 0x6405a89691022 0x68402d80bd0046 0x6c400f8017108e 0x118c030815f0496)))))) (q (w 0x243d5857703be 0xc4c19181ed03e2 0x2324486837103e6 0xb74032805d041e) (w 0x1e5435185a30472 0x106c1bf84ab0756 0xcc2df085e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(6,29233222134314316329596799642261265991261227237386),(7,133605293899914),(9,16712081616),(10,2535548817783202240660741470543901),(11,1425454),(12,133605831139541),(15,1425561),(16,109962371203209),(18,1094477526070321287),(19,124258304254087),(22,14362787926),(26,1085497268139327633),(27,16308904106),(28,100611824025647),(29,34155733468823776454246414),(31,14362001441),(32,10470162465),(33,842273747042017427),(34,9298280512273448853643),(35,120409073991837),(36,84120693375030),(37,12215058497),(38,139103053611165),(39,136899466100823),(40,1012654900665982928595003195398),(43,16644980950),(44,16980336817),(45,1581239),(46,1990686),(50,16309264599),(52,57491443542417847953778846112267059206),(53,106114617417761),(54,10201727009),(55,45199187740554295383354310704821780488),(56,8855401009270236061777),(57,12323469967616364896270),(58,86447494099214436525146126),(60,123314123386405014953541657),(65,139102650851485),(67,138552827887740),(70,1139547611097399374),(73,1139547611097399509),(75,136905372426415),(80,34155069282436737415774239),(81,616566981956874076480680189984),(82,12953542831),(86,133055269535772),(87,1062946275592904734),(88,7564079388915934544008),(89,6161505280986202767374),(91,12765709902292852555850),(92,6899901982133887164431),(93,1062946280492335165),(94,105565397712943),(96,72539681625894416395173928),(97,130869430062562644857184281),(102,842264395085242383),(103,16616891588724640790009755555990806549),(104,990894732896010267),(106,132503701790865),(107,1139530566183764106),(114,117659959230487),(115,15839543485),(117,124259176734895),(119,16644751438),(120,16174669966),(121,139104395952285),(122,6494042131851683963022),(123,12214755358),(124,7932924208295196278922),(127,1072082975572320985181528924174),(129,1080966722422579231),(130,1441187618846138397),(131,105555331112985),(132,11806781000567619321888),(133,1657386792527667271),(135,102814873640987),(136,864774697848676383),(137,132503769145519),(139,8966135546051120488582),(144,10551929455767118389273),(146,139104463233217),(147,6040502350),(152,102814874558598),(153,4169432579004432769056),(154,10551803340134145040398),(155,12986944727088460570656),(156,12886179873),(160,1139520669438066826),(161,83569393803297),(162,86447051503473951885164656),(167,85772108308513),(168,819718359335002163),(169,12987016787981905428497),(170,8855139800492855271457),(171,11745239182),(172,124258304319667),(173,3579078221848289452046),(174,12987070831177367224352),(181,12953297041),(183,3579082724898160984081),(184,15168151727),(185,1080966727188471920),(188,5801155429879026014521381324292113),(191,34156139369260887371538464),(193,96218407903247),(194,10551947467966604615705),(195,11806208973588706598929),(197,1094498968963309715),(198,279803768576604364068803043350),(199,1134986279256711183),(201,8744747586220979339412),(202,123314123386405015691821122),(203,8855419042361449373723),(207,63140865388219903148654454255768895554),(208,85772107784223),(209,9298275989428407902297),(210,12952453150),(215,1819509228529057826),(223,139102986543297),(224,1139531114865975474),(227,139104933011649),(228,163830319898634),(229,163831125205002),(231,132502896591014),(233,134156727804079),(236,12886147105),(239,15168135307),(241,8043618171433854951451),(247,16175022255),(250,27808651527870649867649038),(252,1059696320886729280101571313679),(255,124256559382670),(258,5608458770086332391440),(260,16644980814),(269,16617317561422626556905373725637033990),(278,12282364079),(280,117660630016064),(285,1080981568514555993),(289,138553095594014),(294,136349643333656),(298,14362239006),(299,9298275991627162722397),(300,864776898751496253),(301,91280762078642418556985386),(302,16107307089),(308,1134992874514653270),(320,10551974491763392094230),(325,9297861653862831333457),(344,106114617442461),(346,1134960438653182030),(349,12550643851),(354,86445058993886516537311264),(359,4575283473772280610882),(364,1134992874514653262),(370,9335174031210750632136),(371,1468220762355195910),(373,563003285641371677),(381,106389051186294267465375761),(382,1139544312226996437),(383,34155733486838174628306976),(384,12322861933837510909966),(386,15168250022),(387,136353804386393),(388,14295900304),(389,963853889651286094),(390,8043483056850581823504),(391,16108036313),(392,136353804320784),(396,1486230763086635018),(397,117660630597718),(405,9298122867041077305433),(410,121510666264714),(411,15168282794),(413,1135026959375114270),(418,842273747645841542),(419,1121528810917019793),(438,139104395853969),(446,7933050323380293140618),(449,134156727894198),(452,96768768655499),(455,94911671364956189999972362),(459,139100771664026),(460,3579082725450198679584),(461,933918),(462,37782510945682611908337696),(464,139100771532939),(465,133603280773303),(467,34155991763778153507848224),(468,1080925486374445071),(470,16174891183),(473,124259512213643),(479,1121528812796051607),(484,871585959133831136440144814112),(486,16175136913),(487,968376736504135827),(489,136347495440417),(494,5756032712776511356943),(495,12765561280206010277919),(497,136903761952921),(498,1094478076094898330),(501,13557522586),(506,34156139369260889183739936),(508,139102919286939),(520,1134992873239355453),(524,2515266406971510306941989988876316),(526,10552240221736747139086),(527,139103053766856),(529,73146875099735434166681735),(532,1080983763846643793),(538,1085463728604979342),(549,136905641181350),(553,131947905556510),(556,1621361843598065704),(561,136355549823142),(563,14698373277),(567,124259243778183),(569,11806758476523107786784),(570,12886393006),(572,100059920646177),(574,136351656599606),(576,16644980918),(585,96768432914478),(586,76473745654662473696542925),(587,136905372827824),(589,10551893412126692392977),(602,12550758446),(604,13724918087124272185396),(607,968374537145409671),(634,16980516894),(635,139104395854013),(639,14351864145614343323654),(641,14499438098204019736582),(645,15089733908562725388294),(646,1842027226665910306),(647,3449143),(649,3514655),(650,3547451),(657,3350797),(658,3481873),(660,3547409),(662,3350805),(665,3449113),(666,3547417),(668,3416349),(675,16644751456),(676,3547423),(678,14499591248083033849922),(679,3187015),(683,3186987),(686,3350827),(688,3481903),(691,3350833),(695,3383611),(696,3416379),(697,139104933011638),(699,15167873163),(700,3350845),(701,3579064710499651502097),(707,3547457),(709,136349106462736),(710,3318091),(711,14942313105852063088706),(718,1441187618846146589),(719,16174735535),(722,100059182276625),(724,3481935),(728,9298239962829606625341),(734,16174940305),(737,3514715),(739,132506319544525),(743,8296213655892576140887563882962958),(750,132506319397062),(752,8296213655892576140887563882840074),(753,12987016787981637378080),(754,15839346863),(756,279803768576604378913216659487),(760,139104932995248),(764,616566981956874076480680198176),(767,29319698112917294823981078),(768,1288114707726852110),(771,13577312604388730871887),(776,10551929453568162258958),(823,132506990485670),(837,1121529913046376658),(850,194068164771872),(941,12322934001327489499206),(942,16980344989),(943,3383583),(945,16980394171),(948,238048629882912),(949,157784281055264),(950,10551974489564368805902),(952,3383599),(953,12986944725439260139551),(954,1292586425275514912),(957,119311240405195),(958,1508768004556062768),(959,102816082608270),(962,1134986279256858705),(963,103366643761179),(964,1441214007527989280),(965,8855419025868775497821),(968,10551947470165694996494),(972,122406174417886809864421391),(973,16644751542),(974,226503757791264),(975,1094477525801844870),(982,1654961),(983,9335174030101909610528),(985,19647258394216945615552526),(987,139104933011676),(988,1715924790516776992),(989,1121530463808848073),(990,3514721),(993,702640713217220636),(994,3383643),(996,139104395854000),(998,1441249191900184608),(1001,100617126535338),(1005,138555109851260),(1009,102816082436238),(1010,117660630564928),(1011,14362787870),(1012,3547439),(1016,100617260753046),(1017,3416445),(1018,14315123807345938333762),(1020,16644751390),(1022,846779546565206150),(1025,102816149790886),(1030,133055269830720),(1031,16309387434),(1033,3383631),(1034,29319698112943136232964110),(1036,3416411),(1037,16309174450),(1039,1139547611231748312),(1040,132505379938449),(1044,139104395731104),(1046,127556637876399),(1047,100617059385486),(1048,1134992872366907451),(1051,2398292919958622093326),(1052,981870487116439579),(1054,1139523416203935892),(1055,1085495068109471920),(1056,3481969),(1057,1878069771875614780),(1058,175933739245600),(1060,1654973),(1065,136905372631185),(1066,8965941876972687024262),(1070,139104597450972),(1072,12766061180315008196639),(1073,11585073225236054728730),(1074,11812593830),(1076,131951059804241),(1079,7084252354570109820987),(1082,9298280542513307254996),(1084,12550815898),(1086,16309108906),(1087,118209782145162),(1097,16712081584),(1099,136905372598448),(1102,29319698112917294823981070),(1104,10551803340134145040406),(1108,1851594),(1109,157784281153568),(1111,136905574195416),(1112,1585381974309830688),(1115,14020088505352482938909),(1117,111225344855148633803726895),(1118,123615100291544634567647238),(1119,16980541660),(1121,1441220604597805088),(1122,10551929453568162258970),(1125,235299850911776),(1129,9298276039463033012434),(1130,1121498572064768054),(1134,10551893412126692425745),(1135,24181431293125797785845774),(1143,4169432579004432777248),(1145,122407096840658888262115334),(1146,14362239072),(1147,29319845722916825407553565),(1150,1441205211435073561),(1151,132506990485703),(1152,1441187618846318624),(1155,136904366022857),(1156,16309387453),(1158,1990858),(1162,139104395927753),(1163,122105197422654854925770786),(1170,8929061901822569136274),(1173,136903762043084),(1174,103366643802266),(1176,9298280542513911275736),(1178,124259445063818),(1181,1441220604597854240),(1185,1089974476467519658),(1188,842273746773524627),(1191,12550643866),(1192,100065759387672),(1194,15839346865),(1195,10551947455322220896270),(1197,114912589840528),(1198,8966135548799832473746),(1199,1017922379652120710),(1204,9664061455),(1206,34155733468823776722681870),(1208,102265051004955),(1209,14362083383),(1210,12987070831177165439005),(1216,103366643810479),(1220,1135043461848514738),(1222,16309076134),(1223,1139543759182545066),(1225,16980394159),(1233,12986944725439192760337),(1234,124256626532487),(1237,1139540462124204220),(1238,819684821075894287),(1242,15906234534),(1243,12987016787981905813536),(1247,1012654900665982928595003260938),(1249,102815746990234),(1250,1094478076094898346),(1256,981870484633411611),(1258,139104932995265),(1260,963872585039691799),(1261,79167052046361),(1263,12322780866295170981919),(1266,6442835983),(1277,15906300079),(1280,12322825909438941618190),(1285,123315045737123898500644930),(1296,212947450041573385342862573574),(1301,54104042550657984898613279),(1304,12214599767),(1310,13758972091),(1313,117660697673881),(1317,702630267856855070),(1318,16712081597),(1321,139100771729547),(1324,10551893420373096783894),(1325,86441406191725022686732313),(1326,1950094375933706257),(1327,1589806405744066577),(1328,1139547061072363632),(1331,16980074650),(1334,1139547611097424059),(1337,129757070311563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a011c07702bd 0x234c26483bd03a6 0xb82030c2450032 0x1d8c03040b5822e) (w 0x18448380b480c3 0x5ac08340618032 0x61452c866100da 0x2d633f864101c2)) (q (w 0x41e2a1850f04bd 0x1b2432080e1016a 0x2d633f872d0e26 0x5ec11c810714b1) (w 0x8e412f410781c2 0x1dc155815e821b 0x5944b4865b022a 0x15b4289876d030a))) (q (q (w 0x3840838711021a 0x113c0d88065085e 0x71400740e182f6 0x41e2a285610402) (w 0x255c0b380d10ca5 0x1b0c36380b9020e 0x194217817b01c2 0x2e622781b1048a)) (q (w 0x79403686010519 0x59a03bc2ab00ee 0x57c0b0811502da 0x18b203bc2ab00ee) (w 0x41c03b814f12ae 0x2e431f863b012a 0x6406c800500ca 0x113c0d880b50492)))) (q (q (q (w 0x11bc00f801705da 0x10bc11c824500c2 0x754007405d80ba 0x10bc02e88790aee) (w 0x1c4409786d880bb 0x138c25640618cf2 0x1de25883bd0892 0x262423f80e709f9)) (q (w 0x113a03bc06500ee 0xef41c2824b04c2 0x13f205ac05d00ee 0x2e6032847f1212) (w 0x34625582610895 0x6406880b90991 0x1de05a84ab00ee 0xc1417081bf04e5))) (q (q (w 0x12ec03b801900ca 0x6f2032c0b50956 0x257400380651326 0x19602e80b500ee) (w 0x10bc0de81d1001d 0x2403288d30896 0x12ac03b895d000e 0x3e00c805d016a)) (q (w 0x26a00cc1d103fd 0x1a0a02ec0070012 0x7c03640658206 0x2d61e986fa80ef) (w 0x1da007c43d001d 0x1de0b6816b0562 0x188205cc3a90d05 0x1ba2068c9db0936))))) (q (q (q (q (w 0x36641886550546 0xb2070c2b50e21 0x282a073c31b00b6 0x40e21b843b06ae) (w 0xcd2083c14f0cfd 0x27440f1410d80c6 0x196c14a86ec822f 0x1ec04a849282bf)) (q (w 0x125c19e889682c3 0x91c06387f082db 0x6162f08194818f 0x2ea0d9c0070845) (w 0x2ee16082bd0422 0x73a0dec219074d 0x118a0dac1b5039a 0x10f400141bf8372))) (q (q (w 0x1ec101807283a7 0x146028807880e7 0x1df20f1c1b7039d 0xd7c226834b08a2) (w 0x1ff418986170052 0x1ec0f487ad0452 0x1bb410382110efe 0x76c0f186f7036e)) (q (w 0x1eb410341e380b6 0x18e4178063036e 0x2a039c45100e5 0x8a404d406380c6) (w 0x20bc10380630012 0x206c4064063836e 0x2c06481b701f2 0x16c3f8806303ba)))) (q (q (q (w 0x12fc4c6880c80c7 0x16c3f880630056 0x269442a402b836e 0xda031c1b7040e) (w 0xac21e806303c2 0x111418783c0806f 0x8a402e824e80c7 0x78c01b802b105e)) (q (w 0x1a9c0db886503c2 0x5dc24d402b80b6 0x101420387f4806f 0x50e0a186408193) (w 0x263a0bbc9ad0c25 0x290a0eec05b03aa 0x71c13a41e380b6 0x71e02d81dd03c6))) (q (q (w 0x9fa0eec4b10005 0xa0f1c299047a 0x21f424041e5801e 0x17e033805f105e) (w 0x9606380250015 0x1d3412e817d11dd 0x1a1c0e7862908a2 0x2c0148099089a)) (q (w 0x8440128057079e 0x20bc0db802b040e 0x1e6a012c05f03ee 0x94014c481001e) (w 0x81c0f4892c804b 0x76c0128029036e 0xa605e802a804b 0x11d202fc00f0fca)))))) (q (q (q (q (q (w 0xab427c81ed1302 0x18e2007c00f038e 0x1dc0a740678286 0x266407800280ef) (w 0xa063c49f0989 0x127c1c541438f3e 0x5f625d8002829f 0xa0e3c3810005)) (q (w 0x12f400141cf848a 0x7ce24f887483b7 0x24c20ffc2fd0005 0x127c4924203893e) (w 0x8561c18002841f 0xa11fc9c50005 0xb9400142458746 0x9262b98002848f))) (q (q (w 0x15a125c87d0005 0x127c0564057893e 0x93e4868002815b 0x492104c49f0411) (w 0x62c0014125893e 0x97e24f84808317 0xa135c49f1285 0xf94001427b903e)) (q (w 0xa1e3458002850b 0x6ca14cc7b70005 0x17c00141b3893e 0xe007800280bf) (w 0x1dd2007c4d10059 0xa7e52d829b8796 0x5d633881750d91 0x184c23c816b0d7d)))) (q (q (q (w 0xa860ba86530b4a 0x1ae03581750ca5 0xd6230836f0069 0x121401a804d01e5) (w 0x5d647f85dc806b 0x16c150c4d30541 0x5d417042a783b2 0x74c2e3847703fe)) (q (w 0x5f448a87ba82eb 0x225a0ffc477048e 0x62421c4247845e 0x6263a0862b0f0a) (w 0x972102c2050c41 0x13f2154c351112e 0x4c03842af821a 0x21bc37e407186a2))) (q (q (w 0x36436a42b181b2 0x79438040d98562 0x2da158c4d309aa 0xa1a05bc2cd0596) (w 0x6ec18282e1038e 0x22a418e83210016 0x1c2c0e3c1d30316 0xac43608701099a)) (q (w 0x79421842b583ca 0x1c0215ac2b50573 0xb0e15a84d1085e 0x2dc38385f10e19) (w 0x1da440c82110432 0x132c2d685a70e16 0xad416582c913be 0x16c37586770302))))) (q (q (q (q (w 0x1c0c15886c10e0a 0x5a205bc6ff0586 0x161c2a482c10306 0x1c1c21a86188307) (w 0xd3c3ad808500f6 0xb2c16485ad0dfe 0x1b040db86770e0a 0xad605b86a90562)) (q (w 0x2192161c8450419 0x19dc0c082c10422 0x6dc382805b0dd6 0x2dc35482b10d82) (w 0x194a05bc2b50b0e 0x135404386c905d6 0x194c1da88a08563 0x13543f382b10d7a))) (q (q (w 0x4e415e857d0ebe 0x4e607380d900be 0x6e416381990135 0x81c10581f10642) (w 0x89c0e880990496 0x66602d8275003e 0x1afa02fc4d300bd 0x59a02fc05f0052)) (q (w 0x26fa0f8c08b025a 0x2882113c0b701ba 0x2fc00d82f700aa 0x17a40c6803b113a) (w 0x6e05b835b012a 0x59a01dc8ab02c9 0x5cc37140558ed6 0x9d63f984ea8497)))) (q (q (q (w 0x54e0c886a502a5 0x31423581930271 0x50c00581d102e2 0x76c17081dd004e) (w 0xc741fb83fb07fe 0x74c12782150766 0x17a013c1e50492 0x2ee2d685870176)) (q (w 0x151c217804f01cd 0x26c00c404f885e 0x7c0e981bf0766 0x10bc26880e68033) (w 0xc2427b40198032 0x21740ba84fd018e 0x100c12b848914c2 0x19a4314811b02de))) (q (q (w 0x6402786e70d0e 0x3bc21780e7099a 0x9b43614019885e 0xb62063c549118a) (w 0x10ec21c83c3011a 0x9b40a884b881df 0xa74277801504a2 0x2342c781890bde)) (q (w 0x13641e183c50866 0xd9c1b186930e2a 0xf8a09cc0b70c36 0x1c74201808d092a) (w 0xd4409c8975086e 0x2a046c65b01de 0x81c10581b900ba 0x74423f805914e6))))))) (q (q (q (q (q (q (w 0x23412e843905b2 0x25c406385d70c0a 0x10bc07386790db2 0x64027801f0082) (w 0x176268829880b3 0x63c20b83dd1495 0x1741d8834d011b 0x97421d84390806)) (q (w 0x10ea063c5ad0082 0xa2c077c5ad1402 0x104201805d011a 0x39c027801900b2) (w 0x8ac3e4405d885e 0x94426884b88273 0x62414e801509de 0x188c2c785ef0272))) (q (q (w 0xd4c30a860d0c1e 0xf141a887c306ba 0x17421b8439078e 0x10bc0738605018e) (w 0x1364027801f0082 0x5605b80590032 0x4d4462826d02ed 0x1854306805d8236)) (q (w 0x10ea063c7c306ba 0x193c0b3812b030a 0x292c20986630caa 0x10e40468075082e) (w 0x10421780e7018e 0x152402c8019009e 0xf203ac0b7002a 0x2a428181c30a36)))) (q (q (q (w 0x2fc09580ed0156 0x21446e849b0662 0x1954327860b0832 0x3f41f3864d0cc6) (w 0x54294854900b2 0xf1c21c807509d2 0x13c020843b078a 0xf605b842f01ce)) (q (w 0x22c30786230435 0x4d446e80ed01d2 0x23605b811b0502 0x1a3c0ca80850b9d) (w 0x2dc04686e10c2a 0x19b411e850c811b 0x72413e40bf8d02 0x142c0548031017e))) (q (q (w 0x47c09181470292 0x100c14c801f03ee 0x2dc2ae866d0ce6 0x1a04336850c8063) (w 0x1a0c09286748153 0x2a60548221043a 0x52c33a88630349 0x78c05480ab030e)) (q (w 0x19cc20182990062 0x47c120838e8063 0xc403f80810a16 0x1a0430681950aba) (w 0x105404686730cda 0x10e42018299007a 0x10421780e70876 0x64027801f03ee))))) (q (q (q (q (w 0x14a42a4858700b2 0x2dc03a80150a2a 0xd4409c8868802b 0x13c00f8075002a) (w 0x183402e860a802b 0x4d446a40318c2a 0x1f9a01ec0850c22 0x16401e842f04da)) (q (w 0x542eb85490062 0x10bc07380410032 0x18441368652807b 0xc401e864d010a) (w 0x16400a85d70a92 0x10421780e70032 0x660bc864c802b 0x21424d813513b1))) (q (q (w 0x19d402d87e68063 0x175c2c3803d8b3a 0x18bc1ae83cb0876 0x64018867f0ce6) (w 0x10421780e7058a 0xf2c21d404f802a 0x19e417d862e80b3 0x16c518405d8cfe)) (q (w 0x39c02c810900eb 0x874067814c80ff 0xa540c38901014e 0x1d7c2be85410a72) (w 0x1d43794081816e 0x1ce436f811b0102 0xd741ac83550d32 0x172c2be80e700fe)))) (q (q (q (w 0xd7407740758ebe 0x152404280750c82 0x13c3af85cb00ba 0x10bc0738041002a) (w 0x2044ea86ec80bb 0x25d41b183670e3a 0x1b644b8805910d2 0xc2c31d87150d26)) (q (w 0x10bc073805d0e26 0x1d7c2e580150082 0x164316405d809e 0x172c02e86610f86) (w 0x10bc073804f0ebe 0x151a027c0150082 0x39c020804f00b2 0x20a43764059885e))) (q (q (w 0x1b644b882c50102 0xd8c1b387150d26 0x151c1ae83c90f86 0x104073805904ba) (w 0x10bc00a804f0336 0x6401887f880b3 0x39c2eb8549058a 0x10bc00a804f0082)) (q (w 0x19044d1863a8033 0x13c183801900b2 0x6600a8041085e 0x185c14a87cd0551) (w 0x10dc145831113aa 0x1d7c12e857d0b96 0x46c07181210bfe 0x182430a860d0c16)))))) (q (q (q (q (q (w 0x5400c8621040a 0x5621780e70082 0x1b3402d81050051 0x15f41ad83510026) (w 0x10bc07384d50ebe 0x114c27a86888033 0x6400986e28063 0x1d7c2e589750062)) (q (w 0x5a00cc35b06a2 0x39c3398a5b048e 0x8dc47b86748083 0x22dc23880af0422) (w 0x25d414e85cd0fe6 0x1040908031082e 0x10bc0738019028a 0x661ad8351002a))) (q (q (w 0x1ecc26881ff01b1 0x8bc32b8017012a 0x38c44b8211046e 0x39c00c864d0cca) (w 0xd6c1a88015085e 0x191411a88968033 0x541a8835b0032 0xac095800c802b)) (q (w 0x194c07185ff053e 0x193433186550c9e 0x15242c3842f01ce 0x2dc21d85d70a6a) (w 0x16c2ce80288033 0xc6090803c8057 0x16c01481190019 0x1a3c4ec86bd0bfe)))) (q (q (q (w 0x6401886e10ce6 0x39c26a85350b0e 0x10ec2eb8549085e 0xac31a4019816e) (w 0x135400c86370c5a 0x5421d85d70b0e 0x5a00ac42f01ce 0x6603d80950fc6)) (q (w 0xae15581d504d5 0x974021819d0161 0xc7c40a800b013a 0x11340108a3d0626) (w 0x1941e183bb09ca 0x7c02d873b0e2e 0x1b340b980170172 0xc7c005402185b6))) (q (q (w 0xf042238949147a 0x8636683370042 0x244a484471269 0xb8426080448063) (w 0x1114174826709ce 0x2c0ef892b088e 0x8449583c10062 0x8621786cd03aa)) (q (w 0x82018c4d303c9 0xfaa010c1e509a6 0x10241be81f5022a 0xdd40a7874f05be) (w 0x33422f80630282 0x6ec07d844f089a 0x1cec26986cd05da 0x19438b87310d06))))) (q (q (q (q (w 0x1c00281e5085e 0x15042508842800b 0x4c40b381f50b62 0xd12003c74f022a) (w 0x1c147803d808a 0x294a003c74f0812 0xdd4010887f04c6 0x454098878b03ea)) (q (w 0x1b340ea8007072e 0xc405c87310e76 0x1a0c0f2842f000a 0x4fc0054005802e) (w 0x55421b4007827a 0x10241ce40218f16 0x10605b850a8063 0x1fd2021c0b70b1d))) (q (q (w 0x2dc2a64045816e 0x16605b84fe809f 0x22f202ec0b711e5 0x2dc5054065816e) (w 0x1fe05b879880eb 0x67a040c0b7059d 0x2dc03c408d816e 0x3605b800c80f3)) (q (w 0x32204ec0b70205 0x2dc02840a7816e 0x2a602d80bc80a3 0x41a014c05b0051) (w 0x5ec14f40ab8342 0x10e42038078815f 0x4c3ed40b18ee6 0x1c741a8835b0e9e)))) (q (q (q (w 0x152429a800c816f 0x17fc2eb812b0b0e 0xcac07180b70ee6 0x39c35087490c96) (w 0x16c37e818104f2 0x2de2f1874e801b 0x2da043c42f010d 0x6dc0c180970bae)) (q (w 0x38c02d86fd0e3a 0x4c3a740978e56 0x5c057818d06a2 0x3407186e9012e) (w 0x9b4088864b0656 0x10bc395808700b6 0x1f6c3a0871d0d12 0x1e1c02a400d885e))) (q (q (w 0x1c3c0f080cd03d2 0x8442688255007e 0xdaa01fc1bb1006 0x1642d7807d0116) (w 0x101420380a7009e 0x21e41b805e80fb 0x25e20184fd0485 0x10e41a8801308a5)) (q (w 0x1ef40f481ed012e 0xb0426585850d0e 0x84402d86750cfe 0x2be21782b901ee) (w 0x161c07b82c10051 0xadc32640b78bae 0x26dc238840b012e 0x161442087bd091e)))))))) (q (q (q (q (q (q (q (w 0xb0433f867d0b06 0x10bc27a868308a6 0x3da04bc67f0cf2 0x25c05cc67500b6) (w 0xae204bc42f0572 0x8b407b40b98172 0xae43418219002e 0x10bc05780970172)) (q (w 0x1ee4275409789ea 0x22bc23883510966 0x214c1ed8497112e 0x85c30684cb0d0e) (w 0x2bc15c859f002e 0x1a2433f842f0676 0x2e602d8675012e 0xa4414b89810ce5))) (q (q (w 0x5c2eb8587057a 0x2e43418219136e 0x2bc33c805b0cea 0x1a2433f842f0676) (w 0x24ac45740b9812e 0x2e407b40bd82da 0x15fa05cc42f0572 0xb04259847104ea)) (q (w 0x3dc01480bd092e 0x10bc19d80af0572 0x2e404b86890cfe 0x1a0c05b89b6815f) (w 0x1a1c05c8679015e 0x19fc04b833b0996 0xa3204bc42f0572 0x152057c1e103d2)))) (q (q (q (w 0x8440f0882f00f6 0x2e60e687d2816f 0x54a05fc42f03dd 0x8a427e861b01c2) (w 0x11b4086821103d2 0x7444da882f0fa6 0xa40db8713085e 0x10bc15c84d30d86)) (q (w 0x35a05fc0bf0e2e 0x314141883d038a 0x83c11c80090196 0x2182004c6d904ce) (w 0x11fc3ae846d0806 0x240d881fb038a 0x15f43b8856f0f8a 0xa4c38e89170582))) (q (q (w 0x1a4c38a815f052e 0x134c361803900b6 0xebc09386d900c2 0x5c21782b9012e) (w 0x29a062c713017e 0x128c38b83df06ca 0x15f42b7827f0026 0xd441048715057e)) (q (w 0x86444b8716818f 0xd4406380c98422 0x232c2e187bd0162 0x89c03f8059018a) (w 0x1a4c38a80db01ba 0x134c36180390412 0x7c31d86d900c2 0x10bc15c83af024e))))) (q (q (q (q (w 0x25c044808f0e26 0x1c5a063c0bf002e 0x15c400483bf0f12 0x57c3af857d0a82) (w 0x7e414b871d00b6 0xe406381650a26 0x18410484d30d86 0x2fc00b801f0db2)) (q (w 0x10bc15c80970e26 0xfcc20383188013 0x163403f837907be 0x7e40048265018a) (w 0x5942a085131032 0xe43498089018e 0x1b6403084d30d86 0xae404b83af024e))) (q (q (w 0x1c4c05f8017085e 0x14341a880b08013 0x1a4c38a82130192 0x15f42e589010582) (w 0xe400487910ebe 0x1b6426982090d86 0x49c04b842f0572 0x18ec00b8713075e)) (q (w 0xe2004c0bf003e 0x1c4c05f80170582 0x270c176813080c3 0xe940f3865b0782) (w 0x125c05e815b073e 0x1c5c1a88821077e 0x85c10c80c90c36 0xe41d781270422)))) (q (q (q (w 0x43c0fe407f8e26 0x1d7c3b88167083a 0x25c03f80610afa 0x7c00b83af024e) (w 0xfba030c009017e 0x18c041837501c2 0xbb4227844d08b6 0xa2408a813104c2)) (q (w 0x1c4c093842f1386 0xebc15d887f0556 0x142031c7c503aa 0x10e41f88165064e) (w 0x1d7c205811d086e 0x16143de857d0f8a 0x1fc031865a80ff 0x1c541d781270afa))) (q (q (w 0x2400f863b0d26 0x184044808f0e26 0x18e05f8017012e 0x243c480d50e2d) (w 0x1844b487130072 0x2603180bf002e 0x84420885f10e2d 0x2416082bd0f12)) (q (w 0x2fc00b803900c6 0x10bc15c82090e26 0x2426986c28013 0x162004c42f0572) (w 0x3cc33440398252 0x10bc15c84cb0026 0x164009875480b3 0x16621782b90996)))))) (q (q (q (q (q (w 0x10bc010875d0e9d 0x574201840b00b2 0x1a2010c0fd086e 0x59404880dd00fa) (w 0x244034405982ce 0x18e08e895700c3 0x18a2030c06102cd 0xae426580130b7a)) (q (w 0x92c0024069885e 0x17c002c12f032e 0x132c3a6809700b6 0x16203ec42f0572) (w 0x1a434d807d06ae 0x175c2e585490f8a 0x10bc15c83510042 0x12010c009012e))) (q (q (w 0x832002c097085e 0x25400b81b70452 0x1402cc89d00f6 0x2404b874d0c4a) (w 0x17c21782b90996 0x2934011400580b6 0x22bc04982030756 0xae4009882107b6)) (q (w 0xc4c1f54023885e 0x8c37380190696 0x25c09781150012 0x644a786148033) (w 0x132c04b8115025e 0x5a011c42f0572 0x227403d809501e2 0x204c00480970046)))) (q (q (q (w 0x19a2034c43b0b96 0x45408e8117068e 0x25c00484cb00b2 0x5a03fc42f0572) (w 0xbc404a895b075a 0x182c009806312ae 0x1fc2c5860f061a 0x15243e2800500d2)) (q (w 0x8421d85d70b96 0x2404b842f0572 0x11c42f28016800b 0xb9c0e5810b04b6) (w 0x89c02e859b0ab6 0x37c18983eb0d1e 0xebc0b4896d069a 0x1fa41ad805b00be))) (q (q (w 0x174442085cb1026 0x178c2eb854903e2 0x25c09781150012 0x5c0db81828043) (w 0x164010809502c6 0xd6c02d805f012e 0x16600485e30bae 0xa3400b81e10171)) (q (w 0x4bc0108615012a 0x16415e8291022a 0x161c02d805f012e 0x8600485e30bae) (w 0x6dc41781e10419 0x227403d8095002e 0x241ad80970042 0x5c03d81568043))))) (q (q (q (q (w 0x16010800480b3 0x92c416845b04ed 0xb0410b8223002e 0x161c409834d05c6) (w 0x10ec09785d70b96 0x141ae80850af6 0x17c07e8009012e 0x6d40d9400580b6)) (q (w 0x6dc10683890136 0x85c06d80170496 0x3fc01b87910422 0x17c21782b90a92) (w 0x24042809f00b6 0x14940374021812e 0x23741738545005e 0x1141f485230a9e))) (q (q (w 0x4dc21c80b1062e 0x16b42eb8301069a 0xbe1ae808502b6 0xbc07f82230041) (w 0x25c1d7835d010a 0xf4402d805f0012 0xa92010c00507aa 0x1e40288579034e)) (q (w 0xbe06f8409080e 0xb9c18a854f0089 0x172c409834d0696 0x37c15e802f0872) (w 0x15240f8879102d2 0x56c1ea83d10b0e 0x204303402f86b6 0x1d7c3ce821f08b2)))) (q (q (q (w 0x10241f485d902ce 0xd2c09b8439009e 0xbc2d685d70bda 0xbe1ad83d507a2) (w 0x1da42f68081091d 0xd6c1ea83d10812 0x83201bc35b0732 0x5c01b8211036e)) (q (w 0x132c017807b012a 0x15f40db82c2805f 0x5c02881650ebe 0x101c03d80950116) (w 0x4b401c403791be 0x29c2a782e7006e 0x24040e5403787aa 0x8b400b8201122e))) (q (q (w 0x741f480550422 0x16a42be834d0696 0x5a42a2875f0ac2 0xdc000809101be) (w 0x25c004805b00be 0x29c2ab8043075e 0x141e883d5080e 0x193c01a869e8003)) (q (w 0x4350869b0c1e 0x8426584090816 0x16c02f8005005e 0x10bc15c80970012) (w 0x116c1e64001875e 0x8c3058669003b 0x132c030806300fa 0x14017802107aa))))))) (q (q (q (q (q (q (w 0x25c004805b00be 0x15241d7842f0572 0x172c3e288130bae 0x1a7a000c0010872) (w 0x434d860f003a 0x1401780210996 0x25c004805b00be 0x61d7842f0572)) (q (w 0x8e0f8822702c9 0x4c314836d0345 0x10bc15c84cb01fa 0x75414186e2806b) (w 0x1d3c23f846d038a 0x128c189808d006a 0x1fcc1f783f10942 0x8c2a085711032))) (q (q (w 0xd4c03c83510042 0x17c01780010866 0xf441ea83af00b6 0xae404b8009000a) (w 0x8041124023885e 0xd60d481cb0582 0x1d7c2be88c3035d 0xcc080403782d2)) (q (w 0x14b446180d3006e 0x1d7c2be85430a66 0x4401a403382d2 0xaf415282530202) (w 0x14cc2b0857d0066 0x5a42a185450ebe 0x47411380410122 0x8c097812d0252)))) (q (q (q (w 0x16c02f802f0042 0xebc21782b9012e 0x15741ea83d10086 0xd4c03c85790ace) (w 0x4600280090002 0x4434d80130d3d 0x14017800106a2 0x25c1d7805b00be)) (q (w 0x10bc15c84cb0012 0x1607e804b0003 0x1e44329802b0d79 0x55c00b401182b6) (w 0x4403d809502ee 0x464db85d70a92 0x134c369840906b6 0x1b3411988928043))) (q (q (w 0x97c04b80090042 0x8e21782b909a6 0x11fc27e84030021 0x275415986cd06b6) (w 0x97c002805f0046 0x134c00480970002 0x202000c42f0572 0x10e445d83d107aa)) (q (w 0x1da42eb85ed0bc6 0xaba002c35b0432 0x1f4c417846d03d2 0x11fc002801703a2) (w 0x4363802909d2 0x2421782b909a6 0x187c52f8016800b 0x100c11a822b0872))))) (q (q (q (q (w 0x293424284fd092e 0x14398801306a2 0x1b1c01484cb0e6a 0x10bc15c84d30002) (w 0x7cc1e68308800b 0x2552008c42f0572 0x24ac3bd883f090e 0x46009801107b6)) (q (w 0x104c02980df00a1 0x28402a80870036 0x10a410c813305fe 0x1a5c1d780110e62) (w 0xa402d84cb0e6a 0x1cdc15c84d30d8e 0x254000842f000a 0x4604b8009002e))) (q (q (w 0x116c39884290265 0x1cd400b801108a2 0x436380290996 0x4621782b909a6) (w 0x71407c8a2b0db9 0x10bc3e980b90712 0x23ba011c1b70052 0x10a441780bb00e6)) (q (w 0x8ac0f081eb0e62 0x444fd80230422 0xa402d8009012e 0x1cdc15c84d30d8e) (w 0x6000842f000a 0x26ac10880b30cdd 0x4c5268485092e 0x25c04a817f0182)))) (q (q (q (w 0xb54220843f0012 0xb5c16881ad0356 0x1b2c26587470052 0x10bc15c800109a6) (w 0xd6c10888ee800b 0x7bc0e887430fa6 0x10fc0048005002e 0x426986cb0052)) (q (w 0x4a002c42f0572 0x180c06087bd1162 0x1d2420484eb07ea 0xb5c3978747000a) (w 0xb540d581ad05a2 0x4221843f0882 0x2421782b90996 0x163d780288003))) (q (q (w 0xba422f882d002d 0x1d74201804d05fe 0x1432280290012 0x3d2008c26d0002) (w 0x1ec00b86090452 0x4740ad82ff02de 0x440ce862d0816 0x25c002864506b6)) (q (w 0x18fc014805b0012 0x161368001085e 0x18dc2c381cd08e5 0xbfc01885d7002e) (w 0x46204835b136e 0x2540b380190c11 0x5c2a48a5d1026 0x44c31685d70b96)))))) (q (q (q (q (q (w 0xd4431b82a30872 0x4c52680a30bf2 0x192c20480110c8a 0xa4136863f000a) (w 0x40048097085e 0x2dc116400589b2 0xa404b86e7025e 0xae42658735003e)) (q (w 0xae42658025085e 0x93400f8005085e 0x421782b9000a 0x462698634800b) (w 0x102c369875d0ca5 0x10e4009c4030812 0x1b1a00cc75f0b96 0x10bc15c84d30026))) (q (q (w 0x1ec0ab81768027 0x20c35e402382b6 0x1341788061025e 0x7c01186530eba) (w 0x1b1c00c86cb0d1a 0x10e42e6881909a6 0x2400080110026 0x1421782b9012e)) (q (w 0x840f786cc8027 0x7c00984d30d8e 0x2400080050022 0x4e21782b9012e) (w 0x8bc23e88970d99 0xae40008011003e 0xd441ae8613085e 0x24009835b0d9a)))) (q (q (q (w 0x10bc15c84d3000a 0x134c11686c88003 0x16000842f0572 0x8a4310808500a9) (w 0x1bcc09780050422 0x1b7c26986c900b6 0xae404b80090e5a 0x1bca002c001085e)) (q (w 0x134c364805b00aa 0x4bc002801713ca 0xae404b872d0dbe 0x1882008c001085e) (w 0x86410b873b003a 0x5c265873f0022 0x1b2402d86f3000a 0x10bc00082b909a6))) (q (q (w 0x864449873a800b 0x1bcc00280b9002e 0xae4265873f00b6 0x20e2008c001085e) (w 0x10bc0008097129e 0x4e02a8005022a 0x16c37980970022 0x12d40b040118002)) (q (w 0x2404b8011012a 0x134c3644011800a 0x10bc15c80110033 0x4c05440118002) (w 0x5c4f284d30d92 0x10bc00080970572 0x1daa009c0110422 0x16c37980110422))))) (q (q (q (q (w 0x1804057401d8002 0x2404b81b7019a 0x740098011000a 0x10bc15c80010032) (w 0x134c26580488003 0x10bc15c8001054e 0x16c269806a800b 0x132c15c4009803e)) (q (w 0x9b41504011885e 0xae40048011016a 0x762004c001085e 0x24002800100ee) (w 0x1b40b580aa8003 0x260488064800b 0x5f2008c0010861 0xcac31e830709a2))) (q (q (w 0x107a009c6410002 0x139c008801988be 0x19041958013117e 0x4e1e18001060e) (w 0x13e400181e7047d 0x1dc0334003855a 0x4268863c803b 0x7600e86408043)) (q (w 0x1d7c0b4800902c9 0xe7403a82bd0afa 0x18c432183b500e2 0x18ec31e8641078e) (w 0x4183801d0c5e 0x4c02d8639052e 0x431e89510c6e 0xffc42482448013)))) (q (q (q (w 0x44009c1cf10f2 0x25440048021003b 0xe82004c0010c7a 0xfe45334021827e) (w 0xf2c07380110656 0x21e2011c0010012 0x224a003c03d000e 0x175c11d87690422)) (q (w 0x5c038843905fe 0x49c02d86ef007e 0x8c274800707ce 0xb407383070022) (w 0x1e00080090796 0x13a4003846704d1 0xf2c07380110046 0x447a80010012))) (q (q (w 0x1600281d8800f 0x5f40014007800e 0xb400e80e68007 0x1c00480010796) (w 0x8e00382b8803b 0x6614c801904f5 0x5a452d805901a1 0x3449d857d0ebe)) (q (w 0xf0c02d86f30032 0x38c3898007060e 0x1c8400480230cfe 0x6600e86df0002) (w 0x1b22014c00112e5 0x6600e80290032 0x45409d82590075 0x16c0e786f310f2))))))))) (q (q (q (q (q (w 0xc518800d0cfe 0x1c84004867f01c6 0x8c0038019003a 0xe0028001060e) (w 0x1e2eb80c3002d 0x2652d8025002d 0xae400cc00100ad 0x11fc0eb8098803b)) (q (w 0x6340df80168047 0x5d40c5874d0016 0x1a1c38d81d30046 0x4394868701c6) (w 0x7400c80030017 0x2404286809c8047 0x1d7c109857d0b96 0x38c04a8a5b0f66))) (q (q (w 0x167c2314025852e 0x9400b81b703a6 0xc3738023001a 0x1bec34f87470032) (w 0x74343871b00b6 0x23f2011c0010e52 0x95c09d82850522 0x1d7c2be85cb086e)) (q (w 0x1c6c02d86fb0012 0x2c00087290d0e 0x7400c80030046 0x400980e68013) (w 0x242668019003a 0x2400085468013 0x43cd805b03b2 0x18f426686488013)))) (q (q (q (w 0x2b2004c0090002 0xc17581d5008e 0x4268872101ce 0x5c00d81bc8017) (w 0x1c941a2835b007e 0x8453681c10e1e 0xc39082ad0022 0x134434a80e7005a)) (q (w 0x42009c0010012 0x8c4009872b0016 0xb82005c00109a2 0x71c004401382b2) (w 0x9c4008800b002f 0x77400980268017 0x22a418e83fb050e 0x412a401383a6))) (q (q (w 0x2c1cd401b8016 0x3a005c1d90036 0x6e005805b0002 0x2c02d82490011) (w 0x2940038974803b 0x2400180150ca6 0x16c3618001005a 0xa6c24d40038016)) (q (w 0x5ac001400786ba 0x135436180070c26 0x4072802d0fce 0x74006800b00b6) (w 0xb451880110036 0x14005805b0002 0x1600d82b88007 0x2544002801b002d))))) (q (q (w 0xe00180010c7a 0x4007801904da 0x74c0758272800b 0xc00f80050002) (w 0xc00f80050026 0x140cc40018022 0xc13780010022 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h86 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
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
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2082519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1155 u31 31) u55 55),(R Z2327 u125 125),Z3875⟩,⟨Z307,(R (R Z1471 u31 31) u61 61),(R u117 (R u86 Z2789 86) 117),(R Z3973 u79 79)⟩,⟨(R Z586 u28 28),(R u98 Z1826 98),Z3318,Z4081⟩,⟨Z787,Z2096,Z3616,Z787⟩⟩,⟨⟨(R u65 Z117 65),Z1201,Z2365,(R Z3909 u112 112)⟩,⟨Z357,Z1513,(R u59 Z2915 59),Z4015⟩,⟨Z625,(R u117 Z1898 117),Z3375,(R Z4115 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2152 98),Z3665,(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨Z185,Z1254,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨(R u1 Z426 1),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3003,Z4036⟩,⟨(R Z666 u79 79),(R u98 Z1948 98),Z3462,(R Z4140 u112 112)⟩,⟨(R u18 Z973 18),(R Z2220 u123 123),Z3738,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1369 92),Z2690,(R Z3952 u112 112)⟩,⟨Z518,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3111,Z4057⟩,⟨Z723,Z2025,Z3540,Z723⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2259,Z3823,(R u86 (R u82 Z1103 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),Z2332,Z3895⟩,⟨Z314,(R (R Z1495 u95 95) u125 125),Z2859,(R Z3980 u79 79)⟩,⟨(R u92 Z594 92),(R u98 Z1836 98),Z3325,Z4097⟩,⟨Z792,(R Z2112 u97 97),Z3620,Z792⟩⟩,⟨⟨(R u65 Z127 65),(R u86 Z1211 86),(R Z2377 u112 112),Z3916⟩,⟨Z375,Z1529,Z2958,Z4020⟩,⟨Z631,(R u34 Z1910 34),Z3399,Z4122⟩,⟨(R u18 Z891 18),(R u98 Z2161 98),Z3684,(R u18 Z891 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1280,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3938⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3017 u90 90) u114 114),(R Z4041 u112 112)⟩,⟨Z681,(R (R Z1979 u47 47) u55 55),Z3467,Z4151⟩,⟨(R (R Z1046 u22 22) u53 53),Z2229,Z3756,(R (R Z1046 u22 22) u53 53)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1426 92),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3959⟩,⟨Z525,(R u115 Z1780 115),Z3177,Z4064⟩,⟨(R (R Z749 u31 31) u47 47),Z2031,Z3572,(R (R Z749 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2285,Z3830,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,Z2342,Z3900⟩,⟨Z318,Z1500,(R (R Z2884 u55 55) u64 64),Z3987⟩,⟨(R u92 Z610 92),(R u98 Z1841 98),Z3335,(R Z4104 u103 103)⟩,⟨Z797,(R u34 Z2126 34),Z3637,Z797⟩⟩,⟨⟨Z147,(R u86 Z1222 86),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3920⟩,⟨Z401,(R u86 Z1540 86),(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨Z643,(R u34 Z1923 34),Z3427,Z4129⟩,⟨Z917,(R u59 Z2178 59),Z3697,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),Z2647,Z3943⟩,⟨(R Z483 u2 2),(R u34 Z1721 34),(R u63 (R u59 Z3030 59) 63),Z4048⟩,⟨Z694,Z2011,Z3496,Z4165⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2236,Z3761,(R u117 (R u86 Z1053 86) 117)⟩⟩,⟨⟨(R u86 Z276 86),(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2753,(R Z3964 u79 79)⟩,⟨Z536,Z1799,(R (R Z3201 u61 61) u64 64),Z4069⟩,⟨Z779,(R (R Z2058 u103 103) u112 112),Z3591,Z779⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2300 u47 47) u61 61),Z3854,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,Z2354,Z3904⟩,⟨Z332,Z1506,(R (R Z2909 u119 119) u128 128),(R Z3999 u112 112)⟩,⟨Z620,(R Z1875 u53 53),Z3351,(R Z4111 u103 103)⟩,⟨Z820,(R u34 Z2137 34),Z3644,Z820⟩⟩,⟨⟨Z159,Z1235,(R (R Z2459 u47 47) u64 64),Z3925⟩,⟨Z405,Z1606,Z2989,Z4032⟩,⟨Z653,(R u98 Z1938 98),Z3452,(R Z4133 u112 112)⟩,⟨(R u115 Z962 115),Z2198,Z3726,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1341,(R Z2671 u51 51),Z3947⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z3071,(R Z4053 u103 103)⟩,⟨Z718,Z2018,Z3521,Z718⟩,⟨Z1063,Z2247,Z3794,Z1063⟩⟩,⟨⟨(R u86 Z293 86),Z1447,(R u117 Z2782 117),(R (R Z3969 u79 79) u103 103)⟩,⟨Z554,(R u34 Z1803 34),(R (R Z3225 u125 125) u128 128),Z4076⟩,⟨Z783,Z2083,Z3604,Z783⟩,⟨Z1132,(R u111 Z2306 111),Z3866,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1161,Z2329,Z3878⟩,⟨Z308,(R (R Z1473 u31 31) u61 61),Z2793,(R Z3977 u79 79)⟩,⟨(R Z588 u28 28),(R u98 Z1827 98),Z3319,Z4083⟩,⟨Z789,Z2102,Z3617,Z789⟩⟩,⟨⟨(R u65 Z118 65),Z1202,Z2374,Z3910⟩,⟨Z361,Z1516,(R u59 Z2928 59),Z4017⟩,⟨Z626,(R (R Z1900 u97 97) u103 103),Z3380,Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3668,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1273,(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R u65 Z437 65),(R u92 Z1643 92),(R (R Z3013 u90 90) u114 114),(R Z4038 u103 103)⟩,⟨(R Z670 u79 79),(R u98 Z1949 98),Z3463,Z4145⟩,⟨(R u18 Z982 18),Z2223,Z3739,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1370 92),(R (R Z2699 u84 84) u114 114),Z3953⟩,⟨Z519,Z1746,(R u92 Z3112 92),Z4061⟩,⟨Z735,Z2026,Z3542,Z735⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2265,Z3826,(R u86 (R u82 Z1107 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1179 u95 95) u119 119),Z2333,Z3896⟩,⟨Z315,(R (R Z1496 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨(R u92 Z603 92),(R u98 Z1837 98),Z3327,Z4099⟩,⟨Z793,(R Z2115 u97 97),Z3632,Z793⟩⟩,⟨⟨(R u65 Z129 65),(R u86 Z1212 86),(R Z2378 u112 112),Z3917⟩,⟨Z377,(R u86 Z1534 86),(R (R Z2959 u123 123) u125 125),(R Z4022 u103 103)⟩,⟨Z632,(R u34 Z1917 34),Z3412,Z4123⟩,⟨(R u18 Z893 18),(R u98 Z2163 98),Z3686,(R u18 Z893 18)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1282 u81 81) u90 90),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3939⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3019 59) 63),Z4042⟩,⟨Z691,(R (R Z1982 u47 47) u55 55),Z3488,Z4162⟩,⟨(R (R Z1048 u22 22) u53 53),Z2230,Z3758,(R (R Z1048 u22 22) u53 53)⟩⟩,⟨⟨Z244,(R u92 Z1427 92),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3960⟩,⟨Z529,(R u115 Z1782 115),(R (R Z3198 u61 61) u64 64),Z4065⟩,⟨(R (R Z750 u31 31) u47 47),Z2034,Z3575,(R (R Z750 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2294,Z3831,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1187,Z2343,Z3901⟩,⟨Z319,Z1501,Z2897,(R Z3993 u103 103)⟩,⟨Z613,Z1852,Z3337,(R (R Z4105 u103 103) u112 112)⟩,⟨Z814,(R u34 Z2128 34),Z3639,Z814⟩⟩,⟨⟨Z149,(R u86 Z1223 86),Z2446,Z3922⟩,⟨Z402,(R u86 Z1541 86),Z2965,Z4026⟩,⟨Z650,(R u98 Z1932 98),Z3434,Z4130⟩,⟨(R Z941 u51 51),Z2179,Z3703,(R Z941 u51 51)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1305 18),Z2665,Z3944⟩,⟨(R Z484 u2 2),(R u34 Z1723 34),(R u63 (R u59 Z3031 59) 63),Z4049⟩,⟨Z695,Z2013,Z3498,Z4166⟩,⟨(R u86 Z1057 86),Z2240,Z3762,(R u86 Z1057 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R (R Z2776 u22 22) u53 53),(R Z3965 u79 79)⟩,⟨Z542,(R u34 Z1800 34),Z3220,(R Z4070 u112 112)⟩,⟨Z780,(R (R Z2059 u103 103) u112 112),Z3594,Z780⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2302 u47 47) u61 61),Z3857,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2361,(R Z3906 u103 103)⟩,⟨(R (R Z348 u79 79) u103 103),Z1507,(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨Z621,(R Z1877 u53 53),Z3352,(R Z4112 u103 103)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2145 98),Z3651,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R Z164 u2 2),Z1236,(R (R Z2460 u47 47) u64 64),(R Z3928 u103 103)⟩,⟨(R u1 Z408 1),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2992,Z4033⟩,⟨Z654,(R u98 Z1942 98),Z3456,(R Z4137 u112 112)⟩,⟨(R u115 Z963 115),(R u111 Z2201 111),Z3729,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z225 65),(R u59 Z1357 59),(R u115 Z2678 115),(R Z3949 u103 103)⟩,⟨Z512,(R u98 Z1735 98),(R u59 Z3074 59),Z4054⟩,⟨Z719,Z2019,Z3524,Z719⟩,⟨(R u117 Z1064 117),Z2252,Z3799,(R u117 Z1064 117)⟩⟩,⟨⟨Z300,Z1455,(R u117 (R u86 Z2783 86) 117),(R Z3970 u79 79)⟩,⟨Z558,(R u34 Z1810 34),(R (R Z3226 u125 125) u128 128),Z4077⟩,⟨Z784,Z2088,Z3613,Z784⟩,⟨(R (R Z1151 u31 31) u55 55),(R u111 Z2313 111),Z3868,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),Z2330,Z3879⟩,⟨Z309,Z1479,(R u86 Z2794 86),(R Z3978 u79 79)⟩,⟨(R Z590 u28 28),(R u98 Z1828 98),Z3321,(R Z4085 u112 112)⟩,⟨Z790,Z2106,Z3618,Z790⟩⟩,⟨⟨(R u65 Z125 65),(R Z1205 u22 22),Z2375,Z3914⟩,⟨Z362,(R Z1525 u22 22),Z2946,Z4018⟩,⟨Z628,Z1905,Z3395,Z4120⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3680,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1274,(R u115 Z2623 115),Z3936⟩,⟨(R u65 Z440 65),(R u92 Z1649 92),(R (R Z3015 u90 90) u114 114),Z4039⟩,⟨Z671,Z1955,Z3464,Z4147⟩,⟨Z1023,Z2224,Z3741,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1375 92),(R u117 Z2732 117),Z3957⟩,⟨Z522,Z1753,(R u92 Z3117 92),Z4062⟩,⟨(R (R Z747 u31 31) u47 47),Z2028,Z3543,(R (R Z747 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2269,Z3827,(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1180 u95 95) u119 119),Z2339,(R Z3897 u79 79)⟩,⟨Z316,(R (R Z1497 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z3983⟩,⟨(R u92 Z605 92),(R u98 Z1838 98),Z3328,Z4101⟩,⟨Z795,Z2117,Z3633,Z795⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R Z2379 u112 112),Z3918⟩,⟨Z378,(R u86 Z1535 86),(R (R Z2960 u123 123) u125 125),Z4023⟩,⟨Z633,(R u34 Z1918 34),Z3420,(R Z4124 u112 112)⟩,⟨(R u18 Z898 18),Z2166,Z3688,(R u18 Z898 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1285 u81 81) u90 90),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3940 u79 79)⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3024 59) 63),Z4046⟩,⟨Z692,(R (R Z1983 u47 47) u55 55),Z3491,Z4163⟩,⟨(R u86 Z1051 86),Z2233,Z3759,(R u86 Z1051 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u92 Z1430 92),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3961 u79 79)⟩,⟨Z530,(R u115 Z1792 115),(R (R Z3199 u61 61) u64 64),(R Z4067 u103 103)⟩,⟨Z777,Z2053,Z3578,Z777⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2297 u47 47) u61 61),Z3832,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1189,Z2344,Z3902⟩,⟨Z320,Z1503,(R (R Z2906 u119 119) u128 128),Z3995⟩,⟨Z618,Z1854,Z3339,(R Z4106 u103 103)⟩,⟨Z815,(R u34 Z2131 34),Z3641,Z815⟩⟩,⟨⟨Z150,(R u86 Z1224 86),(R (R Z2456 u47 47) u64 64),Z3923⟩,⟨Z403,Z1542,Z2977,Z4030⟩,⟨Z651,(R u98 Z1936 98),Z3439,Z4131⟩,⟨Z960,(R u59 Z2180 59),Z3706,Z960⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2666,Z3945⟩,⟨Z486,(R u34 Z1724 34),(R u63 (R u59 Z3037 59) 63),Z4050⟩,⟨Z701,Z2015,Z3500,Z4167⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2241,Z3763,(R u117 (R u86 Z1058 86) 117)⟩⟩,⟨⟨(R u86 Z283 86),(R u92 (R (R Z1444 u84 84) u90 90) 92),(R (R Z2778 u22 22) u53 53),(R Z3966 u79 79)⟩,⟨Z547,(R u34 Z1801 34),Z3222,Z4071⟩,⟨Z781,Z2064,Z3595,Z781⟩,⟨(R u86 Z1126 86),(R u111 Z2303 111),Z3860,(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1199,Z2362,Z3907⟩,⟨(R (R Z352 u79 79) u103 103),Z1510,(R Z2911 u128 128),Z4011⟩,⟨Z622,(R u117 Z1886 117),Z3353,(R Z4113 u103 103)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2148 98),Z3654,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1242,(R u117 (R u115 Z2525 115) 117),Z3929⟩,⟨(R u1 Z411 1),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2994,Z4034⟩,⟨Z663,(R u98 Z1943 98),Z3458,(R Z4138 u112 112)⟩,⟨(R (R Z964 u81 81) u84 84),(R u111 Z2207 111),Z3733,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z227 65),(R u59 Z1361 59),(R u115 Z2679 115),Z3950⟩,⟨Z513,(R u98 Z1736 98),(R u59 Z3079 59),Z4055⟩,⟨Z721,Z2020,Z3525,Z721⟩,⟨(R u117 Z1065 117),Z2253,Z3813,(R u117 Z1065 117)⟩⟩,⟨⟨Z302,(R (R Z1469 u31 31) u61 61),(R u117 Z2787 117),(R Z3971 u79 79)⟩,⟨Z565,(R u34 Z1814 34),(R (R Z3227 u125 125) u128 128),Z4078⟩,⟨Z785,Z2091,Z3614,Z785⟩,⟨(R (R Z1153 u31 31) u55 55),(R u111 Z2315 111),Z3873,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2331,Z3881⟩,⟨Z310,(R Z1494 u95 95),(R u86 Z2795 86),(R Z3979 u79 79)⟩,⟨(R Z591 u28 28),(R u98 Z1829 98),Z3323,Z4095⟩,⟨Z791,Z2109,Z3619,Z791⟩⟩,⟨⟨(R u65 Z126 65),(R u86 Z1210 86),(R Z2376 u112 112),Z3915⟩,⟨Z369,(R u86 Z1528 86),Z2947,Z4019⟩,⟨Z630,(R u34 Z1906 34),Z3397,Z4121⟩,⟨(R u18 Z887 18),(R u98 Z2160 98),Z3682,(R u18 Z887 18)⟩⟩,⟨⟨Z194,Z1277,(R u115 Z2636 115),Z3937⟩,⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),(R (R Z3016 u90 90) u114 114),Z4040⟩,⟨Z680,Z1962,Z3465,Z4149⟩,⟨Z1037,Z2228,Z3745,Z1037⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),(R u117 Z2736 117),Z3958⟩,⟨Z524,(R Z1770 u51 51),(R (R Z3118 u123 123) u128 128),Z4063⟩,⟨(R (R Z748 u31 31) u47 47),Z2029,Z3551,(R (R Z748 u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2276,Z3829,(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1181 u95 95) u119 119),Z2341,Z3898⟩,⟨Z317,(R (R Z1499 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨(R u92 Z608 92),(R u98 Z1839 98),Z3333,(R Z4103 u103 103)⟩,⟨Z796,(R u34 Z2119 34),Z3635,Z796⟩⟩,⟨⟨Z146,Z1218,(R u127 (R u111 Z2420 111) 127),(R Z3919 u79 79)⟩,⟨Z400,Z1536,(R (R Z2961 u123 123) u125 125),Z4024⟩,⟨Z634,(R u34 Z1922 34),Z3424,Z4125⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2170,Z3690,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1286 u81 81) u90 90),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3941⟩,⟨Z472,(R u34 Z1719 34),(R u63 (R u59 Z3025 59) 63),Z4047⟩,⟨Z693,(R (R Z1984 u47 47) u55 55),Z3495,Z4164⟩,⟨(R u86 Z1052 86),Z2235,Z3760,(R u86 Z1052 86)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u92 Z1439 92),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3963 u79 79)⟩,⟨Z531,(R (R Z1794 u97 97) u103 103),(R (R Z3200 u61 61) u64 64),Z4068⟩,⟨Z778,Z2056,Z3589,Z778⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2299 u47 47) u61 61),Z3848,(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1190,Z2345,Z3903⟩,⟨Z329,Z1504,(R (R Z2907 u119 119) u128 128),Z3997⟩,⟨Z619,Z1867,Z3341,(R Z4110 u103 103)⟩,⟨Z817,(R u34 Z2132 34),Z3642,Z817⟩⟩,⟨⟨Z158,Z1228,(R (R Z2458 u47 47) u64 64),Z3924⟩,⟨Z404,(R u86 Z1546 86),Z2978,Z4031⟩,⟨Z652,(R u98 Z1937 98),Z3445,Z4132⟩,⟨(R u115 Z961 115),(R u59 Z2190 59),Z3725,(R u115 Z961 115)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1308 18),(R Z2670 u51 51),Z3946⟩,⟨Z498,(R u34 Z1726 34),(R u59 (R Z3042 u51 51) 59),Z4051⟩,⟨Z713,Z2016,Z3517,Z713⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2242,Z3764,(R u117 (R u86 Z1059 86) 117)⟩⟩,⟨⟨(R u86 Z287 86),(R u92 (R (R Z1446 u84 84) u90 90) 92),(R u117 Z2781 117),(R Z3967 u79 79)⟩,⟨Z548,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),Z4075⟩,⟨Z782,Z2070,Z3596,Z782⟩,⟨Z1129,(R u111 Z2304 111),Z3861,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1200,Z2363,Z3908⟩,⟨Z353,Z1512,Z2912,Z4013⟩,⟨Z624,(R u117 Z1888 117),Z3372,Z4114⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2151 98),Z3661,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨Z172,Z1248,(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R u1 Z417 1),(R (R Z1630 u31 31) u64 64),Z2997,Z4035⟩,⟨Z664,(R u98 Z1944 98),Z3460,(R Z4139 u112 112)⟩,⟨(R u18 Z971 18),(R u111 Z2214 111),Z3735,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1362 u28 28) u31 31),(R u115 Z2681 115),Z3951⟩,⟨Z517,(R u98 Z1739 98),(R (R Z3097 u28 28) u64 64),(R Z4056 u112 112)⟩,⟨Z722,Z2021,Z3536,Z722⟩,⟨(R u117 Z1069 117),Z2257,Z3816,(R u117 Z1069 117)⟩⟩,⟨⟨Z304,(R (R Z1470 u31 31) u61 61),(R u117 (R u86 Z2788 86) 117),(R (R Z3972 u79 79) u112 112)⟩,⟨Z574,Z1824,Z3317,(R Z4079 u103 103)⟩,⟨Z786,Z2093,Z3615,Z786⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z2317 111),Z3874,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
