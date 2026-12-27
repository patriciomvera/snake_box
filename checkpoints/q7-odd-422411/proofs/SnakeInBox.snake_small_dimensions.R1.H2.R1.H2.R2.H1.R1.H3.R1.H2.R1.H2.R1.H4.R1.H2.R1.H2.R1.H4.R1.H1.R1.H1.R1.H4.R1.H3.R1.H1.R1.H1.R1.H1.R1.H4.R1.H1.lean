import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14027399367) (lf 3375473) (lf 141838208024582)) (node (lf 10403111059) (lf 16443416725) (lf 10403111059) (lf 10403111059)) (node (lf 999887088878043286) (lf 1585320401323098144) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1071953480082833550) (lf 136905574121688) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 10268778631) (lf 8707854109071898132620) (lf 123154966773776) (lf 10268778631)) (node (lf 87421443301523) (lf 972895731106496662) (lf 87421443301523) (lf 87421443301523)) (node (lf 53328528744465) (lf 1071984270166999206) (lf 53328528744465) (lf 53328528744465)) (node (lf 3557187605) (lf 3449251) (lf 3557187605) (lf 3557187605))) (node (node (lf 43432789794827) (lf 123709085573325) (lf 1294366) (lf 43432789794827)) (node (lf 7895918115861830975622) (lf 136904298930391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15503581351) (lf 16175194343) (lf 15503581351) (lf 15503581351)) (node (lf 12416639129) (lf 3211559) (lf 12416639129) (lf 12416639129))) (node (node (lf 113811198697607) (lf 8855446076609772716176) (lf 1835104) (lf 113811198697607)) (node (lf 2080595987) (lf 1810525) (lf 2080595987) (lf 2080595987)) (node (lf 1908873) (lf 16443531443) (lf 1908873) (lf 1908873)) (node (lf 1745101) (lf 3522881) (lf 1745101) (lf 1745101)))) (node (node (node (lf 9799024774) (lf 14564335817) (lf 3342709) (lf 9799024774)) (node (lf 14161240211) (lf 1540278906820018198) (lf 14161240211) (lf 14161240211)) (node (lf 1318945) (lf 1013431976714764448) (lf 1318945) (lf 1318945)) (node (lf 3288719377) (lf 16443613405) (lf 3288719377) (lf 3288719377))) (node (node (lf 10403029131) (lf 8191291231262545068174) (lf 86871619387416) (lf 10403029131)) (node (lf 100615985504407) (lf 66526963769431) (lf 100615985504407) (lf 100615985504407)) (node (lf 123705863954585) (lf 1908841) (lf 123705863954585) (lf 123705863954585)) (node (lf 1396146674501828646) (lf 3383707) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 43433863536647) (lf 132505178595529) (lf 131953073193006) (lf 43433863536647)) (node (lf 7896026205551422750854) (lf 136903762043033) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127005875364007) (lf 16040911023) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466539) (lf 3309875) (lf 1466539) (lf 1466539))) (node (node (lf 7600842271574581174406) (lf 117661972979858) (lf 136355548954736) (lf 7600842271574581174406)) (node (lf 2080595987) (lf 6510321741) (lf 2080595987) (lf 2080595987)) (node (lf 1433647) (lf 16376414386) (lf 1433647) (lf 1433647)) (node (lf 118211393167559) (lf 3457359) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13355786375) (lf 13691871370) (lf 3187075) (lf 13355786375)) (node (lf 1237015) (lf 122610110881991) (lf 1237015) (lf 1237015)) (node (lf 53328528793625) (lf 1884387) (lf 53328528793625) (lf 53328528793625)) (node (lf 16174686383) (lf 16376496348) (lf 16174686383) (lf 16174686383))) (node (node (lf 13624369291) (lf 8781650092016033906830) (lf 123155503644696) (lf 13624369291)) (node (lf 118209782161559) (lf 66526426865689) (lf 118209782161559) (lf 118209782161559)) (node (lf 123156108132496) (lf 16175145191) (lf 123156108132496) (lf 123156108132496)) (node (lf 101167352135830) (lf 3391773) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 87420906365063) (lf 132505178595473) (lf 136351656640566) (lf 87420906365063)) (node (lf 119309428072601) (lf 136904298930377) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515687) (lf 1657386792527724592) (lf 1515687) (lf 1515687)) (node (lf 11946770586) (lf 3506487) (lf 11946770586) (lf 11946770586))) (node (node (lf 3422724115) (lf 14564368595) (lf 3422724115) (lf 3422724115)) (node (lf 1279072873855795220) (lf 15101321431) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 1360112928808026126) (lf 204517015191604) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 127008023109831) (lf 3539287) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 11208417415) (lf 15906513101) (lf 83572547584016) (lf 11208417415)) (node (lf 30238650327059) (lf 118211661586583) (lf 30238650327059) (lf 30238650327059)) (node (lf 6509830169) (lf 131407143526599) (lf 6509830169) (lf 6509830169)) (node (lf 12282388627) (lf 3195139) (lf 12282388627) (lf 12282388627))) (node (node (lf 13691388045) (lf 62128917192783) (lf 100066161770526) (lf 13691388045)) (node (lf 118208171532423) (lf 123709622509781) (lf 118208171532423) (lf 118208171532423)) (node (lf 56628540203047) (lf 16175145161) (lf 56628540203047) (lf 56628540203047)) (node (lf 3825655833) (lf 3473695) (lf 3825655833) (lf 3825655833))) (node (node (lf 113810124955787) (lf 132506252353737) (lf 136353267253326) (lf 113810124955787)) (node (lf 7969822186296669536392) (lf 9150593986187843240136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1450121) (lf 1085498367919390896) (lf 1450121) (lf 1450121)) (node (lf 175925618933792) (lf 3408193) (lf 175925618933792) (lf 175925618933792))) (node (node (lf 10134659219) (lf 16443449557) (lf 10134659219) (lf 10134659219)) (node (lf 1288047087694561294) (lf 14967038111) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 131403384971407) (lf 66527500640313) (lf 131403384971407) (lf 131403384971407)) (node (lf 1035945575865450695) (lf 3490145) (lf 1035945575865450695) (lf 1035945575865450695))))) (node (node (node (node (lf 1138823) (lf 14564270279) (lf 3457393) (lf 1138823)) (node (lf 12013723795) (lf 1761367) (lf 12013723795) (lf 12013723795)) (node (lf 999887088878043278) (lf 1585320401323032608) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1071952929991475342) (lf 136905574121656) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 10268844169) (lf 1695823) (lf 1179664) (lf 10268844169)) (node (lf 100615582834835) (lf 999917878962077846) (lf 100615582834835) (lf 100615582834835)) (node (lf 6509830169) (lf 1044962122311188646) (lf 6509830169) (lf 6509830169)) (node (lf 7852171315) (lf 3482023) (lf 7852171315) (lf 7852171315))) (node (node (lf 43433863536651) (lf 132505178595533) (lf 131951999451166) (lf 43433863536651)) (node (lf 7896026205551489900690) (lf 123709622509721) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 15503646887) (lf 16175194319) (lf 15503646887) (lf 15503646887)) (node (lf 16711622839) (lf 3309863) (lf 16711622839) (lf 16711622839))) (node (node (lf 113811198828687) (lf 1728595) (lf 1884262) (lf 113811198828687)) (node (lf 2080595979) (lf 794717) (lf 2080595979) (lf 2080595979)) (node (lf 1400875) (lf 16443400371) (lf 1400875) (lf 1400875)) (node (lf 14228750536) (lf 3547567) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 1105927) (lf 15638143177) (lf 3375481) (lf 1105927)) (node (lf 14161436819) (lf 122610110882003) (lf 14161436819) (lf 14161436819)) (node (lf 270367) (lf 1013431976714698912) (lf 270367) (lf 270367)) (node (lf 7583703087) (lf 2007277) (lf 7583703087) (lf 7583703087))) (node (node (lf 10403045515) (lf 8781587041621250719886) (lf 100065759117336) (lf 10403045515)) (node (lf 118208171548823) (lf 53332287348761) (lf 118208171548823) (lf 118208171548823)) (node (lf 123705863954577) (lf 66528037642343) (lf 123705863954577) (lf 123705863954577)) (node (lf 1396146674501828630) (lf 3162391) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 43433863667727) (lf 114912858284177) (lf 117659958689846) (lf 43433863667727)) (node (lf 84628054252200188107210772) (lf 136904298930389) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127005338427527) (lf 16040714415) (lf 127005338427527) (lf 127005338427527)) (node (lf 1466523) (lf 3326259) (lf 1466523) (lf 1466523))) (node (node (lf 7674638247921714299016) (lf 1744981) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2080595979) (lf 15101305045) (lf 2080595979) (lf 2080595979)) (node (lf 1360113478899417126) (lf 16376283314) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 113812943986823) (lf 3359063) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 10134610055) (lf 1679437) (lf 3219847) (lf 10134610055)) (node (lf 30238650343447) (lf 122610110881943) (lf 30238650343447) (lf 30238650343447)) (node (lf 53328528793617) (lf 1892455) (lf 53328528793617) (lf 53328528793617)) (node (lf 16174686353) (lf 1958111) (lf 16174686353) (lf 16174686353))) (node (node (lf 13624500363) (lf 1712209) (lf 126454038577176) (lf 13624500363)) (node (lf 100615985488019) (lf 66526963769417) (lf 100615985488019) (lf 100615985488019)) (node (lf 123156108083344) (lf 16712016103) (lf 123156108083344) (lf 123156108083344)) (node (lf 101167352037526) (lf 3359007) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 96216999387271) (lf 132506252353741) (lf 117661569302606) (lf 96216999387271)) (node (lf 6789122479188201341064) (lf 123709622395033) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1368201) (lf 1657386792259289136) (lf 1368201) (lf 1368201)) (node (lf 21475295280) (lf 3522871) (lf 21475295280) (lf 21475295280))) (node (node (lf 1812127763) (lf 14832804051) (lf 1812127763) (lf 1812127763)) (node (lf 1302559) (lf 15101321423) (lf 1302559) (lf 1302559)) (node (lf 97318524510375) (lf 2040053) (lf 97318524510375) (lf 97318524510375)) (node (lf 118211393151111) (lf 3318163) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13355901063) (lf 15906611405) (lf 86871082516496) (lf 13355901063)) (node (lf 30238650327047) (lf 122609976533143) (lf 30238650327047) (lf 30238650327047)) (node (lf 270353) (lf 131407143526567) (lf 270353) (lf 270353)) (node (lf 1499315) (lf 3293443) (lf 1499315) (lf 1499315))) (node (node (lf 1171471) (lf 53331750412305) (lf 113260301500446) (lf 1171471)) (node (lf 118209782210711) (lf 136903762043093) (lf 118209782210711) (lf 118209782210711)) (node (lf 1324114369164140550) (lf 1941613) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8120639543) (lf 3490079) (lf 8120639543) (lf 8120639543))) (node (node (lf 113811198697611) (lf 123709085524113) (lf 1753174) (lf 113811198697611)) (node (lf 7969822190145161576584) (lf 9150593986187708924056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1908913) (lf 1085498367650955440) (lf 1908913) (lf 1908913)) (node (lf 178126521466952) (lf 3440961) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 10403094675) (lf 14564368533) (lf 10403094675) (lf 10403094675)) (node (lf 88521357615247) (lf 14966972575) (lf 88521357615247) (lf 88521357615247)) (node (lf 792729753094504590) (lf 1693419988130267192) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1035941177416278150) (lf 3514795) (lf 1035941177416278150) (lf 1035941177416278150))))) (node (node (node (node (lf 1204359) (lf 15638012103) (lf 3482023) (lf 1204359)) (node (lf 14161207443) (lf 1540279456911474710) (lf 14161207443) (lf 14161207443)) (node (lf 999887088878010510) (lf 1585320401054597152) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1450033) (lf 136905573990584) (lf 1450033) (lf 1450033))) (node (node (lf 1138699) (lf 1504246261309030414) (lf 131951059927056) (lf 1138699)) (node (lf 118207768879251) (lf 999917328870719638) (lf 118207768879251) (lf 118207768879251)) (node (lf 6509830161) (lf 1071984270166769830) (lf 6509830161) (lf 6509830161)) (node (lf 3825639445) (lf 3514795) (lf 3825639445) (lf 3825639445))) (node (node (lf 25840603750407) (lf 114912858316945) (lf 136350046027806) (lf 25840603750407)) (node (lf 7896026202252887867526) (lf 136903762043081) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15503515783) (lf 16175194287) (lf 15503515783) (lf 15503515783)) (node (lf 16711622809) (lf 3359023) (lf 16711622809) (lf 16711622809))) (node (node (lf 7600770206283894702214) (lf 14430150867) (lf 1966192) (lf 7600770206283894702214)) (node (lf 253979) (lf 761933) (lf 253979) (lf 253979)) (node (lf 11745452171) (lf 15235440819) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 3178821) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2617368583) (lf 8560262142083443769480) (lf 3424633) (lf 2617368583)) (node (lf 1677893651) (lf 119311441748167) (lf 1677893651) (lf 1677893651)) (node (lf 18144022437905) (lf 1013431976446263456) (lf 18144022437905) (lf 18144022437905)) (node (lf 7583703057) (lf 2007261) (lf 7583703057) (lf 7583703057))) (node (node (lf 11476787339) (lf 8781650092566125297806) (lf 113259898847256) (lf 11476787339)) (node (lf 100615582834823) (lf 66526426882073) (lf 100615582834823) (lf 100615582834823)) (node (lf 123705863905425) (lf 66527500755017) (lf 123705863905425) (lf 123705863905425)) (node (lf 1396146674501730326) (lf 3424537) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 87420906365067) (lf 132506252353743) (lf 1490998) (lf 87420906365067)) (node (lf 101715631349911) (lf 123709622493337) (lf 101715631349911) (lf 101715631349911)) (node (lf 127005875298439) (lf 1080995317645164718) (lf 127005875298439) (lf 127005875298439)) (node (lf 1400987) (lf 3359031) (lf 1400987) (lf 1400987))) (node (node (lf 7674638256168252850312) (lf 5973385237) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10671579283) (lf 15101305037) (lf 10671579283) (lf 10671579283)) (node (lf 1360113478899417102) (lf 15168323762) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 127008023060679) (lf 3424599) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11208351879) (lf 14027432139) (lf 3416479) (lf 11208351879)) (node (lf 47830836387863) (lf 122609976631495) (lf 47830836387863) (lf 47830836387863)) (node (lf 6509830175) (lf 1612345848116297766) (lf 6509830175) (lf 6509830175)) (node (lf 1466419) (lf 1949918) (lf 1466419) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 53331750412365) (lf 1245208) (lf 7453250302387237781643)) (node (lf 118209782145171) (lf 66526963769369) (lf 118209782145171) (lf 118209782145171)) (node (lf 19596214316) (lf 136905372803273) (lf 19596214316) (lf 19596214316)) (node (lf 100617260679318) (lf 3408159) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 96217938927759) (lf 123709085556881) (lf 1687630) (lf 96217938927759)) (node (lf 7969714099905612644488) (lf 136904298930329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1908903) (lf 1085498367919587536) (lf 1908903) (lf 1908903)) (node (lf 21475295264) (lf 3350935) (lf 21475295264) (lf 21475295264))) (node (node (lf 3422740499) (lf 16443416787) (lf 3422740499) (lf 3422740499)) (node (lf 1288047087694594070) (lf 15101321375) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 97318524510351) (lf 2007253) (lf 97318524510351) (lf 97318524510351)) (node (lf 127007486173319) (lf 3375457) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 13356032135) (lf 14832738445) (lf 113259361976336) (lf 13356032135)) (node (lf 47832447049751) (lf 999917878962176198) (lf 47832447049751) (lf 47832447049751)) (node (lf 6509830161) (lf 127008828350631) (lf 6509830161) (lf 6509830161)) (node (lf 12282388627) (lf 3326211) (lf 12282388627) (lf 12282388627))) (node (node (lf 25840603766799) (lf 62127843434513) (lf 117658348077086) (lf 25840603766799)) (node (lf 118209782145159) (lf 119311441764505) (lf 118209782145159) (lf 118209782145159)) (node (lf 12282355879) (lf 16175177933) (lf 12282355879) (lf 12282355879)) (node (lf 66524279136281) (lf 3326245) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 96217938911367) (lf 132505178546321) (lf 131955757547606) (lf 96217938911367)) (node (lf 7969822190145161560200) (lf 761939) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515657) (lf 1085497268139327664) (lf 1515657) (lf 1515657)) (node (lf 1679561) (lf 3473729) (lf 1679561) (lf 1679561))) (node (node (lf 12013707411) (lf 16443482325) (lf 12013707411) (lf 12013707411)) (node (lf 122606352326807) (lf 1008928926440472734) (lf 122606352326807) (lf 122606352326807)) (node (lf 1071953480082866342) (lf 1693419988130136120) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1035945575462789254) (lf 3539297) (lf 1035945575462789254) (lf 1035945575462789254))))) (node (node (node (node (lf 1204363) (lf 13490512009) (lf 3539313) (lf 1204363)) (node (lf 12013756563) (lf 1540279456911376406) (lf 12013756563) (lf 12013756563)) (node (lf 999886538786652302) (lf 1013431976714764496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 3288719405) (lf 136904768684216) (lf 3288719405) (lf 3288719405))) (node (node (lf 9597722763) (lf 8781650092566125297862) (lf 136349106503696) (lf 9597722763)) (node (lf 87421443301511) (lf 1777753) (lf 87421443301511) (lf 87421443301511)) (node (lf 88521357598865) (lf 1071983720075411622) (lf 88521357598865) (lf 88521357598865)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191))) (node (node (lf 43432789794823) (lf 123709085573321) (lf 1425454) (lf 43432789794823)) (node (lf 7896026205551489900678) (lf 119311441666201) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 100617059360903) (lf 16040911055) (lf 100617059360903) (lf 100617059360903)) (node (lf 136351858475160) (lf 3457327) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 7600842271574581174410) (lf 14430134419) (lf 2031736) (lf 7600842271574581174410)) (node (lf 221203) (lf 6510321749) (lf 221203) (lf 221203)) (node (lf 11678343306) (lf 16376414418) (lf 11678343306) (lf 11678343306)) (node (lf 56630687948871) (lf 3342661) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 4765048839) (lf 13826097355) (lf 3449251) (lf 4765048839)) (node (lf 14228299922) (lf 119311441748119) (lf 14228299922) (lf 14228299922)) (node (lf 2214846489) (lf 1859683) (lf 2214846489) (lf 2214846489)) (node (lf 11879702673) (lf 1941725) (lf 11879702673) (lf 11879702673))) (node (node (lf 13624270987) (lf 8781650092566125265038) (lf 117657945423896) (lf 13624270987)) (node (lf 118207768879239) (lf 66526963769429) (lf 118207768879239) (lf 118207768879239)) (node (lf 123156108132504) (lf 132506789404873) (lf 123156108132504) (lf 123156108132504)) (node (lf 101167352135846) (lf 3522841) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 96216999387275) (lf 123709085573265) (lf 131953610063926) (lf 96216999387275)) (node (lf 119307817394327) (lf 136903762026649) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450151) (lf 1657386792527921200) (lf 1450151) (lf 1450151)) (node (lf 12013887643) (lf 3424567) (lf 12013887643) (lf 12013887643))) (node (node (lf 7674638256168252833928) (lf 7852433429) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10671579275) (lf 123160135106764) (lf 10671579275) (lf 10671579275)) (node (lf 1360113478899384334) (lf 2007157) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 118210990497927) (lf 3490135) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13355835527) (lf 14832771277) (lf 3383707) (lf 13355835527)) (node (lf 47832447000599) (lf 122609976631447) (lf 47832447000599) (lf 47832447000599)) (node (lf 270361) (lf 131407277777123) (lf 270361) (lf 270361)) (node (lf 168228769128466) (lf 3162371) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 13691363466) (lf 53331750412361) (lf 136349643374616) (lf 13691363466)) (node (lf 100615985488007) (lf 66526426767385) (lf 100615985488007) (lf 100615985488007)) (node (lf 1368103) (lf 16712081641) (lf 1368103) (lf 1368103)) (node (lf 1515577) (lf 3440927) (lf 1515577) (lf 1515577))) (node (node (lf 96217938911371) (lf 132505178579089) (lf 131955220676686) (lf 96217938911371)) (node (lf 7969822190145161576596) (lf 136903761928345) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515697) (lf 1085498367919587504) (lf 1515697) (lf 1515697)) (node (lf 21475229728) (lf 3375425) (lf 21475229728) (lf 21475229728))) (node (node (lf 5570453523) (lf 14832836821) (lf 5570453523) (lf 5570453523)) (node (lf 1288047087694594062) (lf 14967038159) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 131403519221931) (lf 16712114389) (lf 131403519221931) (lf 131403519221931)) (node (lf 127008023044231) (lf 3440993) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 7305658333200028598407) (lf 15906480269) (lf 117657408552976) (lf 7305658333200028598407)) (node (lf 84023517438318590189256710) (lf 999917878962176150) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 794657) (lf 1071984270166999238) (lf 794657) (lf 794657)) (node (lf 1466515) (lf 3350935) (lf 1466515) (lf 1466515))) (node (node (lf 43433863553039) (lf 62128917192721) (lf 123155906297886) (lf 43433863553039)) (node (lf 6715326495144419672198) (lf 123709622509769) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745419399) (lf 16108069068) (lf 11745419399) (lf 11745419399)) (node (lf 8120639513) (lf 3162407) (lf 8120639513) (lf 8120639513))) (node (node (lf 113810124955783) (lf 8265082710607389065360) (lf 136353804124246) (lf 113810124955783)) (node (lf 1269787) (lf 761883) (lf 1269787) (lf 1269787)) (node (lf 1908921) (lf 16443531475) (lf 1908921) (lf 1908921)) (node (lf 1745097) (lf 3506497) (lf 1745097) (lf 1745097))) (node (node (lf 14161191059) (lf 14832803989) (lf 14161191059) (lf 14161191059)) (node (lf 122606218076303) (lf 1585320401323098192) (lf 122606218076303) (lf 122606218076303)) (node (lf 1071953480082866318) (lf 1693419987324829752) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 7047159881) (lf 3424615) (lf 7047159881) (lf 7047159881))))))
set_option maxRecDepth 65536 in
private def p2568065 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b2235c20903c5 0xeca236c2310402 0x11be1eb83b3882e 0x105c1eb447181ea) (w 0xe9e1d383e088e7 0xeec0ec83a507bd 0x1036207840c87c3 0x11de1bd847587b6)) (q (w 0xf12163c2c703c5 0xecc1fa4479882e 0x11f620b83f488f7 0x11aa239c4730789) (w 0x92c0f1446b842a 0x62c0ec4245848a 0xf1c20283b88497 0x424171830288ff))) (q (q (w 0xc141bc83528903 0xf5c1fa840103b2 0x10060cf800886f3 0x6a2241c0bb020d) (w 0x82415144858376 0xf5c0ea44878402 0xea61e283a90913 0xf16088809301f1)) (q (w 0xdaa235c27108d5 0x11bc07c448b86e6 0xb4c186448d83ae 0xcd619a8380891f) (w 0xf7c1fdc3fb07f1 0xfa620283e88923 0xf3a202c2590619 0x11ec18143a18742)))) (q (q (q (w 0x76c1cf83e6879f 0xbac0f1439f877a 0xaf416343bd85da 0x5bc1d183c6857b) (w 0x9040f142c787ba 0x124e20b83cc878f 0xf5a24ac47506f9 0xe941e844978926)) (q (w 0xeee1dd81ad07a3 0xfb61db840f07d9 0x102c1f5c41707d5 0x12661d083b6882f) (w 0x117e22581bb08bd 0xe961d283f90605 0xfe607780590205 0x2224dc3e503b5))) (q (q (w 0x40a24ec0ef01da 0x284080449f80ae 0xdcc1c244a181da 0x129601681d08947) (w 0x41a253c49103ad 0x41a254c0ef00ae 0xda2255c06305f6 0xb1c0eb44ad86e6)) (q (w 0x12be1b98380858f 0xc92258c33d06b1 0x60a259c1410662 0xf8407c44b582ca) (w 0x1ec13f808e87c3 0x5bc23f80f880f7 0x28c0cc81b084ff 0x824105835a88ff))))) (q (q (q (q (w 0x12de1d184028417 0x8420fac1f5045d 0x55c0c04215842a 0x12ee0b381d08973) (w 0x111a1cbc411072d 0x9ec04744bd80c6 0x13060dd8466897f 0x130e0b6847303ad)) (q (w 0x2ce05b80b30011 0x13160dc81bb086d 0xdf2124c24903c5 0x6ec0ec44c7837a) (w 0x100c1d183dc8993 0x100e24b81aa8747 0xf421044cb83aa 0xcac23244cd887e))) (q (q (w 0x13460a7817e899f 0x28605380a10011 0x22126c24d060d 0x62421244d380ba) (w 0x10960b4818b0892 0xa9414f820303f5 0xffe20783fe8893 0x13561a381f10461)) (q (w 0xd62235c46b0545 0x78a26bc35502b6 0x78a26cc2b9057e 0xab41be44db85a2) (w 0x137e19f839089bb 0xe061c0815f0709 0x8c2123c247078d 0x6c21e3c34b00c6)))) (q (q (q (w 0xf92270c1b502a2 0xe5e0ed8001072e 0xda41f2c3490621 0x96612c81e289c7) (w 0x6d2187c30f06d1 0x66c0e844e58336 0x4d61cf813489cf 0x40a1cfc3410621)) (q (w 0xc02274c04d0256 0x125c0ec44eb894e 0x85c10e806a892f 0x3d41f6828489db) (w 0x13be23d830087db 0x66c1b644f181ea 0x6ac24c80f889e7 0x125624a81d489eb))) (q (q (w 0x96226dc2cb09b5 0x11ec182425384a6 0xbdc0f882a484b3 0x1346268818288f7) (w 0xac11644f78696 0x49c082422d8062 0x13ee0cd836889f3 0x6aa1e8c3d107dd)) (q (w 0x96407a43ef8932 0x126611b830484b3 0xf320edc3e703b5 0x7521e6c30108fa) (w 0x11f61fe83e7874e 0xa7a1e9c3e307a5 0xa7227ec29d0036 0xa7227ec4fd03f6)))))) (q (q (q (q (q (w 0x8e41a844ff854e 0x140e04e80f48a03 0x141610d8219060d 0xccc1908151070d) (w 0x14261b983908a0f 0xc02285c0510011 0x11d40ea450d88fa 0x144617583908a1f)) (q (w 0xa72126c2f30499 0x6e40ec451383e2 0x1f603e808e8a2b 0x13a21e3c2fb078d) (w 0xe6c00044e985ea 0xe761ce80008737 0xec2000c3990001 0x103c1d64399882a))) (q (q (w 0xebe1f183ae875b 0xefa1d5c4110755 0x104c00043b18822 0xe6e1f9839a8003) (w 0xe721dfc3d50795 0x86c1ac439d87aa 0x1c04484ba8797 0xf8e1d381d687ab)) (q (w 0x6aa1e4c39b0791 0x39428143f387a6 0x104619e84d6881f 0x104e1b4827506d9) (w 0x84220ac3410729 0xbe1178227005e 0x9a2113c33f0a21 0x22c134433f810a)))) (q (q (q (w 0x145e01681668a23 0x11d60ec847506fd 0xd641aa81850652 0x1466131836a86ab) (w 0x22187c195061d 0xa9228dc0b5017a 0x25c142451d84ce 0x148602881048a3f)) (q (w 0xd4a1bbc37709bd 0x7521d1c1d90746 0xcbc18f45238246 0xa8a292c1ed0682) (w 0x9941b345278156 0x214004452986ea 0x14b60f6829c8a57 0xe5a297c31109e5))) (q (q (w 0x7dc15145318082 0x2bc05280088a67 0x22e04583d4814b 0x23a1eac19b035d) (w 0x1e606d80dd00f2 0xe4229ac0b90a65 0x8d42984537867a 0xb1415d81e28a63)) (q (w 0xb5c16781e28577 0x14e60cc81b485af 0xd6a1d2c2330749 0xa4418f453b8466) (w 0x14f62488304863f 0x14fe0f1833d0a11 0x14461b3851106d1 0x78a28fc2ab0a3d))))) (q (q (q (q (w 0x77c177437786ee 0x150e04e80f88a83 0x151613380b5053d 0xb62121c2430491) (w 0xba124c1dd03c2 0xdbc1b5454783d2 0x152e0cf81d08a93 0xe1a2a6c2a90609)) (q (w 0xaf4293454f838a 0xc2c16883bc857b 0x24c27a42d1861a 0x149e1a6839489eb) (w 0xc422a8c0190a55 0x222a9c1810296 0x6fc2284555809a 0xad40df850c88a3))) (q (q (w 0x3a4075839a8a1b 0x3ae12b84b081d3 0xe6e13c827106cd 0xc92258c0530301) (w 0x4c406945578282 0x156e13882688ab3 0xcfa2aec1410641 0xcac23a427184e2)) (q (w 0x584037433f8316 0x157e07280f688eb 0x8ba041c0830011 0xf1e1e38215842a) (w 0x7d2117c46b045d 0x7c419341f5868e 0x15860e5836888d7 0x11ea28ac18b0a29)))) (q (q (q (w 0x7c60f884d5045e 0x1192117c47302d5 0x124c0d444738686 0x121c2a3447b87ae) (w 0x1c062448783ba 0xd0c1ca40c58006 0x158e24981ac8a8f 0x3c20fac05f03e9)) (q (w 0x13ea046c0e7011a 0x12c20d40e786e6 0xf420e4565807e 0xf8220ec5650876) (w 0x62c1a745658316 0x29c02e8104869f 0x55c0a8817c820b 0x148609385208acf))) (q (q (w 0x5ea2b4c27304d1 0x115a2b5c15702a2 0x82a11fc23b047e 0x174083420b8682) (w 0x51e0a381b48adb 0x10d22b7c04d0a15 0x12fc0694571856a 0x29c01084bf81b6)) (q (w 0x12c609f84b08ae7 0x15d612a825b03c5 0xe4c00980190301 0x15e60aa83828aef) (w 0xc0a2bdc1e104bd 0x129c182457d8472 0x16060ab835c8aff 0x78a2c1c253060d))))))) (q (q (q (q (q (q (w 0xe4c115458584ba 0xd0c1ad42298452 0x161e05b80088457 0x5f22c4c0b50011) (w 0x6022c5c181005a 0x120a2c6c15b02aa 0x8442364483893a 0xd241ca446d83ba)) (q (w 0x164611c83048b1f 0x1352138c28f04e1 0xbec0fa428f85ee 0x135617b851283eb) (w 0x1482259c3410965 0xd1c2354513814e 0x51e05e814688d7 0x121a15ec2f90579))) (q (q (w 0xbdc0f8448785ee 0x14861f2855283e3 0x1a21e3c2fb078d 0x31a033c0670006) (w 0x7c2034c0c3000a 0x142b940c3868e 0x7c617c8482818f 0xf1a241c1230a19)) (q (w 0x79c22a43c780c6 0x154e18d83688a1b 0xda2b9c05b0011 0x53c1ea4037843e) (w 0x38c070839c843f 0xf5400c81b081c3 0x51c2c445938336 0xf940fb8324828f)))) (q (q (q (w 0x7ac11445898622 0x165617b839483d7 0xe0a045c08b06d5 0x24c217459786e6) (w 0x46420c442f813a 0x2542254119823a 0x476220842f0856 0x43608681110841)) (q (w 0xc3a128c2510455 0xdec242831506de 0xc3e20683a107fe 0xf5c18ac18b03ad) (w 0x6e408781d487ff 0x9fe025827e885f 0x1022225c10b0ac9 0x4e423143bf877e))) (q (q (w 0xdaa2b2c44d0813 0x100c28a45998336 0xf940b345158372 0x123e094848e8b37) (w 0x10022cec13f0301 0x14e2c5818100a6 0x4ea24cc2b30931 0x5b60b5816d001a)) (q (w 0x93e179824f0619 0xbce1b6841304d1 0xe522cfc03b0301 0xabc0ed45a1868a) (w 0x11be23785228b47 0x165c291c3330621 0xcdc16b83868b4b 0x15d22d3c1c5067a))))) (q (q (q (q (w 0xb36184830b059a 0xbfa128c32904a1 0xef418442ff8566 0x95e12b85848b53) (w 0x165a2c2c0a30011 0x9741ad45ab82b6 0x95426d425d865e 0xb3609682cc84ab)) (q (w 0x65a197c2a908cd 0x124c24443c98792 0x16b61d9848889b7 0x1162264c1890991) (w 0xc0418182a90476 0x16be0dd844c8477 0xfbe04e83ef0a05 0x12321f6c2dd07d9))) (q (q (w 0x274265403d807a 0x16c616b83848a07 0x103a2d9c0610305 0x11a415485b589de) (w 0xc0415484268b6f 0x8fc211423b8476 0x109e07284f0847f 0xc92278c5430899)) (q (w 0x25c26545438666 0x114421545b98372 0x714251442b898a 0x16ee1b9851088a3) (w 0xdcc2cb85230a21 0x34416782f70a23 0xb8c27742cf88a2 0xdcc1c044ef881e)))) (q (q (q (w 0x140a2dfc2a70b7b 0xb7c1e645c18376 0xaa40dd83ef0356 0x11340ca8467013a) (w 0x6141288442879b 0x10340ec824b06fe 0xc041fe83f7074e 0x111415481bb05c6)) (q (w 0x42409883cd0872 0x66c16782fb088e 0x113c17185b6879b 0xaa427743ef8886) (w 0x9441f74443889a 0x764125837f030a 0xff41fb83a7081a 0x10e40dd82e30602))) (q (q (w 0xbec23382a90886 0xbec0848131088e 0x7040d84251859e 0xaa4171842687df) (w 0x119c1f780910882 0xf3412882fb0212 0xbdc22d8461059e 0xb3e1f1840684a3)) (q (w 0xd3c19481c50705 0x62c0eb83dd096e 0xcf40e285b0869f 0x111c1c5834f08ca) (w 0x13c21a7c1090676 0xf5c1d984550096 0xd5a1e6c18b03ae 0x11941c983370326)))))) (q (q (q (q (q (w 0x4c4084834f079a 0xd3e2208251088e 0xcdc11f84250afd 0xe040e282a70706) (w 0x75a1e6c4470716 0xff419b83a7084a 0xa9c06883010706 0xdcc28485bd05c2)) (q (w 0x4241e684470212 0x11841a7812704a2 0x8ee171823a81a3 0x119c21184c90899) (w 0x8ec1fe83a7069f 0xbf40938461088e 0x34414182510212 0xb3c0c5850081a3))) (q (q (w 0x169c1ab423b8316 0x7040cd81b0859f 0x94417e80fd079b 0x1f2068c0d10506) (w 0x3dc22040fd8502 0x15f4248824a87c7 0x346068845a87ef 0x34606882f90261)) (q (w 0x153a203c2c908a1 0xf7425b83530652 0xd4e11c818b03ae 0xc0407082350b45) (w 0xfec07b84990606 0x3861eb83df0766 0xb9e17482e703b5 0x61c11b82350269)))) (q (q (q (w 0xc0c18081a504da 0xfd407881d503ae 0xed41d9839907ae 0x12c17180e50abe) (w 0xe7417380e081e3 0x1264039809b01c6 0xecc1fd80f701f2 0x6ec0ea83d707be)) (q (w 0x111c078844080e7 0x344093845508c2 0xb9a068c2510212 0x2c41e640e1873a) (w 0x3c60c4842281c7 0x110207cc14f06ad 0xb7c1f6413585f2 0xfb42da41878b6a))) (q (q (w 0x39404e81150b7e 0x61a0d2c45b089a 0x113404e8115065e 0x61e22d81a5013b) (w 0x36c069827b00f9 0xbcc0a1831081a7 0x70423f819b07aa 0x6ec2d64187830e)) (q (w 0x8d619b82ce834b 0x1152128c337070d 0x101c0c3426d85ee 0x454039427b88ce) (w 0x9ec136844d0096 0x61c0718447030e 0x38e1c980ea80e7 0xbfa039c07308c1))))) (q (q (q (q (w 0x71412840eb846e 0x8de0c58464830f 0x9460dd82a906fd 0xa9c15484510889) (w 0x10f408f82e309d6 0x47c1a9426d85f6 0x47c275427b88ca 0xb8c22a827b054e)) (q (w 0xaa4275427b84da 0x11a2167c459023e 0xf7c15483fb0afa 0xb3c08f81d709d6) (w 0xb8c1fb42cf85c6 0x114c22e845f023e 0x9b6136827b059e 0xb8c27582a7030d))) (q (q (w 0xcbc2754187823e 0x61c22d811f05c6 0x61e039844704da 0x8d60c283930469) (w 0x1bc0368027006d 0x1304226402786b2 0xc041fe83a703aa 0x47c01bc2e3065e)) (q (w 0xf7c1d2802680db 0x47c17181d50046 0x8d4036845f083e 0x61c0c28189046e) (w 0x9e06884470726 0x1b60e283330705 0x9e01380730269 0x7040d9815301a5)))) (q (q (q (w 0x1cc22080a907de 0x9e230802701a2 0xf8a039c3ab0935 0x133c1bd40d181be) (w 0xb8c1e7855e81a7 0x4540918428830f 0xe4c18f8506822b 0x44c09084288247)) (q (w 0x106c08884188227 0x4c27241118226 0xa9410182da8227 0xdcc2bc4121853e) (w 0x8d625184668367 0x123a11bc059020d 0xd0412e426d85ea 0x9ee1a585b284bb))) (q (q (w 0xf1a091c3330245 0xf942b342a58696 0x22e0cf808a859f 0x15ea113c375044d) (w 0xca41ae42db83be 0x116c156843485bf 0xba629681e285cf 0x2d41b582790241)) (q (w 0x2d61338545033a 0x1382090c1bf0869 0xc4417941bf8336 0xbfe02a84f884f3) (w 0xf5202ac0550265 0x744015813d0ad6 0x9e218fc19b02ca 0xcfa197c0070336)))))))) (q (q (q (q (q (q (q (w 0x48622384630242 0x41c080804d0265 0x47c2b88120867f 0x7440b184c28243) (w 0x484058832e86a7 0x16140df4359837e 0xffa090c12106b2 0x48423243598766)) (q (w 0x8be11781d68243 0xdaa1c1c34b0461 0xc7c090438784ca 0x21409e8538874b) (w 0x120c21a43ab89e6 0x2418883aa876b 0x48623383a50242 0x78a1d2c3430461))) (q (q (w 0x2c41da43ab8822 0x6fc25d832f05c6 0xb8e090819b0b42 0x80e101820701b1) (w 0xce41ae8157043d 0x1102103c22103c6 0x81c119857104b2 0xe2c27080910162)) (q (w 0xc401480ef071a 0x104c04482690012 0x4840cd84f309f6 0xa618882e301be) (w 0x21e043808906d9 0xa6233811f0051 0xdb2044c375070d 0x6760ce820784ce)))) (q (q (q (w 0x87e004851b0a39 0x7c40cd80ef0949 0x9660c683a28443 0x9061208227048d) (w 0x1062171c1e90779 0x31408343398236 0x7d60fa8008870f 0x11321dac03f06a5)) (q (w 0x59427b43c78372 0xf3e07784e8879b 0xa8a19cc1170671 0x10fa1f1c0170026) (w 0x4360888431021a 0x44623081250845 0x1102092c1170869 0x24c23843ed8216))) (q (q (w 0x85c1e543ef885e 0xfd617c85348797 0x9b613682010579 0x4b612d812d0619) (w 0x3d215ec11f08c1 0x7742a043bb8776 0xeee04983ba87ef 0x76215fc2bf0779)) (q (w 0x47c18043ff8856 0x102620481a8880f 0x46c00483cf0831 0xbc41ca43cf822e) (w 0xe8e11e83a28823 0x1052110c2210011 0x100425d441985f2 0x53405e84e48837))))) (q (q (q (q (w 0x107e17885a0829b 0x16640a1829709c9 0xd240a08542884f 0x7dc0a583268853) (w 0xc641ca442f8692 0x70c0a181ae8873 0x129c18141af8336 0xc3e0dd830e887b)) (q (w 0x9ce139827d0b31 0xfba13ec27d0701 0xbc420a43ef8216 0xf6c26484228887) (w 0x6541c68368888b 0x4e422283a1090a 0x4ac233831108c6 0x3941dd444f8212))) (q (q (w 0x118c09c8441086a 0x6141d4816e8777 0x6541b4838906ba 0xe8418784850652) (w 0x107423184450272 0x107c22383bb025a 0xbc420281090622 0x111c22784670376)) (q (w 0xef420282eb04a6 0x107c22182bf05e2 0x6541da4253889a 0x13a40c585150846) (w 0x2423283cf01de 0x111c13683f5086a 0x7b415180910b1e 0x112c232438985e2)))) (q (q (q (w 0x11040dd804b0743 0x2442c784470712 0x119c17881ed0546 0xef415f82e904ce) (w 0x94c22a82eb05da 0x108a174c44d05e2 0x8cc11e830d0256 0x96c095830c8713)) (q (w 0xe2408b825884b7 0x119421a84230656 0x6341d1425988c6 0x96c12c8466831b) (w 0xbb4178826d098a 0x108a12cc2bf077a 0xfbc21a812d031a 0x119408580e50656))) (q (q (w 0xbc40dd844108c6 0x1154129825908ce 0x113417483bd057e 0x11c04c839c831b) (w 0x157c07a81db0082 0xecc07282af0566 0x7641eb844108c2 0x86c1e58355030a)) (q (w 0x11e0dd8213042e 0xc0c04d80990a61 0xfec07a855f01d6 0x3941eb83df0766) (w 0x9ac220846103aa 0x10641a0804705de 0xaf423381bb05c2 0x1002023c455031a)))))) (q (q (q (q (q (w 0x11f42be40eb8b16 0x119c0dd846108ca 0x11c0edc455057a 0x11e226818d05c2) (w 0xe5a129c2df061d 0x1240218075055e 0x12140d6832d0602 0x124c18783fb02de)) (q (w 0xf5c1ed83df08f2 0x10e0dd813903b2 0x144026854b0011 0x13b4037851701f6) (w 0x6241ae842302c2 0x84c1708043030a 0x111c10e821b042e 0x118408f846308ce))) (q (q (w 0xfdc1d5834508aa 0xc4429482ef042e 0xeda024c047031a 0x10c2af818504a6) (w 0x1104231804b0272 0x12415e846708c2 0xd142238455089a 0x84c17083f70756)) (q (w 0x14a4177821b042e 0x76c0c680470622 0x10e22682e1031a 0x41a023c2c10b79) (w 0x16aa024c10100aa 0xec0c3405582ae 0x7520b0c1b302f6 0xff41d38161036e)))) (q (q (q (w 0x118411f84070882 0x165a0b0c055057a 0x584037847502ba 0x9c4024812f00aa) (w 0x85c10e82a70592 0x158417783810392 0xc44271852906ce 0xb842d0858f072a)) (q (w 0x126021804706e6 0x40400480510265 0xe041388107067e 0xdcc1cf83670ac2) (w 0x9f2028c043072a 0x15bc035405584ee 0xc5c2cb815702ba 0x41c19f850a80d7))) (q (q (w 0x1ac1b3856104e2 0x4ce1b981330702 0x109408c823f0879 0x111c035811988c2) (w 0x9c4080406b869a 0x1ac1b385610702 0x22c028834d0266 0xdcc02482e1072a)) (q (w 0x154177821d042e 0x165a028c043008e 0x462035c3370b02 0x55c0ae806f80de) (w 0x4bc22383330b2e 0x14403585270233 0xbbc1c78217043a 0x10c02382e100aa))))) (q (q (q (q (w 0xb241c040478092 0x10c1b980470093 0xc442148118808f 0xe04145829106ce) (w 0xe3c10b821d00d6 0xdcc170805505de 0x11c02482f105f2 0x13ea021c04306e6)) (q (w 0xe842204047871a 0x5741068575083a 0xf542238091036e 0xc5c2a282210546) (w 0xafc0a681ed0636 0xc441f2839f077a 0x10c1ca8273008e 0xe541cf80468093))) (q (q (w 0x704097806e80a3 0x154c1ea815702ba 0x5341108447071a 0xe540cd82e10b1e) (w 0x9cc177821d042e 0x146021804900a2 0x144023c311008d 0xc6422440518086)) (q (w 0x99c051819d043e 0x1440028007016a 0x12602183950092 0x124023838d084d) (w 0x6bc18840478086 0x10e021804701ce 0x111a023c1470369 0x143423140498972)))) (q (q (q (w 0xdcc19a853e80a3 0xc2403d80d480ab 0x1be11c853c80d7 0x65a03dc1b903a9) (w 0x1662051c371077e 0x9ec2b940b584c6 0x66404081d081ab 0x46610a83828103)) (q (w 0xf540a485510a5d 0x4ce0b284d0825f 0x12205ac36f0169 0x1261c9803b0096) (w 0x7940d583d1050d 0x4ac2ba830a828f 0x4ac12d85a88293 0x22402185828257))) (q (q (w 0x4ae17a812a829b 0x25615680950509 0x5760b38517070d 0x9a0b0c2d70945) (w 0xb4c096416785ea 0xdea096c2cd077a 0x95c1ae416f8a1e 0x61e23881d482f7)) (q (w 0x5aa097c165025d 0x824130416b8316 0x6e404983e0831b 0x6ec24b8484832f) (w 0x6e408784f48333 0x6ce04b8514833b 0xd4c06f835901ed 0x43c21f41b58316))))))) (q (q (q (q (q (q (w 0x10a0edc1150862 0xa1a104c3930b2a 0x85e155820d812e 0x44a10dc54708a9) (w 0xab424a4015802a 0x10ec07480f48227 0x166c27940e98122 0x6fc0038081010a)) (q (w 0x87e0778586843b 0x8861ca834708a9 0x2ec110832f0011 0xe540df821d016e) (w 0xe5410e8278816f 0xf421f40bb8336 0x91412384250842 0xc7c223834d0452))) (q (q (w 0x13cc07382990242 0xac1f680890622 0x2dc10d80910062 0x6fc05d819b072a) (w 0xae1ca821d0012 0xf540e181210999 0x434261822f026e 0x8a41228247084a)) (q (w 0xbca01ec0c10532 0x13cc209803d0162 0x5941888447069a 0x58c004802d0066) (w 0x6fc10e802b09ce 0x66c1ca80b70436 0x3a41e1816c8057 0x11406f84e702c6)))) (q (q (q (w 0xecc23c848d01ea 0x74c21683d7021e 0x50c1ea81b70382 0x111c22b843b0316) (w 0xac1898349068e 0xe540df8091034e 0x252015c0b70436 0xab41f58495016a)) (q (w 0x43c0e9845907ae 0x10b4229818b0386 0xf60db84570876 0x111c01e834704f1) (w 0xf62c9821d0336 0x70c087811308b1 0x10ec216845306de 0x6dc01e834b09c6))) (q (q (w 0xac2c980ad017a 0xe5410d819b016e 0x11dc125402b837e 0x11602581b4807b) (w 0x108a04ac47b0495 0x62c0c4846502f6 0x2c60bb8394815b 0x2d622d82e70509)) (q (w 0x7c422080e501e9 0xf5c1d983eb016a 0x70421a811703aa 0x50c23383d5036e) (w 0xc0df8091035e 0x160c1a640b784c6 0xa41ca822308c2 0xa5c073838d0056))))) (q (q (q (q (w 0xc0df82f304e2 0x104c1b484bb000e 0x12ec28b80b70622 0xb940464029839a) (w 0xec41cc849b0002 0xf6415882b70782 0x76424a800d0276 0x2b408b822f06a6)) (q (w 0x57c21a838b06ea 0xf540db81c102ae 0xc4c0d7814308ce 0x1664279836f0622) (w 0x58c22381a70052 0x60e684bb004a 0xecc07a821f0881 0x24404081d507ae))) (q (q (w 0x54421a84e5022e 0x139c06f81b70382 0x2b413f802a801b 0xe2c14b844107da) (w 0xda420982f301de 0x204188800909e6 0x53c0a181550122 0x164c1ea81b1026e)) (q (w 0x111c00084e7001a 0x409e83d48003 0xa61678086801b 0xa400480150ad5) (w 0x40e6800d063e 0x166413180b4801b 0x12541eb836f07d6 0x10d408782e703aa)))) (q (q (q (w 0x704220804708ce 0x2cc0db81510386 0x139c0488165025e 0x6000800d037e) (w 0x5c2006c1770971 0x4b200ac04b0752 0x110421a842305ea 0x118408581170236)) (q (w 0xdcc1b34029823e 0x2060f08226808f 0x1572043c2fb046d 0x43c0cb408d8692) (w 0x2ce1a58118815b 0x4ca05bc2f50291 0x152426e405780ae 0xa0c05a843504c6))) (q (q (w 0x1842ce40b588ce 0x29c2b640bb8696 0x12b42cd8394817b 0x39e1f282f28183) (w 0x98c14280970899 0x119c156800106d6 0x12541eb836f07d6 0x10d423382ad03aa)) (q (w 0x304000842b0052 0xc02074c1d102ca 0xfac1fd851f05ba 0x6e40ea83d707be) (w 0x113423084350556 0xa400080e905ea 0x52c0e6818281d3 0x3fc17983110012)))))) (q (q (q (q (q (w 0x3a407680e701de 0x1c405140ff8506 0x32c0d581a304de 0xab404b81bd098e) (w 0x102c1f883d3075e 0x56c0c0407187d6 0x118c02e814b064a 0xa9422a81e70012)) (q (w 0xab4038828703ca 0x3bc01480c108ce 0x25c14180ed01ce 0x60a051c001089a) (w 0x124c0d6813709a6 0x28c0dc81d507ae 0x39c07f844d012e 0x3a407780ed086a))) (q (q (w 0x28e14180290002 0xdcc1b5855b0701 0xf6c1f5840d016a 0xa40dc81d507ae) (w 0x422680970506 0xf2205ac0ed086a 0x6b400780770342 0xeb414382850196)) (q (w 0xf6c155849307d6 0x7542dc846107ae 0x940ae82f50372 0x25c05a84bb03a2) (w 0xa40008435089a 0x8fa007c0a30506 0x1204194823306b6 0xf7c20683fb04a2)))) (q (q (q (w 0x11840dd81d507b6 0x12ac094817902ea 0x11340148101020e 0x59406084670002) (w 0x2840e6800f05fe 0x1342012c00f02ca 0x3b424e80e700ba 0xfec2c8407783a2)) (q (w 0x11941ef84670552 0x1642050c1d70b2e 0x56c05040a38552 0x5d40b9800d0322) (w 0x1192006c029030a 0x164418283290a76 0xf7c20683fb04a2 0x6ec15481d507b6))) (q (q (w 0x12b40e285a48143 0x115400680a108ce 0xe4c17a82fb08c2 0xa0c0148077004a) (w 0x36000844d001e 0xfac1b785190509 0x6ec15483d7092a 0x11842518467069e)) (q (w 0x4a409380cf019a 0x145c08381030122 0x42268029039a 0x3c0068167088e) (w 0x156c2a48494804b 0x1de2338029054e 0x1dc03580a308c1 0xf7c1cf83fb08ca))))) (q (q (q (q (w 0x57c0ea8467064a 0x31c22a81b7038a 0xa407d805f002e 0x3c01080a702ce) (w 0x3b41798311028a 0x74424e800d0506 0x10e400f406b804a 0xc44010814500d6)) (q (w 0x340b3828305e6 0x74424e80a701da 0x1642006c00f004a 0xdbc24a400f88fa) (w 0xa9c2de8466804b 0xa141f383f080d7 0x165c0db81c5023a 0x119c25683110666))) (q (q (w 0xa4000826300d6 0x119a035c00d0506 0xd5a035c06b0916 0x1de19e83310322) (w 0x2861268241060d 0x113401481a5081d 0x34220806b0002 0x1ae01481d4801b)) (q (w 0x1184180849901c1 0x12c22384e30822 0xc4406184550082 0x26c01d836f06d2) (w 0x3dc1be80910132 0xecc20683fb01ea 0x1ac1eb83db07be 0x1134006845b0052)))) (q (q (q (w 0x6142cf40418002 0xecc1f48379044a 0x36a035c2390772 0x63c0ac80998262) (w 0x3dc01d80490302 0x78c03b846500d6 0x7940f6831d08c2 0x10d41c982f1004e)) (q (w 0x244049829f0542 0xc4426a8455030e 0x116c044802906da 0x422680f3001a) (w 0x155a024c041054e 0x1ae1a482950b1a 0xa8c004831d0969 0xd24133806b0a66))) (q (q (w 0x1ac2c6808c80d7 0x115402584470692 0x3dc048803b0186 0x3422d802901ea) (w 0x10415380290b5a 0xa424440418092 0x59409f800880d7 0x1de1a2817f0302)) (q (w 0x12c22a82430455 0xcac2328077088e 0xf6c206837b0652 0x224014818503aa) (w 0xc441b4836f08c6 0x26e01d800d08b6 0xd0c12184870755 0x111c0c880768147))))))))) (q (q (q (q (q (q (q (q (w 0x119405184550096 0xf6c206837b0656 0x3dc01d809b03b2 0xa4048806b0766) (w 0x118c02482670112 0x104188836906de 0xa40c3800d08b6 0x10600085ae8077)) (q (w 0xe5415383190539 0x1261b5836f06fa 0x8f423080b70845 0xe4419d83510476) (w 0x13fc1be406b8316 0x12dc035836f06be 0x92c1ed83dd081a 0xc6422384550086))) (q (q (w 0x11941ca858f068e 0x26e17c8311082a 0x116c02080890052 0xcac0b740b5801a) (w 0x27c1098072816f 0x1d40f182b5055e 0x12140ff81ef08c2 0xc3c151814d035a)) (q (w 0xf5c1ed82a70926 0x111c09c81d5092a 0x2dc23285a10146 0x224014800b0172) (w 0x116c17c844d0082 0x118c2208001001a 0x4e404885628017 0x754223810707ae)))) (q (q (q (w 0x3bc0e88165005a 0xa4231800b0012 0x116c17c844d0082 0x2e2208001001a) (w 0x41c09b82990645 0x7440b1802d02d6 0xa9c1fa800901de 0xf6c23c840d06fa)) (q (w 0xf4125832907ae 0x10542c78465088e 0xdb41b782670016 0x110417c80b506d2) (w 0x3422d80290076 0xd2c2ca402d8082 0x118c03b80d28077 0x14841b4842f06de))) (q (q (w 0x1ce002800d08b6 0x119422a804300d5 0x11041cf8347096e 0x7541f7832507ba) (w 0x111c0db831102a2 0xa34164858f086a 0xccc25785970516 0x12b41b9848b0622)) (q (w 0xa4016844d08ce 0x4006845b0112 0x1d60568434805b 0xdbc19183290079) (w 0x41c035836d0532 0x5ac22081370136 0x224232834d008a 0x145c0b1802d01be))))) (q (q (q (q (w 0x111c22a83950086 0xf5c23c800d08b6 0x1040ea83dd096e 0x54005403d8052) (w 0x118c1b4813906de 0x10401e8415073e 0x58c003844d0052 0x42238455072a)) (q (w 0x119411d84608017 0x14241cf82c10676 0x119c25683730702 0x115402183950016) (w 0x3422d84470052 0xe540c584728017 0xa3c2318139045e 0x58c28b80330016))) (q (q (w 0x1134006845b0052 0x37c0e884470002 0xb406f84bb005a 0x6e423783c48017) (w 0x115422084350096 0xbdc17c802708c2 0x116c223800b05e2 0x2e000844d001a)) (q (w 0x116c17c80e50881 0xe5200ac02d001a 0xa9c24a836f09c6 0x5406084670082) (w 0xb406f81d102ca 0x1ca019c0290016 0xf6c20683e30162 0x304233804103aa)))) (q (q (q (w 0xb406f81d102ca 0x116c01980290016 0xc42019c015001a 0x24133836d0092) (w 0x7541ed840d0066 0x5406084670082 0xa400581d102ca 0xb406f800d08b6)) (q (w 0x60cd80008017 0x5610780d10069 0xcf4200808903c5 0xd5c0f681f70b16) (w 0xcc40c884b30282 0x2fc15040298726 0x7425c80d8805b 0x2bc1508011002e))) (q (q (w 0x2340ad80ea8023 0x3e4190401d8282 0xce1c9833d0662 0x11340de82b5001d) (w 0x10d4233846508aa 0xf60cd82f7006b 0xf4292803303c5 0x48c17c81150a52)) (q (w 0xcc00e80268067 0xbc423082f10726 0x7dc0a28326803b 0x76005801d0726) (w 0xce07e8207011d 0xf6133819f06d9 0x106002800700c9 0xdcc023828b0701)))))) (q (q (q (q (q (w 0x1134025819c808b 0x132a024c43508aa 0x4d421a844d0126 0x1ae17882bd0856) (w 0x36406b80230261 0x23c03580270ace 0xda427d81950392 0x14a417882f90726)) (q (w 0x8e14b8045007a 0x8e01183630015 0xcf412b820104bd 0x9a039c35706b6) (w 0xe4c0e481c70ace 0x14e1c9805280ef 0xdb402282f100ed 0x1e2046c02309e6))) (q (q (w 0x162c0c781590262 0xdb204fc0270726 0x13c09840a38802 0x53c0a9817f00f2) (w 0x2bc0518165013e 0xbc417c8393004e 0x1e604680230a52 0x65417b80490269)) (q (w 0xe4c0c0809f888e 0x2fc009801906da 0xf401184f300f2 0xd4230401985f2) (w 0x13cc04f836c807b 0xf204fc0790046 0x27c0c8818f021a 0xbc417c80790032)))) (q (q (q (w 0x11401184f305ee 0xdb40ca806a8033 0x1e6011804509e6 0xcc101801103f5) (w 0x641508079004e 0xe4c0118367011a 0xbdc00e852905e2 0x54c02785588023)) (q (w 0x156200cc17d02fe 0x28a00ec159031e 0x740be8019027e 0x14a4019829305f2) (w 0xd9c03b83930392 0x44145836d09e6 0x1ac01382f1008a 0x654279804505e2))) (q (q (w 0x46008828b06da 0x660c783930961 0x139200ec39309ad 0x8e00883110286) (w 0xa6c192815f07a9 0xc441c981430046 0xbc415e40238022 0x504029800a8067)) (q (w 0x12fa022c0110622 0x6ec007404f8262 0x104010804e801f 0x604052804500ca) (w 0xbc417b83930b16 0x44188814105f2 0xa6c14880988083 0x56c0ac818f064a))))) (q (q (q (q (w 0xbc417c83930082 0x10600883110282 0x10401980230079 0x2a019c2f705e2) (w 0x162c2c4803d8802 0xe4c019815702be 0xce00883110282 0xccc2148291095d)) (q (w 0xce00883110066 0x4d4226818b00e9 0xcc013844708ca 0x4d2020c2f10046) (w 0xbdc22a80458096 0xce01984470082 0xcc0148045088d 0x52020c0110622))) (q (q (w 0x14dc1d981c90072 0x7dc1b0840107ae 0x165c192800b07fe 0xe4c0c28157029e) (w 0xbc401381db0662 0xbdc03382090046 0xc44019802905f2 0x67c01640158022)) (q (w 0x82c0a2800b06ca 0xcf403981e3064a 0x541ad835705b6 0xbe419882f70726) (w 0xa401182f1004e 0x5600883110066 0x78c04481950091 0x540c9825d01c6)))) (q (q (q (w 0x8c17b8041026a 0xcc0148027088e 0x115417880110622 0x14dc26c401185ee) (w 0xc8c23140158b06 0xdfc09b83290656 0xf6c249840d0352 0x119c08481d50912)) (q (w 0xa34161830b0856 0x141410c82a70582 0x2c0ca84df0722 0x118a011c465089a) (w 0xa609b813908d6 0x42408d824f0845 0x6dc1c28466805b 0x62c01680950332))) (q (q (w 0xafc014800b032a 0x2c021836306ca 0xb62328001089a 0x1222019c2e30539) (w 0x2c0cd844d037a 0xd8c00a80228073 0x5600580110336 0x26c00a802506cd)) (q (w 0x124c0d580930882 0xa9c0ca81090072 0xb0c21a81bd0572 0x119c005819b089a) (w 0x1252011c2bf0582 0x8641c8836f022e 0xafc26c80230616 0x10d40de82a70022))))))) (q (q (q (q (q (q (w 0x2c0cd844d0586 0xb2011c2c108ce 0x7a4223802f0686 0xef401d82470066) (w 0x4402182ed05d6 0x24426540258046 0x119c14f81bb005b 0x6541c8850906c6)) (q (w 0xc24084819b089a 0x8c0058011004a 0x13f420a8080805f 0xc1c14e820103c6) (w 0x52019c0110142 0x864019826506ca 0x8c0128307005e 0x102200ac00b0022))) (q (q (w 0x6ec0ea83d70926 0x168402a844708ce 0x78c26f8525023e 0x654132836306ca) (w 0x2c0cd844d0022 0x132a011c01508c2 0x65408f80258376 0xbe005819b089a)) (q (w 0x118410284af08ce 0xa7414f8091002a 0xc42019c0110046 0xcc0f185290872) (w 0x8e0088023053a 0x119c14f8091005d 0x441c8850906c6 0xce00a84610016)))) (q (q (q (w 0xd1c223823b08a9 0x5423080110b1e 0xd3401484468073 0x106005819b089a) (w 0x5c010856b01b1 0x10401d81fb006a 0xd9424984850072 0x75414f82a307ae)) (q (w 0x119c01781bb0122 0xcf41c584650702 0x47c03e80330676 0x440ca81c9072a) (w 0x1184005819b089a 0x8c0f081dd002a 0xc441b284d4802f 0xbe06a81828047))) (q (q (w 0x100403081f30165 0x440cf802f02ca 0xec021402f8016 0xd600883948067) (w 0x2540dd81b70469 0x2c0cd844d032a 0xd0c2328033088e 0x47c00b8043006a)) (q (w 0xba019c01508c2 0x4dc01484470696 0x5c02180230066 0x5e005819b089a) (w 0x119c164807b0869 0x2c0cd844d001e 0xa9c2c883fd074e 0x542308455002e))))) (q (q (q (q (w 0xd14011c465001f 0xa600a8461023e 0xbe005819b0ac9 0x47c01784150045) (w 0x11840088029088e 0x102011c035002a 0xd1c1a583430622 0x10d2011c0350046)) (q (w 0x6ec0dc84670592 0x11340ca811f012a 0x54230800b0336 0x111a014c023002e) (w 0xa400780338696 0x119400a8461023e 0x12140dd84da801f 0x119c162853e8053))) (q (q (w 0x14a4021811f0052 0x654007839f0686 0x1184005819b089a 0xe540118017002a) (w 0x17400f400f8022 0xbc0cc4015814e 0x8e0ca800a803f 0x10d4017c1950b71)) (q (w 0xfb4005844d006b 0xbd417881c308b6 0xbc4288403985aa 0xe62de80390596) (w 0xee22d81950b81 0x4005844d08ce 0xbc401c82f50882 0xe417a83ec8073)))) (q (q (q (w 0x10603184f68073 0xf32022c22d010d 0xe4096404980b6 0x156037824a80a7) (w 0x16e0ef807d0405 0x11a031c2ad0419 0xf2023c5970a46 0x16f2003c007000a)) (q (w 0x4401ec5bb0736 0xc9404b814680cb 0xa9c0db8151086a 0x16f40238333038a) (w 0xe4c0328365089a 0x2c0cd845b032a 0xc4403240478022 0x15c0044047808e))) (q (q (w 0x19e02e844680cb 0x3f4047807f06d9 0x52c0c1406b8502 0xb842be406f80ba) (w 0x1d620b837e80e7 0x15a403bc1e109bd 0x21403cc26904ea 0x9c0c8857680f7)) (q (w 0x6c0018211074a 0x1a403d824d0026 0x15a42ad80010192 0x3c042826903c2) (w 0x4e17d83f88007 0x400780c50421 0x1ee0f0826880d3 0x1a6042800f00d2)))))) (q (q (q (q (q (w 0x6540b0802508cd 0x40c066800b089a 0x16400082fb0122 0x2ac03d82110062) (w 0x96042800300d2 0x79414c828908b5 0x6aa018c2630122 0x65420a83770982)) (q (w 0xbec048800b089a 0x7f40f085690006 0xa64042826903be 0xc41f883d30036) (w 0x1dc13440318002 0x2c00b83630ad2 0xbec0428059074a 0xc012803104e2))) (q (q (w 0x2e41d28078802f 0x21400b852b00be 0xc4012800305f6 0x6c10a8230802f) (w 0xc17d852b00be 0x940848012804b 0x1e2001c0170006 0x214001800f0686)) (q (w 0x16f429b82ba8007 0xbf2009c04306e6 0xe416840178022 0xc617d8044804b) (w 0x132a021c3f307e1 0x11340058097032a 0x4215801108b6 0x6540218216808b)))) (q (q (q (w 0x118408f80448087 0x11602384350072 0x4422d809d0881 0x72403740598002) (w 0xe4c02b800b0802 0x11c02c8045004e 0x90c1c5801c80af 0x240cf841306d2)) (q (w 0x7602481910176 0xb64108818d03d5 0x1ac06e82490736 0x4c4027800306ce) (w 0x18400c802102ae 0x5c00880090176 0x740038045004e 0x9c00b80490622))) (q (q (w 0x192001c057008a 0xc02280270726 0x5402d81f8802f 0x17409f80210972) (w 0x1c1798017014e 0xe4c00182fb0622 0x15c02280270022 0xe01c8461008e)) (q (w 0xc1ca4011882a 0x5e00185a0802b 0x111a00cc0030b1d 0xc0834017802e) (w 0x860018100803b 0x1282013c0030205 0xc2a340398006 0x11e0018104808b))))) (q (q (q (q (w 0x11b2027c0030a25 0xc24f40578006 0x16e00184a880b3 0xaa02ec0030165) (w 0xc05e402b8006 0x17e1f284468007 0x111a030c2a5088d 0x12ac2234047808e)) (q (w 0x6600c844680cb 0x111a034c1690115 0x16c223405980b2 0x1ae0b4841a80b7) (w 0x111a02ec05d088d 0x10422340038006 0x12602484468083 0x79c03182ad00e9))) (q (q (w 0x1d6094804680df 0x142203bc1270189 0xf7c19d83fb00e6 0x108a039c3150476) (w 0x4e401440798236 0x17402b81fc8053 0x156c2de40338066 0x4ac12a802480af)) (q (w 0x6ec281845a804b 0x1762268441001e 0xf203dc1cb0015 0x1f6188803d801e) (w 0x1418881cf05e5 0x12f4019801b00ca 0x1240208061001e 0x6e0388062800b)))) (q (q (q (w 0xc200802d00b5 0xdc22d4003832a 0x415e8461001e 0x724005402d80fa) (w 0x65402e84668067 0xfb403d803303a2 0x5402f803c8067 0x1600280338066)) (q (w 0xcac001806f0869 0x1154232844d0376 0x116c233800b08c6 0x5c0028033001e) (w 0x4a4023849c8007 0x10d201bc033005a 0x6ec195806f00ea 0x115424e8465089a))) (q (q (w 0x116c016846708c6 0xcc0018005001e 0x20c0054003802e 0x164010802700ce) (w 0xdc00181090066 0xc4401e8003024a 0x9a001c0190002 0x5e24e80058aaa)) (q (w 0x49c02680c50039 0x9a002c0050012 0x26026801d00ee 0x115402580230339) (w 0x110421a8003089a 0xf1c02a40198002 0x118422a84350556 0x116c001812508ca)))))))) (q (q (q (q (q (w 0x144021401d801e 0x10d40dc8097001a 0x44009845b089a 0x32009c461003a) (w 0xa42194023805e 0x6540018023086e 0x79c00d4023801a 0x44011845a8037)) (q (w 0x74009800f024a 0x6c21a4013889a 0x6e231846708aa 0x119421a81950365) (w 0x7622d800d801a 0x116c02b80350915 0xc1b9800f00d2 0x42401283388047))) (q (q (w 0x113401180190026 0x116c006844c8027 0x360928003001e 0x3c22d801b0899) (w 0x494009800d0022 0x4e022800d8002 0x4c001800f0039 0x88c015844c8027)) (q (w 0x36092800d0026 0x1b2009c40303b1 0x6603e800d06e6 0x119c007803b0015) (w 0x66220844d0032 0x6e00682d50b79 0x600083ed0031 0x1184232807308a9)))) (q (q (q (w 0x440018015068e 0x8cc01881f4802b 0x11541fd83470a9a 0x92c02a809107be) (w 0x6ec154818b0026 0x1134233846508b6 0x1c0018461001e 0x54000800b032a)) (q (w 0x127401040078022 0xe40278016802b 0x49c0278014802f 0x26004806a802b) (w 0x12003c2bd000d 0x1f2002c04f093a 0x49c00b4019800e 0x119a00bc001001a))) (q (q (w 0x2c0ca844d003e 0x5c2128007003b 0x1200bc0030032 0x5c0848039001e) (w 0x5c0888001001a 0x12740558008800b 0x340278003002a 0x62416340098002)) (q (w 0x11342118139007e 0x1c001846308aa 0x3c400e40078012 0x140228006801f) (w 0x82002c0090222 0x6ec00980910396 0x2c233844d032a 0x14c0018011084a))))) (q (w 0x14006801b0252 0x14c00d800f0002 0x1e400680050006 0xe002800d00a6) (w 0x400180a9037d 0x1a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568065 : (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) p2568065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h53 h59 h61 h94 h95 h109 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u45 := (R (R (R Z4128 u53 53) u109 109) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z4060 u29 29) u53 53) u117 117)
  have u121 := (R (R (R Z4159 u53 53) u57 57) u117 117)
  have u126 := (R (R (R Z4161 u53 53) u62 62) u117 117)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u14 := (R (R (R Z3956 u53 53) u78 78) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1826 98),Z3826,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u98 Z2163 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z773 u95 95),(R (R Z2458 u47 47) u64 64),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1180 u95 95),(R (R Z3118 u123 123) u128 128),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u84 Z175 84),Z1955,Z3909,(R u84 Z175 84)⟩,⟨Z539,(R Z2220 u123 123),Z539,Z539⟩,⟨Z795,(R Z2642 u123 123),Z795,Z795⟩,⟨(R u18 Z1296 18),Z3333,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z315,Z2039,(R (R Z3976 u53 53) u117 117),Z315⟩,⟨Z560,Z2255,Z560,Z560⟩,⟨(R u84 Z950 84),(R u127 Z2837 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u84 Z1428 84),Z3500,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z345,Z2063,(R (R Z4136 u53 53) u117 117),Z345⟩,⟨(R u14 Z619 14),Z2329,(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u121 Z2947 121),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u98 Z1739 98),Z3619,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1836 98),Z3849,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R (R Z2196 u47 47) u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z777,(R Z2484 u128 128),Z777,Z777⟩,⟨(R u32 Z1190 32),(R u126 Z3220 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z225 65),Z2006,Z3919,(R u65 Z225 65)⟩,⟨Z544,Z2229,Z544,Z544⟩,⟨Z810,Z2647,Z810,Z810⟩,⟨(R (R Z1363 u31 31) u59 59),Z3341,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z319,Z2043,Z4030,Z319⟩,⟨Z564,Z2259,Z564,Z564⟩,⟨Z961,(R u127 Z2850 127),Z961,Z961⟩,⟨(R u94 (R u93 Z1478 93) 94),Z3560,(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩⟩,⟨⟨Z351,(R (R Z2112 u97 97) u109 109),Z4163,Z351⟩,⟨(R u45 Z631 45),(R u14 Z2344 14),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1129,(R (R (R u121 Z2960 121) u123 123) u125 125),Z1129,Z1129⟩,⟨Z1777,Z3684,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3866,(R u65 Z118 65)⟩,⟨Z512,Z2201,Z512,Z512⟩,⟨Z784,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z784,Z784⟩,⟨(R u84 Z1215 84),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z238 65),Z2010,Z3931,(R u65 Z238 65)⟩,⟨Z548,Z2239,Z548,Z548⟩,⟨(R (R Z827 u78 78) u96 96),(R u84 Z2680 84),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3452,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z331,Z2047,Z4048,Z331⟩,⟨Z610,Z2266,Z610,Z610⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2883 u55 55) u64 64),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z3578,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z2145 98),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u14 Z694 14) u30 30),(R u127 Z2414 127),(R (R u14 Z694 14) u30 30),(R (R u14 Z694 14) u30 30)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2990 u50 50) u57 57) u62 62),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1789,Z3724,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1943 98),Z3895,(R u65 Z128 65)⟩,⟨Z524,Z2211,Z524,Z524⟩,⟨(R u14 Z790 14),Z2632,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u93 Z1273 93),Z3319,(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),Z2019,Z3964,(R (R (R Z299 u66 66) u78 78) u86 86)⟩,⟨Z556,Z2250,Z556,Z556⟩,⟨Z935,(R u84 Z2692 84),Z935,Z935⟩,⟨(R u32 Z1400 32),Z3464,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z341,Z2054,Z4112,Z341⟩,⟨Z615,Z2270,Z615,Z615⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2909 u128 128),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3615,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2157 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 Z2427 127),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1171,Z3091,Z1171,Z1171⟩,⟨(R Z1793 u97 97),Z3762,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1827 98),Z3829,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z774 u95 95),(R (R Z2459 u47 47) u64 64),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1181 u95 95),(R (R Z3119 u123 123) u128 128),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u84 Z184 84),Z1958,(R (R Z3913 u53 53) u117 117),(R u84 Z184 84)⟩,⟨Z541,(R Z2221 u123 123),Z541,Z541⟩,⟨(R u32 Z796 32),(R Z2644 u123 123),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u18 Z1297 18),Z3335,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z316,Z2040,Z3977,Z316⟩,⟨Z561,Z2256,Z561,Z561⟩,⟨(R u84 Z952 84),(R u127 Z2840 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u84 Z1429 84),Z3505,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨Z346,Z2064,(R (R Z4153 u53 53) u117 117),Z346⟩,⟨(R u14 Z620 14),(R u45 (R u14 Z2333 14) 45),(R u14 Z620 14),(R u14 Z620 14)⟩,⟨Z1023,(R u121 Z2948 121),Z1023,Z1023⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3620,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1839 98),Z3858,Z88⟩,⟨(R u65 Z452 65),Z2197,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u14 Z780 14) 32),(R Z2485 u128 128),(R u32 (R u14 Z780 14) 32),(R u32 (R u14 Z780 14) 32)⟩,⟨(R u32 Z1191 32),(R u126 (R u94 Z3221 94) 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z231 65),Z2007,Z3923,(R u65 Z231 65)⟩,⟨Z545,Z2230,Z545,Z545⟩,⟨Z812,Z2652,Z812,Z812⟩,⟨(R (R Z1364 u31 31) u59 59),Z3422,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z320,Z2044,Z4039,Z320⟩,⟨Z588,Z2261,Z588,Z588⟩,⟨Z962,(R u127 Z2852 127),Z962,Z962⟩,⟨(R u94 (R u93 Z1479 93) 94),Z3561,(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩⟩,⟨⟨Z402,Z2117,Z402,Z402⟩,⟨(R u45 Z633 45),(R u126 Z2367 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u121 Z2961 121) u123 123) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1779,Z3716,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1905,Z3868,(R u65 Z125 65)⟩,⟨Z518,Z2203,Z518,Z518⟩,⟨Z786,Z2594,Z786,Z786⟩,⟨(R u84 Z1227 84),(R u127 Z3260 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z239 65),Z2011,Z3934,(R u65 Z239 65)⟩,⟨Z550,Z2240,Z550,Z550⟩,⟨(R (R Z829 u78 78) u96 96),(R u84 Z2682 84),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3460,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z332,Z2051,Z4103,Z332⟩,⟨Z612,Z2267,Z612,Z612⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2884 u55 55) u64 64),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z3579,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z2148 98),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z724,(R u127 Z2416 127),Z724,Z724⟩,⟨Z1156,(R u126 (R u121 Z2992 121) 126),Z1156,Z1156⟩,⟨Z1790,Z3756,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1948 98),Z3897,(R u65 Z129 65)⟩,⟨Z529,Z2214,Z529,Z529⟩,⟨(R u32 (R u14 Z791 14) 32),Z2633,(R u32 (R u14 Z791 14) 32),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3325,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨Z300,Z2020,Z3969,Z300⟩,⟨Z557,Z2252,Z557,Z557⟩,⟨(R (R Z941 u17 17) u20 20),Z2753,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u32 Z1401 32),Z3465,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z342,Z2055,(R (R Z4119 u53 53) u117 117),Z342⟩,⟨Z616,Z2275,Z616,Z616⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2910 u128 128),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2158 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z752,(R u127 Z2428 127),Z752,Z752⟩,⟨(R Z1176 u95 95),(R (R Z3093 u59 59) u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1795 u97 97),Z3763,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1828 98),Z3830,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z775 u95 95),(R (R Z2460 u47 47) u64 64),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1182,(R (R Z3120 u123 123) u128 128),Z1182,Z1182⟩⟩,⟨⟨Z194,(R (R Z1983 u47 47) u55 55),Z3914,Z194⟩,⟨Z542,(R Z2222 u123 123),Z542,Z542⟩,⟨(R u32 Z797 32),(R Z2645 u123 123),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u18 Z1302 18),Z3337,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z317,Z2041,Z3979,Z317⟩,⟨Z562,Z2257,Z562,Z562⟩,⟨(R u84 Z953 84),(R u127 Z2841 127),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u84 Z1440 84),Z3536,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z348,(R u121 Z2093 121),(R (R Z4158 u53 53) u117 117),Z348⟩,⟨(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1063 93),(R u121 Z2958 121),(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨Z1746,Z3632,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1850,Z3860,(R u1 Z100 1)⟩,⟨(R u14 Z460 14),Z2198,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z782,(R Z2486 u128 128),Z782,Z782⟩,⟨(R u32 Z1202 32),(R u126 (R u94 Z3222 94) 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z232 65),Z2008,Z3928,(R u65 Z232 65)⟩,⟨Z546,Z2233,Z546,Z546⟩,⟨Z821,Z2655,Z821,Z821⟩,⟨(R (R Z1366 u31 31) u59 59),Z3434,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z328,Z2045,(R (R Z4045 u53 53) u117 117),Z328⟩,⟨Z597,Z2262,Z597,Z597⟩,⟨Z963,(R Z2855 u117 117),Z963,Z963⟩,⟨(R u94 (R u93 Z1481 93) 94),Z3572,(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩⟩,⟨⟨Z404,(R u34 Z2132 34),Z404,Z404⟩,⟨(R u93 Z656 93),(R u126 Z2369 126),(R u93 Z656 93),(R u93 Z656 93)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1780,Z3719,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1932 98),Z3875,(R u65 Z126 65)⟩,⟨Z519,Z2207,Z519,Z519⟩,⟨(R u32 Z787 32),(R (R Z2616 u55 55) u59 59),(R u32 Z787 32),(R u32 Z787 32)⟩,⟨Z1235,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z244,Z2013,(R (R Z3935 u53 53) u117 117),Z244⟩,⟨Z554,Z2242,Z554,Z554⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2690,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3462,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z334,Z2052,(R (R Z4109 u53 53) u117 117),Z334⟩,⟨Z613,Z2268,Z613,Z613⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2906 u128 128),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z3613,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z2151 98),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 Z2418 127),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1158,(R u126 (R u121 Z2997 121) 126),Z1158,Z1158⟩,⟨Z1791,Z3758,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1949 98),Z3906,(R u65 Z130 65)⟩,⟨Z531,(R Z2217 u123 123),Z531,Z531⟩,⟨(R u14 Z792 14),Z2636,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u121 Z1277 121),Z3327,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z308,Z2021,Z3970,Z308⟩,⟨Z558,Z2253,Z558,Z558⟩,⟨(R u84 Z948 84),(R u126 Z2793 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1404,Z3496,Z1404,Z1404⟩⟩,⟨⟨Z343,Z2056,Z4120,Z343⟩,⟨Z617,(R u61 (R u45 Z2282 45) 61),Z617,Z617⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2911 u128 128),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u98 Z1735 98),Z3617,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2160 98),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z757,(R Z2430 u109 109),Z757,Z757⟩,⟨(R Z1177 u95 95),(R (R Z3094 u59 59) u64 64),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1796 u97 97),Z3764,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1829 98),Z3832,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z776 u95 95),(R Z2482 u128 128),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u32 Z1184 32),(R (R Z3122 u123 123) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z221 65),Z2005,Z3916,(R u65 Z221 65)⟩,⟨Z543,Z2223,Z543,Z543⟩,⟨Z808,(R Z2646 u123 123),Z808,Z808⟩,⟨Z1341,Z3339,Z1341,Z1341⟩⟩,⟨⟨Z318,Z2042,(R (R Z4029 u53 53) u117 117),Z318⟩,⟨Z563,Z2258,Z563,Z563⟩,⟨Z960,(R u127 Z2849 127),Z960,Z960⟩,⟨(R (R Z1443 u90 90) u96 96),Z3540,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩⟩,⟨⟨Z350,(R u121 Z2106 121),(R (R Z4160 u53 53) u117 117),Z350⟩,⟨(R u45 (R u14 Z625 14) 45),(R u14 Z2342 14),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R u121 Z2959 121) u123 123) u125 125),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z1763,Z3641,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1899 u97 97) u109 109) u117 117),Z3861,(R u1 Z104 1)⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z2200,(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R u32 Z783 32),Z2488,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u84 Z1214 84),(R u126 (R u94 Z3223 94) 126),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z233 65),Z2009,Z3929,(R u65 Z233 65)⟩,⟨Z547,Z2235,Z547,Z547⟩,⟨(R (R Z826 u78 78) u96 96),Z2679,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3439,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z2046,Z4046,Z329⟩,⟨Z598,Z2265,Z598,Z598⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2881 u55 55) u64 64),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u93 Z1490 93),Z3575,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨Z405,(R u34 Z2137 34),Z405,Z405⟩,⟨(R u93 Z658 93),(R (R Z2377 u78 78) u109 109),(R u93 Z658 93),(R u93 Z658 93)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2965,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1781,Z3722,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1942 98),Z3881,(R u65 Z127 65)⟩,⟨Z522,Z2209,Z522,Z522⟩,⟨(R u32 (R u14 Z789 14) 32),Z2621,(R u32 (R u14 Z789 14) 32),(R u32 (R u14 Z789 14) 32)⟩,⟨(R (R (R Z1260 u17 17) u29 29) u57 57),Z3317,(R (R (R Z1260 u17 17) u29 29) u57 57),(R (R (R Z1260 u17 17) u29 29) u57 57)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z2016,Z3938,(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z555,Z2243,Z555,Z555⟩,⟨Z917,(R u84 Z2691 84),Z917,Z917⟩,⟨Z1394,Z3463,Z1394,Z1394⟩⟩,⟨⟨Z340,Z2053,Z4110,Z340⟩,⟨Z614,Z2269,Z614,Z614⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2907 u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z3614,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2154 98),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 Z2425 127),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1159,(R u126 Z3003 126),Z1159,Z1159⟩,⟨Z1792,Z3760,Z1792,Z1792⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1950 98),Z3907,Z139⟩,⟨Z534,(R Z2219 u123 123),Z534,Z534⟩,⟨(R u32 (R u14 Z793 14) 32),(R Z2641 u123 123),(R u32 (R u14 Z793 14) 32),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3328,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z310,Z2031,Z3972,Z310⟩,⟨Z559,Z2254,Z559,Z559⟩,⟨(R u84 Z949 84),(R (R (R Z2802 u86 86) u114 114) u117 117),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u32 Z1413 32),Z3498,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z344,Z2059,Z4122,Z344⟩,⟨Z618,(R u61 (R u45 Z2286 45) 61),Z618,Z618⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u121 Z2946 121),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u98 Z1736 98),Z3618,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z2161 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z765,(R (R Z2456 u47 47) u64 64),Z765,Z765⟩,⟨(R Z1179 u95 95),(R (R Z3096 u59 59) u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u34 Z1813 34),Z3787,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568065 ok2568065)
