import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 136901614280857) (lf 136904835915977) (lf 11678236702)) (node (lf 12282175639) (lf 15638077641) (lf 8121131097) (lf 15704342595)) (node (lf 87971601793166) (lf 14698586323) (lf 3359031) (lf 87971601793166)) (node (lf 12684992683) (lf 68725987057749) (lf 3539313) (lf 12684992683))) (node (node (lf 43432789794827) (lf 4094124085) (lf 1941613) (lf 12482723875)) (node (lf 119309428007049) (lf 128656686547147) (lf 1711436585662906428) (lf 126458467762266)) (node (lf 123705863954589) (lf 14564368533) (lf 3178821) (lf 123705863954589)) (node (lf 133602945179827) (lf 139103053652125) (lf 3473789) (lf 133602945179827))) (node (node (lf 936828446616682632) (lf 499769) (lf 7718330451) (lf 15436464230)) (node (lf 10671595675) (lf 15906480269) (lf 3260675) (lf 16242221170)) (node (lf 1417385) (lf 12691900403601361141784) (lf 3342675) (lf 1417385)) (node (lf 16443154611) (lf 15101272273) (lf 16241524850) (lf 16443154611))) (node (node (lf 10537345173) (lf 12027736542807803314182) (lf 136905641320661) (lf 138550679928886)) (node (lf 121508719763613) (lf 53331750412361) (lf 3359007) (lf 121508719763613)) (node (lf 15637749927) (lf 1558296054712647706) (lf 3342691) (lf 15637749927)) (node (lf 101167352135846) (lf 2007269) (lf 136349643374616) (lf 101167352135846)))) (node (node (node (lf 92919001391241) (lf 1531963) (lf 1117020815994978472) (lf 113260301500446)) (node (lf 12282224791) (lf 1663051) (lf 66528306077785) (lf 119860592590926)) (node (lf 18144022470681) (lf 1794259) (lf 3391803) (lf 18144022470681)) (node (lf 15906349229) (lf 123709890977997) (lf 3162487) (lf 15906349229))) (node (node (lf 113810124972175) (lf 68723570860061) (lf 139104127639757) (lf 15704342563)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 16980549821) (lf 138553095848026)) (node (lf 88521223381137) (lf 14564352151) (lf 3342661) (lf 88521223381137)) (node (lf 12550856883) (lf 9298167940976811278492) (lf 10201727000) (lf 12550856883))) (node (node (lf 1237141) (lf 614467) (lf 133605898215603) (lf 16912859260)) (node (lf 14698127515) (lf 1504246261309063238) (lf 3482023) (lf 128658296356966)) (node (lf 1876141) (lf 15101272265) (lf 3473755) (lf 1876141)) (node (lf 12685058197) (lf 106994141352965631956762658) (lf 86871619387416) (lf 12685058197))) (node (node (lf 99516339658901) (lf 126457663258823) (lf 134706483601589) (lf 123157785346106)) (node (lf 8117288054694580748428) (lf 6510223433) (lf 3522847) (lf 8117288054694580748428)) (node (lf 1044936279962468488) (lf 121510733373595) (lf 3391851) (lf 1044936279962468488)) (node (lf 100617260679318) (lf 128108608643271) (lf 100066027552796) (lf 100617260679318)))) (node (node (node (lf 1812062219) (lf 1414162721943142426) (lf 1630362445917274154) (lf 15369224222)) (node (lf 84628054252200188107210772) (lf 58829174300683) (lf 16712016089) (lf 126457662455886)) (node (lf 53328528793625) (lf 5973385299) (lf 3350935) (lf 53328528793625)) (node (lf 11745411214) (lf 121510733455517) (lf 3342711) (lf 11745411214))) (node (node (lf 113261375897743) (lf 103916399665309) (lf 7315726417) (lf 12215238710)) (node (lf 32437673631771) (lf 14832738507) (lf 2072825) (lf 128657893703776)) (node (lf 1008894837821505688) (lf 14497235094) (lf 3195211) (lf 1008894837821505688)) (node (lf 1482805) (lf 53332555800657) (lf 12214992950) (lf 1482805))) (node (node (lf 1269911) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 120409073901723) (lf 113813078204559) (lf 3424519) (lf 133056611369066)) (node (lf 100617059377319) (lf 14564270233) (lf 3375457) (lf 100617059377319)) (node (lf 3825655847) (lf 133056612303075) (lf 10201096216) (lf 3825655847))) (node (node (lf 17044108140551) (lf 4899528713) (lf 991335) (lf 128655343566906)) (node (lf 8117414157133615890572) (lf 114912858284177) (lf 3260709) (lf 8117414157133615890572)) (node (lf 1342130965958639626) (lf 120410617757850) (lf 3244397) (lf 1342130965958639626)) (node (lf 8120639543) (lf 127558852821190) (lf 119857237147676) (lf 8120639543)))) (node (node (node (lf 112710479126669) (lf 103366643826842) (lf 129758144512202) (lf 136350046027806)) (node (lf 119307817394325) (lf 129206509478091) (lf 1121530463204868280) (lf 138552290541646)) (node (lf 6509830173) (lf 14832804051) (lf 3473729) (lf 6509830173)) (node (lf 11289920813158069854242) (lf 123709890928797) (lf 3219847) (lf 11289920813158069854242))) (node (node (lf 114908697059465) (lf 139100905971869) (lf 7852679267) (lf 14631157850)) (node (lf 32437673615371) (lf 15906513101) (lf 3162371) (lf 15435874405)) (node (lf 417827) (lf 53332287332377) (lf 3457359) (lf 417827)) (node (lf 7852204085) (lf 1585320401323032608) (lf 14630912090) (lf 7852204085))) (node (node (lf 1728667) (lf 1876173) (lf 68727329415221) (lf 126456051843126)) (node (lf 85837127663781805736280084) (lf 113813011087502) (lf 3277079) (lf 138554706460786)) (node (lf 100067236446375) (lf 9150593986187708924056) (lf 3514795) (lf 100067236446375)) (node (lf 101717107957911) (lf 958565) (lf 15369175064) (lf 101717107957911))) (node (node (lf 10671562903) (lf 14564270279) (lf 843831) (lf 13825065027)) (node (lf 1288047087694594062) (lf 1008921229322191048) (lf 3244331) (lf 1288047087694594062)) (node (lf 129205167055019) (lf 68725987057755) (lf 3441009) (lf 129205167055019)) (node (lf 136901614297269) (lf 1908841) (lf 128653330300956) (lf 136901614297269))))) (node (node (node (node (lf 1543626759) (lf 136901614182553) (lf 136904835915945) (lf 100066161770526)) (node (lf 12282224791) (lf 14027399305) (lf 8121131065) (lf 16241279043)) (node (lf 87971601760398) (lf 16309199059) (lf 3522871) (lf 87971601760398)) (node (lf 11611234445) (lf 68725987057741) (lf 3277173) (lf 11611234445))) (node (node (lf 43432789794823) (lf 4094124061) (lf 8389501035) (lf 13825064995)) (node (lf 6789122479188201341064) (lf 128657491853515) (lf 1711436585126035516) (lf 128657491050586)) (node (lf 88521357598865) (lf 16443482325) (lf 3195205) (lf 88521357598865)) (node (lf 12550840499) (lf 9298167940976811344076) (lf 3506557) (lf 12550840499))) (node (node (lf 936836693155233932) (lf 499745) (lf 7718199347) (lf 15704899690)) (node (lf 102815008792731) (lf 8707854109071898132620) (lf 3293443) (lf 16643981413)) (node (lf 1482921) (lf 15101272277) (lf 3211609) (lf 1482921)) (node (lf 12685090997) (lf 15101272225) (lf 16644178040) (lf 12685090997))) (node (node (lf 12147957909) (lf 13893181639) (lf 136905641320629) (lf 12482797626)) (node (lf 121506572181645) (lf 5436465225) (lf 3408159) (lf 121506572181645)) (node (lf 12416524425) (lf 1558296054712582170) (lf 3211625) (lf 12416524425)) (node (lf 101167352135830) (lf 1892455) (lf 138548666662936) (lf 101167352135830)))) (node (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 1925227) (lf 119857371365406)) (node (lf 1253401) (lf 50033081294923) (lf 13872496542763149099064) (lf 123159127523406)) (node (lf 2214846493) (lf 1990867) (lf 3506491) (lf 2214846493)) (node (lf 96218744414351) (lf 139103322218715) (lf 3211639) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 8389107765) (lf 139104127639725) (lf 16241279011)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 16980484317) (lf 15033213024)) (node (lf 123705863938201) (lf 14564253847) (lf 3162439) (lf 123705863938201)) (node (lf 133603213631667) (lf 9298154428528259072156) (lf 10470162460) (lf 133603213631667))) (node (node (lf 1269909) (lf 680003) (lf 134156727894226) (lf 102266795671606)) (node (lf 120409073885339) (lf 1504246261309063182) (lf 3514795) (lf 133056342933606)) (node (lf 1876149) (lf 16711950553) (lf 3490139) (lf 1876149)) (node (lf 16443220149) (lf 133606435250403) (lf 11678187544) (lf 16443220149))) (node (node (lf 117108525703317) (lf 1646665) (lf 9298262528114529304756) (lf 12483076154)) (node (lf 8117414157133615939732) (lf 123709085573325) (lf 3178789) (lf 8117414157133615939732)) (node (lf 1400875) (lf 120960977617098) (lf 3457387) (lf 1400875)) (node (lf 1515577) (lf 128108608643239) (lf 102265050841116) (lf 1515577)))) (node (node (node (lf 5033287691) (lf 103916399648939) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 84628054252200188107210760) (lf 99739700883462732043010058) (lf 16712016057) (lf 128656685744206)) (node (lf 6509830175) (lf 7852433491) (lf 3375425) (lf 6509830175)) (node (lf 96218677297294) (lf 139103053766861) (lf 3424633) (lf 96218677297294))) (node (node (lf 79724190736521) (lf 139100906021045) (lf 893009) (lf 12483674170)) (node (lf 50029859676187) (lf 15906480331) (lf 2072801) (lf 133055940280416)) (node (lf 1008894837821472912) (lf 14497136790) (lf 3244363) (lf 1008894837821472912)) (node (lf 3825639475) (lf 53332555800609) (lf 12483428410) (lf 3825639475))) (node (node (lf 1466519) (lf 1679561) (lf 133605831098546) (lf 123157516910646)) (node (lf 14698373275) (lf 114363102478534) (lf 3244303) (lf 136355146301546)) (node (lf 127005338443943) (lf 16711884953) (lf 3408225) (lf 127005338443943)) (node (lf 3825655831) (lf 827491) (lf 113259898847256) (lf 3825655831))) (node (node (lf 30238650343447) (lf 7047159881) (lf 991287) (lf 133053390143546)) (node (lf 1302559) (lf 123709085573265) (lf 3309861) (lf 1302559)) (node (lf 102816082665643) (lf 1810525) (lf 3285391) (lf 102816082665643)) (node (lf 3825639449) (lf 127558852821158) (lf 123155772080156) (lf 3825639449)))) (node (node (node (lf 112711552868493) (lf 103366643761306) (lf 129758144512170) (lf 138549069316126)) (node (lf 119307280490633) (lf 129207314784459) (lf 2072701) (lf 123159932829786)) (node (lf 6509830169) (lf 16443416787) (lf 3506497) (lf 6509830169)) (node (lf 11289920815357093109794) (lf 123709890863261) (lf 3375485) (lf 11289920815357093109794))) (node (node (lf 114908697043081) (lf 139100905906333) (lf 7852679251) (lf 15033811040)) (node (lf 50029859659787) (lf 14027432077) (lf 3187075) (lf 15436914790)) (node (lf 811043) (lf 66526963769417) (lf 3490127) (lf 811043)) (node (lf 7852236853) (lf 1585320401054597152) (lf 15033565280) (lf 7852236853))) (node (node (lf 1728691) (lf 1876181) (lf 68727597867061) (lf 128655075131446)) (node (lf 103914386186389) (lf 1712209) (lf 3424537) (lf 138555109113976)) (node (lf 126455515512999) (lf 1794139) (lf 3539297) (lf 126455515512999)) (node (lf 101717107859607) (lf 1876195) (lf 126454038577176) (lf 101717107859607))) (node (node (lf 12282175639) (lf 15638012103) (lf 1684412238985478198) (lf 14630469699)) (node (lf 1288047087694561294) (lf 1728595) (lf 3309867) (lf 1288047087694561294)) (node (lf 102266259734699) (lf 53332555816989) (lf 3457393) (lf 102266259734699)) (node (lf 101717107875993) (lf 8121032807) (lf 133051376877596) (lf 101717107875993))))) (node (node (node (node (lf 4764852231) (lf 1116994424628740264) (lf 128108608430249) (lf 102265185058846)) (node (lf 1302679) (lf 15638143177) (lf 8121032793) (lf 16643981379)) (node (lf 87421510402190) (lf 1745107) (lf 3211577) (lf 87421510402190)) (node (lf 15906218155) (lf 68725987057693) (lf 3309941) (lf 15906218155))) (node (node (lf 1216014781350232070) (lf 8389107771) (lf 8389501005) (lf 14630469667)) (node (lf 7969714099905612644488) (lf 128657491869899) (lf 16980549869) (lf 133055537627226)) (node (lf 123705863954585) (lf 9003002018649834406036) (lf 3227973) (lf 123705863954585)) (node (lf 133603213615283) (lf 8265136760400524181660) (lf 3539325) (lf 133603213615283))) (node (node (lf 936836693155233928) (lf 175925887434784) (lf 134706483716307) (lf 16241770610)) (node (lf 120407194837147) (lf 1695823) (lf 3326211) (lf 16644874360)) (node (lf 1876137) (lf 16711885013) (lf 3359067) (lf 1876137)) (node (lf 12416622741) (lf 1013430876934635680) (lf 16912613500) (lf 12416622741))) (node (node (lf 14295441557) (lf 15503794375) (lf 139104664576213) (lf 113262180548666)) (node (lf 121508719730837) (lf 6510223439) (lf 3440927) (lf 121508719730837)) (node (lf 15637881001) (lf 1558295504352788506) (lf 3342697) (lf 15637881001)) (node (lf 828762948696850582) (lf 7047274595) (lf 86871887822876) (lf 828762948696850582)))) (node (node (node (lf 109962438246537) (lf 1414163272303001626) (lf 1630362445917470794) (lf 123155906297886)) (node (lf 48932092846103) (lf 58829979639883) (lf 16712114393) (lf 13825253454)) (node (lf 53328528793629) (lf 16309248211) (lf 3522875) (lf 53328528793629)) (node (lf 11745444006) (lf 123709890977949) (lf 3252619) (lf 11745444006))) (node (node (lf 113811198828687) (lf 8389107741) (lf 130307900154029) (lf 16643981347)) (node (lf 1269787) (lf 7315628109) (lf 139104664395965) (lf 15369764960)) (node (lf 123705863938193) (lf 14161600663) (lf 3211591) (lf 123705863938193)) (node (lf 16308953267) (lf 9298167940976408625308) (lf 10604380190) (lf 16308953267))) (node (node (lf 1466517) (lf 811075) (lf 134156727894194) (lf 12214362166)) (node (lf 12550660251) (lf 1504246261309030414) (lf 3547567) (lf 136354877866086)) (node (lf 125356406571176) (lf 15101272217) (lf 3539291) (lf 125356406571176)) (node (lf 1499191) (lf 128658297356515) (lf 100065759117336) (lf 1499191))) (node (node (lf 954862087519273109) (lf 5973286983) (lf 9298276040562678857908) (lf 15369453626)) (node (lf 8117414157133615939724) (lf 114912858316945) (lf 3195173) (lf 8117414157133615939724)) (node (lf 58827831861259) (lf 120960977617050) (lf 3506539) (lf 58827831861259)) (node (lf 3825655861) (lf 128108608413863) (lf 10469531676) (lf 3825655861)))) (node (node (node (lf 2885902347) (lf 103916399583387) (lf 130307900137643) (lf 128653464518686)) (node (lf 101715094462613) (lf 99740291233316286277107722) (lf 16711884985) (lf 133054732320846)) (node (lf 2214830105) (lf 5704933397) (lf 3408193) (lf 2214830105)) (node (lf 1466419) (lf 121510733389981) (lf 3449251) (lf 1466419))) (node (node (lf 114908697059469) (lf 103916399599773) (lf 202317388120144) (lf 1425475)) (node (lf 32437539397643) (lf 13758980237) (lf 2040033) (lf 136354475212896)) (node (lf 1008894837687255184) (lf 14094483606) (lf 3359055) (lf 1008894837687255184)) (node (lf 7852171315) (lf 1585320401323098192) (lf 1179715) (lf 7852171315))) (node (node (lf 1728663) (lf 1745097) (lf 2007157) (lf 12214640694)) (node (lf 1286173) (lf 114363102478478) (lf 3277077) (lf 138554169589866)) (node (lf 127005875314855) (lf 123709622493337) (lf 3473761) (lf 127005875314855)) (node (lf 3691405335) (lf 860261) (lf 119856968712216) (lf 3691405335))) (node (node (lf 30238650327047) (lf 5973286921) (lf 942183) (lf 136351925076026)) (node (lf 18144022454287) (lf 123709085556881) (lf 3326245) (lf 18144022454287)) (node (lf 129204361732267) (lf 53332555817045) (lf 3375473) (lf 129204361732267)) (node (lf 8120639513) (lf 127558852591782) (lf 15369207836) (lf 8120639513)))) (node (node (node (lf 112161730035853) (lf 102816283967642) (lf 129758144315562) (lf 1425443)) (node (lf 119309428007061) (lf 129207314800843) (lf 1711436585663037532) (lf 14630559834)) (node (lf 88521357631641) (lf 14832836821) (lf 3522881) (lf 88521357631641)) (node (lf 102816619602099) (lf 139103322218653) (lf 3391869) (lf 102816619602099))) (node (node (lf 720655664502898824) (lf 1135011022429913260) (lf 7852679219) (lf 1425509)) (node (lf 50031738740763) (lf 15906611405) (lf 3195139) (lf 15705350250)) (node (lf 434211) (lf 53332287234073) (lf 3539279) (lf 434211)) (node (lf 12416622771) (lf 15101305049) (lf 15436218470) (lf 12416622771))) (node (node (lf 945853788618670228) (lf 125358554317000) (lf 112434528969722038816768052) (lf 133053121708086)) (node (lf 121508719730843) (lf 53331750412365) (lf 3522841) (lf 121508719730843)) (node (lf 12416524455) (lf 50033349713947) (lf 3195235) (lf 12416524455)) (node (lf 100617327796375) (lf 1908965) (lf 128653061865496) (lf 100617327796375))) (node (node (lf 1253527) (lf 13490512009) (lf 2039929) (lf 15033172035)) (node (lf 720663361889681550) (lf 63228026200147) (lf 3162419) (lf 720663361889681550)) (node (lf 128654538801323) (lf 68725718605909) (lf 3482023) (lf 128654538801323)) (node (lf 136901614297257) (lf 8121032777) (lf 136349911810076) (lf 136901614297257))))) (node (node (node (node (lf 79187223900077411688054791) (lf 1116994424494424216) (lf 1049465172316979368) (lf 10603749406)) (node (lf 1499287) (lf 15638012041) (lf 8120901689) (lf 16912449603)) (node (lf 1318945) (lf 16309248211) (lf 3359035) (lf 1318945)) (node (lf 12684992653) (lf 123709890978005) (lf 3342709) (lf 12684992653))) (node (node (lf 96217938927759) (lf 68723570860085) (lf 13429788191944845590604) (lf 15033172003)) (node (lf 7969822190145161576596) (lf 1679437) (lf 16980549853) (lf 136354072559706)) (node (lf 123705863954577) (lf 14564352199) (lf 3293509) (lf 123705863954577)) (node (lf 16308936883) (lf 9298167940976811344028) (lf 3383707) (lf 16308936883))) (node (node (lf 936836693155217544) (lf 581699) (lf 134706483716275) (lf 16644423800)) (node (lf 12550643867) (lf 43435743043599) (lf 3350935) (lf 16912449637)) (node (lf 1482925) (lf 14564368537) (lf 3391835) (lf 1482925)) (node (lf 16443187381) (lf 1859683) (lf 85772107743256) (lf 16443187381))) (node (node (lf 14295474325) (lf 15503843527) (lf 139104664576181) (lf 119859250413626)) (node (lf 6936696433977169445004) (lf 6510223437) (lf 3473695) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 121510733439179) (lf 3359083) (lf 15637749897)) (node (lf 101167352037526) (lf 7047274567) (lf 11678220316) (lf 101167352037526)))) (node (node (node (lf 109962438312073) (lf 1414163272302936090) (lf 1630362445917470762) (lf 10604027934)) (node (lf 84628054144109948558278664) (lf 50033081278475) (lf 16712114361) (lf 15369617486)) (node (lf 2214846489) (lf 1744981) (lf 3326269) (lf 2214846489)) (node (lf 11745443982) (lf 139103053766869) (lf 3277175) (lf 11745443982))) (node (node (lf 113260302041231) (lf 11658900734477227950108) (lf 1135037413527748780) (lf 16912449571)) (node (lf 17044376608779) (lf 14027432139) (lf 1139544861982818492) (lf 126458870415456)) (node (lf 123705863905425) (lf 14497235142) (lf 3342663) (lf 123705863905425)) (node (lf 16308986035) (lf 1843297) (lf 1425552) (lf 16308986035))) (node (node (lf 1728661) (lf 696393) (lf 134156727763122) (lf 113261912113206)) (node (lf 14698143899) (lf 1504245711217672206) (lf 3383707) (lf 138553901154406)) (node (lf 1368103) (lf 16711885001) (lf 3318163) (lf 1368103)) (node (lf 3825655859) (lf 133056343867619) (lf 102264782405656) (lf 3825655859))) (node (node (lf 1237015) (lf 7047028807) (lf 991347) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 123709085573321) (lf 3227941) (lf 8117414155484147122316)) (node (lf 1342104577679573002) (lf 120960977551514) (lf 3539307) (lf 1342104577679573002)) (node (lf 3825655833) (lf 127008828350631) (lf 113260167282716) (lf 3825655833)))) (node (node (node (lf 95118293082253) (lf 103366643826858) (lf 129207851638955) (lf 133051511095326)) (node (lf 119309428007063) (lf 120410416455883) (lf 136904835801273) (lf 136353267253326)) (node (lf 53328528777241) (lf 14564368595) (lf 3440961) (lf 53328528777241)) (node (lf 32439284441139) (lf 139103053766813) (lf 3187075) (lf 32439284441139))) (node (node (lf 88520417992841) (lf 139100906021021) (lf 1990771) (lf 13825851470)) (node (lf 50031738724379) (lf 14832771277) (lf 16913465568) (lf 138553498501216)) (node (lf 352291) (lf 1777753) (lf 3408207) (lf 352291)) (node (lf 4094107701) (lf 1585320401323098144) (lf 13825605710) (lf 4094107701))) (node (node (lf 1466523) (lf 1745101) (lf 68727597867123) (lf 15369420854)) (node (lf 51131384569877) (lf 114363102445710) (lf 3211543) (lf 136355683172466)) (node (lf 127005875364007) (lf 123709622395033) (lf 3490145) (lf 127005875364007)) (node (lf 11437233557518980268054) (lf 893029) (lf 123155503644696) (lf 11437233557518980268054))) (node (node (lf 1252030384833748998) (lf 14027399367) (lf 942135) (lf 138550948364346)) (node (lf 1288047087694594070) (lf 123709085524113) (lf 3162411) (lf 1288047087694594070)) (node (lf 129205167038635) (lf 53332555817037) (lf 3408241) (lf 129205167038635)) (node (lf 11511308765289750364184) (lf 127008761233574) (lf 126454307012636) (lf 11511308765289750364184)))) (node (node (node (lf 1171471) (lf 1548349) (lf 129207784521898) (lf 12214255651)) (node (lf 119309428072601) (lf 119860593524939) (lf 1711436585663037500) (lf 15369715802)) (node (lf 88521357631633) (lf 16443449557) (lf 3547567) (lf 88521357631633)) (node (lf 12282405043) (lf 139103053717661) (lf 3416479) (lf 12282405043))) (node (node (lf 7674566190327676371080) (lf 1135011022027194524) (lf 64329148424243) (lf 1876142)) (node (lf 50031738707979) (lf 14832738445) (lf 3227907) (lf 16241279077)) (node (lf 160535408967714) (lf 66526963769369) (lf 3162451) (lf 160535408967714)) (node (lf 12685058227) (lf 15101304993) (lf 15704653930) (lf 12685058227))) (node (node (lf 1243039680132513813) (lf 1630279) (lf 139104933028083) (lf 136351656640566)) (node (lf 103914654638229) (lf 5436465229) (lf 3391773) (lf 103914654638229)) (node (lf 11342766217) (lf 1558296054712647754) (lf 3309923) (lf 11342766217)) (node (lf 828762948696850582) (lf 1941733) (lf 133051108442136) (lf 828762948696850582))) (node (node (lf 10671562903) (lf 14564335817) (lf 8121131113) (lf 15435874371)) (node (lf 87971601793174) (lf 1522279351851835458) (lf 3309875) (lf 87971601793174)) (node (lf 128655344107691) (lf 68725718605853) (lf 3506545) (lf 128655344107691)) (node (lf 136901614297241) (lf 13282196222757368004680) (lf 138548935098396) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a36ec307065d 0xb9416446df87ae 0x1b8e35a86970dc3 0x1b96320802b0b79) (w 0xcba373c27f04b9 0x1bae13186e98616 0x1382376c4790cbd 0x1bbe28984e18b4e)) (q (w 0xbb42d746f181ee 0x1bd603e83308de7 0x3da37bc5a70a25 0xbb416a46f9817a) (w 0x1ad237ec02b0df7 0x147237fc6af08e2 0x16542c9451d899a 0x1c0605e86688b27))) (q (q (w 0x972381c3cb07e1 0x44c1dd470586a2 0x1a8405e866e8e0f 0x1c2e02984528e13) (w 0x1542386c30b066a 0x11c4376470f89c2 0x1b3423986588ddb 0x1c4604386ed8dda)) (q (w 0x1c341e58445066a 0x169c283470d8962 0x1c4e25886ec8a0f 0x11c4323471584ce) (w 0x78a38cc6410e2f 0x5d40ad471b82ba 0x7a40f1815d029a 0x1c7e23886408e3b)))) (q (q (q (w 0x99c38a80870e39 0x97414c84a5083a 0x1aba38ac3e104c6 0x111c38a471d88e2) (w 0x98c12e82990832 0x119425283e10e1a 0xa741b5444788ce 0x1c560f581e28e1b)) (q (w 0x196a390c1610811 0xc1c1b5472388e6 0x1c9e15786e68e4b 0x14c19a472985ae) (w 0x99c23886c88e57 0x12c436984530e56 0x169c2ba472b888e 0x1cae185872a8e5b))) (q (q (w 0xd641b682530545 0xcd4197807d00a2 0x97417685be8e5f 0xcbc39782d304fe) (w 0x1cac1e6844504ce 0x12cc25883e1088e 0x972223c465094e 0x7a22dfc2ed05e2)) (q (w 0x1cae0d6845307de 0x15c2274c4cd09d1 0x94421385250b1a 0x40c0288100884f) (w 0x19bc23886748e5f 0x1cce05e80f88e63 0x1ca416c47358226 0xfd40b281e08e53))))) (q (q (q (q (w 0x44c2dd473782aa 0x1cee09381028e73 0x11c435283cb0d41 0x165c27e473d88de) (w 0x13f609f819909d6 0x112a39fc0890209 0x1d061818331063e 0x127a3a1c1c708d9)) (q (w 0xcca3a2c45b044e 0x144a3a3c27704fe 0x55c1f947498a0e 0x16742cf85528e97) (w 0x1d3e11b82188e9b 0x3fa3a8c07f0205 0x1d56300875380fe 0x155a3abc4cf0b35))) (q (q (w 0x1d6e28d87598ab2 0x15f429c475d8772 0x14ee2ac853a8a73 0x14523afc70f0771) (w 0x15123b0c59d0b3e 0x1d962a887638b4e 0x1422265c4cb0a15 0x132c2a545098b3e)) (q (w 0x1d9e3b1859a8997 0x13d412884c70a51 0xb4e13382d28ed3 0x1c123b5c29706dd) (w 0x55c0c64705868e 0x1dbe175825c8edb 0x832280c5a70a01 0x11cc3274771832a)))) (q (q (q (w 0x55c0f447738d2e 0x1dde1c9825c8eeb 0x13b23bcc59f0b39 0x141609f85050b32) (w 0x18623bdc52104a1 0x13d23bec60308e6 0x1d4a263c13f098e 0xf8422644f5819a)) (q (w 0xcc23c0c3db0eff 0x5e420e47838612 0x1e1e01681048f0b 0x1e2632984730d69) (w 0x106a3abc7570a69 0x33c07f478b8796 0x1e3e0ab81908f1b 0x15443c8c5a70a69))) (q (q (w 0x151a3cac2cd0f27 0xf2c22947978b3e 0x1e6e29c84e68f33 0x64a3cec15707e9) (w 0x88c2ff479f82ae 0x88c2fb47a1844a 0x88c33947a38cde 0x8b432447a58bf6)) (q (w 0x14140fb47a78bce 0xf8422541f78d86 0xc14198450587b6 0x78a3d5c3470f53) (w 0x15ea03dc07b0352 0xdfc34d44c98992 0x10722bdc5f30d6e 0x159a3d6c1810312)))))) (q (q (q (q (q (w 0x47407f47af8b4e 0x1bdc2b3411d80fe 0x5040a382048f63 0x1ed601585ac8f67) (w 0x128a3dbc1a90431 0x1d8412247b98846 0x1ef63d7859a8f77 0x1efe0de81c30431)) (q (w 0x8323e0c173031d 0x12e23e1c2450e92 0x427587c58b2e 0x12e400047c7827e) (w 0x159c20744b98976 0x1de42bb44bb899e 0x7bc0f885e08acf 0x1f2e3a4820e8f93))) (q (q (w 0x10323e6c1f10c61 0x133428647cf8846 0xf3e1ed83ce899b 0x127a286c5070b35) (w 0x9c2dd47d18842 0x1cb639685348fa7 0x1dda3eac179031d 0x165c2754777871e)) (q (w 0xdb23ebc13f0a7e 0x15f42b547d981a6 0x1f760c0818e8fb7 0x14fa2b4c59f0ad1) (w 0x16ba29fc5210b2e 0x9723efc02d0052 0xcd419882630686 0x1f8e13183328fc3)))) (q (q (q (w 0xc1c1b847e58692 0x1c6e38d815a8fcf 0x9723f4c26705b1 0xc7412e47eb8712) (w 0xadc3a383310fdb 0x1fbe01682d48e8f 0x1fc61a1834904b9 0x9723f9c3c301fd)) (q (w 0xe1c3f547f58632 0x1fe60ac83f28fef 0x7a23b7c2ef0edd 0x166c25147fb8e36) (w 0x1f1429044cf899e 0x1f1a290c2510002 0x72c2364197832e 0x6ac0f444ad895a))) (q (q (w 0x1ff60d5821c8f8b 0xf323b4c769027d 0x95c1d443cd87b6 0x15642bf43a7874e) (w 0x1ffe18383308753 0x112a400c1270b5d 0x49427a48038646 0xdc4158836c900b)) (q (w 0x20260d58452900f 0x138a405c3ef079d 0xa3c290480d8b3e 0xf2c22545218516) (w 0x2046150836a901f 0x1512409c22d0489 0x20561af84cf899e 0xb9416587930769))))) (q (q (q (q (w 0x206613e800e902f 0x1be42a3c80d0a8d 0x972406c0bd06c6 0xd8a1abc35706aa) (w 0x152240dc28d0166 0x104c1af856b0afa 0x72c10b456b851a 0x1c3c1dd457d8382)) (q (w 0x207605880f68e1f 0xa7a40fc11f0e5d 0x11a410c25d0602 0x99c19a4823801e) (w 0x209e1bc8362904b 0xeda223c447089d 0x20ae1b088298eca 0x1062416c1ab0c65))) (q (q (w 0x48c081482f8852 0xea61d485569063 0x4fa2abc2970df5 0x6ac22644f389e6) (w 0x20ce06281008df7 0x102241ac3070c71 0x1e4c164483788c2 0x179a41dc3bb1073)) (q (w 0x11e4318483d86f6 0x3da420c641107f 0xb9421a48438e1e 0x211e17083ba908b) (w 0xeda424c2e50775 0x11cc318484b8aa6 0x213e0898600909b 0x942428c2e50771)))) (q (q (q (w 0x50420345298a52 0x76424c84b1085e 0x11841a2844f0662 0x2042e541d984ae) (w 0x18fc0ec871890a7 0x9143b084a283b3 0x210238cc2250236 0x147c28141d983b2)) (q (w 0x2156114820c8a07 0x215e21a83a90769 0x562396c72d0869 0xf2c41b83f303ba) (w 0x7740a0842e83bb 0xc7c31f82570662 0xf2c225846508a6 0x9a419741d983b2))) (q (q (w 0x41c02185ae83bb 0xa43004837803e 0x21060d6884090b3 0x216e2d78029109d) (w 0x21c1988337076e 0x57c023485d85aa 0x5340fe81e10b5e 0x41c1fd864708c6)) (q (w 0x18dc17283b9086a 0x154c2bb883f10ba 0x115424e859d0b3e 0xacc2108841089e) (w 0x1904160842d0572 0x974214864906f2 0x7820afc63f03b2 0x12d438b42c182b6))))))) (q (q (q (q (q (q (w 0x57c31d83fb8c82 0x57c1b5863882bf 0x76412e82bd0566 0x6bc0bd415f8c7e) (w 0xf2c229841f0aef 0x974159842d02be 0xee20afc63f03b2 0x44c1b081d98eca)) (q (w 0xc2c0af442d817a 0x1676181825c82bf 0x78a420c12f0b95 0x12c4324485d80aa) (w 0x1496292825090bf 0x127223fc47f0939 0x12042b3c4350ace 0x1c841fb4861890a))) (q (q (w 0xfe421a472187e2 0x2196246833090c7 0x6b40438867889e 0x20fa434c641107e) (w 0x21c19a486b810e 0x21be112820e90db 0x21c614d838906d5 0x16ba439c161080d)) (q (w 0xbd42d74875825a 0x21ce43981e690ef 0xd6243cc0bd06c5 0x21ee19783350102) (w 0x112a293c52704a1 0x704236487d878e 0x91243fc44b08a6 0x1c5a440c1f5022a)))) (q (q (q (w 0x113a38bc64110d2 0x1f42e5486988c6 0x220e19b833f0662 0x1d5430080c10bcd) (w 0x1d5608381130232 0xeea29fc53f04a1 0x14c19847958f2a 0x152e2ac854a910b)) (q (w 0x179a2a2c6f70a89 0x1ac19245599026 0x1bde1a181dc864b 0x214a443c29f0831) (w 0x1fe23e6c7cd03ea 0x5ec0d681410812 0x114c2258461035e 0x84c0c0817a90a7))) (q (q (w 0x214e31f88529113 0x214c25984b510fd 0x1c5c3c583cb0c7e 0x99c197485382be) (w 0x114c18f88849117 0x1c5c1e5888d8896 0xed4077883c911f 0x15444418057009a)) (q (w 0x97c37085350b4e 0xb9431f86470e42 0x123444245358c6e 0x114c444844b0a6a) (w 0x169e28684a08a6b 0xa6415a85350c71 0x223c12e829b0562 0xa2431f88530c76))))) (q (q (q (q (w 0x1c5c3c583cb0832 0x97c166453582be 0x11ae1f0846a8e2f 0x11b23a1c3e10e85) (w 0xf74203446d87c2 0x10261ee8408880f 0x12b2217c3df085d 0x4dc0b844ad8646)) (q (w 0x986123826082e3 0xa4a14ac2490529 0xf541ff42938492 0x11761ec845c87ff) (w 0x6620cdc1390335 0x92c17f41998272 0x5be09b816e85ff 0x1eaa1e4c13b0791))) (q (q (w 0x4e427e47ab80fa 0x7de31681f689fb 0x2290c2490a41 0x131400044c38986) (w 0x12f625e8000898b 0x225fc4bf0001 0x134400340018982 0x1306275813e800f)) (q (w 0x4fa268c4ed027d 0x13c409f44eb89de 0x9462918250827f 0x11ea276c58f08f5) (w 0x164423d44ef8b16 0x11ee2c4847a89e3 0x136a26fc59f09bd 0x165400344db8b2a)))) (q (q (q (w 0x137628f84dc800f 0x13da28fc5970a55 0x165c23d44f78b2e 0x148e2cc855c88f7) (w 0x12f2295c5990a61 0x166426844bd8b32 0x9462cc825089a3 0x13aa25fc58d097d)) (q (w 0x163429244eb8b1a 0x62b980008a4b 0x130a09fc573027d 0x153c29344c38a9e) (w 0x143e288850e8a4f 0xf22262c5110989 0xf421e4c3d3049a 0xf8425643d187b6))) (q (q (w 0x5ec02c821887a7 0x113423681470396 0x95c25984b500b6 0x1e2c29a863f0b3a) (w 0xf861fd815f0796 0x127a256c0b710a9 0x1802288c20d0a1a 0x88c12245319002)) (q (w 0x15760c0823e8a9f 0x66427fc4c309fd 0x15ce18c88028333 0x1626226831b08a5) (w 0xb3c2c5c79b01f1 0x163e05681008b1b 0x1f3a2c8c54706c9 0xf1c14684a30f7a)))))) (q (q (q (q (q (w 0xe642b986390f4e 0x19242118373070e 0x43c09685588b2b 0x18042e583c50b5e) (w 0xb24044808105b6 0x11cc28e853b0c62 0x19243e7856f0ada 0x191c3e686430966)) (q (w 0x8942884559896a 0x2243198601017a 0x115423986311012 0xf1c2c4844b032a) (w 0xcbc198825f0ab2 0x191c4088639051a 0x16543248423096a 0x18fc12e84b30c6e))) (q (q (w 0xc0c1a183e10c86 0x222a2acc63f04ba 0xfec2ac83030686 0xd8a2acc63f04ba) (w 0xdfc05b84a30ece 0x97c39045958452 0x16661bf881a8b2f 0x10322cec2fb10f9)) (q (w 0x166c43f87af078e 0x1e9c40a84a305f6 0x95c31f83730736 0x133c40d459f8936) (w 0x126c2f387a706fe 0x167c1e288750a62 0xa3425a842310ee 0x133e1f086430ab2)))) (q (q (q (w 0x14c617582b105a5 0x1f342cfc2fb1049 0x14743b1881306c2 0x2cc25185a50b36) (w 0x126c2f387a706fe 0x41c30088750c8e 0x108c29883c51002 0x133c31b82eb096a)) (q (w 0xf84321855907f6 0x14c610f84a2899f 0x172c0fa81151025 0x128c2d2851d069a) (w 0x12d4323837f045a 0xa3416986368f37 0x115437d47bd8512 0x11cc24f83c70c62))) (q (q (w 0x14543d787790f9e 0x200621182450a26 0xa940c281830585 0x87c0d5821702fa) (w 0x5f6321835b1002 0x1d1400180210331 0x1de407b80f9041a 0x144c28a84e10a0e)) (q (w 0x18cc05e8225048a 0x43c239863102fa 0x108c21b861d0c6a 0x190c3de864703ea) (w 0x2143f9417d858a 0x2b407641998182 0x91407c8745843e 0x1f3c2b7851d09d2))))) (q (q (q (q (w 0xb5c390801f078e 0x18dc1698267056a 0x664300810f02fa 0xd342e581f50f7a) (w 0xef4323879b0bce 0x18fc25a83c10786 0x108c267855907f6 0x10a0bec3e10c86)) (q (w 0xbec22741998032 0x5f4259864887f7 0x133e00f80f882fb 0x20c0f1479b89c2) (w 0x65438a47f3835a 0x20062b4840c8e2b 0x179c11280cb0c65 0x1802401c813048a))) (q (q (w 0x45408785e7018a 0xcc241ec1f51006 0x20f42e5834d0102 0x15bc239851d0c62) (w 0x21fc14483c7081a 0x108c183880706d6 0x18fc32384b30c92 0xe2412b83e10c86)) (q (w 0x12d42ac817d0c72 0x5f4237864482fb 0x15663bc84a087c3 0x191a41ec25f0591) (w 0x1d9c1b043e187c2 0x12743ab82c890a7 0x191a3abc423051a 0x21de322885588de)))) (q (q (q (w 0x2052400c8010a6d 0xf8243ec423051a 0x214c25043e1896a 0x1802429c229016e) (w 0x20f4197488381ee 0x22460c2842e9113 0x1bc1994893883e 0x225e0288330912b)) (q (w 0x2266198805106d9 0x4943a8489b8602 0x214e1bf8852824b 0x10d244ec779093d) (w 0x11d4320489f8846 0x10ec2d384ac9143 0x12b22d3c37f0886 0xa241b548a3899a))) (q (q (w 0x229e17d8330914b 0x22a6059837f06c1 0x22ae078804b01d9 0x1504130824f05fd) (w 0x1400884c50a5e 0x22b6370835f06c6 0x205c2a887910ec6 0x18fc0a648af876a)) (q (w 0x14fe29f82fe9163 0xbec459c28d06bd 0x22de0028260916b 0x22e617282cb0dc2) (w 0xcc245dc7590769 0xe8412e48bd80fe 0x1d541dc48bf873e 0x230e17d835e9183)))))))) (q (q (q (q (q (q (q (w 0xbec20c828906bd 0x22e2462c5350796 0xa3423884850e5a 0xcec210815f0c86) (w 0x231e28e853c8e5b 0xc9623283030649 0x5400284c50a5d 0x22e437083631193)) (q (w 0xff41468411102e 0x10840af88570c86 0x232e172861d0c6a 0x157c45c83c91001) (w 0x200612885270a5a 0x22da45cc28d1075 0x94416582c90a5a 0x233e19d83b1119b))) (q (q (w 0x172a468c11b0489 0x4a42d747558eaa 0xdec19f85e70b96 0x234e08383b90776) (w 0x235612f82fb065d 0xcba46bc6e106be 0x236e19988d980aa 0x2b446ec2fb06c1)) (q (w 0x1d5608d875491bf 0xf2c470c26507e1 0x2396129888691c7 0x2314473c28d0c85) (w 0xccc12f82650592 0x18c421a80810842 0x11c423984850c82 0x15543c887630992)))) (q (q (q (w 0xb9446083370aa2 0xcfc2e588550c8a 0x22dc16448c18c8e 0x1b8446488b78596) (w 0xa34208881706c6 0x9941fc87030c86 0x1084465885704d6 0x1904172861d0c6a)) (q (w 0xf2c47288c49193 0x22b440b48cb86b6 0x23244658643051a 0x19043c887630f5e) (w 0xb941da84710aa2 0x191c162861d0c6a 0x22b646088550c8a 0x1062460c3cb10fd))) (q (q (w 0xa3432188c98796 0x18f432088cf0512 0x23961ba83770c6a 0x4a445880690149) (w 0x1c0c2d78405050e 0x233c14686430856 0x10d413285750f22 0xde432484210e5a)) (q (w 0xec419b837b0bce 0x944296833f0b96 0xddc31a863d0676 0xd92143c64106ea) (w 0xbec12280190e8a 0x18fc12e83310b5e 0xcfc2e583250766 0x19141b983790c92))))) (q (q (q (q (w 0xc9619b837b0bce 0xc941d9c2650665 0x234c21a86df051a 0x14743cb85550aea) (w 0x14f429b85390f22 0xcdc1bc828711ca 0x14942b886450762 0xddc31a863d0676)) (q (w 0x18c4040864106ea 0x11c42398487090a 0x2154323833f0b96 0x238c0af4287915a) (w 0x14b445b828d0c86 0x10d41fc83fd04a2 0x190431a863d0842 0x94c2cb86e0864b))) (q (q (w 0xf2c20c88870512 0x22dc47383b1858a 0x191c31f8641064a 0x94429682e506b6) (w 0x112a192c6350c7a 0xcca2b8c4650606 0x15d443145978102 0x22dc32187910e06)) (q (w 0xb9432086451002 0x18d431e82510a5a 0x684233844c8dbf 0x1c0c21584051162) (w 0x1b7c14686430796 0x1904322826b04ca 0x1d541dd44058842 0xff421a857f0eb2)))) (q (q (q (w 0x57c321828d1002 0x18d431e8421080a 0xdd41bb88550c8a 0xa1c45683790c92) (w 0x191c239863108e2 0x132419243fd85ca 0xeec2a885550f22 0xc96172826b0eaa)) (q (w 0x7ac3e6815503cd 0x8ec11c82451162 0x111443d4405843e 0x101425784650aff) (w 0xa3441d825f0e42 0x14743c883b10c86 0x1d541dd855b0aa2 0x18c417283fd064a))) (q (q (w 0xa1c23884730c82 0xdd41bd86490bce 0x22b41b9837706f2 0x18fc1ad88550c8a) (w 0xb22143c3af0c8e 0x3fa155c2ab0552 0xdaa192c36d00aa 0x4c14a43b18612)) (q (w 0xfa009c2cd0592 0x79415a809f0142 0x16bc393881106b2 0xc7c1e5827907de) (w 0xc42278453066a 0x225c0678057010e 0x1914183836b06da 0x11cc23786410c62)))))) (q (q (q (q (q (w 0x191c162863f08e2 0xa1c31c8373075e 0xa561568426807f 0x1592156c3071131) (w 0x99419743fd898e 0x109e3a683b6880b 0x1d6c1db46df8942 0x223c460472d848a)) (q (w 0x11fc21a47458c7e 0x1de43a286430846 0xed42aa85530992 0x190401f849b05ca) (w 0x11bc322830708e2 0x11fe14386390c8e 0x9943818285065d 0x20f443d47cd8a6a))) (q (q (w 0xdac12982570512 0x21b2400c2c51022 0x1f34400877704ca 0xb941da85510f22) (w 0x1914183847f0c92 0x11cc23786410c62 0xebc323863f08e2 0xfe01f82870c72)) (q (w 0x18c432280810ffd 0xcfc2e5847308de 0xa1c31c803f066e 0xa24165403f8c8e) (w 0x94c2174287803e 0x232420f815f030a 0x9ec1f9447f8796 0xb9441d480187ee)))) (q (q (q (w 0x20f60e5846c9023 0xf2c46482b1110d 0x223e3af80f690c7 0x14444cc05703c5) (w 0x113c0568770915b 0xa2446148cf86da 0x22023a2c47f0e8a 0x16bc42085e70f4e)) (q (w 0x109421a484190ea 0x99446d42df85be 0x190413286e8884b 0x5f41a4864708e2) (w 0xfe01f863b10ee 0x782374c06f114d 0x1ba41b048758356 0x21de26385868dd3))) (q (q (w 0x1f1e03880210f8d 0x972440c1eb0489 0x1d4a1c8c3950722 0x180408c85e7018a) (w 0xaf44484753820e 0x5c2448c419083e 0xdb2461c4eb09f2 0xe142f380c50612)) (q (w 0xa1c39f48d38772 0x11dc31880cf06de 0x180446985510f22 0x1d54324864505ca) (w 0x97c1848334850f 0x22439f801f059a 0x1e4423b8631019e 0x191417283b90aa2))))) (q (q (q (q (w 0x18ec14383730c02 0x46c3a985ca850f 0xfa143c63b050e 0x18e414387538962) (w 0x3fc08f85ae850f 0x1de43d384a291a7 0x179c1c283b90aa6 0x31408f832491c7)) (q (w 0xee43a684a2864b 0x179a472c3850452 0x5bc13588e50722 0x159427c829107fe) (w 0x131c27587cf081e 0x10d424e84590872 0x187431e863f0846 0x155426485510f5e))) (q (q (w 0xdcc1dc85530ef2 0x9941a783328523 0xccc00f871689d7 0xc5c39344f9820a) (w 0x1c9e19b87068e2f 0x23961a7834504b9 0xcba470c40111c1 0xa6c12e82650612)) (q (w 0x18e444d83b10c7e 0x3e40f987c69137 0x13a4056880301ee 0x172c2ad836f0a3a) (w 0x23941a987070536 0xb94089889b066e 0x187431a863d0c7e 0x192431c82870c76)))) (q (q (q (w 0x1f1e32288a1007e 0x1b9e18e82b70dcd 0xd9e14483671111 0xd9c184889706e1) (w 0x44c1dc85510f22 0x10a401c2e506e6 0xe5409885af0062 0x1b9c4728353057e)) (q (w 0xfc162863f1006 0xa1c3e3863b01e6 0x91215fc7530c72 0x3241b647c7844a) (w 0x44c47183091007 0x222632482e50846 0x97c19388a51075 0x2224321489b866e))) (q (q (w 0xafc143863b0c72 0x44c14848898ea6 0xfc23e83e305ca 0x228432486430c8a) (w 0xafc44484b10c8a 0xa1c31d8639007e 0xa4614d882e850f 0xa1e01f84b5050d)) (q (w 0x5be26084f702dd 0x13e215fc3f907e1 0x13de044833111be 0x87c1b080ad0f6d) (w 0x192424e84a30876 0x3da27cc4770c62 0x97c37046e98dd2 0x20be17d835d065e))))))) (q (q (q (q (q (q (w 0x21c444c1a903d1 0x13e4210841907de 0xa2405e863311b6 0x1804374882f06be) (w 0x11dc320863109ee 0x1e443b1877908ea 0x156c2a8855309d2 0x191417287550772)) (q (w 0x18ec143864906f2 0x1e443b184f689f3 0x13e63a984f889ef 0x13e2417c25507c1) (w 0x1f3a27cc03f096a 0x15d421c88a58f5e 0xb9421184350ace 0x190c146864507f2))) (q (q (w 0x10322b3c28706f2 0x14dc2b488df8872 0xfc412f87570dc2 0x11d417284230c82) (w 0x191432483790ace 0x13e4321828d07a2 0x22c22b3c63b050e 0x159a3abc2390476)) (q (w 0xf822b3c03f0962 0x159c27c83d111c2 0x13e632288a1007e 0x17a290c2fd0a41) (w 0x3d4049808f036e 0x1bc04486010166 0x1bc044888280bf 0x24e1f581e6811f)))) (q (q (q (w 0x13543bd827100bd 0x425c83350942 0x4417d843b05fa 0x209c1af825f000a) (w 0x1d8c3bc82c90596 0x15442a984dd0f22 0x18d431e83b50ab6 0x11dc31883790c3a)) (q (w 0x230a02fc3370c8a 0xd742508211044e 0x187431e843b0886 0x234a07ac28f051a) (w 0x2f42f386010112 0x3d41b080ad016e 0x133432284770c62 0x1de42a887630ab6))) (q (q (w 0xa1c1bc83b50aa6 0x106207ac4f9066e 0x10840f3833507de 0x10ec1ae849d011e) (w 0xa2423b863105f6 0x5540ce88b0836f 0x5dc04381e703c6 0x86c2108530844f)) (q (w 0xd840568227083a 0x3d408d8633036e 0x1d8c2ad84e9092a 0xed42a987790aa2) (w 0xa343218289066e 0x11dc31882e500be 0xa9c1a985cb06f2 0xfc31f864511ca))))) (q (q (q (q (w 0x24a02fc28709f2 0x17c42f4093892e 0x1914450803f0c76 0x17e01f84f90696) (w 0x1e5c17285530769 0x21ca07ac15f118a 0x190423c86310652 0xcdc31f837901ea)) (q (w 0x20d41428535092e 0x14d207ac2850a6a 0x6de3818279064e 0x1544144876306bd) (w 0xb9422483b50832 0xcdc1bc849503c6 0xbec0af84790c62 0x19041a785350652))) (q (q (w 0x17c01f80f5036e 0x17c1a78535106a 0x20dc1dc40f5807e 0xabc29c85530596) (w 0x221c2a48797056a 0x57c46282e50512 0xb141e5840108fe 0x6de324837906b6)) (q (w 0x6ac113c08703c5 0x180437480bd0c66 0x1544274876309ee 0xb943aa83b90ab6) (w 0x3d401f805f0926 0x11e4318864906f2 0xfc02f81b70c82 0x9c63dd84a0836f)))) (q (q (q (w 0x18cc0d58177042d 0x9c4143c21f044a 0x7fc45885cb0236 0x78a147c1eb03fa) (w 0x864043821f1102 0x2b405e86330356 0x17c27b86010dd2 0x57c46542a78ec6)) (q (w 0x11e4320870304ca 0x13a43b182a70c62 0xee42ad85510a3a 0xb9402f82c50eaa) (w 0x192407a8379036e 0xcc44358640836f 0x114a153c3070f9a 0xa9c31c42fd861a))) (q (q (w 0x18ec32480f5036e 0x3d601f84b100be 0x187431a82e5115d 0xb942118856836f) (w 0x17c21b81b686bb 0xf944528550836f 0x6dc172835d076a 0xde419b8643051a)) (q (w 0x1d4c07a863b0c92 0x1e443b188d6836f 0xee41f5c55107cb 0x190c14682e50eaa) (w 0x6dc258864906f2 0x6de07a863b007e 0x93e22e824f07fd 0xf342c1856307c6)))))) (q (q (q (q (q (w 0x6ec225813f09a2 0x1de424e84a308aa 0x108c1ae83b50aa6 0x3da09fc43705ca) (w 0x18f409f435d80e6 0xcdc321847d0c3a 0x217c02f8307007e 0x18e407a863b007e)) (q (w 0x1bc19a40f5836e 0x2b419b889b1086 0x180408882e506da 0xd4c1b685cb018a) (w 0xdcc1c285e7060e 0x18ec0db863901ea 0x12c4324803f00be 0x225c3f340f5807e))) (q (q (w 0x15443c88367027f 0xc1c17287550772 0x8621b3c2ad06e6 0xd9c02f447f8356) (w 0x18ec0db863901ea 0x3d6172889e80bf 0x6de23181a5089d 0xb021b3c22b098d)) (q (w 0xf2c47042c18356 0xfc25a805e89a3 0xb540888858807f 0x23941a982990b96) (w 0x47c080405f8c7e 0x18042f3802909ab 0x13de05680bd016e 0x239414c82d31141)))) (q (q (q (w 0x18fc47286f30c7e 0x13e6322803f0c6e 0x2284298c26707e1 0xf44322803f0c6e) (w 0x5ea27cc49109f2 0x99c46d4567830a 0x1ba602982188b07 0x18dc379c5831141)) (q (w 0x13e632284f9007e 0xbc612e82f10b5d 0x78a3a9c39106dd 0x1641b747bb832a) (w 0x1c8241ac29d0e1a 0x21c4124837850a 0xa5c12e81590602 0x18fc2c182d3050a))) (q (q (w 0x19402e430182c2 0x215e17d833480cb 0x13e632284f910a9 0x231242cc2550749) (w 0x13f20afc4d102be 0xd3c29a44d18366 0xa3a153c2a7060e 0x6ac04381e303f2)) (q (w 0x192425082250c66 0x5841948498851f 0xb0422781e303c2 0x23c3dd42c18356) (w 0x16bc27b8225041a 0xfc31b82c10c66 0x22c2047c4cd09d2 0x7e40fe8245050e))))) (q (q (q (q (w 0xa3c22a808f03d6 0x57c32084790c62 0x192431d82a70c72 0x1d8c2ad851d09f2) (w 0x1d542a987790aa2 0x56c0f3408f8c76 0x7fc04080a90012 0x190423c86310153)) (q (w 0x57e14482d482b7 0x17c2e5858302b5 0x41c01f86370236 0xed42d782db076e) (w 0xd7a02fc63b011e 0x93a047c7cf0b3a 0x10d426385650b0e 0xa5c31c415b8376))) (q (q (w 0x160c14488e5011e 0xf8c0ad82db05a6 0x10dc30e863d0c7e 0x15443d787630c8e) (w 0x115425185550992 0x108c2a98779093a 0x56e185844a811f 0x127422a808f079a)) (q (w 0x190c21185530ef2 0x23e324803f0c6e 0x46c2c183530b95 0x149c2c2845c8377) (w 0xd4c08380a8849f 0x190441f811b0b96 0x16bc01f86370376 0x18ec02f808f076e)))) (q (q (q (w 0x191c258864709f2 0x23e15887ec80bf 0x2a602f847d096d 0x20940ddc0871099) (w 0x1da2143c639060e 0x1f32147c2e705d2 0x21c2cf42a78616 0x113a160c7bd06be)) (q (w 0x119408d86f9105a 0x22443d85cb0c02 0x209413f806f0102 0xb9e133863b1116) (w 0x13a43b182c10616 0x13e423e855b0aa2 0x11cc318803f0c6e 0xb043aa83b68583))) (q (q (w 0xa9c32182870c76 0x18dc27c80a900be 0x17e02f871f007e 0xfc31b83370b05) (w 0xa1e04383308153 0x118422542c18616 0x1c6c3e244f78606 0xb0431845358356)) (q (w 0x1596320833708f2 0x161618680d306e1 0x17c27c80a90ac9 0x18c4133859680bf) (w 0x172c23884730c82 0x14c2054c337067e 0xcc227cc88b088a 0xa8c16945658616))))))))) (q (q (q (q (q (q (q (q (w 0x16760d7821c8b0f 0xeea2cfc2b10fe9 0xb6c30ec4350752 0x14c41fb83f90602) (w 0xa4c206430184ce 0x18e41b988348527 0x18dc31d805f06f2 0xc043204633807e)) (q (w 0x190c1e884750846 0x18e401f86370c66 0x191431d805f06f2 0xc0419b86f28603) (w 0x191401f86370c92 0x18ce18388028603 0xc041c285e706e6 0x17c32483790c72))) (q (q (w 0x12c432343018c76 0x209231ec64508de 0xc02320c05900a2 0x20dc1f8463d8c7a) (w 0xae415982d28de7 0x112439b8757095e 0x94c12b872110f6 0xae613384b10c7e)) (q (w 0x13a4173830305e1 0x161c16d83bb0ab6 0x179c1b9863f0572 0x18ec02f863906f6) (w 0x18dc31e82a70962 0x1c8215cc301007e 0xa0427c42e78afe 0xb9c129858704fe)))) (q (q (q (w 0x12c431f82b908ca 0xc0431e82a704ce 0x191c426803f0c6e 0x18dc05483010962) (w 0x12c4323863b007e 0x12c4323871f0602 0x6ec19a40a98602 0xf342b8835904c6)) (q (w 0x191c14b87050c82 0x12c41b5836d0e1a 0xdcc31f82ad060e 0x2a4180863d00be) (w 0x1802054c03f0c6e 0x179c42d8113103e 0x18ec054805f06f6 0x18e42d7803f0c6e))) (q (q (w 0x6ec192884e8377 0x18ec054805f06e6 0x18ec05481190bce 0x12d442a405f8b5e) (w 0xd240be40a980be 0xf140ddc0a90c8a 0x4b431f882f0ede 0x9fe02f803f0c6e)) (q (w 0x1912140c1af0431 0xfc31b846f0dd6 0xf841de84b50c8e 0x3fa13fc05f04fe) (w 0x9fc2d742a78106 0xae6265820e84ff 0x1c7a0ddc1bb00bd 0x128c21186430e8a))))) (q (q (q (q (w 0x144c28a87630ef2 0xeac1bf83c51082 0x18dc417876f0c72 0x179c324863f007e) (w 0x2a4322817d04a6 0x17c3d384b50c8e 0x1b7213fc1bb04fe 0x6ec13f82e784c6)) (q (w 0x19140be803f0c6e 0x17a01fc05f0152 0x103a01fc03f0966 0x2dc1b0405f82d6) (w 0x6ee1e587208153 0x16c213fc0270c61 0x99c37642f1823e 0xc961b984a08603))) (q (q (w 0xcca1f0c2e50c9d 0x9c2d84465869a 0x197a27cc631095f 0x97c3ca457f83ea) (w 0x16be1988335066e 0x19822f3c1790439 0x18ee32f86378962 0x198231ec3cb083d)) (q (w 0xdfc329863f8966 0x5ac0c7464386f6 0x2b42668631041e 0x47c2f4864b0446) (w 0x16c427c80510206 0xcfc1c2863a8c93 0x128a31dc3bb0772 0x12c43308433070a)))) (q (q (q (w 0x192c111873b0ca6 0x144081811f0bd2 0x19242d285b109f2 0x1bac19f865e8dd7) (w 0x19242ad863b076e 0x33c3288643019a 0x173439d8653020e 0x40c08f85e90246)) (q (w 0x18ee2d884f900a2 0x18ec321c0850209 0x7d439644f989f2 0x2e4262463b867e) (w 0x9140dc84a08c93 0xac0c741b98456 0x1c6e05d84c28dd7 0x1c7e1cd839904b9))) (q (q (w 0x1cde11081f30489 0x8723a2c2990df9 0x5323aac21b037e 0xac2d847578cae) (w 0xf1c15f47698c62 0xc7c18b844a857f 0x1e9e0bc821a862f 0x202a18bc3cb062d)) (q (w 0xc743f547bb886e 0x1f360a983f28f7b 0xa8a257c4af0209 0x1d941af47eb855e) (w 0xa7a405c3b70feb 0x20b620f841b0566 0x20be46483cb1125 0x20d60d284630899)))))) (q (q (q (q (q (w 0x632244c4890939 0x15c10b483782a6 0x2cc07c483f8436 0x97418e836c9083) (w 0x2140678104909b 0x21560df823e909f 0xcca3f5c7eb05ad 0x1e3238bc2d70e2e)) (q (w 0x9e4134478d810a 0xc2442dc3350662 0x2136403884c90bf 0x562435c15703cd) (w 0x5661f883f702c2 0x1062439c11b0ba9 0x3fa2b3c41f0ace 0x99c1fb4881810a))) (q (q (w 0x224e132825c9107 0xf6c1ee85310d75 0x1fa438b88248a63 0x99c1fa471784ce) (w 0xa1413d8332912f 0xcc4132884c9137 0x16c198484d866a 0x57e16d815e9143)) (q (w 0x107a452c055089d 0x16da159c41b0566 0x5e401f441f85ca 0x1876172861c915f) (w 0x44430580cd01fd 0x3fa458c1070baa 0x17fc088861b0186 0x22c41bc837b0bc6)))) (q (q (q (w 0xb941da83bb020e 0x182405885ee9163 0xe141db48c58cca 0x234e17282ca9197) (w 0x53246bc173107d 0x16243a148e38c22 0x16c1b848e7889a 0x23ae1e583f291d3)) (q (w 0x632476c1c3042d 0xb415048ef82ba 0x7a2478c371100e 0x1f7410d48f380ae) (w 0x6f447648f582e6 0xde41bd85fe91db 0x23e6066866891ef 0x23ee353833f0ba9))) (q (q (w 0x158626385610791 0xb2a47ec28d0591 0x30444048ff851a 0x240e185885a9203) (w 0x872440c0cd1101 0x24160d481e90316 0x241e1b888070541 0x34418488f1109d)) (q (w 0xc1412e48f182f2 0x1d8c2a888509213 0x3ba486c3611217 0xe14354490f8722) (w 0x7247bc8f70be2 0xf601e80450576 0x20b2488c15d0321 0x11541fd482d82f2))))) (q (q (q (q (w 0x94c12a83aa87f7 0x15ee47b857a9227 0x24561408059089d 0x97248bc4230c29) (w 0x23ba48cc2f505ee 0x2920bfc14102fe 0xa341b1491b8016 0x247e065836c923b)) (q (w 0x125c0b282850811 0x248e1bc860a9243 0x249614282790e05 0x6bc47181530acd) (w 0xf2c225845308c6 0x249e20183f28acf 0x5d43fcc4090ff1 0x6b43be49298282))) (q (q (w 0x238c0ba86009257 0x24b618584528c03 0xfca495c3cb1256 0x61447184030ace) (w 0x61649583cb1192 0x100c1f981530aed 0x159e49583cb11c6 0x1b842f288a30a79)) (q (w 0x15c026860d01de 0x654304825f096a 0x159c0c081770c0a 0xa6c15882b50c16) (w 0x97415981850512 0x118c23082670c22 0x9941e584531256 0xf2c0ad861b0616)))) (q (q (q (w 0x56a0bbc92b0962 0x78c3be418588c6 0x71c233887f00aa 0x6140ad84690382) (w 0x58430083cb0c22 0x5dc38183cb07ee 0x95423081ba82b7 0x21fc200825c830b)) (q (w 0x112c471842b030a 0x584308805b034e 0x106c0bb870307ee 0x6161e5815b0566) (w 0x10ae471842b08d9 0x10ac0a38467085d 0x11342c4825d0802 0x56c20d82b3030a))) (q (q (w 0x5dc38183f702c2 0xb520adc6110796 0xac16a4177853a 0x23cc153418585e6) (w 0xa3436a442b8106 0x159e1e6845288cf 0x79c2bbc05303c1 0x1c0e141800c8c03)) (q (w 0x184c451c15b0c2d 0x24ae238846f11e7 0xd720b0c1610321 0x68c10c435d8212) (w 0xdcc1b6857a925f 0x9f613e800c9263 0x15f239cc7390b59 0xd243de457d82f2))))))) (q (q (q (q (q (q (w 0x21fe282887e8f7b 0x93a29fc24b0a7d 0x6bc48a424f87b2 0x169e11485a6922b) (w 0x9231dc11b0c75 0x532012c4bf09a6 0x1d641db416182c2 0x134e1468594897f)) (q (w 0x24ce2a987790f71 0x7a249ac0c1054d 0x22e249bc083035a 0x200420448b985ca) (w 0x2264153440987e6 0x5ec20d49398106 0xff61fe83fe9277 0x10ba39dc0270e75))) (q (q (w 0x53249ec41b0566 0x20c44c493f8d8a 0x250604187871133 0x78a020c02b0081) (w 0x6ac47349438102 0x251e1cd87f0928b 0x5324a4c3db0299 0xc6c235494b833a)) (q (w 0x17f41bf86a68637 0x1f6402d821888d7 0x23a410c494d81a6 0x1e1432d48e981a6) (w 0x20fa4a7c4210846 0x24cc428495182f2 0x254e03884c49267 0x1ee24aac0cb06dd)))) (q (q (q (w 0x8d44a54957845a 0x1fb24a5c21d0436 0x1fb6198833504f2 0x7824acc0510439) (w 0xfec25041e182ae 0x56c30a43fb86c2 0x224435495b8c2e 0x257e119821892bb)) (q (w 0x1ccc4b0c0b10be1 0xa3434d496381f2 0x2f44b049658d16 0x259e146880c92c3) (w 0x1b2a4b4c16b0319 0x2f42f2496b88f2 0x2cc2f5496d816e 0x25c6356814c92df))) (q (q (w 0xdb24b9c6bb0299 0x25d618388070fda 0x9ee13d82850db9 0xc8c4bbc053089d) (w 0x201c4ba827b04ba 0x131a13dc30706da 0x123c37d42218442 0xc7c3a14979928a)) (q (w 0x7bc087824492f7 0x6b445281e292fb 0x229602988a492ff 0x3614180390019) (w 0x2212141c1ab089d 0xae41b1488580b6 0x149e1c085269303 0x260e1c183810a51))))) (q (q (q (q (w 0x149a423c33b108d 0x116c2b045278706 0x31c497445788ae 0x10d413983ba88b7) (w 0x12241da42e985d2 0x15de2bb886a8913 0x1d2c0ab840902ca 0x261618687d8925f)) (q (w 0xee2080c0270201 0x1de43ac84a30866 0x10ce12285150a36 0x261e262852f04c1) (w 0x9c42d18487097d 0x120439642718942 0x12e2138c2710906 0x54c49344818172))) (q (q (w 0x1cb616d87ee897f 0x1ee23f7c75910a1 0xa343e787af0b36 0x1de43cb83fa924f) (w 0x262600f819087f7 0x12e24c5c0750971 0xde4447498d8046 0xc5429f498f817a)) (q (w 0x1e6e3cd85129323 0x264e12281cf0419 0x26561bc80bd07f5 0x2652473c8e703c5) (w 0xd024cac0bd0ee2 0x82a1a0c2510a86 0x1bc37c454389a2 0x15de0ab8576932f)))) (q (q (q (w 0x6b417e499983d6 0x26760ba818c9337 0x66a4cfc1510c01 0x8d43ab419b89fe) (w 0x157410e44ff8462 0x5cc01f455d8432 0x268e0c8803e9343 0x66a0a7c01f029e)) (q (w 0x63c01f419b8272 0x269e1bc85b8934b 0xfd24d4c3790941 0x15fc2e649ab8806) (w 0x5440c8457f8f92 0x26be28286c0935b 0x21124d8c6c10299 0x209a1d4c8510752))) (q (q (w 0x269c2e249b3851a 0x248e491861a934f 0x17ba4dac4e91081 0x17f24dbc689016e) (w 0x66a4dcc5e908e6 0x5c07649bb8456 0x26fe05e864a937b 0x26f24e0c01901d1)) (q (w 0x8e4075423b8476 0x11bc34a423980d2 0x135e26b8076937b 0x138428485131325) (w 0x4642d5499389c6 0x11e423b88f29387 0xd8c290836091e7 0x27161bc86ce8a43)))))) (q (q (q (q (q (w 0x271e11a823111c5 0x3a24e4c4230d25 0x1ac05549cb8dce 0x18642388612939b) (w 0x274608c85ee939f 0x274e11e818701d1 0x12724eac37b1035 0x11dc30149d78ece)) (q (w 0x19624edc61713b3 0x19724eec47708ea 0x15324b5c9dd12d6 0x1d7c42049b5936a) (w 0x11cc32849df86f6 0x11cc36d49e18d4e 0x26d42cc49e38cc2 0x279623a86c8936b))) (q (q (w 0x19d24f3c8f30c05 0x17224f4c64b08e6 0x176a4f5c1130236 0x171a4f6c5cd08f2) (w 0x17924f7c111021a 0x27be4f785c9022e 0x27c62e9833f0d2d 0x27c24f9c69f0299)) (q (w 0x27c61db83b905ca 0x27d634c89c90945 0xd624fbc05106e1 0x11c436549f984ae) (w 0x11d436b46cb88de 0x170423785c293f7 0x1bcc212872093fb 0x1c861f182670a62)))) (q (q (q (w 0x1b3242bc25f10ad 0xfc2366c6cb13f6 0x26f434b49fb87ba 0x1a4423a8694937b) (w 0x2806133833293ff 0xcc419a827906b1 0x281613387289407 0x29a44ac2651129)) (q (w 0x281e0408943009a 0x282640e86f90be1 0x1aea505c5f50299 0x11c43534a0d88e2) (w 0x11c43694a0f8d42 0x9ee1ee827a9423 0xff222dc23108b5 0x4dc0b743d587aa))) (q (q (w 0x4ee09d845682df 0x65a14ac3d70529 0xf6409d41398272 0x65e08689de8277) (w 0xff60f1805b10b5 0x1aca22bc4230d61 0x20724efc6b508de 0x62449e4a138212)) (q (w 0x17dc05b86a0927b 0x285e23886ce942b 0x63a084c1090be5 0x2c41064a1982ea) (w 0x25ec2284a1b8452 0xb040d6833507de 0x1146044830b0856 0x24e2202c40504b9))))) (q (q (q (q (w 0xcdc453445188a2 0x24e62748996914f 0x24724cbc57310fd 0x2dc1bd88510eca) (w 0x287e05b891c943b 0x89a510c1a9044d 0xc7c5014a23835a 0xb040d68087089e)) (q (w 0x21c3c14a258616 0x289e08d85ce8f07 0x13d2514c3af096d 0x9c4184a2b8246) (w 0xde421389a89063 0x28be02d81e8945b 0x4d2518c2e511f9 0x4a40514a33804e))) (q (q (w 0x22c5014a3580c2 0x136417f8077061e 0xc26280010a82 0xbec27486f90e66) (w 0xebc1db882b0ab6 0x27402e430f817a 0xc2c1608a23144a 0xebc04386cb035a)) (q (w 0x28de09480e6944b 0x28e60bc81a90439 0x114c223840b0799 0x14402c885b0d96) (w 0x1b2e5128a2900ae 0x289608c81130bc9 0xdb2514c1130c11 0x44c3094a3b872e)))) (q (q (q (w 0x28fe11b87b6947b 0x191a520c2230c75 0x2741034a438d96 0x7a402e8151038a) (w 0x6b41858a230582 0x71652186cd010e 0xf342058447096d 0xebc42d86cd08a6)) (q (w 0x71402c805100ae 0x290e1128270838b 0x24e42ad4a4586f2 0x2172187c3b7061e) (w 0x290c367485d80b6 0x1a8249cc73108e2 0x24e62388939138a 0x271602b805908a5))) (q (q (w 0xe8a521c11b0b51 0x44c3084a478ae6 0x142411289949493 0x293604389749497) (w 0x142c12287150419 0xc0c3f0450b8a36 0x24b2175c2eb0ede 0x24243f04715835a)) (q (w 0xc9c1b547e18fca 0x217e043885e9213 0x1f62379c9fb0de5 0x286c33247d98612) (w 0x1fc2496c6090bde 0xf4439049fb852e 0x293e03788249437 0xd2c1a486c504b9)))))))) (q (q (q (q (q (q (q (w 0xb4c14e83d094a3 0x167c44847218e42 0x16aa529c57310fe 0x2142b24a55822a) (w 0x296644986dc94af 0x19da52dc4230821 0x29762f5867112ae 0x832151c2a305b1)) (q (w 0x29542d44a5f815a 0x1a6448e86a894ab 0x1ee43514a618daa 0x29960f785a894c7) (w 0x1e5c530836114c5 0xf643eb4a678ef2 0x128418982ff0372 0x179421184d28627))) (q (q (w 0x134e30586090c2a 0xd823ebc10b0b55 0x11c43484a69817a 0x151c5344a6b8d2e) (w 0x11c435045478df2 0x29be11287b894db 0x224538c2690665 0x28a6514868a94e7)) (q (w 0x175a53ac1130d61 0x74c27e4a77821e 0x91437c820d0366 0x169428e84e9099a) (w 0x1a2405e822513ea 0x1ee253cc6090d1a 0x89443c87678ece 0x1a6c35889650c1a)))) (q (q (q (w 0x1bc2a5850a94f7 0x29fe089860a94fb 0x1f1a53aca750c29 0x151448e47618ec2) (w 0x1d9e3b3891c8a8b 0x27b2540c10f0b8d 0x41c4804a838236 0x154c3bc8a6e950b)) (q (w 0x298a543c3b714df 0x22ec2d14a89844a 0x2a2e54482e51177 0x29e634c8a2914f1) (w 0x18a453482250625 0x1d8c3bc8a870c2a 0x156c2a885530a3a 0x22ec3dc4a8d876e))) (q (q (w 0x2a3453a822505ca 0x1b4a1d7c3af1516 0x15cc1d547238e46 0x22ee43183cb057a) (w 0x29d64be80730de1 0xe8a3b8c77107f5 0x16ea546c25304aa 0x11e43674a439486)) (q (w 0x1a2c1388696951f 0x184c23c86029523 0x1f1c26685429527 0xaf45234a958a3a) (w 0x1dc2523c8630796 0x1dc628985150a0e 0x1e244b38a7d1239 0x29a253ec0bd0d62))))) (q (q (q (q (w 0x265a15cc0bd0572 0x11e43284997878e 0x2a6611289f4952f 0x193c22881270b6d) (w 0x2a6e304869708e6 0x2a762d884730b85 0x101254fc3bf08a1 0xe6c44944058a0a)) (q (w 0x26e4282832f0732 0x108c43e859505f6 0xdcc1128723051a 0x2a8654d8a9f1127) (w 0x89443e82fb0809 0x134c30a83990736 0x134e1b98a9b1542 0x13f419181b108d9))) (q (q (w 0x29a40ca82fb089e 0x166c2668763041a 0x2a6411284730b4a 0x10dc1b9868d0d2e) (w 0xb0444944fd817a 0x21fa269c4d309fa 0x134c1e685730616 0x1bc0ab81e489a7)) (q (w 0x20740ca803f03d6 0x17c4106810b1026 0x1f1a0f2c22512c2 0x2042ea810f03ea) (w 0x79438f82650666 0x11c43508a9f0c16 0x147427484cd13c2 0x1a7c54486a70b4a)))) (q (q (q (w 0x193a0f2c37309a6 0x2a44239810708a2 0x10dc53c869714d6 0x97c47e44d3844a) (w 0xbec2cd832f0f22 0x13f6172887d0f72 0x16ea449c7890e46 0x41c08f85c3148a)) (q (w 0xdcc4498a7308a2 0xb944304451844a 0x218630a86190846 0x44c449c55310a1) (w 0xebc4308a459496 0x10dc269845114f6 0x11461b98a8d074e 0x1684264848501e9))) (q (q (w 0x2a2435386a31516 0x794228869b0d12 0xa2440a41e586e6 0xc2c0ee445185f6) (w 0x12160f289131176 0x1014417842108a1 0x1bb2210c37310c6 0xe641cd84210582)) (q (w 0x108611281e5090a 0x1abc49c8a571479 0x1862228c20908e2 0x1a5c3768a73148a) (w 0x2a3452384510d6a 0x10860f283730842 0x2004228c157007d 0x278423886a114a6)))))) (q (q (q (q (q (w 0x1084353869f0e7a 0x108625a81e583ca 0x21442a9831314cd 0x44c3b888510e9a) (w 0x10dc3148615017a 0x3d412f82be8627 0x1ebc26488fd081a 0xb942cd85a10f22)) (q (w 0xafe14687b90846 0x295c53d8a790626 0xdcc2108a47044a 0x11e43274485886e) (w 0x11e432d44d38d22 0x275c48e45a18d92 0x38c021473d8846 0xb6c2e98129014e))) (q (q (w 0x7c037808d0b6e 0x1be41db83b903d6 0x138c2a987c70e6a 0x89405e8a4b0ee2) (w 0xdcc34586091452 0x29ec27e83128e9b 0x13f60ff89428627 0x27ac4288a950ab5)) (q (w 0x183c30688f309fa 0x5ac22482b913ce 0xaf4158841d0832 0x77417d83190746) (w 0x79421b83730626 0x295c3a68a8d090a 0x7961128421074e 0x138c15cc5091329)))) (q (q (q (w 0x214452b8a7e8627 0x291c54485a30eb2 0x1a241b984210d36 0x5ac20e441983ca) (w 0x1f1c5448543083b 0x11e428e84cd0ef2 0x1a741dc855b0aa6 0x1fc5384485844a)) (q (w 0xaf42428a7f10e6 0x77418c859f0746 0x1a8434f843706e6 0x1a6c1728a8d0832) (w 0x7960f286890842 0x79416084b513c5 0x44c0ec88788833 0x76452b861a83b3))) (q (q (w 0x291c17286d5051a 0x1a641b984190d6e 0x1982210c1e50d52 0x12163678a7308f2) (w 0xbec242842d0c35 0x2a3435b81dd05ca 0x1a6435483730832 0xef40f2c42103ca)) (q (w 0x10863bc8a888833 0x1b12216c10b1501 0xebc53d4485941a 0x167e20c84b6875f) (w 0x109a307ca8b0d35 0x1a2c2e98a990236 0x47c013858e884f 0x163e2dd86b10ece))))) (q (q (q (q (w 0x156c28e81ef11a1 0xafc2ee82e5076a 0x12544ae84f90b1e 0xebc3078225007e) (w 0x291c2cf8353084e 0xe9c19b843706e6 0x212a3a6c41903ca 0x20563048a291496)) (q (w 0x163e112858f007d 0x1682425c7151505 0xdcc4258a870e2a 0x163c1e68353066e) (w 0xd4c3a68427074e 0x79419b84190b3e 0xdcc213860f06e6 0x167c1a98419066e))) (q (q (w 0x2054344442783ca 0x22cc30a458f8d16 0x109c1d7858e8c1f 0x106419b843706e6) (w 0x25fc27c43af83ca 0x1abc24a848d08f2 0x163e013872e884f 0x41c5218815807e)) (q (w 0x82c0e785429097 0x147426687c7083a 0xedc36f855b07b2 0xdcc425841d844a) (w 0x25fa425c353066e 0x109a430c495091a 0x167c1d784371096 0xe8c15e82b10e9a)))) (q (q (q (w 0x109e0f2831d0832 0x194c3e381eb1445 0x2f40878a750ee2 0x1a6c30685d7044a) (w 0x10723a6c35306e6 0xdcc19b82b1057a 0xebc213874d13d6 0xe8c21b859f06a6)) (q (w 0xebe0f2831d0832 0x1f3a20ec2e50d11 0x2a5c3504427851a 0x44c41488788e9b) (w 0x24418a82fe8ee3 0x1984037854103de 0x1439f8335098a 0x205c370801f04be))) (q (q (w 0x2f41af861b05f6 0x298414680ad017e 0x1a1c31784370daa 0x156c26e86a90d32) (w 0xedc2a887630f22 0xcdc1a985e30236 0x2184330431586e6 0xc5452386cf08f2)) (q (w 0x10640f286b70b3e 0x11c42fe41e5875e 0x142c3d18223062b 0x152c1d7c6ed0412) (w 0x12cc0f2441986c2 0x1a242a3860889bb 0x152c03783ae8b3f 0x1b221d7c3610a8e))))))) (q (q (q (q (q (q (w 0x287c39146c99422 0x20a63b189e11372 0x212e3c481191371 0x26e43918a1d0f11) (w 0xfae1f5885090e7 0x21e63918789051a 0x29f2459c2c10ee5 0x23ce2f9860d0446)) (q (w 0x17e43698a410bb9 0x27c42a88763123a 0xcc417d890c9273 0x21cc47989390102) (w 0x42c306487392da 0x22ca479ca250be6 0x2782439c8f310e6 0x223c3ac806f0a16))) (q (q (w 0x88c4b082e510a2 0x1a242f8869b0c16 0x13741b988f310e6 0x1c2c198487394ae) (w 0x22fc44a89668e17 0x1ab434586b10c1a 0x225445f48b386e6 0x167e1b9868f0b3e)) (q (w 0x167c4858a690c1d 0xe7c20282fb1166 0xe7e1b981e50742 0x1b8c23886e10d5d) (w 0x1524199853904be 0xa344b3891d00de 0x29ac4e786c9017a 0x175a1cfc373073e)))) (q (q (q (w 0x22fc08782650b2e 0x167e35687890c1a 0xccc04081130ef9 0x29244f588bf04ca) (w 0x44c37f459f8b3e 0xe7c2cf860f939e 0x21cc52b84dd03ca 0xe7c16089e0873f)) (q (w 0x1724040850a873f 0x88c48e863b0a96 0x179430c86150efa 0x1f405244dd92da) (w 0x273a31dc0610b3f 0x1e7401f46e38226 0x2256255886290e7 0xbec199806f0a8d))) (q (q (w 0x151e0ad840504ca 0x106405b83151429 0x1bb4044833105f6 0xe7c0f28373112a) (w 0x15c42a3825c862b 0x218c1e583df057a 0x264220cc1e506e6 0xd841b180d90516)) (q (w 0x144c28a876309be 0x1e8c2ed81f5048a 0x82423886b90bee 0x137c4c880d88a8f) (w 0x282440684e30516 0xebc17d833100de 0x151c36185fd0446 0x774040826b086e))))) (q (q (q (q (w 0x29ac1d782fb0662 0x25b420c86ed139e 0x3661cf8373062a 0x1ad41cf88950e39) (w 0x36606c81e5073a 0xf2c15e85710749 0x12cc34d431590c6 0x216206cc1e501b2)) (q (w 0x22540f243af84a6 0x137e0e286ec8833 0x36606c839f0832 0x79444a84b30dfd) (w 0x295c3714419873e 0xe7c06c8419112a 0x11e432940d983ca 0x10660c6803e873f))) (q (q (w 0x3660f284b101b1 0x1dcc1db88290aa1 0x55c4b445479096 0x88c01f86af1302) (w 0x1e242388965016e 0xdcc35a86b10be6 0x142a371c0d9077a 0x274411183b70eb2)) (q (w 0x216a3d1c9b70bde 0x10aa414c6c9116a 0x20a44358157013e 0x107c1da85510ec6) (w 0x27e04083371062 0x24740108629061d 0x92c274876312c6 0x20ac26e855b0aa2)))) (q (q (q (w 0x27c479896d076e 0x2043d181cd086e 0x1b8c01f83370a8e 0xc741d7835906e6) (w 0x1bfa04fc0d9077a 0xef404f831509be 0x1b2a04fc0d903ca 0x7c4328808110d6)) (q (w 0xfc28e824503d6 0x46411183b70ab6 0x27c353869b0be2 0xdcc1de83af06b2) (w 0x27e06c831d066e 0x1e2423888730d5d 0x22fc14282790d6a 0x27c1ce80d90d5a))) (q (q (w 0x4dc209430f83ca 0x2fc29184bd0792 0x247412380050a5a 0x1d8c3d786e1116e) (w 0x205c1da85510f22 0x1dcc1f1828d05ca 0x71205fc6ed0e46 0x9e405f803f0f3a)) (q (w 0xdcc1ac826b050a 0x2fe18e8337086e 0x141424283270de5 0x36405f870507b6) (w 0x79404f83a1073a 0x249426f40bf861e 0x1212135c31d06b2 0x9ac38283df10c6)))))) (q (q (q (q (w 0xe7406c830f017e 0x2fe0f2809f0742 0x1a8401f879d13c1 0x22fc142827908e2) (w 0x27c05f869f0d4e 0x112a04fc0d903ca 0xf342d084d3116a 0x27c25881e4817f)) (q (w 0x21fc1e38426813f 0x166c17d80d98f5e 0x17ac1168a5d10fa 0x79633286710cee) (w 0x278c39189571371 0x15fc12285150ef2 0x172408a85e484d7 0x8b44f1430f885a))) (q (q (w 0xdcc13583df9372 0x9ae1d383bd0582 0xefc1358881061d 0xdcc04f81e5074e) (w 0xefe1df83a684d7 0x1dcc4f187670e45 0x10ac05989b88857 0x2ce1b983df0efa)) (q (w 0x7a419983ef11cd 0xd3405981ab0102 0x281a059c3a7100a 0x2cc1e686ed128a) (w 0x794135834d077e 0x2ce1b983a7013e 0xc6419189770fd9 0x2ce059825b04ae)))) (q (q (q (w 0x1cc20f2c3190ded 0x96e05988bb013e 0x96c135c78502f9 0x7941d582bd0562) (w 0x244c1d380b31176 0x96e08585fe8167 0x5f4122899913c1 0x169428e83a71226)) (q (w 0x1aa42f8822d14c6 0x13d42ea417d86e6 0xf7e08581150c16 0xefc1ef817d14d9) (w 0x17c4353809f0cce 0xac4135417d8166 0x22ec0f283ab057a 0x27c059866702fa))) (q (q (w 0x1982059c3a71226 0x12d4059417d951e 0x5cc0a640b3874e 0x79610d8219034a) (w 0x55c135c08703d1 0x31c23f43a78356 0xe7e1cf86ae8757 0x166c213813b0939)) (w 0xd7c2a487630fb6 0x9dc423051a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(3,127242025229758921382625287),(6,114910240563337),(9,827043686533867342118183862342),(18,2877989331766800891910),(30,6346400623068103950472),(31,174),(32,7674777876003038527624),(47,1630397080600928354),(50,7859258829188887683222),(61,102816686727321),(71,1026942225639629000),(73,75264229494205337832972438),(79,1094496220117319739),(84,12765561280206010277917),(89,9298253509369731334300),(95,7018317911053526886016294358581339),(108,68626507063708111711061391167881699407),(122,13577366647034503503951),(128,788217906391629969),(132,8264843959342521901081),(142,87421711761561),(146,123705729687694),(156,30225580726326077035724806),(157,309521583775451060776794210383),(159,1094495120471507146),(167,319503),(172,1040455772025569454),(173,1094503917570736158),(175,113808983597131),(176,8597209658031483486350),(183,450391852064268298),(184,163834346430474),(187,1058466322915647630),(190,138553901629564),(191,1053944579802652841),(194,1013423729169260689),(203,3579078221848289452046),(204,7674768860558251925646),(205,34456821090472030252384262),(219,1121529911972421813),(220,14020966716625668972576),(221,74962366992199753001402566),(226,136354878382177),(236,29319845736435871566487583),(238,1035946675645563080),(240,1040432681274720431),(242,73450656103665879947215002),(251,9150125523854927757336),(272,1842027227270045730),(275,12349530290),(284,76472675473257231524511897),(285,76472675437228434505547921),(295,297140974714950986839901093940),(296,14499591248083033849922),(301,1134992876326101023),(304,1468229558448218118),(309,12282380454),(312,4612231007314788188192),(317,133606300934298),(318,109412682432649),(319,819742553087795254),(320,133603280773274),(321,1099011913835569335),(323,14497235127),(327,30226724537062932370325538),(328,1139539913509396685),(329,7343049349592778218679346689310730),(330,37480722275694266527842370),(337,8634058125027982229646),(339,100616052662426),(341,1504253408134668358),(342,133605428519128),(345,129207784546474),(348,1032515439619671655611281924127),(351,571966081029748775686446374972),(352,16309223607),(361,127007553347786),(367,1657393389329047629),(371,1094495120471482569),(372,13578388964699202461728),(373,8966144564246968131734),(376,819743653539061814),(382,133605831172274),(383,185825116192851),(384,136353335009462),(391,86871888822305),(393,710651029405472784137509625887),(394,5132051339615880619121600573849756),(395,1094503917571219669),(397,1135041812513841332),(402,1711489362825216060),(416,297135835857880420980431011864),(427,1026944424662892697),(430,10551785325185745502233),(435,1842040973782655010),(456,1026942225773822109),(463,126458871070816),(467,1094501715594895535),(468,3984965147614998290464),(469,1094478076094898333),(471,1008927827197239452),(472,14765744330),(473,127008090169494),(484,194621209362531),(486,15705358563),(487,16242229475),(488,16242262243),(489,136355885326525),(490,4427691511731091570722),(496,927841585306673206),(498,124829560305550052312080458),(501,65285573341921473886502944),(509,1032515441575152628765896966170),(510,1035941176342405270),(511,1621361843598311496),(514,8966158070098249269452),(515,128108541313192),(516,1117019716348870822),(524,1392806),(526,981897974974726225),(527,113259362132049),(528,126039150752905031951532091),(530,15503917257),(531,13356005718149586182223),(535,138554371571884),(537,4612122918172804710432),(547,9335146991469098057834),(552,15503646887),(555,1053965466496508000),(557,12550840477),(558,13724918087124272185396),(562,123708346933398),(563,9298212923638247186507),(565,9150566931049000927325),(566,1135043461982617780),(573,1751966233396035638),(575,1094478076094898330),(576,117570471193471488694116358),(580,7708187196958688130282974519984208),(598,11585118278274758623261),(599,6715403060186577027126),(604,1751936541212622854),(605,1860046026913366058),(606,1769950939722104838),(607,1121523315976298665),(608,213311967100962),(609,1823994135250550790),(610,1842008533760032774),(611,224856839192610),(612,3481969),(613,2842939),(614,3547451),(615,1288108110657085466),(616,513465336927273011),(617,126457663111246),(618,716158662750642318),(619,1765440742353985542),(621,3449113),(624,3383583),(628,3547423),(629,136904701452438),(630,1801505829297111094),(631,1765477032278147126),(632,1837534626316075062),(633,222108060123170),(634,102815075917977),(635,136905506963669),(636,12215115830),(638,136901480038553),(639,6973711533059362496566),(640,3383607),(641,3547447),(642,16309330130),(643,3383611),(644,3416379),(645,129361814882669232803545114),(646,3121467),(647,3350845),(648,37783211994004011390222362),(654,3547457),(655,3187015),(656,57491443542417847953778846112267059206),(658,14647165200672710262850),(659,122408351372412926619615298),(660,15052993570294320398402),(661,3219787),(664,15369625702),(666,8966153550553756844182),(668,3481935),(669,3514703),(671,4206308054953573843016),(673,777460802746696892727100358698),(674,11843291631065303212058),(677,3514715),(679,1441184320109936669),(683,986402131606118542),(684,1878069771875614780),(686,9298001285247925452954),(688,4206317070949995151394),(690,16309223574),(691,1094503367748239538),(692,3416427),(693,32342381650910976496230442),(696,139104530219221),(697,133605831188693),(699,127005942538415),(701,1135030266030686301),(702,1103511113872875695),(703,136351656902713),(705,15503917263),(706,133605361270971),(707,8634116677870720508108),(708,133605831123122),(709,1508723469435748366),(710,23879015370781403396653070),(711,96218006151313),(712,1292583126337929242),(713,3449209),(714,4612172457219889520669),(715,118760544854169),(716,104576695564619044209549341),(718,133603213525146),(719,972865490711117960),(720,128658296979562),(723,4612203982417885093917),(727,63474139989883294159470606),(735,1026937277300465809),(755,1058448728716075162),(768,12349530278),(775,1117019166458757153),(782,3984965147614729855008),(793,133605428519069),(795,136901412487222),(797,972865490979594376),(798,1094503917571096746),(799,123707272953910),(800,15503843483),(801,10671571086),(804,123615100291544634567647238),(868,136355147202666),(870,16644980966),(878,133605361385670),(879,37783211944482009621430304),(880,1504255607157899334),(882,126457729900646),(883,125359158403281),(884,103366643630231),(885,113811198918801),(886,16644882614),(887,2629919),(888,1445673074652561430),(889,1117019716349272262),(890,14497235097),(892,10551947470165694996502),(893,1099011914909311159),(894,932357836364963985),(895,136354878718048),(896,8264979067335235330075),(897,114910240571529),(898,125358889861273),(899,1585320401054597151),(900,8486484160886587252763),(901,133605831147730),(902,1058466873409683663),(903,1292586425275514912),(904,16644882583),(905,16980426934),(906,16309305527),(907,1040456872140914830),(908,37782916796576828322414617),(909,122407096840658888262115334),(910,126458870571104),(911,1026944424931295389),(912,9150675058678052815055),(913,136355146809450),(914,133605428519114),(915,1585386372356243487),(916,8412692695292820635790),(917,8966158066798841749654),(918,932356185285451857),(919,10738720910),(920,136354878406714),(921,10551947470165694996494),(922,10551974509357457203214),(923,1441184319908610073),(924,123155906691105),(925,1013406134097330321),(926,37783211989518006096617498),(927,100615985512590),(928,133605831123094),(929,1135043461982617785),(930,1058459725644292241),(931,1026942225169916054),(932,2629947),(933,1044962122311065775),(934,126458468417626),(935,1139513522008596634),(936,87971601784974),(937,8412701696994047139994),(938,102816485294234),(939,819754099772031030),(940,3514721),(941,2892097),(942,1445708812874547232),(943,1292586425543950368),(944,1715940181464776736),(945,3383643),(946,2892123),(947,37782879880570134352855066),(948,113811668459574),(949,990912328437964954),(950,127005875364010),(951,1026944424327389391),(952,29319845736440269612998687),(953,136353267761230),(954,1040432131183337622),(955,1139536064883155144),(956,3416445),(957,14315123807345938333762),(958,136351656951838),(959,133606032556210),(960,16309330098),(961,14698610871),(962,1062978718233223343),(963,932341340804694166),(964,136354475720800),(965,1094504467595583658),(966,14698152095),(967,127005875363982),(968,3383631),(969,2892111),(970,29319698112943135964528654),(971,3416411),(972,1094503917571162290),(973,1445734097615052826),(974,1044962120432017583),(975,1040432130981970062),(976,138548934582331),(978,1089973374874959933),(979,1058449279075868826),(980,14497259670),(981,1745049),(982,129206173802669),(983,3383659),(984,2974017),(985,136351858475181),(986,932341340737495070),(987,103366643867802),(988,1711436585058926652),(989,124807925784691),(990,1026944424931451097),(991,102816753819802),(992,102816082665614),(993,2213875032012842336282),(994,1094477526070509718),(995,1441220604195176480),(996,136349642858551),(997,1445688469694529562),(998,1044962122311000233),(999,1630371791766306890),(1000,1711498158918238268),(1001,1008902534469902432),(1002,129205167054990),(1003,85771570913311),(1004,14765744315),(1005,3481963),(1006,103915594293390),(1007,13892837519),(1008,1026944423991804054),(1009,118761148981398),(1010,123708951306390),(1011,133605361270938),(1012,127007486197902),(1013,8634058125027915120782),(1014,1026942225169875094),(1015,1932097572630552608),(1016,125359426838732),(1017,133603012305055),(1018,1589821252104241226),(1019,1026944424931451080),(1020,74961924229792541808378024),(1021,1035928531555958934),(1022,1094477526070542490),(1023,133605361385622),(1024,127008761258150),(1025,120960977617053),(1027,120410617782426),(1028,1094498968359362743),(1029,29319845736440270149992480),(1030,27808651491856696322809878),(1031,1099011915513651410),(1032,3579064710502537543712),(1033,1441220603993653277),(1034,10738720913),(1036,109412682498185),(1037,104576031414278396255133725),(1038,10551803340134145040406),(1039,87421711687822),(1040,8412665670396320243912),(1041,62871522074282909435568268),(1042,127007687565462),(1043,12765709902292852490266),(1046,8670987648019868377263),(1047,9298253517067185127626),(1048,788217356233130129),(1049,986376289995956366),(1050,1121529913046163637),(1051,127005338452137),(1052,1589814654229102662),(1053,29319698112943136233275424),(1054,1135043461982617789),(1055,12617998506),(1056,10551947455322220896270),(1057,29319698112917294823981078),(1058,1657384043480358991),(1059,12987052816778052313120),(1060,1585320401054588960),(1061,1117015865105285153),(1062,8523422703179470684310),(1063,14698143886),(1064,1585320401323024416),(1065,4612208486017445355549),(1066,1135011021960085660),(1067,10067009607),(1069,126457931743382),(1070,14161477815),(1071,126458535723191),(1072,136905506889911),(1074,136905641050262),(1075,1121529911972348054),(1076,1121529911972372658),(1077,1040432681274695830),(1078,14094483639),(1079,1414199006430838810),(1080,1058469622188753101),(1081,127558852591799),(1082,1094477526137757862),(1083,205065629892642),(1084,5030617005351815534672363242774560),(1085,74961665912330613857763511),(1086,37782879880570134554337340),(1087,9298276039463033012434),(1088,12550668447),(1089,127008761307302),(1090,1769651),(1091,8707921672962785788108),(1092,102816619479190),(1093,127008090243279),(1094,133605831123154),(1095,29319845686869884500394006),(1096,1135036313882042570),(1097,1873550777474736160),(1098,76473524266718039000170702),(1099,127558852665510),(1100,101167351980187),(1101,15638012054),(1102,1878069771875745852),(1103,1657393389530579024),(1104,14496981142),(1105,1058472916629209118),(1106,16376553623),(1107,10067058771),(1108,12765709898993713274909),(1109,990895282853224588),(1110,12349530267),(1111,15772115115),(1112,7140032168158544756798452247756879),(1116,32342344752917579980914720),(1118,118761349963929),(1119,1139536064882999453),(1120,623996742166823858302160109778),(1121,3911160132179350274058),(1122,7600896314770914394139),(1123,2744641),(1124,1094504467595583690),(1125,12987070831177165439005),(1126,55497337877413208415240027529328263234),(1127,777500098112323837167787278395),(1128,1441205211099496473),(1129,1504255607157899278),(1130,14496194631),(1131,103366643802285),(1132,14497136791),(1133,1769670),(1134,1558361475721682970),(1135,13355969693751284949066),(1136,136904701657289),(1137,810742502202261534),(1138,136904500256972),(1140,120410080772283),(1141,1094503917638443174),(1142,102816753819818),(1143,101716571013289),(1144,986391134476787871),(1145,123155906789409),(1146,842269349196808334),(1147,1135026963334570077),(1148,1008893738108059706),(1149,9150566928848098377817),(1150,12322906976431257542726),(1151,12322906976431257542670),(1152,10738720925),(1153,133606099501206),(1154,6899906538516784529551),(1155,1053962723422486682),(1156,990912329109029063),(1157,1562802403186171936),(1158,29319845736436971413438490),(1159,564566853982301698837080866956),(1160,101716571005070),(1162,134156727582907),(1163,1053929182612791326),(1164,1026944424327389329),(1165,65289410570967669760229521),(1166,12765628834750780792858),(1167,990912328639144093),(1168,15638143161),(1169,9298140884736309698590),(1170,1094503917571219657),(1171,37782879907592282678353980),(1172,614089292400864661346956189867),(1173,129203220455454),(1174,777488611213829415970521333810),(1175,1117019716348993711),(1176,9298167934925336166493),(1177,37782879903088682245521440),(1178,100616052662429),(1179,133602945056927),(1181,8707921672960638042284),(1182,9298226495469085237418),(1183,1116991675178483832),(1184,932346290217803935),(1187,1026944424931434653),(1188,124806650757288),(1189,68915671624569631903293594),(1190,120960977436859),(1191,61057653792573688533327926),(1192,129205234262191),(1193,123615100178952994213257226),(1194,990912328102273181),(1195,1711436585058926621),(1196,102816283967639),(1197,1040418382992457758),(1198,1040432681274695839),(1199,1139513522210095258),(1202,8265123242997524987979),(1204,11745411115),(1205,16242229430),(1207,6862891406993494630427),(1208,1008905284121591904),(1209,1035926881885814886),(1210,1094500068474699926),(1211,134156727763095),(1212,9298253512116429856951),(1213,1135043461982658745),(1214,1441184869798633497),(1215,134156727550135),(1217,123315045737123898500644930),(1218,133605428519099),(1219,30830265051111517839245318),(1220,11745411087),(1221,117570471175457090184601610),(1222,117570950840342602533953546),(1223,309514329630138465305336471574),(1225,10588701346726209126426),(1227,9298276039462697451619),(1229,133605831172279),(1230,129204361732262),(1231,101167352111273),(1232,12550774955),(1233,1360014),(1234,1392782),(1235,1135026962529263709),(1236,14020088509750865256508),(1237,1121523314097201318),(1238,100617059377294),(1239,15369650290),(1240,1089970077414260850),(1241,104576695564622343550132250),(1242,309517351944682983435171766286),(1244,136351656935452),(1245,309519466642449054852450435078),(1246,136355683876942),(1247,6863008500583537827867),(1248,66498483964537087903039633),(1249,85771571437601),(1250,16309305499),(1251,6973711525362110013470),(1252,1053955570891857998),(1253,564566249851307184059699069068),(1254,65289853400915678606860424),(1255,136354878177310),(1257,5111711970866114490478215791067284),(1258,104576031436796394391986205),(1260,100066162270238),(1261,133053122068510),(1262,15436529779),(1263,136355684024416),(1264,136354073067610),(1265,138555109589116),(1266,128658296430698),(1267,129204831371294),(1268,136351925583930),(1269,86871619936289),(1270,126456052252696),(1271,711654513232846881),(1273,981883686357368922),(1274,114857251076358489888112700),(1275,120410617757847),(1276,9150593986187239162008),(1277,8412728727938801459403),(1278,16644980880),(1279,133056343687246),(1280,127008090218646),(1281,9150593983438795243670),(1282,8523422702080093708430),(1284,86446239585456102966550550),(1285,810742502202245148),(1287,136354878668890),(1289,10551803339584254976022),(1291,138553901154425),(1292,129204361732238),(1293,1117025764200210639),(1294,32342344752912630836101149),(1296,12550865079),(1299,837753100084658209),(1300,1008919576832491553),(1301,102815008759953),(1302,37783211944481459865616416),(1303,116010759012502),(1304,12322906979730530623558),(1305,67706302984011993777897615),(1306,6789108968389319205000),(1307,56825306493165181198278796),(1308,1058448729051619482),(1309,1139531116342124698),(1310,1035914782559707169),(1311,1139513522344140954),(1313,123155504037921),(1315,623995230714383416589069009102),(1318,1094500068474937498),(1319,127007687565335),(1320,1013429227398725752),(1322,85772108693537),(1323,16309223583),(1324,73450766964291902237212876),(1325,1630371791766110250),(1327,1414215499172503602),(1329,114856586921469712085499964),(1330,83572547854391),(1332,12765561280206010277919),(1333,136354878570574),(1334,126458467917914),(1335,1589839395119923259),(1338,2213857004418918203417),(1339,1008889885857423391),(1345,1035927980054683681),(1346,10671595553),(1350,1135030266232520905),(1353,126456052301854),(1355,119858982084698),(1358,16644489360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641cd89470809 0x166c24480f4877f 0x15b43d787590aea 0x109a07ac2e50846) (w 0xefc33480f5132e 0x19dc33a813b05f6 0xdcc33686650ce2 0x1f6c21340f587c6)) (q (w 0x109438f43bf8a92 0x4ec36243df877a 0x1dcc4f183df0d7a 0xe9c1de840505f6) (w 0xe6c1cc83e306e6 0x31c140413b807e 0x3d409d84b6880b 0x214207ac09f0166))) (q (q (w 0x4ee2b687590486 0x8ac09d85610f9d 0x19dc334828d057e 0x188433286710cd6) (w 0x2ec0b7424387c6 0x91407b840f03da 0x166c28e84e90f5e 0x101410f89f50b4a)) (q (w 0x1a341e3833100de 0x5be34c89c90d26 0x8742cd816b0975 0x101410f80dd13ea) (w 0x28a4304816f0892 0x1a6434989c90c9e 0x12d41218a57078e 0x1ac20b7c373086e)))) (q (q (q (w 0x3ea207c6b7124e 0x156c212c4e91312 0xfac146861510a2 0x80c00480aa87d7) (w 0x103c1f5873913d6 0x39411a80e11292 0x1bc20283ef043e 0xdcc0db8331065e)) (q (w 0x5bc52b83c7096a 0x10dc25a82430616 0x6bc22740e586e6 0x90c18580e5091a) (w 0x3961b98437096a 0xa0c0ab848f10e9 0x12d4121830b01ca 0x26aa072c373086e))) (q (q (w 0x12fc0a6416f82a6 0xe8c12c8405046a 0x90c0728573106a 0x12d404f843706e6) (w 0x39601f80b301ea 0x278207ac4570d6d 0x6de3338639074e 0x1ebc0c683c700bd)) (q (w 0x27cc2cd8153097e 0x87c118823514c6 0x18e43518423080a 0x3943548667036e) (w 0x17e059809f06e6 0x2cc02f84050e61 0x1bec37640e5813e 0x1cc407283cd07a6))))) (q (q (q (q (w 0x192a072c09f00be 0x19bc38a81b788f2 0x12d40724243879a 0x1014070888084b3) (w 0xe7c2a888b081c3 0x112c05f83290ec6 0x167205fc337079a 0x166c3d7841102d6)) (q (w 0x115439e849d015a 0x5f41468423017e 0x28f205fc3530b42 0x23f421a83b907ce) (w 0xb9426485390aa2 0xd7c2a487630846 0xbec1cf85a1051a 0x38405f81dd02fa))) (q (q (w 0x90c12c84d3151a 0x2cc02f80e5013e 0x17c1e6871506e6 0x1a8438a8a96817f) (w 0x17e02f83cd017e 0x27c02f8a470e61 0x251c16089e8817f 0x2fc04f866d0166)) (q (w 0x91410f883e817f 0x101406e859c81c3 0x2ce02f81790166 0x37615e82b10f09) (w 0x2ce01f80b3017d 0x2fe18c831d03b9 0x39618c83230505 0x19ba121c4b50165)))) (q (q (q (w 0x291c04f81b7836e 0xfa12cc24300be 0xe8c12c80dd81ba 0x2a3402f8a47017e) (w 0x2184160405f8486 0x17e059805f017f 0x17c059c4b113d1 0x242c4ea4243813e)) (q (w 0xc6644a805e84b3 0x215a1d1c4b300bd 0xd6441d880b00fe 0xa341728337063a) (w 0x1e24391884b10f2 0xebc1b9877313c2 0x11cc35343598746 0x26e412c877c874f))) (q (q (w 0x1dcc1d387890e46 0xe8c1b9835911e6 0xd6627c860284b3 0x21442a887631036) (w 0x17a4329865b0232 0xdcc12c86510c9e 0x12cc18a42598746 0x96612c86ed00be)) (q (w 0x186218ac0dd0749 0x180a1d2c6b50226 0x10121d3c6530226 0x9641218237846e) (w 0x1e1401f424380be 0xf9e23983a484b3 0xe84255829f0f09 0x27ac53b860c8743)))))) (q (q (q (q (q (w 0x3fc519810487d7 0x5be0b7803e881f 0x90e02f84b10485 0xc7412f82fb10f5) (w 0x1d8c1f286e106be 0xdcc42885510f22 0x19a408c8665051a 0x17c2f584b3075e)) (q (w 0x27c33886670486 0x9942cb8a26875f 0xf942a881c50772 0x21cc33743e585ca) (w 0xf94142827908e2 0xebc1ce88bf0cd2 0x199433a8671051a 0x27c1b9866d0cce))) (q (q (w 0xa0a142c24300be 0x17c14284a70616 0xc6439842858486 0xc5204fc09f050a) (w 0x27c14280e50746 0xe8401f40e58486 0x17c142809f01ca 0x16b202fc05f0962)) (q (w 0x11dc36b409f8fae 0x11bc32f40e588e6 0xa16072865d0487 0x7a40f581950f85) (w 0x19ba18ac15710d6 0x2a218cc5f70452 0x1be44b740a98996 0xa5c16943a181ee)))) (q (q (q (w 0xebe01585c08747 0x281414c83d102b2 0x394360834511ca 0x160c0e6896b04ce) (w 0x17020acc1cd12d6 0x39436088e505da 0x7344b5815905a6 0x5660e6896b0b06)) (q (w 0x3ec26080af1319 0xf960e981ed01ee 0x1702215c1290b81 0x17ea216c6170246) (w 0xee41c2842b8856 0x1b64083851b0eb2 0x12d435982e50962 0x10d60ac869501ca))) (q (q (w 0x41c21a88130855 0x10ae07284b10db2 0x17ec1c2875f07c9 0x1afc21585c10252) (w 0x1b64083862b0d06 0x12d435982e50962 0x10b40ac869501ca 0x10ae418803e87cb)) (q (w 0x1f02216c07f0b82 0x1f1c1668673003e 0x156c2a8851d0f22 0xde418486a4886b) (w 0x80c0a684350772 0xb9412f86c103d6 0x56434a80e5007e 0x10d402780a6886b))))) (q (q (q (q (w 0xd4c198833307ca 0x18c053443581ca 0x3941a984350402 0xde4352420187ca) (w 0x80603e820087cb 0x80421ac4b50d65 0x12c436c420181ca 0x10d2100c0e50402)) (q (w 0x80421689db0226 0xf7a100c0e5039a 0xcf4294442d8d82 0xd9c15484578672) (w 0xb2c4be83bb10a2 0x138429c85130aa2 0xb9403980fb09ce 0xd9c15584568553))) (q (q (w 0x15444be83bb10a2 0x532155c2e50a26 0x19cc0cd87c10362 0xaac28081d70272) (w 0x1b040a7819102a6 0x1cc0f7803f12d6 0xaa40118021003e 0x1acc25886d913d6)) (q (w 0x8042ef80e5096a 0x1a5435f86830c56 0x4e60e689db02b2 0x25f43e389bb03ad) (w 0x4e429e851d0a06 0x7bc03982c7029e 0x27ac15480230042 0x12d435984b10db2)))) (q (q (q (w 0x18ac10085df01ca 0x56434a86bf0d06 0x75a09cc1cd13b6 0x1f1c115814f0336) (w 0x1cc28e850312fa 0xe0c466414f83de 0xeec4288339067a 0x4e40a7853d0ab6)) (q (w 0xb9415480210046 0x12c435986d913d6 0x1a0c35f89db096a 0x39423c81cd0c56) (w 0x8042ef81590d2a 0x30c26a85c08273 0x1f1c40986730bf6 0x4e410085df03de))) (q (q (w 0x20ca0cdc51d029f 0xde42fd86a5023e 0x66c2ad41b1870a 0x4e42e081b10772) (w 0x56434a82e5003e 0x1b6425880e48337 0x66e07284350336 0x1e34478811f0f49)) (q (w 0xfc2e08027031e 0x177c0f78139048a 0x97c46d41b18402 0x1d641dd833703af) (w 0x144c3c882cd0a36 0x66c0ac86950362 0x1acc1a588da8457 0x394166825f0456))))))) (q (q (q (q (q (q (w 0x1e440cd81590d2a 0x10d20cdc1b10a26 0x3920d8c69505ca 0x9c0a7422b896a) (w 0x21442ad803f0a3a 0x170425886d906f2 0x66c352822b0d66 0x56409c81b10d2a)) (q (w 0x46c21a414f81ca 0x8042ef80e5029e 0x53e2bb803e81cb 0x22820acc24503d6) (w 0x39432e826b010e 0x170439d86448337 0x6c6072865d0112 0x66a100c4b513f9))) (q (q (w 0x1b341a6803f02ae 0x8ae072865d096a 0x197436681570c89 0x7a2154c4b501ca) (w 0x2b403780e9009a 0x3b2155c0f901f6 0x1f1c10f8673018e 0xaac2708513048a)) (q (w 0x1fc425980190db2 0x1b04096842d078a 0x185c08782010d9a 0x8ac2ef81f50362) (w 0x12d436b80e50cba 0xd241d940ed8552 0x210403786a50fee 0x12d436686c101f6)))) (q (q (q (w 0x1b62155c1b10c2e 0x185c08788130966 0x12d436b81f50362 0xb3c1718260858f) (w 0x14bc34a82890596 0x1a94262872106de 0xaac05680af00e2 0x1e4407c80fb1082)) (q (w 0x17ec163851309c2 0xf8c315868301da 0x8ac2ef810f0d9a 0x2be25a81b10c2e) (w 0x2bc48c83430335 0xaa410086c1003e 0x2bc15489a2815f 0x3b60cf8226815f))) (q (q (w 0x14fa0cdc0870f51 0xddc1dc41b18622 0x70418d420185ba 0x8ae25881e30662) (w 0xaa607280870cb9 0x15dc15483af07f9 0x1972155c0e50cba 0x1702163c0e507fa)) (q (w 0x1acc1dd82db0082 0x243c3524041815e 0x84410580bd0f4a 0x2064020855b099a) (w 0xcd419b8353069e 0x5ac0c182c70662 0x26c4155818f0fba 0x15c0cf804d0ce6))))) (q (q (q (q (w 0x1b040898a2110ba 0x79c0a880af0d66 0x15dc15481e3032a 0xff2020c0e50cba) (w 0xaa402086171282 0x106072865d0aee 0x3e20cfc89b080d 0x1e0c1f242a98162)) (q (w 0x19cc36884230e32 0x2bc359817302ea 0x7f40fc89b103d6 0x39432e81ff0bbe) (w 0x12c436c8041092a 0x170437586948557 0x1a92163c37910a2 0x146c3ac82c70f06))) (q (q (w 0x46c0f586730f8e 0x39432e81ff0bbe 0x10424a80af0d66 0xb8e15584b10db2) (w 0x5da188c0cb1295 0xb6c3688695075e 0xe141dc87b910a2 0x1a9418885fb045a)) (q (w 0x146c3bc8759058e 0xaac17180e10a2a 0x177c08d84b10db2 0x1040f581fd03fe) (w 0x197405786b30d82 0x1db4366404181ca 0x386072865d0082 0x3be07788bf0db1)))) (q (q (q (w 0x15c40087a5044a 0x19cc1e8820b009a 0x5cc0ba81830302 0x654070816b0d82) (w 0x104366815703d2 0x1a52155c0e50cba 0xcfc13383bb05ca 0x7ec0b285df0f3a)) (q (w 0x141c3ac82ab1362 0x2bc35985130a36 0x79c0f481bd0dae 0x197402086cd02ae) (w 0xb942d742ab81ca 0x1e7451782670d2a 0x7c05786b302ca 0x1b340ab81e70322))) (q (q (w 0xb1e072865d0082 0x13402b880101dd 0x19cc3d283d10f8e 0x26c40b981750306) (w 0xaac122821f058e 0x6f40f580e10d82 0x1b340ab81e703d2 0x386072865d0082)) (q (w 0x44c30b80270b81 0x2bc359819101c2 0x197402086cd02ae 0x39432e808701ca) (w 0x1e4c1dc40418c8a 0x30c08f80fe815f 0x38611584988187 0x11a072c6e70155)))))) (q (q (q (q (q (w 0x292077c0a50dce 0x26c023400d801a 0x13a407d418381d2 0xaae0f782448457) (w 0xd7a163c2e50f29 0x6a44ac42e386f2 0x34c02a89068623 0xd9e1df85988637)) (q (w 0xfda1d7c48f089d 0x61c02343bf82ae 0xf963a5803e830f 0x1cca1fec58b0595) (w 0x17ca203c0bd0b22 0x199a216c6690a9e 0xee21d0ca090742 0x43c53a443586e6))) (q (q (w 0xfee1bf83fa890b 0xdc2244c8d7007d 0xe6c4e0449d853a 0x12ae48c8046894f) (w 0x272a25dc379076d 0x18407444cb806a 0x13760a9819089ab 0xd921b1c37b06c5)) (q (w 0x3ec30144df851a 0x140e02985e68a03 0x23a1b1c0b706c5 0x148e16a82d704f2) (w 0x2022296c6f10489 0x21d40ab8055079a 0x42c2fe452f82f2 0x10b411187ca8a7f)))) (q (q (q (w 0x151e23a8040885b 0x1ba22b0c06f01ed 0x4a448d457380a2 0x162e17286648aeb) (w 0x176a2cbc0c701cd 0x168630986af0222 0x183200ec2b50039 0x107c2dd45c19246)) (q (w 0x17262a386ae883f 0xeda2efc1790835 0x1f0401f46298aa2 0x5743df814c8c57) (w 0x14be297803e8c73 0xb5a322c775007d 0x26a216bc2d9055e 0x83416cca69087e))) (q (q (w 0x138c28487970ef2 0x10fe1bc8733017a 0x1976133830b10d9 0x22944bf863903d1) (w 0x11fc3fe81810356 0x123c336c28300b2 0x76c322868f14d6 0x14bc18846458356)) (q (w 0xc460d5864503c6 0xc4618880870f89 0x60431c89490efd 0x70c0ae81ab0ffa) (w 0x113425489788303 0xfbc151452f8356 0x11143ee85350f32 0x34c0ae81c71292))))) (q (q (q (q (w 0x1d0c12b81e90302 0xf6c336848f0952 0x186a151c1ab03c6 0x3e430585e507f6) (w 0x914289851509c2 0x41c00683c487f7 0xc7c151801f07f6 0x33402584b70e86)) (q (w 0xf4c11a80ad01a6 0x7ac10f81810952 0x71c4a4848f040e 0x78c0ae83db0cda) (w 0x252424481ab03d2 0x5741ed866d038e 0x360d581e903c6 0x3429789c508fd))) (q (q (w 0xc4404381ab03c6 0x12e0a8803e801b 0x1ada0c0ca3b11e5 0x11dc09c41c78226) (w 0x7a61a18a508273 0x129a151c45f0895 0x4dc461412d825a 0xc4623e81c4826f)) (q (w 0x212215fc379057d 0x33c4ba43d38eb2 0x7c50c803e87f7 0x117e2378616888b) (w 0x4264f781090bad 0xc4e11283130e69 0x129e2ea80730ca1 0x1732297c9d301d5)))) (q (q (q (w 0x5d401f453588e6 0x137e05e84de8c73 0x1022322c837007d 0x6bc229440982ca) (w 0x119c354466d8616 0x19ce477803e88cf 0x154a236c31f08d9 0x1f1a210c3b90842)) (q (w 0xa34206468383a6 0x1a3e4f087730e46 0xfa34ac2250909 0x1a9600f869f8f1e) (w 0x28d2356c70f01f1 0x89451646b380fa 0x1afe382863a8d7b 0x172360c3790d31))) (q (q (w 0x1ec434746cb80fa 0xf1c37683cb048a 0x17ac11686768d1f 0x1b0434446d18f42) (w 0x1b664e185ba8d83 0x4fe14e8307027d 0x260a371c02b0b65 0xb861db83bb05c2)) (q (w 0x1de42b488df093d 0xc7c3888a028dd3 0xa6c38288e50fe2 0x65417e83cd055a) (w 0xdb446780ad041a 0x1bae18386bb0e4a 0x834056805312e9 0x128422a844f032a)))))))) (q (q (q (q (q (q (q (w 0x1aec18386eb06e6 0x4da375c7790a12 0x1bc6106820b002a 0x31c11b8a3f13b5) (w 0x1df211bc4b311e6 0x24359820303f6 0x39407541fb91e6 0x644063806102ba)) (q (w 0xf400480450c22 0x18ea01ec0090282 0x31c030812d06ae 0x240a08611047e) (w 0x62c444877c81cb 0x39401e883f0ae6 0x8dc08381fb096a 0x31c3db89da807b))) (q (q (w 0x2a4a072c30f080a 0x7ee4e3815102a6 0x84c13584b50ef9 0xfac18781fb031a) (w 0x55c4e740e581ca 0x1ec3be41fb8f66 0x5cc25a818d03f6 0x1ee07288f311c6)) (q (w 0x11bc17d844f0c2d 0x185a0b9c37f10fa 0x34c483846f060e 0x87c30a81730c16) (w 0x182425a86190c36 0x164227845e82e7 0x12d430c81730bce 0x7ee00e804282e7)))) (q (q (q (w 0x5cc17981850056 0x51c0df81cb0466 0x41c47985e500f6 0xac3e081fa80f7) (w 0xa820a3c2f3030a 0x253200dc01d0036 0x11c00582a50fee 0xa8200ec9510c22)) (q (w 0x51c00d801d05ea 0x110430b401b92a2 0x2b43d781e5084e 0x1ee43b3887d0b36) (w 0x1854116837f0c22 0x186a00ec9510c16 0x23a4304801d0966 0x51c2f2807b0036))) (q (q (w 0x6e08380e511e6 0x7607281430079 0x6944ed401b8036 0x31c10c403d833a) (w 0x6c00e89c7007a 0xf446b88e2807b 0x6e00d801d138e 0x83a00ec0610b2d)) (q (w 0x159a01ec4a30a1a 0x1ee0d6830b0cba 0xb02072c7b5007d 0x56c4f389cf0696) (w 0xd2c2c18612828f 0x1ec301877d08f2 0x18443fb805f028e 0x11e4160860282b7))))) (q (q (q (q (w 0xd2417385870c26 0x51c0ad825305de 0x296425a89ce828f 0x1fdc1c483870692) (w 0x51e308814700be 0x7fc19983ed03cd 0x11bc30c415b8102 0x5cc0a3861682e7)) (q (w 0x42c2fa4173896a 0x25f42f041858c22 0x6960f785d4833b 0xfd20e5c9bf0ca1) (w 0x5560aa887502ca 0x1dd20f2c7e700bd 0x27120fdc1ad00a2 0xd1c19842378796))) (q (q (w 0x41c41d426b8606 0x1e2450182e50146 0x1f340b389210966 0xcac0e0804d127e) (w 0x203c229817b066e 0x1c5418589290e16 0x6ec34b825f0cda 0xf2c36282530532)) (q (w 0x7063c588c90512 0xa86132892511b5 0x562173c3031119 0x2342177c3b70eb6) (w 0x175a195c5e10f92 0x17ca1f6c5c70232 0x4561f6811b022a 0x261a22fc1af0bcd)))) (q (q (q (w 0xb2448e80050022 0xa343c8876311fe 0xfc424886f2800b 0xc5c492825c8023) (w 0x124605e8364862f 0x14362f0810f0c31 0x1be20c3c1870479 0x12722b3c7c70dde)) (q (w 0x97202ac05500a2 0x27c17b82f50f56 0x6160c2830f11e6 0xfa17bc46f0081) (w 0x11bc29f45738056 0x87c24486d08a7f 0xcdc1774489848a 0x6b42a388850bee))) (q (q (w 0x1b4425a85f3044e 0x23ca113c4b11442 0x24c41138107054e 0x22b442e84b1096a) (w 0x1f1c0e983a0844f 0x17ec15c851509c6 0x12d42f985f108ee 0x89410482270bd2)) (q (w 0x1ffa153c4b10bfe 0x12142e3807d06a6 0x17fc11282270bd2 0x1262177c2a70962) (w 0xeb418e832304f6 0xbbc056836d100e 0xa9c25884b5061a 0x17a4079813884f7)))))) (q (q (q (q (q (w 0x190a13dc27b044e 0x144c283820f015a 0x48c2e381ef048a 0x9c0c7816b0e5e) (w 0x89c2f4803f0b56 0x179425885ff044a 0x69c434427b84f6 0x17a423b85fb0616)) (q (w 0xbbe013803e854f 0x41c47988150db1 0x9ee25a827b061b 0x41c08d84f507d9) (w 0x214207803e8647 0x16aa1d0c4b5019a 0x9ec2f583a11456 0xf5613983d48743))) (q (q (w 0xdcc47b89850271 0x89c2f484b10be6 0x179c2fc43ed896a 0x86410f87b9007e) (w 0x4e2207c4b10bfe 0x154c3bc840f035e 0x17a42f983ed0772 0xe8425a88f3044e)) (q (w 0x1e9a1f6c27b0bd6 0x8fa207c5e710aa 0x13d62588227054e 0x23d427a82810271) (w 0x16ac11385e90056 0x17cc17285ef007e 0x9ec2f583ed096a 0x219c09c427b8742)))) (q (q (q (w 0x9ec02b805100b2 0x4e611385e90742 0x21441dc872d0bdd 0x12c4244851b0eb2) (w 0x4e40f584b50be6 0x89e25a85f30646 0x64401381351101 0x12d4505820302ba)) (q (w 0x3343df41358272 0x4e4113813502bb 0x4e40fc82a68407 0x1de43dc85f8844f) (w 0x235c28a821f0f5a 0x7ac25885ff0912 0x12d410188f30272 0x17ec23b85e88407))) (q (q (w 0x8fc505891503fa 0x123c25882270406 0x17ca101c03f0272 0x7ac2ff84b50866) (w 0x12c410186d10272 0x23da101c4b5061a 0x12d42f984b10762 0xcc2101c20306e6)) (q (w 0x4e424a805100b2 0x282c00f8910844f 0x13a424480f9007e 0x4e40f584b10a3a) (w 0x12243cd88f484f7 0x17e40b58a5a854f 0xa9c11f840f0436 0xa240f584b10bfe))))) (q (q (q (q (w 0x1efc13d856f0406 0xfc2f28139044e 0x3440298104844f 0x17bc01485aa84f7) (w 0x9ec144801f11a6 0x209c2f880d10aba 0x17cc28987910ec6 0xa2425885ff096a)) (q (w 0x4d401f40298406 0x7ac25880290912 0x89c0ae82270272 0xc8c47940298272) (w 0x2212068c4b50be6 0x1efc258855d092a 0x4e40688029015a 0x34645285648053))) (q (q (w 0x125424784770bf6 0x1b8209ac5e90272 0x80c144849503ae 0x171c46885130f22) (w 0x12d42f9813503fe 0xa4368813903d6 0x11d42fb40298962 0x2fc2c185fb02bb)) (q (w 0x125409a80290bde 0x11bc2fd40298272 0x4e620483f2826b 0x75e185872b0669) (w 0x11c44dc85f7010e 0x17f2101c0290bfa 0xa61018029026a 0x13c2ae87bf014d)))) (q (q (q (w 0x18c2ae413580b2 0x106a031c13500ba 0xa243b84135927a 0x1b1404283fa8407) (w 0x89e23984770082 0x203c46084a50381 0xa84173825d0616 0x1041e584730d8a)) (q (w 0x7060e686ed08ee 0x170c09182230655 0xa341b1854d0a3a 0x278423981c10da6) (w 0x153a091c1cd044e 0x278c2bf846b0a8a 0x48c3c484b3024a 0x33433a80c11372))) (q (q (w 0x4140568103020e 0x1b1437687170d2e 0x278423981c10da6 0x1652091c1cd044e) (w 0x21409141258846 0x70625989e28247 0x18642e182ef0245 0x1234407412388e6)) (q (w 0x9ee1128992844f 0x184c4f683531179 0x1bb423c810d022e 0x1bac2a9410d839a) (w 0x240a153c3190543 0x1aba186c45300a6 0xc0c0ee43239506 0xaaa195c255068a))))))) (q (q (q (q (q (q (w 0xa9c1da42ab844a 0x1b3c3928373072a 0xcdc47284b10536 0x11e434882e50d76) (w 0x1bb4183830d079a 0x73423b80410412 0x21441448838854f 0x1f406485a103ca)) (q (w 0x94c25883ad14ae 0xab40ee825f06e6 0xb9415387ff0dba 0x73418386ed0d22) (w 0x11e435784770082 0xa9e02a83cc83bb 0xc3618387ff0e16 0xc6408682a11195))) (q (q (w 0x1b3c39283910bee 0xd3c47284b1052e 0x8240ee830d066e 0x73418386bb0dda) (w 0x11e435784770082 0x13dc09f83cc821b 0x1bb408683450656 0x12d423b8041039a)) (q (w 0x1bb2086c1cd0dda 0x7760e6813f896a 0xd4c23c834b0645 0x1c4a104c1cd0dda) (w 0x1a0c37c42a1839a 0x2f415c827b0a2a 0x11dc0208613147a 0x8940e6810d0e9a)))) (q (q (q (w 0xc3623c82a10d9e 0x34623b80d10081 0xaaa18cc0730df1 0xedc4f6855b0a3a) (w 0x34419b83530412 0x1bb425a86af06f2 0x1b3c0e6810d0e9a 0xc32068c4790542)) (q (w 0x11e40ee86af14ae 0x1aba0eec4770082 0xcdc1a582090d7a 0x1b3c068845503ba) (w 0x1bb4086874d0542 0x2092068c1cd08f2 0x2dc2e3410d810a 0x73c0d281ef041a))) (q (q (w 0x156c28e84cd048a 0x6962bd83b70f42 0x16da086c30b0219 0xeec2a88791059a) (w 0x64400f8027083e 0xcd412f83ef007e 0x10408680850616 0xd2c19b80d108ee)) (q (w 0x1712086c0f30246 0x6920c8ca650f8e 0xcdc082884f0182 0x43415183530696) (w 0xc2c04280f30246 0x6420d2c4770082 0x107c1dd855b0a3a 0xa8c41281a5004e))))) (q (q (q (q (w 0x11dc020830b010a 0xd4c1a5833701a2 0x43608680f30246 0x646298802d1409) (w 0x69611383270021 0x33c28280851099 0x43401f41dd860e 0x16ec013881e821b)) (q (w 0x1adc07a85950be6 0xfc0c889650962 0x10423c81dd0d36 0x1ac41a280d108ee) (w 0x43407981230696 0x9c1e581a4804f 0x48c06884770082 0x11dc0208a5701e6))) (q (q (w 0x4360908934804f 0x10dc36b83cd0e29 0x71435a41218d9a 0x25420d2c4b30323) (w 0x150a09ac179026a 0x4a40c141dd8482 0xdcc05782ca8307 0x8261b8836d0512)) (q (w 0xa242a8843506d5 0x2b407c83fd09c2 0x7c40ee42098412 0x7c60de877483bb) (w 0x1782120c4c508ad 0x11c42ed42a188e2 0x1fc414c82d30547 0x174c1a585e10bb2)))) (q (q (q (w 0x176c1a582a08557 0xd2c21b8a1a8543 0x174a186c5d30542 0xc3402085350cba) (w 0xaac1a585e10542 0xd0c2ec85d30ede 0xd2c17b85e08557 0x6ec19388c0861b)) (q (w 0xd2c2ec849b061a 0x6ee15083430692 0x6ee0dd84b30bc5 0x208c01f817f0aed) (w 0x64150c4730b9a 0x173c2ca85c70b52 0x177414684230bc2 0x25241938154861b))) (q (q (w 0x8d411886fb089e 0x17340d583ab107a 0x178423784730082 0xbec06c804082ab) (w 0x255c43e846f0b36 0x171a06cc37f045a 0xd2418680d902aa 0x17841a185d90fe2)) (q (w 0xf0c1e082ab0696 0x6ec2ee84b30bc6 0x178431982f681b3 0x3642ea83bd0696) (w 0x173414182a082ab 0x127c23984550b52 0xf1c20687af0b36 0xc1c14482b510fe)))))) (q (q (q (q (q (w 0x8b423780410e4a 0x3642ea81550052 0xef41e185e30846 0x1fc41a484b30782) (w 0xd2c2f083430bb2 0x178415181bb0bba 0x6540f040d98696 0x12d423785e082ab)) (q (w 0xb042e641bb8082 0x12d42f081bb08e6 0xddc3bd40d981b2 0x163c2e541bb86ea) (w 0x41c52185d713d6 0xa0e17e804083c3 0x362150c2b90081 0xe2c1b642a380e6))) (q (q (w 0xae622980408557 0x10217bc309120d 0x240c02042fd8b3a 0xa04254883c861b) (w 0x6bc4e2844d0b12 0xd340c283c48647 0xa20a3c107028e 0x23cc18781470216)) (q (w 0xcae35280f8828f 0x1ce208dc11b03c1 0x43c2d4401b8036 0x89410641e18b5a) (w 0x1e2c0204349817a 0xc1e183804086c7 0x1020d0c1a10081 0x118c02041a7834e)))) (q (q (q (w 0xe86234804086e3 0x1021d5c44d0081 0x113c02043b58896 0xf2e1e580408787) (w 0xf420d7c1af0081 0x112402043d1886e 0xc0e181804087db 0x102185c30b0081)) (q (w 0x118402041ab8356 0x6b60d6804087e7 0x1021fdc7410081 0x10dc1e744098fce) (w 0x103e43f8040879f 0x10220dc4470081 0x15c402044339182 0x111e3f98040886b))) (q (q (w 0x102224c5890081 0x1b74020444b9192 0x113e4678040889b 0x102160c2c10081) (w 0x18cc02044538b0a 0x118e417804088c3 0x102140c2810081 0x1ffc0204469922a)) (q (w 0x12264ba804088d7 0x102247c8a50081 0x261402044a58c7a 0x13de21b86cc89eb) (w 0x26f2282c43713fd 0x10dc4ef4531886e 0x150e38a80408a6b 0x1022a2c99b0081))))) (q (q (q (q (w 0x293402042eb85d6 0x15764e280408a8f 0x102142c4370509 0x1014020405f80be) (w 0x15963858040880b 0x1022b8c7250081 0x295c020458594b2 0x16263fe80408b0f)) (q (w 0x102070c43701c1 0x23ac02043af875e 0x11fe23f80408b1f 0x10221bc4370b91) (w 0x1e04020400d801a 0x165e32e80408b2b 0x102156c2ad0081 0x1a3c02041e583ca))) (q (q (w 0x1ee03d80408b3b 0x1022d0c66d0081 0x8dc02043138626 0x75e0eb8040846f) (w 0x10218bc3170081 0x117c02045a992ee 0xb9e173804088bf 0x102135c26b0081)) (q (w 0x2fc02041fb83f6 0x89e1138040817f 0x1022d5c9370081 0x51c02043238646) (w 0x7ac21685f28083 0x226447c80c102d6 0x63c08380ad019a 0x1f4c0418103020a)))) (q (q (q (w 0x1413788fc828f 0x108c2a883a90f22 0x194432d86610772 0x193430f86530c9e) (w 0x241a002c47508ee 0x724036426f860e 0x17404c832101be 0x6bc140830b0662)) (q (w 0x33423b80851102 0x21406684ae80bb 0x1740428105120a 0xc24426405d819a) (w 0x2a4256406d819e 0x2a617d84de8133 0x192a066c6e3007d 0x28c432740df88ee))) (q (q (w 0x255c32d41058cb6 0x195c472866101ba 0x45c1db85530ef2 0xdcc2f483530b9a) (w 0x12c41a58653066e 0x1f6432840dd8486 0x154421d87631152 0x8b41c288cb0dbe)) (q (w 0x17a419b84b10cc2 0x180c1a9810901ba 0xa141a5865300ba 0x12c414240dd807e) (w 0x194c1a582848213 0x7260848660822f 0x8343dc80b5026d 0x10f426687790416))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c2ad855308b2 0x195408c83851196 0x192c2f48223066e 0x2d608b81c901ba) (w 0x197a06ec25313f1 0x90a08bc46f0696 0x13c07482b511ca 0x32c32b8955123e)) (q (w 0xd3c1424137816a 0x2d432b81370722 0x7261a98284826f 0x2d445580190b61) (w 0x8b6142865711ca 0x202c144894f007d 0x87c51684a30876 0x12ec2a9877906f2))) (q (q (w 0xb9412c80048487 0xaf415882d30c9e 0x2394121822d0dce 0x19841bc89dd050a) (w 0x7242e681110212 0xcdc32b81370ca2 0x1630181170ca6 0x42608c84b30ca5)) (q (w 0x40606081010c61 0xe9a088c4710cb1 0x17a41ce85b10202 0xe9a080c1070212) (w 0x30426a41378966 0x9fc0228751006a 0x8ec11c8756806b 0x4dc01a80090182)))) (q (q (q (w 0x17a201ac101020e 0x180a01ac0350212 0x4062e684f9021e 0x18c201ac5b1006a) (w 0x42c1ac41099062 0x1e41d341378bd2 0x24641e089cc8393 0xe9c0968356845b)) (q (w 0x4dc32b807900a2 0x18408380a30156 0x70c0c340ab826e 0x30407e8a370996) (w 0x30e04e80970186 0x61e02c80570785 0x12d409681170e86 0x41c32b80c3074e))) (q (q (w 0x2ac04e8137006a 0x30c1d3409d84ae 0x41c32b809d06ae 0x2760558137006a) (w 0x641ab8109074d 0x25c09b8657013a 0x18405240978156 0x25c0838079013b)) (q (w 0x24641e240c3826e 0x167c03580e30213 0xe9c0838657026e 0x3a2061c0970186) (w 0x4dc083839900a2 0x2ac04a80c30392 0x1e425583a6812b 0x30c04a81070cae))))) (q (q (q (q (w 0x4dc04b8107013a 0x25613f83a680f3 0xd54078883d030d 0xf1404d82850306) (w 0xcc04a84b50e3e 0xd408386570072 0xce03c800b026e 0x29a01ac1c30409)) (q (w 0x41c02183c100a2 0xcc00480db006a 0xd609b8079096a 0x1c7c035809b0211) (w 0xd5c1e2406b8016 0x2c38f80190076 0x3c401a80e88077 0x195c38f806b0076))) (q (q (w 0x1e40058137020e 0x30403f80fc806b 0xcc09b8107074e 0xf0a019c5b1006a) (w 0xcc0804035832a 0x1ae27f87a68077 0x1e601d857f0f8d 0xa1204ac28500bd)) (q (w 0x227428a4097896a 0x2f43b586508137 0xe3402f409d815a 0x18c401581988157) (w 0x195c1e083570b62 0x160c37640c38256 0x133a061c4b50186 0x1fc41a18a05013a)))) (q (q (q (w 0x1bb42708583077a 0x195c06180790a26 0x192c27c86030076 0x27625a84b30cc2) (w 0x1ebc107842702e1 0x22c03c85130a0e 0x13ec26c83c900ee 0x187c26180010abe)) (q (w 0x11c405e82250c9a 0x1ccc37c80210046 0x25c27c86030076 0x193c25a865f0c96) (w 0xe342304077813a 0x1de03b8651012e 0x8b40b580391349 0xd341e285b103ba))) (q (q (w 0x1e40f5812b0156 0x138428485130f8e 0x195c32a807709c6 0x12d432f80970076) (w 0xe631f864b013a 0x108c32d83cb0645 0xe426e84fe80ef 0x1e604b8039080a)) (q (w 0x167441e87ab0afd 0xc8c18583c3043e 0x6bc055840508c2 0x1dc31880790056) (w 0x12cc33084b50076 0x19642d880970072 0xe625a865f08e2 0x1de2fe80b70d4d)))))) (q (q (q (q (q (w 0x60203cc10b02e5 0x1614088408b8556 0xc5c37640978cae 0x195c1c78393012e) (w 0x14c24440978cbe 0xee204ec2830aba 0x2ae01d82e51072 0x13b2061c6570139)) (q (w 0x10c424540db88fa 0x1ebc2c982c9081a 0x153c28985170f22 0x2044329834d0afe) (w 0x8c00080db0cbe 0x196c2c683e30042 0xa5c14d864f04d2 0xcdc22a831f04ba))) (q (q (w 0x17a41e1825f04f2 0x192c301833508d6 0x33c028846100ae 0xdb414480ad09ea) (w 0xec326861f0ae2 0x30c1e383070cae 0x83422a80348003 0xec32582290dbe)) (q (w 0x79405684530cc2 0xe443bb808f0bd2 0x156c2668373060e 0x43de86531092) (w 0xec19b864f0cae 0xeb404b831a806b 0xd3c3de831d01aa 0x401a82530fda)))) (q (q (q (w 0x18c2047c657060e 0xa243e7865b0a06 0xe5c06586610812 0x30c1e3808f0bd2) (w 0x194c42485510f5e 0xec19b864f0f7a 0xc1c00082530fda 0x196a047c0350cae)) (q (w 0x19843e786ed0796 0x284c1ac4097878e 0x30c04b83970bd2 0x15443d7855b09d2) (w 0x193c3de86531092 0x17341a7803b066e 0x94c3f6806f06a2 0x195c1838001006a))) (q (q (w 0x792047c08f0c96 0x1fb4047828900a2 0x4183803504a6 0x21428040358cae) (w 0x13a41b4848900de 0x1ef432983b70ab6 0xdcc19b803b0cae 0x180a047c01f0002)) (q (w 0x102405680f9019e 0x1b9c291801f011e 0x194c1db855b09d2 0xcdc01d86570f7a) (w 0xd601a800106e6 0x30c183888b054d 0x11aa047c03508d6 0x2aa04bc03500a2))))) (q (q (q (q (w 0x193c12f800106e6 0x1024144808f089a 0x138a055c035012e 0x192c40e82290ab2) (w 0x17a4330863108be 0x2ac32980390716 0x2141e1860308aa 0xc1c01d809700a6)) (q (w 0x11ac037800106e6 0x1fbc2d14097806a 0x193c1b9803b0942 0x8a43fb8653011e) (w 0x1ddc33083910bd2 0x113406183cd04ca 0x60008657006a 0x192c00084550b51))) (q (q (w 0x25c01a846b060e 0xd423580970636 0x23941424001811e 0x4a42d840358cae) (w 0xa2427f88e8811f 0x97c082883b0ca2 0x108c30e83f907e2 0xb9432d83d1097e)) (q (w 0x193c42485510f22 0x31c03540978076 0x277404b8179106e 0x2772035c4b10cc2) (w 0x4cc035802b140a 0x2d432b833701ba 0xd412b81170ca6 0x1405a808f0c62)))) (q (q (q (w 0x1ae1bc8636800b 0x247422181710421 0x130c27d806b14d2 0x156c2a884cd0ec6) (w 0x193c01180211092 0x193430f801f140a 0x2f412b86570076 0x180c002864b13ba)) (q (w 0xcdc08b8653006a 0x16c40158a0480d7 0x1ac35682e50c9e 0xec19b80bd13ba) (w 0x95c08b86530cae 0x192c3018631006a 0xe8c1f0406b800a 0x1f44161408f85b6))) (q (q (w 0x196c378829b087a 0xa2448440978caa 0x108c1e886e90022 0x16c400c80970816) (w 0x17343308737044a 0x133405a839506a6 0x156c28e85530ef2 0xec01a808f0776)) (q (w 0x277408b8653066e 0x14325806b0ca2 0xabc1d840058962 0xd405a8395000a) (w 0x16142806b0ca2 0x2d448080b505e2 0x17401f4035800a 0x23e1a688bc80d7))))))) (q (q (q (q (q (q (w 0x25e2ca805b135d 0x195c3a5847512e5 0x5141ed814b08ee 0xfc04b83dd0292) (w 0x2ae3fa83b8812f 0x2d637c80bd0b21 0x19da061c4770ca1 0x6da05ac6a9016a)) (q (w 0x263c33040cb81a2 0xec32986510c96 0x20f41e140d58c06 0x38e04b825c81b7) (w 0x1d1a078c0970e09 0x25c3f840fd812e 0x41604b88208203 0x10ca084c0970e51))) (q (q (w 0x25c0a6410b812e 0x45e04b88e48223 0xe42094c0970dcd 0x25c38b4133812e) (w 0x51604b884c826f 0x1d4a0a4c0971231 0x25c175414b812e 0x5c604b87e0829b)) (q (w 0x27ea0bcc0970a8d 0x25c2c24181812e 0x66604b871e8307 0x16fa077c09701dd) (w 0x25c18b41c3812e 0x77604b83de8393 0x1afa036c09700d9 0x25c04e4205812e)))) (q (q (q (w 0x83e04b87bc813b 0x160a04bc09702c1 0x9242484161822e 0x92417142118496) (w 0x1bc44742298496 0x12d433e40fd81fa 0x8e61a58582845b 0x2ba11dc4b10269)) (q (w 0x17b437082e50232 0xdcc1c583970cfa 0x42057c249048e 0x1a042c182670796) (w 0x1f6c37087cf0cf2 0x1a1c11485490a72 0x93412482470962 0x19fc239868508ee))) (q (q (w 0x1b8433c424388f2 0x9761e5809c84b3 0x160c0158557022d 0x14ec37086790b6a) (w 0x97434087cf0ada 0x90c33d84b10d0e 0x11dc1268249048e 0x11e433f84730d0a)) (q (w 0x11cc342822d0c6a 0x1934043846a845b 0x7ec4034243845a 0x193418382430202) (w 0x1a12121c635045a 0x97633f84b508e2 0xf2c2a242438486 0x9fe116864d04f3))))) (q (q (q (q (w 0xb14116885f0c99 0x1f3c2588686854f 0x934153827f0d02 0x19f437085370ad2) (w 0x9fe12382490486 0x33c30387270581 0x1f3c34380af06da 0x14dc2b482e50d02)) (q (w 0x19f437087910aa2 0x93412382490486 0x9e4183822d0c9a 0x9fc34284710cfe) (w 0x3f2057c22d0c9a 0x18a207ec37305b6 0x3e416084e1066e 0x44c07e8177003e))) (q (q (w 0xdcc05680cf0c0e 0x8b4326870d093a 0x19e418382430cfa 0x2bc33c807b015e) (w 0x2aa057c22d0c9a 0x9c2055c24b0492 0xde405540fd86f2 0x19f434382e50236)) (q (w 0x13f400684b50962 0x19340d580af0cf6 0x21c32640ab845a 0x8b432681d7045a) (w 0x5dc238867e82ef 0x1932055c0ab0d0a 0x19fa0bbc22d017e 0x11c4040834d1402)))) (q (q (q (w 0x44c087867d0ba2 0x19341258249080e 0x198c057867b045a 0x5dc34286790156) (w 0x6b42cb87fa8357 0x6ac3038089005a 0x19e4116864d003e 0x19fc0438136805b)) (q (w 0x5dc342802d08e2 0xb6116864d0cf2 0x1e7c343816b10dd 0x153426680bd0966) (w 0x14e431a86e10cfa 0x2bc33d82110a92 0x91c01680ab0cc6 0x974116864d0492))) (q (q (w 0x152429c86e10cfa 0x19ec12482470422 0xb40558663015e 0x40c09385b4826f) (w 0x181c116864d0112 0x2b439f4103826e 0x1b8429b879706ca 0x92c12482470cfa)) (q (w 0x181c01680af0cf6 0x40c116864d026e 0x2dc08685ec8207 0x844303824b06ca) (w 0x7c16785370f2e 0x924123802d0206 0x2ac33180af0cf6 0x1a12093c22d0c9a)))))) (q (q (q (q (q (w 0x46c408833f0962 0x8a4343811d0ba2 0x181c2f681270cfa 0xd9410880ad016e) (w 0x7c16785370f2e 0x2ac331802d0206 0x92412380af0cf6 0x47c2da402d8496)) (q (w 0x193404480c101fe 0x17431a40ab845a 0x1b84463815880bb 0x19e402e86630446) (w 0x11d433f8249048e 0x193405585ed0232 0x176016867d045a 0x19fc02e805b1049))) (q (q (w 0x1934044802d08ea 0x1dd431a405d845a 0x2be23a802c8157 0x17405780ab0cfd) (w 0x176116864d0112 0x2ae01684750cfd 0x2be14d810506d9 0x2de2c1812905a5)) (q (w 0x14dc2b489690825 0x91c13386790dc2 0x55c33e824d0492 0xb420583d1077e) (w 0x2ac31a822d0c9a 0x225c04380928207 0x9640ab88830b06 0x91c29e846f0d0a)))) (q (q (q (w 0x193433e802d0492 0x24e0558635045a 0x2ac082c1571311 0x466116864d0c6a) (w 0x6f40fe899d0221 0x3ec037877510d6 0xb423786850232 0x19f402e86070226)) (q (w 0x18d4116864d02ae 0x13a408186810156 0x11bc342405d8126 0xb602e802d096a) (w 0x236a02ec0d31471 0x24e25a83cb0de6 0xf2c159826501c5 0x5043fc40ab8126))) (q (q (w 0xa7c168842f031e 0xacc2528363035a 0x2ac22482550126 0x2ae25984b50796) (w 0x12cc25a830b0215 0x44404b87cc8207 0x6b40d3892902f6 0x221c16881af096a)) (q (w 0x40c12a82570892 0x2ac04983cb0896 0x12cc12b84628127 0x40c0558093082a) (w 0x25e0c5803e8127 0x2ae01080bb01f1 0xf1205dc02d12a5 0x4c402241038292))))) (q (q (q (q (w 0x46614e8408808b 0x2402032c30500c9 0x43c30d411b823e 0xab44388100821f) (w 0xa440e4411d860e 0xeca08fc3cb08d6 0xcc2093c0e30392 0x54c08841298616)) (q (w 0x24a2098c9291276 0x20443b9413784a6 0x59405181070f12 0x163c09b811102ce) (w 0x69c026825f0262 0x16842a182b9066a 0x4a406e83370616 0x112c14482990962))) (q (q (w 0x24c12982b30852 0xf2c21a811f024e 0xc2c173810a8147 0xc2c11340dd8796) (w 0x28e05180dd0252 0x29a06ec7eb0fd1 0xd34095863b02c6 0x55c2d540a780c2)) (q (w 0xde43ae87c68217 0x2fc20d897a823f 0x6b403d83c30816 0x49e1858587088e) (w 0x1312095c34d0661 0xb42924131805a 0x58e016877a826f 0x9420b2c02d0a51)))) (q (q (q (w 0xb425c4167805a 0x5ee01684bc82ef 0x1c6a0c5c02d049d 0xb4324418f805a) (w 0x6f601685268357 0x12020e4c02d1315 0xb414a4211805a 0x8a60168456844f)) (q (w 0x92116c02d0681 0xb41474025805a 0x91e01682e08487 0x9020ddc02d0375) (w 0x35c1db402d805a 0x138426d85510122 0x1cc242835d09ca 0x32a048c11303de))) (q (q (w 0x21c0eb40cb839a 0x75e4ee809c81af 0x21220f7c1ff0aed 0xdb2120c4250ab6) (w 0x11d43674249860e 0xf140a485c48497 0x178c1a6825b0332 0x94c30d8107021e)) (q (w 0x71e30d81c704ae 0x13c2ba87ab01c5 0x3c430d825b0662 0x17140e3810f0bc6) (w 0x71e3ea803e821f 0x93604181270619 0x5610580150419 0x822105c4770075)))))))) (q (q (q (q (q (q (w 0x214036424f85ca 0x7c60f8886a80db 0xb4287813d045d 0x1c41bc83770452) (w 0xa2c28f8162805b 0x1e4416682cb04c2 0x91401683b90aa2 0x1ccc07d8071011a)) (q (w 0xce428e84e90156 0xb61728197067a 0x158c1ff82271089 0x8041dc816706f2) (w 0x14f42ad858111fe 0xb9419e8339005a 0xee43b28520805b 0x8c0bd84d680e3))) (q (q (w 0x4f605587330df2 0xf0a0b1c4770ca5 0x175a0bdc1a706e2 0x1f423540d981b2) (w 0x3fe02c80fe832f 0xea0d3ca3d0d5d 0x22c087420188e6 0xfac03e83090192)) (q (w 0x2c102408b91e6 0x14ba087c3950266 0x1b2c08780eb037e 0xfac08380610612) (w 0x32424d873911e6 0x1bd2045c8f30116 0x326184830f069a 0xc24064838d1005)))) (q (q (q (w 0x22e083878d0116 0x10aa064c1c305a9 0x2a1408a86d900fe 0x1fc07f808e81d7) (w 0x3ac0838a8514aa 0x21439d803e80ff 0x61403fc07f01d6 0x524080819a811f)) (q (w 0xe8429740eb85ea 0x14c1e1806700a2 0x40425983030662 0x22c083805f0292) (w 0x82a033c08f05ea 0x1c0a033c06701d6 0x41c03e863b014e 0x23e0f0809f069a))) (q (q (w 0xd7a033c07f00ce 0x14dc3cb84df0b82 0x1352075c8fd051a 0x38a07fc2b70576) (w 0x23cc08380ff0336 0x19c13b805907d6 0x35a087c32700fe 0xcc41a983a508de)) (q (w 0x20413b8269021e 0x43e03f806707d6 0x4561f5835307cd 0x1fc033807d07d5) (w 0x3fe02c80fe830b 0x41c0c2833105f2 0x45413b88f307d6 0x1fc033810f0076))))) (q (q (q (q (w 0x41c07f8334821f 0x1f41f580f111e6 0x1fc03383eb021e 0x3fc03e833281ff) (w 0x1fc03383eb021e 0xcc040826a80cf 0x160c0d3847908ea 0x1ce417681c301e2)) (q (w 0xce033807f07d6 0x19c179807f011d 0x98c46c40338066 0xf140cc80678fca) (w 0x1ce404f834d011f 0x10207fc10703c2 0x19c0b981990a7e 0x1fc0198107078a))) (q (q (w 0x10a020c07f0c1e 0x64083803f0056 0x3fc1a8834701c6 0x1041a688f30066) (w 0x50411e404180fe 0x6445588230286 0x23a033c2530736 0xc3c25980670202)) (q (w 0x41c07f804107d6 0x123a020c03300fe 0x6418688ab107a 0x17c1e283430202) (w 0xcc25980410116 0xfac0f0830f020e 0x1fc286846f00fe 0x3fe03f860e811f)))) (q (q (q (w 0x17c07f834d0789 0x41c020808f09ee 0x2702020c0330116 0x1eac19880e300b2) (w 0xfa047c07d00c2 0x9a404782b10dfa 0x1eac199857501c6 0x1ce41a9807d00c2)) (q (w 0x10425a83eb11e6 0x82a020c07f020e 0x10c01880ff8eea 0xcc083833100b6) (w 0xc603f807d0082 0x10e08380a1008d 0xfc43581150075 0x2dc02f80310086))) (q (q (w 0x66407180190562 0x1f4019807f0116 0x15d2018c0410f56 0x7ec100403b86a2) (w 0x3fc01f4043807e 0xd4c02b83a50086 0x6404780e9069a 0x41c01d80e30062)) (q (w 0x1043d5807d00fe 0x9f431d403180c2 0xd3401dc0a708ca 0x1fc08380310e72) (w 0x1e41e2403180fa 0xc4479834d0052 0xc6019807f020e 0x17c0ee853f02e5)))))) (q (q (q (q (q (w 0x22c08384b5078a 0x1042c1803300fe 0x7fc0ad80e08083 0x19c08040438102) (w 0xc3c0f084b30082 0x1fc019803107d6 0x179c01f4031820e 0x1a411880e68067)) (q (w 0x5c11a801c8083 0x23cc1f58031020e 0x2407740178e72 0x18402080e90222) (w 0xc408380c700fa 0x5c39c88f307d6 0x4440d18064803b 0x1842ba800901c6))) (q (q (w 0x3c410280c700fa 0x1ce400b801d0032 0xc408383eb11e6 0x18c00581988013) (w 0x16c02783c5014a 0x1eac198814900b2 0x12cc018810700fa 0xea005c009069a)) (q (w 0xd34005809f00fa 0xc2a005c009020e 0x80200bc33108de 0x12d42868017010e) (w 0xf0a00bc0090016 0x116c236804f08de 0x5c080812d009a 0x14342598031018e)))) (q (q (q (w 0x784004830f096a 0x26018806b0016 0x2e18480850661 0x91200bc06f0a15) (w 0x54c01f401d8a3a 0xee0f8803e8063 0xfa020c7010d35 0x26cc3384047862a)) (q (w 0x1bc18a404d8cd2 0xd240f58154809f 0x1be427185090ace 0x13e05e8225009e) (w 0xfa02fc06f0145 0x11bc33a4061809e 0x21c51785ae80c7 0x1960ab878f003e))) (q (q (w 0x14d4298803f05ca 0x1a623786a680cf 0x1e6027846f0db5 0xa1203fc0610d6d) (w 0x1e401f406780ce 0xa1403380630966 0xac3c7406380d2 0x18c23785c3007e)) (q (w 0xff2031c009050a 0x1a605e828d0d4a 0x159203cc1ad0ee9 0x23f2042c3cb0616) (w 0x21436984df11aa 0x139c19b87970a72 0x1e2437c884309c6 0x2122045c9e9017a))))) (q (q (q (w 0x14e42a888fd04da 0xbfc26f85490ec6 0x72409881bb0a82 0x7641fe83750042) (w 0x17c03a86d3051a 0x1b0c316865f0116 0x2f43b9878905ca 0x8840b2408b93d2)) (q (w 0xddc243833b0a5a 0x2f4447884306ea 0x212442381b0811f 0x13843cb855109be) (w 0xcfc09e409f89c6 0x2a419a40a188e6 0x20442a8825f0ec6 0xddc04f80a11092))) (q (q (w 0x28c32d828d03b2 0x195430f808f00de 0x27a4172808b08e6 0x22e06b87890ee6) (w 0x1e2047c8fb0481 0x1e60ab808f0102 0x7c09c83ed0b5d 0x1bc3c7886b0eea)) (w 0x107401f815700f2 0x22c344869b13c2 0x7980c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,120408737988662),(2,977381185301667894),(3,127242025229758921382625287),(4,33),(5,14698610847),(6,102816619053134),(8,127008761389254),(9,827043686533867342118183862342),(10,1414163272303001611),(11,129361814477344714772398103),(13,8264983614370068307998),(14,238048294404128),(18,351299463639285766),(19,87415134281760),(20,1277980),(22,163352485807477868378934013755221728239630),(24,15503532199),(25,129205167079578),(26,119309226369078),(28,123707273224246),(29,127005875413142),(30,37782916774041237999403034),(31,174),(32,8265123232001669980187),(33,9187518998980817264755),(34,554660007572344096278596141192),(35,69822218266648745949265946),(37,12282306727),(38,7018293146508572174869041974296602),(39,571983612963016482071641325599),(42,129207314800791),(46,1058466321506164911),(47,129208119345175),(48,69822218154075797695234079),(49,9150625511933110804511),(50,69822218379259079008313376),(51,9150625515232987865120),(52,4685689736840037659556578546941983),(53,1532063),(54,15503941791),(56,1282428977981034861928598644399261375155879942),(59,9150566931048664883227),(60,614088083216754604187630960671),(61,128656753483890),(63,5111739216124968631667518165221407),(66,129208120180850),(72,29319698000326754249687065),(73,1058472921126355058),(74,1117014218254172342),(75,11476983951),(76,37782326473739374294351901),(77,1445724207648178236),(78,15168397426),(81,129208119640178),(84,104579868404599722252656671),(85,10551947481160811274251),(87,71032509456153477933236378),(89,139100704653370),(90,5111707018196975146580953457221654),(93,15089589791725851959306),(95,16711606386),(97,119858982183002),(100,954876934013198478),(101,15436562487),(102,113811936895034),(104,15435522103),(106,5111721883151140974732571075592214),(107,15503646834),(108,10201333784),(109,76171477175660780352585842),(110,8634116677870653325454),(111,102266796138554),(112,75264192533139554221342835),(113,14228750536),(114,113810057846814),(117,343041848662144463806124594928179883851835),(118,12349530293),(120,14564294809),(122,1135035763991093344),(126,4612231007314721079328),(129,8302025743848803926161),(130,127005875363855),(132,977397681265098894),(133,1040432130981879922),(134,123707340349597),(136,12081004712),(139,16711885004),(140,1058466322848104562),(141,10671595665),(142,1058469622255935602),(143,37782510941179011878289440),(144,1117021365884870776),(145,16643448862),(146,4612167953620262150173),(147,113811735699570),(148,14496743538),(149,123709152239766),(152,224852409663494),(153,121510733349021),(154,1135036313881764015),(155,1787984033285242952),(156,1117019716349010086),(157,1634859997224099901),(159,15436882102),(162,1040451924539949206),(163,1008906933590286432),(165,986399382491603098),(166,1013424829016227954),(167,15503655095),(172,1441278886632980512),(174,126454307119132),(175,113808983597131),(176,136904701501644),(177,123157517066336),(178,1837523629186318408),(179,1769969634775760968),(183,136904701427881),(184,123708951330966),(187,213857293385734),(188,120408805425266),(189,136903292002418),(190,138553901629564),(191,1053944579802652841),(192,1013430327245922507),(193,8523382169133691535474),(195,16375832690),(197,36272091640008665385730100),(199,14942272545964605792262),(200,1117019166458962040),(203,120411020009586),(206,96723215838844011999059999),(207,128108541051030),(208,100617462112370),(210,1139547060603117688),(213,15089702383366206349318),(214,12282388594),(215,12550824050),(219,126456320933946),(220,14020966716625668972576),(221,14315123814493904920648),(222,14942425704640249831496),(224,136354542829692),(226,136354878382177),(227,15772115086),(229,8043618185727237677083),(235,126459005591734),(242,995408780903792754),(244,123709622419576),(247,1121523313090617497),(248,1040432131384664214),(251,9150125523854927757336),(257,61356564428173929672564767),(260,542281209391555010140188172302),(263,123709890978009),(264,14351832620417824284678),(276,15052993577442018426905),(277,1950076232918024206),(278,36271464338120168576712728),(283,129208119681138),(284,136904701649103),(285,1121525514999652527),(289,3689785710090689871906),(291,1010265462141132823407404638240),(292,120960977158258),(293,138553901154419),(294,126456119418994),(295,66196436693304502038814734),(309,117108257243250),(311,1053962723153625202),(316,1058472920723415154),(317,10588994080701988208666),(320,103366643630194),(321,124259512238194),(322,16644489331),(323,14497235127),(329,7343049349592778218679346689310730),(336,1032479775902164654429017956383),(337,1013393482733314071),(340,10551803340134145040398),(348,124258908258418),(351,69820078250701754777329724),(355,3579064710502268796942),(361,127007553347786),(363,113813212414094),(364,517286689366230118061172669833153459150879),(367,1657393389329047629),(372,13578388964699202461728),(375,10671497359),(379,128657558978714),(382,102815746965618),(383,185825116192851),(384,136353335009462),(387,14698569842),(389,1728626),(390,126457662849138),(392,126456119107681),(393,37783138157505163081015310),(394,571983612963129055019895357466),(396,86441553675610017862246425),(402,1711489362825216060),(405,10552578042283247788058),(420,11585118278274758623263),(428,12214255646),(435,37782879907591732116840477),(463,126458871070816),(465,1040451924406165709),(466,1117015863494377505),(469,134155586650226),(471,1121511768352768114),(472,14765744330),(474,134155586912370),(481,134154512908402),(484,194621209362531),(485,129208120270962),(486,15705358563),(487,15436898419),(488,15705333875),(489,1932097572362117152),(490,4427691511732232421410),(496,927841585306673206),(498,127558852821175),(502,124808731189362),(505,136905641074802),(509,124259109355634),(514,103366643654770),(519,9298276030116244635762),(524,1392806),(526,981897974974726225),(527,123159127916625),(528,4746623626894130250691623292198944),(531,13356005718149586182223),(539,126458870521952),(543,2535585955985303143781221217329166),(546,15772000271),(548,124259109585010),(551,777500097263769101223275757627),(552,15503646887),(557,12550840477),(558,13724918087124272185396),(559,1058448728514576498),(560,120960977182834),(563,9298212975317508284491),(564,134153036587122),(565,120411019985010),(573,1751966233396035638),(575,846779546565034098),(578,270246216292581401),(590,1058466323049865370),(595,8043600154838469697559),(605,12987070831177367224352),(607,1121523315976298665),(608,213311967100962),(611,224856839192610),(612,3481969),(614,3547451),(616,513465336927273011),(617,126457663111246),(623,104576031409769848825667615),(624,3383583),(628,3547423),(629,136904701452438),(631,1765477032278147126),(632,1837534626316075062),(633,222108060123170),(635,16644882547),(636,12215115830),(642,126457662562382),(643,3383611),(644,3416379),(645,129361814882669232803545114),(648,37783211994004011390222362),(654,3547457),(661,3219787),(662,2213861508018545573910),(664,136353267212366),(668,3481935),(674,124259512279154),(677,3514715),(686,15167873138),(688,1288112508703596570),(691,37782289436121743336136726),(693,32342381650910976496230442),(696,120960977551474),(697,13892722831),(699,127005942538415),(701,1135030266030686301),(702,1103511113872875695),(705,15503917263),(708,842273747041992818),(709,927843784329928762),(715,127007486042226),(716,104576695564619044209549341),(720,15168135282),(723,4612203982417885093917),(724,134154512687218),(736,9298167939323516395550),(751,1062978719843836079),(768,12349530278),(789,12550774926),(796,15772000427),(800,15503843483),(802,15503540393),(825,12416532649),(833,11806479189566818615319),(842,4611951761044053114905),(847,15503646862),(850,15503646735),(854,29319698112917294823981070),(864,9298140911124588765262),(868,136355147202666),(872,138550948626493),(879,37783211944482009621430304),(882,126457729900646),(886,16644882614),(889,1117019716349272262),(892,10551947470165694996502),(895,136354878718048),(899,1585320401054597151),(900,8486484160886587252763),(902,1058466873409683663),(905,16980426934),(910,126458870571104),(913,136355146809450),(920,136354878406714),(921,10551947470165694996494),(926,37783211989518006096617498),(930,1058459725644292241),(932,2629947),(933,1044962122311065775),(934,126458468417626),(935,1139513522008596634),(938,102816485294234),(940,3514721),(944,1715940181464776736),(945,3383643),(947,37782879880570134352855066),(948,113811668459574),(953,136353267761230),(954,1040432131183337622),(956,3416445),(958,136351656951838),(961,14698610871),(963,932341340804694166),(964,136354475720800),(967,127005875363982),(968,3383631),(971,3416411),(974,1044962120432017583),(983,3383659),(988,1711436585058926652),(989,124807925784691),(995,1441220604195176480),(999,1630371791766306890),(1007,13892837519),(1009,118761148981398),(1027,120410617782426),(1030,27808651491856696322809878),(1042,127007687565462),(1046,8670987648019868377263),(1054,1135043461982617789),(1057,29319698112917294823981078),(1060,1585320401054588960),(1064,1585320401323024416),(1065,4612208486017445355549),(1069,126457931743382),(1070,14161477815),(1071,126458535723191),(1074,136905641050262),(1077,1040432681274695830),(1081,127558852591799),(1083,205065629892642),(1089,127008761307302),(1095,29319845686869884500394006),(1096,1135036313882042570),(1097,1873550777474736160),(1102,1878069771875745852),(1103,1657393389530579024),(1105,1058472916629209118),(1107,10067058771),(1111,15772115115),(1116,32342344752917579980914720),(1122,7600896314770914394139),(1130,14496194631),(1132,14497136791),(1133,1769670),(1134,1558361475721682970),(1136,136904701657289),(1142,102816753819818),(1158,29319845736436971413438490),(1163,1053929182612791326),(1173,129203220455454),(1174,777488611213829415970521333810),(1175,1117019716348993711),(1177,37782879903088682245521440),(1184,932346290217803935),(1197,1040418382992457758),(1198,1040432681274695839),(1199,1139513522210095258),(1208,1008905284121591904),(1209,1035926881885814886),(1214,1441184869798633497),(1223,309514329630138465305336471574),(1231,101167352111273),(1232,12550774955),(1233,1360014),(1234,1392782),(1235,1135026962529263709),(1238,100617059377294),(1242,309517351944682983435171766286),(1252,1053955570891857998),(1255,136354878177310),(1260,100066162270238),(1262,15436529779),(1264,136354073067610),(1265,138555109589116),(1266,128658296430698),(1267,129204831371294),(1268,136351925583930),(1274,114857251076358489888112700),(1275,120410617757847),(1287,136354878668890),(1291,138553901154425),(1292,129204361732238),(1294,32342344752912630836101149),(1303,116010759012502),(1308,1058448729051619482),(1319,127007687565335),(1327,1414215499172503602),(1333,136354878570574),(1334,126458467917914),(1335,1589839395119923259),(1358,16644489360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5fc1f6812b040d 0x21ac0f887750272 0x23e01f808b82ae 0xfc04980870115) (w 0x702045c06300f2 0x40a04fc65f04f6 0x1bc1a6812f04d6 0x27c18c86f90bc2)) (q (w 0x28605e865f0b86 0x17a425981250cc1 0xa3405084730072 0x27843b9809513d2) (w 0x1e4049808b0e46 0x18c2cb407980c6 0x1e3c323408b80f2 0xac06e4093803e))) (q (q (w 0xc0454e802b807e 0xc042c186f30796 0x18e045807900c6 0x18a03cc92f007d) (w 0xe0c1dc40638012 0x8a4123408b85ba 0x7dc04581f3098e 0x286057814a812b)) (q (w 0x18a032c065007d 0x19c052c3cb013a 0x28bc02b849c80cf 0xfc02a81570eea) (w 0x156142806300ce 0x15418382370939 0x1e0a02ac06300ce 0x18a02bc29b03d2)))) (q (q (q (w 0x89402340678f06 0xdac36d80ad0652 0x19c10784b306de 0x18c02a867500ae) (w 0x24052828508de 0x15e1968a2e80ab 0x144c27080930551 0x19e33a822302b2)) (q (w 0xa1402a83d100f1 0x3c416d83a28127 0x29e1cb8460814b 0x18c03385fd096e) (w 0x19e07983a50126 0x210c2ad81d30039 0x17840cb83371092 0x17f40588223090a))) (q (q (w 0x76172865f0cea 0xe5c4288a6f0db5 0x19d400e846106e6 0x18c34b86d30d6a) (w 0x15407983a50126 0x2942f0401d80ce 0xcdc05880911086 0x14740ce40558b06)) (q (w 0x4cc1db83510ab6 0x152048c33706e6 0x15632f8307149e 0x2b4052c27b01ed) (w 0x1b6c11280910492 0xc1c412806f014e 0x1542fe865f0b06 0x19d435a8067003a))))) (q (q (q (q (w 0x18c04980f3074a 0x15604980d6803b 0x2033c07501f5 0x24c031807588e6) (w 0x60a00ec055003a 0x2461c38389041e 0xa8c053c34d08d5 0x2b404f80f700de)) (q (w 0x1d400080910492 0x24c02a801d13d2 0x6042b8401d80c6 0x76004801c80ab) (w 0x2f4108869d0981 0x1de416c834880c7 0x144c28a85070ec6 0x26c1224075844a))) (q (q (w 0x24e00e84f68123 0x283a04dc01d0e61 0x694376409f817a 0x1aba057c01d0db6) (w 0x7423884b30622 0x2c600e86ed015e 0x2de17f81310a81 0x285a06ec16b1349)) (q (w 0x2be00e80af0162 0x138c28484d10691 0xc32058c5670df2 0x734073c0b100de) (w 0x1a9c05786c3003a 0x3be04982c50cea 0x144c1a484d10f8d 0x3fe27184e10a12)))) (q (q (q (w 0x40616a829902e1 0x3e400f8191029a 0x1a5c058806f01fe 0x734361809301de) (w 0x19d435380bd0dda 0x29b2077c01d015e 0x39a081c731017a 0x1a840e684710d72)) (q (w 0x3bc162873108e2 0x39e00e8093015e 0x29b411280fd0e39 0x3e400f810081fb) (w 0x2c403780ff029a 0x7342388a6b0d72 0x39c39880fd14da 0x3bc057801d0206))) (q (q (w 0x39e00e86ed0126 0x138a077c18f09e5 0x159c37c8483113a 0x2a420740fd844a) (w 0x1bc28583fb0a96 0x89424d842301fa 0x29aa054c4710d42 0x1b2409080a900f6)) (q (w 0x7404d809f079a 0x1bb404980e7015e 0x2b40bc407b803a 0xf641eb849e813f) (w 0x1ec049809e8153 0x8340d98094813f 0x138c27085090aa2 0x1b0c11280f70a5a)))))) (q (q (q (q (q (w 0x1bc42d40958c5a 0xc1c0e682c5012a 0xcdc22a86de812b 0x1c34235818706e6) (w 0x15141e680870232 0xc1c11280950d2e 0x1154192811c812b 0x65414183c3079a)) (q (w 0xc1c2848779041a 0x3f6162885a81cf 0x83c07e80550d2d 0x138c07b806f08d6) (w 0x89404a86b501ce 0x29c06c4055860e 0x1f1c07b81f500de 0x1abc073851509c6))) (q (q (w 0x15411284710622 0x24c00e809b013e 0x74376807b015e 0xd8445384ba803b) (w 0x138c27087970aa2 0x1f8c071405586f2 0x544088407b81e2 0x24e0f181e70342)) (q (w 0xde44c7815f1019 0x76004801c812b 0x11dc1f0409b8962 0x1c40bb81ba813f) (w 0xcf401680210046 0xb60ba81108043 0x1b04112807502b1 0xb94038c6650d32)))) (q (q (q (w 0x1fc34d4075883a 0x8a42e7407f8cd2 0x19ac16f84c703de 0xf8c23e83d50c42) (w 0x7e401640a78c42 0x227c3388577031a 0xb60ab83f90806 0x97c3c7801f058d)) (q (w 0xfc053802d0f3a 0x147426487790372 0xee42ad85550aa6 0xb6333867706f2) (w 0x178a053c1050d59 0x29c19b80210086 0x11f402786c70c5e 0x8601f80bd07c6))) (q (q (w 0x6ac05d802301f5 0x158418a404f8172 0x10c2ea8229009e 0xfc19b869d0c4a) (w 0x13843ac87070116 0x8940ac85130a36 0x8601680210d52 0x1d401080710d11)) (q (w 0x11dc330402180fe 0xcc43b188dc805b 0xee403780350aa2 0x2f41bc898f08ee) (w 0x13e0f680628087 0x37c01680430185 0x26c0108163013e 0x18434c4021803a))))) (q (q (q (q (w 0xb620e858b05ca 0x14743bc81b9098d 0x13c41dc855b0aa6 0x19ac310867706f2) (w 0x7341f1801d08fa 0x1b1c19e81ba8087 0x263c421888f0bc6 0x1c605e806f0102)) (q (w 0x28c03480610da9 0x7341f1847b00e2 0x11f402180610d32 0x227c0094043803a) (w 0x14ac0b3826d04e6 0xee4045838109de 0x1e4426487590e0e 0x56428985190a36))) (q (q (w 0x1a7434486a9044a 0x1fc01680430cce 0x12c41f1847d039a 0x27d2009c01d0042) (w 0x1be402f81d30ec2 0x1a6411280bd04f6 0x10742c582e50d82 0x6e4077402d87c2)) (q (w 0x18601180668087 0x10c026805f111d 0x13a43b1877900c2 0x156c2a885530a3a) (w 0x199432583790772 0x10e33586210cee 0xde43b380a30cb5 0x1984327806f044a)))) (q (q (q (w 0x13605e80f301aa 0x19e08f81d3131d 0x119c05a88d50591 0x139c19b8539010a) (w 0x19c05e86f91086 0xbec12f80ea80d3 0x178c1a983310666 0x1bc02f80730daa)) (q (w 0x1a6403380f300d2 0xb4021804d00ce 0xc2c15c40438962 0x1361e580a300a6) (w 0xba401180070af1 0x8b4031826d04ea 0x1f1c4be81ed03a2 0x6ac0b24007844a))) (q (q (w 0x1384264806105d2 0x1c1c00385130a32 0x1f1c030804e800f 0x1c2ad851d09d2) (w 0x10841c18381014a 0x11f402686a30846 0x199c34e8625003a 0x129c1a98128800f)) (q (w 0x194400e800700de 0xb402186890d52 0x4c00e80210962 0x8613d86f8800f) (w 0x7543e387490691 0x1adc329802103a6 0x1c334869b0082 0x1e00e84b10026))))))) (q (q (q (q (q (q (w 0xc32009c1f901d9 0x11d43374021810e 0x10e258824a805b 0x21444c78759002d) (w 0x10c112837905ca 0x1c282802d017a 0x11d43504017803a 0x8200bc007002e)) (q (w 0x44200bc017000e 0x24a016ca19135a 0x28644d6897103f2 0x3fc399803f003e) (w 0x12c435b80b100de 0x19a40e6801d08ea 0x1a6c35580070d5e 0x7340584043802e))) (q (q (w 0x8c05b84de809f 0x142c39980ab0a96 0xdf4027806f01fe 0x12c435b82250ece) (w 0x1a2c3558627039a 0x10c35884370d36 0x7400b86690082 0x1c4ee4017800e)) (q (w 0xa844494023802e 0x134c0be822506f2 0x8c3a681b70962 0xe7c00b8007003a) (w 0x45a003c007002e 0xc2412740178536 0x8e00386650d4a 0x10e01f84930aed)))) (q (q (q (w 0x7c104404f803a 0x55c3ce878f00ae 0x1c02782e5007e 0x15e02b83f6809f) (w 0x5e3c180170761 0x4cc250843d1259 0x284462405f86e6 0x100402f832b015a)) (q (w 0x144c28384e101e6 0x8940ac85150ef2 0x1262030c4b10d32 0x13ac22a83f503b6) (w 0x17c250834f04ca 0x5c258869906e6 0x1454283877900c2 0x1a6411281590a26))) (q (q (w 0x90a00bc0f30962 0x127c44f838108b2 0x1de426483f913ea 0xfc28a85190e96) (w 0x1a64112842302b2 0x5c1e886930962 0x7402786230d1a 0xa4a00bc023000e)) (q (w 0x14cc0da83c9002a 0x6f409b818b0abe 0x127c17483830702 0x1de4264875913ea) (w 0x146428d85070f5e 0x27240ac85130a2a 0x1a342588699044a 0x5c13c804f0d26))))) (q (q (q (q (w 0x7423e83e30046 0x267a00ac00706b6 0x217c003401783fa 0x2b42884015802a) (w 0xed41b6819508aa 0x12543c140238572 0xfc003801d0aee 0x113a027c015086e)) (q (w 0x127c1b98455060e 0x145428387790f72 0x3d411281590a26 0x9e435884b10d6e) (w 0x5402780210cd2 0x75a00ac007003a 0x105c4fb404f879e 0xcbc00f87bb0326))) (q (q (w 0xc241e8824f0662 0x11202fc64f006a 0x201c007813305f2 0x7c028807d06da) (w 0x3cc184824f0662 0xfc02f88e1097e 0x1c32780350b62 0x13c23b801d002a)) (q (w 0x201a007c015000e 0x16a41f9818300a2 0x210a022c30708d6 0x13e4038073015a) (w 0xcdc1a981170b9e 0x4183858b008a 0x201c056848480bf 0x45c02785e280c3)))) (q (q (q (w 0xc1c022833706a6 0x1a0c421404f8962 0x201c2ad80ad0a3a 0x11419b81171092) (w 0x11618382e5009e 0x73c40384cd14bd 0x127c04881830b4a 0x11ac2d4845507e6)) (q (w 0x174a027c225060e 0x13c1a9811700c2 0x11434c82251392 0x27425883cb00be) (w 0x5400383070002 0x262022c01d001e 0x17e429837f087a 0xbec33083791219))) (q (q (w 0x156c253822a80c3 0x18e35683bb017a 0x98c07888d900f5 0xadc2b8406781c6) (w 0x160a034c3a3052e 0xf4c2b64071806a 0x1d63a2803e80e7 0xfa03dc82d007d)) (q (w 0x250401f407d8f0e 0x2064ae803e80ff 0xfa042ca39007d 0x177c01f408b897e) (w 0x24e2be803e8123 0xfa04cc45f007d 0x51c01f409b826a 0x6e00d803e813f)))))) (q (q (q (q (q (w 0xfa050c23b007d 0x42c01f405d80ba 0xb6016803e8147 0x17a00bc017007d) (w 0x1f7c4d1403f8b4e 0x19e135806680bf 0x29614e88910761 0x29e189801f0129)) (q (w 0x2ae334800f0c09 0x1f2057c3e9065d 0x11dc02640b1819e 0x11433440b58196) (w 0x2ce0e680b2816f 0x99c1a280cd0211 0x6dc4f480b70b06 0xb5c0b040b7839a))) (q (q (w 0x2ee3ef80b984ce 0x199c2f580c50491 0x24cc15f8373070a 0x1b4408d85b2817b) (w 0x181405d8665017a 0x19dc23b8669016e 0x27a405a86710166 0x27a425a81cd036e)) (q (w 0x48a059c009039a 0xd4c2c140b7803a 0x2f625880b68177 0x1712061c02b0b59) (w 0x58413380690056 0x31605a861b008a 0x269c16982030b71 0xcdc00f806305b6)))) (q (q (q (w 0x160c03482d70056 0x11405d816104ce 0x32c05e8477016a 0xae05980b7039a) (w 0x58413380690185 0x2dc0658477016a 0x1f3a022c0b3004e 0x13c144833700e6)) (q (w 0x170404e8571078e 0x114304893306e6 0x894015895b122e 0x2f423b80b5018a) (w 0x2cc01380cb016e 0x1a402086948057 0x11dc05d81610bae 0x2f435b80b70166))) (q (q (w 0x201c05686948083 0x13c1a981170bae 0x18340208007060e 0x3d435b802701a2) (w 0x2f405984770056 0x9e00480b7016a 0x9e01384b5016d 0x9c30181c50c19)) (q (w 0x30403e402b803a 0x11600e89ce8083 0x13e2027c1c50dfd 0xac0278063804e) (w 0x7449586188057 0x1a607289a2809f 0xac013860308a2 0x1a7c0318073803a))))) (q (q (q (q (w 0xae01580730fbe 0x4c21f84450221 0x1b3c30986a1044a 0x12c400b84750cde) (w 0xac25883cf014a 0x18c039c43713ba 0x1fc0fc802c80fb 0xac03987df00fa)) (q (w 0x1ce258802a805b 0x45c14b80c90b79 0xf203ec783068a 0x1a84384837901ba) (w 0x1b3c112842300fa 0x1abc30986e50cde 0xac03989e508ea 0x2c2016c9dd005a))) (q (q (w 0xfc014407d8106 0x19bc36786a10082 0x12c403e84750112 0xb601589dd005a) (w 0x23403a80670b99 0x154c3e384bb0b62 0x29c150806f0a2a 0x194c01680010ca2)) (q (w 0x1cc33082250c06 0x9201fc0270c96 0xf4399816d0006 0x72c04a837901fe) (w 0x196c0eb84230ca2 0xb4162803f079a 0x180c32986550c3e 0x192c0398661044a)))) (q (q (q (w 0xe0138769004e 0xc015802d017d 0xc09380630007 0x9c0384003805a) (w 0x18e420c40258006 0x7e4228802d8222 0xc0128017029e 0xf44441403d8056)) (q (w 0xc0128451007a 0xc3b480b8804b 0x165a015c0270056 0x24001802b004a) (w 0xc25a801c8007 0xa012c02706b2 0x112015c4f7096a 0x49c001803d896a))) (q (q (w 0x1a2015c0250056 0xac0128451003a 0x17c01580030472 0xe015802508a2) (w 0x712012c30b02f5 0x182430682e500ca 0xc013801d0c06 0xfe258804e8057)) (q (w 0x9c301800f0ca5 0x10c439400f8006 0x7c3c882cd04be 0x184c0ac869f0a26) (w 0x186c172822508ea 0x2ac00a86090c1a 0x3c015803f0006 0x180c0008006807f)))))))) (q (q (q (q (q (q (w 0x82000c003004e 0x400180151146 0x1e41884007807e 0x15c143403f8c32) (w 0xf940a7849708a2 0xf4401f84750c26 0xc00380150c1a 0xc00a400f801e)) (q (w 0xf3200ac00f0002 0x8c0568087008e 0x170411283070492 0x245c112893306e6) (w 0x185401584b10c36 0x5430286090c1a 0x3c0008003000e 0x97c16385308003))) (q (q (w 0x7c1988335066e 0x224228869f145e 0x41428003038a 0x9c27c8000800f) (w 0x47c00586a0801f 0x1b3c04480e103d6 0x7ac42e400b8962 0x21242ad851d0f8e)) (q (w 0x19bc367800b066e 0x216c0cf850508ea 0x1c25880170006 0x2e00780010112) (w 0x2c228803b0059 0x40448007002e 0x1a7c282400b801e 0x2c172841f05de)))) (q (q (q (w 0x2e00780010006 0x28740ae811b0b79 0x11d44f2866f0d42 0xc005885f0a0a) (w 0xcc2001c00f0002 0x2041f28057092e 0x4044800308a2 0x2c1e88007001e)) (q (w 0x9c04f86528007 0x3a001c0010006 0x28c0008003049a 0x60008003001e) (w 0x2001c4f7096a 0x9343764007807a 0x425a80070006 0x24ac043808e8007))) (q (q (w 0x9c30c860308de 0x1e001801d0002 0x2241118077008d 0x11bc33a85fd00da) (w 0x4003810d0006 0x1c00180630146 0x60048001096a 0xe000805d0dd9)) (q (w 0x400183cf0141 0x34c04c80008007 0x2001c0010006 0x8cc00040078346) (w 0x3e45780008017 0x200ac1af0001 0x31c000401d81a6 0x9e10b80008047))))) (q (q (q (q (w 0x2015c21b0001 0x874000402d8432 0xf64d080008077 0x201fc2130001) (w 0x8540004041846a 0x11617e80008087 0x2023c07b0001 0x23b4000404f88d2)) (q (w 0x1764af800080af 0x202fc45b0001 0x21400040638c56 0x19e202800080cb) (w 0x2034c5890001 0x24400040338066 0x1be23f800080db 0x2038c1c70001))) (q (q (w 0x1684000400d801a 0x1d6049800080e7 0x203bc09b0001 0xa04000407b8eaa) (w 0x1ae035800080fb 0x200dc01b0001 0x6a4000407f8142 0x63a780008103)) (q (w 0x277400183cd0139 0xf3427b85448107 0x442042c0030106 0x21400b803d0026) (w 0x7401d40858106 0x20e0418081010a 0x15407c801f00e1 0x2b44f3817d0e9a)))) (q (q (q (w 0x20c007804500a2 0x1ca02ac9dd0e26 0x1564ee8055079a 0xe7c02a81130035) (w 0x3416280208037 0x15600d84f70043 0x25cc2de857300c5 0x4e00b84750026)) (q (w 0x25c08881f90c01 0x15200bc017007a 0xd7a009c01b0026 0x154421387630882) (w 0xde449988510276 0x279435086cf051a 0x20c25884750a0a 0x1541e7807f0026))) (q (q (w 0x6c0108009086e 0x3c17b401380d6 0xfc41e83aa8037 0x19842cc864e8043) (w 0x194401c865b0bd2 0xfe028830c8073 0x77a02ac13f0025 0x144088804b0ce6)) (q (w 0x1dc00780270016 0x20403280270312 0xb1400683cf00da 0x152005c00f00aa) (w 0xf3c01f400d80ca 0x340058003008e 0x2e25980128007 0x6b403784490041)))))) (q (q (q (q (q (w 0xc1e6805509ee 0x13dc034400b8016 0x4a005c0550016 0x2e005800d896a) (w 0xc1e684f70ab9 0xf0a001c00d0016 0xb425b84a90616 0xc2c1a180da8017)) (q (w 0xb400584b30b06 0x15aa005c003050a 0x1dcc13789e106f6 0xbec1e387890e46) (w 0x12a401483c30756 0xb401984b70002 0x60b5800b050a 0xdf422e862d10ed))) (q (q (w 0x1ee424f847303da 0x166c12280390152 0x15b43d7851d0a96 0x278414684110ade) (w 0x1c8c3b9826f0846 0x1df400084b313c6 0xa14016821f0066 0xec004816b0016)) (q (w 0x414280148003 0x2e00186410003 0x2782006c01d0001 0x1e2439187731172) (w 0xcc419a833704be 0x3c000805100b2 0x3600684b30016 0x1c8c3b9836713c1)))) (q (q (q (w 0xa41e3877d13c6 0x10c00e80670aba 0xa14005800f0002 0xcd2005c009001a) (w 0xfbc006c05100b2 0x2c009c4190aba 0x60008003050a 0x11441e8800f0831)) (q (w 0x35c001800100f2 0x236a000c0030002 0x3c1e880030022 0x6c005c00304ce) (w 0x193c49986528023 0x15ec23b865b0cc2 0xb410f800b0022 0x1c02e84b500be))) (q (q (w 0x3c1e8808b0222 0x1e01e80030002 0x1a005c4390e79 0x11dc00240078012) (w 0x14402c8331000b 0x16c0a24007800e 0x1c001803b00a6 0x444020802a801f)) (q (w 0xc00285828023 0xc3228010800b 0x1eec19a4011800e 0xcc02d80530832) (w 0x1c00084b100ee 0x26d400f80628037 0x198432885e90c9e 0x11dc4ec81110cb6))))) (q (q (q (q (w 0x4400d8645003f 0x1c00180010962 0x1c03d8005001e 0x143208002800b) (w 0x10643dd800c801f 0x1c00284b100ee 0x8c00f400d8002 0xc258800d0c8a)) (q (w 0x1c002801d001e 0x184057400d8002 0x194432786530932 0x15c25a8477006a) (w 0x2b4258807700ea 0xdfc00583668023 0x198432885e90c9e 0x4423b89d90cb6))) (q (q (w 0x3c00e800d0046 0x42588005015a 0x1600480070006 0xc000826702dd) (w 0x268c01b80e8800f 0x268a004c01902d2 0x38c0248009005e 0xebc24683f30662)) (q (w 0x79418582650786 0x4201803102de 0x1c13782a50006 0x12c403e8015047e) (w 0xf40888005009a 0x1402280030002 0x164432804e800f 0x14000804300a2)))) (q (w 0x4c0014009800e 0x940028009000e 0x1062002c0050002 0x1422889a3002e) (w 0x3580030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h73 h95 h107 h111 h119 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1436,Z2681,(R Z3963 u23 23)⟩,⟨(R u107 Z548 107),(R u98 Z1837 98),(R u59 Z3074 59),Z4093⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z2091 107),Z3572,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2341,Z3832,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,(R u32 Z1501 32),Z2753,Z3985⟩,⟨Z611,(R (R Z1901 u69 69) u97 97),(R (R Z3200 u61 61) u64 64),Z4127⟩,⟨Z807,(R u98 Z2158 98),Z3632,Z807⟩,⟨Z1265,Z2375,Z3877,Z1265⟩⟩,⟨⟨(R Z402 u88 88),(R u32 (R u24 Z1617 24) 32),(R u59 Z2926 59),(R Z4028 u23 23)⟩,⟨(R u73 Z645 73),(R u98 Z1950 98),Z3323,Z4148⟩,⟨(R u82 Z906 82),(R Z2247 u43 43),Z3706,(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),(R u128 Z2478 128),(R Z3915 u8 8),(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z486 73),(R Z1770 u43 43),Z2994,Z4049⟩,⟨Z713,Z2016,Z3460,Z713⟩,⟨(R u82 Z1000 82),(R (R Z2299 u47 47) u61 61),Z3774,(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3938,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z1447,(R Z2699 u120 120),Z3969⟩,⟨(R u107 Z557 107),Z1852,Z3085,Z4104⟩,⟨Z778,(R u107 (R u73 Z2103 73) 107),Z3591,Z778⟩,⟨(R u82 Z1120 82),Z2357,Z3850,(R u82 Z1120 82)⟩⟩,⟨⟨Z335,Z1510,Z2787,Z4007⟩,⟨Z616,(R u34 Z1910 34),(R u128 Z3216 128),Z4132⟩,⟨Z814,(R u107 Z2200 107),Z3641,Z814⟩,⟨(R u73 Z1273 73),Z2379,(R Z3895 u8 8),(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u34 (R u1 Z1666 1) 34),Z2958,(R Z4033 u23 23)⟩,⟨(R u73 Z651 73),(R (R Z1979 u47 47) u55 55),Z3335,Z4153⟩,⟨(R u82 Z912 82),(R u107 Z2254 107),Z3738,(R u82 Z912 82)⟩,⟨(R u82 Z1331 82),Z2512,Z3919,(R u82 Z1331 82)⟩⟩,⟨⟨Z497,(R (R Z1795 u67 67) u97 97),Z3001,Z4056⟩,⟨Z719,(R u56 Z2028 56),Z3467,Z719⟩,⟨(R Z1021 u88 88),Z2311,Z3803,(R Z1021 u88 88)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2623,Z3944,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3974⟩,⟨Z588,Z1868,(R u128 Z3114 128),Z4108⟩,⟨Z784,(R u34 Z2119 34),Z3613,Z784⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2362,Z3857,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1532,(R u56 Z2871 56),(R Z4017 u23 23)⟩,⟨Z621,(R u98 Z1936 98),(R u128 (R u127 Z3291 127) 128),Z4136⟩,⟨(R Z826 u96 96),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3663,(R Z826 u96 96)⟩,⟨Z1288,Z2446,(R Z3901 u8 8),Z1288⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u34 (R Z1729 u2 2) 34),(R Z2962 u123 123),Z4040⟩,⟨Z660,Z1997,Z3343,Z4159⟩,⟨Z948,(R u107 Z2258 107),Z3758,Z948⟩,⟨(R u59 Z1350 59),(R (R Z2539 u81 81) u97 97),Z3926,(R u59 Z1350 59)⟩⟩,⟨⟨Z517,(R u34 Z1803 34),(R u63 (R u59 Z3023 59) 63),Z4060⟩,⟨Z723,Z2044,Z3493,Z723⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z2328 u111 111) u125 125),Z3813,(R (R Z1046 u22 22) u23 23)⟩,⟨(R u32 Z1401 32),(R (R Z2641 u119 119) u123 123),Z3951,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z604,Z1881,(R Z3121 u123 123),Z4113⟩,⟨(R u32 Z793 32),(R u98 Z2148 98),Z3617,(R u32 Z793 32)⟩,⟨(R Z1259 u9 9),Z2368,Z3868,(R Z1259 u9 9)⟩⟩,⟨⟨Z386,Z1545,(R u59 Z2914 59),(R Z4024 u23 23)⟩,⟨Z632,(R u98 Z1943 98),Z3317,Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),Z2236,Z3684,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1303 18),(R (R Z2459 u47 47) u64 64),(R Z3908 u8 8),(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1740 98),Z2972,Z4044⟩,⟨Z694,(R (R Z2010 u111 111) u119 119),Z3427,Z4166⟩,⟨(R (R Z964 u67 67) u81 81),Z2275,Z3763,(R (R Z964 u67 67) u81 81)⟩,⟨Z1370,(R u34 (R u18 Z2561 18) 34),Z3933,Z1370⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z1827 98),(R u63 (R u59 Z3036 59) 63),Z4079⟩,⟨(R (R Z748 u31 31) u47 47),(R Z2058 u120 120),Z3521,(R (R Z748 u31 31) u47 47)⟩,⟨Z1064,Z2332,Z3828,Z1064⟩,⟨Z1424,Z2647,Z3956,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1440,Z2682,Z3964⟩,⟨(R u73 Z550 73),(R u98 Z1838 98),(R u59 Z3075 59),Z4097⟩,⟨(R (R Z775 u95 95) u111 111),(R u107 Z2093 107),Z3579,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),Z2343,Z3847,(R u82 Z1108 82)⟩⟩,⟨⟨Z318,(R u32 Z1503 32),(R u56 Z2755 56),Z3993⟩,⟨Z612,(R (R Z1903 u69 69) u97 97),(R (R Z3201 u61 61) u64 64),Z4128⟩,⟨Z808,(R u98 Z2160 98),Z3633,Z808⟩,⟨(R u73 Z1267 73),Z2376,Z3878,(R u73 Z1267 73)⟩⟩,⟨⟨(R Z403 u88 88),(R u32 (R u24 Z1620 24) 32),(R u59 Z2928 59),(R Z4029 u23 23)⟩,⟨Z647,Z1955,Z3325,Z4149⟩,⟨(R u82 Z907 82),(R u107 Z2250 107),Z3726,(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),(R u128 Z2480 128),(R Z3916 u8 8),(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z488 73),(R u107 Z1777 107),Z2995,Z4051⟩,⟨Z715,(R u56 Z2017 56),Z3462,Z715⟩,⟨(R u82 Z1010 82),(R (R Z2300 u47 47) u61 61),Z3794,(R u82 Z1010 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2594,Z3939,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2700,Z3971⟩,⟨Z565,Z1854,(R Z3097 u64 64),Z4105⟩,⟨(R u32 Z780 32),(R u107 (R u73 Z2106 73) 107),Z3595,(R u32 Z780 32)⟩,⟨Z1167,Z2358,Z3852,Z1167⟩⟩,⟨⟨Z336,(R u32 Z1513 32),Z2788,Z4011⟩,⟨Z617,(R u34 Z1916 34),(R u128 Z3217 128),Z4133⟩,⟨Z816,(R u107 Z2205 107),Z3642,Z816⟩,⟨Z1274,Z2380,(R Z3896 u8 8),Z1274⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z654,(R (R Z1982 u47 47) u55 55),Z3337,Z4155⟩,⟨(R u82 Z914 82),(R u107 Z2255 107),Z3739,(R u82 Z914 82)⟩,⟨(R u82 Z1332 82),Z2525,(R Z3922 u23 23),(R u82 Z1332 82)⟩⟩,⟨⟨Z498,Z1799,Z3016,Z4057⟩,⟨Z720,Z2039,Z3488,Z720⟩,⟨Z1023,(R (R Z2323 u111 111) u125 125),Z3806,Z1023⟩,⟨Z1394,Z2624,Z3945,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1478,(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨Z590,Z1874,(R u128 Z3115 128),Z4109⟩,⟨(R u32 Z787 32),(R u34 Z2125 34),Z3614,(R u32 Z787 32)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2363,Z3860,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z380,Z1533,(R u56 (R u24 Z2875 24) 56),(R Z4018 u23 23)⟩,⟨Z622,(R u98 Z1937 98),(R u128 (R u127 Z3293 127) 128),Z4138⟩,⟨(R Z828 u96 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3665,(R Z828 u96 96)⟩,⟨(R u18 Z1290 18),Z2448,(R Z3902 u8 8),(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨(R u73 Z663 73),(R (R Z2005 u111 111) u119 119),Z3385,Z4160⟩,⟨Z950,(R u107 Z2259 107),Z3759,Z950⟩,⟨(R u59 Z1351 59),(R u34 (R u18 Z2551 18) 34),Z3928,(R u59 Z1351 59)⟩⟩,⟨⟨Z518,(R u34 Z1813 34),(R u63 (R u59 Z3025 59) 63),Z4062⟩,⟨Z724,Z2046,Z3495,Z724⟩,⟨Z1051,Z2329,Z3823,Z1051⟩,⟨(R u32 Z1406 32),(R (R Z2642 u119 119) u123 123),Z3952,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨Z289,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨Z606,Z1886,Z3177,Z4124⟩,⟨(R u32 Z796 32),(R u98 Z2151 98),Z3618,(R u32 Z796 32)⟩,⟨(R Z1260 u9 9),Z2370,Z3873,(R Z1260 u9 9)⟩⟩,⟨⟨Z392,Z1546,(R u59 Z2915 59),(R Z4025 u23 23)⟩,⟨Z633,(R u98 Z1944 98),Z3318,Z4142⟩,⟨(R u18 (R u1 Z840 1) 18),Z2240,Z3686,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1306 18),(R (R Z2460 u47 47) u64 64),(R Z3909 u8 8),(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1742 98),Z2978,Z4045⟩,⟨Z703,Z2011,Z3434,Z4167⟩,⟨(R (R Z966 u67 67) u81 81),Z2276,Z3764,(R (R Z966 u67 67) u81 81)⟩,⟨Z1375,(R u98 (R u82 Z2577 82) 98),Z3934,Z1375⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1828 98),(R u59 (R Z3042 u43 43) 59),Z4083⟩,⟨(R (R Z749 u31 31) u47 47),Z2064,Z3524,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2333,Z3829,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1428,(R u56 Z2652 56),Z3958,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1442 u96 96),Z2683,Z3965⟩,⟨(R u107 (R u73 Z551 73) 107),(R u98 Z1839 98),(R u59 Z3079 59),Z4099⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 (R u73 Z2094 73) 107),Z3582,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2345,Z3848,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1504 32),(R u56 Z2767 56),Z3997⟩,⟨Z613,(R (R Z1904 u69 69) u97 97),(R u128 Z3214 128),Z4130⟩,⟨Z810,Z2166,Z3635,Z810⟩,⟨Z1268,Z2377,Z3879,Z1268⟩⟩,⟨⟨(R Z404 u88 88),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2946,(R Z4031 u23 23)⟩,⟨Z648,Z1958,Z3327,Z4150⟩,⟨(R u82 Z909 82),(R u107 Z2252 107),Z3733,(R u82 Z909 82)⟩,⟨(R u82 Z1328 82),(R Z2483 u111 111),(R Z3917 u8 8),(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 Z489 73),(R u107 Z1780 107),Z2997,Z4053⟩,⟨Z716,(R u56 Z2019 56),Z3463,Z716⟩,⟨(R u82 Z1011 82),(R (R Z2302 u47 47) u61 61),Z3800,(R u82 Z1011 82)⟩,⟨(R Z1391 u123 123),(R u59 Z2596 59),Z3940,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3972⟩,⟨Z575,Z1866,(R u128 Z3109 128),Z4106⟩,⟨Z781,(R u73 Z2109 73),Z3596,Z781⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2359,Z3854,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z346,(R u32 Z1516 32),Z2789,Z4013⟩,⟨Z618,(R u34 Z1922 34),Z3222,Z4134⟩,⟨Z818,(R u107 Z2211 107),Z3644,Z818⟩,⟨(R u73 Z1277 73),Z2381,(R Z3897 u8 8),(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨(R u73 Z656 73),(R (R Z1983 u47 47) u55 55),Z3339,Z4156⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z2256 107),Z3741,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1341,(R (R Z2537 u81 81) u97 97),Z3923,Z1341⟩⟩,⟨⟨(R Z511 u66 66),(R u34 Z1801 34),Z3017,Z4058⟩,⟨Z721,Z2041,Z3489,Z721⟩,⟨Z1043,(R (R Z2325 u111 111) u125 125),Z3808,Z1043⟩,⟨(R u32 Z1395 32),Z2630,Z3947,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1481,Z2736,Z3976⟩,⟨Z594,Z1877,(R u128 Z3116 128),Z4111⟩,⟨(R u32 Z789 32),(R u34 Z2126 34),Z3615,(R u32 Z789 32)⟩,⟨Z1235,Z2364,Z3861,Z1235⟩⟩,⟨⟨Z383,Z1534,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4020 u23 23)⟩,⟨Z626,(R u98 Z1938 98),(R u128 (R u127 Z3296 127) 128),Z4139⟩,⟨(R Z829 u96 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3680,(R Z829 u96 96)⟩,⟨(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),(R Z3904 u8 8),(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1736 98),Z2965,Z4042⟩,⟨Z671,(R (R Z2008 u111 111) u119 119),Z3417,Z4161⟩,⟨Z952,Z2262,Z3761,Z952⟩,⟨(R u59 Z1357 59),(R u34 (R u18 Z2557 18) 34),Z3930,(R u59 Z1357 59)⟩⟩,⟨⟨Z529,(R u34 Z1814 34),(R u63 (R u59 Z3029 59) 63),Z4063⟩,⟨Z726,Z2052,Z3496,Z726⟩,⟨Z1053,Z2330,Z3826,Z1053⟩,⟨(R u32 Z1413 32),(R (R Z2645 u119 119) u123 123),Z3954,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z3981 u23 23)⟩,⟨Z607,Z1892,(R (R Z3198 u61 61) u64 64),Z4125⟩,⟨Z804,(R u98 Z2154 98),Z3619,Z804⟩,⟨Z1262,Z2371,Z3874,Z1262⟩⟩,⟨⟨(R Z400 u88 88),(R Z1548 u96 96),(R u59 Z2916 59),(R Z4026 u23 23)⟩,⟨Z634,(R u98 Z1948 98),Z3319,Z4144⟩,⟨(R u18 Z887 18),Z2241,Z3688,(R u18 Z887 18)⟩,⟨(R u82 Z1316 82),(R u128 Z2473 128),(R Z3912 u8 8),(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z455 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4047⟩,⟨Z707,Z2013,Z3439,Z707⟩,⟨(R u82 Z998 82),Z2294,Z3767,(R u82 Z998 82)⟩,⟨Z1381,(R u98 (R u82 Z2583 82) 98),Z3935,Z1381⟩⟩,⟨⟨(R u107 (R u73 Z542 73) 107),(R u98 Z1829 98),Z3071,Z4085⟩,⟨(R Z772 u111 111),Z2070,Z3553,(R Z772 u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2335,Z3830,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1429,(R u56 Z2664 56),Z3959,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z1446 u96 96),(R Z2696 u120 120),Z3967⟩,⟨(R u107 (R u73 Z554 73) 107),(R u98 Z1841 98),(R u59 Z3081 59),Z4101⟩,⟨Z777,(R u107 Z2102 107),Z3589,Z777⟩,⟨(R u82 Z1119 82),Z2356,Z3849,(R u82 Z1119 82)⟩⟩,⟨⟨Z334,Z1507,(R Z2778 u22 22),Z3999⟩,⟨Z614,Z1905,(R u128 Z3215 128),Z4131⟩,⟨Z812,(R u107 Z2198 107),Z3639,Z812⟩,⟨(R u73 Z1271 73),Z2378,Z3881,(R u73 Z1271 73)⟩⟩,⟨⟨(R Z405 u88 88),(R u34 (R u1 Z1663 1) 34),Z2947,(R Z4032 u23 23)⟩,⟨(R u73 Z650 73),Z1971,Z3328,Z4151⟩,⟨(R u82 Z910 82),(R u107 Z2253 107),Z3735,(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z2488,Z3918,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z492 73),(R u107 Z1789 107),Z2998,Z4055⟩,⟨Z718,(R u56 Z2025 56),Z3464,Z718⟩,⟨(R u82 Z1012 82),Z2307,Z3801,(R u82 Z1012 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u59 Z2602 59),(R Z3943 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3973⟩,⟨Z587,Z1867,(R u128 Z3110 128),Z4107⟩,⟨(R u32 Z783 32),Z2117,Z3604,(R u32 Z783 32)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2361,Z3855,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1525 u22 22),(R Z2805 u120 120),Z4015⟩,⟨Z620,(R u98 Z1932 98),(R Z3228 u125 125),Z4135⟩,⟨Z821,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3651,Z821⟩,⟨(R u73 Z1280 73),Z2435,(R (R Z3900 u8 8) u23 23),(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 Z1720 34),(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R u73 Z657 73),(R (R Z1984 u47 47) u55 55),Z3341,Z4157⟩,⟨Z917,(R u107 Z2257 107),Z3756,Z917⟩,⟨(R u59 Z1345 59),(R (R Z2538 u81 81) u97 97),Z3924,(R u59 Z1345 59)⟩⟩,⟨⟨Z512,(R u34 Z1802 34),(R u63 (R u59 Z3019 59) 63),Z4059⟩,⟨Z722,Z2042,Z3491,Z722⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z2326 u111 111) u125 125),Z3809,(R (R Z1044 u22 22) u23 23)⟩,⟨(R u32 Z1400 32),Z2636,Z3949,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1495 u95 95) u125 125),Z2745,Z3978⟩,⟨Z601,Z1880,Z3117,Z4112⟩,⟨Z790,(R u98 Z2145 98),Z3616,Z790⟩,⟨Z1236,Z2365,Z3866,Z1236⟩⟩,⟨⟨Z384,Z1536,Z2912,(R Z4022 u23 23)⟩,⟨Z628,(R u98 Z1942 98),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4140⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3682,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1299 18),(R (R Z2458 u47 47) u64 64),(R Z3906 u8 8),(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1739 98),Z2966,Z4043⟩,⟨Z690,(R (R Z2009 u111 111) u119 119),Z3424,Z4165⟩,⟨Z961,Z2267,Z3762,Z961⟩,⟨(R Z1362 u31 31),(R u34 (R u18 Z2560 18) 34),Z3931,(R Z1362 u31 31)⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),(R u98 Z1826 98),(R u63 (R u59 Z3031 59) 63),Z4064⟩,⟨(R (R Z747 u31 31) u47 47),Z2055,Z3517,(R (R Z747 u31 31) u47 47)⟩,⟨Z1058,Z2331,Z3827,Z1058⟩,⟨(R Z1418 u20 20),(R (R Z2646 u119 119) u123 123),Z3955,(R Z1418 u20 20)⟩⟩⟩,⟨⟨⟨Z300,Z1500,(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨Z610,(R (R Z1900 u69 69) u97 97),(R (R Z3199 u61 61) u64 64),Z4126⟩,⟨Z805,(R u98 Z2157 98),Z3620,Z805⟩,⟨(R u73 Z1264 73),Z2374,Z3875,(R u73 Z1264 73)⟩⟩,⟨⟨Z401,(R Z1552 u96 96),Z2922,(R Z4027 u23 23)⟩,⟨Z638,(R u98 Z1949 98),Z3321,Z4147⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2242,Z3697,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨(R u82 Z1319 82),(R u128 Z2477 128),(R Z3913 u8 8),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1746,Z2992,Z4048⟩,⟨Z709,(R u56 Z2014 56),Z3452,Z709⟩,⟨(R u82 Z999 82),(R (R Z2297 u47 47) u61 61),Z3773,(R u82 Z999 82)⟩,⟨(R Z1388 u95 95),(R u98 (R u82 Z2586 82) 98),Z3937,(R Z1388 u95 95)⟩⟩,⟨⟨(R u107 Z545 107),(R u98 Z1836 98),(R u59 Z3073 59),Z4091⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2088 u9 9) u43 43),Z3560,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2339,Z3831,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1430,(R Z2671 u20 20),Z3960,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
