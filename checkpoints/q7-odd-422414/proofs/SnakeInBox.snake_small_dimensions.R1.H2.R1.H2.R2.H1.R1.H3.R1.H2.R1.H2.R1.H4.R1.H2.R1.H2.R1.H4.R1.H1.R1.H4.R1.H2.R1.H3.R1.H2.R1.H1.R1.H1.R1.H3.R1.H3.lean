import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 1482921) (lf 125358554317000) (lf 130307900137643)) (node (node (lf 43433863553039) (lf 138549069316126) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 936862535504150670) (lf 1892567)) (node (node (lf 29139004497941) (lf 12482986042) (lf 29139004497941) (lf 29139004497941)) (lf 133603213615283) (lf 16443416725) (lf 3293461)) (node (node (lf 18144022454287) (lf 15369764960) (lf 18144022454287) (lf 18144022454287)) (lf 3959840811) (lf 1843297) (lf 3342675))) (node (node (node (lf 4764852231) (lf 13825064984) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 4899528713) (lf 8855504637150434525356)) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (lf 1360112928808026126) (lf 123709085573325) (lf 136904835801273)) (node (node (lf 47832447049751) (lf 15369502784) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3309861)) (node (node (lf 18144022470681) (lf 16644874360) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311925) (lf 133606435250403) (lf 3514795))) (node (node (node (lf 9740205152083657170950) (lf 102265050841116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653543) (lf 50033081294923) (lf 1990771)) (node (node (lf 82209907429036952849072136) (lf 11677491246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 8855446076609906966728) (lf 8389369917)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 136904298930377) (lf 3277107)) (node (node (lf 35736342700049) (lf 138554706460786) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 1612345848116068390) (lf 3441009))) (node (node (node (lf 13624369291) (lf 95668115193886) (lf 13624369291) (lf 13624369291)) (lf 129204361732267) (lf 14832738507) (lf 139104933028083)) (node (node (lf 1812111379) (lf 113261912113206) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 7852433491) (lf 3285391)) (node (node (lf 837755303000948874) (lf 126458199326806) (lf 837755303000948874) (lf 837755303000948874)) (lf 35737953443865) (lf 51133398229021) (lf 3522881)) (node (lf 1008911880453062800) (lf 106115490054320) (lf 136905372803303) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 47834057990151) (lf 129758144315562)) (node (node (lf 43432789794823) (lf 12215148598) (lf 43432789794823) (lf 43432789794823)) (lf 11611234445) (lf 1712209) (lf 2039929)) (node (node (lf 116560313360530) (lf 126456320278586) (lf 116560313360530) (lf 116560313360530)) (lf 6863008549520194945170) (lf 1540279456911474758) (lf 3522841)) (node (node (lf 1288047087694594062) (lf 133055940280416) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 103916399648923) (lf 1585320401323098144) (lf 3473751))) (node (node (node (lf 11208302727) (lf 827416) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 7047159881) (lf 1657386792527921232)) (node (node (lf 113810124955783) (lf 15704809578) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688294) (lf 132505178595529) (lf 1024091)) (node (node (lf 118208171532423) (lf 133053792796736) (lf 118208171532423) (lf 118208171532423)) (lf 12685090997) (lf 66526963769429) (lf 3309863)) (node (node (lf 18144022437905) (lf 131956831289446) (lf 18144022437905) (lf 18144022437905)) (lf 95509714816837451367415836) (lf 827491) (lf 3342691))) (node (node (node (lf 2885787659) (lf 117658213859356) (lf 2885787659) (lf 2885787659)) (lf 12416589993) (lf 129206509478091) (lf 7718199347)) (node (node (lf 97317584773263) (lf 123156980039726) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 1728595) (lf 139104664395965)) (node (node (lf 32437673615371) (lf 13825253454) (lf 32437673615371) (lf 32437673615371)) (lf 828762948696850582) (lf 51133398278171) (lf 3359031)) (node (lf 88521357631633) (lf 139100905906333) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 10603749406) (lf 42333143965709) (lf 42333143965709)) (lf 129205167055019) (lf 14027432077) (lf 139104933028053)) (node (node (lf 3422740499) (lf 12214640694) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 5973385237) (lf 3449251)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719541) (lf 68725987057741) (lf 3227973)) (node (lf 811043) (lf 581699) (lf 136905372803241) (lf 9663873040)))) (node (node (node (node (lf 1335443) (lf 10469212184) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 127007486189767) (lf 110016824868412175078228012)) (node (node (lf 96216999387275) (lf 12886237248) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 62127843434569) (lf 1693419988130136120)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 4094074931) (lf 119311441748119) (lf 3440927)) (node (node (lf 88521357615247) (lf 15436914790) (lf 88521357615247) (lf 88521357615247)) (lf 103366643826842) (lf 123709890961569) (lf 3359067))) (node (node (node (lf 13355835527) (lf 16107044888) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 14564270279) (lf 132507057856721)) (node (node (lf 7600770206283894702214) (lf 16241680498) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1450033) (lf 132505178595473) (lf 942139)) (node (node (lf 963870386419851398) (lf 14362001475) (lf 963870386419851398) (lf 963870386419851398)) (lf 16443220149) (lf 66526963769369) (lf 3309867)) (node (node (lf 53328528793617) (lf 131957099724906) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472891) (lf 1876195) (lf 3506535))) (node (node (node (lf 5033287691) (lf 126454307012636) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 1679437) (lf 16309313747)) (node (node (lf 6493974569610265067656) (lf 128654538260526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 63228026216531) (lf 139104597278908)) (node (node (lf 87421711769747) (lf 131955220676686) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 6107586587) (lf 3522871)) (node (lf 123705863954577) (lf 1441187618913452080) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633859947400709554314) (lf 1695823) (lf 9150688575524852891828)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 14564368595) (lf 3211529)) (node (node (lf 103914386186381) (lf 1876058) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184565) (lf 123709890928797) (lf 3293511)) (node (lf 1859747) (lf 696397) (lf 9150634525732254580904) (lf 95667175669776)))) (node (node (node (node (lf 1543577607) (lf 12214255640) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 139104127639757)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 25841409253391) (lf 62128917192781) (lf 16712114361)) (node (node (lf 47830433718279) (lf 117660629778496) (lf 47830433718279) (lf 47830433718279)) (lf 7852204085) (lf 1777753) (lf 3178789)) (node (node (lf 87971601793166) (lf 16108003440) (lf 87971601793166) (lf 87971601793166)) (lf 1548349) (lf 123709823778976) (lf 3375457))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 3288670217) (lf 15638143177) (lf 132506990739664)) (node (node (lf 7600842271574514024582) (lf 16912769148) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446959) (lf 132506252353737) (lf 13946297028757492023354)) (node (node (lf 84628054252200188107210760) (lf 15704342595) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828646) (lf 123709622509769) (lf 3457327)) (node (node (lf 53328528777241) (lf 133057014022256) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 1892455) (lf 3244397))) (node (node (node (lf 10403045515) (lf 136349911810076) (lf 10403045515) (lf 10403045515)) (lf 58827831894059) (lf 5436448781) (lf 2007157)) (node (node (lf 7674638256168252850312) (lf 138550143057966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 133604958691475) (lf 3162371)) (node (node (lf 102814874558603) (lf 14362034262) (lf 102814874558603) (lf 102814874558603)) (lf 31339772715033) (lf 53332555817045) (lf 3408193)) (node (lf 123708011454621) (lf 11806208974138999439392) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 25839664226315) (lf 128653464518686) (lf 25839664226315) (lf 25839664226315)) (lf 3020251149) (lf 1504245711217672206) (lf 2039991)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 16443449557) (lf 3244303)) (node (node (lf 8117414157133615939732) (lf 16241279066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120780456) (lf 139103053717661) (lf 3457359)) (node (lf 1384611) (lf 1876169) (lf 7315742795) (lf 9664225296))))) (node (node (node (node (node (lf 155659) (lf 15369109520) (lf 155659) (lf 155659)) (lf 1876137) (lf 1630279) (lf 129207851638955)) (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 114363102478478) (lf 1892535)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 102816619585683) (lf 1761367) (lf 3375385)) (node (node (lf 17044242358287) (lf 126458870415456) (lf 17044242358287) (lf 17044242358287)) (lf 3959840795) (lf 53332555800657) (lf 3359063))) (node (node (node (lf 2617434119) (lf 14362001432) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 5973352521) (lf 9298226494919463764140)) (node (node (lf 113810124955787) (lf 15435874339) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510375) (lf 132505178595533) (lf 1121530463204868280)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (lf 12416622771) (lf 53332287348761) (lf 3326245)) (node (node (lf 18144022470673) (lf 16912449637) (lf 18144022470673) (lf 18144022470673)) (lf 35738221912093) (lf 1053968771944571042) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 12416524455) (lf 58829979639883) (lf 7852679267)) (node (node (lf 97316511015053) (lf 113261375242286) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446929) (lf 8265082710607389065360) (lf 68727329366077)) (node (node (lf 50029859676187) (lf 117661569302606) (lf 50029859676187) (lf 50029859676187)) (lf 12416639155) (lf 1008925627905638600) (lf 3309875)) (node (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472877) (lf 1612345298024710182) (lf 3457393))) (node (node (node (lf 13624500363) (lf 100066161770526) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 15906480331) (lf 139104664576213)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 5704933397) (lf 3293443)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 68725718605853) (lf 3547567)) (node (lf 319523) (lf 106115490054304) (lf 132506789404873) (lf 3342715)))) (node (node (node (node (lf 1335431) (lf 133050571571216) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 98530627489893313900199942) (lf 1062978719843958954)) (node (node (lf 43433863667727) (lf 12482723875) (lf 43433863667727) (lf 43433863667727)) (lf 15906218155) (lf 53331750412365) (lf 66527500640313)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 1540279456911474710) (lf 3244315)) (node (node (lf 1288047087694561294) (lf 136354475212896) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103916399583387) (lf 1585320401323032608) (lf 3490135))) (node (node (node (lf 13355786375) (lf 1875992) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 5973286921) (lf 1657386792527921200)) (node (node (lf 113811198697607) (lf 16107044899) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 114912858284177) (lf 1024059)) (node (node (lf 118209782210711) (lf 136352327729216) (lf 118209782210711) (lf 118209782210711)) (lf 12416622741) (lf 53332287332377) (lf 3326247)) (node (node (lf 35736342749209) (lf 133056342933606) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 860261) (lf 3359079))) (node (node (node (lf 5033271307) (lf 10469720092) (lf 5033271307) (lf 5033271307)) (lf 11879653513) (lf 129206509461643) (lf 16443662563)) (node (node (lf 114909770817679) (lf 11677769774) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783081) (lf 50033618231379) (lf 139104127525053)) (node (node (lf 50029859659787) (lf 15369617486) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 6241869899) (lf 3424567)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 15504007367) (lf 3178869))) (node (node (node (lf 9887797121271134789642) (lf 113260301500446) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204361715851) (lf 15906611405) (lf 139104933028021)) (node (node (lf 5570224147) (lf 15369420854) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320592) (lf 7852499029) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 138552827412566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 53332555702301) (lf 3293509)) (node (lf 1368227) (lf 614467) (lf 132506789159081) (lf 85771570872336)))) (node (node (node (node (lf 89070240874630) (lf 10603446296) (lf 89070240874630) (lf 89070240874630)) (lf 30239724199943) (lf 113812943986823) (lf 139104396091627)) (node (node (lf 113809185431691) (lf 1335363) (lf 113809185431691) (lf 113809185431691)) (lf 15906349229) (lf 62128917192783) (lf 1693419987324829752)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 3557187605) (lf 118211661586583) (lf 3473695)) (node (node (lf 88521357582479) (lf 15704342629) (lf 88521357582479) (lf 88521357582479)) (lf 103366643761306) (lf 123709890896033) (lf 3391835))) (node (node (node (lf 11208417415) (lf 16241279000) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 15638012103) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 16643981347) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622125) (lf 132506252353741) (lf 876635)) (node (node (lf 48929945346057) (lf 737347) (lf 48929945346057) (lf 48929945346057)) (lf 1499191) (lf 103972048106303450790821912) (lf 3326251)) (node (node (lf 53330676293663) (lf 133056611369066) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 1908965) (lf 3539303))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 8560118009301034123400) (lf 6241755211) (lf 16309313715)) (node (node (lf 7674566190327676371080) (lf 131953073193006) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607919) (lf 50033618214931) (lf 139104060407996)) (node (node (lf 87421711769739) (lf 133054732320846) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558569) (lf 6107521051) (lf 3277117)) (node (lf 123708011454623) (lf 1441187618913452064) (lf 1908841) (lf 3375481))) (node (node (node (lf 918828892453707914) (lf 10604027934) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 1504246261309063238) (lf 2040051)) (node (node (lf 10134659219) (lf 133053121708086) (lf 10134659219) (lf 10134659219)) (lf 63225610018867) (lf 14832804051) (lf 3260681)) (node (node (lf 121506572230797) (lf 15435874394) (lf 121506572230797) (lf 121506572230797)) (lf 136902151184553) (lf 139103322218701) (lf 3342667)) (node (lf 434217) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 100065222246416)))) (node (node (node (node (lf 4764803079) (lf 12482723864) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 1035945575462789254) (lf 139104127639725)) (node (node (lf 96217938927759) (lf 737315) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417126) (lf 62127843418129) (lf 16712016057)) (node (node (lf 47832447000599) (lf 12885639232) (lf 47832447000599) (lf 47832447000599)) (lf 4094074901) (lf 53332287348821) (lf 3195173)) (node (node (lf 87971601760398) (lf 16241279077) (lf 87971601760398) (lf 87971601760398)) (lf 35738222026781) (lf 123709555343520) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 10940022812) (lf 22541666230281) (lf 22541666230281)) (lf 7046832169) (lf 14564270217) (lf 132506990739632)) (node (node (lf 1187857) (lf 100067235512366) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 123709085524113) (lf 2072701)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 1396146674501828630) (lf 136904298930391) (lf 3506479)) (node (node (lf 35736342732817) (lf 136355548954736) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 57731273252903) (lf 3342701))) (node (node (node (lf 11476787339) (lf 138548935098396) (lf 11476787339) (lf 11476787339)) (lf 58827026554891) (lf 7315628109) (lf 66528306159701)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 117661972979858) (lf 3187075)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 53332555817037) (lf 3440961)) (node (lf 123708011454609) (lf 106115557171377) (lf 66528037642313) (lf 3506553))) (node (node (node (lf 25839664226311) (lf 131951999451166) (lf 25839664226311) (lf 25839664226311)) (lf 7315234859) (lf 114912858300615) (lf 1990887)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 92487031319405306755432466) (lf 14564368533) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 16643981402) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 139103053652125) (lf 3490127)) (node (lf 1417379) (lf 1745101) (lf 7181262891) (lf 113259361976336))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126453501706256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 47834058006599) (lf 129758144512202)) (node (node (lf 43432789794827) (lf 11678277678) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 114363102445710) (lf 1761463)) (node (node (lf 10182981059645553156114) (lf 12483076154) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213631667) (lf 48934106587207) (lf 3424537)) (node (node (lf 10551681742394114621454) (lf 128657893703776) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 3959775259) (lf 1585320401323098192) (lf 3408215))) (node (node (node (lf 4765048839) (lf 737304) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 7047094345) (lf 9298240007367613317292)) (node (node (lf 113811198697611) (lf 15436374118) (lf 113811198697611) (lf 113811198697611)) (lf 97318524477583) (lf 114912858316945) (lf 1024115)) (node (node (lf 118208171532435) (lf 128655746220096) (lf 118208171532435) (lf 118208171532435)) (lf 12685058227) (lf 66526426882121) (lf 3162407)) (node (node (lf 35736342749213) (lf 16913309820) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 1089997568963535010) (lf 3162467))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 50033081278475) (lf 7852679251)) (node (node (lf 114908697059469) (lf 117659421818926) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783085) (lf 8855378520966094717072) (lf 139104664527069)) (node (node (lf 50031738724379) (lf 13825163342) (lf 50031738724379) (lf 50031738724379)) (lf 12416639127) (lf 1117012018962530504) (lf 3326259)) (node (lf 53330676293657) (lf 139101174472861) (lf 15638257891) (lf 3482023))) (node (node (node (lf 15944059559947) (lf 102265185058846) (lf 15944059559947) (lf 15944059559947)) (lf 129205167038635) (lf 14832771277) (lf 139104664576181)) (node (node (lf 5570207763) (lf 12214550582) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 6241853525) (lf 3326211)) (node (node (lf 51129237020685) (lf 131955757547606) (lf 51129237020685) (lf 51129237020685)) (lf 66524816023577) (lf 68725987057749) (lf 3178821)) (node (lf 352291) (lf 106115489988768) (lf 132506789404841) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 98531217785703672605851654) (lf 129207784521898)) (node (node (lf 81605370651179753903570950) (lf 12483584058) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12685025453) (lf 62127843434573) (lf 1693419988130267224)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 1540279456911376406) (lf 3391773)) (node (node (lf 1288046537603203086) (lf 138553498501216) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816351084699) (lf 1585320401054597152) (lf 3539287))) (node (node (node (lf 10134610055) (lf 15435874328) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 7047028745) (lf 1657386792527724592)) (node (node (lf 113811198828687) (lf 16107462768) (lf 113811198828687) (lf 113811198828687)) (lf 96768768655502) (lf 132506252353743) (lf 942187)) (node (node (lf 963870386419851410) (lf 138551351017536) (lf 963870386419851410) (lf 963870386419851410)) (lf 16443187381) (lf 66526963769417) (lf 3162411)) (node (node (lf 53328528793625) (lf 136354877866086) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 893029) (lf 3424615))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 113263389532298) (lf 16443662515)) (node (node (lf 114910844559501) (lf 15369355310) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 63227757764691) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 126457662455886) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 6241869851) (lf 3473719)) (node (lf 123705863954589) (lf 9298023808193998979228) (lf 15504007335) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 117658348077086) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 14832738445) (lf 139104664330421)) (node (node (lf 3422773267) (lf 126456051843126) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497287824) (lf 6241820693) (lf 3514795)) (node (node (lf 103914654638235) (lf 15033172058) (lf 103914654638235) (lf 103914654638235)) (lf 106115288719529) (lf 68725987057693) (lf 3342661)) (node (lf 1400995) (lf 680003) (lf 9150666052579048063176) (lf 86871082516496)))) (node (node (node (node (lf 1105927) (lf 1335320) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 127008023109831) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 13825064995) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 53331750412305) (lf 16712114409)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 14430134423) (lf 3490079)) (node (node (lf 87421577519247) (lf 15705350250) (lf 87421577519247) (lf 87421577519247)) (lf 846779546229620890) (lf 123709823844560) (lf 3539291))) (node (node (node (lf 13355901063) (lf 16643981336) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 14564335817) (lf 132507057660081)) (node (node (lf 7600842271574581174410) (lf 16644333688) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622121) (lf 123709085556881) (lf 876603)) (node (node (lf 48932092846103) (lf 15033172035) (lf 48932092846103) (lf 48932092846103)) (lf 31339772698647) (lf 123709622509781) (lf 3359023)) (node (node (lf 18143888220177) (lf 136355146301546) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021045) (lf 1941733) (lf 3211625))) (node (node (node (lf 5033517067) (lf 131951865233436) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 6241787981) (lf 16309182643)) (node (node (lf 7674638247921714299016) (lf 133052584837166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 102158438020455122562727954) (lf 1139544861982818492)) (node (node (lf 102815008792731) (lf 136353267253326) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 12765561280206010400794) (lf 3350935)) (node (lf 106113677893777) (lf 1441187618913386528) (lf 66528037642343) (lf 3424633))) (node (node (node (lf 1171471) (lf 15369224222) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 1504246261309063182) (lf 2040039)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 63225475784723) (lf 16443416787) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 15704342618) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116998273120780468) (lf 123709890863261) (lf 3359055)) (node (lf 434221) (lf 1679561) (lf 1925227) (lf 102264245534736)))) (node (node (node (node (lf 1543626759) (lf 12885426200) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 1646665) (lf 139104396091597)) (node (node (lf 113810124972175) (lf 1335386) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899417102) (lf 62128917192777) (lf 136905641238745)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 66526426882133) (lf 3227941)) (node (node (lf 87421510402190) (lf 16242221170) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311931) (lf 1859683) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 95667980976156) (lf 40133852274697) (lf 40133852274697)) (lf 7046897705) (lf 8560262142083443769480) (lf 132506990543024)) (node (node (lf 26939175854089) (lf 102266258800686) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446957) (lf 132505178546321) (lf 8389566557)) (node (node (lf 17044376608787) (lf 16241279043) (lf 17044376608787) (lf 17044376608787)) (lf 1396146674501730326) (lf 136903762043081) (lf 3522863)) (node (node (lf 53328528777233) (lf 138554572243056) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138589) (lf 1612345848116297798) (lf 3285391))) (node (node (node (lf 13624270987) (lf 10603487262) (lf 13624270987) (lf 13624270987)) (lf 90068884532266470469812234) (lf 7315496973) (lf 68727597867093)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 1744981) (lf 3195139)) (node (node (lf 102815008776331) (lf 14362124374) (lf 102815008776331) (lf 102815008776331)) (lf 35737953542169) (lf 68725987057755) (lf 3473729)) (node (lf 864779649745649808) (lf 106115557105825) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 25840603766799) (lf 133051511095326) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 114912858300559) (lf 1990871)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 16443482325) (lf 3490065)) (node (node (lf 8117414157133615890572) (lf 16912449626) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094124083) (lf 1008927826794610844) (lf 3539279)) (node (lf 1482915) (lf 1876173) (lf 130307900334283) (lf 117657408552976))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 56630687948871) (lf 129758144512170)) (node (node (lf 25840603750407) (lf 12214255651) (lf 25840603750407) (lf 25840603750407)) (lf 12684992683) (lf 113813011087502) (lf 1117025763931635894)) (node (node (lf 99516339626131) (lf 15369453626) (lf 99516339626131) (lf 99516339626131)) (lf 133603213598867) (lf 48934106587159) (lf 3490073)) (node (node (lf 1288047087694594070) (lf 131956428636256) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399648939) (lf 12986944727638820388896) (lf 3424599))) (node (node (node (lf 10134560903) (lf 15033171992) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 5436416009) (lf 1974385)) (node (node (lf 96217938911367) (lf 15704342563) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 123709085573321) (lf 1024107)) (node (node (lf 100615985488007) (lf 131954281152576) (lf 100615985488007) (lf 100615985488007)) (lf 16443154611) (lf 66526426882073) (lf 3211559)) (node (node (lf 53328528793629) (lf 128658296356966) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 1089999767986790562) (lf 3309923))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 99740291233316286277107722) (lf 7852679219)) (node (node (lf 88520417992841) (lf 11677679662) (lf 88520417992841) (lf 88520417992841)) (lf 97318524526737) (lf 8855446076609772716176) (lf 139104664527037)) (node (node (lf 32437673615379) (lf 123159127523406) (lf 32437673615379) (lf 32437673615379)) (lf 12282388631) (lf 6241869907) (lf 3424565)) (node (lf 53330676293649) (lf 139100905971869) (lf 128108608643239) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 105563719991326) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649227) (lf 15906513101) (lf 134706483601589)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320616) (lf 7852466261) (lf 3350935)) (node (node (lf 51131384569877) (lf 133055269191766) (lf 51131384569877) (lf 51131384569877)) (lf 66524279021593) (lf 53332555767837) (lf 3195205)) (node (lf 417827) (lf 106115221553312) (lf 136905372803273) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 118211393167559) (lf 1941613)) (node (node (lf 87420906365067) (lf 12885426211) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 53331750412361) (lf 1693419988130267192)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 1540278906820018198) (lf 3359007)) (node (node (lf 88521357615255) (lf 15435874405) (lf 88521357615255) (lf 88521357615255)) (lf 103366643826858) (lf 123709890961617) (lf 3211609))) (node (node (node (lf 11208351879) (lf 15704342552) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 14027399367) (lf 1657386792259289136)) (node (node (lf 6420178585566483398790) (lf 16241279011) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218677297294) (lf 123709085573265) (lf 942171)) (node (node (lf 963870385950048390) (lf 13825065027) (lf 963870385950048390) (lf 963870385950048390)) (lf 12685058197) (lf 53332287234073) (lf 3244331)) (node (node (lf 35736342749201) (lf 138553901154406) (lf 35736342749201) (lf 35736342749201)) (lf 106115557187741) (lf 958565) (lf 3457383))) (node (node (node (lf 2885804043) (lf 15369207836) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 128656552321162) (lf 134706483716275)) (node (node (lf 114910844690577) (lf 126455514972206) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849705) (lf 47834460741651) (lf 139104597409980)) (node (node (lf 85232590957988797898440714) (lf 128656685744206) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 31339772813337) (lf 6107586635) (lf 3506487)) (node (lf 106113677910161) (lf 1581121) (lf 15503777959) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 10603937822) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 15906480269) (lf 9298276040563618513076)) (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 7852433429) (lf 3547567)) (node (node (lf 121506840682651) (lf 827482) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184567) (lf 139103322218709) (lf 3162439)) (node (lf 1466531) (lf 811075) (lf 8855486620552901755048) (lf 10939924496)))) (node (node (node (node (lf 1006706695) (lf 11677319192) (lf 1006706695) (lf 1006706695)) (lf 88858040197222780681601030) (lf 118211393151111) (lf 132507057873069)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 62127843434513) (lf 16712114393)) (node (node (lf 30238247673863) (lf 113262583201856) (lf 30238247673863) (lf 30238247673863)) (lf 4094107701) (lf 14430036119) (lf 3522847)) (node (node (lf 87971601793174) (lf 16107044965) (lf 87971601793174) (lf 87971601793174)) (lf 102816283967642) (lf 123709823844512) (lf 3318163))) (node (node (node (lf 13356032135) (lf 16912449560) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 15638077641) (lf 132506789224625)) (node (node (lf 7600842271574581174406) (lf 16912449571) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416622097) (lf 132505178579089) (lf 745531)) (node (node (lf 84628054252200188107210772) (lf 15435874371) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 30239992635415) (lf 136903762043093) (lf 3440943)) (node (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 103916399599773) (lf 2007269) (lf 3342697))) (node (node (node (lf 10403029131) (lf 133051376877596) (lf 10403029131) (lf 10403029131)) (lf 58827026571307) (lf 7315529805) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 136351119769646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 1810525) (lf 3375425)) (node (lf 123705863938193) (lf 1441187618644951072) (lf 62129454243913) (lf 3449251))) (node (node (node (lf 17043571204107) (lf 126454441230366) (lf 17043571204107) (lf 17043571204107)) (lf 4094009387) (lf 1504246261309030414) (lf 2040023)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 14832836821) (lf 3293453)) (node (node (lf 8117288054694580748428) (lf 16107044954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1116994424628740264) (lf 139103322218653) (lf 3440975)) (node (lf 10773348927599370633250) (lf 1745097) (lf 7315742819) (lf 105562780467216)))) (node (node (node (node (lf 2617368583) (lf 548888) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 7047028807) (lf 139104396091565)) (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899384334) (lf 62128917192721) (lf 136905641107641)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 7852171285) (lf 53332287348809) (lf 3260709)) (node (node (lf 1318945) (lf 16643981413) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 106994141370980030466244642) (lf 3490145))) (node (node (node (lf 9740205152083120300038) (lf 100066027552796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046766601) (lf 1663051) (lf 132506722107568)) (node (node (lf 82209907429036952849072140) (lf 105564793733166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 132506252353681) (lf 8389566525)) (node (node (lf 17044376608779) (lf 16643981379) (lf 17044376608779) (lf 17044376608779)) (lf 1396146124410372118) (lf 136904298930389) (lf 3162419)) (node (node (lf 53330676293661) (lf 136355683172466) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 1612345848116297766) (lf 3375473))) (node (node (node (lf 11476885643) (lf 10940039198) (lf 11476885643) (lf 11476885643)) (lf 102816082665643) (lf 14027432139) (lf 112434676543674628493180980)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 5973385299) (lf 3227907)) (node (node (lf 711654513434574986) (lf 15369683030) (lf 711654513434574986) (lf 711654513434574986)) (lf 66524816023605) (lf 53332555816989) (lf 3506497)) (node (lf 1008894837821505680) (lf 106115288670369) (lf 108807751456828358694338600) (lf 3187075))) (node (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 114363102478534) (lf 1990839)) (node (node (lf 15944596496403) (lf 117660227125306) (lf 15944596496403) (lf 15944596496403)) (lf 102816485367955) (lf 14832803989) (lf 3522833)) (node (node (lf 1302559) (lf 15033213024) (lf 1302559) (lf 1302559)) (lf 4094124059) (lf 1135028616360984732) (lf 3293523)) (node (lf 1417385) (lf 1876181) (lf 130307900334251) (lf 9664413712))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22fa4e2c5ad0c21 0x1fda4e3c2bb0586 0x271e4e387f10572 0x10024e4c49308e5) (w 0x10bc24149cb886a 0x271c31749cd890e 0x274603e829c939f 0x1d5c4e9c7e70f55)) (q (w 0x275e3f3870e93ab 0x276e0c389d98eae 0x1eb44eec7d70e6d 0x260c2ea898a93bf) (w 0x278e298882c93c3 0x1f9c3ab49e58baa 0x261c298883093cf 0x129424149e99376))) (q (q (w 0x1a3c37587d893d7 0x1bbc3b049ed8f5e 0x26b44f189828ec3 0xf5c376875e93c7) (w 0x4ec1c849ef8e2a 0x27ce3eb87d493e3 0x27de34789f58eb6 0x1f5c3e049f987ae)) (q (w 0x240a4fec7d513f7 0x1f9c39a49ff829a 0x280e4eb87d29403 0x28163ea87d70f35) (w 0x28263488a078b1a 0x1e62505c5d50d19 0x1f9c3e94a0d93ae 0x28463f38798941f)))) (q (q (q (w 0x2012509c9d30fa5 0x1eba50ac9a9093e 0x279c39a4a178dd6 0x279e50787488e6b) (w 0x16fa507c5311045 0x117c4e549ed93da 0x1efa50dc4851433 0x12ac2004a1d8fce)) (q (w 0x1bbc38b44a5894a 0x28863e887b8943f 0x288e0fb86110e3a 0xfcc3088a210ed1) (w 0x1bf63d086fc8c23 0xa6a510c269055d 0x28043df4a25842a 0x28a62938826944f))) (q (q (w 0x2152515c2b907ad 0x1c4a516c9770abe 0x212a517c7390f8a 0x9a44324a318736) (w 0x1ad44804a3390c2 0x5340c44a358d66 0x286e50d8486946f 0x20024e7c5d5139d)) (q (w 0x283a51cc1b3035e 0x28ee0cf858d0a42 0xf5c2c6868b0c5d 0x28f63ab87990f7e) (w 0x28fe0f783070025 0x29064ac841512e5 0x66a521c4af0909 0x1f7c39f4a4583a2))))) (q (q (q (q (w 0x291e095819c8e7f 0x1eaa524c3570671 0x18aa525c629143a 0x1822526c69313fa) (w 0x622527c2ab00ba 0x44c0c54a51945e 0xc8c1844a53835a 0xa1c14586ce94ab)) (q (w 0x29660e9819a94af 0x62a52dc6130c71 0x297e1ea8a5d93b2 0x662530c4ad0b35) (w 0x22640094a63815a 0x22ec05688e094cb 0x29a63d0879e94cf 0x29b62c58a6b8ebe))) (q (q (w 0xf9a537c7c50ef1 0x12e42cd4a7185be 0x1dee3d0877a94e7 0x1ba43a54a758e76) (w 0x29de506858a8dd3 0x1f9c3c84185830a 0x15dc1e2817c8f23 0x2404354891294f3)) (q (w 0x227644e801294f7 0x29f6480815702b2 0x4a53fca6d07a9 0x22440094a819172) (w 0x228645080129123 0x29e2446c88d0025 0x1b9c3b64a7983b2 0x1002541c72307e6)))) (q (q (q (w 0x166c2b9856f094e 0x15bc2004a858b2e 0xa441f24a878ae6 0x2512544c3c30da6) (w 0x2512545c8c7015a 0x1ce2546c89d0146 0x1d7414f87398dd6 0x2a462508400951f)) (q (w 0x1a42549c7e70e91 0x2a4c3ab4a9593ea 0x1d3a54cc33d152f 0x1c5419e8a9b8dda) (w 0x16d42db86cc953b 0x2a863eb8786953f 0x2a962868aa38e22 0x1f4c553c7e70f05))) (q (q (w 0x1c3a555c50d1553 0x1ba4388470f943a 0x18bc37787c8955b 0x1c5454d833e955f) (w 0x2ace377878c9563 0x1cf2444c8890025 0x2ad614f86ef8dde 0x25a255bc2c507c9)) (q (w 0x2ae648c88e306ae 0x239c471852111e9 0x2af655387989577 0x262a38ac6ed0e29) (w 0x2afe473891d06ae 0x1bb6376879f0b15 0x23141d582cb0415 0xa3447f895f1132)))))) (q (q (q (q (q (w 0x2b0e05181989583 0x2b41554ac582ba 0xbec3708740958f 0x226410546e18e3e) (w 0x1d941f9489992be 0x16d42db86ce9593 0x269445c820a9597 0x7dc37387229173)) (q (w 0x1c8e05081988dcf 0xeb41f08285071d 0x2b361d88390934b 0xf52567ca010f31) (w 0x56c44e4ad194d6 0x9a41544ad382ba 0x574050819c95ab 0x2b66134860895af))) (q (q (w 0xf8256dc0ad0339 0x16843034add85a6 0x2b8654783d495bf 0x1e64571c7e70ee9) (w 0x2b9e25c8a8695cb 0x21ea3c9c7e50f25 0x2b9e43a888115ce 0x2ba623b8a6f0e25)) (q (w 0x2bae43e84d110dd 0x2ace3a88ab30a19 0x1d2a576ca170f11 0xb641f2474b93ba) (w 0x62a577c3c313bb 0x2ba643088c315d2 0x121423f805d015d 0x2bce552818a95e3)))) (q (q (q (w 0x28d448586b712e9 0x218457988c4946b 0x2bde11382ae95eb 0x62a57cc5d50b81) (w 0x22140094afb93de 0x2bfe13382aa95fb 0x2c0614f8a2f0315 0x17c2116c1eb0459)) (q (w 0x2c0e31e863b086e 0x2c161d582fd071d 0x2c1e21a84390c7d 0x169a584c6eb0f85) (w 0x235a585c0610c12 0x25b2586c8c50a42 0x158e426898d0ac6 0x2c3e1fb83fb098d))) (q (q (w 0xddc588c24907c9 0x2c4e196869906ea 0x27f631489fd0d25 0xdd220cc4190909) (w 0xdda1bac3790402 0xf5a1bcc1ff040a 0x289c3154b15856e 0x2c5e22f844e944f)) (q (w 0x239458cc21512e5 0x2c76178838e9637 0x12242424b1f84aa 0x188e2da86229643) (w 0x2c8e340867d1355 0x2c964b0867b12cd 0xca41c84b239646 0x7144114b278646))))) (q (q (q (q (w 0x2cae3a582a09653 0x1c64596c7df0db1 0x96c597c1f7000a 0x174c347425784ae) (w 0x196e32d869084b7 0x23f4432809d0fe9 0x2b4c04a87fe9663 0x2cd629886909667)) (q (w 0x2cde4d6868112d1 0x2cdc33a867712c1 0x2ce61aa8822966f 0x19cc59dc67712cd) (w 0x2cfe33e8968967b 0x259a5a0cb3d137e 0x23ca5a1c8e30cfe 0x2d0e5a186850cfa))) (q (q (w 0x2d1614e873507a9 0x1b6636d86d90009 0x121236dc42f0835 0x279c3494b47806a) (w 0x1b6c2414b49867a 0x7b415746db890e 0xd5c41a4b4b83d6 0xd5c45f4b4d86aa)) (q (w 0xd6c4094b4f9176 0x2d4e254840096a3 0x2cd25aac35b0d21 0x8542e14b3586b6) (w 0x7c42d885a496af 0x2d6e054819a96b3 0x18325aec6eb0e99 0x181a5afc05f00c2)))) (q (q (q (w 0x1743064b618c1e 0x2a5c5244b6380b6 0xd5c1eb4b6587ae 0x2da62ea869296cf) (w 0x1dd25b5c6130c0d 0x1bac3ae4a1d943a 0x2db632c86cc8dd7 0xaaa5b7c4fd0af9)) (q (w 0x1bac3e14b7184d2 0x20825b9c3d70dd7 0xe643684b7586b6 0x184c3664b778cb2) (w 0x2dee1ab886696f3 0x2df633c867711c5 0x2dfe02f805b0331 0x2e0633a86730b49))) (q (q (w 0x2e0e33f86830b49 0x19c2513ca270539 0x2a5c19d4b8589f2 0x2db25c4c3d3170f) (w 0xa341554b6d8c1e 0x9041554b8b850e 0x904019822e971b 0x1eba5c7c2ab055e)) (q (w 0x196436747af96ba 0x195c192830896bb 0x3425c8c67f0da2 0x12a42424b9385ba) (w 0x2e5e31a8620972b 0x18e25ccc60f0da5 0x13f43694b9b8bc6 0x2e7e32c8690973b))))))) (q (q (q (q (q (q (w 0x16525d0c1d3032d 0x2b457e4ba3895a 0xec43684ba58152 0x2ea633486d0974f) (w 0x2eae46982b71011 0x2eaa5d6c2970572 0x2a9c3df4bab938e 0x2ec61ad892a975f)) (q (w 0x1eb25d9c4110909 0x13dc2004bb58fae 0x2ee60568482976f 0x17c25ddc20505dd) (w 0x2ef631c863d049a 0x10025dfc4f90801 0x16625e0c5350a72 0x15042004bc3839a))) (q (q (w 0x2f1e2188400978b 0x1a425cfc7d3173d 0x7fc1754bc98a4e 0xbc41cb42eb85da) (w 0x17043d7833c85db 0x2f2e32c868e8f5f 0x2a425e6c26b055d 0x2b42434a91894e)) (q (w 0x2f46256847e979f 0x4a39ecaaf0e79 0x1ba419d4815902a 0xf9c19483e4955f) (w 0x80410282e917a7 0x14596876497ab 0xc941f14b2d87e6 0x15fa5ebca550612)))) (q (q (q (w 0x4a5ecc3b1075e 0x9241bb41f983f2 0x2f761f283e317b7 0x6625efc4b90801) (w 0x11942cb4be1811e 0xfd41fd85450b36 0x66407a8a5897c7 0x2f9e182839697cb)) (q (w 0x7da5f4c3ad0725 0x10d42cb4a839506 0x13e43664beb8b32 0x22ec1aa881697db) (w 0x23c0e8819897df 0x1b2419883cc97e3 0x168e2d885a297e7 0x11610180450801))) (q (q (w 0x16225fac0f9025d 0x127c2c64bf795a2 0x2fee3d087c697f3 0x23125fec67f1175) (w 0x22ec08d8bff8cfa 0x231c35788d50cfe 0x2fbc5c44c01902e 0x22ec45f883d0376)) (q (w 0xc141cc83b10776 0xe5c1c987f105e2 0x1abc46a826d17e2 0x1aa446c86b311a2) (w 0x148c2c44bef9802 0x22ec03e87f29803 0x301636888d89807 0x191c370c6e103ed))))) (q (q (q (q (w 0x1adc4bb4c07862a 0x61c551850a9813 0x2a0e1418a829817 0x30360c38a0d0b11) (w 0x1662607c115030d 0x4e2608c1db096a 0x169201dc03b06ce 0x2cb21b3c67d0d02)) (q (w 0x62a2d2c441088a 0xf4a609c33b155a 0x2a541e94c15874e 0x165c0eb84c4982f) (w 0x30661fd83f70b2a 0x161260dc2df0c75 0x178431f4c1d95ca 0x308655e858c983f))) (q (q (w 0x5340c34c238a1a 0x134c2658b2c984b 0xac42e9863e984f 0x30a61b283d70d26) (w 0x2f7a5e2c53f1789 0xcc41c74bdf8966 0x28342c64c2b864e 0x30b60a08186941b)) (q (w 0x17542988a070d25 0x1fa40d18810940f 0x2e365c682ae985f 0x30c603080590905) (w 0x18a25fdcbfb0f3d 0x231a619c5d7093a 0x1adc45e4c358d52 0x30e635488d8986f)))) (q (q (q (w 0x6b440b4c3b8cc6 0x16345728472987b 0x2a6e54d878a95cb 0xe4445e4c3f8676) (w 0x310e178833a9883 0x61c556caad0675 0x311e30988d8988b 0x234a624c11b102d)) (q (w 0x15442854c47988e 0x1c5c3c181871897 0x1e8c3cc87630fce 0x142c551818a8e2f) (w 0x28365068186989b 0x484552caa5030d 0x1aa42ea8c46989f 0x1632623c7b10b7a))) (q (q (w 0x14c42c44c51891e 0x315616e83e698a7 0x315e3f881c3102d 0x31663d3859f0b79) (w 0x131c62dc6131871 0x317e1e283e298bb 0x198c630cc3511b1 0x28fc145826e98c7)) (q (w 0x319e1dd883c98cb 0x31a62ae855f11b2 0x205a602c55d180a 0x155c6024c6b822a) (w 0x30f661e8860980b 0x205a3b6c76d07e5 0x1432636c8bf038a 0x149c40b4c6f98d6)))))) (q (q (q (q (q (w 0x31ce1b288be98e3 0x17542de8a130d25 0x1d2263ac8cf11a6 0x28c0ce47499422) (w 0x292e52585bc9423 0x194c306805b18c9 0x1641cb8c3698cb 0x15242c24c77815e)) (q (w 0x1e243ce818d0a16 0x18a43e187c50e26 0x31dc25888d30baa 0x233c30788610242) (w 0x31722a4c48900ea 0x195c2ff8549013a 0x30ec33f88bb18ca 0xfec4428581161a))) (q (q (w 0x106c23f8487118a 0x205a2a4c67311ae 0x319645d8c5d86b6 0x31de6328c710d25) (w 0x1f0c3e287d90cfe 0x2f4446985d50c52 0x19cc46b85491192 0x231420d847f0912)) (q (w 0x231c467860f0cfa 0x175424989fc8a93 0x46c0e28c2293fb 0x17542498a4a98f3) (w 0x31f63d0878a98f7 0x311e090850d188e 0x1f2c50586bb0cbd 0xa2c3ef87d90c4a)))) (q (q (q (w 0x1f0c30687a50f8a 0x18a41a8859d0b3e 0x175424989fd18f6 0x232c44188c111a6) (w 0xfec30785f5119a 0x19fc45d8c5b09ba 0x23142038641161a 0x34137435191ae)) (q (w 0x1b4419283870612 0x18341458625150e 0x317463a4c7f8cae 0x23344428c7f0b3a) (w 0x316c63fc8bb07f6 0x232446b84071876 0x19f4462867306a2 0x233c46385491186))) (q (q (w 0x19cc46b8c710cfe 0x22f21a8c67d118a 0x2d3c4fe45498762 0x112c1c988c30762) (w 0x1adc45e8a3f16be 0x30d446c861311a6 0x1804467860f1192 0x231c33988d70cfe)) (q (w 0xd442fe8c630cae 0x1d463b1875093fb 0x218409081a51711 0x2fbc45f8b4f107a) (w 0x28fc1d883890776 0x1b441cc86b7117a 0x27f435488d9150e 0x231433f88bb119a))))) (q (q (q (q (w 0x19f4463867311ae 0x17f4631865705e2 0x19f44628c7106a2 0x11fa1a8c67311ae) (w 0x292a4fec4830062 0x131c04c84870806 0x2fbe2ea89fd0912 0x2fbc461840718f5)) (q (w 0x230a5f7c8c911a6 0x2fec2c24c3b93fa 0x124c61d4c7b8c52 0x9bc6028c7b0912) (w 0x17542ce860d0516 0x183c44288d317de 0x316c4648007119e 0x318c46b88c507f6))) (q (q (w 0x232458688c706a2 0x66a5f7c67d0ce6 0x311c5a78861039e 0xd43d3859f18ea) (w 0x1dac24287970806 0x12643f883f30132 0x2304244849d093e 0x233c2fa88cb1106)) (q (w 0x23623d3c8d31176 0x155c2ae8c051722 0x175463d4b91910a 0x233c30788d30f4e) (w 0x301612883e68f4f 0x1e9a61dc2df0c7e 0x17f42268b9118b6 0x19044648b0d17de)))) (q (q (q (w 0x2400384dd07f6 0x19cc46b88c50cfe 0x19f4463835118c6 0x2fbe625818c9723) (w 0x4843e287130f12 0x2a431488610f86 0x27f4243848900ea 0x175420184071186)) (q (w 0x233c30788d318fe 0x235c462867f1176 0x231c1a88c630ce6 0x27f2623cb910cfa) (w 0x316c6234c4b895a 0x235c4628c71118e 0x352623c67d0ce6 0x2eac24480990086))) (q (q (w 0x1f041e886290562 0x1a4c3ea87d70eb6 0xeec45f8b4f00e6 0x82c36883990762) (w 0x30d446c861b150e 0x183c46688850602 0x1b4261ac8d3000e 0x8141928625150e)) (q (w 0x234c2ea8c350612 0x2446788cd110a 0x235c33f83fb18b6 0x195c63888c70ce6) (w 0x2e4462385fd089a 0x19f4462800707f6 0xd44631867311ae 0xd4616f83e08613)))))))) (q (q (q (q (q (q (q (w 0x2182184c67b0611 0x106a5c8c7f1013a 0x18b261ac47f13fa 0x186461c4c478926) (w 0x231c46683090802 0x316e2a285948613 0x101c3148baf0a11 0x1e9c4614baf8926)) (q (w 0x233c46985d5175e 0x4840c347a78c1e 0x32061b2881698ff 0xfcc3d287df0ec9) (w 0x16f4248865d0b3e 0x1f4c3d886291416 0x1e2c3f387a10f7e 0x101c2ea85090f06))) (q (q (w 0x1dac3cb87cc8923 0xc6432ec3f30cbe 0x18a434686930932 0x17543df87d31866) (w 0x1e2e2ea85bc8ecb 0x12343c389fb0c51 0x175420384910a12 0x184c630449198e2)) (q (w 0x1da63b483f28f0f 0x30d446c84911185 0x2304231861908ce 0x183c2fa88cb1106) (w 0x234c46b88c5119e 0x15743d380128923 0x186c30688d90896 0x142a3d3c8850516)))) (q (q (q (w 0x1d943f387831892 0x230c3d386250d76 0x232c4608b0d175e 0x231445d860f119a) (w 0x233c46b88d30baa 0x1f143ec8c768ecb 0x165424486290f86 0x13cc46387651192)) (q (w 0x100426e84d909e2 0x233446985d50922 0x1944264860f0c82 0x19fc33d88cf0612) (w 0x19cc46b867d118a 0x112461a43098f0e 0x13662008a910923 0x1b8c2eb879718b1))) (q (q (w 0x134c00e8005184e 0x11dc284850d088a 0x1ec43ba87831392 0x1e7c3cc87a10fce) (w 0x175e24984070b0a 0x1612328c51918dd 0xfca3b2c50d157a 0x1574463476b8ed6)) (q (w 0x16142a589c88f0f 0x1f9c3eb87990eee 0x1e9e24987ab0f5a 0x1a323d5c27f0c21) (w 0x155c32c8585140a 0xf4a3d6c6d30d9e 0x71c5c847c3969e 0x319c45e49fb8366))))) (q (q (q (q (w 0x11d255ec14d0286 0x16925c8c58b0a96 0x176401184d30996 0x16f42e184730a12) (w 0x1f9c3d887750f06 0x1d943cf87990f42 0x6222ecc4070b0a 0x1dd63bc87c50e26)) (q (w 0x22fa3bcc1210675 0x18c22647838f86 0x22fa3e1c6070c0a 0x27d41e947e79902) (w 0x1b32619c693184f 0x31663318c498ade 0x319e4638c491871 0x155c2ae86cd11b1))) (q (q (w 0x220c46085d918df 0x31de4638c719196 0x18ba633c30918cd 0x13dc2cd4c818912) (w 0x16746384c838b32 0x15262a48b4e98e3 0x22fc5a781bf1865 0x32141d88c36990b)) (q (w 0x1b342bc8399107a 0x175435488d90d9e 0x19fc467830911a6 0x319c4648b0d11ae) (w 0x1f0a642c67d0ce6 0xe42638c8c318e2 0x18ea643c155075e 0x1a4c1588c898ba6)))) (q (q (q (w 0x22fc5a781c707ae 0x174c62e8692969f 0xefc1058c1b18bb 0x1d7c3ed8b4f0786) (w 0x155c2c2879f0f42 0x1aa446c86cf0d9a 0x122463884b10fe2 0x23344428c85177a)) (q (w 0x19fc45d88cf0612 0x2c341fd88d7118a 0x19f43398c671192 0x2a1c366479f918e) (w 0x23341848c61110b 0x11943668c38969f 0x175c4618449186a 0x232c44188c118de))) (q (q (w 0x234c22888c50bea 0x31da61cc8c7119e 0x117c46186050b3a 0x30e45de84890946) (w 0x10045a788c9161a 0xc2432088cd0f3e 0x235c33e88c5119e 0x101c239479f8ce6)) (q (w 0x118422f8c5a969f 0x19cc4668c630802 0x19f43cf864b0c0a 0x101c4e44c398612) (w 0x318e631840098b7 0x1ddc62d88c30892 0x233450587d50fae 0x318a3eac43f0cb2)))))) (q (q (q (q (q (w 0x1f544698bbd08be 0x181461c88c9161a 0xc24466879f0c96 0x19cc46b88c5119e) (w 0x18e2184c67b0cfa 0x2aa4284479f8bc2 0x30e603f81888fab 0x168a631c35507ad)) (q (w 0x7ac11545a383e2 0x19c62db86708457 0xc2a2d3c1f10b4d 0x7b4137430b83de) (w 0x9c60f6827084df 0x19ba117c1eb045d 0x16d4310466f8b6e 0x17b62d985ec8c43))) (q (q (w 0x17ca2f7c5b30bdd 0x16d431245f38b66 0x17c62d985f08c4b 0x2eaa52ac1ef14a9) (w 0x28c5d24bab879e 0x2e162db8b84974b 0x2e0a5c0c1f11701 0x7c41b34b8383e2)) (q (w 0x17762d585dc86cf 0x111a32fc5af0cbd 0x79412e444787d6 0x177e2d585de84bb) (w 0x85a17dc1e705f5 0xfb426a421783c6 0x86e0f1821a89ab 0x103210cc1e30431)))) (q (q (q (w 0xfa4205440d87d2 0x167e0f4859e8817 0x2e3a5cbc5b5172d 0x7bc5eb4b4b9696) (w 0x2f5e2b88c18971f 0x2c2a603c5af180d 0x79412b4b0b83e2 0x16961f585a484af)) (q (w 0x176260cc52318f1 0x1b8c00245d98a42 0x1b9637280048dc7 0x1236ec6dd0009) (w 0x1c640fb40058dbe 0x1c6638d81f68dbf 0x7da38dc71d03ed 0x1c840fb471d8e3e))) (q (q (w 0xc863a3832083ef 0x1ae21f9c76707e5 0x1f9438646b98fc6 0x1c163eb87048e1b) (w 0x1bea190c7d70641 0x1e8438346fb8f8a 0x1bfe3b186fe8e0f 0x1e92384c7630e11)) (q (w 0x1f7c3b7471f8fbe 0x1c963ef87248e43 0x1b72396c7df0e59 0x1f8438c46dd8fc2) (w 0xfce3f083f28e33 0x1c6a002c7d10009 0x1f443b4471b8fa2 0x1bce3de86f28e8f))))) (q (q (q (q (w 0x1bda38ec7bd0e39 0x1e5c38046f78f2e 0x1d8e3cb87708e03 0x1b8a3b3c7970efd) (w 0x1e5c3b546e38f2e 0x1bd63aa86f48ed3 0x1cca395c7550e55 0x1d543a247338eaa)) (q (w 0x1b963aa86e48e8b 0x4a0f5c1eb0025 0x7c400941fd83fa 0x7b60f6801283e3) (w 0x4a0f7c1ef0025 0x224c00941fb83f6 0x1dae42f80128eab 0x4a3b7c8a50025))) (q (q (w 0x22b400947719162 0x1e5e41d80128eff 0x4a3d0c8b50025 0x1fbc00947a59152) (w 0x2e005820a8027 0x82a007c00f0415 0xfbc2cf40118022 0x16c42d3420b8b52)) (q (w 0x169e2338b968b3f 0x2c2a2d4c1e7180d 0x14743b447bd80be 0x1f5450547c58a4a) (w 0x1f5601b81ea8fa3 0x231a3ebc443169d 0xc243efc8d10d66 0x1f8e35988d08fc3)))) (q (q (q (w 0xa440ff85f10c7d 0xd0452a47e58c46 0x3c00581ee8683 0x20ee1cd83d28fdf) (w 0x4ba42fc46b0c79 0x17c1384893805a 0x22a602f815e914b 0xe5c1c8828704e1)) (q (w 0xf54375862c915b 0x22d637187429163 0x2c2e3488aa90a15 0x2d3e1d7815502f1) (w 0x31fa5cbc7510675 0x18745de4c078286 0x11fc02e844e98cf 0xa443114c6f890a))) (q (q (w 0x1882638c6390c7e 0x312463bc6d10526 0x32160aa839098f3 0x18b21d2c3a50dcd) (w 0x323624b8c8b9612 0x5ec079832f0211 0x16620bbc19702ee 0xcbe2ba84b503ae)) (q (w 0x1a4a647c05b04e1 0x32461eb89f593ea 0x18f431c82b10ba6 0x440058afc9927) (w 0x1dd423a4c95801e 0x325e00481608eeb 0x326603f84970ee9 0x1b4a64dc143181d))))))) (q (q (q (q (q (q (w 0x4546054c9d8762 0x2c2e08d8b0a993f 0x328646a86af118d 0x106c2424ca38fc2) (w 0x113c652c05d000e 0x3341f24ca7986a 0x1b42654c3af02f6 0xd2c1f04cab8776)) (q (w 0x46c2854cad8562 0x32c63078628995f 0x2c2a659c02f03d5 0x10142d24b0b86b6) (w 0x6a462644058812 0x1f0a204c527022a 0x2ddc34845a58c26 0x32de3e98cb587a6))) (q (q (w 0x32e63c68aa70ec2 0x177638c87b50bb9 0x303a3dac0950335 0x9346024cbb8352) (w 0xb641d683e4997b 0x31de63b86cc997f 0x18ba660c6170c75 0xba2375c3d70dd6)) (q (w 0xcc43694cc386da 0x1b4c1988670998b 0x118430243318d9a 0x32564668c94998f) (w 0x31a43694cc9851a 0x15ec2004ccb8aae 0x13dc5f6457b8af2 0xe42666c33117db)))) (q (q (q (w 0xb8c1f24ccf864e 0x10cc217863899a3 0x18f421b863a885f 0x1f9e3f383d6886f) (w 0x1a3434983190cbd 0x14400e86e499a7 0x1e0466ac47708e6 0x142428680eb09aa)) (q (w 0x335e0ea83e481d7 0x205a66cc2dd1929 0x1442234cdb8372 0x1eaa028c47708e6) (w 0x1754314862f08b6 0x1ede37387b68f57 0x33761e98a6b0b11 0x1dca66fc6451415))) (q (q (w 0xc9c3384cd599aa 0x338e21f847499c3 0x9c2672c6450a15 0x2e22673c3970772) (w 0xec41c94ce98242 0x33b6325860699d7 0x10dc33285eb1991 0x184c5bc8a5b0da6)) (q (w 0x3326244849311a6 0x233a677c5eb0c71 0x1f0c33d859d0bb2 0x232c3098ccb1992) (w 0x231c23888831182 0x28146694cc987ea 0x1abc2a384cb0b0a 0x31a42c24ccb8d52))))) (q (q (q (q (w 0x1964307879b0daa 0x14243e88baf1542 0x82c38f87cb1996 0x101c2ea87a70b7a) (w 0x234c249867b119e 0x1adc45e83091992 0x1aa446c86af11aa 0x235c46386b311a2)) (q (w 0x1b3a3d3cb0d118a 0x11c430987c30c96 0x175c2208c5a8f97 0x1e64571867b119e) (w 0x1f2c46984930b0a 0xfd41fb857d0776 0x220c46088cb0612 0x22f458688c50b02))) (q (q (w 0x236435788d50d6e 0x231c35988d10d52 0x233a2ebc7a70aae 0x1f2e20387a78cf6) (w 0xe4c3e8c3250615 0xfc46694baf872e 0x1b9c3dd87cf138a 0x1a4c13f82370632)) (q (w 0x2c244f9862f1416 0x161463d879d0f36 0x29dc0c3427f8baa 0x10d421c8a5a8633) (w 0x22ec1ad833a8f77 0x281a634c2f1060a 0x27cc6694cc986b6 0x1eac3b487c10f9a)))) (q (q (q (w 0x175413f855b0ab2 0x175c33e88d49997 0xe4a2ebc8c70d5e 0x33ce1368cf182b2) (w 0x166267ac75707ad 0x101c2844cf797be 0x233c203850c99f3 0x19fc45d867b0236)) (q (w 0x33f62ff865699f7 0xeb467fc2650725 0x33dc29a85969a03 0x34163dd8a729a07) (w 0x1f0c683c5e316b1 0x1f8a684c61314b6 0x32843f088c71a0a 0x342e63085d71192))) (q (q (w 0x186c4f98bcb0d9d 0x92431782e90f82 0xf941f182b10696 0x1d843f347c197b2) (w 0x273c4e381bb0f92 0x233c2ea87c1117e 0x122425d867b0fe2 0x15dc41e83f707ea)) (q (w 0x1f0646987e117d6 0xb0408d8119042d 0xf5c28685c10e56 0x1d8455389d30f52) (w 0x31d43ee87d30416 0x17540db83650d26 0x2ff208cc8d3119e 0x1f4c553850d0236)))))) (q (q (q (q (q (w 0x2f641f1834b0d26 0x17542038119117e 0x231440b867b119e 0x1f042cd85190a72) (w 0x1adc35988bd11a2 0xfdc1fa864111ae 0x2fac4638577107a 0x175c4648ca10fc2)) (q (w 0x85e68588d318c2 0x22fc40b85270231 0xee464a4119907a 0x2de436985eb0cca) (w 0x22f4468861314b6 0x318446386b70d66 0x232465087e10972 0x2ddc1e947c18bae))) (q (q (w 0x7340e981188fcf 0x1fc6358ae88233 0x233c203811910c2 0x235c23885f50cf6) (w 0x1f0410b819f0c82 0x1f8425d87f10912 0x16542eb88c91942 0x232446386b311a2)) (q (w 0x4666508bff0bae 0x2c243488b6d0c59 0xf5c3ad875d13e6 0x22fc4e3849706ca) (w 0x67c0e881d30fe2 0x1a4c0ed8c72939f 0x2a9c03f87d30fe2 0x1754203865115ea)))) (q (q (q (w 0x273c4308115033e 0x85c3e088d30a32 0x14e446288d718c2 0x32843f08119102e) (w 0x32843d385d71192 0x19463098c928233 0xf5c3ab8aa719f5 0x328429386511756)) (q (w 0x1acc4688593033e 0x7446308119118e 0x235c0e988bf06ca 0x175c4648217102e) (w 0x14323d3cca117fe 0x303c3888aa10f96 0x235c40b8527022a 0x50c10b819f1942))) (q (q (w 0x15dc41e87a710c2 0x175c4648119118e 0x1b9c3e7411998c2 0x328408c8bfe842f) (w 0x175e30a86048233 0x14de29e85370801 0x14f627b84651395 0x1b4a3d3c6150c71)) (q (w 0x1b423e0c61b0772 0x234633587cb876a 0xe3c1c980fb0615 0x273e1e486d29397) (w 0xa141724ae98c36 0x2db61fb8ca295eb 0x1bb25bbcbdf14b5 0xf2464a4bcb8912))))) (q (q (q (q (w 0xe745fb4bd9878e 0x1e9e5ef87a6873b 0x61a5ffc2930da1 0x187c3674c6b8226) (w 0x4643398ca098e7 0x32561d683e08233 0x328e04e81c90331 0x30d267dc09d0331)) (q (w 0x1002685c47f0862 0x24c57e4d0d8892 0x186c3674afd8132 0x32be2918cae9a1f) (w 0xcc2688cbfb0c59 0x175a689c4010c32 0x28142c445d78892 0x34561fb857c940b))) (q (q (w 0x345e15e82c10dcd 0x62a68cc3b1071d 0x7541f14d1b8242 0x347e1b783e29a3b) (w 0x30f25dbc461176d 0x30f60cf810b0336 0x120a690c0750905 0x11244f54d238896)) (q (w 0x16fc012840a93d7 0x349623186388817 0x2d4a693c44908fd 0xfd424844a38946) (w 0x1eec5f684008923 0x1840cc4b538c26 0x4846124d29890e 0x1f9623187e49a57)))) (q (q (q (w 0x2ef2692cd2518e1 0x179460d47e58fca 0x34b618383969837 0x315a62ecc5d0c71) (w 0x27ec45f843705c6 0x21840908bee93f7 0x2fbe03a809d118e 0x30f4697c4030a19)) (q (w 0x29a42c48bef090a 0x1f4c3ed8a1f154e 0x1fc463286930fba 0x4644618489093e) (w 0x2c34462867f1176 0x233c46985d50cfa 0x2fbe33988d70cf6 0x27cc35a85490d25))) (q (q (w 0x1614307879b0f5a 0x17545f78c7b04fe 0x190444188cb11a6 0x2c3433d88cf0cfe) (w 0x1aec33988d70cfa 0x1e6c4f98c5c84ff 0x12a424289fb0b12 0x22ec3098309085e)) (q (w 0x235c33e8b0d0cfe 0x295c13845498ce6 0x16161c883930c9a 0x1e0e1cc83b10f05) (w 0x230c13f85490fbd 0x23246508c610232 0x2af40a68c4084ff 0x14842c645498276))))))))) (q (q (q (q (q (q (q (q (w 0x1f7e2018b208f5b 0x232413f878711b1 0x22ec18185488f0f 0x62451b8a53117a) (w 0x1d404e8861102e 0x904115454995fa 0x102e20585bc8457 0xc242f584a914b5)) (q (w 0x155c30986d317b2 0x121246cc55f107a 0x31d450f84030a92 0x82c6698c650fba) (w 0x127c38f87cd0fe2 0x332c56487690912 0x233c46b841d0baa 0x19fc33d86730612))) (q (q (w 0x232c2fa88d911a6 0x46446188831182 0x1e1c65086410d76 0x9fc46385590ab6) (w 0xc2646387e31192 0xc2433e86731619 0x1882184cca11192 0x2fec317454987f6)) (q (w 0x1212441c49f17f2 0x134428548cb8826 0x27ee268850891b3 0x336251bc5d50c5d) (w 0xf8c1f286d1065a 0x67c63683c51512 0x1e1c62b8cdb107a 0x232413f85570612)))) (q (q (q (w 0xc2651f839084ff 0x1e1e08a84d11899 0x1512464c123032d 0x46c19e4a8987ea) (w 0x2c365438d12957b 0x31ba590c43118dd 0x2f661fa84310f76 0x150446b835b17f9)) (q (w 0x20f25f7c7e1102e 0xe443c183bb036a 0x2745d2815b0fe2 0x142c2a8818d10c2) (w 0x19fc45d811b18d2 0x1d4455386b7117a 0x1f743e98761143e 0x233c2ea8bef0d26))) (q (q (w 0x2a4424280750cf6 0x233408c88c316da 0x14644698c61118e 0x14e446288d70862) (w 0x32843f088170a82 0x3f467e47f184fe 0xe44367826d02be 0x1e0c1788659071e)) (q (w 0x27cc3ab833b0d1e 0x48438889d70dd2 0x20f44638861180e 0x149c64847839176) (w 0x74440b88bf138e 0x233c2ea878303a6 0x19cc46b8c650cf6 0x231435b88bd0cfe))))) (q (q (q (q (w 0x234c65088c70cfa 0x16542bb859b033e 0x23345b68a910fe2 0x318413f81191186) (w 0x2c823f8c8c70fc6 0x30da41ec3f516a6 0x19423c1c8c70f06 0x74c40b88bf0a4e)) (q (w 0x67c33f8c650f06 0x174c2ca85770b36 0x2a4441e867d118a 0x2db45bb85e711ae) (w 0x32843f887e1119a 0x318413f81191186 0x2a1a08cc8c70fc6 0x9fe2cd85990a82))) (q (q (w 0x304a328c6970d99 0x199436847838226 0x1f8e33286ce8fc3 0x18e23f8c4a11789) (w 0x1a7630e86cd0d3a 0x2fe240bc2910d9d 0x16fa41ec49f1a22 0x2740cd48bd8b3a)) (q (w 0x230e327860a917f 0x231e01980f903d5 0x233636f872d04b9 0x20fa467c26d0725) (w 0x15742af88f70776 0x235e35988ee91a7 0xa721cec55d0739 0x70440c4b2184aa)))) (q (q (q (w 0x23d4293881896db 0x2fbe1b288f4974b 0xe5a5fec269072d 0xd9466e4c3784da) (w 0x1cd414e4c3d8a62 0x313604f8b709883 0x315e2ba85710801 0x31761c98325072d)) (q (w 0x23ac008800f1111 0x31962b786d298c3 0x8aa634c4950fe5 0x3182115c02f054a) (w 0xeec3694c618016 0x31d604b82ac98db 0xaaa63dc1151031 0x9a41c94ca185aa))) (q (q (w 0x334e05284869997 0x33665c6822f055d 0x2bca66dc3250da1 0x7340cc4af3822a) (w 0x2b42424cdd82aa 0x168c32b868699fb 0x344e180838e9a23 0x222210bc2170cbd)) (q (w 0x1132698c15d02b6 0x34ce306860708c6 0x1662630c8eb18c1 0x1adc46d4d35895e) (w 0xc1c1c84d3791ca 0x34ee35488f69a73 0x11845e34d3d91ca 0xf8a5e3c483090a)))))) (q (q (q (q (q (w 0x2df447a4d3f877a 0xab25bec5310a46 0x17546484d41813e 0x173c1174c918572) (w 0x1a4c50985c08b9f 0x350e14886d29427 0x145e01a8517025d 0xf9a6a2c247045d)) (q (w 0x8841544d47839e 0xeb41d58c609a93 0xe4c07d838e9a97 0x353e146863c9a9b) (w 0x31a26a8c00d025d 0x22ee45d8a670136 0x197a533c1430311 0x1d0c3e682fb0d56))) (q (q (w 0x6f441c4c69862a 0x105c04c84849aa7 0x355e106829e9aab 0xc2a6acc4a908fd) (w 0xb40f74d5b864e 0xb245814d5d81ee 0x1cf414f4d5f83fe 0x2a6654c83d68e7b)) (q (w 0x12126b0c0f703dd 0x358e5e78b17962e 0x2eba6b2c277165d 0x7ac1574d6784ce) (w 0xd5454c4d6983da 0x34a60518d289533 0x35ae09481251139 0x20026b6c1c51049)))) (q (q (q (w 0xae415b89870962 0xba412483e29adf 0x35ce09281969ae3 0x1b44367846b0af9) (w 0x35de15c8a989aeb 0x318a6bcc465098d 0x1cd414d4c638572 0x35f616c8c949af7)) (q (w 0x35fe3ab8a930671 0x3606093812314c9 0xe426a8c0071aa1 0x8544c14ce799ce) (w 0x2e562098b949b07 0x31c46c2c4330909 0x2a420c4c718952 0x2ede5db85988833))) (q (q (w 0x2a1a3f8c7f104fd 0x10cc20d4d878822 0x362e0a981989b13 0x1960328067165d) (w 0x1832033c5e70c71 0x289a6c6c60708c6 0x22c3f64a278572 0x1f43fd4d8f8102)) (q (w 0x24b26c7cd8f10d6 0x25b26c8c91b0d52 0x25126c9c98d0d52 0x365e4ab8d958d52) (w 0x18ba6ccc40708ed 0x1aa44bb4d9b892e 0x360c4734d9d937a 0x367e2038af29b07))))) (q (q (q (q (w 0x2a626d0c1210a15 0x1aa44d74da3842a 0x6c43fb4da592e6 0x2bea6d3c91d10ce) (w 0x4846094da98226 0x2204354886e9b57 0x36be24984749b5b 0x36c648b808b10cd)) (q (w 0x2674007800b0ee1 0xb2c162800a9b67 0xb2c1628db29b6b 0xb2c16287ee9b6f) (w 0x3c005888c9b73 0x29c0cd4dbb920e 0x7b40f582a89b7b 0x32ca6dfc00f0016))) (q (q (w 0x32ce15582a900b2 0xe4a6ddc0111b75 0x35346594dc182ba 0x36fe0088dbe9b87) (w 0x97c6e1cdc30725 0x2c007876a9b8b 0x371e43a801110ea 0x372636784fd0ce1)) (q (w 0x2c6e5c0111121 0x3736490825f04ce 0x2484005800f1b95 0x373e05388909b97) (w 0x18ec31f84670c45 0x28405381fc8c47 0x373e0508dce83fb 0x8b26e8ca050d21)))) (q (q (q (w 0x374e0cd8b5b015a 0x37560ad815d1121 0xd0c3038293071d 0x24626ebc2651706) (w 0x19f46ecc923080e 0x2e0c6994ddb8cf6 0x377e194838e9bbb 0x378612482430551)) (q (w 0xee430d8dc90f81 0x378e4e985be9b93 0x136a6f2c3b91395 0x2e743384de789e6) (w 0x2ffe5ff86cc973b 0x181a6afc61f1abd 0x37ae1308de98c36 0x37b612f8b8b0725))) (q (q (w 0x19ba6efc3231bbd 0x127c4a8466f973a 0x157c42d4b9d892a 0x56c4504def8aba) (w 0x2c0a6f8c90302ba 0x209230bc2070c2e 0x18fa6f9c97b0a62 0x127c5034df597be)) (q (w 0x21026fcc1c31bef 0x11d26fdc9030abe 0x184c31d4dfd95c6 0x29c121822e9bff) (w 0x35ca700c2ab0552 0x11a40be4e0382a2 0x35ca702c5750b32 0x2840094d7382b6))))))) (q (q (q (q (q (q (w 0xe42703c0a70136 0x2cc0ce4e098616 0x2c9c70440b39ac2 0x212c2b6897c9c13) (w 0x16c1c9456d9bde 0xe4202dc15d0332 0x1b3a6aec1991aba 0x16c6ae4def8cc2)) (q (w 0x382e23586209abb 0x383636886cf04d2 0xe3a707c32d1bbe 0x11b40384e11876a) (w 0x34ca709c17502f2 0x9a43064e1584d2 0x386633d8d109c2f 0x386e33d859f0ba1))) (q (q (w 0xeb41d58de11b7d 0xfd41fb857e9c3b 0x158e2b685629c3f 0xf9a70fce1f17d5) (w 0x19ec2d14e2186e6 0x3f46a6865704d2 0x382c3684e239a72 0x383c1f14e0b8d9e)) (q (w 0x19f46f34e0f8756 0x70c41e4e258cae 0x87c63a4e278a62 0x12d425d840098eb) (w 0xb401982ac896b 0xb3c1648dc69c53 0x1194543857c9c57 0x18ea716c4fd0af6)))) (q (q (q (w 0x124c2c54e2f8492 0x38ce2ea862a9c63 0xb846e34e358572 0xec41f04e3785b6) (w 0x21f4357886e9c73 0x10ac00d80409c77 0x1254060858d08ee 0x184c6628b788857)) (q (w 0x1b3c71686d2998b 0x17862f0863a9c5b 0x21ba71ec6b310f1 0x1b3a71fc8650d6e) (w 0x21ba720c66b076a 0x39043098e3d9c7a 0x19cc356887c9c87 0x1b1412486a29c8b))) (q (q (w 0x391e2f486390c7e 0x21d45438ae70a82 0x21e2573c6270d76 0x392e52d8e498d5a) (w 0x39362f488750a7a 0x128c3d18d8f1569 0x71c10a86690b16 0x1fb443088670d46)) (q (w 0x38dc71582df0492 0x218c2f488750562 0x37fc72448618912 0x21dc7268e4710c2) (w 0x19e4339867510fa 0x17a42ab8ae710e2 0x2ad60e2881290c3 0x17a46ff8e4510f1))))) (q (q (q (q (w 0x38de1b98e3895cf 0x21f2722cbdf0b29 0x30644094e479c96 0x1224251886b080e) (w 0x19a472288711c8e 0xb7c12488670d46 0x21842f4887515ce 0x21b433c88630ce6)) (q (w 0x21d633a88770cee 0x21d434b8b791c91 0x2186430867310fa 0x371a43ac2df1c71) (w 0x1b3a430ce4310c2 0x218471f4ae78c26 0x306625881de90c3 0x3062721c4bd0801))) (q (q (w 0xf1c3684c19895a 0x94421c85f29c8f 0x6e440945f38d42 0x1aac44046a19072) (w 0x2c2e2938b0a9c93 0x2192725c5570da5 0x74c2cd4e499c92 0x2444293881a9c9b)) (q (w 0x28a62908a289c9f 0x28a441a85231315 0x25a4507895a9453 0x148c4a14a0f9452) (w 0x285c2df4a299042 0x20cc29189889ca3 0x15bc31086d69ca7 0x9ac52746d787f6)))) (q (q (q (w 0x12b425f8d8e949f 0x395e08d88129cab 0x396612682470559 0x2732638c3f518e1) (w 0x31aa72dc3f5089e 0xfd46374c6b8342 0x19cc35789b29cbb 0x97439987729cbf)) (q (w 0x71c4384733888e 0x18b251cca390fda 0xb646304e619732 0x124c4704e6385be) (w 0xb746304e6591e2 0x6a440c4e6785ae 0x39ae5e0859a9cd3 0x238a736c08b11c1))) (q (q (w 0x39a44314c7b98f6 0x39be0df8a7e9cd3 0x2e0a5c0c5b11701 0x16c41b34b838b62) (w 0x169e14885a686cf 0x360257ec09f15f9 0x28e46d3412b8256 0x173e01b85ce9473)) (q (w 0x1fba5a7c1cb169d 0x191c63447ef8022 0x19e254806698d3 0x1ef26afc2071abd) (w 0x68464d47bd8b62 0x2f6621a8bd89937 0x37226c0c2071bad 0x13dc5e34da7840a)))))) (q (q (q (q (q (w 0x37261028e0e978f 0x2da30bc1ff0c2d 0x4c205ac0b5000e 0x388a05bc12d0012) (w 0x14f45e3412d860e 0x359e0068d668263 0x3422654c1d51951 0x71461e4d0987ea)) (q (w 0x358e0568d62987b 0x375e2e6865316b1 0x338264ac3791929 0x1842274ce18c9a) (w 0x36ee4838dba9c1f 0x236c711c1131035 0x41c0a88e129ce3 0x325a083c00d077a))) (q (q (w 0xde41f04c97800e 0xdc2e48d449c27 0x1fcc24f88e68b93 0xf82739c1cf03a6) (w 0xf8273ac369077e 0x101c2e04e7786d2 0x39e622f844c8b83 0x39ee2d985b50c75)) (q (w 0x39f64ab8407135d 0x39fe113821d1605 0x358c20dce5b0835 0x3a0e03186da9d03) (w 0x32ca742c1b91085 0x17544e14e8780be 0x18c1374e89935e 0x317a745c6070c0a)))) (q (q (q (w 0xf6c3674c5f8396 0x177e3db85de9d1b 0x2e523dbc1cb1a7d 0x49c6b44e8f8152) (w 0x125c4a34e918246 0x26c5224e939002 0x2ac052876a948b 0x3a5e0e188129d2b)) (q (w 0x18963038d8d0c49 0x3a664d585d5137d 0x3c74dc0111ad1 0x3a7616282cb1b6a) (w 0x2c00780110f41 0x112c36d4e9f9342 0x74c1f1444b800e 0x3a8e1348dc29d43))) (q (q (w 0x2c2237c46f00e5 0xeac6df4ea580b2 0x3d41c84ea7875a 0x3aae45283909d53) (w 0x3ab61d58205160a 0x2407a822d0691 0x3abe3098c9c845b 0x204a758c61f0da5)) (q (w 0x19bc6394eb38a4e 0x440f84eb58c3e 0x3ade2d8800b001e 0x7aa75cc2fd0fdd) (w 0x125c4a941eb8022 0x1c743a94ebb9016 0xe4c030815e8ea7 0x2e944714ebd9a9a))))) (q (q (q (q (w 0x3b0608a8b429d7f 0x192761c5d50d1d 0x5ac0b480ff0202 0x4fc09e86e480cb) (w 0x3b1e57b8b589d8b 0x1822764c097055d 0xb7475c4ecb887e 0xc141c74ecd85ae)) (q (w 0x3b4633786ce9d9f 0xeb41328ecf1b4d 0x3b442a486709d9f 0x2d8c51045499c16) (w 0x15241488ed09da7 0x189414886069dab 0x3b6635388789daf 0x18fa76dc5d50b7d))) (q (q (w 0xb2c6a44edd895a 0x3b86203886a9dbf 0x3b7a075c40701d5 0x46c5a44edf84d2) (w 0x3ada5a4c35b0a4e 0xe42771cddf1bc2 0x2a3c1e84ee5876a 0x3c00888149dcf)) (q (w 0x3ba6415800b1056 0x44007800b0f49 0x2c0f64eeb932a 0x8544704eed8022) (w 0x277c2df4eef929a 0x5060a0884a93bf 0x15f2778c6ad121d 0x16244c44ef389ee)))) (q (q (q (w 0xa7439d8a690d5a 0x397e72f89749deb 0x240447f87871035 0x95412c8393121e) (w 0x4646c78e5f1dea 0x317c0b78e5d10c2 0x13dc20084311de6 0x14645e286d10aae)) (q (w 0x18cc35186730cee 0x16d4309861d0b4e 0x2b741f1819f0d9e 0xf8416c82e30562) (w 0x2dac3568eea84b3 0x3c0058db303da 0x19843358eb70022 0xb641a882590b6e))) (q (q (w 0x1ac46dd425987c2 0x1e1e6d983b106a3 0xefc1d883c306a1 0x18e42c785429cbb) (w 0x16cc2da8a9f0d46 0xffe1fc85b707fe 0xf0c1df86730f0d 0xffc008454384b2)) (q (w 0xefc1e186770a86 0x1ac44d943ff84b2 0x3bc448545438d6a 0x37fc1d885438a86) (w 0xb7c12c85e90ce6 0x5340a0425987fe 0xe3c35a8dba8283 0x3bac6d981ed1cba)))))))) (q (q (q (q (q (q (q (w 0x3c3f780110016 0xdc42da86130c3e 0xffe339825906e6 0x1a641ff8e8d0c75) (w 0x1b3a12cc2590d36 0x39ec6df43ff8762 0x1e1e04089528d37 0x242e09081131045)) (q (w 0x22823d7c2150f5d 0x397600780110016 0x6f60de81b90fd1 0x5f40bc805700e1) (w 0x5140a688389cbf 0x3a360a18840828b 0x200263dc90b18f5 0x3972775c1a9035a))) (q (q (w 0x2b3c14e4e5d9302 0x44005876e9de3 0xf8a3b7c991001e 0xd6c4164991877e) (w 0x36ce0088db29de7 0x11d277ac2151601 0x26b253ac29d14ea 0x18fa77bc8f5042a)) (q (w 0x22c23c4ef98962 0x3bf6090833c9df7 0x38d277fc1cf07c9 0x16fa5b9c2b916e6) (w 0x37a2321c68f0c86 0x95414d4de984ca 0x3c0601681969c6b 0x209a781c2b907a9)))) (q (q (q (w 0x46c54c4f058356 0xd540d583d29e0f 0x3c2e35b896c9e13 0x2bea786c6ab1319) (w 0x1f3a787c2b700fa 0x271c49347458e8a 0x92417349c7975a 0x20b40d58876975b)) (q (w 0x3c4e16883e49e23 0x3c561aa8b8718c5 0xf9278bc09b1941 0x1adc4ac4f1985ae) (w 0x3c7610f82ac9e37 0x21b278fc1d30331 0xe841d24f2180fa 0xe966ae81968743))) (q (q (w 0x1abc4ac4d5d82aa 0x3c966ae886c9e47 0x97268bcd170f9d 0x15943b64f27809e) (w 0x3c9c14f45658ad2 0x14b46284f278536 0xa7400f821a98a3 0x26c66e4f298536)) (q (w 0x3cb663d886c9e57 0x2992797c1551945 0x7341d24f3182ae 0x1b0c3154f3382aa) (w 0x6ac41146c38d1e 0x1b7c3928f289e6b 0x2ca6594895a8e4b 0x1842794c09b0331))))) (q (q (q (q (w 0x24457f461188b6 0x3cde1148a6495ff 0xaaa79cc55d0b15 0x30f44114f3b814a) (w 0x3cfe0a98be09e7b 0xebc0aa81cb0749 0x3d0e30084829e83 0x3d1616782c91131)) (q (w 0x18227a3c6a912b1 0x166a7a4c6150892 0x15c425a4f4b895e 0x2d827a6c59b0b2e) (w 0xb0c6cd4f4f8b3a 0x3d4e0e088229ea3 0x21247aac1b71045 0x3d66106833e9eaf))) (q (q (w 0x38c27adc0750559 0x3ce27aec9d70f32 0xdc43db4f39893e 0x2e1e5c38f088f6f) (w 0x1b627afc20d1491 0xb4466b4f61823e 0xb1419188989ec7 0x3d961f283e30596)) (q (w 0xc96192832315b9 0x2b763fe81c31045 0x392a7b3c5e51bfd 0x18b42c58e4b8c1e) (w 0x1d743af8b0914d2 0x3dae2e784849ed3 0x61a7b6c02f1a89 0x2aba7b7c9d70706)))) (q (q (q (w 0x2abe0c3871106fa 0x5f278dcf1b11fd 0x12d40668f7189f6 0x18b27b9c5970b32) (w 0x19843684f75893e 0x27346bc84829eef 0x3de62498a069af3 0x165436684891961)) (q (w 0x1002658c5190cb2 0x3dee31e8b0708d6 0x3d8212dc9f304b5 0xdc41f1411d823a) (w 0x166c2ba8bc49ec3 0x19a425145758b32 0x21c04186e29efb 0x3e0633186d09eff))) (q (q (w 0x18f27c1cc5f1091 0x12fc2cc4f858c26 0x76c69a4f8783a2 0x3dee27b8f7a9f13) (w 0x3f632b80fd1c49 0xa727c5ca870b2d 0x1e3c2994f8d945e 0xa4430443f387e6)) (q (w 0x12dc7214533850a 0xb8416d88988f1f 0x3e3e19486ce9c87 0x3e3a73fce7f0551) (w 0x10dc7164f8f865a 0x139c32f4f918c7a 0x2ea2273c68f0d26 0x36145de4ba98af6)))))) (q (q (q (q (q (w 0x3e562f584009f27 0x2a1a7cbcbc50b2d 0x3cd44364f998976 0x3d4e7a989189f37) (w 0x25d27cec6a512cd 0x25e27cfc6a70d52 0x22d417d4fa18d4a 0x270c2ae897a916b)) (q (w 0x2d9e15b8b669f47 0x1ffa678c26719e1 0x1c2c0a74fa58d52 0x28bc150414f800a) (w 0xab27d3c18b0e17 0xfb42874fa98156 0xab408c4fab87d2 0x79c07688b49f5b))) (q (q (w 0x3ebe15f83d6916b 0x2ab463f4fb186a6 0x1d4c1d44fb38242 0x1d4e2a38c0a8753) (w 0x3e827dac0a51719 0x1a944d94fa18d52 0x101c5ab4fb78d4e 0x3eee6f681189f73)) (q (w 0xaba764c2691d91 0x124c4044fbd8156 0x27023fdcb9d0ff6 0x2e767d0897d0d5e) (w 0x2612606c1431819 0x1a9c47b4fbf8d4e 0xd5408d8b889f83 0x26dc359897c9f87)))) (q (q (q (w 0xb1c1554f9f9f3e 0x3c527e3c25f1f8b 0x39b44314fc98236 0x20646d588129cdb) (w 0x3b6676c88809f97 0x2fbe5a68bef1031 0x2d365a68bb11039 0x2ec62818c7b1cad)) (q (w 0x395e41286a9106d 0x3bc0268021029d 0x303c0c5850b0a1a 0x1e8c3cc8a1f154e) (w 0x22c0c54021822a 0x3bb27e6c115029f 0x3c0af4eed801e 0x1acc4d94fcf8022))) (q (q (w 0x34343024fd18d5e 0x3f4467987709a1b 0xed472e4fd38d5e 0x20f44dc4e5d8772) (w 0xc5445a4fd59016 0x30362af8c0c9faf 0x3f6632c85571ba1 0x3f6e25882e11f09)) (q (w 0x36ca755ceab071d 0x3f763568db3933a 0x253e4a286b3129d 0x3f7e15b80811689) (w 0x1fca758c3b91d61 0xadc7f0c80d06ae 0x1c4a7f1c3d507a6 0x1ab44dc4c8b9916))))) (q (q (q (q (w 0x311e15c8c469fcb 0x38c27f3c6ad1361 0x3fa66238bfb97f6 0x3fae407855d0ffd) (w 0x28aa7f6c05902bd 0xea27f7ce3114d6 0x3fc618b8277046a 0x3fce4bb86b31361)) (q (w 0x3fd67768fcf072d 0x159e2b585670ed9 0x3fde49986b31271 0x25f27fcc0f10b51) (w 0x16ac3464ffb8d56 0x48447245af8b5e 0x2a5c77e4ffd92b2 0x1d4e2a68752952f))) (q (q (w 0x3ffe36086bd182d 0x1c5e38b87530b11 0x215a3a9c4b11f09 0x1ab44bc50018abe) (w 0x3cc24bacfd112ea 0x240af4f3182b2 0x1abc4b34fd1800e 0x3b92802c9592007)) (q (w 0x3fd2803c00f1d72 0x53446d4ff58fde 0x3fee35b8ffaa013 0xcfa805c6b712f5) (w 0x2a9c0754b2b9656 0x8542e040eb95c6 0x26f435389b08b83 0xd5c2908692a01b)))) (q (q (q (w 0x404646b88e4a01f 0x38c2809c4070b85 0x255280ac3d514d6 0x3a7a80bc8e106ae) (w 0x1e5a80ccc6106ae 0x406e007800b0022 0x40761e483c71b75 0x188e31d82930c45)) (q (w 0xcfa45ec5d31179 0x210a80fc38f05e2 0x157c4215021834e 0x40960ac8890a047) (w 0x934813c2851dd9 0x152416f87eea053 0x258a2a4c3b11596 0x3ad2815c9670d5a))) (q (q (w 0x1ab44db502d8786 0x40be16e8dba936f 0x40c61e183bf1d6d 0x29dc533503385be) (w 0x6c43f54a778abe 0xefc7055035834e 0x1acc4bd5037840a 0x25ca81dc9b52073)) (q (w 0x270a81ec9a70d66 0xba281fc9110d56 0x1fb2820c201040a 0x21926a9d0351aa6) (w 0x29ea432c8fd0116 0x1bd42154a7b9ff6 0x1aac45c442b8ace 0x1aac4e04ffb9b76))))))) (q (q (q (q (q (q (w 0x1a9448750358d62 0x203a81ad0351226 0x68c426480f9f4a 0x410e35589569f4b) (w 0x25c2786cf0d1205 0xeb478c50458d52 0x412616c83e0a08f 0x412e35786b7121d)) (q (w 0x41360d981ad1039 0x413e41286b71035 0x412c48086b112f1 0x2ad60d98ab4a0a3) (w 0x20ca829c155164d 0x1c5a82ac8250d5e 0x227238bc1150a46 0x415e008800f0016))) (q (q (w 0x416648486b712e5 0x416e41286b3105d 0x41764ac86b312c5 0x1a840d681a71021) (w 0xf8417181de8d43 0x101c4d4505f87c6 0x20842988954a0c3 0x41965168588a0c7)) (q (w 0xe3a833c2bb0c59 0x41ae3f790699dda 0x1adc82bc97120ad 0x14c4488506d9b76) (w 0x24a4357891aa0df 0x41ce16b8efea0e3 0x315283aceed1a31 0x1adc3fa4c55839e)))) (q (q (q (w 0x70c3f550778ffe 0x406a0dec1bd1022 0x41ca80dcee90372 0x41bc40d50798786) (w 0x41ee03e818aa0df 0x36ca83ec6a7105d 0x124c4f4507f8d4a 0x16042c4858b20c6)) (q (w 0x3a5e0d88e9693d3 0x3a5c3f681ad0fd1 0x29c61b68a709d2f 0x42064a280810ffd) (w 0x420e41881b910a9 0x213a842c1550725 0x3ba680d8ee90372 0x5d40bd84ff0211))) (q (q (w 0x13fe0ea8cd082f7 0x40b268ec3c51a39 0x184c745501b840a 0x40b633f90509d17) (w 0x26de7db89b71381 0x417a7dbc67f1739 0x3ab466283e302de 0xe3c1c88eed06d2)) (q (w 0x2b2c12c901b1d72 0x7540af501b8762 0x9b41f1822d05d2 0xe3c1c883691cee) (w 0x19e46d38eb920ae 0x25d434183b11596 0x3edc33f901b0e2e 0x6b42c08297205a))))) (q (q (q (q (w 0x25dc0108bf8a037 0x1c5c3ff889b1266 0xb7416f81df02c6 0x3edc1d88e3907c6) (w 0x406c1b6902d06f6 0x860d685810a46 0x25f280dc6b71289 0x22e282fc913029a)) (q (w 0x1254405507fa0fe 0x3e744b5508792a6 0x22c82188649f3b 0x270c35289bea087) (w 0x3ab617e8eaca113 0x37f63cc84951bf9 0x7aa824c3c32091 0x382a0f5c00f0016))) (q (q (w 0xf0c6874817902e 0x406e80d88fc9a1f 0x23fa604cc091219 0x19bc687508b8d62) (w 0x36ca846c3c30c36 0x37ec480435186a2 0x1a148458b429bf7 0x7540bc508b8666)) (q (w 0x19fc342900482f3 0x19fc71d40218042 0x1aac41b40218042 0xa44174508f9036) (w 0x424e0a18900a123 0x175424f82bb0c5d 0x425e15d8882a12b 0x30b66168c251095)))) (q (q (q (w 0x42664dc86af12ed 0x4152528ca510539 0x22a2010c67f0042 0x3ae468c8391045a) (w 0xb7c1d88acb1afa 0x2b0a116ce390d06 0x2dfc137415382a6 0x22a6354889c84df)) (q (w 0x2772561c6b71095 0x1e1c40549dd8782 0x2dfe2308e0e8f0f 0x3a5214ac29508dd) (w 0xa5c4e3446f815a 0x2ec61998bb0938f 0x4232707c3bb2039 0x72479f4e95840a))) (q (q (w 0x1e9e1fe87a69e7f 0x41a754c0f71d51 0x39ec5814107840a 0x31e62b78c789607) (w 0x3ad22efc5ab0bbd 0x16b43084eb5840a 0x18467e9904a8b5b 0x192787c1af1e1d)) (q (w 0x74c5f24065836a 0x41e0e5810697cb 0x3dea63cc66318f1 0x69c6064f7b9cf6) (w 0x29de0d38a76981b 0x181c1c785b50fdd 0x36048344fd3960a 0x7b26c0ce7b0686)))))) (q (q (q (q (q (w 0x2052091c1270246 0x1dfa80ec7970372 0x205400987a11c4e 0x1fec778858c8027) (w 0x67403a80130152 0x9b416f860f068e 0xc0c2a48eb91da2 0xe4412a828505fa)) (q (w 0x3edc1d88acb19d6 0x283c15881cf033e 0xe3a009c5810042 0x3b4414882710a92) (w 0x25ea2a4c3b11d5a 0x25cc756c9771c66 0x16243ce86af1612 0x1ffc2af87ea9de3))) (q (q (w 0x3bc4516883d20d3 0x4104768860f1faa 0x3bc62c08a0f0562 0x1b3c230866d0af9) (w 0x184c7578eed0c0a 0x2d647788b6b05be 0x5742a48ecf0d06 0x2b2c2c082970026)) (q (w 0x73c0e5819f0762 0x19e47db8e390042 0x3bc61458eec8027 0xe3c75c8da712e9) (w 0xda41b78ed11de2 0xec4565801306da 0x1fbc83a40139f6e 0xdb41b48ecf06df)))) (q (q (q (w 0xf8c1f28d1f0a92 0xec4565801300b6 0x4e7db8021052e 0x15f41fa84651779) (w 0x82436986cf09fa 0x4e00990508043 0x39da2a4c6b11b65 0x9c268fc3bf2082)) (q (w 0xda44c84e77850a 0x1a1433f80129323 0x2624357896c8027 0x74c7eac0131d9f) (w 0x1ac448150758cfe 0x3b867708876a11b 0x426e40685270fd1 0x4276484840711f9))) (q (q (w 0xdb41b483df1b01 0x38ea116c3b1045a 0x20226c0c67f20ea 0x202c406880519be) (w 0xdb41588e3899bf 0x2b2c12a8ef1053a 0x1914346509f8762 0x191631589bb1372)) (q (w 0x18b4395849b0ed9 0x26ac4d4821b099a 0x19142d5841f0b76 0x2bcc2858cdf004a) (w 0x3eac3898b0913e6 0x4540c587111542 0x26fc357897a804b 0xac414f80250a4e))))) (q (q (q (q (w 0x3ae4118836d1c72 0x1c4c39c909f1a32 0x2b2c19981150316 0xa5c68f8ed10c1e) (w 0x1abc3ff40258762 0x9403e821b9016 0x1a0c116900520aa 0x360483a819f052e)) (q (w 0x7647db89751d2a 0x19fc8288fd503b6 0xd0c1c740258cf2 0x166c6418544845b) (w 0x126e5f184c5083f 0x165a266ce4f11fd 0x20922b8c5711ee2 0x191643787ff0352))) (q (q (w 0x299a395c1a90fd5 0x25e442b807d0346 0x204a66fc87d1016 0x68442d4c2f985e) (w 0xeac74f4d1f9102 0xda483f4d81875a 0x30bc0d0872a9ee3 0x3f5684689888e57)) (q (w 0x143446c840712e5 0x42361d89050a0eb 0x427e5ce802507c6 0x186c7788eb91a31) (w 0x41445658ed11daa 0x264484f836d07ca 0xd4276ac025173a 0xdb476a83b10786)))) (q (q (q (w 0x945ce8991213e 0x36cc35790569dab 0x26445388aef213f 0x19e40128b9d1daa) (w 0x264624b8d98804b 0x20ba6cccfab1261 0x9276ac9630a4e 0xb2c08c40258cfe)) (q (w 0x2442850c0251f57 0x9a481a500ba016 0x428e08c821d0552 0x428a852c21d15a9) (w 0x428685089b7004a 0x240a7e9c2691fa5 0x40d247fc8ff0a42 0x2d641f082c51fa6))) (q (q (w 0xf7c7519034a147 0x9408c90a12146 0x20b2850c683136e 0x1892851c9610a4e) (w 0x40d4853c3ad04d2 0x4643418b59136e 0x26da854d0a1004a 0x46473d8ea7214a)) (q (w 0x42841ee90a9004a 0x3dc41f14ea7a06a 0x26da7b8c2c50596 0x26de5ac8f71214e) (w 0xf9c1d6836d20fd 0x4644db8bd307ca 0x26de0128ea70d06 0x354c4008fa510e1)))))))))) (q (q (q (q (q (q (w 0x26de4db90349aa7 0x21da7b8c0250231 0x1a6a7d2c8510342 0x29c408c82d317a6) (w 0xa4c1438e7e8d37 0x81c16c83e50232 0x9475389b70d36 0xf0455b40258cfe)) (q (w 0x26de0d0884c8d37 0x29c64d482bb1009 0x215a012c6850049 0x263255bc8330342) (w 0x1a9c4da4e7f9f7e 0x3efe0d088349d4f 0x42927b8c6851ee1 0xec474a8fd30596))) (q (q (w 0x947b88b5912ea 0x1b4a012d0510cfe 0x3c2c4814f71950e 0x20e40da87ec9fa7) (w 0x92395c72b185e 0x1dc37240258cfe 0x30be358890c80ef 0x25ea83fc8ff1221)) (q (w 0x43403b50a18abe 0xf0c78c40778222 0xf942d386d28223 0x3c662bb83c50b32) (w 0x2fe2012c6830049 0x183c52750a78362 0x42a61b28c90949f 0x41368268ab510cd)))) (q (q (q (w 0x2322855c1c30fed 0x71c70350ad82b6 0x71440a4dcf9b9e 0x6640ae8dd5102b) (w 0x42b4826819f1b9e 0x206a6e7c19f209a 0x2fda703c8f9038a 0x401a35ec6bf0d7a)) (q (w 0x246a856c3930772 0x41c2857c9250d66 0x98c80350b18cfe 0x55c8125007a15a) (w 0x375443381a71086 0x409601290b09bab 0x26aa856c36520a9 0xd9464889730d5e))) (q (q (w 0x409408c867f20aa 0x19fc2989054a163 0xeec6ae50b1a162 0x71482688112167) (w 0x94858819f037e 0x2d12812d0251f6e 0xe5c1c882550732 0xe4418181eca163)) (q (w 0x1abc4a250b58726 0x5543cb50b792a6 0x19fc84c479782b6 0x35ec1ea5025a04a) (w 0x42e61b288329af7 0x42ee47c86b71235 0x41dc85ec0931a45 0x42fe51a8489093e))))) (q (q (q (q (w 0x2f84855d0ab1039 0x1adc44e50c1833e 0x148484550c3911a 0x40868108866a117) (w 0x38c2812d0252059 0x43164ac88490abe 0x181c10e85b5200d 0x25d4803c2671da6)) (q (w 0x99c1cb830516b2 0x124c85f901aa18f 0x18a41588a4ea17f 0x16343ce8b090c5e) (w 0x28d482c85d5217e 0x40947db90c72116 0x25d45ac860c949f 0x422e02f80610cfe))) (q (q (w 0xc0c1cb4a4f949e 0x19fc3b850bf84d2 0x432644e86af218f 0x432e0f781ed072d) (w 0x432c44686b1218d 0x431e33f8974911b 0x4094446902d217e 0x408c48d488d949e)) (q (w 0x8746f08348a047 0xed41dc85b50022 0x25d41348d4d0c0e 0x3d407d867f16b2) (w 0x27b62ce89ec843b 0x2234864821d2059 0x22368128fb7149e 0x40840df81b31071)))) (q (q (q (w 0x245c0d9886a949f 0x248c0d98876a043 0x205640a8890a193 0x1daa448c3bb2169) (w 0x293c6ea81570366 0x22346e7902c8ed7 0x3f9a446d025004a 0xc145ac89b9200e)) (q (w 0x26e26e7c267072e 0x3f9e48686b10cfe 0x19fc7f24dcf9b9e 0x3f9c3bf90bf1362) (w 0x22348128fb71b9e 0x422c10e877e9363 0x40947db89b11fce 0x19fc4df421d911a))) (q (q (w 0x87610e897b0d5e 0x1dfe0ad815d0f41 0x3282446c40712a5 0x22344d549b18122) (w 0x3eba446c8d90a1a 0x319c200436386c6 0xff42318bbc91b3 0x319e637847f07ea)) (q (w 0x41526e7c6a91501 0x215c2af8faf987a 0x9b485a88910732 0x2e744ba892916d6) (w 0x19fc3578b592096 0x305a448c21d004a 0x155c5bc8659215a 0xe644ac85211f5e)))))) (q (q (q (q (q (w 0x2dac13690b50d0a 0x2d648288b9d12ea 0xa1c7454faf9236 0x19fc7d74fb796d6) (w 0x224610e80251122 0x245a66dc32719b5 0x1aac84e4dd99bb2 0x2d7c0f64faf9cfa)) (q (w 0x847684fe596d6 0x2d643098b6b0716 0x25d45ac8fe502ae 0x2e74448821d0b02) (w 0x16436d4021a0a2 0x19fc01046db80c2 0x11f623e844c8043 0x1fa2448d0431c91))) (q (q (w 0x2f84724c1c7038a 0x232440a819f2182 0x6cc6e54815833e 0x9440a904c9193) (w 0x6fc3cb48158042 0x1daa3cbcdd502ba 0x42f23b5ca4f02b2 0x1e5c8164be18962)) (q (w 0x9440a904d004a 0x27c65040218042 0x2ffc1e586d0902b 0x37560e6819a97ff) (w 0x3c625cccb991c65 0x6ac4104f1983b2 0xfd430c88849fcb 0x401e0568d689fcf)))) (q (q (q (w 0x1efc3e986c307a1 0x1b0e3d989d30ec2 0x3492812c36516e5 0xb923f2c7e50b66) (w 0x16d431c4d2584d2 0xae454745b38b66 0x28c6914a8f9456 0x40b616186ea9a47)) (q (w 0x3cb2821c5391619 0x85419e8bb19762 0x128463c8a909e5b 0x3bb2845c4ad2097) (w 0x6ec3f4509d85b2 0x1ed609487b4a15b 0x2082860c15102ed 0x7043f550cb8a4e))) (q (q (w 0x42b440847eb836e 0x43366a8819ca15b 0x1ca867cd61032d 0x90c1f3428f851e) (w 0x9341428d24a1a3 0x349631e86070c72 0x3362869c1d30b2d 0x19cc4e550d584ce)) (q (w 0x4a4054819ca1af 0x9a476b8b70a1b3 0x1fae3f590aca1b7 0x2372856cbd306ed) (w 0x3bd446e50dd969a 0x437e4338db11246 0x21c2870c113106d 0x3a5e74b88271dd6))))) (q (q (q (q (w 0x246a775d021128d 0x71c48d50218366 0x408443750e38ffe 0x3d861de8f60a043) (w 0x439641781b710a5 0x2094873c1b71095 0x21bc0d2884aa1d3 0x20740d08866a1d7)) (q (w 0x6ac40848439086 0x35b66b6891aa1db 0xf92877c1291ac1 0x44c4ed50f183b6) (w 0x37f42c54f099e12 0x20026fec4950102 0x392672488270382 0x25b2879c2df1c41))) (q (q (w 0xb6c82b50f5a042 0x119442f50f785c2 0x43e66688e9690bf 0x43ee232846b1779) (w 0x217a87ecc050c75 0x1fa242fc4610a66 0x12ec2cd50ff8356 0xd0607b8340a203)) (q (w 0x3882876c1a521d9 0x124c4bb4e218596 0x6944385103928a 0x293e527891d109a) (w 0x413448e8f0510e1 0x413654e81869e0b 0x139a882c613086d 0xfd468a51078f9e)))) (q (q (w 0x21ac249887a9a2b 0x1e646f98588a213 0xf42885c18713ae 0x42ac48e510d8572) (w 0x1acc4b650ab9c92 0x76c880510f930a 0x44463c58876a203 0x1e645cbcf6f172d)) (q (w 0x14e45434f6f8f46 0x444e35989948a73 0xf5a88ac67b12e5 0x6dc41c511797de) (w 0x210e42190ed1026 0x1fca876c14318d5 0x88cc805042a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,106115153797167),(16,9150620989088540336225),(18,16644579511),(29,693282995252667918627511648273),(34,954875282531164297),(40,827043686533867342118183862342),(45,846779545021571211),(50,3166841946425577600608726120151796729356886022),(51,1121528814205788361),(59,1012654900665982928595003252751),(89,510085402036187522577743298694),(90,927837191354318991),(91,117659959279767),(117,562165413741641321675455296180960576946210),(126,9003105606939358675099),(131,7121258451406152687760),(136,1139516820207960209),(140,1425454),(142,117570471175457090184601610),(145,824252750724522122),(149,824246153117778006),(150,9003105586046356021395),(152,1026942225639661710),(160,85765866643483),(162,711654509138894875),(167,10551893420373096783894),(169,932333094467510411),(187,66498742218955219549765772),(188,66498041368780108440174737),(189,56826155070416369027793036),(194,240188175866838093827227697166),(222,85771571437601),(245,1026919682631073959),(246,94018043199622),(247,98416089710726),(248,124804368777350),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,815247750492995727),(261,194621209395299),(267,2515308503280075497716417898545186),(268,10847144907794660253702),(269,16241524752),(270,9150666050926625734753),(277,100067437764751),(278,846779546699489450),(279,1035927981128999046),(299,2170465435547780508135207559380998),(300,139104932995265),(301,1896143544348737592),(302,10994736881380184383498),(311,6862972516324592582815),(312,1053937981860438154),(319,9335174022963675136160),(327,918831641232777354),(330,130302598029450),(373,1080969475564880016),(374,102815746965555),(381,11289920815357093109778),(388,8965964399367460831366),(389,1089971177462849682),(396,29319845686869884500394006),(400,127243722429311588778786836),(402,1085473625216540847),(407,123708816728209),(408,9335169527061367455956),(416,102266997989527),(424,1089973376486047912),(433,11806461178465904492561),(435,1859799),(439,76472970675220451356410024),(442,136352328261814),(444,136351858475181),(462,309514329630174497402702397472),(464,123617277192009961460531234),(466,846779545021571226),(468,2515266397298923014271456770277404),(505,2434136767347830231678982132613144),(511,1139544861982597307),(514,2028466291749552967052931537059858),(516,36573216146123571549315086),(517,886463599420017561080559157320),(518,12027736546106405347334),(524,1040445877024710791),(525,579425459516324627911827079302),(527,9150598488137800417440),(533,17678366104435189346673272208154565777410110947572537050144782),(535,132506990485703),(539,132506990485680),(547,12175328519691929477130),(549,8671005660219421343883),(567,932341339932188702),(574,941364485930737802),(584,8671005660219488985293),(589,614090803336724210853124243600),(593,1085492868750647503),(594,1026937277300465809),(602,1026944424327389329),(614,1117010367815032890),(618,12470512453668838203410),(620,581901340111485295569820836040),(627,931043344219167655751412285492),(639,1085473625686122641),(651,109413622014098),(665,129206173704365),(667,1121521666105204940),(668,9335079445721964552407),(670,125359158403281),(673,16242262202),(676,1089970077414260795),(689,138553498763357),(690,123315045737123898500644930),(691,123314123386407213708361757),(694,138548934877277),(696,8301994203254759858316),(698,9187505493131415257245),(701,1139536064882999453),(706,626471110755867013863351468170),(719,16242262243),(721,15705358563),(722,9335137998015013961932),(723,130307833077937),(724,4316799350066922192914),(726,307042076882487431396084695084),(727,206716307021912),(729,16175112400),(736,108202698242195238399959087),(740,128106460790951),(743,109413622153383),(747,1085496717980852429),(748,1349335297463611990350640413746811213680492578),(750,2271889873848535090615370251567138),(751,297137347494716228791800496162),(752,1121528814205984944),(758,1117024664621465800),(759,1080992019110232232),(760,1117020816129196200),(761,131957033476281),(776,8929070894726830407771),(779,9150670557278186635437),(784,1080994218401956012),(785,9298244509318241558704),(786,9298240006267967209642),(801,931039112868091513011654033446),(802,86871083008033),(808,1139547610761887961),(813,13872496542212319518776),(814,2515308503280075497729613917339700),(815,13724936101522781667380),(823,9150688575525389566132),(824,1117027414004367540),(845,869290946961080477),(846,76473745654662473696542925),(848,86871888371745),(860,15053101673180065120314),(862,37783248837967956473675808),(865,888878731603387024313852297264),(875,626471413208890032881357258924),(876,14351864145614343323654),(877,8486466158036507517062),(878,14499438098204019736582),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,3449143),(885,34155991687204313848217632),(886,1932097572630560800),(887,3547439),(889,3285257),(890,3350793),(891,3318029),(893,3481873),(894,3514641),(895,3547409),(896,3318037),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(902,3416349),(903,3023135),(906,3514655),(907,3579078225696647274521),(908,14499591230488700059682),(909,14647165183078376472610),(910,14794739135668052885538),(911,3187043),(912,3187015),(913,788217906391629963),(914,411078048925814595148352666896638757109794),(917,86871888756769),(918,3186987),(921,262470491963684848499740205066),(922,2629935),(924,3481903),(926,34155991687194967395319822),(927,3186995),(930,3055923),(931,14647165200672710262850),(932,2892087),(933,2548015),(936,3547447),(937,9335137998013738647697),(938,80273610948675),(944,3547457),(945,3318087),(946,29319845722928921377816598),(947,3318099),(948,14942313105852063088706),(949,58035339135439730027274273),(950,15052993570294320398402),(951,1035926881885814886),(952,1089951383434608754),(954,24181431311140196295327758),(956,11437373169657520209951),(957,3514703),(959,9150427321111833264248),(961,16926990841650492131713038),(963,8929151952371149299727),(965,13208413754460270772294),(967,1085492868750647441),(968,3383643),(969,3416411),(971,58035339139943329654644769),(975,1121528814205984976),(976,1116972981198831736),(978,1053922586415644778),(979,8892389116998885998797),(981,4103505916690493054526937070523963172245274690),(982,12987052816778589241376),(983,31435871654542306642878486),(986,968361891486376071),(987,1121502422235340957),(989,1139543212648243401),(990,1090000867430719627),(992,1139539913106481325),(993,1062978719843991756),(994,122408203798455938494070850),(997,1139544860908806325),(1000,1089975025887764626),(1002,109412615340170),(1003,100949254004974105169363023),(1007,113808983597127),(1008,1139544311153000629),(1009,1139544312226742453),(1010,623996742093032377856596467912),(1011,96723400612527874823880736),(1013,85771571175457),(1015,1026919683100868776),(1016,76473745596118427319787680),(1021,1080977169931051089),(1031,16912613392),(1034,1085481321395208337),(1035,9335151511563211866289),(1053,11806208973589243494429),(1054,34156139337730741036646417),(1057,105563720744993),(1071,1085496717645291693),(1072,9335174030106943537182),(1074,7600896314764337471503),(1082,9335137974922652352681),(1089,34155991763778151360233489),(1090,9335151509363786260680),(1092,819735405792378934),(1094,846824135369716858559388114966),(1096,9298086856938037305359),(1097,963870385950048399),(1100,963869287847886934),(1102,80273610948698),(1104,1008886590141939808),(1106,1053937981860438171),(1108,80273610948733),(1110,8633918497494601515146),(1112,34156139261156903793066016),(1114,282270278373146871828672757766),(1116,1135006073687965820),(1117,55011991501149145550733358),(1118,1612416774937829414),(1119,932333094467453073),(1121,74055672631994578025996458),(1123,116009685147786),(1124,58035080944080237218766879),(1125,936862535436583047),(1126,2150183023526277184971203076702218),(1127,1058449279075696779),(1128,1139547609687875765),(1129,57128644878783260614418486),(1131,128655075008566),(1132,626472622171585122908642083016),(1151,8265105217604838694970),(1157,117651435413527),(1191,15705161806),(1210,1982698),(1224,100949475365900790123339790),(1234,869297544769192109),(1240,1085463728873414795),(1243,8264843959342521901081),(1250,13429788191944845393964),(1251,1080969473349263407),(1252,12322934001327489499206),(1253,8929070911221921120426),(1254,113813011112078),(1255,1139540462862180509),(1256,11142049619144025038865),(1257,3383655),(1258,2941249),(1259,3383583),(1260,2629919),(1261,1445673074652561430),(1262,1085473624679514269),(1263,1364647868610920486),(1264,9150621011627119288416),(1265,1117019166458298457),(1266,8486047271590759768153),(1267,3088695),(1268,106394622792125094088638496),(1269,1058459725644046478),(1270,68611004897670781668360230),(1271,1292568830941724704),(1272,103366643826715),(1273,3449209),(1274,1445722007819452472),(1275,1445722008624889912),(1276,36574286156377732283760672),(1277,12618090910408166268998),(1278,114363102478471),(1279,8264979067335235330075),(1280,3383599),(1281,3088671),(1282,1697910392007360544),(1283,299615645461932312132019552281),(1284,36574286124865180886564896),(1285,13872496542763753201752),(1286,29319698112917294823981078),(1287,136354475982937),(1288,932332544376094859),(1289,36573843430029008950460454),(1290,8855473062466563088465),(1291,3481959),(1292,1026940026280878283),(1293,8412692695292820635790),(1294,3023183),(1295,3547423),(1296,1058448728514674830),(1297,2515288693821595256373964144181282),(1298,11142297321521979711530),(1299,34156139369243293977493518),(1300,963883576465236046),(1301,11806425149669892284448),(1302,1080949679992873053),(1303,2482463),(1304,702611024255623227),(1305,8670739917045080899614),(1306,1917114),(1307,13577348635934461657136),(1308,1008911880251637793),(1309,12987471686730588627024),(1310,1020099166546597742856454406176),(1311,1094477525801844870),(1312,932354531118497878),(1313,1013423728900579470),(1314,1013406134097330321),(1315,968374535870169230),(1316,11437526296992653131814),(1317,34156139369264188121284678),(1318,36574175493949131160223792),(1319,1008911880251736097),(1320,14508844018487257410519054),(1321,10551974489564368805902),(1322,837771247731761298),(1323,139104596893867),(1324,1013416029701980302),(1325,1139543212648366288),(1326,1445673074652528654),(1327,19647258394216945615552526),(1328,1085491219751624864),(1329,932341340871843994),(1330,963850593868234838),(1331,10551947455322220896270),(1332,3514721),(1333,2892097),(1334,1445708812874547232),(1335,3481935),(1336,8855473062466562695215),(1337,1085491219751575712),(1338,24181431311148993462222862),(1339,3579078221848289452046),(1340,9335065917326600863884),(1341,2064570),(1342,707150362641645626),(1343,29319845686888028388589600),(1344,1134987379708313724),(1345,18112759891526742782501742838389424141),(1346,9335079445721628926112),(1347,1139536065151606984),(1348,1117012018962530509),(1349,716150961873731630),(1350,5866722219609308217422),(1351,34154552733070276633559054),(1352,1026944424327389391),(1353,3383607),(1354,1445722008624758840),(1355,11843201539279130247199),(1356,19647073926779507122053142),(1357,2810167),(1358,1292563883072208918),(1359,16980418780),(1360,3449175),(1361,2810143),(1362,26599578080260235488083990),(1363,3383639),(1364,3088727),(1365,1697905443869343766),(1366,1292563883072307222),(1367,151046518514938761147261861910),(1368,1292563332980850710),(1369,1400667868462891030),(1370,86867928686625),(1371,1089956879381307423),(1372,9150548936445525671993),(1373,9150593984536427307062),(1374,11437373169657520111641),(1375,9150593972441799458873),(1376,64684652643872754857623598),(1377,10469466140),(1378,932347937941610635),(1379,932341891634380959),(1380,14315123807345938333762),(1381,16980418748),(1382,1139516821147631770),(1383,2892079),(1384,1589806406616612896),(1385,842260551895662682),(1386,1058448728581857446),(1387,842269348257251467),(1388,1062978718233223343),(1389,932341340804694166),(1390,963849491604750369),(1391,1094504467595583658),(1392,19647258394225192422604814),(1393,3383631),(1394,29319698112943136233275424),(1395,1139544862318485692),(1396,1139539913106366621),(1397,1089957977081405470),(1398,2941271),(1399,1139543209829310624),(1400,62871780463815627174445190),(1401,26599578080260235488075790),(1402,7084346957107501006992),(1403,1040432130981970062),(1404,13208413754460270542886),(1405,19647110820264355939139598),(1406,932325396946477102),(1407,842269899086766219),(1408,14508844000472858901004302),(1409,9150670557827942449320),(1410,869297544702107818),(1411,132505715417264),(1412,3481969),(1413,4464634531228745654297),(1414,626472622208501129055070486728),(1415,1080987070167130256),(1416,869298094592041120),(1417,1103485275215413408),(1418,11806208971939372072977),(1419,8634008583232654786698),(1420,1035877396009836583),(1421,1035927975893524519),(1422,103366643761203),(1423,103366642786347),(1424,1360181098931675150),(1425,7651246166),(1426,117655395418198),(1427,102816753819802),(1428,1008923970047057953),(1429,16624574905800796888285198),(1430,2028448957264014187361744988487686),(1431,2028404384168011861222355525255174),(1432,6862832853051513225232),(1433,6899798441129872670736),(1434,13872496542762679066649),(1435,8053899350),(1436,963817603619823671),(1437,136905438937174),(1438,16711041110),(1439,136355750281302),(1440,8053997654),(1441,7651115062),(1442,19647258394225192691040270),(1443,936862532081139847),(1444,4464580488031405129753),(1445,8486322025257252348046),(1446,136352327213111),(1447,8117436689975294009492),(1448,711635265403674654),(1449,9335137998015148269772),(1450,13872496542762075086873),(1451,13208332681418425950255),(1452,16242229475),(1453,932333094467453063),(1454,139104060145781),(1455,129207784136843),(1456,129207784259693),(1457,129207784038539),(1458,299601136617913825975664427040),(1459,96718529974000387191210001),(1460,13872496541113814548536),(1461,1139543212648317098),(1462,819690869933482001),(1463,1103505068840812700),(1464,1058448728581857422),(1465,299615645646426766220542205984),(1466,927808048926761015),(1467,76473450479742294387597524),(1468,1139544862318485724),(1469,7084261359569871495198),(1470,819708464468508697),(1471,128657693171867),(1472,2040035),(1473,1859767),(1474,1117027414004408500),(1475,160950341060676716899353174038),(1476,19647258430258388293386262),(1477,103915594293390),(1478,96218677321870),(1479,7121280982050149761170),(1480,871610736541923756916582121486),(1481,58336906516558436010918024),(1482,1085481323139809415),(1483,1072180897788982561040507330582),(1484,911200341589544643311241584688),(1485,1085497268072218825),(1486,2064626),(1487,1855617744771940408),(1488,1013416029702013078),(1489,1085491220020134095),(1490,1116992769119412278),(1491,1139544860908855483),(1492,76473745596111829109014685),(1493,1080959577744744497),(1494,8855301948225745174700),(1495,8929066404872709161106),(1496,963870386419064855),(1497,1040445877025054862),(1498,3449191),(1499,68917073730262514229903520),(1500,936862535503962271),(1501,8855301946026721869968),(1502,74962293209726508034818248),(1503,1103507267595632840),(1504,1026944424662982860),(1505,1013430876397363357),(1506,1121521666642092236),(1507,8412710712440176369806),(1508,13872496542762007986201),(1509,1932159145617358880),(1510,1058442130840731787),(1511,932356186829086879),(1512,1085491219147604166),(1513,106115020226720),(1514,8855306449626147848336),(1515,8855450584058294812829),(1516,1139543211440201929),(1517,1116994424628740273),(1518,9150454358654328406176),(1519,1085492869623087313),(1520,1085496716705276043),(1521,1117016417008984224),(1522,1013416029701955726),(1523,1094477526070542490),(1524,869297544030929050),(1525,123709823721632),(1526,139104060383445),(1527,136351656190009),(1528,1013397337668722827),(1529,9039899997201130422428),(1530,963886330949066886),(1531,29319845722916825407553568),(1532,12987016787981636993041),(1533,13614206086488030568480),(1534,1058448728716075162),(1535,76473561092630749182853276),(1536,12986944727638752886809),(1537,6715398548333900587023),(1538,1049444827861950624),(1539,86441553801710807428620317),(1540,16107651184),(1541,26599578134303431016529942),(1542,3579078226246335963158),(1543,10551929440923711389721),(1544,1013430876196315281),(1545,16926990841650492131688462),(1546,11806479192865420607517),(1547,36574286084320138514333728),(1548,8892272009660383608988),(1549,1085497268072095913),(1550,1508759207657799760),(1551,1121528813870252208),(1552,1544788004408262688),(1553,29319698144468883111936022),(1554,10551947470165694996502),(1555,1697892797673570336),(1556,7626978365443625745080110658355225),(1557,134702725243050),(1558,10552240204141474078742),(1559,131953878524016),(1560,114363102093451),(1561,36573843362462369485094944),(1562,8486466158589753508040),(1563,1058448728715903115),(1564,10551893412126692425745),(1565,1085481872358973600),(1566,4464548965583463874585),(1567,1544765462205054998),(1568,1445681871819456526),(1569,1396214294534086678),(1570,16926990841650492131721238),(1571,111225344855148633803726895),(1572,1139544861982859477),(1573,1085491219147604103),(1574,8670902062582504743057),(1575,26599578080272879938953242),(1576,12987052816778052313120),(1577,12987052816778924392473),(1578,869295894494961809),(1579,1026944424931295389),(1580,1139544312227045589),(1581,100949475365906288218857546),(1582,102816485294234),(1583,1139516820946149533),(1584,819754099772031030),(1585,96718234826095207838384153),(1586,1139540463198052540),(1587,74962293200719307437891782),(1588,1819518576525467666),(1589,10551785325185745502233),(1590,1139540462862295197),(1591,1053956675907190982),(1592,9298244509316563935374),(1593,1139544862318100653),(1594,792729753027223687),(1595,9335151511563212128460),(1596,76473524289237686672859340),(1597,117659958239255),(1598,3514711),(1599,10551929453568162258970),(1600,1657439569421598768),(1601,123709354016928),(1602,846779546229530781),(1603,869297544366383261),(1604,132506990280809),(1605,1292595222710714416),(1606,15680241428789941633041),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1610,9150454358104572559533),(1611,102265051635847),(1612,34155069322960886986653713),(1613,10551947485558790660121),(1614,1139540462862344379),(1615,26599578134303431016529945),(1616,1085463728873414798),(1617,932332544577454225),(1618,69521130771167260804972683),(1619,70730646913614396473835720),(1620,66498631687124958158471313),(1621,1139544860908806301),(1622,106115489013809),(1623,12618009843415447429145),(1624,911200341774156197037389709401),(1625,792729753094414482),(1626,7626978369070845925781767211909152),(1627,8357145114802306061043868258205728),(1628,849303339624973870246088081440),(1629,10551929440373620023313),(1630,128106058031264),(1631,1085473625619144864),(1632,1085496718383251629),(1633,594269556353898501132059508880),(1634,1139543212648267957),(1635,1062978719844114637),(1636,299615645461932312131952443417),(1637,1058449279075868826),(1638,9335169527061367455961),(1639,1103485275349622938),(1640,1085473625686147217),(1641,932356186829086859),(1642,6775144348107096136484854834585618),(1643,869298093987963025),(1644,8486322025257252274310),(1645,139102986346675),(1646,1013412731167154318),(1647,86447125038232174110588975),(1648,136355885252787),(1649,1504313881341321230),(1650,12618099930801560543254),(1651,76473192009122789901680778),(1652,215421214094086426220741001247),(1653,1139516821147566234),(1654,1103515515208163498),(1655,1085497266528657577),(1656,846779546028187787),(1657,1058449279075721355),(1658,1855518784363036704),(1659,8892357587952868163744),(1660,12618036865563303231567),(1661,932333094467485841),(1662,936862535235526815),(1663,1058449279075852442),(1664,1058452027854921882),(1665,8892357587952868188320),(1666,9335137998014946812064),(1667,1090003616613032137),(1668,76473487400253687496032457),(1669,8486479672687237652682),(1670,71335294353922738880110792),(1671,1139544861915488429),(1672,614092012594657280801826586802),(1673,1094478076094881962),(1674,123160135016604),(1675,112736502093620529255030818),(1676,1139516821147631786),(1677,10551929453568162258958),(1678,1139516820946133137),(1679,9297870667660967288857),(1680,114363102478351),(1681,1058460275534192779),(1682,596758434229898198144056254608),(1683,1058460275534569670),(1684,932353985255563403),(1685,86441553801713007995387935),(1686,1094477525197996179),(1687,1540340479873966102),(1688,6899902026121131114550),(1689,1058470171071824010),(1690,1013430876330262673),(1691,12483739702),(1692,1094478076094660755),(1693,138550679658550),(1694,16912924726),(1695,869295895300276381),(1696,932341891634348177),(1697,1139531664621707437),(1698,1049465169229701254),(1699,869295894964723857),(1700,1040428282691272873),(1701,7121294495598012334134),(1702,103366643761299),(1703,1085497266528559277),(1704,117659959222411),(1705,1008893188419747873),(1706,968388282986668167),(1707,1360178899908419598),(1708,1085481323207401670),(1709,1103514961828012178),(1710,846779545021571229),(1711,9335169526511208620205),(1712,98416425255046),(1713,8634008580482332352650),(1714,16616688737389691836617105506075492358),(1715,8929066404873044705419),(1716,788210208669253766),(1717,968361341193633882),(1718,105559626563617),(1719,67707557569739948162424879),(1720,594269556464551942327150837904),(1721,968376734960574611),(1722,9335151502765642449052),(1723,279794095952418218034696757270),(1724,72543814313632103021019278),(1725,19647258394225192691089440),(1726,1085473625619234989),(1727,1445686270402904102),(1728,9150454359204419666040),(1729,8486511180284925698087),(1730,1049453076279795854),(1731,76473081513331774044364999),(1732,1049465171377447046),(1733,720663362090942603),(1734,129207784546474),(1735,927828394320977935),(1736,16913006656),(1737,16913268832),(1738,13825450062),(1739,16913121358),(1740,188030850195478),(1741,13577312602188029493265),(1742,16913399920),(1743,255042247670909129261354000398),(1744,12617969311018801094687),(1745,255035295166715121084143968278),(1746,16913317990),(1747,9335169527061300076717),(1748,160949132097932079029763121166),(1749,26296202859679909463449614),(1750,16912728094),(1751,12322934001327489499150),(1752,7600923336362504347663),(1753,1089970077414260850),(1754,8412584591307564245127),(1755,73147133340642768407642226),(1756,68915892971992665942253714),(1757,837768498281513018),(1758,788217906391597191),(1759,8412526042313250930856),(1760,846779545692659851),(1761,846779546095444138),(1762,846779546095444141),(1763,810742502202261534),(1764,76473413397078220452782240),(1765,864790096045736000),(1766,58035339234529919429312576),(1767,1134987379708313691),(1768,36574286124867380446691360),(1769,69520872336584250657857686),(1770,1013397337870090382),(1771,15235178663),(1772,8486466157489234174016),(1773,1094480267869478976),(1774,8670996648620509708426),(1775,102816753819818),(1776,101716571013289),(1777,1860043827621675046),(1778,76473487157030168680571050),(1779,121510397894802),(1780,1139539913509134509),(1781,1139539913509036205),(1782,842269349196808334),(1783,1139547611231781052),(1784,8264857502583775559738),(1785,136345952141401),(1786,8892375604000980631728),(1787,299615645461932298936269348881),(1788,36574175471427282584936465),(1789,1008908581582118970),(1790,29319845682389375690997777),(1791,1139543212648366256),(1792,69520060742900351029821599),(1793,968361891486474387),(1794,8301958174457740894356),(1795,864793389546553377),(1796,73146948904731627220058258),(1797,9335151511563211866284),(1798,626471413208682846405227020459),(1799,1139514620849135674),(1800,1139513522210095274),(1801,9150454358654328373421),(1802,8670987641421523443850),(1803,1058470170803527855),(1804,614092012926716688527107997874),(1805,1053969871657287846),(1806,564558995558641345920847175850),(1807,1135030814645682332),(1808,1121502421832769696),(1809,837701420219359255),(1810,9003105606939358675090),(1811,36574175493945280184918033),(1812,96768768532615),(1813,8892141388779454971934),(1814,9335115476167445512380),(1815,1085497268139139241),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,1360181098931675174),(1819,9335174003719671251113),(1820,1139516821147680944),(1821,16241639454),(1822,15704768542),(1823,12483543070),(1824,1139547610761617589),(1825,8892294512816187121750),(1826,8892357587952868196564),(1827,1139544860908757149),(1828,123154966519841),(1829,139100838273117),(1830,1013428677374386335),(1831,1116994968142667834),(1832,1914087023150120998),(1833,1089994262777110615),(1834,8892344068353730928655),(1835,2064408),(1836,128104850071694),(1837,1053956125748215946),(1838,9335061411529963667552),(1839,544755279439118145865691332752),(1840,111230510447942460804562992),(1841,8892199938323725557814),(1842,8855364996965891448886),(1843,7121262966551994310710),(1844,819741997224173585),(1845,8412728725739174199456),(1846,7600878300365559554063),(1847,29319845686888028388589597),(1848,837769590141607959),(1849,58337386136415646721384502),(1850,1139516820879220912),(1851,1053939631262097546),(1852,114912791191690),(1853,16175112368),(1854,9298194954321929101383),(1855,138554170409056),(1856,4746653364357731243776642494054534),(1857,69521130766643865874161798),(1858,7084252339176946802713),(1859,792729752087707787),(1860,9298276032309361516649),(1861,76473450479738993033724076),(1862,6862891406993494630427),(1863,1085481323139948679),(1864,6752296548333794738314),(1865,8265069165717538734161),(1866,9335169527061300125869),(1867,123155906691105),(1868,9150675058121249792105),(1869,564555066033151200969620537478),(1870,8412584591307564245134),(1871,1116991675178483832),(1872,1013416031648415903),(1873,1058449279075877039),(1874,7600770212331275804806),(1875,136355146342520),(1876,103366643605651),(1877,8633923006042299809964),(1878,111230326070529735120338992),(1879,9335137998014611202235),(1880,1139543211641364653),(1881,711635267551420446),(1882,9335169527061702738093),(1883,124806650757288),(1884,8412557571359201657000),(1885,8929151952371149840465),(1886,7490224873471770607772),(1887,1117010367546597430),(1888,513440046414766103),(1889,13872496542763753201720),(1890,123615100178952994481725446),(1891,8929246549407895470222),(1892,8670811983992216232071),(1893,129758144053323),(1894,68915893003520062491336849),(1895,16242180192),(1896,9335169527061367193780),(1897,8670987630975357599883),(1898,1053959968669909081),(1899,9298240006267967250602),(1900,138554169868318),(1901,13208413754460270772262),(1902,1085495068646301872),(1903,8671010152272834715817),(1904,8486430102296889712670),(1905,8375664084311025746090),(1906,1139513522210095258),(1907,19647258430254539801411598),(1908,6641602578040792817697),(1909,8265069192108837552161),(1910,1026919682631098536),(1911,8486430115490425069607),(1912,1067478468093370536),(1913,1035894441594265655),(1914,255032272593907155633241767950),(1915,9150620988537844391975),(1916,1085495067438088337),(1917,12322780866295170981919),(1918,11437373169657520111647),(1919,869298093987979409),(1920,720663361889624199),(1921,11806425149670160719904),(1922,123158188507169),(1923,26296534901072137126412313),(1924,19647258425742143007178777),(1925,15033172027),(1926,138553499009120),(1927,2398328957001978265617),(1928,1035914782559445025),(1929,869298093920878737),(1930,279794095952431733781381193750),(1931,1085463728873529489),(1932,1139539363686260893),(1933,14362820694),(1934,792729753027199111),(1935,1013416029702013070),(1936,7895918079570966880271),(1937,14362239062),(1938,64684468167415477423489054),(1939,747805852612901954708832616486),(1940,788217906391629969),(1941,8301877102517555536017),(1942,767587508603611621298312503343),(1943,932347937874485393),(1944,7896048723000072126550),(1945,1013413282802032797),(1946,963817603619627039),(1947,69823362077430136337154134),(1948,106390084321065885076029457),(1949,932341891634380939),(1950,64681995898348245719982140),(1951,87421711687819),(1952,106115422740637),(1953,8744815151213861757070),(1954,8892294512816187367510),(1955,14362320982),(1956,1085496716705767594),(1957,1013428677307007121),(1958,8412728726285708402833),(1959,129204025663587),(1960,13577312602188029632529),(1961,963875879145185297),(1962,963817603619627037),(1963,963856087936147489),(1964,1396207697397170198),(1965,96768768655375),(1966,10588940058399664103456),(1967,11437733493362508881970),(1968,1121502422235349149),(1969,869298093920854161),(1970,64684652639370260715405398),(1971,9335137998015349260457),(1972,794833976715789493584905240608),(1973,7674777879852872949902),(1974,1049465169229701263),(1975,106689880549023540245159958),(1976,9335115476168519254204),(1977,564568668108900894724743995537),(1978,13577312604388260708369),(1979,1139547611231649980),(1980,299615645461932311582263738393),(1981,1085489020795486384),(1982,76473745672688417816322255),(1983,122406174417886809864421391),(1984,1139544311153205436),(1985,76472454166384736811532316),(1986,1139543212648169648),(1987,1085491220019667089),(1988,1013430876330533009),(1989,9335079445721628868768),(1990,1292559484488859662),(1991,139104060121269),(1992,9335137998564903846064),(1993,5030634340139770394386162236645518),(1994,8892380107599735521449),(1995,9187505493132220924064),(1996,9335079445721964486801),(1997,963857187447775265),(1998,138554707198038),(1999,2064618),(2000,1982589),(2001,1135043453593067613),(2002,8486213928416270622745),(2003,14206428078128464511811598),(2004,932341891634348167),(2005,106114751733806),(2006,96768164479022),(2007,9298194954326089850951),(2008,11806208971389213605905),(2009,26296202859679909463449626),(2010,932341341543014539),(2011,76473450479738993235148974),(2012,108202661326189092844003375),(2013,842268248410013742),(2014,932341341542989959),(2015,1116958680500396061),(2016,138550679789622),(2017,26296534923593984359268377),(2018,788225053955334286),(2019,842269349196734606),(2020,279800745413397015364444094489),(2021,450657930079738895810215215118),(2022,86441406191725022686732313),(2023,68915413320611903885770907),(2024,86871888846983),(2025,15033909344),(2026,133055940870240),(2027,289712426013869455805281026054),(2028,74054860457265503704383520),(2029,9335137998013738590353),(2030,1089970077414260843),(2031,23878683284360327426474001),(2032,9150404794861318774800),(2033,792356585258722879859044245536),(2034,927784408554151967),(2035,9335151508814030446797),(2036,279807093454708262015361998880),(2037,1134986277444886544),(2038,711654513434574991),(2039,279803768724178326555694850080),(2040,2515266397298923036788905084207132),(2041,16108044400),(2042,68915671611059932532818076),(2043,1916995),(2044,4316911943906366947368),(2045,1135009372759752872),(2046,963870381855465495),(2047,37783396393906147640672288),(2048,8928926755895965884507),(2049,133055269003350),(2050,16242098262),(2051,7637740263871517638790),(2052,6863008500583537827867),(2053,16644522104),(2054,138554573144176),(2055,113643491624268673533354039),(2056,15704965174),(2057,13208332681419566997542),(2058,279803768724178326555963293728),(2059,9150512902143969075257),(2060,74960116241692341310070841),(2061,13825949774),(2062,5756041752418271895585),(2063,93698687838172068329078806),(2064,864777996384026657),(2065,864776896872423488),(2066,299615645646426766219938103321),(2067,1026919682966642856),(2068,1049464069583937707),(2069,133056612188246),(2070,34155991687204313848086545),(2071,58337533795946528882434106),(2072,1139535513248047272),(2073,9335137993614752719025),(2074,16913416378),(2075,9335151511563211907253),(2076,16643981419),(2077,16644915320),(2078,15705358438),(2079,138555109621880),(2080,1080963428250927248),(2081,5132063721132041249219137762943188),(2082,1876093),(2083,869297544030847121),(2084,1139543209829400749),(2085,626471110977435130874136502479),(2086,16926990787607296603275286),(2087,1523736),(2088,1982650),(2089,842274847291859101),(2090,1982488),(2091,98967590600794),(2092,15436562534),(2093,1916952),(2094,15705227350),(2095,1135009369000501275),(2096,8855473044873370263623),(2097,1117005963795832910),(2098,106394327265865868990152736),(2099,13577312604387119849489),(2100,702640713217318928),(2101,8412562077157919391912),(2102,102266662387880),(2103,1116994968679555130),(2104,16241918016),(2105,869298093786652817),(2106,103371643597287042329468950),(2107,12483428368),(2108,1139516820207952017),(2109,10551749296938616537105),(2110,15704498200),(2111,9150593984536695742522),(2112,927820694115704847),(2113,1080949679992872993),(2114,846779545692659869),(2115,8929151952371149709393),(2116,138555110080632),(2117,76473524262212790373720271),(2118,139104462839997),(2119,16912957464),(2120,8855504605810728960144),(2121,837701418608730139),(2122,111225640025575111036100625),(2123,34155991763778151293124625),(2124,16242311280),(2125,1116971878398484496),(2126,72846193216372715340259496),(2127,133052987965608),(2128,1116958684795871261),(2129,1035945570160394329),(2130,8670811988390934077609),(2131,12987016787981636984849),(2132,299615645461891771488432029721),(2133,123158188392481),(2134,74960522092585459152912544),(2135,15705047104),(2136,463043377573595008880301309966),(2137,1139513520800653469),(2138,6936818045460759527558),(2139,16242032718),(2140,1089937637928083513),(2141,12886425664),(2142,1058460275534078091),(2143,8670811988390866796691),(2144,66498742218955219549708428),(2145,102264380407942),(2146,871574470944150207277189160992),(2147,1917111),(2148,8486367051903113371681),(2149,927808049665204302),(2150,7896026206101379858571),(2151,6604655041749909061766),(2152,869291496448516256),(2153,1013430876934512799),(2154,69520134529876093897367686),(2155,9187325328253854843050),(2156,968387730009702535),(2157,76171182131347188388061326),(2158,1116998272918487097),(2159,38219483530618670629929661365341126678),(2160,1134975279509528599),(2161,864770299802632225),(2162,1053928081825734689),(2163,702611024255393817),(2164,85767947296801),(2165,711654509071835169),(2166,10551947467966604615705),(2167,968372336846889098),(2168,1013416031648350353),(2169,1121528811319795872),(2170,1008911880251195425),(2171,1085466478122246234),(2172,72846045642424522569400353),(2173,74962293182703810289180872),(2174,8892393599154747941024),(2175,648554082684100624),(2176,1013428676904624273),(2177,1080977166776877137),(2178,1139543212648112304),(2179,1010272715659251607974130942004),(2180,8855364983771751915550),(2181,614047579331280522230739714070),(2182,11806425149670160793647),(2183,15705309280),(2184,886434587192676242981432901662),(2185,15705350235),(2186,16308289626),(2187,11807033199941621514272),(2188,8486322008206566809616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x446e180825f0fdd 0xe42184ccf10611 0x32ca88dc3932236 0x44760ac815703da) (w 0x9c288fca3f1159 0x1b60bd806d00de 0x3c720bdce071205 0x2fbc7734e07859e)) (q (w 0x44860ab81f09dcf 0x28fc0ab81ed071d 0x4482184ccf10612 0x44c0a74cf182b2) (w 0x448e13381eca243 0xf4c15883991b85 0x11ac2308ad8a24b 0xf8c5ea8bda88d7))) (q (q (w 0xac471a4bd587ca 0x26a410a88f097b7 0x441a893c2b91c6b 0xe7c4f982110dce) (w 0x846388904d0746 0x269a883d11312e1 0x2a740a751138d66 0x12ec0e8859a953b)) (q (w 0x17de2fb8e32a253 0xf5a895c7050eb5 0x6cc43f5125a24a 0x37cc504512d9316) (w 0x382c40b8c94a25f 0xd6c54e4c958762 0x427616f909ca263 0x2b2c3098e2d1779)))) (q (q (q (w 0xc0416587eea267 0x2b2c1348d191b86 0x1a745e251358762 0x44de1248db28d3b) (w 0x43cc4ee8f611b65 0x43ce63e850c9ec3 0x2ec663d8bb110c5 0x2caa63dc5b117bd)) (q (w 0x22c5794b2b842a 0x2a8e551850ea273 0x250c4708dab10d5 0x21dc6d588eca277) (w 0x85454e513d92c2 0x4506017822ea27f 0x450e1b983711b7d 0x3db61548f6d0555))) (q (q (w 0x3a328a2c78311c9 0x2582612c187184a 0x3a3643688e31dea 0x62a77acf210ff9) (w 0x3af43064f2180fe 0xa042ef514784d2 0x1db22efc62f0c5a 0x1dc2295c52b0a5e)) (q (w 0x362c0cd8129024a 0x15642d651498396 0x4536535858ca297 0x12128a7c9d90311) (w 0x3dec2cd40938126 0x454e7298966a2a3 0x1efc2c5845b0c59 0x20ca22dc4990f32))))) (q (q (q (q (w 0x22c23b51558a62 0x122c2ad858aa2af 0x456e24f80c0a2b3 0x44da7b4cf6907ad) (w 0x3e340c55137850a 0x1c928aec07d1f1b 0x714419515f8746 0xd841408724a2c3)) (q (w 0x1bbc1eb83d5062e 0x38459647258ec2 0x44ac09b44ed89da 0x8d46b2512b9456) (w 0xa7407380530046 0x1bbc0c58189053e 0x1b926b2c317143e 0xa74073802300a6))) (q (q (w 0x28040a78189053e 0x2d62011c08b13ae 0x187c6a740538f3e 0x2c568a68b1481cf) (w 0x353e0aa81c9032d 0x1d841eb8d6507a9 0x4dc07081869acb 0x23c3b840e1821a)) (q (w 0x2e4c6d9410d812a 0x5c61e083bd02e2 0x6645c9c15520a1 0x70c405819f021a) (w 0x30c77f51639066 0xf1481a516582ea 0x45948b4c3af22cf 0x458c07980f50332)))) (q (q (q (w 0x67c41981c31016 0x20ca079d1611252 0x3ce07988570372 0x3cc43e81ad1065) (w 0x544086819a81e7 0x21f44058857032e 0x20cc0d681c30372 0x5d2079c19f01e6)) (q (w 0x40d21edc0c307b6 0x440462b5035875e 0x5cc06951618b2e 0x5f22c7c58f02e7) (w 0x5f62cc80cd819a 0x163e62b843b0b1d 0x12d427d817d07c9 0x3cc4c491610b32))) (q (q (w 0x36ca0bec99d033e 0x5f41de8171049e 0x3cc4c491610b1e 0x5e20b8c99d033e) (w 0x12d465484fb22ce 0x26740cf91610b32 0x2e720bcc0f31312 0x5c40bc817d8aee)) (q (w 0x45845e2802506f2 0x3cc4c4832f033e 0x5f42cc4171933a 0x5e60798989033e) (w 0x13ec53c90350ae1 0x5c40bc84b5018a 0x3cc4c4899d22c2 0x34745ce40c5833e)))))) (q (q (q (q (q (w 0xef474e40c5818a 0x13ec0978e5f1c52 0x2f9452c8d8b1d22 0x14f405684a11522) (w 0x38846d941718d36 0x126a127c69b0f6e 0x1dc20b8c43502e2 0x28405384692182)) (q (w 0x5c48a48bc10a6a 0x3cc4c4819f049e 0x31440581a910fa 0x5e429e86271066) (w 0x2e4c0bb4171933a 0x67c5e0853508d2 0x6a443e80f31312 0x26740bc853d1066))) (q (q (w 0x4142127c0c51016 0x21f42a284fb169e 0x267429e88330352 0x3144058179086a) (w 0x18244d9424f849e 0x38141e086b504de 0x5440aa8109121e 0x117c233846902ee)) (q (w 0x67c3db8bc50a7e 0x6a443e80f31312 0x26740bc853d1066 0x93c062880b02e2) (w 0x13ec8b48e5e8213 0x26746818cf717c6 0x4244dc8f6113ba 0x67c06280f31312)))) (q (q (q (w 0x42616f8f7a818b 0x3cc4c4817d0189 0x10fc12a8608818b 0xaec3c38475053a) (w 0x26220a8c9531016 0x920b8c0f302fa 0x5c42cb41778cf2 0x3cc4c4819f018a)) (q (w 0x13e484686d0818b 0x267425a856f0b2e 0x202c0798989033e 0x3144198857036a) (w 0x1cc08680d282e3 0xec41d2805b02b6 0x2a1c2b9843b20a2 0x41e40b8859b0b32))) (q (q (w 0x67c4ce8fa11382 0x2adc43e80f31312 0x31442b81b51016 0x57461b40c59066) (w 0x5e60068e8682e3 0x93e2bb83c71ee5 0xef62cb912918ad 0x20cc0db817d10ad)) (q (w 0x3cc4c480c51252 0xf061dd905082fb 0x119e27c8b9d0da2 0xef40be8599096a) (w 0x6dc43e880b10ae 0x24a441981ab0382 0x67c0798989018a 0x184c5ce40c5933a))))) (q (q (q (q (w 0x314307883d1372 0x5f43698b9c82fb 0x9a440588d5056e 0x35741c989890392) (w 0x3d0449481551e66 0x11a61348b8c82fb 0xeec5ce44a18232 0x5f64ba851902fa)) (q (w 0x414227dc4932299 0x1c5c419417d82fa 0x5f443e80c512f2 0x26fa2c7c98912ce) (w 0x3aec4dc8c290d3a 0x27cc537875708ea 0x3c84388871313ae 0x14644ce895300fe))) (q (q (w 0x25d234dc1151016 0x1f9c5e4469d8892 0x1c444eb89f30eae 0x15444bc47b786ca) (w 0x1edc65c8cbb0a16 0x1a745e289bf06ca 0x24a441981150d36 0x16640eb81d91016)) (q (w 0x3144b3858f173a 0x10fc0be887d0a32 0x163e233899d1432 0x2f0429d84631999) (w 0x1214226469b933a 0x2864062818b00ea 0x267423184010862 0x27cc3ab8cb48d3b)))) (q (q (q (w 0x32da3f3c71113ae 0x44c5a1490f8eae 0xd943f3869d1383 0x5f443e8519018a) (w 0x20cc23389bf0a06 0x13b234ec58f199a 0x4dc09c8017009a 0x287c3848a53030e)) (q (w 0x28246e887dd08aa 0x19641ad81130d22 0xf1401286d111e6 0x1074419869d1252) (w 0x26fc66684630802 0x22bc49e899b133a 0x21f42338519018a 0x163c34d898902fa))) (q (q (w 0x118c1e086d28d37 0x163c4ce869b0a6e 0x186436943c1973a 0xc9c34b8b8488c7) (w 0xf522c7c6d10722 0x1d5c14f83d71fe2 0x294438989d70e72 0x1a6e15c808b0312)) (q (w 0xe3c33a8ce10da1 0x46470a826916b2 0x26e44fe89530d36 0x26742008b53086a) (w 0x1aec06288af1336 0x25d42c7813b06f6 0x163c0ab877108c6 0x21f45ce83bb12ea))))))) (q (q (q (q (q (q (w 0x119c1e0816302fa 0x3474134904082fb 0x19c41968c2b07c2 0x24a475786d10d2e) (w 0x119c1dd897502fa 0x233a0bed051173a 0x41440ac8b9d0776 0x25e20bec17d12ea)) (q (w 0x1d7c53485890abe 0x215c41983651456 0x274062819b0392 0xc7c24c865c8783) (w 0x16242ed86bd09d6 0x29a434986910b1a 0x44ac3ad875f13e6 0xc7e15c83651456))) (q (q (w 0x266c1e0810b1066 0xf0646a80c5127a 0x1e8c3b090b91455 0xf044a984930b1a) (w 0x455446a89bf018a 0x1a6c43e43c1937e 0x22bc4cd816302aa 0x25e2233c37b0276)) (q (w 0x182412a8a510aa6 0x10fc06285f91366 0xe1435c45f98c1e 0xa740c485fb0aa6) (w 0x1efc3778a1f0046 0x24f42fc862d0f92 0x17e623a80c5115e 0x14d44ce853b2085)))) (q (q (q (w 0x197c3a282fa8a6b 0x44ac18980e50a77 0x23cc08d8fc30a16 0x32e44d586b70d06) (w 0xe641b28c91182e 0x259c4df8833018a 0x14645e0853f0da2 0x26e427c84dd0d76)) (q (w 0x25e44ce83fb16a6 0x5f4800453f89ee 0x1b441cc851917ee 0x25e427c84f70572) (w 0x14fc63b40f381e6 0xfec31380f31312 0x25d2079c4f909ee 0x13e407989b916f2))) (q (q (w 0xe9c78140f389ee 0x1ce453781508a7f 0x17ee3078eca82a3 0x2d0232ec51b12cd) (w 0x117c23e46718a62 0x184c3028c9308fb 0xd9c5a08b4d12ea 0x259c49486771686)) (q (w 0x72442b4697818a 0x16245fc855f1016 0x23cc631875f14d2 0xae482890b10606) (w 0x25e406286971372 0x1d40cb8929001a 0x19c44b38125033a 0x1a5e7b38b588ce3))))) (q (q (q (q (w 0xed41dc87c31b66 0x441425b8e2d0962 0x202c4dc86131f0a 0x267415882b70572) (w 0x12de8288975173a 0x157c34ec3bb10ad 0x122425e858b1c5a 0x314c4df44bd933a)) (q (w 0x36cc6628e410aae 0x12f47c282e105b6 0x1a048a942e18c26 0x1a044b344bd8b02) (w 0x1ba477e46b98a42 0x3cc46a46bd8e22 0x13e45d382691252 0x14f421a840120a2))) (q (q (w 0x186429b8d0b133a 0x2d644ce860d0c0a 0x14642c444358cea 0x1d1615d89d08a6f) (w 0x259c5d88e530a19 0x100c209840f216a 0x335c49447e782fe 0x1d414e82b10572)) (q (w 0x2a9c1dd87e7090a 0x1d1440584ab0f32 0x9a446a87a30dde 0x1d446547e784aa) (w 0x4ec0ab81890ee2 0x1d1440584ab0fce 0x9543d186ef143e 0x202a3f3c26911aa)))) (q (q (q (w 0x122424f84850132 0x9b44c487e70b16 0x3492467c413018a 0x3b4404c8f8f1a7e) (w 0x184c03384a3172a 0x5bc3b888cf1372 0x15ec2bb855702ae 0x9b41dd8579133a)) (q (w 0x1b3c6678ed09367 0x20ca4e8c61300ce 0x26ac10a8fa70226 0x277646a80c5097a) (w 0x1b64207865d1591 0x1d40418087090a 0x126406e88f313ba 0x162c0f690b50912))) (q (q (w 0x26e43f388cf0b12 0x24f44cd89b313a2 0x262412a8557115e 0x26742bd841d0aee) (w 0x9a446a826d0776 0x1bbc3a2440f818a 0x12ac2c5880b0f46 0x356423f89b90912)) (q (w 0x103c5ac86030822 0x15ec12a8557018a 0x23542bb8989133a 0x3ae4708440f84d2) (w 0x5c2255c99d1b66 0x2e0c70a8ad7068e 0x3ef405281ee868f 0x1f9e58b84868cbb)))))) (q (q (q (q (q (w 0x3a467caa91791 0x26ce1338ded171a 0x248a4e8ca1d08e9 0x164c24249dd8cf6) (w 0x184c8828f709433 0x2ace559833a943b 0x12cc3d385e511b1 0x2dda259c3f507f6)) (q (w 0xca436847a79f2a 0x2366430887e8653 0x62255bc4610899 0x2c74d4b17943e) (w 0x30c40af4b4f801e 0x3e3c7764b859a9a 0x128c33486a30492 0x18de14286370c6a))) (q (q (w 0x9c464780071d05 0x2f966c38c6e9727 0x128c200879f0921 0x377c4e5449180ce) (w 0x1a8c3188e2c986f 0x18742f38ca68c63 0x3e1431e8c1f0c7e 0x314e03a8d84983f)) (q (w 0x121263bc2af0231 0x329e31e842f0192 0x32a632b8b831c31 0x166265acbef21b9) (w 0x3f3265bc1d1096a 0x75c2cb4cbb8356 0x44a47c54ccf8aee 0xeec7994cd783a2)))) (q (q (q (w 0x15dc0e6859699ef 0x29ce5398f8a9a07 0x3422624c6691891 0x273a685ca870b26) (w 0xb6c0ee49cf8c3e 0x1e943398fdc9a4b 0x3c0058eed16d6 0x150a007ceb70022)) (q (w 0x41422a1cb5916d6 0x113c5b58eed1c82 0x1b3c652846101ce 0x1a543198c350d9a) (w 0x19cc2d985e70bd2 0x179e33b8c1f1702 0x296c319c67312e9 0x3f4a2f3c6750bce))) (q (q (w 0x39747ea46959cba 0xf242a48e0e983f 0xac473d8ff48a93 0x28e46e583cb07aa) (w 0xf2e1cc84b1095a 0x15241e583b920a1 0x12242c587a30ec2 0x19cc25684b11472)) (q (w 0x179c2568673183e 0x81c30f8e2c8797 0x2b2c83545498952 0x307c3398350983f) (w 0x2ea425143518a92 0xf2c1a845498952 0x37fc31943518bce 0x19a42f486a30492))))) (q (q (q (q (w 0x179c1a882030946 0xf2e612890086a3 0x19a61da867320a1 0x4ec5938c2d0795) (w 0x162c3d18a1f0632 0x19dc5d843198912 0xf2c18c8ece8797 0x19cc2a4863106d6)) (q (w 0x82433588610cd2 0x28e42548351040a 0xc662f384b1095a 0x18ca1a8c5b71ef9) (w 0xc641a8855716f2 0xac453f43198bce 0x39ec2ab8399038e 0x2a7c4c08acb1006))) (q (q (w 0x38bc351436b9242 0x19a400743cb8bd2 0x122425884ad06d6 0x3e36586c90796) (w 0xee414386730a85 0x3544508400f801e 0x25d21e5c0070db6 0x150e3398b5916d6)) (q (w 0x12a456386351c59 0x18d63098e2c8a93 0xf2c12185cf0fcd 0xd4431b8631055a) (w 0x18d433c80ad0cee 0x19dc5c943cb8952 0x18d41e5835118e6 0xdac254800f0a86)))) (q (q (q (w 0x3e24484b1095a 0x3c319835116f1 0x6f4724891c801f 0x179c007831886d7) (w 0x117c3e1400f8cea 0xb246e243198c0a 0x3c33990b68797 0x44c0d58a98801f)) (q (w 0x173e324850e8a87 0x694041811d030d 0x18c60d58f088bcf 0x245a334c061156d) (w 0x9847e246c9a02e 0x24860d58c0e9007 0x3c6c0ad8d2d2009 0x284605080a714ca))) (q (q (w 0x288a53fc60f15b1 0xc5c1d1823500d2 0xf5414f80bf0c5a 0x1bfc3df853f1456) (w 0x1df457187610dde 0x14fc4e246ff8376 0x1c6c37b87b900d6 0xa0c1eb831703ee)) (q (w 0xa0e258863c80d7 0xb4c6e18e1d07cd 0x3d1c4b5453f84d2 0x1ee6354896a8def) (w 0x22624e2c58b12b5 0xaa46a485c71982 0x208a2e3c2691e8a 0x3cd47924a23836a)))))))) (q (q (q (q (q (q (q (w 0x4242cd4ba9833e 0x256c43684bf1f0e 0x212441181b90342 0x33445e983af1132) (w 0x3c6c0cf82e3208e 0x12fc8a88f868213 0x7140d5895b10da 0x208c0848919033e)) (q (w 0x4245d48918981f 0x3c6c6078e430766 0x42608489191eae 0x10ec532809501a5) (w 0x14f4543815b052a 0x335c3688ee500b6 0xc8c4af86f70d9e 0x3c6c1d583e3065a))) (q (q (w 0x5541ed405b833e 0xcac5e9805b19ba 0x67c78d83ab07c6 0x257c12787b880b7) (w 0x21b40d0884912b2 0x67c4118bd300b6 0x2124829886c80b7 0x16c4ad81b9035a)) (q (w 0x67c1d583e31046 0xec437b405b9e36 0x226416e83e5049f 0x67c78d904700b6) (w 0x16c7aa891880b7 0x8543528b2487b7 0xe641dd8ee712d6 0x299475488e3118a)))) (q (q (q (w 0x2540958bc50572 0xcbc1de88c500ea 0x3cac66e8bf11a9e 0x4244b2819f12be) (w 0x212402d89191e36 0x16c48c8f9b07b6 0x4240aa8f9a8213 0x212402d89191e36)) (q (w 0x16c48c8b2907b6 0x4261d7839280b7 0x4ae02d8add12b5 0x3c6c0aa8f0119b9) (w 0x67c09581a910da 0x1ff441181b51092 0x288c424412b80b6 0x2124842886c877b))) (q (q (w 0x208c81381b50352 0x16c3fe895f06e2 0xf941f182491e36 0x5dc5ee43db833e) (w 0xf6e1ed819f0d4b 0x21b40cb8107025d 0x208c42481a91e62 0x1ff40cf83db1446)) (q (w 0x5dc78d812b00b6 0x41c1d783bc820f 0x3d4c02d87fd1e36 0x62202dc05b0ffa) (w 0x814173410793de 0x323c866412b8402 0xb146e143bd84e2 0x22621edc25f075a))))) (q (q (q (q (w 0x29721d6c3ab075a 0x97c7e3912500ea 0x288e359895893df 0xae4515808b1881) (w 0x2e2417890b094bb 0x664085839900ea 0x3a8a56ec197074a 0xaa2149c2930522)) (q (w 0x150a592c2ab2282 0x38e43dc4b298572 0x2ea61d683e28f73 0x2325f8c1cf18aa) (w 0x142af86f91fde 0x13c42489590176 0x66c14d815503c2 0x45c0878a01033a))) (q (q (w 0xd5454c87570216 0x24c444b882318c6 0x5fc2c0807500b6 0x238c10a82b9079e) (w 0x3e0a08bcf1b118a 0x3ce42c5896b0abe 0x25a20f0c49f00b6 0x1abc84a89670ce6)) (q (w 0x7860f0879d1612 0x1ff25d4c2dd1751 0x24644ac81e117e2 0x45e4628f1b022e) (w 0x283c357867312cd 0x7544248bb1181a 0x160416e83ad07c6 0x3c6c3dc8f1b10da)))) (q (q (q (w 0xce40fa82fa83c3 0x1d5c5008a931e4e 0x208a3dcc2b91456 0x78448c8bf19652) (w 0x21b477a88e3042a 0xf9a08bc8c5022e 0x45c4ac4ba99752 0x303e0ed8ba8822f)) (q (w 0x93e0e9824f07c5 0x307e4628c0f1dea 0x30960858a991045 0x1b8c39887430f71) (w 0x2a6408786af0d66 0x1ec4ac882306aa 0x24c444b87fd00f2 0x246415c837b00b6))) (q (q (w 0x744612819a80f3 0x2fc4436407b80b6 0x246415c807900f6 0x1d408b895b183e) (w 0x231447182151e36 0x246459c8a8e821f 0x2314471821500b6 0x73c0f08958822f)) (q (w 0x45c6078ba912b6 0x1020f0c10f1e36 0x456c39e823f085a 0xa7c39d86fd093e) (w 0x2ec474640418576 0x1ff415d85b900b6 0x1cc608788c503c2 0x208c631824f1231)))))) (q (q (q (q (q (w 0x1d0e462824f80b6 0x139402086f50ed9 0x162c00c842d0266 0x116c8ad8bf90e7a) (w 0x25743a1895b093e 0x29a437e805b1262 0xa7c50087570e76 0x231410a87fd0576)) (q (w 0x10b42728a828033 0x18b42c580bf047e 0x116c8ad8bf90e7a 0x1cec53486fd093e) (w 0xaec14f8a010f7e 0x104127895a8083 0x6419e833f061e 0x280437487570e62))) (q (q (w 0x1ff415d829f0e6e 0x3c6c10a810f03c2 0x16c498889712ba 0x401200cc8c511c6) (w 0x64020c9610cf6 0x43e24f858a8033 0x258410a8079053d 0xf3c47190050cf6)) (q (w 0x28ac3ab8a010572 0x16c46280190696 0x431404640799e36 0x141c786f90776) (w 0x13c00e82f101d2 0xa6c19e833904aa 0x225c0208215022e 0xae41e788e31262)))) (q (q (q (w 0x29a43ab8a931402 0x641a58a2b0ebe 0x1e405d805b118a 0x1ea046cf1b02fe) (w 0x25845328215012a 0x2b7433d815d02b6 0x2344ad81d1200a 0x231415c8f1b11c6)) (q (w 0x1e402d80190696 0x2a4c79688e280f3 0x641a58a2b0eae 0x10403c805b118a) (w 0x3bb40ea8b1080f3 0x33ac5938d011092 0xec44af813b0286 0x21240ea806c80f7))) (q (q (w 0x1ec6758b271a72 0x854826813b0286 0x238c02d867b12c2 0x2ec41d8834b118a) (w 0x3c6c00c80791232 0x30da036d00302fe 0x3a347c6867b04aa 0x24641d8801900b6)) (q (w 0x5fc77a8f1b00f2 0x2ec446287fd0576 0x1b64ac817f00da 0x1ff203dc2652055) (w 0x74c0e7895b1bee 0x17fc712408d80b6 0x2c9c5d3903702b6 0xc8c7c78ddf065a))))) (q (q (q (q (w 0x19ec4b0808d17ba 0x3c6c1d8834b0c4e 0x6480289691046 0x1e448c806d10da) (w 0xa446f78c3680db 0x1ec61b408d850a 0x226478d83b11bde 0x435a03dc37306e2)) (q (w 0xdc444c807b0516 0x24641d8806d06e6 0x1bdc00c8f1b00f2 0xf4c18886e08033) (w 0x16a434787dd0ec2 0x16fa036c2c1057a 0x1d744e98b090bee 0x175403683d70eae))) (q (q (w 0x2574074867312d2 0x258c4b3805b112e 0x3d3c719407992c2 0x274c584806d0b7e) (w 0x2d043ab875d0baa 0x3a403c8269224a 0xdec4b08339067a 0x1b64ae889700b6)) (q (w 0x417403cc2692249 0x16c0368a930eae 0x238c4b3867b1672 0x3c8c48c8f1b0032) (w 0x1ee1148fbc80db 0x6444ac8a6710d9 0xf9c4248a1f00ea 0x2b041d787b30556)))) (q (q (q (w 0x17545fe838f0b7e 0x2d04329859d1dc6 0x19ec89a89610c4a 0x189c1bd805b0c82) (w 0x41741ed8269052e 0x45e78d806d0032 0xeb43128edf16b1 0x4ce1ed82690762)) (q (w 0xaba0f0c1171f39 0x8fe0ae81911e6e 0x3af430685cd1441 0x5bc6a6823f1fda) (w 0x9a41c78f651996 0xdc2638cfc847f 0x74c0c882af1a2a 0x18345328ebd156e))) (q (q (w 0x11ac11f8b5916be 0xb440f08cdb02de 0x35346e189cb1eca 0x45c0998ccb071e) (w 0x189c036905d04d2 0xffa036cf1b0032 0x18b47ce81178c1e 0x1c4c4a18b09092e)) (q (w 0x21b453281891f7a 0x7f409d80590602 0xe3c6a687fd1856 0x2b0416888991996) (w 0xaa403a82b10596 0x16c1348a2107b6 0x3c6c00c829706f6 0x4ce82e806d041a))))))) (q (q (q (q (q (q (w 0x21b20f0c6732009 0x2ff409d81891422 0x9a4510807500b6 0x8fc3299004847f) (w 0x1d5c4eb806d041a 0x258c0f08ab900f2 0x6409989191446 0x10211fcf1b00b6)) (q (w 0x8fc303860f1c66 0x2ae403c875d1612 0xaa415881e112d2 0x2464511896304d2) (w 0x64036820d0266 0x1b3a00cc05b1e36 0x2daa020c3b51856 0x3e3c768406d84d2))) (q (q (w 0x15bc2f18df48267 0x8ec2ee41e1950e 0x3c6c036902a8477 0x8fe7ce801912ca) (w 0x9a47ce86130081 0x8fc2cf8b590b8e 0x8fe00c89651e36 0x38b43c782e52209)) (q (w 0xac42e989f8849f 0x93c15ec63d0c72 0x226433589691572 0x196448c895f00b6) (w 0x184c36786d309fa 0x3b42127c01912ca 0x2d6410086130cea 0xed412742c18b3e)))) (q (q (q (w 0x1d6a127cf1b1132 0x8ac242425b84b6 0x19b41ff422b8ba2 0x3e145ed8b6a875b) (w 0x171e04e8484885b 0x377c59386131149 0x37fc82e45dd9f1e 0x226416f83e104a2)) (q (w 0x644b28f1b0762 0x17de1bc90488bc7 0x644b2866d84b2 0x32a40968de68deb) (w 0x2e9c02f861304e2 0x199468c8ee507fe 0xec437a85e30602 0x401400c896504b2))) (q (q (w 0x184c82e412d9e36 0x282237ac6cf0bc7 0x18fc4ad8489141e 0x100458385eb1c8a) (w 0x257c02d861d0d8a 0x3d14331865912d2 0x22647a28f910cca 0x257c55c86f50cca)) (q (w 0x644b2812d200a 0x3b122f5d0050ce6 0x1be60c4818b023e 0x2594398cb7920b9) (w 0x22144e247378032 0x1b2c31e84370912 0x1d7c53487370aae 0x16c3398ab907a6))))) (q (q (q (q (w 0x4b448c900512be 0x3c6c1da8f450732 0xf4a39bc01912ca 0x25a455c863b04b6) (w 0x1cdc32c86610d8e 0x17ac1cc83b51e8a 0x644b2805b1e36 0x96e0968919200a)) (q (w 0xadc2c58b350855 0x1ff44ad808118a2 0x27cc37d8a691286 0x128c3c78bdf15c6) (w 0x1d6c3ae875f0912 0xf4c42482bd0eae 0x25741cc83bb0d8e 0x19644af805b1262))) (q (q (w 0x256c5368b668857 0x12243c78bdf0ffa 0x16c36982bd0aae 0x10ac2f185eb92be) (w 0x198433189691572 0x644b288e30cb2 0x4b448c8f1b200a 0x10ae118825b118a)) (q (w 0x33ba2f1cf3d12b5 0x1b2c2f188850972 0x1cc41cc895f0aae 0x246400c89650dea) (w 0x40143208b41025a 0xe3a215c8990856 0xed41278ee5114a 0x401421582010602)))) (q (q (q (w 0x93e12d812d1e36 0x23144b48ab90bd5 0xf2c6f786590cc6 0x93c1dc861f18e6) (w 0x401400c896511c6 0x1bdc09689191e36 0x1d5c2ce8de28033 0x32cc0ad80b0825b)) (q (w 0x23ca0bcc2ab02f2 0x3f04477424f8d5a 0xf2e3c5892284b7 0x2392215c67b1739) (w 0x3f0c47985e38d5e 0x272c1cc83670032 0x414421585fd0082 0x41545c1847f0c06))) (q (q (w 0x17ae33d859f0b96 0x21bc0548ad305da 0xd9c00c88e51a36 0x1d5c4eb848500ea) (w 0xec483883991fc6 0x180c2fe80411396 0x172c215905108fe 0x2e0c5c0867b0b3e)) (q (w 0x17ac0ad82ec8c77 0x1abc66f80a903e2 0x3f8c3ab89d70c76 0xe64242805d1702) (w 0x272c1d890710776 0x11fc30185fd0082 0x172c21590511706 0x142a2f5c67b0b3e)))))) (q (q (q (q (q (w 0x2ec431dcafb15d6 0x1d5c28c8aa7196a 0xac412583d5087a 0xd9c00c8cfd15aa) (w 0x121403a85c50b9a 0x2e041cc8da71d6e 0x1044e583b120e2 0x2e0c23f86030bfa)) (q (w 0x167c2e5842b20a2 0x2a9c31d46ad8cf6 0x94c28c87570562 0xdd45d8843d07a6) (w 0x17ac04e8045196a 0xd9c00c86ad0232 0x121403a85c50b9a 0x2e041cc8da71d6e))) (q (q (w 0xec48388d2707ee 0x180c2fe80411396 0x10ac8288b8308fe 0x11633d859f0b96) (w 0x31435790e720a9 0xec41dd9071008a 0x10ac82880411396 0x11fc2fe86031706)) (q (w 0x11633d859f0b96 0x10ae28d851f0ed9 0x10f647a8b6911d9 0x146e3ab87d31851) (w 0x28845fe80331ac1 0xf8c12490268a3f 0x169c714459f87ca 0x121424386010b0a)))) (q (q (q (w 0x2a9c286840711c2 0x2e9c2ab85890f32 0x19ec32688ed0d9e 0x23ac180859f033e) (w 0x148c01a8ceb0216 0x35840168f1f11ce 0xec41c890ef0032 0xc9440b45859032)) (q (w 0x4102192c205077a 0x1b3c192851f0c26 0x38241858d5b1c72 0x3dc675858521de) (w 0x25d2192c3b10722 0xc946a8826d0cfa 0x34f40e7819319d6 0x4946b38888864b))) (q (q (w 0x2d2a2c2c67d0252 0x169e1338d670cf6 0x17ae056867b1d01 0x147c4778585049e) (w 0x34c456d80ad0b4e 0x1616291858c849f 0x2b6c31dc51f2021 0x1ab60038d37015a)) (q (w 0x1c6b182691a6d 0x1bd601a80331f7a 0x184c4e684c71771 0x23dc36986190c02) (w 0x237440c8b7d073a 0x72c0e4816d11ce 0x23940b081cd02de 0x67c3568009000e))))) (q (q (q (q (w 0xac47de86f50336 0x2b451088db055a 0x15f45d38ed682db 0xe3c5878c2b1bae) (w 0x2dc46a582d31b6a 0x74c0e7816104d2 0x2400388eb0396 0x2c3c6ba439d843e)) (q (w 0xe3c47985490c9a 0x1aa41cc86af11ee 0x162c3d1876107aa 0x67c47588e70abe) (w 0xe7446e88e50912 0x20fc13484870892 0x33c15886ad02aa 0x5b401b8cfd16e2))) (q (q (w 0x152605686f50336 0x272c86d8653071d 0xbbc10287c11716 0x33c2a48593095a) (w 0xe7410f826916e2 0xdc67e84870892 0x1ab437a819b02da 0x5b68088d37015a)) (q (w 0x5b60b6824f1a6d 0x34442868659119d 0x206447a8ebf196a 0x147c46b424f8032) (w 0x239469b8d31033a 0x169c56b439d801a 0xe744448d371a62 0x34dc003863a873b)))) (q (q (q (w 0x404228fc39d033a 0x2400381611442 0x15261ce80330a3e 0x147e28f8c970739) (w 0x235a2d3c6650d0d 0x27541ec463b96e2 0xe3c20383990b86 0xd9c6eb8cb50032)) (q (w 0x235c70a859d1702 0x23b431d82b10546 0x1c470820d0452 0xa8e47288dd033e) (w 0x23941518a2111ad 0x15240cd8a590a3e 0x1662151c16d073a 0x56c69b439d9ef6))) (q (q (w 0xa8c05380a11112 0x147e35b88e487b3 0x23bc47982691a59 0x23942a4c6b30d5e) (w 0xf6428f88db0c77 0xa8c05080a71112 0x65c0538d608547 0x55466e8bfd0e46)) (q (w 0xeec7cf43d9839a 0xa8c69b8f3307b2 0xf6660e87d68547 0x42c19280f9049d) (w 0xf6445d8199033a 0x9a447788e511a6 0x56c69683071a72 0x19cc55d88e7052e))))))))) (q (q (q (q (q (q (q (q (w 0x23b420382a30cfa 0x5b447088f30cf6 0x1ca127c5e31686 0x17c406a8d4f07ea) (w 0x222410f80290066 0xb5413382ad0c7e 0x1fcc4788fc71e2e 0x122445d84950926)) (q (w 0x239c0b688e1052e 0x23cc339867b0546 0x3852192c24f0bc6 0x157c47785d90b3a) (w 0x554572883f0886 0x23a40cd819d033e 0x23d4473888711be 0xa8c33e86731576))) (q (q (w 0x23cc33d88ed080e 0x178c5a1816d11c2 0x222405388e5064a 0x357441f424f849e) (w 0x308c2af88d3033e 0x2b5c12743d98eca 0x239c47283d90216 0xa8c33e86731576)) (q (w 0x23cc33d88ed080e 0x178c5a1816d11c2 0x1420b6cd37064a 0x14241f884cf19aa) (w 0x1ad45718aa701d6 0x101c2c687990d6e 0x9f418d8b2e80a3 0x38409b8239002e)))) (q (q (q (w 0x3ae0c5813907ae 0x343a127c61315b1 0xf4a151c61b1186 0x276c1e940eb81d6) (w 0xc964eb81868637 0x21ba1ecd0eb1235 0xfc64fd850d1ffa 0x110e488835711f1)) (q (w 0x133e49581a510b1 0x23cc43e80c51a35 0x25dc0a6890c8a3f 0x26fc1ab8a2a829b) (w 0x1de22f1c8f31252 0x187c58145f185da 0x2c9408c46ad83fe 0x1bd615c829a8d6b))) (q (q (w 0x30042c48531166d 0x41344eb82150f32 0x203237bc113030e 0x3522398c7e906b6) (w 0x8e401f4737859e 0x2f4c6e490408473 0x30dc1248ef08e7b 0xf941f1873d0266)) (q (w 0x17fc68c47438762 0x192c32985a307fe 0x2d4c00745a38cf6 0x26ac74c840a8f73) (w 0x1c7c290820b0d72 0x24f42948ac90e42 0x124c24c84231336 0x137c26a440b937e))))) (q (q (q (q (w 0x124226fc50d0a1e 0x1ae42c444918c2a 0x338c304471f818a 0x3f7c3ab825515c6) (w 0x1b4c1cc8f030e43 0x2a1c6858d048faf 0x453c1ea47fd933a 0x208e4e8862c902f)) (q (w 0x11d42a784091065 0x9428f871314de 0x21f4405807f137e 0x3aec4b389530cea) (w 0xb7c6d944099372 0xcb46d9484985b2 0x21b61f283e30492 0x41441dd8cf312e9))) (q (q (w 0x22265eb84c0910b 0x225e7c2824d14b5 0x86a452c1cd17d5 0x1d404081990392) (w 0x311c3e486ef053a 0x95466581190572 0x183c0aa83bb0726 0x317c593859e8437)) (q (w 0x5541dd83930396 0x184c10d90988397 0x16d40e5907112ea 0x19e4472421ba0a2) (w 0x41546f9876118c6 0x127c41e862d0f92 0x183c3ff897721c6 0x41c43098bab0232)))) (q (q (q (w 0x25d466585b50396 0x1dc245dc1550776 0x394c4b3867121b2 0x202c4dc883d1066) (w 0x2eac45d86af018a 0x184c08c90b71946 0x183c2c089751996 0xeec2da81cb20e2)) (q (w 0x86e10d905102aa 0x30022c0c6791ab5 0x2eac802829d159e 0x674033867700ea) (w 0x16040048ea90166 0x332c08c82550af6 0xc9c369866f0aae 0x72c838839312ea))) (q (q (w 0x41540e4819f0b6e 0xeec0aa83910436 0x86c1d286cf20a2 0x19e82883bb02aa) (w 0xffc10dc0131ab5 0x1abc38b89c0874b 0x42dc8438b908b03 0xb84419466f8d5e)) (q (w 0x35943be87a30cde 0x24f44579051096e 0x42dc04586af1336 0x2942170cb9d12ea) (w 0xac412a83910276 0x3b4471c8041064e 0xffc1d882590266 0x414430982e120e2)))))) (q (q (q (q (q (w 0x42dc0458975173a 0x6242a98dae85c3 0x1e8c3cc8a1f15c6 0x1abc17089b91c62) (w 0x202a170d0b70116 0x9943a2886d03b6 0xec41ff860904aa 0xac4878880a8cdf)) (q (w 0x30da338c29d0e8a 0x12d406b83e31d9a 0x419a06bc99d03b6 0x16406b880b1d76) (w 0x34646a6815f00ae 0x183c338825519d6 0x25d482883b10cde 0x2c2485b808b02fe))) (q (q (w 0x2e742b785770e72 0x9dc11a88cc80af 0xf5c14e829f073e 0x15c83884b707aa) (w 0x41441bd843f088a 0x266c45789750bea 0x1c4c39c90b70116 0x15dc42b89d70eae)) (q (w 0xe4a02bc6af173a 0x9740238d4d02be 0x9dc11a86df0e5a 0xf541eb8399073e) (w 0x299c14f89d70eae 0x25d42fa905106f6 0x12dc12a899b115e 0x1abc42b81a502fe)))) (q (q (q (w 0x181c3658d4c808f 0x10443b88b5901af 0x12d424290bd0826 0x1f4045880b216e) (w 0x9544ba905100ea 0x26745ce8a870ade 0x299c51780468827 0x15dc42b81a50826)) (q (w 0x2daa023c6af173a 0x2a1c2b78b771a0e 0x2c7419c41a5933a 0x26ac30382150d96) (w 0x25d45ce905116b2 0x11406b87708827 0x25d45ce84130832 0x2ecc4d54045a0a2))) (q (q (w 0x35e14e8a2500ea 0x17f403a8d570ba1 0x333450d847f0d0e 0x16542a084310a6a) (w 0x9545ce8d23008a 0x26741fb8a9101ae 0x62a209c8f312ea 0x38ec0898b290532)) (q (w 0x12dc54880d70826 0x2a4c50089d706aa 0x26e44798c630eae 0x25d41fb899d16ee) (w 0x57414740d7973a 0x10ec06c819901a6 0x21f489481d119ba 0xfd403a808b0f0e))))) (q (q (q (q (w 0x31a424687688533 0x153c26584d308ea 0x3c545e485270a16 0x2c8c33a811b137e) (w 0x2a9c4f982151356 0x1d5c3ad8a8f15c6 0x24f482a8c6306aa 0x107435780c51336)) (q (w 0x132e1aa8da8883b 0x34244dc82990839 0x42dc5ce897520a2 0x1864328441d8d5e) (w 0x16540798401161a 0x26744ba841d150e 0x118a20ec6af173a 0x3cc1ea84010732))) (q (q (w 0x26744ba8b9d096e 0x2e9c30c8bbe88c7 0x3aec0a84651993a 0x225c43e89b9196e) (w 0x275c84f90551976 0x1d5c3ae861911a2 0x3cc2318401161a 0x14d44b3865120e2)) (q (w 0x414454387c10b2a 0x42dc5ce899d12ea 0x33f446a4151818a 0x1a0c3168ebb0826) (w 0x29343ae8e991612 0x32dc40582c307ae 0x28045498c9b10fa 0x243c3db88570c1e)))) (q (q (q (w 0x25e44ce817d0662 0x10e428c83f7018a 0x26e429a89670862 0xd945ce89750f76) (w 0xcc62a089bf20aa 0x1a0c47980d70839 0x3144bc90a91356 0x15044df84390a32)) (q (w 0x25d43dd89b920aa 0x40c29d4413973a 0xcec09b831501fe 0x33f41a388f30236) (w 0x1c1464d869110fa 0x1d6c4eb8a9313e6 0x104c46a80790eae 0xd94198857710ae))) (q (q (w 0x14d44df905512ce 0x3e8428c85410862 0x25e4828837b12ea 0x14ea081c0c5173a) (w 0x142c18a80e509de 0x2c8c08d833b026e 0x174c5bb89b90baa 0x2e747d086930d22)) (q (w 0x2674828837b12ea 0x3a8c36585948663 0x38cc31482b10912 0x181c4dc860f1d32) (w 0x2c8c340836700da 0x1a241988527047e 0x25d48288269018a 0x147a11fc8f3173a))))))) (q (q (q (q (q (q (w 0x3b4c03a844d015a 0x183419e820d1442 0x26fc5a08b810236 0x27cc3828b09047e) (w 0x1d744eb8a93154e 0xd5403c87570eb6 0xfdc1fa80c511e6 0x8fe4ba905104d2)) (q (w 0x429474c82b11499 0xd9425589b90c1e 0x369c03686070a4e 0x19e45c18b43137e) (w 0x9a411f83330d06 0x8fe5ce897520a2 0xcc642b814314a1 0x18b4220844500d5))) (q (q (w 0x22bc75d8a75017e 0x1bf44058fdf1336 0x28043df87570e76 0x11d2209c787053a) (w 0x266c45787870dfe 0x359a20ecebb1016 0x107446a86071706 0x182421f844d00c2)) (q (w 0x42dc4ba85f520a2 0x9a45c28cca883b 0x111621f8a7e8873 0x3aec64c84638c5a) (w 0x50c4ba90510586 0x25e453387131612 0x147e40590b700fe 0x1b45ac85c514b5)))) (q (q (q (w 0xec404f81dc8c53 0x41c221cc439090a 0x202c4df81db0f6e 0x42dc4468c990cea) (w 0x2a9455084030872 0x326c08a854f0e22 0x25e471d8143193e 0x166442b9055018a)) (q (w 0x165429a89670a32 0x2e744ba86291372 0x153c23a4439a0a2 0x2a9c510850b00ea) (w 0x2a643ab820d15c6 0x23cc1aa811b00f2 0x25d485b83471d76 0xb0c82880c512f2))) (q (q (w 0x2e3417743479016 0x41c41a380ad158e 0x26e421c81d103a6 0x1f0482a82690c52) (w 0x259c28c859920a2 0x2e744ba85950a6a 0x2c342248434868f 0x40c07981510802)) (q (w 0x5464ce8975173a 0x943438af10811 0x163c2a084311fa2 0xec40ed865103a6) (w 0x4640a890711d5e 0x16542cc8535068e 0x25e44ce897520a2 0x56c0864347973a))))) (q (q (q (q (w 0x3e3403980d310fa 0x9b41748b270236 0x92489b88f304aa 0x3a5401282b1186e) (w 0x10ec4b383e507c6 0x31429a8591178a 0x25d43fe82970ae6 0x267454390b70532)) (q (w 0x4365ce90510762 0x337c0a180570ee9 0x166c75d81d31c76 0x3144bc810d2202) (w 0x2a1c85b829910ae 0x1ff44dc9051133a 0x294202bc975173a 0x33d2023c143008e))) (q (q (w 0xa742098a0106c2 0x318c6ee88f2821b 0xe4c3e4815d0ec2 0x107430786cb0c5a) (w 0x74475d810d04aa 0x12dc2cd804710fa 0x26e402b90710206 0x414485b87fd0532)) (q (w 0x3144bc89750bea 0x2e74543857310ae 0x19e44df4057933a 0x318c14cc36511e6) (w 0x102606283619456 0x26fc209c5272151 0x1a0c33c8b431356 0x11221ac0c50666)))) (q (q (q (w 0x10d447983551642 0x10243ab8a011526 0x1164ba8d23096e 0x69444b8af51f09) (w 0x11462980d68873 0x74421c89b9086a 0x166c4ba8297018a 0x41c40a88595150e)) (q (w 0x35a022c99d173a 0x121482a8433086a 0x11c03a808b216e 0x26e425b80c512f2) (w 0x15dc42b899d150e 0x11e5ce81510b2a 0x21f482a804500ad 0x5442ca8577008e))) (q (q (w 0xd82022d071173a 0x183c31687c90ec2 0x17d40868255083a 0x12dc062897912ea) (w 0x20cc023c787216e 0x15bc42b84b51522 0x2e744ce85770ae6 0x11424489b920e2)) (q (w 0xeec233839281af 0x434023825510ae 0x41441fa84bb0f0e 0x25e44ba85f51f42) (w 0x122425b80c5173a 0x18643eb4047a16e 0x2e744058787098a 0x42dc24489b912ea)))))) (q (q (q (q (q (w 0x35943be85f8821b 0x266c49e88af0116 0x335c43e4361818a 0x43425a836101e6) (w 0x3e8485b9055008e 0x12dc0628b9d133a 0x4012023c4891372 0x3a6432c86811792)) (q (w 0x183c62486cd137e 0x27cc58486eb0c5a 0x23cc3ad875d06aa 0x31482a84350812) (w 0x26745488489096e 0x11406b8047173a 0xf52022d0711372 0x202c3c383990e42))) (q (q (w 0x12b425f8635216e 0x12dc4ce84890972 0x11e5ce89750c26 0x2a1c3fe8ca70871) (w 0x11c0a885950b36 0x25d483880450c26 0xa5c0628b9d133a 0x39347e88af0808b)) (q (w 0x2d4c5ef842f0722 0x1ff41ff8ce105c6 0x15dc2b9856f150e 0x3abc3098259143a) (w 0x19ba023c3b1133a 0x294439c82551d7a 0x337c03e81430e26 0xec44bc89751c76)))) (q (q (q (w 0x414464e857710ae 0x35e40582bb173a 0x74c5e28e9510d9 0x21b2079c99d1c9a) (w 0x3cc06b81db0222 0x25d41ff8c9d0ae6 0x35e5ce90510762 0x30dc74c85ff0455)) (q (w 0x26fc0128a4d00ae 0x15dc54385190862 0x9fc158834b0be6 0xf941f185990b36) (w 0xec44ce81db20aa 0xa5c02280471372 0x183c8288b9d12ea 0x9fc661874281e7))) (q (q (w 0xec44ce83e507c6 0x9545c28cea821b 0x25e442b814314a2 0x2e7482883b1018a) (w 0x1f40ec81119c76 0x186c08681d31c76 0x26e4079880b0576 0x25d414b8045008e)) (q (w 0xd1a086d051173a 0x21f47a0905500ae 0x1f242a98a1f0312 0x3aec3c3862d1046) (w 0x202c15d810d216e 0x3144bc860f01e6 0xa5c02280471372 0x35c8288b9d12ea))))) (q (q (q (q (w 0x11402389b9018a 0x41445ce8975052e 0x5dc046813280af 0x164c1f283e310da) (w 0x1141d883ff193a 0x35e02b8b9d20a2 0x164c25a8d7107c9 0x1c3c66f40f38ade)) (q (w 0x202c15d862d03b2 0x2e9c43681db03a6 0x35c307861b01e6 0x11c4dc80570912) (w 0x414414b80450762 0x1165ce899d12ea 0x2d642e680591799 0x7640e9914702be))) (q (q (w 0xb4c1688db90e7a 0x33ac68c8ea31a9a 0x11e134899d0762 0x147c5ac85cb19a5) (w 0x38ec8a3815f1d7a 0x9a46a68ccb018a 0x15e42b905112ea 0x2e346eb8deb05dd)) (q (w 0x35e13481911442 0x186410f8fbd0989 0xbbc82a823f0b2a 0x2ba40be8c6d0c22) (w 0x26e406b80570aee 0x2e74023907112f2 0x3534751838f1996 0x11446a897504d2)))) (q (q (q (w 0x6943694057a0a2 0x17345ac40d78c26 0x75c06491471442 0x3a8c06b805703a2) (w 0x414402288d504d2 0x23ca02bcb9d12ea 0x38ec85281430c62 0x25e40e882cd20aa)) (q (w 0x11446a804720e2 0xeec42b839912ea 0x15c1da83b91b66 0x77206bd051173a) (w 0x25d402288d5008e 0x41445ce80570776 0x3f0c4b340d781ae 0x2ff42a4836705e2))) (q (q (w 0x6440fc8ddd1a66 0x415405080a7015a 0xee46d980d7171a 0x267402b8399076a) (w 0x41c413480c512f2 0x25d402288d5008e 0x2ff202bd051173a 0x29c0fc815b219e)) (q (w 0xd5414c40d78142 0x62c0898ec0821b 0x414403a80d71c76 0x1e206bc0c512ea) (w 0x31408680d713b2 0x35e828897508d2 0x5461da8cdb071d 0x1f0482a80d7213e)))))))) (q (q (q (q (w 0x2354023907104d2 0x41445ce8975008a 0x14f4081405780ae 0x11446a804720e2) (w 0x15c543905112ea 0x20ca06bc99d173a 0x15c54380d7047e 0x11446a804720e2)) (q (w 0x2e744ce897520a2 0x11e1aa9054808b 0x14dc36386a30815 0x1e6430389b90b12) (w 0x275c5ac8dff176a 0x37846a482470e22 0x3fd42af8a7714ce 0xaa41dd83b910ae))) (q (q (w 0x26742fa8b9d1d46 0x9a4022898912f2 0x15e0bf905112ea 0x1a0c0558b591a65) (w 0x22146a689cb0ee2 0x127c53b88570776 0xb3c16689b91016 0x25e45ce8db308d2)) (q (w 0x25d413480451312 0xee46a140d7a0a2 0x41445ce805701ae 0x15e02289890366) (w 0xac406bc357020d 0x3a8c4df88f30276 0xed446884ab0726 0x2e7402b8201040a)))) (q (q (q (w 0x6cc828897504d2 0x2d9202bc0451312 0x23cc178810386ae 0x2344255838f137e) (w 0x6cc5ce8205076a 0xac423480451312 0x288410682690556 0x41444ba805700ea)) (q (w 0x37ac7638de4820f 0x1d42348107169e 0x9a44ce8b9d00ae 0x405202bd05112ea) (w 0x215c4dc82b10abe 0xe641dd87371a92 0x38540e38d4d16b2 0x2b440581f9216e))) (q (q (w 0x11a404d80a1014e 0x1144c48979173a 0x41e828897504d2 0x2e7482887c1213d) (w 0x3a64526417d92ea 0xd5c8aa8ec90452 0x1dc415882ef0c1e 0x1b544df88f302ba)) (q (w 0xe4c6a68ea31372 0x331461588d10956 0x41c0be8205076a 0x4144134805710fa) (w 0x1144c48975173a 0x57879e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,9335174030109896605774),(8,1026919682631073939),(9,106115153797167),(12,14362787926),(16,9150620989088540336225),(17,8377647825138995449960361045000223),(18,16644579511),(29,693282995252667918627511648273),(32,1139540460647653546),(34,16242188402),(35,133045269504055),(40,1271282688770091462077457424766480533688680471),(41,9187568552324171063504),(43,1089992067847700545),(45,14362001441),(50,3166841946425577600608726120151796729356886022),(51,9335142459828568408161),(53,1961678858904729135355793793274191221388332295640783626250),(54,9335137998015013806255),(59,1012654900665982928595003252751),(60,96722736381154319414001696),(61,1040445325121503367),(70,626472922447491476327232839853),(73,936862535235281035),(89,510085402036187522577743298694),(90,927837191354318991),(91,117659959279767),(98,16241279009),(102,544756790596415182150296567953),(107,299601136580988802734108131342),(112,708186330525489717430808944659),(115,1139543210836074669),(117,239478555724302879372056982676053456799775627191435274),(121,42041703709571509027373612883984629932),(126,9003105606939358675099),(129,36572404367797585294180384),(132,869297543829495962),(134,1089933786348986393),(135,12987016787981905428497),(136,40213366126256777467605935777137418254),(139,1139544859096866925),(140,1425454),(142,117570471175457090184601610),(145,824252750724522122),(149,1080969475833340078),(150,1445780281935847462),(152,1026942225639661710),(153,9335169527061367193785),(160,85765866643483),(162,711654509138894875),(166,1080966172666748955),(167,10551893420373096783894),(168,1139531664554631338),(169,932333094467510411),(182,100067303481398),(184,1058448728715944075),(185,547232367410423296172934414472),(187,1581239),(188,510087819961685794521800114310),(189,1008911882129981473),(194,240188175866838093827227697166),(222,85771571437601),(229,9335079428127496331421),(240,76473450461725696653500592),(245,1026919682631073959),(246,94018043199622),(247,98416089710726),(248,124804368777350),(251,14905419600110310195234),(253,95117554827398),(254,815247750492995727),(261,194621209395299),(264,118071179614531193319503968690908673177191760875039581545097805846),(267,2515308503280075497716417898545186),(268,10847144907794660253702),(269,74055635544820856545615919),(270,9150666050926625734753),(278,846779546699489450),(279,1035927981128999046),(284,9740205157030922625030),(285,2271889873848535090615370587144226),(295,9335137998013403193519),(299,2170465435547780508135207559380998),(300,139104932995265),(301,138554170064950),(302,10994736881380184383498),(311,6862972516324592582815),(312,1053937981860438154),(319,9335174022963675136160),(321,1085497266461343889),(327,918831641232777354),(329,1067482316853862573),(330,130302598029450),(337,626471110792823555704424341674),(350,596758433233301089616807788576),(352,9335142504913243177129),(368,599225242272916937949978034207),(373,1080969475564880016),(374,102815746965555),(381,11289920815357093109778),(388,8965964399368870273158),(389,1089971177462849682),(396,1062978719844016334),(397,19647258430245742634549270),(399,1349350272047792569611518550783156927389179926),(400,127243722429311588778786836),(402,1860004240370647062),(404,1139544860908789941),(407,123708816728209),(408,40212311210669708606488358185901219854),(416,102266997989527),(424,9335174032310597722319),(433,11806461178465904492561),(435,1859799),(437,1008911880117420065),(439,76472970675220451356410024),(442,136352328261814),(444,136351858475181),(462,8892344072755133939872),(464,123617277192009961460531234),(466,5132048864036631384058825353732143),(468,2515266397298923014271456770277404),(470,9335115467920034455733),(478,579420622632305915048553078938),(480,5030636797278768260128403947790401),(485,886434588447054839993682411584),(492,864778000343449633),(493,106115422871725),(504,846815671117875965491073966150),(505,2434136767347830231678982132613144),(511,1139544861982597307),(514,2028466291749552967052931537059858),(516,96722994306774493689143321),(517,7261716729511002013688375292928081),(518,12027736546106405347334),(519,42041744291720667438282244645521866783),(521,299615645461887267888804659225),(524,1040445877024710791),(525,579425459516324627911827079302),(527,9150598488137800417440),(533,123314123386405015691821122),(534,747792257178849425033580109862),(539,132506990485680),(542,931005871429744064899861381174),(545,9150449853946866901047),(546,1058448728514207819),(547,12175328519691929477130),(549,8671005660219421343883),(557,15200626076826045120544),(561,911194900205812717419707850800),(564,1058448728514699406),(565,1058467422225785007),(567,932341339932188702),(574,114912589373578),(584,616566986015747811328042590413),(589,614090803336724210853124243600),(592,1058448728111824942),(593,1085492868750647503),(594,1026937277300465809),(597,626470806790395641032617558130),(601,626472622171607640907651326121),(602,1026944424327389329),(603,1089933786348920879),(606,1089998111067873369),(613,19647073926776208520060942),(614,1117010367815032890),(615,9150449837458353037343),(618,12470512453668838203410),(620,581901340111485295569820836040),(623,846853145309220564801958363154),(627,931043344219167655751412285492),(630,16617236399593237087901235419493253126),(637,11843318655411645177888),(639,1085473625686122641),(651,109413622014098),(653,1020135437826175646525613670425),(661,123314123386405014953541657),(665,129206173704365),(667,1585386372356341792),(668,9335079445721964552407),(669,307044495029234019142147137554),(670,125359158403281),(671,72846451628422881728651424),(673,2398324453952576544793),(689,138553498763357),(690,123315045737123898500644930),(691,123314123386407213708361757),(694,138548934877277),(696,8301994203254759858316),(698,9187505493131415257245),(701,1139536064882999453),(704,3579078195460010352663),(706,12986944724889504055321),(719,8412584595705812050080),(721,1139544311622803643),(722,9335137998015013961932),(723,76473708779194222143520949),(724,4316799350066922192914),(726,307042076882487431396084695084),(727,206716307021912),(729,16175112400),(736,108202698242195238399959087),(739,936862535235395729),(740,128106460790951),(743,12618090908207934758934),(747,1085496717980852429),(748,1349335297463611990350640413746811213680492578),(750,76473450263543670596026540),(751,500915584819723041118006952914951292125218),(752,1121528814205984944),(753,6490985164575116540406651842584608),(755,529526884168629542562048714466003387629583),(757,601709589149281074296187338886),(758,1117024664621465800),(759,1080992019110232232),(760,767579347911589341587751493663),(763,9335169526508725649581),(765,129204025663563),(779,9150670557278186635437),(784,1080994218401956012),(785,9298244509318241558704),(786,9298240006267967209642),(792,2398346975798534291481),(793,2040042),(794,76473450479740094089068732),(795,5132066196709630056607006040924331),(797,6899902034917157134390),(801,931039112868091513011654033446),(802,86871083008033),(813,13872496542212319518776),(814,62568515887658852229988495),(815,13724936101522781667380),(820,121509860958363),(822,1139543209829384365),(842,1139533863711998048),(843,76473487400253688770855081),(845,1382800026555699317580573137118768429172752410),(846,9335142476323255894044),(848,86871888371745),(850,1116998823077904544),(854,9335169526511208628397),(858,8486322025807008301102),(860,8929264529717450252377),(862,10588822942266880737311),(865,888878731603387024313852297264),(868,9150512907648506642489),(875,626471413208890032881357258924),(876,14351864145614343323654),(877,8486466158036507517062),(878,14499438098204019736582),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(881,14942159955973048975366),(882,15089733908562725388294),(883,15089887040847405711394),(884,3449143),(885,34155991687204313848217632),(886,1932097572630560800),(887,3547439),(889,3285257),(890,11142342363015744405542),(891,1967621529448431369233158063210521),(892,8296213649545309759541139105619982),(893,3481873),(894,3514641),(896,3318037),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(902,3416349),(906,3514655),(907,3579078225696647274521),(908,14499591230488700059682),(909,14647165183078376472610),(910,14794739135668052885538),(911,106394401390617084824395868),(913,788217906391629963),(914,4828259715543542787479122960686501842062147609),(917,86871888756769),(920,1116971876250738704),(921,262470491963684848499740205066),(922,2629935),(924,3481903),(927,3186995),(929,42041866003515193070733563157533687952),(931,14647165200672710262850),(932,2892087),(933,2548015),(936,3547447),(937,9335137998013738647697),(938,80273610948675),(944,3547457),(945,3318087),(946,29319845722928921377816598),(947,3318099),(948,14942313105852063088706),(949,58035339135439730027274273),(950,15052993570294320398402),(951,1035926881885814886),(952,1089951383434608754),(954,24181431311140196295327758),(956,11437373169657520209951),(957,3514703),(959,9150427321111833264248),(961,16926990841650492131713038),(965,13208413754460270772294),(967,1085492868750647441),(968,3383643),(969,3416411),(971,58035339139943329654644769),(975,1121528814205984976),(976,1116972981198831736),(978,1053922586415644778),(979,626470506330030859574549512361),(981,4103505916690493054526937070523963172245274690),(982,12987052816778589241376),(983,31435871654542306642878486),(986,968361891486376071),(987,710654055225011278907630157849),(988,626472924403062544563535609934),(989,1139543212648243401),(990,1090000867430719627),(992,1139539913106481325),(993,1062978719843991756),(994,122408203798455938494070850),(997,1139544860908806325),(1000,1089975025887764626),(1002,109412615340170),(1007,113808983597127),(1008,1139544311153000629),(1009,1139544312226742453),(1010,623996742093032377856596467912),(1011,1053956125546889354),(1013,85771571175457),(1015,1026919683100868776),(1016,76473745596118427319787680),(1021,1080977169931051089),(1025,1058442131310518414),(1031,16912613392),(1034,1085481321395208337),(1035,19647258394216945615585294),(1053,11806208973589243494429),(1054,34156139337730741036646417),(1057,105563720744993),(1060,8929309605300572397682),(1071,1085496717645291693),(1072,9335174030106943537182),(1074,7600896314764337471503),(1078,74055635544825806093287538),(1082,9335137974922652352681),(1089,34155991763778151360233489),(1090,139104462545035),(1092,594276508710496062912792690845),(1096,9298086856938037305359),(1097,963870385950048399),(1099,1139543212648169641),(1100,963869287847886934),(1102,80273610948698),(1104,1008886590141939808),(1106,1013430875927601309),(1108,80273610948733),(1110,8633918497494601515146),(1112,34156139261156903793066016),(1114,282270278373146871828672757766),(1116,1135006073687965820),(1118,1612416774937829414),(1119,932333094467453073),(1123,116009685147786),(1124,58035080944080237218766879),(1125,936862535436583047),(1128,1139547609687875765),(1129,57128644878783260614418486),(1132,9335137963375833579550),(1151,8265105217604838694970),(1157,117651435413527),(1159,1020139065046356348182167224352),(1168,10551929459065653248025),(1191,15705161806),(1210,1982698),(1224,100949475365900790123339790),(1234,869297544769192109),(1240,1085463728873414795),(1241,68915671611061580860604555),(1243,8264843959342521901081),(1251,1080969473349263407),(1252,12322934001327489499206),(1253,8929070911221921120426),(1255,1139543211641249949),(1257,3383655),(1258,2941249),(1259,3383583),(1260,2629919),(1262,133603548512320),(1263,1364647868610920486),(1264,9150621011627119288416),(1265,1117019166458298457),(1266,8486047271590759768153),(1267,3088695),(1268,106394622792125094088638496),(1269,1058459725644046478),(1270,68611004897670781668360230),(1271,3793243927188003799253202512371734),(1272,103366643826715),(1273,3449209),(1274,1445722007819452472),(1275,1445722008624889912),(1278,114363102478471),(1279,8264979067335235330075),(1280,3383599),(1281,3088671),(1282,1697910392007360544),(1283,299615645461932312132019552281),(1284,36574286124865180886564896),(1285,13872496542763753201752),(1286,29319698112917294823981078),(1287,136354475982937),(1289,36573843430029008950460454),(1290,8855473062466563088465),(1291,3481959),(1292,8302030242499689455758),(1294,76473450479740095162712240),(1295,3547423),(1296,1058448728514674830),(1298,11142297321521979711530),(1299,34156139369243293977493518),(1300,963883576465236046),(1301,11806425149669892284448),(1302,1080949679992873053),(1304,702611024255623227),(1305,8670739917045080899614),(1306,1917114),(1307,13577348635934461657136),(1308,1008911880251637793),(1309,12987471686730588627024),(1310,1020099166546597742856454406176),(1311,1094477525801844870),(1312,932354531118497878),(1313,1013423728900579470),(1314,1013406134097330321),(1315,968374535870169230),(1316,11437526296992653131814),(1317,34156139369264188121284678),(1319,1008911880251736097),(1320,14508844018487257410519054),(1321,10551974489564368805902),(1322,837771247731761298),(1323,139104596893867),(1324,1013416029701980302),(1325,1139543212648366288),(1326,279798327561762288056119066655),(1327,19647258394216945615552526),(1328,1085491219751624864),(1329,932341340871843994),(1331,10551947455322220896270),(1332,3514721),(1333,2892097),(1335,3481935),(1336,8855473062466562695215),(1337,9335137994166656237728),(1338,24181431311148993462222862),(1339,3579078221848289452046),(1340,9335065917326600863884),(1341,2064570),(1342,707150362641645626),(1344,1134987379708313724),(1346,9335079445721628926112),(1347,1139536065151606984),(1348,1117012018962530509),(1349,716150961873731630),(1350,5866722219609308217422),(1351,34154552733070276633559054),(1352,1026944424327389391),(1353,3383607),(1354,1445722008624758840),(1355,11843201539279130247199),(1356,19647073926779507122053142),(1357,2810167),(1358,195611453197918226425913270294),(1359,16980418780),(1360,3449175),(1361,1292580927314640918),(1363,3383639),(1364,3088727),(1365,1697905443869343766),(1366,1292563883072307222),(1367,151046518514938761147261861910),(1368,1292563332980850710),(1369,26599578080273431238426646),(1370,86867928686625),(1371,121509860958346),(1374,11437373169657520111641),(1375,9150593972441799458873),(1377,10469466140),(1378,932347937941610635),(1380,14315123807345938333762),(1381,16980418748),(1382,1139516821147631770),(1384,1589806406616612896),(1385,842260551895662682),(1388,1062978718233223343),(1389,932341340804694166),(1391,1094504467595583658),(1392,19647258394225192422604814),(1393,3383631),(1395,1139544862318485692),(1398,2941271),(1399,1139543209829310624),(1400,62871780463815627174445190),(1401,26599578080260235488075790),(1402,7084346957107501006992),(1403,1040432130981970062),(1404,13208413754460270542886),(1405,19647110820264355939139598),(1406,932325396946477102),(1407,842269899086766219),(1408,14508844000472858901004302),(1409,9150670557827942449320),(1410,869297544702107818),(1412,3481969),(1413,4464634531228745654297),(1415,1080987070167130256),(1417,1103485275215413408),(1418,240186966941167111731060932625),(1419,1950076232918056974),(1420,1035877396009836583),(1421,1035927975893524519),(1422,103366643761203),(1423,103366642786347),(1425,7651246166),(1426,8486322025807343861928),(1427,102816753819802),(1428,34154552728566677006180377),(1429,31131869222130632009891854),(1430,2028448957264014187361744988487686),(1431,2028404384168011861222355525255174),(1432,6862832853051513225232),(1433,6899798441129872670736),(1434,13872496542762679066649),(1437,136905438937174),(1438,16711041110),(1439,136355750281302),(1440,8053997654),(1441,7651115062),(1442,19647258394225192691040270),(1443,936862532081139847),(1444,4464580488031405129753),(1445,8486322025257252348046),(1446,136352327213111),(1447,8412526041763293757582),(1448,711635265403674654),(1449,9335137998015148269772),(1450,13872496542762075086873),(1451,13208332681418425950255),(1452,16242229475),(1453,932333094467453063),(1454,139104060145781),(1455,129207784136843),(1456,129207784259693),(1457,129207784038539),(1459,96718529974000387191210001),(1460,13872496541113814548536),(1461,1139543212648317098),(1462,819690869933482001),(1463,1103505068840812700),(1464,1058448728581857422),(1465,299615645646426766220542205984),(1466,927808048926761015),(1467,76473450479742294387597524),(1468,1139544862318485724),(1469,7084261359569871495198),(1471,128657693171867),(1472,2040035),(1473,1859767),(1475,160950341060676716899353174038),(1476,19647258430258388293386262),(1477,103915594293390),(1478,96218677321870),(1479,7121280982050149761170),(1481,70730646913613844503167147),(1482,1085481323139809415),(1483,1072180897788982561040507330582),(1484,911200341589544643311241584688),(1485,1085497268072218825),(1486,2064626),(1487,1855617744771940408),(1488,1013416029702013078),(1489,1085491220020134095),(1490,1116992769119412278),(1491,1139544860908855483),(1494,8855301948225745174700),(1495,8929066404872709161106),(1496,117659959279639),(1498,3449191),(1499,68917073730262514229903520),(1501,8855301946026721869968),(1502,74962293209726508034818248),(1503,1103507267595632840),(1504,1026944424662982860),(1505,1013430876397363357),(1506,1121521666642092236),(1507,8412710712440176369806),(1508,13872496542762007986201),(1509,1932159145617358880),(1510,1058442130840731787),(1511,932356186829086879),(1512,1085491219147604166),(1513,106115020226720),(1514,614090802156015483349516943504),(1516,1139543211440201929),(1518,9150454358654328406176),(1519,1085492869623087313),(1520,1085496716705276043),(1521,1117016417008984224),(1522,5132029055486136986701179913887948),(1523,1094477526070542490),(1524,869297544030929050),(1525,123709823721632),(1526,139104060383445),(1527,136351656190009),(1529,9039899997201130422428),(1530,963886330949066886),(1531,29319845722916825407553568),(1532,12987016787981636993041),(1533,13614206086488030568480),(1534,1058448728716075162),(1535,76473561092630749182853276),(1536,12986944727638752886809),(1537,6715398548333900587023),(1538,1049444827861950624),(1539,86441553801710807428620317),(1540,16107651184),(1541,26599578134303431016529942),(1542,3579078226246335963158),(1544,1013430876196315281),(1545,16926990841650492131688462),(1546,11806479192865420607517),(1547,36574286084320138514333728),(1548,8892272009660383608988),(1549,1085497268072095913),(1552,1544788004408262688),(1553,29319698144468883111936022),(1555,1697892797673570336),(1557,134702725243050),(1559,131953878524016),(1560,114363102093451),(1561,36573843362462369485094944),(1563,8929070911222122463402),(1564,10551893412126692425745),(1565,1085481872358973600),(1566,4464548965583463874585),(1567,1544765462205054998),(1569,1396214294534086678),(1570,16926990841650492131721238),(1573,1085491219147604103),(1574,8670902062582504743057),(1575,26599578080272879938953242),(1576,12987052816778052313120),(1579,1026944424931295389),(1580,1139544312227045589),(1581,100949475365906288218857546),(1582,102816485294234),(1583,1139516820946149533),(1584,819754099772031030),(1585,96718234826095207838384153),(1586,1139540463198052540),(1587,74962293200719307437891782),(1588,1819518576525467666),(1589,10551785325185745502233),(1591,1053956675907190982),(1592,9298244509316563935374),(1593,1139544862318100653),(1594,792729753027223687),(1595,93469629595694),(1596,76473524289237686672859340),(1597,1085492319867273425),(1598,3514711),(1599,10551929453568162258970),(1600,1657439569421598768),(1601,123709354016928),(1602,846779546229530781),(1603,869297544366383261),(1604,132506990280809),(1605,1292595222710714416),(1606,15680241428789941633041),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1610,626472622282310626644432740534),(1611,102265051635847),(1612,34155069322960886986653713),(1614,1139540462862344379),(1616,1085463728873414798),(1619,72846488431846734121148561),(1620,74962403921718345767469234),(1621,1139544860908806301),(1622,106115489013809),(1623,12618009843415447429145),(1624,911200341774156197037389709401),(1625,792729753094414482),(1626,136352328237113),(1627,8412728728488221335697),(1628,849303339624973870246088081440),(1630,128106058031264),(1631,1085473625619144864),(1634,1139543212648267957),(1635,1062978719844114637),(1636,299615645461932312131952443417),(1637,1058449279075868826),(1639,1139534415279661201),(1643,9335079445721628532881),(1644,8486322025257252274310),(1645,139102986346675),(1646,1013412731167154318),(1650,12618099930801560543254),(1651,76473192009122789901680778),(1652,215421214094086426220741001247),(1653,1139516821147566234),(1654,1103515515208163498),(1656,1022419930287661190),(1659,1139534413333520541),(1660,12618036865563303231567),(1661,932333094467485841),(1662,936862535235526815),(1663,1058449279075852442),(1664,1058452027854921882),(1665,1139534415279677597),(1666,9335137998014946812064),(1670,71335294353922738880110792),(1673,1094478076094881962),(1674,123160135016604),(1675,112736502093620529255030818),(1676,1139516821147631786),(1677,10551929453568162258958),(1678,1139516820946133137),(1679,9297870667660967288857),(1680,114363102478351),(1682,72844864978737964850069660),(1684,932353985255563403),(1685,86441553801713007995387935),(1686,1094477525197996179),(1687,1540340479873966102),(1689,1058470171071824010),(1690,1013430876330262673),(1691,12483739702),(1692,1094478076094660755),(1693,138550679658550),(1694,16912924726),(1696,932341891634348177),(1698,1049465169229701254),(1699,869295894964723857),(1700,1040428282691272873),(1702,103366643761299),(1703,842260552030011537),(1704,117659959222411),(1705,1008893188419747873),(1706,968388282986668167),(1709,1103514961828012178),(1711,9335169526511208620205),(1712,98416425255046),(1713,8634008580482332352650),(1714,71946493676246668789299004826024402958),(1716,788210208669253766),(1717,968361341193633882),(1718,105559626563617),(1719,67707557569739948162424879),(1721,968376734960574611),(1722,9335151502765642449052),(1723,279794095952418218034696757270),(1724,72543814313632103021019278),(1725,19647258394225192691089440),(1726,1085473625619234989),(1727,1445686270402904102),(1728,9150454359204419666040),(1729,8486511180284925698087),(1732,1049465171377447046),(1734,129207784546474),(1735,927828394320977935),(1736,16913006656),(1737,16913268832),(1738,13825450062),(1739,16913121358),(1740,188030850195478),(1741,13577312602188029493265),(1742,16913399920),(1743,255042247670909129261354000398),(1744,12617969311018801094687),(1745,255035295166715121084143968278),(1746,16913317990),(1747,9335169527061300076717),(1749,26296202859679909463449614),(1750,16912728094),(1752,7600923336362504347663),(1753,1089970077414260850),(1754,8412584591307564245127),(1755,73147133340642768407642226),(1756,68915892971992665942253714),(1757,837768498281513018),(1758,788217906391597191),(1759,8412526042313250930856),(1760,846779545692659851),(1761,846779546095444138),(1763,810742502202261534),(1764,76473413397078220452782240),(1765,864790096045736000),(1766,58035339234529919429312576),(1767,1134987379708313691),(1768,36574286124867380446691360),(1769,69520872336584250657857686),(1770,1013397337870090382),(1771,15235178663),(1772,8486466157489234174016),(1773,1094480267869478976),(1774,8670996648620509708426),(1775,102816753819818),(1778,76473487157030168680571050),(1779,121510397894802),(1780,1139539913509134509),(1781,1139539913509036205),(1782,842269349196808334),(1783,1139547611231781052),(1784,8264857502583775559738),(1785,136345952141401),(1786,8892375604000980631728),(1788,36574175471427282584936465),(1789,1008908581582118970),(1790,29319845682389375690997777),(1791,1139543212648366256),(1792,69520060742900351029821599),(1793,968361891486474387),(1795,1085463728806281351),(1797,9335151511563211866284),(1798,626471413208682846405227020459),(1799,1139514620849135674),(1801,9150454358654328373421),(1802,8670987641421523443850),(1803,1058470170803527855),(1805,1053969871657287846),(1807,1135030814645682332),(1809,837701420219359255),(1811,36574175493945280184918033),(1812,96768768532615),(1813,8892141388779454971934),(1814,9335115476167445512380),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,8855473083357954695207),(1819,9335174003719671251113),(1820,1139516821147680944),(1821,16241639454),(1822,15704768542),(1823,12483543070),(1824,1139547610761617589),(1826,8892357587952868196564),(1827,1139544860908757149),(1829,139100838273117),(1831,1116994968142667834),(1832,1914087023150120998),(1833,1089994262777110615),(1834,8892344068353730928655),(1835,2064408),(1836,128104850071694),(1837,1053956125748215946),(1840,111230510447942460804562992),(1841,8892199938323725557814),(1842,8855364996965891448886),(1843,7121262966551994310710),(1844,819741997224173585),(1845,8412728725739174199456),(1846,7600878300365559554063),(1847,29319845686888028388589597),(1848,837769590141607959),(1849,58337386136415646721384502),(1850,1139516820879220912),(1851,1053939631262097546),(1852,114912791191690),(1853,16175112368),(1854,9298194954321929101383),(1855,138554170409056),(1858,7084252339176946802713),(1860,9298276032309361516649),(1861,76473450479738993033724076),(1863,1085481323139948679),(1865,8265069165717538734161),(1867,123155906691105),(1870,8412584591307564245134),(1871,1116991675178483832),(1872,1013416031648415903),(1873,1058449279075877039),(1874,7600770212331275804806),(1875,136355146342520),(1876,103366643605651),(1877,8633923006042299809964),(1878,111230326070529735120338992),(1879,9335137998014611202235),(1880,1139543211641364653),(1881,711635267551420446),(1882,9335169527061702738093),(1883,124806650757288),(1884,8412557571359201657000),(1886,7490224873471770607772),(1887,1117010367546597430),(1889,13872496542763753201720),(1890,123615100178952994481725446),(1892,8670811983992216232071),(1894,68915893003520062491336849),(1896,9335169527061367193780),(1898,1053959968669909081),(1899,9298240006267967250602),(1900,138554169868318),(1901,13208413754460270772262),(1902,1085495068646301872),(1903,8671010152272834715817),(1904,8486430102296889712670),(1905,8375664084311025746090),(1906,1139513522210095258),(1908,6641602578040792817697),(1909,8265069192108837552161),(1910,1026919682631098536),(1911,8486430115490425069607),(1912,1067478468093370536),(1913,1035894441594265655),(1914,7895918111459421577231),(1915,9150620988537844391975),(1916,1085495067438088337),(1917,12322780866295170981919),(1918,11437373169657520111647),(1919,869298093987979409),(1921,11806425149670160719904),(1922,123158188507169),(1923,26296534901072137126412313),(1925,15033172027),(1926,138553499009120),(1927,2398328957001978265617),(1928,1035914782559445025),(1929,869298093920878737),(1930,279794095952431733781381193750),(1932,1139539363686260893),(1933,14362820694),(1934,792729753027199111),(1936,10551893412126692392977),(1940,788217906391629969),(1943,932347937874485393),(1945,1013413282802032797),(1949,932341891634380939),(1951,87421711687819),(1952,106115422740637),(1953,8744815151213861757070),(1956,1085496716705767594),(1957,1013428677307007121),(1958,8412728726285708402833),(1960,13577312602188029632529),(1964,1396207697397170198),(1965,96768768655375),(1966,10588940058399664103456),(1967,11437733493362508881970),(1969,869298093920854161),(1971,9335137998015349260457),(1972,5131915129334377353029298560565280),(1973,7674777879852872949902),(1974,8597218666330316988586),(1975,106689880549023540245159958),(1978,13577312604388260708369),(1979,1139547611231649980),(1980,299615645461932311582263738393),(1983,122406174417886809864421391),(1984,1139544311153205436),(1986,1139543212648169648),(1987,1085491220019667089),(1988,1013430876330533009),(1990,14508844018487257410486286),(1991,139104060121269),(1993,5030634340139770394386162236645518),(1995,9187505493132220924064),(1996,9335079445721964486801),(1999,2064618),(2000,1982589),(2001,1135043453593067613),(2002,8486213928416270622745),(2003,14206428078128464511811598),(2004,932341891634348167),(2005,106114751733806),(2006,96768164479022),(2007,9298194954326089850951),(2008,11806208971389213605905),(2009,26296202859679909463449626),(2010,932341341543014539),(2011,76473450479738993235148974),(2012,108202661326189092844003375),(2013,842268248410013742),(2014,932341341542989959),(2015,1116958680500396061),(2017,26296534923593984359268377),(2019,842269349196734606),(2020,279800745413397015364444094489),(2021,450657930079738895810215215118),(2023,68915413320611903885770907),(2024,86871888846983),(2025,15033909344),(2027,289712426013869455805281026054),(2028,74054860457265503704383520),(2029,9335137998013738590353),(2032,9150404794861318774800),(2033,792356585258722879859044245536),(2034,927784408554151967),(2035,9335151508814030446797),(2036,279807093454708262015361998880),(2037,1134986277444886544),(2038,711654513434574991),(2039,279803768724178326555694850080),(2041,16108044400),(2042,68915671611059932532818076),(2043,1916995),(2044,4316911943906366947368),(2045,1135009372759752872),(2046,963870381855465495),(2047,37783396393906147640672288),(2051,7637740263871517638790),(2052,6863008500583537827867),(2053,16644522104),(2054,138554573144176),(2055,113643491624268673533354039),(2056,15704965174),(2057,13208332681419566997542),(2060,74960116241692341310070841),(2061,13825949774),(2062,5756041752418271895585),(2063,93698687838172068329078806),(2064,864777996384026657),(2065,864776896872423488),(2066,299615645646426766219938103321),(2067,1026919682966642856),(2068,1049464069583937707),(2070,34155991687204313848086545),(2071,58337533795946528882434106),(2072,1139535513248047272),(2073,9335137993614752719025),(2075,9335151511563211907253),(2076,16643981419),(2077,16644915320),(2078,15705358438),(2079,138555109621880),(2080,1080963428250927248),(2082,1876093),(2083,869297544030847121),(2084,1139543209829400749),(2085,626471110977435130874136502479),(2086,16926990787607296603275286),(2087,1523736),(2088,1982650),(2090,1982488),(2091,98967590600794),(2092,15436562534),(2093,1916952),(2095,1135009369000501275),(2096,8855473044873370263623),(2097,1117005963795832910),(2098,106394327265865868990152736),(2100,702640713217318928),(2102,102266662387880),(2103,1116994968679555130),(2104,16241918016),(2105,869298093786652817),(2106,103371643597287042329468950),(2107,12483428368),(2108,1139516820207952017),(2109,10551749296938616537105),(2110,15704498200),(2111,9150593984536695742522),(2112,927820694115704847),(2113,1080949679992872993),(2114,846779545692659869),(2116,138555110080632),(2117,76473524262212790373720271),(2119,16912957464),(2120,8855504605810728960144),(2121,837701418608730139),(2122,111225640025575111036100625),(2123,34155991763778151293124625),(2125,1116971878398484496),(2126,8892357570357997478059),(2127,133052987965608),(2128,1116958684795871261),(2129,1035945570160394329),(2130,8670811988390934077609),(2131,12987016787981636984849),(2132,299615645461891771488432029721),(2133,123158188392481),(2134,74960522092585459152912544),(2135,15705047104),(2136,463043377573595008880301309966),(2137,1139513520800653469),(2139,16242032718),(2140,1089937637928083513),(2141,12886425664),(2142,1058460275534078091),(2143,8670811988390866796691),(2145,102264380407942),(2147,1917111),(2148,8486367051903113371681),(2149,927808049665204302),(2150,7896026206101379858571),(2152,869291496448516256),(2153,1013430876934512799),(2154,69520134529876093897367686),(2159,38219483530618670629929661365341126678),(2160,1134975279509528599),(2162,1053928081825734689),(2164,85767947296801),(2165,711654509071835169),(2166,10551947467966604615705),(2169,1932092624492609558),(2170,1008911880251195425),(2171,1085466478122246234),(2172,72846045642424522569400353),(2173,74962293182703810289180872),(2174,8892393599154747941024),(2175,648554082684100624),(2177,1080977166776877137),(2178,1139543212648112304),(2179,1917157),(2180,8855364983771751915550),(2181,614047579331280522230739714070),(2182,11806425149670160793647),(2183,15705309280),(2184,886434587192676242981432901662),(2185,128658296324187),(2186,16308289626),(2187,11807033199941621514272),(2188,8486322008206566809616),(2189,73450656103665879947215002),(2190,6899875013319594303622),(2191,73450877460084016599351430),(2192,86441110935733452277014553),(2193,842269349062525062),(2194,96720965439677298989531168),(2195,72544035498842526474166311),(2196,1013428676904345745),(2197,2292130182306663800595177550299156),(2198,9150593953745940783137),(2199,614054833771673482630363807776),(2200,2454367173192523396179511424000022),(2201,76473708761182573486997692),(2204,217903743965704388027491803161),(2205,4340945741489597362302450498011150),(2206,4665484102188652763256395961466894),(2207,255039526444008785631066185750),(2209,75264044855604722401665196),(2210,450637377197080283050817036302),(2211,71032730677460326759514268),(2213,2515288693821484652492157908172844),(2216,8892344074954157195424),(2217,1089994269488201817),(2219,12322785372643577421855),(2220,12986944727088460570656),(2222,14508844018487257410486289),(2223,27586980878749665626076606430770404511516331360285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e82881511739 0x2d9c1b1909522bd 0x1e743b08b0907aa 0x215c2af810f0f46) (w 0x127c51e8a0100ce 0x266c457880b038e 0x9b41e0815190fa 0x26e44df810704aa)) (q (w 0x41441868cc511a2 0x26244bc8975173a 0x15c08c84b7008a 0xf044c4410790fa) (w 0x10aa0bec057008a 0xe7c1d185890dce 0x28046bd8a6908b6 0x23cc51282150e76))) (q (q (w 0x26ac2af8679167a 0x314033867510ae 0x266c49e88af173a 0x12dc022898912f2) (w 0x162a0d2c0570232 0x2c24534862d2296 0x1bac3ae875f0bb6 0x127c0fa835f1456)) (q (w 0x5f44058151038e 0x2e747d081a5137e 0x26244bc893d0bea 0x15c08c84b7008a) (w 0x8c4136825510fa 0x414413281071dda 0x39ba0a8c99d12ea 0xeec42b81a58abe)))) (q (q (q (w 0x225c36984890732 0x3bb40a889b90c26 0x25d45ce905104ca 0x1144c48979133a) (w 0x41c02b8119096e 0x215c24481a482a3 0x36cc1cc83bb112e 0x414430987c10da6)) (q (w 0x26244bc8975173a 0x15c08c84b7008a 0x7e67308b9c834b 0x127c405867902f9) (w 0xf541cc89cb03f2 0x1e8c3ce87611612 0x46425b80451312 0x544828887d00ae))) (q (q (w 0x7e608381a51372 0x157c59e8e530b11 0x42f40be806710ae 0x124c24f90b71016) (w 0x25e44ba8b9d0912 0x26e443e80451312 0x41e0fc8107034a 0x162a0bec3bb2109)) (q (w 0x157c0df81f9020e 0x21f40a8817d10ae 0x26244bc8b9d20a2 0x18b44dc4107808a) (w 0x18245f0860f02a3 0xe4c6a68ebd02be 0x5420fcc97520a2 0x7e20a8c60f0c26))))) (q (q (q (q (w 0x1d8458483d50732 0x1f43d1879d1016 0x5fc25b8a770b16 0x4642af82e102c6) (w 0x41c0d9897900ae 0x2cb20fcc0451312 0x21c22c84e901be 0x61c0b581690106)) (q (w 0x108c4eb870d14ce 0xf545fb87570eb2 0x37e0a1855f0366 0x35347e88c310ee1) (w 0x122406f83990726 0x58c2af82e103f2 0x266c49e88af20a2 0x15c08c84b712f2))) (q (q (w 0x262408381b302fe 0x105c4b340df808a 0x155403a8507090a 0x275c3c88189030e) (w 0x454a0b4c9fd087e 0x5ae03a8485082e 0xea439c8235053d 0x29440c482770e26)) (q (w 0x1d5c1eb831702d6 0x41441bd8fa102d2 0xb8425b899b115e 0x1144c489790366) (w 0x61c2c0883282d3 0x5a42c487a3143e 0xe4c6a6813b0ee2 0x25e40d990510776)))) (q (q (q (w 0x215c44280451312 0x15c08c8489173a 0x2e720b4c0df020e 0x1b4c0a8c97502a2) (w 0x5a42c5879d1612 0x6cc02b8119096e 0xeec0228989020e 0x41445ce80df10ae)) (q (w 0x163409a883282d3 0x3da450f8a69030e 0x5444dc87c90f8e 0x12dc4ba86d30c26) (w 0x41c0d980570232 0x215c1dd80451312 0x4d68288b9d01be 0x38404180870db1))) (q (q (w 0x1d6c4eb87050312 0x415408684090eae 0x184c4dc849d1592 0x24f445789750da6) (w 0x6cc02b81191336 0xeec0228989020e 0x160c086d051173a 0x15342ad8559026a)) (q (w 0x215c022898912f2 0x394c59d413581be 0x184c0b5c9b90816 0x274c534858b0da6) (w 0xf545fb87570ebe 0x215c1dd813502d2 0x17d45ce905101be 0x15c08c84b712ea)))))) (q (q (q (q (q (w 0x1144c481070366 0x854594883281bf 0x19e447984bd1356 0x41c02b89b90232) (w 0x178a09ac0451312 0x259c3b08d55043a 0x102c29086b90f66 0xf3c2fa8135137e)) (q (w 0x127c40584890232 0x26e424990b712ea 0x262408381b300ae 0x1d47a14135808a) (w 0x1e8c1cc8d650da6 0x5a60d9858917ee 0x15642af810d10ad 0x42dc09a81690a9a))) (q (q (w 0x2e744dc84990926 0x266c49e88af12ea 0x15c08c84b712f2 0x37c0228989020e) (w 0x33140d240df8912 0xf5a086c975173a 0x43406f4135a172 0x157c34e86d281bf)) (q (w 0x1e8c3e4858b02a2 0x12dc4bc8b9d20a2 0x41c0d980570232 0x37e06f80451312) (w 0x1d84083c4091065 0x46408689b901be 0x1dc295405780ae 0x41544058189030e)))) (q (q (q (w 0x215c0e581d51c76 0x16342a6855b0abe 0x5443e38a690b16 0x26744cd893d115e) (w 0x3274022898912f2 0xec45d3886d033e 0x25d402b90710f82 0x2d0a03bd051173a)) (q (w 0x38ec82a871721da 0x202c0ea81cf10ae 0x26244bc8077093e 0x67c75789b9008a) (w 0x1f041d88ba710da 0x2e744ba805720e2 0x19dc2054077a0a2 0x157c38b858912ce))) (q (q (w 0x73c42b8e3b20aa 0x18b424f880b03aa 0x275c5da8b090f32 0x17d403b87110e26) (w 0x183c022898912f2 0x67c75789b9193a 0x1f041d88ba710da 0x2e744ba805720e2)) (q (w 0x7544054077a0a2 0x28242af849f10ae 0x38dc4df85311ba2 0xd2c19690551b66) (w 0x67c03b82b107c2 0x1f044dc865910da 0x41c41d88eaf174e 0x25d45ce905100ae))))) (q (q (q (q (w 0x15e022898912f2 0x4c0a186f711e5 0x38ec08c905510ae 0x3bfc751834b03aa) (w 0x41441d883e107ca 0x202c02b855712f2 0x12247c289b9093e 0x25d40228989173a)) (q (w 0x12dc62688d480ef 0x202c85b807720e2 0x3e144dc849f0926 0x25d45ce90510912) (w 0x37e15880451312 0x36cc3038d4916b1 0x3a8c1da83b90d96 0x1c5c71d410d84d2))) (q (q (w 0x281c4058eff1646 0x26fc6ff89b90576 0x37c4bc8e3704a2 0x1144c490550696) (w 0x12dc83883b107c2 0x25d402b810d0232 0x5a682882b1173a 0x202c8768eff10f9)) (q (w 0x26e40b782bb10ae 0xf941f085dd164e 0x36ca0d2c2b10762 0x99482a81a502d2) (w 0xf8400988f3186e 0x46425b90710762 0x162c3d18a1f021a 0x2e7482882b101be)))) (q (q (q (w 0x1144c4897912ea 0x54206fc0570aae 0x3b440a8c79d1612 0x414403b8e370b16) (w 0x155c0228989173a 0x5a610080df00ae 0x1144c481510b15 0x54606f80570aae)) (q (w 0x27471d840f0661 0x127c405848300ea 0x3fa485b81510912 0x183c30986011372) (w 0x25e44ba8b9d20a2 0x15c2ab80451312 0x69612a811901be 0x38b42308d2114a1))) (q (q (w 0x215c68a857d0286 0x25d482882e1081e 0x1144c48979133a 0x95408c80df0aae) (w 0x15c5ce86cf09fa 0x34545c08d0c83ab 0x26744ba8b9d00ce 0x19e02b80451312)) (q (w 0x41543d183550e49 0x26e47f48fef1c62 0x18145ac82c10b72 0x21f403390b7156e) (w 0x26244cd88af03aa 0x46406f8557008a 0x3b444ba826d04aa 0x1b3c27e820120a2))))))) (q (q (q (q (q (q (w 0x19e02b8b9d034a 0x15c086816920e2 0x5a64ba9051173a 0x26245ce90b91ed1) (w 0x7e64df80df008a 0x202c0ea83c110f9 0x1144c481f9093e 0x441471641d5834a)) (q (w 0x39040ea89b91f0a 0x2e7402b810d034a 0x414413281691dda 0x3e3a0d2c99d12ea) (w 0x41c41f0807702a2 0x2e740b48eed034a 0x25d48288265133a 0x12247c2816a80ef))) (q (q (w 0x1d7c4e98a690b16 0x41c41ea8bf70eae 0x17d403b83990762 0x37c2ab80451312) (w 0x41445ce897500ae 0x5a65c0860680ef 0x12247c289b90816 0x1d7c4e98a690b16)) (q (w 0x1b2c1ea8bf70eae 0x25d42fa8b9d0732 0x15c2ab80451312 0x272a0b5c07701be) (w 0x75682881a58cf2 0x274c534840b0b11 0x41c0fcc7570ebe 0x12247c289b903aa)))) (q (q (q (w 0x155c02289890bea 0x25d402b810d0232 0x5ac03b9051173a 0xa0411e83a8843b) (w 0x44144dc862d0c5e 0x15f4200831702c6 0x118427e83d507ae 0x182436787611612)) (q (w 0x162c0a887a30f3a 0x2e747d0816b043a 0x22bc828837b12ea 0x1144c4899d1336) (w 0x1dc06f80570aae 0x1dc0a8804082d7 0x12aa10ed051173a 0x462115c2050402))) (q (q (w 0x414402b810d020e 0x1a8a083c975173a 0x183c31585d3186e 0x29a43358e410a6e) (w 0x1d743af81f91612 0x25d42fa821d020e 0x15c2ab80451312 0x5ac11583b501be)) (q (w 0x41e8288b9d00ee 0x8767c291050c69 0x5ac1da81071372 0x26744ba8b9d20a2) (w 0xf840098c36820f 0x1dc08390710762 0x2e74828810d0232 0x15c022898912ea))))) (q (q (q (q (w 0x32475e848280ef 0x124c40590b7039e 0x5bc4dc8489093e 0x1041f1861302a2) (w 0x26244ba89cb186e 0xec403b8057008a 0x41448388b9d19d6 0x2c146db88d4820f)) (q (w 0x26246a681070026 0x41c41d88077008a 0x26aa083cb9d20a2 0x3b443778a250cea) (w 0x127c08781510f46 0x3bb44dc82dd1016 0x15c2ab899d1092 0x2e741d8807701be))) (q (q (w 0x4c479826504aa 0x25d408382690232 0x41c4022898920a2 0xd6c2988dd0821b) (w 0x5ae32c89bf20aa 0x15c2ab83ff1c82 0x46400988f3173a 0x41444ba810704d2)) (q (w 0x43483880451312 0x4442078e3a8457 0x42dc2418075013a 0x18040a884890926) (w 0x2e7431382e90456 0x37c02b80451312 0x464132907100ee 0x41444ba810704d2)))) (q (q (q (w 0xffa086c10d0402 0x26e4309825902d6 0x46400988f3021a 0x4144838810704d2) (w 0x1144c48975173a 0xaf2083c0570aae 0x19ac3c789bf2172 0xb94776865909fa)) (q (w 0x15c4ce80670d9e 0x184c08383cf00ee 0x225a086c975173a 0xf54776875f1796) (w 0x41440868399076a 0x155c0228989133a 0x25d408380df00ae 0x2b4438f410d973a))) (q (q (w 0x19d416089bf0732 0x2dac5ac80411d6e 0x1144c49051021a 0x41c06f80570aae) (w 0x4365ce89750c26 0x202c3dc843f1bf9 0xb6c75a885f0a66 0x2e74828810d0772)) (q (w 0x1144c4899d12ea 0xf3c03b80570aae 0x5a2086c119020e 0x41441328da70c36) (w 0x752088c975173a 0x44417380670256 0x41c03b83cf021a 0x2fdc28c86a280cf)))))) (q (q (q (q (q (w 0x19c1cc83bb17e6 0x1144c48b9d20a2 0x2eb406f80570aae 0x43408882e7049a) (w 0x19e03b8107079e 0x4463af81f90dd9 0x19c4df8135826a 0x25d42fa810d1372)) (q (w 0x15c2ab80451312 0x4d2033c10701be 0x155c02289890bea 0x26fc08380df00ae) (w 0x104768410d92ea 0x2e7408689b90c26 0x41444ba806704d2 0x44416789b8821b))) (q (q (w 0xe641da83d51b66 0x2e748288da7021a 0x1144c489750bea 0x1dc06f80570aae) (w 0x3daa086c067020e 0xb34088ca210956 0x42dc405809f1f8e 0x1dc5ce8e31021e)) (q (w 0x41444ba806704d2 0x1d7c534858b0912 0x262408380df07aa 0x4d602b8557008a) (w 0x26e4036861300a5 0x29a42c58489026a 0x2e7482883d50ebe 0x155c022898912ea)))) (q (q (q (w 0x19c08380df00ae 0x10484f4053821a 0x2e7430982cf0592 0x1b6828897504d2) (w 0x2d6455b807b0ee1 0x9a43038ad90f7a 0xb3457e811081bf 0x127c249880b216e)) (q (w 0x37c30d81510912 0x332c6a6806d1372 0xa5c13480530732 0x25d45ce905100ce) (w 0x1dc02b80451312 0x5f44254045818a 0x14e0d781bb10de 0x352402bcb591c29))) (q (q (w 0x9a4166809f0122 0x118c23a406788d2 0xee484f406d892e 0x1de5ce9051076a) (w 0x37fc3ff82c312ed 0x1dc123907100ce 0xac475182a90762 0x9a402286af173a)) (q (w 0x1132062d05112ea 0x18345b1886f015a 0x23945ac85431b1a 0xaa48528d49041a) (w 0x415413480450d5e 0x41444ba8469018a 0x1d5c571806c81bf 0x2392036c75d1612))))) (q (q (q (q (w 0x624265813b217e 0x2940558e3b113a 0x31414b90b71516 0x1ffc0e0846900ea) (w 0x1abc828897500ce 0x1b44eb9055008a 0x11a403a80c50eae 0x41444ba80670ffe)) (q (w 0x1abc06f82cf12ee 0x6944bd406d808a 0xf541eb839906ca 0x19c3ff81c100da) (w 0x9a402286af0402 0x31482a905112ea 0x2d6434188e480cf 0x38ec3228e150996))) (q (q (w 0x22740538ec90156 0x415403a82a500b2 0x1143578ea3018a 0x19c03b8d4d1996) (w 0x1b6828897504d2 0x3ae41138b591bd5 0x212c0db83d681bf 0x21bc549817d0eae)) (q (w 0x23941aa85430672 0x1b4510820d01be 0x19c03b838f05e2 0x1143578971173a) (w 0x4154828897504d2 0x1a8c6f94067818a 0x34542f7883d09ee 0x74c114896d1aea)))) (q (q (q (w 0x67c4bb83b115a6 0x375c8a3406d82de 0xb443ff82cb00da 0x336c0b78c2b1bbe) (w 0x183c1698dc919d6 0x25c46a68db90082 0x9a41d88ea31a32 0x1640fe815e80db)) (q (w 0x336c0b7806d055e 0x35341698db91b92 0xec46758d191d46 0x9a4062806720e2) (w 0x25c44ba8b9d20a2 0x3fb2033c0450d5e 0x1a144ac406d81f6 0x44c08a88e5018b))) (q (q (w 0xc2a06fc1a11f1a 0xe9400986132082 0x1abc06f9054820f 0x1d40338119008a) (w 0x212c0368ceb04aa 0x2e7482880450d5e 0x4c47240df9c76 0x7647c6896d0226)) (q (w 0xc8c2cf410d833e 0x95482a810d07c6 0x11435789710212 0x41441d880670232) (w 0x8b461b4109973a 0x4365ce90510762 0x5bc4b6821b0da1 0xe3408683e303b2)))))))) (q (q (q (q (q (q (q (w 0x38ec06f810901f6 0x19c08c80450d5e 0x2e7482883b100ea 0x43c725862c81bf) (w 0xbfc84e8977093e 0x280453487bf020e 0x25b412a829d0e76 0x6440e987ff19d6)) (q (w 0x38e41f1819f039e 0x114357897112ea 0xec403a80670232 0x25da084cb9d20a2) (w 0x3b446ff860f1c4e 0x427c1b9825112f6 0x1ffc82a8d0112da 0x73c0c883df03a6))) (q (q (w 0xec402286af12ea 0x432088cb9d20a2 0x42419181110b3e 0x114357897101be) (w 0x37e5ce90510762 0x427c4bb82511bfd 0x6443ff8d010576 0x11435789751dfe)) (q (w 0xf841f280670232 0x41445ce83b10562 0x41541b691448213 0xd2c02286af213e) (w 0x1f040b7806c8223 0x42471d81111a02 0xf941f0819f0646 0x25d417880df0562)))) (q (q (q (w 0x2e7482883b100ea 0x426340897281bf 0x2f2409ac21512b2 0xdcc32388e512f6) (w 0x25c4776811106da 0x19c08c80450d5e 0x414413290550696 0x76c4b6415192ea)) (q (w 0xaec32387ff166a 0x23944bb897b0f06 0x54473a85dd06e2 0x1c4c4f987390542) (w 0xf7c52881890e22 0x46402286af033e 0xe4409d825500ce 0x99482a834b0762))) (q (q (w 0x25d48288b9d1a32 0x25b453c884a82a3 0xba40d681a10186 0x9242ee832b14a2) (w 0x5441f2859f0562 0x46402286af12e2 0x4ec12a807500ce 0x99482a83b10722)) (q (w 0x25d48288b9d1a32 0x9242ee82e88187 0x2ccc1f2859f0176 0x25c4061886f0322) (w 0xe4403380450d5e 0x2e7468c82650762 0x38ea061c97520a2 0xac40cf819114a2))))) (q (q (q (q (w 0x4ec0618e3907c6 0x46468c839104aa 0x41441d8807500ce 0x427a061c0df173a) (w 0x25d4828807719fe 0x5a60d5878281bf 0x3ff20b5ce3b20aa 0x304c084c2150212)) (q (w 0x5aa0d2c8e5151e 0x2394061907100ea 0x65a0b5c0450d5e 0x19d41ba41bb833e) (w 0x6ec547821512e6 0x30c83888e500ea 0x37fc4bb816b0232 0x3ec06f824904a2))) (q (q (w 0x1abc4ba8b9d00ce 0xc8c18580f7008a 0x1b4a06fc2f10696 0x37fc4bb416b956e) (w 0x37e1a180de83ab 0x184c4bb85d5144d 0x25cc4bd8ed10c1e 0x9541c386830cf2)) (q (w 0x25da0fcc2fd00ea 0x25ec4ac89730826 0x19e4342868316d6 0x41540d581fd9706) (w 0x30c83881f91c76 0x11435780670232 0x86e8288b9d12ea 0xf544bb8c8d0eb9)))) (q (q (q (w 0x14c15b860f0c26 0xe4c3ff86090732 0x2a34569808f00ba 0x25d45ce9051113a) (w 0x19c08c80450d5e 0x3772113c0c320e2 0x86c11380070152 0x2e74828830303f2)) (q (w 0x114357897112ea 0x30c83880670232 0x3c5408d895883f3 0x25dc699905506ce) (w 0x2ccc30980a900a6 0xe4c020805915a6 0x2e7482887d10616 0x41c4033811912ea))) (q (q (w 0x7e447282f10186 0x94a029c0450d5e 0x3245ac8dd70b8a 0x2ce0598d33018e) (w 0x2564063cfc320a9 0x2b8410a89730d02 0x2cc04e87ff056e 0x65c0dd839900ee)) (q (w 0x3407d80f71a9a 0x25d482880530012 0x41c403a80670232 0x239406f82f10186) (w 0x14e02286af03f2 0x69452f833515c1 0x25da059c8e50572 0x1dc87580b31fb6)))))) (q (q (q (q (q (w 0x2bc05c83990776 0x4144004800d1a9a 0x1143578975173a 0x41c403a80670232) (w 0x38ec0fc82f10186 0x132c82a40af80a6 0x25dc81082b90167 0x1b42bb861312da)) (q (w 0xc2c1c98cdb0082 0x14c71d80af0fa2 0x4644ba8b9d20a2 0x30c838807500ce) (w 0x11435781f911ca 0x1b60d5905480a7 0x4154057c35502d1 0x12c03540b99c76))) (q (q (w 0x2fc7d8862d08ba 0x280437e87570f7e 0xa7424b8a750e76 0x271c85b81bb168a) (w 0x2a401689770ffe 0x356c0f68ae7012a 0x226c4b785f5173a 0x41c403a80670232)) (q (w 0x1abc0fc88e50186 0x25d41368255008a 0x4144029838d070e 0x1ae63190548097) (w 0xae414e8a010eae 0x239483880750232 0x3dc0dd825503f2 0x4144029838d0096)))) (q (q (q (w 0x11435780670186 0x3b441a88318812b 0x184c160889715ce 0xbfc008809512ee) (w 0x1abc4b88b9d0096 0xe1c4ba8265008a 0x239405c905100a6 0x11435782f103f2)) (q (w 0x46061907100ea 0x38ec061806d20e1 0x4ec12a8a508097 0x4144029d0b1071e) (w 0xae471d801100ea 0x19c08c80c320e2 0x4ec85840958096 0x3c0c3ab89d70312))) (q (q (w 0xae402580950732 0x1d4033811920a2 0x38ec00880c320e2 0x2e602e847c812b) (w 0x2d645a282b11ecd 0x2e4304860504aa 0x4641cc8077112e 0x30c838807500ce)) (q (w 0x3265ce89750c26 0x2d63c784a30169 0x2d47c282b100a5 0x3243698ae709fa) (w 0x19c08c897120a2 0x44061907100ea 0x2544bb86131c76 0x2e744ba80450d5e))))) (q (q (q (q (w 0xd24472404b8096 0x25b467b884a812b 0x321205acd6d036e 0xd5404a40df8776) (w 0x28043ab83d70696 0x95401782b7053a 0xe3c5698b33032a 0x18b204ac0750722)) (q (w 0x42dc24b84750bf6 0xe2c5718b090152 0x1d5c3ae8ad31666 0x25dc15c8f032162) (w 0x2d404a83990192 0x41c4008804b20aa 0x2e7482880750186 0x46402286af12ea))) (q (q (w 0x9e4399401180ce 0x11d405f805508a6 0x30e44b89768097 0x17d40258489092e) (w 0x239433c8eac8097 0x25cc30382150c1e 0x32644b841916b2 0x13ac1ae82f50641)) (q (w 0x1cbc3a380050e36 0x9e4034816504ba 0x30405f803d0092 0x12c85b80c90912) (w 0x1c3458486fb00ca 0x1d643ad875d15c6 0x2b841ea8b450eae 0x25d42fa837b056e)))) (q (q (q (w 0x46444d893312de 0xeec425839900ce 0xe2c09d80770462 0x415405a8ad3002a) (w 0x11435783b120e2 0x16b2002d051173a 0x16342c5827b0a5e 0x13744bb896d0c5a)) (q (w 0x122425284b1095e 0x17d47d090b70192 0x464499897112ea 0xe2c569807700ce) (w 0x1d7c534875d1612 0x415405a839907aa 0xec483880450d5e 0x25da00acb9d20a2))) (q (q (w 0x182430786130c5a 0x25d45ce8475087e 0xa3a01ec0450d5e 0x364069859908da) (w 0x25dc249896d03a2 0x5401e8489112e 0x1d5c3ae8ae31612 0x25d457083d5168a)) (q (w 0xe6400880670232 0x415405a838b0776 0x10c5ce83b120e2 0x2b4c03b80050ffe) (w 0x1682880450d5e 0xae44bb869716d5 0x16344b640158562 0x19d434084ad141e))))))) (q (q (q (q (q (q (w 0x18245ac84891cf2 0x2e743098b6b112e 0xf602286af12ea 0x25645e486471f85) (w 0x1a044bd88e5196a 0x27cc35786751706 0x46400a83d50eb6 0x2d41cc897500ce)) (q (w 0x2e741d8907120aa 0x11435780770716 0x2f8c1474049a0a2 0x9fc34080d901a6) (w 0x124c021896d03a2 0x122420c90b72102 0x46402286af12e2 0x2e741dd801100ce))) (q (q (w 0x2d82021c07720a2 0x2b4c021862d0092 0x25dc3ae8b09000a 0xf543af8a69007a) (w 0x25d40338119002a 0x41c482a80b50732 0x1dc1c58b9d0762 0x1602286af20a2)) (q (w 0x1d745848b610c59 0x1d7c534803d12ee 0x19c08c801507aa 0x415405a839912ea) (w 0xe2c5ce83b120e2 0x145ac905100ee 0x25d2021c0450d5e 0x3c1c4ac40498c0e)))) (q (q (q (w 0x32433c841711ca 0x3ab4306844d090a 0x1224024860f0c32 0x145ac89730086) (w 0x1d7c5848a69007a 0x415405a83d50eba 0x5456983990022 0x41441d890710716)) (q (w 0x1abc033811900ee 0x165ce8975008a 0xf6244849f0185 0x2f24021c67512f5) (w 0xd5410a864712e6 0x48c4ac88e51f86 0x35ec357819d1ad6 0xf543ad89f304aa))) (q (q (w 0x1a1a025c2b90093 0xac47b38dff0bd2 0x6740248d6b0246 0x415405a804b12ee) (w 0x25d40b88005072e 0x19c08c80450d5e 0x41c403b83990022 0x165ce90510762)) (q (w 0x41d4293867912f5 0x444ba844b216e 0x12602286af12b2 0xd942938ce51791) (w 0x2564024867512f6 0x1f440938a47113a 0x440ce810b01ee 0x27cc3ab8aa70712))))) (q (q (q (q (w 0x415405a83d50eb6 0x141c380150732 0x1abc033811900ee 0xec48388975008a) (w 0x3702002cb9d20a2 0x12a473c401584da 0x184c89986051926 0xd9429390a912ee)) (q (w 0x25644bd9071036e 0x1a1433c80251096 0x4645ce8eb901be 0x25cc5ac905500ce) (w 0x99400280150d06 0x1abc4b8905112ea 0x88c5694049808a 0x672025c3910692))) (q (q (w 0x48c024804b071a 0x5400880450d5e 0x1268288975000a 0x183c0cf902520e1) (w 0x66c012897b12ee 0x25cc33c8b6b0c0e 0x19c08c868316b2 0x227409390550022)) (q (w 0x1abc5ce80491a9a 0x25d40028015008a 0x35fc6314025a0a2 0x1261e780b506aa) (w 0x38e41f181cf05d1 0x12408d81348097 0x12c83880b51e2a 0x8041028ae712ee)))) (q (q (q (w 0x35344e582f11ab6 0x4644ba8b9d071e 0x4154002905100ce 0x114357802511ca) (w 0x19608383908093 0x1a67578fd915cd 0x410441e860f1da1 0xac43ff806912ee)) (q (w 0x296471c81cf12da 0x19c4ba8b9d20a2 0xd6c0cf80050022 0x94472905512f6) (w 0x2c2a034c0450d5e 0x2b9a05fc6470c92 0xcec4bb8a93173e 0x1a483880bf1e2a))) (q (q (w 0xd6c4ac811b0a4e 0x19d40cf897b0d02 0x4644ba8b9d0336 0x4154002801100ce) (w 0x114357802511ca 0x318c39a86f480d3 0x2adc7478d0c8183 0x1b4c573860509fa)) (q (w 0x3272061c0150c26 0x41c452c83ff16de 0x6740cf81550182 0x25d45ce8b5b0892) (w 0x414400880670232 0x1abc01288e520aa 0x5ac0248255008a 0x25d40028015173a)))))) (q (q (q (q (q (w 0x19c08c821520a2 0x114357802511ca 0x1406189770c0a 0x41445ce897512e2) (w 0x66a064c0450d5e 0x1efc7ba40f7833e 0xb7414d87ff1402 0x38e4025896d0562)) (q (w 0x3dc060907114b2 0x30c4bb80c90c1e 0x1a45ac8973042a 0x19c08c8971173a) (w 0x9447290550022 0x2274024826504aa 0x1400a80450d5e 0x32ba034d05112ea))) (q (q (w 0x3c543ab8649154e 0x63c03240c998c6 0x38e402583e305ba 0x2e744bb80c920e2) (w 0x239482a80670232 0x42c0248265004a 0x540348d6b12b2 0x1abc8288975000a)) (q (w 0x38b452d404b808a 0x2d6406f8d150b8a 0x1b4c57380c31ab6 0x2e744b6804b0c26) (w 0x1abc44e802512e2 0x25d40028015008a 0x17145bb404ba0a2 0x184c0618c6516b2)))) (q (q (q (w 0x2fc021897280cb 0x1abc0608f15042a 0x10c75090708087 0x2e74025806512ee) (w 0x4154033811912e2 0x12412a802511ca 0x35ac4ac810b113a 0x25d4002801500d2)) (q (w 0x9602286af20a2 0x2e7482880b520e1 0x10e82a80450d5e 0x126002819f07c6) (w 0x12e0ad8ea90339 0x41440088049004a 0x39e42994025800a 0x1e7c2f0905708e2))) (q (q (w 0x1a7c5ac82c1001e 0x2b9c0618f8f0266 0x3e00a89710c26 0x1a0c3078e3312e5) (w 0x1264bd83750266 0x239461b82551449 0x12433a89730cf2 0x1d5c3ae8a011612)) (q (w 0x3c4bb82b91456 0x41c4021804b113a 0x46402286af173a 0x1400a801100ce) (w 0x941a5905112ea 0x2a1409886d0801f 0x29640e983451626 0x1b3c30084868087))))) (q (q (q (q (w 0x66c5898ea90a2e 0x1b443008d788093 0x2822025cae70d9e 0xddc4bd8df3007a) (w 0x12c32c832d0d32 0x30dc02481cf0ffe 0x10c4b680130372 0x19c08c8975216e)) (q (w 0xd2c82a80050022 0x3c0e5884b004a 0x1abc5ce905112e2 0x44bc4bd403d808a) (w 0x1964196909f06e6 0x12540cf80250696 0x74c4b681cf0ffe 0xf402286af001e))) (q (q (w 0xaec5fd862c8087 0x1b444bb860f0aae 0x12540218ae70d9e 0x74c0e7896d0ffe) (w 0x1143578975033e 0x3c00280670232 0x1302021c03d173a 0x1b4406980f31a2a)) (q (w 0x41040138619052a 0x2b4c2ee8f8f065a 0x66c0cc83e50b3e 0x4403382650086) (w 0x944ba8005002a 0x1abc4b8800f0396 0x11c45ce9051008a 0x4340124005807a)))) (q (q (q (w 0x442a002c005001e 0xda482b400f835a 0x17543d7402586da 0x2fc61f83f0807b) (w 0x25cc52086810a4e 0x4642438403007a 0x2394089801100ce 0x25dc4bd80051c76)) (q (w 0x442021c0450d5e 0x42dc045815105e2 0x37fc09986010086 0x9441b98249033e) (w 0x4644b8909f0b3e 0xec40028e3b00ce 0x945ce90550696 0x1abc4ba905104ca))) (q (q (w 0xa540694049808a 0x15dc3a1859b0876 0x25b40a880f3150e 0x155c85b800f0116) (w 0x1804368813b0086 0x3e3c1968b2706e2 0x44c02483230bba 0xd2c82a802511ca)) (q (w 0x46402286af12e2 0x1471d801100ce 0x9941368b9d0762 0x15f2021c97520a2) (w 0x27ac30086d3075a 0x42dc82b83b10906 0x347416e81db019e 0x45747c687ff0116))))))))) (q (q (q (q (q (q (q (w 0x46402286af0226 0x1471d801100ce 0xac44ba826504aa 0x10c1f1819f1c72) (w 0x41545ce90510762 0x12602286af11ca 0x312025c11320a9 0x41543ff915d022a)) (q (w 0x124009896d03b6 0x38e41f182b1033e 0x11435782550086 0x1471d80670232) (w 0x4e5ce90510762 0x122424b8c31216d 0x183c30989770c5a 0x25d475e815f0c12))) (q (q (w 0xe4c00280450d5e 0x2e741d880131a9a 0x1f040124043a0a2 0xec40ec857707c6) (w 0x68c58b87c8804b 0x114357884b0086 0xec400983930276 0x38ec03e8b9d20a2)) (q (w 0x10e0338119000a 0x7640128c3707c5 0xac4083896d0086 0xe3c033811912ea) (w 0x2e741d880131a9a 0x11435787ff20a2 0x10e009810c804b 0x3c600867712b1)))) (q (q (q (w 0x336c4eb85570f32 0x23944e5811318d6 0x3b34425896d20aa 0x940cf8d1d03b6) (w 0x4ec0218e3907c6 0xec4009838f0726 0x1abc4b88b9d20a2 0x3e0028e3b008a)) (q (w 0x356c009cae70255 0x961c78d4d1396 0x4e6ad80130615 0x25dc82a81131e29) (w 0x25d45ce8ae70087 0x19c08c80450d5e 0x41c40028e3b00da 0x10c08c4049801e))) (q (q (w 0x11435788e500ce 0x41c40028e3b00da 0x14f431b4043801e 0x225c1608ed10632) (w 0x409c02186130da6 0x25c4178801305fe 0x3c01280450d5e 0x41445ce897500ce)) (q (w 0x1961ab82bc8027 0x43dc2588e4112f6 0x1f404587ff216e 0x114357905100a6) (w 0x1471d80670232 0x184c158800f20e2 0x2e744ba8ae70cb2 0x40842bb896c80d3))))) (q (q (q (q (w 0x1b4c03480b587b2 0x1abc4ba8b9d0c26 0x1a60078005008a 0x415205fc16f02e5) (w 0xbcc0fb83a30c62 0x57c06e80431efe 0x42dc25280bf1096 0x13f405a80530116)) (q (w 0x25bc4b886cf0da6 0x4408c889b1266 0xac483880051c76 0xbac1c8813b04da) (w 0x1a4173824b0462 0x11435788e50026 0x2e74033802504ca 0x306007897520a2))) (q (q (w 0x35ec3ab83370649 0xbcc0fb83a307aa 0x37402480c39efe 0x24cc4b7884b02be) (w 0x46402286af1136 0x41c40028e3b00ce 0x9b412a82b1001e 0x12609d897520a2)) (q (w 0x1242bc84a5017d 0x2d4029808b216e 0x1abc4b88b9d0d8a 0x38ec0088119008a) (w 0xe441589071000a 0xb9c125823105d6 0x4144132806700d2 0x332024c00f12ea)))) (q (q (q (w 0x120c2528501019e 0x1b434d40b592e2 0x3e840b180b5216e 0x226c4b7905106f6) (w 0x38ec00880670232 0x1abc0079071000a 0x2e74368813b008a 0x3740618042816b)) (q (w 0x212c875815f00a6 0x3043008049016a 0x25dc17582e70462 0x4c1c8813b00d2) (w 0x46444d893312de 0x239483880051c76 0x95415880450d5e 0x3c012826504da))) (q (q (w 0x25d48288b9d00ce 0x1dcc02a84468027 0x8c77d848d14ba 0x53c0848ae08047) (w 0x38ec03381190116 0xf543ab89d711ca 0x41445ce83bb21d6 0xac400280450d5e)) (q (w 0x3c83880130732 0x8542a19054804b 0x38ec03381190087 0x1402286af11ca) (w 0x12600790710562 0x4842878649018d 0x38ec20180491482 0xf543ab8aa711ca)))))) (q (q (q (q (q (w 0x41445ce83bb21d6 0xac400280450d5e 0x3c83880130732 0x17c2024c025216e) (w 0x180c63f83570276 0x19d4243895912f6 0x25ca029c5d10d02 0x42dc02480530086)) (q (w 0x1d5c4eb8a93004a 0x43ac126824107aa 0x4c1cc83bb00ee 0x25d45ce90510562) (w 0x38ec00880670232 0x23940079071000a 0x2c02009c0450d5e 0xd5419e402580fa))) (q (q (w 0x38ec82a81130087 0x8540079071000a 0x1abc47280670232 0x12c71d4049808a) (w 0x11435788e5000a 0x14e0d7907a8097 0x53c4bb8753216d 0x1ffc82a81ab1652)) (q (w 0x1d3c38a804b00a6 0x38ec4ba8b9d0092 0x4c0079071000a 0x23940338119042a) (w 0x752024c0450d5e 0x179a025c5d30baa 0x15ac0438ac91d8a 0x275c42585670df2)))) (q (q (q (w 0x1bac3ab83bb0852 0x24cc4b78a2b1ed2 0x11c27282b91136 0x19c08c8b9d20a2) (w 0x1481090711c76 0x14e02286af001e 0xd5c1a984290bbd 0xf5c781862f069a)) (q (w 0x1e8c3ce87611612 0xae444d80530b16 0x4084033811920e2 0x114357800f000a) (w 0x15624290b680a7 0x1a600884890926 0x16343d1876100d5 0x14810806900a6))) (q (q (w 0x19c08c800f20e2 0x11435788e50092 0x156008805480a7 0x41c4002806d1c75) (w 0x12bc02a4069801e 0x1f404587ff216e 0x19c08c80450d5e 0x1a405980051c76)) (q (w 0x46415c805312da 0x41c40028e3b00ce 0x11435788e5001e 0x3d9c03b8e2c80a7) (w 0x25dc3098f85220a 0x2e74024897300a6 0x114357897112ea 0x11ec30240538026))))) (q (q (q (q (w 0x1dc7b38b590632 0x184c7c291051c5a 0x1abc4b88975173a 0x4e0298013008a) (w 0x114357804912e5 0x2b8c01191568093 0x8e15c83d70eae 0x29047fe85cf0ef1)) (q (w 0x2a9c01190b7082a 0x17d41eb87571526 0x38ec44d893312ea 0x14c20188e5000a) (w 0x1abc00989770572 0x4640079071008a 0x11c02485b900ce 0x11435788e500d2))) (q (q (w 0x2562009c00f20e2 0x1a144bd89730826 0x11435786790d06 0x6ac00980670232) (w 0x41c40028e3b20aa 0xac40254023801e 0x3e341b285270d26 0x1a0c12a897b12e6)) (q (w 0x1c444f981fd0cf2 0x1abc4ba8b9d0316 0x4c0338119008a 0x1471d90550356) (w 0x3e4a007c00f20e2 0x43dc52d8e410d06 0x1ffc85b82830962 0x25c4828807d0116)))) (q (q (q (w 0x38ec00880670232 0x25dc3098013000a 0x25d402286af0046 0x1a140094011973a) (w 0x256408a800e8027 0x1abc82a80110026 0x160028e3b008a 0x3e3d987dd0c85)) (q (w 0x460908aa31a35 0x44e2009c2c90fdd 0x20b2011c407035a 0x21dc022c983035a) (w 0x260c38b882c808f 0x1264b9887712c2 0x315c19781d71f2d 0x1563f88a8480a7))) (q (q (w 0x261a033c573089d 0x210a034c7fb1d26 0x9a4303406b8776 0x242435589ae80db) (w 0x90c5938eec80ef 0x2d616883e68167 0x17fc70d40bf83b6 0x8842f28d490ba2)) (q (w 0x46c28640c19836 0x17aa062c5230187 0x66a063c00d0012 0x3260568a6301ea) (w 0x33654888cb09b1 0x33e02f8af70db5 0x33ac66d816f1d79 0x1212069c3b11a32))))))) (q (q (q (q (q (q (w 0x22fa06ec48708be 0x426c77a40f3839e 0x2f6454340f580fa 0x12b42d98a850b32) (w 0x41e04f848481ef 0x21aa084c4ad0b65 0x27dc515410d9fca 0x4561028de48223)) (q (w 0x1622091c5211415 0x4ae2ab81278a42 0x4c609b816707a5 0x4ce1618c8b1871) (w 0x4d64b18ed50a15 0xc6a0a8c1ab105d 0x596437891b07b2 0x2bc20b4c5b51de1))) (q (q (w 0x54443c40938126 0x24948728a3501be 0x5ae0db905a82a3 0x416a0b8c91b1096) (w 0x5c406f886f0356 0x28d40a886b31236 0x167c1698dc882a3 0x2b2c1c8805f1cee)) (q (w 0x5441d88d1907ca 0x5467cf8a35033e 0x2f0a0b8c3fb18f1 0xff47f341738aee) (w 0x6ee149806c834b 0x38b20eac5b31779 0xfd487d41f99596 0x86e10187a683fb)))) (q (q (q (w 0x8ea110c3fd0965 0x8142ee42238b56 0x8ae12c87b8844f 0x33a046c28d0119) (w 0x5fc07a40cf80b2 0x24e003809281eb 0x329a116c1ad0e2d 0x5744d942358962)) (q (w 0x8f61fb88888477 0x4c2099c4970265 0x11c0244131836e 0x8fe298831e8093) (w 0x91e257809d0905 0x7f2010c6890041 0x1c06741fd87fa 0x8ee050823a819f))) (q (q (w 0x4ca11ec3fb0479 0x3fe43484133835e 0x1964654424b8a16 0x4d441784c91792) (w 0x9364da850312ea 0x1de4348801f1fad 0x3c72136c04d1dfa 0x18c45642778156)) (q (w 0x1a9c4e14063872e 0x17544ee4279936a 0x24ac1678693124e 0x1d843e983d31b9a) (w 0xa06285878d154e 0x32a432c8c17215d 0x149c15682810992 0x4bc019905b2076))))) (q (q (q (q (w 0xe64772850302a2 0x25d41cb8673196a 0x3e7c1c883b1218e 0x2aaa140c19d0216) (w 0x149c3488c171bb6 0x31c4a7905b2076 0xa0407c8ca90cb2 0x140c0a8819d0216)) (q (w 0x25d43398cb50732 0x3e7c1c883b1218e 0x142c08d863a818f 0x431c4ba8ca90992) (w 0x7b481d85270a06 0x305c3ab8659154e 0x40ec29390af07a6 0x99c1cc815120b6))) (q (q (w 0xec48638cb5072e 0x31c0538f9f0722 0x14ea063c9750ce6 0xcec18a84ef01c6) (w 0x46c1ad8b55026e 0x1e343a887090a4e 0x269a0cecaa70fa6 0x4452140c9750cf6)) (q (w 0x253c20382810d66 0x67428684031ac6 0x1904339903b0a4e 0xdec7cf86bb02a2) (w 0x404408d897502ba 0x1acc3d24281a18e 0x31c140905a851f 0x27cc339824c818f)))) (q (q (q (w 0xf4c3ab875b154e 0xe3c857839906aa 0x3e7c0a889751a32 0x416c86390110236) (w 0x2f7c0e880da8503 0x3fcc4038039221e 0x318c5b381391802 0x1d843848a690cc6)) (q (w 0x42bc3ee87db1952 0x38e412684c90a8e 0x149c1ad819d026a 0xa2c6f7903b06f2) (w 0xe2c73b82710512 0x190435989950502 0x3e7c35d815112ea 0x31c08c837b0a06))) (q (q (w 0x416c86390110236 0x2f7c06a40db82ba 0x3fcc3ff803912da 0x2d9c09c81311802) (w 0x1d843848a6918c6 0x198c34887dd0fb6 0x132404a8ca90cb2 0x67471c850b215e)) (q (w 0x40ec1bc852706b6 0x9c4144828b1bde 0x25d4320838b1cee 0xdec28186bb02a2) (w 0x404408d80c70232 0x25c40ae905b218e 0x36c7cf80df1096 0xcf410a91148073)))))) (q (q (q (q (q (w 0xd541e987571526 0x34641c790af0732 0x5444ba80db0072 0x46c06381191f3e) (w 0xe682d90c72022 0x339c1cb82630779 0x140c7cf90c70072 0xa3c5694039818e)) (q (w 0x32e4285409582b6 0xe601c8a34818f 0x85406ac5d51691 0x1994169903681b7) (w 0xf94142859f1d56 0x28d41d88d191596 0x3f2098cf9f12ea 0xec41c88ba70b46))) (q (q (w 0x9362908dd0826b 0x3b82131d03b221e 0x1f742868a1f18fe 0x416c2938bc9033a) (w 0x25d432090112076 0x1652138c5031762 0x37d454886211512 0x9dc6a0830903be)) (q (w 0xd2c121825104e2 0x5a475582cb1c72 0x5448638c9d0516 0xdec09880390d76) (w 0xe4409d8acb1a32 0x198433286590762 0x140c09a867b0cc6 0x34ba138c9751f3e)))) (q (q (q (w 0x416c23f8527033a 0x77c2c990112076 0x1aec4ba86411a82 0x2c20efc5031762) (w 0x98a140c16f1fa2 0xab40ef828103b6 0xb2c71c834b0486 0x5448638eab1dda)) (q (w 0x17c565837b0072 0x198433286591a32 0x5bc2ab8975026a 0xe441388b7f0262) (w 0x269202fcf9f0762 0x198402f81ff06ee 0x431c4ba81350cca 0x3ada02fca351f3e))) (q (q (w 0x40ea098c3b9076a 0x2dec43141df8c66 0x10a4188822284c7 0x1d5c347869107a6) (w 0x78c15982b913e6 0x2bec6d5871113ae 0x484045814f153a 0x9c653581268447)) (q (w 0x143c39484070431 0x2a9c37181f31dfa 0x79c07688b51526 0xe641e98b890eae) (w 0x134044813b0722 0xdec0a78d1b18fe 0x412c2ca40ed8242 0x16ec20641f39746))))) (q (q (w 0xa04078850e8503 0xa2e5018c7e8513 0xe7c026801f1169 0x346c63f8efd0ef2) (w 0x1d8450f875107a6 0xbec0008288851f 0x1d8c3e7873f09ce 0xe8c0fb86e70dbe)) (w 0xf4c1eb82330622 0x1ba43ab8efd0ef2 0xd5c090871113ae 0x513))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,242),(5,1026919682631073927),(7,130568453148416927244681254),(8,26297162157928485549760526),(9,72846193157825370428661928),(10,1058449279075737739),(12,14362787926),(16,1035928528602734689),(17,255044967790932804961032200217),(18,14508844000472858901004305),(28,128654807130199),(29,693282995252667918627511648273),(30,299615645461810701747874029590),(32,1139540460647653546),(33,11437274089914821189654),(34,1035951066442899487),(35,1035951070201561121),(36,1035951073960116326),(37,76473228853040000707387482),(40,1271282688770091462077457424766480533688680471),(41,9187505493130878361745),(42,9335174022963675127968),(43,73148683092340885102649482),(45,14362001441),(47,128655813918807),(49,8633990560036710367386),(50,596758433233301089616807780384),(51,9335106467319728660618),(52,1080987069696835665),(53,9334917296341887729697),(54,1062978719843836079),(59,138553901662310),(60,96722736381154319414001696),(61,1040445325121503367),(70,76473745411448850015985837),(73,7674777888649368551563),(74,8633918487047965851782),(87,2398324455051618361358),(89,68915671633577930871070874),(90,869295894897623185),(91,117659959279767),(92,14027415695),(95,1013416031379906705),(96,72846303919362302492926121),(97,12617969311017995788313),(98,12618009843414642122777),(99,42041297796418856933272514776873041942),(100,932341340871843987),(102,4766935778193287541307972288364679),(103,7896138809287613046923),(105,626459019985033346628990541982),(106,36574175471421784959795225),(107,299601136580988802734108131342),(109,36574175471421784959868953),(110,113813212414094),(111,1139513522008613021),(112,708186330525489717430808944659),(115,1139543210836074669),(117,239478555724302879372056982676053456799775627191435274),(118,26126427129265940787575402574431980960094540267551),(121,932351236409311377),(122,74961296671137834283032591),(123,1139543211977072800),(126,9003105606939358675099),(129,36572404367797585294180384),(131,936862535235526801),(132,132506520920271),(134,927828389891940385),(135,12987016787981905428497),(136,299616552525263421529146122272),(138,9335142475223409205418),(139,1139544859096866925),(140,1425454),(142,117570471175457090184601610),(145,113643491678320666228826199),(147,12987052816778924843040),(149,12987503189936136970272),(150,1445780281935847462),(152,1139535512979595432),(153,34156139256653302219358225),(154,9335151513209727836338),(160,85765866643483),(162,711654509138894875),(166,1080966172666748955),(167,10551893420373096783894),(168,15704932385),(169,932333094467510411),(178,475416733411250311366615187478),(180,130304208887976),(181,128647222796317),(182,100067303481398),(184,9335147007963584798933),(185,1139534414742806685),(187,1581239),(188,510087819961685794521800114310),(189,1008911882129981473),(190,1139513521471742109),(194,240188175866838093827227697166),(206,6957173539756478022558477596229657),(210,1139544861915750605),(221,1058470169796796589),(222,85771571437601),(229,9335079428127496331421),(234,9150670557827942711496),(239,1917048),(240,76473450461725696653500592),(245,1026919682631073959),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,626471110756047178742254731471),(251,14905419600110310195234),(252,1139540462124204220),(253,95117554827398),(254,1117025214175879373),(261,194621209395299),(264,118071179614531193319503968690908673177191760875039581545097805846),(267,2515308503280075497716417898545186),(268,10847144907794660253702),(269,76473450479738445022986409),(270,9335137998015148032176),(272,76473708761182573151494313),(273,164715941464694302614419720960129257177119),(275,9335137971623983227054),(277,76473745654670720771915854),(278,436899197472727065),(279,1035927981128999046),(282,8892393606853006991505),(284,9740205157030922625030),(285,8412557569709665673355),(286,8855410050012112601245),(287,164715609380834053906844411840907626881046),(291,1013423729169129617),(293,511841506800300719987525046715560516452374),(294,36574286124867380379582496),(295,9335137998013403193519),(299,2170465435547780508135207559380998),(300,139104932995265),(301,138554170064950),(302,10994736881380184383498),(305,7084369466306188484638),(310,34348745257497599698115149610225852366472685510671),(311,6862972516324592582815),(312,11843354684208932642848),(315,932341891634372743),(316,138555110015096),(319,9335174022963675136160),(320,98531328466168114862940166),(321,1085497266461343889),(324,154694604297939065705005642558779415825118588082846750525746307101),(325,13909236874983300653082),(327,589388002770738417019819339684221330645021),(337,626471110792823555704424341674),(350,596758433233301089616807788576),(373,1080969475564880016),(374,102815746965555),(381,11289920815357093109778),(388,8965964399368870273158),(396,1062978719844016334),(397,19647258430245742634549270),(404,1139544860908789941),(407,123708816728209),(416,102266997989527),(435,1859799),(437,1008911880117420065),(439,76472970675220451356410024),(442,136352328261814),(444,136351858475181),(462,8892344072755133939872),(464,123617277192009961460531234),(468,2515266397298923014271456770277404),(485,886434588447054839993682411584),(493,106115422871725),(505,2434136767347830231678982132613144),(514,2028466291749552967052931537059858),(521,299615645461887267888804659225),(525,579425459516324627911827079302),(527,9150598488137800417440),(534,747792257178849425033580109862),(539,132506990485680),(542,931005871429744064899861381174),(545,9150449853946866901047),(546,1058448728514207819),(557,15200626076826045120544),(564,1058448728514699406),(565,1058467422225785007),(567,932341339932188702),(584,616566986015747811328042590413),(589,614090803336724210853124243600),(592,1058448728111824942),(593,1085492868750647503),(594,1026937277300465809),(602,1026944424327389329),(614,1117010367815032890),(615,9150449837458353037343),(618,12470512453668838203410),(623,846853145309220564801958363154),(627,931043344219167655751412285492),(630,16617236399593237087901235419493253126),(637,11843318655411645177888),(639,1085473625686122641),(651,109413622014098),(653,1020135437826175646525613670425),(661,123314123386405014953541657),(665,129206173704365),(668,9335079445721964552407),(671,72846451628422881728651424),(673,2398324453952576544793),(689,138553498763357),(690,123315045737123898500644930),(694,138548934877277),(696,8301994203254759858316),(698,9187505493131415257245),(701,1139536064882999453),(706,12986944724889504055321),(719,8412584595705812050080),(721,1139544311622803643),(722,9335137998015013961932),(723,76473708779194222143520949),(724,4316799350066922192914),(726,307042076882487431396084695084),(727,206716307021912),(736,108202698242195238399959087),(739,936862535235395729),(740,128106460790951),(747,1085496717980852429),(748,1349335297463611990350640413746811213680492578),(758,1117024664621465800),(763,9335169526508725649581),(779,9150670557278186635437),(785,9298244509318241558704),(786,9298240006267967209642),(792,2398346975798534291481),(813,13872496542212319518776),(814,62568515887658852229988495),(815,13724936101522781667380),(820,121509860958363),(822,1139543209829384365),(842,1139533863711998048),(848,86871888371745),(850,1116998823077904544),(854,9335169526511208628397),(858,8486322025807008301102),(862,10588822942266880737311),(865,888878731603387024313852297264),(868,9150512907648506642489),(875,626471413208890032881357258924),(876,14351864145614343323654),(878,14499438098204019736582),(880,2312442300355490579888528234397714),(882,15089733908562725388294),(883,15089887040847405711394),(884,3449143),(885,34155991687204313848217632),(887,3547439),(889,3285257),(890,11142342363015744405542),(896,3318037),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(906,3514655),(908,14499591230488700059682),(909,14647165183078376472610),(910,14794739135668052885538),(913,788217906391629963),(917,86871888756769),(920,1116971876250738704),(922,2629935),(924,3481903),(932,2892087),(933,2548015),(936,3547447),(938,80273610948675),(944,3547457),(945,3318087),(946,29319845722928921377816598),(947,3318099),(948,14942313105852063088706),(949,58035339135439730027274273),(950,15052993570294320398402),(951,1035926881885814886),(954,24181431311140196295327758),(956,11437373169657520209951),(957,3514703),(959,9150427321111833264248),(961,16926990841650492131713038),(965,13208413754460270772294),(969,3416411),(971,58035339139943329654644769),(976,1116972981198831736),(981,4103505916690493054526937070523963172245274690),(982,12987052816778589241376),(986,968361891486376071),(987,710654055225011278907630157849),(989,1139543212648243401),(992,1139539913106481325),(993,1062978719843991756),(994,122408203798455938494070850),(997,1139544860908806325),(1002,109412615340170),(1007,113808983597127),(1008,1139544311153000629),(1009,1139544312226742453),(1010,623996742093032377856596467912),(1011,1053956125546889354),(1013,85771571175457),(1015,1026919683100868776),(1025,1058442131310518414),(1031,16912613392),(1034,1085481321395208337),(1035,19647258394216945615585294),(1053,11806208973589243494429),(1057,105563720744993),(1071,1085496717645291693),(1072,9335174030106943537182),(1074,7600896314764337471503),(1082,9335137974922652352681),(1089,34155991763778151360233489),(1096,9298086856938037305359),(1097,963870385950048399),(1099,1139543212648169641),(1100,963869287847886934),(1102,80273610948698),(1104,1008886590141939808),(1106,1013430875927601309),(1108,80273610948733),(1112,34156139261156903793066016),(1114,282270278373146871828672757766),(1116,1135006073687965820),(1118,1612416774937829414),(1123,116009685147786),(1124,58035080944080237218766879),(1129,57128644878783260614418486),(1132,9335137963375833579550),(1151,8265105217604838694970),(1157,117651435413527),(1159,1020139065046356348182167224352),(1168,10551929459065653248025),(1191,15705161806),(1210,1982698),(1224,100949475365900790123339790),(1240,1085463728873414795),(1243,8264843959342521901081),(1251,1080969473349263407),(1252,12322934001327489499206),(1253,8929070911221921120426),(1255,1139543211641249949),(1257,3383655),(1258,2941249),(1259,3383583),(1260,2629919),(1263,1364647868610920486),(1264,9150621011627119288416),(1265,1117019166458298457),(1266,8486047271590759768153),(1267,3088695),(1268,106394622792125094088638496),(1269,1058459725644046478),(1270,68611004897670781668360230),(1271,3793243927188003799253202512371734),(1272,103366643826715),(1273,3449209),(1274,1445722007819452472),(1279,8264979067335235330075),(1280,3383599),(1282,1697910392007360544),(1286,29319698112917294823981078),(1287,136354475982937),(1289,36573843430029008950460454),(1290,8855473062466563088465),(1291,3481959),(1292,8302030242499689455758),(1294,76473450479740095162712240),(1295,3547423),(1296,1058448728514674830),(1298,11142297321521979711530),(1300,963883576465236046),(1301,11806425149669892284448),(1302,1080949679992873053),(1304,702611024255623227),(1305,8670739917045080899614),(1306,1917114),(1307,13577348635934461657136),(1308,1008911880251637793),(1309,12987471686730588627024),(1310,1020099166546597742856454406176),(1311,1094477525801844870),(1313,1013423728900579470),(1314,1013406134097330321),(1316,11437526296992653131814),(1317,34156139369264188121284678),(1319,1008911880251736097),(1321,10551974489564368805902),(1322,837771247731761298),(1323,139104596893867),(1324,1013416029701980302),(1325,1139543212648366288),(1327,19647258394216945615552526),(1328,1085491219751624864),(1329,932341340871843994),(1332,3514721),(1333,2892097),(1335,3481935),(1336,8855473062466562695215),(1337,9335137994166656237728),(1338,24181431311148993462222862),(1341,2064570),(1342,707150362641645626),(1344,1134987379708313724),(1346,9335079445721628926112),(1347,1139536065151606984),(1352,1026944424327389391),(1353,3383607),(1354,1445722008624758840),(1355,11843201539279130247199),(1356,19647073926779507122053142),(1357,2810167),(1358,195611453197918226425913270294),(1359,16980418780),(1360,3449175),(1363,3383639),(1364,3088727),(1366,1292563883072307222),(1367,151046518514938761147261861910),(1368,1292563332980850710),(1369,26599578080273431238426646),(1370,86867928686625),(1371,121509860958346),(1374,11437373169657520111641),(1375,9150593972441799458873),(1377,10469466140),(1378,932347937941610635),(1380,14315123807345938333762),(1381,16980418748),(1382,1139516821147631770),(1388,1062978718233223343),(1389,932341340804694166),(1391,1094504467595583658),(1393,3383631),(1395,1139544862318485692),(1398,2941271),(1399,1139543209829310624),(1401,26599578080260235488075790),(1402,7084346957107501006992),(1404,13208413754460270542886),(1405,19647110820264355939139598),(1407,842269899086766219),(1408,14508844000472858901004302),(1409,9150670557827942449320),(1412,3481969),(1415,1080987070167130256),(1417,1103485275215413408),(1418,240186966941167111731060932625),(1420,1035877396009836583),(1421,1035927975893524519),(1422,103366643761203),(1423,103366642786347),(1426,8486322025807343861928),(1429,31131869222130632009891854),(1431,2028404384168011861222355525255174),(1432,6862832853051513225232),(1434,13872496542762679066649),(1439,136355750281302),(1440,8053997654),(1441,7651115062),(1443,936862532081139847),(1444,4464580488031405129753),(1445,8486322025257252348046),(1446,136352327213111),(1447,8412526041763293757582),(1448,711635265403674654),(1449,9335137998015148269772),(1450,13872496542762075086873),(1451,13208332681418425950255),(1452,16242229475),(1453,932333094467453063),(1454,139104060145781),(1455,129207784136843),(1457,129207784038539),(1460,13872496541113814548536),(1461,1139543212648317098),(1462,819690869933482001),(1464,1058448728581857422),(1465,299615645646426766220542205984),(1466,927808048926761015),(1468,1139544862318485724),(1471,128657693171867),(1475,160950341060676716899353174038),(1476,19647258430258388293386262),(1477,103915594293390),(1478,96218677321870),(1479,7121280982050149761170),(1481,70730646913613844503167147),(1482,1085481323139809415),(1483,1072180897788982561040507330582),(1484,911200341589544643311241584688),(1485,1085497268072218825),(1488,1013416029702013078),(1489,1085491220020134095),(1490,1116992769119412278),(1491,1139544860908855483),(1495,8929066404872709161106),(1496,117659959279639),(1498,3449191),(1499,68917073730262514229903520),(1501,8855301946026721869968),(1503,1103507267595632840),(1504,1026944424662982860),(1506,1121521666642092236),(1507,8412710712440176369806),(1508,13872496542762007986201),(1510,1058442130840731787),(1511,932356186829086879),(1512,1085491219147604166),(1513,106115020226720),(1514,614090802156015483349516943504),(1518,9150454358654328406176),(1519,1085492869623087313),(1522,5132029055486136986701179913887948),(1523,1094477526070542490),(1524,869297544030929050),(1525,123709823721632),(1526,139104060383445),(1527,136351656190009),(1530,963886330949066886),(1532,12987016787981636993041),(1534,1058448728716075162),(1535,76473561092630749182853276),(1536,12986944727638752886809),(1537,6715398548333900587023),(1538,1049444827861950624),(1539,86441553801710807428620317),(1540,16107651184),(1541,26599578134303431016529942),(1542,3579078226246335963158),(1544,1013430876196315281),(1545,16926990841650492131688462),(1546,11806479192865420607517),(1547,36574286084320138514333728),(1548,8892272009660383608988),(1552,1544788004408262688),(1553,29319698144468883111936022),(1555,1697892797673570336),(1557,134702725243050),(1559,131953878524016),(1561,36573843362462369485094944),(1563,8929070911222122463402),(1565,1085481872358973600),(1566,4464548965583463874585),(1569,1396214294534086678),(1570,16926990841650492131721238),(1573,1085491219147604103),(1575,26599578080272879938953242),(1576,12987052816778052313120),(1580,1139544312227045589),(1581,100949475365906288218857546),(1582,102816485294234),(1583,1139516820946149533),(1584,819754099772031030),(1587,74962293200719307437891782),(1588,1819518576525467666),(1589,10551785325185745502233),(1591,1053956675907190982),(1592,9298244509316563935374),(1593,1139544862318100653),(1594,792729753027223687),(1595,93469629595694),(1597,1085492319867273425),(1598,3514711),(1599,10551929453568162258970),(1600,1657439569421598768),(1601,123709354016928),(1603,869297544366383261),(1604,132506990280809),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1610,626472622282310626644432740534),(1611,102265051635847),(1612,34155069322960886986653713),(1614,1139540462862344379),(1616,1085463728873414798),(1620,74962403921718345767469234),(1621,1139544860908806301),(1622,106115489013809),(1624,911200341774156197037389709401),(1625,792729753094414482),(1626,136352328237113),(1627,8412728728488221335697),(1628,849303339624973870246088081440),(1630,128106058031264),(1631,1085473625619144864),(1634,1139543212648267957),(1635,1062978719844114637),(1636,299615645461932312131952443417),(1637,1058449279075868826),(1639,1139534415279661201),(1643,9335079445721628532881),(1644,8486322025257252274310),(1646,1013412731167154318),(1652,215421214094086426220741001247),(1653,1139516821147566234),(1654,1103515515208163498),(1656,1022419930287661190),(1660,12618036865563303231567),(1661,932333094467485841),(1662,936862535235526815),(1665,1139534415279677597),(1666,9335137998014946812064),(1673,1094478076094881962),(1674,123160135016604),(1675,112736502093620529255030818),(1676,1139516821147631786),(1677,10551929453568162258958),(1679,9297870667660967288857),(1682,72844864978737964850069660),(1684,932353985255563403),(1685,86441553801713007995387935),(1686,1094477525197996179),(1690,1013430876330262673),(1691,12483739702),(1692,1094478076094660755),(1693,138550679658550),(1694,16912924726),(1696,932341891634348177),(1698,1049465169229701254),(1699,869295894964723857),(1700,1040428282691272873),(1702,103366643761299),(1703,842260552030011537),(1704,117659959222411),(1705,1008893188419747873),(1709,1103514961828012178),(1711,9335169526511208620205),(1712,98416425255046),(1713,8634008580482332352650),(1716,788210208669253766),(1719,67707557569739948162424879),(1721,968376734960574611),(1722,9335151502765642449052),(1723,279794095952418218034696757270),(1724,72543814313632103021019278),(1725,19647258394225192691089440),(1726,1085473625619234989),(1728,9150454359204419666040),(1729,8486511180284925698087),(1732,1049465171377447046),(1734,129207784546474),(1735,927828394320977935),(1736,16913006656),(1737,16913268832),(1738,13825450062),(1739,16913121358),(1740,188030850195478),(1741,13577312602188029493265),(1742,16913399920),(1743,255042247670909129261354000398),(1744,12617969311018801094687),(1745,255035295166715121084143968278),(1746,16913317990),(1749,26296202859679909463449614),(1750,16912728094),(1752,7600923336362504347663),(1754,8412584591307564245127),(1756,68915892971992665942253714),(1757,837768498281513018),(1758,788217906391597191),(1759,8412526042313250930856),(1761,846779546095444138),(1763,810742502202261534),(1764,76473413397078220452782240),(1765,864790096045736000),(1767,1134987379708313691),(1769,69520872336584250657857686),(1770,1013397337870090382),(1771,15235178663),(1772,8486466157489234174016),(1779,121510397894802),(1780,1139539913509134509),(1782,842269349196808334),(1783,1139547611231781052),(1784,8264857502583775559738),(1788,36574175471427282584936465),(1789,1008908581582118970),(1790,29319845682389375690997777),(1791,1139543212648366256),(1792,69520060742900351029821599),(1793,968361891486474387),(1795,1085463728806281351),(1797,9335151511563211866284),(1798,626471413208682846405227020459),(1799,1139514620849135674),(1801,9150454358654328373421),(1802,8670987641421523443850),(1803,1058470170803527855),(1807,1135030814645682332),(1809,837701420219359255),(1812,96768768532615),(1813,8892141388779454971934),(1816,12987016787981905813536),(1817,13577348635934797389872),(1818,8855473083357954695207),(1820,1139516821147680944),(1822,15704768542),(1823,12483543070),(1826,8892357587952868196564),(1827,1139544860908757149),(1831,1116994968142667834),(1832,1914087023150120998),(1834,8892344068353730928655),(1835,2064408),(1836,128104850071694),(1837,1053956125748215946),(1841,8892199938323725557814),(1842,8855364996965891448886),(1843,7121262966551994310710),(1844,819741997224173585),(1845,8412728725739174199456),(1846,7600878300365559554063),(1848,837769590141607959),(1849,58337386136415646721384502),(1852,114912791191690),(1853,16175112368),(1854,9298194954321929101383),(1855,138554170409056),(1858,7084252339176946802713),(1860,9298276032309361516649),(1861,76473450479738993033724076),(1867,123155906691105),(1870,8412584591307564245134),(1871,1116991675178483832),(1873,1058449279075877039),(1874,7600770212331275804806),(1875,136355146342520),(1877,8633923006042299809964),(1880,1139543211641364653),(1881,711635267551420446),(1883,124806650757288),(1886,7490224873471770607772),(1887,1117010367546597430),(1889,13872496542763753201720),(1890,123615100178952994481725446),(1899,9298240006267967250602),(1900,138554169868318),(1901,13208413754460270772262),(1902,1085495068646301872),(1903,8671010152272834715817),(1904,8486430102296889712670),(1905,8375664084311025746090),(1906,1139513522210095258),(1908,6641602578040792817697),(1909,8265069192108837552161),(1910,1026919682631098536),(1911,8486430115490425069607),(1913,1035894441594265655),(1915,9150620988537844391975),(1916,1085495067438088337),(1918,11437373169657520111647),(1922,123158188507169),(1923,26296534901072137126412313),(1925,15033172027),(1926,138553499009120),(1927,2398328957001978265617),(1928,1035914782559445025),(1929,869298093920878737),(1930,279794095952431733781381193750),(1932,1139539363686260893),(1933,14362820694),(1936,10551893412126692392977),(1940,788217906391629969),(1943,932347937874485393),(1945,1013413282802032797),(1949,932341891634380939),(1951,87421711687819),(1952,106115422740637),(1956,1085496716705767594),(1957,1013428677307007121),(1958,8412728726285708402833),(1960,13577312602188029632529),(1964,1396207697397170198),(1965,96768768655375),(1966,10588940058399664103456),(1967,11437733493362508881970),(1969,869298093920854161),(1974,8597218666330316988586),(1975,106689880549023540245159958),(1979,1139547611231649980),(1980,299615645461932311582263738393),(1983,122406174417886809864421391),(1984,1139544311153205436),(1986,1139543212648169648),(1987,1085491220019667089),(1988,1013430876330533009),(1990,14508844018487257410486286),(1996,9335079445721964486801),(1999,2064618),(2001,1135043453593067613),(2002,8486213928416270622745),(2003,14206428078128464511811598),(2004,932341891634348167),(2005,106114751733806),(2006,96768164479022),(2007,9298194954326089850951),(2008,11806208971389213605905),(2009,26296202859679909463449626),(2010,932341341543014539),(2011,76473450479738993235148974),(2012,108202661326189092844003375),(2013,842268248410013742),(2014,932341341542989959),(2015,1116958680500396061),(2017,26296534923593984359268377),(2020,279800745413397015364444094489),(2021,450657930079738895810215215118),(2023,68915413320611903885770907),(2024,86871888846983),(2025,15033909344),(2032,9150404794861318774800),(2033,792356585258722879859044245536),(2037,1134986277444886544),(2041,16108044400),(2042,68915671611059932532818076),(2043,1916995),(2045,1135009372759752872),(2046,963870381855465495),(2047,37783396393906147640672288),(2051,7637740263871517638790),(2052,6863008500583537827867),(2053,16644522104),(2054,138554573144176),(2055,113643491624268673533354039),(2056,15704965174),(2057,13208332681419566997542),(2060,74960116241692341310070841),(2061,13825949774),(2062,5756041752418271895585),(2063,93698687838172068329078806),(2065,864776896872423488),(2067,1026919682966642856),(2068,1049464069583937707),(2070,34155991687204313848086545),(2071,58337533795946528882434106),(2072,1139535513248047272),(2073,9335137993614752719025),(2076,16643981419),(2077,16644915320),(2078,15705358438),(2079,138555109621880),(2082,1876093),(2083,869297544030847121),(2084,1139543209829400749),(2086,16926990787607296603275286),(2087,1523736),(2091,98967590600794),(2092,15436562534),(2093,1916952),(2095,1135009369000501275),(2096,8855473044873370263623),(2097,1117005963795832910),(2098,106394327265865868990152736),(2100,702640713217318928),(2102,102266662387880),(2103,1116994968679555130),(2105,869298093786652817),(2107,12483428368),(2108,1139516820207952017),(2110,15704498200),(2111,9150593984536695742522),(2112,927820694115704847),(2113,1080949679992872993),(2116,138555110080632),(2117,76473524262212790373720271),(2119,16912957464),(2120,8855504605810728960144),(2121,837701418608730139),(2122,111225640025575111036100625),(2123,34155991763778151293124625),(2126,8892357570357997478059),(2128,1116958684795871261),(2129,1035945570160394329),(2130,8670811988390934077609),(2131,12987016787981636984849),(2132,299615645461891771488432029721),(2133,123158188392481),(2134,74960522092585459152912544),(2135,15705047104),(2137,1139513520800653469),(2141,12886425664),(2145,102264380407942),(2147,1917111),(2148,8486367051903113371681),(2149,927808049665204302),(2150,7896026206101379858571),(2152,869291496448516256),(2153,1013430876934512799),(2154,69520134529876093897367686),(2159,38219483530618670629929661365341126678),(2160,1134975279509528599),(2164,85767947296801),(2169,1932092624492609558),(2170,1008911880251195425),(2171,1085466478122246234),(2172,72846045642424522569400353),(2174,8892393599154747941024),(2175,648554082684100624),(2177,1080977166776877137),(2178,1139543212648112304),(2179,1917157),(2180,8855364983771751915550),(2182,11806425149670160793647),(2183,15705309280),(2184,886434587192676242981432901662),(2185,128658296324187),(2187,11807033199941621514272),(2188,8486322008206566809616),(2189,73450656103665879947215002),(2190,6899875013319594303622),(2191,73450877460084016599351430),(2192,86441110935733452277014553),(2193,842269349062525062),(2194,96720965439677298989531168),(2195,72544035498842526474166311),(2196,1013428676904345745),(2197,2292130182306663800595177550299156),(2198,9150593953745940783137),(2200,2454367173192523396179511424000022),(2205,4340945741489597362302450498011150),(2206,4665484102188652763256395961466894),(2207,255039526444008785631066185750),(2209,75264044855604722401665196),(2216,8892344074954157195424),(2220,12986944727088460570656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c149c2330495 0xa241e983d70a4a 0x275c3c687dd0eae 0x301c1478fb3209a) (w 0xa5609083570286 0xc4413e82330751 0x275c3ab83d307ae 0x4847d9904d18fe)) (q (w 0x214c13ec3bb13e2 0x25d432082950533 0xdec7cf86bb02a2 0x431c8088357146a) (w 0x38f40ef805f215e 0x24e44c988a70072 0x54414c42958d66 0x28d41bd8f9f0d76))) (q (q (w 0x77c02f90af06ae 0x431c80880391c7a 0xa663598993114e 0x158422084d30aa9) (w 0x92c3a087c505f6 0xe8c119871d03ee 0x1d5c1e983d7073e 0x275c3c687950fba)) (q (w 0x301c1478fb3209a 0x24e414a82990286 0x190435988a71326 0x28d41bd815112ea) (w 0x77c02f90af06ae 0x404401c8e3d0242 0x88c10c41f7a18e 0x4078850f080e)))) (q (q (q (w 0x1c9c28e865f05f6 0x1c6412587cf0e82 0xf5c11986e70e3a 0xe7c1d189d70eae) (w 0x5947d9904d18fe 0x58c4b7889b0242 0x24cc14787dd0f1a 0x2f24412400186ae)) (q (w 0x24cc14787dd0b52 0x25d4320837b06ae 0x2241cf8b2e8433 0xd5c10c8c131712) (w 0x25bc499889b0242 0x27bc7728ff48433 0xafc15a87ff0232 0x28d47cf81510462))) (q (q (w 0x77c02f90af06ae 0x404401c8e3d0242 0x88e0fb8971218e 0x22d44eb80891a35) (w 0xe8c1e98b890eae 0x7d609f812103ea 0x9b4076850509bd 0x3b144eb8a930f02)) (q (w 0x2bec1eb80890eae 0xa3c3ee878d0242 0x22609e837b06ae 0x7d404482230431) (w 0x409d813d027e 0x5444ba864102c6 0x28d41bd8f9f0d76 0x42bc863901106ae))))) (q (q (q (q (w 0xe471e81df00be 0x60fb89331136 0x4044c27d1095 0xdec7cf86bb02a2) (w 0x17c8578357146a 0x404401c8e3d03be 0x7dc4b7889b218e 0x1aec0a880888003)) (q (w 0xd5c51a837b1f3e 0x38f40ef805f215e 0x226c86390110072 0x443a044c1f712de) (w 0x3b624484af0f5a 0x100c07680630901 0x1ffc762878109be 0x48414b8f0f010e))) (q (q (w 0x1e34000894f1136 0x7dc499828f0f46 0x431c80881df06ae 0x28d41bd805f215e) (w 0x4ec4ba864102a2 0xe471e8089027a 0x396c200406380ea 0x443c167845102e2)) (q (w 0x14941568ec50eda 0x83400f851d0a42 0x1d5c5498efd04da 0xe6482b826707a6) (w 0xe4477283971bda 0x3e7c03a80630232 0x253c4b7889b12e2 0x22414787dd0002)))) (q (q (q (w 0x77c1ab81f71266 0x17c85790c72022 0x28d41bd80391c7a 0x4ec4ba864102a2) (w 0xf4c1d1824a80c7 0xa2411187570a4a 0x346c57d8dab13ae 0x3e7c35d813b00c6)) (q (w 0x44b7889b0242 0xa3c3ee878d02c6 0xd5c0fb89330112 0x42bc863901103be) (w 0xdec01c8e3d00be 0x25d43208151146a 0x149414983d680c7 0xe8c4eb82890eae))) (q (q (w 0x5947d9904d18fe 0xa3c3c687dd00c6 0x25bc000808902c6 0x4840fb889b1266) (w 0x404485783571c7a 0x17c51a837b03be 0x25d432090c70072 0x67cf86bb02a2)) (q (w 0x212a01cc2b11eb5 0x6202fc8530d66 0x25d486380010cfa 0x2260ec859680c7) (w 0xdba076c3bf0fc1 0x1209ec3b11596 0x1aec53d413f8cfe 0x5960a0909282a3)))))) (q (q (q (q (q (w 0x209a0efc6730009 0x11a20fac6a1136e 0xaaa0fbce1516c6 0x40a431c42199dae) (w 0x363430a83190c7a 0x209408988e48447 0x8ce1dd83088463 0x2c92136c6a91319)) (q (w 0x34058426184c2 0x44b4495427d8012 0xa3e131887e8513 0x26ea149c44311b5) (w 0xa56478892706ae 0x249a14cc2230b49 0x248c495881d1ef2 0x37e214ec91d122e))) (q (q (w 0x418c85442bf86b6 0x25344a8882112aa 0x21ec04589508583 0xb961ad8f7885c3) (w 0x8c2173c6a912f5 0x34ec58d42e98d6e 0x391a179cda5042a 0xb3c00942f58cca)) (q (w 0xbf633e80048027 0xbfe10a91131635 0x4042181c65d055d 0x14031830505fe) (w 0x2a4c48742ff946a 0x1832182ca4906ae 0x3d2a0b4c60502d2 0x387c2578247176e)))) (q (q (q (w 0x1d3c20190f2848f 0x15745bc892c8613 0x56c3ea430b8aae 0x46c416430d9442) (w 0xc7e8308950862f 0xc86106821518ed 0x241a192c21f0231 0x23b2198c9710d6e)) (q (w 0xc5e67c850b062e 0x413c0e28f0b02f5 0x38cc4aa4335a176 0xcde3168493129a) (w 0x15921a1c1df2015 0xd162c4858d091e 0x15ec200861d0da5 0xb1c1668dc6868f))) (q (q (w 0x1ae1d8806a8693 0xd460358ea31c79 0x14a1afc06b1b59 0x3b62029c5750976) (w 0xc044ba435186a2 0xd4603183510692 0xe3c1b0c3010009 0xd445198ea30692)) (q (w 0xd461af837b052e 0x8f625a84bf0479 0x15dc6678beb177d 0x2f04257823c86bf) (w 0x218a11ec32f1cd6 0x10f21b1c87f16a2 0x1c3f343699d7e 0x248c51b892a86db))))) (q (q (q (q (w 0x37bc002436f924e 0x50c0a2884086e3 0x18a0a0c1411202 0xbc47e1414385e2) (w 0x19040024145a0b6 0xe2e293851a86e7 0x5dc1cfc3c517b9 0x184c62c821a874b)) (q (w 0x1edc2a889208437 0xcb41d243ad818e 0x246c0d787fe877b 0xf6680488e48783) (w 0xf7e0048fd1175d 0xfc623c854f0021 0x21ec43f8ee12221 0xffe1c6806287ef))) (q (q (w 0x245a204ceb310fd 0xcb4194410d821a 0x102e0db88348653 0xe441c983010b3d) (w 0x25d41808062881b 0x10561fd8490881f 0x207220bc5791f01 0x10664088827037e)) (q (w 0xdb220ec1b71099 0x2b41578cd9006e 0x108e52d892686db 0x2072215c42709d9) (w 0x28fc5fe442f845a 0x174c2ea84228863 0x184c66385a48847 0x12bc25689c6886b)))) (q (q (q (w 0x10ee1d58d128873 0x249c40481af10f5 0x2474217891a887b 0x75c641442f90ce) (w 0xe9c4284441895e 0xf0443743a7935e 0x202403e887a8783 0x26b43d689828887)) (q (w 0x19ec002444792c2 0x20d40d5887e8893 0x11460168b468897 0x28aa229cb8d0231) (w 0x11661b2852713ea 0x20d44bd822d10fd 0x435222ec9691316 0x2eea22fc007014a))) (q (q (w 0x8411744638402 0x28aa010c029048a 0x6ec312402989f6 0x91688b892a8377) (w 0x73c15690d1045d 0x240bb82d10136 0x86421d8b5888cf 0x9a45b882d31d3a)) (q (w 0x32fc1288dbe8433 0x11b673d83e717a6 0x239c4138b491315 0x11f605287a088f7) (w 0x24aa11ec1d70479 0x1d9c26a447f8896 0x1bc36b448198d2 0xcbc25a835f0ae2))))))) (q (q (q (q (q (q (w 0x6ea037c5770b32 0xd6c55641bb84d2 0x2f12246c11318d6 0x13fa247c5971822) (w 0x14c458a4491875e 0x298224ac1c506ca 0x45442cc439d873a 0xac412a8f8c8933)) (q (w 0x143224ecf8516d6 0x3722254c4070a42 0x9a470b89cb01a6 0xb451040d382ee) (w 0xd6c19e402d8066 0x30e29380c28957 0x166a259c2691855 0x9a44ba44b7978e))) (q (q (w 0xab42e484848973 0x8041d582ee8977 0x12ec31f44bd851a 0x14343ef858c8977) (w 0x1c444eb8aa10f32 0x74c1d880d28983 0x132e0d48f20898b 0xcfa269d07d106d)) (q (w 0x15dc2cb42ed85da 0x151226ac19f1086 0x136630987bb17da 0x13762ac855b1591) (w 0x67c19a90b31cad 0xf3c20c8827156a 0x29c51f8acc8833 0xffc6e144df8322)))) (q (q (q (w 0x382a1ffc3b11d46 0x44f2274c3b10c9a 0x13a40608af3080e 0x2b2c8a18783174a) (w 0x19f400c82f11f96 0xf841a583e5033e 0x3b82060c1770762 0x1d3c63e850d0cf6)) (q (w 0x21fc43185270676 0xc489d8fcb0182 0x446c1788a3f1f52 0x1d415383ff159a) (w 0x3a8c1f2819f0696 0x450c00c8dc304ce 0xec41f08acb07b6 0x30633e81771762))) (q (q (w 0xe3409e86650269 0xec456580b30486 0xab426f80c08167 0xf6c6e182670166) (w 0x2ce1d883e507c2 0x3063f9807f11c1 0x4f421d86651c19 0x2cc16982cb058a)) (q (w 0xc3424240b38762 0x2adc0c88d75161e 0x2d7c2628e1701a6 0x2e9c1d88ccb02de) (w 0x1646eb8bcc81a7 0xec4134838f1996 0x28840c883de84cf 0x2d6413381ef0452))))) (q (q (q (q (w 0x5bc1c78d4d01a6 0x2e9c7058ccb04d2 0xb4405983b102ee 0xb4c165813d1b92) (w 0xc9c259806281a7 0x34e165813d01a6 0xf840bb84b9186d 0x34e1d880b301a6)) (q (w 0x2cc069825f0229 0x9944ba40b382ee 0x384a069c177022a 0x5dc52b82850cc2) (w 0x123402f41158762 0x416c8088e3d2076 0x19cc64a42298cc2 0xbc409d81770452))) (q (q (w 0x2fa41d88f19071e 0x2f72114c0d3022a 0x5dc1f183e5011a 0x384a132c2050762) (w 0x5dc64e8f772122 0xa8a133c1ff0762 0x99c0b782291d7a 0x2fa41c7826503b6)) (q (w 0x34c05983b1022a 0x9641bc8d7c8453 0x992114c1770452 0x4042114c22903a6) (w 0x443c126905b06b6 0x118430582a3a076 0x1964331864f0afa 0x1b3c6f7855702de)))) (q (q (q (w 0x412416b829104ce 0x2cc0bb80191c72 0x2fa4132819f0452 0xec40698115071e) (w 0x4543398376822b 0x5dc10281ff01a6 0x4560bb8bd481a7 0x5be7c68b1f1825)) (q (w 0x203488c80d51009 0x8a6221807d0fd2 0x5bc77b82151de5 0x21da0b7c2291602) (w 0x218c43d887f01b6 0xd2c77e42659026 0x1c441f082150dd2 0x5bc0c582b114e2))) (q (q (w 0x5be0bb82650452 0x18ac08bc659022d 0x1c4c4f98b090d1a 0x62c2ea82bb0e22) (w 0x23d43f988f111da 0x9940b78ba51806 0x67c0e981191762 0x2cc1d88019022a)) (q (w 0x2e9a08ac17703be 0x127475580670c9a 0x2f4434380930b46 0x100c20388e11832) (w 0x300c40c88ed15e6 0x34c1d88019174a 0x7640cf811503be 0x74c5d880b30232)))))) (q (q (q (q (q (w 0x1ba480f406782ee 0x62c7d3871104aa 0xc2419e4093842a 0x363c03e8731090a) (w 0x24c03a80f51caa 0x169c84e40f5842a 0x3aac1c78a1d15ce 0x1f41ad878305e2)) (q (w 0x3d44d68805105a 0xec4565801900ce 0x67c08a81df01a6 0x74c5d880b30232) (w 0x95c43c406782ee 0x168c03a842d0542 0x3b8460c8687090a 0x3fc080801b0806))) (q (q (w 0xec09b81390a1a 0x1d3c39c870718fa 0x149c10a833d0e9a 0x23643f6887706c6) (w 0x21a440988631072 0x4645d8806710e6 0x640cf81d903a6 0x5dc0ef80d30166)) (q (w 0x89c5ee4067822a 0x5dc08a806707c6 0x19e0ef80b30762 0xcb419181350d0d) (w 0x19c0ed83e317ba 0x19e0ef83b102ee 0xcb419181350009 0xec40bb83e317ba)))) (q (q (q (w 0x3bbc06a40f583be 0x23844a689551042 0xc0409a411592a2 0x8a600282278cca) (w 0x260c4c385d508f5 0x2392133c98b1b06 0x19343434291845a 0x2c6c19f88e4854f)) (q (w 0x2a9c0c3850b0aa2 0x1e8c3cc8a1f0ea2 0xb2e13282670b12 0x15343e9869112f5) (w 0xd2c3bc8fb31526 0x9940b782dd07c2 0xa4440c416f82ee 0x155c5d3865902de))) (q (q (w 0x283c1d882f10596 0x8a409e80f5033e 0x2ec4033826701a6 0x77c059811904ca) (w 0x25da0b7c1770032 0x1964024845d0246 0x16242ab8547174e 0x1c444eb89f30f32)) (q (w 0xe4409d81871816 0xec45d8826502de 0x99c07a819f141e 0x77c03380b30232) (w 0x3272024c1770032 0x37426386011a2a 0xe3c0c88485090e 0x2b2c0e583911d56))))) (q (q (q (q (w 0x2e9a091c1cf0762 0xa8a0b7c177054e 0x12120c8ce0b0cb2 0x35d45878a3f0152) (w 0x140c880150c9a 0x34c091816f0aae 0x77c03380b3033e 0x2b2c0e581770032)) (q (w 0x12407a81cf0762 0x854398833c802b 0x73c0bb8e73093e 0x2a9c3a8879920ca) (w 0x308c2868a150f1a 0x67c50780150806 0x19c059811904ce 0x72c0bb801903be))) (q (q (w 0x1240e783b11596 0x46c478412381ea 0x4254416416f9062 0x1fca0c8c8350fd2) (w 0x46c47a88ed212a 0x151c3ff42298322 0x29a4284858917f2 0x8a43df87c7154e)) (q (w 0x48c00a840302de 0x464133819f141e 0x640ef80670166 0x3d402481cf02ee) (w 0x48e114816e802b 0x29c45aa8117066d 0x101c0c888ed135a 0x27cc0918c23063e)))) (q (q (q (w 0x16343ce879b1612 0x73c00a811500d2 0x6408c82670092 0x3d40cf8a0f02ee) (w 0x56059806703be 0x89c5b5909d0439 0x2b2c002905b0b46 0x872024c0150762)) (q (w 0x1a680882271cc6 0x2b2c024811b000a 0x5dc00c80150762 0x289405e8b2a8093) (w 0x3aac4c282f104ae 0x89c09e82df043a 0x2004080803b0d0e 0x2b2c0e581cf109a))) (q (q (w 0x260c06980b30762 0x4e409b893512fe 0x262c0bb88e706b6 0x8e4512403b833e) (w 0x33ac36e82550de2 0x24c09d804d00fa 0x6c01d8871209a 0x143428580e50842)) (q (w 0x1c1c63e81370272 0xcf43a6874f0e72 0x24d4473882706b6 0x262c6c18983113e) (w 0x5408c819f0762 0x19c0ef8a0f01ea 0x12405981770032 0x4f411386868037)))))))) (q (q (q (q (q (q (q (w 0x5dc1a58e3905be 0x155c2c3403b81a6 0x18fc3268489174e 0xf8410e82511d56) (w 0x1a1c113813d05be 0x2cc1d88acb02ee 0x1d3c534809381a6 0x67c10a803b067a)) (q (w 0x77c50780150232 0x6c02480b300ce 0x196409a403b81ea 0x27cc19d8b3505e2) (w 0x1e8c3cd86870ea2 0x26b41ad81770126 0x3d400a819f0076 0x12403381df141e))) (q (q (w 0xd2c43a403b8036 0x1d44113833d027a 0x34c04987a30d0e 0x85400d8049033e) (w 0x5408c803b105a 0x19c0ef8a0f01ea 0x1a1a00dc0b302ee 0x2b2c00a801b00d2)) (q (w 0x11240bb81df0762 0x2fe48348588802b 0x3ec3268d5a8037 0x3bf411b829e8077) (w 0x1ce438886e9041e 0xbf45d840498e26 0x295407d8ba080cf 0xe72034c1770682)))) (q (q (q (w 0x12b42414093895a 0x9640bb85f68167 0x18f421b81f8817b 0x9fc7cc848e81a7) (w 0xb8c141410183b6 0x45e17e890a822b 0x1b32091c64b0009 0x1fc4c8413599da)) (q (w 0xf94236862280ff 0xbc47ac830282df 0x3b7c6c0838f1a9a 0x270c753817711ea) (w 0x1c443748503002a 0x64413482788323 0x5dc3408019002a 0x76e7df88588323))) (q (q (w 0xaa44dd8d451bfd 0x48452f82b10586 0x27c495880d1682 0x33641cc83b100ea) (w 0x4fc6a689c311ea 0x2403186a90d5e 0x21fc0ed80fb12f6 0x7e62dc815702b6)) (q (w 0x7e60fc84491359 0x134407883a30dc1 0x143c1ea8353069a 0x2a843ab892b067e) (w 0x1c444eb81910dd2 0x100c0908c7f209a 0xabc24388f5041a 0x25a40ed897b10b2))))) (q (q (q (q (w 0x5640528061019e 0x1dfc3d0868110fe 0x4ec459899f00f6 0x1ee65982b106f6) (w 0x407a067c13f08bd 0x1c444e186e91c1e 0x48463f815f0d52 0x2e341bd813b02fe)) (q (w 0x83409f88f512f6 0x3ef405582fd12d2 0x1ee03d80cf0f42 0x21fa067cd811969) (w 0x3c603a80ad0316 0x1d5c54980cf0679 0xabc158820d07aa 0x360449583990556))) (q (q (w 0x83417640cf91ea 0x297c37482b10552 0x1e8443f871103f2 0x29405680ab01e2) (w 0xe6447a80cf00ea 0x29609f8d811256 0x36e412240cf8726 0x2a4c3ab80050602)) (q (w 0x26841c782f1067e 0xac409f88f5014a 0x33c0fc8cb3041a 0x3ef423e82ae814b) (w 0x29606781f9014a 0x7e4067cd2d0009 0x3ed405587a101e3 0x2ac0fd4191971a)))) (q (q (q (w 0x3a7c1468b8b1e76 0x3c40c88c5d0726 0x1ee078807a83b7 0x6a449582d11019) (w 0x32cc03d88350896 0x1ee07881db02fe 0x67c052811b1069 0x8944b48b5b11ea)) (q (w 0x1dfc15782fd0066 0x76c03d887f08de 0x40ea03dc0f10322 0x125c458860f15b2) (w 0x203449589bb035e 0x1741588db90026 0x255415782a90122 0xe641cb8d2d00f6))) (q (q (w 0x317411d887f0726 0x2ac4790405d9342 0x2440908b3e8123 0xe5c1788955035e) (w 0x268462e823b10fe 0x2bfc406820d11ea 0x2f9c003822f0482 0x2d02052c07b00ba)) (q (w 0x21640d180910242 0x2034052892b075e 0x834117824115fe 0x268411d887f00ba) (w 0x3174320807b12aa 0xbc45f388f50726 0xaa202ec007072e 0x26846da8d81043e)))))) (q (q (q (q (q (w 0x24ac65a8b868123 0xe6441a81130122 0xe4c62e88f510fe 0x2461cb82f117ce) (w 0x3a7a052c0a71715 0x24405380a5171a 0x31741c9805d147e 0x3a7a02ec005072e)) (q (w 0xe3c16382cd06c2 0x24681c89b51d46 0xfc2052c2e71385 0x1c4c4b48a6f080e) (w 0x25ec47a81890cfa 0x429403a89ad16b2 0x4c416684691a92 0x1ec4aa8091014a))) (q (q (w 0x21fc267813b04d2 0xec435489c28123 0x2441688ea312f6 0x9a4224805c8123) (w 0x287c08984ca81e3 0x26ec6cd87c9106a 0x2b9c84441918ba6 0xd9c00a908883b7)) (q (w 0x76c23181910ba2 0x3a8c158807b12aa 0x19ec4e588f5101a 0x19ec3418d5b04d2) (w 0xc040ed419190fe 0x3a8c4d080130966 0x4ca0edc0f10712 0x24ac0d78c99088a)))) (q (q (q (w 0x26ec02b83011b72 0x255409d89a103b6 0x3c41c48ea301f6 0x9a403d880d10fe) (w 0x29c04b80310322 0x3ec75187a1054a 0xc607880590712 0x15e49581af102d)) (q (w 0x32cc15884bd1b6a 0x1d443f80b104fa 0x16409d807b1342 0xc41c7839901e2) (w 0x1dfa07dc80d04d2 0x24470a4133814e 0x25c3d081570123 0x9a403d805901f6))) (q (q (w 0x24207dc0f10266 0x16404b82d5223a 0x3c4099826900f6 0xb4c02b409181f6) (w 0x203413e8cb30562 0x1ec03a80fb0122 0xc41c783990276 0x3c4099887f04d2)) (q (w 0x18c51f89748063 0x40ea006c00d0012 0x15cc5f240318062 0x2465fe811880af) (w 0xd22078c4191039 0x3ee16382cd1192 0x204a099d0ff0fd9 0x4ce09981c1035e))))) (q (q (q (q (w 0x249a0c8c67f0031 0x101423a41db8796 0x415c16b908083f3 0x20416e87f483f7) (w 0xec41e188fd1b76 0x52112c6a5043f 0x73c3fa422785fa 0x89c47e88650102)) (q (w 0x1fd4839902e8453 0x87c47e88650102 0x4f40468224846f 0x8a411b83e30492) (w 0x7ea046c177043e 0xdec04688b90d52 0x7ee56f8004811b 0x1210fc6670009))) (q (q (w 0x195c00242258cca 0x8de2d080048453 0x1211cca3f0009 0x194c002423b8c9e) (w 0x91633180048483 0x12124c4d70009 0x190434342518caa 0x996326800484af)) (q (w 0x1213fc3070009 0x5c4002429198b2 0x3f607e800482e3 0x12151cd390009) (w 0x447c00242a5a236 0xaae6548004854f 0x120f9c1f30009 0x86c00242338466)))) (q (q (q (w 0x3b607680048437 0x12165c2f50009 0x105c00242d7881a 0xbb621d800485cf) (w 0x1217ac4310009 0x1f8c0024301a116 0x4d609a8004860f 0x1fda002c1910009)) (q (w 0xd5c1a141919fc2 0x9ec51243099a6e 0xc8e850898a84f7 0x130a0b7c2d302dd) (w 0x448c1c94327815a 0x9ac66c42a38546 0x25ea003c0070142 0x632050c96d0a42))) (q (q (w 0x71420c426b9562 0x6560ca8bc6865b 0x239a1a0c0790231 0x15ec543883f0372) (w 0x72c69b434991d6 0x6e443188dd107e 0x72e47581ad038a 0x44a429c80151a6d)) (q (w 0x68446e87f310c6 0x15dc41f81b7036a 0x20641a481cb11ce 0x167411441cb91d6) (w 0x17541f38a4b00d2 0x3b44768e67080e 0x6400a860f0892 0x2f0427c84f10522))))))) (q (q (q (q (q (q (w 0x238447888f50912 0x166466b8c11196e 0x239c7c48f870202 0x6840dc88dd10c6) (w 0x67c475883f036e 0x34da034c8190396 0x406034819f2166 0xcbc1e2835f0da1)) (q (w 0x6b40d588e711ba 0x2064034810110c6 0x1a60e5819f11d6 0x4060348e690fe5) (w 0x224368869f0779 0x20640e188e7078a 0x1a43f981cb033e 0x2372044c10118be))) (q (q (w 0x1a43f9808916da 0x20fc0da88188113 0x34f403487f30112 0x2260eb8f4c80d3) (w 0x5446e8cb50759 0x236c35488f70aee 0x1a44318bb10d6e 0x3afc00c881911ea)) (q (w 0x7348598d3a8203 0xbf447281011a6e 0x7641cf410183be 0x7661d782d68397) (w 0xb5e85780652075 0x21621a4c4490d59 0x41da1a9c92b0816 0x5f485d8fd3038e)))) (q (q (q (w 0x7fc10282d9204e 0x187c06942d9840e 0x28e416c834886bf 0xb660cf8aef06d6) (w 0xb6616c82db06bd 0x42ba1a4c5730801 0xd24682805f02d6 0x91457782d90aee)) (q (w 0x187c10386d30d9e 0x2f7c31e42d9833e 0x187c10382910693 0xee41e1828d066a) (w 0x3c216cc1df05b2 0x187c1b8435f838a 0xd5c12643638792 0xbf488790af0032))) (q (q (w 0x155c16c836b8666 0x1b3c32c86d30aee 0xd8c81d861f0792 0x1841ca8fd286ef) (w 0x128c73c8a690b16 0xf5c15e875f0912 0xe3c85d437986ae 0xd341d4437986f2)) (q (w 0x3f8c7d883d70d6e 0x174c2df87b30ec2 0x37f44aa84a30c72 0x26b44c5880d1dee) (w 0x267c459892b12f6 0x7ec2ce823b06f2 0x409c21f811916d6 0x14cc15882db0592))))) (q (q (q (q (w 0xccc35d8377043a 0x9cc10381ff040a 0xb9c1b1816305b2 0x196436985770aae) (w 0x2f430f83c90d9e 0x7ee199866c817b 0x2c92139c32310b1 0x1a3a16dc1ff04be)) (q (w 0x174c191c357184e 0xd0c51a90bb1bfe 0xd361bd81fb05b2 0x13f42be885f1469) (w 0xd3414686d30d9e 0xd3605e861f06f6 0xc8a1b1c36b2075 0x1b4c488828d1912))) (q (q (w 0xc8e16c861f1d62 0x13f42be846505ad 0x187c51a83b90d9e 0xc8c0fd80bd05b2) (w 0xa34356436b869a 0x91457383778892 0xc8c1b5885f0afa 0x42ba122c34d017a)) (q (w 0x1b3c27e857d10be 0x91447c83b90da6 0xd340fd80bd0c3e 0xddc639424583be) (w 0x9160ef82450cb2 0x81c0f086171469 0x7861bd824503be 0xd0c85d83090579)))) (q (q (q (w 0xdec0fd82d90666 0x78414686cf0cb2 0xa441038bdf0c3e 0xd220f0c2450c3e) (w 0x81c0f086d3051a 0x786122861f0522 0x19647228519182d 0x1b34488829311f2)) (q (w 0x187c14882071d62 0x2d7415e432383be 0x244414988f901ce 0x108c4f640e78c3e) (w 0x248c10a90af1bd2 0x1b3c32c80650693 0x357c08c80e70772 0x7841918a871736))) (q (q (w 0x187c1488bdf05b2 0xccc12281df040e 0x7ec0ef8b4d03f6 0x37a445e8a5a80cb) (w 0xf4c3ab903b13a6 0x24ac4d68ef7169a 0x357c08c80e700ca 0x81c5438bdf1736)) (q (w 0xc8c0ef861f0522 0xb640fd824503c2 0xd2485d40658666 0x357c08c86591256) (w 0x13f45ef8a871736 0xdc410386d30d9e 0x7ec30f80650732 0xf5c0968b6a81cf)))))) (q (q (q (q (q (w 0x409c2e989ad1dee 0x185c52d82bd0562 0x187c10381ff040a 0x196416c80e705ae) (w 0x2a1c5cd8d5f0232 0x1b4c36784fd17be 0x1941cc8371040e 0x2d340fd83330c3e)) (q (w 0x1941cc837103f6 0x217c1b140e78c3e 0x196427e80e70afa 0x1b4c36783710aae) (w 0x2f40fd80650732 0x872032c61f05b2 0x40cc74540bd85a6 0x21c2073cdff15ce))) (q (q (w 0x43e2096c1f50d42 0x3c140cf812d078a 0x7d60e2841c83c3 0x3c40fa8e851239) (w 0x7d60da884c81e3 0x69e42581a712d9 0x237449180d51039 0x2d3a0fdc9271256)) (q (w 0x1d2409342059cb2 0xaf65148946848b 0x22e216bc35707a5 0x23453a42d9a08a) (w 0x12fc24482b115ea 0xfe410481d51cf6 0x77c2da82070406 0x2364a5811904aa)))) (q (q (q (w 0x46410a8b491055 0x3fec353899500da 0xbf43b780190baa 0x16d42d883330892) (w 0x80c45c81df1342 0x23aa191c209040e 0x232191c323027e 0x5a4303806d087e)) (q (w 0x3fec3538449132a 0x80c45c85b50b62 0x26640848209040e 0x1cd4512408d8646) (w 0x46480c82b9221a 0x241c09e806d1b96 0x95408486b71332 0xff42d886070f86))) (q (q (w 0x16dc367839903be 0x1dbc04689710b6a 0x82410182070892 0x1b6883813f11d6) (w 0x2264475827105ad 0x77c17e813f1342 0x6fc54f85570732 0x16dc36783bb109e)) (q (w 0x372c03689810b6a 0x8241018331027a 0x81c10182d9040e 0x1754509406d8412) (w 0x2912046c215080e 0x2aa434941098216 0x249a0b4c50b027b 0x1b40ec42038366))))) (q (q (q (q (w 0x9615d802483b3 0x81e4008feb0b15 0x9205bc13f016d 0x1ffc4bb8b1b0362) (w 0x826098838e804b 0x43a05bc2fd016d 0x2ffc53d410f8f32 0xabc3f3846304d2)) (q (w 0x354401980351f52 0x165c0e981cd025e 0x12bc07c80ad0492 0x2dc27884f5095a) (w 0x9c60368a9109e6 0x2a442788a8514f5 0x104c85d42af80da 0x413c1a18c0920b2))) (q (q (w 0x12b4157819f0892 0x2dc27884f321a6 0x92400c82710232 0x2a157c06d1522) (w 0x1b40f987c10f96 0x9546bd81fa8017 0xe441cb82f30732 0x94c005811904a2)) (q (w 0x9c0ef83750bda 0x63c09784490066 0x13d425380f9033e 0x434c17581190872) (w 0x9c405b84f109e6 0x92400c84ad095e 0x165c03682af1522 0x1b454884f109e6)))) (q (q (q (w 0xce2898d288017 0x144c2cd81930909 0x2c2288bf50a22 0x3082005c13f016e) (w 0x283c228850b0912 0x13240858019025e 0x4be09f800b01f2 0x5a20c7c3fb09b5)) (q (w 0x262c4f0819386b6 0x283c4738827130e 0x132408581df025e 0x7ce09f80190016) (w 0x2de40ef812f1b25 0x136c22484f503e6 0x113c07c8de70016 0x4fc07c8d51031e))) (q (q (w 0x144c5fa412f8a2a 0x18a0c7c13f006a 0x7b40f88d610c1a 0x121a0f9c12f01f2) (w 0x2dc097818f0146 0x7cc05484868147 0x63c09780b70146 0x1e5c68c8dce8147)) (q (w 0x430c4508397113a 0x28c0f68d610016 0x64a097c0b701f2 0x63e4bb897b0baa) (w 0x85408c82d11a81 0x9cc2aa4193867a 0x64c1ad834302aa 0x1e343a8813b031e))))))))) (q (q (q (q (q (q (q (q (w 0x63e28587850f26 0x64e82c80f51b49 0x3d682780f51cad 0x77c507818f0325) (w 0x7d20c7c0f50962 0x29ec40781550386 0x3d40c78b0f16f2 0xcd207ac19f0332)) (q (w 0x63e85580f11e5e 0x136c22784f501ea 0x1a400584c90216 0x6405488c70146) (w 0x4a46f3843f027e 0x37422480f9016e 0x2a401a8451090e 0x3542005c0b7025e))) (q (q (w 0x28c0cf813f0066 0x8f2005c0b70016 0x1b4111403380da 0x1b454240a38bae) (w 0x2de0368a908153 0x2f1207ac06d17bd 0x1b45a940f980da 0x64e03687ee825f)) (q (w 0x36d20f9c06d1b71 0x1b425a41f580da 0x88e0368e4483f7 0x3bb211ec06d1f9d) (w 0x1b4152424980da 0x9c60368b4e84a7 0x335a139c06d1fe9 0x1b453942a580da)))) (q (q (q (w 0xaee036853e855f 0x8aa16cc06d0949 0x1b40f5422b80da 0x156036805483d7) (w 0xd1a066c06d0199 0x1b412342eb80da 0x14e0368052848f 0x1052009c06d0025)) (q (w 0x1b414c432380da 0xcc603684b68533 0xc02037c06d00dd 0x1b410c430180da) (w 0x876036821c8433 0x65202bc06d00ad 0x1b4044419580da 0x2f603680bc8113))) (q (q (w 0x12aa036c06d0409 0xec40b742058236 0x4e20b7c2d307ca 0xd1e22a81370856) (w 0x36620fcc1f908ed 0x207a1a4c9310242 0x1aa4499434d8236 0x1adc49943639282)) (q (w 0xac41cc821c86d7 0xd5c1eb82d706e3 0xdae1b588fa86eb 0x12c425682d32155) (w 0x66c3aa84511c52 0xdde056819f0192 0x12b42938c231269 0x42c228881f0912))))) (q (q (q (q (w 0xfa4064819b0eaa 0x24521bcc377015a 0x18fc15882d307ae 0x163434984890ba6) (w 0x2a9c3b087990fa6 0xfa429085090f1a 0x2a9c1c5439187da 0x74c40f89150186)) (q (w 0xde41c88935095a 0x1c0ef893f06ee 0xdde224833307d2 0x288447d8d2b1265) (w 0xfb41f4801100ea 0xde6510836a8023 0x245449a82d30125 0x27c3fc81af0362))) (q (q (w 0x834008819f06f2 0x1e3450f87511dfa 0xddc43481211b32 0x1aac4a040119262) (w 0x174c5108a5b11f6 0x16f410680750912 0x285c19e847908e6 0x1e343c4875114de)) (q (w 0xfbc1f583e91b32 0x24bc1a68449126e 0x4617e89310022 0x1fe44348f2f1089) (w 0x24d40e381b3037e 0x24fc1ba819f14c2 0x11c47a4822b025e 0x250468c89150ec2)))) (q (q (q (w 0xbc41b589330d52 0x170c3d987510672 0x230410a83e907de 0x24e22489370022) (w 0x11cc24488970411 0xfac5b58093125e 0xdac17887b10ef6 0x25043d987510672)) (q (w 0x8542e189330d52 0x4446083e907de 0x1fe2049c449126e 0x245449782b70506) (w 0x87424483b108e6 0x95414d82b11f0a 0x1aa44a086130126 0x1bbc3bd836b1266))) (q (q (w 0x8542e187b30f62 0xfac1f480111182 0x46224893707de 0x77c49f835b103d) (w 0x24fa008cff70022 0x11240ef89370f16 0x2922049c3ef07d2 0x28941cc8255163a)) (q (w 0x1d843778751221a 0xfa410a878b0f66 0x4449d82b907de 0x112449b412f86ae) (w 0x24540ef893f025e 0x89c1b1412f9182 0x24fa097c36b025e 0x1efc31781df0baa)))))) (q (q (q (q (q (w 0x170c67e89d30912 0x3364158820d006e 0x24e41348b711442 0x24cc35b88fb0d66) (w 0x24dc19983ef07d2 0x4bc05680111276 0x1e2450b8092837f 0xbf40df88690692)) (q (w 0x21a2049c0111276 0x4bc1a48d990212 0x11cc49a84970ff2 0xfa43bd8c7d1392) (w 0x24bc008893b07d6 0xbd2008c2fd0126 0x1c053875502b6 0x1ddc550834910d2))) (q (q (w 0xfac510807508f2 0x24c497812f0666 0x170c10682fd06d6 0xfa41f780110f62) (w 0x462248ff7126e 0x46008813f11bd 0x62a02bc0570b29 0x1d8450f83d70072)) (q (w 0x263400a891c8073 0x42605b83188127 0x216042814b0311 0x55c1bd8dcf14f9) (w 0x494540412f82b2 0x11a411741258252 0x9c20dfc1191442 0x9a42348ded18ba)))) (q (q (q (w 0x8be14382488413 0x219a0ffc1ff04c1 0x4cc40e87f70352 0x98616681188267) (w 0x1aa472b822d1319 0xbcc55e88f68507 0x62143c6a91cae 0xf44496429b8a42)) (q (w 0xaa41cc82bb0562 0x3a24134838f137a 0x1a4c10682f10232 0x1f4c102833b050e) (w 0x1e3455387610ea2 0x39f429380c30236 0x29ec7cf82fd12d6 0x270c1ad833312fa))) (q (q (w 0x91c0ef8287833e 0x3d0442d81b5101e 0x6d62248a7b033e 0x203c0298f2f050d) (w 0x24b40db81c110b6 0x29ec0cf8449036a 0x216c7a0892c836b 0x6d44c681b9038a)) (q (w 0x26406641b594f6 0x764143812f0882 0x1124496880f00a6 0x347c14181ab0352) (w 0xbf44b581b51102 0x67c4be8a7b1f3e 0x33621a8cc48133 0x78c0f490131145))))) (q (q (q (q (w 0x3360668298836b 0x31fc03a813b0411 0x6dc41841b99a36 0x279c34841c590aa) (w 0x28b4841858883b3 0xa0e10a8204848f 0xa1e6ce82271811 0x1b9214cc0110bb1)) (q (w 0x443d542cd8022 0xce600887688633 0x1b621a4c0111591 0x447bf434d8022) (w 0x476008811c86c7 0x22d21b5c0110b59 0x4429543778022 0xe4600884ec86f3))) (q (q (w 0x3aa11fc011047d 0x441f940eb8022 0x1460088050872b 0x13721a2c0110689) (w 0x441a3439d8022 0x4dc0b385888023 0x1c444eb87050f32 0xd54089863118d6)) (q (w 0x58c0b241678366 0x5060bf814082c7 0x19a0b2c177171d 0xc34104406782fe) (w 0x8e2918022861b 0x196c17c834d0691 0x156c1c842f98676 0x16242c68427002e)))) (q (q (q (w 0x1c1c5348139026e 0xcec622804d0e9e 0xd1e08981ad0f06 0x163400b814b0021) (w 0x4e40c38a530b12 0x6b4383871514d2 0x1c0463440118226 0x4dc07184ef020a)) (q (w 0xdda00bc315035a 0x7c2ad842505f2 0x294c2c4858d0296 0x1c244eb87a3030e) (w 0xcf418a80170e06 0x1f6c3a78b350d26 0x6b408983470022 0x17f46bc40118a62))) (q (q (w 0x5d407e81f1014e 0x255200bc15300e2 0x80c43d401f96ea 0x3f654a83d680e3) (w 0x4161ad81131889 0x214628811d0739 0x22dc4d1871514d2 0x3034008414b8aba)) (q (w 0x5d6294834882a7 0x80e62f83290749 0x3a8a05ac0b50231 0x1d2c19e42f9875e) (w 0x3b40e54329944a 0x72e864898281db 0x4621a3c8150231 0x26c408c4349813e))))))) (q (q (q (q (q (q (w 0x3ee07d8118869b 0x22a216ac2d50231 0x7b40be81251ae6 0x353c09481c91ae6) (w 0x3cfc86141259e7e 0x4940e487b51c06 0x4a600a8f9e824b 0x28d20bec3191c61)) (q (w 0x310c15541298252 0x9343d186590ea2 0xbf409441ed8b12 0x97e12f81188253) (w 0x324a155c5571971 0x14461143198912 0x30f435f824c80a3 0x1f4a126c3651ffe))) (q (q (w 0x3321b2c7dd172e 0x6e408c4237846e 0xe7689281188723 0x46403c89d90371) (w 0x6e6104811880f3 0x3aa104c129215d 0x3ae38387150eae 0xb160bb82c503fd)) (q (w 0xb6a1cfc9ff12d9 0x78c15042c98592 0xb1c0ff42db83ca 0x8941e38ae6858f) (w 0xf4c1618190844b 0x49c4aa419187aa 0x1af468d43a39c62 0x82c16687a8874b)))) (q (q (q (w 0x1aa40d7892c8417 0x4440d41af901e 0x273c1658dba859b 0x15dc0eb8d348597) (w 0xeb6061881c8753 0xec624585690b15 0x1b9c1a2c3790689 0x26ea1aec3b106ba)) (q (w 0x22aa1bcc1270746 0x1ba0f1c1e30dea 0x32c4349406f83ae 0x1d744f98b091d86) (w 0xe8e2ea83d30eb6 0x107a10dc2210435 0xcc0eb81fb17d6 0x4fc46d41fb8aee))) (q (q (w 0x49c3d1876106ea 0x29ec51a82fd1e36 0x86c16542218686 0x28d411089030aee) (w 0xa4c166422194f6 0x24140b1813f11b6 0x58e1a189011116 0x1d741cc8b091731)) (q (w 0x1a1414983d70746 0xd0c01987f50586 0x29ec2bb844920b2 0x48472780c68067) (w 0x3c6c09f88db0526 0x58c48185770066 0x15342a88221029a 0xd0c0a08a7b1202))))) (q (q (q (q (w 0x3ff41848b88818f 0xdfc17e813f07b2 0x31e06386b70706 0x61a0a6ca6f18b5) (w 0xdd43ab89d71c46 0x29a40be416391b6 0x1d7c294852d1612 0x175416b8c330eba)) (q (w 0x59c008417d8926 0x222c482881b20de 0x127c81640119222 0x236c008890082cf) (w 0x18c41088c6a8023 0x222c482881b022e 0x175446d80331082 0x58c48680111206))) (q (q (w 0x4fc1498911146a 0x244c1b980c71212 0x345c1eb40118892 0x27cc3ab831109ce) (w 0x48438889d70636 0x4478d8c7f1f66 0xa4c0b1890d0baa 0x242451a813f11b6)) (q (w 0x241444589111226 0x4606383730892 0x184c52d843303a9 0x45e1b286928067) (w 0xc241188aaf0635 0x4409f86b71a6e 0x25c08c4011818e 0x460a88010812f)))) (q (q (q (w 0x12b463887e50165 0x4600890ba8167 0x42ec00881ab209d 0x3a2c142821c8023) (w 0x2552063cfb716d6 0x12bc1984151a196 0x206a0b1c09f1f12 0x1c2a0d4c7f50352)) (q (w 0x636135818d0702 0x429c4418cad1edd 0x3c6c7fe87ff0142 0x17541e282fd1ec6) (w 0x302453d81410686 0x77c224817720b2 0x5dc1cf83d90d6e 0x127c08390768423))) (q (q (w 0x283420184892206 0x3c6c7fe80a1189e 0x77c0bb8c0905fa 0x1adc10888e512da) (w 0x7a4105410782ee 0x17544ef82a083d3 0x416460483431636 0x47e08f818303d2)) (q (w 0x21c3a681e91ca1 0x2c6c59585d5067e 0x47c82c8c090686 0x5240a38383070a) (w 0x47e35b86b10bea 0x7a20a3c17705d1 0x16fc043808305ee 0x2c6c2ea818d067e)))))) (q (q (q (q (q (w 0x2ed482c8c090686 0x51c0c387110dd2 0x4a42fa8177023e 0x1ac422481070232) (w 0x41e0bb8d370d6e 0x4b2022c4490089 0x47e0cf8f13078a 0x1aac0bf87e920be)) (q (w 0x52608381ad0362 0x52408c8b2b008d 0x16c090844902fe 0x6040bb806905fa) (w 0xe7c1c28383020e 0x1fa408f897c808f 0x5260bf81b1035a 0x524786811f1d2d))) (q (q (w 0x1124012414982fe 0x1a417e805b0242 0x1aac0a4811902ee 0x2be2012c1070d6e) (w 0x1214201850d15da 0x2841e282e705b2 0x302453d8343034e 0x63403a808b1042)) (q (w 0x6b40128045042a 0x1a417e805b0242 0x46402381df02ee 0x41c35b86ab0292) (w 0x27c25d40259fa6 0xf1405e40478962 0x4a453d8141020f 0x5dc7fe4149804a)))) (q (q (q (w 0x12243d6418385fa 0x29ec1a186130c7a 0x60c0c389d70f32 0xb4c17e8f1b0292) (w 0x52601281290d6e 0x89406982df20d9 0x5040328613078a 0x34e0bb8d3714f6)) (q (w 0x1dc44882150319 0x22c0c6414182fe 0x1adc69b901b1636 0x4640a3844902ee) (w 0x94094814901a6 0x63403a84c0834f 0x3c6c69b8b1b0142 0x51c0c381a705fa))) (q (q (w 0x5dc0a4811901a6 0x4a435b81df0892 0x47c41b40a1804a 0x6c4355817f0fd2) (w 0x34e7e980a1035a 0xe0c1c28b2b0089 0xbf402d81210302 0x5dc7e980a100d2)) (q (w 0x502022c0d30232 0x484224817f03c2 0x28403482fd00b6 0x34c08c81771fa6) (w 0x452022c045004a 0x29ec83b80d38c26 0x3f4c05081b1008a 0x39c2012c0250252))))) (q (q (q (q (w 0x286012804582ee 0xcfc19e830f06ed 0x1360268215010e 0x54a08ac2fd1e35) (w 0x241440d906f06b6 0x62a08fc9111116 0x287c3a88187009a 0x240c08f8900809b)) (q (w 0x5dc46d80a103be 0x15441454025804a 0x13341ad81690d26 0xbf478d89011036) (w 0x24442ea817711b6 0x2434022890903be 0x4f406140458892 0x206c266835b0143))) (q (q (w 0x47e2038f1b1222 0x112448482fd1e36 0x5060ef817711b6 0x2da208bc35b022d) (w 0x25344aa801f02a2 0x149c08a401f92a2 0x34dc0c1904f022e 0x175402286b702ee)) (q (w 0x302422490590686 0x5dc2bb80ec808b 0x4561ad869281db 0x3e1483683dd060d) (w 0x184c032821b01ee 0x5dc2568d3714f6 0x45e0ef8045004a 0x86c818830720d9)))) (q (q (q (w 0x29ec3098065019a 0x940bb81171a6e 0x502022c1df008a 0x242447e89110baa) (w 0x212a08bc1df0892 0x45c82786b70342 0x3b4022819f02c6 0x45e01281df14f6)) (q (w 0x41dc0d481a31585 0x29ec0768045022e 0x413a08bc02503be 0x46410a81419692) (w 0x30241a185d5022e 0xbf402d844920b2 0x45e0bb804500d2 0xa440ea8c7b0211))) (q (q (w 0x51e30981099a0a 0x94224811714f6 0x28d40ef8045033e 0x2f4c1218270804b) (w 0xb441568803016a 0x5a022c297013e 0x80c183832b01ba 0x317c1e281071626)) (q (w 0x58471481f5006a 0x1c0cd81651ad2 0x298c05680c9058a 0x5e0ef844902ee) (w 0x27e0648007200d 0x27413783210281 0x3c6c1a19079008a 0x28d4224905905fa)))))))) (q (q (q (q (q (q (w 0x462022c0251c7e 0x11483b8017212e 0x148422490590baa 0x38fc51a82fd1e36) (w 0x1161a18fd3004a 0x2b9c0738cbd2061 0x34c00b80c70246 0x38fc0228c0900ca)) (q (w 0x5e53d8025146a 0x27c1698e290335 0x1612022c177015a 0x5c69b40b58912) (w 0x38041f3401782ee 0xf92064c17705a6 0xb4c0648bd3045e 0x960128e3e8193))) (q (q (w 0x4dc19d80e50901 0x1d4414140d389c2 0xb9482740dd8f1a 0x5c80d8c0920b2) (w 0x3962248fd30686 0x2b9c81882df21f9 0x41e30980cd0246 0x423c244811b1845)) (q (w 0x2a6c06141179876 0x46484781418506 0x3ebc29081170192 0x11240128077207e) (w 0x41c17e8f1b03be 0x41c786801701ca 0x5e51a801701ca 0x5c03bc1771a6d)))) (q (q (q (w 0x244415f8908802f 0x413a064c81b0fea 0x1adc4bd90591992 0x5c0e782870192) (w 0x41da064c0250892 0x73c0648287093e 0x3260ef8017004a 0x2cd2028c40700a1)) (q (w 0x26b41ad811b01a6 0x6d40288317105a 0x2a9c4e989f3003e 0x1e643cd87090ea2) (w 0x3c6c507858d0f46 0x3247e9401f85fa 0x1b4051832680a3 0xefc7c291051bfe))) (q (q (w 0x1b606380bd05a6 0x28e1a18115209d 0x2f640d81151221 0x1e6c2e989f30145) (w 0x155c1ee85891bfe 0xd9c5bc8ae7141e 0x19412c806d0246 0x5c01281cf00a2)) (q (w 0x5e7e9812914f6 0x14604f8c9714c5 0xa1c82780d50685 0x46482c8f1b042a) (w 0x74c0bb80ed00a2 0x28a036c2fd004a 0x30c2ea8aa70fa6 0x413c1a184070a4e))))) (q (q (q (q (w 0x416478d82872036 0x5c17e806d0147 0x32653d81df146a 0x184c01281d30211) (w 0x32400b8a3501a7 0x66a064c1df14f6 0x9a408c40e5806a 0x2ae055811881db)) (q (w 0x462053c0a70231 0xb3c08c41098552 0x45e1698118822b 0x46204dc09b0231) (w 0x2d2c08c40ad815a 0x54e5e781188293 0x4620b1cb8b0231 0x336408c416595b2))) (q (q (w 0x5fe6b1811882d3 0x4620c0c1f30231 0x32cc08c41839c56 0x68670a8118831b) (w 0x4620d1ca210231 0x328408c41a795b6 0x6c667e81188353 0x4620dacee30231)) (q (w 0xa5c64741e19f7a 0x7d6391811883e7 0x462063c297018d 0x11ac08c420384a6) (w 0x84678981188417 0x2bd210ec297054d 0x3db408c4221852e 0x8be7948118844b)))) (q (q (q (w 0x462121c2971725 0xaec08c425384e2 0x5b60b6811884b3 0x4620bcc1790231) (w 0x93c08c42699d46 0x9ae7038118849f 0x46205fc0bf0231 0x9dc08c426f96e2)) (q (w 0x9de1a8811884e3 0x4620fbc1f70231 0x4c08c42858606 0xa1e63a81188027) (w 0x462145c30d0231 0xdb408c42a188ce 0xaa617a8118854f 0x462156c45f0231))) (q (q (w 0x86408c41bb8376 0xaee7d481188433 0x462016c02d0231 0xc408c405d80ba) (w 0x1ee03d81188063 0x462119c2330231 0xa5c07342bfa246 0xa5e164811881cf)) (q (w 0x462151c2a30231 0x5bc08c4007800e 0xe601c811882df 0x4620ffc1ff0231) (w 0xb1408c42c99b7a 0xb2e17c8118858b 0x462023c0470231 0xb1c08c409f813e)))))) (q (q (q (q (q (w 0x1160228118858f 0x16a028c0510231 0xac6c4405b85fa 0xf140b0402b81b2) (w 0x46611782a10422 0x3f4c83b81c3209d 0x67c0bb80070232 0x413a08cc025002e)) (q (w 0xd0c06acc0901aa 0x416400b805b042a 0x301208cca7b0232 0x2b9c073903105be) (w 0x41c02280c70246 0x9400b819f00ca 0x112451a8a7b0232 0x65c4498198802f))) (q (q (w 0x34da012c2fd033e 0x32200bc177002e 0x112403640458892 0x67c00b805501ee) (w 0x28c51a8a7b008a 0x34c53d404585fa 0x42200bc017008a 0x112400b4045822e)) (q (w 0x5e03b8a3503be 0x1b600b80111c7d 0x37ec8378a050179 0x36203bc903024a) (w 0x12247d681c90042 0x16243d682b11bf6 0x1f6c3b08a6907ae 0x6447f900f0fba)))) (q (q (q (w 0x240c0b387f500ee 0x5c199829311f2 0x2b448489110baa 0x8600b817b00da) (w 0x23e464882fd20fd 0x244400b83330526 0x2c24640848480ef 0x2cc450987d90806)) (q (w 0x16c0e388ff201e 0x85415c807705fa 0x23e414985d50042 0x240c484890d1222) (w 0x11c400b80110666 0x8600b90ba8023 0x72419d810b0335 0x41dc3ee884b0ea2))) (q (q (w 0x59c807839b06fa 0x1adc1ab85d51866 0x6482c89770a42 0x8400886b705fa) (w 0x3f4c03680ad0666 0x4162008c017066a 0xbf400c85211922 0x8460483570666)) (q (w 0x3f4a008cfd30022 0x840088077865a 0xb9440e40118686 0x248c48e8927122e) (w 0x3de482740a3802e 0x28c1ab901b20b2 0x283c05040bd8022 0x286203895b104e))))) (w 0x251c4f082fd12b6 0x28c1ab80bd1306 0x51cc090022 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932439),(2,1753174),(3,8671005642624014049326),(5,14161666199),(6,15705006227),(7,130568453148416927244681254),(8,74962256289213462907142199),(9,1085466478256726062),(10,139102583791803),(11,1581242),(12,14362787926),(13,106391228158818840012849184),(15,185597556991179317548780833023839484734988203330035744),(16,1523776),(17,31133418915283602346598425),(18,819742553691799585),(20,279803768576604373966018437152),(21,4726370954754116574936580775616654),(22,1058448726903808046),(24,1116995521522630702),(25,76473708761182573487063239),(28,1072106246840982281625681518614),(29,134702389682331),(30,299615645461810701747874029590),(32,1139540460647653546),(33,11437274089914821189654),(34,1085473624478236718),(35,8892262988718240047150),(36,86743637538542289527496718),(37,76473228853040000707387482),(38,8782565639842110285384908540207126),(40,4766935771844987998149641176842286),(41,1121520013012082833),(42,1139547610023583904),(43,76473192207307014848250063),(45,704545),(46,74961887160647514367918126),(47,15704752156),(49,1917106),(50,139104395567159),(51,12214067223),(52,12214255649),(53,1139514622124212257),(54,16644522142),(55,76473413581746696365514897),(56,8855301933377975492641),(59,123157785092129),(60,4766829272729370187430001906024479),(61,9150517408498549981230),(63,100949475365900790123454481),(66,10551947481160811274251),(68,123709554925713),(70,2454451367623817491130020786528303),(72,1058448728715903022),(73,8265105218154795892800),(74,8633918487047965851782),(75,79724190687278),(76,1134975279509544985),(77,87420906364974),(79,581901339336528359999671418926),(80,337597330710188201506945221574180274110519),(81,614090803521236676586074726432),(82,16913465464),(83,87420772081710),(84,1139534415280070816),(85,113809051148334),(86,113810124955694),(87,2398324455051618361358),(89,623996742093032377857737351310),(90,12987449133545797451801),(91,123709286916303),(92,14027415695),(95,1013416031379660846),(96,7600878292668978028559),(97,12618117929805699014681),(98,12618009843414642122777),(102,1139543212648317134),(103,102815746965651),(106,72542411910665356035153958),(107,299601136580988802734108131342),(109,36574175471421784959868953),(110,103669853607938883508887577),(111,1139513522008613021),(112,708186330525489717430808944659),(114,896304297448423559),(117,4784070647042639330752900292227786498428289034),(118,129205167022126),(120,123158188490785),(121,932351236409311377),(122,132506252378321),(123,1139543211977072800),(124,136904298930380),(125,475423383278327734429534240801),(126,36574286084320138245832736),(128,123707273224246),(129,36572404367797585294180384),(130,36572035410388216220696601),(132,96768433111086),(134,927847086958428193),(135,15200626076827051622417),(136,299616552525263421529146122272),(138,132503030800430),(139,132504104607790),(142,14351814606019314769930),(143,5030567476261316406662759031717943),(145,2007267),(147,12987052816778924843040),(148,1917121),(149,12987503189936136970272),(150,123155906789409),(151,1135009920971923590),(152,1139535512979595432),(153,105563720646689),(154,1139540463869198506),(158,1544801199621603384),(159,183),(160,36573806464473370882072601),(161,1916979),(162,70728764773683100475908128),(163,76473708761182573487202464),(164,8486322022507198136366),(165,583966414772609378673503750622413647503383),(166,128452537762139101943423050),(167,10551893420373096783894),(168,1117005963258945614),(169,932356186828955694),(177,103915459821614),(178,1062978718233223214),(179,34155991763765507513384977),(180,8486322022506594091054),(181,128647222796317),(182,100066228879406),(183,8892384591956231323694),(184,1139542662825386197),(185,1139534414742806685),(186,117270269065098162682298440),(187,1581239),(188,510087819961663268276587773998),(190,11327987038224252927322762488613120337827724714016),(191,8634008580481258438702),(192,7121253958802983764014),(193,8892141388778313203742),(194,240188175866838093827227697166),(198,792727003308638254),(199,1008920128870670369),(200,6490985149463174689204974150713376),(201,98968060395688),(202,66801158357498784466034839),(206,6957173539756478022558477596229657),(208,8670987641421523140654),(209,1058448727910498350),(210,1139544861915750605),(211,932332544376094766),(212,1085460978416599086),(215,9298023783449013526559),(216,936862535235395630),(218,8375664084310824402990),(220,1058448727105191982),(221,9298240006267967332398),(222,85771571437601),(223,71032878246906565814698030),(226,1080949679992610849),(229,8486511185786645037089),(234,9150670557827942711496),(236,1400686012351053880),(237,886437612163876186140134916160),(239,249),(240,932338592495231022),(241,11142914320168420458531),(244,4206335084793312657414),(245,98967590600871),(246,22655884857133824088689103570467030568238435270678),(247,98416089710726),(248,124804368777350),(249,1053936882281472047),(250,720663361889591342),(251,8670987641421523394606),(252,55497297290311987246705503494408912910),(253,9335169517713907490961),(254,1117025214175879373),(255,8671005642625155178542),(257,846779545558401070),(258,11437526309087280939033),(259,106394770293986003725320208),(260,1916992),(261,1058467422225784878),(267,2515308503280075497716417898545186),(268,76170997641370311213563950),(269,9335169526511544574121),(270,8633918484298045898799),(271,16443416757),(272,7084346955458032042031),(273,1085491220020134100),(274,8597218666330316947502),(275,16980123835),(276,134155586912434),(277,9335174030111171772494),(278,436899197472727065),(279,720663361889640494),(280,100061598179351),(281,1139513520599121966),(282,8892393606853006991505),(283,1139543212648358094),(284,102816350814342),(285,16443531443),(286,6641602578040927518875),(287,20106885910746344471045829746059583510),(288,1859763),(289,70730646913613844368941103),(290,11474419802734741610528),(291,12987588777571517210712),(292,98967590625448),(293,511841506800300719987525046715560516452374),(294,309521583406453126157295681561),(295,9335137998013403193390),(296,1728691),(297,810742502202130478),(299,1117019165787865203),(300,8892389095555858694190),(301,138554170064950),(302,10994736881380184383498),(303,102815948431406),(304,97318121644078),(305,7084369466306188484638),(306,2007219),(307,614090803521236674385374011439),(308,1058449279075876910),(309,1085460428459401262),(310,138553498271835),(311,1058448728581586990),(312,932341891231440942),(313,6899893026069574566044),(315,6899793932026177134622),(316,138555110015096),(317,91277921235013572783104045),(318,927828394523099279),(319,12550824083),(320,98531328466168114862940166),(321,93696215596118192817561625),(322,7637758284318683316270),(323,792726452881645614),(324,9150593972440189042721),(325,71031734548761351438811182),(327,9150449851754554531870),(328,139104060448981),(330,9150666030035837517881),(331,8892366574258851520558),(332,164713781428663573040849659881202540732450),(333,963870383936381017),(334,5030631862445970944704149973303328),(337,846779544618713134),(338,1139534415279677585),(339,70730646882074902947684398),(340,8670811972445465002030),(341,849303335972392442862030487584),(342,8486434621845811585070),(343,1139543211977146528),(349,932341891030114350),(350,1008923978100318286),(351,842267148361449518),(352,5030631862445306370962464950312992),(354,1058472369222688814),(355,8671005642624953622574),(356,720663361621123118),(357,8670839012187721408558),(362,132503030603822),(363,11806461178467179749408),(364,116562259992721),(365,166029410197518),(368,8855364983772758269967),(371,139102516641949),(373,9335137985368885264541),(374,106115422920874),(377,1135033562148757543),(381,11289920815357093109778),(382,215),(383,128658295873575),(384,1139539363686392015),(386,5131994359914411147643331310567456),(387,139104060145845),(388,102266795728953),(389,604187585622731814663048880192),(396,596758430023418982762189094944),(397,19647258430245742634549270),(399,8855473096552094556231),(401,9187564045424532250829),(402,92919940833326),(404,255032575083620988169172074518),(406,123151812403233),(407,123708816728209),(408,8302030243050049241230),(411,911198830801286066893874798640),(412,1824012830304206920),(416,96722736381093845670412320),(417,1523832),(418,8276094665860160089348510792810521),(419,1085481321059459118),(420,113809185431598),(422,1085460978416574510),(425,1116998271174115361),(430,3925101312742167678799194081404364583195639833),(431,1008911876157349921),(432,12550840499),(433,14942074387581001416719),(435,1859799),(436,931005871429888218022766116918),(437,37480722275694266527842348),(439,911198831170329078187952701488),(440,1139543212646965297),(441,115),(442,792358098593123057195991621664),(444,871584749913088770774127009824),(453,1020135437826175645975857856537),(456,708172733762614003680923615263),(458,297135835857889432578000748568),(462,96720965417101575888158752),(464,123617277192009961460531234),(465,42041399453588977567467017059187490848),(466,26296202859673312393682958),(467,9298194926832661831741),(468,1139534414675681425),(470,103370241671758487270981687),(472,12987070831176561827872),(480,864777999538143265),(507,7261716728910819167369514036420638),(516,1116979574979878942),(519,15705006261),(525,579425459516324627911827079302),(527,9150598488137800417440),(535,1008911880251170880),(542,8855301933380123099169),(547,871584749544235018415329902624),(548,231),(552,114363102060679),(553,93469830922286),(556,299615645498780756036223762457),(557,15200626076826045120544),(561,1080969475833340048),(575,1116998271308333089),(584,1085473625619013777),(586,36573585072016539659739153),(588,1085491219214500000),(589,614090803336724210853124243600),(592,1058448728111824942),(596,103367622153040725921095702),(614,1117010367815032890),(617,16913350680),(618,9335065929973333475361),(620,9335169526511544508630),(651,109413622014098),(665,129206173704365),(673,2398324453952576544793),(689,138553498763357),(694,138548934877277),(727,206716307021912),(736,108202698242195238399959087),(739,936862535235395729),(815,13724936101522781667380),(820,121509860958363),(842,1139533863711998048),(850,1116998823077904544),(858,8486322025807008301102),(865,888878731603387024313852297264),(868,9150512907648506642489),(880,2312442300355490579888528234397714),(883,15089887040847405711394),(884,3449143),(885,34155991687204313848217632),(889,3285257),(898,3449113),(909,14647165183078376472610),(917,86871888756769),(924,3481903),(932,2892087),(944,3547457),(945,3318087),(946,29319845722928921377816598),(949,58035339135439730027274273),(954,24181431311140196295327758),(956,11437373169657520209951),(982,12987052816778589241376),(992,1139539913106481325),(1011,1053956125546889354),(1013,85771571175457),(1031,16912613392),(1053,11806208973589243494429),(1057,105563720744993),(1072,9335174030106943537182),(1099,1139543212648169641),(1106,1013430875927601309),(1129,57128644878783260614418486),(1191,15705161806),(1251,1080969473349263407),(1257,3383655),(1258,2941249),(1259,3383583),(1264,9150621011627119288416),(1265,1117019166458298457),(1266,8486047271590759768153),(1268,106394622792125094088638496),(1269,1058459725644046478),(1273,3449209),(1280,3383599),(1287,136354475982937),(1292,8302030242499689455758),(1295,3547423),(1298,11142297321521979711530),(1301,11806425149669892284448),(1304,702611024255623227),(1306,1917114),(1308,1008911880251637793),(1309,12987471686730588627024),(1310,1020099166546597742856454406176),(1313,1013423728900579470),(1319,1008911880251736097),(1321,10551974489564368805902),(1324,1013416029701980302),(1332,3514721),(1333,2892097),(1335,3481935),(1341,2064570),(1353,3383607),(1355,11843201539279130247199),(1356,19647073926779507122053142),(1358,195611453197918226425913270294),(1360,3449175),(1363,3383639),(1369,26599578080273431238426646),(1371,121509860958346),(1375,9150593972441799458873),(1378,932347937941610635),(1393,3383631),(1395,1139544862318485692),(1405,19647110820264355939139598),(1409,9150670557827942449320),(1412,3481969),(1420,1035877396009836583),(1421,1035927975893524519),(1441,7651115062),(1444,4464580488031405129753),(1451,13208332681418425950255),(1455,129207784136843),(1457,129207784038539),(1461,1139543212648317098),(1465,299615645646426766220542205984),(1468,1139544862318485724),(1471,128657693171867),(1482,1085481323139809415),(1489,1085491220020134095),(1490,1116992769119412278),(1496,117659959279639),(1498,3449191),(1508,13872496542762007986201),(1513,106115020226720),(1526,139104060383445),(1527,136351656190009),(1536,12986944727638752886809),(1540,16107651184),(1545,16926990841650492131688462),(1546,11806479192865420607517),(1559,131953878524016),(1561,36573843362462369485094944),(1565,1085481872358973600),(1573,1085491219147604103),(1576,12987052816778052313120),(1582,102816485294234),(1584,819754099772031030),(1587,74962293200719307437891782),(1588,1819518576525467666),(1591,1053956675907190982),(1597,1085492319867273425),(1598,3514711),(1599,10551929453568162258970),(1601,123709354016928),(1603,869297544366383261),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1621,1139544860908806301),(1626,136352328237113),(1628,849303339624973870246088081440),(1646,1013412731167154318),(1652,215421214094086426220741001247),(1653,1139516821147566234),(1656,1022419930287661190),(1661,932333094467485841),(1665,1139534415279677597),(1677,10551929453568162258958),(1682,72844864978737964850069660),(1690,1013430876330262673),(1691,12483739702),(1693,138550679658550),(1694,16912924726),(1699,869295894964723857),(1702,103366643761299),(1705,1008893188419747873),(1712,98416425255046),(1719,67707557569739948162424879),(1723,279794095952418218034696757270),(1729,8486511180284925698087),(1736,16913006656),(1737,16913268832),(1738,13825450062),(1739,16913121358),(1742,16913399920),(1743,255042247670909129261354000398),(1744,12617969311018801094687),(1745,255035295166715121084143968278),(1746,16913317990),(1749,26296202859679909463449614),(1750,16912728094),(1752,7600923336362504347663),(1765,864790096045736000),(1769,69520872336584250657857686),(1770,1013397337870090382),(1771,15235178663),(1772,8486466157489234174016),(1780,1139539913509134509),(1784,8264857502583775559738),(1797,9335151511563211866284),(1807,1135030814645682332),(1816,12987016787981905813536),(1818,8855473083357954695207),(1822,15704768542),(1834,8892344068353730928655),(1835,2064408),(1842,8855364996965891448886),(1846,7600878300365559554063),(1854,9298194954321929101383),(1855,138554170409056),(1867,123155906691105),(1874,7600770212331275804806),(1883,124806650757288),(1887,1117010367546597430),(1889,13872496542763753201720),(1900,138554169868318),(1901,13208413754460270772262),(1902,1085495068646301872),(1904,8486430102296889712670),(1906,1139513522210095258),(1908,6641602578040792817697),(1909,8265069192108837552161),(1911,8486430115490425069607),(1915,9150620988537844391975),(1916,1085495067438088337),(1922,123158188507169),(1923,26296534901072137126412313),(1927,2398328957001978265617),(1928,1035914782559445025),(1930,279794095952431733781381193750),(1945,1013413282802032797),(1952,106115422740637),(1960,13577312602188029632529),(1966,10588940058399664103456),(1967,11437733493362508881970),(1986,1139543212648169648),(1999,2064618),(2001,1135043453593067613),(2002,8486213928416270622745),(2003,14206428078128464511811598),(2005,106114751733806),(2009,26296202859679909463449626),(2012,108202661326189092844003375),(2013,842268248410013742),(2017,26296534923593984359268377),(2020,279800745413397015364444094489),(2024,86871888846983),(2025,15033909344),(2041,16108044400),(2046,963870381855465495),(2054,138554573144176),(2055,113643491624268673533354039),(2056,15704965174),(2061,13825949774),(2062,5756041752418271895585),(2065,864776896872423488),(2077,16644915320),(2078,15705358438),(2083,869297544030847121),(2086,16926990787607296603275286),(2087,1523736),(2092,15436562534),(2093,1916952),(2107,12483428368),(2129,1035945570160394329),(2132,299615645461891771488432029721),(2133,123158188392481),(2134,74960522092585459152912544),(2137,1139513520800653469),(2141,12886425664),(2147,1917111),(2150,7896026206101379858571),(2159,38219483530618670629929661365341126678),(2160,1134975279509528599),(2164,85767947296801),(2170,1008911880251195425),(2171,1085466478122246234),(2180,8855364983771751915550),(2183,15705309280),(2187,11807033199941621514272),(2188,8486322008206566809616),(2192,86441110935733452277014553),(2195,72544035498842526474166311),(2197,2292130182306663800595177550299156),(2200,2454367173192523396179511424000022),(2206,4665484102188652763256395961466894),(2207,255039526444008785631066185750),(2220,12986944727088460570656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261c4a389e10141 0x841ab832d1306 0x4405182fd00b6 0x2554249801e8143) (w 0x4435b89bb1316 0x284488833306e6 0x284495898b065a 0xc643d64011802e)) (q (w 0x647e9801f8a42 0xd5c309833305fa 0x841ba875f14d2 0x3ee44a340118022) (w 0x4600883428143 0x12c404e80330909 0x8403b80108067 0x18040a9401194f6))) (q (q (w 0x2dc01a814917da 0x2b468181731baa 0xeb203bc1cd013e 0xcc42cc40a39bb2) (w 0x320c0fe857e816f 0x413a05ec4ad0b32 0x642038cb90186 0x406c85d90590612)) (q (w 0x15dc03b851905fa 0x31e19980171a06 0x32606185270279 0x27cc34982fd0999) (w 0x175416183d70eb6 0x34e484890d0fea 0x413c2ea85271865 0x416435b8a311812)))) (q (q (q (w 0x74406982fd0032 0x1b4063833300a2 0x34e01083570022 0x175417e811f0031) (w 0xccc484890d11fa 0xa947a8907681b3 0x30cc3ae85191612 0x212c2ea839b1076)) (q (w 0xd5c063901b1812 0x8406980d90d6e 0x31e82c806d0022 0x3a448681e91db5) (w 0xcf41c0801d009e 0x8545128103053e 0x1d5c4e98a931402 0x3a00ec35707ae))) (q (q (w 0x30bc2ea8a2b0ec2 0x7415c8c08801f 0xd5c2fa8215001e 0x3e06390590042) (w 0x149c00ec2fd0031 0xa4407a8c93209e 0x3c30990bb0612 0x3e0088333002e)) (q (w 0x29ea00bc4070191 0x1dc028400f801e 0x175400b904e809f 0x302480d905906ae) (w 0x67c027805b0042 0xccc008806d001e 0x44007819f028e 0x416410a80d48043))))) (q (q (q (q (w 0x51c007802100b6 0x3e007819f0022 0x4604e84af016d 0xadc24c84bf1009) (w 0x3c53d40218562 0x12fc24c400f8686 0x4cc1978842809f 0x3a028c4d501f2)) (q (w 0xb54023400f83be 0x3e224800e808f 0x7e1ba8a6b003d 0x62036c4b10b8d) (w 0xce43e6407786f2 0x31e04d90aa816f 0x2292007c00f1469 0x67c3f5849b0aee))) (q (q (w 0xac2e340c985fa 0xae04e8ef90962 0x1262036c40300d9 0x1f9a069c4bf05aa) (w 0x3c69b40d58836 0x4cc1d48842801f 0x11c4191822a81b3 0x3a601482c081cf)) (q (w 0x4ca07ac1c5124d 0xec41a240d381a6 0x3e09f800e81f3 0x3a083c4bf083d) (w 0x89c007410b86f6 0xa5403c89648233 0xf3c47882fd10f6 0xd84007411f801e)))) (q (q (q (w 0x4f61d5800e824b 0x3a0a3c3b5001d 0x3b400741498766 0x54e11c800e81db) (w 0x3a0aec15d001d 0xe240074161871a 0x5660ac800e82e7 0x3a0aac155001d)) (q (w 0xebc007415b82b6 0x55e0ab800e82f7 0x3a0e1c38f001d 0xeec00741c58726) (w 0x7361cb800e838f 0xbea0fec10b04b9 0x97c00742118216 0x8ae13f800e844f))) (q (q (w 0x3a11cc387001d 0xedc007425d8772 0x9fe643800e84bf 0x3a149c7c1001d) (w 0x3374007416582ca 0xa7e469800e852b 0x3a067c0cf001d 0x33ac00742a19a9a)) (q (w 0xb360858df08587 0x3a0d0c1a1001d 0x3eec00741a38346 0xb46772800e859f) (w 0x3a0dac1b5001d 0x1dac00742d3a08e 0xb96678800e85bf 0x3a174cf33001d)))))) (q (q (q (q (q (w 0x80c00742f5873a 0x82e105800e8407 0x3a17bcf41001d 0x9cc007421d843a) (w 0x246048800e84e7 0x3a020c041001d 0x5e4007425984b2 0x9a6134800e82f3)) (q (w 0x3a127c24f001d 0xd0400742f98942 0x92e085824a85f7 0x3a098c131001d) (w 0x9bc00743039bd2 0xc2608586e084df 0x67206fc0df001d 0x254007419d8216))) (q (q (w 0x9de13b800e812b 0x3a0fbc1f7001d 0x1ac007430d881e 0xa2e145800e80d7) (w 0x3a187ccab001d 0xbb400743118922 0xaa6154800e85db 0x3a156c2ad001d)) (q (w 0x86400741bb8376 0xb6016800e8433 0x3a00ac015001d 0x174007400d801a) (w 0xc5e62e800e80bb 0x3a018c031001d 0x42cc007407b80f6 0x8ce119800e8633)))) (q (q (q (w 0x3a15fc2bf001d 0xa8c0074297852e 0xc86562800e8547 0x3a0b7c16f001d) (w 0x4bc00740938126 0x6fe0df800e825f 0x3a0dcc1b9001d 0xb2c00743238722)) (q (w 0x3e03c800e8597 0x94a026c10b0099 0x42e167807988a6 0x9c2129c261050d) (w 0x31fc4334271822a 0x1d8450f83d511ba 0x318403a80d6850f 0xac403c81831b96))) (q (q (w 0x3c1206bc115022e 0xdc3f3416f82de 0xaee05582bb0307 0x48480780390fb9) (w 0xd5c00285d5064a 0xbf481e82bf0492 0x3fcc80882091c7a 0x3b4113800d061a)) (q (w 0x80a01cc0ed2076 0x28e411981c704a6 0x443a129c119149e 0xe612980ed0072) (w 0xa1412e832503d5 0xc5c0e281cd03de 0x7ae1568039019e 0x12129c24103ed))))) (q (q (q (q (w 0x38f417e835719d2 0x249a002d0110412 0x94c002411f823e 0xe6402e81eb04a7) (w 0xb0c52781cd05e2 0x97418b81c704e6 0x3e7a01cc039038a 0x42a0f5c03901da)) (q (w 0xc5c0e681ef0156 0x9040dd410b819e 0x73401c8f9f03df 0x584031403983d6) (w 0x7ae01c80ed02c3 0x54c14280ab0305 0x43a0c1c1c30542 0xb9440789d70ada))) (q (q (w 0x1d405583490312 0x6ec10c8d9d1b5a 0x43e09d81190252 0x4940c982410605) (w 0xbe47e881c70386 0x4ec0c48075037e 0x6c17e829a8587 0x51c12e80790692)) (q (w 0xdba00dc1c3038e 0xac42428489147a 0xa140c680ab006e 0x1e6400d822b02a6) (w 0xab438989d71612 0x49403c422b80f6 0xd24163801b0537 0x59c3af87ed14d2)))) (q (q (q (w 0xa3c43385d505f6 0x1ec11582c310ee 0x30cc1ab8d3c8037 0x70c29083991b22) (w 0xbf42ea82410032 0x47c00d81bb1b4a 0xe408781eb00f6 0x60c0b980628037)) (q (w 0x7ac15680390036 0xb1c14d81c28037 0x293c51c81c70692 0xb946a9410f8232) (w 0x4b20b3c0ab0692 0x3ec15d417382f6 0x293c51c82df0292 0x364207dc18302e6))) (q (q (w 0x59c0d981738432 0x3ec08781bb1b5a 0xe415681eb0036 0x3ee5af81a08037) (w 0x72087cfa31c61 0x38c448b41678646 0xe640e382d72046 0x184105844c8307)) (q (w 0xcdc30781650daa 0x9a40e182b10476 0x2c243ab87990306 0x3b40b3871313ae) (w 0x70a030c11901f6 0xb1c0988c61024a 0x3b403a80c105f2 0x6242a58f5c8183))))))) (q (q (q (q (q (q (w 0x239447080c10eea 0x3ec09d80611cca 0xe64158826880c3 0x219c2ea817d0dd6) (w 0x21ac43b9109051e 0x17d4030886310e6 0x18608c811f0d76 0x48421485590729)) (q (w 0xcfc2df858b0b1a 0x1ba45da879905e2 0x275c2a181c308b6 0x83409882b10e22) (w 0xbe413781670926 0x24ac4aa897b0346 0x21fc01889ad11ea 0x46408f8061133e))) (q (q (w 0x18607d859d01da 0xbf42b6879900ed 0x3eac0c482cb13ae 0xb1410c8eb700ea) (w 0x3ec076813b05da 0xd5c3cc810e80ef 0x31fc00789d70d92 0x1dc6c882fd0032)) (q (w 0x1846ce8dad1a7a 0x18600d80390276 0xbc41ab8fb30031 0x8248088e3d05fa) (w 0x18403bd03b00c6 0x53201cc0390276 0x12a43b287890a96 0x124c20382770242)))) (q (q (q (w 0x1c47758a390a42 0x16c14481cb21ea 0x36b40d68e5680c3 0x1a4030801500e3) (w 0x6e00d803905fa 0x2afc48e800f0031 0x239c887811905fa 0xd9c0dd400f90e2)) (q (w 0x25b4007826c8073 0x54782400f8036 0x25b4007826d05fa 0x6e2007c1df0036) (w 0x61c0c5813b00ea 0x1e405c88968037 0x184c12780411d6e 0x6a030c0ed16d6))) (q (q (w 0xbec3ab89d721c2 0x61205cc92d06ae 0x1d42b68ffd0912 0x89416582fd0c7e) (w 0x30607681170432 0x1d5c4eb82310035 0x43e48d835705f6 0xa5c03088e50182)) (q (w 0x3b4156810b0276 0x122409081848183 0x18fc03a856d0032 0x86411282cb05fa) (w 0x23dc05c80ed022e 0x42c060813b0d52 0x3c14b8061055a 0x1846d680ed00f6))))) (q (q (q (q (w 0x364c0ef800f052e 0x2e6007829700c2 0x67c12c83471471 0x2e6076800f0172) (w 0x90409a86690121 0x3b45b58613049e 0x9040bc80908183 0x18fc01781f70196)) (q (w 0x86412c82250d6a 0x3040768117008a 0x4740ba8588805f 0x21462891590296) (w 0x1d7c4eb8a690036 0x24b41ab82fb0eae 0x25f44d189571386 0x25ea022c8f7116e))) (q (q (w 0x11435488e5021e 0x2e401780c11b5a 0x77c0608d93001e 0xaa2022c00f0172) (w 0x6a40d0809705ca 0x1145278a39069a 0x3c07680b9005e 0x2ac5ca82ea808b)) (q (w 0x2160e3823305ce 0x2140a9827104e5 0xa5c1568063061a 0x3d7a042c00f008a) (w 0x1d5c17882851526 0xd5c17a81c30542 0x1140428f9e812f 0x12a415581ec810b)))) (q (q (q (w 0x944090852106ae 0x40444a7903d2076 0xbf400c80630412 0x3e7c02280851c7a) (w 0x77c022910f008a 0x2140cf816e810b 0x3e09f800f008a 0x352022c2fd04ad)) (q (w 0x2b4156817f01ca 0x29c0dc408585fa 0xbea05cc0070552 0xa5c03040cb86ae) (w 0x6c4244811906de 0x5cc00380ad0516 0x1e743b08b090196 0x5b417e8a3b0f46))) (q (q (w 0x2e40ad818d0562 0x114c0f08dd300f6 0x12240768169005a 0x1c056828b0362) (w 0x25c04940cb801e 0x25b413686bb0d2a 0x2b403d84530196 0x3b4007816d05fa)) (q (w 0x14cc55b86d48127 0x49411d8eb70c36 0xbd2065c1310386 0x36443d183570ec2) (w 0x364c07680a5024e 0xbe406585630432 0x24c07d81f1014e 0x2e40aa815b031a)))))) (q (q (q (q (q (w 0x640b680ed000e 0x69a049c00f05fa 0xa9c06a803502c2 0xbf405682ad02fe) (w 0x30a072c093001e 0x101c82d810f833a 0x4764a7903d2076 0x48617e80192022)) (q (w 0x1aec04980e5008a 0x3c2022c0931f3e 0x24e0cf81190632 0x31c0a9827f0379) (w 0x8bc0cc81f5014e 0x31e0078045033e 0x216042802d013d 0x66c7cf802d037d))) (q (q (w 0x31c0aa81bd0136 0x3c0228093033e 0x2b4042819a8137 0x24c04d8d92810b) (w 0x3e09f800f008a 0x6e40bf803501a9 0xbf405682ad034e 0x3e0ef800e806b)) (q (w 0xb42022c2251db9 0x1f4c7614093824a 0x1de47058a930cb2 0x64178823906ae) (w 0x82481e8ff32022 0xbf471e903b00c6 0x3b47cf822701da 0x36ac03a826a8137)))) (q (q (q (w 0x40441ab82bf05e2 0x40ec00680630412 0x38f417e801901da 0x89c07680930492) (w 0x360768f9f0136 0x9040fb8b630215 0x73418b825d0326 0x7340f781b9038a)) (q (w 0xab40854093801a 0x17404980048137 0x7141cc81cd05e2 0x94c35a4005801a) (w 0xe6404d80050026 0xc5c0e681c505e2 0x1a4a002c00d00ba 0x175440e8cb50a4e))) (q (q (w 0x1e41a481911246 0x1ec1cc814704ba 0xbf400c80ed0232 0x275c3ab871113e6) (w 0xec2bb830e801b 0xee15081c302be 0x219c2ea84091865 0x34161887704c6)) (q (w 0x47c00c803b0732 0x14007811905fa 0x36076807b055a 0x3400d80391761) (w 0xbb47d5823c8037 0xe423183cc8073 0x7841a4828d025e 0x16fc10681a30212))))) (q (q (q (q (w 0x2ed46d28d9d0baa 0x1ec002801b0e22 0x340dd859d01da 0x60404b881c8037) (w 0xbc40928101020a 0x9a415081c302be 0x1ec09d800f0036 0x36b4156800501da)) (q (w 0x77405e400d801a 0x35c09281c30292 0x1840238045022e 0x3b403d800d052e) (w 0x36002813b001e 0x34002813b00ed 0xc6c82688dc801b 0x64a00dcbb1196a))) (q (q (w 0x76a01cc2c704c2 0x1ecc1ea892b1bb2 0x1b0a01dc019050e 0x98c43388810baa) (w 0x11643b887f07ee 0x6c43b83a310cd 0x32d408486cb041a 0x2c4226826102ca)) (q (w 0x3f4417c803100b2 0x6941cc81c70262 0x47c12081230386 0x4ec007811905fa) (w 0x3400280fb01da 0x3eac13e818c8037 0xbb40da8eb7017e 0x3b40078219058a)))) (q (q (q (w 0x55c10083cc8063 0x7fc134818d0d6a 0x1fc364405981da 0x49401c8fb3101e) (w 0xec1cc81c305e2 0x275c53787571b4a 0x6407683230e26 0x34f46d682b1023e)) (q (w 0x6c17e803100b2 0x1409d80fb0b3a 0x3a940df401b801a 0x45475b81491fa2) (w 0x90402c81c305aa 0xa5c07d80c1005e 0x3400280ed0036 0x16002813b00ee))) (q (q (w 0x26c1208b630341 0x3607681b90122 0x6e17e801501b1 0x67c02382590265) (w 0x3eac1f3402f800a 0xb1417681b51d6e 0x290c099403181da 0xb9405581e1006e)) (q (w 0xbc0dd80311086 0x140cf800f0036 0x4ca00dc00d01da 0x3b4065802f84c2) (w 0x97c0178eb6806f 0x6bc022402f8292 0x3ec2ce805b087a 0x49401c80130782)))))))) (q (q (q (q (q (q (q (w 0xac401b802f0386 0x210c0ab8159031a 0x3400d80fb0062 0x36002819f01da) (w 0x4ca009c19f01a5 0x4c7cf81c700de 0x1400781291086 0x70a002c1df001a)) (q (w 0xa4c0b181bb1bae 0x6c450c84ad05de 0xa2c0d182f904de 0x7440e980ad01da) (w 0x340b082a6801b 0x3c1568085006a 0x2a646c8400d800a 0x8340658e570236))) (q (q (w 0xac40d182f914b2 0x7c40c680a7005a 0x5b405c81a102b6 0x6400780ed000e) (w 0x1e006800505fa 0x416a007c36911e1 0x40441ab85d5002e 0x82481e894f1fe6)) (q (w 0x1c17e80192076 0x29c135400d801a 0x6e15182030027 0xe6403181450411) (w 0x64006816d0036 0x6e003800505fa 0x64a017c0a31255 0x18c04a830d0026)))) (q (q (q (w 0x6c0ae800d052e 0x18a003c005000e 0x6640538d610122 0x67c00281f5032e) (w 0xb4164400d800e 0x17a009c1a103e2 0x4c104801b82d6 0x5540ae815b010a)) (q (w 0x14003819f001a 0x16224813f03be 0xe92003ca9707a5 0x10475b400d86ae) (w 0x81a009cb6b0c26 0x12142448e550962 0x7940f1888e805b 0x2bec1b883d28063))) (q (q (w 0x149c1ad81d8806b 0x100c0164037840a 0xd741d083d2805b 0xe607c82b3056a) (w 0x22201dc7570f32 0x72418c40418a32 0x11e04790cc808b 0x10e77780431041)) (q (w 0x73c17190ad1a8d 0x73c67d405982ee 0x57480e82cc80bb 0x33ea02fc15b02aa) (w 0x744008406183a2 0x239c01188188023 0xe92037cc13227a 0x21ec17088f11c6a))))) (q (q (q (q (w 0xa7413382c10052 0x283c2248f05196a 0x77c00282fd0032 0x2074011892280ef) (w 0x8e433891d122e 0x22c4eb87570069 0x8b44a34035829e 0xd601a8821128a)) (q (w 0x3b8443f819d0189 0x1aec409887110c6 0x8dc011803500f3 0x1dc17e80191762) (w 0x32d41b980051e0a 0x44c89f402383be 0x219c46e89171246 0x449c57d4035903a))) (q (q (w 0x5445d2808b153a 0x22c02140778812 0x1d5c57d8a931cda 0x3203dca2b0572) (w 0xb844dd88f11c6a 0x324443f407f80f6 0x1dc03f887b10ee 0x7ea03bccb5006a)) (q (w 0x210c099806b05ce 0x15dc6928eb680d7 0x2c0c1578223060e 0x33426c82910262) (w 0x1ac03b86130436 0x112417e80191762 0x4fc0ef80050046 0x20841aa88e08047)))) (q (q (q (w 0x9d437380f880ef 0x275c86f8fa70f32 0xd641a78113042a 0x36c4491803514a6) (w 0x237448b881d125a 0x219c447891f123a 0xe44d7407f9e0a 0x360c10a882d131e)) (q (w 0x1d5c0458afb153a 0x2160a789d70f32 0x239c40c803911ed 0x1e6416d808511d2) (w 0x1c4c4eb87390eae 0xe60458afb029e 0x2a6419e8a930075 0x2160ef8bee8077))) (q (q (w 0x1c3d186c11801 0x3bbc4a68957009a 0xe44a3882111c2 0xea01cc00506e6) (w 0x218c43b8881042a 0x21cc409886b10e2 0x214002803910ba 0x1fc17e80191762)) (q (w 0x112401180051e0a 0xc2400181fc8073 0x1ba438d833f0e5e 0x437c3888fa704ea) (w 0x19c1a79121042a 0x36c4491803506b2 0x247c46e8917103a 0x141b98867111e)))))) (q (q (q (q (q (w 0x40460a883e8007 0x75c010403b91ee 0x38d410a9119074e 0x1d5c1e9803b153a) (w 0x1ec7878afb13ae 0x14033808b029e 0xe400180231b2e 0x8c6d685f50892)) (q (w 0x17d42248003010a 0x248c06e802e8007 0x1042864021903a 0x101c19e874f18fa) (w 0x11fc0108f11042a 0x4345d88053196a 0x16c42180690266 0xe4001819f05fa))) (q (q (w 0x395a001c0050892 0x4fc00140238356 0xd40ef8cb48007 0xbe78280050892) (w 0x1ba01ac1431e29 0x22c042800105e2 0xe65d88019000a 0x1d3c549808301d5)) (q (w 0x1dc15e8043074a 0x225441088e11dde 0x645d880391292 0xc002844905fa) (w 0x1e201cc02f1e0a 0x21ec03288610892 0x645d880351db2 0xe4409886305fa)))) (q (q (q (w 0xc1b98f05005e 0x50c057402f800a 0xc10440398116 0x1401c905a8077) (w 0xc01d894f2022 0x1124770810e8073 0xbf400c81df10fe 0x218c40983730d76)) (q (w 0x1ac76c403b9db2 0x67c421813300a6 0xc01780390076 0x872001c003218e) (w 0x55402380250012 0x2600280f12156 0x77c49584490041 0x237400282fd0032))) (q (q (w 0x9ec47a4021827e 0x139421489e506d6 0xa419b86eb13c6 0x280415c89e90926) (w 0x29a43ae8b090eae 0x26ea017ca2b0ebe 0x20c401cc31f021e 0xdcc160802f11e2)) (q (w 0x26ea017c00504ce 0xbc0748831049a 0x283c224826706be 0x77c65a82fd0032) (w 0xbe00280210bea 0x239c01dc11b0069 0xec4704041904e 0x3fcc02080291042))))) (q (q (q (q (w 0xbf400c8009141e 0x1401781df196a 0x111a014c0210006 0x274c53485890142) (w 0x225c3ab875f0912 0xe64098855707a6 0x37c5738b7901e2 0x3342ce82410246)) (q (w 0x283c0108003000a 0x39f42038d94805f 0xcf43a78c7d0a1a 0xbcc6d28e570236) (w 0x6465a8005005e 0x77c17e8449141e 0xa7c14c402f8052 0x1674091848915ce))) (q (q (w 0x23dc30980cd1926 0x23b447a88e5049a 0x23a4470881911ce 0x840178069110e) (w 0x11245078019196a 0xa601481df05fa 0xdcc35d84490239 0xa400490111f3e)) (q (w 0xc0ef82fd0032 0x395c15c8f068013 0xfa014cd9d05e6 0x84409c87410de6) (w 0x1464895831301c6 0x1c141b980bb054a 0xbe0028a2b0eb6 0x125c04080ff03f1)))) (q (q (q (w 0x16bc428813709de 0xbc88c80df0a4e 0x1c1422c8bc90bb6 0x83c10a8ae313e6) (w 0x3bbc1098ef71636 0x1d5c3ad81e705e2 0xae45158f151532 0x141b9811b0072)) (q (w 0x27542e0402f8d76 0x20c441685d51456 0xa40178821106a 0xa94110402f800a) (w 0x136403280131606 0x4e00286130436 0xadc40781d1009d 0x141798a990562))) (q (q (w 0xbc0098e570236 0x8422482fd0032 0x77c0018cb50012 0x211c203803c805f) (w 0x16c0db811b10a2 0x2084046882c8073 0x3d41a985190072 0xc0648319054a)) (q (w 0x1402d819f0042 0x25ec2ea80168073 0x36746d286a9128a 0x395c00bc05b0132) (w 0x32d400480390077 0xba40a490f68073 0x1aa425f90e90932 0x7040cf8099101e))))))) (q (q (q (q (q (q (w 0xc0048021007b 0xe40098e570072 0xc01782fd0892 0x3afa017c1df0012) (w 0x1a400290a905fa 0x324a01cc8f51032 0x184c066829118f6 0x23c45a18ba51a76)) (q (w 0x112447688e50072 0x32d4017806911ea 0x24010837303be 0x416c1788fc8805f) (w 0x404401cc0011fe6 0x8400282fd0032 0xc6400d403f805e 0x67c01780210006))) (q (q (w 0xbc7cf803f0037 0xbc35d8120807f 0x3e7c0ef83730892 0x6e00d8041805e) (w 0x67c3f58e1f020d 0x7cc067404385fa 0xa54174825f004a 0x10400d804302aa)) (q (w 0x2401781df007e 0x4fc0108003000a 0x4fc21780188007 0xcf42a38b188013) (w 0x29a4285800f0b12 0x1d7c5498aa713e6 0x6e00c87570eb6 0x38d4116804b1691)))) (q (q (q (w 0x23c441889bb1352 0x445c51582b110f6 0x2ec400c82670036 0x240ef8cb5141e) (w 0xbf4224813f000a 0x248c06d892a8013 0x8640e88dd124e 0x2bec070836318d1)) (q (w 0x21dc416850b09c2 0x3bdc10a90a301fa 0xc4007833b067a 0x2a4c55389f30e0a) (w 0x1d5c3ad89d71402 0x845d882b91456 0x290a007c019196a 0x34404840300ea))) (q (q (w 0x26ec71a8f0f021e 0x3c43d88f11062 0x240ef8cb50042 0x1417e80191762) (w 0x112435d8373027e 0x3bdc2a140098006 0x3e1464982b111ea 0x7c43f400d8c26)) (q (w 0x96309886310e2 0x12c4400822d0ffd 0x12c4649400d801a 0x3c3c00688350fd2) (w 0x184c507842f004a 0x3665a8bb10032 0x75411a857703b9 0x3425680f71746))))) (q (q (q (q (w 0x184c17e80e709b2 0x4fc00284490012 0x8fc47a40098006 0x23a440c88f111ce) (w 0x10bc01c8373000a 0x240028bb10032 0x3609f82fd0cea 0x15141fa841118dd)) (q (w 0x34180817100ae 0xbf400480030cea 0x138418e8216801b 0xdc15982b51b42) (w 0x150c0038527033a 0x265c45589bb1c6a 0x3c43d88f11062 0x340ef8cb50042))) (q (q (w 0xbf400c86bb000a 0x4aa003c373027e 0xbc402683050f46 0x40f417f903b221e) (w 0x3600283730002 0x2064472822d11cd 0x283c2178e3d001a 0x11240048bb10032)) (q (w 0x3609f81df05fa 0xdcc82d810f2075 0xc0463384032022 0x1c22481df001a) (w 0x4fc00482fd0032 0x1aa003c6bb0006 0x1e0038f0500a2 0x134c00280352019)))) (q (q (q (w 0x360038d908013 0x395c15c82f30a85 0x21da007cd3d000a 0x3c40988631b46) (w 0x145d88d9d0572 0x2a84293824a801f 0x12477b82b313e6 0x36ac1d28afb0e22)) (q (w 0x3bc0f440259a36 0x1214201850f16ae 0x21c041878d0f66 0x13482684b100ea) (w 0x3694179880f004a 0x3c3c1b9813f1cae 0x17d40078d3d000a 0x2ec400c8449000e))) (q (q (w 0x4fc0ef8cb505fa 0x1212007c00d0006 0x100c73f8a69016a 0x1de455980b30e9e) (w 0x9429382f100ea 0x2413c84d30002 0x3c12d813f000a 0x1c17e80191762)) (q (w 0x77c224800d196a 0x1c6d68003027e 0x400380228003 0x60038dad001a) (w 0x4fc00280210039 0x3002003c44903be 0x1d3c32c8a690616 0x6448e8205006e)))))) (q (q (q (q (q (w 0x246c00382fd0026 0x77c495881d0002 0x23742248923042a 0x36441048005027e) (w 0xa0c3a48246800f 0x271c4d489bb008a 0x46c00d91171456 0x283c0008007196a)) (q (w 0x140ef844904ce 0x2609f82fd0032 0x20d44188c911059 0x11240028a0f0012) (w 0x1c09f81df196a 0x35dc4dd400985fa 0x1d8c140400d9dee 0x38c2718c690426))) (q (q (w 0x3c5454c80fd0bb6 0x46c15c84592256 0x444e3400f8a4e 0x142c0078e351532) (w 0x34293810f033a 0x32d400080050236 0x11c409f844903be 0x3600383730006)) (q (w 0xc5432f8457016d 0x149428e86eb0222 0x2dcc64885d50206 0x20c441682b9042a) (w 0x240068829106a 0x112400282fd0032 0xdcc09f81df196a 0x2a62004c6bb000e)))) (q (q (q (w 0x3677b880d056e 0x2a4c5348283088d 0x324c3ab875f0912 0x184c08d800d06ea) (w 0x7c413400d8032 0x64507800d106a 0xbf401980130c26 0x77c65a8001000a)) (q (w 0xc003813f0892 0x1254473400d8012 0x1fcc6498489095a 0x324447880330c26) (w 0x23b447a82fd1d7e 0x4002800d1032 0x4fc22481df196a 0x35ba006c0070006))) (q (q (w 0x149c54c81ed1896 0x5745bf80950716 0x2a4c81d82ff0aae 0xe6419d86d1038a) (w 0x4fc00c8fc30236 0xbf400280650486 0x18c132825105e2 0x77c65a800120b6)) (q (w 0x340038003027e 0x4042004c0090892 0x260068009027e 0x112400280290039) (w 0x360048007027e 0x2d0c47a8ba51921 0x146ce8da5001a 0x4fc22481df196a))))) (q (q (q (q (w 0x36004800706e6 0x31f4407806d0185 0xa0c54c874f056e 0x395c17980a50236) (w 0x1417e80191b4a 0x4fc22481df0002 0x3400480070006 0x1e004813f1a7a)) (q (w 0x3dc02a84490041 0x4fc002831901e2 0x16c0cf80010006 0x66a004cd91000e) (w 0x18469a84af032a 0xc6405487eb013a 0x1c0c78009033e 0x3672006c0030002))) (q (q (w 0xbcc01e8b490baa 0x140528da51cae 0x2409f806900b6 0xc0008007031e) (w 0x60ef800d0892 0x44c405240038232 0x1408982f31b2e 0x40bb81df0006)) (q (w 0x1a2c2e040078892 0xe943c687b30a1a 0x22c10a8407009a 0x1c4108835105a) (w 0x2ec400c8373000a 0x1124000817705fa 0x50443f400783be 0x1c4098ee110ee)))) (q (q (q (w 0xbf400c8449000a 0x1e0ef800102ee 0x20644768ebf1b3d 0x1c4318e6d11c2) (w 0x112417e801903be 0x1e0008177000a 0x1d403e802d1b39 0x1e8c1d285d50a1a)) (q (w 0xd6c2938b490f1a 0x29472b82f3009a 0x19c1b980051b4a 0xc0ef82fd0032) (w 0x40bb80070892 0xc69e80031b5a 0xa0a001c00102ee 0x395c2b18d93048a))) (q (q (w 0x5400c8da5014a 0x5dc002844905fa 0x77c000800305ee 0x12b42038d96800f) (w 0x175463e8d9d0a1a 0x2d2420f85270e9e 0x387c052811b040a 0x646d28e5705e6)) (q (w 0x11240ef82fd002a 0x74c17b8177000a 0xc00380098002 0xbf400a8d3c8007) (w 0xe00081770006 0x14224807104cd 0x5dc02d82fd002a 0x77c0968e970622))))))))) (q (q (q (q (w 0x20b2003c0030002 0xd2c194400d9f4a 0xbb41f182b104aa 0x2ec40cf813d17a6) (w 0xc034821505fa 0x3e002800102ee 0xb741f3834b0075 0x3c13984af097e)) (q (w 0x387c00682d3083e 0x1a400a819f0e56 0x77c0bb800305fa 0x1e00080070892) (w 0x5ec352800f1b49 0x540cf8449000e 0x77c000800305fa 0x2941ad8016800f))) (q (q (w 0x8a2006c0691cae 0x494176821f0c06 0xb6406882dd1dd2 0x11440398027090e) (w 0x27ac0ad805f0a2e 0x3cc04e805d0016 0x6f4169800d0642 0x16c0cf800504ce)) (q (w 0x1c17b82fd002a 0x112400081770006 0x101c3b2400583be 0x365c72b8da50236) (w 0x30ec01584891b26 0x16c0cf805905c6 0x5dc2b1844900d2 0x283c00a800705ee)))) (q (w 0x1400182fd03be 0x6f46c940058002 0xbdc17e8015000a 0x240008003000e) (w 0x40bb800300d2 0x8129000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736⟩,⟨⟨Z310,Z3980,Z310,Z310⟩,(R u18 Z1094 18),(R Z2006 u111 111),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z471,(R Z4055 u109 109),Z471,Z471⟩,Z1268,(R u98 Z2163 98),Z3418⟩,⟨⟨Z726,Z4134,Z726,Z726⟩,(R u61 Z1465 61),Z2435,Z3706⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3928 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,(R u34 Z1803 34),Z2802⟩,⟨⟨Z340,Z4000,Z340,Z340⟩,(R (R Z1155 u31 31) u55 55),Z2039,Z3117⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1311,Z2229,Z3495⟩,⟨⟨Z778,Z4150,Z778,Z778⟩,Z1513,Z2525,Z3763⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3945,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z997 82),Z1854,Z2912⟩,⟨⟨Z378,Z4020,Z378,Z378⟩,Z1200,Z2058,(R u61 Z3187 61)⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1370,Z2266,Z3559⟩,⟨⟨Z794,Z4166,Z794,Z794⟩,Z1540,(R (R Z2619 u55 55) u59 59),Z3828⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3963,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1053,(R u98 Z1936 98),Z2992⟩,⟨⟨(R u1 Z411 1),Z4038,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R u34 Z2125 34),Z3324⟩,⟨⟨(R Z669 u109 109),Z4118,(R Z669 u109 109),(R Z669 u109 109)⟩,Z1411,Z2338,Z3619⟩,⟨(R Z829 u76 76),(R (R Z1654 u95 95) u128 128),Z2678,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),Z1764,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z318,Z3984,Z318,Z318⟩,(R u82 Z1108 82),Z2011,Z3071⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4059,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1282,(R (R Z2191 u47 47) u59 59),Z3439⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4138,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1479,(R (R Z2458 u47 47) u64 64),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3932 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,(R (R Z1177 u95 95) u119 119),Z2043,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z556,Z4076,Z556,Z556⟩,(R u82 Z1325 82),Z2235,Z3505⟩,⟨⟨Z782,Z4154,Z782,Z782⟩,Z1525,(R u34 (R u18 Z2551 18) 34),Z3774⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3950,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1007 82),Z1881,(R u61 Z2931 61)⟩,⟨⟨Z387,Z4025,Z387,Z387⟩,Z1212,Z2064,Z3222⟩,⟨⟨Z632,Z4106,Z632,Z632⟩,(R Z1388 u95 95),Z2283,Z3572⟩,⟨Z805,Z1546,Z2630,Z3832⟩⟩,⟨⟨⟨Z262,Z3967,Z262,Z262⟩,Z1064,(R u98 Z1944 98),Z3003⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R u34 Z2132 34),Z3333⟩,⟨⟨Z694,Z4122,Z694,Z694⟩,Z1421,Z2343,Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2691,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3918 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1778,Z2778⟩,⟨⟨Z329,Z3988,Z329,Z329⟩,(R u82 Z1115 82),Z2017,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,(R u18 Z1293 18),Z2200,Z3463⟩,⟨⟨Z752,Z4142,Z752,Z752⟩,(R (R Z1496 u95 95) u125 125),Z2474,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3936 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u98 Z1827 98),Z2897⟩,⟨⟨Z348,Z4012,Z348,Z348⟩,Z1182,Z2047,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z563 u76 76),Z4081,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u82 Z1332 82),Z2242,Z3524⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,Z1530,(R u98 (R u82 Z2577 82) 98),Z3791⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3955,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),Z1905,(R u123 Z2952 123)⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,Z1216,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,Z1398,(R u61 Z2295 61),Z3579⟩,⟨Z812,(R (R Z1628 u31 31) u64 64),(R Z2643 u119 119),Z3854⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3972,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1072,Z1958,Z3015⟩,⟨⟨(R u1 Z426 1),Z4046,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R u98 Z2145 98),Z3352⟩,⟨⟨Z705,(R Z4126 u109 109),Z705,Z705⟩,Z1433,Z2368,Z3649⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1723 34),Z2697,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3923 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,Z940,Z1791,Z2787⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,Z1141,Z2025,(R u123 Z3101 123)⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,(R u18 Z1303 18),Z2223,Z3488⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4146,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1500,(R (R Z2485 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R u18 Z982 18),(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z352,Z4016,Z352,Z352⟩,Z1191,Z2054,(R u61 Z3149 61)⟩,⟨⟨Z590,Z4093,Z590,Z590⟩,(R (R Z1363 u31 31) u59 59),Z2254,Z3540⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,Z1535,Z2594,Z3813⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3959,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1038,(R u34 Z1918 34),Z2965⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,Z1223,Z2100,Z3317⟩,⟨⟨Z652,(R Z4114 u109 109),Z652,Z652⟩,Z1402,Z2330,Z3615⟩,⟨Z819,(R Z1632 u64 64),Z2655,Z3862⟩⟩,⟨⟨⟨Z303,Z3976,Z303,Z303⟩,(R u18 Z1082 18),(R (R Z1984 u47 47) u55 55),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,(R u98 Z2157 98),Z3385⟩,⟨⟨Z720,(R Z4130 u109 109),Z720,Z720⟩,(R Z1445 u76 76),Z2374,Z3684⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R u61 Z2708 61),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3911,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z909 82),Z1746,Z2745⟩,⟨⟨Z314,Z3981,Z314,Z314⟩,(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,Z1273,Z2170,Z3432⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,(R u61 Z1466 61),Z2446,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3929 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u34 Z1810 34),Z2804⟩,⟨⟨Z341,Z4005,Z341,Z341⟩,Z1156,Z2040,(R Z3123 u128 128)⟩,⟨⟨Z550,Z4073,Z550,Z550⟩,(R u82 Z1316 82),Z2230,Z3496⟩,⟨⟨Z779,Z4151,Z779,Z779⟩,Z1514,(R Z2537 u97 97),Z3764⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,(R u82 Z998 82),Z1866,(R u61 Z2917 61)⟩,⟨⟨Z382,Z4022,Z382,Z382⟩,Z1202,Z2059,Z3195⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,(R u123 Z1371 123),(R Z2271 u76 76),Z3560⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,Z1541,(R (R Z2620 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3964,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,(R u98 Z1937 98),Z2997⟩,⟨⟨(R u1 Z414 1),Z4039,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,(R u34 Z2126 34),Z3325⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,Z1412,Z2339,Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1655 u95 95) u128 128),Z2679,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),Z1768,(R Z2751 u125 125)⟩,⟨⟨Z320,Z3985,Z320,Z320⟩,(R u82 Z1109 82),Z2013,Z3091⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1285,(R (R Z2193 u47 47) u59 59),Z3445⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4139,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1481,(R (R Z2459 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3933 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,(R u34 Z1814 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z345,Z4009,Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),Z2044,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,(R u82 Z1328 82),Z2236,Z3506⟩,⟨⟨Z783,Z4155,Z783,Z783⟩,Z1527,(R u34 (R u18 Z2557 18) 34),Z3784⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3951 u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1008 82),Z1894,(R u123 Z2940 123)⟩,⟨⟨Z388,Z4026,Z388,Z388⟩,Z1213,Z2065,Z3223⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,Z1394,(R u61 Z2284 61),Z3575⟩,⟨Z806,Z1547,(R u123 Z2634 123),Z3842⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3969,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1065,(R u98 Z1948 98),Z3004⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1232,(R u34 Z2134 34),Z3335⟩,⟨⟨Z695,Z4123,Z695,Z695⟩,Z1424,Z2344,Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2692,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3919 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z934,Z1779,Z2781⟩,⟨⟨Z330,Z3991,Z330,Z330⟩,(R u82 Z1120 82),Z2019,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,(R u18 Z1296 18),Z2211,Z3464⟩,⟨⟨Z755,Z4143,Z755,Z755⟩,(R (R Z1497 u95 95) u125 125),Z2476,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3937 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u98 Z1828 98),Z2898⟩,⟨⟨Z349,Z4013,Z349,Z349⟩,Z1184,Z2051,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z574,(R Z4083 u109 109),Z574,Z574⟩,Z1341,Z2247,Z3525⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1532,(R u98 (R u82 Z2583 82) 98),Z3792⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1021,(R u34 Z1910 34),(R u123 Z2953 123)⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,Z1217,Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z646,Z4111,Z646,Z646⟩,Z1399,(R u61 Z2296 61),Z3602⟩,⟨Z813,(R (R Z1629 u31 31) u64 64),Z2647,Z3858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3973,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1239,(R u98 Z2148 98),Z3355⟩,⟨⟨Z706,(R Z4127 u109 109),Z706,Z706⟩,Z1438,Z2369,Z3670⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2699,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3924 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,(R Z1796 u97 97),Z2788⟩,⟨⟨Z334,(R Z3997 u109 109),Z334,Z334⟩,(R (R Z1151 u31 31) u55 55),Z2027,(R u123 Z3106 123)⟩,⟨⟨Z522,(R Z4069 u109 109),Z522,Z522⟩,(R u18 Z1305 18),Z2224,Z3489⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4147,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1503,(R (R Z2486 u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,(R u18 Z983 18),(R u98 Z1840 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,Z1192,Z2055,Z3177⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,(R (R Z1364 u31 31) u59 59),Z2255,Z3542⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,Z1536,Z2604,Z3817⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3960,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1039,(R u34 Z1922 34),Z2968⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,Z1224,(R (R Z2112 u97 97) u109 109),Z3318⟩,⟨⟨Z656,Z4115,Z656,Z656⟩,Z1404,Z2331,Z3616⟩,⟨Z823,Z1643,Z2664,Z3863⟩⟩,⟨⟨⟨Z306,Z3977,Z306,Z306⟩,(R u18 Z1083 18),Z1985,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1260,(R u98 Z2158 98),Z3395⟩,⟨⟨Z721,(R Z4131 u109 109),Z721,Z721⟩,Z1447,Z2375,Z3686⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R u61 Z2720 61),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3912,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z1751,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z484 u2 2),Z4057,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1274,Z2172,Z3434⟩,⟨⟨(R Z746 u47 47),Z4136,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u61 Z1467 61),(R (R Z2456 u47 47) u64 64),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3930 u76 76) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,(R u34 Z1811 34),Z2805⟩,⟨⟨Z342,Z4006,Z342,Z342⟩,Z1161,Z2041,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z551,Z4074,Z551,Z551⟩,(R u82 Z1319 82),Z2231,Z3498⟩,⟨⟨Z780,Z4152,Z780,Z780⟩,Z1515,(R Z2538 u97 97),Z3765⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,(R u82 Z999 82),Z1867,(R u61 Z2918 61)⟩,⟨⟨Z383,Z4023,Z383,Z383⟩,Z1210,Z2060,Z3220⟩,⟨⟨Z628,(R Z4104 u109 109),Z628,Z628⟩,(R u123 Z1377 123),(R Z2273 u76 76),Z3561⟩,⟨Z796,Z1542,(R u123 Z2622 123),Z3830⟩⟩,⟨⟨⟨Z249,Z3965,Z249,Z249⟩,Z1058,(R u98 Z1942 98),Z2998⟩,⟨⟨(R u1 Z415 1),(R Z4040 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,(R u34 Z2128 34),Z3327⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,Z1413,Z2341,Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1656 u95 95) u128 128),Z2680,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,Z1769,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z322,Z3986,Z322,Z322⟩,(R u82 Z1113 82),Z2014,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1288,(R (R Z2195 u47 47) u59 59),Z3452⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4140,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1490,(R (R Z2460 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3934 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,Z966,(R u34 Z1815 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z346,Z4010,Z346,Z346⟩,(R (R Z1180 u95 95) u119 119),Z2045,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z561 u76 76),Z4078,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u82 Z1329 82),Z2240,Z3517⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,Z1528,(R u34 (R u18 Z2560 18) 34),Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),(R (R Z1900 u97 97) u109 109),(R u123 Z2942 123)⟩,⟨⟨Z395,Z4027,Z395,Z395⟩,Z1214,Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z634,Z4108,Z634,Z634⟩,Z1395,(R u61 Z2286 61),Z3577⟩,⟨Z807,Z1552,(R u123 Z2635 123),Z3848⟩⟩,⟨⟨⟨Z275,Z3970,Z275,Z275⟩,Z1069,(R u98 Z1949 98),Z3010⟩,⟨⟨(R u1 Z423 1),Z4044,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1233,(R u34 Z2135 34),Z3337⟩,⟨⟨Z700,(R Z4124 u109 109),Z700,Z700⟩,Z1425,Z2345,Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),Z2694,Z3897⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3921 u76 76),Z88,Z88⟩,Z935,Z1789,Z2782⟩,⟨⟨Z331,Z3993,Z331,Z331⟩,(R u82 Z1121 82),Z2020,(R u123 Z3099 123)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,(R u18 Z1297 18),(R u123 Z2212 123),Z3465⟩,⟨⟨Z761,Z4144,Z761,Z761⟩,(R Z1498 u125 125),(R (R Z2482 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3938 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u98 Z1836 98),Z2901⟩,⟨⟨Z350,Z4014,Z350,Z350⟩,Z1187,Z2052,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1349,Z2250,Z3536⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,Z1533,(R u98 (R u82 Z2586 82) 98),Z3794⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3957,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,(R u34 Z1916 34),(R u123 Z2954 123)⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,Z1218,Z2089,(R Z3228 u125 125)⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,Z1400,(R Z2298 u47 47),Z3613⟩,⟨Z817,(R (R Z1630 u31 31) u64 64),Z2652,Z3860⟩⟩,⟨⟨⟨Z300,Z3974,Z300,Z300⟩,(R u18 Z1077 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1245,(R u98 Z2151 98),Z3359⟩,⟨⟨Z718,(R Z4128 u109 109),Z718,Z718⟩,(R Z1443 u76 76),Z2370,Z3680⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),Z2700,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3925 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z948,Z1799,Z2793⟩,⟨⟨Z335,(R Z3998 u109 109),Z335,Z335⟩,(R (R Z1153 u31 31) u55 55),Z2028,Z3111⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,(R u18 Z1306 18),Z2226,Z3491⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4148,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1504,Z2488,Z3761⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,(R u18 Z985 18),Z1850,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z359,Z4018,Z359,Z359⟩,Z1197,Z2056,(R u61 Z3183 61)⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3543⟩,⟨⟨Z792,Z4164,Z792,Z792⟩,Z1538,(R (R Z2615 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3961,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1048,(R u34 Z1924 34),Z2977⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,Z1225,Z2117,Z3319⟩,⟨⟨Z658,Z4116,Z658,Z658⟩,Z1406,Z2332,Z3617⟩,⟨(R Z824 u76 76),Z1646,Z2670,Z3864⟩⟩,⟨⟨⟨Z308,Z3978,Z308,Z308⟩,(R u18 Z1087 18),Z1988,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u98 Z2160 98),Z3397⟩,⟨⟨Z723,(R Z4132 u109 109),Z723,Z723⟩,(R u61 Z1454 61),(R Z2377 u109 109),Z3688⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2732,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),Z1763,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z317,Z3983,Z317,Z317⟩,(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,Z1280,Z2174,Z3437⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4137,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1478,(R Z2457 u47 47),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3931 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,Z961,(R u34 Z1812 34),Z2859⟩,⟨⟨Z343,Z4007,Z343,Z343⟩,Z1167,Z2042,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z555,Z4075,Z555,Z555⟩,(R u82 Z1323 82),Z2233,Z3500⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1516,(R Z2539 u97 97),Z3773⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,(R u82 Z1000 82),Z1877,(R u61 Z2919 61)⟩,⟨⟨Z384,(R Z4024 u109 109),Z384,Z384⟩,Z1211,Z2063,Z3221⟩,⟨⟨Z630,Z4105,Z630,Z630⟩,(R u123 Z1383 123),(R u61 Z2282 61),Z3566⟩,⟨Z797,Z1545,Z2624,Z3831⟩⟩,⟨⟨⟨Z261,Z3966,Z261,Z261⟩,Z1063,(R u98 Z1943 98),Z3001⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1230,(R u34 Z2131 34),Z3328⟩,⟨⟨Z690,Z4121,Z690,Z690⟩,Z1414,Z2342,Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1657 u95 95) u128 128),Z2690,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,Z1777,Z2753⟩,⟨⟨Z328,Z3987,Z328,Z328⟩,(R u82 Z1114 82),Z2016,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,(R u18 Z1290 18),(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨⟨Z751,Z4141,Z751,Z751⟩,(R (R Z1495 u95 95) u125 125),Z2472,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3935 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z347,Z4011,Z347,Z347⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z562 u76 76),Z4079,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u82 Z1331 82),Z2241,Z3521⟩,⟨⟨Z785,Z4157,Z785,Z785⟩,Z1529,(R u34 (R u18 Z2561 18) 34),Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3954,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),(R (R Z1903 u97 97) u109 109),Z2947⟩,⟨⟨Z399,Z4028,Z399,Z399⟩,Z1215,Z2068,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z643,Z4109,Z643,Z643⟩,Z1397,(R u61 Z2293 61),Z3578⟩,⟨Z811,Z1606,(R u123 Z2640 123),Z3849⟩⟩,⟨⟨⟨Z287,(R Z3971 u109 109),Z287,Z287⟩,Z1070,(R u98 Z1950 98),Z3013⟩,⟨⟨(R u1 Z424 1),Z4045,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,(R u34 Z2137 34),Z3339⟩,⟨⟨Z701,(R Z4125 u109 109),Z701,Z701⟩,Z1427,Z2367,Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),Z2696,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3922 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,Z938,Z1790,Z2783⟩,⟨⟨Z332,Z3995,Z332,Z332⟩,Z1129,Z2021,(R u123 Z3100 123)⟩,⟨⟨Z520,Z4067,Z520,Z520⟩,(R u18 Z1299 18),(R u123 Z2216 123),Z3467⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4145,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3939 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u98 Z1837 98),Z2904⟩,⟨⟨Z351,Z4015,Z351,Z351⟩,Z1190,Z2053,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z588,Z4091,Z588,Z588⟩,Z1355,Z2252,Z3539⟩,⟨⟨Z789,Z4161,Z789,Z789⟩,Z1534,(R u98 (R u82 Z2587 82) 98),Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3958,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1027,(R u34 Z1917 34),(R Z2963 u125 125)⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,Z1222,Z2093,(R Z3229 u128 128)⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,Z1401,Z2329,Z3614⟩,⟨Z818,(R (R Z1631 u31 31) u64 64),Z2653,Z3861⟩⟩,⟨⟨⟨Z302,Z3975,Z302,Z302⟩,(R u18 Z1081 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,(R u98 Z2154 98),Z3378⟩,⟨⟨Z719,(R Z4129 u109 109),Z719,Z719⟩,(R Z1444 u76 76),Z2371,Z3683⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),(R u61 Z2705 61),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3926 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,(R u34 Z1802 34),Z2794⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,(R (R Z1154 u31 31) u55 55),Z2031,Z3113⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,(R u18 Z1308 18),Z2228,Z3493⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,Z1512,Z2513,Z3762⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3944,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z986 18),Z1852,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z377,Z4019,Z377,Z377⟩,Z1199,Z2057,(R u61 Z3184 61)⟩,⟨⟨Z620,Z4099,Z620,Z620⟩,(R (R Z1367 u31 31) u59 59),Z2261,Z3553⟩,⟨⟨Z793,Z4165,Z793,Z793⟩,Z1539,(R (R Z2616 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3962,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1051,(R u98 Z1932 98),Z2990⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R u34 Z2119 34),Z3321⟩,⟨⟨(R Z666 u109 109),Z4117,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1407,Z2333,Z3618⟩,⟨(R Z825 u76 76),Z1649,Z2671,Z3866⟩⟩,⟨⟨⟨Z309,Z3979,Z309,Z309⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,Z1267,(R u98 Z2161 98),Z3399⟩,⟨⟨Z724,Z4133,Z724,Z724⟩,(R u61 Z1457 61),(R Z2380 u109 109),Z3704⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z2733,(R Z3908 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
