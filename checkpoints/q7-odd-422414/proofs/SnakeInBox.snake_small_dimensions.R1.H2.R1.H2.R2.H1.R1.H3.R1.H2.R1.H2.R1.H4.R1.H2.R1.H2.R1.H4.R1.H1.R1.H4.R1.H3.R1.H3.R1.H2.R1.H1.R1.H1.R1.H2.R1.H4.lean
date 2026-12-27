import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 1810641) (lf 139104664527069)) (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 1540278906820018198) (lf 3522871)) (node (lf 118207768879251) (lf 35737953558581) (lf 893029) (lf 3285391)) (node (lf 10805829775) (lf 1499295) (lf 1648379043383132238) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 16644423800) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 114363102478478) (lf 3326211)) (node (node (lf 44533509398537) (lf 14362124374) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 1558296054712582170) (lf 3195205)) (node (lf 12416393353) (lf 136901614280857) (lf 66528037642343) (lf 3506553)) (node (lf 35736342732825) (lf 581699) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 132506252353743) (lf 3522841)) (node (node (lf 3422773267) (lf 126458870415456) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 68725987057749) (lf 3408215)) (node (lf 120407194837147) (lf 35738222026805) (lf 59930564976683) (lf 100065222246416)) (node (lf 123708011454621) (lf 127008023044231) (lf 2007157) (lf 128653464518686))) (node (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 120410953375891) (lf 3326245)) (node (node (lf 10182981059645553156114) (lf 138553901154406) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 193520556802128) (lf 3539297)) (node (lf 88521223397517) (lf 139101174472885) (lf 139104396091627) (lf 86871619387416)) (node (lf 10773348927599370633250) (lf 12175328513094792527882) (lf 2039929) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 12483674170) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 1062970472298791052) (lf 139104597409980)) (node (node (lf 113810124972175) (lf 117661569302606) (lf 113810124972175) (lf 113810124972175)) (lf 11216124826914660876304) (lf 118211594469526) (lf 3473723)) (node (lf 118209782210711) (lf 66524816023607) (lf 7047274535) (lf 3391859)) (node (lf 1318945) (lf 35738222010417) (lf 7584194609) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 53331750412361) (lf 3547567)) (node (node (lf 97317584773261) (lf 133055269191766) (lf 97317584773261) (lf 97317584773261)) (lf 1466419) (lf 120960977617098) (lf 3342661)) (node (lf 50029859676187) (lf 1531963) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 53330676293661) (lf 598083) (lf 1666395641519816754) (lf 10940039198))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 15101206673) (lf 3490077)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 15101305051) (lf 3359067)) (node (lf 120407060603019) (lf 33539064438813) (lf 130307900334283) (lf 113259361976336)) (node (lf 7084274890716363292816) (lf 5436416071) (lf 68727329415253) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 128655746220096) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 133055269986450) (lf 3244331)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 15101305041) (lf 3309923)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 139104127639725) (lf 105563317338136)) (node (lf 1482921) (lf 15772377291) (lf 206716307046456) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 14362722390) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 44535523106831) (lf 1139544861982818492)) (node (node (lf 113810124955783) (lf 126457662455886) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 16711950489) (lf 3375425)) (node (lf 10330428900450345598996) (lf 66524816023605) (lf 128108608643239) (lf 3277173)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 132507057856721) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 62127843434513) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 14630559834) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 990912328639266970) (lf 3359055)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 136905372803241) (lf 3506557)) (node (lf 53330676293649) (lf 47834058006599) (lf 134706483716275) (lf 105563719991326))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 63227757764691) (lf 3473695)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 14832853149) (lf 3539291)) (node (lf 102815008776331) (lf 35738221912093) (lf 129758144512202) (lf 9664503824)) (node (lf 811043) (lf 5436416009) (lf 112434676557187076642734132) (lf 12215148598))) (node (node (node (lf 17043571204107) (lf 138551351017536) (lf 17043571204107) (lf 17043571204107)) (lf 11879702671) (lf 7852499029) (lf 3244337)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 1859683) (lf 3228009)) (node (lf 1302559) (lf 1581243) (lf 16175177901) (lf 119856968712216)) (node (lf 56628540153895) (lf 120410416439435) (lf 2072701) (lf 15436374118)))) (node (node (node (node (lf 1543626759) (lf 15436464230) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 5302181903) (lf 3227907)) (node (node (lf 7600842271574514024582) (lf 136353267253326) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751766673) (lf 16644833432) (lf 3506497)) (node (lf 10268893321) (lf 66524279021593) (lf 127558852821158) (lf 3375481)) (node (lf 35736342749201) (lf 12953559217) (lf 132506990739632) (lf 10469810204))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715851) (lf 12396716465226540187664) (lf 3277077)) (node (node (lf 3422724115) (lf 133055537627226) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 68725987057755) (lf 3277139)) (node (lf 50031738740763) (lf 12550824107) (lf 1925227) (lf 85771570872336)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 63228026183699) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 139103322218653) (lf 3408225)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 1859747) (lf 58829979639883) (lf 139104933028021) (lf 12886237248))) (node (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (lf 11745419407) (lf 188022327492678) (lf 3359031)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 133056343859362) (lf 3309933)) (node (lf 1288047087694561294) (lf 1532087) (lf 925775) (lf 131951596797976)) (node (lf 127004935774343) (lf 1712331) (lf 1711436585663037532) (lf 16107462768))))) (node (node (node (node (node (lf 548875) (lf 16912449571) (lf 548875) (lf 548875)) (lf 8486322021408760414342) (lf 1941713) (lf 139104664527037)) (node (node (lf 87420906365063) (lf 16241279043) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 14430134471) (lf 3359035)) (node (lf 87421443301511) (lf 66524279136309) (lf 958565) (lf 3309935)) (node (lf 10671579279) (lf 1433759) (lf 1974385) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 16912859260) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 114363102445710) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 126458199326806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 1558295504352788506) (lf 3227973)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 62129454243913) (lf 3539321)) (node (lf 53328528777241) (lf 614467) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 1006739467) (lf 12482797626) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 123709085573265) (lf 3244315)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 53332555767837) (lf 3424599)) (node (lf 102814874558611) (lf 35738222026797) (lf 7181459531) (lf 102264245534736)) (node (lf 106113677861009) (lf 117661570228358) (lf 68727597867123) (lf 131951999451166))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 133605092909203) (lf 3162407)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 193520556802080) (lf 3162467)) (node (lf 103914654638235) (lf 106115557073053) (lf 16175177963) (lf 11678187544)) (node (lf 1384611) (lf 14698537163) (lf 206716307144808) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 12886327360) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 1695823) (lf 139104597278908)) (node (node (lf 113811198713999) (lf 119860592590926) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 16711950551) (lf 3506491)) (node (lf 7896026205551422750854) (lf 66524279136297) (lf 6913024071) (lf 3424627)) (node (lf 18144022470681) (lf 35738222010401) (lf 7584161873) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 62127843434569) (lf 3383707)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 990912328639266970) (lf 3211591)) (node (lf 32437539397651) (lf 33539064487963) (lf 136905372803303) (lf 3391869)) (node (lf 35736342700049) (lf 696393) (lf 1666395641519685682) (lf 11678236702))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 16174948497) (lf 3359007)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 8929061901273685835922) (lf 139103322218715) (lf 3391835)) (node (lf 120409073885339) (lf 68723570860077) (lf 130307900334251) (lf 117657408552976)) (node (lf 319523) (lf 7047028807) (lf 68727597867061) (lf 1425443))) (node (node (node (lf 10537279629) (lf 131954281152576) (lf 10537279629) (lf 10537279629)) (lf 97318524510351) (lf 133055538421906) (lf 3309867)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 15101304993) (lf 3342691)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 15906726061) (lf 10201096216)) (node (lf 1482925) (lf 14698504331) (lf 16712114409) (lf 15033172003)))) (node (node (node (node (lf 89070240874630) (lf 14631157850) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 5436465167) (lf 3162371)) (node (node (lf 113811198697607) (lf 128656685744206) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 16644833494) (lf 3408193)) (node (lf 10330428896601853558792) (lf 35737953443865) (lf 128108608413863) (lf 3309941)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 62128917192777) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 120410617757850) (lf 3457359)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 131957033582760) (lf 3539325)) (node (lf 123705863954589) (lf 56630151028807) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 63228026200147) (lf 3490079)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 139103053766813) (lf 3244381)) (node (lf 120407194820747) (lf 68723839311917) (lf 129758144512170) (lf 126453501706256)) (node (lf 1368227) (lf 7047028745) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 17043571204103) (lf 13825065027) (lf 17043571204103) (lf 17043571204103)) (lf 11745452199) (lf 6241820693) (lf 3162419)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 17044242358287) (lf 1581239) (lf 1135039063399415980) (lf 123155503644696)) (node (lf 10847144904496058220550) (lf 129206509461643) (lf 68727329366109) (lf 15704342563)))) (node (node (node (node (lf 2617368583) (lf 15704899690) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 12322785372643846045710) (lf 3260675)) (node (node (lf 1187857) (lf 138552290541646) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 1794139) (lf 3522881)) (node (lf 101715094446217) (lf 136901614297269) (lf 127558852591782) (lf 3408249)) (node (lf 53328528793617) (lf 12953559201) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 15101206735) (lf 3375385)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 53332555816989) (lf 3293523)) (node (lf 50031738707979) (lf 12550758555) (lf 7315742819) (lf 86871082516496)) (node (lf 106113677893785) (lf 127008023109831) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3227941)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 12416622771) (lf 16980353181) (lf 3440993)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 129207784521898) (lf 136349106503696)) (node (lf 368675) (lf 50033081278475) (lf 136355885498548) (lf 548899))) (node (node (node (lf 9961593089371192508422) (lf 827459) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3408183)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 133056612294818) (lf 3342701)) (node (lf 1288046537603203086) (lf 1532079) (lf 876647) (lf 133051108442136)) (node (lf 127005875364007) (lf 1810635) (lf 1711436585663037500) (lf 16241279011))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912769148) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 1941725) (lf 139104664395965)) (node (node (lf 96216999387271) (lf 16643981379) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 14430134423) (lf 3391803)) (node (lf 118207768879239) (lf 35737953558569) (lf 1892455) (lf 3482023)) (node (lf 10671546511) (lf 864793395251757214) (lf 7584194665) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 113813011087502) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 128657222615126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 121510733439179) (lf 3260741)) (node (lf 1269787) (lf 136902151184553) (lf 66528037642313) (lf 3187075)) (node (lf 35736342732817) (lf 680003) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 1812045835) (lf 113262180548666) (lf 1812045835) (lf 1812045835)) (lf 4094009387) (lf 132505178595473) (lf 3375389)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3490135)) (node (lf 120407060603027) (lf 35738222026781) (lf 7181459499) (lf 105562780467216)) (node (lf 123705863905425) (lf 126457663250566) (lf 66528306159701) (lf 133051511095326))) (node (node (node (lf 1206988891270258698) (lf 12885729344) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 8707709976289488486540) (lf 133605361344659) (lf 3309863)) (node (node (lf 99516071190675) (lf 133056611369066) (lf 99516071190675) (lf 99516071190675)) (lf 16443220149) (lf 1585320401323032608) (lf 3195235)) (node (lf 121506840682651) (lf 139101174472877) (lf 132507057873069) (lf 100065759117336)) (node (lf 1482915) (lf 15772278987) (lf 1693419988130267192) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 1425475) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 5436465227) (lf 139104060407996)) (node (node (lf 113810124955787) (lf 123159127523406) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 15101255833) (lf 3522875)) (node (lf 1253401) (lf 66524279136281) (lf 6913024039) (lf 3506547)) (node (lf 18144022470673) (lf 11806208974138999439392) (lf 7584161841) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 62128917192783) (lf 3178765)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 120960977617050) (lf 3375433)) (node (lf 32437539397643) (lf 1414163272303001642) (lf 132506789404841) (lf 3416479)) (node (lf 53328528744465) (lf 1459221260487163970) (lf 1666395090623021106) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 132506252353681) (lf 3408159)) (node (node (lf 10403111059) (lf 15435874405) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 123709890977949) (lf 3440987)) (node (lf 102815008776339) (lf 68723570860061) (lf 130307900137643) (lf 119856431841296)) (node (lf 352291) (lf 4899528713) (lf 112434528969722038816768052) (lf 1425571))) (node (node (node (lf 774704907479523466) (lf 133053792796736) (lf 774704907479523466) (lf 774704907479523466)) (lf 11879702695) (lf 6241820755) (lf 3326251)) (node (node (lf 17044108140563) (lf 136355548954736) (lf 17044108140563) (lf 17044108140563)) (lf 31339772796951) (lf 15101206689) (lf 3178857)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 16980517101) (lf 113259898847256)) (node (lf 98967590600866) (lf 15772246155) (lf 136905641238713) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 15033811040) (lf 1105927) (lf 1105927)) (lf 89464347826477860678582280) (lf 5302214727) (lf 3187075)) (node (node (lf 113811198828687) (lf 131955220676686) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 15034138776) (lf 3440961)) (node (lf 10330428900450345598984) (lf 66524816023593) (lf 127008828350631) (lf 3342709)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 132506789224625) (lf 119857237147676))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 129204227498123) (lf 53331750363153) (lf 3178773)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 1810525) (lf 3244369)) (node (lf 32437673615371) (lf 12685107371) (lf 136355080093864) (lf 3383707)) (node (lf 123705863954585) (lf 43435608825863) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 63228026216531) (lf 3522847)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 16980386013) (lf 3318163)) (node (lf 120409073868947) (lf 68723839311901) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 1400995) (lf 12101532530700077023240) (lf 136905641320629) (lf 12483584058))) (node (node (node (lf 43432789811215) (lf 14362001475) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 7852433429) (lf 3277107)) (node (node (lf 30238650327059) (lf 138555109113976) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 133606435250403) (lf 3178861)) (node (lf 1288047087694594070) (lf 1581231) (lf 925803) (lf 126454038577176)) (node (lf 127005338443943) (lf 129207314768011) (lf 68727329235005) (lf 15704809578)))) (node (node (node (node (lf 2617434119) (lf 16107552880) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 114912858300615) (lf 3285391)) (node (node (lf 9346855575561) (lf 119861129461846) (lf 9346855575561) (lf 9346855575561)) (lf 132503030833297) (lf 1558296054712647754) (lf 3547567)) (node (lf 10268876937) (lf 106115288703129) (lf 127008761233574) (lf 3424633)) (node (lf 53330676293663) (lf 12953460897) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 16174948559) (lf 3424537)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 68725718605909) (lf 3342675)) (node (lf 85231410240267290920763402) (lf 102816351084699) (lf 7315742795) (lf 9663963152)) (node (lf 123705863938201) (lf 118211393151111) (lf 1099011914909499570) (lf 10604027934))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 102158438020455122562727954) (lf 3260709)) (node (node (lf 46731190542357) (lf 133056342933606) (lf 46731190542357) (lf 46731190542357)) (lf 12685058227) (lf 1843297) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 1941613) (lf 138548129792016)) (node (lf 368681) (lf 58829979607051) (lf 138554908754100) (lf 1335363))) (node (node (node (lf 87420906365067) (lf 15435874371) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 188022327492630) (lf 3424567)) (node (lf 47832447049751) (lf 828762948696850582) (lf 827491) (lf 3211631)) (node (lf 10805829787) (lf 1532063) (lf 876623) (lf 136349643374616)) (node (lf 127005338427527) (lf 1941707) (lf 1711436585662906428) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 12215238710) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 1941645) (lf 139104597410012)) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 118211661586583) (lf 3440955)) (node (lf 118209782161559) (lf 35737953558553) (lf 57731273482311) (lf 3359091)) (node (lf 720663361889681550) (lf 1581121) (lf 7584194641) (lf 11678220316))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 1712209) (lf 3514795)) (node (node (lf 97317584773263) (lf 131955757547606) (lf 97317584773263) (lf 97317584773263)) (lf 7084346957107568115856) (lf 120410684874907) (lf 3293509)) (node (lf 32437673631771) (lf 136902151184537) (lf 108807751488355205487820872) (lf 3219847)) (node (lf 53328528777233) (lf 811075) (lf 1666395641519816786) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 16175079633) (lf 3391773)) (node (node (lf 10403094675) (lf 133055940280416) (lf 10403094675) (lf 10403094675)) (lf 8929061901273753084066) (lf 12839492372788973043740) (lf 3539287)) (node (lf 102814874558603) (lf 68723839311931) (lf 7181262891) (lf 9664225296)) (node (lf 123708011454617) (lf 126458200121478) (lf 66528306159669) (lf 136350046027806))) (node (node (node (lf 86321394720907) (lf 126456722931776) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 119861130453138) (lf 3424553)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 16443154581) (lf 193520556703776) (lf 3228003)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 16980484331) (lf 102264782405656)) (node (lf 1417385) (lf 13893197963) (lf 206716307144760) (lf 14630469667)))) (node (node (node (node (lf 1335435) (lf 13825851470) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 5436465223) (lf 1139544861982818492)) (node (node (lf 113811198697611) (lf 13825253454) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 16711868569) (lf 3350935)) (node (lf 31337759285257) (lf 35737953542169) (lf 128108608643271) (lf 3539315)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 7583965233) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 53331750412305) (lf 3211535)) (node (node (lf 7674638256168252850316) (lf 123159932829786) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 120960977551514) (lf 3342667)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 136904835915945) (lf 3441021)) (node (lf 53330676293657) (lf 1630279) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1728595) (lf 3440927)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 16980353243) (lf 3490139)) (node (lf 120407194820755) (lf 68723839311925) (lf 129207851638955) (lf 123154966773776)) (node (lf 417827) (lf 7047094345) (lf 112434676543674628493180980) (lf 12214255651))) (node (node (node (lf 1171471) (lf 136352327729216) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 7852433491) (lf 3211569)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 123709823778976) (lf 3211625)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 139104396091565) (lf 117657945423896)) (node (lf 1368103) (lf 129207314800843) (lf 136905574121656) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 1425509) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 5302214671) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 133054732320846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 16644751512) (lf 3473729)) (node (lf 84122774184073) (lf 66524816023577) (lf 127558852821190) (lf 3252619)) (node (lf 53328528793625) (lf 12953559225) (lf 132506990739664) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 128655075131446) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 62128917192721) (lf 3227925)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 53332555817045) (lf 3162451)) (node (lf 50029859659787) (lf 103916399648939) (lf 136355549880488) (lf 83572547584016)) (node (lf 123708011454623) (lf 56630687948871) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 63227757748243) (lf 3178789)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 15101304989) (lf 3375457)) (node (lf 120409073868939) (lf 106115557187741) (lf 129758144315562) (lf 131951059927056)) (node (lf 1466531) (lf 1663051) (lf 139104664576181) (lf 12885426211))) (node (node (node (lf 43432789794827) (lf 14630469699) (lf 43432789794827) (lf 43432789794827)) (lf 11745452175) (lf 1761367) (lf 3309875)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 128658297348258) (lf 3244397)) (node (lf 1288047087694594062) (lf 1581215) (lf 925799) (lf 128653061865496)) (node (lf 127005875314855) (lf 1053962173398212746) (lf 68726792364093) (lf 16107044899)))) (node (node (node (node (lf 4764917767) (lf 16241770610) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 114363102478534) (lf 3293443)) (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 106114751733905) (lf 1558296054712647706) (lf 3178821)) (node (lf 12416393365) (lf 136902151184565) (lf 1908841) (lf 3449251)) (node (lf 18143888220177) (lf 869298094524989600) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 92369178402950) (lf 138550679928886) (lf 92369178402950) (lf 92369178402950)) (lf 8633913990596238000266) (lf 14027448465) (lf 3490073)) (node (node (lf 5570224147) (lf 15033213024) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 68725718605853) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 7315742763) (lf 11678122000)) (node (lf 123705863938193) (lf 127007486173319) (lf 133605831098546) (lf 126454441230366))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 133605361377491) (lf 3309861)) (node (node (lf 10182981059645284720658) (lf 136354877866086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12148170901) (lf 53332555735073) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 13429734148749317144620) (lf 85772107743256)) (node (lf 434221) (lf 12175328519692063694914) (lf 138555110105268) (lf 13825064995))) (node (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 188022327394326) (lf 3506487)) (node (lf 47832446984199) (lf 1515577) (lf 860261) (lf 3244399)) (node (lf 88521357582479) (lf 1499311) (lf 843855) (lf 138548666662936)) (node (lf 127005875298439) (lf 1663117) (lf 1711436585126035516) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23de39f82871015 0x23e647685791131 0x23ee2bb85791121 0x15dc40c808b0ea5) (w 0x23fe213842091fb 0x240640c85771039 0x1a44481c7350c95 0x1a42483c175120b)) (q (w 0x24141c949098e6a 0x243609c81749217 0x1082487c057012d 0x244e0458911887e) (w 0xe5434dc6290d35 0xe543138698922b 0x1c7c38e49178ca6 0x179448dc6951233))) (q (q (w 0x247e09c884a923b 0x1b6a490c4f50a2d 0x249638e89238e3e 0x24a62f3892789ce) (w 0x213a495c19d09cd 0x1b5a496c8b30272 0x1cd438c492f9206 0x24ce39a86829263)) (q (w 0x10dc39d49358dae 0x6c427349378f86 0x24ee48d83949273 0x12a2498c9310cf1) (w 0x87429b493d87de 0x25061fc8422927f 0x5dc32ac6290ca9 0x22dc25d879e9287)))) (q (q (q (w 0x251e1d78424928b 0x6744a4c0fd1219 0x25361a2879e9297 0x253e3d582370f5d) (w 0x25462ba857b11b5 0x6744a9c13902ed 0x255e4a0842492ab 0x25660ce81990e9d)) (q (w 0x256e0eb82c30025 0x195c339c7250ce5 0xbd24aec1e1056a 0xd1c1c7495f8612) (w 0x65c077817892c3 0x259616d82c492c7 0xcb44b3c9330d21 0x6741a3839112d3))) (q (q (w 0x25b62b0859692d7 0x1e543c883ef0f39 0x18de38b863692df 0x25c625783f909dd) (w 0x16ea4b9c1fb0a31 0x24140bc49758ba6 0x1cb436c49778726 0xdd43d549798e56)) (q (w 0x6f43dd497b86ee 0x25fe3f2801292fb 0x1b724c0c62b0e51 0x260e34c86dd8dbe) (w 0x1c14359498589ca 0x19f6312867c8d67 0x1392325c9810c95 0x1cb43494987925e))))) (q (q (q (q (w 0x52400949898e56 0x1cd4364498b828a 0x1a2a4c7c6d7131b 0x1cb434249918c4e) (w 0x1b3a4c9c64d0d0b 0x262c42449919322 0x1fa4009498b8faa 0x52c0a181470fd3)) (q (w 0x2634394498b9316 0x265e26988ca932b 0x4a402c8050025 0x1fb400947d98fb2) (w 0x1f563ea80128fdb 0x19841d686230d51 0x266e1dd841e9333 0x13544cec43b09dd))) (q (q (w 0x26861f184ae933f 0x267c44549a3899e 0x19e639a8678934b 0x179a4d3c93105f1) (w 0x19e434849a99236 0x26b6154832e9357 0xbe44d7c6270cfd 0x1c7c36149b18ca6)) (q (w 0x11fc4dac64f1367 0x26e639a86be936f 0x19f432749bb8e32 0x1f463e88012937b) (w 0x217c41683091155 0x27064dc86d6937f 0x194a4e1c72d0e55 0x242435f46278c4e)))) (q (q (q (w 0x218c18488c88ca7 0x187433a46bf9062 0x7b230ec65d056e 0x1a7c1d6465d8fca) (w 0x1f0c2bc87b48fcb 0x271e2bc885c938b 0x188c33049c990d6 0x344256462383c2)) (q (w 0x272e4c183928cc3 0x155a4e6c56d0b2d 0x174c2dc4237846e 0x274602d8012939f) (w 0x1ac24e9c4f50aa5 0x1cb436546b18e6a 0x228a4ebc6c113ab 0x16724ecc8a70a56))) (q (q (w 0x14b428d49db8ada 0x14ac40e49dd83ea 0x16404b49df9032 0x107a4f0c423083e) (w 0x5e24f1c4ef07f6 0x1eac40889e5936e 0x278e21d89e293cf 0x1f024f4c3f10951)) (q (w 0x1ed24f5c7c30aea 0x1f024f6c7bf0afe 0x1e924f7c7b50afa 0x1e6a4f8c347068a) (w 0x21524f9c84f068a 0x208a4fac7a1068a 0x23a24fbc78706aa 0x5e24fcc79d06aa)))))) (q (q (q (q (q (w 0x1f3400949fb922e 0x22242bf88a293fb 0x1f863f0801293ff 0xf94118856b0aa9) (w 0x280629a85988aab 0x280e2bd857711c5 0x213c3df81270f35 0x281e1fc8424940b)) (q (w 0x282640e85751035 0x282e02e855709f5 0x1e5c46584bf115d 0x95c1318556941b) (w 0x28461df8422941f 0x1a1c385c71f0e15 0x285639a87069427 0x28662d48a178d22))) (q (q (w 0xe4250dc55d0b31 0x1cb433d4a1d9312 0x26043834a1f8e12 0x28861de84249303) (w 0x1c742fe86250e5d 0x1c7621384228c4b 0x184a511c967065d 0x1432b8a258e4a)) (q (w 0x147c2f24a2783c2 0x28ae2e285e69453 0x1c22516c5c30f8d 0x285438c47098e5a) (w 0x28c638c85e6945f 0x1672383c7070c56 0x1a441c94a3384fa 0x239c1848868946b)))) (q (q (q (w 0x28b651687c8946f 0x184e30a86130009 0x16aa30ac02f0845 0x24c42f44a398b86) (w 0xc243be4a3b85f2 0x259c1984a3d860e 0x201c184880a947f 0x290e18388249483)) (q (w 0x179a314c6290d19 0x76427c468d861a 0x2916499872889f3 0x291e02d805d0ab5) (w 0x156a524c3ef0849 0xe52525c05700b2 0x15842a94a4d8612 0x29462e085a8949f))) (q (q (w 0x294e2e0833f0c15 0x1ec252ac5610c0d 0xabc2d64a578612 0x296e26784a894b3) (w 0x181a52ec9ab05ed 0xcba52fc60d05ca 0x15742cb4a61855e 0x299613e859e94c7)) (q (w 0x179a35bc7250d6d 0x170c44d4a678b82 0x24404a89fc94d3 0x29ae1f784b28123) (w 0x21ba536c8f71039 0xe0c4054a6f861a 0x29ce22f84b294e3 0x12ba53ac3bb0849))))) (q (q (q (q (w 0x1542104a778992 0x29ee26484a894f3 0x179253ec34d0f19 0xc424449a7934e) (w 0x254210402d805a 0x2a0653887b094ff 0x14d2541c3fb0959 0x2a162cb859d0446)) (q (w 0x1222543c25b06d9 0x6cc2774a89877a 0x2a362ae8a329517 0x17fa547c441083d) (w 0x1a7a315c62b0e52 0x1a7e1d68005144a 0x289615582ad144d 0x181630282e50bbd))) (q (q (w 0x7820f1c1e30025 0xc1c3b149999332 0x272c2714a91900e 0x2a4e21b84e69397) (w 0x133c54ac3e9095d 0x2a661f7841e952f 0x182230ec61d03c1 0x26d423e4a9b866a)) (q (w 0x2a7e49784e2953b 0x49425a8aa182ea 0x2a0e54184b29547 0x1932552c0f102e9) (w 0x264c0bb4aa78e5a 0xd1c0cc832f1553 0xf6e1ed869e9557 0xcc2556c4f50b6d)))) (q (q (q (w 0x98c3034aaf9326 0xbdc4de81789563 0x2ad61aa83909567 0x1b2255bc9a90721) (w 0x1662315c49d0c56 0x9401f4ab98542 0x2aee295859e807f 0x2af623f89c109cd)) (q (w 0x2434365caa70d95 0x167a553c1390942 0x17a455fc27d0a3e 0x165a560c317072a) (w 0x24bc2734ac3880a 0x10bc563c177158b 0x49c0ba4ac980ea 0x1cdc0c6875e9597))) (q (q (w 0x2b3e1dd8488959b 0x2782568c4b90941 0x29e24f0c4230052 0x263c2714a7980ba) (w 0x1a3c357498f893e 0x2b4e00283e10c42 0xf9456ac5670aa1 0xbdc4d786c495af)) (q (w 0x2b664de82f6935f 0x248c2714adb82ea 0x26d40bc46c38d86 0x2b140ba492388fa) (w 0x3f44db817495bb 0x2b7e21484e6936f 0x1e1a570c1910f0d 0x17ec25f833f02da))))))) (q (q (q (q (q (q (w 0xd743c34ae38bf2 0x2b9625c84bb1046 0x1462354c6a90759 0x26242ff4ae78062) (w 0x2bae4bd880a95d3 0x2022576c9790bf1 0xdf4577c80b068e 0x2062578c7ab12f6)) (q (w 0x1b7c3624af38afe 0x8ee11d895a8d8b 0x8f257ac57f101d 0x1eaa57bc2c5001a) (w 0x1a6c55a4af986fa 0x1a743404afb8dc2 0xebc213841e8d03 0x1084015841e95fb))) (q (q (w 0x2c061a3880a95ff 0x2bbe1bc837315dd 0x2bfa581c34d065d 0xcf411e4b058882) (w 0x2c1e04487aa867b 0x2bfc1e34b098e7e 0x24bc0bb4b0b883e 0x158c4804b0d89ca)) (q (w 0x15c11d823c961f 0xcf602d833c9623 0xc40fb823b15ed 0x177c29785170a32) (w 0x16fc2ad82e103da 0x15ac58784f50b6e 0x2bde3e683fd0ace 0x2c4e39f819b0f55)))) (q (q (q (w 0x107a58ac0fd02e9 0x1b543894b178906 0x2c661d685cf0d4e 0x2c6e36d89b308f9) (w 0x2c762ea856b03d9 0x15ac006823d0ab5 0x146258fc46707fa 0x1cfa590c52f03ee)) (q (w 0x138c21b81890166 0x1cac39686d909c2 0x12ba591c4b90bf2 0x2c8c409846513a2) (w 0x156c0fc821b042e 0x101420184070a32 0x2c74411852f07fa 0x15743e685c10ba6))) (q (q (w 0x86e58784f515ee 0x266c4e8c579101d 0x35c23383fd0806 0x2c3c27a821b0b72) (w 0x2c8e40e849b15ee 0x15ac2ad833d095d 0xcf627a83fd080a 0x86c59185b91026)) (q (w 0x1f3440e8b0f09ea 0x3f403789e68437 0x1eac1d781890842 0x145c40384ef0786) (w 0x1014201800906fa 0x2c7c2978b2107fa 0x13d43e68b1d08ce 0x122c408849b161e))))) (q (q (q (q (w 0x35c2334b1d95ee 0x126c58e8b1f8b72 0x20542458b0f09ea 0x8f210dcaf70436) (w 0x156c257805b0676 0x204c1fe84050ad6 0x2c3c27a87cd0436 0x1a8e35183ac8437)) (q (w 0xf0a58ecb070841 0x145c590c5190062 0x2c961df851c9647 0x24fe28b893f0a39) (w 0x208c2dc85c115c5 0x101c06a80d70196 0x15742338567080a 0x126c58784f515ee))) (q (q (w 0x2c9e2418af695c7 0x1cac39686c108f1 0x2bdc2278ae30e57 0x24fc5938811075e) (w 0x2b8e10d8b0f09ea 0x7a4009853715cd 0x156c25785df00b6 0xff42b384050b72)) (q (w 0x2b8c4098465067a 0x2bdc3e6821b127e 0x86e2b18b0f09ea 0x290418681c70ec5) (w 0x4e4578433d900e 0x2b9e196833315c7 0x1d8a57bc5d30c0d 0x6c45754b0f891e)))) (q (q (q (w 0x2ca639f8b278336 0x2c2a595c1b10e7d 0x2cbe21d8b2d87ca 0x29ea598c37d1011) (w 0x4e42504a7b87d2 0x11fc4e084e09667 0x12240838498966b 0x1a9e35383ac966f)) (q (w 0x177a59cc3e90951 0x2cee2db85bf05c2 0x178a59ec3e914b5 0x17042708b3f924a) (w 0x2d063068609096a 0x7b458885d50b75 0x165c2ce853104aa 0x10f42ab842115fe))) (q (q (w 0x112c2ce4b1187ca 0x65c0d78aea9687 0x1f345888af4968b 0x2c4648088190436) (w 0x2c260ce81b11611 0x240410d843d1509 0x2c4640c8af51622 0x1cfa5a3c3931015)) (q (w 0x6740cd880b054a 0xce457388089693 0x1b3a573c2a90452 0x55c2594b4b8dbe) (w 0x2be657c880882af 0xbda364c9090d91 0x4bc57c490981fa 0x24d41974af98252)))))) (q (q (q (q (q (w 0x138a49ac13909c6 0x2c242104afb95f6 0x17a448d8390969b 0x2d463038822969f) (w 0x201a5a9c4b50972 0x6a45a74b5581fa 0x181a5abc80b1482 0x95c11e4b5989aa)) (q (w 0x17ac5914b5b866e 0x183459d8b5d8916 0x2d6c2db83fb07ca 0x13d42df855100be) (w 0x1f3410d8b1113a6 0x2d8628f85e296bf 0x2b425b1c8211646 0x1ca436785fd15c6))) (q (q (w 0x1a0c34587350dbe 0x12e419c8ae71012 0x29142fe46839046 0x204c30686828d9f) (w 0x2d7c40a83e907f6 0x2d6c1eb85b70b82 0x13d42df855100be 0x1f3410d8b1113a6)) (q (w 0x1cd629585968d07 0x1e1a3e6c07502ed 0x2b9e24f8ae395f2 0xb2227bc1d909ed) (w 0x74c10042c983ae 0x13ee0ec84fa8403 0x8fa11ec1d50479 0x74c101423f83aa)))) (q (q (q (w 0xb2e0eb82ca8407 0xb12163c1d7058d 0x23f447d42c583ae 0x25960eb896491fb) (w 0x242536c38714d9 0x75c5ad408d811a 0x8be0e6822e8123 0x14a2293c4ff0a4d)) (q (w 0x140c2e7452989fe 0xf7e1d183de8b9f 0x17421f0c3a307c1 0x140c2e645d18a06) (w 0xade0e782b68b9b 0xaca15ac1cf0569 0x14042af42b3839e 0x11761d2845c8abf))) (q (q (w 0x7ca22dc3a508b5 0xe841dc41f38396 0x13ce0e884f28773 0x2b4a4aec1cf12b9) (w 0x7645054ad38746 0xf6e1d183da9417 0x1230fc61f0009 0x185c00246218c42)) (q (w 0x186630c80048c2f 0x782002c61b0009 0x19640f0461b8cae 0x196632d81e08caf) (w 0x8520f0c65f03c1 0x1a841d642158cce 0xeb635283ac8cb7 0x16021eac6ad07a9))))) (q (q (q (q (w 0x1bf42c0465f8dfe 0x160638185808ccf 0x18f2323c72d0c8d 0x1c7c10a463d8e3e) (w 0x18c63828630842b 0x192231fc6df0c7d 0x1a7431946498dbe 0x190634e86408c67)) (q (w 0x198a34ec7250dc5 0x1c9c37246638e4a 0x185e39386168d43 0x196a32bc7270cad) (w 0x1c5c373465b8e4e 0x1ab638b86f08d4b 0x196230cc7170c31 0x1c5c35146598e2e))) (q (q (w 0x1638080048d47 0x1aea1d6c7010759 0x1b5430f46bb8daa 0x1a9e36a86a68c3f) (w 0x1882336c68f0cd9 0x74c00946218d1e 0x7960f2801283a7 0x4a0ecc1d90025)) (q (w 0x75c00941d583aa 0x1a3e3ee801283af 0x4a36ac7a90025 0x1ff400946df8fe2) (w 0x1b963fc80128dc7 0x4a373c7850025 0x1fd400946f19002 0x2e00581ec8027)))) (q (q (q (w 0x7b2007c00f03d9 0xe9c27940118022 0x16c50541ed89fa 0x1bf60cd8ac889e7) (w 0x1bfe40c8b2f15e9 0x1c0625a84d715cd 0x2bfc210805713f9 0x111c40783e50aae)) (q (w 0x118c40c89010afe 0x107a381c21b0d06 0x122c5424705875e 0x1bfe38186fe8e2f) (w 0x14740f581ff0589 0xce423383c1047a 0x250a381c0d703ae 0x1e1c391807515f2))) (q (q (w 0x6f42f1873f0f56 0x125c28f81c5036a 0x20840c4880f1646 0x179449d880a8e3f) (w 0x167419e827d073a 0x147449f851f03fe 0x118c24181d50a2e 0x17045ae88210e3e)) (q (w 0x13bc0c487030b72 0xfec1f283f900be 0x1a0c4e983e91026 0x1bfc10d84f50aa2) (w 0x75c1e0846683ff 0x4bc58146ff81ae 0x1c7e08488068e07 0x1c96007800b03ad)))))))) (q (q (q (q (q (q (q (w 0xe42393c40309dd 0x15ec40d472d868a 0x1ea640c81ff0f0b 0x2d623eec4050b39) (w 0x24642f147f18ada 0xe523fcc72f0feb 0x15b454247fd862e 0x24ee34d83929003)) (q (w 0x201a4a1c3810f55 0x2062505c7ab0702 0x2b9e40d8ac98af6 0xcba57ac61f0ced) (w 0x26ec23e4b03868e 0x49c1974b118bce 0x2c2a5aec34516b7 0x4a458a4b5f87c6))) (q (q (w 0x2d9e57c84a096cb 0x1eaa5b4c373100d 0x15f440d4b6b82ee 0x3ec07b862096db) (w 0xd4c3114b6f82f2 0x17fc4ca84a096e3 0x2dce1a684bf025e 0x17fa38fc71f0f55)) (q (w 0xefc4fe4b758a7a 0x2de6574839296ef 0x13ba5bdc0d108cd 0x2df626b8449037e) (w 0x192e2ff864b02ed 0x1ca440583550bfd 0x1284404898d06e2 0x2dce25f8af916e6)))) (q (q (q (w 0x2dd25bfc1ff1411 0x5d4553864d1386 0xa941a6873f031a 0x101426b859d0f0e) (w 0x13bc07e8139096a 0xdc40e388071012 0x1e1a5bac44706e6 0x6240c784ef09ae)) (q (w 0x2aa41984b81888e 0xde44048139068e 0x151c4f380fd100e 0x108420f806f075e) (w 0x20441eb83d9101e 0x246c2f44aa98f56 0x9f428f8b83872a 0x1e1a5c2c59d0b2e))) (q (q (w 0x10145b984ef037a 0x8ac4ae4b738aba 0x5d4198832f01ee 0xe4c34889031266) (w 0xde44048139068e 0xc5452083090622 0x2dcc2ce8b8504fa 0x2dd44058b811552)) (q (w 0x111c2d188170f56 0x246c4b04aa99022 0x167428f827d0bd2 0x290427784051586) (w 0xe040da880b1012 0x125c554837706fa 0x111c0ff881b1042 0x1bc210880e9553))))) (q (q (q (q (w 0x3c454889fb0afa 0x242c4864b738ec6 0x2dcc1bc8809068e 0x203a485c76301e2) (w 0x6042108b758afa 0xe74405890b0f56 0xff413e84ef0312 0x12442cb859f1586)) (q (w 0x206c4088aa90a56 0x242e22387a903fe 0xff44f1839d0b39 0x15f4407899b0776) (w 0x6245c24aa9888e 0x266c1dd83fd13c6 0x202c18b857d101e 0x123441087631552))) (q (q (w 0x7fc40d890b0916 0x242e5bf84470f52 0x3c008800b13f9 0x2e0622785ba9553) (w 0x111c5044b878552 0x96c1bc836c9713 0x18342ce833d0bae 0x28242b68b8516b2)) (q (w 0x6240de81c71016 0x208424b8b8909de 0x242c41184d503fe 0x2e362b68a089717) (w 0x7fc5c58b8f95ee 0x2e2e485882309aa 0x18325c8c1ff1711 0x2dd44cd83fd0736)))) (q (q (q (w 0x5da5c9c4d509de 0x24741c84b9580de 0x170419f851f123b 0x15b45ac860d0b2e) (w 0x2e4c405831716fe 0x13bc24681890ec6 0x7fc40d88211722 0x242c41184d50f52)) (q (w 0x242e5c5848b1716 0x2de25bfc52b1585 0x165c2cf855d04fa 0xdcc5aa4b798a56) (w 0xf8c5ba4b5592f6 0x71c24b845f0952 0x132427781ff1036 0x12bc02a809696eb))) (q (q (w 0x203c1f1842115fe 0xa9a5c5c81b0afa 0x1674306852d04b6 0x2e2a5c9c56d0b2e) (w 0x7fc24b81b5038a 0x204c5c884c909de 0x2e145044b8b9216 0xff440581891042)) (q (w 0x117c3b184a9062e 0x2dd44058b8b091a 0x204c26481ff09de 0x2dd65c888211216) (w 0x1e1c1a3814b1011 0x108255acab50722 0xe742cf4b8b87c6 0x2e242778a090a56)))))) (q (q (q (q (q (w 0x113c2564b918992 0x11c44cc4b97824a 0xcc42ff85fb0456 0x203c40483b1068e) (w 0xc3c1898379083e 0x1a4423d8ab5075e 0x240c34289c31366 0x3c4552864d0c9e)) (q (w 0x4943e5880d102e 0xc3e25484af089e 0x2dca189c3791011 0x12bc0be87ab061e) (w 0x165c13e855d07fa 0x1d8c504852b0b3e 0x2e2427781890922 0x208c2648b911016))) (q (q (w 0x122c4088b8f1036 0x242c40984c916ea 0x12220bec7a903fe 0x11641ed41ff8782) (w 0x11ee57c849e861f 0x2aa23d4c0f31621 0x127a485c31f064a 0x4a455289998d96)) (q (w 0x6dc0e387ab0ec6 0x5ec38f4b118312 0x12843818417055e 0x1ca432a8629131a) (w 0xd3409785fd0e66 0x1c7e07585c31012 0x17f438185a5093d 0x2dd61578ada96e7)))) (q (q (q (w 0x201c19e880901de 0x25ec1b983710ec6 0x1eaa19ec189038e 0xd743054b8982ea) (w 0x26be15789ae971f 0x179a3d4c30d0f51 0x170c25f83550c4a 0x2e460c989228c4b)) (q (w 0x11e25ccc56116d9 0x294c2f34b9b882a 0x26e434d87190722 0x1a9c37c4a538d8e) (w 0x4a419e4b9d8abe 0x7040db87870f56 0xcf63778528836f 0x142c2d34b9f8cae))) (q (q (w 0x2bfc4fe450b88f2 0x179a253c4a714f2 0x20725d0c2f70b4a 0x12fc38f49d193a2) (w 0x54c0a789fc8e3f 0xc4e1898a909747 0x2dca5d2c1251629 0x127a5b9c4bf025e)) (q (w 0x2d425d3c129097e 0x18325a8c5c10b86 0xb942ed4ba985ca 0x2eb62bc881c9757) (w 0x24642f1851f0b2d 0x2eb43808baf8d9a 0x1c0620084050b86 0x19541be817b0f55))))) (q (q (q (q (w 0x122439180eb0e3e 0x147c28784170bc6 0x2ebc2cb85510942 0x206440e881b15f2) (w 0x20442bf85790afa 0x1e1c380844f08aa 0x10141fd84d70802 0x2eb2380c5c3096a)) (q (w 0x203c38084ef088e 0x1a9a380c17d103e 0x7b424e86e9097a 0x11e42d384150762) (w 0x178c38c89b9142a 0x165c542851f0a0a 0x170c29c8563175e 0x1c04410471f88aa))) (q (q (w 0x2be65d7849c8e03 0x2eae3038bab0c19 0x1c9e5d584d50e4d 0x1c0441184d502fa) (w 0xfec2a847019026 0x112c59583929763 0x2cae2cc859704fa 0x2be25d9c4270b2d)) (q (w 0x24e257cc3d707f2 0x112c34c873f0dba 0x165c21385971656 0xdac4058aa90a5a) (w 0x18342eb833f06ce 0x1e1c25a856d16a6 0x6a44e549398976 0x2aa41b0880b1657)))) (q (q (q (w 0x1e1c296827d04b6 0x136c19f85970b3a 0x15b430386090802 0x12d4572860c96a7) (w 0x14b42eb8aa895cb 0x8cc542859714aa 0x15442a983f907f6 0x103c27042338436)) (q (w 0x27544d986d908f2 0x270423c4bb58d9a 0x1274206841509c2 0x84c2944bb5976a) (w 0x20241578806976f 0x11545da4bb98702 0x2ef61c8880a9777 0xd9c5dfc4db0c19))) (q (q (w 0x6440ce87871016 0x2f0e1eb849c9783 0x1a0c27a844f0aa2 0x167412d860c978b) (w 0xfb41fc83fb047a 0x86c11985530aa2 0x206440e881b09ea 0x203c2bf85790afa)) (q (w 0x2f1e5cc88228467 0xd845ab810705f9 0x41e19f82e305ba 0x17042068baf16cd) (w 0x165c28f86091682 0xbf4083849285fb 0x95428f852d1552 0x155c2ce85970a22))))))) (q (q (q (q (q (q (w 0xfec20087870aa2 0x206c5d5849909b6 0x2f1c2bf857d1032 0x208c41088150b46) (w 0x8ce119881e820f 0x2744411880f020e 0x2e645d541079026 0x12d411985a305fb)) (q (w 0x208c40789d1020e 0x8ce0d78762820f 0x202a288c1af0721 0x9442af49d196aa) (w 0x157a5a0c5f90bfa 0x113c24f4b578dee 0x1374205810696cf 0x196c19e41078936))) (q (q (w 0x178c2f384530426 0x1cbc4c68919093a 0x114c24e433d8e52 0x157437b8baf0d46) (w 0x10a419e85f91682 0x15f42bf8427081a 0x1bec5a0433d8b86 0x94410982d50c46)) (q (w 0x17e42fe85e30bce 0x1b6436d89c31232 0x170c19e821389c2 0x1f2c4068817020e) (w 0x15f42bc881d1042 0xb562b08baa820f 0xbf4411433d9036 0x207408384b50972)))) (q (q (q (w 0x167a083c5a30af2 0x86c40f42fd854a 0x8c0554b9996da 0x62428e873f0052) (w 0x138427183c1085e 0xffc1fc86d913fa 0x2f142a889d507da 0x118c2bf881909ea)) (q (w 0x41c40f8b990d06 0x13d459d402396da 0x113c341881e9733 0x8c4088b6d176a) (w 0x13d42a84023820e 0x2ed60fb851a975f 0x207440f89391031 0x12e441181070af2))) (q (q (w 0x16e2011c57f0046 0x2fc22e41078bae 0x2bc25e2c47908fe 0xe2c405839f1692) (w 0x2f1e0a084ae8717 0x15845e4c3e9175d 0x5241fa84ae9797 0x15f410d881a979b)) (q (w 0x2f262be881b1792 0x12d45e7c2d51045 0x178c5db85e697a3 0xe5417682b2976f) (w 0x9f4152880b068e 0x2c041594bd385a2 0x2c0616882ed16aa 0x2c044e88ab50959))))) (q (q (q (q (w 0x11e423f844f08ae 0x2c0625a840f09be 0x6741578b691015 0x5040a587ab1012) (w 0x169c273844f095a 0x16a42fd8b0116d3 0x26e450a89c30dba 0x1c6438d87210d36)) (q (w 0x19dc0f68bb70e46 0x196c35386ef0dd2 0x160c25a880d102e 0x157426287870b86) (w 0x15242584b018afa 0xd1c4048b630296 0x24642fd8b551016 0x204436c86db1386))) (q (q (w 0x6744e84b638aba 0x139c25681410f56 0x11fc227881116c6 0xe2a4e8c81108f2) (w 0x179c19f818905fe 0x1b6c38c85fb09ce 0x1b044d989b91386 0x2c0421483b113a2)) (q (w 0x204425a840b0aba 0x1e1c410881f0b86 0x204c5e48bd1098a 0x15fc40c857d1036) (w 0x2f4c2d4438b8046 0x1c6434d8a150726 0x178c0f6880b0e46 0x115c3748677054a)))) (q (q (q (w 0x1a9c39f851f04fa 0x165c2ce847908fe 0x103c214842f09be 0x15f44068817084e) (w 0x2da42d444df8b86 0x1c643908a150dba 0x1bbc3748bb703da 0x203440b865b0d4e)) (q (w 0x1e1c2e1857d0b06 0x11e42278b3893a3 0x12d426f89d10762 0x1314410881f1022) (w 0x206c4098bc917a2 0x8c2bf88190afa 0x1bbc5db44df8716 0xdf411e46ef8cb6))) (q (q (w 0x169c278855304aa 0x12b4257844f07ea 0x139c5a487ab0282 0x147c2cb8599084e) (w 0x1c2436d87190bc6 0x137c36089b31372 0x13142e187870716 0x20845e4881f17a2)) (q (w 0x206c2bf8819096a 0xe2e01188130afa 0x208c2b08bcb1755 0x15f440d838b0982) (w 0x8c409857f1032 0x1b4c263438b896a 0xe2c5d644c78d46 0x169c062845a8717)))))) (q (q (q (q (q (w 0x117c34140c58b52 0x158c1f4855089bf 0x113c2d384f10da7 0x274638c8a151672) (w 0x95439f844b0b35 0x52c3d5823d0dfa 0x12bc02d81250282 0x147c2b183e90aae)) (q (w 0x170c3c389d10bc6 0x137c40f84b5098a 0x15e440e857d1036 0x137c16a88231026) (w 0x15e42be881d1036 0x12d401188131042 0x5244fe42d58716 0xe2e25484af08c2))) (q (q (w 0x15e42be833d1039 0x1c6c4e18b40867b 0x170c35186ef0dee 0x2edc35686f693a3) (w 0x270c38c86ad9682 0x114423c86c11372 0x15fc207842913a2 0x170c10985c30afa)) (q (w 0x206c5e784518afa 0x1f2c40688170afa 0x20442d1881d1042 0x208a4e8c2d50af2) (w 0x205c2288b01899e 0x204c41087cb101a 0xb542bc88110046 0x2f2440c445193a2)))) (q (q (q (w 0x204c228881f0afe 0x86c5d744518046 0x2d244a18a408437 0x250e28f859f05fa) (w 0x1b6c4e189190d59 0x179a356c5c30db2 0x16724a1c5e31286 0x17e4578855d1692)) (q (w 0x250c38d89c30bfa 0x10bc39f86ad09c6 0x170c40e84270852 0x1f2c40b85c30426) (w 0x15f440d84df103e 0xcf2109c8130afe 0x137c1098823099e 0x204c410857d1036))) (q (q (w 0xcf630085968427 0x114416a85790425 0x25e427140238046 0x138a16ac5fd0427) (w 0x137e1c884519306 0x1ab635386f91681 0x61a4a1c66503e5 0x1cfc08181410106)) (q (w 0x6a40d887630f0e 0x202c3d58189168a 0x2c6c271408392f6 0x27461a28b2a8207) (w 0x5d258dc3fb175d 0xaa417b4b2b930e 0x27f25b4c68116c7 0x11a25dbc1050202))))) (q (q (q (q (w 0x29ec5e4c4af01aa 0x1c7a5e5c4c907d2 0x20844068817088e 0x1c7e01188151026) (w 0x282a5e7c44709dd 0x26b2505c2af0272 0x2f4625685bb024a 0x1c7a5e9c5171031)) (q (w 0x205440f88111796 0x5f44118b6d0046 0x1c7e5d68023102a 0x584054825500d9) (w 0x155c2ce855109e6 0xfa42b184af0812 0x2eb4036cbcf088e 0x13245b68023102a))) (q (q (w 0x2e12054c023102a 0x15f418b881b0ac6 0x624276848d0ec6 0x8c40a871f179e) (w 0x5864058bad1042 0x102c279c4eb0e01 0x2a40b08023102a 0x2a6011881502fa)) (q (w 0x8c40a806d16d9 0x1b40db881280db 0x2a4410881f179e 0x13ca036c023102a) (w 0x2054205806d0992 0x169a036cbad0046 0x5f403640a983da 0x2eaa036c023102a)))) (q (q (q (w 0x275423d41618806 0x1b426a8726836f 0x2e3223dc023102a 0x1b60368bab0ace) (w 0x1b2279c56d1755 0x8c40a847b09d6 0x8e011881502fa 0x13142a48bc70f0d)) (q (w 0x14ac5bc8b230b2e 0x11dc205834715e6 0x1b63d58aeb0046 0x1a2c26286dd09c9) (w 0x4940a0832f0f0e 0xe0440382af152a 0x1eac036842715e2 0x1eac598881f1046))) (q (q (w 0x2a52036cbad102a 0x1b43d580831746 0x9f450d406d902a 0x1a6c4e183930bfe) (w 0x109c27286e10db2 0x202c578808396f2 0x8c579852b12f6 0x1e1a275cbad08f7)) (q (w 0x25ec40581a909a2 0x1c0641184b509d6 0x1b238fc4050aa1 0x2a52036c8150e02) (w 0x17042f747018282 0x1e1c26280828e4f 0x1c06411852b0e02 0x286e32c8669045d))))))))) (q (q (q (q (q (q (q (q (w 0x202c578870115e5 0x8c41187ab12f6 0x2d145874701975a 0x20a380c0230e02) (w 0x13ac41140838a56 0x1b44088701096a 0x6bc58744eb902a 0x2044275897b1016)) (q (w 0x1b640a802300da 0xdb40a083f9095d 0x165c2cc85d904b6 0x158452a852b0c1a) (w 0x1eac4bd8bad06fa 0x133c4098af30046 0x16b2036c81300da 0x201c157832f172e))) (q (q (w 0x2bc41be83811012 0x25e42ff44eb8f56 0x1b45b6470189ca 0x25e6018820080db) (w 0x2ee254ac56d0c0d 0x25e428b4aeb86fa 0x120c1e149798a32 0x27f423083c2961f)) (q (w 0x2de628b85190062 0x15245c6c3f90b2d 0x12b425783f516f2 0x112c2cb4b798a56) (w 0x1bf439f8b978ac6 0x20742958b79024a 0x102c2bf85791032 0x15425bcc8150046)))) (q (q (q (w 0x2de40364ba38ac6 0x16c11e406d9026 0x2b0e2008ac296f3 0x2f1e0118bb98a56) (w 0x2bca19dc33b16f1 0x158c2cb4b79978e 0x2f560938330978f 0x1b60368b791759)) (q (w 0x18325bccbc90951 0x18325e4c569141e 0x24ec4054bd78ace 0x2aa42738ab90dc2) (w 0xcfc13e825b084e 0x16642cb85d91782 0x158452a852b0c1a 0x2f2419d855a9573))) (q (q (w 0xd1c1c8433b895e 0x2f6e0a284ac97b3 0x17ba5eec3470725 0x2db218dc5d90636) (w 0xfa456a406d80da 0x2f7e1ac860a95ab 0x23dc5ee4be18bb2 0x2f2c5b64be39016)) (q (w 0x8c409806d0916 0x17042b3860680db 0x18325f2caeb0b56 0x2fa62b48be786d6) (w 0x202a5f5c5d91551 0x15e44ef42338466 0xdac55449df8afe 0x1d423d4bed86d2))))) (q (q (q (q (w 0x1d8c0d68579103a 0x12e45dd8811091e 0x11ee011881f00da 0xd41e680450d3d) (w 0x11ec052841b0146 0x2b4424e845308b2 0x6b43e5880d102e 0x2eec408848f0ec6)) (q (w 0x1b843198023103e 0x138436b898d0d62 0xc3a022c06d0972 0xfe42a8430f88a6) (w 0x172406083da88f7 0xf6e18785a70b5a 0x127c1ed84f108f5 0x29401a8037061e))) (q (q (w 0x263450a8045082e 0x1b8436b81ad0c66 0x112c13e84e10e7e 0x158c2cb8599084e) (w 0x1f2c40b857d1036 0x1d8c2bc881d0a56 0x12e45dd8811091e 0xd6011881f00da)) (q (w 0xde07581091711 0x1e1a022c3471395 0x29625a84bb17d2 0x2ae2084c9df0045) (w 0x15e440e896d0802 0xd441181090046 0x9f42cc881c861f 0x1b8434d83950af2)))) (q (q (q (w 0x10b44b6881c87b7 0xf6c2734633884e 0x159c3b18a91168a 0xf6e3198023091e) (w 0x3fc1d8813b0d3d 0x11f423c84a30176 0x16b438686c51696 0x11545dd84f1096e)) (q (w 0x20241ed88111646 0x2bac1be880b100e 0xc3c3d5897b0702 0x102c3e5880d102e) (w 0xd4411881f00da 0x2e6a07fcb6d0212 0x13c42d6870d0d8a 0xf6c4088b2308aa))) (q (q (w 0x25ec1c08aeb1016 0xf6440d830f0f56 0x207c036840b01fe 0x205408480351046) (w 0x111c5e3403595e6 0x42401a8bad00db 0x120c341403596da 0x3fe49084f51646)) (q (w 0x13845a484270b39 0x28742fe410989c6 0xc3e23285be8277 0x20a1bec4cf15ed) (w 0x3bc0ba43db868e 0x10141fe84a88c67 0x17fa548c45f143b 0x3fc5794ab9896a)))))) (q (q (q (q (q (w 0x8c5b689df0816 0x2a441be4023806a 0x17e42138a62806b 0x12e436b872909c2) (w 0x242c190823281ff 0x10042ce42339552 0x277e2b786089217 0x16da531c56d15ed)) (q (w 0xf5c3824a91963e 0x2bae02b823c8e0b 0x266c27c8ba31201 0xd345b94af387ca) (w 0x25ec4a98808963f 0xc4c1ca4b4986e2 0x2d2440588f717c6 0x1a6c32a895700de))) (q (q (w 0x1cfc37083bb035a 0x10fc270881d1202 0x1d8c5798427087a 0xc4e011880f091e) (w 0x263423c87050939 0xdc411e47059372 0x156c405856b00ae 0x10842878b090aa2)) (q (w 0x138c1f28b0b083e 0x115440787050dae 0x13c56948f79022 0x127c00f80bb16db) (w 0x2dce23c847d093a 0x138436b89b9131a 0x115447b8b89884e 0x8c3e583131022)))) (q (q (q (w 0x13aa189c539103e 0x18a450a8425172a 0x120c09284f10caa 0x12bc2a886e10dae) (w 0x100c5a284e1127a 0x2bcc3b184270802 0x203c1f7881f091e 0x1c7c5bc44eb8046)) (q (w 0x2c2c20f850f11ef 0x10045bc4b9b87de 0xfbc2758b9b175b 0x8c40783131026) (w 0x14ac40c43139046 0x2e6e40d857b1412 0x2e6a570c4d115c1 0x243a189c8150626))) (q (q (w 0x2d242ab8be31662 0x1954212802900de 0xeec28d81ad0d36 0x2074480873f0dc2) (w 0x100c21e843f09c2 0xf945798763084e 0x243e011880f091e 0x2cc621b8bc71039)) (q (w 0x202c2fc83270e4d 0x108440e8b090b0e 0x2d143b183e5172e 0x138c2708b310e7e) (w 0x203c38286d70e52 0x204422a8b8908aa 0x207c01187cb121e 0x60c5b547278a72))))) (q (q (q (q (w 0x11e422784b3024a 0x1b8436b86551372 0x2de20c1c06f09c6 0x2c24405897b15c2) (w 0x107c21083af0306 0x60e4088023101e 0x204c1f784eb175a 0x13ae011880f0e4e)) (q (w 0x8ca393c3bb0a2d 0x17bc2cb82190ae2 0x138c27085c1084e 0x26cc4dc86db01fe) (w 0x866411845508f2 0x204c2cb83fd0305 0x207c28c83af0432 0x8c40787271022))) (q (q (w 0x15ec40c84fb0a2e 0x208c2758a091036 0xc4c2758a09087a 0x208c40a8023101e) (w 0x8ce20086068433 0x17ac5cd8af30ace 0xc4e10c8023101e 0x13ae0118af3101d)) (q (w 0x13ac487c9cd1411 0x15c19a823c89d7 0x255c5e4860d0aae 0x100c4808a090776) (w 0x13ac200843d07f2 0x864011880f0626 0x283c54d8aea8627 0xf9430485570842)))) (q (q (q (w 0x2fb457144eb8ace 0x24044c6852f093e 0x138452a860b0dae 0x2e6c27584270802) (w 0x2f0458e44eb8bd6 0x2cc439f856707ca 0x1b5c27184e1121e 0x2b4a487c4eb0e0a)) (q (w 0x15ec5e94a9b8a72 0x2ec54d881b09f6 0x127c1d7801f009e 0x263423c847d093a) (w 0x109c27086d71372 0x204422a84eb121e 0x8c40787cb0626 0xc4e10c881f102a))) (q (q (w 0x13ae037808d16d5 0x138c370865512ae 0x4945a284610906 0xf8c4d187630952) (w 0x8c407848f099e 0x2a6e1f18b78921f 0x204c4878ae1899e 0x2054011880f0626)) (q (w 0x2ec56942198432 0x243e12c823c8627 0x195e14486570cdd 0x206043808113f9) (w 0x169c2d682d30ba1 0x1a9c38886e903da 0x7c189466f875a 0xc4e027847908fa))))))) (q (q (q (q (q (q (w 0x23da388c1790f55 0x4942754ae387de 0x2cc626884ae963b 0x203c5a4c3e51335) (w 0x7c1dc4b6b8046 0x124a5c4c47d08f2 0x5ea5cbc21916d6 0xdc432a88090272)) (q (w 0x202c3d586c716aa 0x1bc584808908f2 0x22620f8421075e 0x170c2f185850bf1) (w 0x3ac0c28710975b 0x159c5d5418580de 0x2dce22a8b728e23 0x24645d687111045))) (q (q (w 0x138436c86db1386 0x207440f88210802 0x86440a8b97084e 0x2d8407f4b979202) (w 0x2d862b08a8481ff 0x8c407843d15e5 0x15e02b84209777 0x3fa5e0c3f30ab6)) (q (w 0x285428540ff8e32 0x11542e180ff1372 0x285435080a88a17 0x170c28580ff0cce) (w 0x2902054c4550b06 0x17a43d5897b0702 0x1b5c38c851f0212 0x3fe2b0870512da)))) (q (q (q (w 0x26344c783130939 0x1cfc36b8b271372 0x3fc213844509c2 0x204422a80a91046) (w 0x1f2c4098b971776 0x207c10c8821102a 0x2a6011880f0a72 0x1b6c4e189191759)) (q (w 0x266a07fc4e10db2 0x203c084c3ef087a 0x2ca427243138046 0x1b745798427088a) (w 0x208c2e185f90e62 0x13e42a8855d0ac2 0x86441088150626 0x203c05483ef103e))) (q (q (w 0x2952189cb970046 0x10f40c14381899e 0xc4c011880f07de 0x2a640a80a9172e) (w 0xc4e2f4858d0729 0x2c72285c3e51745 0xfbc49e84af08c2 0x129e06a84a68b1b)) (q (w 0x199e1f7893d095e 0x35423c84eb128d 0x24f4257844f024a 0x2d4457c46a187de) (w 0xff41fd8b37089e 0x108c014893f0402 0x207c10c88211336 0x1c9c1dd851d043a))))) (q (q (q (q (w 0x8c40780a909f6 0x10f449f47319026 0x1cc410c83bb128f 0x8c40780a909f6) (w 0x29061f1899a8e63 0x8641dd8731128e 0x8c40780a909f6 0x178c2e2865a8e63)) (q (w 0x145c1dc851f0d56 0x11f41d783c9003e 0x127436689b308f2 0x1c1438c850507ae) (w 0x22459443b988aa 0x1b5c27184e10772 0x203c40688170e0a 0x22640984550046))) (q (q (w 0x8041758a0b0565 0x87401485c70cee 0x10942d385ad0c3e 0xf7405d851d0a2e) (w 0xebc00f83d70a86 0x11e423e849d093e 0x1b5c4dc898d142a 0x1154044842709c2)) (q (w 0x206c3e5880d1026 0x60c044c023101e 0xf8c40f84fb1022 0x20440448023101e) (w 0x2d420c1c81f09f6 0x16442f185c31602 0x170c2fe43b98a3e 0x134441189f707bb)))) (q (q (q (w 0x107425445c5899e 0x2d54227880b0b8a 0x145c1d78b3508f2 0x270c48c8a090772) (w 0x1b5c36c86db1372 0x2240c1842709c2 0x208440a87311022 0x207c05484fb0432)) (q (w 0x138a044c023101e 0x2245734183924a 0xd8455440898152 0xa1431140a986ca) (w 0x1fe42fc42198502 0x170c07f85870b16 0xa1607e817881ff 0x16b21dcc0a90c15))) (q (q (w 0x86a20ec44f0a8a 0x22448085c587ca 0x173232dc023101e 0x2822398c6a70e26) (w 0x6144ab465b8cb6 0x203a0c2c3bb159e 0x86a2e2c0230b8a 0x86e4098a0907de)) (q (w 0x1fe650484f515a9 0x24961f780811221 0x165a4a3c3e51221 0x14ac4cd8a0b87fa) (w 0x2c5c3414b01887a 0x20643c28b1787ca 0x8c407843d1602 0x1bc1428806966b)))))) (q (q (q (q (q (w 0x17fc2108aef15e2 0x10f42cb855d07fa 0x1b8436c86551386 0x2044011880f09c6) (w 0x2242958815166a 0xff45a64aef8cb6 0x111417e85971016 0x203c5778b270e7e)) (q (w 0x14ac40a88230046 0xf9420f42fd8cb6 0xebc578c43d15df 0x26e4341844f08f2) (w 0x2cb25a6c8110dae 0x1e145a684e1084e 0x206459a8023101e 0x196c044881505fa))) (q (q (w 0x272c40542fd9042 0x182413e833f0732 0x10f42b68b450b3a 0x2a421ccc48f0ec6) (w 0x2d4c5968b5f09ee 0x245648a86e0966b 0x2cd210fc21f0b3d 0x2ef21ccc5d30732)) (q (w 0x1a6c2f782ff072e 0x1b845938591067e 0x138439f8af70c16 0xe6421384450802) (w 0xbf4011880f0ba6 0x196c04488151042 0x1b640cd84e285fb 0x2044ea87ab0e7e)))) (q (q (q (w 0x113c231849d011a 0xf8c5db8813159e 0x266c4ab83d707ce 0x126440d8ac90776) (w 0x203c0448815162e 0x10f417e85e10046 0x124c011880f0cb6 0xcb2044c2fd0bc2)) (q (w 0xbf61a385ff0a7e 0x12b21cbc3fd1509 0x204c3c3844f09a2 0x2524565847d024a) (w 0x25ec5aa8b151012 0xe661b9880706e2 0x1b5c4dc898d16e5 0x14ac393465b89c6))) (q (q (w 0x178c213892692f7 0x2c5e1d7871c924f 0x1b8421286550b19 0x109c1c584e7077a) (w 0x1e1c25a866707de 0x22425c8813098a 0x2824011880f102a 0xefc212438b9046)) (q (w 0x28241f78b78966b 0x12d4011880f0716 0x205404484b91026 0x26e4350438b9046) (w 0x139c37086d70caa 0x12d43338427102a 0x1a86011880f0112 0x204c25a843d0ccd))))) (q (q (q (q (w 0x203c40a80890972 0x170c4934b4d8046 0x25ec28f88211482 0x12e44098ac90e4e) (w 0x206c41188150112 0x249e011880f1022 0x1bba5a8c4771535 0x1c6427385e3079e)) (q (w 0x12d45a846ef8dae 0x205404484b91026 0x13ec4938023101e 0x207c1c58823169a) (w 0x3ac38e8adc8717 0x27f41de8a89004e 0x4940a081450f56 0x12d422f89e9095a))) (q (q (w 0x8c40784c50f0e 0x208c25c88130716 0x2f6a38ec8150112 0x17d45e8492788ca) (w 0x14ac41086ef0b82 0x1934481851b0d0a 0x108c25384eb0052 0x160c282880d102e)) (q (w 0xefc0a58809024a 0x28244d0814913fa 0x130438e88110d42 0x13143c3838b124e) (w 0x205441184b91026 0x8c4078089096a 0xcbc16782b48ddf 0x141a38ab50cea)))) (q (q (q (w 0x5dc1cc80711016 0x1a6c32a86291372 0x1b8436b80fd01ee 0x11142738add0e7e) (w 0x1eac00a86ef084e 0x5240a0880913fa 0x28244d081250296 0x168c3e5880d0d42)) (q (w 0xe2c493871d1022 0x13143c38023101e 0x205441184b91026 0x1e121c5c089096a) (w 0xe2c40c83998d42 0x12e4409871d1022 0xe2e04488151046 0x27f4013846b159d))) (q (q (w 0xeec4cd842300b2 0x1954235818480b3 0x1bbe011880f0dc2 0x255c21f8be5012d) (w 0xeec40f8185089e 0x1bbc004800d16d6 0x1b8436b8655142a 0x203c4088089096a)) (q (w 0x2d2204bc38b0046 0x204404b84e7084e 0x282440a8023101e 0x166410b851a812f) (w 0x15843068bed0a5a 0x8040658b36830b 0x1641ff802902da 0x147410e899b0846)))))))) (q (q (q (q (q (q (q (w 0x10f41dd84fb0a2e 0x145c4bd821d17da 0x25c0c284fb0a3a 0x12ec3c3838b096a) (w 0xeec40a80891026 0x25e4088023101e 0x61606a80cd159d 0x1b8432a84eb140d)) (q (w 0x61402c842709ce 0x20541dd8097024a 0x166011880f1022 0x15442a983f30479) (w 0x25e2b080a515ca 0x206427c89010f0a 0xe2c40a881300b2 0x166011880f0112))) (q (q (w 0x13ae0118aef101d 0x155a377cb3f09cd 0x159c0528ae515d6 0xe2c1fc8815084a) (w 0x204c011880f0112 0xd9c5a340a589d6 0x170430584eb867e 0x162c2c7866f0bc6)) (q (w 0x1b6c38c84e70866 0x26cc4dc869b0e12 0xebc23c86c70d82 0x12d44068817014a) (w 0x12ec3c384b70be2 0x16422a88150112 0xe2c29c8813103e 0x1c32052c81d0a0a)))) (q (q (q (w 0x9f427544338d8a 0x14b438785990d36 0x18342e08bed0b4e 0x25c2b08a5509e2) (w 0x12ec3c384b5014a 0x16422a88150112 0x8c4078813103e 0x25c48040a58716)) (q (w 0x8c40780a509f2 0x204c40a80890716 0x2aa418d8200814b 0x167c2cb821704be) (w 0x26cc36d84e7084e 0x14641d783bf08f2 0x13ca18dc52b0a2e 0x224504831b096a))) (q (q (w 0x204c22a80a509f6 0x20541c58059103e 0x206c5648023101e 0x2b142c64059814a) (w 0x199c1f78427084a 0xeec04484b5102a 0x802052c023101e 0x2b3c0168125006e)) (q (w 0x2c74212402d895a 0xb423083e31346 0x8742138ac50776 0x13ec393851d1482) (w 0x12d440a83bb014a 0x203c1c580590112 0x1a8402c402d8046 0x12a201bc02d1022))))) (q (q (q (q (w 0x12d422780a587c6 0x8c40780590112 0x163610b820089d7 0x2054504831b09e5) (w 0x203c1c58089096a 0x13ec01688110046 0xcea016c4eb006e 0x22425a878507de)) (q (w 0x8c40780590716 0xb6016881909f2 0x16bc34140378b8a 0x16625a809714aa) (w 0x204c02c80371201 0x2054044838b005a 0x282201bc023101e 0x204c1c5802d1272))) (q (q (w 0x16601b88150112 0x25e2b68af71509 0xdc40d80591591 0x1661fe899a806f) (w 0x22425a845f0149 0x8c4078037005a 0x268c25384a8814b 0x1fe41c5431b87c6)) (q (w 0xc6a016c037005a 0x22425a802d087a 0x8c40780370716 0x2941cc8810805b) (w 0xb60168819006e 0xde25a86671411 0x204c25a8a411535 0x205404488230972)))) (q (q (q (w 0x199c5738023101e 0x208c25c8813096a 0x8c40788150112 0x203c593873f087e) (w 0x29640a802d0046 0x108421183f116ed 0x22425c821a8677 0x8c40780a5102a)) (q (w 0x234589421b9046 0x1114594408d8102 0x249c046833b0436 0x204c2628787014a) (w 0x22425a88230972 0x8c4078815005a 0x1cfc4928784811b 0x1e1c493802d164e))) (q (q (w 0x204c05284b5098a 0x205404488230972 0x23440c8023101e 0x29622a847c811b) (w 0x176a10dc3e50841 0xd9c5eb433b863a 0x282410d8b091016 0xb425a8023101e)) (q (w 0x204c25d8787011a 0x203c21f88150112 0x20540168b290046 0x2ac1108bec8717) (w 0x115423c4399815e 0xffc1cc860c894f 0x28221ccc42107fa 0xe62275c42107ca)))))) (q (q (q (q (q (w 0x1e1c1c584450312 0x12d404688130976 0xb4011880f0112 0xc9c19d4399902a) (w 0xd9c152860b073e 0x203c1cc8b091016 0x1e1c0c484b50046 0x1d8c04488130976)) (q (w 0xe2c016808d168a 0x24e404b4327902a 0x11141938813096a 0x203c1c58b270e7e) (w 0x2054044802d0046 0xdc0444097811a 0x10fc04b8023101e 0xc6a01bc023101e))) (q (q (w 0x8c4078037088a 0x22425a808d012e 0xb601688151652 0x240201bc5c3156d) (w 0x125c18b83bb170a 0x108c1fe87631042 0x203c016843b0842 0x2e6c2cb40898046)) (q (w 0xf941fe80891412 0x203c016843b0842 0x115449140898046 0x16440c408d81e2) (w 0x206c504857b170a 0x122c410831715e6 0x10ec2d1808d1022 0x166011880f005a)))) (q (q (q (w 0x16404bc17d103d 0xb4409808900de 0xebc4f340598ec6 0xf8c408841f01e2) (w 0x2682193c7ab0916 0xdc1a388090296 0x6241938821062e 0x1d8c0e0880b0366)) (q (w 0x25c21d84ef037a 0x1eac02c808900de 0x7040d981bd1016 0xb421d84ef0312) (w 0x2264118023101e 0x2220d9c4550f51 0x1202044c02d09ae 0x13ea193c49d13ae))) (q (q (w 0xcee49f841f07ca 0x122c1dd8a851201 0x8c407802d0876 0x129c0db86c08717) (w 0xebc1c5881108aa 0x10ec27789e3080a 0x12fc011880f005a 0x2243c388231026)) (q (w 0x24041dd833a836f 0x8c407802d0876 0x27840bf8ace8677 0x167428e844f014e) (w 0xff41cb84fb15f2 0x5fe211841f07ca 0xe2c40c85630f09 0x170c19d817f0776))))) (q (q (q (q (w 0xb421d848b1042 0x12fc2d18023101e 0x2243c388231026 0x164583417f836e) (w 0x16742488a6d09d6 0x170c13e855d1042 0x27dc2fe83930bfe 0x1c1440586910e52)) (q (w 0x5fc40884551622 0x8c407802d0876 0x1e1c4118813097e 0x1660db81890112) (w 0x1e12044c9910661 0xcec40c84f90da6 0x10ec24583e31336 0x168c011880f005a))) (q (q (w 0x6de2648a9a82ff 0x8c407802d02fe 0xb404b80590b46 0x25e2648b7880b3) (w 0x1bc04681810f55 0x624408876309d6 0x10ec02c84d509de 0x12440168023101e)) (q (w 0x1c420bfc02d0916 0xb402c818189aa 0x204c504881f02fe 0x14ac5978b9a82ff) (w 0x10ec245856d0b2e 0x8c407802d00b2 0xe2e26a84f28677 0x5fc19d802d00b2)))) (q (q (q (w 0xc6a0bfc02d02fa 0x10ec02c817f0996 0x8e011880f005a 0xb629885eb0771) (w 0x2a402cc4050c11 0x2a9a054c5310bd6 0x1354277417f81de 0xcee2f586068637)) (q (w 0x182a1ccc0ef1565 0xcec2cb43b98bae 0x2a4016433b8ada 0x2a6097849e805b) (w 0x13ae41b857d1055 0x1122e2c3471049 0x131457d40458972 0x19be18b883c8ccf))) (q (q (w 0x1a0e25c898517b9 0x20fa350c4f50ab5 0xd342ff470586aa 0x1c761de89568e23) (w 0x188239fcae917b9 0xe423c2c131026a 0x2f723e5c311069e 0x187a3fcc347147e)) (q (w 0x2742404c133026e 0x112c4ed480f8976 0x205e1f289129027 0x2066008800f0fa1) (w 0x135c26a87050f11 0x206e136851a8e0b 0x1636014826f0b19 0xff440ec2710b39))))))) (q (q (q (q (w 0x20e4403841f0846 0x20dc2be882b0aea 0x208e25d898e9043 0x201a492c00b1031) (w 0x13e42a9893984d2 0x158c2cb859d0a56 0x158c410497b9042 0x1e2454587ac93a3)) (q (w 0x12e425f81371062 0x187c24e84a3096a 0x2f42a886e907ae 0x16ac00f84f103da) (w 0x1154253847d0b4e 0x276e29c87cf1052 0x6243b287fd104d 0x1e24277848d0382))) (q (q (w 0x12d425c84bf1062 0xe407081128ffb 0x19640758b1f0632 0xb4424486ad0566) (w 0x16a4227845908a6 0x19cc31b81ed0b4e 0x2d0437a86f70d3a 0x1f3c414848d0eca)) (q (w 0x17f42fc82511066 0xa9441340398b86 0xacc21a83470e82 0x116422982d10d5a) (w 0x19cc0f685a70b52 0x13845a086f50d3a 0x1ff42fe80391062 0x270c36e89db105a)))) (q (q (q (w 0x18a44dc898d142a 0x1c6c390869b0c82 0x170c2f187230e32 0x208429c88331052) (w 0x165c28f883b0b06 0x2a14282859d04fa 0xe64bd883d13a2 0x13cc1fd89390aad)) (q (w 0x27442ce8039107e 0x2f7201cc82112f6 0xdec3d688250332 0xa5c41387410706) (w 0x201c2ce827d052a 0xdec2e288268227 0x44c2ae85fb06ea 0x1c8c38d869b1386))) (q (w 0x147c40385c30bc6 0xc6626784f28227 0x14ac229c81b0b3d 0x20fc089845288b3) (w 0x201c22c883d0632 0x2a64415857f106a 0x208441d8039105e 0x73)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(17,174),(22,9335174030111037464750),(26,1139547611231641815),(27,37783396492972694723559456),(28,8929309613548117606454),(31,109412682498185),(34,37782510941170765541015584),(43,936862535503929483),(44,139104597287100),(54,132506923630817),(64,932340790176391311),(65,5050916748228279694518374927663136),(68,1562782060006162458),(70,34759975013172765759053838),(72,851278747542053002),(75,1089994819580379338),(82,1540294300586926102),(84,12765561280206010277917),(98,916177787583101432530488442964),(127,4612231017211802427484),(129,3579082729299630096406),(131,1139544311555596466),(132,8892389116448727556303),(157,37783211921949166198521888),(171,986403780672577675),(176,1139547061408727249),(190,16309297326),(191,227808473021290068920909422617),(192,1139547061408850145),(193,207264452149280),(194,1040449725315375251),(217,36574286205931623916429337),(219,1089994819580379343),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,99515601338502),(246,194620672491619),(249,1324114368224616454),(255,1040449725516660871),(256,819750800968704134),(257,1035927981128999046),(265,209463475404832),(266,127243279689435022388150280),(268,123616834470152191827386402),(269,129206576603278),(271,1085495067505270953),(279,1342130966025822218),(281,139104597410001),(283,1062978718233223343),(285,8966176068551625236614),(286,837765199746654346),(287,1053944578930204810),(322,10551929453568162258958),(345,11289668611578937106450),(346,11289920813158069854226),(347,11289920815357093109778),(354,837769598330101906),(355,1089973376620331187),(356,1089973376486105234),(357,1089973376620322962),(362,4612208489316651335712),(382,940929335145896711482962829362),(391,1094498968963268755),(393,113650833504979998216749088),(396,1139547061408899291),(397,139103322112160),(403,27808651550416138681237526),(413,1139547611097432272),(414,9335156015712461103312),(446,1139547611231781083),(448,1139544862318485723),(453,1139547061408899297),(459,1117025214175772875),(460,16926990841650492131713038),(470,1805998431794692162),(476,1139544311153000629),(490,15200585535083281694728),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1486246156383641610),(526,13651540937295543025707),(537,3039575),(552,176478126571552),(557,12470404365078758055954),(558,12470512453668838203410),(573,129758144512209),(595,1540294300586926150),(611,307039356319764441765111152668),(623,3579082717203525992480),(629,128656686366774),(633,1139547061408899292),(635,15705358563),(636,16242229475),(637,16242262243),(645,132506923581647),(648,11806353092076122865689),(659,13282196226605860044872),(660,13282160193960348811304),(682,1058470171138973869),(687,1639371844329750572),(704,1819515829223211086),(710,100067437764751),(742,13724918087124272185396),(743,13724936101522781667380),(744,13724936103172250435636),(770,136355885326525),(777,14351864145614343323654),(778,936862532081139847),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,37783396492986988710264861),(787,3514655),(788,3547451),(789,37782916774058281973399612),(792,3481873),(793,10551785325735635533849),(798,3449113),(799,3514649),(800,3547417),(803,3416349),(804,3514653),(805,309517654212945806846964482062),(809,2810177),(810,3547423),(811,277328793864097631546246447120),(812,14647165183078376472610),(813,2332739577028116335811932637642784),(814,963869287847886934),(815,1783487032204247118),(816,990912324880752787),(817,3186983),(819,4612122903329129103389),(822,3350827),(823,9150404751430072582169),(828,3383607),(830,3449143),(832,3547447),(833,309514329630138468605683433504),(834,3416379),(838,1693419988129865753),(839,80273610948675),(845,3547457),(846,3187043),(847,247613397955916365074981273606),(848,1094503917571096746),(849,1787984033285210178),(850,3252579),(851,1824012830304174146),(852,1837523629186285634),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(865,188572754477088),(866,3514711),(868,2842945),(869,2842911),(871,1418702609883824188),(873,132506923581659),(874,711649014735487006),(878,3514721),(879,1035908187906162790),(881,1089951383434608754),(882,1080944184179867760),(883,702641815480746012),(887,4464634540575601328160),(888,1116972981198831736),(894,436892596644823057),(895,8523377662784412475530),(896,37782916796576829731733536),(897,11585118278274758623261),(898,8302030228746867810358),(899,203967528075320),(900,3416435),(901,3449203),(904,14020088505352482938909),(907,8892393619499001766096),(910,118211392684167),(911,129207784677578),(914,810746350761476242),(915,1044962122311327951),(917,209462804234310),(918,11806208973589243494429),(920,297140974715023048831985532980),(922,1121528814205984976),(927,309517654212968340240143351840),(962,123615100291544634567647238),(980,4464634531228745654297),(997,11806479223652350337056),(998,10551893412126692425745),(1000,819735405792378934),(1002,837749804301860922),(1004,864771402066083904),(1006,132505983910064),(1008,927821796849270862),(1010,1747451636638875714),(1012,981864992377716826),(1014,1008886590141939808),(1016,139104597450977),(1018,231455318769768),(1020,37781330205425513064038426),(1024,1139547061341700304),(1026,1134987379708313724),(1028,122407096840658888262115334),(1031,3579078213603831447581),(1033,139104395591825),(1035,129206509232273),(1036,6715425585332478853174),(1038,1085497266528444559),(1040,1053956675303030838),(1041,3579078222947868188698),(1147,8929282601847367581898),(1148,136355549659256),(1149,15436726385),(1150,126453434687504),(1151,113813010628689),(1152,16108011694),(1153,3383583),(1154,2629919),(1155,1445673074652561430),(1156,11437373169657520209951),(1157,132506990649520),(1158,10551947470165694996502),(1159,1067455377946534026),(1160,113813010653326),(1161,113813010899089),(1162,1589806406348177440),(1163,1292568830941724704),(1164,3449209),(1165,3088705),(1166,36574286156377732552261664),(1167,8264979067335235330075),(1168,1094503917638443206),(1169,3210102781589172961294),(1170,819754099772031030),(1171,1094495670428213395),(1172,4464634536726169583648),(1173,1585320400517603359),(1174,8486484160886587252763),(1175,2892063),(1176,3088695),(1177,3383611),(1178,240188176272792579633177690143),(1179,8855148803293056737310),(1181,1950094376806252576),(1182,1058466873409683663),(1183,1117024664487215302),(1184,113813078196366),(1185,1819510327235371014),(1186,8855419025868775497821),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855139778499468304443),(1191,1058439931279917086),(1192,16108011627),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1008885485730537503),(1197,1094477525801844870),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,10551974489564368805902),(1202,837771247731761298),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,7490080713748104462364),(1208,1013430877135569050),(1209,1044962122311065775),(1210,1139547611231568050),(1211,19647258394216945615552526),(1212,8560329705972183711912),(1214,5940563246797531381790),(1215,963850593868234838),(1216,3121523),(1217,2892097),(1218,1445708812874547232),(1219,1292586425543950368),(1220,3121473),(1221,707150362641645626),(1222,3383643),(1223,3579082731498653351962),(1224,2842939),(1225,2580767),(1226,3121499),(1227,8265136760946588352608),(1228,1292583676697788442),(1229,1040449725382910154),(1230,123709823770784),(1231,139103322103968),(1232,120960977592474),(1233,139102919450778),(1234,9335065931070697062478),(1235,36574286156372784414244886),(1236,176479737380920),(1237,2629943),(1238,1414228693312036890),(1239,12654984380961251581974),(1240,1292563883072208918),(1241,3449175),(1242,2810143),(1243,3210048751038095417370),(1244,3383639),(1245,3088727),(1246,2547999),(1247,9150548936445525671993),(1248,2892119),(1249,3416445),(1250,131955221053470),(1251,113262583488576),(1252,131955221332032),(1253,3579082717203525926944),(1254,139104396050640),(1255,1139547611231699122),(1257,1094504467595583658),(1258,3416411),(1259,2842967),(1260,9187528005075795230806),(1262,1085494517078286505),(1263,1139544862318100653),(1266,3210048738393644515342),(1269,131957100101662),(1270,126457662914590),(1271,128656686170142),(1272,1134992872366907451),(1273,8486340029205837258813),(1274,8929061886975671803965),(1276,9298212941231439749181),(1277,19647110820264355939139598),(1279,126458200178774),(1280,9150670557827942449320),(1281,16108044391),(1282,8486340030308973068315),(1284,16108044462),(1285,132506722107595),(1286,9298167939323382202461),(1287,129206173802669),(1288,1040445877024571527),(1289,3039547),(1290,3383667),(1291,3039553),(1292,1445719259778662450),(1293,262473513392650549699564290058),(1294,15906595026),(1295,3039543),(1296,968387732895285383),(1297,1445688469694595098),(1298,16616688732438838669006218255830958086),(1299,2028404384168011861222355525255174),(1300,1693481561117065272),(1301,1693419988063002680),(1302,9298275992726473170974),(1303,3088755),(1304,226507516444728),(1305,132506990542897),(1306,1855518784631472160),(1307,9150639008432972570679),(1308,13651153631026661179442),(1309,4464580470988974899222),(1310,1116976274834137143),(1311,1445688469694529562),(1312,1040451924875935951),(1313,6863008486290155315225),(1314,3121467),(1315,129207784136843),(1316,1058466322848465038),(1317,129207784038539),(1318,11806461178466844147744),(1319,1139543212648317098),(1320,1666466560019808306),(1321,103674724075314191601696800),(1322,1139544862318485724),(1323,7084261359569871495198),(1324,13651108582383788974135),(1325,139102919475402),(1326,1445686270402904086),(1327,139104060407989),(1328,11585073225236054728730),(1329,1139547611231822044),(1330,132506722107441),(1331,206724628684856),(1332,9298086821201158496334),(1333,1058466323049865370),(1335,9150449786876590481433),(1336,12886204480),(1337,1094495120404332698),(1338,1040449725315760270),(1339,123709756620954),(1340,114363102093451),(1341,129207717552338),(1342,7084252354570109820987),(1343,936862535503962271),(1344,12885426206),(1345,14698561690),(1346,1117025214578606288),(1347,7084401006900703273116),(1350,132505110683697),(1351,1085491219147604166),(1352,1099011914909565142),(1353,1585329197751205905),(1354,139104597450972),(1355,139103993290906),(1356,1058466322915647686),(1358,157785757728790),(1359,157786428899360),(1360,3579082699059637731350),(1361,8154158991850325925910),(1362,10551929440923711389721),(1364,98967724851368),(1365,309504657042854804172140847118),(1366,1099011915513651410),(1367,1292566082363932698),(1368,1139544860908822701),(1369,16926990841650492131688462),(1371,4464634519132641361952),(1372,1711489362825150524),(1373,1121528813870252208),(1374,3579060207452397240342),(1375,132505110650929),(1376,931027632500442595833430671385),(1377,16175136989),(1379,3579028655864109285390),(1381,10551803340134145040406),(1382,5756068777307792465944),(1383,1040449725517127830),(1384,12765709902292852490266),(1385,32039412249651836778266630),(1386,139103993348315),(1387,139103993348303),(1388,1292563883072307222),(1389,16926990841650492131721238),(1390,3579028655864109285398),(1391,1585320400450560032),(1392,1139543761330290895),(1393,8929282601847367581903),(1398,1589839395724034140),(1399,129206576603334),(1400,132506923425990),(1402,11326598117525976858630),(1403,1139547611231781084),(1406,113813010128967),(1407,114363102478471),(1408,1121528813870309583),(1409,11585118263981107462170),(1410,1085491219147604103),(1413,1035945575999725770),(1414,29319845686869884500393998),(1415,116012302786694),(1418,10551929453568162258970),(1419,113808983597127),(1420,307044495029306091031178526772),(1421,1094504467595583709),(1424,8560329705974331457735),(1425,1044962122311319758),(1426,1040455772629418119),(1429,29319845686869884500394006),(1430,1058472370632261839),(1431,1058472371370508495),(1432,120410080518298),(1433,12765561280205473407007),(1434,1040445326933213319),(1436,129207382008018),(1437,1135043461848514770),(1438,139103993290962),(1441,132506990280849),(1444,1058472920455184591),(1445,3514715),(1447,4464580475937112916000),(1451,1783487032405606444),(1452,139104597410017),(1453,11584825526706189361181),(1454,11584848044704326213661),(1455,1035948325181456591),(1456,9335169526511544615120),(1457,1396214294534086678),(1458,86441553801710807428620317),(1459,1558361475721682970),(1460,1950157048700657686),(1462,32039412249651837382311942),(1463,8296213655892576140887563882840074),(1464,1012672734756945604285477224482),(1466,284744042757759830836367278102),(1468,1089992070801309898),(1469,119861130453143),(1470,15100780689),(1471,1121528813870358736),(1472,134156727500883),(1473,4464580475936844415008),(1474,72846488431799445993488416),(1475,134156726722611),(1476,103375185313601849316196424),(1477,120410483581070),(1478,132506990739659),(1479,1139544860908806301),(1480,26297161982271606736691214),(1481,626470506182420868840662876304),(1482,1288108110657085466),(1484,9298276039463637147858),(1486,277331515939669829995897307180),(1487,2271889873848535090615370251567138),(1488,931024605758256125913531342870),(1490,10552235715936553009183),(1491,12765709898993713274909),(1492,1139545411738632373),(1493,1139547061408858332),(1495,1094504467595583690),(1496,129758144512221),(1497,132506990739537),(1498,1044962120432017577),(1500,136905372786909),(1503,139104060145821),(1504,1058470171206344843),(1505,1558357077675171922),(1506,103375628089504463476916294),(1508,1139539913106604205),(1509,1090000317541212374),(1510,1058466873409249419),(1511,132506252443808),(1512,777500098112323837167787278395),(1514,11584825526705652490269),(1515,139103993299132),(1516,11806479192865622130720),(1518,11806479192865622065184),(1519,1139544860908806325),(1520,1139547609687875765),(1523,1139540462862180509),(1524,1139539913106366621),(1525,9335174032306101125288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc4158aef1041 0x99c4034113906a 0x14742b1859d13a6 0x208401c811309ea) (w 0x15e4577882a8073 0xe641080391072 0x1bf4089c3830f59 0x114e40384af024a)) (q (w 0x20bc08981390df9 0x112c3a0840108a6 0x15e441c84471062 0x100c1fc8237104a) (w 0xf72089c8070072 0xe0c4034453868e 0x254c037895688b3 0x1b8411b8655104a))) (q (q (w 0x1d040cd8a93100e 0x10f4201843f1072 0x44c415803907f2 0x201a22cc4590f5a) (w 0x15406a87d10126 0xfbc49e84af12ae 0x44c41580390802 0x10ec22c88308b8b)) (q (w 0x20bc089882b0072 0x2a7448641138b8a 0x10f441c445988aa 0x15f441585c58aea) (w 0xe601c8113106e 0x1092089c5c30bc5 0x100c2ab4637811e 0x1ab636b892a8ce7)))) (q (q (q (w 0x15d441b82390ce5 0x23c210843d1072 0x167237ac80707ce 0x158c2ab86f784d2) (w 0x15dc41c8807087a 0x165a3fec3e5106a 0x142c21e85630a1e 0x208613b84209037)) (q (w 0x194c5ee49398aae 0x20942538199050e 0xdd41bd882f104e 0xf9440b8b790e82) (w 0xebc27a883b105a 0x101440d88390776 0x156a329c567107e 0x1eb449c86531042))) (q (q (w 0x1ff440383e514fe 0x270449546538072 0x1eb441384a71037 0x2de41c18375105e) (w 0x100c4188baf1076 0x194c21384010876 0x1ff41dd882d100e 0x194e01c83af07ca)) (q (w 0x1ff62ff8a8d0725 0x132404b84650951 0xefc3e883bb07c6 0x194c41b857b106a) (w 0x12a204bc6f50072 0xf8c410c4af01aa 0x15ec41a83bf0fa2 0x1bd401c8653106e))))) (q (q (q (q (w 0x10045bf84929273 0x15d441c80971272 0x20dc2bd88350776 0x28d204bc0390ca6) (w 0x5dc41389030e0a 0x9f414a8129031a 0x16743c4806f0e82 0x124c26b84211226)) (q (w 0xfec53f87ad0e6a 0x20e44038401080a 0x15ec41a83bb0aea 0x20bc01c8653106e) (w 0xaf42de4705812e 0x178c41d844f0b82 0x26e448c84a708f2 0x20fa2dec6910d2a))) (q (q (w 0xe4c19f83550c1a 0x9f414688190b7a 0x167428f852d0a1e 0x192a2dec3af0b2e) (w 0x20fc0378355097e 0x15741fe856d0842 0x209c3c481290b7a 0x6240e381bd0f5a)) (q (w 0x124c24b8bcf036a 0x20b42ba8839100e 0x20d41df87d10776 0xe432988370af6) (w 0x1c1404b882f0dea 0x1c6456045bd907a 0x24e61b4860a8c97 0x171632985c5106d)))) (q (q (q (w 0x20d44bdc56d0e69 0x20e42e285bd0af6 0x270632988370aea 0x20943c4814302d9) (w 0xf6c19f835501ca 0x137425c8083092a 0x20bc37a87d10776 0xa4440c8705012e)) (q (w 0x20fc1468039077e 0x29fc3d68199080e 0x1d0439a89c107fa 0x167c14a8827052e) (w 0x16f42bd88350a56 0x15d441c88070b8a 0x279204bc653106e 0x10843b2806f01e2))) (q (q (w 0x66404b88310922 0x1d041fe8a7f0f5a 0x167c14a8297104e 0x17142de852b0e6a) (w 0x20e441a83bb105a 0x20dc2ba857b100e 0x25e01c83af0ca6 0xda072c1f50a31)) (q (w 0x158c2ce45bd868e 0x143c13485988b8b 0x2e32329c5510aae 0xe413485530a1e) (w 0x15fc41a857d106e 0x20ac40385791072 0xfe42ce46f5812e 0x20ac2bc88390dea)))))) (q (q (q (q (q (w 0x20e44038653012e 0x20dc2bf88350af2 0xe404b882b0afa 0x15e441b88390ac6) (w 0xe604b882b0afa 0x25e25189d708f1 0xfa329c44309dd 0x88605580af0442)) (q (w 0x31e0b580c702dd 0x1bd612d825f0c19 0x16e2101c21d0405 0x1672382c2bb0baa) (w 0x4a40bb47d184b6 0x20660d38780900f 0x21e1de80870845 0x16a24e0c4cf0959))) (q (q (w 0x7bc51d49d1855e 0x276e28b851d0a3e 0x27860f3828d1401 0xe4a4f1ca2f0b4d) (w 0x33c0eb49e5947e 0x27a620084ae93cf 0x16fc2db82e10589 0x27f61e2848893ef)) (q (w 0x16fa503c45f0b7d 0x28be22f85b705c2 0x117c51782c50b7d 0x147410e8200945f) (w 0x6941c945178a2e 0x243c2a84a35868a 0xeec28e490f8ab6 0x29b64f484209477)))) (q (q (q (w 0x16b2544c3ef0ab5 0x1643054a8b889e 0x2a3650985aa80b3 0x155a54dc2af0b55) (w 0xbd254ec3d70aba 0x250453a4aa7855e 0x13f451349418776 0xeec28d4ab5874e)) (q (w 0x122401583c49583 0xa4015851c878b 0x278e4f185e2958b 0x14620abc46902ad) (w 0xcdc16244698a56 0x18241fd82dd0ab2 0x16dc06b85670c0e 0x156a19bc5d30b72))) (q (q (w 0x2aaa2acc55307fa 0x1f0c43588ef00ea 0x2b2644a875710a6 0x1d2444d82870ff1) (w 0x15e442247f98af2 0x2b943fc89c695cb 0x4943fcc1891592 0x125425780ad09de)) (q (w 0x14741e086ff007e 0x2bfc56281fd0706 0x8a415481d5047a 0xce416281eb03d2) (w 0x2c3c28b403f81ae 0x2b2600382391782 0xaa401f87f90245 0xbc16f89650452))))) (q (q (q (q (w 0x9a401280ad15fe 0x1bfc2578125158a 0xe0c0ea81fd0a3a 0xce416281eb047a) (w 0x2b2411e837501ae 0xff420385630a66 0x7ac0f484050806 0x35c2ac8339058a)) (q (w 0x167428e8532804b 0x8f4241826904e6 0xfa41f683f91522 0x7ac2f780250aa2) (w 0xce4162896503d2 0x16dc06b83370ab2 0x3f423e40258b72 0x1ec40cd8744807f))) (q (q (w 0xfa453b47f990c6 0x1ed4093879092cb 0x49c3cf4a77908a 0x138a562c8530f86) (w 0x15942a94ac9898a 0x2ba607e8ab295cf 0x16c38f84af1521 0x2c3ea4aeb80be)) (q (w 0x1b52579c011001e 0x2be6008800b001e 0x2c00780110fb1 0x1664201859e95f7) (w 0x60e0c185e6960f 0x5360a681510fb1 0x217a0a8c4f50a39 0x14621dbc867076e)))) (q (q (q (w 0x15bc4f04b0989ea 0x8c42b48552961f 0x10bc21b88949623 0x12e425d87a49627) (w 0x2c7e223859e963b 0x2c9e42584bb0f15 0x27f2594c5610b31 0x131445e4b3788c6)) (q (w 0x225a59fcb1d0f2a 0x174c3044a6994d2 0x1b0e36180a49683 0x28325a2c5c11701) (w 0x96457c4a0d967e 0xa441468af8967f 0x2b9e1188ae6968f 0x29525a6c149095d))) (q (q (w 0x18325a8c5611752 0x14ac2cc4b538802 0x1f462b787d096ab 0x10142ec83590c11) (w 0x14c410f435997c2 0xcf42f7421f8802 0x87e2988401043e 0x1a6436e8bb309cd)) (q (w 0xe4c13e8598867b 0xd743c081a9067a 0x14c42b6860d067e 0xdc43d8433d843e) (w 0x111c19d433d867a 0x2be410f833d0f76 0x1584304421f86b2 0xcf62bd87c08677))))))) (q (q (q (q (q (q (w 0x14ac3df85eb14aa 0x1ec4519880e96d7 0x1e042b6860906c2 0x133c26d84010f72) (w 0x2be43f887bb16d6 0x87c3d785310bd6 0x87c20089cc843f 0x27365a387aa8fe3)) (q (w 0x87c4e6856d0b31 0x28ce2ec8606939b 0x176430582e30bdd 0x87e10f87f1139a) (w 0x1ee23f8c3d90941 0x2b3c3df49cd8972 0x2d1e3e189c50aee 0x7d4162800d121d))) (q (q (w 0x175411d8af903ee 0x7de27a85b70b7e 0x35c2d98aeb0da9 0x2be40fa87aa8477) (w 0x7dc11d85b90baa 0x2ebc2b584f50ab2 0x8ec2dc4aeb87ca 0x2bac28c423b8b6e)) (q (w 0xeec27a823b0bd6 0x8ee27a8559077e 0x17e2575c52f0a31 0x5b43c084bf0e56) (w 0x1edc23280d50f72 0x2f0436a472b889e 0x177c172872a96d7 0x11940658a910b82)))) (q (q (q (w 0x159c3e48b3b16d6 0x157420284070806 0x32e27a83e5175e 0x156c395c2390f55) (w 0x8c429b897896d7 0x8ec0654b7383ce 0x32e1d783bb077e 0x14642968b470785)) (q (w 0x13d457c823d03ea 0x2cea11dc05f0196 0x8ec12b8b1b0c1a 0x2406b82bd019e) (w 0x2be211dc54d09ea 0x14b4306859d04b6 0x79c1bf823c968f 0x175c1628b470a6e))) (q (q (w 0xfe437f8b3b1522 0xf04591854d1636 0x32c02f823b0daa 0x8c43d5423b89ea) (w 0xfa411d46ff95f2 0x24233423b8672 0x118c36a43398786 0xfa419c4b478782)) (q (w 0x8ec2df8b4716ef 0x8ee06584f500be 0x2e0623283f50da9 0x8ee27a823b0ab1) (w 0x2cea5b5c4f516d6 0x13d45a38b8d8ace 0x2e325cbc23b175e 0x2dac5cb84f50672))))) (q (q (q (q (w 0x8ee11d8baf0196 0x13d406586d31389 0x14bc59f423b8476 0x2ddc5918559175e) (w 0x175406584f5168e 0xc40fb4b3f8476 0x96457c852f0a32 0x7de11d84f5175e)) (q (w 0xfe41fe87351389 0x1754065855903ee 0x7de59f84f50476 0x2cfe2dc82b90049) (w 0x2ddc4874b6b89ea 0x16e406b82c506fe 0x925bbc4f50b6e 0x2d1c5b58b77057e))) (q (q (w 0x13d40fb85b70b72 0x1562012c23b0196 0x9439580cb89ea 0x7de2b18536804b) (w 0x2be415c85b90baa 0x8e411a8baf0a2e 0x147410e800700be 0x8d6012892109ea)) (q (w 0x8f406b81fd0da9 0x175438285b70b72 0x1b540fe823c8477 0x16dc2dc80d70576) (w 0x2be411d81f68573 0x13d428e821d04b2 0x7de11a80251242 0x7ee0fd83790479)))) (q (q (q (w 0x12e43c0897d02d1 0x128c24e812f096a 0xaec3fa86cc8577 0x1ee43db87a90ec2) (w 0x1b545c0846301aa 0x1eb43d581fd129e 0x2cec3e4844f03f6 0x170417282e70bae)) (q (w 0x7ac11d82b90f8e 0x248428f84f50a3a 0x2ebc1eb8235004a 0x147410e86ff03ee) (w 0x1564012892109ea 0xfbc210402589ea 0x110c045842083ef 0x16cc06b82c883f7))) (q (q (w 0x26042fd423585c2 0x113c5a580a88477 0xaee01287c48573 0x115405284330b59) (w 0xb260c58632857f 0x1eea2d9c66d0d5d 0x18ce4ac873b0362 0x19ca37fc4cd12e1)) (q (w 0x1cae277870587f2 0x2dea3d4c40316a5 0x22c04047ab890a 0x18ce31987f88103) (w 0x2ad2392c0110e49 0x140c39841d183a2 0x1fd62ef85b88e63 0x1fe6003800902b1)))))) (q (q (q (q (q (w 0x2c824a7c4b50959 0x29b2490c92109ea 0x144c101495987de 0x10bc3ae40318062) (w 0x10bc3c8497d9136 0xf5c04b4ab58e72 0x146204bc421075e 0xfec27745378a6e)) (q (w 0x154402f823c9643 0xb942f74b3b8aa6 0x1d3c218888c85cb 0x24c04786d48863) (w 0x2dae1a683dc968f 0x2c00780110de1 0xf0e1e1851c96ef 0x2dee45485c31159))) (q (q (w 0x17f25c0c4070b2d 0x16624cacba7132a 0x11542d34b8d8a96 0x2e6e2ed89de972f) (w 0x2c007801103b1 0x2ea600881d29747 0x2eb647785c311d5 0x2ece3d184bf1175)) (q (w 0x2cd25dbc4ed1615 0xfcc2ad4b358126 0x2ef62ed86089777 0x253a5e0c7090b51) (w 0x26041ee494f889e 0x127c5a285fc9303 0x2f1e2bb87be968b 0x2f4e3e280250f81)))) (q (q (q (w 0x182a5edc2af05ed 0x2a341994ab19562 0x12bc2548125089e 0x3c0058012951b) (w 0x2c0ea4be38022 0x2c3f04be58022 0x16625f6c011001e 0x167a5f7c5ef0c06)) (q (w 0xa842988bf18f52 0xdd40168bf097e7 0x18242c985ee805b 0x2fc609387948b27) (w 0xb25fac17712a6 0x14ac4bc45938b26 0xdd45f5859292f3 0xb6016829b17e6))) (q (q (w 0xd942c9c3751551 0x193a1b0c02d06c2 0x174c2f74aa98e16 0x22341ec88ae97d7) (w 0x2fc609c8bf087b3 0xd84150853117dd 0x15bc2c9402d805a 0xa860168325063e)) (q (w 0xb4192831f0b25 0x16642f689de863f 0xc7c1b2829b005a 0x3bc3b7402d8542) (w 0x2c3f642a181fa 0x1e0218fc00f0022 0x1e2a192c12f0272 0x3c442343618252))))) (q (q (q (q (w 0x20b22c9c7670f5e 0x17b6150876501e2 0x3c008800b0dbd 0x2fce222859e97df) (w 0xbe25fbc45f1505 0x6541c84bf981fa 0x1341174bfb860e 0x23125fec32d065e)) (q (w 0x30064618bff8aea 0xb1254dc4551535 0x6543df4c03801a 0x12fc4ca4c058eea) (w 0x224250499586aa 0x30262ba88a6980f 0x1be42af4c0b914a 0x303626086a68df3))) (q (q (w 0x2dc2607c3ef13fd 0x246c1c74b71869e 0x1304354438f8bd2 0x304e10381f29823) (w 0x7ca592c1fd1649 0x2a9c00e8bfd03ba 0x24cc33c8bdb055e 0x305e00e81f2982b)) (q (w 0xc0e18583030c45 0x27464548b7b13a1 0x7ca60cc4f51145 0x306e00e861b0cc6) (w 0x1e4a60ec23113a5 0x12e4262889d124e 0x12e42724c1f896a 0x308e1f788209843)))) (q (q (q (w 0x2bfa4bfcaff12fd 0x1b742714aff87de 0x4e4198868b184b 0x309e0ce83470972) (w 0x228a614c1350c25 0x30b627a8c2b8aee 0x258413e8535163d 0x12ba29ac9330d22)) (q (w 0x22742668125181e 0xd1c29a83310272 0xfbc5824c2f8452 0x30ce29585ee9863) (w 0x280461ac577114d 0x27fa61bc8a303d2 0x17bc299859d087a 0x2272299c1e9186e))) (q (q (w 0x15f409c888914da 0xe4434889330662 0x30de42f819d137e 0x109c2c785c5114d) (w 0x6741c9827d1256 0x24cc348868b0dba 0x30e642f8347065a 0x22ac4df8b7b0bcd)) (q (w 0x227c61dc4910be2 0x1dbc34389191872 0xcb4499869117f6 0x217c1a388a9055e) (w 0x17ba61ec8a5105a 0x26fc2ba857b13b2 0x29b261fc85f12d6 0xcc44ff812504ee)))))))) (q (q (q (q (q (q (q (w 0x1a446138933113a 0x67411483470722 0xbfc13485329883 0x153c2a5885f1882) (w 0x14ce45285b909ea 0x26fc2f785311869 0x14cc32e8c4105fe 0x16e42a784f51146)) (q (w 0x14ce42f88a50462 0x153e45589bf156d 0x310642f819d068e 0x13d4575c1f515d5) (w 0x154461688a69887 0x9dc0fb8403087a 0x309c44e89ff07de 0x197462188a50452))) (q (q (w 0x14cc2e08c410baa 0x14ce452823110be 0x30e25abc65916ad 0x20b429988a9055e) (w 0x1672299c8a50452 0x9a44518c35088e 0x22942dc854b09ea 0x14d45ea87928a97)) (q (w 0x228c2bb88a7185e 0x14d64528229068e 0x9a429b84470b89 0x229429a84f504e6) (w 0x2f5613b81f68a6b 0x7a42ea89bf0a69 0x1fd229ac7b710be 0x27fa613c4f51886)))) (q (q (q (w 0x197461388a5165e 0x152c11885f10a6a 0x22943db8533113e 0x1a1c48c8c3a8a6b) (w 0x24cc3488bfb0ede 0xd1c45482af065a 0x227c29a882d10be 0x14ce11487b70a66)) (q (w 0x222461b83e31139 0xcc42be81250272 0xe4434882771266 0x6741148347137e) (w 0x2764583453590be 0x19722a5c505114e 0xa4414684950642 0x15d4453854b1866))) (q (q (w 0x108a29ac4dd0a6a 0x11042cf8c278a1e 0x30be226859c985b 0x9dc616857d1111) (w 0x229c29c84f704d2 0x14d444f8c2d8aea 0x14d629c84f70f6e 0x16e261ac2690a95)) (q (w 0x14d642385330a6a 0x197261bc57b1145 0x229c2a58291051a 0x31042ea8c370aea) (w 0x63c3c94c3b8b82 0x12bc25a84cd0276 0x3402f805b08ce 0x16fc3fa81eb047e))))) (q (q (q (q (w 0x30b442383470be2 0x170429c885f137e 0x14cc29a8c3b113e 0x30d229ac8470f6e) (w 0x14cc29a8c370aea 0x14ec2fd4535908e 0x17c445589d116f6 0x14ee416885f068e)) (q (w 0x27642a582670a31 0x14ec2ba857b1146 0x1a1c499870b0e52 0x22a427d82af065a) (w 0x8a429985390a6a 0x211c42f8347105a 0x227409c8ad084cf 0x25fa299c3d707de))) (q (q (w 0x12d460f84af0292 0x155a29ac4b9113a 0x152e2b1853b87ca 0x228c2bb89ff114e) (w 0x15e4453497f914a 0x2294065897e983f 0x25fe27c85588197 0x740f687850dd5)) (q (w 0x257c5ed832f13a2 0x21d433c8933142a 0xabc1a385f10fc6 0x26fc5bd8a311152) (w 0x20b442f85f11156 0x28c622d85ac93a3 0x14643c284f10d7a 0xcbc0f7801d01ea)))) (q (q (q (w 0x24cc50a82f517b6 0x130425c86910cf2 0xd1c0ce80830722 0x227a5bdc52b055e) (w 0x21d42958b7b00da 0x2dee45488a50fc6 0x187c332866b1829 0x7407a8c15809a)) (q (w 0xbd45ed8c2d865e 0xe4434886791266 0xabc1a3819d12d6 0x2f6c616832c986b) (w 0xabc33c893305ea 0x162455c872a985b 0x1ca41c889610312 0x30d444f8c2d0d22))) (q (q (w 0x1f8c43a8b7b114e 0x25fc28288a9068e 0xfa42ab472b914a 0x12e444e8ab98ac6) (w 0x2a2c25940838106 0x4e42ad889d09e2 0x28541978533024a 0x24aa299c933131a)) (q (w 0x1b5c1c98a8b8b1e 0x15e444485330d22 0xd1c0ce8083114e 0x14ce248889e8107) (w 0x1cac183876f0106 0x217c4bf850513a2 0x20b445482af114a 0x32e06587b70107)))))) (q (q (q (q (q (w 0x109c2cb881d184d 0x229c2ae85f309ca 0x22242bd88a30aea 0x14d22f9c19d0afa) (w 0x22743c9843d07c6 0x17cc2ff84b9098a 0x22242ba88a7068e 0x14d62e085b90afa)) (q (w 0x1a644e186dd1882 0xd1c0ce83910d26 0x2e5421045f390be 0x6f43c983fd024e) (w 0x110427784970312 0x147c1c7472b880a 0x1cac2ce859704fa 0x240c2f9889f0882))) (q (q (w 0x15d4453885f068e 0xe3e455857d1112 0x11042f9cb2103f5 0x66444f874b0e57) (w 0x1cd24bfc189033a 0x2c862ae89d1887a 0xd1c59085350bf5 0x15ec451857d1112)) (q (w 0x108229ac575114e 0x1cd41fe8b2184e2 0x14d444f8441163e 0xe3c4e186dd13b2) (w 0xe4434886930d32 0x15f4444897f068e 0x15d4453857b1146 0xa4432e438f90be)))) (q (q (q (w 0x10f439a859f0ae2 0x26fc61989d90baa 0x228c444838f05fe 0x15d42bd857d114e) (w 0x1d2c5be8792871f 0x32c1c787b68a6b 0x1af42e4845a871f 0x4e43c285a90b5a)) (q (w 0xcbc07a80f90a8a 0x24cc50a8bdb065a 0xd1c1c886910cf2 0x9b45834571855e) (w 0x15c44df89d90a32 0x15f4453888912fe 0x217c3f188750aea 0x14e427d882d1152))) (q (q (w 0xe3c2b8cc370a0a 0x1edc42382670196 0x63c29a889e8197 0x3052133c19d0332) (w 0xcbc19680bb003a 0x19e44998bdb154e 0x2ee15783910d22 0x12821c7c4670b7d)) (q (w 0x2ea29ac5ff0a82 0x32a05dc57d0afe 0x27545a240cb8706 0x10ec5af45419386) (w 0x12c29e8ad28b93 0x17fc07a80f9082e 0x1ca4486895315a2 0x1a2c49986271696))))) (q (q (q (q (w 0x25fe25c8139065e 0x32a5a2c4371841 0x274c60740cb86ea 0xbf42ae88a50aae) (w 0x5b217ec3470bfe 0xb1416e82df07fe 0xbf425a8927095e 0x49434989c304d2)) (q (w 0x49c3c98139113a 0xe4c3488933065e 0x217c1a3827d04ce 0xb7e42380cb0552) (w 0x20c17ec5710f6d 0x24cc19682df0452 0x9f413383930d22 0x217c1a380cb0552))) (q (q (w 0x229216fc7b7108e 0x24f22b8cc39187e 0x156c2da8a6b02ca 0x26fc5a7416587de) (w 0x2c1c28f89d91156 0x15ec42f83470b06 0x22946048b4f914a 0xb6c2b8822902ca)) (q (w 0xd1c4bf889d05c2 0x1f8c41682a910be 0xb14268892682cb 0xd1c4bf889d02ca) (w 0x211c41682a910be 0x13d436941658fc6 0x15e445288a705b7 0x15c644489ff0afa)))) (q (q (q (w 0x227c4bf889d02ca 0xaa441687e3037a 0x596423885f068e 0xe444df8ac90a65) (w 0x1a2c49986dd0d22 0x5943c98127065e 0x211c42f83470552 0xc1c52e8bfa82cb)) (q (w 0x14ce416876f0bda 0x24f25bdc26710bd 0x156c2da8c0989a2 0xfbc1548c390452) (w 0x22745a780cb108e 0x2dec42f834712fe 0x211c41680cb0552 0x100c5ea45b58fc6))) (q (q (w 0xfbc27a8baf0ab6 0x15d42bb88a51146 0x25fc44e85b5114e 0xaa45bd885f068e) (w 0x1f8c423882d0196 0xd1c4bf889d0ae2 0x1edc16f8b7b10be 0x211c41680cb0552)) (q (w 0x1b7456445718fc6 0x16d6093832f0d16 0x217c1a385710f26 0x32c15487b716f6) (w 0x9fc5134571908e 0xe4c07a83050602 0x189c34881750722 0x1a2c499807300e2))))))) (q (q (q (q (q (q (w 0x25fe1a3832f1556 0x49409c86ff1139 0x21d45be874b12fe 0x26fa4bfc7e31142) (w 0x24cc34883910922 0x25fc3c98127065e 0x2dec0b28571113e 0x1edc29982df105a)) (q (w 0x32c154885f068e 0x8a461e40cb908e 0x211c06582fd0106 0x3e430940838f6e) (w 0x596114827a8197 0xbcc196806f03de 0x240c33c893302f2 0x9f41c942df8d22))) (q (q (w 0x20e1c1808285e7 0x222217ec34d0b69 0x12e4595457180ea 0xdd404145b58272) (w 0x229458488a28107 0x85c45385750aee 0x197210bc2910446 0x229a4bfc36906d6)) (q (w 0x14b45944ac98a62 0x2dee2b78bbe969f 0x229445185691839 0x2dec45385750aee) (w 0x2f562e08a28977f 0x181c2cc88ab137e 0x2d9c2dd4c1595ee 0xe5409c8691131a)))) (q (q (q (w 0x12d426982ff113a 0x175c074860b05d2 0x25fc13e828d0cba 0x307c03d42e9842e) (w 0x295203dc09b052e 0x14ac27b85611216 0x26fc5f585d3139e 0x85c4bf4b6785fe)) (q (w 0x1a344554c1d915a 0x307430585c10ba6 0x2464486889d09a6 0xe5434886951206) (w 0x307613e8307115a 0x228c27a89cf0a6d 0x229c2ba8577114a 0x211c136821705d2))) (q (q (w 0x1edc42f8083115a 0xba61fe860684db 0x147c29080e51145 0x22ac60a85e5114e) (w 0x17042e986030b5e 0x227425784ad05d2 0x2292174c1250272 0x15dc4538b290af6)) (q (w 0x8760fa821d1146 0xcc40b2c06f02c9 0x3056499890302ee 0x4e417484d31139) (w 0x1a4434a8919182a 0x25fc10e885f0722 0x229c2978c2a85d3 0xbfc4df8b6717d6))))) (q (q (q (q (w 0x2292174c97f05d2 0x228c4ff857b07de 0x12bc25685af0a32 0x30540928139113a) (w 0x19742f2821d0a3e 0x17042e985d71156 0x12d427145af8c16 0x246436e85af1843)) (q (w 0xe4434886950d32 0x136c30545af977e 0x16bc4df8bbf8ba6 0x2292174c85f05d2) (w 0x15b4453857517ae 0xcfc26d85af8c1a 0x111c60f42e985d2 0x6f44cf84ef1112))) (q (q (w 0xba6174889f09b2 0x49409c84af1139 0x211c13682e8983f 0x9b604188ad0f6e) (w 0x85c4bf83b90cb9 0x30743db42178dea 0x141460742e9905a 0x199402f81f3047e)) (q (w 0x6c44e861f04f6 0xbe409a8c1f00de 0x19e460a8963121a 0x87434882ad1206) (w 0x25fc5fd8533040a 0x1f8c43a833f06d6 0x17b404188ad108e 0xee6416876f060e)))) (q (q (q (w 0x6fc4d185710e95 0x5e4092889d12e2 0x1a444818c15121a 0xee45fd821d113e) (w 0x211c2d7833f12fe 0x1dbc04188ad105a 0x1edc2f682e90bda 0xba642380830ede)) (q (w 0x227444f8a9f1219 0xba425a84d309b2 0x217c423826d0bda 0x9b604188ad0f6e) (w 0xba62e085d30a9d 0x15d42bb8c191149 0xee42b688a68773 0xd1417485b90c0e))) (q (q (w 0x20c456879310be 0x852174c26d108e 0x1d2c55b809d0a4e 0xeac23a85750af6) (w 0x18bc06f822f00f6 0x18d4376861b0cd6 0x91c309861f0c2e 0xbc402482ab05da)) (q (w 0x57c0ae80f501f2 0x2b2c0bb832f0662 0x1a5448189330c8e 0x21d41c986910d26) (w 0x49c1a287e31142 0x1edc42f882d04fa 0x138c44f407b896a 0x1b74054889d0996)))))) (q (q (q (q (q (w 0xe443488699131a 0x113c1dc88a716ce 0x217c1a285bb0b72 0x18c132409d896a) (w 0x9cc10e815f0cba 0x1a443498c150c8e 0x181430089bf0722 0xd1404e85d30bae)) (q (w 0x1ec25a812710be 0x20c456810d05d2 0x211c13687930f6e 0x1ee3d484ee80c7) (w 0x27609389030591 0xd1404e869117f5 0x217c3db87930ede 0x20b4423826d00c6))) (q (q (w 0x27623785d080c7 0x37e19f860b1159 0x306a10ac6630c35 0x257c5ed85090416) (w 0x228445589bf0bca 0x20b445482af0fc6 0x9b642f83410686 0x19742ba8be91149)) (q (w 0x228c28c822313b2 0xb2627881ef0a1a 0x4d4199804902ed 0xba607a80f903a2) (w 0xb2455382fb060a 0x17042d4826d0bb2 0x24cc50a891901be 0x1a4434a89030cf2)))) (q (q (q (w 0x20b445482af115a 0x37e42f83410686 0x16a416482e905f5 0x240c33c8933142a) (w 0x1d2a136c8a9055e 0xa4414788a71526 0x2fa460542c9913e 0xb2432e42e9851a)) (q (w 0x176413686d705d2 0x26fc182860b0b82 0x22b441680df072a 0xd041a1833f04fa) (w 0x2d4432e40df90be 0x15f445388a50522 0x2224136c2e90af2 0x22b406f81bd133e))) (q (q (w 0x107445240df8f6e 0x307c44e83ef095a 0xcbc19681250272 0x22243488933142a) (w 0x37c13e826d0726 0x22a415787b710be 0x166206fc8ad105a 0x9b64bf86030a62)) (q (w 0xfbc0f6850513fd 0x151430f88a50dd2 0x113c0bc85ad01f2 0x227413d84ad00de) (w 0x4e409a8c1f0452 0x305419681250262 0x21d44818933142a 0xb2645482af0fc6))))) (q (q (q (q (w 0x26fc2f78a8b1591 0x1b5c1c8839305fe 0x25fc10e82c90d22 0x87642f882d0c16) (w 0x4e422784ad1139 0x285419785ab024a 0x15b430642c99266 0x2a2c453826d05d3)) (q (w 0x1b5c1c88393137e 0x8742e082c90d22 0xabc42f8083115a 0x876423882d1152) (w 0x229c452856116a9 0x2ec2bc857d137e 0x6f44cf888913fe 0x1f8c43a821d113e))) (q (q (w 0x20b442f8083115a 0x16ba05dc8471152 0x20c45680bb067e 0x1edc041884701be) (w 0x163c453421d80c6 0x124444f892b0ada 0x15d4144426d8c0e 0x154c3388071114a)) (q (w 0x90412b865903a2 0x1f8c450860d06da 0x1bac0f641d189e2 0x15d42bb82190513) (w 0x16a40e8856d114e 0x3e413685c10bb2 0x26fc182830101ea 0xe441c98acb02ee)))) (q (q (q (w 0x20c45687e31142 0x1a44343870b0dba 0xcbc34586271266 0x49c41688a9055e) (w 0x211c42f8793068a 0x18c3db821d03a3 0x1e4c10b80de843b 0x1a44499832f024e)) (q (w 0x217c456827d0726 0xda416240df8f6e 0x4e444e85af124e 0xe443488933065e) (w 0x20c4568847137e 0x16da10bc2a910be 0x15b406b88a70772 0x2bdc3058369058a))) (q (q (w 0x22b405d82170ba6 0x174c13640bb8106 0x1a441c88393137e 0xcbc34589330dba) (w 0x2ec3c981d1024e 0x20c456884701be 0x87415487b710be 0xb74170860a8177)) (q (w 0x5b4203861081bf 0xb1c06980c905c2 0x101c0b641d18596 0x8d44fb80d30192) (w 0x744305860d0b62 0x2ec19f83450f26 0x20c4568847043a 0x18c45440bb90be))))))))) (q (q (q (q (q (q (q (q (w 0x20b442382a9055e 0x9f452e838c80c7 0x1dbc18387b70bda 0xb7c5fd41d1905a) (w 0x1dbc41685ed060e 0x22b20e8c7b703a2 0x217c0e8833f0b5e 0x211c04180630176)) (q (w 0x227449a889e8177 0x12d43db84d309b2 0x85e0938a2283a3 0x3d407c80430c25) (w 0x186c0938acb02ee 0x1924313815f049a 0xc14180832f0d16 0x228443a83930722))) (q (q (w 0x12d442f882d0fc6 0x7443c98217024e 0x136c3c940438f6e 0x2ec42f8043068a) (w 0x20c456884700c6 0x10e42f87b704ce 0x13ba031c5c114a9 0x174c30540838892)) (q (w 0x10e1c180428177 0x746348893314c1 0x298210bc4010841 0x10a10ec6e10c52) (w 0x19544a9404386ea 0x9360988c28846b 0x2042065c0f50195 0x2742d640438086)))) (q (q (q (w 0x27638a81ed0b52 0x9b630d86230d3a 0x16a2163c4f5066d 0x1ba40f081ed0b8e) (w 0xb2e06b82c48593 0x167204ec6eb0139 0x113427742df8ac2 0xcde2f687b685e3)) (q (w 0x15021c6c4410b3d 0x10a1d5c4b90272 0x29b21dcc81106fe 0x10762ad8a4b00b6) (w 0xeae09c89ad0755 0x112612a825f0aad 0x20a187c2c1061d 0xe0c4084083838a))) (q (q (w 0x2362133c2670f6e 0x225a286c9511406 0x1e22293c8e50afa 0x2bd415b45338612) (w 0x23d425c88ba856f 0xe442fa85e68a9f 0x11542d545718e32 0x1864321813e8b57)) (q (w 0xe841d28480827f 0x73c06082b68b5f 0xade14183948183 0x945e345b1860a) (w 0x2c522e8c9eb0f86 0x17f22fac0fd15b2 0x15ac2ab46018972 0x27bc01289ec8ad7))))) (q (q (q (q (w 0x18164dc803e8c07 0x18be131825b16a9 0x2af231aca9f0509 0x22da1d8c3b10852) (w 0x15d444a46498aea 0x10b43ab465d8afa 0x2a82338cb130e92 0x14bc28d469d8252)) (q (w 0x28f433787648ddb 0x28f453787688cdf 0x17b407987608deb 0x15f43bb474b88ee) (w 0x2f923b7c76d0ecb 0x159c29d47e3801e 0x2d9425d8a9e8a77 0x20b61d784a69023))) (q (q (w 0x1d0234ec4bb0d39 0x155a423c75b0612 0x27343e443f587ea 0x1e7c1aa88ee9113) (w 0x1e7c09488b6913f 0x22ae26186a8914b 0x1e4231ac6350071 0x178a456c88b025e)) (q (w 0x20ba49ac50309fe 0x201244ec89d01fa 0x1a40b5497f8972 0x26fe1708724935b) (w 0x26b24e6c33f04c9 0xda40b449ad86d6 0x5143f040e981d2 0x14b42cf47e18292)))) (q (q (q (w 0x1864321813c93b3 0x6a40d88738827b 0x27fe18485e88c87 0x2262299c5330f45) (w 0x2dda511c82b0612 0x1b9a51ec9250612 0x1b9e007800b0022 0x3c00580110dc9)) (q (w 0x29760d4879094ab 0x29be15784550b59 0x22d2132c06904c9 0x59a545c8e90972) (w 0x1cd2130c36f04c2 0x113c258436f87f2 0x2a860c8878c8963 0x1f8a564c1470fb1))) (q (q (w 0xe3a12ac22304aa 0x1ce21c7c7250022 0x1cea56cc1910336 0x2b2a40ccad91032) (w 0x6343cb4ad98322 0x20460c8881095eb 0x2c4e3bc81af10d5 0x2d9e0ce81970ed1)) (q (w 0x2f1e0ce81af0ec1 0x44007800b0fd1 0x2f9626287a28fd3 0x302e3c884c51135) (w 0x243a5f2cbe511e9 0x1bc5364c0f87de 0x4e445e4c15824a 0xff42ce4c1990b2)))))) (q (q (q (q (q (w 0xeec49f4c1b9336 0x3c0058ba8983b 0x2ea659388488017 0x307e565890d0f29) (w 0x23da613c1d50ab5 0x2545a348f787d2 0x1d2e175874a968f 0x2e725cdc1eb1735)) (q (w 0x14045ab4b9d8a02 0xbf60c882fc96af 0x1a72512c1cf1449 0x6a4333469d8322) (w 0x2dee1b58b7a8ccf 0x208a614c2590fc5 0x12fc3c54823825e 0x64c39c4c2b9092))) (q (q (w 0x2b365668760985b 0x30d63e4818b0f49 0x30de3e1818b0f3d 0x30e627783f916f1) (w 0x30b6566818b1859 0x22ca61dc5af10e9 0x13ba61ec79b025e 0x15fc44a4c3f8996)) (q (w 0x237247dc8fb11b6 0x2382620c8e50af6 0x2232622c8e90af6 0x226a623c8c10afe) (w 0x15fc3a94c498afe 0x2bd43dd4c4b80ea 0x213a40cc8190e9e 0x1e7257ac8510af6)))) (q (q (q (w 0x22d2626c79b0af6 0x1de2627c8b30af6 0x12e44594c37986e 0x314e114833098a3) (w 0x9ae2ab826b0841 0x26341978b870151 0x117c53d4c559266 0x316622f84a898af)) (q (w 0x2a3a5adc34d16b5 0x12fc5b54c5b8776 0x31762be889096d7 0x1cea624cc4911c1) (w 0x30b45668781033e 0x214c2bb884e833f 0x23142bb88c0959b 0xc945f887b8985b))) (q (q (w 0x31860cd8a9298bf 0x318e476857711bd 0x1ec2632c1d50ab1 0x1d12633cb67178e) (w 0xdfc01141ad835a 0x1b942bb86de98d3 0x12e4109860098d7 0xfbc38f88208427)) (q (w 0x1e340a18ac898db 0x5360a687b10322 0x12bc22784b50205 0x6b43b441038966) (w 0x38c0dc8122835b 0x5a41b480108967 0x38c01e84db135a 0x2a8655087b0935b))))) (q (q (q (q (w 0x2b262868bbb11f5 0x1b6c34d89190625 0x162c5c143138dc2 0xc4e18984e70b1e) (w 0x2a840d4819d0f01 0x21740ce87b48353 0x2a8626984ac8b17 0x2e0e433819d0f7d)) (q (w 0x50c5ddc19d0da9 0x1f620a6c1a9029a 0x15ec4344bbb9776 0x17c02b4c6f90ce) (w 0x1b7c2bd801280af 0xade18a82b68dbf 0x7940eb8a4f0fe9 0x20020f2c1d903aa))) (q (q (w 0x170c16a47f5887a 0x213c2bf884498e3 0xede1db885c98e7 0x236263ac27d17b9) (w 0x10f420f48d998ba 0x21c4262878c98bb 0x31e6121895c98ef 0x23642bd857f1125)) (q (w 0x31ee1c1802291b3 0x16fa19ec33d0f7d 0x1cda63ec0d301aa 0x1ed20d7c1b1035e) (w 0x2bea63fc7c10fe2 0x51c0a64c81833a 0x69c3a241478352 0xeaa0a6c6430f1a)))) (q (q (q (w 0x182a0d3c685068e 0x2a62321cab106da 0x13e2641c3ef13d2 0xfbc524890f077e) (w 0x6543b64007800e 0x32162b38b58921f 0xb0616084630b7d 0x12a20abc00d02ad)) (q (w 0xff45bc4c8787d6 0x58624581609913 0x55a645ca1314c1 0x284c2d6415787e2) (w 0x158c5424a1394c2 0x323e1f2899b191b 0xcda0ffc0eb03fd 0x3ac56743378e96))) (q (q (w 0x324e135859c9923 0x2e1264ac3fd095d 0x315c0c04c978ada 0xd542e1813a9933) (w 0x31960ec8c649937 0x154264ec52b1645 0x1bd44134c9f8806 0x19742bc88e28deb)) (q (w 0x24cc34883909943 0x27c43fe4ca38662 0x240c348864d1386 0x6640c787388ffb) (w 0x329609c849e8e73 0x3292653c0750eb9 0x1eea654c90d0d96 0x230c3b983d902fe))))))) (q (q (q (q (q (q (w 0x162c446417f9062 0x230c0ce886887b3 0x1ee40ce88608b17 0x32b62c587c09957) (w 0x1a4c4c689c30a69 0x22b46518bd90d22 0x22643b684d7062e 0x2174245848d068e)) (q (w 0x2234449889b1116 0xa5c3a248ad896a 0x2f743d887cd0046 0xe4a651c32504fa) (w 0x328c3d28871068a 0x1fc4368869b0caa 0x1d323f8c27d064a 0x1ff43e68023052e))) (q (q (w 0x1ee445e886117e2 0x8c14b87549947 0x23a443487fd0f9a 0x328c19287f10f82) (w 0x12d427487dd09ae 0x1db40d087908fe3 0x223442e848d09ae 0x1ee40c787948ffb)) (q (w 0x1da40c587b09947 0xa5c011418b8f1a 0x1f7426b819f195f 0x1f720cfc4e9091a) (w 0x18cc2008cb1995e 0x6543af419f833e 0x32d62028b1a9967 0x241e5fd80ef120d)))) (q (q (q (w 0x6bc3b981ab0e9d 0x21742be8868835f 0x22d42be888a996f 0x32ee3498bd89973) (w 0x32f64468a23034e 0x32ea65fccab115d 0x20dc47381a70612 0xdfc65e857d1186)) (q (w 0x10043ee41a78046 0x21742bf88669977 0x222c2bf88b2997b 0x4e40448ca49983) (w 0xf642be858a9987 0x69e3018cb7034e 0x2a12662c3750045 0x112465d4a85880a))) (q (q (w 0x32844494cc787f6 0xbe232ec65d1943 0x222a185c30b03e2 0xeaa664c8b70af2) (w 0x332e32683ab8d0a 0x22b2666cc69105d 0x67c3f847fd8ffa 0x31ec32e84dd0ffa)) (q (w 0x63c659419f996a 0x101438b88fa8fe3 0x67e662819f09d2 0x67c65a8c7b034d) (w 0x19720cfccb51972 0x100465a819f16fe 0x69e2bc88ec833f 0x8a274c19f11b1))))) (q (q (q (q (w 0x155c3ee871784d2 0x10040cf84e911f6 0x67e66283fb080a 0x23a2274ccc510e1) (w 0x23ba3fec89b0afa 0x32d462448ad8af2 0x1d220cfc19f0ffa 0x32ce42e87b50332)) (q (w 0x218c3cb818f0f75 0x15f44614ccf8352 0x26c40ba4cd1911a 0x334e188861a9363) (w 0x218a66ac07f1775 0xcba0d6c1af035a 0x203c3c841af864a 0x12845fa8cb7082e))) (q (q (w 0x1b5c32a898d18fe 0x333c66884e30dc2 0xc245c24bf5864a 0x2fd445d8861105e) (w 0x9f466788011636 0x12d41c1837f0fba 0x21725fac4050802 0x2fd40114a5d94ba)) (q (w 0x67c26d819f09aa 0x25364a6886a97eb 0x23ea63fcbf50cb9 0x2fd65fa8c7f196a) (w 0x31fe46285791119 0xe5266bc579116d 0x33145fa4cd98cde 0xdd4667817e97eb)))) (q (q (q (w 0x122c011837f0706 0x96c3ee417f891e 0x13dc4e782dd06da 0x174c02c83290e6a) (w 0x2fd42028401033e 0x29742168b1299b7 0x127a270c4e309c2 0x18a419281af170e)) (q (w 0xe0c36b898d0dc2 0x336c270c4e10046 0x16419f817f091e 0x12d40cf8bf50ba6) (w 0xc1c666417f998a 0x138c370869b0a22 0x16419f84b510c2 0x1e540d1819f0ba6))) (q (q (w 0x5fc457848f0ee2 0x335a0d1cbf50916 0x5fc44581a3005a 0x67c26d819f17ea) (w 0x16ec15c868a82ff 0xc7c11482dd0662 0x25b42988557141e 0x68e097833f0ba6)) (q (w 0x10ac1d9852307a9 0xe4410c810f0d52 0x3740d188c50726 0x1a44322815d01b6) (w 0x218c09781a118aa 0x22343b987971182 0x122c45f88790fd6 0x36e19f848f0ba6)))))) (q (q (q (q (q (w 0x1e3409780890151 0x16c0c381891396 0x9a4153823d00fa 0x113c3d58cc3043e) (w 0x2e8c11482dd0b76 0x15442ab8a0f04fa 0xca44b682df0a62 0x36c270833f0ba6)) (q (w 0x331419f848f0ba6 0x100420283fb1982 0x174c25a8cb500b2 0x136c0bf8bf5033e) (w 0x15f4428407d833e 0x15d44294089908a 0x6843c040db90a2 0x3760c587f10ec2))) (q (q (w 0x43e3d2818f10e1 0x2220aec26902f9 0x5f6011837b00fa 0x5fe14e82a315e5) (w 0x1bb20c3c37b0045 0x7f428e418b83ea 0x32d4639419f8782 0x8c1bd807d02fa)) (q (w 0x1e040d2873a80fb 0x23240ce87c682fb 0x5f639c817c8343 0x239a0d1ca691131) (w 0x1c0a151c8990afa 0x2c32153cb6b148a 0x139215cc417081a 0x195436b81770826)))) (q (q (q (w 0xae425086d1131a 0x1bc0f7827a8573 0xe540bc82f904fa 0xece34d86550d02) (w 0x21b41eac375103d 0x17b419b87ac881b 0x122c2208b5e866f 0x138614a80228857)) (q (w 0xe3e54885d5071d 0x11262b284490b39 0x1202288c28d0045 0x26440544523936a) (w 0x5d448683608bdb 0x19161b9804286c3 0x59a376c07502f1 0xe0c40f473980ce))) (q (q (w 0x111c4bd47ab8f8a 0x254c4828bd8917f 0x26d63488bdc92f7 0x49c51a890502ed) (w 0x29160938176941f 0x30e23680c30d3d 0x11ce23980b70d3d 0x2aea34fc461159d)) (q (w 0x2d5212fc73504be 0x189c0ba45658aca 0x2dc0ba4a5d849a 0x2aa05bc0ed0222) (w 0x6743d540ed8896 0x3b608b80ec94d3 0x11fa08bca690819 0x1f742774a69875e))))) (q (q (q (q (w 0x1ee26c807a8fbb 0x2df43d0818f0f55 0xf544368117118e 0x1d640cc87aa822f) (w 0x45e1ea886d022e 0x173a1eac65502f1 0x24c37145cf8e26 0x1eae1038b708e27)) (q (w 0x1da2586c0a510c1 0x26ec2f34b138326 0x97a5b5c0a50b86 0x170c2f34b718882) (w 0x2fd6291817a970f 0xabc62ac1270be9 0x333615785f4996b 0x128a66bc6c5094d))) (q (q (w 0x10cc2404cdb88aa 0x322e6458a9a8867 0x128a66ec2910045 0x14ac03646cb8d96) (w 0x10f439a8b2c99bf 0x338e53f802299c3 0x8a672c2af10a5 0x19bc37a4ce7812a)) (q (w 0x33a625a849c8deb 0x209a5e0cbc10d81 0x15bc5f34ceb98d2 0x4e4365895297cf) (w 0x33be288859c99db 0x218c425872d0f2d 0x33ce2bd88c299e3 0x183267ac56116a5)))) (q (q (q (w 0x15bc5278cc704ae 0x241e0ca8906998f 0x11f2511ca2310b9 0x16cc1174cf781e2) (w 0x128c122805107c2 0x18a45a58333065e 0x4e42d6870f0e1a 0x197427a88fa848b)) (q (w 0x150625f85408b67 0x1e4267cc1951549 0x11142ce4cfb831e 0x21401d80b099fb) (w 0x217c1b8864499ff 0x135c5e7426784ce 0x340625c84e28c8b 0x340e035844b0165))) (q (q (w 0x10a171c2e305c9 0x10fc5c54043830e 0x2e2e21b84e485cb 0x1872682c4d50105) (w 0x176402c4d0785a2 0x2e7e1088b9e80b3 0x108a684c1bd0c89 0x14f42504d0b8b1a)) (q (w 0x26cc01f453d8bfe 0x192a686c4550d9a 0x2d4441f464b8d22 0x92c16b8a269a1f) (w 0x2dc088820f002e 0x83e0bc8115072a 0xe4413f828319a5 0x10d43f2424b8726)))))))) (q (q (q (q (q (q (q (w 0x289e1fd842085af 0x16b2669c18f0e59 0x1aac1598b890a0e 0x4dc40486170cee) (w 0x3dc07d803f0272 0x129c1e5845508fa 0x83e10783908567 0x21821e5c347180d)) (q (w 0x110c2f945079946 0x11fc44e87b88be7 0xc244204617894e 0x17cc011467790ae) (w 0x1f1408b82848be7 0x4e442946ab9076 0x2d9c4314b89916e 0x79c2b78a0096cf))) (q (q (w 0x2d6e4c98b5a9403 0x2f62603c9af08fd 0x108a651cbdb1356 0x344604583bb087e) (w 0x344e688857711b9 0x15c12c854d047d 0xeec1018d1584f6 0x1084211859f0b3a)) (q (w 0x23ac2228297010e 0x22c1bf837b1a26 0x80e22585c4810f 0x22e4689c3e91661) (w 0x4e42938d178f42 0xc1c4838667024a 0x122c24788c70ef6 0x20ec63d87c50816)))) (q (q (q (w 0xdd4436834706fe 0x106423f4d19903e 0x240c4dc86ab1a37 0x34763e2883b01fa) (w 0x109c2168abb11d5 0x1dec24888c709ce 0x1b5c5ee8bfb04fa 0x15fc46e8d1d0d22)) (q (w 0x20ec1a38d191152 0x207c1ba837f10da 0x10b608b8c7b0f8a 0x154a3bdc56319c1) (w 0x23ca436c60d04ae 0x21544fa834709b6 0x33864a088a893eb 0x45c4a9894900de))) (q (q (w 0x266a68ccc7b0f8a 0x30543554d1d8802 0xfbc68e88a9162a 0xdfc41d8d191172) (w 0x207c47288dd1206 0x15d42bb8691112e 0x45c4fa83930af2 0x27d642a8c7b0f8a)) (q (w 0x113c1d7852302e9 0x12bc2548425024a 0xfbc2ba88e4982b 0x20ec07e8c151a3f) (w 0x31ec3e2811706fe 0x208260ac9f50046 0x23c04986e31a3e 0x1b8e4fa8c15103e))))) (q (q (q (q (w 0x1b8c60ac579112d 0x29d431b87128dc7 0x23741f783bb1042 0x15d42bb881f11ca) (w 0x30544fa86e31152 0x23cc19f8bd68dc7 0x240c3488bdd0726 0x23741bf883b1a32)) (q (w 0x15d42bb881f11ca 0x1b8c45c8855022e 0x231a371c9f5182a 0xd040f047139256) (w 0x4e44ac88b891bb 0x27d663d87c5024a 0x31ec3e289030d59 0x110c53484228d5b))) (q (q (w 0x193c4d986ad118e 0x22a407e89f5162a 0x225c47280870116 0x20ec2bc858f0aea) (w 0xa1c40f875906fe 0x31ec3e281170dc6 0xc468a408790aa 0x2fcc67e84210846)) (q (w 0x11141bf82970116 0x21c47580230063 0x1b8e07e8ce08d5b 0x23cc478856d13a1) (w 0x27ec1a388c78612 0x45c62086e312ee 0x2aea472cc7b0f8a 0x274618488f1087a)))) (q (q (q (w 0x147c29585e911e1 0xbe40f78bf38a32 0x193c48c867d13a2 0x1f1408b86e302f2) (w 0x239413e8c4118f6 0xe52472c4fb11d6 0x231e08b8bdd118e 0x22e409283e314d9)) (q (w 0x45c4818d1902ea 0x305663d87c50dc6 0xd0433f8a5d0c35 0x2744512839105ee) (w 0x16c4463827d04fe 0x31043718c150d22 0x220c472807300e2 0x1f1408b87fb11a6))) (q (q (w 0x5da472c8eb18f6 0x310252ec0f9049a 0x31025f9c4fb17e6 0x29741d949d193a2) (w 0xd04391861b0caa 0xe541c88bf304fe 0x234c44185b113a2 0x31ec3e281170ff6)) (q (w 0x22a23fdc37f1076 0x240c3558c411476 0x9dc13c87fb0d22 0x20ec472806f04e2) (w 0x31ec27d802306fe 0x1d6404388eb10aa 0x2cc43d042798d5a 0x22e4092812707de)))))) (q (q (q (q (q (w 0x1f1408b895302ee 0x1aae348890318f6 0x1ab637184f90a15 0x207c0ba837f1076) (w 0x240c355806f13ea 0x31ec3e281170d22 0xfcc11c855a8d57 0x45c35681748dc7)) (q (w 0xdfc41d8c7b0f8a 0x9f45c6827a8d5b 0x13e428a850f118e 0x9ee285837f1076) (w 0x108c21384410e25 0x1ab448186d704f6 0x1aac63d87c5103e 0x9e404388eb13ea))) (q (q (w 0x9dc2a5427b90aa 0x23ac13c827b0046 0x10b44784279810e 0x2ae445c427b8612) (w 0xfec39a8baa885b 0x13e42b0855707f2 0x13e423d4515949e 0x1aae16f856116aa)) (q (w 0x4e42e083811171 0x24cc48c83310bca 0xc241c886910d2a 0x33d419f86ab11e2) (w 0x9a459482df0a3e 0x1f1408b85150452 0xe061bf883b18f6 0x49409c81271a2d)))) (q (q (q (w 0x31ec3e289330662 0x9ec5ec45158452 0x10b213dc1170d22 0x1f1408b807512a6) (w 0xa5c101411798f6 0xd1c28a81170eb2 0x225c481838111e6 0x20ec1c088f304f6)) (q (w 0x8c44b88eb06fe 0x215404382790a4e 0xfbc20e4087881a 0x80e335822e822f) (w 0x27ea13cc0cd0cc1 0x13ba13dc30701de 0xe621c0c4d9037a 0x2ca206c307032a))) (q (q (w 0x148c142441d8386 0x6545b3442d81fa 0x145663387730f76 0x149e1c989890c01) (w 0x1eea330cb0d10bd 0x10c446246ab9112 0x8c401144318ce2 0x19c6223825e8463)) (q (w 0x2b2a356c0f308fd 0x110418d471396b6 0x32942d286008eb3 0x27544e1832f0b4b) (w 0x254c09c864d0d0a 0x22c21146018972 0x11e622784788ff7 0x167a41dc90f0f69))))) (q (q (q (q (w 0x58461c45318a62 0x2140114161987e 0x220e049802290ab 0x1812444caa1199d) (w 0xc8c1cf4605889e 0x6343a24897853e 0x22a60be878d0f62 0x225a45cc5d30b6d)) (q (w 0x101464441c38386 0x7160e285f2912f 0x323a13dc19504f5 0x73450d45f38882) (w 0x23960c78a0e918f 0x60227fc4ff173d 0xe9406148eb8922 0x185e23b86168187))) (q (q (w 0x3262076c1b901d9 0xebc24048f18916 0x2626529847c921f 0x274630584051681) (w 0x1eea4faca570f59 0x108226fc7b109be 0x4bc3cb49fb8806 0x286e22a8a38941f)) (q (w 0x1e2a527cca70f91 0x12d426284af1316 0x4a415c44c58936 0x1c9606f87249317) (w 0x21422c5c3750b15 0x32e415c813906f6 0x1e72529c0230afa 0x294c54584bb16f6)))) (q (q (q (w 0x32e432e80230b16 0x25522c5ccd10afa 0x165a529c3471996 0x158c23d859d04aa) (w 0x3bc41742558ab2 0x9840b44a578ee2 0x1d9c18b885684c3 0x1f2434187b094bb)) (q (w 0x2112341c7b90f5e 0x2c363da888b0272 0x56a594cc030479 0xb0c2df4b5b948e) (w 0x1540ad42c388c6 0x6240b58cce96cf 0x6860d0886e971b 0x20925cfc9f50f8d))) (q (q (w 0xc2447646778cee 0x2bda5f9c83910d6 0x2f62131c0bb04c6 0xd1c4834c038612) (w 0x1f0c143873a982b 0x226a341c6830f62 0x40406c4c398972 0x1e2c1aa8858987f)) (q (w 0x175c49c49f193e2 0x1dfc32588ee9883 0x30e661c888a9913 0x323e44c857f11bd) (w 0x2db239fc3470e7d 0x156a5b6c01f017a 0xcca614c5511852 0x115415784a31322))))))) (q (q (q (q (q (w 0x21ac2bb88669933 0x329e2bb88e0994b 0xabc4794ccb91de 0x23ce1988333068e) (w 0x338641a80fd0f7d 0x1d3a588cb110045 0x5343cb8863034a 0x6961488530829b)) (q (w 0x30a4298c5d5167d 0x3540698974967f 0x139c2148c1099fb 0x90c4634d1589c6) (w 0x345e197832d009a 0x6be3c08345035d 0x2be268cc4db05d1 0x145268fc28b051e))) (q (q (w 0xfec0414d2186ea 0x2d1c0114d2383f6 0xfec5908cba9a4b 0x27bc2e880230882) (w 0x26445304025804a 0x1ebc1a683250152 0x122c3db818708aa 0xabc15340a98f02)) (q (w 0xa9c0c387ae854f 0x1ee425a80a90f8e 0x1eb426b87810992 0x1f2463480250f8a) (w 0x122c021402589aa 0x1ede1b88b9e8153 0x1edc1b886250f61 0x1ee43d682a70f5e)))) (q (q (q (w 0x135c3c087c90992 0x31a43e284d50f8e 0x15fc58587b48c4b 0x1efc245840107f6) (w 0x189631287ad804a 0x2a123dac02513d9 0x1eb401287b50882 0x20e2012c6250ba2)) (q (w 0x15fc3b6462586fe 0x1b2636484a08f5b 0x21a441b8a4d11cd 0x1ede2be879c8f6b) (w 0x212409483250f15 0x26640ba412997e2 0x1ede3db87908f8b 0x26463c8834510b9))) (q (q (w 0x26664378bfb0ef9 0x293643081990e99 0x2d3a542c57d17c5 0x15dc3cd4b218522) (w 0x63c3cf4bf18f3e 0x25cc3c44d278f86 0x169c51c84f1055e 0x1e241b9878c92e7)) (q (w 0x217251cc30d062e 0x103c495483b9076 0x1b5c32789b308fe 0x2459b440f9206) (w 0x1d7e51c875e9257 0x2aea436c56910d9 0x31f251ccb550806 0x28fc6694b3789ea))))) (q (q (q (q (w 0x266c03e4a3f868a 0x18342678d2987f6 0x11ca3d4c7a90ada 0xeec5784d2b87a2) (w 0x40408287d895e3 0x34be13b80229a5b 0x32f2367c6cf0661 0xa401581511106)) (q (w 0x1540a287d88053 0x220e5358cbc8057 0x8a698c0290056 0x10b43198d3380fe) (w 0x1ec41db8ceb00de 0x8a1dbc50508ee 0x13341db8ceb811e 0x113c23287d9179a))) (q (q (w 0x141453880291a62 0x14146758cbc876f 0x1f6423288829a63 0x34c628280291a62) (w 0x32f269aca7b199d 0x13244314d378a0a 0x291448186d709c6 0x34dc49e84b51a6a)) (q (w 0x1f6423281551082 0xedc3c68d3100aa 0x29c43d8802900de 0x34c62bc886a876f) (w 0xb840fa8afb15ce 0x16fc42e83c30132 0x119459b8a6b155a 0x219c27a8a4b0fb2)))) (w 0x29c40148477076e 0x133 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(3,599234011486632664189098901639),(5,98967590600871),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(17,174),(18,123709890478110),(20,8966176071297988091968),(21,66195772880775615028969536),(22,139104932995265),(24,1085481322133446801),(26,1139547611231641815),(27,37783396492972694723559456),(28,1490998),(31,1540278906819895327),(33,14362787926),(34,37782510941170765541015584),(43,114363102224523),(44,139104932561077),(49,1139543212648267893),(54,132506923630817),(61,1139534413400637597),(62,1094496220117393614),(64,113809252556943),(65,123709823328401),(67,16241868914),(68,128656686399546),(70,34759975013172765759053838),(72,851278747542053002),(75,515045625596326953934933082138),(76,73450914497697246960345152),(78,8276139231400080858977336694308914),(82,1540294300586926102),(84,136904298643542),(91,86448526531346436739768339),(93,1139547611231649980),(96,282270278373146871828672757766),(97,247616118444865889210602700806),(98,916177787583101432530488442964),(99,8117414157133615882380),(101,117570471175457090184601610),(109,131957100331066),(110,864778000343957537),(111,139102986346675),(114,1044962122311000233),(116,76472675473257231524511897),(118,596734554919356978718689050764),(127,4612231017211802427484),(129,66196141802114400741752854),(131,1139544311555596466),(132,8892389116448727556303),(135,9298023790048297885727),(137,1693422187489157224),(139,1058470171944542347),(148,8043618172539943247899),(157,37783211921949166198521888),(158,1338782645162543749576811622776838),(159,1825580289944514897476308764278790),(163,58035339135439730027274273),(166,1008911880117420065),(168,1094503917571063974),(171,8929210537655454359691),(174,133605763719339),(176,9335142496116680646816),(178,792729752825061391),(190,711654512695713825),(191,8892168412026620747834),(192,1139547061408850145),(193,4464634536726974890016),(194,1040449725315375251),(195,187),(197,1121523314097250473),(207,1040455773166362759),(208,9150593972440189042721),(209,9298276038911934242894),(210,1121528812326477993),(211,136355548954703),(212,864778000343506977),(214,1008911879848984609),(215,777474102996887604790609461278),(217,36574286205931623916429337),(219,1089994819580379343),(225,869298093518168209),(226,123708950913169),(232,11843327642267988451354),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,74962367019223544285446278),(246,194620672491619),(249,1324114368224616454),(251,1058466322915647630),(253,1013423729169260689),(255,1040449725516537879),(256,819750800968704134),(257,1819512526527094794),(263,29233222134314315883381309761762851770956257607690),(265,4612208489316584226848),(266,10884029392041627942946),(267,121509928059022),(268,123616834470152191827386402),(269,129206576603278),(270,13023919262985399754778),(271,9335174030106943537182),(272,62871485144761566481203340),(279,1342130966025822218),(280,15772000427),(281,139104597410001),(282,15975290227836303171598),(283,1062978718233223343),(285,1670904189016703036),(286,837765199746654346),(287,1053944578930204810),(290,2332739577330310856690096788619295),(293,7870367244415686452791706793541649),(294,117570471193471488694116358),(298,132506923581620),(303,1121528813870252205),(304,5111711971772808855189187672096916),(305,1139547611231649965),(306,71333560125763489681875089),(307,14362001441),(309,71335294263840300300902575),(310,4125806661722910743014263376384913609589063714),(316,120960977133715),(317,2398324453952106733582),(322,10551929453568162258958),(324,224307486441571),(336,963853886832238615),(337,136355147006072),(339,37783396492986988307603485),(345,4126103387115895442750059039794824370305884187),(346,11289920813158069854226),(347,11806461178465904492561),(348,29319845736435318991872026),(349,1058472916629209118),(351,4243192539750297124886),(352,1094498968694874259),(353,1094498968694907027),(354,837769598330101906),(355,9335174031210683621558),(356,549957784193497929607120731413282958934050),(357,950361788171845811),(362,4612208489316651335712),(363,117269494288329120636485649),(365,1094507216374653147),(367,1139543212648169648),(369,136904768463029),(370,120410415964302),(372,139104395952316),(376,1085491220019675281),(377,1441249191900184608),(382,4612122900030191558685),(385,123617129618052973334986786),(389,11437526317883373985814),(391,1094498968963309715),(393,4464621025926280839200),(396,1139547061408899291),(397,139103322112160),(399,1008905284121591904),(402,711654509138894875),(403,27808651550416138681237526),(411,963870386419859479),(412,981902380672598215),(413,1139544862318485692),(414,128658296782878),(428,139104932552885),(432,86445058993852977741291542),(439,1121528814205984971),(446,1139547611231781083),(448,1139534414742790297),(453,1139547061408899297),(454,1085495068646301872),(455,75264598406563865883410600),(459,1117025214175772875),(460,16926990841650492131713038),(469,1032515439619671655611281924127),(470,1805998431794692162),(472,3579060206902842753046),(473,8782716688776668839248514517295126),(476,14362820694),(482,8486470663288824971407),(485,309512818472836928721450778650),(490,1950076232918024206),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1486246156383641610),(506,1062978719373934731),(518,2398324455051618361358),(519,86744006617556545591042070),(526,62871263855890825760309384),(533,9187564042676491477199),(534,26297162157928485549760526),(536,1080987069696835665),(537,1670883296013762582),(548,1085496716772851885),(552,176478126571552),(553,114852565094406981989965883),(556,34759975013187609233186838),(557,12470404365078758055954),(558,12470512453668838203410),(564,1121528813870399654),(569,2028471238975573999544143318171654),(572,188030649032774),(573,129758144512209),(595,1540294300586926150),(600,990912328102002771),(601,55616380669045303061651592),(610,542278794823679445675146977338),(611,307039356319764441765111152668),(623,554655171868777356802237136926),(624,16174817457),(628,16912449600),(629,128656686366774),(633,1139547061408899292),(635,15705358563),(636,16242229475),(637,16242262243),(639,277330306866150144393750085666),(643,8043645194137707954209),(645,132506923581647),(646,16108044518),(648,16174686381),(650,1008911880251703329),(651,8523413684433464967302),(657,1292580927314640918),(659,309520072249192106574746091552),(660,13282160193960348811304),(664,1121529913650462901),(665,9150404801458388541468),(666,7708172341677700124820318760296474),(667,9150666051479267508390),(669,139103993192618),(670,940939006552453628518105317402),(672,1032515441575152628214060523546),(677,132506923425962),(679,9298276025712023183453),(682,1058470171138973869),(684,15772434602),(687,1639371844329750572),(690,9187564045425672847533),(693,129206173671594),(696,1020159311048953521964807815200),(704,1819515829223211086),(709,70730425570698808674344991),(710,100067437764751),(713,7896044219949998620695),(722,517286689366230118061172669833153459150879),(725,13651113095329869389874),(727,188022327369750),(728,11806208971389213605905),(729,133606770761934),(730,309514329630138465305336471574),(734,37783396492972694656450592),(738,132506923434160),(740,1035951624051933391),(742,13724918087124272185396),(743,14905527722240192970804),(744,133606770196510),(758,11621863147636018077725),(761,9150670557277851410639),(762,26296202859679909463449626),(768,2535585955985303143781221217329166),(769,133604488495134),(770,1860102650419666975),(777,14351864145614343323654),(778,936862532081139847),(779,103371201177208933120139334),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,131953140301878),(787,3514655),(788,3547451),(789,37782916774058281973399612),(791,1121528813870096557),(792,3481873),(793,1008911880251637793),(794,55009703875194923723776014),(795,932356186829086859),(798,3449113),(799,3514649),(800,3547417),(801,76473561092630749182853276),(802,132506251952285),(803,3416349),(804,131956025942106),(805,124528251687765580307496985),(809,1013430876330262673),(810,3547423),(811,277328793864097631546246447120),(812,14647165183078376472610),(813,2332739577028116335811932637642784),(814,16108044494),(815,1783487032204247118),(816,103371201321342812893478934),(817,3186983),(819,563003284097794077),(822,3350827),(823,1116992773347090489),(824,1121528813870391469),(825,129206643671210),(827,9150449853955188408377),(828,3383607),(830,3449143),(832,3547447),(833,343044507118220237439298888728319677956126),(834,3416379),(838,1693419988129865753),(839,80273610948675),(845,3547457),(846,436899193714614294),(847,8523382168583599734931),(848,1094503917571096746),(849,1787984033285210178),(850,3252579),(851,1824012830304174146),(852,1837523629186285634),(853,9298167939323516395550),(854,1540278906014588953),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(865,34760196396652087761698838),(866,3514711),(868,1445706064028319770),(869,1292583126337929242),(871,37783211921946417352228890),(873,132506923581659),(874,711649014735487006),(878,3514721),(879,1053968766440915078),(881,1058470171138973835),(882,1080944184179867760),(883,810742502202245148),(886,10551893412126692392977),(887,4464634540575601328160),(888,1116972981198831736),(890,1116998272919207993),(891,1085497266528444587),(892,1819515829424570412),(894,436892596644823057),(895,1013430323420307610),(896,37782916796576829731733536),(897,11585118278274758623261),(898,15772295338),(899,203967528075320),(900,3416435),(901,3449203),(904,14020088505352482938909),(905,37781108803955435071840278),(907,1450155),(910,118211392684167),(911,129207784677578),(914,1139531664017686696),(915,1044962122311327951),(917,8892344067255361077393),(918,11806208973589243494429),(920,36272091640008665117245492),(922,1121528814205984976),(924,66496823744058005491163275),(927,37782916774043986778521632),(933,711652309847171095),(940,1139543211977072800),(943,702645112874147868),(946,128653061644312),(951,128656686120984),(957,1121528814138736847),(962,123615100291544634567647238),(980,9335147008513139204284),(981,1012672734756945604285275889698),(982,113259899052056),(986,792356587177400500631468638240),(987,128656686153756),(994,27808651527870649867649046),(997,11806479223652350337056),(998,10551893412126692425745),(1000,1139543210836074669),(1002,837749804301860922),(1004,864771402066083904),(1006,1085491219214500000),(1008,8080601732130087682126),(1009,98967590625448),(1010,1747451636638875714),(1012,981883686357368922),(1014,1008886590141939808),(1016,702645109115854879),(1018,1139547061341700303),(1020,837756402579759239),(1021,936862535235526801),(1022,138554170261628),(1024,1139547061341700304),(1026,1134987379708313724),(1027,10551947455322220896270),(1028,122407096840658888262115334),(1031,3579078213603831447581),(1032,3579078225698190778397),(1033,139104395591825),(1035,129206509232273),(1036,1008893188419747873),(1037,1544788003871268895),(1038,1085497266528444559),(1040,120960977551507),(1041,3579078222949680152605),(1046,1540340481685938263),(1053,7600923336368410181665),(1059,9150404794861318774800),(1066,9731956871),(1078,1139539913509404845),(1089,71032878391037150408949824),(1092,626465367804920604102992543777),(1099,133056813555926),(1102,8043744286519219970071),(1103,9298239962829606625341),(1106,8855419025868774957083),(1108,864778000343892001),(1109,123314123386407213708361757),(1110,138554572243023),(1116,1139547611231699154),(1119,1139547611097522401),(1123,32040223802813787805122570),(1132,15705358542),(1134,1000285777286429109445917474850),(1138,19647221500728248306376718),(1141,1139543762404122777),(1144,1139539913442287831),(1145,777502515926371432365142917146),(1147,1090000317608321238),(1148,136355549659256),(1149,16108011726),(1150,126453434687504),(1151,113813010628689),(1152,16108011694),(1153,3383583),(1154,2629919),(1155,2398346975798534291481),(1156,11437373169657520209951),(1157,132506990649520),(1158,10551947470165694996502),(1159,1540340479806816278),(1160,113813010653326),(1161,113813010899089),(1162,1589806406348177440),(1163,1292568830941724704),(1164,3449209),(1165,3088705),(1166,36574286156377732552261664),(1167,8264979067335235330075),(1168,8966176093294126874830),(1169,3210102781589172961294),(1170,819754099772031030),(1171,1094495670428213395),(1172,4464634536726169583648),(1173,8966153565948462940307),(1174,8486484160886587252763),(1175,2892063),(1176,3088695),(1177,3383611),(1178,25233924197),(1179,8855148803293056737310),(1180,1139544860908757149),(1181,1950094376806252576),(1182,1058466873409683663),(1183,1117024664487215302),(1184,127008023109774),(1185,1819510327235371014),(1186,8855419025868775497821),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855301932278463569979),(1191,120406858768467),(1192,16108011627),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1058466322848104590),(1197,1094477525801844870),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,10551974489564368805902),(1202,129207717552282),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,7490080713748104462364),(1208,1013430877135569050),(1209,4125953682149676098323362418033412746221412380),(1210,1139547611231568050),(1211,19647258394216945615552526),(1212,75264524642109965081100456),(1213,309512515282083774287235506190),(1214,9298086833846011830353),(1215,76167713706561583562072155),(1216,13688047119174080364604),(1217,2892097),(1218,1445708812874547232),(1219,1292586425543950368),(1220,5131994359914374330721875517505558),(1221,29319845736435318991872029),(1222,3383643),(1223,3579082731498653351962),(1224,7600923335263932358715),(1225,2580767),(1226,37783211917454912755327005),(1227,8265136760946588352608),(1228,792356585627693820366824071199),(1229,1040449725382910154),(1230,123709823770784),(1231,139103322103968),(1232,120960977592474),(1233,139102919450778),(1234,9335065931070697062478),(1235,36574286156372784414244886),(1236,176479737380920),(1237,2629943),(1238,626446022704158281875865084041),(1239,12654984380961251581974),(1240,16926990787607296603275286),(1241,3449175),(1242,15200680102428179562528),(1243,3210048751038095417370),(1244,3383639),(1245,3088727),(1246,2547999),(1247,134702188298408),(1248,139102919475354),(1249,3416445),(1250,131955221053470),(1251,113262583488576),(1252,131955221332032),(1253,3579082717203525926944),(1254,8707655931444491026493),(1255,1139547611231699122),(1256,1139547611298947260),(1257,1094504467595583658),(1258,3416411),(1259,2842967),(1260,1085494517749383337),(1261,69823804902845401987997718),(1262,1085494517078286505),(1263,1139544862318100653),(1264,9150670557827942441133),(1265,4464634546623385190482),(1266,19647258443765338347929626),(1267,98416425255046),(1268,120410550648986),(1269,131957100101662),(1270,126457662914590),(1271,128656686170142),(1272,1135009371148263485),(1273,8486340029205837258813),(1274,7084369466306188484638),(1275,8966135548799832473746),(1276,9298212941231439749181),(1277,130306021081230),(1278,8486470663288824971398),(1279,1693419987324641335),(1280,9335169526511208628397),(1281,16108044391),(1282,8486340030308973068315),(1283,1094498968963571890),(1284,16108044462),(1285,132506722107595),(1286,1135030266030686301),(1287,8264843959346414444571),(1288,1040445877024571527),(1289,284755830743754298146871984154),(1290,3383667),(1291,3039553),(1292,1445719259778662450),(1293,111830250545370408986271794),(1294,15906595026),(1295,3039543),(1296,968387732895285383),(1297,9150512907648506642489),(1298,2028404386284037923462673126735878),(1299,121509995208846),(1300,1693481561117065272),(1301,1693419988063002680),(1302,9298275992726473170974),(1303,73450582456316567458594962),(1304,7505328435577908255056601729613842),(1305,1139547610761887925),(1306,11806208973588706598929),(1307,9150639008432972570679),(1308,136905372786864),(1309,1040455773166624934),(1310,74960116241692341310070841),(1311,19647221536763092773609498),(1312,1040451924875935951),(1313,6863008486290155315225),(1314,10551803340134145040398),(1315,129207784136843),(1316,1058466322848465038),(1317,129207784038539),(1318,8043645186436696907807),(1319,9297870661063897899023),(1320,1666466560019808306),(1321,601676641603635984366515249166),(1322,1080962878159519856),(1323,8043600154838469697559),(1324,13651108582383788974135),(1325,139102919475402),(1326,9150422813657874776121),(1327,139104060407989),(1328,11585073225236054728730),(1329,1139547611231822044),(1330,132506722107441),(1331,206724628684856),(1332,188029843726358),(1333,1058466323049865370),(1334,986402131404865678),(1335,111829881506892948957519927),(1336,12886204480),(1337,1094495120404332698),(1338,1040449725315760270),(1339,7600896314770914394139),(1340,114363102093451),(1341,129207717552338),(1342,7084252354570109820987),(1343,936862535503962271),(1344,12885426206),(1345,14698561690),(1346,1053941280395296847),(1347,7084401006900703273116),(1348,1058470171944542378),(1349,9298212975316300472413),(1350,544759813427198308464242081834),(1351,1085491219147604166),(1352,1099011914909565142),(1353,1585329197751205905),(1354,139104597450972),(1355,139103993290906),(1356,1058466322915647686),(1357,111829918476942290041921591),(1358,129204025663563),(1359,157786428899360),(1360,1139531116342124698),(1361,8154158991850325925910),(1362,10551929440923711389721),(1363,11437499272096421175334),(1364,3039519),(1365,309504657042854804172140847118),(1366,1099011915513651410),(1367,1292566082363932698),(1368,139104597278893),(1369,16926990841650492131688462),(1370,7600761199081552486428),(1371,4464634519132641361952),(1372,132506923524266),(1373,1121528813870252208),(1374,3579060207452397240342),(1375,132505110650929),(1376,1044962121573064870),(1377,16175136989),(1378,8855274911783164182555),(1379,3579028655864109285390),(1380,1080990369574109323),(1381,10551803340134145040406),(1382,131956831895610),(1383,1040449725517127830),(1384,12765709902292852490266),(1385,32039412249651836778266630),(1386,139103993348315),(1387,139103993348303),(1388,10551974491763392094230),(1389,16926990841650492131721238),(1390,3579028655864109285398),(1391,1585320400450560032),(1392,1139543761330290895),(1393,8929282601847367581903),(1394,113262180835386),(1396,26296202859679909463449614),(1397,1121523315976298665),(1398,1589839395724034140),(1399,129206576603334),(1400,1085496718316462287),(1401,837768498281513018),(1402,128658297012282),(1403,1139547611231781084),(1404,810742502202261534),(1405,864790096045736000),(1406,113813010128967),(1407,1058466322915647623),(1408,1121528813870309583),(1409,11585118263981107462170),(1410,1085491219147604103),(1411,16175136944),(1412,1094503917638443174),(1413,1035945575999725770),(1414,8043708259925788049435),(1415,9335169526511208620205),(1416,139103993348269),(1417,7084234306634415071249),(1418,10551929453568162258970),(1419,113808983597127),(1420,307044495029306091031178526772),(1421,1094504467595583709),(1422,1134992874514653275),(1423,132506722246832),(1424,9335137998015349252265),(1425,1044962122311319758),(1426,1040455772629491847),(1427,8264979100320718872634),(1428,56221766037669437796352171),(1429,29319845686869884500394006),(1430,1058472370632261839),(1431,1058472371370508495),(1432,120410080518298),(1433,12765561280205473407007),(1434,1040445326933483655),(1435,1094503917570711699),(1436,129207382008018),(1437,8707921672960638042284),(1438,139103993290962),(1439,9187573052624592257192),(1440,1139547611231781052),(1441,132506990280849),(1442,106390084321065885076029457),(1443,932341339932188702),(1444,1058472920455184591),(1445,3514715),(1446,990912328102027403),(1447,9335137998015349260457),(1448,1139543212648267957),(1449,139104060317884),(1450,1121528814205984944),(1451,33853944816827836330737698),(1452,139104597410017),(1453,71032730812567764683939986),(1454,11584848044704326213661),(1455,1035948325181456591),(1456,9335169526511544615120),(1457,1396214294534086678),(1458,86441553801710807428620317),(1459,8043618172539877081231),(1460,1950157048700657686),(1461,37783396492986990186659862),(1462,262466865149314498217325584407),(1463,8296213655892576140887563882840074),(1464,9187564043226247192749),(1465,614090803705735664514888999083),(1466,284744042757759830836367278102),(1467,1116991675178483832),(1468,1089992070801309898),(1469,139104395567261),(1470,15100780689),(1471,1121528813870358736),(1472,132506722107533),(1473,8486367051903113371681),(1474,72846488431799445993488416),(1475,1693422187489157176),(1476,8855419042361449373723),(1477,12987016787981905428497),(1478,554663635604325655665584472097),(1479,1139544860908806301),(1480,26297161982271606736691214),(1481,626470506182420868840662876304),(1482,1288108110657085466),(1483,13651113095330339184727),(1484,9298276039463637147858),(1485,9335169527061702738093),(1486,33853944816845430396043308),(1487,9150449851754554531870),(1488,931024605758256125913531342870),(1489,124806650757288),(1490,10552235715936553009183),(1491,12765709898993713274909),(1492,8265123232005697019962),(1493,1139547061408858332),(1494,9298249016208954138736),(1495,1094504467595583690),(1496,129758144512221),(1497,9150566931049000927325),(1498,1044962120432017577),(1499,8486515701484189466785),(1500,136905372786909),(1501,58034269170230913495998497),(1502,9335169527061367193780),(1503,1139547611231387805),(1504,1544798451580813362),(1505,1558357077675171922),(1506,103375628089504463476916294),(1507,711652310518341665),(1508,1139539913106604205),(1509,1090000317541212374),(1510,1058466873409249419),(1511,132506252443808),(1512,777500098112323837167787278395),(1513,1040418382992457758),(1514,1693488165703065656),(1515,139103993299132),(1516,11806479192865622130720),(1517,11437499272096421175318),(1518,11806479192865622065184),(1519,1139544860908806325),(1520,1139547609687875765),(1521,1053941280395296874),(1522,9298275991627162722397),(1523,1139543211641249949),(1524,1139539913106366621),(1525,1139547611231748280),(1526,927840490828922958),(1527,1035926881885814886),(1528,131956831649820),(1529,9150666030035837517881),(1530,26297162157915291007500302),(1531,133605361377434),(1532,11437373169657520111647),(1533,11806208974138932191257),(1534,94911671576630870917136428),(1535,131956428595296),(1536,131957100642400),(1537,96718677800160054364004384),(1538,8486213926217247629345),(1539,34759827362673827502284822),(1540,1058466323049865373),(1541,9298086840441269624910),(1542,122408351372412926619615298),(1543,71032730817082911062605962),(1544,123315045737123898500644930),(1545,1324114368828596230),(1546,37781330205429360616488985),(1547,1324114368224616471),(1548,9298140900131283918875),(1549,8892371093253386789040),(1550,9150666051479267893455),(1551,86446239585456102966550550),(1552,193528878342176),(1553,1058466873409659027),(1554,235851754471456),(1555,8670987639219748421766),(1556,1058470170803470504),(1557,8043618171438351753274),(1558,131956832206944),(1559,1085497267669303441),(1560,8892389113150192607367),(1561,1121530463808970936),(1562,9297870667660967288857),(1563,8855148809893817745441),(1564,9298140911124588765262),(1565,188030850195478),(1566,8486484144393913065499),(1567,64987511238522682488291475),(1568,1139544311152943261),(1569,9187573052624927580329),(1570,138554170458236),(1571,126458871267424),(1572,138553901826172),(1573,1035907084434268175),(1574,128658296766492),(1575,128658297274458),(1576,8486484127351483146333),(1577,1414224295265525786),(1578,215419400557778545337688121373),(1579,1094503917168582871),(1580,1094495670428688586),(1581,8892371098751414689994),(1582,132505044336838),(1583,981871590654828571),(1584,1585329197751197713),(1585,136355549855864),(1586,129202415288454),(1587,864778000075071521),(1588,183),(1589,1080990364205138054),(1590,1058470171944542355),(1591,128658297061440),(1592,37783396492990289057120288),(1593,126457663143994),(1594,11806713413031996907552),(1595,9298023790046486437952),(1596,2312442299146564760276648040136722),(1597,159),(1598,133605830647955),(1599,131956429406304),(1600,58035080944080237218766879),(1601,1058466322848465050),(1602,139104597401825),(1603,120960977617035),(1604,8356976741354039034996823241007136),(1605,287236849089221411937397956634),(1606,1117025214511497424),(1607,136354878570616),(1608,1040449725517127703),(1609,72846488553444474218954927),(1610,130306893635738),(1611,76473450358084070613123104),(1612,284753715308100463677694885914),(1613,309521584070553915114117136413),(1614,9187564043226314358990),(1615,129207784579274),(1616,131957100494954),(1617,309519768837001462063827255318),(1618,131956831944768),(1619,138553901154417),(1620,27808651527885493341773846),(1621,8043645194133748531233),(1622,8634085138376321482785),(1623,16174686353),(1624,132505983910033),(1625,7600923336367873310753),(1626,284752505349182113926925770781),(1627,128656686448704),(1628,128657491869786),(1629,16175046832),(1630,126457663193152),(1631,8265123235304366096417),(1632,126458468614234),(1633,27808651527886044909617183),(1634,193),(1635,1139543212648317101),(1636,131956026753114),(1637,138554573111420),(1638,284752505349182113926925770778),(1639,1008911880251736097),(1640,128657894522976),(1641,11806208973589243486237),(1642,3894655970672827581642032573849633),(1643,1932107468168159302),(1644,96723215973969593341706272),(1645,12765664862997775466522),(1646,16174686377),(1647,1121528814138876129),(1648,8486322015906839584791),(1649,114363102478495),(1650,8855274888140710928435),(1651,13892837519),(1652,1558366973212639306),(1653,13892706443),(1654,27506087995559712257204238),(1655,132506990543021),(1656,792349332072929274772731658272),(1657,128657893679200),(1658,1139543212648177852),(1659,1540278906819698713),(1660,10551929459065653248025),(1661,7600761162795520892959),(1662,1139547611231117459),(1663,62870636662092568835793031),(1664,1585335794821455904),(1665,8892123365033888587912),(1666,139103321661585),(1667,2312442301262406305528384630046738),(1668,132506251927705),(1669,7674777888649905578151),(1670,12802558351145194414111),(1671,72846451592388036992663606),(1672,1040449725315539089),(1673,129207314391194),(1674,1010265462141132823406800551968),(1675,6368939089060312379133258705018920),(1676,139104395690141),(1677,1540278906618298383),(1678,1040453024387555530),(1679,6641625099887354978334),(1680,1008902534402867233),(1681,1013423727357141137),(1682,113809252540446),(1683,8855148809891133005857),(1684,8966158072847431033040),(1685,16617236411970822911402467010646450182),(1686,7932964726946336424000),(1687,1400975),(1688,131954280882240),(1689,9731956875),(1690,71032472522125234266144801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c3ec8b3717ed 0x26442f802909ea 0x217c22f888285c3 0xb521dbc2e10132) (w 0x12d44318871069a 0x24f469a8a7b099e 0x21042dd83c50b82 0x1e340aa80d3019a)) (q (w 0xedc02a802b0fb2 0x217c22f8a710052 0x8a014c2e10132 0x15845d8402b8116) (w 0x1d5c0cc87c280ab 0x3424589409990d6 0x342439b42d58e8a 0xb5616a81950332))) (q (q (w 0x2a6a170c3f30c6d 0x33d44b643b78b86 0xfe420084a88787 0x4e425143c588be) (w 0x1ddc2bd877490bf 0x234c5cb88a09107 0x13f628184fd1162 0x1d343ad8a1b0eb9)) (q (w 0x234e52687b89143 0x24324e8c5d313a1 0x185250dcbd9120a 0x9f44e64615804e) (w 0x21aa4e6c3950722 0x292e43187451526 0x155a526c6e30045 0x37202bc3f300ae)))) (q (q (q (w 0x1e42538cccf091a 0x333c3f8817d038a 0x10b20bec781070e 0x15c23f8c3af00de) (w 0x15c636389b90d36 0x1e2253dc5790f21 0x1e2a573c3730606 0x17dc11b855718a6)) (q (w 0x2b9c3c645f78aba 0x1e643c589f10696 0x278a573c5f10f06 0x1bac60881ed0a4a) (w 0x17dc2fd45258b86 0x1c8c38d86291386 0x161411d89728bef 0x1e6c3c385c30a3e))) (q (q (w 0x2b9c2fb85e30aee 0x4941bd878b0a4a 0x1e7449e844f095e 0x15d43c3879112de) (w 0x1e3c3cc85790aee 0x17c458e84b50b86 0x13c460e8ae28477 0x285449e844f0b4e)) (q (w 0x15d438c87910f3a 0x160c5f885e70af2 0x8ec3d185c30b46 0x1e8c2f884b5141a) (w 0x1e8c3cb80ff0f2e 0x6de2d181b68477 0x2f400f82b30279 0xb3c24f8973009e))))) (q (q (q (q (w 0x115424e80a5094e 0x1e4c0db87950b56 0x26e44c68a15091a 0x1e1c3c885f90e52) (w 0x1d7c28f85790b0a 0x1e3c3c185e70bc6 0x2db424f401f8b86 0x115424e80a5094e)) (q (w 0x1e4c0db87950b56 0x266a027c7910f06 0x13c09ec3e50876 0x263450a85790f22) (w 0x2fc400f87191372 0x15d43ce823b0b06 0x1e1a00fc7a30b86 0x1c1c2d4404f86fe))) (q (q (w 0x1e241bd878b055e 0x30743af84f1009e 0x1e443c387a3091a 0x15dc3cd85830af2) (w 0xace3af8b86809f 0x1e043c683091211 0x1c6415981b5038e 0xace3878a150d02)) (q (w 0x1e4c1db81b70f29 0x6dc159899c836f 0x1e220dbc793055e 0x1e1c3c581b706fe) (w 0x13c1bd85790f22 0x8ec00f84b50f0e 0x307a00fc7a30b86 0x3f46368391120a)))) (q (q (q (w 0xefc3c981e302fa 0x1b8c0a88a3b0a6e 0x27c41c187810f16 0x1e3418484f506f6) (w 0x1e6c1bf878906ea 0x17c42bc87910aee 0x15d43ce87870b06 0x13e3d1801f0f42)) (q (w 0x13c0bec2730ab1 0x1e1c3cd879d09ea 0x7c3d085770aea 0x3746918cce803f) (w 0x163c380404f9152 0x260c5ec41b78b12 0x8ee63d87c683c7 0xace3aa828710d1))) (q (q (w 0xb3e0058ba308d1 0x1c9c51d85951a15 0x1004694449d8776 0x1674135823c893f) (w 0x152c1f285630892 0x31ec5c1423d887a 0x129e077890c8893 0x42292c0951281)) (q (w 0x1222008c35f06c6 0x16dc2dd850f019e 0x15d4473450f8bd6 0x5d4039824c8a97) (w 0x2d442a7459582f2 0xdec04345ab896a 0x17de2648bce810f 0x45208bc117181d)))))) (q (q (q (q (q (w 0x21c40f40a18142 0x157c33686fa810f 0x71c4ce455f845e 0x1bee26d86108cdb) (w 0x1092380ccf505bd 0xef61f783bd0126 0x1b5c23f8b1709cd 0x1c1e32789031366)) (q (w 0x1b7426082d709cd 0x2f741a386991396 0x1d7e21d8aee85af 0x128412480510abd) (w 0x2f74348898d0e7e 0x92622a824480a3 0xdce1b9837f1015 0x1e322afc1930dd9))) (q (q (w 0x15e43bc473f825e 0x111c3c3c76d0f07 0x316c3ba47938876 0x1ddc2be857b0eda) (w 0x1e662cb806d07fa 0x1da41a3837b0ecd 0x15742ce8023052a 0x178c38d89c30bf2)) (q (w 0x17e63c987990a3e 0x1ddc3b68b490ee9 0x1de42ba85790aee 0x2e122fcc7930bf2) (w 0xa540c487690dea 0x8c3bc8c1b179e 0xfec1fe8c690aea 0x1df43bb88831336)))) (q (q (q (w 0x1e4e3b6843b0916 0x1dd42f985770ef1 0x10ec3c983e51336 0x1dd23c9c48b0eda) (w 0x111c64647998aee 0x1e6624587990ef2 0x5762b1815d13a5 0xde41ce8cd90ed1)) (q (w 0x1da21bcc18904fa 0xde43b38bdd09c2 0x170c2f187230d36 0x57404381810efe) (w 0x122c3be8bcf0312 0x167413e806d0a3e 0x5763cc84470ac6 0x1c6c4e185f907b9))) (q (q (w 0x127c04385c30bc6 0x12d426a84c90efe 0x1df4036851f02ba 0x1e4c3c187990916) (w 0x170422f8bd082bb 0x1e4c0ae87648303 0x6060c0808682bb 0xa5614a8a7f0391)) (q (w 0x21a1bcc8c70661 0xe761d7815182a2 0x1f921e5c4b90795 0xe0c5e344e1896e) (w 0x21a2fcc7630ee6 0x1ac110471b93a2 0x21a110c43f12ae 0x1eb43ba4763940e))))) (q (q (q (q (w 0xeae1d580868ecb 0x1e4e3a080751055 0x1e663ad80751131 0x18423d0c4d5179d) (w 0x572308c4d50ada 0x132c25647ad81de 0x220e2208420903f 0x16722dfc5bf010d)) (q (w 0x2c6c043496f96a6 0x25d64ba808692e7 0xa824e8c07d15ed 0x1eb668482a18f5a) (w 0x21aa495c92b010d 0x281e43489e38aea 0x8c42e8d231151 0x283666780dd0af2))) (q (q (w 0x202c3eec2970fb9 0x624506886b089a 0x21aa405cccf1152 0x124406e4a0d941a) (w 0x33ec42e4a7f999e 0x22a4012808295c7 0x2b9e06e8ccf004b 0x28340c7801f1a4d)) (q (w 0x22a45738d05021e 0x7e53f8ccf01ba 0x113406e8cb10105 0x7e4548ccf003e) (w 0x19544dc8d1b0509 0x43e07e86e10dae 0x14f64ea89c30a79 0x1da20d2c1a50045)))) (q (q (q (w 0x320468f45f98bf2 0x219a145c28b051e 0x1eba147c7530332 0x25863d887c912c2) (w 0x1cde39d81950e6d 0x1cdc0d581990ec1 0x1cde09c8b028357 0x83415783011a2d)) (q (w 0x10642098abc941b 0x1bb253fc40f02f2 0x21a573c42f130e 0x13d429849d393a6) (w 0x117e22f80868a63 0x21a15ec2bd010d 0x175c04345d58baa 0x16e62dc80868baf))) (q (q (w 0x21a2dbc5b7010d 0x13d404345bb8b76 0x176e2d185da89eb 0x21a2eec5a30bb9) (w 0x168c27d495b92b6 0x174e2e9808689f7 0x21a232c465010d 0x29cc043446388c6)) (q (w 0x13e62d184f894e7 0x21a57bcaf7010d 0x168c5d54b039732 0x2c5e5d780869627) (w 0x2de201ac035010d 0x2a440434b1b8b46 0x2c762d18bca9523 0x21a279c5a309e5))))))) (q (q (q (q (q (q (w 0x28bc0434927924e 0x273e4e78086945f 0x2e6a490c921010d 0x168c5d64b538b46) (w 0x2d065a0808696db 0x2ef2083c107010d 0x2fac0434b798b46 0x27de4fb8086972f)) (q (w 0x21a1bec37d010d 0x2ec0434b9997ee 0x2e6e5df80868177 0x21a163c2c7010d) (w 0x310c04346a18d42 0x180e30180869757 0x21a2e8c5d1010d 0x315c0434aad955a))) (q (q (w 0x23de2d188f6975b 0x21a160c2c1010d 0x168c44b430f861e 0xc662d18318912f) (w 0x1a0f2c1e5010d 0x168c0ab40078b46 0x2ebe63e808682af 0x21a03ec07d010d)) (q (w 0x168c0d14bb198b2 0xe2e2d1838a8347 0x21a1c7c38f010d 0x298c04348b99172) (w 0x2c26584808694c7 0x2b822a0c541010d 0x168c2354ae18b46 0x5862d1816088d7)))) (q (q (q (w 0x21a475c5a311d5 0x33f4043426384c6 0x2efe6208086977b 0x21a479c5a311e5) (w 0x294c04342c38586 0x2cfe59f808694a7 0x21a24fc49f010d 0x2cdc04347a98f52)) (q (w 0xa60148086966f 0x21a27ec5a309f9 0x143c04343c5878a 0xb6e16d80868a1f) (w 0x21a2d1c9d1010d 0x14c404345b38b66 0x14c64238744810f 0x214a423c4c90105))) (q (q (w 0xc2464d49d1929a 0x197429588d8978f 0xd3429a83309797 0x1c0a29ac12f097e) (w 0x19e45ed45ed8bda 0x39c0b647038d22 0x5b632488b481cf 0x56e063815b02d5)) (q (w 0x5ae41b85751071 0x1f02324cae510a5 0x124a5e8c79d0322 0x7e428d4beb89aa) (w 0xfa458d41f98782 0xfa42678b1a97e3 0x303e08e80aa97ef 0x16ea60fc5771069))))) (q (q (q (q (w 0x7044ce4c4181a6 0xcfc1c84c4389ae 0x315e19f870098a7 0x2f742c4c5890bf5) (w 0x270c2fd4c59868e 0xbce34882f298b7 0x6f463ec4d71339 0xe04201860c9903)) (q (w 0x12ec3db435d86ba 0x133c13147b79972 0x183412d8a00991b 0xa8a64dc56f099e) (w 0x147c0a68cd10dde 0x109c21e844b088e 0x326c4e987d10b32 0xd9412d82570b82))) (q (q (w 0x133c3068be71562 0x1662377cc8d0ade 0x4942584c8d8bd6 0x133c2f58ab08963) (w 0x133c306825b0b32 0x133c5894c9b8ade 0x326e3778c9b0ade 0xd6e0f5835b16f1)) (q (w 0xa6e2b7829b12dd 0xa6c5bccc7b0c65 0x32c414e8b429963 0x15bc30684d50ade) (w 0x336663d801e9963 0x32c6658836b06ca 0x79c5aa828d12f1 0xa6e1b2829a92f3)))) (q (q (q (w 0x212442588110f5d 0xd9617580430f16 0x1672408c51f0bd1 0xa344f08c8d0466) (w 0x33c24f0c56f0046 0x1cfc4304c8d8d7e 0x18bc1e184fa8e7f 0xf0e2b789790a56)) (q (w 0x12d426a84e51095 0x1b742f285c10c0e 0xe4434a86991232 0x147c42b86771082) (w 0x283c45749798b32 0x24cc36e8a6109ca 0x872507c6910d32 0x21843c684e5025e))) (q (q (w 0x876507839119e2 0x14cc184812f1175 0x1b843148a610e7e 0xbac10e86bf09ca) (w 0x109c4bc84b509aa 0x2d4c19f825b0fa2 0x326c5bd83c306b6 0x15bc658829b13c2)) (q (w 0x247442e412f85d6 0x2c4a10eca231132 0xbac4f083c3025e 0xc2448e412f8ade) (w 0xf0e21e82a286b7 0xf0c1ad843d196d 0x166428f829b1962 0x25bc12b89d30b3a)))))) (q (q (q (q (q (w 0x95e097856f1402 0x10042b787d11681 0x1444097825704c6 0x181c12d890a825f) (w 0x4bc2e089df0ade 0x18342008cee825f 0x4be2b7812f067e 0x95e17b8c1705e9)) (q (w 0x1d6446083831705 0x167214dc3870312 0x20d21e1c56d087a 0xf0c46c473f86fe) (w 0x3bc1c187be8787 0x2f6c15481069217 0x8c27b890b05ee 0x12d45f0873f109e))) (q (q (w 0x1a6433c86dd09c6 0x236414d83950d22 0xa341488bef04fa 0x8c01688670786) (w 0x219c183873e820f 0x1cfe011850d005a 0x213c1b48c3d19b5 0x22cc4518a6307ae)) (q (w 0x122c5db8be10c22 0x26343ac84d50856 0xe5408386911182 0x9f446c829b0e7e) (w 0xa341488bef0bb2 0x143401688670786 0xda437d41078046 0x213c459880f0f36)))) (q (q (q (w 0x10f4460856d16be 0x1dd4248848f06b2 0xa345f785d9020e 0x219c1e1827d0522) (w 0x8c28688d9005a 0x41e2bd8834805b 0x333c40c82a51975 0xa6e08287ec851b)) (q (w 0x2222146c4db0519 0x2ebc5cc4359903e 0x15fc41a43c3945e 0xdf62b0837c8c23) (w 0xeda37dc2971471 0x28e4249473f9302 0x153e2a788c8901f 0x19741488a8517d9))) (q (q (w 0x207e18483909033 0x219e3bc85750eed 0x6dc4614889860e 0x28a2451c57511d2) (w 0x29f4438490b8b86 0x114440f491d93e2 0x25be184831288a3 0x17a24bccbbb0fd9)) (q (w 0x26ee23e89819376 0x1b2e48681390d95 0x59a4efccf31181 0x1ce2029c05300ba) (w 0x674435405d8372 0x9c01789568e73 0x9e63480d10216 0xbe48e89f11081))))) (q (q (q (q (w 0x42e45b85771165 0x210a40dc81b08f9 0x1b2c42c48b386f6 0x14c667491d917a) (w 0x121401340538312 0x119e2528466804f 0x16ea013cc7b004d 0x241456544858b82)) (q (w 0x63c07e8cd313c3 0x25d6227897493e3 0x28060888d2b0229 0x1ec44b083470b11) (w 0x1ebc39786950be2 0x1e04621837b0b13 0x17c424d84bf0d56 0x1f0c01189c50b86))) (q (q (w 0x55c1ba8588941f 0x109453a83bf0daa 0x1ee41f78821168e 0x271425a85c3141e) (w 0x8c2bb87bf13d6 0x3f461d41578f86 0x15f4439458990ea 0x28a61c187b2941f)) (q (w 0x1c3436285af01fa 0xe941d382af0b5a 0x29f61958908945f 0x2a161838bfb19f2) (w 0x67458a832b0721 0x24243c78d0910f2 0x216c542876b13e2 0x67463a880e8657)))) (q (q (q (w 0x12445cb8879110e 0xbfc18488850a56 0x1a04542876b0656 0x16bc363869b0caa) (w 0x28bc63d87b301fa 0x210c662885b08ee 0x21da195c1870046 0x674520806f19da)) (q (w 0x123443c843d12ae 0x203e1dd83a50746 0x13fc48c85e91109 0x9f413f864f1472) (w 0x9ec4b187470556 0x1f6c037808b081a 0x8c28285830752 0x21d4407876b060e))) (q (q (w 0x283c0c388430656 0x21e44ab8cc510b6 0x283c19588750776 0xea41f18a8e8753) (w 0x65407786cb10ee 0xe941d1880f0ed6 0x61c4218cc510b6 0x283c19588750776)) (q (w 0x1f72195c0231452 0x2821d4c44d037e 0xdd442d827b060e 0x194431e86b30836) (w 0x1d40c9855f0c9e 0x1dac15083a90e8e 0x2861d183a11a12 0xd1413f830106f1)))))))) (q (q (q (q (q (q (q (w 0x216c51a85b119a6 0x240c1ba86850d22 0x210c0938a450c9a 0x21ec03a818d06f6) (w 0x158c61740038006 0x1e3c0018747052e 0x286195887f0142 0x112c19585c510fd)) (q (w 0x1e3c0018747052e 0x8a466140038656 0x21dc1a385590972 0x13d41ba83c310b6) (w 0x9ee1bd8843074a 0x2f721bcc37510b5 0x216c1a38bd9141a 0x1c3c34d862906ea))) (q (q (w 0xe9c13d82af0b5a 0x210c17583a510f6 0x21fc050887906f6 0x9a4382427b8656) (w 0xe862b08b550e6a 0xe5440f827d18ad 0x18c1ad43a98612 0x1c0428f833f09b6)) (q (w 0x274a031c5610b32 0x2854031826914b2 0xe8444283a90d22 0x221c2b0837510b6) (w 0xe9c1bd884304f6 0xc195887f074a 0x9a60ce83788007 0x9ee1d283a714b1)))) (q (q (q (w 0x252443b82db1086 0x1954384837b1086 0x3f42d786c70d82 0x21e4134800310ea) (w 0xe195887f0142 0x21da050c4f50a15 0x28bc12288750212 0xe941d380a1055e)) (q (w 0xc439832b10fe 0xe8c42f40039166 0xc4064269874a 0x1ecc1c1880c8007) (w 0x2c0458940038006 0x117c604432b8ac2 0x29ac53c823c86f3 0x9a451443a188be))) (q (q (w 0x158c1f28c9284d3 0x21f42bf8873087a 0x21fa1d1c80d0006 0xc43e83a30af6) (w 0x117c1f78a5a8007 0xe96049871c8747 0x20341d3c5891451 0x22042bb887c8abf)) (q (w 0x119453545998006 0x275c2c445af966e 0x33c43b8acf04d2 0x2754134465194d6) (w 0x11942c488770d82 0x16fa2c4c80d08c6 0xe0c3d985890ca2 0x1b8c592868f166e))))) (q (q (q (q (w 0x1664406827b09ea 0x21cc2ba887f0e1a 0x22cc00188810af2 0x1b142af427b901a) (w 0x16644a0855f84f6 0x31843af88788b13 0x25404587b30e8e 0x203400188810b12)) (q (w 0x157c1dd827b0dba 0x258c3d940958b32 0x21e43b5852500de 0x24fc245848f12ae) (w 0x157c1dd809509f6 0x189c40685990006 0x15e4439409584f6 0x2560018881012a))) (q (q (w 0x9a443b83c3074d 0x13d413d8b4b0d8a 0x166404a837b1086 0x21fa04ac2eb101a) (w 0xc44080950aea 0xc1bf88288007 0x13641ae4003901a 0x5440fe8022812b)) (q (w 0x145c0be815084d3 0x5f6634826909ea 0xce2134c4f50ab1 0xce60be827b8906) (w 0x5d458685791711 0x1a442f2899886bb 0xd7432789031232 0x1bd428f82bb0542)))) (q (q (q (w 0x3941c180390702 0x9540c4836d06fe 0xcfc19a839b0122 0x13bc2df85c1137e) (w 0x183457b886d14be 0xf944b98339190a 0x159c58b805f08f6 0x248202fc26909ea)) (q (w 0x16dc581848b0bd6 0x17c0be84f504f6 0x9ee58b83e50123 0x2444fd82750045) (w 0x9d6134827b0a9a 0xcd60f4852f0bbd 0x146419a838f0a6d 0x142c1dd82751522))) (q (q (w 0x17c13d82590122 0x17e27a817d04d2 0x24603b813702ed 0xe420bec07d14c5) (w 0x5da12cc175120a 0x171c27f4269922e 0x2bfa13ac5e90bce 0x56213dc3ef193e)) (q (w 0x29ca19ac4af1042 0x2b3c460433987de 0x23142bc8577111a 0xe06557817486bb) (w 0x1da43a281930f61 0x24dc34141ab8356 0xe9e09c83808737 0x1141ca8a430ecd)))))) (q (q (q (q (q (w 0x11668086e10d36 0x11ee25c8aed1a01 0x120e0d889151715 0x13fe00184b71631) (w 0x64c4658b7d0eb9 0x145e3e48c35032e 0x2b52292cbd50b71 0x67c011453789ea)) (q (w 0x1f8a2afc4f50a9b 0x25b45b98b3b03ea 0x19dc2f241f58a26 0x18a448c832d11f2) (w 0xd72289c6e10db6 0x10c419f851309ce 0x156411480ad17ae 0x10c66638b72815b))) (q (q (w 0x48c0c482770159 0x14b41138223044a 0x10c459d87e306ea 0x17040fa8b090a3e) (w 0x2ab415482bd0192 0xb0c16085bf0912 0x168c0ea849908c6 0xf941ff83ed07f6)) (q (w 0x15642b38b1707f2 0x157c27a853700be 0x3262318b02815b 0x20e44768c0310a5) (w 0x8a091c8ef10d6 0x3240ea81f58472 0x88e27a85590abe 0x7d627a81f50ab1)))) (q (q (q (w 0x9cc10081e71651 0x143c2df8b09057a 0x75423182c30582 0x15642af822303ea) (w 0x263a056c0ad09ea 0x79e43188610972 0x2d420facb9b11dd 0xdac132405580aa)) (q (w 0x139c08789c48403 0x15602a82548447 0x7e2112c48f1839 0x187c37c41f98a5e) (w 0x2fc00c804b04a6 0x2e9c250815f0bfe 0x263432389c302ea 0x12fc34886931206))) (q (q (w 0x31a441c40bf8006 0x197434f850c82bf 0x21ac4e88906844f 0x9963e1837504a7) (w 0x334c453848f17e5 0x24cc3138691162a 0x21ac6938b5d0d16 0x494132877906ea)) (q (w 0x5143cf814f0f86 0x20e40aa8853055e 0x9de58a88a684e7 0x13e42868c6d11f5) (w 0x24f420081f6857b 0x3343b1892b09ee 0x1d5a0fbc0d501a6 0x6440c688c5108e))))) (q (q (q (q (w 0xb063cf87c3186e 0x35447d84c91279 0xdd443543ed8a1a 0x122654f88c48863) (w 0x2c5403781f7114d 0x12d41f68489148a 0xb0428688fb127a 0x4946348839057a)) (q (w 0x214c0a787c301aa 0xaf60a2879f02aa 0x23b443589d1103d 0x5140aa8bbd06ea) (w 0xcc21f6c37f1072 0x23bc1a685fb0a7e 0x1a144e1869107da 0x20e458a864d1206))) (q (q (w 0x16ec1bf88a70b82 0x2cdc4718a09044e 0x35406980cd024a 0x554429814f0f86) (w 0x33615e81450f3e 0x334011837f04e5 0x3360a781450582 0x2a0a069cc7b0f85)) (q (w 0x17f20a7c465019a 0x177c2dd41558b82 0xe7c1498022844f 0x1e7c160871284e7) (w 0x33406b8a82857b 0xaf615e87c281af 0x109c21d84e51189 0x1d5c0cd8634869b)))) (q (q (q (w 0x133453688c50116 0xe0c3e184b5094a 0x3f449143ed85d6 0x66c33688c48913) (w 0x229c22784890132 0x1d5c1c187c308c2 0x229c5c887788913 0x3f422787570912)) (q (w 0x118445383830f86 0xb9604582e48913 0xebc36b834d083d 0xb04142842d1206) (w 0x122425a84a507da 0x1f0c23088a7089e 0xd3606682e50706 0x1bc4d084a514d9))) (q (q (w 0x8c31280cd069a 0x25643f88a98869b 0x9e6268827887db 0xc1c07781951945) (w 0x36407187790913 0x214c0a7886b04f2 0x23bc06b8c7b0f86 0xdd4066834d1542)) (q (w 0x2b1413240d78046 0x894313827681b3 0x21ac5ae850d0d16 0x2b1406c877906ea) (w 0x1f0c06b879f0582 0x29ac27d82af18f6 0x214c0a780cd069a 0x8c1bd815f0046))))))) (q (q (q (q (q (q (w 0x59c1ff84ae81af 0x36607181bd099a 0x25c45ae81c710d5 0x23bc32684cb0d0a) (w 0x1e7c16082bd1596 0x214c06680d90f86 0x1d420640d9830e 0x7040df886b0eae)) (q (w 0x20e415788950dfe 0x2b141328022838f 0x3f406c8779038e 0x3346348839055e) (w 0x53c0c3885301ae 0x21aa06cc8a70f86 0x71e0ce814f998a 0x2d72132c4d117e1))) (q (q (w 0x88a13bcad91326 0x103c0ce81790826 0xc7452a422381fa 0x88c21842798646) (w 0x231445387c3112a 0x57c06b802301b2 0x3642308a8281b3 0x36663d80cd819a)) (q (w 0x2402111c7030e59 0x1432160ca0900be 0xc8e210894107ca 0xa121a6c48d114d) (w 0x1972218c81f120a 0xb02252c8fb00be 0x31f4252450f86ea 0x2e2460a451381b2)))) (q (q (q (w 0xd1c0fa458990a6 0x299c30541f5867e 0x7d426c891911da 0x241c477864f067e) (w 0x214c5c48589094e 0x31a441c8307030e 0x6f40e0877910d6 0x36445b85130312)) (q (w 0x2b4a0facc7b0f86 0x1cc03a80710a86 0x2e24537817b19b6 0x3f445b87f710a6) (w 0xd5c5f985e682f7 0x50c04a816916da 0x2754384871902f6 0x1b1c36089b90caa))) (q (q (w 0x23b426b8455007e 0x2d42468491114e 0x31ec3e180d9116e 0x38c0fa8c691072) (w 0x2565be8757037a 0x238c157823710a5 0x1d42be83990046 0xfe421d8403112a)) (q (w 0x135c47684ef061a 0x20e40fa81930916 0x2543bc875718d2 0x214a0a1cc7b0f86) (w 0xa8425a8ca9030e 0x1d5c0c98c691072 0x31ec3e180950ef2 0x7d40a188a708aa))))) (q (q (q (q (w 0x22520bdc0d9116e 0x5ec0468075133a 0x1d5c0c98143114e 0x1de40fa80d9116e) (w 0x2df463d87c3012a 0x214c5c48b748287 0x21ac183818702f7 0x50c0c487790382)) (q (w 0x31a441c80950542 0x36463d87c303ea 0x1954320820e812b 0x23436380710d36) (w 0x2982046c003014a 0xdec4298375129a 0x31ec3e18095114a 0x5d4326868501b2))) (q (q (w 0x1f0c06c8095114a 0x53a0a1c02318f6 0x31ec04a81431a4e 0x53e24682a08287) (w 0x1f0c0a180fd114e 0x57e0af814398f6 0xd4434885b10c39 0x2b6c12c890305a2)) (q (w 0x2fcc07e8b6513e2 0x19b425241c19072 0x23443fb81c083eb 0x7d4634886b031a) (w 0x124445380830eae 0x1e7c45b80b5091a 0x31ec3e18095114a 0x19320c6c15f01b2)))) (q (q (q (w 0x238c40381c18a7a 0x2c2c513805f00de 0x2fac477889f094a 0x22dc248840107f6) (w 0x11dc25a88a50f3e 0x8de07e825883eb 0xd34435801f03e9 0x1f0c04a815f031a)) (q (w 0x63666280d918f6 0xdfc41c837b04a5 0x143c3bc88a50582 0x57c06c87c3031a) (w 0x8da04acc7b012a 0x57e435883917e6 0xcbc01f82a912e9 0x2ec5c7833f10a6))) (q (q (w 0x251425c88ef0ba6 0x193434288b7096a 0x1b5c271864f1366 0x229c4628b151206) (w 0x231406c81c7031b 0x1f0c6348839012a 0x33c11341c798f6 0xf41b384b301a2)) (q (w 0x124a067c1e90386 0x13fa068c095038e 0x179c2718d0105a6 0x240c1e489190dae) (w 0x26dc56e85f50c9e 0x6740e3c0fd162a 0x20e4468886b17e6 0xf3c27f41e991da)))))) (q (q (q (q (q (w 0x17a42718d0105a6 0x240c48c86d70bce 0x5d456e8adb0c9e 0xb64197885283eb) (w 0x16ec27f82a912b6 0x17a427385c1079e 0x1a1448c86d70bce 0x24326864f1206)) (q (w 0x34423188d1001a 0x25446284b911da 0x10e2004c0d9116e 0x32c35a809100e2) (w 0xc25b84e10d46 0x2b7c1918894844f 0x1fdc2738427044e 0x89e03788b711a2))) (q (q (w 0x14242d9894111b5 0x16ec2db82a905ea 0x24642f385e90b82 0x89c37086db0d02) (w 0x118c004817700de 0x25446288ed03ea 0x1f0c46880d9116e 0x344634883918f6)) (q (w 0x254435783e08013 0x3e40258acf0c42 0x5d40bb84a101d6 0xae432a898d112a) (w 0x2d427186e10dae 0x31ec3e188b70fee 0xc06c8095118a 0x6ec203815a8097)))) (q (q (q (w 0xd9c306877906e2 0x244778bf3061a 0x12c25a89450972 0x31ec06c88b7001a) (w 0x118c41c8095118a 0x2663488ed01a2 0xfec025c9130045 0x1ac06c80c700fa)) (q (w 0x1e7c068819b0eae 0x231463d87c30322 0x31e0048189012a 0xd8c0088279019d) (w 0x1de43ab879f018e 0x65c0cd819110d6 0x31ec3e18009033a 0x21aa004c095118a))) (q (q (w 0x2ec19f8367120e 0x138c68084b511de 0x1a74481879f0dae 0x460cb80ef02ea) (w 0x24008848f0ef1 0x22dc634883901a2 0x231463d87c301b2 0xc30c4009812a)) (q (w 0x1600180048023 0x188204ac0030c3d 0xc5b740bb8006 0x33e00184c6818f) (w 0x1a9a068c0030759 0xc3f2415b8006 0x89e00186a88377 0x1cc211bc0030c25))))) (q (q (q (q (w 0xc40442538006 0xb06001878484f3 0x3032168c0031739 0xc60842d98006) (w 0x32e00180ca85eb 0x9321a6c0031449 0xc455424d8006 0x4fe001813e86a3)) (q (w 0x11ca060c0030181 0xc10743578006 0xd9e0018d14841f 0xb5a1b8c0030b29) (w 0xc27042d78006 0xe0018a00875b 0x16ea1f0c90302ed 0x101e2e086e116d2))) (q (q (w 0x2b3c2318ceb0dc9 0x23c37244399282 0xca619483b88877 0x4a2018c37b0061) (w 0x66c573412982e2 0x6460c8898a88e7 0x23223bc40b0b15 0xb54454408d8326)) (q (w 0x10f456441938c66 0x29d402d842109f2 0x2ec216ac08f07e2 0x108416a84b38802) (w 0xfc4536808f07e2 0x148c58a42d5811e 0x27ac0b584b781fa 0xebc20084a9089e)))) (q (q (q (w 0x31a402184210c6e 0x4941f8808f05aa 0xdd40a48153009e 0xfc40478421087a) (w 0xb565cf84de82a7 0x23c210867302a5 0x5aa02dc05b07e2 0x1e720a9c9eb01fa)) (q (w 0x16c53643758aea 0x239a02dc3f1011e 0x20dc43488511806 0x113c21643f191d2) (w 0xa1421389868953 0x16c01143ed87da 0x16c6118c2680b7 0x131e410805b03b2))) (q (q (w 0x12b226fc0770175 0x8dc0dd44e188be 0xac617b8a2b0562 0x13a2161c2c30785) (w 0x12343bf44e9833a 0x13a446544ff8a2e 0x8f2274c4ff0f92 0x15e21e856300ae)) (q (w 0x13ba11ec3091741 0x245427344ff944e 0x6c604d897d0362 0x29da287c1b50bed) (w 0x2f72289ca050afe 0x134197451792d2 0x2df4462404d865a 0x1f0c6938099033a))))))))) (q (q (q (q (q (q (q (q (w 0x7441c9452390d6 0x27445628d2703a3 0x5ea2a1c85310d6 0xee22c5c30701de) (w 0xabc2fa85959282 0x14ea2cccb8910a6 0x123c1dc45a38452 0x1a2c31385b1962a)) (q (w 0x23bc2d183330b67 0x2e2442982af068e 0xbac5f9858b0ef2 0x16cc53045b7870e) (w 0x1de45c488530b6e 0xe1c1758bf30b16 0x19722d9c8db1406 0x1de427d850d044a))) (q (q (w 0x2e242fa83b90b16 0xd722dbc853055e 0x27422783cb0916 0x24420b80bb0946) (w 0x5dc00c82af0afe 0x2760ba80f501d6 0x27444a89410b65 0x2d2c45b87f70486)) (q (w 0x1bc40f86870e16 0xbac5f98b150772 0x1a441c88301070e 0x1a2c31381771266) (w 0x2e2442981d114c2 0xf2e03880ca813b 0xc0404e861b0cae 0x5dc0ba8391060a)))) (q (q (q (w 0x1a2c49986270d22 0x1fdc4688a6103a2 0x23ea04ecb8910a6 0xccc13685050b46) (w 0x16c432686850e12 0x23441828bf30612 0x2e2415782eb0fee 0xd0c1a0858b0ef2)) (q (w 0x2741a388ef070e 0x138a199c8530a72 0x26e436e847d129e 0x4fa1c3c6910d32) (w 0x11c08a80b7002e 0xf4400b8356816f 0x45408884e309ce 0x11c33f863f0dba))) (q (q (w 0x65c1cc82f715b6 0x4dc001435781de 0x258c27184e7002e 0x189c36e811502ea) (w 0xe07781970c7e 0x11d407080d10c71 0x45408883d30172 0x30200bc2d3032e)) (q (w 0x4dc00d83cf0562 0x1b840ba896309ce 0x5c31d86411206 0x1a342f482f905a6) (w 0xd5c00187210cfe 0x131a001c19701de 0x2e657f801787de 0x43426e83831a41))))) (q (q (q (q (w 0x33145bc40e18046 0x1154219410d89ba 0x44627884f514de 0x1f0a158c4f513ed) (w 0x13c415f42d38e72 0x3ac08282670a3a 0x292401982af1956 0xefc01d81fd0072)) (q (w 0x137407085f918d2 0x8c1bd87af0576 0x1c3215fcc7b021a 0x2d6c2788a6f19ae) (w 0x32ac03082670072 0xfcc1d783bb06fe 0xb8411c806700b6 0xdec3d782bf0daa))) (q (q (w 0x31ec01181a90576 0x4442ad42bf821a 0x32ac03081471082 0x19c02d83f301fa) (w 0xeec5dd82670472 0x6a408683af077e 0x99a030c19d18f6 0x41427882af0492)) (q (w 0x544019851d1082 0x32ac01d81fd06f6 0x1841708a491776 0xafc0ce83730072) (w 0x14e426e80e10bf2 0x31ec08680230816 0x3352019c10d0102 0x112c0574061810a)))) (q (q (q (w 0x6a40c48bbb00ce 0x15e4169829700c2 0xcc1ec8023021a 0x340a030cc7b09ba) (w 0xb4c14b80610076 0xcc1ec85790046 0x3842fc810d0312 0xce63d81a909ba)) (q (w 0x186420819d0f5d 0x2063e4819d10e1 0x340a042cc690071 0x18cc63381a9007a) (w 0x38626e81890522 0xfd2082c4b90d85 0x1c9c3fe41478472 0x17a42f3851f0b86))) (q (q (w 0x6a627d86790e32 0x1aaa11ccce51071 0x217215fc4b50c1a 0xb861a381390572) (w 0x226a1abc0ef15b5 0x31421bdc8ef0af2 0xe0e61c8c490afe 0x332425c88ad1871)) (q (w 0xabc18683568733 0x29844b3881e87a3 0x2b7c06583ac87a7 0x235c31386dd0122) (w 0x2162048c4b91006 0xeb625a84b916a2 0x21021f9c3691a31 0xa6a1fac8610272)))))) (q (q (q (q (q (w 0x5743b9429b8202 0x10ce243815082bb 0x310223ac45f1439 0x2154055446388c6) (w 0x2e0c460448780d6 0x186030884a8a3b 0x333c319803b090d 0x31ec6628189091a)) (q (w 0x121e5be81aa8077 0x16ce28a85b181ba 0xee63d8cc50076 0x6ac2dcc48d0c65) (w 0x2df406e45c7998a 0x33142d845df8a2a 0x148a2f5c48d18f6 0x112c21f83d90af2))) (q (q (w 0xec2fbc5eb0c66 0x12aa01dccc518f6 0x25e22fcc461028a 0x333c01d85f9169a) (w 0x331466784d1198a 0x5141ac84e88bfb 0xd666628ccf08c2 0x25e2040c0811195)) (q (w 0x331401d835907d6 0xb7413043598bfa 0x118461f84d102d2 0x6241f5897901c6) (w 0x331466785150076 0x5144bc41698be2 0x17f41ac81690292 0x52601d8cc5199e)))) (q (q (q (w 0x5246628487091a 0x37442388a882d3 0x5240b48cc501bb 0x50c372414998f6) (w 0xdac1b4800e8287 0x15e4169835c801f 0xcc65b4169998a 0x31ec66285f684c3)) (q (w 0xd76018802286b3 0x32b414b85750a45 0x8c0458817015e 0xd642e3806b0312) (w 0x31ec662848d199e 0x31ec66285c70bbe 0xf642bf851c87d7 0x31ec66285eb090f))) (q (q (w 0xa5c65d43eb87d6 0x34741ec85790a46 0xfec274c023198a 0xfac63d84d70b8f) (w 0x2cdc2be8cac8bbf 0x158c65645eb87b2 0x17de662857d02d2 0x44a2feccc507b2)) (q (w 0xb7c2d080810a3e 0x1a1c0b48919052e 0x8c1bf803914c2 0x17ac2fe840907ee) (w 0xcfc03081a107b2 0x123c09280d5030a 0x1ac0b3816f091a 0x52466281890bbe))))) (q (q (q (q (w 0x404006835918f6 0x33142dc80e307d6 0x31ec6628a7118f6 0x3561458022801b) (w 0x2e340b78b67181d 0x38e3198ccf0312 0x12341fd84e90c65 0xfac1ac80e3198a)) (q (w 0x344bc80670292 0x12343198ccf0076 0x25e2071ccc518f6 0x18cc01d800d1a66) (w 0x44e6628c7b091a 0x14c2048caf0ae5 0x333c033807d015a 0x10220b3ccc50c66))) (q (q (w 0x18cc667806700a6 0x59c23585f70b8e 0x46408e825b001e 0x2ac05783d9007a) (w 0x19c07181131282 0x1234667863312f2 0xec6628189001a 0xfac1ac8c7b0292)) (q (w 0x61c6628c7b0b66 0x14c40cc8b9e801b 0xee2b38af6801f 0x32b2029c5790ed9) (w 0x3282055c4dd18f6 0xf4059843f0896 0xd8c1af8be3053e 0xf603581890156)))) (q (q (q (w 0x1a45f1831d04e5 0x2ac01e81c30312 0xa4c1528a0880d3 0x2ac01e8189073e) (w 0x1004090841c815f 0xa64034818902de 0x70c057831d17c6 0x1972071c0ab007a)) (q (w 0x46c059843f0896 0xc745f1829901c6 0xf40e18189015e 0x1f0201ec0690156) (w 0x1ddc0cb806986ee 0x1a201ec0ab007a 0x2ac01e87550336 0xf41bb8bd0807b))) (q (q (w 0x254101403d8156 0x108c1d78c0680d3 0x108c44940ab884e 0x139c1d78411084e) (w 0x240c4d986d708fe 0x2be037803d0c9e 0xbd423f83c909cd 0xa1400d82fa8167)) (q (w 0x38e07e89030cf2 0x60a089cb630b75 0x1ab208cc4e3080e 0xcfc40f411b875e) (w 0x1b842e0869b0c16 0x2afa08ec4e71252 0x139c3da85e9084e 0x19e436e86910e32))))))) (q (q (q (q (q (q (w 0x17841758bdb0cfe 0x21a401e831311c6 0x14242944121998a 0x2f7c4288aa70416) (w 0x1bcc2cf8cdd17c6 0x109c474815b025e 0x17042e1851f079e 0x179c2f48a2b09ce)) (q (w 0x1a6433c89190dba 0x12d446786910d2a 0x21a401e831311c6 0xba44714149998a) (w 0x3314434803d0626 0x109c64a8b8482cf 0xfc42e1814b1252 0x59c4748a8b13f2))) (q (q (w 0xcfc18988e3096a 0xbac0a48869103e 0x526662803d0bc2 0xeda0a5c2af05f5) (w 0x8a0b3c9491552 0x29445d41698316 0x65e2138b848317 0xa120cdc9af0149)) (q (w 0x340205bcb15016e 0x24642f441c383c6 0x80e27a805483c7 0x96e25a8bbf0f6d) (w 0x193c0fa89191269 0xe72139c90d0272 0x78c327428b83de 0x12e432d41e38a3e)))) (q (q (q (w 0x5e420984e68527 0x11f2087c40f021e 0x246433e89b3047a 0x21240828858847b) (w 0x115425c8ca8820b 0x2a9409b820e8533 0x1a6c32a8641060e 0x209442087d3109a)) (q (w 0x3c405284590d8e 0x189c348820e853f 0x19fc33c81350c7e 0xc1c1578bdb15b6) (w 0x22c4430882f1092 0x3c6078829f0fce 0x6ee5e286b70375 0x1992082c1051095))) (q (q (w 0x2122107c1f3012a 0x16a42d382af08aa 0xa9648f88ae853f 0x2f6c16fc3891419) (w 0xd660928ac6863b 0x3f4422810f1081 0x2b74258881a86bf 0x1a4407182c086c7)) (q (w 0xabc10c8bdd03a2 0x12d46874377868e 0x20bc3e7865b0526 0x8f40c543898a72) (w 0x26cc330818b9366 0x300c1d488bc873b 0xe7445d88610d2a 0xca619480fd08b2))))) (q (q (q (q (w 0x1a04314831d17b9 0x2d4457c431d8d36 0x17a44988aa6873b 0x3f40a5439f8a3e) (w 0x2e7c18987c28297 0x11621f5c7b10f8e 0x15ec47343f781fa 0x15ec41b440791be)) (q (w 0x102619e8ce101fa 0x20dc434894b10a1 0x252442c440f916a 0x1202208c8bd107e) (w 0x195436282850832 0x106607e870f0e1a 0x10761a383d30071 0x1f1222cc3471915))) (q (q (w 0x20e2235c129164e 0xc244f844b1983e 0x13a641787951176 0x1b5a1bac3750f3d) (w 0x252208cc1190c0a 0x1932294c4b9153e 0x71a2b9c3470756 0x8406145a18612)) (q (w 0xfc17c84e70792 0x4d433c86dd08fe 0x96434886990ae2 0xc241a38c0308a2) (w 0xf2423680ce8187 0x23bc2ba88e8819f 0x169e2ba88c288db 0x1ec41a284bb05a9)))) (q (q (q (w 0xda419d42d58f76 0xa5c5a145b38bae 0x1f1c555875a8b73 0x1f7c06145c790ae) (w 0x22407e810f111e 0x180c65b82a309d6 0x17ae07e80388bbf 0x95a2fbc3af13b5)) (q (w 0x24d446a4215842a 0x18161a283d28bfb 0x184e5f38a5f1745 0x20f447a834714c1) (w 0x297c543461990de 0x2e4c2b68b7d1026 0x2f3c1bf87a909da 0x188624683b88c3f))) (q (q (w 0x18d64a486258542 0x141c0ca8d090ee1 0xae231bc86102e2 0xae231cc8c90a9e) (w 0x309231dccd11516 0xea45798699075a 0x2144011812f1642 0x12e40c143ad8afa)) (q (w 0x19dc1d688590b86 0x212c4208857104a 0x4bc2d58b76875b 0xa8c41e82b91642) (w 0x16ae011840b1192 0x184c373812f0f11 0xae425a84bb16a2 0xfcc3cb44bb8ac2)))))) (q (q (q (q (q (w 0xf4c09783451746 0x15459084bb1062 0x52225dc1390046 0x334427582b90612) (w 0x4e42be840b0976 0x2bec25a8a5e8293 0x4bc15c85611642 0x5244138863196e)) (q (w 0x4e4011840b0b56 0x8520a4cc69075a 0x19fc1ca8aa7040e 0xd0c1a080910d32) (w 0xabc18483d315b6 0x12e440188d7107e 0xf4a048c1390572 0x232c4188215868e))) (q (q (w 0xae2048c1390122 0x218c43884bb8972 0x52431c80910c27 0x141463483ad0272) (w 0x105c20a8bf48293 0xe407e8d0d0946 0x18422a813906fe 0x5c40a4800d04ce)) (q (w 0x24642f341498046 0x2df43a186ed0c9e 0x2f1a1d6cd090542 0x170c1d6878b1856) (w 0x209433b838b10b2 0x31a40a4884110ae 0x2ecc20b84a0875b 0x189c5a58d0912a6)))) (q (q (q (w 0x1864244868b0efa 0x4e4437883d11ea 0xc2420e883e882b 0x2fc4bd44178272) (w 0xe443e7883f0f12 0x18fe09c802f07a6 0xe415787ad15b5 0x15f42c184170c7e)) (q (w 0x1e3220bc4150272 0xf4415387691a12 0x105420b882710e2 0x31a41d681390716) (w 0x11343ee42a78292 0x52415381890326 0xee20a4c02302e2 0x3b2153c84b06be))) (q (q (w 0x1d0c03f805d00ce 0x3ac080847303ca 0xa9c03e80ad0abe 0x49409480030ece) (w 0x216425c82b90322 0x214441286770406 0x212c42687d310ae 0x52463480230afa)) (q (w 0x109c08e40038816 0x2064033c9d900bb 0x28dc25a825b17c6 0x334465b84eb0572) (w 0x15f410185ab08ee 0x102c0a48c690046 0x20fa03fc0030272 0x232a076c8310976))))) (q (q (q (q (w 0xee20c8c8d703ea 0x7d607580fd015a 0x4e40fa8a1b0321 0x102c31d41918612) (w 0x644309425b8afa 0x1fc31c80ed04b6 0x52463480030272 0x1a4448186348007)) (q (w 0x4e41a28cd304b2 0x20642968b1e80ff 0x1e7426c8bbf17c6 0x1fe044812f00fe) (w 0xa8405f8d090f39 0xfc41a38a1b12f6 0x28dc09c807f0ffa 0x32dc04487f309d6))) (q (q (w 0x160c634800300be 0x524011857d0816 0x191400684928007 0x5c40018189003e) (w 0x2d741f987948007 0xea45d186911266 0xabc02a812f1642 0x16f445e407f905e)) (q (w 0x20bc184807f01db 0x1fe45d884906fe 0x5260b88637197d 0x3240f784330561) (w 0x19e41dc82f9015a 0xc240fa86910186 0xdfc1a3882f103e 0x17c10188af117a)))) (q (q (q (w 0x32e445d814900fe 0x1f9c458884910c2 0xe20580230006 0x1fe19583fb1a39) (w 0x226a064c4411691 0x211444c882b1806 0x24ec387414990ba 0x182c1f985da8323)) (q (w 0xf4c19f899109b6 0x211458688991056 0x96e001817110ba 0x1a52158cd0906c1) (w 0x20941d480fd0316 0x62e1dc884110ae 0x249425a8be90f11 0x20c41c4865b1046))) (q (q (w 0x7b412281cf055e 0x1414590865f0d4a 0x8c22a85390b06 0x1fc1dc818b0716) (w 0x62e634825b0006 0xbe624e843d1835 0x109c28f8a650729 0x8f440d89bb0d2a)) (q (w 0xee407e88571096 0x193c15887668657 0x3f4195823d01e2 0x19dc17c83b908aa) (w 0x96c4208857104a 0x3c60c584fb18d2 0x16440058cbb14bd 0xe460d852d025e)))))))) (q (q (q (q (q (q (w 0x13ec24e8a3b0e4e 0x25e04b84228017 0x92c15b834311b9 0xe211bc237012a) (w 0x3c400583b907ee 0x2e634825b0316 0xd1c1bf83d31055 0x2c3444c889b0046)) (q (w 0x3c60b8885d108a 0x60c1a7831516ad 0x11ec25c821304a2 0x1f4c2c180c91096) (w 0x212a064c53910ae 0x62e1dc87d30526 0x320452e859316d5 0x11544ca878b0316))) (q (q (w 0x5c429c80c90772 0x412064c8570b86 0x26543b3878b1a12 0xee422a81b301fa) (w 0x3242e184fb05f2 0x210442b882510b2 0x31a4001800b01e2 0x41603785948193)) (q (w 0x1a2c31389531292 0x62e09c883d0c32 0x20fc15783090be9 0x21c20d9c139083a) (w 0xee40d9882702ce 0xc240d4895e82cf 0x1bc11a87228353 0x21c42e189410bc6)))) (q (q (q (w 0x1c9c0f7851f0352 0xe427d82af1476 0x3240c5816715e2 0xc00580f118d2) (w 0x2f9c5df8ba28017 0x334c2a386c88193 0x224c3db8791147e 0x20640338bec81e3)) (q (w 0x22340788067977e 0x4bc10180231132 0x13b464b407d80fa 0x1f644c807d0f42) (w 0x9643c8833f1a31 0x1f41dc80fd13e2 0x2c34634882b1446 0xc0b8885d108a))) (q (q (w 0x14b45da407d8016 0x2f9c5df8af281e3 0x1a742278c9082cf 0x4a45d4878b131e) (w 0x187c42580f102ce 0x297a078c49f0776 0x4bc17c8ba30ada 0x3c41c2882513ba)) (q (w 0x2c0b883bb093e 0x17442540f180fa 0x14b4148838d0b3e 0x209442b84db02ce) (w 0xcfc26a82e880bb 0x174094836504b2 0xe14412867701fa 0x210407883b918d2))))) (q (q (q (q (w 0x17603e800b02e2 0x10f421182711835 0x26dc41b40f18776 0x108c2b6881c82cf) (w 0x6ce14889d88353 0x17409c89b70071 0x6a41d780f10772 0x1f40b88c69070a)) (q (w 0x223202ec07d087a 0x14f43c88c391a12 0x26344e188930a6a 0x1a4c3b681f51266) (w 0x5244838a1b0d22 0xd1c634882b1446 0x21744228b0d1136 0x174005800302e2))) (q (q (w 0x6a6680884a80fb 0x166a101c64b0ecd 0x147c21e8c5d07fa 0x24641ca85e904fa) (w 0x340437086db0d36 0x2a3c1fe8b848427 0x84c42582358882 0x210442b88590cee)) (q (w 0xa6c4bf8b328427 0x193456789d50202 0x24c6768953089e 0x12641f383d700de) (w 0x92e1dd899b0846 0x9f41344251887a 0x123460d806f0dea 0x4e412884411282)))) (q (q (q (w 0x109c6488b2a84a3 0x79c12584b9089e 0x79e438813910c6 0x1bd450581e3094d) (w 0x11042468a8f02ba 0x209c43781e709ba 0x1741dd821304a2 0x18720aecc6900fa)) (q (w 0xe5448489ff0422 0x1a6c340891906a6 0x1b6c22881330b96 0x12e40e381830dc2) (w 0x21341dc884b0352 0x9620e3c8570fa6 0x1ab20f1c129005e 0x34243b3864b1372))) (q (q (w 0x110411a83af03c6 0x209433b80fd038e 0x2c420885710b2 0x31a41dc807d00ba) (w 0x232c2d0883e83cf 0x2b4435f421391ae 0x2ccc2a7821312f6 0xf5c4a9864d13aa)) (q (w 0x4e4211841f00de 0x84e10988f48497 0x20f42a781c11291 0x14f436c42518272) (w 0x4e441884b91a02 0xc2407e8a1a84b7 0x84c1a3825104b6 0x4e412583af02ce)))))) (q (q (q (q (q (w 0x21c4294886282cf 0x1dfa0b3c167104e 0x3f432581e31a12 0x104441f89030612) (w 0x32045d9424b91ea 0x28dc184866f0a7a 0x252407e864d1436 0x4e412583470072)) (q (w 0x1e3468484968497 0x1a144ea89c30a6a 0x21c443489490c9a 0x1740b3824b104e) (w 0x2840f38c690772 0x59e005807d02ba 0x1afa125c25b106d 0x92c07e8a1b0b6a))) (q (q (w 0x84e09c8213068e 0x209c43180fd15b9 0x59c21384410426 0xee40f381390142) (w 0x1f402e800b02ba 0x178a005c02318d2 0x9f428f8bdd1236 0x1762e1859d0b2e)) (q (w 0x24645ee8abf0bc5 0x17ec399872f0d36 0x170c1a3805d0aba 0x222c03f832880bb) (w 0x31a441788490006 0x7bc1cf407d8016 0x9d203fca3b0e4e 0x22bc4ff84e7079e)))) (q (q (q (w 0x28645d83090fce 0x1104684864b0ee1 0x207c1ca83430142 0x19e436e86910e32) (w 0xee427489090cfe 0x141403e84fb00fe 0xc24001888b0b06 0x20bc15788611176)) (q (w 0x3b4005884918d2 0x31a441783091092 0x1f600588611176 0xebc2138abd115d) (w 0x277414889d9071a 0x136c5df87e90a5a 0x3c41dc889d09d2 0x222c0b8812f070a))) (q (q (w 0x20bc43088490006 0x1f603e800b18d2 0x108c1fe826f0b35 0x139c56084271336) (w 0x17a4457851f0046 0x8d2050c3bb046a 0x227406188af14d2 0x246436e80a10772)) (q (w 0x1a4434a86991372 0xc2403e88bd1806 0x218445d8c69105e 0x1f9c458888b1092) (w 0x2b8a005c0030016 0x5c441d83d91a12 0x64c001835d00fb 0x176a001c00b02e2))))) (q (q (q (w 0x1ac307816f05ce 0x1bf43ab81b90ace 0xcfc4a682b9096a 0x162c1e985b70ef2) (w 0x69c09c883917e6 0x69c04885790006 0xc4a005c0030a0a 0x225444c806b9446)) (q (w 0xc63486490016 0x2462bc88c48017 0x3324001800b18fd 0x6fc03d400b8006) (w 0x1de447588ee80f7 0x2fcc2c582150b6e 0x31a432481391072 0x69c2bc80030016))) (q (q (w 0x18843b640a18006 0x288c15783d10bea 0x4e405088991056 0x2c0018c690c92) (w 0x2b1a005c0031992 0xa0c32c40a180de 0x14e43ab82690cbe 0xd0c1a0808b00de)) (q (w 0xf4c01185990b6e 0x23445c488ed17e6 0x141441c88530fee 0x31a4005840b0006) (w 0x1db 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,74962293187201910412099615),(2,1805962143481282566),(3,581898014790542441863391010931),(4,1080944732324888602),(5,41210753645754959488409361003692949535),(6,1761313),(7,614076294640216609290952581153),(8,1787947744971800582),(9,1053922586415644778),(11,1058466873409659014),(15,105563720744993),(17,174),(18,68009161614701708844474398),(19,14161666199),(20,8670956108524597166144),(21,13892722831),(22,1139547610627752038),(23,1135012671697158205),(24,132505044115601),(25,8671010151720326799393),(26,1139547609620996210),(27,37783396492972694723559456),(28,1490998),(29,1139547610694778994),(30,128649974784033),(31,1540278906819895327),(33,14362787926),(34,3772978842397303845547784043626528),(37,13893189777),(38,1414163272303001611),(39,7637816833862081413153),(40,170159794802573447013674270624883251871770),(41,113259899133976),(42,139104396075234),(43,132506923425978),(44,139104932561077),(45,14698537099),(46,596749967690404270427043487776),(47,1058472921126355058),(48,8265006138415519318049),(49,5132046387853694033956232042569760),(51,104090266937300808756881576453717178134701170179890043354872209440),(52,32038157726939636452900870),(53,41210246521134729979124869118321762336),(54,132506923630817),(61,1139534413400613009),(62,8892258490609593229343),(63,4685796232328693161147684136353847),(64,9298167925029865488417),(65,123709823328401),(66,54),(67,1121525515335147634),(68,128656686399546),(70,156546505979493699787812038967310193704977),(72,131956428505167),(74,1823976541990764550),(75,62871780211568413543907354),(76,8855301933380123099169),(78,326707297479799010224456539914513796038687),(80,5276205698227399548954),(82,1540294300586926102),(84,136904298643542),(85,4198810397686880237968575770845206),(86,1058472920454709362),(87,86749061111011032009195535),(89,67797768039999964398932169738355474454),(91,26127463994133792572641112112475806934302799896598),(92,1058466873409667279),(93,1841990940500246534),(95,3579439764158967585178246059538173872339894287),(96,34456525915544701768908806),(97,1393961288191071237026515345867653634431639574),(98,916177787583101432530488442964),(99,1012721393541430119660534218762),(100,76473450443706896271777906),(101,14351814606019314769930),(102,1080984317696565360),(103,307039356319764441215959359516),(104,220458792943688),(105,16107044894),(106,58035080966592741019230241),(107,1080984320984899696),(108,131956093378672),(109,131957100331066),(110,8302021227051413110817),(111,139102986346675),(112,72844864969728566370246689),(113,124824800856404757194203143),(114,1044962122311000233),(115,66497856869814173953056908),(116,76472675473257231524511897),(118,41210753645750728026360023694256111647),(127,4612231017211802427484),(129,66196141802114400741752854),(130,1040445325859012623),(131,126456051884086),(132,8892389116448727556303),(133,131956832157786),(134,9664471073),(135,240186664672818719375585697814),(136,4766938253766190357717882698653718),(137,93700753977060328970051606),(139,8670987648569691291822),(140,480498808978236240255278244715874861965334),(141,1540340479806595097),(142,5131994359914743256596150453985312),(144,4746383463504526401776000793239574),(145,6490995069910590485377454237941792),(148,981886983817388059),(151,139104395567159),(157,37783211921949166198521888),(158,1058472921126330575),(159,222846737750257574251306500102),(161,72543850833281343355224119),(163,1062978719373975691),(164,6490995069909336106780441988153376),(165,93695994163116321102151711),(166,1008911880117420065),(167,1013428117349589015),(168,1058472919313989746),(169,8855491097759551512599),(170,1711502556964552764),(171,8519206292509740666384859980562462),(173,222657816199240),(175,41210936123061253803760776063729524762),(176,9335065932174168686707),(178,792729752825061391),(180,136904701427881),(181,131957100298294),(182,131957100593242),(189,39881261899389527615064919489227513878),(190,76473745654661374050680946),(191,8892168412026620747834),(192,777492843671939859775008243771),(193,4464634536726974890016),(194,1040449725315375251),(195,187),(197,23021416394821643462998874089004201098487609425951),(198,338961118836927814842548535442753462722586),(200,1670871199909281824),(201,8892195421527541555231),(203,72846488039964288179699744),(205,34759975013187610843996182),(207,1040455773166362759),(208,9150593972440189042721),(209,9298276019114752237646),(210,136905372598441),(211,136355548954703),(212,106393737105170645528297504),(213,864778000075456545),(214,1008911879848984609),(215,777474102996887604790609461278),(216,623984044054771227133366108177),(217,1085494517749375145),(219,37783101264017565484982304),(221,846785444946813311505247305798),(224,86745039725303814443991066),(225,37782510941170765541081120),(226,123708950913169),(227,22655773353403843832757769217119204794948512907295),(232,284745856294081232413839851546),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,41875103907943641952497364479131246614),(242,74962293205176722878677106),(244,337599988720117791765793691190697895649306),(246,194620672491619),(249,1324114368224616454),(250,71032915135853724371771415),(251,69521315270104604231188594),(252,1121523315238051975),(253,1013423729169260689),(255,1040449725516537879),(256,76473265746556739791331473),(257,8356949506674429261328574121984032),(263,30829084315358019092299782),(266,309521584070432314625576140826),(267,121509928059022),(268,123616834470152191827386402),(269,129206576603278),(270,5030547671036954320631944035401760),(271,9335174030106943537182),(272,7637672708777998164110),(273,284745856257174233466464870422),(274,8855477611153751400601),(275,224307083640904),(279,1342130966025822218),(280,15772000427),(281,139104597410001),(282,596755108650750441159244840992),(283,435581536260639390488881671462789463490566),(284,8855274924974552252467),(285,16643981342),(286,127243907144467348615258134),(287,1053944578930204810),(290,2332739577330310856690096788619295),(292,2332739577330310879208094925471775),(294,14351832620417824284678),(297,4427745561524495253556),(298,132506923581620),(299,93702598165047054264844328),(300,19647258430245742634549270),(303,1121528813870252205),(304,69823067006074602488594465),(305,1139547609687761010),(306,1058466323317891187),(307,14362001441),(308,19647110820264355939172366),(309,71335294263840300300902575),(310,4125806661722910743014263376384913609589063714),(313,20106885871129541728826450433118822422),(314,62476170258213150600646983293805625378),(315,29318849468124207614500886),(316,14942272545964605792262),(317,1058470171944542343),(322,10551929453568162258958),(324,224307486441571),(325,1058472913676066855),(326,9335137991967364071457),(327,8486367044206531452959),(329,2535585958705607738470006073344032),(330,40047212626786383767648961849900335248),(332,2535585955985303265378411156332566),(335,916141522391061676920597569591),(336,1013393482733314071),(337,136355147006072),(338,8265123232001669980187),(339,4543789651821552415300968297791519),(345,8633940996796946661425),(346,11289920813158069854226),(348,29319845736435318991872026),(349,1058472916629209118),(350,4868320570371933720248125938352150),(351,71334888480496226650529822),(352,15089702383366206349318),(353,8338914727844826472562),(354,837769598330101906),(355,9335174026812368273522),(356,549957784193497929607120731413282958934050),(357,950361788171845811),(359,9187564043223227007144),(360,4132561623150076952620),(361,8855301933377975492641),(362,41210611604507597074152461537741357085),(363,7869884441453393921042701894287377),(364,14942425704640249831496),(365,1085496718316494962),(367,6368961373795884011951493940174897),(368,34231515423619814515075923824446013471),(369,136904768463029),(370,120410416210065),(376,1085491220019675281),(377,1855580357618270240),(378,15053106169082507141192),(382,4612122900030191558685),(385,123617129618052973334986786),(389,11437526317883373985814),(391,1017933924591100018),(393,4464621025926280839200),(396,1139547061341610099),(397,139103322112160),(398,71947000857817277339220382600986361878),(399,1008905284121591904),(401,1080982122029244558),(402,711654509138894875),(403,27808651550416138681237526),(409,326710122738502948880034163708071736770591),(410,66499000662538279307149450),(411,963870386419859479),(412,8670956121173276180594),(413,1139544862318485692),(414,128658296782878),(422,247605841542286926641138581510),(424,15052993577442286829597),(427,16926990841650492131721241),(428,5718927555996428787726),(429,36574286156377732552253472),(430,16174932113),(433,36558212231945481753190616954401185814),(435,123323420671525002857275424),(439,1121528814205984971),(440,963203790936997240536834424849),(441,1499200),(442,131957100085276),(443,37361029557394780168056576227783341733437218488351),(444,8670956121173276205170),(445,138554572914812),(446,9335174030111171895410),(448,18136064199188913963876374),(449,9298194960924501876829),(451,97024377391585950821515286),(453,1139547061341659251),(454,1085495068646301872),(455,75263971181234360897831026),(459,1117025214175772875),(460,9298239996920775581789),(461,41875550185329618828039415127968317470),(462,626470506329994801637519245342),(464,596758131408097944533162475634),(465,9335110967620418527346),(466,118211392954503),(467,27505276271257128777539606),(468,792358098593123057195991621664),(469,1032479775902164654429017956383),(472,3579060206902842753046),(473,8782716688776668839248514517295126),(475,916113412467674390415538610231),(476,14362820694),(478,8670956121173276352647),(481,8338914727845095194738),(482,120410953359474),(485,117570065252510226595323919),(489,299616248522722925113529073690),(490,1950076232918024206),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1860004240370647054),(501,614090802119094960405025652766),(502,2620635682577669083426277507141292302430101518),(506,8043645209524696244251),(507,34759975013187610776698911),(515,136355147202680),(516,8634112154476527411223),(518,2398324455051618361358),(519,47524647472957889377966116950988480543),(524,112131079872064285260906527),(533,9187564042676491477199),(534,26297162157928485549760526),(536,299607786041985620508739362830),(540,594281042256097556076757401712),(541,72543186917134474973069424),(548,1035933474257379361),(552,36573585126059736060846112),(553,114852565094406981989965883),(556,2535588437305548024408092587778074),(557,12470404365078758055954),(558,12470512453668838203410),(559,120410953375858),(561,1098996516981465202),(562,120410684416114),(563,995413179554685074),(564,1121528813870399654),(565,37222805907832086584262199461485469718),(566,138554573144188),(569,3579082724898160951313),(570,130306826494066),(572,188030649032774),(577,34155733486830477442940945),(578,115460667252850),(579,8486511193485508591649),(580,37783174906860529969782809),(594,1080987620258463858),(595,86441553675610017862246425),(596,63774047033422727061168142),(600,131956831862838),(601,986406529921532018),(603,26297162157928485549760538),(605,37782510941178460310331418),(610,542278794823679445675146977338),(611,8670960626971927199878),(623,123615579794298910191771654),(624,990912328974418034),(628,5030577378574623272927198748041247),(629,128656686366774),(633,1139547061341618291),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(638,1666451723256750181),(639,1013424279260496014),(643,8043645194137707954209),(645,132506923581647),(646,16108044518),(647,1085491219952558233),(648,16174686381),(649,8486430117694817927195),(650,1008911880251703329),(651,309504657079788835163043348512),(654,8486511185786645037089),(657,1080969474289303585),(658,113647624244424871515144248),(659,309520072249192106574746091552),(664,9150449851753615007760),(665,9150404801458388541468),(666,940939013525403961419945697309),(667,1139539913844940914),(669,139103993192618),(670,126035128862779262621941786),(672,1032495794575179479080858001434),(673,4868253730072366973605221719531568),(677,136355146301553),(678,127008761372807),(682,1058470171138973869),(684,15772434602),(690,9187564045425672847533),(693,129206173671594),(696,103670001262959565684015136),(697,710615365687965782955581202463),(704,1819515829223211086),(708,4868318102953192130084776423186457),(710,100067437764751),(721,139103993192491),(722,517286689366230118061172669833153459150879),(723,128657893761120),(727,8671010166567827824754),(728,1013415479879073825),(729,9335137998011993661554),(732,132506990272657),(733,134154512908402),(734,37783396492972694656450592),(735,124258908258418),(738,132506923434160),(739,41209840788751249626629652695998480398),(740,1035951624051933391),(742,13724918087124272185396),(743,14905527722240192970804),(744,131951999467550),(745,139104933027954),(746,136905640812658),(747,139104664068210),(750,138554908246131),(751,2765610943144750842626422201123450450489303072),(757,100061396852759),(758,37782326473739374294351901),(761,9150670557277851410639),(762,26296202859679909463449626),(763,69823804556040742889775126),(764,8117553798961654112403),(766,25234964581),(768,2535585955985303143781221217329166),(769,113260301795358),(770,299616248522718419313334919194),(776,126456051654710),(778,114363102060679),(779,103371201177208933120139334),(780,6369300612286909530330409959120922),(781,14315123789751604543522),(785,15089887040847405711394),(786,8301872549982680375319),(787,3514655),(788,3547451),(789,37782916774058281973399612),(791,1121528813870096557),(792,3481873),(793,1008911880251637793),(798,3449113),(800,3547417),(801,76473561092630749182853276),(802,132506251952285),(804,131955221282874),(805,124528251687765580307496985),(809,1013430876330262673),(810,3547423),(811,277328793864097631546246447120),(814,16108044494),(817,3186983),(819,563003284097794077),(824,1121528813870391469),(827,9150449853955188408377),(828,3383607),(830,3449143),(832,3547447),(834,3416379),(845,3547457),(847,8523382168583599734931),(848,1058472919582457970),(853,9298167939323516395550),(854,1540278906014588953),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(866,3514711),(871,37783211921946417352228890),(873,132506923581659),(878,3514721),(879,1053968766440915078),(882,1080944184179867760),(887,1139543211574141042),(888,1116972981198831736),(890,1116998272919207993),(891,1085497266528444587),(893,1121528813869981841),(894,436892596644823057),(895,1013430323420307610),(898,15772295338),(899,86748065148960638278828054),(900,3416435),(901,3449203),(904,14020088505352482938909),(905,37781108803955435071840278),(907,1450155),(909,139104932561010),(911,129207784677578),(914,1139531664017686696),(917,8892344067255361077393),(918,11806208973589243494429),(922,1121528814205984976),(923,94905288935630121780789279),(927,2535600816705977789725482202652727),(933,711652309847171095),(940,1139543211977072800),(945,1017933926738837618),(946,126457662865432),(951,128656686120984),(957,1121528814138736847),(961,131951596527640),(963,131955221004312),(969,7600878292668978028559),(972,9150512881256066441231),(981,1012672734756945604285275889698),(986,792356587177400500631468638240),(997,11806479223652350337056),(998,10551893412126692425745),(1000,1139543210836074669),(1002,837749804301860922),(1004,864771402066083904),(1008,8080601732130087682126),(1009,98967590625448),(1014,1008886590141939808),(1018,1139547061341700303),(1020,837756402579759239),(1021,936862535235526801),(1022,138554170261628),(1024,1139547061341700304),(1026,1134987379708313724),(1029,864778000343236641),(1032,206723823378488),(1035,129206509232273),(1036,8634004066987234681004),(1037,29319661228462737220427798),(1039,11806461178467179749408),(1040,120960977551507),(1046,1540340481685938263),(1053,7600923336368410181665),(1075,131957100052504),(1089,1085491219147604110),(1092,8855491081260635725879),(1099,130306826485875),(1102,8043744286519219970071),(1104,7505115550092362133623752429551632),(1105,623992510224929416717212721184),(1110,138554572243023),(1116,1139547610090717298),(1119,1139547611097522401),(1123,32040223802813787805122570),(1129,8043645194136902647841),(1132,15705358542),(1138,19647221500728248306376718),(1144,1139539913442287831),(1145,777502511240898437642916806682),(1147,1058470171944599667),(1148,136355549659256),(1149,16108011726),(1150,126453434687504),(1151,113813010628689),(1152,16108011694),(1153,3383583),(1155,2398346975798534291481),(1156,11437373169657520209951),(1157,13873000950870357991480),(1158,10551947470165694996502),(1159,1540340479806816278),(1160,113813010653326),(1161,113813010899089),(1164,3449209),(1166,5111707018196975146580953457221654),(1169,3210102781589172961294),(1171,990912325082046578),(1172,4464634536726169583648),(1174,8486484160886587252763),(1175,2892063),(1177,3383611),(1180,1139544860908757149),(1184,127008023109774),(1185,1819510327235371014),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855301932278463569979),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1058466322848104590),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,792357794553666578273781809182),(1202,129207717552282),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,4464621025926280831008),(1211,19647258394216945615552526),(1213,309512515282083774287235506190),(1216,188574365188152),(1217,2892097),(1218,1445708812874547232),(1220,5131994359914374330721875517505558),(1222,3383643),(1225,2580767),(1227,8265136760946588352608),(1229,1040449725382910154),(1231,139103322103968),(1232,120960977592474),(1233,139102919450778),(1234,9335065931070697062478),(1235,36574286156372784414244886),(1236,176479737380920),(1237,2629943),(1238,626446022704158281875865084041),(1240,16926990787607296603275286),(1241,3449175),(1242,15200680102428179562528),(1243,3210048751038095417370),(1244,3383639),(1246,2547999),(1248,139102919475354),(1249,3416445),(1250,131955221053470),(1251,113262583488576),(1252,131955221332032),(1253,3579082717203525926944),(1254,792352958149339777467081490464),(1255,1139547610090455154),(1258,3416411),(1262,1085494517078286505),(1263,128658297323616),(1264,11843075425293813653526),(1265,131954281111616),(1266,19647258443765338347929626),(1267,98416425255046),(1268,120410550648986),(1269,131957100101662),(1270,126457662914590),(1271,128656686170142),(1272,26296534919090934823247901),(1273,8486340029205837258813),(1274,7084369466306188484638),(1277,130306021081230),(1278,8486470663288824971398),(1283,131957100380224),(1284,16108044462),(1285,132506722107595),(1288,1040445877024571527),(1289,284755830743754298146871984154),(1290,3383667),(1291,3039553),(1292,1445719259778662450),(1293,309512515282083774287235506198),(1294,15906595026),(1295,3039543),(1296,968387732895285383),(1297,9150512907648506642489),(1302,9298275992726473170974),(1304,7505328435577908255056601729613842),(1305,1139547610761887925),(1308,136905372786864),(1309,1040455773166624934),(1310,74960116241692341310070841),(1311,19647221536763092773609498),(1312,1040451924875935951),(1314,10551803340134145040398),(1315,129207784136843),(1316,1058466322848465038),(1317,106394327572154627270377504),(1318,129207784562827),(1319,9297870661063897899023),(1320,1666466560019808306),(1321,309519467786282299260091490318),(1323,8043600154838469697559),(1325,139102919475402),(1327,139104060407989),(1328,11585073225236054728730),(1329,1139547611097432178),(1333,1058466323049865370),(1335,111829881506892948957519927),(1339,7600896314770914394139),(1341,113260167569436),(1342,767549120744280908782603853851),(1343,29319661214943689786515478),(1344,12885426206),(1345,14698561690),(1348,1058470171944542378),(1349,9298212975316300472413),(1350,544759813427198308464242081834),(1351,1085491219147604166),(1353,1585329197751205905),(1354,139104597450972),(1355,139103993290906),(1357,111829918476942290041921591),(1358,129204025663563),(1359,157786428899360),(1360,1139531116342124698),(1361,8154158991850325925910),(1363,11437499272096421175334),(1365,309504657042854804172140847118),(1368,139104597278893),(1369,16926990841650492131688462),(1370,7600761199081552486428),(1371,4464634519132641361952),(1372,132506923524266),(1373,1121528813870252208),(1377,16175136989),(1378,8855274911783164182555),(1379,3579028655864109285390),(1382,131956831895610),(1383,1040449725517127830),(1386,139103993348315),(1387,139103993348303),(1388,10551974491763392094230),(1389,16926990841650492131721238),(1390,3579028655864109285398),(1391,1585320400450560032),(1392,1139531116610969715),(1394,113262180835386),(1396,26296202859679909463449614),(1397,1121523315976298665),(1399,129206576603334),(1401,837768498281513018),(1402,128658297012282),(1403,1139547610761887858),(1404,810742502202261534),(1405,864790096045736000),(1406,113813010128967),(1408,1121528813870309583),(1409,9298276035065322029170),(1410,1085491219147604103),(1411,16175136944),(1412,1058473471284396146),(1414,8043708259925788049435),(1415,9335169526511208620205),(1416,139103993348269),(1417,1139547061006073971),(1418,10551929453568162258970),(1421,990912328907702387),(1422,1058469622188785779),(1424,9335137998015349252265),(1425,1044962122311319758),(1426,1040455772629491847),(1429,29319845686869884500394006),(1430,1058472370632261839),(1431,1058472371370508495),(1432,120410080518298),(1434,1040445326933483655),(1436,129207382008018),(1438,139103993290962),(1439,9187537018878160076914),(1440,1139547610761625714),(1442,106390084321065885076029457),(1445,3514715),(1447,9335137998015349260457),(1448,1139543212648267957),(1451,33853944816827836330737698),(1452,139104597410017),(1454,11584848044704326213661),(1455,1035948325181456591),(1456,9335169526511544615120),(1464,9187564043226247192749),(1467,1116991675178483832),(1468,123158188392481),(1470,15100780689),(1471,1121528813870358736),(1472,132506722107533),(1474,72846488431799445993488416),(1475,1693422187489157176),(1476,8855419042361449373723),(1482,1288108110657085466),(1483,1139547610493157490),(1484,120410952908914),(1485,1139547607540146290),(1487,9150449851754554531870),(1489,124806650757288),(1490,10552235715936553009183),(1492,8265123232005697019962),(1493,9187537021625127215218),(1494,1058469622188793970),(1496,990912328974811250),(1500,136905372786909),(1503,1139531664151781490),(1504,1544798451580813362),(1505,1558357077675171922),(1508,1139539913106604205),(1509,136904903041230),(1510,1058466873409249419),(1513,1040418382992457758),(1515,139103993299132),(1516,11806479192865622130720),(1517,11437499272096421175318),(1518,11806479192865622065184),(1521,1053941280395296874),(1522,9298275991627162722397),(1523,1139543211641249949),(1524,1139539913106366621),(1528,1058466873409716339),(1529,9150666030035837517881),(1531,1139539913039593587),(1532,11437373169657520111647),(1533,11806208974138932191257),(1534,94911671576630870917136428),(1535,131956428595296),(1536,131957100642400),(1537,96718677800160054364004384),(1538,8486213926217247629345),(1539,34759827362673827502284822),(1541,9298086840441269624910),(1545,1324114368828596230),(1548,9298140900131283918875),(1550,9150666051479267893455),(1552,193528878342176),(1553,1058466873409659027),(1556,1058470170803470504),(1558,131956832206944),(1560,8892389113150192607367),(1561,1121530463808970936),(1570,138554170458236),(1571,126458871267424),(1572,138553901826172),(1573,1035907084434268175),(1574,128658296766492),(1575,128658297274458),(1577,1441255788969918496),(1578,215419400557778545337688121373),(1580,940931148534666677368243314720),(1581,1878069771875745852),(1582,132505044336838),(1583,981871590654828571),(1584,1585329197751197713),(1585,136355549855864),(1586,129202415288454),(1588,183),(1589,1080990364205138054),(1590,1058470171944542355),(1591,128658297061440),(1592,37783396492990289057120288),(1593,126457663143994),(1595,9298023790046486437952),(1596,2312442299146564760276648040136722),(1597,159),(1599,131956429406304),(1600,123708950945945),(1601,1058466322848465050),(1602,139104597401825),(1603,120960977617035),(1604,8356976741354039034996823241007136),(1605,287236849089221411937397956634),(1606,6490985159134950370192605347315744),(1607,136354878570616),(1611,76473450358084070613123104),(1612,284753715308100463677694885914),(1613,139104395944109),(1614,9187564043226314358990),(1617,309519768837001462063827255318),(1618,131956831944768),(1619,138553901154417),(1622,8634085138376321482785),(1625,7600923336367873310753),(1626,284752505349182113926925770781),(1627,128656686448704),(1628,128657491869786),(1629,16175046832),(1630,126457663193152),(1631,8265123235304366096417),(1632,126458468614234),(1634,193),(1636,131956026753114),(1637,138554573111420),(1638,284752505349182113926925770778),(1639,1008911880251736097),(1640,128657894522976),(1644,12886179873),(1645,12765664862997775466522),(1647,1121528814138876129),(1649,114363102478495),(1651,13892837519),(1652,1558366973212639306),(1653,13892706443),(1659,1540278906819698713),(1663,62870636662092568835793031),(1664,1585335794821455904),(1666,139103321661585),(1667,2312442301262406305528384630046738),(1668,132506251927705),(1670,12802558351145194414111),(1672,1040449725315539089),(1673,129207314391194),(1675,6368939089060312379133258705018920),(1678,1040453024387555530),(1682,113809252540446),(1686,7932964726946336424000),(1687,1400975),(1688,131954280882240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c33b83131095 0x254c1e5890c81e3 0x186c136870f0caa 0x414134415d855e) (w 0xd040ae83050bea 0x141414381d10686 0xee2082c2af0272 0x205c3ad415d87ee)) (q (w 0x62c47385f1020a 0x15d446a87ff107a 0x31a407680f10046 0xc2401c41678016) (w 0x84e189874e83cf 0xee407e8c611061 0x240c36e890d1282 0x9a4348869900de))) (q (q (w 0x79c1098287072a 0x20c2109c0f10272 0xee41fb824b8626 0x84c04581e71282) (w 0x3b401180f102ce 0x20ba0b3cc690016 0x22ec45b88af12de 0x59e634800302ce)) (q (w 0x1ffc46a85750209 0x2b6a109c83d10ae 0x341437a82518542 0xabc2f882130eb6) (w 0x215c41e818b0272 0xee422a803e8317 0x36c34889b9027a 0x194a109c287072a)))) (q (q (q (w 0xc9c09484b5037e 0xee422a80fd096e 0x108c4a083d7075e 0x1d0c221808b03f6) (w 0x209433b80230426 0x31a40b380ed0006 0x79c0c542138016 0x123415782508317)) (q (w 0x333401c42518072 0x4e40c582510772 0x31a400580ed0426 0x22745ed40ed82ce) (w 0x5b4348813d0cf2 0x20bc45b8287072a 0x6fc4d288bc8317 0xee444e84e91946))) (q (q (w 0x62c3a6808b1282 0x22ec41783090046 0x31a40b380ed1092 0x2e001800b0816) (w 0x2c00181710a45 0x5c42bc83d881db 0x234a0b3c0ed0016 0x226a0c5c50716fa)) (q (w 0x32cc68281a308b2 0x2b9409c85791076 0x3324006826702e2 0x3b40b38c690072) (w 0x1092076c00b0006 0xf5c362808b121e 0x2f6c251867f0046 0xe435f80fd1a1a))))) (q (q (q (q (w 0x18cc152845518d2 0x99c0b88061197e 0x3b4005800d033a 0x1d0c0e2876682cf) (w 0x94664081aa8427 0x267c5ed8a1f1141 0x341338189001e 0x25a007c039055e)) (q (w 0x8c00784430116 0xe407e82130272 0x99c0b8845518d2 0x2c00681950332) (w 0x59c0c5816701da 0x2502005c1710016 0x109c577400f8142 0xfdc1dc83bb001e))) (q (q (w 0x31a4413857510d2 0x21041fa886110c6 0x4f40ae40a1938e 0xdcc413857510d2) (w 0x210443089c70142 0x3b600583728143 0x1baa0aec9130c65 0x1a040f689090606)) (q (w 0x15d4387834b048a 0x21c42e183b71916 0x8c1eb815d133e 0xe41578d0d19b6) (w 0x11544e3840b01da 0x2840c4800d04ce 0xfd4420886f10d6 0x2c3eb886510c2)))) (q (q (q (w 0x2e001850502e2 0x1974050c1f504e5 0x2314634883917e6 0xc47688b710a6) (w 0x3f431240ed8016 0xc25280ec82bb 0x59e2bc80ed8016 0x59c44c806b1119)) (q (w 0xc25280ed18d2 0x3c442940ed8016 0x2c02f8c690006 0x20e45f980a082cf) (w 0x31a400188ed118a 0x2860b3800b00be 0x205c4648a930eb5 0x243448186d700be))) (q (q (w 0x31a441e81f50046 0x2c07680a102ce 0x10dc04585308317 0x4e44868add0e0e) (w 0x79e63481e68333 0x246429242138316 0x7bc32782a91612 0x7d44d889490bea)) (q (w 0xee409c84f50496 0x2840c58c1d0426 0xc02f84f502ce 0x28663480ed0016) (w 0x59e050800301b5 0x255c07580930871 0x231447683bb04e6 0xee20c5c0231072)))))) (q (q (q (q (q (w 0x23145f9818b03d2 0x31a4076800b0006 0x5aa0c5c1670272 0xc4c2d341e98612) (w 0xc0c5854b03d2 0x10ea0c5c0a118d2 0x320424b42138126 0x25041dc815f129a)) (q (w 0xc00480230426 0x4e463480ed0016 0xaca125c18b02ce 0x9a401185751a22) (w 0x4e44a081e900de 0x1ec159839484b7 0xdd4474833f0d22 0x15d450d82591206))) (q (q (w 0x5ac07e894913e2 0x152c12d83b903d2 0x59c09c818b0496 0x31a407680030142) (w 0x17c4b788ae80f7 0x20bc0b688bb116e 0x2c0018c6900f6 0x28600189c900f7)) (q (w 0x9ca076c07b06e5 0x30741dc80230332 0x17c27a81f510c6 0x21bc42088610016) (w 0x209c050800310d6 0x21a2050c07b01da 0x21ac05080ed8aea 0xf6203dc00300f6)))) (q (q (q (w 0xc0b8805f0122 0x67432e807b0016 0x8a050c00300f6 0x62e3198167902e) (w 0x2e005817100be 0x32b20ccc07b0142 0x6740b888c50aea 0x92e0b8825083d3)) (q (w 0x92c04581c50441 0x7a40b8801f0312 0xc03d80a10332 0xc4e4408b8046) (w 0x2c03d40a18116 0x22c43580ed0142 0xb0417a40038006 0x1cf43a8817515be))) (q (q (w 0x1d448186dd09ca 0x1a4434c841300f2 0x2e1a38bdd12ee 0x139203ac1ed0189) (w 0x2bcc36e8b51096a 0xea45908c9b0d32 0x21642e1892880f7 0x2114217867710ae)) (q (w 0x1ec011408b9096 0x212c3a1842f0116 0xc4228857104a 0x26141d4407b98d2) (w 0x12d42698789156a 0x158419f83450c1a 0x28607c80948117 0x192062c3190005))))) (q (q (q (q (w 0xcb4051862d048e 0x4d449986310196 0x171c4bb86910d2e 0x10bc472834717ba) (w 0x1d6c3cc88f5055e 0x1960b887ff107a 0x20fc3ae83090361 0x31c37480748147)) (q (w 0x89c0ad81db0d72 0x130428082d101a2 0xf742fd8adf026a 0x28544e186dd02ee) (w 0x1a4434986991206 0x28c1a385c317ba 0x8540b9800a80eb 0x19403a8793149e))) (q (q (w 0x4c4050400b82e2 0x1604499804d00cb 0xabc10a8ca3068e 0x20ac511889b0d22) (w 0x2c3ef88990292 0x2e001849b0a0a 0x189c026c0cb06e1 0xb7c180868b0c36)) (q (w 0x1a203ac28304fe 0x328c4b580a181f2 0x171c09a813100ea 0x1e6447a82af04fe) (w 0x23543ff883d0eb6 0x287c12b40a382e2 0x1bf2063c6650592 0x3e40638095026a)))) (q (q (q (w 0x9fc1418ab301ea 0x235c3ae82af0612 0x346282883f1006 0x214076c309006d) (w 0x2c05180d1068e 0x31a403d80c50b06 0x5cc65140858a72 0x1e4c5278309042a)) (q (w 0x2c0518171010a 0x31a403d80c50b06 0x4d403240858a72 0x226c10a8ca30b02) (w 0x2143ef882b1446 0x14e4282800b0146 0x31403d8c690b06 0x232c35f85bc8017))) (q (q (w 0x31400580659192 0x2bca005cc6900f6 0x133c5a8817f169e 0x26a41ca407b9936) (w 0x33fa042c8570b86 0x2a0c23087d50896 0xd540dc813f0082 0x21643e9849b005e)) (q (w 0xbd42724041824a 0x1dc20980bb0147 0x2b7c3b3804102ee 0x1b6c07a80f901de) (w 0x179448c89a70c9e 0x8c32b8211040e 0x1f4c426809b0b06 0x21641a9834f04fa))))))) (q (q (q (q (q (q (w 0x170c04282a7006e 0x19dc425807b10b2 0xc4228857104a 0x106a020c00b18d2) (w 0xb6403c8429076a 0x16b40f686e9012a 0x12b4257844f07ae 0x272c03dc539096a)) (q (w 0x4d409886b1142a 0x2f740e88691024a 0x17fa042c347055e 0x1c2c394824f00f6) (w 0x1a1c49986570d66 0x83416f83010d12 0x4941a382af0a72 0x28203dc131026a))) (q (q (w 0x1ec4b58ca30486 0xabc29c81350262 0x7b4518407b810a 0x139437586bd0982) (w 0x1e420980f50176 0x5dc0ba8b1500ee 0x1a1c31386dd0e16 0x126c03d86190d16)) (q (w 0x23d43ff88d50a72 0x1ee44c883d055e 0x1e420982c10145 0x9a40b288f280f3) (w 0x7bc3d28d13024a 0x19e4499895f16ba 0xc2415783950d22 0x1c6456f82748143)))) (q (q (q (w 0x2a9c33f86790dba 0xd0c1a08657040e 0xc2404d85830a0a 0x31a051c8d71006) (w 0x741038243012a 0x24cc4af8bdb065a 0x28c40f86910cf2 0x14e428281350262)) (q (w 0x235c4018309055e 0x23cc03b80688147 0x19ec313868502ee 0x195c1038aa70cfe) (w 0xd0c1a080f501f2 0x28405183d315b6 0x160c29c880311ae 0xabc01182970136))) (q (q (w 0xe418485bd0612 0x26c020831900f6 0xc2c18c690016 0x16f444d40698a0a) (w 0x141403d80691446 0x10418c809b0b06 0x1940018c690016 0xc63480410632)) (q (w 0x214c63480f08017 0x204428d40418016 0x7f448483b90782 0x1b9401186791232) (w 0x134c5e686910d2a 0x3640b88543072a 0x1a04609895e80cb 0x19940f685ad0e1e))))) (q (q (q (q (w 0x5416080950dd6 0x134c5e6844f0dca 0x4d40988ac51542 0x1fdc29c8171024a) (w 0x134c5eb401581b2 0x541e9833f129a 0x8e441c8bf300ca 0x15e428281a70006)) (q (w 0x1a6020800b18d2 0x2264011837f00d5 0x1a60058069112a 0x69c5f985bd11dd) (w 0x1040058c690af2 0x161462d406b80d2 0xdfc0a4821d0d26 0x68c44d83470046))) (q (q (w 0x2c034806b112a 0x2e0058c7f0082 0x2c020c2db0005 0xee42f58a7e80d3) (w 0x13d40018c690786 0x1a4048406b8016 0x25bc415406980d6 0x2234020889518d2)) (q (w 0x2e00580691132 0x1c037842706b1 0x134421e80b8800f 0xee407e82770f46) (w 0x20f44648109055e 0x2c0018c6910ae 0x40c3278ba48083 0x4241dc80fd047a)))) (q (q (q (w 0x2e2034c3ef104a 0x17d2035c43d099e 0x2cc41578309024a 0x1de1a3802f107e) (w 0x1dc6388451107d 0x131c25a84cf00ef 0xfbc08483b9166a 0x131c00384ae80f7)) (q (w 0xee403b84b50172 0x1a403d810900d6 0x2c00183ef18d2 0x3f465140078082) (w 0xee4034c8cb0083 0x20c435f810900d6 0xc00580071096 0x13443d1400798d2))) (q (q (w 0x34741dc80fd04ee 0xabc0118b35098e 0xfbc42b883d1192 0x1ee07e823c80ef) (w 0x20e407f84cf107d 0xee427186db00f6 0x26e1f784b51a3a 0x131c050cb350045)) (q (w 0x26e1f7809b0147 0x315465189970f2d 0x131c68e83b901fa 0x1afc1578023166a) (w 0x1dc04d884b1062 0x2c1f78c69000e 0x16bc0ea40078006 0x13d43508117164a)))))) (q (q (q (q (q (w 0x2c1f7805b000e 0x13443c640078006 0x133c43882fd0017 0x1de4208827055e) (w 0x2ae204dc5611625 0x21c42e18a8d0452 0x21bc00180770136 0xdcc4208827055e)) (q (w 0xc1f4800710c6 0x2174698800305b6 0x4940074077800e 0xeec4cd8c83084e) (w 0x2bf44db400f87de 0x3f4081812515ba 0x31a4413800f0772 0x1dc1f7800710c6))) (q (q (w 0x1bdc55c40078006 0x3e1c284470ac6 0xc003817118d2 0x14cc02087a480ef) (w 0x1dc324409b8f12 0x31e65188ac8177 0x1c01c8309029e 0xd6c2c285fa81a3)) (q (w 0x226c34983471386 0x225441581490346 0x1c05d88f101a2 0x31a403b88f90006) (w 0x15e400a80648177 0xe418482af0bea 0x23e405d83b90c92 0xc63480770a0a)))) (q (q (q (w 0x6fc1438748802b 0x49434886ff072a 0x2f6c2fa87910cf2 0x288c07e82af196a) (w 0x192400a88951056 0x31a403b80bb0772 0x31a00ac003000e 0x19601c80fd0612)) (q (w 0x20ac51180411135 0xee4324801500ca 0x31a403b88f90176 0x1c7c2338b02802b) (w 0x2b140af404189ea 0x1960b8802f0af2 0x1a440a889b9121d 0x15e4011812303fa))) (q (q (w 0x1040328bcd18ca 0x14dc581844f08ca 0xf0c1dc85eb05b6 0xc00a8c6909ea) (w 0x2fe414584808083 0x52434886791372 0x113c020882b1446 0xee42f585371606)) (q (w 0x5427a8c690786 0x132405140158006 0x1c00a804187de 0x3c69840158006) (w 0x540b88003000e 0x3e00a885d06e6 0x132441080a10fb1 0x5400783ef00b6))))) (q (q (q (q (w 0x202003c003000e 0x3e25a828d08a6 0x2d445f38b21063d 0x545c38080802b) (w 0x8c4e18719001e 0x15e433d8679118a 0xe435f82af1212 0x18413383d918d2)) (q (w 0x6740068ccf0342 0x2c6a007c00702e2 0xc00783ef09a2 0x5c40038ccf001a) (w 0xf6416d8090801f 0x1c0ce81710006 0x13442634015801e 0x541f78117166a))) (q (q (w 0x5c4667800f09ea 0x64a007c0070006 0x560c4817105e2 0x262032c4cd0105) (w 0x20ea03bccb30af2 0x65403b80650f06 0x5c406e84cd002a 0x1960078003000e)) (q (w 0x19403bc3ef0145 0x3c0b880dd099a 0x992007c003000e 0x3c0b8880b001a) (w 0x982032c003000e 0x2062698b0308ca 0xc040892704c1 0x1c43181711016)))) (q (q (q (w 0x2442040c065001e 0x194014808107de 0x1c00780030c66 0x544e4402982e2) (w 0x5c4007880b099a 0x1dc0148003000e 0xa40b8880b099a 0x1e0078003000e)) (q (w 0x3e656857d07b1 0xc2418c85bd0ff9 0xa8c0448c6909d6 0xa600380030cba) (w 0x1960038171001e 0x32da03bc44f007d 0x1fa032c00700ca 0x23d2040c0390612))) (q (q (w 0x4044e086f51946 0x1a7c230818501d6 0x16c51d819f03a6 0x250c0a54083907a) (w 0x4d433c80e3012a 0xabc1c981d10d22 0x9fc018875a8123 0x1b5c05984e28147)) (q (w 0xdc432789031366 0x28c311861b0cae 0x3f43ff88d50b06 0x20f4180830511ea) (w 0x74409880908147 0x20f43ff83050146 0x23d465188f5068e 0x20c1dc80fd0632)))))))) (q (q (q (q (q (q (q (w 0x215c464883d0046 0x19463484fb0a0a 0x2ca041c003000e 0xee407e8bf90f56) (w 0x1a0436e83951482 0x1c8421385710d36 0x179c49481830e46 0xc6442c85c3006e)) (q (w 0x1f4c42588250cee 0xc0328c69109a 0x6452240a38106 0x240c0f0809515b2) (w 0x2794348822b045a 0x20a05dc1270726 0x3f409040c783ce 0x139a068c8c3106e))) (q (q (w 0x2ba436d806f0156 0x20fc15780fd00f6 0x1a441840ab8b7a 0xee406280c70156) (w 0x13ec04180a30102 0x1a6003806518d2 0x206473857511d9 0x3442ba80d70dc9)) (q (w 0xee459280810612 0x5ac60e80db1412 0x1c27d8c6900d2 0x1a6001806500b6) (w 0x5c4319835d00c9 0x32b40ce8bff00d2 0x1a6003817100d2 0x1bd2041c4271481)))) (q (q (q (w 0x16c03f869f1a5a 0xd4203fc82710de 0x298427183490606 0x240c1e486850dae) (w 0x2b644db8add0c9a 0x28e07e8127196a 0x12ac1d7806f0951 0x10f42688c5d0842)) (q (w 0x28c3c6814507c6 0x209c3eb886510de 0x2c943ec807f0772 0x16c27d83730046) (w 0x1c420800300ca 0x18ca051c06910c6 0x1940b880a306ba 0x1c034886913c6))) (q (q (w 0x1a600382a280cb 0x20e093808315b9 0x134c1c289dd0191 0x2ae21386148147) (w 0x1384378812515ba 0x20c3d184d1124e 0x215c22f8acf01d6 0x248a041c00300b6)) (q (w 0x78403986bb08ba 0x2ec2618657069a 0x2a7c182822b045a 0x27c41c082ad0556) (w 0x49c1a2827715b2 0xefc4ee40bb81fa 0x24c21e8a10818f 0x134449386f10193))))) (q (q (q (q (w 0xee405d87a30046 0x235424d85830106 0x1c47388570ffe 0x204001805b107a) (w 0x6844648c6900d2 0x1a6032800702e2 0x321c0eb81d90ec5 0x20e22f84d3124e)) (q (w 0x28a068c0070111 0x20e1e180830782 0x11d45c283f914b5 0x28e01c830908be) (w 0x1e416080f902f1 0x3e407a84de80f3 0xd9c03c825902ee 0x15f456f88cf0fe6))) (q (q (w 0x1a4448183470612 0x1e660186990dba 0x302c388853f147d 0x3760b8879114ee) (w 0x962071c4d109c1 0x38c09287e103fe 0x270c03c889301ba 0x1ff41a38c030d26)) (q (w 0xe422f83090146 0x1e44269806680f3 0x3f437789f114fe 0x1e41dc84eb0612) (w 0x1c0328c6901a2 0x1ff2033c0690006 0x1e41dc80670bbe 0x1c001817101a2)))) (q (q (q (w 0x8c634806900ca 0x1c32e800719a2 0x3e0038171001e 0x182c2b785d71479) (w 0x308406f40678c1a 0x175c1d985bb0dc2 0x2b3c5d1823f01d6 0x117c4ee83090dde)) (q (w 0x16c1e183bb0072 0x277439285ba80f3 0xebc22784b50b82 0x11fc23e84e30bce) (w 0xecc36386e10e46 0x19dc37780fd047e 0xc1c28007104a 0x175c54a40a382e2))) (q (q (w 0x6cc03387d1147a 0x17f40674067899e 0xfc23f84e709c6 0xecc36386e10e46) (w 0x1bbc07e89f1047e 0xee405180390612 0x126c2f8838500f2 0xc02d8171000e)) (q (w 0x2b7405581d880f3 0x28e0758125030a 0xf0c22f8acf1732 0x46427140ab80b6) (w 0x1c1c58a40cf81fa 0x1f542568093024a 0x1e2c01f8927089e 0x16c42c86670ae2)))))) (q (q (q (q (q (w 0x34625a80fd0612 0xd1c04989271009 0x2c5412c8707005e 0x201206ec0fd00b6) (w 0x12b45ec84650192 0x34406e8125070e 0x12d407e830900b6 0x2ac1dc80cf0046)) (q (w 0x3c03c80390612 0xc032806918d2 0x1e5c07589e080f3 0x117c0418acf191a) (w 0x3c032800302e2 0x20e03c884b18d2 0x2efc3f680c7063d 0x27c43cb84d3124e))) (q (q (w 0x1bbc1c280830772 0x3c02d806502e2 0x1afc418884b0006 0x44a041cc6900f2) (w 0x2b3c2f380eb0b82 0x82c2f440c788be 0x4c404a866503e6 0x2c545fc801b026a)) (q (w 0x246406383b90862 0x1a4434a89030cf2 0x20c46583471806 0x212c3f588310d7e) (w 0x31a4007850500f2 0x1e6001806500d2 0x1e4041c00702d5 0x47423640c998d2)))) (q (q (q (w 0x84c50884270186 0x1fdc46880d70dca 0x12d450480db12de 0x32418480fd019e) (w 0x16c00380ab0772 0x1940348c69001e 0x1e460080790006 0xc440a4069800e)) (q (w 0x2ffc0ce81710c66 0x3c0348cad033a 0xdcc007c171000e 0x3c0038cb680d3) (w 0x218c03480ab00f3 0x2ae007800300ca 0x1c9457d85d70b75 0x4944db83af13ba))) (q (q (w 0x2842061c6ef095a 0x248c3ec843d00de 0x32602d844f08ca 0x30e41384cf0185) (w 0x1b8432a8ad90015 0x31da005c4b509c6 0x24c27187d9124e 0x2c5448187070dae)) (q (w 0x30c00584ad024a 0x2ac1dc80fd0192 0x194011857510d6 0x218c00388691082) (w 0x16c0078069104e 0xb4a005c00300f2 0x18cc01185750062 0x21a443180790016))))) (q (q (q (q (w 0x2e0038171001e 0x2dda007c4cb02c1 0x297c3068b850fa2 0x111c0d9856d00ce) (w 0xfc1dc40318996 0x1a44227845f1372 0xc245c28c03143a 0xa8c04484eb0ffa)) (q (w 0x1c1c28031088e 0xc0148c690016 0x32dc003865d02e2 0x31406d4029800e) (w 0xacc3da4031800e 0x19e42ba81bf0d22 0x32d45ed814306ea 0x2045048309164a))) (q (q (w 0xee4018803901fa 0x13ec00780c5183a 0x31a4001802900b6 0xcd2007c00b000e) (w 0x2ec2018c05b07c6 0x320424b803f87c6 0x5c4265800f0062 0x3e00180290016)) (q (w 0x193c3b38641016d 0x1ec07e8d090e46 0xee401783550bce 0x216452080370b86) (w 0x126c3e988570cee 0xc00780390882 0xde634800b0052 0xa8417b89ab0721)))) (q (q (q (w 0x49c4db40658dea 0xee420f809b075e 0xbc032848d07c6 0xe401b82af0882) (w 0x2c0148003001e 0x192c3bf406598d2 0xbdc651867911ea 0x19468486f50542)) (q (w 0x110401c8037055e 0x31a400780290016 0xdc6348082806f 0x1c01b80da80cb) (w 0x2fcc184854a80cf 0x1a4651846c80d3 0xee403280fd00ce 0x31a427d8037183a))) (q (q (w 0xde003800f0052 0xc401f81bd092d 0xc622084c909de 0x31a4014803702d6) (w 0x5c400180070016 0xfe264803e80cb 0x96406d812706e9 0x1dc2564067805e)) (q (w 0x1a4412c89b9024a 0x2042368c03068e 0x1a403384cd01b6 0x19401f83b901fa) (w 0x5c400780370062 0x31a400580070006 0x3144f1400f8052 0xde007800710d2))))))) (q (q (q (q (q (q (w 0x342437a85f7180d 0x1e344f180fd09f6 0x1fc1dc80fd0e26 0x21c40118b250fb2) (w 0x2c27d82af006e 0x2104001802900b6 0x209c003886910de 0x278a01bcc69001e)) (q (w 0x3c43480370062 0x1c00181710052 0x5432e400f8016 0x3c0b8801f099a) (w 0x5600380030016 0x62464086530355 0x7c26680150053 0xc005800f02e2))) (q (q (w 0xc27c80548007 0x1282005c00311b2 0x3e42481291752 0xc00ac4f90a15) (w 0xde0018406803f 0x1fd201fc107106d 0x268a005c00b0006 0x2b5c47d4065824a)) (q (w 0x2c001806989f2 0x1e6143848280ef 0x296c1d784790771 0x84c3728a491442) (w 0x1ee1f7805b01ae 0xc00580770a19 0x15fc07688348017 0x19e44af4077868e)))) (q (q (q (w 0x87434882af0a12 0x1dc0a488911056 0x323c2e1834718d2 0x2c0018c731892) (w 0x1fe126861a80ef 0x26344e185a50e6d 0xd1c34886931266 0x1a2c36e8d008103)) (q (w 0x7e00f80768107 0x90c3e58315118d 0x20409d88330092 0x180429382150d9e) (w 0xd1c2e181390972 0x2061bf883080ef 0x318c63480770215 0x16c63540778006))) (q (q (w 0x1dc47d8c6d04f6 0xc27c8acd1996 0x1de00f85390016 0xd1c011835b0101) (w 0x231446585c30a42 0x1dc42588c91182 0x1de0058003003e 0x2e001800b188a)) (q (w 0x2060018077080d 0x31a401f83090b79 0x1dc57a800b0102 0x1de1c5800b8006) (w 0x2060018c6311ea 0x26e3cd8d090ee9 0x20fa055c2a117b5 0x19e405580b786fe))))) (q (q (q (q (w 0xc5c6448d0910b2 0x11042c18d090efe 0x49c1e980b68157 0x8c055802f0f4a) (w 0xc03b88591892 0x143203bc00b0102 0xc03b8ccb00d2 0x5e266801680ef)) (q (w 0x17201bc01f006d 0xdc57a88d90882 0x1dc0058003003e 0x7e3fb8b568017) (w 0xc2401bc37f0961 0x2b342de890118c6 0xc03b800b18c6 0x32f400a8c6e8017))) (q (q (w 0x2c652800b0006 0x7c44af400b8006 0x1f3402b8844802b 0x240c1c285b90e86) (w 0x5c42b083a90d22 0xe94011405d904a 0x206038823680ef 0x2e2055c3c516c1)) (q (w 0x138c27384b5084e 0x2e63138176816f 0x30e68484410405 0x31622083971105) (w 0x3261858d0705ed 0x32c06080150c35 0x4dc09980c901f2 0x140c28085fa802b)))) (q (q (q (w 0x1d8c5d684f68183 0x326342832f0552 0x16cc031829115e5 0x4a2031c37f104a) (w 0x1740928063152e 0x215c0058b0f06fe 0xc0118af5159a 0x1f2c1a9801480bb)) (q (w 0x5634c867f0722 0x31cc57a85f30351 0x108a031c6dd159a 0x110403787670236) (w 0xee40d482851a12 0x189c36286dd00c6 0x21344248129002a 0x8c1bf88250fa6))) (q (q (w 0x215c5668c73109e 0x119404987d4802b 0x5402d8a6b12b2 0x8c57a8c73024a) (w 0x1a4405f83e0802b 0x1f4c017878b0722 0x1b5c680406390b2 0x1bc10d40d19206)) (q (w 0x34621e80d102ee 0x34606885f31095 0x71c58a89030185 0x15ec03180d10772) (w 0x19dc00a88250aee 0x2bd4427802306fe 0x216442b8acd18e6 0x18e001800b00ba)))))) (q (q (q (q (q (w 0x30e09d85c108c5 0xef40178159098a 0x16c42c83790672 0x24bc05b40d187de) (w 0x5c406883b9162a 0x35e21883b881a3 0x5c1d0806f005e 0x212c61884411106)) (q (w 0x18c42483ef01a2 0xdfc4128677002a 0x2bd4011805d10b2 0xc42b8acd18e6) (w 0x15c64740158016 0x288a02ecc63080e 0xcea031c3090c22 0x1b842e0869b18a6))) (q (q (w 0x2e1421384e71252 0x2364623856100c6 0x3460018c690fea 0x1a6c3e780810e81) (w 0x140c07e80f701f6 0x24a456e8ac70dc2 0x2065c2842709ce 0x34406ec4471001)) (q (w 0x15dc4f940d18006 0x168c19840e3929a 0x3b61c886911266 0x38c28684db17ad) (w 0x143447d80ed067e 0x17425883090272 0x34408580150006 0x346001805d18d2)))) (q (q (q (w 0x23842bb805711dd 0xc0688c49188a 0x38e092838681a3 0x2ac1dc85eb0102) (w 0x311c2dc808b0722 0x18c2b080dd0046 0x5402e88d918d2 0x20600580d10006)) (q (w 0x179c162844f0909 0x1c8c4938bbf1312 0x27c41d984b5189a 0xc241dc8409019e) (w 0x5c4634803f0786 0xf0c2e4408b89ee 0x8fc045837f13be 0x1ac27b8023161e))) (q (q (w 0x5402e808100b6 0x1ae00580d10006 0x26e403d896f006d 0x172461680b70dae) (w 0x23ec480850d0746 0x344001805d00d6 0x2a7c0bb40378016 0x13240fb88cb00de)) (q (w 0x2ec40928159096a 0x16c0b883790672 0x29f458a406b87de 0x31a441f8309103e) (w 0x1b8434d86550d02 0x10c441f407b816e 0x5c1bf806f005e 0x1ec4658c311106))))) (q (q (q (q (w 0x23bc011806b0772 0x3124622857707de 0x174068803711c2 0xbe00a800b0006) (w 0xdfc1d586930291 0xae40058023068e 0xe0c00a8cc10272 0xde01785f10006)) (q (w 0x26c684857f0f21 0x77c15a89070542 0x143348675045e 0x2f402480bf0022) (w 0x24cc39b8331039e 0x25ec50d86910032 0x311c1bf806317b2 0x14e46608139006e))) (q (q (w 0xc46c8c8f0046 0x5401783470016 0x6602b80118b06 0xde60183ab0d25) (w 0x313c4ef8c69007e 0x2c0018019080e 0x12600a802f068e 0xcc40608c7917b9)) (q (w 0x1a144e186910e6e 0xc541848311016a 0x25ec36f864d1206 0x1bc047809312a6) (w 0x101c62780c50272 0x2c00880490032 0x540178023068e 0xdc25840118006)))) (q (q (q (w 0x8c1a38c2d06fe 0x318c0858015005e 0x6600580030022 0x12c4184815d1435) (w 0x42c631801906fe 0x5400180230022 0x24c3784011805e 0x16c535895908ca)) (q (w 0x2a7c5ca81f68033 0x5c41bc8be502b2 0x2ca01bc12500b6 0x157412185ff0c46) (w 0x1a4436b855717ba 0xc0411489c31366 0x19343278903060a 0x3f458a82590702))) (q (q (w 0xdfc41e80370772 0xfbc0118019024a 0x1ffc2038c8f1192 0x661a385f111aa) (w 0x13842dd84b502a9 0x96417b81250552 0x60455b403788be 0x2e644fe87f909a2)) (q (w 0x117c01c803701d6 0x24cc33c834702e2 0x2f6434989c30d22 0x1260718258806f) (w 0x2f6401b83b90bd6 0xd1c623837f00c6 0x5401780110032 0x256202ec0030016))))))))) (q (q (q (q (q (q (q (q (w 0x12d4061406b80de 0xe45d881e50612 0xfbc02d8339077a 0x5d4092810280f7) (w 0x1409a83308103 0xad44ae86750486 0x345c04080f701f6 0x1a6c32a862917ba)) (q (w 0x20cc3e780b70dc2 0xc5418483110d7e 0x161f78539068e 0xa14040c12500d5) (w 0x1b7405b8831162a 0x2f6434886991206 0xdfc03d83b9000a 0x4400c834700ba))) (q (q (w 0xc0058015005e 0x102402440058046 0xf0c60183090772 0x13dc4ef8c69007e) (w 0xc0b88019000a 0x4400a802f068e 0x33dc3b640058016 0x6fc2568c4b089e)) (q (w 0x144c37f8d09099a 0x17ac12c8179024a 0x1a441dc89031372 0xdfc0318bd9006e) (w 0xd1c0018c8f0046 0x2c0088015005e 0xf1a00cc00502e2 0x11046188a8f0742)))) (q (q (q (w 0x44001801907de 0xfa00cc0050016 0x1b7c18782c301ae 0x8c02d806f0126) (w 0x13dc20388d9018a 0x2c00180050032 0x4400a802f068e 0x1a6436e80b6800b)) (q (w 0x30b41bf84b11806 0x1434480802f002a 0xc00288fb18c6 0x49406440198022) (w 0x20458a40378672 0x240c01b83b90862 0x12c460186910d26 0x1434631801906fe))) (q (q (w 0x4400288fb1202 0xc00a802f068e 0x15c65e40058016 0xc65280050006) (w 0xc0028c6f000a 0x33fc1e387fa800b 0x311c0118297088a 0x5c428a8633185a)) (q (w 0x67400681890006 0x15fc04d400b800a 0x6540c788fb00fa 0xa3c0e28c048023) (w 0x1de200ac01102e2 0x660c481ab0e56 0xbe0b881c50325 0x6401781c50131))))) (q (q (q (q (w 0x4400a85770046 0x65400181710016 0x2a742ff400b800a 0xd740c940118942) (w 0x140058ca5197a 0x1bf2002c1710006 0x232c44d875d1832 0x56225896c8017)) (q (w 0x662ea83210bdd 0x12ba017c56115ed 0x7e45d140378e3e 0x113c59e403f83b2) (w 0x17627884fb0b5a 0x2ec2031c5750fe5 0x14ac5618a1d06de 0x72c107407b88be))) (q (q (w 0x2f6c09882fb0412 0x11e023801b055e 0x1bc52b89530ecd 0x3bc1dc8941091e) (w 0x4944d0407d81fa 0x1b8403783d48103 0x138425a84e31282 0x2b3c075805b0146)) (q (w 0x1b74630408b88be 0x9c4f385be811f 0x24e2528c7e804f 0x4e43708a5707a9) (w 0x17b204ccac709ce 0x32043ca40a3897e 0xf601e88c28157 0x16b42d4846f08b5)))) (q (q (q (w 0x113c25a83ec816f 0xc344c086ac817b 0x2fe1dc88570ece 0x1d0c42c8b4510a5) (w 0xf8c25940c39092 0x2c9437240c59482 0x273c16588b88193 0xfbc02d8334819f)) (q (w 0x155401140d18992 0x3760fd802281af 0x8a075cbab0045 0xecc01140ed84d6) (w 0x3d6575802281e3 0x8a072c0e50045 0xef401140f7852a 0x3fe592802281f7))) (q (q (w 0x8a080c6fb0045 0x13c01141039032 0x41e0a38022809f 0x8a070c0e10045) (w 0x84c01141099642 0x45e0d980228227 0x8a064c0c90045 0x34133402385ca)) (q (w 0x46e5168a9a8233 0x4862788a6f09e9 0x48e3df85770f85 0x1aac09d873f0231) (w 0x4c63e483470f72 0x6ea099c19709cd 0x2adc34884711372 0x4de184881f08a2)))))) (q (q (q (q (q (w 0x15dc4f680570f85 0x31ec66280050f7e 0x110467384fe80af 0x49403583f48277) (w 0x4fe6628b15050a 0x24b20a1ccc51949 0x17d4574812500d6 0x1d4c47e894680d7)) (q (w 0x123c3ba41458aee 0x51403c8307028f 0x100410d41458aee 0x4e40a280090226) (w 0xe8c01d810b096a 0x30b403488fb159a 0x100401d414580ae 0x2e240c6403b965a))) (q (q (w 0x1a40a2803a8293 0x50c02b88fb0246 0x14742bb85228077 0xee63d803a828b) (w 0x31ec662813f0f61 0x53e63d87ae827f 0x2c5400d81cb00fd 0x16c203fc2850296)) (q (w 0x55663d81518922 0x15c03485d31909 0x51c021403b8076 0x2384035848900d3) (w 0xabc01d805705d6 0x48c47d8cc5194a 0x2741148a8880d7 0x15dc477834712d6)))) (q (q (q (w 0x13e401d853900d6 0x32946168acd055e 0x1ae09188fb198a 0x12e40a3c1b703a1) (w 0xd1c2bb810b125a 0x131a0afccc5194a 0x5861f7827b0e3e 0x584199815f194d)) (q (w 0x329447d812300d6 0x13e401d8cc5185a 0x512035cc7b159a 0x1ae63d806b198a) (w 0x1a142bb873711c1 0x5d456d864d0666 0x42c09c82af0076 0x13e40b0812302ba))) (q (q (w 0x23ec566814300d6 0x135c014414598f6 0x596662815f809e 0x31ec47d814500d6) (w 0x3f4077806880d7 0x2a8c5d8406985d6 0x2f20a2c3ef0672 0x256453584af00de)) (q (w 0x86405940bd87de 0x1b5c1808bdd036e 0x240c12c89b30d22 0x2f409281750c9e) (w 0x233403481450086 0xd1c17585770fde 0x2ce422784b680d3 0x4940ac84d1075e))))) (q (q (q (q (w 0x3ec4ac8a490086 0x1a40668c6b0226 0x23ec175805700b6 0xec665806b0ba2) (w 0x10c213832280d3 0x193436c8b1509ca 0x4e452983ab00de 0xd1c034810b0972)) (q (w 0x30b447d85d11996 0xbac01d8acd0286 0x2eb4597406980d6 0x2f603588fb00d2) (w 0x17342fd8c59003d 0x12f412186230e2a 0x1a4400880c117ba 0x73411489d51386))) (q (q (w 0x193448183050602 0x5744868a1b074e 0xd1c05e810b0272 0x2b3465285d11996) (w 0x15c2f08539198a 0x31ec034806b0076 0x67463d81228023 0x446628c2d194a)) (q (w 0x23ec63d815e803f 0x466628011003e 0x10f41f280ed0b39 0xd5a00fc0110ac6) (w 0xa64430403b860e 0x264c39b406990c6 0x1574315406b9292 0x2f62ad855307ae)))) (q (q (q (w 0x1a63d880fd00d1 0x30600884f90da5 0x1cda066ccc51979 0x27b46608c490106) (w 0x31cc15780cd188e 0x4427c80c100aa 0x7c6628487003e 0xc1c0798ca28183)) (q (w 0x30663d80c0819b 0x3b61c889ab1211 0xe042ce812513d1 0x158c1f482290e2e) (w 0x10c07e80fb9572 0xd1c63d89ed091e 0xbac008837d1892 0x331465e80570182))) (q (q (w 0x2ae2085c01f18e6 0x48e1e285c50e2e 0x1db45fd80e3120d 0x48c021833714fe) (w 0xdf462483470216 0x331465e8c4705d6 0x30463d89ed18e6 0x38e00f80570022)) (q (w 0xcfc48182f31975 0x10c57b8b411296 0x42e175817d0ac2 0x19345ec82ed02e9) (w 0x20c1d5832f0d26 0x4e40858c49068e 0x31cc4f680e31982 0x7c6628c47197a))))))) (q (q (q (q (q (q (w 0x15c00880c118f6 0x7c6628c7b090e 0x331400f8cbc8183 0x1e44684876c81c7) (w 0x1c4a04dc09b0afe 0x143c4f6810b81fa 0x26a091c7650136 0x48c66084550146)) (q (w 0x31242458043019a 0x38c63982af00aa 0x7c008805705d6 0xba02ac4f90182) (w 0x7c639402f89aa 0x48e684876081c7 0xbc624834701f5 0x3ee63d860301fa))) (q (q (w 0x193448385410135 0x1ac4a481390552 0x122c02180fb1982 0x32f43018c49068e) (w 0xbac00f8cc518f6 0x440608055005e 0x336200fc0e300ae 0x30400f81890c8a)) (q (w 0x10a008ccc50022 0x2842638d1d027e 0x7e175801107de 0x31ec017c3eb0f75) (w 0x33141758011000e 0x331400389c480ab 0x15463d8011027a 0xfbc050801680af)))) (q (q (q (w 0x320419b8988802f 0x26e3e3804309b2 0x1f2408d8a171805 0x5c3dc84550136) (w 0x26e3e382eb0086 0x34462f86050f01 0x1ebc3d889c50136 0x4400387c713ea)) (q (w 0xbac02b8055198a 0x1344611405598f6 0x1f1c516813080af 0x26b406a80b08137) (w 0x136c04b812501d2 0x1ee422a809b087e 0x2714019802b00ae 0x18cc28a8ccf0f76))) (q (q (w 0x27d402a81190312 0x1ec43d782eb0f8e 0xae6628011000e 0xd1c39f870b02ad) (w 0xce3e387c90236 0x1ee401984d90051 0x1f1c4fa8119002e 0x13c4e287b105d6)) (q (w 0x1c3d7802b138a 0x31ec02a8cc50022 0xa64c18132802f 0xea2015c5bd0f91) (w 0x16f43e485610052 0x1ec417587c713ea 0xa341ce40298f76 0x99404d4033825e))))) (q (q (q (q (w 0x3466780e10066 0x1f1c4fa87bb0052 0xe72014c7b105d6 0xac09784d90212) (w 0x7745fe402b8f8e 0x254332866b04ae 0x19e4499895f003a 0xf4c348812d0256)) (q (w 0x1e041a2872d0446 0x1f1c28285390056 0x125a00ec2af0f4e 0x3424012402b801a) (w 0x1ec4014801d0056 0xbac3e389f50f5e 0x5c6628011000e 0x31ec15d401798f6))) (q (q (w 0x5c0088cc5000e 0x15e456b885c800f 0x7c4e34017998a 0x174662870f0caa) (w 0x766628841055e 0x217436b81671495 0x1da425385791206 0x7e430886b091e)) (q (w 0x115409084190489 0x74430801f0086 0x21ac157801709e2 0x4429c88410f62) (w 0x5e1758cc5000e 0x4e4157803b0f0d 0x766648649091e 0x192200fc00715ae)))) (q (q (q (w 0x10c56b8cc907ee 0x7e175801f004b 0x2b5400f8ad71389 0x2f2401f401f802e) (w 0x41c52f83350bf2 0x442b384cf07d2 0x7c5fb8029800e 0x27448380528067)) (q (w 0xfec19f81291a3a 0x159c52f860909b6 0x1c29c85d9091e 0x170450c403f8022) (w 0x192455889cd055e 0x155c29d83fb07fe 0x14e27885690462 0x7202ac48f0f0d))) (q (q (w 0x1c00881690776 0x14ec1838054803b 0x745d1823100a6 0x27ea00ec007007e) (w 0x2c3403786090a92 0x3b42fa8ae9067e 0x14e26d8938807f 0x10c424845508d6)) (q (w 0x15e401f40578bb2 0x1e5201fc0fd02f6 0xabc13b83f700a6 0x10c07e85d900ae) (w 0x5c00f8033003a 0x2fa2029c2eb000e 0x2124007845519d2 0xabc528803e801f)))))) (q (q (q (q (q (w 0x3c4368870f001e 0xf5c02180fd09e2 0x7411885690aae 0xbac00b8033003e) (w 0x1b344d980a4807f 0x1e42007c849001e 0x9dc29d83fb17d2 0xccc2bc800f055e)) (q (w 0x8c42ab83d7007e 0x7402180fd0ad2 0xbac00b801f0066 0x1bc47f881a801f) (w 0x192422a842d07ca 0xbac02180fd1092 0xd04384826c807f 0x19ec45887e70686))) (q (q (w 0xabc5ed811101da 0x17842828539007e 0x7402180fd0be2 0x5a41d7820505d6) (w 0x2f0202bc011000e 0x170401f8617055e 0xebc02b82ff0bde 0x3c5d1852f02d2)) (q (w 0x4400e804300a6 0x13c400b82eb000e 0x2712007c033003e 0x159c52f83fb1a3a) (w 0x5a41dd89c4803b 0x8c429d89c4807f 0x7600e803f1746 0x17641b485670c11)))) (q (q (q (w 0x14e4168168807f 0xdac15f8bc30aad 0x14c5d185690462 0x1b145a581af007e) (w 0x1154387870d0c52 0xabc00e80430242 0xcc00787af0f72 0x1c0088017003e)) (q (w 0x123c012400f85d6 0xec3b9800705d6 0xabc6628863054a 0x123c00340179096) (w 0x218c152803b0ee6 0x7642582af198a 0x10c22a85790489 0x22bc00b84f1003a))) (q (q (w 0x1eec46282af0066 0xbac29c800f1096 0xb3c2ec8232801f 0x4bc2b0810912da) (w 0x44003800f0a56 0x5e2978b22801f 0x2be2007cc7b001d 0x333c01f8afb033a)) (q (w 0x331463d80f51622 0x7e0078011000e 0x802012c00d17ed 0x14c5d185690462) (w 0x32fc090870d0d8a 0x333c01f80d5004a 0x331463d80610c66 0x3c08c8011000e))))) (q (q (q (q (w 0x2c4418f401f803e 0x15441fd8a5e8067 0x2b5c00b403b8ace 0x44003803b0066) (w 0x3600f800f001a 0x1eea00bc025001d 0x11542bc8c7b048a 0x342788017115e)) (q (w 0x7c42588c5055e 0x3600781190a72 0x34295801516f1 0x440038cc5001e) (w 0x297c07a87e2801b 0x2c442b384d50ab2 0x562b38a5e801f 0x2f5c014814106d9))) (q (q (w 0x3c6628b1d12ca 0x4400684cb002a 0xfa45e44017800e 0x5e00684cb002e) (w 0x565d184d50029 0x7e003848b0019 0x1b140b483af0c2d 0x1704021829f0e1a)) (q (w 0x5c26a85670c0e 0x44006800f09e2 0x5463d800705d6 0x340088007001e) (w 0xc94645400f803e 0x10c664864918f6 0xcfc2e083e50916 0x2f5c5f48ab11792)))) (q (q (q (w 0x5c007812f09aa 0x3600382eb001a 0x2084523854d03a9 0x156447b80370e3e) (w 0x43a007c01107d2 0x21143d7806101fa 0x5666288411096 0x2842638d2f042d)) (q (w 0x5e00883e90aae 0x27244e2848900a9 0x7e63d837b0c92 0x960068007198a) (w 0x3f40858a7b0579 0xdec32489c5055e 0x2fc42688c7b199e 0x331400b80250086))) (q (q (w 0x284a00bc00d05d6 0x19244e482af068e 0x113c257812506f6 0x100c50e84051482) (w 0x446628017112e 0xfa400784f1001a 0x2ae438b8a38801f 0x3e0088007001e)) (q (w 0x21241498c7b00c1 0x33143e9884b10b2 0x21c200bc00d0a72 0x306464c402580d2) (w 0xa4a014c7c9117a 0x1fa019c7b90f4e 0xde58a8b890502 0xc1401b80330f75)))))))) (q (q (q (q (w 0x1a4427e8bd917ba 0x24cc313867d0e16 0xd1c196868b0d0e 0x14e466280250052) (w 0x10c00b82af001a 0x1f8c1668c7b05d6 0x1c2ac80f50452 0x5e007840b0022)) (q (w 0xa63e482491179 0x2cc22b81b70121 0x1b8438783770b5a 0xc7418083050d8e) (w 0x1ee43f3889d01da 0xbac02188b71162 0x642019c347055e 0x12e409087c3036e))) (q (q (w 0x141429c803300d6 0x13c415782eb0086 0x1ac4574037868e 0x9401480370f76) (w 0xabc17580430a72 0x115448e402989e2 0xde3e488bd01fa 0xb8404e8139028d)) (q (w 0xdec4e489c50732 0x14e46628cc918fe 0xee63d800d0c92 0x9e201fcc7b1389) (w 0x1f4595817900e6 0xd4c63d81e10f5e 0xc1434d86550726 0x1e414386e10602)))) (q (q (q (w 0x1d0c25c80c3086e 0x214c42588591092 0x33143e9884d1082 0x14e003801105d6) (w 0x25044cd8d2f0e09 0xddc357405587ca 0x22f43dc87e707be 0x1eea02bc8b71162)) (q (w 0x10b202eccc50736 0x1bc02b83af08aa 0x100c4fd82cd15de 0x3d42a880171852) (w 0x1540218029004a 0x4429c82eb198a 0x14c1f2840b000e 0x34007816700ba))) (w 0x2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1117019714067316767),(2,136352328269855),(3,136355213951031),(4,1080944732324888602),(5,623989487689438337707791056927),(6,1139539910824190007),(7,8670978641369026682935),(8,129208052826167),(9,1053922586415644778),(10,67707446794734000067264567),(11,39881606794464040703642761052058738720),(12,1121523862712033394),(14,39050616175739965494661144911531999263),(15,5111783786803267270888141515284535),(17,14698537105),(18,343041848662228659143485667098133761810464),(19,8338860649461973041266),(20,1544935115982392533957481540438516626258818003328058187808),(21,16644243489),(22,1139547610627752038),(23,614090803299731630316943835166),(24,614091105568201633057371046002),(25,1471358865747351958415935081849678510956568807602722889760),(26,1139547609620996210),(27,41875103893079897819969075085325033504),(28,1490998),(29,4868360204402754637155699582754848),(30,128657893703713),(31,16107814942),(32,1058472921126363343),(33,14362787926),(34,3772978842397303845547784043626528),(35,51509917566327511716495674917269979151),(36,53339715418759613272375470605117677590),(37,13893189777),(38,7890565455356656166736593024065546),(39,932350686586437665),(40,170159794802573447013674270624883251871770),(41,343044507463100438537106077286294824083488),(44,139104932561077),(45,14698537099),(46,5111761499046967445958431825199134),(47,1058472921126355058),(49,15704399907),(50,139102919450651),(51,343044507442738791097651472728267088453654),(53,2535526531840143661293822783258655),(54,132506923630817),(58,10505725093935134790259932359498963096591505956874),(59,14430101639),(61,9187564043225844605042),(64,120960977592347),(65,1418702608608747552),(66,1440709695088790139687676128870689772489472016629585149983),(67,1121525515335147634),(68,128656686399546),(69,4685798709417993086737063210123295),(70,156546505979493699787812038967310193704977),(71,1932106369058725905),(72,10505680474750054669412210551738883693013318754322),(73,1080983771161706592),(76,4422015949713124204867180283813902),(80,127007486197895),(81,4612095891077415190557),(84,136904298643542),(85,8302016731697786863644),(86,1058472920454709362),(87,86749061111011032009195535),(89,67797768039999964398932169738355474454),(91,916177787546131378791088799762),(92,1932061834408574990),(93,85315159272417455037011896745006965187313896180146205),(94,581900129045392941349270601788),(95,614082943879771398753428652087),(98,1040451924875927666),(99,62480003920862672815812206777862651959),(100,72544072590567129333448816),(101,14351814606019314769930),(102,309519769648685224554079191065),(103,76473745587089785239273586),(105,16107044894),(107,129207784562861),(108,131956093378672),(109,131957100331066),(110,123708951314577),(111,139102986346675),(114,127558852821161),(115,66497856869814173953056908),(117,1121525515335049330),(118,215421214094086426220741001247),(123,4888575760105759737254139246346384),(127,127008761307271),(128,136905372786833),(129,1053955574583402668),(130,95038284206042930460511283998984472333722855202260883065394159633),(133,309511306134885213076501815325),(134,9664471073),(135,240186664672818719375585697814),(137,1080977719821459568),(139,132506654998697),(142,5131994359914743256596150453985312),(145,8892344040316117172248),(151,139104395567159),(155,1349350269887736211900756742236427886933762080),(157,1085491219147260063),(164,338961118836927814845204875627904517799967),(165,93695994163116321102151711),(166,1008911880117420065),(167,12482723870),(168,1121520015159574561),(169,8855491097759551512599),(170,136904298725409),(173,222657816199240),(175,1013423728498032673),(176,129207784661199),(178,123708950954017),(179,15772278929),(180,136904701427881),(182,131957100593242),(195,187),(197,8670978634772359921697),(201,8892195421527541555231),(205,34759975013187610843996182),(210,136905372598441),(214,1008911879848984609),(219,37783101264017565484982304),(224,86745039725303814443991066),(225,37782510941170765541081120),(232,284745856294081232413839851546),(236,124804368777350),(240,14905419600110310195234),(241,41875103907943641952497364479131246614),(249,1324114368224616454),(250,71032915135853724371771415),(271,9335174030106943537182),(274,8855477611153751400601),(280,15772000427),(282,596755108650750441159244840992),(285,16643981342),(294,14351832620417824284678),(297,4427745561524495253556),(298,132506923581620),(303,1121528813870252205),(305,1139547609687761010),(322,10551929453568162258958),(324,224307486441571),(345,8633940996796946661425),(355,9335174026812368273522),(359,9187564043223227007144),(361,8855301933377975492641),(362,41210611604507597074152461537741357085),(363,7869884441453393921042701894287377),(364,14942425704640249831496),(367,6368961373795884011951493940174897),(369,136904768463029),(396,1139547061341610099),(397,139103322112160),(398,71947000857817277339220382600986361878),(414,128658296782878),(430,16174932113),(433,36558212231945481753190616954401185814),(440,963203790936997240536834424849),(442,131957100085276),(443,37361029557394780168056576227783341733437218488351),(445,138554572914812),(454,1085495068646301872),(455,75263971181234360897831026),(472,3579060206902842753046),(481,8338914727845095194738),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(506,8043645209524696244251),(507,34759975013187610776698911),(516,8634112154476527411223),(518,2398324455051618361358),(519,47524647472957889377966116950988480543),(533,9187564042676491477199),(548,1035933474257379361),(564,1121528813870399654),(566,138554573144188),(569,3579082724898160951313),(580,37783174906860529969782809),(605,37782510941178460310331418),(633,1139547061341618291),(634,129208120270962),(635,15705358563),(637,15705333875),(646,16108044518),(648,16174686381),(651,309504657079788835163043348512),(666,940939013525403961419945697309),(670,126035128862779262621941786),(690,9187564045425672847533),(693,129206173671594),(697,710615365687965782955581202463),(708,4868318102953192130084776423186457),(710,100067437764751),(723,128657893761120),(743,14905527722240192970804),(744,131951999467550),(745,139104933027954),(746,136905640812658),(750,138554908246131),(768,2535585955985303143781221217329166),(769,113260301795358),(781,14315123789751604543522),(787,3514655),(791,1121528813870096557),(793,1008911880251637793),(798,3449113),(801,76473561092630749182853276),(804,131955221282874),(811,277328793864097631546246447120),(814,16108044494),(817,3186983),(819,563003284097794077),(824,1121528813870391469),(828,3383607),(830,3449143),(845,3547457),(853,9298167939323516395550),(854,1540278906014588953),(859,3187027),(878,3514721),(879,1053968766440915078),(882,1080944184179867760),(900,3416435),(909,139104932561010),(918,11806208973589243494429),(922,1121528814205984976),(923,94905288935630121780789279),(933,711652309847171095),(940,1139543211977072800),(951,128656686120984),(957,1121528814138736847),(963,131955221004312),(1022,138554170261628),(1075,131957100052504),(1089,1085491219147604110),(1092,8855491081260635725879),(1102,8043744286519219970071),(1105,623992510224929416717212721184),(1119,1139547611097522401),(1123,32040223802813787805122570),(1132,15705358542),(1153,3383583),(1155,2398346975798534291481),(1156,11437373169657520209951),(1157,13873000950870357991480),(1158,10551947470165694996502),(1164,3449209),(1171,990912325082046578),(1174,8486484160886587252763),(1177,3383611),(1184,127008023109774),(1188,86441553801713007995387935),(1194,86441775180659589822799886),(1200,792357794553666578273781809182),(1211,19647258394216945615552526),(1222,3383643),(1229,1040449725382910154),(1241,3449175),(1242,15200680102428179562528),(1243,3210048751038095417370),(1244,3383639),(1246,2547999),(1249,3416445),(1250,131955221053470),(1252,131955221332032),(1255,1139547610090455154),(1263,128658297323616),(1269,131957100101662),(1271,128656686170142),(1277,130306021081230),(1283,131957100380224),(1285,132506722107595),(1293,309512515282083774287235506198),(1305,1139547610761887925),(1308,136905372786864),(1318,129207784562827),(1321,309519467786282299260091490318),(1328,11585073225236054728730),(1329,1139547611097432178),(1344,12885426206),(1345,14698561690),(1349,9298212975316300472413),(1351,1085491219147604166),(1363,11437499272096421175334),(1365,309504657042854804172140847118),(1371,4464634519132641361952),(1373,1121528813870252208),(1377,16175136989),(1390,3579028655864109285398),(1392,1139531116610969715),(1402,128658297012282),(1403,1139547610761887858),(1404,810742502202261534),(1408,1121528813870309583),(1410,1085491219147604103),(1411,16175136944),(1418,10551929453568162258970),(1439,9187537018878160076914),(1452,139104597410017),(1455,1035948325181456591),(1464,9187564043226247192749),(1468,123158188392481),(1470,15100780689),(1471,1121528813870358736),(1472,132506722107533),(1476,8855419042361449373723),(1483,1139547610493157490),(1485,1139547607540146290),(1487,9150449851754554531870),(1489,124806650757288),(1500,136905372786909),(1503,1139531664151781490),(1509,136904903041230),(1513,1040418382992457758),(1516,11806479192865622130720),(1517,11437499272096421175318),(1518,11806479192865622065184),(1521,1053941280395296874),(1536,131957100642400),(1561,1121530463808970936),(1570,138554170458236),(1575,128658297274458),(1588,183),(1591,128658297061440),(1597,159),(1599,131956429406304),(1600,123708950945945),(1611,76473450358084070613123104),(1614,9187564043226314358990),(1617,309519768837001462063827255318),(1627,128656686448704),(1628,128657491869786),(1634,193),(1636,131956026753114),(1640,128657894522976),(1647,1121528814138876129),(1649,114363102478495),(1651,13892837519),(1653,13892706443),(1668,132506251927705),(1682,113809252540446),(1688,131954280882240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x123c03784270131 0xbac4a0899b003a 0xa2200ec0070022 0x22bc3f3803306ee) (w 0x10c45b88b1117a 0x31ec00b403385d6 0x5e662816716f2 0x271202accc51391)) (q (w 0x31ec02a8c7f033a 0x3c00b80578076 0x186580877a802f 0x1a60088007002e) (w 0x28e413e848f0089 0x11400a8042808b 0x5c003801105d6 0x212c0348cc51082))) (q (q (w 0x3c424800d10b2 0xfd425d401598f6 0x218c438886110ba 0x2a022ccc50f62) (w 0x4400b87c90202 0x1c006800f00d2 0x10c44e810e8017 0x222c2448771091e)) (q (w 0x1ce17587b9115e 0x10a03cc4b907b5 0x1ac3b9807d891e 0x1cc03c87bb0912) (w 0x3417580450016 0x1c0088017001e 0x31ec00a82af00d2 0x31ec08086328017)))) (q (q (q (w 0x4400b8cc50016 0xfbc2b5400b800e 0x17200ac00b0462 0x31ec0b383e5003a) (w 0x210400bc015001a 0x31ec012401d998a 0x3314420801d0086 0x7600a800d05d6)) (q (w 0x54006816700a5 0x1f2200bc017004b 0xca022c8bd07ee 0xabc03580ed0602) (w 0xce1a382eb0086 0x1ee435584550179 0x141402283470066 0xbac021800b0462))) (q (q (w 0x9429c801d0052 0x3400a80170816 0x18463d8cc50022 0x7c00ac011000e) (w 0x5e6628007001a 0x2cc27285870bfd 0xddc36386e10e66 0x15e444787df063a)) (q (w 0xd1c076830101fa 0xb64239401d855e 0x2140f083b10cae 0x743fb88d1112a) (w 0x3f40768301060a 0xfc1a382af0a72 0xbac00b80430482 0x19244e48c7f06f6))))) (q (q (q (q (w 0x3400580150a0a 0x5401d8cc50022 0x542888564802b 0x560058011000e) (w 0x546628c7b0315 0x5c0078056802f 0x177408f8c32801f 0x2ee40d6814d02de)) (q (w 0x1594317829d04ba 0x7ac00a8189001e 0x440038cc50016 0x12443b3400b801a) (w 0x33144208007060e 0x1d0c0468766801f 0x3c0f18b7d1902 0x210442687d301fa))) (q (q (w 0x104424800d198a 0x1c005848b0086 0x3e0a782eb0022 0x331443083f70f61) (w 0x2c020848b0086 0x561758011000e 0x4141eb80dd0eb9 0x23bc45e87c9006e)) (q (w 0x178429c880311ae 0x1042458043001a 0xbac00880070016 0x1dc200bc00f002a) (w 0x76035810b0156 0x115464080a30f01 0x33400e87b90ec2 0x122c0218015002e)))) (q (q (q (w 0x44003800b0082 0x31ec00782af05d6 0x3c63d8164801f 0x1c0088cdf0016) (w 0x5602a800f8016 0x1e1a00bc00f0c91 0xdec4e284890922 0x1c005800d002e)) (q (w 0x3663d8015001e 0x34295806d0015 0xe3a005c011000e 0x293401380ad01ae) (w 0x13d40b080eb01fe 0x440058007001b 0x561f48b3e801f 0x2c00380eb09ea))) (q (q (w 0x15cc48640178022 0x5c0498cc906f6 0x1c1638cc51392 0x3c32481f505d6) (w 0x44005853917a6 0x34c41ec400f98f6 0x3314003800f001a 0x31fa00bc00b0022)) (q (w 0x14e45e98017033a 0x44003800b001a 0x17a006cc7b001e 0x13d4075800d002a) (w 0x3600880070016 0x13d4006808704a9 0x1e00880070016 0xbac6628005005d)))))) (q (q (q (q (q (w 0x1c23086de8017 0x3e2488774801b 0x2c52008c0070a19 0x52c07e8285008e) (w 0x1c6628a06802b 0x7663d8b9e802f 0x33140018c7b13d5 0x219a001c0070022)) (q (w 0x1bc67389eb081a 0x13ec32e82251282 0x2b841fb816c803f 0x7c021865d13d6) (w 0x4400b80db055e 0x66a012c2eb000e 0x92013c30701e6 0x544600402598f6))) (q (q (w 0x33144f58005033a 0x1c00b802518f6 0x24405988a2804b 0xddc05a86c70dc2) (w 0x233c4618013063a 0xc1418080630aea 0x4e157834701da 0xa602d80d90191)) (q (w 0x15d40098c810eed 0xdd40b6805b0052 0x10c0a9810b00d6 0x27ac07f801f0912) (w 0x4428284fb05d6 0xabc012846d0cba 0x33140038a0701b6 0x31ec169401398f6)))) (q (q (q (w 0x7e01e8575118a 0x331400f815f0cb9 0x1c0098c7b004b 0x3314002814e8027) (w 0x33c16e8058805f 0x4c1758033939e 0xee00380da806f 0x2a0201fcce71281)) (q (w 0x2a020ccc5000a 0xff4025400b98f6 0xf2022c4db0c0e 0x2e003800b0aea) (w 0x34a023c3fd13f5 0x2e66280050016 0x12e1ca808f0d31 0x14bc1b5836917c5))) (q (q (w 0x12c17f8b971736 0x1142ba87550566 0xdc27b85d3198a 0x2b72022c013000e) (w 0x240c34883930b1e 0x123c02180fd162a 0x49c1a289070eee 0x1974022857506ea)) (q (w 0x2c003803b05d6 0x11600385a7002e 0x4c0228c7b0ba1 0x2e240048112808b) (w 0x31ec3e180351282 0x44c0238af68013 0x52201ac0d909a6 0x31ec3e1865d0012))))) (q (q (q (q (w 0x1c01b84f7008a 0x1e7a023c0130016 0x11c24d80350176 0x238c46887f70076) (w 0x231432e80090086 0x31ec3e18cc510d6 0x1c01b84f7008a 0x7c17580130016)) (q (w 0x1f22004c007198a 0x1c236403598f6 0x286c0b640458012 0x3143e0830701de) (w 0x1974247803f0eee 0xd1c0248bd8807f 0xb5c0578370808f 0x8c159875512ee))) (q (q (w 0x197466288cf068e 0xfc02180fd00c6 0x5c00880450aea 0x1c009803b0016) (w 0x6dc4da402385d6 0x33142078a8b1206 0x15d41a3800705d6 0xfc02180090046)) (q (w 0x5c00880450aea 0x1c009803b0016 0x31ec5e9400985d6 0x4400985750012) (w 0x1b941f180a08013 0x8e32e80d900b6 0x2e244a484b90381 0x123c021802302da)))) (q (q (q (w 0xd1c008800b05d6 0x238c00b803b008a 0x10a005c0070012 0x162401480470116) (w 0x2c3bc830701de 0x5c01d801305d6 0x1c32e80450022 0x300400480d30012)) (q (w 0x1c662801f000e 0x26dc09c816c8013 0x2e8c2578169075e 0x31ec5df816313d6) (w 0x2f2a005c26309ee 0x190c0e482e301ba 0x100c1fe831b0016 0x10c26a8b590e36))) (q (q (w 0x174c63d848b0922 0xbac6628003006e 0x2401d8013000e 0x286c040816c8017) (w 0x15d43bb8307120e 0x4623683470cba 0x1de42c48081120d 0x11b41a384d70022)) (q (w 0x122c02181530922 0xc4f582eb0cba 0xec00480170016 0x22240334011800e) (w 0x10c0a984910022 0xbac66289eb0916 0x1c00580170012 0x552001cc7b0006))))))) (q (q (q (q (q (q (w 0x940014009998a 0xc64001cc7b000e 0xc26d84f28017 0x2c3dc82d50f02) (w 0xbac4f7835d0c66 0x1c0018cc5000a 0x325a005cc7b005e 0x1044f780118882)) (q (w 0x2e7c00580070006 0x331400287c705d6 0x6243ac89ee8027 0xc66280050026) (w 0x2e63d800b000e 0x47457c8427022d 0x4e26d812f177e 0x190c0ad82cd0b9d))) (q (q (w 0x139c25a8471086a 0x1a642e086dd09c6 0x1e041a2872d156e 0xcf41ae873b0026) (w 0x2e7c3e387bd0c06 0x1c17587af0f76 0x10466280050be2 0x4e63d800b0006)) (q (w 0x31ec319835d0c05 0xc66280050026 0x4430140138016 0x33140028b9f0f8e) (w 0xbac009800b0082 0x180a008cc7b0006 0x2c63d81890eb2 0x446628003000a)))) (q (q (q (w 0x31ec10f400b8026 0x4e00a807c8023 0x3bc021848f0eed 0xabc1758bdb1212) (w 0x25540328c4e802b 0x139c1ca809f02ee 0x19e431386dd0d22 0x331463780150cfe)) (q (w 0x23641ae875515ea 0x13dc016857b0066 0xbac001800b000e 0xc005812f0022) (w 0x22d41fb8010802b 0x1ddc247804315c2 0x15ec0198015060e 0xb44ef8af511b2))) (q (q (w 0xbac66284f718de 0x2c001812f000e 0x2b0c2b68a328023 0x1c27d80e5059e) (w 0xc005852b025e 0x14ac5618a62802b 0xc0088015802a 0x9c3bb40118016)) (q (w 0x122c2488c4f0086 0x2bd446c857b0856 0xbac6628c6f005a 0x440058003000e) (w 0x273c06f80ce802f 0xbac27b801709aa 0x22fc008800b000e 0x4600580030022))))) (q (q (q (q (w 0x1c01e857b0059 0x2a00bc0110016 0x5400880170012 0xcf2004c0030016) (w 0x3314002800b98f6 0x345414011800e 0x313c03b812500b6 0x24cc39b804314c2)) (q (w 0x31ec348833d0812 0x23641758bd91946 0x31bc0048c45068e 0x1c57a82af198a) (w 0x240c02682d6801b 0x2f740e88691026a 0x563f988cf068e 0x1a2c09a80710171))) (q (q (w 0x1d5400a82df00ea 0x4a00ac8cf0fe6 0x1a2c34386270cfa 0xabc1758545065a) (w 0x11fc05b40138af6 0x8438489b30c02 0x193432780010036 0x198c35b837103e6)) (q (w 0x9fc28b40018c36 0x200bc3470456 0x2aaa000c2af05de 0x3e4065824d00e2) (w 0xbec4de83708037 0x5c30d80010036 0x23343ba87530026 0xd1c00a857b0fde)))) (q (q (q (w 0xc141838301055e 0xc1ae800d0016 0x33146378af50022 0x1c46c8009188a) (w 0x1122000c00713be 0x401e89df0af6 0x2a2000c007198a 0x313c00582eb00d6)) (q (w 0x2462280110856 0x2bd41578cc518de 0xc000800711b2 0x4ec0c9833c801b) (w 0x23641ae800d0312 0xc0038cc50002 0xf0c21e8b5e8003 0x427b800305d6))) (q (q (w 0x294a006c00711b2 0x90c14188c700e2 0x4e4155833100a2 0x313c54580830e6e) (w 0x160c4678755001a 0x2bd40048c45068e 0xd740008cc518de 0x6001800711b2)) (q (w 0x1cdc5ec82ed1219 0x14f404186930c9a 0x34627892d0972 0x31141a380010af6) (w 0x1c6378af50012 0x12443bb4001998a 0x342bd800e801b 0x10ac6278139120e)))))) (q (q (q (q (q (w 0xd1c46c800113be 0x31bc57a8009188a 0x440018cc5000e 0x57a000c0070016) (w 0x62408689df0276 0x331446c835d0002 0x1462000c003000e 0x2a9c0f7823b1216)) (q (w 0x1a4434a86791232 0x3314002800117b2 0xbac00e800709f6 0x2401a8cc5000a) (w 0xbc0208cc5000a 0x18cc1ae89ee8017 0x1c005800d98f6 0x3e66280050006))) (q (q (w 0x331400280090069 0xebc69284228023 0xf3c25a8137124e 0x139c2718043084e) (w 0x1ee43c085e9018e 0x199c33c89190dba 0x1a4434a86990386 0x1ef43dd89ef17b2)) (q (w 0x1c1758b9f0f8e 0x3c66280050002 0x1040178011068e 0xc003800d18f6) (w 0x2fa006ccc5000a 0xebc0da8a0b0a3e 0x108c09d89411106 0x2243d78ce70882)))) (q (q (q (w 0x33140028001000e 0x48a007c003001a 0x14d402187810d5a 0x26344e183af0776) (w 0x1ee411a89331372 0x2f6401886910d26 0x1ec43e087c913de 0x241758b9f0f8e)) (q (w 0x331400280030002 0x3c0058007001a 0x3424027400b98f6 0xc63d802b13de) (w 0x1c0068cc5000a 0x163421040058016 0x2e2958abb1416 0x1c27d8469087a))) (q (q (w 0xbac0008003000a 0xb3c00c8494801b 0x3e295825f034a 0x14580800d087a) (w 0x1dba006c0010006 0x13ec2448c9d091e 0x1ff40018001000a 0x331465b89ef0012)) (q (w 0xd8a008c0070112 0x3c07e842707f2 0x12d4008807b0086 0x22403c83db1972) (w 0x1ff44f78cb719a2 0x1c1758cc5001a 0x1400080090006 0x31ec1ec400f98f6))))) (q (q (q (w 0x3c01e857d001a 0x2582006c007198a 0x49417f869b136e 0x11fc0738c330d8e) (w 0x1d2c0ec85d505c6 0x3dc6718ceb059e 0x10c5b88cc5034a 0x62413e8b811602)) (q (w 0x220c0538491160a 0xebc1c68b7f09de 0x13ec2958a0b151e 0x34220800b08d2) (w 0x400182eb0012 0x3272005c007000a 0x94a007c4fb0916 0x45423f846f079a))) (q (q (w 0x270c31e847d0bf6 0x1a4434986951372 0x3cc0c4834717ba 0x1574021876f060e) (w 0x13bc2458491059a 0x9f4081873516fe 0x3c3388b07088e 0x2c3fe8cb70112)) (q (w 0x142f0852b001a 0x1c00180090002 0x31a401c8cc505d6 0x30e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,(R u102 (R u98 Z1942 98) 102),Z3220⟩,⟨⟨Z330,Z4095,Z330,Z330⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z542,Z1395,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1598 95) 127),(R u55 (R Z2829 u23 23) 55),Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨⟨Z372,Z4116,Z372,Z372⟩,Z1226,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨(R u108 Z611 108),Z1436,Z2652,Z3863⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),Z3958⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,Z1076,Z2045,Z3439⟩,⟨⟨(R u1 Z423 1),Z4135,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2341,Z3718⟩,⟨Z648,Z1501,Z2710,Z3901⟩,⟨Z819,Z1792,Z2965,Z3976⟩⟩,⟨⟨⟨Z244,Z4069,Z244,Z244⟩,(R u82 Z1119 82),Z2103,Z3496⟩,⟨⟨(R Z484 u2 2),Z4157,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3764⟩,⟨Z699,Z1539,Z2781,Z3919⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u38 38),Z3071,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u102 Z1955 102),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R Z1205 u23 23),(R (R Z2222 u111 111) u123 123),Z3594⟩,⟨Z557,Z1401,(R u55 Z2601 55),Z3835⟩,⟨Z777,Z1617,(R u55 Z2863 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z2016,Z3339⟩,⟨⟨Z393,Z4121,Z393,Z393⟩,Z1235,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z622,Z1447,Z2670,Z3873⟩,⟨Z793,(R u34 Z1714 34),(R (R Z2934 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R u102 Z2052 102),Z3456⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,(R u102 Z2357 102),Z3733⟩,⟨Z653,Z1508,Z2732,Z3906⟩,⟨Z824,(R u34 Z1800 34),Z2971,Z3980⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,(R u95 Z1157 95),(R (R Z2114 u97 97) u106 106),Z3521⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1337,(R u108 Z2472 108),Z3773⟩,⟨Z720,Z1545,Z2788,Z3925⟩,⟨(R u82 Z907 82),(R u102 Z1886 102),(R (R (R Z3096 u44 44) u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z1965,(R Z3229 u128 128)⟩,⟨⟨Z344,Z4108,Z344,Z344⟩,Z1215,(R u108 Z2268 108),Z3614⟩,⟨(R Z588 u44 44),Z1407,Z2624,Z3847⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),Z2897,Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z2021,Z3395⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1251,(R Z2327 u125 125),Z3680⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),Z2691,Z3878⟩,⟨Z797,Z1751,Z2947,Z3966⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2067,Z3464⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),(R u102 Z2364 102),Z3741⟩,⟨Z658,Z1514,(R (R Z2747 u119 119) u125 125),Z3910⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),Z2991,Z3984⟩⟩,⟨⟨⟨Z302,Z4078,Z302,Z302⟩,(R u95 Z1163 95),(R u34 Z2134 34),Z3547⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1355,Z2488,Z3795⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),(R u102 Z2795 102),Z3930⟩,⟨Z926,Z1893,Z3177,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4028 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u55 Z1977 55),Z3321⟩,⟨⟨Z352,Z4112,Z352,Z352⟩,Z1222,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3618⟩,⟨(R u108 Z600 108),Z1414,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z785,(R u95 Z1634 95),(R (R Z2907 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,Z1065,(R Z2034 u38 38),Z3417⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,Z2332,Z3703⟩,⟨Z634,(R u95 Z1484 95),Z2700,Z3896⟩,⟨Z814,Z1769,(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2083,Z3489⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u18 Z1306 18),Z2371,Z3759⟩,⟨Z665,Z1533,(R Z2751 u125 125),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,Z3004,Z3988⟩⟩,⟨⟨⟨Z318,Z4085,Z318,Z318⟩,(R u95 Z1172 95),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3572⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3816⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R u63 (R u55 Z2814 55) 63),Z3936⟩,⟨Z953,(R u102 (R u98 Z1932 98) 102),(R (R Z3198 u61 61) u64 64),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4015,(R u1 Z14 1),(R u1 Z14 1)⟩,Z967,(R u102 (R u98 Z1943 98) 102),Z3221⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,Z1199,(R u108 Z2198 108),Z3589⟩,⟨Z543,Z1398,(R u34 (R u18 Z2561 18) 34),Z3824⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1599 95) 127),Z2859,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4033 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨⟨Z377,Z4118,Z377,Z377⟩,Z1227,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z612,Z1437,Z2653,Z3864⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2912,Z3959⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2046,Z3445⟩,⟨⟨(R u1 Z424 1),Z4136,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2342,Z3719⟩,⟨Z650,Z1502,(R u55 Z2712 55),Z3902⟩,⟨Z820,(R (R Z1794 u97 97) u100 100),Z2966,Z3977⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,(R u82 Z1120 82),Z2106,Z3498⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u82 Z1325 82),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3765⟩,⟨Z700,Z1540,(R u102 Z2782 102),(R Z3922 u23 23)⟩,⟨(R u82 Z901 82),(R u102 Z1880 102),(R (R (R Z3092 u44 44) u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4019 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z1958,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,Z1211,(R u108 Z2255 108),Z3595⟩,⟨Z564,Z1403,(R u55 Z2606 55),Z3837⟩,⟨Z778,Z1618,(R u55 Z2865 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z2017,Z3341⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,Z1236,(R Z2324 u111 111),Z3644⟩,⟨Z624,Z1453,Z2678,Z3874⟩,⟨Z794,(R u34 Z1720 34),(R (R Z2935 u59 59) u61 61),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4056,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u102 Z2053 102),Z3460⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1287,Z2358,Z3735⟩,⟨Z654,Z1509,Z2733,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2978,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4075,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1158,(R (R Z2115 u97 97) u106 106),Z3524⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1341,(R u108 Z2474 108),Z3774⟩,⟨Z721,Z1546,(R u102 Z2789 102),Z3926⟩,⟨(R u82 Z910 82),(R u102 Z1887 102),(R u108 Z3111 108),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4024 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),(R u55 Z1968 55),Z3317⟩,⟨⟨Z345,Z4109,Z345,Z345⟩,Z1216,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3615⟩,⟨(R Z589 u44 44),Z1411,Z2630,Z3848⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),Z2898,Z3950⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1058,Z2028,Z3399⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,Z1256,(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R (R Z2696 u100 100) u114 114),Z3879⟩,⟨Z807,Z1752,Z2948,Z3967⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2070,Z3465⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2365,Z3745⟩,⟨Z659,Z1515,(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2992,Z3985⟩⟩,⟨⟨⟨Z305,Z4079,Z305,Z305⟩,(R u95 Z1166 95),(R u34 Z2135 34),Z3553⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R Z1362 u31 31),Z2511,Z3799⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),(R Z2801 u114 114),Z3931⟩,⟨(R Z940 u23 23),Z1894,Z3194,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4029 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R Z1980 u47 47),Z3323⟩,⟨⟨Z353,Z4113,Z353,Z353⟩,Z1223,Z2276,Z3619⟩,⟨Z605,Z1424,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨Z786,(R u95 Z1635 95),(R Z2908 u119 119),Z3955⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z1069,(R u102 Z2039 102),Z3432⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2333,Z3704⟩,⟨Z638,(R u95 Z1487 95),(R u55 Z2701 55),Z3897⟩,⟨Z815,Z1789,(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4065,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2086,Z3491⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R u82 Z1316 82),(R u102 Z2375 102),Z3760⟩,⟨Z670,Z1535,(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨(R u18 Z886 18),Z1867,(R (R Z3015 u106 106) u114 114),Z3989⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4087,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1178 u119 119),(R (R Z2192 u44 44) u47 47),Z3574⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R u63 (R u55 Z2817 55) 63),Z3937⟩,⟨Z961,(R u102 (R u98 Z1936 98) 102),(R (R Z3199 u61 61) u64 64),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4016,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u102 (R u98 Z1948 98) 102),Z3222⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,Z1200,(R u108 Z2200 108),Z3591⟩,⟨Z547,Z1399,Z2594,Z3830⟩,⟨(R u95 Z767 95),(R u95 Z1600 95),(R u55 Z2860 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3333⟩,⟨⟨Z378,Z4119,Z378,Z378⟩,Z1228,Z2307,Z3637⟩,⟨Z618,Z1438,Z2664,Z3866⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2922,Z3960⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4053,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1081 18),Z2047,Z3451⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,Z2345,Z3722⟩,⟨Z651,Z1503,(R u55 Z2713 55),Z3903⟩,⟨Z821,(R (R Z1795 u97 97) u100 100),Z2968,Z3978⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4071,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1126,Z2109,Z3505⟩,⟨⟨Z488,Z4159,Z488,Z488⟩,(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3767⟩,⟨Z701,Z1541,Z2783,Z3923⟩,⟨(R u82 Z903 82),(R u102 Z1881 102),(R (R Z3093 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u55 Z1961 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z341,Z4105,Z341,Z341⟩,Z1212,(R u108 Z2256 108),Z3596⟩,⟨Z565,Z1404,(R u55 Z2607 55),Z3840⟩,⟨Z779,(R Z1627 u31 31),(R u55 Z2866 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2019,Z3372⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1247,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨Z626,(R (R Z1469 u31 31) u61 61),Z2680,Z3875⟩,⟨Z795,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R Z2938 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2057,Z3462⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2359,Z3737⟩,⟨Z656,Z1510,Z2736,Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),Z2989,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4076,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u95 Z1160 95),(R u34 Z2122 34),Z3525⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1344,(R u108 Z2479 108),Z3793⟩,⟨Z722,Z1547,(R u102 Z2793 102),Z3928⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u102 Z1888 102),Z3112,Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4025 u23 23),Z88,Z88⟩,Z995,(R u55 Z1970 55),Z3318⟩,⟨⟨Z346,Z4110,Z346,Z346⟩,Z1217,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3616⟩,⟨(R Z590 u44 44),Z1412,Z2636,Z3849⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2904,Z3951⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,Z1059,Z2029,Z3412⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1259,Z2329,Z3691⟩,⟨Z632,(R u95 Z1475 95),(R (R Z2697 u100 100) u114 114),Z3881⟩,⟨Z810,Z1753,Z2958,Z3969⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2076,Z3467⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R u102 Z2369 102),Z3756⟩,⟨Z663,Z1516,(R Z2749 u119 119),Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1824 u44 44),Z2995,Z3986⟩⟩,⟨⟨⟨Z309,Z4081,Z309,Z309⟩,Z1167,(R u34 Z2137 34),Z3559⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),Z2525,Z3810⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R u63 (R u55 Z2808 55) 63),Z3934⟩,⟨Z950,Z1898,Z3196,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4030 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1985,Z3324⟩,⟨⟨Z354,Z4114,Z354,Z354⟩,Z1224,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨(R u108 Z606 108),Z1432,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z787,(R u95 Z1640 95),(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1070,(R u102 Z2040 102),Z3434⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2335,Z3706⟩,⟨Z639,Z1490,(R u55 Z2703 55),Z3898⟩,⟨Z816,Z1790,(R Z2962 u123 123),Z3973⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2089,Z3493⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R u82 Z1319 82),Z2435,Z3762⟩,⟨Z694,Z1536,Z2753,Z3917⟩,⟨(R u18 Z890 18),Z1872,(R (R Z3016 u106 106) u114 114),Z3991⟩⟩,⟨⟨⟨Z328,Z4091,Z328,Z328⟩,Z1182,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3575⟩,⟨Z531,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3820⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1595 95) 127),(R u63 (R u55 Z2820 55) 63),Z3938⟩,⟨Z962,(R u102 (R u98 Z1937 98) 102),(R (R Z3200 u61 61) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4017 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u102 (R u98 Z1950 98) 102),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z333,Z4101,Z333,Z333⟩,Z1202,Z2211,Z3593⟩,⟨Z548,Z1400,Z2597,Z3833⟩,⟨(R Z772 u111 111),Z1606,(R u55 Z2862 55),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),Z2011,Z3337⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,Z1229,Z2320,Z3639⟩,⟨Z621,Z1439,Z2668,Z3868⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),(R u102 Z2051 102),Z3452⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1283,(R Z2354 u38 38),Z3724⟩,⟨Z652,Z1504,(R u55 Z2716 55),Z3904⟩,⟨Z822,(R (R Z1796 u97 97) u100 100),Z2969,Z3979⟩⟩,⟨⟨⟨Z275,Z4073,Z275,Z275⟩,Z1156,(R (R Z2112 u97 97) u106 106),Z3510⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R u82 Z1334 82),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3769⟩,⟨Z719,Z1542,(R u102 Z2787 102),Z3924⟩,⟨(R u82 Z906 82),(R u102 Z1882 102),(R (R (R Z3094 u44 44) u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4022 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u55 Z1964 55),(R Z3228 u125 125)⟩,⟨⟨Z342,Z4106,Z342,Z342⟩,Z1214,(R u108 Z2259 108),Z3613⟩,⟨Z579,Z1406,Z2623,Z3841⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R u55 Z2869 55),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z2020,Z3384⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1248,(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2682,Z3876⟩,⟨Z796,Z1746,Z2946,Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2064,Z3463⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),(R u102 Z2363 102),Z3739⟩,⟨Z657,Z1513,Z2745,Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2990,Z3983⟩⟩,⟨⟨⟨Z300,Z4077,Z300,Z300⟩,Z1161,(R u34 Z2125 34),Z3546⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1349,(R (R Z2485 u111 111) u128 128),Z3794⟩,⟨Z723,Z1548,Z2794,Z3929⟩,⟨Z917,Z1892,(R (R Z3119 u123 123) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4026 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u55 Z1974 55),Z3319⟩,⟨⟨Z347,Z4111,Z347,Z347⟩,Z1218,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3617⟩,⟨Z593,Z1413,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z784,(R u95 Z1633 95),(R (R Z2906 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,Z1064,Z2031,Z3415⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2330,Z3697⟩,⟨Z633,Z1478,(R (R Z2699 u100 100) u114 114),Z3895⟩,⟨Z813,Z1763,(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2080,Z3488⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),(R u102 Z2370 102),Z3758⟩,⟨Z664,Z1529,(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2998,Z3987⟩⟩,⟨⟨⟨Z315,Z4083,Z315,Z315⟩,(R u95 Z1169 95),Z2170,Z3560⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3813⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R u63 (R u55 Z2811 55) 63),Z3935⟩,⟨Z952,(R Z1904 u97 97),Z3197,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4031 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨⟨Z363,Z4115,Z363,Z363⟩,Z1225,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨(R u108 Z607 108),Z1433,Z2647,Z3861⟩,⟨Z788,(R Z1658 u128 128),(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4049,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1074,(R u102 Z2041 102),Z3437⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,Z2339,Z3716⟩,⟨Z643,Z1500,(R u55 Z2704 55),(R Z3900 u23 23)⟩,⟨Z818,Z1791,(R (R Z2964 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2102,Z3495⟩,⟨⟨(R Z483 u2 2),Z4156,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1322 82),Z2450,Z3763⟩,⟨Z695,Z1538,(R Z2776 u38 38),Z3918⟩,⟨(R u18 Z894 18),(R Z1873 u38 38),(R (R Z3017 u106 106) u114 114),Z3993⟩⟩,⟨⟨⟨Z329,Z4093,Z329,Z329⟩,Z1196,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3578⟩,⟨Z532,Z1394,(R u34 (R u18 Z2557 18) 34),Z3821⟩,⟨Z755,(R u127 (R u95 Z1597 95) 127),(R u63 (R u55 Z2823 55) 63),Z3939⟩,⟨Z963,(R u102 (R u98 Z1938 98) 102),(R (R Z3201 u61 61) u64 64),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
