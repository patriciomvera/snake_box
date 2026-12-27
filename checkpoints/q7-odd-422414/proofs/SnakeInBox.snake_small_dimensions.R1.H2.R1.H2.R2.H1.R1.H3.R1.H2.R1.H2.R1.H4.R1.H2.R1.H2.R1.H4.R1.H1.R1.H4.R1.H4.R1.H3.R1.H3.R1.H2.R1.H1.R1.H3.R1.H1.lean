import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1433647) (lf 16711852185) (lf 3219847)) (node (lf 96217938911371) (lf 66524279136281) (lf 16242262243) (lf 126456320278586)) (node (lf 118209782145159) (lf 5436416071) (lf 7584210991) (lf 118209782145159)) (node (lf 123705863905425) (lf 114912858316945) (lf 8389615723) (lf 123705863905425))) (node (node (lf 11208417415) (lf 62125695688749) (lf 549490837760327706) (lf 117657945423896)) (node (lf 97317584773263) (lf 549471593488007194) (lf 66528037642343) (lf 126457662455886)) (node (lf 2080595979) (lf 113813212455051) (lf 1085497268139327664) (lf 2080595979)) (node (lf 127004935774343) (lf 8855446076609906933904) (lf 139104597410012) (lf 127004935774343))) (node (node (lf 11476787339) (lf 133602945179827) (lf 1008927826794610844) (lf 102265185058846)) (node (lf 14161207443) (lf 139100905906333) (lf 4501501009324950700074) (lf 128658296356966)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 68727597867123) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 6241820693) (lf 8658067569) (lf 15637881001))) (node (node (lf 1171471) (lf 16443187381) (lf 576514084926357584) (lf 136351119769646)) (node (lf 47830836371475) (lf 56630687899719) (lf 132507057873069) (lf 47830836371475)) (node (lf 53328528793629) (lf 936862535504150670) (lf 8121147447) (lf 53328528793629)) (node (lf 837765199746654346) (lf 14430134471) (lf 3309867) (lf 837765199746654346)))) (node (node (node (lf 1204363) (lf 495421800352890894) (lf 16711753881) (lf 102264245534736)) (node (lf 113810124955783) (lf 136901614297257) (lf 4353927054535982366758) (lf 136351925076026)) (node (lf 1253401) (lf 15638012103) (lf 7449927759) (lf 1253401)) (node (lf 160532187676712) (lf 132506252353743) (lf 1007731) (lf 160532187676712))) (node (node (lf 92919001325703) (lf 132503030849709) (lf 6510321741) (lf 136349643374616)) (node (lf 7674638256168252850316) (lf 12550824107) (lf 136904835915977) (lf 138552290541646)) (node (lf 102814874558611) (lf 113263389532298) (lf 4501537042520552914994) (lf 102814874558611)) (node (lf 819750800968704134) (lf 5839151123) (lf 1139544861982818492) (lf 819750800968704134))) (node (node (lf 13624500363) (lf 133603213598867) (lf 794719) (lf 123155906297886)) (node (lf 7748434236364146507923) (lf 1532079) (lf 130307900137643) (lf 138553901154406)) (node (lf 17044242358287) (lf 1695823) (lf 139104664576213) (lf 17044242358287)) (node (lf 58827831877675) (lf 1810645) (lf 8657969249) (lf 58827831877675))) (node (node (lf 25840603750411) (lf 1499191) (lf 576514084926259232) (lf 117659958689846)) (node (lf 87421443301523) (lf 118211393167559) (lf 139104396091597) (lf 87421443301523)) (node (lf 18143888220177) (lf 1712209) (lf 7986798679) (lf 18143888220177)) (node (lf 3288703019) (lf 118211594469526) (lf 3178821) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 11879702695) (lf 1117010369560772760) (lf 128652524994576)) (node (lf 7600842263877932630150) (lf 833265998702641304) (lf 128108608413863) (lf 1835104)) (node (lf 10268876937) (lf 1908937) (lf 132507057856721) (lf 10268876937)) (node (lf 12081004712) (lf 123709085556881) (lf 1007675) (lf 12081004712))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 139103322218709) (lf 102265050841116)) (node (lf 1812111379) (lf 68723570860077) (lf 136905372803241) (lf 136353804124246)) (node (lf 837755303000948874) (lf 6241787981) (lf 134706483585203) (lf 837755303000948874)) (node (lf 11879653543) (lf 118211795902611) (lf 1007735) (lf 11879653543))) (node (node (lf 112709673787531) (lf 1089973376486105234) (lf 778327) (lf 133051511095326)) (node (lf 99516339658901) (lf 1433759) (lf 129758144315562) (lf 138554169589866)) (node (lf 423355959239426062) (lf 4058707078566841499718) (lf 139104933028021) (lf 423355959239426062)) (node (lf 129204361732267) (lf 14832803989) (lf 3293443) (lf 129204361732267))) (node (node (lf 87420906365067) (lf 531454995955236886) (lf 123709823778976) (lf 131953610063926)) (node (lf 100615985504407) (lf 118210990497927) (lf 1135039063399416012) (lf 100615985504407)) (node (lf 88521357631633) (lf 62127843434513) (lf 4722911483303528562744) (lf 88521357631633)) (node (lf 15906218155) (lf 15101255881) (lf 3293523) (lf 15906218155)))) (node (node (node (lf 13355786375) (lf 96218744414351) (lf 6241804315) (lf 86871619387416)) (node (lf 44532435656719) (lf 33539064422427) (lf 1044962122311188646) (lf 1982578)) (node (lf 32437673631771) (lf 7181295691) (lf 132506990739664) (lf 32437673631771)) (node (lf 56628003266567) (lf 132505178546321) (lf 4722929499900524331068) (lf 56628003266567))) (node (node (lf 10403029131) (lf 63225878470707) (lf 139103322218653) (lf 128653330300956)) (node (lf 12013707411) (lf 103916399599773) (lf 1117020816129196200) (lf 131956428636256)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 134156727763122) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 117661972979858) (lf 974943) (lf 12416589993))) (node (node (lf 112710479126669) (lf 12685058227) (lf 6376054815) (lf 123156980039726)) (node (lf 30238650343447) (lf 1745097) (lf 68727060930667) (lf 138554706460786)) (node (lf 720663361889681550) (lf 114912858300559) (lf 1135043461982617780) (lf 720663361889681550)) (node (lf 102816082649227) (lf 531476438915366982) (lf 3195173) (lf 102816082649227))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 194621209395299) (lf 1523770)) (node (lf 118209782161559) (lf 127008023044231) (lf 1135039063399170220) (lf 118209782161559)) (node (lf 123705863954577) (lf 53331750363153) (lf 16712114361) (lf 123705863954577)) (node (lf 12684992653) (lf 14430052505) (lf 3342691) (lf 12684992653))))) (node (node (node (node (lf 141838208024582) (lf 495422350444281894) (lf 16711950537) (lf 83572547584016)) (node (lf 113810124955787) (lf 101717107974297) (lf 1892455) (lf 128655343566906)) (node (lf 6715326495144419672198) (lf 5436416009) (lf 7449960551) (lf 6715326495144419672198)) (node (lf 725166411895472272) (lf 123709085573321) (lf 1024123) (lf 725166411895472272))) (node (node (lf 13356032135) (lf 62125695688745) (lf 549490837089239066) (lf 123155503644696)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 136905372803303) (lf 128656685744206)) (node (lf 3959676955) (lf 129206375243915) (lf 1990771) (lf 3959676955)) (node (lf 127005875364007) (lf 1728595) (lf 139104597409980) (lf 127005875364007))) (node (node (lf 13624270987) (lf 133603213615283) (lf 1135030266232471708) (lf 1294366)) (node (lf 12013756563) (lf 851282596235411612) (lf 4501501009324950503466) (lf 131956831289446)) (node (lf 1302559) (lf 14832738445) (lf 139104933028083) (lf 1302559)) (node (lf 15637749897) (lf 1745107) (lf 8658067553) (lf 15637749897))) (node (node (lf 25840603766799) (lf 12685058197) (lf 436900847076114464) (lf 102266795671606)) (node (lf 30238650327047) (lf 56630687948871) (lf 139104127639757) (lf 30238650327047)) (node (lf 18144022437905) (lf 114363102478478) (lf 7986896999) (lf 18144022437905)) (node (lf 1053944578930204810) (lf 14430134423) (lf 3162419) (lf 1053944578930204810)))) (node (node (node (lf 9799024774) (lf 97318524510375) (lf 1117015867253227720) (lf 1179664)) (node (lf 113811198697607) (lf 136901614297241) (lf 4353927053985891008550) (lf 138550948364346)) (node (lf 252219172996694036) (lf 13490512009) (lf 7449927727) (lf 252219172996694036)) (node (lf 1417385) (lf 123709085573265) (lf 8255332411) (lf 1417385))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 8389402717) (lf 138548666662936)) (node (lf 7674638256168252850312) (lf 846779546229620890) (lf 136904835915945) (lf 123159664394326)) (node (lf 102814874558603) (lf 128656552321162) (lf 4501537041969656250418) (lf 102814874558603)) (node (lf 1035923583082487942) (lf 7718199315) (lf 1056891) (lf 1035923583082487942))) (node (node (lf 7453250302387237781643) (lf 837769598330101906) (lf 6510338135) (lf 126454441230366)) (node (lf 86321931657363) (lf 1532063) (lf 129758144512202) (lf 131957099724906)) (node (lf 3468132018089646800910) (lf 61028331806795) (lf 139104664576181) (lf 3468132018089646800910)) (node (lf 58827831894059) (lf 2007253) (lf 3162371) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 531455546046693414) (lf 15101305041) (lf 123157516910646)) (node (lf 100615582834835) (lf 127007486189767) (lf 139104396091565) (lf 100615582834835)) (node (lf 53328528777241) (lf 44535523123217) (lf 7986798647) (lf 53328528777241)) (node (lf 4094042157) (lf 15101255893) (lf 3162439) (lf 4094042157)))) (node (node (node (lf 4764917767) (lf 97318524477583) (lf 1117015867253129368) (lf 131951059927056)) (node (lf 7600842271574581174410) (lf 1116994424628740264) (lf 127008828350631) (lf 1884262)) (node (lf 12416393365) (lf 1646729) (lf 132507057856689) (lf 12416393365)) (node (lf 1368103) (lf 132505178579089) (lf 2072701) (lf 1368103))) (node (node (lf 1138699) (lf 797232803100295312) (lf 123709890928797) (lf 1277980)) (node (lf 5570224147) (lf 68723570860061) (lf 132506789159081) (lf 138552827412566)) (node (lf 837756402512576650) (lf 14027432139) (lf 133605898215603) (lf 837756402512576650)) (node (lf 12416524455) (lf 133604958691475) (lf 1007727) (lf 12416524455))) (node (node (lf 95118293049483) (lf 3825639475) (lf 778319) (lf 136350046027806)) (node (lf 117108525703317) (lf 102266796621982) (lf 1062978719843958954) (lf 136355548954736)) (node (lf 423355409148067854) (lf 4058707078566841499662) (lf 1135043461982863540) (lf 423355409148067854)) (node (lf 102815948431499) (lf 16443416725) (lf 3326211) (lf 102815948431499))) (node (node (lf 96216999387275) (lf 12416639155) (lf 1859683) (lf 133053121708086)) (node (lf 118208171548823) (lf 127008023109831) (lf 1135039063399415980) (lf 118208171548823)) (node (lf 123705863954589) (lf 62128917192781) (lf 576527280676700216) (lf 123705863954589)) (node (lf 12685025453) (lf 16711950551) (lf 3318163) (lf 12685025453)))) (node (node (node (lf 10134610055) (lf 11745452175) (lf 8255004699) (lf 100065759117336)) (node (lf 44533509529617) (lf 549472143847866410) (lf 127558852591782) (lf 2031736)) (node (lf 2080612379) (lf 5302214667) (lf 132506990739632) (lf 2080612379)) (node (lf 10847144912192706764806) (lf 132506252353681) (lf 139104664527069) (lf 10847144912192706764806))) (node (node (lf 11476770955) (lf 63225878437907) (lf 139103053717661) (lf 131951865233436)) (node (lf 14161191059) (lf 139100906021037) (lf 1117024664621220008) (lf 133055940280416)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 1099011914909499570) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 133055135768722) (lf 909407) (lf 11879653513))) (node (node (lf 112711552966797) (lf 12148170901) (lf 6375989279) (lf 126455514972206)) (node (lf 47830836387863) (lf 1745101) (lf 13429788193594314162220) (lf 138555109113976)) (node (lf 1318945) (lf 114912858267791) (lf 8121147507) (lf 1318945)) (node (lf 129205167055019) (lf 531476438915366934) (lf 3309861) (lf 129205167055019))) (node (node (lf 113809185431687) (lf 1515577) (lf 133606435250403) (lf 113262180548666)) (node (lf 118208171532435) (lf 963883583378350214) (lf 7584211051) (lf 118208171532435)) (node (lf 88521223381137) (lf 62128917192721) (lf 16712016057) (lf 88521223381137)) (node (lf 15906349229) (lf 16711868569) (lf 3178861) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 495422350444281870) (lf 15101141145) (lf 85771570872336)) (node (lf 113811198697611) (lf 136901614297269) (lf 4353927054535982596166) (lf 131953878499386)) (node (lf 7895918115861830975622) (lf 14027399367) (lf 7449960527) (lf 7895918115861830975622)) (node (lf 1008894837821472912) (lf 132505178595529) (lf 8389615675) (lf 1008894837821472912))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 1810525) (lf 126454038577176)) (node (lf 7674566190327676371080) (lf 12685107371) (lf 132506789404873) (lf 131955220676686)) (node (lf 87421711769747) (lf 129206509461643) (lf 4501537042520553046098) (lf 87421711769747)) (node (lf 127005338427527) (lf 5839167571) (lf 139104597278908) (lf 127005338427527))) (node (node (lf 11476885643) (lf 133602810945683) (lf 1135030266232406172) (lf 113260301500446)) (node (lf 14161240211) (lf 1135011022429913260) (lf 4501501008774590709802) (lf 133056342933606)) (node (lf 18144022454295) (lf 15906480269) (lf 136905641320661) (lf 18144022454295)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 8658034801) (lf 8560118009301034123400))) (node (node (lf 43432789811215) (lf 16443220149) (lf 576514084926357536) (lf 1490998)) (node (lf 47830836371463) (lf 56630151012359) (lf 139104127639725) (lf 47830836371463)) (node (lf 53328528793625) (lf 114363102445710) (lf 7986896983) (lf 53328528793625)) (node (lf 1053944579064422538) (lf 14430036119) (lf 3309875) (lf 1053944579064422538)))) (node (node (node (lf 1105927) (lf 11879702699) (lf 1008923978503880856) (lf 113259361976336)) (node (lf 113811198828687) (lf 136901614280857) (lf 128108608643271) (lf 1687630)) (node (lf 252219172996694024) (lf 1712329) (lf 7449731119) (lf 252219172996694024)) (node (lf 1482921) (lf 132505178595473) (lf 1007723) (lf 1482921))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 6510321693) (lf 86871887822876)) (node (lf 7674638256168252833928) (lf 1548349) (lf 128108608430249) (lf 126458199326806)) (node (lf 837756402579759250) (lf 128656686538890) (lf 134706483716307) (lf 837756402579759250)) (node (lf 1035927981128999046) (lf 12470512451469814947858) (lf 1056887) (lf 1035927981128999046))) (node (node (lf 86321394720907) (lf 1089973376620331187) (lf 6510338127) (lf 128653464518686)) (node (lf 99516339626131) (lf 1499311) (lf 129758144512170) (lf 133056611369066)) (node (lf 423355959239458838) (lf 44535523139599) (lf 134706483601589) (lf 423355959239458838)) (node (lf 58827831861259) (lf 1745045) (lf 3187075) (lf 58827831861259))) (node (node (lf 25840603750407) (lf 531455546046693398) (lf 15101304993) (lf 126456051843126)) (node (lf 118207768879251) (lf 113812943986823) (lf 132507057627309) (lf 118207768879251)) (node (lf 53328528777233) (lf 62128917192783) (lf 7986667575) (lf 53328528777233)) (node (lf 11879686315) (lf 16711868629) (lf 3342667) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 11879702671) (lf 1117015867118911640) (lf 138548129792016)) (node (lf 7600842271574581174406) (lf 1116994424494424216) (lf 127558852821190) (lf 1917034)) (node (lf 6789122479188201341064) (lf 1663051) (lf 132507057660081) (lf 6789122479188201341064)) (node (lf 56628003282983) (lf 132506252353737) (lf 4722929499901061333084) (lf 56628003282983))) (node (node (lf 1812062219) (lf 1080961229026328744) (lf 139103322218701) (lf 123155772080156)) (node (lf 3422773267) (lf 103916399665309) (lf 136904835670185) (lf 126458870415456)) (node (lf 121508719730843) (lf 14832738507) (lf 134156727894226) (lf 121508719730843)) (node (lf 11342766217) (lf 133605092909203) (lf 1007711) (lf 11342766217))) (node (node (lf 112710479093899) (lf 4094074931) (lf 778271) (lf 138549069316126)) (node (lf 954862087250813074) (lf 178126521466952) (lf 129207784521898) (lf 138554572243056)) (node (lf 10805829775) (lf 4058707078566841466894) (lf 1117027414004367540) (lf 10805829775)) (node (lf 129205167038635) (lf 1761367) (lf 3350935) (lf 129205167038635))) (node (node (lf 113809185431691) (lf 12282388647) (lf 63229100089443) (lf 136351656640566)) (node (lf 100615582834823) (lf 118211393151111) (lf 1080994218401956012) (lf 100615582834823)) (node (lf 88521357598865) (lf 53331750395921) (lf 576527280676601912) (lf 88521357598865)) (node (lf 11879686285) (lf 15101255833) (lf 3162467) (lf 11879686285)))) (node (node (node (lf 11208351879) (lf 792729753094504590) (lf 549490837760393290) (lf 102264782405656)) (node (lf 79724190736521) (lf 549472143847866394) (lf 127008761233574) (lf 2064508)) (node (lf 3959660571) (lf 12175328513094859710474) (lf 132506990543024) (lf 3959660571)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 139104664395965) (lf 127005338443943))) (node (node (lf 13624254603) (lf 11289920813158069854226) (lf 139103053652125) (lf 138548935098396)) (node (lf 10403111059) (lf 139100906021021) (lf 1925227) (lf 136354475212896)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 133605831098546) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 1744981) (lf 576527830432464990) (lf 15637815465))) (node (node (lf 774704907479523466) (lf 16443154611) (lf 1843297) (lf 128654538260526)) (node (lf 47832447000599) (lf 14228750536) (lf 139104396091627) (lf 47832447000599)) (node (lf 18144022470681) (lf 113813078204559) (lf 8121147495) (lf 18144022470681)) (node (lf 129204361715851) (lf 531476438915268630) (lf 3326245) (lf 129204361715851))) (node (node (lf 113810124972175) (lf 66524279136309) (lf 15705358563) (lf 117660227125306)) (node (lf 118209782145171) (lf 1035941177416278150) (lf 7584211047) (lf 118209782145171)) (node (lf 123705863938201) (lf 123709085573325) (lf 136905574121656) (lf 123705863938201)) (node (lf 15906218125) (lf 16711950549) (lf 3285391) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 495422350444249102) (lf 16711950489) (lf 86871082516496)) (node (lf 96217938911367) (lf 101717107875993) (lf 4353927054535982596134) (lf 133053390143546)) (node (lf 7896026202252887867526) (lf 1646791) (lf 7449960495) (lf 7896026202252887867526)) (node (lf 1008894837687255184) (lf 114912858284177) (lf 8255332459) (lf 1008894837687255184))) (node (node (lf 84122371432583) (lf 97318524526737) (lf 6510321749) (lf 128653061865496)) (node (lf 7674638247921714299016) (lf 103916399648939) (lf 132506789404841) (lf 136353267253326)) (node (lf 87421711769739) (lf 128656686547147) (lf 4501537042520553046066) (lf 87421711769739)) (node (lf 127005875298439) (lf 7718232147) (lf 139104060407996) (lf 127005875298439))) (node (node (lf 13624369291) (lf 133602945163411) (lf 1135028616360984732) (lf 117658348077086)) (node (lf 14161436819) (lf 1532087) (lf 130307900334283) (lf 136354877866086)) (node (lf 18144022421519) (lf 8707854109071898132620) (lf 136905641320629) (lf 18144022421519)) (node (lf 1400875) (lf 16443416787) (lf 8658034785) (lf 1400875))) (node (node (lf 43433863553039) (lf 16443154581) (lf 4722803383716721328160) (lf 113261912113206)) (node (lf 47832447049751) (lf 12027736546106405347334) (lf 130307900154029) (lf 47832447049751)) (node (lf 53328528793617) (lf 113813011087502) (lf 7986896951) (lf 53328528793617)) (node (lf 1417261) (lf 118211661586583) (lf 3350935) (lf 1417261)))) (node (node (node (lf 1006706695) (lf 97318524510351) (lf 1117015867253227672) (lf 123154966773776)) (node (lf 6420178585566483398790) (lf 136901614182553) (lf 128108608643239) (lf 1753174)) (node (lf 10268893321) (lf 15638077641) (lf 1974385) (lf 10268893321)) (node (lf 1482925) (lf 132506252353741) (lf 8255266875) (lf 1482925))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 8389369885) (lf 100066027552796)) (node (lf 1204243) (lf 68723570860085) (lf 136905372803273) (lf 133055269191766)) (node (lf 837756402579759242) (lf 1679437) (lf 134706483716275) (lf 837756402579759242)) (node (lf 3288670247) (lf 133605092925651) (lf 1056879) (lf 3288670247))) (node (node (lf 95117487743115) (lf 1089971177462849682) (lf 6510338079) (lf 131951999451166)) (node (lf 117108525670547) (lf 1499295) (lf 1062978719843958954) (lf 136355146301546)) (node (lf 423355959239458830) (lf 61028197556239) (lf 139104933028053) (lf 423355959239458830)) (node (lf 10994736881380184383498) (lf 16443482325) (lf 3260675) (lf 10994736881380184383498))) (node (node (lf 43433863667727) (lf 531455546046595094) (lf 15101206689) (lf 128655075131446)) (node (lf 87421443301511) (lf 127008023060679) (lf 139104127393965) (lf 87421443301511)) (node (lf 53328528744465) (lf 53331750412305) (lf 576527280676700264) (lf 53328528744465)) (node (lf 12684992683) (lf 14430150809) (lf 3277139) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 11745452199) (lf 8255152211) (lf 85772107743256)) (node (lf 7600842271574514024582) (lf 1531963) (lf 127558852821158) (lf 1966192)) (node (lf 1269787) (lf 5302231115) (lf 132506789224625) (lf 1269787)) (node (lf 56628540203047) (lf 123709085524113) (lf 4722929499901061201980) (lf 56628540203047))) (node (node (lf 9597722763) (lf 1466419) (lf 123709890863261) (lf 126454307012636)) (node (lf 10403094675) (lf 139100906021045) (lf 1080992019110232232) (lf 128657893703776)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 134156727894194) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 133055269994707) (lf 974959) (lf 15637749927))) (node (node (lf 95118293082253) (lf 12416622771) (lf 6376054863) (lf 1425454)) (node (lf 1237015) (lf 1679561) (lf 1941613) (lf 136355683172466)) (node (lf 10671579279) (lf 4058707078016750108686) (lf 1135041812513849524) (lf 10671579279)) (node (lf 129204227498123) (lf 65426781003799) (lf 3178789) (lf 129204227498123))) (node (node (lf 87420906365063) (lf 12282290327) (lf 194621209362531) (lf 138550679928886)) (node (lf 118207768879239) (lf 127007486173319) (lf 1135037413930401964) (lf 118207768879239)) (node (lf 123705863954585) (lf 62128917192777) (lf 16712114409) (lf 123705863954585)) (node (lf 15906250925) (lf 16711868617) (lf 3309923) (lf 15906250925)))) (node (node (node (lf 13355835527) (lf 1450033) (lf 549490837760393242) (lf 1245208)) (node (lf 97316511015053) (lf 549472143847800858) (lf 1908841) (lf 123159127523406)) (node (lf 2080595987) (lf 129206509478091) (lf 132506722107568) (lf 2080595987)) (node (lf 127005875314855) (lf 8855446076609906966672) (lf 139104127525053) (lf 127005875314855))) (node (node (lf 10403045515) (lf 11289920815357093109778) (lf 1135030266232471756) (lf 100066161770526)) (node (lf 12013723795) (lf 139100905971869) (lf 4501501009324950700106) (lf 138553498501216)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 2007157) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 6241820755) (lf 8658067577) (lf 12416524425))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 53332555735073) (lf 131953073193006)) (node (lf 30238650327059) (lf 1630279) (lf 132507057873101) (lf 30238650327059)) (node (lf 18144022470673) (lf 114363102478534) (lf 8121147479) (lf 18144022470673)) (node (lf 129205167022219) (lf 4353854987594686316566) (lf 3211559) (lf 129205167022219))) (node (node (lf 113811198713999) (lf 66524279136297) (lf 16242229475) (lf 123157785346106)) (node (lf 118208171532423) (lf 1035945575462789254) (lf 7584211023) (lf 118208171532423)) (node (lf 123705863938193) (lf 132505178595533) (lf 8389615731) (lf 123705863938193)) (node (lf 8707709976289488486540) (lf 15101239449) (lf 3187075) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7630582250cad 0x1b7e27e84ff0d41 0xd8a370c30d05b9 0x196a371c367060a) (w 0x197a32dc6c30a02 0x196e32d84fd0a16 0x532372c0630409 0x10404746e78246)) (q (w 0x1bae1c083628dd3 0x48c33f46ed80fe 0x1bc623d84948ddf 0x16f2379c3f905b9) (w 0x6dc25d46f589fa 0x1b8619986e08def 0xe1c16e46f986ca 0x65c10146fb8702))) (q (q (w 0x1bfe29684ca8dfb 0x11a21c3c38706c9 0x1ab2380c37b02de 0x1b0a381c55d0abe) (w 0x1ac2382c4fb0a06 0x1c0e38186c70ad2 0x19d2383c123029d 0x19a2384c55f0ada)) (q (w 0x1c2638486b10ac2 0x19b237cc6f906cd 0x1b1a385c55d0ac2 0x1c2e38586750ad6) (w 0x2a386c1cb0409 0xe2c1b2470f8492 0x175c2ff85e28e23 0x156211ec189047a)))) (q (q (q (w 0x5c01845e384c2 0x1c5625085748e27 0x1c5e0b280d902a1 0x146238cc2570495) (w 0xf0c370471b89ba 0x1c7e2a185388e3b 0x1a2a390c2870229 0xbcc1af47238b06)) (q (w 0x10d41be84708e4b 0x1c9e20283ff05ba 0x1ca621a843105b9 0x4b2379c3ef0de5) (w 0xb72096c12f0012 0x1cae346812f86fa 0x1cb635385610ccd 0x1cbe347856d0cc9))) (q (q (w 0x1cc631f856d0c8d 0x81a399c56d0ced 0x15fc2cb47358a02 0x1cde2f482d48b2f) (w 0x1ce633e855f0d11 0x1cee1fa84070e11 0x194e31f85610ca5 0x1cf634b84ff0d19)) (q (w 0x17560c485d50bb9 0x177634680830015 0x1a620edc1db09a1 0x1a6a39fc69b0ab6) (w 0x1d0e33287418ac2 0x1d1633585610d79 0x1d1e34785650d31 0x13323a4c5430a6d))))) (q (q (q (q (w 0xe54394474b88f6 0x1d3e2df869a8e9b 0x1a6a3a8c3a7083d 0x16fc35e47538b8a) (w 0x13a428e47558b86 0x1a442e3869a8eaf 0x674253849a8eb3 0xd7c021808e8eb7)) (q (w 0xcd416e475d86ca 0x1a0a3afc47106be 0x1d7a3b0c58d0b22 0x13ec326475f86fa) (w 0x68c24d47638c9e 0x1d9e286868c8ecb 0x139c26747698cae 0x4fa267c31f03a2))) (q (q (w 0x1462273c43d0582 0x6dc28f476b89da 0xc3c25c476d8362 0x1b2a3b7c51d0a36) (w 0x1aba3b8c50309fa 0x147a3b9c5690ac6 0x197a3bac30d0622 0x197232fc6cb0a0e)) (q (w 0x197632f850109f6 0x196432fc5070d6d 0x18d421786be8cb3 0x7bc0fd84d08eef) (w 0x1dee17b83648ef3 0xa723bec1cb053d 0x104051477f8472 0xcf427b47818076)))) (q (q (q (w 0x1e1628f851b0f07 0x1e1e0c5818f0525 0x8123c4c1b90465 0x3ec005478b843e) (w 0xda41b2478d81fe 0x1e460e582088f1f 0x175c3c9c5ff0b95 0x9ba3cac1890006)) (q (w 0xc4c017479781b2 0x1e6618a84be805f 0x172e2e685cb0005 0x15ca2e6c30505fd) (w 0x13642cc479b8502 0x14a62a085288f3b 0xd8a3cfc28104dd 0x9ba2e6c3670b9a))) (q (q (w 0x72c33047a18326 0xe1416e46618d12 0x1e960cb82088f47 0x1e9e022804709a9) (w 0x1ea6020804309a9 0x13323d5c197040d 0x8e413547ad89ba 0x1ebe26e85a084d7)) (q (w 0x9b23d8c3cb0aa9 0x16823d9c28101b2 0x12fa3dac5a704ca 0xe141b247b789ae) (w 0x1eee25285188f73 0x1a3a3dec3cf0b4d 0xc1c16e47bf88a2 0xa06140869a8f83)))))) (q (q (q (q (q (w 0xacc26b85a70d39 0x1f0e14f84c3055a 0xfa417483eb05b9 0x1f1e22a86428f8b) (w 0x1f143e4c3c305b9 0xbcc1b347cb87e2 0x1a341c1872a8f9b 0x1f3e01f83628e57)) (q (w 0x18ca3e8c2e905b9 0xfac39547d38566 0x1f5e1e482dc8fab 0x1a423ecc33b061a) (w 0x2341b147db8892 0x1f7e229868c8fbb 0x17723f0c2e906bd 0xb722eec68d0112))) (q (q (w 0xc1c17e47e387e2 0x16ec2da87c28fcb 0x14740de84b88b6b 0xf2c16e44b98a32) (w 0x1f9e023832a8f87 0x1a543f383350b69 0x18cc33c8117062a 0x1fa618f87de8fcf)) (q (w 0x1a3c3f1c3eb0fc5 0x1a3422684570d22 0x1a3c3e586908fd7 0x1fa43f584510892) (w 0x1fae168812c8fd3 0x195a3f6c1f30585 0x1a543f381cb0fd6 0xfa23f3c6790fd2)))) (q (q (q (w 0x5cc23847eb85ea 0x1a443f8c6430fdf 0x112422a83350666 0x1fa63f480470656) (w 0x1f9c22a82cb0c85 0x100c16e47e78fd2 0x1a540e585b48fd3 0x18cc19a831f023a)) (q (w 0x5cc3e586790cae 0x190c0ac82cb05a2 0x112422a868f0d22 0x1f9c229868d08a2) (w 0x5543af45b5862a 0x190c1ae82d705b6 0x1a3c3e585b508aa 0xa522dac7db08a2))) (q (q (w 0x16d43ef42958316 0x1d7e26a86948b6b 0xd7a3efc1cb0cf1 0xd9c2ee83b10e56) (w 0x114434784490d22 0x190c229868d0b6a 0x114434783e908aa 0x1fce1e282dc8fcf)) (q (w 0x16d4238815506c5 0x115432184530d1a 0x11cc26686948feb 0x82424581c70396) (w 0x1f8c1a085bb0b72 0x19e43328061032e 0xb7c16582cf06c6 0x190c3ee86570fce))))) (q (q (q (q (w 0x1a34392869308aa 0x16d4228868f08a6 0x72c3af45b98fea 0x19940cb8203038e) (w 0xb3c33c86570dba 0xebc23f82cb05a2 0x16ec17987c50d26 0xdf43f3872b0b6a)) (q (w 0x1a341c486970716 0x1f1c22987bf0b72 0x65c24345b58fb6 0x16ee12b82908b73) (w 0xf943f1832106c1 0x1e3422486910d1a 0x190c07d84530bba 0x1a443ea85b508aa))) (q (q (w 0x12fa2dac4530892 0x16d43df472b88e6 0x1d7e1c1812e8b6b 0x17a23dfc38906bd) (w 0xb5616a80030f26 0x16742f4c2650ab1 0x1e4e1ca82dc8b3b 0x16823e3c30d08e1)) (q (w 0x170c34e47d58796 0x110c16d84448fb7 0x11161bd84688887 0x20c0ac804706cd) (w 0x1fd61e785348fcf 0x5323fbc30707d1 0x16f23fcc45901b6 0x170c2de47fb8ab6)))) (q (q (q (w 0xc1424d47fd8892 0x11ec29a47ff861e 0x200e0fd85a09003 0xd4a402c34109ed) (w 0x12fa403c4ff06da 0x20262c084fb09b2 0x6600c830b0061 0x1082185c4a30a3d)) (q (w 0xe9416a480b8246 0xffc16e43a58752 0xff43f443a9880a 0x1e4e1c787928fd3) (w 0x163418c811b0841 0x14640fb8804901b 0xc6426248058a3e 0x2046032814e901f))) (q (q (w 0x180e301815f0c2d 0x1d7230bc2f307d1 0x1f3a409c365003a 0x179c2f647cf808e) (w 0xc76001831d0ba6 0x132a2e9c55d0b79 0xd922f3c31f09c6 0x3741ee45ed80fa)) (q (w 0x205e08d814c902b 0x2066032836f06a5 0x1fe240dc0e707b9 0x39c0a6481d82ca) (w 0x67c2538496903f 0x208e21584649043 0x16f2412c0270229 0x240f048278b06))))))) (q (q (q (q (q (q (w 0xd7a415c24b1053 0xe24416c363003e 0x20c60ad8470905f 0xbfa419c5c10b79) (w 0x118241ac35f105a 0x15ac2de48378892 0x20ee1b684609073 0xf6241ec123083d)) (q (w 0x11542de483f85c6 0x12ac0cf84969083 0x151c12085369087 0x211e1e183b8908b) (w 0x212624b802305f5 0xbdc24e484b892a 0x125437b849c909b 0x213e2a185a08def))) (q (q (w 0x1182150c1230541 0x3640a64851884a 0x215618f883490a7 0x12da42bc2dd0ebe) (w 0x90429c4859836e 0xa2c206485b8a8e 0xfa407c841490bb 0x21062c1884081f3)) (q (w 0x14d429e825d0ab1 0x15742e2856e90bf 0xdfc25c48618942 0x2196215846690c7) (w 0x9b2433c1ed0a39 0x1644405486981ce 0x164408e84209017 0x132c024832890d7)))) (q (q (q (w 0x10c42d0486d899a 0x11c2438c54910df 0x1ca42d048738792 0x21de0f781e090eb) (w 0x128c28c4879854e 0x6d60da871290f7 0x1c5a2cec3cf0b39 0x16c2734713889e)) (q (w 0x139e22a86e680b7 0x1112380c5c90e01 0x160c3fe44458b92 0x1ff62c1841c8e2f) (w 0x208a408c45b1021 0x113c0a648238892 0x21fe224841e90fb 0x1c5240dc56d1035))) (q (q (w 0x15b42de47158b8e 0x17462e880029103 0x622001c5cf0005 0x17640c445cf8bae) (w 0x6262ed81888baf 0x17aa2ecc5ff0be9 0x18042eb45db8bfe 0xe2fe80028baf)) (q (w 0x17422f5c5f30be1 0x116440f45d18be6 0x17ce22688068be3 0x20422fac4551015) (w 0x170c41145fd82ce 0x180622c881a8bff 0x1c522e1c5c31081 0x15b440a47158aba))))) (q (q (q (q (w 0x202e16f835e900f 0xee240ac3f30971 0x206e063800b05f2 0x1fe240fc5030b79) (w 0x16342de48418246 0xee406385369107 0x221e1a0851c910b 0x130a444c4e90971)) (q (w 0xc6421142998532 0x17962e885e49117 0x14f23fac3c50fe9 0x20221e3c537078e) (w 0x141444148098632 0x223e021832a911b 0x13da448c36506be 0x13de28c851f03ee))) (q (q (w 0x224e2d281fb09e9 0x3041dc486f90de 0xe440bf84708183 0xe8c29c4895886e) (w 0x135c3954897846e 0x226e08d87f89133 0x54244ec4a31009 0x7cc119489f81ce)) (q (w 0x146428e85a7094e 0xbe41f448a189d2 0x1d462c487509147 0x1ff2452c4ff0b79) (w 0x47420f47fd8632 0x1417f8364914f 0x22ae19588a98086 0xaf42d248ad906a)))) (q (q (q (w 0x13540f884f8915f 0x22ce29f85249163 0x20fa45ac4dd10d9 0x1504430483f874e) (w 0x196032814a916f 0x52e282831906a1 0x168245cc0db02a1 0x107a449c54f1126)) (q (w 0x169a45dc11b085e 0x9942aa48bd84ca 0x230600f83e8917f 0x22fe2d088bf0b4d) (w 0x642461c3350995 0x64c24b48c583e6 0x10ec21e82dc918f 0x1f561e487d49193))) (q (q (w 0x15042ca48cb917e 0x233625284948b2b 0x1462293c4730a4d 0x146a467c309060a) (w 0x17da468c51d061e 0x17ae23b83ad0bd6 0x217a469c3110a31 0x11ec26548d588f6)) (q (w 0x23661d7853491af 0x236246dc19f0935 0x152c29b48d98a92 0x3dc1f448dd8482) (w 0x238619c80a491bf 0x712451c1011145 0xc2424b41c58056 0xdb423448e3893a)))))) (q (q (q (q (q (w 0x137437f87ae91cb 0x235c19a886c8dff 0xc4438d48e788f6 0xdb442848e9861a) (w 0x152c121853690a3 0x3dc076800a91d7 0x23be3c9847091db 0x13e2478c3070de1)) (q (w 0x23ce26a84cb03aa 0x13da47ac3eb11dd 0x22fa47bc2d7094a 0xc641a948bf89d2) (w 0x23ee20082dc91f3 0x6a247ec36d08cd 0x13a42d048ff8046 0x125c47f84949203))) (q (q (w 0x240e26f84ca91ff 0xb72482c4af05b9 0x1252483c3f707da 0xc1c42549098952) (w 0x102447d490b892a 0x243626f851891f7 0x15f2487c119053d 0x169a488c551050a)) (q (w 0x245627289138582 0x204248bc1ed0465 0x1e4c38d49198246 0xafc16081909237) (w 0x20fe2b1883e923b 0x1482486c7931219 0xc3447b491f845e 0x248e06b887c9243)))) (q (q (q (w 0x24962a382430a71 0x168a493c0570145 0x13a4427492989d6 0x221429a492b85ba) (w 0x202e18a880a910b 0x1252496c3d9083a 0xe9c1ec492f85e6 0xd7c18388349263)) (q (w 0x24d63ec85a09267 0x78249bc31f05b9 0x1d4005493983e2 0x224e44982dc9277) (w 0xb9a40fc587103d 0x4e1ed83d90026 0xd8a173c3a71259 0xc9426a892d8082))) (q (q (w 0x23a43ea840a927b 0x15fc2ca493f89ba 0x240e18f89028b2b 0x165a173c58905cd) (w 0xb6422045978a82 0x250e00e81a89283 0x1bda4a2c3350fad 0xc941b149478622)) (q (w 0x252e2a285349293 0x1462375c31f0dd5 0x128c392894d866e 0xc7c1af494f86fe) (w 0x1e8e1bf87a292a3 0x1f824a9c4af09ed 0xb5c42a47e1870a 0x25563ea82dc90ab))))) (q (q (q (q (w 0x147a4abc4dd11d2 0x223c1b249598372 0x102a447c2f30e4a 0x139a4adc2d705b6) (w 0xba4448495d81ce 0x964125495f85ae 0x13de4a684f692c3 0x1fca4a6c4dd11a1)) (q (w 0xbdc24d47f3866a 0xf0c1dd4963834e 0x259e0d8849a92cb 0x25a606280bd0c2d) (w 0x22fa4a3c9470929 0xbac48448bf85b6 0x25ae0d881a89213 0x6424b6c33d05b9))) (q (q (w 0xa242be496f836e 0x11dc26249718956 0x25d6176836492e7 0x5624bbc3a707b5) (w 0xe043794979824a 0x159406d897692f7 0xc1c474889092fb 0xf2c2be497f85ae)) (q (w 0x260e20187289303 0x15dc2d0498588e2 0xb741a08518930f 0x13a44c385189313) (w 0x15f41e58556930f 0x263623984869317 0x263e18881bd0975 0x2a4c8c47b0ded)))) (q (q (q (w 0x11ec26a4993824a 0xd9c1c0832a932b 0xbd41e186f8932f 0x16043ce49998fd6) (w 0x47c09085d08f3b 0x10dc21982dc823f 0x1d5e1c987569337 0x126a376c31f0dd9)) (q (w 0x84c4b5499d8422 0xf0c29a499f803a 0x268e23d89a18796 0x14ea4d2c2590b49) (w 0xafc2d2453b848a 0xff448687e8934f 0x26ae0ce84969353 0x3024d6c08d06c9))) (q (q (w 0xccc19540c18786 0x103c16c8412935f 0x104e1c58470881f 0x29405481bb0031) (w 0x4f405b81409363 0x6b60db81ac816f 0x22c646b847b1161 0x14da4d9c31105b9)) (q (w 0x14724dac2430a8e 0x15944bb49b783e6 0x4ec0fc805e92ef 0xc64210405f8272) (w 0x26ee22a814e9373 0xbac16e49bd8236 0x27060e584c0937f 0x270e17a807b06c9)))))))) (q (q (q (q (q (q (q (w 0x126a02ec1f500b9 0x72c26247a18f42 0x62c114876e938b 0x22ce45985a0938f) (w 0x2a4e4c3330739 0x97412549cb817e 0xd924e6c53d0a6a 0x1c741b249af935e)) (q (w 0x273e3f283e88e3b 0x6a24e8c19304e1 0x274e24a849d036e 0x1faa4eac12702b1) (w 0xe3430749d78786 0x131618a84c493b3 0x132a4edc0890ef5 0x126a49cc4d51272))) (q (q (w 0xbcc24e49dd8622 0x278617989d293bf 0x6560cc81950f29 0x11020ccc4730915) (w 0x1e562d285a30682 0xbcc3e6871d0c2d 0xf0c1f086f88e3b 0x12260cb848893c7)) (q (w 0xa6a4f2c067040d 0x7c3f2429b8396 0x7c24e47e587d2 0xd7449c49e7803a) (w 0x27ae3ba82dc93d3 0x41e0028009020d 0x1ee24f6c1930405 0x128c24b42ed85da)))) (q (q (q (w 0x23fc0d989808f73 0x10dc2384981892e 0xffc1d4875f13df 0x1e7e06e879e93e3) (w 0x27724f9c94508e1 0xbac39449f585d6 0x41e167810693ef 0x146217fc30705fd)) (q (w 0x241c44249f9895e 0x26cc2be49fb8a86 0xa9c12549b38e32 0x168c19a825909a6) (w 0x27ea153c4e30b42 0x14d406382a71342 0x13e2153c5430a6e 0xa440c581b90a3e))) (q (q (w 0xb7437083110afa 0x26d426684d511f6 0x31c15389b30552 0x134e4d085370a6a) (w 0x26ce266833709a9 0x24f44e983e105f5 0x12724fdc00503ba 0x78400581a51036)) (q (w 0x31c154824b031e 0xcf426f84b713f6 0xaa4125818d05ae 0x12da40dc0c71366) (w 0x83410b851d093a 0xccc44281e107c2 0x15f440d84cb0646 0x92c38c818d031e))))) (q (q (q (q (w 0x134c16b89b30552 0x268429b8535018e 0x19c0378606896f 0x1914031860c89a7) (w 0x17fc35444d389a6 0x23962e488e49037 0xf6a4fdc06f02a1 0x182a4fec0e70ada)) (q (w 0x27fe348864302ce 0x190a500c4e10999 0x178a501c68d00de 0x119a2f1c537078e) (w 0x11ec24e4a0586de 0x1a4c171868e940f 0x282e23d84969413 0x271a3dec7bd0aa9))) (q (q (w 0x13942664a0d89d6 0x154a508c1d1141f 0xdec35245538f7a 0x10b431e47bd86de) (w 0x1c5434b463d8856 0x284e3c9851e8e2b 0x285633f842d0c61 0x273a50bc4dd0a35)) (q (w 0x10ac43f49cf876a 0x286e1d882dc9433 0xe9250ec5430b45 0x13d218bc31b062e) (w 0xdec432431b8682 0xb5c16c844689eb 0x18f631e877690cb 0x1692260c4730981)))) (q (q (q (w 0xb7218dc5a30636 0x11021cbc391072e 0xf3c464833b0e52 0x287e0e88a008eef) (w 0x21662be831110b1 0xe7e1cf82d70741 0x19521d0c2db0739 0x8c40c84a218b06)) (q (w 0x23da512c22f1447 0x1eba47bc2d90f26 0x169a45ec4dd117a 0x146a3bbc5a30eee) (w 0x114c47c4a278946 0x229e2c888a691f3 0x28a62a882b70b45 0x13122cdc59b0a31))) (q (q (w 0xe9c29544c58396 0x28b62a885a09457 0x12ea517c39905b9 0x15ee2bd81c10622) (w 0xf62478c31111e1 0x12ac24b4a3188a2 0x74425d88fe9467 0x1c1dc41d18316)) (q (w 0x90425b4a3585f6 0x129416e4a378a6e 0xb1c0f04a3989be 0x12a416e4a3b8346) (w 0xe2c03f83628953 0x1afc2e386da947b 0x1f6c34847558eaa 0x232416085a88fb7)))))) (q (q (q (q (q (w 0xc3e18784ba947f 0x134a520c2d70751 0x1e12521c3890736 0x5744294a458962) (w 0x291e02c86f290a7 0x169a524c54b134d 0x141c3864a4b89c6 0x169419e87c28e1b)) (q (w 0x1f0e18687d90eee 0x293616b82db0819 0x27e2060c3e30181 0x16fc2cb49f9870a) (w 0x1e762e0879c8b2f 0x25da4fec45913f9 0x114c4064a4f88a2 0x22ee22a88ba901b))) (q (q (w 0x20fa383c4550e0d 0x1594498483f88a6 0x226e0ae889a9263 0x227a4bfc30d12fd) (w 0x1134472489f88b2 0x23f62e488fc91cb 0x201a4e0c58f1381 0x11443a8444b8896)) (q (w 0x1e6e2b6879a8ea3 0x1fea403c18b1489 0x172445247fb8b7e 0x29162288422914b) (w 0x25f2528c44908cd 0x116445c497d88aa 0x22e651d827888b3 0x20ca51dc50511f1)))) (q (q (q (w 0x115c1ec483389f6 0x294e2e3846887b3 0x1192032c45700c9 0x1404a44578892) (w 0x160c45d40938126 0x22ee2288930812b 0x270247ec44d11f9 0x15fc3fd49318a0e)) (q (w 0x2706282880e8ff7 0x2232226c44d1149 0x1604419488d88a6 0x207e2b1881e9067) (w 0x14da173c45105cd 0x2302452c3c70ab2 0x8b4509401b8036 0x1bc423d88489183))) (q (q (w 0x8c24881ac9093 0x29561598596835b 0x291252bc3330651 0x18ca52cc363062a) (w 0x238c25d416b82d6 0x1240f04a5b892e 0xbb252ec4cd0996 0xb841d242ed8112)) (q (w 0xe96132857c85c3 0x297e30783710d3d 0x1732530c3a71489 0x1aaa531c005064a) (w 0x165a355c6bb149e 0x154c49446bb885e 0x10dc3f1492989d6 0x299e06e8a4e94cb))))) (q (q (q (q (w 0x1e72534c46f1265 0x10ac3ce442f885e 0x154e2a985a294d7 0x29b61f483070fad) (w 0x29be14282890321 0x260625189810f81 0x1692538c3f10e51 0x141c36048039006)) (q (w 0x11d44984a738a16 0x29de25188fe94eb 0x130a53cc5430af9 0x130e2c781cb0a0e) (w 0xa7a53dc3190d3d 0x162c3bf4a7d8b1e 0x29fe18c85f48eff 0x161e2c585870d05))) (q (q (w 0x188607380d90c41 0x2a0611c856704d9 0x9aa541c5c708cd 0x48c316426b8ace) (w 0x46c3184a85823a 0x190406d867c950f 0x36c334467d8c3a 0x26f230dc6210c36)) (q (w 0x1c32310c63100c6 0x59c3834a8980c6 0xe3428f416780c6 0x2a3622d83569517) (w 0x214a547c0e704dd 0x75450748538232 0x17e423c8486941f 0x1f6c2a8875888f3)))) (q (q (q (w 0x17e6037869e890f 0x4ec09b8059087d 0x2a4e36e86969523 0x1c3433781970d81) (w 0x141c3514207840e 0x13644984a958a1a 0x2940dd8234952f 0xf2c2084a998152)) (q (w 0xa560c782949537 0x2a254ec5910841 0x4f20fec1fd03ee 0x18c0a74a9f884a) (w 0x184383414f8246 0x21360d2884c9543 0x175613f827d0ba9 0x1dea551c06106c9))) (q (q (w 0x6c447f4aa580f6 0x2aa6251857c954f 0x11ec519c19d1465 0x2ab618f84d09557) (w 0x8541b14aaf89be 0x14f41e383b89563 0x13d62e084f49567 0x172a217c2b3085d)) (q (w 0xdf41d44ab581c6 0x113e22786e6956f 0x23ea373c4a7142d 0x10244644ab98682) (w 0x2af61fe88ee9577 0xe5a55fc3cd0281 0x1692560c47107fe 0xc642614ac38a86))))))) (q (q (q (q (q (q (w 0x2602563c4d9158b 0x260623d86f11206 0xb72564c31f06c5 0x2b2e28e87750682) (w 0xb72566c87311de 0x37c55a4acf91e2 0x2b4644a87e8956b 0x11c4569c4370fd1)) (q (w 0x2b5e037820895ab 0x24d456cc54f0f45 0xa9a56dc4dd10f6 0x1ffc3dd42a788f6) (w 0x11e62ea84788fff 0x174603680690ba1 0x16922eac0c70495 0x137428e4add8a92))) (q (q (w 0x5e41cd847095bf 0x2b8e21c85a695c3 0x2b2a323c61b0c8d 0xe2428f4acb8792) (w 0x7b40fb84d095cb 0x147c276890495cf 0xe4c51749058a3a 0x2a2482c905145f)) (q (w 0x97c2d14ae980ae 0x156c357426184c2 0x2b0c18888c88d5f 0x11ec46e4aeb94f2) (w 0x12941cc851e95db 0xc6e2a8831a95df 0x26a2578c06f0e0d 0x5fc56a4af38946)))) (q (q (q (w 0x12cc16e4af58716 0x1e663cc89328967 0x2b52560c1811581 0x1b0256ac4330f26) (w 0x1a72382c7050ee2 0x159436b47718bfe 0x179411f4af78abe 0x17962538a8a847f)) (q (w 0x19ba05ac0b5047d 0x15b4434423f913e 0x7ec0f98a2690d3 0x195c501815095f3) (w 0x13ec3524afb8c86 0xdb43094afd8a0a 0x1b62306c7bd0c1a 0x1a82309c5830b12))) (q (q (w 0x19b236cc50d0a16 0x10323dec56d0ad2 0x2bfe2be83c90622 0xe3425882310a3d) (w 0x2c0e472868c9603 0x1862140c2810c3d 0x2c161ea861b01ba 0x2802583c5ff0ced)) (q (w 0x128c4c04a0183aa 0x2c262a188849303 0x1b32556c4e31559 0x132a366c5890b1a) (w 0x142c3d54b0b926e 0x2c3621684568f57 0x11940a6841907b5 0x143428086a48833))))) (q (q (q (q (w 0x1a34033860a961f 0x170e2b585c29623 0x1852589c88d0c99 0x10ac32a4b158856) (w 0x17ee2e585fa962f 0x1222541c36f1505 0x2574321448985c6 0x2c6e0d8851a9633)) (q (w 0x19e43218a030e0d 0x2ba61178ae8963b 0x64258fc481092d 0x1c0994b2184ba) (w 0x34408a4b23800a 0x18863108608964b 0x147a330c6610d9d 0x8c42f24b27894e))) (q (q (w 0x28ee1b48a3a8bcb 0x1ac2441c5071105 0x2a357caf70d5e 0x1b42358c47d034e) (w 0x16f257bc5830b1a 0x1f6409c4b29952a 0x1ace39986b29657 0x1ef4356856b0cd1)) (q (w 0xa3c255857c8cd3 0x1ab42b286c4851f 0x34c0a046ad8ee6 0x1dce26f887a8e67) (w 0x2a23dec2391455 0x16f2515c21f00c2 0xb841ee4b2d8e86 0x18ca170c56907b6)))) (q (q (q (w 0x72c1504b2f82c2 0x2cc621686328543 0x1dca599c4e910f5 0x1dce20088fb0f46) (w 0xe9c5278145083d 0x2cd62c58678883f 0x6f40f6c1ed0321 0x159c2b1866c966f)) (q (w 0x19340a786108cdb 0x1c2c2de414f8d06 0x2cee2c686ce9673 0x1a0a59ec1a914b5) (w 0x160434545858b0a 0xf0c2054b3f8b1e 0x1a140e586ca8817 0x19dc2b086da9683))) (q (q (w 0x19462c586508db7 0x1a22391c5910e45 0x1a1a5a1c6630ac2 0x187a343c5890b22) (w 0x15843694b4582ca 0x36c20c46718ce2 0x2d1e03784588833 0x19e24dcc58d1371)) (q (w 0x7c446b4b498e0e 0x23f434b4b4b932a 0x161659f858491fb 0x29e44d084b50819) (w 0x2d3626e8a5c896b 0x161659f85850da1 0x1a2a59fc3350095 0xcdc28e4b4f8246)))))) (q (q (q (q (q (w 0x10fa5a8c88f0e4a 0x15743444b538676 0xb6c20a4b558d02 0x3f4080800a96af) (w 0x156c2ae86c496b3 0x1b1c2b186d68d8b 0x77c26a46c58d8a 0x2d6e2c8867a8d8f)) (q (w 0x1be242cc54310b1 0x8c0d54b5d85e6 0x67c0de84968047 0x13c419e81fc96bf) (w 0x80454944f189e6 0x2c161348b049527 0x27020a5c4530295 0x15b454749c18b1a))) (q (q (w 0x13d622484f4951f 0x24a2437c43110dd 0x15843cf4929831e 0xa6e2c7829a8f3f) (w 0x1ef2244c5090911 0x1634150458f8b12 0x1ef628682048543 0x27ea40bc449102d)) (q (w 0x11244bb445b88b6 0xb9e2b282e68893 0x107a1abc45306ad 0x1144170441f88a2) (w 0x114622989b885c3 0x1222229c54910dd 0x15b42c744898ad2 0x81e53982068b1f)))) (q (q (q (w 0x205a437c22f1209 0x162420f481782c2 0x115622a8882883f 0x6a1d0c2d90741) (w 0x7c40c8488392ca 0x25de4398410920b 0x1812159c2b30d75 0x180c30c460582c6)) (q (w 0x180c0ae86048c07 0x1aee1ff88ee8c0b 0x1b7c36185090d49 0x184603186108dbf) (w 0xd8a27ac4f50c11 0x229a107c4d1041e 0x1b9214ec29d112e 0xe443f14225844a))) (q (q (w 0x1b9606b845a8723 0x66a42fc7f510bd 0x175c11e85df0002 0x8240f58255035e) (w 0x72c38682a114fa 0x66e10f870c8003 0x181a0d7c5050d41 0x1814301862d02d2)) (q (w 0x826328864083d7 0x190211ec11d08a1 0x2d1432142558c42 0x177e0b7860a8baf) (w 0x174a301c07514c5 0x1a4c302c6790b22 0x1d44a446218cb6 0x19462ef861e8c5b))))) (q (q (q (q (w 0x225e065817b0229 0x18824dccb2f0c85 0xebc29c4621858e 0x298e0bd813693f7) (w 0x1a32597c5910cf1 0x452445c6951116 0x1644342402f805e 0x2d8e01680a496c3)) (q (w 0x4fa310c2cd0c41 0x188434d425b84b6 0x1a3450483d88c43 0x1a4c281869487b3) (w 0x24b6024892c96cb 0x29125b3c50b0d25 0x222416e431d863a 0x257e3d1895f1113))) (q (q (w 0x24a25b4c55d0d25 0x2dae5a687ad03de 0xfe4431c4df10c5 0xcdc25c4b6d8de6) (w 0x2dbe448835f05ae 0x22225b8c5ff0d15 0x2cba5b9c2db06fe 0x7bc5a64b75858e)) (q (w 0x142433d4b778f5a 0x1db40d54b798d02 0x269612e89a48357 0x1b025bdca090d19) (w 0x1e8c1af41af835e 0x2df61d38a188d83 0x6bc28185090d45 0x2dfe15f85a8835f)))) (q (q (q (w 0x17320d5c1ab04f1 0x1a622e6c047007e 0x1a54349867914ea 0x30c062853c94eb) (w 0xd661ac83289703 0x1816349850b0c09 0x18125c1c38d0c59 0x10fa302c657058e)) (q (w 0x5b43054b858fea 0xb34302416d8c66 0x2e1e1c683648c0b 0x1c4eb83bb0fd5) (w 0x220e00388829713 0x2e2e16b84e310e9 0x14cc24d857b04f1 0x15244fd4b8d93be))) (q (q (w 0x1d7c1d787c493f7 0xed429e43af86fa 0x286c3e24b8f848e 0x72c53e47c587e2) (w 0xfac1f888889437 0x252253ec38907e6 0xc7c3f149498106 0x2e4e26f87e29723)) (q (w 0xfc45c887250972 0x2e465c88724972b 0x191a395c72b1341 0x114c3af4647960a) (w 0x185a5cbc38906fa 0xcd44474b9981ae 0x20c0ac4b9b8e4a 0x2e7e251890a973b))))))))) (q (q (q (q (q (q (q (q (w 0x128c24b81b1100d 0x1584337480794ee 0x2e8e2da85bc9743 0x1a325d2c2810cc9) (w 0x19e43198695047a 0x2bf427f86ca974f 0x2eae0e587bc9753 0x2eb633187ab0d01)) (q (w 0x18cc34a842f0d39 0x2c4c322442f8d2e 0x20f62da883c9627 0x1a825d7c5611119) (w 0x1a4a5d8c6a70aba 0x2ed63328bb38ad6 0x2cb25a9c3a116a5 0x15ac4464bb78b6a))) (q (q (w 0x29ec2fa86489773 0x17d43214bbb8d6e 0x187c0ae86428beb 0xc642fa415d8c66) (w 0x2e8436745f58d2a 0xc6414c84509743 0x11462da88268533 0x11ec1a087f5088d)) (q (w 0x364273482791ce 0xb5c16c843e977b 0x28162da8a04977f 0x1a525e0c7431119) (w 0x1a6a5e1c68d0a0a 0x1a34348860b1506 0x1992541c9ff0b6a 0x1a4432186930b86)))) (q (q (q (w 0x2d4c2128a83113a 0x11ec1a08b848b87 0x15742284a8391ce 0x221e19d888696a7) (w 0x2e1634685090d25 0x12e242fc47310bd 0x221a5e2c33b0682 0x10fa5e3c33515ce)) (q (w 0x16d43fe4bc9978a 0x2da65b4869a8ffb 0x1a8e57e8ba90d45 0x29fe3298a7f1741) (w 0x1a5c34a84d90531 0x170434b42998d1a 0xa5c2128ba68b83 0x205257eca65104e))) (q (q (w 0x2d4c349481587e2 0x1b7c3a7869b16a7 0x111c1a083f3102a 0x299457e846b0792) (w 0x195c3968b28888f 0x2ca63ed845095fb 0xb4a5d3c2cf0e85 0x170e14b85c3045a)) (q (w 0x195c501870d0d29 0x2ca45d385c3059a 0xcec565821f1506 0x170e1e48447087e) (w 0x170a5d3c2d10cad 0x170e2238a831786 0xb3c3a186a31651 0x109434685c30bea))))) (q (q (q (q (w 0x1a5a2e1c4471506 0x20ec36545f58f3a 0x1a3414c86910bea 0x2a0c2e1889d0d46) (w 0xcec14b8723084a 0x111c3ed83c9087e 0x157436142998b6a 0x1a6c3ed8b528b87)) (q (w 0x17d614c8447170a 0x15ac351c2cf0cc9 0x1b0e0d786931652 0x1b0a594c2cf1769) (w 0x1192361c4470532 0x10945dd8b538bae 0x111c3ed86c30b6a 0x1132361c5f507f6))) (q (q (w 0x195a5d4c6971652 0x14342688acb041a 0x1bf43324bcb8dbe 0x1344167821f038e) (w 0x195c5d486931596 0x1a345e5869105a2 0xcd414c86c30e46 0x111c21f833b0682)) (q (w 0x1a4214cc2970792 0xfec14c86c396a6 0x111c21287db0bea 0x18ca14cc69d0b6a) (w 0x1d4c34b4447914e 0x1d4e57886568beb 0x1adc31a8a7b10d5 0x26e4348486b8b6a)))) (q (q (q (w 0x26e62128a7e914f 0x53253fc4651775 0x170c369414d8b6a 0xd0446c84408b87) (w 0x2502369c8e708f6 0x164441e494185ae 0x2bc62e48696907b 0x2702328c6510d21)) (q (w 0x23a416e4ba98396 0x229c3ac8a7e9797 0xb4444488e70b6a 0xd044a087d9084a) (w 0x16f253fc3c90882 0x195c54a85910eb2 0x16d414c8a7114fe 0xb3c453846494ff))) (q (q (w 0x21ac53f84658e86 0xa645388759084a 0x1b4c5e24a7f8b6a 0x110453f8bcd9282) (w 0x29fe14c83c914e2 0x2f3e35b888d0d3d 0x2f3c3a282cf1775 0x29fc21c8759084a)) (q (w 0x22343464bbb8532 0x10e43ac8bcf8d2a 0xb344dc872c97a3 0x27b424d49b985a2) (w 0x2b2c1888307043e 0x2e840e587d91192 0x27b632b85b70e16 0x10f421286f316a5)))))) (q (q (q (q (q (w 0x27b416784390eb2 0x2eec2da8bd11372 0x10f44ab8a7f0532 0x21aa4dcc29914fe) (w 0x27b614c8a71084a 0x1a3453fc44d0d2d 0x10944f6846516a7 0xa6453889b90bea)) (q (w 0x2ec2232c5b50b22 0x2d4c2e1c5c31076 0x164423286d30d22 0x29c44dc85f5084a) (w 0x1a42232c5b50532 0x1b4e14c84650872 0x16d4396883b0ce1 0x17d43b286209077))) (q (q (w 0xb3c50147658b6a 0x1a5434b83190be6 0x20ec34687650cae 0x109420a8311060e) (w 0x2d4c37985f50792 0x119421e84391372 0x17ce36985910532 0x109420a88f10b85)) (q (w 0x1bcc2da85f50792 0x164436985f316a6 0x119421e84391372 0xfcc43544658532) (w 0xb0c0f98aca8b87 0x21ec23e874904b2 0xa642a18795052e 0xf2422083410676)))) (q (q (q (w 0x1a5a2f9c46507e6 0x11841b6c68d06da 0x17cc230c5b515e2 0x170e21284650b86) (w 0x170a14ec11d0539 0x11941fb82991192 0xfcc14e86348b87 0x16d42c882ad0a86)) (q (w 0x14e41d18446853b 0x12c43bc819104b2 0x11842da85430e36 0xcec19a829d853a) (w 0x150c1e487950882 0xfcc21282990b86 0x11941fb88c908ca 0x1d3c34e42998532))) (q (q (w 0x18cc4068642888f 0xb2c212868d0d2a 0x1f8a232c2990cf2 0x1c8c5d145c3978a) (w 0x1b7c223829916aa 0x110c23288270b86 0x1b7c59c45f390ca 0x1bd434946358b6a)) (q (w 0x16d4223870b0d2e 0x134c54982048da7 0x170c16386d289a7 0x110c23288270be6) (w 0x160c34e45c390ca 0x5722e1c5c30be7 0x16d437a46d387ea 0x1d3e50182048deb))))) (q (q (q (q (w 0x280c34987a50cc9 0x110c1f985c28ecb 0x10dc47b82dc8887 0x227420a45c38866) (w 0x20623bccbbf0792 0x221c483480d8b6a 0xb343318baf0d12 0x19044068609045a)) (q (w 0x170c33f87db05a2 0x19ec34183190a0a 0x182616482990886 0x2bf2406c2990cf1) (w 0xcec3bc48198b6a 0x1de61e483fb087e 0x1f6c32b8a951659 0x110c30485c315ee))) (q (q (w 0xa6433c82c70b6a 0x182622185c30ef2 0x19ec3418b551119 0x16d422385bc8ef3) (w 0x6bc57b82c70e16 0xa6430484470ef2 0x206622388188ef3 0x10dc4cd879312a5)) (q (w 0x10762da841c886f 0x1a4c34a8bb90cc9 0x1de421b87db0d1a 0x182423e87f50886) (w 0x202221bc80d058e 0x1a143fe83a310be 0x109433d86830d16 0x1a523bcc2c90c13)))) (q (q (q (w 0x1de440c84471782 0xb1c14c8af7086e 0x10de14c84370c12 0x182617c81a50939) (w 0x1b0a3bcc2c90cf1 0x16d41fd87db0596 0x109421b83f30cf2 0x170434e44378532)) (q (w 0x2de45aa85bc8b83 0x10dc2218a651506 0x1a2c34485bf0e46 0x110a2dec5b50532) (w 0x11cc49c444394ca 0xd0419a81da8d87 0x2efc1e48bc883b7 0x1fd621b84431506))) (q (q (w 0x2a0c2f987550c69 0xb1c22187f5086e 0x20e433145bd8b7a 0xa643918b790d02) (w 0x110c3ed84371506 0x1b643b246358b6a 0xd0426882cb038e 0x18d40ed8657066a)) (q (w 0x110c54183c9087e 0x3040d541db886e 0x784120885b000a 0x2b9c2588a6f0322) (w 0xcd4443851909a2 0xb3421f833b0682 0x110c54185bd0792 0x1a120d5c43703b6))))))) (q (q (q (q (q (q (w 0x6ac2da867b10a2 0x110c3ed82990cfe 0x29c40d5c1db058e 0x10de21e890683b7) (w 0x2f2a221c06f1375 0x27922dec431086a 0x116a31ac60b1526 0xb2c453475581b2)) (q (w 0x11045e688fc8ecb 0x1a340d584250792 0x119440687650d22 0x2f2c47e41db83b6) (w 0x1a3421d843d084a 0x2f3c0d584390d22 0x76c3a184390eb2 0xfe42eb44658356))) (q (q (w 0x1a4446484650596 0x6ac0ed8439101a 0x11962c6862683b7 0x12e23b2c3190c99) (w 0x6423fac4dd0eee 0x76a3fec2bb056e 0x1184348480987e6 0x1184258851888c3)) (q (w 0xadc15d833b0322 0xf243ca84410b3e 0x150c40684251012 0x76c21b81ab03b6) (w 0xb1c40641ab8356 0x159c36b41ab8356 0x156c33a41db8ac2 0x119a0edc1db0ce6)))) (q (q (q (w 0x16d421085b50696 0x5462da81508697 0x54a21bc5b508d1 0x16d438041538b6a) (w 0x10862da842088c3 0xf72231c5b508c5 0x16d41ef43dd8b6a 0xf6e2da83da87bf)) (q (w 0xd4a211c5b50845 0x16d41aa43538b6a 0xd462da835086ab 0x1fea222c5b50889) (w 0x16d444044678b6a 0x4e2da801288d3 0x207a2cfc5b51065 0x16d452946738b6a))) (q (q (w 0x1c062da8a9c8daf 0x2bea3cac5b510a5 0x16d420c47fb8b6a 0x174e2da85d28833) (w 0x18120a7c5b5029d 0x16d444546058b6a 0x16d62da86209013 0x147441a83371155)) (q (w 0xc641ab46218712 0x29bc0dc85ba901b 0x11f42518aa90a3e 0x1a4a2ddc4ed09be) (w 0x16bc2d68b7b090a 0x207e22c86429033 0x215c23983f31031 0x21ec28c847d093e))))) (q (q (q (q (w 0x14d43c987e90b76 0x101c20183f30a72 0x20662d683da8b77 0x186e30d86470c7d) (w 0x11f442b83d90d1d 0xf6620183f30b5a 0x187c33280dd07b5 0x13b4537868f0b5a)) (q (w 0x1fa41ec887b1552 0xe8c20383f30f26 0xb2c0c143d98b76 0x18fe13987188b77) (w 0xf661f983d91109 0x16b4323c0dd07b9 0x125c0e584c08e33 0x644115876d0cae))) (q (q (w 0x16bc2d586950cf2 0x1e4c28c84d70f0a 0x15dc201892b0a8e 0x1c6433244c187b2) (w 0xb1c347861f05be 0x13040c881b10936 0x1e142a3840707e6 0x100c49583d90aee)) (q (w 0x15dc3c987e90ed6 0x58c22c44c187b2 0x1c6433282cf0c86 0x2dec346860b00ce) (w 0x8c432b868f0c3e 0x13b449981910456 0x1fa450984f70a32 0x19e20383f30f26)))) (q (q (q (w 0x542276c61b07b9 0x1304033476b8c36 0x15dc2a384031256 0xf642bb89a907b2) (w 0x22142a3819080cf 0x1384573851c87b3 0x1a641fe80668983 0xb3c0e3874e80cf)) (q (w 0x19e4386869509a2 0x16bc38c8665058e 0x1a4c34682e30c3e 0x56449281308e9f) (w 0x140038015108e 0x21bc05281910062 0x1d3c0308b111406 0x251449983430d1e))) (q (q (w 0x12c4565821f10f6 0x100c4cd84070a32 0xd0434c83fd08da 0x19200ac0670fd2) (w 0xb44321811b01b6 0x195c116860b02d2 0x2b2c3478633002a 0x101c30f89330d1a)) (q (w 0x21ec20189451336 0xfcc03387e90682 0x54200ac06708d6 0xb8c38c406581ae) (w 0x11b617183dc80cf 0x1c661c7851110d9 0x1d3e0a684e7150d 0x1e163928381120d)))))) (q (q (q (q (q (w 0x195a413c04d0271 0xe3c59948338592 0x195a41dc7e91073 0x1d41b24851859a) (w 0x217e1b4843690a7 0x41600280090209 0x2c61e080b105a9 0x71216ac4eb136d)) (q (w 0x7160cf84a7050e 0xa1e43d81f70615 0x2e8a1e0c4e1144d 0x14345d148658a02) (w 0x122624f848890d7 0x54a2e3c5c7106d 0xda42e348818246 0x22763ec80ac9117))) (q (q (w 0x1ca247ec06102a5 0x13fc5d14925880a 0x4e408880ac92a7 0x49c09c49b980b2) (w 0x63425d49e5809a 0x294e0378a8c93db 0x10621acc33306b1 0x140411244198b92)) (q (w 0x17260308356844b 0x1a5a541c8610d2d 0x58c30f4445888a 0x2a361b88354950f) (w 0x1072302c6050d35 0xdc41a94a9d874e 0x12721b8c60b1622 0xe241434ae78346)))) (q (q (q (w 0x1116222860a95f7 0x190a57ec5891745 0x129c4444b2d92fa 0xb5c16d838f121a) (w 0x12ce259891a9667 0x108a48dc4430cad 0x12044854b398632 0x136e2fd84da96a7)) (q (w 0x187c52780dd0d45 0xfcc2fdc68f080e 0x1f6c22385c1002a 0xfcc3478015165a) (w 0x170422384070c3e 0xcd419444478fb6 0x1a5454486428b83 0x2bc434847db8c16))) (q (q (w 0xb4c19a8ab095e3 0xa5c57884471202 0x2d5616a82329563 0x12c455885a3059a) (w 0x1e8c28e85190aee 0x2bc41f68447120e 0x1841034ab187e6 0xb542d4833506c6)) (q (w 0xb3c16886570466 0x2ac410f85770962 0x13a44a7851d0a32 0xfb422389070f46) (w 0x642558c3f315e2 0x111c51485a30576 0x2f1c107823296f3 0x19e455887af063e))))) (q (q (q (q (w 0x14642bb84b116f2 0x241c3d184e90a3a 0x111c1f983ed15e2 0x147410a88a09563) (w 0x1ca416e8b5d09d2 0xe241f583f11112 0x111c55887590bea 0x2de62588b789563)) (q (w 0x19924fbc9f71121 0x21ec42a4ba192ba 0x2ebe4fc87a305ba 0x19945d8ca670c3d) (w 0x256625889589773 0x147c27484af1159 0x22b656f851d0616 0x111c16a825f0321))) (q (q (w 0x2f0616a81909777 0x2f1622385a70f6a 0x2bc25e4c31514c1 0x2eea5e5c5f50806) (w 0x2f2a5e6c75912b2 0x187a5e7c44712fe 0x190c1d4868f08b2 0x2ac404280831142)) (q (w 0x1ca4238815b00c2 0x1d641c48bcf088e 0x5f402e851c97a3 0xb7420884e9068e) (w 0x554321405d8e52 0x1a3c30f845988b2 0x20d45e8805d07fe 0x56c1b180611562)))) (q (q (q (w 0x2f3c223872908e2 0xb7202ec7590712 0xe241fe88351072 0x2b0c1098b1e9073) (w 0xf245548bcd0f12 0xa1c27482dd0796 0x22b42518adb10f6 0x17441c883506c6)) (q (w 0x84e2238ab1179e 0x14e457c82590321 0x126c24081b31586 0x20d655484a3092a) (w 0x78c10e89310cad 0x124c31f86790012 0x135c28a82a308e6 0x213c29c853515f2))) (q (q (w 0x2aa434a84471586 0x18fc45d86988c7f 0x1a3c41a82df06b6 0xdfc4ab87d91562) (w 0x1e8c1e183cb088e 0x111c27587d49073 0x2b6e3da81909263 0x111c2be84b10a22)) (q (w 0x1a645dc868e963f 0x169412f81910512 0x23ec3ec8931163e 0x84c3d183cb06fe) (w 0x14d402e84471562 0xf2c1e1883908fa 0x84c1bf87a312ae 0x2bc202ec44700ba)))))))) (q (q (q (q (q (q (q (w 0x18422c4213825e 0x2ac4347861f06c6 0x84c4c2815b080e 0x2f3c2fa83fd088e) (w 0x22ca02ec05d15e2 0x213c34c83a708ea 0x16ac57887e9066e 0x2ac434784470b5a)) (q (w 0x84e5e7805d128a 0x15dc2588b550b51 0xdfc27488ad0a32 0x168222ccab1088e) (w 0xcac45484470a2a 0x116416e83cb1562 0x22b602e8bcf128a 0x146c26b853514e9))) (q (q (w 0xb040c884b1115a 0x111c09f82bd057e 0x2ac42e6803d08fa 0xf0c1e5832b000a) (w 0x80422c82dd079a 0x4fe02e8bcf128a 0x226c32181070fcd 0xbfc09f81870c66)) (q (w 0xcac3f4861f000a 0x1a3c109845911f6 0x1744a286931562 0x41e25e8201179e) (w 0x17d45b983891155 0x12f4083813f8eb2 0x1745e78ab1088e 0x17d41fe8af0820f)))) (q (q (q (w 0x111c18f895705ba 0x2cb20c3c05d179e 0xcdc427869905a2 0x2bc420387e90c3e) (w 0x2514558868f088e 0x41c32b8bcf00ba 0x2dfa109c1870d2a 0x14640c881830aee)) (q (w 0x13a4114822b05a2 0x101c3f484710c42 0x251455884470712 0x41c32b8bcf00ba) (w 0x116610981870d2a 0x111c45489870655 0x2f3c02e89451562 0x18ca258c213030e))) (q (q (w 0x190c0c2889b0272 0xf42e682d10c3e 0xf34200832b000a 0x116425886e106fe) (w 0x2514558868f0426 0x41c32b8bcf00ba 0x61c09f81870d2a 0x1745e78ab1088e)) (q (w 0x2aa45e685a4820f 0x251427482dd0796 0x1d64578883910f6 0x41c02e8bcf088e) (w 0x190c0b98632827f 0x16ea0b9c11d0246 0x111c2d28213857a 0xe9c0b98a4488b3))))) (q (q (q (q (w 0x16ac22c868f0cf2 0xb34261865682e7 0x135c34a86790496 0xf0c29c89a510e2) (w 0xe2443981730d32 0xb6c19580090bea 0x17418a83ff030e 0x111c09f83fd1562)) (q (w 0x169415183cb0792 0x21cc0b986990a72 0xff41ff85f50712 0x111c1e583c90786) (w 0x4fc02e83151562 0x17d4450844682e7 0x61c1148ada830f 0xcdc28e8519094e))) (q (q (w 0x10441c483a9128a 0x2f3c55884470bea 0x5cc09f810700ba 0xe9c08e8a44820f) (w 0x48c3f841878b56 0xe9c0c38a450c66 0x4fc5e7812e830f 0x61c33c412f82e6)) (q (w 0x169c34c82130d1e 0x11c43f48337109e 0x41c203812f128a 0x2f3c02e8315027e) (w 0x17622385ab1562 0x187c08d87f90d1d 0x41e1f986330c86 0x6040bf817902b6)))) (q (q (q (w 0x2d72097c05d08e2 0x13a428e84110142 0x255209fc2d705b6 0x28437c41738f76) (w 0xb745778307030f 0x48c3fc861e8427 0xadc347867908b3 0x64410983cb0b4a)) (q (w 0x4fc3f1817309d6 0x4bc2fa86430bca 0x6040bc815b088e 0xcaa097c05d08e2) (w 0xb6416d88a912ae 0x17d42238a7d14d2 0x1dd209fc12f08e2 0x4fc2088307030e))) (q (q (w 0x60422385f514fa 0x41c097805d08e2 0x56c0bc817f0302 0x1e62083c05d08e2) (w 0x135c2d785ab120e 0x1d2434c847509d2 0x137434a89a508fa 0x16945e68aa90d26)) (q (w 0x2f142758191090e 0x1745788b01088e 0x2bc2083c1070eb2 0x4be02e838d0716) (w 0x111c274897f05b9 0x2bc409781070792 0x61e13c82d2827f 0xd8c1f2802300fa)))))) (q (q (q (q (q (w 0x251412c893306be 0x21ec1308a290b46 0x644243813f13f2 0xf24565886f045a) (w 0x111c3ac8af11602 0x8e097810700ba 0x8c02ec97f0e51 0x4fe223812f020e)) (q (w 0x10d409f8bcb05b9 0x111c08380230862 0x41e3468023825e 0x11d42d785ad0909) (w 0xeac11d852a825f 0x136a09fc5ad0b56 0x4fc40781cd0392 0xb942c985af0b56))) (q (q (w 0x2bc42878447025e 0x127c25f8475020e 0x241c19784e90a32 0x16ac23a883f0d1e) (w 0x1d6457884470b5e 0x2402097c1070632 0x268444289070532 0x111c09786990a86)) (q (w 0x11f457887590046 0x211a097c6930d2a 0x11fc29c8009053a 0x132c12c820d03c2) (w 0x2f1c2d182c309a2 0x15dc212843d066a 0x137438d8adf130e 0x111c14b812f12ae)))) (q (q (q (w 0x4be57887590046 0x1d6428c857716f1 0xb2c276413f95e2 0xb8c34785ad058e) (w 0x13a447d89070d1e 0x1a4c0978679027e 0x41c5788759088e 0x6a40038846825f)) (q (w 0xb74183849b0422 0x169412b83c90a72 0x6e45378bbb0322 0x242c240854314f2) (w 0xa1c38d84e9120e 0x4bc251830b10f6 0x2bc43ac8023088e 0x4fe0118b10825f))) (q (q (w 0x1f6a0e4c2a30eed 0x1ddc167887909a2 0x8c4e48201088e 0x19e4128824d0012) (w 0x28b4427821f0392 0x2bc422387d90a2a 0x726097830d0eb2 0x6440d8806504f1)) (q (w 0x7cc2bc864313fe 0x28b43bb85a1059e 0x2bc422387d90a2a 0x1d640e4812f061a) (w 0x73647c86948393 0x16bc3bb82a509a2 0x111c28a8369020e 0x4bc18689c915e2))))) (q (q (q (q (w 0x149c5a642118046 0x7cc29f8bab0d2a 0x19e411c87770b42 0x16ac0e486650422) (w 0x80418681070b5a 0x14544278699043e 0x1f64223875915e2 0x14545168a25025e)) (q (w 0x1f645788759088e 0x2e7c34941c9825e 0x41c2d788f88423 0xe4c4ab869506d2) (w 0x84e0978af1088e 0x16842bb8a170399 0x724109839d067a 0x1d6401184470b5e))) (q (q (w 0x1f641b4810715e2 0x8420e4c12f061a 0xfb43478107107e 0xf2c29a86990046) (w 0x2bc40978a2f0786 0x18fc41a41cd8eb2 0x255c0e6848108fa 0x28bc1c983cb0786)) (q (w 0x111c0e48061027e 0x4bc3ec8af10eb2 0xbec00f863e827f 0x255c240847d106a) (w 0x7341e583ed0786 0x8c2238a2f0726 0x4bc18687d90eb2 0x28b40c841c995e2)))) (q (q (q (w 0x1d6422382290456 0x15dc48041cd95e2 0xe7419e81cd0a36 0xc3409f86570392) (w 0x1d64578812f0fb2 0x23ba097c023088e 0x11bc23584470faa 0x148c5a9413f825e)) (q (w 0x2402f41c98046 0x269412580c30586 0x14e42d282cd0592 0x13ac1cd81c90d32) (w 0xf341e587e30a22 0x11ac23788ef0786 0xe3c09f844709ba 0x268447741c9825e))) (q (q (w 0x11f4097846b08de 0x111c09f84dd0392 0x73641f868e827f 0x724349813f0d32) (w 0x4bc1c781070fc6 0xc645888352827f 0x16bc08389570d2a 0xe3c1b48023088e)) (q (w 0x4bc09f86570736 0x16bc2d5872a827f 0x135c34a81070632 0x111c16d895710e2) (w 0x37433241c9825e 0x130c33c42118c3e 0xc6446584d7058e 0x12740d186570d2a))))))) (q (q (q (q (q (q (w 0x84424088bb05be 0x20fc34983ff149e 0x1a641f5868f020e 0x111c1e489570392) (w 0x72616d812f07fa 0xb743f183111215 0x1f8c0e686928427 0x736011868d025e)) (q (w 0x84a11dc435117d 0x8ec4ab81cd0902 0x1a640e48023088e 0x4bc3f481cd825e) (w 0x94421a898684a3 0x4bc0e6813f088e 0x111c2418888839b 0x73429180150392))) (q (q (w 0x946188812f027e 0x94434984a71781 0x111c2d387b5027e 0x1a4a128c13f0a32) (w 0x1a342d680670f42 0xb7418383110046 0x8445d286650392 0x541d487e30d1e)) (q (w 0xb3c09781cd0a46 0x13a409783a90c3e 0x56c40f844704a2 0x1f8c347813f08e2) (w 0x94427483a90c3e 0x280a00ac12f088e 0x195c00a8b1115c2 0x60a00ac12f0046)))) (q (q (q (w 0x152c2d282bf05a2 0x23043ba822b0322 0xea416e8311002a 0x72412884eb09d2) (w 0x4fc23881cd088e 0x22641094015825e 0x4fc2d785ab02e6 0x10d434a83190392)) (q (w 0x111c00a872911d2 0x19e011812f0d1a 0x19c23e859b1109 0x1ca453888e90622) (w 0x4fc0e481cd002a 0x2c2200ac12f088e 0x16ac033c84f1132 0xb7421a83f30b5e))) (q (q (w 0x545e585f507fa 0x206209fc447025e 0xc6409f8699074e 0x4bc2fa83f30d1e) (w 0xb34108413f802a 0x101c1f9868f027e 0x4fe00a812f0bea 0x5ce0bc839708e1)) (q (w 0x8c2d783710d2d 0x5cc09f86570632 0xfcc34780db0c86 0x111c21a84070c3e) (w 0x17d41fe8bcb05ba 0xe9c1ed812f002a 0x17d41f9868f0b5a 0x1a62011c12f002a))))) (q (q (q (q (w 0x16bc2d5802300ce 0xff416e843507e6 0x4bc00a8bcb0bea 0x1a62011c319088e) (w 0x10d4271884f0bf6 0xff416e83f3088e 0x8c34a8bcb0bea 0x2cb40978015020e)) (q (w 0x1a54271884f0d32 0xb7421a81070046 0x101c1fe868f0c3e 0x542fa8bcb07e6) (w 0x24200ac447025e 0x244a011c15905a2 0x545d1406789d6 0x41e1038bac8123))) (q (q (w 0x4be00a8a510d21 0x21b209fc4dd0eed 0x2e8a0b9c4cb0666 0x7bc2d341798b16) (w 0x60e27587ad178e 0x12520e4c5691745 0x5320e6c84b060a 0xe3428e420787ae)) (q (w 0x29044cd86ba8423 0xa407a87208427 0x94603089ba8053 0x98602c83930159) (w 0x115a14cc0cb0271 0x97c1d2429d802a 0x6340c7823485cb 0x5de0bb8726846b)))) (q (q (q (w 0x2b0217dc57f1745 0x63c18d4305924a 0xcae1e4840c8637 0xd92109c17d0425) (w 0x141c5d1432f933e 0x2e8a1b8c58106a7 0x142c37e439d8a16 0xeae19a835e874b)) (q (w 0x10da1e6c5890d31 0xde439b43d7802a 0xc1c4a2437586ea 0x1fc1bcc36306ca) (w 0xe2c238838b088f 0x543b18ba288d7 0xe2c20289f288eb 0x121e08d8420890b))) (q (q (w 0x1a54258c5070121 0x13b62af809089b7 0x157c16386610409 0x24434784070e76) (w 0x81657b865707ea 0x195c28ac5070d29 0x24342468b0a8af3 0x15e41c5835f0d2e)) (q (w 0x195c1c585011266 0x184c35780908af3 0xfd4102885511ae 0x1842bc8341080e) (w 0x1214235821f0e4e 0xfd41c58873080a 0xd8c56083a90682 0x1a42102c4850716)))))) (q (q (q (q (q (w 0x1843d5446b968a 0x16062b38ba28af3 0x24b40f884c903c5 0x541ce41e3843a) (w 0xe7626f8bae843b 0x16264ab81831699 0x164e2d381ef0999 0xd8c1b281ad03c5)) (q (w 0x8b403f8a8b0422 0x195a0d6c38d059a 0x77426a41e38962 0xccc470459b864a) (w 0x2b7c0de871a8b57 0x2b7c4a6813e8b77 0x45418987d68b9b 0xd6602183588beb))) (q (q (w 0x1f022fdc129026d 0x2b2a309c57d0a9e 0x11ac32446218fb2 0x293c34745d78bae) (w 0x198658b86488c7f 0x229c4ff812b104d 0x297c35c46af82b6 0x157437a460d8c1a)) (q (w 0x1a1427a868a8deb 0x46c103809489eb 0x2b4430542078c86 0x157c34d870700c6) (w 0x1bf616686648d0b 0x1a4434286570ada 0x19e2342c0151046 0x190c3428721858e)))) (q (q (q (w 0x81c2b686330cca 0x2aa42008290840f 0x62c0c7886f0a8a 0xa142a38aa88d0b) (w 0x21042038624850b 0x208c35a83d50e06 0x15a432585690b5a 0x1dd43c9840c8c4b)) (q (w 0x1c0e554830b0796 0x1cae3af897510ad 0x1b2231ec63d08ad 0xd92312c5690c4a) (w 0x11c239dc3670666 0xfa202ec38900ba 0x1d6617983b501fa 0x1d723ccc38b0c15))) (q (q (w 0x57c305475d90a6 0x1a520afc6330c86 0x150c29a458d8b1a 0x11ae084846a8f43) (w 0x712229c2db08a5 0x5c44f241c58462 0x1f5e2868a528f83 0x14a23edc4ff1519)) (q (w 0x60410245298ab6 0x1fc61c48b94840b 0x2bf23d2c50b0f49 0x54302480f8aca) (w 0x11b62b4846c8c0b 0x174a3aec0050eb9 0x13a42d345d38b8a 0x207e0bd89b89033))))) (q (q (q (q (w 0xd2a411cb8d0c2d 0x545db434b8b5e 0xe2c03e83628b5f 0x14a62bf8528906b) (w 0x16522bfc5c50de9 0x14042e945958b7e 0x174e1c487188b8b 0x208a20cc1650831)) (q (w 0x143431a46f585e6 0x115600a84548c6b 0x1e0a000c1230001 0x1a16513830b0d0a) (w 0x1e7a38cc4ab08f9 0xd0450e4783832e 0x1bec4e1479f8b4a 0x27844f38b5c9047))) (q (q (w 0x1b8c4b683629073 0x107408b8a9e8dc7 0xccc193483f8846 0x212e2ff8690864f) (w 0x189434048538d3a 0x13e443648578ad2 0x147459b85189113 0x22664d984df02e6)) (q (w 0x4cc09680390281 0x129c58d84969137 0x22ae2b08ba29153 0x2ce220ec6610839) (w 0x92429e48ad8246 0xfc09948b3876a 0x213c0fd8190807f 0x4f445348bf9586)))) (q (q (q (w 0x2cbc5d148c182b6 0x23e644c88b491c3 0x1a4434987150d35 0x243606c887c8e2b) (w 0x213a42fc85f068d 0x225a489cac303f6 0x246433c492581da 0x190c48cc68d0c16)) (q (w 0x17e62fc86489263 0x1994499c0d90c3d 0x1afa4a6c64302a2 0x3b406449558b06) (w 0x226e44d813a92db 0xb3c38f85d70ee1 0x261e34883b5048e 0x187c32185d71779))) (q (q (w 0x142c0cb8198933f 0xb7c16886571272 0x244cf80fb07d2 0x13520ccc6790ad6) (w 0x24b226ac4cb120a 0xb3c4ff499f8712 0x1a5c27e86929373 0x21de43b84d093cb)) (q (w 0x26224f9c165168d 0x1a424c4c3c90fb2 0x151c51b416d82da 0x314061871e93f3) (w 0x26943e48538942f 0x10da3e4c1910a96 0x11b4346460d8c1a 0x206416e4a258d26)))))))))) (q (q (q (q (q (w 0xaf40ae48199192 0x12162428a3c9453 0x1f8a2fdc0cb0bf5 0x11f429e4a37912a) (w 0x28f612383b50eb2 0x2622522c21f0f55 0x141c4284a538946 0x29a6203815c94bf)) (q (w 0x1ca41c184470cb5 0x121c32544478dbe 0x18ec4de864e890f 0x192e18387288c77) (w 0x18da2dec5bd035d 0x195a243c5b3090e 0x554243850b042a 0xd9456f831500ba))) (q (q (w 0x16f41c488910f7e 0x192c21a8439084a 0x121c27e863a8b7b 0x196c4d68439084a) (w 0xd94030835f062a 0x1b7c32587290706 0x1c9c0f544878b7a 0xe0c4d6848702b6)) (q (w 0x1b7c32d8729088e 0x7ae21c864b0b7a 0xe0e21a84310951 0x18c2218c58d1745) (w 0x1c02223c11b150a 0x13ac3dd44878632 0x137443884b289fb 0x16f62bf86928967)))) (q (q (q (w 0x4e231bcb2f0d2e 0x8ac373463b8172 0xb7c4c88b7a8c97 0x10c600a84308dcf) (w 0x28c2380c007139d 0x164a393c4231016 0xcf418544e589ca 0xb6c1ce4593944e)) (q (w 0x202e23d8b80873b 0x6aa4d6c43b15b9 0x13a42d383350e4a 0x169444781aa937b) (w 0x126c3b681910a96 0x255c17784a509fa 0x12963e189bd05ba 0x5ae30f816b0d21))) (q (q (w 0x1a5a0e5c1cb0749 0x2a043bc43a58e36 0x187c5d2866501b2 0x2c618180b08edb) (w 0x42c137801100d2 0xcc4389814d021a 0x11ac00a843708ae 0x1db432b80d908ba)) (q (w 0x465d286650c3e 0x1bcc1f7831f0d81 0x218a235c2f30607 0x11ac37983f907f6) (w 0x2e4c268446b8d1a 0x86c3d286568edb 0x1c94349836300c2 0x218e3b681c70712))))) (q (q (q (q (w 0x1f140f084df10cd 0x199416380fd0436 0x1db44cf800b10c6 0x3f61c4882f06c6) (w 0x142c0e3878b0a39 0x266c3f7476d8cae 0x1f1628684668f17 0x1fbe56f85bb0465)) (q (w 0x1eac10f84890a3d 0x1f6c1aa869706d2 0x1a4a171c2e30a1a 0x1a3c0e4c0150392) (w 0x1f6e16887688913 0xd243b484830911 0xb8e171860a8913 0x1bfe37f835915bd))) (q (q (w 0x1c5c19b88150d21 0x1dc21acc3590652 0x1f8c30f869102de 0xd6426884df0de6) (w 0x87c54986ff0d3a 0x15ac3d287ab038e 0x281c349800500c2 0x21c3b48657003a)) (q (w 0x2240d580770c16 0x5be351801b003e 0x19941638b2f0911 0x195c0b7868f05c6) (w 0x18404380770bba 0x7c5038693000e 0x15a410e4087803a 0x2e8a0b7c6930d1e)))) (q (q (q (w 0x5bc32b808b170a 0x15a400a82c7165e 0x7c50386930d1e 0xc5c1ef416f803a) (w 0x2dec1aa835706d6 0x22c305868d170a 0x15a4006806100f2 0x73a171c6930d1e)) (q (w 0x48408f81230bc2 0x1e943d5815303d2 0x39c1718657023f 0x12f4030816f0cca) (w 0x1a3c0438643001a 0x7400f8a070d26 0x1994091872082df 0x246208fc11f02a6))) (q (q (w 0x22c30581630592 0x187c043864300f2 0x1e5a0e7c16f07ea 0x7a630f81970502) (w 0x7a433282c711c1 0x1a4c00a81cf0cae 0x2da41fa80870c86 0x7c503816f07e6)) (q (w 0x22c32b41cf803a 0x7a6349850b170a 0x1a342fe81230ef1 0x190c03c808b0c16) (w 0x7a40e78691010e 0xb8e00e801f140e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312467073967462288214899609034766),(1,220453289410566),(8,74960116115561861373239327),(9,98531808189608669443899464),(10,129),(12,109412682498185),(13,118211594018951),(17,510079659085119510680716787846),(20,6752269527285920596103),(23,455612715245090992391564951686),(31,837756402512576655),(45,9334975834338937225364),(46,1139543211977072800),(47,544755278406032920444406988938),(50,83015275634702),(51,1139543211641249949),(67,1094503912738775175),(72,8188248174),(73,927837191354318991),(74,68724979916829),(88,230281330858954635311359008774),(90,34456525915544701768908806),(91,8117414157133615882380),(96,1728663),(124,614085967264501865862003212471),(126,8892389113149924171978),(130,963857191877664907),(131,70730646787499302584705038),(143,32040334460753083690500102),(150,102265185861787),(151,123151476981792),(159,9335137998013873062076),(165,58829241442374),(166,17594266632214),(167,70729023347899139749175328),(168,17594266599438),(169,17044175241230),(174,86871888822305),(175,86871888756769),(179,436881602602328081),(181,123155772538913),(182,123155772473377),(183,1094503916429762695),(185,1062978719844016334),(187,1139534414675697817),(188,576525631207882811),(193,9335137998015013953709),(195,56221839815635784063762582),(196,222104838832168),(202,31131758528153741401669642),(204,39050616168310814692289941700418002999),(205,797195961876471822),(213,133605495595214),(214,1085481322133446801),(215,128658297176175),(218,109962371203209),(226,8892371075658583056529),(228,126452025376855),(229,3948067134974747607087),(230,8560329705974331482318),(231,8966176089439929950318),(232,5030631863957386563715866889134251),(237,136355683680375),(241,95665699864683),(244,126453434867823),(245,1139537164663234671),(246,98967926169768),(254,8744693534779314937998),(258,1013423727491358865),(259,711637468587941920),(260,1089973375009251358),(263,71335294263840300300902575),(264,1085497266461343889),(265,132506251927705),(270,67078128984111),(274,508932599234945041),(282,131953543487662),(285,9335169527061703041229),(286,481935742965604381),(287,70728875539728028401917966),(296,78617229123610),(298,56220880485848259441844256),(301,66497856869826268782346380),(304,72845344589573134576918664),(309,517946396499173414),(320,136349642858551),(322,9187573055923462529205),(323,1121528813870252205),(327,1121530463137374361),(330,136351858401432),(332,66496823744058005826723980),(333,481918149437308975),(334,6510313504),(336,481917599077490719),(339,9335174031210683621558),(345,563016481592795165),(362,1139543210836074669),(368,3800421134134667198470),(369,1094503913812516999),(370,136904768463029),(371,936862529664811095),(374,1085481323139948679),(381,576529479699947630),(383,126458200121478),(385,8892389107651829088409),(386,139103321661585),(389,1121528813870252208),(391,1117024664621293736),(397,9335174029561348718773),(398,20272877086564306831840627173670076422),(403,128656887890123),(405,1008927826928795800),(407,7674777888649905578151),(421,36876333112330300040675354),(424,495439944778072134),(425,576527830432440367),(427,495439394686681102),(438,131955220553809),(440,576529479699882031),(442,1747449987371507729),(444,121509995208846),(449,9335174025712856998109),(451,932355637073027214),(456,123709488242833),(459,123709286916241),(462,9187564045424532250829),(463,1080987069898670224),(464,1008923428546789520),(466,1139539913911959664),(468,15101165721),(469,995409880751382726),(471,8966131047950527881366),(480,9187564045425672847533),(483,133605831123122),(486,1982587),(491,6510215200),(492,75264598406561666725937320),(493,64877025181718),(494,64877025083414),(495,531472590289027094),(517,1117015867253219528),(519,136354475983000),(521,1013430876330262673),(524,4353940561485499719705),(526,76170591488702476722978846),(527,517964540521226271),(528,67076383916058),(529,67075712827418),(535,1135039063197450299),(536,15704440942),(539,70375254392864),(545,355810211233259546),(546,131951059804192),(547,837756402578743323),(548,63228428869654),(549,436896997308817433),(550,549504033309335631),(551,436881601595695126),(552,70377133752430),(553,9335147007963584798933),(554,64878367072287),(555,70375254491168),(556,684594976075808799),(557,355810211233259542),(560,62128916733969),(561,53332488618016),(562,128653062004760),(563,68727597850734),(564,576527829895405623),(565,1085496717242212430),(566,56630687948822),(570,8855491084562996314142),(572,164716274015139117490703459598685511712806),(578,8301967174510170022033),(579,481935742965604378),(594,76473524293739636361691324),(596,1121524415823773900),(600,67078129016879),(601,76473524293741836055969961),(602,5132066197314019215469570044534936),(603,9187577560622870315190),(604,9150670557827942711496),(608,1085496716772851885),(609,486447588594638895),(610,61357486846451205206925359),(615,8670987641972487217325),(617,72543149947084032161734698),(618,1058470170803470504),(621,128651048697903),(626,1139539913509404845),(627,32437740757014),(630,67078330368087),(632,76171182140358783877128334),(634,76171181910625720629411872),(635,9298244509318241714379),(638,9335137995814782705837),(650,15704383535),(659,8375371313497647243314),(660,563016481592983602),(669,9003105606938620502163),(681,9335169527061367193780),(700,644071375254192175),(701,16108036281),(703,67078330392679),(704,576527830231138359),(706,138554170097787),(707,128655343706227),(708,9335137998015013798062),(710,1917051),(711,517967839056322615),(713,1121528813870227632),(714,563016481593196636),(715,563016481593065532),(717,1058470171138973835),(718,136355885326525),(719,68727396507755),(725,7564079388915934544008),(727,136351656657006),(730,1117024664419754112),(732,35667370430758769427669039),(733,1139543212648169641),(734,126452025466993),(736,121509860958346),(737,76171219020334487509377181),(738,549505682576826415),(739,66526963794000),(740,644075225155715142),(741,213856219643910),(742,1139543212648005808),(743,213308745809960),(744,1823983689688825871),(745,8892389117548709028049),(746,950361788171845811),(747,123155906756641),(748,3187043),(749,3187015),(750,87420973473870),(751,79171347030041),(753,9298276039463032791218),(754,1085494517682217105),(755,1139539913509298381),(756,1135043461982617789),(757,34458149440711615975153682),(758,936862535235395729),(760,391843406298734618),(761,2064507),(762,66800678634040638034854036),(764,8265069173412978876431),(765,56826413324833400894414988),(766,436892596644823057),(767,8389402656),(768,47833453879327),(769,8671005660219421368459),(770,16644882615),(772,1040455773166362759),(774,72543814246043469027745824),(776,8633724803119682150415),(777,9335174025161289031864),(779,1040449725517127830),(781,963870386419859479),(784,16175046832),(786,76170812849629712305578016),(790,1058460275534078091),(794,1080943080708104230),(795,131956831895673),(797,66497524733845255006347404),(798,9298167905236642701344),(799,14362238998),(803,531472589483597849),(805,9335137998015349252265),(808,123155504037921),(809,1116992773750186014),(812,1053965469784858720),(813,131956831797359),(814,131957100232815),(815,1053965465556877359),(816,1135030262003638302),(820,126458199982199),(822,126456051982451),(824,1117024661198004336),(825,70376462573671),(830,7896044219949998620695),(834,5111783787710920992413176068178065),(835,16241868923),(849,1302582),(853,1089994269488054294),(854,133056343752823),(855,67707963308071667656384545),(856,8634098644228005576842),(857,1135024766056366199),(861,1085491220019675289),(864,1085484072322023622),(865,8670879544034477555811),(866,136355684073591),(867,1058470170803527819),(870,16242262139),(873,1013428124262826017),(875,66526963695648),(876,126457662529583),(877,1135043457754038391),(878,95667176218673),(879,131956832059503),(880,14228791499),(881,1067469673812541582),(882,680086977596620831),(883,614091710584585824026916094023),(884,6420237140058287759494),(885,1058459725644046478),(886,1058459725644292241),(887,1008908577555079195),(888,1094503917638443206),(889,14430077081),(890,601711403165235841136890003606),(891,9150666051479267770566),(892,116562125701262),(893,116562259992721),(894,1433654),(895,626471111014333118222196670607),(896,8966153565948462940307),(897,75264524642103368145567896),(898,131957100691567),(899,32437740757006),(900,136353804632183),(901,136354878374007),(902,481917598943272974),(903,1094477525801844870),(904,1013423728900579470),(905,436879402505281550),(906,1117024664420089912),(908,1121524965713928361),(909,1139543212648366288),(910,1040449725315334286),(911,1139547611231568050),(913,16912957563),(914,1040449725382910154),(915,62871780121511264403472410),(916,139103322218696),(917,581901340000755290431814746247),(918,1117005969500332110),(919,14362787959),(920,963870386419589150),(921,66498779238544706291048588),(922,508933149326360590),(923,213310893555784),(924,1117010367815278650),(925,113813212414094),(926,16107815023),(927,16644980855),(928,16643973175),(929,16644489335),(930,1117015865104982112),(931,16242098295),(932,1139547611231699122),(933,1094504467595583658),(934,1139543211977187537),(935,837755294745616406),(936,63228093325338),(937,783669769831448607),(938,2914833287466285522969),(939,1139543210634641553),(940,8966158069548157690003),(941,1085494517078286505),(942,7674777888649368551563),(943,123709286916303),(944,15704998011),(945,1080992564033478686),(946,1053929179525505054),(947,13825335343),(948,13825851503),(949,64684246675877797279555598),(950,72846488431828590165549070),(951,9150670557827942449320),(952,16912228384),(953,9187564045425673101465),(954,16174882992),(955,1139540462124204220),(957,1040445877024571527),(958,4501487472134567878682),(959,517946946456313882),(960,6494024117452704669832),(961,4464575984431777832985),(962,9187518998432672465041),(963,136351858475181),(964,833263249520951440),(965,1013424278790725789),(966,118208171532426),(967,113812742193233),(968,4058765613814977445902),(969,132506252378321),(970,265742616665235481),(972,123709085573136),(973,4722911482202070376473),(974,563012083009683516),(975,9335174031760976093372),(976,1139547611231699154),(977,132505379938511),(978,463901001343385614),(979,129207784136843),(980,129207784038539),(981,463901001410535438),(982,1139543212648317098),(983,1139544862318485724),(984,136355885498548),(985,4464643520833666670617),(986,139104060407989),(987,8744306190573187645514),(988,1121528813870399654),(989,1085497268072218825),(990,355810761995796494),(991,1085491219147604166),(992,8117283551094550700171),(993,16980254908),(994,563016481592959023),(995,123709823721632),(996,76473524199149199772975272),(997,1013428127551553686),(998,1040449725315760270),(999,114363102093451),(1000,968390482010407111),(1001,85770296074299),(1002,16980476117),(1003,355825057190502431),(1004,1810641),(1005,13825728623),(1006,936862535503962271),(1007,102261762416683),(1008,1085485721589465289),(1009,15101255884),(1010,8486470663288824971407),(1011,7637843847213575487627),(1012,16711950540),(1013,968389382498336903),(1014,851282596235452572),(1015,76473450479729096623751312),(1016,9150670557277851410639),(1017,121510196502728),(1018,76473708761182573486997692),(1019,118211594494102),(1020,391830761847865369),(1021,927837191353401366),(1022,139100906021032),(1023,1085497268072161446),(1024,1099011915513651410),(1025,139104597278893),(1026,9298244509318241820880),(1027,623997044324487282064853745838),(1028,1053955570690310170),(1029,1094503917570711699),(1030,495454788185014286),(1031,70376462598231),(1032,355801964828901393),(1033,62871780463815627778539664),(1035,53328394559510),(1036,9335137985368885264541),(1037,1135020362305224736),(1038,436896994691334169),(1039,544756488992145071750031548561),(1040,1085494518957400233),(1041,968390482009923719),(1042,55616491349509745386070151),(1043,66496823744058005491163275),(1044,837765199746654355),(1045,56221766037669437796352171),(1046,114363102478471),(1047,1085491219147604103),(1048,123709823778849),(1049,1531950),(1050,1013423729169129617),(1051,70375254491216),(1052,69823804979456633566838958),(1053,1139547611097522401),(1054,50583038287903),(1055,56825417187133273766772810),(1056,391845605321990169),(1057,1121523315976364201),(1058,1121529913046130869),(1059,14363025554),(1060,73450914556265487358607560),(1061,15033409568),(1062,1040455772629491847),(1063,1139547611231781084),(1064,1499182),(1065,16913268768),(1066,8671005660219488985293),(1067,76170812975751944496406560),(1068,76473745663680668939780263),(1069,1121529911972389045),(1070,75263897376242569917702327),(1071,584374197026853168677045149728),(1072,66528239034471),(1074,576527830432489519),(1076,391843957598208031),(1077,576527830432210991),(1078,1062978719843991756),(1079,1121528812594897041),(1080,1139544312227045589),(1081,123709354016928),(1082,1139544861982859464),(1083,71335294236808805858263178),(1084,851278747542053002),(1085,1121528814205984976),(1086,436866758121570326),(1087,549492487027834906),(1088,32437673574414),(1089,133055336538247),(1090,1099011914909532372),(1091,132505983885488),(1092,76171182131347189663367340),(1093,114907086069852),(1094,70376663900239),(1095,8634116676221453066444),(1096,1053956675907190982),(1097,76473745650166570851860680),(1098,123708816728209),(1099,55616380669045303061651592),(1100,8892389113699075989684),(1101,544750443661998666759114227858),(1102,8154253602084701175944),(1103,391843406298734606),(1104,626470506182420868841535291536),(1105,1040449725516931207),(1106,9298276039463032750258),(1107,123155906789409),(1108,1085497268072366249),(1109,576527830633791543),(1110,4501487484230538059807),(1111,1139544860908806301),(1112,76171292834334579537576138),(1113,1094498968694907027),(1114,9335137998015013961932),(1115,563016481593237607),(1116,571983915489858026226276548746),(1117,7718232134),(1118,1139543212648267957),(1119,9335174031209676570792),(1120,67707963312575267686416417),(1121,1062978719844114637),(1122,103915929870504),(1123,127558852821031),(1124,139103053611165),(1125,1139547061408858332),(1126,1085494518957547718),(1127,132506990485703),(1128,132506990485680),(1129,132506990543049),(1130,76171477315286115515269330),(1131,1094504467595583690),(1132,1139544311555875029),(1133,1044962120432017577),(1134,1139544311555612853),(1135,968389381894381703),(1137,127008761258150),(1138,62128917176352),(1139,8966180598543021744334),(1140,139104396075209),(1141,1139544311555645621),(1142,118207768879242),(1143,1085491220020101280),(1144,133606435250377),(1145,76171182131347189529133243),(1146,1085491220020125856),(1147,9298244509318174744777),(1148,9335137998015013961908),(1149,16711778457),(1150,78617161973782),(1151,8560329705972183711912),(1152,1139544862318362829),(1153,1085496717980852429),(1154,130304208887976),(1155,16711868620),(1156,1121523315976560841),(1157,1044962122311319758),(1158,3578916065873425023001),(1159,4501275802401184669725),(1160,1139547610493149365),(1161,1139547611231649965),(1162,1139539913106366621),(1163,797232803033186448),(1165,783669768019501082),(1166,139100905865373),(1167,8892393620597372199057),(1168,1135039612953878729),(1169,680096872194629658),(1170,64986551913254707258335368),(1171,53199119357155448965939336),(1172,9335169527061702738093),(1173,76473745663681218024734920),(1174,114363102224523),(1175,1044962122311327951),(1176,927843788424085536),(1177,83566574952471),(1178,139104597410001),(1179,1058462474557808840),(1180,8670987639222433071242),(1181,932325396946477190),(1182,1058470171206344843),(1183,9335169526511544565974),(1184,123160135016604),(1185,819750800968704143),(1186,14832722120),(1187,1117024664487215302),(1188,1058460275534192779),(1189,1121529913046376658),(1190,819742003800834062),(1191,9187564043225576104141),(1192,1058460275534569670),(1193,576527830432489551),(1194,138553498493024),(1195,139104396075212),(1196,1121528812326559913),(1197,136354475983053),(1198,391845606865502239),(1199,626472622171603138406864552143),(1200,851282596369686674),(1201,1044962121035997319),(1202,16242073746),(1203,1044962120431968425),(1204,1040449725315375251),(1205,819752450638798982),(1206,64987511238522682488291475),(1207,128105185640615),(1208,1121530463137489065),(1209,876498424257900584413914808362),(1210,936862535436583047),(1211,74961702814824861019668632),(1212,5903674262249538740366),(1213,968388832742547601),(1214,63227757322265),(1215,139104395845833),(1216,616567590700050082070049243310),(1217,139104932864221),(1218,1139547610023592096),(1219,75264598397555015280689299),(1220,132506722214088),(1221,9298280542513306992820),(1222,8375353294700285845542),(1223,136355549880497),(1224,74962367014719950362837190),(1225,716158662817693830),(1226,1094503917571096746),(1227,70729872118832601561677962),(1228,968387729405624455),(1229,123709890822301),(1230,1044962120431968431),(1232,16309305557),(1233,133606435250389),(1234,139102986346675),(1235,1139544860908757149),(1236,1121528814138884321),(1237,1044962122311000233),(1238,1139544310683238557),(1239,8634008583232654786698),(1240,62871485144761566481203340),(1241,129207784546474),(1242,1121529913046163637),(1243,1085497266528559277),(1244,123157584412705),(1245,17594266632206),(1247,1040448076048335047),(1248,58830449401898),(1249,968388282986668167),(1250,36876296263881447094837295),(1251,9150670557827942441133),(1252,8265082710607321956496),(1253,98416425255046),(1254,8966135548799832473746),(1256,752166012648308758),(1257,8523413684433464967302),(1258,5903674262249538699403),(1259,968391031765778567),(1260,8892339564757392293904),(1261,1040445877024710791),(1262,127007083511974),(1263,1040455773166624934),(1264,69823804979453883109982342),(1265,118211661652110),(1266,16108011631),(1267,127008760782983),(1268,581900130410785320858819879050),(1269,132505379897520),(1270,1117024664621220021),(1271,1013424279126278301),(1272,1013423726350540953),(1273,3579060206901097914393),(1274,127007486189734),(1275,626468390562259068385643585740),(1276,1121529913650462901),(1277,1139544310817661106),(1278,47834259185695),(1279,123155906691105),(1280,1085496717980688557),(1281,113260301246479),(1282,4722803382616336891921),(1283,1094503917571063974),(1284,126458199138375),(1285,1094503917638443174),(1286,9335169526511208620205),(1287,1139539913509134509),(1288,1139539913509036205),(1289,1085495068646342832),(1290,1008908581582118970),(1291,1139547611231117459),(1292,563017030140837914),(1293,481918149437284378),(1294,1139547611231781052),(1295,1085496717980590253),(1296,138549069307934),(1297,1085466478122467473),(1298,126457662332950),(1299,1121528814205984944),(1300,9334903784441547784225),(1301,7674566190327541407759),(1302,1139547610761887925),(1303,132505379938449),(1305,1121523315976298665),(1306,7896161342680993431751),(1307,123709487816849),(1308,8892398125847945208020),(1309,114906146398222),(1310,8966171580347039801491),(1311,9335151509361906786461),(1312,15101141145),(1313,8892344068353730928655),(1314,797193762584780814),(1315,968360241816281229),(1316,1139544311152943261),(1317,1139539913106628796),(1318,123159665287320),(1319,7718232086),(1320,576514084792041504),(1321,1121528813870358728),(1322,4612231017210392829981),(1323,114912791191690),(1324,62871780211585455974137882),(1325,9150666051479267508390),(1326,8707921672960638042284),(1327,12281831531),(1328,549502382296875034),(1329,56825306493165181198278796),(1330,123709890945181),(1331,63227757518873),(1332,1121520012877856801),(1333,563012083009724476),(1334,995413729243398294),(1335,136901614297260),(1336,139103322218711),(1337,128658296397871),(1339,75264524642109965081100456),(1340,1139547611231748280),(1341,1008919573410086987),(1343,1080930988697854031),(1345,131949516456039),(1347,83565098557457),(1348,3947868970543292342289),(1349,1085495067438088337),(1351,391843957598109727),(1352,5111721881337825933207185560600721),(1353,131951059410991),(1354,128656685785135),(1355,4612194984015730008111),(1356,594274089419844137426158207116),(1357,1117027412125221016),(1358,549502382632525898),(1360,78619041071135),(1361,114363102445583),(1362,1040445877024596103),(1363,70126220951324129169359015),(1364,1121530463808970936),(1365,9187573052624927580329),(1366,1139539912234213546),(1367,1085496716705767594),(1369,1094498968627724434),(1370,1751930493697449994),(1371,123709085573273),(1372,136905104269465),(1373,1139547609754738841),(1374,1121528813467697312),(1375,8117526762517664342156),(1376,123709823328401),(1377,1139547611231649980),(1378,486447588930183215),(1379,4612194984014454939695),(1380,1058460275534569614),(1382,1085491219214500000),(1383,1094503917571178700),(1384,136904298438801),(1385,136904298963101),(1386,9187564039927443488925),(1387,4058639506428005761055),(1388,9335174032310597722319),(1389,1139540462862172328),(1391,1139543212648169648),(1393,1139540463197847709),(1394,1085495068646301872),(1395,1040455772025577647),(1396,72845455256526777952116878),(1397,9335174031207529119901),(1398,9335147005214604058805),(1401,1121528814138876129),(1402,1121520016166199441),(1403,16913350779),(1404,1121528813870096557),(1405,9187564043226247192749),(1407,75264635291046463315312792),(1408,1121528812259319953),(1409,113257281757216),(1410,711652309847171095),(1411,1135007168165494816),(1412,9335174031210079502548),(1413,8707921672962383143112),(1414,70375253999645),(1415,131955220668463),(1417,8634004054889317974046),(1418,1134986277444886544),(1420,711616573840220192),(1422,927843788423290912),(1424,134702188298408),(1425,102265185853575),(1426,55617266144289887205113992),(1427,1085494517749383337),(1428,15436341367),(1429,7711459685072970612876),(1431,1523835),(1432,10469777501),(1433,76473708761182573151494313),(1434,12483256435),(1437,136355146326136),(1438,614090803558139169737283010694),(1439,66800715464475091397607563),(1440,8855491099955487432747),(1441,1116994974384054330),(1444,102256729120782),(1445,1094503917571096749),(1447,1135009369000501275),(1448,72846414748457629229113520),(1451,1117015866649149592),(1452,118209782145162),(1453,113262180917326),(1454,1040449725651345550),(1455,1040455771018895529),(1456,131953878589552),(1457,62871558931738411075223692),(1458,15705358447),(1459,15435948079),(1460,16644882551),(1461,626472622208528154501192302766),(1462,74962293205222907535024281),(1463,74962293200719307437891782),(1464,1135009367188783136),(1466,1499259),(1467,76473450479738993235148974),(1469,126458200178759),(1470,4612235520810355974170),(1472,133605830647955),(1473,1085496716705276043),(1474,15436726383),(1475,1085481322938507406),(1476,1089989321216409735),(1477,1139544861915750605),(1479,1094498968694874259),(1480,8671010169866900078799),(1483,9335147004664445804751),(1484,1040449725517127703),(1485,8634116679520457720015),(1486,7637672709877644050571),(1487,9187564043226314358990),(1488,819702964896923679),(1489,70376932425838),(1490,136351656902713),(1491,1302574),(1492,481939041500487727),(1493,3947959048583220944910),(1496,83570601943095),(1497,15436013623),(1498,15436529783),(1500,100065759617111),(1502,265742616732360729),(1503,138553499295945),(1505,15705161839),(1507,1085496717645291693),(1508,914297802283737114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf43b88145023d 0x230208fc11b0c66 0x1c520a2c5d7148e 0x16437f86f3174a) (w 0x21c049801b013e 0x5bc3b881ab05c6 0x281c0f481cf0d22 0x1c5204fc01d003e)) (q (w 0x5ec0508ba50dfe 0x1dc4561809f027a 0x46c319811f028a 0x3425e8061022e) (w 0x73c348801b0c86 0x21c049865703d2 0xb1c0b781ab05c6 0x7400f8a070d26))) (q (q (w 0x21c1288642801b 0xaf4525400d801a 0x27e228869c8127 0x229c2eb86f30126) (w 0xb1c332856b001a 0x7a40e78693002a 0x21c00e801f140e 0x2e8a006c16f0356)) (q (w 0x175c1fd809396d2 0x345978b1d002a 0x7a40e7816f010e 0x195c00e801f140e) (w 0x255c34b400d85c6 0x10dc1b4837b12a2 0x1ec30589ff0ee2 0x540e78691001a)))) (q (q (q (w 0x7c50381e9010e 0x12841d2400d803a 0x28dc0ae4087893e 0x23c0a8811f8bae) (w 0x23b432180610592 0x35c006800b01f6 0x86c55787e2828b 0x514440867882df)) (q (w 0x18406b80fb0c86 0x23f20a2c00d0016 0x10520e7c6790246 0x2a0c34d41e9930e) (w 0x14fc0f483f301fa 0x91c064853907a6 0x187c0e780d90cca 0xfa41ae82e90d26))) (q (q (w 0x2c1da81450fca 0x11ac31b41cf801a 0xd240e783fb0d36 0x2c1da81450fca) (w 0x5404941cf801a 0x1992049c6930a16 0xfec1f6819903d2 0x2c1da86930126)) (q (w 0x18dc34d4093965e 0x195c04983f301fa 0xba40e78643011a 0x5143f283e906ba) (w 0x24e006800b076a 0x15ac0cb850b0915 0x22cc332865708e6 0xb7c04982c70592))))) (q (q (q (q (w 0x2c1da814507d2 0x24c2049c693001a 0x17f434883f5150e 0x19e4091860b0d1a) (w 0x20403982c90c86 0x27fc4dd4081810a 0x5bc54140858c86 0x1a6c06185390a7e)) (q (w 0x1fc04280c507e6 0x2f408b8701011a 0x184040800b0126 0x27a040c693001a) (w 0xfcc3f18b6909c6 0x195c349850b002a 0x2ad41ba40858102 0x181452881510cca))) (q (q (w 0x1a741de842b120e 0x2abc26e87e105ba 0x21434889ff088a 0x1ba4019804309a2) (w 0x54030860b011e 0x2163218081001a 0x1a4c55784df0ed9 0x30c29c83cb05ba)) (q (w 0x31405e83e905d2 0x175c2ff408d8016 0xfcc1fd869d0d22 0x1a5c430869b142e) (w 0xfa429f835b011a 0x30c06280bd0a72 0x21403a800b0126 0x1a4c040800d00c2)))) (q (q (q (w 0x137446188b48103 0x289c0d88a76810b 0x84c543408d8f72 0x268c56740938c16) (w 0x2f609f871a813f 0x30e03b80ef02b1 0x13406a82630279 0x1b7454440fd8012)) (q (w 0xb1c16686790cae 0x69c50386950c16 0x258c251869705ee 0x157c34d85690d26) (w 0x19e42628656828b 0x11cc16382cd06ce 0x1ec17b81a7093a 0x1a541678643028a))) (q (q (w 0x1a4c0d382f7140e 0x16dc2d887470ad2 0x2e8a0a2c00b0d1e 0x1d841a9416f8ec2) (w 0x115434a41998d2a 0x25d441682dd063e 0xb3c321807b0df6 0x6620e7c2cd0cae)) (q (w 0x5fc43941e9802a 0x7e40c842518716 0xa409c889b0506 0x9c0bd80d3022a) (w 0x187a014cb2301ea 0xa207ac643103a 0x94434880f50792 0xa632186790246)))))) (q (q (q (q (q (w 0x229c07acb3108ad 0x7e600a8ac10d22 0x7e430f815d1081 0x1a3c0e780290792) (w 0xb1c33c82cf0c86 0x108a014c1450016 0x73e18a83a70246 0xb1c00a86871745)) (q (w 0x7e616686570a16 0xb1c0b7c01502dd 0x10cc069805e84a3 0x26e40af861f0e56) (w 0x2c8c383815b02c6 0x18c1638679063e 0x3416786430c16 0xb3432b850b04a2))) (q (q (w 0x187a006c1f90906 0x17140b1869b080e 0x20bc34b8b2f0e0e 0x7e632180630cf2) (w 0x340fc89b90e0d 0x195c03182c70cf2 0xb3c321860b059a 0x26e455b861e801b)) (q (w 0x195c031870702c6 0xb3c41686430c16 0x2c01482cd0cf2 0x1a6434381cf058e) (w 0xb1c33c868f08f6 0x69c24e82cf0c86 0xa4006869305ee 0x195c0cc800b028a)))) (q (q (q (w 0x51400a82c7059a 0x5162158594801b 0x20b20ccc5430f3d 0x320e7c7d9066a) (w 0x24e20fcc005000e 0x2cbc0484251863e 0xc5e251896285c7 0x145ac86f51711)) (q (w 0xc5e18b81f9034e 0x7e21a9c2cf0bad 0x18c30a435587e6 0xd9e42b868e86b3) (w 0x4e412a87070c85 0xb1c4228b2301aa 0xd4c32b896508fa 0x22c0c289510672))) (q (q (w 0xfdc3f980610112 0x270c416890707f6 0xbd43f589d71332 0xc5c00381f90202) (w 0xdfc483408b86aa 0x10da045c1f90116 0x275c411860b06f6 0x3434b86910202)) (q (w 0xd5400a8007000a 0xfec0fc400d8116 0x361aa800d06a6 0x1a42045c2831649) (w 0x164433f4101888a 0xc9449684d0830b 0x95636988a683f3 0x1c9a141c2370a51))))) (q (q (q (q (w 0x157c08880c90746 0x1a6c223812d015a 0x91c1d484070686 0x954347815b058e) (w 0x814075838b16ea 0xbd60ae88a702be 0xa0c06482c70259 0x1a6c05683a70222)) (q (w 0xffc2038343076e 0x954347815b0752 0x1a7410280eb0716 0x57c0ae88a7060a) (w 0x57456082f50d32 0x12a096c15f114e 0x1f3c1908051125a 0xf41b1405180ea))) (q (q (w 0xa403a82050152 0x229c0ad838b025a 0xa612a815f02ba 0x14e2096c01510d5) (w 0x562141c9610b3a 0x1c7217ac12700e2 0x121c367431780fa 0xf9c4e643438d12)) (q (w 0x11cc5d4435393a6 0x201a1aac2d10cae 0x12f4134835505a2 0x1a641a481ab1256) (w 0x1a3c1fb83ed0ace 0x25aa1aac7410ada 0x1bc450582d105f2 0xdac1aa869486d7)))) (q (q (q (w 0x159c34c87410946 0xd56134856d0d1e 0x241a1b5c94f120d 0x1a341aa83758b26) (w 0x1d042b6868f06d6 0xa5c13482d286ab 0x2a9c24b435586aa 0x14e41f0899c86f7)) (q (w 0x6442a38aa904ae 0xdd41aa822b0452 0x1a642b6868f0946 0x95e2b0869b0ace) (w 0x24bc4ef8517065d 0x844cc432f85e6 0xd564ef89e11286 0xd921bac73b05b9))) (q (q (w 0x23c44a243a59542 0x6ac179835f1736 0x95c5d9435f8fb2 0x147410781e084af) (w 0x2abc18f84df0982 0xed429d43b786fe 0xf2e2ff86b4877b 0xed44b043d38d92)) (q (w 0xffe2a187a10a6e 0x18f220ac0fb0c2d 0x16b430644338b5a 0x3d62d680f4886f) (w 0x20c00583b50829 0x96a20acb5d0112 0x183212dc24b12c2 0x14e42a380d50f82))))))) (q (q (q (q (q (q (w 0xfec1f982570b5a 0x154093825b07c6 0x6ac07d80ff0016 0xfb420a890701ea) (w 0x159c34c8bb30e82 0x9a414b856d0d1e 0x96e12b843681ab 0x96c17ac17105e9)) (q (w 0xfb420a80f507e6 0x15b43478bb30e82 0xf8e06a85670d32 0x6fc01280770c19) (w 0x64425581a10afa 0x95c2d689131492 0x10540d580f507e6 0xfa4296874107da))) (q (q (w 0x2ecc1f1800b05f2 0x1a642b6868f01aa 0x13c442f40258ace 0x96c0b8805900ee) (w 0x95c2d6800b004a 0xcb40d580f507e6 0x11ec1f6841507c6 0x1a645d98741120e)) (q (w 0x962b6868f0ace 0x33416281fb10bd 0x5c402c8139027a 0xfcc14b85ad04b6) (w 0x11ec1f1832d0356 0x105448380f5024a 0x945d9874107da 0x159c34c856d0d1e)))) (q (q (q (w 0x4e40b8860c819b 0x213c38f83450172 0xfcc12b85ad019a 0x241c07a81250356) (w 0xed43a083ed082a 0x1a642b6868f004a 0x2b0a012cbb30ace 0x18ec29e40cd87fe)) (q (w 0x92a06ac3b5024a 0x7429b80a3046a 0x12744e98577036a 0x3544e683e1092a) (w 0xfdc14b890700b2 0x6ac219817107f6 0x2ecc12b85670d32 0x15b4347874107e6))) (q (q (w 0x356168802504d2 0xf8424a8577096d 0x33406a40f5939a 0xfb416888390356) (w 0xa5c3a080251766 0x15b434785670d32 0x15dc47f40d584d2 0x26cc0f088010316)) (q (w 0x3d44838009076a 0x20e406a860c81eb 0x95c2d6802505a2 0x1d041f683f31766) (w 0x96134856d0d1e 0x6ac0668ac70d7d 0xfb432b88390d3e 0x2ecc35b82570d72))))) (q (q (q (q (w 0x942b38699052e 0x15b4347874107e6 0x195a066c2d104d2 0x105453d82d1138a) (w 0x16dc35b80cd08e6 0x2ecc2b386990b62 0x1a3c1f9802507da 0x3d2012c7410ada)) (q (w 0x1a3c012847b05a2 0x159c34c82690ada 0x963a08bb3052e 0xfa2066c2f306e9) (w 0x14d429c848d017e 0x90455940d58aee 0xaec27585a681eb 0x2b041028620836b))) (q (q (w 0x96e1ce88fa837f 0xdd63f782d51251 0x25421f1c1bd12cd 0x157c1ee437d86fa) (w 0x47608e863287ff 0x15ba219c50110a1 0x167a21bc5410b7e 0x1f5420844458ab6)) (q (w 0x2a2a22ac4dd11d2 0x131c24b4457845a 0x144c266446b8a32 0x2ac0f0846b091a) (w 0x179400c81a90596 0x1f41b18ae9059e 0xe342f68b83154a 0x11ae50386988033)))) (q (q (q (w 0xd461a8845f0841 0x117e21384290e6d 0x1a6207ec0fd0f81 0x1644d841998332) (w 0xb7417485ec890f 0x1b0c29544898df6 0x188c06e86aa898b 0x13c653888f4899b)) (q (w 0x144e52087290d75 0x1a6228bc38906c5 0x23443bb45298a7a 0x239c34c453b8a3a) (w 0x165638f86988a7b 0x22322d6c1ab109d 0x1c0434c45b1802a 0x171621a89f68b7f))) (q (q (w 0x1a340ad848502bd 0x57428084ff0cae 0x29a445345e1914e 0x1a3c2af869a8bfb) (w 0x229c0ae85fd07ea 0x1a5c2f08ba28bfb 0x57c182869d0b06 0x542fe88a702ba)) (q (w 0x114600a84508bc3 0x1474102822d0ed2 0x17f456083a90682 0xc1434e85e10736) (w 0x816453815d02be 0x2422f0c01512a5 0x153440045fd9442 0x1434428454d91aa)))))) (q (q (q (q (q (w 0x160600a85808c0b 0x5e2306c74b0d31 0x11ec4fc4179802a 0xbee00a82fa8c2b) (w 0x1a6231bc0151155 0x90c34c42418482 0x91612286988487 0x1a622a3c5470d31)) (q (w 0x14dc34c454b8a96 0x14d629a86988a6f 0x1a6229cc5390d31 0x148c2aa447b88f6) (w 0x155e29185568aab 0x120231dc70f0d31 0x14bc34c44818a46 0x14ce29986988a5f))) (q (q (w 0x93a296c52d0d31 0x148c1dd424f8a46 0x150e2a186988777 0x15ca2a4c5490d31) (w 0x542ba4573802a 0x15be00a856e8aeb 0x1a622b8c0150ae1 0xed434c43b38766)) (q (w 0x14c62988698876b 0x20da2ccc0150b31 0x148c126463d802a 0x15162a28698849b) (w 0x1a62124c2490d31 0x148c3a34247848e 0x1aae291873e8d0f 0x1ec223fc52308fd)))) (q (q (q (w 0x213c34c46b58a46 0x11a600a84688d6f 0x1a6235dc85b0d31 0x114c34c46bf90e2) (w 0x1b3e46a869888a7 0x1a62369c8d90d31 0x543cd46dd8de2 0xf1e1e386988de3)) (q (w 0x1a6237ac8d70d31 0x148c46546ff910a 0x1c3e4c886988e03 0x1a6238ac9a10d31) (w 0x12dc34c47179346 0x1c7e4588698896f 0x19ca390c9b50d31 0x23c434c4673802a))) (q (q (w 0x178e2f186988e4f 0x1a62395c7490d31 0x212434c4737914a 0x1cfe29189288e77) (w 0x154a3a3ca1d0d31 0x29e434c45538a46 0x1d2e4e686988e93 0x1a623b6c8eb0d31)) (q (w 0x2bac34c47799586 0x1e6e57686988f2f 0x1a623cfc8dd0d31 0x2acc34c47b1908a) (w 0xa9e15386988f73 0x1a623e0c9810d31 0x2aac34c47cf932a 0x1ab629186ac8fc3))))) (q (q (q (q (w 0x1b123f5cb4b0d31 0x200434c46c58a46 0x12d625a86988fdf 0x16d23f9c8590d31) (w 0x2e3c34c45b5802a 0x201e4fd86989003 0x220a40ac52316d5 0x148c5c4481d8a46)) (q (w 0xebe1d786989047 0x1a62104c5230411 0x148c0ed482d9702 0x20be00a8a0483b7) (w 0x2c4a0d5c1ab0d31 0x148c11d4837802a 0x203e00a880e8477 0x1a62420cb090d31))) (q (q (w 0x1e8434c43d987b2 0x211649586988f43 0x2c32424ca0b0d31 0x541b8484f802a) (w 0xa16142869886e3 0x262a342c6850d31 0x148c4b248578a46 0xf3629183cc90b3)) (q (w 0x1a62366c5230d99 0x252c34c47598eb2 0x217e489869890b7 0x1a62259c4b30d31) (w 0x22fc34c48639492 0x21ae51e869890cf 0x1a62438c8b30d31 0x1b9c34c47c98f92)))) (q (q (q (w 0xd7e1af86988dcf 0x1a62252c4a50d31 0xef434c4881935a 0x3d607a8698877b) (w 0x1a62405c80b0d31 0x105434c409f813e 0xa0e1418698882b 0xdd200ac01510c9)) (q (w 0xd4c34c43758a46 0x21965cb869886a7 0x1a6206ac0d50d31 0x148c26640818102) (w 0x148e2d68698899b 0x1a622a6c54d0d31 0x2c3c04845ad8c2a 0x19e415086948c2b))) (q (q (w 0x156c04842a18c86 0x220e2b480908d33 0x2422b1c5630121 0x1b3404848858dbe) (w 0x20be417868c911b 0x195a44dc3cd0121 0x11f43d848a58a0e 0x4cc09e48ab850a)) (q (w 0x1843c748b1816e 0x22ce2b280908f1f 0x52a277c4ef147d 0x256a45ac68d06da) (w 0xa7433548bf886a 0x232e33680909187 0x1a3a468c2d716ad 0x235e1e688d59166)))))))) (q (q (q (q (q (q (q (w 0x17d246cc1110149 0xb121e8c2db07a2 0x97c14948dd83e6 0x2386284809084bf) (w 0x2d0a473c17d13e1 0x2cc423148eb84ae 0x1e4c0b6869111db 0x19c16a8369145e)) (q (w 0x136a16ac5490b4e 0x195c3d684db8b1a 0x152c29d822903da 0x23c62a1859d1152) (w 0x152c454819105aa 0x23f4252870891fb 0x150c2a482d50b3a 0xb562a588a90322))) (q (q (w 0x1c2c475835f0369 0x9a42b6868f0ace 0xd7c15d86808b3b 0x13ac2ce885f0e8e) (w 0x1a3c12b856b0ace 0xdbc305459d8ada 0x1a0634886d70d1a 0x247a36bc59d0121)) (q (w 0x15dc28d43998732 0x22a629f85708a37 0x1cfa47ec89f0d1d 0x7cc39f49138582) (w 0x22fc16e83110a42 0x200c27587d90792 0x154a188c18f0d6a 0x1a322a9c18f0576)))) (q (q (q (w 0x16742b94803825a 0x1a6c27585a30a7e 0x8bc275853a8ae7 0x22fe3c9851c8a77) (w 0x5aa48cc4eb0d7e 0xa0c29c80bf07a2 0x28bc2a485a1078a 0xa4c48c816d136e)) (q (w 0x15cc15d82c103e6 0x62c0c782690622 0x5aa05fc15b09d6 0x5b44db83930de6) (w 0x56c27882c109d6 0x1e8c46984b88507 0x168c0d5835f0a92 0xa4e275873f0b4e))) (q (q (w 0x11f205fc0bf0506 0x1ffc39f87b909a2 0x56446480410086 0x49c029824b027a) (w 0xa0e275818f0596 0x6a4141853b02d9 0xa4c0c5800b05a2 0x8f2141c26902b6)) (q (w 0x15c34a86331662 0x173434681e503fe 0x13ac117821105a2 0x79616586790012) (w 0x49402d85f50275 0x9ec0f2816d0196 0x56c05f86910502 0x1a341b785c680b7))))) (q (q (q (q (w 0x19c21288c905da 0x1a44305816d0d36 0x249c165813083cb 0x8bc0618077004e) (w 0x16c141800503ca 0x16e05f815b0502 0x28c054802d0eed 0x13ac1178071009e)) (q (w 0x26c0fc8106809f 0x171c34683690132 0x23243ff869308da 0x49c029813d084a) (w 0x182c0b6869b0596 0xb4432b81a9009e 0x35c07780e90016 0xa04275818b00b6))) (q (q (w 0x2fc34882930d1e 0x25ca027c26902b6 0x11b42ec8a4f0632 0x16345e18695038e) (w 0x17340ff868d0b9e 0x844073827f04fa 0x190c34d8057045e 0x13ac0f388a713fe)) (q (w 0x13c05f82930d1e 0x2fc0ad82810a26 0x26dc598888a809f 0x13ac289869b0d22) (w 0x2fc14082c102b6 0x200c32b404f809e 0x13ac0b6821105a2 0x2cbc0f982c10b3a)))) (q (q (q (w 0x1d344c240538576 0x229a02dc15b157a 0x13c160805b00a6 0x6bc44d874680a7) (w 0x8bc2e68211144e 0x1674027805302da 0x12bc1cc409989d6 0x26c46480668137)) (q (w 0x12c45d3409b89d6 0x177c55d861e817f 0x30e02780990136 0x30c48a80bf0d29) (w 0x27fc2758747079a 0x13c02980990136 0x13c02d86910b3a 0xb042758ae2809f))) (q (q (w 0x289c1148a7680a7 0xa74266405b8316 0x10f448388fb0d1e 0x1d1c0298067084a) (w 0x14e160804f09d6 0x244a04cc8cf1199 0x1674218409b80a6 0x14c506865714e6)) (q (w 0x1eec1b4812e80a7 0x220402780531032 0x26c2d38439084a 0x182a029c4eb0582) (w 0x1a4a05fc691105e 0x146424f8b670b72 0x11cc30680bf0f46 0x8a40f686570f5a)))))) (q (q (q (q (q (w 0x63c02985cd045e 0x2204027859d0316 0x26c2d38439084a 0x1b5a029c4eb0582) (w 0x24d428e409b879a 0x195c11489c70a36 0x2fe34984eb0a16 0x26a061c3cd0b01)) (q (w 0x149c02d409b817e 0x13ac2d1873f0a7e 0xab408e877e817f 0x14c1348239017e) (w 0x2fe1e6859d0136 0x2f42d383951281 0x128c43d8af90902 0x19e205ec4eb00b6))) (q (q (w 0x14c05e8553017e 0x26e13484eb0136 0xda4029804f11d9 0x2f634884eb0a3a) (w 0xa5c34686810685 0x23c424686c0817f 0x8bc027859d017e 0x146419a8bc7084a)) (q (w 0x25043a3833b0972 0x168c1e784410136 0x13ac05e81f30b4e 0x13e029811d00a6) (w 0x2f1c34a858d03c5 0xb242d183cf0882 0x13ac33c82bb0b4e 0x13e02780530b3a)))) (q (q (q (w 0x242029c98310bd 0x2f6027859d03d6 0x2f205fc4fd0e51 0xa5c02780bf165e) (w 0x13c27586bf0f26 0x7cc45f40bd8136 0x13ac35f80bd0b4e 0x19e205ec09b009e)) (q (w 0x21c2b840bf836a 0x168c29f86930862 0x1eec0f586790576 0x167405e80bf0e52) (w 0x13c27586bf0f26 0x101414040878136 0x2f405f8729010e 0x1a6c027809b00a6))) (q (q (w 0x13e04d804f00a6 0x1a52029c3730c79 0x2322043c68d0b62 0x15c056409b92fe) (w 0x157c04340bd845e 0x23a41fc897f0d1e 0x10f447d869b0bae 0x10ec16e88a70bae)) (q (w 0x193a043c8a7087a 0xc1c4ee40bf802a 0x1a8c5d8868e820f 0x4be21c85d7023b) (w 0x1a520d7c12d0cad 0xe8c2d8852b0d86 0x1a342e0878d0fee 0x2920f1c3cd05a2))))) (q (q (q (q (w 0x78c038804d0626 0xc3433285670472 0xb2c33c8489059e 0x187c34882dd0bbe) (w 0x10ec21c815b0bae 0x472097c12f087a 0x5ac21a815d0fc6 0x1b342c0411d825e)) (q (w 0x2fe10480be825f 0x4a0f1c36907ad 0x8b42c94013874e 0x79e12c824c83cb) (w 0x2420f5c81b0d3d 0x1f4c34e41ff89f6 0x84649d89fe8413 0x8a603a86fb06c1))) (q (q (w 0x8f601e80470271 0x9f632b88a50c21 0x1a4213fc17b104d 0x82433c428187ae) (w 0xb6c1e2805e8413 0x183c58a846280bf 0xa4e39180908507 0x8f60ad823d114d)) (q (w 0xc8401e8b6305b9 0xf637d80750452 0x274a114c3ff0d35 0xfbc37c42ed85a2) (w 0xeec0d5431187ca 0x15459f813c8627 0xc8616d831280ab 0x19aa1a1c9031131)))) (q (q (q (w 0x266c4774361960e 0x2421b7c2db05ae 0x11a4347425784ae 0xe4e16888a486e7) (w 0xcc408580b10219 0x42e1f082fe8163 0xcc623d8903013d 0x13744ab894f0e01)) (q (w 0xe6624f88a8872b 0xf1623d87151071 0x2b7a1bec37d0fc5 0x20843cd87ad03da) (w 0x178c45c41ed88f6 0x241a1e7c18f0482 0x1c921e8c5431202 0xfac37c43e58fb2))) (q (q (w 0xcf4479440585e6 0xc3a218c47b0dea 0xca43bd875f0a8a 0x135430689b309c2) (w 0x1d2c12e82a90322 0x1b740db85350a52 0x11ec4f38007000a 0x80a12ec46b034e)) (q (w 0x14740e3821f0ece 0x1c3c4d9838f1472 0xee4202872705ba 0x1b740c9825d0e2e) (w 0x195c003847b13ce 0x12da0d2c46b034a 0x11ec0d2825d8aee 0x69623581a70dba))))))) (q (q (q (q (q (q (w 0x27a154c8bd0321 0x11ac10b830f9366 0x6960d2847b13a6 0xc3a1c7c3b310b5) (w 0xb5c38f43b388f6 0x1e7c1e38a390976 0x1bd426a82410f62 0x6dc23d83b30092)) (q (w 0x10ee0d2846b0dba 0x14da236c47b128d 0x12be23d82750aee 0x9d40f683cf0e6d) (w 0x12bc23685d304ee 0x69436e846b08f6 0x69623d830f0876 0x5ca13ac4e3013d))) (q (q (w 0xf8451a42778ebe 0x1afc43682d7061f 0xf3e23d81a504ea 0x24c221dc2eb126d) (w 0x56c16182d102fe 0x11c429482a510f2 0xf3c2d384e50f6a 0x12413b843b0a7a)) (q (w 0x11ec13a86bf0dea 0x1cea13ac3b3034a 0x14d436783f30aee 0x9d40d2847b061e) (w 0x10ec43682d704ef 0x1c5437a81a508f6 0x90447f42c388f6 0x92a120c47b031a)))) (q (q (q (w 0x212412084d5033e 0x1c5c13b424188f6 0x1ee4163882884ef 0x6c41058b2111fe) (w 0xbbc38f8a130dfe 0x11ec16b88e30612 0x7c42648275034a 0x6c638b83b30586)) (q (w 0x5540ad876b0c85 0x6342ac840708e2 0x86412882c70352 0x24f417b834104ea) (w 0xbcc37f82dd067a 0x9dc371806108f6 0xb0c26481a50362 0x15620aac7170766))) (q (q (w 0x296a105c18d0956 0x1bfc24b820b07b2 0x9dc48182f302aa 0x7c438b81b105ba) (w 0x6941d982750586 0x4844dd415588f6 0x6ac1e8406b80d6 0x6c6166891a834b)) (q (w 0x190a0f8c0891331 0x58e30f860b02c6 0x1d22105c5450819 0x210210cc4b50e32) (w 0x180434742758e2a 0x54a13bc2df05e6 0x16cc03783570836 0x1b443e086c88587))))) (q (q (q (q (w 0x1434452850b0d52 0xe6429b42ef8402 0x64c2c6847b1092 0x1584136826f046e) (w 0x70c2bd811484db 0x29740c8815b1356 0xb545b081d111ca 0x6145ad82450172)) (q (w 0x21c440085290fde 0x26cc46882d7076a 0x138c37a831f0a46 0x163423d809f02aa) (w 0x129c0c182a8830b 0x2c17c86dd0e1e 0xc7c19a8523030a 0x138c4d986f50092))) (q (q (w 0x163423d809f05ae 0x56c3b88954830b 0x14dc2f18267022a 0x644390824311a2) (w 0x5c0c2872303aa 0x27c4d9846b0342 0x61617c815508f6 0xaa63a2812d0d3d)) (q (w 0xa7421586db0121 0xaa6154881b0a1a 0x56c2d589170a39 0x137c37a81730552) (w 0x55423d89b30e1e 0xa945bb41738cae 0x1c3c0b984dd0b4e 0x684189818504ba)))) (q (q (q (w 0xfa44d981a7002e 0x27c5ae86dd08d6 0x279c30487270e2e 0x5ce23d800705f2) (w 0x74452e819d0321 0x4020c2c4910e36 0x60c0e8419d814e 0x86c0ce418385ae)) (q (w 0x6f40e0811502b6 0x29740c884a70386 0x2e40c288490306 0x200429483e9048a) (w 0x2c46883b510e2 0xc7c19c83230a46 0x26cc27186f50666 0x11ec04f815505ae))) (q (q (w 0x1c54367418382e6 0x9020c2c47b076a 0x2cf20cec24b13da 0x7740ce8737031a) (w 0x27c16b89b3066e 0x5cc0c2800b08f6 0x137c00583370d8e 0x5cc0c2809f08f6)) (q (w 0x70c05384d2833b 0x1cdc0c8824116be 0x195c587847b0f52 0x64c56b868c814f) (w 0x190c053818d14b6 0x137c0ce8b0f059e 0xcf449e803b0cae 0x7740eb81df0dea)))))) (q (q (q (q (q (w 0x5cc0c2800b0092 0x11ec04f89b3038e 0x210c3d881908077 0xf843a540a788f6) (w 0x75c0ef80a713a6 0x26cc0b9800903ba 0x60c01d847b013e 0x6a40c5882a814f)) (q (w 0x14a44248245042e 0xed4438880101aa 0x5cc01d80a70016 0x60c23d809f1366) (w 0x29e50c86908077 0x35634780d70e39 0x22f20b8c17112f1 0xc542e44085810a))) (q (q (w 0x61628488828307 0x6762a6854b0fdd 0x142042c08511f1 0x69e0d584410676) (w 0x11aa0dec6fb0c59 0x860b9802105f2 0x2420b9c9af0f99 0x20ca0e0c3f30ce2)) (q (w 0x27a417641c38a1a 0x5d403e815883a3 0x7761fd874082eb 0x11c207dc0fb0075) (w 0x1d2210bc7e3086a 0x9e43f9872b091e 0x9061da896c8437 0x111a0d6c2c90359)))) (q (q (q (w 0x9a447542458286 0xa60a1802884bb 0x191a154c5030ac5 0x15b413842d58abe) (w 0xc3e56a8abc8613 0x12fa189c6250d1d 0x58442743998a0a 0x460ed801082c3)) (q (w 0x57a1d9c3fb0b69 0x572049c9ff0126 0x56c453815f090a 0xf862c08664879f) (w 0x228a20dc7a702b1 0xeda21dc47d0a66 0x7e61bf84df03f2 0x2421dbc7d912a1))) (q (q (w 0x1c7434744418d5a 0x3c09080b0888f 0x534389829d07ae 0x3e06c8165021a) (w 0x1a5a058c7df0d29 0xb442eb410d845a 0x175a090c10908ba 0x6434941658212)) (q (w 0x1da40b586970d2a 0x1404452810902b6 0x4840b286570a16 0x1174084865108ba) (w 0x1a5c2808ba68033 0x59622e89ff0243 0x74616582cf03a1 0x123426087890a3d))))) (q (q (q (q (w 0x18821aec35b06ba 0x97c3c3813b0f12 0xbc1ae849b0946 0x163c23d402f8352) (w 0x231c18441a988e6 0x1d2c26582390a22 0x1e1c52e43098352 0x5c2518511022a)) (q (w 0x1a3a00bc49d092a 0x7c633c81f10b1e 0x2c9c064805f0f45 0xbc0c683e3049a) (w 0x2c09280cb02b2 0x199423d847303e2 0x27fc0ad87e705a2 0x1f6c4dc82cb02da))) (q (q (w 0x6ec593405f93fe 0xbc1ae835b022a 0xb4409280cb02b2 0xbdc0ad89ff02da) (w 0x2c2ee89d4805f 0x26e402f82f7005e 0x27fc0ad87db0692 0x20c20d402f82da)) (q (w 0x4940e8815880bf 0xb4417b805f0016 0x1f6c4ff405f82b6 0x1e8c06980168107) (w 0xbb416889db0596 0xbc04189b900be 0x5e0b689ff02b6 0x1a4c168850b0cad)))) (q (q (q (w 0x17e1c98694805f 0xc9416583090cf1 0x1f6c06b80c11292 0x3cc332800b0d1e) (w 0x5c07780f101d2 0x27fc0b2802f00be 0x5e00c845d0c3e 0x2982017c47b0e95)) (q (w 0x5d408b880b0b66 0x187c5c1800b01d2 0xd8c18a89db0032 0x17b4179868f00fa) (w 0x1f6c00b8121071a 0x15c1608140802f 0x20e11c87b280bf 0x2c9a074c37708bd))) (q (q (w 0x48c33c40ef8462 0x45611389fe81e3 0x6aa0b2c77f0cc9 0x1d04048418d8b02) (w 0x7c623d88fe83a3 0x17e065805f0321 0x5e2113c0f71049 0xc4438e424d8a02)) (q (w 0xc2631b866485db 0x1d04346850d05c5 0xfec16782cb0cca 0xc4616886570112) (w 0x7421adc85907d1 0x1434597835d87f6 0x199416886570d1a 0xc444cc82cb059e))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc048431181fe 0x2ac19f80a286ef 0x2ae01d858c8147 0xbe41ad4393879a) (w 0x117600380ff0837 0x177433c8bab0d29 0x2022236ca9300c2 0x45c0ab89990746)) (q (w 0x117401d82f907d2 0x540e0448581fe 0x2a541f988f50e82 0x6ac33286570ca2) (w 0xb3c16880770112 0x117401d848502b2 0x22618880ff02b6 0xbe4044835b0155))) (q (q (w 0x2232044c0ff000e 0x28dc09840ab8cda 0x2aa0e0c007000a 0x195c4cc86d9059e) (w 0x22407f881d05a2 0x295c178878a8157 0x3fc003800506b6 0x182c0b4863285e3)) (q (w 0x194430f82f102d3 0x2ac49c89990622 0xb44044847f000a 0xbc607f881d0596) (w 0xd6c52b84870651 0x24e417881c102d6 0xb4416589990156 0x56c23f881d02b2)))) (q (q (q (w 0xc4407f8007000a 0x2cbc1bb40ab8112 0x266432b86d90383 0xb3c16882cb0cca) (w 0x1de04480ff00ee 0xb2c59780891109 0x3fc1d781ab11ea 0x56c18886510156)) (q (w 0x2260448b2900ee 0x1f8c23881cf0355 0xc4403b86510156 0x231203bc15b0112) (w 0x226056813d0372 0x22c113825f0281 0x2f4118819101a2 0x9c05683fb01ee))) (q (q (w 0x229c379805902b6 0x2ae03b83f513fe 0x26cc34a829b0cf1 0x9e40f082370a66) (w 0x22c404482ad03e6 0x1c00282c70266 0x2b411a8657003a 0x1640ad80a500f2)) (q (w 0x19e2044c9ff114e 0x7dc279870d115e 0x1a54196852d068e 0x15e4349803b0932) (w 0x2ac4c780890cca 0x1400d881d0642 0x1841fd80f7000e 0x2b410f801f003a))))) (q (q (q (q (w 0x29403d80790cae 0x1bcc02c815b004e 0x1dc1fa89ff114e 0x57451b81628037) (w 0x6c03cc5d7003f 0xfd44ff401b80ee 0x1dc055c1630113 0x2f4013811e817b)) (q (w 0x1dc00f402780ee 0x168439140bd87ea 0xbe4349855d0bc2 0xcf41fd869b0fb2) (w 0x1a5c37d868d0de6 0x27fc2eb83ef145e 0x3fe03b801b017a 0x1dc05e88df0bad))) (q (q (w 0x1a6c391857e839f 0xfbc517869707f6 0x6c05e89ff0bae 0xc641cc41e180ee) (w 0x7425d849908e6 0x237416280a30316 0x4e434a80d109b2 0x56c1dd81330076)) (q (w 0xfec18688a7004e 0x1a5c37d868d067e 0x1a744ff83ef145e 0x7843498393000a) (w 0x6c3ec833d0b42 0x1bcc07f81cf000e 0x1dc05e85d701ee 0x68413c8308803b)))) (q (q (q (w 0xfec34d80f70726 0x1a34517869709fe 0x27fc2eb83ef0df6 0x14c403b80bd0036) (w 0x218434982f907d2 0x64409981390226 0x9942f485550582 0x140ad801d0a7e)) (q (w 0x1f6407b88a7000e 0x1bcc19f83fb0d36 0x175c1f78a2f0d2e 0x1dc00d80bd13fe) (w 0x19942b0859e803b 0x1a4c21882c70d2a 0x1a5c1fd869b0afe 0xfbc37089ff145e))) (q (q (w 0x175c15e869d0036 0x1dc05e88a7003a 0x9c20d8692804f 0xaf434e85830afe) (w 0x3dc4538007003a 0x28bc34b83fb0d36 0x2f44ff85d707de 0x20fa00ec0770036)) (q (w 0xeec21886950632 0x1a4c17c83e90746 0x169c34e85830afe 0xfec34d80f7000e) (w 0x28bc34b833d0dc2 0x27fc1f786fb0d1a 0xcfc0ad87d9003a 0x175c453801b0de6)))))) (q (q (q (q (q (w 0x744588077017a 0x229c3ec86f3067e 0x1dc00d80bd0bae 0x237200dc15b000a) (w 0x13413f813d01a2 0xd5c18c8694803b 0x1c04104877e804f 0x11f41bc8337105a)) (q (w 0xc5c37d83630dd6 0xfbc16e83fb1006 0xb3c33287f703ba 0xb4432b867902ae) (w 0x45c0b580f302da 0x9a03bc131018a 0x16fc1f480fb05be 0x14340058581076a))) (q (q (w 0x564332868d00c2 0x56c03b82cf02ea 0x5b416886570036 0x1a4a013c16b01e6) (w 0x1434285868d062e 0x3cc0b682d10cae 0x95c54c407782d6 0xb416e834703fa)) (q (w 0x1df434a40a3814a 0x134421785a7055a 0xc3451782dd067a 0x16041f781a70146) (w 0xb4432b867900ee 0x11c08b82cf0cca 0x1c40ac80450072 0x5ac079816d004e)))) (q (q (q (w 0xfb40e8402782b6 0x203434640398cca 0x1161f482df0d2a 0x6c02283b10015) (w 0x1841688657152a 0x6c4c9815b02b2 0x79c09d4045804e 0x3243f28a6d01f6)) (q (w 0x5c409283b1019e 0x56c3c680450016 0xb6c01382cf0036 0x187c00c8038808b) (w 0x11417a803981e6 0x1163488027059e 0xe634882cf0071 0x11e17a81710015))) (q (q (w 0x6c022807d0072 0x6c0234039804e 0x144244404580fa 0x116022878d0df6) (w 0x29405481bb0061 0x11e09380fc8063 0x10fc5df833b0061 0x13402381ab023a)) (q (w 0x56c079878d00e2 0x640c640478036 0x22d434a40718c3e 0x7ec16284e309d2) (w 0xfa416f8183068e 0x4f409c82630176 0x2c346815700e2 0x56c30f80310032))))) (q (q (q (q (w 0xbd416786650036 0xb5c01c8045008e 0xa6200cc02700b2 0x6c0054071824a) (w 0x56c02c807100ef 0xa6c34a40a385ea 0x16c434140bd8472 0xab443b80bd0cf6)) (q (w 0x2c09280cb14c6 0x17040d583410ace 0x6416886570146 0xbd416786650036) (w 0x16401c8045008e 0x2f432b4019804e 0x2dc16882ad10ee 0x199400d800b02b6))) (q (q (w 0x1da051c2f5059e 0x29ac34e407785ea 0x234405c86950b2a 0xb4409c82ad10ee) (w 0x2dc0388697076a 0x19e40518077024a 0xcec1998a2f067a 0xbd40ad80590032)) (q (w 0x9c01c8045008e 0xab426280bc8033 0x2ec2b382390276 0x1fdc32b83a3076a) (w 0x56c09282dd05a2 0xbd419482cf0cca 0xbd4022801b0016 0xe402280470cf2)))) (q (q (q (w 0x472023c019004e 0x11c0d5843f0de6 0xe401380450032 0x49c5ce40198d22) (w 0x12041db86f28073 0x185c4f082f3076a 0x6c13487ab0d26 0x27aa022c6570ca2)) (q (w 0x11410f8a93110e 0x4940ac83ef00c2 0xe416786650016 0x6c0ad82d10cae) (w 0x8a022c65101e6 0x2c00d815b024a 0x8e32880f30036 0x195c167850d07c1))) (q (q (w 0x1140d5868d05a2 0x138c274846c808b 0x195c00481fb058a 0x4e409e826305a2) (w 0x19440798159006e 0x640118127008a 0x742023c02702b6 0xb4432b850d07a2)) (q (w 0xe7c16786650d1a 0xdc0218047068e 0x3cc0ad812702b2 0x9c02280230ca2) (w 0x289c5d940778032 0x195c46e88030e82 0x98c167866505a2 0xd1c1cf8139027a))))))) (q (q (q (q (q (q (w 0x56401b8043008e 0x1944079815b024e 0x6401380450046 0x1dc1fd86b48147) (w 0xd1c1cf80a31202 0x4f41318043008e 0x3cc0ac80370272 0x8c09380450ca2)) (q (w 0x1bcc013815b0032 0x2a4a011c0190ca2 0xd8a01bc21f0a3a 0x1c9434980370af2) (w 0x1c419c8345067e 0xb3c33286f30016 0x8c16880390cae 0x6432880f3008a))) (q (q (w 0x6600d815b004e 0x27bc1b7875f0c29 0xfcc30f874102d2 0x640ad82db07ea) (w 0xb4432b82cf0cca 0x11c2011c0190fc6 0x1a72013c15b0356 0x19e4319869b14aa)) (q (w 0x85c418842514ca 0x9e01383f302b6 0xfc43f183390061 0x1f441a801b02b6) (w 0x641c883f5004e 0x28dc12a80198046 0x8c1fa81628047 0xafc0c840238032)))) (q (q (q (w 0xc60a58694804f 0x113201bc35d0bad 0xfec34880398d56 0x2022022c0190bae) (w 0x16f434d40478e1e 0x3e43a1844c80e3 0x11403880470746 0x1a5c32180f10d22)) (q (w 0xfe44ff868d145e 0x6401185d707f6 0x1a3437a8030808b 0x11416f82fd0072) (w 0xfec37086f3067a 0x1a342eb836907f2 0x27fc51786970d22 0xfbc00d80190046))) (q (q (w 0x8e00c80230bae 0x642eb897b13fd 0x239c0af40318046 0x8c018838b02c6) (w 0x6b432b40238032 0x1a54339886a8063 0xe40fc83b28073 0x8c05580510016)) (q (w 0x6c1fc83ef05ba 0x26ca01cc0190d26 0x1e9424581c708e6 0x1bac4a8806105be) (w 0x1160cb855d0a16 0x1a540e58a2b0f21 0xe43328197008a 0x19e40ad86570a16))))) (q (q (q (q (w 0xfbc16e80590d26 0x229c01180ab07f2 0xe600c83f50d36 0xef434e88b70d2d) (w 0x22c40c882bf04ca 0x11f4015822d022a 0x1bb405280a906f2 0x144005803900fe)) (q (w 0x1a6c349801b02b6 0xfe41f782dd00b2 0xfd445380230156 0x64055811f0032) (w 0x1160a286908073 0x1a4c34d855d11c1 0x175a01cc0390d1a 0xe400c83f307f6))) (q (q (w 0x148424f856e8073 0x13fc01b40478ab6 0x1a5c1168046806f 0x1a341668665006e) (w 0x1a6c34e854107ca 0xdc3e28656806f 0x1a340d583fb0d36 0x1a741a0833507ca)) (q (w 0x644cd88c905ba 0x11e01c83ef0046 0x108c25f83bf0bd5 0xc641a384d70842) (w 0x202c34a832d0a0a 0x45c05780090906 0x13a454c40718d1a 0xb3402280970d3a)))) (q (q (q (w 0x135c0fd877f0cca 0x1de156801b02b6 0x14341ab83510bf1 0x195c1668164812f) (w 0x1dc1a38315012e 0xfa434682df00e2 0x25a415686790d36 0xfd41fd8117018a)) (q (w 0x11c02c81390282 0x56c1ea83f905ba 0x3b400480230032 0x224065803907de) (w 0x11e00c82550032 0x1c6261822d0cad 0x23040a0803f11b1 0x1de4ff88a702b6))) (q (q (w 0xd044ff8037035d 0xf9434683ef05ba 0x229c1fc88c9128a 0xfd41fd869b0ab6) (w 0x1dc4a283e50356 0x1341fc80390046 0x229c00d80470016 0x1de00c83f513fe)) (q (w 0x109446485970d39 0x2b1434a4089914e 0x207c00e84d709c6 0x19e40ad8089068e) (w 0x764ff88a7009a 0x1f3c40f819b0d29 0x1a3432b801d0356 0x10c0208073007e)))))) (q (q (q (q (q (w 0xe401180610422 0xfbc1fc82dd0cf2 0x11c00583fb0d36 0xfd44ff88a70036) (w 0xfe03b82ad0032 0xc6426b807109e5 0xec11e8695068e 0x27fc453804d0356)) (q (w 0x135c02240718d1a 0x13411e8346808b 0x195a039c9ff114e 0x251409a8037003a) (w 0x1a74038804500e6 0x43c08881f3123a 0x294054868d0056 0x1dc156803f019a))) (q (q (w 0x2c16e869b009a 0xfec45389ff0cf2 0x11c1fa83ef07f2 0x8c00c801b02b6) (w 0x2cbc00c80790072 0x1340d5813c8033 0x640ad812b037a 0x4a40658240803b)) (q (w 0x6400d800b0c76 0x175a011c8a70bae 0x291405640378de6 0x1f3c19e80610d26) (w 0xdc19184d10096 0x1340ad82c90cae 0x4ac163866503be 0xae415a81910056)))) (q (q (q (w 0x644538023003a 0x175c1f789ff0bae 0x6ac1a386f2803b 0x2400d804b0422) (w 0x229c011804d0256 0x28ec4ff85d70032 0x18400e869509e6 0x230415e82b90d1a)) (q (w 0x6c02582110356 0x8c026812b0012 0xde453801913fe 0xdc51782310159) (w 0xad406981910056 0x6ac46086af0572 0x6c0ad804b0422 0x6409580090bae))) (q (q (w 0x27fc4538023009a 0x34415a8136806f 0x19843ce869c8073 0x230403782ad057a) (w 0x1bec34681ab0f7a 0x8c434b8b2b01a6 0xac3c080a5043e 0x76402086570322)) (q (w 0x7434a81c703a6 0x4ac4ff804d0072 0x642eb88a70046 0x34c595403f82b6) (w 0xac05283270df6 0x34c3e8803c808b 0x4f409b80550356 0x10c02281910572))))) (q (q (q (q (w 0x7401c803f006e 0x56c011812b009a 0x27fc45385d70032 0xb1c12782aa803b) (w 0x2c09581d30047 0x63c02b82b90bf6 0x175c00c801b02b6 0xde00e89ff114e)) (q (w 0x56c00c80390045 0xf611882608047 0x6f434681c308cd 0xf434b84450d2a) (w 0xfbc1fd86f30d36 0x644015801d02b6 0x1a744ff85d7006e 0x8c4538019057a))) (q (q (w 0x4ac01c8009003a 0x56c00c85d7114e 0xcec15288c0803b 0x2cac069830d05ba) (w 0xac00e8041014a 0x56c09580390322 0x27fc45385d70032 0x6e444e401d806e)) (q (w 0x4e40c8802b124a 0x2c09480cb0072 0x6400d815b003a 0xdc4ff88a70bae) (w 0x175c45389ff148e 0x6c084801e8037 0x741fa861e803b 0x6600c82cb0036)))) (q (q (q (w 0xfa200dc4e30d6d 0xbdc4cb401d93c6 0x190a002c005154a 0x212008c6910022) (w 0x112433f401f88f6 0x4c2ed845e8047 0xa741eb88bb0602 0x2be41e48abe8027)) (q (w 0x1492015c05710de 0x39c31f4037874e 0x128c22b40398d1e 0x19dc4ae868a807b) (w 0x19ac0b0862e807f 0x1a3c0a680e70083 0x2dc433f4043848a 0x11e4f28090808b))) (q (q (w 0x1082025caf70121 0x2cc4026c463069a 0x229c4dd8691079a 0x18e202ac2450286) (w 0x109c21683ad115a 0xc02685ef142a 0x37c4dd806b0d22 0x1d840a680e701c6)) (q (w 0x1041228143114e 0x10c06b803a8007 0x229c0018245029a 0x9140d880550286) (w 0x2b6a001c143114e 0x1aac048404180ce 0xb343a14043879a 0x236c16f87d680ab)))))))) (q (q (q (q (q (q (w 0x218c0338191094e 0x1ce434181ab0632 0x7c32b80030246 0x50c02182d30692) (w 0x195c03789bb00aa 0x17fc5a7400380aa 0x1bc00189bb0dde 0x5bc001c0550cae)) (q (w 0x10e1a48043003e 0xe02180030525 0x10e00c84ed0d1d 0xe0018b2f0d36) (w 0x1561e686990d11 0x1543a982cd03b5 0x107a02ac05502f2 0x24c1cd8471084a))) (q (q (w 0x1540ad80190d1e 0x1fb202ac0030286 0x13a451b87570f6a 0x129423787e31142) (w 0x15e47a82cd07d6 0x97433c86fd0ea5 0x1540aa87610122 0x10e42e1406b8006)) (q (w 0x24c102839b08e2 0x1540aa806b02b6 0x22c2001c0030286 0x10943da405583de) (w 0xd2c26e864b0322 0x19943488bc3009e 0x143432b85b30692 0xc30286790246)))) (q (q (q (w 0x1be215834a80d7 0x48c03586910d3a 0x1ae00185b30cf2 0x39c211834f02a5) (w 0xe9c09182cd0cca 0x1ac00c868f0cf2 0xc28686570b66 0x1ce302800280e3)) (q (w 0x1a5403bc23b12ad 0x18ca03cc0030a0a 0xacc042c61f0426 0x199434e80830113) (w 0x1cc33c80790d36 0x1c603880030b6e 0x35c073803b0d1d 0x1ac0aa8bc280e7))) (q (q (w 0x1ae03880030692 0x67203cc01f0d29 0x1cec25381910816 0x1a5423d8a1f0e4e) (w 0x21cc16e40978032 0x5541b7839b11ee 0x24c1028079012e 0x50c038806b02b6)) (q (w 0x143432b85050692 0x1c7446b40038006 0x139c38380d700c2 0x27641b1406b8cf2) (w 0x1a3c53083150026 0x35c03080630e3a 0xf3424184e70e0e 0x28440940718246))))) (q (q (q (q (w 0x10144ef82f316a2 0x25141f240798712 0x1a3204bc39511d2 0xe245c840a38006) (w 0x1ae03580a2814b 0xfac03c8b9b11dd 0x27f433240a98712 0x24fa055c68f074e)) (q (w 0x1a3a056c0a3012e 0x2b9c4ef82df1176 0x120434188a50346 0x1845c3827c815f) (w 0x2de1798ae70e0e 0x10a438380690639 0x293c43f80e101ca 0xb3432b8659114a))) (q (q (w 0x48c05b868f074e 0xc0568481015e 0x2b6051806b079a 0xdd424680a10e21) (w 0xb3440a871b15be 0x6fc0a740af8712 0x1a3c09187f90c4e 0x195c45280790d06)) (q (w 0x1740578481059a 0x1ac0a180a3015a 0x28c04b80aa80f3 0x36431440ad80f2) (w 0x2be35e887d0de6 0x20c37983d70c45 0xda41c4837f015e 0x16dc197866516a2)))) (q (q (q (w 0x19e409180ab0902 0x1ac03c80a3015a 0x2ae2ff867e80f3 0x19f452740ad814a) (w 0x25431880ab11ce 0x50c056868f074e 0x25452f8682812b 0x1ac03c868d0d16)) (q (w 0xd644dd40958006 0x2d6430b40ab871a 0x29c30583a31706 0x2144348869d02ce) (w 0x2960528123079a 0x296416680ab0cad 0x48c38385ff00c2 0x22434e40ab874e))) (q (q (w 0x1a3c3fc80ab0d22 0x22609183cd014a 0x1a6c0448a5f0d29 0x1ac03c868d012a) (w 0xc0c31540898006 0x20c181861e812b 0x20e2db82f30cca 0x1a72052cba10d1d)) (q (w 0x1204497849f086e 0x19e434d80a50106 0x16dc03c868d0112 0x1a3a035c00300d6) (w 0x129c46d407992ba 0x22643181908107 0xe8c5cc406780ce 0x2854318887f102e)))))) (q (q (q (q (w 0x19fc0418067048a 0x1d841af82f300ae 0x13a43da40578662 0x1d6c02781910f92) (w 0x25fc02b82d30cc6 0x1ac0a182f306be 0x1ce404840578146 0x2ddc09f40ab96ea)) (q (w 0x7b423d8099015b 0x2ac283868309ba 0x19fa04cc2cd0cae 0x8ac572851f03c6) (w 0x1d3c04d8067094e 0x264169866301ce 0x1ac0a180570d1e 0x7ec3ea40578146))) (q (q (w 0xdfc3d187c30f92 0x228403d800a80cf 0x19c447875d06ca 0x25fc041835f0662) (w 0x1ee16682f30eb2 0x7b423d83850159 0xeac4484083859a 0x1a542af84b08133)) (q (w 0x1ec34780830d36 0x1ac0a182cd0cae 0x1ee02b85910146 0x19c1b2821516a1) (w 0xd7c4bf83310eb6 0x2e8402b406785e6 0x1ec16980670d1e 0x15e03580a30286)))) (q (q (w 0xc9407a87eb0321 0xe92033c47b0012 0x10ec13c407b85e6 0x8cc0478b59052a) (w 0x1d7435883e30142 0x2a41fa88f516a2 0xbcc1988389080a 0x1a42041c35f0eb2)) (q (w 0x1ec1c6860b02ce 0x50c16686570106 0x1ae33c806b0146 0x6fc03dc0db0c3d) (w 0x182c2ff869109ce 0x195c38380630d3a 0x19e4035868f059a 0x35c0570146)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312467073967462288214899609034766),(1,9150670555076209795103),(2,8634116671819178164359),(6,136903090692231),(7,436879953871757337),(8,9150593966942631166067),(9,35667554889189007995551776),(10,67078129066031),(11,8671010133576036130849),(12,1761313),(13,9335174026811630264434),(14,968387732626915470),(15,9335137998015349506162),(16,1058472920454586482),(17,8264979077780327579670),(18,716137765653635104),(19,1139514621117661341),(20,932345738648887327),(21,75264524642080826546430097),(23,71032915243979706371031154),(24,132505043869742),(27,4501537042520553046103),(28,117655462141983),(29,1058472920454709362),(30,9187564043225038971025),(31,76169189644240365700775967),(32,9335137998564366811293),(33,67078330368033),(34,1135030263882399776),(35,131956831371382),(37,138554169540718),(38,36875816580971088056631311),(39,139104395567159),(40,936862535705043083),(41,62128917282893),(42,4462590678790332860199390564941962),(43,76473708761180371509575711),(45,75264524664630714949877933),(46,1139543211977072800),(47,5131994377749018893908951772061841),(50,83015275634702),(51,581901641826350283324570820722),(53,74962293187184317620813855),(55,37783433368464037094096922),(56,328070587713935262286316322472806209290271),(57,8671010108833265868823),(59,9335169526511544574067),(60,963802759541555231),(61,83568722436119),(64,71032878373021100350234738),(66,132506250870808),(67,9335137991967364071457),(68,9335043387784330190962),(69,55315034689386229911437448),(70,75264524664630714949877934),(72,8188248174),(73,1085454381278830623),(74,623994626251401542333050617880),(75,76473450479741743759220851),(76,1053963822799904966),(79,129208120082546),(81,9150670555077552848927),(82,963870379775098911),(83,1008875044195680282),(88,128655343083563),(90,34456525915544701768908806),(95,72542412077306790464053278),(96,1728663),(97,7718420535),(102,8523364152535823220878),(106,1040445322906222615),(116,1747458784337043537),(119,1085494517749325969),(120,12482502683),(125,8671010164365583343730),(128,131956428898336),(130,963857191877664907),(131,15503794342),(133,126457998794886),(134,97318524297328),(142,1139532211961094177),(144,16107429999),(150,67078128787503),(151,128650578870327),(166,17594266632214),(168,17594266599438),(169,17044175241230),(170,129208120254578),(174,86871888822305),(177,86871620321313),(179,436881602602328081),(181,123155772538913),(182,123155772473377),(185,70730683811605593160007818),(187,1139534414675697817),(188,64878904459323),(194,67077122220111),(195,56221839815635784063762582),(196,222104838832168),(202,31131758528153741401669642),(204,1139547608681250930),(206,9150643533480057020530),(210,9335174030109829611634),(212,8671010170957820551223),(213,121510464962674),(216,824202164665835546),(218,1139543211641364653),(223,1085491219147202705),(224,126456320344119),(226,8892371075658583056529),(228,126452025376855),(230,8560329705974331482318),(232,136347630026807),(242,9187564043224904753297),(244,128655343665199),(245,1135030265224740896),(248,71032952232041246404968562),(252,1085496716705767610),(255,67078129066091),(258,10604478497),(259,711637468587941920),(260,138550948626493),(261,75264672184530761503932530),(263,71335294263840300300902575),(264,67707483562114764608946209),(265,132506251927705),(268,5132066194593862289307869608345714),(269,626472924365939348094363811954),(270,67078128984111),(274,508932599234945041),(276,136345280888854),(287,70728875539728028401917966),(289,102816485367922),(291,100617327632498),(292,102816350888050),(294,531487985532100655),(296,71032730763038616022532234),(299,1085434587788042295),(301,9187564045424532250777),(302,1117025211222253623),(309,517946396499173414),(310,69820004526785198222139414),(314,1139547610090750066),(315,1040445326731173919),(318,8633859932003519160335),(320,15033040928),(321,9298167898636351176720),(322,9187564043223428407410),(323,1121528813870252205),(327,1121530463137374361),(334,6510313504),(336,1053944577989689391),(339,9335174026812368273522),(340,67077927690343),(345,563016481592795165),(353,4538254864989173309462),(362,544983388365709337),(368,3800421134134667198470),(369,12483215470),(370,136904768463029),(371,936862529664811095),(374,1040449725315358862),(375,623997044324253036052841619503),(381,68727396524142),(383,126458200121478),(386,139103321661585),(389,1121528813870252208),(391,1121528813467205789),(393,76170813101852734062551072),(397,9335174029561348718773),(405,1008927826928795800),(408,1085496718316396658),(417,1085496717980836020),(425,38386042735230309766337391595998986354),(426,69823804979453883109982376),(432,1135030263613931552),(435,76170813101868129843077152),(437,1121528813870309583),(438,131955220553809),(440,68727396458543),(441,117655932354615),(443,126452025376823),(445,8560329705972183736494),(446,1058469621920293062),(449,9335174025712856998109),(451,932355637073027214),(455,1121520566324584562),(459,123709286916241),(462,9187564045424532250829),(464,1008923428546789520),(468,15101165721),(471,8302003222002040750194),(480,9187564045425672847533),(482,71032915266509249380204658),(483,124259109585010),(485,1035951067986968608),(486,1007731),(487,932341340737601569),(489,1135033564967780384),(491,6510215200),(492,75263971163218862876721266),(493,64877025181718),(494,64877025083414),(495,531472590289027094),(497,127006882013353),(511,66526292525078),(514,1040455223410811022),(519,136354475983000),(521,1013430876330262673),(522,8523364152535822884978),(524,4353940561485499719705),(526,76170591488702476722978846),(529,67075712827418),(537,12281847919),(544,1035945570227609710),(545,355810211233259546),(547,1040445323443552342),(548,63228428869654),(549,436896997308817433),(550,549504033309335631),(551,436881601595695126),(552,8389574766),(553,9335133493865563725938),(554,9335169526511544483992),(556,684594976075808799),(557,355810211233259542),(560,62128916733969),(562,128653062004760),(564,67077591982135),(565,1058472919313989746),(570,8855491084562996314142),(572,164716274015139117490703459598685511712806),(573,129208120270962),(575,15436898419),(576,15705333875),(596,1121524415823773900),(600,67078129016879),(601,76473450479738444485828722),(603,9187577556224219463794),(604,9150670557827942711496),(615,8670987641972487217325),(621,15704440879),(626,1139539913509404845),(627,32437740757014),(631,9335151492319476555933),(634,76171181910625720629411872),(635,9298244509318241714379),(650,15704383535),(651,1085491219147604110),(657,9335174027361050542194),(660,124258908258418),(662,134705409843314),(663,134705409581170),(668,134154512908402),(670,8707921675711766184050),(673,139104933027954),(674,136905641074802),(675,136905640812658),(676,139104664330354),(683,1135041810500321395),(689,67077927714919),(698,66528373178424),(706,138554170097787),(707,128655343706227),(708,9335137998015013798062),(710,1917051),(711,517967839056322615),(714,1139547609016713330),(716,563017030879117372),(717,1058470171138973835),(726,1121525515335147634),(727,136351656657006),(733,1139543212648169641),(736,121509860958346),(738,76473192207307015183794383),(741,213856219643910),(742,1139543212648005808),(744,1823983689688825871),(746,950361788171845811),(747,123155906756641),(752,67078129066063),(754,1085494517682217105),(755,1139539913509298381),(760,391843406298734618),(761,2064507),(766,1134993975435706398),(767,8389402656),(769,8671005660219421368459),(777,9335174025161289031864),(779,1040449725517127830),(781,963870386419859479),(794,1080943080708104230),(797,842271545871089778),(799,14362238998),(805,9335137998015349252265),(808,123155504037921),(809,1116992773750186014),(813,131956831797359),(814,131957100232815),(815,1053965465556877359),(820,126458199982199),(830,7896044219949998620695),(834,5111783787106199814651092227203186),(835,14362271859),(849,1302582),(853,16643973235),(854,126458199466099),(857,1135024766056366199),(859,1139547610761887858),(861,1121511768218574962),(866,136354877857907),(867,1058470170803527819),(873,1139534964968824946),(876,126457662529583),(878,1058473471284658290),(879,131956832059503),(881,1067469673812541582),(882,680086977596620831),(883,614090803705659092327314899015),(884,6420237140058287759494),(885,1058459725644046478),(886,1058459725644292241),(888,544999332425162777),(889,14430077081),(891,9150666051479267770566),(892,116562125701262),(893,116562259992721),(895,1099002568255373426),(897,75264524642103368145567896),(898,131957100691567),(899,32437740757006),(900,136353804632183),(901,136354878374007),(906,15168348274),(909,1139543212648366288),(910,1040449725315334286),(912,1121520564580032626),(913,16912957563),(914,1040449725382910154),(917,1139547610090455154),(918,1117005969500332110),(919,14362787959),(920,963870386419589150),(921,66498779238544706291048588),(922,508933149326360590),(925,71032952232058840738758770),(926,16107815023),(928,16643973175),(929,16644489335),(931,1139547610761625714),(932,1139547610493157490),(936,63228093325338),(938,2914833287466285522969),(944,15704998011),(945,1080992564033478686),(946,1053929179525505054),(947,13825335343),(950,1139534963089514610),(951,9150670557827942449320),(952,16912228384),(953,9187564045425673101465),(954,16174882992),(956,1139547609687883890),(958,4501487472134567878682),(961,4464575984431777832985),(962,9187518998432672465041),(967,113812741693455),(968,4058765613814977445902),(970,265742616665235481),(971,9335174000970690699378),(972,123709085573136),(976,1139547610090717298),(977,132505379938511),(982,1139543212648317098),(983,1139544862318485724),(986,139104060407989),(987,8744306190573187645514),(988,1017931175476478066),(991,1085491219147604166),(995,123709823721632),(997,1013428127551553686),(1004,1810641),(1006,936862535503962271),(1008,9187537021625127215218),(1009,15101255884),(1012,16711950540),(1016,9150670557277851410639),(1018,76473708761182573486997692),(1021,927837191353401366),(1022,139100906021032),(1026,9298244509318241820880),(1027,1139528917520367730),(1031,7718420567),(1032,355801964828901393),(1034,626472622171607639805522198643),(1038,118207097659507),(1040,1085494518957400233),(1041,968387729405567091),(1046,124255217016946),(1049,1531950),(1051,1053955573106524190),(1053,1139547611097522401),(1054,50583038287903),(1057,1121523315976364201),(1058,76473745654662473360932978),(1059,14363025554),(1060,1058473471284396146),(1061,15033409568),(1062,1040455772629491847),(1064,1499182),(1065,16913268768),(1066,8671005660219488985293),(1067,9298280537012527595635),(1070,75263897376242569917702327),(1071,1139547609687761010),(1074,9335106467318923386994),(1075,9335174018562608398450),(1076,391843957598208031),(1077,8634044614227690414194),(1079,1121528812594897041),(1080,1017931725836279922),(1082,1139544861982859464),(1085,1121528814205984976),(1086,436866758121570326),(1088,1139527816330846322),(1092,76171182131347189663367340),(1096,1053956675907190982),(1097,76473745650166570851860680),(1098,123708816728209),(1099,55616380669045303061651592),(1103,391843406298734606),(1107,123155906789409),(1109,9187564044872695849074),(1112,544750443661998666759114162314),(1113,67077927714903),(1118,1139543212648267957),(1121,1008906378263576608),(1125,1035927978041565294),(1130,117655932395630),(1138,62128917176352),(1139,123708950945945),(1140,139104396075209),(1149,16711778457),(1150,963800558974787598),(1151,8560329705972183711912),(1152,1139544862318362829),(1153,1085496717980852429),(1154,130304208887976),(1155,16711868620),(1156,1121523315976560841),(1157,1044962122311319758),(1158,3578916065873425023001),(1159,4501275802401184669725),(1160,1139547610493149365),(1168,1135039612953878729),(1169,680096872194629658),(1175,1044962122311327951),(1176,927843788424085536),(1177,83566574952471),(1178,139104597410001),(1190,819742003800834062),(1192,1058460275534569670),(1195,139104396075212),(1196,1121528812326559913),(1197,136354475983053),(1199,626472622171603138406864552143),(1207,128105185640615),(1208,1121530463137489065),(1211,74961702814824861019668632),(1214,63227757322265),(1215,139104395845833),(1217,139104932864221),(1220,132506722214088),(1222,8375353294700285845542),(1234,139102986346675),(1235,1139544860908757149),(1236,1121528814138884321),(1237,1044962122311000233),(1241,129207784546474),(1245,17594266632206),(1247,1040448076048335047),(1248,58830449401898),(1252,8265082710607321956496),(1253,98416425255046),(1256,752166012648308758),(1257,8523413684433464967302),(1263,1040455773166624934),(1264,69823804979453883109982342),(1266,16108011631),(1273,3579060206901097914393),(1274,127007486189734),(1278,47834259185695),(1279,123155906691105),(1280,1085496717980688557),(1281,113260301246479),(1284,126458199138375),(1287,1139539913509134509),(1288,1139539913509036205),(1293,481918149437284378),(1297,1085466478122467473),(1298,126457662332950),(1300,9334903784441547784225),(1302,1139547610761887925),(1303,132505379938449),(1305,1121523315976298665),(1307,123709487816849),(1313,8892344068353730928655),(1318,123159665287320),(1321,1121528813870358728),(1324,62871780211585455974137882),(1326,8707921672960638042284),(1328,549502382296875034),(1331,63227757518873),(1332,1121520012877856801),(1335,136901614297260),(1336,139103322218711),(1337,128658296397871),(1339,75264524642109965081100456),(1343,1080930988697854031),(1349,1085495067438088337),(1351,391843957598109727),(1352,5111721881337825933207185560600721),(1354,128656685785135),(1355,4612194984015730008111),(1357,1117027412125221016),(1358,549502382632525898),(1361,114363102445583),(1362,1040445877024596103),(1364,1121530463808970936),(1366,1139539912234213546),(1367,1085496716705767594),(1372,136905104269465),(1374,1121528813467697312),(1379,4612194984014454939695),(1380,1058460275534569614),(1382,1085491219214500000),(1384,136904298438801),(1385,136904298963101),(1388,9335174032310597722319),(1401,1121528814138876129),(1402,1121520016166199441),(1403,16913350779),(1404,1121528813870096557),(1405,9187564043226247192749),(1407,75264635291046463315312792),(1408,1121528812259319953),(1409,113257281757216),(1410,711652309847171095),(1413,8707921672962383143112),(1415,131955220668463),(1420,711616573840220192),(1422,927843788423290912),(1431,1523835),(1432,10469777501),(1433,76473708761182573151494313),(1434,12483256435),(1437,136355146326136),(1440,8855491099955487432747),(1444,102256729120782),(1455,1040455771018895529),(1458,15705358447),(1459,15435948079),(1460,16644882551),(1462,74962293205222907535024281),(1463,74962293200719307437891782),(1469,126458200178759),(1470,4612235520810355974170),(1474,15436726383),(1477,1139544861915750605),(1484,1040449725517127703),(1487,9187564043226314358990),(1490,136351656902713),(1491,1302574),(1496,83570601943095),(1497,15436013623),(1498,15436529783),(1500,100065759617111),(1502,265742616732360729),(1505,15705161839),(1508,914297802283737114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x29c1d18b9910f9 0x20e34e81230d22 0xfd404dcbbd0c3d 0x1c8c33c86650106) (w 0x15e03580a300ae 0x15c33c806b0149 0x10626e804080af 0xab4045809d1161)) (q (w 0x1d43be80eb00be 0x10434a8a590422 0x1742f285d7010e 0x195c1c68aa502b6) (w 0x1a3c1d383cd059a 0x1a42020c6790032 0x17e00c868f16fa 0x17c23884250ea1))) (q (q (w 0xf3407880410d3a 0xe3400c868f02b6 0x1a3401481430126 0x8a2020c0570006) (w 0x1840a3836505be 0xcc434a85070002 0xb3432b80410cf2 0x64347848304d2)) (q (w 0x1a340a18093071a 0x54a000c00300ae 0x19e409182771546 0xe34000866501ce) (w 0x6434780930d1a 0x60a1800300ae 0x18438e80130d1d 0x120c38384e701ae)))) (q (q (q (w 0xbcc1be40038692 0xd8c5e4868e8027 0x48c3838061080a 0x15e280880e8083) (w 0x17e1e685e10d19 0x17c33c80030d21 0x10403187988007 0x10633c88510e0e)) (q (w 0x18407384050d1d 0x104332870709ce 0x19e41e6805f0006 0x17e219880e8007) (w 0x1a5c00180190d1e 0x18fa035c6ab0002 0x1ac33280e70032 0x1a5c00180190d1e))) (q (q (w 0x40a001c0010d56 0x1c7417681730012 0x111a002c07f000a 0x139c03080d701ce) (w 0x3c40d8406b8e0e 0x2cbc34684ff0b5e 0x1a4203fc0010d2e 0x184202871d1246)) (q (w 0x3a414e40838e0e 0x1a72045c6910502 0x5541828695152e 0x172c2fb84770116) (w 0x384305861f0ba2 0x18c036806901b6 0x20c347870709ce 0x3c4001848310a2))))) (q (q (q (q (w 0x1fc00086970cf2 0x20c03586648107 0x942035c67900fe 0x27fc04f838100a2) (w 0x1fe0aa847b059a 0x64347855f0bc1 0x434b8b2f0d1a 0x1bda041c06b0d36)) (q (w 0x54c13b8061070e 0x27fc03f866501ce 0xc0a1815508f6 0x64347800101e2) (w 0x187a001c08300d6 0x13ec021407f85aa 0x1a6c34b80030d2a 0x6000806b165e))) (q (q (w 0xe348836d0501 0x204430f81810c15 0x18ca021c1190f2a 0x58a021c04302fa) (w 0x1ae0ad88e70826 0x20e3d6820d0b99 0x20c15680f1053d 0x11fc40a87ad038e)) (q (w 0x20e0008b350cf2 0x22e3498b350551 0x43628b350121 0x22e0458694813b) (w 0x11c34e80830002 0x17fc0008b350d8a 0xe9c3f8868e8107 0x18428b83150846)))) (q (q (q (w 0x1a440788b351376 0x27945c28b650106 0x12ca041c09d0002 0x1f1c4bb409d9666) (w 0xc1451b817f072e 0x7e44ab40a38872 0x11f4369895e814b 0x23a425c40a7814a)) (q (w 0x2b2416e40a989ba 0x2ae1f782e90f46 0xb8a056cb850121 0x2b2057c00116d2) (w 0x45b48b2f014e 0xb3433280790106 0x19e4057850b0cae 0x29e34e80010d26))) (q (q (w 0x136346804d0e0d 0x36400e80ab0c3d 0x50c040844f01ae 0x195c166866500f2) (w 0x10ac02680910a16 0x2cbc07886930cf2 0x2b340218932803b 0x195c166810d0cca)) (q (w 0x24c422184e70736 0x3c433c81430d1a 0x1ec34740438a1e 0x19e427387f10752) (w 0x74348804303f2 0x20c0008b69014e 0x45b48b2f008e 0xd8c18f87ca803b)))))) (q (q (q (q (q (w 0x2d940484043875e 0x45b48b2f003a 0x142c0188092803b 0x1a4c05789e5170a) (w 0x760a18001003a 0x1c6c49a854f145d 0x244453b404d89ba 0xc2c0778191045a)) (q (w 0x73203dc4a3050e 0x128c03d8a2f07da 0x20e1a1809e80f7 0x15f2049c5ad08f6) (w 0x61a053c547051a 0x11f413a40ab8a5e 0x2be59788d4815b 0x128c026848100f5))) (q (q (w 0x5443c783d6809b 0x33205bc27700f7 0x256c04f40b987da 0x3044e585288177) (w 0x31600c8372817b 0x32633280190071 0x27a066c56d0899 0x94c05a409f8bce)) (q (w 0x65c036827104de 0x26342f34035806a 0xd40a840b58de6 0xfdc05c4035829a) (w 0x33e3ee86568173 0x34e39585d50f41 0x23a06dc39d0fd1 0x804374408f8402)))) (q (q (q (w 0x386100823281bf 0x196a071c20105a5 0x80432e40e58402 0x3b6267865681d3) (w 0x195a077c20111fd 0x8044e940f38dda 0x3de10089e081eb 0x297207cc20114ed)) (q (w 0x1f8432b40fd8402 0x42610087fa81ff 0x1622086c20f0cad 0x28cc32b410f8402) (w 0x45650886568223 0x195a08bc59b0cad 0x80404641199356 0x47e1008354811b))) (q (q (w 0x942092c20106a5 0x8041bd41278402 0x4ae42686568253 0x9f2098c1e50cad) (w 0x8041e241338402 0x4de1e78656826b 0x7c201ec03d0cad 0x80405541398402)) (q (w 0x4ee32586568157 0x1a3a002c0050cad 0x1404234413d8032 0x7600e8642827f) (w 0x2dec03f4145974e 0xddc5b3814480ff 0x2cbc0234147965e 0xcec00d40479766))))) (q (q (q (q (w 0x10f400d414b90aa 0x22540ae401b91f6 0x101c0a7c7e902c6 0x150c5c587e882a7) (w 0x1ae569806a82af 0x1ac1024137826e 0x576263836282b3 0x51c0afc903120d)) (q (w 0x43428e4161808e 0x43626f837f063e 0x8a0b0c47f02c1 0x19040b0868f01ce) (w 0x11c086890682c3 0x2c64347410d828e 0x2d9c0b0810d02cb 0x374011410d8382))) (q (q (w 0x432011c68f0c3a 0x3760e08b67174e 0x9a4347803f0ca9 0x241c4ab8ba71096) (w 0xfe0a3804703f2 0xfc177850b0795 0x70406e81f912ae 0xfe0a3804704d2)) (q (w 0xc406ecba713fd 0xc410e86928063 0x11c5978bb3007e 0x4360fc87e8807f) (w 0xfe0a38047007e 0xfe01f8b850381 0x11e32183f300f1 0x74203ccba70c85)))) (q (q (q (w 0x403c41478b16 0x1d0405f4079807e 0x19e40908178817f 0x403c80bf0e82) (w 0x51c33c40bf807e 0x25e04b877082c3 0x19e408784730b1d 0x1d9c04b868f0ee2)) (q (w 0x2fc03c869102c2 0x5dc5d84097807e 0xacc378808482d3 0x5a4042c69d0a82) (w 0x5843b380130d1e 0x19e434d8643012e 0x2fc03c803f0002 0x190c00b8690812f))) (q (q (w 0x404b8679028e 0x21409e4001807e 0x1094173407780ee 0x1dc353838908e2) (w 0x433c81610a1a 0x2fc04b815b027a 0x3ec092400180f2 0x1de23d80210076)) (q (w 0x1a5a042c74105c5 0x43c04280978a02 0xfc000807908f6 0x401f815510a6) (w 0x1e400c80ba80f3 0xfc0aa803f0002 0x5c04840018002 0x1a3c4be861e802f))))))) (q (q (q (q (q (q (w 0x1a342f3890711f6 0x26a03cc00111ca 0x6a4347408587f6 0x190c34b8079010a) (w 0x1e6000803f0cf2 0x168a042c56705c5 0x154415f88fb09c6 0x1e603c86908137)) (q (w 0x1c6c0c885511269 0x128c02784dd0276 0x413480e300f2 0x12ac4854079807e) (w 0x12540d98612817f 0x24207dc4ab092e 0x1e42b38b2f0242 0x43e1b4828080f3))) (q (q (w 0x403c84a30e36 0x5c0714079807e 0x229c04d8190802f 0x2e9c08881150bae) (w 0xfc13480168137 0x404d8b2f0ace 0x269a00bc079007e 0x154447d816b023a)) (q (w 0x4760d486788137 0x49609e8121807e 0x5a01bc567006d 0x170200bc079024a) (w 0x179c26587b50092 0x12604d84e31366 0x26e05f85e701f5 0x26c0c8824d0229)))) (q (q (q (w 0xfc00085670092 0x1ae433f80790032 0x5c33f81a9002e 0x5e03c813d007e) (w 0x2b645cf8473006d 0x137438d89350a7e 0x6409e80170946 0xfc0008b2f00f2)) (q (w 0x1ed40888190802f 0x1fa4271843501fa 0x13941c180ee8093 0x126024818b022a) (w 0x1e600087e9002d 0x26e00083f3002d 0x11cc59780370d1d 0x10d427185a10a7e))) (q (q (w 0xfc000804900f2 0x5e04d801704d2 0x19fc345842b1539 0x59201bc017165e) (w 0x48c20e4049974e 0xdc5d383a714c2 0x1a3c00b8b2f062a 0xdc08e84ca806f)) (q (w 0xfc00089070d1e 0x21201bc01709f2 0x13d433f40798e7a 0xfc08787248137) (w 0x26c18f816501df 0x2e9c00b803701e6 0xde01b80f301ba 0x26e09e873d101d))))) (q (q (q (q (w 0x21201bc03700f1 0xde01b80f3812e 0xdac1ce88fb0045 0x8e01f8001006e) (w 0xdc000836b02c9 0x3745d38023007e 0x401b803f007a 0x1a34078806e8047)) (q (w 0x21432186910d3a 0x2e9c0118017165e 0x175c09888fa8047 0xdc0118ba713fe) (w 0x2ee2011c001007e 0xdac1ce868f11f6 0xfc000803704d2 0x2cbc09686a8807b))) (q (q (w 0xf401180170ace 0x57443d403d9096 0x2a2c1c6807d0252 0xe7447d85d70ca2) (w 0x2e7a037c0190946 0x6409e806f0242 0x9a401b8023007a 0x3ba011c001007e)) (q (w 0x1240008907063e 0x1a3a01bc0f30cf2 0xdac02d803d8242 0x4134803709c2) (w 0xc01bc023007e 0xa441fd803c8007 0x8bc1d085571552 0xa1c27083c100b6)))) (q (q (q (w 0x413480370006 0x62c0c78017007e 0x20f432140038046 0x1a745d3842b074e) (w 0x4f400b86790d22 0x1ccc0b640378006 0xe340fa8a530ca2 0xf0457c830d0f46)) (q (w 0x401b80f3050e 0xc0ad8023007e 0xdc04d8002806f 0x155c0898aa8807b) (w 0x19440b683a10282 0xc3411781f514a6 0xf414383c115f2 0x63c001815b006e))) (q (q (w 0x5c01f80010046 0x19e400080470007 0x1a5a00bc0f3174e 0x140409b402380ae) (w 0x2e9a01bc6970186 0x1a3c00b80370046 0x2bcc000800307e6 0x1e40018001007e)) (q (w 0x4001803f15e6 0xf6407682dc8007 0x2c05e803b071e 0x242407f812b022e) (w 0x113c348401788f6 0xc321867900e6 0x17fc36a4023807e 0x1a3c34884690a02)))))) (q (q (q (q (q (w 0xa9c597801700ee 0xc134803f0002 0x2e9c01140378046 0x1dc5878372807b) (w 0x2cbc0118037007a 0x554134803f0006 0xb72011c003007e 0x26004838f024e)) (q (w 0x63c16d84f901f9 0xbc3dc824b0772 0xa9c48480170012 0x29fc348401788f6) (w 0x1a3409e856d165e 0x40118019002e 0x554001803f04d2 0x20a00bc03f0006))) (q (q (w 0xc23d80170b5a 0x1a52000c03f0002 0x161c001c69703fe 0x1a5200bc5670002) (w 0xc6a011c69709f6 0x9a439580d304b2 0x1052017c0170002 0xa01bc90705b6)) (q (w 0x43b087410002 0xfec486861e807b 0x1a44001872f01e2 0xf40008269165e) (w 0x11e5d38474807f 0x1430c84610c0d 0x2e9c32482f307f6 0x148c3b287b6800b)))) (q (q (q (w 0x11c39880050c8a 0x2cbc01f87630c9a 0x11f45d3847304d2 0xf400b8001005e) (w 0x217c04440058d2e 0x1401180c4807f 0x38a002c001165e 0x11e00282690286)) (q (w 0x2cbc071803706e5 0xbc23e801704d2 0x400280e9007a 0x2d044e086a4802f) (w 0x190c01280150d96 0x2cbc33c8047002e 0x1401e802f08e6 0x1407480c50002))) (q (q (w 0x242002c001165e 0x214a00ac0190e5e 0x9a40118015000a 0x1600080050b0a) (w 0xe00087610005 0xc39783f30e85 0x512001c00504d2 0xc12e86950962)) (q (w 0x1c0a002c0010ec2 0x13a40d988fb120e 0x125c04680f90252 0xdac0d240158946) (w 0x9ac13d8aa8802f 0x125c0c881930aa2 0x128c02784810222 0xc12b86788047))))) (q (q (q (q (w 0x45b24025965e 0x112c30e402f804a 0x241c34780230cfe 0xa344c48a2d09d2) (w 0x6442a88aa9060e 0x5424a811905be 0x13c00082690902 0x5600180050946)) (q (w 0x41c1e189891089 0x2a3c11b81930b2a 0x128c3a4827b10d2 0x2e9c32180170d1e) (w 0x14001802f002a 0x5600080250a2a 0x101c3478a670c4d 0x704349850307e6))) (q (q (w 0x5e00a80050002 0x260c39589a501a5 0x4134847d002e 0x5441d8015000a) (w 0x113a00ac0050006 0x19e4321869101ce 0xc002836b0d1e 0x940008bc3005e)) (q (w 0xc40014017974e 0x1a54282868d002e 0x428a80250002 0x2c141ee4017804a) (w 0x1a3c01285b7019e 0x1efc16f840706d6 0x5c1c484a309ee 0x140178003002a)))) (q (q (q (w 0x9400085150002 0x600080251786 0x1c1417140038cca 0xe4288002800b) (w 0x110200ac4590c85 0x4351401787e6 0xa012c01d0047 0x54347402f81c6)) (q (w 0x184375890711f6 0x9433c87070202 0x241c01240158c86 0x2ab43c280de8063) (w 0xde48380b9063e 0x9400a8b2f002d 0x1ab200bc00301ca 0x55c00a403d87e6))) (q (q (w 0xc4a00bc017004a 0x19e434e845107e6 0xc0728015004a 0xfcc1b34017802e) (w 0x2cbc0208642808f 0x55400a8017005e 0xb7200ac015002e 0xb417f86fb12a2)) (q (w 0x2c07588970802 0x229c00c800d0c06 0x5e2eb828b13fe 0xbc09e805f0d2d) (w 0x2a020c015005b 0x210c484800900ce 0xc00b804108f6 0x64012802f001a)))))))) (q (q (q (q (q (q (q (w 0x9400a8159002a 0xa8200ac08b0013 0x11f4001872b046e 0x1060128009002a) (w 0x80c2e882230311 0x20f2024c1950f22 0x3c40a686790166 0x166415882af0092)) (q (w 0x10434e84d90856 0x1a3c435800b0066 0x1a5405886910ad2 0x2cbc33c86970d26) (w 0xc0748025001a 0xbc0048015000a 0x240f440058c86 0x1845a440158006))) (q (q (w 0xce01286870172 0x1a742a18971007d 0xa742ff84251662 0x9434880150066) (w 0x26fa002c005005e 0x5637d836500a2 0x217c24687d90131 0x1aec13981910e92)) (q (w 0x150c4b887a10b2a 0x1600286428067 0x9459783f311a9 0x14001800901d2) (w 0x8244878632807f 0x2c4112860b15ea 0x9459780030cf2 0x11f41f986fe8083)))) (q (q (q (w 0x86a024c54308a6 0x211c063885f14de 0xfcc01985c50182 0x1a5a024c8650092) (w 0x1401f80490082 0x190c012802f0012 0x722016c02d000b 0x9a01fc13d01d2)) (q (w 0x23ec204897109de 0x9e14585430f2e 0x16424980991161 0x102416e86fb105a) (w 0x32c20082791522 0x24005824701d6 0x9c14589ff02b6 0x9400680050bae))) (q (q (w 0x100400a4041805e 0x175c4ff804100ea 0x286a00ac025000a 0xfc0918015055a) (w 0xc33c8695005a 0x140148009165e 0xbc014806b005e 0x163218005004a)) (q (w 0x1a4a004c47f02bd 0x2cbc0018b670ac6 0xa653982e2802b 0x16a2016c39d12ad) (w 0x13ac1438af915b2 0xb424088430322 0x128c488897f1312 0xdac057403f86d6))))) (q (q (q (q (w 0x19f42244041804a 0x1c2024c68f0cfe 0x12434785650692 0x541b580030ee6) (w 0x102024c025000a 0xc00a80490a2a 0x2940024015800a 0x21143d180988083)) (q (w 0x11f43d087150216 0xbc006897f0082 0x114020c005004a 0xd9c1714045802a) (w 0x140fc80410062 0xc60018b67002a 0x182a024c0030052 0x1a44005805102ce))) (q (q (w 0xc4c435890706fe 0x10401880450092 0xbc0068005002a 0x2172005c003004a) (w 0xcc3a4897f0786 0xd8a018c36b0946 0xc4429403389ee 0xbc00a800b0662)) (q (w 0x2e3218025000a 0x36a00ac0a101c1 0x94002800b0012 0x2c01e80030052) (w 0x5455e4009804a 0x20142408b5f0a2e 0x2bcc185803f09ee 0xbc00484a315f6)))) (q (q (q (w 0x2c1c480250006 0x4340124009800a 0xc0058029000a 0x1040058025008e) (w 0x41405540298012 0xa240cf8971011e 0x64455e80a11042 0x26243f483370dc6)) (q (w 0xc2c1fe8285080e 0xdac57d840310f6 0x3400480290946 0xe240128003005e) (w 0x642004c0050016 0xaa420088ab10de 0x175c34980170d2a 0x502005c9ff1602))) (q (q (w 0x644133805905ca 0x1024554898911f6 0x2c0400584a3050e 0x229c4ff828b071a) (w 0x140178b2f0bae 0x564004815b004a 0x1601180250012 0x2c72004c20b1551)) (q (w 0x8c005c003000a 0x5e459813c801b 0x2cbc00681c90279 0x29a2014c0050dbe) (w 0x101c0b1402f95a2 0x34012803193fe 0x5e5978016807b 0x1a5c002868d09fe)))))) (q (q (q (q (q (w 0x75c02a403f801a 0x210c48281910a7a 0x1423d85ad1366 0x106000866502b6) (w 0x19e40028ac70d19 0x16402086950d3a 0x9c204840105ba 0x175c4538003007e)) (q (w 0x1a5c01480010cca 0xbc01e800d004a 0x8c0068025007a 0x1b6400b800a801b) (w 0x502001c0050006 0x23ec17280d100b2 0xa2c204885714a6 0x19940ad85d7114e))) (q (q (w 0x13425180010016 0x740068003000a 0x145cf84811352 0x74251800b0032) (w 0x1a4a001c00d0006 0x7140c84017830a 0x175c00b82850056 0xc102830f0d1a)) (q (w 0x56c09e86650062 0x400e8b2f0016 0x6011800d000a 0x2001c8470f41) (w 0x90c0004005852e 0x3615b80008017 0x200bc1d50001 0xaf4000401d8c76)))) (q (q (q (w 0x9616380008047 0x2013c8330001 0xa8c00040298596 0xc61528000805f) (w 0x201ec2490001 0x1c84000403f8576 0x1163b680008083 0x2023c6c70001)) (q (w 0x283c00040498ffa 0x1465008000809b 0x202aca290001 0x6d4000405790e2) (w 0x1600280348003 0x199409e80e71449 0x16603f869a806b 0x16e34785f11185))) (q (q (w 0x17e34782070d65 0x19e0138b671195 0xda4521838d0505 0x1ae030802706ca) (w 0x352033c3cd00cd 0x4ba037c14d0be2 0x1c633280270a2a 0x9c34685670259)) (q (w 0x207401b4073879a 0x1c401c80270172 0xde039864300ce 0x2ab44a8838101bd) (w 0x4417686f3103a 0x1c40098037004e 0xe4039806705e6 0x1a7201bc6650c86))))) (q (q (q (q (w 0x1d9c01b856705f6 0xbb40084071804e 0x19c03880130172 0x25c061401180c2) (w 0x15043144013804e 0x11cc4a885250de6 0xe8c1e180f70f46 0xdac30b8823012a)) (q (w 0x364073868f05e6 0x159c013815101ae 0xdc0388013079a 0xe9c1ef407380ce) (w 0x1ac00882df0d1e 0x4c2b3806f0292 0x184033803700e2 0x46013807300c6))) (q (q (w 0x277c49781b7023d 0x4424080390027 0x190c013806700e2 0xc6a008c0250cca) (w 0xc94023400d801a 0x940648010806f 0x40a008c0290c86 0xe623d803b00ae)) (q (w 0x23a42688a2f1391 0x6442a480310b76 0x22f400087af0b4e 0x11e00884dd0356) (w 0x7a01cc0210071 0x440aa40578022 0x19943aa868c80cf 0x28a035c61f0c86)))) (q (q (q (w 0x8140b180551102 0x27cc30f40558022 0x190c01386910d1a 0x55400880390d1e) (w 0x175c03540398022 0x1c600286a080df 0x9a037c06f004d 0x2b4402c406b80d6)) (q (w 0x4f4102866502c6 0xe4037806b0032 0x2bfc4334039804a 0x42202cc5430432) (w 0x1ae01386651266 0x15b40138a950095 0x19940b18ad100aa 0xe4035813d040a))) (q (q (w 0xfcc398406b80de 0x1bc03588370ca6 0xe601480250072 0x150c4c189010fd1) (w 0x12ac39d406b8022 0x5c444819105ae 0x55a00bc47b0082 0x15ac002406f8022)) (q (w 0x187c332869301b2 0x9409a80738c86 0x1d601c80270022 0x1a5c348872f0831) (w 0x9434786430c3e 0x4423d809e80ef 0x1f603a807680f3 0x199434987830d35))))))) (q (q (q (q (q (q (w 0x20e347807f8c3e 0x1a3c03e806f00fd 0x1e4012802700ea 0xc4557406f8072) (w 0x4426e89070e8e 0x1fd401788068063 0xc405483850f46 0x1152018c0790022)) (q (w 0xe40378031005a 0x1a4406c807a805b 0x94321861f0cca 0x190a037c03905e6) (w 0x168429683e900ca 0x29c43928061066e 0x1bc43284050fc6 0xe4012801305e6))) (q (q (w 0x196008802d004e 0x440128073004d 0x1ce017819880df 0x224a032c06500dd) (w 0x6cc4fa8a4d0656 0xe401280590522 0x1cc203ac011001a 0xe8c1ed806102a2)) (q (w 0x1cc19b85950dc6 0x114c20187e910ea 0x186c347854300ea 0xb4008802500ca) (w 0x2dc34840738072 0x186c01286430cca 0x1d601c802500ca 0x104416b82eb1121)))) (q (q (q (w 0x1cc03a886508a6 0x19401680390022 0x1cc01680ac80e7 0x1cc04180650022) (w 0x1ce0128065004e 0xf0c3bc802f0b29 0x128c4bf840d1312 0x1cc008806500d6)) (q (w 0xf8c00a407b8072 0xb6417587750df2 0x16940178538802b 0x542088a9b0786) (w 0x219402e85c50002 0x44013807b00ea 0x1cc01c8065005a 0xa443d189588003))) (q (q (w 0x1ac020871500b2 0x1940088039004a 0xb4000847d00e6 0x54032840e802b) (w 0x119416a8b3a805f 0xffc33a40418122 0x21945b782df0082 0x29cc3348015005e)) (q (w 0x1a3c30d80730002 0x94013802d00ca 0x152000c0110072 0x600085d702a6) (w 0x9405c80611299 0x55403b40158072 0x12a016c011002a 0x5402f802d01d2))))) (q (q (q (q (w 0x560008025004e 0x5441c480610065 0x189c007866e805b 0x9ec04885070cbe) (w 0xdac01383310012 0x128c0168011004a 0x441988af71242 0xdac30d805f0c86)) (q (w 0x401c8025002a 0x9b4332400980de 0x1a5a007c011004a 0x141c28086950662) (w 0x2e94013800f0122 0x36400487430d36 0x4401c80250cca 0x2603786430c3e))) (q (q (w 0x7407a83c7137d 0x3e0088025004e 0x1b74235800b12dd 0x3c00382f70f72) (w 0x19c1b88694800f 0x9400c8709004e 0x175c0a780010d3a 0x4f4013807f0012)) (q (w 0x242eb814f004a 0x116c03840018052 0x9a004c0270022 0x2005c011000a) (w 0x280c44f400f87f6 0x39c0044015804e 0x12a409c40098d1e 0x9c00b80bf1366)))) (q (q (q (w 0x11ec25b8545001e 0xd8200bc011054e 0xcdc3718061113e 0x5c4848b0b05ba) (w 0x12dc2a2800f0d1e 0x44321847b054e 0x199400a868e802f 0xfec47d814b0c86)) (q (w 0x5600b80010022 0x199434980e70015 0x17c2fe868f003b 0x5c0728015001e) (w 0x1e44294015804e 0x5e34886971606 0x128400080b51605 0x9c0728693032e))) (q (q (w 0x1a3c0738004805b 0x1a6c349802d000b 0x9c00886650d22 0x190c00a80170e16) (w 0xbe228869c805b 0xb4385802701ca 0x9400a80170d2e 0x1243ec85ba802b)) (q (w 0x137400887470d6e 0x4403c801e802f 0x24407382c2803f 0x1a34023868f1412) (w 0x142c33280170e16 0x9c00a801f0d26 0xb40188004805b 0x4401386650d26)))))) (q (q (q (q (q (w 0x5400b801f0e16 0x4404940058c86 0x1b645da802e802f 0x5c0078008803f) (w 0x260028361002a 0x400483fb0cd1 0x96a004c015002e 0x540048001001e)) (q (w 0x274442440098c86 0x14a40c88237094e 0x35c07a83e7033a 0x144013803b0042) (w 0x7aa010c01108f6 0x8434780e708b6 0x240028015004e 0x19dc28684508043))) (q (q (w 0x1401380210cce 0x1cb4372803a8043 0x2401380210e12 0xdc00340218022) (w 0x14401080131206 0x54008802708f6 0x1400f8026800f 0x2db40004013800e)) (q (w 0x4c0048007002a 0x39c00583d28027 0x1c2c009868f06c2 0x190c0048005000e) (w 0x101c0004005804a 0x1dba004c005000f 0x9c26e809d01c2 0x19c00083050022)))) (q (q (q (w 0x561fa80008027 0xc1431a804f0025 0x24000801f0d1a 0x440aa8693032e) (w 0x4e0138665000a 0x2c04080d70085 0x1a4c009801d0d1e 0x440aa870b0cca)) (q (w 0x943218009000a 0x4008801a800b 0x1b9c25686dc8013 0x64406682c305be) (w 0x134022868d0d2e 0x9c23d807900ae 0x4410280090032 0x1a44002813d01ce))) (q (q (w 0x11e411087348017 0x12842ba850b0022 0x4e2b68027032e 0x27f4170841700a5) (w 0x1a42b6809101ce 0x9c285801300da 0x137404385a68027 0x2c00986928037)) (q (w 0x1a6c09e84bd0d22 0x8c00d86970012 0x190c3328005040a 0x17cc09f80268013) (w 0x2409e86650d2e 0x2ea005c017000a 0x1400580190022 0x4f42b6802e8017))))) (q (q (q (q (w 0x14332850b0012 0x260058693004e 0x9400481550069 0x2005c0050022) (w 0x94004800b11ce 0x163218005040a 0x1a140bd802b1445 0x400884a3014e)) (q (w 0xfc55c87468013 0x150c147819110be 0x2e0088001001a 0x36007805f0121) (w 0x2c57b802701d2 0xa3c0c8400b800a 0x128c0538543009e 0x16a007c0010022))) (q (q (w 0x4319811b07f6 0x4e348869d0856 0x182c1fd806311f9 0x401380130012) (w 0x26002800b001e 0x1cac01e83fb0005 0x163400680010022 0x9c004847d14e6)) (q (w 0xe3218665000a 0x14013874309b5 0x1632001c0250006 0x1454004c091000a) (w 0x19942b68005004e 0xe0128003027a 0x182c031801511f9 0x418280270cca)))) (q (q (w 0x190c0028af70006 0x3600a80028017 0x8fa003c0070005 0x3e04885070266) (w 0x34384800b0121 0x6fc0744011800e 0x40138011152a 0x1c240078003000a)) (q (w 0x9c003800d0d1e 0x1e321800b000a 0x3a4332856d0011 0xc00082050426) (w 0x9c003813d000a 0x29004a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h95 h96 h97 h108 h109 h114 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1129,(R u108 Z2265 108),Z3868⟩,⟨Z340,Z1404,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4059⟩,⟨Z558,(R u34 Z1800 34),(R u63 Z2815 63),Z558⟩,⟨Z821,Z2041,(R u63 Z3126 63),Z821⟩⟩,⟨⟨(R u65 Z128 65),Z1186,(R (R u45 Z2300 45) u173 173),Z3929⟩,⟨Z387,(R (R Z1473 u31 31) u157 157),Z2652,Z4108⟩,⟨(R u45 Z633 45),Z1882,(R Z2911 u128 128),(R u45 Z633 45)⟩,⟨Z953,Z2062,(R (R Z3224 u125 125) u128 128),Z953⟩⟩,⟨⟨(R u65 Z232 65),Z1265,(R Z2377 u109 109),Z3965⟩,⟨(R u65 Z447 65),Z1546,(R Z2722 u181 181),Z4153⟩,⟨Z723,(R u98 Z1948 98),Z2966,Z723⟩,⟨(R u82 Z1011 82),(R u34 Z2135 34),(R u63 Z3266 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R (R Z2456 u44 44) u176 176),Z4032⟩,⟨Z525,Z1754,Z2783,Z525⟩,⟨Z781,(R Z2006 u111 111),(R u63 Z3025 63),Z781⟩,⟨(R Z1070 u81 81),(R u108 Z2198 108),Z3524,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1155 u31 31) u151 151),(R u108 Z2269 108),Z3902⟩,⟨Z344,Z1429,(R Z2619 u179 179),Z4063⟩,⟨Z565,(R u98 Z1828 98),(R u63 Z2823 63),Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2045,(R u63 (R u45 Z3136 45) 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z175,Z1212,(R u45 Z2331 45),Z3938⟩,⟨Z403,(R u95 Z1484 95),Z2681,Z4113⟩,⟨Z650,(R (R Z1900 u97 97) u109 109),(R Z2935 u185 185),Z650⟩,⟨(R Z964 u81 81),(R u45 Z2077 45),(R Z3229 u128 128),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u63 (R u45 Z2385 45) 63),Z3972⟩,⟨Z455,(R u127 (R u95 Z1594 95) 127),Z2736,Z4157⟩,⟨Z735,Z1958,Z2997,Z735⟩,⟨Z1032,(R u108 (R u98 Z2154 98) 108),(R u63 Z3272 63),Z1032⟩⟩,⟨⟨Z314,Z1341,(R (R Z2460 u44 44) u176 176),Z4039⟩,⟨Z539,Z1777,Z2793,Z539⟩,⟨Z788,Z2011,(R u63 Z3035 63),Z788⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),Z3632,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1160 95),(R u108 Z2273 108),Z3913⟩,⟨Z349,(R Z1441 u96 96),Z2630,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u108 Z606 108),(R u108 (R u98 Z1839 98) 108),Z2897,(R u108 Z606 108)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2052,(R u63 (R u45 Z3140 45) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z191 u66 66),Z1227,Z2367,Z3945⟩,⟨(R u1 Z411 1),Z1509,Z2691,Z4122⟩,⟨(R Z669 u109 109),(R u34 Z1916 34),Z2948,(R Z669 u109 109)⟩,⟨(R u82 Z997 82),Z2094,(R u63 Z3237 63),(R u82 Z997 82)⟩⟩,⟨⟨Z277,(R Z1286 u81 81),(R u63 (R u45 Z2394 45) 63),Z3978⟩,⟨Z497,(R u127 (R u95 Z1599 95) 127),(R (R Z2750 u119 119) u125 125),Z4161⟩,⟨(R (R Z749 u31 31) u143 143),(R Z1979 u167 167),Z3004,(R (R Z749 u31 31) u143 143)⟩,⟨Z1053,(R u98 Z2161 98),Z3325,Z1053⟩⟩,⟨⟨Z328,(R (R Z1367 u31 31) u155 155),(R (R Z2485 u111 111) u128 128),Z4046⟩,⟨Z544,Z1781,(R Z2800 u114 114),Z544⟩,⟨Z805,Z2021,(R Z3093 u188 188),Z805⟩,⟨(R u82 Z1109 82),(R u108 Z2254 108),Z3704,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1167,(R u45 Z2283 45),Z3919⟩,⟨Z362,Z1455,(R Z2644 u123 123),(R (R Z4076 u32 32) u96 96)⟩,⟨Z621,(R u45 Z1866 45),(R (R Z2906 u119 119) u128 128),Z621⟩,⟨Z936,Z2056,(R Z3201 u190 190),Z936⟩⟩,⟨⟨(R u65 Z225 65),Z1248,Z2371,Z3956⟩,⟨(R u65 Z440 65),Z1534,(R Z2697 u114 114),Z4137⟩,⟨Z719,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z719⟩,⟨(R u82 Z1007 82),(R (R Z2112 u97 97) u109 109),(R u63 Z3242 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R u63 Z2401 63),Z4025⟩,⟨Z518,(R u98 Z1736 98),Z2755,Z4166⟩,⟨(R Z772 u111 111),Z1988,(R Z3017 u114 114),(R Z772 u111 111)⟩,⟨Z1063,(R (R Z2191 u44 44) u171 171),Z3489,Z1063⟩⟩,⟨⟨Z332,(R Z1391 u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4050 u32 32) u96 96)⟩,⟨Z548,Z1792,(R Z2805 u114 114),Z548⟩,⟨Z812,Z2029,(R u108 Z3113 108),Z812⟩,⟨(R u82 Z1119 82),(R u108 Z2258 108),Z3774,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1151 u31 31) u151 151),(R u108 Z2266 108),Z3895⟩,⟨Z341,Z1423,Z2594,Z4060⟩,⟨Z559,(R u34 Z1812 34),(R u63 Z2817 63),Z559⟩,⟨(R Z824 u96 96),Z2042,(R u63 (R u45 Z3127 45) 63),(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1189,(R (R u45 Z2302 45) u173 173),Z3931⟩,⟨Z400,(R u95 Z1474 95),Z2678,Z4109⟩,⟨(R u45 Z634 45),Z1888,Z2912,(R u45 Z634 45)⟩,⟨Z961,Z2064,(R (R Z3225 u125 125) u128 128),Z961⟩⟩,⟨⟨(R u65 Z233 65),Z1268,(R Z2378 u109 109),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u65 Z449 65),(R Z1547 u96 96),(R Z2724 u181 181),Z4154⟩,⟨Z724,(R u98 Z1949 98),Z2992,Z724⟩,⟨(R u82 Z1012 82),(R u108 (R u98 Z2145 98) 108),(R u63 Z3267 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z308,(R u82 Z1331 82),(R (R Z2457 u44 44) u176 176),Z4034⟩,⟨Z529,Z1763,Z2787,Z529⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),(R u63 Z3029 63),Z782⟩,⟨(R Z1074 u81 81),(R u108 Z2200 108),Z3553,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1156,(R u108 Z2270 108),(R (R Z3903 u32 32) u96 96)⟩,⟨Z345,Z1430,(R Z2620 u179 179),Z4064⟩,⟨(R (R Z588 u44 44) u140 140),(R u98 Z1829 98),(R u63 Z2824 63),(R (R Z588 u44 44) u140 140)⟩,⟨(R u82 Z906 82),Z2046,(R u63 Z3137 63),(R u82 Z906 82)⟩⟩,⟨⟨Z184,Z1215,(R u45 Z2332 45),Z3939⟩,⟨Z404,(R Z1498 u125 125),Z2682,Z4115⟩,⟨Z652,(R (R Z1903 u97 97) u109 109),(R Z2938 u185 185),Z652⟩,⟨(R Z966 u81 81),(R u45 Z2083 45),(R u63 Z3232 63),(R Z966 u81 81)⟩⟩,⟨⟨Z244,(R Z1282 u81 81),(R u63 Z2388 63),Z3975⟩,⟨Z486,(R u127 (R u95 Z1595 95) 127),(R (R Z2747 u119 119) u125 125),Z4158⟩,⟨(R Z746 u143 143),Z1961,Z2998,(R Z746 u143 143)⟩,⟨Z1038,(R u108 (R u98 Z2157 98) 108),Z3317,Z1038⟩⟩,⟨⟨Z315,(R (R Z1363 u31 31) u155 155),(R u108 Z2472 108),Z4041⟩,⟨Z541,Z1778,Z2794,Z541⟩,⟨Z790,Z2018,(R u63 Z3036 63),Z790⟩,⟨(R u18 Z1087 18),(R u108 Z2250 108),Z3642,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1161,(R u108 Z2274 108),Z3914⟩,⟨Z350,(R Z1442 u96 96),Z2636,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u108 Z607 108),(R u108 (R u98 Z1840 98) 108),Z2898,(R u108 Z607 108)⟩,⟨Z917,Z2053,Z3177,Z917⟩⟩,⟨⟨Z194,(R Z1229 u96 96),Z2368,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u1 Z421 1),Z1510,Z2692,Z4123⟩,⟨(R Z670 u109 109),(R u98 Z1932 98),Z2958,(R Z670 u109 109)⟩,⟨(R u82 Z998 82),Z2100,(R u63 Z3238 63),(R u82 Z998 82)⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R u63 (R u45 Z2396 45) 63),Z3979⟩,⟨Z498,(R (R u95 Z1600 95) u96 96),(R Z2751 u125 125),Z4163⟩,⟨(R (R Z750 u31 31) u143 143),(R Z1982 u167 167),(R Z3013 u114 114),(R (R Z750 u31 31) u143 143)⟩,⟨Z1057,(R u98 Z2163 98),Z3327,Z1057⟩⟩,⟨⟨Z329,(R u95 Z1368 95),Z2488,Z4047⟩,⟨Z545,Z1789,(R Z2801 u114 114),Z545⟩,⟨Z807,Z2025,(R (R Z3094 u44 44) u188 188),Z807⟩,⟨(R u82 Z1113 82),(R u108 Z2255 108),Z3756,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1169 95),(R u45 Z2296 45),Z3923⟩,⟨Z373,(R (R Z1469 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u45 Z622 45),(R u45 Z1867 45),(R (R Z2907 u119 119) u128 128),(R u45 Z622 45)⟩,⟨(R Z941 u17 17),Z2057,Z3220,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1254,Z2374,Z3957⟩,⟨(R u65 Z441 65),Z1535,(R Z2699 u114 114),Z4138⟩,⟨Z720,(R u98 Z1942 98),(R Z2962 u123 123),Z720⟩,⟨(R u82 Z1008 82),(R (R Z2115 u97 97) u109 109),(R u63 Z3244 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z293,(R u82 Z1322 82),(R u63 Z2402 63),Z4028⟩,⟨Z519,(R u98 Z1739 98),(R Z2779 u50 50),Z4167⟩,⟨Z777,Z1991,(R u63 Z3019 63),Z777⟩,⟨Z1064,(R (R Z2193 u44 44) u171 171),Z3495,Z1064⟩⟩,⟨⟨Z333,Z1394,Z2525,Z4053⟩,⟨Z551,(R Z1794 u97 97),(R u63 Z2808 63),Z551⟩,⟨Z814,Z2031,(R u108 Z3117 108),Z814⟩,⟨(R u82 Z1120 82),(R u108 Z2259 108),Z3810,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u151 151),(R u108 Z2267 108),Z3896⟩,⟨Z342,Z1424,(R Z2615 u179 179),Z4061⟩,⟨Z560,(R u98 Z1826 98),(R u63 Z2820 63),Z560⟩,⟨(R Z828 u96 96),Z2043,(R u63 Z3128 63),(R Z828 u96 96)⟩⟩,⟨⟨Z139,Z1192,Z2329,Z3934⟩,⟨Z401,(R u95 Z1475 95),Z2679,Z4110⟩,⟨Z645,Z1894,(R Z2933 u185 185),Z645⟩,⟨Z962,(R u45 Z2065 45),(R (R Z3226 u125 125) u128 128),Z962⟩⟩,⟨⟨(R u65 Z237 65),Z1271,(R Z2379 u109 109),Z3969⟩,⟨(R u65 Z450 65),(R Z1548 u96 96),(R Z2726 u181 181),Z4155⟩,⟨Z725,(R u98 Z1950 98),Z2994,Z725⟩,⟨Z1021,(R u98 Z2148 98),(R u63 Z3269 63),Z1021⟩⟩,⟨⟨Z309,(R u82 Z1332 82),(R (R Z2458 u44 44) u176 176),(R (R Z4035 u32 32) u96 96)⟩,⟨Z530,Z1765,Z2788,Z530⟩,⟨Z784,(R (R Z2009 u111 111) u119 119),(R u63 Z3030 63),Z784⟩,⟨(R Z1075 u81 81),(R u108 Z2205 108),Z3560,(R Z1075 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R u95 Z1157 95),(R u108 Z2271 108),Z3906⟩,⟨Z346,Z1436,Z2623,(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R Z590 u44 44) u140 140),(R u108 (R u98 Z1836 98) 108),(R u63 Z2826 63),(R (R Z590 u44 44) u140 140)⟩,⟨(R u82 Z907 82),Z2047,(R u63 (R u45 Z3138 45) 63),(R u82 Z907 82)⟩⟩,⟨⟨Z185,Z1218,(R u45 Z2333 45),Z3940⟩,⟨Z405,Z1500,Z2683,Z4118⟩,⟨(R Z667 u109 109),(R (R Z1904 u97 97) u109 109),Z2946,(R Z667 u109 109)⟩,⟨(R Z967 u81 81),(R Z2088 u33 33),(R u63 Z3233 63),(R Z967 u81 81)⟩⟩,⟨⟨Z275,(R Z1283 u81 81),(R u63 Z2390 63),Z3976⟩,⟨Z491,(R u127 (R u95 Z1597 95) 127),(R (R Z2748 u119 119) u125 125),Z4159⟩,⟨(R (R Z747 u31 31) u143 143),Z1962,Z3001,(R (R Z747 u31 31) u143 143)⟩,⟨Z1043,(R u108 (R u98 Z2158 98) 108),Z3318,Z1043⟩⟩,⟨⟨Z317,(R (R Z1364 u31 31) u155 155),(R u108 Z2474 108),Z4044⟩,⟨Z542,Z1779,Z2795,Z542⟩,⟨Z792,Z2019,(R u63 Z3037 63),Z792⟩,⟨(R u82 Z1103 82),(R u108 Z2252 108),Z3670,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u95 Z1163 95),(R u108 Z2275 108),Z3917⟩,⟨Z351,(R Z1446 u96 96),(R (R Z2641 u119 119) u123 123),(R (R Z4074 u32 32) u96 96)⟩,⟨Z612,Z1852,Z2901,Z612⟩,⟨Z924,Z2054,(R Z3198 u190 190),Z924⟩⟩,⟨⟨(R u1 Z205 1),(R Z1230 u96 96),Z2369,Z3952⟩,⟨(R u1 Z423 1),Z1532,Z2693,Z4135⟩,⟨Z707,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z707⟩,⟨(R u82 Z999 82),Z2106,(R u63 Z3239 63),(R u82 Z999 82)⟩⟩,⟨⟨Z282,(R u18 Z1293 18),(R u63 (R u45 Z2398 45) 63),Z3980⟩,⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),Z4164⟩,⟨(R u95 Z758 95),(R Z1983 u167 167),(R Z3015 u114 114),(R u95 Z758 95)⟩,⟨Z1058,Z2170,Z3328,Z1058⟩⟩,⟨⟨Z330,(R u95 Z1378 95),Z2499,Z4048⟩,⟨Z546,Z1790,(R Z2802 u114 114),Z546⟩,⟨Z808,Z2026,(R (R Z3096 u44 44) u188 188),Z808⟩,⟨(R u82 Z1114 82),(R u108 Z2256 108),Z3765,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1178 u119 119),(R (R u45 Z2297 45) u173 173),Z3924⟩,⟨Z380,(R (R Z1470 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u45 Z628 45),(R Z1875 u33 33),(R (R Z2909 u119 119) u128 128),(R u45 Z628 45)⟩,⟨Z950,Z2059,Z3222,Z950⟩⟩,⟨⟨(R u65 Z227 65),(R Z1259 u17 17),Z2375,Z3960⟩,⟨(R u65 Z443 65),Z1536,Z2700,Z4139⟩,⟨Z721,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z721⟩,⟨(R u82 Z1009 82),Z2117,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1323 82),Z2435,Z4029⟩,⟨Z522,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z522⟩,⟨Z778,Z1997,(R u63 Z3023 63),Z778⟩,⟨Z1065,(R (R Z2195 u44 44) u171 171),Z3496,Z1065⟩⟩,⟨⟨Z335,Z1398,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4054⟩,⟨Z554,(R Z1795 u97 97),(R u63 Z2811 63),Z554⟩,⟨Z816,Z2039,(R (R Z3119 u123 123) u128 128),Z816⟩,⟨(R u82 Z1121 82),(R u108 Z2261 108),Z3823,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u151 151),(R u108 Z2268 108),Z3897⟩,⟨Z343,Z1428,(R Z2616 u179 179),Z4062⟩,⟨Z562,(R u108 (R u98 Z1827 98) 108),(R u63 Z2821 63),Z562⟩,⟨(R Z829 u96 96),Z2044,(R u63 Z3135 63),(R Z829 u96 96)⟩⟩,⟨⟨Z172,Z1211,(R u45 Z2330 45),Z3935⟩,⟨Z402,Z1478,Z2680,Z4112⟩,⟨Z646,(R (R Z1899 u97 97) u109 109),(R Z2934 u185 185),Z646⟩,⟨Z963,(R u45 Z2076 45),(R (R Z3227 u125 125) u128 128),Z963⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R Z2380 u109 109),Z3970⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1592 95) 127),Z2732,Z4156⟩,⟨Z729,Z1955,Z2995,Z729⟩,⟨Z1023,(R u98 Z2151 98),(R u63 Z3270 63),Z1023⟩⟩,⟨⟨Z310,(R u82 Z1334 82),(R Z2459 u176 176),Z4038⟩,⟨Z531,(R Z1769 u33 33),Z2789,Z531⟩,⟨Z786,(R (R Z2010 u111 111) u119 119),(R u63 Z3031 63),Z786⟩,⟨Z1076,Z2211,Z3613,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1158,(R u108 Z2272 108),Z3909⟩,⟨Z347,Z1440,Z2624,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u108 Z600 108),(R u98 Z1837 98),Z2859,(R u108 Z600 108)⟩,⟨(R u82 Z910 82),Z2051,(R u63 Z3139 63),(R u82 Z910 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1224,(R u45 Z2339 45),Z3944⟩,⟨Z406,Z1507,Z2690,Z4121⟩,⟨(R Z668 u109 109),Z1905,Z2947,(R Z668 u109 109)⟩,⟨(R u18 Z971 18),Z2093,(R u63 Z3234 63),(R u18 Z971 18)⟩⟩,⟨⟨Z276,(R Z1285 u81 81),(R u63 Z2392 63),Z3977⟩,⟨Z492,(R u127 (R u95 Z1598 95) 127),(R Z2749 u119 119),Z4160⟩,⟨(R (R Z748 u31 31) u143 143),Z1974,Z3003,(R (R Z748 u31 31) u143 143)⟩,⟨(R Z1048 u17 17),(R u98 Z2160 98),Z3323,(R Z1048 u17 17)⟩⟩,⟨⟨Z320,(R (R Z1366 u31 31) u155 155),(R u108 Z2479 108),Z4045⟩,⟨Z543,Z1780,Z2799,Z543⟩,⟨Z795,Z2020,(R (R Z3092 u44 44) u188 188),Z795⟩,⟨(R u82 Z1107 82),(R u108 Z2253 108),Z3703,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u95 Z1166 95),(R u45 Z2282 45),Z3918⟩,⟨Z352,Z1447,(R (R Z2642 u119 119) u123 123),(R (R Z4075 u32 32) u96 96)⟩,⟨Z618,(R u45 Z1854 45),Z2904,Z618⟩,⟨Z935,Z2055,(R Z3200 u190 190),Z935⟩⟩,⟨⟨(R u65 Z221 65),Z1235,Z2370,Z3955⟩,⟨(R u65 Z437 65),Z1533,(R Z2696 u114 114),Z4136⟩,⟨Z718,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z718⟩,⟨(R u82 Z1000 82),(R (R Z2111 u97 97) u109 109),(R u63 Z3241 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R u63 Z2399 63),(R (R Z4019 u32 32) u96 96)⟩,⟨Z512,(R u98 Z1735 98),Z2753,Z4165⟩,⟨(R u95 Z764 95),(R Z1984 u167 167),(R Z3016 u114 114),(R u95 Z764 95)⟩,⟨Z1059,Z2186,Z3488,Z1059⟩⟩,⟨⟨Z331,(R u95 Z1384 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4049⟩,⟨Z547,Z1791,(R Z2804 u114 114),Z547⟩,⟨Z810,Z2028,(R u108 Z3111 108),Z810⟩,⟨(R u82 Z1115 82),(R u108 Z2257 108),Z3773,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1182,(R (R u45 Z2299 45) u173 173),(R (R Z3925 u32 32) u96 96)⟩,⟨Z382,(R (R Z1471 u31 31) u157 157),Z2647,Z4105⟩,⟨(R u45 Z631 45),Z1881,(R (R Z2910 u119 119) u128 128),(R u45 Z631 45)⟩,⟨Z952,Z2061,Z3223,Z952⟩⟩,⟨⟨(R u65 Z231 65),(R Z1260 u17 17),(R Z2376 u109 109),Z3964⟩,⟨(R u65 Z446 65),Z1545,(R Z2721 u181 181),Z4140⟩,⟨Z722,(R u98 Z1944 98),Z2965,Z722⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),(R u63 Z3265 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),Z2450,Z4030⟩,⟨Z524,Z1746,Z2782,Z524⟩,⟨Z779,(R (R Z2005 u111 111) u119 119),(R u63 Z3024 63),Z779⟩,⟨Z1069,(R Z2196 u171 171),Z3500,Z1069⟩⟩,⟨⟨Z336,Z1403,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4056⟩,⟨Z556,(R Z1796 u97 97),(R u63 Z2814 63),Z556⟩,⟨Z818,Z2040,(R u63 Z3125 63),Z818⟩,⟨Z1126,(R u108 Z2262 108),Z3866,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
