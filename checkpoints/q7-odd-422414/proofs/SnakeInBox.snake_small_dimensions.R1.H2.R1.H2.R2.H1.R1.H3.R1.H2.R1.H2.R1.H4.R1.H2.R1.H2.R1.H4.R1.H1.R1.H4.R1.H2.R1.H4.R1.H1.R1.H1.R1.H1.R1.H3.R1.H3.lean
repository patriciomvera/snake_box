import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550679928886) (lf 141838208024582) (lf 141838208024582)) (lf 1433647) (lf 132506252353743) (lf 1990771)) (node (lf 927820697673220230) (lf 12148170901) (lf 972895731106496662) (lf 16846250171)) (node (lf 119307280490633) (lf 139100906021045) (lf 139103053766861) (lf 3293509)) (node (lf 1008911880453030032) (lf 58829979639883) (lf 13282196222757367775272) (lf 102264245534736))) (node (node (node (lf 7305658333200028598407) (lf 128655746220096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 1728595) (lf 1126034063570387122)) (node (lf 114910844690577) (lf 16711606453) (lf 123709622509721) (lf 1139548160517701820)) (node (lf 120407060603019) (lf 9298023808193998979228) (lf 15101321435) (lf 3539291)) (node (lf 100617059360903) (lf 1053962173398212746) (lf 1630362445917470794) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 1089990970819895442) (lf 1117027414004367540)) (node (lf 14161240211) (lf 1116992775226982552) (lf 1558296054712647706) (lf 3424537)) (node (lf 121508719730837) (lf 14228750536) (lf 123710025179345) (lf 3391851)) (node (lf 1384585) (lf 1504246261309063238) (lf 62129722712141) (lf 131951865233436))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 102816619602099) (lf 9003002018649834406036) (lf 8121131097)) (node (lf 118209782161559) (lf 1126002723126591642) (lf 9224371956382669815962) (lf 3326259)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 16242262243) (lf 3277175)) (node (lf 837765199746654346) (lf 62127843434573) (lf 1135037413930401964) (lf 2031736)))) (node (node (node (node (lf 9799024774) (lf 123157785346106) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 123709085556881) (lf 7718199347)) (node (lf 1187857) (lf 2007221) (lf 66526963769431) (lf 1711436585663037532)) (node (lf 14563942553) (lf 106115557138589) (lf 123709890928797) (lf 3359055)) (node (lf 1417385) (lf 129206509478091) (lf 136904835915977) (lf 119856431841296))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 120410953392339) (lf 68727597867123)) (node (lf 7674638256168252850316) (lf 12282306713) (lf 136904298930389) (lf 3162371)) (node (lf 981870491076804746) (lf 175926223011872) (lf 14967070927) (lf 3473761)) (node (lf 819750800968704134) (lf 14832738507) (lf 130307900334251) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 123159932829786) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 7852433491) (lf 991335)) (node (lf 117108257235091) (lf 1414163272303001642) (lf 122610379350219) (lf 3162407)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 1013431976714764496) (lf 3309933)) (node (lf 58827831894059) (lf 114912858300615) (lf 132507057873101) (lf 1425454))) (node (node (node (lf 43431850270727) (lf 138553901154406) (lf 43431850270727) (lf 43431850270727)) (lf 133602810945683) (lf 122610110882003) (lf 16712114409)) (node (lf 963853893275631750) (lf 68723839311931) (lf 53332555816989) (lf 3506491)) (node (lf 106113677893785) (lf 7047159881) (lf 128108608643271) (lf 3375485)) (node (lf 4094009387) (lf 62127843434513) (lf 1657386792527921200) (lf 119858445107246)))) (node (node (node (node (lf 10134560903) (lf 133053390143546) (lf 10134560903) (lf 10134560903)) (lf 96768768688294) (lf 132505178546321) (lf 134706483716275)) (node (lf 114908697059465) (lf 1396146124410372118) (lf 53332287234073) (lf 139105067245789)) (node (lf 50029725442059) (lf 139101174472861) (lf 139103053717661) (lf 3162451)) (node (lf 1368103) (lf 129207314800843) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 756688309946753158) (lf 126457662455886) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446929) (lf 133604958691475) (lf 136905641320661)) (node (lf 5570256915) (lf 16711688373) (lf 123709622395033) (lf 3260675)) (node (lf 1286173) (lf 12953559201) (lf 1585320401323098192) (lf 3162467)) (node (lf 7046766631) (lf 15906513101) (lf 1126029664987136202) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607889) (lf 16443416787) (lf 942167)) (node (lf 954862087250813074) (lf 138001394393267) (lf 122610245066955) (lf 3326251)) (node (lf 1318945) (lf 118210990497927) (lf 1013431976446263456) (lf 3457393)) (node (lf 129204361732267) (lf 122609439694991) (lf 130307900154029) (lf 1687630))) (node (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 119311441649815) (lf 16980599027)) (node (lf 1253401) (lf 68723839311925) (lf 68725987057741) (lf 3408193)) (node (lf 123708011454621) (lf 13490512009) (lf 127558852821190) (lf 3506557)) (node (lf 15906218155) (lf 62127843385361) (lf 132507057856689) (lf 113261912113206)))) (node (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 8855378520966094717072) (lf 138005018468531)) (node (lf 97317584773261) (lf 100617327796375) (lf 136903762043093) (lf 139104127525053)) (node (lf 10404224881745549475850) (lf 9298023808194401697964) (lf 9298167940976811344028) (lf 3359067)) (node (lf 127005338443943) (lf 1053962173398221003) (lf 1117020816129196200) (lf 1245208))) (node (node (node (lf 1812062219) (lf 138552290541646) (lf 1812062219) (lf 1812062219)) (lf 106114751783081) (lf 133605361344659) (lf 134706483601589)) (node (lf 10403111059) (lf 16711688345) (lf 1794139) (lf 3482023)) (node (lf 103914654638229) (lf 178126521466952) (lf 1585320401054597152) (lf 3178857)) (node (lf 15637749927) (lf 15906480269) (lf 9224435015574619766954) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 131956428636256) (lf 95118293049483) (lf 95118293049483)) (lf 8855301943827497287824) (lf 14564368533) (lf 712759)) (node (lf 100615582834835) (lf 1126003273486450858) (lf 9224371956933029675210) (lf 3522863)) (node (lf 35736342732817) (lf 127007486173319) (lf 194621209362531) (lf 3309941)) (node (lf 102816082649227) (lf 999913480378695822) (lf 139104127393965) (lf 1884262))) (node (node (lf 113811198713999) (lf 7852171315) (lf 122609976533143) (lf 16846315755)) (node (lf 10805780631) (lf 106115557187757) (lf 139103322218715) (lf 3522881)) (node (lf 864779649611399312) (lf 15638143177) (lf 127008761233574) (lf 85771570872336)) (node (lf 12684992653) (lf 114912858316945) (lf 132506990739632) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 123709085573265) (lf 7852679251)) (node (lf 927837190414786698) (lf 16443154611) (lf 999917878962077846) (lf 16846119099)) (node (lf 14563877013) (lf 103916399599773) (lf 121510733389981) (lf 3211591)) (node (lf 434217) (lf 58829979607051) (lf 136905372803303) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 131954281152576) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 50033618231379) (lf 1099011914909499570)) (node (lf 6493974569610265067656) (lf 12953510057) (lf 136903762043081) (lf 1139544861982818492)) (node (lf 120409073885339) (lf 1581121) (lf 15101321431) (lf 3318163)) (node (lf 127005875364007) (lf 1679437) (lf 1630362445917470762) (lf 123155503644696))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 1089990970954113170) (lf 1135041812513849524)) (node (lf 14161436819) (lf 1116998272785121432) (lf 1558296054712582170) (lf 3244315)) (node (lf 121508719730829) (lf 1630279) (lf 123710025113761) (lf 3457387)) (node (lf 1908905) (lf 1504246261309063182) (lf 68726792478797) (lf 133051376877596))) (node (node (node (lf 918820095555379338) (lf 131956831289446) (lf 918820095555379338) (lf 918820095555379338)) (lf 133602945179827) (lf 1761367) (lf 8121032793)) (node (lf 118209782145171) (lf 1548349) (lf 1810525) (lf 3522871)) (node (lf 53330676293657) (lf 1646665) (lf 1892455) (lf 3449251)) (node (lf 1053937981860438154) (lf 53331750412361) (lf 1135039063399170220) (lf 2064508)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 132505178579089) (lf 138005152948451)) (node (lf 88520417992845) (lf 16443220149) (lf 53332287348761) (lf 1711436585663037500)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 139103322218701) (lf 3408207)) (node (lf 1482921) (lf 113813212455051) (lf 136904835915945) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 117661569302606) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672337) (lf 133605092925651) (lf 68727597867061)) (node (lf 7674638256168252850312) (lf 16711606441) (lf 123709622493337) (lf 3187075)) (node (lf 981886983818403986) (lf 1441187618913386528) (lf 14967038159) (lf 3490145)) (node (lf 1035927981531660455) (lf 15906480331) (lf 130307900137643) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 7852466261) (lf 991319)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 121510733439179) (lf 3211559)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 8302034753247350751392) (lf 3285391)) (node (lf 10994520702001000833034) (lf 122609573945547) (lf 132507057873069) (lf 1490998))) (node (node (node (lf 43433863553039) (lf 131957099724906) (lf 43433863553039) (lf 43433863553039)) (lf 102816619585683) (lf 119311441748167) (lf 16712114393)) (node (lf 963870386017198226) (lf 68723570860085) (lf 68725718605909) (lf 3522875)) (node (lf 123705863938201) (lf 14027399367) (lf 128108608643239) (lf 3391869)) (node (lf 11879686315) (lf 62128917192781) (lf 1657386792527724592) (lf 131953073193006)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 132506252353681) (lf 134706483585203)) (node (lf 97317584773263) (lf 12282388647) (lf 66526963769369) (lf 139105067180253)) (node (lf 50031738724379) (lf 139100905971869) (lf 139103053652125) (lf 3277139)) (node (lf 56628540203047) (lf 120410416439435) (lf 136904835670185) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 128656685744206) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783085) (lf 133605361377491) (lf 136905641320629)) (node (lf 10134659219) (lf 16711590041) (lf 136904298930329) (lf 3293443)) (node (lf 121506840682651) (lf 12953460897) (lf 12986944727638820388896) (lf 3195235)) (node (lf 7046832169) (lf 14027432077) (lf 1126029664987136170) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 138553095848026) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 14295916693) (lf 942135)) (node (lf 954862087519248530) (lf 103916399583387) (lf 122610245066907) (lf 3359023)) (node (lf 18143888220177) (lf 127007083520135) (lf 1013430876934635680) (lf 3482023)) (node (lf 102815948431499) (lf 999913480378728646) (lf 139104396091597) (lf 1753174))) (node (node (node (lf 113809185431691) (lf 138554572243056) (lf 113809185431691) (lf 113809185431691)) (lf 837769598330101906) (lf 122609976631495) (lf 16980599019)) (node (lf 10330573015638421454868) (lf 68723839311917) (lf 68725987057693) (lf 3440961)) (node (lf 106113677861009) (lf 14564335817) (lf 127558852821158) (lf 3539325)) (node (lf 12685025453) (lf 62128917192721) (lf 132507057660081) (lf 117659958689846)))) (node (node (node (node (lf 11208417415) (lf 119859653066816) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 8855446076609906966672) (lf 133605898215603)) (node (lf 114909770817677) (lf 100617260679318) (lf 119311441764505) (lf 1139548161054703836)) (node (lf 102814874558611) (lf 9298023808194401697948) (lf 9298167940976811278492) (lf 3391835)) (node (lf 100616656707719) (lf 981897982156300426) (lf 1117024664621220008) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 1089990970954121427) (lf 139104933028053)) (node (lf 12013723795) (lf 16711491737) (lf 51133398278171) (lf 3514795)) (node (lf 121506840682637) (lf 1679561) (lf 123710025212121) (lf 3309929)) (node (lf 1450153) (lf 8707854109071898132620) (lf 1126029114627145898) (lf 123155772080156))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 8855301943827363070096) (lf 16443482325) (lf 13798705061769037660214)) (node (lf 118207768879251) (lf 1126003273486450842) (lf 8191345281055680184474) (lf 3162419)) (node (lf 53328528777233) (lf 127008023044231) (lf 133606435250403) (lf 3342709)) (node (lf 129205167055019) (lf 999912930287337614) (lf 1135039063399416012) (lf 1917034))) (node (node (lf 113811198697611) (lf 7852171285) (lf 999917878962176198) (lf 16846315739)) (node (lf 119307817394327) (lf 106115557187741) (lf 123709890977949) (lf 3547567)) (node (lf 1008894837687255184) (lf 15638012041) (lf 1908841) (lf 1179664)) (node (lf 15906349229) (lf 123709085573321) (lf 132506990543024) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 113262180548666) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 132505178595473) (lf 7852679219)) (node (lf 927837190414786694) (lf 1548469) (lf 999917328870719638) (lf 9298289549712696230074)) (node (lf 10805780617) (lf 139100906021037) (lf 139103053766813) (lf 3342663)) (node (lf 434221) (lf 12175256455500821782538) (lf 132506789404873) (lf 113259361976336))) (node (node (node (lf 110510650499207) (lf 133053792796736) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446959) (lf 63228026216531) (lf 1126033512673722546)) (node (lf 7674566190327676371080) (lf 12953510041) (lf 119311441666201) (lf 2056415)) (node (lf 120409073868939) (lf 35738221944865) (lf 15101321423) (lf 3375457)) (node (lf 127005338427527) (lf 7315529805) (lf 1630362445917274154) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 1744981) (lf 1135043461982617780)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1558295504352788506) (lf 3178789)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 123709890961617) (lf 3506539)) (node (lf 15637749897) (lf 1504246261309030414) (lf 13429734148749316948012) (lf 136349911810076))) (node (node (node (lf 918828891648401546) (lf 133056342933606) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816485367955) (lf 5973401683) (lf 66528306077785)) (node (lf 118209782145159) (lf 35738222026805) (lf 53332555817037) (lf 3359035)) (node (lf 53330676293649) (lf 5973352521) (lf 7047274535) (lf 3187075)) (node (lf 1053944578930204810) (lf 62128917192783) (lf 1974385) (lf 105564793733166)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 132506252353737) (lf 138005152948435)) (node (lf 114908697059469) (lf 1499191) (lf 66526426882073) (lf 1711436585662906428)) (node (lf 1269787) (lf 106115557073053) (lf 123709890863261) (lf 3490127)) (node (lf 1482925) (lf 129207314784459) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 119860592590926) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 118211795902611) (lf 13724918087124272185396)) (node (lf 7674638256168252833928) (lf 16711606425) (lf 136903762026649) (lf 3195139)) (node (lf 981886983818403978) (lf 175926222913568) (lf 1008928926708973774) (lf 3514795)) (node (lf 1035923583082487942) (lf 13758980237) (lf 138004481728715) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 14564368595) (lf 991287)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 121510733439131) (lf 3309863)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 1013431976714764448) (lf 3375473)) (node (lf 102816082665643) (lf 114912858300559) (lf 139104127639757) (lf 1523770))) (node (node (node (lf 43433863536651) (lf 136355146301546) (lf 43433863536651) (lf 43433863536651)) (lf 133603213631667) (lf 119311441748119) (lf 16712016089)) (node (lf 963870386017198214) (lf 68723570860077) (lf 68725718605853) (lf 3350935)) (node (lf 106113677893777) (lf 14564270279) (lf 128108608413863) (lf 3416479)) (node (lf 12684992683) (lf 62127843418129) (lf 1657386792259289136) (lf 102266795671606)))) (node (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 8855446076609906966728) (lf 138005018599635)) (node (lf 114909770817679) (lf 12282388631) (lf 103972048106303450790821912) (lf 139104664527069)) (node (lf 50031738707987) (lf 139100905906333) (lf 9298167940976811344076) (lf 3293523)) (node (lf 10847144912192706764806) (lf 129206509461643) (lf 1117024664621465768) (lf 138548129792016))) (node (node (node (lf 900812294652502150) (lf 131955220676686) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524526737) (lf 120410953375891) (lf 139104664576213)) (node (lf 10403094675) (lf 12953395353) (lf 136903761928345) (lf 3326211)) (node (lf 121506572230797) (lf 106115489988768) (lf 1585320401323098144) (lf 3309923)) (node (lf 11879653543) (lf 15906611405) (lf 1062978719843958954) (lf 113260167282716))) (node (node (node (lf 95117487743115) (lf 126458870415456) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497320616) (lf 14832836821) (lf 843863)) (node (lf 1237015) (lf 138001394393259) (lf 138003407855819) (lf 3408175)) (node (lf 35736342732825) (lf 127008023109831) (lf 1859683) (lf 3506545)) (node (lf 129205167038635) (lf 936862535504150670) (lf 139104396091565) (lf 1785946))) (node (node (node (lf 96216999387271) (lf 136355683172466) (lf 96216999387271) (lf 96216999387271)) (lf 1089971177462849682) (lf 122609976631447) (lf 16980599003)) (node (lf 84122774184073) (lf 68723839311901) (lf 123709890978005) (lf 3473729)) (node (lf 123705863905425) (lf 15638077641) (lf 1044962122311188646) (lf 3383707)) (node (lf 11879686285) (lf 123709085573325) (lf 132506789224625) (lf 119858981978166)))) (node (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 62125695688749) (lf 8855446076609906933904) (lf 1126034063570518226)) (node (lf 114910844559501) (lf 12953510069) (lf 123709622509769) (lf 1139548161054703804)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3473755)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 1925227) (lf 113259898847256))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 981902380739747986) (lf 139104933028021)) (node (lf 14161207443) (lf 864791196094234776) (lf 1558296054712647754) (lf 3547567)) (node (lf 121508719763613) (lf 1745097) (lf 123710025212113) (lf 3342697)) (node (lf 11879653513) (lf 1695823) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 14832803989) (lf 2039929)) (node (lf 100615582834823) (lf 1126003273486385306) (lf 9224371956933029675162) (lf 3277107)) (node (lf 53330676293661) (lf 963883583378350214) (lf 15705358563) (lf 3211639)) (node (lf 129204361715851) (lf 1712209) (lf 1135039063399415980) (lf 1966192))) (node (node (lf 113811198697607) (lf 1482931) (lf 8191327264458147414166) (lf 16846315707)) (node (lf 10805780629) (lf 139101174472891) (lf 139103053766869) (lf 3178821)) (node (lf 1008911880453062808) (lf 8560262142083443769480) (lf 66528037642343) (lf 95667175669776)) (node (lf 15906218125) (lf 132505178595529) (lf 132506722107568) (lf 131953610063926))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 132506252353741) (lf 64329148424243)) (node (lf 927837190347636870) (lf 1482901) (lf 1777753) (lf 2072701)) (node (lf 119307817394313) (lf 139100906021021) (lf 139103322218709) (lf 3162443)) (node (lf 160532187676712) (lf 120410416455883) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 136352327729216) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688721) (lf 12470512451469814947858) (lf 2007157)) (node (lf 7674638247921714299016) (lf 16711688375) (lf 136903762043033) (lf 2048222)) (node (lf 837755303000948874) (lf 175926223011888) (lf 14967070935) (lf 3408225)) (node (lf 127005875298439) (lf 14027432139) (lf 1630361895557480490) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 132504104607917) (lf 5973385299) (lf 991347)) (node (lf 86321931657363) (lf 33539064422427) (lf 122610379350227) (lf 3326245)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 123709890896033) (lf 3539307)) (node (lf 1400875) (lf 1504245711217672206) (lf 139104396091627) (lf 138548935098396))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 133603213615283) (lf 5839151175) (lf 136905641238745)) (node (lf 819738705199775878) (lf 35738222026781) (lf 68725987057755) (lf 3473723)) (node (lf 88521223381137) (lf 7047094345) (lf 6913024071) (lf 3219847)) (node (lf 1053944579064422538) (lf 53331750412305) (lf 1657386792527921232) (lf 113261375242286)))) (node (node (node (node (lf 9597689991) (lf 131953878499386) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 123709085524113) (lf 134706483716307)) (node (lf 88520417992841) (lf 3691405351) (lf 53332287332377) (lf 1711436585126035516)) (node (lf 50029725442067) (lf 139101174472877) (lf 139103322218653) (lf 3539279)) (node (lf 12081004712) (lf 120410282221707) (lf 136905372803241) (lf 128652524994576))) (node (node (node (lf 110512261177481) (lf 123159127523406) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 133605361361107) (lf 139104933028083)) (node (lf 3422773267) (lf 12953493657) (lf 136904298930377) (lf 3227907)) (node (lf 981886983751221386) (lf 12953559217) (lf 1843297) (lf 3539297)) (node (lf 1035927981128999046) (lf 14832771277) (lf 138004481728683) (lf 1277980))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 14832804051) (lf 942183)) (node (lf 810733705035423890) (lf 103916399648939) (lf 138003542139083) (lf 3162411)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 1013431976714698912) (lf 3408241)) (node (lf 96218878664843) (lf 114912858267791) (lf 139104127639725) (lf 1572928))) (node (node (node (lf 43433863536647) (lf 138554169589866) (lf 43433863536647) (lf 43433863536647)) (lf 133602945163411) (lf 122610110881991) (lf 136905574121688)) (node (lf 963870385950048390) (lf 68723570860061) (lf 68725987057749) (lf 3375425)) (node (lf 123705863938193) (lf 15638012103) (lf 127008828350631) (lf 3473789)) (node (lf 11611234445) (lf 62128917192777) (lf 132507057856721) (lf 105565330604086)))) (node (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 8265082710607389065360) (lf 138005018599603)) (node (lf 114908697043081) (lf 12282290327) (lf 123709622509781) (lf 139104664395965)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 3178841)) (node (lf 100617059377319) (lf 129207314768011) (lf 1080992019110232232) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 133605092909203) (lf 139104664576181)) (node (lf 12013707411) (lf 16711688361) (lf 9150593986187708924056) (lf 3350935)) (node (lf 121508719730843) (lf 696393) (lf 1585320401323032608) (lf 3342691)) (node (lf 1384615) (lf 14832738445) (lf 1126029664986939562) (lf 117658213859356))) (node (node (node (lf 112709673787531) (lf 128657893703776) (lf 112709673787531) (lf 112709673787531)) (lf 8855301943827497320592) (lf 16443449557) (lf 843831)) (node (lf 30238247673863) (lf 846779546229620890) (lf 138003407790235) (lf 3506479)) (node (lf 53328528777241) (lf 118211393151111) (lf 63229100089443) (lf 3539313)) (node (lf 129204227498123) (lf 999913480378728590) (lf 132507057627309) (lf 1835104))) (node (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 1089973376486105234) (lf 118211661586583) (lf 16980598971)) (node (lf 10268893333) (lf 106115557187765) (lf 123709890977997) (lf 3506497)) (node (lf 123708011454609) (lf 14027399305) (lf 127558852591782) (lf 83572547584016)) (node (lf 15906250925) (lf 132505178595533) (lf 132506990739664) (lf 123157516910646)))) (node (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 8855446076609772716176) (lf 1126034063570518194)) (node (lf 114910844559497) (lf 12282405017) (lf 136904298930391) (lf 1139548161054572732)) (node (lf 102814874558603) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3490139)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 59930564976683) (lf 117657945423896))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 1089988771796639890) (lf 1135043461982863540)) (node (lf 12013756563) (lf 1116998272919437480) (lf 12765561280206010400794) (lf 3383707)) (node (lf 121506572181645) (lf 1745101) (lf 123710025212065) (lf 3359083)) (node (lf 15637815465) (lf 44535523139599) (lf 68727060930667) (lf 128653330300956))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 11289920813158069854226) (lf 16443416725) (lf 8121131113)) (node (lf 118207768879239) (lf 9224218816401005428890) (lf 9224371956933029609626) (lf 3309875)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 16242229475) (lf 3252619)) (node (lf 129205167022219) (lf 53331750412365) (lf 1080994218401956012) (lf 1982578))) (node (node (lf 783705509597364358) (lf 12685058227) (lf 999917878962176150) (lf 16846250203)) (node (lf 10268876937) (lf 103916399665309) (lf 121510733455517) (lf 3260741)) (node (lf 1008911880453062800) (lf 1663051) (lf 66528037642281) (lf 100065222246416)) (node (lf 8707709976289488486540) (lf 114912858284177) (lf 1085497268139327664) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9243cc43308f5 0x1e0a3f2c2270462 0x1df63f2877d044a 0xd023f2c3e50781) (w 0xdac1eb487b86e6 0x1954423487d87b6 0x220600380e690ff 0x1ea2441c7750ddd)) (q (w 0x221643888590926 0xf5a443c04700fd 0x1af437c488987f2 0x1e62445c32d0df3) (w 0x15c2446c7e10926 0x10dc004488f8ab6 0x224e25283409123 0x2244ac7750da5))) (q (q (w 0x8943e44897802a 0x1b963ba86e49133 0x1f7444dc3f30ef5 0x227e1378008913b) (w 0x166a369c8830da5 0x6e42cd48a186ea 0x229600a83d89147 0xf64453c3a710f5)) (q (w 0x22ae3ba874c9153 0x22b61fc83ff0681 0xd02457c3bb0681 0x76c10b48b18716) (w 0x22d60e382dc9167 0xcb245bc8950e99 0x37c24148b9844a 0x1924325883e9177)))) (q (q (q (w 0x22f443f8866917b 0x192c32c87fe90ff 0x211c32687f2917f 0x22a41ed48bf917e) (w 0x192432687f89153 0x1ffc32b88669183 0x72410247ff9182 0x230e3e487cd1183)) (q (w 0x1b6a462c2710011 0x61c12f86c50eca 0xdbc2b685988db7 0x23261748326918f) (w 0x1a2a465c2890c89 0x17a2466c62b05d6 0x120a110c2210afe 0xd02467c36b06e6))) (q (q (w 0x23461b5835f07ee 0x16da469c2370bf1 0x9ca46ac2130092 0x7c434e48d784fa) (w 0x1b9437748d983da 0x23762e385f691b7 0x229a46fc5830bf1 0x15342a788e1889a)) (q (w 0x238e29084df09ba 0x160c472c1a30ae5 0x23a6317862091cf 0x23ae41482fb1029) (w 0x23ac18883071005 0x1dac3b6872691d7 0x1542477c53711db 0x1cb439548f18802))))) (q (q (q (q (w 0x14dc47ac6f711e7 0x154247cc32b11ef 0x1cb438648fb881a 0x1bc247fc6d711fb) (w 0x22480c76b0eda 0x22481c11d0242 0x241e08d8905823e 0x1c94484c7750e31)) (q (w 0x1c7c35d86e89217 0x243e4848768921b 0xf4a488c5370fad 0x141c1a0491386aa) (w 0x7243ed49158a16 0x24660fb8334922f 0x224a48dc30f0d42 0x68c10848938936))) (q (q (w 0x247e47a832a923b 0xe5c490c4390011 0x4b4003812a9247 0x4b61fa83408257) (w 0x24962f686bd0ead 0x249e41b864d0fe1 0x24a640c86590fdd 0x1f2c495c6590fa5)) (q (w 0x24be35e86d8925b 0xc3c498c2330669 0x24d60d1829a9267 0x1daa49bc5010681) (w 0x8cc0c749398eda 0x24f615a818e9277 0x1f4c49fc64b0fc1 0x250e32687e09283)))) (q (q (q (w 0x1adc36349458f96 0x11410b46b7830e 0x24ee11c893a8d8f 0x251e16d804b05b1) (w 0x252610388950e49 0x11fa4a5c1d90011 0x76c2db494d886a 0x1934413494f8d02)) (q (w 0x193442e48278fde 0x18bc30f47f78fee 0x254e2ad85b292a3 0x1a9a4aac6750d4d) (w 0x1dd438449578a4a 0x1c6a4adc72512b3 0xd241ec471b8eda 0x257e317866e92bb))) (q (q (w 0x15da4b0c3c50fa1 0xcd24b1c1990b0e 0x1c344b04965848e 0x1fa35dc6d70d76) (w 0x1c361ec83d30092 0xea427b812b00a1 0x25a61c984d892cf 0x85a4b5c1a30aed)) (q (w 0xb9c3e3496d8346 0xb9c3de496f85d2 0xb9c40849719016 0x1b1c16e47c38f86) (w 0x1f6a363c6a503b2 0x34a2abc7df0aae 0x76410942818502 0x234646885fc9023)))))) (q (q (q (q (q (w 0x126c4b9c42d08fd 0x17e41ba859892eb 0x193c42249778bf6 0x98416c49798caa) (w 0xde42fe497b85ee 0xe9c20f497d86e6 0x25fe1ec83db06e6 0x21224c0c6b90ea1)) (q (w 0x260e3dd885f09da 0x26160f681fb0b6d 0x107a4c3c3b10bc5 0x1cfa4c4c33d067e) (w 0xd641ec47758eea 0xbbc0e482cc9317 0x6240c682c0931b 0x2646111832c931f))) (q (q (w 0x264e16e80bf04e9 0x17824cac8b70bd1 0x11c051499783e2 0x22ac39f49998082) (w 0x17e41d885e09337 0x16642fe499d8bfa 0x25dc2f0833b0762 0x1cfe441873e933f)) (q (w 0xca2441c1b70355 0x1cc00449a19202 0x1da24d2c0771347 0x70c1be49a78eea) (w 0xc7e142831e9353 0xb6a4d5c99b0b49 0x63a4d6c27d050a 0x1bbc19449af83d6)))) (q (q (q (w 0xca446d82ca9363 0x26d60dd818e9367 0xb6c17081ed03c5 0x814369832a936f) (w 0x1aac35480009373 0x1aae1b583608d53 0xf5a4ddc9390e9d 0x792355c3db0d56)) (q (w 0x1db436a49bd83d6 0x85c4de8214937f 0x236e46d82cc937b 0x270634689a70b4d) (w 0xd024e1c5bf0fb9 0x2e400449c587fa 0x1af635e86ea938f 0x1da2375c5bd0d1d))) (q (q (w 0x1342dd49c98dca 0xe441ed49cb8096 0x17ec1ba8416939b 0x1242dd49cf8bf2) (w 0x22ac38449d1808e 0x1d4435c86f48e13 0x1d462e3869a8d73 0x81227ec4fd126d)) (q (w 0x1d4c3a148ab932a 0x1a6a4e9c6e7126f 0x84a4eac6a10516 0x84a4ebc1ed03e6) (w 0x7242d249d9836a 0x274e4e982cc93b7 0x1db43a049dd8b4a 0x27862c285f693bf))))) (q (q (q (q (w 0x1d0245bc8b70409 0x116c3504741937e 0x1bf43b28710937f 0x1bf43b287068e23) (w 0x15221c2c339070a 0xbf434f46fd8802 0x1fac11187908e0f 0x278e10082250fd7)) (q (w 0x1a3a3f5c77d0fd5 0x125c1a049e58b7e 0x279e242847f0692 0x27a624e83490905) (w 0x27ae33d843309c1 0x81a4f6c5bf0bd5 0xd541ed4995932a 0x27c61a4834093df))) (q (q (w 0x1eca4f9c4f70681 0x11541a047b385de 0xebc467847f13eb 0x27e61a483d293ef) (w 0x1662470c8e10905 0x27ee2fb85fb037e 0x27f624b849d0681 0xd024ffc3570909)) (q (w 0x6241614a01895e 0x28160e488029407 0x190a503c44f0681 0x27ca504c66f0512) (w 0x62412b4a0b89ea 0x189c337425784b2 0x9f415e42598af6 0x19bc0e18596941b)))) (q (q (q (w 0x4b61fd812c941f 0x24664c381fb1231 0x1b62508c40107a5 0x6dc0d646d9924a) (w 0xcd2509c29b124b 0x1da43474a15850a 0xa2c32246bf8d7e 0x113c2a64a178d2e)) (q (w 0x6ec1604a1988fe 0x10341a04a1b866a 0x287e136829a943b 0x28862a883af0a99) (w 0x1532511c26d05c1 0x1a6a512c54f06e6 0xbc1a04a2788ae 0x28a648f8534805f))) (q (q (w 0x146628c833f0a35 0x1d5228dc3f30a71 0x10cc23f47558e5a 0x22ee44988ba9457) (w 0xf4a516c45b0c39 0x128c3374a2f8722 0x70c33745938b26 0x28ce07280089463)) (q (w 0xea426e4a3581c6 0x9b43124a3789c2 0x10242a74a398cfa 0xdac2bb4a3b82ee) (w 0x127c23f4a3d86ea 0x29060fd869a947f 0x137426c804d0739 0x29160fd818e9487))))))) (q (q (q (q (q (q (w 0x1062523c2f50651 0xcf42a4854d02de 0xed42f04a49867e 0x12f435f87189497) (w 0x1c6612685f88d7f 0xf941e1895b0a61 0x293e2df85a0949b 0x17f2508c5251421)) (q (w 0x12ac1a04a518b06 0x12a45004a538962 0x28762038a1c9403 0x17f42fb81f71495) (w 0x1d0c3a9871c94ab 0x1d0e1c085a7097a 0x25f42fc85d70681 0x19fc33c84408ea7))) (q (q (w 0x296633e86a694af 0xd252dc6710d35 0x297605680a9001e 0x297e29583550909) (w 0x85a530c4e70985 0x5c38649d993b2 0x1141eb4a6387b2 0x1d543954a65809a)) (q (w 0x1d5611685e88e57 0x1d52533c26d0c3d 0x173c322457f8afe 0x172c0c74755831e) (w 0x29ae15b818e94d3 0x288a536c05300a1 0x15ca537c67903be 0x29ce0ce8a718b0e)))) (q (q (q (w 0x120253ac1f103c1 0x67c5384a7786be 0x1a3a538c18f0bc6 0x58c1948a799202) (w 0x17bc3374a7b85d2 0x29fe476868894fb 0x2a062f181f10b75 0x22541c1df1189)) (q (w 0x1be45234a85872a 0x1bec3714a878e5e 0x11ec00e847e8dc7 0xf5c00c83d28df7) (w 0x2a2e17782ca9513 0x2a362f3872b0a61 0x1dae3b6876b0d1d 0xf943f287090bcd))) (q (q (w 0x1bec1af847a8edb 0xf4c5448360951f 0x2a4e1f285ea9523 0x283a54aca8303c1) (w 0x127c2a44a97893e 0x2a6e53e85489533 0x15ca54ec2ab031d 0x2a862c58a9f836e)) (q (w 0x2a8e2c5819d0ae5 0x2a9631982630c3d 0x2a9e2f389bb0d11 0x15c42b9801f06b9) (w 0x2aae1ac85789553 0x228e2b888a30af1 0x19ba556c2cf04e5 0x18bc52d4aaf8b06))))) (q (q (q (q (w 0x2ace39285369563 0x11ec24280e1096d 0x1c063808338956b 0x191255bc38d09b1) (w 0x2ae630e86250506 0x2a3a55dc40b0bf5 0x163c0c74abd893e 0xf0c4ad8536957f)) (q (w 0x1c4638883389583 0x138238fc72d0e3d 0x334230472d824a 0x2b1654385349587) (w 0x16cc2d8804f0735 0x2b262838a5a958f 0x17e4565c247031d 0x245452d47198e32))) (q (q (w 0x2b3e1a283c0959b 0x2b4616781ed03c1 0x2237ec5250df9 0xd5423d4ad38176) (w 0x2b5e2c185f695ab 0xa0256cc04d0735 0x149c4f54281816e 0x244e295891293d7)) (q (w 0x254a3f5c3230fd5 0x116c50b49538cf2 0x2a662918a98942f 0x25a24bac0db12e9) (w 0x14ac4ff49698a52 0x27a629189e893ff 0x259a524c5091491 0x1acc00049678a1a)))) (q (q (q (w 0x1ad635a80008d67 0x2356c6ad0001 0x1ac400046af8d5e 0x61e36281868003) (w 0x196a19cc6ff0671 0x1d7432d46b18ec2 0x1b063b186c08cb7 0x1b22362c7650e61)) (q (w 0x1d9436746c98eca 0x1bfe3b387328d9f 0x1aba356c7670d59 0x1d2c00046af8ebe) (w 0xce63a583388003 0x1aca38ac7230e29 0x1c8c38046b38e46 0x1b4637686d08e03))) (q (q (w 0x1ad2370c6ed0dc1 0x6e446346b58dda 0x1c8e1db89668ddb 0x1522398c52313cd) (w 0x69c13947338752 0x1d760f6818e8e97 0x1c2a3afc381159d 0x44c54547618e36)) (q (w 0x1d9614a88d68ec7 0xca23b3c9c90d15 0xed42fd48c785ce 0x78a4f3c33312cf) (w 0x2f45094a8b8096 0x12c0944acf800a 0x26da56ec2db15b7 0x169256fc0070182)))))) (q (q (q (q (q (w 0x1ae42f542c7858e 0x91c126818e95c3 0x2b961c38a9095c7 0x28b2573c5d313f5) (w 0x11443124a2d889e 0x1241cf4ae98c3e 0x2bb61ec83d315d7 0x17dc2fe81f70bc1)) (q (w 0x1a7c0fd85de95df 0x130a564cac915e3 0x13b4089868f121e 0x18c45574af385de) (w 0x2bde186833495eb 0x10f257cca790655 0x30c21e4afb817a 0x2bfe322862095fb))) (q (q (w 0x2c062ac86b50e6d 0x1434204816f0a9d 0x2c1602381e29607 0x1882570cae10655) (w 0xb0a583c25d0842 0x2952584ca1f033a 0x86457c4b0b8b06 0x160c2fb85fd0b7a)) (q (w 0x2c360d3800895f3 0x2a6421983a709b1 0x2c3e27b867b0a42 0x2bd2588c35b0909) (w 0xb8c19a4b138952 0x1d8425e4b158432 0x2c6648784c0962f 0x2c6e2df83810d7d)))) (q (q (q (w 0x1a32535c2b114d5 0xbbc0898b199632 0xc1b083d8963b 0x130258fc39f0092) (w 0x181e34687630c0e 0x178a590c3070d3d 0x2a042d84b2383e2 0x2c9e00b8008964b)) (q (w 0x1d2239dc7010e75 0x2c722e2c5c50e02 0xc240c7474989da 0x91c17c83348613) (w 0x2ca62df85e6963b 0x180c3b189c90d19 0x1a6a595c4ed0c12 0x2cb631d8af195e2))) (q (q (w 0x2cbe1bf810d09bd 0x2aa2592c3911649 0x44c3034b318b06 0x1ae42f6460789da) (w 0x30c5674b33865a 0x52c05a80d0959f 0x642424b35829e 0x2ce60ae8a28966f)) (q (w 0x12f2388c711084d 0x341a34b3b8702 0x2cf64798530868f 0x1ad600686b50e09) (w 0x2cfe28885130681 0x10ac5614b418d42 0x11545134ac38c6a 0x93c124818e944f))))) (q (q (q (q (w 0x2d160b183289687 0x1a225a3c9390d11 0x108423d4b498b7e 0x1f945a5c4bd0686) (w 0x11ec05e8440969b 0x16142b84b4f8906 0x94419a4b51869e 0x2d561a7857096a7)) (q (w 0x2d5e2fd83750bf1 0xd1e1e183470781 0x16c25acc2510bf9 0x10ac30e4b5b8ab6) (w 0x120a5aec6710c6a 0x18dc30f4b5f81c2 0x2d8e0da818e96c3 0x12125b2c313031d))) (q (q (w 0xeb40524b6781be 0x2dae0728b1096d3 0x11ea5b6c6b70e79 0x23b429a4b6f869e) (w 0x23d429a4b718d1a 0x1a225bac32916e7 0x28b455c4b778cbe 0x2dee09089ea96f3)) (q (w 0x2df62bc836f0ae5 0xb6a5bfc2fd05b9 0x2ce25c0c6210d2e 0xea45634b3985ce) (w 0x120a5c1c55b16b6 0xde446e4b8586b6 0x47c16e4b8786e6 0x2e2e50e854e9713)))) (q (q (q (w 0x2e361cd80070879 0x153256fc0c315bd 0x2e3e2918b8b092e 0x2e4619e836b169d) (w 0x2e4e19e834f169d 0x2e5619d858515dd 0xd025cbc305031d 0x2c8a5ccc50309fe)) (q (w 0x2c8e2d885bb076a 0x2e6e39786f90651 0x2be41ee8b9d8a6e 0x2e7e1a8848295f3) (w 0x1a3a39dc73b0b01 0x13cc177853711da 0x2e8612885fa91db 0x1a6a5d1c01f0351))) (q (q (w 0x2e8c2b84ba58ba6 0x9f413b4ba38ae6 0x128c2414ba78536 0x17242d84ba9869e) (w 0x2eb62c683409757 0x2ebe25184990681 0x2d525d8c5890ae1 0x3945c24b558b12)) (q (w 0x15c41b68aa89767 0x12d42568340976b 0x2ede22d8a08896b 0x21ea5dcc583155e) (w 0x282243dc455075e 0x17da5ddc33d0b1a 0x7cc4da4bbd8b92 0x173c4c286a0977f)))))))) (q (q (q (q (q (q (q (w 0x2f0e15d818e9783 0xca25e2c5cd0681 0x47426e4bc785d2 0x2f2e174832a9793) (w 0x6c0db82970351 0x2f361a784830aea 0x2f3e2e783050d41 0x2f4631e83010d3d)) (q (w 0x2f4e19e83751411 0x1b3e0c386cf0395 0xa6a5eac57b0ae1 0x9642f34bd784d6) (w 0x24e439489810d12 0x2a840c742598e4e 0x173c18a86a097b3 0x6ec2fc4bdb8ce6))) (q (q (w 0x63a5eec5c70b1e 0x7ac1294bdf8c7a 0xe9c1d48a9897c3 0x2f9648684c097c7) (w 0x2f9e2cb818b0c85 0x2fa61898315031d 0x28a25f5c6810d4d 0x9840c74bed85d2)) (q (w 0x2ef650e8bbc97df 0x63a5f8c3dd0bf5 0x26843464bf39462 0x2fd65508ba29343) (w 0x2fde1f285bf1519 0x2be25fcc2490bfd 0x7ec34f4bfb85d2 0x2ffe395853697fb)))) (q (q (q (w 0x2d364ac89091699 0xcde31683370b01 0x30061da83ab09b1 0xc22280c5011561) (w 0x23cc3a24c03861a 0x149c6008bae980b 0xd02603c67b0866 0x9b416d4c09875e)) (q (w 0x30361f28b289817 0x303e31982670c41 0x14065d78c070a01 0x145a603c05d0145) (w 0x18bc558869d060e 0x175434e4c118ce2 0xd042e98ab09827 0x187457e861e982b))) (q (q (w 0x305e2ad8b5495fb 0x181a0c3c6c5030d 0xd542b8460785de 0xd5c45284828d8b) (w 0xcf431d8a0e914b 0x306e31d83409833 0x17ea60ec5cf0d39 0x2fd260fc5cb0492)) (q (w 0x2cb41a04c21855a 0x308e05d82da965b 0x17aa612c2b31785 0xd245a74c278e56) (w 0x11c1eb4c29867a 0x30b61ca85bb1857 0x297a5d5c3891755 0x3240624c2f81c6))))) (q (q (q (q (w 0xc3c185818e8193 0x30ce19e85169863 0x8a6114822d0d6d 0xcda61ac4310681) (w 0xcde35b873d0eb6 0x1cf638087590c59 0x11fa3acc3a913e9 0x187261bc43701c6)) (q (w 0x30ee2158c398c62 0x17da444c3891111 0x160c4898c3d8756 0xe241e94c3f87ee) (w 0x27161fb89c49883 0xd041fe858d15dd 0x27e61fe89f89887 0x171c5c38a270681))) (q (q (w 0x311e445872e988b 0xf62624c1bb0bf9 0x2bae1aa891315d6 0x2bba625c34915d9) (w 0xea45034c3d987a 0x31363958538940f 0x122429c4c4f8bce 0x314e2c186c498a3)) (q (w 0x2f2633d84391791 0x31560d383590aed 0x2b5262bc44d0881 0xd542958483017a) (w 0x30405c8a5e98b3 0x15c41bc88a298b7 0x317e2ea818e98bb 0xb6a5d8c34b1761)))) (q (q (q (w 0x24341664c61918a 0x10cc1a4847a921b 0x319633b86a698c7 0xcec1b68b8715d9) (w 0x319e31e869e970f 0x19ba634c45b0681 0x31b634d8c6b90f6 0x1d7e1c08b170ebd)) (q (w 0x17da58bc8fd0e89 0x29aa637c341076a 0x6c0734c718baa 0x31d62c1857098e7) (w 0x1a7263bc3f51401 0x19e43534c7983ee 0xfcc613851a98f7 0x31f6122818e984f))) (q (q (w 0x44c2604c7f8496 0x320e2ad88a29903 0x321600d80bd0011 0x2fb2643c3570905) (w 0x12842414bed89ce 0x2b162798ac49913 0x2f2a645c1db05c1 0x16ea646c4e711ee)) (q (w 0xfe41cf4c8f8ab6 0xbbc3474c9187b6 0x120c22688a89927 0x2f2a64ac9ff06ae) (w 0x99c0c74a7994f2 0x326635c89ec992f 0x63a64dc49316e9 0xca264ec30305fe)))))) (q (q (q (q (q (w 0x242c25f4c9f85e2 0x14241a044bf8a6e 0x328e2a48ca18a1a 0xca259cc4e91671) (w 0x15545ea4ca585ca 0x115c226861c97ab 0x32a603a8214994f 0x329a655c1db05b9)) (q (w 0x17d410a4cad8ab6 0x8dc1094caf8ad6 0x32ce03d83da9963 0x27ca65ac44d0879) (w 0x30426c49f388aa 0x2ef45004cb789be 0x19cc3a84cb98952 0x32ee0cc85728ea3))) (q (q (w 0xe7a57dc44d15f5 0x242c25e4cbd874e 0xeac1cd4cbf8a6a 0xf0a660c5bb0b66) (w 0x100c2a74cc392b6 0x2bde1228af6998b 0x53a663c27105b5 0x297205ac14b016a)) (q (w 0x71605681c506f6 0x33260f981f70d41 0x2a02665c1b9035d 0x187a540cb5b0ab6) (w 0x1a22666c2670c66 0x66410846658cca 0xb7405f82d8999f 0x334e0f985fa99a3)))) (q (q (q (w 0x51c0a481f900c9 0x335e089898c99ab 0x336605c80450011 0x1eba66dc9bd0f91) (w 0x27244f24cdd82b6 0xf624c6c2ef131a 0x1f7a4e4c35700ee 0x19ec3124cdf8c4a)) (q (w 0x21ec02284da99c3 0x338e1c983d307b6 0x1f225dbcbb70cdd 0x2f9c5074ce5842a) (w 0x1f40044a099412 0x339e3e48be780f6 0x120a4e3c9c708fd 0x169a674c47b190a))) (q (q (w 0x8dc4bb49d393a6 0x1a0c3964ceb8312 0x1b6636c82068e5b 0x22de4f681c9116d) (w 0xe7422a867f09b9 0x236c195439d8682 0x7cc13f832091b7 0x33be62b848299db)) (q (w 0x138426f844f1811 0x33c633f86a69813 0x189430e828304e5 0x32f665e83d899e7) (w 0xd7a470c8e107b1 0x33d6242847f06da 0x189267bc4330c49 0x33e6219861d0506))))) (q (q (q (q (w 0x10cc67c82730c49 0x138451b839c99f3 0x8c464c8bca873b 0x33ee0f885f89933) (w 0x15c42bc81b90351 0x27fc226848299fb 0xed42f14cff86ae 0x16ec53a85b09a03)) (q (w 0x1d063a085a494eb 0x15e2681c3790aed 0xdac6044d0586aa 0xd02683c3db07ae) (w 0xd5467e4d09869e 0x33e633d8cf89a17 0x1a9a686c925174d 0x19cc3534d0f8ce2))) (q (q (w 0x1a741da85169a23 0x238452f4d138d3e 0x80a470c35513de 0xdbc24146d38da6) (w 0xca43e74d1586f2 0x34660fd85e29a2f 0x15e20f3c04703cd 0xe7268dc0170032)) (q (w 0xe76242847f069e 0x312e19d88cf1895 0x1cb421f844f09bd 0x34762c18572887f) (w 0xe7a68fc1910405 0x176435045ad8b5a 0x348e1d4839e9a43 0x299a692c36d06c1)))) (q (q (q (w 0x17da693c6770c5e 0x2ab42dc4d298b1a 0x296c34e83a904fe 0x134435345b98b9a) (w 0x1a9c263869e955b 0x235c55685bb059e 0x30c2dc8baf15fa 0x329c317861f0c3a)) (q (w 0x173c182869c8b73 0x28c446b827d031e 0x187c30e80c30b72 0xeac2dd45b98c5e) (w 0x11a457e4aad8b66 0x8944554d2b8d4e 0x34b6035877a9157 0x195c3f74d2f8fa2))) (q (q (w 0x8943e74d31903e 0x34d61a283c49a67 0x313a69bc3e90bd9 0x195c4314c4f87ca) (w 0x313c3eb4d398ffa 0xf946618538989f 0x34ee32a87d89987 0x19543e94d3d8fa6)) (q (w 0x20fc32c87f89a7f 0x1874219883f9a7e 0x350e27387e29a83 0x35046954d458faa) (w 0x17a2695cca70c3a 0x13cc29a4d419302 0x14a43368bb49a8f 0x187463d846915fa))))))) (q (q (q (q (q (q (w 0x195c3ec4d49994e 0x34ae6a48d2a9a97 0x16ca6a4c1bb12f9 0x196441d4d4d8b96) (w 0x226c25f4d4f8fea 0x1f5c3f18d4f09ce 0x53c05381510fba 0xd642bc81290026)) (q (w 0xe6c68d89570796 0xb74086804d0012 0x16ec1bf84210b72 0x16cc0fb81fd03f6) (w 0x28b461d8d4d141e 0x2ab41a08453085e 0x28c413e818f03aa 0x34ac30f80c311ae))) (q (q (w 0x1db225fc6a70c3a 0x1f643e887d7068a 0x132c2a487d30fba 0x187457e84d1164a) (w 0x1f2a1a2c5bd06fe 0x14ac56c489b9a96 0xd1421986a705ba 0x12fc19e858906ea)) (q (w 0x2ab42dd85b303f6 0x7546a6857b0b72 0x28c413e818f11ae 0x18740618d2b0cde) (w 0x4cc28e43458c3e 0xf0a25fc5490aa2 0x89440b4ad987ca 0x34ae2f385e907ca)))) (q (q (q (w 0x1f3c6a8c15d0f5d 0x16cc68c82dc9aa7 0xcfc57e4d19955a 0x2c8c2d884df0bc6) (w 0xd126aac04f0096 0x7b40f24d578cfa 0x1d841e14d598422 0x35761c08a4c9ab7)) (q (w 0x84c1088045164d 0x357e17c818e964f 0xb7416b867d04e9 0xb746688b269ac3) (w 0x63c6b2c1cd1ac7 0x35a60e6818e9acf 0x19026b5c7090785 0x1dea6b6c69d08b6))) (q (q (w 0x37414d4d6f87d2 0x2ba44654d718342 0x7b416d4d738c3e 0xa4c15f4d7585c2) (w 0x2b026bbc1b704fa 0xd72560c3e70702 0x156c2bc4d7996fa 0x35f62ad85729af7)) (q (w 0x8426bfc28505b1 0x2f3a6c0c1bb036e 0xc142e786731ada 0x35b6227843c979f) (w 0x42a4dfc9bf0c81 0x7444de4027804e 0x9f46bf4d83842e 0x18fe4df863e9aff))))) (q (q (q (q (w 0x26fe1f383f31069 0x361627384e90f8d 0x1e5a5ffcbff0bd9 0x1e826c3c7c50926) (w 0x16623d0c8510926 0x28742fe4d899a2a 0x363613e829a9b17 0xf0a6c7c41d115d)) (q (w 0x1cdc2ac4d9192b2 0xe041e046b78d6e 0x364e1c083c28783 0xa6a67ac43719e9) (w 0xf9c29c4d958342 0x36663408cc09b2f 0x63a6cdc2b1031d 0x367e1518d9d853a))) (q (q (w 0x214a663c67d198d 0x1ee66c287b909e6 0x36862a68a210a39 0x1a226d1c62f0d39) (w 0x1b2439c45c38b86 0x1bae49c86ea8d93 0x366239cc3b50bbd 0x36040c74d9983b6)) (q (w 0xcec19e851c9b4b 0x1ee63dc89829b4f 0x168a4c1cda71449 0x3043104a258aaa) (w 0x1a7a6d4ccc70cfa 0x36ae34e87398e72 0x1f5a6d6c4cd1ad9 0x13cc3d74daf8a46)))) (q (q (q (w 0x11fc37d80e69b63 0x36d603880089b67 0x15842b94db780ea 0x1f7a6dcc6810cfa) (w 0x25043288dbb9562 0x103c1a04dbd8fa6 0x17bc20a4dbf8812 0x8526e0c3b106ea)) (q (w 0x63a6e1c0150036 0x8dc0c74dc583e2 0x145a6e4c23d1b8f 0x2cfc1d7891509fa) (w 0x19e42af4dcb88b6 0x359a6e6c5b70b6a 0x7dc0c4818d0d02 0x7446a64dcf83f6))) (q (q (w 0xe5c09084de9ba3 0x106c19d841c9ba7 0x107619f84168837 0x37560f881f70421) (w 0x19646ebc2ad0f95 0x376e3e989411bb3 0x1f826eec3e50a6d 0x193c32487df1b46)) (q (w 0x85402381e49bbf 0x6ec0db81891b02 0x378e016810a9bc3 0x2e5619e8a1d1729) (w 0x17dc2fe85d516c5 0x17541238b5696c7 0x5943e781b7031e 0x379e32587d29bcb)))))) (q (q (q (q (q (w 0xcb26f4c6510fbd 0x81c44a8deb8dde 0x16145b189c51a5e 0x32225b1c191067a) (w 0x16342ff4c898a46 0x19246ef87e103e6 0x27862ea89e10fb2 0x1f843ef862f18d9)) (q (w 0x1f3a6f6c6490c9e 0x8dc12387c916c6 0x15dc5ab8de50432 0x10443bd8ded0fb2) (w 0x6344f0837506d6 0x372c3504b638baa 0x13a45ce4dcb8d3a 0x2e763e787d702ba))) (q (q (w 0x18d426c83a70681 0x1f626f2c5270866 0x191c32787e111be 0x2e765ce87d49bdb) (w 0x36f431a8de5143a 0x372c17183dd0d2e 0x2b3427e8b9c9b7b 0x37b43ef8dbd0d36)) (q (w 0xc540f9830f0f5e 0x17541ee8dcb05c6 0x2e760898be4959b 0x2b345f2c5d519a5) (w 0x1f446978ac099a7 0x16dc48981590fb6 0x25043bd87c90f9e 0x2d0c11b824703d6)))) (q (q (q (w 0x1ebc1d485fb15ae 0x1f641a087d70faa 0x116c48a84fd167e 0x1a743508ddf09c6) (w 0x17540c68acd19a6 0x2d8c50e87d69583 0x2786560833d13c2 0x49a560c5211485)) (q (w 0xc0434e4acd809a 0x1f7a5b1c6770c7a 0x15746668cd38c9e 0x145c22a8aaf0fb2) (w 0x36f6098852f0972 0x1ebc6de89150fad 0x163427e8b3f0faa 0x2f441da863d0bfa))) (q (q (w 0x36f65b185c70cee 0x14d2635c5ef18d5 0x1e643e78163188e 0x19bc24384b50562) (w 0x19ba6efc4e30c7a 0x377c3eb8915095e 0x31ac6de82190be2 0x18f45e88b63076a)) (q (w 0x6ec2ff4b638cee 0x36f632987ca98d7 0x18bc1558ddf8fbe 0x163c6244de59462) (w 0x37be6f2887b1bdb 0x24b26f8ca1d0a91 0x1a6c2e982ab175e 0x37946f7866b0cee))))) (q (q (q (q (w 0x81a5b1cb63031e 0x1a9454d46bb8d76 0x2a6e48a869f0d46 0xa846f9c6570f95) (w 0x63c31e8aaf0fb2 0xdfc4e94de59bca 0x2643e483bb0392 0x1ebc0bc81130486)) (q (w 0xc2c5c585fb0faa 0x1a9433a82e30626 0x2ac435187db0aae 0x101c2e987510d36) (w 0x280425984a9122a 0x155e5588cd28133 0x155c2e98baf1a7d 0x334a2abc5830fb2))) (q (q (w 0x274e3ec869d0ce2 0x17ea6fac61d0fbd 0xc2c3e78b390432 0x1ebc1a085d313a6) (w 0x2cfc43d84550faa 0x2643eb855709fa 0x160c333818f0fb2 0x2d8c3e6858f0b1a)) (q (w 0x24aa04ccde5090e 0xa843e585d3175e 0x63a185c87b0bee 0x2646f2830b1bde) (w 0x155e32c87ca8617 0x1f62495c64f0fb1 0x247c29c497992f2 0xb8c50e87d702ca)))) (q (q (q (w 0xf742438dcb144e 0x15cc49549d386e6 0x1f7c4e986730ac2 0x17cc3bd87cf1562) (w 0x8645a181b5049a 0x19c46f445f39892 0x58c5cd853893a7 0x289c15b87ce944f)) (q (w 0x18ec4e9869f05c6 0xd043e987990fae 0x174c5d784b51402 0xf7424385f30bf2) (w 0x37940c78c4906e6 0x1a8a04cc30b0132 0x1a7a2f9c63d050a 0x2ebc3e989d3050a))) (q (q (w 0x26431e85f30ba6 0x1f5204ccde50616 0xe04261430b8702 0x274e20883408be7) (w 0x2af2513c5830fb1 0x7443e44abd8a46 0x2d3c002835e9673 0xc4c34f4b638882)) (q (w 0x37965d78cb49893 0x19b40e183790b35 0x6540c1825e9bdf 0x2bc35986cd0dbe) (w 0x81416482cd0016 0x1bbc44a86e50406 0xb32366c1c9064e 0x225437282050072))))))))) (q (q (q (q (q (q (q (q (w 0xc9c36686ef0dbf 0x72436f46cd8392 0x37de0e485a28dbf 0x37e61bc836d111d) (w 0x664139800714e9 0x2a0c0c78dfb833a 0x19e430e86250c66 0x14a46aa4dfd8ab6)) (q (w 0x30c3098cb50012 0x6742ab4d558cf2 0x355430f8633031e 0x1f4c2ad8aad1bfa) (w 0xe245ad85cd0ba2 0x37fe33c8cad0682 0x19e430e8d550c3d 0x199c6ff85729aab))) (q (q (w 0xe245ad85cd1aaa 0x19e465683411756 0xd2c1ac83550ab6 0x156c3198bd89aab) (w 0x2bf42948c2c9bff 0x2d6c2ad833f0762 0x63a616c679072a 0x2a042dc82631546)) (q (w 0x30c0048395185a 0x35546ff861f155e 0xd641aa855b0cf2 0x241c48c34985b) (w 0x30b40f881d716b6 0x30b61a583590cf2 0xe541a084310011 0x19e461685bb155a)))) (q (q (q (w 0x30b61a583590ab6 0x63c61ac58b0ae5 0xe245ad85d11bfa 0x18c43198341155a) (w 0x156c33c8c2d0c3a 0x15ca616c34b06b2 0x2a0c0c785871bf6 0x2d6c2dd8a8103e2)) (q (w 0x1eba6aac55b0cf2 0x2bcc0fe81fb029a 0x37ee3f185bd0bc6 0x30b61aa8c2d1281) (w 0x25121cec5270739 0xd6c4a04dfd84de 0x37f60278dfd0012 0x37fe1ae80050879))) (q (q (w 0x37fa448c35b1121 0x2b1a6ffc341071a 0x37fc19d83531242 0x37f43128ae91122) (w 0x156c33c85ab009e 0x248c5c645ab985a 0x248e47f82069243 0xa0c2e781b7031d)) (q (w 0x248430e86251572 0xcf41a7835316fa 0x16ac55685b3185a 0xd725c6c55b0cf2) (w 0x1405f80bb073a 0x6246a6859a873b 0x241ad8a711552 0x187431c8635073a))))) (q (q (q (q (w 0x16cc6168397085e 0x2ab45c6834115d2 0xe762ad86790b56 0x1f346e7826d1745) (w 0x63c6a6859b1bf6 0xd045748a2d0b66 0x29c62ad8679155a 0x161c2b9819d1289)) (q (w 0x117c53881890bc6 0x10ac5ae861d0c72 0xe6c001804d06ba 0x2e341a0839d0faa) (w 0xdfc2d585b3155a 0xe76616855b0cf2 0x2d7430e86391aa9 0x19e419f8ae90856))) (q (q (w 0x98c6b945ab8ab6 0x29c60c5859b1746 0x2e360ce81c30ae5 0x19140c7861f04e6) (w 0xd042e485cd14e2 0x7740ef835d0b56 0x7c46168003000e 0x19e41ce85bb16b6)) (q (w 0x2f1455c4a718ab6 0x156c1ad88910b56 0x250433c839d16b6 0xd3c4a0439d94e2) (w 0x7c45ec439d873a 0xd4c4908b5b0b76 0x30b42ad86790676 0x16ae1ce86330c62)))) (q (q (q (w 0x2ab45ad858b1b89 0x16ac1a08dff1552 0x30b42ad86791122 0x16ae1ce86330c62) (w 0x15cc00f81991529 0xe742ad818f0b16 0x2e8c00f889e94e3 0x6240e886690ae6)) (q (w 0x18c41a08aad14e2 0x19e4312839d0c66 0x9bc2ab4a718ab6 0xd3c1a987d30012) (w 0x19e42d5862514e2 0x98c1a245ab8ab6 0x29c633c855b0c3e 0x37fc268833f0735))) (q (q (w 0x18746c186a714ea 0x355a54ac55b0cf2 0x29c40c78a9504da 0x346c00f8aa90b16) (w 0x2244061800906a6 0x19e42d5861d0c3e 0xd4e1ce8c2d0ab6 0x63c2e788d912a5)) (q (w 0x16e430f82631546 0x16ae2ad86790c5e 0x19bc239858906b9 0xc30e8de50d4e) (w 0x16ec1cb8aad000e 0x19e41ce835303ae 0x2df2448cc2d0ab6 0x224431883410526)))))) (q (q (q (q (q (w 0x2a8c0c781d7155a 0x19e41ce835304c6 0x373c0c748918ab6 0xd042c48aa117ea) (w 0x9cc54185b3155a 0x156c33c86310c66 0xe741a980070006 0x19e444883451122)) (q (w 0x2482448c39d0ab6 0x16ec5568341069e 0x18941a98003185a 0x156c33c889115d2) (w 0x24840eb8bd89243 0xd4c448861f0c66 0xd4e2ad8679073a 0xe762e485850681))) (q (q (w 0xe742cd833b1501 0x187c57486330c6e 0x2d6c67e818f04c6 0xc02781dd03ae) (w 0x156c2bc81b90cf2 0x782448c353111e 0x30c1338009034a 0x634144861d0c3e)) (q (w 0x22441a9855b0af2 0x19a432249218cf2 0x223c490845112a7 0x1d2c0044a7186a6) (w 0x187a540c0c30e97 0x19e44488a8114e2 0x24840c7868703aa 0x223c2ad85790372)))) (q (q (q (w 0x9bc67e4a7186a6 0x1d2e2bc874b000a 0x2502540c4e30d41 0x29c43f1862f086e) (w 0x7443a586250c3e 0x63c0ea86791122 0x156c2bc81b91242 0x2512541c353111e)) (q (w 0x18bc5418009034e 0x187c3128a710fc6 0x63c0e881d50e96 0x6e433c88911242) (w 0xd4c447855b0af2 0x248613189449123 0x173c0c786370c3e 0x223c2bc81b90b56))) (q (q (w 0x156c44885b306a6 0x373c13945ab8cf2 0x2652538c18d0346 0x29c3bd8d2f044e) (w 0x15ec3a589d1072a 0xd4c2bc8191111e 0x22442d985bd0b76 0x26563e486790ab6)) (q (w 0x2654541c26d1289 0xdec322861f14e2 0x6e42cd833d06ea 0x1f741a9888f0af2) (w 0x178c0fe81f7031a 0x22442d985ab155a 0xd124cac6790ab6 0x223c2c483410c62))))) (q (q (q (q (w 0x19e44488aad06a6 0x1346fd4a958ab6 0x2a5413687cd0e96 0x29c421784530faa) (w 0x18c45168ae90c3a 0x6344ca85890682 0xd4c2bc888f0bc6 0x16ec1bf8aad0b66)) (q (w 0x16ac2ad86791122 0x63c4908ae88b57 0x16ac2c18d4d073a 0xd4c44785790372) (w 0x19e42ad88910b66 0x63c1348ae88b57 0x15e40dc8d4d073a 0x22442d98353111e))) (q (q (w 0xe762d586790ab6 0x1d2e19e86311905 0x2ae4490c5890681 0x18740c785cf0e96) (w 0x15e40dc80c304d2 0x2ab42d98353111e 0x16ac2ad86791122 0x18dc2f14269873a)) (q (w 0xd042c48755031a 0xe74134861f15d2 0x6e444885b3155a 0x156c1a9888f0af2) (w 0x13409742698cf2 0x12bc5728a0086a7 0x16ae1c883d6873b 0x1494201807907ad)))) (q (q (q (w 0xc6c0c6831c8e97 0xd841d48aec8637 0x1a8a18ec6a51522 0x25423aacb3f062a) (w 0x7c67448918ce2 0x122424687a292a3 0x1eac245885c932b 0x124c3cf47ab932a)) (q (w 0x30c13b483d907a 0x106213bc2830c26 0x211a141c33d067e 0x223d5c7ab107a) (w 0xdbc547485d81c6 0x11c1084a7188f6 0x23560ee88d4952b 0x23ea54aca950429))) (q (q (w 0x289a572c33b14a6 0x289e3e589450cae 0x2f1620084131a5d 0x1f645ecc2690fbd) (w 0x30b6324864717eb 0x8521a2c6790689 0x21f2641c1bf0372 0x267267ec33b073e)) (q (w 0x19c46d14d558b1e 0x1cee0d8873a9aaf 0x1f5a1b8c3710065 0x238a6d1c77b02ca) (w 0x125c09648e389f6 0x27f42a84dcf8a9e 0x37f61f285389bf7 0x23e6173815d11f1))))))) (q (q (q (q (q (q (w 0x2bea4f9c49d13e5 0x19e45ad4afb88da 0x21e6293887896b7 0x32b25e8c67717a1) (w 0x14ac4f74cad8cf2 0x368e6d187ce93df 0x33da41ec9951079 0x14ac56a49958cf6)) (q (w 0x27e629589f895ab 0x33324e4c52b1391 0x19c42dc4ccd8cfa 0x33de1fe8d288b73) (w 0x32c267fc52b19fd 0x3946ca4dff83a2 0x2b0e24d8ac29b2b 0x22925c8c3731721))) (q (q (w 0x14ac61448a58a56 0x2f063398bc09853 0x318a5c3c373170d 0x6345e74c638a56) (w 0x2c9633f8b24979f 0x3112575c52b15d5 0x14ac6254c458ce6 0x238629588e09897)) (q (w 0x2e0a6aac1891aa9 0x19dc5c04b838cf2 0x341e2948d069703 0x212564c6711591) (w 0x3b2041c0830006 0x28ba042c0eb000a 0x19dc5bf40eb8a52 0x28be2888ac281db)))) (q (q (q (w 0x36a2561c4a31851 0xbbc5954b7f84e2 0x30a60b18c9a9657 0x325264dc52919c5) (w 0x7c42ef4c958a56 0x2ba4322861e8bbf 0x2cde00a8b3699c7 0x49a6d4c1a1174d)) (q (w 0x2682093c003000a 0x15b46654e0185ea 0x23cc29a4ccb803e 0x20e41f387949c07) (w 0x1de41f387b49c0b 0x2a540f881e49c0f 0xe045794e098422 0x38361d3839a9c17))) (q (q (w 0x383e393893913c9 0x2c9a708c5bf0b45 0x16bc2b04e138096 0x15cc5be859a8b5f) (w 0x385e33d86a69c2b 0xcfc22784190a91 0x14a43ea4e19867a 0x2db65b685809c37)) (q (w 0x20ba70ec1a10011 0x223c5c78b07d2 0x2ab42f14e1f80f6 0x35e42bc4e218b66) (w 0x388e1c085a69af3 0x188a5b0c67116c1 0x148435346398c72 0x389e05c81289c4b))))) (q (q (q (q (w 0x85454a80150101 0x38ae0e882109c53 0x137a716c37b0069 0x2a2c16d4e2f8a42) (w 0xbde17b818d12f6 0x35ca4bdc67d05b1 0x17543504a8b84da 0x38ce0f882d89c63)) (q (w 0x11ea71ac50d13f9 0x18c0ff4e378996 0x114432140638bb6 0x190e34186a68bb7) (w 0x36ca71cc45b1411 0x3043124e3b8c26 0x138629484e09c7b 0x377271fc4330df5))) (q (q (w 0x48c26f4e0f9c1e 0x27bc3e94e418d06 0x18843ef4e438fb2 0x340668085b69c8b) (w 0x26ee4f289bb13d9 0xb8416e830317dd 0x392603a82169c8f 0x1f7c4bdc26d12f5)) (q (w 0x63c0f583349c97 0x393e33b869c9c9b 0x393a66cc01519b1 0xdb44fa4e518c7e) (w 0x2f3a4fac47f090a 0x2f3e17c81d512f6 0x2172729c2e305b1 0x1ce4727485d9b2a)))) (q (q (q (w 0xd6c2bb47398cee 0xf5272bc55d1cab 0x127c3eb434d869a 0xb8402289d69cb3) (w 0x7cc54a4e5b85b2 0x397e1808b969cbb 0x16ca730c0e10f31 0x1dea731ce2103ee)) (q (w 0x19243f04e65844e 0x39a632487d89ccf 0x148c735c6510fa5 0x1f6c1c087d09cdb) (w 0x39c629386a69cdf 0x1f6a739c52b0d4d 0x39de3ef8e7584d2 0x2a726d2cd7f1b49))) (q (q (w 0x13c4f54e798542 0x2b7c3104e7b8096 0x19d434f4adf8cfa 0x20b2520c6751482) (w 0x230273ec5270a56 0xb623a0c1c90e82 0x160c5d14e7f8cee 0x27760e489dc9d03)) (q (w 0x3a0e41783811091 0x24542a686a50d35 0x17e4334858d0cda 0x2a6a197c32f0662) (w 0x3a16334858d0cda 0x19bc35185450bed 0x17e4199854c9d0f 0x1a9a744c6a50d22)))))) (q (q (q (q (q (w 0x3a2435085f70a7a 0xcbc7428e870cd6 0x362c1998552865f 0x19bc31d8695143a) (w 0x3a1619785d31402 0x2a6c48a83310aa5 0x3a14334858d0bde 0xcbe19785d31402)) (q (w 0x393a198c2fd1cfd 0x27845354a9b85fa 0x3a1632b884a9cff 0x1fcc3f884250ebd) (w 0x194c3fd87f50ff2 0x145c2278a8f0fbe 0xf74271816d080a 0x19b43aa817b075e))) (q (q (w 0x2d5c2fd83350b06 0x19cc33a86910bf2 0xae41538e7f0d4a 0xc3c6ab8247065e) (w 0x17e2197cc7114d6 0xc3c19786a30cd2 0xcbe6388a6b048e 0x56e0ad81570eed)) (q (w 0x53c0a4803f00c9 0x1a940018950884b 0x1d7e08987ae8d23 0x1fc63fd8d930fe1) (w 0x1fce10288ff0785 0x1f7c47fc6470fc1 0x28dc4fa84dc92a3 0x21e2638c5270866)))) (q (q (q (w 0x21e21b7c36f06f2 0x2d8273fc36b06e6 0x7344da4b6184ce 0x3a260ea897a9d0f) (w 0x842745c4571195 0x8941954e8d83e6 0x3a461dc85e29d1f 0x16062b281b10b01)) (q (w 0xc15982a101cd 0x1b843ad4e93800e 0x18b613c825f0c5a 0x2461bb80910065) (w 0x1b864f1877d1045 0x37da3adc1bb04a9 0x6f412a477d8b7e 0xcd20dec0a9014a))) (q (q (w 0x9b4310423f847e 0x37de05d847e93c7 0x280a74ac2450669 0x24342614a03831a) (w 0x16ae29485aa921b 0x1b3274bc1a31ba9 0x191c326864905ca 0x7f40fb80a885cb)) (q (w 0x3a6e271814a9d33 0x3a7611a823b031d 0x18a6314862b0d6d 0xfbc2f383690a71) (w 0x1996332853087df 0x13c427783e50709 0x76472d438589ce 0x27b41f7838489df))))) (q (q (q (q (w 0x24e44c088f313ca 0xcac37886f50dee 0x46c00443858b7e 0x13c6154818e87df) (w 0x1dc4c546b7853e 0x1c1611487049cb7 0x204274fc1dd0425 0x139c29b481180e2)) (q (w 0x3a8e03d82129d43 0x2e8a752cd1b1af1 0x1f44de4ba3836a 0x3aa61c88a889d4f) (w 0x2dd64d0866116e9 0x1dd41668b2f0b4d 0x66461a4b2f8dca 0x237c0f8899c986b))) (q (q (w 0x17241c485b69d57 0x17241c685b69d5b 0x149420185509d5f 0x3ace0a889a09d63) (w 0x10f275ac2311a6d 0x6ba75bc62515d2 0x167c2614eb9836a 0x189c58c459f8d1e)) (q (w 0x2c4c50e4b198842 0x3a861f98ea09d77 0x104425a8af50681 0x294a25aca510816) (w 0x2d5c59f4a5387ea 0x2a0275ec5d50d42 0x23cc2f585370b7a 0x2a0637a86f71302)))) (q (q (q (w 0x152275fcb5709f9 0x13a46404ec1825a 0x3b1629084dc9d87 0x1532763c58d1b15) (w 0x53a764cb8b0952 0x12ac6df4ecb88b2 0x1a7a766c54d0a9e 0x3772767c6710c5e)) (q (w 0xa3c1644b9b9736 0xa3e44a86e50406 0xba414786ef1191 0x25f41da8340851f) (w 0x19e46474ed18bf6 0x23c629288f09da7 0x154276aca0111f5 0x1424286812d1402))) (q (q (w 0x15442868a009daf 0x18ec4e24ed98a9e 0x380e70187449db7 0x3b4276ec0c304e5) (w 0x90c2fd4ed188aa 0x3b860e885b69dbf 0x3b8e0f581f70b6d 0x16fc36f83850b49)) (q (w 0xcac37787750392 0x2eb21c2c2e9044a 0x1b7e2fd85fd0bae 0x1b7c4e9c40b13a5) (w 0x3b960e482c8975b 0x1cf40c282790b8a 0x1a3c34683a50896 0x1bc41b286e51272)))))))) (q (q (q (q (q (q (q (w 0xcac6468bed0dde 0x1a721d2c4e705d2 0x842773c289050a 0x2112774ca9503ca) (w 0x10442fe48458c8e 0x277c2d34eeb8b0a 0x276e1c089da93bf 0x347e0e48d1f0ae5)) (q (w 0x3b32776ca010a99 0x194443a4ecd82ea 0x7645c44eef8c96 0x12241f388369713) (w 0xc82778c5350a6e 0xc8616d82e103da 0x252c1704ef38d4a 0x3bd60f882dc9297))) (q (q (w 0x88c4dc4ef783f6 0x3bee2c785fc9df3 0x37a277ec0410299 0x376449f4eff84da) (w 0x17462e885b69bb3 0xd12724c1db1c91 0x237a1a2c6130c36 0x2eb2780c1fb03e6)) (q (w 0x7542e84f038492 0x3c1603e82168ba3 0x3bc429a84890f25 0x1f147038c508913) (w 0x21dc7028c509c0f 0x12262448e0709e6 0x26fc3c283e50f21 0x251e3528946937f)))) (q (q (q (w 0xb6a628c58b0aed 0x381e352813d0266 0x14e427383e71059 0x8d41094ef18a6a) (w 0x852784c1cd1e0f 0x9d2785c23b032e 0x46c0998bd11d9e 0x17340324bd1860e)) (q (w 0x1c06381e3029a 0x3b3c350827503e2 0x18bc57e42758d4a 0x2fce3178bf29e1b) (w 0x376a5cbcb97128d 0xc147194f0f8a56 0xa247274e338d4a 0x9d416d4e4f8602))) (q (q (w 0x6340f8899284eb 0x251c0f149938d4a 0x3bd2788c6a505b2 0x26e277ac6a5060a) (w 0x38c2789c22300d6 0x22e2718c6a5060a 0x1a9411283e51502 0x2a4a78bc7dd1e2b)) (q (w 0x3bd47284a93844a 0x1a9416d818f04da 0x3bd649587de9ca3 0x3c66549872b1bb9) (w 0x3c6e43984e7109d 0x3c763ca84e70f11 0x3bda78fc45f0501 0x23dc4c84ef78d4a))))) (q (q (q (q (w 0x1f243e7877b07ce 0x3c863e88d4511ef 0x23dc0f784e30299 0x149c091882b05ba) (w 0x1f5c18186a51e42 0x3f46ec8f0f02a2 0xefc29b4f2182fe 0x1bdc48488f314c2)) (q (w 0x1f543d78a470dde 0x21ca1dfc7cf0fc6 0x4a23e0c7c105ea 0x3344791c0a7008a) (w 0x1f042fd81f103fa 0x14dc171821907ba 0x1c9419488b9065a 0x323a792c6a50dde))) (q (q (w 0x1f6c3ef87d903aa 0xdfc1c086030cae 0x298426082f51342 0x1f8c3e587d50f5e) (w 0x4343528f251212 0xf8c29b46038f9e 0x1c5c22588f3092a 0x291c35489a10dee)) (q (w 0x1ebc08782f5158a 0x1b41df87e30faa 0x8645f843bf80de 0x22e419685370f82) (w 0xf8e37787250652 0x3774225c8f51171 0x240e98050892b 0xd0c24080210186)))) (q (q (q (w 0x2541e183c506fe 0x17ec0d583dd0136 0x3bdc0c4824911be 0xf8c4ac84950fba) (w 0x3bcc77b865d077e 0x1f4c29387d10c06 0x1f3c0c681510f92 0x1f5c3e985270f72)) (q (w 0x3e40828f2102ce 0x376478780f10212 0x8944dd409b984a 0x9a43ee87db07ca) (w 0x194c3ec87df15f2 0x1f2c3d782f50cae 0xbd45ba41ab8fc6 0x1f8c3f087af077f))) (q (q (w 0x26e04d894487c7 0xb72301c6f91321 0x9d618386a504ea 0x9d45e88e331785) (w 0x1f4447b84e30d42 0x1a94159817f060e 0x251404d8f0f02a2 0x102c28b42758fae)) (q (w 0x92431d86a98bf6 0x1a947188c130baa 0x1f7478a87ce8e2f 0x1c5e2938c250e2e) (w 0x1f4438b83051785 0x59c0a887d30566 0x116c35447178fae 0x1a9460985d51c62)))))) (q (q (q (q (q (w 0x1c5c4a246a98492 0x3c3c3e4809b04ea 0x9d6156809b9bb2 0x1f6a104c1910411) (w 0xf0c1c08717985a 0x1dec1f386030e1e 0x1f4469785270faa 0x5443f087d70f92)) (q (w 0x180e7878ddb04ea 0x1f3a3e0ce330d6d 0xf8c3eb46038c06 0x1f721f1c5270f72) (w 0x1adc1828f150d52 0x191c3ef46a98a4e 0x1f4435487d691ef 0x1f24787815107c6))) (q (q (w 0x59c04d8ddb04ea 0x1f7a04dc7cf0c06 0x248c69a42758c5e 0x278404c41938326) (w 0x1a9411283e38fba 0x20b408987b48c07 0x1ec432687c48d53 0xc545578f168f63)) (q (w 0xaec3ef818f0c5e 0xacc32b87d90ca6 0x32343f184a71bae 0x1f5429587d107ce) (w 0x1f343e482230a4e 0x225446187169247 0x248c3f089910dde 0x1dec0bf8d2f0446)))) (q (q (q (w 0x1f2429587d702a2 0xf8a491cddb0136 0xb9c35281ab1736 0xab43ea87af09d2) (w 0xf8e29587d10a4e 0x1b941668c2d122d 0xf8c3f083290dde 0x59c3d7875f05ce)) (q (w 0x1f5c3e687d51246 0x149c04d87c902a2 0xb7204dc7cf1bb6 0x1740a543e383a6) (w 0xc00281289247 0x1a9418183e29737 0x2f0e35288e887c7 0x2f460018005025d))) (q (q (w 0x248a5f8c05f028d 0x2d41a94923862a 0x3340a343538776 0x144c69044ff89fe) (w 0xd7a612c3150d4a 0x323e1cd84810006 0x34862fd8ef717dd 0x37662e783151aad)) (q (w 0x1ada718c0530149 0x70c54f4ef38606 0xd4e1a9814a953f 0x2c435786c30231) (w 0x1ed41c087be8163 0x1abe3528cc08233 0x2502361c26d0fbd 0x211442347bf855a))))) (q (q (q (q (w 0x2c342ae48459dde 0x2c3674486b6908f 0x15ec5138c0d0fb9 0x19bc3078c209983) (w 0x241ad84811982 0x5743d7811b023e 0x1c7437c8981065a 0xe040868a610e42)) (q (w 0x14ac3e885270faa 0x194c3ef86570fb2 0x2a4a610c4a70f96 0x237c3ee85bf1356) (w 0xb7477b81c703d6 0x33042bb49ab8d4a 0x11e438e81a91302 0x4346108a6101be))) (q (q (w 0xaec159818f1356 0x1f4429387d50702 0x1f2c32b87d90a56 0x26ae3e687e3128a) (w 0x162478c8b3f1aa1 0x19bc2de84e30fba 0x3b3c159818f1826 0x129c15d862f1aae)) (q (w 0x194c4a287d90fbe 0x1a943ed89ab0cae 0x26ae3e5852b0fa2 0x2fd632b865317e9) (w 0x1b524d5c7cb1356 0x644101855513be 0x287c0e38d7313bf 0x191c3ef897b04da)))) (q (q (q (w 0x1f3435282ad0fc2 0x149c3ea838101c2 0x130a610c52b0fa2 0x80c27186d50e36) (w 0x1f040c8810d0d42 0x9b450f81c705b6 0x1f8432387df12f6 0x1f6c1c08c21055a)) (q (w 0x149c3ea87cd0d4a 0x1b56070852b0fa2 0xab43e0cc2d0fc1 0x1f246ed89ab0daa) (w 0x26ae2e48aba8dab 0x26740f8899305b1 0x2eb24c9c6a50bf2 0x26744c987d915ea))) (q (q (w 0x25145138657094e 0x1f745fa87cb0432 0x1f2c111877b044a 0x264c30189449327) (w 0x35cc2b585f89327 0x25ec1368a1f03e2 0x191c32487df0fb2 0xab43f086a513c2)) (q (w 0x1f744c980e10d6e 0x8641128ddb0f9a 0x20d236ac7c90daa 0x6aa4c9c8330b7e) (w 0x1ebc0ae84e91cbe 0x1f544a282bb193a 0x14ac29387cd0fa2 0x6ae36a87c9125a))))))) (q (q (q (q (q (q (w 0x2dd40ae8ef30f5d 0xab43f18d450fc2 0x2aee6ed852705c6 0x1ada5d6ce690fc1) (w 0x6ac36a8abb060a 0xb45a041ab8f9a 0x17435280a51d32 0x1b560ae87b48d6f)) (q (w 0x2aee18c81f9028d 0x235a5a0cae90fbd 0x1a9430e861f0186 0x187476e861e9843) (w 0x266c2f64d518d4a 0x15542bd83e50b4e 0x2abc6a8866f0fba 0x180e31786030566))) (q (q (w 0x88c3ee84b50ef5 0x1f8c1478219044a 0x1f7c0e483810c06 0x194c25387db0fb2) (w 0x1f2c4a28bf50cae 0x1f5429587d1058a 0x278427844b58a4e 0x1a9411287dd0c07)) (q (w 0xa7c35286029d33 0x28c3078c788c07 0xdac01685710902 0x17444983411142) (w 0x1ebc5178c250d6e 0x1b340c782e305ce 0x1fcc0338d2d0552 0x3a6430187dd07ca)))) (q (q (q (w 0x1f64070828d0d4a 0x1f6c1c081c90c92 0x1f4429387d5185a 0x191c3ef829f0a56) (w 0x1a32301c4b50fc2 0x24dc3b485a70c52 0x270235bc6e70dca 0x1b6c6b9862b0aaa)) (q (w 0x87c35b82c904ba 0x72414686a50436 0x243408a86cd05d2 0x180c3f18d4505d2) (w 0x1f6c3ef81c90702 0x1f8461686470c92 0x1f5425a828d055a 0x376c29585270fa2))) (q (q (w 0x26e04d87c90356 0x1f5a0d5c1fb0b65 0x2a9a04dc7cf0136 0x2f040c7421b8b7e) (w 0x12d60df89ae843f 0x180e329864f0ff1 0x1f52315c5f30fb5 0x215235bc7d30a4e)) (q (w 0x120236dc85b0c9e 0x1fd2373c0db086e 0x25123fcc8510c9a 0x270604d885b8572) (w 0x81c696ce650fb9 0xa2c30f4e65925e 0x1f6a74cc6a504fe 0x364c3ed48c39186))))) (q (q (q (q (w 0x200432688769dbb 0x1f6c66087e29003 0x337666e877a9ddf 0x1f343f188b70fb9) (w 0x3c3e32788609de7 0x3c5641a82270f09 0x27026d8cdb10fc5 0x1f7204dc09b054a)) (q (w 0x1bac2fd49c187ca 0x3c5e5fa87ca8dd7 0x204a790c4e90f5d 0xb82792c7ed0c9a) (w 0x2112793ce210c22 0x9a46f44f298ab6 0x195442a4f2b8fa6 0x3cbe3b489e49e5b))) (q (q (w 0x2502798c2f91d29 0x251c0944f338a56 0x58c4114f3585b6 0x58c3cc4f378f52) (w 0x1ff432688709e73 0x9141258d9c90e3 0x5b479dc3350497 0x3cfe15389409e7b)) (q (w 0x55c3d74f418a56 0x3d043e74f438f32 0x1e7424988369e83 0x2f3c086862a9e8b) (w 0x2f3e0c7830f1ca2 0x1f340898c2d0c55 0x14d43928909179e 0x3cfc29387d509d2)))) (q (q (q (w 0xa9c15187e10926 0x1ebc3cc87d1053a 0x3d0c29782010136 0x18ae29782010136) (w 0x273a5e7c16d1d29 0x30945e785d5048e 0x124c40949cf8622 0x1e4c2498776984b)) (q (w 0x14d429b8f4507ce 0x1a7473a863e8eef 0x19242de83810fb2 0x34b43ee8c271986) (w 0x124c3ea8d2f0ef6 0x1f842938bcf139e 0xa9c1518f3f031e 0x18ac18886a5053a))) (q (q (w 0x14bc100809b0f32 0x92c3bd47938fa2 0x1e4c0a88161066a 0x26c31583110f32) (w 0x3d043e7852f0402 0x1e5c0b087788497 0x34bc76e415b82b6 0x63c3f08bcf185a)) (q (w 0x7c45ad462b877a 0x256431547799da6 0x2f3c3bd462b8e4a 0x18ac1f38793831e) (w 0x1e5e5e7818e8c57 0x14e429a83e71e3a 0x2d6e31589cf8972 0x2d6e5ad8f330fa1)))))) (q (q (q (q (q (w 0x1eb63d6849310ed 0x139c79e862b0eed 0x1eac2958f450f5a 0x14bc100809b16b6) (w 0x1f82315c2a7053a 0x1d7c2f987178e2e 0x1f4443bc7251212 0x1ee479985350f9a)) (q (w 0x1f325adc4b90a5e 0xe0438b487790ee 0x1c5e7a28d8715e6 0x22125e7cc250f35) (w 0x37742de83dd1742 0x21dc38b87770a6e 0x2f3c3d5852b1e8a 0x1eb429782010136))) (q (q (w 0x14bc3dc82010136 0x18ac38bcb5b0972 0x39f4415462b854e 0x1ade49f86b69057) (w 0x1e82315c2a70c56 0x21de29787ab0a4e 0x55c0b087930f5d 0x26c14e862b0f32)) (q (w 0x38120abc52f0402 0x18ae29c853509ce 0xf9c3c485270f0d 0x122c3cc47879056) (w 0x146c78d47938fa6 0x14d44df85291e3a 0xe7c1a6451b8a72 0x55e1518156869b)))) (q (q (q (w 0x1eb63bb84e70f59 0x48c16d8acb1a41 0x1e1c23184890a5a 0xa74352852f0a36) (w 0x122629c83dd054e 0x14d424487971b61 0x14bc100809b10ee 0x1226153829d02ae)) (q (w 0x20e228dc7ad0c55 0x14d46c284e7139e 0x33447168f228c57 0x3bdc0f881fd1736) (w 0xf745ac85fb031e 0x377429b888518fa 0x18ac79e8f451b0a 0x1a9424484b90a36))) (q (q (w 0x55c29782010136 0xa9c79982a7053a 0x18ae77f87d28913 0x388a3c3c2a70d6d) (w 0x2a2c3ed81c70aaa 0x191c3ef8c2d12f6 0x1a943c387d10fc2 0x122415387250eea)) (q (w 0xa8c1538f3302ae 0x584122877a82af 0xa741518799031e 0x26c0ab8151066a) (w 0x1f6a0abc52f0402 0x1ada244c7dd13ca 0xa9c6af8c030e2e 0x3d0a38bc157053a))))) (q (q (q (q (w 0x80404d87171806 0x22120abc1570a5e 0x14d429b8f4507ca 0x5843cc47178a5e) (w 0x55a3c3c77b02c3 0x195442541578546 0x122c3d247979076 0x92c0ab87ce8f5b)) (q (w 0x52c22e80d082af 0x270c3ed424b828a 0x20ee17c8e889057 0x11fa43bc015143d) (w 0x326c004445788ae 0x297c1aa8ad501c6 0xccc0a7488596d6 0x270e186805903fe))) (q (q (w 0x3c7442987a11de1 0x14228dc7770a36 0xeac2fd47778752 0x14523d0caeb1226) (w 0x1640a649cf875e 0x5b457b4b59861a 0x312c30a88a295ef 0x31ec3538a5f06aa)) (q (w 0x270c0258b589147 0x202c32488129387 0x2e8619f84b696b7 0x2196323864910c9) (w 0x136a43ac64f10e9 0x21d443344db8242 0x98417b486790ca 0x1c941f38d9085ef)))) (q (q (q (w 0x2f3e1aa848290eb 0x36aa612c64f10d1 0xc3c60e4c4b98f2 0x31e61aa88a8983b) (w 0x11141e383431569 0x1c54359842700de 0x15542ac8b510e6a 0x169c08b81150842)) (q (w 0x24243ba85f3097a 0xe0429a872512b2 0x1a9c33d87d51a8a 0xc8c0ab852f0ac6) (w 0x39a40e486010fa6 0xc8c0ab8c7b0fb6 0xa9c49f87e10f9a 0xa9c3f088f70fa2))) (q (q (w 0x156410e8186888b 0x1df44f688cd0442 0x191c61687db0b7e 0x24e415387e10c92) (w 0x1ca439387751302 0x1f741f285390e4a 0x1f443e687e3088a 0x2d4c1518c02830f)) (q (w 0xa8c57b818e843b 0x3d0c0b0877b053a 0x61e0788187088b 0x193c359c4330fbd) (w 0x124c15387e08e2b 0x161c4ce4187830e 0x24fe0c4824d119b 0x244c2fd83ab15d9)))))))))) (q (q (q (q (q (q (w 0x17bc4e14ab586aa 0x21ec22c80090aee 0x2b545b5829701c6 0x2ad44e2842b14be) (w 0x24fc14e8ae3031e 0xd5435e8cd70f5e 0x351429a89410e5e 0x31ec70b87db0faa)) (q (w 0x1f8424987e30f9a 0xc8c0ab8187054e 0x39a415387e111ee 0x1dea22cc2a70fc2) (w 0x5447a18161043a 0x18a20b0c0f108b2 0x8844f2868905da 0x1dd44c089390efa))) (q (q (w 0x14d439287290e4e 0x10cc442421d8b7e 0x8746a289410443 0x1f843f182690fb6) (w 0x1f7c73485630fba 0x11143f0849311fe 0x55c0c382a702c2 0x5863e680f10646)) (q (w 0x343a0c3c75f0595 0x23dc0b0832302ae 0x1f7a0b0c2a70fc2 0x1116323821d94b2) (w 0xc8c0ab82a70fc2 0xfcc4f6416182c2 0x584152879888b3 0x1f8468788f682c3)))) (q (q (q (w 0x218432a88408bdf 0x1ea424588428efb 0x218c32a88428f53 0x1ef432a87b69083) (w 0x1a9c30b8d1a8f6f 0x2a41bb80348f7b 0xc344b240358146 0x221629287d09087)) (q (w 0x3a42048c00f0121 0x149c71f496583fa 0x278e33e89e29387 0xf8a370c2010dc1) (w 0x19cc60e43e3823e 0x273629489cc956b 0x303a533c67d14cd 0x19ec7384b538cfa))) (q (q (w 0x174634085d0981f 0x2b2260ec52b18f1 0x19f45454ac98a0e 0x31e62268e189517) (w 0x3b1a56fc27115bd 0x1a0468c4c7d867a 0x335e2928ed69987 0x2b22638c67b18e1)) (q (w 0xdcc5e94ac98c6a 0x5760ae8ac497a7 0xf0a562c3151d79 0xcf420e4d1987ce) (w 0x2cdc00c8cee883b 0x34860f581e299df 0x1f5a6afc5bf10ad 0x12343cc4d8582c2))))) (q (q (q (q (w 0x37a43e9448d8fa6 0x364608987c69b0f 0x2e2a184caf70611 0x22da255c54d0956) (w 0x44c4c648b787d2 0xbf4726897a931b 0x9ac0044b8b853a 0x36c60d18e149b57)) (q (w 0x381611982391b39 0xc2266eccdd0fad 0x24c2184cf3b0546 0x38660c78931861a) (w 0x68c19a8a951ab1 0x6e47744d599c0a 0xa6a4cfc99d133e 0x68c10a8dc30f7a))) (q (q (w 0xbdc67147bd8482 0xbde33e826d0aba 0xf5a671cd850f91 0x3202105cdcd0416) (w 0x1b9448482cb160e 0x36162158a8e9903 0x36c2716c1710fad 0x89c45b4e3f8546)) (q (w 0x36c46168560916f 0x10cc33d84d89c9b 0x1f441f48ef29ca3 0x34bc3ed8d2d0ef6) (w 0x1f54276898c9cfb 0x26363e687db0f5e 0x29643e486a70cf6 0x1f8c3ee88f718f6)))) (q (q (q (w 0x185c51a829a9d23 0xa8c1998db1152a 0x23dc74886a70346 0x286274acbad1282) (w 0x28662048dbf13fa 0x228a4c6c98d0fb9 0xd541108577052e 0x1f8c4c687c89147)) (q (w 0xb540f6831e9d7b 0x1a9c70283350422 0x2eb474a8e910346 0x1f240b08e2d05ab) (w 0x381673e87dc863f 0x166c450833b15d5 0x88663d82211146 0x3812451cb6f0681))) (q (q (w 0x31ec3e482a30442 0x23dc1848941175a 0x88616a8445063e 0x8845d682a31c99) (w 0xccc54a8a3485ab 0x185c52c829b1ab2 0xa8c6d882d50ab6 0x250411081a30d4e)) (q (w 0x2842110c7e1175a 0x210c6ce42d586aa 0xc7e5ca83408613 0xdfc1c082d50fa1) (w 0xbbc3af84ed121a 0x1f8c3ed87d50392 0x338c16ac7cd0f5e 0x38b4222cc7b0f92)))))) (q (q (w 0x111247bc7c902c2 0x385c47b83091c2e 0x31ec5d68a59127e 0xc26110894112a2) (w 0xd0421584570c45 0xa4c6c485fd119e 0x33ac2eb8e09052e 0x29642ae899f0546)) (w 0x9044a0886718f6 0x222c2210612 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(19,65289410570967669760229511),(23,954875282531164297),(26,435805674616520401644369838214),(49,343044507442768502263795587876567878074506),(65,113261375783055),(66,117659959230615),(72,114910240563337),(76,139104932995244),(77,123160269013145),(88,3062420740409147867142),(90,8117414157133615882380),(100,64383048328715367900954771),(117,1058466322915647686),(118,1139516821147566234),(140,8634004053787322966044),(147,102265051635847),(149,119859250954395),(150,123709286916303),(171,1004403328727646255),(173,702645114417979425),(174,563003285641371677),(176,106115153797167),(195,11585257889863274291250),(201,255041945181199821217651351566),(213,9224430507024706805930),(222,4868293345967603203088656224075916),(226,70427603630808318149271692),(243,1053944579064422543),(260,1360178899841269774),(261,4787230567801684267853193982386351),(269,37783212016547851070570576),(270,14899699826),(271,9335110968169301704872),(272,9298276037813496979639),(276,1842034374364004401),(287,869298093920878737),(293,465519862336850895076083253388),(299,1080969475564880016),(300,874060931337305936670510252112),(308,16309379303),(314,139104933027954),(315,134704335896755),(320,116560246309013),(321,1080981022584717456),(327,37781330205429361757511722),(355,109411771653769707727052827),(362,41875570507365092202699543272068710447),(370,36573953939340721308172335),(379,5111781311830584149200305441398958),(388,9298276027915946090670),(389,119853948723275),(397,1135012671898730652),(398,41709275021118209269789085709320650886),(399,76171219020334487509303500),(400,623997344747949569275357003930),(407,139104932995265),(408,1139516821147631786),(411,297140974715045576724384677928),(412,220457719136328),(418,9187573052623585460403),(419,827042477460455760500823244872),(422,4746623651983399795855580090941575),(425,39216688545572550453213186462837874828),(439,1094502817254269129),(440,896308694488260742),(450,309519165923789298674753200160),(462,5050889511737605904588567054254287),(466,170161124192878028174679940175939580059680),(479,37783396411922745173213213),(480,12322906976431257542726),(497,1004405532851937419),(503,842259452384067718),(525,1080987069898670224),(526,1008923428546789520),(530,544755279439118145865691332752),(543,41543283761114278759935602358188392587),(546,9298276032315938840759),(549,1589832795231215648),(556,111225787599529899735777297),(580,14020606488581077958716),(582,117657945710681),(586,34155733486838174628306976),(597,8892344075504718184601),(602,128105185681579),(607,5111724360241326109880550195560603),(621,67103500542408132071235723),(624,9224358440635784052890),(631,9224214307853374431371),(632,100617394946201),(638,139103053766856),(639,66196547657538609962229900),(640,9335174031209609765079),(652,1135030266232520860),(653,7140032177226632345236223594078240),(683,1491031),(703,13577348635934797078569),(704,1621361843598065703),(713,1121530462063894697),(719,7708172341677700124820318760296474),(725,1058466322915647630),(726,9261287961978067312778),(727,138004951490731),(732,9335174031210683580598),(737,14020088509751536353357),(738,33853944816845430664527916),(744,1058458625931436205),(749,1135041812513841332),(751,1080994218401956011),(759,16980574430),(761,12765628834750780792858),(769,15436529779),(771,940939013525403965817992208413),(788,37783396502000237560561704),(789,117660295028915),(790,36272091640008663909163026),(796,8966135550450710519986),(799,75567014414489848808702132),(801,14899962043),(813,14462787848422581518390),(818,7708187196958688130282974519984208),(840,1130522268155568263),(852,8043708243427744768027),(853,69521425946094037854437510),(854,216055242899462),(855,71032730835103358228185226),(856,14757935753601934344246),(857,120410953375858),(858,1472716112021020682),(859,16644825178),(860,3023169),(861,62262631504483561375055886),(862,3547451),(863,37782916774058281973399612),(864,3449113),(865,102816619585650),(866,1044962122311327951),(867,8228094636420488282251),(868,2957607),(870,2312459644814704246859858115428399),(871,17531343052985563827470346),(872,3350827),(873,1445681871819456550),(874,7600761173241754034209),(876,34155991687194967395319822),(877,133056343834720),(879,9187564032779745624237),(880,1080969473349263407),(881,3547447),(882,3383611),(883,8966090515553142907027),(885,126039408962314107372666940),(886,136355079839911),(892,3547457),(893,999917878962176135),(894,1085491220020134095),(895,3219811),(896,222656742391880),(898,1472739204919623729),(899,9335178535359059861691),(900,3023183),(902,67103057766500568564629638),(904,34457559077345613054541842),(906,120410953375847),(907,871584749913088801011032358944),(908,1085497268139204788),(909,3416411),(911,3514715),(913,68010231737543660301041803),(917,3023201),(918,8191340772507713495179),(920,8302003222551797006486),(921,8302034751047790600395),(924,76473561182725831608721580),(925,36271648864107700828045351),(926,36272091640008665385730100),(927,2974017),(928,32644945066125572801159182),(929,32342381650910976496230442),(932,4612208486017445355549),(933,1013423729169260689),(936,1139544862318485724),(937,8892375597952793968813),(938,9335151509361906786461),(940,121510599155912),(941,1080969475564880044),(942,103915929821352),(943,85768014356507),(944,2842959),(945,11585118278274758623261),(946,102266595106962),(947,1418702609883955260),(949,1878069771338743868),(950,34156139369260888311283782),(954,3383659),(955,66800715464475091397607563),(956,1094503917571096749),(958,128658297241706),(963,83572548182049),(965,8265069165717538734161),(969,117657945514073),(971,126458468679770),(976,596757829619378413292138127536),(980,8855401009271242760281),(981,1117015867252736089),(982,8486186877131357364311),(984,136351656935452),(985,7084252354570109820987),(987,126458199769116),(988,1135030266030686301),(990,601711705396722262294993952903),(991,14362796185),(992,2031851),(993,8929061886975671803965),(1010,12322934001327489499206),(1013,1080959577744744497),(1016,827014676003959742973000204302),(1017,24181431311148993462222862),(1019,136354475720800),(1020,136354073067610),(1023,16644882614),(1024,138555109589116),(1032,842269899086766219),(1043,136352328237120),(1045,131957099831405),(1053,8966176071850697089197),(1054,1008923974476701785),(1055,15436791990),(1056,131956832125040),(1057,1085473624679514269),(1058,16644980950),(1059,8634098644228005576842),(1069,12953501849),(1070,7932924208295196156042),(1074,16242229369),(1075,16644980966),(1080,136355549462640),(1082,13023838208638473871374),(1083,8965959893569615552647),(1084,1094495120471548102),(1085,14832836817),(1086,999912930287362190),(1087,16644882646),(1088,819738705199718534),(1089,126456052433063),(1090,15101321294),(1091,783720353071489158),(1092,8670969627573977489550),(1093,238048629882912),(1094,136349643186265),(1095,1094503917638443206),(1096,1139547611231699122),(1097,119311441690777),(1098,3383599),(1099,83022926962826),(1100,95665095450673),(1101,1884342),(1102,131951059804241),(1103,1094475326778589318),(1104,1117024664621293736),(1105,69823657410009293121011916),(1106,972895730972352647),(1107,119311240405195),(1108,8191331766408306016398),(1109,34156139369243293977493518),(1110,116562259992721),(1111,71334740879533037279838348),(1112,954876934080757899),(1113,1058448728514674830),(1114,1126003273486254123),(1115,309519165923708230582120095758),(1116,1441214007527989280),(1117,8191322754810400415879),(1118,15436791929),(1119,16644751542),(1120,11142315338119512449038),(1121,11142887365099632590862),(1122,1094477525801844870),(1123,1441187618846146589),(1124,1441220604597854256),(1125,138555110105300),(1126,76171219020334484220641449),(1127,999917328803635350),(1128,72846340956976084891861126),(1129,1085497268139057325),(1130,9224435015571264102539),(1131,102266796662930),(1132,1139548161054187691),(1133,19647258443765338347929626),(1134,1139543212648366288),(1135,1121528814205984944),(1136,1040449725315334286),(1137,9224385467178196115610),(1138,1044962122311065775),(1139,9187564043226314105007),(1140,9335178538109382574258),(1141,851266649557827642),(1142,37782916796570231252451357),(1143,1715924790516776992),(1144,1085491219751624864),(1145,3514721),(1146,2892097),(1148,29319845686888028321480733),(1149,8892344075504450085024),(1150,3514703),(1151,2031731),(1152,3121473),(1153,120407060603014),(1154,842259452384133254),(1155,102814874558598),(1156,3383643),(1157,2892123),(1158,27808651491857247890653210),(1159,3121499),(1160,1585390220311396384),(1161,1040449725382910154),(1162,139103322218696),(1163,128646820257835),(1164,9298240007366338158752),(1165,9335178522163108225184),(1166,1040432131049119914),(1167,1589806406616612896),(1168,1121524415823773900),(1169,76472675437228434505547921),(1170,126455515504774),(1171,136353267761230),(1172,117660630564928),(1173,1884275),(1174,1753270),(1175,3547439),(1176,869290946961080477),(1177,1139516820342284448),(1178,1040432131183337622),(1179,3481963),(1180,3416445),(1181,106114953126063),(1182,106114953085081),(1183,9298244509318174482601),(1184,2031830),(1185,2031671),(1186,2031798),(1187,1004406083547447435),(1188,1589797059895279630),(1189,75564763609934842066780294),(1190,8191340775807120490643),(1191,1062978718233223343),(1193,1135041811909869748),(1194,16980361435),(1195,16779059407),(1196,3383631),(1197,2892111),(1198,8191322757010028044430),(1199,1139547611231748312),(1200,1504315530608689166),(1201,1085494517078286505),(1202,138554573168781),(1203,1085489020191482032),(1204,9224362949183415115915),(1205,1044962120432017583),(1206,1040432130981970062),(1207,1134992872366907451),(1208,8486340029205837258813),(1209,8191327264458348347539),(1210,999917329071677587),(1211,9150670557827942449320),(1212,16242229462),(1213,1094478076094898346),(1214,132505715417264),(1215,594278926894212714844285698190),(1216,3481969),(1217,76170628670473784838586524),(1218,1126029113016426669),(1219,1135039063399211180),(1220,1080987070167130256),(1221,8523395675534191083655),(1222,72544183234991230370684975),(1223,136351657074840),(1224,1441187618040840209),(1225,8855491110951476633678),(1226,1094498968963571890),(1227,1135037413930401963),(1228,6494024117452704669832),(1229,3023211),(1230,9298244509318241452204),(1232,4612208486566060326944),(1233,932325396946477190),(1234,113809252556943),(1235,3121515),(1236,7969930299079226892424),(1237,1085496716571312273),(1238,137451504312474),(1239,98967926169768),(1240,226503757889568),(1241,2398346977998832664602),(1242,12081045676),(1243,75566497644411818020651146),(1244,19647258394225192691040270),(1245,37783101309053563100954672),(1246,8633913992245169733770),(1247,1080977169931051089),(1248,131947905556559),(1249,1094495120471548039),(1250,132505379938511),(1251,67103352950441140731068550),(1252,968388282986668167),(1253,1126029114626760843),(1254,1058466322848465038),(1255,9298167940976811344081),(1256,1126029114626662539),(1257,132505379938449),(1258,1139548160517701813),(1259,103915594293390),(1260,96218677321870),(1261,109411771653779054783848495),(1262,32644945066126123295170586),(1263,68612701957576669935296554),(1264,139105000104109),(1265,1099011913835569335),(1266,14020088508102268911676),(1267,8892326053408620945569),(1268,1013428127551529110),(1269,1094495120404332698),(1270,13577366650333239574576),(1271,1040449725315760270),(1272,968390482010407111),(1273,1013431426891849943),(1274,8191349782456284315798),(1275,8191349782456284356758),(1276,1085485721589465289),(1277,9150670557827942711496),(1278,123709622509772),(1279,968389382498336903),(1280,136904298930380),(1281,136352328163480),(1282,7084387452663326171179),(1283,121510196502728),(1284,623997044361407791259610415304),(1285,123709890977992),(1286,864791196027125912),(1287,9187577558973267247304),(1289,8486326530506415587462),(1290,106115020226720),(1291,136355885326525),(1292,68010268676080447706546321),(1293,74960522106096258303393944),(1294,132506252378321),(1295,1094477526070509718),(1296,1013431976446238880),(1297,9224466514380846350490),(1298,1630427866926506026),(1299,16175145142),(1300,29319845722916825407553568),(1301,8966117539351138853014),(1302,1126033512673812693),(1303,9335146994218279608473),(1304,136905573990569),(1305,968374535333232778),(1306,118209782145162),(1307,9224371956382669840538),(1308,1094498968359362743),(1309,8302034753246612430993),(1310,127007620407462),(1311,9187491980683735875734),(1312,1139544860909068461),(1313,619040749994482874311962640588),(1314,130304812941480),(1315,1441220604597633053),(1316,72543851211628798608523421),(1317,1135037413930541228),(1318,34155733486843123370377230),(1319,13356005721448725102666),(1320,1121528813870252208),(1321,1013429227197423769),(1322,9298244509318241820880),(1323,1130532713315066002),(1324,16309272763),(1325,1139544862452711644),(1326,515043509127709532471063355532),(1327,1040449725517127830),(1328,12765709902292852490266),(1329,67103057766500568564818064),(1330,999913480378343563),(1331,1099011914909311159),(1332,1085497818096238760),(1333,16711688364),(1334,61057026490673648194666635),(1335,8966176068551893532811),(1336,70428415494743934782554318),(1337,1085494518957400233),(1338,75566534713553545852207242),(1339,569517707998579937309006938246),(1340,309517654212968340240143351840),(1341,37782916796576828725092377),(1342,9187577559523492823249),(1343,1589839395724034140),(1344,6511279955996864819152294406127648),(1345,136355750830259),(1346,1058459725509836934),(1347,1589839392300859421),(1348,999913480378728583),(1349,9298276039463032807607),(1350,34156139369260889183813712),(1351,69521425955105635693084872),(1352,69521425946094587946287304),(1353,111225344855148633803726895),(1354,96768768655499),(1355,75264635363109005894017224),(1356,1121520017039089872),(1357,1139544861982597307),(1358,136901480054956),(1359,15503999145),(1360,136904701657257),(1361,1121523315976364201),(1362,9224493566767821938869),(1363,37783212016548400826384464),(1364,8560329705974331457736),(1365,1040455772629418119),(1366,1126029114627170474),(1367,1121530463808970968),(1368,1139547611231781084),(1369,1855536378965262368),(1370,1139544861915488429),(1371,75566534695549045162262733),(1372,76171551124784806201295058),(1373,41875144472763757057525538908229812372),(1374,75264118786712700272099528),(1375,1121528814004240556),(1376,619040750105163338754219950284),(1377,9187568539678377894089),(1378,9335178533706839466141),(1379,75566571647587286204924108),(1380,76473524289237686672859340),(1381,1085473625149415592),(1382,914332989407846546),(1383,1035943925054292115),(1384,851278747542053002),(1385,98416425255046),(1386,1040450275608510671),(1387,1121528814205984976),(1388,12322934001327489499150),(1389,981878737481195666),(1390,619035913036677177452705054866),(1391,9003105611335123452051),(1392,34156139261156903793066016),(1393,132504104632497),(1394,8892344075503443116185),(1395,76473708761179823231574216),(1396,1126033512673747122),(1397,70730683825120790760251596),(1398,70730351783723615630491846),(1399,9298244509318241714380),(1400,76473782561672416254984396),(1401,4612172457219889520669),(1402,9187573055923462799573),(1403,106114483200145),(1404,5050916748228279694518374927663136),(1405,119861331779735),(1406,75566866831521262576779476),(1407,623997346814237124704293257394),(1408,4206317070394803175430),(1409,1013431975707648145),(1410,1053937981860438159),(1411,1126034063569346611),(1412,5030639290387257434695406313472150),(1413,76171514199766513923891408),(1414,8966176069101918019737),(1415,9187573047126564462797),(1416,8523395679382683172999),(1417,9187573055923462873301),(1418,106113609998385),(1419,2974031),(1420,74054491540395679445123098),(1421,309519165923766794971811274812),(1422,1085473625619144864),(1423,38884584380628900962655029809555005640),(1424,9335178535359059812509),(1425,76171551088751611135893706),(1426,76171182131347190535807180),(1427,792729753094414482),(1428,13577366650333239771216),(1429,4612203982417885093917),(1430,626473226929687874697927688392),(1431,68626466434509071299208516284623314986),(1432,75264524642109967228846280),(1433,4169432579004432777248),(1434,544757697290793403921059741836),(1435,999917328870269063),(1436,129204227498030),(1437,12765628834750780817487),(1438,1932097572630626384),(1439,139103053611165),(1440,1126024165952209010),(1441,132503232192657),(1442,1441205211435073561),(1443,1878069771875745884),(1444,14020088509751939129436),(1445,856721610538433526495443501127),(1446,68625898512183373512982781257176440906),(1447,73148203422957272563351750),(1448,1085494518957662409),(1449,1121529911972421813),(1450,1121523315976626377),(1451,132506990485680),(1452,66498041301226114029617291),(1453,136354878406714),(1454,1139544311555875029),(1455,8191327264457341984921),(1456,1139544311555645621),(1457,40213812376413816909377341111314006216),(1458,1139514621117661341),(1459,8191322758108935299207),(1460,62871706699349633019265160),(1461,8523395679382683443335),(1462,36271648864101102147436584),(1464,37783211944482009621430304),(1465,1445708812874612768),(1466,37783396411922745173442592),(1467,14020088512500382638172),(1468,76171551124784806201368786),(1469,8966104026352293486731),(1470,127008761258150),(1471,1099011912359174291),(1472,76473524203656097062863002),(1473,73450951463264434129682638),(1474,8523395679932774531207),(1475,76473450421187801912041673),(1476,9224218816400803995787),(1477,76473524077542662844252320),(1478,127008761110697),(1479,1085491220020125856),(1480,8929224050653896777929),(1481,73148535482366097423524041),(1482,9298244509318174744777),(1483,76472786180754268071723147),(1484,121510733349021),(1485,119857237680263),(1486,11621863147636018077725),(1487,8191327264457543041159),(1488,9150593986187239162008),(1489,70126220951324129169359015),(1490,9335178535360469369037),(1491,8929061901822569136274),(1492,9187519002281500024982),(1493,9224457533572756660429),(1494,2031846),(1495,136903762043084),(1496,1121523315976560841),(1497,8523395679932774801543),(1498,8560329705974532849870),(1499,9298280542513307295960),(1500,76171514204273961841959128),(1501,9298280542513911234761),(1502,8892389116998885998797),(1503,12685050033),(1504,1139539913106604205),(1505,9335174031209878143154),(1506,1085491219280551951),(1507,1441220604597854240),(1508,8966117539901095518355),(1509,11806479192865622065184),(1510,574474002033427431583712354478),(1511,8523395679932774998166),(1512,119859250946183),(1513,1135044011537080521),(1514,127006881423459),(1515,842273746773524627),(1516,15772475506),(1517,1139539913106366621),(1518,1139547611097555113),(1519,1139547611365474472),(1520,7084346957107501006992),(1521,1121520016703463627),(1522,1139543210836074669),(1523,113811198722191),(1524,139100905865373),(1525,15772401851),(1526,309514329630174497402702397472),(1527,842273747646120104),(1528,66498483964537087903039633),(1529,9335174031209408135340),(1530,1925175),(1531,309519165923820841466545766479),(1532,8892393620597372199057),(1533,5050916748228279694518374927654944),(1534,9335178535360200933549),(1535,34155991763780352531103776),(1536,9224439512026951860429),(1537,106115557032093),(1538,2974049),(1539,53199119357155448965939336),(1540,75566055066686281376923802),(1541,9224466514930870706330),(1542,111225787599529900205940815),(1543,16309248215),(1544,5132066197314388150353245138157755),(1545,9335178535360469106861),(1546,76473745663681218024734920),(1547,9187573052624927908041),(1548,9335174029561080512725),(1549,1139547611365736648),(1550,8523373161384681005198),(1551,1085496716772614289),(1552,9003105606939492958390),(1553,9224218816399394660499),(1554,138553901154419),(1555,34156139337730741036646417),(1556,4464548965583463874585),(1557,8191291231262544846987),(1558,1925241),(1559,8523364151436311453843),(1560,139101174472872),(1561,8265136760399987286172),(1562,1121523315976298665),(1563,8966117537701804040339),(1564,9224493566767822184658),(1565,9224493566767822201045),(1566,9298244509318241714379),(1567,9187564043225576104141),(1568,8670969628123868012742),(1569,76171514199766512648708300),(1570,1139543212648243404),(1571,194068164771872),(1572,9335178535359059763357),(1573,76473782561672416254722225),(1574,1661881594719895584),(1575,67704015349025832409096224),(1576,1121523314097201318),(1577,9187564043226314367183),(1578,1044962121035997319),(1579,1089990971155439762),(1580,1040450275608486035),(1581,1040449725315375251),(1582,9150666051479267909830),(1583,1139543212782157992),(1584,75566829690313690879967366),(1585,8966104026902922125513),(1586,16980361403),(1587,9335178538107838890165),(1588,134705007132872),(1589,1085497268139327657),(1590,76473782584192613549408465),(1591,8892375600151817486536),(1592,1094495120403939478),(1593,819746951604134034),(1594,1121528813870399686),(1595,1121520016837714127),(1596,72543851211627149206864016),(1597,16309379294),(1598,1121528813467541680),(1599,106114953126033),(1600,68626466488985379665682959290887020570),(1601,128104850071694),(1602,116009685147786),(1603,8191327264457945694343),(1604,1013428126947156118),(1605,9224430485583491883162),(1606,309514329630138468605683433504),(1607,38219726978965011892785803203463151766),(1608,4746633558526102428419796874936458),(1609,14020088505352482938909),(1610,968387729405624455),(1611,1094477525802123432),(1612,309519165923712737481087778833),(1613,8080651300866537078923),(1614,103916399558813),(1615,1441220604597805088),(1616,123709890822301),(1617,8302034751047790559389),(1618,1441187618846318624),(1619,1126033512673779925),(1620,792729752825897095),(1621,9224430486133851676826),(1622,1094503917571219669),(1623,72846377854976078946623630),(1624,1085463729074946190),(1625,8191286724913870004363),(1626,981904030141407378),(1627,9224371956933029609619),(1628,9187564045425740357849),(1629,1044962122311000233),(1630,579423041812259353445935464586),(1631,29319845736440270149992480),(1632,111229772407008091563630671),(1633,76171182131347188388020378),(1634,8302034753246746378385),(1635,1094478076094660755),(1636,1139548159443607725),(1637,128106460790951),(1638,1121529913046163637),(1639,1040428282691272873),(1640,1126003273486385299),(1641,1982567),(1642,544755278406032920444406988938),(1643,9187491980133442781341),(1644,10403111055),(1645,8633913987295756763182),(1646,123155772473377),(1647,1126024165750882418),(1648,1094498968963530930),(1649,123158255820974),(1650,96768164479022),(1651,113809252540462),(1652,8191327264457341853834),(1654,9298023808193931911324),(1655,599230082440861437500792627335),(1656,15772401883),(1657,75566829861463123251609746),(1658,601708380518645410685210747014),(1659,1121528814205788361),(1660,73450582456316567458594962),(1661,1085495065357689003),(1662,70730351783723065471516810),(1663,968391031765778567),(1664,623997346519053195675186856106),(1665,1040450824424702118),(1666,1040455773166624934),(1667,9224358438986180673678),(1668,1040449725651321031),(1669,69823804979453883109982342),(1670,599232499111764944048062873734),(1671,16980533470),(1672,16980467934),(1673,626473226745148367570164220060),(1674,1049460773398061206),(1675,175934745837600),(1676,12322861933837510909966),(1677,127008760782983),(1678,1121528813870399654),(1679,747785909949320968928634470447),(1680,1053939631262097546),(1681,1053963823470960778),(1682,1035947225669755014),(1683,9335174031210079281335),(1684,1121528814205796553),(1685,911186135677808726171221499951),(1686,131951059410991),(1687,113259361722383),(1688,126456723587136),(1689,105560699969583),(1690,12322888959833724805134),(1691,13577312602188029493265),(1692,131956831862896),(1693,1884247),(1694,1884374),(1695,1753191),(1696,1914091971288039472),(1697,138544975421531),(1698,138553095626845),(1699,12987070831177165439005),(1700,132505715417257),(1701,1884215),(1702,9224457533572756381866),(1703,119861130215514),(1704,73753441132048326315131060),(1705,105563586043937),(1706,9298280541963685331113),(1707,1139547611231781052),(1708,70730683712514855479402656),(1709,1562793056464879630),(1710,279806791223253364956681854990),(1711,8634085101539662078048),(1712,56826413423925238221193362),(1713,9224218816400871252138),(1714,9224218816400871252141),(1715,75564800543958136387920040),(1716,842272098110234792),(1717,1661872248267030542),(1718,995415378779332754),(1719,79172421165135),(1720,824256600088977543),(1721,9298285049412207788210),(1722,1126002723126616218),(1723,136352328212647),(1724,8523413693231168536710),(1725,1094503917571063974),(1726,1094503917638443174),(1727,137451504312490),(1728,11745444009),(1729,6862977020473640075402),(1730,601708380518649919236868784328),(1731,1982678),(1733,1085495068646342832),(1734,100617462005910),(1735,39881627076877574323610770959315894412),(1736,9297861642867312123931),(1737,12322906976431257542670),(1738,968374537145409671),(1739,12986944725439192760337),(1740,71032730812578761746538634),(1741,136902151078056),(1743,12953510060),(1744,623989790068521253647527706780),(1745,123158188392481),(1746,1126002722925281450),(1747,1135028616763613340),(1748,73146875099735434166681735),(1749,842273747645841542),(1750,995413179554291858),(1751,14967038048),(1752,74962256293718160435437736),(1753,67103352950441142543122578),(1754,788210208870621318),(1755,96217066512527),(1756,1130531065322496166),(1757,1139547610761887858),(1758,1491059),(1759,123709286916241),(1760,1067481219825541326),(1761,96768768532615),(1762,130304208887976),(1763,1085466478122492072),(1764,132503232192687),(1765,9335178530960275210428),(1766,1062978720112394410),(1767,68010268698602847581364384),(1768,9224457533572756398253),(1769,75566534695549045161828491),(1770,130303873360038),(1771,16711360566),(1772,9335174031210683146397),(1773,1753241),(1774,12987016787981905813536),(1775,1982646),(1776,128655344132265),(1777,65289410570967669760229521),(1778,9187460452737296728210),(1779,1753209),(1780,1982551),(1781,226503757791264),(1782,136905372598441),(1783,16108036313),(1784,8892344075504718643412),(1785,1491047),(1786,1126034062429536370),(1787,8191327264458147258515),(1788,1094503917571219657),(1789,8302034750498034778272),(1790,12987016787981637378080),(1791,1085496714558021774),(1792,4612208486566060097565),(1793,1634859997224173600),(1794,76171182126832593577050159),(1795,8228243255208392794269),(1796,8744810635517526139046),(1797,37782916841612276182507549),(1798,981899631557959818),(1799,309519165923789313519502458912),(1800,13356005721448725102634),(1801,792729752087707787),(1802,9150666051479267508390),(1803,16309272795),(1804,7121253956603356643485),(1805,14966972506),(1806,824254950284607626),(1807,932341339932188806),(1808,76171551088751611135492266),(1809,13355924648408021327914),(1810,16779059419),(1811,981870491076845706),(1812,7600851288121161212048),(1813,1058442681200779430),(1815,9224385467731911721114),(1816,62870046285209169762017416),(1817,9335119977016817238189),(1818,1013431426757615773),(1819,67103537435899578898014406),(1820,5111783788315420822729688700616904),(1821,4969792058857104899106426718453906),(1822,9224466535820987424915),(1823,74962256293718161106591919),(1824,8191345281055143190685),(1825,932356183070392406),(1826,1126034061355532402),(1827,75564763632450092364177562),(1828,8670811983992216232071),(1829,846779546565165170),(1831,139104060137653),(1832,8966117539901095993546),(1833,1126002723126591549),(1834,1044962121572728967),(1835,8634121186418619629703),(1836,136903762042976),(1837,8523395675534191108231),(1838,851276548451647627),(1839,139100906021032),(1840,118209782145048),(1841,76171551088751611135533226),(1842,15975961310911032246286),(1843,2031719),(1844,1884281),(1845,1753203),(1846,15101321331),(1847,128656685621323),(1848,16779010263),(1849,16778977487),(1850,16309346410),(1851,15503081578),(1852,16711606444),(1853,1094495120404078731),(1855,1094495120404390089),(1856,75264524642109965081100456),(1857,8265123242997524987979),(1858,126458467663927),(1859,842272098244485291),(1860,8966176069101918019757),(1861,138555110105305),(1862,851276548451680422),(1863,11806425149670160719904),(1865,136901345599627),(1867,1067480117562171565),(1868,1094498969231794357),(1869,6936696433977169379421),(1870,98967926202513),(1871,1058442681200525451),(1872,106390084321065885076029457),(1873,932341891634380939),(1874,8523413693231168536719),(1875,70729798237268071574225031),(1876,8670969634171249090695),(1877,623997044324487282614945054891),(1878,9224457533571481575594),(1879,9224457533572286881962),(1880,1013428677307007121),(1881,5940414605465745891388),(1882,13577312602188029632529),(1883,75566829861467523177136274),(1884,1035927981732978822),(1885,9187573055923462873297),(1886,76171182126839190647062684),(1887,9335137998564434337968),(1888,8302034753247350784207),(1889,12765583798204147130397),(1890,9224385467731911786650),(1892,9187564039927511089312),(1893,66498926925102680015872140),(1894,1013431976714248337),(1895,1139547611231649980),(1896,1085489020795486384),(1897,1094503917571096746),(1898,75264524615086169770238112),(1900,9187491980683265704093),(1901,9335174032310597722319),(1903,1085497266528444561),(1904,9224435015573008933037),(1905,1126029113016328365),(1906,11585037196439035723823),(1907,139105000063157),(1908,8633913992795529773222),(1909,1085494517279621265),(1910,9187491980684071370912),(1911,111230473617529451810922575),(1913,623994322211679260863409545230),(1914,1982694),(1916,19647258389718843613388814),(1917,1121528812326486185),(1918,66497856824778177679360139),(1920,1121528813870096557),(1921,1121528812594897041),(1922,932341341542989959),(1923,788225053955334286),(1924,842269349196734606),(1925,824254950418817166),(1926,626473226929701381098629152980),(1927,128658296430698),(1928,70730388542092227409985708),(1929,23878683284360327426474001),(1930,8855364976073895190575),(1931,1925302),(1932,279807093454708262015361998880),(1935,134702188167317),(1936,85768417288283),(1938,136351925583930),(1939,41875753076289833262949436743484784794),(1940,1117021915708154070),(1941,15772475606),(1942,126458870366295),(1943,15200680128819680215100),(1944,869297544030847121),(1946,619037425300760848709645992082),(1947,8855301930079440609313),(1948,83569393803297),(1953,85772108308513),(1954,9150512885652569923662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc6828d1b0101 0x10dc61744578d4e 0x115c3de80090102 0x7b42fd8335012a) (w 0xa8c14e818f1b8a 0x68c1088215152a 0x8841848241088a 0x2ad40c742219282)) (q (w 0x1ebc0a9877a8613 0x3c2c0c741538f32 0x115e24687e0888b 0x13a46ee890b0be5) (w 0x1d7c3ea448d8226 0x1ef61518b8a8b5f 0x2a52110c5ef0441 0x1c474f45ef832e))) (q (q (w 0x254614f818e91ef 0xd24a6c0e31299 0x1f3a4cfc21303de 0x34cc1014a119e72) (w 0x200c0b1879a96df 0x24964928a1e8f37 0x9ae13580e31425 0x37341eb81f7130d)) (q (w 0x7741ca807b0426 0x30be4798dfc9717 0x33ae1c8867f196d 0x34ce14d80c3174d) (w 0xf026c4c4e713c9 0x27640c74d9d87ca 0xb841808305008a 0x9b433b81d912f6)))) (q (q (q (w 0x38b61368eb693b3 0x17b2369c6d30655 0xe541eb4c4d989a 0x112c29c4e4d80e6) (w 0x39f635c88b88897 0x3a4611286630bda 0x2cfc4918b650291 0x2d96063802b005a)) (q (w 0x137274ac42b0c41 0xfbc6a94e9f8a0a 0x3b5e01680a49d8f 0x3382511c67d1445) (w 0xf02670c26f0872 0x19c474547618ec2 0x42a745c6250c46 0x13c615417f82fe))) (q (q (w 0x9ae13580089857 0x2dd2573cae70681 0x3bc62738edd85d2 0x3afa2f7c23d0bdd) (w 0x2b3c6864ebf8d32 0x1644017837c9a1b 0x3bde4e283d2805f 0x38f277fc1810849)) (q (w 0xf341cd4e3d817e 0x1f6c2f987d0879b 0x14bc5a18da29e37 0x354c08f8ec69e3b) (w 0x3c8e2028e4c9d8f 0x145274fc6751d3d 0x11341a04f33945a 0x3cf670980089e77))))) (q (q (q (q (w 0x1f6a79fc6f70651 0xc6c0314f419932 0x3d1e1c38a0080c7 0x3ae1c88c0901d5) (w 0x3a9a555c1a71555 0x3a1c10b4c098342 0x7c2414e87842a 0xb0c0f18d7e803f)) (q (w 0x11044ff4d7f9406 0x33ba7a4c00519fe 0x37bc2bb4cef800a 0x3d3630a86a69e97) (w 0xf627a7c6351d29 0x98c31c4f518092 0x3d4e3188a968c73 0xfd4096842b0e61))) (q (q (w 0x9bc21b86249eab 0x1c092843e9eaf 0x3d661c784d8887f 0x10627adc2130f91) (w 0x25bc3e64f5d97a6 0x3d860d187c89ebf 0x290a62ccc590011 0x8942f44f599eb2)) (q (w 0x3d962158ad49ec7 0x10fa4e3c9c709b9 0x32643e7443f8726 0x3da6118877a9ecf) (w 0x394e0e38e530d15 0x1f3a7b5c2190669 0x8443e44f6d9c02 0x244c1d48aea9edf)))) (q (q (q (w 0x38e671c8a0e9ee3 0x22da7b9c3e91931 0x10bc52148b780d6 0x11f2217c67b067e) (w 0x132c2a4447d86a2 0x21e668488788997 0x18c421588d70c45 0x28c4506861e91af)) (q (w 0x2ed62c18bb4941b 0x15cc684c1b51aa9 0x2af27bace810b06 0x3dde24f8af50856) (w 0x3de6227845b0c45 0x2a5a7bdcca10a99 0x127c227845b15aa 0x3dfe1b5847a9efb))) (q (q (w 0x16c27c0c6b9064d 0x17cc4294f838762 0x11ea7c2c86f1072 0xdd41b5866f0c1a) (w 0x3644429460d8d4a 0x3e1e1d483989b23 0x3e2616686e51361 0x17ea16ac2d50f91)) (q (w 0x289c52a4f8b9c12 0x3e3e33886791f1b 0x542414f918a8e 0x16fc7054f938032) (w 0x1f443ed87af0fba 0x3e5633c8e0b8faa 0x3e663388f978fc6 0x1f327cdce0b0fc5)))))) (q (q (q (q (q (w 0x3e4633e8f911f32 0x120c30c86ed0535 0xa6a376c6a508fe 0x11fc00486190d22) (w 0x18663528c371466 0x1c8411086f91a2d 0x1ebc3af85f305de 0x1a943ea87d10fb6)) (q (w 0x28ce0a886918cf2 0x3c0c15380e102f1 0x163c1af818f0906 0x1a947bb8b0b0542) (w 0x19e43388a550006 0x28cc3f14d178a8e 0x18643388da71a2e 0x88230cc4e31f22))) (q (q (w 0x18647cb4a338d4a 0x186633e87cd0ce2 0x36846d38f771289 0x345e35286710c32) (w 0x15a446b80bb1ef1 0x11fc23d867d0cde 0x3e1246bc6a5089e 0x20e44298d910ec2)) (q (w 0x138c68b8f9510de 0xd0c2a883dd0cf2 0x18646d0844f08f6 0x1f323b0c6a50ce2) (w 0x54c3f1867d0d22 0x3e6c33884131eee 0x11fc3e6876101c2 0x18642a88da1089e)))) (q (q (q (w 0x19c435284e31b4e 0x251230cc67d0cf2 0x151c52a8ca10b1a 0x1a4630c86790ce2) (w 0x1a443b0ca1d0aa1 0x1a4630c85090d4a 0x1f743bd8f730f9d 0x5bc68bc7d10fb6)) (q (w 0x19e46c8c15102e2 0x1ffa348c6910c32 0x183423d86150ae2 0x3284352837506d6) (w 0x186435286910aa2 0x19f43e686710fc6 0x20dc32488308d23 0x16342c28bac9063))) (q (q (w 0x15442a38a551942 0x36446d0c509143a 0x1a9433886790c32 0x3dce0af87989b23) (w 0x8840708d170f9e 0x36fc467860d0ef6 0x142433c86a51942 0x36843488d910aa2)) (q (w 0x1a9433886790c32 0x19f43e686710fc6 0x18661748c288c1b 0x1c8437c8bcb1a61) (w 0x3232348c381097a 0x215c410878f07ce 0x10744e746918d22 0x24245a583c0919f))))) (q (q (q (q (w 0x2d2e1c086a512b2 0x1bb607082ad0dd9 0x8643488e850fe9 0x113c28a83b50bf6) (w 0x25145858a710842 0x295437686918fa2 0x54433c86a509c6 0x345e30681810ce2)) (q (w 0x1452698c41d0a29 0x2c2c538844f13ce 0x19c452a860d0d4a 0x88451349e78cf2) (w 0x29543528d1713ce 0x19e4338860d119e 0x1a94271869093cf 0x1a466d188cf14aa))) (q (q (w 0x1f3c3f086190f31 0x345e37686198fae 0x1f543eb83a50f9d 0x1b7c11b82190f92) (w 0xa84538818f089e 0x345c32e8b0b0b1e 0x18042718da30d22 0x233c52a85e50d4a)) (q (w 0xe9633c86710c1a 0x289a348c7870fad 0x292c2fd8ae3053a 0x14644f383a51086) (w 0x19c430688cf14aa 0xe9633887e30cf2 0x116c54788d71289 0xebc2088515089e)))) (q (q (q (w 0x183433886a51f1e 0x113c7814787874a 0x163c1508a71031e 0x1a9427186191616) (w 0x19e43388a550dda 0x1bb63c383a50c1a 0x2a3c0708aaf0c31 0x1454227845b08fe)) (q (w 0x1e1c37683af0822 0x183433886a509c6 0x70c0c746ed874a 0x2bdc0b68a15133a) (w 0x1e1e33c867104a2 0xe943c386ed0fc5 0xe96338860d0a32 0x21b2376cb4b1565))) (q (q (w 0x1e123c3c7fb0c9a 0x21b6417881702ca 0x1bb246bcb4b1e5d 0xf9446b49e79382) (w 0x1f6c3e782e90fba 0x138c3eb87d10faa 0x1f8c30683a50cf2 0x28cc3fc48d78ce2)) (q (w 0x1bb442785bf04b2 0x138c4f346ed8a6e 0x213c1f286ec93cf 0x1f5c3ed84e313ce) (w 0x2792376c6790fa2 0x1da42f589e7962a 0xf945a585bf0e9a 0x1f6c3ea81510fba))))))) (q (q (q (q (q (q (w 0x138c37687d10fae 0xe9446b87e30cf2 0x204a1d2c6710c1a 0x195c326880b1616) (w 0x19f41d287cc8c1b 0x242449c859e874b 0x3e245e386ef0de2 0x12741748ca10d52)) (q (w 0x20cc41c882d102e 0x17ca354c4e3105e 0x2f2c3e746ed9212 0xcaa50ac21911af) (w 0x28543e3882905ce 0x1d7c2f987210df2 0x32843ea87db0432 0x138c2a2849d1da2))) (q (q (w 0x19e41d286a90fae 0x328470546a98ce2 0x19c4390c49d0fc6 0x1aa43eb83a50cf2) (w 0x1e740aa87b48d53 0x205c250849d1942 0x1d7c48647c7905e 0x25bc3ea8a158702)) (q (w 0x1f243e787db0392 0x3b4465081530486 0x138c2a284a1093a 0x1f5a3e3c7c70fae) (w 0x1aa43e387218e42 0x1aa61d286790ce2 0x93412082d50b31 0x127452a8ed11942)))) (q (q (q (w 0x19e43388545093e 0x1f5c35483a50cfa 0xe9433c86710e42 0x20840b187a6849b) (w 0x151659e877085ab 0x14d439786f911ad 0x3c7414f8a268b33 0x121c10c85991422)) (q (w 0x138c52a8ed10fc6 0x14bc28a83af0cf2 0x19c412683a508aa 0xf942a289e48b33) (w 0x1f6c3e782e90fba 0x16643e887e30a8b 0x121c33c867109c6 0x1fca2ccc24d074a))) (q (q (w 0x8843c346a980d6 0xabc33684b68e43 0x19e452a8ed115c6 0x14bc28a83af0676) (w 0xe9422a8671049a 0xb1c2f947a78b32 0xb1e3ba89090702 0x1f742df89e50faa)) (q (w 0x14d439389390e4a 0x1f1e3ed84e3090e 0x24e446bc9e713d9 0x14c439487271302) (w 0x1f6c0a887dd07ca 0x1f8c24384e30f8e 0x9342cc87a70fa2 0x1f341d286790ce2))))) (q (q (q (q (w 0x28b428e424d8cfa 0xe965c1855b076a 0x1a9a28ec1c91429 0x1e9e12685998a46) (w 0x7241748f130ef5 0x14523e3c7db0f9e 0x3c4a4f3c33b067a 0x14da3c4c7890392)) (q (w 0x21d61f3806b10ea 0x1f4250ac633155d 0x3e323e3cda30f8e 0xa7c30c4a33919e) (w 0x161c7c58237031e 0xb1427181a31616 0xa840c7461994aa 0x27ec0df82371567))) (q (q (w 0x28b428a83b50bf6 0x29544f386190aba 0x28cc3e387c9119e 0x251230cc7a7049a) (w 0x2bd44a247c79616 0x1f1e3e383af0a2a 0x28b428a83af1f19 0x1f8258ac7c70aba)) (q (w 0x2c2c59ec7d71de2 0x345e00c80089697 0xebc28a8af51679 0x2aca5a5c7a71696) (w 0x17ec4fd824f0492 0x28b428a83af076a 0x93458a8b4b0aba 0x1f5430c87a713ce)))) (q (q (q (w 0x1d444f4b158f9e 0x68c10a8a950536 0x1e9c12187c701c2 0x227e04d86a68f8f) (w 0x9343eb8a110f8e 0x1f1e3d38b150c32 0xed42fd8243113d 0x15745168515075e)) (q (w 0x9343eb87c71422 0x18663d38b150c32 0x2e0c2ad83b51e65 0x86437587268f8f) (w 0x1dec1f38c8d0a6e 0x233c17487d70fa2 0x1d46ff46eb89c6 0x28c41378009031e))) (q (q (w 0x1454227845b0c42 0xa8412189ab11ee 0x17ec2c78a689357 0x1be45e34a698bfa) (w 0x2d2e29b8b158e5e 0xa845a18a6907ba 0x138c3eb8b3d1e2e 0x1bae3d386190dd6)) (q (w 0x2eb444f89ab1e2d 0x18643e387d71422 0x1e9c3758da3049a 0xebc4b346198f9e) (w 0x186630c87d48dd7 0x1bac7c5816d1a61 0x24fc60181a3066a 0x5843e482410a32)))))) (q (q (q (q (q (w 0x2eb416287d7128a 0x259e2aa8b78913f 0x26ae5858af5139d 0x1bac4e7c24714d5) (w 0x26ac2ae8a2d0a2a 0x18643d3824d113e 0xebc1da89fa913f 0x2de63e38bac967b)) (q (w 0x300e3d3824d113e 0x29ac5348af70839 0x273c37585150562 0x227c30c85191806) (w 0x2ec53b46198f4e 0xae40e2489f800a 0xebc128816d0bfe 0x1fd2128c3b7076a))) (q (q (w 0x18643f147f58cae 0x2c6c21088a28c33 0x1f6c284850d05d2 0x1f4470587dd0f9e) (w 0x2eb4291861909c6 0xd0c1e04c038faa 0x1da423d89591a63 0xf9458d89e50842)) (q (w 0x19843318aa69b23 0x1f743f085bf07ca 0x1f5c2a286638fb6 0x186460184e30fa2) (w 0x26047b589ec954f 0x12f435f871d05c6 0x228c2a8842107ba 0x1ec4284850d02e2)))) (q (q (q (w 0x16fc493838115e6 0x88439087ff10e2 0x2a9c30c84e30a46 0x2a3449c8b768d7f) (w 0x26fc28d8f450e4e 0x35640a8816d02d2 0x20c449381610f92 0x20bc4c98835106e)) (q (w 0x23cc33185308e43 0x19845fb46638ee2 0xf9433186890cbe 0x1c843ee85bf0fae) (w 0x14643ed87e1058a 0x2a9c30c84e30d7e 0xba43e746618faa 0x1f8461686608cc7))) (q (q (w 0x1afe21b82728cc3 0x142428689210cdd 0x2f1c0a88ed88e43 0xe94705483186ea) (w 0x15c21d2c619049a 0x228c2c4834f0c1e 0x1434390c7211942 0x198429183a50a12)) (q (w 0x6cc1b48b6c874b 0x1d344f68531181a 0x16fc16383e50e4a 0x205c4118821103a) (w 0x6ce17482eb05da 0x1684606834317a9 0x25643ba89810782 0x16fc1f287690ede))))) (q (q (q (q (w 0x1f74176c38113ca 0x6cc3eb87d10fb6 0x138c2b183a50f8e 0x198432e8619049a) (w 0x218432b87fa8367 0xe9605d876486d3 0x1d96291847f0c4a 0x10843ed8b1b0fb9)) (q (w 0x138c2ae87d10eca 0x6cc30c82c5049a 0x1dbe418866e8ecb 0x1d7c55e8b19141d) (w 0x1dea3fdc4e31b4e 0x26040b787dd1d6a 0x15ec1ba86f51db2 0x3b623b7c66f0ede))) (q (q (w 0x148c23d836b1d66 0x12f41bf8b229063 0x242441884210c1e 0x1dbc313868d0ed2) (w 0x1f3c650852309c6 0x9343b287d10ff6 0x198c33081b30c32 0x16842b387d88ecb)) (q (w 0x1da44ac87750782 0x1f744f285bf07ca 0x159e3eb87db0702 0x1f5c6ee82ad1421) (w 0x1dc44798f170fba 0x1f442b386270d1a 0x186433081b30eca 0x6cc3308a0f09c6)))) (q (q (q (w 0x6ce30c876513ce 0x159e4f2890f0be5 0x7120d9c6630365 0x1a9a331c3af076e) (w 0x15a430e4765849a 0x266c660476f8cde 0x1f5c3ed85bf13b6 0x1fee33787d10fba)) (q (w 0x63c12282b914b9 0x12f2418c2c51c0a 0x1c9448488379cde 0x26fc24085370842) (w 0x1a4404087d71b86 0x8cc57b8a95042a 0x1f240c785690ad6 0x1fec15882b91842))) (q (q (w 0xadc16282a70cde 0x24e441586888ff7 0x1f5c4df85370e4e 0x1f22430c15102da) (w 0x21840c789311062 0x18cc28a83af076e 0x1d943fd862708b6 0x1e9c28c89e70f8e)) (q (w 0x186412684e3056e 0x1afa30cc6610366 0xa9c30e861f0562 0x6cc153889a8d7f) (w 0x3a820d9c6190cc2 0x264c3c289bf04b2 0x1f2a30cc82f106a 0x1f643eb865702c2)))))))) (q (q (q (q (q (q (q (w 0x1fee1538f168cc3 0x1f52418c76f08f5 0x1fe20d9c7e30366 0x8843ff48618442) (w 0x15162a287d6921f 0x1f6a4cdcd5f10b1 0x2c5429a4a8d9676 0x28443e784e3090e)) (q (w 0x8844a24aa78fae 0x2cee2df89da9633 0x1c9439382c70ed5 0x34e41f285bf0a62) (w 0xa7c519436986d2 0x258c1218237031e 0x138c3e885451da2 0x26c43d846f090e))) (q (q (w 0x157429d89e7096e 0x1d94234824d1572 0x24f23b5c1b308aa 0xabe0b482af1262) (w 0x26c1578b790ed5 0x279c1268519096e 0x6cc22a87650a76 0x1574333861c855f)) (q (w 0x1f423b5cb0b0bee 0xe0452745458a8a 0x28ce3ee87db127b 0x1f6c41582c705d9) (w 0x1f741f285310e4a 0xa9c1b442c78fae 0x1f443ea87d7058e 0x14541da876b0a8a)))) (q (q (q (w 0x121c234887b08aa 0x1d9429d82af09c6 0x2a9a163c24d0366 0x1d9429d82af094e) (w 0xabc16387fb0366 0x103c2a841b38fc6 0x103c0ba8550855f 0xda61a888ba858f)) (q (w 0x1fda16ac2d510ad 0x21c43d88787091a 0x1516173890c8a77 0x20bc4168ec30f69) (w 0x37745a687248ed7 0x21c43c387f70702 0x1fee6a987d68f6b 0xb9c2f9871f1e7d))) (q (q (w 0x1d7c3d787cf0fb6 0x2db61218214954f 0x2a9e2718aa70fa1 0x3a5c46c8e8d0d39) (w 0x36c40c7829b0c22 0xa7c07082a90346 0x3baa5bbc5230136 0x124c7014b798486)) (q (w 0x26c0e487990b4e 0x2d444b585550f92 0x2cfc1c0834f0b0a 0x138c3f087db128a) (w 0x2f5629187d70a46 0x32941968705068d 0x1cbc39286f912b2 0x1f741c083e51bba))))) (q (q (q (q (w 0x158c23187cf0fb6 0x138c59f836317aa 0x2eb429187d10fae 0x1c163b281b3154e) (w 0x2a9e06380db0215 0x26c5bc8b771289 0x284459f8bad0a46 0x1c146d187fb1b5e)) (q (w 0x1d9429181b3049a 0x9a45d647058faa 0x2d7428b47058e0a 0x2de65c1855b076a) (w 0x1f425eac33b1865 0x3945cf49c19382 0x2fde5bc8bac973f 0x223a601c52f0366))) (q (q (w 0x1fec1944c3386d6 0x44c1738c810dde 0x3296424881d0f76 0x207442c878b1665) (w 0x11d41d28bc29a73 0x2364108809a9aa7 0xa1418b82bd03e6 0x15a4240844f1a26)) (q (w 0x35662918c210ad6 0x206a6afc76f0901 0x2424194876b151a 0x14dc39787250df2) (w 0xc5c0f98663137e 0x113c28b8d1305c6 0xab40be8d5f0842 0x160c6528d590542)))) (q (q (q (w 0x28c4337824d09c6 0x1fec1628d530c5e 0x7cc37546638a46 0x145c689827d031e) (w 0x15745078b5d0c3e 0x28c41268bd50cc6 0x34aa331c5230c5e 0x28443b5c8b90d72)) (q (w 0x1f243eb81570fba 0x1a7462582110b7a 0x63c156831511b2 0x187c610829304fa) (w 0x2cfc2c685890aba 0x28c4162824d0cc6 0x1c14317866f0af6 0x198e3b285230366))) (q (q (w 0x26141d48a07191d 0x171c6ab8ee7031e 0x9345ea8b79141e 0x2a36291862f1462) (w 0x3c5a647ca110fad 0x2a346ec8bf30542 0x1c143b28d530cc6 0x2c64331c1b3058a)) (q (w 0x2c660e48742951b 0x1a420bbc177055d 0x1c5c157c151047e 0x156c34a8c20994b) (w 0x6cc16287ff1706 0x37546e58f8a9707 0xa8c0d18c31031e 0x1bac28b8a2d0aba)))))) (q (q (q (q (q (w 0x148c5ea8241053a 0x6cc162824d19c6 0xa8c6184c218a46 0x171c4fd8dcb1a57) (w 0x6cc1268c2116f2 0x3c6a4fdc52317aa 0x1c5c610c7251212 0x148c3af82af0fae)) (q (w 0x320408c84c2855f 0x3d0c38b87251212 0xabc17186970fae 0x138c291875f049a) (w 0x1f5a08cc2a50faa 0x35663e482af82ae 0x2fdc29183230232 0x148c331894513f6))) (q (q (w 0x63a08cca8d0366 0xa8c120829d158a 0x148c19182ae93f7 0x9344a289fb0f92) (w 0x6cc54686630232 0x2b6435a8346855f 0xe041e08117022a 0x1f843ed8f1b0c92)) (q (w 0x1f7459f836307ca 0x329439289591212 0x138c23187d10fae 0xc442918945054a) (w 0x2a3415786630232 0x198c1918d590366 0x4665468523128a 0x38fa188c16d047d)))) (q (q (q (w 0x356435acbad0ab6 0x198c4a283230232 0x1f545468523055e 0x11ec6a984808233) (w 0x16242b48341089e 0x2ad46ab855d076a 0x1afc158818f1862 0x464317866f1462)) (q (w 0x6cc162824d0cc6 0xabe24e89148233 0x205a331cc210a69 0x277c2bb46bf8daa) (w 0xde41b68b510432 0xe0443d8b3f1da2 0x1ffc3c389270392 0x45435646d58f92))) (q (q (w 0x17cc0068703022e 0x256448487e5068e 0xf9452685310e4a 0x249c43885630702) (w 0x2eb2006c7ff0f0e 0x25ac3e4411792d6 0x46415787d6868f 0xa944a242af8366)) (q (w 0x46422a8bd5096e 0x1c0e157852f0e0a 0x9043e481570da9 0xabc191876512fa) (w 0x1c0c0d98705167e 0x45c3e446d58232 0x1b54006822102ae 0x2cfc1b1837906da))))) (q (q (q (q (w 0x121c27184630e06 0x6cc38283230232 0x300c157400d855e 0x1ad43e44117801a) (w 0x37e44878b8302ae 0x45c2898c45167e 0x4640d982af001a 0x363ea87050646)) (q (w 0x14c435f83e51e6d 0x2c1c26041178a6a 0x1cbc35e875f030e 0x45c0c3c7251212) (w 0x157456b8116855f 0x1d94234861d030e 0xed41d784a7090e 0x344c1718e590a2e))) (q (q (w 0x3424f862f08aa 0x138c12681b30232 0x45c1878a6a822f 0x6cc31784551a26) (w 0x93408c800d093e 0x128c0d98b3f0faa 0x26c208bc119001a 0x207408981551902)) (q (w 0x18bc24f87a30f76 0x2621bcc2e3094e 0x121c1bc82af130a 0xabe17184a70c5e) (w 0x3d0c0c389c10a65 0x121c157832f0fae 0xb8c253862f093e 0x344c28b83a90faa)))) (q (q (q (w 0x6cc08b862f08aa 0x3424f84e3049a 0x342518b3f0232 0x1462006c1b30232) (w 0x122208bc24d0b32 0x1eba08cc6f11272 0x5563e7879902aa 0x24920d9c00d0f99)) (q (w 0x1ffa00fca1f003e 0xfa435442af85ee 0x208441187830702 0x240474742f78dc2) (w 0x1424286831e86f3 0x12261c08874863f 0x20343e487811012 0x2c2c25b4519900a))) (q (q (w 0x35a2298c9e708aa 0x381c16e853384ce 0x1aa6099813d0d4e 0x233c52a85870f9a) (w 0x1afe6fb8db28d6b 0x233236ac64d0fd9 0x98c16147038312 0x188438186a91e4a)) (q (w 0x1bac1a0844f08b6 0x279c35a81670486 0x2e2463046a9863e 0x3412686a88e0b) (w 0x1bac4cb85fa8d53 0x302c4a2478197c2 0x4f4006824d0f9a 0x45c18f89ab0266))))))) (q (q (q (q (q (q (w 0x201c60587f88f77 0xebc58586a88fcb 0x45c18f84550a2a 0x14d43fb46a98f76) (w 0x823fbc6d711e6 0xb7c02888c506b6 0x161c10387810322 0x1f247688a550432)) (q (w 0x138c28c8c0b0fee 0x34bc3f28b0b090e 0x3ec35480830f92 0x2c2c2988167020e) (w 0x1eec22a8515075e 0x5447c3800d049a 0xc7c09d8133027a 0x1a405840fb822e))) (q (q (w 0xf0c25e85f30072 0x14dc39289591212 0xe63bd838107ce 0x1f5c3e880698fb6) (w 0xb7429982da8163 0x4c427180b0820f 0x2c60068117063e 0x188209dc1a51951)) (q (w 0x2a541678009086e 0x285c0c78199199e 0x241c382830305fe 0x1c141818a4b11be) (w 0x81e121813b120e 0x93408b81b30162 0x14641038da28a33 0x93408b831f0366)))) (q (q (q (w 0x12243c142078faa 0x26da244c8171042 0x39450f4519918a 0x12c1f74533834e) (w 0x28a354c97b1816 0x63c582824f0382 0xbfc0a1830305c2 0x9b429986a9026e)) (q (w 0x3ec08b824d128a 0x2c60d980b1040e 0x129c28a83af0a61 0x2c4298c9ab08aa) (w 0x2c63ea8117063e 0x6ec6d181c11331 0xc0c4db82e1031e 0x14cc354813705fe))) (q (q (w 0x9343e6894504da 0x81c18f80b101f6 0xc7c298800d022e 0x3ee5d680b1822e) (w 0x302c6638e3b05b5 0x12fc337813d02d6 0x328450e858d11f6 0x81e291850d093e)) (q (w 0x295225fc0b11135 0xebc25f8a670cd2 0x3ec0d982070a2a 0x2c42ae8a2d022e) (w 0x1ad449840b1849a 0x9f449f818f15ee 0x116c51686210aba 0x148c3758515089e))))) (q (q (q (q (w 0x3412686a70482 0x20240b086d481f7 0x2c407d87c9063e 0x204c5ad800d022e) (w 0x325c78844bf801a 0x4cc605898e8d6b 0x1a9c04d86b51086 0xabc17d893f063e)) (q (w 0x2c407d824d097e 0xc7c29842af822e 0x127c0b88760863f 0x18343f644bf8a46) (w 0x202428a8161075e 0x1f5a298c7c9097e 0x1ad6348860d80d2 0xae409884e30fa2))) (q (q (w 0x14c4103851504a2 0x3ec18f855d145a 0x45c157824d001a 0x1bac28a40fb8162) (w 0x1fd2103c2410b32 0x81c42487e902c2 0x15744258a2d097e 0x2c407d82af063e)) (q (w 0x18a2058c117049a 0x1da449e86890afe 0x1c744848981126e 0xe0458d84bd05e6) (w 0x38d445140fb8b7e 0x81e29185090a1a 0x1d343b486651819 0x16fc3a2877511e6)))) (q (q (q (w 0x259c49e425187ca 0x1084103880904a2 0x200c407881301f6 0x138c402880d102a) (w 0xfbc38240fb8ac6 0x296407d42079712 0x93400681170162 0xc7e23a8a1e855f)) (q (w 0x63c1f7c9e3033a 0x1aa417f8303142e 0x3ec15789450a66 0x93400681170162) (w 0xabe1f2886a81f7 0x1424286849f0e41 0xc944f644bf8a46 0x1dd4479874d1bba))) (q (q (w 0x1d32192c3e50e8a 0x72c4f6803b0dda 0x156439b86d10452 0xbc41928a4f0b4a) (w 0xbb42df83e505e6 0x200c40788090702 0x158c402880d102a 0x269c4f2403b8402)) (q (w 0x217c42b8859127a 0x8b41c186ce8453 0xcb452785a305e6 0x1be43ba8c9f0652) (w 0x58c29a872f0e4a 0x20cc4c988350f3a 0x8b64178839102e 0x542c58d69042d)))))) (q (q (q (q (q (w 0xd6c0d284810aee 0x764062800885e3 0x15dc3088d8108f2 0x63c0cc858b1462) (w 0x81c09b81410606 0x168a0a0cb5305e2 0xbc641c88331326 0x215c43582d51bb9)) (q (w 0x24dc39282f10e86 0x63c38e89090566 0x4340e381cd0982 0x32742aa82db05b2) (w 0x108430d860f1462 0x50625f84e30282 0x8646d180691a71 0x63c0e681ff046a))) (q (q (w 0x69472b857b0b16 0x3142179c131040e 0xbcc11643838332 0x2d4c1c1818f0606) (w 0x11a423783b5076e 0x50424384a7175e 0xec10085550d4e 0x5062718601097e)) (q (w 0x8b61ad81a50af1 0x81c1818c35031d 0xec0a08ccd045a 0x2c4006860109c6) (w 0x93408b80fb097e 0xf9419289ba8077 0x20243e4893d044a 0x203440a8803101e)))) (q (q (q (w 0x78c16f4141900a 0xaec6d980070236 0x24140a242f3831e 0x3e407b80db0a63) (w 0xedc1798189057a 0x20c422d86110a2a 0x2d4c23f86fb0d52 0x12fc01d85550282)) (q (w 0x34058824d022e 0x22e2179c0fb09c6 0x20d43ce816316e6 0x22e22bfc82f102e) (w 0x216449e86298e7e 0x199642f8857103a 0x388c41088b910d5 0x1c9437c87750d9f))) (q (q (w 0x54433285350e5e 0x47c16e824b038e 0x1b5624385550012 0x1bb636a811b198d) (w 0xf1c1e28381055d 0x1c164158f18855f 0x138c3e486ed0afd 0x129c2438b53097e)) (q (w 0x1992376cbaf076e 0x4cc0528da300d2 0x1f8a390c13109c6 0x1c943ba873f9466) (w 0x92c0a886650a6a 0x443e4857f0e42 0x141ad8b37090a 0x2ebc43d83b70dda))))) (q (q (q (q (w 0x2d4c1798487094e 0x12fc01d85550282 0x2c4126811701f6 0x120a179c4e3001a) (w 0x28c42b4818f1d26 0x1d0c3ed46658cde 0x121c253857f0ddb 0x1f240e381d30cca)) (q (w 0x1554483800905be 0x2946d1860c8ccb 0x183609884e30266 0x1c86518818d0579) (w 0x1f4430682df03c6 0x2e147c980df0022 0xb5429a47618006 0x266c42f42d590ae))) (q (q (w 0x1e0450885348f03 0x1c9416a83810b42 0x130438e8909126e 0x71c37642d5821a) (w 0x129c2bf82d505be 0x14cc3e48761090e 0x14541d783b70cca 0x10dc227861b0c1e)) (q (w 0x15540a082f30842 0x45c07d84bf0076 0x138c00680b1049a 0x1b54243857e85ab) (w 0x186c30880411abe 0xb7400480e704ce 0x1aa44838cc705b6 0x15dc2c582bc85e7)))) (q (q (q (w 0xd6c5a984810036 0x342aa81410a66 0x3c42260c4e30136 0x130430d860f0e42) (w 0x15540a085330136 0x1b3a260c4e3001a 0x3c6c08682dd038e 0x1c9437c89090eea)) (q (w 0x1f5c50885350e5e 0xbcc26084870afe 0x50416a809b0f92 0x3ec25f803b0aaa) (w 0x34058824d022e 0x1c4db42d589c6 0x1a2179cdb30d7e 0x70428a83af015a))) (q (q (w 0x2844518845b0eb6 0x138c2aa8229001a 0x13063e881310576 0x189c7118b7110dd) (w 0x1dd41708621038e 0xaba332c5350e4a 0x14424280670686 0x9c446282cf01ce)) (q (w 0x1c944ac82e30cca 0x3a3c43546658a6a 0x108465f83811042 0x14d439786f90cca) (w 0x199617185551422 0x1afe4148e8f10e5 0x199423781b70aed 0x121c253857f0452))))))))) (q (q (q (q (q (q (q (q (w 0x4dc1718f870982 0x1f242c5813d0286 0xc0c17f818f1cf2 0x12fc2aa814105aa) (w 0x34058824d022e 0x50e01d80fb09c6 0x50c1ad819f0aed 0xbfc181818f0b16)) (q (w 0x138c2aa814105aa 0x3ec25f80b1001a 0x2d320a0c03b022e 0x1d343cd809b094e) (w 0xf942df89ed1e32 0x20243e48381044a 0x203440a8803101e 0xde44f24143900a))) (q (q (w 0xb5629986a88453 0x36cc1bcc6131419 0x74c0c784c18576 0x331c16d82dd118a) (w 0x12fc0a18ccd120e 0xde416d466589c6 0x3e4c06f80110c1a 0xebc33286fb170a)) (q (w 0x12fc0a187d1076e 0x12fc0a182d509c6 0x247c24442d589c6 0xaec17943798a6e) (w 0x21640c78b1b0842 0x1e52244c85f10ae 0x6f43c8878f1b22 0x19960e380471e26)))) (q (q (q (w 0x130600384c105c1 0x6f417b8da30cc9 0x63c26081c7008e 0x1f2466684890a32) (w 0x333454e830305c6 0x162c2ba42f78606 0xc1ad818f19d2 0x4dc181813d05ee)) (q (w 0xedc1d787d105aa 0x138c25f8143199a 0xb561f1818e827b 0x26da17bc9070a31) (w 0x4c24086130c1a 0x15e43e88a0d0036 0x50c1ad85331a36 0x2a8416a82f709c6))) (q (q (w 0xedc1d7813d0136 0x138c25f8143199a 0x15d46988820827b 0xf945b78191092a) (w 0x1c9449789590fba 0x162c3eb85350e5e 0x71c0e98151031e 0x241c00382dd0496)) (q (w 0x1f242bf8ccd05ee 0x198a1f1c4a7090e 0x121c08687d71422 0x64477785748913) (w 0x130445a8b6e8983 0x1ca449789810fba 0x5443eb85350e5e 0x1f242bf84890496))))) (q (q (q (q (w 0xf8c002835b0a66 0x33341db84bf09c6 0x20821f1c4a7090e 0x1afc3ee8e8f13ca) (w 0x1cbc39386f91272 0x1f243eb8a110a6a 0xf8c17184a7090e 0x28b428a8143027a)) (q (w 0x3ec25f803b0282 0x45c006824d09c6 0x63a01dc7d50162 0x146416e89ad03a6) (w 0xbec19a81bb120e 0x2401b81ca81f7 0x8b439b84370da2 0x15640f48a2d1572))) (q (q (w 0x94452785a50aaa 0x20241c085bf05da 0x203440a880f1026 0x158c30084e3100a) (w 0x70c2cd413d8402 0x81c1ad81a50aee 0x4f62cc813d05f6 0x20243e481611e49)) (q (w 0x50e15a82f28283 0x50c22a82b5096d 0x50e17d82db0c36 0x5a425b81510f69) (w 0x50c51687d101f6 0xbec354890709c6 0xbdc16e81d3031e 0xbec48382db04ce)))) (q (q (q (w 0x5b435a89268287 0x1aa40a1809b01f6 0x4f40a082fb0262 0x34058859913ce) (w 0x45c01d84e3049a 0x504299894481f7 0x16644f3813d001a 0x34058803b022e)) (q (w 0x218207dc0fb049a 0x71c6b1413d8a46 0x15542cd85a30472 0x81c0d2822d1cae) (w 0x5843fc414185f6 0x212412881410fd2 0x21442df813d13ce 0x214c403884d109e))) (q (q (w 0x93427180fb105a 0xec0588117001a 0x3c542438c2681f7 0x264c41a87850c32) (w 0x1ad209ec82f1072 0x50609884e302da 0xac463f869100d1 0x1f443eb8141066a)) (q (w 0xae417d813109c6 0x1f5425f87cd00d3 0x45c006803b01f6 0x2d6c54587fe8077) (w 0x3ee006803b0aba 0x252a0a0c03b1135 0x9b46ca86a9026e 0x18346d1813c8287)))))) (q (q (q (q (q (w 0x4c00b89b7014a 0x11d44928a1f0006 0x50c3e48a591c0e 0x5041368f571472) (w 0x2c407d87cd09c6 0xedc1d7800d022e 0x157451687a70a2a 0xcd201dc24d0076)) (q (w 0x1a401d40b18266 0x45c00687cd0f4e 0x253a006c7d501f6 0x1ffa01dc3b50752) (w 0x1454227845b13c6 0x9343d387c70076 0x2a3a034c1b3001a 0x1ffa07dc44f08aa))) (q (q (w 0x93400687a70f8e 0x5066978204827b 0x25420a1c7170fad 0x7c50f84b70336) (w 0x16dc0ef826b146a 0x14541da83a90ba2 0x343e389e701f6 0x116c4f1401f849a)) (q (w 0x1cbc0a14161889e 0x6f46d18d2f1cca 0x249450f8191002e 0x1f2459e85d108ea) (w 0x138c00f809b1c0e 0xedc1d789e7022e 0x232c4f185150752 0x93400687c702c2)))) (q (q (q (w 0x20ec6cf401f84da 0x1e9c09e801f0287 0x7e00681b300d2 0x22034cf170019) (w 0x6cc354813714de 0x32840348c37173e 0x45c1268523093e 0x125208bc01f001a)) (q (w 0x28c415e413782c6 0x4f6227845b16a6 0x14541d485d11cf1 0x45c00f81b302c2) (w 0x2312006c069001a 0x16645bc401f952a 0x1dea034c00d049a 0x1f2a08bc7af02b2))) (q (q (w 0x2b7419841598c9a 0x10dc30981bd85fa 0x7a618587da8397 0x8e65b085a91dcd) (w 0x206a09ec4550279 0x56c4df8a2906f2 0x163c635415b8dc2 0x56c3eb426b831e)) (q (w 0x121c3ad81c1015a 0x5f43e4862f1462 0x11bc30e855d0706 0x63c1358a3108d2) (w 0xc0418283af076e 0x344c28b82e30d32 0x18bc12684e3027a 0x7dc6b1413d8a46))))) (q (q (q (q (w 0x63c18281cd1aae 0x129c159809b1462 0x9343b28523027a 0x344a2862f0366) (w 0x56e0068d11027b 0xb3c51884691785 0xc141d48dcd031e 0x344c28b86990602)) (q (w 0x304a0bec5230c5e 0x28c4507818f060a 0x5f4227845516a6 0x1a40ad852317aa) (w 0x18bc0d9824d027a 0x3452034c00d128a 0x148c48a8b9b01ce 0x357c5cd80e6827b))) (q (q (w 0x2f546898a0f089e 0x37140768cd1027a 0x19bc51882b10572 0xbf454d83b5175e) (w 0x6cc1268069065e 0x1a600689450c5e 0xda407b80f90a61 0x358c04d413d9a2a)) (q (w 0x22445068271027a 0x312c2ef855d03fa 0x19bc2c4858d0e72 0x4f63178307175e) (w 0x1f3c69c876b0fb9 0x4d40e28da30dc2 0x1d6c3e482df0266 0x63c6d282670566)))) (q (q (q (w 0x4f42dc85cf0b52 0x37042bd85930b7a 0x2ebc337858d0a1e 0xc1c59f862f0a26) (w 0x312c05880ec8267 0x4cc15883091b8a 0x2ebc2c9866f0b1a 0x143c1838c11167e)) (q (w 0x18bc03485130a22 0x3412681b3128a 0x302c56d897a80d3 0x2c67ab8a67142e) (w 0x3b6605804b12f5 0x4ce11b8ee7031d 0x4cc04d8e4f0585 0x1bac57385f70b0e))) (q (q (w 0xed41d7852302c2 0x276451a8a1e8267 0x1a5c1f741358346 0x4f61368947172e) (w 0x146458480e30251 0x2ddc09a8e4f027a 0x148c28b83b50a66 0x1574058413582c2)) (q (w 0x2f5428b8133026a 0x3412687650a46 0x2c603481b302c2 0x78c501809b06d1) (w 0x25ec0768d950682 0x144c28783070d52 0x6cc13681610162 0x2c6034800d049a))))))) (q (q (q (q (q (q (w 0x3a22099c1b317d6 0x66c4924135860a 0x77c0c78a35143e 0xea401d8dcd1c9e) (w 0x5845bc8517076a 0x148c0068069026a 0x66c11c82c28077 0x25ec0728a1f161a)) (q (w 0x4cc01d83070d52 0x3412680b10366 0x884034403b80d2 0x12dc24040b18076) (w 0x2f5c152855d0ade 0x6f40e580e31eae 0x5841368d1317aa 0x381c3de413385fa))) (q (q (w 0x93405885230266 0x6cc136800d0076 0xec0d9814300d2 0xc1473c403b80d2) (w 0x10dc299800901da 0x39e2058c62f13c6 0x349c058855d026a 0x34034803b0366)) (q (w 0x3ec5b1400d849a 0x2e4a01dc00d151e 0xa6a034cca11c6a 0x9744d940b190ba) (w 0x1b1a076c1a30536 0xeac58f41339cba 0x4d620085fb1522 0x3d6a01dca0b0075)))) (q (q (q (w 0xe7209ec06700d6 0x50e290849f0802 0x1b7a0adc3810e81 0x28540c74161848e) (w 0x19bc31989b482fb 0x31f4694858d03ee 0x172c77185fa8367 0x7161428bf2837b)) (q (w 0x118431180b7019d 0x8e63188a308397 0xc7454880031a45 0x6ec52585fe849b) (w 0x28040d9426b8312 0x141c2858a1d122a 0x1f6c28e87cc8367 0x1f2a15ac7d10faa))) (q (q (w 0x282c2a442f38326 0x6be00b81ae85ef 0x316217ec3871225 0x244c1fc8073175e) (w 0x54677430193de 0x14ac7c98c588613 0xcc617a868c863b 0x176a1bcc1cd03fd)) (q (w 0x51a1cecaaf0512 0x13e45c843b780a6 0x1a627d806887c7 0x1fca1f7c2890579) (w 0x36e222dc3810392 0x12262c186811a12 0xf1224ac8f50a71 0x3ba225bc6ef12b2))))) (q (q (q (q (w 0x1cc1ec44bf9406 0x145e07189728983 0x111e22384650e21 0x119629580e5190d) (w 0x13961ef84e50a6d 0xde6181805d06f1 0x146644f852b08fd 0xcb228ecd150b2d)) (q (w 0x48c72345319502 0x164e0f589b48aff 0x1666001800701d1 0x2aba2d1c43514bd) (w 0x7dc52845a98c76 0x12544c845b995ae 0x177e2e588de892b 0x112a306c52b179d))) (q (q (w 0x21ec056444b9d22 0x2740a746198216 0x198e0038e12813b 0x17c0a381010159) (w 0x17362e685b68ccb 0x14d21e6c3a70799 0xe242e646978926 0x242c26145cd8ce6)) (q (w 0x1ad604089d68d33 0x387a35fc0711e11 0x32f41ed46cf9e0a 0x2d4c5c083208da3) (w 0x1a0464543218cfa 0x1bae0d185788dab 0x2072376c4010b71 0x7e4056415782ae)))) (q (q (q (w 0x2643f0471183e6 0x160c65c8aae8e3b 0x8dc67d8cb08e43 0x1ce631d866e8e6f) (w 0x1d6e1428a310eb9 0x290a3aec6710c39 0x19c478647618cea 0x2abc538866e8ecb)) (q (w 0x10ee5b1843a8ed7 0x2b5a3c1ca1d0bed 0x290404c478f943a 0x2a845ee85608f37) (w 0x1e3a3cec58f12be 0x29f4351478f8b52 0x158468f88328f4f 0x1a8433b8673100a))) (q (q (w 0x2254479853709c6 0x1f9c4c886ef0dee 0x20bc4368219046e 0x1e3c46f83dd0f0a) (w 0x17542dc8f031e02 0x160c2d48817031e 0x2abc317863d0f3a 0x27142dc818e8f1f)) (q (w 0x16a43ce863d0f1e 0x37b45ef463d955e 0x1e3e2fb866f0baa 0x163e3c7858f18bd) (w 0x3bd23c7cabf0f1d 0x163c3c78be51aae 0x163c0c680988b1f 0x1e3e2ea80988b1f)))))) (q (q (q (q (q (w 0x24422c7c63d0b1d 0xf7419486f711e6 0x368c3e782e30802 0x1b6a3dac4050802) (w 0x1b6e37b88f30a6e 0x25c23dac7b50b1d 0x20923ddc7c30c9e 0x1eec3dec81f0c9e)) (q (w 0x1eec19487bc8f77 0x372c6ab86770db6 0x368c1fe83dd0baa 0x1b6e04c84050802) (w 0x271459f863b0f4d 0x163c3da86db07fa 0xc5479043fd8c7a 0x197438e87d70faa))) (q (q (w 0x3b6c3d384010f36 0xff62c783fd09c6 0x163e2d883a7158d 0x1f4231ec2371ac9) (w 0x89459946db87fa 0x2aa41b585708f37 0x1ed608d8eb68f4f 0x3c1a3ddc2310bd5)) (q (w 0x24ec10a47bd83a2 0x1dcc72982f08f87 0xbc641c89930e8e 0x361a3e3c6a51ae9) (w 0x7440d547e58a46 0x19f460541ab8d4a 0x17d42b582108fcf 0x13861c884e08fd3)))) (q (q (q (w 0x12ae5728ca10955 0x1a823f9c4e70a69 0x161c2fe47f58cee 0x17c20580ac8fef) (w 0x201606381468817 0x1f6a069c45d01a5 0x1f5c3ee87d5091a 0x11763d787d10f9a)) (q (w 0x12360c5818d04a9 0x73417c82331ac5 0xfbe1f7866e900f 0x10f2404cf010c79) (w 0x189457480c109a6 0x19f41338e9905b6 0x84c0d7821085b7 0x134e1f98536835f))) (q (q (w 0x2454163c4b1058d 0x203e27484c2901b 0x85a22cc23108b1 0x5ac25546cf8d9e) (w 0x41c6d686208957 0x2dfc33e818b04ce 0x1334060843c820f 0x282c2a6418b889e)) (q (w 0x204e1d483d2899b 0xcd240fc5231a1d 0x44c40748258b26 0x20c62ad86ae901f) (w 0x136626c8acd09b9 0x148c54c849f0075 0x3c08280309073 0x15dc1ec81b7011e))))) (q (q (q (q (w 0x16241a5855106fa 0x25b2018c525095e 0x8dc3e4408f9a36 0x1b6e62286da820b) (w 0xe7a41dc373083d 0x2a4a421c6750ce6 0x35ac2f546b98d72 0x213e1d38b689097)) (q (w 0x3a3a428c0b91845 0x256c29c46b98d72 0x217e0b38de290a7 0x21f2430ca490829) (w 0xf84380486b8722 0x84c0da88b287c3 0x1241e641db83b6 0x1c0608d8144879b))) (q (q (w 0x3b4204ec0a10139 0x1b840a0486d90f6 0x9b40728d868283 0x30343f1486f9b56) (w 0x21d63ed87d10fba 0x3bb244fc22513d9 0x228e6508b0302de 0x1f743f1882b0bd1)) (q (w 0x29c0f781e2916b 0x4b463b8c18814f 0x23363408d4c83c7 0x207442c87811ec5) (w 0x233e3d488588f03 0x25e2480c4510881 0x313c3ee490588f6 0x21cc11288289217)))) (q (q (q (w 0x26c29380e8921f 0x247e6a287d69223 0x1fec6d1811f076d 0x1e2c42c492582a2) (w 0x247c382478b937e 0x1f443eb87cf0fc6 0x28c6d147058fba 0xe542b0485982a2)) (q (w 0x3a249bcd0513de 0x330a4a5c09b0a56 0x254635281df1396 0xd24adc52b1b0d) (w 0x55a02ac00300aa 0x22d240cc8190a46 0x2a724b3c7dd044a 0x1a94773426184c2))) (q (q (w 0x303c739800c92d7 0x18fc4a089718d4a 0x1a9434e86a112d6 0x18742638afc8c7f) (w 0x18fa34ec6a5145a 0x3445ac463f9a56 0x219430f8ae90d2a 0x63435280070cc6)) (q (w 0x8cc0bd85cf0aba 0x14ac43f417b9266 0x7c4109817b0102 0x3d5c432417b8466) (w 0x242ae86a5117a 0x684109817b00e2 0x173c0f882a50526 0x367c1198dd51d2e)))))))) (q (q (q (q (q (q (w 0x3d0a0bdc7e10c7e 0xa7470c463f854a 0x1f240a882a30c7e 0x7442ae8d72853b) (w 0x1f0c10981a30526 0x2194119818d0d4a 0x5ec3f087c30346 0x124c429463f831a)) (q (w 0xe043cc83dd0786 0x1f6c15285fb0fa2 0x1f4c6168e970a56 0xa963258233175a) (w 0x1f4412881c71c21 0x14ac3ed82110aaa 0x1f4c61681a31b62 0xa943f18bad0fba))) (q (q (w 0x5ec15187e10c96 0x350c31f80670466 0x1f2414e8d9f02f6 0x1f5c15382010d6e) (w 0x16fc410417b99c6 0x17b42f3890f044a 0x1a3c134882a84a3 0x13b46f486f11272)) (q (w 0x16f42548782853b 0x1a3c55785830fae 0xbd4313829d15f2 0x1f843e787d90662) (w 0x192c32a86f11272 0x291c3e7429d89da 0x289475b429d853a 0x302c4bd811b038e)))) (q (q (q (w 0x37a4136867d08c6 0x1be445c87dc8547 0x12e441582a2854b 0x237c15287470fb6) (w 0x7346e289af0f92 0x6341818e8912f6 0x389a151cde90312 0x1eba2f3c93509de)) (q (w 0xa8e3e7829d0546 0x3a24605855d0f69 0x19f423187b70606 0x287a31fcde904da) (w 0x1aa40d382c301ba 0x18fc15187c50606 0x19f414e84b90c96 0xa8e0c4818d1bd2))) (q (q (w 0x3c0c57a84ad0579 0x16e2256c189031a 0xfa41e244b99d76 0x196415187ca8c7f) (w 0x198e73c87e08547 0x1a560db89ad031d 0x192c15186630aad 0xc68d8d828547)) (q (w 0x1f322abc1a31af2 0x65c77442a38546 0xe9c1ec464b831e 0x1d043ed466387b6) (w 0x27147a88ef68d6f 0x1d061aa8ad50856 0xd5421b80e30909 0x1ed600b88768f07))))) (q (q (q (q (w 0x19f451181ed0d29 0x1a56136829b0fce 0xf52152c2a50f9d 0x2ebc5cf47b7870e) (w 0x244426f47c58682 0x130438647e79c5e 0x214e74f87fa8e1b 0x2ef2432c1170f9d)) (q (w 0x149c4a64877867e 0x243e2938e50917b 0x1c1a488c6811955 0x18bc3ae47078cee) (w 0xc61fd80308ebb 0x2332270c67f09c1 0x25c434e48cd83aa 0x24ce19f8ac88d3b))) (q (q (w 0x374a4a6c6711e9d 0x25a47ac496b8cfe 0x10fe294843e92d3 0x1aa2103c67d040d) (w 0xcf47be46a98cfa 0xda619d836892e7 0x122239cc4a90e71 0x1a0c2bf44898cee)) (q (w 0x252e292894a8aff 0x3d4a02ac18900a9 0x19fc075497d867a 0x3ee19e80fa81d7) (w 0x1462135c1c304d5 0x148c6fd45198186 0x1b6e19786da931f 0x2862386c0030e19)))) (q (q (q (w 0xcf401749938a46 0x19960b38664805f 0x267a430c33d10c1 0x14ac3a049978312) (w 0x17e42b585b48e83 0x172c65880491b9a 0x16d611b81d10422 0x10fa4cdc67f1d5d)) (q (w 0x14a4075443f8d06 0x146605d851881d7 0x2182017c411005d 0x8d44cb4861867e) (w 0x267e1aa8f4a932f 0xbb201dc5230075 0x149409a42ed89ce 0x269e72f869e826b))) (q (q (w 0x42a4d5c8ad1391 0x33a24d6c05f1126 0x346c1aa8003183a 0x11ea4d8cd0b1a0a) (w 0x183c56a49b38c1e 0x27660b8854c936f 0x1f220bdc17b0441 0x148c4a049df8c96)) (q (w 0x5ee110817b13cf 0xcd2110c6b70f99 0x130a35bc23313ae 0x43474d44c39ab6) (w 0x38924fdc4c5097a 0x355c6f44a0d8cf6 0x23b62df88ec942f 0xe620bdc2a702f5)))))) (q (q (q (q (q (w 0x11402a42a7874e 0x28660c08cd48733 0x213441687891035 0x1dec111845a8f13) (w 0x1e243ed87cf0fa2 0x34f23c4cda31a5e 0x19fc6a6855f181e 0x1882416cf0103da)) (q (w 0x10ac240884d874a 0x19b433486791a7a 0x3834001835f0bf2 0x3bd419e8dcd0bf6) (w 0x7b40fd81f3105a 0x157c4664a259e02 0x38340268a251446 0x17ec78081ed1b9a))) (q (q (w 0x233641681fb03e6 0x2b3c22184650011 0xf2463d8201120a 0x19b446683cb072a) (w 0x7b46e6882d0bf2 0x7ec0f985fb1e02 0x20b41e68cb10f92 0x3c040f98dcd0bf6)) (q (w 0x1dba1e4c1fb03da 0x25bc15a43cb8c62 0x148c29587b90f9a 0x149c0bd84631032) (w 0xe0427485448edf 0x1ebc3e6875f0392 0x1f443ea87d70fb6 0x14ac23187c91032)))) (q (q (q (w 0x1516291817b0a4e 0x5ec3fd852b08b9 0x1dea40cc5270a46 0xf9c2de87c91dbe) (w 0x130c57982b507ba 0x1f343af838105de 0x1f5c3ed87e30f5e 0xad63dc87d10faa)) (q (w 0x130e3eb86970fc1 0x130c34bc78f1561 0x203c22e89090e4a 0x1f443ed8381058a) (w 0x1f543eb87af09d2 0x130c34b87dc8f1f 0x1f3a34bc7d71bba 0x61c3e68707168a))) (q (q (w 0x13a43178ecf05c6 0x61e39786f90f5e 0x4344a281c71445 0x11741c085a58b4a) (w 0x1f641348e751e36 0x13a43e8890b0afa 0x24243ea87d70f5e 0x15f63ee87e10eea)) (q (w 0x19343e7817b0f95 0x1c1e35082e3168a 0x3c6c1c085a50f99 0x15f42e387db0f1e) (w 0x1f8424987070b7a 0x1be44848775030e 0x1f4434b872f0e4a 0x1f543eb87af09d2))))) (q (q (q (q (w 0x5ec1df87ce830f 0xefe27487e1128a 0x1f3c291815d0fad 0x72a2bec7af02f6) (w 0x72e2ae842b0c62 0x1dec0c78c1f1e06 0xf741f38af90556 0x2a1c6ee85370fba)) (q (w 0xbd42be84870542 0x13a43e8817b0f9e 0x25c40c387e3077e 0x1ebc2958f430d4a) (w 0x149c3ea85230fae 0x289c337457d8f32 0x26846ee86270fba 0x5822d2c2f5150e))) (q (q (w 0x29440c78a690396 0x1f741ee82b715c6 0x1f3c1588ddd0a6e 0x1f44274857d0b4a) (w 0x25c40c387e3077e 0x1ebc2958f430d4a 0x149c3ea85230fae 0x189c2e141618f32)) (q (w 0x3304087866f088e 0x3c5c3ed8f1b106e 0x1c9c48489811272 0x12440b087250e52) (w 0x13a43e88601090e 0x25c40c387e3077e 0x1ebc2958f430d4a 0x149c3ea85230fae)))) (w 0xb0c57d0f32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1094496220117393614),(15,73449143430113391803678854),(19,65289410570967669760229511),(23,72845750544066088493457553),(24,1121523315909451977),(26,435805674616520401644369838214),(28,2920931931414093348862553334480924),(29,69521536658088626178605256),(42,53199119357152700186869899),(49,2810220604971159580451556195410905767842283658),(52,73148535495879095664435357),(65,113261375783055),(66,117659959230615),(71,8523413676186657964167),(72,114910240563337),(76,139104932995244),(77,123160269013145),(78,66498631664601462463430801),(83,4746598883509989897574609851596936),(88,7932924208295196278922),(90,8117414157133615882380),(100,64383048328715367900954771),(105,995394484165582994),(117,8670956116774760267930),(118,4685689757393953241241532473016346),(125,8486502194534135013582),(130,132503030833198),(131,604188189569231917139658973359),(139,85771571175457),(140,11843890687883350868028),(147,102265051635847),(149,119859250954395),(150,123709286916303),(153,8228090126223656927371),(154,4888640139939974774716667598012592),(155,34155733486838174628306969),(157,1040428282691068039),(158,792726998207307791),(160,91282754745906969293742122),(161,75264524637605818181296335),(169,85772108693537),(170,105563586494497),(171,8265145753304180457519),(172,1491065),(173,267427390608980068933149515790),(174,563003285641371677),(176,8966122040747715919961),(187,8302034751047320739985),(189,1581239),(190,75264598474125007253766312),(191,4543794599349140874029354768793736),(195,42041906570805444454331408340081704985),(197,121510397894811),(201,255041945181199821217651351566),(213,8670987650767506497709),(215,8486322025807343861928),(217,9335174031211086225629),(222,9224457533571548659885),(226,9335174031209408209068),(237,1058448728514699406),(241,76473745650164372164190415),(243,1053944579064422543),(244,128657490829387),(259,8965964399368870273158),(260,1360178899841269774),(261,4787230567801684267853193982386351),(269,37783212016547851070570576),(270,14899699826),(271,9335110968169301704872),(272,70729023122680671581364238),(276,309519165923766780676683456544),(278,1040455773166362759),(284,1121529912375287977),(287,869298093920878737),(293,465519862336850895076083253388),(294,41709275021118511611942471505983168712),(296,7464550728467797665528642026471471),(299,1080969475564880016),(300,874060931337305936670510252112),(304,1121499123834839212),(308,16309379303),(309,9298244509317503516841),(314,139104933027954),(315,134704335896755),(320,116560246309013),(321,1080981022584717456),(327,37781330205429361757511722),(334,7084112724291506929693),(337,7084112724291507142688),(338,1950190592932044832),(339,1053962173599563979),(343,827016490425324027076103684110),(346,5111763977949582070826018249342990),(355,1013431975439179921),(362,8228090128972100378763),(365,8966135555948537143477),(370,36573953939340721308172335),(374,571966081251154743316013768764),(376,588049805792445572576243728368428395544654),(377,450641307349827296994112430094),(379,8302034752697594937544),(382,8523382168583667310797),(384,75264155635160452833616006),(388,8929224050653896237191),(389,119853948723275),(392,869298093920854161),(397,1135012671898730652),(398,8523368657784717566090),(399,73450471757835527735664806),(400,5050921696969258661389631197773978),(402,7362824205291480153206371719323709),(407,139104932995265),(408,14020088509750529499165),(411,297140974715045576724384677928),(412,220457719136328),(418,9187573052623585460403),(419,1044962120432017454),(422,4746623651983399795855580090941575),(425,39216688545572550453213186462837874828),(436,999917328266371207),(439,1094502817254269129),(440,896308694488260742),(444,71333523232276441975726225),(449,1121523314097250473),(450,309519165923789298674753200160),(460,53199119357154349924098187),(462,76171514204273961841918163),(466,12483715223),(475,66496823744058005491163275),(479,9150148063845780029469),(480,12322906976431257542726),(484,75264524660117217234837677),(485,619045284241119218214003949767),(486,119860794843279),(496,14942371652647554506824),(497,626470808192523857961066045641),(503,75264192533143952200892568),(510,76473745654660274002067534),(517,72845344589573134576918664),(525,1080987069898670224),(526,1008923428546789520),(530,544755279439118145865691332752),(535,73450877617735296687448270),(541,4908912643605202259443826875285704),(543,8929210537655454359691),(546,6752319075129433923726),(547,4206258514807447158802),(549,36574175444396339576037408),(555,136353804386393),(556,111225787599529899735916561),(557,264946674421302480245042307086),(558,594281949282553230761127018528),(562,972895730905047175),(574,67103352950441143818174599),(580,9261387053816064991401),(582,1080969475833340078),(586,29319698112935437839630353),(597,1085491220153868441),(598,616567590700032046229385224337),(602,128105185681579),(603,1445699466153213966),(604,9187573055923462873261),(607,614088988730383562760613314712),(608,8191291231262276198539),(609,12987624843750588809241),(613,68010268694098697929752779),(614,8302034752697594871968),(617,12987016787981905428497),(620,619037123143232545580559597714),(621,67103500542408132071235723),(624,1058466323049865370),(626,12986944727088460570656),(631,9224214307853374431371),(632,100617394946201),(638,139103053766856),(639,66196547657538609962229900),(640,9335174031209609765079),(651,8191327264458348617875),(652,8486475169636828995731),(653,7140032177226632345236223594078240),(654,72544146395566073649102998),(664,5132068656567198230337482389848096),(665,8966158069546815512711),(669,41210936227060913407693608500800741408),(674,70730388663688867928719516),(683,571996610354788220889556443309),(691,309519165923766794971609792538),(702,8966122040749527892120),(703,8080516178031825715357),(704,1621361843598065703),(711,75566571647587286204948686),(713,12081045675),(716,117657945956491),(719,7708172341677700124820318760296474),(721,8523382168583599734931),(724,9335174030110903435477),(725,1058466322915647630),(726,9261287961978067312778),(727,119857236893723),(730,1085496714558021771),(732,1121528813870252205),(738,33853944816845430664527916),(742,1139539912234213546),(744,1058458625931436205),(749,1135041812513841332),(751,9187564045425672847533),(755,41543060644695445726914754148989894811),(759,1085468127255666827),(761,12765628834750780792858),(769,15436529779),(771,940939013525403965817992208413),(774,1040450275608486038),(780,4482848325663525781442146834940040),(788,1634868791504920608),(789,117660295028915),(790,36272091640008663909163026),(796,8966135550450710536373),(798,9224457507731615899821),(799,12322933991431280402446),(801,14899962043),(805,70729023460508926341406892),(813,14462787848422581518390),(816,126458871160879),(817,999912930488664206),(818,4462667441652123926058495919726737),(840,123155504037921),(842,1094477526070411414),(844,1589821252104175642),(846,1099011914909606109),(852,8965964399369407144070),(853,69521425946094037854437510),(854,216055242899462),(855,71032730835103358228185226),(856,14757935753601934344246),(857,120410953375858),(858,62266653367638316918325382),(859,869290946961080462),(860,279807093454649707523289243680),(861,62262631504483561375055886),(862,3547451),(863,842269349196734603),(864,3449113),(865,102816619585650),(866,1044962122311327951),(867,8228094636420488282251),(868,2957607),(870,2312459644814704246859858115428399),(871,932341341542989970),(872,70730351783723065270190218),(873,19647258394225192691089440),(874,1058448728716075162),(876,34155991687194967395319822),(877,9335174030111171772494),(879,9187564032779745624237),(880,1080969473349263407),(881,3547447),(882,3383611),(883,8966090515553142907027),(885,1040455772025577647),(886,9187564043226247192749),(892,3547457),(893,999917878962176135),(894,1085491220020134095),(895,3219811),(896,56826413324833400558870668),(897,9298244509318174343337),(898,5111761502069503500065468852854816),(900,3023183),(902,8191291231262276436107),(904,7674696810111240904840),(906,120410953375847),(907,871584749913088801011032358944),(908,1085497268139204788),(909,3416411),(910,139104395559032),(911,3514715),(912,9187577559523358728417),(913,68010231737543660301041803),(917,3023201),(918,8191340772507713495179),(920,8302003222551797006486),(921,8302034751047790600395),(923,1085495065290580110),(924,1139547610493493461),(925,36271648864107700828045351),(926,36272091640008665385730100),(927,109417084915129649931706447),(928,73451135912682525975765131),(929,32342381650910976496230442),(932,4612208486017445355549),(933,1013423729169260689),(936,1139544862318485724),(937,8892375597952793968813),(938,9335151509361906786461),(940,121510599155912),(941,1121530462130905259),(942,1139547611231699154),(943,85768014356507),(944,626468390230195155961357385932),(945,11585118278274758623261),(946,76473745663672971553325268),(947,1418702609883955260),(949,616567892931446430686386995406),(950,34156139369260888311283782),(951,623992510188495347417087180847),(954,3383659),(955,66800715464475091397607563),(956,1094503917571096749),(958,128658297241706),(960,7464550728467797809687260811755567),(961,73450766937268104845516947),(963,136355146809450),(964,38884462676264131148945560591304974383),(965,1080987069696835665),(969,117657945514073),(971,126458468679770),(973,4169432579004432769056),(974,9335174030110903435433),(976,596757829619378413292138127536),(979,8560329705974331482318),(980,8855401009271242760281),(981,1117015867252736089),(982,8486186877131357364311),(984,136351656935452),(985,7084252354570109820987),(986,1094477526070321287),(987,8080610766820489085070),(988,1135030266030686301),(989,13577312604387119996945),(990,1058442131310518414),(991,14362796185),(992,2031851),(993,869293695874416782),(994,75263823593769874975285383),(995,1004405533187612826),(1010,16242188511),(1011,5071147160726345065525502102618246),(1012,72846377854976078946623658),(1013,1080959577744744497),(1016,827014676003959742973000204302),(1017,12987070831177367224352),(1018,1139540462862303419),(1019,1085494517749383337),(1020,136354073067610),(1021,123158188490785),(1023,16644882614),(1024,138555109589116),(1026,66496823744058005826723980),(1027,1126006022265495725),(1028,75567051289957547115929773),(1030,9335065933273814474897),(1031,12765583798203610259485),(1032,842269899086766219),(1033,8191349778607792300230),(1036,72544183257525173439881372),(1039,139104530211031),(1042,869298094256513184),(1043,136352328237120),(1045,131957099831405),(1048,601709892007997357696298074250),(1051,12766200854575686836306),(1052,75264118786712700137881800),(1053,8855446081008154804368),(1054,1008923974476701785),(1055,15436791990),(1056,131956832125040),(1057,1139548708125892746),(1058,16644980950),(1059,8634098644228005576842),(1061,34156139261164601313984526),(1062,9224471048768611369111),(1063,7564079388915934544008),(1064,1126003273486229651),(1065,626465367915641610839782539297),(1068,67706930240855147390500897),(1069,12953501849),(1070,7932924208295196156042),(1071,65289410557456870878118033),(1072,72543740504141109051113629),(1074,105563586428961),(1075,16644980966),(1077,8670969634171181932686),(1078,132505983983792),(1079,842273747645948042),(1080,136355549462640),(1082,111230473644551600941629537),(1083,1085496718383653069),(1084,73450766923757856256327884),(1085,14832836817),(1086,999912930287362190),(1087,16644882646),(1088,819738705199718534),(1089,126456052433063),(1090,15101321294),(1091,783720353071489158),(1092,8670969627573977489550),(1093,238048629882912),(1094,136349643186265),(1095,1094503917638443206),(1096,1139547611231699122),(1097,119311441690777),(1098,3383599),(1099,83022926962826),(1100,95665095450673),(1101,1884342),(1102,131951059804241),(1103,111225787599529898595065903),(1104,1117024664621293736),(1105,9187491980682728808593),(1106,972895730972352647),(1107,119311240405195),(1108,8191331766408306016398),(1109,34156139369243293977493518),(1110,116562259992721),(1111,71334740879533037279838348),(1112,954876934080757899),(1113,1058448728514674830),(1114,13577938677313427013680),(1115,37783101309046414865981457),(1116,1441214007527989280),(1117,8191322754810400415879),(1118,986407080079843475),(1119,16644751542),(1120,11142315338119512449038),(1121,11142887365099632590862),(1122,1094477525801844870),(1123,1441187618846146589),(1124,1441220604597854256),(1125,138555110105300),(1127,8855446079355061403737),(1128,72846340956976084891861126),(1129,1085497268139057325),(1130,9224435015571264102539),(1131,7708226831593123118503808989888592),(1132,1139548161054187691),(1133,19647258443765338347929626),(1134,1139543212648366288),(1135,1121528814205984944),(1136,1040449725315334286),(1137,9224385467178196115610),(1138,1044962122311065775),(1139,9187564043226314105007),(1140,9335178538109382574258),(1141,851266649557827642),(1142,309519165923789306921090285597),(1143,1715924790516776992),(1144,1085491219751624864),(1145,3514721),(1146,2892097),(1147,1058442681200550027),(1148,29319845686888028321480733),(1149,8892344075504450085024),(1150,3514703),(1151,2031731),(1152,1103514964244193426),(1153,120407060603014),(1155,102814874558598),(1156,3383643),(1158,27808651491857247890653210),(1159,1094495670428688586),(1160,1058449279075868826),(1161,1040449725382910154),(1162,139103322218696),(1163,128646820257835),(1164,9298240007366338158752),(1165,9335178522163108225184),(1166,1040432131049119914),(1167,138553499271261),(1168,1121524415823773900),(1169,76472675437228434505547921),(1170,67707963330605608711839777),(1171,136353267761230),(1172,117660630564928),(1173,1884275),(1174,1753270),(1175,3547439),(1176,869290946961080477),(1177,9335147007963584798933),(1178,1040432131183337622),(1179,73148535450834849361936523),(1180,3416445),(1181,106114953126063),(1182,109412398870107956041179215),(1183,9298244509318174482601),(1184,2031830),(1185,2031671),(1186,2031798),(1187,1004406083547447435),(1188,1589797059895279630),(1189,8228180197664971964550),(1190,1139544310817661106),(1191,1062978718233223343),(1192,76171182131347190804078731),(1193,1135041811909869748),(1194,16980361435),(1195,16779059407),(1196,3383631),(1197,16242172111),(1198,8191322757010028044430),(1199,1139547611231748312),(1200,1504315530608689166),(1201,1085494517078286505),(1202,138554573168781),(1203,111230473644551594096205871),(1204,75566497802060897743159435),(1205,8670969634721742692491),(1206,1040432130981970062),(1208,133605629862103),(1209,75264487721597473333616847),(1210,999917329071677587),(1211,9150670557827942449320),(1212,16242229462),(1213,1094478076094898346),(1214,75264598469620858474914005),(1215,594278926894212714844285698190),(1216,3481969),(1217,76170628670473784838586524),(1218,1126029113016426669),(1219,1135039063399211180),(1220,1080987070167130256),(1221,8523395675534191083655),(1222,72544183234991230370684975),(1223,1013428127618662560),(1224,1441187618040840209),(1225,8302003221998886633617),(1226,1094498968963571890),(1227,52896887902249042893193350),(1228,6494024117452704669832),(1229,1085496717511073962),(1230,9298244509318241452204),(1231,8855477606205949075622),(1232,4612208486566060326944),(1233,932325396946477190),(1234,113809252556943),(1235,9335178535359059812520),(1236,7969930299079226892424),(1237,968390482009923719),(1238,4361114253053664262018694674227336),(1239,98967926169768),(1240,571996610649976672760817434798),(1241,74055672591455035493900486),(1242,12081045676),(1243,74055672609472182782451919),(1244,19647258394225192691040270),(1245,37783101309053563100954672),(1246,8633913992245169733770),(1247,1080977169931051089),(1248,131955220553809),(1249,1094495120471548039),(1250,132505379938511),(1251,5071152112789361040433488531112070),(1252,968388282986668167),(1253,1126029114626760843),(1254,1058466322848465038),(1255,136905372475569),(1256,1126029114626662539),(1257,132505379938449),(1258,1139548160517701813),(1259,103915594293390),(1260,8302034753247350628509),(1261,109411771653779054783848495),(1262,32644945066126123295170586),(1263,70729023460508926341382190),(1264,139105000104109),(1265,1099011913835569335),(1266,14020088508102268911676),(1267,16644841695),(1268,1013428127551529110),(1269,1094495120404332698),(1270,13577366650333239574576),(1271,1040449725315760270),(1272,968390482010407111),(1273,1013431426891849943),(1274,8191349782456284315798),(1275,8191349782456284356758),(1276,1085485721589465289),(1277,856711332602670283501880361034),(1278,123709622509772),(1279,968389382498336903),(1280,136904298930380),(1281,136352328163480),(1282,7084387452663326171179),(1283,121510196502728),(1284,623997044361407791259610415304),(1285,123709890977992),(1286,16309297371),(1287,9187577558973267247304),(1288,105563317608481),(1289,8486326530506415587462),(1290,9187573055923462799541),(1291,1139547610761625687),(1292,37222846517228018069547797502592417930),(1293,74960522106096258303393944),(1294,132506252378321),(1295,1094477526070509718),(1296,1013431976446238880),(1297,1094477526070542490),(1299,16175145142),(1301,8966117539351138853014),(1302,1126033512673812693),(1303,9335146994218279608473),(1304,136905573990569),(1306,118209782145162),(1307,9224371956382669840538),(1308,1094498968359362743),(1309,8302034753246612430993),(1310,127007620407462),(1311,9187491980683735875734),(1313,619040749994482874311962640588),(1314,130304812941480),(1315,1441220604597633053),(1316,72543851211628798608523421),(1317,1135037413930541228),(1319,13356005721448725102666),(1320,1121528813870252208),(1321,1013429227197423769),(1322,9298244509318241820880),(1323,1130532713315066002),(1324,16309272763),(1325,1139544862452711644),(1326,515043509127709532471063355532),(1327,1040449725517127830),(1328,12765709902292852490266),(1329,67103057766500568564818064),(1330,999913480378343563),(1331,1099011914909311159),(1333,16711688364),(1334,61057026490673648194666635),(1335,8966176068551893532811),(1337,1085494518957400233),(1338,75566534713553545852207242),(1339,569517707998579937309006938246),(1340,309517654212968340240143351840),(1341,37782916796576828725092377),(1343,1589839395724034140),(1345,136355750830259),(1346,1058459725509836934),(1348,999913480378728583),(1349,9298276039463032807607),(1351,69521425955105635693084872),(1354,96768768655499),(1355,75264635363109005894017224),(1356,1121520017039089872),(1358,136901480054956),(1359,15503999145),(1360,136904701657257),(1361,1121523315976364201),(1362,9224493566767821938869),(1363,65289927079803932852248712),(1365,1040455772629557383),(1366,1126029114627170474),(1367,1121530463808970968),(1368,1139547611231781084),(1369,136901479989416),(1371,75566534695549045162262733),(1372,76171551124784806201295058),(1373,41875144472763757057525538908229812372),(1374,75264118786712700272099528),(1376,619040750105163338754219950284),(1377,9187568539678377894089),(1379,75566571647587286204924108),(1381,1085473625149415592),(1384,851278747542053002),(1385,98416425255046),(1386,1040450275608510671),(1387,1121528814205984976),(1391,9003105611335123452051),(1392,34156139261156903793066016),(1396,1126033512673747122),(1397,70730683825120790760251596),(1398,70730351783723615630491846),(1399,9298244509318241714380),(1400,76473782561672416254984396),(1401,4612172457219889520669),(1402,9187573055923462799573),(1403,106114483200145),(1405,119861331779735),(1406,75566866831521262576779476),(1407,623997346814237124704293257394),(1408,4206317070394803175430),(1409,1013431975707648145),(1415,9187573047126564462797),(1416,8523395679382683172999),(1417,9187573055923462873301),(1418,1589839392301080608),(1419,2974031),(1420,264948790484262719457119920175),(1421,309519165923766794971811274812),(1422,1085473625619144864),(1424,9335178535359059812509),(1425,76171551088751611135893706),(1426,76171182131347190535807180),(1427,792729753094414482),(1428,13577366650333239771216),(1429,4612203982417885093917),(1430,626473226929687874697927688392),(1431,68626466434509071299208516284623314986),(1432,75264524642109967228846280),(1433,4169432579004432777248),(1434,544757697290793403921059741836),(1435,999917328870269063),(1436,129204227498030),(1437,896306371543924372040243961903),(1439,139103053611165),(1440,1126024165952209010),(1441,132503232192657),(1443,1878069771875745884),(1444,14020088509751939129436),(1445,37782510945682611908337696),(1447,73148203422957272563351750),(1448,1085494518957662409),(1449,1121529911972421813),(1450,1121523315976626377),(1451,132506990485680),(1454,1139544311555875029),(1455,8191327264457341984921),(1458,626446022704158281875865084041),(1459,8191322758108935299207),(1461,8523395679382683443335),(1462,1085463728604979342),(1463,11142698173774585741350),(1466,37783396411922745173442592),(1469,8966104026352293486731),(1470,127008761258150),(1471,1099011912359174291),(1474,8523395679932774531207),(1475,76473450421187801912041673),(1477,623994324020014200917109104779),(1478,127008761110697),(1479,1085491220020125856),(1480,8929224050653896777929),(1481,73148535482366097423524041),(1482,9298244509318174744777),(1484,121510733349021),(1485,119857237680263),(1486,11621863147636018077725),(1488,9150593986187239162008),(1489,70126220951324129169359015),(1490,9335178535360469369037),(1491,8929061901822569136274),(1492,9187519002281500024982),(1493,9224457533572756660429),(1494,2031846),(1495,136903762043084),(1496,1121523315976560841),(1497,8523395679932774801543),(1498,75264524642109967430238414),(1499,9298280542513307295960),(1500,76171514204273961841959128),(1501,9298280542513911234761),(1503,12685050033),(1504,1139539913106604205),(1506,1085491219280551951),(1507,1441220604597854240),(1508,8966117539901095518355),(1509,11806479192865622065184),(1510,574474002033427431583712354478),(1512,119859250946183),(1513,1135044011537080521),(1515,842273746773524627),(1516,15772475506),(1517,1139539913106366621),(1521,1121520016703463627),(1523,113811198722191),(1524,139100905865373),(1525,15772401851),(1526,309514329630174497402702397472),(1527,842273747646120104),(1528,66498483964537087903039633),(1530,1925175),(1532,8892393620597372199057),(1533,5050916748228279694518374927654944),(1534,9335178535360200933549),(1535,34155991763780352531103776),(1536,9224439512026951860429),(1538,2974049),(1539,53199119357155448965939336),(1540,70729798237272470224715911),(1543,16309248215),(1546,76473745663681218024734920),(1547,9187573052624927908041),(1548,9335174029561080512725),(1549,1139547611365736648),(1550,8523373161384681005198),(1551,1085496716772614289),(1554,138553901154419),(1555,34156139337730741036646417),(1556,4464548965583463874585),(1557,999913480378474635),(1558,1925241),(1559,15827815375332908326944),(1561,8966176093294126833865),(1563,8966117537701804040339),(1564,9224493566767822184658),(1565,9224493566767822201045),(1566,9298244509318241714379),(1567,9187564043225576104141),(1568,8670969628123868012742),(1569,76171514199766512648708300),(1570,1139543212648243404),(1571,194068164771872),(1572,9335178535359059763357),(1574,34155991763778153507848224),(1577,9187564043226314367183),(1578,1044962121035997319),(1579,1089990971155439762),(1580,8523368657784717525126),(1581,1040449725315375251),(1582,9150666051479267909830),(1585,8966104026902922125513),(1586,16980361403),(1587,9335178538107838890165),(1588,134705007132872),(1590,76473782584192613549408465),(1591,8892375600151817486536),(1592,1094495120403939478),(1593,819746951604134034),(1594,1121528813870399686),(1596,72543851211627149206864016),(1597,16309379294),(1601,128104850071694),(1602,116009685147786),(1604,1013428126947156118),(1606,309514329630138468605683433504),(1607,123158188458017),(1608,4746633558526102428419796874936458),(1609,14020088505352482938909),(1610,968387729405624455),(1612,309519165923712737481087778833),(1613,8080651300866537078923),(1614,103916399558813),(1616,123709890822301),(1617,8302034751047790559389),(1619,1126033512673779925),(1622,1094503917571219669),(1623,72846377854976078946623630),(1624,1085463729074946190),(1625,8191286724913870004363),(1626,981904030141407378),(1627,9224371956933029609619),(1628,9187564045425740357849),(1629,1044962122311000233),(1630,579423041812259353445935464586),(1632,111229772407008091563630671),(1633,76171182131347188388020378),(1634,8302034753246746378385),(1636,1139548159443607725),(1637,128106460790951),(1638,1121529913046163637),(1639,1040428282691272873),(1641,1982567),(1642,544755278406032920444406988938),(1643,9187491980133442781341),(1644,10403111055),(1645,8633913987295756763182),(1646,123155772473377),(1647,1126024165750882418),(1648,1094498968963309715),(1650,96768164479022),(1651,113809252540462),(1653,8670969634721743102099),(1654,9298023808193931911324),(1656,15772401883),(1657,75566829861463123251609746),(1658,601708380518645410685210747014),(1659,1121528814205788361),(1660,73450582456316567458594962),(1662,70730351783723065471516810),(1663,968391031765778567),(1664,623997346519053195675186856106),(1665,1040450824424702118),(1666,1040455773166624934),(1667,9224358438986180673678),(1669,69823804979453883109982342),(1670,599232500034115663481835536518),(1671,16980533470),(1672,16980467934),(1675,109411206029450),(1676,12322861933837510909966),(1678,1121528813870399654),(1680,1053939631262097546),(1682,1035947225669755014),(1686,131951059410991),(1687,113259361722383),(1689,8929174493463661822102),(1690,12322888959833724805134),(1691,13577312602188029493265),(1693,1884247),(1694,1884374),(1695,1753191),(1696,1914091971288039472),(1698,138553095626845),(1699,12987070831177165439005),(1700,132505715417257),(1701,1884215),(1703,119861130215514),(1704,73753441132048326315131060),(1706,9298280541963685331113),(1707,1139547611231781052),(1710,279806791223253364956681854990),(1712,56826413423925238221193362),(1713,9224218816400871252138),(1714,9224218816400871252141),(1715,75564800543958136387920040),(1718,995415378779332754),(1719,79172421165135),(1720,824256600088977543),(1723,136352328212647),(1725,1094503917571063974),(1726,1094503917638443174),(1727,5071216489901647994052073080684682),(1728,11745444009),(1729,6862977020473640075402),(1730,601708380518649919236868784328),(1731,1982678),(1732,114852565058373787260248124),(1733,1085495068646342832),(1734,100617462005910),(1735,39881627076877574323610770959315894412),(1737,12322906976431257542670),(1738,968374537145409671),(1739,12986944725439192760337),(1740,71032730812578761746538634),(1741,136902151078056),(1742,100949475383920686996774982),(1745,123158188392481),(1748,73146875099735434166681735),(1749,842273747645841542),(1751,14967038048),(1752,74962256293718160435437736),(1753,67103352950441142543122578),(1754,788210208870621318),(1755,96217066512527),(1756,1130531065322496166),(1757,1139547610761887858),(1758,1491059),(1759,123709286916241),(1761,96768768532615),(1762,130304208887976),(1763,1085466478122492072),(1764,132503232192687),(1766,1062978720112394410),(1767,68010268698602847581364384),(1768,9224457533572756398253),(1770,130303873360038),(1771,16711360566),(1773,1753241),(1774,12987016787981905813536),(1775,1982646),(1776,128655344132265),(1778,9187460452737296728210),(1779,1753209),(1780,1982551),(1781,226503757791264),(1783,16108036313),(1784,8892344075504718643412),(1785,1491047),(1786,1126034062429536370),(1788,1094503917571219657),(1790,12987016787981637378080),(1792,4612208486566060097565),(1796,8744810635517526139046),(1798,981899631557959818),(1799,309519165923789313519502458912),(1802,9150666051479267508390),(1803,16309272795),(1805,14966972506),(1806,824254950284607626),(1808,76171551088751611135492266),(1809,13355924648408021327914),(1811,981870491076845706),(1812,7600851288121161212048),(1813,1058442681200779430),(1814,619043470225141949867704639634),(1816,62870046285209169762017416),(1817,9335119977016817238189),(1818,1013431426757615773),(1819,67103537435899578898014406),(1820,623997044361407791259945992392),(1822,1126033512673271955),(1824,8191345281055143190685),(1825,932356183070392406),(1826,1126034061355532402),(1827,75564763632450092364177562),(1828,8670811983992216232071),(1829,846779546565165170),(1830,8670969628123867521163),(1834,1044962121572728967),(1835,8634121186418619629703),(1837,8523395675534191108231),(1840,118209782145048),(1841,76171551088751611135533226),(1843,2031719),(1844,1884281),(1845,1753203),(1846,15101321331),(1848,16779010263),(1849,16778977487),(1850,16309346410),(1851,15503081578),(1852,16711606444),(1853,1094495120404078731),(1854,1661890389269143584),(1855,1094495120404390089),(1856,75264524642109965081100456),(1857,8265123242997524987979),(1859,842272098110193806),(1860,8966176069101918019757),(1861,9150679559528766914738),(1863,11806425149670160719904),(1866,9224471048768947134642),(1867,1067480117562171565),(1870,98967926202513),(1872,106390084321065885076029457),(1873,932341891634380939),(1874,8523413693231168536719),(1875,70729798237268071574225031),(1876,8670969634171249090695),(1877,623997044324487282614945054891),(1878,9224457533571481575594),(1880,1013428677307007121),(1883,75566829861467523177136274),(1884,1035927981732978822),(1885,9187573055923462873297),(1886,76171182126839190647062684),(1887,9335137990317962666160),(1888,8302034753247350784207),(1890,9224385467731911786650),(1891,7084391982655930638369),(1892,9187564039927511089312),(1893,66498926925102680015872140),(1894,1013431976714248337),(1895,1139547611231649980),(1897,1094503917571096746),(1898,75264524615086169770238112),(1899,62871558931738411075223692),(1900,9187491980683265704093),(1902,37783396411922745173434400),(1904,9224435015573008933037),(1905,1126029113016328365),(1906,11585037196439035723823),(1913,623994322211679260863409545230),(1914,1982694),(1915,8892330559207405863110),(1916,19647258389718843613388814),(1917,1121528812326486185),(1918,66497856824778177679360139),(1919,37222846517228019213326997614924824720),(1920,1121528813870096557),(1921,1121528812594897041),(1922,932341341542989959),(1924,842269349196734606),(1925,824254950418817166),(1927,128658296430698),(1928,70730388542092227409985708),(1929,23878683284360327426474001),(1931,1925302),(1932,279807093454708262015361998880),(1933,12766200854575686836250),(1935,134702188167317),(1937,8892389111500119351435),(1939,41875753076289833262949436743484784794),(1940,1117021915708154070),(1941,15772475606),(1942,126458870366295),(1944,869297544030847121),(1946,619037425300760848709645992082),(1948,83569393803297),(1949,119311173255368),(1950,792729752087707782),(1952,579393721486745410181135597585),(1953,85772108308513),(1954,9150512885652569923662),(1955,9187491979034602627275),(1956,8929206034605582499975),(1958,133605898305747),(1960,8191291231262612177035),(1962,8966131047950527881366),(1963,9224466535823470682259),(1965,96768432914478),(1966,623997044361407779714067169424),(1967,1135009371148263485),(1968,127005875298350),(1969,13577312604388730609711),(1970,8966158070098450620623),(1971,475406758186895072525885374481),(1972,79172421034033),(1974,7084112738035737821213),(1975,96768433111086),(1976,70730683838633239379574991),(1977,83567246057489),(1978,623997044324487282064853745838),(1980,1094498969097773234),(1981,8302034751047253360797),(1983,8191327264458147504329),(1984,202864257892400),(1985,9224430507026049245386),(1988,2398346977998295793690),(1993,999917878961627271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f441587190f9d 0xa420e5c6890662 0x15dc000819101ae 0x109c237825d0e26) (w 0x189c224866f0c42 0x10843e68b530396 0x20dc407810f0222 0x24e41c085f31982)) (q (w 0x1f6437189091302 0x1c9439487270fb6 0x1fcc78b86570e5e 0xefc2be87cb02c2) (w 0x3d0c27481870fc6 0x1e643ea87d70f5e 0x1a9430084630fa2 0x25c429185270a56))) (q (q (w 0x36644e881da81af 0x44670685b6821f 0x7442da82370bf6 0x25341a041618b96) (w 0x382454a85d3118a 0x17e4381834f06b6 0x161c11e89630332 0x72e4a88d98830f)) (q (w 0x84a0edc5e3158d 0x17da148c9d11cc6 0x17242c785fb096a 0x26c06b4331955a) (w 0x272c109814d077f 0x7ec0f886af13a2 0x25c42f1896503ee 0x187422f852316ba)))) (q (q (q (w 0x14ac2938ac70856 0x1f32213c6a5067e 0x1f5c3f1891f14f6 0x8040ab809b0f32) (w 0x11260bd85230a4e 0x2414a80190901 0x8f40cb85ef042a 0x2d7413684490f92)) (q (w 0x9a428c85bd0856 0x63c653833d15d2 0x1a9456384270b96 0x109e293852b067e) (w 0x11260a8814902a9 0x30ec13484270ffd 0x3ae46b144278d4a 0x7660ec86a50d8e))) (q (q (w 0x12d63528c3b1759 0xaa454a8dc71c29 0x30ec7ab81a30012 0x148c04d822d0d4a) (w 0x70c15f4519896a 0x2ba428c8d770ae6 0x146625a86a51876 0x249c3c38d9d10e1)) (q (w 0x1fe438b872512b2 0x1ec402e814c8afb 0x20044d08e0105c6 0x2d0c381818f104e) (w 0x35a2c3c91f1422 0x15f42c3818119aa 0x2ec2408343123e 0x14ac67980071c7a))))) (q (q (q (q (w 0x2ba4653833f12e2 0x117c31385231876 0x109c352842b0c3a 0x284425a8b5d0a4e) (w 0x52406b457d8a32 0xb8c0c0845f12e2 0x1c9c49c87e30d1a 0x30ec5ae85230a36)) (q (w 0x1464508852b0a4e 0x1a94215861d0c4e 0x4ac01f814e8b0f 0xb8c2c3803f825e) (w 0x1c9c49c87e30d1a 0x25c429581810a36 0x117c31385231876 0x2d74293842b0c3a))) (q (q (w 0x15f47ab85191422 0x320c16145878d4a 0x8b400488e500e2 0x169655d81488b1f) (w 0x1f341748b750fc1 0x1f243f1852302ae 0x30ec2c3858f1422 0x3d5c28c84b516ba)) (q (w 0x149c48f86a50afa 0xb0228ccb5d0a46 0x5ec25a8c3b153e 0x1fe22bec6a50a32) (w 0x1da44ac87d1055e 0x19c2fd87e30d1a 0x1adc17181fb0122 0x5ec0b9823f0216)))) (q (q (q (w 0x14ec3f640918312 0x17e43fc89270c9a 0x1f0c109856d1b8a 0x24466e80810fc2) (w 0x26c49d834302f6 0x5a449840918312 0x5a43dc809082d3 0x79466740918136)) (q (w 0x26c49d8091031e 0x1c05d84810afa 0x14640bd8cf3000a 0x329c29185270a56) (w 0x189c5748c3b16ba 0x1a94215861d08be 0x148c3eb84b5084e 0x24461d8a828123))) (q (q (w 0x286a048c6a515d2 0x5445088f4305f6 0x5ce16a80d682d3 0x66465d81bf003d) (w 0xd3c62e8480803f 0x1a9457883410c26 0x199c240423f92e2 0x5cc46242af8c3a)) (q (w 0x5fa0b9ca831542 0x3c7c35f80338066 0xae4462847905aa 0x2d54291809b0ae2) (w 0x19a4550818f094e 0x5fe35281730c3a 0xb5435f82810065 0x5fc23a88c5100e)))))) (q (q (q (q (q (w 0x2a845aa84a7031e 0x5cc04d80910d4a 0x201c6bb40338a46 0x148c04d86a50266) (w 0xcc0b988c5031e 0x148c0b9809b003e 0x289c7678874803f 0x12f2019c57b128a)) (q (w 0x1d34210891f1212 0x251401982af1d9e 0x9a473a83030702 0x1f5c3e887d501ae) (w 0x15e40cf801b031e 0x8b41ad809b0ae2 0x14ac352826d003e 0x7e4b885230a4e))) (q (q (w 0xce1828e330fe9 0x15e40dc818f12a6 0x189430f84730ae2 0x2444b886a5003e) (w 0x1f8c64687ce803f 0x86a099c7d50f9a 0x1f8c48f87dd1382 0x22442bd86271cea)) (q (w 0x11cc2b885830c3e 0x149c29186a50c4a 0x5ce29187d70a56 0x5ec49a809b0585) (w 0x15c42bc81b9128a 0x5cc291847508e6 0xefa0b9c6a50c4a 0xe642d2417f8a46)))) (q (q (q (w 0x15e20cfc1510d22 0x11cc21b82730526 0x1a6a0dcc01f02e6 0xa6411f421b97fa) (w 0x17542ec85cf1c2a 0x24740bf423f8312 0x1a8418a81ed03e6 0x25c4352862f047e)) (q (w 0xa063348572847f 0xa02157c2af0ae1 0xbee352861d0526 0x191411f8a9f031d) (w 0x18740b9809105f6 0x251211fc6a50372 0x6e430e823f0c5e 0x1fec22e42fb8d4a))) (q (q (w 0xabe35282ae860b 0x7fa1ccc30d01ad 0x22e040820f0116 0x7bc107c14d01ad) (w 0x14ac4b8808b0426 0x22c0fe820e8117 0xaf41198399066a 0x1ad2045c1a912e2)) (q (w 0x1842d2814d02ce 0x14ac04582b9060a 0x6a44b885230a4e 0xe660e888308117) (w 0xe6404585d711a5 0x149c29581a90ada 0xe660a887048117 0xd04157808b0501))))) (q (q (q (q (w 0x2ae45508b55031e 0x38f405b80bb05f6 0x8fc6798005000e 0x7c0b981b90c3a) (w 0x2b1a00fc0910d4a 0x6ba045c05f12ca 0x16c20b9c18f03a2 0x6e635283b9075a)) (q (w 0x1abc46581d51539 0x83a11fc95114ce 0x78418c81b91396 0x3440bd897103b6) (w 0x3d5c11f85230136 0x14ac0488f170d4a 0x4bc10741b98a4e 0x6e40f681d703de))) (q (q (w 0x148c04d80d112e2 0x3c5c3528f57047e 0x6e629585270122 0x272c02181fb041d) (w 0x388435785bb0b66 0x14ac04d80d10372 0x148c04889710a4e 0x6e678b86a51eae)) (q (w 0xc620edc9cb025d 0x22c0a641ab8356 0x34406b85a50302 0x76c04889710a46) (w 0x72c0d586a51eae 0x5ec0dc852b0a4e 0xa44357408b9e2e 0x22c154818f03a2)))) (q (q (q (w 0x14ac3528f170372 0xaac322408b8a4e 0x109406b41b994ce 0x8423a862515a2) (w 0xbc44180830302 0xd045d7802906a2 0x25c400280d1056e 0x6e4291809b003e)) (q (w 0x63c04886af03c2 0x1a941988ac70b96 0x72e293852b0116 0x76e21b82710c49) (w 0x1cbc010892f0411 0x5a428d80831a5e 0x11a423a87d7005e 0xd0455c802906a2))) (q (q (w 0x6e40ed80090396 0x24435781e1038e 0xcc456385cb031e 0x26c293852b0d4a) (w 0xa604587c90a46 0xc640b4ceff01ad 0x11a423982b7005e 0x25c46a88cf30c8a)) (q (w 0xd0456385cb031e 0x1a94295808b0662 0x26c048800701a2 0x149c01481df0a46) (w 0x72e18c820e8373 0x77c02081b902f6 0x1c06889cb12e2 0x24401485230136))))))) (q (q (q (q (q (q (w 0x1a941988ac70b96 0x10604585270a56 0x25c40bd8a6f0395 0x26c00380d11396) (w 0x2b1c2e580910a46 0x22c293852b0662 0x1a9402085bb0086 0x7c3ff41b98052)) (q (w 0xb842d280d68397 0x72c15b83450302 0x25c42348473005e 0x26c00380d11396) (w 0x63c04883410a46 0x14ac1988ac70b96 0x1a94020808b0a4e 0x2342017c0290372))) (q (q (w 0x2ae45d784810376 0x16440dc80e7005e 0xa400180070682 0x7c04885230136) (w 0xcc456385cb031e 0x149c295808b0d4a 0x2f4412580d68053 0x2040328181000a)) (q (w 0x6dc4e981dd042a 0xadc77d81ab1b02 0x148c6a886450576 0xa4087823d0122) (w 0xcc456385cb031e 0x1a9429585270116 0x1d40688168805f 0x2444b880090552)))) (q (q (q (w 0x6ac2f78f570a46 0x65c10a810f02f6 0x63c014823d005e 0x1a941988ac70b96) (w 0xa604585270a56 0x6240dd81c31339 0x1f5c5088704805f 0xaac545864b0f92)) (q (w 0x1060c4817b0552 0x22e0a8803f0891 0x1892087c31f1471 0x5a63528475052a) (w 0x14ac01781bb0081 0xbe01485230a4e 0x24020c19f0e09 0x67e1cc85a4832f))) (q (q (w 0x25c4295819717a2 0x148c0bd85270052 0x1a947ab809101a2 0x2a5468b8214832f) (w 0xc1424081970f92 0x2ae40c7866b055a 0x148c293852b0c3a 0x1a947ab80290122)) (q (w 0x65e087802f02f6 0x4bc03a8a191031 0x149c54a82150012 0x6ae0bd89710a46) (w 0x151402e83990159 0x149c29580210106 0x6e60bd85230f92 0x2440c817b0081))))) (q (q (q (q (w 0x63c0d587c90372 0xdec19d837501a2 0x14ac3378a0f055a 0x7c04889710a4e) (w 0x1a947ab85230052 0x9dc2398469005e 0x10614d810f032e 0x106c0d5c37d115d)) (q (w 0x1d40f281ef001e 0x84470483a10012 0x165404d8a95042a 0x11a423980410586) (w 0x148c293852b032e 0xa400f809112e2 0xbc3528f5702f6 0x382404d400f821e))) (q (q (w 0xad2020c2c312ee 0x19c0f681ef029a 0x2a5410a8211025e 0x6042d2876e832f) (w 0x6e60bd89710a46 0xfc17187890f99 0x6041ee85450b4a 0x65c3e48f030dbe)) (q (w 0x63c02082ad01a2 0x25c4293852b001e 0x148c014801f0122 0xbc0bd86a51eae) (w 0x53c2a2400f821e 0x7d40f982490302 0x5ec4b88523046e 0x148c11b809b01a2)))) (q (q (q (w 0x14ac38287c88083 0x5ec0cbc5230a4e 0x6040a788188397 0x34404581cb046a) (w 0x5ec4b885230a4e 0x22e02081f303ea 0x4ca0e5c045025d 0x8d43eb8da3137e)) (q (w 0x104045809b03b7 0x14ac0078219031e 0x149c01480910a46 0xbc3528f5702f6) (w 0x4bc66a400f821e 0x17402c80610302 0x3e0b4800e8083 0x22e4de81cf042d))) (q (q (w 0x1a9414c84750c49 0x5a61568644821f 0xa4c30f41dd8122 0x1a9406b81dd0413) (w 0x1a9410441dd801e 0x5a60488169001e 0x53c2d281cb13ad 0x5340e7812e8413)) (q (w 0x10411a89d70426 0x68410481811b6a 0x67a104c17b0082 0x6b45e881b91e06) (w 0x14ac0c782090f92 0xa400f89710a4e 0x3c017817b0a46 0x2440b480d103ba)))))) (q (q (q (q (q (w 0x1c120cfc6a51eae 0x5340f981fb12ee 0x8243e481ad17a2 0x28440c7817b0082) (w 0x5a4068819f0fae 0x25c4291852b03ba 0x149c014801f0122 0xbc0bd86a51eae)) (q (w 0x17e43824041801e 0x7ac0f787c910b2 0x6843da801303e2 0xb54181800912f6) (w 0x6b2009c18f02f6 0x4c0948b9b09de 0x1a54322818f0cd2 0x43c0208a6704da))) (q (q (w 0x1a947ab802f001e 0x24429185270a56 0x35a007c029003e 0x1241d0401395ee) (w 0x1400380808053 0x3c00f889a805f 0x10604d8690801f 0x2ac200fc01f1759)) (q (w 0x1fea048cecf148a 0x28c2087c1510296 0x18bc3ae809108d2 0x3cd2007c00f12e2) (w 0xdac20b41698d4a 0x17e42fe85d313a6 0x3e007801e833f 0x7e0948b9b03b1)))) (q (q (q (w 0x6b60688181029d 0xe041768325149d 0x2004493878709ce 0x6e641388710ff2) (w 0xe0448f86990a6d 0x1f6c6d187d503b3 0x8d43eb89bf0fa2 0x129c0d641dd831e)) (q (w 0xe6c19d833f141e 0x156c771801f009a 0x18f411a81f503ba 0x149c2958d65100e) (w 0x9b4138818f0a46 0x25c40078611134e 0x2a0c35282dd021a 0x156c33082bc803f))) (q (q (w 0x1f24291809b04da 0x39d20eec00f003e 0x26fc3e887d503b2 0x1c120ecc6910fae) (w 0x149c29181d90026 0x3cc450840138a56 0x148c0ec801302a2 0x148c3eb852b0a4e)) (q (w 0xaf412387528027 0x4c55785830932 0x26c3e481dd0aba 0xb740868a83003e) (w 0x269c136818f0a46 0x1a944b8800f0c22 0x7e46f89448027 0x1f747118c051bb9))))) (q (q (q (q (w 0x1f443ea8e75123e 0x76629185270a56 0x5445088f310d21 0x7c3eb852303b2) (w 0x7c44d7855d0136 0x4c0e381d5039a 0x9b40c785550a46 0x25c40078611134e)) (q (w 0x6e43eb40138d4a 0xeec449866f003f 0x15ac00486bf0836 0x275c1088029002e) (w 0x155429580d70136 0x33b4167826d04e2 0x269c29381fb03f2 0xc0c35289710c22))) (q (q (w 0x148c0c7801305f2 0xefa0dcc00f0aba 0x6e42fd85f90fd2 0x7ec67682cf0aba) (w 0x1a944b88611134e 0x63c00982f90606 0xefa0dcc523001e 0x33b40dc855b02e6)) (q (w 0x269c00982f90606 0x148c352861104da 0x4e007818f12e2 0x6e624084a701ad) (w 0xcfc310835f0c8a 0xe6c71384370676 0x26145cd804d0012 0x7542ad82d90606)))) (q (q (q (w 0xcc293852b0d4a 0x63c00987c712e2 0x15bc0dc41d9801e 0x389c0f984370422) (w 0x73427782d90012 0x7642ae86a502fe 0x4c3e385271736 0xfba0bfc00f031e)) (q (w 0x107404d89af0ea6 0x16e4256880905b2 0x6e63528f010b06 0xc0c16c81cd032d) (w 0x14ac35281b902fe 0x63c00980330a46 0x3c0ec855d12e2 0x19ac23486208067))) (q (q (w 0x2bdc6c7417f8d4a 0x19bc094842b0b12 0x25c42918adf0c42 0xe84403855d0f8e) (w 0x7c4293852b128e 0x5fc17c82d903de 0x214463941978d4a 0x6e635284810aee)) (q (w 0x6e41ad890701ad 0x5fc0cb860f0cd2 0xb640f889af11be 0xcc40382f90136) (w 0x4c3e385230d4a 0x3c0ec855d031e 0xbe441282d88067 0x1d4784417f8d4a)))))))) (q (q (q (q (q (q (q (w 0x3b1c5088da30136 0x65e3e3815102fe 0x148c0cb80331289 0x148c3eb818f0026) (w 0x241c2f383be8067 0x148c35280330a66 0x63c00985270f8e 0x4e00781d90aba)) (q (w 0x1a94234849b15fd 0x5ec42d80d68067 0x388c0e3813c832f 0x1c944ac87751a32) (w 0x1dec1c083e70a6e 0x1f443ea8e75123e 0x65c1868311027b 0x148c293852b0aba))) (q (q (w 0x3c0c782330aaa 0x5ce2ad8172832f 0x8cc0b981970fad 0x5ec007818f0a46) (w 0x72471187d0832f 0x4541b284468373 0x1fcc58c853709ca 0x1f443f1891f1e36)) (q (w 0x6e43a2871f11e6 0x18043e687db0fae 0x226a08ac5550faa 0x1f2408a855b02f6) (w 0x148c293852b032e 0x1020cbc013001e 0x1060a88af71262 0x1c42b786e70011)))) (q (q (q (w 0x275c0d78211002e 0x5ec15c809b0066 0x3374122833503da 0x65c0a885230082) (w 0x10406b800f031e 0x65e0c78523032e 0x1f5c73a8d5d0fb9 0x120424387d10faa)) (q (w 0x19c2b5856f0bf2 0x26c35b81af0422 0xcd40f681fb01ae 0x1043dc8cdd048a) (w 0x148c293852b02a2 0x2ec007861b031e 0x65c0bd801304e6 0x1ba438f8f1a8083))) (q (q (w 0x26c3b1823302e6 0x1f3406b87af0ebe 0x14ac3dc87d50fc6 0x3c0c785230a4e) (w 0x65c12e817b0026 0x1f242db8114835f 0x7f403082130736 0x534017833303de)) (q (w 0x6bc1868af70292 0x1c05f80b70082 0x14ac352819704e6 0x63c4b885230a4e) (w 0x1060bd8013001e 0x4241a780f90901 0x18d42ae83410582 0x3b3c2e785d90c1e))))) (q (q (q (q (w 0xc3c48d86a10d3e 0x25c4352817b0082 0x2ac2020c00f031e 0x1172030cecf03f6) (w 0x1fec108856b0bf2 0x157418a81ed03f6 0x3d40a6845c816f 0x1c4087841b06fa)) (q (w 0x120406d8009164e 0x84c2b5856f034a 0x183c31a88930682 0x17646e281fd1baa) (w 0x2dc350869f0baa 0x26c020852b0d4a 0x157400985270a46 0x33244b8800f031e))) (q (q (w 0x2de0c789710d4a 0x42610c823703b5 0x52a08ac13d0fad 0x59c02e80b51e7a) (w 0x11742568944827b 0x155408a813b027a 0x4f20cbc1090aba 0x65c6d187fb0276)) (q (w 0x2dc084855d12e2 0x63c00980410136 0x14ac2938523001e 0x3dc59385a4827b) (w 0x183c24080db01f2 0x3c4b884a70cde 0x148c04d80410026 0x15ac2b785f9003e)))) (q (q (q (w 0x7b40fd831b0422 0x157405b8109027a 0x63c2aa85270a56 0x26c0208013001e) (w 0x156c44d401f8a46 0x7e007801f016f 0x157207bc109031d 0x3dc0b9813d822a)) (q (w 0x4f207bc6910aaa 0x3a5209ec6910aaa 0x53c13981ad08be 0x7cc12b82b5016a) (w 0x226c2ad813d03ea 0x1a9407b87c91a5e 0x63c4b885270a56 0x7c0c08013001e))) (q (q (w 0x1e6207bc5230082 0x247c3e687cf14f6 0x16f409ec7d70fc6 0x7c02080130a46) (w 0x25405a41978a4e 0x32bc54a81ed0012 0x17ec02e856b0fd2 0x157409d82b50bf2)) (q (w 0x20ac09e4095846a 0x2c5c1e1413d8fc6 0x25409e41a58b42 0x4c4b88523032e) (w 0x8d40b9801f0082 0x149c00780f7031e 0x1cdc09e40958a56 0x25403382150ad6)))))) (q (q (q (q (q (w 0x4c00f80410a46 0x63c11a81730aba 0x256007852701ee 0x4dc3ee84ad1135) (w 0x247c3e78799128a 0x2543e487d70fa2 0x63c293852b01ee 0x7e2918041003e)) (q (w 0x25c400f80611289 0x184501401f831e 0x724711409592e2 0x1f443ea87cd1cea) (w 0x1f3c5a587e281ef 0x307c3bd41378f9a 0x4dc1ee89c107ce 0x15743e887d7123e))) (q (q (w 0x2542918c8f0a56 0x2fec3f041378a4e 0xba41768c290fba 0x1f343e787991cea) (w 0x1f543eb87e3123e 0x4dc09ecc8f0fa2 0x148c293852b012a 0x1d40878114812b)) (q (w 0x84400481ef03da 0x72c34d8109152a 0x24d4045861104de 0x1a942ad8e970346) (w 0x15544b885270a56 0x22e07085230136 0x1914019833d14ed 0x10dc1378621055a)))) (q (q (q (w 0x22c070852b0d4a 0x4c020801f012a 0x23da019c00f031e 0x3da43ee4109846a) (w 0x4ce09981158f9e 0x15740b08da3137e 0x7c04a809b0116 0x63c29180130082)) (q (w 0x1a942958527001e 0x42470e8210826f 0x9bc3eb8137046a 0x26c045855d03a2) (w 0x63c02080950a46 0x5ce009800f003e 0x2408481370fad 0x26c0b98d950066))) (q (q (w 0x254045855d0a46 0x63c0098041003e 0x3f43884033801e 0x2404080c501fe) (w 0x7cc4eb88d5079a 0x183c09586a11b2a 0x2f045ed85cf0c22 0x22c2ae80330436)) (q (w 0x7c04a809b01c2 0x1a940c780130082 0x25c429185270a56 0x224c5534013801e) (w 0xce24c8238803f 0x39e2020c0b7001d 0x156c5d6408b8312 0x4c020808b001e))))) (q (q (q (q (w 0x1bbc3ba80f68083 0x1c1434f82e30652 0xf147a285388117 0x1bdc033895911e6) (w 0x4e419480a30dde 0x1184171831700a6 0x67c34f83dd083a 0x2404587030bfa)) (q (w 0x15dc1a1846f06b6 0x70c0e087d702ae 0x9bc32587c90556 0xa6c50f86110c36) (w 0x149c29586a50376 0x6740c4855512e2 0x323c00780410aba 0x22e29180130552))) (q (q (w 0x11e404ac1c30aed 0x1574009819d0116 0x3da045c00f0082 0x323c2aa87dd0c52) (w 0x104007855d0a46 0x2de3e7852b0a4e 0x4c05b8de10f91 0x378404d40b78082)) (q (w 0x1040098523016e 0x3de0458944816f 0x3dc00982bb01ad 0x25641e282f081fb) (w 0x23aa07fc6ef0df2 0x205c410882305da 0xf7407f83291036 0x81c02f82e30776)))) (q (q (q (w 0x15544b886a501fa 0xd3c1a08343058a 0x148c15d8c8f0066 0x1774293802900ce) (w 0x1844313818912be 0x2041c1846f1462 0x3a1c29581bb152a 0x3dc2c58e57016e)) (q (w 0x1042ae80130332 0x2c5c1e34029801e 0x20bc42b8e831c46 0x71c03380291092) (w 0xe0c1a18d811d0e 0x149c295819901ee 0x157400985550a46 0xa605b800f0082))) (q (q (w 0x35c38283070a61 0x14ac35283e5044a 0x148c64787d70f9e 0x2dc02087dd0a4e) (w 0x148c014809b0f92 0x3c42014c52b0fa2 0x1a941838b210c22 0x247c1278038816f)) (q (w 0x35c09880b70e06 0x149c3ea87d71cea 0x26c647818912e2 0x3c2ae8029030e) (w 0xb1429180130082 0x1e746a48c148073 0xa44b889450066 0x3c2ae808b0026))))))) (q (q (q (q (q (q (w 0x14ac01c813d0082 0x61c291809b0a4e 0x104007855d0052 0x3e29587d10026) (w 0xadc014c17b1289 0x1f8a007c00f0026 0x1f5c73a87dd05da 0x3c5a009c7d10faa)) (q (w 0x8c4d6403382f6 0x25c417f8207029e 0x3c06585230136 0xac44a2403982ce) (w 0x2dfc0b44041801e 0x22e1338289050a 0x251205bc0db0189 0x3de06b800f0566))) (q (q (w 0x53207ec6371891 0x52201ec03d0396 0x9f4007403f807e 0x1f645fd801281ff) (w 0x1f344a282e90cae 0x4e48f87e30f96 0x10843a18f170fb5 0x25146668b530aaa)) (q (w 0x4c17f82d9038e 0x1f443ea87cf123e 0x148c293852b0d4a 0x3dc07e80411b5e) (w 0x3fc3528971001e 0x3fc14486208027 0xfa07fc6a5001e 0x11d421b8039050a)))) (q (q (q (w 0x368c64780cb01fe 0x10407b801302a2 0x3c4b885230a4e 0x1aa42998bac8027) (w 0x3c00982850542 0xe409e8bac8073 0x5ec29185270a56 0xa1434f82a1053e)) (q (w 0x25c400780130512 0x3c14f80d70d4a 0x17bc6e3400f8026 0x39414c8ad3152a) (w 0xe61748a788027 0x1062d88dc50b75 0x152206bc3fb1ef5 0x1c8465c803118d2))) (q (q (w 0x160c292840110ee 0x115443d8c6e81ef 0x4261cb8b7a81ff 0x4ae2e789851aad) (w 0x4c62ad8aa10081 0x2eba09bc23d1df5 0xe5c4e34139871a 0x3c48784330df6)) (q (w 0x20d40c98862829b 0x27147a889f882af 0x48c47141698692 0x3b6420788a282e7) (w 0x3b341638758830f 0x65e292874b1d62 0x6663b986f9064d 0x21820cfc0c70e01))))) (q (q (q (q (w 0x27f42018dbf0826 0x5e20d6cb03131e 0x328c5108b43055a 0x5ec352866d0542) (w 0x15247bc8cd2835f 0x1a940d78a010682 0xbda0d7c55d0fb2 0x127c12641438286)) (q (w 0x6e635288f10a9e 0x97437786e51dc9 0x37240d7832b0f92 0x1f6c2fd85f70432) (w 0x50c15081b902a2 0x19f43e682e90d4a 0x24ac3ef86710fc6 0x6be44d817b0f9e))) (q (q (w 0x29540dcca991a79 0xe944fa41d98be2 0x175c36f844f1ef2 0x355409a818f1532) (w 0x19c415081af03b2 0x50c49587df0cfa 0x4d644d855d0d4a 0x12bc62186930a91)) (q (w 0x1a9419d833d19ee 0x6be150892c8287 0x225446087c91b92 0x19c10c8bcb0dde) (w 0x1224106825283b3 0xc8c0ec87cd1b72 0x76604c87e30b06 0x24c0ec89cf0f9d)))) (q (q (q (w 0x2a642a783d702a2 0x16e404c8a4b187a 0x4d4528858315ae 0x4d635287db0286) (w 0x2a640a1ce791259 0x2b5c2dc80991496 0x29520edcd3d03b3 0x76a0eec5f70d26)) (q (w 0x6e40ee858d1072 0x1a1209ac13503b2 0x19ac31141b9801a 0x7663528c3704de) (w 0x1dec6d181c91df1 0x19c5f389a50f92 0x76474541db8f9e 0x10dc3c1855d0c4a))) (q (q (w 0x7660078c3704de 0x3d544f48ca10a95 0x57c3cc8e610942 0x76c4dc8151022e) (w 0x1f243bd81c90446 0x3c0338be7134a 0x39844f441db8646 0x1dec08b815f1942)) (q (w 0x1f8c2ae889083bb 0x6543f0868d0ac6 0x97c0c182e504f2 0x435686dd0d96) (w 0xb24166825d015e 0x1bc400586e51272 0xcac4dc86d30dde 0x1f6c30081c90446)))))) (q (q (q (q (q (w 0x1cc4009882a8003 0x86401c86391ef2 0x1f8c1a0855d140e 0xe2c1aa83490426) (w 0xf5c1ec8c2b103e 0x1dec0ee80010f92 0x7640ed828d001e 0x627180370fb6)) (q (w 0x39d43c181db1839 0x1f3c24f8497175a 0x3c52c87cd02f6 0x4b47a889128027) (w 0xde1aa8ad5089e 0x3d7c1da8dcd0001 0xd2448a8ca10682 0x1f340bd87cf0e1a))) (q (q (w 0x221c096803714b2 0x2402489a517ce 0x60078c3708ca 0xf5c1ec83a913e1) (w 0x20c1c12d001e 0x3c5c5d6849f12e6 0x3d7c0ed41dd84d2 0x29640ec87cf0f9a)) (q (w 0x76e3ed800f02f6 0x127c3ec80370639 0x76c3e589450cae 0x3c650891503ba) (w 0x60a0f6ca0b001a 0x281c56a41fd92e6 0x27bc1ec83fb10f6 0x3c0fe8bad06aa)))) (q (q (q (w 0x195c00087ca83fb 0x12746318aeb0fb2 0x7b419d833d07f6 0x3db2000c1fd03ba) (w 0x263c313817b02a2 0x2eb432b866f0f96 0xdbc43c87af0fb2 0x13ec3f1849d1cfe)) (q (w 0x13e450584f709ea 0x62718001001a 0x1f3c3d78155148d 0x1cd41f083c083bb) (w 0x12f42ac84670846 0x13ec3ea8381127a 0x2564484877503ba 0x2d243b987690df2))) (q (q (w 0x257c33787e30c4e 0x18041b182ad0b12 0x5ec73a865509c6 0x434136832083bb) (w 0x2c6c2b387cd0842 0xe042df82f515e6 0x32843ea87e30f5e 0x1f3c2718a0b122a)) (q (w 0x12bc0ee41ed82f6 0x5520eece7503da 0x54408b8197832e 0x1ebc4c6829d0f92) (w 0x245465087d50fc6 0x221452c80311416 0x5ec3e781dd0fa2 0x34f4496894104d2))))) (q (q (q (q (w 0x63ee80010fa6 0x415084b91539 0x160c07f8bb883bb 0x1f345f587da83db) (w 0x242449c860713ca 0xca437786f10dca 0x361c29182ad02aa 0x7743ef81ed0fba)) (q (w 0xbd450587d509c6 0x32843d7817b0f9e 0x31620eec9150fc6 0x340098bb3006e) (w 0x23fc3ef8941001e 0x5ec3e782f503ba 0x1ebc48a87e31416 0x26dc62940139942))) (q (q (w 0x251407f866f001a 0x282c0008a27125a 0x12cc75840378026 0x45e0a8811702aa) (w 0x4e00980371bbd 0xde24f88f10075 0x31ec01dc0131de9 0x91c3e741dd8a7e)) (q (w 0x18cc70085ff031e 0x226a0fec6270cd2 0x2bf4006818303b6 0xd041da826b03fa) (w 0x7742ae8135145a 0x282c27181510a8e 0x32843d789150fc6 0x34f209ac03b0026)))) (q (q (q (w 0x2eb40098135006e 0x4e01d80010026 0x1dfc3c681930f09 0xdd42fa8596806f) (w 0x5e41568dde826b 0x2af44bc41838142 0x19a447241938876 0xfd419d85610326)) (q (w 0x95c0c6833f0c82 0xbc4808db28327 0x15e410b801906ba 0x332c5a78d8683bb) (w 0x64c1f7813503ba 0x7ac0c4818302d6 0xcfc320833b0ac2 0x28412b83f5031a))) (q (q (w 0x19c4351854d0cea 0x1a8433986a50a92 0x1f5209ac1f303ee 0x1f340c1c7db08b6) (w 0x8cc3e48d2f0fa2 0x1fd410c83f5026a 0x2841ee86730cea 0x1a8435285490a9a)) (q (w 0x228209ac1f303ee 0x64e0c483751836 0x7dc35086711bbd 0x2e444bc41dd83e6) (w 0x1ce443341eb8682 0x5ec12b88e503d6 0x1a8c09a819303ba 0x19c433985610cea))))))))) (q (q (q (q (q (q (q (q (w 0x1a942a4854d0142 0x4d60f981f70d42 0xd0c0c88d2f0d75 0x1f2443385710ae6) (w 0x17d411b84010e72 0x158410c81351be2 0x2841ee86710ce6 0x1a8435285490a9a)) (q (w 0x2482050c1f303ee 0x285a09ac50b0a0e 0x1f7a0c9c1f303ee 0x64c3e941dd9aae) (w 0x24541a78ef48327 0x355c0c98523169e 0x13e428381f303ee 0xb9c3d740a18142))) (q (q (w 0x7ae143810a8327 0x148c00081b31281 0x6ce29187d31bd2 0x148c0fec17b1259) (w 0x8263178a30840f 0xaac106c285031d 0x24b44a08ecf00c2 0x6ce29181b31b0e)) (q (w 0x83e3ec85231a7d 0x37a2109c0490775 0xaac496421b9d9e 0x25211fc5230473) (w 0x3e042f54095833a 0x91e29188be833b 0x1a9a126c3e90f75 0x99e33b825f8366)))) (q (q (q (w 0x244c1ec804918b1 0x7bc4bd4269914a 0x27ac00641f983f2 0x140078cf484d7) (w 0x9ce3008bba84e3 0x9de46f83b114a1 0x23e43ed80330f9d 0xbbc27983f31376)) (q (w 0x22469687e30fba 0x3b3a044c7d70f5e 0x2e449a41c5838a 0x19e471e427984de) (w 0x126c23f42918ab6 0x2b2a14cc00f0856 0x72414742af927e 0x149c2198b36851f))) (q (q (w 0xae61638a0a856b 0x1f620e2c0610389 0x1fc215dc3e905e6 0x71c2db8d4f0cb2) (w 0x1d344978959040a 0x37e41a042058eae 0x5ec3e742c1995a 0xb560bd8c8e859f)) (q (w 0x22c142833f1dfd 0x3a1c21e844f08a6 0x19f44f18d7112ae 0x1f40bd8a5904da) (w 0x22e0d08f05039a 0x1f404582891d0d 0x3484053408b8342 0x15845558978814f))))) (q (q (q (q (w 0xb9652c8d8685c3 0xdd41a642ed8a52 0x368a178c0030676 0x3dcc3bd42f382f6) (w 0xb8650f82e085ef 0x211c17dce2d12f1 0xc00282e1034e 0xb8617286a505da)) (q (w 0x27142ae8ae912f1 0x34840f885fb11be 0x1f1c713830305b2 0x21bc150818f1d0e) (w 0xc17080150036 0xb9415582ed0d4a 0x8540e6825a83e3 0x5ec03e81a11e0a))) (q (q (w 0x142ae82fa84b7 0xc0c0a742e18d4a 0x10f40c584531c4e 0x9b40fc8a1f0f8e) (w 0x19a42b08e7913c6 0xb840d38c551556 0x7c412d809b0302 0xc002817b0556)) (q (w 0x62e172852505da 0x5ec1ac80951afd 0x149404d86a50006 0x62c172887f03e3) (w 0x2aac045856084b7 0x140c5825b10fe 0x70c5f7408b85da 0x35ec422418b8536)))) (q (q (q (w 0xd646bd895a84b7 0xb86172808b034e 0x3a243e383030251 0x25e413682a1031e) (w 0x2eb400280030556 0xbb4172808b05c2 0x101404a88a08117 0x22c43f835918aa)) (q (w 0x262c12d81f0812b 0x21fc0d38359012a 0x166a04ac08b00ee 0x315443f41f185e2) (w 0x39247858b6d03e2 0x22c03b80950342 0x7c6156809585da 0x61a12dc26d12f1))) (q (q (w 0x54416a81550a4a 0x3adc4bc42e182f6 0xc0c16c81d50aba 0x1435287c70252) (w 0x96c17282ed0006 0x25415582a1031e 0x29645f5856084b7 0x9443d4853885cb)) (q (w 0x236405383dd0f02 0x1cbc3ab82d903aa 0x1f1c71382a50606 0xc0bd829b0022) (w 0x149431586a50f92 0x160c3348e7905ca 0x69c62a8aab0af6 0x1dc17682e104b6)))))) (q (q (q (q (q (w 0x7c60f880950116 0x68410a82a11d39 0x22c03b809503e2 0x22c6c1818e8117) (w 0x25603e81a10006 0x2540df8c551a79 0xa8403e81a1042a 0x7c61d48a88812b)) (q (w 0x7c212dc38914e9 0xe1443441f1875e 0x1df432a88551016 0x3152152c7d31082) (w 0x2f1c3f142d98b06 0xff4436821a85c3 0x86e1de87d302f6 0x1f7410d82e10f99))) (q (q (w 0xcb4194821905c6 0x1f2404582cf1172 0xb643ee421b812a 0xb962948e1685c3) (w 0x37bc5c242ed9b0e 0x15844e6801505da 0x2aac1ac852905ca 0x2e12172cc5505b2)) (q (w 0xc2958a35133e 0x37bc62a42f1834e 0x15ec59942fb85b2 0x89415682d518aa) (w 0xbc404a87c9059e 0x1844b3430585b2 0x15ec1ea839f0752 0x31541ac81a71af6)))) (q (q (q (w 0x22e437a89811cf2 0xc167830507ba 0xab416a80950f92 0xc1616c82e505e2) (w 0x225418280671185 0x22c11288b90dde 0xd640d38d7b059e 0xab416a80950f92)) (q (w 0xc1617082d905e2 0x14942a481f115d9 0x54459982e083e3 0x1fac03185090a9a) (w 0xf6c03e81e704ae 0x4b41fa8933073e 0x63c0f883dd0806 0xbec18285250542))) (q (q (w 0xd640d3817b1af6 0xb3c62a857b0b16 0xb94178808b0006 0xbc43e98de905b2) (w 0x79e69e806385b2 0x1f620f8c0051b51 0x127c232425780c6 0x51c0ed42d983ce)) (q (w 0x29641508bd101a2 0xeac1d68c571562 0x281c0c083871882 0x2a245d784a70946) (w 0x27fc67f8c951392 0x14ac23280e506ae 0xb640bd800503ce 0xfdc5d7846483b7))))) (q (q (q (q (w 0x1be410d41e783b6 0x79c15682d50e5e 0x19543d2421b85b2 0x3cb410d85390916) (w 0x1f4c0ed83dd00c6 0xb640f382ad05aa 0x1f4c15687ac83b7 0x79e031848708ca)) (q (w 0x76c3f58c470a71 0x1f4c23284870402 0x76c44e82570caa 0x2ebc45687b68437) (w 0x3941ab8cff1e92 0x25e410d807708ca 0x16ac3cb425780c6 0x18443482a50fe6))) (q (q (w 0x14e429a83dd09c6 0x1bdc0c781e711e6 0x21043e988b90caa 0x18c0ed82d90116) (w 0xaac150821b00ee 0x33fc4d5406384ae 0x18e10d806301ca 0x25fc010809f07b1)) (q (w 0x14ac23280e506ae 0x1f40d08215012a 0x1f5a03ec1db05b2 0x1f43e482d900c6) (w 0xab416a4063859e 0x272031c2d900c6 0x22b4066810b08aa 0x301c02e81f3014a)))) (q (q (q (w 0x8c3fd829f09e2 0x5ec0a882f300ee 0xc604407d81ba 0x2561128c4c8117) (w 0x3aa203ec07d05a9 0x2f434a409d8a52 0x9b451c8eb70182 0xe5461585b6813f)) (q (w 0x2f405c84e083b7 0x5444c985508173 0x554250852310ca 0x5ec0aa80e10ff6) (w 0x15c615805083cf 0x15e0398a650716 0x86e29082c70999 0x70e2b981c31c29))) (q (q (w 0x95e45c88f51bf9 0x9b62a78a530a99 0x1e2a152cf670fb9 0x2eba16ac3dd1532) (w 0x26cc5a842d9987e 0x3c577834106d6 0x2abc4af8341182e 0x160c13b8baf15ea)) (q (w 0x3dd430586a685c3 0x6ec63d818f046e 0x160c5578a1512be 0x1f4c607813c85cb) (w 0xb1432987df0cb2 0xbc415882ae85e3 0xb64253849f0ab6 0x12642c180ff182a))))))) (q (q (q (q (q (q (w 0x3c17082e50946 0x19643e986530fbe 0x2e8c2b942af851a 0x1f7c1708583055e) (w 0xa3432c87d30ca6 0x15c42358622855f 0xbce0078f4c85e3 0xbcc310867b0279)) (q (w 0x3054319827d05e2 0x8dc12080ff031e 0x126416c82af047a 0xb9424f84a3094e) (w 0x1f4c007858305c2 0x194c3ef828d0cb2 0x198c1a040ff858a 0x3dc46fc8758827b))) (q (q (w 0xd5400783d304d2 0x21ec7b24241801a 0xabe0068241138a 0x3fe32680ff0fc1) (w 0x352a16cc49f0aa1 0x19e475640ff81fe 0x17ec10581e085c3 0xb841c485c9037a)) (q (w 0x36120dec3f70cf2 0x3c24f8a1d081a 0xcf424c8d8483c3 0x3dfc547420b801e) (w 0x21cc118879485c3 0x4f2118cbc7065a 0xf2c23d413d86aa 0xb960078baf0682)))) (q (q (q (w 0x34da178c2631d6d 0xc1c4bd42f38e12 0x6b60b781ac85f7 0x89e113894909a5) (w 0x3b2427b8ed51415 0x124c24a43058a42 0x1a94633430d82c6 0xc4613e8934861f)) (q (w 0xc6e1ed804f0da1 0xd84355804f19f9 0xc862c18eaa863f 0x22191c1a317ad) (w 0xfd462040b98172 0x364501432593fa 0x3660bd81e50012 0xb820f2c2f30c7d))) (q (q (w 0x1bf42a48df10856 0xcf40b442e18a46 0xbce1aa826882d3 0x4d60e2813512bd) (w 0x1532193ce7f1415 0x197c2f443318a1e 0x66437a868b1302 0xc9c00641998656)) (q (w 0x3d741f18418864f 0x1f7a199c3af0a46 0x3ce43d143459af6 0xd5e4ca87de869b) (w 0xd8e15b8af71b35 0x221bdc70f0789 0x287476c40218042 0x1ac0ab437d8a12))))) (q (q (q (q (w 0x1ae1de87fd0f22 0x3b120abc67d0fbd 0x23f469a438389f2 0xe6668787de872f) (w 0x165a1cdc55b1cc5 0xdbc50543a58ab6 0x23a43ef436f801a 0x9c613887de8757)) (q (w 0x3ac410d800d1d99 0x5446ed85230942 0x5f62dc817c8437 0x1fec0aa821b10c9) (w 0xeb616789288437 0x1f4c3ea829d0fc5 0x3c10d83b58f5e 0x1f221dcc1b30a42))) (q (q (w 0x4dc3e443bf8daa 0xf16007892c8787 0x14bc7a183630d21 0xf121e5ca11078f) (w 0x36fa1e2c3cb055a 0x1a940988a0f0c62 0x20fa098c40f0826 0xf2e29185250f4e)) (q (w 0x1f3c3f188c90f99 0xab4291892c87c3 0xdc15d806a87c7 0xde3e48d2f0dc2) (w 0x1d6c2b582111d79 0x2bdc79883351aa2 0xf8c2a182bd048a 0x103c507866f0366)))) (q (q (q (w 0x1484518818f0826 0x8940ce406b8a82 0x1f3c3f187dd1056 0x7cc3ad891d0f92) (w 0x15041ee81b305c6 0x1be41f0419d82f6 0x5ec0d982510eae 0x265c10c87c90fba)) (q (w 0x72c0978bd100aa 0x14840ce80b50296 0xf8c2a1853d07ba 0x15ec209840f141e) (w 0xee402e85410cde 0x114c0a7405582f6 0x17402a830313c6 0x63c035817b0772))) (q (q (w 0x150c29e86311462 0xd202acdbf0a82 0x18c45188a0f0736 0x10c1a08003009e) (w 0x1540988e0d079a 0x1a94209840f0812 0x150c0d985210a4a 0x4ba01ac3e30a82)) (q (w 0x2d40ff814b03ae 0x7bc02c811080ab 0xf241dc8e8900aa 0x17d42e5883f02f6) (w 0x14f429282831626 0x63c33780350a86 0x1a9429085231462 0x28741d240598a82)))))) (q (q (q (q (q (w 0x28c41ba805915fa 0x148c29086a50cde 0xcd41dc40598a82 0x1744771898500aa) (w 0x1a941d883a70766 0x1562a1853d0a42 0x1ae18182f90771 0x287420c8c33041d)) (q (w 0x156318852500aa 0x1094032800701a1 0x2212032cb350766 0xbc6c588b3006e) (w 0x35f40dd83dd0a4a 0xde29187d3036e 0xb4c2db8a1d130d 0x14943528e0d19aa))) (q (q (w 0x150c29e81b30a42 0x47c6c58f268223 0x4c60d986a503be 0xaac01b80d10221) (w 0xf8c03283190262 0xadc1dc81b30a7a 0x1540c781bb0a86 0x1643188669006a)) (q (w 0x1f641cb86d6806f 0x71c3e481411a5e 0xec444285b7129e 0x4c47068037080e) (w 0x35f43e980650632 0xadc0db81bb0772 0x18c43348055031e 0x148429286a500b2)))) (q (q (q (w 0x14f41ee81b30a46 0xde01a83e30a86 0x2cd202ac23f031d 0x7e42ae8ebb0506) (w 0x1a941dc82bd013e 0x14f429185210a4a 0xdc01a83e30a86 0x16602a806b0312)) (q (w 0x15041e586110cdd 0x1f7410285ec80cb 0x19448c8d2f0af6 0x1f4c10c82330f92) (w 0x5ec58e817f066a 0x1a9402a806b00b2 0x150c1ee81b30a46 0x148401b82a7006a))) (q (q (w 0x2c4c69e40558a4a 0x148c01a85250506 0x1f340af82a480b3 0x1e643e787e30ef6) (w 0x16450e87db00cb 0xd41f183dd040e 0x1f9402a81b3006e 0x25c0608020806b)) (q (w 0x15ac2b48053011a 0x187c310814f0292 0x150c29e86a50772 0xac42098a0f1bd2) (w 0x1f4c142828704fa 0xf8c29182a1010a 0xd4144866f06ea 0xee46f440218a82))))) (q (q (q (q (w 0x149420c83b3029e 0xa1c15885430a7a 0xdd429187d3050a 0x150401a82890cde) (w 0x2abc41f40218042 0xd414482a10042 0x1f8a010c5410a46 0x7cc59a40359056)) (q (w 0x844a0403783ea 0x8412340558a46 0x16637587c88043 0x38aa035cf2910fd) (w 0x1c4536408d846e 0x14a45cc84da812f 0x19ec3ef40d18726 0x4c613187de8223))) (q (q (w 0x1f7a0a0c6230fbd 0x156c3ef415f8cf2 0x676300864082ff 0x15820ebc8c50fbd) (w 0x186c3ef41ef8c02 0x7fe30a87de83f3 0x1f7a102c6170fbd 0x180422042078c1e)) (q (w 0x91633887de847f 0x1f7a123c42b0fbd 0x180422142518862 0xa0e21c87de84c7) (w 0x1a12152c4370fbd 0x18c43ef42a78c02 0x9be13787de8563 0x157a15dc9eb0fbd)))) (q (q (q (w 0x29bc3ef42bd8c02 0xbe652d87de85a7 0x1f7a1cbca1f0fbd 0x18045a7439b961e) (w 0xf2657a87de874b 0x1f7a1e5c88f0fbd 0x18045dc43cd945e 0xf8e3008b9287c3)) (q (w 0x2f4a1f7c5010fbd 0x18045c844058c02 0x103661b87de880f 0x2b0a20bcca70fbd) (w 0x2f243ef44198c02 0x107667c87de8837 0x2822211c601174d 0x18045db44258c02))) (q (q (w 0x10ae44887de884f 0x1f7a218ca8b0fbd 0x31ec3ef44339386 0x10e667987de886f) (w 0x1f7a21dce7b0fbd 0x39fc3ef4441981e 0x111e63887de8887 0x1f7a224cecf0fbd)) (q (w 0x3b4c3ef4453954a 0x11a6300897888cf 0x219a237c7790fbd 0x25f43ef44738c02) (w 0x11e667087de88eb 0xc22240c6011a19 0x180469943098c02 0x10fe300843e8913)))))))) (q (q (q (q (q (q (w 0x1f7a249ce3d0fbd 0x14cc3ef400d801a 0x10be21787de892b 0x1f7a256c90f0fbd) (w 0x180471c44b590f2 0xe76300839c899b 0x1f7a269ca230fbd 0x1d743ef44db8eca)) (q (w 0x13be4af87de89cb 0x176a280cc150fbd 0xb6c3ef45078c02 0x41e08387de85b7) (w 0x1f7a284ca0d0fbd 0x12e43ef45198d3a 0x146e3a087de8973 0x24da298c60118ad))) (q (q (w 0x1ed43ef45338c02 0x14f630089008a77 0x1f7a29fc7830fbd 0x43ef45419872) (w 0x18603087de8003 0x1f7a095c12b0fbd 0x9ac3ef414d829a 0x3f607e87de84d7)) (q (w 0x1f7a048c0910fbd 0x3c3ef42098412 0xee300803a801f 0x1f7a084c1090fbd) (w 0xabc3ef41d983b2 0xbee17d87de855f 0x7b2120c2410fbd 0xbc43ef41ed8c02)))) (q (q (q (w 0xa4614887de85e3 0x1f7a160c2c10fbd 0x7843ef42e585ca 0x7c630081f083c3) (w 0x1f7a2a1c84d0fbd 0x28ac3ef41c5838a 0xa6614c87de8a8b 0x1f7a13cc2790fbd)) (q (w 0x82c3ef41bd837a 0x27e04f87de8417 0x1a215ac2b50fbd 0xb843ef40698c02) (w 0x4d609a87de85c3 0xcca193c3270fbd 0xdbc3ef43338c02 0x5f60be87de86df))) (q (q (w 0x1f7a10dc21b0fbd 0xf143ef43b98772 0xae615c8ecc878b 0x862a680210aa5) (w 0xb322a3cc79047d 0x44c27682ef0b3e 0xbbe5ce87628227 0x2aba2a5c04b1df9)) (q (w 0x19d43ea455b975e 0x2d4097814a8abf 0x58e0b1834c816b 0x2921a6c33b1741) (w 0x311420a45618202 0x290c1a0814d092e 0x12b422186b3074e 0xe9e05f8e44829b))))) (q (q (q (q (w 0xafa2b3c1f30631 0xe0442542bf850a 0x373c4ec45698b7e 0xfec4c7456b82e2) (w 0x5c42b58ca10a1a 0x1bc449c868a8ad7 0x15be27d800c8adb 0x3afa258c4b11941)) (q (w 0x175403081dd03e6 0x16342088bf88ae3 0x73e0e78ea28823 0x15f6124805d0159) (w 0x13ba2c3c17b1b79 0x250c4968baf0b12 0x5ec3e585871a96 0x144628885130682))) (q (q (w 0x323a1b6c36d1a05 0x39aa288c50f0a22 0xec0a9840f131e 0x103e28881510a16) (w 0x103c285cf430fad 0x161c432440f8a22 0x103c0d9880c8a23 0x161c3fd440f8a22)) (q (w 0xe0c429440f881e 0x8946a086f48707 0x2ec22345119d1e 0x44420e83570926) (w 0x10764d886028177 0x9ce5988bb504e5 0x124e7af87b31051 0x3772289c0e503e1)))) (q (q (q (w 0x268c6d1458b89c6 0x15ec2718bfe8b1f 0x227409984ef038a 0x8741238ef70fba) (w 0x11b423b87150c9e 0x1f2411180090092 0x5ec3e7877b02ca 0x252c73487e10fb2)) (q (w 0x34f400a80bd17ce 0x2f46ed80e88b23 0x6441134595802a 0x3ac3f38a3d09c6) (w 0x1f744c483a514ae 0x33640338d11073a 0x1f841aa81650a5e 0xf743bd8e61061a))) (q (q (w 0x1f3c00480491226 0x252c2ca846d0f92 0x2f45f38591002a 0x15ec36c40eb82f6) (w 0x314c36281910fba 0x3ac0f742279a0a 0x398418687e1044e 0x24024891307ba)) (q (w 0x88c2c880150b2a 0x1f243bd817b0f9e 0x3ae03380bd17ce 0x87428d83990265) (w 0x244c1ee80eb0d66 0x5942c8859508da 0x1243bd817b0f9e 0x545f3894b0012)))))) (q (w 0x18c4a040eb817a 0x3a63df80bd01d2 0x2a6400981690001 0x4b4179852b175a) (w 0x2f423280090a56 0x1f6432780e908da 0x11b4295812d05e6 0x16581d2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956496638066),(6,995415378846400626),(7,14967038066),(9,15101305032),(15,64987289796530653948436616),(16,1013430876934422688),(19,65289410570967669760229511),(20,2031809),(23,113259563843727),(24,1121523315909451977),(25,1925313),(26,138554573144173),(27,544757696995631995089851752600),(28,37782916774043986778521632),(29,123709890822259),(30,4462669911486872336897757622165643),(31,544759510679549847462585991314),(32,9224430507025579278504),(42,15101321425),(43,8191291231262745960587),(44,1040455772025577518),(48,1139547609687761010),(49,136903090692231),(50,623994322433396013707347976272),(52,69823768117498631878320243),(53,136355214287062),(62,1008920128266493985),(65,113261375783055),(66,117659959230615),(68,76171182081769100989030417),(69,8634008573885799587975),(70,1085496714558021798),(71,8523413676186657964167),(72,9335174018562608398450),(74,279805884528870633537433624608),(75,61057211016662830317445259),(76,139104932995244),(77,123160269013145),(78,1058466322915647623),(79,75566202636138019198263410),(80,9335174021313803460781),(83,579418808948415062281202778248),(88,7932924208295196278922),(90,544759510679549847462585925770),(91,64987511238522682488291475),(92,8670956116771471442054),(93,8338914727845095194738),(100,64383048328715367900954771),(104,8080619774019407945867),(105,995394484165582994),(107,68010268680584050488115357),(108,614088988509009120326826672262),(116,963886332627050647),(117,63778474760959959321665633),(118,4685689757393953241241532473016346),(123,9187564045425673248975),(125,8486502194534135013582),(126,9335178522162302787698),(127,16173719607),(130,132503030833198),(131,604181540218852525506794217586),(132,8670956121169920614514),(135,67707963330606158870315041),(136,16846119026),(137,940939013525403961419945697309),(138,131954281414705),(139,75263934238194521875161121),(140,11843890687883350868028),(147,102265051635847),(149,76473782584187663464898674),(150,123709286916303),(152,100617462112370),(153,5111761497232619485836955431338016),(154,9335174024612942643314),(155,1121528812326477993),(156,9187537015030876397771),(157,1040428282691068039),(158,69823657405504043890573454),(160,1099002567986659442),(161,16711860396),(166,5132068666847015849806985457942642),(169,85772108693537),(170,105563586494497),(171,16845856882),(172,1491065),(173,267427390608980068933149515790),(174,563003285641371677),(175,16846250098),(176,75566756115023624448368813),(177,1008889885924794401),(178,8301989712302670536855),(180,8892330560856673296523),(185,9224385467180008079517),(187,8302034751047320739985),(189,1581239),(190,75264524642104469267742834),(191,129208120270962),(193,579421827794561834545716781070),(195,9187491980680044454033),(197,8597025012095827361942),(201,85766269542459),(203,557135586673924122975054995489),(204,309521583996838996413585424416),(206,1117027411990839411),(207,56826413324833400894414988),(210,32644945174223510810738702),(213,39216931939441972540383522010923368584),(214,1013431976378736785),(215,16711860405),(217,16980386015),(220,623997648529084118404787978426),(222,4888642615819942615468230025756786),(225,1117024664487215270),(226,1139547609688113266),(229,981886983751221391),(231,932341891634405515),(235,842271545871089778),(236,8634044614227690414194),(237,75566571647585086510588043),(238,1139547610761625714),(240,616566985831266860341619441778),(241,76473745650164372164190415),(242,34155991682703462462791694),(243,118209782186017),(244,128657490829387),(245,7969808679346279465096),(246,76171514199764863985188979),(247,15705333875),(248,6863013050369096867955),(252,124808731189362),(254,1753281),(255,138003944726642),(258,138003944464498),(259,134705409843314),(260,1139547609419292786),(261,9187514494833447780466),(262,12684984488),(263,15436882143),(265,71334740861516985543000203),(269,105563586183201),(270,14899699826),(271,9335110968169301704872),(272,70729023122680671581364238),(276,309519165923766780676683456544),(278,1040455773166362759),(280,96723363809126563359186976),(284,16711860393),(287,981901281160478835),(288,8523391177432659263602),(290,16980598898),(291,118211795902578),(293,465519862336850895076083253388),(294,13577312604387052888081),(296,117112149532786),(299,34155733468823776118824992),(300,874060931337305936670510252112),(301,619041052373453176065584644234),(303,16980590817),(304,1121499123834839212),(305,981902380672106611),(307,16980385979),(308,69823657410009292852551878),(309,8154429267762761384050),(310,8302034753246746378393),(311,100617327632498),(312,8486470661086043594866),(313,623997044324473768516387455091),(314,139104933027954),(315,1121528813870227632),(316,8523220017003292156018),(320,1121531012893655206),(321,120410684416114),(327,37782879758955350617096239),(328,1058472916428152946),(332,968391028141899890),(334,7084112724291506929693),(337,7084112724291507142688),(338,118211661160562),(339,9298289545313575714931),(343,8892371096552592826482),(344,136905641074802),(346,986406525491798130),(348,1013431976647139473),(349,986406529451376754),(350,15436898419),(351,1116998273389215912),(352,1058472920589369458),(355,1013431975439179921),(359,1499200),(361,8670811988389457387634),(362,75264487699076176057335889),(364,9187491980683735859360),(365,8338932741693915963506),(368,72846267147486191104483442),(370,619045283798325299551797837938),(374,14698594511),(375,37782326473739374294351901),(376,619038331995242651073016643698),(377,8523395679932775006415),(379,83572547919905),(380,1139544861982818418),(381,9334894775044075135090),(382,8523382168583667310797),(384,75264155635160452833616006),(386,1121528813467689120),(388,8191336271652905345139),(389,119853948723275),(391,9335174020214560358581),(392,1040432131384664214),(397,70730351783723065270427790),(398,8523368657784717566090),(399,38884584380628900962650521809666031750),(400,76171514199766513923522731),(401,8523238035801190350995),(402,71032693937111062030180550),(403,8302030246898474532978),(407,139104932995265),(408,9335065933273478987933),(409,5050914270538354700687120524247155),(411,297140974715045576724384677928),(412,220457719136328),(418,1058472919313989746),(419,1044962120432017454),(422,1117015867454496920),(425,39216688545572550453213186462837874828),(427,1017933926738837618),(433,136902150955153),(436,999917328266371207),(438,127008157278374),(439,8597196169775274377330),(440,896308694488260742),(444,71333523232276441975726225),(445,1945599024791339022),(446,75264524615086170910752925),(449,626473225933469105929418129441),(450,309519165923789298674753200160),(459,842273746773524594),(460,16980361330),(461,9187491979034468393074),(462,76171514199764863649734771),(466,67103426741923787801411699),(467,9224471030622978203762),(469,9335178538107167719538),(470,14362869824),(474,9298140915529011134496),(475,66496823744058005491163275),(476,1013432524591038578),(479,1058448728715903022),(480,12322906976431257542726),(481,1121528812326428718),(482,1121518910412955681),(483,1121502420288675873),(484,9187564043225643262066),(485,1058473471284658290),(486,9335020892325443477618),(496,76171514199764863985320051),(497,69823657419017042332819571),(503,9335174018015335997554),(510,76473745654660274002067534),(514,1135044009322422387),(515,8191336271657335070835),(517,72845344589573134576918664),(518,8191327264456335057010),(519,1139532212229529633),(520,9187564045973415370897),(523,1126024166220931186),(524,9187460451637516640371),(525,8191345281052122964082),(526,559616001073035324801378795635),(529,6863013045421294633075),(530,623997044287575771271648575603),(531,9298280537015010918515),(533,1139547610090455154),(535,70730351792736862601855090),(536,9298276030114566692978),(537,986407080079450226),(539,15772401778),(540,75566202600093828680663154),(541,986406527370879090),(543,8080637788417044865139),(544,14698602610),(545,986406529921523826),(546,6752319075129433923726),(547,986406526230118514),(548,1139547609687883890),(549,36574175444396339576037408),(553,9224493557419087405170),(555,136353804386393),(556,111225787599529899735916561),(557,264946674421302480245042307086),(558,594281949282553230761127018528),(562,972895730905047175),(563,1058472919582457970),(564,15436791923),(567,1058472919582482546),(569,16644882547),(570,75264487744117670493724786),(572,1017933924591100018),(574,67103352950441143818174599),(576,569516195771272647961903939699),(580,7785363769252576936051),(582,1080969475833340078),(585,9298023806543120015419),(586,8523364138790316728434),(597,1085491220153868441),(598,990912328974811250),(600,1013431426757140633),(602,69823546729544850863652978),(603,1445699466153213966),(604,9187564043226246914162),(607,614088988730383562760613314712),(608,8191291231262276198539),(609,12987624843750588809241),(613,68010268694098697929752779),(614,623997044287575774020696080499),(617,842273747041992818),(620,619037123143232545580559597714),(621,76473745587107379573063794),(624,1058466323049865370),(626,1139547610090717298),(631,1139547610493419634),(632,100617394946201),(638,139103053766856),(639,66196547657538609962229900),(640,76473745654662473360932978),(643,1135041810433212531),(644,15101288562),(645,123155772538913),(648,34156139369243294849949728),(649,7932937721842857205875),(651,8191327264458348617875),(652,1099002568859426930),(654,72544146395566073649102998),(664,981904029939548275),(665,69823399115032921807872115),(669,842273745229897842),(670,1103501769634365555),(671,69823657405501293500457074),(672,9224493557421100908658),(673,9224471030625058611314),(674,8191340775807120490610),(675,4868335444997506042271882347151475),(677,8117414163180929843339),(683,571996610354788220889556443309),(685,9187577559523090161868),(687,16980598874),(688,537328847096122236276697055372),(691,9298023808194401697969),(692,309519165923762285324668370958),(693,8302034750497967579293),(694,1445724207648178236),(695,8302030246898272804978),(696,9335174030110097776754),(702,72845455256526777952116872),(703,8080516178031825715357),(704,1621361843598065703),(707,1581171),(709,12987503185538090393632),(711,67707483715237151939543073),(713,12081045675),(716,117657945956491),(721,8523382168583599734931),(722,5111711971772808855189187672096916),(724,9335174030110903435477),(726,9261287961978067312778),(727,119857236893723),(730,1085496714558021771),(732,1121528813870252205),(738,33853944816845430664527916),(742,1139539912234213546),(751,9187564045425672847533),(759,1085468127255666827),(769,15436529779),(774,1040450275608486038),(780,4482848325663525781442146834940040),(790,36272091640008663909163026),(799,12322933991431280402446),(801,14899962043),(813,14462787848422581518390),(817,999912930488664206),(818,4462667441652123926058495919726737),(840,123155504037921),(853,69521425946094037854437510),(856,14757935753601934344246),(857,120410953375858),(860,279807093454649707523289243680),(862,3547451),(864,3449113),(865,102816619585650),(866,1044962122311327951),(868,2957607),(870,2312459644814704246859858115428399),(871,932341341542989970),(872,70730351783723065270190218),(873,19647258394225192691089440),(877,9335174030111171772494),(879,9187564032779745624237),(880,1080969473349263407),(882,3383611),(886,9187564043226247192749),(892,3547457),(894,1085491220020134095),(895,3219811),(902,8191291231262276436107),(904,7674696810111240904840),(909,3416411),(910,139104395559032),(913,68010231737543660301041803),(917,3023201),(918,8191340772507713495179),(921,8302034751047790600395),(925,36271648864107700828045351),(926,36272091640008665385730100),(927,109417084915129649931706447),(932,4612208486017445355549),(936,1139544862318485724),(938,9335151509361906786461),(940,121510599155912),(944,626468390230195155961357385932),(947,1418702609883955260),(949,616567892931446430686386995406),(950,34156139369260888311283782),(954,3383659),(955,66800715464475091397607563),(969,117657945514073),(973,4169432579004432769056),(976,596757829619378413292138127536),(979,8560329705974331482318),(981,1117015867252736089),(990,1058442131310518414),(992,2031851),(994,75263823593769874975285383),(995,1004405533187612826),(1013,1080959577744744497),(1017,12987070831177367224352),(1019,1085494517749383337),(1021,123158188490785),(1026,66496823744058005826723980),(1032,842269899086766219),(1033,8191349778607792300230),(1045,131957099831405),(1052,75264118786712700137881800),(1053,8855446081008154804368),(1054,1008923974476701785),(1055,15436791990),(1057,1139548708125892746),(1063,7564079388915934544008),(1069,12953501849),(1070,7932924208295196156042),(1071,65289410557456870878118033),(1074,105563586428961),(1077,8670969634171181932686),(1085,14832836817),(1086,999912930287362190),(1088,819738705199718534),(1090,15101321294),(1091,783720353071489158),(1092,8670969627573977489550),(1093,238048629882912),(1094,136349643186265),(1097,119311441690777),(1098,3383599),(1099,83022926962826),(1100,95665095450673),(1101,1884342),(1102,131951059804241),(1103,111225787599529898595065903),(1107,119311240405195),(1108,8191331766408306016398),(1109,34156139369243293977493518),(1110,116562259992721),(1112,954876934080757899),(1113,1058448728514674830),(1114,13577938677313427013680),(1115,37783101309046414865981457),(1116,1441214007527989280),(1117,8191322754810400415879),(1118,986407080079843475),(1119,16644751542),(1120,11142315338119512449038),(1121,11142887365099632590862),(1123,1441187618846146589),(1125,138555110105300),(1127,8855446079355061403737),(1131,7708226831593123118503808989888592),(1132,1139548161054187691),(1133,19647258443765338347929626),(1134,1139543212648366288),(1135,1121528814205984944),(1136,1040449725315334286),(1138,1044962122311065775),(1139,9187564043226314105007),(1142,309519165923789306921090285597),(1143,1715924790516776992),(1145,3514721),(1149,8892344075504450085024),(1151,2031731),(1153,120407060603014),(1155,102814874558598),(1156,3383643),(1158,27808651491857247890653210),(1160,1058449279075868826),(1161,1040449725382910154),(1162,139103322218696),(1163,128646820257835),(1166,1040432131049119914),(1167,138553499271261),(1169,76472675437228434505547921),(1170,67707963330605608711839777),(1173,1884275),(1174,1753270),(1175,3547439),(1176,869290946961080477),(1178,1040432131183337622),(1180,3416445),(1183,9298244509318174482601),(1184,2031830),(1185,2031671),(1194,16980361435),(1195,16779059407),(1196,3383631),(1198,8191322757010028044430),(1200,1504315530608689166),(1204,75566497802060897743159435),(1205,8670969634721742692491),(1206,1040432130981970062),(1210,999917329071677587),(1211,9150670557827942449320),(1216,3481969),(1217,76170628670473784838586524),(1220,1080987070167130256),(1223,1013428127618662560),(1224,1441187618040840209),(1228,6494024117452704669832),(1229,1085496717511073962),(1231,8855477606205949075622),(1232,4612208486566060326944),(1234,113809252556943),(1236,7969930299079226892424),(1239,98967926169768),(1242,12081045676),(1244,19647258394225192691040270),(1246,8633913992245169733770),(1248,131955220553809),(1250,132505379938511),(1254,1058466322848465038),(1257,132505379938449),(1258,1139548160517701813),(1261,109411771653779054783848495),(1262,32644945066126123295170586),(1263,70729023460508926341382190),(1264,139105000104109),(1266,14020088508102268911676),(1267,16644841695),(1268,1013428127551529110),(1270,13577366650333239574576),(1271,1040449725315760270),(1272,968390482010407111),(1273,1013431426891849943),(1274,8191349782456284315798),(1275,8191349782456284356758),(1277,856711332602670283501880361034),(1278,123709622509772),(1280,136904298930380),(1281,136352328163480),(1282,7084387452663326171179),(1283,121510196502728),(1285,123709890977992),(1287,9187577558973267247304),(1289,8486326530506415587462),(1296,1013431976446238880),(1306,118209782145162),(1307,9224371956382669840538),(1309,8302034753246612430993),(1310,127007620407462),(1311,9187491980683735875734),(1316,72543851211628798608523421),(1319,13356005721448725102666),(1320,1121528813870252208),(1326,515043509127709532471063355532),(1327,1040449725517127830),(1328,12765709902292852490266),(1329,67103057766500568564818064),(1333,16711688364),(1337,1085494518957400233),(1341,37782916796576828725092377),(1343,1589839395724034140),(1346,1058459725509836934),(1354,96768768655499),(1355,75264635363109005894017224),(1356,1121520017039089872),(1358,136901480054956),(1361,1121523315976364201),(1363,65289927079803932852248712),(1365,1040455772629557383),(1367,1121530463808970968),(1369,136901479989416),(1371,75566534695549045162262733),(1376,619040750105163338754219950284),(1385,98416425255046),(1386,1040450275608510671),(1387,1121528814205984976),(1392,34156139261156903793066016),(1398,70730351783723615630491846),(1401,4612172457219889520669),(1405,119861331779735),(1408,4206317070394803175430),(1409,1013431975707648145),(1416,8523395679382683172999),(1418,1589839392301080608),(1421,309519165923766794971811274812),(1425,76171551088751611135893706),(1426,76171182131347190535807180),(1428,13577366650333239771216),(1429,4612203982417885093917),(1430,626473226929687874697927688392),(1431,68626466434509071299208516284623314986),(1433,4169432579004432777248),(1435,999917328870269063),(1436,129204227498030),(1437,896306371543924372040243961903),(1439,139103053611165),(1440,1126024165952209010),(1441,132503232192657),(1443,1878069771875745884),(1445,37782510945682611908337696),(1450,1121523315976626377),(1451,132506990485680),(1455,8191327264457341984921),(1458,626446022704158281875865084041),(1459,8191322758108935299207),(1461,8523395679382683443335),(1463,11142698173774585741350),(1466,37783396411922745173442592),(1470,127008761258150),(1474,8523395679932774531207),(1475,76473450421187801912041673),(1477,623994324020014200917109104779),(1478,127008761110697),(1479,1085491220020125856),(1482,9298244509318174744777),(1484,121510733349021),(1490,9335178535360469369037),(1492,9187519002281500024982),(1493,9224457533572756660429),(1494,2031846),(1495,136903762043084),(1496,1121523315976560841),(1497,8523395679932774801543),(1503,12685050033),(1506,1085491219280551951),(1507,1441220604597854240),(1510,574474002033427431583712354478),(1512,119859250946183),(1516,15772475506),(1521,1121520016703463627),(1523,113811198722191),(1524,139100905865373),(1525,15772401851),(1526,309514329630174497402702397472),(1527,842273747646120104),(1528,66498483964537087903039633),(1530,1925175),(1533,5050916748228279694518374927654944),(1536,9224439512026951860429),(1539,53199119357155448965939336),(1548,9335174029561080512725),(1554,138553901154419),(1555,34156139337730741036646417),(1557,999913480378474635),(1558,1925241),(1559,15827815375332908326944),(1566,9298244509318241714379),(1567,9187564043225576104141),(1569,76171514199766512648708300),(1574,34155991763778153507848224),(1581,1040449725315375251),(1586,16980361403),(1590,76473782584192613549408465),(1594,1121528813870399686),(1602,116009685147786),(1604,1013428126947156118),(1607,123158188458017),(1608,4746633558526102428419796874936458),(1609,14020088505352482938909),(1612,309519165923712737481087778833),(1613,8080651300866537078923),(1614,103916399558813),(1616,123709890822301),(1617,8302034751047790559389),(1624,1085463729074946190),(1625,8191286724913870004363),(1626,981904030141407378),(1627,9224371956933029609619),(1630,579423041812259353445935464586),(1633,76171182131347188388020378),(1634,8302034753246746378385),(1643,9187491980133442781341),(1644,10403111055),(1645,8633913987295756763182),(1647,1126024165750882418),(1650,96768164479022),(1651,113809252540462),(1653,8670969634721743102099),(1654,9298023808193931911324),(1656,15772401883),(1662,70730351783723065471516810),(1664,623997346519053195675186856106),(1666,1040455773166624934),(1667,9224358438986180673678),(1669,69823804979453883109982342),(1672,16980467934),(1678,1121528813870399654),(1682,1035947225669755014),(1686,131951059410991),(1687,113259361722383),(1693,1884247),(1694,1884374),(1695,1753191),(1698,138553095626845),(1699,12987070831177165439005),(1701,1884215),(1712,56826413423925238221193362),(1715,75564800543958136387920040),(1718,995415378779332754),(1719,79172421165135),(1729,6862977020473640075402),(1732,114852565058373787260248124),(1734,100617462005910),(1737,12322906976431257542670),(1739,12986944725439192760337),(1741,136902151078056),(1745,123158188392481),(1749,842273747645841542),(1751,14967038048),(1752,74962256293718160435437736),(1753,67103352950441142543122578),(1755,96217066512527),(1757,1139547610761887858),(1758,1491059),(1759,123709286916241),(1761,96768768532615),(1764,132503232192687),(1768,9224457533572756398253),(1771,16711360566),(1774,12987016787981905813536),(1776,128655344132265),(1778,9187460452737296728210),(1779,1753209),(1781,226503757791264),(1783,16108036313),(1785,1491047),(1786,1126034062429536370),(1799,309519165923789313519502458912),(1805,14966972506),(1809,13355924648408021327914),(1812,7600851288121161212048),(1816,62870046285209169762017416),(1818,1013431426757615773),(1819,67103537435899578898014406),(1824,8191345281055143190685),(1825,932356183070392406),(1826,1126034061355532402),(1827,75564763632450092364177562),(1829,846779546565165170),(1830,8670969628123867521163),(1834,1044962121572728967),(1837,8523395675534191108231),(1843,2031719),(1844,1884281),(1845,1753203),(1846,15101321331),(1848,16779010263),(1849,16778977487),(1851,15503081578),(1852,16711606444),(1854,1661890389269143584),(1856,75264524642109965081100456),(1859,842272098110193806),(1863,11806425149670160719904),(1867,1067480117562171565),(1870,98967926202513),(1872,106390084321065885076029457),(1874,8523413693231168536719),(1875,70729798237268071574225031),(1880,1013428677307007121),(1888,8302034753247350784207),(1892,9187564039927511089312),(1893,66498926925102680015872140),(1894,1013431976714248337),(1899,62871558931738411075223692),(1902,37783396411922745173434400),(1904,9224435015573008933037),(1906,11585037196439035723823),(1913,623994322211679260863409545230),(1915,8892330559207405863110),(1920,1121528813870096557),(1921,1121528812594897041),(1922,932341341542989959),(1925,824254950418817166),(1927,128658296430698),(1929,23878683284360327426474001),(1931,1925302),(1932,279807093454708262015361998880),(1937,8892389111500119351435),(1941,15772475606),(1949,119311173255368),(1952,579393721486745410181135597585),(1955,9187491979034602627275),(1965,96768432914478),(1967,1135009371148263485),(1968,127005875298350),(1969,13577312604388730609711),(1975,96768433111086),(1976,70730683838633239379574991),(1981,8302034751047253360797),(1985,9224430507026049245386),(1988,2398346977998295793690),(1993,999917878961627271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba113c52b0a91 0x191c59987e10af6 0xf7420182f7022a 0x113c37e87dd044e) (w 0x1f3c0b2824708a2 0x3a423680e102f6 0x1cc14b853282cb 0x1f841798aaf083e)) (q (w 0x14ac32786470fb2 0xcf419f824708a2 0x2f4232800902ca 0x3bda113c0e908da) (w 0x5a629581691162 0x1302186c2950855 0xc32260c52b115a 0x1f82186cbad0aba))) (q (q (w 0xdd43e484ef0896 0x19418682f312da 0x1f6c26984c1113a 0x1240268341047e) (w 0xe2c1c98395009e 0x323c3eb852b0f9e 0x1f74070817b02ca 0x1194004822702d2)) (q (w 0x3a423b80bd08da 0x1f5c07583da809f 0x11dc295804f02ca 0x22b41ea406581d2) (w 0x13c03280eb80e6 0x119423b8009044e 0x13e05e80e908da 0x196021804d028d)))) (q (q (q (w 0x154a074c167076d 0x1a9a0b2c40302ea 0x7429483db09aa 0x13c05e80ef002a) (w 0x124c7af880282eb 0xf6c2928988844f 0xd1441f430d87aa 0xc341dbc39f068b)) (q (w 0xc21e833f002a 0x740ba82630036 0xc3602780bd01de 0x26bc2bb855d05b5) (w 0x3c14753823d0bea 0xf6c1ea809b1b86 0x7400d8003073e 0xc3437e8345002a))) (q (q (w 0x3bc00e801b010a 0x98c6b68cb5009e 0x2f40ba843d067e 0xc1db83da847b) (w 0x98c00a801d0036 0x3bc0ba843d067e 0x22fa00dc04f017a 0x26c6e18e9d0566)) (q (w 0x35b411e81650036 0x3bc0428175196a 0x3c5a00dc04f017a 0x2f444b401d809e) (w 0x32146828602810b 0x1acc0f7804f0137 0x1072077c01b003a 0x14ac02780ef1966))))) (q (q (q (q (w 0x1acc0f7842908ee 0x26a077c01d0036 0x1acc0f780ef0726 0x26e00e801b009e) (w 0x4f2077c04f1135 0x9a4642831d147a 0x596295847708da 0x1b14103866f1285)) (q (w 0x91c295813d06ea 0x6a60db81a882eb 0x3bcc4f282e305bd 0x36ec49c8d450fc6) (w 0xec41d7874f1286 0x28f42bd83410bda 0x7fc0fc81a90aee 0x11c3e48d0b1a5a))) (q (q (w 0x5d4033804517ce 0x22b43ee81650006 0x26c05e8247138a 0x743ed804f0f96) (w 0x11b413483dd0fae 0x6c29580ef08ee 0x1fea00ec04f1b7a 0xd02032c15100ca)) (q (w 0x3ac1c580431dae 0xf52021c8ad00e6 0x14ac214812d0996 0xf54399839e8137) (w 0x27bc5078bac81df 0x10041fa8451073e 0x26c07783fb025a 0x11b405e88970a56)))) (q (q (q (w 0x26e00e801b08ee 0x3be68285ad1ce5 0x11440778a971759 0x198c1fd812d0802) (w 0x2144e683d907b6 0x11dc2958c850136 0x1c32042c01d0036 0x6c295808508ee)) (q (w 0x8607c80208137 0x11b404d812d089e 0xc073801d0036 0x26e05e804f010a) (w 0xf641fd8a070041 0x39c04d807b1966 0x11dc00e80850006 0x13c00d852b08da))) (q (q (w 0x1cac750401b817a 0x22a200ec3f313da 0x8629584710936 0x13e0af855d0281) (w 0x52a042c23f0019 0x230a02dc05b0eee 0x26e3e48d2f1a5a 0x2f619f85030109)) (q (w 0xde2073c0cb0289 0x45419540ef846a 0x13c72240f98f9e 0xe4c1c58de4809f) (w 0x5962358d248283 0x5d656a801b0c19 0x6de61f81a9975e 0x97a0ffc49f02e9)))))) (q (q (q (q (q (w 0x172c7704207848a 0x7145d28bae847b 0x244a12fc275048a 0x22a2131c17510f6) (w 0x14941aa8175092e 0x194c00783ac84d3 0xacc16787ee8567 0x55c34081ee8567)) (q (w 0xb7e6df8a9885b7 0x95212fc00d04bd 0x6b212aca5d03e6 0x3c296430d8a46) (w 0xe5c51a8d3c863b 0x63c218819b02fe 0x12544a0419b953a 0x2a740cd84310aba))) (q (q (w 0xbec17f8303120e 0x2720cdc11f1c96 0x27659283911f06 0x323c0aa81ad05ed) (w 0x32621680c8835b 0x27d217dc4c30f31 0x1f3a195c515089e 0x227409942f785ee)) (q (w 0x8e21a2c7d70267 0x8ec3e44239801e 0x139c53f87f28477 0xde607185a286eb) (w 0x2f1a1cfc2370dbd 0x139c1748bfb0232 0x4660bd82b3078a 0x14bc16781630651)))) (q (q (q (w 0xa8a159c72f0df2 0x3c3e982b305d2 0x14bc0bd82cf02c6 0x1e7c24783388567) (w 0xce6297883d0d62 0xa3419c81190545 0x233c1f583650ac6 0x121c11c83dd02fa)) (q (w 0x14dc00785350f56 0x5ec16781630566 0x32c208cc4e70a5e 0x1a940b0823d07a2) (w 0xac4722416183a2 0x2d5c15e826f0682 0x68c0d0800912ee 0x8dc0b0838d09a2))) (q (q (w 0x16d411e8dd1011a 0x58635285cb0312 0x39320b1c48b0a71 0x27f441d4237915a) (w 0xf6c1e9847b00e6 0xace65e89ee847b 0x12840b581c1154d 0x5fc0268cc28383)) (q (w 0x1f22026c1df08ce 0x36c4fa4339926a 0xe362738b4a86cb 0x9b21d6c4a108fd) (w 0x35c2a8426d8962 0x5ae0b5826d01af 0xeaa136c5251989 0xa9405b43ab848a))))) (q (q (q (q (w 0x66e0cd84d2876f 0x10321e2c523147d 0x14a443543d1801e 0xf6e293854487ab) (w 0x3f21f5c52b0a7d 0x55c04f40fd848a 0xae629082b8813f 0x15aa179c52b05e5)) (q (w 0x2146b643f38a46 0x4ae0af812a810b 0x3b020b9c68302e5 0x148c03443fb8a4a) (w 0xde0c6803680d3 0x78a1bec37d1d91 0x19d41c141e38802 0xf6003803c8707))) (q (q (w 0x1a9a0f0c40103c1 0x103629484038222 0x5d40b4844d1935 0x5a62068e6b06aa) (w 0x1f3c3bd82231185 0x24ac206441d8f92 0x7fc3ec416982d2 0x193c73580890fc2)) (q (w 0x1f243bd87cd0c8e 0x5a4206807300f6 0x19443278e428113 0x226044840d0726) (w 0xe4c00185290d55 0x10a42128bac885b 0x12240d1842d02ca 0x32cc43e80d10036)))) (q (q (q (w 0xe4c001852900f6 0x10b60448169081a 0x34419d83490479 0x1202068c3930a52) (w 0x103400180d10036 0x1b12068c40d08d2 0x25ac0f7823d9bde 0x344176817504c6)) (q (w 0xe4c2948089085a 0x3092044c169081a 0x1f743e487cf0452 0x2eb2068cda31e1e) (w 0xb8c16e81d304c2 0x2eb2068c17b01a2 0x3ac1a48165099a 0xc50984e301a2))) (q (q (w 0x282a068c2630036 0x5a4068422993d2 0x6c1148beb0852 0xe4c34184df0e5a) (w 0x22421f8529024a 0x1ec68340d1881a 0x224341812501a2 0x22629489550726)) (q (w 0x5443fd819710c9 0x496044892c81a3 0xe4c09286530575 0x226a0b4c0890f96) (w 0x27bc09240898112 0xe4c0b480450112 0x14a467580088113 0x1acc26e41258112))))))) (q (q (q (q (q (q (w 0x8c42741698222 0x15740fc8b6a832f 0x76c0de400f801e 0x8c20dec3f70b92) (w 0x76e71187470df2 0x76e0ed82a31029 0x84410c8d6f1665 0x1f743ea81db038e)) (q (w 0x5bc04187db059e 0x2214650855302a2 0x279c2c1866d0b12 0x15542ae85770af6) (w 0x6cc290852500aa 0xee400c85230fa6 0x1400a80170846 0x1c44125408382f6))) (q (q (w 0x83a0edc05d02de 0x5c00c80830af2 0x20c5ec8d3c8107 0x5400b84230a46) (w 0xab44f34083800a 0x8a615089e6841f 0x8860f4882b0441 0x17401282550495)) (q (w 0x634002816f03b6 0x1f8c6978220804b 0x12e444280250fd6 0x149402a81b317b2) (w 0x5ec1dc820f17a2 0x148c3e986510472 0x360c3e4852113ce 0x63a012c0830006)))) (q (q (q (w 0x34f40d380250452 0x148c3e986510472 0x960bd87cf13ce 0x1f6c3e881e90b4d) (w 0x54419686ef0eea 0x39140838afb0aa6 0x3a1c10c82850512 0x149402a86a51b86)) (q (w 0x2f6429d86c3059e 0x27c2aa81a7072e 0x66c0e385230a42 0x5ec73683b9004a) (w 0x1f5415187d28107 0x37404180a705ee 0xee45ec819b0022 0x39b43f183970a76))) (q (q (w 0x6cc001817b034e 0xb1429180550a42 0x11a404f4011804a 0x39e403540838aba) (w 0x27c1dc819b03aa 0x14840bd808308d2 0x4600880250a46 0x10dc00a81f117d6)) (q (w 0x26d410a40258022 0x6840018d831b1a 0x960d080251166 0x10dc01280e51cd5) (w 0x149c4b540258022 0x13bc104851c80d7 0x80c50288208107 0x1cbc37c892f065a))))) (q (q (q (q (w 0x27e62685390aca 0x53a053c17f0871 0x247a06ec05d062a 0x2702083c4e30d42) (w 0x41c29b83dd0b72 0xa840c781f303ee 0x1bdc3ec87e111e6 0x1f5c196864f0c8e)) (q (w 0x75610c817b0f9e 0x76e0bd832d0f9d 0x1cbc37c8dbd0432 0x14ac2918527063a) (w 0x93c0ea8dbc83e3 0x14dc1f389c10ef6 0x149c18e86a503e2 0x148c3eb852b0fa2))) (q (q (w 0x1be40ed8dbc83ab 0x7dc08341db8e5e 0xc4c4da41f183e6 0x26d418788fe8407) (w 0x13a43d781f10406 0x14ac18e87d70faa 0x75448f84e30d4a 0x1f820eac5230a4e)) (q (w 0xc746de86470542 0x7c629585270a46 0x14ac18e82ab11fd 0x36f4101c5230a4e) (w 0x148c18e81f1031e 0x1eba0f8c52b0a4e 0x16f42748107062a 0x260447985eb1bba)))) (q (q (q (w 0x1f5c3ea86f50dee 0x27843ee89c1065a 0x1f4429386a503e2 0x41e29187d70a56) (w 0x41c0f8c5870f9d 0x148c293852b063a 0x7c60f8831c820f 0x74446c81ef0501)) (q (w 0x68c15582a1031e 0x191c3ec87e1123a 0x1f24352864f1b7a 0x7c418e87dd044a) (w 0x149c29181d5020e 0x191c38e41078a56 0x41c18e86a513c2 0x41e29585270a46))) (q (q (w 0x68c54a827d0161 0x14ac18e864f0fb2 0x2c6291852703aa 0x191c3ec88e70fc1) (w 0x5860b081ef0c9e 0x80c0b080b1031d 0x148c293852b063a 0x189c47786888163)) (q (w 0x294455785bd07ba 0x126432787d911be 0x1f841558ab31e06 0x1f24111877b0c8e) (w 0x754295831d0162 0x148c3eb85271a8a 0x5ec3e781070fc6 0xa846b387cc8163)))))) (q (q (q (q (q (w 0xca415582e305d2 0x1cbc32386f90fc2 0x1f741128ddd0f92 0x1a940bd87cf0162) (w 0x75429587d1063a 0x148c3eb85271a8a 0x156a058c1070fc6 0x2c46de416184ee)) (q (w 0x148c293852b063a 0x16f45a386f08163 0x58446f832d0c4e 0x193c6de87d9059e) (w 0x35140ea852b063a 0x1f8c29187d70a4e 0x37720e8c0b1020e 0x1f440e887dd03b6))) (q (q (w 0x351432387e10162 0x149c18e87d7020e 0x582058c52b0a46 0x93c3fb41078512) (w 0x8d41198da283a3 0x37c01181ea83ab 0x7c625388fe83b7 0x149c29186470639)) (q (w 0xab46de42038a56 0xc7410182098fc2 0x80e29185270a56 0x323c014c3c70051) (w 0x148c0588daf0406 0xc3401487d68163 0x27f40098a3a8053 0x4a101c0b1093a)))) (q (q (q (w 0x2c4101854d02ee 0xa60a880290a16 0x143427d8407131d 0x544058856f1942) (w 0xa4348815307e6 0x153424f894282a7 0x2c4014869102a6 0xa60bd87cb02a2)) (q (w 0x37606380dd031d 0xa6014817b10b5 0x86470802102e9 0x9e25280df004d) (w 0x28a0a9c2a5074d 0x116a055c0ab0766 0xc3417b417787d2 0x86c21984a10407))) (q (q (w 0x65c449420f8052 0x12b41078c8f1b46 0xad4219802902a2 0x2e642528c8e832f) (w 0x86c21981971c6a 0xda45cc41978052 0xa40588c8f0ff6 0x83c4f98550841f)) (q (w 0x153a107c1510162 0x83e10781510162 0x83c64781f1032d 0x2efc0a541978052) (w 0xd444d44221815a 0x17c02e8341031e 0x8c67c980a48453 0x76c08580cd0452))))) (q (q (q (q (w 0x368c06f8023032e 0x2c41078c8f0ff6 0x8c20cbc02902a2 0x83e0a880b10046) (w 0x2c410785511b45 0x323a107c02902a2 0x2c410782318aa2 0x8c2107c02902a2)) (q (w 0x8c601481510162 0x154c650813f004d 0x42c0668228804f 0x9c6d1802303b6) (w 0x544107823101be 0x15443fd40278052 0xa40a880b1004e 0xa7c15f814e804f))) (q (q (w 0x15f4127818f0196 0x54401180ad094e 0x368c3fd889300be 0x4fe01480270942) (w 0xc29d812f0441 0x1d4056848d000a 0x1fec02f8151014a 0x2f409f81591b46)) (q (w 0x140588b370612 0x1dc25387e1032e 0x17c0a88023014a 0xa46d187fb1126) (w 0x552013c0270942 0x1de64780758406 0x3dea013c029004e 0xbdc6d188650942)))) (q (q (q (w 0xddc01481510162 0xc340aa40bd804e 0xa405e8023191e 0x1d60148074817b) (w 0x4fe10a8593042d 0x13ec650808508f9 0x2c4066812d0a9a 0x37c0858027000a)) (q (w 0x2f40a880750942 0x65c069854c832f 0x37c25081eb0216 0x140a880b100ea) (w 0x375c3f04075817a 0x1f6464786490cae 0x2c464780df170a 0x2eb2069c0750052))) (q (q (w 0x323c06984a706b6 0x323a085c02900ea 0x2c4014807516ce 0x34c2538e66832f) (w 0x76e0148075191e 0x1a6c17c86750a61 0x155418581a483d7 0x19c00b859b0aea)) (q (w 0x159c18c80ab0312 0x51c3ed80cb0b7e 0x54411f812f17b2 0xdcc3fd80bd07ba) (w 0x22b43e883b3094e 0x368c24d89d30fba 0x76c3ec80030fc6 0x9c43d83b103d6)))))))) (q (q (q (q (q (q (q (w 0x224c0858197000a 0xa403a8c8f01a6 0x5c32384ac802f 0x229c25387e110f6) (w 0x9c64780d30936 0x51a00bc0750052 0x674256812f0206 0xc0a880170516)) (q (w 0x129c43d87fb000a 0x126c44983b3114e 0x9c03a8c8f01a6 0x12540ac40178052) (w 0x129c3f086490fb2 0x1d400b8c8f01a6 0x14c458840ab8052 0x390432480ab0fb2))) (q (q (w 0x37c3fd8005002e 0x229c25387e110f6 0x1d464780d30936 0x160588029004e) (w 0x21ec0028103029d 0x9c44983b302a2 0x1d464780d30ff6 0x191c10440058052)) (q (w 0xa464784ad002f 0x1f2c0708ba8804f 0x193c32987e10fb2 0x224090826b0c8e) (w 0x1405880091732 0x9c01487fb191e 0x2e64449885e80eb 0x140c03a80db018e)))) (q (q (q (w 0x368c3fd8c8f004e 0xe0c3f140278052 0x1fec0588435023a 0x6ec05140758052) (w 0xd040c7802d0157 0xe3c06580cd1246 0x14c03281210092 0x1d43f180090a0a)) (q (w 0x1fec647800502a2 0x1d601380291b46 0x3a40a580cb0acd 0xdac71b80bd80a6) (w 0xd0401680a50146 0x1241c784ff1126 0x323c0a880b100a6 0x1a1c0148da30ff6))) (q (q (w 0x2e64016801e8147 0x9fc2d240d38a06 0x10d405b80d30292 0x5440518009018e) (w 0x368c3fd8c8f000a 0x1d448186870052 0x1401487fb004e 0x544250854c804f)) (q (w 0x80c01380b109f6 0x219203ac0270052 0x1d401481550572 0x121c0ba4027804e) (w 0x342038ca080eb 0x27f4051c0d70a9a 0x79c6de40b78162 0x34e014830d0436))))) (q (q (q (q (w 0x128401381510145 0x34c05882f710ca 0x247c25e40a38052 0xf041c0870b0e36) (w 0xecc402823e81a7 0x2206bc33f075e 0xcac28b80cd01d2 0x54405880d70682)) (q (w 0x3846d187fb000a 0x23fa06fc029191e 0x8fc19f8415073a 0x1f6c5ec80df0182) (w 0x1f541ee868701a6 0xd7c1a187d1004e 0x1084051836b000a 0x1d4420a40df88d6))) (q (q (w 0x42e11f853d067e 0x48655380c116c9 0x27ea085c10b17b1 0xe04385871b17d2) (w 0x14c08587db0782 0x1f8c59f81210012 0x108423582a901be 0x368c3fd83dd02a2)) (q (w 0xd0c3e880270faa 0x323c1b5800506be 0xfa06fc0290146 0x5441548be90206) (w 0xa464787fb004e 0x2ca432f868a8207 0x1f8c17487dd0b7e 0x3f406e410b8fc2)))) (q (q (q (w 0x1d3408582a90206 0x1c2c4ac86471272 0x1fec1ee81510782 0x1f4401387d50f9a) (w 0x126c4e989f70686 0x11fc25387e11b46 0x323c07080b101be 0x2f6206ec0290146)) (q (w 0x1f8406e87db0c8e 0x38406f847f094e 0xa40518c8f0162 0x3761b5800506be) (w 0xa464784a71285 0x194c0af80a681bf 0x3743e580db08ee 0x323c1b5800506be))) (q (q (w 0x8fa053c0a30052 0xcfc06bc0d70182 0x11fc5ec839d082a 0x2c40ac87e1014e) (w 0xd7c3fd8c8f02a2 0x1f2c06f836b000a 0x28c014802701ba 0xe0453087d6814f)) (q (w 0x12ec4f287dc81bf 0x3fc38d893901be 0x1f6c1e080d30e16 0xf743f182e9014e) (w 0x1f4401387d50f9a 0x3743e583430146 0x1f8425381c4814f 0xa4647864d0ca6)))))) (q (q (q (q (q (w 0xdac3e58b3f01a7 0x37405180290ff6 0x2c424240a7814e 0x1f6c48f8b1a81bb) (w 0x10843ea80df97b2 0x1f7432487d90fc6 0x129c3f087e305d2 0x2fa207ec029191e)) (q (w 0x19343e586a10552 0x37406b80fd048a 0x129c3f087fb02a2 0x126c6d189d310f6) (w 0xa464788930762 0x35c070815881af 0x29c3e887cd004e 0x28c64784a70fc2))) (q (q (w 0x91c23d40d78052 0x2c45af40dd8162 0x37632980dc81fb 0x323c07e87cb13a6) (w 0x1f72081c0291b46 0x34c3f182e901be 0x1f541d280851a96 0x3f43e587d1004e)) (q (w 0x10843e68103191e 0xa405180d708f6 0x1f2c06e80a70162 0x323c05380d701fa) (w 0x120a042c0290146 0x29c06b808501b6 0xa40518c8f0162 0x1f3a042c0290f9e)))) (q (q (q (w 0x38414c40a78052 0x1f6432b864f0f96 0x35e0148c8f02ea 0x91c027c2b1009d) (w 0x22b444980d681bb 0xa46478da307f2 0x11ea042c0a3010a 0x2c44f483490036)) (q (w 0x54405885508147 0x1e43e440d7810a 0x3f66db87c881bf 0x37ca081c0b105b1) (w 0x40c3ec8c8f055a 0x2fc2085c02902a2 0x25d423f83410182 0x48605880db018e))) (q (q (w 0x2b405281cb0179 0x2eb4042810a817b 0x2f602980bc8217 0x2a404389351b79) (w 0x30c0a282850ace 0x544058847f0182 0x1c0858085000a 0x7c401480c701b6)) (q (w 0x17c1d48263001a 0x25d40138b3f0682 0x217a043c0b10216 0x9e40ac40c1894a) (w 0xeec2de89dd0f92 0xa443ed83a10702 0x1f443ea810d000e 0xb8c3e687e10c8e))))) (q (q (q (q (w 0x51c0a784a718b6 0xd04043805f0242 0x21401381510182 0x2c4085897501b6) (w 0xdc45534087818e 0x368c25081c11912 0x140148151010e 0x4c2a9408781b6)) (q (w 0x1fec10d84a107c6 0xa40a880b1010e 0x21e0858085004e 0x9c0ba80170019) (w 0x3a743e440178216 0x277412187c88183 0xac0f9820c8187 0xfc0e580a50152))) (q (q (w 0x9c0428151028e 0x14043800900a6 0xa406b8da30ff6 0x34c05e403f802e) (w 0x54407080f50f96 0x21c0048027010a 0xfc00b8da3000a 0x2f601480d70ff6)) (q (w 0x34e01581bb0159 0x159c0fd82130151 0xd040698be9031e 0x54405e8483069e) (w 0x14c08580b1010a 0x368c00280870012 0xfc06680cb002e 0x2f601480d70ff6)))) (q (q (q (w 0x63c1a081f706a5 0x294054802b005a 0x33405e810f0396 0x14c00b803f0196) (w 0x35c3fd8da30012 0x9c002802902a2 0x158200bc087010a 0x544087814f0396)) (q (w 0x3201fcda30ff6 0xfc3ac82630c8e 0x9c252810b010a 0x2402984a70fc2) (w 0x368c3fd8005010e 0xfe01480170942 0x1f6c2de821902b5 0x3423383bb0cca))) (q (q (w 0x72c3e887c90c8e 0x163c024804700e2 0x1f34085808500ce 0x12941a080270faa) (w 0x14c25387e10936 0x1fec00280870012 0xa400b84a11b46 0x16f406185dc808f)) (q (w 0x1f6c08683bb0702 0x345ec80e900ca 0x368c3fd80530faa 0x2fa432380290fa2) (w 0x2a4015810103e6 0xb8c023813d014a 0xd043f08053007e 0x1fec6d187cd0012))))))) (q (q (q (q (q (q (w 0x128424d84a5094e 0x5440588087002e 0x21401380050052 0x5e01480770216) (w 0xb422180491c61 0x28dc1b28b990012 0x48c35981690576 0x323c00281510162)) (q (w 0x55c0148da30ff6 0x340a54027802e 0x2c408f823700a6 0xeda016c01702a2) (w 0x240eb811b018e 0x1fec6478017000a 0x119c6a5403f8052 0x274c0268d4a808f))) (q (q (w 0xac0238049014a 0xc1c18182ff031e 0x9c6478151005a 0x1f2c0ef8da300a6) (w 0x1fec01f811f05a6 0x3402016c0170052 0x3418183951e46 0x3341e68925028a)) (q (w 0x54405881df005a 0x47c0138157191e 0x1fec01f8053002e 0x1f62016c0291b46) (w 0xd0432b81ab069e 0x2b41dd81bf1126 0x3340cd87cb02a2 0xbfc0c7802b124a)))) (q (q (q (w 0x163c006810f0606 0x9c003800500a2 0x1fec01f8053023e 0xa46d18c8f002e) (w 0x24e46c4881c808f 0x364c2b4870b044a 0x1f742ee804707ba 0x1f2401687db0faa)) (q (w 0xb8c3e88067012e 0x43c18387e30606 0x14028858f001a 0x14c08f8027000e) (w 0x1fec00b8da3007e 0x93c056402d8052 0x63c015802d13a6 0x249418182ff019a))) (q (q (w 0x1442c7800d021e 0x9c647800502a2 0x14c00b811f000e 0xa46d187fb007e) (w 0x32c17f8144805b 0xac0dd8998808f 0x14c02381d3031e 0x1fec01f811f1b46)) (q (w 0x54400b8029191e 0x14601580aa809b 0x3406689f10085 0xc0c0a5814500b6) (w 0xb40248051031e 0x47c0298047009a 0x5c0a88027007e 0xa46d187fb191e))))) (q (q (q (q (w 0x8fc0f8847e804f 0x3346b0857f01c2 0x2408f81d3028a 0x62402e8303033e) (w 0x140a880b1031a 0x368c3fd8c8f002e 0x36f2016c0270052 0x11c0c780270552)) (q (w 0xa464787fb023e 0x9e0168151002e 0x63c01581bb0c31 0x36c0638047028e) (w 0x54401380090236 0x1fec6478017000a 0x9e01680291b46 0xd040c782650191))) (q (q (w 0x36c063885f0056 0x24449801f0236 0xb4013805300be 0x54464787fb1b46) (w 0x1600b80050052 0x5ac2508eb110c9 0xa40a880b1035a 0xea00fc0a7000a)) (q (w 0x15341938865058e 0x29c0d684a10aa2 0x140a880b10052 0x5cc05b401f803e) (w 0x12842a88a21003e 0xa40a880b1035a 0x160538005002e 0xc72d83591921)))) (q (q (q (w 0x6d40df85768007 0xb9419e84b4802f 0x2c43e9401f975e 0xa60e687c8804f) (w 0xae3eb80b10f25 0x714277858909f9 0xee0588456805b 0x1dea013c651004d)) (q (w 0x154c4c0816f049a 0x20ac5e380010dea 0x1540be8bd90fba 0x1f3c1dc85250fa2) (w 0x8e40d987e302f6 0x24b43e680b11a7a 0x9c01d84870162 0x241c3e3403f8056))) (q (q (w 0xa8436183b9031e 0x24b411c817b0022 0xac058803b007e 0x3c0c0004011804e) (w 0x5ec15082f7031e 0xcf401d80270472 0x440a885530026 0x24b4015848700aa)) (q (w 0x138c17d40118162 0xee05889408057 0x34f201fcb150fe5 0x2acc01d40438162) (w 0x126155803a808f 0xa4c2ae836d0059 0x13f428c83ab0256 0x11c03084c70992)))))) (q (q (q (q (q (w 0xb601d82750092 0x12605881af0075 0x2cec2aa85570f91 0xca437787750e7e) (w 0x24b415182c505d2 0x1f8c3e887cf0fa6 0x1240c784b90fba 0x39dc3ea852d0366)) (q (w 0x9c11c80b117b2 0x15ec04a404d8076 0x1f34190857e80a3 0x1be41968bc70432) (w 0x58c0ae872f0f5e 0x1f5c00885b907ba 0x2c415587d30a42 0x3ba02dc7e30076))) (q (q (w 0x1f243d787cd1d2e 0x227c17a82e90ef6 0x1be44c0832908b2 0x1f740b1872f0e52) (w 0xb43f1805b1382 0x14843eb82ab008e 0x2f6405887d31cee 0x1343e7892d0076)) (q (w 0x2c469e80270162 0x247444c87dc805b 0x1be4196821913c2 0x236427185350e5e) (w 0x4643f1827500c2 0x1f5c01d80110d4a 0x1240c7892d17b2 0x149401d80b10472)))) (q (q (q (w 0xb43e780271c36 0x50a008c0b11a7a 0x2972016c03b0162 0x154c25784a9006e) (w 0xb42dc800100ba 0x323c0aa82f700aa 0x9c11c801102a2 0x115476540118076)) (q (w 0x1747818f010792 0x460088042804f 0x1e6400880b103f9 0xb65c68db08023) (w 0x2c449682ad0021 0x9bc49a40118076 0x1f2201bc00901b2 0xc4409f403b81da))) (q (q (w 0x68c25f40438346 0x1260178422808f 0x4ec1088bd9006d 0xde12181a3152a) (w 0x2bb2026c0110731 0x63a02ac0111026 0x1c1ca82f108de 0xf2a02dc15f02fe)) (q (w 0x2d041a0834b0b0a 0x5d402d800904de 0x29cc5558bab0582 0x25b202dc17f02be) (w 0x22c004807b0636 0x280c129405d8022 0x2e3c3d080170126 0x16c20082690942))))) (q (q (q (q (w 0x5e157835502ea 0x16e1aa83eb00b9 0xc9202ec0111a21 0x196008817506aa) (w 0x10da038c0430f91 0xeb416140778022 0x24d40e18de103f2 0x1f2400881a30622)) (q (w 0x8444082b2810b 0x4403c800311c2 0x166414280e68007 0x10c74e804b00a6) (w 0x68c10a89bd12da 0x124021402180f2 0xb43e440438346 0x108c05f84e0805b))) (q (q (w 0x1260d189350912 0xf4a025c01119e1 0x14e008834b07fe 0x2203cc4770911) (w 0x21e555808906f2 0x2243598a3514bd 0x106c4b480088127 0x25e0088111012b)) (q (w 0x236a01bc0370f91 0x141404a40a5844a 0x25600886b30222 0x22053c0110805) (w 0x280c18b40a988f2 0x2544ea86a10942 0x2b045b58c010a92 0x13e408886b3029a)))) (q (q (q (w 0x27cc25a40958022 0x54a055c4f509ee 0x5a404b84d91196 0x1acc5b580ab085e) (w 0x25604a80110222 0x5440b5826d05ed 0x15b419440ab8022 0x12aa058c5bd015b)) (q (w 0x25741a040b78022 0x1f2205ec011115a 0x3ec28f408b8116 0x10ec08484d91336) (w 0x443598111000e 0x31b431d89d2817f 0x30e2e3867311ba 0x63c12182a11d01))) (q (q (w 0x31e2dc8a5103a2 0x274c3d384990b51 0x18fa063c583018e 0x7bc47240c992b2) (w 0x1a9a065c0111a22 0xe7c0c740cd8022 0x34e1ee82a1026e 0x24206bc0e304e1)) (q (w 0x1ef422240918556 0x7b425183e081b3 0x39e0d38e5481b7 0x5845d7850708fd) (w 0x2a72074c01104ee 0x3a2076c2a10ae2 0x1b4c10c8107052e 0x442518bcc81df))))))))) (q (q (q (q (q (q (q (q (w 0x1e603c857881eb 0x19fc45e8139196d 0x1d9c16540fb8022 0x137412e8627021a) (w 0x440888cdf1bea 0x9d41f7876a8203 0x31a083c0110d66 0x30e2c180c303de)) (q (w 0xf6c2a186270159 0x2b617486b30222 0x1d24276860505dd 0x1acc1cd801e818f) (w 0x184535401f8222 0x4433f8ab680c3 0x5d424c813c8213 0x6142e2410b8022))) (q (q (w 0x3a843f1410f8e7a 0x4663ea877b0fba 0x1841f783af0481 0xe1c1d784ac80c3) (w 0x3dc405a411f85fa 0x198c1fc805f00e6 0x235a02fc01106aa 0x1ebc171805f113a)) (q (w 0x260449c81130d1e 0x1ca439386bd1212 0x1fcc415872f0e4a 0x1f543f1891f0fba) (w 0x121c3ed87cd0fae 0x5d4030811f02ea 0x1f4c03b81a9036e 0x352c4a186590ca6)))) (q (q (q (w 0x7610c801c80bf 0x17e0bd805f0f95 0x29a030c6530099 0x7419a40738ca6) (w 0x383c1b182e30ef6 0x1f546a2845d0fc6 0x250c3ed87d10fba 0x184019805f00e6)) (q (w 0x3fc3e6401d8fae 0x1d1200ec01d00bf 0x743e54073985e 0x1064085401d82f6) (w 0x16fc2798c92816b 0xbcc2438d4681ff 0x1dc41ee89c111e6 0x3fe3ee80ff11da))) (q (q (w 0x100c6a282590231 0x4444e87e30fba 0x279417583368227 0x100c3ea8d4506ea) (w 0x8ac4c089391652 0x309c3948727045e 0x227408984870a72 0x3fc3d7816d0ef6)) (q (w 0x1f743f1882b125a 0x158c32e817b0f9a 0x740308d4b0022 0x250c01987db0ca6) (w 0x19fc738401d8fae 0x3fe008847a8067 0x1522089c0110aa1 0x441ec41198022))))) (q (q (q (q (w 0x48e008854c8243 0x11fa095c01107ad 0x4445d412f8022 0x4e60088a48826f) (w 0x298a09dc0110439 0x44581413d8022 0x51600883a48287 0x2daa0a3c01118c9)) (q (w 0x441f141498022 0x53600888fa8297 0x30020a7c0111765 0x445c341538022) (w 0x5660088ca282af 0x21f20adc0110835 0x446d9415d8022 0x58e008898282c3))) (q (q (w 0x1aaa0b5c01119f9 0x44597416d8022 0x5f60088e5a82e7 0x3b320c2c0111111) (w 0x445f541898022 0x65e0088b8a831b 0x25a20cec0110611 0x44615419f8022)) (q (w 0x696008842e8347 0x1b420d5c0110ec1 0x4432141ad8022 0x6ce0088516835f) (w 0x1f120dac0110e19 0x440c341bb8022 0x15e0088056830f 0xc7a0dfc0111d91)))) (q (q (q (w 0x441be41c18022 0x71600885468387 0x5a20dec0110379 0x4404141698022) (w 0x4600883308107 0x328200ec05f0039 0x5365c78e35029a 0x6fc18281630025)) (q (w 0x6843e441638386 0x1fe100807e8343 0x1f220dfc201110d 0x8d43e4407b80f6) (w 0x4f6100813c8397 0x1f220e6cdc90f91 0x25b43e441d1952a 0x75e47287c883a7))) (q (q (w 0x1f220edc85d0f91 0x24c43e441df9e16 0x7ae10088c283cf 0x1f220cbc1970f91) (w 0x8b43e441ed8bde 0x7ce48887c883e3 0x6d2047c08f0f91 0x20443e441b58402)) (q (w 0x7e636787c883ef 0x1f220fdc20104b5 0x2343e441fd8646 0x73e0e787c8811b) (w 0x1072068c0d10f91 0x4fc3e442038402 0x7560ea87c8827f 0x1f22104c3110f91)))))) (q (q (q (q (q (w 0x11c3e44025804a 0x5e1008016808f 0x1f2207ac20101e9 0x34c3e440cb8196) (w 0x10e02187c881a7 0x1f2206cc0d90f91 0x1243e4420d9c52 0xe00187c88093)) (q (w 0x1f2202dc05b0f91 0x843e4420f8a26 0x26e100809a8043 0x1964100c0050fa5) (w 0x5ec3e5801d0423 0x250c0ff892c803b 0x84e6a5801d02f6 0x81a10ac00d171d))) (q (q (w 0x142210bc01d0ca6 0x79c6cd421d8ca6 0x61c3bd88b7056e 0x1f540f48af30f5e) (w 0x20ac3ee87db043a 0x7a457941e78fc6 0x33432981110faa 0x20ac0f381710f5e)) (q (w 0x84c3e687d10fc6 0x250c00e821717ea 0x194c25c8d9a82e3 0x5c46a5832f127e) (w 0x764a1801d17ea 0x1f2a063cb2b018d 0x86a00ec17b003a 0x5440088123081e)))) (q (q (q (w 0x5c600e87ce8023 0x280417b814302a9 0x492008c0110966 0x19fc1c8809d1646) (w 0x50e0b78186813b 0x2ae0a88cd70155 0x79e37286ef178d 0xd12109c9150231)) (q (w 0x139c5fd4217803a 0x88606f8216843b 0x1502068c0ab01a1 0x7ec1a0422984a2) (w 0x1e0af80070452 0x3e63f182e901f1 0x16f4479858b1b75 0x7ee74786b90dee))) (q (q (w 0x77427185bd1e31 0x1f440fd82e30892 0x7763e787d70fba 0x85a0fdc0610fc5) (w 0x6a41aa811f0006 0x352c030865317ea 0x250c14686590fa6 0x121c0398a4e8007)) (q (w 0x12b42aa80ad06fe 0x383c271891f0176 0x39dc41580030fa2 0x194c5fa87e305d2) (w 0x1f346a5817100c2 0x1f7414686590fa6 0xa3c73b40038fae 0x1f34329822503f6))))) (q (q (q (q (w 0x1f746a5800302e2 0x32643ee40038422 0x1ce3f187db0ef6 0x2fd403081710312) (w 0x3424f811907ba 0x1f346a5801f03fe 0x194c00186590fa6 0x2fd403940ad9286)) (q (w 0x4641ee806102e2 0x7c0ff800d093e 0x19643e987cd1a96 0x1864a186530006) (w 0x11841e280b302c1 0x1846df82b1048e 0x127c0068119015a 0x352c3e9801f03fe))) (q (q (w 0x194c14689430cb2 0x97a001c2110006 0x41436f401f820e 0xe02f800280c3) (w 0x1f040f7802d0f95 0x379a02fcbad0006 0x1ce00187cb0126 0x1f84039805b1281)) (q (w 0x17c5ec87cb00e7 0x1f2a02fc003175a 0x24ac03b40ad8006 0x2a604480a88167) (w 0x85a05dc1cf13bd 0x76400480bb0182 0x18c05482a1009a 0x17c49580b30aba)))) (q (q (q (w 0x39aa083cd3d015a 0x17408fc1ef1a0a 0x58608380ad1ec2 0x74c67282a1135d) (w 0x1220c4cf610556 0x37c03d82170172 0x41c05680630312 0x1662024c16100be)) (q (w 0x1c466d80b9855a 0x3d840f78d0502c3 0x3d84024811e8313 0x42a024c107015a) (w 0x582085c1a90676 0x3d845ec80a700b6 0x17c0248107015a 0x12402680a70442))) (q (q (w 0x37c14f80d88093 0x7402dcda3191e 0x17e00180490f96 0x6b206cc6510401) (w 0x7540e78f5b0382 0x36405482a1031e 0x15746d180df03be 0x1400e805f175a)) (q (w 0xc02487cb00fa 0x368c01087fa80bf 0x1f2c02d800502a2 0x12402f801d0006) (w 0x10640d984248043 0x940048469093e 0x1740cb82bd013a 0x1dc05684730042))))))) (q (q (q (q (q (q (w 0x210c05080ba804b 0xd82024c9571402 0x4ac024833b17c6 0xa840f1818f0242) (w 0x126012808b0042 0x16e07184350789 0x117c14982970189 0x4641fd8405141e)) (q (w 0x3d1c26b84d5099e 0x336c004805b02da 0x22c02482a70112 0x844ab82ab004a) (w 0x10640f182128093 0x255c33a8469093e 0x11a202fc4730042 0x17c1538ce700b6))) (q (q (w 0x8423989570092 0x1c8a024c025015a 0xfec09683410346 0x76423a80a30012) (w 0x124012808b093e 0x16e0108bad015a 0x17e0d6816b06c1 0x2202dc05b1a79)) (q (w 0x1ec045807d83b2 0x124012805b1a7a 0x1947954025815a 0xb2024c0250042) (w 0x37c672405b83de 0xba40cc8219022a 0x16c10387e31056 0x743f087cd0fba)))) (q (q (q (w 0x2b41678f610042 0x44a02dc049004a 0xab4336815902f2 0x1640eb80df079e) (w 0x12400e81ef0312 0x8402d8031015a 0x3d840b04065804a 0x121c13d80f280f7)) (q (w 0x1a2c0ac873d0f32 0x1ebc27582ad01aa 0x1b041ee83ed07e2 0xba401c83391272) (w 0x1bc43798c99053a 0x1f543f185bf04de 0x339c07c877b022a 0x1ec06f87db0fba))) (q (q (w 0x19405382070f9a 0x19740ff80310fa6 0xb3c010801d00b6 0x960568049004a) (w 0x8400e80d11281 0x2ea010c025000a 0x840f6818f020a 0xc603e805e804b)) (q (w 0x63a01cc251009d 0xe44e280610786 0xc467382a104de 0x1dc08882a1004a) (w 0x24ac5d68063019a 0x177a012c0ad0042 0x34740c781ef020a 0x8447f82a10556))))) (q (q (q (q (w 0xc605680251ec2 0x2b40188bd900e5 0xf3c2dc4031804a 0xa8473c8347027e) (w 0x947b080310b06 0x22010c021015a 0xf7444e817d036a 0x961aa87dd0896)) (q (w 0x26941fa813d133d 0x943eb826913fa 0x25041aa817503b2 0x963e587e10c8e) (w 0x1343f18d451db9 0x1f2c32389410126 0x2eb43e687cf0fc2 0x5a018c003003a))) (q (q (w 0x1f5c32389410126 0x843e080250062 0x1f8400187cb175a 0x250200bc01d0f9e) (w 0x5e00b8005800a 0x1f3a012c92b0099 0x54c2db81c7014a 0x43408e82270a3e)) (q (w 0x9bc141803909c2 0xe4409287dd0012 0x18c010801d0112 0x4ba018c15f002e) (w 0x150c5d780bd048e 0xd0420f82b1048e 0x269400b815d0256 0x241ca87d70266)))) (q (q (q (w 0x18c00e8baf07a2 0xc469e815f002e 0x943e680ad1256 0x121c1e889a48073) (w 0x1f540998bed030a 0x89469e80ad003a 0x5c43eb80210fc6 0x1f3401280ad0062)) (q (w 0x963ee80391256 0x13f41ea805300fd 0xc60448391024a 0xe242e68301037d) (w 0x39ac01881a9016a 0x8400b80ad00c6 0x98c7354031804a 0x2b40318391024a))) (q (q (w 0x2fb201cc025002e 0x1f8c1128e6b00ea 0x1f343ee87d70faa 0x84018803902e2) (w 0x2a140204031804a 0x2a8c5d88453000e 0x94018815f02fe 0x5c05680630042)) (q (w 0x960ff8e6a800f 0x2f6400380b3002e 0xab464740078166 0x7400b80ad0063) (w 0x10600e80308073 0x45a024c039000d 0x14e0b8804f8156 0x5c00e80070092)))))) (q (q (q (q (q (w 0x91420b8c18800f 0x5940a080ea8093 0x1394024801b0106 0x227404f405b80c6) (w 0x136c041805b090e 0x6c13780090112 0x1f8c272842b0092 0x1f643ed8385044a)) (q (w 0x1f343e787dd0fae 0x18c00e855d1256 0x840038017015a 0x9bc14183aa8037) (w 0x12603180890012 0xf742de8f710d45 0x1b4c62688ab05c6 0x15ec243866700ce))) (q (q (w 0x5d408580870322 0x7bc7358d050d8a 0x7243f1804d044a 0x1f743eb87db070a) (w 0x7400d87cd0f9e 0x8400380ad002e 0x5c012892a8037 0x1b242c0401b8036)) (q (w 0xd9c0058565032a 0x2b844dc86d30362 0x1f8c41582e90a22 0x8940e4801b009a) (w 0x1f343e787dd0fb6 0x5c32e8003003a 0xc4003c021000e 0x13c00e80ad002e)))) (q (q (q (w 0x5c00e80070f9e 0x2e033812a800f 0x1c1de81bd0db5 0x15200dc245002e) (w 0x105c0b28501138a 0x55c00d855d09ca 0x741fe82450092 0x5c0568063077a)) (q (w 0xa54097401b800e 0x310c5d780dd048e 0x27140a98ad6804b 0xa0c72282b11886) (w 0x2408880ed04de 0x26e2018c0630112 0xfdc10c8c3d0016 0x26e2005c58304ee))) (q (q (w 0x1dec095822300ce 0x271400480570716 0x34f406e81d9004a 0xba40f38ee504ba) (w 0x724495801b0fc6 0x2b403180b30fb6 0x1f3400b80070042 0x39aa00dc01d0f9e)) (q (w 0x8743f14025836e 0x2f64018804d0faa 0x1f3c3eb801b004a 0x2b400b801d0f9a) (w 0xba40054025800e 0x1f6c2f087e30392 0x1bb407b8ad70132 0x10043e687cf0036))))) (q (q (q (q (w 0x8400b801d004a 0x14c01c8007800e 0x1e00b801d000e 0x23cc6ee804b123d) (w 0x1f8c17483290dee 0x1f343e887dd0fae 0x2e0b8805d000e 0x5e07d806b0011)) (q (w 0x39a200dc58901e9 0x76a010c7e1005a 0x1d52012c12f15a6 0x1174334876d0b7a) (w 0x19d41a1818f0702 0x2d54150857b0abe 0x1f6406580cd00b2 0x1f6c3ee87d10c9e))) (q (q (w 0x1c3eb80210556 0x39ac00581ef015a 0x83c03c8024805b 0x7443368e6b1ec2) (w 0x193c3ec8f6103ae 0x20ac1748ae10432 0x7bc010802d0fc6 0x1f5c3e883e50f9a)) (q (w 0x1c00581710fba 0x1cec3cd4021815a 0x95c012c48f0922 0x19d427e8b2d0746) (w 0x142016c3e50896 0xd0c2e08575004a 0xb43ea83c113b6 0x1dd43cc8b6f0322)))) (q (q (q (w 0xab400d889512b2 0x193c73587d91bd6 0x8941c287e10fc6 0xf9401081c90896) (w 0x1f443ee87d70fb6 0x7bc05687cd02e2 0x86003800b003a 0x43451a803b0ab9)) (q (w 0x1acc0b4819f0202 0x3392012c11105d2 0x3f40128d3d1ec2 0x138c48f821902b6) (w 0x383c57087af0ef6 0x20ac17488ed1932 0x1f6c1f2804d0fc6 0x1f3c3e887dd0fae))) (q (q (w 0x1c005801d0f9a 0x1f82012c021015a 0xe1422587e303ba 0x1f743eb87db07ca) (w 0x943e687cf0fa2 0x1c00e800b0042 0x86445837a8017 0x1c419c82051d49)) (q (w 0x24ac05340259ec2 0x11d400682de805b 0x1e1464c88328063 0x1f347a0877a8073) (w 0x24416a87e302e2 0xa84003800d0062 0xb4495800b00ee 0x1f745d68d3f015a)))))))) (q (q (q (q (q (w 0x20ac0cc402d8fb2 0x7443f1821905d2 0x3947b0804d0012 0x191c616808501c6) (w 0x1f2c3ee87cd0f9e 0x2c00187e11282 0x1b32018c02d003a 0xee18687af05ce)) (q (w 0xec69781770ef5 0x2541128e770faa 0x1f3c3e88647185a 0x25043e587dd0f9a) (w 0x2c00380030fc2 0xc400e802d0ac6 0x63c59c8f6e8063 0x3d8415082ab0182))) (q (q (w 0xee01880ad005a 0xd0c37780c90ef5 0x86407f832d0fa2 0x10c017820d038a) (w 0xb3c00380330076 0x127c150813f00ce 0x2c01886510fa6 0xce01680ad1ec2)) (q (w 0x8643e881e50ef5 0xf1407180fd041a 0x16403c857b0686 0x19c01981ef03ae) (w 0x19443e982a1027e 0x3d840058031000e 0x1182019c02d015a 0x33c6df82470562)))) (q (q (q (w 0xf4415682a11532 0x50c003849f001a 0x29c00e8143076a 0x2b401982070062) (w 0x1cfc3ea403b8016 0xe419486ef0eea 0x1f8c2ac87cd05d2 0x3432d82d50dfe)) (q (w 0x158c003800308c6 0x29c03b82cf0cba 0xb401982070062 0x3601d800b015a) (w 0x1ec00a80b90101 0x1dc01d800d004a 0x1c05680cd0066 0x87a006c031005a))) (q (q (w 0x13143f1837f0542 0x1f543d78013018e 0x1b9448482cb0c12 0x16bc0568e8f0dde) (w 0x63c2e786a08027 0x89c1508673122a 0x52c3e6801305c6 0x7424f82ab0096)) (q (w 0x5c40a186510fa6 0xd45704013815a 0x102421481ab044e 0x282c54c83dd1b7e) (w 0xc40a18007003a 0x5600682250016 0x96112891711b5 0x543e685af0326))))) (q (q (q (q (w 0x5c400981ef0036 0x1f4c006802d0286 0x4e00580310ca2 0x48a00ac06900d5) (w 0x6e24f81030666 0x53c45e80150011 0xc432887d3093e 0x22e200ac02d0016)) (q (w 0xd0c4b040338dde 0x34bc32887d3028a 0x543ed4035800e 0x22544ac80351182) (w 0x1a409c82d50066 0x5c43e6801b02f2 0xab400986e11a5e 0x7432887d3093e))) (q (q (w 0x2b4018802d000e 0x462009c00b001a 0x43f189ed07ba 0x3a3c37a89810fb6) (w 0x4d41138171044a 0x340098bd9003a 0x6005802d0062 0x741718449044d)) (q (w 0x5cc0578b00802b 0x1bc0e48ee511b6 0x1f340f587db00da 0x1bbc44a86e50fa2) (w 0x540b882251d1e 0x50c00084af1416 0x345ec8563000e 0x444005802d0062)))) (q (q (q (w 0x225404d401b8026 0x6c0b880070066 0x34016801317b2 0x89c48a80148037) (w 0x16bc0124015803a 0x425780150f9a 0x2f6400d81710286 0xb4009800b0062)) (q (w 0x5dc3ed4001801a 0x1f343e887d50ef6 0x89400080071a5e 0x4c5ec801b02e2) (w 0x63ee802d001a 0xab40aa400b800a 0xab417b400d830e 0x43e5800b003a))) (q (q (w 0x1043e540138006 0x3400580030002 0x2c0a8801d0026 0x600180010f96) (w 0x138c48f86b3012d 0x1f8c174894116ea 0x1f5c3e787cd0fc2 0x2f64005c04d003a)) (q (w 0x45d680b711fe 0x6409b8de6801b 0x2d0c0c7840b180e 0xaa40068023053e) (w 0xc3e587e10002 0x1b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966266),(1,1523767),(2,2031649),(3,1695930),(5,614088989910975173029912264736),(6,74960263725564691095887904),(7,70730536237639808068935794),(8,1139547610023460897),(11,616565172073575535324156895366),(14,1581242),(15,9335174030109829611634),(16,24181431293143940868603918),(19,616566985867926131068355354738),(20,102815948431406),(21,12987624843759246835744),(23,113259563843727),(27,614091105789413929957291081774),(30,544759510679549845812714528907),(31,37782510941183410327478304),(33,571990564692568877030691463214),(35,5030617007466550293346858233430062),(38,2072690),(44,1040455772025577518),(56,1040432129304018990),(59,1925234),(70,1085496714423746606),(71,8523413676186322133038),(74,337598992590241422202785987684078179508338),(76,139104932995244),(83,1794162),(86,1523894),(88,8744319704667785756704),(95,343044673616614768745893196743671584743538),(97,76473745654668520271782003),(102,250),(105,9187564032778067124270),(107,8486470661088258187378),(108,942113),(109,76171514199764863985311859),(115,1044962121572868231),(116,5111783787106089062127956420378739),(119,188591534561767633351666293580703534429275849499131936),(127,118761685926086),(130,132503030833198),(132,1058466873409683661),(135,2434178864865911650498078105501768),(147,102265051635847),(151,118761685926038),(152,100617462112370),(157,1532018),(159,98967187734574),(163,2072763),(164,1040449725516931207),(166,1085491219684130973),(167,1040450275608289415),(170,105563586494497),(177,1135044011470102688),(180,990912328974418034),(186,127008090284239),(189,1581239),(193,579421827794561834545716781070),(197,8597025012095827361942),(198,1925307),(205,842273747042017394),(206,981902925864427635),(208,100616522227758),(210,8634067138824910782578),(215,1794235),(219,1121528813870309583),(220,623997648529084118404787978426),(221,9187446939189165613191),(225,1121528813467205789),(226,594279228978066643760893263987),(229,97318390079534),(230,132503232192558),(232,96768164454446),(233,1040432130646196270),(235,1044962122311065646),(237,7932924208293585436718),(240,75264524637605817912795250),(243,1418702606461001760),(244,128657490829387),(247,15705333875),(248,1040455773166034990),(249,1058449279075696686),(251,842269897073451054),(252,932338592495321134),(254,8523238035799512604718),(256,704545),(257,91282533321924391461052430),(259,16980385906),(260,1040432131384459310),(261,9187514494833447780466),(262,7600851283172352196654),(266,72846082648517507166765170),(269,105563586183201),(270,5050916748228279694517825171841056),(285,97318121644078),(286,8855477611153885683919),(293,465519862336850895076083253388),(307,16980385979),(313,623997044324473768516387455091),(359,1499200),(365,16846184635),(368,72846267147486191104483442),(400,76171514199766513923522731),(412,1040432131183132718),(422,1117015867454496920),(427,1017933926738837618),(438,127008157278374),(439,8597196169775274377330),(454,37782510941179012280967200),(462,76171514199764863649734771),(479,1058448728715903022),(484,9187564043225643262066),(520,9187564045973415370897),(531,9298280537015010918515),(544,14698602610),(547,986406526230118514),(603,1445699466153213966),(617,842273747041992818),(632,100617394946201),(677,8117414163180929843339),(695,8302030246898272804978),(703,8080516178031825715357),(727,119857236893723),(732,1121528813870252205),(790,36272091640008663909163026),(857,120410953375858),(882,3383611),(1052,75264118786712700137881800),(1094,136349643186265),(1098,3383599),(1103,111225787599529898595065903),(1114,13577938677313427013680),(1123,1441187618846146589),(1145,3514721),(1151,2031731),(1158,27808651491857247890653210),(1167,138553499271261),(1173,1884275),(1184,2031830),(1216,3481969),(1224,1441187618040840209),(1232,4612208486566060326944),(1248,131955220553809),(1257,132505379938449),(1264,139105000104109),(1320,1121528813870252208),(1341,37782916796576828725092377),(1356,1121520017039089872),(1369,136901479989416),(1441,132503232192657),(1470,127008761258150),(1482,9298244509318174744777),(1494,2031846),(1506,1085491219280551951),(1507,1441220604597854240),(1516,15772475506),(1527,842273747646120104),(1533,5050916748228279694518374927654944),(1558,1925241),(1594,1121528813870399686),(1607,123158188458017),(1614,103916399558813),(1616,123709890822301),(1644,10403111055),(1654,9298023808193931911324),(1678,1121528813870399654),(1687,113259361722383),(1693,1884247),(1694,1884374),(1698,138553095626845),(1739,12986944725439192760337),(1745,123158188392481),(1749,842273747645841542),(1758,1491059),(1779,1753209),(1827,75564763632450092364177562),(1845,1753203),(1851,15503081578),(1854,1661890389269143584),(1906,11585037196439035723823),(1929,23878683284360327426474001),(1949,119311173255368),(1968,127005875298350),(1969,13577312604388730609711),(1975,96768433111086),(1988,2398346977998295793690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2a009c647006d 0x2e3f08647185a 0x560008941029a 0x69c1a6836d1e75) (w 0x5400cc14f0292 0x345d68941029a 0x3600187cb0002 0x64006816f0015)) (q (w 0x59c0b78bad1282 0x2e00187cb001a 0x744004800f03e1 0x10c0e6802f17b2) (w 0x38410480710672 0x1f2c7b08001000e 0x1f84006cde70006 0x132007cbad0016))) (q (q (w 0x8643f1820d0086 0x1f34003832d178e 0x1f2c7b0801d0f9e 0x22346cb40158006) (w 0x152c01e81d28033 0x4c4142828703b6 0x25040e68ca10412 0x81c0538047172a)) (q (w 0x643eb88ff17b2 0x3c00a86f711e6 0x1dec00387d10002 0x2eb400187cb0016) (w 0x2254101400f803a 0x34bc4c88c2d0dde 0x1f84005877b001e 0x2e003801d0f9e)))) (q (q (q (w 0x34007c0130001 0x2eb400187cb0fc2 0x1f5c04a8214801b 0x191c4a08c2d0032) (w 0x400781790ef6 0x1f4400187cb0fc2 0x1bdc4798bad000e 0x1f343e7800d118e)) (q (w 0x3600e800b0f5e 0x3e2408684470b5d 0x250473b80e10392 0xc3e587e10c8e) (w 0x1f343e787af05ce 0x254015400f803a 0xb3408685af02d2 0x1b944798e770392))) (q (q (w 0x1bdc3238941185a 0x2eb400788c70dde 0x2c3d782e7001a 0x1f3400187cb0fc2) (w 0x14003801d0f9e 0x143c2c68426800b 0x1c54c88390ade 0x1f52005c49f0002)) (q (w 0x11043f180d3071a 0x1f34327801f0416 0x1f64003801d0f9e 0x1400187cb0002) (w 0x7c0dc82e0801b 0x3340038077014e 0x1f5c327849f0002 0x363ec8005001a))))) (q (q (q (q (w 0x49a007c2ad0f31 0x6ec22381090a06 0x7c05f800901ca 0x35c002820b0002) (w 0x1acc00380030f96 0x9740f382c88027 0x15743ed83570392 0x1f8c174800d0026)) (q (w 0x1c3ec864f003e 0x1f3c3e680050002 0xf7c0874013803a 0x29ec4d08491091e) (w 0x1674174803f071a 0x123c31640158bca 0x2bc174803f1342 0x7a40e48ee5121a))) (q (q (w 0x35140f380150fb6 0x1f8c17480130faa 0x19743eb864f003e 0x1f4400e87cf0f9a) (w 0x3400787d9000e 0x400280030f96 0x104431380b0801b 0x63c17481790cde)) (q (w 0x1f8c41c800b06de 0x78417082a102c6 0x127c155892b003e 0x1c00780f1001a) (w 0x743e787cd0002 0x34f400280030f96 0x7bc046818e8017 0x75c1508f610556)))) (q (q (q (w 0x360008583015a 0x88c33986750305 0x1dec69783dd13c2 0x404c80c30b72) (w 0x1f4400e87cf0f9a 0x39c00b400f800e 0x64407740138b06 0x1f6c0f781c91a3a)) (q (w 0x1eba00ac7e305d2 0x2fec279891f0026 0x12da009c7e30fae 0x2f1407f8bc70686) (w 0x127c54c839d07ba 0x39ac00a80db0026 0x4006800f0fc6 0xc3e580050016))) (q (q (w 0x1f4400e87cf0f9a 0xc847b7400d800e 0x2f647b081cd009a 0x8743ea400f8542) (w 0x1f5c1e48455034a 0x2d0c528841313a6 0x1f8c1748f130ef6 0xa8400781c9009a)) (q (w 0x1f440068e7717b2 0x2c3e587cd0f9e 0x40038003003a 0x2e06c8007800a) (w 0x746d1801102c5 0x13c2006c1510002 0x323c69d82a1004e 0x34005821b0386)))))) (q (q (q (q (q (w 0x1c0a882010f96 0x4001801d000a 0x2001c1470003 0x1a040004005835e) (w 0x2e08d8000800f 0x2006c2d70001 0xb44000400f8052 0x4e09d80008023)) (q (w 0x200acbef0001 0x327400040179c8e 0x6e0c680008033 0x200ec4d30001) (w 0xefc000401f83e6 0x962bf80008047 0x2013c1f70001 0x62c000402984ce))) (q (q (w 0xb60fe80008057 0x2017cdab0001 0x66c000403185b6 0xaac0078ab28003) (w 0xce4958012801f 0x5201ac1c5025d 0xba00ac23b0396 0x540138f6f0342)) (q (w 0x9e47f8012802b 0x33b2017cdbd0025 0x1c011801f002e 0xd40c0400782f6) (w 0x7e40fa824b06ba 0xa6c01580150022 0x23c156817b005a 0x3343368b7d00b2)))) (q (q (q (w 0x1c0f781d7000a 0x7400182ab1ede 0x9c7b082a1001e 0x32008c02f0066) (w 0xaac00882950032 0x360178027001e 0xcb437a89811169 0x75c2bd800d02aa)) (q (w 0xc00e800703de 0xab415582cf02f6 0x9c0078f6f0432 0x1e01780331ec2) (w 0x2c004819d1cd5 0x3c1558001004a 0xa8409f8007008a 0xcc0178f61004e))) (q (q (w 0xb400281288003 0x1c022800119b2 0x3d8401382a1027e 0x63a000c033005e) (w 0x3c7b78001020a 0xbc7b082ab0542 0x2a62000c033004e 0x3d8c1ee857b084e)) (q (w 0x227a002c49f113e 0x270400187e31cfa 0x1f3c00d87db0fae 0x43ee8dbd02f6) (w 0x39ac73e8004800f 0x1f6c01487e30b7e 0x1f740bd87cf0036 0x23fc0038dbd0002))))) (q (q (w 0x9246978020800b 0x16e407483dd0432 0xd0c150818f052e 0xc463a857304e6) (w 0x1f3c06685830556 0xc00087d102f6 0x24ac47f8dbd000a 0x7bc11e81748003)) (q (w 0xe73580010036 0xc00081b711fd 0x4c06c892b1cd6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h59 h79 h92 h95 h119 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4049,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1129,Z2045,Z2912⟩,⟨(R Z348 u79 79),(R u82 Z1322 82),(R Z2220 u123 123),(R u127 Z3165 127)⟩,⟨Z606,Z1533,Z2363,Z3639⟩,⟨(R Z828 u79 79),Z1866,(R Z2671 u50 50),Z3902⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,Z1189,Z2064,(R Z2961 u123 123)⟩,⟨Z399,(R u92 Z1424 92),Z2256,(R Z3227 u128 128)⟩,⟨Z653,Z1552,(R u127 Z2411 127),Z3741⟩,⟨Z960,(R Z1904 u97 97),(R (R Z2721 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,(R Z2115 u97 97),(R Z3015 u114 114)⟩,⟨(R u65 Z450 65),(R u92 Z1444 92),(R (R Z2299 u47 47) u61 61),Z3434⟩,⟨Z716,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2466,Z3803⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z1979 u47 47) u55 55),Z2756,Z3957⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,Z1262,Z2166,(R u59 Z3074 59)⟩,⟨Z548,(R Z1499 u95 95),Z2328,Z3561⟩,⟨Z795,(R Z1796 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3855⟩,⟨(R Z1070 u81 81),Z2014,(R Z2804 u114 114),(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),Z2052,(R u59 Z2928 59)⟩,⟨Z353,(R u92 (R u82 Z1329 82) 92),Z2229,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u92 Z610 92),Z1538,Z2368,Z3680⟩,⟨(R u82 Z906 82),Z1881,Z2681,Z3908⟩⟩,⟨⟨⟨Z177,Z4078,Z177,Z177⟩,Z1197,Z2091,Z2966⟩,⟨Z403,(R u92 Z1428 92),Z2261,Z3317⟩,⟨(R Z666 u79 79),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u127 Z2422 127),Z3761⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),Z2733,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4124,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,(R u34 Z2125 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z489,(R (R Z1469 u31 31) u61 61),Z2304,Z3498⟩,⟨Z720,Z1777,(R Z2482 u128 128),Z3816⟩,⟨Z1038,Z1985,Z2782,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z307,Z4157,Z307,Z307⟩,Z1271,Z2197,(R u92 Z3112 92)⟩,⟨(R Z560 u79 79),Z1504,Z2333,Z3595⟩,⟨Z815,(R u34 Z1813 34),Z2623,Z3873⟩,⟨(R u18 Z1081 18),Z2021,(R (R Z2881 u55 55) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1177 u95 95) u119 119),Z2056,Z2947⟩,⟨Z386,(R (R Z1362 u28 28) u31 31),Z2241,Z3209⟩,⟨Z627,Z1542,Z2374,Z3697⟩,⟨Z917,Z1892,Z2692,Z3914⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4108,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1202,Z2100,Z2994⟩,⟨(R u1 Z424 1),(R u92 Z1433 92),Z2267,Z3323⟩,⟨Z671,(R u92 Z1644 92),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R Z2747 u119 119),Z3944⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,Z1228,(R u98 Z2151 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨(R Z509 u66 66),Z1480,Z2313,Z3525⟩,⟨Z777,Z1781,(R Z2486 u128 128),Z3829⟩,⟨Z1053,Z1999,Z2789,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z329,Z4163,Z329,Z329⟩,Z1280,Z2205,(R u127 Z3151 127)⟩,⟨Z565,Z1513,Z2343,Z3615⟩,⟨Z819,(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3878⟩,⟨(R u82 Z1109 82),Z2030,Z2898,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2060,Z2957⟩,⟨Z393,Z1381,Z2252,Z3223⟩,⟨(R Z639 u15 15),Z1548,Z2378,Z3733⟩,⟨Z950,(R Z1899 u97 97),(R Z2697 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4113,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1213,Z2109,Z3001⟩,⟨(R u65 Z443 65),(R u92 Z1439 92),Z2276,Z3335⟩,⟨Z709,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2460 u47 47) u64 64),Z3793⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2751,Z3951⟩⟩,⟨⟨⟨Z281,Z4137,Z281,Z281⟩,Z1233,(R u98 Z2158 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨Z541,(R Z1495 u95 95),Z2323,Z3543⟩,⟨Z791,Z1791,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3848⟩,⟨Z1063,(R Z2009 u119 119),Z2799,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z336,(R u18 Z1297 18),Z2214,(R u127 Z3161 127)⟩,⟨(R u92 Z597 92),Z1528,Z2358,Z3619⟩,⟨(R Z824 u79 79),(R u98 Z1839 98),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u82 Z1119 82),Z2041,(R (R Z2907 u119 119) u128 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2046,(R u59 Z2915 59)⟩,⟨(R Z350 u79 79),(R u82 Z1323 82),(R Z2221 u123 123),(R u127 Z3166 127)⟩,⟨(R u92 Z607 92),Z1534,Z2364,Z3644⟩,⟨(R u18 Z891 18),Z1872,Z2678,Z3903⟩⟩,⟨⟨⟨Z172,Z4075,Z172,Z172⟩,Z1190,Z2065,(R Z2962 u123 123)⟩,⟨Z400,(R u92 Z1425 92),Z2257,(R Z3229 u128 128)⟩,⟨Z654,Z1606,(R u127 Z2414 127),Z3756⟩,⟨Z961,Z1905,(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,(R Z2116 u97 97),(R Z3016 u114 114)⟩,⟨(R u65 Z452 65),(R u92 Z1446 92),(R (R Z2300 u47 47) u61 61),Z3445⟩,⟨Z717,Z1746,Z2470,Z3806⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z1982 u47 47) u55 55),Z2761,Z3958⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4154,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1265,Z2170,(R u59 Z3079 59)⟩,⟨Z554,Z1500,Z2329,Z3579⟩,⟨Z796,Z1799,Z2594,Z3861⟩,⟨(R Z1072 u81 81),Z2016,(R Z2805 u114 114),(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,Z2053,Z2943⟩,⟨Z381,(R u82 Z1332 82),Z2230,(R (R Z3199 u61 61) u64 64)⟩,⟨Z613,Z1539,Z2369,Z3682⟩,⟨(R u82 Z907 82),Z1882,Z2682,Z3909⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,Z1198,Z2093,Z2978⟩,⟨Z404,(R u92 Z1429 92),Z2262,Z3318⟩,⟨(R Z667 u79 79),(R (R Z1630 u31 31) u64 64),(R u127 Z2425 127),Z3762⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),Z2736,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,(R u34 Z2131 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2307,Z3500⟩,⟨Z721,Z1778,Z2483,Z3823⟩,⟨(R Z1044 u17 17),Z1986,Z2783,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z310,Z4158,Z310,Z310⟩,Z1273,Z2198,(R u92 Z3113 92)⟩,⟨(R Z561 u79 79),Z1507,Z2335,Z3596⟩,⟨Z816,(R u98 Z1826 98),Z2624,Z3874⟩,⟨(R u82 Z1103 82),Z2025,(R (R Z2883 u55 55) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),Z2057,Z2948⟩,⟨Z387,(R u92 Z1369 92),Z2242,Z3211⟩,⟨Z628,Z1545,Z2375,Z3703⟩,⟨Z935,Z1893,Z2693,Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4109,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1210,Z2102,Z2995⟩,⟨(R u65 Z434 65),(R u92 Z1436 92),Z2268,Z3325⟩,⟨Z701,(R u92 Z1649 92),(R Z2457 u47 47),Z3767⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R Z2748 u119 119),Z3946⟩⟩,⟨⟨⟨Z275,Z4132,Z275,Z275⟩,Z1229,(R u98 Z2152 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨(R Z510 u66 66),Z1481,Z2315,Z3536⟩,⟨Z788,Z1782,(R Z2487 u128 128),Z3830⟩,⟨Z1057,(R Z2005 u119 119),Z2793,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z330,Z4164,Z330,Z330⟩,(R Z1282 u81 81),Z2207,(R u127 Z3152 127)⟩,⟨(R Z588 u28 28),Z1515,Z2345,Z3616⟩,⟨Z820,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨(R u82 Z1113 82),Z2031,Z2901,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,Z2061,Z2958⟩,⟨Z394,(R (R Z1393 u95 95) u123 123),Z2253,(R Z3224 u128 128)⟩,⟨Z650,Z1549,Z2379,Z3735⟩,⟨Z951,(R Z1900 u97 97),(R Z2699 u114 114),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R Z2111 u97 97),Z3003⟩,⟨(R u65 Z446 65),(R u92 Z1440 92),Z2283,Z3337⟩,⟨Z712,(R u98 Z1735 98),Z2462,Z3799⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1955,(R Z2752 u119 119),Z3952⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,Z1234,(R u98 Z2160 98),(R u59 Z3042 59)⟩,⟨Z542,(R Z1496 u95 95),Z2324,Z3553⟩,⟨Z792,Z1792,Z2525,Z3849⟩,⟨Z1064,(R Z2010 u119 119),(R Z2800 u114 114),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z342,(R u18 Z1308 18),(R Z2217 u123 123),(R u127 Z3162 127)⟩,⟨Z598,Z1529,Z2359,Z3620⟩,⟨(R Z825 u79 79),(R u98 Z1841 98),Z2647,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z1120 82),Z2042,(R (R Z2909 u119 119) u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),Z2047,(R u59 Z2916 59)⟩,⟨(R Z351 u79 79),(R u92 (R u82 Z1325 82) 92),(R Z2222 u123 123),Z3175⟩,⟨(R u92 Z608 92),Z1535,Z2365,Z3651⟩,⟨(R u18 Z894 18),(R Z1874 u33 33),Z2679,Z3906⟩⟩,⟨⟨⟨Z174,Z4076,Z174,Z174⟩,Z1191,Z2076,(R Z2964 u123 123)⟩,⟨Z401,(R u92 Z1426 92),Z2258,(R u127 Z3255 127)⟩,⟨Z664,Z1620,(R u127 Z2416 127),Z3758⟩,⟨Z962,(R u34 Z1917 34),(R (R Z2724 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,Z2117,(R Z3017 u114 114)⟩,⟨Z455,Z1447,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z718,Z1763,Z2472,Z3808⟩,⟨(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),(R Z2776 u50 50),Z3959⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4155,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1267,(R u59 Z2173 59),Z3085⟩,⟨Z558,Z1501,Z2331,Z3589⟩,⟨Z797,(R u34 Z1810 34),(R u59 Z2603 59),Z3866⟩,⟨(R Z1074 u81 81),Z2019,Z2859,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,Z2054,Z2944⟩,⟨Z383,Z1341,Z2233,(R (R Z3200 u61 61) u64 64)⟩,⟨Z618,Z1540,Z2370,Z3686⟩,⟨(R u82 Z910 82),Z1886,Z2690,Z3912⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,Z1200,Z2094,(R Z2989 u50 50)⟩,⟨Z405,(R u92 Z1430 92),Z2265,Z3319⟩,⟨(R Z668 u79 79),(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2430 u79 79),Z3763⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),Z2743,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,(R u98 Z2145 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),Z2309,Z3505⟩,⟨Z722,Z1779,(R Z2484 u128 128),Z3826⟩,⟨Z1051,Z1988,Z2787,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z316,Z4160,Z316,Z316⟩,Z1274,Z2200,(R u92 Z3117 92)⟩,⟨(R Z563 u79 79),Z1509,Z2339,Z3613⟩,⟨Z817,(R u98 Z1827 98),Z2630,Z3875⟩,⟨(R u82 Z1107 82),Z2027,(R (R Z2884 u55 55) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),Z2058,Z2955⟩,⟨Z388,(R u92 Z1370 92),Z2247,Z3220⟩,⟨Z637,Z1546,Z2376,Z3704⟩,⟨(R Z941 u17 17),Z1894,(R Z2695 u114 114),Z3917⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4110,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1211,Z2103,Z2997⟩,⟨(R u65 Z437 65),(R u92 Z1437 92),Z2269,Z3327⟩,⟨Z706,(R (R Z1656 u95 95) u128 128),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R Z2749 u119 119),Z3949⟩⟩,⟨⟨⟨Z276,Z4135,Z276,Z276⟩,Z1230,(R u98 Z2154 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨Z512,Z1482,Z2319,Z3538⟩,⟨Z789,Z1789,Z2488,Z3831⟩,⟨Z1058,(R Z2007 u119 119),Z2794,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z332,Z4165,Z332,Z332⟩,(R Z1285 u81 81),Z2209,(R u127 Z3153 127)⟩,⟨Z593,Z1516,Z2356,Z3617⟩,⟨Z821,(R u98 Z1837 98),(R Z2644 u123 123),Z3881⟩,⟨(R u82 Z1114 82),Z2039,Z2904,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1186,Z2062,(R Z2959 u123 123)⟩,⟨Z395,(R u92 Z1421 92),Z2254,(R Z3225 u128 128)⟩,⟨Z651,Z1550,Z2380,Z3738⟩,⟨Z952,(R Z1901 u97 97),Z2700,Z3928⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,(R Z2112 u97 97),Z3004⟩,⟨(R u65 Z447 65),(R u92 Z1441 92),(R (R Z2297 u47 47) u61 61),Z3339⟩,⟨Z713,(R u98 Z1736 98),Z2463,Z3800⟩,⟨(R u82 Z1008 82),Z1958,Z2753,Z3955⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,Z1235,(R u98 Z2161 98),Z3071⟩,⟨Z546,(R Z1497 u95 95),Z2325,Z3559⟩,⟨Z793,(R Z1794 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3852⟩,⟨Z1065,Z2011,(R Z2801 u114 114),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z345,(R u92 (R u82 Z1316 82) 92),Z2218,(R u127 Z3163 127)⟩,⟨(R u92 Z603 92),Z1530,Z2361,Z3632⟩,⟨(R Z826 u79 79),Z1850,Z2652,Z3900⟩,⟨(R u82 Z1121 82),Z2043,(R (R Z2910 u119 119) u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2051,Z2922⟩,⟨(R Z352 u79 79),(R u92 (R u82 Z1328 82) 92),Z2223,Z3177⟩,⟨Z609,Z1536,Z2367,Z3661⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1880,Z2680,Z3907⟩⟩,⟨⟨⟨Z176,Z4077,Z176,Z176⟩,Z1192,(R Z2088 u33 33),Z2965⟩,⟨Z402,(R u92 Z1427 92),Z2259,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R Z665 u79 79),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u127 Z2420 127),Z3759⟩,⟨Z963,(R u98 Z1932 98),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1223,(R u34 Z2119 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z486,Z1455,Z2303,Z3496⟩,⟨Z719,(R Z1770 u33 33),Z2476,Z3809⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),Z2781,Z3960⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1268,(R u59 Z2184 59),Z3111⟩,⟨(R Z559 u79 79),Z1503,Z2332,Z3594⟩,⟨Z814,(R u34 Z1811 34),(R u59 Z2608 59),Z3868⟩,⟨(R Z1075 u81 81),Z2020,(R (R Z2880 u55 55) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2055,Z2946⟩,⟨Z384,(R u59 Z1356 59),Z2236,(R (R Z3201 u61 61) u64 64)⟩,⟨Z625,Z1541,Z2371,Z3688⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,Z2691,Z3913⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,Z1201,Z2096,Z2992⟩,⟨(R u1 Z423 1),(R u92 Z1432 92),Z2266,Z3321⟩,⟨(R Z670 u79 79),(R u92 Z1643 92),Z2435,Z3764⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),Z2744,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R u98 Z2148 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨(R Z506 u66 66),Z1478,Z2310,Z3517⟩,⟨Z723,Z1780,(R Z2485 u128 128),Z3827⟩,⟨Z1052,Z1991,Z2788,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z319,Z4161,Z319,Z319⟩,Z1277,Z2201,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1510,Z2341,Z3614⟩,⟨Z818,(R u98 Z1828 98),Z2636,Z3877⟩,⟨(R u82 Z1108 82),Z2028,Z2897,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),Z2059,Z2956⟩,⟨Z392,(R u92 Z1375 92),Z2250,Z3222⟩,⟨Z638,Z1547,Z2377,Z3725⟩,⟨Z948,Z1898,(R Z2696 u114 114),Z3918⟩⟩,⟨⟨⟨Z194,Z4112,Z194,Z194⟩,Z1212,Z2106,Z2998⟩,⟨(R u65 Z440 65),(R u92 Z1438 92),Z2275,Z3328⟩,⟨Z707,(R u34 Z1720 34),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1949 98),(R Z2750 u119 119),Z3950⟩⟩,⟨⟨⟨Z277,Z4136,Z277,Z277⟩,Z1232,(R u98 Z2157 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨Z520,(R Z1494 u95 95),Z2322,Z3542⟩,⟨Z790,Z1790,Z2499,Z3832⟩,⟨Z1059,(R Z2008 u119 119),Z2795,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z333,Z4167,Z333,Z333⟩,(R Z1286 u81 81),Z2211,(R u127 Z3154 127)⟩,⟨(R u92 Z594 92),Z1527,Z2357,Z3618⟩,⟨Z823,(R u98 Z1838 98),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u82 Z1115 82),Z2040,(R (R Z2906 u119 119) u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4073,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2063,(R Z2960 u123 123)⟩,⟨Z398,(R u92 Z1423 92),Z2255,(R Z3226 u128 128)⟩,⟨Z652,Z1551,Z2381,Z3739⟩,⟨Z953,(R Z1903 u97 97),Z2710,Z3929⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,(R Z2114 u97 97),(R Z3013 u114 114)⟩,⟨(R u65 Z449 65),(R u92 Z1442 92),(R Z2298 u47 47),Z3341⟩,⟨Z715,(R u98 Z1739 98),Z2465,Z3801⟩,⟨(R u82 Z1009 82),Z1962,Z2755,Z3956⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R Z1259 u17 17),(R u98 Z2163 98),(R u59 Z3073 59)⟩,⟨Z547,Z1498,Z2326,Z3560⟩,⟨Z794,(R Z1795 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z1069,Z2013,(R Z2802 u114 114),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1319 82),(R Z2219 u123 123),(R u127 Z3164 127)⟩,⟨(R u92 Z605 92),Z1532,Z2362,Z3637⟩,⟨(R Z827 u79 79),Z1852,Z2665,Z3901⟩,⟨Z1126,Z2044,(R Z2911 u128 128),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
