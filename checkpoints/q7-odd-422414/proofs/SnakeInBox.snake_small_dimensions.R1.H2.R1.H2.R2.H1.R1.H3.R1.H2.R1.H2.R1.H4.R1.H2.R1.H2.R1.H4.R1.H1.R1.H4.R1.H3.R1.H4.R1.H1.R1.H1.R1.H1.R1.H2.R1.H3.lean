import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094107701) (lf 139103322218701) (lf 133053792796736)) (node (lf 954862087519248530) (lf 35738222026781) (lf 2007157) (lf 954862087519248530)) (node (lf 120407194820747) (lf 13758980235) (lf 3490079) (lf 120407194820747)) (node (lf 12282290311) (lf 12617969311018801217558) (lf 3375485) (lf 12282290311))) (node (node (lf 109962438189190) (lf 1396146674501828630) (lf 1982691) (lf 109962438189190)) (node (lf 100615582834823) (lf 139101174472877) (lf 1693419988130267224) (lf 100615582834823)) (node (lf 1288047087694594070) (lf 14027415751) (lf 3391803) (lf 1288047087694594070)) (node (lf 11611234443) (lf 66526426882121) (lf 85772107743256) (lf 11611234443))) (node (node (lf 1171471) (lf 136901614297269) (lf 16712016041) (lf 1171471)) (node (lf 84628054252200188107210772) (lf 106115489988768) (lf 68727329235005) (lf 84628054252200188107210772)) (node (lf 53328528793625) (lf 50033618231379) (lf 3408215) (lf 53328528793625)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 119857237147676) (lf 8707709976289488486540))) (node (node (lf 14161191059) (lf 9150449853405433495704) (lf 15906513073) (lf 14161191059)) (node (lf 50029859659795) (lf 5973352521) (lf 3293443) (lf 50029859659795)) (node (lf 1008894837821505688) (lf 5973385237) (lf 3285391) (lf 1008894837821505688)) (node (lf 1466419) (lf 53332555817045) (lf 117659958689846) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 12416622771) (lf 9298167940976811344028) (lf 123159664394326)) (node (lf 47830836387863) (lf 68723839311917) (lf 13724936101522781667380) (lf 47830836387863)) (node (lf 8043618171440365453450) (lf 5436448781) (lf 3227941) (lf 8043618171440365453450)) (node (lf 3288670217) (lf 119311441748119) (lf 1245208) (lf 3288670217))) (node (node (lf 11476770955) (lf 101167352037526) (lf 15571108038) (lf 11476770955)) (node (lf 118209782145171) (lf 9298023808194401697948) (lf 136905641238745) (lf 118209782145171)) (node (lf 88521357582479) (lf 13960298638) (lf 3244349) (lf 88521357582479)) (node (lf 4094042157) (lf 136903762043093) (lf 105563317338136) (lf 4094042157))) (node (node (lf 10671480967) (lf 136901614297257) (lf 7315480619) (lf 10671480967)) (node (lf 119307817394325) (lf 1745097) (lf 1711436585126035516) (lf 119307817394325)) (node (lf 53330676293661) (lf 118211795902611) (lf 3359067) (lf 53330676293661)) (node (lf 11476983951) (lf 9150593986187708924056) (lf 138548935098396) (lf 11476983951))) (node (node (lf 14161240211) (lf 1414163272303001626) (lf 129757943038128) (lf 14161240211)) (node (lf 85232590957988797898440714) (lf 14027399367) (lf 3547567) (lf 85232590957988797898440714)) (node (lf 160532187676712) (lf 14832804051) (lf 3539315) (lf 160532187676712)) (node (lf 11289920815357093109778) (lf 68725718605853) (lf 136351656640566) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 1585320401323098192) (lf 123159932829786)) (node (lf 47832447049751) (lf 106115557187757) (lf 136905641320629) (lf 47832447049751)) (node (lf 85837127663781805736280076) (lf 15906480331) (lf 3277107) (lf 85837127663781805736280076)) (node (lf 15637749927) (lf 118761685926038) (lf 1523770) (lf 15637749927))) (node (node (lf 11476885643) (lf 66524816023607) (lf 1908841) (lf 11476885643)) (node (lf 118209782145159) (lf 1441187618913452064) (lf 2072819) (lf 118209782145159)) (node (lf 87971601793166) (lf 15101206733) (lf 3506497) (lf 87971601793166)) (node (lf 11611234445) (lf 136903762043081) (lf 133051108442136) (lf 11611234445))) (node (node (lf 1812111379) (lf 106115288604825) (lf 6644391979) (lf 1812111379)) (node (lf 7969822190145161576596) (lf 14430052551) (lf 16980484285) (lf 7969822190145161576596)) (node (lf 123705863954589) (lf 133605092909203) (lf 3375457) (lf 123705863954589)) (node (lf 11409866894) (lf 1558296054712647706) (lf 117658348077086) (lf 11409866894))) (node (node (lf 10182981059645553156114) (lf 12685107371) (lf 64329148424243) (lf 10182981059645553156114)) (node (lf 120407194837147) (lf 15638077641) (lf 3490073) (lf 120407194837147)) (node (lf 12081004712) (lf 16443449557) (lf 3375481) (lf 12081004712)) (node (lf 102816485367955) (lf 123709890978005) (lf 119859250413626) (lf 102816485367955)))) (node (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 123709823844560) (lf 136354475212896)) (node (lf 118207768879251) (lf 103916399599773) (lf 1135043461982863540) (lf 118207768879251)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 3424567) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 53332287348821) (lf 1835104) (lf 15637749897))) (node (node (lf 112711552966797) (lf 66524816023577) (lf 1908905) (lf 112711552966797)) (node (lf 7896026205551489900678) (lf 106115557171361) (lf 1990843) (lf 7896026205551489900678)) (node (lf 18144022470681) (lf 1843409) (lf 3260741) (lf 18144022470681)) (node (lf 15906250925) (lf 136903762026649) (lf 100066027552796) (lf 15906250925))) (node (node (lf 5570256915) (lf 7084382990303170461848) (lf 15906480301) (lf 5570256915)) (node (lf 1269787) (lf 1630343) (lf 3187075) (lf 1269787)) (node (lf 106113677893785) (lf 1089990970819895442) (lf 3514795) (lf 106113677893785)) (node (lf 1450153) (lf 120410684874907) (lf 136350046027806) (lf 1450153))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 1666395090623021106) (lf 117108525703317)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 3522845) (lf 120407060603019)) (node (lf 12282306727) (lf 16443416725) (lf 3506553) (lf 12282306727)) (node (lf 1089973376486105234) (lf 121510733455517) (lf 138550948364346) (lf 1089973376486105234))))) (node (node (node (node (lf 1138823) (lf 3825639445) (lf 123709890863261) (lf 136352327729216)) (node (lf 1237015) (lf 68723839311931) (lf 68727597867123) (lf 1237015)) (node (lf 120409073901723) (lf 14698504331) (lf 3522847) (lf 120409073901723)) (node (lf 3288670247) (lf 1540279456911474710) (lf 3391869) (lf 3288670247))) (node (node (lf 1812062219) (lf 1396146674501730326) (lf 15638225063) (lf 1812062219)) (node (lf 118207768879239) (lf 139101174472861) (lf 1693419988130267192) (lf 118207768879239)) (node (lf 1288047087694594062) (lf 14027382927) (lf 3440955) (lf 1288047087694594062)) (node (lf 12550758539) (lf 66526426882073) (lf 86871619387416) (lf 12550758539))) (node (node (lf 10671480971) (lf 106115288719529) (lf 893003) (lf 10671480971)) (node (lf 84628054252200188107210760) (lf 106115221553312) (lf 1711436585663037532) (lf 84628054252200188107210760)) (node (lf 53330676293663) (lf 63228026216531) (lf 3424599) (lf 53330676293663)) (node (lf 11879669927) (lf 9150593986187843240136) (lf 123155772080156) (lf 11879669927))) (node (node (lf 10403111059) (lf 9150449853405299277976) (lf 15638077617) (lf 10403111059)) (node (lf 32437673615371) (lf 7047094345) (lf 3350935) (lf 32437673615371)) (node (lf 1008911880453079196) (lf 6241820693) (lf 3359091) (lf 1008911880453079196)) (node (lf 63225878470707) (lf 53332555817037) (lf 119858981978166) (lf 63225878470707)))) (node (node (node (lf 1006706695) (lf 12685058227) (lf 9298167940976811278492) (lf 133055269191766)) (node (lf 47832447000599) (lf 68723839311901) (lf 13724936103172250435636) (lf 47832447000599)) (node (lf 1286173) (lf 7315628109) (lf 3260709) (lf 1286173)) (node (lf 7046832169) (lf 119311441649815) (lf 1277980) (lf 7046832169))) (node (node (lf 10403045515) (lf 100617260679318) (lf 15571108006) (lf 10403045515)) (node (lf 100615985488007) (lf 9298023808194401632412) (lf 136905574121688) (lf 100615985488007)) (node (lf 87421577519247) (lf 13960265870) (lf 3375425) (lf 87421577519247)) (node (lf 3288702989) (lf 119311441764505) (lf 117657945423896) (lf 3288702989))) (node (node (lf 10671480967) (lf 106115288703129) (lf 811083) (lf 10671480967)) (node (lf 101715631349897) (lf 1745101) (lf 16980549869) (lf 101715631349897)) (node (lf 53330676293657) (lf 133605361361107) (lf 3391835) (lf 53330676293657)) (node (lf 11812552870) (lf 1794139) (lf 100066161770526) (lf 11812552870))) (node (node (lf 14161436819) (lf 1414163272302936090) (lf 15839396016) (lf 14161436819)) (node (lf 87421711769747) (lf 14564270279) (lf 3178773) (lf 87421711769747)) (node (lf 1417385) (lf 16443416787) (lf 3309941) (lf 1417385)) (node (lf 102816619602099) (lf 68725987057749) (lf 138550679928886) (lf 102816619602099)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 1585320401323098144) (lf 136354072559706)) (node (lf 47832446984199) (lf 106115557187741) (lf 139104933028053) (lf 47832446984199)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3309875) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 118761685827734) (lf 1572928) (lf 12416589993))) (node (node (lf 13624369291) (lf 66524279136281) (lf 197919140020264) (lf 13624369291)) (node (lf 7895918115861830975622) (lf 1441187618913386528) (lf 2072795) (lf 7895918115861830975622)) (node (lf 87971601760398) (lf 1712333) (lf 3522881) (lf 87971601760398)) (node (lf 15906218155) (lf 119311441666201) (lf 136349643374616) (lf 15906218155))) (node (node (lf 3422724115) (lf 136902151184553) (lf 1941613) (lf 3422724115)) (node (lf 7969822186296669536392) (lf 1646791) (lf 139104664527037) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 1089990970954121427) (lf 3408225) (lf 106113677910169)) (node (lf 1450033) (lf 1558296054712582170) (lf 119857371365406) (lf 1450033))) (node (node (lf 99516071190675) (lf 12685107355) (lf 1666395641519816786) (lf 99516071190675)) (node (lf 102814874558611) (lf 14027399305) (lf 3522841) (lf 102814874558611)) (node (lf 1368103) (lf 14564368533) (lf 3408249) (lf 1368103)) (node (lf 102816619585683) (lf 123709890977997) (lf 123157785346106) (lf 102816619585683)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 123709823844512) (lf 138553498501216)) (node (lf 87421443301511) (lf 106115557138589) (lf 1117027414004367540) (lf 87421443301511)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3506487) (lf 8117414155484147122316)) (node (lf 1400875) (lf 53332287348809) (lf 1982578) (lf 1400875))) (node (node (lf 112160656171146) (lf 66524279021593) (lf 16712016073) (lf 112160656171146)) (node (lf 7896026205551422750854) (lf 106115557105825) (lf 1794235) (lf 7896026205551422750854)) (node (lf 35736342749213) (lf 15101206733) (lf 3293509) (lf 35736342749213)) (node (lf 12684992653) (lf 136904298930377) (lf 102265050841116) (lf 12684992653))) (node (node (lf 10134659219) (lf 9150449853405433594024) (lf 138554371571884) (lf 10134659219)) (node (lf 32437673631771) (lf 14430036103) (lf 3227907) (lf 32437673631771)) (node (lf 123705863938201) (lf 1089990970954113170) (lf 3539297) (lf 123705863938201)) (node (lf 1581233) (lf 14698504347) (lf 138549069316126) (lf 1581233))) (node (node (lf 117110136316053) (lf 1548349) (lf 16309313747) (lf 117110136316053)) (node (lf 102815008776339) (lf 1663051) (lf 3359007) (lf 102815008776339)) (node (lf 12282290311) (lf 9003002018649834406036) (lf 3539321) (lf 12282290311)) (node (lf 1089973376620322962) (lf 121510733389981) (lf 117660629778496) (lf 1089973376620322962))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 139103053717661) (lf 138551351017536)) (node (lf 17044108140563) (lf 68723570860061) (lf 66528306159701) (lf 17044108140563)) (node (lf 120409073868947) (lf 119860459298954) (lf 3178789) (lf 120409073868947)) (node (lf 3825541159) (lf 1540279456911376406) (lf 3416479) (lf 3825541159))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 15637995687) (lf 2885902347)) (node (lf 100615985488019) (lf 139100905906333) (lf 1693419988130136120) (lf 100615985488019)) (node (lf 1288047087694561294) (lf 13624729743) (lf 3506491) (lf 1288047087694561294)) (node (lf 102266125508746) (lf 66526963769369) (lf 100065759117336) (lf 102266125508746))) (node (node (lf 10671480971) (lf 106115288719513) (lf 892971) (lf 10671480971)) (node (lf 101715631349911) (lf 178126521466952) (lf 1711436585663037500) (lf 101715631349911)) (node (lf 35736342732825) (lf 120410953392339) (lf 3490135) (lf 35736342732825)) (node (lf 11879669903) (lf 8265118743802991411352) (lf 133051376877596) (lf 11879669903))) (node (node (lf 12013723795) (lf 1531963) (lf 15839592656) (lf 12013723795)) (node (lf 50029859659787) (lf 5436416009) (lf 3449251) (lf 50029859659787)) (node (lf 1008911880453079192) (lf 7852433429) (lf 3391859) (lf 1008911880453079192)) (node (lf 63225610002451) (lf 68725987057755) (lf 123157516910646) (lf 63225610002451)))) (node (node (node (lf 2617319431) (lf 16443154611) (lf 1843297) (lf 136353804124246)) (node (lf 47830836371475) (lf 95509714830349899516968988) (lf 139104933028083) (lf 47830836371475)) (node (lf 51129237069845) (lf 14027432139) (lf 3326245) (lf 51129237069845)) (node (lf 11879653543) (lf 118211661586583) (lf 1294366) (lf 11879653543))) (node (node (lf 11476787339) (lf 1515577) (lf 15570878630) (lf 11476787339)) (node (lf 118208171532423) (lf 9298010295745849426076) (lf 136905574121656) (lf 118208171532423)) (node (lf 720663361889681550) (lf 13557612686) (lf 3408193) (lf 720663361889681550)) (node (lf 11879686315) (lf 123709622509769) (lf 119856968712216) (lf 11879686315))) (node (node (lf 1171591) (lf 136902151184565) (lf 811051) (lf 1171591)) (node (lf 119309428072601) (lf 14228750536) (lf 16980549853) (lf 119309428072601)) (node (lf 88521357631641) (lf 120410819158163) (lf 3539291) (lf 88521357631641)) (node (lf 11812552846) (lf 51133398212635) (lf 102265185058846) (lf 11812552846))) (node (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 15570960560) (lf 7748434236364146507923)) (node (lf 87421711769739) (lf 15638012103) (lf 3277077) (lf 87421711769739)) (node (lf 1482921) (lf 14295916693) (lf 3342709) (lf 1482921)) (node (lf 100617462112403) (lf 68725987057741) (lf 105565599039546) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 12685058197) (lf 1585320401323032608) (lf 138553095848026)) (node (lf 87421443301523) (lf 139101174472891) (lf 139104933028021) (lf 87421443301523)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3359031) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 118211594469526) (lf 1753174) (lf 15637815465))) (node (node (lf 13624500363) (lf 35737953542169) (lf 2040041) (lf 13624500363)) (node (lf 7896026205551489900690) (lf 1441187618644951072) (lf 2072763) (lf 7896026205551489900690)) (node (lf 87421510402190) (lf 15101206729) (lf 3547567) (lf 87421510402190)) (node (lf 12685025453) (lf 136904298930389) (lf 138548666662936) (lf 12685025453))) (node (node (lf 5570207763) (lf 136902151184537) (lf 16980484301) (lf 5570207763)) (node (lf 7969822190145161576584) (lf 1761479) (lf 1139544861982818492) (lf 7969822190145161576584)) (node (lf 123705863954585) (lf 981902380739747986) (lf 3440993) (lf 123705863954585)) (node (lf 12953460909) (lf 1558295504352788506) (lf 123155906297886) (lf 12953460909))) (node (node (lf 99516339626131) (lf 12550824107) (lf 1666395641519816754) (lf 99516339626131)) (node (lf 120407060603027) (lf 15638143177) (lf 3244315) (lf 120407060603027)) (node (lf 12282306727) (lf 16443482325) (lf 3424633) (lf 12282306727)) (node (lf 133602945163411) (lf 139103322218715) (lf 133053390143546) (lf 133602945163411)))) (node (node (node (lf 13355901063) (lf 31339772796967) (lf 123709823778976) (lf 138555109113976)) (node (lf 100615985504407) (lf 139101174472885) (lf 1135041812513849524) (lf 100615985504407)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 3522871) (lf 8117414157133615890572)) (node (lf 3959791659) (lf 66526963769431) (lf 2031736) (lf 3959791659))) (node (node (lf 112161729912970) (lf 106115288719541) (lf 16712016041) (lf 112161729912970)) (node (lf 1253401) (lf 106115490054320) (lf 138554707230906) (lf 1253401)) (node (lf 53328528793629) (lf 15101206729) (lf 3342661) (lf 53328528793629)) (node (lf 15906349229) (lf 123709622395033) (lf 105563585773596) (lf 15906349229))) (node (node (lf 10403094675) (lf 9150449853405433594008) (lf 15906709713) (lf 10403094675)) (node (lf 50029859676187) (lf 5436416071) (lf 3260675) (lf 50029859676187)) (node (lf 123708011454617) (lf 6241820755) (lf 3211625) (lf 123708011454617)) (node (lf 12953460909) (lf 990912328639266970) (lf 102266795671606) (lf 12953460909))) (node (node (lf 117110136348821) (lf 35738222026805) (lf 16309313715) (lf 117110136348821)) (node (lf 120407194820755) (lf 6107521035) (lf 3408159) (lf 120407194820755)) (node (lf 1499303) (lf 1761367) (lf 3187075) (lf 1499303)) (node (lf 1482805) (lf 139103322218709) (lf 119859653066816) (lf 1482805))))) (node (node (node (node (lf 1204363) (lf 4094074901) (lf 139103053652125) (lf 119861129461846)) (node (lf 30238650343447) (lf 68723839311925) (lf 68727597867061) (lf 30238650343447)) (node (lf 120409073868939) (lf 6241787981) (lf 3195173) (lf 120409073868939)) (node (lf 3825606697) (lf 1540278906820018198) (lf 3383707) (lf 3825606697))) (node (node (lf 10403029131) (lf 101167352135846) (lf 15235342503) (lf 10403029131)) (node (lf 118208171532435) (lf 9298023808194401697964) (lf 1693419987324829752) (lf 118208171532435)) (node (lf 1288046537603203086) (lf 13960298694) (lf 3522875) (lf 1288046537603203086)) (node (lf 1417261) (lf 123709622509781) (lf 102264782405656) (lf 1417261))) (node (node (lf 1171595) (lf 136902151184567) (lf 7315677259) (lf 1171595)) (node (lf 119307817394327) (lf 1679561) (lf 1711436585662906428) (lf 119307817394327)) (node (lf 53328528777241) (lf 133605092925651) (lf 3539287) (lf 53328528777241)) (node (lf 11879637135) (lf 9150562459341049888920) (lf 136349911810076) (lf 11879637135))) (node (node (lf 14161207443) (lf 1414163272303001642) (lf 15839592624) (lf 14161207443)) (node (lf 50031738740763) (lf 7047028745) (lf 3514795) (lf 50031738740763)) (node (lf 1008911880453062808) (lf 14564368595) (lf 3506547) (lf 1008911880453062808)) (node (lf 11289668611578937106450) (lf 53332555816989) (lf 133053121708086) (lf 11289668611578937106450)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 53332555800657) (lf 138552827412566)) (node (lf 47830836371463) (lf 106115557187765) (lf 136905641320661) (lf 47830836371463)) (node (lf 85837127663781805736280084) (lf 14832738507) (lf 3162419) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 118761685926086) (lf 1490998) (lf 12416524455))) (node (node (lf 13624270987) (lf 35737953558553) (lf 15168225446) (lf 13624270987)) (node (lf 118209782210711) (lf 1441187618913452080) (lf 136904768684216) (lf 118209782210711)) (node (lf 87971601793174) (lf 1712209) (lf 3440961) (lf 87971601793174)) (node (lf 12684992683) (lf 123709622509721) (lf 123155503644696) (lf 12684992683))) (node (node (lf 1302671) (lf 136901614280857) (lf 614443) (lf 1302671)) (node (lf 7969714099905612644488) (lf 1630279) (lf 16980484317) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 120410953375891) (lf 3318163) (lf 106113677910173)) (node (lf 11812520078) (lf 1558296054712647754) (lf 105563719991326) (lf 11812520078))) (node (node (lf 10182981059645284720658) (lf 12685107379) (lf 1990771) (lf 10182981059645284720658)) (node (lf 102815008792731) (lf 14564335817) (lf 3375385) (lf 102815008792731)) (node (lf 1482925) (lf 14832836821) (lf 3252619) (lf 1482925)) (node (lf 133602945179827) (lf 68725987057693) (lf 117660227125306) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 16443220149) (lf 1585320401054597152) (lf 133055940280416)) (node (lf 100615582834835) (lf 103916399665309) (lf 1135043461982863572) (lf 100615582834835)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3408183) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 1777753) (lf 1785946) (lf 15637881001))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 1908937) (lf 7453250302387237781643)) (node (lf 7896026202252887867526) (lf 106115557171377) (lf 1990875) (lf 7896026202252887867526)) (node (lf 1318945) (lf 1712329) (lf 3178821) (lf 1318945)) (node (lf 11879686285) (lf 123709622493337) (lf 86871887822876) (lf 11879686285))) (node (node (lf 3422773267) (lf 136901614182553) (lf 16980484269) (lf 3422773267)) (node (lf 7969822190145161560200) (lf 14430036103) (lf 3162371) (lf 7969822190145161560200)) (node (lf 123708011454623) (lf 1089988771796639890) (lf 3490145) (lf 123708011454623)) (node (lf 1450157) (lf 14698569931) (lf 133051511095326) (lf 1450157))) (node (node (lf 117108525670547) (lf 12550758555) (lf 1666395641519685682) (lf 117108525670547)) (node (lf 102814874558603) (lf 15638012041) (lf 3391773) (lf 102814874558603)) (node (lf 1384615) (lf 14832803989) (lf 3449251) (lf 1384615)) (node (lf 1089971177462849682) (lf 123709890977949) (lf 136351925076026) (lf 1089971177462849682)))) (node (node (node (lf 13356032135) (lf 1396146674501828646) (lf 123709555343520) (lf 13356032135)) (node (lf 118208171548823) (lf 106115557073053) (lf 2039929) (lf 118208171548823)) (node (lf 1302559) (lf 15906480269) (lf 3359035) (lf 1302559)) (node (lf 12550774955) (lf 53332287348761) (lf 2064508) (lf 12550774955))) (node (node (lf 112161730035853) (lf 101717107974297) (lf 16712016073) (lf 112161730035853)) (node (lf 48932092846101) (lf 106115490054304) (lf 2072701) (lf 48932092846101)) (node (lf 35736342749209) (lf 1728595) (lf 3359063) (lf 35736342749209)) (node (lf 15906218125) (lf 136904298930329) (lf 117658213859356) (lf 15906218125))) (node (node (lf 12013707411) (lf 9150418326558640242840) (lf 15906709681) (lf 12013707411)) (node (lf 50031738724379) (lf 7047028807) (lf 3285391) (lf 50031738724379)) (node (lf 864779649745649816) (lf 7852433491) (lf 3309929) (lf 864779649745649816)) (node (lf 12953460905) (lf 1810525) (lf 105565330604086) (lf 12953460905))) (node (node (lf 954862087250813074) (lf 35738222026797) (lf 1099011914909499570) (lf 954862087250813074)) (node (lf 102815008776331) (lf 14698520779) (lf 3440927) (lf 102815008776331)) (node (lf 1368199) (lf 1540279456911474758) (lf 3219847) (lf 1368199)) (node (lf 7852171315) (lf 123709890928797) (lf 123158187999296) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xca230fc2ef0599 0x13ea310c32d05d2 0x188e29584fb8b0e 0x14ca312c0e70241) (w 0x139c298453389d2 0x15d2313c501056a 0x18ae29786298aee 0xb32316c2b50946)) (q (w 0x15dc2aa43b38766 0x105c2bac5750c5f 0x50c20b4631894a 0x18d600a80088c67) (w 0x49431bc4fb0aa1 0x18ee2c385708c73 0x145228fc5870a3d 0x54195463b8c76))) (q (q (w 0x18fe01780088c7b 0xcac320c30d0c3d 0x191618082cc8c87 0x140a323c4e70af1) (w 0x244312450389d2 0x48a325c1430c93 0x190c196464d81ce 0x50e0a185988c87)) (q (w 0x143a327c2d50c0d 0x8c410f450f8afa 0xabe14182ae8ca3 0x194e0a080870249) (w 0x190232ac51f0a55 0x5f4215464186ce 0x196612581708caf 0x107a32dc3bd083d)))) (q (q (q (w 0x27c099465d8672 0x198602781308cbf 0x14c42abc5590aad 0x19960ef82c28cc7) (w 0x5c219ec33d083d 0x139428c4667853a 0x146631b841489cb 0x19a62c185850a59)) (q (w 0x3e4004466b8566 0x3dc004466d81ea 0x161c2a440f781e6 0x1482337c5510a93) (w 0x19c627e85218b0a 0x19b607b866d0be1 0x222c0c5490b01 0x1584285467381da))) (q (q (w 0x1be037816909da 0xff433ac3350599 0x106c20f86778802 0x19ee16a83268cf3) (w 0x107233ac3f30ce9 0xedc16684010662 0xb3233ec679077a 0x19621fec40107fa)) (q (w 0xeac1d9465984a2 0x19fe0be81ca8767 0x22198c3310599 0x1452340c0fd0202) (w 0x191c25245158b0e 0x1a0e31584a48c8f 0x88c342c5150a55 0x1a26273851a8d0f))))) (q (q (q (q (w 0x13fc2bbc5770a85 0x14fa346c3850d17 0x1a3e2b8853f8b0e 0x1512348c4e509fd) (w 0x75416046478c8e 0x8aa34ac2a10d27 0xe742f4469782fa 0x154234cc5e50bc2)) (q (w 0x16142c1469b8a7e 0x139e27385008b07 0x17942ff82310c31 0x1a7602281308a03) (w 0xa4432c469f81fe 0x1a8602781cc8cb3 0x142c0f484df0a21 0x142e128817089bf))) (q (q (w 0x138e0b484e30a19 0x143616282030a7a 0x22351c6630565 0x3ec00446a58346) (w 0x10c09a46a781fe 0x4d2355c0ff0d53 0x76c15e46ad809e 0x1ac629085168d5f)) (q (w 0x152a359c3030011 0x1ade2a086b58b0a 0x123425546b987a2 0x175c1a185d2891b) (w 0x1af634681248d77 0x74235fc17d0859 0x1b0e01a86c182fa 0x1722362c0470652)))) (q (q (q (w 0x742363c2830502 0x12e435d46c98346 0xd0c30046bb8976 0x180625d84b90bfa) (w 0x75c23581b30395 0x189c09246cb8672 0x1b3e0d181cc8d9b 0xd241c846d1808e)) (q (w 0xbd423643498756 0xfa430846d385de 0xbe236ac5c30c36 0x2217cc337086e) (w 0xb6419546d7803a 0x9840b6825c8db3 0x5ac0b7825e84bb 0x1b6e186830484c3))) (q (q (w 0x116a2b1c5870ac5 0x161e2368467062e 0x1b7604f814d025d 0x1b7e26386690561) (w 0x1b862b285850a2d 0x22156c20f0559 0x15ca371c0ad014e 0x128c26186e58b06)) (q (w 0x1ba60d681708dcf 0x1bae158865504d1 0x14142bec57d09ad 0x1292282c1690002) (w 0xe942524485890a 0x1bbe24185d88ddb 0x222b2c5850ac9 0x1bbc2ed46f1808e)))))) (q (q (q (q (q (w 0x136426b80008ddf 0x2ac052800889af 0x2ae0d781a4814b 0x11da26cc01d0655) (w 0x18ec25346f38906 0x6b40d246f58446 0x5c20d6c1d1039e 0x8c42d946f7852e)) (q (w 0x8bc2ee46f9845e 0x1bf610581f68df7 0x149a37fc3370599 0x120c26344e989d2) (w 0x1bb611986ec8a4f 0x17fa380c04b0265 0x8c415a4703856a 0x1c1e2ba84a68e0b))) (q (q (w 0x1c260b9819b03a1 0x173a358c6b1043d 0x124004470b8462 0x1c3e1b8849a8e1b) (w 0x1c460d781b50399 0x9a2389c18d0399 0x90c15e471583c6 0x107c1f886748e2f)) (q (w 0xce420c46758836 0x1c6e11986028e33 0xb3238ec2d50659 0xa142de43f387e6) (w 0x1c861b782cc8e3f 0xc9a391c04f0651 0x19041c9472585a2 0xe9c1d682cc8c83)))) (q (q (q (w 0x1ca616b83948e4f 0x1272395c3bb0599 0x1cb625584af0426 0x12921f8c3f107e5) (w 0xcd419843f38746 0xcd6027832c8663 0xb02397c339064d 0x14da398c2c3041e)) (q (w 0x14de16280010afa 0x15f620e82ef0835 0x102a351c6a30825 0x22204c4090596) (w 0x5a2205c02b002e 0x2c400444df89be 0x18dc20947338152 0x48239bc1210e6b))) (q (q (w 0x161427e47398112 0xbc4174842c8e77 0x88434881248e7b 0x1d0614582b08e7f) (w 0x116a341c6830561 0x77c23347438636 0x1d1e21a846c8e8b 0xe143a4c69b082d)) (q (w 0x152e39d854a8e97 0xef61de83b70599 0x129c0e9843108d9 0x1caa39dc239056a) (w 0x6e43a1472b876a 0x5c23a6c46d08ca 0x5fc0bb80090342 0x1d4631b84168e9f))))) (q (q (q (q (w 0x1a323a9c0db0241 0x1d5639c8089073e 0x7423abc2d50729 0xac19447138e26) (w 0x19bc20947598066 0x3c4098466f87a2 0x1a2634485448eb7 0x5c23aec6910441)) (q (w 0x18bc209425384a6 0x1a2c09245438a86 0x1d44090462f8706 0x1a3634681208ebf) (w 0x10e421547618122 0x14f4162476382f2 0x19a633484c88a7b 0x1d96045814b0e95))) (q (q (w 0x1d022a2c5590a89 0x14723a0c55b0a66 0x64193451d8a6a 0x1da619c87678652) (w 0x5c23b5c0910241 0x153c2b542498492 0x1db616284890a76 0x10f4215818f095d)) (q (w 0x1dc616c842e8edf 0xb123b9c4350955 0x15d4250453b8a76 0x1dde04882208eeb) (w 0x104a3bcc07906f5 0x9ec15e47418e82 0x1df603280088ef7 0xe3a3bfc32f082d)))) (q (q (q (w 0x10d4232478185aa 0xd2604c83488f07 0x1d9217cc2d305f1 0x13840004765873e) (w 0x136e26d800089c3 0x5a2000c4dd0001 0x14240b444dd8a0e 0xb1629c82c482d3)) (q (w 0x13c227bc58509ed 0x14d427944f18ab2 0x13e629a84f889e7 0x136a26ec57f09b9) (w 0x15bc0b444db8ade 0x62b0800082d3 0x1382162c5610589 0x153c29d44e18a9e))) (q (q (w 0x14260a087548a0f 0x11aa29ac2810561 0x77c0b845398636 0x138627085128a77) (w 0x144e252868f0705 0x1daa2a7c629094d 0xbc182455981ba 0x15be19583270ac3)) (q (w 0x119423681b908b5 0x161614484e28aff 0x1dca3aac0ff0011 0x19a41594785891e) (w 0x1e1e03383548cd3 0x46402d821500fd 0x129a03fc12f022a 0x74c21882b50c56))))))) (q (q (q (q (q (q (w 0x10b210ac46b08ca 0x18ae167843102e6 0x19a23c4c4350e99 0x1194236845303a6) (w 0x8b43bd4669886a 0x144e04585128ef7 0xf42126c24d04a5 0x111c26142538a96)) (q (w 0x111e2c183cf08e6 0x131a3c5c6230561 0x120c1f4828b0cd6 0x144e11985128cd7) (w 0x137626e855d0865 0x5c22aec1550cbd 0xa44160465f8536 0xfa41e8478d83ba))) (q (q (w 0x27c1c8478f81ba 0x101420382cc8f23 0x142e28582c28f27 0xe4c1c7806706b1) (w 0x1e5e21b84288f2b 0xba617682e908c9 0xbc623582f108cd 0x128425382050911)) (q (w 0x1e6603380088913 0x1e6e21782ed0855 0xe4a3cec32f08c9 0x1464090479f85b6) (w 0x28c04c80088a33 0x1e86198841c8133 0x1e8e3d083a70835 0x10de16384370afd)))) (q (q (q (w 0xfe61fd83f90599 0x131c11684810959 0x154c29985830562 0x19a419784150ab6) (w 0x1e96056879e8cd3 0x7e2334c4350cd1 0x1e9e11582290412 0xea61d883a90599)) (q (w 0xb321d8c43b0851 0x1cb21e0c3c10772 0xdd621a877306ea 0x10ee1b783150c3d) (w 0x1d2a30fc2830561 0x8aa3d4c1410112 0xa0c35141f383e6 0x1eb60f581708f57))) (q (q (w 0x4823d7c2830cd1 0xa7c32f47b1810e 0x1ece2ab84168cbf 0x10a23dac2910579) (w 0x18f41c947b785aa 0xb4194463d85ae 0x1eee05487568f73 0x199a2bac5750825)) (q (w 0x11c411046678542 0x1efe04881248f7b 0x41608281070011 0x1192390c30f0e41) (w 0x10d433d87c18622 0xccc37f47c38666 0xcdc21f857e8dff 0xcdc39247c5859a))))) (q (q (q (q (w 0x1f1e1a883908e4b 0xcaa3e4c19308d9 0x158616a867b0ac2 0xf0e16382cb0785) (w 0xce19680330261 0x77423581bd0581 0x1f063e0857e8f97 0x15aa0f3c51103cd)) (q (w 0x6043b845118a0e 0x15ae16c842c8303 0x1e023e6c36706b1 0x1f3e16a839300ce) (w 0x1f4603480630ead 0x5c23bac775082d 0x95c25747d38426 0xb4c1d84257887a))) (q (q (w 0xc5e18b82cc8763 0x45408b81bb0079 0x6ee1a18382822b 0x1a0a3eac34306fd) (w 0x1adc1c347d78906 0xbac2b747d9879e 0xeec1fe47db858e 0x1cfa1ddc41f083a)) (q (w 0xc6c23247dd810e 0x115c12647df859a 0x1f8e21a84288fc3 0x5c23f2c4a908c9) (w 0x37c1e8428f851e 0x1fa600d87988fcf 0x1ba3d5c3e50f55 0x2fc1b0820300aa)))) (q (q (q (w 0x43c1e881870356 0x152415882b30222 0x156c2a8853309f2 0xd8428640558502) (w 0x43c0c381ab0612 0xfbc3a0406f8222 0xa2c1f786a2817f 0x44611c85e8821f)) (q (w 0x1bda0c3c28b0bd5 0xa1c15841ab8532 0x8142634203846e 0xb32102c2870562) (w 0x106411bc40307fe 0x9f411a82b08533 0x61e0c385b8846b 0x73a13ec3e70cdd))) (q (q (w 0x732184c42308c6 0x25409a436183ae 0x11c19643ff81fa 0x13e61b383548807) (w 0x14363ea83430d71 0x1af2319c69b0c65 0x5dc21546bd8112 0x1d06027832a8def)) (q (w 0xdfa3c3c3670f0d 0x122235bc3d50d6e 0x92c15f44898a22 0x3cc08b429b8536) (w 0x17408e42bf80ea 0x5dc0e5405d8232 0xa3e148828e8a23 0x48a148c1b508d5)))))) (q (q (q (q (q (w 0x1b8411147eb81ba 0x12bc240822d08e6 0x1fa41c944738956 0x5cc37a438f871e) (w 0x1fb6214842f0862 0xe4a343c6870569 0x1b6c19547cd8f9a 0x5c23f7c3350db7)) (q (w 0xc40d647f18366 0x1906320832a8fe7 0xb5e16b8729066a 0xb5a394c17d0451) (w 0x59a16bc04f015a 0xb5419a47f583b6 0x1fde02781cd006a 0x1a1a3fcc2d50655))) (q (q (w 0x1140194687845e 0x1ac635882688067 0x10ba3fdc0a7025d 0x40409847fd85aa) (w 0xe563e683948fff 0x87a23bc1e308ed 0x19043ab47cd83c6 0x1ed2320c2d50e3a)) (q (w 0xb5421647b583ba 0x5c00c842e885b 0x200636385908033 0x200e0018007016d) (w 0xcaa372c6e50989 0xbb619b857f05da 0x1b6219bc4350855 0xb4c1fe46d98096)))) (q (q (q (w 0x201e0488382900b 0x1cfa404c3ef0825 0x2ac0e5480b8122 0x203604d87008157) (w 0x102e0e6840b0395 0x1c32407c3430cdd 0x12e40fb48118086 0x1b94251481384f2)) (q (w 0x20560eb840a8dcb 0x205e04a80fb0269 0x72c0e781a10e19 0x15d4252470d83ae) (w 0x64c0c781ca9033 0x1fce3f981d09037 0x172240ec36906a9 0x5c240fc3e507ce))) (q (q (w 0xf9c2dd4821847a 0x3ac3fd48238be6 0x1fee07d87fa904b 0x19ba413c17b0455) (w 0x90c410482987ca 0x17041f786149043 0x12e41ca481f903e 0x20ae0c986e8872b)) (q (w 0x204e13c80651025 0x7422a1c5430375 0xc7401e482d84ee 0x1b5640f86d4863b) (w 0x6440fc17f039d 0x12e4210842a905f 0x5400d81ce9063 0x5c241ac77d1067))))) (q (q (q (q (w 0x20e60ec883783ae 0x206c0e7802d0349 0x63e0c9818f02d6 0x206e1648331086d) (w 0x106241dc43508cd 0x83c256483d8662 0x10aa41fc49509aa 0xe8c289443d887a)) (q (w 0xaa40b782aa8a27 0x1e4c15284d48553 0x1f661a187d88557 0x21062fb83a30b4d) (w 0x210e2f483a30b49 0x21161ce83a30b5d 0x21142d9839f0c31 0x18241d285aa908b))) (q (q (w 0x89a423c8450c1a 0x2a40044849841a 0x213601681ca9097 0x8a4113806503f1) (w 0x1fe602387f880cb 0xcf2426c84d039d 0x89a19ec2c7077a 0x73a137c06504de)) (q (w 0xbb20cac1950322 0x11042c342ed858e 0x214609c87b0909f 0x1632367c0430d9d) (w 0x4c01041438286 0xf2009c0d701a2 0x9e08b811d004e 0x34616382cb0789)))) (q (q (q (w 0x164a08bc3890f0d 0x56414d41438286 0xafe14b82be8537 0x1f6a3c3c0b1104d) (w 0xe7c3d447db85de 0x43e0a4810e8f53 0x2e2413c16b109d 0xe5205ac0b5000a)) (q (w 0x13c3f740b98976 0x15606f8054872b 0x191e3ea84830c8d 0x5c23f7c01b0265) (w 0x98415e4195832a 0x8f414e82bc909f 0x21560d981a490a7 0x213442a4857806a))) (q (q (w 0xc8c21748558396 0x216e20b85d490b3 0x92233fc1af0cfd 0x7d411542498482) (w 0xb3c17d86b690bb 0xc420546b78652 0x2186076813090bf 0x182210bc2170959)) (q (w 0x218e30b86110376 0x183a23fc47f0b35 0xc7c2bf48658906 0x15d4253486788ca) (w 0x21a61b583908aeb 0x131e3c78581098d 0xcaa2c0c33902c1 0x1c5a3c7c1cf084a)))))))) (q (q (q (q (q (q (q (w 0xdac24e471783be 0x171c1f48612893b 0xdb41b5821890d7 0x21be24185e890db) (w 0x1752421c8430bc1 0x1e1c42548718832 0x212e0be82268f0f 0x8cc1d1808b0de9)) (q (w 0x21ce0f182208deb 0x1e3a3e7c7cf0011 0x7b41134875809e 0x21de06d85c083db) (w 0x1aba43cc1230c9a 0x134c3a246678cce 0x199c3578441095a 0x199e268846689a7))) (q (q (w 0x134a43bc0e710ed 0x93426947e18fc2 0x5cc0cd81ca89a7 0x134c0ee883a90f7) (w 0x21c2d544d38fc2 0x7743e945ab8122 0x1d163a2846709aa 0x1ec20a3c1470b11)) (q (w 0x1f542f047b181ce 0x178c21487b7059e 0x14fc2ad851d0f9a 0x17ba3f0c4170aa2) (w 0x1474111808b0f6e 0x169c2ee84170ab6 0x1f8609b822d0fc2 0x88c04587b70c15)))) (q (q (q (w 0x14743f085e70b62 0x8b421084170ab6 0x1edc42345b1826e 0x5cc21085b10bcf) (w 0x5c0d281cc8b63 0x1f5430440178006 0x179c21487b7059e 0x17943e6851b0a8a)) (q (w 0x16c42f986170c22 0x21540b881730496 0x8b42108821031e 0x37c07385b68b63) (w 0x182606e85ba8bcf 0x16ac2d280890bc1 0xcbc19c85b08b57 0x115c0ed846d0582))) (q (q (w 0x12cc25a84d30e8a 0xadc33345b18962 0x17860a08598856f 0x16c426781db08cd) (w 0x199c15e42b7856e 0x88a15bc1db056e 0xdc424b45b18122 0x11de1a1847686e3)) (q (w 0x131e14583e9098d 0x1612305c1550cb5 0x19cc0984287850e 0xfb41f5853c8b0b) (w 0x185e237806487d7 0x73232dc17f0ee1 0x1340d64667808e 0x1d1618183288ce7))))) (q (q (q (q (w 0x10f23b8c4350959 0x6cc2c3443d82ee 0x3ac09647e19076 0x11241e9412d812a) (w 0x1cc40b844498992 0x21f602081ce9043 0x146217bc2f70041 0x1aba43fc0e707ca)) (q (w 0x1f9a440c20b0412 0xd7c24547e787ce 0x1e841da841a86bf 0x4b44068584876b) (w 0x148438a412d809e 0x1b4c18d82cc8917 0xd7c23c431b88d6 0x16ac2e8435f88ea))) (q (q (w 0xc6e1b7831a88eb 0x20d22c2c33908d9 0x5f43948227109a 0x21340d281ca906b) (w 0x221604b80089107 0x89e105820f044d 0x16e2032c17500c9 0x13840f448878462)) (q (w 0x18741f2861289c3 0xac426084a49113 0x13d407444c18ae2 0x15c27040e989b6) (w 0x136e220846c80af 0x165a270c04d103d 0x1d743b544f587ca 0x6d441d488b8122)))) (q (q (q (w 0x1340e841b5837a 0x223e1ce859c911b 0x1cda448c39d0825 0x32410c473781ba) (w 0x224e1f285428193 0x44637c81110b49 0x169637c871b0b51 0xdf42d5808b0b45)) (q (w 0x22561cf85888e37 0x15662ac83e70e69 0x1f5244bc2310b39 0xf9c39b4899859e) (w 0x226e118858e8e6f 0x13d42cf489d8b3a 0x12ba27ac5510826 0x2442f1489f886a))) (q (q (w 0x13942d848a18c0e 0x229634285b09147 0x1772453c0e70b21 0x10c43ce48a981ce) (w 0x22ae0a4858a8f3b 0x129a050c0a11109 0x171a442c231073a 0xd0c23c4887910e)) (q (w 0x6f42c348ad83c6 0x12443b841bd88ce 0x22c622a8782915f 0xbf607282fd07a9) (w 0x162a32cc6590585 0x142a459c58d027a 0x1964160450b8a76 0x196609e87528a77)))))) (q (q (q (q (q (w 0xaf22acc13d0ab1 0x5042c448b583ba 0x184c07385f6916f 0x22ee1d285f69173) (w 0x169a0a3c1470b15 0x22dc2c648bb9176 0x16d41cf860e916f 0x22fe2c0846a917b)) (q (w 0x166a460c2430cc9 0x1a2c31248c38972 0x10431c48c58376 0x48445385968c73) (w 0x231e16583c8914f 0xf72464c0f907b9 0x109423648cb8642 0x1960b68064919b))) (q (q (w 0xaf40b6817904dd 0x1e520b6c24303be 0x5e616a878106d6 0x22d2121c2d50725) (w 0x208c2f843938542 0x1c3c434849a9047 0x22d621c858690d3 0x15ba0efc16b03be)) (q (w 0x234623588cf8622 0x17c2469c2d50cf6 0x170246ac5bb01ba 0x34a46bc7530c4a) (w 0x3b434e436d86da 0x6623e801891b3 0x1c6a14fc29f0d25 0x4f439b447d8436)))) (q (q (q (w 0x2fe0a480be827b 0x11aa0a4c0df04f9 0x13a4134427d88ae 0x1594223454d8a9a) (w 0xe8c2c444478d6a 0x21042f746938b3a 0x1cde1b383dc8e37 0x4e62c481390b15)) (q (w 0xede20d83b70f41 0x17ca420c3f50839 0x79a2f7c5ef073a 0x89c13740018002) (w 0x216423541e782fa 0x73c0b881b30842 0x5f40ed823d0396 0x79a113c7170d5e))) (q (q (w 0x20820f3c2270572 0xb02113c8c103b6 0x79c11381dd0cfe 0x186c1ce860e83cf) (w 0x8f61f28412844f 0x1c32055c84d0155 0x8aa137c0a510ba 0x5f40e788330032)) (q (w 0x15d42f9401983b6 0x49442d42b98bee 0x15ec2bc85030aae 0x176443f861c8aeb) (w 0x15d425386190c26 0x18c08d83df0572 0x8ac42380770106 0x7d436588bf0dfe))))) (q (q (q (q (w 0x4dc13780190012 0x8b40d781b10582 0x6940208431065e 0x73c233846b106a) (w 0x5f442a81cb109a 0x79c25b84b903b6 0x9140ed883480ef 0x66c135407780ee)) (q (w 0x36c13441b1839a 0x1ff2122c28503cf 0xd443dd426f8842 0x9bc00c80090573) (w 0x1dc0ed817d109a 0x1de09c858c8033 0x17da09cc1751105 0xf9c309426f8bde))) (q (q (w 0x179c43b85d286a3 0x73c191827c8aeb 0x5f44298171085e 0x12c40b6842103b6) (w 0x5d442640198032 0x17b40a585a682db 0x8ac03587a684fb 0x1b2e1f385428cff)) (q (w 0xfa0d8c4e90361 0xd43dc403f8666 0x5b60ec816c89d3 0x135211cc23907e5) (w 0x7e60fc820d0416 0x5d60ec81750395 0x9a105c6ff064d 0x52c2c443f382ca)))) (q (q (q (w 0x1c5e45585928e1b 0xcaa3d3c17b0ce5 0xd1c3c047b9805e 0x20ce04385b68f77) (w 0x1d5a23ac47d08e9 0xc3c2b048538106 0x5142c5485b8cf6 0x1f1e05387c6828b)) (q (w 0x106a0c6c18d104d 0x8dc20d485d82aa 0x2306182832c9157 0x171a0a2c1450b11) (w 0x16942ef48db850a 0x237642a846a8b4b 0x175209dc13b0b15 0x178645b85af0bc2))) (q (q (w 0x1dca45bc2330fd9 0x1c342cc48df8922 0xc5618a85388e1b 0x164a128c2510cc9) (w 0x179c13445398e1a 0x23861d683fc8ccb 0x164a471c1110569 0x5ac45a4145828a)) (q (w 0xb6c0bf842e916b 0x2396043858885b7 0x1632473c15904bd 0x1e1c115413b8276) (w 0x8b40f086ea8f0f 0x1bae0be87290456 0x11d62d584750b95 0xe1a2d5c8df02e1))))))) (q (q (q (q (q (q (w 0x189430448df8d16 0xbfc33d46098242 0x227c109849c91d3 0x84c12c449d8ee6) (w 0x10d40c688308427 0xcee19d88b0831b 0x1e7a458c421085d 0x6fc08d40b18162)) (q (w 0x23ae06d8122837f 0x1dc2032c19300c9 0x2ca0c9c2411092 0x14da059c003000e) (w 0x14da02cc35d00b2 0x1d5a1aec36300a2 0x115c148434f869e 0xd8e24987728523))) (q (q (w 0x6e63c181b90e8d 0x21406080510241 0x2160cb817080a3 0x217a3c1c04306c1) (w 0x4402c4849800e 0x217e45184fe8023 0x17f20c1c183050d 0x223437842878376)) (q (w 0x1b6e36d832c8de3 0xde194803f006d 0x10ba01fc53f0709 0x20b409a48a382fa) (w 0x23b619c81b8905b 0x222a093c8df024d 0x1f52477c1e301b6 0x152c1ea48f18a8a)))) (q (q (q (w 0x2016402856e8a97 0x23ce2d4808b0bbd 0x1ac22d2c1110b49 0x59c09946b183c6) (w 0x10fe21f846c82cf 0x110424684210edd 0x39c2a5864c891b 0x1bfc0dc81708edf)) (q (w 0x1dcc1b1848d092a 0x23d61a183d086c7 0x1d1247bc8770b21 0x14d42e14745808a) (w 0x17c247cc5ff0be6 0x174a47dc8d70c12 0x2241c148fd87ce 0x8dc1db48ff8746))) (q (q (w 0xddc0404237867a 0x85e10782168103 0x84e2558213095d 0x223219ec1550cf9) (w 0x1bc40e8437782fe 0x13760c584dc8957 0x13c1ca8425039d 0x56e0ad82368de3)) (q (w 0x8de0e984310c59 0xcaa316c46b08ca 0x110c1e9488d838e 0x1c1c40443d38992) (w 0x132612586ae8887 0x14f2480c30f064d 0x1cea1ccc3990736 0x1c621cdc52b0ae2))))) (q (q (q (q (w 0xe7c20b453d8e4e 0x105c34d81ba8e4f 0xc6c20e473b873e 0x6a410385048637) (w 0x14406081890016 0x62609280c3056a 0x107420f82eb0e41 0xac20d4c3290656)) (q (w 0x22842e941898312 0x17b2103c7d5070a 0x732282c5f70462 0x1edc38e8463006a) (w 0x1402021c0430ff2 0x9123fcc22d057a 0x76428842458ce2 0xe1434488728a23))) (q (q (w 0x187a482c08b1207 0x1cea483c8730d0a 0x17cc2d385f50116 0x105c38145f58be2) (w 0x146c28a85570a56 0xc440186ac8e07 0x24261e0889e8e77 0x1efa2bec1510af9)) (q (w 0x72a485c09111be 0x5d60f58175106e 0x17ea0f5c27503a1 0x1143644287850e) (w 0x1b260a982c28bf7 0x17e42e488eb0bb5 0x20261ce8808906f 0xe12120c241115d)))) (q (q (q (w 0x24361cf88af8116 0x13c33080630265 0x4e609c8170921f 0xc36196830d0655) (w 0x1652122c2450ea5 0x1f6c1fe46938d26 0xce433c8841083a 0x20d4123801887fb)) (q (w 0xe7420b401983b6 0x4ee09d8592848f 0x6323c1c1a10f05 0xdf4103418d896a) (w 0x1f6e21a8586840f 0x172a420c39d1031 0x198c448470b8e16 0x21f60e9887c9223))) (q (q (w 0xca2489c43b0cf5 0x170a18bc621062e 0x1164235491581be 0x245e258859a88b3) (w 0x7560ea87110581 0x16b23edc1b50fb5 0x10541cf88bd07ca 0x17ca1cfc37d082e)) (q (w 0x1c1c11e427d84fa 0x24660ac829e917b 0x21e643c88d50245 0x1772385c70b0bb1) (w 0x1d4409145058a0a 0x235619c84e88ea3 0x198248dc1e10d2d 0x1f7a063c6ad018e)))))) (q (q (q (q (q (w 0x16623efc36f0876 0x76426d47178e2e 0x24760a6875a89b7 0x1c92037c2e100dd) (w 0xb4616886ff0f72 0xb8623284cf0e99 0xdd621a87df06e9 0x20d442581ef1071)) (q (w 0x10c422986e683df 0x144a232c46d08d6 0x84406746e78686 0x179c2dd40d581aa) (w 0x179e43b85f101ba 0x482345c68b11fd 0xe8c1cd425384a6 0x21cc3bd87148e4b))) (q (q (w 0x13fc27284fd0a42 0x1dee00c858e8e9b 0x16b23dcc8a90bc5 0x181c2fe86130472) (w 0x1fac3df85b88473 0x17641d185a28c0f 0xf5422888ac906b 0x148435a856504da)) (q (w 0x179c47d834309fa 0x16ec0f185b70b82 0x8c4226835e87ab 0x5a42b68529051a) (w 0x8040ce818509c6 0x19941368873044a 0x13fc290856509ca 0x170425f88fb09fa)))) (q (q (q (w 0x78c2db84b30bce 0x5a62dd84b10b8a 0x19ec195802f0f9d 0x4fc2c4402f8c7a) (w 0x1b605a806c830b 0xac420a806f0825 0x13dc29585510566 0x1be14084fd09f6)) (q (w 0x2d616686ff087d 0x6762f2888b0ba9 0x50a100c2e506b9 0xa3609b87170eb6) (w 0x16220ccc19905ed 0x4fe2c9813f02b6 0x73a159c049103d 0x642c942f782fa))) (q (q (w 0x740f5822a86bf 0xc026817b0db6 0x65c3d6417b8976 0x18920cbc2290456) (w 0x13620f5c61f0c46 0xc3d34229802a 0x10fe00c813a8457 0x151c29f85330981)) (q (w 0x12c6331861e88a3 0x1edc3fe84631119 0x10ec3dd44c185aa 0x12ba26cc85b0dfe) (w 0x1c6a220c4410f92 0xc8c21444e382aa 0xd8425c842109ef 0x14a62368587033e))))) (q (q (q (q (w 0x15b614784c902e1 0x95641382550f6a 0x1bbc2ea88410bb1 0xf2c36a859b0c0e) (w 0x175c37784468b8b 0x111e25c84bf0d76 0x16e434c84430bd1 0x139422385b10bca)) (q (w 0x16542e284fd09fe 0x5cc02082430972 0xd8411680c5019a 0x640cf87b50396) (w 0x54c09b85290862 0xf2c29d81590daa 0x15b212ac4bf04aa 0x95625f825503be))) (q (q (w 0x16742c483a51179 0xb540e486da8887 0x110c2cc44b98ffa 0x58414986af045a) (w 0x4dc12a85290862 0x1b3c3784161897e 0x12fc1e5852902c2 0x58625f8529086a)) (q (w 0xb0c398878d0109 0x12fc2948161010b 0x95637a85a682c3 0x1bc418480430e75) (w 0xa4e43a804f0d42 0x21c42882330eb9 0xa7c14d850a8613 0x110e07886dc8537)))) (q (q (q (w 0x73a18dc31b0cb9 0x10e437b44bf8fea 0x5860ed81608873 0x88a285c1c30b0d) (w 0x233419545298466 0x17161d188ae8adb 0x1a5a2ebc24f0431 0x76c36445e78412)) (q (w 0xcb401a86da8c7b 0x199621a87e08cc7 0x7ca35dc15904a1 0xc441d941f382fa) (w 0x1b761a780088d93 0x2ea39dc78f08d9 0x11c01a817d0e3a 0x13862708007109a))) (q (q (w 0x13de3a3843509ed 0x166a153c1b5054d 0x213c2c344b7896e 0x1d6e00c81db037a) (w 0x57a164c2c905a1 0xba0afc1db0e46 0xb4619c802f85aa 0x20123aec1e11095)) (q (w 0xe8c30943f587ea 0xe141c383430b5a 0x16bc04588628747 0x19e447087a28f1b) (w 0xc6e19c831a8f1f 0xca23d3c0870b4d 0x239c34a47b58672 0x640b7816b0726))))))))) (q (q (q (q (q (q (q (q (w 0x1d3409047bb89a6 0x168441981688e9b 0xb0404281bc82d3 0x10a4231832a810b) (w 0x44c18e82be8f93 0x5bc079829700ea 0x4ec29d807681e7 0xfd203bc13701e6)) (q (w 0xdc410c40f38802 0x6e42d54113819a 0x1ad42c183d2852f 0xc7638688f2857f) (w 0x17321b8c70d0b51 0xabe2e785db055e 0x83c08e8319004d 0x6142c6420f8422))) (q (q (w 0x9e03c8026830b 0x9a21e9c343098d 0x23221fac0e70506 0x166a263c30307f2) (w 0x11bc24b44918922 0x126e237849a892f 0x166a210c46f0841 0x11bc0fb447b88f6)) (q (w 0xd66237835883ef 0x166a1a3c3470b35 0x11bc1a9434b8696 0xd5e237835686a7) (w 0x12f21adc46f06b5 0x11bc0fd44bd88de 0x1266237849883f7 0x166a247c48f0b35)))) (q (q (q (w 0x11bc38741f583ea 0x16ae237872c8a77 0x166a386c46f0f29 0x11bc434470f8f0a) (w 0x5e623781788e5b 0x7e233fc46f0cfd 0x11bc37e41f988de 0x1e163e3859a8dfb)) (q (w 0x19224ec46f0939 0x11bc2fa406588de 0x906120859a8beb 0x166a15cc2b90b35) (w 0x11bc1ba44d989b2 0x7be0f7859a86eb 0x1e323cac46f1161 0x11bc089478d88de))) (q (q (w 0xa5e14b859a8227 0x1c5a237c89d0b25 0x19022cdc12f01d6 0x1f6c35747c7809e) (w 0x2e23e7c4d303b6 0x2b4002882d003e 0xd4430c401f8092 0x2160ed80848173)) (q (w 0xd4607d801f0ea9 0x1ab200fc01f0011 0x7e00f8351014e 0x230c1a8c4210085) (w 0x1124135401f803e 0x9ae06f83e9050a 0x156a142c0ed0d51 0x1a8c20981d30362))))) (q (q (q (q (w 0x2401a86a08363 0x21ca224c04f0e3a 0x22351c52b0a2a 0x1d5605382db0086) (w 0x1f6e308839d0c25 0x199203ac0750235 0x1fd619b87e18386 0x10aa285c50b0855)) (q (w 0x46a22fc85508be 0x44c3d0411b80fa 0x1a5c30341138832 0x1fac09285bf0106) (w 0x1a5c20c85e48c0f 0x242c0418397073a 0x1e861a183870faa 0x183c43283e90985))) (q (q (w 0x160c2bb87a10b7e 0x16fe30384fd09fe 0x1284404839710e1 0xfa422385730aa6) (w 0x176c37785b70ba2 0x2282223c8c30b7e 0x44a2b9c0830d2e 0x130c1d186d500e6)) (q (w 0x13f427f85830aee 0x174c2418573024a 0x1dc22386150c9e 0x22d42ce87f100ea) (w 0x108421884b90fea 0x9c413a804f0b0e 0x2413b84bb1186 0x6941678041038a)))) (q (q (q (w 0x13a410583290ece 0xb2c1998311063e 0x6cc229874308b6 0x175c328861280e7) (w 0x16b4291807b09ca 0xa040f1876504ce 0x170430885fd0bc6 0x15420a40778be2)) (q (w 0x180c2e383e70292 0x1f5202ac5f70c32 0xf9c1ce88910d36 0x37c14086b080f7) (w 0x17cc3fc85ff0bca 0x1a243ea411380f6 0x16f40f1839d0ca2 0x44c2dd85b90b86))) (q (q (w 0x1f3202ac34300aa 0x163c2a385f50a3a 0xe5c1e0822d0faa 0x1dc02a83630ee2) (w 0x16540fd811b0e2e 0x66c38e817d0e9e 0x133c26884b3122e 0xc400384550996)) (q (w 0xcbc18b88d50052 0x215c016832d059e 0x21340b9845d056e 0x12d40d284e908c2) (w 0x171a014c1b300e6 0x220a016c6190fce 0x10ec26a4055896a 0x1ce41a1868a80e7)))))) (q (q (q (q (q (w 0x44e20083c280ef 0x169213ac2c7118d 0x1fa15bc15702aa 0x45203fc2cd0632) (w 0xb2c1d383731006 0x15f420e812f00fe 0x1fe0a880f107ee 0x126a078c7e509a9)) (q (w 0x160c262411586f2 0x96c00942c78a5a 0x4e0b5821b02de 0x15142b881bb0471) (w 0xc74439851b0a2a 0x4dc009827d108e 0xbc211cc21b0b2a 0x8e413ec45703ae))) (q (q (w 0x4dc33c86950966 0xc5e15587168473 0x1a5422b816f0936 0xde418b4319826e) (w 0x115c11c827d0632 0x8e609b86790d2a 0x19e434a8457062d 0x9f411c8481026e)) (q (w 0xbbc17084d48473 0x115c15582a505ea 0xb8213ec16f0a76 0xdbc08982cd05ea) (w 0x1a5438b41138876 0x13541488339026e 0x8e429d827d0226 0x44e25a845702de)))) (q (q (q (w 0x245a11cc2a50e2d 0xa8411c41138226 0x1e3a11cc1370f1e 0x1c32148c113026e) (w 0xaae202879305d2 0xaac26a81150239 0x5bc0db871704fa 0x45622b8917026e)) (q (w 0x5bc26a853b02f1 0x4742028716823b 0x245c08a82f10632 0x8e4148869508ae) (w 0x44e09b84b30226 0x86c09b869508dd 0x134c38b41138226 0x47608982a5022b))) (q (q (w 0x4dc1da86770775 0x476089811d02f3 0x2208ac1150225 0x17408c80ed101a) (w 0x6dc01c80b480bb 0x115c26a849300ba 0xe62698143026e 0xe420383c106c5)) (q (w 0x45408e814b06e2 0x134c2c9811309a6 0x44c0bc85990226 0x124c37f80f08073) (w 0xa941b1845709aa 0x174266877280bb 0x2d421d81b8816b 0x2d613e805d80ba))))) (q (q (q (q (w 0x1e4c078c2e90f2d 0x18c2089c4570842 0x56c19785f304de 0x17b428285a70c5a) (w 0x105c3ce84a0822b 0x15c42b38557073a 0x53400941198ac6 0x46438c85d50b5e)) (q (w 0x11dc2b485030c92 0xe410d86e7022a 0x3c405a87bb096a 0x126c1bc84810842) (w 0x44c26a805d02de 0x165c1be8457054a 0x1e042ca40138966 0x126c1b580b50026))) (q (q (w 0x44c26a805d02de 0x1bc2009c457054a 0x119c2ec81158f06 0x15a428181d70c92) (w 0x17dc3c0859508ee 0x126c1b580130c26 0x5bc08984d50902 0x115c25a84b30072)) (q (w 0x245c05a805d054a 0xb3418a84d48027 0x115c178816f0936 0x17dc47785c680bb) (w 0x203c2e940b58bb2 0x15d40ce888b073a 0x1732089c21b03c6 0x17c42f985ef0ab2)))) (q (q (q (w 0x16da08cc5950b76 0x44c0ce888b11fa 0x2d408c81e30aea 0x17205ac21b0b2a) (w 0x1cb41c884d506d2 0x3340a980c5016a 0xe4c116825f02ba 0x77434a84b5122e)) (q (w 0x5bc10d84d30542 0xe4259845702d6 0xdb41c8405d8026 0x17400981628227) (w 0x1e7c0cc8112823b 0x4741d782d08227 0x1840cc80d2823b 0x1e443d2811306b2))) (q (q (w 0xccc1d94061813e 0x115c235846700c2 0x5ac10d825b0966 0x75c48b816f00ba) (w 0xb43094061823a 0x16c43e685cc805b 0xce408a80b48227 0x115c0eb846b08ce)) (q (w 0x12d400980390966 0x22b2030c061122e 0x9b414085fd089a 0x13f429085650e2a) (w 0x78c048876b07aa 0x11bc03041158aea 0x1602030c21b00ba 0x75c23584670526))))))) (q (q (q (q (q (q (w 0x18400984b308ae 0x19842ba40618436 0x52e38a811d81b2 0x9b40cd81d70d41) (w 0xa040b4866101b2 0xe400984b50296 0x52e48b81e30966 0x74c0b482930855)) (q (w 0x1f34471853502e6 0x148c28f84e50a56 0x169403084210296 0x17425a89170436) (w 0x52e25980390026 0x1e0c0b4c6f108cd 0x37c18485cf03ae 0x17f430185bd0b52))) (q (q (w 0x245c22b81e30296 0x52e259801300ba 0x119c3148431094d 0x22ec20981d70aaa) (w 0x17dc1fe88230be6 0x115c10d85a50296 0x17400980390966 0x13520a5c061096a)) (q (w 0x12041a480d70102 0x128c13d8595072e 0x841588885094e 0x155441785330c52) (w 0x1bfc21884150ab6 0xbc42358467065e 0x245c210803908ae 0x17dc0b5816f04b6)))) (q (q (q (w 0x86c02e85050bda 0x17cc25980131046 0x12d4030814b0cfa 0x45438540d783ae) (w 0x70425c8595016a 0x108410d86f10076 0x2d60d086668077 0x13943e688790e15)) (q (w 0x1494291817309ce 0x1c4438a81cb0082 0x1bc401d827b035e 0xce4199811d016a) (w 0x35c0eb846b08ce 0xe425984570436 0x245c25a805d0026 0x12a4039401380c2))) (q (q (w 0x11ac00981b506c6 0x4e0eb845708ce 0x184a01cc9150c21 0x163201dc5c701be) (w 0x1ae40dd405d809e 0x120c28940618686 0x35e48c817080e7 0x37e3e686e11159)) (q (w 0x74208ac36906a5 0x1662024c04902fe 0x1f4c3b9411d912a 0x7640eb814b913e) (w 0x155c209878c82f3 0x123410941998a8a 0x68644486188337 0xe520dac2310561))))) (q (q (q (q (w 0x40e08186a705b2 0x205c2a3853311c5 0xb641a186a5070e 0x20c1ca8613059e) (w 0x1ca081c103026a 0x17f42d486050686 0xe8c2a38533036a 0x40a039c395059e)) (q (w 0x4dc21a86030976 0x10ac00481d3121e 0x13c2fd81d1039e 0x5c2081c4210cb6) (w 0x1df43f08279042e 0x13c00380fb026a 0x10940bb84210cb6 0x31c06284ae836f))) (q (q (w 0x1aac07f88030d3a 0x10942ce81b70012 0x31e08184210cb6 0x40e3a084630d9d) (w 0x10a408184bb0db5 0x31e0278421018e 0x17ec05281f30d49 0x13c0be817b0d82)) (q (w 0x86416584968207 0x1c8c25d8271060a 0x73c2158463032a 0x5a20bdc421009e) (w 0x70c0b4c4bb0052 0x127c40b825d02f6 0x16c00380050efa 0x16e02780fb026a)))) (q (q (q (w 0x178c2f588430c8d 0x1f2413d82cf00e6 0x16c0e682790976 0x4dc041877d0842) (w 0x205c48781350b4a 0x13c002800701f6 0x40c2ca80c7093e 0x1ce210865a80b7)) (q (w 0x31e19084250afd 0x108401b87c90602 0x3fc401869d029a 0x1a942fd86cf0d56) (w 0x13c02d80730012 0x54c34e405b8206 0x5ee35580ff1006 0x16c08181db02d2))) (q (q (w 0x73415d827882d3 0x243c09a877d02d2 0x5ec039800901f6 0x16e027810300b6) (w 0x128a039c2090579 0x16a081c4830862 0x1c7c302405b896a 0xfa447a41359002)) (q (w 0x5ee48881b482d3 0x18d20cac3af0f21 0x12ec1ad41b7808a 0x1a3c25341c19186) (w 0x82a10cc38303e7 0x1cca11cc2c90c8a 0x152a12dc32d008e 0x1644453825d81ce)))))) (q (q (q (q (q (w 0x6142c9427d8b2e 0x97612e86248523 0xe2405886c30011 0x19c31f825b00ce) (w 0x2c612d83890162 0x96e1aa82cb1181 0x108439e834b0599 0x542178229061a)) (q (w 0x19c004801504b6 0xeda12dc7e90162 0x6421f814307ee 0x640a14293826e) (w 0x13e440e81370836 0xbec13e42938526 0x2cc149833f0106 0x2c412d81c10b1a))) (q (q (w 0x2c612d840300ce 0x100a0e0c39d0c5d 0x2c612d80b10606 0x1b0432b846309c1) (w 0x49402083290842 0x50a12dc3030106 0x6412d81370836 0xda41c385470a06)) (q (w 0x165425b835706ce 0xb3c2c6833f0106 0x96e058838d00ce 0x229a13ec3870b29) (w 0x13e438c429391be 0xa4c2ca42a1903a 0x640a182cf067e 0x96c1ad82a11186)))) (q (q (q (w 0xe34033858d0106 0x2c400e80090162 0x89c30e40b180ce 0x4d440085ec844f) (w 0x741eb832c826b 0x2c403380bb002a 0xa4e3a4838284b7 0x5400e80031181)) (q (w 0xd5416580b10176 0xe0a058c06704b6 0xe34105425b8c66 0x22150c0b1068a) (w 0xd1403386ff0452 0x2c415082a58606 0x178c12e85dc8543 0x11c33186668557))) (q (q (w 0xe341c784210982 0xaee15080b10712 0x1ff2164c66303a1 0xaee21080b10576) (w 0xe3415d83470471 0x5436d42398162 0x8e4150838d0012 0xcaa00ac0670162)) (q (w 0xd4400440b18672 0x8e600a8067015a 0x200c00d84bb0359 0xda41b3885d016e) (w 0xd6c00a804f0662 0x1b6a11cc0670472 0x217405b8803003a 0x13c11c83470696))))) (q (q (q (q (w 0xda400a836700ce 0xe3401942398662 0x10741f884f88543 0x2dc0aa860b083e) (w 0x4a419542bb80ce 0x541c4838d083e 0x8a415d42d18472 0x8a611c801505a2)) (q (w 0x207411cc357096d 0x2bc033841906d2 0x8e215dc0150452 0x19c15d84f906ce) (w 0x8a600a8229015e 0x8e600a80af0b29 0x52114c3390451 0x47414940a5814a))) (q (q (w 0x47619f832f0a72 0x21141c0853f09e9 0x245c1b581370ee6 0xd6c1aa8131059e) (w 0x1d143ac832b022e 0x19c19f8083023a 0x2bc04e80190452 0x5405280450472)) (q (w 0x742052c2290b32 0x2b43cc411d82e6 0xbfc1aa4239802a 0xf5c18242938596) (w 0x29403388030526 0xb4603386b28577 0xcaa016c02d0bed 0xe3400a81290dfe)))) (q (q (q (w 0xaec1c682390066 0x10c00a4129802a 0xb2c1a383050842 0x10e15d82a50252) (w 0x245c23d80c70f91 0xd4350804503a2 0x27c149835b060a 0xb4403380150086)) (q (w 0x10e00a80430136 0x21b43c1843902e1 0x24740a980c50552 0x198432d80b70012) (w 0x12cc00a8357009e 0x12ec25b81fb0842 0xcd204dc067014a 0x10c00a809b071a))) (q (q (w 0xb3c1c6827c8137 0xcb2062c33f0106 0x10c19640c7836e 0x1b5c04d80150256) (w 0x54033809b0202 0x4a60a688d88137 0xe41e889170da9 0x1d2a01cc6110be6)) (q (w 0x230c0168039073a 0x2419787730252 0x5419f80830e46 0xb3c08b80430452) (w 0xdac1ad80b70b2a 0xe34033809b06aa 0x3142a086b5003a 0x19c063409b814a)))))))) (q (q (q (q (q (q (q (w 0x10e00a80430136 0xc3418283d90261 0x1e64025801d065a 0x12e0218137002a) (w 0x4dc05282a11005 0x26e00a804b0086 0x1042019c1370065 0xe436a802d073a)) (q (w 0x1c3c461891710c2 0x150429f86b50aa2 0xd6c1aa8033018a 0x8a4033833f022e) (w 0x16540258045026e 0x10c00a809b013e 0x4dc3ff402d865e 0xce00a80450086))) (q (q (w 0xcc01687590261 0x4dc00a804b008a 0xeac32140158086 0x56414d402d8716) (w 0x129c24182268067 0x77422c40398946 0x11604585288087 0x1cc4161818f02e1)) (q (w 0x1aa43fb80b68097 0x69400b80071092 0x5e02786a1039e 0x76c16082950109) (w 0x30410080c280cf 0xa7c0254085860e 0x19ec364846a8097 0x54121402f805e)))) (q (q (q (w 0x29c224409b8f02 0xea404d40a58f8e 0x5cc34340a78f86 0x31e0ec81ce818b) (w 0x79a08bc0f30831 0x244c04d412b8502 0xad443e8124831f 0x1b320dbc5330a06)) (q (w 0xe9c32141d98082 0x246a0eec2d50136 0x108446141e78106 0x31e0bb80c683f7) (w 0x48a0bbc78b0241 0x1bec2d342018c4e 0x156c29987ab056a 0xf843b64229847a))) (q (q (w 0x2a41a7423987c6 0x17fc41485fc8153 0x9f633f83dc8487 0x482149c1ed0c2d) (w 0x50a14ac2210d22 0x18dc448429f875e 0x5f419281ac8543 0x19c409542a59146)) (q (w 0x1a8c29a412b8cb2 0x6d431187be8553 0xb4615f84fc8577 0x104c11e81ff0471) (w 0xb743148551094a 0x1d7c44584ff09f6 0xb66048876b0ec2 0x8f40ff82e30471))))) (q (q (q (q (w 0x154425284a70826 0xa5427f84fb0c52 0x83a11cc1210ebe 0x1aec06b420f82de) (w 0x6661be819881af 0x195c42684630651 0x12dc210817d008e 0x4fc09d42e18606)) (q (w 0xc0c38e413f8286 0x1a342ea42e9808e 0x17541f786de85df 0x173c2ed85b70dde) (w 0x1d2c17742f18e16 0xe5c06a884485df 0xbd43b0858e85eb 0x20540b1802102e2))) (q (q (w 0x100c167862105e2 0xc00380bb0606 0x4d401880470e26 0x36417485950966) (w 0x3e4080813b096e 0xbba003c2e1020e 0x5e41cb83c108ea 0xcbc20182cf000e)) (q (w 0x3e409d88490666 0xba42ca80d90202 0xc0c023832905c2 0x76c02383030f6a) (w 0x10942c340079092 0x76c42680b50063 0x2ee18184b30806 0x177a018c0311099)))) (q (q (q (w 0x147415a82af0b62 0x1bcc2ec40f98a66 0x9bc113809103c6 0x15a41bf83870d32) (w 0x1692080c5950a8e 0x40407c822d01a6 0x541b386ad093a 0x5cc263807d067e)) (q (w 0x118c285842b006e 0xb3c0b8803103a6 0x12cc17085950806 0x1bfc25b84210976) (w 0xba406380210652 0x1ed414680030c42 0x11c18180070176 0xc0eb80b48007))) (q (q (w 0x1e21d87368007 0x212018c33f1215 0x79429b40378466 0x64a03ec221090a) (w 0x1ef425240bb82fa 0x9413440d38462 0x113c136402584ce 0x3e627e825d0a42)) (q (w 0x30c028800b01d1 0xf8c1ae40518046 0x104c20b82e50016 0x13c42ab80c30182) (w 0x88414a80230a36 0x3a604381410fba 0x105c00580e50109 0x30c09086530826)))))) (q (q (q (q (q (w 0x50427884e70aae 0x11c4337400b810e 0xb140f480e507c6 0x13ac276850f09ae) (w 0x34029836500e2 0x50406180c105ce 0x1f402b405383fe 0x39400783e305c6)) (q (w 0x4843298413082e 0x13bc27984fb0ab6 0x129c11181ff00a6 0x2c2bc851b0dda) (w 0xe940a0808701d2 0x3e3f780088017 0x51c027890f11b2 0x1fca029c0bd026e))) (q (q (w 0x4dc027866101de 0x178405e8053028e 0x19ca029c0bd081a 0x4cc00480ef0036) (w 0x2364027890f0cc2 0x4dc14d4057826e 0x15e02b840d0bc2 0x92c0b8804f03a9)) (q (w 0x15c459814704a2 0x22cc0a3863d026e 0x4dc096405780ae 0x14c1b887170286) (w 0x892029c40d00ae 0x21c14a40718106 0x179c394407d8466 0x1944384826c810b)))) (q (q (q (w 0x1b040208200817b 0x74c30b86e9045a 0x1f2032c17d00ca 0x19540da407d83c6) (w 0x21ec13640e98e2a 0x3be28d85250ca2 0x40611181730859 0x1e8c1d687210cf5)) (q (w 0x41e09b83390cba 0xb6320802d0135 0x41c02bc0570b31 0x2b409b8700820f) (w 0x4860838142815b 0x41c09b841f0285 0x41c1484141815a 0x41c14f4147815a))) (q (q (w 0x41c1488141015a 0xebc4554141815a 0x4dc14881430276 0x50417980ad020e) (w 0x73c41581d08327 0x50403c833083cb 0x51c1d780a3019e 0x106a03cc193026e)) (q (w 0x35406780790102 0x4dc0a380a3075e 0x2b40a18193000a 0xebc20d4005820e) (w 0xa4409083f7026e 0x1e6083813b020e 0x1fe1fb807f0835 0x1fc040c1070289))))) (q (q (q (q (w 0x4dc097809f015e 0x14e203fc0050d02 0x1e403f81070886 0x1e403f81070e2e) (w 0x1fe083871680f3 0x2092051c22d043d 0x2b60028009026e 0x4dc05680ed025d)) (q (w 0x1fc0838539013e 0x2be083859280ff 0x2b609b88d90159 0xac08480690329) (w 0x20404f855d025e 0x1fc03c8137015a 0x4ea034c1210057 0x1fe148807982b6))) (q (q (w 0xae034802b020e 0x612034c4830941 0x484083807980f2 0x1a7c0044081815e) (w 0x4dc01580810ff6 0xb3c4814005800a 0xae197840f0656 0x201c20b82dd0021)) (q (w 0x202c01180911206 0x146c2ab85451116 0x105a008c1e30eee 0xfac1cc838505ba) (w 0xb54331402387da 0x892040c1db039a 0x43c308409f83c6 0x2b62e085fd0c2a)))) (q (q (q (w 0x852057c1bb0c25 0xa0c3eb40cf865e 0x39c00582aa81db 0x150c3658077079a) (w 0xc1c00840778686 0x146c2ab81990e4e 0x1dc2f185f110e6 0x1dac02887be8023)) (q (w 0x41e258823c80ef 0x2a084c1d30569 0x177408c85cd0216 0x12242af84328217) (w 0x8f41a083e30a0e 0x154416e83830826 0x14243af86290aee 0x189407384ff09f6))) (q (q (w 0x8ec2f185dd0b96 0x3401b410f8466 0x154406182230826 0x14fc07184f30a3a) (w 0x24343b087a90a8e 0x1440868412801b 0x140c27985510182 0x1af400685470a7e)) (q (w 0x36119890d0ec2 0xde218854f09fd 0x13942bb80d30705 0x224c2fc40518c52) (w 0x3940c440c18be2 0x140c279822f0e72 0x151c2ee85ed0a66 0x34e04481bb118a))))))) (q (q (q (q (q (q (w 0x13c4273852b0311 0xa5428d851501c6 0x17c411781e310e6 0x22406985fd0bc6) (w 0x34e0b982228113 0x38e2e588c50bb9 0x2ba06ec0dd04a5 0x15dc143857700a2)) (q (w 0x129c31d87cc815f 0x24404f40e58862 0x43604888c4813f 0x18542f586490bf1) (w 0x177408c85f68243 0x4be0f287288233 0x17ac04882310471 0xf9415086488277))) (q (q (w 0x51642f87be8283 0x4be0be8085025d 0x1baa0a3c11f027d 0x8b43ae41858106) (w 0x13f429081eb07ea 0x7b40fc41898c4a 0x64e0be884b0c2e 0x39c14181850311)) (q (w 0x64c11684a6830b 0x16ec29f87930ae2 0x1654137807b0faa 0x1e6c167845f0862) (w 0x5f445186570ffa 0x1ee21085f70be6 0x13a20c4c2d51145 0x1b0417b81ad08c6)))) (q (q (q (w 0x214032419582fa 0xc8c093846b0106 0xb3c22f81950082 0x5f4451865706be) (w 0x226419340658842 0x13fc17d832f0aee 0x39c326876f0ea2 0xd0c03241278686)) (q (w 0x1ec07381890b2a 0x8542d940658842 0x10411680cd0d7a 0xb3c0ca85950326) (w 0x195c1af87fd08be 0x3cc210817d1146 0xff419c8117072e 0x56c304406580ca))) (q (q (w 0xccc1d985a680f7 0xe5c3f688d3010e 0x17dc04d82d50982 0x74c23640f38bba) (w 0x14bc1978431056a 0x9bc028825b0432 0x165404885f70be6 0x13fc03d85a68313)) (q (w 0x45c1cb80510112 0xd0c04881890672 0x177428280f30b2a 0x108403285ed0bee) (w 0xecc04385b280f7 0x21e1cb86190ebe 0x16bc2d487b301dd 0x21c03e83970766))))) (q (q (q (q (w 0x78c19783390666 0x26c260858f11a6 0x24407c407d8842 0x180c2f4864b03c6) (w 0x21e1a180e70c32 0xe740f182310339 0x1adc19540898d32 0x3ce086858e81df)) (q (w 0x226073811f0112 0x177c2ff839d0219 0x3ca043c0870112 0x21c19c8117072e) (w 0x1ec073807d0b2a 0x167a032c4bd00ca 0x24042b7407b830a 0x21e032891680fb))) (q (q (w 0x2402386630d81 0x9bc11e40898456 0x7640d640f38be6 0x3e646e86c503a6) (w 0x164a042c0830109 0x1ee043859100f6 0x1bfc105831108d1 0xeac1d981d30862)) (q (w 0x18a42d382b5094e 0x156c2aa800b0a66 0x4361cb823d017e 0x14f439783110429) (w 0x141408685f30672 0x17b42fb85f90bba 0x2643ab410d872e 0xbec020876f067e)))) (q (q (q (w 0x19ec19582750602 0x26616a809b0ac2 0x20c3af81eb0c35 0xecc1a385a50eae) (w 0x26419783330dfe 0x616073809b072e 0x1042d281d30401 0xce40ee83af11a6)) (q (w 0x616073809b030a 0xcfc19788530a31 0x17fc121809907ca 0x1814073809b072e) (w 0x1f0401b87b08133 0xebc39785890b4a 0x177c30180990672 0x13641cb810d030a))) (q (q (w 0x21c032809b05aa 0x62c26f403780f6 0xa2415a8777110a 0x121c299851d0c52) (w 0x156c2aa817b01c2 0x3cc1f282d91082 0x17dc2ca85f304de 0xc441cb82148133)) (q (w 0x1f4397856f0e32 0x4d40bb407d8672 0x14fc2e240e191ee 0x3840ad85a70e4a) (w 0x26419c807d059e 0x17e42ee85050122 0x21c03285ed0bee 0x186a04cc07b0b2a)))))) (q (q (q (q (q (w 0x3ce30e82270276 0x17a40d082d10c91 0xafc2a9410d81ce 0x1a642f283e5047a) (w 0x2440f5413b81ce 0xa0c086813b0462 0x17fa0bbc0e701e6 0x177c30286030282)) (q (w 0x56c2da414182ee 0x8c4048872501c2 0x187409085eb09f6 0xafc0ad886a81c3) (w 0x13f40f582310222 0xa0c2c786490122 0x15ba070c0e701c2 0xf1c2e282cb059e))) (q (q (w 0x16f40ad82990b52 0x1ad42c1857704d6 0x192427e84ff0a42 0x3842ef86050c06) (w 0x165404381411036 0x19401b809900f6 0x7ac43f850081c3 0x3cc141813b0122)) (q (w 0xe743af40f381ce 0x177c30185ff0122 0x384197833901e6 0xdc2ca809901ce) (w 0x165c03d808700ca 0xb5415c8088806f 0xe5c0b980e480cb 0x1ee04d87fd0f6e)))) (q (q (q (w 0xde08f813f006d 0x21e1cb809b04dd 0xe5c1ce809b0b29 0x4940f382668113) (w 0xac429584fb0a3e 0x38604889068133 0x24402840e58c36 0x221c07085c880a3)) (q (w 0x20c3a940e18b72 0x36c1f786eb00de 0x2a4004406f8506 0x1ea054c1810006) (w 0x9f203dc58f0462 0x3d41fc83dd002a 0xb4c30e806f0b8e 0x228c0be84b3054a))) (q (q (w 0x60400186190012 0x2200ac4210b22 0x8b4037c17d0526 0x3ce21081810006) (w 0x20c07a83f904f9 0x10428181b7106e 0x2401c81ad0af6 0x12cc15282d30862)) (q (w 0xc451865702fa 0x108408f80a90302 0xe742c880f301da 0x5421080a90b2a) (w 0x1b9422280988153 0x8b414184830082 0x1bc218861b035a 0x2a432b817d0966))))) (q (q (q (q (w 0x6040018591002a 0x1e9c3f640158842 0x23a404d82d50766 0x16c40c180228133) (w 0xad404c85950122 0x1144299851d0aae 0x20642bd8579065e 0x120c3eb84a50c62)) (q (w 0x177428284b30bf2 0x5421085f3010e 0x6b2011c59d006e 0x226a026c04d02fe) (w 0x2a601b859d002a 0x104448802b048d 0x244028880b0aaa 0x12cc01b40f383c6))) (q (q (w 0x3b407985ea8223 0x3942f240f3873a 0x165408880a901e6 0x10842ce802300f6) (w 0x47c0a18037002a 0xb3c0208030802b 0xfec105832907ba 0x8e16582ff0666)) (q (w 0x162a00ac0150b25 0x12dc01b4031817e 0x21407c4015802a 0x1bc11680cd04c6) (w 0x1d8c0c0800302fa 0xfc420e87190842 0xce401b81111036 0x12dc0a3835f002a)))) (q (q (q (w 0x13cc03b406f806e 0x56c2bd84ff0b4e 0xa2c25280510122 0x1f5c2418595026a) (w 0x17dc28285f90132 0xe5c19c84210796 0x206c1f887190b1e 0x1bc00a80370222)) (q (w 0x88434282b080a3 0x1d8203bc5a511ca 0xc9c07082cf01b6 0xef41d782ff0b2a) (w 0xe5c19c813500ee 0x1c642c7805103c6 0xdc088881b07e2 0x16d203bc06f002a))) (q (q (w 0x241c28a861d0736 0x56c2d288e50442 0x163c02881e300ee 0x206c1f88719072e) (w 0x44400a80370672 0x164c01b84b700de 0xdc08f807e806f 0x147c05e4015802a)) (q (w 0xb1c15840378a2a 0x1be220829680a3 0x1de248824f0959 0xe5c33a815d0d25) (w 0x11d401985b8810b 0x47c00c812511d6 0x12cc43785ea8133 0xcbc23684310942)))))))))) (q (q (q (q (w 0x13ec3148551082e 0x17a40ed809909fe 0x26620680190d32 0x91c218822d0e0d) (w 0x6bc19784670d5e 0x73439d81a50366 0x1a6404c804103b6 0x165400180190bd2)) (q (w 0x2ac3574099881a 0x139404f817303b6 0x1efc40584ff045a 0x2a604c81e30b2a) (w 0x21141ef84990ef1 0x12cc2e3816f072e 0x91c20b8415069a 0x1bfc2ab80db034a))) (q (q (w 0x146c3a681cd065e 0x5cc04f81db0e76 0xc02681ad0012 0x2a40208091081a) (w 0x1c6204cc5950132 0xb4c1c283f1072e 0x27c0b98795059e 0x1efc27f84e50aee)) (q (w 0x16642ca877b0122 0xb3c05840a98132 0x27c28d8545070a 0x24400181ad02e6) (w 0x165402085990ef6 0x166404280a90132 0x1282042c4b70132 0x5cc218822508e2)))) (q (q (w 0x91c19788dd08da 0x13ec31484e50aa2 0x2443df862f09fe 0x120c3ba4099873a) (w 0x12cc23385f90862 0x15b40d281b3065e 0x26402081ad039a 0x642ee8003073a)) (w 0x9983b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,1794187),(2,1761313),(3,8080651302515938771098),(5,2454411749914675955848129651376153),(6,164712784304817876493516202245294234214422),(7,6161933183980342984842),(8,1373279148574574851845795863720805445308424411847330045974),(9,16979959863),(10,136352328269855),(11,6863008547320701903000),(12,1581239),(15,14429937823),(17,542279700448223051470881423391),(18,1414163272303001611),(19,544758000112580153331349168281),(20,1941675),(21,23596129642475155042909435547246583830),(22,14429659278),(23,118211460071577),(24,5755947154283021475896),(25,12953297049),(27,1022581393780725258655153668122),(28,7626810007714493832351594782195768),(29,9150566931048664883227),(31,1860035030454681622),(33,114362968187053),(34,11437526309087280939033),(36,11409809543),(37,869296994476359837),(38,12483379335),(40,37783211994006760236449824),(41,794657),(42,139100033482918),(43,15033966625),(44,28110587807869520008265734),(45,963873136138510451),(46,1171486),(48,34760011924706101771321366),(50,981902928750502002),(51,12953542816),(52,13872514559911175979096),(54,4340955645010649875449451178524819),(55,136903694876786),(56,1396198901304148006),(57,869298094323687600),(58,66497856869814173953056908),(59,1121523862712033394),(60,1013415479878361121),(61,68312241727899903831056443),(62,68010121025518279477100576),(63,123707944321057),(64,119861197414542),(66,614084456070248277831592443935),(67,1117015865373171770),(68,8120967257),(76,36391531350215845656526378839381901343),(77,1769687),(79,93695994163116321102151711),(80,100615582834826),(81,1396217593001820198),(82,118209312448646),(83,2040023),(86,623989487689375270816709279792),(87,69955653855569445169670854628402978838),(89,963857191877664907),(90,11812577419),(92,9150593986731289845789),(93,16711606453),(95,4612122915974116999197),(96,41875103893066900871162440650368221206),(98,50475051293364720217825302),(99,1384590),(100,604180330333784201347477020825),(103,71331087865690260811218976),(104,1008925627905581208),(105,1396207697464320022),(106,7969808679346279465096),(107,106114952962201),(110,27808651527870649867673622),(111,284755831075917288663650066470),(113,30908242691770971038228546022875070486),(116,299616248522722925113529073690),(118,309521584070535900715809177632),(119,62869381905153601038860314),(120,15839543497),(123,102814874558598),(128,11438026279014730489878),(129,13873000950870357991480),(130,120409073868934),(131,309514329630174497402702463008),(132,1441249191900151840),(133,2497980224020006716282850654372152990708989977),(134,23021416385295564674731657910625192891236420419615),(135,19915034025688833434291163847892609296730515775510),(137,767579045237236939775961128998),(138,995415378779332723),(139,139103322177744),(140,5030592244737567328732507689680954),(141,66498779238556251163148428),(142,11409670183),(147,2332717292293872877562656255631374),(148,87421711753355),(149,29318849468124207614500886),(150,87971601817753),(151,12282151054),(154,1135012671697158205),(156,837770148085891244),(158,3579078226246335963158),(159,105563719737375),(161,123158188507169),(162,26296202859673312393682958),(164,29319808829438023770046493),(165,136903694581928),(173,15100780697),(175,7674755359105487175832),(176,1008912431953453147),(179,67706930164301651112018062),(180,104576695600647841765367834),(182,12282306699),(186,842273747646103718),(188,16711876785),(189,299610809352780439751368302624),(195,9297978754048064987190),(198,16711639209),(199,14832820426),(203,8597025012095827361942),(205,76473745614127876349018264),(212,123709018079374),(213,103916399558813),(214,102265722617994),(216,2880342351894699334834249099640858),(218,11806461178467179749408),(220,16711811245),(221,12618090910408166268950),(222,138554035904688),(223,71636972226331059042861204),(224,299610809168290462872247648270),(234,106114483224718),(238,15101255822),(239,16913014953),(242,101716906524814),(247,12349530226),(249,1544801199621603384),(250,100617327632498),(251,819754100241612915),(253,1859771),(256,19647110820264355939172366),(257,11806479223652350337056),(258,114859759342597481028821024),(259,846816880043695580120248672326),(263,8117508746471296729245),(265,75264192533143952200892568),(267,136904768463029),(275,9298276029016866521177),(276,30908242676918713102727459530913218592),(277,12483747975),(282,11806208973589042167833),(283,70426459684953573556682784),(286,12987070831177367224352),(288,136901480063090),(290,37781108803955435071840278),(291,12987052816778589241376),(292,136901614297260),(294,136902151184556),(298,460559638259887306202719641638),(299,136903694557337),(304,1116994424628682904),(309,114860719424487787185266717),(322,87421711728779),(327,106115557187752),(339,9298280515022630633652),(340,284745856257174233466464870422),(342,9298010295746184970396),(343,792357794553666578273781809182),(345,11812462727),(347,9150598470542459920441),(349,299607786041985620508739362830),(356,119860056342670),(363,14429708423),(365,15168364679),(374,16913080462),(380,14497161352),(382,1558295504352436235),(397,15100936352),(410,13557612703),(411,16711958694),(413,139104932864205),(414,139103321710745),(431,1499200),(432,11611226254),(442,1135044010127720563),(443,1392775),(458,119860056285322),(463,871585958027008451779867836448),(465,846825948315481241548315213846),(468,136903762043084),(472,16711958729),(473,119311441690777),(480,136903761952921),(481,1117015867454570701),(489,309520072913274905323253260317),(504,123709890977992),(505,37222846517228019213326998165016215700),(510,16980385952),(511,986375739837407374),(516,1135030266232520860),(517,96768433021074),(528,1859699),(539,16913137865),(540,1851561),(542,16711958697),(562,62870636436891144507064376),(569,5050894460773731803735194545209366),(570,963870386419859479),(574,711652309847171095),(575,1099002567986659442),(581,15385102504420222361626),(583,136905641074802),(584,136905640812658),(587,1135043461982617715),(588,1135043461982355571),(597,11409866898),(603,1794162),(606,138553096355955),(607,8264889031081178890382),(608,15168364721),(612,106115490029721),(617,16980582593),(621,16711811241),(622,472917546782564396),(625,614086269458946160840778915898),(627,3514655),(632,3514649),(635,136904365703311),(637,3383583),(640,9150593972441799458873),(641,3547423),(642,9150449853955188408377),(646,34760011924706101771681818),(648,1392809),(650,3383607),(654,3547447),(655,3383611),(656,3416379),(659,14020088512500852293692),(665,3547457),(668,123158188458017),(671,3383639),(674,3514711),(676,3383643),(678,1562782060006227994),(683,3514721),(689,3383667),(690,3416435),(693,15570616455),(694,114361021816974),(695,119860727742662),(703,138554036060364),(705,3416445),(706,15571099824),(707,138554035798188),(717,67706930168806899872587809),(722,1116998272919207993),(725,9298280537014675341427),(738,12618117929805699014681),(768,864793938631483456),(783,11806479192865622130720),(788,3449209),(789,7047012391),(791,26599578134303431016497166),(796,1589849285690908694),(811,15571108023),(813,1851527),(814,15101264032),(815,106115557032093),(816,10738720922),(817,119860056383630),(818,138555176648875),(820,75260244393928839265746976),(821,309521584070549411513952895005),(822,707150362641645626),(823,29319845736440270149648410),(832,120407194820742),(833,36574286084320138514333728),(834,2629943),(835,19647073926779507122053142),(836,2810167),(842,139101174341792),(843,12282380438),(844,9150593984536427307062),(846,87971601793163),(848,11812552863),(850,102815814008966),(854,10671571094),(855,12953551032),(858,3416411),(863,15570878647),(864,12282314894),(866,13960142987),(867,1134992872366907451),(870,19647110820264355939139598),(872,12550799499),(873,14564270256),(874,1135030266030686301),(876,13959946375),(878,986406525961584774),(879,37783211921949166198521888),(881,118208171532426),(887,9298275992726473170974),(889,13651153631026661179442),(890,4464580488031405129753),(891,15571108009),(892,1116976274834137143),(894,851280397144834163),(895,1736913),(897,770066411365351035276938838048),(898,11806461178466844147744),(901,9150449851754554531870),(903,136903694917746),(904,12684992654),(906,11585073225236054728730),(907,123158188490785),(909,9150548933144977547322),(910,14430060686),(913,13960298655),(917,136904298930380),(919,15101149382),(922,1292586425544015904),(925,13960085646),(927,16926990841650492131688462),(928,13960265887),(931,16711811248),(934,3914940843157395123115444261830678),(938,124259243647127),(939,14430126230),(941,1135043461110046872),(943,29319698112917294823981078),(944,26599578080272879938953242),(945,15168102569),(948,15101149319),(949,10551929453568162258970),(952,16712106168),(953,16712106200),(955,11437373169657520209951),(957,1581110),(958,98416425255046),(959,1585381974309797920),(962,972895727683526770),(963,968374537145335946),(964,138555177017552),(973,15168250022),(982,842273747646120104),(983,75260244393928839265738784),(986,15101149326),(987,15571108055),(988,8043618185727237677083),(992,138554036060363),(994,138555176943820),(995,14429708438),(997,114362162716832),(998,11437499272096421175334),(999,16711688376),(1000,14429675667),(1004,34760011924705551143452694),(1005,9150593986729276547159),(1007,127558181658824),(1009,16711958726),(1014,68311614263863674535338006),(1017,102265722724494),(1018,138555177058475),(1022,15168364710),(1025,963870386017198219),(1032,10671505551),(1033,56826413423925238221193367),(1040,869291496649851040),(1043,138555176648873),(1047,15168045191),(1048,15570788518),(1050,9150296712869919252510),(1052,1474737),(1053,16712040624),(1054,123709823844564),(1055,9335174027362191507637),(1056,36574286124867380379582496),(1058,1117015863091470423),(1059,1117015867252736089),(1060,11812429963),(1061,12349530290),(1062,11812520075),(1066,130304611582118),(1068,124258841051279),(1072,720663362090942603),(1075,138554036060301),(1079,9150404784419448447030),(1081,11437499272096421175318),(1088,12953493683),(1089,102266393952422),(1095,136345952133207),(1096,12987052816778924843040),(1099,136343804387383),(1101,100063678832697),(1102,136351656190009),(1105,15168225463),(1106,11843201539279130247199),(1114,16912875689),(1115,68311614263863674467983382),(1116,9150566947541339070491),(1119,8707655924846616084632),(1121,1532018),(1125,8117553796213345149082),(1127,1067472972414542022),(1128,981899081600778416),(1129,119861197537456),(1130,15100895371),(1131,86446239585456102966550550),(1132,87971601817739),(1133,9150287690829337698363),(1134,114361692979366),(1142,16711950509),(1144,15827824379233628250182),(1146,12765664863547799822362),(1147,981886983817388059),(1148,792349332072929274772731658272),(1149,86446239720617418101612566),(1154,284752808613717738307371589657),(1155,309519768837001462063827255318),(1156,136902889373849),(1158,12618009843414642122777),(1159,10738720915),(1163,2072690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x574218817304a9 0xce418d858511ba 0x17740ed80990be6 0x17dc25b85950032) (w 0xc36e4085810a 0x15b43bf85988133 0x155c092804103ba 0x2a604d839709ce)) (q (w 0x78c2fb80690bf1 0x2a42bc851b044a 0xb6c25980990106 0x1edc26081730862) (w 0x163c1cb84210ffa 0x12dc00c80850136 0x23ec36a873480d3 0xb3c45b4085881a))) (q (q (w 0x22e407385ad001a 0xa8c013400d8122 0x56437f83330d2a 0xf942dc80ef0bd6) (w 0x19bc0a4804107be 0x38c1a1812708ea 0x177434c85e30f72 0x1654206811f0032)) (q (w 0x16b41198010804f 0x23dc073839d0066 0x640ed874d1172 0x1a40138091081a) (w 0x76c39d40118b2a 0x1042a88417065e 0xd0c0dd862f0a7e 0x24400885f1010e)))) (q (q (q (w 0x10340348595004e 0x147405182bc8023 0x105c0b8855b053a 0x5cc19784bd0026) (w 0x13043fe819111a6 0x163c1cb84210f6e 0xf22013c0190136 0x1d5c1b386ff005e)) (q (w 0x9a017c09b0da6 0x442c7806903c6 0x8cc00540278032 0x4f42dd80330b4e) (w 0x17c40ed802f0106 0xe5c2c780270bee 0x1a400c80110136 0x2344193400b881a))) (q (q (w 0x1d843af82cf065e 0x98444140118122 0x3432f8423057a 0x214019875b0022) (w 0x22d404880690032 0x36005891703b6 0x89c086803311b5 0x343ed839d108a)) (q (w 0x1a400c877b122e 0x362ca800b081a 0xcc2d3810f0215 0x177404381190122) (w 0x165400685f70be2 0x1034034811f0032 0x18e4040400b8016 0x20c469832f082e))))) (q (q (q (q (w 0x26c1cb81db005e 0x2e20680690016 0x11ac21288cf0e5d 0x166419c858511ba) (w 0x2e005806903b6 0x163c02081730289 0x20ec332836110aa 0x1f3c0ed822d049a)) (q (w 0x134c00c80a70b2a 0x3602b800b8016 0x1072008c0530b31 0x12cc19c843707e2) (w 0x39c0304027826e 0x10741cb83df0b2e 0x24409b83390cba 0x642c780050b2a))) (q (q (w 0x1644006800b004e 0xab419c87ca804f 0x76c02582c30582 0x9c0058137122e) (w 0x7cc2e2400b801a 0x17dc2d3871b0466 0x8cc253400d8b2a 0x2e005858c804f)) (q (w 0x13c487800f0fe5 0x31c410400f8cc2 0xce02781db03aa 0x3c34e81db1091) (w 0x76c159404b8016 0x136026800880af 0x9e2d380270bed 0x1a82030c04f097d)))) (q (q (q (w 0x13c39d406983b6 0x76c00b408183b6 0x12c00c800b02a6 0x78c03840178026) (w 0xf6c25b80270d5a 0xcd4331851d0c52 0x10c4212855b0aaa 0x5cc423875b082e)) (q (w 0x1840528665065e 0x5c02780690102 0x76c025814f02a6 0x442cc800b00ae) (w 0x112008c0190b1e 0x2200bc5c50c56 0x55c01940278092 0x1632005c0110016))) (q (q (w 0x164a008c00b002a 0x53409640338016 0x20c06c86ac8093 0xde43980370097) (w 0x91a02bc0950b35 0x3a2030c39d019e 0x172436382a90096 0xe5c0d8404b8462)) (q (w 0x3f43c286c70daa 0x1ab400480d901d6 0x1a602786e305ae 0x1c619c804f0351) (w 0xcb2040c00b0285 0xf3c02082cf05f6 0x14fc2a48125070e 0x2162ad85510a06)))))) (q (q (q (q (q (w 0x256117808b120d 0x26615886850eed 0x168a051c0910489 0x200c14240a982b6) (w 0x14e02985fe8157 0x52a058c6890445 0x1eba05ec3c104ae 0x12405540cf87ca)) (q (w 0x204402b853881b7 0x1a043564057826e 0x38e11485f081c3 0x4c404180d30fe5) (w 0x4dc00580570266 0x54446c800e81a7 0x13c3f986ac81cb 0xc1ff804c81cf))) (q (q (w 0x1d543e3404d809e 0x7340e9868681d3 0x3ae0d681a502e6 0xb74077c27f09b9) (w 0x105c13382b5094e 0x14842958571040e 0x145422685450aae 0x37c0fe851b0a2e)) (q (w 0x10e40b981710226 0x1c2c0f1801300aa 0x108403d85950112 0x86c2c885d90066) (w 0x2c00a84b30ba6 0xcbc22a856e80ab 0x81c20b8061059e 0x14ac298853f0aae)))) (q (q (q (w 0x12cc02a81d3056a 0x1ec04485950286 0x86c2ea870b0bb2 0x1084019800b002a) (w 0x145401b40558b22 0xde027823103c6 0xcbc06d824711f1 0x74c350873b034a)) (q (w 0x16542958551056a 0x2c03d804f006e 0x8c421080130436 0x18602a85910066) (w 0xec140854d11e9 0x1342e380b90c26 0x36c2e3403b8092 0x16cc04582a901d6))) (q (q (w 0x3a42ca803b0b4a 0x86c0058061009e 0x78c21080330026 0x1c5a030c0550b22) (w 0x6c00480b70252 0x4cc09880630fe6 0x18409b800500ae 0x1610d800b00aa)) (q (w 0x1cec00dc52b0211 0x8c419c804f006e 0xcc2c880050022 0xb3c1cb890480ab) (w 0x1d0408b85b30b2a 0xce419e80e9056e 0x108410d805507fa 0x15600880050b22))))) (q (q (q (q (w 0x4402a813700e1 0x1dc2002c917000a 0x5cc24a87cd045a 0x108421e842b02e2) (w 0x243202ac4350026 0x17cc2d3808b0162 0x146c47885ac80c3 0x16540308055120a)) (q (w 0x1f7c41f84550752 0xbac116824f0966 0x12543b98771072e 0x1bdc0b982cf02e2) (w 0x4c210842b0852 0x15648b8005086a 0xcec39580bd0335 0x86c0058055086a))) (q (q (w 0x1632002c0050026 0x142cf4013827e 0x1ee44b80d280ab 0x22442da808b0055) (w 0x16540248551048e 0x12c0278231006e 0x186c30e85db01d2 0x40c215402b8842)) (q (w 0x18a43e681730b3a 0x187c295852f0a2a 0x3a438540378842 0x2c00a821b006e) (w 0xe8402c40378842 0x3b437980510616 0x942ce84830a4e 0x147c2b185830e2a)))) (q (q (q (w 0x241c295852d0126 0x9614181e30c3e 0x1c2c118803b0df1 0xac01b8595004a) (w 0x2c00a80050436 0xae2c881e30066 0x4c428b80d90915 0xa0c0a1807b00ae)) (q (w 0x4dc2c8805300aa 0x38a015c00b0056 0xb5c05281d3096e 0x12400285f90436) (w 0x14ac10184dc8077 0x1bd4343851505be 0x5cc0d3804500c2 0x36c04581ad01d6))) (q (q (w 0x1242d3803b0b2a 0x21c02780bf0b76 0x17dc28285f30b9a 0x54002821b0bf2) (w 0xee019802b0016 0x74c2da80c503a1 0x1c7401680350106 0x1a43e382d7014a)) (q (w 0x1b5201ac04f0c36 0x12409a817b096e 0x146002861b0016 0x6d411a82e501dd) (w 0x155c29580c3048e 0x1a1c28d851509e2 0x22c11880450dea 0x39c40181ac808b))))))) (q (q (q (q (q (q (w 0x16d4022817300a7 0x13c01a859500a2 0x186c30e85db0112 0x2c00a80050436) (w 0xd601d80330056 0x22408384b70ba5 0x86c38585d90baa 0xd4015800b002a)) (q (w 0x402022c0330076 0x169419784630e06 0x20c3a0839703a6 0x26c16b80a5005a) (w 0x86c02787c705aa 0x22744478030805b 0x16b2018c21b0092 0xe14486808301c2))) (q (q (w 0xcbc3a086d9059e 0x14c429f8557082e 0x211c30f81070a56 0xb42ca80310b4a) (w 0x2c019803b006a 0x1842018c0450436 0x1242e1826b096e 0x16bc00b84a68093)) (q (w 0x160c3148049108e 0x145428f853f0a92 0x187c295852d0a5e 0x165401885010c32) (w 0xec01a8045005a 0x86c005802b0066 0x244308716802f 0x4cc3f9806302fe)))) (q (q (q (w 0x4dc0a180570262 0x1a0a00bc00b002e 0x120c038813509c6 0x14142e680e901ca) (w 0x86c2f685f90bee 0x5c0058015000a 0x394025402b8842 0x14302861d0bb6)) (q (w 0xac00b800b002a 0x9415b8070805b 0x163401980370b2a 0x5410d802b005a) (w 0x32012c0170016 0xb3c0aa87c10862 0xcac03881dd0f6a 0x142e6804f0672))) (q (q (w 0x3600b800b002a 0x16542db85c50151 0x160c16782d504d6 0x1f428f853f0a92) (w 0x12dc295852d0ba6 0x17642e785db0c3e 0x54002821b0e16 0x3401280170016)) (q (w 0x1f042128052801b 0x7743da832b02aa 0x86c027833900e2 0x34012c017000a) (w 0x9403c85ce801b 0x3400b800b002a 0x5e0bf856a801b 0x15fc012c34d1195))))) (q (q (q (q (w 0x19b400480230f8a 0x29c2ca83cb0006 0xec41ba84350852 0x8e00680050842) (w 0xd0c3ec844b08e5 0x3042f8839707ca 0x17cc2e680910046 0x29c2ca80050bf2)) (q (w 0x10a4167833702e6 0x8e00684350842 0x20ec2c381bd037d 0x1dcc0bc85ab06f2) (w 0x1dac1c280d9072e 0x27c28d84e70a8a 0xb3c19b81730122 0xae21a84210852))) (q (q (w 0xca2012c0250dfd 0x10d43a387c1038e 0x2407a8024805b 0x176c06785d30006) (w 0x1654011802b0baa 0x10a40198017014e 0xb41d88375086a 0x140068421066e)) (q (w 0x16ec1f786688047 0x4d400685f90be6 0x4aa012c00b000a 0x186c2ed85c90122) (w 0x168411689088057 0x1eba018c0a30132 0xc42ea85b707de 0x940f1802b012a)))) (q (q (q (w 0xb41998023026a 0x140058421066e 0xcc00680a70b2a 0xe7c1dc870e8047) (w 0x342015c32f0dfe 0x136c2bf817100ee 0xc621a81b900de 0xa9c12c816b07e5)) (q (w 0x34002821b041e 0x175201ac00b02ca 0x155c25b802b11ae 0xac4295853109f6) (w 0x8b401a8135004a 0xee41b9877108fa 0x1bfc387848f06de 0xcc01180310666))) (q (q (w 0x1400580a70b2a 0xc840034023801a 0x1a040168213078a 0x12f419b8429009a) (w 0x29c10d800b0842 0xbb40638435002e 0x1e002800d009e 0x13c1ca84270359)) (q (w 0x2ac4018166802f 0x964104847f002e 0x123c1dc83670ee2 0x12dc01886ff0e1e) (w 0x29c02780c7000e 0x34002821b0016 0x50a00bc023000f 0x1e00b800b000e)))))) (q (q (q (q (q (w 0x8b42998761055d 0x1d43b8854701b2 0x242488217070a 0x1c8c023817108fa) (w 0x23b400584db02be 0x74c43380a70b2a 0xefc1cb8769026e 0x1e2420e87b50832)) (q (w 0x1f0439782cf0b0a 0xb419b8421086a 0x3400280070672 0x4e2003c58f000b) (w 0x1fcc330400d816a 0x6b400182c8802f 0x5e02780168007 0x5b40b881d70019))) (q (q (w 0x2c00a805c801b 0x8e003817d035a 0x8c42684630d89 0x1c0be84210cae) (w 0x8c21083368047 0x1f2011c00702fa 0x8f41c285d5059e 0x1a5c04180a1106a)) (q (w 0x8b41af800903ea 0x176c2e985d903de 0x8fc0594025922e 0x94023800d025e) (w 0x14ac298853f0aae 0xd7c2e685db0c3e 0x165411581ef045a 0x5448b84b700ca)))) (q (q (q (w 0x5600380230016 0x211c15a803f0a55 0x20c04e81d3059e 0x73c00181ad11aa) (w 0x5402781d101ce 0xd7c25b80650b2a 0x8c0f7822d02fa 0xc8c0dc4003800e)) (q (w 0x2ec12486bf03ca 0x8c0f78003086a 0x42001c00702fa 0x163c09b817d002e) (w 0x202003c0050006 0x904006800f00fe 0x4dc2c78023000e 0xe002800b0006))) (q (q (w 0xa002c7c10651 0x12ec001400784ca 0x3625a80028017 0xa007c1f10005) (w 0x9cc001401181fe 0x5e13b8002802b 0xa011c0fb0005 0x230c001402584f2)) (q (w 0xc613880028057 0xa019c19f0005 0x1b4400140358346 0xee3008002806f) (w 0xa01fc28f0005 0x20c400140459026 0x1263d68002808f 0xa025c1fb0005))))) (q (q (q (q (w 0x3dc001404d820a 0x14e0d5800280a3 0xa02ac18d0005 0x584001405782ea) (w 0x1760cb800280b3 0xa000c0070001 0x7c00140078d4a 0x16e02d8002803f)) (q (w 0x1aba001c0670005 0x76c413824d007e 0x4225847880c3 0x23c10282fd079e) (w 0x15242b18583011a 0x15442a980850a66 0x7da000c3430ab6 0x182031c6fd00e6))) (q (q (w 0x454036406189a6 0xc1401e811b031e 0xcc45f83330dfe 0x1c014800b006a) (w 0x844014846b105e 0xfc15e84c91102 0x77c00181db02e2 0xf62108033001a)) (q (w 0x198a032c8a50561 0x19e16a87fd0392 0x1a60e784250cc5 0x11ac03481c910b1) (w 0x2b2034c0330b0e 0x35423a406d8fb6 0x1b5403687d90106 0x1b62ca83c302c6)))) (q (q (q (w 0x20f41e380cd0191 0x125c03a806d0352 0xc1418982cb061e 0xb3c231832905f6) (w 0x7140e18663008e 0x19c010806903a6 0x2c014803101e2 0x5c401e8035001a)) (q (w 0x196c00380330872 0x196c003800f0842 0x1084019843902e2 0x4dc0018012800f) (w 0x20c2d287ec8043 0xce4199802f0766 0x234c1cb858f007e 0x167416a809b0982))) (q (q (w 0x372018c4210a22 0x16f42fe803b07d2 0x47201ec00b0c0a 0x8c415d80650082) (w 0xf4a032c091007a 0x17ac2f185b910de 0x19600580650bbe 0x1bbc2db83e90dbd)) (q (w 0x173c38585d30bb6 0x19c032859c80cf 0xfc018859500a6 0x34012800b04f6) (w 0xb32018c0070a22 0xdec17c86ff0086 0x57406b80cd0812 0x5c424c825f0196)))))))) (q (q (q (q (q (w 0xaf4005806b00be 0x76c031803f1102 0x1c288800d0006 0xce43be802e8007) (w 0xb6c26088d3006e 0xbe018800b0842 0x17fc01d80910381 0x8c40a2403f8bbe)) (q (w 0x8f41f280008087 0x178c000c6990bca 0x165401f80430bd6 0x163c2d28144807f) (w 0x1040b9803f02b6 0x5c441c83610396 0xfe2ce85950a22 0x1c14302803b0de5))) (q (q (w 0x145c28a85650a56 0x165201dc091044a 0xec2c740018002 0x12ac01b817303a6) (w 0x78401f800f0012 0x16342ce83770b2a 0x177c048803c801f 0x145400d81cc806f)) (q (w 0x8c439f82210082 0x19401b81870122 0x16dc14580668037 0x6c01dc5cf0bb6) (w 0x16540f0859d001e 0xc4001800b005e 0xac0108007001a 0x1e35a81688007)))) (q (q (q (w 0x1f6a007c0170005 0x13fc05786b511ea 0x5e3b5809109fa 0x17ac2f180010bbd) (w 0x62ca86d5002e 0x16e200bc3770099 0x13f42f585e3000e 0x1192003c123028a)) (q (w 0x16dc02c83e90672 0x1c2e985db0dde 0xda017c6af045a 0x16542ce80071136) (w 0x54017803b000f 0x5cc02087d10b2a 0x72c0e6840b00a2 0x3400b837701b2))) (q (q (w 0x56001800f0b3a 0x1754377870b1081 0x62ca80010daa 0x74419584250009) (w 0x80410e858e800b 0x167400d8037000e 0x19ac2e740078b2a 0x1c2e985db0b6e)) (q (w 0x419c80050082 0x74c0ed84c100a2 0x167400b800d002a 0x3c00180d906ee) (w 0x601580210842 0xf1c41e80390c19 0x18a4165830f0746 0x14ac29783050a7e))))) (q (q (q (q (w 0x71423182b50652 0xa4009806903a6 0x20c04b822d0016 0x74004884b0f0e) (w 0x124218805d059e 0x1d8c21588a30f36 0x6401980350842 0x4006817d06be)) (q (w 0x10ac37782368007 0x20c116804b0d9a 0x74c34b884b0026 0x72c02b80410b3a) (w 0xd7c00c80030d82 0xac000800d02fa 0x75c27b83608003 0x10843fa805502e2))) (q (q (w 0x1dc2001c00d0056 0x1432002c20d0412 0xce42ca80ad0daa 0x36402880a7005a) (w 0x5e41cb8005004a 0x85c2c3806103a6 0xb3c0bf800302de 0x2c3f180470fea)) (q (w 0x3401584350842 0x1c4402240018002 0x9a001c04f0d5a 0x401180110066) (w 0xcc0b78002800b 0x16c002801f00b6 0xe0158001003e 0x16c019804f0d81)))) (w 0xac0018001003e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h117 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u56 := (R u63 (R u55 (R u53 Z2808 53) 55) 63)
  have u51 := (R u63 (R u55 (R u53 Z2817 53) 55) 63)
  have u39 := (R u63 (R u55 (R u53 Z2820 53) 55) 63)
  have u23 := (R u63 (R u55 (R u53 Z2821 53) 55) 63)
  have u87 := (R (R (R Z3900 u8 8) u23 23) u72 72)
  have u103 := (R (R (R Z3906 u8 8) u39 39) u72 72)
  have u115 := (R (R (R Z3912 u8 8) u51 51) u72 72)
  have u120 := (R (R (R Z3914 u8 8) u56 56) u72 72)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1299 18),Z2369,Z4076⟩,⟨(R Z510 u66 66),Z1503,Z2965,(R Z510 u66 66)⟩,⟨Z659,(R u103 Z1882 103),Z3465,Z659⟩,⟨(R u115 Z963 115),(R Z2192 u47 47),Z3873,(R u115 Z963 115)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z1364 u31 31) u59 59),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z190 u66 66) u72 72)⟩,⟨Z546,Z1541,(R (R Z3092 u59 59) u64 64),Z546⟩,⟨(R (R Z747 u31 31) u47 47),(R u103 Z1985 103),Z3591,(R (R Z747 u31 31) u47 47)⟩,⟨(R u87 Z1052 87),Z2231,Z3918,(R u87 Z1052 87)⟩⟩,⟨⟨Z300,Z1424,(R u120 Z2691 120),Z300⟩,⟨Z588,(R (R Z1656 u95 95) u128 128),Z3196,Z588⟩,⟨Z784,Z2065,Z3718,Z784⟩,⟨Z1126,Z2269,Z3951,Z1126⟩⟩,⟨⟨(R u65 Z441 65),Z1445,(R u120 Z2901 120),(R u65 Z441 65)⟩,⟨Z631,(R u34 Z1810 34),Z3325,Z631⟩,⟨(R Z825 u72 72),(R u34 Z2132 34),Z3823,(R Z825 u72 72)⟩,⟨Z1235,Z2330,Z4039,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1316 82),Z2378,Z4115⟩,⟨Z519,Z1515,(R Z2990 u50 50),Z519⟩,⟨Z669,(R u34 Z1918 34),Z3491,Z669⟩,⟨(R u18 Z982 18),Z2200,(R (R Z3895 u8 8) u72 72),(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1392 u95 95) u123 123),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u65 Z226 65)⟩,⟨Z554,Z1549,Z3111,Z554⟩,⟨Z755,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3601,Z755⟩,⟨(R u18 Z1087 18),Z2252,Z3925,(R u18 Z1087 18)⟩⟩,⟨⟨(R u87 Z343 87),Z1429,(R u53 Z2710 53),(R u87 Z343 87)⟩,⟨Z604,(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z604⟩,⟨Z793,Z2094,Z3733,Z793⟩,⟨(R u87 Z1167 87),Z2275,Z3960,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u120 (R Z2908 u119 119) 120),(R u65 Z450 65)⟩,⟨Z643,(R u98 Z1826 98),Z3339,Z643⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2148 98),Z3841,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1260 u17 17),Z2339,Z4048,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),(R (R Z2456 u47 47) u64 64),Z4124⟩,⟨Z531,Z1528,Z2995,Z531⟩,⟨Z695,(R u98 Z1937 98),Z3559,Z695⟩,⟨(R u82 Z1000 82),(R (R Z2219 u111 111) u123 123),(R (R Z3902 u8 8) u72 72),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1401,Z2647,(R u65 Z237 65)⟩,⟨Z558,(R (R Z1629 u31 31) u64 64),(R u127 (R u125 Z3151 125) 127),Z558⟩,⟨(R (R Z774 u95 95) u111 111),(R u103 Z2039 103),Z3618,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),Z2257,Z3937,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1437,(R u53 Z2719 53),(R u1 Z411 1)⟩,⟨Z614,(R u103 Z1777 103),(R u125 Z3212 125),Z614⟩,⟨Z807,Z2106,Z3758,Z807⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3970,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R Z484 u2 2),(R u125 Z1482 125),Z2922,(R Z484 u2 2)⟩,⟨Z648,(R u98 Z1837 98),Z3437,Z648⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),Z3858,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1267,Z2356,Z4055,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1337,(R (R Z2482 u111 111) u128 128),Z4139⟩,⟨Z542,Z1534,(R Z3013 u114 114),Z542⟩,⟨Z721,(R u98 Z1944 98),Z3575,Z721⟩,⟨(R u82 Z1012 82),Z2224,(R (R Z3909 u8 8) u72 72),(R u82 Z1012 82)⟩⟩,⟨⟨Z293,Z1413,(R u120 (R u115 Z2680 115) 120),Z293⟩,⟨Z563,Z1644,(R u127 (R u125 Z3163 125) 127),Z563⟩,⟨Z778,(R u120 (R u103 Z2045 103) 120),Z3637,Z778⟩,⟨(R u82 Z1115 82),Z2265,Z3944,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1441,(R u120 Z2795 120),(R u1 Z424 1)⟩,⟨Z618,(R u115 (R u103 Z1791 103) 115),Z3318,Z618⟩,⟨Z815,(R Z2115 u97 97),Z3763,Z815⟩,⟨(R u120 (R u87 Z1215 87) 120),Z2320,Z3979,(R u120 (R u87 Z1215 87) 120)⟩⟩,⟨⟨Z498,(R Z1494 u95 95),(R (R Z2938 u59 59) u61 61),Z498⟩,⟨Z653,Z1850,Z3458,Z653⟩,⟨(R u115 Z952 115),(R u98 Z2163 98),Z3863,(R u115 Z952 115)⟩,⟨(R Z1286 u81 81),Z2362,Z4064,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1302 18),Z2370,Z4077⟩,⟨Z512,Z1504,Z2966,Z512⟩,⟨Z660,(R u103 Z1893 103),Z3467,Z660⟩,⟨(R u18 Z971 18),(R (R Z2193 u47 47) u59 59),Z3874,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u31 31) u59 59),(R u115 Z2624 115),(R u1 Z205 1)⟩,⟨Z547,Z1542,(R (R Z3093 u59 59) u64 64),Z547⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1991 103),Z3593,(R (R Z748 u31 31) u47 47)⟩,⟨(R u87 Z1063 87),Z2233,Z3919,(R u87 Z1063 87)⟩⟩,⟨⟨(R u87 Z340 87),Z1425,(R u55 (R u53 Z2703 53) 55),(R u87 Z340 87)⟩,⟨Z590,(R (R Z1657 u95 95) u128 128),(R (R Z3198 u61 61) u64 64),Z590⟩,⟨Z787,Z2076,Z3719,Z787⟩,⟨(R u87 Z1156 87),Z2270,Z3952,(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z443 65),Z1446,(R u120 Z2904 120),(R u65 Z443 65)⟩,⟨Z632,(R u34 Z1811 34),Z3328,Z632⟩,⟨(R Z827 u72 72),(R u34 Z2135 34),Z3833,(R Z827 u72 72)⟩,⟨Z1248,Z2331,Z4040,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1319 82),Z2379,Z4121⟩,⟨Z522,Z1516,(R Z2991 u50 50),Z522⟩,⟨Z671,(R u34 Z1922 34),Z3493,Z671⟩,⟨(R u18 Z983 18),Z2205,(R (R Z3896 u8 8) u72 72),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u65 Z231 65)⟩,⟨Z555,Z1550,(R (R Z3118 u123 123) u128 128),Z555⟩,⟨Z761,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3614,Z761⟩,⟨(R u18 Z1088 18),Z2253,Z3929,(R u18 Z1088 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1432,(R u55 (R u53 Z2712 53) 55),(R u103 Z344 103)⟩,⟨Z608,(R u98 Z1739 98),(R u125 Z3208 125),Z608⟩,⟨Z796,Z2096,Z3735,Z796⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2276,Z3964,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u65 Z452 65)⟩,⟨Z645,(R u98 Z1827 98),Z3412,Z645⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3848,(R u82 Z906 82)⟩,⟨Z1262,Z2341,Z4049,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),(R (R Z2458 u47 47) u64 64),Z4131⟩,⟨Z532,Z1529,Z3003,Z532⟩,⟨Z718,(R u98 Z1938 98),Z3560,Z718⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),(R (R Z3903 u8 8) u72 72),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,(R (R (R Z2670 u50 50) u51 51) u56 56),(R u65 Z238 65)⟩,⟨Z560,(R (R Z1630 u31 31) u64 64),(R u127 (R u125 Z3153 125) 127),Z560⟩,⟨(R (R Z775 u95 95) u111 111),(R u120 (R u103 Z2040 103) 120),Z3619,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2258,Z3938,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1438,Z2753,(R u1 Z414 1)⟩,⟨Z615,(R u115 (R u103 Z1778 103) 115),Z3221,Z615⟩,⟨Z809,(R Z2111 u97 97),Z3759,Z809⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3971,Z1182⟩⟩,⟨⟨Z488,(R u125 Z1483 125),(R (R Z2933 u59 59) u61 61),Z488⟩,⟨Z650,(R u98 Z1838 98),Z3439,Z650⟩,⟨Z917,(R u98 Z2158 98),Z3859,Z917⟩,⟨Z1273,Z2357,Z4056,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,(R (R Z2484 u111 111) u128 128),Z4140⟩,⟨Z543,Z1538,(R Z3015 u114 114),Z543⟩,⟨Z722,(R u98 Z1948 98),Z3578,Z722⟩,⟨Z1023,Z2228,(R (R Z3915 u8 8) u72 72),Z1023⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1414,(R u115 Z2681 115),(R (R Z295 u66 66) u72 72)⟩,⟨Z564,Z1646,(R u127 (R u125 Z3166 125) 127),Z564⟩,⟨Z780,(R u120 Z2051 120),Z3639,Z780⟩,⟨(R u82 Z1119 82),Z2266,Z3945,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1442,(R (R Z2804 u114 114) u117 117),(R u65 Z434 65)⟩,⟨Z621,(R u115 Z1792 115),Z3321,Z621⟩,⟨Z816,(R Z2116 u97 97),Z3764,Z816⟩,⟨(R u120 (R u87 Z1217 87) 120),(R u125 Z2322 125),Z3980,(R u120 (R u87 Z1217 87) 120)⟩⟩,⟨⟨Z501,Z1500,(R u125 Z2955 125),Z501⟩,⟨Z656,Z1852,Z3460,Z656⟩,⟨(R u87 Z960 87),Z2166,Z3864,(R u87 Z960 87)⟩,⟨(R Z1287 u81 81),Z2364,Z4068,(R Z1287 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),Z2374,Z4078⟩,⟨Z513,Z1510,Z2968,Z513⟩,⟨Z663,(R (R Z1903 u97 97) u117 117),Z3488,Z663⟩,⟨(R u18 Z972 18),(R (R Z2195 u47 47) u59 59),Z3875,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),(R u115 Z2630 115),(R u1 Z211 1)⟩,⟨Z550,Z1546,(R (R Z3094 u59 59) u64 64),Z550⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1997 103),Z3595,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2242,Z3923,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u103 Z341 103),Z1426,(R u55 (R u53 Z2704 53) 55),(R u103 Z341 103)⟩,⟨Z597,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3199 u61 61) u64 64),Z597⟩,⟨Z789,Z2091,Z3722,Z789⟩,⟨(R u87 Z1158 87),Z2271,Z3958,(R u87 Z1158 87)⟩⟩,⟨⟨(R u65 Z446 65),Z1447,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z446 65)⟩,⟨Z633,(R u34 Z1812 34),Z3333,Z633⟩,⟨(R Z828 u72 72),(R u34 Z2137 34),Z3835,(R Z828 u72 72)⟩,⟨Z1251,Z2332,Z4041,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1323 82),Z2435,Z4122⟩,⟨Z525,Z1526,Z2992,Z525⟩,⟨Z678,(R u98 Z1932 98),Z3496,Z678⟩,⟨(R u82 Z997 82),Z2211,(R (R Z3897 u8 8) u72 72),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R (R (R u115 Z2645 115) u119 119) u123 123),(R u65 Z232 65)⟩,⟨Z556,Z1551,(R (R Z3119 u123 123) u128 128),Z556⟩,⟨(R Z771 u95 95),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3615,(R Z771 u95 95)⟩,⟨(R u82 Z1103 82),Z2254,Z3930,(R u82 Z1103 82)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1433,(R u55 (R u53 Z2713 53) 55),(R u103 (R u87 Z345 87) 103)⟩,⟨Z610,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z3209 125),Z610⟩,⟨Z804,Z2097,Z3741,Z804⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2285,Z3965,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨Z455,(R (R Z1473 u31 31) u61 61),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z455⟩,⟨Z646,(R u98 Z1828 98),Z3417,Z646⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),Z3849,(R u82 Z907 82)⟩,⟨Z1264,Z2343,Z4050,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1331 82),(R (R Z2459 u47 47) u64 64),Z4132⟩,⟨Z539,Z1530,Z3004,Z539⟩,⟨Z719,(R u98 Z1942 98),Z3572,Z719⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),(R (R Z3907 u8 8) u72 72),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1406,(R u120 (R u115 Z2678 115) 120),(R u65 Z239 65)⟩,⟨Z561,(R (R Z1631 u31 31) u64 64),(R u127 (R u125 Z3154 125) 127),Z561⟩,⟨(R (R Z776 u95 95) u111 111),(R u103 Z2042 103),Z3620,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2261,Z3939,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1439,(R u120 Z2793 120),(R u1 Z415 1)⟩,⟨Z616,(R u115 (R u103 Z1789 103) 115),(R Z3229 u128 128),Z616⟩,⟨Z810,(R Z2112 u97 97),Z3760,Z810⟩,⟨(R u87 Z1210 87),(R (R Z2302 u47 47) u61 61),Z3972,(R u87 Z1210 87)⟩⟩,⟨⟨Z491,(R u125 Z1491 125),(R (R Z2934 u59 59) u61 61),Z491⟩,⟨Z651,(R u98 Z1839 98),Z3445,Z651⟩,⟨(R u87 Z948 87),(R u98 Z2160 98),Z3860,(R u87 Z948 87)⟩,⟨Z1277,Z2358,Z4062,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1343,(R (R Z2485 u111 111) u128 128),Z4167⟩,⟨Z544,Z1539,(R Z3016 u114 114),Z544⟩,⟨Z723,(R u98 Z1949 98),Z3579,Z723⟩,⟨(R u53 Z1032 53),Z2229,(R (R Z3916 u8 8) u72 72),(R u53 Z1032 53)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1421,(R u115 Z2682 115),(R (R Z296 u66 66) u72 72)⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),(R u125 (R Z3175 u117 117) 125),Z565⟩,⟨Z781,(R u120 Z2054 120),Z3641,Z781⟩,⟨(R u82 Z1120 82),Z2267,Z3946,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1443,(R u120 Z2897 120),(R u65 Z437 65)⟩,⟨Z622,(R u34 Z1800 34),Z3323,Z622⟩,⟨Z822,(R u34 Z2122 34),Z3794,Z822⟩,⟨(R u120 Z1223 120),(R Z2324 u111 111),Z4034,(R u120 Z1223 120)⟩⟩,⟨⟨Z504,Z1501,(R u125 Z2956 125),Z504⟩,⟨Z657,(R u53 Z1872 53),Z3462,Z657⟩,⟨(R u115 (R u87 Z961 87) 115),Z2170,Z3866,(R u115 (R u87 Z961 87) 115)⟩,⟨Z1288,Z2367,Z4069,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1305 18),Z2375,Z4114⟩,⟨Z518,Z1513,Z2978,Z518⟩,⟨Z664,(R u34 Z1916 34),Z3489,Z664⟩,⟨(R u18 Z981 18),(R (R Z2196 u47 47) u59 59),Z3881,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),(R u115 Z2636 115),(R u65 Z225 65)⟩,⟨Z551,Z1548,(R (R Z3096 u59 59) u64 64),Z551⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3596,(R (R Z750 u31 31) u47 47)⟩,⟨Z1076,Z2250,Z3924,Z1076⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1427,(R u53 Z2706 53),(R u103 (R u87 Z342 87) 103)⟩,⟨Z598,(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),Z598⟩,⟨Z790,Z2093,Z3724,Z790⟩,⟨(R u87 Z1161 87),Z2273,Z3959,(R u87 Z1161 87)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u65 Z447 65)⟩,⟨Z634,(R u34 Z1815 34),Z3337,Z634⟩,⟨(R Z829 u72 72),(R u98 Z2145 98),Z3840,(R Z829 u72 72)⟩,⟨(R Z1256 u17 17),Z2333,Z4047,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2446,Z4123⟩,⟨Z530,Z1527,Z2994,Z530⟩,⟨Z694,(R u98 Z1936 98),Z3553,Z694⟩,⟨(R u82 Z998 82),(R (R Z2217 u111 111) u123 123),(R (R Z3901 u8 8) u72 72),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1400,(R (R (R u115 Z2646 115) u119 119) u123 123),(R u65 Z233 65)⟩,⟨Z557,(R (R Z1628 u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z557⟩,⟨(R (R Z773 u95 95) u111 111),Z2011,Z3616,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2256,Z3931,(R u82 Z1107 82)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z1436,(R u55 (R u53 Z2716 53) 55),(R u103 (R u87 Z346 87) 103)⟩,⟨Z613,Z1746,(R u125 Z3211 125),Z613⟩,⟨Z806,Z2103,Z3756,Z806⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3966,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R Z483 u2 2),(R u125 Z1480 125),Z2912,(R Z483 u2 2)⟩,⟨Z647,(R u98 Z1836 98),Z3432,Z647⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3854,(R u82 Z910 82)⟩,⟨Z1265,Z2345,Z4054,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R (R Z2460 u47 47) u64 64),Z4138⟩,⟨Z541,Z1532,(R Z3012 u114 114),Z541⟩,⟨Z720,(R u98 Z1943 98),Z3574,Z720⟩,⟨(R u82 Z1011 82),Z2223,(R (R Z3908 u8 8) u72 72),(R u82 Z1011 82)⟩⟩,⟨⟨Z244,Z1407,(R u120 (R u115 Z2679 115) 120),Z244⟩,⟨Z562,Z1643,(R u127 (R u125 Z3162 125) 127),Z562⟩,⟨Z777,(R u120 (R u103 Z2043 103) 120),Z3632,Z777⟩,⟨(R u82 Z1114 82),Z2262,Z3940,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1440,(R u120 Z2794 120),(R u1 Z423 1)⟩,⟨Z617,(R u103 Z1790 103),Z3317,Z617⟩,⟨Z813,(R Z2114 u97 97),Z3762,Z813⟩,⟨(R u120 (R u87 Z1212 87) 120),(R u125 Z2319 125),Z3978,(R u120 (R u87 Z1212 87) 120)⟩⟩,⟨⟨Z492,(R u125 Z1493 125),(R (R Z2935 u59 59) u61 61),Z492⟩,⟨Z652,(R u98 Z1841 98),Z3452,Z652⟩,⟨(R u115 (R u87 Z950 87) 115),(R u98 Z2161 98),Z3861,(R u115 (R u87 Z950 87) 115)⟩,⟨(R Z1285 u81 81),Z2359,Z4063,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1363 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),(R u65 Z130 65)⟩,⟨Z545,Z1540,Z3071,Z545⟩,⟨Z724,(R u98 Z1950 98),Z3589,Z724⟩,⟨(R u87 Z1051 87),Z2230,(R (R Z3917 u8 8) u72 72),(R u87 Z1051 87)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1423,(R u120 Z2690 120),(R (R Z299 u66 66) u72 72)⟩,⟨Z581,(R (R Z1655 u95 95) u128 128),Z3177,Z581⟩,⟨Z783,Z2064,Z3716,Z783⟩,⟨(R u82 Z1121 82),Z2268,Z3950,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1444,(R u120 Z2898 120),(R u65 Z440 65)⟩,⟨Z628,(R u34 Z1802 34),Z3324,Z628⟩,⟨(R Z824 u72 72),(R u34 Z2125 34),Z3799,(R Z824 u72 72)⟩,⟨(R u120 Z1226 120),Z2329,Z4035,(R u120 Z1226 120)⟩⟩,⟨⟨(R Z509 u66 66),Z1502,(R Z2962 u123 123),(R Z509 u66 66)⟩,⟨Z658,(R u103 Z1880 103),Z3463,Z658⟩,⟨(R u115 (R u87 Z962 87) 115),(R (R Z2191 u47 47) u59 59),Z3868,(R u115 (R u87 Z962 87) 115)⟩,⟨(R u18 Z1297 18),Z2368,Z4070,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
