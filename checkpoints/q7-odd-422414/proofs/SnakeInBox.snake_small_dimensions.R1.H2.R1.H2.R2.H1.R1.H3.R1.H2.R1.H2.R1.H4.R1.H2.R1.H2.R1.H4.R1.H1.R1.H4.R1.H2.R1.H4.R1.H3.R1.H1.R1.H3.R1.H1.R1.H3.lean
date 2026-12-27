import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (lf 18144022470673) (lf 7084401006900703232156) (lf 9298154428528259072156)) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (lf 3825541129) (lf 58829979639883) (lf 130307900334251)) (node (node (lf 12013756563) (lf 1687630) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 120410953392339) (lf 139104933028083)) (node (lf 32437539397643) (lf 12685058197) (lf 123709622509769) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3342673) (lf 4764917767) (lf 4764917767)) (lf 53328528744465) (lf 12953559201) (lf 194621209362531)) (node (node (lf 87420906365063) (lf 105562780467216) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 1053962173398221003) (lf 13429734148749316948012)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446957) (lf 6241820755) (lf 942167)) (node (lf 102814874558603) (lf 136902151184537) (lf 9150593986187843141784) (lf 3391773))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 106113677861009) (lf 12027736550504451858438) (lf 128108608413863)) (node (node (lf 44533509398537) (lf 128653061865496) (lf 44533509398537) (lf 44533509398537)) (lf 1417261) (lf 15906480269) (lf 62129722695761)) (node (node (lf 963857191877664902) (lf 136353267253326) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607889) (lf 16443416725) (lf 136904835801273)) (node (lf 85837127663781805736280076) (lf 12550824091) (lf 120410617757850) (lf 3211559))) (node (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (lf 56628003282983) (lf 7047028807) (lf 136904835915945)) (node (node (lf 1812111379) (lf 105563719991326) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 62128917192783) (lf 7718330451)) (node (node (lf 101715094446217) (lf 131957099724906) (lf 101715094446217) (lf 101715094446217)) (lf 4094074931) (lf 972895731106496662) (lf 139104597409980)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 139103053766869) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (lf 35736342749209) (lf 1581215) (lf 12986944727638820388896)) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (lf 11342766217) (lf 12175328513094859710474) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 792729753094504590) (lf 133604958691475) (lf 139104664576181)) (node (lf 32437673615371) (lf 1515577) (lf 119311441666201) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (lf 88521357631633) (lf 106115557171361) (lf 16242262243)) (node (node (lf 113810124972175) (lf 128652524994576) (lf 113810124972175) (lf 113810124972175)) (lf 10994736874783114616842) (lf 1679437) (lf 132507057873069)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 97318524526737) (lf 5973385237) (lf 8121131113)) (node (lf 120407194820747) (lf 1531963) (lf 51133398212635) (lf 3408159))) (node (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (lf 7084274890716363292816) (lf 127008023060679) (lf 127558852591782)) (node (node (lf 97316511015053) (lf 1277980) (lf 97316511015053) (lf 97316511015053)) (lf 7315234859) (lf 1504246261309063182) (lf 1657386792527724592)) (node (node (lf 48929945346057) (lf 126458467762266) (lf 48929945346057) (lf 48929945346057)) (lf 1466419) (lf 5973401671) (lf 1121530463204868280)) (node (lf 121506572230805) (lf 35738222026805) (lf 68725987057755) (lf 3309867))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 127004935774343) (lf 5973286921) (lf 136904835670185)) (node (node (lf 3422740499) (lf 123155906297886) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 53331750395921) (lf 134706483716275)) (node (node (lf 119309428007049) (lf 138554572243056) (lf 119309428007049) (lf 119309428007049)) (lf 3825639445) (lf 53332287348821) (lf 3162371)) (node (lf 10551681742394114621454) (lf 103916399665309) (lf 139103053766813) (lf 3522875)))) (node (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (lf 53330676293663) (lf 105565599940766) (lf 12986944727638820388896)) (node (node (lf 43432789794827) (lf 3539325) (lf 43432789794827) (lf 43432789794827)) (lf 15637815465) (lf 113813212455051) (lf 1941613)) (node (node (lf 86321931657363) (lf 2031736) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688749) (lf 133605361344659) (lf 136905641074869)) (node (lf 50031738707979) (lf 66524816023593) (lf 136903762026649) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (lf 123705863954577) (lf 1745097) (lf 7047274535)) (node (node (lf 113810124955783) (lf 85772107743256) (lf 113810124955783) (lf 113810124955783)) (lf 102815948431499) (lf 5436448781) (lf 139104396091597)) (node (node (lf 87421443301511) (lf 128655746220096) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607919) (lf 14832804051) (lf 8121032761)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 1558295504352788506) (lf 3522847))) (node (node (node (lf 5033287691) (lf 3342697) (lf 5033287691) (lf 5033287691)) (lf 434217) (lf 127007486173319) (lf 62129454243913)) (node (node (lf 6493974569610265067656) (lf 119857237147676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 13893189774) (lf 132506990739632)) (node (node (lf 84628054252200188107210760) (lf 138553095848026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133603213615283) (lf 5839052823) (lf 1711436585663037532)) (node (lf 121508719763613) (lf 33539064504349) (lf 68725718605853) (lf 3457327))) (node (node (node (lf 112709673787531) (lf 3342709) (lf 112709673787531) (lf 112709673787531)) (lf 1384489) (lf 15638012103) (lf 1925227)) (node (node (lf 5570453523) (lf 136350046027806) (lf 5570453523) (lf 5570453523)) (lf 1360113478899384334) (lf 62127843385361) (lf 134156727894194)) (node (lf 7969822190145161576584) (lf 93091568025198314593337364) (lf 53332287332377) (lf 3260675)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 123709890863261) (lf 3375425)))) (node (node (node (node (lf 1543626759) (lf 3359055) (lf 1543626759) (lf 1543626759)) (lf 35736342732817) (lf 1441187618913452064) (lf 15101296800)) (node (node (lf 81605370723237347941498886) (lf 86871082516496) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1400875) (lf 129207314800843) (lf 68726792478797)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622097) (lf 1089990970819895442) (lf 991347)) (node (lf 102815008792731) (lf 136902151184565) (lf 136903761928345) (lf 3424537))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 123705863938201) (lf 47834058006599) (lf 6912794663)) (node (node (lf 7600842271574581174410) (lf 105563317338136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167022219) (lf 15906480331) (lf 1080994218401956012)) (node (node (lf 118208171532423) (lf 123159127523406) (lf 118208171532423) (lf 118208171532423)) (lf 132503030833297) (lf 16443449557) (lf 13872496542763149099064)) (node (lf 33537051025421) (lf 12685107355) (lf 120960977617098) (lf 3260709))) (node (node (node (lf 13624254603) (lf 3506539) (lf 13624254603) (lf 13624254603)) (lf 1482921) (lf 1035945575462789254) (lf 136905372803303)) (node (node (lf 792721505079378056) (lf 136349911810076) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218155) (lf 62127843434573) (lf 1990771)) (node (node (lf 101715631349911) (lf 136354475212896) (lf 101715631349911) (lf 101715631349911)) (lf 133053390684339) (lf 119311441649815) (lf 139104664527069)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 123709890978005) (lf 3309875))) (node (node (node (lf 112711552868493) (lf 3277175) (lf 112711552868493) (lf 112711552868493)) (lf 7046766631) (lf 15638012041) (lf 1630362445917470762)) (node (node (lf 14161191059) (lf 113261375242286) (lf 14161191059) (lf 14161191059)) (lf 97318524510351) (lf 63228026200147) (lf 68727597867123)) (node (lf 17044376608779) (lf 16443154611) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 10671579287) (lf 139101174472877) (lf 9298167940976811344076) (lf 3506497))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (lf 35736342749213) (lf 9298023808194401697964) (lf 9298167940976408625308)) (node (node (lf 17043571204107) (lf 3187075) (lf 17043571204107) (lf 17043571204107)) (lf 7046897705) (lf 50033081278475) (lf 130307900137643)) (node (node (lf 14161240211) (lf 1753174) (lf 14161240211) (lf 14161240211)) (lf 96218744414351) (lf 133605092925651) (lf 136905641320661)) (node (lf 50031738724379) (lf 16443220149) (lf 136904298930391) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3162451) (lf 9597689991) (lf 9597689991)) (lf 53330676293657) (lf 12953526449) (lf 133606435250403)) (node (node (lf 96216999387271) (lf 113259361976336) (lf 96216999387271) (lf 96216999387271)) (lf 58827026554891) (lf 981897982156300426) (lf 13429788191944845393964)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 7852433491) (lf 843863)) (node (lf 120407060603019) (lf 136901614182553) (lf 9150593986187708924056) (lf 3490077))) (node (node (node (lf 900812294115631238) (lf 3514795) (lf 900812294115631238) (lf 900812294115631238)) (lf 123705863905425) (lf 118211393167559) (lf 127558852821190)) (node (node (lf 82209907429036952849072140) (lf 131951596797976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 1062970472097464460) (lf 62129722499121)) (node (node (lf 963857191810515078) (lf 138552290541646) (lf 963857191810515078) (lf 963857191810515078)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 136905574121688)) (node (lf 121506840682651) (lf 12550758555) (lf 1810525) (lf 3309863))) (node (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (lf 56628003266567) (lf 5973352521) (lf 136905372803273)) (node (node (lf 3422724115) (lf 113260301500446) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 53331750412305) (lf 7718330419)) (node (node (lf 119309428007061) (lf 136355146301546) (lf 119309428007061) (lf 119309428007061)) (lf 3557187605) (lf 118761685827734) (lf 139104597278908)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (lf 53328528793625) (lf 1532079) (lf 1585320401323098144)) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 15637749927) (lf 12175328519691929477130) (lf 129758144315562)) (node (node (lf 29138736029715) (lf 1917034) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 133605361377491) (lf 134706483601589)) (node (lf 50029859659787) (lf 35737953542169) (lf 136903762043033) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (lf 123705863954589) (lf 869298094524989600) (lf 1892455)) (node (node (lf 113811198713999) (lf 131951059927056) (lf 113811198713999) (lf 113811198713999)) (lf 10994736881380184383498) (lf 5436448843) (lf 139104127639757)) (node (node (lf 10256777027746147745798) (lf 119859653066816) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 132503030849709) (lf 7852499029) (lf 8121131097)) (node (lf 120409073901723) (lf 33539064422427) (lf 1558296054712647754) (lf 3440927))) (node (node (node (lf 1812045835) (lf 3539303) (lf 1812045835) (lf 1812045835)) (lf 8265006124671624773784) (lf 118210990497927) (lf 127008761233574)) (node (node (lf 97316511015049) (lf 102265050841116) (lf 97316511015049) (lf 97316511015049)) (lf 4094042157) (lf 1504246261309030414) (lf 1657386792259289136)) (node (node (lf 48932092846103) (lf 128657491050586) (lf 48932092846103) (lf 48932092846103)) (lf 63225878454323) (lf 5973401623) (lf 136904768684216)) (node (lf 103914386186381) (lf 35738222026797) (lf 53332555816989) (lf 3326251))) (node (node (node (lf 9887797121270329483274) (lf 3506545) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 127005338427527) (lf 7047028745) (lf 1080992019110232232)) (node (node (lf 5570224147) (lf 126454441230366) (lf 5570224147) (lf 5570224147)) (lf 26941189349391) (lf 62127843418129) (lf 134706483585203)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852204085) (lf 53332287348809) (lf 3187075)) (node (lf 1288047087694594070) (lf 139100906021045) (lf 139103322218709) (lf 3277117)))) (node (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (lf 18143888220177) (lf 1581121) (lf 123709890961569)) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 99516339626131) (lf 2064508) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 1089990970954121427) (lf 1117027414004367540)) (node (lf 85231410240267290920763402) (lf 66524816023577) (lf 136904298930377) (lf 3424531))) (node (node (node (lf 13355901063) (lf 3473755) (lf 13355901063) (lf 13355901063)) (lf 123708011454623) (lf 1745101) (lf 6913024071)) (node (node (lf 113811198697607) (lf 86871619387416) (lf 113811198697607) (lf 113811198697607)) (lf 129205167038635) (lf 7315628109) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 131954281152576) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849681) (lf 16443416787) (lf 8120901689)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 121510733439179) (lf 3178789))) (node (node (node (lf 2885902347) (lf 3359083) (lf 2885902347) (lf 2885902347)) (lf 434221) (lf 127008023044231) (lf 62129454243881)) (node (node (lf 720655664502898824) (lf 123155772080156) (lf 720655664502898824) (lf 720655664502898824)) (lf 7315234829) (lf 13893157006) (lf 16175169712)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 133602810945683) (lf 12617969311018801217558) (lf 1711436585663037500)) (node (lf 103914386137229) (lf 68723570860085) (lf 68725987057749) (lf 3506479))) (node (node (node (lf 112710479093899) (lf 3162487) (lf 112710479093899) (lf 112710479093899)) (lf 3288670247) (lf 13490512009) (lf 59930565173323)) (node (node (lf 82814444134824463330082835) (lf 138549069316126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360112928808026126) (lf 62128917192721) (lf 134156727763122)) (node (lf 7969822190145161560200) (lf 12416622771) (lf 66526963769417) (lf 3285391)) (node (lf 88521357582479) (lf 106115557138589) (lf 139103322218653) (lf 3408193)))) (node (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (lf 53328528777233) (lf 1441187618913386528) (lf 15101264032)) (node (node (lf 87420906365067) (lf 95667175669776) (lf 87420906365067) (lf 87420906365067)) (lf 32438747504683) (lf 120410416439435) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 1089990970954113170) (lf 991335)) (node (lf 120407194837147) (lf 136901614280857) (lf 9150593986187843240136) (lf 3522841))) (node (node (node (lf 9740205152083657170950) (lf 3375457) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106113677893777) (lf 56630151028807) (lf 13208337187768711561254)) (node (node (lf 7600842271574581174406) (lf 113259898847256) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 837765199746654346) (lf 13758980237) (lf 1135037413930401964)) (node (node (lf 711652314142883974) (lf 126457662455886) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751733905) (lf 14564368533) (lf 136905641238745)) (node (lf 51129237069837) (lf 103916399648939) (lf 990912328639266970) (lf 3309861))) (node (node (node (lf 10403045515) (lf 3539307) (lf 10403045515) (lf 10403045515)) (lf 1482925) (lf 1646665) (lf 132506789404873)) (node (node (lf 792721505079361672) (lf 138548935098396) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685025453) (lf 53331750412361) (lf 7852679251)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 133053390676114) (lf 118211661586583) (lf 139104664527037)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 123709890977997) (lf 3326259))) (node (node (node (lf 112711552966797) (lf 3342711) (lf 112711552966797) (lf 112711552966797)) (lf 3825606697) (lf 1044953874296258696) (lf 1630362445917274154)) (node (node (lf 10403111059) (lf 131953073193006) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 63228026216531) (lf 68727329415221)) (node (lf 32437673631771) (lf 12685090997) (lf 123709622509781) (lf 3482023)) (node (lf 720663361889681550) (lf 139101174472861) (lf 8265136760400524181660) (lf 3522881))))) (node (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (lf 53328528793629) (lf 1581243) (lf 1843297)) (node (node (lf 17043571204103) (lf 3219847) (lf 17043571204103) (lf 17043571204103)) (lf 11879653543) (lf 58829979607051) (lf 129758144512202)) (node (node (lf 14161436819) (lf 1785946) (lf 14161436819) (lf 14161436819)) (lf 11745452175) (lf 118211795902611) (lf 136905641320629)) (node (lf 32437673615379) (lf 16443154581) (lf 123709622509721) (lf 3195149))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (lf 53330676293649) (lf 12953526433) (lf 15705358563)) (node (node (lf 113809185431687) (lf 119856431841296) (lf 113809185431687) (lf 113809185431687)) (lf 58827831861259) (lf 1053955576194228362) (lf 139104396091627)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 6241853525) (lf 1684412238985478230)) (node (lf 120409073885339) (lf 864792845361676440) (lf 1794139) (lf 3522845))) (node (node (node (lf 900812294652502150) (lf 3539297) (lf 900812294652502150) (lf 900812294652502150)) (lf 123708011454617) (lf 127007486189767) (lf 127558852821158)) (node (node (lf 82209907429036952849072136) (lf 138548666662936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009387) (lf 1695823) (lf 1657386792527921232)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 8855301943827497320616) (lf 1761367) (lf 136905574121656)) (node (lf 86322065875085) (lf 846779546229620890) (lf 53332555817045) (lf 3326247))) (node (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (lf 1324114368224616454) (lf 7047094345) (lf 136905372803241)) (node (node (lf 5570207763) (lf 117658348077086) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 62127843434513) (lf 7718199347)) (node (node (lf 101715631349897) (lf 138554169589866) (lf 101715631349897) (lf 101715631349897)) (lf 7852171315) (lf 118211594469526) (lf 139104060407996)) (node (lf 1302559) (lf 106115557187741) (lf 139103053766861) (lf 3473723)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (lf 35736342749201) (lf 1532063) (lf 1585320401323032608)) (node (node (lf 43433863553039) (lf 3473789) (lf 43433863553039) (lf 43433863553039)) (lf 12416589993) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 29139004497941) (lf 1966192) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 120410953375891) (lf 139104933028053)) (node (lf 50031738740763) (lf 66524816023605) (lf 136904298930389) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 178126521466952) (lf 7047274595)) (node (node (lf 113810124955787) (lf 136349106503696) (lf 113810124955787) (lf 113810124955787)) (lf 96218878664843) (lf 6241755211) (lf 139104127639725)) (node (node (lf 87421443301523) (lf 123158187999296) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 7852433429) (lf 8121131065)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 1558296054712647706) (lf 3473695))) (node (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (lf 8265006124671624741008) (lf 127008023109831) (lf 1908841)) (node (node (lf 97317584773263) (lf 105563585773596) (lf 97317584773263) (lf 97317584773263)) (lf 3288702989) (lf 1504245711217672206) (lf 132507057856689)) (node (node (lf 31337759285257) (lf 131956025983066) (lf 31337759285257) (lf 31337759285257)) (lf 63225878437907) (lf 5839151175) (lf 2072701)) (node (lf 121506572230797) (lf 35738222026781) (lf 51133398294557) (lf 3359023))) (node (node (node (lf 9887797121271134789642) (lf 3539313) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 95668787273862) (lf 99135754527527676485877768) (lf 1117020816129196200)) (node (node (lf 3422773267) (lf 128653464518686) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417126) (lf 62128917192777) (lf 133605898215603)) (node (lf 7969714099905612644488) (lf 4094074901) (lf 66526963769431) (lf 3195139)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 123709890928797) (lf 3326269)))) (node (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (lf 35736342732825) (lf 35738221944865) (lf 15101296856)) (node (node (lf 43432789794823) (lf 83572547584016) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 120410282221707) (lf 62129722712141)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (lf 26941189333009) (lf 981902380739747986) (lf 1135041812513849524)) (node (lf 87421711769747) (lf 11511308765289616048152) (lf 123709622395033) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (lf 88521223381137) (lf 14228750536) (lf 6913024039)) (node (node (lf 113811198828687) (lf 1245208) (lf 113811198828687) (lf 113811198828687)) (lf 129205167055019) (lf 6241755149) (lf 132507057627309)) (node (node (lf 118207768879239) (lf 138551351017536) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766673) (lf 14295916693) (lf 66528306077785)) (node (lf 8043618172539877081226) (lf 12685107379) (lf 121510733439131) (lf 3195173))) (node (node (node (lf 5033385995) (lf 3391851) (lf 5033385995) (lf 5033385995)) (lf 160532187676712) (lf 963883583378350214) (lf 66528037642281)) (node (node (lf 792713258540826760) (lf 128653330300956) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686315) (lf 113813011087502) (lf 16175136944)) (node (node (lf 101715094462613) (lf 128657893703776) (lf 101715094462613) (lf 101715094462613)) (lf 133603213598867) (lf 119311441748167) (lf 1711436585662906428)) (node (lf 121506572181645) (lf 68723570860077) (lf 68725987057741) (lf 3522863))) (node (node (node (lf 95118293082253) (lf 3211639) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 15638143177) (lf 59930564976683)) (node (node (lf 10403094675) (lf 1425454) (lf 10403094675) (lf 10403094675)) (lf 97318524510375) (lf 101553310987325458780586000) (lf 133605831098546)) (node (lf 1269787) (lf 12685058227) (lf 53332287234073) (lf 3293443)) (node (lf 10805829783) (lf 139101174472885) (lf 139103053717661) (lf 3440961)))) (node (node (node (node (lf 4764852231) (lf 3490127) (lf 4764852231) (lf 4764852231)) (lf 53330676293661) (lf 1441187618644951072) (lf 123709823844512)) (node (node (lf 96216999387275) (lf 1179664) (lf 96216999387275) (lf 96216999387275)) (lf 58827026571307) (lf 129206509461643) (lf 68727060930637)) (node (node (lf 954862087250813074) (lf 126456320278586) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695688721) (lf 1744981) (lf 991319)) (node (lf 102814874558611) (lf 106115288604825) (lf 8265118743802991411352) (lf 3244315))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (lf 123705863938193) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 7600842271574514024582) (lf 119856968712216) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1053937981860438154) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 963857191877664914) (lf 128656685744206) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607913) (lf 16443482325) (lf 136905641238713)) (node (lf 85835946946058649289785356) (lf 103916399648923) (lf 120960977617050) (lf 3326245))) (node (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (lf 12081004712) (lf 5436416071) (lf 132506789404841)) (node (node (lf 1204243) (lf 1294366) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 62127843434569) (lf 7852679219)) (node (node (lf 101715094462601) (lf 128658296356966) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 118761685926086) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 139103322218715) (lf 3473717))) (node (node (node (lf 918828891648401546) (lf 3424633) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288670217) (lf 1663051) (lf 1630361895557480490)) (node (node (lf 12013723795) (lf 1523770) (lf 12013723795) (lf 12013723795)) (lf 97318524477583) (lf 63228026183699) (lf 68727597867061)) (node (lf 50029859676187) (lf 12416622741) (lf 136903762043093) (lf 3514795)) (node (lf 1318945) (lf 139100905971869) (lf 9298167940976811344028) (lf 3547567))))) (node (node (node (node (node (lf 141838208024582) (lf 3342661) (lf 141838208024582) (lf 141838208024582)) (lf 18144022437905) (lf 1581231) (lf 1585320401323098192)) (node (node (lf 43431850270727) (lf 3375485) (lf 43431850270727) (lf 43431850270727)) (lf 12416524455) (lf 12175256455500821782538) (lf 129758144512170)) (node (node (lf 7748434236364146507923) (lf 1835104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 133605361361107) (lf 139104664576213)) (node (lf 50029859659795) (lf 9002857885867424759956) (lf 136903762043081) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3342675) (lf 11208302727) (lf 11208302727)) (lf 88521357631641) (lf 12953460897) (lf 16242229475)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (lf 10994520702001000833034) (lf 1053962173263995018) (lf 132507057873101)) (node (node (lf 47830836371475) (lf 113262583201856) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446929) (lf 7852466261) (lf 2039929)) (node (lf 120407194820755) (lf 1116998273120764072) (lf 51133398278219) (lf 3359007))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (lf 123708011454609) (lf 113812943986823) (lf 1044962122311188646)) (node (node (lf 79724190736521) (lf 86871887822876) (lf 79724190736521) (lf 79724190736521)) (lf 3020251149) (lf 1504246261309063238) (lf 1657386792527921200)) (node (node (lf 31337759301653) (lf 123159932829786) (lf 31337759301653) (lf 31337759301653)) (lf 8855234388183685070992) (lf 5973401683) (lf 136905573990584)) (node (lf 103914386186389) (lf 1548349) (lf 53332555817037) (lf 3244331))) (node (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338443943) (lf 7047159881) (lf 132506789159081)) (node (node (lf 1812127763) (lf 119857371365406) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 62128917192781) (lf 134706483716307)) (node (node (lf 119307817394313) (lf 136355548954736) (lf 119307817394313) (lf 119307817394313)) (lf 4094107701) (lf 1777753) (lf 1139544861982818492)) (node (lf 17044242358287) (lf 139101174472891) (lf 121510733389981) (lf 3506491)))) (node (node (node (node (lf 9799024774) (lf 3342663) (lf 9799024774) (lf 9799024774)) (lf 53328528793617) (lf 1433759) (lf 1585320401054597152)) (node (node (lf 25840603750411) (lf 3506557) (lf 25840603750411) (lf 25840603750411)) (lf 11879653513) (lf 129206509478091) (lf 129207784521898)) (node (node (lf 46731190542357) (lf 1982578) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365777) (lf 133605092909203) (lf 139104933028021)) (node (lf 50031738707987) (lf 35737953443865) (lf 123709622493337) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (lf 123705863954585) (lf 1679561) (lf 7047274567)) (node (node (lf 113811198697611) (lf 138548129792016) (lf 113811198697611) (lf 113811198697611)) (lf 129204361732267) (lf 7315529805) (lf 130307900154029)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 14564368595) (lf 8121032793)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 1558296054712582170) (lf 3490079))) (node (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (lf 368681) (lf 118211393151111) (lf 66528037642343)) (node (node (lf 97316510998665) (lf 113260167282716) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 13893189830) (lf 16175169768)) (node (node (lf 84628054252200188107210772) (lf 136354072559706) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1378164161628233746) (lf 5839151127) (lf 68727329366109)) (node (lf 121506840682637) (lf 68723839311931) (lf 51133398229021) (lf 3408175))) (node (node (node (lf 86321394720907) (lf 3309941) (lf 86321394720907) (lf 86321394720907)) (lf 126455112851590) (lf 14564270279) (lf 1117024664621220008)) (node (node (lf 5570256915) (lf 131951999451166) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417102) (lf 53331750363153) (lf 134156727894226)) (node (lf 7969822190145161576596) (lf 7852236853) (lf 53332287348761) (lf 3227907)) (node (lf 1288047087694561294) (lf 139100906021037) (lf 139103322218701) (lf 3350935)))) (node (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (lf 53328528777241) (lf 1441187618913452080) (lf 123709823844512)) (node (node (lf 43433863667727) (lf 85771570872336) (lf 43433863667727) (lf 43433863667727)) (lf 15637749897) (lf 129206375243915) (lf 62129722712109)) (node (node (lf 99516339658901) (lf 113262180548666) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 1089988771796639890) (lf 1135043461982617780)) (node (lf 87421711769739) (lf 106115288703129) (lf 136904298930329) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677893785) (lf 1630279) (lf 56631493189671)) (node (node (lf 6420178585566483398790) (lf 102264782405656) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361715851) (lf 14832738507) (lf 139104127393965)) (node (node (lf 118208171532435) (lf 119860592590926) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607917) (lf 14832836821) (lf 66527500640313)) (node (lf 1286173) (lf 12685107371) (lf 121510733373595) (lf 3227941))) (node (node (node (lf 10403029131) (lf 3457387) (lf 10403029131) (lf 10403029131)) (lf 1417385) (lf 1035941177416278150) (lf 13282196222757367775272)) (node (node (lf 792721505079378060) (lf 131951865233436) (lf 792721505079378060) (lf 792721505079378060)) (lf 12684992683) (lf 53331750412365) (lf 132506990739632)) (node (node (lf 119307280507029) (lf 131956428636256) (lf 119307280507029) (lf 119307280507029)) (lf 102266662445202) (lf 119311441748119) (lf 1711436585126035516)) (node (lf 121508719730829) (lf 68723570860061) (lf 68725987057693) (lf 3162419))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 2751782921) (lf 14564270217) (lf 1630362445917470794)) (node (node (lf 12013707411) (lf 105564793733166) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 1728595) (lf 2007157)) (node (lf 17044376608787) (lf 12148170901) (lf 66526963769369) (lf 3326211)) (node (lf 10805829775) (lf 106115557073053) (lf 139103053652125) (lf 3473729)))) (node (node (node (node (lf 2617434119) (lf 3539279) (lf 2617434119) (lf 2617434119)) (lf 35736342700049) (lf 12953559217) (lf 1859683)) (node (node (lf 113809185431691) (lf 102264245534736) (lf 113809185431691) (lf 113809185431691)) (lf 58827831877675) (lf 129207314768011) (lf 68727060930605)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 5973385299) (lf 942183)) (node (lf 120407060603027) (lf 136902151184553) (lf 9150593986187843240088) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454621) (lf 47834057990151) (lf 128108608643239)) (node (node (lf 26939175854093) (lf 123155503644696) (lf 26939175854093) (lf 26939175854093)) (lf 1053944578930204810) (lf 14832738445) (lf 1974385)) (node (node (lf 963853893275631750) (lf 131955220676686) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030800529) (lf 14832803989) (lf 136905641107641)) (node (lf 85837127663781805736280084) (lf 12550824107) (lf 120960977551514) (lf 3162407))) (node (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 5973286983) (lf 136904835915977)) (node (node (lf 1543675923) (lf 102265185058846) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 44535523123217) (lf 64329148424243)) (node (node (lf 119309428007063) (lf 131956831289446) (lf 119309428007063) (lf 119309428007063)) (lf 3825639475) (lf 118761685926038) (lf 139104597410012)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 123709890977949) (lf 3211577))) (node (node (node (lf 918828892453707914) (lf 3449251) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046832169) (lf 50033081294923) (lf 130307900334283)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (lf 11879702671) (lf 12470512451469814947858) (lf 13724918087124272185396)) (node (lf 32437539397651) (lf 16443187381) (lf 119311441764505) (lf 3547567)) (node (lf 18144022470681) (lf 139100905906333) (lf 9298167940976811278492) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de18e832711ed 0x23dc44d831b1141 0x23de27084c69137 0x259e4b389591282) (w 0x1e9a4b6c08905dd 0x25c63f8896f9126 0x1fc24b9c64f1211 0x25c420d49759126)) (q (w 0x25e60c681ea92ef 0x1fea4bdc0ab09a1 0x1df43fc47fb8efe 0x21f24bec7af083a) (w 0x63448d487d90fe 0x2606311864292ff 0x10d24c1c50f001d 0x224c3e649858b12))) (q (q (w 0x2626108860e930f 0x7bc4c5c96f1075 0x1f8644987e0931b 0xb4136498f9076) (w 0x1f364ba87cc9323 0x19ba4bac4990b71 0xac26949938516 0x265e4498862932b)) (q (w 0x1ec24ccc4910869 0x266e0f687b18efe 0x1a8c401887710b9 0x210c3c746a3885a) (w 0x1a1242ec86b0f1f 0xc6c20e499d8dce 0x1f4443487ac933f 0x268e09a85629343)))) (q (q (q (w 0x8444d2c18d03d9 0x26a638e8910934f 0x1c6c48449ab9206 0xbba4d7c911135b) (w 0x83445349b18542 0x1cdc36549b38422 0x20ec431841d0c1e 0xd5400747378fe2)) (q (w 0x1f5e44187d6936b 0x26de12a834f0f66 0x1124dcc3cf082d 0x26840f649bb804e) (w 0x26fe1b98356937b 0x270616b82d90ec1 0x9524e1c7e10fe1 0x1b3a3b9c7730f72))) (q (q (w 0x162c3a547b98d4a 0x271e38086f2938b 0x272620d897103dd 0x186a4e5c39704b9) (w 0x222c41e49cd8b2a 0x1f7c1ca49cf9112 0x274e421884093a3 0x275e30689d58ff2)) (q (w 0x207240dc8691035 0x97240ec7d31086 0x262c30649d987ea 0x1fca0f4c1e913b7) (w 0x3a4eec8891116 0x3a4efc19f0346 0x278e0ce89e18342 0x20ec4f2c893105d))))) (q (q (q (q (w 0x27a63be87e693cf 0x1ea43f1c88b0fc5 0x27a64f4883493d7 0x106a4f6c9e5110d) (w 0x65c00749ef93ae 0x1de440349f1832a 0x133a4f9c7bd085a 0x17ac21a49f5889a)) (q (w 0xe744e549f78bde 0x27e624685be9397 0x15fc4c249fb8bca 0x27f6285855c930b) (w 0xbc43e8c77b0fa1 0x2b400749ff8fee 0x280e0d4800e9403 0xd241d74a05834e))) (q (q (w 0x282607d8142940f 0x1e9a414c8931051 0x1dfc3ea47a7932e 0x282e2cb89aa8fab) (w 0x2442506c5e50869 0x15b648389030ada 0x2222414c8291075 0x1df43d748899116)) (q (w 0x1ebe2c587468efb 0x1ed2507c28b04b9 0x284612a87df110a 0x25164a2871d12b1) (w 0x282a509c7ff0859 0x1de43de4a0b8b0a 0xda4403877984aa 0x126c2df4369885a)))) (q (q (q (w 0x285607f85bc8f7b 0x95250bc7010e8d 0x261c41d47b58f6a 0x286e20688fc9433) (w 0x1a2a50ec9d50835 0x28441ca42b5856a 0x287e38086f09423 0x106a510c6230d0d)) (q (w 0x224c40c4a2393fe 0x20c2513c83b144b 0x110c2694a299116 0x28b638087429457) (w 0x132c517c81b0f59 0x28ce35886d29463 0x134c267805f016d 0x133c25b8434946b))) (q (q (w 0x126c2dc4a378c32 0xf3c1e688da9473 0x28f64be81ee9477 0x7ba51fc5e703b5) (w 0x1a22520c2f11342 0x1a2624782af0d5e 0x290e2bf85050abd 0x2916142828b0da9)) (q (w 0x219a523c4750da9 0x17444a34a498ef6 0x1a2a525c8d312b6 0x214a526c2d705c6) (w 0x114426948939126 0xf5c15083b0949f 0x294e18c841c94a3 0x214a52ac9ff0839)))))) (q (q (q (q (q (w 0x214e33c86c7132e 0xe9a52bc44f09a5 0x129252cc25704b6 0x296e2de85c1096e) (w 0x3a52ec28d0685 0x277420c4a5f8162 0x298e449888694c3 0x2802532c5010869)) (q (w 0x4e45014a018162 0x299e16a825c9407 0x1da2534c7f10831 0x1c3d98a6b9106) (w 0xa741518a6d84aa 0x29c618586d294df 0x5aa539c2a105e5 0x1f3420d4a758196))) (q (q (w 0x1da40034a7785de 0x222443247698ed6 0x29e601984d28ed7 0x106253dc88b0f9d) (w 0x270c1d84a7d9386 0x29fe0d585bc9387 0x1fa2540c0fb001d 0x1a443ab477f8efe)) (q (w 0x2a0e3f088868fd3 0x2062542c6a50d0d 0x1dec3fb4819932e 0x1264482477b90ce) (w 0x265e352875e90cf 0x16e4506c5e11419 0x2a260d685bc950f 0x1d7a545c86910ad)))) (q (q (q (w 0x1c4a546c7650706 0x1c4e3b2875f0706 0x2152547c2a10cf5 0xdd41ab4a919116) (w 0x4c4096800e9527 0xf1c3488764952b 0x2a6632d86ce952f 0x208a42aca7b10a9)) (q (w 0x204a411c7ff1106 0x10b424387ff1106 0x204e3868762890f 0x23ee47d83191155) (w 0x23ea53dc2e90636 0x1a4c3ab48fb9136 0x2a7653187569537 0x157c221857b0869))) (q (q (w 0x40c0074a9f8aca 0x160422185629543 0x2a9628585c09547 0x10d2553c6930d91) (w 0x176c21a4aa98886 0x2ab61eb88cc9557 0x2abe01880350ac9 0x1342558c5370869)) (q (w 0x110c26740b5816a 0x2ad624684349567 0x1b3c36982910cd9 0x15ec2c084348cdb) (w 0x2ae62278564956f 0x10d255dc22b0c31 0x11bc21a4abd8b26 0x29c63488a70957f))))) (q (q (q (q (w 0x1c52560c5310869 0x2b0e3a1874b06fe 0x1d0a562c5d91555 0xe92563c64d0dee) (w 0xa543354ac986e6 0x1ae2565c7430e8e 0x1d7c566c76305c6 0x1e044438756959f)) (q (w 0x1c53587fe8f03 0xa3412e47ff885a 0x2b46326874494d7 0x1d924f9c9f304a9) (w 0x14e43af4ad3878e 0x2b5e237845495ab 0x17fa56cca1d0c15 0x183a2fec5fd0866))) (q (q (w 0x210c43545ff89e6 0x2b76285855e95b7 0x2b7e2f284930b7d 0x1bba4d1c9851345) (w 0x141c2de8ae18a7a 0x2b9624c84ce95c7 0x2b9e33485870e85 0x2ba63a182950e8d)) (q (w 0x2bae2b2846f0abd 0x23d4576c0891139 0x2bc625f80d495df 0x16f2579c98b0c15) (w 0x7aa57ac5c1096e 0x222c3d44af7824a 0xebc4f581ec95f3 0x186257dc3cf041a)))) (q (q (q (w 0x120c3ff4afd848e 0x188c377448388fe 0x2c064f583b095ff 0x157a57bc17b15ee) (w 0xb8c3af4b038b06 0x16e403184a4960b 0xb8c12e4b078b7a 0x2c2e1f084189613)) (q (w 0x20ba586c4bd0d75 0x181a3c0c5ab0f02 0x20be27084c9144e 0x112587c6930ced) (w 0x1b52588c02908e6 0x2bbc0f74b138cb2 0x2c5e2a5860a962b 0x25e4418caf91061))) (q (q (w 0x10d257cc18d0b5e 0x2af22c7c5950b1e 0x5f42d74abd8b1a 0xb7c5864b198902) (w 0x20ca586c6d50d9e 0x16ac42bc85710d2 0x183a58dc4810cfa 0x2c7e0f68b1d9316)) (q (w 0x7aa590c08b09c6 0x8044584b2382f6 0x8c0224b25912a 0x1592011c0db01ae) (w 0x17242d74b27889a 0x18c02d84d09653 0x2cb610888fe9657 0x16b4597c9e70c15))))))) (q (q (q (q (q (q (w 0x2cce35586849663 0x2b6c4204b35891e 0x195419286c69083 0x192c145826c8cab) (w 0x289c2634adb8c86 0x7aa59cc60f166f 0x13843624b3b963a 0x2cfe26d860e967b)) (q (w 0xaea5a0c83d0c15 0x201c2164b4385b2 0x2d164ee8756900f 0xaea5a3c2b91369) (w 0x7aa5a4c357001a 0x1fec5854b4b9316 0xcc2af4b4d908a 0xbc2674b4f8aba))) (q (q (w 0xf5c1d74b5189a2 0x23dc40c86c496a7 0x115c2ae4b5589c2 0x2d4422c4b57969e) (w 0x262c0f64459899e 0x2d6e27086c896b3 0x18525aec5831595 0x279c3064b5f8b06)) (q (w 0x2d8e25e861496c3 0x198432282870e95 0x200e401842c96cb 0x11525b3c39b04b9) (w 0x190c5b4c645006a 0x2db6228864a96d7 0x264e32189930c95 0x1d0a5b7c3bb06ad)))) (q (q (q (w 0x11f422c4b718cb2 0x2dd6380875e96e7 0x19aa5bbc18d0765 0x123c22c4b798522) (w 0x124c2ed85b896f7 0x2dfe37b875496fb 0x10b25c0c18d0b5d 0xde438b4805900a)) (q (w 0x186a5c1c6ef0dea 0x21bc37f4b858466 0x2e1e2c18b5690df 0x9725c4c2d50575) (w 0x289c3064b8b8cca 0x2e3e0458b8d8992 0x1d1a411c8230859 0x210c41a4b918b22))) (q (q (w 0x2e4e0d785c0906b 0xd5a5cac1190a85 0x2d5a5cbc2bb04b6 0x2d343054b998af6) (w 0x1a1403284a2969b 0x17ac3af4b9b8d0e 0x1a125cfc707173b 0xce412e4ba188fa)) (q (w 0x27dc3af4ba3867e 0x2e9e16b82ba974b 0x3f40074ba98776 0x2eb6226855c9757) (w 0x1d525d7cbab0abd 0x19643674bb19506 0x2ed604581ec9767 0x28c60458a3103d9))))) (q (q (q (q (w 0x23ea4ddc2891375 0x4bc52148fb8826 0x1dd63ba80069487 0x1a3bbc777000d) (w 0x1dbc003476d8eda 0x1e3b880068edf 0x952079c79301e5 0x1edc12a47718f66)) (q (w 0x9563dd82548f27 0x10b21b8c7dd06e1 0x2044236442d9002 0x1ece43c872488db) (w 0x1c923dbc8750e49 0x21cc39247bb90f6 0x1e8644587a08e4b 0x3ca3ccc87f0f31))) (q (q (w 0x21a43c640f390fe 0x1e8e42187a28f1b 0x1e6a3c8c7fd0f21 0x1ff43d2479b8ffa) (w 0x1f7644188088f4b 0x1c923dfc8830f7d 0x221442347259106 0x1e1644287848ffb)) (q (w 0x1ed23b6c8850ed9 0x221421647b5910a 0x1dbe43b876e885b 0x200a3c9c8770f25) (w 0x2184003480190ee 0x1e1e41c8786800f 0x1dd2401c8391019 0x20e440247759072)))) (q (q (q (w 0x1e263f78788900b 0x1f2a3e2c7ef0f89 0x1fbc3ed47cb8fde 0x1fb63f787ec8fb7) (w 0x2bda3bbc7ef0eed 0x83c59047ef83fe 0x203625b86149013 0x204608283bf172d)) (q (w 0x41400784530a29 0x210e0c18b529073 0x1b4a423c3cd0831 0xeac33d4861897a) (w 0x21a63bd86c88757 0x21ce19b833d04b9 0x19b243ac48d08b1 0x14c457048778d62))) (q (q (w 0x1bc429986f490f3 0x21fe359825c90f7 0x1334441ca2f03d9 0x222e02f84a6910b) (w 0x1aea570c4d3099e 0x2bde36786d505be 0x1de2566cacd1739 0x27b42d74b2187be)) (q (w 0xf5c2e881830eae 0x2e5e3818b7096a7 0x10e621f84390ffd 0x2e761e7877b0835) (w 0x2c3a5dbc5d11631 0x29243644bb99516 0x2ef630f86769777 0x14525dfcb450835)))))) (q (q (q (q (q (w 0x41428a4bc181fe 0x2f1630f86f49787 0x17c45e3c23d0c31 0x2f2e02e82bc9793) (w 0x1d4a434c8690835 0x13dc3794bcd8ed6 0x13225e8c349179f 0x22c27288839106)) (q (w 0xd2427b8bc497a7 0x2f5632c8b0c978b 0x1b54348830b177d 0x1d925dfc6590d9e) (w 0xb6c1a14bd787ce 0x1b3c36987650cba 0x114c0074bd98d62 0x13425edc1a70aca))) (q (q (w 0x176c5af4bdd891a 0x2f86229856497bf 0x120a5f1c58d172d 0x1fec20c448389fa) (w 0x2f9e4f685ac97cb 0x2fa634984810f01 0x2fae1cc839f04b9 0x1d525f6c8310b59)) (q (w 0xf5c0c18be797ce 0x2fc640d84cc97df 0x1d5442186df0b59 0x2fd64b8841897e7) (w 0x1af25fbc3f10ec5 0x2fee3478bf985b2 0x47c2b14bfd8d0a 0x300604d800e97ff)))) (q (q (q (w 0x20144274c038142 0x30163528b9a909f 0x1a86350880510bd 0x12642df485f85a2) (w 0x30265a8800e980f 0x9725f7c5d117dd 0xcec16d8c0b87e6 0x303e34986c4981b)) (q (w 0x1b9436d8bb11085 0xdec12e4bb18ba2 0x304e3868ace9823 0x11f460ac1750b7d) (w 0x3066386875e982f 0x157a5fec49917f9 0x1bdc3a34c1b89ee 0x60c5f94c1d8712))) (q (q (w 0x1dec3654bf38ba2 0x2b1c3654c1f883a 0x5f42e885ac958f 0x308e1c187649843) (w 0x78c0ef80f50239 0x309e21b8564984b 0x1a12614c02f0ac9 0x1a445de4c2b896e)) (q (w 0x30be10e8ad8985b 0x135c411c82309fd 0x12042d54c3189b6 0x30d600e84409867) (w 0x157a61bc9d30c0d 0x17dc21a4c398266 0x1fec40f4c3b8bea 0x1c1c2818b94987b))))) (q (q (q (q (w 0x2b5629b8ad4987f 0x1d42620c2230831 0x13dc2ae4c439112 0x311647b85ab086e) (w 0x158c2ae80ff0a31 0x112432d8642988f 0x312e27b85ac9893 0x190a626c03104d9)) (q (w 0x188c6244c4f8892 0x314e23886ce98a3 0x131a62ac1330ac5 0x1b5261ac4c9186a) (w 0x188c5c14c578682 0x316e311868498b3 0x317638385030ddd 0x1dda62fc7090de1))) (q (q (w 0x132c26380510032 0x318e07f800e98c3 0x319635384930d09 0x10d2633c4bb01a5) (w 0x1de44284c699892 0x31ae224855c90a3 0x1d54636c9cf0c15 0x10644ea860a98df)) (q (w 0x31ce142826c98e3 0x16fa63ac1a31549 0xde41ab4c77893e 0x192c238864498f3) (w 0xee61dc876498f7 0x2e6a63ec3cd185d 0x31fe3118c5b096e 0x1572640c4530ac5)))) (q (q (q (w 0x276c0f54c5398a6 0x321623a87b89907 0x972629c6a518a6 0x1b9c3b04c87850e) (w 0x4d4097800e9913 0x32266448b9a9917 0x32362df81030a2d 0x16f43798175140d)) (q (w 0x324601a826c991f 0x324e2188449188d 0x3256217865b15ed 0x16fa64bc11f1835) (w 0xfbc12e4c9988fa 0x325e64b85ac9937 0x326a5f6cbed03d5 0x1de44384c9d87d6))) (q (q (w 0x179c2f18434993f 0x1a3c25e8bf89943 0x1bdc3a24bf98d0a 0x1e4c3e382a89947) (w 0x329e09c8c80994b 0x1d5a427c84f0cad 0x175c1eb860d139e 0x32ae358875e9953)) (q (w 0x32463228c910c85 0x32b622485870ac5 0x10d2657cb651921 0x1a9c3674cb18926) (w 0x32d635386849967 0x10d265bc6630869 0x190a65cc5870afa 0x197c6274cbb8cbe)))))))) (q (q (q (q (q (q (q (w 0x190c2378b6a989f 0x16642c88434997b 0x330629e8ac2997f 0x2b0a661c65916e2) (w 0x2d5a662c4310cc6 0x32342dc4cc79582 0x1ab45268764991b 0x332e1d0874a9993)) (q (w 0x526062814903dd 0x16f2666c3cf0831 0xf3c20d419f833e 0xc4143826c999f) (w 0x29b2668c5630c8e 0x1f0a669c095069a 0x33443a54cd58eea 0x2cca66bc44919a3))) (q (q (w 0xfbc3b24b338926 0xfac3b14cd98d5a 0x1aac1dc4cdb8e1e 0x1ddc40b43b995be) (w 0x337e326864299bb 0x97264bcc9703d5 0x338e3548ce196ca 0x1ab4672c3ff0ec9)) (q (w 0x1b44146874a99cf 0x972674c6a50cca 0xb541a14ceb8e1e 0x2e765ce86ca99db) (w 0x2b62241c4f90905 0x29843aa44f9879e 0x33be28886f494c3 0x2efa678ca0d16e9)))) (q (q (q (w 0x21043064cf3879e 0x28944f28c4499eb 0x12f425c85b8988b 0x33e62f28b7499ef) (w 0x302a67dc11f0ac9 0x33dc65c43f787ee 0x13846074c0b8a16 0x1c141a886f2981f)) (q (w 0x33fe12c835699fb 0x302e65c8c0b19f1 0x122a67cc6b704b9 0x1d40684cdd99ba) (w 0x1d841f885fa9a03 0x1d82681c70116ea 0x1ac45ba4d058d66 0x141c5068d07886a))) (q (q (w 0x1bbc5e186f09a13 0x342e3118c4e9787 0x2fca686c623195d 0x1a9c21a4bf387ae) (w 0x344622686429a1f 0x344e267846f08b1 0x10d268ac52f12e9 0x26542b14d17891e)) (q (w 0x1c345654d19889e 0x14cc21a4d1b8862 0x29404f800e9a3b 0x348638684349a3f) (w 0x10d2691c6ad0ec1 0x306421a4c139826 0x21043644c19941a 0x349e65085be9a4b))))) (q (q (q (q (w 0x34a621a86ab0e25 0x1a3c695c05d09a1 0x14dc68a4d2d893a 0x34be22284ce9a2b) (w 0x1d5265ac48f1969 0x10b44054d318df2 0x27661fc89d89a67 0x1de269ac4310bf5)) (q (w 0x26da69bc321064a 0x11f42684d3986be 0x21be402886e9a77 0x2ac269ec70504b9) (w 0x327c37f4d3f896e 0xdbc293886e993f 0x350624e84d086df 0x1bba6a1cd1f001e))) (q (q (w 0x351e2818d458e06 0xdbe3ab836f0ea1 0x352628881ad0b81 0x1b3a6a5c48f09a1) (w 0x19644fa8d4d8972 0x354624784ce9a9f 0x10d46a9c66315ed 0x355e57989a49aab)) (q (w 0x34326acc50f0abd 0x10bc5bd4d0d8cb2 0x356e07e89be96f7 0x1a946428ad50869) (w 0x357614686d495ab 0x11344fa888b09a5 0x10bc219859a9117 0x35862218ae09abf)))) (q (q (q (w 0x7c26a6cd4d15ed 0x358e0c685af1062 0x1d1a6b2c4b71581 0xd243784d679a42) (w 0x35ae420860e9ad3 0x114426a4d6d8d8a 0x35c632c8c909adf 0x19220cfc511033d)) (q (w 0x14bc28c4d7388a2 0x158c07f8bac9aeb 0x347c52b4d77889a 0xa2c6264d439a86) (w 0x264a626c6430ac6 0x9726bcc64308ea 0x1ac43894d7b86fe 0xe8c3a547138866))) (q (q (w 0x2abc1364d7d8cc2 0x32ee2228cba9aff 0xd5a6c0c0dd1a3d 0x21043654d838a1e) (w 0x361e27985ff1b0b 0x3152223c44709a5 0x6540fd4c55930a 0x362e24d800e9b13)) (q (w 0x3636221850f0ab9 0x363e2218d191469 0x15726c8c9e90761 0x36562858d938886) (w 0x2b82694c9f71a51 0x3216217846f190a 0x1d826cbc70f0e8d 0x1cec21a89d9097a)))))) (q (q (q (q (q (w 0x366629b84750cca 0x1d943b186b11a41 0x3486331866513b2 0x27da6cdc53d0869) (w 0x367630d86190b26 0x1b3a6cfc4250e95 0x2faa6d0c435097a 0xe7c3a54da38d66)) (q (w 0x1d7c39d86ce9b4b 0x36646904da78d62 0x366629c87149a43 0x34962798d250bfd) (w 0x36a619d833504b9 0x1f26d5cb2b1501 0x60c2d64dad8976 0x264e31189929b5f))) (q (q (w 0x242a631c03118c5 0x243a6d8c9050932 0x142c4874db38dde 0x13e62e484f89b6b) (w 0x36de4d5844d135d 0xb34258852906d1 0xb360e081bf04f6 0x243a1b4c5d71699)) (q (w 0x175c56c45298de6 0x1a4c4854b4d87c2 0x36ee1c989109b73 0x106a6dec1331169) (w 0x275c6674dbf879a 0x15dc6de49d78b92 0x36f630289110ada 0x244a6e0c6230d1d)))) (q (q (q (w 0x134c4804dc387c2 0x371e1eb87569b8b 0x372637b86f90a51 0x24126e5c77b154d) (w 0xe4c6384dcd8902 0xfa412e4dcf8aee 0x6243bb4dd187da 0xf6c20c4dd3830a)) (q (w 0x10641b587549bab 0xc4c3b84dd787b6 0x270c6674dd9861a 0x2aa42b14ddb879e) (w 0x61c0c587749553 0x17c42f684349bbb 0x31f26f0c6151bbf 0xe2c20c4de38b96))) (q (q (w 0x17d44094de58792 0xc3418982549027 0x37a6247897a9bcf 0x17bc6e1cdc31191) (w 0xbf46394deb8be2 0x172c59842fd805a 0x337e30f8cde98e7 0x37b629c852f0ddd)) (q (w 0x23724c5c98b1349 0x6344044def881e 0x37ce20388fe9be3 0x37d6112831913ad) (w 0x23d26fbc40f11e9 0x188c6f64df98156 0x37f605784d49bf7 0x243a6ffc52f0a29))))) (q (q (q (q (w 0xdd43b14e019bda 0x237420488fe9c07 0x381e10782251c0b 0x106a704c26704b9) (w 0x2aaa538c75714e2 0x40c2dc4aab8a6e 0xff43b14e0b8b7e 0xd4e1a9890e9c1b)) (q (w 0x2af2707c40911b9 0x1a9c5d94e119966 0x385613386449c27 0x9725e0c52f1781) (w 0x279c2d54e17865e 0x289c2644e198c16 0x167c21885a09c37 0x16865e4858e8b3f))) (q (q (w 0x2c4270ec19d03b9 0x387e06980d7051e 0x78a70ec1131c39 0x8a07ac1df01ea) (w 0x388606d829708f2 0x2fea711c28b04dd 0x10d25fdcc5b0c46 0x37ec65e8e2588ea)) (q (w 0x26d46774e278c46 0x1c143784cef801e 0x1cd43a84e2986a2 0x38ae16d86d28e6b) (w 0x2402716c4bd0cd9 0x13cc270889d0152 0x38c60c18a509c5f 0x10d2719c17d03d9)))) (q (q (q (w 0x38de4fd8e35888a 0x1a2a71cc05b001d 0x2dc2684e3b897a 0x29445418a9a9c7b) (w 0x2942694e3f87ae 0x28342de4e41889e 0x330666087429c87 0x318e2ae8c630ac5)) (q (w 0x38e2722c32b0da5 0xb6435d4e398056 0x10d429b85bc9c8f 0x392e4e1841a9c93) (w 0x393637a8c790ddd 0x157c727c46f08ad 0x142c37a4e518aca 0x1bbc1bc86f49ca7))) (q (q (w 0xb145364e558a16 0x39541ab86f49caf 0x2bd47244e598a16 0xc9c6e58cce9c93) (w 0x396e25285ba9b97 0x39761e682190835 0x113c55c852f0ac5 0x39862248ada9cbf)) (q (w 0x2d0e3478b430d09 0x1922731c8550cf5 0x2bac7244e6588ea 0x11343254e678abe) (w 0x39ae22484349cd3 0x29b2736c44d15b5 0x1842131c26304c2 0x17ea308caa71082))))))) (q (q (q (q (q (q (w 0x39be3b18761097a 0x1b1a738c2a11215 0x1d1c32686f7179a 0x11342694bcd8e96) (w 0x1f363e682ec9ce7 0x39d623a84710ac5 0x2ba41bd84290749 0xbc72744298e8e)) (q (w 0x192a727c5650abe 0x392273bc02d005e 0x39262b2855f0892 0x10d273cc4490ac5) (w 0x10bc6b04e7b8a5e 0x66c2f485be9ac3 0x39fe29885169cfb 0x1342740c6590c89))) (q (q (w 0x11147324e83896e 0x3a1e35b87649d0b 0x27da744cbb31a25 0x198c3674e8b888a) (w 0x1a1c356825c9d1b 0x2ba44df8373077e 0x32e45e14e8f8e8e 0xed434787630b66)) (q (w 0x1c0437786f1077e 0x26fc71287449d23 0x4147478e911c4b 0x3a3e38086f10dde) (w 0x12dc1ba8b6f0d19 0x1a36355875f0ec2 0x97435683ef0ec1 0x1d1c57489bf06e6)))) (q (q (q (w 0x2dbc6f68e8e96df 0x1bc437781050d1a 0x1b5435e468d8e02 0x1d141d28257051a) (w 0x1a1c65f843508ea 0x38941df8e29080a 0x1bc437781050d1a 0x12e43474b6f9bda)) (q (w 0x22c57d4e258d0e 0x2484477893312d2 0x23ca747c93f1156 0x13941938a31173a) (w 0x250c1938dda9d23 0x13945184e939146 0x245c44f88df1d2b 0x3a46748889c9d2f))) (q (q (w 0x3a3c74b88ff1202 0x35430c817503fa 0x20e4588859d0b7e 0x103c325843708a6) (w 0xaec5a88e7704d6 0x96c12c8349001e 0x3a6608283bf06ae 0x34b456d855508a9)) (q (w 0x3a4a74dc009056e 0x3a3c74b88ff1d22 0xd2474c816b03fa 0x10dc1bb89bf0532) (w 0xa406a8b510066 0x16fc0ba8e7705ee 0x3c135864b1072 0xd5c12d82bb081e))))) (q (q (q (q (w 0xaec2038105077e 0x1304353866b1d36 0x96421784bd0972 0x38941df835704b6) (w 0x19aa1bbc64d020a 0xbdc18086d30c96 0x125c5e182bb0aaa 0x1d141bb86850926)) (q (w 0xd5c4df825904b6 0x2dbc2178e25077e 0x1bc437781050d1a 0x25c44c43779bda) (w 0x2244514839811a 0x228a41cc83911c6 0x2dbe36584f309c2 0x241a747c4e50d95))) (q (q (w 0x13846b64e918b06 0x138470d860e9adb 0x23fc4d988dc9c37 0x238410788a09d27) (w 0x175c3054e97925a 0x3a6e35486869d33 0x128c004845515b5 0x114473b84d29d3b)) (q (w 0x102c74e849d001e 0x2b2c21a8d470a0e 0xacc3478e251d36 0x1d1c1b9825d137e) (w 0x1bbc082837715d2 0x10f45aa4e9d8de2 0x23ac47188e916ab 0x3a5a472c8e511de)))) (q (q (q (w 0x26ce0fe80db1366 0x1fdc52486c71219 0xc6c4864e97883a 0x23d41c48e971d3f) (w 0x2d544964e979366 0x24cc49789271252 0x101430a88e51d2e 0x2ff42d9840d0816)) (q (w 0x1bbc08289bf1786 0x2396348847d0de2 0x24cc496889b16dd 0x24a447d8a3c9253) (w 0x26cc0f787ad1492 0x363c47a883911ba 0x47c0ac861b01b6 0x102c2028e75074a))) (q (q (w 0x11e43268389081a 0x10c432f847911ca 0x1a1c17282df1d3a 0x19343468e250d1e) (w 0x9744df82b31d36 0x1d0c574874706e6 0x1bc4377810506ee 0x239627084c886ef)) (q (w 0x1b1c270831b124d 0x25c47049298d8a 0x1b4c48649b3924e 0x14c428c4b5589ca) (w 0xdcc1d34b6f8b6a 0x188c3254bfd850e 0x3a5e31186449b1f 0x1a1a74ec5310a29)))))) (q (q (q (q (q (w 0x13cc49f4ea18d5a 0x172c46d4ea389c6 0x15dc45e4ea58b92 0x172c4654ea7929e) (w 0x28942644ea99236 0x1de442486209d57 0x3abe24084c69d5b 0x1862758c4810991)) (q (w 0x143c7284eb38be2 0x10dc5f888329d6b 0x17244894bf18b56 0x3ae628284349d6f) (w 0x254275dc39904b9 0x3a9675288d10bae 0x1fa275ec7010ec1 0x12f435c47e99112))) (q (q (w 0x3afe37a890e8d73 0x24125e7c6f7179d 0x10c43004ec18b92 0x3a945254ec3885e) (w 0x3a961aa890e9497 0x1d8a762c69311d9 0x4ea35cc7610d72 0x972763c55f169e)) (q (w 0xcac12e4ec985b2 0xabc74d4ecb865e 0x127c0d185be9d9b 0x3b460fe861a9d9f) (w 0x5e23480170075 0x185201dc4e10c19 0x1912769cded10f2 0x97276ac667148a)))) (q (q (q (w 0x1040b64ed7867e 0x3b6e123861a9db3 0x265e3528c23132d 0x6c2611c6590da1) (w 0xfac3b04edd80c6 0xa3436b4edf8e1e 0x3b8e24085ae9dc3 0x37fa772c1a50b79)) (q (w 0x11d43374ee79972 0xd3a3a0c741052a 0x1f0c3ec826504a2 0xec400d80ed0eea) (w 0x1f8417682ef075a 0xa8420b87f1130e 0xbbc02783b084a3 0x1fc4774c9870fc2))) (q (q (w 0x946150841704a2 0x19e2774c2a11dd1 0x11bc4c04eeb8542 0x19843224eed88ea) (w 0x7861e381e09ddf 0x95c157866f1921 0x11540058514855f 0x3bc6082835688ab)) (q (w 0x10d2779c6230d19 0x10d277ac6a70cb6 0x18c0da4ef78cbe 0x3bee24c84d09df3) (w 0x3bf62ae847116ad 0x3bfe27b88351b5d 0x31e2780c58f0c35 0x140c2af86ef01fa))))) (q (q (q (q (w 0x134263cc87b1bda 0x1b52781c42f094e 0x11c43a54f058cca 0x15b43054f078aba) (w 0x213e13c884e9e13 0x1dc067898502e5 0x3c363848e0c9e17 0x3c3e4818cbf1351)) (q (w 0x1dc0678f0b02e6 0x34c0158a089e17 0x166e2cd847702d6 0x12dc6d58a7509a1) (w 0x163a788c9851c82 0x3c442cd8f139d66 0x3c2c0ec81e30a6e 0x36aa788c4090856))) (q (q (w 0x3c560b78173004a 0x6d426880fb14e9 0x2cac65f85e7096e 0x7640f18f151e22) (w 0x1014204842b1e16 0x3c4663f890e94eb 0x1c8c390890b1212 0x25c41789050902)) (q (w 0x24042e18ca1097a 0x97408b8a7503c6 0xcd419d8077121a 0x107c21184270682) (w 0x102446e840711ea 0x18244c589049e2b 0x1eb2304c5c31942 0x1a40f680c30f1a)))) (q (q (q (w 0x18240ee81e302ea 0x1304744498b841e 0x12f47444f178976 0x240478b81e31a7e) (w 0x262c27984e3121a 0x32fc2c585990ace 0x24024c5c597120e 0x13cc271890d1d12)) (q (w 0x23f469f84bd0c12 0x162c2cc8567080a 0x165c483820f197e 0x77a304c40911ba) (w 0x7b4061817500d2 0x17fc42287b10f22 0x1824439890d09e6 0x2274107898b022e))) (q (q (w 0x109c1858f1515de 0x102446e841f080e 0x16642b3840511fa 0x241c2c58903197e) (w 0x1ec459146098b2e 0x182c59888450a9e 0x262e102817b0b96 0x34c48084bb09a1)) (q (w 0x23d4040809715de 0x3c5635587649d13 0x170c2eb890b1226 0x20ec177860b0542) (w 0x7b43d6896f0fa2 0x3c5e102817b0ace 0x20404b8bdd1201 0x159c4c589051e2e))))))))) (q (q (q (q (q (q (q (q (w 0x240c48386091192 0xc2c2c58597197e 0x237420388f5083e 0x182620288fd0812) (w 0x240419d8b1109a5 0x20404b8aef1d12 0x237420388f5084e 0x34fc71d498b8812)) (q (w 0x242c78b89070c32 0x1f4417782990542 0x5ec0ff81ed0f5a 0x23d420f84270616) (w 0x23f420488dd080e 0x262c21788b5080a 0x355c4824b118c12 0x24025eec5c31942))) (q (q (w 0x2d446abc90d09c2 0x1a2c0d1800f0d4e 0x3b0424985bf1c16 0x3c54489860f0c16) (w 0xbbc14c82a11216 0x1eb44b787d11076 0x12ec0ef4e3b8ace 0x26940ba89050b7e)) (q (w 0x82c5ee8e3b03da 0x2c444648eb3120e 0x109c185842f1316 0x237420388f5083e) (w 0x159c20288fd0812 0x243a588c609116a 0x1af43358bdd9442 0xb7403e83410e42)))) (q (q (q (w 0x7740f1829100ae 0x14e4409853b0e8a 0x107c2118427086a 0x242c14c8cb91206) (w 0x23f420388f50542 0x1c8c4844e3b880a 0x11d423786491d13 0x97c3e882ef1c76)) (q (w 0xc2c0f78a410f5a 0x240c092840711ea 0x2af4483820b1972 0x237430488b51622) (w 0x293c0074e3b8812 0x7741c3866b0202 0x10d429c853b0e8a 0x9742378e1f00b2))) (q (q (w 0xcd419d84d309a2 0x25c57789010682 0x108c2138e3b0102 0x237420388f5083e) (w 0x38ee58886090812 0x23d404080971b89 0x371620488dd080e 0x7ba760c83b0c15)) (q (w 0x10d42378dc515e6 0x102446e85c30a6e 0x3a244814dc58ace 0x3c6674c89129e2f) (w 0x3c6e2b3873b0ec6 0x1d143248539157d 0x290412f8f171e36 0x20ec6e2840711ea))))) (q (q (q (q (w 0x101447e8b2312de 0x49455e89070416 0x102446e8cb91206 0x387c02c807e9e37) (w 0x240419a84d309a2 0x3c6c040809715de 0x82c6e28e3b1192 0x2af44818907024a)) (q (w 0x109c1858b111972 0x101c47a841f0846 0x182445a840911ba 0x2c4614c868a8c13) (w 0x1b2c0bd899b10d9 0x78c10784f31192 0xcd416e8aef113a 0x14f4388854104ba))) (q (q (w 0x77c46445418616 0x7b40ba817b1337 0xb74365886d0f62 0x22741a3820f09e6) (w 0x38ee486830b15de 0x1c1478dc71f121d 0x1b2a78ec90904ba 0x13cc2e18cf599ea)) (q (w 0x227471d820f1e3f 0x197c78e8f21866a 0xc2c4868541086a 0x102446e8407083e) (w 0x19343a3840511fa 0x241c211874b0522 0x150621386090c36 0x21cc33187110869)))) (q (q (q (w 0x18243a587470a82 0x3c6c48445418846 0x21cc32c87051e37 0x232465081dc9e3b) (w 0x26940ba817b120a 0x2c8c4644f2383da 0x24040b78a75023e 0x107c79180971316)) (q (w 0xe142a0842f11ea 0x3c74148825b068e 0x18243a3874b084e 0x237420288fd0846) (w 0x3542791c4070812 0x240c480890b089a 0x1b1c39084e10d26 0x3c963d68a490d96))) (q (q (w 0x24040ba809703e1 0x5bc53a81d9023e 0x82c46488b500ee 0x243c7928f23040a) (w 0xe1438283471226 0x107c185825b0e1e 0x1504217866b0c9a 0x241c78e890d0522)) (q (w 0x1d1c3a584270c36 0x102446e84230c12 0x9722a0c40711ea 0x3c7448685411e42) (w 0x1934148861b120e 0xc2c30487470e96 0x101c20f8423084e 0x101447e840911ba)))))) (q (q (q (q (q (w 0x227478f8e3a8a83 0x2434185825d066a 0x1494403433590e6 0x7c6e984b508d2) (w 0x30c06285ff0c1a 0x274c1788b1503da 0x21ac3ea87b10f22 0x227427986cb10da)) (q (w 0xc2c19a833b15de 0xcd647a8873121a 0x5d40bd85c31335 0x30c0f6860d00d2) (w 0x18263c7877d13a6 0x28844cdc719121d 0xa6415086911216 0x1f4c43582ef0d92))) (q (q (w 0x2bbc44e84f30c12 0xc2c19a897311ea 0xcd66d48873121a 0x2324304c5df0c31) (w 0x7b44d2817b120a 0x2c563488bdc92e7 0xf5c3ab8d31135e 0x17742ef89131192)) (q (w 0x26ba698c5c31222 0x16bc487847d1b82 0x34c4482818d0e32 0x242c30c89110b86) (w 0x1f4417782990542 0x1ea43d68a291112 0xc2c19a890712e6 0x101447e841f084e)))) (q (q (q (w 0x2bbc2a0891111ea 0x36a4203840911ba 0x18642f88f00866b 0x241c45a88c91a63) (w 0xcd410782070402 0x227420488dd084e 0x2adc30d43359b52 0x16046db8a369c77)) (q (w 0x109c30d85370a82 0x3c7671f890c946f 0x28de2a08a371355 0x176c78fcab71355) (w 0xd2427b8dc89e43 0x222442185ad0eaa 0x25cc3d487e31452 0x244c46483d703fe))) (q (q (w 0x160455b89f71d66 0x170c48889a91206 0x186c7908905031a 0x25cc50588b492e7) (w 0x186c51b8901012e 0x101447e840711ea 0x109c20488dd0a82 0x10e012804292e7)) (q (w 0x240251bc11702e5 0x13444804dc9812e 0x20404b847d1d67 0x1ec44f281ed0b5e) (w 0x1342790c8451076 0x25c2af89011aca 0x7ac0f6811f0102 0x20404b8eb29e47))))) (q (q (q (q (w 0x102446e840711ea 0x24341a0889c9d67 0x3c96306803b09c6 0x15747928db71201) (w 0x1ea451485ad09ee 0x3c84305856d1e46 0x102446e840711ea 0x15044b989070b86)) (q (w 0xd2437b83869e43 0x6fc1d787550212 0xf5c3d087e31112 0x20f47918f089e4f) (w 0x23244898f270f52 0x3c844828ca1141a 0x101c47a841f0846 0x237419a840511fa))) (q (q (w 0x25cc48385c30812 0x3acc5ac4f098a82 0x3c242b38d3f0c16 0x241c2e1840911ba) (w 0x3fc68f4b5992e6 0x134c2ae8563146a 0x15b448084431a32 0x101c3058f250ace)) (q (w 0x25cc48385c30812 0x49445a4f098a82 0x11bc239890302e2 0x25c48084d30886) (w 0x7ac0f6811f0102 0x2d6478488450f62 0x237420388f50846 0x399a5acc4270812)))) (q (q (q (w 0x27f42858dc5023e 0x26bc4d5890f0892 0x232465085e70e32 0x5d40c6817b120a) (w 0x244420288fd16b2 0x25cc483840911ba 0x16242cd4b598a82 0x45c2188041146e)) (q (w 0x12f462d890a8b37 0x10d424089af121e 0x14dc69f882f0e32 0x37162e189110ace) (w 0x1a3c4878623135d 0x1204030890b0e32 0x3ec6b18ef9036a 0x24146e2816f023e))) (q (q (w 0x76404b859b1942 0x243453a8f0b1202 0x22d44648341022e 0x83c1058205113a) (w 0x170c4b9890716b2 0x101c47a841f0846 0x1504488840511fa 0x109c20488dd066a)) (q (w 0x5bc78580428b37 0x96408b8a3703c6 0x101c5a88e3c8087 0x2ad477c49738812) (w 0x36b40f180f50236 0x20244808b2b12e6 0x102446e8405113a 0x5d430c890704b6))))))) (q (q (q (q (q (q (w 0xa84311890a81eb 0x26bc177890f1922 0x7b43d687d10e32 0xc2c08d84351316) (w 0x5d4105840511fa 0x3d41a082590cde 0x244448388b50aee 0xcd42cd85410c32)) (q (w 0x109c20f840911ba 0x150a4c5c40711ea 0x26ac48785030e16 0x1dc21a89110e32) (w 0x15dc07a898b03c6 0x107c19a8043116a 0x166c30c89070846 0x1c2e2a08911084e))) (q (q (w 0x22744828df11201 0x1dc03985bf12e6 0x77c08d84350976 0x22d42bb870b03ba) (w 0x23f420f84230086 0x237419a8911080a 0x166c30c89070812 0x168a021c541084e)) (q (w 0x26ba039c53b022e 0xd6c7208b071bf6 0xe1c080800f036a 0x167c2d185390a5e) (w 0x3d4785805700ee 0x159c03981dd03c6 0x101420f84230086 0x166c30c8409066a)))) (q (q (q (w 0x36c2021c541084e 0x159c2b68a51192e 0x1f844f28eb31202 0x1e7c0f68f250c16) (w 0x3c9c0df87a9107a 0x1d8c48985d707ae 0x107c2118109070a 0x150419a840711ea)) (q (w 0x81420288fd02f6 0x1864483840911ba 0x22d2039c4270b36 0x47c2b3857702de) (w 0x1ea441e81eb0c16 0x8140bd85d71e4e 0x1d8c384899a81eb 0x1cc07ac0f51226))) (q (q (w 0x107c21180431192 0xcd4488840511fa 0x1864483840911ba 0x10e2a084270b36) (w 0x23f420f842301e9 0x237419a8911080a 0x166c30c89070812 0x134a07ac541084e)) (q (w 0x138458f41099b6e 0x82c0848901012e 0x3c2c48688b50aee 0x15c03e83410192) (w 0x23240ee81e302ea 0x23d420f842301ea 0xcd412d8911080e 0x1864483840911ba))))) (q (q (q (q (w 0x10bc2a084270b36 0x138430740578086 0x20ec08dc90d01eb 0x7b444e896f0682) (w 0x32520dac0971012 0x36dc487865b1302 0x347c1a38719135e 0x23d40da89010212)) (q (w 0x10c12d8259080e 0x107c1c287630226 0x82c2a089110aee 0x1cc4648117116a) (w 0x18644838057066a 0x102446e84270b36 0x6d604b8e1a8213 0x32448684471202))) (q (q (w 0x164007807d0682 0x77c48285bf08fa 0x82c0848175031a 0x45c08988b50aee) (w 0x10bc02b80731192 0x107c30c89070086 0x101447e840711ea 0xcd412d85411222)) (q (w 0x166c213840911ba 0x15e4c0890e8087 0x27ba039c993121d 0x2aaa03ec3cd043a) (w 0x10043b241098b02 0x167219ac4c100ee 0x2f021a3c42f0866 0x40c5b7435b8aae)))) (q (q (q (w 0xe1e20388f4870b 0x387200bc277002d 0x15fc61f441f87d2 0x15062c38f068847) (w 0x21d22b6c21d1699 0x1e419a459b885e 0x2e400480ba80f3 0x4f400581408173)) (q (w 0x4f62fa84228177 0x373a0a0c3d71761 0x17941dc43358446 0x1e625f80788773) (w 0x2663b7878b0131 0x108e43d87170de1 0x1b522cfc02b1851 0x188c5b4470b8666))) (q (q (w 0x1904711478b9302 0x274c3054035806a 0x250c27188ae90eb 0x262e2408b5292e7) (w 0x20f44c9c8891535 0x27be34986789337 0x1bd253ac06509a1 0x31ec3374aab89ee)) (q (w 0x19415d4ab58c8a 0x2e225a6c6870d0a 0x28865108c5b00ca 0x1d12428c8510cad) (w 0x139449c4b598706 0x389435e4b69914e 0x120433e4b6f8d0e 0x1b3c2608af69713)))))) (q (q (q (q (q (w 0x2f064f687549763 0x11e40224c299842 0x325e42b867c987f 0x3126b1c5f1156d) (w 0x14cc38a485d90ba 0x1fae3b987ea8e2b 0x1a4434982b51215 0x35be0598d6e9b5b)) (q (w 0x1bba6d8c4f31139 0x142c5a74dc58a16 0x5e40bb87769b9f 0x5e64cd803a82ef) (w 0x16fa4cdc1230eed 0x175c4c94df1834a 0x127c5c94993907a 0x2dfe5bf87469c3b))) (q (q (w 0x1dae54d876b154d 0x157c2b2846f1561 0x189422986489c47 0x16b45e787549c7b) (w 0x116624c8458979f 0x19843a28d990e95 0xe7c3a24d99873e 0x2a92720c7451d76)) (q (w 0x3a759c06100ca 0xe943a34d779aee 0x2c1658287629d77 0x3be63a2875b0da1) (w 0x10d2783c33d1e09 0x1d1a784c70d1466 0x1b543318f091a42 0x1d8436687449a43)))) (q (q (q (w 0x3c260bd88d08d9b 0x26c2785c1ed134a 0x3482731c2a11cc6 0xcdc7838ceb0d9a) (w 0x34864ec86cd9a42 0x251a783c7010e89 0x3c22790c9390902 0x199477c4f09831a)) (q (w 0xcf63668d21067a 0x120457c46cd9b46 0x2fae5f5833c9a43 0x3412560cac1169d) (w 0xcdc19e86d10e7a 0xcf63668beb07f2 0x2252366ce7111f9 0x231a10dc21b042e))) (q (q (w 0x232a39ec183031a 0x4944814beb82fa 0x368e46e8d05916a 0x39c64858eb11201) (w 0x3be6103820b114d 0x3c8e17789a11349 0x132250cca1905dd 0x3c8a792c2ef103a)) (q (w 0x142c7334f278112 0x11c423a89fc9e53 0x3c24d8efc9e57 0x27f4379863d01fa) (w 0x34fc29e88791b9e 0x3ca45528f2b086a 0x3cb628585bd15ea 0x263601d80971319))))) (q (q (q (q (w 0x317a540ca810abd 0xacc7504f2f86a2 0x3cc618d841a9d43 0x195a799c4c10d79) (w 0x369213cc63104f2 0x25c5204da58cc2 0x76403b85f89e6b 0x22451e4f3783ba)) (q (w 0x1f6c4384f398632 0x1f6e1b2834f0dfe 0x226e53d889b1265 0xd1253dcb451371) (w 0x341ab4345851a 0x1c243b283bb1752 0xeee5c186f513ee 0x2d161f085d11851))) (q (q (w 0x132a5d4c0fd0abd 0x8bc4e64c29887a 0x3cf66c885ae9e77 0x35a3cbc96f0f2d) (w 0x77a79fc2e505be 0x2240f64f418b86 0xa847934f43831a 0x2c861ed8b209e4f)) (q (w 0x3d162ea85d3100d 0x1a3a6b4c6f71ad1 0x15cc59f4f47893e 0x1be437e8eac967f) (w 0x1bf61358b6c8df3 0x9925b6c28310a1 0x3ab617682ef0036 0x13b436284670c1d)))) (q (q (q (w 0x1cd639a86069e93 0x17542e984e1090d 0x2a6c5538f490b92 0x1fe44448a4913a6) (w 0x1a4c20d87f30fee 0x3d2603781d8890f 0x3ab2603c1a5180d 0x2a22756c7710f7e)) (q (w 0x2945274f4b8a22 0x1a8e25986a2814b 0x11027a6c5c90c19 0x2d427a7c777101e) (w 0x1ccc43a4f518932 0x21d63aa8a61111e 0x21d4396872b18e1 0xec460b867c90eb))) (q (q (w 0x134260bc7e11126 0x6243b44c718936 0x3d5632c87449ea7 0x3bba7abc5970e8d) (w 0x3d663118eef84ce 0x1a9c7adc48f0d15 0x3d7e0fe8a609ebb 0x3a3a2d0c5a10c35)) (q (w 0x21ec28a4e8f864e 0x19d42d74f618dea 0x1bdc5f34f638eae 0x28a45e74be789ee) (w 0x20ec01d4bcf9112 0xec44f581f09ecb 0x1c141cc87469ecf 0x3d362798f4c9ed3)))))))) (q (q (q (q (q (q (q (w 0x1ffa7b5c30b0835 0x14b406f801908c6 0x18343aa84b10092 0x6fc0f681eb0c16) (w 0x1df44e988870382 0xebc3f387e10f46 0x1261eb817b0bae 0x12c60c685c91905)) (q (w 0x36ba3ffc8311631 0x198c36a4f6d8b96 0x3dc629d81e29edf 0x1d8a7b9c9970801) (w 0x25c53b4f758e02 0x3de63488eea9eef 0x1b4c52384bd0869 0x3d4e0c28f529ef7))) (q (q (w 0x17c47becabd0c35 0x1ac421a4f7f8c32 0x24c04787749f03 0x3e0e3838762811f) (w 0x18627c2c6a50da5 0x14dc7bd4f878462 0x3e264d082ee9ef7 0x281c2e4818d179d)) (q (w 0x12045c04f8b831a 0x10b441685789f1b 0xb5416f868a8af3 0x3ba4243867a905b) (w 0x1fc444982a10d26 0x121e1e7831b0836 0x1b4c36a86b5196d 0x3ba615083ac996f)))) (q (q (q (w 0x21bc12983650d42 0x1d5c3aa84af0a4e 0x1fcc23187e11112 0x106c4eb84f90fe2) (w 0x34e2129c5c9079e 0x3b61d883ad01da 0x285c783847516f1 0x3dd423a8c3a8d43)) (q (w 0x1b2a437ca171e0e 0x1b525bcca4909c2 0x2a4433e4f8f8cb6 0x3e4e04b89a49f23) (w 0x2a3a7cac6670869 0x2af430b4a8f8902 0x3e6612186189f2f 0x3d0a7cdc07503c5))) (q (q (w 0x1922579c5c915e6 0x197436a4f9d886e 0x3e864da890e9f3f 0x26860f789a105e5) (w 0x3e8e12e86651219 0x2cc4305854f1695 0x151c2a58bec9697 0x1fac1f14b4b9696)) (q (w 0x2fb62e487548fd7 0x1a2a7d2c0891391 0x1c8448746af8d5e 0x3ea637387469f4f) (w 0x3eae37586ed06ed 0x3eb617182db1845 0x1aba65bc339196d 0x120448546af8566))))) (q (q (q (q (w 0x3e9618c8fa49f5f 0x3ec648486591219 0x3a8c45184e11155 0x3a8e33086489157) (w 0x37727d9c351121d 0x138c49b4fb58126 0x3ede305860f0b92 0x1d1429b84750b39)) (q (w 0xcfc36a4fb98e8e 0x372446e4fbb8cca 0x36ee6dd88b49b93 0x7ba7cec25f1f39) (w 0x4960928fbd812e 0x3efe387839b0e8d 0x3d6a7e0c7011785 0x2ba412e4f5b8d56))) (q (q (w 0x345c3424fc38e02 0x3f1e35986d29f8b 0x3f26095876d0f29 0xe441c683dd04a9) (w 0xe4618d899f0836 0xf7618c808d14ed 0x2d6a5ddcbbb0f59 0x127c3454b5b8636)) (q (w 0x2d6c420803a9f97 0xec4208b3c9f9b 0x13846c2803a9f9f 0x22bc2e488a49b0b) (w 0xec4ea899e9fa3 0x158622b85609fa7 0x38ca7eac7ff1c65 0x6345a54fd78f62)))) (q (q (q (w 0x244c2718df49697 0x13bc4f94df5913a 0x24dc0c188ce93e7 0x106c17583b09fb3) (w 0x1d2a7edc7f90fce 0xa043b84fdd8cb2 0x12bc42f42818ed2 0x77a42fc7510eaa)) (q (w 0x2c0d94fdf80ea 0x44400741b38012 0xd9c1ef8a109fc3 0x3f8e1e382e69423) (w 0x76a7f2c18d11f9 0xffc7ef4fe780ee 0x10d4331874a9fd3 0x45c1fe81dc9fd7))) (q (q (w 0x1d7c1c184009fdb 0x122602a84889fdf 0x3fc635683ff1d79 0x45c0b74ff384ba) (w 0x3fde19f8f9e9feb 0x25527fcc06f01a5 0x1e740c94ffb9e42 0x2432077c0ef0ede)) (q (w 0x120c2d641938076 0x3e443e744838b5e 0x1dbe12f82ed0c3e 0x1e761cd87050e8d) (w 0x3e4649e8693127d 0x1d127fec21d1191 0x23aa7ffc3a30cc2 0x5ba478c8f10e36)))))) (q (q (q (q (q (w 0x233a800c5910232 0x4144df5003843a 0x3f12082c6ef0de2 0x1d12802c4350d56) (w 0x81446650078e0a 0x2dde1508b76a013 0x2c62805c6b11765 0x325c5c0500d8b96)) (q (w 0x27b43a84c978542 0x299e1488a66a01f 0x20da808c71f1211 0x403410290139fae) (w 0x2f4a80ac097201b 0x22a280bc48102fa 0x406648f88ed1e86 0x228e4718f431145))) (q (q (w 0x38ca7a1c66113b1 0x1ae280dc5cb13b6 0x2ad21fac25b07ea 0xa844b0501d84da) (w 0x404c5db501f9242 0x245c04b88dea027 0x408e1028b22a043 0x2a6a3f4c7e90da5)) (q (w 0x83c5795025910e 0x230c111893295e7 0x84410588b8a04f 0x84411188b2a053) (w 0x82c10288b0a057 0x22cc10b88c6a05b 0x15dc4a0502da05a 0x15dc491502f9176)))) (q (q (q (w 0x22b42bb8894a063 0x182c306902f09c6 0x1ec43c88148a05f 0x22c411088968293) (w 0x15dc4b5421b8436 0x40c445b48c5918a 0x182c2e4897292d7 0x172446249738c1e)) (q (w 0x38ca462c973205e 0x25ce46d8943012e 0x40c610782211165 0x40c444c820b1129) (w 0x22ec10b88cea063 0x230c10b88d6a067 0x250c7c88756a06b 0x77c29f811ca06f))) (q (q (w 0x19a42ce503983b2 0x19a67838a171bda 0x3eda81dc6a51699 0x23147e889511d4e) (w 0x6344a848c5a05e 0x1c6c4914ea7924a 0x10cc2d1491d923a 0x3f4671f88ce9f6f)) (q (w 0x228e48b88a3126d 0x40be49282a112c9 0x3aaa81ec4b90b7d 0x1a3a755c83b09c6) (w 0x63449b503f8572 0x7bc0f580972042 0xfe61fc8d22a083 0x157c2b2846f0b45))))) (q (q (q (q (w 0x410e2248bfe9a47 0x2b82754cea91231 0x11344fa86d30972 0x232c0be8918a08b) (w 0x412618e8d86a08f 0x412e591897911a1 0x25324dec9bd05dd 0x1c6c4a7504d9536)) (q (w 0x6a479449499292 0x414638d8962a09f 0x3cca61fc297187d 0xba444d4f3385ca) (w 0x366612c8d989137 0x1682566c5eb1599 0x8347d245a1846a 0x3ce61068f389f4b))) (q (q (w 0x12280bc201202d 0x81c0a44049840a 0xeee1dd86ee8293 0x2b3271cc0fb1c71) (w 0xf3c53d4acd8e0e 0xda610e836894f7 0x132280dc2052035 0x60c639505389c6)) (q (w 0x415621b847a98e7 0x255282bc18311a9 0x60c46d50598d26 0x225e1038896a0b7) (w 0x22482ec2011c65 0x23cc457895111b6 0x2c9659288b2a0bf 0x225a830c1ff1645)))) (q (q (q (w 0x3c2a44bcb2503fe 0x10dc5ff50638f62 0x419e4f28c20a0cb 0x1342834c2990761) (w 0x36ba835c68b05f2 0x1f844f283af17a2 0x2df455b8b56a0db 0x142c2dc506f8a16)) (q (w 0x41ce0bd83aea0e3 0x5ec74a507587ae 0x31ae63584349d2b 0x110260dc5671835) (w 0x10d226fc80f09be 0x21e45c1480f992a 0x1f040018264a0ef 0x9cc001c7b5136e))) (q (q (w 0xbcc165836104e7 0xa844d88b770762 0x1eb43f187d120f3 0x1d9283dc18d0f52) (w 0xd245bb507d93ee 0x231c1098898a0ff 0xeb2109c897164a 0x279c77148978532)) (q (w 0x2c960c185cb0076 0x3e4a840c1831dc5 0x17fa841c09720f6 0x40ac4705085841e) (w 0x8844505029a052 0x245411188b68443 0x422629e86f2a10f 0x2fb2845c4991c15))))))) (q (q (q (q (q (q (w 0x382a846c5c918da 0x3aba847c49917f2 0x8d47a4509189c2 0x1d9e34887669e93) (w 0x267a3e6c7cd0835 0x35ac36550938ff6 0x211439890929ad7 0x1cc618d860f1ad6)) (q (w 0x1ccc365877b133d 0x22e2849c31b0e5e 0x8d40b542218442 0x402447050958222) (w 0xbcc31b84cca013 0x3d1e15b8f468c6f 0x76284bc5030de5 0x8444635099846a))) (q (q (w 0x238a804d009043a 0x16f284dc9270422 0x844475509d8bd2 0x312c728492f925e) (w 0x320c41d811f13ca 0x34aa728c4e10076 0x21dc21a4d2b80ca 0x17241e7887490ef)) (q (w 0x10bc25c866ca13f 0x40ea850cae1099e 0x1b4a81dca8505ae 0xde470150a38eba) (w 0x42961858cce9c07 0x1bd2853c37b0801 0x2252854c1010206 0x17e2855c2250446)))) (q (q (q (w 0x47c7de50ad90f2 0x1f8c1e78f8aa15f 0x2c142008762a163 0x42d61a48ee8a167) (w 0x186285bc48d1579 0x146455c50b9847e 0x2e9272fc00b1cbe 0x425a85dc42f0d56)) (q (w 0x17c26950978e0e 0x2a8c75c8a9ea17b 0x42fe24a85b89d73 0x16fa860c9dd199d) (w 0x27fa861c495035e 0x35024ffc99f0636 0x14345444d41815a 0x42fe85f8b069513))) (q (q (w 0x238c4679075122d 0x2c1c24f85b8a18b 0x3407d8e5aa18f 0x43262468ab69cb7) (w 0x2f82540ca810b79 0x12746bb4be1823e 0x9b2865cd1913ea 0x11ec52282fb004e)) (q (w 0x433632d86d50c92 0xe92621c6931885 0x1d0c1bf81650526 0x197c6cf847b0e96) (w 0x222a0b2c61b088a 0x3b0a6cfc9f5096e 0x433e11c8159142e 0x227447e84e51b95))))) (q (q (q (q (w 0x243448989011216 0x434e5628614a1a3 0xec26acc1371ab1 0xc9c3b550d59fb2) (w 0x31de0d48c76a1af 0x34c06c82dd00fd 0x43661f08a9a80ff 0x27f286dca9b1219)) (q (w 0x2b2437850dd9cd6 0x23f286fc74715d2 0x438648588c914a2 0x240444e8e8f1219) (w 0x439632c8cbca1c7 0x247c49090d91249 0xa1478250e79196 0x43a66b886590c8a))) (q (q (w 0x185a875cac50c31 0x129c26a50ed9bbe 0x8c40fe90d0a1df 0x435e1f090d6a1a3) (w 0x372e44e8dcb11f9 0x3932878c3cf0ed5 0x472879cb570c46 0x2e7447e50f581f2)) (q (w 0x244a5cec913121a 0x3c7446450f787ae 0x254278ec9131216 0x43e64b289431dc6) (w 0x128282dd05b12a1 0x29f41d844a1896e 0x4136826894a94fb 0x222451490f90b5a)))) (q (q (q (w 0x209413d8772a1f3 0x13fc6678dd70586 0x1dce20c87550a46 0xbe017802b0ac5) (w 0x25bc4a58f931279 0x106c6ed87f10542 0x262e349898a904b 0x24ac4988927126a)) (q (w 0x23ba87dc933119a 0x238c47688c71316 0x3c43b9498b91ce 0x43e61d890f9075e) (w 0x43f6480808b1139 0x1ea44448a3b14e1 0x16b2538c96f0fe2 0x1c6c49d50ff831a))) (q (q (w 0x20c487f493b9282 0x2524881c9792203 0x157408f84f711e2 0x11c473a86630cb6) (w 0x170c0fe8b0d1bbe 0x198c48e49498c36 0x24766ef8c95161a 0x1fe44e988c5120d)) (q (w 0x1fa43f948c5999e 0x36ec46284190616 0x23fa462c8ff079e 0x20dc3fd9105999e) (w 0x275a883c4810b56 0x255449888a909c6 0x23a2883d1072213 0x3be681888bf1df2)))))) (q (q (q (q (q (w 0x241a818d09b1271 0x844498509b965a 0x844495510b92aa 0x426e84d88dca21b) (w 0xd7c887c0e9136d 0x25e41d7827b0642 0x1ec43bf8ccf0832 0xf3c81b88910ff6)) (q (w 0x24fc49b8927031a 0x27b454d511191c6 0x3c8447483cf1702 0x24b44ab894712aa) (w 0x443688688e6a227 0x3d8a88ad10b11d9 0x1fc43f989e51112 0xe4c7ec8a7d199a))) (q (q (w 0xf3c4a088bb1bbe 0x249c2c185850b02 0x24e449e8943126e 0x279477151178b86) (w 0x23d419988a0a233 0x23344708e31176a 0x38c639e830b199e 0x38c446d8dbf1269)) (q (w 0x20dc3fd87b10efe 0x446e185873d1dc6 0x2ed447a83331149 0x3c241e78a71104a) (w 0xc2c47389511256 0x23d419988a8a23b 0xf3c5388825176a 0x446c47689651262)))) (q (q (q (w 0x377c185911d0e7a 0x20962e185811ef6 0x377c45d8215119d 0x24e449385850b02) (w 0x279444390da94e3 0x398e18d8e62a1b7 0x43ea88dd0db1dc5 0x1cf479e511d9bbe)) (q (w 0x80c468511f8902 0x448651d911f11ce 0x233445c81ff11c1 0x44861509120a247) (w 0x4484476820311a9 0x84c19988f52246 0x16142c08f7b1bbe 0xa8447a42138b86))) (q (q (w 0x6347bd8f3d0666 0x3c844748e93079e 0x256c4a38955125a 0x84e53885c30426) (w 0x3cf2890c2091161 0x1204892c18307ae 0x22d411188fea24f 0x24c411188c0a253)) (q (w 0x24cc2708610a257 0x1a6c64f461189f2 0x2fb43ab827b0a46 0x148e1e78dd7199a) (w 0x24cc54d86930755 0x12042d586110a46 0x279442287fb1dc6 0x20f4444883b1126))))) (q (q (q (q (w 0xf3c82645238c16 0x30dc44746119256 0x253430884e1186f 0x24c47c688e0a09b) (w 0x1fec4f28ccf1256 0x44b630588451076 0x44464a190312221 0x148c5c0909f11c1)) (q (w 0x182c41d89e50902 0xec40758772a25f 0x6344bc90ff079e 0x222489788ed1262) (w 0x1fec3d8877f13ca 0x182c422883b107a 0x138461b8a9a8ee7 0x30de1e7821111de))) (q (q (w 0x13845c089e70c0d 0x120461b893311c2 0x18148268773222a 0x30de7ce82f08ee7) (w 0x3e764a68f8d11dd 0x279424083ab1dc5 0x27b45db43ab9126 0x249448f88cb21ce)) (q (w 0x44be513860aa22b 0x1802898c22b0c35 0x31fc31184bd10f2 0xa8489288c8a267) (w 0x103c47a890b0902 0x449a89ac9050b86 0x44d448051378542 0x120451d8f3ca26b)))) (q (q (q (w 0x254449a905b205e 0x24042e1913512ca 0x44c41d4840f11ea 0x1994676502f8812) (w 0x32cc336868b0da6 0x18041188b63096e 0x44cc5ab85310c36 0x44d6204840f1d86)) (q (w 0x1b4a817d02f2262 0x2d4c71891398d22 0x1fec3d8877f0406 0x3b8c41b88dd1192) (w 0x38c6485873d0902 0x240289dc2a1223d 0x23fc81785c31c62 0x29444f58f0a9c63))) (q (q (w 0x2412528cf09012e 0x18cc1394e319c62 0x25c4d884cd05e6 0x2a2c4638b770cfa) (w 0xf543ea877f1036 0x20dc419912507a6 0x120477182a12276 0x9ce36c890b0e7a)) (q (w 0x101c47a85c31202 0x2942319d02f1c62 0x239c4a588d11da2 0x38c420388f50c66) (w 0xc22319d02f1202 0x158c1998b0d006a 0x23d4040811f115e 0x26946908bb50532)))))))))) (q (q (q (q (q (q (w 0x28ec101911f2276 0x20dc3d888db11e6 0x29462e189651dc6 0x101c47a8edb20bd) (w 0x20dc3d88a51126a 0x25944a8905b1dc6 0x40bc2e189010c66 0x109c17b84108c67)) (q (w 0x2d8c25b868b0da6 0x2d5c298861b0c02 0xea476186332266 0x1c141d24633a05e) (w 0x3dbc3a1874b065e 0x377c62889af0cc6 0x2f3a528c61b0472 0x29442084b77940e))) (q (q (w 0x18cc81789490752 0x18ce319861b047e 0x1aec5608c011e7d 0x94a35dc6d3097a) (w 0x10c42fc4949a13e 0xc2c8604a51885e 0x12f437b86d30eaa 0x14c431285f921be)) (q (w 0x7d4462855f17aa 0x8a411383cf0b86 0xa841ee4c018bfa 0x3002718c94b114a) (w 0xf7444e4c018c66 0x3cfe1e791090542 0x22a43488a9d151d 0x3cfc18583190da6)))) (q (q (q (w 0xf3c2e18e31079e 0x19f45e285aa953b 0x1f8424082a11dd2 0x25525e2c89313ca) (w 0x333c3f88bc51292 0x1aea718c3cf0db2 0x241235dcd5914a2 0x2a7435d830b1c62)) (q (w 0x240431986bf0b86 0x2a76600840f11ea 0x300644e8225120d 0x36ec12e81331fe9) (w 0x1d541c486f70e8e 0x3cfe3f88887082e 0xce479f8bc51215 0x300435d830b067e))) (q (q (w 0x240431985fd0b86 0x7f41e7840f11ea 0x183235dc905153a 0x2a76271808d1d56) (w 0x23fa600c70516e1 0x87c45346bb8d76 0x43ca755d0ab117e 0x25244834f3f9ab2)) (q (w 0x12f4369830b120a 0x23d479f85310bf2 0x1afc1d486d9081e 0x252635d863314a2) (w 0x3e8c483839b2251 0x19b4373882d0e8e 0x31fc34286d30d9e 0x14c42fc84bd096e))))) (q (q (q (q (w 0x294435f83a91e7e 0x23fc4a486bb0c66 0x393235dc9130812 0x15742af863d025e) (w 0x1b4c85288fe9293 0x17e441b84bd0ff6 0x170c27b853121fe 0x3cfc4a48b569e7f)) (q (w 0xea42e188dd118a 0x1aec3198e9314a2 0x441c6678926918b 0x1b4c41b830b0ff6) (w 0x17e446e84bd21fe 0x18945ab887909ee 0x2c3452888c517aa 0x18cc2e186bb1d26))) (q (q (w 0x21d44a048c5920a 0x2ed445649499272 0x241c85888750f52 0x24140c683cf1292) (w 0x22b674988dd11fe 0x27948588ffb1701 0x333c3f887f311ba 0x241474988ff1293)) (q (w 0x17e425e86d30616 0x22b45ea862510f2 0x20c477148ad8b86 0x221c88c89629e7f) (w 0x1a443ab890710ea 0x240418586d3031a 0x170c5ea894911ba 0xc2c4a44963879e)))) (q (q (q (w 0x21e42fc84bd0da6 0x1aec2e189630c4a 0xa847bb49498c66 0x1b4c185833311ea) (w 0x189443c85f9097a 0x24dc43a894f19e6 0x25244a388e71296 0x18cc35d85c3079e)) (q (w 0x1cac1b74949918a 0xccc36986910ea2 0x182c47a84d709b6 0x20ec4438f930c1a) (w 0x3b8c41b89e50f62 0x24b44708931031a 0x170c4a4892b124e 0x231431986bb0db2))) (q (q (w 0x258e35d88dc9293 0x23d43ab83332271 0x3cf44f282a1110e 0x442c0c684811dc6) (w 0x40c446289630b86 0xf3c31986bb1292 0x44344a348c591fe 0x1aec3198949118a)) (q (w 0x188c25e90ac918b 0x1fa441e494998fe 0x138c4eb860d0616 0xf3c47488e31132) (w 0x1dfc50386f28fd3 0x17e444885310a7a 0x170c34884bd0eae 0x1fcc3f08b76940f)))))) (w 0xc2c6678b778fe2 0x1fa40c68a070da6 0x3f4c3cf0b86 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,34458149229023189350547495),(3,220453289410566),(11,1188999232510689289),(17,60452784991338113027678348),(23,118761685377159),(26,15637995687),(29,12987016787981905813536),(33,1581233),(36,4612122900030191558685),(43,1058473471284658290),(57,74962256311735308865028210),(60,76472122120488911333630093),(62,29319845686888028321480733),(63,61661120461090940959932552),(71,1823983689688825871),(76,23575750664013640577925126),(82,127007485730951),(90,113813010899103),(92,927837191354318991),(93,117658348617879),(118,777460801270952862130324717608),(119,25087350714439489479065606),(121,127242468005662085500534803),(122,12987016787981637378080),(130,1099011914909302969),(132,1013431426891849943),(141,12987588745134313431072),(146,86441406191725022686732313),(158,9335146994218279608473),(160,4612203982417885093917),(164,1072082975572320985181528924174),(178,9187519003930834624713),(187,1841989291971141638),(188,309519165923789313519502458912),(201,12987588745134581866528),(207,1094495670428213395),(217,981871590655615111),(218,279803768576604378913216659487),(240,8117274542246028476477),(244,240188175866838093827227697166),(265,23021338346299163685281175832518646995807491285025),(269,702645114417979425),(272,7084234350619175419937),(296,2312459644814704246859858249646127),(297,170161124192878028174679940175939580059680),(298,222104838832168),(305,31131758528153741401669642),(313,40380046847050279263577880144940326959),(316,1621361843598065703),(320,17229111589060411413045254),(343,614090803705735664516096958635),(346,1062978718233223343),(358,386576056749472643801173466243810168381466),(382,11879637135),(410,4464548965583463874585),(414,139104932995265),(418,8855301948225745174700),(419,1008925627905581208),(425,99517816004722),(429,119861331779735),(436,4612122915974116999197),(439,7707625170669437038695704552898632),(440,128150416794022560659816468),(443,1121530463943221474),(450,133055739748507),(451,1581102),(456,1000352270272777440785355505693),(469,1022571117394871315027036971067),(476,1139539913039519931),(477,41210997079242090569428466103955603627),(494,23878683284360327426474001),(506,9335151511563211907253),(507,106115557032093),(508,1139544861915488429),(527,8117409665079062012051),(529,9298276039463032750258),(532,9187577545776375799960),(534,216059672625224),(540,26297235985448724523532298),(547,113812943519879),(554,65894353330339971014918343),(556,8671005662968670707912),(566,124523196739434889154707464),(577,856689267197407851383156326406),(579,309519165923789298674753200160),(580,12175328513094859710491),(592,1053963823470985419),(600,309514329630138465305336471574),(623,1010189902838475293044974428166),(636,309514329630174497402702397472),(657,21924665601663726905742508694022516508416880893984),(660,134154512908402),(672,1121514518809747640),(688,569517707998579937309006938246),(694,4612122915974116933661),(700,36271058496239748084465688),(711,123709622419609),(717,1035948325181448397),(719,118211594018951),(720,123705595469969),(766,1135030266232520860),(767,12987016787981636993041),(772,123709756276893),(776,7707909931336695836263705259753531),(793,41875611089513646519732341033422929979),(795,6775072554536878957512772387422222),(810,13577348635934797078569),(820,5132066197314019215469570044534936),(822,1117025214578606280),(836,8670987641972487217325),(838,1139547611231772898),(848,76473745663680668939780273),(849,37480722275694266527842348),(855,1058458625931436205),(860,9335151511563211866284),(861,41875611089512437483223254212375994427),(870,128655343083563),(892,37783396502000237560561704),(894,1040455772629491847),(901,132506721837201),(905,9335169527061703000269),(906,1135041812513841332),(914,1751966233396035670),(920,299615645240530850851462701088),(922,7708187196958688130282974519984208),(923,1020099166546597742856454406176),(926,711654509138894875),(928,131957033476281),(947,1139544860908814445),(948,213856219643910),(949,37783101309053563100954672),(950,216055242899462),(951,68612701957576669935296554),(952,213308745809960),(953,21925134043909900487850247135544708002255414616123),(954,222652312666118),(955,224851335921670),(956,224853617901608),(957,3023169),(958,3514655),(959,3547451),(960,37782916774058281973399612),(962,3219725),(963,3318029),(964,3350797),(965,73450914556265487358607560),(966,3481873),(967,3514641),(968,3547409),(969,218256548134952),(971,2351385),(972,3449113),(973,3547417),(974,1121529912375025817),(976,3416349),(977,3514653),(978,3547421),(979,3023135),(983,1121530462063755417),(984,3547423),(985,1801505829297111126),(986,216057524879400),(987,1765477032278147158),(988,139104396075240),(989,1837534626316075094),(990,990912328437547147),(991,3186983),(994,3350823),(997,3350827),(998,19647258394225192691089440),(1000,3481903),(1002,3547439),(1003,3186995),(1005,4427745561524495081490),(1006,3187015),(1008,3383611),(1009,3416379),(1012,188590986498644107354429158669050936175669356467281952),(1013,37478951172067865624117276),(1014,3350845),(1015,26296350451642499535708185),(1021,3547457),(1022,3219811),(1023,86744375574962615928217629),(1024,218258695880776),(1025,3318087),(1026,222656742391880),(1027,224306009833544),(1028,3579064710499651502097),(1030,123709555318987),(1031,9298244509318174638284),(1032,950357939344203914),(1033,1139547609218121885),(1036,3023183),(1037,3481935),(1038,2744623),(1041,34457559077345613054541842),(1042,188590803732888193926174913218836031090370024395202592),(1044,2892119),(1046,129206173704365),(1047,34155733486843123370377230),(1048,2842911),(1050,3514715),(1052,927828394320977935),(1056,3023201),(1057,11585118278274758623261),(1059,11806208973589243494429),(1063,36271648864107700828045351),(1064,36271648864101102147436584),(1065,34156139382775536758947882),(1066,2973999),(1067,2974043),(1070,111526358554691710335696904),(1071,7707625169460437423097580949741640),(1072,132505983885488),(1075,129206509461594),(1076,34156139261156903793066016),(1079,9335174031207529119901),(1081,132504104632497),(1082,37783396411922745173442592),(1083,9335169526511208923336),(1084,133605831188693),(1085,133605831123122),(1086,3449209),(1087,1139543212782157992),(1089,24181431311140196295327758),(1090,23879015370781403396653070),(1092,3416445),(1093,8634116677871190270156),(1097,3383659),(1099,1414224295265525810),(1101,1080969473349263407),(1105,5801308950768048777645503533146144),(1109,1080977169931051089),(1110,23021360656574428606888106882423547635589266251835),(1122,2810224689523245672123223855847414396630310971),(1138,12322934001327489499150),(1144,136354878177310),(1147,12322934001327489499206),(1149,1080959577744744497),(1166,623994626214553097877681578042),(1172,911186135677808726171221499951),(1175,8486367051903113371681),(1181,136354878570574),(1186,136354475982944),(1188,623995230714383416589069009102),(1201,41875611089512437483223254212375175198),(1203,827018908498896205596313862214),(1205,9150422813660022513722),(1206,11142049619144025038865),(1207,3383583),(1208,2629919),(1209,5801393130689613225708247631265823),(1210,1058466873409683663),(1211,1292568831210160160),(1212,10551947470165694996502),(1213,113813010899089),(1214,1292568830941724704),(1215,8264979067335235330075),(1216,1094503917638443206),(1217,1094492921112117382),(1218,119311441690777),(1219,3383599),(1220,12986944725439260139551),(1221,4868357726708844398926162876129310),(1222,279803768724178316658479456278),(1223,2892091),(1224,95668787273871),(1225,106692315775975040330727453),(1226,113812742267015),(1227,1139543212648267957),(1228,954876934080757899),(1229,15089576277628300705802),(1230,9039999100585275711690),(1231,11806425149669892284448),(1232,14206428078128464511811598),(1233,968386083359498375),(1234,10551947470165694996494),(1235,86441775180659589822799886),(1236,2031703),(1237,2031830),(1238,1884281),(1239,2031846),(1240,11142315338119512449038),(1241,7600923336362504347663),(1242,1094477525801844870),(1243,4206091864026900660242),(1244,11806479192865622130736),(1245,109962371203209),(1246,14508844018487257410519054),(1247,102266997989522),(1248,139104596893867),(1249,1445688469694529562),(1250,1121523864993988761),(1251,1139547611231568050),(1252,19647258394216945615552526),(1253,106115288629401),(1254,123708548317337),(1255,3121505),(1256,14462787817083144306712),(1257,3514721),(1258,2892097),(1259,309514329630138468605683433504),(1260,139101174472872),(1261,1292586425543950368),(1262,3121473),(1263,120407060603014),(1264,842259452384133254),(1265,102814874558598),(1266,3383643),(1267,2892123),(1268,2842939),(1269,2580767),(1270,3121499),(1271,13356005721448725102634),(1272,87421711769734),(1273,240185758052290522645981888529),(1274,127008023109834),(1275,139103322218696),(1276,990912328437964954),(1277,1139531116141191322),(1278,1094495120471548102),(1279,34154552733070276633559054),(1280,113810124980367),(1281,8080642265626245783698),(1282,120407194820742),(1283,41875611079609823973994345138754117658),(1284,963857192078991494),(1285,15101272217),(1286,139103053766856),(1287,128105185640615),(1288,37783359374302366711218200),(1289,213310893555784),(1290,990912324880752787),(1291,1139547611231617208),(1292,1589797059895312398),(1293,1302586),(1294,1589806406616612896),(1295,1139547611231699122),(1296,73450951463264431780536494),(1297,19647258394225192422604814),(1298,3383631),(1299,2892111),(1300,3416411),(1301,118211393167502),(1302,1139547611231748312),(1303,2744607),(1304,24181431293125797785845777),(1305,139104395829424),(1306,7637843854910089724038),(1307,65288783476248604570755208),(1308,990912328639307915),(1309,1134992872366907451),(1310,19647110820264355939139598),(1311,66196252509633430609363084),(1312,14508844000472858901004302),(1313,118211795427475),(1314,16174620839),(1315,132505715417264),(1316,3481969),(1317,1135030266030686301),(1318,129206173802669),(1319,127007485706375),(1320,1135030266232520905),(1321,11806208971939372072977),(1322,19647110820272602746191886),(1323,118211392684167),(1324,136352328261805),(1325,8634062630277010899082),(1326,7084382987553988771984),(1327,932332543839166602),(1328,37783211921949166198521888),(1329,3121515),(1330,986406530055766216),(1331,128105185681579),(1332,1855518784631537696),(1333,101716906614956),(1334,1918659564040838266886),(1335,32340684347767820887670790),(1336,547235089522879973916045590561),(1337,11142315338119445266446),(1338,113810930253963),(1339,19647258394225192691040270),(1340,113809588076679),(1341,37782916774043986778587184),(1342,19647258443769736394440730),(1343,990912328639144095),(1344,66499000725604620498452614),(1345,3121467),(1346,1139543212648317098),(1347,1139531116342493384),(1348,990912328974688403),(1349,3481963),(1350,139104060407989),(1351,109411771653779054783848495),(1352,3416427),(1353,103916332540050),(1354,87421443301514),(1355,139102985756733),(1356,132506990731465),(1357,14020088508102268911676),(1358,29319845682389375690997777),(1359,8302003222551797006486),(1360,116008879734918),(1361,1013428127551529110),(1362,1094495120404332698),(1363,13577366650333239574576),(1364,7969961830324536705174),(1365,133605830836307),(1366,7084252354570109820987),(1367,118211594215559),(1368,121510599164104),(1369,118211393175753),(1370,9150666051479267508390),(1371,123709622509772),(1372,968389382498336903),(1373,123709823377565),(1374,136904298930380),(1375,119311240364231),(1376,8154433776310325674119),(1377,9298280542513307254996),(1378,123709890977992),(1379,111230362855936439955882032),(1380,864792845294567576),(1381,9187577558973267247304),(1382,76473524289237686672859340),(1383,9335151511563212128460),(1384,136905573728361),(1385,139104060407869),(1386,1139543212648243404),(1387,977398780709625990),(1388,29319845722916825407553568),(1389,1040455772025503878),(1390,1094495120471548054),(1391,1139539913039519898),(1392,1053962173465329862),(1393,1094498968963555482),(1394,129207314800838),(1395,1121530462063894697),(1396,136905573990569),(1397,118211594494102),(1398,79167991570447),(1399,95667175546895),(1400,8154384215269987958920),(1401,309514329630174494103362068497),(1402,120410617782426),(1403,1135039612953886924),(1404,27808651491856696322809878),(1405,309504657042854804172140847118),(1406,123709823656081),(1407,1099011915513651410),(1408,1292566082363932698),(1409,1121520016703504534),(1410,139104597278893),(1411,8634067138824709456076),(1412,130304812941480),(1413,11806479192865420607517),(1414,1135039612953886941),(1415,13356005721448725102666),(1416,129758144315435),(1417,136905372786864),(1418,1058472917434515565),(1419,12986944727638752886807),(1420,104576031414278396255133725),(1421,32342381650910976496230442),(1422,1292586425275514912),(1423,29319698112917294823981070),(1424,1842040971433844776),(1425,10551803340134145040406),(1426,279806791223248854758038175773),(1427,1040449725517127830),(1428,12765709902292852490266),(1429,13892804747),(1430,105559626096671),(1431,1562802403186245664),(1432,29319845736440270149648410),(1433,1139539913509396685),(1434,1139539913509298381),(1435,1589814654229102662),(1436,29319698112943136233275424),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1439,12987052816778052313120),(1440,1873550777474809888),(1441,8670987639222433071242),(1442,37783211917454912755327005),(1443,8966176068551625236614),(1444,6862999541770848927915),(1445,29319845736439718850330655),(1446,8707921672960638042284),(1447,118761685926023),(1448,13893189767),(1449,4612172457219889520669),(1450,1062946274519146513),(1451,8486475169637500305608),(1452,1121523863249158325),(1453,111225344855148633803726895),(1454,75264635363109005894017224),(1455,136904298954967),(1456,1562802403186180128),(1457,130307229155533),(1458,1121523315976634537),(1459,1121498023584923801),(1460,8265069165717538734161),(1461,8560329705974331457736),(1462,36271648864101102483046444),(1463,9298240006267967209642),(1464,1121530463808970968),(1465,1035945575932559435),(1466,1139547611231781084),(1467,794830952076856124832513220634),(1468,15680241426592126591024),(1469,1058472370632253645),(1470,1058469622188753101),(1471,114857140314817161924935740),(1472,12765561280205473407007),(1473,9298276039463033012434),(1474,123709555220639),(1475,75264118786712700272099528),(1476,13355924648408021327914),(1477,1121528814004240556),(1478,29319845686895725909377038),(1479,240188175867049786649616834577),(1480,1121530461929537689),(1481,986403780672577675),(1482,73752592536779443454320793),(1483,9187573055923462799573),(1484,69521536631065378811396296),(1485,8707921672962785788108),(1486,623994322211665750065668292640),(1487,1139544312227045589),(1488,129758144512075),(1489,132503232192657),(1490,1139544861982859464),(1491,851282595832750218),(1492,972895731106341011),(1493,98416425255046),(1494,1040450275608510671),(1495,7969961829223145488518),(1496,1135039612953886861),(1497,136905372827879),(1498,10551893412126692425745),(1499,104576695564619044209549341),(1500,15680295474736128606282),(1501,1292595222710714416),(1502,1630427866926506058),(1503,616566985867709920896671514656),(1504,1562817797959680060),(1505,9003105606939157643476),(1506,8377236837509392865375709563412527),(1507,123709823361169),(1508,123708816728209),(1509,1053937981860438159),(1510,616559428347343398083389521968),(1511,1032515441575152628765896966170),(1512,134156726722611),(1513,34155069322960886986653713),(1514,9298280541963685781725),(1515,1139540462862344379),(1516,626470506182420867191395434640),(1517,571994494771515382989143064714),(1518,1062978720179241074),(1519,1121520016971981005),(1520,1040449725516537879),(1521,9187573055923462873301),(1522,1950094376806318112),(1523,74054491540395679445123098),(1524,309519165923766794971811274812),(1525,6862891406993494630427),(1526,14020088509750865256508),(1527,4612208486017445355549),(1528,60147454136610015368790030),(1529,940939013525403965817992208413),(1530,1292568831210225696),(1531,1139544860908806301),(1532,9298240006267967611082),(1533,76171292834334579537576138),(1534,1116998273120755879),(1535,118761685827607),(1536,9187573055923462799541),(1537,87420973490319),(1538,76473450479738995181469900),(1539,8670960626971927077021),(1540,113813010661514),(1541,9335174031209609765079),(1542,869298643810885777),(1543,111225787599529900205940815),(1544,103916265373864),(1545,76473745650166570851860680),(1546,120960977551387),(1547,1022604971449958754996294475818),(1548,9335174027361318961352),(1549,118207567044691),(1550,136903694131257),(1551,34155991687204313848217632),(1552,12765709898993713274909),(1553,1121528814205984944),(1554,544757697290793403921059741836),(1555,118211594076231),(1556,12322888959833724805134),(1557,1062978719844114637),(1558,1630433372470599754),(1559,29319845722916825407553565),(1560,282279648581410686116397965330),(1561,12765628834750780817487),(1562,827042477460455760500823244872),(1563,91282459710525253729247246),(1564,972895731106177177),(1565,139103053611165),(1566,2744641),(1567,128103306305670),(1568,11806353092076122865689),(1569,15385147571206445949020),(1570,8377170021389043374715695199281226),(1571,8929206035155875692742),(1572,1085494518957662409),(1573,1558361475721682970),(1574,69823804983961881857605799),(1575,1121523315976626377),(1576,8966203116541158547657),(1577,9335137998014275797193),(1578,968386083359547545),(1579,132506721984657),(1580,76171477315286115515269330),(1581,1094504467595583690),(1582,1139544311555875029),(1583,1139544311555596466),(1584,123624987840968476690931730),(1585,972895730300936330),(1586,1085496717980950733),(1587,7564079388915934544008),(1588,8892371099301170544844),(1589,8523368657785053659340),(1590,1715924790516842528),(1591,37783211944482009621430304),(1592,120410415939723),(1593,29319808829438023770046493),(1594,8966104026352293486731),(1595,1058466873409265803),(1596,1094498968695120058),(1597,127008761258150),(1598,29319845722916825340444701),(1599,73450951463264434129682638),(1600,1040450275608019079),(1601,29319845686869884500394006),(1602,9335137988668561154249),(1603,101716906573991),(1604,5132051339918259620950751416254652),(1605,118207768879242),(1606,8929215044004330766538),(1607,777500098112323837167787278395),(1608,1044962122310992040),(1609,8929264583050610270409),(1610,1135039612953878729),(1611,264948790484262715057731133471),(1612,120960977158219),(1613,1139514622124392616),(1614,139100906021032),(1615,36272091640008663774887976),(1616,121510733349021),(1617,136904768422005),(1618,32038452888361113923944458),(1619,1040450275608092807),(1620,37782916796570231252451357),(1621,1139544862318362829),(1622,1121523315238314134),(1623,9187523510829668040878),(1624,1058466323184050376),(1625,132506923630797),(1626,1085496717980852429),(1627,1121528812594897041),(1628,136903762043084),(1629,1121523315976560841),(1630,8560329705974532849870),(1631,136903761952921),(1632,9298280542513307295960),(1633,76171514204273961841959128),(1634,9298280542513911234761),(1635,69521389061617488005529800),(1636,1139539913106604205),(1637,1121523865061171353),(1638,11806479192865622130720),(1639,11806479192865622065184),(1640,616564265785070719723181228206),(1641,19109254895859496708051656836041007114),(1642,162179173138438),(1643,616564265785070719723181252782),(1644,1139539913106481325),(1645,1139547609687875765),(1646,32039854976035745423245318),(1647,127006881423459),(1648,9187519004480590217388),(1649,616566986089566322167060824244),(1650,1139540462862180509),(1651,1139539913106366621),(1652,9335174030111171870889),(1653,1139547611365474472),(1654,7084346957107501006992),(1655,8966135553747701547142),(1656,9335174031210750632136),(1657,616566985867709920896671506464),(1658,34155991763780352531103776),(1659,130306826453197),(1660,1139541011611418792),(1661,118211594469399),(1662,1121529911972421813),(1663,102266595254418),(1664,53199119357155448965939336),(1665,5132066197314388150353245138157755),(1666,117657944973335),(1667,76473745663681218024734920),(1668,76473745663681217957617864),(1669,9187573052624927908041),(1670,75264598474127207284015278),(1671,1085497818096500936),(1672,1044962122311327951),(1673,1035947225669820618),(1674,1058466323519676623),(1675,1058462474557808840),(1676,118761685901447),(1677,9335174029561080512725),(1678,134704336044232),(1679,113809252556943),(1680,264946977058585753522872246294),(1681,74961665925842512922214550),(1682,34156139337730741036646417),(1683,986399382491603098),(1684,76473708765686172778922184),(1685,13892935819),(1686,129207784562827),(1687,127007486197961),(1688,123705796829337),(1689,179775788908616),(1690,8265136760399987286172),(1691,1842034374364004401),(1692,4206114382025037512722),(1693,13892698187),(1694,1121531013698519208),(1695,121510599155912),(1696,129206509101195),(1697,1058464123824783505),(1698,1121529913046376658),(1699,1121529913046393045),(1700,1094495119531794579),(1701,129206509478030),(1702,1135039612953886923),(1703,9187564043225576104141),(1704,129206509478086),(1705,9298280541963685560521),(1706,9298280541963685626060),(1707,131955220553809),(1708,1094493471136538771),(1709,102266997989527),(1710,132506721919145),(1711,1117015867454570701),(1712,1053962174002225353),(1713,1013431426757615773),(1714,121510196502728),(1715,9335174016365196017848),(1716,133605830336563),(1717,34155991763778153507848224),(1718,34156139369260888915304480),(1719,1040445326933483655),(1720,9187564043226314031272),(1721,1044962121035858055),(1722,1089990971155439762),(1723,8523368657784717525126),(1724,9150666051479267909830),(1725,134702590951592),(1726,1121523315305160857),(1727,968389380283891879),(1728,113809185431571),(1729,8966086009753687195827),(1730,34155991763780352463994912),(1731,34155991763778151360233489),(1732,5903674262249538740366),(1733,986402131471908998),(1734,8966090515553747280019),(1735,1094503917571063974),(1736,1562782060006162458),(1737,972895731106570441),(1738,8966104026902922125513),(1739,1139547609419415733),(1740,9298280542513239957673),(1741,134705007132872),(1742,139104932864160),(1743,8634116679520659103951),(1744,1085495068377907400),(1745,117658348617751),(1746,1121523315305357481),(1747,9335174030110165246157),(1748,106114953126033),(1749,113809856585862),(1750,7453326875124634099821),(1751,12765561280206010277917),(1752,79172421296209),(1753,134155586912370),(1754,120410953375858),(1755,16644694215),(1756,128651249983597),(1757,136349642924089),(1758,1116980128896524377),(1759,11806208973588706623517),(1760,1094503917571096746),(1761,138548934615101),(1762,1099011914909573335),(1763,14020088505352482938909),(1764,113260301246479),(1765,460557220555862572927285731360),(1766,119853948723275),(1767,1094495120471548039),(1768,103916399558813),(1769,1842004685268148230),(1770,11806479192865420779552),(1771,114859759342597481028821024),(1772,1747432393037717551),(1773,37781330205425513064038426),(1774,1824007878944710662),(1775,123709890822301),(1776,123709555277981),(1777,29319808829428677921341469),(1778,11806208973589042167833),(1779,1819489987075645487),(1780,1058459725644292241),(1781,1013431425951080509),(1782,133605831155925),(1783,1433630),(1784,990912328102273181),(1785,1433664),(1786,623965304708416006500263616559),(1787,1302574),(1788,113809185431598),(1789,1094503917571219669),(1790,932356186829086859),(1791,981904030141407378),(1792,124259378307186),(1793,139102986346675),(1794,524318),(1795,6509830161),(1796,1040430481714544807),(1797,120960977551507),(1798,1139544860908757149),(1799,1581086),(1800,9187564045425740357849),(1801,1121528814138876109),(1802,1044962122311000233),(1803,1085466478122492076),(1804,29319845736440270149992480),(1805,34155733468823776722681870),(1806,1058466323049701515),(1807,7342524800849396482188),(1808,8596975459854200217740),(1809,995413729243398294),(1810,129207784546474),(1811,73450914551754191149842636),(1812,1121529913046163637),(1813,132506990387373),(1814,9150670554528803823816),(1815,716150963417391185),(1816,22199165609065088373578709731807090479049883377696),(1817,10551947455322220896270),(1818,1040448076048335047),(1819,76473081472792229632860314),(1820,10403111055),(1821,123709488201888),(1822,8634121186418619629703),(1823,309519165923766777377276010522),(1824,1121530463204679852),(1825,1139531116342476954),(1826,132506990272685),(1827,1135037413930401963),(1828,8523382168583801094294),(1829,19647258443765338347929626),(1830,1094498968359354514),(1831,8486470663288824971407),(1832,2564878374896912682507427878859171073934745626),(1833,1094498968963571890),(1834,1094498968963571893),(1835,18438037404183536125165574),(1836,8966135553749580988562),(1837,579422437386256546727319494803),(1838,11806208973588706598929),(1839,8929206034605582499975),(1840,8523413693780588871814),(1841,279807093823562070999276314638),(1842,1040450824424702118),(1843,986406529988247702),(1844,1040455773166624934),(1845,1040449725651321031),(1846,8523413693780991524998),(1847,76473561110659443088392348),(1848,12323478996806590398478),(1849,127008023109774),(1850,128107534688406),(1851,127008760782983),(1852,1040450275608436886),(1853,119311173255368),(1854,1139531115805270173),(1855,1089992620221554834),(1856,1121528813870399654),(1857,121509928083598),(1858,1040450824827379878),(1859,1139531665762648237),(1860,1884247),(1861,9335092956520846581959),(1862,136905372827849),(1863,13577312602188029632529),(1864,136903762042976),(1865,1008911880251637793),(1866,279798327746243231345021263889),(1867,1094503917638443174),(1868,12987070831177165439005),(1869,1085496717980573866),(1870,995415378779332754),(1871,131945757810735),(1872,1139539913509134509),(1873,1121523314097201318),(1874,102816350888050),(1875,9298140900131283918875),(1876,8265123232005697019962),(1877,1008889889078911009),(1878,747746613255447441372409577512),(1879,12322906976431257542726),(1880,12322906976431257542670),(1881,1094495120404078731),(1882,73450730012249808406995078),(1883,138544975421531),(1884,8302003220902327795859),(1885,75264635255001721095913624),(1886,1139547611231781052),(1887,124258908258418),(1888,1855536378965327904),(1889,1135028616763613340),(1890,8633787863964255625246),(1891,7969961829221736317074),(1892,130304208887976),(1893,132503232192687),(1894,1085496717980590253),(1895,1058466873409249419),(1896,15101263905),(1897,133605831221461),(1898,1085494518957547689),(1899,1085466478122467473),(1900,65289410570967669760229521),(1901,123709555220625),(1902,7490215850328657715346),(1903,1139547610761617589),(1904,1085497268139139241),(1905,12765628834750780792858),(1906,990912328639144093),(1907,9187460452737296728210),(1908,11585037196439035723823),(1909,13355929156955920621615),(1910,1094503917571219657),(1911,1121523315976298665),(1912,116010960453811),(1913,1139547611231772903),(1914,8892398125847945208020),(1915,1121524415823773900),(1916,1008893188151312417),(1917,129207314800782),(1918,8597218685024632193230),(1919,15828256725347812728861),(1920,123708749643929),(1921,8634058125027780444298),(1922,136905372336297),(1923,1139547611231748280),(1924,981870484633411611),(1925,86446239585456102966550542),(1926,1139544311152943261),(1927,119311374581913),(1928,71335294367430789385797746),(1929,1013429223908679833),(1930,1139539913106628796),(1931,1884374),(1932,12987642788329841491997),(1933,1982694),(1934,623994323982787374919075618842),(1935,136354543116492),(1936,8265123242997524987979),(1937,225322920576877649162462814222),(1938,24181431311148993462222862),(1939,264946673646399610962649014289),(1940,1094495120403939478),(1941,1094502817254269129),(1942,1094502817254269082),(1943,1139544311555645621),(1944,11806425149670160719904),(1945,138554573168781),(1946,23878056036510077672480790),(1947,41875225666782005104206695762565955729),(1948,2398328957001978265617),(1949,123708548309145),(1950,27808651491857247890653210),(1951,10588913034053053702170),(1952,6936696433977169379421),(1953,9335174025712856735933),(1954,1837537373954220104),(1955,1058470171944280203),(1956,56825306493165181198278795),(1957,1094495670428459155),(1958,106390084321065885076029457),(1959,30830781564451929039388678),(1960,129207314800775),(1961,1751932692720738310),(1962,1121530463808970936),(1963,1121530462734844057),(1964,9187573052624927580329),(1965,1139539912234213546),(1966,1085496716705767594),(1967,48663876447975390342250552),(1968,8966135553199758000274),(1969,7708172341677700124820318760296474),(1970,15200626076827052007456),(1971,18136064199188363872485390),(1972,1121529912375124149),(1973,1441249191900184608),(1974,12765583798204147130397),(1975,136905372541104),(1976,66498926925102680015872140),(1977,5132046387855317505098096957554844),(1978,1139547611231649980),(1980,13356510121307851415599),(1981,132505983983792),(1982,136904298823840),(1983,136904298463389),(1984,1139543212782420168),(1985,1139544311153205436),(1986,139104396075184),(1987,123709823377553),(1988,1292559484488859662),(1989,8458542304514273450104985848602655),(1990,104576031414278396255363103),(1991,132506654941360),(1992,8855491110951476633678),(1993,86441553765684210439553055),(1994,1085495617529675945),(1995,1121520017038999712),(1996,123709823328401),(1997,66497856833787026402869393),(1998,7018307999974621793804271076630587),(1999,132506654736553),(2000,842271545871089778),(2002,2398346971400487747601),(2003,1982551),(2004,9187573048225874731192),(2005,1121529913650340019),(2006,1121528813870096557),(2007,128648968003659),(2008,136904834941030),(2009,102816485367922),(2010,14942272553111431372815),(2011,9150593986187239162008),(2012,75264635291046463315312792),(2013,136905372278929),(2014,10551893420373096783894),(2015,1139547609419391129),(2016,76473745663672971553325268),(2017,9335174031209408135340),(2018,8707921672962383143112),(2019,139104395591853),(2020,3172948079714691530758),(2021,1062978719373934731),(2022,279807093454708262015361998880),(2023,34156139369260889183739936),(2024,34230785256878919311625955396861419546),(2025,279803768724178326555694850080),(2026,264946977058585738679398146062),(2027,15975290212992829071374),(2028,8043708243427744768027),(2029,1059696320886729280101571313679),(2030,1121528813870317752),(2031,66497856833787026402918545),(2032,707149264137044102),(2033,8707655931444491026493),(2034,102260688543771),(2035,66498483964537087903039633),(2036,76472675437228434505547921),(2037,9187564034979037544632),(2038,76472675473257231524511897),(2039,626468994619191869697254850716),(2040,9335174031210683146397),(2041,76473745663677916805136541),(2043,132506654679185),(2044,5903665248452677296264),(2046,85768417058849),(2047,1121530463137374361),(2048,75263491412736369298186390),(2049,7600761173241754034209),(2050,9335110971468507898056),(2051,1121529913448792245),(2052,864778000343506977),(2053,1139547611097522381),(2054,32342344752912628957028366),(2055,1562817797959811164),(2056,1884275),(2057,309517351944682983435171766286),(2058,32342344752912630030786589),(2059,34156102417216046910119953),(2060,5801348558803643731001742065000480),(2061,3579078221848289452046),(2062,74962256293718159831400582),(2063,8855491099955487432747),(2064,7600896314764337471503),(2065,10551974491763392094230),(2066,15200680128819680215100),(2067,8855301930079440609313),(2068,864778000075071521),(2069,711652310518341665),(2070,711654513232846881),(2072,8265069192108837552161),(2073,7600761203479598972961),(2074,8855139800492855271457),(2075,940910601039015841510602686524),(2076,465519862336850895076083253388),(2077,76473450479738993235148974),(2078,1067474072664383642),(2079,1058470170803527819),(2080,5801308950768048777592174132060182),(2081,1040450275608436759),(2082,72846414748459278966317232),(2083,8043618171433854951451),(2084,34155991763778151293124625),(2085,86446239585456102966550550),(2086,326709956585018334067782743625183737274427),(2087,8966104026349407748235),(2088,136355146186855),(2089,12322861933837510909966),(2090,1044953874295750727),(2091,8633778846318163615771),(2092,8634085101539662078048),(2094,10551947454772330766350),(2096,10551803339584254976022),(2097,130874263456293725137002510),(2098,118761684787223),(2099,15237573604870793191453),(2100,1414224295265525786),(2101,8707921662516351344815),(2102,8377239354492949303023205873852442),(2103,601709891971112877298493800648),(2104,1094495670428688586),(2105,11584825526706189361181),(2106,11585118260681968443421),(2107,9298276039463033086162),(2108,427444833521999235499864098692319227887630),(2109,5821333838919515698717910129434638),(2110,1139540463197946044),(2111,94907281256061970101428255),(2112,104576031414278396255363101),(2113,2312459644815663563120083462258719),(2114,12987016787981636984849),(2115,7084387477404552478753),(2116,1094496219781808306),(2117,1058466873409659027),(2118,37783211944481459865616416),(2119,76171182131347190535807123),(2120,100949475383920686996774982),(2121,36574175408367542557073440),(2122,55616380669045303061651592),(2123,1139544310817661106),(2124,56825306493165181198278796),(2125,123158188507169),(2126,1139531116342124698),(2128,74962293200719308108980422),(2129,1139543211708489904),(2131,7084401006901038776476),(2132,133605830647955),(2135,10552217697139460145183),(2136,1032515439619671655611617468447),(2137,76473561092630749182853276),(2138,11585361481450796834863),(2139,9187491979034602627275),(2140,123709823656093),(2141,1139544861915750605),(2142,113813078196363),(2143,8634067138824709456011),(2145,990912328303599755),(2146,777488611213829415970521333810),(2147,8117553796213143863435),(2148,8302021240799134081227),(2149,1058472920522350799),(2150,1085494518286459078),(2151,41377150551479012773752150068397547671),(2152,5111761502069540339499423547777089),(2153,123709756735688),(2154,777492238729148972721857060906),(2155,309519165923766788923356061713),(2156,114852565058373786924490781),(2157,12803121319791655878716),(2158,73450766923757856256327884),(2159,75264635376617605148704920),(2160,94909310753730187271462938),(2161,13577884615420161097793),(2162,75264524642109967430238414),(2163,7707939643711617683618049972248634),(2164,1121528813870399662),(2165,123709756604576),(2166,1013428676837245085),(2167,70730204160229230425260170),(2168,309519165923766788923356307504),(2170,954879131560116373),(2171,138542559223837),(2172,1405443559029478059450965584335290548718764295361972862362612031291418),(2173,5111761502069282085085689812615227),(2174,113259361591311),(2175,12765561280206010277919),(2176,10588845479508283187231),(2177,27808651527885493341773846),(2178,11806780967026004721696),(2181,8634085138372831223839),(2183,4206091864026900660247),(2184,2810220604971565293022556490985457727170003003),(2185,326709956706777189055988631770224998973499),(2186,343044507442723926747875334920051576225823),(2187,2810212436034642000418163687688968128768204832),(2188,15237492540627860709402),(2189,594249001736863102085932482586),(2190,343044507442820505720633260806278727860283),(2192,5756068733877083168796),(2193,7084261378817700397089),(2195,309517351981630540618521722909),(2196,105563317608481),(2197,8633941001194523336737),(2198,2609483946356714794969506681243885157214453792),(2199,1508759207657799712),(2200,123709554942109),(2201,623995230714383414939600142492),(2202,2810224689523265964437254589957076358163325084),(2203,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d43f8896f1f25 0x3dde1858333199e 0x3ddc47a82531271 0x1b4c35f830b0666) (w 0x63450389af0e4e 0x1aec36c87e911ba 0xf3c31988c51292 0x1aee108890684a7)) (q (w 0x94e319825312c6 0x1fa627189db1769 0x94e482825311fd 0x2372462c38916fd) (w 0x364487f46bb8d76 0x187c83b4a07831a 0x1f543bf907896ff 0x23d47718097106e))) (q (q (w 0x24040c684071216 0x26bc36c85c30c56 0x13dc8808f929eef 0x21827d1cb5711ea) (w 0x189443c85f90086 0x18cc4b18f7717aa 0x14c45ab4ff584a6 0x25245288e2d0bf2)) (q (w 0x21827fdc6331fea 0x241a817c4b7105a 0x101c7d1505b8c66 0x12f44ce4fa38b86) (w 0x35941d085f90e8e 0x82c5ab88b50a62 0x3fec82d89011f46 0x25241298a5112c6)))) (q (q (q (w 0x1582129c6331fea 0x21822b0c00b01fa 0x94c48246338682 0x15844df42539226) (w 0x14c429e86f30e8e 0x249c1e790368ac3 0x17b42f88e6a92c7 0x2d4c27b88c90aba)) (q (w 0x242c240869317d2 0x170c47f890d079e 0x1d527d1c2531202 0x26ba6b4c3af1ad2) (w 0x3aba7d1c9051f46 0x221c2ae8a25086e 0x13845f48a9b09ee 0x241c486890b1feb))) (q (q (w 0x416e1e785c31ff7 0x237448590db1f19 0x23fc82d89009f1b 0x29243978c0ea0b7) (w 0x253c4a5904d111a 0x251c49b894d0c22 0x94c2e18fa320b6 0x3e8e11f861a8c23)) (q (w 0x20cc5458a8f070d 0x17c463584f70b56 0x12045a988c90bda 0x26bc48686931202) (w 0x184412985c31216 0x9fc39a88508c23 0x181c3628aa708ce 0xeac41d8863110e))))) (q (q (q (q (w 0xf54270862b0d26 0x26bc486890b07a6 0x2a3a7fdcffb120e 0x3fec480505b9516) (w 0x241412985c30c22 0x13dc23e87808c23 0x417e1e788fe9ff7 0x184483bd133135d)) (q (w 0x2fec3488ffaa13f 0x26bc2e18c7f18d6 0x184484f85ed0be2 0x443a7fdd05f04a6) (w 0x3334667897904f6 0x429641e803aa13f 0x3fec855c949135d 0x3e8c8994ffb8c22))) (q (q (w 0x42ac7fd8611135e 0x1d0a308c9050c22 0x3fee2f685f11dee 0x3dfa856c22b1efd) (w 0xe2466690c183fa 0x43ce3738bf8a1b7 0x3f4649f8fd11279 0x258446b901f224d)) (q (w 0x3b44667501f8752 0x2ddc7e8901f0636 0x2f144435101879e 0x235446b91079536) (w 0xf3c88081831fb2 0x170c7619133223a 0x11243738cd0a203 0x3fec6ef8c6b0cbe)))) (q (q (q (w 0x23d488085ed0be2 0x33463088253081e 0xec41b182c7213d 0x1dfc0df81c1218a) (w 0x224410187b10f4a 0x262c1d48963119e 0x3332163c3cf0e7a 0xd8e3a383891da2)) (q (w 0x279484fcee31215 0x1bdc3aa8887218b 0xf3c5bb82c706c6 0x3b0c899873d223a) (w 0x184412986d90b86 0x1b9c32142c799a2 0x377c635865f0892 0x17b42f883639ff6))) (q (q (w 0x2232163c611058e 0x1a4c3aa895516f2 0x1d2c5e686f70c9a 0xc6c20b83890e8e) (w 0x29ec1c48bcc96f3 0x3e4449f89270636 0x158c31e86f0979b 0x33348138133137e)) (q (w 0x1bdc3a387430712 0x2f143f888870eaa 0x23d46ac895712c2 0x2b1a668c3a9081e) (w 0x29244aa875509c2 0x1fcc3fb8bc51112 0x334418d8b790fe2 0x24c2563c40f11ea)))))) (q (q (q (q (q (w 0x2f345638933220e 0x2142563c40f11ea 0x1b1418b885188ce 0x20ec4318aa70c0e) (w 0x24b434983ab09c2 0xf5449389331262 0x23d456383cf07a6 0x2b1e3158727081e)) (q (w 0x211441e877f21f1 0x273e01d89cf0076 0x16ac30684db1045 0x1fc43fc89e513a6) (w 0x375c13d8c9e96f3 0x149c5bc8ccd199e 0x1a6434d84810a46 0x30c234cc7570eaa))) (q (q (w 0x274c2d5860d0a3e 0x1a64443888f13ca 0x214234cc4810a46 0x2a9c3038c0f04fe) (w 0xeac270883b10c6 0x24cc498892d0d26 0xf3c1e983d5124e 0x1dfc07483ae84ff)) (q (w 0x20dc3d489790d32 0x3e740c690b10422 0x3fd449986d911de 0x2ddc4e743d58a8a) (w 0x24c4476818d0422 0x337a34cc6d912c2 0x3abc33b8c0f086e 0x223451288931492)))) (q (q (q (w 0x2a6c34984e1110e 0xf5434c469b8902 0x9fc56391132222 0x151431582c71292) (w 0x1c9c12986d90b86 0x434430d42c78c22 0x94c85683a921f6 0x359487943d58c22)) (q (w 0x94c7618b871596 0xf561ea8611058e 0x1a662d5847d21e5 0xf5630890ad07a9) (w 0x13dc37b8bc121fd 0x3b0c4c58b871596 0xd2455548518b86 0x1dfc4f283af21fe))) (q (q (w 0x238c4488887031a 0x221c6b4488d92c6 0x273e41b89e50efe 0x2aae4778f9d031a) (w 0x157c2a08d5b0de9 0x2aae5f48aaa958f 0x23b40c689cf21fd 0x223456384f71556)) (q (w 0x170c31288511bbe 0x184416382530752 0x1bdc5a2485187aa 0x233c5c38acb09ee) (w 0x436c3a3488d9d86 0x47c8608978939f 0x279487f84f70abe 0x1d5444888870f62))))) (q (q (q (q (w 0x22344e78aab8dee 0x249c471818d16ee 0x184416382530b86 0x2f9c565488d87aa) (w 0x170c761873d170e 0x23bc7478898958f 0x3dfc524818d047a 0x273c32687f716ee)) (q (w 0x3d7c7bf49cf8e86 0x1a625bcc5410712 0x221c4f28b7909ee 0x170c4e786f70eaa) (w 0x7f488146999bbe 0x3bf408f84f71efe 0x2aac3a149cf9cea 0x377c34c88e1139e))) (q (q (w 0x170c428888d158e 0xf5430882c704a6 0x1a4c8078ee287ab 0xf5682f83d48d33) (w 0x16ac2408bf91215 0x1b9c3aa888713ca 0x2b2c27b85c30dee 0x17e425b861104a6)) (q (w 0x29444808b570a62 0xb1e82f82c707aa 0xf5654d89ed1dc5 0x186a428c409058d) (w 0x418a212c747084a 0x1d5430d889103fa 0x3f4404b84250dee 0x1cf42e1840711ea)))) (q (q (q (w 0x416c41944259316 0x407c46a8ee30d26 0x1cf42128fd107ae 0x214412985c32266) (w 0xb1c308840711ea 0x3e2a212c2c71f46 0x262e3d4888d8fc6 0x273e3a1863d0ddd)) (q (w 0x187c3bf907f0de1 0x12047718c97106e 0x240446e890b031a 0x63434c890c93db) (w 0x240434cc8dd1216 0x101c47a89ed0dee 0x3b144774aab8b86 0x10944a48aaa96f3))) (q (q (w 0x109642882c704a6 0x1bbc37883991b05 0x25c47a4aab8e8e 0x2f3611f8f7e9783) (w 0x214456383d71191 0x3e8c1298611084a 0x403c87f42c7858e 0x1a1434c88e31f22)) (q (w 0x1bdc5ab84f70dce 0x1fa444e46999596 0x8ec0fe818d120e 0x12f425b8698958f) (w 0xb1c5288561086a 0xea42e18851084a 0x1572129c61104a6 0x94c48242c7939e))))))) (q (q (q (q (q (q (w 0x2d845c042539226 0x29c488b44258422 0x26e40c18b768ac3 0x36ec18583cf1192) (w 0x18462e18f7b11fe 0x29ec5bb869320ad 0xf3c18d8dbb082e 0x23d430890fb203e)) (q (w 0x160c2c285c3081e 0x94c30291330ac2 0x15841098824882f 0xf3c7c642138c0a) (w 0x170c20b821321f6 0x94c30291330ac2 0x84e1298d63120a 0x448220bc583135d))) (q (q (w 0x105c12945618406 0x102413942138426 0x2404482840711ea 0x26bc10985c32266) (w 0x84e12985831ac6 0x26e45f6872d1221 0xf3c5e287f1110e 0x23d448388ff1216)) (q (w 0xccc2084273881e 0x9cc1d488ad082f 0xc2c48089490b86 0x9ce12982131ef6) (w 0x242c270831b21e1 0x23d4486890711fe 0x1dcc8894611881e 0x240413986110d33)))) (q (q (q (w 0x159c36c85c30a8a 0x241412982131292 0x258c1118c6c84e7 0x184649c89271176) (w 0x25523b9d05912ad 0x409a412c957220e 0x1b642918bc5204a 0xc6c11189d690a3)) (q (w 0x258446084e11262 0x9fe13f882510a2 0x37da412d04d128d 0x184434c882504fe) (w 0x9cc393858b17aa 0x170c2a2862b1292 0x84c12985670db2 0x9fe38d895284e7))) (q (q (w 0x238c81890b11681 0x209615d868a8c23 0x42d2428c273135d 0x211447a86f10efe) (w 0x31bc305840f0dee 0x24f4456c3cf0446 0x258e49c89271176 0xd242d589e91dd1)) (q (w 0x1bdc37786f109ee 0x12045e288870eaa 0x29c64968955079e 0x2f1441d91290c15) (w 0x22a41148e2094f7 0x38c418583190dae 0xf3c53d88c10446 0x23fc3128a710d7e))))) (q (q (q (q (w 0x18944b1840f11ea 0x29c65388df69183 0x44a439385231215 0x162c2b386d90b86) (w 0x12f42fe88c114e2 0x258c29b85f9097e 0x21442c582730c4a 0x170c12985670426)) (q (w 0x251c456894a8a47 0x170c29188bd1256 0x21442c582130ace 0x9ce139862504a6) (w 0x24e449b8611124d 0x184661988ec8a47 0x44b4456c30b1ef5 0x159c29189072052))) (q (q (w 0x9cc29186990b86 0x159c36c85c30a8a 0x94c428858b0426 0xb3c58880ec84e7) (w 0x2224666875704f6 0x211441e87fb0efe 0x44a41e7860b15b2 0x23fc2c585670b86)) (q (w 0x214413986d9120e 0x84c2fc84bd096e 0x2372139c2530a6e 0x241413984091eee) (w 0x148e3c2884c859f 0x242c34983ab1535 0x181c41d883d1112 0x22621d5c90d09c2)))) (q (q (q (w 0x289424089a520a6 0x211441d890b0f62 0x3be447a860b1072 0xeac2e18633080e) (w 0x159c2e184091202 0x162c48385370bf2 0x94c10982cf120a 0x10c7bd42cf84e6)) (q (w 0x18ce10989068757 0x47c2b28e1f1139 0x394425884f70b3e 0x138410588091662) (w 0x243445a818d158e 0x240425f83ab11ba 0x24142e185670b16 0x25244d786330812))) (q (q (w 0x14dc10985fd0bf2 0x84e13982cf04a6 0x244a129c481161d 0x2cbc5c042138426) (w 0xa8453e42738422 0x24f41e682150726 0x25047ec88cf1176 0x11244fb42cf924e)) (q (w 0x26bc30d81f50ac6 0x112486643ab8426 0x24dc88188e28c67 0x242c69088dc8d33) (w 0x47c34c8785920a 0x31ac22484f70ac6 0x22ee828895c90a3 0x21467688851135d)))))) (q (q (q (q (q (w 0x214245ec2430c35 0x17ac2f785c30756 0x268a1d5c21313ee 0x20d47b648518896) (w 0x30e41d884f70fce 0x24f416783cd0542 0x24dc4938fd9119e 0x420448542cf9272)) (q (w 0x20d64f289051192 0x230647f8dbf1191 0x23fa4a0c8350fe2 0x25044aec9071ffa) (w 0x25062e188610616 0x36ec20e830b0da9 0x30e431e88ff12ba 0x17ec29888790aba))) (q (q (w 0x170c41a87f11282 0x103c47a82cf135e 0x2c6c30f8c68859f 0x2404482890b0542) (w 0x23d42e18c6b09ee 0xb3c2fa85f7081e 0x2552167c2130756 0xb3c4d74941a256)) (q (w 0x242c5928906859f 0x3cf24b1c90d1192 0xa84538c183079a 0x29ee4aa88d31e42) (w 0x24144b1c9631201 0x29f616783ab12ba 0x120401d8c451075 0x2b1e486890b120e)))) (q (q (q (w 0x23dc21b8dbd0ac5 0x20cc41d881b0c0e 0x138424085ab188a 0x170c486890b120e) (w 0x17dc2fa8c6b09ee 0xb3c1d589051202 0xb3e4d7821314fa 0x17ea53ec3cd14d1)) (q (w 0x2304298830b1466 0x20d408f87f10abe 0x402448085c30f0a 0x40244834785920e) (w 0xeac3c28212965f 0x2cbc4b14785859e 0xb3c1d58785120a 0x258e3198c3a8f0b))) (q (q (w 0x157c72680fd0de9 0x1e144b189ae9683 0x18945a04b618426 0x410c61d4b7798d6) (w 0x18425f3c5c30d32 0x2b1c5f34611a1fe 0x17dc2fa8c6b09ee 0x257a5f3c5c30426)) (q (w 0x259c38d895311ee 0x20cc2b1881b086e 0x12046908ee3023e 0x24ec47888bb031a) (w 0x237245dc5c317ce 0x426c45d48f1965a 0x2d843c282cf0756 0xccc7c742cf920a))))) (q (q (q (q (w 0x31246168a988757 0x3b8c4198a8b1876 0x6342e1890b0902 0x444097816c8f0b) (w 0x24ee037800e9177 0x103c4afce610869 0x188c65384bd18ba 0x47c881496798fe)) (q (w 0x31ac22484f70ac6 0x259c4d74b2d91ba 0x10d25b0c2cf0426 0x188c25e8c5d165a) (w 0x26bc10985c318fe 0x241a596c2cf16c2 0x31742fd4b618be6 0x2f9e63f8623097a))) (q (q (w 0x34d2596cb2d1209 0x2f9c4d74c2d885e 0x1dc2619c2131863 0x186c5f34c39871a) (w 0x27dc13f895898d3 0x9fc30d8c2c84ff 0x7f4167821318d2 0x9fe1098b61165a)) (q (w 0x2cb40fe8c69135d 0x28da4acc213059e 0xa2c5fe825d0082 0x1bc474990291302) (w 0x112432586ad0eb2 0x7f463f862312ce 0x256461d89af0c0a 0xb3c1098b2d04fe)))) (q (q (q (w 0x103c597841884ff 0xf3447a906d0fe2 0x24b44698a7b0306 0x437a167c701128e) (w 0x39d43128d9d219e 0x1c043a189f70cbe 0xdec09983a492b3 0x425c31e8e6f0ac6)) (q (w 0x1d0c50b89bf143e 0x259e6ac870115d2 0x18944c0c9bf0de1 0x285c3808d5912ce) (w 0x23b459288ee92cf 0x320a51bd103118e 0x22ac51b88e71e12 0x5740ac869901b6))) (q (q (w 0x287c31e8563023e 0x100416d83a5137e 0x17ec73784bf06f6 0xb1c27b850f0a62) (w 0xe241678ae90cb2 0x170c3808743142e 0x84c13f895912ce 0x143c4df42cf8752)) (q (w 0x18945ab86998de2 0x30b43808a17059e 0xea4109827f12b2 0x25641d48967165e) (w 0x3bf2167c21304fe 0x30ec32f86250d32 0x1d0c50b83a9059e 0xb3e109827f0e02)))))))) (q (q (q (q (q (q (q (w 0x238441b83cd17c9 0x1cf488185ad118e 0xf345fa8b228d33 0x1a6449588d111ce) (w 0x367408f81fd03ea 0x1d0c2e189f71cea 0x1a6650b83890e02 0x35941bd8a4d0801)) (q (w 0xea434c8c2d1cde 0x14c427b8a170e02 0x255c5b48c1e8d33 0x361448048c7925a) (w 0x24b24b3c8c7121a 0x226c4b38eab0442 0xdf40cb81d900de 0x7d41d2800f07fa))) (q (q (w 0x103c62a813911ea 0x2372110c50f0712 0x259e482811f2206 0x241c814839b1fe5) (w 0x11c473a822112ce 0x17cc2fb8c3b0cc6 0x3bcc77e84f70d32 0x2ba450b85c3059e)) (q (w 0x9fc38087430c9a 0x1dec49442218426 0x27947b2427f933e 0x1a668148906859f) (w 0x23d42e189ed1209 0x24a61108409080e 0x8824b3c2a11635 0x21cc43049bf8812)))) (q (q (q (w 0x24a43848707086a 0x23aa4f6c2210426 0xa8424089670c6e 0x206c80c88a303da) (w 0x20dc41987d50f62 0x20e41d4873d0b5a 0x18945a084f7120a 0x186c31981fd048e)) (q (w 0x170c4df89ed185a 0xea4110840711ea 0x232410288dc8c67 0x24144838901158e) (w 0x18cc10985c313ee 0x1b0c2644637937e 0xa84547809705de 0x2434240840711ea))) (q (q (w 0x2a2c485890111ba 0x20dc41987d51036 0x13dc482873d0b5a 0x18dc21783a916ee) (w 0x8842e18633137e 0x18ce10989290e0e 0x239231bcc49135d 0x243424084071782)) (q (w 0x206c483890b11ba 0x240448286111066 0x13dc37384090c6e 0xea411085c316ee) (w 0x30ec2fb85f30e0e 0x184649482130c66 0x18ce2248c4d18f5 0x1b0e4d786378c46))))) (q (q (q (q (w 0x884308840713ee 0x84c3088c310426 0x322462984349147 0x1b0c21a48eb8d4a) (w 0x101c45185f70bea 0x184630882130442 0x2324480901511b9 0xeba451c9071216)) (q (w 0x14c42ae49298e7a 0x12f432f863d086a 0x27641fc8ebd0c4a 0x2ba4555839904ba) (w 0x18443808a170e86 0x88610983a90442 0x2302308c58113ed 0x241c30588450ff6))) (q (q (w 0x103c7bd830b165e 0x24b2460c5670b86 0x400c493496794f6 0x182c41a883a937f) (w 0x259c41ac95d1202 0x230447a85670b86 0x230610982210c22 0x25766168be71c59)) (q (w 0x17ec4ae88c11209 0x84c11085370c22 0x24043c288dc9183 0x19223c2c40f135e) (w 0x11bc624830b0ede 0x120461d8f7b08ea 0x26bc48589010542 0x84c3c2847591ea)))) (q (q (q (w 0x3baa3b7c8c10442 0x1dbc48247859126 0x84c46085f715aa 0x1844483476f8442) (w 0x378a460c2130442 0x24c446a89610636 0x170c41a88c092cf 0x88410986110ace)) (q (w 0x88410986111862 0x27661098b61106b 0x202c0c8818f0ed9 0x23dc61a8ee3003a) (w 0x181c41d8a2513ca 0x18ac24084e1105e 0x26bc4858901121a 0x15142d1845b031f))) (q (q (w 0x261429b85670b86 0x17dc2f9876f0442 0x6464ec8213106a 0x168c3b7ceed135d) (w 0x8840c889850a6e 0x84c41a85f70be6 0x36ec20e4191920a 0x23d420488a2905f)) (q (w 0x23040c88605080e 0x8842038474906b 0x63c0c88213106a 0x151441a8c3b08b6) (w 0x84c11085670b86 0x1814619418f9182 0x30ea0c8c18f1182 0x84c0c781910ede)))))) (q (q (q (q (q (w 0x360a0c7c9050442 0x64650f86ef06ea 0x39bc1d48bb30c4a 0x17ec25e82130e02) (w 0x8840c785830a6e 0x1dfc5e290d488eb 0x1dbe15088451076 0x181c4df84e1204d)) (q (w 0x1dbc4b348358c16 0x24a45e885ac9147 0x2794422877f0e7a 0x23d420788c19076) (w 0x159c23a88351146 0x39bc1e38e910b16 0x63c2c187010a6e 0x11d62e182130442))) (q (q (w 0x24f4819876f0c15 0x24a60c1906c9147 0x1dbe41d876f11aa 0x182c30384e12069) (w 0xcf41c3876f1146 0x159c2e18e9108ea 0x14dc73783c70b16 0x63c2c182130e02)) (q (w 0x84c61d89050442 0x11d6110818f0b0e 0xec43798eff0fcd 0x293412e829906ea) (w 0x1c043dc86650d16 0x11b2303c183078e 0x201c26e843b0ca2 0x106c20c8d37029a)))) (q (q (q (w 0x434087860712ae 0x41b43f8879f037e 0x254c4968183042a 0x159c49c88bf11a6) (w 0xf1c2c587010b06 0x60c6c88dae821b 0x7ec0fe8ad9119a 0xd0c15d809b00c2)) (q (w 0xd6c50388dd05ee 0xa641ba86f309ee 0x1a2c526830b04ba 0xea43dc8f850cca) (w 0x43e1e387010ace 0x235c18d822315b1 0x23d449488b1119a 0x20d441d88c1081e))) (q (q (w 0x1c042b3810d021e 0x2322086c3c70b16 0x40b4305410f9252 0x241c087883b0812) (w 0x1c042c18567021a 0x12dc48283c70b16 0x39bc2fd84a9097a 0x11d45f387010a6e)) (q (w 0x63c2c185c30426 0x63c2c38c3b0442 0x1fc2086c2130442 0x237420d817d218a) (w 0x5f4464410f9192 0x43e0878900829b 0x1034430830b11fe 0x186c0fe88fd0b86))))) (q (q (q (q (w 0x63e08685fd0c02 0x18040c78deb11fd 0x37ac087418f8bfa 0x170c430830b11fe) (w 0x2d5c31e8af6821f 0x10cc29888790aba 0x22ca0c7cec3031e 0x448c2b088c9042a)) (q (w 0x180447e840d021e 0x4340c785370b0a 0x187c129410f8bfa 0x221c27b88931706) (w 0x24841f090e717d2 0x247c49288cb122a 0x1ffc4b9418f922e 0x250c46d896511e6))) (q (q (w 0x244c88d890a8427 0x53646e814d1202 0x17f42e188ff1bd6 0x4340c78601081a) (w 0x23720c7c5c3021e 0x88647f88c90406 0x24841298a6321b1 0x247c49288cb122a)) (q (w 0x370c0a6443b922e 0x10ec2e1840d11fe 0x43c0c788790c3e 0x331a087c10d0b86) (w 0x23f20a6ce2d156e 0x14c45cc418f821a 0x11b62728c1e8877 0x43e4829077021d)))) (q (q (q (w 0x43c23ac405031d 0x137671988c8821f 0x1d5437b89810e8d 0xf842d589e5110e) (w 0x249446589150902 0x158648c8917123e 0x206c7de90650999 0x16ac41b88330f62)) (q (w 0x240448580970902 0x186c0fe840d11ba 0x23d45c384f70b06 0x143c2b089050816) (w 0x2f543128b8709ee 0x43c2e1810d0b06 0x238a2b0cec30bfa 0x23b2303c8cf1842))) (q (q (w 0x181c24088d51842 0x137446e46078b56 0x84c30388370f62 0x91c47a8839120a) (w 0x13dc2b084070812 0x186c5ea81fd170e 0x17f42c18ec30b86 0x445446f44dd821e)) (q (w 0x102c2078917122a 0x227c27290d68ac3 0x249446589151242 0x8c42068917123e) (w 0xf84798890c8edf 0x13dc37b82c68fff 0x279444486070eaa 0xf843ff87f10fe6))))))) (q (q (q (q (q (q (w 0x26cc80947ff9192 0x1ffc466893111c2 0x23d43b782131202 0x137408685c30ac2) (w 0x17f4087858303fa 0x228e4ee8f308fff 0x102c1f090d911ea 0x2344495894b129a)) (q (w 0x1ffc458c9511232 0x7f426e810d0b86 0x1d446dc890c8fff 0x181c4f288871226) (w 0x158447a876f0426 0x160c56586f703fa 0x23d2109cb8709ee 0x84c45845618816))) (q (q (w 0x4342e181fd0ffe 0x13742fe810f1d86 0x237c80b889e8427 0x245c48f88cb1242) (w 0x6e40614607880a 0x21b43d8879103da 0x139418e86c90ed6 0x253447388a50d26)) (q (w 0x24dc4a888d11296 0x101c47a88390c0e 0x84c5c2824703fa 0x4342e184dd0c36) (w 0x6e62fe810f0b06 0x237404b817d1379 0x23d448289011192 0x218414c830b05ee)))) (q (q (q (w 0x2e1c6b291350d16 0x186c0fe8601097a 0x3b0c0dc91330876 0x84e2fe810f0b06) (w 0x12f4109899d1595 0x2e1c21d8d650c02 0x43c2c181b92266 0x203a087cec30bfa)) (q (w 0x2a720dcc5ed0be2 0x227c48d82138902 0x10ee48b891f11ea 0x168a26ec40f081a) (w 0x17f6528853717aa 0x170c11484dd1209 0x43c0dc81fd021a 0x181e2718b8e89bb))) (q (q (w 0x23f23b7cba91d8d 0x32044da47ff8816 0x4343ff480f9916 0x218472386d28fff) (w 0x4d464048a599da 0xf14033880e9163 0x10ec586865d114a 0x4342e1824d0172)) (q (w 0x70c0e881fd0942 0x137408781b9039e 0x379c0918ddc901f 0x1ec420e904103da) (w 0xf6c30588450ff6 0x248c43a896b0726 0x237c810891b116e 0x25c46e4393922a))))) (q (q (q (q (w 0x261c6e482ee916f 0x7f4185882f0fe2 0x10d42989088917f 0xf1414c88bf10c2) (w 0x10d4298876e917f 0x22fc1a88ba310c2 0x23d40e181d111fe 0x203c11a8393046a)) (q (w 0x29440fe810d0b86 0x23d408781b917aa 0xe4e48287ff09ba 0x1f4c4e9860b120d) (w 0x26d42298036901f 0x229412f83c500ce 0x2c34185865d05e2 0x10ec40788f51ef6))) (q (q (w 0x20e448285670b86 0x56c3ff80b911ea 0xe4c2fe823502ce 0x7440fe84a1021a) (w 0x43c0dc81cf0386 0x3ba01bc91309ba 0x16ac771804f010e 0x20ec51289e50992)) (q (w 0x21e24084e30c1a 0x181a05cc8ed1132 0x240405c889d1f5e 0x6e421d40ef920e) (w 0x3cfc45441678b86 0x22820e7c7e903da 0x84e49389310426 0x6e40db840d01dd)))) (q (q (q (w 0x43c08685c302ce 0x3cfc0f640ef8ffe 0x136c3ee844082cf 0x13242668dd90246) (w 0x1ec4512882f1f7a 0x182c422883b0ff6 0xe4e04b88b50aee 0x45c2af85311e6d)) (q (w 0xcfc51e825d023e 0x76219cc30b0672 0x2b0429f8a431276 0x1ccc19c8861086a) (w 0x309a19cca510ace 0x28947de84cd023e 0x211441d84f70f62 0xe4c19c860b1c32))) (q (q (w 0x151443a83c707b6 0x242c0b381750902 0xce62e188f5012e 0x157c2b184f717e1) (w 0x237419c89108877 0x1034483862b1202 0x63c0dc803701de 0x244c47f810f0ffe)) (q (w 0x241a01bc90517aa 0x84446e40ef8372 0x3bc20688f08673 0x43c01b810d11fa) (w 0x21a077c9af006f 0xccc44f82250c0e 0x24742fc891b10c2 0x245c48f89150902)))))) (q (q (q (q (q (w 0x43c0db810d0b86 0x102c01b862510f2 0x17c46a98dde810f 0x17f6206818e89bb) (w 0x159c21d87b1215d 0x16ac70c8097106e 0x2e8c44e480f91ba 0x2d5c377873b0dae)) (q (w 0x120454e880f09ee 0x240448386251216 0x294471485c311ea 0x63c26e85f9097a) (w 0x189443c810f01de 0x426c04385fd006e 0x17f408780ef09ba 0x1be201bc475120a))) (q (q (w 0x221c12987510caa 0x20cc4f28a491516 0x12045f485ab07be 0x358c63540878d26) (w 0x303a077c5ed0be2 0x274c43188870e6a 0x138434988591126 0x13745bf825289bb)) (q (w 0x21c27b80ef1236 0x249448a89211246 0x18ac2e18917123e 0x20cc5458252810f) (w 0x12042d5890d09bb 0x187c48089131216 0x3be07784f70b86 0x102c6b186331bbd)))) (q (q (q (w 0x2c6c48540ef81de 0x21a32ac2990c67 0xce456346d78816 0x1034480890711fe) (w 0xdc04380ef0b86 0x386a37cc10d021e 0x25c485890d0902 0x241c47f833911ba)) (q (w 0x1be42b3840d1202 0x21c07786d711ea 0x21e086810f006e 0xd8a077c4e112c1) (w 0xce62f685f10b06 0x218c01d8415154d 0x138442c889313a6 0x14c88c886286c7))) (q (q (w 0x1f2c69b82a7154e 0x2c3c33d86211092 0x13841ef83db06c6 0x246c240869b0d26) (w 0x247c49289151242 0xa9e174862b122e 0x255c1298a631535 0xa9a20ac95b12aa)) (q (w 0x73c05c42a78816 0x99c75141cf920e 0x1bd45a789b484cf 0x114c135864a8bdb) (w 0x1b642e182a68d37 0x21c19c8037021a 0xd8c3b542a7821e 0x23d4129831b09c2))))) (q (q (q (q (w 0x249448a89211236 0xf121b1c917123e 0x3b1c006819d057a 0x76236bc25d1afa) (w 0x55409786f993c2 0x1b5c12b83a502b2 0x14f437485f9097e 0x18f420682c70e96)) (q (w 0x33f42af8b4f0aba 0xce4153861f06c6 0x170c0868037021e 0x120407746d7810e) (w 0x3f32077c4cd0996 0x26cc47988ef16f2 0x20ec51280ef012e 0x7f421b89070c16))) (q (q (w 0x240409d90390aca 0x207417747358ace 0x226c41c890701de 0x1143248af1086e) (w 0xaf416a825704da 0x1bcc1e2873b0532 0x1cd40068355017a 0x23d4480840d13c6)) (q (w 0x162c67e83390b86 0x73a05eccb9097e 0x70c0698e931072 0x73e0db85c302ea) (w 0x23cc476825311dd 0x20ec3d888931f7a 0x7f4483860b108a 0x23d448081cf2072)))) (q (q (q (w 0x159408f8139004a 0x2f400584530b3e 0x159c2c58cb9097e 0xd8c5288cfd0dae) (w 0x21c19c82a70c3e 0x170c0868037021e 0xa643198900817b 0x73e30f89e3078a)) (q (w 0x1ec40f680b911d1 0x34c41b8e931072 0x170c0ba81c30b5a 0x96c1d24253836e) (w 0xf1415e8ae90e8e 0x4d4012890104a6 0x246538c81005e 0x2504305425391ea))) (q (q (w 0x1dcc4ad463392aa 0x1b5c814860a8daf 0x20ec31984810cee 0x16b441989e51516) (w 0xf12319c1750332 0x162c48086330caa 0x12fc0e782530ace 0x14c437686e70bf2)) (q (w 0x187c1b180bd09ee 0x43c0438339054e 0x2f62e1810d006e 0x1fec798840d2061) (w 0x24fc47c90371122 0x28f410941cf924e 0x36c44d88390172 0xd14149855f023e))))))))) (q (q (q (q (q (q (q (q (w 0x2ba43a586e70712 0x187c20a810d2052 0x10346be88f50b86 0xd8c0e78661036e) (w 0x2e62e1861f021a 0x73e49a8f3112d1 0x1554129c2870c91 0x31bc37b86f30e8a)) (q (w 0x182c42287fb039e 0xf1c20683b52052 0x10542c585670cc2 0x75c1e380b91202) (w 0xfa412e88f503a2 0x187c1b180bd07da 0x43401b810f0672 0x2e615380870b86))) (q (q (w 0x2f622982690c91 0x218c843858b1889 0x13843498aa71f9a 0x246c47a84810636) (w 0x247c49289151242 0x228c54d4363922e 0x1b1c40c84cc882b 0x32bc56d864d086e)) (q (w 0x1b5c240831b012e 0x2554496895711d2 0xc6c6c2463391ea 0x17b64c185ec8cab) (w 0x24ca36bcd851219 0x8448858935181e 0x289443186d711ba 0x19c185808101de)))) (q (q (q (w 0x17b412e82b105ce 0x2d94326843713c6 0x10343198caf15b6 0x240471484bf097a) (w 0xac62e1833906c6 0x242298c630c95 0x287410942b18562 0x38a467042138c1a)) (q (w 0xce41b182b107da 0xb4475642b18b86 0x3f4c7e68f3106ce 0x44bc07745ed8636) (w 0x19c0fe8081120e 0xf041df89b52072 0x10dc2aa86f506aa 0x159c714890115b6))) (q (q (w 0x279c84f40ef8b16 0x66448390290c16 0x6662b3890102ea 0x138446e80971ce1) (w 0x182c41d8a25121a 0x40e40fe840d120e 0x2c47a89010332 0x12fc19c85c301de)) (q (w 0x3be2c585671c52 0x24347988a9b1261 0x20f43fd8889039e 0x241c814860b108a) (w 0x162c2b388f5081a 0xd8c15880ef078e 0xa9c05c88790bf2 0x4342e180870672))))) (q (q (q (q (w 0x241401b84a1021e 0x83c303408788ea 0x3be04389ae8173 0x1ec408f8ed11f79) (w 0x16ac04b88370876 0x8e47bf419991ba 0x13dc37a876f039f 0x103448584810332)) (q (w 0x2404312840b11ea 0x3bc08688fd0b06 0x3be2e1810f010e 0x1b14306862f125d) (w 0x292440d883b1d5e 0x20cc4f2869309c2 0x66624085ab121a 0x182c4868c431079))) (q (q (w 0x1bbc5ab86f70ace 0x244c485819909ee 0x1894483840d2136 0x43447e85c31202) (w 0xdc04380ef14a2 0x241408688fd080a 0x12f425b82b4806f 0x358c3618dde810f)) (q (w 0x3be08787ff006e 0x436298853716ad 0x3be07790ab006d 0x1d2c11e86a914b9) (w 0x198c30d8e8d1ede 0xe247d485408333 0x261c5fc87f1083a 0xae447f82ef0946)))) (q (q (q (w 0xf1444d88390532 0x7f40e881c3047a 0x23d47bf85830be2 0x160c6ef8199081a) (w 0x43c01b818f0816 0x1dbc8678f7e8333 0x10340cc8fab15d6 0x3bc0c785831bbe)) (q (w 0x63c202810f006e 0x261c45b82ee8333 0x3cdc0fe841d0fe2 0x23fc1c4837d1202) (w 0x1f5404b82ee83a3 0x40ac305884511ba 0x159c2c58901120e 0x1c1447f81d10e8e))) (q (q (w 0xedc1e18ced04ba 0xc2c20686650532 0x218436786af0d16 0x23d425b84bd0b86) (w 0x2b2a0e8c5f9010e 0x2862153cb570dce 0x2374305831b012e 0x162c4839029121a)) (q (w 0x23fc48082a70ace 0x1034342868b0532 0x43c0e888f50b86 0x21c25b84bd01de) (w 0x252408685f9031e 0x11d401b819914a2 0x33f45748eba806f 0x18da077c5310a7a)))))) (q (q (q (q (q (w 0x80c7de410f9dda 0x20dc3d8840d11ba 0x158c27b811f0b56 0x27dc308844918d6) (w 0x232448588ff0902 0x170c20588f5120a 0xdc2f585ef031e 0x8c430d41999202)) (q (w 0x22c1938a3c83a3 0x6660cc89ae854f 0x237480680970ac1 0x241448388c9081a) (w 0x6640c789011216 0x102c08784348333 0x188c5f38c5d0bde 0x972158c18f006e))) (q (q (w 0xfac1f787b90cce 0x17ac2f7814d11d6 0x11b444e414d806e 0xce679d81d11b76) (w 0x1fc487188bd105d 0x38cc3d6896f1492 0xc6c19c88dd012e 0x24344fb86110c9e)) (q (w 0x2444464890911fe 0x102c47a8901120a 0x664158818f029a 0x184430d414d806e) (w 0x5360a681fd006e 0x2424486864f0ca9 0xce64808911120e 0x102c2fd88f512ba)))) (q (q (q (w 0x63c01b85c3021a 0x53461681990562 0x6642068b2e8333 0x53647f814d031e) (w 0x258c1ae85890725 0xcfc46e86b304ba 0x15142068a991f1e 0x2274488862b1876)) (q (w 0x241c20588f5153a 0x6d20ccc5c30be6 0x243446e84e12126 0x242c2408199081a) (w 0x24144808911120e 0x63c2f9840b11ea 0x6664d78037029a 0x102c47a810f0671))) (q (q (w 0x17dc2e1819911d6 0xfc461d85f30bea 0x43e01b814d031e 0x63c087840d0d75) (w 0x23fc01b814d0be6 0x2562087c18f080a 0xa34350414d8b06 0x229c80b88e88333)) (q (w 0x251c469895512ae 0x3be29b80ee8673 0x22ac56c82131255 0x3c1a109c89b0436) (w 0xd8e12e86651dc2 0x240406d82130671 0x3c1c2b383450526 0x23d4380866115d2))))) (q (q (q (q (w 0xed450f42138496 0xd8c64e82130c4a 0xfac1f784bf0bfa 0x39bc2fd83c70eba) (w 0x1c040c785c301de 0x1ffc01b810f029a 0x84e64d8e6e81df 0x43c380818f021a)) (q (w 0x84a19ccc2d006e 0xe6c19c82c70a62 0x3bc2c58a1715d2 0x43c380818f029a) (w 0x6cc1e240ef806e 0x7d475e813b0d02 0x3eac6ce90cf0852 0x1d0c77e8e750a1e))) (q (q (w 0x1c040c7858313ee 0x43c077868d0562 0x3614499414d806e 0x226c483821b15b2) (w 0x1b3a0d9c5671202 0x38840d942138cca 0x3f5c47041b38c9a 0x2b64422892b119a)) (q (w 0x226c41c8907106a 0x6cc783829301b6 0x2cbc12582130332 0x2ba42b3858b0bfa) (w 0xfac1f784bf04ba 0x39bc2fd83c70eba 0x23d40a68c2d021a 0x1c040c785c30816)))) (q (q (q (w 0xdc08780ef0562 0x1be2077c18f080a 0x39d4428815502b2 0xb9450f90df06aa) (w 0x198c43786b90c4a 0xfc465c87430cbe 0x7a4477410d8e02 0x23fc46388ab04fe)) (q (w 0x47c749889b1072 0x70c0e68e751c42 0x23d41e2840d02ea 0x102c1a8839b068a) (w 0x1a34356868104ba 0x2b9c34885c3021a 0x17cc326886f0712 0x17dc65c87430cc6))) (q (q (w 0x10141f88c3b0e02 0x17dc2fa85f31a06 0xdc0c7810f01de 0x3be3268d6c806f) (w 0x243c086c7191221 0x377c6b18c92821f 0x160c85b8d12829b 0x6660f788dc831f)) (q (w 0x9720d9cd3d1785 0x1c1453541c39802 0x198c16f87430e96 0x1b4a0e6cf6f1d1a) (w 0x1bca0f4c6a9105a 0x1c0c29887471592 0x27dc55e81cc8437 0x3f5446541cd8bde))))))) (q (q (q (q (q (q (w 0x9fe48c8917123e 0x2c4c0c7c18f21a5 0x27a46d742b19ede 0x7ac4bc8bea858f) (w 0x185443086008673 0xd8e04581ee868b 0x27d21c9c08903dd 0xf843aa43c3891a)) (q (w 0x11b63d883628853 0x1c5223ad0650995 0x12865b88fdd06fe 0x27222fec06f03b5) (w 0x532303c08b064e 0x15d4403414d8bbe 0xdfc1d246338ae2 0x12041508f248c6f))) (q (q (w 0x26944b88ccc8c97 0x199e4b881ec8cab 0x132a350c17b1cba 0x27c26946c3903a) (w 0x147c2a388228daf 0x183425986c88df3 0x12ce273883b10c6 0x1d2c3a386631a39)) (q (w 0x1cd604b84ca8e2b 0x1d7626b85c70c19 0x23923b5c64d1b0d 0x39d43354773945e) (w 0x1ffe0bd81ec8f97 0x7ba407c1210eed 0x208e044881d9f12 0x20b67de84e11639)))) (q (q (q (w 0x395a00ac0150501 0x39c029801f04ea 0x7bc0f682f105de 0xa061b387b10faa) (w 0x39c00f80530eed 0x3ef40f682f105de 0x20ce04b896f130e 0x2c4a41ac6b31c55)) (q (w 0x1cc216fcbb305be 0xa0420d4731a126 0x7aa140c7fb083a 0x386090814f01c2) (w 0x1862424c9cb0855 0x65c0ed48618be6 0x11dc022489f80de 0x183c51384ca9147))) (q (q (w 0x1d9a454c4e1114b 0x292420d8b5b078e 0x183c422883f0ff6 0x3cc23b3c4e10636) (w 0x16cc5fc48b787c2 0x23062378ae4917f 0x296a463c31d12d9 0x2eda0d6c1ad01fe)) (q (w 0x206426444dd89ba 0x233e23e85b0919b 0x10cc659865d10ed 0x3e543dc48d1885e) (w 0x1d1c1bd876291af 0xb8406d48db8e1e 0x20c42d848df85b6 0x19647088b7091c7))))) (q (q (q (q (w 0x33417c8cec91cf 0xbe624c8efb0d1e 0x972474c4b70945 0x3a2c57048eb85ae) (w 0x10d45d98b7a91db 0x19946ae48ef9d1a 0x23fa479c74b11e3 0x11b440f48f99b76)) (q (w 0x245e77e874288db 0x170c30a491d96e2 0xbae17588f49257 0x3392385c70b11e9) (w 0x33a4314492f8d66 0x24c63328a2d16ca 0x2692479c66511e5 0x59a49bc18d11c6))) (q (q (w 0xb7c12e492b9256 0x2dc438789311277 0x1acc4788cea927b 0x23c6367874b0e86) (w 0x24fe478866510fd 0x3c6a4a0cb8b11e1 0x24fc4a088351d7a 0x24fe27d85ac906b)) (q (w 0x39ba4a0ca0d0ec5 0x3dd410d8c3b13ee 0x1d1c1bd89411e36 0x199441a870f1f7e) (w 0x86e49e88f10cc6 0xce682583391231 0x2a1481782d70ec9 0x170c30648358d66)))) (q (q (q (w 0x24f62e88bce91e3 0x17024a4c54f03d5 0x17c47f3494b8932 0x25462e4860a929b) (w 0x1cfe39f837f074d 0x3640e2802b02d9 0x34a4a9c03d01b6 0x120405c49598056)) (q (w 0x25863f8899e92bb 0x2d6213fcea904fd 0x2a8467e496386f6 0x259e31e874292cb) (w 0x96c15e8bcb14e9 0xe6480349698816 0x1d0c31b874a92d7 0x25b63818ef68c6f))) (q (q (w 0xea4b9ccbf142d 0x123471a49818b92 0x18324c1c4d109a6 0x165445e499d89e6) (w 0x26d67cc89f71367 0x1ae24dfc5cb0b5d 0x167235cc25b0e1e 0x8e469849d98a6e)) (q (w 0x27b66508c0693c3 0x1bae37583c10b79 0x14c42da81030a29 0x281e87188fe8b6b) (w 0x133a50cc4810b61 0x15ac4034a1d896e 0x1e5c0a7456b8ad2 0x13fc07580e503d6)))))) (q (q (q (q (q (w 0x13fe0c189be81cb 0x4c165836d14d9 0x1074070814f04fa 0x28f2009c1ef02a2) (w 0x53e47c80e19b46 0x106418f83231871 0x11bc69f427d8836 0x16f21b6c4d109a6)) (q (w 0x5923cbc5b91dba 0x80c42341658b26 0x4e0098418937f 0x3c6a51bc3cf1e79) (w 0xc6c1764a438a16 0x298e4f5907485db 0x34da535cad50435 0x1a0c15f4a6d8792))) (q (q (w 0xafe1848d2b05b2 0x2d6a477c6a711dd 0xb5c343477b8ef6 0xd415f4a758eca) (w 0x1b5436984d109a6 0x1a3a01ac3330156 0x104215fc49d056e 0x199c20d4a7b85d2)) (q (w 0x13cc5dd81ec8ccf 0x265c12e4a858112 0x233646686c89517 0x3cc250ac0fb1429) (w 0x8d476c477b8ef6 0x3e1414887b8951f 0x17cc11c8618953b 0x5bc23b8ab09543)))) (q (q (q (w 0x13642454aab82d6 0x2ac60ce81d889b3 0x1d143868abf0e95 0x2b0604b84cc957f) (w 0x36a1c9c20d0725 0x25dc5da42418482 0x8343034977864e 0x106c4ee8bec8c0f)) (q (w 0x2b1e18d8aa693bb 0x377c5e4823d1f2d 0x17bc1f78e869593 0x2b9e299851895cb) (w 0x2c367de8a2f1581 0x22ae4558b6912ad 0x25722a4c5490995 0x44dc469495d8b92))) (q (q (w 0x251c4aa895b1272 0x3082469ca4b1236 0x27944b7817d1292 0x2c6e3f888dd1293) (w 0x1d5c169852d193d 0x7040df84291bae 0x5f44a4879f110e 0x174438e872111ba)) (q (w 0x2c2c1f0841b04f6 0x2d2a0e0cb1b11fe 0x294c2b042d38b92 0x10741858d01113a) (w 0x76403a8aee8853 0x7ac0f781750816 0x1d405b452d87da 0x102c0a1800d1562))))) (q (q (q (q (w 0x25bc3f884290056 0x5640aa815d0a5a 0x47c1f688dd0712 0x9406940b78176) (w 0x8d40ec8a090056 0x25640a144298176 0x8d4214811102a6 0x23d2214c0bb00ea)) (q (w 0x21143d8840b0726 0x197c876479f9e9a 0x24343cf89070e96 0x55e08f81571fba) (w 0x151c2cb8951120d 0x20ec01285ad02e6 0x5d450485c31452 0x7640f187a912de))) (q (q (w 0x47c46e81570a5a 0x2dc214889d0176 0x1c744888f1707da 0x25b43a540258a8a) (w 0x24343cf89071eae 0xb741728cbf1846 0x1e7c486415780f6 0x8e40ad89071fba)) (q (w 0x10a444e8157004a 0x3e9c08f80bb016e 0x3c5c38e891111ba 0x2432012c3ed0a8a) (w 0xe9205bc79f05be 0x1c0c5cb8f550b22 0x2ee12b825b196e 0x16b434988150911)))) (q (q (q (w 0x151c1b788010b56 0xec27384ed0ad2 0x2114448860d0c16 0x172438e8721106e) (w 0x77c74185f882af 0xe3c45a82352002 0x24041c4836704aa 0x26344cf8f31011e)) (q (w 0x61c040840b11ea 0x1ec40f581ef02ea 0x2ec48681570ff6 0x169405b889d00ea) (w 0x23741608fa70e9a 0x151478b871d1222 0x704464802507da 0x9648385c911fe))) (q (q (w 0x1dc447a83130501 0x22243b4840b1bae 0x20f402a81e70ff6 0x2c5c70c8b31108a) (w 0x49c2a581290a9e 0x23fc48385c9004a 0x132a012c8dd0582 0x73c68240b789ca)) (q (w 0x1c74488854511ba 0x56e11e8f7e8177 0x2db20e7c40b15de 0x2b1c16ec6c708ca) (w 0x99400082ab0d26 0x1ed43c987c10f8e 0x207452083db04ea 0x292418d899f1e62)))))))) (q (q (q (q (q (q (w 0x7bc4b787f10f5a 0x2ec0e785610003 0x3c5c01282df121a 0xb0446e89111192) (w 0x70438e87230a8a 0xe6c070402591fe 0x2ee3828f550712 0x169c2cb8da30aa5)) (q (w 0x2ecc34886770ea2 0x159c21b8951120e 0x3d547ee86490dee 0x2ec12e828d050a) (w 0x20ac422885b1122 0x196436a830b0502 0x187c38e891111ba 0x3c5c7d386231216))) (q (q (w 0x8e468240bb8a8a 0x241c14e8f7f0002 0xa0442d815713de 0x242c05d890d0636) (w 0x1c8c7d3861f0c46 0x3c5c38e891111ba 0x282c6be40bb8a8a 0x41ef89c881c3)) (q (w 0x55c48380e11b46 0x2374391831b0502 0x151478b871d1222 0x4874890c8003) (w 0x23d405d8e2904ba 0x1c744888fa70816 0x2bba000c5451e2e 0x7aa05dc40b1f76)))) (q (q (q (w 0x9545378ddd024e 0x106c1ed83df1d5a 0x3863fd87d50f62 0x3840ab8ac9120d) (w 0x192474b84451216 0x1c7448887231f4e 0x3c5c480890d0636 0x8f406c41cf8a8a)) (q (w 0x1c8c0708157120e 0x12f40f040e18636 0x67407c84351e66 0x1bd443d8fc50f9a) (w 0x32ec14c82b9001e 0x242c3118b6f168e 0xa14134828901c2 0xc6c48081cf04be))) (q (q (w 0x23d457780970126 0x198405d890d0816 0x24447d3874d04e2 0x2042a28f170e3a) (w 0x114421990ee8177 0x6840ce89e30a2a 0x3844b483c481c3 0x20447a80971202)) (q (w 0x38a43118cfd06a2 0x2ec12e8dd10816 0x24444648f170002 0x169438e854511ba) (w 0x23fc0e080251f4e 0x2c4c486400191fa 0x117423086c4804b 0x3865318b228177))))) (q (q (q (q (w 0xebc87f86df17d9 0x1ea43f18a291112 0x55e2e489a5031a 0x13520cec26b18f5) (w 0x1c344a041cf891a 0x140472141e18862 0x32e410d42898862 0xd4632f8a0c85cb)) (q (w 0x1bba214c6d71469 0xcf410d44658e02 0x14b61598e9a8913 0x1c4a2a3c4331599) (w 0x8a444f454f8bca 0x169e11e894c8ad3 0x431a2fcca39217d 0x10bc42846c59472))) (q (q (w 0x6b600681ac8daf 0x1fa236fc0ff1cb5 0x80c3504713841e 0x1a8611a89528407) (w 0x10a23a8c33d14d5 0xc7454244298012 0xa9e10682a68f27 0x373a3cfc18d20f1)) (q (w 0xc6433347c78b0a 0x162c6e746678112 0x200633086248fd3 0x1c04684859916e1) (w 0x1d8c25e8ebc902b 0x1dce3b981ee9057 0x260a428cc9d0ec5 0x2f6c794489f8102)))) (q (q (q (w 0x23fa4a0c50b209e 0x39dc7394949880a 0x8fc30b494d9cda 0x256635a86d292a7) (w 0x17362e785cd1009 0x16c42d581751e81 0x20163498ca88b9f 0x356c379496989c2)) (q (w 0x278e843891a92db 0x6fa4e7c703139d 0x20c40f64147828e 0x262c4d348318b5a) (w 0x299c367498b879e 0x269e71286a70da6 0x240448590911219 0x16b2504ca2513df))) (q (q (w 0x63450c42cf859e 0x3c2c82381ec9473 0x143c1aa86f494c7 0x299e4c389b086ab) (w 0x2dd2535ce711209 0x3012542cf751612 0xb8c5ba4ab1934e 0x8d47ef4ac99eea)) (q (w 0x172c1394acd82ea 0x2c6e09790949613 0x23fa45dc2351175 0x2cb642287fb083a) (w 0x24925a3c4f71841 0x28ee51d88cb07c2 0x2d662df8e7f0b81 0x1a163428ec90d1d)))))) (q (q (q (w 0x38440b28d9b0c29 0x239e32c8cb311ce 0x323434586ab1971 0x16e42df852f00c2) (w 0x2e9c3454061893e 0x2da6355876516c3 0x1862f280610926 0x36825bbccbf1995)) (q (w 0x22fc3774b798a6e 0x24cc2708926917f 0x2dee24f8c749267 0x31f25bfcabd0e95) (w 0x2d943424b858616 0xcbc7824b8b8c46 0x84e3538212971f 0x2a025ccc70506ed))) (q (w 0x41c42858b4f093e 0xf4116816c9503 0x2ea65cc8684974f 0x2ede0818101138d) (w 0x1c247018e7b0de5 0xbbb84ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,34458149229023189350547495),(3,220453289410566),(9,435608955238943130092068502454892681674762),(10,17229111589063160728993801),(11,1188999232510689289),(17,60452784991338113027678348),(18,136904701247600),(23,118761685377159),(26,1085481322133446801),(27,1094496220117393614),(29,12987016787981905813536),(33,1581233),(36,4612122900030191558685),(43,1058473471284658290),(48,5132066197012119779442892062802094),(57,74962256311735308865028210),(60,76472122120488911333630093),(62,29319845686888028321480733),(63,61661120461090940959932552),(67,1058467422225785007),(71,1823983689688825871),(76,23575750664013640577925126),(82,127007485730951),(90,113813010899103),(91,12322933991431280402446),(92,3579082724901046706193),(93,1657386792527667271),(94,1044962121572753543),(112,37781108803955435071840278),(114,460080703361113733852280054855622233112601),(118,777460801270952862130324717608),(119,70424098443154899761487904),(121,127242468005662085500534803),(122,12987016787981637378080),(130,1099011914909302969),(132,1013431426891849943),(134,2031731),(135,2031858),(141,12987588745134313431072),(146,86441406191725022686732313),(158,9335146994218279608473),(160,4612203982417885093917),(163,5760432126540293277546574053056535),(164,1072082975572320985181528924174),(166,8929264586899236511901),(167,41210408780404306781052505768040062990),(171,2535585955985303143781221217329166),(173,136904298438801),(178,1121523315909451977),(179,264946977058585738679398121486),(187,1841989291971141638),(188,309519165923789313519502458912),(199,9187514500331408580808),(200,626472924513779036704038428858),(201,12987588745134581866528),(204,1288116356994220046),(206,1040455772226838663),(207,1094495670428213395),(214,8634062628076712550547),(217,616567590146571189319584022696),(218,279803768576604378913216659487),(220,76171219020334487509377181),(224,58034269075629479643316253),(225,75264598474125007253766312),(230,9335174031211086225629),(231,986402131606552718),(232,123709554942097),(240,1139547609620979900),(244,132506923385005),(257,19647221500728248306376718),(265,1121528814138663081),(269,1139547611097399488),(272,105563720744993),(288,7121235930108675588232),(296,2312459644814704246859858249646127),(297,1044962120432033961),(298,222104838832168),(305,31131758528153741401669642),(307,1121523314097250473),(313,240188176272918688670088126495),(316,1621361843598065703),(318,117277610963797497126060049),(319,38884462676264130927638662805811617806),(320,130868618266211813188427790),(324,1139531116678127770),(339,34155069282441684479819793),(343,614090803705735664516096958635),(344,9187564039927309656240),(346,1062978718233223343),(351,1058470171138973835),(355,11621863147636018077725),(358,386576056749472643801173466243810168381466),(359,279803768724232379098615513114),(361,37782510941182860168790047),(366,61146921975065661993152149504106299436),(367,136905372786861),(370,9335174030109829595328),(373,95660800303119),(374,11142342363015744405542),(380,581900130853543210723604496545),(382,11879637135),(410,4464548965583463874585),(412,86446239720617418101612566),(414,139104932995265),(418,623994625882480176606483972252),(419,1008925627905581208),(424,9335174025712856965339),(425,99517816004722),(426,1094498968694907027),(429,119861331779735),(433,10551893412126692392977),(436,4612122915974116999197),(438,121510599188622),(439,7707625170669437038695704552898632),(440,128150416794022560659816468),(443,1121530463943221474),(450,133055739748507),(451,1581102),(456,1000352270272777440785355505693),(457,10551830369978246414353),(469,1085494517279613073),(476,1139539913039519931),(477,41210997079242090569428466103955603627),(481,1040451924875927757),(490,309519165923766794971609792538),(494,23878683284360327426474001),(506,9335151511563211907253),(507,106115557032093),(508,1139544861915488429),(522,309519165923766780676683456544),(523,8892195436922919960721),(527,8117409665079062012051),(529,9298276039463032750258),(530,240188176272882659873069162527),(532,932353986195079307),(534,216059672625224),(540,26297235985448724523532298),(541,534855082268526168386226962446),(547,113812943519879),(554,65894353330339971014918343),(556,8671005662968670707912),(562,1139547611231699154),(566,12359674331350228451345),(570,100953275899579284265820174),(577,856689267197407851383156326406),(579,309519165923789298674753200160),(580,139104932995288),(592,76171514204273961841918163),(600,309514329630138465305336471574),(601,15200626076826045120544),(620,817074581993870206836018864138),(622,309519165923793816569373777949),(623,1010189902838475293044974428166),(636,309514329630174497402702397472),(639,12765583798203610259485),(657,2957581),(660,134154512908402),(662,1085496717980688557),(672,1121514518809747640),(675,9335147007963584798933),(676,12322825909438941618190),(679,9335169527061702992077),(688,1531950),(692,8117283551094550700171),(693,1837521980254511180),(694,4612122915974116933661),(700,36271058496239748084465688),(711,123709622419609),(717,1035948325181448397),(719,118211594018951),(720,123705595469969),(723,8301958157414907936913),(730,121510397894811),(742,1824008982483238941),(743,856711332602670283501880361034),(758,3568530311641554682739263685392266027726077984),(764,1053963273782313099),(766,66496823744058005491163275),(767,12987016787981636993041),(771,34155069282443883503075345),(772,123709756276893),(776,1139534415615697111),(793,1837521980254421017),(795,9187523502581048737944),(805,264946674421302480245042307086),(810,309512515282083774287235506190),(819,19647258389713345988214801),(820,5132066197314019215469570044534936),(822,1117025214578606280),(834,1058470170803470504),(836,8670987641972487217325),(838,1139547611231772898),(844,1008911880251703329),(845,1040455773166362759),(848,65288488220254285113467015),(849,37480722275694266527842348),(855,1058458625931436205),(860,9335174029561348718773),(861,123155906043937),(865,1364634672860545038),(866,990912328639283339),(870,128655343083563),(875,118210990121095),(879,70730278001249820706267283),(885,9039999091788108751027),(892,4206258514807447158802),(894,1040455772629491847),(901,132506721591342),(905,3579082724898160984081),(906,9187564034978970435768),(914,1751966233396035670),(920,36574175444396339576037408),(922,12322785372643577421855),(923,1020099166546597742856454406176),(926,711654509138894875),(927,1103501218603802792),(928,131957033476281),(936,1139547611097555148),(942,12986944727088460570656),(947,42041784819369028507202486142413168672),(948,213856219643910),(949,70424098393610353373347857),(950,216055242899462),(951,7969961829223145652376),(952,213308745809960),(953,279803768244540444497489870862),(954,222652312666118),(955,224851335921670),(956,224853617901608),(957,279807093454649707523289243680),(958,3514655),(959,3547451),(960,37782916774058281973399612),(962,15237497052474294886447),(963,3318029),(964,3350797),(965,73450914556265487358607560),(966,3481873),(967,3514641),(968,3547409),(969,279807093454505574191325200401),(971,66499000698567076326113426),(972,3449113),(973,3547417),(974,1121529912375025817),(975,52178324404540922302229504234902249486),(976,3416349),(977,3514653),(978,3547421),(979,3023135),(983,1121530462063755417),(984,3547423),(985,1801505829297111126),(986,216057524879400),(987,1765477032278147158),(988,139104396075240),(989,1837534626316075094),(990,990912328437547147),(991,3186983),(994,3350823),(995,8966131050149953347719),(997,8855486620552029077654),(998,19647258394225192691089440),(1000,3481903),(1002,3547439),(1003,3186995),(1005,4427745561524495081490),(1006,3187015),(1008,3383611),(1009,3416379),(1012,9187573043827760636039),(1013,37478951172067865624117276),(1014,3350845),(1015,26296350451642499535708185),(1021,3547457),(1022,3219811),(1023,10551803340134145040398),(1024,1121524965713928361),(1025,3318087),(1026,309519165923789306921090285597),(1027,224306009833544),(1028,3579064710499651502097),(1030,123709555318987),(1031,15089576277628300640262),(1032,950357939344203914),(1033,1139547609218121885),(1034,626472924476876544106412269721),(1036,3023183),(1037,3481935),(1038,14508844018487257410486286),(1041,14508844018487257410486289),(1042,71335294236807155785498762),(1044,2892119),(1045,9335174031760976093372),(1046,279803768576604364068803043350),(1047,11807033183448947097632),(1048,27808651527870649867649038),(1049,124836680667673518697349151),(1050,9335137998015013953709),(1052,927828394320977935),(1056,3023201),(1057,11585118278274758623261),(1059,11806208973589243494429),(1060,7121289985950399856793),(1063,36271648864107700828045351),(1064,1139544860908806312),(1065,34156139382775536758947882),(1066,2973999),(1067,2974043),(1070,111526358554691710335696904),(1071,7707625169460437423097580949741640),(1072,139103321718941),(1075,129206509461594),(1076,34156139261156903793066016),(1079,9335174031207529119901),(1081,132504104632497),(1082,37783396411922745173442592),(1083,9335169526511208923336),(1084,133605831188693),(1085,133605831123122),(1086,3449209),(1087,1139543212782157992),(1089,24181431311140196295327758),(1090,23879015370781403396653070),(1092,3416445),(1093,8634116677871190270156),(1094,1032515439619671655611281924127),(1097,3383659),(1099,1414224295265525810),(1101,1080969473349263407),(1103,1040451924674600975),(1105,977373488317800582),(1106,29319698112943135964528654),(1108,34155733468823776454246414),(1109,1080987069696835665),(1110,132505983983665),(1112,1040450275608043655),(1115,96718677764131256539545629),(1117,65289927066290934544212104),(1118,123709554892945),(1119,623995533241026763870011367643),(1120,1058466323519627465),(1122,114857140314784724117061689),(1123,11142342353119804121105),(1126,34156139261164601313984526),(1127,1558357077607989274),(1128,9335169526511544410281),(1129,5111746643766496111482519551737903),(1131,9335137998014074421417),(1133,1139547609688113333),(1135,851275448067432584),(1137,1292583126337929242),(1138,12322934001327489499150),(1139,9187564045425673248975),(1140,995415378242396298),(1141,103915929821352),(1142,626468390562259068386314674380),(1143,75264524660117768534352077),(1144,1585388571379499040),(1145,136905372663977),(1147,12322934001327489499206),(1148,136352327991353),(1149,1080959577744744497),(1163,75264635318065312367788238),(1166,75264635367604908268863694),(1172,1022612225890252600466699935773),(1173,4564076983260720467581598351704078),(1175,1139543211641249949),(1176,9335174030110903435433),(1177,8855365002463449587776),(1179,27506087995559712257204238),(1181,1121528813870022824),(1182,1032515441575152628214060523546),(1183,12765664863547799822362),(1184,8966158071747717619862),(1186,136354475982944),(1188,1531968),(1189,1058466323049865370),(1190,1040455773166624942),(1192,12987070831177367224352),(1193,1013430876934512797),(1196,132504909906093),(1198,37782879903088132489469969),(1199,69823804979456633365446790),(1200,15200626059232449781792),(1201,136904768463029),(1202,75264598230903135491145862),(1203,9187577554025263595719),(1204,309519165923789306371334471709),(1205,1121529913448865973),(1206,9003105598140916899991),(1207,3383583),(1208,2629919),(1209,9335174031208602861721),(1210,1058466873409683663),(1211,279798327561780294207553093649),(1212,10551947470165694996502),(1213,113813010899089),(1214,1292568830941724704),(1215,8264979067335235330075),(1216,106390084321065885076414496),(1217,1040451924674601102),(1218,119311441690777),(1219,3383599),(1220,12986944725439260139551),(1221,601676641603635984366515249166),(1222,279803768724178316658479456278),(1223,2892091),(1224,95668787273871),(1225,106692315775975040330727453),(1226,113812742267015),(1227,1139543212648267957),(1228,954876934080757899),(1229,15089576277628300705802),(1230,12987016787981905428497),(1231,11806425149669892284448),(1232,14206428078128464511811598),(1233,968386083359498375),(1234,10551947470165694996494),(1235,1085496717980836020),(1236,2031703),(1237,2031830),(1238,1884281),(1239,2031846),(1240,11142315338119512449038),(1241,123708548259985),(1242,139103321661585),(1243,4206091864026900660242),(1244,11806479192865622130736),(1245,109962371203209),(1246,14508844018487257410519054),(1247,11806208973589243486237),(1248,139104596893867),(1249,1445688469694529562),(1250,1121523864993988761),(1251,1139547611231568050),(1252,19647258394216945615552526),(1253,106115288629401),(1254,123708548317337),(1255,75264598429080764441837767),(1256,14462787817083144306712),(1257,3514721),(1258,2892097),(1259,309514329630138468605683433504),(1260,8265136759850902552728),(1261,1292586425543950368),(1262,309520072249192106574746091552),(1263,120407060603014),(1264,15100780697),(1265,8265006138415116664865),(1266,3383643),(1267,2892123),(1268,2842939),(1269,2580767),(1270,8670956116774760177821),(1271,100954161428932485685403718),(1272,87421711769734),(1273,240185758052290522645981888529),(1274,127008023109834),(1275,139103322218696),(1276,990912328437964954),(1277,1139531116141191322),(1278,1094495120471548102),(1279,34154552733070276633559054),(1280,113810124980367),(1281,8080642265626245783698),(1282,120407194820742),(1283,13577884615423382650984),(1284,124830446366321411885850694),(1285,15101272217),(1286,139103053766856),(1287,128105185640615),(1288,37783359374302366711218200),(1289,213310893555784),(1290,120960977133715),(1291,1139547611231617208),(1292,12765628834200420999194),(1293,1302586),(1294,121509928083654),(1295,1139547611231699122),(1296,73450951463264431780536494),(1297,19647258394225192422604814),(1298,3383631),(1299,2892111),(1300,3416411),(1301,118211393167502),(1302,1139547611231748312),(1303,2744607),(1304,24181431293125797785845777),(1305,139104395829424),(1306,7637843854910089724038),(1307,309512818472836928721450778650),(1308,104576031409769848825667615),(1309,1135009371148263485),(1310,19647110820264355939139598),(1311,66196252509633430609363084),(1312,14508844000472858901004302),(1313,126458535796947),(1314,16174620839),(1315,132505715417264),(1316,3481969),(1317,1135030266030686301),(1318,129206173802669),(1319,127007485706375),(1320,1135030266232520905),(1321,11806208971939372072977),(1322,19647110820272602746191886),(1323,118211392684167),(1324,136352328261805),(1325,8634062630277010899082),(1326,7084382987553988771984),(1327,932332543839166602),(1328,37783211921949166198521888),(1329,86446239720617418101612558),(1330,986406530055766216),(1331,15237492522483032907790),(1332,1855518784631537696),(1333,12323479003411377684494),(1334,15089945594790528114737),(1335,32340684347767820887670790),(1336,27808651491859996669722653),(1337,11142315338119445266446),(1338,9335115480016877224109),(1339,19647258394225192691040270),(1340,113809588076679),(1341,105565599809583),(1342,15200409883151800991773),(1343,990912328639144095),(1344,8966176086696251818199),(1345,3121467),(1346,9335174031209676570792),(1347,1139531116342493384),(1348,990912328974688403),(1349,9335137998014611030184),(1350,139104060407989),(1351,65289410557456870878118033),(1352,3416427),(1353,103916332540050),(1354,87421443301514),(1355,139102985756733),(1356,132506990731465),(1357,14020088508102268911676),(1358,139104396075177),(1359,8302003222551797006486),(1360,139103321694361),(1361,1013428127551529110),(1362,1094495120404332698),(1363,13577366650333239574576),(1364,7969961830324536705174),(1365,66800678634040638034854036),(1366,7084252354570109820987),(1367,118211594215559),(1368,76473450479738995181469876),(1369,118211393175753),(1370,9150666051479267508390),(1371,123709622509772),(1372,968389382498336903),(1373,123709823377565),(1374,136904298930380),(1375,9335174025161289031864),(1376,12322780866295170981919),(1377,9298280542513307254996),(1378,123709890977992),(1379,111225787599529898595065903),(1380,1139547611231649965),(1381,9187577558973267247304),(1382,66497856833785376866967579),(1383,9335151511563212128460),(1384,136905573728361),(1385,139104060407869),(1386,1139543212648243404),(1387,977398780709625990),(1388,29319845722916825407553568),(1389,1040455772025503878),(1390,1094495120471548054),(1391,1139539913039519898),(1392,1053962173465329862),(1393,1094498968963555482),(1394,1139534414541709485),(1395,1103514964244193426),(1396,136905573990569),(1397,118211594494102),(1398,79167991570447),(1399,95667175546895),(1400,8154384215269987958920),(1401,309514329630174494103362068497),(1402,120410617782426),(1403,1135039612953886924),(1404,27808651491856696322809878),(1405,309504657042854804172140847118),(1406,123709823656081),(1407,1099011915513651410),(1408,1292566082363932698),(1409,1121520016703504534),(1410,139104597278893),(1411,8634067138824709456076),(1412,240187873930720265227548745757),(1413,11806479192865420607517),(1414,23879015370789649801011222),(1415,13356005721448725102666),(1416,129758144315435),(1417,136905372786864),(1418,1058472917434515565),(1419,12986944727638752886807),(1420,104576031414278396255133725),(1421,64986551913254707258335368),(1422,1292586425275514912),(1423,29319698112917294823981070),(1424,1842040971433844776),(1425,10551803340134145040406),(1426,279806791223248854758038175773),(1427,1040449725517127830),(1428,12765709902292852490266),(1429,13892804747),(1430,1589876225336541216),(1431,1008911880251736097),(1432,29319845736440270149648410),(1433,1139539913509396685),(1434,1139539913509298381),(1435,1589814654229102662),(1436,29319698112943136233275424),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1439,12987052816778052313120),(1440,8966135552100313743546),(1441,8670987639222433071242),(1442,37783211917454912755327005),(1443,12766097227253968789533),(1444,6862999541770848927915),(1445,29319845736439718850330655),(1446,8707921672960638042284),(1447,118761685926023),(1448,13893189767),(1449,4612172457219889520669),(1450,1062946274519146513),(1451,8486475169637500305608),(1452,8929210537655118545042),(1453,111225344855148633803726895),(1454,75264635363109005894017224),(1455,136904298954967),(1456,71335294236808805858263178),(1457,130307229155533),(1458,1121523315976634537),(1459,1121498023584923801),(1460,626468692387795519981942587530),(1461,8560329705974331457736),(1462,36271648864101102483046444),(1463,9298240006267967209642),(1464,1121530463808970968),(1465,1035945575932559435),(1466,1139547611231781084),(1467,1121523864255864985),(1468,1085495068377948360),(1469,8966176086146227085451),(1470,1058469622188753101),(1471,1121523865665241272),(1472,12765561280205473407007),(1473,9298276039463033012434),(1474,53498546600677189226029085),(1475,75264118786712700272099528),(1476,13355924648408021327914),(1477,75264598447103409489789108),(1478,29319845686895725909377038),(1479,136905372328105),(1480,1121530461929537689),(1481,986403780672577675),(1482,73752592536779443454320793),(1483,9187573055923462799573),(1484,1121529913650462901),(1485,8707921672962785788108),(1486,623994322211665750065668292640),(1487,1139544312227045589),(1488,129758144512075),(1489,132503232192657),(1490,1139544861982859464),(1491,65287861012938631364616327),(1492,9187573052624592257192),(1493,98416425255046),(1494,1040450275608510671),(1495,7969961829223145488518),(1496,1135039612953886861),(1497,136905372827879),(1498,10551893412126692425745),(1499,1139547611231117459),(1500,15680295474736128606282),(1501,626471110239488793536271581352),(1502,1630427866926506058),(1503,616566985867709920896671514656),(1505,9003105606939157643476),(1507,123709823361169),(1508,123708816728209),(1510,136904298733725),(1513,34155069322960886986653713),(1514,9298280541963685781725),(1515,1139540462862344379),(1516,626470506182420867191395434640),(1518,1062978720179241074),(1519,1121520016971981005),(1520,1040449725516537879),(1521,9187573055923462873301),(1524,309519165923766794971811274812),(1526,14020088509750865256508),(1527,4612208486017445355549),(1529,940939013525403965817992208413),(1530,1292568831210225696),(1531,1139544860908806301),(1532,9298240006267967611082),(1533,76171292834334579537576138),(1535,118761685827607),(1536,9187573055923462799541),(1537,87420973490319),(1538,76473450479738995181469900),(1540,113813010661514),(1541,9335174031209609765079),(1542,869298643810885777),(1543,111225787599529900205940815),(1544,103916265373864),(1545,76473745650166570851860680),(1546,120960977551387),(1547,1022604971449958754996294475818),(1548,9335174027361318961352),(1549,118207567044691),(1550,136903694131257),(1551,34155991687204313848217632),(1553,1121528814205984944),(1554,544757697290793403921059741836),(1556,12322888959833724805134),(1557,1062978719844114637),(1559,29319845722916825407553565),(1562,827042477460455760500823244872),(1563,91282459710525253729247246),(1565,139103053611165),(1566,2744641),(1567,128103306305670),(1568,11806353092076122865689),(1571,8929206035155875692742),(1572,1085494518957662409),(1573,1558361475721682970),(1575,1121523315976626377),(1576,8966203116541158547657),(1577,9335137998014275797193),(1579,132506721984657),(1580,76171477315286115515269330),(1581,1094504467595583690),(1582,1139544311555875029),(1583,1139544311555596466),(1584,123624987840968476690931730),(1585,972895730300936330),(1586,1085496717980950733),(1587,7564079388915934544008),(1591,37783211944482009621430304),(1592,120410415939723),(1593,29319808829438023770046493),(1595,1058466873409265803),(1596,1094498968695120058),(1597,127008761258150),(1600,1040450275608019079),(1601,29319845686869884500394006),(1602,9335137988668561154249),(1603,101716906573991),(1605,118207768879242),(1607,777500098112323837167787278395),(1608,1044962122310992040),(1609,8929264583050610270409),(1610,1135039612953878729),(1612,120960977158219),(1614,139100906021032),(1616,121510733349021),(1617,136904768422005),(1618,32038452888361113923944458),(1619,1040450275608092807),(1621,1139544862318362829),(1622,1121523315238314134),(1624,1058466323184050376),(1626,1085496717980852429),(1627,1121528812594897041),(1628,136903762043084),(1629,1121523315976560841),(1630,8560329705974532849870),(1631,136903761952921),(1632,9298280542513307295960),(1633,76171514204273961841959128),(1634,9298280542513911234761),(1636,1139539913106604205),(1638,11806479192865622130720),(1639,11806479192865622065184),(1641,19109254895859496708051656836041007114),(1642,162179173138438),(1643,616564265785070719723181252782),(1644,1139539913106481325),(1645,1139547609687875765),(1646,32039854976035745423245318),(1649,616566986089566322167060824244),(1651,1139539913106366621),(1654,7084346957107501006992),(1655,8966135553747701547142),(1656,9335174031210750632136),(1657,616566985867709920896671506464),(1658,34155991763780352531103776),(1659,130306826453197),(1660,1139541011611418792),(1661,118211594469399),(1662,1121529911972421813),(1663,102266595254418),(1666,117657944973335),(1667,76473745663681218024734920),(1669,9187573052624927908041),(1670,75264598474127207284015278),(1671,1085497818096500936),(1672,1044962122311327951),(1674,1058466323519676623),(1675,1058462474557808840),(1676,118761685901447),(1677,9335174029561080512725),(1679,113809252556943),(1680,264946977058585753522872246294),(1681,74961665925842512922214550),(1682,34156139337730741036646417),(1683,986399382491603098),(1684,76473708765686172778922184),(1685,13892935819),(1686,129207784562827),(1687,127007486197961),(1689,179775788908616),(1691,1842034374364004401),(1692,4206114382025037512722),(1693,13892698187),(1695,121510599155912),(1696,129206509101195),(1697,1058464123824783505),(1698,1121529913046376658),(1699,1121529913046393045),(1700,1094495119531794579),(1701,129206509478030),(1702,1135039612953886923),(1703,9187564043225576104141),(1704,129206509478086),(1706,9298280541963685626060),(1707,131955220553809),(1708,1094493471136538771),(1711,1117015867454570701),(1712,1053962174002225353),(1713,1013431426757615773),(1715,9335174016365196017848),(1717,34155991763778153507848224),(1718,34156139369260888915304480),(1719,1040445326933483655),(1720,9187564043226314031272),(1721,1044962121035858055),(1722,1089990971155439762),(1723,8523368657784717525126),(1724,9150666051479267909830),(1725,134702590951592),(1726,1121523315305160857),(1727,968389380283891879),(1728,113809185431571),(1730,34155991763780352463994912),(1732,5903674262249538740366),(1733,986402131471908998),(1734,8966090515553747280019),(1735,1094503917571063974),(1737,972895731106570441),(1738,8966104026902922125513),(1739,1139547609419415733),(1740,9298280542513239957673),(1742,139104932864160),(1743,8634116679520659103951),(1745,117658348617751),(1746,1121523315305357481),(1747,9335174030110165246157),(1748,106114953126033),(1749,113809856585862),(1750,7453326875124634099821),(1752,79172421296209),(1753,134155586912370),(1754,120410953375858),(1755,16644694215),(1757,136349642924089),(1758,1116980128896524377),(1760,1094503917571096746),(1762,1099011914909573335),(1763,14020088505352482938909),(1764,113260301246479),(1765,460557220555862572927285731360),(1766,119853948723275),(1767,1094495120471548039),(1768,103916399558813),(1769,1842004685268148230),(1770,11806479192865420779552),(1771,114859759342597481028821024),(1772,1747432393037717551),(1773,37781330205425513064038426),(1774,1824007878944710662),(1775,123709890822301),(1776,123709555277981),(1777,29319808829428677921341469),(1778,11806208973589042167833),(1779,1819489987075645487),(1780,1058459725644292241),(1782,133605831155925),(1783,1433630),(1784,990912328102273181),(1785,1433664),(1786,623965304708416006500263616559),(1787,1302574),(1788,113809185431598),(1789,1094503917571219669),(1790,932356186829086859),(1791,981904030141407378),(1792,124259378307186),(1793,139102986346675),(1794,524318),(1795,6509830161),(1796,1040430481714544807),(1797,120960977551507),(1798,1139544860908757149),(1799,1581086),(1801,1121528814138876109),(1802,1044962122311000233),(1803,1085466478122492076),(1804,29319845736440270149992480),(1805,34155733468823776722681870),(1806,1058466323049701515),(1807,7342524800849396482188),(1808,8596975459854200217740),(1809,995413729243398294),(1810,129207784546474),(1811,73450914551754191149842636),(1812,1121529913046163637),(1815,716150963417391185),(1817,10551947455322220896270),(1818,1040448076048335047),(1819,76473081472792229632860314),(1820,10403111055),(1821,123709488201888),(1822,8634121186418619629703),(1823,309519165923766777377276010522),(1824,1121530463204679852),(1826,132506990272685),(1828,8523382168583801094294),(1829,19647258443765338347929626),(1830,1094498968359354514),(1831,8486470663288824971407),(1833,1094498968963571890),(1834,1094498968963571893),(1836,8966135553749580988562),(1838,11806208973588706598929),(1839,8929206034605582499975),(1841,279807093823562070999276314638),(1842,1040450824424702118),(1843,986406529988247702),(1844,1040455773166624934),(1845,1040449725651321031),(1846,8523413693780991524998),(1847,76473561110659443088392348),(1848,12323478996806590398478),(1849,127008023109774),(1850,128107534688406),(1851,127008760782983),(1852,1040450275608436886),(1854,1139531115805270173),(1856,1121528813870399654),(1858,1040450824827379878),(1860,1884247),(1862,136905372827849),(1863,13577312602188029632529),(1866,279798327746243231345021263889),(1867,1094503917638443174),(1868,12987070831177165439005),(1870,995415378779332754),(1871,131945757810735),(1872,1139539913509134509),(1874,102816350888050),(1875,9298140900131283918875),(1879,12322906976431257542726),(1880,12322906976431257542670),(1881,1094495120404078731),(1882,73450730012249808406995078),(1883,138544975421531),(1884,8302003220902327795859),(1886,1139547611231781052),(1887,124258908258418),(1888,1855536378965327904),(1889,1135028616763613340),(1891,7969961829221736317074),(1893,132503232192687),(1894,1085496717980590253),(1895,1058466873409249419),(1896,15101263905),(1897,133605831221461),(1898,1085494518957547689),(1899,1085466478122467473),(1901,123709555220625),(1903,1139547610761617589),(1905,12765628834750780792858),(1906,990912328639144093),(1907,9187460452737296728210),(1908,11585037196439035723823),(1909,13355929156955920621615),(1910,1094503917571219657),(1911,1121523315976298665),(1912,116010960453811),(1913,1139547611231772903),(1914,8892398125847945208020),(1915,1121524415823773900),(1917,129207314800782),(1918,8597218685024632193230),(1920,123708749643929),(1921,8634058125027780444298),(1922,136905372336297),(1923,1139547611231748280),(1924,981870484633411611),(1926,1139544311152943261),(1927,119311374581913),(1928,71335294367430789385797746),(1929,1013429223908679833),(1930,1139539913106628796),(1931,1884374),(1932,12987642788329841491997),(1933,1982694),(1934,623994323982787374919075618842),(1935,136354543116492),(1937,225322920576877649162462814222),(1939,264946673646399610962649014289),(1940,1094495120403939478),(1941,1094502817254269129),(1942,1094502817254269082),(1943,1139544311555645621),(1944,11806425149670160719904),(1946,23878056036510077672480790),(1948,2398328957001978265617),(1949,123708548309145),(1950,27808651491857247890653210),(1953,9335174025712856735933),(1954,1837537373954220104),(1955,1058470171944280203),(1956,56825306493165181198278795),(1957,1094495670428459155),(1959,30830781564451929039388678),(1960,129207314800775),(1961,1751932692720738310),(1962,1121530463808970936),(1964,9187573052624927580329),(1965,1139539912234213546),(1966,1085496716705767594),(1968,8966135553199758000274),(1969,7708172341677700124820318760296474),(1971,18136064199188363872485390),(1972,1121529912375124149),(1973,1441249191900184608),(1974,12765583798204147130397),(1975,136905372541104),(1976,66498926925102680015872140),(1977,5132046387855317505098096957554844),(1978,1139547611231649980),(1980,13356510121307851415599),(1981,132505983983792),(1982,136904298823840),(1983,136904298463389),(1984,1139543212782420168),(1985,1139544311153205436),(1987,123709823377553),(1993,86441553765684210439553055),(1996,123709823328401),(1997,66497856833787026402869393),(1999,132506654736553),(2000,842271545871089778),(2002,2398346971400487747601),(2006,1121528813870096557),(2008,136904834941030),(2009,102816485367922),(2010,14942272553111431372815),(2011,9150593986187239162008),(2012,75264635291046463315312792),(2013,136905372278929),(2014,10551893420373096783894),(2015,1139547609419391129),(2016,76473745663672971553325268),(2017,9335174031209408135340),(2019,139104395591853),(2020,3172948079714691530758),(2021,1062978719373934731),(2022,279807093454708262015361998880),(2023,34156139369260889183739936),(2029,1059696320886729280101571313679),(2030,1121528813870317752),(2032,707149264137044102),(2033,8707655931444491026493),(2034,102260688543771),(2035,66498483964537087903039633),(2036,76472675437228434505547921),(2037,9187564034979037544632),(2038,76472675473257231524511897),(2039,626468994619191869697254850716),(2040,9335174031210683146397),(2043,132506654679185),(2044,5903665248452677296264),(2047,1121530463137374361),(2050,9335110971468507898056),(2053,1139547611097522381),(2054,32342344752912628957028366),(2056,1884275),(2057,309517351944682983435171766286),(2061,3579078221848289452046),(2062,74962256293718159831400582),(2065,10551974491763392094230),(2077,76473450479738993235148974),(2078,1067474072664383642),(2079,1058470170803527819),(2082,72846414748459278966317232),(2084,34155991763778151293124625),(2089,12322861933837510909966),(2090,1044953874295750727),(2094,10551947454772330766350),(2096,10551803339584254976022),(2098,118761684787223),(2099,15237573604870793191453),(2100,1414224295265525786),(2101,8707921662516351344815),(2103,601709891971112877298493800648),(2104,1094495670428688586),(2105,11584825526706189361181),(2106,11585118260681968443421),(2109,5821333838919515698717910129434638),(2110,1139540463197946044),(2113,2312459644815663563120083462258719),(2114,12987016787981636984849),(2117,1058466873409659027),(2118,37783211944481459865616416),(2119,76171182131347190535807123),(2122,55616380669045303061651592),(2124,56825306493165181198278796),(2125,123158188507169),(2126,1139531116342124698),(2128,74962293200719308108980422),(2129,1139543211708489904),(2130,15348200029416728420384),(2131,7084401006901038776476),(2132,133605830647955),(2134,136904298455197),(2137,76473561092630749182853276),(2139,9187491979034602627275),(2140,123709823656093),(2141,1139544861915750605),(2142,113813078196363),(2145,990912328303599755),(2148,8302021240799134081227),(2149,1058472920522350799),(2153,123709756735688),(2156,114852565058373786924490781),(2158,73450766923757856256327884),(2160,94909310753730187271462938),(2162,75264524642109967430238414),(2164,1121528813870399662),(2165,123709756604576),(2170,954879131560116373),(2171,138542559223837),(2174,113259361591311),(2175,12765561280206010277919),(2177,27808651527885493341773846),(2178,11806780967026004721696),(2200,123709554942109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0642287fb1e61 0x3d125e2c0f51201 0x136e305860f09b6 0xeb402982c31949) (w 0x146524bcb875e 0x118c1664005936e 0x110c85e8ab2859b 0x10d43588764979f)) (q (w 0x2a0c1d84bd19876 0x2f2471d4bdb8eae 0x19645bc8cc29793 0x30a440c86ca97cb) (w 0xbfc47a464f8c9e 0x17bc2f58ef69033 0x2f9e75e890e8bd7 0x2dc326803920a9))) (q (q (w 0x1e3440d8e8f018a 0xe619384e51492 0x5c60b8837d02d9 0x24640be873d1195) (w 0x1acc54c473d9e12 0x232e3808ae88f1b 0x241248cc4370e69 0x2e7c46b4a99831a)) (q (w 0x8344bb48d78d4a 0x2ba67f2890492ef 0x25425f5c31b0d91 0x17c6bb4bf18ace) (w 0x2ff668c89f509a6 0x134468d84431a2d 0x301e24490cb09a6 0x106430682cd0c15)))) (q (q (q (w 0x1e843f8883b0836 0xb361e687a912de 0x3ad2610caa5006d 0x1b646624c278016) (w 0x2bd465c891c985b 0x12ac25786769863 0x29d63568a74895f 0x10d2477c43311dd)) (q (w 0x1cbc13c4c339ede 0x11a442e86ca9873 0x232c608446988ce 0x42a242ecf75142e) (w 0x270c4df4c438c46 0x12d403549c3879a 0x140c2bf855e80d7 0x3bb46318c7a896b))) (q (q (w 0x2eba622c6230892 0x2ebe281887b1bda 0x1fc22fac5f51f05 0x27d401b47858f0a) (w 0x1ac43b285e5096e 0x31564458036989b 0x1d8c62a850b1afd 0x291417d825d0e12)) (q (w 0x196c523878d0c92 0x313421a8ad50892 0x10744dc89e28f1b 0x41608287469373) (w 0x278e68a88c10869 0x167a523cddf1575 0x26cc5624abb8a16 0x1542558cdc9367))))) (q (q (q (q (w 0x2176564885c8957 0x30163528c2b1809 0x3a0461182851ae1 0x285c55e8fb89857) (w 0x3d3a626c70112e6 0x7402784fb09fa 0x3ac42638ee30b56 0x762408a2513ca)) (q (w 0x23fc44e820d11b9 0x37ec776843498ab 0x28409881fa98d3 0x4741c081de98d7) (w 0xa021c0c00d00de 0x20aa636c3190112 0x237c201482b8e02 0x31d62478b4291bf))) (q (q (w 0x31f6666897112f1 0x3f8a53cc02b14f1 0x31fe20e84190616 0x1ec17384bd03bd) (w 0x322618d8d6a85cf 0x323624e8d2b0d15 0x325e07f80fb1295 0x12440388d2b00cd)) (q (w 0x307a033c09f1656 0x2df455b4071864e 0x18947a18e4096fb 0x3f0485d8763160a) (w 0x2af42c687010bde 0x1c640918394960b 0x1ed44db87750fbe 0xe56074835f04aa)))) (q (q (q (w 0x4ac3488c231d11 0xdac6f289110ea6 0x1db43b8827d0f2a 0xc8c18583cf0ed2) (w 0x3c144d7427d863e 0x240c52b8e7304de 0x1fc4443827d024e 0x2143f083091202)) (q (w 0x2bec1d780810116 0x23d414c82a5072a 0xc8c18583cf0cce 0x1bdc5f6426f863e) (w 0x39643d78907120a 0x189478d89af13c2 0x22d40de8e731192 0x49c09080df1206))) (q (q (w 0x21405f827d01ba 0x7b448080810106 0x1df43f88887176a 0xec43f387e10f46) (w 0xf3c33883a904de 0x1c8409540bf8712 0xe3c3ec8795069e 0xd7c1ca87750eda)) (q (w 0x7b41d7808501d2 0xa9414f896f0fc2 0x2fc20d8ddb0fe2 0x3b2c36840bf879e) (w 0xd741b287530d22 0x26a4744834f0cb2 0x233c268412b8e42 0x1bd472984f7120a)))))) (q (q (q (q (q (w 0x240c73986251e36 0x1f6a095c3490256 0x14ac19386c70e52 0x1a4c54d87530dba) (w 0x1dd43ec812b121a 0x204041808501d2 0x2ed40f683af1202 0x1f844f288891492)) (q (w 0x1fc43f987f712de 0xf3c33388f50ce2 0xc9c05f890c8107 0xf3c0418ccf0832) (w 0x4044589810e8107 0x19d43a940858db2 0x241437885b10dee 0x2c4c3128f171cb2))) (q (q (w 0x2fe3388085121e 0x3c135859f0611 0x16c4482850b0bf2 0x1d4c3aa86750b86) (w 0x24444d589af0e5a 0xd3c06e80f1017e 0x24343eb8085121e 0xc2c19183270ee2)) (q (w 0xa6414f834906be 0xec41d78ccf0832 0x1f8c51488890fe2 0x20c0f587a912de) (w 0x199c47a86710752 0x26c0fd4083879e 0x156c7264085832e 0x275466640bf95b6)))) (q (q (q (w 0x4ae5af88aa821f 0xc74365827905e1 0x32e438190dc84df 0x25040fc8af51862) (w 0xa641d942798a16 0x39b44c88a5684fb 0x3bb469f434f9cd2 0x11342678bfd1b3e)) (q (w 0x160c30d435d806e 0x157c4b6874686cb 0x10d41b5c5030e06 0x1b4c83582ba872b) (w 0x3d7424786a703d2 0x15f42818b5683d3 0x1c040c8450b8862 0x8744948a7c8323))) (q (q (w 0x143c09b8b268da3 0x39cc05880ad001e 0x1ca611480848deb 0x15720c8c1911ee9) (w 0x25b43a4472d92ce 0x10d44e7855c8f2b 0x18f45a047a39972 0x3f42b247d78aba)) (q (w 0x1bbe37786f30c7a 0x15743eb863d06a9 0x2f22379c6ef0e76 0x1db43c147d7847a) (w 0x1f664e690ea8f07 0x2e320eac1d502e5 0x17042de847d0b86 0x20ec47885b88fb7))))) (q (q (q (q (w 0x7b4441896f08fa 0x523edc7db02ea 0x375c1ef80e70316 0x106c0f781ed018a) (w 0x1ec43c8888914a6 0x1834422883d0ff6 0x5604483190b92 0x1f7e83a89eb0ffd)) (q (w 0x1352407c80f0c65 0x135624c844f0166 0x3c02467cd51156d 0x6340f848f1848a) (w 0xc5c0014929a0f6 0xecc4d882f306c2 0x1ea43d687e30fa2 0xe15081f11ece))) (q (q (w 0x1f040c481850ed9 0xc5c18882650006 0xe150881d1342 0x26c20c4cfad0805) (w 0x1fec7b541f19136 0x16bc34888370da6 0xf3c2e88b530306 0xc5e1de87648623)) (q (w 0x9221b0c8f91615 0x2ff205ac331016a 0x285400743bd889a 0x17741ae44038d8a) (w 0x17ac51645af8c2a 0x231466645eb90ba 0x11d41b146c5879e 0xfe431248c58116)))) (q (q (q (w 0x17ac3808fc3020a 0x319471341059ed2 0x363c48743f98c46 0x259e2e48a369283) (w 0x25b62e285c71425 0xe024c8c3810ad1 0xe060cb85690a76 0xe5229dc82b121d)) (q (w 0x1a3448743959972 0x20ae729890e8d1b 0x243a4d8cc691501 0x1774476488d911a) (w 0x186c308861891db 0x80458087fe939b 0x208a4e7c08902f6 0x3672509c31d040e))) (q (q (w 0x1c241fa4a15848e 0x1c262cb861a87eb 0xf461e8834b075d 0x2b1251bc65f16fd) (w 0x2d3253ec0371e56 0x243a57dc4050c46 0xdc5ba49c7938e 0x2d5e65c8d969683)) (q (w 0x23b25c6cc27121d 0xb7c0e148ed8bde 0x2f265c788f48387 0x22525f6ccb704b9) (w 0x22ca104c8990412 0x826104821f041a 0x8360c683cf075d 0x2e6210fc2051009))))))) (q (q (q (q (q (q (w 0x1c1448748958c46 0x1bc6378890e8e0b 0x18a2311c623121d 0x1ba448746298db2) (w 0x1bb6376890e8dd3 0x1462373c6e7121d 0x1c0448745198db2 0x1c1e383890e8e03)) (q (w 0x243a281c503121d 0x142448745078a0e 0x144e36c85128a13 0x146a28bc6d90a2d) (w 0x1444487451b8db2 0x143e287890e8a23 0x243a1acc6d906b1 0x2a9448747038e06))) (q (q (w 0x189e36c86269133 0x243a459c6d91585 0x2e0c4874aa595c6 0x2b8e5ba890e9587) (w 0x243a5bacb9f121d 0x316448745478a8e 0x2e7e36c8c469707 0x243a5cbcb97121d)) (q (w 0x31744874be397c6 0x30c6628890e984f 0x243a09ec13d121d 0x21ec487487990f2) (w 0x311e6a3890e90f7 0x243a628cd0b121d 0x316c4874c599a1a 0x317636c8c9298b7)))) (q (q (q (w 0x243a4fec9fd121d 0x323c4874c0b9816 0x2f0e5e1890e991f 0x34a2649cd49121d) (w 0x36344874c9b8db2 0x32a66ca890e993f 0x243a657cdfb121d 0x3964487419f833e)) (q (w 0x330e72a890e9967 0x243a1bbc377121d 0x38a44874bfb97f6 0x331e677890e998b) (w 0xe12660c6d91981 0x3b4c48743858db2 0x287e50f890e9997 0x243a211c423121d))) (q (q (w 0x373c487478b8f16 0x33766e2890e99a3 0x243a63ccc79121d 0x1b646cc4c5f98be) (w 0x3386783890e99bf 0x243a672ccfd121d 0x393448743bb8776 0x33ae759890e99d3)) (q (w 0x243a677ccf1121d 0x3ca44874cf19e5a 0x3406797890e99fb 0x243a681cf2b121d) (w 0x285c4874d099eea 0x21be437890e942f 0x243a510ca21121d 0x3bcc4874d0b9ec2))))) (q (q (q (q (w 0x344e6e0890e9a1b 0x243a68acf4b121d 0x2bfc4874d1b9eb2 0x3476837890e95ff) (w 0x153a334c669121d 0x1b6472f454f8db2 0x34ae854890e9a53 0x243a01bc037121d)) (q (w 0x3fc44874d31a0e2 0x3006600890e9a6b 0x243a69ed0dd121d 0x1b642504d479ab2) (w 0x35267e0890e8943 0x243a0d9c1b3121d 0x28b4487446588ca 0x7360e6890e945b))) (q (q (w 0x243a683cd07121d 0x25cc487496592ca 0x354e74b890e92e7 0x243a4b5c96b121d) (w 0x24f448746eb8dd6 0x356636c8d74927b 0x243a40ac815121d 0x1b6457347e98fd2)) (q (w 0x35166a2890e95cf 0x243a5acc6d916b1 0x2edc4874ac99592 0x356e7e1890e976f) (w 0x243a540ca81121d 0x308448748d791ae 0x2e2e5c5890e9843 0x243a6aecf0d121d)))) (q (q (q (w 0x2a144874b999732 0x232e465890e950b 0x243a5bdcb7b121d 0x22fc487435586aa) (w 0x18636c8060917f 0x243a5ddcbbb121d 0x2ea4487498b9316 0xd761ae890e9753)) (q (w 0x243a3c6c78d121d 0x17d448741918322 0x1b46368890e8beb 0x243a622cc45121d) (w 0x1b645f24c4d989a 0x310e621890e97cb 0x243a377c6ef121d 0x1bd44874c6998d2))) (q (q (w 0x9e613c890e8deb 0x243a3d1c7a3121d 0x1e5448740bf817e 0x1f1e3e3890e8f2b) (w 0x243a42ec85d121d 0x2ebc487436b86d6 0x2b7656e890e975f 0x243a25ac4b5121d)) (q (w 0x2c14487450b8a16 0x1bce379890e960b 0x53255dcabb121d 0x16bc487414d8db2) (w 0x17ae2f5890e8b5f 0x243a082c105121d 0xe5448743f987f2 0x1b664d8890e872b)))))) (q (q (q (q (q (w 0x243a1fac3f5121d 0x2bec48749b194fa 0x2bee5a0890e94fb 0x243a0e1c1c3121d) (w 0x2254487479d8f3a 0x243e4d98f98912b 0x19ea4d9c235147d 0x1934503467b90ae)) (q (w 0x3aba42bc3890e96 0x3f3c512801d08c2 0x244c30686931076 0x2404482890d1216) (w 0x296a51fc71f120e 0x3d8c1d84a5b9b6a 0x2d060c185d107ae 0x35960d3850d1c91))) (q (q (w 0x23aa163c2c71085 0x2a0c3a948eb87fa 0x263e4c7860c9507 0x1d5a6b4c4f71471) (w 0x263c1d84d6b9112 0x263e0c183cd0b96 0x2ce216ec2dd0d91 0x3e6c4e54d7589c2)) (q (w 0x9f43454d7787f6 0x3db477186e51216 0x170c2f289050306 0x1a2a13ec4b7097a) (w 0x31bc48586dd112e 0x9f448983d7100a 0x2794486890109c2 0x20ec5d989f50efe)))) (q (q (q (w 0x85c3059011108a 0x22d425e84b7120e 0x4342c58cb90b06 0x23242b385c311fa) (w 0x23d445b894884fb 0x252244bc087100b 0x243444b890b21b2 0x12f448990111766)) (q (w 0x222442287fb1972 0x22d410b860b107a 0x159c2e188c90b16 0x2e2244bc583120e) (w 0x1b842078d8505d6 0x7470c88dd08c2 0x27bc73884811632 0x224c4f28a251216))) (q (q (w 0x159c38f860b1076 0x76486890109c2 0xa6413885ed1291 0x1abc34588f504ba) (w 0x2434480801d010e 0x404438f8bb313ea 0x225c2f28edf120a 0x182c42287fb0faa)) (q (w 0x12f425b8907042e 0x162c65c8583116a 0x43446485670b86 0x9c63488752810f) (w 0xf842eb8bbf2021 0x1554321901085d7 0x1d943b18cf70e76 0x17b665c83b90c52))))) (q (q (q (q (w 0x240444bc9f52021 0x12e43ad890d0ece 0x2f480847678d62 0x9743b3875f0e76) (w 0x101447f85ed07de 0x159c54490c3001e 0x336c2c1890711ea 0xc2c01245ed9972)) (q (w 0x23fc56c8f310ecf 0x21143fd83c707ce 0x27d400e43e78c16 0x1d9435586b10972) (w 0x24142e5901107ce 0x23d404385670bda 0x241c10b8cb90816 0x23242c588b50b06))) (q (q (w 0x21e02188fe803b 0x404448682eb1626 0x241c10b801d1226 0x23242c588b50b06) (w 0x3a6442287fb100a 0x241c10b801d1226 0x159c2c58583116a 0x76086840b1192)) (q (w 0x18a43588c2b2021 0x2f121f3c913021a 0x24140ba89d313f6 0x3cc46f18e4b0ff2) (w 0x8741f3890d0636 0x23f446483cd0ace 0x23d400e86cd1226 0x17b62c1810c87cf)))) (q (q (q (w 0xf9e1f38805920e 0x10cc21785831935 0x274c0c18fda93f7 0x243407a8e1b120a) (w 0x1ee4480847d0926 0xb5c39d8f5b0d16 0x2a343b2875f0802 0x43435584130ace)) (q (w 0x23f446483cd043a 0xc2c18d80249513 0x2a242e18c2f2022 0xf9c4fd8907021a) (w 0x23241e6856711ea 0xf9e489801d11fa 0x237213ec01d04f9 0x124c20789051612))) (q (q (w 0x1d942008cc908fa 0x23f42b3827d151a 0x241c3558413003a 0x3fba13ec8c913f6) (w 0x27ee35887651f5a 0x240406888091139 0x1cec3228d11060e 0x1d7c12e82db05c2)) (q (w 0x3bbc2b38a8d0eca 0x190a170c40f11ba 0x27d42aa890101de 0xb8434884b919ee) (w 0x1140bd89fb121a 0x1a6c77788dd0496 0x172c4829011081e 0x104c47e85670b86)))))))) (q (q (q (q (q (q (q (w 0x181413e8629085e 0x4342c588c9043a 0x51c81140ef803a 0x1e9420c8def02f6) (w 0x182c42287fb0f62 0x4342c588b501de 0x23241e68567043a 0xf9c402801d11fa)) (q (w 0x32e408640ef9226 0x2a6c0c08ca4828f 0xeb41d7831b0642 0x1b74486877f1112) (w 0xbac422883d0df6 0x43474c8c6f04f6 0x8742eb83690ada 0x23f446483cd0ace))) (q (q (w 0x20140a380ef003a 0x9f62178fb681df 0x224c60b8a971dd5 0x5d481e876485c3) (w 0x1b8c1d683b3078e 0x211441d877f05c2 0x2534366890101ea 0x159c506840711ea)) (q (w 0x18a4485901111fa 0xf5c4c98e9885c3 0x23f42b382e11226 0x85c07788ff003a) (w 0x32e446485ed120e 0xb86485810d0b0e 0xbae589833121d1 0x2c9448084071299)))) (q (q (q (w 0xbac48682e1120a 0x7447e890b0c52 0x23242f68907042e 0x404407788ff021a) (w 0xa6423e868a85c3 0x1dfc4f283b309fe 0x1b9430588451076 0xbae0c18c730b96)) (q (w 0x101c17580611209 0x7447e85670d56 0x241c10b80ef11fe 0x43465c88c90bda) (w 0x41d470742e185c2 0x2114637877f0dba 0x244c1eb8e990bae 0x23242b3821705c2))) (q (q (w 0x3bc47f801d11fa 0x383a00ec5ed120e 0x162c08640ef840a 0x7600e88b5042f) (w 0x286a170c9b51139 0x1c8448142eb87ae 0x10aa00ec01d07cf 0x160c1f344ff8086)) (q (w 0x291a2f6c7191222 0x8ac30445958b2a 0x3e40a385168c13 0x6940ef81dd0976) (w 0x32e20a3c52f003a 0x43d40ed810d0976 0x3b94297814707d2 0x51e00e81a51be2))))) (q (q (q (q (w 0x51c65085870219 0xf9c10b801d07ce 0x85e10b83e6828f 0x1d9466d84c11849) (w 0xfc465c857d0bee 0x1c84481801d021a 0x2274636856087d3 0x3a28bc40511fe)) (q (w 0x5d40d081eb17c2 0x356428b807703be 0x1ec4808801d083e 0x43465c8951108a) (w 0x159c0a389051226 0x23fa0d0c5ed120e 0x337c06182b511f6 0x9740958a3f21fa))) (q (q (w 0x1ec5d989f5113a 0x1a425d84c100ee 0x172400e81a1184a 0x254442287912022) (w 0x244c086857d1972 0x240c105856707d2 0x51c48288b50e42 0x23d2034c5ed120e)) (q (w 0x243423e8f311b5a 0x23fc36d8bbf1c32 0xf1c1f2908d0eae 0x1fec08690110b92) (w 0x254441e8889108a 0x97c71086488343 0xbcc21b830b113a 0x25c39a82ef118e)))) (q (q (q (w 0xad434588f50532 0x243448084e1147e 0x12dc25f8be513ea 0x161c0d08069097a) (w 0x4343ea8a251972 0x2544422883b2022 0x240c1f489130b92 0x85c45a820b0e42)) (q (w 0x742b38147120a 0x1a646e85ed120e 0x47c27b8e1f0ac9 0x25e487f808121fa) (w 0x12fc48289f5134a 0x162c65c85e7096e 0x20ec48187b113ca 0x159c3058721108a))) (q (q (w 0x23742f68907003a 0x1a62e1806911fa 0x22d447f83a109fd 0x40420a3c20b0422) (w 0xfc120406980d2 0x75c1f983f71b52 0x51c45a88ff113a 0x1a41058211041e)) (q (w 0x23742f68907003a 0xc840124069821a 0x1dc12040258616 0x10ac1fb803f197e) (w 0x74c12041478742 0xfdc01f814702e6 0x102446e82051192 0x51e0fe83a10856)))))) (q (q (q (q (q (w 0x68646485c300f9 0x2c720ebcc6d1291 0x3812092c1250ade 0x3812108c20b0446) (w 0x85e464821503fe 0x22d410889070be6 0xb861708906856b 0xb821f2c21d0432)) (q (w 0x23fc70782050402 0xb8615a820587ca 0x23242f98e07120d 0x1b5c00743e585c2) (w 0x4cc2c488bb010a 0x3f8454743e98082 0x26c7fc4085810a 0x30ec0208085152a))) (q (q (w 0x4c40e48a8e810b 0x21661d808518d6 0x7ec069806f1529 0x2142cc89aa8393) (w 0x902042cc3b07d2 0x272c6d4824180ea 0x23fc1fd84ff072e 0x227402080850d76)) (q (w 0x232461d85f307ca 0x2160fe82b505c2 0x272c6d481610481 0xfec27f83971aee) (w 0x2140fe86bb11fe 0xa3439f4241936a 0x2a545d3816b0ec6 0x1bc4f881c50396)))) (q (q (q (w 0x102406c80d30392 0x138418d864e856b 0x240c324890d1212 0x261456b86d51222) (w 0xe8c143829500ee 0x9740ed816d051a 0x3fa47f68111212a 0x240454a89f1001e)) (q (w 0x2a404d80a111ea 0x241c15a8081014e 0xad620488ff136a 0x27c47f48fed04b9) (w 0x90415a803d007e 0x2322120c08503fa 0x22d2102c241040a 0x241a10bc205042e))) (q (q (w 0x102447f82231f0e 0x88e10288b5010a 0x23741058861120d 0x81445a82170446) (w 0x3c4c30b420583fa 0x81c10788b5120e 0x227404281fd11ba 0x241a10bc409040a)) (q (w 0x23fc11282238c32 0x2140fe82170483 0x3812042c205113a 0x21446482010432) (w 0x241a042c205113a 0x186c077c8c901de 0x7fc45a8a0b03fa 0x3bc464840911ba))))) (q (q (q (q (w 0x10cc29f8aaa81df 0x22d4505861a83ff 0x87448381fd042a 0x3be46480ef11fe) (w 0x7562c781d50c39 0x5ac54a86bb010d 0x72484d408783fa 0x21c08b81c51b52)) (q (w 0x36403b806f03aa 0x21e07781fd01a6 0x3c47f8c6b0d75 0x74c0e281110856) (w 0x366077806f03fa 0x42620e4c5a70b1d 0x3bc0fe80db181a 0x3240a389aa83a7))) (q (q (w 0x241c35d88ff03a6 0x3c58d80fb0392 0xac0b980ef152a 0x72604381fd02d6) (w 0x50c0ed80691841 0x1bc04f805f00b6 0xac0e4800d0136 0x3bc0fe817302d6)) (q (w 0x168435d4069810e 0x3bc6d488ff02e7 0x1dc0ea80d88393 0x1a407781fd01b6) (w 0x3bc08b81c881b3 0x1a40888c0301b2 0x36a034c0ef010e 0x7f41cb80879b52)))) (q (q (q (w 0xd740548b8c81b3 0x300c0ca89b303b6 0x36447f86bb01a6 0x261448880770e32) (w 0x3bc0fe85850b16 0x57e034816302be 0x65484c837b11bd 0x5cc0e4c163081a)) (q (w 0x1a4077808503fa 0xa3460841d391fe 0x296406d81e303ab 0x3bc0fe8f7f0be2) (w 0x81660180d28403 0x7f40e982010d76 0x58e47f806902c6 0x163c35d81c90409))) (q (q (w 0x3bc04281fd02c6 0x3c3a0b1c8ff00d2 0x57c077816300ee 0x272c03a80d882bf) (w 0x36603480ef02be 0x4440e28c6b001d 0x3640fe8a9502da 0x23fc0b980ef00de)) (q (w 0x1a407780751396 0x34471c81d882bf 0xe5c1ce8da907ee 0x3460aa80ef03fa) (w 0x426452c81d501b5 0x3c35d80fb1efe 0x55407781fd152a 0x1a40af80d111fe))))))) (q (q (q (q (q (q (w 0x3dfc0868c2082c7 0x16c35d814303b6 0x3404d809f00be 0x3bc0fe802b02c6) (w 0x57c06888ff02aa 0x57c0fe80d300d2 0x7f40af80d28057 0xe9c14680da81a3)) (q (w 0x34460186bb1efe 0x5c40af80690826 0x7f4015816d0222 0x23fa034c0ef01b2) (w 0xac0b88069010e 0xae0fe80d902be 0x33f4088803703b5 0x23fc35d81331806))) (q (q (w 0x3bc0fe83f70e32 0x3c02e82e680d3 0x76408c8111086a 0x357a043c0ef03fa) (w 0x76c034caab00d2 0x4b408880a902de 0x23fc1d386bb1806 0x7f412d808707ee)) (q (w 0x5ba043c91101de 0x300c054812d00d2 0xdec1f988ff0d76 0x97408b909903b6) (w 0x244407781fd010e 0x5a42af89aa80d3 0x3ec08183f70856 0x16c35d800f11fe)))) (q (q (q (w 0x3bc0fe806913e2 0x32c01f803d0082 0x398a034c02b018e 0x242c48686930902) (w 0x21e1718a4d0da6 0x19ac62d8be91215 0x12f428984f7121a 0x7fc3d781071ef6)) (q (w 0xe0c1ba816f1556 0x21c12e839b12c6 0x170c65088e9120a 0x240484c81db079e) (w 0x4b408888f51436 0x29c04d80a913e2 0x51c47f86bb1806 0x244c0fe890700d2))) (q (q (w 0xf402080ef010a 0x31c0658081007e 0x1a607785a10056 0x35a042c5a101dd) (w 0x14a41c1825d05b6 0x328474e87211526 0x4b4481856900de 0x7ec0a98133152a)) (q (w 0x374447f86bb13e2 0x10407781fd07ee 0x1a4015803f007a 0x3d2454a403f810a) (w 0x7f44f881fb02a6 0x1a4015803d01de 0x57427f403d807e 0x21401e86bb11fe))))) (q (q (q (q (w 0x106015803f03fa 0x7f4034804301ad 0x21401e86bb11fe 0x1d44e58aaa80d3) (w 0x3bc0fe806900ee 0x21401e86bb11fe 0x36a421540418082 0x3bc0fe811702c2)) (q (w 0x1d4067884880d3 0x23fc034804103c6 0x21401f803d0d76 0xae07781fd0056) (w 0x102446e820f0445 0x904015889d03fa 0xf6015889d03fa 0xfe34984811199))) (q (q (w 0x8944838f3b1bbd 0x227407788ff18aa 0x383a020c03d0056 0x23c2034c907041e) (w 0xf402080690be2 0xae015889d01de 0x1e7201ec1fd0c31 0xd2429440418b2e)) (q (w 0x358c2c989aa80d3 0x3b44077803d1bbe 0xf41088906807b 0x26aa015c02b116a) (w 0x4a01ec7d71efe 0xf2009c8ff11f2 0x23e4666403d847a 0x38ea042c02b11fe)))) (q (q (q (w 0x21e11f90b90be2 0x29e6d18f390ac1 0x16ac33b874f0e71 0x20dc42d88811226) (w 0x1b9c636864d17ee 0x39dc47a86490c3e 0x3c47e80b3005a 0xac27b850f126e)) (q (w 0x4114486402d8102 0x47c51e830b064e 0x1244482802d0aca 0x242c46e847d2192) (w 0x35440408a4713ea 0x2adc6b185811ce6 0x23fc47c8bfd0ace 0x26bc0868db7010e))) (q (q (w 0xf444e802b1356 0x34c4535402d9222 0x54425c86a70182 0xc2c3cc881b0da6) (w 0x28f43d587ad121a 0x237487e8363054e 0xac47f88f9148e 0x240445a803d113a)) (q (w 0x2adc2f68567005a 0x47c4d585811ac6 0x26ac6b185652172 0x2ce046864a810f) (w 0xc9c7388c3d105d 0xac486807309ca 0x137c26640c19202 0x48c40f88331ce2)))))) (q (q (q (q (q (w 0x294c79c8c6d0fe2 0x23f420588f50632 0xac4858481126e 0xbdc67640c79202) (w 0x1a9c7128a450da6 0x30406386231282 0x186411f88ff11f2 0x22d401e889d21fa)) (q (w 0x1c6c4d789a9005a 0x16046b18ab71222 0x21c6da890509ee 0x2372043c9ab0bda) (w 0x26ac2c08087148e 0x23e41e38418810f 0x75c47a40c191fe 0x23744d288fd0816))) (q (q (w 0x133440f87b1148e 0x160401e889d0056 0x12044d58087086e 0x7ea063c02d1202) (w 0x22c46e822b13e2 0x17e400740cb8102 0x242c0638905033e 0x32c2aa8d630bda)) (q (w 0x26bc04384530ab2 0x227401689011356 0x193403840c7807a 0x243447f88f916aa) (w 0x269c1fd82f71c2a 0x1aac3b288eb0776 0x188c5c18e251aba 0x15ec0438555018e)))) (q (q (q (w 0x26bc55b8d630b02 0xf444e802b1356 0x1c62f6802d1202 0xda043cdef11e9) (w 0x1c2063c9ab021a 0x8ac7bf91310b2a 0x33e01e889c8197 0x3464b78a251189)) (q (w 0x3663268659140d 0x1c84481814d16bd 0x1a12077d011021a 0x34b463a848f1c2a) (w 0x1c0c30a84350e76 0x59444a862306ee 0x1fcc4448752822f 0x1a4c66783cf025b))) (q (q (w 0xac37b87011226 0x6344fc8904828f 0xf1c20d414d82ea 0x25bc48987f11a12) (w 0xc9c0a681eb0106 0x2af46d18bcd11fe 0x237401585970b06 0xf444e80ef0196)) (q (w 0x45c4858de1121a 0x3bc47e81651bbe 0x24145ff8978822f 0x18546ef85df0886) (w 0x3c5c3f8858312de 0x23740158327199e 0x243401e889d0196 0x17cc5af8f1682a3))))) (q (q (q (q (w 0x2f3447f81511226 0x181a08bc8fd022e 0x2a845af83c71b46 0x32620a8c5f31a12) (w 0x289448284c90bbe 0x25dc3f88175031a 0x237401583cf199e 0x54e19384e50196)) (q (w 0x23740a981511225 0xf444e80ef0196 0x54e1fd8d0882a3 0x1e2c47a80031215) (w 0x2424015866104ce 0x97403d8c248007 0xc1fb84ff0732 0x206c05b8437087e))) (q (q (w 0x368c39183630f5a 0x160c55e858d1206 0xac30b85970b26 0x23fc11f889d01de) (w 0x237401e90fd02a2 0x28c2001c9010196 0x63448188310a9a 0x170c2ef8905006e)) (q (w 0x240487e84e50006 0x2374015890d022e 0x227447e80ef0196 0x1fc47b54003807a) (w 0x3c5c4b783cf1626 0x377c68383631226 0x165c2c9858d1b46 0x237401e889d0056)))) (q (q (q (w 0x1ee06580ef1202 0x2de36a828d0c6d 0x278478b86591fba 0xc47e88ff00f6) (w 0x1b544b5887280f7 0x3bc03d8f170cb2 0x177c01b407b8006 0x1ec2c18615022f)) (q (w 0x198c31b407b81de 0x27846f0815191e6 0x242c2c188ee82ab 0x341c0a689130106) (w 0x164c55e858d0c26 0x2f3447f8f7f02aa 0xf444e800300f6 0x3bc06588dd0056))) (q (q (w 0x2784016400391fa 0x43f203dc003005b 0xac4d2814d807a 0x1ec47e80cb11ba) (w 0x5d45da80ce82bb 0xac4818db50b7a 0x3bc2ef80cb11ba 0x32c0a688dc819f)) (q (w 0x27846d1414d80f6 0x33c2a2814d03de 0x2374015815d120a 0x33e03d89010196) (w 0x25bc3f889e10109 0x33e47e8003019e 0x45c4a9858500e1 0x26ac03d800301de))))))))) (q (q (q (q (q (q (q (q (w 0x244a03dc003019e 0x1852067c07b10c2 0x17cc067823900e2 0xe001807b1226) (w 0x186a03dc40b1921 0x33e4f08f7f00e2 0xc0778117014d 0x8fc47c88ff113a)) (q (w 0xf401680cf0472 0x1fc2053c0cb11ba 0x29c30a411781a2 0x29e067823900e2) (w 0x3d5448286e719ed 0x3c5c0008bb321d2 0x368c51e89130712 0x184c18c8d071206))) (q (q (w 0x164c2c18abd0b1a 0x102c0aa88f515de 0x32c46e802b014e 0x227407780030752) (w 0x8fc47f8239007a 0x27b448540a7819e 0x416e89050d26 0x23d44638913058a)) (q (w 0x102c52487d11a12 0x1eb41e3836702ca 0x272451e8f170e46 0x32c46e802b03de) (w 0xc9c07780030752 0x33c11f88ff121a 0xb4393803d113a 0x240c6d18545014e)))) (q (q (q (w 0x2bbc067823916be 0xf4001802d0816 0x111a0a6c0cb11ba 0x2a8c64f813b005e) (w 0x377c30981651e2e 0x33c11c80cb029a 0x11b2016c0ef005a 0x11f46da84c91b46)) (q (w 0x53a017cdf11dca 0x1c04038882f022e 0x3bc001802b17ee 0x8fc47f83270472) (w 0x32c46e90fd019e 0x2434016890109ca 0x53601e889d014e 0xac0388117105d))) (q (q (w 0xc9c11c80cb11ba 0x1394067823f11fe 0x29c486802d1202 0x1072038c03d113a) (w 0x3443f8886310ae 0x237401580710b06 0x8fc47f83270196 0xb448084e5019e)) (q (w 0xf444e80a7121a 0x534000891280e3 0x3bc015802f120a 0x43f411f80030752) (w 0xb448084e511ba 0xf444e80a7121a 0x8e406580711206 0x184c01c402f819e))))) (q (q (q (q (w 0xd8c01787ad1bbe 0x240487e80711b46 0x23fc053890d005a 0x2274067823f0472) (w 0x32c46e802b007a 0xbe2498df0805b 0xe64d785831e2d 0x428a01ecabd1e3d)) (q (w 0x1acc5648be705b6 0x29e004895e80e3 0x1572065c46f1cc9 0x33e0698e1f08ee) (w 0x45e3fb8a490d8d 0x26ba0a6cd3d1359 0x17940a6814f98d2 0x33f20a6c9110bc2))) (q (q (w 0x32cc4158d2b01fa 0x57665c89ae82ab 0x3520afcdb515ea 0x138c486889d1746) (w 0x2cdc306416189c2 0x23fa0b0c02b02c2 0x3b1c11982eb14c2 0x2dfc7be838902b2)) (q (w 0x177446489131586 0x1640b08907005a 0x10dc239890100be 0x33444fe8ca9001e) (w 0x10d42e1847d02be 0x2a942de889915ea 0x330c6da802b19e2 0x20ac7528cdd0dee)))) (q (q (q (w 0x2bd20afc62502aa 0x2b0c2ed8cf7062e 0x20ac6da8583156e 0x1bac66e41619c02) (w 0x57a0b1c1551056 0x334469e800f1c3a 0x36d467e8af51972 0x5a60aa882b1d4a)) (q (w 0x34c06a8da90495 0x159455c802921fa 0x7ac0f6811f0102 0x6ac4b788dd0056) (w 0x1fa42b3860b1076 0x180c66384bf19a2 0x5a40ba81a5035e 0x330c6da802b1586))) (q (q (w 0x21e42e1860502aa 0x1ec408f81ea82db 0x182c2f288451c46 0x159c0b0890702da) (w 0x6ac66388dd19a2 0x5546da802b035e 0x5340af41618b86 0x33c455780330c8e)) (q (w 0x21e40b48ac319fa 0x29c0af41699b6a 0x5a4007840b1c3a 0x3a946da8cfd15ea) (w 0x29e43c81551056 0x58c053817502c1 0x175c2708c82814f 0x2b8c5d98913121a)))))) (q (q (q (q (q (w 0x237401586050b46 0x10141b088fe82bf 0x3043b241618056 0x1fc40b0891317ae) (w 0x160c01581eb12de 0x47c09a815f120e 0x240431284530aca 0x10cc67b848d0926)) (q (w 0x5d469880a7085e 0x3b944648cd10b7a 0x3066da8a7f11ba 0x57e3118a4f160d) (w 0x243441d8ad51e31 0x23d47de882d12de 0x189424c840b1202 0x29c015811f02be))) (q (q (w 0x23242b38abb1a62 0x36d453f88dd1dca 0x33440608ab7120e 0x23d46e488848183) (w 0x2ae421b89010816 0x29fc46e80c10aca 0x5d4698847d0056 0x2432060cdb50b7a)) (q (w 0x32e459c84e10cda 0x3474249867f120e 0x112c22989010c4a 0xac2b28ab9086e) (w 0x34c423e80a71b6a 0x5720b0ccd10ace 0x2abc69889410926 0x36d40b0803319a2)))) (q (q (q (w 0x24045d9811a8067 0x57c5278cf704fa 0x241c41d80330c4a 0x1e5c0f5802d12de) (w 0x47c09a813911ba 0x33442b380c102c2 0x29c015800b1576 0xce6da85bd02ea)) (q (w 0x3062a287270f65 0x131c33b86c10e71 0x1fd4512889310fa 0x161447c88470fe2) (w 0x3044888d75120e 0x101c36788ff121a 0x24404a88f5000e 0x2214315863d1b92))) (q (q (w 0x124c48084571216 0x14e421a8cf7091a 0x10dc23785670dee 0x159456e88c90a52) (w 0x67c08088fd11ba 0x37468a81a701f6 0x5d40318033001e 0xac69885bd08fa)) (q (w 0x1e053861f1b6a 0x31bc1d786f700d1 0x244c01588fd07ae 0x1a66e485608067) (w 0x240401584371152 0x6ac46e8c8319f6 0x232461081750066 0x36d46508a0d1a7e))))) (q (q (q (q (w 0x21143bf84e10b86 0x1c084890701ea 0x30601585671202 0x6bc0078aaf1c79) (w 0x23fc1c888f48203 0x4ec2028803081e 0x296c23e8009186a 0x6b431581011132)) (q (w 0x6dc301814d0c4a 0x138429b80a70a8a 0x20ec51288450ff6 0x2404084890701ea) (w 0x340c22d802b0ace 0x388c2c389110b12 0x36d400380c1085e 0x2c3c0a7890a8203))) (q (q (w 0x694489889908fa 0x187c08088c90bd2 0x3d441d8893014e 0x159c4808109120e) (w 0x161c003842f0056 0x188c48541018182 0x187c4898b0f135e 0xa846fb411b921a)) (q (w 0x242c830867d11ba 0x46c2f4814d1192 0x21143d880a70c3e 0x241c07a883b1126) (w 0xac2b389010212 0x47c2c488b50b0e 0x1c060842f1c46 0x243408088fd1b6a)))) (q (q (q (w 0x320c50188dc8203 0x11f4610817501f6 0x10bc711811f0202 0xac48684e10182) (w 0x42448385c31b6a 0x23fa060c901000e 0x10244648f7b170a 0x241c2b385c30336)) (q (w 0x2322080c0070212 0x388c2f385e50066 0x40446e81eb023e 0x1dfc3d88db502ea) (w 0x424483860b108a 0x1c2e185670056 0x214489403391fa 0x232444e85e918ae))) (q (q (w 0x170c0158b230172 0x23fc185882e810b 0x21446e84091ef6 0x47c23e8cb9130a) (w 0x33c467e889915ea 0x1fec6da88fd0066 0x241c30588450f62 0x170c2b3802b0212)) (q (w 0xce0608901000e 0x13c44e8c570025 0x22d40f580b903de 0x33f465c8985023e) (w 0x11f42db84b719e2 0x21143cd87b10ff6 0xac08489070c16 0x240400385c30ace))))))) (q (q (q (q (q (q (w 0x304019840d11ba 0x5d403481ec8027 0x103446e80131842 0x182c42287b10066) (w 0x159c0158109120e 0x662009c0070b86 0x33f4007811f026e 0x21143d885b70936)) (q (w 0xac08489070c16 0x4c00385c30ace 0x2372019cabb0102 0x2cac0f6800f034e) (w 0x2aec019889902ea 0x21143d8836d0102 0xac08489070c16 0x4c00385c30ace))) (q (q (w 0x18946d5894a8027 0x33440538db5175a 0x241a019c01315ba 0x244c2ee87b90326) (w 0x25bc444883b1b8e 0x1a2c59186910f52 0x33ac47e88dd1192 0x3c70e81a916f6)) (q (w 0x170c01585b701f6 0x2b7408f8cd1000e 0x29c3118efd1202 0x13e6da80130066) (w 0x25404887770c65 0x131c266860b09ae 0x1eb44b7881b1076 0xec2b8885e80d3)))) (q (q (q (w 0x20ec443860d0c16 0x26bc746890c810b 0x244c0428a2511ee 0x23f459188c90bd2) (w 0x1a47de88f50816 0x10dc00385c30056 0x116c4808671023e 0xcc4fe862308ae)) (q (w 0x22d406e867f08fa 0x3c09b88dd025e 0x2eac29486f7014e 0x2b740278899093e) (w 0x1a66da801319a2 0x1ea4042c8890ea9 0x102c47e8b2307ae 0x23244898b0d11ea))) (q (q (w 0x1a4483802d0bba 0x4dc29488dd0dee 0x11f424f800f1756 0x36d4015804f1132) (w 0x10dc66880070b86 0x4c56e811f13fa 0x36f2027c0331202 0xec46e890d04f2)) (q (w 0x223c3d889d31646 0xac3aa8c6f1122 0x240456e811f0b86 0xf5c56289070066) (w 0x28344898ca11192 0x27f405386250892 0x23fa034c0070026 0x12446e840910ea))))) (q (q (q (q (w 0x14a43ca83491222 0x23f41eb80690dee 0x2b742e18db50056 0x241c65088c90c7a) (w 0x11245068913158a 0x4c4fe80a70c4a 0x1582003c04f000e 0x3c5c9847d161a)) (q (w 0x1c20681ad11ba 0x33446da802b009e 0x2b7408f89fd086e 0x1e01989010026) (w 0x243c4648e951139 0x240a009c02b005a 0x26aa019c0070e46 0x122c2548bfb0d1a))) (q (q (w 0x318423e8051102e 0x1c2d288f70996 0x188c27086bf0ce2 0x20ec2a580f4809f) (w 0xcc484804f144a 0xce00389030056 0x3a0416f8c871fb9 0x188c1fc89ab1802)) (q (w 0x3332027c4c5000e 0x13c78b40518712 0x240c0938033121a 0x3f1c7b94033800e) (w 0x13e35285dd0eca 0x13c4898d3920e9 0xc8c3f187f1137e 0x1ea44b7830b063e)))) (q (q (q (w 0x43f447f8bb50406 0x1f644878245113a 0x7946d184c50056 0x5ec0038903024e) (w 0x13e47e802d1192 0x241c02780131219 0x7946d188fd0066 0x15444814013800e)) (q (w 0x432009c013000e 0xce314890d21d2 0x1c840868cb91205 0x1a66d3854e809f) (w 0x134c1458307069d 0x29e2268d111cd2 0xb4414183670fd5 0x2d6c4cf8f311912))) (q (q (w 0x292442287fb09c2 0x2e64a480f5107e 0x13c4a680610c51 0x186808891307ce) (w 0x1aac7678ce71049 0x2c7a060c5f70926 0x349c46e8dc902ea 0x23fa080c02b1cfa)) (q (w 0xf1c1fd80f51782 0x12e45d98765121a 0x30aa08dc5f70056 0x404270890d0d62) (w 0x240406086290236 0x742b3901100c2 0x13c21785ed120e 0x186086891311ea)))))) (q (q (q (q (q (w 0x2343078a271ce1 0x40444a6890109c6 0x30647a802b0c52 0x274c2ff82131219) (w 0x23fc18c841b0ff2 0x1d9412e83c707f6 0xac3558ce7151a 0x244c47a80c10bee)) (q (w 0x1ac45d990108183 0x17b448384e1121a 0x25348084101809e 0x123c0a7c629029b) (w 0x24040aec897009e 0x244c1f3810d0202 0x11346a886288203 0x20920a6d011029a))) (q (q (w 0x23d43558ce70236 0xf1c2e7411b8bee 0x2e2437186e11dd2 0x46c48586cd0902) (w 0x3e4c46e82290702 0x2794449814d1202 0x20ec80887b10efe 0x1dc080860f108a)) (q (w 0x4342c580c1113a 0x159c47e8061120a 0x23d42f689070056 0x13c00e89130bee) (w 0xac05c406187ce 0x53c48040b98752 0x10cc5e8890d0172 0x17b448388f5085e)))) (q (q (q (w 0x1aac1f38567036e 0x17dc03083f10eca 0x1860278913003a 0xca05ccc370995) (w 0x434027890d1c26 0x8ec27f4033a022 0x198464488ff07ee 0xac2b3864d0e82)) (q (w 0x26ec32440c18d7e 0x36a080ce1f01a6 0x10dc32482fd1376 0x36e08080811152) (w 0x23746e4831b0501 0x36c11d822911fe 0x131421780770182 0xac07a884509c2))) (q (q (w 0x148c13740c18ace 0x11ac34f804d00da 0x23406180c520a6 0x2274824831d1a4a) (w 0x1e445128a490182 0x211441d883f0faa 0xac2b384e101ea 0x17b4483801d036e)) (q (w 0x18447a804f0952 0x1c84481858b0e4e 0xce8088033021a 0x136390815d1205) (w 0xce02680331201 0xca026c3331625 0x13444e40618816 0x240427084e3121a))))) (q (q (q (q (w 0x2ec54b83ae8183 0x1dfc2d88d750dca 0x292441d89e5108a 0x41a205dc0f5107e) (w 0x1aac3b2868b078e 0x2ec23e84811216 0x170c2e4896d1226 0x3d4422877f11fa)) (q (w 0xb1415440bb8056 0x3b8c37283af0766 0x1dd43e480bb21fe 0x4843bf89e50ed2) (w 0x3d459d88451076 0x244026890d09c2 0x39cc48090fd012a 0x40440c6802b0102))) (q (q (w 0x23f41f3858b116a 0x13c17488dd00c2 0xcc2b385ed120e 0x36e0558e728177) (w 0x13842798901113a 0x2544489900b121a 0x269458f896f1076 0x159c0c690110176)) (q (w 0x13c2f689070056 0x18447e88dd0066 0xf0c06040bb87ce 0xc2c19891048183) (w 0xac0348b131226 0xcc027801d0bce 0xac6678df280d3 0x46e20380328203)))) (q (q (q (w 0x1a4c3268ca30ea5 0x222441f8a49181e 0x9c4261414d907a 0x242c5e584930dba) (w 0xe2444e8077029a 0xf3c6668325064e 0x40408d88ff1bca 0x162c45a82e91226)) (q (w 0x22243bf801d0bce 0x24341e18901107a 0x183c42287fb00d2 0x13c01983e70182) (w 0x17b448385670056 0x23f405d89052022 0x48c7a9410180c2 0x3540408b1f03de))) (q (q (w 0x9444e877100ee 0x106c1c7830b064e 0x1fec6f287b11882 0x96015860f108a) (w 0xf1c3b286b919f1 0x1a6c77788a3004a 0x162c45a88dd0c52 0x1a4486801d0bce)) (q (w 0x30430788450ff6 0x241c2b3802b009e 0x23fc03088fd0bda 0x24141f38101080e) (w 0x9601990110176 0x1aac78a81cb0985 0x4040128adf0926 0x2414027801d0bce)))))))) (q (q (q (q (q (q (w 0xcc207810d0176 0x961ba8358803b 0xcac7ee8d7b16e1 0x2ab449a4033865e) (w 0x221c362404f9476 0xb2415540618ff6 0x2ee4ea841c80d3 0x133a060c5c30075)) (q (w 0x28f2080cbcf1332 0x634471411b8616 0x18c0ed414f92f2 0x8d42fe405980b2) (w 0x576121861c80c7 0x13e0278a3b1229 0x50e07f8a790285 0x3fc007849d099d))) (q (q (w 0x57e0a1855b026a 0x3fc0af8d190275 0x28d20afc1430aae 0x156c267416185d2) (w 0x29e400741638286 0x58e0b1849b01fe 0x2e7c219815f15c1 0x58c0a185570ab6)) (q (w 0x156c281810082bf 0x241a080c15f0286 0x57e44e890d133a 0x3a0b1c7011595) (w 0x4042ad80ff132a 0xb412441018286 0x18645628dfe8287 0x4fc1178f3b0c36)))) (q (q (q (w 0x7cc269416981fe 0x4042ab855b0c36 0x5b453c816882db 0x20a42a941698202) (w 0x16cc74e416d8c1e 0x4fe53c813e82df 0x156c00780ad09a5 0x4fc08080ff0272)) (q (w 0x123428a413f81fe 0x127454a41718866 0x26aa0b9c101027e 0xf3436841938e8e) (w 0x232447e85cb0712 0x23fc4828193120e 0x102420681f500b2 0x145425385350a66))) (q (q (w 0x5bc0b4835b0a36 0x40409f813302e2 0x4c46c5817301fe 0x16608080ff027e) (w 0x1342098ca431e2d 0x40407f8a0100b2 0x188c696800e80b3 0x4fe02c8d928203)) (q (w 0x244a0b4c0590ab9 0x241c48288fd0962 0xda0b7c8dd0056 0x8dc27f41718a32) (w 0x19944e2417387ee 0x66619b89588327 0x30c0f681bb00d9 0xbc2036c78f0efa))))) (q (q (q (q (w 0x213403687d31872 0x1a54403842d0f12 0x149436486cb0d2e 0x5a036c31d08d2) (w 0x31400f80e70f06 0x52417881ef03da 0x21b43ea87b10f22 0xc742ff860d00da)) (q (w 0x1f0c3188264802f 0x7c07382770eea 0x7bc0f680c50d96 0x1ec43c88a4905e2) (w 0x5c422883f0faa 0x1e3c0614017863a 0x26f4463804b0fa6 0x20400b831d0546))) (q (q (w 0x12e65c83bc802f 0x32d4634406d9a9e 0x14f436c40c38c46 0x30c46328cdd086a) (w 0x12644fa40c58c46 0x6ae38184348293 0x19842aa825319c1 0xed412e8d5b138e)) (q (w 0x25020d6c3ef07d6 0x160c1de41b784d2 0x716311894c8377 0x126454388c11951) (w 0x178460941c99b6a 0x316406183f88397 0x21746558cb883a7 0x2fc436241d58e02)))) (q (q (q (w 0x7ce01b8b5e83af 0x28f20ffc3cd20e5 0x293c25142018102 0xde41df86851c4a) (w 0xa2c6d98ebf19d2 0x39dc005800900ae 0x332a101c9410c46 0x2d1446442058c46)) (q (w 0x237447f8913120a 0x1bc4206823d0dee 0xb542138a210686 0x186477a86d31022) (w 0x311421a80731c4a 0x81428a8e73006e 0x15c145820309ee 0x2400586231cee))) (q (q (w 0x10d2108c94104d6 0x2ea4381873b101a 0x188c10883770cbe 0x8464a080570516) (w 0x311453a8a8b00e5 0x81428a8e73006e 0x39dc1088d0d0406 0xa2c31180090016)) (q (w 0x1852101c94100ae 0x39cc6348211806e 0x250418083071c4a 0x84e101862315b6) (w 0x128a10ac5091a89 0x81428a421789a6 0x389410b800d19d2 0x102c18083071a26)))))) (q (q (w 0x80c3118adb1282 0x1d6430a42038426 0x2e0c5b2807a8427 0x3428a8ce90426) (w 0x11c422484a31786 0x344c5ee8435088a 0x80c3118e2518d2 0x84e634861480f7)) (q (w 0x188c03d88791c4a 0x1d6401b8bc280f7 0x40210bc61510f2 0x10d43838aff0a12) (w 0x188c10b8451088a 0x40610186ab18d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,15101018269),(2,282282367409977582888639881256),(3,14698602610),(9,71032472413995956953145367),(10,2535541388330094334811160543748113),(11,2900664380113412069922025073008657),(14,1777779),(17,60452784991338113027678348),(18,103916332540019),(21,33),(22,1843357),(23,8670960626971792859293),(25,9187564043225642967215),(26,1085481322133446801),(27,995415378846400626),(28,15436882137),(29,12987016787981905813536),(30,15101272268),(31,309519165923762285324668370958),(32,1121520014421336178),(33,1581233),(36,4612122900030191558685),(37,1121523315238363340),(38,1121528813869981841),(39,1135012671697158205),(40,11806749441829015871520),(43,1058473471284658290),(44,14161666199),(48,8783303496237146274366720655712288),(49,66496713050082214595928203),(51,113813211979915),(52,10994750418568285085706),(53,9887873682463994781706),(54,1121528813870309583),(56,1139547611097047154),(57,74962256311735308865028210),(60,76472122120488911333630093),(61,8671010169867101094002),(62,29319845686888028321480733),(63,61661120461090940959932552),(65,309517350985362219609727647761),(66,1878069771875614780),(67,376862),(71,1823983689688825871),(76,23575750664013640577925126),(82,127007485730951),(83,127008761372879),(89,264946674421302480245042307089),(90,4888573282713601545764418247393424),(91,75264524646608067821510808),(92,6775072593529606585026371066912782),(93,1589806406348177440),(94,1044962121572753543),(95,4685796232327918636607165634232434),(96,12987503185538090393632),(97,8892389116448593272946),(98,8892389116448727556210),(99,136354274689230),(101,127008157278374),(103,532377692914555063382530179212),(104,1022603762376443580140264611857),(108,111230362932560312026005648),(109,1040449725315539089),(112,37781108803955435071840278),(114,460080703361113733852280054855622233112601),(118,777460801270952862130324717608),(119,15100780659),(121,127242468005662085500534803),(122,12987016787981637378080),(128,76473302905789154753986674),(130,76473745582602679024566386),(132,1013431426891849943),(134,2031731),(135,13023964301730452537376),(139,1445717610041507888),(141,53497365846896096621805582),(146,240186664709775253519741476889),(149,75264487699076176057335889),(150,1445724207648178236),(152,15436832979),(158,9335020892325443477618),(159,972895730905194647),(160,4612203982417885093917),(161,8301899612819043844240),(163,616568190476937387328619896880),(164,1058472920723677391),(166,7160307139843803676287237167374396),(167,27506087995559712257204246),(168,9187564034978299248792),(169,9335174018563480723570),(170,1017933926738903154),(171,2535585955985303143781221217329166),(173,136904298438801),(174,1013430876934185105),(175,12987588814957059997728),(176,7637843846113057095727),(177,76473745650164371560136818),(178,1121523315909451977),(179,264946977058585738679398121486),(180,972895730905170071),(182,240186967199498103152342990870),(183,76170591758953643837620246),(184,66801195282514881545879698),(185,869295894427836569),(187,1841989291971141638),(188,309519165923789313519502458912),(196,623997044324473749823011897524),(199,9187514500331408580808),(200,76473745587108479151587442),(201,9187564034427402395801),(204,132504910045357),(206,1040455772226838663),(207,990912325082046578),(208,66798907354752407965229104),(213,1121531011081502834),(214,76473745609623726764548210),(217,616562451916671906465533198450),(218,279803768576604378913216659487),(219,8671010155020405497970),(220,76171219020334487509377181),(221,1121523315909517519),(224,58034269075629479643316253),(225,9187564043225642893426),(226,8671010164368804790386),(228,9335110967620418527346),(229,626472924366164547869290889416),(230,9335174030110500823154),(231,986402131606552718),(232,123709554942097),(233,616566986015761324875837718642),(234,9335174030110165229682),(235,517287690242628605853346771535619414253600),(240,1139547609620979900),(244,8892389103253648261258),(248,747788326361744865268194467854),(249,9187491978484712587378),(255,11584848044704326213661),(256,43221496380180544797007894),(257,8671010169867101323378),(258,1058472921126314098),(260,711652313672458273),(262,94905288935630121780789279),(264,8302016736649750888562),(265,8671010169867235590258),(266,1121520566324584562),(269,1139547611097399488),(271,309519165923789306921090277405),(272,105563720744993),(296,2312459644814704246859858249646127),(298,222104838832168),(305,31131758528153741401669642),(307,1121523314097250473),(313,240188176272918688670088126495),(318,1117015867454496920),(319,38884462676264130927638662805811617806),(320,130868618266211813188427790),(324,1139531116678127770),(343,614090803705735664516096958635),(344,9187564039927309656240),(351,1058470171138973835),(355,37782326473739374294351901),(358,710606902395427608525661249562),(359,279803768724232379098615513114),(361,37782510941182860168790047),(366,7464223873909382567510261274902572),(367,136905372786861),(370,9335174030109829595328),(374,11142342363015744405542),(380,581900130853543210723604496545),(392,596724881225056973188738842653),(410,4464548965583463874585),(412,86446239720617418101612566),(414,139104932995265),(418,623994625882480176606483972252),(419,1008925627905581208),(424,9335174025712856965339),(425,99517816004722),(426,1017931725836279922),(430,1040453024588947570),(433,10551893412126692392977),(434,136904298913952),(436,4612122915974116999197),(437,9187451444438664429682),(438,121510599188622),(439,7707625170669437038695704552898632),(440,128150416794022560659816468),(443,1121530463406276722),(450,121510196109427),(451,1581102),(457,10551830369978246414353),(458,9187446934790850691186),(469,1085494517279613073),(476,1139539913039519931),(478,127008090284239),(481,1040451924875927757),(488,11585073224685896048666),(490,309519165923766794971609792538),(494,23878683284360327426474001),(499,1753203),(506,9335133493863415980146),(513,8117553796213009211526),(522,309519165923766780676683456544),(523,8892195436922919960721),(529,9298276030114096889970),(530,240188176272882659873069162527),(532,932353986195079307),(534,216059672625224),(540,26297235985448724523532298),(541,534855082268526168386226962446),(547,113812943519879),(554,65894353330339971014918343),(556,8671005662968670707912),(562,1139547610090717298),(570,100953275899579284265820174),(577,856689267197407851383156326406),(579,309519165923789298674753200160),(580,139104932995288),(592,76171514199764863649734771),(597,32039854998553744164143110),(599,1630361895557537869),(600,309514329630138465305336471574),(601,15200626076826045120544),(602,968391028141899890),(618,8670956121173276352647),(620,817074581993870206836018864138),(621,123323420671523352985853984),(622,309519165923793816569373777949),(636,309514329630174497402702397472),(639,106115490054304),(641,118211795902578),(643,120410819158130),(645,9187514494833447780466),(647,118211661160562),(648,120410684416114),(660,134154512908402),(662,1085496717980688557),(669,1139547608681250930),(672,1121514518809747640),(675,9335133493865563725938),(676,12322825909438941618190),(688,1531950),(692,8117283551094550700171),(693,1837521980254511180),(694,4612122915974116933661),(700,36271058496239748084465688),(717,1035948325181448397),(719,118211594018951),(727,9335092956520511103090),(730,121510397894811),(742,1824008982483238941),(757,9335174024612942643314),(758,15101272179),(762,1139527816330846322),(772,123709756268701),(776,1139534415615697111),(785,129208120270962),(787,15436898419),(788,15705333875),(793,1837521980254421017),(795,9187523502581048737944),(805,264946674421302480245042307086),(807,299615645461887276137289482254),(810,309512515282083774287235506190),(819,19647258389713345988214801),(820,5132066192176010650078611258933362),(822,1117025214578606280),(829,1562808451506716714),(834,1058470170803470504),(836,8670987641972487217325),(838,1139547610694828146),(844,1008911880251703329),(845,1040455773166362759),(848,65288488220254285113467015),(849,37480722275694266527842348),(855,1058458625931436205),(860,9335174029561348718773),(865,1364634672860545038),(870,128655343083563),(875,118210990121095),(879,70730278001249820706267283),(883,134705409843314),(884,134705409581170),(886,124808731189362),(887,73753072219680453824766066),(889,75264229494198740293148786),(890,1040449725315407986),(892,4206258514807447158802),(894,1040455772629491847),(896,139104933027954),(897,136905641074802),(898,136905640812658),(899,139104664330354),(900,136904298463385),(901,132506721591342),(905,3579082724898160984081),(906,9187564034978970435768),(914,1751966233396035670),(916,716158662482206859),(918,75264635322574959376261330),(920,36574175444396339576037408),(922,12322785372643577421855),(923,1020099166546597742856454406176),(926,8043618172539943247899),(936,1139547611097555148),(942,12986944727088460570656),(947,136904700723249),(948,213856219643910),(949,70424098393610353373347857),(950,216055242899462),(951,7969961829223145652376),(953,279803768244540444497489870862),(955,224851335921670),(956,224853617901608),(957,279807093454649707523289243680),(959,3547451),(960,37782916774058281973399612),(962,11843296142911737389103),(963,3318029),(965,71032952232058840738758770),(966,626470506182407361891413753970),(969,279807093454505574191325200401),(974,1121515066619011186),(975,52178324404540922302229504234902249486),(976,3416349),(977,75264155635162102235725938),(979,3023135),(983,1121530462063755417),(984,3547423),(986,216057524879400),(987,1765477032278147158),(988,139104396075240),(989,1837534626316075094),(990,990912328437547147),(991,3186983),(994,3350823),(995,8302021239695461113970),(997,8855486620552029077654),(998,19647258394225192691089440),(1000,3481903),(1002,3547439),(1005,542281209391555010140188172302),(1006,3187015),(1007,37781108803955435071840270),(1008,3383611),(1009,3416379),(1012,9187464955233519591538),(1014,3350845),(1015,26296350451642499535708185),(1021,3547457),(1022,3219811),(1023,10551803340134145040398),(1024,1121524965713928361),(1027,224306009833544),(1028,3579064710499651502097),(1031,240187269024894923367306575878),(1033,1139547609218121885),(1034,626472924403044525217693245554),(1036,11879440430),(1037,3481935),(1038,14508844018487257410486286),(1041,14508844018487257410486289),(1045,1017933926738837618),(1046,279803768576604364068803043350),(1047,11807033183448947097632),(1048,27808651527870649867649038),(1049,124836680667673518697349151),(1050,9335137998015013953709),(1052,927828394320977935),(1056,3023201),(1057,11585118278274758623261),(1063,36271648864107700828045351),(1064,1139544860908806312),(1065,34156139382775536758947882),(1066,2973999),(1070,1139547609688113266),(1071,7707625169460437423097580949741640),(1075,129206509461594),(1076,34156139261156903793066016),(1079,9335174000970690699378),(1082,37783396411922745173442592),(1083,9335169526511208923336),(1085,124259109585010),(1087,1139543212782157992),(1089,24181431311140196295327758),(1090,23879015370781403396653070),(1092,3416445),(1093,8634116677871190270156),(1094,1032479775902164654429017956383),(1097,3383659),(1098,1121525515335147634),(1100,986406529451376754),(1101,1080969473349263407),(1103,1040451924674600975),(1106,29319698112943135964528654),(1108,34155733468823776454246414),(1109,1080987069696835665),(1110,132505983983665),(1112,1040450275608043655),(1113,9298280537014675341427),(1115,96718677764131256539545629),(1117,65289927066290934544212104),(1118,123709554892945),(1119,623995533130323776481479319666),(1123,11142342353119804121105),(1125,1139547609419292786),(1127,8670983143871089336518),(1128,9335169526511544410281),(1129,5111746643766496111482519551737903),(1131,76473450479738444485828722),(1133,1139547609688113333),(1138,12322934001327489499150),(1139,9187564045425673248975),(1140,995415378242396298),(1142,9335106470618532126927),(1143,9187564045424532250829),(1145,136905372663977),(1147,12322934001327489499206),(1148,136352327991353),(1149,1080959577744744497),(1159,123709756219537),(1163,75264635318065312367788238),(1164,12323321301549594304543),(1166,75264635367604908268863694),(1172,2312459644815663473041492771258382),(1173,4564076983260720467581598351704078),(1175,1139543211641249949),(1176,9335174030110903435433),(1177,8855365002463449587776),(1179,27506087995559712257204238),(1181,1121528813870022824),(1182,1032495794575179479080858001434),(1183,12765664863547799822362),(1184,1058472919313989746),(1186,136354475982944),(1192,12987070831177367224352),(1198,37782879903088132489469969),(1200,15200626059232449781792),(1201,136904768463029),(1202,75262532168530987465097330),(1203,309514329630111447007919161370),(1204,309519165923789306371334471709),(1206,1747449987975569480),(1207,3383583),(1208,2629919),(1209,9335174009766783688818),(1210,1058466873409683663),(1211,34155069282443883503108113),(1212,10551947470165694996502),(1213,113813010899089),(1214,1292568830941724704),(1215,8264979067335235330075),(1216,106390084321065885076414496),(1217,1040451924674601102),(1218,119311441690777),(1219,3383599),(1220,12986944725439260139551),(1221,309519467786282299260091490318),(1222,279803768724178316658479456278),(1223,240187873635531824351873859613),(1224,4462655047742924050855373231497355),(1227,1139543212648267957),(1229,15089576277628300705802),(1230,12987016787981905428497),(1231,11806425149669892284448),(1232,14206428078128464511811598),(1233,968386083359498375),(1234,10551947470165694996494),(1235,1085496717980836020),(1236,2031703),(1237,2031830),(1239,2031846),(1240,8597196169775274377330),(1242,139103321661585),(1243,4206091864026900660242),(1244,6490925728341436600939762757861424),(1246,14508844018487257410519054),(1247,11806208973589243486237),(1248,139104596893867),(1249,19647221536763092773609498),(1250,1121523864993988761),(1251,1139547609016713330),(1252,19647258394216945615552526),(1254,139103322169504),(1255,18136064221712409658892305),(1256,14462787817083144306712),(1257,3514721),(1259,309514329630138468605683433504),(1260,8265136759850902552728),(1261,1292586425543950368),(1262,309520072249192106574746091552),(1263,120407060603014),(1265,1058466323519627468),(1266,3383643),(1267,2892123),(1268,2842939),(1269,2580767),(1271,100954161428932485685403718),(1273,240185758052290522645981888529),(1274,127008023109834),(1275,139103322218696),(1279,34154552733070276633559054),(1282,120407194820742),(1284,124830446366321411885850694),(1285,15101272217),(1286,139103053766856),(1287,128105185640615),(1288,37783359374302366711218200),(1289,34153888587224431340994577),(1290,1139547610023469201),(1291,1139547609419415666),(1292,12765628834200420999194),(1294,121509928083654),(1295,1139547610090455154),(1297,19647258394225192422604814),(1298,3383631),(1300,3416411),(1301,118211393167502),(1302,1139547610493419634),(1303,2744607),(1304,24181431293125797785845777),(1305,139104395829424),(1307,9187519003930029269176),(1308,104576031409769848825667615),(1310,19647110820264355939139598),(1312,14508844000472858901004302),(1314,16174620839),(1316,3481969),(1317,1135030266030686301),(1320,1135030266232520905),(1322,19647110820272602746191886),(1323,118211392684167),(1326,7084382987553988771984),(1327,932332543839166602),(1329,86446239720617418101612558),(1330,986406530055766216),(1331,15237492522483032907790),(1332,1855518784631537696),(1334,15089945594790528114737),(1335,32340684347767820887670790),(1336,27808651491859996669722653),(1337,11142315338119445266446),(1338,1139539913509404845),(1339,19647258394225192691040270),(1341,105565599809583),(1342,71335294367415393269940338),(1344,8670960626972531286130),(1345,1418702609883955260),(1346,9335174018562608398450),(1350,139104060407989),(1352,3416427),(1353,103916332540050),(1356,119850727104539),(1357,14020088508102268911676),(1358,139104396075177),(1359,8302003222551797006486),(1361,1013428127551529110),(1362,1017933926604423282),(1363,13577366650333239574576),(1364,7969961830324536705174),(1368,76473450479738995181469876),(1369,118211393175753),(1370,9150666051479267508390),(1371,123709622509772),(1373,986406525491798130),(1374,136904298930380),(1375,9335174025161289031864),(1376,12322780866295170981919),(1378,123709890977992),(1379,111225787599529898595065903),(1380,1139547609687761010),(1381,9187577558973267247304),(1382,66497856833785376866967579),(1383,9335151511563212128460),(1384,136905573728361),(1385,139104060407869),(1386,1139543212648243404),(1388,29319845722916825407553568),(1389,1040455772025503878),(1390,986407080079573106),(1392,1053962173465329862),(1393,1139547610761887858),(1394,1139534414541709485),(1395,1103501769634365555),(1396,119859249930267),(1397,118211594494102),(1398,79167991570447),(1399,95667175546895),(1400,8154384215269987958920),(1401,309514329630174494103362068497),(1402,120410617782426),(1403,1135039612953886924),(1404,27808651491856696322809878),(1405,76473745632143375913828466),(1406,123709823656081),(1408,1292566082363932698),(1409,1121520016703504534),(1410,626472923812690166964521803890),(1413,11806479192865420607517),(1414,23879015370789649801011222),(1415,13356005721448725102666),(1416,129758144315435),(1417,136905372786864),(1418,1058472917434515565),(1419,12986944727638752886807),(1423,29319698112917294823981070),(1424,1842040971433844776),(1425,10551803340134145040406),(1426,279806791223248854758038175773),(1427,1040449725517127830),(1428,12765709902292852490266),(1430,1589876225336541216),(1431,1008911880251736097),(1432,29319845736440270149648410),(1433,1139539913509396685),(1434,1139539913509298381),(1437,29319698112917294823981078),(1438,13577312604388730871887),(1439,12987052816778052313120),(1440,940939013525403961419945697309),(1441,8670987639222433071242),(1442,37783211917454912755327005),(1443,12766097227253968789533),(1444,6862999541770848927915),(1445,29319845736439718850330655),(1446,8707921672960638042284),(1447,118761685926023),(1448,13893189767),(1449,4612172457219889520669),(1451,9335174015815440072885),(1452,8080637785666051260531),(1454,75264635363109005894017224),(1455,136904298954967),(1456,71335294236808805858263178),(1457,130307229155533),(1458,1121523315976634537),(1459,1121498023584923801),(1460,626468692387795519981942587530),(1461,8560329705974331457736),(1462,36271648864101102483046444),(1463,9298240006267967209642),(1464,1121530463808970968),(1465,1035945575932559435),(1466,1139540463198052466),(1467,1121523864255864985),(1468,1085495068377948360),(1470,8670983144970735247570),(1472,12765561280205473407007),(1473,76171477279255118197964914),(1475,75264118786712700272099528),(1476,13355924648408021327914),(1477,75264303281175584350568562),(1479,136905372328105),(1480,1121530461929537689),(1482,73752592536779443454320793),(1483,9187564043225643262066),(1484,1121525514999603314),(1485,8707921672962785788108),(1486,623994322211665750065668292640),(1487,8043753311868605218931),(1488,129758144512075),(1489,132503232192657),(1490,1139544861982859464),(1492,9187537018878160076914),(1493,98416425255046),(1495,8338896712343852466290),(1496,1135039612953886861),(1497,136905372827879),(1498,10551893412126692425745),(1499,1139547605325471858),(1500,15680295474736128606282),(1501,626464158805286995980201558130),(1502,1630427866926506058),(1503,616566985867709920896671514656),(1505,9003029041347177382002),(1507,123709823361169),(1508,136905372278830),(1510,136904298733725),(1512,9335137985368885264541),(1513,34155069322960886986653713),(1514,9298280541963685781725),(1516,626470506182420867191395434640),(1517,37782916774041237999403034),(1518,1062978720179241074),(1519,1121520016971981005),(1521,9187564043226247241842),(1522,76171514199764863985188979),(1523,1139547610761625714),(1525,13577312604387119996975),(1526,9187564032777866510481),(1527,4612208486017445355549),(1528,12987485177736650776608),(1529,940939013525403965817992208413),(1530,1292568831210225696),(1531,1139544860908806301),(1532,9298240006267967611082),(1533,76171182131349938308202610),(1538,76473450479738995382894798),(1539,76473745627638676774838414),(1540,113813010661514),(1541,9335174018015335997554),(1543,111225787599529900205940815),(1545,76473745650166570851860680),(1546,120960977551387),(1547,1022604971449958754996294475818),(1548,9335174027361318961352),(1549,118207567044691),(1550,136903694131257),(1551,34155991687204313848217632),(1553,1121528814205984944),(1554,544757697290793403921059741836),(1555,1139534964968824946),(1556,12322888959833724805134),(1558,9298280541962477576307),(1561,1121528812595151024),(1565,139103053611165),(1567,128103306305670),(1569,1058472916428152946),(1570,8671010164368401842290),(1571,1121520566459342962),(1572,1085494518957662409),(1573,1558361475721682970),(1574,76473745564587181741637746),(1575,1121523315976626377),(1576,9187537021627811831922),(1577,9335137998014275797193),(1579,132506721984657),(1580,75264524660127114651353202),(1581,1062978720179503218),(1582,8523377665534265466995),(1583,1139534962686836850),(1585,972895730300936330),(1586,1085496717980950733),(1587,7564079388915934544008),(1588,1058472920589369458),(1590,15975173127648921772049),(1592,120410415939723),(1594,71032730763038616022532234),(1595,1058466873409265803),(1596,1017931727581429874),(1597,127008761258150),(1598,309512515282083774287235506198),(1599,792352958149339777467081490464),(1600,1040450275608019079),(1601,29319845686869884500394006),(1602,9335137988668561154249),(1605,118207768879242),(1606,129758144356491),(1607,777500097263769101223275757627),(1608,1044962122310992040),(1609,986399381619105906),(1610,1135039612953878729),(1611,1058466322848080019),(1612,120960977158219),(1614,139100906021032),(1615,7969961827575354515570),(1616,121510733349021),(1618,32038452888361113923944458),(1619,1040450275608092807),(1621,1139544862318362829),(1622,1121523315238314134),(1623,1058472920589443186),(1624,1058466323184050376),(1626,1085496717980852429),(1627,1121528812594897041),(1628,136903762043084),(1629,1121523315976560841),(1630,8560329705974532849870),(1631,136903761952921),(1632,9298280537015010918515),(1634,1121520564580032626),(1635,8338914712448710787186),(1636,1139539913106604205),(1637,124259915178098),(1638,11806479192865622130720),(1639,11806479192865622065184),(1641,19109254895859496708051656836041007114),(1642,162179173138438),(1643,616564265785070719723181252782),(1644,1139539913106481325),(1646,1099002568590942322),(1648,1139547610493157490),(1649,616566986089566322167060824244),(1650,1121511768487010418),(1651,1139539913106366621),(1652,1017928976990093426),(1654,7084346957107501006992),(1655,9335174027361318928498),(1657,616566985867709920896671506464),(1658,34155991763780352531103776),(1662,986406526230118514),(1663,102266595254418),(1664,1139534963089514610),(1666,117657944973335),(1668,1139547609687883890),(1669,8338910223695174844530),(1670,1139547610694869106),(1671,1085497818096500936),(1673,1058472919582457970),(1674,990912327095312498),(1675,1058462474557808840),(1676,118761685901447),(1677,9187537021625127215218),(1679,113809252556943),(1680,264946977058585753522872246294),(1681,74961665925842512922214550),(1682,34156139337730741036646417),(1683,986399382491603098),(1684,8043748803866770071667),(1686,129207784562827),(1687,127007486197961),(1689,179775788908616),(1690,9335174026808475754610),(1691,1842034374364004401),(1692,4206114382025037512722),(1693,13892698187),(1694,69823546729544850863652978),(1696,129206509101195),(1697,1058464123824783505),(1698,1121520566325100658),(1699,972895727683526770),(1700,76473745587107379573063794),(1701,129206509478030),(1702,1135039612953886923),(1703,9187564043225576104141),(1704,129206509478086),(1705,1058473471284396146),(1706,9298280541963685626060),(1707,131955220553809),(1709,9335174016363585175666),(1710,1139531664151781490),(1712,1053962174002225353),(1714,8523382168580378509459),(1715,9335174016365196017848),(1716,104579868404599722252656671),(1717,1878069771338743868),(1718,34156139369260888915304480),(1719,1040445326933483655),(1720,9187564043226314031272),(1721,1044962121035858055),(1722,34155733468823776722993184),(1724,9150666051479267909830),(1726,1121523315305160857),(1728,113809185431571),(1732,5903674262249538740366),(1739,1139547609419415733),(1742,139104932864160),(1743,8634116679520659103951),(1745,117658348617751),(1746,1121523315305357481),(1748,106114953126033),(1752,79172421296209),(1753,134155586912370),(1754,120410953375858),(1755,16644694215),(1757,136349642924089),(1764,113260301246479),(1765,460557220555862572927285731360),(1766,119853948723275),(1769,1842004685268148230),(1770,11806479192865420779552),(1772,1747432393037717551),(1774,1824007878944710662),(1777,29319808829428677921341469),(1779,1819489987075645487),(1780,1058459725644292241),(1784,990912328102273181),(1786,623965304708416006500263616559),(1787,1302574),(1788,113809185431598),(1790,932356186829086859),(1791,981904030141407378),(1792,124259378307186),(1793,139102986346675),(1796,1040430481714544807),(1797,120960977551507),(1798,1139544860908757149),(1799,1581086),(1803,1085466478122492076),(1804,29319845736440270149992480),(1806,1058466323049701515),(1810,129207784546474),(1815,716150963417391185),(1817,10551947455322220896270),(1818,1040448076048335047),(1819,76473081472792229632860314),(1823,309519165923766777377276010522),(1826,132506990272685),(1829,19647258443765338347929626),(1831,8486470663288824971407),(1838,11806208973588706598929),(1843,986406529988247702),(1845,1040449725651321031),(1846,8523413693780991524998),(1847,76473561110659443088392348),(1849,127008023109774),(1850,128107534688406),(1851,127008760782983),(1852,1040450275608436886),(1854,1139531115805270173),(1856,1121528813870399654),(1858,1040450824827379878),(1860,1884247),(1868,12987070831177165439005),(1870,995415378779332754),(1871,131945757810735),(1872,1139539913509134509),(1874,102816350888050),(1875,9298140900131283918875),(1879,12322906976431257542726),(1880,12322906976431257542670),(1883,138544975421531),(1884,8302003220902327795859),(1887,124258908258418),(1888,1855536378965327904),(1889,1135028616763613340),(1891,7969961829221736317074),(1894,1085496717980590253),(1898,1085494518957547689),(1899,1085466478122467473),(1901,123709555220625),(1907,9187460452737296728210),(1908,11585037196439035723823),(1911,1121523315976298665),(1912,116010960453811),(1915,1121524415823773900),(1917,129207314800782),(1918,8597218685024632193230),(1921,8634058125027780444298),(1928,71335294367430789385797746),(1930,1139539913106628796),(1931,1884374),(1934,623994323982787374919075618842),(1937,225322920576877649162462814222),(1939,264946673646399610962649014289),(1944,11806425149670160719904),(1946,23878056036510077672480790),(1948,2398328957001978265617),(1950,27808651491857247890653210),(1954,1837537373954220104),(1955,1058470171944280203),(1959,30830781564451929039388678),(1960,129207314800775),(1962,1121530463808970936),(1965,1139539912234213546),(1966,1085496716705767594),(1969,7708172341677700124820318760296474),(1974,12765583798204147130397),(1975,136905372541104),(1976,66498926925102680015872140),(1980,13356510121307851415599),(1982,136904298823840),(1984,1139543212782420168),(1987,123709823377553),(1993,86441553765684210439553055),(1999,132506654736553),(2000,842271545871089778),(2002,2398346971400487747601),(2006,1121528813870096557),(2008,136904834941030),(2009,102816485367922),(2010,14942272553111431372815),(2012,75264635291046463315312792),(2013,136905372278929),(2014,10551893420373096783894),(2015,1139547609419391129),(2020,3172948079714691530758),(2021,1062978719373934731),(2022,279807093454708262015361998880),(2030,1121528813870317752),(2035,66498483964537087903039633),(2037,9187564034979037544632),(2043,132506654679185),(2047,1121530463137374361),(2050,9335110971468507898056),(2053,1139547611097522381),(2054,32342344752912628957028366),(2056,1884275),(2057,309517351944682983435171766286),(2061,3579078221848289452046),(2062,74962256293718159831400582),(2065,10551974491763392094230),(2077,76473450479738993235148974),(2079,1058470170803527819),(2082,72846414748459278966317232),(2094,10551947454772330766350),(2098,118761684787223),(2099,15237573604870793191453),(2101,8707921662516351344815),(2109,5821333838919515698717910129434638),(2110,1139540463197946044),(2113,2312459644815663563120083462258719),(2114,12987016787981636984849),(2117,1058466873409659027),(2119,76171182131347190535807123),(2126,1139531116342124698),(2128,74962293200719308108980422),(2130,15348200029416728420384),(2131,7084401006901038776476),(2134,136904298455197),(2137,76473561092630749182853276),(2139,9187491979034602627275),(2141,1139544861915750605),(2145,990912328303599755),(2148,8302021240799134081227),(2153,123709756735688),(2156,114852565058373786924490781),(2160,94909310753730187271462938),(2162,75264524642109967430238414),(2164,1121528813870399662),(2171,138542559223837),(2174,113259361591311),(2175,12765561280206010277919),(2177,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x345a10bc55508a9 0xc2004219888a 0x2a3430c83b70842 0x864788876514ea) (w 0x188c0808b7518b6 0x1e2a080c07b0406 0x36cc5c18b5f0e76 0x4041018623042e)) (q (w 0x143c00742178c2a 0x3c442178216843b 0x80c31182191736 0x8663118ccb18b6) (w 0xd5c31182591921 0x88c67f866e8447 0x10d425e82168447 0x324210bc2050432))) (q (q (w 0x2fec36a828505ea 0x188c2178c7b08e2 0x86434181010406 0x368c4d0422f80f6) (w 0x18640fb81fd11ba 0x96438b8b650b2e 0x97c18188f504da 0x114425e81010532)) (q (w 0x188c2268bc3086a 0x8bc10b84d10102 0x1ec10c86830406 0x198438b4233840a) (w 0x6cc55a423984b2 0x8cc5e186450472 0x10d410b8cb5089a 0x86416c8205045e)))) (q (q (q (w 0x188c101807b0202 0x2440c581ec80f7 0x80e090899a8203 0x3d3a102c03703a9) (w 0x39c010846100aa 0x6d441688a9163e 0x7aa010c4e1012e 0x25f40f6405597ea)) (q (w 0x85e2868e66836b 0x6c62df8e0b0361 0x182a03fc24b00fd 0x2c040f542198ace) (w 0x8ce68d88f4845f 0x22e4450820711c1 0x1c0c2ce42078412 0x8e618d89c88413))) (q (q (w 0x8f6334880119c1 0x23f211fce011a91 0x2ec4ce424189f2 0x2df454040bb844a) (w 0x2ccc63442259b6a 0x39e2121c62315ba 0x872125c43518d2 0x3862129c55f1902)) (q (w 0x9be48389051d6e 0x666353819914f9 0x7f46338ced0da5 0x316c23e819904de) (w 0x188c71280730d4e 0x1cec1bb419980f6 0x1d941db903a84df 0x9bc03981990d4a))))) (q (q (q (q (w 0x9a427b8db502e2 0x25042b28e25004e 0x32bc6348e7300ae 0x39dc34d8c450ace) (w 0x240058c8108a6 0x38245a640278c46 0x1ce32087b9055e 0x21143bf83ad11f9)) (q (w 0x5c4307890682e3 0x35478a88ab078e 0xaba06ace250532 0x3520b8c42f106a) (w 0xa540b581fd060a 0x97432e82970522 0x1cc6a98171169a 0x15941a4835301ee))) (q (q (w 0x159c28783551d7e 0x2bec129800f04fa 0x123c25d8497096e 0x10bc71286ab18b6) (w 0x309c121824b00f6 0x2e0a039c0270c46 0x188c006850f175e 0x108c12c901c81ab)) (q (w 0x10bc71282b70446 0x188c67485030496 0x3de01380d5001e 0x31a412585030abd) (w 0x12e481f80f682d7 0x5ac31186a7001e 0x19462d802701aa 0x389401380d5001e)))) (q (q (q (w 0x2e2a032c62302d6 0x2b6c67485551732 0x3424b82b70572 0x188c0b58e25004e) (w 0x2d2207bc07300ca 0xd4c180826d04ae 0xd543798ebf1aa6 0x19407b800f0a1e)) (q (w 0x188c0b58e25004e 0x8a46c4406580e6 0x7bc7da81ea80e7 0x1d6c5688b3c81ef) (w 0x30144cb416b8d22 0x207c2a4860e82e3 0x88e2b7860e8333 0x25020b8c1711561))) (q (q (w 0x9e013803108a6 0x7fa018c6610179 0x7ea05ed02313d6 0x192116c22d0152) (w 0x9143844243826e 0x94e27b89c68497 0xd212cc12f0abd 0x79439e40358816)) (q (w 0x9be19e82e484db 0x1e4a092c20b0249 0x1114214420b841e 0x249420a891e841f) (w 0x31c2138c9151242 0x372c48640af815e 0x9de47f890b1226 0x2324489821f120d)))))) (q (q (q (q (q (w 0x2b1210fc90b11fa 0x2b478b80af041e 0x2b1455987bd18e2 0x2262107c49b0f7a) (w 0x126c4fa849b2022 0x5e279801684f3 0xa0e24d81310b81 0x36dc5d980171219)) (q (w 0x241c44e890b097a 0xa0c2678445086a 0x31c404f80af11ea 0x16fc298820f0056) (w 0x2b446e849b0b82 0x344c098401798e2 0x2d642e0801700ba 0x126c6388279001a))) (q (q (w 0x5c02d8c70802f 0x40440aa8f16802f 0x5c845800e80b7 0x27e6da85bc80bb) (w 0x2be18c808d05dd 0x4c63538c8d03d1 0x289417886390995 0x55643688630faa)) (q (w 0x18c431786c305e1 0x2c4a0aac1550d96 0xb0c69c41e98066 0x18cc4a8420f84f6) (w 0x28b446587ca84f3 0x241412088fe8507 0x172120c9130056 0x188c674405d9ea2)))) (q (q (q (w 0xec44f4893e850b 0xa4627087da8517 0xa562e489db1349 0x3202153c2b71f95) (w 0x1b5c09a866f0b16 0xaa609b8d64826b 0x3d41b3846716d9 0x1fc441d841b083a)) (q (w 0x48c2e3880e855f 0x110423f8d32856b 0x20ec51284cb0992 0x7bc09182b50c1a) (w 0x15d42b887b10202 0x1a8c59e42b589c2 0xade19283210cae 0x1b2c36482d1055d))) (q (q (w 0x25bc3f882b70836 0x17242d4884d03da 0x3ac43ae860d085a 0x207c422886d0992) (w 0x13842ba8571056a 0x3abc35186c8856b 0xf8a15bc81f10da 0x10741c5814b12f2)) (q (w 0xadc3fd87b10836 0x1b2c3d381ea856f 0x80c3bb8657030e 0x213422082b7049e) (w 0x18cc21687dd0fda 0x17242e585c712da 0x24427085750ae2 0x120a127c2b5012a))))) (q (q (q (q (w 0x1eaa15bc60d13ce 0x7aa079c10b01e6 0x18da085c1010406 0xb464868fb111e6) (w 0x3f2216ac2811089 0x4044d28979012a 0xb66673890a8203 0xb6e70b8f9f04b9)) (q (w 0x14a2170c57d06d5 0x10aa171c3530e0a 0x3242172c33b073e 0x162c7df42e78c46) (w 0xbd624a8d2685d7 0x85a17bc53b1971 0x1120d3c137034e 0x85e06980d7051e))) (q (q (w 0x10d20cbc1971321 0x1414007428f95d6 0xc06517873485fb 0x2172031c11900c5) (w 0x1c0c29441198b16 0x4fc55143038a06 0xc1e3558ae2827f 0xc1c120830b01ad)) (q (w 0x40442b38cb900ee 0x1dc06940d7935e 0x158c014844b072a 0xa605082290272) (w 0x12040c889671225 0x35c366890b0c4a 0x26bc47f80370052 0x241c48290111202)))) (q (q (q (w 0x103c47a8409081a 0x7ec0cd817514ae 0xa605082290272 0x3d41e3878d1219) (w 0x27943bf883b0762 0x17242d88913106e 0x1b344858b310902 0x240401384f70a5e)) (q (w 0x742b28905120e 0xa465384530ace 0x103c47a840d0056 0x7ec0cd817514ae) (w 0x3c05082290272 0x3f9a014c40d11fa 0x76a050c4a311d2 0x39d421a8077097a))) (q (q (w 0x76206bc6d30daa 0x35c03b8ba306ea 0x32dc76b40d7851e 0x44c08a8d231626) (w 0x1bbc36a41138222 0x7740ed80250192 0x41c06b85370a72 0x1cc20682290226)) (q (w 0x9609b855f032a 0x10dc48088a9120d 0xac2af85650ace 0x242c61d8b688193) (w 0x275c32584351226 0x38bc4808cad0636 0x23fc47e8905120e 0x3e4808810d0142))))))) (q (q (q (q (q (q (w 0xac064850f0a0a 0x103c47a8409081a 0x2040ca8229034e 0xa409b80730152) (w 0x2ecc7c084a08143 0x4044086801d195a 0x393a064c50f0a0a 0x28448680c9004a)) (q (w 0xa409b80730152 0x8a40678216804b 0x4cc037809b0012 0x18da014c0250e52) (w 0x1ce61f874b0526 0x31c0cb40a181a6 0x28408680070a06 0x8a4014855700b2))) (q (q (w 0x1bc04d80090812 0x2601287290266 0x8a42b48535032d 0x1e8c2188d3c804b) (w 0xdfc5b840299972 0xd44516409b9fba 0x23cc12e40a190ba 0x33e1e5841a8193)) (q (w 0x5c2069c10f12a1 0x141c6a240d78c46 0x794169800081f3 0x43e24781aa820f) (w 0x3eb45cb85371ee1 0x251a089c075196e 0xb4464411592fe 0x5c62e58b4a8273)))) (q (q (q (w 0x241448388fd1192 0x5c446c41959206 0x1c744a28923129e 0x25a448641719206) (w 0x240447e88c91216 0x4e0098900832f 0x166465f86ab19dd 0x1ec441d8198834f)) (q (w 0xd8c045819992de 0x2292045c89d09c6 0x138c0d5c54b0aa2 0x10d20ecc89d21fa) (w 0xccc1d58a33096a 0x22d4811889d023e 0xf3419a82cd0e26 0x232447e89110b96))) (q (q (w 0x794597890711fe 0x244c43a891083b7 0x292c027890711fe 0x241210bc1e5165e) (w 0x434136821703b6 0x76e0f28b2f02e2 0x23544aa85cb0599 0x9b413f88ff0f3e)) (q (w 0x1eb43e887a90fc6 0x85e0f28b2f14c6 0x9c06b80d5017d 0x18ac10b862300ca) (w 0x23d404b890511ea 0x2cbc262817103b6 0x157a0b8c10d03ca 0x76e00e890b1ad2))))) (q (q (q (q (w 0x85e3b687c104c9 0x31c6ae892f05b5 0x172443a4241898a 0x244448983cf120e) (w 0x90447e827f91fe 0x10420b8c10d02e2 0x2414015817103ca 0x9241998a3282e3)) (q (w 0x16bc4e68585156e 0x2322120c9ab005a 0x242c01684810622 0x79412088ff1226) (w 0x420c485424180f6 0x18ac47e824111ea 0x9060b8810d00f6 0x88430c85f30371))) (q (q (w 0x43403d824103fa 0x5c6482817103ca 0x6e61f3801d0779 0x2b820b8c1711201) (w 0xbfc8224241943a 0xef422680c309a6 0x5c40f284111356 0x41ec4d24171821a)) (q (w 0x13dc6458b26851f 0x9f423e8081126e 0x222c4fa842909a6 0xb3622683bd03ca) (w 0x240a16dc1711219 0x113446742ff877a 0x26d44894317877a 0x138415786ca863b)))) (q (q (q (w 0x1545368806855f 0x171c39985730e6e 0x320c59d896f0b8a 0x1be218fc18d12f2) (w 0x28e407a8b3f01d6 0x1ea44b78a291076 0xf2440d83708647 0x3a406f8d3711ee)) (q (w 0x307c0808807086e 0x1ccc2bb85730ac6 0x47c2b3872f0e56 0x10942e385c5063e) (w 0x35a42b240df89c2 0x35d441d843713ca 0x171c19180df01ea 0x1944858481084a))) (q (q (w 0x1384488831f023e 0x24044d589a911fa 0x43416d8905120e 0x174418e8dba81bf) (w 0xf340c68d2100aa 0x2e0429080e48203 0x1ddc4f288271472 0x48c2b387f1054a)) (q (w 0x18544df89c30242 0x12044da88f9116a 0x39601688c9031a 0x394489869316a5) (w 0xb444e88c90202 0x23f4240818d17a6 0x241448089a9018e 0xb6c06f807b1216)))))) (q (q (q (q (q (w 0x13cc58f40df821a 0x24342698081113a 0x39648385671b6e 0xef407280db0599) (w 0x36e482818d1356 0x1fc4072cad30831 0x367c4b789130972 0x23e44d2865513ea)) (q (w 0x39cc5058ab70102 0xef46bc862301b6 0x24144d588fd1b6e 0x23fc06f810d02e2) (w 0x175430640db8056 0x18cc26d40df89ae 0x37c1c587790203 0xb6e43182ae82e3))) (q (q (w 0xa12067c7f1019e 0x188c55285071886 0x17745998212863b 0x34bc56242138c46) (w 0x16f417a8a64863f 0x215453941a38346 0x134c12f867d0102 0x196c697864908fa)) (q (w 0x1c4d542f5888a 0x36c195c10d0647 0x23243838bd081b7 0xcbe1e383cd0ec6) (w 0x17642ed81091a79 0x23ec4da88c28213 0x260a198c8f50636 0x172c53840ab8156)))) (q (q (q (w 0xcde14c8308866b 0x3a05dc3270175 0xcee8478f51002e 0x10621a7c5f3178d) (w 0x217a096c691025a 0xd46306860b08c6 0x241a1a9c8d111ad 0x10621acc8c9005a)) (q (w 0x28ac21a435b8712 0x4284221887686c3 0x24021b1c625184e 0xdae482890b1432) (w 0xdc63528c530cd9 0x3c383844710ed 0x177411243799b66 0x36e06d89ae844b))) (q (q (w 0xd7c19083250009 0x1fc41068ccf1e62 0x8bc3d4896f0fc6 0x6341e78c7d12f2) (w 0x333c074820e800b 0x1fc410683b1199a 0xf3c3d4896f0fc6 0x25c479840e9831a)) (q (w 0x30a425584cc841f 0x306c4a8437b8252 0x25bc514883b0b5a 0x2aa21c0c5c90f52) (w 0x34ec57c4383930a 0x3ae400743918b92 0x295c268848f093a 0x7a452e8fdc872f))))) (q (q (q (q (w 0x2c4c5d986a71972 0x3a9c40441e985be 0xe764ad8943115e 0x36c39081e91205) (w 0x97465c809a83d3 0xb7c5d98ff70d4e 0x7a406d87211206 0x291417d83428137)) (q (w 0x3a040f4c2df1626 0xbee06d809b0c52 0x2c4c7fb83331ae1 0x13c56c88d2873f) (w 0xe7c17d43a79496 0x26e06d809b0c52 0x269c6348ce31735 0x2eea17dc8950c46))) (q (q (w 0x7a414680cb16f2 0x28b416f8b132016 0x70a065c65919c2 0x13c6b541c391e6) (w 0x26e40f187f31496 0x258c3a2838906fa 0xe9c47a41e38e0a 0x62412e8c25171e)) (q (w 0x2f5416f824d03c6 0x1a44589830b1762 0xbec57b84331766 0x70c2b386590196) (w 0x1c141cd87448313 0x9745c7841083c7 0x159c1ce818903c6 0x19640f282df0386)))) (q (q (q (w 0x26e04d80db0196 0x36c0f284171625 0x344431409b8136 0x36c06c889d1202) (w 0x28c20c4c7211206 0x7a644e890115d2 0x1c341f38b9f086e 0x26c45581890e86)) (q (w 0x25da0c4c01d01b6 0x229c4ad8957079e 0x45648d8939022a 0x43f4482829511f9) (w 0x22ac0c481151226 0x26c6ab41158136 0x25b43054189920e 0x13f41a680f2849b))) (q (q (w 0x203c3b4810b1a6e 0x93c2e3896d100e 0x15c40488095056e 0xb62079c575056a) (w 0x220c46484811876 0x339c4f7410ba036 0x206c2bc88c908be 0x170c2e285c70b96)) (q (w 0x93e4bc8c830f5a 0x190400782ad0611 0x47c7e4856301ba 0x2040488095049e) (w 0x4d412e83290216 0x1c9c07988b505d6 0x4d633085450c56 0x13dc31e8ba10b61)))))))) (q (q (q (q (q (q (q (w 0x27942af856303b6 0x35b441d811f0d22 0x193409a89891676 0x317447e8ae9120a) (w 0x157c06e8ae6826b 0x3762a2811f1f92 0x25406e824f1675 0x9740a2810b0122)) (q (w 0x1c3c2a287270c6e 0x39206ec9050e86 0x211404087fb15e2 0x3cc3558989163e) (w 0xcb414988b50c52 0x241406e83a31dde 0xe242a2862b0e4e 0x1d0c38684350e96))) (q (q (w 0x4d447e8ae918ba 0x36c08a8189121a 0x241c20889010136 0x3761f3801d03ca) (w 0x20ec2af89e51895 0x240c306811f003a 0x63416985c90962 0x355c47e8913120a)) (q (w 0x37604d80dd120e 0x1eea072c0370231 0x9ec161835f0ef2 0x106c20c83b1075e) (w 0x262442287fb0efe 0x21746848567078e 0x3ce3938545006e 0x2cec41d85511411)))) (q (q (q (w 0x170c42e85671312 0x63407989031696 0x241c6ab890511fa 0x242a079c62b1a1a) (w 0x17241ea890300ca 0x243408f83cf05a6 0x7940b789131202 0x3cc6ab88fd031a)) (q (w 0x36c04d80dd120a 0x198c1ca409b920e 0x37636986d50d4e 0x21143d8847503dd) (w 0x2172079c83b144a 0x217208ac3071972 0x26c8084119847e 0x62619980dc826b))) (q (q (w 0x241448990fd1315 0x2b8a0c4c2050312 0x2d2c48985c30d4a 0x624481890505a6) (w 0x36c0f2841111fa 0x22348524189826a 0x243448983cf0b92 0x3c5c01b81151202)) (q (w 0x4d40c4890511fa 0x1820c4c09b01b6 0x9cc41b89e50ace 0x244c24085c91652) (w 0x23f40c6890b1202 0x18631280370322 0x2d2c2e181191225 0x23f4030890305a6))))) (q (q (q (q (w 0x62409a89050c4a 0x186483809b01b6 0x16fa04dc58719ad 0xa04436411997f2) (w 0x4d604b831b0d96 0x7ba0c4cb0103d9 0xeba0c6c1ab0332 0xd2437b81751506)) (q (w 0x64675f8db30b7a 0x374c21c856b02d9 0x24404a818503ce 0x1f8c1af83ae82db) (w 0x1542b587a91a6e 0x24720c2cb3b03d6 0x6666da87011816 0x36d43808c0b122d))) (q (q (w 0xe6c43f8c228357 0x24c47ee80330c6e 0x10440edc659003a 0x1bdc0968c22847f) (w 0x2dc401983cf0712 0xce00e89131fba 0x36c0f2823f0822 0x189c02d412d91fa)) (q (w 0x4b6030812d047f 0x34619380d1019d 0x1ab43a381c7214d 0x78414485010a86) (w 0x283421a8c190e1a 0x3c018825c838f 0xa9c5468e0b1992 0x28340e386ab0926)))) (q (q (q (w 0xa9a018c629003a 0x1c3c631825d0d5a 0x11243a1864904ce 0x18a420880310cbe) (w 0x313c0e34031803a 0x419447b424f9666 0x25bc512867503d6 0x99e06788691c96)) (q (w 0x34dc3da863313a1 0x2f402a8b3b0696 0x7fa05ec32502f6 0x1f840f683d119a6) (w 0xe2463f87f112de 0x27418486410e96 0x158c286800f008e 0xc9405e811f0abe))) (q (q (w 0xb5c464817b04ce 0x1adc3b283c707fe 0x97403c82c10652 0x283460984a911b6) (w 0x2274777869b189e 0x1c9c315890d01a2 0x74018824f1216 0x33a03cc0db03ca)) (q (w 0x23d418d809714ce 0xc4127890b00f2 0x240400e890d1aae 0x18ac0f280db0e4e) (w 0x2763878e0c80f3 0x184096807911f9 0x1e6030823f07ce 0x157c5a7853d0805)))))) (q (q (q (q (q (w 0x22ca0ffc5010e5a 0x8ba0ffc1ff1dee 0x3c0ba80a3066e 0x232465081a31a4e) (w 0xc8408f80ff017a 0x2e742b1855d0616 0x22cc326863f0c7a 0x10bc21984a90926)) (q (w 0x243400e872703fe 0x18a447e8913079e 0x24346ab80d1113a 0x18ac47e8901003a) (w 0x174c42740a38e4e 0x288c34e803b08ce 0xc6c3bd80f30042 0xf3c2a28097026a))) (q (q (w 0x114650807e8043 0x3ec09785bd15ea 0x1434148855f0102 0x1160f28f47001e) (w 0x1b7c09d80630949 0x10d4280855f0b76 0x30743a940639942 0x21943fd8889199a)) (q (w 0x22cc3268c0f10da 0x18c2198693079e 0x114485821f13be 0x28c6278eef0d36) (w 0x34444e802111ea 0x74489890d1aae 0x184393890111fa 0x36c3158079025a)))) (q (q (q (w 0x18411f83e703ca 0x8400380608043 0x24040ec808a808b 0x794208804d00c7) (w 0x1e6022890301b6 0x31344648389137d 0x5aa03fc5e90bca 0x342457183c706b6)) (q (w 0x20fc3fd8a4900fe 0x2842b380f5108a 0x6143508da280ff 0x7942de817513be) (w 0x1443a440a38616 0x35b4422864d0ff6 0x5b40c2854b01ea 0x175405184f70dce))) (q (q (w 0x5e443485c30ba6 0x188c48581970d26 0x1fc48983cf00c6 0x240c0c688fd121a) (w 0x20f2028c9011aae 0x22fc01d86f7010a 0x310c2de40638b86 0x124c5d4408599d2)) (q (w 0x1444007819d086a 0x3d1c18e8063010a 0x23f448983cf121a 0x116c5b540639dde) (w 0x1ddc6b68f450c9a 0x5b40c281270a96 0x174c2ea819109ee 0x1a4c0bc88690b86))))) (q (q (q (q (w 0x244c1e780631216 0x25447e890d00fe 0x6346e488f50122 0x7944808d571206) (w 0x33341c4814c80c7 0x159c07a88450ff6 0x18c31180511216 0x243403f8913079e)) (q (w 0x11403c88fd1202 0x11606d802100c2 0xe1a028c0071e2d 0x1e64858063a106) (w 0x1ec482890111fa 0xcac315810d00ff 0x174436e82c6810b 0x4ac0f4409597de))) (q (q (w 0x244c50a833d13ee 0x158c27b8437012a 0x232448285ed0abe 0x23f4390890301de) (w 0x2f64fb8b5e8147 0x22245f980d19226 0xce43d487e31452 0x240c62e80a3023e)) (q (w 0x241447e88c90e42 0x1fc04280ef0bda 0x2f7c014407f8c56 0x2c543a940299b6a) (w 0xddc11786f70532 0x43841eb86230026 0x1ea444487e302f6 0x23240f28dc90ffe)))) (q (q (q (w 0x284c45a401391fa 0x227448686cd1b46 0x285419e8d0d0b2e 0xc00989130bd6) (w 0x79420388f50052 0x2d7a001c07f010a 0xf5c36e87550b86 0x4e07788c90fbe)) (q (w 0x1b3423e86ad1621 0x23d45e9825d118e 0x1774203890d11b6 0x1eb43e88da5067a) (w 0x17b476d889d176a 0x23f407788c902f6 0x28c00989128147 0x1ea444487211206))) (q (q (w 0x5ec44e90fd176a 0x240447e88c91db6 0x1fc00180ef0bda 0x159c0e14003810a) (w 0x244c0b789511aae 0x1e203fc905120e 0x18ac0f2807f1a1a 0x25e44b7883b1202)) (q (w 0x18a03fc8fd120a 0x101c05f40638c56 0x188c013806501aa 0x23d448c8ada810b) (w 0x21406b84071aae 0x18c48580270c46 0x1eb440d807f1356 0x2404482890712f2))))))) (q (q (q (q (q (q (w 0x19403c406391fa 0x2404482862b00f3 0xfec437407f91fa 0xb4c1d08913010b) (w 0x1fc48181951b46 0x23f4482890703ca 0x1fe0018063023e 0x47c03f80791355)) (q (w 0x2414001862b00c6 0x2432031c8fd1202 0x244c25085c9059e 0x3e4a03cc4f7003a) (w 0x355c20388f50602 0x158c21b8079067a 0x7448089050abe 0x196462b889c80f3))) (q (q (w 0x1fe4808d5709c6 0x25c085809d04b9 0x172c464840711ea 0x1fc0b78c830b86) (w 0x240c62e8079023e 0x740868da50e42 0x24144808ae911fa 0xc0f28063120e)) (q (w 0x2b045068c9880c7 0x39aa03cc4370892 0x2762af85630a02 0x7b2051c26904b9) (w 0x18343d885c3182a 0x372439a80f3103e 0x3c24a840711ea 0x158c2af84370a1a)))) (q (q (q (w 0x24040f28c81013a 0x47c1f380d580fe 0x241c086801d00c6 0x4409d40ef8006) (w 0x143440581450882 0x12b42ae842d0af2 0x1cd4264843708be 0x1834307881b0a4a)) (q (w 0x37247de80f30f5a 0x151406a840711ea 0x2404031862b03ca 0x43403f8727003a) (w 0xf9c0778003120e 0x35603183230023 0x101c47a8dc90319 0x1c48180d500fe))) (q (q (w 0x18c48389010022 0x186a001c1e50006 0xe840b94011848a 0x1fe1de83e680c7) (w 0x3a06ac1b90005 0x11f447a8d6f1bfa 0x13dc2878937051e 0x2c9c482890b0102)) (q (w 0x113400380651ce6 0xc315811f1356 0xb32077c8fd01aa 0x3ee3028407038a) (w 0x2044858929070d 0x3ec4838e73062e 0x3bc4d58007120a 0x23f406a80030c56))))) (q (q (q (q (w 0x3ee3818b9081df 0x349c36681750311 0x16641e3848d1a26 0x369427f82bb16ee) (w 0x18c11b82570cc2 0x101c44f801711fa 0x35407783a101f6 0x12344b940ff8006)) (q (w 0x3a642e189130362 0x23242a58017162e 0x241c50580108217 0x1ffc4b7883b0216) (w 0xe1c44f80ff1192 0x3ec48188fd0006 0x3bc0f28da30742 0x2140ca401181aa))) (q (q (w 0x92c48382d31226 0x368c1d08011120a 0x23f406a81e51206 0x347c6d8401181de) (w 0x143c483890d163e 0x160c5748d4f0102 0x12c7398b270ace 0x47c00883bd000e)) (q (w 0x4607780d50006 0x1bdc2eb83d70ea9 0x21605087471226 0x182c24685c30361) (w 0x20ec0428567197e 0x408c3d4896f1112 0x7941d080ff1192 0x4420388f5002e)))) (q (q (q (w 0xc06a88fd01de 0x3fe052889c810b 0x67c486800f09e6 0x88c30585c31626) (w 0x16f2085c56f002e 0x227c0ba85070bc6 0x21143d881ef03d6 0x1234567410b8216)) (q (w 0x244c02e81b10e02 0x2c4c3058e990b86 0x2324811896f1076 0x21445a856f0216) (w 0x240c00888fd03ca 0x3bc06a8043002e 0x1b34509405d8006 0x2bf40d8889d0932))) (q (q (w 0x92c562890d116a 0x241c5e681650562 0x101c02188f500ba 0x3bc00181e5002e) (w 0x170c0a9405d8022 0xb4c5a581951226 0x241448188fd0c0a 0x244c58285ea810b)) (q (w 0x1ec464890b1682 0x22240428907179a 0x25e43d487e31452 0x23f406a805d120a) (w 0x93202ec01101de 0x1c944b784ed1076 0x241c4bc890d1676 0x160c4828ae91a9e)))))) (q (q (q (q (q (w 0xef4003804b0ace 0x1c9c008805d0a8a 0xc31588fd01de 0x3b54173400381aa) (w 0x2eac75f40118cb6 0x2a6458f405d80b2 0x278c2508974810b 0x52469788ef17ca)) (q (w 0x188c00840d58932 0xe01580028023 0x189402d40efa022 0x8a093c0030217) (w 0x1d463c8c2514a2 0x18c1cc8da904ba 0x26bc11d82e509fe 0x82c5ed889d078e))) (q (q (w 0x172434989031e3a 0xc312891305a6 0x23d4077890b0542 0x49c5748905120e) (w 0x143c1ab4023921a 0x26bc78b8465143e 0xc312802307ea 0x8e203802b01de)) (q (w 0x2ba2031cd4b06c1 0x204268407580a2 0x4ae0018050824f 0xdc14a81151225) (w 0x24140f28d571b92 0x170c10c412d935e 0x20ec48981150506 0x4be4d7896f0702)))) (q (q (q (w 0x4bc0f6808100c5 0x47c4d782e1025a 0x23d403a812b120a 0x101c001890701de) (w 0x4ae0018f170046 0x57c8818d810df1 0xe444a884e709da 0x794489816f0b92)) (q (w 0x4d6482890d120e 0x170c07e8d4302bd 0x16409a8115138e 0x20ec482812d025e) (w 0x26bc78b896f000e 0x3bc03a812b03d6 0x101c47a8023120e 0x2ba2011c02b0006))) (q (q (w 0x1d6001862500b6 0x147c1e984e913e5 0x62414a830f062a 0x2bbc7938af31062) (w 0x172447a82a1113a 0x11f433d8b288257 0x372436984d10d22 0x1214131412d8102)) (q (w 0xecc5948a7301e2 0xf4c3f18a290fa2 0x6243d487ad0596 0x4b44d28f231062) (w 0x244c2e4812b0682 0x26bc02d833d120a 0x23d4150890900ea 0x794312890b080e))))) (q (q (q (q (w 0x37203ac0230006 0x4044021c9af0086 0x3c5c03a80030046 0x343a011c9070006) (w 0xac01140758cc6 0x5a41c1402391fa 0x4ae21a8443130a 0x4b600180ef00a1)) (q (w 0x244a097c24b135d 0x4145818a29168e 0x26944d780390f52 0x4bc6d183970102) (w 0x47c01689051192 0x3bc47e802303ca 0x1d52097c12d0006 0x244c37b83d70ba2))) (q (q (w 0x222409f81051596 0x1ea44d78f170072 0xb448288c90672 0xc077812d025e) (w 0x842097c8fd0046 0x3bc09acf170072 0x8c001812f025a 0x2a7c2818434825f)) (q (w 0x47c6d18ab7027e 0x3bc00180428293 0x10e0018f17025e 0x278a077c1f31e2d) (w 0xac021412f8b36 0x53601680228087 0xc01180390c35 0x174471f838682a7)))) (q (q (q (w 0x241408288c91226 0x243447e890b0072 0xc0119011135e 0x4b40a6826d0086) (w 0x273c19e90f6820b 0x232444e86cd135e 0xc20388f511fa 0x91c0a681050086)) (q (w 0x3c72001c02302a6 0x3a011c8c90306 0xc70740439a8e 0x41628682588007) (w 0x1192096c63105e1 0x4ba0a6ca1f1de2 0x5c0d8412f844a 0x54e24c831f0932))) (q (q (w 0xaf20b4c26b11e9 0xba41a1416b85d2 0x5be18288f482db 0x23d20b9c68911e9) (w 0xba45ec417992f6 0x6261748c58830b 0x2d0a0c8cde911e9 0xba456d419585d2)) (q (w 0x6761748e6c832f 0x2d320d1cecd11e9 0x41ac47a41b185d2 0x79617490e883b3) (w 0x23d20f4c2bf11e9 0xba42144035806a 0x2fe17480be83ff 0x23d2105c2e918e9))))))))) (q (q (q (q (q (q (q (q (w 0x135447a40b5816a 0x87e37e88f48433 0x74a0e2c2e90389 0x13447a41d385d2) (w 0x88e72288f4809b 0x2d8211bc2e905cd 0xba404d423b85d2 0x8fe17483308137)) (q (w 0x23d2008c2e90021 0xcc47a41db83b6 0x2ae05588f48067 0xbfa122c65f1acd) (w 0x252123c5670ade 0x12d409540958282 0x4540d580368283 0x170c1e38d088357))) (q (q (w 0x93659a87508497 0x32e41ca812b02a1 0x268a0a8c00305c2 0x764369424f889e) (w 0x11620ecc6a7091e 0x189c12689e3185a 0x88e3548222849b 0x14040078c970abd)) (q (w 0x1e0210cc0170432 0x1a3c343847d0d22 0x1fc444381d684cf 0x75e3f387e113a6) (w 0x116440c84311865 0x3faa134c1311df6 0x97207dccbf01f6 0x3ec1d182238446)))) (q (q (q (w 0xe4207dccbf0f3a 0x3dba135c98b0102 0x3df45e4818f05f2 0x1d436a418f83b2) (w 0x90c05f40758da6 0x2fe311802700ca 0x90e65f82450e95 0x124c3b28c770475)) (q (w 0x2d9211dc6ab0bca 0x1b1a122c661197a 0xa1c55f426d8636 0x9ce33086450c86) (w 0x2af413988db04b9 0x9ce2ee8b3314ea 0x2d9a144c5c919e5 0xa3665f8fdd1afa))) (q (q (w 0xa342c584331165 0x1a4416e428d8cb2 0xa4e00188fe851f 0x43e1bb810f1751) (w 0x8540d981730869 0x7a4007805d00ca 0x32ec19d8233043e 0x82c21a405d8c46)) (q (w 0x6c20b9c00d042a 0x96c21981b18d7a 0xa1468583570a2a 0xcec65d805d02e6) (w 0x4620b9c6231a1a 0x6c208cc49f0352 0x10d432f823704ae 0xc7408c81950926))))) (q (q (q (q (w 0x72a08cc6231a1a 0xf7c16e41958862 0xdd435c41a98d26 0x2b8a0d8ca1f029a) (w 0x1fe434889d30182 0x3f32060cf310ef6 0x34245f385c30d22 0x4212060c0c1078e)) (q (w 0x170c4e9885d0ace 0x2ee20e80bb0ff2 0x2e520d9c58b0779 0x1c0c2f185910a0e) (w 0x14442de41cb9306 0x3132105ca05001e 0xdd4701853b16ae 0x53650f814d06e6))) (q (q (w 0x32aa0ccc1990409 0x3552102c42f16f2 0x5a46b942158b36 0x87e2eb8cf282d3) (w 0x3254650819f001d 0x5a632c8169002e 0x96e00180db11b9 0xdb460342859bee)) (q (w 0xa8602c8282852b 0x189478b82950229 0xa561429011029a 0x285c2b389e30109) (w 0xc9c27980bb0712 0x37e40b7889d1eb6 0x53431282950102 0xc47f82852022)))) (q (q (q (w 0x2374483890d11fa 0x6440a088b4810b 0x33344a8815f0296 0x223408f87f3107a) (w 0x1c482826b0b92 0x237448390111e2e 0x23f40428913079e 0x43fa0a0c00311fe)) (q (w 0x279404c820d01e2 0x221c15280190efe 0x2a6c5ed89a51122 0xe442e4808301d2) (w 0x16c349890515d2 0x13140a086251216 0x2374483890d2022 0x23f40428913079e))) (q (q (w 0x241200cc00311fe 0x13cc78b89d7000e 0x646fc889d064e 0x243448380851226) (w 0x404400188ff11fa 0x16e0dc80199bee 0x65202ecd0d00b9 0x2edc00740858866)) (q (w 0x21426984511c6e 0x3ffc1a34085802e 0x2b3c46483fd04ba 0x172c684885d1592) (w 0x2144828b4b0b86 0x241c47e8e731206 0x159c3b540998e02 0x2ec1c48a1719c2)))))) (q (q (q (q (q (w 0x2646fc889d064e 0x241c486800311fe 0xa1400c805b00ba 0x11f45dc87e48133) (w 0x232465085b9191e 0x14a430f83490092 0x10c4381850701f2 0x227427982768093)) (q (w 0x2aa05dc90d0006 0x240c08389050092 0xf3c05d8df91ce6 0xc47f80991226) (w 0x242c483890d11fa 0xa1400c805b00ba 0x244a00cc02b010e 0x24140b1811f000a))) (q (q (w 0x1c2c1813f072e 0x1a2a002c90d0ce2 0x142478b6302de 0x3c5c01c813f072a) (w 0xc47f80db0e3e 0x21c00c890911fa 0x11f40bc40058056 0x42c4828b53113a)) (q (w 0x53448986930106 0x232431280db02f6 0x24344859011005a 0x1400188ff11fa) (w 0x1601580870032 0xb40a983e700f5 0x37dc00c8005062e 0x12e40bc82488093)))) (q (q (q (w 0x17ac5718c130b2e 0x16e0b28d9d13ee 0x24140bc90b721a5 0x244c04181c1113a) (w 0x59448181b900b6 0x237406d817b0376 0x6401688c9000a 0x242c47e800311fe)) (q (w 0x160158df70092 0x157a00cc1d90499 0xe4408f8d2905fa 0x12600e8219120a) (w 0x1724145829904cd 0x644828ae909f6 0x244c1e780491206 0x189c0f488ff11fa))) (q (q (w 0x1d4400e8c2d086a 0x1400180db03b2 0x55c433868e8033 0x189c00c808102de) (w 0x7643a88913079e 0x23f400288dd01b6 0x66483800311fe 0x241407d8da304d5)) (q (w 0x241c00c815104d2 0x1d4448988fd11fe 0xc46e80db03b2 0x1ebc5b94019800a) (w 0x18041cd87110622 0x63c12e89051d86 0x244c47e88ff0346 0x232430a8bc90ea2))))) (q (q (q (q (w 0x76455e861b0492 0xc46e80db006a 0x12600c802d000a 0x12431380410445) (w 0x2af45e4861b0492 0x76401a8019005a 0x1400188dd01b6 0x32ec08740199bee)) (q (w 0x1d4401986230466 0x23fc002806d11de 0x6600c88fd0006 0x64024c0db010d) (w 0x1c10a40198006 0x20c0ba8ae9154a 0x2274808814d1226 0x23fc00280db006a))) (q (q (w 0x189448588fd0006 0xca01ac0870032 0x14024801d0912 0xd447e800311fe) (w 0x36c02680cb0093 0xd4002800311ba 0x175c0b488c880b7 0x244c1448cf3120a)) (q (w 0x23f447f800500b6 0x36c02480350032 0x2d202dc00311ba 0x70c6a686190b2e) (w 0xb436a80cb17aa 0x3ec4026805b120e 0x1afc00188dd01b6 0xd43158019000a)))) (q (q (q (w 0x11f418840058092 0x6601684d11192 0x160158df70009 0xd604080a903e1) (w 0x240a024c0170415 0x26bc38c871d0dea 0x5ca026c91104b6 0x2a4c35c405b838a)) (q (w 0x20e0018a7a80bb 0x34d46ad4087800a 0x26608a8cb90bf6 0x14ec2fb89c10801) (w 0x45417080991eb6 0x26602687010006 0xbb4318863510a5 0xdbc30540a98636))) (q (q (w 0x139c4e988890157 0x33d4435886509da 0x3ac2d640b58d8e 0x23c4b789e501ee) (w 0x2aa047c0931bba 0x24e41d88870966 0x2172055c3670351 0x2d7205dcdff1d3a)) (q (w 0x11945e180591546 0x36e38085470c4a 0x1342061c0c30311 0x49c53b40e99a9a) (w 0x1964589830b1a9a 0x3c628782e281d7 0x3a058c0b114ad 0x1c04c8d4101e2))))))) (q (q (q (q (q (q (w 0x266043804d0162 0x159c021cd410085 0x2c404c891309f2 0x3c5c18d8007120a) (w 0x1447e8907121a 0x2668088293010e 0x242c24381b11225 0x23fc47e8907121a)) (q (w 0x404402680050006 0x16a04cc0990c4a 0x26402680050372 0x17602e835680b7) (w 0x2ec00b8a5f0109 0x21c37a805d138e 0x42740d0405d809a 0x21428880491c5e))) (q (q (w 0x1265db800b121a 0x232445a82471bc5 0x2b3a042c229045a 0x30ec113885d068e) (w 0x2274279898f1192 0x243448381fb010a 0x3f44e340858e02 0x3c0c04240f180b2)) (q (w 0x3de45f34085920a 0x29dc3e783c71522 0x3c40428081006a 0x1740068bb70092) (w 0x6e40a686f50c3e 0x242c18d84871226 0x23f4483890d0d9a 0x21c026800311fe)))) (q (q (q (w 0x36002805b0132 0xd602681310ea1 0x30c14480d51209 0x4c40a840499226) (w 0xd40248f172022 0xc47f804d000a 0x1a443c2403591fa 0xe24571832f0832)) (q (w 0xbd432c8f5516f2 0x1c040a6861f0c4a 0x23fc0268489003a 0x242c36688fd0006) (w 0x12442684049800a 0x3ba41a483031aaa 0x24142e481d72022 0xf3c48580ad002e))) (q (q (w 0x3b202dc06d1226 0x172413d830d03ae 0x159c48280d309f2 0x3c8088d47000e) (w 0xf3c03680b100b6 0x3ac78b405b9226 0x12448983cf00b6 0x23f448380350d9a)) (q (w 0x21c002800311fe 0x3d52006c04d001a 0x10a01acfdd0412 0x21c78b80390162) (w 0x2d72021d011001a 0x51c78b8039027e 0x23f4486890b0636 0x34002800311fe))))) (q (q (q (q (w 0x10e021804d2022 0x3c48980ad0031 0x2c46a38489120a 0x23f478b8039000e) (w 0x21c026800311fe 0x668088043001a 0x3400c81bb07cd 0x6c10b4043809a)) (q (w 0x9440bf818104ea 0x242c7258a770f9a 0x5cc18d83cd0d9a 0x23f4486802d1192) (w 0x18ac002800311fe 0x13400680190376 0x7dc07440058086 0x10d45bc900b0c32))) (q (q (w 0x239c0218be30386 0x640b280050cb2 0xac043804d001a 0x23740108906800b) (w 0x36002800311fe 0x241c030804500a1 0x1400188ff11ba 0x197c04d400d801a)) (q (w 0x6e6fb800c8033 0x3db4482823b0139 0x23444e80091192 0x157c21b84f70996) (w 0x1448088fd0ac6 0x197c224847a8087 0xc11d81c68093 0x774409811c809b)))) (q (q (q (w 0xe244648d971876 0x3cc44cf83c7079a 0x213c14d82ec80b7 0x3d42b885750d46) (w 0x2fac365803b0eba 0x1fdc3fc8a4913a6 0x124026890500b6 0x7d40fc88b500e6)) (q (w 0x1d3402181370266 0x27945128987194e 0x240447e871f019e 0x4044338831b000a) (w 0xc47f801d1222 0xaa463b800e8087 0x275c32689051982 0x23f40218913173a))) (q (q (w 0x24448088ca70636 0x24340028d570e62 0x3400d800311fe 0x1b8c60b4043803a) (w 0x1f44828ee90b86 0x244648b25079a 0x1b3448580af113a 0x33c4c387e10086)) (q (w 0x240400688fd0e3e 0x6c6ab87310636 0x243400188ff000a 0x244a021c90707ce) (w 0x24144d789d70182 0x24046ab80070636 0x1400188ff11fa 0x12678b801b0086)))))) (q (q (q (q (q (w 0x1366ab87311221 0x16e00d8293000a 0x275c48581191209 0x355c0608913090e) (w 0x3400288fd1202 0xa4c18d80490086 0x241c486805b0036 0x6e2cb885c801b)) (q (w 0x1c7c09a901100a1 0x10e002800d1212 0x241436681831c95 0x232400380bf079a) (w 0xb408689ab0636 0x3400188ff11fa 0x243412d82850086 0xc01882728093))) (q (q (w 0x2d7a018c7211206 0x176656805b958a 0xe3c16480911949 0x1b7444487530026) (w 0x8bc07087a90716 0x17408f8b2300aa 0x243c45a80311226 0x23fc1e680051202)) (q (w 0xb4464817b0006 0x1c8448188fd11ba 0x25406840138ce2 0x4c4828c5d0063) (w 0x7401688c911fa 0x2412009c7211206 0x18a4627805b0062 0x12439089030026)))) (q (q (q (w 0xb446488fd0086 0x28dc21a4013801a 0x1a1448783a50926 0x8cc03d889501f2) (w 0x1ac0df40318c46 0x1e1c4db80e3037a 0x1e843f18255075e 0xa943d4838f0716)) (q (w 0x1fbc5918055053e 0x243c4818d05116a 0xc47f83cd000e 0x23f401688c902f6) (w 0x188426e4055913a 0x1edc2f587fd1226 0x1c9c31585450b06 0x94a02ec02d1192))) (q (q (w 0x14ec0a790b306ea 0x164c01e8d0513ee 0x244c38085eb136a 0x120402e89030382) (w 0xc44858055120a 0x5ec4bb889d0026 0x240446e88c9079a 0xc47f88fd005a)) (q (w 0x10c0068049000a 0xf3410787fe8027 0xb446e8dc91192 0x1400188ff11fa) (w 0xf1c684804e8063 0xc02789f70006 0x340188012809f 0xc66fb8013921a))))) (q (q (q (q (w 0x289452480d90171 0x39743f887f7130e 0x227446484e5011a 0xc47f88fd1202) (w 0x226c1b2822b000a 0x4c118836480ab 0x3402487211206 0x1c84481803100aa)) (q (w 0x3402480430006 0x2b147c340318026 0x4a02ac1d10b26 0x241202ec00d03a2) (w 0x170c4fb82710046 0x1742c98f87009e 0x56c6fb805500f6 0x3402480430006))) (q (q (w 0x9da011c0310026 0x240444e811909ca 0x37dc01180050006 0x10c01880130092) (w 0xc400680490bd6 0x1b341ee405d8086 0x23fc480889d0232 0x37dc01180050006)) (q (w 0x1742c9804f0086 0x12401880130c12 0xf341ee4049801a 0x240444e88c90d9a) (w 0xc47f88fd005a 0x1766fb804f800a 0xc4011804900f6 0x24340098043001a)))) (q (q (q (w 0x84028400d8056 0x140018061120e 0x14410840138526 0x14484871f1e2e) (w 0x4c12d85830026 0x76a009c8dd1e2e 0xa4c019800d0006 0x402010c00d11fa)) (q (w 0x114483402381be 0x4c14980050006 0x25bc1c48a688063 0x741e687ff1fba) (w 0x23f40168dc91192 0x34002800311fe 0xc4009825b0042 0xc38581428043))) (q (q (w 0x12f430c85970cb2 0x340e18abd1766 0xc4010808304b6 0x4e01588dd0026) (w 0x35f449d40219bee 0x747ee8b7106fe 0x19647ee80b7001a 0x3408680032022)) (q (w 0xc640594031803a 0x2324004889d09c6 0x242c3668481066a 0x241413f80d71bee) (w 0x240448383231356 0x1400188ff11fa 0x344d780310026 0x10e01883228067)))))))) (q (q (q (q (q (w 0x1ec0638f8700b9 0xc400980050086 0xce0158033135e 0x1c021c1d31e2d) (w 0x4c01880331bee 0x20540124045801a 0x42740658cab094a 0xc3808e7d0bd2)) (q (w 0xc4019800d000a 0x16fa012c0130336 0x244c67985c31a9a 0x11478b8659004a) (w 0x3400980070336 0xc47f80310066 0x37d2012c02b11fa 0x4c00681990012))) (q (q (w 0xc47f80330062 0x241c002890111fa 0x260108025120a 0x3400282fb1e2d) (w 0x182a024c0330062 0x1fec4e984190496 0x159c5c4885b10b2 0x3384516861f0712)) (q (w 0x1964144891303ca 0x12448586cd1e2e 0x9448280210012 0x23fc0198031001a) (w 0x240401588fd0006 0x942004c907000a 0x429c1c48d09115a 0xf3403880a119c2)))) (q (q (q (w 0x23f400188ff1192 0x196400980311bee 0x244a012c00d0066 0x42c3918025043e) (w 0x1c02289031216 0x23fc0188033001a 0x241c01588fd0006 0x372012c0091192)) (q (w 0x24f43f98ccf0616 0x244c0eb88430692 0x1417d8f170332 0xf340188033001a) (w 0x172c015800311fe 0x944828183120e 0x11600488c911fa 0x120419a86cd1bed))) (q (q (w 0x9448280451216 0x4c48380091192 0x240447e800311fe 0x10c0274009800a) (w 0xc400380551bee 0xcc00980090056 0x1ec077400d801a 0xcc0048031000a)) (q (w 0x170c79e4025801a 0x8402786cd1f0e 0x60c012890b0902 0x23241e6800d120a) (w 0xac4808009215a 0x1400188ff11fa 0x1192001c0330026 0xea400140058176))))) (q (q (q (q (w 0x3620280028013 0x1584001401391fe 0x967d980028043 0xa018c3eb0005) (w 0xae400140338566 0x1167d080028087 0xa024c1af0005 0xf14001404f834a)) (q (w 0x1561f8800280a3 0xa02ec0090555 0xf040014061881a 0x1ce1da800280d7) (w 0xa03ec3b70005 0xfbc00140839d4a 0x21e1f68002810b 0xa046c3b90005))) (q (q (w 0x336400140919926 0x2666628002812b 0xa04dccc70005 0x339400140ad9c3a) (w 0x2c66808002815f 0xa059cd150005 0x327400140b78d5e 0x2ee86180028173)) (q (w 0xa05fcdf10005 0x259400140c7a07e 0x600480008197 0xa067cae50005) (w 0x14b400140d19d42 0x356428800281a7 0xa06cc3550005 0x2403440dd97ee)))) (q (q (q (w 0xbe01780028013 0x2fa001c1ad0005 0x972034c47d0b86 0xf8420d40df804a) (w 0x23fc01688c91226 0x36d42a08b8681c3 0x368c2c18adc81c7 0xa5c33540e9823e)) (q (w 0x3df40ac876e81d7 0x36d467e882b01c6 0x2b2a076c58317be 0x2c2c46440ef8e06) (w 0x3d6024800e81e3 0x241207dc5c91d81 0x648189130002 0x10dc26584d91581))) (q (w 0x14c4198563102e 0x28f40da87f1023e 0x64a07ec31b133e 0xa6402841018746) (w 0x39cc73b819c820f 0x217 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298140915529011150880),(1,9335174024612271333490),(2,76473745587107379572523122),(3,14698602610),(4,1342132619454013450),(6,193),(8,8892389116447518769199),(9,64),(10,2535541388330094334811160543748113),(11,14698537099),(12,9187519004480523280431),(13,9335174021314071699570),(14,1777779),(16,46),(17,123323420671523352381489177),(18,12148170866),(19,1058472920454586482),(20,9187519003931036016754),(21,33),(22,1843357),(23,1058466873409642653),(24,16980091061),(25,15772000427),(26,5050916748231932676825507435839602),(27,995415378846400626),(28,15436882137),(29,12987016787981905813536),(30,15101272268),(31,309519165923762285324668370958),(32,1121520014421336178),(33,15771984011),(34,98415552807026),(36,14698111115),(37,1121523315238363340),(38,614090802635293012557352525856),(39,14698127515),(40,103366039781530),(42,16980091037),(43,1058473471284658290),(44,14161666199),(45,1121520016971981000),(46,1342130966025822218),(48,159),(49,1058464124160827534),(50,1058472920454709362),(51,113813211979915),(52,120407060095051),(53,1466523),(54,1121528813870309583),(56,1139547611097047154),(57,1548467),(58,1121528814138720432),(60,55500400845644456337817044060641550367),(61,1058472921126355058),(62,1548459),(63,127008090218611),(65,12013690994),(66,16980091053),(67,12684992669),(69,43524908566333550380703766),(70,139103993290957),(71,1022660879583570851239934812175),(72,120410080436338),(73,560806112307312164021452330342159718154272),(74,139103993299117),(76,136904365744242),(77,1017933921571094642),(78,8523382169133892862102),(79,990912328974418034),(80,9335174024612539990130),(81,1040430481513177223),(82,127007485730951),(83,127008761372879),(84,747749939867752461023859564586),(85,61147023404446352143336132103339712560),(86,129207314825355),(87,136903292002418),(88,139103388999794),(89,120960977100914),(90,20771621605576233811008822553218514976),(91,129206375235757),(92,16980091048),(93,120960977576075),(94,1139547610023649480),(95,120960977551517),(96,5132066158321991996705743103713312),(97,75264524660127114046881839),(98,8892389116448727556210),(99,129207784521867),(100,1121528812863389868),(101,9187293785461324038258),(103,139103322087597),(104,139103993348269),(105,132506923581613),(106,139104597278888),(107,76473450479741743960539250),(108,124259243548786),(109,5132066196407620025691424876519538),(110,139104597278877),(111,98417834786930),(112,11807051237988153819168),(113,616563661100768457776327753842),(114,76473745551076932749303922),(116,75263934292219025437900823),(117,1080992019110232201),(118,41376886882631254343316001229473267826),(119,75264487744112722557075570),(120,11806618837439822102560),(121,874050957662197947152369704974),(122,120406926311558),(123,122414291183444772564230166),(124,1121520566727778418),(125,15200680120022513418272),(126,249948204666270947511558294147600240297794127607881742),(127,127007485648912),(128,1121528812796190873),(130,986407080079597715),(131,103366039650347),(132,8523409193480704680050),(133,1040455773166624815),(134,2031731),(137,616566985867926131068355354738),(139,1445717610041507888),(141,53497365846896096621805582),(146,29319661219454987001913369),(149,968390482010407065),(150,11142306355109513519118),(151,626468692756820482796610510962),(156,1843228),(158,9335020892325443477618),(164,68009715224190602435248151),(170,34155954793723862473629710),(174,1013430876934185105),(176,7637843846113057095727),(178,1121523315909451977),(179,264946977058585738679398121486),(181,1053936882281431087),(182,7084346956007787855919),(184,58488567355921001171205125268318715929),(187,1841989291971141638),(194,626470506182420867191395188783),(196,75264524660127114650861615),(198,29319661219454985995280398),(203,1040455772025176111),(204,9335174030109829611634),(207,990912325082046578),(211,76473745627640326176055410),(213,76473745627646373356224626),(217,1121523315238363289),(218,19647110820264355939172366),(219,8671010155020405497970),(221,1121523315909517519),(226,8671010164368804298799),(228,9335110967620418527346),(229,616563963110808357464184045682),(230,9335174030110500823154),(231,986402131606552718),(233,616566986015761324875837227055),(234,9335174030110165229682),(240,1139547609620979900),(241,1121523862712033394),(242,1121528813870399535),(249,9187491978484712587378),(255,932353985121181743),(256,43221496380180544797007894),(257,1841989291702673418),(258,9335151512112833700045),(259,864778000075456545),(265,9335110974218159480946),(269,1139547611097399488),(270,968389927623508082),(272,105563720744993),(274,9335110970919221911666),(283,8671014676761907445807),(284,279794096136885655473190256654),(286,5132066194593862289307869608345714),(287,76473413541126329459925016),(288,1053963823470993606),(289,9335174024611533095065),(290,9187519004480456212649),(291,1040445319886348313),(295,968387733029593223),(298,222104838832168),(300,972895731106128019),(305,31131758528153741401669642),(310,13577312604388730609711),(311,1139547611097391308),(316,1010265462141119309309181952025),(318,1117015867454496920),(320,130868618266211813188427790),(321,626472924366146531821647741042),(326,623997044324473762466254495859),(327,7464513553994379998260925821222956),(328,542281209981927381692559122446),(336,5132066196407472388682942389018738),(343,560846487607681651636061299331575784505376),(360,9187451431790186463334),(362,106690101873919229694304270),(365,68457675951880885720917222853313921056),(366,7464223873909382567510261274902572),(367,136905372786861),(379,9335174016915689930866),(381,75264524660127114785833074),(385,1121514519010885746),(405,2031835),(413,9298240006267967594703),(418,623994625882480176606483972252),(419,1008925627905581208),(423,139103321694353),(424,63145469517484062153582065170546065440),(425,76473708761182573151199346),(428,786460),(430,1040453024588947570),(432,968390482010407054),(433,5132063720829772909830683879923826),(436,4612122915974116999197),(437,12766200861180406939674),(439,7707625170669437038695704552898632),(440,76473708761182573487120594),(443,1121530463406276722),(444,344406966280489292627176340900462405435506),(445,3724368744993824620565539639617852106329964558),(450,121510196109427),(457,10551830369978246414353),(478,127008090284239),(481,1040451924875927757),(499,1753203),(522,309519165923766780676683456544),(541,534855082268526168386226962446),(562,1139547610090717298),(599,1630361895557537869),(601,15200626076826045120544),(641,118211795902578),(645,9187514494833447780466),(647,118211661160562),(669,1139547608681250930),(694,4612122915974116933661),(700,36271058496239748084465688),(719,118211594018951),(727,9335092956520511103090),(730,121510397894811),(742,1824008982483238941),(757,9335174024612942643314),(762,1139527816330846322),(776,1139534415615697111),(785,129208120270962),(788,15705333875),(807,299615645461887276137289482254),(819,19647258389713345988214801),(822,1117025214578606280),(838,1139547610694828146),(844,1008911880251703329),(860,9335174029561348718773),(883,134705409843314),(884,134705409581170),(886,124808731189362),(896,139104933027954),(897,136905641074802),(906,9187564034978970435768),(920,36574175444396339576037408),(922,12322785372643577421855),(947,136904700723249),(951,7969961829223145652376),(953,279803768244540444497489870862),(965,71032952232058840738758770),(966,626470506182407361891413753970),(974,1121515066619011186),(984,3547423),(988,139104396075240),(991,3186983),(994,3350823),(995,8302021239695461113970),(1012,9187464955233519591538),(1021,3547457),(1027,224306009833544),(1038,14508844018487257410486286),(1041,14508844018487257410486289),(1045,1017933926738837618),(1047,11807033183448947097632),(1049,124836680667673518697349151),(1052,927828394320977935),(1056,3023201),(1070,1139547609688113266),(1082,37783396411922745173442592),(1085,124259109585010),(1089,24181431311140196295327758),(1090,23879015370781403396653070),(1092,3416445),(1093,8634116677871190270156),(1097,3383659),(1112,1040450275608043655),(1115,96718677764131256539545629),(1117,65289927066290934544212104),(1118,123709554892945),(1125,1139547609419292786),(1138,12322934001327489499150),(1142,9335106470618532126927),(1148,136352327991353),(1159,123709756219537),(1173,4564076983260720467581598351704078),(1177,8855365002463449587776),(1184,1058472919313989746),(1192,12987070831177367224352),(1198,37782879903088132489469969),(1200,15200626059232449781792),(1207,3383583),(1216,106390084321065885076414496),(1218,119311441690777),(1219,3383599),(1220,12986944725439260139551),(1222,279803768724178316658479456278),(1231,11806425149669892284448),(1237,2031830),(1239,2031846),(1240,8597196169775274377330),(1242,139103321661585),(1246,14508844018487257410519054),(1250,1121523864993988761),(1251,1139547609016713330),(1252,19647258394216945615552526),(1254,139103322169504),(1257,3514721),(1260,8265136759850902552728),(1262,309520072249192106574746091552),(1266,3383643),(1274,127008023109834),(1279,34154552733070276633559054),(1285,15101272217),(1287,128105185640615),(1288,37783359374302366711218200),(1291,1139547609419415666),(1295,1139547610090455154),(1297,19647258394225192422604814),(1298,3383631),(1302,1139547610493419634),(1310,19647110820264355939139598),(1312,14508844000472858901004302),(1316,3481969),(1322,19647110820272602746191886),(1335,32340684347767820887670790),(1339,19647258394225192691040270),(1344,8670960626972531286130),(1346,9335174018562608398450),(1352,3416427),(1358,139104396075177),(1362,1017933926604423282),(1363,13577366650333239574576),(1370,9150666051479267508390),(1371,123709622509772),(1373,986406525491798130),(1374,136904298930380),(1376,12322780866295170981919),(1378,123709890977992),(1379,111225787599529898595065903),(1381,9187577558973267247304),(1382,66497856833785376866967579),(1386,1139543212648243404),(1388,29319845722916825407553568),(1390,986407080079573106),(1392,1053962173465329862),(1398,79167991570447),(1402,120410617782426),(1409,1121520016703504534),(1414,23879015370789649801011222),(1415,13356005721448725102666),(1417,136905372786864),(1419,12986944727638752886807),(1424,1842040971433844776),(1427,1040449725517127830),(1430,1589876225336541216),(1442,37783211917454912755327005),(1448,13893189767),(1463,9298240006267967209642),(1464,1121530463808970968),(1468,1085495068377948360),(1490,1139544861982859464),(1492,9187537018878160076914),(1497,136905372827879),(1502,1630427866926506058),(1503,616566985867709920896671514656),(1512,9335137985368885264541),(1518,1062978720179241074),(1519,1121520016971981005),(1523,1139547610761625714),(1526,9187564032777866510481),(1528,12987485177736650776608),(1532,9298240006267967611082),(1540,113813010661514),(1541,9335174018015335997554),(1545,76473745650166570851860680),(1555,1139534964968824946),(1565,139103053611165),(1571,1121520566459342962),(1572,1085494518957662409),(1576,9187537021627811831922),(1582,8523377665534265466995),(1583,1139534962686836850),(1586,1085496717980950733),(1588,1058472920589369458),(1590,15975173127648921772049),(1597,127008761258150),(1600,1040450275608019079),(1602,9335137988668561154249),(1605,118207768879242),(1606,129758144356491),(1610,1135039612953878729),(1615,7969961827575354515570),(1621,1139544862318362829),(1624,1058466323184050376),(1626,1085496717980852429),(1627,1121528812594897041),(1628,136903762043084),(1631,136903761952921),(1642,162179173138438),(1646,1099002568590942322),(1658,34155991763780352531103776),(1668,1139547609687883890),(1669,8338910223695174844530),(1670,1139547610694869106),(1676,118761685901447),(1679,113809252556943),(1682,34156139337730741036646417),(1683,986399382491603098),(1686,129207784562827),(1687,127007486197961),(1694,69823546729544850863652978),(1701,129206509478030),(1702,1135039612953886923),(1704,129206509478086),(1706,9298280541963685626060),(1707,131955220553809),(1709,9335174016363585175666),(1712,1053962174002225353),(1726,1121523315305160857),(1739,1139547609419415733),(1745,117658348617751),(1754,120410953375858),(1755,16644694215),(1757,136349642924089),(1764,113260301246479),(1766,119853948723275),(1770,11806479192865420779552),(1772,1747432393037717551),(1774,1824007878944710662),(1779,1819489987075645487),(1804,29319845736440270149992480),(1810,129207784546474),(1817,10551947455322220896270),(1818,1040448076048335047),(1847,76473561110659443088392348),(1849,127008023109774),(1850,128107534688406),(1858,1040450824827379878),(1860,1884247),(1871,131945757810735),(1891,7969961829221736317074),(1899,1085466478122467473),(1907,9187460452737296728210),(1915,1121524415823773900),(1918,8597218685024632193230),(1931,1884374),(1944,11806425149670160719904),(1946,23878056036510077672480790),(1948,2398328957001978265617),(1960,129207314800775),(1962,1121530463808970936),(1966,1085496716705767594),(1969,7708172341677700124820318760296474),(2002,2398346971400487747601),(2012,75264635291046463315312792),(2013,136905372278929),(2014,10551893420373096783894),(2022,279807093454708262015361998880),(2043,132506654679185),(2047,1121530463137374361),(2050,9335110971468507898056),(2053,1139547611097522381),(2054,32342344752912628957028366),(2056,1884275),(2057,309517351944682983435171766286),(2082,72846414748459278966317232),(2094,10551947454772330766350),(2099,15237573604870793191453),(2110,1139540463197946044),(2141,1139544861915750605),(2148,8302021240799134081227),(2156,114852565058373786924490781),(2162,75264524642109967430238414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10dc03c8dcd1581 0x43203cc0210ac6 0x18a4808810f83ca 0x2ec60941158042) (w 0xe140ba836b001e 0x157c03c84f70206 0x2404485801d1902 0x207c01086290032)) (q (w 0x1a4483e4079906e 0xd9c16d82dd120e 0x27244b7829d078e 0x47c0f7881d147a) (w 0xc6c140886d00f2 0x18a400c87190c56 0x43439089030042 0x4c485890d1202))) (q (q (w 0x4c05383e68027 0x23743149011022a 0x4c03f8dc88027 0x4e8088021003a) (w 0xf1c3a581e11ded 0x47c51e89c90712 0x97203cc08d013a 0x19844838435019e)) (q (w 0x365c3a582af0e1a 0x25bc1c482c50e8e 0x3ef451e89c9103a 0x21b4393801d0c56) (w 0x236010831b0502 0x1cd427080bd120d 0x23408f8563086e 0x207c00e807918ba)))) (q (q (q (w 0x3447f831b0502 0x1e648083e70042 0x1e448686a51765 0x237400980211b92) (w 0x404400e807f2022 0x29bc1794013821a 0x170c05f88c880f3 0x239401d85d708fa)) (q (w 0x335201dc845103e 0x7c13a826501ce 0x27240f680fd00a6 0xf844b78a771446) (w 0xb407088c90fe2 0x244c2d2803b120e 0x23fc18d8281103e 0x1fc44b78e32803f))) (q (q (w 0x241c01680e11192 0x211400f89051302 0xc6c39082811206 0x34489801d11fe) (w 0x84480862b121a 0xb7c146401f8ce2 0x434006890305a2 0x1afc00e862b0e42)) (q (w 0x170c05d401f803e 0x274079800f0c1a 0x1c84481850d1902 0xec3d88fbd023e) (w 0x240400e8d570522 0x16a01dc90d0042 0x1c8408689030032 0x18a4010803b120e))))) (q (q (q (q (w 0x355c07989808033 0x240c464802d120e 0x6448287212026 0x2404489801d121a) (w 0x18a4087801f1216 0x40440108dc9003e 0x7403f801311ba 0xf6420c4013a022)) (q (w 0xc435c4019871a 0x5c45908418803b 0x20ec011830d0626 0xa8c179401f8fe2) (w 0x48c3e2820304ca 0x1efc13280788063 0x375201dc3131bb2 0x21143fd803b0716))) (q (q (w 0x48c18980310046 0x25bc0f68fbd01ce 0x7c4c38097003e 0x28942b380fa8063) (w 0x25c2408ac10876 0x39c21e837a8077 0x4e015801280a7 0x16e0278d2f1a4d)) (q (w 0x1052009c0610025 0x8203cc5d707c2 0x304486407f83ca 0x84480808d920e) (w 0x276009869911fe 0x2bc34085b500a1 0x2e41d28761004a 0x1c0450b88cb10ba)))) (q (q (q (w 0xd1c56a40a78d1a 0x34340d580a7013a 0x42ec55e409d8026 0x34340d580a7013a) (w 0x65a04ec0130e02 0x4c01086230892 0x19406c813a814f 0x4c4d780af8c46)) (q (w 0x4c00340bb813a 0x2ec01389ae817b 0x2744d58013013a 0x2be01380ae813b) (w 0x2ee009821300f5 0x30618d8dc91479 0x33e110834f040d 0x249c45c89330249))) (q (q (w 0x368c06040e7925a 0xa3c5ee40f3921a 0xa6416283671492 0x3ef440e89c90f5a) (w 0xc6c3158013012e 0x3cc480890d0042 0x240c46e802101ce 0x1a6400980af1b46)) (q (w 0x39c872818881cf 0x2bc31180210e4e 0x4c05789ab0026 0x2ea432f8cb081cf) (w 0x3e4079c245046e 0x4c03d86230042 0x25c74f8a3c81f7 0x237447f89010042)))))) (q (q (q (q (q (w 0xbc634861c81fb 0x1ec0fe82210bbe 0x37c43d402f8026 0x443c584350cba) (w 0xbc07e80d318ca 0x39c03d80fb11f2 0x8431180af1b46 0x20cc011402f8026)) (q (w 0x24246ab8154815f 0x243418d8097120e 0x23fc46e89010042 0x1d2073c02f01bf) (w 0x211405740758616 0x1d420e82810fe2 0x244c48388b50a16 0x840098097135e))) (q (q (w 0x2722057c8dd1202 0x182c011814b1642 0x241414085c9108a 0x22d41c7800700ea) (w 0x8404b8913120e 0x142c46e8dbb0026 0x39c0578dbb1202 0xbc47f86990026)) (q (w 0x8e0178f17013a 0x2be489802d01e1 0xc2c30a89b10da9 0x840608a3d121a) (w 0x419c3f840c18026 0x241427b80e79192 0x3a4581802d015e 0x3c5c01c80c1023e)))) (q (q (q (w 0x8404b89af1226 0x23fc04e89010026 0x30646e802f0046 0x3bf446484f71689) (w 0x1d2c482802d0dee 0x3c5c01c80e30e8e 0x4c1c4809d1226 0xbc47f80c11b76)) (q (w 0x8e01588dd0046 0x8400981990119 0x8f47dc8a84805f 0x13448340398e02) (w 0x24044868021005e 0x3124373855c809b 0x3743c68bd10892 0x232402a85f5011b))) (q (q (w 0x2f41ae8905201a 0x241c4858901012e 0x1360098021009a 0x3fdc30585c301a9) (w 0x15bc4b78d571076 0x241c0f7808b031a 0x1c046e48901116a 0x1344818da31356)) (q (w 0x1a6401080230026 0xfc482404d91fe 0x244c48380071aae 0x4c486831b1216) (w 0xb4201fc021012e 0xa04482884517e2 0xc2c4898907000e 0x25c009862b1626))))) (q (q (q (q (w 0x2542045c6bf0042 0xc44828577165a 0x244c45a80071222 0x22c47c89071216) (w 0x18ac0108013007e 0x23fc34c80231202 0xa740b8403f809a 0x28f440e883b071e)) (q (w 0x241c0f7803112de 0x242c6e48901116a 0x13401f8da31226 0x1a6401080230c56) (w 0xbc480403191fe 0xc447f8699135e 0x18e400f8f34805f 0x7e7de8b0d12de))) (q (q (w 0x159c2b284f71c31 0x47c01d843b086e 0x24142e48481003e 0x241c45a80071212) (w 0x8404b890b1226 0x8c01789010026 0x3c5c01888ff0d32 0x379a00fc8dd0062)) (q (w 0x1734488882f0032 0x25bc22e85830fe2 0x220c442892b02ce 0x2324240817d1c66) (w 0x242c003802d120a 0x24040108013012e 0x6600f802311fe 0x342448683c71e61)))) (q (q (q (w 0x17ac01e85ef2016 0x1d9a011c0130042 0x8c48980e1116e 0x7bc464896f0fe2) (w 0x23fc4d58dc9005a 0x644818da31d12 0x2374015801f0042 0x32ac55e885c8033)) (q (w 0x7e0098701039a 0x27a00cc0610031 0x3b9a011c0130212 0x143c14185551aa2) (w 0x72401081c500b2 0xbdc3b7402f8026 0x4c01789c700e6 0x840e289ae805f))) (q (q (w 0xbe00c802f0026 0xbc0098d0d1e2d 0x31ec0518196805f 0x21ec0689005088a) (w 0x4c010862318be 0x97422881b68063 0x2c469680d1008a 0xc600986230062)) (q (w 0x64018802f135d 0x2f9c03e8f5c805f 0xee00986a504de 0x1ee41b880591ce9) (w 0xc401d86a50cda 0x64018802f1e2e 0x12c001853a805f 0x2aec00740038026))))))) (q (q (q (q (q (q (w 0x2b840ff84d30166 0x1fe44e9860b0b86 0x9f447f899f120e 0x159c2268021121a) (w 0x4c00c88f9077a 0x25bc4b088fe8077 0x159446e811f03de 0x20425c875f0dce)) (q (w 0x39cc55b861113ea 0x113400188f90076 0x8400c810b077a 0xe009890d005e) (w 0x170c2e580dd1191 0x342461d8e6e8077 0x241401d8ad9078e 0x161c47f831b120e))) (q (q (w 0x16406d82830ace 0x64380846519ba 0x1894613890d0042 0x26bc009802f0006) (w 0x1c44540038006 0x4c036802f04fa 0xee00c8003077a 0x129c0c280cd2089)) (q (w 0xec47689cd2192 0x11344fa81ff09a6 0x640178021077a 0x1554120403b8006) (w 0x86c0ea84651816 0x167c022403d8026 0x5c6da882b06f2 0x189406c803d06c6)))) (q (q (q (w 0x6400980030076 0x27646094003805e 0xa1c4658e85068e 0x7400c8039074a) (w 0x8e448640398026 0x134404088ff11ba 0x2e9429d84b9078e 0xe40b285eb157a)) (q (w 0x4c0018da30e02 0x26ac00c802f0042 0xe60018f170006 0x29401280cb00a1) (w 0x22747dd83a50172 0x1c40b588ff1e72 0xe2400c8021002e 0xee00987011eaa))) (q (q (w 0x14bc6848073138d 0xec642859d16f2 0x86c00f865911ba 0x4c0018da3005e) (w 0xc4d580190072 0x1a62001c0031e2e 0x2542001c003019e 0x2414483891305aa)) (q (w 0x12c1e181bb0042 0xef42b38e730102 0x243447f831b11ba 0xbe00180190042) (w 0x262201cc6230675 0x24a01dcac71082 0x67c58785c31126 0x29404d800f0c3e))))) (q (q (q (q (w 0x16c23e803b09da 0x15b469288c9113a 0x244c18d82470d26 0x22d448689071216) (w 0x4c01c80170e4e 0xc47f88dd0042 0x3e9407f403f8032 0x244c00788c907c2)) (q (w 0x23fc46e8021005a 0xfc0b28ac50166 0xbc6d18003002e 0xbc00080130032) (w 0x353402d402f8006 0x241c12383691192 0xd41c48913116a 0x30c64a865900da))) (q (q (w 0x302201ac0130042 0x19645628d4d0166 0x4c01080c3192a 0xc47f8035002e) (w 0x1b40008019005e 0xbe0018019005e 0x5c0488f51001d 0x6400980358932)) (q (w 0x113c55d81ce807f 0x20ac76380451972 0x5c0098db501b2 0x6401f86251e2e) (w 0x1dbc181403f805e 0x352c65c83610a06 0x4c51e804b8102 0x21142598278809b)))) (q (q (q (w 0x2724140896f1642 0x12a028c31b03de 0xf841ac404b8026 0xe3c02589c900a2) (w 0x244c45a8905009a 0xbba02cc0210636 0x261c13687c90012 0x1fc4318818b1bba)) (q (w 0xc6c20e89ff036a 0x924033821c80db 0x186c0a48b031a32 0x25444838583005a) (w 0x2114436806d0296 0x48c484804b0502 0x47c4828913116a 0x19c401f800300b2))) (q (q (w 0x4c486831b0032 0x2374010802f11fe 0xf6c2d4841480b3 0x18b43298255161e) (w 0x3dc054826d053a 0x261c4498a4903d6 0x1a4c3f887f712de 0x23c328809280cf)) (q (w 0x9542e48051016a 0xe3c1c583df120e 0x19c20e841b01c2 0x1a4c010831b0026) (w 0x13d42e98f6280a3 0x201c04481e707b6 0x12bc52a8a6f1042 0x18b431886530406)))))) (q (q (q (q (q (w 0x2a9c13682a30ca2 0x224c4448a490152 0x1fcc3fb898713ca 0x1a4c18d841d0fe2) (w 0x9b2033c1210246 0x2a4443186790c5a 0x29bc05487cf130e 0x484033838f0716)) (q (w 0x1a4c48480510246 0x242c48988b5120a 0x23740108019098a 0x23fc78b890d00b2) (w 0xfc01787270006 0x2646238bec80a3 0x1bfc1a840598026 0x241c28e88710b92))) (q (q (w 0xc4c03a83db1642 0x840268419015e 0x19c400986bf0e4e 0x20ec3f887a91112) (w 0x13602581ef12de 0x140c181857d0edd 0x1c5464f8ec680cf 0xa647ae8cb9086a)) (q (w 0x84026881d0712 0x4c03380750096 0x17241ef8756809b 0xbbc483800900ba) (w 0x23243e48987005a 0x62c0be8ddd0fe2 0xa0444881b5083a 0x92406683448013)))) (q (q (q (w 0x241c2c1802d0c36 0x48c004814b12a2 0x1d41408845009a 0x84338804b00c6) (w 0x241445a891300ce 0x14447f8003007e 0x162004c0130032 0x9e4483404b9f76)) (q (w 0x2c843f880e1009b 0x3ce47d2896f071e 0x13202cc3190726 0x5f410188c9005a) (w 0xe3c537404d8316 0x199c0da89bd06ce 0x1640918121009a 0x2bb46368319108a))) (q (q (w 0x3554254804b113a 0x241400486251216 0xc0108913116a 0x19c47f8051007e) (w 0x3c5c46e8013005e 0x21ec71a4009805e 0x4c0108045032e 0x25040128a0e805f)) (q (w 0x2c2288d0b00ae 0x804739400b805e 0x2447c890d0636 0x9600c802111fe) (w 0x12e4040811b0da5 0x944fa888b09a6 0x7146db88ff11f2 0xcac00989ab0042))))) (q (q (q (q (w 0x39a012c0190012 0x140c2d180af005a 0x47c5938d6109ee 0xef41958905004a) (w 0x844d58913038a 0x23fc00488f90006 0x26bc46e80190026 0x34030802b0012)) (q (w 0x34f425b8bf88007 0xc2c58a81018a 0x26009862301f2 0x240e9803901e5) (w 0x188c0108d0d01f2 0x2b402240098026 0x188c6da882b004e 0x1ac43d40198026))) (q (q (w 0x644d54025954a 0x319400884348033 0x4c31180250042 0x6600480188023) (w 0x356c05c86ad17cd 0xc009879d1196 0xc00981a7004b 0x2b740568c8a805f)) (q (w 0x4c001858b1b6a 0x13621880ee807f 0x3c5a028c47901d5 0x3a02bc019007e) (w 0x32dc0644059815a 0x15c00c89ae80bb 0x15e636889c8033 0x10d400784971751)))) (q (q (q (w 0x314401380d91afa 0x4c31180030b16 0x34341bb87030002 0x18e00980190c46) (w 0xc012858b1e2d 0x18c06f406780c6 0x232445d800e80db 0xf845a88c8d113a)) (q (w 0x2d44ee84f30d22 0x23fc2e4831b19ea 0x644838913120a 0x243403380210e4e) (w 0x19342178acb0dee 0x9741d189c500a2 0x4ac247879d016e 0x1b4009858b009a))) (q (q (w 0x19c00080630006 0x984508404d8032 0x8452089c9147a 0x3892028c003028a) (w 0x29c00784350086 0x188c01380d9184e 0x11f458640438026 0x244c2e4898c80c7)) (q (w 0x714021811f1202 0x241c486890500ca 0x4c01088dd1356 0x1344d7804d0032) (w 0x2f9c54e80b88087 0x35a026c6a50026 0x1344d780130062 0xbea018c0430032)))))))) (q (q (q (q (q (q (w 0x13600980210186 0x17444e84e30029 0x24042c5850b0f3a 0x3c5c48389051226) (w 0xc009802111fe 0x64021804d0062 0x127402283028063 0x3d74345824f0256)) (q (w 0x4c00180330d52 0x162c080879d04ba 0xc00980311e2e 0x237400c8043009a) (w 0x10dc03180c68063 0x36408f8197001e 0x26ac4808065004e 0x4c31180310042))) (q (q (w 0x32d4696800a804f 0x188c06980270216 0x10c00c80130042 0x2e46e8031135e) (w 0x26009800900f5 0x199c02980351201 0x31b41f08051103e 0x227457688c90632)) (q (w 0x23fc489802d1212 0x1c9c33880130042 0xc48785a50012 0xfc481800b005e) (w 0x199c45e889c8013 0xb4464817d07c2 0x9447f89051226 0xc01085970012)))) (q (q (q (w 0x5b436940098016 0x4c01086a506a6 0x185200cc003136a 0x2ec2ee8013025e) (w 0x2404272864e804b 0x2444484889d121a 0x6411f80251072 0x240c04a80bb11fe)) (q (w 0x844da82250bba 0x2c00181450026 0x95c5b740198012 0x29dc12f8299156a) (w 0x232418d83e11446 0x244c016890d1b92 0x188c008803911fe 0x2400580130042))) (q (q (w 0x41402c40118032 0x4c3e385851b6a 0x207c02940258006 0x22746368fa50cce) (w 0x240446483e1121e 0x244c01689091b92 0xd42d280030042 0x4447f80251206)) (q (w 0x2c33880130032 0xc28782588023 0x1ec4d740198026 0x2c00980090022) (w 0x2a12004c02b11ba 0x1c0465f8fff0bca 0xc009801d0142 0x461028cbe8017))))) (q (q (q (q (w 0xc00980a10e02 0x2bd465f40258cb2 0x1ba4376806b16e2 0x1dca013c0130006) (w 0xbe04b898d00d2 0x2724018c0810395 0xc2019c0030026 0x2aa018c0030026)) (q (w 0xc451e828110da 0x1c9c01789010066 0x1e4464831b0c56 0x216c5de402f8042) (w 0x294140847d0136 0x227400b803100b6 0x152c01d8d251aae 0x1a4c03c88c9005e))) (q (q (w 0x2434005831b1226 0x1c48180211216 0xf845df400b8026 0x44c76b40178bae) (w 0x19640f18b13046a 0x41a017c0030026 0xc647d28823078e 0x353405f40318042)) (q (w 0x21140188b170b86 0x13c017889d18da 0x9448980171192 0x2c03f8659004e) (w 0x1c481802111fe 0x241c0038f170026 0x392003c0090026 0x20c002858b0542)))) (q (q (q (w 0xc0098a1f08ca 0x59c566889c8017 0xdc480809712ba 0x172400180130042) (w 0x267a012c087120a 0x28b41c4864d022e 0x14ec3488cbf0486 0x3ffc12e808517ce)) (q (w 0x4c001801d0e02 0x76010890d0636 0x9e00081b31201 0x244c2e486931f9a) (w 0x23fc001890d003a 0x84004890b120a 0x1c040088a2c803b 0x9a008c0030026))) (q (q (w 0x2324017889d12ba 0x19640088913002e 0x241447f8003003a 0x4b2008c0091216) (w 0x24c12a8987011e 0xf6c1ef86510ca6 0x17243498415016a 0x2434005831b1226)) (q (w 0x8448287270026 0xf407240179212 0x4c50f8083000a 0x2322002c0090006) (w 0x37244808025201a 0x7678b89050042 0x61c33982630c75 0x1d542d685ab07b6)))))) (q (q (q (q (q (w 0x15e41b785270a3e 0x2244277864d12a2 0x10dc41b88451096 0x31b400a86cf008e) (w 0x12a435a800f02c2 0x12c0958d19113a 0x311c12e82c1003a 0x3a242c580190202)) (q (w 0x1448985c91e2e 0x18944848099002e 0x241c48589050022 0x514010800711fe) (w 0x4c39380090006 0x1e195800591ba 0x347c645850f164d 0x4c4fa8e7300be))) (q (q (w 0x22744d580118006 0x24343988d5709e6 0x1447f89071222 0xcfc0c240158042) (w 0x15fc3c690450172 0xc01083bd130a 0x23200bc01306ba 0x40344648055027a)) (q (w 0xd7400b8dc91202 0x242c00980030042 0x1c4d589050012 0x5600a8005120e) (w 0x44400789851161 0x77c0ee806f00ee 0x59c44e8175046a 0x846e4890112ba)))) (q (q (q (w 0x2112007c5c90006 0x159c4a8801100ae 0x4c1ae800f077a 0x23244d58021120a) (w 0x172443a83c707c2 0x242c4888913120a 0x5400388ff120e 0x144d780050012)) (q (w 0x17aa002c02b11ba 0x1e00180130b2e 0x3e00180130035 0x26aa008c04901d9) (w 0x4c0038a0b0b5e 0x2a003c0050006 0x26bc00f800f0bba 0x1400480070c4a))) (q (q (w 0x13ac2958806800f 0x43640bb875309e2 0x24340948693158e 0x21b44488fa50cce) (w 0x97463683e105be 0x242c44e88c91226 0x243c48188ff005a 0x1c00480210052)) (q (w 0x165c6be80130082 0x22f2005c0050006 0x3e00280030b2e 0xc00981b303e5) (w 0x2c000800b000a 0x3d40114001800e 0xc2c288b10032 0x2e00080051356))))) (q (q (q (w 0x16141de803702b9 0x4c00580050006 0x24048098138802b 0x20e448589051226) (w 0x842c283bd002a 0x1c00280090006 0x600089ab0016 0x20ac09580110089)) (q (w 0x3e40018bdf0fd2 0x18940028f170026 0x4172001c0090002 0x38446487f112de) (w 0x24140448319005a 0x3c47f8003113a 0x26bc0108007000a 0x18401588dd0002))) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h59 h61 h91 h95 h104 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,Z779,Z1547,Z2380⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,(R u18 Z984 18),Z1866,Z2733⟩,⟨⟨(R u65 Z449 65),(R (R Z4038 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1166 95),Z2091,Z2992⟩,⟨Z626,(R u82 Z1331 82),Z2254,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3696,(R u1 Z103 1),(R u1 Z103 1)⟩,Z795,(R u95 Z1635 95),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z331,Z3903,Z331,Z331⟩,Z1038,(R Z1899 u97 97),(R Z2776 u50 50)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1197,(R u34 Z2122 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨Z652,Z1439,Z2274,Z3452⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,Z820,(R Z1770 u33 33),Z2630⟩,⟨⟨Z372,Z3935,Z372,Z372⟩,Z1076,(R u98 Z1950 98),Z2871⟩,⟨⟨(R Z563 u91 91),Z4112,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1228,(R u98 Z2163 98),Z3117⟩,⟨Z695,(R u95 Z1485 95),(R (R Z2328 u111 111) u125 125),Z3500⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,Z924,(R u34 Z1802 34),Z2682⟩,⟨⟨(R u1 Z411 1),Z3966,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1119 82),Z2019,(R u59 Z2926 59)⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,(R u18 Z1293 18),(R Z2220 u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨Z722,Z1516,Z2361,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,Z783,(R u127 (R u95 Z1589 95) 127),(R Z2457 u47 47)⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,(R u82 Z999 82),(R Z1875 u33 33),(R Z2749 u119 119)⟩,⟨⟨Z459,(R (R Z4044 u27 27) u91 91),Z459,Z459⟩,(R Z1178 u119 119),Z2100,Z2998⟩,⟨Z632,Z1394,Z2258,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,Z805,Z1644,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z335,Z3913,Z335,Z335⟩,(R Z1046 u17 17),Z1905,Z2783⟩,⟨⟨Z530,Z4068,Z530,Z530⟩,Z1211,(R u34 Z2132 34),(R u59 Z3073 59)⟩,⟨Z659,Z1447,Z2285,Z3462⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,Z824,Z1780,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z382,(R (R Z3944 u27 27) u91 91),Z382,Z382⟩,(R u18 Z1083 18),(R (R Z1982 u47 47) u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z574,Z4127,Z574,Z574⟩,Z1235,(R u59 Z2178 59),(R Z3121 u123 123)⟩,⟨Z704,Z1501,Z2332,Z3524⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,Z953,(R u34 Z1814 34),Z2693⟩,⟨⟨(R u1 Z420 1),Z3972,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1129,Z2026,Z2947⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,(R u18 Z1302 18),Z2224,Z3317⟩,⟨(R Z746 u47 47),Z1532,Z2365,Z3596⟩⟩⟩,⟨⟨⟨⟨Z88,Z3652,Z88,Z88⟩,Z787,(R u95 (R Z1600 u91 91) 95),(R Z2461 u64 64)⟩,⟨⟨Z315,Z3879,Z315,Z315⟩,(R u82 Z1009 82),Z1882,Z2753⟩,⟨⟨Z486,(R (R Z4048 u27 27) u91 91),Z486,Z486⟩,Z1186,Z2109,Z3007⟩,⟨Z638,Z1412,Z2265,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,Z812,(R u98 Z1736 98),(R u59 Z2603 59)⟩,⟨⟨Z344,Z3918,Z344,Z344⟩,Z1057,(R u34 Z1918 34),Z2793⟩,⟨⟨Z543,Z4074,Z543,Z543⟩,Z1217,(R u98 Z2148 98),(R u59 Z3080 59)⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),(R (R Z2302 u47 47) u61 61),Z3467⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3800,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z891 18),Z1791,Z2653⟩,⟨⟨Z400,Z3951,Z400,Z400⟩,(R u18 Z1094 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z590,Z4132,Z590,Z590⟩,Z1268,(R u59 Z2190 59),(R (R Z3198 u61 61) u64 64)⟩,⟨Z713,Z1506,Z2339,Z3540⟩⟩,⟨⟨⟨Z277,Z3849,Z277,Z277⟩,Z970,(R u98 Z1828 98),Z2700⟩,⟨⟨(R u1 Z426 1),Z3979,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1154 u31 31) u55 55),Z2030,(R (R Z2960 u123 123) u125 125)⟩,⟨Z616,Z1311,Z2236,Z3323⟩,⟨(R (R Z750 u31 31) u47 47),Z1536,Z2370,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3680,(R u1 Z99 1),(R u1 Z99 1)⟩,Z791,(R (R Z1629 u31 31) u64 64),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨⟨Z323,Z3897,Z323,Z323⟩,Z1023,Z1892,Z2761⟩,⟨⟨Z498,Z4055,Z498,Z498⟩,Z1190,(R Z2115 u97 97),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z647,Z1433,Z2269,Z3434⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z816,Z1751,(R u59 Z2614 59)⟩,⟨⟨Z350,Z3925,Z350,Z350⟩,Z1069,(R u98 Z1937 98),(R Z2802 u114 114)⟩,⟨⟨Z556,Z4105,Z556,Z556⟩,Z1224,(R u98 Z2157 98),(R Z3097 u64 64)⟩,⟨Z679,(R u95 Z1476 95),(R (R Z2323 u111 111) u125 125),Z3493⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3808,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z907 82),(R Z1796 u97 97),Z2678⟩,⟨⟨(R Z404 u104 104),Z3959,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1109 82),Z2014,Z2912⟩,⟨⟨Z597,Z4139,Z597,Z597⟩,(R (R Z1283 u81 81) u91 91),Z2205,Z3220⟩,⟨Z718,Z1512,Z2356,Z3560⟩⟩,⟨⟨⟨Z289,Z3855,Z289,Z289⟩,(R u18 Z974 18),(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4022,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1158,Z2070,Z2966⟩,⟨Z620,(R u82 Z1323 82),Z2247,Z3328⟩,⟨(R u95 Z762 95),Z1541,Z2376,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,Z780,Z1548,Z2381⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,(R u18 Z985 18),Z1867,Z2736⟩,⟨⟨(R u65 Z450 65),(R (R Z4039 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1167,Z2093,Z2994⟩,⟨Z628,(R u82 Z1332 82),Z2255,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R u65 Z115 65),(R u65 Z115 65)⟩,Z796,(R u95 Z1637 95),Z2525⟩,⟨⟨Z332,Z3906,Z332,Z332⟩,Z1039,(R Z1900 u97 97),(R Z2778 u50 50)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,Z1199,(R u34 Z2125 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨Z653,Z1440,Z2275,Z3456⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3763,(R Z190 u66 66),(R Z190 u66 66)⟩,Z821,Z1777,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z377,Z3936,Z377,Z377⟩,(R u18 Z1077 18),(R Z1955 u104 104),Z2875⟩,⟨⟨(R Z564 u91 91),Z4113,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1229,Z2166,(R (R Z3118 u123 123) u128 128)⟩,⟨Z701,(R u95 Z1487 95),Z2329,Z3505⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,Z936,(R u34 Z1810 34),Z2690⟩,⟨⟨(R u1 Z414 1),Z3969,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1120 82),Z2020,(R u59 Z2927 59)⟩,⟨⟨Z607,Z4160,Z607,Z607⟩,(R u18 Z1296 18),(R (R Z2221 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z723,Z1525,Z2362,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,Z784,(R u127 (R u95 Z1594 95) 127),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,(R u82 Z1000 82),(R Z1877 u33 33),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z462,(R (R Z4045 u27 27) u91 91),Z462,Z462⟩,Z1182,Z2102,Z3001⟩,⟨Z633,Z1406,Z2259,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,Z807,(R Z1658 u128 128),Z2594⟩,⟨⟨Z336,Z3914,Z336,Z336⟩,(R Z1048 u17 17),(R u34 Z1906 34),Z2787⟩,⟨⟨(R Z536 u27 27),Z4069,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1212,(R u34 Z2134 34),(R u59 Z3074 59)⟩,⟨Z660,Z1455,(R (R Z2297 u47 47) u61 61),Z3463⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3792,(R u1 Z199 1),(R u1 Z199 1)⟩,Z826,Z1781,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z385,Z3945,Z385,Z385⟩,(R u18 Z1087 18),(R (R Z1983 u47 47) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z575,Z4128,Z575,Z575⟩,Z1242,(R u59 Z2180 59),(R (R Z3122 u123 123) u128 128)⟩,⟨Z705,Z1502,Z2333,Z3525⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3831,(R Z270 u2 2),(R Z270 u2 2)⟩,Z962,(R u34 Z1815 34),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z421 1),Z3975,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1132,Z2027,Z2948⟩,⟨⟨Z612,Z4167,Z612,Z612⟩,(R u18 Z1303 18),Z2228,Z3318⟩,⟨(R (R Z747 u31 31) u47 47),Z1533,Z2367,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,Z788,Z1606,Z2474⟩,⟨⟨Z317,Z3881,Z317,Z317⟩,(R u82 Z1010 82),Z1886,Z2755⟩,⟨⟨Z491,(R (R Z4049 u27 27) u91 91),Z491,Z491⟩,Z1187,(R Z2111 u97 97),(R Z3015 u114 114)⟩,⟨Z639,Z1413,Z2266,Z3405⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R u65 Z129 65),(R u65 Z129 65)⟩,Z813,(R u98 Z1739 98),(R u59 Z2608 59)⟩,⟨⟨Z345,Z3919,Z345,Z345⟩,Z1058,(R u34 Z1922 34),Z2794⟩,⟨⟨Z545,Z4075,Z545,Z545⟩,Z1218,(R u98 Z2151 98),(R u59 Z3081 59)⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),Z2307,Z3488⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3801,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z894 18),Z1792,Z2654⟩,⟨⟨(R Z401 u104 104),Z3952,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1095 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z593,Z4135,Z593,Z593⟩,Z1271,(R Z2192 u47 47),(R (R Z3199 u61 61) u64 64)⟩,⟨Z714,Z1507,Z2341,Z3542⟩⟩,⟨⟨⟨Z282,Z3850,Z282,Z282⟩,(R u18 Z971 18),(R u98 Z1829 98),Z2706⟩,⟨⟨Z429,Z3980,Z429,Z429⟩,(R (R Z1155 u31 31) u55 55),Z2031,(R (R Z2961 u123 123) u125 125)⟩,⟨Z617,(R u82 Z1316 82),Z2240,Z3324⟩,⟨Z755,Z1538,Z2371,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,Z792,(R (R Z1630 u31 31) u64 64),(R (R (R Z2486 u104 104) u111 111) u128 128)⟩,⟨⟨Z328,Z3900,Z328,Z328⟩,Z1025,Z1893,Z2762⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,Z1191,(R Z2116 u97 97),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z648,Z1436,Z2270,Z3439⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3758,(R Z165 u2 2),(R Z165 u2 2)⟩,Z817,Z1752,(R Z2617 u55 55)⟩,⟨⟨Z351,Z3928,Z351,Z351⟩,(R Z1070 u81 81),(R u98 Z1938 98),(R Z2804 u114 114)⟩,⟨⟨(R Z559 u91 91),Z4108,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1225,(R u98 Z2158 98),Z3111⟩,⟨Z680,Z1478,(R Z2324 u111 111),Z3495⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3809,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z910 82),Z1799,Z2679⟩,⟨⟨(R Z405 u104 104),Z3960,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1113 82),Z2016,(R u59 Z2915 59)⟩,⟨⟨Z598,Z4140,Z598,Z598⟩,(R (R Z1287 u81 81) u91 91),Z2211,Z3221⟩,⟨Z719,Z1513,Z2357,Z3561⟩⟩,⟨⟨⟨Z293,Z3857,Z293,Z293⟩,(R u18 Z981 18),(R Z1850 u104 104),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4030,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1160 95),Z2076,Z2972⟩,⟨Z621,(R u82 Z1325 82),Z2250,Z3335⟩,⟨(R Z772 u111 111),Z1542,Z2377,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,Z781,(R u127 (R u95 Z1583 95) 127),Z2435⟩,⟨⟨Z305,Z3868,Z305,Z305⟩,(R u82 Z997 82),Z1872,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),(R (R Z4040 u27 27) u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1169 95),Z2094,Z2995⟩,⟨Z630,(R u82 Z1334 82),Z2256,Z3373⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,Z797,(R u95 Z1638 95),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z333,Z3908,Z333,Z333⟩,Z1043,(R Z1901 u97 97),Z2781⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,Z1200,(R u34 Z2128 34),(R u59 (R Z3042 u27 27) 59)⟩,⟨Z654,(R Z1441 u91 91),Z2276,Z3458⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3764,(R Z191 u66 66),(R Z191 u66 66)⟩,Z822,Z1778,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z378,Z3939,Z378,Z378⟩,(R u18 Z1081 18),Z1958,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1230,Z2170,(R (R Z3119 u123 123) u128 128)⟩,⟨Z702,(R Z1498 u125 125),Z2330,Z3506⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z941 u17 17) u27 27),(R u34 Z1811 34),Z2691⟩,⟨⟨(R u1 Z415 1),Z3970,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1121 82),Z2021,(R u59 Z2928 59)⟩,⟨⟨Z608,Z4161,Z608,Z608⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z724,Z1529,Z2363,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,Z785,(R u127 (R u95 Z1595 95) 127),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z310,Z3877,Z310,Z310⟩,(R u82 Z1007 82),Z1880,(R Z2751 u125 125)⟩,⟨⟨Z471,(R (R Z4046 u27 27) u91 91),Z471,Z471⟩,Z1184,Z2103,Z3003⟩,⟨Z634,Z1407,Z2261,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z2596 59)⟩,⟨⟨Z341,Z3916,Z341,Z341⟩,Z1052,(R u34 Z1910 34),Z2788⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,Z1214,(R u34 Z2137 34),(R u59 Z3075 59)⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3464⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,Z828,Z1789,Z2647⟩,⟨⟨Z387,Z3946,Z387,Z387⟩,(R u18 Z1088 18),(R (R Z1984 u47 47) u55 55),Z2898⟩,⟨⟨Z579,Z4129,Z579,Z579⟩,Z1254,(R u59 Z2184 59),Z3177⟩,⟨Z706,Z1503,Z2336,Z3536⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3832,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z964 u81 81) u91 91),Z1824,(R Z2697 u114 114)⟩,⟨⟨(R u1 Z423 1),Z3976,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1151 u31 31) u55 55),Z2028,Z2958⟩,⟨Z613,(R u18 Z1305 18),Z2229,Z3319⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,Z2368,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,Z789,Z1620,(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,⟨⟨Z318,Z3895,Z318,Z318⟩,(R u82 Z1011 82),Z1887,Z2756⟩,⟨⟨Z492,Z4050,Z492,Z492⟩,Z1188,(R Z2112 u97 97),(R Z3016 u114 114)⟩,⟨Z645,(R Z1418 u27 27),Z2267,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,Z814,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u59 Z2609 59)⟩,⟨⟨Z346,(R (R Z3923 u27 27) u91 91),Z346,Z346⟩,Z1064,(R u34 Z1923 34),Z2795⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,Z1222,(R u98 Z2152 98),Z3085⟩,⟨Z670,(R u95 Z1474 95),Z2309,Z3489⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3803,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z2665⟩,⟨⟨(R Z402 u104 104),Z3956,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z594,Z4136,Z594,Z594⟩,Z1280,Z2198,(R (R Z3200 u61 61) u64 64)⟩,⟨Z715,Z1509,Z2343,Z3543⟩⟩,⟨⟨⟨Z287,Z3852,Z287,Z287⟩,(R u18 Z972 18),(R u98 Z1839 98),Z2710⟩,⟨⟨(R u65 Z437 65),(R (R Z4017 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1156,Z2033,(R (R Z2964 u123 123) u125 125)⟩,⟨Z618,(R u82 Z1319 82),Z2241,Z3325⟩,⟨(R u95 Z756 95),Z1539,Z2374,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3686,(R u1 Z101 1),(R u1 Z101 1)⟩,Z793,(R (R Z1631 u31 31) u64 64),(R (R Z2487 u104 104) u128 128)⟩,⟨⟨Z329,(R (R Z3901 u27 27) u91 91),Z329,Z329⟩,Z1027,Z1894,Z2767⟩,⟨⟨(R Z509 u66 66),Z4059,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1192,Z2117,(R u63 (R u59 Z3024 59) 63)⟩,⟨Z650,Z1437,Z2271,Z3445⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,Z818,Z1763,Z2623⟩,⟨⟨Z352,Z3930,Z352,Z352⟩,(R Z1072 u81 81),(R u98 Z1948 98),(R Z2805 u114 114)⟩,⟨⟨(R Z561 u91 91),Z4109,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1226,(R u98 Z2160 98),Z3112⟩,⟨Z692,Z1479,(R (R Z2325 u111 111) u125 125),Z3496⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2680⟩,⟨⟨Z406,(R (R Z3964 u27 27) u91 91),Z406,Z406⟩,(R u82 Z1114 82),Z2017,(R u59 Z2916 59)⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3223⟩,⟨Z720,Z1514,Z2358,Z3568⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3860,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z982 18),Z1852,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z446 65),(R (R Z4034 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1161,Z2083,Z2978⟩,⟨Z622,(R u82 Z1328 82),Z2252,Z3337⟩,⟨Z777,Z1545,Z2378,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3641,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z782,(R u127 (R u95 Z1588 95) 127),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z307,Z3873,Z307,Z307⟩,(R u82 Z998 82),(R Z1874 u33 33),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z455,(R (R Z4041 u27 27) u91 91),Z455,Z455⟩,(R u95 Z1172 95),Z2096,Z2997⟩,⟨Z631,Z1337,Z2257,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R u65 Z117 65),(R u65 Z117 65)⟩,Z804,(R u95 Z1640 95),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,(R Z1044 u17 17),(R Z1903 u97 97),Z2782⟩,⟨⟨Z525,Z4067,Z525,Z525⟩,Z1202,(R u34 Z2131 34),Z3071⟩,⟨Z657,(R Z1442 u91 91),Z2281,Z3460⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,Z823,Z1779,(R Z2644 u123 123)⟩,⟨⟨Z380,Z3940,Z380,Z380⟩,(R u18 Z1082 18),(R (R Z1979 u47 47) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z568,Z4124,Z568,Z568⟩,Z1231,(R u59 Z2173 59),(R (R Z3120 u123 123) u128 128)⟩,⟨Z703,Z1500,Z2331,Z3521⟩⟩,⟨⟨⟨Z244,Z3829,Z244,Z244⟩,Z950,(R u34 Z1813 34),Z2692⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1126,Z2025,Z2946⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,(R u18 Z1299 18),Z2223,(R Z3228 u125 125)⟩,⟨Z735,Z1530,Z2364,Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3651,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z786,(R u127 (R u95 Z1599 95) 127),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z314,Z3878,Z314,Z314⟩,(R u82 Z1008 82),Z1881,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z472,(R (R Z4047 u27 27) u91 91),Z472,Z472⟩,Z1185,Z2106,Z3004⟩,⟨Z637,Z1411,Z2262,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,Z810,(R u98 Z1735 98),(R u59 Z2602 59)⟩,⟨⟨Z342,Z3917,Z342,Z342⟩,Z1053,(R u34 Z1917 34),Z2789⟩,⟨⟨Z542,Z4073,Z542,Z542⟩,Z1215,(R u98 Z2145 98),(R u59 Z3079 59)⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),(R (R Z2300 u47 47) u61 61),Z3465⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3799,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z890 18),Z1790,Z2652⟩,⟨⟨Z391,Z3949,Z391,Z391⟩,(R u18 Z1089 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z588,Z4131,Z588,Z588⟩,(R (R Z1259 u17 17) u27 27),(R u59 Z2186 59),Z3194⟩,⟨Z712,Z1504,Z2338,Z3538⟩⟩,⟨⟨⟨Z275,Z3848,Z275,Z275⟩,(R (R Z967 u81 81) u91 91),(R u98 Z1827 98),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z424 1),Z3977,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1153 u31 31) u55 55),Z2029,(R (R Z2959 u123 123) u125 125)⟩,⟨Z614,(R u18 Z1306 18),Z2230,Z3321⟩,⟨(R (R Z749 u31 31) u47 47),Z1535,Z2369,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,Z790,(R (R Z1628 u31 31) u64 64),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z320,Z3896,Z320,Z320⟩,(R u82 Z1012 82),Z1888,Z2757⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1189,(R Z2114 u97 97),(R Z3017 u114 114)⟩,⟨Z646,Z1432,Z2268,Z3432⟩⟩,⟨⟨⟨Z139,Z3741,Z139,Z139⟩,Z815,Z1746,Z2610⟩,⟨⟨Z347,Z3924,Z347,Z347⟩,Z1065,(R u98 Z1936 98),Z2799⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,Z1223,(R u98 Z2154 98),Z3091⟩,⟨Z671,(R u95 Z1475 95),Z2311,Z3491⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3806,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z906 82),(R Z1795 u97 97),(R Z2671 u50 50)⟩,⟨⟨(R Z403 u104 104),Z3957,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1107 82),Z2013,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z595,Z4137,Z595,Z595⟩,(R (R Z1282 u81 81) u91 91),Z2200,(R (R Z3201 u61 61) u64 64)⟩,⟨Z717,Z1510,Z2345,Z3553⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,(R u18 Z973 18),(R u98 Z1840 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4019,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1157 95),Z2064,Z2965⟩,⟨Z619,(R u82 Z1322 82),Z2242,Z3327⟩,⟨(R u95 Z758 95),Z1540,Z2375,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3688,(R u1 Z102 1),(R u1 Z102 1)⟩,Z794,(R u95 Z1634 95),Z2488⟩,⟨⟨Z330,Z3902,Z330,Z330⟩,Z1032,Z1898,Z2768⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1196,(R u34 Z2119 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨Z651,Z1438,Z2272,Z3451⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,Z819,Z1764,Z2624⟩,⟨⟨Z356,Z3931,Z356,Z356⟩,(R Z1074 u81 81),(R u98 Z1949 98),Z2859⟩,⟨⟨(R Z562 u91 91),Z4110,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1227,(R u98 Z2161 98),Z3113⟩,⟨Z694,(R u95 Z1484 95),(R (R Z2326 u111 111) u125 125),Z3498⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,(R u34 Z1801 34),Z2681⟩,⟨⟨(R u1 Z408 1),Z3965,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1115 82),Z2018,Z2922⟩,⟨⟨Z601,Z4154,Z601,Z601⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z721,Z1515,Z2359,Z3582⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3861,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z983 18),Z1854,Z2732⟩,⟨⟨(R u65 Z447 65),(R (R Z4035 u27 27) u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1163 95),(R Z2088 u33 33),(R Z2989 u50 50)⟩,⟨Z624,(R u82 Z1329 82),Z2253,Z3339⟩,⟨Z778,Z1546,Z2379,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
