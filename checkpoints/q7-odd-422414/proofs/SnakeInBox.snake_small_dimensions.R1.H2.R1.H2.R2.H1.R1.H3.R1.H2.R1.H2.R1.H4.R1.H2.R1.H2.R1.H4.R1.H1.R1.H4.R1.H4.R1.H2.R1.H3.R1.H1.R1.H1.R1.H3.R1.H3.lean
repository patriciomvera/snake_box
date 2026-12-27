import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131951596797976) (lf 155659) (lf 155659)) (lf 18144022470673) (lf 1441187618644951072) (lf 108807456308923179341512744)) (node (node (lf 15944059559947) (lf 1015843) (lf 15944059559947) (lf 15944059559947)) (lf 12416524455) (lf 927853687049044106) (lf 68727597867093)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 8855446076609772716176) (lf 3162407)) (node (lf 119307280507029) (lf 1515577) (lf 51133398212635) (lf 3309933))) (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 53328528744465) (lf 630857) (lf 1859787)) (node (node (lf 17043571204103) (lf 11677958190) (lf 17043571204103) (lf 17043571204103)) (lf 11745452171) (lf 15906513101) (lf 136905574121688)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320616) (lf 7852433429) (lf 3359035)) (node (lf 50029859676187) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 10604027934) (lf 40134926082057) (lf 40134926082057)) (lf 1417379) (lf 15503794375) (lf 843823)) (node (node (lf 113810124972175) (lf 548922) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 114363102478478) (lf 3350935)) (node (node (lf 30238247673875) (lf 15033401440) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 14497235142) (lf 3293509)) (node (lf 1286173) (lf 9150449853405433594024) (lf 15101296856) (lf 86871082516496))) (node (node (node (lf 2885804043) (lf 1597603) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 15638012103) (lf 1085497268139327664)) (node (node (lf 26939175854093) (lf 123158187999296) (lf 26939175854093) (lf 26939175854093)) (lf 96768768688294) (lf 123709085573321) (lf 3522841)) (node (node (lf 10671546515) (lf 136355548954736) (lf 10671546515) (lf 10671546515)) (lf 16443220149) (lf 16711885013) (lf 3408225)) (node (lf 990895282651824268) (lf 68723570860077) (lf 7047274595) (lf 9664692240)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (lf 35736342749209) (lf 12953551032) (lf 136904835915945)) (node (node (lf 95117487743115) (lf 105564793733166) (lf 95117487743115) (lf 95117487743115)) (lf 11879653513) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 1812127763) (lf 1597554) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 14295916691) (lf 3326251)) (node (lf 101715094446217) (lf 35737953558569) (lf 1558295504352788506) (lf 3244399))) (node (node (node (lf 11208302727) (lf 10469998620) (lf 11208302727) (lf 11208302727)) (lf 352291) (lf 1745091) (lf 129757540335786)) (node (node (lf 43433863553039) (lf 13087719478) (lf 43433863553039) (lf 43433863553039)) (lf 3020251149) (lf 8707854109071898132620) (lf 1711436585663037532)) (node (node (lf 29139004497941) (lf 1876058) (lf 29139004497941) (lf 29139004497941)) (lf 32439284441139) (lf 14295916693) (lf 3522875)) (node (lf 32437673615379) (lf 136902151184567) (lf 123160135106716) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 10604134430) (lf 92919001325703) (lf 92919001325703)) (lf 1876137) (lf 127007486173319) (lf 7584194665)) (node (node (lf 113811198697611) (lf 15033172026) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 53331750412365) (lf 3383707)) (node (node (lf 30238650327047) (lf 16108003440) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 14497136790) (lf 3359055)) (node (lf 86322065875085) (lf 9150449853405299277976) (lf 1859683) (lf 9664151568))) (node (node (node (lf 5033517067) (lf 1335386) (lf 5033517067) (lf 5033517067)) (lf 127005875298439) (lf 14027399305) (lf 64329148424243)) (node (node (lf 97316511015053) (lf 131954281152576) (lf 97316511015053) (lf 97316511015053)) (lf 96218677297294) (lf 123709085573265) (lf 3522845)) (node (node (lf 12282224791) (lf 16644014200) (lf 12282224791) (lf 12282224791)) (lf 1396146674501828646) (lf 15101272217) (lf 3539297)) (node (lf 1288047087694594070) (lf 68723839311901) (lf 13208337187768711561254) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 10469457948) (lf 1597579) (lf 1597579)) (lf 53330676293663) (lf 1597507) (lf 8855486620552901755048)) (node (node (lf 95118293082253) (lf 11677679662) (lf 95118293082253) (lf 95118293082253)) (lf 15637749897) (lf 5436448781) (lf 134705476960436)) (node (node (lf 5570256915) (lf 1597564) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 6241820755) (lf 3309875)) (node (lf 828746454143238280) (lf 66524279136281) (lf 68725987057755) (lf 3391859))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 1400995) (lf 1745101) (lf 16175177901)) (node (node (lf 81605370723237347941498886) (lf 12214640694) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 5302214671) (lf 3162371)) (node (node (lf 99516071190675) (lf 16643981402) (lf 99516071190675) (lf 99516071190675)) (lf 63225610002451) (lf 16443482325) (lf 3440961)) (node (lf 50031738740763) (lf 106115288703129) (lf 53332287299617) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 11678277678) (lf 900812294115631238) (lf 900812294115631238)) (lf 1026919682631073954) (lf 4899528713) (lf 7584161841)) (node (node (lf 113811198828687) (lf 16107044922) (lf 113811198828687) (lf 113811198828687)) (lf 3288719375) (lf 62127843434513) (lf 3178773)) (node (node (lf 10268893331) (lf 16644874360) (lf 10268893331) (lf 10268893331)) (lf 12416622771) (lf 53332287332377) (lf 3359067)) (node (lf 103914386137229) (lf 1414162721943142426) (lf 860261) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 8560262142083443769480) (lf 1666395641519685682)) (node (node (lf 97316510998665) (lf 13825065027) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622097) (lf 132505178579089) (lf 3490079)) (node (lf 48932092846103) (lf 101717107957911) (lf 136904298930389) (lf 3342691)) (node (lf 87421577519247) (lf 105565801316508) (lf 127008828350631) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 35736342732817) (lf 1630403) (lf 15906660555)) (node (node (lf 918828892453707914) (lf 126455514972206) (lf 918828892453707914) (lf 918828892453707914)) (lf 10994466657705893576714) (lf 14832738507) (lf 1693419988130267192)) (node (node (lf 14161191059) (lf 15369617486) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 7852466261) (lf 3408183)) (node (lf 972878684850667656) (lf 66524816023593) (lf 68725718605853) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434217) (lf 1630279) (lf 925799)) (node (node (lf 87420906365063) (lf 12214747190) (lf 87420906365063) (lf 87420906365063)) (lf 11611234445) (lf 114912858267791) (lf 3227907)) (node (node (lf 954862087250813074) (lf 126458870415456) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617462112403) (lf 14564352199) (lf 3178821)) (node (lf 86871888846994) (lf 136902151184553) (lf 1585320401054597152) (lf 3539325))) (node (node (node (lf 1812045835) (lf 1335354) (lf 1812045835) (lf 1812045835)) (lf 88859811084653856798556166) (lf 7047159881) (lf 132507057660081)) (node (node (lf 7600842271574581174410) (lf 12885450816) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524510375) (lf 101553901283135817486237712) (lf 3211543)) (node (node (lf 100615582834823) (lf 15435972710) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 66526963769369) (lf 3539291)) (node (lf 990878240020267148) (lf 35738222026781) (lf 1908965) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 933923) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 12175202411205714526218) (lf 66528306159701)) (node (node (lf 936828446616682632) (lf 15033172035) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416572945) (lf 132506252353681) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 123709622395033) (lf 3309929)) (node (lf 10671571086) (lf 35738222010417) (lf 127008761233574) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201481240) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749213) (lf 106115557171377) (lf 136905372803303)) (node (node (lf 24740957921293) (lf 1335420) (lf 24740957921293) (lf 24740957921293)) (lf 11342766217) (lf 1679437) (lf 68727597867061)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 1728595) (lf 3309863)) (node (lf 101715094462601) (lf 35737953558581) (lf 1558296054712647754) (lf 3342701))) (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 53330676293657) (lf 11953940565911115726914) (lf 1859755)) (node (node (lf 43431850270727) (lf 12214288438) (lf 43431850270727) (lf 43431850270727)) (lf 783720904639398026) (lf 14027432077) (lf 136905574121656)) (node (node (lf 14161240211) (lf 13825441870) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 14564368595) (lf 3391803)) (node (lf 32437539397651) (lf 136901614297269) (lf 123709890928797) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 15369224222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482915) (lf 13490512007) (lf 647215)) (node (node (lf 113811198713999) (lf 1597498) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 114363102445710) (lf 3449251)) (node (node (lf 30238650343447) (lf 15435874405) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 118761350283414) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 9150449853405433594008) (lf 15101296848) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 13825064995) (lf 5033287691) (lf 5033287691)) (lf 100617059360903) (lf 13490512009) (lf 132506990543024)) (node (node (lf 82209907429036952849072140) (lf 12885729344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 132505178595529) (lf 3375389)) (node (node (lf 12282159251) (lf 16107143280) (lf 12282159251) (lf 12282159251)) (lf 9002857885867424759956) (lf 14564368537) (lf 3440993)) (node (lf 1302559) (lf 68723570860061) (lf 57731273482279) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 53328528793625) (lf 12953551024) (lf 136905372803273)) (node (node (lf 112709673787531) (lf 11677491246) (lf 112709673787531) (lf 112709673787531)) (lf 15637815465) (lf 5167996941) (lf 136905641074869)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 116562394103954) (lf 3211569)) (node (lf 119307280490633) (lf 35737953558553) (lf 1810525) (lf 3285391))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 417827) (lf 1679561) (lf 1941613)) (node (node (lf 43432789794827) (lf 113261912113206) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 1695823) (lf 1711436585663037500)) (node (node (lf 10182981059645284720658) (lf 15435874394) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225610018867) (lf 14832836821) (lf 3350935)) (node (lf 50029859659795) (lf 101717107875993) (lf 123160135041180) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 136350046027806) (lf 110511187370119) (lf 110511187370119)) (lf 1482925) (lf 15503777927) (lf 7584194641)) (node (node (lf 96217938911367) (lf 827450) (lf 96217938911367) (lf 96217938911367)) (lf 3288719403) (lf 53331750412361) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 933989) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825639445) (lf 14094483606) (lf 3490127)) (node (lf 103914386186389) (lf 1414163272303001642) (lf 13060754226330580041762) (lf 105562780467216))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (lf 6715398561535624495238) (lf 15638143177) (lf 63228563054643)) (node (node (lf 97316511015049) (lf 12885835840) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 132505178595473) (lf 3359007)) (node (lf 12282159239) (lf 1396146674501828630) (lf 16711885001) (lf 3162467)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 128108608643271) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (lf 18143888220177) (lf 614467) (lf 9150634525732254580904)) (node (node (lf 112710479126669) (lf 123156980039726) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 7315628109) (lf 2039929)) (node (node (lf 10134659219) (lf 13825163342) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 7852433491) (lf 3326259)) (node (lf 972861642219094152) (lf 35737953542169) (lf 53332555816989) (lf 3424627))) (node (node (node (lf 11208417415) (lf 10603675678) (lf 11208417415) (lf 11208417415)) (lf 1466531) (lf 1876173) (lf 15906480301)) (node (node (lf 87420906365067) (lf 15369420854) (lf 87420906365067) (lf 87420906365067)) (lf 7315234829) (lf 12322785372643846045710) (lf 3187075)) (node (node (lf 99516339626131) (lf 1015898) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 14832803989) (lf 3506497)) (node (lf 50031738707979) (lf 136902151184565) (lf 1585320401323098192) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 12214255651) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 5973352521) (lf 7583965233)) (node (node (lf 6420178585566483398790) (lf 933946) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3154468903) (lf 53331750395921) (lf 3227925)) (node (node (lf 87421443301511) (lf 1015909) (lf 87421443301511) (lf 87421443301511)) (lf 12685058227) (lf 66526426865689) (lf 3391835)) (node (lf 121506572181645) (lf 1548349) (lf 893029) (lf 9664413712))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 1663051) (lf 1666395090623021106)) (node (node (lf 114910844559501) (lf 13826023502) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446959) (lf 132506252353737) (lf 3522847)) (node (lf 84628054144109948558278664) (lf 101717107859607) (lf 123709622493337) (lf 3359079)) (node (lf 87421510402190) (lf 105565801250972) (lf 127558852821190) (lf 13087473688)))) (node (node (node (node (lf 1006706695) (lf 10469720092) (lf 1006706695) (lf 1006706695)) (lf 53328528777233) (lf 1663171) (lf 15906660523)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 96218878664843) (lf 15906480331) (lf 1693419988130136120)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 5973385237) (lf 3424567)) (node (lf 972878684850651272) (lf 66524816023577) (lf 68725987057749) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 113260301500446) (lf 13745036271623) (lf 13745036271623)) (lf 434221) (lf 13893181639) (lf 925775)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 113813078204559) (lf 3260675)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 819754100241744018) (lf 14564352151) (lf 3195205)) (node (lf 86871888846986) (lf 136902151184537) (lf 123709890961617) (lf 3383707))) (node (node (node (lf 2885787659) (lf 12885426211) (lf 2885787659) (lf 2885787659)) (lf 100617059377319) (lf 7047028745) (lf 132506789224625)) (node (node (lf 7600842271574581174406) (lf 13087801408) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97318524510351) (lf 123709085573325) (lf 3375385)) (node (node (lf 10268893319) (lf 136354877866086) (lf 10268893319) (lf 10268893319)) (lf 12416622741) (lf 66526426767385) (lf 3244381)) (node (lf 990895282651873428) (lf 68723839311931) (lf 1941733) (lf 131951059927056))) (node (node (node (lf 13624369291) (lf 1335410) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 13893214411) (lf 66528306159669)) (node (node (lf 936845489248256140) (lf 15033983072) (lf 936845489248256140) (lf 936845489248256140)) (lf 62126769446929) (lf 8855446076609906966728) (lf 3260709)) (node (lf 84628054252200188107194376) (lf 101167352135830) (lf 136904298930329) (lf 3342697)) (node (lf 10671538318) (lf 1441187618913452080) (lf 1908841) (lf 10201374744))))) (node (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 53328528793629) (lf 106115490054320) (lf 132506789404873)) (node (node (lf 42333143965709) (lf 100067235512366) (lf 42333143965709) (lf 42333143965709)) (lf 15637749927) (lf 5436448843) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 63228026200147) (lf 3244331)) (node (lf 119307280507017) (lf 31339772813337) (lf 1558296054712647706) (lf 3162479))) (node (node (node (lf 9597689991) (lf 10469916700) (lf 9597689991) (lf 9597689991)) (lf 53330676293649) (lf 1646787) (lf 15235375275)) (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 3288703019) (lf 15906611405) (lf 136905573990584)) (node (node (lf 14161436819) (lf 15033172058) (lf 14161436819) (lf 14161436819)) (lf 8855301943827363070096) (lf 14832804051) (lf 3440955)) (node (lf 32437539397643) (lf 106115288719529) (lf 123709890863261) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 126454441230366) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 15503843527) (lf 1648379043114500142)) (node (node (lf 96217938911371) (lf 13825065018) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 113813011087502) (lf 3514795)) (node (node (lf 30238247673863) (lf 15436914790) (lf 30238247673863) (lf 30238247673863)) (lf 4094074931) (lf 14497235094) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 9150418326558640242840) (lf 15101264080) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 13825761358) (lf 2885902347) (lf 2885902347)) (lf 127005875364007) (lf 14564335817) (lf 132506722107568)) (node (node (lf 82209907429036952849072136) (lf 15369502784) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768688270) (lf 114912858284177) (lf 3391773)) (node (node (lf 100615985488007) (lf 16643981426) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 15101272265) (lf 3490145)) (node (lf 18144022454287) (lf 68723839311925) (lf 7047274535) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (lf 35736342749201) (lf 12953518256) (lf 136905372803241)) (node (node (lf 95118293049483) (lf 13087653934) (lf 95118293049483) (lf 95118293049483)) (lf 12416524425) (lf 6241787981) (lf 136355885383892)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 1744981) (lf 3162419)) (node (lf 119309428007061) (lf 66524816023607) (lf 53332555817045) (lf 3342703))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 811043) (lf 1745097) (lf 13429734148748914294828)) (node (node (lf 43432789794823) (lf 12214550582) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 5436465227) (lf 1711436585662906428)) (node (node (lf 10182981059645553156114) (lf 16107044954) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878454323) (lf 16443449557) (lf 3375425)) (node (lf 32437673615371) (lf 136901614297257) (lf 121510263619740) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 10604216350) (lf 92919001391241) (lf 92919001391241)) (lf 1876141) (lf 8486430125394151096454) (lf 7584194609)) (node (node (lf 113810124955783) (lf 1876026) (lf 113810124955783) (lf 113810124955783)) (lf 26941189316623) (lf 62128917192783) (lf 3244303)) (node (node (lf 87421443301523) (lf 1876082) (lf 87421443301523) (lf 87421443301523)) (lf 7852204085) (lf 1777753) (lf 3244369)) (node (lf 121506572230805) (lf 1414163272303001626) (lf 1035953273856082082) (lf 9664225296))) (node (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (lf 8486285992611741450374) (lf 14564270217) (lf 1666395641519816786)) (node (node (lf 114908697059465) (lf 136352327729216) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622125) (lf 132506252353741) (lf 3408159)) (node (lf 6715326495144419672198) (lf 1396146674501730326) (lf 14564270233) (lf 3195235)) (node (lf 1288047087694561294) (lf 106115557073053) (lf 128108608643239) (lf 10201022488)))) (node (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (lf 35736342732825) (lf 680003) (lf 9150666052578913616040)) (node (node (lf 112711552966797) (lf 11677769774) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 7315496973) (lf 66528305946681)) (node (node (lf 10403094675) (lf 123159127523406) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 5704933397) (lf 3391797)) (node (lf 972878684850667668) (lf 66524816023605) (lf 68725718605909) (lf 3506547))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 1859747) (lf 1876181) (lf 132507057627309)) (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 114912858300615) (lf 3195139)) (node (node (lf 99516339658901) (lf 15033213024) (lf 99516339658901) (lf 99516339658901)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3522881)) (node (lf 87421711769747) (lf 136901614280857) (lf 1585320401323098144) (lf 3441021))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 7047094345) (lf 132507057856721)) (node (node (lf 7600770206283894702214) (lf 16643981370) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3154468879) (lf 53331750363153) (lf 3277077)) (node (node (lf 100615985504407) (lf 1876092) (lf 100615985504407) (lf 100615985504407)) (lf 12148170901) (lf 66526963769417) (lf 3440987)) (node (lf 121508719730837) (lf 35738222026805) (lf 958565) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 50033081294923) (lf 2007157)) (node (node (lf 114910844559497) (lf 737347) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688721) (lf 123709085524113) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 100617327796375) (lf 136903762026649) (lf 3178857)) (node (lf 87421510402190) (lf 103915929829532) (lf 127558852821158) (lf 113259898847256)))) (node (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 53330676293661) (lf 1728707) (lf 1941707)) (node (node (lf 17043571204107) (lf 11677876270) (lf 17043571204107) (lf 17043571204107)) (lf 11745468587) (lf 13758980237) (lf 1693419987324829752)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 7852499029) (lf 3506487)) (node (lf 1269787) (lf 66524279021593) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 10603937822) (lf 22541666230281) (lf 22541666230281)) (lf 10773348927599370633250) (lf 127007486189767) (lf 925743)) (node (node (lf 113809185431687) (lf 12214829110) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 114363102478534) (lf 3293443)) (node (node (lf 1237015) (lf 15033319520) (lf 1237015) (lf 1237015)) (lf 98968060313746) (lf 14564253847) (lf 3227973)) (node (lf 85772310036618) (lf 136901614182553) (lf 123709823844560) (lf 83572547584016))) (node (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (lf 127005338443943) (lf 14027399367) (lf 132506990739664)) (node (node (lf 7600842271574514024582) (lf 113262583201856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524477583) (lf 132505178595533) (lf 3424537)) (node (node (lf 12282175639) (lf 15436054630) (lf 12282175639) (lf 12282175639)) (lf 16443187381) (lf 12691900403601361141784) (lf 3318163)) (node (lf 990895282651873420) (lf 33539064504349) (lf 2007269) (lf 9664610320))) (node (node (node (lf 13624500363) (lf 16643981347) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 113813212455051) (lf 68727329415253)) (node (node (lf 936845489248256136) (lf 1876163) (lf 936845489248256136) (lf 936845489248256136)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 3309861)) (node (lf 84122774184073) (lf 101167352037526) (lf 136903761928345) (lf 3178861)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 66527500755017) (lf 15369175064))))) (node (node (node (node (node (lf 1204359) (lf 10201563160) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 106115490054320) (lf 132506789404841)) (node (node (lf 86321394720907) (lf 11677417518) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 6241755211) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 933955) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 63228026183699) (lf 3309867)) (node (lf 119309428007063) (lf 66524279136309) (lf 1558296054712582170) (lf 3211631))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 319523) (lf 1679555) (lf 1663147)) (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (lf 4094009387) (lf 14832738445) (lf 136904768684216)) (node (node (lf 1220629) (lf 827482) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 16443416787) (lf 3506491)) (node (lf 50031738724379) (lf 106115288719513) (lf 123160135106764) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 131951999451166) (lf 110510650499207) (lf 110510650499207)) (lf 1482921) (lf 13893165191) (lf 1974385)) (node (node (lf 113810124955787) (lf 737338) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 1712209) (lf 3547567)) (node (node (lf 30238650327059) (lf 16107044965) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 118761350283414) (lf 3342667)) (node (lf 85837127663781805736280076) (lf 9150449853405433495704) (lf 123709823844560) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 737315) (lf 5033385995) (lf 5033385995)) (lf 127005338427527) (lf 15638077641) (lf 1085497268139327664)) (node (node (lf 79724190736521) (lf 126456722931776) (lf 79724190736521) (lf 79724190736521)) (lf 96768768655502) (lf 132506252353743) (lf 3490077)) (node (node (lf 10671546503) (lf 1015922) (lf 10671546503) (lf 10671546503)) (lf 31339772796951) (lf 16711950553) (lf 3514795)) (node (lf 17044242358287) (lf 68723839311917) (lf 6913024039) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (lf 53328528793617) (lf 106115490054320) (lf 9150666052579048063144)) (node (node (lf 112710479093899) (lf 113261375242286) (lf 112710479093899) (lf 112710479093899)) (lf 15637881001) (lf 7315529805) (lf 136355885383860)) (node (node (lf 3422773267) (lf 1015875) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 5973385299) (lf 3277107)) (node (lf 119309428007049) (lf 66524279136297) (lf 53332555817037) (lf 3359091))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 1876169) (lf 16175177933)) (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 5436465167) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 933978) (lf 86321931657363) (lf 86321931657363)) (lf 63225878470707) (lf 14564368533) (lf 3408193)) (node (lf 50029859659787) (lf 136901614297241) (lf 1843297) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 11677319203) (lf 110511187435657) (lf 110511187435657)) (lf 1876149) (lf 1646665) (lf 7584161873)) (node (node (lf 113811198697607) (lf 15435874362) (lf 113811198697607) (lf 113811198697607)) (lf 3288719399) (lf 53331750412305) (lf 3522833)) (node (node (lf 100615582834835) (lf 16643981413) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 3211609)) (node (lf 103914386186381) (lf 1414163272302936090) (lf 827491) (lf 13087408144))) (node (node (node (lf 11476770955) (lf 1876131) (lf 11476770955) (lf 11476770955)) (lf 8486322021408760414342) (lf 15638012041) (lf 1666395641519816754)) (node (node (lf 114910844559503) (lf 12885917760) (lf 114910844559503) (lf 114910844559503)) (lf 35737416622121) (lf 123709085556881) (lf 3440927)) (node (lf 1253401) (lf 1396146124410372118) (lf 16711884953) (lf 3309923)) (node (lf 1288046537603203086) (lf 105565801316524) (lf 128108608413863) (lf 105563317338136)))) (node (node (node (node (lf 873787397950750854) (lf 13087506460) (lf 873787397950750854) (lf 873787397950750854)) (lf 53328528777241) (lf 811075) (lf 1941731)) (node (node (lf 918828891648401546) (lf 15369355310) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747504683) (lf 14027432139) (lf 1693419988130267224)) (node (node (lf 12013707411) (lf 13825253454) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 6241853525) (lf 3359031)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 68725718605901) (lf 3539315))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 368681) (lf 1026937276964864194) (lf 1080994217999302828)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 114912858300559) (lf 3219847)) (node (node (lf 117108525703317) (lf 15369764960) (lf 117108525703317) (lf 117108525703317)) (lf 92487031319405306755432466) (lf 9003002018649834406036) (lf 3547567)) (node (lf 87421711769739) (lf 106115288604825) (lf 1585320401323032608) (lf 3506557))) (node (node (node (lf 1006739467) (lf 475171) (lf 1006739467) (lf 1006739467)) (lf 56628540153895) (lf 5436416009) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 1015866) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3154436111) (lf 62128917192721) (lf 3326229)) (node (node (lf 10671562903) (lf 131956831289446) (lf 10671562903) (lf 10671562903)) (lf 16443154611) (lf 53332287234073) (lf 3490139)) (node (lf 846763051944411276) (lf 35738222026797) (lf 1876195) (lf 15369109520))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 50033081278475) (lf 68727597867123)) (node (node (lf 792713258540826760) (lf 1597530) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416605713) (lf 132505178546321) (lf 3195173)) (node (lf 84628054252196339615170568) (lf 828762948696850582) (lf 136904298930377) (lf 3211625)) (node (lf 10671571094) (lf 1581121) (lf 127558852591782) (lf 10201284632)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 35736342700049) (lf 1859779) (lf 1941675)) (node (node (lf 43431850270731) (lf 136351119769646) (lf 43431850270731) (lf 43431850270731)) (lf 11611234443) (lf 14832771277) (lf 136904835801273)) (node (node (lf 14161207443) (lf 13825359950) (lf 14161207443) (lf 14161207443)) (lf 7084346957107568115856) (lf 6241820693) (lf 3522871)) (node (lf 32437673631771) (lf 106115288719541) (lf 68725987057693) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 123155906297886) (lf 40133852274697) (lf 40133852274697)) (lf 1384611) (lf 113812943986823) (lf 843855)) (node (node (lf 96217938927759) (lf 12885426234) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 936862535504150670) (lf 3326211)) (node (node (lf 17044108140563) (lf 136354475212896) (lf 17044108140563) (lf 17044108140563)) (lf 100067571941522) (lf 14161600663) (lf 3260741)) (node (lf 86871821664394) (lf 7084382990303170461848) (lf 123709823844560) (lf 85771570872336))) (node (node (node (lf 1812062219) (lf 1335363) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 14564270279) (lf 132506990739632)) (node (node (lf 1187857) (lf 12885639232) (lf 1187857) (lf 1187857)) (lf 96218744414351) (lf 114912858316945) (lf 3490073)) (node (node (lf 100615985488019) (lf 16107061360) (lf 100615985488019) (lf 100615985488019)) (lf 12685058197) (lf 15101272277) (lf 3375457)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 1892455) (lf 136349106503696))) (node (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 13893197963) (lf 68727329415221)) (node (node (lf 936845489248239752) (lf 15435874371) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783085) (lf 8855378520966094717072) (lf 3326245)) (node (lf 101715094462613) (lf 100617260679318) (lf 9150593986187708924056) (lf 3244397)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 66527500754985) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd617a82fb1111 0xbd43e282f30f95 0x18e431d891a85eb 0x226406187d892d7) (w 0x10da4b6c6390c7a 0x18f444c496f88ca 0x190444d497192ae 0x1dca4b8c9710c72)) (q (w 0x1eec37547738f76 0x7a44bac72d12e7 0x25e62ac87fe92ef 0x20024bdc7bb0e59) (w 0x25f64b0893b0ab2 0x34a4bfc1b103d1 0x137c260498180ea 0x1cd24c2c0c31307))) (q (q (w 0x261e20087358d8e 0x25e64ad89791271 0x1bc420086c50e65 0x262e3d287a29313) (w 0x100434c898d8e62 0x26460d888c8931f 0x10da4c9c4650afd 0x1e943b149958ada)) (q (w 0x26662dc89978f46 0x6c4467499b8d36 0x25cc3af499d9256 0x1e7a4d0c1ed133f) (w 0x1e8c34d49a38f76 0x1eec39049a58d86 0x1f024d3c75f0e43 0x1bf24d4c84709ae)))) (q (q (q (w 0x26ae11e87410eba 0x263420049ad8846 0xa041bd49af8d36 0x268e4d187169363) (w 0x18524d9c38106f5 0xb426149b5850a 0x26e624b896e936f 0x139421b49bb8986)) (q (w 0x1b1c37949bd89be 0x24b42c988228de7 0x27060da81f8937f 0xdea4e1c3d91045) (w 0x56c2a449c5827a 0x27260d881ea938f 0x26ec26249cb8422 0x84410687d49377))) (q (q (w 0x273e22287d8939b 0x1bd4386c7ab0e19 0x7f24e8c23d066a 0xe341b449d382d2) (w 0x11842f7861293ab 0x27661ed83fa93af 0x276e33284a10cbd 0x15224eec02900a5)) (q (w 0x10da4efc45d08ca 0x117422689e189ba 0x82c0a181ec93c7 0xcee1a8833a93cb) (w 0x19724f3c7210e59 0x1e7436949e989ce 0x1d6c3ce873c8da7 0x17d24f5c5a10846))))) (q (q (q (q (w 0x15bc35349ed84ca 0xffc4ba81ec93df 0x27ce1d8825093e3 0x1d824fac5790b89) (w 0x16dc4fbc7b10f66 0x27ee27385c493f3 0x157635b874f0ab9 0x7ea35bc15703ed)) (q (w 0x1adc417474f82ae 0x27fe06881f893fb 0x28062b481570325 0x280e44280d11155) (w 0x22a442a80c5002d 0x1b243d74a05910a 0x55c2b681928d93 0x1d963b38764940f))) (q (q (w 0x282e2db8a098e66 0x1712506c3190819 0x1d9c3a54a0f89e6 0x1c6e361871a8e97) (w 0x1b243754a1186da 0x284e4cf85b68dd7 0x28563d887b30e5d 0x1eec3a84a1787fe)) (q (w 0x1c9a50dc75f1433 0x1ecc3914a1d8d8a 0x1d5a50fc6ed0e47 0x21a400b4a1d943a) (w 0x28643d7486991ee 0x288e50583fe9443 0x28964418911002d 0x217646d885d002d)))) (q (q (q (w 0x21b643688fb002d 0x21664618859002d 0xfd2513c1b5036e 0x28a6204840d0576) (w 0x1702515c4450979 0xafc2054a2d8ad2 0x27ce1db89f2945f 0xffa4cac5631329)) (q (w 0x3444494a319412 0x340dc4a33922a 0x136c21b41b98376 0x21be43780168377) (w 0x1eec38b4a35886e 0x28de4c6869a8e2f 0x1c7251cc7170e59 0x1c6c3774a3b8d8a))) (q (q (w 0x1bc451d836e947b 0x22a442a80169477 0xe9c0aa819090ab 0x290617f840a947f) (w 0x1ec2521c26506fd 0x1b1437847b18f66 0x1bc62b786a48d8b 0x22bc470838d127d)) (q (w 0x291e06381f8948b 0xb92524c2ff04a1 0x1ce42114a4b81a2 0x25544418250949b) (w 0x211c31d883a9107 0x18f43208600949f 0x294e31d88dc94a3 0x1b0437f4a5591d2)))))) (q (q (q (q (q (w 0xd2c4d546c1847a 0x3140fc434b8846 0x26ae0a681f68dff 0x2172524c3051491) (w 0x8cc1bf4a57818e 0x3140fe4a59845e 0x295e52b88dc94b7 0x297620c841d0a95)) (q (w 0x101a52fc0d103f9 0x1c8c38c4a61861a 0x29961b783cd14c7 0x299e3f480d10fe9) (w 0x1d4a3a4c7bb0e91 0x11142614a698f66 0x248c273896294d7 0x2284186896294db))) (q (q (w 0x97430385f694df 0x2264301889a94e3 0x29d61c086a494e7 0x136c26084990b85) (w 0x102a53cc0d114ef 0x157439d4a7b8626 0x8cc1bc455d8846 0x75409d4a7d845e)) (q (w 0x34a0eac35f0a66 0x29fe26184bd00ee 0x12f420d8499086d 0xd4c1bc4a818b86) (w 0x240431c89049507 0x2a1e26d8a80950b 0x29220eac11303a9 0x292653e82651506)))) (q (q (q (w 0x29f608a81cb0275 0xba2541c2650bed 0x18fc41d4a8984ca 0xf644144a8b908a) (w 0xf644694a8d87b6 0x190c46e4a8f904a 0x17e2549c8891523 0x7b254ac419083e)) (q (w 0x223400b4a979312 0x296400b4a9990a2 0x73409d4a5994ba 0x5a54dc1150a66) (w 0x4ea432c8f310ca 0xc0c4ed4a9d86aa 0xa74319862893b7 0x18d432e463388f6))) (q (q (w 0x151254fc43713c6 0x2a8e2b18aa18a12 0x184a136c22f04d9 0x2a96331865f08ce) (w 0x2082553c3570679 0x2aa64678845033e 0x2aae2ec85dd0d45 0x2ab6232846b0cc9)) (q (w 0x131423284970a01 0x16644924aaf8986 0x18da558c81d1282 0x1402559c5db0942) (w 0x130a55ac42d0862 0x91c1e14ab78892 0x92c1e243c3878e 0xbc420043c7848a))))) (q (q (q (q (w 0x1e4e3d287929573 0xf023ddc7bb0f1d 0xc7a55dc2450496 0x10742a14abd850e) (w 0x28541fe4abf8832 0x1b26364878e9583 0x11c23c7c1b503ed 0xd641fa4471851e)) (q (w 0x1ab436187b49587 0x58400b46c38f46 0x1ec43d047a382ce 0x2b1e34c86a9158b) (w 0xf32564c30d0cbd 0x2b361fe8acb93ce 0x1bd4567c7ab0d61 0x1a6a568c23d0006))) (q (q (w 0x156434d4ad38cf2 0x2b5e33b884a95ab 0x6423c8c7b30f21 0x11b40284ad981d6) (w 0x2b5e56b884c95b7 0x1ac635986b10005 0x130a359c9a50f69 0x19dc33849a5806a)) (q (w 0xdb44d1869c95bb 0xe2c1c6880495bf 0x2b8e4f383ce95c3 0xc64572c3f5080d) (w 0x228a573c245048e 0x138c21b4ae98716 0x1b1e363872895d7 0x2b52394c62b0d5d)))) (q (q (q (w 0x175c2e64ad58722 0x1c843d745cd846a 0x2bbe06681fa95db 0x1312578c59f0d51) (w 0x59c4364af388fe 0x2bde1c6840095eb 0xba257cc9970d39 0xda257dc253052a)) (q (w 0xe3441a4a6394c6 0x236c1c6890c95fb 0x2c06197867295ff 0x2c0e03c807503f1) (w 0x28e61fe8a3906d5 0x2c1615b82bb05c9 0xf32583c27f05c9 0x18ac32e4b09865e))) (q (q (w 0x1d163d587449617 0x16f2586c6771245 0x34454c4b0f89ce 0x11b407f4b11819a) (w 0x226c17887da9627 0xdea58ac2c905e6 0xe444764b17864e 0x10ec2af84369633)) (q (w 0x152258dc54b0a8a 0x152258ec5650876 0x148c29285bd096a 0x2c7e58e8b1b086e) (w 0x13124d8c9b104d9 0xf8c4094b21888a 0xcc01b854a9647 0x2c9e2958436964b))))))) (q (q (q (q (q (q (w 0x12f2594c0d10981 0x33452b4b2b8876 0xdc2a44a5791ba 0x117c2a24b2d8066) (w 0x2cc61258324965f 0x184a599c55f0a91 0x2cd632e86630516 0x2cde2af8565086d)) (q (w 0xe041c8837d1149 0x2cee223854a9673 0x151459ec1230379 0x15de2bb8436967f) (w 0x10da5a0cb370a91 0xd743484b438a4a 0x18425a2c6a10d4e 0x2d1e35086a5051e))) (q (q (w 0x6ea5a4c2a105d1 0xb0c51741bb89c2 0x3442624a2f9566 0x2d3627384bc9697) (w 0x5a4d8c9b106fd 0x102a3f3c7f30fce 0x2d462068b4f86b2 0x3e25a9c7af0d5d)) (q (w 0x2cc07d831700a6 0xc567873896ab 0xd4c2044acf8846 0x2341f681d696af) (w 0x151429285c0811b 0x8fe11f801696b3 0x2d125adc4f3086d 0x7e25aec6a10bba)))) (q (q (q (w 0x127c2e04b5f8166 0xe041bc4b618b8a 0x2d9608d81fa96c7 0xaec2044b6783f2) (w 0x11942e04b69881a 0x28c42da4b6b8b86 0x16a421885aa9463 0x16ae26b85b88b53)) (q (w 0x271a5b6c0c703f5 0x2cbc2a549c7932a 0x2dbe4cf85b4965f 0x17c42e64b7183d2) (w 0x2dce19c837a8be3 0x170a5bac7b30dd9 0x11dc5674b7789de 0x159c2a24b7988ea))) (q (q (w 0xdac51e81ec96f7 0x2dfe1f483fc96fb 0x1f1a51bca3707f9 0x88c10f88af09f2) (w 0x14fc29e85369703 0x2e0e18c865e8a6f 0x2e16015846300a5 0x180c3324b87851a)) (q (w 0x1d4e5ba87529713 0x2dd60d8858712fe 0x2e2e2bc8573086d 0x2e3617585fb0cc9) (w 0x2e3e1cd84010d3a 0x2d6a2bbc5710aed 0x12843144b5b89da 0x2e4623289b9086e))))) (q (q (q (q (w 0x7ac5c9c99f0b71 0x2e5e05384cf172b 0x1f8a5ccc19f03d1 0x14a5cdc7bd0402) (w 0x2e7607f80fb004a 0x161a5cfc4450a95 0x2c1c1744ba18b22 0x130c0178a7e960f)) (q (w 0x1ec03984c09747 0x161450d85b4974b 0x19b43b38794974f 0xa340284ba98eae) (w 0x1afc39587469757 0x130a5d6c00308f2 0x18ec44d4baf8182 0x2ece31f88989763))) (q (q (w 0x7a25dac0b303e5 0x6dc4064bb79726 0x2ee61058217105e 0x2eee13086070be9) (w 0x10325dec4cb0b71 0x9fc1364bbf862e 0x2f0e10587e89783 0x6423a1c7430845)) (q (w 0x28543574bc5808a 0xf6c11183fd178f 0x2f2e26385b69793 0x10325e6c9f70d51) (w 0x1cd45bf49f393e6 0x1cdc38f4bcf8ed2 0x2f461f1880c8e3f 0x2f4e2a080350a89)))) (q (q (q (w 0x1a625eac4c70979 0xf8c1e64bd78702 0x2f6e01a84c497b3 0x15025eec28f0819) (w 0x7aa5efcbd3089a 0x2d1a5f0c5b7133e 0x159c2de4be38ace 0x2f9e2a685bc97cb)) (q (w 0x9b25f4c54d0a89 0x2fae1bc837b0066 0x16f25f6ca1b0b6d 0x1ce25f7c4a50942) (w 0x1ce6211876b0f56 0x1f143f4831d13e5 0x844107820b1112 0xdea4f9c89710a2))) (q (q (w 0xa043534bf1823e 0x17d25f9c6090bea 0x1cf42114bf584c2 0x2fde31d888e8e7b) (w 0x17e25fcc4490bf1 0x1a824dac5f3136a 0x2f0c4174bfb8c06 0x5c3d181511787)) (q (w 0x3e25fec88d10a2 0xa143084bff808a 0x300e0d885869803 0x15042a5815d0afd) (w 0x1d063a08422980b 0x2f7a603c9970d2d 0x2e400b4c098ace 0x6dc3d181fb036a)))))) (q (q (q (q (q (w 0x27f4417880d0f8a 0x2144108821d044a 0xc743e247a3911a 0x2146108820f1112) (w 0x1d423abc7670ead 0x304280475192f6 0x2f3e5e785b492f7 0x101a605c98d07f9)) (q (w 0x14ac2e24c0d87a6 0x17ec32f4c0f8b86 0x304e22285409823 0x197260acaed0d59) (w 0x1cc0fd4c178c06 0x7f44174c1983ee 0x307605381ea9837 0x173260fc3a90d49))) (q (q (w 0xa0c4ee45cd883e 0x2a7608b8a9c93bb 0xcf22f8c4190be1 0x8bc135433d8466) (w 0x1a362ee868c84d7 0x142a348c5dd0d21 0x8c4151450b883a 0x120620d84808547)) (q (w 0xcfa137c22f04dd 0x17644eb433f8466 0x113620c844c93af 0x25aa347c5dd0d1d) (w 0x106c4dc496d92da 0x183e2ec860e9373 0x1852308c5d90c21 0x176c31b46158bb2)))) (q (q (q (w 0x184e2ec86128c6f 0x2a9a19dc2330675 0x31c5884aa78466 0xa6611482989623) (w 0x1a1a300c5d10c01 0x104c23c46878baa 0x1a262ea868888f3 0xcda342c5d50d09)) (q (w 0x8ac19a43378456 0xcce1158332866b 0x962316c5d30c59 0x8b42e54259844e) (w 0x29462e88a508b97 0x2d22551c1511545 0x10644f14c21818a 0x274611589d093c7))) (q (q (w 0x2ce2524c4031491 0x168c2e04b398736 0x2eb62098bac9847 0x2de258dca5d1635) (w 0x10ac5434b798826 0x2c7e52e8b1e950f 0xa54fc24d153d 0x1afc00146bd8d7a)) (q (w 0x1ad635a80028d7f 0xa35cc6b90005 0x1bd411e40038d76 0x1bd637b823c8d77) (w 0x8f237bc6f90479 0x1bf411e46f98df6 0xd3e38a834e847b 0x108a37dc73b0845))))) (q (q (q (q (w 0x1e2432244238e7e 0x1c563c386448dfb 0x191239dc78d0c89 0x1ecc37246458f0a) (w 0xd3e3d9834e8dcb 0x1b7a36ec7a50db9 0x1d9c37346df8ece 0x1b3e39b86ce8dcf)) (q (w 0x1ba2370c7370dc1 0x1eac3b546e98e6e 0x1c063d587008e6f 0x1db2322c7ab0c89) (w 0x1eb435a473f8f5a 0x1bd63d686f48d6b 0x1ae237dc7ad0df5 0x1e7437b46b98f3a))) (q (q (w 0x1cf63ce873c8def 0x1be2001c78b0005 0x1e2c21146f98f16 0x1af63ae86bc8847) (w 0x1b5a3a0c75d0e81 0x1cac38446d78e56 0x1c4e39587128e13 0x5a35fc72b0d7d)) (q (w 0x90c00b422f845e 0x8d611a80168487 0x5a118c231002d 0x90400b42338466) (w 0x1cae42f80168483 0x5a3aec82d002d 0x21ec00b476790e6 0x1db643b80168ed7)))) (q (q (q (w 0x5a3c2c80b002d 0x1f0c00b478790fe 0x260048250802f 0x942007c00f04a1) (w 0x218412840138026 0x173c20b85ca84a3 0x173e47e886e8b97 0x8d23c4c28513ad)) (q (w 0x10443954235883e 0x94647e82508e57 0x1d9a3aec8390eb9 0x24243b547679202) (w 0x1db6482876c8ed7 0x1e1a3c2c8170f09 0x1f3c00b4787921a 0x1e2e1078b96802f))) (q (q (w 0x2a7a3c6c433150d 0x69c5ec479d8832 0x1eae0b488848f4b 0x8ca19dc3710675) (w 0xff23d6c00f0012 0x129433147b387b2 0x17f42ff89ac8f87 0x16945e886ac9017)) (q (w 0x47c4d8482d8b16 0x1d4c0f5485f800e 0x1c4635e871090c3 0x20ba437c3e70d81) (w 0x1ac0ec47ab8f56 0x21de0db81f910e7 0x2e7a43dc3ed0815 0x2f1c1ff487f8a06)))))))) (q (q (q (q (q (q (q (w 0x44c1af813891fb 0x44e0fb81d903ba 0x1a724d6c5a516ed 0x17ec4ebc401131a) (w 0x2a1e331865d05d6 0x3c00980091531 0xedc1d88313153f 0x2e5e44b84090816)) (q (w 0x6f25e8c6f303d9 0xc9c4d94bd9800e 0x18ac17588fc984b 0x23f6301865d0cca) (w 0x2a62606c3811819 0xde2613c16302d6 0x141c5bc4c2984fe 0x30b62c285871857))) (q (q (w 0x2a7a617ca210b09 0x30c644b83b30772 0xf8c0d38c2f0d59 0x2fde6098bf6985f) (w 0x1494295889b12e2 0x30ce4468897086e 0x149429589fb17bd 0x30cc4468897086e)) (q (w 0xcbc0f787aa9867 0x28642c387a50962 0x1ee43d786f30d8e 0x221c1f181a70d5a) (w 0x1514447813d0cee 0x14ac2c58c331826 0x22442d1880d0a4a 0x10dc450889d113e)))) (q (q (q (w 0x16123d5c88d112e 0x30ce35687a50cd2 0x225c44d8bf7168d 0x2fec4fd8c0897ef) (w 0x14c43d5852517ee 0x223444b84370a56 0xfa450b86ac8f57 0x86450bc6770b32)) (q (w 0x302609e854897ef 0x271261ac02f045d 0x1b0c34d49c5864e 0x1de63a087788d87) (w 0x30de31687410f01 0x1ddc3004c398562 0x2a6261ec6f51877 0x2e40fd4c3f80ee))) (q (q (w 0x131403d8a989883 0x7e40fd853f02ce 0x12245d64c439622 0x1eae3d585c0988b) (w 0xc8a617c599185d 0xc8e20684090576 0x28da623c3d30811 0x1eaa624c39b07b6)) (q (w 0x223444b84370abe 0x312e2af85c08f57 0x1a92626c5030a89 0x31461c08c4f8cea) (w 0x30ce2cc81a71865 0x1a9a604c4451811 0x16642c24c538752 0x2d843d54c558342))))) (q (q (q (q (w 0x217e092885e98af 0x1a5a62cc4ed1761 0x1d5262dc69902e2 0x2ea42c14c5d8f26) (w 0x77408a813898bf 0xc42a54c6183c2 0x31962fd865c98c7 0x319e3aa898b0d2e)) (q (w 0x20b262ccc590b85 0x17ec4438697158a 0x127c31d889b0cba 0x1eac62c8677094a) (w 0x153444e889f111e 0x2a7a416cc571142 0x9f43004a9f912e 0x31660ab854498af))) (q (q (w 0xff2634c315153d 0x31b61cd8c6b8446 0x1fa2637c7b10d51 0x142a638c2230f46) (w 0x31ce2a48541023e 0x197c20785fb17ad 0x103e10888511112 0x1e8e3d18b971111)) (q (w 0x18b2428c6ad07a6 0x2e5e35486ad0562 0x30b60f5801f1859 0x17ca63ac77f0c59) (w 0x2c2a63bc4410c0a 0x2c2e34b86a90bf6 0x140c62c89f3105d 0x7942594c798cda)))) (q (q (q (w 0x31642a0882f0872 0x11d45d085830a06 0x31e42e5876f0e82 0x1d5c3a5888b112a) (w 0x1aa43d787bb03cb 0x20323a5c62b0c62 0x814207888907da 0x1ce42e5440f8422)) (q (w 0x140c2c1866d08ea 0x794207882f18b2 0x1ebc3da87bb1316 0x1d2c3ab888b112a) (w 0x79633b88510cee 0x19dc0f287b710a1 0x674281858483cb 0x103e41789fd18b2))) (q (q (w 0x221c0d88c2d12fd 0x213c44a840f08eb 0x1da43af86f31432 0x79631f81e50b6e) (w 0x1ebc3798a1908e9 0x31644178b970f72 0x1dbc2e58c5f0a06 0x132439e87410efe)) (q (w 0x222c44a85b1095a 0x79431f854d109e 0x18ec44d88a10cee 0x1fa42a785550a9a) (w 0x102a0f2c89f0ab2 0x1bec61d440f863a 0x1a5c34d850504fa 0x1ed450c898b0b06)))))) (q (q (q (q (q (w 0x14142c144758f5e 0x18ac3bf8c670e7a 0x132423a86a9172e 0x18fc26384ad0996) (w 0x10845cb44758cee 0x1b043bd87830c02 0x1a6c158827d0692 0x262c35486ad0d2e)) (q (w 0x16cc3b087630f62 0x2254450867708ea 0x226c44f884f1116 0x7960f2863f0c76) (w 0x228213ec5cb0cdd 0x15220f2c1e50b22 0xc74332434982ae 0x7960f2889c88eb))) (q (q (w 0x1a6a2d8c15703e9 0x2a7a39cc69718ae 0x1ddc39c474b87d6 0x794448476f8df6) (w 0x21461f5800e83cb 0x2f0a616c31d0819 0x2f0e5fe816702b6 0x1ce65cb84210e71)) (q (w 0x1ab45fec9f70b69 0xff450485b49877 0x1d043c08b9698af 0xa4e026829298cf) (w 0x31e62fc84610be9 0x31ee09e86f303d1 0x7a263ec44b0a91 0x4841bd4c7f9426)))) (q (q (q (w 0x170a641c11b1903 0x18ac3334c8596b6 0x6640ea819a990f 0x312c64241d58812) (w 0x322e2e4866c9913 0x3236216845d18e5 0x20b64168565141d 0x323e216844118e5)) (q (w 0x79444984ab1059 0x140c33841e59762 0x1ec44c58b0a905b 0x1fa41dd8c2c9617) (w 0x86c10b88890f8a 0x19d43514c91843a 0x1ec41fe86ad0702 0x16dc3b487610e6a))) (q (q (w 0xa6247ec8fd098e 0x31f2649c6f70e0a 0x59c2a44c9582ce 0x23f630188fc992f) (w 0x1fa405982210f89 0x7dc4fe81f91786 0xea420349fd905e 0x314662886ac9933)) (q (w 0x326e2db89f70d5d 0x2a6264ec59f07c6 0xdc1354c9f82c2 0xcf2650c5f50be6) (w 0x328e1bf837d06a2 0x1fa2652c16504d2 0x329e35388890776 0x32a6220856b0a91))))) (q (q (q (q (w 0x32ae5e98c9f0a89 0x13f24dcc5231371 0x197c32e828718d2 0x32b6305843698d3) (w 0x32be2b58561086d 0x31f2658c0790545 0x15d421b4cb382d6 0xeec206457d8afa)) (q (w 0x32de3f48889196b 0x2fec65cc5311689 0x127c4b74cbb8c06 0x182c5a2496f8a56) (w 0x18bc32e4cbd885a 0x33061438a9e997f 0xdf2661c3db07f9 0x1a9c662c5490bde))) (q (q (w 0xf6c1ff4cc782ba 0x10b42338b449993 0x33362638b889997 0x2a7a667c3610d21) (w 0x31a430b863117e6 0x2d14353868b0862 0x2ec444b860317f6 0x2ecc0f284ab191e)) (q (w 0x2fce15a831e9763 0x1eae21684310f55 0x2d1431f863b14e5 0x2ec40f287ab112e) (w 0x1844123869094e7 0x69c09681729763 0x7f4443867f027a 0x1d0c36a8b97007e)))) (q (q (q (w 0x1afc001882f0f06 0x26c051809f014e 0x18ec427888b112a 0x223444b8caf0906) (w 0x15342b787e90442 0x79444e88910b22 0x2b3a04fc19d14e6 0x38c01d845100b2)) (q (w 0x141c04f80e50966 0x22545d085830a0a 0x32bc241884f1116 0x1fa4110888d112e) (w 0x1b3c0f2889d0ade 0x28643a487690dc2 0x16cc3b087b10ebe 0x29cc2a688910b22))) (q (q (w 0x27e2828c2a80b3 0x1d4051c1b11835 0x14f415a82a3110e 0x225c44685f31722) (w 0x43c5bc40e3833a 0x27c33686730cfa 0x5cc2e480e282e7 0xec01f809f0b0a)) (q (w 0x1eec02c84b101ca 0x1d7c11086cf1432 0xbac2d987c50ed2 0x197432f84c709e2) (w 0x180c42788950c5e 0x225c657863b1136 0x15bc3f48561111a 0x227444885910a9a))))))) (q (q (q (q (q (q (w 0xdf201dca7303ca 0xf6c518403f8bda 0x27e0d8882e80b3 0x161a01dc03b1141) (w 0x1a7c01f40e39436 0x3962638664807f 0xee5d9803b1125 0xea0b9cb5b197d)) (q (w 0xee0f28a730ace 0x23f20f2cac10d59 0x50c0f4445187b6 0x19fe1f6874a8967) (w 0x3302367c09101ed 0x1d2632e86650c62 0x18a415a80750545 0x17344b8862f0cc6))) (q (q (w 0x1d2e23d8a2b0982 0x7e2427c3e31865 0x6d45884a738182 0x2724406882f0226) (w 0xec4478887109e 0x28643d884c50136 0x111411086f30d8e 0x1f143b4875f0ec2)) (q (w 0x128c26f85b312e2 0x1fa4263896f09ba 0x15bc2b0847b0e96 0x153444b888d195e) (w 0x2b0644e803b111e 0x22425bcc62f086d 0x11142f94ac19582 0x3045e181fa9723)))) (q (q (q (w 0x20bc4fe87c51772 0x224a4fec20b0442 0x2a82560c8a11582 0x20bc5888bb382c2) (w 0x10ec04d84371392 0x225c44684bd0982 0x140c655882e9773 0x306e5d085830362)) (q (w 0x28645dc847308fe 0x16d43b4875f0de6 0x2a7a615c03b111e 0x1a9414582bb06c2) (w 0x22241dd8409081a 0x30ac4fe8c710fd2 0xec447874b110e 0x30ce64f882e9857))) (q (q (w 0x19a423c806907a1 0x12145268c670e8a 0x31a60d88b750b0a 0x31a441781611621) (w 0x223c4458895027a 0x2c4404f48958076 0x151428185090b0a 0x1d7c2db8453112a)) (q (w 0x25cc3918a690f62 0x14342608bb90dda 0x223c25e843b086e 0x27e44688970076) (w 0x2224406867f0f45 0x27f46388c910fd2 0x25c431c860d013e 0xec4478a2b1132))))) (q (q (q (q (w 0x309c135409f910e 0x152426185f9005a 0x1a9233fc4450c12 0x30c454f87a38d16) (w 0x31c466448958626 0x1d6439a88951112 0x198c21b82eb1836 0x19fc4b88cbd0c1a)) (q (w 0x11cc310861d08fe 0x225c4468887013e 0x223c3a588a1113a 0x1bd4385409f8076) (w 0x26dc2a442fd85fa 0x27c615467f888e 0x1d244b8409f9142 0x2d1434585271826))) (q (q (w 0x225c04f86a10d4e 0x131204fc03b111e 0x149c21b470b816e 0x2f405b8a988e93) (w 0x160c5e18bec912b 0x2254262847308fe 0x149c2848bfb156a 0x11142818c730a92)) (q (w 0x26de26388931826 0x18a40168b111301 0x14242c18473098a 0x26062a085490a06) (w 0x58454c807903f1 0x2a6609e897f105e 0x140c2c2819d0145 0x18a44438a990a8a)))) (q (q (q (w 0x260422384b50972 0x1da43af86f31432 0x131c01d888f0b6e 0x27f41128cb68147) (w 0x1f1432d86550146 0x12d601d888f09d6 0x28c3b0862b18dd 0x329a051c4c70b6e)) (q (w 0x19d405189fd044a 0x1f1421b84b50d42 0x17344b884eb09ba 0x323444b888d136e) (w 0x224c01d888f013e 0x11e204fc8a11582 0x224225aca4d0e8a 0x30fc261409f813e))) (q (q (w 0x19562228a2b0cfe 0x4f401681ed1865 0x28642c185030a96 0x16d43b4875f0de6) (w 0x26c4ca87e913fa 0x130c239847b08fe 0x225c44684451456 0x1d162a6803b111e)) (q (w 0x47c2a449819126 0x260460984450caa 0x1aa232ac03b111e 0x260633b86970c92) (w 0x1d8c3d8898b1142 0x227c2a685b30ec2 0x226e263889b113a 0x142444a86210989)))))) (q (q (q (q (q (w 0x323c63989b5156a 0x226c44b8c13088a 0x224c01d888f0caa 0x19564b88891013e) (w 0x1df445086770e71 0x1ec44c586450eea 0x131c2d987610ec6 0x191c01d854d0e8a)) (q (w 0x12245cb47398bbe 0x317c3c987b50d52 0x1df439f85cb0cda 0x228433b86450e2a) (w 0x1ce460985030076 0x224401d888f0bbe 0x1d8a322c647113a 0x16d439cc7611616))) (q (q (w 0x26543f489fd0e8b 0x153444b888d0e96 0x2a7a3bac89d0cee 0x2e0c189832706c6) (w 0xe04444865f0cde 0xf4c1ed85fb0bc2 0x1ab434b869b0c56 0x1eec3d8898b0d52)) (q (w 0x1d843b1852d0a5e 0x13742d984370ebe 0x19dc3ba84c708ca 0x225c44688871142) (w 0x153444e803b111e 0x31ca3bac899113e 0x2c4244cc42d0876 0x27cc3f4882f1546)))) (q (q (q (w 0x1ee43798bb913fa 0x187431886a90982 0x1d2c59a84370c56 0xec4478897111a) (w 0x1dd44508677110e 0x3162443c89d113e 0x1fa44178aa31886 0x10dc05189fd041e)) (q (w 0x221c27584dd0f8a 0x225c44688a10cee 0xec447889f113a 0x1302051c7750b9a) (w 0x226405147c580ea 0x223c44f86450eea 0x224c32a88910076 0x262c4c0409f813e))) (q (q (w 0x16cc3b087630f62 0x2e7c09e81ec8147 0x1a7432884008c8b 0x1dd658b866e8cab) (w 0x1ab2443c163173d 0x265c2da489b8cee 0x1aa456286969303 0x19dc051864b0c9e)) (q (w 0xd0e1a189d08147 0x10224cbc4730981 0x1e6434249b78752 0x126459349f38e82) (w 0x2a6604d84c093fb 0x260a560c47f0981 0x126c32e498388f6 0x2c2e26e86031456))))) (q (q (q (q (w 0x2baa588c47b0979 0x138c5954aeb89ba 0x2c5e4c3876889c7 0x7e2595c2870cc9) (w 0x2f0e2628bb980f6 0x102a5f6cc870d5d 0x181c5c14c1b8586 0x2d0e24c8b42984f)) (q (w 0x142615c6031721 0xcbc51c4c3181d6 0x9a45fc4a3987b6 0x30ce291850a97f3) (w 0x304a61fc5610a15 0x310e2228549023e 0x2e7a634c27f0bed 0x26d2637c1230236))) (q (q (w 0x9aa638c5f308d6 0x16444484c8784fe 0x27e4508893013e 0x11141a4c9950691) (w 0x224e33b8a369123 0x2cda648c1510325 0x27c3d581bb0e96 0x223444b803b111e)) (q (w 0x1eac0dd85bd193f 0x225c01d888f013e 0x57c0fb4ca7911a 0x32de1f581d69957) (w 0x6ec660cb370b89 0x225c01d888f0f56 0x27c65385a5111a 0x334623d8a2a994f)))) (q (q (q (w 0x26be10f839b135d 0x25c2669ccd112e1 0x6ec3a54cd59456 0x223444b809f0f56) (w 0x329c2d6803b111e 0x1eac0dd8c9f0b7a 0xec447888d112e 0x28741e7403b813e)) (q (w 0x1d2e21d8540813f 0x2df23d5c39b150d 0x129432e488d8286 0x180c2f9488f886e) (w 0x327e26d8576912f 0x333a653c3b90d4d 0x335e35284090a62 0x1a8c66cc52d0d21))) (q (q (w 0x33761b086a299b7 0x30ee2cf821b1875 0x7ea66fc15503f5 0xa2c30a4ce18182) (w 0x127404b4ce388d6 0x339e0d3858499cb 0x33a6019811f045d 0x22aa675c4470a91)) (q (w 0x28140638ced8c86 0x164402c4a0590aa 0x124428d834a80b3 0x71c0e28279055a) (w 0xd2e0da8854855b 0x2f3a28dc5690a91 0x18f45014bcf8b3e 0xe6c45d4a038c76))))))))) (q (q (q (q (q (q (q (q (w 0x33c60ab87ea99df 0x3322679c0790461 0x33c267ac5911416 0xb9a678c8bb0ab2) (w 0xf8c3574cf78616 0x152429189ba99f3 0x7ea67dcb3b088e 0x6dc1a54cfd82ce)) (q (w 0x2f1e5e38cc88697 0x33fe2ac839b18ad 0x6a60d481ad0d7d 0x6b61ca83e507f9) (w 0xf941fe834d0d59 0xf6c5718cc89a03 0x6ac0d786bc9a07 0x16942d184369a0b))) (q (q (w 0xff2684c5bd1a0f 0x26121c9c3d50726 0x3c42a498588f6 0x19b2685c8b30026) (w 0x261c3dc4d0d8cee 0x1f1c354839b043e 0xc34187862b114a 0x2ab432e867705d6)) (q (w 0x15dc2bc88bb0fd6 0x221421588b31152 0x22dc45e88b90c86 0x343e23584650c76) (w 0xc3c2d984cf0f8d 0x22142a68aad0e72 0x19dc68788af0c86 0x119431d88b7117a)))) (q (q (q (w 0x15ac45d47399172 0x26643b747398e72 0x16742cd8225099e 0x1faa3b7c63b0c7e) (w 0x1dbc4578579135e 0xc3418788a50f8e 0x153445888a705d6 0x1ce43218885089e)) (q (w 0x22f42b588bb0cee 0x199445c863b116e 0x1194235863b116e 0xbc16e8c868e73) (w 0x22d451588aa8edf 0x119445a85f30c42 0x266622f846b0e72 0x11ac25e861d0cb9))) (q (q (w 0x1ce4455846508be 0x1ce64cc8639116e 0x1d1633b85910e89 0xedc4ccc0091a15) (w 0xfac331840d0586 0x2294407831d0816 0x84410287eb0f8e 0x26be459820b041e)) (q (w 0x22d43018cbf195d 0x321e45988a90c7e 0x88c3e384751149 0x17ec4ca87eb0442) (w 0x1aa43da898b0d2e 0x22cc45485910e8a 0x22ba23ac6770a9a 0x22f423a8cbf966e))))) (q (q (q (q (w 0x22cc454862b0c5e 0x170c4574d0b9172 0x5da687c58b0b22 0x213c1ce8041025a) (w 0x319c19986f7027a 0x141c28283450a96 0x172c336866f0a06 0x1dfc39b870d0da6)) (q (w 0x120c3f58b970efa 0x22cc4548b370ad2 0x15344588853114e 0x19dc35686a90562) (w 0x22ac66888908083 0x20c411084cf0fd6 0x16cc18e89af0f8e 0xf6c45788a50e8a))) (q (q (w 0x1d9468786ad0082 0x1b1c50c87bb0f62 0x1e7c3d087a70dc2 0x17ec2ef86970f52) (w 0x19dc32e8663166a 0x22cc45486931a16 0x22e432387390a9a 0x22aa020c8a3117a)) (q (w 0x22ec6578c871622 0x10645988a90082 0x22b20bbc63f1155 0x190c44240418082) (w 0x10dc2b089b48667 0x22ac25e847b0c42 0x22dc31c863b116a 0x1ce445988a90082)))) (q (q (q (w 0xd162e48d0c8083 0x7da369c0bb05cd 0x14ec2c28745833a 0x1df645785910a06) (w 0x1fa3bfc1b10f15 0xd2c50288550542 0x203c2a5816702c2 0x28643d8877d109e)) (q (w 0x1da43af87610d8e 0x128c26385910b66 0x22b43bf88311172 0x13b445784971146) (w 0x18ec45b84f10f8e 0x190c442854d0082 0xf6c44d407f917a 0x22465a783c48efb))) (q (q (w 0x185c32f49af881a 0x22a44ca4b4f8be6 0xc344d74b979166 0x190c442863b116e) (w 0x22945c08c48935f 0x153445d8677135e 0x26be3f5863b116e 0x15c45a7830f09f9)) (q (w 0x29c45cb89af0c06 0x10445e88a31172 0x22dc31f88b50956 0x10dc32188850c76) (w 0x22a4459873900fe 0x2d3e18782e480ff 0x58442a8a0515e5 0x10dc291854b02ce)))))) (q (q (q (q (q (w 0x22cc39c804109ba 0x281603f88ab1152 0x22943f5822319e9 0x26d4175830b0aea) (w 0x188445e88a305ca 0x1ce42d785010c4e 0x18e445a8041098e 0x10c431e8885098a)) (q (w 0x22dc50189bb115a 0x22ac45488b3140a 0x26ec2188cbf00fe 0x22a450288b71406) (w 0x280e03f88ab1166 0x104502c55f0375 0x1fc45588a91166 0x6c407185b295e7))) (q (q (w 0x11cc45e88a30b22 0x2e06263854d01c7 0x16e43b486f30c89 0x131c27587c7041e) (w 0x30c44246459156 0x191445b85010c7a 0x15345c084c50136 0x1fc45580410e72)) (q (w 0x2bcc4578a031062 0x228a322c5230862 0x13125c0c09b1392 0x1da43798b8101c6) (w 0x13ac3e3820f0b72 0x191445a8639116e 0x22ac02084c70a9a 0x22bc501883100fe)))) (q (q (q (w 0x196417240e395e6 0x272404d89ba8c8b 0x16ac3b486f31146 0x137c45b87c7041e) (w 0x22cc454843709ba 0x22ac02087390a9a 0x38c501883100fe 0x1064568af3115e)) (q (w 0xb9203fc6770d2d 0x32426240e38606 0x22d422280409407 0x2c1c13782e895e7) (w 0x16ce2c885b29703 0x139c31785671669 0x1ce445988a9166e 0x2bcc31c88b70bbe))) (q (q (w 0x2cd431584749893 0x11d645d87391166 0xf6c2fd8ac91149 0x1ec44c586ad0d2e) (w 0x2e043b087630c3e 0x11d426384b90b66 0x32bc22388bb0cee 0x1042a688b31152)) (q (w 0x22dc2ef88b91146 0x2bcc32088850c72 0x22b462488af0b22 0xb6c3314475917a) (w 0x137431784c10c52 0x22dc442847508f6 0x177c31c86410b9a 0xdc174447595e6))))) (q (q (q (q (w 0x15c40b985769593 0x1cd466488bc95e7 0x228c11285b90ed2 0xbac18687c7114a) (w 0x305c32f84c709e2 0x190c442854d0c5e 0x22d43018af3115e 0x22ac31d88b70c7e)) (q (w 0x32bc45488b308ea 0x228a624c8b31152 0x16e43b487351992 0x22943e384cf044a) (w 0x319e175830d061e 0x22dc2a688bd0cca 0x22ac32188850c76 0x9742fa4c8788ea))) (q (q (w 0x185c5cb89af197f 0x22d432f88a31172 0x312432188850c7e 0x22ac31d88b7117a) (w 0x321c27e830f08ea 0x221431d88b70e72 0x16bc23a88ab0c86 0x26544d788b88e73)) (q (w 0x22cc45e8c491146 0x181c23a88ab1152 0x22dc31f88b50e72 0x26be23a88ab0c76) (w 0xb845cbc61f0cc5 0x1ce463385ef135e 0x22d4020854d117a 0x221431d88b70c7e)))) (q (q (q (w 0x1ce623a88ab0c86 0x22dc4d7c62f0cc5 0x319c45e4c878c76 0x190c4428c8718cf) (w 0x301a685c63b116e 0x22f445c85b30cee 0x22ec32f85fb115a 0x18bc6858c67098e)) (q (w 0x190c4428c490e72 0x11d4455863b116e 0x87c44947398a9a 0x14f41ed87eb1672) (w 0x17bc45287c70ad2 0x321c0b9830d061e 0x22cc454843109da 0x18fc45a80410a9a))) (q (q (w 0x312445d8643110a 0x18ec45b8739115e 0x22ac45c88a3117a 0x22cc4548b3708ea) (w 0x2cda020c739115e 0x34426144758c5e 0x286e50d85828e73 0x22cc4cc4b398b6a)) (q (w 0x301e27485c29333 0xc5c624c3b70819 0x321e188887a98cf 0x2e12685c3eb0811) (w 0x2e1607c80fb0512 0x343e1f683eb1331 0x34460ee811503c1 0x3fc148846f1739))))))) (q (q (q (q (q (q (w 0x3456142826e9a27 0x345e05e80b710a9 0x25a68cc25d05c1 0x346e0ec81db0582) (w 0x34761d883b71331 0x1c17f831101a5 0x6840f54d1f801a 0x348e10d88089a43)) (q (w 0x349622380bd0985 0x2d1a65cccb90d41 0x15225a2cb451762 0x2b7a5d8c54119d2) (w 0x17cc2fc85fb04a6 0x9141818aa495bf 0x12f427189e09a4f 0x34a657183fe93c3))) (q (q (w 0x8ca695cc330a91 0x26e42a44d2d823a 0x2cec5a589b98986 0x117c2264d2f888e) (w 0xdf2698c54b0a8a 0x8bc1744d3384ca 0x106c5a54d358462 0x59c6974d378832)) (q (w 0x31c5e14d2f81a2 0x59c0b088689787 0x17e4142826a9a73 0x17fc568426b8be6) (w 0x34f609089b09a77 0x58469fcc6f03ed 0xf6410c83fe9a83 0x2cec29185489a87)))) (q (q (q (w 0x13ac3ea4d45888e 0x351e17982f11276 0x7da531ca630799 0x11ac2fb4d4982c2) (w 0x35360b087e69a97 0x10da6a7c4450bf1 0x11141354d518882 0xa0419e837a9aa7)) (q (w 0x3556651826d048e 0x25426abc5611375 0x127c2804d599556 0x356e26284c10876) (w 0x25126aec32f06d1 0x357e2eb85d91722 0x111459089b9173d 0x358622285f69373))) (q (q (w 0x328a6b1c4eb063d 0x257a6b2cd55005e 0x15fc2a24d6789ae 0x35ae26389969ad3) (w 0xdf41bc81651a59 0x35be56286aa9adb 0x1b0a6b8c6030be9 0x6ea361c6770ab2)) (q (w 0x35d62e28d738b46 0x352a6bbc0cd156d 0x2ab45bc4d4b887a 0x2040418ad096f3) (w 0x2a405787c08107 0x20ec05287d08153 0x83c3e540a98152 0x2062568c8e1106a))))) (q (q (q (q (w 0x35e6462883b033e 0x1c1a6bdc59f0b69 0xc2c4754d7d8d7a 0x243b54d7f8fba) (w 0x226c0c94d001e 0x21626c1c30505fe 0x3616466800f0012 0x361e0a980cb03f5)) (q (w 0x24118822f05c1 0x1e526c4c251001e 0x1cc61a4d8b8eca 0x361261ac2e505c2) (w 0x4c6c44d858026 0x3636292850a9b13 0x210c004800f0eb9 0x1a626c7c8430026))) (q (q (w 0x4c42e4d6f9ade 0x36464728009001e 0x90a6c9c0cb10b9 0x364a6cac0c50196) (w 0x260434d4d93818a 0xa1c14082e09303 0x12e02581929b2f 0x24726ccc12106fd)) (q (w 0x20a26cdc4cf09ae 0x1f8a6cec5910b26 0x1fda6cfc8270ab2 0x20426d0c9310ab2) (w 0x9ba6d1c8c90b26 0xb9417080cb0502 0x369e0da8d489b4b 0x16942e184a303c1)))) (q (q (q (w 0x2fc06280169b53 0x32c0fe4dab8196 0x36be0b48a589b5b 0x10da6d8c26306fd) (w 0x2e452c4db38a12 0x35a26dac1690166 0x35a621584310a16 0x367440d859f1265)) (q (w 0x36de26787de9b3b 0x2572586cb0d123d 0x19dc33d88811016 0x19dc4974db98ba2) (w 0x17045b085ac9b77 0x3f425180989b7b 0x32c67e4dbf81ee 0x76c25380969b83))) (q (q (w 0x10b42d64dc383ae 0x36745584dc58856 0x2dae6e28b6a9563 0x5b26e3c3b90819) (w 0xb9a6e4c54517a6 0x2d43ae4dcb84ce 0x13d421b4dcd8176 0xcc1734dcf89de)) (q (w 0x374e6968dd1805a 0x30026eac5cd0c51 0x375e35186a508d6 0x14b42168c010d4d) (w 0x13f2600cdd70d22 0x13342db4dd98862 0xc5418d8d8e9bb7 0x377e02781929bbb)))))) (q (q (q (q (q (w 0x20ea6f0c6030cbd 0x26c1724de38c86 0x379e5ad85bc9bcb 0x261a6f4c4f7086d) (w 0x1c226498785d6 0x18526f5c50b18e6 0x1a7c1478ded88d6 0x37c62c8883c9bdf)) (q (w 0x37ce3178605086d 0x13026fac63d108d 0xfca6fbc4e90186 0xde21f8c3f10496) (w 0x119c30a43f38752 0x37ee2ac87e49bf3 0x32aa6fec3a50819 0xcf26ccc15f1b32))) (q (q (w 0xb926ffc357024a 0x119e23386110cb6 0x1846216843109fd 0xdec6ffcdff0a89) (w 0xde2700c3a9183e 0x11845ef4e0386ae 0x1d417044618a82 0xde408e833c9c0b)) (q (w 0x11a40284e0786fa 0xfb41f58d8e9c13 0x381670282e69c17 0x38362158b8b141d) (w 0x383e27384f90151 0x38461dc83b31b1d 0x1a9c351852d16f1 0xa2c14282e696f3)))) (q (q (q (w 0x38560b08d349c27 0x1d1a70bc3bb0811 0x118c02847478e12 0x15240cc80371c33) (w 0x1f04112883e9c37 0x26540cd49cd939a 0xc6418989989c3b 0xc4418b89989c3f)) (q (w 0x281650285c29c43 0x66a711c5690fd5 0x19d41b14e25826a 0xf343568127064e) (w 0x1b9439187b1038a 0x8745114e2787c6 0x54c42a4a2387b2 0x10746744e29829a))) (q (q (w 0x36360918d8c99d3 0x2252672c07119c9 0xe9c68e48958186 0x27364e68ad09a3b) (w 0x2d0a4fec41b13f9 0x5547144ad1883a 0x1eb600987ac9687 0x38a714c1531881)) (q (w 0x5ac6d84e2b853a 0x32362328c8c9b63 0x37ca65ec42f1979 0x10c43c64df38bb6) (w 0x271e00589c68f1b 0x27ca652c0071949 0x104c25a49f38baa 0x375e5558dd6896b))))) (q (q (q (q (w 0x33ea5aac00516a9 0x17444054cfb8016 0x36e633c8db89017 0x36606c800501b5) (w 0x226206dc2510f59 0x93469347ad8ad6 0x33fe1118cfe9a4f 0x2c635c86cd0161)) (q (w 0x1b364a082051051 0x318a6c2c8cd1b09 0x98c6514c63805a 0x38be1f481e49c5b) (w 0x370a718c03303f5 0x341f58133036a 0xecc66e84089b87 0x2f660028bd89c67))) (q (q (w 0x38d601b85ef1a29 0x38de49184cf0fc1 0xb925b9c15f16e5 0x125c2404e398c4e) (w 0x38f61a9837a9c77 0x381c19e800704d9 0x197a720c3531c7f 0x1522721c5d90bb6)) (q (w 0xb41be4e45889a 0x39260da8caa9c8f 0x204a725c2651bad 0x1e461a4e4d842e) (w 0x17d463c86149c9f 0x39460b1823098f3 0x32aa729c9fd0b85 0x7e272ac15f1902)))) (q (q (q (w 0x39660628e57836e 0x10c429284ff0b79 0x5540fb4e5b885a 0x397e30186a29cbb) (w 0x39866b68263045d 0x398e0af81651a69 0x13463ea84d11229 0x1d72732c0bf03f5)) (q (w 0x2692733c0cf0192 0xce41bc4e69819e 0x1a8c1ab837a9cd7 0x39be70584089cdb) (w 0x1f92738c3e31135 0x4c69a4e7382ba 0x9446c1800f1ceb 0x1d9a73bc2ff060a))) (q (q (w 0xbfc6c1800f0026 0x2514473839f060a 0x3c00987869cf3 0x39f64a88e7b8012) (w 0x398c52f815f1901 0x320669b80d11cc2 0x297273fc1691a65 0x3144e94e8182d2)) (q (w 0x3a1608d816c9d07 0x2982743c29d05c1 0x28843564e8987a6 0x5741bd4a2198aa) (w 0x3a3630d865e9d17 0x2552747c5a5166d 0x3a464a8894d0cee 0x1e1c51286771b01)))))))) (q (q (q (q (q (q (q (w 0x3a44004800f0026 0x3c00982349d23 0x8ba749c5d70012 0x9440078e958026) (w 0x3a6629386909d2f 0x3a6e4b1867712bd 0x3a7641385991261 0x3a7e4128599125d)) (q (w 0x2d12750c6771175 0xdc2614ea38a62 0x19c04081c69d4b 0x3a9e0b1837a80cf) (w 0x2c9a754c0730eb9 0x15142a58a5d08be 0x391e0178e469d57 0xde2754c02d1d51))) (q (q (w 0x19044174ead84ca 0x16d44fb889a905f 0x336e66d8c5293ef 0x1a9a757c3051a31) (w 0x1824758c6a319b2 0xa240ea4eb38772 0xdaa75ac40d0b82 0xeb47494eb7865e)) (q (w 0x14946094eb98746 0x353275dc1bb12de 0x18ec5334ebd82ce 0x4c3f34a678c7a) (w 0x1ff400487fd001e 0x4c00482309d7f 0x3c00488649d83 0x206a761c9190026)))) (q (q (q (w 0x7ac4e48ec5833e 0x19bc3c986ee9d8f 0x3b160d88ec49d93 0x3b2e20e84190a81) (w 0x3622766c6410ecd 0x2a7c1868ecf9c86 0x94c14a82e0953f 0x10dc2928bd29da3)) (q (w 0x244364ed38016 0x5a76ac00f0026 0x1ef276bc7850436 0x25a76cc21b042e) (w 0x3b6e0f081db00da 0x2022259c1b10965 0x204276ec1a70362 0x82c3ea4edf8342))) (q (q (w 0x3c00b4ee1840e 0x3b960b481fa9dc7 0x1d9a76ac9371da9 0x251400780130012) (w 0x36060098d809dcf 0x1992774c16906f5 0x540df4eeb89d6 0xbcc1ff4eed8022)) (q (w 0x3bc627586609ddf 0x3bce1c5820907f9 0xf2c1e680650531 0x1a36296868c9deb) (w 0x180277bc6431229 0x1c4c3cd4ef988b2 0x1a161a383350d0a 0x1c4e23480ed00a1))))) (q (q (q (q (w 0x7ec0fb81150326 0x17643504efb829a 0xbd447445dd8bba 0xa1c19042f5962a) (w 0x2c56185840a8643 0x28861f485991441 0x3bf61da83bd1d85 0x102a77fc0bf169d)) (q (w 0x10fc2614f018622 0x161a21fc1bb019a 0x4b40bd409f813e 0x6c405281ea9e07) (w 0x1e063c0862c9e0b 0x1d0a437c3e510dd 0x2ef22cdc59d0b36 0x5641be4bbd8aaa))) (q (q (w 0x8c12c4f0784d2 0xe3c1c386c084b3 0x3c2e04381d69e13 0x2ada786c1b51355) (w 0x2fc0fc4ab7817a 0x3c4615082e49e1f 0x19ba789c5910b6d 0x98c1734d8b9b16)) (q (w 0x6dc5af4f15819e 0x3c662bd86a49e2f 0x199263ac6f718e9 0x13a42e24f1b89f2) (w 0x17042d18dce9e3b 0x26b45c58f1f8b8a 0x5340da81f29e43 0x3c9604d82e69e47)))) (q (q (q (w 0xfac793c3b10811 0x3cae38482989e53 0x3cb61e78a1f03dd 0x2992789c4d71e25) (w 0x1712797c253027a 0x5243584f319b9e 0x3cd626d8b8a9e67 0x40c00f8453159d)) (q (w 0x1ab424880570a42 0x7ac0f485b50b6e 0x1d943d781c7038a 0x1c9c39086e70d8a) (w 0xf8c0cf859f079a 0x6c42c88c7e80af 0x3cde5c585c08923 0x339a79cc02f1a29))) (q (q (w 0x144c3444f3b8b26 0x1c0638086ba8d13 0x20b26f2cde51391 0x373c2e3482d8cea) (w 0x32142b885c09e7b 0x3cfe29781e08ae3 0x17042e185731b9d 0x1cb43908b089e83)) (q (w 0x2f2e5e586629e87 0x10da7a2c47b0981 0x3d1e3318aad094a 0x3baa7a4cd130ccd) (w 0x9541b44f4b863a 0x51c7994255871e 0x3d361d984089e67 0x17127a7c5910d59)))))) (q (q (q (q (q (w 0x16942bb4f518aee 0x172a7a9c5c30b8a 0x19ca39bc6bb0e6e 0x1e6c2e5866f0d12) (w 0x13e42e146898ee2 0x3d1e2958f468f37 0x32b27aac4e70cc9 0x18d633186650c6a)) (q (w 0x18d4656c4f11bd1 0xf2c08783429bd3 0x4f44bf4343879e 0x3d6604880fa9eaf) (w 0x34cc1bc8e051ba5 0xd5c6004dd384ca 0x27141e64dd79bae 0x1cb44b9872112fe))) (q (q (w 0x2fd24e2c1b107fe 0x13dc3324bf5851e 0xd641bc44f78c0a 0x1dc240460586a6) (w 0x3d7612d8e069eb7 0x3e27afc5770b81 0x2dbc7824f61830a 0x2de432f4f638b22)) (q (w 0x180c1868bea96f3 0x19dc4144f658752 0xcda7b4c8251ecf 0x164449847118e22) (w 0xbc457b4f6b92d2 0x3bae3038eea95ef 0xea7b6c97503d5 0x94c1668f6f85ce)))) (q (q (q (w 0x1c42166c2eb0136 0x1992087c22b021e 0xbe420047118c1a 0x65a7b9c3891ee3) (w 0xaec6f04f758522 0x33c1744f778586 0x11be23780509ef3 0x366c3e884cd0fb5)) (q (w 0x190c320891a9b37 0x2dc60d08b709ef7 0x16e42c884cf1225 0xc6c3324f7d8b6a) (w 0xb927bfc4eb0c1a 0x33bc3f54f818602 0x2c643f74cef95c2 0x3c7604b1995c2))) (q (q (w 0x1ad436c4ec184a2 0x164c5b84f838296 0x36064a68d8096e3 0x3e16321863d1239) (w 0x1f4a7c3c22f06f1 0x13f27c4c7e10b22 0x190c01d4f8b893e 0x37c66f8884c9f1b)) (q (w 0x3e3e41183e912c5 0x3e4641181a11259 0x1cb41e782cb07fd 0x3e4e37689730e46) (w 0x3e5648981a71031 0x340a7cbc2611c0d 0x3e4c4e482d105aa 0x1a5a7c9c3db0362))))) (q (q (q (q (w 0x23127ccc5d50ba2 0x180c3534f9b8c86 0x1ab42478c389f3b 0x10642f94c398d52) (w 0xc547ac4f9f883e 0x1bbc1678a109eb3 0x3da508c1ed152e 0x4c7714fa1809a)) (q (w 0x1c0df4ee38012 0x6c44514fa3800a 0x3e9e04981d89f4b 0x3e1a7d4c1350321) (w 0x18344f74f878466 0x106413543bd877a 0x52a7d5c41f0016 0xc6c775414b8db2))) (q (q (w 0x3bae04380f88db3 0x1efa7d6c15310c9 0x1d727d7c21d044a 0x14cc0c94fb1829e) (w 0xe3473e4fb38a56 0x4dc0cd4fb59332 0x2400987849f6f 0x6dc5da4fb9801e)) (q (w 0x24009876c976b 0x87440c4fbb801e 0x3efe32088e69f7b 0x197a7e0c2051025) (w 0x18ec4744fc38586 0xad615a8ec09f8b 0x7aa7e3c2051021 0xeec4f74fc9833e)))) (q (q (q (w 0x20ec78287d09f97 0x2bc1028ec69f9b 0x231c489883d1036 0x164c5098d209f9f) (w 0x81410787be9fa3 0x3f3e6908fce9fa7 0x2132366c6cd1099 0x1f027eac8d71392)) (q (w 0x20ca691cfd31a46 0x20427ebc8c5015e 0x3f667638fcf9f9e 0x1db27edcf850075) (w 0x18ec49d4fdd8c76 0x20727f0c9151fbf 0x83c7b14fe38402 0x41c28a86849ec7))) (q (q (w 0x1e9462a884f0d5a 0x1c8c53487b1038a 0x80469086ed0dca 0x23a228ac3e3014a) (w 0x1fba7f2c8010446 0x1f927f3c2110416 0x21a27f4c2110446 0x3fae009800f0012)) (q (w 0x3fb610582050fc5 0x3fb43f282171011 0x3eee4a48fba9fdf 0x3fc63fa85591241) (w 0x23527f5c9291fd5 0x15643de4ff38ab2 0x16dc7f884cf0fbe 0x1f5c7714ff58b6a))))))) (q (q (q (q (q (q (w 0x1f8c11087be9fef 0x15644b44ed99db2 0x3f5c7e74ff9900e 0x3fcc3f64fcf9066) (w 0x3fee2cf88269fe7 0x16e42da85911c6d 0x3fd42c88ff89ffb 0xc4418e8fba9fff)) (q (w 0x3fee7fd8968a003 0x3e127ffcfff1ff9 0x190c40c5003863a 0x401e18b8dc6a00b) (w 0x4026489863b1259 0x402e10782210fc9 0x402c3e0820b0f79 0x403e1d28a0ca01b))) (q (q (w 0x40463fa82171031 0x404e40082171045 0x25fa80ac6051c0d 0x36a80bc59116de) (w 0xc442024d599ab2 0x406e1f58d80a033 0x40761f683eb1fd5 0x405e46290171225)) (q (w 0xdf42a580371a61 0x7a40578d78a03f 0x12446d0502183da 0x3df2811cff31ff2) (w 0x3ffc7c489331b42 0x3f544994f7d9fea 0x2a44d08f7c9f13 0x248c7f890169343)))) (q (q (q (w 0x40627ffc6431fab 0x3f0c203501987da 0x6c449950258626 0x11b42a4502791ae) (w 0x1f225c3c053170e 0x7a405287d30362 0x10c42bf502983da 0x58c0b58234a057)) (q (w 0x190c80b8922a05b 0x3e143018c530a9a 0x107c65750178416 0x180c6158b0b18a6) (w 0x12442638a2a9857 0x8bc51288690836 0x2dc191502f90b2 0x30ac817847f1642))) (q (q (w 0x2aac1058ea7202e 0xea41648beb07e6 0x40c605b8b20a02f 0x4f41f98033202d) (w 0xcf41a989b6a02f 0x259280bd017023a 0x15646d08d9f109e 0x40ce2da8ff31ff2)) (q (w 0x131c0f690231725 0x2e4e5908a2b0136 0x2fac7ff902f08fe 0x5ac0b182c906f2) (w 0x5bc105813d202e 0x3a441e98f4e86f3 0x321c20788831fd6 0x3a4455890329d23))))) (q (q (q (q (w 0x1c8c53487b10ebe 0x2bc0f686ed12e6 0x5bc2d789a11faa 0x18845c949a18416) (w 0x16447f54b939a9e 0x14dc309879d1106 0x131c2c58a7f0876 0x5d42dc85b5024e)) (q (w 0x1bbc4b986dd0ebe 0x18c459a4537827a 0x22644a88e7b098e 0x5bc2a685592046) (w 0x14dc814479d8416 0x14de09e820b0592 0x2a94309861d09c5 0x14dc18e8f4b1c86))) (q (q (w 0x5bc4d08b930f3a 0x14de347813d0416 0x14dc7ff8b9312e1 0xde41c0839f06e6) (w 0x82c0b782c902d6 0x21421bcd017027a 0x19044bc453787da 0xdd430284088c3b)) (q (w 0xde41b8811d067a 0x39043018cda86e3 0x407a1bcc3a906a6 0x196c01b8ba3187e) (w 0x39b460f8e5f1aaa 0xc7406d83570672 0xb241bc8c990626 0xea41bd837d1556)))) (q (q (q (w 0x17bc092854a86f3 0x152a347ccdb067a 0x307c2f785610a16 0xdf41ab83391cda) (w 0x375c34783a906f6 0xdec1be8aab06f2 0x39b466d43798752 0x133c3ee468f8752)) (q (w 0x3f34489479d923e 0x1da43798643118a 0x82c0b788519efa 0x2e7c2228d2a9727) (w 0x375e1bd8339187f 0x375c19e8125173d 0x35145754dd786f6 0xdc19e8ba3049e))) (q (q (w 0x375c13680070016 0xdec1bc82c91726 0x152a5c9c37106fa 0xcf481281250f12) (w 0x101c721835301b6 0xdf41bc8b93063a 0xf425c9c37106f6 0x1b1c7ec8fcf03ce)) (q (w 0x18a43b482950de6 0x268424085b9190e 0x2e7c26384fd0bd6 0x18c455286630cbe) (w 0x10d421880db0626 0x151422f854d0afe 0x3409283270a96 0xe7c2d78ca306fe)))))) (q (q (q (q (q (w 0x82c1b883791726 0x148c57549a182de 0x11146af8ba30a92 0x375e52e85df173e) (w 0x1c5928d450a15 0xb244288dd704da 0x3dc03b862890a3 0xa7c318865f0bda)) (q (w 0xc74721800f0112 0x10dc284854a8113 0x198c32f84f10f12 0x22411780130c62) (w 0xe7c13484f7170e 0x22618e8e4314ba 0x9b455286310011 0x214418e8e430112))) (q (q (w 0xdc41bc82c91342 0x2e4c1cf816f0416 0x24c47b187de853f 0x3e12428c8d512d2) (w 0x264c51549a1853e 0x152463885230c42 0x26845cf84451abe 0xdc41bc85af0bbe)) (q (w 0xb244b8829f02de 0x11fc385429f853e 0x31c464789b486e3 0x1c2e2ef84451abe) (w 0x264e651826914b1 0x328c6b28ea51aa9 0x2e1e1238f969343 0x25744ac86770d55)))) (q (q (q (w 0x21443b087b10c82 0x2e0c263862b0b72 0x381c1428cdb0cca 0x2efc5c382470416) (w 0xe9418c840707a6 0xb245c38971053e 0x18725c9c29f074a 0x91c703828518a6)) (q (w 0x2e4c2a683a5170e 0xa160b785af053e 0x2e1a14fc2c912e1 0x11142a4461d874a) (w 0x31c631e89609727 0x3c12880091d29 0x3f5c0d8891299b7 0x39ee0f681e9015e))) (q (q (w 0x15142a5845f0afd 0x26ee20d89ba9d23 0x231a74ac4451642 0xa146f14da39b46) (w 0x103c1d28e0a9bc7 0x19044224ea5985a 0xa144218c2b1e97 0x30ae1428df51bc6)) (q (w 0x31d43bd842114a1 0xf841ef839d0d82 0x1ab435486970d36 0x1d843b187b11316) (w 0x21044158df10b6a 0x212456b8559109a 0xa14615884b1066 0x3a943e0439d8c8e))))) (q (q (q (q (w 0x5bc1ce8fef2016 0xa161428df5050a 0xe7679483ed1f75 0x24009822f07e5) (w 0xfb4007825101b6 0xfac7f744219e52 0xaec3de8bbf1d7e 0x3b8a615c409081a)) (q (w 0x83c7e987d71e52 0x3a9629b84049bc7 0x1da2771c361136d 0x30ac2da837918f6) (w 0x1fdc2c88f630362 0xde614287ed100e 0x26c4ddc9bb0989 0x15d42f781ed2042))) (q (q (w 0x307c35186f3027a 0xd84302876906f6 0x2ac41fa85b506a6 0x26dc20684210576) (w 0x2e1c1bc8aab0b5e 0x30ae1a98e8a8aeb 0x103421082bb1f72 0xde42ba8205136e)) (q (w 0x1ef21bccb871556 0x1fdc7b18421985a 0x27da2bac7ed100e 0x220c6c083d30b22) (w 0x3ca420483ed203a 0x3f360548fd89f2f 0x20447e7c1a1118d 0xdf46eb8fcc9faf)))) (q (q (q (w 0x1da43799029027a 0x21447cb8ab10b6a 0xde45c385af0592 0x1022428c2850aea) (w 0x21447e98de307da 0x2e1c1428575185a 0x214631e88008aeb 0x3e5e7948f971cf9)) (q (w 0xaec7cb8c2b07e9 0xa144288409081a 0xe7631e839c9857 0x10241ce863d1045) (w 0x15d44288c2b040a 0xde65c3828506f2 0x16da2bac60318a5 0x25cc3d8875f1872))) (q (q (w 0x16441078f050dda 0x153c2aa84211857 0x200c40287f70cee 0x1fec3f887ed100e) (w 0x57470d44218c8e 0x314e2a68f291c0e 0x209c498819f0a29 0x14564b488d50fbe)) (q (w 0x23c448b886300ad 0xc9c4918819118a 0x574745837d1bae 0x30b46298d230c86) (w 0x15d414282c90842 0x10865c383790a9a 0x1022629c28510a2 0x2a721cecb87073a)))))))))) (q (q (q (q (q (w 0x3a2c2a281950a52 0x314c1ce8a9d82ba 0xde621083790a9a 0xa141cec6410ffd) (w 0x2aac6008e068843 0x1f647b1892a9803 0x314e32088cf12ba 0xdf401b81251aa9)) (q (w 0x57474585490a8a 0x10841648c530a9a 0xde42104c5386f2 0x91418b8ae48843) (w 0x38fc5f54ae5848e 0x386e7948bbf1baf 0x2b945f58b571bad 0xde416484211c36))) (q (q (w 0x2e1c737837998a6 0x2b962b78cc68843 0x134c1e780690969 0x2e8461785050aaa) (w 0x20f461d85b71dba 0x211c61687c11a46 0x18f43638a190eca 0x1ee43d787b70c86)) (q (w 0x2b944258ad71136 0x1084404859f07c6 0x210414287e51092 0x3d2c1bc8833109a) (w 0x1554615437986f2 0x1fec3fb8f630a9e 0x201433b87e50fe2 0x321c3de8647050a)))) (q (q (q (w 0xe941cf8ebf0fda 0xa141d388071006 0xe9c42883790752 0x226a210c28506f2) (w 0x198c40184c713f2 0xf8c42883130c62 0x10847f687e30b3e 0x1f943f68807100a)) (q (w 0xe9c1d483a51d7e 0xa161428379073e 0xde65cc897f1035 0x274a210c81f1f71) (w 0x21460028e47037a 0x3924685833d1dd1 0x180c0b4868e95cb 0x106c23f8f868d1f))) (q (q (w 0x148c092850a96af 0x30ae2228b9f0a92 0x2064491884f1225 0x1ec432188c5123e) (w 0x1d7c3b086c71432 0xdec6158ff50ed2 0x2b945588ed902d2 0x1a3e2d782850d1e)) (q (w 0x342c20683191bad 0x9b45b9885095cb 0x2b9c0b4837d1bae 0x1a3c14282c915ca) (w 0x21460db8a468d1f 0x3e12572cb030545 0xa140b4837b1856 0x1a3c16489710d1e))))) (q (q (q (q (w 0x3e1c1348d6c8d1f 0x2c0e0598bb895cf 0x3b925b9c1651881 0xa1472a8bb99b6a) (w 0x391c52c468f8d1e 0x2e1c0288a3e9857 0x359419e8355084a 0x39541bd8e471f0e)) (q (w 0x5540fb81fb00e6 0x1cc72a8a5886ab 0xd5471481f703f6 0xa14164868f02aa) (w 0x1a3e321892286ab 0x28fe1898fc30815 0x1cc06b8c6f14b1 0x1c1368d989877))) (q (q (w 0x3ec234805298a7 0x213c4984cc781ee 0x36d63af8f7c9adb 0x7da53dc3ed14f5) (w 0x39240b48993036e 0x7dc61d81fa9c37 0x38fe6528c3b82d2 0x7ea772c2850592)) (q (w 0x314e0b48c531aca 0xe9414282c91dca 0x2a541204ee586aa 0x3662774c15f06e6) (w 0x3ba45dc80898112 0x2b0c1608cc70166 0xe941d483a71c36 0xa142078b7306aa)))) (w 0xb246298ee5063a 0x3ba61428355074a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(29,1425454),(31,75264229494205337832972438),(32,14564114486),(37,7969898747490334834823),(43,20771215915279992755492794126762762269),(44,309514329630174497402702397472),(51,703177750375228977241928114187),(63,13872514559911175979096),(65,16616688715103144019930474951534026758),(68,2765620475204882395665287452079447413921833105),(70,7121222421509420777611),(79,27808651491857247890653210),(81,37783396492999085485949016),(84,927828394320977935),(88,1582191371073917348503010435743750),(108,927837191354318991),(109,1026919683100868776),(113,1085463729074946190),(114,132506721845329),(135,282270278373146871828672757766),(137,66498742214450520209424524),(165,14462490561363849658374),(185,72846340947976033335353538),(187,113261912318006),(212,123615100291544634567647238),(214,11806479223652350337056),(220,10604478619),(221,8412728724089973891266),(234,8154433764214355206280),(242,37783211921949166198521888),(279,873790146729820294),(280,873792345753075846),(281,873796743799586950),(282,124804368777350),(286,14905419600110310195234),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(296,107214464712872),(298,11437526291494759424041),(300,10847144907794660253719),(309,8523413684433464967302),(310,1035923583082487942),(311,1035927981128999046),(318,13652184952592550117426),(322,869295344000442415),(329,70124486732194071539032209),(332,1342097980676988938),(335,16108011567),(337,95669055742090),(342,212523165492200682788326650029407069528578917757329434),(346,1026919682966642856),(358,3288653839),(378,8855301942176215605295),(382,2271877479334687806636249575604240),(400,8855301948225745174700),(401,8855306451275415355536),(409,100067235717174),(410,11289920813158069854226),(411,11289920815357093109778),(413,101716839293074),(414,12081062034),(415,12215279762),(417,52174511276858908223245567086349860904),(418,13651613000388079149138),(420,8412634140800210690201),(421,6715331001493094449206),(423,126034796609696959604080660),(426,869295895433977903),(440,113812742217867),(444,10552240204141474078742),(457,11806208973589042167833),(462,126454038126616),(478,136905372278937),(481,1116998273120780440),(483,1116994424628682904),(504,12886450332),(505,1121502422369714342),(519,132504104698001),(528,810742502202245148),(529,14794739153262386675778),(543,564568667813838571134732460167),(550,1035941177416278150),(552,5050916748228279694518374927654944),(560,8597218685024296616130),(563,70428415436174596618125454),(567,1049431081818857606),(568,65289669010057027776749704),(570,8892398121999117525186),(572,1486230763086635018),(576,113263389532298),(584,309514329630138465305336471574),(601,86441553675610017862246425),(602,30226244894692669982834698),(616,8265069165717538734161),(625,132505044336841),(635,1085494517279621265),(645,14228807826),(650,614065412905716362652573622303),(653,123708346933398),(667,8412584596254762442891),(686,297135835857880420980431011864),(696,9187564041576979857602),(698,9187564043225643098295),(699,9187505493132019597506),(702,9187505488733100589209),(717,123315045737123898500644930),(724,15034196124),(725,12987016787981636993041),(728,87421510426766),(729,12987070831177367224400),(741,23757373539),(742,1884387),(743,125903880405126),(750,16711983320),(760,15235342503),(768,13282160193960348811304),(770,103916131229862),(775,1117024664621465768),(776,1080981022584717456),(777,1117020816129196200),(778,1117024664621220008),(782,127006546518185),(790,1639371844329504812),(793,1017927328997957805),(794,616566985757421333402327842989),(795,131957301805228),(802,8892398111550401233038),(810,931027628072796158036596424736),(831,118761216139399),(834,36272091640008663909163026),(835,13724936101522781667380),(836,1010270902270517682980363075634),(838,16645005529),(839,13825441839),(840,16443408564),(856,14351864145614343323654),(857,1715937986266988600),(858,14499438098204019736582),(859,10671571097),(860,14647012050793696149510),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,309521584070576447955929595929),(866,3514655),(867,3547451),(868,3121523),(870,1008893188419584033),(871,6494033123002691993736),(873,792729752825897095),(875,3350805),(876,1085494517682217105),(878,3449113),(879,3514649),(880,3547417),(882,3416349),(883,3514653),(884,3547421),(885,3121439),(888,136905573728409),(889,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(893,14499591248083033849922),(894,1783487031935615022),(895,96217939001483),(896,10884029392041627942946),(900,3350827),(901,1117024664487215311),(902,3186995),(904,1121528812326486185),(905,941344690694856838),(906,1765472633426133038),(907,3383607),(909,3449143),(911,3547447),(912,3383611),(913,3416379),(916,1711498158918041660),(917,80273610948675),(922,3547457),(923,30831298194872739230449698),(924,936862535235526815),(925,1837530227464060974),(926,14647165200672710262850),(927,3219811),(928,14942313105852063088706),(929,15052993570294320398402),(930,10671538203),(931,2711851),(932,9039931532844889342146),(933,118761350357193),(935,10671562894),(936,2842945),(937,2842911),(939,3514715),(942,711649014735487006),(946,3514721),(947,1035908187906162790),(949,80273610948722),(950,1080944184179867760),(951,100067437764751),(953,3383655),(954,111832427540413526741770338),(956,13318999627365622546498),(958,114852565094406981989965883),(959,29319808829436374502596625),(960,1819515829424324652),(962,702641815480746012),(963,1116972981198831736),(964,136355079839911),(965,3579064710499651502097),(966,123708951339206),(967,87421711728787),(968,3416435),(969,3449203),(973,132506252443793),(974,927820695726727249),(977,1121515068766748853),(978,11585118278274758623261),(981,596758433233301074223644803097),(982,16711803081),(984,3416445),(985,11806208973589243494429),(989,3383667),(993,1085489020191482032),(994,936862535503929483),(1011,684627416971264024),(1029,2454431560583041301546289728946210),(1046,1666466566462398514),(1047,95668115660830),(1063,940939013525403965817992208413),(1064,113810125070475),(1066,819735405792378934),(1068,80273610948666),(1070,864771402066083904),(1071,1035943925054292115),(1072,1562766664964194318),(1074,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1079,123617277192009961460531234),(1081,8117274542246028501131),(1083,990879339733221515),(1085,106114684657821),(1087,127007485771859),(1089,98967590600828),(1091,1040446976536535187),(1094,16926990841650492131713038),(1095,596757225045801650684908077250),(1096,74960522092585459152912536),(1097,309521584070535900715876286496),(1098,932325396946477102),(1099,1121528813870399686),(1100,14497210569),(1101,14020088512500852293692),(1150,5050916748228279694518374927663136),(1205,15436726385),(1206,126453434687504),(1207,1026942225639678146),(1208,16108011694),(1209,3383583),(1210,2629919),(1211,1445673074652561430),(1212,9150621011629736509529),(1213,594278926414552331282430550159),(1214,9150666047626010296409),(1215,10551947470165694996502),(1216,36574286124867380446691360),(1217,113813211979918),(1218,113813212225681),(1219,1950155949793017888),(1220,1292568830941724704),(1221,3449209),(1222,3088705),(1223,36574286156377732283760672),(1224,1008859099196284955),(1225,1040432129304051850),(1226,1026940025743884441),(1227,114363101986891),(1228,819754099772031030),(1229,36574286124865180886564896),(1230,126450682552347),(1231,2892063),(1232,69520909405721580576882834),(1233,3088695),(1234,936862532081139847),(1235,2892091),(1236,8855148803293056737310),(1237,87421510426771),(1238,123708816728209),(1239,132505111470256),(1240,8486326530506415587462),(1241,100617260548153),(1242,74962256293719262832951494),(1243,136902151209143),(1244,1040456872140914830),(1245,8412692695292820635790),(1246,8412670175645416308881),(1247,1080949679992873053),(1248,87421711704206),(1249,8855139778499468304443),(1250,3732416480631746550397719739105311),(1251,1026932878515314823),(1252,10551947470165694996494),(1253,86441775180659589822799886),(1254,1008911880251637793),(1255,932354533937168400),(1256,282280554095039643588122443794),(1257,100615985512590),(1258,11437526296992653131814),(1259,36573843362462369216593952),(1260,11806479192865622130736),(1261,1085495067303862445),(1262,109962371203209),(1263,14027399318),(1264,72846193301955953345216706),(1265,72846267160992591470190726),(1266,10551974489564368805902),(1267,2629947),(1268,1085497268139466959),(1269,2028478672963555933725056765018140),(1270,1044962122311065775),(1271,136904768422041),(1272,19647258394216945615552526),(1273,297140974714950986839901093940),(1274,123709018415257),(1275,309521584070576447957808676896),(1276,1715924790516776992),(1277,132506252411087),(1278,1026942225639629000),(1279,113811198828698),(1280,1013397337601638536),(1281,932356186829086859),(1282,8412728728488557273282),(1283,905310946544746632),(1284,2892097),(1285,1445708812874547232),(1286,132504104665257),(1287,132506252411081),(1288,160949132097927575430135726094),(1289,1292586425543950368),(1290,3121473),(1291,309521584070549411513952895005),(1292,3383643),(1293,1589821252104241226),(1294,2842939),(1295,2580767),(1296,37783211917454912755327005),(1297,29319845686888028321480733),(1298,80273610948732),(1299,716158662817660986),(1300,106115221586076),(1301,127007553347786),(1302,15101296793),(1303,131957301846209),(1304,29319845722916825407553568),(1305,8264857495984155508782),(1306,64080595611984007657504902),(1307,36574286084320138514333728),(1308,309519768837001462063827255318),(1309,1292563332980850710),(1310,2547999),(1311,132506721984685),(1312,106115489980589),(1313,1040432131183337622),(1314,9150593972441799458873),(1315,113810125045899),(1316,69823878667341090608521391),(1317,932341891634380959),(1318,14315123807345938333762),(1319,131955221053470),(1320,1621353595046060072),(1321,113262583488576),(1322,131955221332032),(1323,7084265876919165763648),(1324,824241204979908742),(1325,788217356300238987),(1326,1597590),(1327,932341340804694166),(1328,1085473625686343855),(1329,18136064262251954405949466),(1330,18136064257745605194104854),(1331,716155913233113112),(1332,3416411),(1333,127007553347726),(1334,1013424823445880910),(1335,869292043183980590),(1336,1085494517078286505),(1337,113810125045905),(1338,136905573990457),(1339,123708951339150),(1340,1013423729370587295),(1341,132504104575133),(1342,954867036932235413),(1343,62871780463815627174445190),(1344,68917073707744516361486534),(1345,1044962120432017583),(1346,16108011715),(1347,596758433233301074223644999712),(1348,1040432130981970062),(1349,126457662914590),(1350,85766269542459),(1351,85769557909565),(1352,113262583087151),(1353,113262583988288),(1354,15503745190),(1355,19647110820264355939139598),(1356,114363102478351),(1357,121508115734677),(1358,972878686863982745),(1359,8892199937223676985390),(1360,118761551216787),(1361,14295441555),(1362,74962293209726508034556072),(1363,16443138194),(1364,1035914786183626779),(1365,16711983288),(1366,132505715417264),(1367,72543814295617704243101838),(1368,15033663581),(1369,131957301846188),(1370,1080987070167130256),(1371,1040445877024596103),(1372,11806208971939372072977),(1373,1116998273120780461),(1374,7084382987553988771984),(1375,14497112214),(1376,114363101986955),(1377,103916265373852),(1378,3121529),(1379,37783396497499936804012088),(1380,896312544523829383),(1381,1445688469694595098),(1382,19647258443769736931311642),(1383,2028448957264014187361744988487686),(1384,1026942225236975816),(1385,13872496542212319518776),(1386,13872496542762679066649),(1387,1116979576859156510),(1388,55617118538808251510825103),(1389,977373487780929670),(1390,13651153631026661179442),(1391,571996609764109550677930729494),(1392,1116976274834137143),(1393,1445688469694529562),(1394,95669055742111),(1395,69822624248208381566926986),(1396,819690870202114073),(1397,8892357580805304344770),(1398,3121467),(1399,113810125013127),(1400,14020088509751603503133),(1401,75264524646614667106132162),(1402,8264857500385557954656),(1403,96718529974000387191210001),(1404,1589837195895308344),(1405,96216797241383),(1406,7084261359569871495198),(1407,1116999922856960055),(1408,13651108582383788974135),(1409,111611101716619),(1410,103915594293390),(1411,96218677321870),(1412,11585073225236054728730),(1413,1121528813870244045),(1414,113257818792014),(1415,1085491220020134095),(1416,114363102503110),(1417,8006823787225169404044),(1418,106115489980561),(1419,1589806406348177440),(1420,1116998270905163831),(1421,8412728722990328021142),(1422,123708951306390),(1423,8412728721340859244694),(1424,127007486197902),(1425,7084252354570109820987),(1426,14094229639),(1427,8412710712439907877058),(1428,936862535503962271),(1429,1085495067505270953),(1430,14496882823),(1431,14094508182),(1432,8855301946026721869968),(1433,123709353934998),(1434,74962293209726508034818248),(1435,1026944424662892738),(1436,29319845736440270149992480),(1437,115462613680263),(1438,116008946983050),(1439,972863291822096522),(1440,8412728719691189076118),(1441,716156463526002742),(1442,75264487744119319828267208),(1443,75264635363109006095352008),(1444,96218408665227),(1445,932356186829086879),(1446,1085491219147604166),(1447,1085463728873414798),(1448,12953493680),(1449,1855551773201891388),(1450,515043509754858294182025461899),(1451,7637866378407462453382),(1452,123709555384470),(1453,8892357587952331268290),(1454,136904768684244),(1455,87421510361227),(1456,15101264077),(1457,100617260679225),(1458,87421577486478),(1459,10671513742),(1460,12953518253),(1461,15101141148),(1462,113810125013131),(1463,1292586425544015904),(1464,29319808829410534100279318),(1465,100615985438855),(1466,27808651491856696322809878),(1467,123709823754385),(1468,75264524646614665025487024),(1469,136904298872982),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,8486322025257252274310),(1473,1085497268139204777),(1474,7674741834561635860620),(1475,127005942538409),(1476,1121528813870252208),(1477,8412728726838417309849),(1478,132505110650929),(1479,7626978365443625745080110658355225),(1480,127558852821199),(1481,127008090218646),(1482,29319698112917294823981070),(1483,132505111232683),(1484,10551803340134145040406),(1485,5756068777307792465944),(1486,62871522110316104501043340),(1487,127007687565462),(1488,12765709902292852490266),(1489,62871780463815627778539664),(1490,114363102093451),(1491,29319845736440270149648410),(1492,1562812850090295378),(1493,900821639964467334),(1494,23576857725373137717116934),(1495,936862535235395729),(1496,972886384183664778),(1497,118761551290515),(1498,716158662482206859),(1499,29319698112917294823981078),(1500,100615985447057),(1501,1085494518957400233),(1502,12987052816778052313120),(1503,106115221495953),(1504,1035925232752582790),(1505,113812742332555),(1506,6789090952341408063623),(1507,309517654212968340240143351840),(1508,309517654397557380915957006361),(1509,106394364519677170971017248),(1510,1589839395724034140),(1511,37782510927659966457446429),(1512,1950076232918024206),(1513,14497235079),(1514,113813011087441),(1515,1693455172837998696),(1516,10470252679),(1517,932356183674699911),(1518,128106058088617),(1519,8486475166888452751554),(1520,29319845686869884500393998),(1521,75264635363109006095425736),(1522,136904298954960),(1523,123709823778905),(1524,14094090329),(1525,8486331036855090659496),(1526,940907276197746886020248076348),(1527,130307229155533),(1528,950360688727310483),(1529,7084346957107501006992),(1530,1040455771153162409),(1531,309521584070549411513952870417),(1532,1040455772629557383),(1533,1121530463808970968),(1534,1715924790516842528),(1535,7674534665130284777607),(1536,9187559539074112348340),(1537,12765561280205473407007),(1538,74961665912330613857763511),(1539,123709823770769),(1540,127008090218519),(1541,1697892797673570336),(1542,106114683740217),(1543,15101239504),(1544,132506990280809),(1545,127008090243279),(1546,1418702609883824188),(1547,1121528814205984976),(1548,10671538315),(1549,130305081344173),(1550,10551893412126692425745),(1551,1121530462130938039),(1552,96218408804491),(1553,123709555384477),(1554,100615380738099),(1555,1085497268072095913),(1556,828762948696940713),(1557,6789226060330094944394),(1558,132504104665233),(1559,4612208486017445355549),(1560,7379494858986439647366),(1561,14564352146),(1562,7158129430352400441490),(1563,277331515718236839119298248748),(1564,63140865388219903148654454255768895554),(1565,8523220016453804753030),(1566,2271889873848535090615370251567138),(1567,127007485771922),(1568,87421241925767),(1569,127008090218643),(1570,32946106614362808659296262),(1571,12953518141),(1572,106114684625049),(1573,15101296853),(1574,14496743507),(1575,136903694680181),(1576,114857140314784724117061689),(1577,1035928531287474335),(1578,12765709898993713274909),(1579,29319845722916825407619104),(1580,118761349963929),(1581,13872496542763148582935),(1582,3039579),(1583,35063091961364546388115530),(1584,66498742345067553988214924),(1585,14094033031),(1586,132506990542953),(1587,106114214731921),(1588,1044962120431968425),(1589,11806353092076122865689),(1590,11806461196059701379097),(1591,127007485812883),(1592,136355548954671),(1593,14497251526),(1594,277331515718200797126260490274),(1595,132506655146185),(1596,9150666051479267508390),(1597,1950141653927059482),(1598,127008089751687),(1599,29319845686869884500394006),(1600,7637780809464249835658),(1601,101167351947411),(1602,8892357587952868163778),(1603,106114483200145),(1604,1085492869623152834),(1605,1666456664482406482),(1606,1712329),(1607,15503917257),(1608,972861642084868232),(1609,247603725590029681966163705866),(1610,127008089825415),(1611,118760544657543),(1612,1121502422705299632),(1613,37782916796576829731733536),(1614,37782916796570231252451357),(1615,75264044999737504878420162),(1616,8560329705972183711912),(1617,100616455241874),(1618,127005875232903),(1619,1121523865061171369),(1620,136904701452438),(1621,100615985512595),(1622,8892357580805304238225),(1623,1121521666105114818),(1624,95669055742107),(1625,127008090022023),(1626,136902151110809),(1627,7121258450306439741580),(1628,1121523865866707160),(1629,9187564043226448634072),(1630,136905372664009),(1631,1044962122311000233),(1632,1026944424058912962),(1633,11806479192865622130720),(1634,8597223188622178967702),(1635,53198934853679317580349574),(1636,11806479192865622065184),(1637,1121521666038046921),(1638,1121528813869989969),(1639,16443408573),(1640,127007553347789),(1641,1080978273671422126),(1642,1080978273671397550),(1643,1121517817747218616),(1644,16443449524),(1645,1026919682631073959),(1646,1121523863249158325),(1647,100615985504398),(1648,113810125013137),(1649,1117024664621359281),(1650,111611974123661),(1651,12765561280206010277917),(1652,116009685147786),(1653,118761148563591),(1654,113261911916591),(1655,1116992773347090489),(1656,74960116147105199498666038),(1657,873792346357121158),(1658,309514329630138468605683433504),(1659,869290946491195534),(1660,14020088505352482938909),(1661,1026934524561440903),(1662,10671472775),(1663,4464548965583463874585),(1664,114859759342597481028821024),(1665,37781330205425513064038426),(1666,122407096840658888262115334),(1667,8412728729037172129949),(1668,68917073725758914401157277),(1669,106115221594269),(1670,13651153631026661310546),(1671,7121294492848293650486),(1672,990895282651816076),(1673,8597119583838369095820),(1674,1049465169229701254),(1675,7637771781922016583734),(1676,1040428282691272873),(1677,66498447057536491931697290),(1678,869296444452053046),(1679,7121240444704291709071),(1680,10551947455322220896270),(1681,711654512695975969),(1682,114363102011527),(1683,9150670557827942441133),(1684,19647258443765338347929626),(1685,116011765514386),(1686,873796744135131270),(1687,1026934526239301767),(1688,1035943376841785478),(1689,1040432681274695830),(1690,7158124910807975280774),(1691,113812541137055),(1692,87421308977242),(1693,164714113796514690470278985388312387207174),(1694,69519986919883712622649478),(1695,1040445324047597715),(1696,127007485845651),(1697,11806208973588706598929),(1698,117111881121927),(1699,67707557569739948162424879),(1700,10671571091),(1701,1040450824827379878),(1702,5866749245605387747352),(1703,127008761307302),(1704,8523422699330777702594),(1705,8523413689381267292294),(1706,8486326528305781686406),(1707,75264044963703209563013262),(1708,6789212565475876470904),(1709,72543814313632103021019278),(1710,11437499272096421175334),(1711,15369625702),(1712,127558852665510),(1713,596750272947444991838423187624),(1714,8486326528305781686415),(1715,1080926589241925649),(1716,9150593979586612215954),(1717,113808983597131),(1718,7708172398804647232075067671666717),(1719,37783396497499936803749944),(1720,1121528813870399654),(1721,68917073748277462763585693),(1722,68917073748281311054282909),(1723,1040445877024710791),(1724,927828395126538267),(1725,12987070831177165439005),(1726,11031450212346624032774),(1727,797233348962942992),(1728,98967590600818),(1729,8412584591307564245127),(1730,98967590600762),(1731,96217938993287),(1732,8412526042313250930856),(1733,1589834447854518322),(1734,14832787611),(1735,810742502202261534),(1736,864790096045736000),(1737,7084337941660231131200),(1738,7158151948349799022735),(1739,101716571013289),(1740,100616455315603),(1741,1080977169931051089),(1742,10469777501),(1743,9150287705671201398812),(1744,1116976276981891161),(1745,123155772055610),(1746,69520060742900351029821599),(1747,10671595667),(1748,1013422628717961364),(1749,788217355763310608),(1750,788217356300238983),(1751,824246152782233734),(1752,100617260753031),(1753,8412665669296540106899),(1754,124528509933192460718841888),(1755,9150233644883486842959),(1756,569488992394374353920775962668),(1757,68727597867098),(1758,123709555376284),(1759,53199082445646305766228104),(1760,11745353863),(1761,58337349292467098156687504),(1762,14832705692),(1763,136902151110825),(1764,7969939295830436675730),(1765,1040428282691043463),(1766,6457072074813548388382),(1767,8412728724089973784721),(1768,96768768532615),(1769,8523269561548874842287),(1770,129757808771242),(1771,8486331036855224877224),(1772,8265100726655300206736),(1773,12987016787981905813536),(1774,8892141388778314014750),(1775,7969898747490334834833),(1776,1121528814205984944),(1777,477896845173195353846318374943),(1778,708154901664426648692720926751),(1779,72846193360509896266252482),(1780,616566985757421325704538464401),(1781,8486475167988299972808),(1782,1117024664621359272),(1783,131957033476281),(1784,86867928915998),(1785,8892398124748299206850),(1786,131951998918686),(1787,1013423729169260689),(1788,1117024664621293736),(1789,5829855740962542395422),(1790,106115154444457),(1791,134704671383702),(1792,1121515067424563350),(1793,1103483076057931942),(1794,96768768655499),(1795,101167352152230),(1796,941344690761965702),(1797,7121294485151041167390),(1798,8892357587951592947865),(1799,8892344068353730928655),(1800,9187347845151808798750),(1801,128104850071694),(1802,58639359327890676726710406),(1803,136902151209113),(1804,896308694488260742),(1805,127005875232925),(1806,68916298863415429503811720),(1807,8892199938323725557814),(1808,7121262966551994310710),(1809,1013429225384230936),(1810,7969822201690302128264),(1811,69289822828910869351608530264234631194),(1812,87421443252359),(1813,132502896615566),(1814,824254949143756935),(1815,37783211921949165929889821),(1816,91819892392071),(1817,136904768495797),(1818,128106460790951),(1819,927820696397815889),(1820,111612242813070),(1821,114912791191690),(1822,851281496925184150),(1823,1040432130914771088),(1824,69520208325863988520140968),(1825,16175112368),(1826,8486475164689026433158),(1827,101167351849095),(1828,100615985537171),(1829,75264635363083714307678375),(1830,7084252339176946802713),(1831,7158129430351393734795),(1832,7158160953349493571718),(1833,8412728726838685819080),(1834,101167351980179),(1835,87421711663243),(1836,96217939026059),(1837,72543851184605551442641040),(1838,100615985512601),(1839,1121530463808970936),(1840,58639691477383589835980938),(1841,58639654547857848767987850),(1842,96217938968721),(1843,7637740263321761865758),(1844,936862533691826311),(1845,828762948898177171),(1846,9187523484988258820246),(1847,7121271967152904314910),(1848,114852565094406981989916701),(1849,824245603361079320),(1850,4624869764775942602002249773301894),(1851,8412584591307564245134),(1852,69520060747404500412448832),(1853,86445796872598936122286102),(1854,1116991675178483832),(1855,1040432681274695839),(1856,13087727775),(1857,824254949747802251),(1858,6715326496793754263686),(1859,96768768712870),(1860,1085473625417834557),(1861,101167352135833),(1862,1085495068780265643),(1863,8412728729038312980637),(1864,9150593983438795243670),(1865,124806650757288),(1866,8523422702080093708430),(1867,8412526040113757872262),(1868,16443400372),(1869,131949516464240),(1870,1116978477884440669),(1871,85770296508509),(1872,9150404784419448447030),(1873,616568195126043881590753001672),(1874,68915892990005414580166795),(1875,101167352135827),(1876,5829869268257387700254),(1877,1026942225169875094),(1878,1040432681274720431),(1879,1040437628540108969),(1880,136904768422068),(1881,1121523313761747113),(1882,8302007716804031750297),(1883,11437499272096421175318),(1884,1121521114201645228),(1885,69823878811473872615497922),(1886,716155913770188824),(1887,810742502202212376),(1888,1026919682631098536),(1889,927840490828922958),(1890,85765866643483),(1891,10552240204141474078734),(1892,1292596872448065586),(1893,1769667),(1894,1035908187906162735),(1895,8892141388229699272872),(1896,96768767647783),(1897,8412710711890152063111),(1898,1008905284121591904),(1899,47153494062834282639663137),(1900,702645114417979425),(1901,66498447197157976588845200),(1902,711654509138894875),(1903,702611573541429275),(1904,1008885483583037465),(1905,1121531010343166133),(1906,869295343060918319),(1907,1035926881885814886),(1908,1085473625350086703),(1909,7674552679528794251400),(1910,13087522971),(1911,11806425149670160719904),(1912,8892393620597305114769),(1913,11806208974138932191257),(1914,94911671369464737698267180),(1915,123159127523375),(1916,13282160193960348950568),(1917,65289705754904944868221062),(1918,9187406391946964574286),(1919,1085463728873529489),(1920,106115489964177),(1921,381162111102365694651421762979758390525960),(1923,1040432681274515591),(1924,123617129618052973334986786),(1925,6936682921528617214091),(1926,87421711753363),(1927,96217939001489),(1928,96768768458891),(1929,106390084321065885076029457),(1930,932345739992227975),(1931,87421711687819),(1932,1121530462734844057),(1933,1085495068646047889),(1934,123709555335313),(1935,8412728726287990104209),(1936,8412728714190879137937),(1937,716158662683549838),(1938,96768768655375),(1939,106115490029721),(1940,106115020071065),(1941,1841997539315113994),(1942,18136064199188363872485390),(1943,50478224155869445255217178),(1944,8412728726289198366865),(1945,117570471175457090184601610),(1946,68917073730263064254103705),(1947,8412728728487684751513),(1948,1049465169229701263),(1949,12765583798204147130397),(1950,68917073743777711762456721),(1951,8117544790661948219532),(1952,8412728728487013326993),(1953,11843327642267988451354),(1954,114363102503054),(1955,72846193342493847952310448),(1956,72846488431829688402452620),(1957,126454440779806),(1958,136902151209141),(1959,14020088509750865256508),(1960,9187505493131415617730),(1961,9187505493131415535773),(1962,1085495068646301872),(1963,10552217703737335218207),(1964,8892267487368790024334),(1965,113263389532303),(1966,828762948831142057),(1967,9187505493132220924098),(1968,65591900248762061748813964),(1969,309514329630174494103362068497),(1970,616566985941803192001534238888),(1971,702628070175957020),(1972,85770028097564),(1973,136347495702621),(1974,1445673074652561422),(1975,96768164479022),(1976,11806208971938969419793),(1977,11806208971389213605905),(1978,70427898814747242390536340),(1979,1121528813870096557),(1980,932341341542989959),(1981,15436726319),(1982,106394622638973023098249248),(1983,1121528812259319953),(1984,788225053955334286),(1985,163424406938721689829441093638),(1986,16107814959),(1987,7158165463545855164550),(1988,1288116363168317454),(1989,8265136755452319170704),(1990,1425487),(1991,1080949679992610877),(1992,1080949679992332315),(1993,37782289463144991374442527),(1994,927827290380263451),(1996,206716307021912),(1997,13824901167),(1998,1121528813870317752),(1999,15571148995),(2000,6494015106405159256204),(2001,10604470407),(2002,819705163584626715),(2003,8117490716677812420753),(2004,6789217056979600720008),(2005,127006680727726),(2006,62265546463902608049389646),(2007,702640713217089569),(2008,55314186107630342338822174),(2009,995412625906122888),(2010,74960116241692341310070841),(2011,7969952807728763314312),(2013,1080962878159519856),(2014,7600761173241754034209),(2015,126456722620463),(2016,7084252339176946802719),(2018,131954280882240),(2019,702614872076328991),(2020,10551803340134145040398),(2021,136904768495769),(2023,31887917817883),(2024,29319808793381737081315342),(2026,614080524773505860207122833430),(2027,85765799534619),(2029,16107815086),(2030,1080944184179867727),(2031,131956428505167),(2032,131956429406304),(2033,8264843959342521901073),(2034,8855301930079440609313),(2035,864774697848676383),(2036,711652310518341665),(2037,98967590600794),(2039,711654513232846881),(2040,9150512885652569923662),(2041,1116976276981882938),(2043,810742502202146832),(2044,1116976278793887833),(2045,1116978477548707933),(2046,106393072833217414472335392),(2048,7121253957702868148336),(2049,927847637989859375),(2050,113260167028764),(2051,136902151053457),(2052,16107815002),(2054,711652313672720417),(2055,132504104657065),(2056,7600761203479598972961),(2057,8855139800492855271457),(2058,103916198355110),(2060,869295894763380881),(2061,7121294487350735511666),(2062,869298643206905946),(2067,8321753115),(2068,10552186154348875866134),(2069,9150593986187239162008),(2070,124806851911818),(2072,1040445326933237899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc6298c6f1f09 0x3b9477481691772 0xa141648355074a 0xd560128712850b) (w 0xbd2389c0d11ccd 0x7c475442f58592 0x314e0ab8ebc83e3 0x5ca733c3172001)) (q (w 0xe8c73641738866 0x370e1258dc29cdb 0x3aca706c4251c19 0xedc75a4ea9848e) (w 0x3ad63068f649d67 0x332a552ce431549 0xd6471e4ccb885e 0x396e2918e5a9c7b))) (q (q (w 0x3bea61bc5d3186d 0x174c63a4ebd800e 0x15e102805698eb 0x37a231ac24d0c69) (w 0x10b421f4de9849a 0x2de67218b78887f 0x5ca0f8c11b03e1 0x10bc7064173884e)) (q (w 0x332e2328cca9c1b 0x37a2772ce431e8d 0x8145b84de9862a 0x2f3e10e8bce96e3) (w 0x3762774c2051fa1 0x127c3334dd9885a 0x57c1184efb894a 0xc46954f0582ca)))) (q (q (q (w 0x164c3df4c6398c6 0xc5c6fe4f478fa6 0x1d6436383cc9bfb 0x1cc72a8c2a9ecb) (w 0x30ae0b481f703f6 0x17e27cbc2ab0795 0x2b9a5d1cba30c42 0x3c5c4364ae79caa)) (q (w 0x3f0e0b28aee9f73 0x20427e6cb870645 0x17027e8c8c70b32 0x1efa79fc5a31e7e) (w 0x8046904fd3840e 0x1f744978825014a 0x2e6c3f24d219092 0x21340ff88289737))) (q (q (w 0x211c0ff88229fb3 0x3fd61f58ed49fdb 0x10127ffcb8b0b89 0x7fc7e9500187d6) (w 0x15cc6424fd39736 0x3ad43514c858b82 0x3ad61d4835306c2 0x2c4e2e28b131739)) (q (w 0x402e41081a71255 0x247280bc26518f1 0x25ae4b589570c7e 0x407e1328a951ba5) (w 0x2452810ca610075 0x248a811c9390c7e 0x16647b450258c7e 0x1aac6dd86af0d56))))) (q (q (q (q (w 0x29c31f87d89b77 0x40be31c8fba9ed3 0x3a4c524839f0811 0xbfc18290170bae) (w 0x1f547f1883e9493 0x38240cd4fe39a46 0x2d4476750338b8a 0x3b3e807803b061a)) (q (w 0xc1417f83eb1f75 0x290281ac40d0812 0x3fb44004a4187da 0x40de0ff881c9fdb) (w 0x10a620c84291809 0x3016703827f1bad 0x207281cc5911255 0xa541e74d9f9b3e))) (q (q (w 0x130281ec2e52077 0x233a16dcdd505b6 0x130281fc8d10c72 0x25ac5ab8dd5145e) (w 0x2fac6d882dd05b2 0x9fc1fa83531d4e 0x102420690150576 0x28be31c895c85bb)) (q (w 0x2c6c49c504192c6 0xb8428186c306e6 0xa743198c2f0b32 0x1ffc495867707c6) (w 0x251446788211dce 0x410e2e6838112b2 0x1b0c1b98b1b1275 0x30bc2cc82e10a06)))) (q (q (q (w 0x410a822c29d0c66 0xe9c1cf83f71cf2 0xbfc8224e79874a 0x20047dd892d07c6) (w 0x252474d88d11046 0x25ac73c863912be 0xe9c1cf838112e2 0x41042e682dd074a)) (q (w 0x39e61238f5c85bb 0x24ac7aec5910145 0x256449c89792087 0x18e477350458c72) (w 0xfb41f58c05060a 0x411e16e8409081a 0x25c431c8a411dcd 0xb74823839f074a))) (q (q (w 0x40d41f58c04a08f 0x25c2602c409081a 0xe7c1d28fbb1482 0xb7616e9047180a) (w 0x30164b1863b1245 0x40d64b0863912b5 0x18f401d42dd85ba 0xf8c0cf83cca08f)) (q (w 0x200c0ff8824a093 0x2d5c818902ca097 0x38f47538f850e16 0x40541fa826906a6) (w 0x103415d8fcd0076 0x2d62134c2dd0812 0x13bc52e8dcf166e 0x107c1b98b4096af)))))) (q (q (q (q (q (w 0x357c38585f70f1a 0x18525a0c5df088a 0x3e1449d8b4116d6 0xe9401d82850c7a) (w 0x2b0a134c2dd04d2 0x103420582e1056e 0xb7413482651492 0x185631e893a84d3)) (q (w 0x347c28083731ad1 0x32342058b410bee 0x2c8425e83ed1bf2 0x111438586211d26) (w 0x3f347c283a7073e 0x9a470d803b0c3a 0x18f473345f785ba 0x10345acc3eb1683))) (q (q (w 0x18f47dd4d1f8812 0x17dc6438d1f073e 0xec13482dd0c3a 0x15245b08d5084d3) (w 0xc146e945f794ba 0x29241704d1f874a 0x2a5468f90170c46 0x9a613482dd04ca)) (q (w 0xb761d385691539 0x2502524c54d1899 0x24e2450c8a1050a 0x19044ae4a9d8c82) (w 0x35a61cf8d0a9aa3 0x16b26fcc2851539 0x157c2e1861302e6 0x246c4fd84e716d6)))) (q (q (q (w 0x9a480786410c86 0x375a6fcc03b1bf2 0x3b9a6ebc40907d6 0x375c1cf8e1b8c82) (w 0xec8078df914f6 0x190444f4dd784d2 0x29ac054489f92b6 0x3d5a6fcc09b1c1e)) (q (w 0x140c3dc8b9f0de6 0x24945588c2f1136 0x19dc1f18643122a 0x228441f893d103a) (w 0x228601d82851192 0x11142738ba31699 0x383e2cc8e709747 0x1cc71f80891325))) (q (q (w 0x30ac0fb81fb074e 0x1032044c61d02d2 0x7fc18e87f9074e 0x20fc40e88a11fc6) (w 0x198c1628ac2874f 0x13dc27c840d173a 0x383a162c40f063a 0x20647e981eb0dd6)) (q (w 0x247c41d8d79118a 0x190c5d189131246 0xe9c16e82c51bf2 0x9a46eb80890c3a) (w 0x157c54043a7850a 0x27ec22284e71abe 0x3a4c63b86431d86 0xe9c53d8d691daa))))) (q (q (q (q (w 0x375c30e85df050a 0xb1428a43a784d2 0x32242c5836505ba 0xa1449f8951121a) (w 0x35a473e42c584d2 0xe9c42582c514f6 0x375c30e80890076 0x40944ae408984d2)) (q (w 0xb761d28e78858b 0xb745528c1b1d9d 0x9a4044830d0592 0xe7c14e8d8885bb) (w 0xb8454a8d1f1ba6 0xc3472182dd04ca 0x1312044c2690112 0x1064008841b01a6))) (q (q (w 0x30a45f542698016 0x202410987c085bb 0x24e21cfcfd31736 0xf2a1d2c93b0c72) (w 0xc1420643a7852a 0x3b74762883c89ef 0x18766ec8e908a2b 0x10122d5c20f0b55)) (q (w 0x107421448a1862e 0x96c7024429884a 0x2e6e05a8f109327 0x331a5ced02f1dcd) (w 0x20d215cc2e50572 0x1f2a5d1cfe71fd2 0x18e44744c1b8442 0x8946d54c2991ce)))) (q (q (q (w 0x88c3f34c2b9b26 0x130415f8ab29a3f 0x11fc06482e51baa 0x2a3462b4d698542) (w 0x29641c081b51b3a 0x5a40688c8103fa 0x1db431c876698af 0x18e4822895c9b3b)) (q (w 0xf6c2c88cfe9baf 0x375c4b18801125a 0x2242d7903f1852 0x55461581fa9baf) (w 0x38f60ae8a589bf3 0x18e44ae904312b1 0x16445fe8f4e9c7f 0x208c724884697fb))) (q (q (w 0x24b45fe821d0422 0xf6c4b58d690eda 0x30a471f89631d36 0x38fe0448971207e) (w 0x39c61bf81251945 0x3a2c31983a10025 0x29645518125086e 0x18e46b4843b128a)) (q (w 0x16bc21485cd12d6 0x1514738825b0a92 0x38fc6eb815d0a9a 0x297c4234e9192e2) (w 0x1db42c281230362 0x25ac3d78d691432 0xf6c49685911e9e 0x23a44b188d11d36))))))) (q (q (q (q (q (q (w 0x5742a285031d22 0x2244b88e3f0a9a 0x58c42e4dd79bae 0x3a4669b8d349c7f) (w 0x2b0274dc1551f61 0x306c3f74ecf816e 0x3ec672e8b5f1837 0x7da7e6c12f0321)) (q (w 0x3f4e3f3875d1d36 0x204c0aa82170fdd 0x409603981b703f6 0x1f9a7e0cfc11069) (w 0x1f8a817c11b02ba 0x12d2818c1b702aa 0x144e2c385850a26 0x36824d9c9b3146d))) (q (q (w 0x5743f28ff312fe 0x38f43f35043827a 0x1cd44c586549c7b 0x275a32ac7690ec6) (w 0x19542dc86530c9e 0x90c0b783c88c9f 0x195671e8f87047e 0x84440449d78852)) (q (w 0x20ea71ecfc1043a 0x21127e0c8dd0422 0x3f4a822c8e70422 0x2b6c0c84fd38446) (w 0x8443ae4adb832a 0x37e468f504d90ba 0x1b1c81e4d1f90ba 0x7c0318d3a9bf3)))) (q (q (q (w 0x272c4bf85870d3a 0xf543798a191316 0x1da43af876307ae 0xe6c0d885b519fe) (w 0x162433585e89a77 0xa54239843907a2 0x131c17284c10986 0x10042dc82eb059a)) (q (w 0x1b1c50c87730eca 0x1ea43cf87a70e6a 0x3c0a166c09b0d3a 0x266c3b4867b0dc2) (w 0x27402184d90b72 0x1d3436586d50d7e 0x1cf437d84230e86 0x7c16685ff0bfa))) (q (q (w 0xe6c0d889cb12fe 0x10e69d858d0b1e 0x544ca8899086d 0x57c52f42cd9546) (w 0x13666eb90348873 0x142c21685231c89 0x19ae41788448bd3 0x2d3a365c07d0f89)) (q (w 0x5a4821474d816a 0x17a62f48d308ee7 0x25740b48f931089 0x239c467803b1aaa) (w 0x2243e2c03b0c82 0xe647b8482f801a 0x130432286289397 0x1916150847f0192))))) (q (q (q (q (w 0x3f543798f6903d9 0x2d3e7fe8a8b0ed2 0x2d3c4bc863f1fe1 0x19142f4813d02ba) (w 0x20bc150874d1d06 0x3426c85af0b9a 0x375e32088ce905f 0x2ff24c9c3091325)) (q (w 0x3c0e33b8e4587b6 0x239c467895912ba 0x2fa27b8c03b0c82 0x19043b3816310be) (w 0x22401d882f1ee2 0x1dac7818a249ee3 0x2372781c85d10b2 0x39164918b0d1c8a))) (q (q (w 0x1dd25eac47317a9 0x1a5c34d85e10702 0x1d8c3dd898b0eeb 0x19dc2da8fd58ebe) (w 0x234c46b8ffd8b22 0x18c7c1503d919e 0x300c69d897f003e 0x23bc440890f1f12)) (q (w 0x10e47ea867715ae 0x4041b2863f1c8a 0x28643b486f302c6 0x1d8c4c58f990ebe) (w 0x1df44ae4f838b6a 0x1d843d88f8311ce 0x1df60b1903d0b6a 0x2a8c1668aeb1e89)))) (q (q (q (w 0x3e24021809b100e 0x25544a981010c8e 0x1a72021c90f1102 0xf341cd83d71b72) (w 0x16241668669100e 0x243c4aa847308f6 0x1b041cc869c9f07 0xffa7eac67b1b72)) (q (w 0x1d0c7ea83d705ee 0x130406187e109aa 0x243c44089531f06 0x1d7c2dc8775098e) (w 0x29a43c8898b0e5a 0x1bb437789730e46 0x10e46f881b10086 0x2574477863f1c8a))) (q (q (w 0x16342c9858f0b22 0x40f42d784290efa 0x26ba3bac1630112 0x200c55182cd15d6) (w 0x16441758cff123e 0x259c02c83db0c7e 0x1dd44758959129a 0x16bc2148089207a)) (q (w 0x20bc4eb84d902c6 0x10a604485af1ee2 0x361418186310cc1 0x23347f989e30742) (w 0x19dc1ed81e48cc3 0x18cc6c847758b22 0x1fbc46e83a1059a 0x276c166463391ca)))))) (q (q (q (q (q (w 0x3fe41d088831246 0x1564319877512aa 0x1dd44ae46338702 0x224319863f11ce) (w 0x2fb2319c3810b9a 0x360439783030f62 0x16441ed83a107fa 0x25344b3880313c6)) (q (w 0x1364044863311d6 0x58c2a685490ab2 0x96c3c486610702 0x14240928e711d4e) (w 0x10a42a68be90a92 0x16bc04489d702c6 0x10a626c8f71105e 0x18ce31f86451225))) (q (q (w 0x1986184825b05c1 0x36a3bac6311a4d 0xea3bec3391cf2 0x2fb6495882f8c82) (w 0x1734495863310d1 0x1df41bd463389b2 0x58c49488930702 0x231c49983db125e)) (q (w 0x18bc59a477d91be 0x226455182cd13c6 0x1df42a68da10a92 0x58c31f87751226) (w 0x13640448bed0c66 0x10a6214892b1252 0x2fc23bec3db13ed 0x18fc4624899824a)))) (q (q (q (w 0x25cc6da4bf1919e 0x1dce2f4877302ba 0x2fb267fcf0310d1 0x1f16044800d0f8a) (w 0x5a40ae8b4f0c65 0x1d3432285e9027a 0x136403c800d0f8a 0x1dca319c4290b9a)) (q (w 0x15643e2874d0c8a 0x10a400680790c66 0x2742319c4d90b9a 0xf341e78399054a) (w 0x1da439a86c707fa 0x16d44fb85d50d06 0x1641ed859117fa 0x23ac7fe88ee8d07))) (q (q (w 0x1a0c81e474d91ce 0xf5c6dc468386ca 0x31b434d869d0b1e 0x201c4c5872d1a76) (w 0x10c1d086ef12e6 0xe0412d81c10026 0xdec1bf81b9109a 0x190401d877518ae)) (q (w 0x2204487896711ae 0x1a0c4a9895d12aa 0x540ce84d90e9a 0x34c425581210202) (w 0x18cc67f81230236 0x26ca021c4290112 0x24cc463867707b6 0x46c02188df125e))))) (q (q (q (q (w 0x10a40448cff0242 0x48c4eb40438c66 0x10c2ac902f17d2 0x10a42d780890c66) (w 0x96e1f189f68087 0x1da2214c9a7079d 0x12dc2404633930e 0x89411187bc8903)) (q (w 0x3ec40aa8b5f0d07 0x1d347e9885c8e9b 0x1d360f18cab03ee 0x1d343b9c6412089) (w 0x1f1602180890076 0x7ec10e82232061 0x29624c3c073204a 0x2244c381691a7a))) (q (q (w 0x275e08a81929367 0x10a5a7c4eb1d9d 0x26cc01d80890ee6 0x2e6a3b9c0430f8a) (w 0x16bc04489cd061e 0x30c4c182cc8f8b 0x239431f88dd059b 0x2e8c82685af139a)) (q (w 0x1dcc3a690450f8a 0x26ce04484d90086 0x84442182cd1515 0x16bc4e68ba31366) (w 0x13643b987c5209a 0xb3604480430e9a 0x3ebc409821b0f95 0x6d40fd80bf0e9b)))) (q (q (q (w 0x1f164c38d1f0236 0x3f24c3ce4f2099 0x2a8c4f1818f0186 0x3a9c2a585451a62) (w 0x176c77849b3861e 0x34c44d9837f0f12 0x46c091830f0a96 0xc3c77689870242)) (q (w 0xb343e28ba3139a 0x1dcc02185af0112 0xb3644f804389b2 0x10c3b9c63f12b5) (w 0x10e616684391242 0x10c3c38e830599 0x1dce3b989208f13 0x10e602184390f11))) (q (q (w 0x1e1a3c4c63f1241 0x256c3c485cd0c8a 0xb3602184d9059a 0x1c9c1fe8c250799) (w 0x29242da46458e66 0x1d5c3b287898b0a 0x25a41ed85910c8a 0x8440b188d50362)) (q (w 0x22447684391096 0xb360218931059a 0x2cea21ccae31a85 0x1f160038d450a16) (w 0x1e1244fc00718c5 0x34474849878432 0x278e31b8dd49367 0x77a524c0770985)))))))) (q (q (q (q (q (q (q (w 0x36cc58d4b3b8272 0x64a5f6cb1d002a 0x106c25e4c258a52 0x5541e44c578832) (w 0x8bc1198f8706fe 0x13fa1e4c243047e 0x176c32e4c639996 0x31c5604cff8bb2)) (q (w 0x2ec411a8d4e9583 0x2e1a621c4451886 0x2ee461d4b8797ea 0x347e0ce8b089877) (w 0x349e20d847b166d 0x2d3459a841908e9 0x2c3c2b28d271456 0x34ee23f8c4288eb))) (q (q (w 0x297269ec67f1456 0x3516005801502da 0x15944a8890d086d 0x159c7654db38ace) (w 0x36e61898ec09b6b 0x2d1a722c9a31d6d 0x8643de4e839d46 0x31060b38c409d23)) (q (w 0x1efa751c1571cc9 0x1f8a776c215043e 0x54c5774e919d22 0x8bc11f8c789de3) (w 0x35dc11a8d7718f3 0xfa433b81e49e07 0x3e0e22185429ee3 0x7927d8c21f002d)))) (q (q (q (w 0x1a9c35083810cea 0x325e2238c969fa7 0x93c12483bf1555 0x3ff62b385c49fab) (w 0x2f8a812c0c70ed9 0x177429285311826 0xf1c5614be38ace 0x10da817c40d0816)) (q (w 0xd3a818c949120a 0x7f2094c1290652 0xd3e0b38329819a 0x4ea81ec16715dd) (w 0x4ee0c9819906b6 0x3a42821c3db013d 0x2b2c1fd4e919dda 0x8544084acb951a))) (q (q (w 0x2c64452504f8fda 0x414631d89629633 0xc6018802d0a91 0x414e462863b11a1) (w 0x415610682030f7d 0x1f8282bc1b10b09 0x1d4c82b5059814e 0xc4226505b92fe)) (q (w 0x41760b489d30a92 0x40343fc8ee1107d 0x40366f18ed49dc3 0x237a7e0cfc11229) (w 0x8943e8505f8422 0x20f2830c91511ba 0xfac7a6505fa0be 0x20f4101881aa0c7))))) (q (q (q (q (w 0x1fbc0ff8834a0cb 0x8243f150679026 0x69c1f1809ea0d3 0x41ae31d8918813f) (w 0x236a836c39115bd 0x283c683506f8412 0x10ac21685a6a0e3 0x1fe410f87d4a0e7)) (q (w 0xc646e346838d06 0x417e82f89249b8f 0x198c30686311b1d 0x127c3e150758cca) (w 0x237431f88e68f87 0x244c31f892aa0ef 0x41ee5a88ed4a0f3 0x41f624f84a51669))) (q (q (w 0x2d425eecbdd0cbd 0x418c76a507f863a 0x341a840cdc714f6 0x13d42e25083889e) (w 0xcee08e833aa10b 0x3a2a843c2fb0fb1 0x17745a35089875e 0x127c2538d12968f)) (q (w 0x2ffe0188bfe9a27 0x2582834c20320d1 0xedc27b508b8c76 0x423622189c689ef) (w 0x20fa847c0b301f1 0x38f4470881d0406 0x424618782e69c7b 0x2382648c12f1921)))) (q (q (q (w 0x5a60dc6831836 0x3ef446e50938402 0x270e4e188e89f7b 0x41a43f282151011) (w 0x374463e5067a0ce 0x1b4e13386d2a0d3 0x17e284ac5690b89 0x2f7a84bc44b04ce)) (q (w 0x307284cc5250a56 0xa84816509b841a 0x427e0bf81d6a13b 0x428640482190f81) (w 0x2452851c63b116d 0x87449d4fbd9f7a 0x84442550a59046 0x84441850a7927e))) (q (q (w 0xc646dc50a9915e 0x42ae306865c9b73 0x13e482ad0552141 0x42646f550a18b8a) (w 0x2c34490509997be 0x383c57687a4961b 0x341c7478c8ea15b 0xf34576889aa15f)) (q (w 0x12c42568be095db 0x7ac25785b697c3 0x1d6450c86f30ebe 0x39425f0cbe10b0e) (w 0x2b32728c37f1b62 0x34cc1bf8381064e 0xb9401d437f84ca 0x42c63068ca6959b)))))) (q (q (q (q (q (w 0xea859c3b30f45 0xf8c53250b5861a 0x27e2cc809ea16f 0x1f2a31ac3130c69) (w 0x2b442a050b9840e 0x20841f188cea177 0x39067208beaa17b 0x9ba85fc5670d49)) (q (w 0x2874673402f805e 0xee41d98d88943b 0xb8479c82e499cf 0x7a44bf8ede9e73) (w 0x430605381ec9dbf 0x137c05b8caf1885 0x2792861cb211456 0xb444f499f933e))) (q (q (w 0x431e2c88966a18b 0x2092864c0311885 0x14942fb50cb9e42 0x3e741ae8e988bef) (w 0x21c0ec50cd97f6 0x15442ab8742a19f 0x434e1ae83bea1a3 0x59c86ac1610ed5)) (q (w 0x16e286bce5703f6 0x25d466150d99412 0x2f8c0dd50db9392 0x374c01d4be389c2) (w 0x3bbc1fe838105d6 0x3db46a14dd387fe 0x17dc2a24eef833e 0x17de0ae85690b82)))) (q (q (q (w 0x17127b6c0b70985 0xce475350dd9dca 0x2a860b18aa0a1bf 0x1d22675c16b19d5) (w 0x182e35386a50c16 0x1d26264858f0b6d 0x39e209fc13f0d7d 0x380c72f50e1850e)) (q (w 0x4445674e038746 0x41456741118a22 0xb0c0ee41058a3e 0x181c1d582928a23) (w 0xafc5c4429384c2 0x217c6984acf982e 0x436455c485f800e 0x438e3188de0a1b3))) (q (q (w 0x26e2872c54d1725 0x6d43b550e78136 0x2ed471490e983ee 0x2e4059876aa1d7) (w 0x43be65680f8a1db 0x209411290eb0fb9 0x21241118803043a 0x4dc87750eb8422)) (q (w 0x55c87550ef82fa 0x84411188491006 0x43c60ab8802a1d7 0x43ce78b87dd0442) (w 0x43d60a9814d0ed5 0x8843ee90ed21ad 0x58487990f51006 0x209410b90f0a1e7))))) (q (q (q (q (w 0x60c20650f1a1e6 0x1f744758d7f01ee 0x406418b8d80a1e7 0x5f40bf813501ee) (w 0x43e631e895ea1ef 0x3a9287dc8eb063a 0x43ec07b804d0306 0x21c03990f3113a)) (q (w 0x1f7440188eb129a 0xedc1d88d80a1e7 0x46c87981bea1f7 0x5443b550f3904a) (w 0x43f6412808702b6 0xfac6c083171f41 0x43f487b81d707da 0x25bc0cd4fa1904a))) (q (q (w 0x43ec20650f783b2 0x360409a8cb6a1fb 0x3a687e80e9062e 0x2441f6909f2031) (w 0x20948798fa101d2 0x83c10288030fba 0x23ac87888490416 0x277c21b40e9a1d6)) (q (w 0x62407f849f196f 0x40640ee81d70a66 0x2534188809107da 0x2efc6c04fa19212) (w 0x427e7d090fb026a 0x6440eb804d2035 0x406e7d090fb213e 0x744450c8a11b01)))) (q (q (q (w 0x360284fd0fb026a 0x64402680f12002 0x3e8487d901b213e 0x83c10287dd104a) (w 0x43ac47581f71092 0x3ca46c04fa181d2 0x400687d8191009a 0x40040e581351141)) (q (w 0xc43b548a1a1f6 0x4bc0c680f700e6 0x25bc07f50018312 0x63c2a2501b8326) (w 0x7846c6901b213f 0x2441f690192002 0x24244a688a10622 0x83c10287dd104a))) (q (q (w 0x3e8407490eb11d6 0x4006321891e9143 0x32c06690eb913a 0x7ec03981b50ed6) (w 0x43ce321889ca1e3 0x43aa87ec63b12bd 0x86c3ee8e650182 0x21240fd90f1104a)) (q (w 0x22860748fa11142 0x7dc0da90ed03f5 0x85c42487dd104a 0x2284401820b0442) (w 0x3cc0f040e981d2 0x26b459b8f1e9143 0x24f4484894d1f43 0x3a3c2e150eb81d2))))))) (q (q (q (q (q (q (w 0x24f4484894d21db 0x227c3b550f181d2 0x44c0da81b703e2 0x435c59b855f0946) (w 0x81c42480e9127a 0x2424878896f1006 0x227e87587dd129a 0x247a86bc3191dc9)) (q (w 0x43c64af90eb8c76 0x1714683907109c2 0x24244a6889f0b82 0x256244fc0e9127a) (w 0x303c4a686391d2a 0x43ac06084e91e3a 0x412c42480e9127a 0x227c41282130fba))) (q (q (w 0xb045894e959006 0x2d442e290d71b02 0xc7427c879b081e 0x84c3ee8e9512be) (w 0x2424401889f104a 0x64244fc0e9127a 0x130402880c721ea 0x10241af90011de2)) (q (w 0x360444e82011092 0xc6418687dd21f6 0x2094331831d0626 0x2e2c68389fd094a) (w 0x24244a685c50b86 0x227c074893d1c1a 0x6540a990329d2b 0x43cc06280e2a097)))) (q (q (q (w 0x64a86bc91f21ea 0xadc86b81fb06aa 0x412c87d83130816 0x209410088491d66) (w 0x15cc2e08d070a66 0x13e45ad84e70fba 0x24244a68e0d1d2a 0x3a5644f80e9127a)) (q (w 0x2e2c4eb504ba1e2 0x412c77884db0ed6 0x227c484894d06aa 0x24f40fd81f700e6) (w 0x247a4ebc24501d2 0x18f431d803b1652 0x17144fa85c313fa 0x257c074893d129a))) (q (q (w 0x275e4eb889f1d2a 0x2a6e2e08a9b0325 0x18f444e504b8ad2 0x102c878c2ff21af) (w 0x227c0ab89d6a1ff 0x44060ab889e93af 0x1714759835503a9 0x9461851038b82)) (q (w 0x44166c0835f0322 0x91c1448a7d0321 0x440c2bc8573220a 0x102488081fb03ee) (w 0x24f44eb90fb081a 0x24ba2b9c89f01d2 0x15a475949d78362 0x29f6074893d113e))))) (q (q (q (q (w 0x36041af85690329 0x103420482bb14fa 0x29f644f80e9127a 0x36a43ee82011049) (w 0x2e2c87d84030622 0x3a449e8909129a 0x3d02880c89f031a 0x209410087dd2036)) (q (w 0x440420582c107da 0x24244a6818d031e 0x15cc42480e9127a 0x440644f8a7d21f6) (w 0x8043ee8f1d21d5 0x2124881c3ed104a 0x29f487d910121fe 0x257c44f80e9127a))) (q (q (w 0x43ea53ec5731d2a 0x3a544af889f21e2 0x43c4881840aa1e3 0x3a449e90fb030e) (w 0x212474a895f113e 0x435a53eca7d0ae6 0xfdc41282011afe 0x15cc4248e9512be)) (q (w 0x40022b9ca7d081a 0x22742d285c309b6 0x360475983051716 0x102415d85731e52) (w 0x24244a68a7d081a 0x15ce44f80e9127a 0x257c4fa84e121d5 0x8644128d071c1a)))) (q (q (q (w 0x3a449e8909129a 0x227e3ee857311d6 0x43d40368f611e39 0x30427481f903f6) (w 0x3a449e863b123e 0x2dc7754a7d913e 0x212410190ca9d2b 0x24f4484894d14fa)) (q (w 0x227c2b988eb01d2 0x1cc5738b3494fb 0x22e472e815503f6 0x12947068381071a) (w 0x17142bd89651716 0x2094101884909f2 0x24f453e895f1e42 0x23ac4a6890901d2))) (q (q (w 0x1a72775c89f0ae6 0xfec398898b18ca 0x1294775866305d6 0x15ec5c583e912ca) (w 0x3c842e288250a9a 0x227c53e895f09f2 0x24f4484894d12ce 0x227e2b988eb01d2)) (q (w 0x3d0253ec00d1c9d 0x3a449e8909129a 0x1adc4244c65913e 0x23ac63287dd041a) (w 0x136c7c24e4f8ae6 0x170c2e08b8b09da 0x3a449e8909129a 0x1dac6c3889d113e)))))) (q (q (q (q (q (w 0x209472781b5036e 0x1f7410688490432 0x227e2b988eb18ca 0x3c3c08d8dd10ed5) (w 0x1f7410488491cca 0xbac44f8803043e 0x41c2632c57311d6 0x257c27c879b1dca)) (q (w 0xbac632889d05e6 0x3a449e8909129a 0x854412821f0fba 0x15cc475889f1006) (w 0x190c5d7891e98cb 0x341c6e7908508be 0x24f4484894d0b46 0x1f74104884901d2))) (q (q (w 0x200c10a8825043e 0x393e2b988eb113e 0x24f4727879b21f1 0x200c10f87dd01d2) (w 0x393e2b988eb113e 0x259c1ed8ae313b1 0xcc1c582e9052a 0x234c0ce876b1172)) (q (w 0x3994787811b1cc6 0x3194727803b017e 0x212410f87dd1212 0x23ac44f88030412) (w 0x21c84749d98ae6 0x341c2dd846d13b2 0x1f7410a88251e3e 0x200c1048849043e)))) (q (q (q (w 0x24f42b988eb113e 0x16ee4a6890901d2 0x2b8e04381b703b1 0x170c6e7852f13b2) (w 0x1f744128f1f0b76 0x82410f82151092 0x15cc475889f1006 0x24244a680e9127a)) (q (w 0x14be1d08d8081d3 0x160a240c4970901 0x32411945738b22 0x5ac42e45bb9ef2) (w 0x276613285f8913f 0x31960b3816110b9 0x393e15d82c101fd 0x2fea3a9c7530b11))) (q (q (w 0x3362731c60315e6 0x2473a4cd9848e 0x38ae7158e75801e 0x297a775c32f11a1) (w 0x180c7cf4f1f833a 0xac415583ce9ec3 0x2c666778b18a11f 0x298a865cdcf0b85)) (q (w 0x46c42e4a63865e 0x43ee4f6803aa1e3 0x43fe0d887531391 0xf3a880c52518b1) (w 0x3b7c4635103943e 0x574699437986f2 0x11e43a382989dbf 0x16241538069090e))))) (q (q (q (q (w 0x1d5c1e883cd20ae 0x19cc3cb87950d8e 0xa747c042a78362 0x121e101881888f3) (w 0x44a3a3c4eb0cc5 0x341c64246118c22 0x16442da4c859c1a 0x441630386649f03)) (q (w 0x3372883c12f03b1 0x2f347c04cdd86b2 0x1a8486986a6979b 0x442612e82e6a1a7) (w 0xbe172802f05c1 0x4212885c4d70b6d 0x164c2c3510d8af2 0x44461338f78a21f))) (q (q (w 0x263a13dc27b1879 0x198c32e82eb0bf6 0x1cb43cf8b8e931f 0x102414382b4971f) (w 0x2cdc5874c3d8816 0x10e61ec8438a227 0x170a887c1a7221d 0x19dc61751159dca)) (q (w 0x134c26a8a4c985f 0x117e22f89fca22f 0x171288cc4c10986 0x130426185c308be) (w 0x31366268584a237 0x381417480b50649 0x25de4bb83fca23b 0x447e0b1816b0ed9)))) (q (q (q (w 0x22fa832d06511bd 0x3c72890c8d5071a 0x6c446851238ad2 0x3f9c4705125925a) (w 0xe042038a449fcf 0x44a650f9048a24f 0x119a895c3091a31 0x274c0688ba500f2)) (q (w 0x91c06883a31902 0x34431384c0974b 0x44b631384c49903 0x320432d82e71c6a) (w 0x38d439c4c8181a2 0x2e9464082e908ce 0x119e12380d10c06 0x31fa232c4650a01))) (q (q (w 0x2e960d88b7517aa 0x3e725eac13d21cd 0xe3440189650afa 0x24244a683810716) (w 0x253409e89b89903 0x308e61184faa1cf 0x4392897c2e90075 0x10ac84650e5827a)) (q (w 0xe2c104888ca11b 0x6542368b26a263 0x1dc240446d8322 0x32b457580d88903) (w 0xeac1d08fea81b3 0x3b964b78ee4964f 0x1ffa899c30301b5 0x44d642289390416))))))))) (q (q (q (q (q (q (q (q (w 0x1fe441f82091fcd 0x28547a74ba39746 0x26b47af4a1587fe 0x149c28549ad9a0e) (w 0x23a47c783fe9ebf 0x30cc7af86a49fcf 0x44e66f8883ea26f 0x13466cd84d11275)) (q (w 0x390a6cdc47f1641 0x3f24426513b861a 0x24ea89ec8d71052 0xc44206513f8c72) (w 0x41fe83f8ee0a283 0x13a448c88f3086d 0x315c479514389ea 0x3cc62ee8f30a28b))) (q (q (w 0x24128a3c30b0819 0x2d944ff51499ec2 0x29f44ff4b6581a2 0x30028a5cd370616) (w 0xea41328e4b1dc6 0x40544db4c018112 0x2241d48c011c97 0x106420d84c49803)) (q (w 0x131424b84c29dc7 0x3a5c15d89b6a02b 0x2241d48aab04fe 0x2241d4840d0066) (w 0x2241d48322a29b 0x17bc6ab514f848e 0xea45558c1f0d46 0x26f453546a39dc6)))) (q (q (q (w 0xea455586a30d16 0x9b48a78ee30112 0x9b6019914d048e 0xcc1d48bc10819) (w 0xea413083228d47 0x58c12143238d46 0xcc5a880ef18ae 0x2241368323016e)) (q (w 0x103415d8e9684db 0xc8c4db826d1bfa 0x2241d48aab0066 0x2241d48e4a84db) (w 0x1a8e8948b988647 0xc8a535caa7217d 0xea4535426d84da 0x3802191c11d0112))) (q (q (w 0x185413680890ace 0xec7c2803b050a 0xc8c54e426d9802 0xdf408e8aa71cbe) (w 0x22414283a907e6 0x196c4d0428584da 0xce41ab8e6d1cbe 0x29fa191c3a906ea)) (q (w 0x2aac57581690a7a 0x15d472f868b0752 0xdec16e80332292 0xea4323831d0646) (w 0xd8472f8bea85bb 0xea416e8c9906a6 0xcc7bb8e9685bb 0x3902191c37b17d6))))) (q (q (q (q (w 0x32641918d591eee 0xc8e1d48aab0d26 0x2aac191831319b5 0xa1404482dd0752) (w 0x9b4807826d0076 0x3ad41898ec2850b 0xea480789b7081a 0xa16142826d0112)) (q (w 0xb7682b86691e9d 0x1c8c53487b1079a 0x16444e481b10dda 0xd4e1d480888647) (w 0x10321abc0c30985 0x9b4142830d06a6 0x2bac52489e0850b 0x97c1d5837686a7))) (q (q (w 0x3db453f425f82b2 0xc5c1db840486eb 0x20d410087ca86ef 0x5ca1bed0551026) (w 0x56474d41738862 0x15d62af8db287e7 0xa4a4d0c4ef2285 0x4453e42938636)) (q (w 0x29ae7658bb0936f 0x3b9253ecf611cc5 0x33fc59a4a9d9c86 0x2f067658bde9763) (w 0x11825efc5dd1971 0x109421f44619d96 0x30060f18e7a887f 0x11d260fcecb1a79)))) (q (q (q (w 0xf74094447589ce 0xf76215907c8253 0x324a64cc2511ce9 0x4942a24c938452) (w 0x182e20e860a9973 0x9ea6abc2031ddd 0x141ba427b8ba2 0x44620a811086eb)) (q (w 0x2d122e8c42d1845 0x91415c4b458bba 0x308e2ee8e828573 0x144a6accecb2131) (w 0x14f478e45138baa 0x13a406084bf03f6 0x197c2f686289b67 0x18c407180771baa))) (q (q (w 0x38e181829d05c2 0x4232021c6930085 0x10bc21f4dfd885e 0x4a61c28128885f) (w 0x32e21c2c43307b9 0x58c42f411d823a 0x10fe21885d087bb 0x2215cc3010571)) (q (w 0x2de22e8c3b70762 0x54c6d6485f8c06 0x3806525803a96f3 0x3c9257ecafd1061) (w 0xe444c04e4185d6 0x398e0ce83ce9c97 0x39d617f8b050815 0x39ee16082c31e91)))))) (q (q (q (q (q (w 0xc4c20582c30cc5 0x3a5e7628fce9d07 0x1f6a74dd0591099 0x190c1424eb58c76) (w 0x3b96186840c850b 0x9b41d482850076 0x35645f240898112 0x3d8442f426d8ace)) (q (w 0xbbc68086f8850b 0x3fbc81b87f885df 0x1be657c8f808753 0x22b242fc8610b09) (w 0x22f2430c7f70286 0x25044b4880715aa 0x6e403681e095f3 0xe6c46a41b9837e))) (q (q (w 0x33d441a4be58fda 0x3bbe41e8833109a 0x20ec48981b11189 0x3d2614e802e9e4b) (w 0x3b1e7638fd703d5 0x3527e7c073037d 0x23b27ebc007001a 0x2bf4425500fa14e)) (q (w 0x416689088a2a06f 0x22dc474838d12c1 0x42361c68cc2a0fb 0x20d442382fb0f81) (w 0x5447e64eef9dde 0x42664ca8c909f9b 0x2472853c5911245 0xb9a057c847015e)))) (q (q (q (w 0xfa446b512184de 0x76a546ca8d1022 0x2e3c4b141b98372 0x429c4894b8f900e) (w 0x44a61849132a14f 0x3f8a2ddc5bb05d1 0xf6c5e351339e52 0x450e39f8776978f)) (q (w 0x53c69682a10b75 0x53e6998ead04ca 0x13a46d98e531e39 0x139c36545bb96d6) (w 0x10a621485b68d97 0x2d945e1816710b9 0x23ba729c0d103f6 0x94c475832f216e))) (q (q (w 0x6dc61088bf1026 0x2294729803510ba 0x7e40ce8b6502d2 0x394e06881fb027a) (w 0x36728a6c0d103f5 0x453e4b58123088e 0x2e048a8c1692299 0x3448a7800500f2)) (q (w 0xcbc4b3514f92d6 0x454e1e783d107b6 0x223a74fce9f12cd 0x1f52295c52b12de) (w 0x1d3440e88e10432 0x54c01281fa8e9b 0x1c461848710911f 0x4472855c62f2155))))) (q (q (q (q (w 0x132c2cd511d8542 0x1aea8aac5b50b72 0x9e43578d01055e 0x324a8abc3ff07fa) (w 0xf2c0329159854a 0x4649515b879a 0xd342ea834313a2 0x1f941cd884a8003)) (q (w 0xdec74581690687 0x5a4739434d8702 0xab622982ac93a3 0x10ec5758a4909c5) (w 0x138e24989ea8877 0x26b67a984f51359 0xea4f5c26705d1 0x1f0c32082db85b6))) (q (q (w 0x21142de8bef0932 0x15dc4fd4bef8ace 0x2fbe41c884317de 0x14940dd8a491455) (w 0x2dfa524c4451826 0x39ce41a880920ce 0x4576301852b1975 0x33160ae83af1989)) (q (w 0x28643d8884f1065 0x374c396872f0e42 0x159c5ef8cc520ce 0x20f4424915d108e) (w 0x2024044883507d2 0x210c41c884d1a0e 0x1f941cd8e72998b 0x210c2fb4e73906a)))) (q (q (q (w 0x415478d88468bef 0xff42fd82eb0ca2 0x39ca328c69907f6 0x226c3dc87350bee) (w 0x2024044883507d2 0x3314424884b109a 0x210c41c8d070b16 0x2b440dd8a2a8bef)) (q (w 0x159c6094ad18a4a 0x3c6e19790ac998b 0x457e42590559066 0x202441e8ad1198a) (w 0x17dc42488311a0e 0x293c4218839109a 0x17ec3158ac695a3 0x457a563c6650cc6))) (q (q (w 0x20c44248ad122ba 0x2024426883d0bee 0x17de42188391a0e 0x20c2568c639108d) (w 0x2024426883d20aa 0x210c41c884b1a0e 0xfcc0cb4cc59092 0x3d5430982911326)) (q (w 0x14cc8508a1705d6 0xe141c084371716 0x1cd44c58e730ca2 0x1ee43da803b108e) (w 0x226c3208a8b0c72 0x3314044883507d2 0x20f42c5884b15ae 0x20e46838809109a))))))) (q (q (q (q (q (q (w 0x17dc42288491086 0x19461d78f1887e7 0x21124c9c56707e5 0x39ce2fb8cc595a2) (w 0x17dc6ac84e717dd 0xfce739899307e6 0x17de2b389fb1ab1 0x1fd24c9c639210d)) (q (w 0x424c3c24bef8c7e 0x4400a88391ce7 0xd6c0c94f198016 0x3b7440850558332) (w 0x68676288c70342 0x3b1640c83d911b9 0x421e0208aff1715 0x1c8c75b8c0d1611))) (q (q (w 0x3036377871b0dda 0x424e3fb838b11bd 0x4286452820d0f8d 0x208a7d2cfa51159) (w 0x323a8afc8470406 0x15347c05161966e 0x2a0a8b2cc4d22c7 0x18f4410803b088a)) (q (w 0x2244094a838c72 0x459e1c8839b101e 0x1f8a8b4d08b1241 0x12845c45167a2ce) (w 0x8743f7516b9bc2 0x20728b6c7e30ff2 0x115c082516f842a 0x158c23d89e0a2e3)))) (q (q (q (w 0x45ce5c98445132a 0x45d60a8815b10b9 0x170a60acc15079d 0x53467951779a0e) (w 0x39947878eff1b0e 0x295e3218a5699e7 0x45e60fb81b510b9 0x211a148c29108dd)) (q (w 0x11be47487db041a 0x280a850d0a11061 0x45f6222917b88fe 0x1b1c1e5517f9886) (w 0x32c6e551818ed2 0x460e0db86b69b97 0x461605c815303e9 0x21c09c835f03b9))) (q (q (w 0x3f0c5d14139801a 0x6c42c451878112 0x462e2918192a313 0x183c309846b13f5) (w 0x21245db893c88d7 0x1481687c48c1f 0x25d44bf4bb797f2 0x1c71649759986)) (q (w 0x2fe43138bda97f3 0x2f6e06782631ef2 0x1f82716c56719d5 0xb44d2518d814a) (w 0x21147c9892a934b 0x111c5888caea31f 0x33fe0058cff19d6 0x461c2dc83810c65))))) (q (q (q (q (w 0x239449b8aab1c86 0x33ac2a68caf0ade 0x131c71680890016 0x130a319ccff09ba) (w 0x111c557803901ea 0x98c1738ceb02d6 0x25c43198e2d019e 0x3ea207acbb70c66)) (q (w 0x12940ee46338742 0x462a163c095058e 0x2d5c2e24bb78a52 0x80c40f4cff8bba) (w 0x17045ab83f311ca 0x15a41be910d0b8a 0x208240fce3d20ce 0x18f431c803b04ca))) (q (q (w 0x2cc61238b309c5b 0x18ec410917f1031 0x2fe2886c8170c72 0x56c886518782b2) (w 0x203440c88211726 0x462e31e863b0c72 0x2ac4051854d1b3e 0x462a6cfc827103a)) (q (w 0x338c170518b8ad2 0x2a0c5ed8623221a 0x1c2c31e880d1c5a 0x208431d88190c8e) (w 0x439434d480d8c72 0x1eec38f879f1d6e 0x2044197866f0f2e 0x459c2e4880d101e)))) (q (q (q (w 0x2064413918b0e16 0x18e441086470c76 0x203641386771b3e 0x2a0e2e18f350b81) (w 0x194e32686531935 0x2f6e0b381610f0d 0x1e1a64dc0c11371 0x330a671c1b7036a)) (q (w 0x88400b4a099412 0x367e0b0816718a6 0x38b666d8e931ae1 0x1a9a79ad015086d) (w 0x2e7a306c60d1656 0x18f43b64b2b82c2 0x3c5c70a81faa1cb 0x357c79a4e15817e))) (q (q (w 0xfb40094f35888a 0x156437c510d87d6 0x17ac6f986288df3 0x352c54089fd0a56) (w 0x139c60785c313f6 0x44643b7864112b2 0x253427389fb0b86 0x369c3b5476f9212)) (q (w 0x37ce6208f171a97 0x439a8b3c69d12c9 0x439e0f481eb0136 0x462e06580c50ed5) (w 0x10328c8c64112b1 0xe444b251938512 0x17045bb8576a32b 0x30f67a68c3ca32f)))))) (q (q (q (q (q (w 0x2a741f1903b0edd 0x139c4fd85c312ce 0x18f4321895f123e 0x209469086ed0e46) (w 0x24bc0d880891212 0x43b44fd4d219092 0x190c4af891f09ce 0x3484484894d0c7a)) (q (w 0x2b943b791149a43 0x247c27389fb1d06 0x242431e864312be 0x22744698d210112) (w 0x257c18e8a9c8edf 0x247c78e8c070c7a 0x2274484876f0c86 0x2b965a88d808edf))) (q (q (w 0xc743a386d90c62 0x18f4320895f12b2 0x2e92690c89d123e 0x50c2228e83a18e) (w 0x247c04488b91006 0x24f4107864112b2 0x45cc09e8e829e9b 0x3d34484894d088a)) (q (w 0x18f4320895f12b2 0x212469087dd041e 0x24f449788d3113a 0x2caa3b7c91f0ede) (w 0x31c864876b0a46 0x354c3108b2113c2 0x257c4ac8445207a 0x247c3b7863d0c82)))) (q (q (q (w 0x22444e8909129a 0x310a3b7c89d0c86 0x1534595cac11aee 0x1d9425985b51092) (w 0x1cb4399895912e6 0x227448484010c82 0x200c1c5892f0446 0x1d1a690c76f11d6)) (q (w 0xbac4b38bc90c56 0x18f44af84eb1a42 0x1dbc475889d0716 0x4004401892f218e) (w 0x153460f4d21913a 0x348669088d29d07 0x5e40bd81030259 0x2dfc13d845b0d02))) (q (q (w 0xe6c37c869b0daa 0x259c4b28d0105de 0x21e417582ed1712 0x191c497889d1296) (w 0x1da437087350bbe 0x1d8c4c587610f62 0x1dbc47582230b6a 0x19d4354896685db)) (q (w 0x259460b8e5f0c56 0xbb420083810736 0x1da43b087350f62 0x1dbc47582230b6a) (w 0x13ac8c8892f218e 0xbb644e90f9113a 0x2fac352811d154d 0x2b3c8c8411d9f3a))))) (q (q (q (q (w 0x183408e83a31b02 0x259486b895f09d6 0x2274176854d0ab2 0x400469088b91006) (w 0x336418f411d913a 0x2b3c176ce5f1f3a 0xe041cd89651712 0x19044ac876f11d6)) (q (w 0x2af417642ef913a 0x2942176cb89159e 0x1a6c34e851d0ef2 0x1d942da82ed12ca) (w 0x2ae439887331316 0x134c26a8e8305de 0x88c4a58907098e 0x1f743b788eb1006))) (q (q (w 0x256486b895f023a 0x436228ec89d0c82 0x1836111839b0ab2 0x16dc340c591125d) (w 0x3e72553c9670ef3 0x2ae41c08e5f0a5a 0x2bac55387690e6a 0x1474306896505da)) (q (w 0x24244a6864112b2 0x23ac4018223113a 0x257c08e87dd0ede 0x1a1a28ec91f21ae) (w 0x1b5c3cc812d179e 0x40c34d87430e82 0x5e40bd89650a3e 0x135474182ed0b6a)))) (q (q (q (w 0x252c48384c709a6 0x1b744c5803d0472 0x2ae439987650e62 0x1f7448f864112b2) (w 0x43cc28e83970446 0x200c08e90d712be 0x2a9c3b788eb113a 0xe5c55c87330eca)) (q (w 0x4743ee90f30a3a 0x1dbc475889d0446 0xbb48c8403d9006 0x2562081c89d0ede) (w 0x22742a68641183e 0x47601e893d09ce 0x1dec412908314a1 0x162c357886f07d2))) (q (q (w 0x24244a6894b10f2 0x11d43b788eb113a 0x18ac39787b1129a 0x9c42738a8712ce) (w 0x2ae4398898b0d3a 0x1dbc4758803043e 0x24f44b2811d113a 0x18c47aa831f007a)) (q (w 0x47434e8a870bf6 0x1cc44c5810312ca 0x1f7410f889d1572 0x139c3b788eb1006) (w 0x139c177803d127a 0x43e401e893d1006 0x40e44e9001113a 0x2ebc3cd845f13f5)))))))) (q (q (q (q (q (q (q (w 0x3b1a08ec4f91b66 0x170c88c809b1f42 0x25cc27c890913f6 0x23ac07484010e5a) (w 0x247c4a6811d1092 0x24f4081876f21e6 0x44544fd411d807a 0x40c27c890902f7)) (q (w 0x474175803d127a 0x8e686e85c2823b 0x43e444e811d2001 0x3e4c469411d913a) (w 0x3a444e892f12ce 0x4002176c76f11d6 0x2dcc3b58b031b66 0x22e417688491caa))) (q (q (w 0x40c08e83810716 0x200c01e893d113a 0x18a201ec76f11d6 0x18bc14585eb17e6) (w 0x2a744fe8a810a56 0x17147068c0f1716 0x25643b7912309ce 0x257c321891f0c82)) (q (w 0x242401e889d0c7a 0xaf418f4103929a 0x11ec33184a90c0e 0x2c3c5c5862f02e6) (w 0x247c27391230206 0x1904321895f12b2 0x2274484894d0c7a 0x66a081c03d0ede)))) (q (q (q (w 0x56c5c9411d83a6 0xfa687a90e885df 0x212401e8e291e2e 0xf6c469403d85da) (w 0x14763b788eb08bf 0xffc39987650ef1 0x13ac3ee82f10a3a 0x18f4321895f123e)) (q (w 0x40c074893d113a 0x259c263876f11d6 0x2564595891e8a3f 0x3e0432086430a9a) (w 0x212449e8909125e 0x1ccc3b2851f05da 0x40c074851d07fe 0x40e44e876f11d6))) (q (q (w 0x227401e87dd05e2 0x265a01ec76f11d6 0xb2c48f809f0182 0xbc43ee88d30c86) (w 0xf4412892f0206 0x21243b788eb113a 0xf64b3851f05da 0x45fa04fc5590c9d)) (q (w 0xf4484854d05de 0x361c72c83e88207 0xc3c4af42ed807a 0xfa6860884885df) (w 0xb4174912d21d5 0x1daa28ec03d006a 0xf428e816d1842 0x43ac6cd8b808a3b))))) (q (q (q (q (w 0x5b43b5918b0542 0x147601e851d0066 0x3c1428fc1ed1091 0xf2c1938a43027a) (w 0xff439689730e42 0x38141c0809b052a 0x99480f82e705c2 0x14b601e85cd1212)) (q (w 0x147e09e90f50a3d 0x1a1e8248a1f1f91 0xa6431687090f05 0xaa402d80850daf) (w 0x1ec402dc1c70d5e 0xaa60d3892e810b 0x1c7c6f0919506d9 0x16dc64e87690c56))) (q (q (w 0x8ec4f946dd92ce 0x132428c8559186e 0x35ec35686af0996 0x167c3af87af0b6e) (w 0x132e4eb88d28477 0x423c14c810b1af9 0x1daa28cc3cf079a 0x1ac417281010542)) (q (w 0x1cb41ff915705d6 0x27405085190e42 0x2fe436281eb0136 0x241c43c813d0c8a) (w 0xf446982c91296 0x2384c9670d5e 0x423c1fe83ff05f2 0x25cc391872d079a)))) (q (q (q (w 0xb2438481e90dda 0x1abc35688d3007a 0x257a000c8b912ce 0x1dbe4ac87098c72) (w 0xbac1868d0311d5 0x102c475477b807a 0x1c8c1e783d307b6 0x369c41247998dda)) (q (w 0x462c49e879d193a 0x212401e80bf01a2 0x1e6e04d879903d6 0x18ac357858b1911) (w 0x459a437c909129a 0x21bc32f8de10bf6 0x25643bd840d0702 0x247c31d863f12be))) (q (q (w 0x1c843d787251316 0x14740fd486f879e 0x227650285c08a3b 0x3aea4cbc909129a) (w 0x21224ebc909129a 0xf404d80d103d6 0x281688c85c493e7 0x257c31c89d712b1)) (q (w 0x265c4f98a0509ce 0xf3c39386c5129a 0x26c28f8192932f 0xd541e2853301c6) (w 0x309c5ad8d811c56 0x32ec357862b0cc6 0x224484894d0b16 0x322401e840d16a2)))))) (q (q (q (q (q (w 0x15344af89590ef6 0x247c437863b0c7e 0x1c8436287af132e 0x24244a683cf0e4e) (w 0x21be2708cc08a3f 0x43ac6d48edb1a0e 0xc144af8d8106b6 0x2c5441282ff061a)) (q (w 0xf4c1f1840b0812 0xf4484894d0a3e 0x16fc8438b188a3f 0x162c74f8dd31ea6) (w 0x1abc4ac84e9130a 0xbec32686390fba 0xff401e8909129a 0x139c88d45bf91d6))) (q (q (w 0x27cc4a685bf12be 0xe348b589648b7f 0x265e80f88b91902 0x18ec31f895f12b2) (w 0xff41c085bf123e 0x1c84362872d0f5e 0xf6c17583cf0e4e 0xf428f88eb1a06)) (q (w 0xff41c089968a3f 0x18fc396895f12b2 0xbac1e787210c76 0x16fe01e8d0307b6) (w 0x1de649e879d0ef1 0x309c173862b0f35 0x147c4a6910d0502 0xf43bd840d0816)))) (q (q (q (w 0x167c1618bca8f37 0x1dac3cd882507ea 0x2d443bc8b9b0da6 0x257c4ac877b0816) (w 0x1c9c31d863f0eca 0x147c49e803d079e 0x1dae48f85bf11d6 0xf4c205830d21f9)) (q (w 0x247c2df88eb0ed6 0xbb428e45bf807a 0x27cc87388491b86 0x1a042db87690de6) (w 0x10a23b5c95f0112 0x1dac41283e30b3e 0x360426b863912b2 0xc141858d7f12be))) (q (q (w 0x24f401e82ff061a 0x10a61fb85bf0a3e 0x10a42df879913e5 0x9745208ae48ed7) (w 0x10a401e876b05ce 0x2c1436289f28ed7 0x2d441e783f50e4e 0x1dac41283e30816)) (q (w 0x1dae214803d0b7e 0xfd412282b7005d 0x22401e840b16a2 0x1de61228f48805f) (w 0x10323bdc089007a 0x102c1f58d810502 0x1dec3cc89f305ce 0x10a401e85bf005e))))) (q (q (q (q (w 0x1a04329402f8ed6 0xabc63a442992be 0x16dc35784850b7f 0x9e45d085911a02) (w 0x10a4323892f07fa 0x1d5c3b2872d0f5e 0xf6c1e787270e42 0x24f401788eb1a06)) (q (w 0xbe4b388790a3e 0x40e2ac81031005 0x359a214c3ab0a5d 0xf44758d7f061a) (w 0x1dae01788d28a5f 0x147e14a851f11a5 0x259a3bdc3511485 0x4fc868479987b6))) (q (q (w 0x3a466188d2827f 0xd5c3ee479b871a 0xf426684d7123e 0x9940214357898e) (w 0x38d4261426384c6 0x1334177499785ce 0xbbe255803d0f3a 0x18a415f86591565)) (q (w 0x13365a58b290be2 0x16dc2978a8f07fd 0x1d6450c87350ebe 0x11cc497910f0b26) (w 0xf406882e9099a 0x14be0e082eb01d2 0x23ac511859f12cd 0xbbc31d895f061a)))) (q (q (q (w 0xbac01e852f123e 0x33243a88ba08a5f 0x147232cc0e912ce 0xc2c73b895f1b86) (w 0x19644758089061a 0xba42668473125e 0xbac01e894d01a2 0xa54297882505da)) (q (w 0x24ba28ec0e9005e 0xc34475896719ea 0x247c177863b12be 0xbac074803d0a3a) (w 0xbbc0ce8d4885df 0x462c0fc451d91a6 0x234c177819d0a3a 0x374486a42ef807a))) (q (q (w 0xf41778a4b0542 0x3a40ce802e8a3b 0xf452588d3052a 0x14bc28e8a5e8a5f) (w 0xba28ec2ef007a 0x265c33242a98552 0xe4437c892e8a5f 0x3a42fd860312ca)) (q (w 0x4f40fb465992ce 0x1e7237cc71f06da 0x1a0407485b71be6 0x25923a8c51d0ed2) (w 0x1be41c08391050a 0xbbc12989670ea2 0x256431d895f1006 0x1be628e891f0c7e))))))) (q (q (q (q (w 0xf437c8e051a95 0x2fd46c046f985de 0x290c1ed83510a5a 0x381414e8f0512ce) (w 0x99480f88eb05c2 0x3a401e89090112 0x247c31f895905de 0x94c70290d48a5b)) (q (w 0x1cb409e871706da 0xf41c587b303ee 0x209440182ef01d2 0x147429688b90df2) (w 0xaa614a82a88ea3 0xbbc074803d05c2 0x14b445c86f9104a 0x28fc57246f98a3a))) (q (q (w 0x23ac37c825d0cb2 0x200c177803d0ea2 0x18fc4ac863b12be 0x147429688b9123e) (w 0x19646e88dac8cb3 0x19a32cc2ef007a 0x1da45d085190dd2 0x16dc3908a19028a)) (q (w 0xf8c11d8c9d0dba 0x259c412892f1d3e 0x94c3ee879d036a 0xa541708eff186a) (w 0x22e432c819d005e 0x242448388790a5a 0xbbc074803d0592 0x256431d895f1006)))) (q (q (q (w 0x234c28e891f0c7e 0x26dc87a914c80cf 0x8ee033803d05de 0x1da43b086e90109) (w 0x259c74f83e30b6e 0x247c3ce863b005e 0x43d473287dd0476 0xf4164819d136e)) (q (w 0xbb441282ef01d2 0x462a042c8d300ce 0xaa401e82e51356 0xbb441282ef01d2) (w 0x19e04288d300ce 0x21617282950ed5 0x3a401e809b03ce 0x7aa11dc0671092))) (w 0x19c42480e90996 0x8ec4bf892e8553 0x212407482a911a6 0x23b80ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63140642222278934740290374474781638673),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(23,513442795932090394),(24,14496686215),(29,1425454),(30,1425522),(31,75264229494205337832972438),(32,14564114486),(33,1035928528602734689),(37,7969898747490334834823),(43,2535548817783202240660741470543901),(44,309514329630174497402702397472),(45,4237528169261099874800303179665015762296455185),(51,10671243361),(63,13872514559911175979096),(65,16616688715103144019930474951534026758),(66,6494042121953528250394),(68,1581239),(70,7121222421509420777611),(79,36574175444388092634726425),(81,37783396492999085485949016),(84,927828394320977935),(87,8855364983772758269967),(88,1582191371073917348503010435743750),(108,596756015529632172603612577935),(109,1026919683100868776),(113,132502896615563),(114,132506721845329),(116,933921),(122,136903090692231),(129,8523328073704783224921),(130,16617236399593237087901235419493253126),(135,282270278373146871828672757766),(136,2028471242300489109506482273075206),(137,66498742214450520209424524),(142,66801121355896757796577416),(148,126034796605192810220724249),(156,544757696146978173362172469387),(157,65289816381322892860866696),(159,136129065463146919049809389030130734678022),(165,14462490561363849658374),(167,571990867219176207610987880582),(185,132506722246861),(187,113261912318006),(189,8892344067807264653488),(208,86871887831067),(212,123615100291544634567647238),(214,11806479223652350337056),(220,8117414156034104262802),(221,8412728724089973891266),(234,8154433764214355206280),(242,37783211921949166198521888),(248,85222285762590),(279,873790146729820294),(280,873792345753075846),(281,873796743799586950),(282,124804368777350),(284,1085491219214647472),(285,157241974866017),(286,14905419600110310195234),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(296,107214464712872),(298,11437526291494759424041),(300,10847144907794660253719),(301,2535600816706162261670368614023197),(303,824256599686324359),(305,824254950284402785),(308,932352336927637648),(309,8523413684433464967302),(310,9187514500330670375112),(311,1035927981128999046),(317,277330306866150144393750085666),(318,13652184952592550117426),(322,1121528813870055600),(328,128102769434758),(329,8892371075658583056529),(332,1342097980676988938),(335,16108011567),(337,95669055742090),(339,2332719768173730046861926101008415),(342,25942769225122153660669548427196984680334556897306),(346,1026919682966642856),(348,6457139632106493821062),(354,15436726396),(355,61964385023750113577902234),(358,9150620989089882620001),(365,71335109796399563205386286),(366,517286689366230118061172669833153459150879),(378,1080969473349263407),(382,2271877479334687806636249575604240),(400,8855301948225745174700),(401,2535585955985303143781221217329166),(404,932332544376094855),(409,100067235717174),(410,11289920813158069854226),(411,11289920815357093109778),(413,12416606359),(414,12081062034),(415,12215279762),(417,9150296712868308394014),(418,13651613000388079149138),(420,8412634140800210690201),(421,6715331001493094449206),(422,9150409317152643817502),(423,113810125045895),(425,72846193301955953076748427),(426,114910240563337),(427,891775405966237777),(440,113812742217867),(442,7674777888649368551563),(443,869298093518168209),(444,1288115257482666006),(446,864778000343892001),(447,4685689757393953241241532473016346),(450,1117025214175879373),(457,11806208973589042167833),(462,126454038126616),(463,711654513233231905),(466,131956832206944),(467,1414224295265525810),(468,8264852999535111446559),(478,136905372278937),(481,1116998273120780440),(483,1116994424628682904),(484,614076899472173896322188918918),(494,1035941176275222675),(500,86444025787027068586999825),(504,12886450332),(505,1013431425616298014),(519,132504104698001),(528,810742502202245148),(529,14794739153262386675778),(532,833266547921461362),(535,1013423729102020743),(540,19647221500734295620403217),(541,72846193301955953278075019),(543,8855410050012112601245),(550,1035941177416278150),(552,5050916748228279694518374927654944),(559,68727127679037),(560,1049465171511754958),(562,8855446081008154804368),(563,75264524651106718908276895),(565,9150634525732053311656),(566,564567458592812495182448738452),(567,8855301933380123099169),(568,65289669010057027776749704),(570,9150670553429560754383),(572,96218878451854),(576,14027415695),(579,7600761162795520892959),(584,309514329630138465305336471574),(601,86441553675610017862246425),(602,30226244894692669982834698),(613,7650664475),(614,62569364446896191171780767),(616,1080987069696835665),(620,9150666050926625734753),(625,2211030263823540322784191168659484),(635,106114617516185),(645,14228807826),(648,8744747577974642131084),(649,7018003428641322255550518705471498),(650,86871888060443),(652,427412764922928884067844407826247804076038),(653,123708346933398),(655,8301805017432705990682),(661,72846340947973834647601346),(663,72845455409661261185933454),(667,8412584596254762442891),(686,297135835857880420980431011864),(696,9187564041576979857602),(697,12765709902292852555850),(698,123709622419576),(699,9187505493132019597506),(702,9187505488733100589209),(717,123315045737123898500644930),(724,15034196124),(725,12987016787981636984849),(728,87421510426766),(729,12987070831177367224400),(733,8412728721337838960785),(735,33853944681719847845167138),(741,23757373539),(742,1884387),(743,125903880405126),(744,8412584594056007590023),(750,16711983320),(756,1035941174060400774),(760,15235342503),(763,9187564042676491493576),(768,13282160193960348811304),(770,103916131229862),(773,75264524628593670587252920),(774,36573585072016539659739153),(775,554644894375979150562807726102),(776,39881302521181481522378353767756202124),(777,1117020816129196200),(778,131956428505135),(782,614085967080020912123780710544),(790,1639371844329504812),(793,6752323568832181616776),(794,75264524556531677361873069),(795,131957301805228),(802,1059731987518848873676346228762),(807,36574175444400737622622240),(808,1121530462734835865),(809,37783101264017565484982304),(810,74960559017599351705911430),(816,1085468127255675049),(821,126455515430942),(831,118761216139399),(832,68727127941213),(833,1008889889078911009),(834,36272091640008663909163026),(835,37781108803955435071840270),(836,1010270902270517682980363075634),(838,16645005529),(839,13825441839),(840,16443408564),(849,37781108803955435071840278),(856,14351864145614343323654),(857,1715937986266988600),(858,14499438098204019736582),(859,10671571097),(860,14647012050793696149510),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,309521584070576447955929595929),(866,3514655),(867,3547451),(868,3121523),(869,1085491219147350155),(870,1008893188419584033),(871,6494033123002691993736),(873,1040428282691068039),(875,33853944681716548974764042),(876,1085494517682217105),(879,3514649),(880,3547417),(882,3416349),(883,3514653),(884,3547421),(885,3121439),(888,136905573728409),(889,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(893,14499591248083033849922),(894,1783487031935615022),(895,96217939001483),(896,10884029392041627942946),(900,16107061351),(901,1117024664487215311),(902,3186995),(904,1121528812326477993),(905,932341339932188702),(906,1765472633426133038),(907,3383607),(909,3449143),(911,3547447),(912,3383611),(913,3416379),(916,1711498158918041660),(917,80273610948675),(922,3547457),(923,30831298194872739230449698),(924,936862535235526815),(925,1837530227464060974),(926,14647165200672710262850),(927,3219811),(928,14942313105852063088706),(929,15052993570294320398402),(930,10671538203),(931,1085497266461343889),(932,12986944727088460570656),(933,118761350357193),(934,1008911880117420065),(935,10671562894),(937,1292583126337929242),(939,3514715),(942,711649014735487006),(946,3514721),(947,1035908187906162790),(950,1080944184179867760),(951,16108011634),(953,136354878570616),(954,1117025214175502509),(956,1035927981665935533),(957,8523229028602338467990),(958,2535600816706162261670369016897568),(959,29319808829436374502596625),(960,1819515829424324652),(962,702641815480746012),(963,1116972981198831736),(964,871614365274764500812958007322),(965,3579064710499651502097),(966,123708951339206),(967,87421711728787),(968,3416435),(969,3449203),(972,62676525359163),(973,11806479223655638769719),(977,1121515068766748853),(978,11585118278274758623261),(981,596758433233301074223644803097),(982,16711803081),(984,3416445),(985,11806208973589243494429),(989,3383667),(993,132505983885488),(994,13892763783),(1011,684627416971264024),(1029,2454431560583041301546289728946210),(1030,9150287690829002579996),(1039,864778000343941153),(1046,1666466566462398514),(1047,1425511),(1063,940939013525403965817992208413),(1064,113810125070475),(1066,819735405792378934),(1068,80273610948666),(1070,864771402066083904),(1071,27808651527870649867649038),(1072,819738701105192983),(1074,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1079,8412728721340859228354),(1081,8117274542246028501131),(1083,990879339733221515),(1085,106114684657821),(1087,127007485771859),(1089,98967590600828),(1091,1040446976536535187),(1094,16926990841650492131713038),(1095,87421443186823),(1096,74960522092585459152912536),(1097,309521584070535900715876286496),(1098,932325396946477102),(1099,1121528813870399686),(1100,116010826260627),(1101,14020088512500852293692),(1102,1026944424864243906),(1103,7084373966059203543104),(1104,66498631664601462463430801),(1150,5050916748228279694518374927663136),(1205,16108011726),(1206,126453434687504),(1207,1026942225639678146),(1208,16108011694),(1209,3383583),(1210,309512515282083774287235506198),(1211,19647258430245742634549270),(1212,9150621011629736509529),(1213,594278926414552331282430550159),(1214,9150666047626010296409),(1215,10551947470165694996502),(1216,36574286124867380446691360),(1217,113813211979918),(1218,113813212225681),(1219,47153494035810481221148689),(1220,1292568830941724704),(1221,3449209),(1222,3088705),(1223,596758433233301089616807788576),(1224,1008859099196284955),(1225,1035907086716248113),(1226,1026940025743884441),(1228,819754099772031030),(1229,36574286124865180886564896),(1230,126450682552347),(1231,13023838195441448722446),(1232,1013426478417846350),(1233,3088695),(1234,114363102060679),(1235,2892091),(1236,8855148803293056737310),(1237,87421510426771),(1238,9187505493130475708561),(1239,132505111470256),(1240,8486326530506415587462),(1241,7637740263871517638790),(1242,74962256293719262832951494),(1243,96768768565387),(1244,1040456872140914830),(1245,8412692695292820635790),(1246,8412670175645416308881),(1247,1080949679992873053),(1248,87421711704206),(1249,8855301932278463569979),(1250,3732416480631746550397719739105311),(1251,1026932878515314823),(1252,10551947470165694996494),(1253,11806461178465904492561),(1254,1008911880251637793),(1255,932354533937168400),(1256,100615447625752),(1257,100615985512590),(1258,11437526296992653131814),(1260,1040455772025577647),(1261,1085495067303862445),(1262,109962371203209),(1263,14027399318),(1264,72846193301955953345216706),(1265,8855473095458623422634),(1266,10551974489564368805902),(1267,2629947),(1268,1085497268139466959),(1269,1040427732599685255),(1270,1044962122311065775),(1271,136904768422041),(1272,19647258394216945615552526),(1273,10552469933907461275674),(1274,123709018415257),(1275,309521584070576447957808676896),(1276,1715924790516776992),(1277,132506252411087),(1278,1026942225639629000),(1279,113811198828698),(1280,1013397337601638536),(1281,932356186829086859),(1282,8412728729037709107342),(1283,905310946544746632),(1284,13023964301730452537376),(1285,1445708812874547232),(1286,132504104665257),(1287,132506252411081),(1288,160949132097927575430135726094),(1289,1292586425543950368),(1290,309520072249192106574746091552),(1291,309521584070549411513952895005),(1292,3383643),(1293,1589821252104241226),(1294,11621863147636018077725),(1296,37783211917454912755327005),(1297,29319845686888028321480733),(1298,80273610948732),(1299,716158662817660986),(1300,106115221586076),(1301,127007553347786),(1302,15101296793),(1303,15436054641),(1304,29319845722916825407553568),(1305,8264857495984155508782),(1306,64080595611984007657504902),(1307,36574286084320138514333728),(1308,309519768837001462063827255318),(1309,1292563332980850710),(1310,2547999),(1311,132506721984685),(1312,106114617548957),(1313,1040432131183337622),(1314,9150593972441799458873),(1315,113810125045899),(1316,571997215223593968314449674379),(1318,14315123807345938333762),(1319,131955221053470),(1321,113262583488576),(1322,131955221332032),(1323,7084265876919165648943),(1324,824241204979908742),(1325,788217356300238987),(1326,1597590),(1327,932341340804694166),(1328,1085473625686343855),(1329,34758831188952601950732314),(1330,18136064257745605194104854),(1331,716155913233113112),(1332,3416411),(1333,118760544723082),(1334,1013424823445880910),(1335,869292043183980590),(1336,1085494517078286505),(1337,113810125045905),(1338,136905573990457),(1339,123708951339150),(1340,1013423729370587295),(1341,132504104575133),(1342,9187577559523090268385),(1343,62871780463815627174445190),(1345,8412728728487886078105),(1346,16108011715),(1347,596758433233301074223644999712),(1348,1040432130981970062),(1349,126457662914590),(1350,10469515325),(1352,113262583087151),(1353,113262583988288),(1354,15503745190),(1355,19647110820264355939139598),(1356,114363102478351),(1357,68010047157495888950247560),(1358,1085489020795371696),(1359,8892199937223676985390),(1360,118761551487123),(1361,14295441555),(1362,9150670557827942449320),(1364,1035914786183626779),(1365,16711983288),(1366,132505715417264),(1367,72543814295617704243101838),(1368,15033663581),(1369,131957301846188),(1370,1080987070167130256),(1371,1040445877024596103),(1372,11806208971939372072977),(1373,1116998273120780461),(1374,7084382987553988771984),(1375,14497112214),(1376,114363102126219),(1377,103916265373852),(1378,3121529),(1379,596749969571990183645884940344),(1380,896312544523829383),(1381,47150505307443287751524378),(1382,96768432914478),(1383,1121528813870252205),(1384,131951999377438),(1385,13872496542212319518776),(1386,13872496542762679066649),(1387,1116979576859156510),(1388,55617118538808251510825103),(1389,55616786497414924738887814),(1390,13651153631026661179442),(1391,571996609764109550677930729494),(1392,1116976274834137143),(1393,8117283551094550700171),(1395,8523269561548874702986),(1396,819690870202114073),(1397,8892357580805304344770),(1398,309521584070553912365539541018),(1399,113810125013127),(1400,14020088509751603503133),(1401,75264524646614667106132162),(1402,8264857500385557954656),(1403,96718529974000387191210001),(1404,113648177637742084650664052),(1405,96216797241383),(1406,7084369466306188484638),(1407,1116999922856960055),(1408,13651108582383788974135),(1409,111611101716619),(1411,96218677321870),(1412,11585073225236054728730),(1413,1121528813870244045),(1414,136353267228750),(1415,1085491220020134095),(1416,114363102503110),(1417,68009751991583457846370444),(1418,106115489980561),(1419,1589806406348177440),(1420,1116998272919207993),(1421,8412728722990328021142),(1422,123708951306390),(1423,8412728721340859244694),(1424,127007486197902),(1425,7084252354570109820987),(1426,14094229639),(1427,833266547921461338),(1428,936862535503962271),(1430,14496882823),(1431,14094508182),(1432,1080969475833340048),(1433,123709353934998),(1434,74962293209726508034818248),(1435,1026944424662892738),(1436,29319845736440270149992480),(1437,4462655056206179551408873255616652),(1438,116008946983050),(1439,972863291822096522),(1440,869293696008462383),(1441,716156463526002742),(1442,9187559539076260069576),(1443,9187577558973267247304),(1444,96218408665227),(1445,932356186829086879),(1446,1085491219147604166),(1447,132505043869835),(1448,12953493680),(1449,1855551773201891388),(1450,515043509754858294182025461899),(1451,1026944424125579409),(1452,7121294490098776285231),(1453,8892357587952331268290),(1454,136904768684244),(1455,87421510361227),(1456,15101264077),(1457,100617260679225),(1458,113811198828691),(1459,10671513742),(1460,12953518253),(1461,15101141148),(1462,113810125013131),(1463,1292586425544015904),(1464,3579078226246335963158),(1465,100615985438855),(1466,27808651491856696322809878),(1467,123709823754385),(1468,788217356300263559),(1469,136904298872982),(1470,16926990841650492131688462),(1471,11806479192865420607517),(1472,8486322025257252274310),(1473,1085497268139204777),(1474,7674741834561635860620),(1475,127008761110697),(1476,1121528813870252208),(1477,8412728726838417309849),(1478,132505110650929),(1479,8356867785704587415743947642249248),(1480,127558852821199),(1481,127008090218646),(1482,29319698112917294823981070),(1483,132505111232683),(1484,10551803340134145040406),(1485,96768768483467),(1486,1080990366487117992),(1487,127007687565462),(1488,12765709902292852490266),(1489,1008911880251703329),(1490,4198949041531298524770264944992278),(1491,29319845736440270149648410),(1492,1562812850090295378),(1493,900821639964467334),(1494,23576857725373137717116934),(1495,936862535235395729),(1496,9150670557827942711496),(1497,118761551290515),(1498,716158662482206859),(1499,959382729375531144),(1500,100615985447057),(1501,1085494518957400233),(1502,12987052816778052313120),(1503,106115221495953),(1504,1035946675645563080),(1505,113812742332555),(1506,6789090952341408063623),(1507,37782916774043986778521632),(1508,309517654397557380915957006361),(1510,309520072655047512639608127520),(1511,4612122915974116999197),(1512,1950076232918024206),(1513,14497235079),(1514,1040456872139874319),(1515,1693455172837998696),(1516,10470252679),(1517,1116980128896860280),(1518,1085497265521819817),(1519,136904768725208),(1520,29319845736435318991872026),(1521,616566683526024983688022450370),(1522,1116976274834145337),(1523,123709823778905),(1524,14094090329),(1526,8412728721340858810515),(1527,113259899052056),(1528,15436726330),(1529,7084346957107501006992),(1530,1040455771153162409),(1531,309521584070549411513952870417),(1532,100617059221639),(1533,1121530463808970968),(1534,37783211944481459865616416),(1535,7969930272687390818439),(1536,10552465377525772836886),(1537,12765561280205473407007),(1538,16107815036),(1539,123709823770769),(1540,127008090218519),(1541,1697892797673570336),(1542,710635919714376543991970873366),(1543,15101239504),(1544,132506990280809),(1545,127008090243279),(1546,37783211921946417352228890),(1547,1121528814205984976),(1548,10671538315),(1549,1008911879848984609),(1550,10551893412126692425745),(1551,127008090226895),(1552,96218408804491),(1553,9187559539076595646664),(1554,7969952822571901829256),(1555,1085497268072095913),(1556,131956831944768),(1557,58034896418080613427060769),(1558,132504104665233),(1559,37783396492986989851140125),(1560,7379494858986439647366),(1561,14564352146),(1562,7158129430352400441490),(1563,33853944717761840547381292),(1564,63140865388219903148654454255768895554),(1565,8523220016453804769414),(1566,1121521664494370987),(1567,127007485771922),(1568,10671497351),(1569,8523368653385798598790),(1570,32946106614362808659296262),(1571,12953518141),(1572,106114684625049),(1573,15101296853),(1574,12766119758996068589594),(1575,136903694680181),(1576,114857140314784724117061689),(1577,87421308977176),(1578,12765709898993713274909),(1579,13960339651),(1580,118761349963929),(1581,13872496542763148582935),(1582,3039579),(1583,35063091961364546388115530),(1584,66498742345067553988214924),(1585,9187559527530716823696),(1586,864778549764112448),(1587,106114214731921),(1588,1044962120431968425),(1589,11806353092076122865689),(1590,11806461196059701379097),(1591,127007485812883),(1592,136355548954671),(1593,14497251526),(1594,33853944681719847509622818),(1595,132506655146185),(1596,614090803558139176332473483398),(1597,1950141653927059482),(1598,127008089751687),(1599,29319845686869884500394006),(1601,101167351947411),(1602,8892357587951122882713),(1603,106114483200145),(1604,1085492869623152834),(1605,1666456664482406482),(1606,1712329),(1607,15503917257),(1608,972863841443668104),(1609,30225064158939170161885194),(1610,127008089825415),(1611,118761148637319),(1612,8412526041763293757582),(1613,8523422696578978332817),(1615,75264044999737504878420162),(1616,8560329705972183711912),(1617,100616455241874),(1618,127005875232903),(1619,1121523865061171369),(1620,136904701452438),(1621,100615985512595),(1622,8892357580805304238225),(1623,1121521666105114818),(1624,95669055742107),(1625,127008090022023),(1626,136902151110809),(1627,8412670175645214982294),(1628,118759269515411),(1629,9187564043226448634072),(1630,136905372664009),(1631,1044962122311000233),(1632,1026944424058912962),(1633,11806479192865622130720),(1634,131956831666206),(1635,53198934853679317580349574),(1636,11806479192865622065184),(1637,16711819465),(1638,1121528813869989969),(1639,16443408573),(1640,127007553347789),(1641,1080978273671422126),(1642,1080978273671397550),(1643,1121517817747218616),(1645,1026919682631073959),(1646,136904768463029),(1647,100615985504398),(1648,113810125013137),(1649,9150301219222755262584),(1650,111611974123661),(1651,75264044855604722401665196),(1652,116009685147786),(1653,118761148833927),(1654,113261911916591),(1655,1116992773347090489),(1656,74960116147105199498666038),(1657,8892204438073652748433),(1658,309514329630138468605683433504),(1659,869290946491195534),(1660,14020088505352482938909),(1661,1026934524561440903),(1662,10671472775),(1663,1121520016770121873),(1664,114859759342597481028821024),(1666,122407096840658888262115334),(1667,8412728729037172129949),(1668,68917073725758914401157277),(1669,106115221594269),(1670,13651153631026661310546),(1671,7121294492848293650486),(1672,990895282651816076),(1673,8597178146578054185105),(1674,1049465169229701254),(1675,7637771781922016583734),(1676,1040428282691272873),(1677,66498447057536491931697290),(1678,869296444452053046),(1679,11585253399457786454071),(1681,711654512695975969),(1682,114363102011527),(1683,1026944424662917323),(1684,19647258443765338347929626),(1685,116011765514386),(1686,873796744135131270),(1687,1026934526239301767),(1688,1035943376841785478),(1689,1040432681274695830),(1690,7158124910807975280774),(1691,113812541137055),(1692,87421308977242),(1693,8523368653386403037318),(1694,1040450275138724034),(1695,1040445324047597715),(1696,127007485845651),(1697,11806208973588706598929),(1698,107214598815896),(1699,67707557569739948162424879),(1702,5866749245605387747352),(1703,127008761307302),(1704,15436054575),(1705,8523413689381267292294),(1706,8486326528305781686406),(1707,19647221500728248306376718),(1708,1035949424827285704),(1709,72543814313632103021019278),(1710,11437499272096421175334),(1711,15369625702),(1712,127558852665510),(1713,596750272947444991838423187624),(1714,8486326528305781686415),(1716,1080990368299081867),(1717,113808983597131),(1718,7708172398804647232075067671666717),(1719,37783396497499936803749944),(1720,1121528813870399654),(1721,68917073748277462763585693),(1722,68917073748281311054282909),(1723,1040445877024710791),(1724,927828395126538267),(1728,98967590600818),(1729,8412584591307564245127),(1730,98967590600762),(1731,96217938993287),(1732,8412526042313250930856),(1733,1589834447854518322),(1734,14832787611),(1735,810742502202261534),(1736,864790096045736000),(1737,7084337941660231131200),(1738,7158151948349799022735),(1739,101716571013289),(1740,100616455315603),(1741,127007485706379),(1742,1080990364205138054),(1743,5866744738157469376545),(1744,1116976276981891161),(1745,123155772055610),(1746,69520060742900351029821599),(1747,10671595667),(1748,1013422628717961364),(1749,788217355763310608),(1751,824246152782233734),(1752,100617260753031),(1753,1013423729169129617),(1754,16711950531),(1755,9150233644883486842959),(1756,8892357570357997478059),(1757,14020228126288726818876),(1758,123709555376284),(1759,53199082445646305766228104),(1760,11745353863),(1762,14832705692),(1763,136905372475561),(1764,7969939295830436675730),(1765,1040428282691182727),(1766,6457072074813548388382),(1767,8412728724089973784721),(1768,96768768532615),(1770,129757808771242),(1771,15435513903),(1772,1008923428546789520),(1773,12987016787981905813536),(1774,8892141388778314014750),(1775,7969898747490334834833),(1776,1121528814205984944),(1777,477896845173195353846318374943),(1778,708154901664426648692720926751),(1779,72846193360509896266252482),(1780,9187564032778806075537),(1781,8486475167988299972808),(1782,1117024664621359272),(1783,131957033476281),(1784,86867928915998),(1786,131951998918686),(1787,1013423729169260689),(1788,130872714015405558066536474),(1789,5829855740962542395422),(1790,13490135175),(1791,134704671383702),(1792,932341891298746414),(1793,9187564043223428407462),(1794,96768768655499),(1795,101167352152230),(1796,941344690761965702),(1797,7121294485151041167390),(1798,132506252288153),(1799,114852565094406981922807837),(1800,9187347845151808798750),(1801,128104850071694),(1802,7158124917955807551622),(1803,136902151209113),(1804,896308694488260742),(1805,1035926881885814831),(1806,68916298863415429503811720),(1807,8892199938323725557814),(1808,7121262966551994310710),(1809,1013429225384230936),(1810,7969822201690302128264),(1811,69289822828910869351608530264234631194),(1812,87421443252359),(1813,72846193220876314833387662),(1814,75264524642111064458494120),(1815,37783211921949165929889821),(1816,91819892392071),(1817,136904768495797),(1818,128106460790951),(1819,927820696397815889),(1820,111612242813070),(1821,114912791191690),(1822,1008911880251736097),(1823,7084373966058666639424),(1824,96218407903247),(1825,16175112368),(1826,13909362977973501091862),(1827,101167351849095),(1828,100615985537171),(1829,299616551934913580619228512281),(1830,7084252339176946802713),(1831,936852637952909448),(1832,58639654561377445085495434),(1833,932350687727312960),(1834,101167351980179),(1835,87421711663243),(1836,96217939026059),(1837,8855450582408893153424),(1838,100615985512601),(1839,1121530463808970936),(1840,58639691477383589835980938),(1841,1414215499172503594),(1842,96217938968721),(1843,869293696008462448),(1844,936862533691826311),(1845,828762948898177171),(1846,1121523862846480534),(1847,7121271967152904314910),(1848,116010759012502),(1849,47153494062834282639138847),(1850,106114617548942),(1851,8412584591307564245134),(1852,101167352111273),(1853,72845455328593169156866193),(1854,1116991675178483832),(1855,1040432681274695839),(1856,13087727775),(1858,6715326496793754263686),(1859,96768768712870),(1860,1085473625417834557),(1861,101167352135833),(1862,1085495068780265643),(1863,8412728729038312980637),(1864,702645114417717281),(1865,124806650757288),(1866,7674777866107433869448),(1867,85763987578907),(1868,16443400372),(1869,711647914283884559),(1870,1116978477884440669),(1871,10469916765),(1872,9150404784419448447030),(1873,96217938993297),(1874,68915892990005414580166795),(1875,101167352135827),(1876,136904701386921),(1877,1026942225169875094),(1878,1040432681274720431),(1879,1040437628540108969),(1880,136904768422068),(1881,1013428676367556761),(1882,131951059656720),(1883,11437499272096421175318),(1884,1121521114201645228),(1886,7969934784534295027859),(1887,810742502202212376),(1888,1026919682631098536),(1889,927840490828922958),(1890,7600923335263932358715),(1891,1288115257482665998),(1892,1292596872448065586),(1893,1769667),(1894,1035908187906162735),(1895,114363102011531),(1896,96768767647783),(1897,8412710711890152063111),(1898,1008905284121591904),(1899,47153494062834282639663137),(1900,702645114417979425),(1901,66498447197157976588845200),(1902,711654509138894875),(1903,1040432681274695833),(1904,1008893188151312417),(1905,13893132430),(1906,132504104665263),(1907,1035926881885814886),(1908,3579078221848289452046),(1909,1080927140004159539),(1910,702640711069343769),(1911,594269253126143733122208104478),(1912,113810125037703),(1913,11806208974138932191257),(1914,94911671369464737698267180),(1915,123159127523375),(1916,13282160193960348950568),(1917,1085495068377850032),(1918,9187406391946964574286),(1919,1085463728873529489),(1920,106115489964177),(1921,5030631862747612108302154076405898),(1923,1040432681274515591),(1924,123617129618052973334986786),(1925,6936682921528617214091),(1926,87421711753363),(1927,96217939001489),(1928,96768768458891),(1929,106390084321065885076029457),(1930,932345739992227975),(1931,87421711687819),(1932,878288799226003489),(1933,37783396492986988307603485),(1934,123709555335313),(1935,932341340804661275),(1936,8412728714190879137937),(1937,716158662683549838),(1938,113260301500443),(1939,106115490029721),(1940,106115020071065),(1941,1841997539315113994),(1942,18136064199188363872485390),(1943,50478224155869445255217178),(1944,9187491977384999534737),(1945,117570471175457090184601610),(1946,69823288434587174737920102),(1947,8412728728487684751513),(1948,8597218666330316988586),(1949,12765583798204147130397),(1950,68917073743777711762456721),(1951,1013427026764472460),(1952,8412728728487013326993),(1953,11843327642267988451354),(1954,114363102503054),(1955,702640713217318928),(1957,126454440779806),(1959,14020088509750865256508),(1960,9187505493131415617730),(1961,9187505493131415535773),(1962,1085495068646301872),(1963,10552217703737335218207),(1964,8892267487368790024334),(1965,113263389532303),(1966,37783396492999085485940824),(1967,16443400338),(1968,136905372786883),(1969,309514329630174494103362068497),(1970,1562782060006227994),(1971,702628070175957020),(1972,1035907084434268175),(1973,136347495702621),(1974,936862535235281035),(1975,96768164479022),(1976,309521584070553915114117136413),(1977,11806208971389213605905),(1978,70427898814747242390536340),(1979,1121528813870096557),(1980,932341341542989959),(1981,15436726319),(1982,106394622638973023098249248),(1983,1121528812259319953),(1984,12987070831177367224352),(1985,972892981723054215),(1986,16107814959),(1987,7158165463545855164550),(1988,1288116363168317454),(1989,8265136755452319170704),(1990,1425487),(1991,1080949679992610877),(1992,1080949679992332315),(1993,37782289463144991374442527),(1994,927827290380263451),(1995,11585046203638290464813),(1996,206716307021912),(1997,13824901167),(1998,1121528813870317752),(1999,15571148995),(2000,1026944423119003793),(2001,10604470407),(2002,100059182260251),(2003,8117490716677812420753),(2004,6789217056979600720008),(2005,127006680727726),(2006,62265546463902608049389646),(2007,702640713217089569),(2008,44131105699797613446176793),(2009,995412625906122888),(2010,74960116241692341310070841),(2011,7969952807728763314312),(2012,67705712670180088998838368),(2013,1080962878159519856),(2014,8265069192108703334433),(2015,126456722620463),(2016,8265069192108837552161),(2017,113811735699591),(2018,131954280882240),(2019,702614872076328991),(2020,10551803340134145040398),(2021,136904768495769),(2022,828748653367812232),(2023,86871821664399),(2024,85770296336442),(2025,616564265231213465769741877280),(2026,1121522214183026840),(2027,927828394523099279),(2028,711654511353274393),(2029,16107815086),(2030,1080944184179867727),(2031,131956428505167),(2032,131956429406304),(2033,1008893188419747873),(2034,8855301930079440609313),(2035,96722920871102612439957536),(2036,711652310518341665),(2037,98967590600794),(2038,8855148809893817745441),(2039,711654513232846881),(2040,9150512885652569923662),(2041,1116976276981882938),(2042,67706967192906584519057504),(2043,810742502202146832),(2044,1116976278793887833),(2045,1116978477548707933),(2046,16711950544),(2047,8412728721890614984857),(2049,927847637989859375),(2050,113260167028764),(2051,136902151053457),(2052,16107815002),(2053,1035913683047768091),(2054,4543737650481146651058823999266847),(2055,9150593972440189042721),(2056,7600761203479598972961),(2057,8855139800492855271457),(2058,113813212414094),(2059,74962256293718160435437736),(2060,869295894763380881),(2061,37887480772766443021092091777892057224),(2062,869298643206905946),(2063,1040432681274704047),(2064,1085473625686343726),(2065,126458871267424),(2066,72543186845076880935141488),(2067,8321753115),(2068,10552186154348875866134),(2069,9150593986187239162008),(2070,124806851911818),(2071,9150454355355390673048),(2072,1080980472493310064),(2073,557138306461838821665126088838),(2074,136355549855864),(2075,9150449851754554531870),(2076,1035896640617848925),(2078,13892837511),(2079,16108011578),(2080,16108011644),(2081,309512818472836928721450778650),(2082,8486367051903113371681),(2083,1425521),(2085,8301845566324644954248),(2086,58034269170230913495998497),(2087,702645109116059681),(2088,16107143247),(2089,16107814970),(2090,972877035583225992),(2091,12765561280206010277919),(2092,1116998272918437945),(2093,27808651527885493341773846),(2094,69521204549132506755227802),(2095,1008911880251195425),(2096,8265069192107898028065),(2097,136902151151773),(2098,864778000343449633),(2099,864778000343957537),(2100,1040450272990978183),(2101,15369617521),(2102,571996609764109550677863374870),(2103,878307482668359705),(2104,72846193360510446021918877),(2105,15034196169),(2106,75264524538501884481355806),(2107,126457663193152),(2108,15436726362),(2109,8265010636518528974944),(2110,9150666030035837517881),(2111,72846045642420674144436257),(2112,9187564039375808602208),(2114,123709555286161),(2116,136901480038553),(2117,136355548954703),(2118,96718677800160054364004384),(2119,1414190210337841178),(2120,1085463728604979342),(2121,864774697379110967),(2122,15101198489),(2123,127008761045127),(2124,68916298863400586096828552),(2125,10551893430268634284049),(2126,1022417732472496279),(2127,945857636842258569),(2128,7084369466307731963937),(2129,131953609793590),(2130,8855446047466539458593),(2131,113256207982670),(2132,8264961087019841667105),(2133,1121528812326723753),(2134,37783396492986988307562525),(2135,8523422706478744092829),(2136,1121528812863496361),(2137,1121515068766822581),(2138,132504104607790),(2139,309502843506551433487194472470),(2140,7084198277837396107289),(2141,8412710711890084954310),(2142,1035913684591624253),(2143,136905574064312),(2144,10551893412126692392977),(2145,616563963442849775532719087750),(2146,1171591),(2148,8523368653385798639754),(2149,8412728728488221622417),(2150,1121528813870317779),(2151,8117274542246028517515),(2152,123314123386405014953541657),(2153,75264192533143952200892568),(2157,309512515282083774287235506190),(2159,101167352160403),(2160,100617193644201),(2161,1121528813869990061),(2162,1080944184179867695),(2165,13825359985),(2167,40047618242778414478615080542409965708),(2168,7084247865269100265536),(2171,37887237383853617200278203406392328328),(2173,1044962122311065646),(2175,27506087995559712257204238),(2176,995414279200170137),(2177,1292566082363932698),(2178,1085494517749383337),(2179,8117274542246364078220),(2180,1040428282691264654),(2181,12987016787981905428497),(2182,8412584596254762442899),(2183,12765583798203610259485),(2184,1040445325121503367),(2185,72846193360509895662207170),(2187,117269494288329120636485649),(2190,72542633514826559015665803),(2191,1080964526017429616),(2192,69519950035413760782483590),(2193,123708950913169),(2194,131948911779867),(2195,74961665804228828026634297),(2196,8892357563211104788655),(2197,1085494515534741673),(2199,93469629595694),(2200,2398324455051618361358),(2201,67706967156870089911959585),(2202,8486511167094544711713),(2203,136903359135890),(2204,123155906273310),(2205,132506520658095),(2206,10552249264673216790542),(2207,131956428562528),(2208,106115221528721),(2209,2957667),(2210,13960241230),(2211,106115221545105),(2212,136904701403248),(2213,7637821337461775802507),(2215,72544035629520591403606171),(2216,113811735830687),(2217,11584848044704661848090),(2218,8276094665860160089353458796740640),(2220,30225064172451068555624458),(2221,6368924221690545833409223779008552),(2222,75264524642111067210186946),(2223,8855148809891133005857),(2224,8523422706477603299522),(2225,12987485177736650776608),(2226,7140264880331903830846431583010842),(2228,136355549659256),(2229,1121528813870227632),(2230,8265006121922442043416),(2231,8264843959344669401113),(2232,136128400686889749762659555718424179056646),(2234,864775251229229120),(2235,8412728721890346549405),(2236,58034306113265254154682432),(2237,113812742463627),(2238,127007485976715),(2239,8523368653385798901894),(2240,1589803657770450986),(2241,87421711753355),(2242,716157013416091783),(2243,100617059246215),(2244,12765556771658043711519),(2246,648586519216644111),(2247,569500175253295125633465442336),(2249,106115221495945),(2251,9187505493132220842129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf41728295005d 0x3c4c4b342a981d2 0x6c415480c30fba 0x19c42480e9007a) (w 0x1d7c49788d312be 0x2592154c23b12e6 0x164408185b7199a 0x259c49780e91f02)) (q (w 0x8ec4b9875f0552 0x2f840d888d28207 0x247c4b3892f0b22 0x19c42480e90206) (w 0x1bb43d880008207 0xb9406189f30fba 0x6c401783db052a 0x23ac49788d30b22))) (q (q (w 0x212407483650112 0x259c31f891f00ce 0x601e810312b2 0xa5449781b1005d) (w 0x2124074803d05ca 0x3942db423b80ce 0x25cc14a875f1e72 0x16440d889c9005e)) (q (w 0x234c11d809b125e 0x259c033884901d2 0x40c4ac863912be 0xf2000c001007a) (w 0x234a042c0e9010a 0xc3447589671992 0x401e80e905d6 0x7ac4b9872d01cb)))) (q (q (q (w 0x40e033884901d2 0x167c0e281270329 0x1a1211dc0e9104a 0xd9c08585170d2a) (w 0x14641e686af0d56 0x241c43c845f11a6 0x28418688eb0592 0x1cbc3d88721013a)) (q (w 0x394396897303d2 0x401e830f0fba 0x19c42480e90206 0x1e641e642a992ce) (w 0xa6438286b90216 0xb244838879005e 0x25cc0f48721007a 0xa66033884901d2))) (q (q (w 0xa411d8135032d 0x177c1b28b8112ce 0x1afc387873b066a 0xba41e6810b0006) (w 0xbc14c829507ae 0xb24483887911a6 0xc246c083410c8e 0x274050809b0606)) (q (w 0xc3c3ee8103014e 0x1cbc37287210a9a 0x1cb44b981e9027a 0xc3447582a90802) (w 0x3a400082eb007a 0x1512001c0671092 0x4fc4b284830c16 0x21e400188030ab2))))) (q (q (q (q (w 0x2844a6894b120e 0xc3c3ee8103013a 0x25cc0f4813d0a9a 0x23ac15484010e5a) (w 0x4175803d061a 0xe033884901d2 0x156445c83a312c9 0xbe03388490286)) (q (w 0x445c35f859b0b6d 0x3ccc0a385550a9e 0x10a41da88b912ca 0xc4b3802f1006) (w 0x1ccc4b9876503d2 0x21e415484010e5a 0xbac074894b120e 0xc246c0830d11d6))) (q (q (w 0x40c04e80a10606 0x401e830f0fba 0x24ba000c0671092 0x392001c0e91f02) (w 0x259c00187690e6a 0x2f5430740018002 0x16bc074894d172a 0x18ec48f80671092)) (q (w 0x44af863912b2 0xc22283568007 0x18e44ac863b123e 0x307a001c00112be) (w 0x247c001854d098e 0x257c31c89590c76 0x1a0463f402f8002 0x259c033884901d2)))) (q (q (q (w 0xc2a68c09005e 0x18ec31c891f12b2 0x2122000c00112be 0x600080670996) (w 0x2a1c2a690bb0b79 0x195c4b28629071a 0x225c16c88b90cb6 0x31dc2fc89d90be6)) (q (w 0xc3447580e9129a 0xe01e8001127a 0x150463985251911 0x449e8909129a) (w 0x13b43d58964805f 0x15a459b85671006 0x253430b802f0a9a 0x449e80e91212))) (q (q (w 0xf418688eb0006 0x22e476f88028007 0xe0401e838d0736 0x25942b38f9c805f) (w 0x449e8381005e 0x29f41ae8f9c805f 0x5a41f440678ace 0x3a401e8a43027a)) (q (w 0x3a7c02d843881cb 0x321450088251dba 0xd6c1a880e50786 0x191c1648909129a) (w 0x25cc01e8001127a 0x1cbc3d886e50e5a 0x24bc074802f0802 0x3964b388eb07b6)))))) (q (q (q (q (q (w 0xfc474f81a71c4d 0x24bc4b380e9104a 0x341c644410391a6 0x234c03380e50206) (w 0x247c01784010e5e 0x1104225844500a2 0x23ac6c087dd0006 0xc341848303061e)) (q (w 0x3a401e8909129a 0xe1758001127a 0x2cda017c28b18d1 0xad4888917f0f1a) (w 0x247c2228b31005e 0xf4484894d0c76 0xc4af8001127a 0x45846838eda805f))) (q (q (w 0xfac204835b1b52 0xbc17f83051b02 0xf4484894d1f42 0x310a072c001127a) (w 0x170427f8a491da6 0x1e32081cb371982 0xc2c08190eb088a 0x449e8909129a)) (q (w 0x40e001895f007a 0x247c6fb8d271e39 0x2dac081802f0c76 0x24f401e894d01ca) (w 0xe001895f0002 0x24f44a689091911 0x1e6c475402f8002 0x36043dc8b510e6a)))) (q (q (q (w 0x22e431586311b76 0x120413285f10c52 0x147c04282e11a32 0x234c0d383e30b8a) (w 0x341c29288250a82 0x24bc647843712ca 0xbc3e18a9d1976 0x24f40748909129a)) (q (w 0x259c001803d0002 0x18ec8bf891e805f 0x41a4017895f1212 0x2c42001c03d0006) (w 0x18ec48f84450376 0x257c0018b370abe 0x24f4484894d005e 0x3d6c31440038002))) (q (q (w 0x198c2f684ed09ce 0x122436b402f8cbe 0x2f1c2c382ab00d2 0xf6664872d1432) (w 0x24f2042ca9d20e1 0x1dba072c0010ace 0x11d448f40e98006 0x253407480e50c7e)) (q (w 0xc4ac8001127a 0x25341c28b3681cb 0x394000893d0006 0x449e85671212) (w 0x39600189590e12 0x24f431f89fb123d 0x39400189590002 0x600189590e12))))) (q (q (q (q (w 0x75a001c07321e1 0x3ab4132860506b6 0xc0c7e240e580d6 0x213c40980e51b22) (w 0x1bb43918a690f62 0x23bc46f81b103de 0x20d406488dd0002 0x4f445f8d9310ba)) (q (w 0xb8404d8ead1b2e 0x290c544800304ca 0xe52181630112 0x236c00182a11ca1) (w 0xe6d8808904ca 0xcf419d8def1971 0x39612583031c0e 0x447403b86570c51))) (q (q (w 0x39406d83390486 0x239446d89ed212e 0x438400182650112 0x19dc76440e59512) (w 0x81c47688ef03da 0x2d43f78e030f96 0x4f4696815d223a 0x36546518e47106a)) (q (w 0x236c06d833906a2 0xc193826511ca 0x3a604d80890002 0xcec0928b9f14a5) (w 0xc0c703833d11d2 0x3942e480e90496 0x22400182651512 0x227c65140e5a1c2)))) (q (q (q (w 0x39415082b50672 0x99404488e521c2 0x188c5fa40e58006 0xb841a8829d01b6) (w 0x239400180e5203e 0xe044888904ca 0x396044816b1c7d 0x191c31e80031851)) (q (w 0x40e31d880081d3 0x6ec5ad813f8fea 0x1fb211dc7f30ffa 0xec18687ef07b6) (w 0x2ec466887f50c86 0x1ec4354862b0cc6 0x5cc2fd86970f42 0x2cdc2b2854d0d26))) (q (q (w 0x157c11d87fd0fe6 0x1fd466887fe8533 0xa64400863b0c72 0x1ff43f98b370476) (w 0xe1423a423b8abe 0xa6431c88008533 0x6ec23d8a2b0ffe 0x1fcc59b85670fea)) (q (w 0x322214cc55f0ffa 0x226a154c7fd0fe6 0x1a5c3d087b10476 0x162c40380010cee) (w 0x15340b985fb0552 0x20143fe87f3166e 0x5ce14c81030ace 0x27ea11dcfa10f79))))))) (q (q (q (q (q (q (w 0xa663ff8bef02e6 0x1ffa154c42d0875 0x139c69e42d997de 0xbbe32187e885db) (w 0x3ab219ac1730b89 0x8645cc433b864e 0x1fac379800313a2 0x4f47078f1b0f72)) (q (w 0x1f8c2a286430fda 0x201464485a30a4a 0x5cc14c82ed0fea 0x1ef43fe87f316b6) (w 0x201c000833509f2 0x32ec0b985c085db 0x5cc14c87fd05da 0x45fc3fa42998fee))) (q (q (w 0x18f431d87ff0076 0x14176c7f30c72 0xcd614c880102e6 0x7f414c8a671001) (w 0xe721a0c33518a6 0x151409187e7192a 0xd0419a817318a6 0x1f9c64a914e86af)) (q (w 0xec2a485450246 0x5cc19a8c5306ae 0xa9a19ac2990682 0x1fac2e487f7065e) (w 0x2f4c65990970a06 0x18ec17687ff0076 0x20040b986390c7a 0x419a87e50532)))) (q (q (q (w 0xd061c0901e8533 0x8ea14cc2990fd9 0x1fcc3fe9067041a 0x8ee19a87e50fde) (w 0xd5e1ed8c511985 0x318a1b3c50b1b91 0x3b441e5439d893e 0x1c7c36383c39aba)) (q (w 0x6d411843e9865e 0x164482143f1836e 0x16342c78a4c8853 0x10ee6d387e68873) (w 0x2b8a220cf171882 0x24c5c241398272 0x45b2225c4df202a 0x1fe47f483f70882))) (q (q (w 0x401c75f445f8d06 0xbbe17787f48903 0x18f43fa8b4f1001 0xc2c61a44cb8c86) (w 0x7e403c84cb0fd2 0x31043f987e70166 0x2fc06082ee8997 0x3fbc265816103f6)) (q (w 0xbbe3fc845f0fde 0xea265c2990ff1 0x2d6c7a945199dee 0x45746ac451d8b46) (w 0xa6228fcecb0bba 0x15ec589452d8286 0x2dea2decf311b9e 0x139c0bd45f18a06))))) (q (q (q (q (w 0x181627384c082f7 0x106420d8b4d11e5 0x185e60681e88c1f 0x195e5b381bd03f1) (w 0x109432cc5671781 0xc743a34681883a 0x10cc21a85ac8d07 0xdf2219c5bb180e)) (q (w 0x419c31d88dd2246 0x3c6c47644359c7a 0xc3c0018b89114a 0x237483b8a930c86) (w 0x237c27c88ef2246 0x204c71e906706fa 0x16ec21a88e88b77 0x121c46e44358002))) (q (q (w 0x38341f98f40890f 0x3e4c46245bb9072 0x1a1632189231226 0x39ba34ac45f0fdd) (w 0x378c6c746b99c22 0x1b761858cb48daf 0x3b6a21ac435117d 0xd6c1ac81e10946)) (q (w 0x1f0410487bc8df3 0x87c10687e48e0b 0xf6c1e647058e0a 0xe0c8ad47098362) (w 0x3a1a387c279065e 0xf6c191473b8606 0x133c50990c08ea3 0x2c3485389808ed7)))) (q (q (q (w 0x1e666fd884a8edf 0x37fa3cdc9c311a1 0x1bc4844815d0ade 0x6d43a6479d875e) (w 0x1eae0fd81f70182 0xa123dec0d11371 0x396c2854285861a 0x1f8e7fc89408fbb)) (q (w 0x2d723f4c38d1ee1 0x1e923fec5450a12 0x3e044704803943a 0x1c9c476876516f6) (w 0x15143d28f1b0a9a 0x40918813065e 0x23bc46f81f7036a 0x7ea412cc65117e))) (q (q (w 0x209663288251b26 0x204a43cc0c503f5 0x1bfc72c819d216e 0x23bc1978879027a) (w 0x20946108253117e 0xa845c048258002 0x41da43cc005018a 0x15a411d48899ca6)) (q (w 0x204c3a685450426 0x364c3e58da70246 0x8ee0fb81fb017e 0x23743e5830f1f89) (w 0x1fbc4098b210426 0x396437f807b136e 0x8ec6328157018a 0x45b211dc8251112)))))) (q (q (q (q (q (w 0xcbc0004889866a 0x26dc0ce82eb1596 0x3bb41c587851e1e 0x5848278889042a) (w 0x15d2444c16702ae 0x109c765854d15be 0x5c4368e150832 0x8d41c5821f0446)) (q (w 0x59c4448e5918a6 0x1f9a444c13d02c2 0x87c4368325190a 0x173c120823f186a) (w 0x369c1f88dab1856 0x173e06580c5017e 0x151409189871b55 0x1d3477683350ad2))) (q (q (w 0x2fc06280cb0b9e 0x222452e81f703f6 0xbac6fc8768866b 0x1fb22e7ca310b6a) (w 0x2f3c1c590590ade 0x31643f648898a9a 0x2f3c5d3838b0a06 0x1742458512913f)) (q (w 0x1d942c381c71bb6 0x1cbc3998a190dca 0x31ac71788d10e5a 0x3fcc1c5855711fa) (w 0x222444f874f0fda 0x232446b8811118e 0x2ac411d8a8d066a 0x18ec8a4890c80bb)))) (q (q (q (w 0x122e20f88f320da 0x1cb420082eb1e21 0x3084129836d0e2e 0xcd452d813d018a) (w 0x23540338e2a9113 0x204431d8a1711a2 0x231446b88c700ba 0x1cb438b8d5d119a)) (q (w 0x2c1c17583fd04a6 0x26dc5468b2105d2 0x6740db807b00f2 0x31400883351112) (w 0x1c5c75b405d86ca 0x17b461040678e5a 0x55c1c581028bdb 0x1741c587f514b6))) (q (q (w 0x40e52d815707ee 0x2c647ce82ed1001 0xe041b281570a7a 0x1742f9838b03f6) (w 0xbb61fb80c5000a 0x1cb41e5915907fd 0x17ce38c87170e46 0xba46a780790205)) (q (w 0xf6c2f9836f04a6 0x1a541978603100e 0x1fec02a80c505da 0x2c643f382990fda) (w 0xb241c583830712 0x55c0b0813d212e 0x28e2081c16907ee 0x17442c8a25066a))))) (q (q (q (q (w 0x58409e90970206 0x37ac5e0405d87ee 0x77e09981de8207 0x772176c3811d11) (w 0x7ba2f9cd11037e 0x39c42a247e79476 0x2226111845e8ff7 0x215244fcc411f71)) (q (w 0x1f1c6d38f171882 0x22e610582211062 0x234e6c680410a89 0x23961098b770f8d) (w 0x1aaa475c42b2055 0x138e33b889b09c6 0x97418380bf05cd 0x241e31e88b6860f))) (q (q (w 0x21c5a14909910a 0xd2a48fc1f501f2 0x28b4457492f9c52 0x2d844728e22927b) (w 0xc2c48448e5901e 0x3162484c40d185a 0x3c047278a29031e 0x1f1c10b87eb0496)) (q (w 0x203c10288310436 0x347456c840c9297 0x7ec09181151296 0x38a45a1885503ee) (w 0x86c3e382170fd6 0x203c45782051062 0x252c059874e9297 0x86c3e382051062)))) (q (q (q (w 0x239445782170fd6 0x3bc3a7494b901e 0x256685188aa929b 0x1f1c4a584df195a) (w 0x10c447288af0436 0x239640788a91166 0x18ec31e8e011155 0x257e67688849297)) (q (w 0x252c45b8eff09d6 0x10342058d1d056e 0x252c45b494d929a 0xadc161894b8cc6) (w 0x2534206840b1a3a 0xc4468e8908929b 0x312c8654909929a 0x24243f58217115e))) (q (q (w 0x242640788a91166 0x86c3f58f37115d 0x22cc48487c70426 0x2396472880f1152) (w 0x1fac4578f410f8d 0x20c40ff82050402 0x203c45488b311ca 0x3fa484c5a911cb)) (q (w 0x2d824a6c40d031e 0x428a4b2c9090082 0x23942d68c0f09f2 0x10cc45589651212) (w 0x1d3c3f544339212 0x203c21987c70426 0x84c84a87ea92cb 0x203c48484330f8e)))))))) (q (q (q (q (q (q (q (w 0x55c54d86b692cf 0x3acc1aa81d50762 0x1fac4b2896712de 0x22cc21987c70426) (w 0x242440788e51152 0x3c7427c895883ab 0x1f1c219c5690b8a 0x24240ff87eb0402)) (q (w 0x7560ea8831101e 0x3d042b491011b79 0x20c410a87eb1152 0x22bc10c87c70406) (w 0x203c0ea88a5043a 0x4742e341d59166 0x22cc70e411d9716 0x42a445242199152))) (q (q (w 0x4d40e48e21123e 0x3f4049811d0432 0x75445488b301f2 0x22948c290a88433) (w 0x724097840510aa 0x7460ea808703a2 0x128c45488b31c3a 0x3edc6e740f381e6)) (q (w 0x22cc25180f31716 0x3882079c1d51152 0x2b8c5a148e587d6 0x228447288a52152) (w 0x22cc0cd819112de 0x16c2450c1d51152 0x388445290a9125e 0x3dc79088a1026a)))) (q (q (q (w 0x22a4459821901e6 0x2e442a421983aa 0x103445248a18166 0x3bc09788a12152) (w 0x22a40ea8f210432 0xb442a40ef9166 0x644472c0730236 0x22cc07980ef21ee)) (q (w 0x3be10c81d51152 0xcca079c0410335 0x22ac0168855016a 0x754079812f1a2e) (w 0x15a485443338432 0x742484ce21114a 0x22cc07f8093023a 0x3cc07781d51152))) (q (q (w 0x228419981991212 0x8640798135025e 0x406c0f040ef83aa 0xec41db8e211a1e) (w 0x61c0ea88a91166 0x32b419040f3831a 0x228208ec0f701f2 0x42a4732811d1b4e)) (q (w 0x24c07988a51576 0x15a42b1856f132a 0x61c0ea88a91166 0xd644cc40f381de) (w 0x461442a41d1850e 0x2d0c0c9812f0392 0x7260ea808701e6 0x86609b81d31e79))))) (q (q (q (q (w 0x21c0ad815110a9 0x22a40ea82190326 0x22940e490a91166 0x3bc0ea80911a3a) (w 0xd641f741c981e6 0x26b42d18abb03c2 0x8660ea88a91166 0x2d0a190c2bb07dd)) (q (w 0xfdc10c90a91e2e 0x3bc0bf81c903aa 0x3dc47281d68433 0xec41db8e211a1e) (w 0x3fa199c17f03aa 0x373c0eb8abb03a2 0x2154854811b135a 0x75445488b31686))) (q (q (w 0xccc452821902fe 0x257a0e8c0ef0392 0xb40e880b7016a 0x75c15d811c83a3) (w 0x2d0c0a9834b1cb2 0x3dc07c8dcf2152 0xccc452821903a2 0x75445488b302fe)) (q (w 0x42a208ec1c901de 0x22cc07c8dcf03f6 0x64c09b81c91152 0x54e0ea80f3023a) (w 0x373c1e0828701fd 0x54c45090a9135a 0x3bc45488b307ee 0x4bc09b90550392)))) (q (q (q (w 0x754079811d0326 0x388401880f682a7 0x72482a8153114a 0x32da0e8c0f3023a) (w 0x215403a8073058e 0x343c07f80f703a2 0x22941db8d1d1c42 0x415409b812f02a6)) (q (w 0x3cc0e4811d0326 0x75445488b301de 0x215403a82c681df 0x75c09b812f086e) (w 0x1d60ea88a91166 0x343c452894b2151 0x75403a82c3056e 0x2fc060895e80eb))) (q (q (w 0x75c1f588a52152 0x75403a8999026a 0x343c84f840480eb 0x2154452811b0246) (w 0x1d41a580732152 0x134022804f03aa 0x3bc07380eb01da 0x75445488b31e42)) (q (w 0x42a41a585b080eb 0x1140ea8d0f114a 0x10cc03a80ef009a 0x5f47858b4281cf) (w 0x1140ea834b03ea 0x1d6073807501de 0x42a445281830811 0x3bc073843300ea)))))) (q (q (q (q (q (w 0x3b66c6854481d7 0x7540eb80eb11a5 0x347423640f381ce 0x22cc07980930122) (w 0x42a445281d51152 0x3ae075843300ea 0x4d40c48e210809 0x347420240f383aa)) (q (w 0x3ac0f0809101e2 0x1d485488a501e6 0x754077843301ce 0xa245a1819080eb) (w 0x24f2073cc4910ee 0x343c0738831041e 0x1d43e381d50812 0x78415e840a81cf))) (q (q (w 0x7540738d1d07da 0x2294112893c81cf 0x1d43e380e701d7 0x27d42348a0681cf) (w 0x428411288af1a0e 0x75445488b3114a 0x3be07380750f8e 0x11a40cd8a7b1a39)) (q (w 0x7544ac8c8509fa 0x22a44b780ef00ea 0x3ce073849f1166 0x29ec4cc8e1f1891) (w 0x140208dc1d51e52 0x35cc08d849f20e6 0x75445488b301e6 0x3be07780e700ea)))) (q (q (q (w 0x2152079c5a51ffd 0x46e778834b148e 0x22bc10791831061 0x75407380ef01e6) (w 0x1d43e388b31152 0x2d0c46981f6823b 0x22bc1078831023a 0x22cc07380ef01e6)) (q (w 0x1d43e381d51152 0x102c70f890681cf 0x21546c38885026a 0x7dc07381cb025e) (w 0x73407581d51686 0x1d43e38b4303ee 0x7548c181d501ce 0x22bc64290a281d7))) (q (q (w 0x7540758831041e 0x1f1c45588b31152 0x6ec2e140eb80ea 0x39c09b88b31152) (w 0x6ec07980eb03aa 0x39c09b88a91166 0x20c2077c0eb03aa 0x3bc457820f0236)) (q (w 0x1f1c073812f01d6 0x256203ac1d500ea 0x171468384e109e6 0x39e45488b30b82) (w 0x22ba075c04103aa 0x1fac0ea80eb1172 0x1694437407580ea 0x39a075c89d1a0e))))) (q (q (q (q (w 0x35d42e040e78082 0x22d431c88b681df 0x1cbc3d886aa81e7 0x4766c3803a8237) (w 0x54e1c68c0b0d31 0x14cc0ca8bab1f65 0xdac12c836882fb 0x4482688fa8393)) (q (w 0x5484c41cd8016 0xec41db800e83a3 0x21b4102878483ab 0x21b4107801683eb) (w 0x9662b68dde8433 0x363a163c15b10d9 0x310442e433389ee 0x21b21a5cda71e2e))) (q (q (w 0xfbe67e81fb1b3e 0x2bd2219ce591f19 0x88c8b7446d82c2 0x13f472688e089fb) (w 0x159c5a344fd8d2a 0x206c10987f68a03 0x3fbc41f45b18fa6 0x3dc146840c8f0b)) (q (w 0x3fdc10d842090ab 0x204410d87c890df 0x22162b48c5890ef 0x18ec818489d8a06) (w 0x540fa88389143 0x22d245cc00b0022 0xe0466148d38c7e 0x2426187916a91cb)))) (q (q (q (w 0x21b248fce131931 0x24be06280cb1856 0x21721e1c32f0785 0x24f600b886d044a) (w 0x6424a5cf431a85 0x41cc02840498092 0x3c09a8e2503b2 0x27aa4afc06f0536)) (q (w 0xd7471649658196 0xc241818f9d17f6 0x26421589dc92cf 0xb9c15c8cc71b7e) (w 0x3dac49f49878da6 0x26661c683fc932f 0x2e6c17283f1130d 0xc2c05f83070da6))) (q (q (w 0x2a3459188ee930f 0x275e3d783569387 0x24624aac3db12a9 0x18e431f894913d2) (w 0x3b9c4eec5db0bb2 0x27a6126824f0492 0x197472184f9063d 0x176c2ec824d0492)) (q (w 0x27ae5c88918863f 0xec18f863d1291 0x17642eb89e913da 0x25540d88a62863f) (w 0x27a649488cd0002 0x93c1c08aab1f69 0x17724f6c24d0492 0x27a22eecfd50af6))))))) (q (q (q (q (q (q (w 0x93c1248d9113da 0x27a618f88b3049a 0x175c4ee85f51289 0x27a412985f58bb2) (w 0x93c19a8d9093d3 0x251465088b3049a 0xc7c2eb85d913ba 0x210e4f488430492)) (q (w 0x44eec7171ab9 0x23344aa89990e5a 0x25442fa82531086 0xc7c45989ed0bba) (w 0x93412782491b22 0x17764f58944863f 0x1f5c1128cf51251 0x390c26382eb061e))) (q (q (w 0x36442ed85d90cba 0x924441831f126e 0xc7e466824f049a 0x19747218d631231) (w 0x176412682490c86 0xc7e18f803b0bb6 0x13642edc16b17f1 0x18e46af906a89b3)) (q (w 0x1f1218fc31f1292 0x328470d45f582d6 0x9242eb824f0076 0xc7c04485d9049a) (w 0x93689d831e8493 0x252431c863b0bb9 0x17642eb8249049a 0x9362b4852c8493)))) (q (q (q (w 0x2dc127d04d10d9 0xe0489b431f939a 0x47c389866a8baf 0x18f486688468bb3) (w 0x2744306884b0076 0x1dc51584c70f82 0x14ec01d88350eba 0x47c38985d9005a)) (q (w 0xa8454445d98112 0xfcc6f345dd8e26 0x211456882490552 0x1d7420e81bb1a7a) (w 0x92408f853b19d6 0x18f42ee803a8553 0x14945878847198a 0x14ec675875d0552))) (q (q (w 0x366c5a342a9823e 0x27a335c0b70bbb 0x177204fc84b0686 0x211c04f866b0bb2) (w 0x2e8c41f89d1106a 0x10b4293815d0112 0x47c675875d0552 0x286c2db409f8a76)) (q (w 0x76440485930bbb 0x11cc038807b098e 0x140c2ec84c50986 0x14ec675875d0a7e) (w 0xaa45d1883f023e 0x1494294815d0112 0x13ac7b6466b907a 0x33ac3ae853f0cd6))))) (q (q (q (q (w 0x27e04f811f0a76 0x1d721a9c24906a5 0x47c29d8ceb08fe 0x20fc2ec84c48cd7) (w 0xaa629f866b0552 0xaa405b89bd097d 0x14fc3ae809f0cd6 0x47c20e853b19d6)) (q (w 0x310c766409f8492 0x107426280b7112a 0xaa629d8ceb023e 0x27c225fc53b18e5) (w 0x2ac42db88e1151a 0x25cc3af808903b2 0x25822ecc4c703da 0x2a5c1c0839b217e))) (q (q (w 0x176414c8b4d11d2 0x22409e863d097a 0x204a2ecc03b02ba 0x19ae46f88e11dd2) (w 0x14a404d85d9013d 0x280c25f85250a4e 0xdf22ecc06b00e6 0x3d1c2db47d783b2)) (q (w 0x7643358d4705e2 0x1d7c5a684bd098e 0x7b42ec897305ea 0x1cc035803b0fae) (w 0xaa4044813d1406 0x1494294809b013e 0xbac54b44bf897e 0x17667c382e10702)))) (q (q (q (w 0x8c442e80d30e0a 0x4f404d84bf19d2 0x33ac044811f083a 0x27c154815d0a76) (w 0x6c43a942a9898a 0x1f4c3e49029097f 0x190423f87668cd7 0x1c1485c82988ea7)) (q (w 0x34ec3a947d7939a 0x14ec67582a9083a 0x12fc4bf4843823e 0xec23f8d34897f) (w 0x33ac154841d1086 0x34a421c11f0a76 0x33a4118885d0bb2 0x1f5c421809b00ee))) (q (q (w 0x22408f841d027a 0x57429d8ceb013e 0x1d4c44a40778552 0xec31e911e813f) (w 0x10742618d3509d6 0x27c08f853b19d6 0x33ac08f841d1886 0x27e03b82a90a76)) (q (w 0x18522ecc5c51745 0xec2938b47059a 0x26f427584e51b36 0x107426182e909d2) (w 0x2dc1b9853b19d6 0xaa404f807b00ee 0xaa404f807d0492 0x3e1c23f82a880ef)))))) (q (q (q (q (q (w 0x107429d8ceb00ee 0x1ec0ec4077823e 0x12fc464407180e2 0x844474407d924a) (w 0x1de29f8076813f 0x2de4e18a8d117d 0xaa649686391255 0x131426384730bb9)) (q (w 0xdce0168035134a 0xc3471c44e58b22 0x1f40d08c7e8bbb 0x20cc1c58a388faf) (w 0x20d4418884d0fca 0x177468d8ab10fae 0x3b84281813d037e 0x11cc0b6802d000a))) (q (q (w 0x37c41b945dd823e 0x235a1b9c83f107a 0x210e87f87d789ca 0x231c6d085d71d6d) (w 0x1d7c2dc8843115a 0x1bbc4b980a50e36 0x4f4814807d0cd6 0x11cc29d867f098e)) (q (w 0xdcc29f802d098a 0x47c03b816d1dc2 0x2ad42ee803b0a06 0xb433f84c5098e) (w 0x10c408f807702da 0x463985250a52 0x1612052c53b0a7e 0x23222ebcab10342)))) (q (q (q (w 0x2c222eec5b720b6 0x22bc03e88c90b02 0x409c58488d68b03 0x17742c08591117a) (w 0x1d7c2eb81b907a6 0x25cc263872314d2 0xb248148a7f0dda 0x16445d245818a06)) (q (w 0x45ec4368a2510b2 0x149429485810076 0xd14498458198e6 0x1e444958bfb04d6) (w 0x26c0f686ed0c82 0x11fc8bd84c50076 0x140c2c088691266 0x11fc6ce43459ebe))) (q (q (w 0xd1455a8d3d097a 0x322a1a2cc73083a 0x1eec5fd826b15ae 0x16dc320875f108a) (w 0x12f401d84c7156a 0x37c43ae847f22f6 0x31cc2818345107e 0x1cc43943459ebe)) (q (w 0x1d7225ec47f098a 0x3f8c25e82198432 0x4f4052815b068a 0x1494294811f00ee) (w 0x14ec29f800118e6 0x164482d8858814b 0x1d744368869144a 0x47c281813d02b6))))) (q (q (q (q (w 0x18e425f892c868b 0x24e225ec13d207e 0x12f4495895d09ca 0x11cc0528d2509d6) (w 0xdcc29f802d098a 0x47c03b834502da 0x12fc3eb44bd8a06 0x1f609e807d027a)) (q (w 0x1f4496863d225d 0xdcc25e8d4f0c4a 0x34942758ce90a06 0xb42628473014a) (w 0x47c03b834502da 0xf4c7b2407d8a7e 0x6e40d8832f20ae 0x7d4512859110b2))) (q (q (w 0x56c3ae886d10d2 0x1f403a85290a06 0x14ec29f8c730a4a 0x1f608f80770002) (w 0x189c7bc8d4f12e1 0x13ac01684c50c42 0x29403e816d1a4a 0x14fc6748077023e)) (q (w 0x1f629f80a506e2 0x3302038c0711c79 0x107403e853f1622 0x12dc4f140a58492) (w 0x90405284e709b6 0x107401690c90462 0x29603e853b023e 0x7d6262862705d1)))) (q (q (q (w 0x7d44b886211a9d 0x29426184c509ce 0x29603e853f19d2 0x2a0c2e285250375) (w 0x5b40fac249083a 0x47c03b80a5000a 0x5a403bc53b00fa 0x2963a9803a80fb)) (q (w 0x26cc1a2c82f0ecd 0x59c29d847f1886 0xdc603b811f083a 0x1f4262802d04d5) (w 0xb4063823480fb 0x2d2c08f807d098a 0xb603b83710a7e 0x2d2c01d811f1d99))) (q (q (w 0xb403b83710a7e 0x14fc06384c4805b 0xb203ec07706e2 0xb603b807d02ce) (w 0x381407b82831d49 0xa6c0ea806f0616 0x13dc4af406f8492 0x1e414d81d500de)) (q (w 0x140448c131702 0x32400880eb005a 0x158c4dd406f8492 0x1bc03bc2490a7a) (w 0xb43a5406f8192 0xc4c0398d5a80fb 0xaf418881d703c2 0x1024205817f03aa))))))))) (q (q (q (q (q (q (q (q (w 0xc644b8411f8492 0xfb40ea800f081a 0x440758f29023e 0xb4609816d00de) (w 0x47e1248089000a 0x47c0b6806f0149 0x224002802d1826 0x4487b8cd4814b)) (q (w 0x47e124808f08fa 0xd4c08f807300ed 0x61c0c289950ac6 0x1bc052853d0302) (w 0x224002816d0022 0x39dc7ed406f8492 0x924039840d1e52 0x47e27b8fda814b))) (q (q (w 0x75c1f583ed001e 0x9240088995011e 0x5b40c08187014a 0x2960378089000a) (w 0x464a0c0c2491a11 0x224002816d0306 0xa6e12485368507 0x60c14183538812)) (q (w 0x60e044800502da 0x60c0cd808d03a9 0x294044800502da 0xc147ed408d8492) (w 0x1bc2028b69001e 0x5b4046813502fe 0x2361248089000a 0x140b6806f023d)))) (q (q (q (w 0x236046829b0112 0xec1728f291ced 0x1cc03c82491f0a 0x2240b6806f011a) (w 0x9247d0406f800a 0x2961db8a0c811b 0x2941a98a7b03a9 0x224002816d00de)) (q (w 0x3e3443240058492 0x9245208d8880df 0x56c7658240823f 0x66e218850a8307) (w 0x335a141c62f1549 0xe146ea8db90766 0x92431784990f86 0x9241f58c3c86a7))) (q (q (w 0x10141dd8c6086e3 0x36e476083ed012a 0x256124843106e2 0xc3401d90631c35) (w 0x375424b86630c6a 0x109c21890b1012a 0x32c204ac3530c5e 0xfac14181dd061a)) (q (w 0x375425182470496 0x18bc2158b35092e 0x2f7455242838492 0x125c6ea82831b72) (w 0x10ac1a98095166a 0x3e3204ac2490c5e 0x125c7618663061a 0x3b04749862908f6))))) (q (q (q (q (w 0x29ec124862f184e 0x13c437c4283812a 0x92c3e18663080a 0x1be4204435387d6) (w 0xc741f5824b093e 0x18a42f58c7286e3 0x7840368ce50546 0x10c4685835b03b6)) (q (w 0xdc432e831d07d6 0xa0c1a9824b061a 0x31ca1b9c62f012a 0x32c431443858862) (w 0xd6c0eb83850bd6 0x126420483eb0496 0xdc432e8373094e 0xa0c1f58353061a))) (q (q (w 0x10da04ac62f012a 0x9244ca42838492 0xd6e1248b1a86a7 0x6ea1b8c249163d) (w 0x9244e341bb8492 0xe161248b3686e7 0x2d6a21bc2491369 0x9244dd447d8492)) (q (w 0x12f61248576894f 0x4a25fc2491715 0x92400740138492 0x261248008801f) (w 0x32ba272c2491975 0x92464445378492 0x14f6124896e8a77 0x2bca29fc2490af9)))) (q (q (q (w 0x92464f45778492 0xd2612483488afb 0x33ea2c0c2491a5d 0x9244dc45d78492) (w 0x36e12480da8bbb 0x373a31ac2491b05 0x9246f3466b8492 0x1d4e1248aea8e97)) (q (w 0x36223e1c24913f9 0x92473b47d78492 0x21ce1248eaa9087 0x3d4a459c2491da5) (w 0x92479048cd8492 0x24a61248ec09233 0x278249bc24916ad 0x9245f649458492))) (q (q (w 0x11d612484749293 0x3a3a4a8c2491a4d 0x92468349558492 0x25be1248e2a92bf) (w 0x430a4cac2491959 0x92464c49b58492 0x26ee12490ee9373 0x182a4e1c24919cd)) (q (w 0x924642460b8492 0x27461248cc0938f 0x26f215ac2490569 0x92466d49bd8492) (w 0x36612480d893c3 0x14aa2e8c2490ba1 0x9244d6452b8492 0x278e1249128935b)))))) (q (q (q (q (q (w 0x45724f4c2491409 0x92471649eb8492 0x27ce124910c93db 0x326a4fac24922ed) (w 0x92454149fd8492 0x280e12491969403 0x42ba2b8c2490ae1 0x9242dd4a058492)) (q (w 0x21612480848b77 0x3d422dec2490b79 0x9245f14a078492 0x1476124851c941b) (w 0x1ef250dc2491ffd 0x92407547bd8492 0x3be12480ee81d7 0x74250ec2492225))) (q (q (w 0x9240ea41d18492 0x247e124891e83ab 0x5e2124c24912cd 0x1236246817522e2) (w 0xcce5208f290665 0x259e20a84171a19 0x28ac331849b06a5 0xb45c9449b9a7a)) (q (w 0x287e2a6802d9826 0x2c2c514c5370059 0x13dc794811e945b 0x3a3465f411f861a) (w 0x230251dc6071a32 0x438c4e14a479986 0x2c02142c30d050a 0x4622524c415082e)))) (q (q (q (w 0x2ce2525c4150826 0x14ec47c4a518b22 0x23d42c1858b0b22 0x29243ca8757121e) (w 0x420a84110826 0x104c2b945839182 0x3c7c41b4573882a 0x10542098a4b0b12)) (q (w 0x29fe32088fe94fb 0x222a540c5670059 0x2a0e2c189030c7a 0x23fa547c0cf0bad) (w 0x2a962c189030c72 0x23043ca8a490001 0x2a0c8be8aa49493 0x29f40b38836954f))) (q (q (w 0x105420b88f5054e 0x1caa53ec4ab0592 0x23041978a7d154e 0x29f652487571506) (w 0x230441b820b0965 0x5843f888f511f2 0x2c842ee807712a2 0x2a940168a490d8a)) (q (w 0x1e363c683848fe3 0x20dc3e685ab11f2 0x10443f880d10186 0x1d9454185831206) (w 0xb42a684451492 0x23c23f8ca7d154a 0x240c3f88a498c76 0x6740fc45838b06))))) (q (q (q (q (w 0x104c5258589106e 0x160c00047f1882a 0xc2618482e68b07 0xd5a53ec44511e1) (w 0x8343e64a83a2c6 0x34aa3e6c83721fe 0x328c3958b25006e 0x229c0b481b7036a)) (q (w 0x15345284aa58b06 0x23fc01688f5121e 0x104c068888b0c82 0x2a940fb4a51882a) (w 0x2a962c188a702d2 0x23c4528ca510bb9 0x5a4521888b0c86 0x222a553c583114e))) (q (q (w 0x160c453864122a2 0x23fa555c63f11e2 0x205410e8aab154e 0x229c04488d9154a) (w 0x2942553c8f90b06 0x29462c188a702d2 0x34cc4878381148d 0x294447886431116)) (q (w 0x229c04488d902d2 0x162447a4a518b06 0x222c0b48a5f033a 0x23fc31f864111e2) (w 0x1e5439a875714a2 0x2a9c19386730f2e 0x104c5528815043a 0x22446c8415082e)))) (q (q (q (w 0x23e40008583114e 0x242c53a8a46902b 0x153433a86770e6a 0x15cc59c8c5f0eb2) (w 0x105c209890f0b22 0x20dc1088001082a 0x23e404488d9102a 0x15ce47a8583114e)) (q (w 0x205609e809b0bb9 0x14f6016853d1455 0x40b434e83811a65 0x35842a6917b0bf6) (w 0x9946a78445005a 0x100472081ec91f3 0x129a523c7350de6 0x129e222802d0abe))) (q (q (w 0x139c60f89511455 0x18f4321890311e2 0x222c53f888b0ae6 0x23d433b8c5e9117) (w 0x104c23a858b121e 0x44858415082e 0x18fc48188f10ae6 0x1caa4a8c8ff0c72)) (q (w 0x20dc06280cb1b32 0x160c4538a4b0fe2 0x259c3ca87571116 0x222c13288f50002) (w 0x23044878583114e 0x20da485c90b12a2 0x222c52587f101a2 0x276431d8a7c8fe3))))))) (q (q (q (q (q (q (w 0x243e4458583114e 0x104c6fb80d10f99 0x229c04488d9082a 0x26c44585730b06) (w 0x188c3108a891492 0x222c2c188a7121e 0x380c75c8eb08f9b 0x240c6b8873b0c06)) (q (w 0x230448588f50f9a 0x222c2c188a704ca 0x20dc38290fe8f9b 0x104c04d80d10186) (w 0x229c04488d9082a 0x1caa209c88b0b06 0x25bc23f83a31d4e 0x139c38884130982))) (q (q (w 0x19d419389030ca2 0x1e4c33686730c72 0x23c407a87f10eaa 0x105420b84110c7e) (w 0x229c485888b0ae6 0x1f3447f88c10b06 0xa0a208c8f50002 0x104e20c843d08f6)) (q (w 0x2ae05581af03d5 0x2172184c25d0611 0x10567248b731e2e 0x105e30483ad1d61) (w 0x10f648d909b0fb1 0x2892260c98903d5 0x34a2b9c16702c2 0x2c8451590c509d6)))) (q (q (q (w 0x18262758d248b07 0x18e448a8b9f1271 0x2ee2328c93b0c76 0x1494439466d9b4e) (w 0xadc494472b8b4e 0x101c754901c8f9b 0x18e44958a411386 0x185c89281b10a2a)) (q (w 0x1fc688181e88a2b 0x1fbc3e582071069 0x41bc3f947058e0a 0x540e647f39072) (w 0x236c11287ce839b 0x26a4777483791f6 0x229e0d887f09117 0x1642008ae90fd9))) (q (q (w 0x23067c087690e6a 0x442a46cc5911799 0xe12478c225162e 0x2343f048f596ee) (w 0x3f6410582071282 0x2ae247fc911109a 0x16445d34903843e 0x1772485c8e111be)) (q (w 0x1c5c1b6890f827a 0xb5c16884010e5a 0xbd458b42d78136 0x24ec26389bd0b72) (w 0x15a41a985631622 0x20045c984450a9a 0x24141fb813d0286 0x22dc16b8a11116e))))) (q (q (q (q (w 0xb5e14f83f720fa 0x21c442280571041 0x104449c895d1286 0x2e246ec8b5c9287) (w 0x96e2cf825a92a3 0x16ce5d084ad0b65 0x7a24b3ce6b1c0d 0x24ea4c4c36b147a)) (q (w 0x241423782111232 0x6524d4c8e9108e 0x4bc2b48c91051a 0x284618588e8851b) (w 0x3e3c0f586eb0d5d 0x1bae4b1884722be 0x71c680849518e9 0x1b947c788750dd6))) (q (q (w 0x2dfc13c86ed0f62 0x1cb47f3882312c6 0xfdc42381eb12e6 0x1cb47f386eb055e) (w 0x211c1fb81eb12e6 0xacc35e878084f3 0x43400f848900c6 0x31542c381c70d5e)) (q (w 0x286437287b103d2 0x1664396872f12e6 0x290c01d410d8822 0x1e0616489b08dd7) (w 0xe2c0a182091471 0x102427b89f29363 0x29261c08976947b 0x1baa525c15110e5)))) (q (q (q (w 0x3eea528c96b1f0a 0x28f651e83b70762 0x257a033c0670f65 0x48c44245798af2) (w 0x3444b84a759356 0x29f64d58c6f0e9e 0x258c10d825b12c1 0x15143ed854d0ade)) (q (w 0x47c2803b1cca 0x208c4688123029a 0x29d449d89ab036a 0x12b42db425b94fa) (w 0x1c9c3ab8765221e 0x34466944ad9612 0x5844a484db1e8a 0x1d947c0896294eb))) (q (q (w 0x15341c089030e66 0x25c45cf8b931132 0x30406887db0076 0x23a412d8801125a) (w 0x58453a87ab1276 0x240e0b081fb0112 0x240c52881211955 0x3c6c4b1490382c2)) (q (w 0x208c0918b7b12c2 0x44968da703ee 0x240c45b88d102c2 0x12b41f1896294a3) (w 0x26fc809819d14eb 0x24b46d381f71046 0x24740b0800104b6 0x24ec48188b711a2)))))) (q (q (q (q (q (w 0x69c53a425b94a2 0x23444968823137e 0x16445058cc29207 0x2d9469f8970937f) (w 0x280212dc16104b6 0x25222bcc0ef0af2 0x1f6c60e891d14ee 0x447c8928015011a)) (q (w 0x211c4e4809b001a 0x1b1449688d104b6 0x23a4006911f0c8a 0x96c42391250112) (w 0x23a446883db11a2 0x2462322c9630112 0x20042378a01802a 0x96c42386450412))) (q (q (w 0x2742322c08911d2 0xa34028842b08d2 0x28042b481511922 0x2232500c015000e) (w 0x136c48e80a71dd6 0x25544b085c30722 0x282e1038567070a 0x17040778a0512d5)) (q (w 0x22dc00080151416 0x280440087db0c8a 0x54046825b108e 0x280619789888c8b) (w 0x2342505c8d1224a 0x208c4968963109e 0x1bb43d88a690e46 0x211c3228f9103d2)))) (q (q (q (w 0x3c6c4684a5184b6 0x3e1401d86dd12c2 0x1f6c4b185691e3a 0x457c7f6820111d2) (w 0x1914411892d14a2 0x258236ec25b108e 0xcbc78d88030be2 0x24b44b188d10b32)) (q (w 0x1b743228823027a 0x11ec54c82788be3 0x211c7c8894909b6 0x96c04488e922be) (w 0x208c49689630b32 0x17c445b800d223e 0x226469844db8c8a 0xec661837f0702))) (q (q (w 0x1c13c80af021a 0x457c4238f9110ea 0x2244748f8f04b6 0x208c49689630b32) (w 0x234426d800d223e 0x2be2f888b70c8a 0x2070c0e1038d 0x104435e4279815e)) (q (w 0x17c620886be89b7 0x108a322c4110e79 0x10443a044238822 0x1afe2088a4c8d7b) (w 0x1bea36ec4110e85 0x104435846fb8822 0x1ad620886b48d63 0x6a239ec4111a09))))) (q (q (q (q (w 0x104404141a98822 0x1d06208880a8107 0x166a3a1c411186d 0x104402b459b8822) (w 0x202e2088f3280af 0x43a526c4111871 0x1044868410f8822 0x416208810494a3)) (q (w 0x2c22aec4110ab9 0x104415640b18822 0x29d62089154855b 0x138a21cc4110871) (w 0x104424644e38822 0x1236064876c8823 0xea2074c08901d1 0x70474b43a983c6))) (q (q (w 0x6860f181a094ef 0x1e12002c00d0009 0x16bc44443a98752 0x1dae107876a8f0b) (w 0x10522e6c5ed0b99 0x92c37c44158112 0x1be62738a0c8bdb 0xf2228ec51d0ae1)) (q (w 0x22481743c98112 0x22487083249113 0x28362cf81e4864b 0x14a45db8bab0329) (w 0x1ac435f4a7d8a46 0xdac569833114ff 0x220c2e88fa88663 0x24c07b83170622)))) (q (q (q (w 0x8443f088ef008a 0x21344a086cd041e 0x2a962b48b609533 0x13c6278831d135d) (w 0x26be47f8aa5100d 0x289402689f31a21 0x8444778a9901ee 0x1f84049820b100e)) (q (w 0x1b344268941041e 0x23bc27890509533 0x250410787e10422 0x2a62278c9af109a) (w 0x1f8404980fb093e 0x1b344268941041e 0x13c627889229533 0xc74185904712c5))) (q (q (w 0x63c0764aa591de 0x27cc688840503ae 0x2f40268a25025e 0x26f45528a9901fe) (w 0x23bc04984311222 0x82c40386cd0422 0x26bc4a0820f0fc2 0x2892076c4f1109a)) (q (w 0x4dc08c82830886 0x2a8c51240ff9222 0x377c0c982830056 0x1b342a4854501fe) (w 0x3fe48880ed06a6 0x244407f89371435 0x3fe47f880701da 0x1174648850b0a85)))))))) (q (q (q (q (q (q (w 0x286c4af85a308d2 0x83c41489410b82 0xd4c07f87e10402 0x244407688ff100e) (w 0x99470140ed909a 0x4664f485c281ff 0x2da0c7c4ab14da 0x133416244f1836e)) (q (w 0x31454489b705d2 0x1f822d1c07b00f2 0xc3c47784f11296 0x248c31d896314de) (w 0x26dc00082eb099a 0x1e40ce82c91842 0x6dc41488d700f6 0x16e2278c5a3117a))) (q (q (w 0x37c71b8225162e 0x180c12489508b47 0x201c38487f691ff 0x254605d90909297) (w 0x26be554863f1af1 0x29b683b8bf11a52 0x1db20b5c16b0bad 0x200435b81b71b0e)) (q (w 0x1ac442381010282 0x1e6c1ea86bb1016 0xfdc43a894711a2 0xf2c03283cc8203) (w 0x24ec48c880080cb 0x457c23782110412 0x11be4748847120a 0x282a2ebcf4307fd)))) (q (q (q (w 0x282a3cdc38b0286 0x1846494a0b921e 0x2a961ed89629533 0x14243b64aa791a2) (w 0x26142a2828300aa 0x15bc3d68a8f0162 0x7a400f813d028e 0x2c2439386c503d6)) (q (w 0x234443a8905154e 0x1e6c40084ab224a 0xd9483e80df0592 0x2dec328405587ee) (w 0x162434485030852 0x18fc05584b10be2 0x4f40f5801f065e 0x2472058c1e9028e))) (q (q (w 0xbdc3ed80b100aa 0x1d5c4968875054a 0x41f44cc87250f26 0xff41c183f706ca) (w 0xb4401d87210e5a 0x2c2439386c503d6 0x15689288d10bae 0x1aec17e809d1015)) (q (w 0xb441c4838300aa 0x1cb40f581e907fa 0x175c39387210d8a 0x234443a89471612) (w 0x23445528055a24a 0xf8484786ae8163 0x6c2c7810485a3 0x5d42da85b908ae))))) (q (q (q (q (w 0x1c7436f876502f2 0x22341b5898900be 0x104202fc1430416 0x16d42dc801b035e) (w 0x1d940bc81e913ca 0x50c10586df0d8a 0x163c3348ba68037 0x1ac42118337035e)) (q (w 0x4b436886d50e1a 0x116c00e81070a42 0xd1c105817902ea 0x1154198810e803b) (w 0x16e40d780210b1e 0x1da40f489e50b6a 0x7436d86e112e6 0x2b5434e836d068e))) (q (q (w 0x17c00d87a70e3a 0x6e2ac820b0286 0x763ec82210ffd 0x8649083910fe9) (w 0x32fa02fcb510fad 0xa3c7578c270c36 0xc342068b51078a 0x190c31f803b0ffe)) (q (w 0x199414783c4820b 0x1aea083c40d16a2 0xc34083410f8d62 0x4b65a88694820f) (w 0x5d605f80d10fa1 0x2d944288e311365 0x3fda0bcc1750fa2 0x9741868a7b16a2)))) (q (q (q (w 0x18fc31d801d0fb6 0x16bc60d8ed902f2 0x7e200ec22102de 0x41dc46d86d307e2) (w 0x2fc17284ab16a2 0x236c183896e82f3 0x88c0b790771fca 0xcc631d84ab017e)) (q (w 0xa0412e8c2d12ad 0xcdc14e87d6866f 0x88c17281790662 0x18ec31f801d017e) (w 0xcc61878a1082f3 0x204c410898703f1 0x18ec1988179102e 0x88c10b816f0c7e))) (q (q (w 0x26ca0bcc01d017e 0x452c19bcce10066 0x5bc409901116ca 0xcda10bc223042e) (w 0x103a19bcb6510a2 0x25ac07b81f3039e 0x2fc13380290066 0xf12014c3370616)) (q (w 0x10345a882811386 0x22418580290572 0x394c46e4029817e 0x5e410b802903e7) (w 0x76111816f003a 0xc2c198863b03e5 0x2d2a014c0bf05ce 0x7ec0bcc0350c4e)))))) (q (q (q (q (w 0xba45b288511366 0x3b6411081750fa2 0x5bc111801d0052 0xb9c6d38daa842f) (w 0x85c31d87db061a 0x740148c1b1db2 0x88c110816f0b5e 0x103c51d89f2803b)) (q (w 0x37340618a4f1516 0x382a014c30b05ce 0x293c545840f04ba 0x97415c805e842f) (w 0x85c061816f04ce 0x41d4083405f8616 0x18e442384eb16a2 0xa410b805f226a))) (q (q (w 0x3b841d480890616 0x5bc2d7801d1746 0x41fc6c7401d8416 0xc743a386d90c62) (w 0x3b8441d8847226a 0x18f4321816f1746 0x2b52014c03b0c82 0x248458686ab158a)) (q (w 0x309c36c862b1246 0x17e044816f078a 0xf4c02f83b913d9 0x29ec2078c2d16a2) (w 0x59c3b6405f863a 0x247412d885119c2 0xec31e864300be 0x13ac0e780fa80bf)))) (w 0xc7420780c114e6 0x190c02f89711236 0x2fc03b0c82 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,127005874454574),(2,869281600038428811),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,164713282907300581937537245383196120678425),(14,96213777260569),(16,9150512885651294593079),(20,8264925058220675022873),(22,15503917263),(23,596758434082319724361089867919),(24,14496686215),(29,1425454),(30,170159794518617228824233075964402372706330),(31,75264229494205337832972438),(32,14564114486),(33,1035928528602734689),(36,6789163011584847675527),(37,7969898747490334834823),(42,594245979606659892016111157279),(43,309515236545769524621889232925),(44,309514329630174497402702397472),(45,4237528169261099874800303179665015762296455185),(46,571996608915730494711707213879),(47,477897449304081782782399275033),(50,1414163272303001611),(51,284745856257174233466464870422),(55,927837190548963462),(56,554663636010172039685301428257),(58,12214255649),(59,977394928861765774),(62,118761148981399),(63,13872514559911175979096),(65,2028369718219765427300904573444102),(66,8892344074953217671325),(68,1581239),(70,123708078530705),(74,1085486271210987677),(79,8855301908088200896543),(81,37783396492999085485949016),(82,132504104542361),(84,927828394320977935),(85,10551947481160811274251),(87,1080987615492989040),(88,72539792432453599763890207),(91,12886179901),(108,72845602992627647052497039),(109,98968060395688),(112,5760432126539998129641394700165135),(113,132502896615563),(114,100615448510528),(115,123707273224246),(116,12281847872),(117,123708951249053),(118,711651213758660641),(119,1013428677307285661),(121,131956831862838),(122,136903090692231),(127,9187564043223428407471),(128,326700151378299546211801669983348491108358),(129,1035946675779780808),(130,74962293016045330677489688),(131,74962293083605374416052376),(134,436943330585774325228765961568513371095055),(135,247603725516224686323537100806),(136,2028471242300489109506482273075206),(137,66498742214450520209424524),(140,123709018464398),(141,1445724207648178236),(142,87421443170350),(143,1085473624813707417),(148,126034796605192810220724249),(150,8264956593321657245720),(156,544757696220778661555605741707),(157,65289816381322892860866696),(159,131955221004312),(165,14462490561363849658374),(167,571990867219176207610987880582),(169,36574286156377732552253472),(181,113811735560327),(185,123709621993496),(186,788217355561451536),(187,113261912318006),(188,7637740270469459927175),(189,1085491219147538608),(190,547234787217611050929297162374),(192,8302007725051442905245),(193,7969772646700835553418),(199,1013423725142311024),(205,14161649810),(208,10469236763),(212,15089702383366206349318),(214,11806479223652350337056),(220,8117414156034104262802),(221,1013426478418354370),(228,767611684168065468537604784168),(230,1008913531800895521),(232,918820645915222152),(234,869296444452053131),(239,66497856869814173953056908),(242,37783211921949166198521888),(248,85222285762590),(249,864787346393514048),(250,1013428677575827609),(268,67705675727151245697269793),(279,873790146729820294),(280,873792345753075846),(281,873796743799586950),(282,124804368777350),(284,1085491219214647472),(285,864787346393399351),(286,14905419600110310195234),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(292,9187564043225642967215),(294,1013429216861216791),(295,67706930159792552986853409),(296,107214464712872),(298,11437526291494759424041),(300,905307647808536721),(301,131952066846832),(303,824256599686324359),(305,824254950284402785),(308,932352336927637648),(309,8523413684433464967302),(310,9187514500330670375112),(311,1035927981128999046),(316,131956496031856),(317,277330306866150144393750085666),(318,13652184952592550117426),(321,116561924391106),(322,1121528813870129327),(326,8301796027828255506579),(328,128102769434758),(329,8892371075658583056529),(332,15100739608),(333,869298643206905995),(335,16108011567),(337,95669055742090),(339,2332719768173730046861926101008415),(340,16108011610),(342,3166841946426044148029137236295895989476368410),(346,98967926169768),(354,15436726396),(355,8264830478787793731680),(358,9150620989089882620001),(360,114859537981668596111482906),(363,5030631855493097532009655514169375),(364,126457662865432),(365,71335109796399563205386286),(366,517286689366230118061172669833153459150879),(374,1085473624812920889),(375,8264843990136363687960),(378,1080969473349263407),(382,2271877479334687806636249575604240),(387,1040427732532715665),(388,1085494515534733454),(399,554659706595276793534137548833),(400,105565801316529),(401,2535585955985303143781221217329166),(402,8855261411430918094992),(404,932332544376094855),(409,7121231429258632699934),(410,69822550420686489633873953),(413,1040432681274695731),(414,12081062034),(415,12215279762),(416,1040432131049119801),(417,9150296712868308394014),(418,1035923581605855366),(420,918843188655153305),(421,864778550166822976),(422,9150409317152643817502),(423,113810125045895),(425,119310703411353),(426,114910240563337),(427,7708108006276379231926934898696224),(429,1013425378772484246),(435,7969948303029691416722),(440,1013423729303707798),(441,112163474841735),(442,7674777888649368551563),(443,869298093518168209),(444,1288115257482666006),(446,864778000343892001),(447,4685689757393953241241532473016346),(450,123709622419650),(457,11806208973589042167833),(462,9187559534127987933328),(463,711654513233231905),(466,131956832206944),(467,1414224295265525810),(468,1008893188419813409),(478,136905372278937),(481,6369444191570174390306302847287351),(483,1116994424628682904),(484,74960558977053760920043654),(494,1035941176275222675),(500,1072109273214080734491128037431),(503,67705712620639393384841249),(504,7158106903557298151558),(505,1013431425616298014),(519,132504104698001),(521,1040448076048326855),(522,824246153520488512),(523,1121523313090658473),(528,810742502202245148),(535,1013423729102020743),(537,87421711638607),(538,864778000343236641),(539,9150666051479267770566),(540,14315123814493904920648),(541,5866771764153280413720),(542,708171223306572491213976625178),(543,8855410050012112601245),(544,716158662616424472),(549,7637875370761229836430),(550,1035941177416278150),(552,5050916748228279694518374927654944),(559,1008889883777048600),(560,1049465171511754958),(562,8855446081008154804368),(563,75264524651106718908276895),(565,9150634525732053311656),(566,1008893737839968352),(567,1080969474289303585),(568,65289669010057027776749704),(570,1117025213840326863),(572,96218878451854),(574,1085491219483205826),(576,75262753524965619140796440),(579,7600923335263932129311),(581,571990565135344743904415260694),(582,72543186917134474973069424),(584,309514329630138465305336471574),(589,72846303964405996555993241),(595,127008694198414),(598,156546007539287597799713708712786114355226),(601,86441553675610017862246425),(602,30226244894692669982834698),(606,1121520016837673154),(607,1013429226861772953),(608,19647110820264355939172366),(613,10201333784),(614,62569364446896191171780767),(616,1080987069696835665),(620,9150666050926626070625),(621,1823976541990764550),(625,517249969361716922252418954640481151582236),(626,1121528813870358744),(632,788217356367257724),(635,106114617516185),(638,1008911880117485601),(640,9187577558973267321032),(645,14228807826),(648,8744747577974642131084),(649,7018003428641322255550518705471498),(650,2776769480360502217774230455141569187490816022),(652,123159128162400),(653,123708346933398),(654,1121528813467484317),(655,9187564037728085065928),(661,8892375600152152965314),(662,1013393482733314071),(663,72845455409661261185933454),(667,136903761952962),(669,132506252443842),(670,1040453023850643650),(671,1121515617918664857),(686,36271464338120168576712728),(696,1121528813467697346),(697,87421308977276),(698,123709622419576),(699,9187564043776003088578),(700,1013423728632242329),(702,9187491977934554128578),(704,113811198828679),(705,72846303959899646807228554),(717,15053106169082507141192),(721,510068776465049429567603081233),(724,15034196124),(725,12987016787981636984849),(728,702645114417922081),(729,871614364352427296577523671066),(733,8892344040315849678878),(734,616562149463765982139699568780),(735,33853944681719847845167138),(741,23757373539),(742,1049463519492432011),(743,29079742750146929419105613692732178458),(744,869296444452053127),(747,284745856294081232413839851546),(748,7969930294128740073505),(749,12282355847),(750,127007485771918),(756,1035941174060400774),(758,8117508746471296704656),(760,1841990940500246534),(761,8117414156034104197258),(762,13893034119),(763,9187564042676491493576),(768,13282160193960348811304),(770,1085491219147604110),(772,132505043869831),(773,9187564034978970435768),(774,36573585072016539659739153),(775,132506252238926),(776,39881302521181481522378353767756202124),(777,1117020816129196200),(778,131956428505135),(779,3914940843157395123115444261830678),(782,614085967080020912123780710544),(790,1639371844329504812),(793,6752323568832181616776),(794,869293696008708231),(795,131957301805228),(802,1787984033285242952),(807,36574175444400737622622240),(808,1080987069965320288),(809,37783101264017565484982304),(810,74960559017599351705911430),(811,87421644554378),(812,9187514500330804592840),(816,1085468127255675049),(821,1013426478418247825),(822,100615985537169),(831,118761216139399),(832,1121522766153629891),(833,1085497266461483153),(834,927777260520603679),(835,37781108803955435071840270),(838,16645005529),(839,13825441839),(840,16443408564),(842,1008911879848075288),(849,37781108803955435071840278),(857,1715937986266988600),(858,1769933346462318598),(859,10671571097),(860,75262753488934623501328414),(862,1824012830304206920),(863,1747451636638908488),(864,15089887040847405711394),(865,309521584070576447955929595929),(866,3514655),(867,3547451),(868,3121523),(869,1085491219147350155),(870,1008893188419584033),(871,6494033123002691993736),(873,1040428282691068039),(875,3914950763908924189811467533164577),(878,1837523629186318408),(882,3416349),(883,3514653),(884,3547421),(885,1040432131183132718),(888,136905573728409),(889,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,9187491980133577384130),(893,1769969634775760968),(894,1783487031935615022),(895,96217939001483),(896,10884029392041627942946),(898,864778000075456545),(900,94905288935630121780789279),(901,1117024664487215311),(903,52174531559270023069093006316749070382),(904,1121528812326477993),(905,932341339932188702),(906,1765472633426133038),(907,3383607),(909,3449143),(911,3547447),(912,3383611),(913,3416379),(916,1711498158918041660),(917,123160135041174),(922,3547457),(923,30831298194872739230449698),(924,936862535235526815),(925,132502896615590),(926,14942272545964605792262),(927,3219811),(928,299613227610234533879222730786),(929,4132561611054912176172),(930,10671538203),(931,1085497266461343889),(932,12986944727088460570656),(933,8892344074404938547394),(934,1008911880117420065),(935,10671562894),(936,2535585955985303166299219354181646),(937,1085484072456282306),(939,3514715),(942,711649014735487006),(946,3514721),(947,1035908187906162790),(949,3579082724898160951313),(950,1080944184179867760),(951,614080523629807733137775984672),(953,136354878570616),(954,1117025214175502509),(956,1035927981665935533),(957,8523229028602338467990),(958,2535600816706162261670369016897568),(959,29319808829436374502596625),(960,8486326530504804843567),(962,83569393803297),(963,1116972981198831736),(964,871614365274764500812958007322),(965,3579064710499651502097),(966,1013429227063132354),(967,87421711728787),(968,3416435),(972,9150296712870456139806),(974,16711606425),(977,1121515068766748853),(978,11585118278274758623261),(981,67707483715244299234992161),(982,16711803081),(984,3416445),(985,11806208973589243494429),(989,3383667),(990,1040445325121413270),(993,121510599155912),(994,13892763783),(998,103915929821352),(1006,8855450581309045489808),(1009,1117015863091757145),(1011,16624574865262352122691598),(1012,309521584070553915114050027549),(1016,18136064199188913963876374),(1017,878307491057958945),(1021,118759538081942),(1022,1121523865060819091),(1025,37782326473739374294351901),(1029,14351814606019314769930),(1030,9150287690829002579996),(1034,127007484731407),(1039,864778000343941153),(1042,7084337941654727483424),(1046,1666466566462398514),(1047,1425511),(1051,1008913531800780833),(1057,869293696008708238),(1063,940939013525403965817992208413),(1064,113810125070475),(1066,7121235938904768626828),(1068,80273610948666),(1070,864771402066083904),(1071,27808651527870649867649038),(1072,819738701105192983),(1074,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1079,54408008319310177917214753),(1081,121510129402006),(1083,702640713217032225),(1084,1035927981598695563),(1085,106114684657821),(1087,127007485771859),(1089,98967590600828),(1090,123709152288921),(1091,1040446976536535187),(1092,1116998822272401560),(1093,72542633438249967421751326),(1095,87421443186823),(1096,74960522092585459152912536),(1097,309521584070535900715876286496),(1098,932325396946477102),(1099,1121528813870399686),(1100,116010826260627),(1101,14020088512500852293692),(1102,123705729687635),(1103,8264857503684092895328),(1104,1080980472493310031),(1107,27505276271257128777539606),(1113,995414278596526215),(1116,1008913529519177761),(1120,3691774919419057713945379395207200),(1126,1121520016233611421),(1129,126456051654710),(1132,37783211994024354503131168),(1138,11806749441829015871520),(1141,1117015867454496920),(1144,34155733486830477442940945),(1146,1013430877001629841),(1148,13872991988755241230457),(1150,5050916748228279694518374927663136),(1151,616566985868155845438965407888),(1153,594258371207203095932471533600),(1155,131953609588783),(1156,9187564043224904753297),(1157,554655170651274245634062024730),(1159,127007485706263),(1164,1013416579323601041),(1167,1049437680969285774),(1172,98967590625448),(1175,67706930236360894014677025),(1179,123709085106321),(1182,67706930105748257946779681),(1185,69521499480840709301821490),(1186,8892285520462017511618),(1188,1013423729303273619),(1189,94906284942713212645924888),(1190,65591900428919791275876492),(1192,1085463728604979335),(1194,1013431426757443741),(1196,131955221250102),(1199,1013431425616593053),(1202,1040427732599824519),(1203,101167352037523),(1205,16108011726),(1206,126453434687504),(1207,8892204440823505682574),(1208,16108011694),(1209,3383583),(1210,309512515282083774287235506198),(1211,19647258430245742634549270),(1212,9150621011629736509529),(1213,594278926414552331282430550159),(1214,9150666047626010296409),(1215,10551947470165694996502),(1216,36574286124867380446691360),(1217,113813211979918),(1218,113813212225681),(1220,16926990841650492131721238),(1221,3449209),(1222,3088705),(1223,596758433233301089616807788576),(1224,1008859099196284955),(1225,1035907086716248113),(1226,1085484072456175761),(1227,136354475212893),(1228,11806461178467179749408),(1229,36574286124865180886564896),(1230,126450682552347),(1231,13023838195441448722446),(1232,1013426478417846350),(1233,3088695),(1234,114363102060679),(1235,2892091),(1236,72542633438257118006083617),(1237,87421510426771),(1238,1121520015293784209),(1239,1035941174597353499),(1240,37783174906860529969782809),(1241,7637740263871517638790),(1242,75264155599128906498711686),(1243,96768768565387),(1244,810744151738220686),(1245,4888541082671279103404165731303564),(1246,954878033860771985),(1247,309514329630138468605683499040),(1248,87421711704206),(1249,9187347845152077373612),(1250,3732416480631746550397719739105311),(1251,1085491218274820249),(1252,10551947470165694996494),(1253,11806461178465904492561),(1254,1008911880251637793),(1255,932354533937168400),(1256,123709018439874),(1257,100615985512590),(1258,11437526296992653131814),(1259,8357145113593232685493246939848736),(1260,1040455772025577647),(1261,1085495067303862445),(1262,15237528551280588808230),(1263,14027399318),(1264,98967590600871),(1265,1085466478256726191),(1266,10551974489564368805902),(1267,2629947),(1268,1013431426153570446),(1269,9187564043225978699970),(1270,9187564043223227007144),(1271,136904768422041),(1272,19647258394216945615552526),(1273,869298643206906003),(1274,1013424278791012509),(1275,309521584070576447957808676896),(1276,1715924790516776992),(1277,132506252411087),(1278,1040445324047597713),(1279,113811198828698),(1280,284744042757759830836367278102),(1281,1121520017038917777),(1282,1040455223813357725),(1283,1121520016233693378),(1284,13023964301730452537376),(1285,39881525622716017096981467668876099615),(1286,309520072249075010235386822685),(1287,132506252411081),(1289,1292586425543950368),(1290,309520072249192106574746091552),(1291,309521584070549411513952895005),(1292,3383643),(1293,1013424279059447961),(1294,8892344074404334502082),(1295,15503843417),(1296,37783211917454912755327005),(1297,29319845686888028321480733),(1298,80273610948732),(1299,716158662817660986),(1300,1121523314701467842),(1301,127007553347786),(1302,1121528813870244034),(1303,15436054641),(1304,29319845722916825407553568),(1305,8264857495984155508782),(1306,64080595611984007657504902),(1307,36574286084320138514333728),(1308,309519768837001462063827255318),(1310,594269555984914069065441632368),(1311,132506721984685),(1312,106114617548957),(1313,1040432131183337622),(1314,9150593972441799458873),(1315,1072108970650359255324858507286),(1316,55915217504139753480732694),(1317,995410980061257875),(1318,7707625169460437396075983185518664),(1319,131955221053470),(1320,15052993577442018426905),(1321,113262583488576),(1322,131955221332032),(1323,7084265876919165648943),(1324,824241204979908742),(1325,788217356300238987),(1326,1597590),(1327,932341340804694166),(1328,1085473625686343855),(1329,34758831188952601950732314),(1330,18136064257745605194104854),(1331,716155913233113112),(1332,3416411),(1333,118760544723082),(1334,4665464298170338989405149279371296),(1335,869292043183980590),(1336,1085494517078286505),(1338,1010265462141132823407404638240),(1339,2080612379),(1340,1013423729370587295),(1341,132504104575133),(1342,64383085321282157165019270),(1343,247613398103517339262421909510),(1344,136904701649103),(1345,517287690242628605853346771535619414253600),(1346,16108011715),(1347,596758433233301074223644999712),(1348,1040432130981970062),(1349,126457662914590),(1350,10469515325),(1351,113811198754951),(1352,113262583087151),(1353,113262583988288),(1354,15503745190),(1355,19647110820264355939139598),(1356,30225064158939170161885199),(1357,68010047157495888950247560),(1358,1085489020795371696),(1359,8892199937223676985390),(1360,118761551487123),(1361,14295441555),(1366,132505715417264),(1367,72543814295617704243101838),(1368,15033663581),(1369,131957301846188),(1370,1080987070167130256),(1371,1040445877024596103),(1374,7084382987553988771984),(1375,14497112214),(1376,114363102126219),(1377,103916265373852),(1379,596749969571990183645884940344),(1380,896312544523829383),(1382,96768432914478),(1383,1121528813870252205),(1386,13872496542762679066649),(1387,1116979576859156510),(1388,55617118538808251510825103),(1389,55616786497414924738887814),(1390,13651153631026661179442),(1392,1116976274834137143),(1395,8523269561548874702986),(1398,309521584070553912365539541018),(1399,113810125013127),(1400,14020088509751603503133),(1403,96718529974000387191210001),(1404,113648177637742084650664052),(1405,96216797241383),(1406,7084369466306188484638),(1407,1116999922856960055),(1409,111611101716619),(1412,11585073225236054728730),(1414,136353267228750),(1415,1085491220020134095),(1416,114363102503110),(1418,106115489980561),(1420,1116998272919207993),(1422,123708951306390),(1424,127007486197902),(1427,833266547921461338),(1428,936862535503962271),(1430,14496882823),(1431,14094508182),(1432,1080969475833340048),(1433,123709353934998),(1437,4462655056206179551408873255616652),(1438,116008946983050),(1439,972863291822096522),(1440,869293696008462383),(1442,9187559539076260069576),(1444,96218408665227),(1446,1085491219147604166),(1447,132505043869835),(1448,12953493680),(1449,1855551773201891388),(1450,515043509754858294182025461899),(1452,7121294490098776285231),(1454,136904768684244),(1455,87421510361227),(1456,15101264077),(1457,100617260679225),(1458,113811198828691),(1460,12953518253),(1461,15101141148),(1462,113810125013131),(1463,1292586425544015904),(1464,3579078226246335963158),(1465,100615985438855),(1466,27808651491856696322809878),(1467,123709823754385),(1468,788217356300263559),(1469,136904298872982),(1470,16926990841650492131688462),(1472,8486322025257252274310),(1473,1085497268139204777),(1475,127008761110697),(1476,1121528813870252208),(1478,132505110650929),(1479,8356867785704587415743947642249248),(1480,127558852821199),(1482,29319698112917294823981070),(1483,132505111232683),(1484,10551803340134145040406),(1485,96768768483467),(1486,1080990366487117992),(1487,127007687565462),(1488,12765709902292852490266),(1489,1008911880251703329),(1491,29319845736440270149648410),(1492,1562812850090295378),(1494,23576857725373137717116934),(1495,936862535235395729),(1497,118761551290515),(1498,716158662482206859),(1499,959382729375531144),(1500,100615985447057),(1501,1085494518957400233),(1502,12987052816778052313120),(1503,106115221495953),(1505,113812742332555),(1506,6789090952341408063623),(1507,37782916774043986778521632),(1508,309517654397557380915957006361),(1512,1950076232918024206),(1513,14497235079),(1515,1693455172837998696),(1516,10470252679),(1517,1116980128896860280),(1519,136904768725208),(1520,29319845736435318991872026),(1522,1116976274834145337),(1523,123709823778905),(1524,14094090329),(1528,15436726330),(1529,7084346957107501006992),(1531,309521584070549411513952870417),(1532,100617059221639),(1533,1121530463808970968),(1534,37783211944481459865616416),(1535,7969930272687390818439),(1536,10552465377525772836886),(1537,12765561280205473407007),(1538,16107815036),(1539,123709823770769),(1542,710635919714376543991970873366),(1544,132506990280809),(1546,37783211921946417352228890),(1547,1121528814205984976),(1548,10671538315),(1549,1008911879848984609),(1552,96218408804491),(1553,9187559539076595646664),(1554,7969952822571901829256),(1556,131956831944768),(1558,132504104665233),(1559,37783396492986989851140125),(1560,7379494858986439647366),(1561,14564352146),(1565,8523220016453804769414),(1567,127007485771922),(1568,10671497351),(1570,32946106614362808659296262),(1571,12953518141),(1572,106114684625049),(1574,12766119758996068589594),(1575,136903694680181),(1577,87421308977176),(1579,13960339651),(1580,118761349963929),(1581,13872496542763148582935),(1582,3039579),(1586,864778549764112448),(1587,106114214731921),(1589,11806353092076122865689),(1590,11806461196059701379097),(1591,127007485812883),(1592,136355548954671),(1594,33853944681719847509622818),(1596,614090803558139176332473483398),(1597,1950141653927059482),(1598,127008089751687),(1599,29319845686869884500394006),(1601,101167351947411),(1603,106114483200145),(1606,1712329),(1607,15503917257),(1608,972863841443668104),(1609,30225064158939170161885194),(1611,118761148637319),(1617,100616455241874),(1618,127005875232903),(1619,1121523865061171369),(1620,136904701452438),(1626,136902151110809),(1630,136905372664009),(1633,11806479192865622130720),(1634,131956831666206),(1635,53198934853679317580349574),(1636,11806479192865622065184),(1637,16711819465),(1639,16443408573),(1646,136904768463029),(1647,100615985504398),(1648,113810125013137),(1649,9150301219222755262584),(1654,113261911916591),(1655,1116992773347090489),(1656,74960116147105199498666038),(1657,8892204438073652748433),(1658,309514329630138468605683433504),(1659,869290946491195534),(1660,14020088505352482938909),(1662,10671472775),(1663,1121520016770121873),(1664,114859759342597481028821024),(1669,106115221594269),(1672,990895282651816076),(1673,8597178146578054185105),(1674,1049465169229701254),(1679,11585253399457786454071),(1681,711654512695975969),(1684,19647258443765338347929626),(1688,1035943376841785478),(1689,1040432681274695830),(1690,7158124910807975280774),(1691,113812541137055),(1692,87421308977242),(1696,127007485845651),(1697,11806208973588706598929),(1698,107214598815896),(1702,5866749245605387747352),(1703,127008761307302),(1704,15436054575),(1705,8523413689381267292294),(1706,8486326528305781686406),(1707,19647221500728248306376718),(1708,1035949424827285704),(1710,11437499272096421175334),(1712,127558852665510),(1714,8486326528305781686415),(1716,1080990368299081867),(1717,113808983597131),(1718,7708172398804647232075067671666717),(1719,37783396497499936803749944),(1723,1040445877024710791),(1730,98967590600762),(1731,96217938993287),(1733,1589834447854518322),(1735,810742502202261534),(1738,7158151948349799022735),(1739,101716571013289),(1741,127007485706379),(1742,1080990364205138054),(1743,5866744738157469376545),(1744,1116976276981891161),(1745,123155772055610),(1746,69520060742900351029821599),(1747,10671595667),(1751,824246152782233734),(1752,100617260753031),(1753,1013423729169129617),(1754,16711950531),(1755,9150233644883486842959),(1760,11745353863),(1762,14832705692),(1763,136905372475561),(1765,1040428282691182727),(1766,6457072074813548388382),(1768,96768768532615),(1770,129757808771242),(1771,15435513903),(1772,1008923428546789520),(1774,8892141388778314014750),(1776,1121528814205984944),(1778,708154901664426648692720926751),(1780,9187564032778806075537),(1782,1117024664621359272),(1784,86867928915998),(1786,131951998918686),(1787,1013423729169260689),(1790,13490135175),(1794,96768768655499),(1795,101167352152230),(1796,941344690761965702),(1797,7121294485151041167390),(1798,132506252288153),(1799,114852565094406981922807837),(1801,128104850071694),(1803,136902151209113),(1804,896308694488260742),(1812,87421443252359),(1815,37783211921949165929889821),(1817,136904768495797),(1818,128106460790951),(1819,927820696397815889),(1821,114912791191690),(1822,1008911880251736097),(1826,13909362977973501091862),(1828,100615985537171),(1829,299616551934913580619228512281),(1832,58639654561377445085495434),(1833,932350687727312960),(1834,101167351980179),(1835,87421711663243),(1836,96217939026059),(1838,100615985512601),(1839,1121530463808970936),(1840,58639691477383589835980938),(1841,1414215499172503594),(1842,96217938968721),(1843,869293696008462448),(1844,936862533691826311),(1846,1121523862846480534),(1848,116010759012502),(1849,47153494062834282639138847),(1850,106114617548942),(1852,101167352111273),(1853,72845455328593169156866193),(1854,1116991675178483832),(1855,1040432681274695839),(1856,13087727775),(1858,6715326496793754263686),(1861,101167352135833),(1864,702645114417717281),(1865,124806650757288),(1866,7674777866107433869448),(1868,16443400372),(1869,711647914283884559),(1870,1116978477884440669),(1872,9150404784419448447030),(1873,96217938993297),(1876,136904701386921),(1878,1040432681274720431),(1879,1040437628540108969),(1881,1013428676367556761),(1882,131951059656720),(1883,11437499272096421175318),(1886,7969934784534295027859),(1887,810742502202212376),(1889,927840490828922958),(1890,7600923335263932358715),(1891,1288115257482665998),(1893,1769667),(1895,114363102011531),(1898,1008905284121591904),(1899,47153494062834282639663137),(1900,702645114417979425),(1904,1008893188151312417),(1905,13893132430),(1906,132504104665263),(1907,1035926881885814886),(1908,3579078221848289452046),(1912,113810125037703),(1913,11806208974138932191257),(1914,94911671369464737698267180),(1915,123159127523375),(1916,13282160193960348950568),(1917,1085495068377850032),(1918,9187406391946964574286),(1919,1085463728873529489),(1920,106115489964177),(1921,5030631862747612108302154076405898),(1923,1040432681274515591),(1924,123617129618052973334986786),(1926,87421711753363),(1927,96217939001489),(1929,106390084321065885076029457),(1930,932345739992227975),(1931,87421711687819),(1932,878288799226003489),(1933,37783396492986988307603485),(1934,123709555335313),(1937,716158662683549838),(1938,113260301500443),(1939,106115490029721),(1940,106115020071065),(1941,1841997539315113994),(1942,18136064199188363872485390),(1943,50478224155869445255217178),(1946,69823288434587174737920102),(1948,8597218666330316988586),(1949,12765583798204147130397),(1951,1013427026764472460),(1957,126454440779806),(1959,14020088509750865256508),(1962,1085495068646301872),(1963,10552217703737335218207),(1964,8892267487368790024334),(1966,37783396492999085485940824),(1968,136905372786883),(1969,309514329630174494103362068497),(1971,702628070175957020),(1972,1035907084434268175),(1973,136347495702621),(1975,96768164479022),(1977,11806208971389213605905),(1978,70427898814747242390536340),(1979,1121528813870096557),(1980,932341341542989959),(1981,15436726319),(1982,106394622638973023098249248),(1983,1121528812259319953),(1984,12987070831177367224352),(1985,972892981723054215),(1986,16107814959),(1987,7158165463545855164550),(1988,1288116363168317454),(1989,8265136755452319170704),(1990,1425487),(1993,37782289463144991374442527),(1994,927827290380263451),(1995,11585046203638290464813),(1996,206716307021912),(1997,13824901167),(1998,1121528813870317752),(1999,15571148995),(2001,10604470407),(2002,100059182260251),(2003,8117490716677812420753),(2005,127006680727726),(2006,62265546463902608049389646),(2007,702640713217089569),(2008,44131105699797613446176793),(2013,1080962878159519856),(2014,8265069192108703334433),(2015,126456722620463),(2016,8265069192108837552161),(2017,113811735699591),(2018,131954280882240),(2019,702614872076328991),(2020,10551803340134145040398),(2021,136904768495769),(2022,828748653367812232),(2023,86871821664399),(2024,85770296336442),(2025,616564265231213465769741877280),(2027,927828394523099279),(2029,16107815086),(2030,1080944184179867727),(2031,131956428505167),(2032,131956429406304),(2033,1008893188419747873),(2037,98967590600794),(2038,8855148809893817745441),(2039,711654513232846881),(2040,9150512885652569923662),(2041,1116976276981882938),(2042,67706967192906584519057504),(2043,810742502202146832),(2044,1116976278793887833),(2045,1116978477548707933),(2046,16711950544),(2049,927847637989859375),(2050,113260167028764),(2051,136902151053457),(2052,16107815002),(2053,1035913683047768091),(2054,4543737650481146651058823999266847),(2055,9150593972440189042721),(2056,7600761203479598972961),(2057,8855139800492855271457),(2058,113813212414094),(2059,74962256293718160435437736),(2060,869295894763380881),(2062,869298643206905946),(2063,1040432681274704047),(2064,1085473625686343726),(2065,126458871267424),(2066,72543186845076880935141488),(2067,8321753115),(2070,124806851911818),(2073,557138306461838821665126088838),(2074,136355549855864),(2075,9150449851754554531870),(2076,1035896640617848925),(2078,13892837511),(2079,16108011578),(2080,16108011644),(2082,8486367051903113371681),(2083,1425521),(2085,8301845566324644954248),(2086,58034269170230913495998497),(2088,16107143247),(2089,16107814970),(2090,972877035583225992),(2092,1116998272918437945),(2093,27808651527885493341773846),(2094,69521204549132506755227802),(2095,1008911880251195425),(2096,8265069192107898028065),(2097,136902151151773),(2098,864778000343449633),(2099,864778000343957537),(2105,15034196169),(2107,126457663193152),(2108,15436726362),(2109,8265010636518528974944),(2110,9150666030035837517881),(2112,9187564039375808602208),(2114,123709555286161),(2117,136355548954703),(2118,96718677800160054364004384),(2119,1414190210337841178),(2120,1085463728604979342),(2121,864774697379110967),(2122,15101198489),(2123,127008761045127),(2126,1022417732472496279),(2130,8855446047466539458593),(2131,113256207982670),(2133,1121528812326723753),(2134,37783396492986988307562525),(2137,1121515068766822581),(2138,132504104607790),(2139,309502843506551433487194472470),(2142,1035913684591624253),(2144,10551893412126692392977),(2146,1171591),(2150,1121528813870317779),(2151,8117274542246028517515),(2153,75264192533143952200892568),(2157,309512515282083774287235506190),(2159,101167352160403),(2161,1121528813869990061),(2162,1080944184179867695),(2173,1044962122311065646),(2175,27506087995559712257204238),(2178,1085494517749383337),(2179,8117274542246364078220),(2180,1040428282691264654),(2181,12987016787981905428497),(2190,72542633514826559015665803),(2192,69519950035413760782483590),(2193,123708950913169),(2194,131948911779867),(2195,74961665804228828026634297),(2197,1085494515534741673),(2199,93469629595694),(2200,2398324455051618361358),(2201,67706967156870089911959585),(2203,136903359135890),(2204,123155906273310),(2206,10552249264673216790542),(2207,131956428562528),(2208,106115221528721),(2209,2957667),(2210,13960241230),(2211,106115221545105),(2212,136904701403248),(2217,11584848044704661848090),(2220,30225064172451068555624458),(2223,8855148809891133005857),(2226,7140264880331903830846431583010842),(2228,136355549659256),(2229,1121528813870227632),(2234,864775251229229120),(2236,58034306113265254154682432),(2237,113812742463627),(2239,8523368653385798901894),(2240,1589803657770450986),(2241,87421711753355),(2243,100617059246215),(2246,648586519216644111),(2247,569500175253295125633465442336),(2249,106115221495945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c07d8e7b0131 0x13ac18e840f169e 0x17c80890130182 0x190c0b7808900ea) (w 0x74014803b0c7a 0x217202fc5af0416 0x13ac5a78d771382 0x13f447488e70182)) (q (w 0x88c0b7805f1526 0xa401d86410c7a 0x17e2d7820b003a 0x3b644288d9f03f5) (w 0x369c00b409982de 0x214404c80cd039f 0xa402f8ed90fa2 0x82c00e803b0c86))) (q (q (w 0x762d7816f0442 0x354a014c8510876 0xa47868767046a 0xec32088510112) (w 0x5e47bc4029a07a 0x2d940fd89b30066 0xa6428802901a2 0xc3453d8b511d7d)) (q (w 0xec3ff88010612 0x1fd4321863f0c76 0x109420c84368067 0xa84118823500bf) (w 0x32d417382e504ce 0x3ca44214099823e 0x47c4b58f230132 0x395c7d681fa8133)))) (q (q (q (w 0x264791803b0c86 0x3f7443240338066 0x3140658f0d0133 0x2947614179823e) (w 0x190c7c28a7b1e52 0x4120bcc1790076 0x18fc01d87ff050a 0x299c3fa88010c86)) (q (w 0x74014803302f2 0x18ec3e840298112 0x3ca405286d68067 0x4162d78ee114f6) (w 0x5e63ed820f108d 0x3ca452084f71fed 0xec2d78ee1041e 0xa408281790c7a))) (q (q (w 0x5e431e803b0666 0x16bc0148ee1020a 0xfb41f58ff68053 0xcbc85687d282f3) (w 0x1f7c3f080010417 0xb4c01d420f8f7e 0x1b1c1f48d5d0796 0x1a643d482178e3e)) (q (w 0x20a4000832f0cee 0xf4c107821b104e 0x28fc20585fb10ee 0xec41dd886f0626) (w 0x29404480750702 0x2b6a107c0291db2 0x348c40c8ef102ae 0x82c3ef42219db2))))) (q (q (q (q (w 0x1f643f08e5f0002 0xd7c43b82210436 0x190c320886f06c2 0x1034204803b0626) (w 0x1d4052820f1dca 0x82e0148ed90112 0x1e45a484cd136d 0x2d944ff8ed700f6)) (q (w 0xec3e881751de2 0x3b643ed863d0c76 0x83e10580291a46 0xec40c80d10e9d) (w 0x86c411863d0c76 0x348c76c820b041e 0x7cc01d40298052 0x7ce474863d0c76))) (q (q (w 0x21447788b651365 0x460c6c381ce8417 0x1eaa0e7c74d139a 0x21447788017029a) (w 0x366a107c74d139a 0x83c3e8421b818e 0x1a540e7803b0c86 0x73e2d78029003a)) (q (w 0x45e2107c7ab10b9 0x273454991831b0e 0x3bc410742218e9a 0x55c4e6822116da) (w 0x1a544e681cf044a 0x73e00e85af0052 0x236c0f98cf31525 0x8860a68e64841f)))) (q (q (q (w 0xec321878f1031 0xea0a6c14d0442 0x219432182219d46 0x9760ab8bb4844b) (w 0x33cc01d86431032 0x1a540a682250022 0x1a54107821d1c52 0x5360e785af003a)) (q (w 0x73c0a68f850441 0x5362d7801d0d2a 0x9743b684490691 0x82c01d863d04b6) (w 0x83e06089831dc6 0xa8458184cd1735 0x361c4dc82431842 0xec5b28479060e))) (q (q (w 0x7cc10790a50c7a 0x3b8c2d7801d0d2a 0x7ce0a681cf0182 0x7cc2758445175d) (w 0x41320a6c1cf029a 0x7ce5a784eb156e 0xe204fc09f108d 0x4134022826702b6)) (q (w 0x7434a844522f6 0x27c31e803b0b5e 0x22540a681cf03e6 0x73c0f9809f0c7a) (w 0x2e6c8264039829a 0x73c31d809f061e 0xe47e086430076 0xc3c369814d0b5e)))))) (q (q (q (q (q (w 0x190c31d803b013e 0x16bc0e780391f82 0x8444194039829a 0x844477414d917e) (w 0x1a2c4f641f3909a 0x1a5a107cbfb077a 0x4f42a6836f1346 0x289433b8a5d1d96)) (q (w 0x2c8404c8f61121a 0x17e42fd825305be 0xd94197826b1f3e 0x216420d8419046a) (w 0x1fcc453421d8462 0x29643ae813d02ba 0x28941ed80891d02 0x22a4044885d10d2))) (q (q (w 0x21641188295043a 0x183c482421d8002 0x3b2c2b4816c844b 0x8741a2425d94ba) (w 0x164450989c884cf 0x451426388f70573 0x131404d80c3039e 0x28945a6885910da)) (q (w 0x87420d84191b3a 0x8c44798d370eba 0x2d44128423184ce 0x1d9c31f823084cf) (w 0x3a0441c421d843a 0xb7e00a821c8463 0x3e32184ce511b62 0x34cc01d4331861e)))) (q (q (q (w 0xcde2f1866e8667 0xd1e8b5853717f5 0xf6c0d88be111b9 0xd860a189888693) (w 0x429c162863f2071 0x164482890a686d7 0xe441b043b9a012 0xfde3bd8d32877b)) (q (w 0x10464ea8afb07a1 0x2662211c32f0779 0x10e2214cb0913ce 0x1d940558bbd1016) (w 0x164444089530d8a 0x14142aa8a7e886f 0x16d42db848500c6 0x1d940f58c031e76))) (q (q (w 0x10e62c986c50eae 0xb841c0825306d1 0xf441e98295080e 0xcbc38e87271612) (w 0x3fcc72587ec880f 0x202c0f6443b91aa 0x1d242db86bf095e 0x1a62224c6c50eca)) (q (w 0x1ccc3d3840104f6 0xc6c88244498892 0x115680f803a8637 0x115e46f81b1117d) (w 0x2b40a5c6b50295 0x2ae05589c912fe 0x2b618082ff1399 0x4152163c151058d))))) (q (q (q (q (w 0x2bb2180c15b008a 0x3f1c419445b865e 0x178e8a3803a8a43 0x3b8424090631fdd) (w 0x3b8464385af003a 0x4062240cfef0b5e 0x2bb21e3c089078e 0x201c0d8832f0b22)) (q (w 0x102c2fcc3d30fda 0x1fdc3f288050002 0x3afc18b808900ea 0x747f78481078e) (w 0x4b218bc5af1dc2 0x3b8431e803b0616 0x4b600e85af062e 0x3b84096840f1001))) (q (q (w 0x22403a87e50bf2 0x1fdc24088050002 0x3b62096c01d0b5e 0xa2177c5af05de) (w 0x7409682ef0882 0x4b66d3889e803b 0x21442368aef10d9 0x32c7c642ef9b4e)) (q (w 0x369c0db886d07de 0x741778915025a 0x7dc219846c862f 0x741778915062e) (w 0xc5e1858b9a85df 0x331a1e3c31d0c29 0xc5c01d83c710aa 0x310405981f900da)))) (q (q (q (w 0xbbc40e82130faa 0x14621e3c01d0996 0x11b40fd8ce1017e 0x207410987d5078e) (w 0xbbe00e84cb05de 0x48c5bd90031111 0x195c0de80c103e2 0x190c43241f183c6)) (q (w 0x23420d8db3078f 0x310417781f11b4e 0x58406083c683e3 0x31040f881f703f2) (w 0x2d5427c8f8483e3 0x2d7c6d9806d16d6 0xbbc0f88b031e2e 0x1f24109881080db))) (q (q (w 0x1f444e78bc283e3 0x2084590881887df 0x190c32083ef0426 0x132c03d8073036e) (w 0x44a03dc06d003a 0x257a089c55f12aa 0x281440c43ef991a 0x3dec3e8853b0426)) (q (w 0x7e406386431f0a 0x74265801100f6 0x274203dc06d05de 0x139c22281f99622) (w 0x20644118821081f 0x431467e4433902e 0x369c32188650883 0x190c31e822501d6))))))) (q (q (q (q (q (q (w 0x273c27381f88903 0x10cc10987d10fb6 0x18f432082250902 0x28ac23541f98c86) (w 0x159c29587c30632 0x27ec29d82390aca 0x84c411443389ce 0x1ec0fc446b8fb6)) (q (w 0x1b4177801d0996 0x1f84109882880db 0x10cc273914480f7 0x84c3ef41f98956) (w 0x15d47654481904e 0x122c4804519884e 0x153452e813d0c7e 0x106469b88f31d96))) (q (q (w 0x74265808900ea 0x18a2245c06d0076 0x125c6e08235043a 0x15941c289f50942) (w 0x171224bce591b4e 0x125c2bac5c107de 0x332c28f839c892f 0x203410980328a3f)) (q (w 0x147c444830d08d6 0x122c24b800100f6 0x74265806d0076 0xce17785c10b8a) (w 0x40f45b28d691365 0xbbc0198433005a 0xce245806d0076 0x16c428fcf1b1019)))) (q (q (q (w 0x1ee03d846b0002 0x159c24081f1020e 0x132c0448075092e 0xec2458033003a) (w 0x1ea083c2ef00da 0xe14240810709da 0x125c0f880330ace 0x74265808900ea)) (q (w 0x122c036803b05de 0x2b0c15b82e48067 0x2c5418580bf011a 0xec2458033228e) (w 0xb82019c2ef00da 0x149435085410bde 0x3c748428d590a62 0xb042b385bd1406))) (q (q (w 0xfd44448245056e 0x451c58a83590616 0x365c1e2406d811a 0x5428c821d0d26) (w 0xd64036800b0022 0x1b60449147162a 0x1ee41c82070f9d 0x26c79681b10fa5)) (q (w 0xf4c17082e7052a 0xc1420682810f92 0xc3475a410782f2 0x50c3e881070816) (w 0x3ac0448075040e 0xe7c00e84cb00f6 0x293a083c03300da 0x5e6075840b061a))))) (q (q (q (q (w 0xc1452780850a75 0x3ac08381791c16 0x132c036839f00f6 0x4422036c033003a) (w 0x18e448a89390186 0x450c30040858c76 0x2142f085cb08b2 0x1e7c33786990d36)) (q (w 0x3adc38c87170f22 0x25040008677065e 0x9c4803893f0722 0x21618588c90996) (w 0x22484088911859 0x1c2c31282e4820f 0x30c2258a291642 0x18ec31c89151272))) (q (q (w 0x214083893b11f6 0xea441f830b0286 0x22403a806d1dc2 0x1b6019801d0996) (w 0x21600e8c8720f5 0x41e20290191fe9 0x190448a8d611271 0xa3c14081798c86)) (q (w 0xec00e8085081a 0x18f4112408580da 0xec042808d0c86 0x3514046408580da) (w 0x21418e86150112 0x1b401d8033003a 0xe141f98b76810b 0xfca0f8c8390aca)))) (q (q (q (w 0x7c60f885c1210a 0x411a103c8f50b81 0x344c77d422580da 0x3fb418e84f913a2) (w 0x7fc40b8207044a 0x132c04283a903e2 0x2742042c033003a 0x1ec4af85a5191a)) (q (w 0x3b841cf801d0996 0x3e120f8c033010a 0x1ec07581f10a76 0xec042839f1dc2) (w 0x74265803300da 0x3b2c2b48574803b 0x203441140338ad2 0x3c6c3e4406d9052))) (q (q (w 0x8043ef87d30fc2 0xfcc27f86f900da 0x3c642e28b611b8a 0x7401985690b82) (w 0x231203dc08900ea 0x2a40f78643181a 0x75407183130076 0x21cc8198e73027a)) (q (w 0x7e45b088b31496 0x68423e85330a4a 0x1d40198f190b8a 0x1ec70683f30112) (w 0x742b48eb30b82 0x2e6c0c1407b8002 0x451c58a830b1586 0xec2b485c5126e)))))) (q (q (q (q (q (w 0x19ac5518f1d1f0a 0x3b2c2b485c509f2 0x21600e856900f6 0x1ec0428ecb1231) (w 0x94203dc01d0ad2 0x3b2c0c390191e52 0x3b2c0c38bbf14ba 0x319c00e408594ba)) (q (w 0x24c4ef8a348153 0x3dc07e81d50ba2 0x4dc0c4817f0d9e 0x220a07bc4050372) (w 0x10140ee83b10122 0xfac1f6888281fb 0x1cc0a880ec82ff 0x344407b40ed9f9e))) (q (q (w 0xec444180ed0122 0x2a40bf840501fa 0x3da076c01d010a 0x7742f98d1100e6) (w 0xec47f580f78122 0x3da07ed01d080a 0x41c1d88ed507da 0x21407680fd0b22)) (q (w 0x162c054801d00f6 0x3de1558c7481db 0xeec73e845b0001 0x5fc6c281b1081a) (w 0xfac1f68e0b203a 0x1d4076840b07a6 0x3b6054801d0112 0xd8a07ec15b1789)))) (q (q (q (w 0x75c09081078d1a 0x3f340ca80f10ade 0x41a078c13502a2 0x140ca856f067e) (w 0x4d407e80f10486 0x2145a080890762 0x3b4185803b003a 0x3b4185803b16b2)) (q (w 0x363c1028ed4810b 0x30942a240ed8842 0x30c23c40f18276 0x18f431d803b122a) (w 0xddc78080ec81fb 0x41e042807b003a 0xcbc44d82170f71 0x1b34290859f0002))) (q (q (w 0xe041dd84031096 0xf4c00e808900ea 0x202403d883f020e 0x1b24337413b810a) (w 0x5fe4258ad71136 0x363a0c1c13b2281 0x4ee09d8183177e 0x1ec04280a901d9)) (q (w 0x1b4c55182408153 0x190c811803b062e 0x29aa076c311122a 0xec07182e11c6a) (w 0x81440c80890c86 0x197c4ca856301da 0x22e400e87470cc6 0xb0c15b83110276))))) (q (q (q (q (w 0x41c054808500f6 0x81465a806c81c7 0xc4409d8085003a 0x24ea076c0e30152) (w 0x2a407180ed01fa 0x30b2054c00100f6 0x38e00e80a90762 0x3b642382051045)) (q (w 0x24ea054cb510151 0x214071863d01da 0x2a4185803b00f6 0x95439b866e810b) (w 0x1ec04291328153 0x1dc01640e3803a 0x12400440778bba 0x862024c15b0ba2))) (q (q (w 0x3f8c00e8151000a 0x382a076c07b010a 0x3f8c1f683b7201a 0x644144840481fb) (w 0x73c0bc4107876e 0x5e61db91928277 0x12e2b6815b0095 0x60e2b684630a91)) (q (w 0x740c1817900a1 0x102a028c0ed010a 0x3b4028819101fa 0x7403d808501c6) (w 0xc4c0828ed481fb 0x2b482341059fc6 0x3f40828ed51276 0x3b40288191076e)))) (q (q (q (w 0x1ec04280e3003a 0x75a028c0850052 0x1241f682bd1f46 0x1ec0428fe301c6) (w 0xfb4205801d00a2 0x3f8c07180510092 0x12603d8085003a 0x412028c54d0d35)) (q (w 0x3c10c40ad8632 0x2b462480ed8012 0x3f8c00e8049025e 0x21ec071807b010a) (w 0x2147f180e3015a 0x2da407640ad80f6 0x3f8c0718049025e 0x38e00e807b010a))) (q (q (w 0x1034145827f0275 0x13dc01d807b010a 0xa2071c01d01c6 0xb448a4085810a) (w 0x24ec31c863b1272 0x74071818d010a 0x126056804900f6 0x1ee20481cb15b5)) (q (w 0x6442b6888f1861 0x2d44204835f032a 0x91c02481570e9e 0x41a042c01d0762) (w 0x8fc786811507ea 0x1d3c0398157048a 0x72c56c40ad8d6e 0x297405683f500f6)))))))) (q (q (q (q (q (q (q (w 0x102420682bb0e9e 0x12a203dc6b702ae 0x3e12056c4bb0972 0xec06b894d132a) (w 0x298c43b88c881c7 0x38c75182e104a6 0xb0c15b82c1015a 0x1d3c03983d30806)) (q (w 0xedc0098381033a 0x1d4000808500f6 0xa0c2a585450112 0x55c5978a5d1546) (w 0x1adc09188850b52 0x38e024801d1e1a 0xaf417f80ad01ad 0x38c2058f01057e))) (q (q (w 0x2cbc2a582830b52 0x4c0918aa3110a 0x1adc3a780731e1a 0x2974042807b076e) (w 0x2b600e804902ae 0x221407589c70fb9 0x38e0ab8a5d011a 0x3b62c28c5d15b9)) (q (w 0x15340518e670051 0x164407685030a8a 0x216419780e310da 0x67420581bd10d2) (w 0x1ec1dd8787144a 0x22403a8001010a 0x1adc3a78073015a 0xa600e804902ae)))) (q (q (q (w 0x21b42a686b31e9d 0x38e0ab88850a8a 0x29f473280c100dd 0x21a4071850b085a) (w 0x1be33b807302ae 0x28943c3802907a6 0x1ec1c083bb015a 0x12435b874f00e6)) (q (w 0x43140428001003a 0x7600e80490e9e 0xec066864320c1 0xa600e80b91b0e) (w 0x59c0fb80252096 0x41542b480288093 0x9601281670092 0xa62a48c330a95))) (q (q (w 0x960b3802503f5 0x295c10f86430fa1 0x306c06582990076 0x746208aef03f6) (w 0x960128167000e 0x3a443e582131025 0x2422184708093 0x2c04980910506)) (q (w 0xc601880f880f7 0x27342e38dfd12bd 0x94005801d17fe 0x257c0238030810b) (w 0x2145d187050b8e 0xc6012800b003a 0x11e012801d0bb1 0x171c4af81d30095))))) (q (q (q (q (w 0x4dc03d404b8016 0x11418081990326 0x11c0ad804b139a 0xc6012801d0062) (w 0xdf40ad804501e1 0x1c00e803120ce 0x411449c4031804a 0x12e0a688c8808f)) (q (w 0x2f47e080bb1f19 0xd4c049804501f2 0x744e68e3d0016 0xc601280310ad2) (w 0x1ee833808d0e09 0x2c00e80311746 0x257c2e04031804a 0x1c144e6837d0ad2))) (q (q (w 0x11a4012800b003a 0x2ccc33540858062 0x9c04280451746 0x94005801d0056) (w 0x7403d40278062 0xad2015c0250016 0x21617382e9050e 0x17044af850b1f05)) (q (w 0x64c0058007026e 0x9c015856902b6 0xac0ad856901e2 0xa0a015c027000e) (w 0x1c6fe8bd30336 0x9c0ad8193026e 0x940158e3d1746 0x11ba013c00b003a)))) (q (q (q (w 0x2e67e080ad8c76 0x9c2b18995137a 0xc40158ba3139a 0x9600e800b004a) (w 0x3ef2013c1f31281 0x399401d80c10c86 0x7427e81570e9a 0x7427e815703f6)) (q (w 0x3192018c12d0057 0x2ee00e81570f0a 0xec62c8509078d 0x2ec0128e650ac6) (w 0x2f43c2834a817b 0x3c5c018802b003a 0x3c5c05d40bd8056 0x7ec018802b01c7))) (q (q (w 0x3382018c0bd0182 0xa2402940bd81c6 0x4e2029c0f901f6 0x127c02940e3836e) (w 0x21c07185a720e6 0x940ab80bb0166 0x21947328f8c8177 0x2ed405e80251b4e)) (q (w 0x4b401580310176 0x369c49e40318056 0x306c8c1801d004a 0xae0158031003a) (w 0xe14018c3ef0b81 0x221410f8d4c8177 0x4446d87cf14ba 0x2f6012801d083a)))))) (q (q (q (q (q (w 0x22144ef85250505 0x12414c40e382ae 0x7405d80e30093 0x38e05e83850b82) (w 0x15a40db808f0225 0x23c7d8885c811f 0x369c2e3856902e6 0x23e012801d0b4a)) (q (w 0x2cf2024c01d0091 0x22143a781f700e6 0x2742024c04902ae 0x23e05e8049011e) (w 0x1adc3a783551535 0x87c14c8c530ad2 0x217400b8243047e 0x369c05e8025003a))) (q (q (w 0x1adc29d861081e3 0x3f42d280e281fb 0x6dc4288e5700d6 0x12405e808f01e2) (w 0x90c1e040498056 0x14240ca804d1772 0x19ac62c8529176e 0x2afc67f8025003a)) (q (w 0x15a42e281570ad2 0x2f677f803a811f 0x219410e86430132 0x3c6012816101c7) (w 0x255454982152009 0xec00e80150b86 0x17140788e6501c6 0x3c60478299004a)))) (q (q (q (w 0x15941c2849d00a5 0x36cc2e2841b004a 0x23e04780f10182 0x8741208ab30c51) (w 0x943358bb3046a 0x2682078cecb09f2 0x38ec078855f1142 0x13a427c84ef09ea)) (q (w 0x23e024802b011e 0x8ec19a8d590b81 0xe1427a8075003a 0x440068bb909de) (w 0x12427c808f1fb6 0x22c02940f18056 0x42542e28565070a 0x14e0598011004a))) (q (q (w 0x23c02984e901e1 0x419a015c02b0092 0x440464049811a 0x293c31d848680a7) (w 0x14c045c43522be 0x14e27c802b003a 0x13e4015801d0115 0x26b455086548117)) (q (w 0x9400e866b070a 0x15a4765408f89de 0x23e00e808f0fe6 0x94046801504b9) (w 0xac029808b011e 0x32441468e0880a7 0x22e2b4802502a2 0x1d7400b820d10b9))))) (q (q (q (q (w 0x442b48030802f 0xdf4012808b002e 0x7401580530e0a 0x128c883850a8063) (w 0x93a029c431093e 0x1cac5508137219e 0x38f401280530506 0x745d1815d139a)) (q (w 0x1e45448f8c811f 0x23c091824f1f9e 0x9422684191f82 0x74015803108ba) (w 0x2654056408f8a72 0x23c2a280ad8ac6 0x3f044e68ba302ba 0x1064015801d0062))) (q (q (w 0x27340568ba2811f 0x7420c80ad9f82 0x1c2489c889a8167 0x1e5c3dd86c70f5e) (w 0x140c19786770ce2 0x3c61ed85450002 0x1c6441f87230e11 0xe341978eb70072)) (q (w 0x3c409e81510002 0x1d482f804b1746 0x3c600e802b004e 0xa0c27d8631041d) (w 0xc846f040fd8942 0x4dc21f835d0372 0x2d744f78bdf0d42 0x740188e3d1746)))) (q (q (q (w 0x18ec4d441058056 0x3f040a881050c06 0x2cc078900f01fa 0x1174012844d011e) (w 0x745d18e3d0832 0x142a07ec02b0062 0x13ec21880530246 0x403c07e8545219a)) (q (w 0x113471e8ba301e2 0x23c059845d004a 0x14e0158031003a 0x7431d809f0ca1) (w 0xac01880ac811f 0xf4c53140ad803a 0x43340dc8253148a 0x1d4000852505c6))) (q (q (w 0x26ec0d88995061e 0x150441f893b1512 0xe415080b50a92 0x18fc32180470076) (w 0x417c0258ba30c76 0x73405680531f82 0x38f4012824f010e 0x740158031139a)) (q (w 0x2cc0a885488167 0x7345d18053015a 0x14e00e802b0062 0x7344e689951f89) (w 0x740188fc100a6 0x7483b40ad8056 0x2cc55180388167 0xac00e8ba311c2))))))) (q (q (q (q (q (q (w 0xc60188053015a 0xb40238639013d 0xb4023913f003a 0x73426f84eb06a6) (w 0xac00e8ba3139a 0x442bc40538062 0x1c141be808b002e 0x74018805309d2)) (q (w 0x2c7200bc02b004a 0x3b2c4af803180fa 0x27341be85690b8e 0x1b2029c01d0e0a) (w 0x257c00084350406 0x171c4fd803107e6 0x1f60158017003a 0x22e1c08e8b1489))) (q (q (w 0x184a04fc0c30075 0xc3c06186651c26 0x18e4320846f0076 0x1f4023801700a6) (w 0x93a056c01d0056 0x10ac0278e9503a2 0x7403e8e3d015a 0xac00b8053004a)) (q (w 0x11a027c01718ae 0x13c2b4801d105e 0x158c14189850056 0x5c02981cd0ada) (w 0xac00e804f0ad2 0x2e8c3f98048809f 0xac00e8053009e 0x1fcc03d4049802e)))) (q (q (q (w 0xac00e804f9746 0x14c00b909480a7 0x3f0431f804680a7 0xac00e805300f7) (w 0xed400940498092 0x4bc55181951bd2 0x93a029c56f02a2 0x3dfc029807d9d9e)) (q (w 0x38f401287ad1846 0x2e8c2b781cd139a 0x3f02029c01d1ffa 0x3ff402380530c7e) (w 0x7403d4047803a 0xa0c0918fa680a7 0x5440978aa30a8a 0x14c3d6807d00f7))) (q (q (w 0x7344e68e3d004a 0x3ff40238ba30ade 0xac00b8049003a 0x18a42f587fc808f) (w 0x3ec06e8a430782 0xd640098321056e 0x134091812503ae 0x32442a28549032a)) (q (w 0x340238017004a 0xac00e812f02a2 0x11bc1878a9c8093 0x7429e8fc10c76) (w 0x3f0402480539f1a 0x24c25284990a7a 0xac00e895f0506 0x1260238aa3002a))))) (q (q (q (q (w 0x3f0403ec62f011d 0x17ec03f40ad803a 0x262c1878667004e 0x1d45848725011e) (w 0x2b4321803b1486 0x12c8078fc10002 0x48c0908c6f07a6 0x15342b4856f033a)) (q (w 0x24c03d81d903c2 0x7412c82830092 0x54400a80170056 0x12609780471546) (w 0xa3428d8e191921 0x7402489cd0ad2 0x207c0a8802b004a 0x126015801d02a2))) (q (q (w 0x3f7a03dc0170b89 0x2a2203fcecb13d6 0xa5401d8075016a 0x2bb460a8643065e) (w 0x6c403f900f0cee 0x93c82f89cd0422 0x162c7e080250092 0x323c013804b07b6)) (q (w 0x1ec023802d0002 0x20fa013c01d0056 0x11c02480270072 0x9e00e802b00f6) (w 0x124013803911c1 0x9e023801d00f6 0xb400e807b0171 0x144201cc02b008e)))) (q (q (q (w 0xc547ac86631f9e 0x3f3c19880fa8097 0xc6c007407f83b2 0xe4025807f026a) (w 0x21c0168fc1002e 0x38f40128049049e 0x74015807b139a 0xea007c047004e)) (q (w 0x3e347e04027861e 0x124127831f016a 0x3c2b489cd004a 0x12a201cc01d0056) (w 0x273471e808700e2 0x12c3e180528097 0x6140c58c3300fa 0xe479a80f91f82))) (q (q (w 0x7341278283010e 0x158c2b68e3d139a 0x74024800f0ad2 0x177c00b802b004a) (w 0x9e404c400f808e 0x3c02740178c76 0x2742007c01d0056 0x354c1a2401d8176)) (q (w 0x38c62082351366 0x19b46208da71e2e 0xae02d83ce804b 0x9ba01ccf090d31) (w 0x2245968d15194e 0x126181803a808f 0x3e02025c3db1125 0x1a14549404f9412)))))) (q (q (q (q (q (w 0x44ac4f640538076 0x1c6181877880b7 0x3b0c4f6863b1f75 0x22417f877880f7) (w 0x1fe388803a80fb 0x1c3a043c9911249 0x2e1c80b408f87f2 0x1a744d18d5c8127)) (q (w 0x5dc45a40ad8bf6 0x40dc32788468167 0x203a05ac8351096 0xf6c617842901ce) (w 0x1c6038903e8173 0x722042c0851a65 0x3e644a740bb8e02 0x38e1bf803a81bb))) (q (q (w 0x21613283f70109 0x3c62a6815d0ff5 0x2c2207cc2eb0681 0x23b445d896907b6) (w 0x14b448889c681f7 0x41609e837e81fb 0x419410489c70fed 0x41e46f88f703c6)) (q (w 0x44e0d0810506f1 0x36a08ac08d0fa5 0xc2431183511776 0xc3c5cd901f05c2) (w 0x328a092c2650e76 0x4f4096c0851fae 0x12ac0f187c90ed6 0x235c2c8812504ca)))) (q (q (q (w 0x39c45f4412f9192 0x265c5f04135827a 0x3c43bf4139927e 0x12ac4a087e11efa) (w 0x1c241c0833a8277 0x25fc376872312ea 0xf441938308829b 0xc3c5cd82e1052a)) (q (w 0x1c8c3af814d0276 0xc4bf86ed12e6 0xec09781b104ca 0x37c17e413b8c86) (w 0x22044a982710982 0x36c04d83811fae 0x328c1ed83d707aa 0x290c1fb80851a66))) (q (q (w 0x1cec09d813d06fe 0xc255864703c6 0xec09781b104ca 0x153c22440db8c86) (w 0xf941f381af0aaa 0x16440f28be11302 0x228c82c88d70cee 0x232c42b88bf11aa)) (q (w 0x37e32385df1192 0x10046ae82730175 0xf5421b87330e3a 0xe34214898907ae) (w 0x22044a988bd065e 0x6c43218be10b22 0x4ee1ed8428825f 0x6c40978941115e))))) (q (q (q (q (w 0x5de2c88be0825f 0x4e409788e111de 0x177c06d80df0362 0x9ec54b40db801e) (w 0x1a6c3e48459014e 0x291c3d481250d32 0x215c13286470bbe 0x37e1f383e50cee)) (q (w 0x21465181251fad 0x4302097c265027a 0x49439687c912e6 0x2f9409780df07fa) (w 0x37e46a84ab03c6 0x3f4450b80f91c5d 0x19dc06f89c71022 0x99454a88d511ae))) (q (q (w 0xf6c082814c81bf 0x2dc1e640f98362 0x3ab44038327138e 0x99454a83810736) (w 0x381409280d4820b 0x41206ac26505ce 0x272426086ed0e46 0x354175830f1d36)) (q (w 0x6c42ed80f912d2 0x12ac0f1800301be 0x35606d86430076 0x1a6434d87771df1) (w 0xbdc17c898b0dea 0x44c454b86ef0656 0x2343e480a72182 0x191c4e387ed0a5a)))) (q (q (q (w 0x23642b88cb1186 0x204406fcfd10fd1 0x416446b8677011a 0x177c45f88d51146) (w 0x161a046c0d501b6 0x271c4e48e9d0962 0x1c9c40286c50eae 0x22ec4b480fb1362)) (q (w 0x4160d8890d11da 0x141c3dc86f30155 0x22f440780b91c1e 0xe6c1c680e710a6) (w 0x43486d40ab8362 0xff442988bd101e 0x2e60d880b70852 0x10a44c483db01f9))) (q (q (w 0x2ac05c80e7065e 0x2ae08281b10c8e 0x3c6c3f789c71025 0x236c45288ef0846) (w 0x2340d881050156 0x400780db01aa 0x22bc0bb88bc811b 0x36841cd88928157)) (q (w 0xba205cc9310fee 0x4f415089f10136 0x34cc4b3823305d6 0x2c9c8c38ead203e) (w 0x44a06ac26511ee 0x25cc3d884e30382 0x1cb4397855b0aa6 0x2e41cd8cc3146e))))))))) (q (q (q (q (q (q (q (q (w 0x19dc1ed80d50fee 0x249c132873b1266 0x138a06ac931118e 0x1ec453b81a90b36) (w 0x52421484590a2e 0x54c51b81e50e5e 0x19dc8468a3907b6 0x354456838d1266)) (q (w 0x24c4463892710ce 0x78c083905e81b7 0x3f406d800081fb 0x190c01d808d11be) (w 0x36e40a897e811b 0x248a07ec60f081d 0x231449088ab211a 0x3c47f8410591ba))) (q (q (w 0x3e421488aa81e3 0x2484491805307b6 0x78c46e88c51e4a 0xd4c2418c74820f) (w 0x26041f28be50732 0x23642c88bfd0562 0xb4207854d1192 0x235442b88c30c8e)) (q (w 0x22fc46b88d50cee 0xea086c08d020e 0x25a4089cf9301f2 0x46345ca412591da) (w 0x220a097c4c709d6 0x3e439d902d07ee 0x9944ec8a7122f6 0x140c44340f9888a)))) (q (q (q (w 0x26c86290ff144a 0x28ac261837508e6 0x3e401d8f93025e 0x153422281b103c6) (w 0x44c4a040f9805a 0x3945cf40f981f2 0x242c3e58503169e 0xc47088ef1ec6)) (q (w 0xb42a681b101f2 0x234083810d01fa 0x1b1406d89c881cb 0x36e0d880fb0e4e) (w 0x158c1a987531621 0x3f6488880701f3 0x4ec46d80f90fdd 0x1114020842301fa))) (q (q (w 0x4340d880db005a 0x396046810701ca 0x353a07cc7650b69 0x13ac1344107845e) (w 0x44c491410d98ae 0x3960728000825f 0x4e60d080b712ed 0xd4c2b180d91621)) (q (w 0x103c49280b900ee 0x2e647b802d088a 0x17ec664898d0d2d 0x19dc331865d05d6) (w 0x33245c6869681b3 0x1ee43da87351316 0xf6c06c862b0d56 0x78c05c40d98cee))))) (q (q (q (q (w 0x24cc06a88c707b6 0x237c04689130002 0x94c05640b981ca 0xb46a78b910a9a) (w 0xf6c50f8892815b 0x231c04689131266 0x24c405c88ad071a 0x3c00080e511be)) (q (w 0x21484e8a88811b 0x22ac09d89228173 0x23482940d59242 0x4bc089905081cb) (w 0x258a072c08d01ca 0x414c0d888b70276 0x422c31d808d01ca 0x414c0d880d5011a))) (q (q (w 0x234804808d01ca 0x2f94783814e81ab 0xec50f864f0702 0x234446188c90c7a) (w 0x2cc470340e591aa 0x1894544412fa03e 0x5366fb80930186 0x230c1c0814f17c9)) (q (w 0x1cc44c588f882f3 0x1f2417d81790802 0x18f401d85db029a 0x23446a88d101ca) (w 0x26c5ca40e581aa 0x2e606180b882f3 0x26c4b98f570109 0x6c420084c10e5a)))) (q (q (q (w 0x61608989628307 0x1f540c3ca1f0c9d 0x62e0c182fb0313 0x9940c58381025d) (w 0x18f401d80930172 0x3540468125030a 0x1434209412f81ca 0x2a5c09a864e8317)) (q (w 0x32443489670702 0xc9209ac09b019e 0x4d454482e7053a 0x99449687d305f6) (w 0x18f401d80930172 0x4bc498892d124a 0x201a05cc0d5011a 0x60c1c0839b029e))) (q (q (w 0x176c09287e105f6 0xec132814d152a 0x3940c281130c7a 0x49604680d50172) (w 0xc9c3248bd71d59 0x1ec44c5866f0d56 0x1cb439787310f76 0xbec1ed86771992)) (q (w 0x5342e487d31266 0x24b431e803b0126 0x39405c81251262 0x1bda049c0d5011a) (w 0x1f6c26086fd05f2 0xf5c1ea80c30136 0x41f4214803b1416 0x251c89282d712c2)))))) (q (q (q (q (q (w 0x177c45b88d110ea 0x24c06a84ab011a 0x416432788c88173 0x36c072ca1f11aa) (w 0x49606a80930172 0xe34097c0410059 0x25cc487897e826b 0x1004260872d0136)) (q (w 0x6c409a818905f6 0x1dc677413581ca 0x10409e8a00829b 0x30c0a6802d0bba) (w 0x3940d88125026a 0x35405c863d0076 0xe340c340b98126 0x24c44968925115a))) (q (q (w 0x24c06a808d0172 0x39629689888173 0x1e3206dc0db11a9 0x230c092c02d088a) (w 0x49209ac0d50172 0x36e06d838d1152 0x1042b4832f01c9 0x4d40d880db005a)) (q (w 0x24e05c809301aa 0x2e404988f70249 0x5e2049c00f01aa 0x1de01680770a9a) (w 0x1dc1a984c71621 0x1fbc016844500ef 0x238407488a50846 0x294c45f845711b6)))) (q (q (q (w 0x3c46d8a53024a 0x23404988ed11d2 0x21401d408d8002 0x24e067848c810b) (w 0x16da05cc2650259 0x1fd206ac4c90b3a 0xe6c4b38f87230e 0x92c88e40db8702)) (q (w 0xe0406d8e071cf2 0x247413280f10c9e 0x131c0bc40db9242 0x3c606c892281cb) (w 0x29d2096c9d90075 0x3545de86dd0a9e 0x1041c680ac81ab 0x259c7c340ad805a))) (q (q (w 0x67409d413584ca 0x5e65fc803a829b 0x161a0c1c5db0085 0x61646381a11b46) (w 0x27541e882571531 0x10a0c4c7170e42 0x17d4021416b82d6 0x1c5c3908410831b)) (q (w 0x64e17d88f08323 0x1aaa0cac4d90075 0x234c08241998b7e 0x1ee41c687350306) (w 0x3dec01d889b03ca 0xb141ed87730cee 0x408c1b5819b97e2 0x6fa0e5c08d0353))))) (q (q (q (q (w 0xb9416680791906 0x33241c082eb1e2a 0xb7438440799986 0x1cbc3908a190f62) (w 0x144a0dfc3db0e5a 0x3d3c0318453090a 0x1ebc6018f810b6e 0x1c9c39087570eca)) (q (w 0x26c0df807901f6 0x24c47b581b10646 0xf6c255808d03c6 0x190401d88d512d2) (w 0x1a62031c08d12b6 0x16dc3b1898b1822 0x191c3548a4d0c56 0x16444c085550a9e))) (q (q (w 0x1d0426982fc80f3 0x262c2db86990bfe 0x1e43db87b50eca 0x153c320864705d6) (w 0x16da03cc5911302 0x1ccc3d88765149a 0x155403c84010e5e 0x26041f283e70a9e)) (q (w 0x16440c1905903ca 0x19dc42b88cb0c8e 0x231c46786410076 0x18c04688d700f3) (w 0x9cc54c41cd8396 0x1b1c4e489d522a6 0xf5419786f30e3e 0x1e220e7c42907ae)))) (q (q (q (w 0x7460e787590ed2 0x130420081890e59 0x18248904189871a 0x9c417c87e10186) (w 0x1a742aa86bd047a 0x1ea42c7858d0e82 0x62417581cf03a2 0x26241ea83d7027a)) (q (w 0x22f4197838d0852 0x2204320803b0306 0x24cc4ae902712a6 0x7340e58063011a) (w 0x6b41cc8c928313 0x7944588061054a 0x285409d8c15037e 0x19dc0d885910646))) (q (q (w 0x17944ee41ad87b6 0xe3484681530e5a 0xf6c33b892b115a 0x6b67c981ac839f) (w 0x2340c4818d039e 0x18e0e681cb00c6 0xf437982eb1bc9 0x226c60a87b9052a)) (q (w 0xf601d83db0cee 0x1c2439087af0331 0x21ac0458327138a 0xe641ca838107b6) (w 0x19dc49f839b0ff2 0x4ec457803d0b2e 0x24e43208925010e 0x232449f8941011a))))))) (q (q (q (q (q (q (w 0x1d0a045c64700c6 0x1aac34c908f0bfa 0x1cc439087b11316 0x22c661872d0e5e) (w 0x21c01e85970b2a 0x24fc33b8647124a 0x1904464894107b6 0x18e04680631272)) (q (w 0x22e04684d912e1 0x40d404581ad0551 0x23481f9041011a 0x23403183a500c6) (w 0x20844e387fe80c7 0x62603091588117 0xdc20c6c52d1d6d 0x26c09e860508f6))) (q (q (w 0x24cc7c4897f0333 0x6b646b81e312e6 0x2e3c2a680310301 0x244432389c7035a) (w 0x12fc0cb41ad89ce 0x386409e82430262 0x2e64441847b08fe 0x25cc33086050986)) (q (w 0x355c39682950136 0x67c27383ff1a52 0x244489187e10bb6 0x324c09e87f08263) (w 0x71c0938081032e 0x324a040c19f038a 0x1c8489e83cf013a 0x162c04086e312e6)))) (q (q (q (w 0xa4431784bf161e 0xbac17b8f550cc6 0x201c89187e10262 0xe041ca839b0732) (w 0x139c488895303c6 0x176c46b8829033e 0x26c0c740818076 0xff43968973227a)) (q (w 0x67c21488bd0102 0x1dd40d680b71052 0x257416286410076 0x25a404681e311ae) (w 0x22a040c0630c8e 0x204820408b9202 0xbac0bd4081811a 0x4c61ed89c4824f))) (q (q (w 0x24341c08931024e 0x49e40289b11176 0x1cb450c87211ad9 0x25d20bdc72f0f62) (w 0x49c49890db0332 0x18c3b988d50102 0x3847e44127811a 0x1abc3dc86f30dd2)) (q (w 0x18bc25f8b0f0b16 0x350c17586630c56 0x209c3ef819f02f6 0x139c09389c72246) (w 0x243446a877307b6 0x3860318081011a 0x11d208dc11b07f9 0x49e3d886a90b16))))) (q (q (q (q (w 0x49c3d0417b8e5e 0xbac7aa85fb0d32 0x263c315817b0802 0x49e273867717ca) (w 0x198c317815d06b5 0x2fdc51082eb0a06 0x139c33b9059118e 0x448c3e489c71022)) (q (w 0x18ac08d417b9186 0x2dc0bd898f032f 0x2fc42738127138e 0x19dc031808d1186) (w 0xf2093c08101c2 0x1fdc58781b10b16 0x1fd427380d90a9a 0xe6c3ff863f0c82))) (q (q (w 0x162c2e0403d8c8e 0xf402581e50a9a 0x36201ec3db0cee 0x8a407b417b97ce) (w 0x162c0bd84e714da 0x1ec435586ad0926 0x19dc3238cc90e5e 0x3de1cc839507b6)) (q (w 0x18415289171925 0x26bc0f583cf1ed2 0x184a0ccc1e31ef6 0x371409e85331eea) (w 0x1ee437983790b5a 0x1534315862f0d56 0x364331817b0cca 0xbac1c083db0cee)))) (q (q (q (w 0x1bcc3638198835b 0x8ac116866e8333 0x1ab424982af18ea 0x6643cb87b90d56) (w 0x3dc0d684e709f2 0xf6c33b864703c6 0x18c0408127007a 0x3841cc8395011a)) (q (w 0x22c31f860e81ef 0x22e0b781c1138e 0x8ac19687410879 0xf3434c84f9211e) (w 0x1c844c5817b135e 0x162c2498b0f12e6 0x153428b872d0e62 0x12c66181e50236))) (q (q (w 0xf6c01e808b01ee 0x78c0708677024e 0xf60408063011a 0x1ffc09891231325) (w 0x367405786390552 0xe6c07985db1ad2 0x25ac81a8381071a 0x67c2d0408b92e2)) (q (w 0x1914847875b0362 0x1a6432484590e86 0x174c24987211316 0x46c28b872d0e62) (w 0x22c0258cc303ca 0x40d433b903f07b6 0x18c2d78081007a 0x18e477803d811a)))))) (q (q (q (q (q (w 0x3112040c03d08ad 0x2e84354814900c2 0x1ebc0f481eb07a2 0x1eec37986c70eae) (w 0x1862c887970f2a 0x22e034838f1925 0x262c1e88ba10d32 0x1bb4377872314d2)) (q (w 0xf4414a8b80815f 0x1ee42a186c7088e 0x164446c86a90a9a 0x16d42298a4c81c3) (w 0x22c5d040f78b6e 0x1b1c50c8d5d07a2 0xf7c3b4875f0e3e 0x16441978aed07c2))) (q (q (w 0x49e22987428117 0x22c2db85b5091e 0x7ac09e809b01c2 0x179c2f080af03d2) (w 0x141c28280610cde 0x3b41ef83e10a06 0x60c452832f15da 0x22fc471885b0b22)) (q (w 0x18e431f90770cee 0x237c47386410076 0xf447680630102 0x25540184081811a) (w 0x213c409847512be 0x236c3918a690f62 0x21cc23a4031917e 0x2ea42c4408b8a06)))) (q (q (q (w 0x1814239847b0116 0x7a40f5813d0136 0x18c33b80310dda 0x204470845711da) (w 0xf40468c2920ee 0xb4424487428063 0x113c2a986a91806 0x2c3c0c087ef0b16)) (q (w 0x1a5c409854d138e 0x29a43d8898b109e 0x236c37686ef0e46 0x1fba057c4e70cee) (w 0x1d544e3898b18b6 0x22c61785891026 0x26c302847308f6 0x2bc0f481eb027a))) (q (q (w 0x22fc46d80310bc2 0x18e447680630cee 0x204470845711ce 0xf40468c2920ee) (w 0x18e14a8c148063 0xc601e803111bd 0x1aaa01eca8f0075 0x4592040c5d50ba6)) (q (w 0x1bb44b98a690ebe 0xc4000408b8b22 0x10c067816a8063 0x38631f8818815f) (w 0x2dd2098c641231d 0x5ae2c884911ad6 0x3e72018c00f0061 0x18bc29b88ff157a))))) (q (q (q (q (w 0x3d845678b89182e 0x1f84813878a82df 0x437a0c0c9411246 0x15ac27241838746) (w 0x3a642a2419993d6 0x67e8b583470a6e 0x39e20d6c56b1979 0x65c6f041c5875a)) (q (w 0xf6c1c08675032f 0x22f47ce8bfb0492 0x182c23041cb8082 0x15bc0b641cd8d4e) (w 0x2c00a8a5d1d96 0x73e33a86f082db 0x2d8400e85250b59 0x3b2c09e85450b82))) (q (q (w 0x742ba8378803b 0x15120e8c5671d96 0xeec2b786f1105a 0xcbc09e81430fea) (w 0x8d408341d3918a 0x21844e487ec820f 0xb42ee856f0136 0x3cd20eac13d0286)) (q (w 0x3b8c2ef802d0ac2 0x7863b285aa83b3 0x1dc406a85cb1b15 0xf847cb86aa81ab) (w 0x1bb478487230f62 0x9f20f8c1ed16fa 0x7c437687710f22 0x14ea0f8c32f03da)))) (q (q (q (w 0x1dc40041f3940a 0xb489289610846 0x1de385841f088a 0x19cc3e981e10f29) (w 0x2e7c0618503054e 0xb42a684ab0bba 0x41a0f0c63d0076 0x11920adc15102b6)) (q (w 0xb45908a2b0186 0x24cc33b893083f3 0x1b143c8897f0cde 0x94c1b7871d0e32) (w 0x18947578ded1ac2 0x4f40ad88eb03f2 0x18f401d917b03c2 0x107c2e4832f00ee))) (q (q (w 0xb4222870b0082 0x235a03bc5af0112 0x231c50f88d11eba 0x2dba03bc07711aa) (w 0x7862d783791562 0x1a0a03bc0770001 0x354c06989450c32 0x30fc3e28523001a)) (q (w 0xb404485dd173e 0x391456a41ff888a 0x24cc100c6770722 0x3f2101c9310fee) (w 0x26247b585910722 0x11cc10181b116ea 0x784002858302b6 0x78c08681ff027a)))))))) (q (q (q (q (q (w 0x104197854d088a 0x81603b8089005a 0x148c3a9849b0afd 0xb45568b9f14ba) (w 0x47c0d88202840f 0x81c09e81e10c2e 0x1dc2d78205061a 0x22401680410a9a)) (q (w 0x10ec002815a840b 0x4f433b859103c2 0x1dc0f181ff11ae 0x22401680410a9a) (w 0x81446388d51186 0x1fb41c8801a83c3 0x4f45b88811023e 0x231c0f0830d040e))) (q (q (w 0x814465885711aa 0x224016854d0082 0x6e00080770b5e 0x1da41f0871f0151) (w 0x16d44fb8061070e 0x429c58689230ede 0x244c4908863122e 0xb4c1b74077865e)) (q (w 0x1bbc391871b07a2 0x3c944628c010dda 0x1da0f0c1e30c86 0x51c0f18f250bbe) (w 0x22ac462832f03c2 0x6c044803b0c86 0x6e4026829a80ef 0x29f45db852510ca)))) (q (q (q (w 0x2541418aa3026e 0xf42026c54511e6 0x217c393809585aa 0x13440c85930872) (w 0x323c63e85450a06 0x51c0a480770a9a 0x108c3fa81e1027a 0x24844898f25065e)) (q (w 0x245c46288631156 0x22401d86431f0a 0x2aa026c01b03c6 0x22445588ad1f4a) (w 0x28c49140778b5e 0x45a41dc8be1123a 0x2ae00d90090362 0x54443280050a3d))) (q (q (w 0x3b4281854517a6 0x248448e89231fe2 0x2ac2a683b917c2 0x1dc0f181b1065e) (w 0x6c829801b2012 0x4de43082028157 0x1d943fa85b3100d 0x185c20381430eae)) (q (w 0x4de04481370362 0x68455880f9080d 0xc342d78137023e 0x1f8c0d8817681f3) (w 0x4de2d78ff11b42 0x31342db84af1225 0x1b143ab876503d6 0x2ac430b8407027a))))) (q (q (w 0x153409b811f0342 0x6c03b85af01f2 0x3e602680ab061a 0x10ec09bc11f0341) (w 0x235c2c8867717c2 0x3e446a88c7118a 0x6c02680770156 0x2414092401b8002)) (q (w 0xec31e801b1276 0x1de044812e809b 0x1fe440e8005058d 0x24fc4a084231e36) (w 0x7fc0928925010e 0x13403b81e3021a 0xab8036 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,127005874454574),(2,869281600038428811),(4,98967590600839),(7,33),(9,98967590600851),(11,8855450578555702919247),(13,9150625498183242088479),(14,15101263895),(16,9150512885651294593079),(18,10671595665),(19,132503030603822),(20,13288784018),(21,34714165490186653896648644401968018193376327450641),(22,15503917263),(23,596758434082319724361089867919),(24,16644571167),(25,15100780697),(28,8296436495377361965758123587502114),(29,1425454),(30,113809520910382),(31,75264229494205337832972438),(32,14564114486),(33,1035928528602734689),(35,1121522765549543591),(36,132503030833198),(37,309521584070535900715809177632),(38,614090803558053607391675809823),(39,309514329630174497402702463008),(40,1693472765024043064),(41,927847088031793183),(42,594245979606659892016111157279),(43,309515236545769524621889232925),(44,309514329630174497402702397472),(45,75264524642084675843883178),(46,571996608915730494711707213879),(47,1117024664487215299),(48,277626578289396584992366900060826532368057391879766034),(49,51686190997011962943463450),(50,1414163272303001611),(51,284745856257174233466464870422),(54,1117024659453141020),(55,216445342257705386581963009143826253578296),(56,1035927981598810170),(58,12214255649),(59,127007486124086),(60,337600155644373591944705114283721315794976),(61,9187518993483057954984),(62,126456790638765),(63,1121528812326428718),(64,208915598712892),(65,2028369718219765427300904573444102),(66,1040432129304018990),(67,123151745015835),(68,1581239),(69,86745962143575041993080858),(70,136354945564703),(71,6368961371981203983421693099384878),(73,8855369496720516964464),(74,11584821018158558298127),(76,1080977170065604742),(79,113809185431598),(81,37783396492999085485949016),(82,132504104542361),(84,33800682143498843958449921802457903283449052364834),(85,5030609572572796502784994433040415),(86,571996610096425681727873622075),(87,8486434619646318420065),(88,72539792432453599763890207),(89,126457663111222),(90,5030631850959625915637973905571870),(91,12886179901),(92,69823066965558152855208080),(93,421967084667289578646179748031015021772834),(94,1085460979356147758),(106,555361594456864510574088710960276478246944),(108,4888575735319791783350985038454816),(109,2765619114075678405521922414001856428865232928),(110,206724829847640),(111,3164365419753731018449847020945437),(112,113260167487516),(113,4685689749835030899639020742246426),(114,63171650280566999824457754),(115,123707273224246),(116,12281847872),(117,123708951249053),(118,309521584070553929409513275418),(119,1013428677307285661),(120,40047212624286020653442881115908431904),(121,131956831862838),(122,136903090692231),(123,63145469517484062153555043572781842464),(125,777501305156404365060546715674),(126,8892308038459885322264),(127,9187564043223428407471),(128,326700151378299546211801669983348491108358),(129,1035946675779780808),(130,96723216082077982483136544),(131,8523328113839105458310),(134,1085481322737418398),(135,247603725516224686323537100806),(136,2028471242300489109506482273075206),(137,571983611118188938019704406047),(138,1013416579323084816),(140,123709018464398),(141,37783211994006760236449824),(142,87421443170350),(143,1085473624813707417),(146,127008694198466),(147,33853944740284237334806572),(148,126034796605192810220724249),(150,1040455772025577518),(151,127007486033974),(152,69519064361954161272938528),(154,69822624248208382640603270),(155,8892199934473621725211),(156,58034195018417962018398230),(157,309521584070432314625576140826),(159,131955221004312),(165,16321753051493542756696070),(166,383799195574960857913384951840),(167,571990867219176207610987880582),(169,36574286156377732552253472),(173,8523328113839575326858),(181,4198810400709563766922617561538582),(182,136902285377694),(183,616566985868155841040919036048),(185,123709621993496),(186,788217355561451536),(187,37782510941178460310331418),(188,100615381377070),(189,40047557459937898337490874703765004320),(190,547234787217611050929297162374),(191,5030428808541203500803246392754206),(192,8265069165718276866079),(193,136901480063123),(194,12766155791090414207007),(195,571990864525631769989467275296),(196,30225064172451068555624463),(197,1040445327000789077),(198,767590832042617238132737105951),(199,1013423725142311024),(200,8377068488243220769338017951662106),(201,4169401060404111015953),(202,9150666050926625431598),(203,41377110001501482094820368448185892896),(204,1121528813870358722),(205,5030607096390449317910368517365792),(207,75264524642092372760854678),(208,10469236763),(212,614087780985245649633462984736),(214,16712081609),(221,1013426478418354370),(223,6510963002542203947807878729392159),(226,136901480013993),(228,767611684168065468537604784168),(229,5050916748230382974608704941768736),(230,75264524637600869506449592),(231,136901546942581),(232,1288166397725376543),(233,7505108109757482847560078916313111),(234,5801385710607045715102535124246551),(236,1121523314701435022),(239,66497856869814173953056908),(240,62261709077207332587560982),(242,37783211921949166198521888),(248,11419330894642318123974591293242859993234495684622),(249,1085494518890381469),(250,1013428677575827609),(252,72544072581559933971546287),(255,596756922039461888294231720086),(256,309521584070576429813651939350),(257,614064202909882007857639383062),(259,74962293187205209953534102),(261,932341340804718745),(263,75264524642104469603319961),(269,127007485845643),(270,94018043199622),(272,87421443252270),(279,873790146729820294),(280,13087727646),(281,873796743799586950),(282,124804368777350),(284,1085491219214647472),(286,14905419600110310195234),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(292,9187564043225642967215),(294,1013429216861216791),(296,107214464712872),(301,131952066846832),(303,824256599686324359),(305,824254950284402785),(307,878308042021896360),(309,8523413684433464967302),(310,9187514500330670375112),(311,1035927981128999046),(321,116561924391106),(322,1121528813870129327),(329,8892371075658583056529),(332,15100739608),(335,16108011567),(337,95669055742090),(339,2332719768173730046861926101008415),(340,16108011610),(342,3166841946426044148029137236295895989476368410),(346,98967926169768),(348,309514329630138465305336471566),(354,15436726396),(355,1008890439305085024),(360,114859537981668596111482906),(364,126457662865432),(365,71335109796399563205386286),(367,107213860454534),(374,1085473624812920889),(378,1080969473349263407),(387,1040427732532715665),(388,6752310067930112245898),(401,2535585955985303143781221217329166),(404,932332544376094855),(409,1040432681274490926),(411,111829918476949987696984103),(414,12081062034),(417,9150296712868308394014),(420,34231515423619814515075923824446013471),(422,9150409317152643817502),(423,113810125045895),(427,7708108006276379231926934898696224),(432,16926990841650492131721241),(435,7969948303029691416722),(437,126457662414941),(441,112163474841735),(444,1288115257482666006),(457,11806208973589042167833),(462,9187559534127987933328),(466,131956832206944),(467,1414224295265525810),(476,131955220553821),(478,36572035410388216220696601),(481,6369444191570174390306302847287351),(484,74960558977053760920043654),(494,1035941176275222675),(500,1072109273214080734491128037431),(504,7158106903557298151558),(505,1013431425616298014),(507,1040432131384664214),(515,1059735010793124028277760385050),(519,1085494518890488002),(522,824246153520488512),(523,1121523313090658473),(529,299616248301339463385859964953),(532,299616248522722925113529073690),(535,1013423729102020743),(537,1085491219147538625),(541,614064202946775497104503005216),(544,1302663),(550,1035941177416278150),(552,5050916748228279694518374927654944),(554,1040432681274703918),(555,105557411487771),(559,1008889883777048600),(563,75264524651106718908276895),(566,1008893737839968352),(572,96218878451854),(584,309514329630138465305336471574),(587,1013416580531609757),(595,127008694198414),(598,156546007539287597799713708712786114355226),(601,86441553675610017862246425),(602,30226244894692669982834698),(606,1121520016837673154),(613,10201333784),(614,62569364446896191171780767),(616,1080987069696835665),(621,1823976541990764550),(626,1121528813870358744),(632,788217356367257724),(635,106114617516185),(638,1008911880117485601),(640,9187577558973267321032),(650,2776769480360502217774230455141569187490816022),(653,123708346933398),(654,1121528813467484317),(661,8892375600152152965314),(662,1013393482733314071),(663,72845455409661261185933454),(667,136903761952962),(669,132506252443842),(670,1040453023850643650),(671,1121515617918664857),(686,36271464338120168576712728),(696,1121528813467697346),(697,87421308977276),(699,9187564043776003088578),(700,1013423728632242329),(702,9187491977934554128578),(704,113811198828679),(721,510068776465049429567603081233),(733,8892344040315849678878),(741,23757373539),(742,1049463519492432011),(743,29079742750146929419105613692732178458),(747,284745856294081232413839851546),(749,12282355847),(753,106115221299246),(756,1035941174060400774),(758,8117508746471296704656),(760,1841990940500246534),(763,9187564042676491493576),(768,13282160193960348811304),(770,1085491219147604110),(773,9187564034978970435768),(774,36573585072016539659739153),(775,132506252238926),(779,3914940843157395123115444261830678),(782,614085967080020912123780710544),(790,1639371844329504812),(793,6752323568832181616776),(794,869293696008708231),(795,131957301805228),(807,36574175444400737622622240),(809,37783101264017565484982304),(812,9187514500330804592840),(816,1085468127255675049),(831,118761216139399),(832,1121522766153629891),(835,37781108803955435071840270),(839,13825441839),(840,16443408564),(842,1008911879848075288),(849,37781108803955435071840278),(859,10671571097),(860,75262753488934623501328414),(864,15089887040847405711394),(865,309521584070576447955929595929),(866,3514655),(867,3547451),(869,1085491219147350155),(871,6494033123002691993736),(873,1040428282691068039),(878,1837523629186318408),(882,3416349),(883,3514653),(885,1040432131183132718),(889,3547423),(893,1769969634775760968),(895,96217939001483),(896,10884029392041627942946),(900,94905288935630121780789279),(901,1117024664487215311),(905,932341339932188702),(906,1765472633426133038),(907,3383607),(909,3449143),(911,3547447),(912,3383611),(913,3416379),(916,1711498158918041660),(922,3547457),(924,936862535235526815),(925,132502896615590),(926,14942272545964605792262),(927,3219811),(928,299613227610234533879222730786),(929,4132561611054912176172),(930,10671538203),(933,8892344074404938547394),(934,1008911880117420065),(935,10671562894),(936,2535585955985303166299219354181646),(937,1085484072456282306),(942,711649014735487006),(946,3514721),(947,1035908187906162790),(950,1080944184179867760),(951,614080523629807733137775984672),(953,136354878570616),(956,1035927981665935533),(958,2535600816706162261670369016897568),(960,8486326530504804843567),(963,1116972981198831736),(972,9150296712870456139806),(974,16711606425),(977,1121515068766748853),(978,11585118278274758623261),(982,16711803081),(984,3416445),(985,11806208973589243494429),(989,3383667),(990,1040445325121413270),(998,103915929821352),(1011,16624574865262352122691598),(1025,37782326473739374294351901),(1029,14351814606019314769930),(1042,7084337941654727483424),(1047,1425511),(1051,1008913531800780833),(1057,869293696008708238),(1063,940939013525403965817992208413),(1064,113810125070475),(1068,80273610948666),(1070,864771402066083904),(1072,819738701105192983),(1074,927821796849270862),(1076,80273610948698),(1078,1008886590141939808),(1084,1035927981598695563),(1087,127007485771859),(1092,1116998822272401560),(1093,72542633438249967421751326),(1099,1121528813870399686),(1100,116010826260627),(1101,14020088512500852293692),(1102,123705729687635),(1120,3691774919419057713945379395207200),(1126,1121520016233611421),(1138,11806749441829015871520),(1150,5050916748228279694518374927663136),(1151,616566985868155845438965407888),(1153,594258371207203095932471533600),(1155,131953609588783),(1156,9187564043224904753297),(1167,1049437680969285774),(1172,98967590625448),(1175,67706930236360894014677025),(1185,69521499480840709301821490),(1188,1013423729303273619),(1189,94906284942713212645924888),(1192,1085463728604979335),(1194,1013431426757443741),(1196,131955221250102),(1199,1013431425616593053),(1202,1040427732599824519),(1205,16108011726),(1206,126453434687504),(1207,8892204440823505682574),(1208,16108011694),(1209,3383583),(1212,9150621011629736509529),(1213,594278926414552331282430550159),(1214,9150666047626010296409),(1216,36574286124867380446691360),(1218,113813212225681),(1220,16926990841650492131721238),(1221,3449209),(1228,11806461178467179749408),(1229,36574286124865180886564896),(1230,126450682552347),(1231,13023838195441448722446),(1234,114363102060679),(1235,2892091),(1237,87421510426771),(1238,1121520015293784209),(1240,37783174906860529969782809),(1241,7637740263871517638790),(1242,75264155599128906498711686),(1243,96768768565387),(1244,810744151738220686),(1247,309514329630138468605683499040),(1249,9187347845152077373612),(1251,1085491218274820249),(1252,10551947470165694996494),(1253,11806461178465904492561),(1254,1008911880251637793),(1257,100615985512590),(1258,11437526296992653131814),(1259,8357145113593232685493246939848736),(1261,1085495067303862445),(1264,98967590600871),(1265,1085466478256726191),(1266,10551974489564368805902),(1267,2629947),(1268,1013431426153570446),(1270,9187564043223227007144),(1271,136904768422041),(1272,19647258394216945615552526),(1273,869298643206906003),(1275,309521584070576447957808676896),(1276,1715924790516776992),(1277,132506252411087),(1278,1040445324047597713),(1279,113811198828698),(1282,1040455223813357725),(1283,1121520016233693378),(1286,309520072249075010235386822685),(1287,132506252411081),(1290,309520072249192106574746091552),(1291,309521584070549411513952895005),(1292,3383643),(1293,1013424279059447961),(1294,8892344074404334502082),(1295,15503843417),(1297,29319845686888028321480733),(1298,80273610948732),(1299,716158662817660986),(1300,1121523314701467842),(1301,127007553347786),(1302,1121528813870244034),(1303,15436054641),(1304,29319845722916825407553568),(1305,8264857495984155508782),(1308,309519768837001462063827255318),(1310,594269555984914069065441632368),(1311,132506721984685),(1312,106114617548957),(1316,55915217504139753480732694),(1318,7707625169460437396075983185518664),(1319,131955221053470),(1320,15052993577442018426905),(1322,131955221332032),(1325,788217356300238987),(1327,932341340804694166),(1328,1085473625686343855),(1329,34758831188952601950732314),(1330,18136064257745605194104854),(1332,3416411),(1335,869292043183980590),(1336,1085494517078286505),(1340,1013423729370587295),(1341,132504104575133),(1344,136904701649103),(1345,517287690242628605853346771535619414253600),(1346,16108011715),(1347,596758433233301074223644999712),(1348,1040432130981970062),(1349,126457662914590),(1350,10469515325),(1351,113811198754951),(1352,113262583087151),(1354,15503745190),(1359,8892199937223676985390),(1360,118761551487123),(1361,14295441555),(1367,72543814295617704243101838),(1368,15033663581),(1370,1080987070167130256),(1375,14497112214),(1376,114363102126219),(1377,103916265373852),(1379,596749969571990183645884940344),(1380,896312544523829383),(1382,96768432914478),(1383,1121528813870252205),(1387,1116979576859156510),(1390,13651153631026661179442),(1392,1116976274834137143),(1395,8523269561548874702986),(1398,309521584070553912365539541018),(1399,113810125013127),(1400,14020088509751603503133),(1403,96718529974000387191210001),(1404,113648177637742084650664052),(1406,7084369466306188484638),(1407,1116999922856960055),(1412,11585073225236054728730),(1414,136353267228750),(1415,1085491220020134095),(1416,114363102503110),(1420,1116998272919207993),(1424,127007486197902),(1428,936862535503962271),(1437,4462655056206179551408873255616652),(1439,972863291822096522),(1442,9187559539076260069576),(1448,12953493680),(1449,1855551773201891388),(1454,136904768684244),(1456,15101264077),(1457,100617260679225),(1458,113811198828691),(1465,100615985438855),(1466,27808651491856696322809878),(1468,788217356300263559),(1469,136904298872982),(1472,8486322025257252274310),(1473,1085497268139204777),(1482,29319698112917294823981070),(1483,132505111232683),(1485,96768768483467),(1486,1080990366487117992),(1487,127007687565462),(1491,29319845736440270149648410),(1494,23576857725373137717116934),(1495,936862535235395729),(1497,118761551290515),(1501,1085494518957400233),(1505,113812742332555),(1507,37782916774043986778521632),(1508,309517654397557380915957006361),(1512,1950076232918024206),(1516,10470252679),(1517,1116980128896860280),(1520,29319845736435318991872026),(1528,15436726330),(1529,7084346957107501006992),(1533,1121530463808970968),(1534,37783211944481459865616416),(1538,16107815036),(1539,123709823770769),(1542,710635919714376543991970873366),(1546,37783211921946417352228890),(1548,10671538315),(1549,1008911879848984609),(1552,96218408804491),(1556,131956831944768),(1559,37783396492986989851140125),(1565,8523220016453804769414),(1567,127007485771922),(1571,12953518141),(1574,12766119758996068589594),(1575,136903694680181),(1579,13960339651),(1580,118761349963929),(1589,11806353092076122865689),(1590,11806461196059701379097),(1591,127007485812883),(1592,136355548954671),(1596,614090803558139176332473483398),(1597,1950141653927059482),(1599,29319845686869884500394006),(1607,15503917257),(1609,30225064158939170161885194),(1611,118761148637319),(1617,100616455241874),(1618,127005875232903),(1620,136904701452438),(1630,136905372664009),(1633,11806479192865622130720),(1634,131956831666206),(1636,11806479192865622065184),(1637,16711819465),(1639,16443408573),(1646,136904768463029),(1647,100615985504398),(1649,9150301219222755262584),(1654,113261911916591),(1656,74960116147105199498666038),(1657,8892204438073652748433),(1658,309514329630138468605683433504),(1659,869290946491195534),(1660,14020088505352482938909),(1664,114859759342597481028821024),(1669,106115221594269),(1679,11585253399457786454071),(1688,1035943376841785478),(1690,7158124910807975280774),(1691,113812541137055),(1692,87421308977242),(1696,127007485845651),(1703,127008761307302),(1704,15436054575),(1706,8486326528305781686406),(1708,1035949424827285704),(1710,11437499272096421175334),(1712,127558852665510),(1714,8486326528305781686415),(1716,1080990368299081867),(1718,7708172398804647232075067671666717),(1719,37783396497499936803749944),(1730,98967590600762),(1735,810742502202261534),(1738,7158151948349799022735),(1742,1080990364205138054),(1745,123155772055610),(1746,69520060742900351029821599),(1747,10671595667),(1751,824246152782233734),(1754,16711950531),(1755,9150233644883486842959),(1760,11745353863),(1762,14832705692),(1763,136905372475561),(1765,1040428282691182727),(1766,6457072074813548388382),(1768,96768768532615),(1770,129757808771242),(1771,15435513903),(1772,1008923428546789520),(1774,8892141388778314014750),(1784,86867928915998),(1786,131951998918686),(1794,96768768655499),(1799,114852565094406981922807837),(1803,136902151209113),(1815,37783211921949165929889821),(1817,136904768495797),(1819,927820696397815889),(1828,100615985537171),(1833,932350687727312960),(1834,101167351980179),(1836,96217939026059),(1838,100615985512601),(1839,1121530463808970936),(1840,58639691477383589835980938),(1841,1414215499172503594),(1844,936862533691826311),(1846,1121523862846480534),(1848,116010759012502),(1850,106114617548942),(1855,1040432681274695839),(1856,13087727775),(1858,6715326496793754263686),(1865,124806650757288),(1872,9150404784419448447030),(1876,136904701386921),(1883,11437499272096421175318),(1886,7969934784534295027859),(1890,7600923335263932358715),(1891,1288115257482665998),(1905,13893132430),(1907,1035926881885814886),(1908,3579078221848289452046),(1913,11806208974138932191257),(1914,94911671369464737698267180),(1915,123159127523375),(1918,9187406391946964574286),(1921,5030631862747612108302154076405898),(1926,87421711753363),(1927,96217939001489),(1929,106390084321065885076029457),(1931,87421711687819),(1933,37783396492986988307603485),(1939,106115490029721),(1940,106115020071065),(1941,1841997539315113994),(1943,50478224155869445255217178),(1948,8597218666330316988586),(1951,1013427026764472460),(1957,126454440779806),(1959,14020088509750865256508),(1962,1085495068646301872),(1968,136905372786883),(1971,702628070175957020),(1975,96768164479022),(1977,11806208971389213605905),(1979,1121528813870096557),(1981,15436726319),(1982,106394622638973023098249248),(1984,12987070831177367224352),(1986,16107814959),(1987,7158165463545855164550),(1989,8265136755452319170704),(1993,37782289463144991374442527),(1994,927827290380263451),(1995,11585046203638290464813),(1997,13824901167),(1998,1121528813870317752),(1999,15571148995),(2002,100059182260251),(2005,127006680727726),(2007,702640713217089569),(2015,126456722620463),(2017,113811735699591),(2021,136904768495769),(2024,85770296336442),(2025,616564265231213465769741877280),(2027,927828394523099279),(2032,131956429406304),(2040,9150512885652569923662),(2044,1116976278793887833),(2045,1116978477548707933),(2046,16711950544),(2052,16107815002),(2053,1035913683047768091),(2058,113813212414094),(2062,869298643206905946),(2064,1085473625686343726),(2065,126458871267424),(2066,72543186845076880935141488),(2067,8321753115),(2074,136355549855864),(2075,9150449851754554531870),(2078,13892837511),(2079,16108011578),(2080,16108011644),(2089,16107814970),(2092,1116998272918437945),(2093,27808651527885493341773846),(2094,69521204549132506755227802),(2097,136902151151773),(2107,126457663193152),(2108,15436726362),(2117,136355548954703),(2118,96718677800160054364004384),(2120,1085463728604979342),(2121,864774697379110967),(2123,127008761045127),(2131,113256207982670),(2133,1121528812326723753),(2134,37783396492986988307562525),(2137,1121515068766822581),(2138,132504104607790),(2139,309502843506551433487194472470),(2142,1035913684591624253),(2150,1121528813870317779),(2153,75264192533143952200892568),(2157,309512515282083774287235506190),(2161,1121528813869990061),(2162,1080944184179867695),(2173,1044962122311065646),(2181,12987016787981905428497),(2194,131948911779867),(2195,74961665804228828026634297),(2199,93469629595694),(2203,136903359135890),(2204,123155906273310),(2212,136904701403248),(2228,136355549659256),(2229,1121528813870227632),(2234,864775251229229120),(2237,113812742463627),(2239,8523368653385798901894),(2240,1589803657770450986),(2241,87421711753355),(2247,569500175253295125633465442336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400130 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac07cc1251191 0x6c0f1804d021a 0xb1c5cf404d8002 0xa9c21185030ff2) (w 0x4944928087127e 0x1c2c8bd841f0b92 0xb24255832f088a 0x2ae00d8077009a)) (q (w 0x2ac07cc8c301f1 0x49449240ab8036 0x146c265410d91ee 0x185c09e8143040e) (w 0x1dc222810d0362 0x134055830d0036 0x17a026c01b01f2 0x134000405f883e))) (q (q (w 0x108c8458020809b 0xcc29681731312 0xce1978a050b82 0x301200ec24d0039) (w 0xcc036801d0d46 0x402419781b100be 0x6c7f0808912b2 0xce0269053009a)) (q (w 0x47c4a08f1b1039 0x190c211803b0ff2 0x22bc4928087127e 0x13400d8089122a) (w 0x31ec2a240ab8066 0x30bc70785030f72 0x3e94073880f117a 0x22402088bb115a)))) (q (q (q (w 0x29c08a40f98156 0x19dc35181f11036 0x244c4988933003a 0x177c47b8867124e) (w 0x740f040a7865e 0xc3400e8616821b 0x29c0d8810d0076 0x13405580f9065e)) (q (w 0x17ec01c40a78066 0xac4316865f0f06 0x1aa435684890c56 0x29a43d8898b0b0e) (w 0x3f441bc86ed0dde 0x19dc00e81f30342 0x190c01d830d11ae 0x231c46288a31192))) (q (q (w 0x230c465885711aa 0x2240198647014e 0x6e000804d0036 0x7642a680e51621) (w 0xb42228a290f5a 0x18f48a4893b224a 0x21845e840338076 0x2e542dc81b10ed2)) (q (w 0x27cc0ef80128073 0x50c606881d05fe 0x25043fc89c90d0e 0x31bc01c8925010e) (w 0x26c06784c7020e 0x45ec58884a3093e 0x1eb40ec854d0ade 0xb4222816d1452))))) (q (q (q (q (w 0x3aa40f18077065e 0xce00d80890066 0x26c7c0899f0fd9 0x1eb40ec854d0ade) (w 0x228c46488d7005a 0x6c0448033118e 0x73a019c01b1502 0x74c3fa80610776)) (q (w 0xcbc0d881470286 0xc2c268404d90c6 0x248c026851518fe 0x78c7f083b917c2) (w 0x3e1401d808912b2 0xd9a026d0090362 0x42cc70b82e91fae 0x1ec1e9829504a6))) (q (q (w 0xbfc58483d106de 0x3034391871b0616 0x74400e86ed0dde 0x6c4197804d0ace) (w 0x2244ac900903c6 0xcc7c2803b1d52 0xce01990530036 0xcc026cf611459)) (q (w 0x3f2c3fa40618036 0x22ac19781e10286 0x1ee0448643118a 0x18403d82850075) (w 0x400d80330c06 0xce2cc88028037 0x30c60384e913d1 0x3ca427b825080c3)))) (q (q (q (w 0x7ba03dca410af2 0x1c643628723012a 0x3c00d40958e3a 0x13145648b808037) (w 0x290427b8ee6814f 0x6c415440ab9e52 0x135c4b640cf8036 0x1ffc0a1816b18fe)) (q (w 0x25744a180ab0b22 0x3672055c1e30c72 0x50c5478801147a 0x224079896b027a) (w 0xf7c3608a5081cb 0xb442da880104ea 0x1d7c0a883230fce 0x24c24287230f62))) (q (q (w 0x1bb44b9808b0136 0x5ac4c48c7f16ea 0x15c41180e503d2 0x21d44a389630b22) (w 0x25ac03e8d690156 0x224079832f074a 0x400d80cf0552 0x15e007801b12e2)) (q (w 0x14ba049c13710c1 0x24a055c4eb0186 0x407453040938112 0x80c1868dc71386) (w 0x24c03e81a1023e 0x402b81b10036 0x35741c0840c8127 0x94c1e887250e36)))))) (q (q (q (q (q (w 0x26c17282e7052a 0xcbc20386c503d6 0x40498057061a 0x24c0448fa48127) (w 0x22400d80b2819f 0x29842938cce81cb 0xc344e186a50a8a 0x52a07cc0890082)) (q (w 0x7c04e810b0ab2 0x140c0f580ed174e 0x164409e85450116 0x27dc1768980803f) (w 0x214c00f88bc8117 0x4f407c88bb0082 0x19a41e8401f8112 0x1c8c3d88069149a))) (q (q (w 0x134c3768505096a 0x7a482d8b7509aa 0x22f400f85910922 0x39425580ab0f8e) (w 0x15c1868647115a 0x33c04988b100fa 0x7e000801b0112 0x1a601d86411339)) (q (w 0x3ca40528a7b1dcd 0x78c32087ff1286 0x15c01d8143065e 0xf42049c01b003e) (w 0x1bb41b7872305a6 0x1a404981e9012a 0x6c00f803b065e 0x190445a40698002)))) (q (q (q (w 0x1a404ac03b0127 0x7e044801b003e 0x4ac0e14069810e 0x449c1c3808307a6) (w 0x3574368893f071e 0x158c38d880b008e 0x1d4c392809d0a1a 0x2ac29783d10faa)) (q (w 0x408c40e829504a6 0x26c08f82e505ce 0x5240a181eb0ff2 0x185c37386c5028e) (w 0x23ec00d830d080e 0x22bc197886b126a 0x1a402b801f0112 0x6c00f8939105e))) (q (q (w 0x40fa00fc00f0002 0x1a600f80578036 0x3da041c67715e1 0x143c2ae88d70cee) (w 0x16142da848508a6 0x6846d181851dd2 0x29a43d8875f118e 0x232c76386ed12e6)) (q (w 0x204432380011192 0x228c0a187ed023e 0x190401d80690112 0x33e00f801b119e) (w 0x2eb4244808311ad 0x1d8450c87b10b0e 0x231c6d185b70ebe 0x1d4c2b1804711aa))))) (q (q (q (q (w 0x27429782e7098e 0x2044067809b03ce 0x50c0a387ed023e 0x228c42b88c30292) (w 0x1f2431f80011192 0xec5f8830d0156 0x1a400d88cf0c82 0x2352041c01f0112)) (q (w 0xf4c33b8a611386 0x198c31586af0d52 0x235c2c885b7098e 0x25cc3d8875f118e) (w 0xc3400088c90dda 0x190401d807100d2 0x22400d801f119e 0x235429b8046813b))) (q (q (w 0x1da438f836d0722 0x235c3f685910b6e 0x94c4638379023e 0x14bc17384c709ba) (w 0x20c04e81ed0136 0x19045f8803b061a 0x228c00d88cf1186 0x1a400f88c90112)) (q (w 0x111c0be401f801e 0x2afc27081bb0a8e 0x15a42e285c103ea 0x4f400f852d00c2) (w 0x11e00d808901e6 0x2e7458483d31e4d 0xde40d086ed0e46 0x6c00f84f700f6)))) (q (q (q (w 0x1a61de903480c3 0x6c40d088f701d5 0x1a2c5a2407b803e 0x1eb42808567173a) (w 0x1ec30b8069060a 0x184197801f0532 0x15c00d807d008e 0x25c400d808901e6)) (q (w 0x6c4b580010036 0x3d545cb8f38808f 0x15e2738089061a 0x11c00f88cf105e) (w 0x18c79c40618036 0x3e41f18f551d42 0xec45e830d00fa 0x22d4407858b0c82))) (q (q (w 0x14b403d80eb143a 0x18400d8089027a 0x12ac30784e71436 0x4082031c01f008e) (w 0xdbc1e9838105a6 0xcbc584818d07a2 0x203c42788bc80d3 0x12ac307808901d6)) (q (w 0x1ec438d8069115a 0x1bb4377872314d2 0x139c50d806303d2 0x22400f84ab0c1e) (w 0x186023806100f6 0x375418986cb0545 0x18bc23d80570cc6 0x7c273801b00c2))))))) (q (q (q (q (q (q (w 0x2fc202bc001008e 0x185a030c0570036 0x41e401d81b1061a 0x7c00d801d1ef6) (w 0x6c04480610166 0x23ca00dc04700ae 0x200ec9010c7e 0x222200dc00f0036)) (q (w 0xa044dc401f861a 0xb9c23c85e316a2 0x11e16480c30616 0x1f2446b8f1311a1) (w 0x3c4c4264057918e 0x18641e87c1108e 0x18e5b288791365 0x28c4258ea90d71))) (q (q (w 0x2024520802d0a9a 0x1b1c50c87b1109e 0x1843b4875f0ec2 0x18f4422803b008e) (w 0x20f400088470c72 0x1b0c3f24061909a 0x363c1e9884b09ee 0x2d4420583811386)) (q (w 0xec03e830d081a 0x5fa034c8450c82 0x102c39f83d30b96 0xb24142830d0e2a) (w 0x1ee2ef8647109a 0x14100815b0fc9 0x3c6c40481ff027a 0x1600d8833107a)))) (q (q (q (w 0x1ec002804d1095 0x2134255832f00d2 0x400d883300c2 0x1600d883f2272) (w 0x2244b8903d00c5 0x169c2f68d0a80c3 0x374455a90151086 0x7ec0de8e69006a)) (q (w 0x2d94023887900c6 0x2244b889ff01a2 0x1c2c3108b20806b 0xa84266406981a2) (w 0x418c0de8c2108fe 0x1a475489b916a2 0x27fc0688b651cea 0x40f45e1876c80d3))) (q (q (w 0xec31e825b088a 0x7ea01ac03500d2 0x344031830d1ba2 0x369c3b3407b8112) (w 0xacc093408390a2 0x16d42db8cf9092a 0x1b9c3b287af038e 0x200c39387210a0a)) (q (w 0x208485e900b0f4a 0x2764958591119e 0xcbc04e903d0105 0x25740008939119e) (w 0x191c03d803b0c82 0x35040834035806a 0x1401a84451786 0x3ca002c005207a))))) (q (q (q (q (w 0x25201ac0770112 0x6c418807b0112 0xd60028089006a 0xd40448005025d) (w 0x33da01ac96b000b 0x6c5454077817e 0x2b0c6d3821c80f7 0x3704206840b1b4a)) (q (w 0xec43c807d061a 0x1ee044807b1ef6 0x248201ac005006a 0x18ec03689231e36) (w 0x13c2041c25b1b4e 0x94c036819d216e 0x308472c86ff027a 0xec04180991832))) (q (q (w 0x40248298f85065e 0x6c0028a4f0882 0x1e944d3910a812b 0x7ec491881902ea) (w 0x96c6d381610c76 0x311a051cf850076 0x26dc4218a650766 0x31409e8253033a)) (q (w 0x26460c8c210dfe 0xee4197803b0146 0x110480490531f0a 0x1404a801b149e) (w 0x313204ac0051fc2 0x47c3cc40a3833a 0x3c6c01d88090116 0x44e44258ad70c86)))) (q (q (q (w 0x20cc41d884d107a 0x26dc59f40ab8036 0x1adc0ab811f0a9a 0xec21d830d0116) (w 0x235432185910cee 0x30e46388c511ae 0x2ac440d83e315d9 0x21a40fb8da7033a)) (q (w 0x33e49889331a72 0x20a420583d30959 0x7dc6d38a6f033a 0x248c2b98a250c86) (w 0x21943218a9e81cb 0x3ae11f82410486 0x11dc06a86431e55 0x3744138f671032))) (q (q (w 0x1e941e8858705a2 0x1b1c50c87b11316 0x1da43af87610ec6 0x2ac419780e50b6a) (w 0x67409185450a9a 0x3ac6d3816103ee 0x33e1978647019e 0x24847f880210edd)) (q (w 0xec72c801e8043 0x30640ab80210c86 0x177c22080c3019e 0x1404a80350156) (w 0x2ae1868dca8043 0x180c51f8e3313d9 0x369c43640c39b8e 0x190c01d80ab1cb2)))))) (q (q (q (q (q (w 0x250449f8f1b103a 0x20fc4648925122a 0x6c04a80c30042 0x1032010c035000a) (w 0xd6044830d1b4a 0xd45a887cd0815 0x840004095861a 0x8400289588043)) (q (w 0x3af403740cf8112 0x1fac0fb81fb014a 0xf4c2ac8cf1158e 0x1034205808b0702) (w 0xc3405588bb1d42 0x190c45a803b0186 0x6c41888ab0c7e 0x22445685910082))) (q (q (w 0x22f40008089115e 0x2240108005019e 0x315c4bd8ee2800b 0x23ca010c427084a) (w 0x6c41c80210c76 0x2402010c005120a 0x34dc01d86411f56 0x1400d88390112)) (q (w 0x29c45a889e080df 0x1ec7d58a95061a 0x107c04486290c62 0x4410e841b0832) (w 0x8400280150016 0x1eb40ec400580de 0x1be594803a8043 0x1ee40c87a51245)))) (q (q (q (w 0x1a62045c0e11041 0xcbc33b8d5d066e 0x33e00d8cc48157 0x186067806112d5) (w 0x33e0318bd913fd 0x25c14183eb1e7d 0x10bc5778dd10c6a 0x1f443c8a79019e)) (q (w 0x11e044804700c6 0x1f646a8d6d12d1 0x1702067c30b0075 0x3562b38ffd073a) (w 0x1034147861f1705 0x2561868035012a 0x14ec4aa8a0f12bd 0x15c46e285f681bb))) (q (q (w 0x8d463c40e18a3a 0x3ae150803a81cb 0xea076c29d0075 0xb2406b40cb8196) (w 0x34e16480d281af 0xea07cc2e10075 0x31401d410b84ca 0x2fe05f803a818b)) (q (w 0xea064c0c90075 0x276c01d40d181a2 0x456610803a821b 0xea08fca710075) (w 0x2e0401d412b930a 0x51e1648d54826f 0xea0a4c5810075 0xb24135414b9a6a))))) (q (q (q (q (w 0x56e1648d6482a3 0xea0b9ce050075 0x297c01d417d8e26 0x616730803a82ff) (w 0xea0c6cdd10075 0x365401d41a18e72 0x6ee544803a8373 0xea0e1ce7f0075)) (q (w 0x198401d41c79482 0x7466b4803a839f 0xea0e9c2c91875 0x2e6c01d41d994b6) (w 0x79e84b803a83c3 0x2fca0f5c6d30075 0xc2401d41ef8592 0x7d64b7803a83e3))) (q (q (w 0xea0ffc2c907b9 0x39d401d420188ce 0x8165bc803a8407 0xea0a7c14f0075) (w 0x373401d42079ca6 0x8364f1803a8413 0xea108ccf30075 0x45fc01d4213a122)) (q (w 0x85e72c803a842b 0xea10cc3e90075 0x98c01d421d8e76 0x89648f803a843f) (w 0xea114c3c30075 0x92401d422b8b9e 0x8d63de803a845b 0xea02ec05d0075)))) (q (q (q (w 0x242401d423b860e 0x9068bd803a847f 0xea121c5cd0075 0x21e401d4247904a) (w 0x93e4b2803a8493 0xea128cdc10075 0x24bc01d42559366 0x9763bc803a84b3)) (q (w 0xea131cf0f0075 0x3fc01d426591fe 0x14e164805281ff 0xea080c1010075) (w 0xfdc01d426992a2 0x9c62ed803a84d7 0xea038c0710075 0x82c01d4273892e))) (q (q (w 0x16e02d803a8417 0xea0bac1750075 0xb247d5401f803e 0x2e605c803a84eb) (w 0xea0e2c1c50075 0x1dc01d4035806a 0x4d609a803a80ef 0xea031c0630075)) (q (w 0x29c01d41f983f2 0x36e06d803a814f 0xea057c0af0075 0x1a401d41cb8396) (w 0x6460c8803a80d3 0xea023c0470075 0x4416f403b812a 0x80c4f040958016)))))))) (q (q (q (q (q (q (q (w 0x33c05f807716a2 0x3c00240778476 0x18e40928844800b 0x1400d8847149e) (w 0x40fc0929052819f 0xa7c0234203800a 0x3cba023c00512d6 0x306408a83e3034e)) (q (w 0x944139809900da 0x30147c2832f0106 0x11c00281252012 0x352041c203019e) (w 0x1de002806900ee 0x11c03b8a811f09 0x33c0008083000a 0x6c2198a8a808f))) (q (q (w 0x1203bc047000a 0x1442e04083824a 0x13cc10c83f30f52 0x102c11c838107a6) (w 0x20ec32190b5081a 0x20cc02380050106 0x212c56b80770036 0x14600d88490036)) (q (w 0x1401d84331ef5 0xba028c051008e 0x7d410e80ed0c62 0x10344e380a51586) (w 0x1485a8b510816 0xbc0f9801e805f 0x7cc40c401f800a 0x248449189131e36)))) (q (q (q (w 0x20c00f8643118a 0x4002804700a2 0x15dc27285c0805f 0xbc07080518c06) (w 0xd2002c005008e 0x2544808a850c82 0x47c0e38266805f 0x205c0a8805f216a)) (q (w 0x448888f71e36 0x1064005841f0112 0x1a404c4035921a 0xbc01a889702a2) (w 0x4400a88c31072 0x1420f800b0832 0xea002c01b0112 0x22d400d88310c82))) (q (q (w 0x560308089000a 0x22dc4ac863d00d1 0x6c0028831002a 0x190c00f401b8112) (w 0x22a400d80831156 0x6e0028089002a 0x14044812f0029 0x1400d80c312b2)) (q (w 0x3312002c0150112 0x79200ac0050062 0x21341ed9139001e 0x20d4419801b95ae) (w 0x140188365206e 0x14614401f8002 0x10a40ce834e805f 0xbac0c681fa806b))))) (q (q (q (q (w 0x40201dc72d0802 0x275475b81b304ae 0xf5c01d87170322 0x96c6ce8019006a) (w 0x344197838d0c72 0x1d3c4bc4019853e 0x34400c89570c9e 0xa7c1d282a90492)) (q (w 0xe3400f8365207e 0xd600290768033 0x3ebc78682590295 0x88c22f8211023a) (w 0x11e0028fbe8077 0x25ac0008019005d 0x81a00cd035001e 0x14473801f0c82))) (q (q (w 0x1d02030c00520ee 0x19e42dc869d09a6 0x9457c8ff90fc2 0xf543af879f0416) (w 0x10a40c880b707ae 0x142b9817f033a 0x2204068838d06ca 0x44ae88d7065e)) (q (w 0xd9400f824900c2 0x4002807880d3 0x1de03480610032 0x19dc0558f4f1255) (w 0x1eec3d8898b0002 0x1cb439787310e2e 0x1dc03cd08d07b6 0x1a6030838d00d2)))) (q (q (q (w 0x1a46a880791bad 0xb14034c061071a 0x21c4011811080ef 0x19456e859d0aaa) (w 0x12c51c80ab1aba 0x14197819b0276 0x1eec3908717071a 0x204398898b0e5a)) (q (w 0xf6c846872f0f62 0x133c01287d880f3 0x1dc03c80008107 0x1a6030806917e2) (w 0x4dc0bf82951cc5 0x924519814908da 0x1c8481186410c7e 0x250484683db0e5a))) (q (q (w 0x18403488c91272 0x20da030c01f06ca 0x92401d8095017a 0x18600780608077) (w 0x5fc000819d01f5 0xff439687730e42 0x2f6c476896907b6 0xab42db40698492)) (q (w 0x175c39386e70eca 0x6744138ffb01f6 0x43b9817f0416 0x25a41ed894f10fa) (w 0x1a4570824917b6 0x235449f80190076 0x1844768365003e 0x3fec1154077800a)))))) (q (q (q (q (q (w 0x3440bf820b033a 0x1a457080770ee6 0x25a446a83db17b6 0x23b449f803b0492) (w 0xd9400f801900c2 0x1844ad8641000a 0x7e05580008033 0x1cc438b87bb1316)) (q (w 0x20cc426908d0e5a 0xc481b8835108a 0xee0078365000a 0x18a030c2ab1925) (w 0x3441b281fb02ce 0x1a614f896b00c7 0x1de002820720ed 0x1e627380d10231))) (q (q (w 0x3440c7408997e2 0x7406e40a5858a 0x166401540ab80f2 0x8443ec892b2016) (w 0x182015c8210c8e 0x46c0a9812904ee 0x19dc6ae80650796 0x1c8438b838d065e)) (q (w 0x1cbc3d880810e5a 0xac3ff80011332 0x1c5c1c6801f1042 0x1b9439687bb0e42) (w 0x1cc44c5872f0f62 0x29403c801d1332 0x2ac54680ab0c8e 0xec03480770112)))) (q (q (q (w 0x1ca4543401d8032 0x3bc2e1854d0b16 0x402c09d401f89ce 0x1432088e7119e) (w 0x1cbc3d8801f0002 0x25741c683db211a 0x3dec46788e71202 0x14034801d0c82)) (q (w 0x76007803b0032 0x1e43b9401fa06a 0x14018884b0032 0x256c320801f003a) (w 0x194c2eb4019803a 0xaa44ce8591003b 0x1461483db0c72 0x30a466280b1145e))) (q (q (w 0x7e81f8005074a 0x194c5e3864b19e9 0x18e44ae83db0b22 0x1c8468f817e8057) (w 0x330c51c872d027a 0x6f4102403b87b6 0xec1c588010416 0xac4b1825b1b3a)) (q (w 0xe94614896b0552 0x1481f801f0492 0x7e007829f06ca 0x1c8c31c870912b9) (w 0xcbc0f486ed0162 0x2d12015c2a90362 0x1eb45bd85010a4e 0x3314015813d049a))))) (q (q (q (q (w 0x40fc0178019003e 0x10c44a4402b92d6 0x1eb412a8b4502c2 0x7c00c8567192e) (w 0x25ac1b2802b0492 0x15f4466401f801e 0xa7c00f402b81de 0x111c1b9401f8002)) (q (w 0x1865518859005f 0x34041f380a1021d 0x1ec47798f7313ca 0x6bc0d587350de6) (w 0x16dc63f87690ec2 0x29a034c1430b22 0x1de23f80c901d6 0x131c27580690f91))) (q (q (w 0x1445f88cb10ae 0x1e604f821280d3 0x3a1403c809703ad 0x1424352854506b2) (w 0x361442c81330d16 0x1a403f867f04de 0x1fb41c581430272 0xd9429b828300c2)) (q (w 0x1445f88c91186 0x186463883311ae 0x137423d82db0cc5 0x1dc03040698c5e) (w 0x1a41b281ad00e2 0x6400f88cf0c82 0x2a8c0178a2480c3 0x1e61c5836080e3)))) (q (q (q (w 0x21340389027100e 0xf2038c00511de 0x275a01ec85d22ea 0x1fdc39085910e5a) (w 0x1fe4d887f91296 0x2063a187211f2d 0x21b41ed809b0645 0xf40a5875d10d2)) (q (w 0x3da017caa3005e 0x1ec43af8381189e 0x50c37689731312 0x115c3f785910966) (w 0x1447188e111be 0x20201ec32f00fe 0x2f243968557091e 0xe2c63589bf009e))) (q (q (w 0x37c441e87e507b6 0xbc01e8835107e 0x14dc141850d00e2 0x191c002816d035a) (w 0x7c0348061065e 0xf61b280770032 0x2a0a038c04904b9 0x1c843b2872d0f5e)) (q (w 0x463c4ae407f8e4e 0x18401e864111ce 0x49a01ec063000a 0x28c45e3848f0cfa) (w 0xb2c14b8cf5142a 0xf6c2c8807f0796 0x24e44ae892b065e 0xf432088cf11ce))))))) (q (q (q (q (q (q (w 0x6400f8647000a 0x281a01ec00f0002 0x139c255860f00d2 0x18600c801f007a) (w 0x18e4d28bd90651 0x226320813111cd 0x298a04bc57b13f5 0x1ffc2eb838b059e)) (q (w 0x25c32088e72016 0x1401580b71bae 0x3c03084ab0c1e 0x400c801f007a) (w 0xb1403f87088057 0x408c545907906d6 0x645f8832f006a 0x2fc201ec00f0056))) (q (q (w 0x142489b40618056 0x15bc62c81ad0206 0x1942f840979dfa 0x514247807f0dba) (w 0x2f2422985510282 0xe2c0278a39137e 0x245c43180970fea 0x1d9a027c3db065e)) (q (w 0x26fa04bc11d1e1a 0x25c3ff838b0106 0xb14027863f013a 0x408c83b907906d6) (w 0x640028061065e 0x7c038802b0c8e 0x3c1b2803d0492 0xac7bd403d8002)))) (q (q (q (w 0xac83b403d807a 0x1c84114404f800a 0xff432d872d0e2e 0x182c29383810d42) (w 0x9b432c874b09da 0x1a042b381ad1ab2 0x13c5f882c507b6 0xf4015801f0032)) (q (w 0x3c000802b1ef6 0x7e05a883e8033 0x52411a81610295 0x1534120801f01a2) (w 0xd9402f802d088a 0x7e0028019011a 0x64015c08d149d 0x369c072403d800a))) (q (q (w 0x1861289183009f 0x3f847f8863b12f9 0x7241eb87008107 0x1cd438f89cb18da) (w 0x1da443a87db1002 0x16e432785d50cf6 0x2c6404191691336 0xd9401284d100c2)) (q (w 0x1867f0832f0bbe 0x25e1c689bf1809 0x20c32789031239 0xe3404b84d10442) (w 0x3f84804806122d2 0x7c829803d14aa 0x6402f8019000a 0x494002802a803f))))) (q (q (q (q (w 0x13a015c01900be 0xf602f8251042e 0x40248b48f1b1809 0xac829803d00da) (w 0x7c00c805f024a 0xf2c4f383fa803f 0x44bc7b7829505d6 0x7e007801e8057)) (q (w 0x287c01ec04b1099 0x20cc1b2884b15fa 0x1400c808d106a 0x212c57e801a809f) (w 0x20200dc83506ca 0x1cb428b855b0926 0xf6c025811b03ca 0x1f944268ad7211a))) (q (q (w 0xcbc4258647138e 0x72411b8ef480bf 0x18626d87030e0e 0x1c5c39089d50046) (w 0x10a439681a50346 0x20241ec87b300ce 0x20ac42585df00be 0x20d400d800f065e)) (q (w 0xd944258afd1066 0x7c0028019011a 0x1adc08e8a268037 0x1b62c888c680bf) (w 0x17e464805f0876 0x17c05b8a0d1021 0x22fc82c88d70cee 0x141b288c911aa)))) (q (q (q (w 0x6c002824680bf 0x369c0a68a248103 0x20e8c186b704a2 0xbdc17c871f0175) (w 0x22047be85a30ed2 0x25e7fc87e112a6 0x8d422282410ae5 0x25c33d899a813b)) (q (w 0x177c7fc809d1c6e 0x1d947be4097871a 0x25c846803b0e66 0x25e041838d065e) (w 0x124c032811115b9 0x156c0a287210f76 0x28e4396811b03ca 0x19dc1ed813b0096))) (q (q (w 0x21ac49a8941211a 0x9404180970ff2 0x182041c38d065e 0x19411380230212) (w 0x1c5c3908d5d1d6e 0x8e4cc84290e5a 0x177c1c68083016e 0x17c19780050032)) (q (w 0x3ea030c0810036 0x1cb409e87210e8a 0x25a41b28cc31472 0x338c4d5878680cb) (w 0x1945709183023a 0x16dc0138db680cb 0x1c5c39087650452 0x330c490872d0e66)))))) (q (q (q (q (q (w 0x269c047403b8076 0x1bea041ca230b6e 0x1c5403781a10316 0x134c26784d51242) (w 0x8443ef8083098e 0x25a47fd803b15c2 0x24fc032882707b2 0x17c0408061129e)) (q (w 0x191c00280190bbe 0xee007801b003e 0x17e01d80dd003d 0x17c40880df11ad) (w 0x17e00288d5117e 0x2dc123838d0045 0x37419780190bbe 0x7c00d803b00be))) (q (q (w 0x1ec403e4023800a 0x1cb439787211432 0x37441383d907fa 0xec02f802311da) (w 0xca030c005003e 0x1845708931113a 0x8c476882712d2 0x1402f832f01ba)) (q (w 0x6e01d801b003e 0x1cd410c82eb07f5 0x6e007801a803f 0x19dc1ed85fb1add) (w 0x18a4488862b1f3e 0x2bfc46d88c3121a 0x6c20f841b012a 0x234200dc0050032)))) (q (q (q (w 0xce00d80238c7a 0x1400d863d11d1 0x131c0638f028077 0x11143b285b9155e) (w 0x3e143998a1f005a 0x96c00282f50802 0x4f44fe405f9276 0x9441180671f0a)) (q (w 0x640468df500be 0xcc31e838d000a 0x6c638801b0076 0x6c0928f848067) (w 0xce00780330032 0x1d7c38f87bb0151 0x3e041ef83e10ed2 0x23bc46f867717fa))) (q (q (w 0xcbc471885b0bbe 0x6c4708a91143e 0x1400c88ed117e 0xec0928a908077) (w 0xee00d80050032 0x235c33b806d1301 0x416446488c5143e 0x20ea02fc00511aa)) (q (w 0x1400c808d009e 0xf2c16989d4809f 0x1cb41ed87170e42 0xd9400281051246) (w 0x15cc43f40618c86 0x131c3dd8ac10ce6 0x19657b860d0e5a 0x1943f084eb175d))))) (q (q (q (q (w 0x1724025894101fa 0xb422280ad0a9a 0x1841c6832f06ca 0x190c027832f0032) (w 0xb2c8c0404f8036 0x153449880591f02 0xf6c3218921005a 0xcbc027893f12d2)) (q (w 0xcc00c836500be 0xce00d86430076 0x190c00c81251189 0x182027c0330036) (w 0x64027832f024a 0xee019803b0036 0xcc01d81251241 0x3c00d80190c86))) (q (q (w 0x641b2801b04ea 0x26c010401b8002 0x15bc0168fe08067 0x1e43fc801b0032) (w 0xcbc00288e1010e 0x106c0fc403b9192 0x254314404f9452 0x6a02fc41f0836)) (q (w 0x72030c019009e 0xee41a480550362 0x3f846028a55149e 0x7682980052012) (w 0x264121805d03b1 0x323c7e982831766 0x67414a824f0a6e 0xf6c03f8b090796)))) (q (q (q (w 0x3f846028a550772 0x414c197801d2012 0x17c00c801b000a 0x15600780610c6e) (w 0x31fc0f680a10e79 0x82c11e883303aa 0x1fb41ff80b707ce 0xe2c1c487350de6)) (q (w 0x64c17d87690706 0x1f242c8805709ae 0x234446488d7118e 0x1442b88cb117e) (w 0x15e00d801906ca 0x176002888b107d 0x15bc04d84c70071 0x84515803b0a9a))) (q (q (w 0x6c00c8365005a 0x15c23d803980ba 0x8201dc0550256 0x6400d803b01a2) (w 0x306c105874c8077 0x14095803b139a 0x1c5c1b4403b80aa 0xac1fe82530e5a)) (q (w 0x88405f813f0716 0x1b1c4a3808e8057 0x26fc67a87690ca6 0xf6c01584d10b6e) (w 0x40247f08c050772 0x414c00e832f048e 0xec007801d800a 0x24b47c988468057))))))))) (q (q (q (q (q (q (q (w 0x8c31e88e912c6 0x334812403b800a 0xec31e825b0042 0xee007801b0032) (w 0xae01580559f0a 0x64015804d0035 0x2fec29a81da80bb 0x3d840cc85370506)) (q (w 0x15bc460405f835a 0x45ac5ae82eb0a9a 0xf4c301805f0862 0x142c888fd016e) (w 0x20cc5f0819d00bf 0xac00d801906ca 0x1744628005117e 0x231c46b88c90b22))) (q (q (w 0x79c311824e80c3 0x23f405b805f144e 0x22fc46b88c90b22 0xd944638061000a) (w 0x17e00c801b0056 0x237c46e845702ed 0x1441a88e111de 0x180c1078b5c80c3)) (q (w 0x14fc11f818080cb 0x1e440380650a9a 0xac7b0884d204e 0x18402f832f0032) (w 0x192033c01b00ba 0x20f44d887f70ade 0x1b62c8845080cb 0x1fe439688e513dd)))) (q (q (q (w 0x20fc38489b10e42 0x184033806500da 0x6c00c802b0c06 0x18602f832f00ba) (w 0x9942a281e10ae5 0x1f82032c22d219a 0x8fc1c582eb0b46 0x15bc29b880722d6)) (q (w 0x25047b080650a9a 0xac02e8061048e 0x19600280190036 0x16e4849801f0ed1) (w 0x994263854d0ade 0x1b4558802502de 0x992033c3db08a2 0x77a037c2210ade))) (q (q (w 0x14dc0dc8cdd0946 0x8b4897805b02de 0x20740ce8295004e 0x2c241e5822904a6) (w 0x1c5c3908369109e 0xff43ac87b90e5a 0x1bc3fc838b003e 0xcbc3018f610332)) (q (w 0x194033892507b6 0x1402f8061048e 0x17400d802b0032 0x43342a2401f801e) (w 0x7a02dc56f02ae 0x114202fc05d0d1e 0x3e6c3218915214e 0x1402e805f1522))))) (q (q (q (q (w 0x7c015801b0032 0x4ac027401f801e 0xae00d801900ae 0x34404f84b70071) (w 0x1114010804f1622 0xec015801b0032 0xae00c801b009a 0x7601580550039)) (q (w 0x1a4472f856f077d 0x438c18a8dd916ba 0xac00e8603159e 0x6400d8365000a) (w 0x3c00f82450496 0x6400d8a81003b 0x7c0028a54803f 0xe600f90528057))) (q (q (w 0x2c008801711e5 0x2d82005c01f003a 0x26b466584ff0ace 0x19345a94011919a) (w 0x20642eb87210b32 0xcbc31d8f9500f6 0x159c1ab401787b6 0x1e94390872d0f5e)) (q (w 0x4400b88230b32 0xe41979009180a 0x6c00e802b0016 0x3d84028400b803e) (w 0x6c00e80190016 0x2b5a005c001001e 0x129a008c0050062 0x9c11c401781a2)))) (q (q (q (w 0x2c079401989f2 0x5a406881fa8037 0x331400fc01b003b 0x53a015c0050062) (w 0xe041a1833302b2 0x20d441f81870073 0x20c4423884b1072 0xac00280310016)) (q (w 0x13e005812e8077 0x13c028c1690109 0xae015803b01a2 0xdec07683391251) (w 0xbac1c0813d159a 0x26c6648cc302d6 0xf6c2c88323037e 0x30a482082a91b3a))) (q (q (w 0x3d40028cc5207e 0x6c01581d1038a 0xee000801f074a 0xe8c09a4055809e) (w 0x6ec7b780eb056a 0x15e0858a95038a 0x41c6b08163007d 0x2a5407a82151a9e)) (q (w 0x3d402b80c90216 0x3c015803b00aa 0x1eb45508b448057 0x540e88d9d0ace) (w 0x7c015801b04e2 0x6e5b190da802b 0x544188a810061 0x5c00580050056)))))) (q (q (q (q (q (w 0xaa00bc0150056 0x5c0858a95024a 0x3440284015802a 0x1fac0b88cc2802f) (w 0x164401781bf0456 0x22b47d2828302d6 0xc445e83db035a 0x228c45480151062)) (q (w 0x2c4578005114a 0x7e03b801500d2 0x7c04d83231159 0x228c41888bd07b6) (w 0x2c4578005114a 0x12f44fd401f8002 0x20c401880691152 0x2c00f8015000a))) (q (q (w 0x2864051817e803f 0x226c4fb87af19e2 0x228c1ed80411176 0x16440058005114a) (w 0x3f4c10082248057 0x34400a85910056 0x229445183db0082 0x4da015c00b000a)) (q (w 0x39c30280630c4e 0x1c401588af09ce 0x34400088bd115a 0x13c00a800b003e) (w 0xc442580af003f 0x271c6e2402b800a 0x162c1f981e50686 0x213400883db02f6)))) (q (q (q (w 0x20e4015883f09ce 0xc442588351066 0xa0a015c015000a 0xe8c0d685370f46) (w 0x714034802f83ea 0xee00f80151186 0x6b429b8aa10505 0xec0648859007f)) (q (w 0xac03480f51186 0xba01dc01f002a 0x21a2017c0691dc6 0x8cc1178a250036) (w 0x3d401f817d10ba 0x23da00dc0c90136 0x236c48888390ea2 0x54002801a80a3))) (q (q (w 0x14028801b803e 0x714017809b00d2 0xec00a801f0056 0x15447d801a80ab) (w 0x71401780690076 0x6e00a801f0056 0x6c273860f140d 0x54255802b00d2)) (q (w 0x6e000801f003a 0x15342c58b0f2271 0x21341ed804b03ca 0x212c41980110072) (w 0xc40858a950006 0x7c00d8015000a 0x5e00d801f002e 0x7144f6804921c5))))) (q (q (q (q (w 0x6c00a801701fe 0x560078001003e 0x4840a34017853e 0x6e0b489d30f02) (w 0x306c4368f171039 0xc47a58014803b 0x2c049401f800a 0x11c00a402b802a)) (q (w 0x3642a689fa805f 0x24e4273800112ba 0x1904467895b0086 0xbc0158017002a) (w 0x3c00f802b1f86 0x21346f8877c803f 0x20d441f8a1f1092 0xc400f884b1066))) (q (q (w 0x20e4207402f800a 0x5400f863d108e 0x3c01780050062 0xe6027801e805f) (w 0x7da011c0230029 0x2e7c61f803b8246 0xe4017801f02d2 0x540058906803f)) (q (w 0x1040168092805f 0xae2016c00b002a 0x111404d8b11098e 0x23bc46f8a290042) (w 0x22fc46d883511c2 0xe600b801f000a 0x2da023c05111f5 0x4f44f883d303ba)))) (q (q (q (w 0x34c0068073187e 0x2c444da853d0946 0x26c0238a2908f6 0x141798021088a) (w 0x7c01680f5002a 0x860118039002e 0x24b41ed80330645 0x7c010893b12c6)) (q (w 0x860118039002e 0x21341798a1f00b1 0x84423883f107a 0x5c00a80390046) (w 0x2a0400f40218002 0x860078021002e 0x52011cdd70029 0x1401180891aa2))) (q (q (w 0x8400f804d002a 0x86c8724021801e 0x84017801501ea 0x96a011c017003e) (w 0x8400a80230c7a 0x22f403688ac8047 0x14452801f0056 0x2c457800b1146)) (q (w 0x7bc6ea402d8046 0x18bc26e90ab0cc6 0x51c060803f08f6 0x1340b48e810036) (w 0x8407a8015000a 0xb40118015803e 0x5c00a802a8037 0x3c00f801b1502))))))) (q (q (q (q (q (q (w 0x540058958802b 0x140019076802f 0x402200dc017002a 0x25ac8298a4f0226) (w 0x5c00d8c05002a 0x547c2801b802a 0x23a407488a4803f 0x36a010c00b000a)) (q (w 0x42c651825b0c76 0x140ca81691d02 0x8400f8017002a 0x5d41c081928047) (w 0x18ec02b81c30772 0x7c00a827112d6 0x8601180170042 0x5a4651810b0bd1))) (q (q (w 0x96c011c01504e2 0x3f8400f80170042 0x7e00a8f85002a 0x8ca010c01512d5) (w 0x21437580cb018a 0x5940bc402b82d2 0x17a401b8ca2805b 0x540b481ff0052)) (q (w 0xbe72480228053 0x3b147ca815f01c5 0x9c408a802f10ca 0x5400290530c76) (w 0x5c001810b0036 0x96c015402f8042 0x8400d8017005e 0x33b200bc0151f0a)))) (q (q (q (w 0x8c200dc0150016 0x5c45480050062 0x7c00b8db50016 0x392478b83c8802f) (w 0x540028a90803f 0x39540398f868043 0xae1d786b719be 0x392420a82230039)) (q (w 0xac34a84fd0382 0x2b9c0ad401d96e6 0xebc0aa8cdf030a 0x306c7248e5d036e) (w 0x1d4002801d0e9a 0x3c00b401d8016 0xbe10f8268802f 0x97c004815b0d9d))) (q (q (w 0x1c19e80171bba 0x20c402281590c66 0x20c4021802f0016 0x5c4e3883f0016) (w 0x1e00280311096 0x244090811703ad 0x24a415b81f10412 0x3e47b781730742)) (q (w 0x212c10f802708aa 0x1401888310526 0x20ec32180170016 0x1c4e3883f002a) (w 0x1e00b80050062 0xc4004c0151515 0x1e6401e402f800a 0x212c00c8001107e))))) (q (q (q (q (w 0xc441a83431066 0x20ec3218017000a 0x1c0028031002a 0x540ae80b8800f) (w 0x1c019c00b1062 0x1e01780050062 0x20d44198cc31099 0x8dc3004037800a)) (q (w 0x156c37d87430eee 0x165434c811b0b2e 0x20f41ed889b0096 0x212c323884d0022) (w 0x177c41a88411066 0xe600b80050062 0x1cc43d8898b1092 0xd0c3f280370e5e))) (q (q (w 0xc40178835000e 0xc441d8643000a 0xcca003c015000a 0x167c717838102ba) (w 0x20d4000884d0022 0x20c40038809005e 0x4600580050062 0x4441f85bb0065)) (q (w 0x14018802f002e 0x262c01c80008023 0x1ecc39787310f62 0xbc00883430fca) (w 0x1c40488351066 0x20ec32180050062 0x3c00a80050062 0x5400580b2800f)))) (q (q (q (w 0xbe003879d0023 0x622018c0150069 0x33241e78917072e 0x1fc5f083931986) (w 0xdac19181b1037e 0x416283db20f2 0xc45f882d92046 0xbe0178007002a)) (q (w 0x6c40e6813d1491 0x113483c84ed0a92 0xb1465e83db04da 0x159c5f8801104e2) (w 0xbc0038017002a 0x2400a8f7b0062 0x71410e8e928013 0xbe87d80ff0216))) (q (q (w 0x5c301800b1146 0x1400188a48063 0xbc0e540038016 0x180c00580310006) (w 0x14029802f802e 0xc60048007002a 0x1c0048643005d 0x3c00a80311076)) (q (w 0x261f88262800f 0x5400281a920ed 0x164c0d3822a8063 0x1fac407855907b2) (w 0x228c45788bb115a 0x7ac00482130216 0x2f405f8211004e 0xc00380170016)))))) (q (q (q (q (q (w 0x16444fc8f4e8013 0x133c45e8ea107b6 0x22bc45587c7115a 0x9e00a800b1146) (w 0x2eec30d861d0ccd 0x8340e786070756 0x9ac3758e710026 0x45409a83c902be)) (q (w 0x329400b8015043a 0x24013810b000e 0x6c004c0310006 0x30541658a14804f) (w 0x244c7ca90a71d8a 0x190c4628b0d1246 0x2400a80050042 0xc40138ca5003e))) (q (q (w 0x2400a8ef7000e 0xf6c1788a14803f 0x2c3449189130fa2 0x145488643118a) (w 0x3bdc00f8009002a 0x62004c0150012 0x248200fc0170042 0x7c32188c501e2)) (q (w 0x6427c85c50a9a 0x6600b8009002a 0x54002800320ed 0x2406e80168007) (w 0x140c62c8b18803f 0x3a842cc8c2f1c5e 0x104456880f117a 0xc00580051146)))) (q (q (q (w 0x38bc193834c8043 0xb1433b8599215a 0x545f890790116 0x16641c08e2e804f) (w 0x45446b81350cee 0x329400188c71022 0x73a018c10b000e 0x4c1938721074e)) (q (w 0xff413586eb0e5a 0x4d41e4838102be 0x1410e8115016e 0x9c018810b194a) (w 0x1c01081e30006 0x1e1a010c017003e 0x42c071811502be 0x24c41ec81a704e2))) (q (q (w 0x209c46a88bb0ee6 0x2c001801f0042 0x2062001c007002a 0xbc44918a1701ba) (w 0x190c49089130fa2 0x2400c80031522 0x3c00b8015000a 0x4c34f810c8007)) (q (w 0x6d401f905d1132 0x8c0d68d310306 0xb400a81c502d2 0x147400e802f0022) (w 0x260038003002e 0x16c00b40138036 0x37647c58b3a8033 0x1ac4f68acf1eee))))) (q (q (q (q (w 0x32a413081fd1cda 0x51c65181b70c06 0x5c01281691b5e 0x147401580151c92) (w 0x1c0098003002e 0x3294014401b8012 0x1c00480130036 0x1d401780108013)) (q (w 0xec69840118016 0xb400a81690046 0x4600380030022 0xc008800f005d) (w 0x4600a8f7b001f 0x434c14381971179 0x2fec1c086750032 0x10440783d91f3a))) (q (q (w 0x2c00288a51146 0x35a002c0170c06 0x540e981fb001a 0xc544f6400d82d2) (w 0x5a4736819f082e 0x4400280170c06 0x3400380030012 0xc0038005194a)) (q (w 0x16008800f0012 0x15c42728dc50a55 0x443018005003a 0x1c00b80030012) (w 0x18fc48040018002 0x22a420c841f025a 0x400a88f30016 0x400a88f30c86)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h80 h95 h107 h111 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3936,(R u1 Z12 1),(R u1 Z12 1)⟩,Z779,(R (R Z1631 u31 31) u64 64),Z2670⟩,⟨⟨Z249,(R Z4015 u126 126),Z249,Z249⟩,(R u82 Z998 82),(R Z1900 u109 109),Z2977⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,Z1211,Z2063,Z3498⟩,⟨Z595,Z1394,Z2285,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,Z795,(R u34 Z1719 34),(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨Z305,(R Z4033 u126 126),Z305,Z305⟩,(R u117 Z1065 117),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1230,(R u34 Z2137 34),Z3589⟩,⟨Z622,Z1423,Z2351,Z3859⟩⟩,⟨⟨⟨Z161,Z3973,Z161,Z161⟩,(R u82 Z902 82),(R u107 Z1780 107),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z335,(R Z4051 u93 93),Z335,Z335⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),Z3328⟩,⟨⟨Z515,(R Z4140 u126 126),Z515,Z515⟩,Z1288,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3639⟩,⟨Z671,Z1442,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3897⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3992,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,(R u98 Z1828 98),(R Z2908 u119 119)⟩,⟨⟨Z356,Z4070,Z356,Z356⟩,(R (R Z1177 u95 95) u119 119),Z2042,Z3439⟩,⟨⟨(R u107 Z551 107),Z4163,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u82 Z1332 82),(R u107 Z2252 107),Z3759⟩,⟨(R Z723 u80 80),Z1509,(R u55 Z2595 55),(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z783,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2682⟩,⟨⟨Z276,Z4019,Z276,Z276⟩,(R u82 Z1008 82),(R u34 Z1911 34),Z2991⟩,⟨⟨(R u1 Z417 1),(R Z4098 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,(R u107 Z2094 107),Z3525⟩,⟨Z605,Z1399,(R (R Z2302 u47 47) u61 61),Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3960 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z310,Z4037,Z310,Z310⟩,(R u18 Z1082 18),Z1955,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z471,(R Z4126 u109 109),Z471,Z471⟩,Z1236,(R u98 Z2152 98),Z3596⟩,⟨Z630,Z1427,(R (R Z2378 u109 109) u126 126),Z3864⟩⟩,⟨⟨⟨Z175,(R Z3978 u121 121),Z175,Z175⟩,(R u82 Z909 82),Z1791,(R u55 Z2860 55)⟩,⟨⟨Z342,(R Z4056 u93 93),Z342,Z342⟩,Z1129,Z2013,Z3341⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,(R u18 Z1299 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3680⟩,⟨Z702,Z1446,Z2488,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3998 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z963,(R u98 Z1838 98),Z2922⟩,⟨⟨Z382,Z4075,Z382,Z382⟩,(R (R Z1181 u95 95) u119 119),Z2046,Z3458⟩,⟨⟨(R u107 Z557 107),(R Z4167 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1363 u31 31) u59 59),(R u107 Z2256 107),Z3764⟩,⟨(R (R Z747 u31 31) u47 47),Z1516,(R Z2618 u59 59),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3945 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,Z787,Z1659,Z2696⟩,⟨⟨Z287,(R Z4024 u109 109),Z287,Z287⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u1 Z424 1),(R Z4102 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,(R u34 Z2122 34),Z3560⟩,⟨(R Z612 u80 80),Z1404,Z2332,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R u117 Z2783 117)⟩,⟨⟨Z323,Z4042,Z323,Z323⟩,(R u18 Z1094 18),(R u55 Z1974 55),Z3317⟩,⟨⟨Z488,(R Z4131 u109 109),Z488,Z488⟩,Z1251,(R u98 Z2160 98),Z3616⟩,⟨Z634,Z1432,Z2453,Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3982,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1803 34),(R u55 Z2866 55)⟩,⟨⟨Z346,(R Z4061 u93 93),Z346,Z346⟩,(R u55 Z1139 55),Z2021,Z3412⟩,⟨⟨(R u107 Z542 107),Z4150,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1316 82),Z2236,Z3733⟩,⟨Z714,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,Z1850,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z391,Z4079,Z391,Z391⟩,Z1190,Z2053,Z3465⟩,⟨Z575,Z1370,Z2261,Z3774⟩,⟨Z761,(R (R Z1549 u93 93) u126 126),Z2636,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z791,(R u98 (R u65 Z1689 65) 98),(R u117 Z2732 117)⟩,⟨⟨(R Z298 u66 66),Z4028,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1046 u53 53),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1226,(R u34 Z2131 34),Z3574⟩,⟨(R Z616 u80 80),Z1412,Z2339,Z3848⟩⟩,⟨⟨⟨Z139,Z3968,Z139,Z139⟩,(R u18 Z891 18),Z1746,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z331,(R Z4047 u121 121),Z331,Z331⟩,(R u82 Z1108 82),Z1991,Z3321⟩,⟨⟨(R Z509 u66 66),Z4135,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1264,(R u107 Z2198 107),Z3632⟩,⟨(R (R Z667 u93 93) u109 109),Z1438,(R (R Z2460 u47 47) u64 64),Z3879⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3986 u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,Z940,(R u34 Z1813 34),Z2901⟩,⟨⟨Z350,Z4065,Z350,Z350⟩,Z1156,Z2034,Z3424⟩,⟨⟨Z546,(R Z4155 u121 121),Z546,Z546⟩,(R u82 Z1325 82),Z2242,Z3741⟩,⟨(R Z719 u80 80),Z1503,(R u98 (R u82 Z2583 82) 98),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4011 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),(R Z1875 u53 53),Z2968⟩,⟨⟨(R Z401 u80 80),Z4085,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1199,Z2057,Z3491⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),Z2267,Z3799⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1617,(R (R Z2646 u119 119) u123 123),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3937 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z780,Z1643,Z2678⟩,⟨⟨Z261,(R Z4016 u126 126),Z261,Z261⟩,(R u82 Z999 82),Z1905,Z2978⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1212,Z2064,Z3505⟩,⟨Z599,Z1395,(R (R Z2297 u47 47) u61 61),Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,Z796,(R u34 (R Z1729 u2 2) 34),(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨Z307,(R Z4034 u93 93),Z307,Z307⟩,(R Z1070 u93 93),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4113 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,(R u98 Z2145 98),Z3591⟩,⟨Z624,Z1424,Z2368,Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3974,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z903 82),(R u107 Z1781 107),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z336,(R Z4052 u93 93),Z336,Z336⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),Z3333⟩,⟨⟨Z518,Z4141,Z518,Z518⟩,(R u18 Z1290 18),(R (R u107 Z2218 107) u111 111),Z3641⟩,⟨Z692,Z1443,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3899⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3993,(R u1 Z207 1),(R u1 Z207 1)⟩,Z960,(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z377,Z4071,Z377,Z377⟩,(R Z1178 u119 119),Z2043,Z3451⟩,⟨⟨(R u107 Z554 107),(R Z4164 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1337,(R u107 Z2253 107),Z3760⟩,⟨Z724,Z1510,Z2598,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,Z784,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2690⟩,⟨⟨Z277,Z4020,Z277,Z277⟩,(R u82 Z1009 82),(R u34 Z1912 34),Z3007⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,(R (R Z2115 u109 109) u121 121),Z3546⟩,⟨Z606,Z1400,Z2329,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2753⟩,⟨⟨Z315,Z4038,Z315,Z315⟩,(R u18 Z1083 18),Z1958,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4127 u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1239,(R u98 Z2154 98),Z3613⟩,⟨Z631,Z1428,(R (R Z2379 u109 109) u126 126),Z3866⟩⟩,⟨⟨⟨Z176,Z3979,Z176,Z176⟩,(R u82 Z910 82),(R u107 Z1792 107),(R u55 Z2862 55)⟩,⟨⟨Z343,(R Z4057 u93 93),Z343,Z343⟩,(R u55 Z1133 55),Z2016,Z3352⟩,⟨⟨(R Z536 u43 43),(R Z4147 u121 121),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u18 Z1302 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3686⟩,⟨Z703,(R (R Z1469 u31 31) u61 61),(R Z2511 u53 53),Z3903⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,Z964,(R u98 Z1839 98),Z2932⟩,⟨⟨Z385,(R Z4076 u121 121),Z385,Z385⟩,Z1182,Z2047,Z3460⟩,⟨(R u107 Z558 107),(R (R Z1364 u31 31) u59 59),(R u107 Z2257 107),Z3765⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,Z2623,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,(R u34 (R u1 Z1666 1) 34),Z2697⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,Z1021,(R u34 Z1922 34),Z3071⟩,⟨⟨(R u65 Z434 65),(R Z4104 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u34 Z2125 34),Z3561⟩,⟨(R Z613 u80 80),Z1406,Z2333,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3965 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R u117 Z2789 117)⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,(R u18 Z1095 18),(R Z1980 u47 47),Z3318⟩,⟨⟨Z491,(R (R Z4132 u109 109) u126 126),Z491,Z491⟩,Z1256,(R u98 Z2161 98),Z3618⟩,⟨Z638,Z1433,(R (R Z2456 u47 47) u64 64),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3983,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u34 Z1810 34),(R u55 Z2869 55)⟩,⟨⟨Z347,(R (R Z4062 u93 93) u121 121),Z347,Z347⟩,(R u55 Z1142 55),Z2026,Z3415⟩,⟨⟨Z543,(R Z4151 u126 126),Z543,Z543⟩,(R u82 Z1319 82),Z2239,Z3735⟩,⟨Z715,Z1500,(R u34 (R u18 Z2560 18) 34),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),Z1852,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z395,Z4080,Z395,Z395⟩,Z1191,Z2054,Z3467⟩,⟨Z587,Z1375,Z2262,Z3784⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1550 u93 93) u126 126),(R (R Z2641 u119 119) u123 123),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3951 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,Z792,(R u98 (R u65 Z1692 65) 98),(R u117 Z2733 117)⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,Z1052,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4108,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u34 Z2132 34),Z3575⟩,⟨(R Z617 u80 80),Z1413,Z2341,Z3849⟩⟩,⟨⟨⟨Z146,Z3969,Z146,Z146⟩,(R u18 Z894 18),(R u107 Z1777 107),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,(R u82 Z1113 82),Z1997,Z3323⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1282 u93 93),(R u107 Z2200 107),Z3633⟩,⟨(R (R Z668 u93 93) u109 109),Z1439,Z2472,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3987,(R u1 Z200 1),(R u1 Z200 1)⟩,Z948,(R u34 Z1815 34),Z2904⟩,⟨⟨Z351,Z4066,Z351,Z351⟩,Z1158,Z2039,Z3432⟩,⟨⟨(R u107 Z547 107),Z4156,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1328 82),Z2243,Z3745⟩,⟨(R Z720 u80 80),Z1504,(R u98 (R u82 Z2586 82) 98),Z3914⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4012 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R u117 Z1881 117),Z2969⟩,⟨⟨(R Z403 u80 80),Z4086,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1202,Z2058,Z3493⟩,⟨Z591,(R (R Z1390 u95 95) u123 123),Z2268,Z3800⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2647,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,Z781,(R (R Z1653 u80 80) u95 95),Z2679⟩,⟨⟨Z262,Z4017,Z262,Z262⟩,(R u82 Z1000 82),(R u34 Z1906 34),Z2989⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,Z2070,Z3521⟩,⟨Z600,Z1397,(R (R Z2299 u47 47) u61 61),Z3818⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,Z797,(R u98 Z1730 98),(R u117 Z2745 117)⟩,⟨⟨Z308,Z4035,Z308,Z308⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4124 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1234,(R u98 Z2148 98),Z3593⟩,⟨Z626,Z1425,Z2370,Z3861⟩⟩,⟨⟨⟨Z172,Z3975,Z172,Z172⟩,(R u82 Z906 82),(R u107 Z1789 107),(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨Z340,(R Z4053 u93 93),Z340,Z340⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z3337⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,(R u18 Z1293 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3661⟩,⟨Z694,Z1444,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3994,(R u1 Z211 1),(R u1 Z211 1)⟩,Z961,(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z378,Z4072,Z378,Z378⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3452⟩,⟨⟨Z555,(R Z4165 u121 121),Z555,Z555⟩,Z1341,(R u107 Z2254 107),Z3762⟩,⟨Z726,Z1513,(R u55 Z2601 55),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3943,(R u65 Z28 65),(R u65 Z28 65)⟩,Z785,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2691⟩,⟨⟨Z281,Z4021,Z281,Z281⟩,(R u82 Z1010 82),(R u34 Z1916 34),(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1217,Z2117,Z3553⟩,⟨Z607,Z1401,Z2330,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R Z2776 u53 53)⟩,⟨⟨Z318,(R Z4040 u109 109),Z318,Z318⟩,(R u18 Z1088 18),(R u55 Z1961 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4129 u109 109),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1242,(R u98 Z2157 98),Z3614⟩,⟨Z632,Z1429,(R (R Z2380 u109 109) u126 126),Z3868⟩⟩,⟨⟨⟨Z184,(R Z3980 u126 126),Z184,Z184⟩,(R u82 Z912 82),Z1795,(R u55 Z2863 55)⟩,⟨⟨Z344,(R Z4058 u93 93),Z344,Z344⟩,Z1135,Z2019,Z3385⟩,⟨⟨Z539,(R Z4148 u121 121),Z539,Z539⟩,(R u18 Z1303 18),Z2223,Z3691⟩,⟨Z704,(R (R Z1470 u31 31) u61 61),(R Z2538 u121 121),Z3904⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,Z966,(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z386,Z4077,Z386,Z386⟩,Z1184,Z2051,Z3462⟩,⟨Z559,(R (R Z1366 u31 31) u59 59),(R u107 Z2258 107),Z3767⟩,⟨(R (R Z749 u31 31) u47 47),Z1540,Z2624,(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z789,(R u34 (R u1 Z1668 1) 34),Z2699⟩,⟨⟨Z293,Z4026,Z293,Z293⟩,Z1023,(R u34 Z1924 34),Z3087⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R u34 Z2126 34),Z3564⟩,⟨(R Z614 u80 80),Z1407,Z2335,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2795⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,(R u82 Z1103 82),Z1985,Z3319⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,Z1259,(R u98 Z2163 98),Z3619⟩,⟨Z645,Z1436,(R (R Z2458 u47 47) u64 64),Z3876⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,Z922,(R u34 Z1811 34),Z2897⟩,⟨⟨Z348,(R Z4063 u93 93),Z348,Z348⟩,(R u55 Z1145 55),Z2029,Z3417⟩,⟨⟨Z544,(R Z4152 u126 126),Z544,Z544⟩,(R u82 Z1322 82),Z2240,Z3737⟩,⟨Z716,Z1501,(R u34 (R u18 Z2561 18) 34),Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),Z1854,Z2965⟩,⟨⟨Z398,(R Z4083 u109 109),Z398,Z398⟩,Z1192,Z2055,Z3488⟩,⟨Z588,Z1381,Z2265,Z3793⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1551 u93 93) u126 126),(R (R Z2642 u119 119) u123 123),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,Z793,(R u98 (R u65 Z1694 65) 98),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨Z302,(R Z4031 u121 121),Z302,Z302⟩,(R u117 Z1053 117),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1228,(R u34 Z2134 34),Z3578⟩,⟨Z618,Z1414,Z2343,Z3854⟩⟩,⟨⟨⟨Z158,(R Z3971 u109 109),Z158,Z158⟩,(R u18 (R Z900 u2 2) 18),Z1778,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z333,(R Z4049 u126 126),Z333,Z333⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨⟨Z512,(R Z4138 u121 121),Z512,Z512⟩,(R (R Z1286 u93 93) u121 121),(R u107 Z2205 107),Z3635⟩,⟨(R (R Z669 u93 93) u109 109),Z1440,(R (R Z2482 u111 111) u128 128),Z3895⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3988,(R u1 Z201 1),(R u1 Z201 1)⟩,Z950,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z352,Z4067,Z352,Z352⟩,Z1161,Z2040,Z3434⟩,⟨⟨(R u107 Z548 107),(R Z4157 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1329 82),(R Z2247 u43 43),Z3756⟩,⟨(R Z721 u80 80),Z1506,(R u98 (R u82 Z2587 82) 98),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4013,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),Z1882,Z2971⟩,⟨⟨(R Z404 u80 80),Z4090,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1205,Z2059,Z3495⟩,⟨Z593,(R (R Z1392 u95 95) u123 123),Z2269,Z3810⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2655,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3939 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R (R Z1654 u95 95) u128 128),Z2680⟩,⟨⟨Z275,(R Z4018 u93 93),Z275,Z275⟩,(R u82 Z1007 82),(R u34 Z1910 34),Z2990⟩,⟨⟨(R u1 Z414 1),(R Z4097 u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,Z2083,Z3524⟩,⟨Z601,Z1398,(R (R Z2300 u47 47) u61 61),Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R u125 (R u117 Z2746 117) 125)⟩,⟨⟨Z309,Z4036,Z309,Z309⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z459,(R Z4125 u109 109),Z459,Z459⟩,Z1235,(R u98 Z2151 98),Z3595⟩,⟨Z628,Z1426,(R (R Z2376 u109 109) u126 126),Z3863⟩⟩,⟨⟨⟨Z174,Z3977,Z174,Z174⟩,(R u82 Z907 82),(R u107 Z1790 107),Z2859⟩,⟨⟨Z341,(R (R Z4055 u93 93) u109 109),Z341,Z341⟩,Z1126,Z2011,Z3339⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,(R u18 Z1297 18),(R (R u107 Z2220 107) u123 123),Z3670⟩,⟨Z695,Z1445,(R (R Z2487 u80 80) u128 128),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3997 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z962,(R u98 Z1837 98),(R Z2911 u128 128)⟩,⟨⟨Z380,Z4073,Z380,Z380⟩,(R (R Z1180 u95 95) u119 119),Z2045,Z3456⟩,⟨⟨(R u107 Z556 107),(R (R Z4166 u121 121) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1344,(R u107 Z2255 107),Z3763⟩,⟨Z735,Z1515,(R u55 Z2607 55),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3944,(R u65 Z29 65),(R u65 Z29 65)⟩,Z786,(R (R Z1658 u80 80) u128 128),Z2695⟩,⟨⟨Z282,Z4022,Z282,Z282⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨(R u1 Z423 1),(R Z4101 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R u34 Z2119 34),Z3559⟩,⟨Z611,Z1403,Z2331,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R u117 Z2782 117)⟩,⟨⟨Z320,Z4041,Z320,Z320⟩,(R u18 Z1089 18),(R u55 Z1968 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4130 u109 109) u121 121),Z486,Z486⟩,Z1248,(R u98 Z2158 98),Z3615⟩,⟨Z633,Z1430,Z2435,Z3873⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,(R u82 Z914 82),Z1799,(R u55 Z2865 55)⟩,⟨⟨Z345,(R Z4059 u93 93),Z345,Z345⟩,(R u55 Z1136 55),Z2020,Z3399⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,Z1311,Z2235,Z3726⟩,⟨Z705,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3905⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4004,(R u65 Z226 65),(R u65 Z226 65)⟩,Z967,(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z389,(R Z4078 u126 126),Z389,Z389⟩,Z1187,Z2052,Z3463⟩,⟨Z565,(R (R Z1367 u31 31) u59 59),(R u107 Z2259 107),Z3773⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1548 u93 93) u126 126),Z2630,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3948,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z790,(R u34 (R u1 Z1669 1) 34),(R u125 (R u117 Z2731 117) 125)⟩,⟨⟨(R Z296 u66 66),Z4027,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1025,(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1225,(R u34 Z2128 34),Z3572⟩,⟨Z615,Z1411,Z2337,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z890 18),(R u98 (R Z1745 u66 66) 98),(R Z2805 u126 126)⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,(R u82 Z1107 82),Z1988,Z3320⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,Z1260,Z2166,Z3620⟩,⟨Z646,Z1437,(R (R Z2459 u47 47) u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3985 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,Z926,(R u34 Z1812 34),Z2898⟩,⟨⟨Z349,(R (R Z4064 u93 93) u126 126),Z349,Z349⟩,(R u55 Z1148 55),Z2031,Z3420⟩,⟨⟨(R u107 Z545 107),Z4154,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u82 Z1323 82),Z2241,Z3739⟩,⟨(R Z718 u80 80),Z1502,(R u98 (R u82 Z2577 82) 98),Z3911⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),Z1867,Z2966⟩,⟨⟨(R Z400 u80 80),(R Z4084 u109 109),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1196,Z2056,Z3489⟩,⟨Z589,(R Z1388 u95 95),Z2266,Z3794⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1606,(R (R Z2645 u119 119) u123 123),(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,Z794,(R u98 (R u65 Z1695 65) 98),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z304,Z4032,Z304,Z304⟩,(R u117 Z1059 117),(R u98 Z1942 98),Z3117⟩,⟨⟨(R u65 Z447 65),(R Z4111 u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1229,(R u34 Z2135 34),Z3579⟩,⟨Z621,Z1421,Z2345,Z3858⟩⟩,⟨⟨⟨Z159,Z3972,Z159,Z159⟩,(R u82 Z901 82),Z1779,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z334,(R Z4050 u93 93),Z334,Z334⟩,(R u82 Z1115 82),(R Z2007 u119 119),Z3327⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R (R Z1287 u93 93) u121 121),(R u107 Z2211 107),Z3637⟩,⟨(R (R Z670 u93 93) u109 109),Z1441,(R (R Z2483 u80 80) u111 111),Z3896⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3991,(R u1 Z205 1),(R u1 Z205 1)⟩,Z951,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4069 u109 109),Z353,Z353⟩,Z1167,Z2041,Z3437⟩,⟨⟨Z550,(R Z4162 u121 121),Z550,Z550⟩,(R u82 Z1331 82),(R u107 Z2250 107),Z3758⟩,⟨Z722,Z1507,Z2594,Z3916⟩⟩,⟨⟨⟨Z244,Z4014,Z244,Z244⟩,(R u82 Z997 82),(R u117 Z1894 117),Z2972⟩,⟨⟨(R Z405 u80 80),Z4091,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1210,Z2060,Z3496⟩,⟨Z594,(R (R Z1393 u95 95) u123 123),Z2275,Z3813⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2656,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
