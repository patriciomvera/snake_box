import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 121510733439179) (lf 105563317338136)) (node (lf 12013707411) (lf 12416639127) (lf 136904835915945) (lf 11677491246)) (node (lf 120409073901723) (lf 1532079) (lf 4501537041969656250418) (lf 126458199326806)) (node (lf 1482921) (lf 14832771277) (lf 576527830432464990) (lf 1482921))) (node (node (lf 11208417415) (lf 132504104607917) (lf 995415378645057692) (lf 105563585773596)) (node (lf 30238650343447) (lf 136902151184567) (lf 130307900334251) (lf 119858981978166)) (node (lf 1302559) (lf 12953526433) (lf 134706483601589) (lf 136354877866086)) (node (lf 3825541159) (lf 16174948553) (lf 3309861) (lf 3825541159))) (node (node (lf 11476885643) (lf 133603213615283) (lf 106993846205060452603936802) (lf 10603749406)) (node (lf 118209782210711) (lf 67623924949019) (lf 132507057627309) (lf 133053390143546)) (node (lf 35736342749201) (lf 118210990497927) (lf 4722911483303528562744) (lf 35736342749201)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3342691) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 16443220149) (lf 128108608643271) (lf 12886237248)) (node (lf 50029859676187) (lf 68723570860061) (lf 4722875450107926216752) (lf 15435874371)) (node (lf 12953329809) (lf 99740291179273090748661770) (lf 8255135803) (lf 12953329809)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 9664225296) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 120960977617050) (lf 119856968712216)) (node (lf 14161207443) (lf 100617327796375) (lf 136904835670185) (lf 11677769774)) (node (lf 8043618172539877081226) (lf 1433759) (lf 133605898215603) (lf 136353804124246)) (node (lf 30239724216359) (lf 15906480269) (lf 8658034801) (lf 30239724216359))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 6376054863) (lf 119857237147676)) (node (lf 47830836371463) (lf 136902151184565) (lf 129758144512170) (lf 131953610063926)) (node (lf 423355959239426062) (lf 581699) (lf 8121147507) (lf 136355146301546)) (node (lf 15637749927) (lf 1080978823225868432) (lf 3162419) (lf 15637749927))) (node (node (lf 95118293049483) (lf 133603213598867) (lf 128658297348258) (lf 126454441230366)) (node (lf 88520954929301) (lf 549472143847800858) (lf 7584211051) (lf 12885540928)) (node (lf 35736342700049) (lf 126457260597382) (lf 136905574121656) (lf 35736342700049)) (node (lf 129204361715851) (lf 14832804051) (lf 3252619) (lf 129204361715851))) (node (node (lf 783713206245908618) (lf 65424767508519) (lf 127558852821190) (lf 15435874339)) (node (lf 50029859659787) (lf 106115557187757) (lf 132507057660081) (lf 16643981379)) (node (lf 417827) (lf 129206375243915) (lf 4722929499900524331068) (lf 417827)) (node (lf 61026184060943) (lf 14430126230) (lf 126453501706256) (lf 61026184060943)))) (node (node (node (lf 2617368583) (lf 35737416572945) (lf 68725718605853) (lf 133051108442136)) (node (lf 86321931657363) (lf 35737953558553) (lf 1925227) (lf 133052584837166)) (node (lf 121508719763613) (lf 576496490458316848) (lf 1099011914909499570) (lf 131956025983066)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 3187075) (lf 127005338443943))) (node (node (lf 5033385995) (lf 8855234388183685070992) (lf 1802448) (lf 133051376877596)) (node (lf 87421443301511) (lf 136902151184537) (lf 1941613) (lf 105565599039546)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 7986896999) (lf 16107143280)) (node (lf 15637881001) (lf 120410953392339) (lf 3342661) (lf 15637881001))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 860261) (lf 136350046027806)) (node (lf 720660063086346376) (lf 12550758555) (lf 7449960551) (lf 128655746220096)) (node (lf 12953329823) (lf 15638012103) (lf 8389615723) (lf 12953329823)) (node (lf 11879686315) (lf 14832803989) (lf 83572547584016) (lf 11879686315))) (node (node (lf 97317584773261) (lf 531455546046693414) (lf 127008761233574) (lf 16107462768)) (node (lf 120407060603027) (lf 106115557073053) (lf 132506990543024) (lf 15435874382)) (node (lf 1466531) (lf 128656552321162) (lf 1056879) (lf 1466531)) (node (lf 495422350444249102) (lf 48934106603545) (lf 136349106503696) (lf 495422350444249102)))) (node (node (node (lf 13355786375) (lf 132503030849705) (lf 121510733455517) (lf 10940022812)) (node (lf 954862087519248530) (lf 66524816023593) (lf 4501501009324950700074) (lf 105565330604086)) (node (lf 8117288054694580748428) (lf 12953559225) (lf 68727597867093) (lf 15435874405)) (node (lf 127005338427527) (lf 62127843434513) (lf 3350935) (lf 127005338427527))) (node (node (lf 13624254603) (lf 63225878470707) (lf 1704096) (lf 95668115193886)) (node (lf 118209782161559) (lf 33539064422427) (lf 110016382146554406048989228) (lf 119859250413626)) (node (lf 18144022470673) (lf 14228750536) (lf 7986798647) (lf 18144022470673)) (node (lf 32438747488267) (lf 133605361377491) (lf 3293529) (lf 32438747488267))) (node (node (lf 43432789811215) (lf 16443154611) (lf 4353927054535982596166) (lf 12214255651)) (node (lf 828750302635262088) (lf 35738222026781) (lf 7449927727) (lf 12885917760)) (node (lf 12953329821) (lf 15638012041) (lf 8255332443) (lf 12953329821)) (node (lf 12685025453) (lf 65426781003799) (lf 95667175669776) (lf 12685025453))) (node (node (lf 3422740499) (lf 12416639155) (lf 136905372803303) (lf 1335420)) (node (lf 102815008776339) (lf 1581239) (lf 65428660052019) (lf 16643981390)) (node (lf 1384611) (lf 14027432139) (lf 1007711) (lf 1384611)) (node (lf 11879702695) (lf 4501428942933745877066) (lf 10939990040) (lf 11879702695))))) (node (node (node (node (lf 1138823) (lf 35737416622125) (lf 120410684874907) (lf 10201096216)) (node (lf 14161191059) (lf 101717107859607) (lf 136905372803273) (lf 11677581358)) (node (lf 120409073868947) (lf 1532063) (lf 134706483716307) (lf 128657222615126)) (node (lf 1482925) (lf 15906513101) (lf 8658067577) (lf 1482925))) (node (node (lf 13355901063) (lf 132503030833297) (lf 6376087639) (lf 10469531676)) (node (lf 47830836387863) (lf 136901614297257) (lf 130307900137643) (lf 12214640694)) (node (lf 17044242358287) (lf 12953460897) (lf 136905641074869) (lf 15436054630)) (node (lf 11879653543) (lf 14027399313) (lf 3326245) (lf 11879653543))) (node (node (lf 13624369291) (lf 133602810945683) (lf 106994141352965631956762658) (lf 10603839518)) (node (lf 118209782145159) (lf 67623924883483) (lf 131957302051020) (lf 136351925076026)) (node (lf 18143888220177) (lf 127007083520135) (lf 4722911483303528431672) (lf 18143888220177)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 3342697) (lf 129205167038635))) (node (node (lf 87420906365067) (lf 16443154581) (lf 128108608643239) (lf 1335374)) (node (lf 50031738724379) (lf 68723839311925) (lf 4722875450107926020144) (lf 15704342595)) (node (lf 7084274890716363292816) (lf 99740291233316286277107722) (lf 4722929499901061333084) (lf 7084274890716363292816)) (node (lf 15906218125) (lf 118211661586583) (lf 9664315408) (lf 15906218125)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 120960977551514) (lf 126454038577176)) (node (lf 12013756563) (lf 12282290327) (lf 1080992019110232232) (lf 126455514972206)) (node (lf 88521223397517) (lf 864793395251757214) (lf 134156727894226) (lf 14362312790)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 8658034753) (lf 30239724199943))) (node (node (lf 900812294115631238) (lf 132504104607889) (lf 6376054815) (lf 126454307012636)) (node (lf 47832447049751) (lf 136901614280857) (lf 129758144315562) (lf 133053121708086)) (node (lf 423355409148067854) (lf 614467) (lf 8121147495) (lf 15704490090)) (node (lf 12416589993) (lf 1728595) (lf 3211577) (lf 12416589993))) (node (node (lf 112711552966797) (lf 6863008549520194945170) (lf 133056343859362) (lf 128653464518686)) (node (lf 101715094462613) (lf 549471593488007194) (lf 7584211047) (lf 117660629778496)) (node (lf 10805829789) (lf 1646665) (lf 16712106168) (lf 10805829789)) (node (lf 129205167022219) (lf 16443416787) (lf 3342711) (lf 129205167022219))) (node (node (lf 783713206245908614) (lf 65424767508503) (lf 127558852821158) (lf 15436374118)) (node (lf 50031738740763) (lf 103916399665309) (lf 132506789224625) (lf 1015875)) (node (lf 811043) (lf 129207314768011) (lf 4612235521360850026556) (lf 811043)) (node (lf 61026049810471) (lf 118211594469526) (lf 128652524994576) (lf 61026049810471)))) (node (node (node (lf 2617434119) (lf 62126769446953) (lf 14832853205) (lf 136349643374616)) (node (lf 99516339658901) (lf 66524816023607) (lf 61030211084363) (lf 136351119769646)) (node (lf 121506572181645) (lf 576496490458316832) (lf 133605831098546) (lf 133055537627226)) (node (lf 127005875314855) (lf 4058707078016750108686) (lf 3227907) (lf 127005875314855))) (node (node (lf 5033517067) (lf 1466419) (lf 14765654176) (lf 136349911810076)) (node (lf 100615985504407) (lf 136901614182553) (lf 68727060930667) (lf 12482797626)) (node (lf 720663361889681550) (lf 1679561) (lf 7986896983) (lf 136355683172466)) (node (lf 15637749897) (lf 133605092925651) (lf 3244363) (lf 15637749897))) (node (node (lf 918828892453732493) (lf 12416622771) (lf 893029) (lf 10604216350)) (node (lf 828750302635278484) (lf 102816351084699) (lf 7449960527) (lf 131954281152576)) (node (lf 88521223381137) (lf 13490512009) (lf 8389615707) (lf 88521223381137)) (node (lf 12684992683) (lf 16443416725) (lf 85771570872336) (lf 12684992683))) (node (node (lf 7674638247921714299016) (lf 531455546046693398) (lf 1908841) (lf 16241279011)) (node (lf 102814874558603) (lf 864795044787683500) (lf 132506722107568) (lf 15704342606)) (node (lf 1859747) (lf 5436448843) (lf 1056863) (lf 1859747)) (node (lf 495421800352890894) (lf 66526426882073) (lf 9664692240) (lf 495421800352890894)))) (node (node (node (lf 10134610055) (lf 132504104607919) (lf 121510733389981) (lf 95667980976156)) (node (lf 1237015) (lf 66524816023577) (lf 4501501009324950503466) (lf 12214362166)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 68727597867061) (lf 128658296356966)) (node (lf 127005875298439) (lf 16174948557) (lf 3178789) (lf 127005875298439))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 14765654176) (lf 100066161770526)) (node (lf 118208171532435) (lf 67624059232299) (lf 132507057873101) (lf 126456320278586)) (node (lf 35736342749213) (lf 1630279) (lf 7986667575) (lf 35736342749213)) (node (lf 58827831894059) (lf 120410953375891) (lf 3318163) (lf 58827831894059))) (node (node (lf 43433863553039) (lf 12416622741) (lf 4353927054535982596134) (lf 12215148598)) (node (lf 1269787) (lf 68723839311931) (lf 7449731119) (lf 639043)) (node (lf 106113677861009) (lf 1044949476249747592) (lf 8255332411) (lf 106113677861009)) (node (lf 11879686285) (lf 65426780905495) (lf 100065222246416) (lf 11879686285))) (node (node (lf 5570224147) (lf 101717107957927) (lf 132506789404873) (lf 100067235512366)) (node (lf 120407194820755) (lf 1581231) (lf 4501537042520553046098) (lf 1015886)) (node (lf 1417379) (lf 14832738507) (lf 974959) (lf 1417379)) (node (lf 11745452199) (lf 4501428942933745877018) (lf 95667712540696) (lf 11745452199))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 120960977617098) (lf 10201186328)) (node (lf 10403111059) (lf 12282388647) (lf 136905372803241) (lf 117659421818926)) (node (lf 120409073868939) (lf 1499311) (lf 134706483716275) (lf 131955757547606)) (node (lf 98967590600866) (lf 14027432077) (lf 8658067569) (lf 98967590600866))) (node (node (lf 13356032135) (lf 106114751733905) (lf 6376087631) (lf 10469621788)) (node (lf 47832447000599) (lf 136901614297241) (lf 129207851638955) (lf 126456051843126)) (node (lf 423355959239458838) (lf 106115288670369) (lf 134706416484532) (lf 131957099724906)) (node (lf 12416524455) (lf 132505178546321) (lf 3309863) (lf 12416524455))) (node (node (lf 13624500363) (lf 133603213631667) (lf 106994141370980030466244642) (lf 117658348077086)) (node (lf 6715326495144419672198) (lf 549472143847866410) (lf 130307833036972) (lf 12483264570)) (node (lf 35736342732825) (lf 127008023044231) (lf 136905641238713) (lf 35736342732825)) (node (lf 129204227498123) (lf 1089990970819895442) (lf 3244397) (lf 129204227498123))) (node (node (lf 96217938911371) (lf 9002857885867424759956) (lf 128108608413863) (lf 14362001443)) (node (lf 32437673615379) (lf 68723839311901) (lf 4722875450107657584688) (lf 16107044931)) (node (lf 319523) (lf 129207314784459) (lf 4722929499901061333052) (lf 319523)) (node (lf 8707709976289488486540) (lf 14430126278) (lf 117657408552976) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 62125695688721) (lf 120410617757850) (lf 128653061865496)) (node (lf 14161240211) (lf 828762948696850582) (lf 1117020816129196200) (lf 128654538260526)) (node (lf 121506840682651) (lf 1581121) (lf 134156727894194) (lf 126458467762266)) (node (lf 56628540203047) (lf 4058707078566841499718) (lf 8657969217) (lf 56628540203047))) (node (node (lf 1812062219) (lf 7084346957107568115856) (lf 6375989279) (lf 128653330300956)) (node (lf 87421443301523) (lf 106115288604825) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 88521357615255) (lf 680003) (lf 8121147479) (lf 133057014022256)) (node (lf 15637815465) (lf 63228026216531) (lf 3350935) (lf 15637815465))) (node (node (lf 774704907479523466) (lf 8929043885775664726162) (lf 133056612294818) (lf 131951999451166)) (node (lf 101715631349911) (lf 12550824107) (lf 7584211023) (lf 119859653066816)) (node (lf 10805829785) (lf 7047028807) (lf 16712007864) (lf 10805829785)) (node (lf 6862972516324592599178) (lf 14295916693) (lf 3187075) (lf 6862972516324592599178))) (node (node (lf 1187857) (lf 65424633258023) (lf 1044962122311188646) (lf 15704809578)) (node (lf 87421711769739) (lf 103916399599773) (lf 132506990739664) (lf 14362001486)) (node (lf 1368227) (lf 128657491853515) (lf 1056891) (lf 1368227)) (node (lf 495422350444281894) (lf 14430027926) (lf 131951059927056) (lf 495422350444281894)))) (node (node (node (lf 10134560903) (lf 62126769446929) (lf 14832853197) (lf 10201563160)) (node (lf 117108525703317) (lf 66524279136281) (lf 59930564976683) (lf 11677958190)) (node (lf 121508719730837) (lf 576496490458251296) (lf 2007157) (lf 136354072559706)) (node (lf 127004935774343) (lf 1712209) (lf 3293443) (lf 127004935774343))) (node (node (lf 9597722763) (lf 32439284441139) (lf 1802400) (lf 10469998620)) (node (lf 118208171548823) (lf 7084382990303170461848) (lf 68727060930637) (lf 12482887738)) (node (lf 1318945) (lf 1745097) (lf 7986896951) (lf 16241361010)) (node (lf 1400875) (lf 118211795902611) (lf 3342667) (lf 1400875))) (node (node (lf 1171471) (lf 12685058227) (lf 1892455) (lf 11677319203)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 7449960495) (lf 133053792796736)) (node (lf 10805813401) (lf 15638077641) (lf 8389615675) (lf 10805813401)) (node (lf 11611234445) (lf 1098999269653364884) (lf 86871082516496) (lf 11611234445))) (node (node (lf 1204243) (lf 531455546046595094) (lf 66528037642343) (lf 16241680498)) (node (lf 120407060603019) (lf 851282596235411612) (lf 1990771) (lf 16107044942)) (node (lf 368681) (lf 7315497035) (lf 1007735) (lf 368681)) (node (lf 97318524510375) (lf 12691900403601361141784) (lf 85772107743256) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 132503030849681) (lf 14832803997) (lf 100066027552796)) (node (lf 17044108140563) (lf 94300641405253634983526424) (lf 4501501008774590709802) (lf 12214452278)) (node (lf 8117414157133615939724) (lf 12953559201) (lf 136905641320661) (lf 131956831289446)) (node (lf 6715398561535624495238) (lf 14027432081) (lf 3195173) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 92487031319405306755432466) (lf 1859683) (lf 102265185058846)) (node (lf 118209782145171) (lf 67624059232283) (lf 132507057873069) (lf 128655343566906)) (node (lf 18144022437905) (lf 56630687948871) (lf 113038991888536552793096246) (lf 18144022437905)) (node (lf 58827831861259) (lf 133605092909203) (lf 3195235) (lf 58827831861259))) (node (node (lf 25840603750411) (lf 16443187381) (lf 4353927054535982366758) (lf 12482723875)) (node (lf 17044376608787) (lf 68723570860085) (lf 1974385) (lf 14362001475)) (node (lf 10805780625) (lf 1663051) (lf 8255266907) (lf 10805780625)) (node (lf 15906250925) (lf 4353854988144777773078) (lf 102264245534736) (lf 15906250925))) (node (node (lf 3422773267) (lf 101717107957911) (lf 132506789404841) (lf 102266258800686)) (node (lf 102815008776331) (lf 1581215) (lf 4501537042520553046066) (lf 119861129461846)) (node (lf 1482915) (lf 15906480331) (lf 974943) (lf 1482915)) (node (lf 11745452175) (lf 4501428942933745811482) (lf 100065759117336) (lf 11745452175))))) (node (node (node (node (lf 1335431) (lf 26941189333009) (lf 990912328639266970) (lf 117657945423896)) (node (lf 12013723795) (lf 12282388631) (lf 132506789159081) (lf 119858445107246)) (node (lf 6862900449933387776138) (lf 1499295) (lf 134706483585203) (lf 133055269191766)) (node (lf 1368103) (lf 15906611405) (lf 8658067521) (lf 1368103))) (node (node (lf 84122371432583) (lf 132504104607913) (lf 6376087583) (lf 117658213859356)) (node (lf 30238650327059) (lf 106115288703129) (lf 129758144512202) (lf 128655075131446)) (node (lf 423355959239458830) (lf 869298094524989600) (lf 136355885252788) (lf 133056611369066)) (node (lf 11342766217) (lf 16174948497) (lf 3309867) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 133606435250403) (lf 119857371365406)) (node (lf 1253401) (lf 549472143847866394) (lf 131957301805228) (lf 12885450816)) (node (lf 35736342732817) (lf 117661167575174) (lf 16712106216) (lf 35736342732817)) (node (lf 129205167055019) (lf 5973385299) (lf 3211639) (lf 129205167055019))) (node (node (lf 711647915559436422) (lf 1499191) (lf 127008828350631) (lf 14362632278)) (node (lf 32437673615371) (lf 106115557187765) (lf 132507057856721) (lf 16241279043)) (node (lf 352291) (lf 120410282221707) (lf 4722929499901061201980) (lf 352291)) (node (lf 1433647) (lf 118211594469526) (lf 119856431841296) (lf 1433647)))) (node (node (node (lf 89070240874630) (lf 35737416605713) (lf 1810525) (lf 131951596797976)) (node (lf 14161436819) (lf 1515577) (lf 1117024664621220008) (lf 131953073193006)) (node (lf 121506572230805) (lf 292766964886405152) (lf 134156727763122) (lf 128657491050586)) (node (lf 88859811084653856798556166) (lf 4058707078566841499662) (lf 3162371) (lf 88859811084653856798556166))) (node (node (lf 2885902347) (lf 8855301943827497320616) (lf 14832771233) (lf 131951865233436)) (node (lf 118207768879251) (lf 136902151184553) (lf 129207784521898) (lf 12214829110)) (node (lf 10805829787) (lf 811075) (lf 8121147447) (lf 136355548954736)) (node (lf 12416524425) (lf 102158438020455122562727954) (lf 3178821) (lf 12416524425))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 827491) (lf 133051511095326)) (node (lf 101715631349909) (lf 12550824091) (lf 7584210991) (lf 126456722931776)) (node (lf 10805829777) (lf 14027399367) (lf 8389615731) (lf 10805829777)) (node (lf 7315267629) (lf 16443482325) (lf 3219847) (lf 7315267629))) (node (node (lf 114908697043081) (lf 65424633258007) (lf 127558852591782) (lf 16107044899)) (node (lf 120407194837147) (lf 106115557138589) (lf 132506990739632) (lf 14630469710)) (node (lf 1400995) (lf 119860459298954) (lf 1056887) (lf 1400995)) (node (lf 495422350444281870) (lf 118211594469526) (lf 133050571571216) (lf 495422350444281870)))) (node (node (node (lf 11208302727) (lf 132503030849709) (lf 14832853149) (lf 86871887822876)) (node (lf 954862087250813074) (lf 66524816023605) (lf 4501501009324950700106) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 576496490189815840) (lf 68727597867123) (lf 14630748250)) (node (lf 127005875364007) (lf 62127843434573) (lf 3326211) (lf 127005875364007))) (node (node (lf 11476770955) (lf 32439284424723) (lf 14765654176) (lf 10940039198)) (node (lf 118207768879239) (lf 1531963) (lf 68727060930605) (lf 117660227125306)) (node (lf 18144022470681) (lf 1745101) (lf 7986798679) (lf 16644014200)) (node (lf 32438747504683) (lf 133605361361107) (lf 3293523) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 12148170901) (lf 65427989127207) (lf 11678277678)) (node (lf 828750302635278472) (lf 1548349) (lf 7449927759) (lf 136352327729216)) (node (lf 10805813393) (lf 14027399305) (lf 8255332459) (lf 10805813393)) (node (lf 15906218155) (lf 1761367) (lf 10939924496) (lf 15906218155))) (node (node (lf 1812127763) (lf 531454995955236886) (lf 108807751488355205353373736) (lf 16644333688)) (node (lf 120409073885339) (lf 1581243) (lf 65428794531891) (lf 16241279054)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1007727) (lf 10773348927599370633250)) (node (lf 11879702699) (lf 1794139) (lf 86871619387416) (lf 11879702699)))) (node (node (node (lf 13355835527) (lf 106114751766673) (lf 14832738461) (lf 102265050841116)) (node (lf 17044108140551) (lf 136901614297269) (lf 130307900334283) (lf 117659958689846)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 136905641320629) (lf 133056342933606)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 3227941) (lf 8486285992611741450374))) (node (node (lf 13624270987) (lf 133602945179827) (lf 63229100089443) (lf 105563719991326)) (node (lf 118208171532423) (lf 67623924949035) (lf 130307900154029) (lf 131953878499386)) (node (lf 35736342749209) (lf 127008023060679) (lf 2039929) (lf 35736342749209)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 3309923) (lf 90068884478223274941366282))) (node (node (lf 25840603750407) (lf 12685058197) (lf 4353927053985891008550) (lf 12483584058)) (node (lf 32437673631771) (lf 68723570860077) (lf 4722875450107926216784) (lf 14630469699)) (node (lf 12953329817) (lf 58829979639883) (lf 8255266875) (lf 12953329817)) (node (lf 12684992653) (lf 4353854988144777674774) (lf 105562780467216) (lf 12684992653))) (node (node (lf 10134659219) (lf 12416639143) (lf 136904835915977) (lf 105564793733166)) (node (lf 120407194820747) (lf 1532087) (lf 4501537042520552914994) (lf 14362124374)) (node (lf 1417385) (lf 13758980237) (lf 909407) (lf 1417385)) (node (lf 792729753094504590) (lf 4501428942383386017818) (lf 102264782405656) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa39cc3b907c9 0x177a39dc20d042a 0x1cee39d85d90416 0x1cf626584cd0de1) (w 0x139239fc52b08b1 0x133c34547418e76 0x136434747438e3a 0x7ba3a1c7430996)) (q (w 0x82418b474580ae 0x1d2607581248e8f 0x15023a5c215062d 0x111c234474d8526) (w 0x1d4614d83168e9f 0x1aea3a9c21509c9 0x16023aac70d01d6 0x132c2c047578ac2))) (q (q (w 0x1d6e14982708eb3 0x7b23aec1a9091d 0x140c253475f831a 0x1d8e1ca84e48ec3) (w 0x18ba3b2c20b062d 0x71c31e476785b2 0x2dc1f647698c72 0x15742af86b88ed7)) (q (w 0x14ac29687008edb 0x1324268871c8edf 0x1c8429b87088ee3 0x3ac093476f8ede) (w 0x1a4c29686848ee7 0x14b429d86ac8eeb 0x1c24297869e8eef 0x14bc35247798eee)))) (q (q (q (w 0x14e4390477b8a56 0x1d023bdc77b0d5a 0x6ec0f7474188ea 0x1dfe31c863d0efb) (w 0x1e060b88249001d 0x166c2d4c5cd0b51 0xc4211dc1770476 0x974293478385b6)) (q (w 0x1e1e10581ec8f0b 0x11723c4c34f07d9 0x284094478b88ea 0x1e3e129824a8f1b) (w 0x11aa3c8c2db0625 0xbec31c4793832e 0x2d4068479585fa 0x1e661d084388f2f))) (q (q (w 0x3a3cdc4230c8d 0x1b123cec0f101ea 0x3a3cfc6b90aa6 0x198400747a18cf2) (w 0x197e32f800e8f47 0x168c19885990b61 0x109421486fc8b63 0x190c21586ec8f4b)) (q (w 0x10b421486448f4f 0x3fc00747a78f4e 0x8cc16347a981f6 0x1c2c29687368f57) (w 0x1be4297869c8f5b 0x1b2c29d86988f5f 0x18ec29d86448f63 0x196e32d800e8f67))))) (q (q (q (q (w 0x1b2c34f82930e11 0x1ede29d86ae8f6b 0x6123dcc54f0acd 0x19e40c246678cce) (w 0x1adc29686c28cf3 0x191429686508f77 0x18ec29786508f7b 0x193426686428f7f)) (q (w 0x5dc2cc85a28f83 0x168e04484088b33 0x1a5a3e1c3030d61 0xeec1f447c58606) (w 0x71e0e384aa8f8f 0x1f2636b85290da9 0x1f2e34c852f0dad 0x1f3636585330da9))) (q (q (w 0x12a23e7c08b001d 0x160c32947d1888e 0x161c2c186d68fa7 0x1f5e1cd84308fab) (w 0x1c023ecc2b101b1 0x183a3edc70508f2 0x2623eec6150b0a 0x97e12f83d1022a)) (q (w 0x1a123efc1290c71 0x1c3a3f0c6390856 0x1db63b686bd0ac2 0x1f8e341842d0c71) (w 0x1bf23cdc79b0c89 0x1e6e3cd842b084e 0x1f9632684c90c95 0x1f9e32484d70c85)))) (q (q (q (w 0x1fa632184d30c95 0x155432782450c79 0x18d23f5c6530a9e 0x16023f6c2db05b2) (w 0xb6436047ef8a9e 0xb9434a47f18c62 0xb9439547f38c36 0x136c36447f58c5a)) (q (w 0x1be23fcc67f0fef 0x1f023fdc651085a 0x3a3fec7e708f2 0x135c38047ff8cae) (w 0x198c00748018dda 0x200e12b80988cc7 0x67a1dac3b507d1 0x6a4279419f82da))) (q (q (w 0xd5424648058346 0x1c92403c4f109de 0x1c1a404c4d10996 0x18aa405c5370a62) (w 0x203635d864901be 0x203e39284d50d1d 0x203c26784c90d19 0x10c255844c901f)) (q (w 0x74c0f084aa9023 0x205628b85429027 0xb2240bc2e50625 0x1d1a40cc2e10376) (w 0x15c0f9481b8ae6 0x8e4163481d831a 0x20862598498903f 0x208e259847509bd)))))) (q (q (q (q (q (w 0x1c32412c1ab0459 0x158a413c6a1031a 0xec419c48298966 0x20b611c84fc9057) (w 0x208e2bf85731045 0x7ca417c23904ed 0x17342c74831836a 0x5dc000859b0b9b)) (q (w 0x20d628b86509067 0x20de39482930da1 0x7ba41ac8350ca5 0x1ee241cc57f0412) (w 0x163c000483b85c2 0x12cc2b4458f8b22 0x20f628a85648b23 0x9d241fc2390589))) (q (q (w 0x1ed41894841852a 0x21162b987909087 0xc5a423c18704e9 0xa4c30948498402) (w 0x6ec349484b8522 0xa4c33f484d8d86 0x404204484f8cf6 0x150e14a854290a3)) (q (w 0x159a429c18d03e5 0x5cc225485585c2 0x10402184ae8897 0x2166258856890af) (w 0x216e01e803f095d 0x139242ec293062d 0xb64189485f841a 0x138a431c57310c3)))) (q (q (q (w 0x8e413848658416 0x21a611c850090cf 0x7c2435c20d03dd 0x284139486d831a) (w 0x9ca438c29510df 0x40c20448738472 0x21de16b831490eb 0x1d2a43cc5170df5)) (q (w 0x8242f6487b8ae6 0x79c105887d8d1e 0x21f639d887c90ff 0x1b5a440c73b09c5) (w 0xee42064883852a 0x221e25984e2910b 0xce2444c4150815 0x104c202488b882a))) (q (q (w 0x223e20a8404911b 0x1882448c0bd07d1 0x11d42a0489385c2 0xce42098430912b) (w 0x145c2a386d6912f 0x10b436448998a2a 0x13c40d6848c9137 0x4bc21a448d89da)) (q (w 0x227e1f486ca913b 0xce2450c14b086d 0x10c41f68379069e 0x1b2c1f483b10802) (w 0x228e21284290d9a 0x1022420c57d1081 0x228c36448a586f6 0x229e25885629147))))) (q (q (q (q (w 0x22a636584290d91 0x109436448ab87da 0xce2457c6cd115b 0x22ce3c488b18792) (w 0x151c2a6825d0a49 0x226e44d863e916b 0x10c4445c4131115 0x1b2c3d48341116f)) (q (w 0x1b2421684290c7e 0x198636688ab0cc2 0x1f0c2bc857310a9 0x228c44286d51132) (w 0xd4420b8621081e 0x105419c889b1156 0x1b3436c88a90826 0x1b34330840b0cc2))) (q (q (w 0x102a330c8ad1146 0x7ba3d4c6cd113a 0x10943d447c380b6 0x1ea644d88a30d92) (w 0x104c3668423113d 0x1ea41c083390792 0x19864558661069e 0x15e43d4c23909fd)) (q (w 0xd5444c489b8afa 0x4c435884391136 0xeac1dc86d50606 0x105420983390db2) (w 0x10b431f80c10d32 0x10e244cc6610d92 0xf941a786610262 0x1b24216863f1132)))) (q (q (q (w 0x226620984150672 0x18fc44ec1310869 0x198444c86c9085a 0x21060c688408cc3) (w 0x151c2a581b10915 0x22a433088ae9133 0x227e25984de8cc3 0x16ba2fcc5f9001d)) (q (w 0xcc619880010b9a 0x8de11a82371065 0x1c522d7c2610a4d 0x10d22e6c6f9084a) (w 0x3a419c3e90792 0xe8419c417982f2 0x22a61aa83389147 0x22ae35084250d39))) (q (q (w 0x22b630284250c11 0x22be21c83810869 0x1e9437784230dd9 0x22e610681f08f4b) (w 0x138a2d8c5b102ed 0x159a45dc20d0732 0x22fe2a388bd8a2a 0x230637984290e05)) (q (w 0x230e2f284290bc5 0x231634184290d09 0x231e38284290de9 0xc5a464c18d04ed) (w 0x108c34348cb8ae6 0xa442fd48cd8d0a 0x10442b448cf8cf6 0x234e1dc83e891a3))))))) (q (q (q (q (q (q (w 0x102446ac3cf0a15 0xb6418a48d7876e 0x236e20b840891b3 0x23762a381b10a95) (w 0x19ec46fc0570bb5 0x2296452840c91c3 0x238e21580a30249 0xb1a472c2450a25)) (q (w 0xe7421b48e785b6 0x14a42c048e982c2 0x23b61d683fa91d7 0xd3c23748ef8ac2) (w 0x111c28548f186aa 0x23d606f88e291e7 0x1024202804306e1 0x205e2c3881691ef))) (q (q (w 0xea247cc58b0625 0xcd4218843502ae 0xe1c26248fb866e 0x23fe11384ee91fb) (w 0x154426484b3092d 0x240e23c84f29203 0xff2451c39b1145 0x24162ae835f01c2)) (q (w 0x13cc27681dd11f9 0x24261af849c920f 0x492485c059024d 0x9fc235490d81be) (w 0xec41b745458a8a 0x4e42fa490f8672 0x136c2c049118ba2 0x245639d83169227)))) (q (q (q (w 0xd842cb85ad0b69 0x14ac2c043618002 0x1a1a48bc68b0b6b 0x153c2a986910772) (w 0x61425e848e9233 0xe3248dc5210a3a 0x164094491d872a 0x94c25e8184923f)) (q (w 0x24862a588dd1132 0x492491c5830d29 0x154c34a49258156 0x11f423549278b02) (w 0x1162495c1931253 0x47c30d492d88e6 0x158c2b2841105ae 0x24c626b8580925f))) (q (q (w 0x15542c049338d16 0x131c0ca8928926b 0x942354929830a 0x5fc48d8469126f) (w 0x111c28585211252 0x11d439f4939866e 0x24ee34787430e7f 0x1a2a49ec0b90bf5)) (q (w 0x139c2a3493b9276 0x250616d867c927f 0x154c2c049438cfe 0x251e0e58780928b) (w 0x249a4a4c4110c35 0x1a0c29b842509ae 0xd241f286850d16 0x10f422c49278d0e))))) (q (q (q (q (w 0x16405587de9297 0x5740a685d90c72 0x25363418435026a 0x19f42aa82e1058d) (w 0x8cc045800f020a 0x195c3ce861b01b6 0x10141e786950a1e 0xf923cec927081a)) (q (w 0xc0c31c49278692 0x25464988682929f 0x10c497c553125d 0x1a1c1b789538072) (w 0xf4c28a83370962 0x127c2858695079e 0xdac3e7840892ab 0x142c28983cf12aa))) (q (q (w 0x1e763ce849f0cae 0x186a4aac33d0719 0x38c1634957902e 0x8c1f4495985c2) (w 0x14dc2c0495b87ca 0x2334345895d8d0a 0x1e744ad86870aa6 0x258607588e692bf)) (q (w 0x18e43ca83031285 0x258e26b86829287 0x257e34a868b12be 0xb3c4b2c9350cf9) (w 0x2236446895e92cf 0x1dbc34a88c512cd 0x1a0c28e84d712b6 0x127c285851311ae)))) (q (q (q (w 0x1e74345895f111a 0x22361f985428f3b 0x23e24afc39509bd 0xb4c0e649678fe6) (w 0x614495824a92d3 0x111c0eb8947098e 0x25ac4a984ae92d7 0x12c41f48087001e)) (q (w 0x145432b8939066e 0x144c1e783d30a42 0x1e74223850b0d2a 0x25ae1a3846892a7) (w 0x246e223817f1236 0x131c0c2847d12d5 0xcdc34389531236 0x142c29086571272))) (q (q (w 0x1f3a48dc79d088e 0x246c46b84050086 0x24e42858513079e 0x1e7632b879d088e) (w 0x142c28784471241 0x1e7449186930a3a 0x256c493479d8cae 0x246e28a85628f9f)) (q (w 0x1602490c5850b01 0x11cc26f49278a72 0x254e2da86929273 0xe0c218496d9132) (w 0x25c619c896f870e 0x1044b4479d8f3a 0x25ce07583fa92d3 0x25c24bac3cb1131)))))) (q (q (q (q (q (w 0x25d419c49778766 0x10c24bac79d12de 0xce41e583c9127e 0x25d63ce89750976) (w 0x137a4bcc15d0bf5 0xf24218497b8732 0x257c3ce896f0672 0x12c4347874308ea)) (q (w 0x1a2c4ba86931246 0x23342a9895092bf 0xce41db83b30d0e 0x14ac4af84bb0d2a) (w 0x1e744ba86931246 0x9e42a549518d16 0x11ac0d2854c92bf 0x12fc0c249758902))) (q (q (w 0x25f61e5851f0672 0x25fe22389750a96 0x14324c0c1cd095d 0x64c235498384f2) (w 0x8fc28649858902 0x25a420549878a3e 0xdf41c384bf095e 0x25a622383b70672)) (q (w 0xf04240800512d5 0x111c32b83cb12fa 0x1e744bb83f712a2 0x186c20883f892d7) (w 0xad4257815506ba 0x60c0eb832104f2 0x131c21a897512fe 0x23c1e083370792)))) (q (q (q (w 0x108c2a9896b0a1a 0x1a5422383ab07ee 0x25dc34289510cae 0xb440e6496b8f3a) (w 0x12fc257840b0082 0xedc19c837d070e 0x1e7432b896b0d0e 0xd1a4b5c951088e)) (q (w 0x11a44bec46b004a 0x26260bf848f12ff 0x1d76234875d08e1 0x1a542868515125d) (w 0xe24046808f0106 0x12c419c83c1070e 0xfdc4a884470f3a 0x262e07582c8925f))) (q (q (w 0x24bc4bbc9770f39 0xcdc4c484c6925f 0x25442238977125e 0x123c49b492f92d6) (w 0x149c0208181001e 0xe1c28684af0816 0xefc19c896906fa 0x1d744978687076e)) (q (w 0x111c3ce865712d6 0x11e42a3492f92a2 0x25a61b78980926f 0xc1a3819d08e1) (w 0x61411f824112d2 0x1434223897f08fa 0xce41db83b30796 0x195c49784bd0976))))) (q (q (q (q (w 0x24be4a884470f3a 0xce44b4c3cb0a8d 0x161434784bb08f2 0x24bc49186930d2a) (w 0x17ea3cec79d12a2 0x19ec427829502be 0x25460928638925f 0x4924b5c7431289)) (q (w 0x161434a49778142 0x25ae29b896a9303 0x26260a887f30cfd 0x26362188439083e) (w 0xe0421a814b1311 0xd944474989931a 0x25aa4c6c687111f 0x26043e78685118a))) (q (q (w 0xce44c6868b0d1e 0x154c4a9496b8d2a 0x26361b2840492a7 0x142c28982590a4d) (w 0x26460a888ae931f 0x264e14d81450625 0xb341b481d10399 0x252c28984a70952)) (q (w 0x1f3c3428537067a 0xe6c27684f108e6 0x1e7432b868309ae 0xda64b583390d16) (w 0x16024b5c059071d 0x2ac13949958b0e 0x2666082840c932f 0x151a4cdc94f0cf9)))) (q (q (q (w 0x10d2496c537125a 0x24b24cec54b0642 0x1a1434184d7067a 0x2592496c68b0f9e) (w 0x267e255840d05a6 0x1474285843d1259 0xcf422c492d86d2 0x158407183fc9343)) (q (w 0x247648e848c9347 0x17ec33f829b12cd 0x23ec1d4815d02c2 0x10d409a8431066e) (w 0x58c4a6867a92cf 0xbdc17f830301ee 0x1554343867d0812 0x259c1d385810aa6))) (q (q (w 0x1f3c342868309ae 0x1a4c2958431086a 0x1a541e7868b125a 0x1f3c462436986d2) (w 0x254a1b4c369129b 0x266a4a9c68b09ae 0x1a0a4b3c0e101c6 0x254e34a892d12a6)) (q (w 0x267c1ae891d1275 0x1a4c29584d7067a 0x1f3c34a86850d16 0x1e744a986870d06) (w 0x142c21e850f125a 0xdba1b4c94d06d2 0x247625484a7008a 0x19fc427829b1279)))))))) (q (q (q (q (q (q (q (w 0x1a4c4918368909f 0x239c33f4369925a 0x92c33e82f90aaa 0x102406d808b05a6) (w 0x8cc022865706de 0x96419b83cf0d2a 0x10c232bc50b0a26 0x24ee1bd892d86f2)) (q (w 0x129c32b893d8672 0x1e741b487d1088e 0x195e23c84ec86d3 0xfea4a6c29b11f1) (w 0x154c30d842501c2 0xa4418b49538d2a 0x267e02c85d89337 0x24c24d2c2a10a95))) (q (q (w 0x24c62a9868b0a6e 0x269e1fd89670c35 0x233434289310d05 0x200a498c6950d0e) (w 0x5cc22448038102 0x93e0b8824e8893 0x11320cec16d0339 0x5c4126444d82e6)) (q (w 0x7360b781cc849b 0x1e3a125c1710495 0xc3443e478f82e2 0x6fe0b381be90fb) (w 0x11da1b1c32b06c5 0x5a411e445188a2 0x11de22984b8847b 0x63a1d7c32d075d)))) (q (q (q (w 0x5ac221418f82ca 0x11060b584408887 0x1f62222c16b0889 0x109c3a444b982be) (w 0x8ee0b4823a8e93 0x23ea3ecc5551031 0xcac1b04819883a 0x1d06265874086c3)) (q (w 0xfe2408c1731021 0x155447348fb8aa6 0x26a6216890a91cf 0x16023f7c5870fdd) (w 0x1f8c3ef49ab8a76 0x1f7e3f087de935b 0x1d223f0c0071251 0x16540004929827a))) (q (q (w 0x165e2cb80008b2b 0x5da000c5930001 0x16740bb45938b36 0x16762cf81768b37) (w 0x14f20bbc5a102ed 0x172c29e459f8b8e 0x16862e785bc8a7b 0x22cdc5cf0b35)) (q (w 0x17242ce40018b92 0x16de2dd85b68b3b 0x16522dcc5bb0b71 0x16b42cb45958b76) (w 0x5b60b6800e8b2f 0x3a0bec17d001d 0x5bc007417382e6 0x5c60b8800e82df))))) (q (q (q (q (w 0x3a0bdc17b001d 0x19ac00745ad8c6e 0x16f633a800e8b77 0x3a2e3c671001d) (w 0x19dc00745c98c32 0x173e336800e8b97 0x612007c5d7001d 0x2c0c24007800e)) (q (w 0x3600681848017 0x11020c2c32f0885 0xcbc2224441865e 0x61622781848887) (w 0x110a220c44f0881 0x161c3c14443889e 0x113e297875a888b 0x1d022ebc42b1249))) (q (q (w 0x133c3c346198b12 0x19ae02088108c6f 0x23ba336c13711e9 0x2941f044238846) (w 0x1a0c2fd867b067a 0x19fc2a582b10542 0x24c42c185870d26 0x14dc1db88cd0756)) (q (w 0x1a5434583b30d0a 0x19c61b483390796 0x19d6281893b094d 0x269a33bc96707f5) (w 0x154c3a0c40f083e 0x10c41cd896c8eb7 0x1a542a9868b0eb6 0x1e0e1b486710756)))) (q (q (q (w 0xda4338879d0ce9 0x1e1e4b1868a8ceb 0x19d63c386750f05 0x19d43c1c4250d05) (w 0xc8c2c3867e8ceb 0xe6c27884390d2a 0x1e7433a89810d1e 0x259233ac6870ce2)) (q (w 0x102c345853705a2 0x20461b284ab082a 0xe6c27882210399 0x161c347867f05a2) (w 0x10434a88111302 0x1e1c20584ab118a 0xee420a83650d0a 0x19c41b4879d0cea))) (q (q (w 0xce41db836e8ce3 0x66c1254675808a 0x73423881830f0f 0x5c416683c1068a) (w 0x24ec33a4811811e 0x111c25383690fa2 0xf02338c6710f3a 0x19d60478171068a)) (q (w 0x1602477c35f12a9 0x1a1c2ae84d1119a 0x23be26888ee924b 0x1a342ae84d10b01) (w 0x23bc34149318ce2 0x9f43c74955872a 0x19c4224850a84fb 0x1a2c295892492c7)))))) (q (q (q (q (q (w 0x1a4c3e786950b06 0x1a3419c89630a3a 0x255421849258ce2 0x19c434686870d16) (w 0xecc46686850792 0x23da466c339124a 0xce446683b70826 0x5c0cf48cd8ce2)) (q (w 0x2c0038170924b 0x25b607588e292cb 0x218a498c52b1261 0x1e0c49849a78536) (w 0x26be2ae85809263 0x1a4c34589310d0d 0x26c61af83f89263 0x1e0c1cd875b0861))) (q (q (w 0x233444c86950756 0x1d6e343893112c6 0x19ea498c38709e1 0xa8431c85fb10de) (w 0x161c33f899102be 0x22bc2b782330d2a 0x248c349854b051e 0x1d6c33884490a1a)) (q (w 0x23c286475b919a 0xbdc33e49638782 0x159c17282e10cfe 0x1574207841f0c36) (w 0x1a5428a868d0d0e 0x26ce46686710eb6 0x1f3c21288ef0d09 0x26cc21883950d06)))) (q (q (q (w 0x19c434686870d16 0x1a1c2ae874091df 0x159a3a0c3ab0d1a 0x1d0421386391312) (w 0x1a5434686870aba 0xbdc4404741881e 0xae615c849a9103 0x1cec24dc2db0629)) (q (w 0x14e433d82f90cfe 0x1094440867d135e 0xe6c34786830966 0x1d042188395073a) (w 0x134445781350d2a 0x1a3434388cd0d16 0x1d6c47785150ce2 0x220649186928e83))) (q (q (w 0x1f7a477c9050c71 0x12542b547df80b2 0xb842ae82c907fa 0x103c20f861b01c6) (w 0x1a542b985150d1a 0xe6c17b84310cfa 0x16142c3868f0cfe 0x1d0446686710d2a)) (q (w 0x17ea24ac6870eb6 0x24b4202456b929a 0x26a431c4741882a 0x102c34180db025e) (w 0x4d41ce83790bb2 0x125420a88af0862 0x26043474495919a 0x10c4466c39b0eb7))))) (q (q (q (q (w 0x18e447185fa9247 0x26ce09a815102be 0x18e42ec80ab0fbd 0x23561e488d48fbf) (w 0x26d628683cb0a25 0x26ba4dbc35f1201 0x257c33d49af89a6 0x26e61eb853b0eea)) (q (w 0x16024ddc9af0d05 0x26e44dd49bd89a6 0x19ea4ddc68d0d0e 0xa1c34989af0a5e) (w 0xfa423085470d06 0x1a344dd868507ca 0x1a1c3c1850f0d0e 0x104c1e483cf11aa))) (q (q (w 0x26e64dc85809377 0x324143889d0189 0x20421a83e912b6 0x3244dc86848193) (w 0x143c2ae84d307aa 0x134c29685808193 0xe324dcc6710d1a 0x26e434283e50676)) (q (w 0x14742188693072a 0x1a1c2ae835f0192 0x26ec34684d311ee 0x32633884950672) (w 0x13b427981dd0989 0x32606486829373 0x18e433e80a31219 0x186c0a782ff0bf6)))) (q (q (q (w 0x152c40c83a9054a 0x14ec3ba867b126e 0x1a141e58683135e 0x1a341db86870766) (w 0x32421a81350862 0x19c424a83391376 0xecc47b86868193 0x32434188c5084a)) (q (w 0xce424a86711376 0x1cec3f983148193 0x234617088d09377 0x24da4dfc9bd0d19) (w 0x1dd44df49c18a3a 0x271620889049387 0x267c1c749c78c36 0x15a24cfc395074e))) (q (q (w 0x186c47789899312 0x12cc2ae840f083e 0x52c4a4898891df 0x25ac31c4949915e) (w 0x259c1fe49499292 0x1574207841f0c36 0x12cc4a4498986be 0xe741cd85d90d1e)) (q (w 0x15744c48431072a 0x1a34064835f09a6 0x1cec3a849498ce2 0x252434149898bf6) (w 0x25ae1cc896a9293 0x10da4e4c5970b81 0xb9418a49cb82ae 0x53c33f873b139b))))))) (q (q (q (q (q (q (w 0x18e24e7c13502a2 0xbfc4a049c7938e 0x274609c81249283 0x1ffa4e9c52f0b01) (w 0x2756005800d000e 0x238a4a4c9490d29 0x11e448349d781c2 0x276e055812893b3)) (q (w 0x19f24eec55f0b01 0xc4c30d82db01ee 0xbe433d49df902e 0xe6c40785810a76) (w 0x1a0a4f0c68d0aa2 0xc8c27949e380b2 0x28c4f1812893cb 0x5440af86390bf6))) (q (q (w 0x17644f08437026a 0x221a474c41511d2 0xe6c347880f10fa 0x1a543468395073a) (w 0x36c1d5840893c3 0x278421849e387ba 0x1a5420a88e90cfe 0x27861bc840491d3)) (q (w 0x279e20a84310772 0x1a1c4f388e90d09 0x23a606486711292 0xfba3c1c7830d0d) (w 0x1ffc05f8949868a 0x10141b387e301f6 0x105446283b9114a 0x125406488e90f06)))) (q (q (q (w 0x22023adc75b0193 0x32419c875b1382 0x2764349475b892a 0x260434a868f0b06) (w 0x1d6c46684950ce2 0x248c3ad44958192 0x13ea064c4950192 0x15642c04495887e)) (q (w 0x159a440c5290ce3 0x26a2466c67f0fe6 0x10944aa48e98272 0x156447649238d06) (w 0x255604d812491db 0x16024c0c8290d19 0x27ae34189e9899a 0x10f427d49ed8ab2))) (q (q (w 0x14a44f6868e93df 0xce420986870d26 0x19fa4f6c0c90d22 0x15641fd49f1902e) (w 0x27464e8879493e7 0x19fc4278147102d 0x1a141f4809b13a2 0x186c4b389f3075a)) (q (w 0xe9c2ec86950d0e 0x23b24e8c783081e 0x4c44a848ed92ce 0x23b434283e90136) (w 0x1a1c21c813512ce 0x1e0c4f689d10f06 0x186c1e4840f0d26 0x1a4419c8413083a))))) (q (q (q (q (w 0xf3c44c48ed8192 0x259e1af88fa92a3 0x186c20783ad0ced 0x14d42c046778ab2) (w 0x133414089d18cf6 0x19dc34283e90d06 0xc844f846778ab2 0xf2433b854a93db)) (q (w 0x104c343841d079e 0x23b406486910672 0xce420987830d1e 0x1a14491868c8cef) (w 0x24fc491c7cf123a 0x1a2c20986870792 0xf3c06489370896 0x10fc4d049f38672))) (q (q (w 0x10e409a89ec9343 0x1a542a5828f13e6 0xf3c33b841d0c36 0xfea33bc8ed0672) (w 0x133426f48ed81c6 0x271e0a789c693db 0xfcc4f9c0a307b9 0x5540a585fb0c72)) (q (w 0x27de172856693eb 0x145c4fcc5590822 0x145c4fc867e93f7 0x156429489ea93f3) (w 0x27ae34780c90d22 0x5640aa89890cfd 0x27ae4f586929313 0x12bc4fec1d7098d)))) (q (q (q (w 0x28060ab873a93ff 0x18e2501c6770869 0x17ec1f9815113e6 0x281604d83ec93e7) (w 0x25fa40ac5291029 0x13ea503c91d09ce 0x19ea504c43d0a2a 0x145c2a188f91282)) (q (w 0x250634a829b0a52 0x282e02c80e1024d 0x1764506c6390c36 0x5740a68155141f) (w 0x4d41f985fb1423 0x284609a8a109427 0x18e450ac3070cf5 0x17ec1ee80a3014a))) (q (q (w 0x14a41d68a131422 0x55450643dd8d06 0x2832508c135029a 0x283609a815902a2) (w 0x26c44e891f0c71 0xe9c2ec868307d2 0xeac09a86770862 0x32434883dd0d0a)) (q (w 0x1764508868287bb 0x1102508c431074e 0x27c04e80e91392 0x134c094812709f6) (w 0x14a402c858109ae 0x255a074c5170ab2 0x1a0407486390296 0x1a5414d81350caa)))))) (q (q (q (q (q (w 0x19fc1ee8a110bf6 0x10c41d385d9141a 0x32434886770d06 0x3a634989eb1406) (w 0x186c34a81351399 0x5740aa867f0e76 0x1a3c1f985fb02be 0x256c04287fe87bb)) (q (w 0x1014204804307d2 0xce43ffc3b109f7 0x278c47149c98cee 0x57431c85fb0146) (w 0x1a4429483a9029e 0x1a141ee81350192 0x19dc21a84311392 0x2726147831687bb))) (q (q (w 0x3a434383dd0d25 0x5343f9856a87bb 0x4d448586390296 0x36c4d9867f01b6) (w 0x176421a86830812 0x15ae33b8431074e 0x25024d9c15f13e5 0x19ea4a0c5fb07e6)) (q (w 0x37c055867d05fe 0x1a0c02c890b0252 0x18e40aa861b026a 0x25041d385d9029a) (w 0x15ac1d589b30cfe 0x4d406486910a52 0x15ae33b8431086a 0xf742b587ff0d09)))) (q (q (q (w 0x1a1c34986770672 0x156c2c040e981d2 0x19fc4d3867c87bb 0x544080861b0bf6) (w 0x4d43f1814b029a 0x242e14d887a8ad7 0x10d43c1856b0811 0x15ac1d888c48ad7)) (q (w 0x12cc2b2456b8f06 0xce42b580e89283 0xe32074c6930cee 0xd822b5c4d306be) (w 0x104441d436186ea 0x12dc25a85b086eb 0x12de0a48316896b 0x205a2d8c2db11f1))) (q (q (w 0xb944a6484f909e 0x269e4f4868e929b 0x1a2c49b8a09140d 0x25624d9c58109ae) (w 0x254c27cc55909f2 0x14d433d82ff0cfa 0x186c31c84110ce2 0xea440c84cd029e)) (q (w 0x3243488a030d1e 0xce433b84310d06 0x1a141d689b28ce3 0x1a0c06486910ab2) (w 0x19dc21886870ce2 0x26c094495381d2 0xf2c4f1c3e91367 0x160426b868b126e))))) (q (q (q (q (w 0x4d431c805912a6 0x32434885591406 0x19c41d385d90d06 0xce433b84310d0e) (w 0x233c189495381d2 0x54418389430cfe 0x233e09a8121029a 0x15344a1c28107d1)) (q (w 0x1a2c49b84790796 0x14cc298867b0d0a 0x19c446789530a6a 0xce407480c90d22) (w 0x4a2338c6871406 0x19c434a49538146 0xea440c89c68ce3 0xce433b84310d06))) (q (q (w 0x233c4cf8638938f 0xd7c2698a03138e 0x1a5433b84310d06 0x19c634386710d1a) (w 0x1a2c467c5310b01 0x271e06d8408933f 0x153c3418533134d 0x19fa4f5c0c90d22)) (q (w 0x1024147832113be 0x24dc23c83cb0a9a 0x27ac2c084d70d16 0x280c09a86950a9e) (w 0x3a43ff86850a66 0x1a4419c86770ce2 0xfa2338c6830192 0x245433f49df8506)))) (q (q (q (w 0x10943ff8686922b 0x19c419c8683118a 0x10441fd46718cee 0x22bc338467781c2) (w 0x14a42ac89e893d7 0x13c419189f893e7 0x186c34a89f30d1e 0x19c41c3841f0702)) (q (w 0x32434886870d06 0x262609a898893e7 0x1564338839b134d 0x32434886930a52) (w 0x1a4c34189f30862 0x26224f5c68713d6 0x26c4346498982ae 0x27e605a83e893e7))) (q (q (w 0x158a501c3ab07f1 0x2241e24a078a2e 0xcfc504c3ed07ca 0x11de2e284769423) (w 0xcfc2e2c47b08d1 0x285e1d583fa9427 0xfb250cc33f08d1 0x111c5094a1b867e)) (q (w 0xd441a784ec943b 0x13c41aa84ee943f 0x288e05a83ec9443 0x1daa512c3b307d1) (w 0x8ac2794a27868a 0x28ae223898e9453 0x1a32516c447094d 0x11ec3a74a2f943a))))))))) (q (q (q (q (q (q (q (q (w 0xedc1b4479d8f3a 0xd942534a318672 0x30c4a44a338976 0x13ee1dc84fa9293) (w 0x11ec51683651461 0x6723cec74f0f3a 0xcfc1f24a318042 0x28ac19a8368946b)) (q (w 0x20a628b8828946f 0x102a51cc0f51109 0x28f60828a3b86d6 0x28fe2058041095d) (w 0xd442354a4186d6 0xa3c1894a4388e2 0x28b41bd891c948b 0xd141f64a47888e))) (q (q (w 0x292e1a083389493 0xf0a526c2f70cfd 0xd94447840b011a 0x10c21e1c337082a) (w 0x294619a8a4f9146 0x294e0748775134e 0x103c20b883b0c35 0xf0c52986930a2e)) (q (w 0x10da41dc6950d22 0xcd44d38a539146 0x1a1c1d689f513d6 0x186c34986850eea) (w 0x1a1c34a851706ea 0x228c21c4a558d26 0x1604266868f14af 0x186c4fa8a55083a)))) (q (q (q (w 0x20ec34383ad06ea 0x1a4428b87750d0a 0x1dd44df86930d2a 0x2944064483b8cfa) (w 0x29663ba89a714ab 0xb843ce8859143d 0x1dd44df80c91266 0x296420b861b081e)) (q (w 0x269c33e86951076 0x27d421c4a598eea 0x1a4c51b83ab13eb 0xcd445187750d0a) (w 0x295421089330192 0xcd452c83330eea 0x1dd44df883b0192 0x29561ae8a029077))) (q (q (w 0x29661b780090781 0x20ee3ba883b134d 0x270c33883c313d5 0x1ee43f98a4c9387) (w 0x145c528840f082e 0x1a544e186930d22 0x27d42104a4d9076 0x293434383ad14a2)) (q (w 0x1a4c34887750d0a 0x270c19a83a10666 0xd0c402819c9387 0x24cc223879d1486) (w 0x3241d0877505fe 0x270c41d8775137e 0x27d63cc80c88f3b 0x2940944a4d9386))))) (q (q (q (q (w 0x17642fd863900b2 0x10840ab81550296 0x19ec52681350862 0xccc41d868505fe) (w 0x270c06483a1066a 0x26ec33f479d8f3a 0x186c3f989929077 0x19fc0a3883a9327)) (q (w 0x25e241dc5d90c36 0x25e633f883b1326 0x1a2a4c9c4b30d19 0x1d3c4c949bb8e9e) (w 0x186439d868b09c6 0xe541d18355069e 0x84c18846198192 0x146c28c84b50532))) (q (q (w 0x131a109c5690ace 0x26244bc44b58386 0x1dd43ce89a68a33 0x294420b89568a37) (w 0x1a4c49781350192 0x1dd6348868705fe 0x19fc0a881610fbd 0x19ec4fa81350eea)) (q (w 0x155433e868505fe 0x146c2a786910aa6 0xe8c41d47758d2a 0x32421a84170872) (w 0x12d4253479d8d1e 0x1e7434344b5895e 0x146c2a786910aa6 0x19f417b87750d2a)))) (q (q (q (w 0x146e34a851b0aaa 0x1dd434785190d25 0x1644d647758a36 0x18e42fd85d90146) (w 0x1dd40a8815f02c2 0x146e342851b026a 0x42c03881d10099 0x12ac27884a70cd6)) (q (w 0xd9425d840b0716 0x2944074404d8736 0x14a44d38435009a 0x1a4c34a86910a9e) (w 0xe841cd8670809b 0x1344df40718862 0x1a54348854f0a52 0x1fcc3dc404d8d26))) (q (q (w 0x19fc026840f082e 0x1a4c34a86910a2e 0xcd41a78a08809b 0x42e19a8a1081d3) (w 0x14a428d89eb1266 0x1a4c34a86910a9e 0x1464219404d809a 0x1c434784cd0c32)) (q (w 0x19ae02686950d26 0x1a3c26686190871 0x32434a86930f32 0x213c30d4619809a) (w 0x1a4c1dc841707d2 0x146c026867f0d2a 0x1dd63358619026a 0x135c2698a2f0d15)))))) (q (q (q (q (q (w 0x1f7e50e89168f3b 0x1fce199847b1371 0x1fcc345852b1379 0x154c3ce87df0d1a) (w 0x1a5434987750d0e 0x10bc28d804d0192 0x1a3a026c66b0c32 0x1a4c30c804d0a32)) (q (w 0x27ac20a8070809b 0x201451845198ce2 0xcfc23783ed05f2 0x160426b868b08f6) (w 0x13428d85190742 0x1a54348854f0a52 0x14a42a789a70d26 0x146634a86930d22))) (q (q (w 0x27ca30cc4cd0b69 0x1a1c30c868b0e9e 0xf941d583b91232 0x103c3478355069e) (w 0x1a4c21a87990872 0x146c28c80c90d2a 0x13ec50586868c33 0x10841dc89e28cd7)) (q (w 0x18e42ec80590cd6 0x5640a881610c36 0xccc19a8619026a 0x146c02685190192) (w 0x36403f8098809b 0x106419c451981ae 0x22d230cc41b0a37 0xe1c4fe466b88fe)))) (q (q (q (w 0x29223bac4a7095e 0x14d450a479d817e 0x11a4012819c8fbf 0xf2c45a484f88d6) (w 0x213a48bc479126e 0x11ac4ba854d04fe 0x24661b2833884ff 0x732497c4830671)) (q (w 0x129c25784bf0082 0x11844aa83ec897f 0xd9420580db097e 0x1ffc45a847f0672) (w 0x11fc50c495585fe 0x25e60618a4892af 0x24dc4c4c3cf1169 0x120c45a499388f2))) (q (q (w 0x22c43e749bf866a 0x278e25d84ec9387 0x27524f5c0df0591 0xa041f649f38356) (w 0x27f6158854c93eb 0x672505c0f10811 0x11b401081a50506 0x11e413f428387da)) (q (w 0x2846141854c88db 0x137c3474a15867e 0x1fba50cc4730906 0x1f7e0a8867f0fbe) (w 0x1fbe19a83551169 0x19c41e1895513a1 0x18e421881350fde 0x1c434784cd0fbe))))) (q (q (q (q (w 0x1a443438695086a 0x1334348899f009a 0x22d23efc0710d1e 0x1fbc33883371272) (w 0x13340268431072a 0x1a543ef868d0966 0x1a423efc0710d1e 0x19ac34584d7119e)) (q (w 0x1f7c20984150ce2 0xad23efc04d0d0e 0x153c34a48cf834a 0x152a3efc6910fbe) (w 0x9842924955853e 0x28be151854c93a3 0x7441164a4d8902 0x22d423c893294a3))) (q (q (w 0x15644df8671066e 0x1f7c3488533009a 0xcd419b86709267 0x156449989a694b7) (w 0x24ce3ef86910a66 0x12ec1bd844b094d 0xd44338807108f2 0x297607589a8934f)) (q (w 0x25bc49d8461094d 0xfdc50483510ce2 0x1a1452d88b50fbe 0x149252fc04d1266) (w 0x298644c848b0302 0x28241a889a714be 0xfdc4998685116a 0x24ce52d804d0fbe)))) (q (q (q (w 0x23bc218839513d9 0x11cc23c868f0966 0x1a3433588b50ce2 0x296c02687df1266) (w 0x1a442ac899f0d2a 0x1f7c499868d09a6 0x19c645189e28cd7 0xda61b4835107c9)) (q (w 0x213a3efc51f12a9 0xee41b448ef92ea 0x24ce1df851286d3 0x1a2c13fc44704fd) (w 0x92a4aac6850a6e 0x94c0458279059e 0xe0419c499f8a1e 0xcec19e89ba934f))) (q (q (w 0x13cc25e89f29377 0x56450049e389da 0x27b621884390842 0x25724b1c9630a15) (w 0x10824aec6870e72 0x27ce218843902ae 0x28060b089f10c35 0x133419989ed09c9)) (q (w 0x3241aa83f708e6 0x176252fc66b14b6 0xfdc52f839913e6 0x3241aa833314b6) (w 0xd44266895d0cd6 0x19ac064847f0d16 0xbdc4f8495d809a 0x1342a5828f13e7))))))) (q (q (q (q (q (q (w 0x10f42564a5f826a 0x298e1c6845906ba 0x70c53184b11431 0x1a5452f851f13aa) (w 0x10e42448473099a 0x1a2c1b48685067a 0x10c420b861b08fe 0x13433580c906aa)) (q (w 0x441f8833093ab 0xf7c22e802d01ba 0x17ec05188e30252 0x17640a7815d0c72) (w 0x186c4ea83970732 0x1a1409a8417067a 0x19f41b484390862 0x15442aa86870d1a))) (q (q (w 0x1a2c4ae85750aa6 0x1a24239847f06aa 0x3241a586550d02 0x133434a804d0cd6) (w 0x3762238956805b 0x1a2c29c89f50cf5 0xc5a198c0c901ba 0xd3c4f68439026a)) (q (w 0x19ec150867f0662 0x296c06e868b0a72 0x13433580c90666 0x19ac2a68955051e) (w 0x145434a8981009a 0x1604026802d0a8e 0xa844664331899a 0x105c34585390cf6)))) (q (q (q (w 0x145434a84fb01ba 0xda6064854d0a8e 0x1a2c33d84470a89 0xda434285370a76) (w 0x1a544c0854d0a8e 0x19ac01685470a2a 0x13342c08331009a 0xbdc09a89f08663)) (q (w 0x105c1a7861b0872 0xa3c06484fb0e72 0x105c4f9861a86d3 0xa3c21c8431026a) (w 0x154c34385550cfa 0x1a54198804d0a9a 0x1644a74397805a 0xe441cb83a30bb2))) (q (q (w 0x19f41b486851376 0x15342a986870aaa 0x1a3402684cd0192 0xb434a83310aa2) (w 0xbdc41d43698cd6 0x4d40ac8914872f 0x4d420b8a0087e3 0xe6421c84310bb2)) (q (w 0x154c3438369072a 0xb42a6828f0662 0x26e2016c695009a 0x151c2a6851f13c6) (w 0xb434788a30906 0x19ac064833314b6 0xd54218402d809a 0xda633580c90663))))) (q (q (q (q (w 0x10c421a83a307e1 0xda42a6828f07e3 0x104430d840f009a 0x1a54343866b0192) (w 0x14dc4f44369805a 0x10c41aa827f0d16 0x1a3c1b484fb0d0a 0x324016840f00e2)) (q (w 0xe5a2a2c04d0cd6 0x15142aa867d07e2 0x153414783a30d2a 0x1c4347843106aa) (w 0x19ac064802d081e 0xa840b14397809a 0x14ec4e7867b054a 0x15441f889e90c36))) (q (q (w 0x153414783970d1a 0x10d434283550746 0x1a3c1b484fb0862 0x1a54016840f00e2) (w 0xb6026866b0192 0xce2026c0030189 0x14543dc40718976 0xe5e0eb81cc86d3)) (q (w 0xce21f8c5230a95 0xd542a344fb8796 0x195630c840a8a8b 0x1ee2335c54f140d) (w 0xef4448467d8a2e 0x1a3628e850a8d13 0x40c206483b8766 0x120c4dc4891877e)))) (q (q (q (w 0x24561de83e8919b 0x23ea4a7c47904fd 0x6ac27948fb86ba 0x255e055874892ab) (w 0x23fa4aec2550495 0xdec45848ff88fa 0x26ee1df8a0a9303 0xace24082b30a99)) (q (w 0x26fa4e7c1a30339 0x229c50f49d589ea 0xb6016868293c7 0x283a4f6c3cf0671) (w 0x4d40a8815902c2 0x161c33f86830872 0x27c634a8687005a 0xb42c38a0d0cfd))) (q (q (w 0x10d41e4892293e7 0x11e4345844b13e6 0x228c341868709ce 0xe9c2ec85830d26) (w 0x27c41d0839b0eb6 0xb434a85850d1e 0xf3c4f984348d17 0xb42c186930a8e)) (q (w 0x228c1d385d90d16 0x1a542c2868f13e2 0x1a2e01686830d0e 0x26a23adc3210a99) (w 0x26c139492381c2 0x19ea4f9c3e913e3 0x1642a682a10f1a 0x57c31c85d90bf6)))))) (q (q (q (q (q (w 0x19fc241815102c2 0x160c2c3868f0d26 0x4d434a83390b0a 0x10c421c8413082a) (w 0x1a4e341868b005a 0x1a1431c80a31359 0x18e42fd80590ffe 0x10d409a815102be)) (q (w 0x228c1d384130bb2 0x16142c3868f0cfe 0x1a0c345802d0d2a 0xabc2a6402d8d26) (w 0x1a0e21e845a8bb3 0x1d72027c37f009d 0x60c263437f888e 0x2240b6468b8a4e))) (q (q (w 0x134c34e46938042 0x6d40f747ff8d4e 0x27d614d86ac935b 0x1aba500c447095d) (w 0x13244434a0785ca 0x282e2aa8696910f 0x7ba2c8c5510b21 0x82c18a4a0d80c2)) (q (w 0x3940738596941f 0xa5c17183129433 0x80c102859285c7 0x107c20e83388407) (w 0xf7252dc431040b 0x2c32d43dd8a62 0x281c30e4a5f801a 0x5040944a07883e)))) (q (q (q (w 0x297e0038a5e94c7 0x18ea532c4d70d39 0x82424d4a678612 0x29ae0c8846a94d3) (w 0x27fe516844713fd 0x29b632d87811265 0x29be120851f0a19 0xff2538c0e30fb1)) (q (w 0x109c0934a7386be 0x6ec24c4a7581c2 0x26242a34a778962 0x298653088b49313) (w 0x29e61f2869307d9 0x1272423c84708e1 0x6ec41c4a7b8376 0x29fe148831294fb))) (q (q (w 0x145c44d4a818ae6 0x2a0616c8a809137 0x5c2541c29104e5 0xf244d34a85810e) (w 0x92a4d3c40d0816 0x144c2858a8784b2 0x29fe16c8a7e9513 0x144a545c3b90a25)) (q (w 0x2a361dc850b04b2 0xee4546824b0a25 0x2a0e2be8a82951f 0xc4a548c2150935) (w 0x266a549c5731096 0x6a40ce4a958ae6 0x2a0254bc46908e2 0x51c46c4a81828a))))) (q (q (q (q (w 0x2a660a4887a91b3 0x129a54dc57d04e9 0x17e21cbc4af072e 0x198254ec6070176) (w 0xd3c4d34a9f85fa 0x2a8619f8338934f 0x1772551c18711e1 0x82c4cd4aa5841a)) (q (w 0x2aa60c6845c954f 0x152a555c35107d9 0xe1c2564aad851e 0x11c2557c3650816) (w 0x7ba558c01d003e 0x29f43924ab38416 0x1a3e35f85ed0d1e 0x2a5253ec47908d5))) (q (q (w 0x82418a4a958292 0x1c4c28b8716956b 0x15e42be8494956f 0x2ae62b98750892b) (w 0x13b24e4c9c90a99 0xdf42574abb8906 0xe643a9437d8952 0x24d23a9c4cd0b1a)) (q (w 0x1842ea4abd8b0a 0x15c2f14abf80b6 0xb2560cabf0c86 0xe642724ac38fc6) (w 0x2b1e0308128958b 0xb945074ac98142 0x2222566c5851597 0x37c312488986ca)))) (q (q (q (w 0x18ba567c6b50c86 0x2b4635f864d01be 0x1bf2569c4bd0951 0x2a5a56ac6a10a76) (w 0xc041b78003068e 0x226419c883b076e 0x70c257837d15a6 0x152c12989650f1e)) (q (w 0x1434285808f11ba 0x258c20084309077 0x16343984ad78a16 0xad4066843895b3) (w 0x2b5c1aa82f71556 0x12bc41d833506aa 0x94c4b2878f0386 0x23c2a388dd0a96))) (q (q (w 0x18fa41dc50d0a16 0x16f256bc6c900c2 0x197a56dc00b000e 0x2b76006800b000e) (w 0x16b227fc3ad09fd 0x2b7e00680070016 0x1c005800d0f45 0x14344da878495c3)) (q (w 0x13cc1c184c495c7 0x111c23844c589de 0x2b9e223846a95cb 0x13ca574c3c90781) (w 0x22941b84aeb9146 0xabc0034aed881a 0x21e437b42af8552 0x17cc28b85ee90f3)))))))) (q (q (q (q (q (q (q (w 0x10d4457842095df 0xccc19a842095e3 0x192a57ac43515e7 0x256c0624af78966) (w 0xe8c19c4af987d2 0x75c56f4afb873a 0x2bfe0e08ad295fb 0x2c061b580f50815)) (q (w 0x4d4581c3950871 0x2c1e26784e4960b 0x1ef429d82a50c75 0x222c3234b098c8a) (w 0x10c2585c6530aa6 0xd3c4024b0d91aa 0x121e243846b08d2 0x1fca587c1610871))) (q (q (w 0xce23f9c3351146 0x191c5198241136a 0x154c325864f0c7a 0x194c2a8854f0aaa) (w 0x2c4e23c84ee9623 0x41a58ac46107c9 0x15844764b178086 0x2c6617b863e91db)) (q (w 0x192258dc3a50671 0x3dc2044b1d88f2 0x28240028348963f 0x161444f4b21878a) (w 0x20ec4af850c913f 0x260c41d4b23893e 0x111c44c4983888e 0x1d8c1c54b258a1a)))) (q (q (q (w 0x122c0bf81cd006e 0x133c17f8a2d0956 0x163418286390416 0x11cc32682f90c7e) (w 0x103c2b3438b925a 0xce416d85550716 0x2c9428a851d0ca6 0x18fc2c682ff0c7a)) (q (w 0xe5a1c5c64d05f2 0x64c0c8824b0012 0x147c4a38adf0917 0x1d8e223850b0a26) (w 0x11aa592c97515bd 0x122c2354b278902 0x75c4a38adf08fa 0x111c51684af13fe))) (q (q (w 0x78408f86168917 0x12c426388d103c6 0xd1a594c6530aa6 0x6445218b2b87d2) (w 0x1142238adf039a 0x213c1a88b2a965b 0x21c596817f0382 0x140478243048e)) (q (w 0xc140e64b2d888e 0x19d44c74b2f82fe 0x11433ac36f066e 0x244c31c4b31888e) (w 0x2cbc56f81c11667 0x92c32987eb0b06 0xce41db850b0a42 0x1e9c3de8b3106ca))))) (q (q (q (q (w 0x2cb42d683450686 0x1143288643088e 0xd9446b83388fd7 0xb4c1a18675088e) (w 0x11422387eb0f02 0xd1c00283c085a7 0xd141de85ac8ceb 0xce41b286748fd7)) (q (w 0x24741df85ac965b 0x1fac59683330686 0x1141698513136a 0x16b2169c4470946) (w 0x2964597c3bf06d6 0xcfc1a1898f14b3 0x111c169837d066a 0x140438b2a9663))) (q (q (w 0x5fc569848e9657 0x16b41a287e112fe 0xedc28585211656 0xce44da84a906d6) (w 0x111c169837d1662 0xc04122884e9657 0x2b4c2478b290c7a 0x26d446a84a915be)) (q (w 0x160c223837d0672 0x2cca59ac6510ca6 0x11ac0c981910f7e 0x2cd40bf84c708fa) (w 0x14841e985830aa6 0xd1c1d9850b0ca6 0xdbc21280030086 0x2cc419c8b2b0c8e)))) (q (q (q (w 0x111c16984a906fa 0x122a0c9c6510c86 0x26d41d9850b0a42 0x25c4169c447066e) (w 0x64c5168003068e 0x1fac169898e8917 0xb4e0c98447068a 0x19d62238675131d)) (q (w 0x28b44ff84e71619 0x25fc33a8447066e 0x64c223848b05a6 0x142c29087e08917) (w 0x175233ac337076e 0x16240d6807312f6 0xe0c32687c1091e 0x19d419c8a330712))) (q (q (w 0xd1c2398ab10032 0x12c4328864312fe 0x64c2578a2d03ae 0xb4a00cc48b088e) (w 0x122c00c88850082 0x662238193095e 0x7b4560820100e5 0xdc31c84db03e6)) (q (w 0x6d4321885b0392 0xd4c1a78193095e 0x111c00c8a43030e 0xb4e1df898e806f) (w 0x18ec0cb82ff072d 0x3542fb83f30a86 0x1e142c186930106 0x258c28a8653131e)))))) (q (q (q (q (q (w 0x1ef401b85ad05a6 0xd0c1a98a430c8a 0x64c00c8335067e 0x2c9200cc4470ca2) (w 0x296451684af03ae 0x147422383330686 0x2bf201bc0190a3e 0x25fc1be8a2d0902)) (q (w 0x1fac01b8339165a 0x6428f851d088e 0x11ac0128762806f 0x28b40eb8adf0902) (w 0x16b2041c019088e 0x11ac4278025048e 0xdf449d80828327 0x6428f851d0672))) (q (q (w 0x1f044904083888e 0x5fc0c98aff0c9a 0x14ec5928555088e 0x1e04123863d0c76) (w 0xd0c32287a70b5a 0x144c041847f067e 0x64223851f006e 0x15544d540378ca6)) (q (w 0x29bc11f863d0c76 0x19342c284470a1a 0x257c125408388f2 0x111c285850d011e) (w 0x64c122883a8327 0xd0c4bf87fd0106 0x23c32287a70b5a 0xdc285850d0fd6)))) (q (q (q (w 0xde00c84470ca6 0x7142548b23095d 0x20e2238019006e 0x11fc521827b0a99) (w 0xdf4041851d0672 0x8fc4c28adf038a 0x20e2238019006e 0x11fc0c9c30111dd)) (q (w 0x92c4a3837d0672 0xc223851d0a3e 0x20c00c80370012 0x6422380831076) (w 0xce419f8a588107 0xdc00184af06fa 0x111c04189b50a26 0xb4c0e28b2485a7))) (q (q (w 0xdc041850d0a3e 0xce200cc4470032 0x27fa01bc4bb08f6 0x20e01b848f0666) (w 0x8fc28689b50a3e 0x7145168a9715be 0x6a400180450392 0x643a7844708e2)) (q (w 0x23c0cc85ac838b 0x29bc285850d039a 0x6640e642d38a3e 0x143404782410b5a) (w 0x148404143538a16 0x128c56f82d306a6 0x111c23881a903ae 0x20e0e280190e9e))))) (q (q (q (q (w 0xe260cb82ff0399 0x73417b874d0c7d 0x160c28a874f08e6 0x1efc31d86510ca6) (w 0x60c16983530712 0x111c00c8471038a 0x185c0aa811a8917 0xffc1fc80e3081e)) (q (w 0x1e6c44685f70aaa 0xef404686470c8a 0x6643b485ad165e 0x18ec3df848b03ce) (w 0x194c1d585830712 0x14841308263131e 0xb4c1a986510a2a 0x6422384710306))) (q (q (w 0x20c516835d038a 0x11e41c58a9685a7 0xf04293800508fe 0x70404183cb0a0e) (w 0x1d3c0d482d315be 0xd4e223801908e2 0x23c1c4c7870b59 0xd9453c83528717)) (q (w 0x26d4293847f0672 0x28b40e2838b0a1a 0xb4c56f81c30106 0x1d3c22384710352) (w 0x91c54b40838032 0xd4e2388389000a 0x70c1a980830a25 0x7141698adf0382)))) (q (q (q (w 0x1d3c22384710352 0xc0412540838032 0x22e20e2c183032e 0x216c03985d51582) (w 0x64238818706a6 0xb4e31c84cf088e 0x1cc2ea820d09c1 0xb4c1228a971562)) (q (w 0x14340e28639099e 0xcd41aa83590a4e 0x11c40d48473091e 0x161425880190e9e) (w 0x7740c186530c9a 0x12a41be84c703c6 0x20ea169c4470106 0x1d3c23f83390a3a))) (q (q (w 0x111c041837d0032 0xd4c0218b288713 0x191c1c482450c7a 0x142c0e283b7079a) (w 0xce428e88d5136a 0x16140c182d308fe 0x11c43a7864d098e 0x12bc1be84a90032)) (q (w 0x71632984470106 0x17dc14a80a5108d 0x2a5c010801701aa 0xb4e322863b08e2) (w 0x16b401c8043023d 0x234430b82d30332 0x18f41d983b70c8e 0x94c12b850b0f7e))))))) (q (q (q (q (q (q (w 0x2c4411f824104aa 0x23544da85210b06 0x2b4c01b865115be 0x194c0e2847908f6) (w 0x643a784710352 0x20c25484b1095e 0x90c4da41c5888e 0x6a4569803715be)) (q (w 0x12a400c874f08e2 0x8fe0e284470106 0x90e19a851d06fd 0x263c129c47f0671) (w 0x1d3c047850b0486 0x111c041837d0032 0x1a2a0e2c23f038a 0x14344da833908fe))) (q (q (w 0x12a41be823f038a 0x111c00c874f0106 0x20e14583ec8033 0x194a0e2c7a70b01) (w 0x10e211fc63d0aaa 0xfcc2ff424382a2 0xd5424742558d86 0xa2e150854c84af)) (q (w 0x27b2169c8af0671 0xd4e457843506aa 0x23c12743898872 0xea2127c2590a0e) (w 0x10c41c5c335066e 0x1592245c989116a 0xd7c39545438962 0xf941a887ce8c73)))) (q (q (q (w 0x1d361ab802a8ceb 0x18ec3df85391639 0x1da61d38ac08ec7 0x142c0438287150d) (w 0x1e1e4da83b307d2 0x19243f5c0190c9d 0x211e24284c48ffb 0x153242dc13712ed)) (q (w 0x297a4a3c3e506a2 0x10d24afc2270442 0xc8c1a94977879e 0x10e418f854d0a96) (w 0x89452f43538646 0x105c21a421f843e 0x37c350861d044b 0x1aaa4bdc1270ee6))) (q (q (w 0x19f43bd84b10fa2 0x155417085810ad2 0x1ab420b86af0c3a 0xc8c4bd49ed881e) (w 0x18ec47082f70d2e 0x25ee10f82fb05fa 0x10e42c088f10ef5 0x107435083390ac2)) (q (w 0x1a9c21a89ed083e 0x7c40da81bb030e 0x25ec09c861d03de 0xbdc34b83230402) (w 0x1aa42c4867b099e 0x23841a986ad12be 0x176c17d82fd0c76 0x10b434e421f843e))))) (q (q (q (q (w 0x257e2c1893486a7 0x16024bdc0df0fb1 0xc8c21c49ed8b06 0x228c57d823094b3) (w 0x2a1e06f82c68463 0x8cc558c55505c2 0x107413286af0c3a 0x296411883cf07a2)) (q (w 0x1a5c18d831f05f6 0x87c0c1818105ee 0x87e17e863b06a6 0x10d2132c0610d39) (w 0x1df210fc21f0646 0x25dc2a5431b89aa 0x2b4058865a8efb 0x2c61e789d0815b))) (q (q (w 0x87a01cc039009d 0x2cc056404f85f2 0x2ce2c3849a815b 0x259210fc585110d) (w 0x160c33e449b801a 0x16462c285908cfb 0x19da443c4251209 0x154c4ac4677884e)) (q (w 0x256621289c4920b 0x275a3b9c4270ee5 0x160c1714965826e 0x25de21589da85c7) (w 0x20524e2c4cd1589 0x155446848158b06 0x20a62ab882891a3 0x22324ebc58d1521)))) (q (q (q (w 0x5fc423488d8a76 0x23ae2c188ea908f 0x25aa4edc58313f5 0x161c2b3496b885a) (w 0x29662c284e493f7 0x227a215c42b12a5 0xc035489f8992 0x154c33b406980d2)) (q (w 0x19de2c4882880d7 0x2a9a414c58714d1 0x153c47549538b1a 0x2426269890891d7) (w 0x25aa4d7c425135d 0x161c49a496b899a 0x2a462c6876494d3 0x2a9e4da85270a19))) (q (q (w 0x27ea562c21d15d5 0x2c463628afd85ca 0x25f239fc4cb0e7d 0x19f24bec74f088e) (w 0xde41b74b1d85c2 0x1bec19e87229647 0x11ac521848e964b 0x2cae0b085d49653)) (q (w 0x2cb639184750e6d 0x12a425380450399 0x1140e881cc965f 0x131a598c7d1145a) (w 0x172a599c4a906fa 0x2cd6003800b001a 0x2cde38385170e15 0x19f259cc0850189)))))) (q (q (q (q (w 0xe6410f4b3b8822 0x2c0068172967b 0x340b64b3f800e 0x2d0e1e585249683) (w 0x2d162f783990ded 0x2d1e39885170e59 0x1bd431789590e49 0x2d2632687310e22)) (q (w 0x2d2e31984110e29 0x16425a6c3cf14c1 0xee42854b4f8822 0x2d4e1dc895a96a3) (w 0x16425aac0f70815 0xdac4cc4b5785ca 0x2d661aa854c9333 0x17525adc20d1389))) (q (q (w 0xfcc40a4b5d841a 0x205633e865087e7 0x190a5afc4cb0c91 0x643254b61867a) (w 0x15445b2c64f16c7 0x153c27e4b678a9e 0xa7c1518b3e96d3 0x2dae23c88ee8547)) (q (w 0x11602080451109 0x2bf25b6c5150929 0x226c3094b6f8a2e 0x122c2fe85ff0756) (w 0x1844183830307ca 0xd541d08afb0e72 0xce421685f7069e 0x10a430384150826)))) (q (q (w 0x2dc645686150c0a 0x6ec22584af0c19 0xcfc1dc8401036a 0xfb41f4805b1072) (w 0x18040a781310ba2 0xbf421c85fb0bfe 0x10b42fb83090606 0x181c20a84130672)) (q (w 0x2dc445686050852 0x2dc657e86009073 0x2a761eb80bf1539 0x1c005800d0bf1) (w 0x16e7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,1094503917570736158),(22,11677712430),(27,8892398125847945208020),(28,111611974123661),(34,1094495120404078731),(38,6715326495144419672203),(39,12953460790),(52,95668115996815),(53,562999986703556637),(56,1085497818096500936),(65,118210789040295),(86,716156463526002742),(88,134706416558269),(89,562985691509030944),(100,133604085973038),(110,9187573052624927908041),(116,1089990971021205705),(133,1089998118048161993),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(194,194621209362531),(199,10847144907794660253702),(201,9187523510829667803318),(206,819750800968704134),(207,1035923583082487942),(223,10994736874783114616842),(226,7895918102665745055854),(227,1062978718233223343),(230,837765199746654346),(257,117269494144196338226946082),(258,14832697501),(265,1427417854162601737376701989169079187713523746),(271,563012083009585200),(274,14698152093),(280,7822360836893427728552),(283,16616688732438838669006218255830958086),(285,282280554095039643588122443794),(286,11289920815357093109778),(287,102265185591326),(289,13960224927),(293,837769598330101906),(294,1089971177462849682),(295,134704335896755),(297,1121524415823773900),(298,9150422813659485626426),(299,1117024664621293736),(303,121508719665298),(306,819684822149750799),(318,837771247530205330),(319,9187573052624995147950),(321,70126220951342272520593582),(325,136904768495799),(337,1121521114201645228),(343,1121502422503882887),(345,136904701190297),(348,302090619030650835145106874395),(361,14228717728),(369,563016478237302816),(397,481917598943272974),(408,15638167753),(425,100061933912095),(432,269902967976462551764787347462),(433,12175328519691929477130),(436,9039481125597178724412),(442,38690238436167345779466269),(446,129207784546474),(447,74962367014719950362837190),(452,16443580576),(453,131955691233424),(459,8670987639222433071242),(471,12470512453668838203410),(474,118211795402899),(481,1090000317138518221),(494,4722884457306845331515),(504,136903493353653),(505,4612231017210057261081),(529,4243165518152532975642),(533,391830761847857166),(544,194620672491619),(545,194621209395299),(546,562985691509096496),(548,15705358563),(549,16242229475),(550,16242262243),(551,544971292731129894),(552,13282196226605859799080),(566,1121528813870399662),(571,14610325769466728251436),(579,1085494518957547689),(581,1121529364230242448),(582,9150670557827942711496),(586,4280162597888548659282),(589,98968060395688),(602,8855495625551522644155),(603,4722659247634971303953),(604,1121502420356202632),(607,71032730754029767500349595),(610,1085496168627437740),(636,37783322706010695080042525),(637,134704336044232),(639,36876591452328370083913778),(652,64079857652130375701569672),(653,995415927863967901),(670,123314861355260900778098742),(673,8744333220418295857212),(674,136905573933257),(693,3948026620171965292614),(711,14351864145614343323654),(712,563012083009683516),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,14499591230488700059682),(718,14647165183078376472610),(719,118479158076802384079274038),(720,3219811),(721,990912324880752787),(724,3186995),(726,711649014735487006),(727,136355885252797),(728,4612230989720387518496),(730,4722915988552020713566),(731,3318099),(732,3318105),(733,1035908187906162790),(734,1089951383434608754),(738,1085494518957547718),(739,1080944184179867760),(740,702641815480746012),(741,1116972981198831736),(742,136354072559711),(743,1053922586415644778),(747,391843406298734618),(748,136904768495785),(764,684627416971264024),(780,121510733349021),(795,508942495175229478),(796,1053910488633172043),(810,986399382491603098),(811,1121528814205984976),(813,819735405792378934),(815,837749804301860922),(816,12885680192),(817,80273610948686),(819,963869287847886934),(821,4722929499351238410332),(822,391845605254864921),(824,1085496718383546573),(826,128108541436114),(827,4612231017211802509404),(828,98967590600828),(830,563016481593065532),(833,8375353294700285845542),(836,133605092679827),(837,9150688574425945243852),(838,1121529913046376658),(839,4868357717036257187313826014961678),(841,116009685147786),(924,133605361377478),(925,864786795631353905),(926,15435964527),(927,544997684231815238),(928,14698561741),(929,131956831797359),(930,4058499894839557218321),(931,4722659247634904252433),(932,409860003831472150),(933,4722875425365424341009),(934,941344690761965702),(935,1094503917638443206),(936,4722911454161906434073),(937,508963937799643153),(938,8486484160886587252763),(939,4722897968105123438651),(940,4722915986902954598494),(941,136904768495777),(942,9150666051479267770566),(943,4058747597217511890986),(944,9039999100585275711690),(945,8892380082307343507486),(946,4722875425365424463904),(947,8855139778499468304443),(948,1085482419764977679),(949,118210788794503),(950,128657491705979),(951,136354878636151),(952,131956831281259),(953,409860003831472142),(954,1080993118353596618),(955,136351656632407),(956,136353804632183),(957,136354878374007),(958,136903493353632),(959,460566288716981280709896552462),(960,1094477525801844870),(961,119858445148206),(962,136355885252793),(963,1094498968695120058),(964,118211527385238),(965,36574359983911165934223398),(966,3468235601431167705102),(967,837771247731761298),(968,4722929468561154310176),(969,1044962122311065775),(970,12952387614),(971,7932820615056929751176),(972,16174882976),(973,119861130018911),(974,127008022716551),(975,119859250683962),(976,80273610948732),(977,864771402066083904),(978,14631485535),(979,14362591327),(980,36876591452328369479704631),(981,806211407535628314),(982,136353804157047),(983,136351656632398),(984,963875885588340800),(985,963870386419589150),(986,9150548936445525671993),(987,100063880601687),(988,4722929496602459209788),(989,1117010367815278650),(990,1117010365936230430),(991,1116992773750186014),(992,131951999442974),(993,4058639506978097152017),(994,100066228912182),(995,120410952876179),(996,1117025761380720704),(997,1116998272918937664),(998,1089988770453708864),(999,126458267320520),(1000,1094504467595583658),(1001,86870076629022),(1002,136352327803005),(1003,16175038669),(1004,4612167936026263920666),(1005,9187528005075795230806),(1006,131951596937240),(1007,136905506611381),(1008,71637378225854510466957447),(1009,95668115595310),(1010,1080992564033478686),(1011,126454441304094),(1012,128653464559646),(1013,1058472916629209118),(1014,85766269542459),(1015,136905439715529),(1016,8929061886975671803965),(1017,132506856513737),(1018,1053928081825734717),(1019,105560565874735),(1020,105564794118208),(1021,136350046027871),(1022,1058432781501906974),(1023,128655075172406),(1024,126458199400534),(1025,116560246309013),(1026,132505111175335),(1027,9150670557827942449320),(1028,131957099716711),(1029,133055269232743),(1030,8486340030308973068315),(1031,131957100232815),(1032,4685796233235572398658551666794634),(1033,129206173802669),(1034,74959230550247482564509726),(1035,562985691307573277),(1036,16107872413),(1037,3505174138770073845777),(1038,33249260316405307319509009),(1039,4501523500931586908186),(1040,37783433377478385054007338),(1041,37783396483988588099002448),(1042,7084382987553988771984),(1043,8486484158686758821927),(1044,4611978784841914384401),(1045,986406530055766216),(1046,36876591452328370553446455),(1047,4353949547791886106646),(1048,770176012574310414),(1049,118211795484822),(1050,1116979576859156510),(1051,9150639008432972570679),(1052,121506236194840),(1053,9187577560622870315190),(1054,9039481125597648617532),(1055,4501523500931586908202),(1056,36573806500493921026777110),(1057,5030567478077582940749641472770080),(1058,4612113896130075885600),(1059,1121528814071316649),(1060,797207507151290400),(1061,1116976274834137143),(1062,9150422825756194070571),(1063,8560329705972183711912),(1064,990912328639144095),(1065,4058747597217444741134),(1066,38690238463189493366611997),(1067,129207784136843),(1068,8744333220418295660604),(1069,3468235600881277681689),(1070,4722911454162376327200),(1071,38689795687281930933755921),(1072,4722659249284775673885),(1073,3505174140419945267229),(1074,38689795687284129957158959),(1075,4353949547791953354790),(1076,36876591447815424003498039),(1077,4169459582458711384078),(1078,4058747597217511890958),(1079,4353683833214512390169),(1080,4464643520833666670617),(1081,4353949547791953354774),(1082,990912328639144083),(1083,851250702679670816),(1084,133049028091982),(1085,4169392038360845123601),(1086,1080959577744744497),(1087,1080943079768596527),(1088,4722911481653858386011),(1089,9150449786876590481433),(1090,1094495120404332698),(1091,3948017612972643049501),(1092,129207314784410),(1093,14832853192),(1094,4722911482202070376473),(1095,129207314825421),(1096,1094495119531794579),(1097,7084252354570109820987),(1098,38690090871222506590363704),(1099,120410483556552),(1100,1121530463741853896),(1101,37783396492989188874395703),(1102,14765252759),(1103,563012083009781840),(1104,120960239001757),(1105,16174973137),(1106,120410617782426),(1107,8744333220418295857244),(1108,128107333427404),(1109,119858982019126),(1110,119856968753176),(1111,1679520),(1112,121510196510920),(1113,8154429270512010625174),(1114,136905439903956),(1115,14698545352),(1116,4169459582458442948622),(1117,38689795687284129889902609),(1118,9039481125597648486460),(1119,75264192136790347325603900),(1120,128657222615135),(1121,117657408626704),(1122,117659421892654),(1123,131955757547615),(1124,4353895502396998934550),(1125,427877702486589472),(1126,9187564044874373759177),(1127,7084382990303170453656),(1128,4722929492202801815581),(1129,133605361377430),(1130,133605831188693),(1131,1094498968963555482),(1132,4722659249284238778385),(1133,120410617389210),(1134,16712106153),(1135,6715263390866586460175),(1136,6715398548333900587023),(1137,391830761847865369),(1138,1094498968359362743),(1139,562985691509047322),(1140,355801414938869777),(1141,563016481593213022),(1142,3468402267056396263453),(1143,9187523510829667762350),(1144,127007620407462),(1145,1099011915513651410),(1146,3209999198797743497241),(1147,1053963273782313164),(1148,544971293066723360),(1149,7489941095562720534610),(1150,130307833176236),(1151,1085497268072095913),(1152,563012083009732682),(1153,1121528813870252208),(1154,562999985160208413),(1155,1085496168627806416),(1156,4501487493027436552234),(1157,36574175435380891769315345),(1158,3468253615829677219862),(1159,7933050323380293140618),(1160,5756068777307792465944),(1161,4722915986901679333423),(1162,133605092409491),(1163,1121529364297343187),(1164,1058466323184050376),(1165,9039481125597648617564),(1166,1062978719844090060),(1167,3468343687822224572433),(1168,4612235522460697346142),(1169,3357663223379967320081),(1170,1035923583082487945),(1171,4722915982504236924983),(1172,3357573150837261385745),(1173,1085494518957400233),(1174,14765629643),(1175,1121528814004502732),(1176,1085489020191482032),(1177,1094498968963268755),(1178,4722929497701635309627),(1179,136905574195431),(1180,8596759261230744305744),(1181,1679563),(1182,14228742344),(1183,1121530463809020113),(1184,38690238463189494776291388),(1185,118211594363063),(1186,4722929497701635309659),(1187,1121514518809747640),(1188,1040449725516931207),(1189,8375353294700285845574),(1190,4612230989718575357977),(1191,9187573055923731357870),(1192,9187559539076595622088),(1193,4169256924873861890073),(1194,1085495067505270953),(1195,3357699267022003896351),(1196,4612167953620597465117),(1197,14430126215),(1198,851282596369686674),(1199,4612231018860868517947),(1200,37783433278374451018612767),(1201,9003105606939157643476),(1202,409875396927135769),(1203,37782879889577884168896591),(1204,136904768659667),(1205,508950193568473105),(1206,3357699267020460384281),(1207,1941709),(1208,15906537672),(1209,36875705900513246224801823),(1210,136904701657257),(1211,391843406298734606),(1212,127008022913159),(1213,4612167936026263937053),(1214,8966176093294126874824),(1215,1044962122311319752),(1216,121510196502728),(1217,9187577560622870356153),(1218,1121523315976364201),(1219,1121529913046130869),(1220,136905439903965),(1221,4501415414540529909791),(1222,1058466873409683661),(1223,1117026313418997970),(1224,13758898335),(1225,1121529364297343197),(1226,4612235522460495888449),(1227,4353823445353052389407),(1228,1058466323049701515),(1229,4722659247085215547417),(1230,136905574023361),(1231,1099011913835552923),(1232,292188609947429304022713688143),(1233,3468402267055859392541),(1234,136905573802167),(1235,986403230916862106),(1236,355801964828901393),(1237,4722915982503632887863),(1238,770176012641493006),(1239,576525630670856271),(1240,36876185524866912287866959),(1241,680095222927187982),(1242,133605831123122),(1243,4612194984015730270287),(1244,1085496168627699916),(1245,1094495670428213395),(1246,4722915986902551871567),(1247,136905439977673),(1248,1121529914053157077),(1249,1035949424760160456),(1250,4722875446807444717585),(1251,120960977616923),(1252,9187523454194013306912),(1253,120960238985361),(1254,4722929468560415916061),(1255,819752450638798982),(1256,134706416484541),(1257,4722915988552020639799),(1258,136905372541043),(1259,4612194960923368357905),(1260,9187564044875917402320),(1261,4612231017210325770269),(1262,4722897968105995878459),(1263,968389381022212263),(1264,990912328639324365),(1265,596747854800369598433776795740),(1266,1085495067505336481),(1267,133605361377485),(1268,4722915986902954524751),(1269,4501275802401184669725),(1270,4612235524110300332126),(1271,8375371313497647243346),(1272,680108418677530674),(1273,7933045772491799584818),(1274,9150404751430072582169),(1275,38690238463189493366661149),(1276,118211594150041),(1277,4612235521359776063548),(1278,136904768495769),(1279,8966198612941531087050),(1280,1094503917571096746),(1281,7785075489943191248970),(1282,14430027799),(1283,8154384218563153469494),(1284,1089990971021230278),(1285,837769594638655542),(1286,4058639506978097152031),(1287,4722875425365692899360),(1288,75264192600716640523960494),(1289,1085494518957662409),(1290,75264192600716640523985070),(1291,7785075489943191248922),(1292,123615100291544634567647238),(1293,127008023060630),(1294,8966203116541158547657),(1295,132506990485703),(1296,132506990485680),(1297,118210788843673),(1298,133605092925590),(1299,127008022667399),(1300,1085495067505336465),(1301,9150679564477508780242),(1302,1094504467595583690),(1303,136904768413865),(1304,819750800968704151),(1305,1085496717980950733),(1306,127008023134409),(1307,74962366992199751793229870),(1308,8966104026352293486731),(1309,1058466873409224843),(1310,1058466873409495179),(1311,8670987649120252543115),(1312,1058470172011749515),(1313,127008761258150),(1314,833236304170287136),(1315,8966180598543021744346),(1316,127008022642823),(1317,968390481809039495),(1318,136904701305001),(1319,16175038676),(1320,7084346957107501006992),(1321,132505916833952),(1322,7785440296906305273947),(1323,16174973088),(1324,4612194985665400274992),(1325,13960282269),(1326,3357663238223441420305),(1327,819754099772031030),(1328,9187568551774012473544),(1329,3468280636877081550862),(1330,100063008055350),(1331,100067302621214),(1332,4612217503662865915963),(1333,1044962122311000233),(1334,601707171482019217629267410998),(1335,1121529913046163637),(1336,4612167953619255418909),(1337,36876185524866912287842330),(1338,409845160357371918),(1339,71633356313175553191927855),(1340,118210788909194),(1341,36876296263881447094837295),(1342,1121528813870399654),(1343,38688024570140332564652057),(1344,3505174140419878133785),(1345,3505174138220519301142),(1346,98416425255046),(1347,4501275802401721540637),(1348,8966135548799832473746),(1349,1094498968963571890),(1350,1094498968963571893),(1351,73450582456316567458594962),(1352,508942495779250208),(1353,74959009054183119290556448),(1354,3505174138220385083409),(1355,8523413684433464967302),(1356,4169392038360845066257),(1357,427872754617073686),(1358,7932816107608877383704),(1359,10671087680),(1360,1040449725651321031),(1361,127007620407335),(1362,6862837375892594237487),(1363,1117026313418735794),(1364,35667370430758767548620847),(1365,128107534688406),(1366,16712106041),(1367,8670987648569556943002),(1368,562982392370028573),(1369,4169459592354651783182),(1370,4722659249833927507985),(1371,1089990964712218714),(1372,4464539943539661078553),(1373,1121528814205796553),(1374,4612217505313207337019),(1375,711647911263723535),(1376,86871082655759),(1377,11678236718),(1378,1085495067773624465),(1379,3468343696068628963350),(1380,28412671594231251891118105),(1381,38690238422629056153649181),(1382,4612194960922563051549),(1383,837756402579128347),(1384,8855274911783164182555),(1385,1085496717980573866),(1386,981902378725728346),(1387,864777994169081871),(1388,131950053392449),(1389,8929034874177625145458),(1390,837768498281513018),(1391,810742502202261534),(1392,864790096045736000),(1393,1117026313418776754),(1394,1094503917571063974),(1395,1094503917638443174),(1396,995415378779332754),(1397,132506722140336),(1398,1053962723422060682),(1399,1089950282781990928),(1400,119860995817628),(1401,121510666248348),(1402,119860257620124),(1403,8633787863964255625246),(1404,7933045807683017572498),(1405,14228791441),(1406,4612235521359776063517),(1407,1085496717980590253),(1408,1058466873409249419),(1409,1310801),(1410,663585),(1411,4722875446807511826479),(1412,7896039716350438858782),(1413,995405479415865374),(1414,133605831123152),(1415,13960224913),(1416,56219552140102380426838045),(1417,1121528814205984944),(1418,1049465722005807314),(1419,7490215850328657715346),(1420,102814940921886),(1421,1085484072456257681),(1422,4612231017210392829981),(1423,990912328639144093),(1424,73148498570861901959028936),(1425,119860794843274),(1426,126452159406151),(1427,1121523315976249510),(1428,9150666051479267508390),(1429,869283249371987984),(1430,1117019159747502185),(1431,8707921672960638042284),(1432,73450951463264431780536494),(1433,1080993118353195178),(1434,1116991675178483832),(1435,1089988765688963158),(1436,6715326496793754263686),(1437,4612231017210325729309),(1438,4612194984014454849553),(1439,124806650757288),(1440,6641602578041531351174),(1441,134706416476340),(1442,1089950282312196177),(1443,1090003059340124272),(1444,8855491117550761377904),(1445,9150566931049000927325),(1446,75264672265609850461593800),(1447,4612194984015260254237),(1448,1099011914909573335),(1449,133605361377415),(1450,990912328102273181),(1451,4612194984015327404061),(1452,136903225057464),(1453,4722875446807444709393),(1454,5829819707764255350814),(1455,1035914783298019358),(1456,711625371812421662),(1457,1094501713648107550),(1458,1040418382992457758),(1459,1040418383730794526),(1460,4612217506962810355762),(1461,9187564043226314096814),(1462,9039422568905612976210),(1463,37783433413509929845137437),(1464,475414918878966902829678305304),(1465,810742502202212376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a5bac3db0251 0x2dde006800b000e 0x2de6006800702dd 0x3400580070cc5) (w 0x1bc40c6869c96f7 0x136426a871a96fb 0x2e0606f862896ff 0x213a5c1c1270ee6)) (q (w 0x15c0f84b8588f2 0x2e262af82c8970f 0x182a40fc55b103d 0x3ac5c048e391c6) (w 0x22c6458895a9703 0x181a5c5c5390e3d 0x11725c6c0ab0142 0x9ca22ec18d0a72))) (q (q (w 0x1a9a5c7c2390a6a 0xfa25c8c6970376 0x3ac30b4b938136 0x109c3214b9581c6) (w 0x38430f4427884a 0x18f405186b6972f 0x28c34f4b998bfe 0x3a5cdcb8d0bfa)) (q (w 0x1c2dd400f8016 0x2b6a2ddc00b001a 0x15c18d4adb801a 0x2e7e1a88738973b) (w 0x19d25d0c34f0e71 0xce446a873908c2 0xee420488a5173e 0x2e9621683929747)))) (q (q (q (w 0x216a5d3c0ab04e9 0x82c188485b81be 0xa4409f83129753 0xb1c01781be9757) (w 0x1840f841bf858a 0x15c0944bad89b6 0x1ea61d687a8975f 0x2ec629a853b0e0d)) (q (w 0x2ece2a583890a99 0x1cec3694bb5829a 0x2b64188473b90fe 0x13543794311888a) (w 0x914287487f89b6 0x2ede04383e8848b 0x2ee619e84d70721 0xff25ddc14d0871))) (q (q (w 0x15c0934bbd8ac2 0x15c3224bbf81d6 0x2f0e40085809783 0x63a5e2c36b095d) (w 0x219c00981bf02ea 0x1ada0bac8730472 0x2cdc41641bf8166 0x20b638585550e0e)) (q (w 0x14e45d884470e01 0x26f64de86ec90cf 0x262e16d85551315 0x2ca2c7c0e70b1d) (w 0x128c09a88070402 0x105c06d840b086a 0x155416480eb0dfa 0x2af259bc1b505b6))))) (q (q (q (q (w 0x11e42a44bc78996 0x201c5e387049793 0x1e9c403c7010302 0x128443384470a96) (w 0x1c1a5e5c69f0e06 0x6445934bcd907e 0xc4a5e7c447164f 0x11da5e8c2db0b0e)) (q (w 0x2eac30344778b3a 0xaac403459d8d3e 0x219c22384a11796 0x26ca403c69f0e06) (w 0x1bb406a814100b2 0x6cc45185e5079a 0x13bc27883a70362 0x6c43ac87048363))) (q (q (w 0x1e9c2ce88070cce 0x111c43381f70e02 0x1a7c286850f0942 0x1b2c16d85870aaa) (w 0x6c638181c10c8a 0x1c1459b89eb0c4d 0xb6c2aa8701178e 0x13c20d9c703036a)) (q (w 0x11ac59488a3006e 0x6cc22381fb03ee 0x147c29087a70e06 0x6ce32286cb0302) (w 0x201e2238bcf154d 0x1b2c2c385551785 0x7040d98667100e 0x6ce38181b10f4e)))) (q (q (q (w 0x147c3808bcf0ccd 0x6c40d987790a72 0x2f3438181c10d3e 0x1b2c16d85550d3e) (w 0x75c26241b1836a 0x115438287db1626 0x7061d384f08367 0x1e9c2c385551379)) (q (w 0x7dc0d948078d96 0x201c2bd87791042 0x1554286843d0892 0x1adc0d88491036a) (w 0x86410b86669043 0x27ea0d9c7050366 0x201c0d849b3881e 0x1e9c53448078d6e))) (q (q (w 0x1c044a081b2937b 0x201c3bc85390a3e 0x155434f88210a2a 0x124436582db0b0e) (w 0x6d45e686b70362 0x1b2c16d85550d3e 0x20f428641b18d6e 0x15543e884470962)) (q (w 0x26f20d9c2db0b0e 0x1c0c36581b31002 0x12a428a85428367 0x6cc3bc88671076) (w 0xb6c2c385550d3e 0x17020d9c7030d96 0x20b400984411432 0x1b742278873058e)))))) (q (q (q (q (q (w 0x2ec416d85550cca 0x1c243da87070472 0x5d2220c69f0d96 0xbc2ca85a50b4e) (w 0xb141638013014e 0x1b7411c827110e6 0x1c1c16d85550cca 0x29e40084551762)) (q (w 0x5d625d83650955 0x15343ed84cd0dd9 0x115422080a7051e 0x71434f86cb1002) (w 0x191436585870aaa 0x79c0d9869f1762 0x6ce26986ec814f 0x10e421a841d15f5))) (q (q (w 0x1c0429c89bc838b 0x6ce0d986cb0d3e 0x189a138c1350871 0x50409d85e5038a) (w 0x19145e88441826a 0x14544a087da889f 0xa3c3da854b0a9a 0x15540d98455089e)) (q (w 0x29c36582db0b0e 0x6ce3ed854c814f 0x29e35b81b1014d 0x6c628989b50781) (w 0x29a227c29317a1 0x270445140a78612 0x150e0ac84348953 0x37c31385a7882e)))) (q (q (q (w 0x201e2aa82c69003 0x1bf2410ca870c4d 0x152a400c0eb1002 0x2d3a416c51f0552) (w 0xbec053483d85c2 0x3ac11286fc814f 0x2bec21c494191ce 0xb6c2c3859c937b)) (q (w 0x16740aa88208b3b 0xb6c05382330aaa 0x167635b86450d96 0x191250cc26b0625) (w 0x8cc2aa88211282 0x191436582db014e 0xbec184859d0d6e 0x16762c5885c814f))) (q (q (w 0x208609282c10b01 0xc5a4a0c1550869 0xe9c21d4b378b1a 0x2a1e16c8a86969f) (w 0x2baa5e1c8430d95 0x29c3854bc78906 0x2f2e0a58434814f 0x2ca271c4cd09c5)) (q (w 0x9b41624bcd8416 0x161c52242c583da 0x27045754bd385b6 0x2f5638087050fb6) (w 0x2daa5ebc0a70615 0xd342284b6b888e 0x15321a6c45b08be 0x1554162445188fe))))) (q (q (q (q (w 0xe9c21c42c585b6 0x1c142f2814f08b7 0x11145ecc20b0412 0x1c2c3658bd70d0a) (w 0x2f6e3da86b7014e 0xce25eec3870671 0x2ed43034bdf96b2 0x2f64222828f0522)) (q (w 0x1a7c3658bd717b6 0x1adc38580a70d0a 0xb2c072858e976b 0x62c13681890b26) (w 0x56421c426d83e6 0x1a1426d86ec8b1f 0x1de43d3895e8b27 0x29c2c9870b0e12))) (q (q (w 0x6345ea495f8d6e 0x16140f781f30402 0x1bb25ebc69f0b02 0x15545eb8bdb80c2) (w 0xb741364bd78c8a 0x2f6c2aa82c905be 0x199437f86dd17ae 0x1e9c32288010d3e)) (q (w 0x170c221834c84db 0x81c5ea85990b82 0x199437f81f10402 0x8da103c53f09ea) (w 0x6dc0dc818b0312 0x17941d38b0e8313 0x16143828189040e 0x1bfc36e82350b02)))) (q (q (q (w 0x6dc2aa869f0cca 0x200440341898376 0xd6416941898312 0x152c4fe80d70a3a) (w 0x4ac04d8b9b0562 0x624170862702b2 0x257c13686451002 0x1adc3858bb50b26)) (q (w 0x23ba0c4c0a70d0a 0x14741be833908fe 0x14e443387011076 0x1e9c0c4418b8d3e) (w 0x6ec381818b17b6 0x1a144af826d036a 0x2ed42c986450e16 0x24d20c4c6b7014e))) (q (q (w 0x62e38585831762 0x62a0dbc43d16d1 0x24d4385418b8f4e 0x228a0dcc69f1762) (w 0x34c21a843907a2 0x26c5cd81350562 0x1c14400812b024e 0x2f6c38581b90b0a)) (q (w 0x164c34f818b0e12 0x207a0c5c6850c8a 0x169c400862705c2 0x624383818b0f36) (w 0x29c34f86b70c8a 0x2ed417e8bb50e16 0x6260a78438814f 0x1c142f2815714a5))))))) (q (q (q (q (q (q (w 0x2d3a0c5c20b0412 0xe9c4e541b9829e 0x8d65cd8644840f 0x152a11bc3a70bc9) (w 0x57c21a426d8562 0xb7e0a8843485bb 0x1c121a6c305014d 0xd7c5de4593979a)) (q (w 0x170618386448b33 0x170e0e881dd0955 0x13c427984c1125d 0x1e6e1cf8b1a8983) (w 0x200611482230ccd 0x201e05383050d09 0x1c1a433c09b0e91 0xe9427948ef8a52))) (q (q (w 0x11d458343a588f6 0x257e1528450925f 0x13c20dfc1bf0d95 0x57421c407180e2) (w 0xa6c1d3860714a7 0x161c41483130bca 0x1c2c5e6870505b6 0x201c38486cb0d6e)) (q (w 0x272e20b89ca9637 0x1bb45b4c0610ee5 0x2f56522854c976b 0x1c2a5ebc1570871) (w 0x12ec44b41bf837e 0xe9c27984f10906 0x6fc10082090bca 0x1b2c35b8bb50dfa)))) (q (q (q (w 0x19141a686851636 0x1c2c2c980a7060e 0xd3434286cb0d6e 0x19145ec80b2837f) (w 0xd3434281bb1316 0x1c2c36586b70dfa 0x2e721a6c1bf0e06 0x55c1db85e50316)) (q (w 0x189c20b84350812 0x6ec5c480db01be 0x1b2c35b870b05b6 0x29da0c5c1bf0e06) (w 0xe9c0d984f1087e 0x82c2f2828f0e0a 0x2cc41483130402 0xb6c2c385550e0e))) (q (q (w 0x2c6c36586b70e16 0x6ce0df870309aa 0x201c0d9818b0b81 0x24ca0c5c0a7069a) (w 0xc1c05341b3848e 0xd360ae8434837f 0x62c22081bf0c89 0x107452b418b8d96)) (q (w 0x1dc4404871a837f 0x164e1498312887f 0x170639384d30ded 0x1dc62a885530e1d) (w 0x1c4a403c2930c39 0x14cc39948098a9e 0x82442e48978a5a 0x24ce02b897690bb))))) (q (q (q (q (w 0x2d7a4c5c9770d4d 0x29de3f2864d0032 0x1c9a404c5531011 0x1892393c5510a9e) (w 0x643f34b1b85ca 0x14544fd4b5f8fd2 0x141c284883a976b 0x265e29d89968a13)) (q (w 0x2f660f081d91625 0x18fc0168ad70251 0x134c26486f497b7 0x1c5c2ac873497c3) (w 0x136437848099012 0x11ba5f2c4db17c7 0x15443574be78902 0x14ec29b86a497d3))) (q (q (w 0x16044898be297d7 0x996132863a9227 0x27d642589f50bf9 0x212e42588830c01) (w 0xf5c5cd80a50bed 0x2f8e0e18ad29107 0x177a5bcc00b16f1 0x21b2499c6991266)) (q (w 0x8a424d486d89b2 0xa4c3b242298446 0x1f0e10487c297db 0x2fbe26d84cf0de9) (w 0x12aa5f8c5d70d51 0x16c2ef4bf386d6 0x26bc3254bf58d92 0x2fe60308a7497ef)))) (q (q (q (w 0x2fee31782e50e61 0x2ff631780e10e21 0x1c1a1f5c34907d5 0x26bc3164bff8a9e) (w 0x18ec2c986509803 0x3016172867c9807 0x2aa2603cac112ed 0x37c2eb4c09867a)) (q (w 0x15ec2bb84fe9817 0x30365b2864889ff 0x303e37780e30c49 0x2ca608c5550e2d) (w 0x15842c0877303d2 0x187429786329827 0x2b5c3b986cc982b 0x153260bc6b10c7e))) (q (q (w 0x2ac3504c1988f2 0x1d945fd4c1b8dfa 0x3400747658626 0x96424d400f800e) (w 0x18cc1728736983b 0xc0028108983f 0x308e05987309843 0x309639885550d7d)) (q (w 0x3042613c0eb0d2d 0x21343944c118ac2 0x9a61348bac909b 0x1bda614c18d1759) (w 0xb642e94c2b8a52 0x2fb62c58bec985b 0x283a609c5871825 0x23bc3844c2f8b1a)))))) (q (q (q (q (q (w 0x14d43fe4897912e 0x147c2a547fd8a72 0x1c92618c2ab11df 0x1caa619c7310aa2) (w 0x1dc63b887170aba 0x30d639885530e21 0x30de37984b30de9 0x18ca175c2eb0ccd)) (q (w 0xa4c37c4807900e 0x1edc3854c398d3a 0x1c0429c869e8f6f 0x14cc38f4beb97d6) (w 0x1922405c80b0e02 0x171a61dc6510a56 0x30f60058007001a 0x140611c83ad0a01))) (q (q (w 0x16020d3c1a71249 0x147c2a449258f96 0x31062ad86b0987f 0x6b4621c1d116f1) (w 0x3429a85bc988b 0x16f652f80070016 0x297e32785350c75 0x311e29a85310d49)) (q (w 0x2e2e6238b8b0d55 0x1caa624c0ab04ed 0xd7c4b545578aae 0x190c5df85e29897) (w 0x31363bd8580977f 0x1a82627c221167d 0x1ca2628c7150a5e 0x18f2629c6c30abe)))) (q (q (q (w 0x193262ac64b0abe 0x29d43124b5d96ba 0x126c0d84c578c86 0x18cc4bd865098b3) (w 0x1af24bdc6c30e6e 0x37c4d44c5b8aaa 0x157c2a886c498bb 0x1ad418d86f298bf)) (q (w 0x1afc0dd872498c3 0x17cc10f85ec98c7 0x1dc42c04c658bd6 0x1abc297873698cf) (w 0x192c2a8865298d3 0x1ad4030863c98d7 0x194c10f864c98db 0x2a9655286be98df))) (q (q (w 0x31c637a820d0bc5 0x1e7a639c55b0c9d 0x30462c0879f9822 0x1ae263ac7fd0c75) (w 0x191a63bc61f14ea 0x26a263cc63d0ac2 0x31ee2f6864d15a2 0x31f656e85550cf1)) (q (w 0x31fe2ad85550e69 0x31fc362854f0d81 0x1a5c29786c29903 0x32162a985e69907) (w 0x17ca643c5530e19 0x14b437c4c85990a 0x322e1b581789913 0x1d225cecb9d0be1))))) (q (q (q (q (w 0x4e453a4c8d826a 0x15842ff4c8f80ae 0x14bc3974c918c12 0x14e43054c938d52) (w 0x158434b4c958bfa 0x2cfc62c4c978d42 0x184215400d801a 0x29ce2ae8a7298b3)) (q (w 0x326650081d71459 0x1bea64dc0570bb9 0x1bb25fcc63517f2 0x14dc3864c899912) (w 0x14b437e4c9d8dfa 0x14b43134c9f8e2a 0x16c2f34ca18c66 0x1c442f388b90dde))) (q (q (w 0x14b439748b997de 0x30dc2b44ca38e0a 0xf4404b4ca58df6 0x316a04bc117023a) (w 0x1d24377411798be 0x1cd208ecac70d6a 0x1caa2abc7270aae 0x2b3a393cc5f022e)) (q (w 0x316e094812500c2 0x12c0f1836f0959 0x119c1f7404b83aa 0x12b606d811e88cf) (w 0x329e35d852b0d85 0x32a605e80c302e5 0x1c7a655c7d90c49 0x1ca2656c5290a56)))) (q (q (q (w 0x14c4399497b92f6 0x32c629485f0995f 0x2efc3774cb38bde 0x6ec3954cb58d6a) (w 0x32bc3904cb78d8a 0x30ac37c4cad995a 0x32be298871c9857 0x32e637885310ded)) (q (w 0x17c265dc1cb095d 0x1c5a047458e8a 0x25e42e540078016 0x89c23e84c48017) (w 0xbd41934b4182fe 0x32f623c828a85eb 0x18a2012c025033d 0x1c2a0cfc90d0e92))) (q (q (w 0x16443884cbf8a9e 0x1c7429b87049983 0x18ac29b86269987 0x1c342958714998b) (w 0x33261d588ec998f 0x2a7239dc1e70e75 0x99c4414a9d816a 0x2ee62148bb89107)) (q (w 0x24222b5c4250ad5 0x14ec5d3455d8aba 0x2dd62be8b749213 0x11da3d4c5590f51) (w 0xcd45e3445388a6 0xb162bd82c488ef 0x1f0a0a9c1530389 0x50455a47c389b6)))))))) (q (q (q (q (q (q (q (w 0x2e9e0a08bae956b 0x14025d7c4d71811 0x136c0f745018ab2 0x2b1e2168ac6978f) (w 0x84a490c54f1241 0x109453942138b1a 0x1ea629d87a894e7 0x2eba42ec58b10b9)) (q (w 0x14ec2804baf8a6e 0x302645e88988a03 0x2de2665c01f07d9 0x14b42f84b7983ae) (w 0x2d843244ccd8bca 0x29c6538864696c3 0x333e35d833d0d69 0x17fa668c20d1679))) (q (q (w 0x193a669c6110ab6 0x1ada66ac6450a66 0xb8459d425584aa 0x2cee07186348d6f) (w 0x335e35c84110c3d 0x18c266cc13d0ba5 0x193c2f78713191e 0x244648885f6991f)) (q (w 0x336e32981370c69 0x337632681370c5d 0x3366488813719b1 0x164266fc3991771) (w 0x135c37a4ce199ae 0x160439ec73d0e3a 0x339626b86fa99c7 0x1d3621c874d01b1)))) (q (q (q (w 0x183a673c0570bd5 0x153c3984ce999ba 0x30d41068c8499d7 0x281619d8a0499db) (w 0x33be57a8ba10871 0x31ea678c3b90f9d 0x31ee09a815102c2 0x31ba679c3b90809)) (q (w 0x2d742ea86430732 0x29c430b4c6f8c96 0x1932538c63d0c96 0x1e241d44cf598de) (w 0x33e6030831a99ef 0xce2419c83315f5 0x22bc5504cfb946a 0x26c5634cfd87da))) (q (q (w 0x34061d587ce99ff 0x1bc2681c8d5131d 0x33943914d0589a6 0x1dfe3bf864a99cb) (w 0x244430b81430ba9 0x132c35d491199b2 0x31cc31e4cd98d7e 0x341e2ad86be98e7)) (q (w 0x34265ca8b810c8d 0x31ea685c0e314e5 0x5bc5994c7b82b2 0x343605e87c69667) (w 0x343e35a87570ddd 0x1b325e2c1c91789 0x1c42688c6b10ac2 0x7c2689c6bf0ac2))))) (q (q (q (q (w 0x2d6e5ad845788ae 0x5cc0be8171154d 0x345e182802c9a2b 0x346635d84d70d69) (w 0x1c2a682cd050e35 0x15546674bff97fe 0x135c3794b25964a 0x144a667cd0509a2)) (q (w 0x1bea682c08b011a 0x31b40308d1b8aaa 0x2f44694d1d847e 0x348618387a69a3f) (w 0x1752691ca4f14c1 0x1bba692c64d13ae 0x109e2138647085a 0xa6c3a34d27860e))) (q (q (w 0xfb41d88a4a9a53 0x10b43784a4b92b6 0x275c37d4d2b8c92 0x10b43478c650d6a) (w 0x33d4560873b0cc2 0x4d41ca8afb05f2 0x1f8c19b88af0862 0x319609f86048d1f)) (q (w 0x292c20a83050d1d 0x1bd2347cd210186 0x1a3a67ac64d085a 0x1812347c30705fe) (w 0x1f5a696c5f7085a 0x34840618a4b082a 0x218c31a468f8d1e 0x223c52547d78d8a)))) (q (q (q (w 0xd9425f48638772 0x218c2258a4b1112 0xbfc69080c30d1e 0x21f446544bf860a) (w 0x34844bc84be8d1f 0x109437844bf884e 0xc1c25f48638e1a 0x1c4421286f4897f)) (q (w 0x34be21285e69197 0x2ade43c8425156d 0x2c462bc8b110c3d 0x144a698c7ed13f5) (w 0xee41f483b9050e 0x16b421686629a67 0x194c21686fa8b5b 0x2c466988b109a6b))) (q (q (w 0x12ac28789470d15 0x104c19c82870502 0x5cc1b58045080a 0x1124447868907d2) (w 0x12fc69083b91a66 0x1a2628e8898808b 0xc4c43d8c2d0bb9 0x1160228d268d17)) (q (w 0x1e9c68684bf0b59 0xd9c2024c2d884e 0x34ce21686f69a63 0x34de325842d0de5) (w 0x34da699cd330c9d 0xec43e748239046 0x1fec3f78a611a73 0x34ac21883951046)))))) (q (q (q (q (q (w 0x1e9c411cd3519ea 0x2db42a54d3b808a 0x34dc0228d330502 0x15cc2b14b6d9a56) (w 0xeac5b64d3d8af2 0xce44c486751556 0x19dc3fd8413082a 0x1146998d3b081e)) (q (w 0x1e9c67a8d351a6e 0xdac2258a3e96db 0x28fe6168b6d008a 0x28fa588c5791621) (w 0x112c5b6836b0eea 0x342022cc2d008a 0x11421343cd879a 0x1be455c8604808b))) (q (q (w 0x1fbc1d44a3f8852 0x1a2e2b9868a9573 0x102a022c3070089 0x12521b3c367020a) (w 0xc6c31e44958756 0x143c28a8b1096db 0xbe41f48661050e 0x109c69082ff0772)) (q (w 0x200c1464c2d9a6a 0xbe458886609007 0x34cc4df87fb0a2e 0x105419c8045185a) (w 0x34d420784170826 0x30b617f84270862 0x34ee35a84250d71 0x34fe38b84250df5)))) (q (q (q (w 0x228a616c3071859 0xe8469084271a72 0x1161838045185a 0x10b4638831b0d69) (w 0x2b0469b8cf518de 0x21d61dd8874985b 0x18f21b3c3670b5a 0xb6c637c6b5085a)) (q (w 0x34c669888f698e3 0x34da270c20b09c1 0x34cc3fd8cf50cee 0x27be4f787749a73) (w 0xeac20085171a72 0xcfc39c83e51a66 0x10542098d350672 0x15f43fd8431081e))) (q (q (w 0xc1c69080450af2 0x11fc39c89889a73 0x10542098339067e 0x34840228d390862) (w 0x34be69785e29a73 0x18a2693cd391a4d 0x205c69cc625084a 0x350e55b89fa9a83)) (q (w 0xcfc6a2c08308dd 0x104c19c8d4788f6 0xc1c2138431082a 0x34860228d211a4e) (w 0x10b62f1842d0ba9 0x349e47b836b0809 0x104c1d88d0d0b5a 0xe6c3d384270672))))) (q (q (q (q (w 0x352669084bf0742 0xc6a6a5c1350165 0x34c41d88afb1582 0x82c21387a71a6e) (w 0x25bc05c8cf69a9b 0x3d457d84ab02c6 0x101420583b10082 0x34342d68d4d06d6)) (q (w 0x12fc21387a71a42 0xbe43308d4919ea 0xc143f182ff18de 0xd546a240f5886a) (w 0x10542098339067e 0x1143d3842701ea 0x18ea022c3071a42 0x1d7207ac04506a6))) (q (q (w 0x1e9c1998367068a 0xd9e44a8d2a86a7 0x2b0a25fc9e111ed 0x275c3308c2d05f6) (w 0x2bec21688a319ea 0xadc3d384bf0762 0x10c421a8d35026a 0xcfc1aa84688ebb)) (q (w 0x228c3d383530672 0xd4c49c848a86a7 0x15fc2b984b31046 0x33d42268d37072a) (w 0x12fc1d88afb1146 0x1d7463784310f4e 0x2142d643539a6a 0xfa4245c4091a4e)))) (q (q (q (w 0xe6c45183b112b6 0x223c245475d8f4e 0x122e3d3895b07d2 0xa4c696815f0cc1) (w 0x21aa411c0f5052a 0x71c0da87e31582 0x15fc1bc896f0956 0x11bc1b3442d885a)) (q (w 0x292c1aa834f0d26 0x28f42d6842d0672 0x145c411889b18de 0x34cc2be85730ff6) (w 0x1d7467a843501ea 0xec457d83bb0756 0x10c43d383530916 0x19845418d2c885b))) (q (q (w 0x5640aa809b0472 0xb440838a4918de 0x2984255804102de 0x1fbc1bc896f1112) (w 0xec457d842d1572 0x10d43ae848b0776 0x10c407a8d330f4e 0x26c5c7416f86a6)) (q (w 0x5be0b78d3485a3 0x2e3a1a9c89519e9 0x5bc213442d8142 0xee425f843082df) (w 0x1f8e3d3816f0ebb 0x122a11ac8830469 0x1e9c3f1816f0772 0x12cc69e416f884e))))))) (q (q (q (q (q (q (w 0x26fc2a58cf50a2a 0x103c21c88230ff6 0x122e1478d3502de 0x103c3f9867719e9) (w 0x1f8e69a8d3702de 0x5bc20a86751371 0x103c33b8cf5092a 0x34ac0b78d350a2e)) (q (w 0x104c19c87e31a6e 0x31ba24ac16f082a 0x80411784450602 0xad40c1805100e6) (w 0x114190866102c6 0x5bc69a8417082a 0x33406280030036 0xeec69e85150a96))) (q (q (w 0x2aac1ac84890966 0x22d467a847f0cea 0x10e424a87fb137e 0x34d4699840f008a) (w 0x104c19c8d370916 0x1dd200dc16f082a 0x1534200847f0896 0x208c3fd89bf128e)) (q (w 0x104c20a83390872 0x146147801b02de 0x20140fc80170339 0x11ec279846f06b6) (w 0xeac20089ef002f 0x15e42be833f07ca 0x278c1f24073808a 0x129a0cec5790ae6)))) (q (q (q (w 0x15cc0ce8401114e 0x34d428b840f0af2 0x5bc20a84130672 0x1cc695844b06a6) (w 0x105419c857d0ae6 0x145c028801b0826 0x146699816f1a6a 0x19d422584010ee9)) (q (w 0x1fec4df88b508fe 0x104c20a833900a2 0x2be200dc01b02de 0x263c0438947019a) (w 0x33bc1f480451516 0xee420984150672 0x1112028c16f082e 0x26643fd8c6f1046))) (q (q (w 0x2be42d680cd0a9a 0xc8c4428661010a 0x287c279849f0402 0x2d4c69a83e9008a) (w 0x112420b8cef173e 0xce439c833f00a2 0xee40b78413082a 0x31c44fd40738036)) (q (w 0x2b0c17d86610602 0xa3c28a8a9b031a 0x1cfc3fd89470a8e 0x14421e807319ea) (w 0xfa404d840f0af2 0xcec5cf8d3501ea 0xce439c833f1a56 0xee40b78413082a))))) (q (q (q (q (w 0x8c4193401b8036 0xbec0c0818304be 0x20e4330851901b2 0x105c14782950526) (w 0x105419c8357085e 0x1f8c69940518826 0x5bc2bc857d13de 0x34d428b83e50756)) (q (w 0x145c02883671a66 0xf943fd83bb0802 0x34cc2be85730fde 0x228c67a8d3501ea) (w 0x104c20a8339069e 0xce2028c01b02de 0x105400d80511742 0x6e3d3816f0826))) (q (q (w 0x23544c789810ee9 0x1ce5a6889880a3 0x2bca07ac4b31235 0x6c213416f82aa) (w 0x102c097c12f0037 0xb9418186c4833b 0x1742117c01b0fda 0x51440b4231828e)) (q (w 0x12cc212870e84bf 0x6a1a9c8cb186e 0x90c00d435b85fa 0x1145dd89f48487) (w 0xd9e12186610036 0x18bc2e98a990be9 0xfa40968408884f 0x52c6a044458036)))) (q (q (q (w 0x4d46a04489826a 0x22ac149843914b6 0x90c33085cd008a 0x23da245c8b71a7e) (w 0x28fa24ac337076e 0x2a0435a4519842a 0x19de21486fa8b5b 0x1cfe0a281490ba5)) (q (w 0x4d40a7887b0be5 0x11435782930036 0x5344fa88168f4f 0x1f8e00d8045026a) (w 0x24523fdc3090035 0x8c42fa48058176 0x17cc57e85d28463 0x2cca411c57915de))) (q (q (w 0xc0c053486b82f6 0x220e181801a90f7 0x6c19f813107d9 0xc2440d8782911f) (w 0x6c0a78d2f026a 0x1bdc21287129037 0x198440d8438884b 0x17c21b3c3670486)) (q (w 0x4c4555481b9046 0xc2434748238036 0x5344fa814f026a 0x208c48380450036) (w 0x122c21882430cc2 0x1dd442484f28d1f 0xfa446984010896 0x4d42b988230262)))))) (q (q (q (q (q (w 0x198400d814d13ea 0x10c444780450486 0x90e1b3868f0916 0x21aa1b3c34107cd) (w 0x3fc51d448b82e6 0x90e12184388d1f 0x189233bc6770e15 0x1812411c6270852)) (q (w 0x10a4104869d152a 0xc0c18480a7118a 0x53c0a888c30cc2 0x90c00d8045029a) (w 0x1f8c21342438872 0x21ae4fa8316884f 0x151a44acaa10e71 0x10a434e489b976a))) (q (q (w 0x181a453c0450d3e 0x16b245bc6050852 0x229c02280a70852 0x208c45b83030b5b) (w 0x198409a88169237 0x186a49cc01b02a2 0x186e2b985d30e8e 0x24e42f987470d29)) (q (w 0x52c09a85730c36 0x6c0a88661029e 0x187428a89f68c37 0xa3c148854b0d5e) (w 0x15e42b987fb0c36 0x20e420786610296 0x90c00d814d02a2 0x2d5c3624243808a)))) (q (q (q (w 0x186e30f86bd0d7e 0x211a121c2430861 0x2e1423c846b0346 0x90e12184388d2b) (w 0x34ea3fdc57915f9 0xbf418186611502 0x34e41e489f9115a 0x1e9400d82050672)) (q (w 0x90c1c080451156 0x218c5518a9a908f 0x1e943c4809b1082 0x11445582950486) (w 0xa541848782852b 0x211c1a78a23115a 0x173412187a50036 0x232c1a984de852b))) (q (q (w 0x1f3c2a3893708e6 0xce469f83c9079e 0xe041ca857f0ae6 0x137e3d282950486) (w 0x145469f83530ac5 0x137c1d083550a8e 0x15e42b9840f052a 0x53421a42958486)) (q (w 0x1f3a26fc01b06a7 0x1e0e4e0857f8766 0x11e429182b50a99 0x1222420c93712ea) (w 0x10d40a886610522 0xa5426f88ad0036 0xa5669f80451156 0x242a244c2df0035))))) (q (q (q (q (w 0x3f42e348478292 0x81421a40f981f2 0x218e44e83e881fb 0x10bc45183b1097d) (w 0x18ba485c2950486 0x6c0a5890b0fc6 0xee444584be8fc7 0x12fe14a82431742)) (q (w 0xe84485c88b0869 0x1fec31749398486 0x10d44f0c40f082e 0x12fc49c872f168e) (w 0x11123f1c7e3052a 0x228c49c888b0762 0x90c3f187310742 0xd3c1f247e3852a))) (q (q (w 0x6c3f18a9e93c7 0x1144fa84268fc7 0x6c0a7814d0296 0x206a213c7e309ba) (w 0x288c41c89f51532 0x105c4458afb069e 0x6c022840f0826 0x12fc3f182950486)) (q (w 0x6c54f8427086a 0x8bc5118a92884f 0x18d41a785f3028e 0x104c20b888b15f6) (w 0x1abc14a82430036 0x1cdc3d38435008a 0x6c54f87e3084e 0x222c5d087ee845f)))) (q (q (q (w 0x210419c44278486 0x4b4203893b0752 0x90c02287cf07d2 0x10d40a7848909be) (w 0x10d2203c01b084e 0xec419c8379033a 0x113412187ef080e 0x8bc14a84270eba)) (q (w 0x231c5ab8a9e833b 0x230433b84131146 0x103c20b819d1046 0x8be12182950036) (w 0x19840a5814d1235 0x8bc00d8489086a 0x2945c7419d833a 0xa564458494845f))) (q (q (w 0x1f3a203c1350449 0x2c4455b84bf91e6 0x228c10283c9079e 0x90c207819d0742) (w 0x12fa3aec7a51a7e 0x2bd421083c9079e 0x90c1c0842f033a 0x211c69744bf8f4a)) (q (w 0x90c25f82050746 0xb6c3ae88cb1a86 0x34ec69f840f0af2 0x173600d85cd153e) (w 0x230c39f8519014d 0x228c57d8ba1118e 0x20e412180451116 0x278228cc4170826))))))))) (q (q (q (q (q (q (q (q (w 0x228c3978731168e 0x208a3aec2430826 0x1cfc34545ad8b5a 0x20e41218afb0eba) (w 0x104c20b804513ea 0x2a7c41c85cd0a32 0xb6c44d45198036 0xd6c102866106aa)) (q (w 0x90c2078579097e 0xf244f9435b9a7e 0x8e41c48339155a 0xd6c212898901d2) (w 0x15f43d288ab1a76 0x90c1c0842f008a 0x198428a87fa86b7 0xd5400d82fd0a8e))) (q (q (w 0x19dc411888b0486 0x14641ad8417084e 0xa443c8435b881e 0x122421a8661026a) (w 0x34fc45688ab1a76 0xe261ad80450ae6 0xce2212cbcb0035 0x223c09784279112)) (q (w 0x2112097c3b1033a 0x67609a804513ea 0x27d40ce88170c3d 0x6c0a58135008a) (w 0x6c09a814b0fae 0xd6c21a804513ea 0x10d20cec01b153e 0x97a25fc3b9088a)))) (q (q (q (w 0x6c17e86610522 0x12fc2128823114e 0xd6c25f8677116e 0xec4691425f8712) (w 0x10d43f78445025e 0x52c2d6412f8486 0x4bc24484350cc2 0x97c09788b70036)) (q (w 0xc0c1ad8389033a 0x2964354412f8036 0xf244fc419d8d5e 0x53412188a3086a) (w 0xecc169425f8036 0x53412189f90f12 0xb4e00d87a5016a 0x3a445788330751))) (q (q (w 0x1e9405a825f05a6 0x6c097814d0486 0xb4e26f812e84bf 0x2d416987891115) (w 0xb4e09782430036 0x24e21adc1470629 0x230a1c4c01b029a 0x105c57d882306b6)) (q (w 0x90c2b984350826 0x1ad433b82db029a 0x82c02280a70852 0xe244638309118a) (w 0x198412f82d3025e 0x26200dc01b05fa 0x11606880d704b6 0x8c200dc8830035))))) (q (q (q (q (w 0x14bc353412f8e7e 0x90e00d89d28463 0x1a6212fc01b0b01 0x14bc4f642d39096) (w 0x16242c1873086b7 0x1bec53987168713 0x2cec38b44258e56 0xdb61bd836c8853)) (q (w 0x11165f084cd0e49 0x1b0a187c7ed061d 0xc3e18786970b3a 0x17d2244ccc10e1d) (w 0x824187873f028e 0x6ec5e3430f93ea 0x1b144ac861e897f 0x18f435c86b50d7a))) (q (q (w 0x1096214842489bf 0x1b34368883d0db1 0x67a28cc6d30c42 0x20f4326419f8036) (w 0x15ce323864b0c2e 0x1ad435e88870c3d 0xc4a2bcc63d0d72 0x2e54539457d93ea)) (q (w 0x160c2c2872e8b5b 0x50409d85d28b9b 0x182425988d08cc3 0x15cc09b8ce90c1a) (w 0x1a2e539862c8cef 0x179a39fcccf1899 0x6c3ab812900b2 0x191c5fb86428ebb)))) (q (q (q (w 0x6c3ae8d0e8f4b 0x1f5e00d89728f4f 0x17fc2ee80a1123d 0x6c09a815502ae) (w 0x1fee29789ae8fc7 0x1bc240dcc3b0f49 0x331a411c6f90a56 0x333c40d87a70e92)) (q (w 0x120c23d809b0faa 0x55c48382051556 0x1e9e09a842f02b2 0x2aac32988670e2d) (w 0x241c09a87a7040a 0x1e9e20e88a30872 0x15f240dc3ab0fad 0x14e4367457d85b6))) (q (q (w 0x6c4d848398d32 0x1a84493870c908b 0x212e6288580908f 0x1b32433c539135d) (w 0x30a438d48838166 0x3292447c64b0d4e 0x1c5a453c6c905b6 0x1462441c2011106)) (q (w 0x4ec31448ab840a 0x4dc31f48ad8c8e 0x17d245bc6210c02 0x19dc2b988c1827e) (w 0x1be41ad869c9187 0xd6e00d887f0df6 0x1602462c01b1345 0x10a453948c7982a)))))) (q (q (q (q (q (w 0x173442548cb8e2e 0x6c55e491b8036 0x1b3416d84889273 0x8c611887288913) (w 0xae4539493b85f2 0xd6c01642b986be 0xadc3cf83070612 0x33243e7435b8036)) (q (w 0x1e0c45189d912e7 0x103c579862506b6 0x1e621adc01b0dde 0x25124d1c2050296) (w 0x235421049458036 0x27865238447070e 0x2f9437885391289 0xc2434e802d13c2))) (q (q (w 0x1b242c3835b060e 0x1bec37789a305fa 0x30544d7435b8036 0x25124f7c35f118a) (w 0x27bc39486a70a5e 0x1f0c2e949ef860e 0x27ce1af81bb118a 0x212a4f7c40f13dd)) (q (w 0xadc3cf89ef060e 0x23b431649ef8036 0x18824f9c01b13e6 0x27cc511c6d11a16) (w 0x179c0dd87c293e7 0xeac4f9870f0d9a 0x2bc44ec814f0f9e 0x103c4f787831146)))) (q (q (q (w 0xc24016887f06b6 0x1b324f7c01b15e6 0x103c4f785871446 0x10a42cc49ef86b6) (w 0x103c4f7872b0e2e 0xbf44d1801b06b6 0x13c42428a5086b7 0xdec338848d0956)) (q (w 0x1084217814f12de 0x27843e783c915e2 0x166617e830915e6 0x1aa1adc35b1346) (w 0x2e41f489ef8756 0x1be461c829b0c0a 0x11e4680806a93e7 0x2f4414789f30a9a))) (q (q (w 0x1f6456149f38276 0x1bcc4f986c905f6 0x1bbc3218625181e 0x4ec22749f38df6) (w 0x192c31687290d4e 0x2e0a511c3050b5a 0x192c31680610276 0x17aa51dc01b0b5a)) (q (w 0x8743b188451352 0x1f3c27889450756 0x241c09a896f199e 0x228c578842113b2) (w 0xb45118783060a 0xadc3cf85871476 0x2e542078af313e6 0x1b423b1c01b06b6))))) (q (q (q (q (w 0x2e543b1884594e6 0x103c1ad8af313e6 0x6c2c3884a8ec7 0x288e5c087d8920f) (w 0x1084441896f09e1 0xc1448387831146 0x134c09d8a23005a 0x191c38786cd0c52)) (q (w 0x27cc15b879f0ec6 0x1d8e00d835b15e6 0x1ca42c1893b1289 0x285c3e748838b5a) (w 0x1e0c45189d9120f 0xadc3cf8b951106 0x21fc2078af313e6 0xd6c3b182fb1586))) (q (q (w 0x288c31448838036 0x2b0c44186470e1e 0x1d8e1ad876305f6 0x27cc3b188cb0e55) (w 0x1d8e579835b081e 0x152c59f829f0615 0x140c0e8832303ee 0x129c25584f1090a)) (q (w 0x25bc1bd8671091a 0xf245788421085e 0x2bcc3b189e10f9e 0x1e9a217c35b056e) (w 0x2efc5614763856e 0x18145d5869d060a 0x1e6409a815502ae 0x1b2410282db0b0e)))) (q (q (q (w 0x6c37d86ef0c86 0x15f62c3857c8f4f 0x153410c851f0569 0x15f424184770a8e) (w 0x4d41828155040a 0x220e05087488afb 0x15f431f86010d32 0x8143cc8155026a)) (q (w 0x14e43ae457d860a 0x1a842c384d70142 0x191c366870d0c12 0x4d450e83050afa) (w 0x8143cc815702aa 0x2da441485d48afb 0x1d745b4863e8ebb 0xb6c2c38ab48ebb))) (q (q (w 0x1d7432386cd0bce 0x55c09a857d1586 0x17ca2bec2050f32 0x1c5c329875d94ba) (w 0x55c09a87a70afa 0xd6c3b182050f32 0x8143cc8159085e 0x147c49b435b885e)) (q (w 0x1bec4338722885f 0x11840578a888afb 0x1b423b1c3e507d2 0x1e923d3c6c909a6) (w 0x20a6324863b0a72 0x143a433c1bb1419 0xadc60847ab8f56 0x24c61c089309197))))))) (q (q (q (q (q (q (w 0x24ee36484d70d9d 0x27ce37784d70e19 0x123251fc43d1a05 0x24c2246c381070e) (w 0x2cfa539c37b0b86 0x89c110832511de 0x89e1c38931094e 0xc96002808707d5)) (q (w 0x1a821f5c3c90ec5 0x23be2c087638a72 0x1e3a540c485145d 0x143c4d2854b064a) (w 0x2512192c3c9079e 0x1602541c35b0b9a 0x1a72549c01b0b9a 0x190c37c852f060e))) (q (q (w 0x259e00d8966952b 0xf9420e841f1541 0x23441d58c151533 0x324c11884b312ce) (w 0xc1c54dc5cd081e 0x2a7e1ad8a83152a 0x107c4b383ab19f5 0x2a7c2b9864b083a)) (q (w 0xd6c2078a83152a 0x173420788a69507 0x107c40d8cfa952b 0x28ec68b4a9f883a) (w 0x103c54f801b081e 0x211409082b70f3e 0x3ac4a28a951536 0xadc3cf840f1506)))) (q (q (q (w 0x1b3a422c35b0b9a 0x30ea541c6d70a56 0x2a4c3bd83070fae 0x112446a898f0756) (w 0xadc3cf840f108a 0xd6c207848906b6 0x2f8422286f2908b 0x2a562e688ca888b)) (q (w 0x8c254dc01b088a 0x211254fcc930b22 0x1eba422c35b088a 0x12cc15c4aa385f2) (w 0xbe454f8c930462 0x1e7c2078a9b1546 0x21141ad8445056e 0xae417c891a8573))) (q (q (w 0xadc3cf8445108a 0xeac47d42b986b6 0x23544c78775108b 0x6c207873d088e) (w 0x28ac52a89fe91f7 0xd6c54a491b8036 0x33243154a558036 0x103c57989e10f9e)) (q (w 0xae447d8a550a56 0x27fa54ac01b06b6 0x1c745158845908a 0x33ea54dc01b081e) (w 0x211600d840f108a 0x19a437087190425 0x2114102834b0d9e 0x2a6c15b879f081e))))) (q (q (q (q (w 0x14ac54a841d083e 0xd6c15c88fb14aa 0x60c1448aa68427 0xcfc2638a4307da) (w 0x814334ca47088e 0x84c16d87cb0d9e 0x29542958a95083e 0x84e1ad82b911f6)) (q (w 0x2bcc4f089730c65 0x6c10982b9081e 0x206c07587aa8e33 0x159c20782db0a2a) (w 0xc1c32882db081e 0x107420f88450ef6 0x295410986d70e32 0x173415b879f11f6))) (q (q (w 0x2512109c2b906b6 0xd6c2e689e10e7a 0x5fc51847198572 0x14452182fb19fa) (w 0x10745238447098e 0x338c3d5c159083e 0xae415b879f0e32 0xd6c2e6821305f2)) (q (w 0x1eac4f047198036 0x1eac3bd87188f57 0x84c15c835b05f2 0x6c4f486ee8427) (w 0x1c3442c8a468e33 0x103c16d87190a56 0x1c442e682b70f3e 0xbe43d547198e2a)))) (q (q (q (w 0x1bbc26688ca9037 0x84c1ad87110b9a 0x206c386852b0036 0x84c38a87190d9a) (w 0x151a109c35b0572 0xae620e841f04a6 0x1c661ad84451289 0x1c6406e820513c1)) (q (w 0x151421c47198426 0x1e422a2c8990296 0x206e147835504e2 0xadc3cf871919c5) (w 0x1bca38cc01b06b6 0x342c31748459956 0x4d45d948598e4a 0x82c18880b3051e))) (q (q (w 0x232e16d884510b2 0x38c31685910c5d 0x278445582db1196 0x28422c8c40f15e6) (w 0x33ec23f833f0a06 0x107420f82b9040a 0xd6c184802d0b22 0x229a2c8c01b0426)) (q (w 0x2bc2453c2b70f3e 0x1e4409a88c307d6 0xadc2a58547051e 0x28ec0168305117a) (w 0x278445582db114e 0xadc3cf840f15e6 0x6c2c8821306b6 0xcfc281846887d7)))))) (q (q (q (q (q (w 0x81467d859188fe 0x1074453c41f0572 0xfae10983eb1157 0x230e37885390d39) (w 0x232e38d85390d4d 0x30222a2c8bd0a89 0xadc3cf840f15e6 0x84c1f5835b11f7)) (q (w 0xd6c3cf840f0a8a 0x151615b83eb0426 0xc1c2a282db1071 0x9f22a2c3eb0e32) (w 0x251c289827d810e 0x206c2a349e987d2 0x241a40dc8bd0a96 0x1e7c2078af3172a))) (q (q (w 0x206a483c01b056e 0x10e240dc205081e 0x2aac1aa809b191a 0x206c31f88bf1423) (w 0x1e7c2078907040a 0x151410983eb056e 0x153450b89429037 0x14e410286991422)) (q (w 0x18fc367862101d6 0x151440d82db05c2 0x84c15b879f081e 0xfae00d83eb0e32) (w 0x15162c285870da5 0xa0a1f5c35b07d6 0x11fc19f8b590a06 0x2bcc1928af08507)))) (q (q (q (w 0x1c6617e83ea864b 0x15cc13686771705 0x18431688bd0036 0xbec01688450b5a) (w 0x2e5415b879f081e 0x1a2a2b9c01b0ae6 0x2e542b9884505c2 0x1c641ad840f13c2)) (q (w 0xfac10982fb005a 0xa0c21c45738036 0x56410282b919f6 0x15cc141c41d083e) (w 0x15ce10983eb05f6 0x16b62a384610a15 0x20a233bcaf70c99 0x27a415083ab0fae))) (q (q (w 0x564102843916b2 0x1e7c2078449120e 0x1c6410983eb056e 0xd542c7468b8ae6) (w 0x206e44c854715e6 0x20a62b98719120d 0xabc02582f1012d 0x140c06280031842)) (q (w 0xa8415883e5077a 0x10e45ac834f0f12 0x147c4148159040a 0xd6c15b868b1036) (w 0x15cc38c821307d6 0x1c7429c86a88097 0xa8629c85da812f 0x2162141c2fb0505))))) (q (q (q (q (w 0xfac207828313c2 0x12c2c286f50426 0x31ec19242af86b6 0xc961ad86f5056e) (w 0x183c17e89290c99 0x1e2415885ed0136 0x81421c8b5915f6 0x206c1e7832502b2)) (q (w 0xfac0258585055e 0xf92025c21306b6 0xabe1e483cf0b5a 0x229c20789e10911) (w 0x12c109835b055e 0x1c442c288fa864b 0xc9436682db06b6 0x179a192c2130096))) (q (q (w 0xfae09a815713ae 0x179c14782150621 0xfac21c8afb16b2 0x84c192841d040a) (w 0x1b3416d835b0e22 0x288c53843118096 0xce4016870f1322 0xbec579862913c2)) (q (w 0x12c15b8283055e 0xc9600d82130622 0x1e7c20788550c51 0xa2c47743eb856e) (w 0x564102843906aa 0x1c3440d851507d6 0x133415b879f064a 0x12c38885850dde)))) (q (q (q (w 0x6c109831106b6 0x103c4f084248097 0x1caa188c04b0427 0x1d22192c9af1236) (w 0x30430a8653027e 0xc921f5c09b0172 0x164415c432598d2 0xcfc1f683eb064a)) (q (w 0x107420f820519f6 0xadc3cf840f0622 0x1cc42c687170df6 0x12c36c835b0096) (w 0x2bcc4b986348573 0xae4188c717081e 0x1aba1f5c01b0096 0xadc3cf8307124e))) (q (q (w 0x1cc42c686fb099a 0x12c36c82b90e46 0x1d7215cc01b06b6 0x2972212c13502ae) (w 0x10e457d85f30282 0x107415c8653084a 0x1b6438b86fb07d6 0xbe419242b98096)) (q (w 0x107c14187370b12 0x1e7c2078213083a 0xd6c3988717056e 0x84e15c804b0df6) (w 0x1cda141c01b0621 0x1f5c32943118712 0xd3c1f283ab05fa 0xa0c0ac82050872)))))))) (q (q (q (q (q (q (q (w 0x1c5c15b879f081e 0x12e10982b90096 0x21b2109c13b1181 0x230c2c0428380b6) (w 0xc9629c825e8573 0x1aba1adc7630e19 0x6c1fd43898a72 0x11bc041801687d7)) (q (w 0x109623d833f07f7 0x294a244c3a30871 0x5042f145738746 0xb22c8c6c90c86) (w 0x1daa345c01b16d2 0x26c411847198682 0x21c289475d84be 0x4923b1c3e91512))) (q (q (w 0x8741d241258036 0x24405780d08ed7 0x1d5e00d87569037 0x1f5a414c09b0249) (w 0x6ec2ae47d78ac2 0x1a843c686088abb 0x8454b48458c8e 0x111c19f8a4307da)) (q (w 0x21660b0848890ab 0x1b4a453c0a10249 0x2845ed47678ece 0x22f600d863f0d32) (w 0x1f5439b858b0db1 0x1ac44a685fe8b17 0x1f56362861f0d86 0x80443588bd0c01)))) (q (q (q (w 0xc0c17f89310602 0x10842c5804b0faa 0x17723eacaf1026a 0x1ad430f863d1246) (w 0x1884443863e917b 0x307a45fc6c90da2 0x22fc18a8a070b3a 0x103c17f89310402)) (q (w 0x6c39f48c18b16 0x57446088bc8e7f 0x2bc409a87d5029a 0x17723eac04b0842) (w 0xc0c01686b1061e 0xc3e00d80c50612 0x14c0f181db09dd 0xb3c1668069008e))) (q (q (w 0xc3c4fc85790602 0x11844dc8287074e 0xf943e78a85010e 0x2354458850f07d2) (w 0x1f5419b83c9079e 0xdb4579804b081e 0x14e30d86b0808f 0xc4c5fd820b10d5)) (q (w 0xbfc18188bf13ea 0x307a034c58b081e 0x76e5fd8a0717da 0x3220f1cbf90ca5) (w 0x12c029830100d2 0x1a60238af3081e 0xa1e00d858b1249 0xc3e2fb81450c2d))))) (q (q (q (q (w 0x111414382130606 0x22dc109830e8af3 0x1a417f85788427 0x12c02380530ee2) (w 0x30043124069881e 0x15e658d86fa861f 0x186e39588870ca5 0x76c18a47d585ca)) (q (w 0xbfc2c5840f117e 0xc0c18080c90e76 0x1a42108af302ba 0x103c023804b00a6) (w 0x6c2228c6680d3 0x76c54f8c6883b7 0x1a60348af083b7 0x2bc245bcb570c99))) (q (q (w 0x1afa034c069026a 0x1ad435e86c5136e 0x15e43ea88c6917b 0x162c18188bf03b6) (w 0x91400d84450ee2 0xf3c46a843d117a 0x103c02380690792 0x12344e140478096)) (q (w 0x76e3cf825e80d3 0x76a122c3c90f9d 0x1cf42c5804b194e 0x2bcc02389e100d2) (w 0x123639e8c4c83b7 0x6c39e858b1899 0x1d4430a47d585fe 0x2c2a3a8c135029a)))) (q (q (q (w 0x1b64105875117f2 0x1f542a98c350e6e 0x324034858b026a 0xe1c1bd81db038e) (w 0x11c4f082450842 0x1cec0f741db95e6 0x76c57847519582 0x11c57989e1048a)) (q (w 0x18d409d86d8808f 0x6c17f884a83b7 0x12c35c858b0fab 0x1bbc38784d30ee2) (w 0xc0c323484b808e 0x71c0648a0f0276 0x1c44210838706f6 0x212c4f08069048a))) (q (q (w 0x1ae431486cd05ca 0x12c2c580470e2e 0xbf426f404795e6 0xc3a26fc0470096) (w 0xc42187c7a500d6 0x186c31a43118b9a 0xbdc26f45cd8df6 0x6c3ac44df808e)) (q (w 0x1dec39e8c108c37 0x1d6600d831105f2 0x6c18882f90919 0x321467689c4891b) (w 0x229a3d2cc3502c2 0x1e94578484b826e 0x154c61a86fb165a 0x1d640e380c9091a)))))) (q (q (q (q (q (w 0x914210837b070e 0x11c57980690622 0x2bc2246c4df13c2 0x3240c688b902c2) (w 0x1ae438686a1038e 0xbe41c3837b091a 0x278403482450842 0x2bcc025804709be)) (q (w 0x1ad44d886bc808f 0x1a600d87710d72 0x71e395857d0d5d 0xc3c46189b11195) (w 0xeac3b88303038e 0x1dc4423801b0f9e 0x1a417f801b199e 0x228c4ec87cf0756))) (q (q (w 0x11c207804b0f06 0x1ac31f41c795e6 0xc0c0f185870c42 0x1b32187c3ab026a) (w 0xc3c246c7170b0e 0x1a418080c9038e 0xeac578804b081e 0x1e0c45189d90f9e)) (q (w 0x190a034c04715e6 0x192a0e3c62500d6 0x71c1af862d00d6 0x21140f1801b07f2) (w 0x57c0648ac105f2 0x1a417d82fd02c2 0x276409a87cf0756 0x103c3c188a315e2)))) (q (q (q (w 0x6c3b8804715e6 0x71e180805280d3 0x174a187c30300a5 0x137e316862f167a) (w 0x1b4c2becc4b0bbd 0x137c4e686d10c7e 0x151439d8ac118ae 0x15e45d544df83c6)) (q (w 0x1b2430286430d3a 0x183c14886a88eb3 0x1e961728a0f102e 0x185c30e8ac90be9) (w 0x18fa3d2c01b0f4a 0x1e9431086d112b2 0xbfc0f185450eb2 0xc3c02984df02ba))) (q (q (w 0x12c20781c70192 0x14e09a806915e6 0x1b343878b570e21 0x103c02987170c52) (w 0xabc344405380d2 0x18f462585dc838f 0xbdc35a86bd0d7e 0x12cc2c288ba83c7)) (q (w 0x1c5c38787110bce 0xbec06481e30dde 0x158a0f1c161088a 0x78a157c4b30b0a) (w 0x108457880531322 0x2bcc0258069038e 0x273431f4053808e 0x1844294069941a))))) (q (q (q (q (w 0x1a430b861d0c56 0x7ba034cbe50eb2 0x161c03441c795ae 0x194a034cbe5038e) (w 0x2f9403486fb141a 0x324151806982ba 0x170c0fb854b045a 0x12140da85030402)) (q (w 0x89c25584a71262 0x1f3c4c085990ce2 0x2bc409a8421070e 0x2bcc02989e1048a) (w 0x6342ed40c9808e 0x1d8444c41c78bd2 0x260421083870192 0x14c4f087cf048a))) (q (q (w 0xce2023caf3008e 0x14e20e841f0fe6 0x1ae2064cbb715f1 0x6c09341e38602) (w 0x1af43fd8696824f 0x11a113c6c30d6a 0x329c4d742a380a6 0x1cfa187c6b50d7a)) (q (w 0xc3c17f858b0ee2 0xc3e151804b0b16 0x107c10288a31199 0xfe600d83f889bf) (w 0x235402384df061d 0x1a82187c2a30892 0x1c34246832505fe 0xa8c667830f0d72)))) (q (q (q (w 0x295a151c7710096 0x112446a830f82b2 0x14e151804700a6 0x26da151c2f70d71) (w 0x1afc4b383ab147e 0x103c35a86bd0d8a 0x2fb4582821e864b 0x1bcc37a869d0416)) (q (w 0x1d7437d86c90df2 0x162c222840f005a 0x2a6417f801b0756 0x2b044d644df8602) (w 0x137c19245638e76 0x12c023877100a6 0x1bcc61b8498864b 0x2f9a24cc4450df6))) (q (q (w 0x22ac19241918322 0x1dc43ea4325808e 0xc9445586b9091a 0x14c22280470096) (w 0xbdc1888226864b 0xc94025805305f2 0x22ac192804b0546 0x259c3624227808e)) (q (w 0xa8e20786b50d7a 0xc96447820b0e49 0xc4422282ff1899 0x23544c783ab0546) (w 0x1dc402982270892 0x319a151c01b0096 0x6c38a852b0622 0x14c22282a30e1a))))))) (q (q (q (q (q (w 0x280c4f442a3844e 0xd7c00d840f040a 0x137e22486b50d7a 0x151417f801b0571) (w 0x1b4215cc4450df6 0xd3c21c4325864a 0x3241f281550b33 0xd7c1fc83ab0a26)) (q (w 0xc040168303064a 0x137c10282b90892 0x14c11382a30096 0x6c20780470ee2) (w 0x151456c86d88573 0x137c17f82b8864b 0x89c02587710546 0x1dc426f82f7008e))) (q (q (w 0x89c151804b008e 0x78e02581e30547 0xc0c43680610c8d 0x1b3410582ff0d42) (w 0x1c3402586b90dde 0x1c440f1868705ee 0x14c11382a30d72 0x34642c040538096)) (q (w 0x81418284250ef6 0x11c00d841d1146 0x1b1436185830f3e 0x274c34b41e38096) (w 0x133436286c30b06 0xc14113c01b0d7e 0x12c35a81e30f3e 0x89c4d1830a83c7)))) (q (q (q (w 0xa8e6538580844f 0x14a15cc01b143a 0x89c15c82a30cd2 0x14c023841f040a) (w 0x1b1436185830f3e 0x12c35a802d09b6 0x1aea113c01b03c6 0x1a5c2ee8aa50506)) (q (w 0xbe442c87990f56 0x14c023820502b2 0x6c016804b0d6a 0xc040f1c1e3044e) (w 0x6c5f28c4c844f 0x194c1048c288547 0x1bec36c87230d5e 0x55c1518553190a))) (q (q (w 0x21543cc802d0b16 0xbfc10282f70606 0x11c11381e300a6 0x215402842a38036) (w 0x5043244051888e 0x1dec1888ce28573 0x10960ab848887f3 0x14c151805107f1)) (q (w 0x194a1fcc01b044e 0x6340f880610606 0x1b6439186af0416 0xfe42a98c350df6) (w 0x14439e81e3005a 0x6c02982270546 0x78c17f81e305ee 0x78e00d891280a3))))) (q (q (w 0x1a5c29c89950d61 0x2a9414142278036 0xc3c2ee82fb005a 0x1aec34b822710b2) (w 0x1ad4362879f1a32 0x814455841d0096 0x2092113c01b008e 0x11dc2a68157097a)) (w 0x228c24187991576 0x507 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600871),(5,74961924180243597642252408),(6,8966099522201434030248),(7,810742502202146832),(11,8892371089404626256054),(12,1094503917570736158),(13,95),(18,1035937327380496551),(22,11677712430),(27,8892398125847945208020),(28,111611974123661),(34,64078972100324597892792456),(35,1094496220117393564),(37,1094496220117393467),(38,6715326495144419672203),(39,12953460790),(40,9150679556780054995035),(41,1094503367144325335),(52,313091682730959436682834151790777918111776),(53,562999986703556637),(56,8892389106002628772016),(57,9187568551774012547272),(65,118210789040295),(75,1080990366620901488),(83,117660227911766),(86,716156463526002742),(88,134706416558269),(89,562985691509030944),(100,7933045807684426907800),(110,9187573052624927908041),(116,1089990971021205705),(122,74051429380895937810751580),(124,8855279415932480438384),(126,13423083677),(133,1089998118048161993),(139,128655343722619),(142,65893319781156915618504726),(146,17594266632214),(147,17594266632206),(151,702645114417717281),(169,10537345169),(182,91819019944070),(183,995415377906507929),(184,98416089710726),(185,124804368777350),(186,1085496717511073962),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(194,194621209362531),(196,13959946385),(197,117660630597718),(199,10847144907794660253702),(200,1121523314097250473),(201,9187523510829667803318),(206,72542264287173719743709232),(207,8043483010116975058966),(211,126455515504777),(216,8966135553199758000274),(217,1094498968963309715),(219,8375384824296529354802),(220,132505916399761),(223,132505983516829),(224,132506990280849),(226,10738704529),(227,8486322008206566809616),(230,837765199746654346),(237,864776898683871263),(241,1035898291227639855),(257,117269494144196338226946082),(258,14832697501),(259,132505916383377),(265,864778000343957537),(271,563012083009585200),(274,14698152093),(275,75264598384045867813781686),(276,1085466478256726161),(279,4243142982560129671193),(280,1117021362663121002),(282,7896026205551489114135),(283,1085485171966918672),(285,282280554095039643588122443794),(286,11289920815357093109778),(287,102265185591326),(289,576527830633791543),(290,1035949424760234184),(293,837769598330101906),(294,1089971177462849682),(295,134704335896755),(297,1121524415823773900),(298,9150548933144977547322),(299,1117024664621293736),(303,70376932425838),(306,819741997224288271),(308,35968457975834282608156703),(310,136905573802137),(312,1703969),(318,102266997989527),(319,9187573052624995147950),(321,616566986015675746585836634269),(323,9150449851752139046976),(325,136904768495799),(330,1094503367010066632),(336,819734305005428752),(343,4612235521361185693788),(345,136904701190297),(348,8486213898726973644817),(354,309520977762821076142776508458),(360,680106769611423799),(361,9150449851754151936057),(366,14765531289),(367,14765531295),(369,563016478237302816),(373,64684505060910222651138134),(378,477901077003981430194294751388),(392,16644964481),(397,481917598943272974),(402,16107700353),(408,15638167753),(422,14765203601),(425,14765252761),(429,1035947773277429850),(432,269902967976462551764787347462),(433,12175328519691929477130),(435,968389382095683719),(436,9039481125597178724412),(438,128657693294795),(442,38690238436167345779466269),(446,129207784546474),(447,74962367014719950362837190),(452,100063880601703),(453,131955691233424),(459,8670987639222433071242),(466,1085494517279621265),(471,12470512453668838203410),(474,118211795402899),(481,1090000317138518221),(486,7859263322892843270280),(494,4722884457306845331515),(501,549489738181656602),(504,136903493353653),(505,4612231017210057261081),(509,72846340961481334390857926),(515,14698127393),(529,4243165518152532975642),(530,13490167953),(531,1058466323184025754),(532,981870488995717147),(533,391830761847857166),(534,4243016880121228550169),(535,1121529914053157045),(543,131957100691567),(544,963817603619627039),(545,194621209395299),(546,16108044399),(548,15705358563),(549,16242229475),(550,16242262243),(551,4612230989720387510304),(552,136904701452472),(553,277331515939561726010775109666),(555,35969601890166022993207310),(557,16174547089),(558,4058752127206894788655),(563,8523418197380820164758),(566,1121528813870399662),(571,136905372541104),(579,1085494518957547689),(581,1080993112984207494),(582,119859653386330),(586,1094503367077224661),(588,8855491064770176073770),(589,98968060395688),(596,1121529914053157073),(598,8117414155483744403483),(602,8855495625551522644155),(603,4722659247634971303953),(604,1121502420356202632),(607,3947959048583220944910),(608,9187564032779745624237),(610,1085496168627437740),(624,38689795687284131567771695),(625,4722875449006535335984),(636,37783322706010695080042525),(637,134704336044232),(639,4280162600086766542898),(640,4243192539750297198647),(644,9187573052623585460403),(652,72544183234994528905068603),(653,995415927863967901),(670,123314861355260900778098742),(673,14765531293),(683,16242262139),(686,3948044634570407501871),(689,72542633496804462313717807),(693,481935193277063238),(697,13490135185),(700,85767141990461),(702,475412500584538248063121621023),(703,1094501167718375624),(709,16644571265),(711,13960224925),(712,864777999538044961),(713,4722911454162711928864),(714,14942159955973048975366),(715,15089733908562725388294),(716,13490512032),(717,14499591230488700059682),(718,544971292731113504),(719,118479158076802384079274038),(720,3219811),(721,990912324880752787),(723,14698422429),(724,3186995),(726,9187577560622601748679),(727,136355885252797),(728,4612230989720387518496),(730,4722915988552020713566),(731,3318099),(732,3318105),(733,1035926881885814886),(734,8929043885775195013239),(736,133056611369071),(738,1085494518957547718),(739,1080944184179867760),(740,702641815480746012),(741,1116972981198831736),(742,8633787881007423914075),(743,1053922586415644778),(747,391843406298734618),(748,136904768495785),(764,684627416971264024),(780,121510733349021),(781,576527830432489575),(795,508942495175229478),(796,1053910488633172043),(810,986399382491603098),(811,1121528814205984976),(813,819735405792378934),(815,837749804301860922),(816,702640711069343775),(817,80273610948686),(819,963869287847886934),(821,4722929499351238410332),(822,391845605254864921),(826,128108541436114),(827,8855491084563197567006),(828,98967590600828),(830,563016481593065532),(833,8375353294700285845542),(836,9187573055373639852232),(837,6419876808651683659807),(838,1121529913046376658),(839,1058466873409265803),(841,116009685147786),(842,75264524655623515695136942),(859,4612231017210325721117),(908,118210990121095),(915,15704998011),(924,133605361377478),(925,1080969473349263407),(926,16108011631),(928,14698561741),(929,131956831797359),(930,614061785242768743040991707167),(931,4722659247634904252433),(932,409860003831472150),(933,4722875425365424341009),(934,55616786528941771397922950),(935,1094503917638443206),(936,72542633438249968294289450),(937,508963937799643153),(938,8486484160886587252763),(939,576525630872182843),(941,136904768495777),(943,4058747597217511890986),(945,8966135551550222188726),(946,72541305137525238052282400),(947,8855301932278463569979),(948,1085482419764977679),(949,1085494517279613073),(950,128657491705979),(951,136354878636151),(952,15705260155),(953,409860003831472142),(954,1080993118353596618),(955,136351656632407),(956,136353804632183),(957,136354878374007),(958,136903493353632),(959,579412159856348615777823473678),(960,1094477525801844870),(961,9187573055922389033160),(962,136355885252793),(963,1094498968695120058),(964,118211527385238),(965,36574359983911165934223398),(966,3468235601431167705102),(967,837771247731761298),(968,4722929468561154310176),(969,1044962122311065775),(970,12952387614),(971,7932820615056929751176),(972,16174882976),(973,132505379938449),(974,127008022716551),(975,14631256187),(976,80273610948732),(977,864771402066083904),(979,128655746261056),(980,4280162589091381600311),(982,136353804157047),(983,136351656632398),(984,963875885588340800),(985,963870386419589150),(986,9150548936445525671993),(987,117659959001207),(988,4722929496602459209788),(989,1117010367815278650),(990,1117010365936230430),(991,1116992773750186014),(992,131951999442974),(993,355820107844632593),(994,100066228912182),(995,120410952876179),(996,1117025761380720704),(997,1116998272918937664),(998,1089988770453708864),(999,126458267320520),(1000,1094504467595583658),(1001,86870076629022),(1003,414381199000559647),(1004,4612167936026263920666),(1005,9187528005075795230806),(1006,131951596937240),(1007,136905506611381),(1008,71637378225854510466957447),(1009,56220991170780567198687263),(1010,1080992564033478686),(1011,126454441304094),(1012,128653464559646),(1013,1058472916629209118),(1014,85766269542459),(1015,136905439715529),(1016,8929061886975671803965),(1017,132506856513737),(1018,1053928081825734717),(1019,105560565874735),(1020,105564794118208),(1022,1058432781837066270),(1023,128655075172406),(1024,8892294512816187121750),(1025,64079857665644473118539925),(1026,133605092483219),(1027,9150404801458388541468),(1028,16242131067),(1029,133056343752823),(1030,8486340030308973068315),(1031,131957100232815),(1032,4685796233235572398658551666794634),(1033,129206173802669),(1034,74959230550247482564509726),(1035,562985691307573277),(1036,16107872413),(1037,7932820613957418115208),(1038,33249260316405307319509009),(1039,517946946456313882),(1040,2596440616365613457038701767155734),(1041,136354877857870),(1043,8486484158686758821927),(1044,83015275634714),(1045,986406530055766216),(1046,136905506693301),(1047,4353949547791886106646),(1048,770176012574310414),(1049,968388829588406417),(1050,1116979576859156510),(1051,9150639008432972570679),(1052,1035933479626268736),(1053,9187577560622870315190),(1054,4612194984015260246045),(1055,4501523500931586908202),(1056,616566985868164850988013240472),(1057,5030567478077582940749641472770080),(1060,797207507151290400),(1061,247715023881977881),(1062,9150639005139001606187),(1063,8560329705972183711912),(1064,990912328639144095),(1065,4058747597217444741134),(1066,73450914551753090765602990),(1067,129207784136843),(1068,13490462865),(1069,3468253628474060939289),(1070,4464404830053214715921),(1071,38689795687281930933755921),(1072,4722659249284775673885),(1073,120960709181599),(1074,38689795687284129957158959),(1075,33249407998450885525364767),(1076,36876591447815424003498039),(1077,74960116115567355575533600),(1078,463901001410535438),(1079,4353683833214512390169),(1080,4464643520833666670617),(1081,4353949547791953354774),(1082,990912328974688403),(1083,851250702679670816),(1084,133049028091982),(1085,117659959287894),(1086,1080959577744744497),(1087,15704383535),(1088,4722911481653858386011),(1089,3357573164031870754841),(1090,1094495120404332698),(1091,3948017612972643049501),(1092,129207314784410),(1093,14832853192),(1094,4722911482202070376473),(1096,1094495119531794579),(1097,7084252354570109820987),(1098,8966158071747718054092),(1099,136355683942519),(1100,1121530463741853896),(1101,75264192123277897162563644),(1102,14765252759),(1103,563012083009781840),(1104,120960239001757),(1105,16174973137),(1106,120410617782426),(1107,247715573772009497),(1108,128107333427404),(1109,9187573050425233563805),(1110,8043492070646436339745),(1111,1679520),(1112,995413728840712327),(1113,8154429270512010625174),(1114,136905439903956),(1115,594258976039025263973394268189),(1116,8855419019270228926502),(1121,126456051982414),(1122,414381198463688733),(1124,4353895502396998934550),(1127,7084382990303170453656),(1128,4722929492202801815581),(1129,133605361377430),(1130,133605831188693),(1131,1094498968963555482),(1132,4722659249284238778385),(1133,120410617389210),(1134,16712106153),(1135,6715263390866586460175),(1136,6715398548333900587023),(1137,69518842897454578144632858),(1138,1094498968359362743),(1139,562985691509047322),(1140,355801414938869777),(1141,563016481593213022),(1142,3468402267056396263453),(1144,127007620407462),(1145,1099011915513651410),(1146,3209999198797743497241),(1147,1053963273782313164),(1148,544971293066723360),(1150,130307833176236),(1151,1085497268072095913),(1152,563012083009732682),(1153,1121528813870252208),(1154,562999985160208413),(1156,391843957598109727),(1157,14698479776),(1158,3468253615829677219862),(1159,7933050323380293140618),(1160,711654513233231905),(1162,133605092409491),(1163,1121529364297343187),(1164,1058466323184050376),(1166,1062978719844090060),(1167,3468343687822224572433),(1168,4612217506412920422494),(1169,3357663223379967320081),(1173,1085494518957400233),(1174,14765629643),(1175,38690090848697359412887599),(1176,132505983885488),(1177,475423986523432632772171399199),(1178,4722929497701635309627),(1179,136905574195431),(1180,563014832191553595),(1181,126456723005504),(1182,14228742344),(1183,1121530463809020113),(1184,14765236377),(1186,576529479699906651),(1187,1121514518809747640),(1188,1040449725516931207),(1189,8375353294700285845574),(1191,9187573055923731357870),(1192,9187559539076595622088),(1193,4169256924873861890073),(1194,1085495067505270953),(1195,3357699267022003896351),(1196,4612167953620597465117),(1197,14430126215),(1198,851282596369686674),(1199,1121523314298642585),(1200,37783433278374451018612767),(1201,9003105606939157643476),(1202,409875396927135769),(1204,136904768659667),(1205,508950193568473105),(1206,3357699267020460384281),(1207,1941709),(1208,15906537672),(1210,136904701657257),(1211,391843406298734606),(1212,127008022913159),(1213,74962034730089907481411631),(1214,8966176093294126874824),(1215,1044962122311319752),(1216,121510196502728),(1217,9187577560622870356153),(1218,1121523315976364201),(1219,1121529913046130869),(1220,136905439903965),(1221,70728875539728028401917966),(1222,1058466873409683661),(1223,1117026313418997970),(1225,1121529364297343197),(1227,391843957598208031),(1228,1058466323049701515),(1229,4722659247085215547417),(1230,136905574023361),(1231,1099011913835552923),(1232,292188609947429304022713688143),(1233,132505983508637),(1234,136905573802167),(1235,986403230916862106),(1236,355801964828901393),(1237,4722915982503632887863),(1241,8154023897611037581372),(1242,133605831123122),(1244,1085496168627699916),(1245,1094495670428213395),(1246,14228390033),(1247,136905439977673),(1248,1121529914053157077),(1251,120960977616923),(1252,9187523454194013306912),(1253,120410483171473),(1254,4722929468560415916061),(1255,819752450638798982),(1256,134706416484541),(1258,136905372541043),(1259,4612194960923368357905),(1260,9187564044875917402320),(1261,4612231017210325770269),(1262,4722897968105995878459),(1263,968389381022212263),(1265,118211594559689),(1266,1085495067505336481),(1267,133605361377485),(1269,4501275802401184669725),(1270,4612235524110300332126),(1271,950328246959071261),(1272,680108418677530674),(1273,126458467835994),(1274,1116992773347090489),(1275,38690238463189493366661149),(1276,118211594150041),(1277,4612235521359776063548),(1278,136904768495769),(1279,8966198612941531087050),(1280,1094503917571096746),(1282,14428987415),(1284,1089990971021230278),(1285,837769594638655542),(1287,4722875425365692899360),(1289,1085494518957662409),(1290,75264192600716640523985070),(1292,38690016845524641283047447),(1293,127008023060630),(1294,8966203116541158547657),(1295,132506990485703),(1296,132506990485680),(1298,133605092925590),(1299,127008022667399),(1300,1085495067505336465),(1301,9150679564477508780242),(1302,1094504467595583690),(1303,136904768413865),(1305,1085496717980950733),(1306,127008023134409),(1307,74962366992199751793229870),(1308,8966104026352293486731),(1310,1058466873409495179),(1312,1058470172011749515),(1313,127008761258150),(1314,833236304170287136),(1315,8966180598543021744346),(1316,127008022642823),(1317,986406529585561735),(1318,136904701305001),(1319,16175038676),(1320,7084346957107501006992),(1324,4612194985665400274992),(1325,13960282269),(1326,3357663238223441420305),(1327,1089971175985963038),(1328,9187568551774012473544),(1329,3468280636877081550862),(1330,100063008055350),(1331,100067302621214),(1332,4612217503662865915963),(1333,1044962122311000233),(1334,601707171482019217629267410998),(1335,1121529913046163637),(1336,579421831705627415874185322526),(1337,1085496717645291693),(1338,409845160357371918),(1339,1094506661450473502),(1340,118210788909194),(1341,36876296263881447094837295),(1342,1121528813870399654),(1343,38688024570140332564652057),(1344,136905372393641),(1345,1117019164310954048),(1346,98416425255046),(1347,4501298320399858393117),(1348,8966135548799832473746),(1349,1094498968963571890),(1350,1094498968963571893),(1351,73450582456316567458594962),(1352,508942495779250208),(1353,9150665993198171504750),(1355,8523413684433464967302),(1358,968361341193633816),(1360,1040449725651321031),(1362,8855274904080005603375),(1363,1117026313418735794),(1364,35667370430758767548620847),(1367,8670987648569556943002),(1368,562982392370028573),(1369,4169459592354651783182),(1370,4722659249833927499793),(1372,9187568551772603121808),(1373,1121528814205796553),(1375,711647911263723535),(1376,86871082655759),(1378,1085495067773624465),(1379,355810211233259542),(1381,38690238422629056153649181),(1382,4612194960922563051549),(1383,837756402579128347),(1384,8855274911783164182555),(1385,1085496717980573866),(1386,981902378725728346),(1387,864777994169081871),(1389,1089970077414260850),(1390,837768498281513018),(1391,810742502202261534),(1392,864790096045736000),(1393,1117026313418776754),(1394,1094503917571063974),(1395,1094503917638443174),(1396,995415378779332754),(1397,132506722140336),(1398,1053962723422060682),(1400,119860995817628),(1402,119860257620124),(1404,7933045807683017572498),(1405,14228791441),(1406,4612235521359776063517),(1407,1085496717980590253),(1408,1058466873409249419),(1409,1310801),(1411,4722875446807511826479),(1412,7896039716350438858782),(1413,995405479415865374),(1414,133605831123152),(1415,13960224913),(1417,1121528814205984944),(1418,1049465722005807314),(1419,7490215850328657715346),(1420,102814940921886),(1422,4612231017210392829981),(1423,990912328639144093),(1424,73148498570861901959028936),(1425,119860794843274),(1426,1035930177131700295),(1427,1121523315976298665),(1428,9150666051479267508390),(1429,869283249371987984),(1431,8707921672960638042284),(1432,73450951463264431780536494),(1434,1116991675178483832),(1435,508942495779258400),(1436,6715326496793754263686),(1438,4612194984014454849553),(1439,124806650757288),(1440,1085496168560468137),(1441,134706416476340),(1442,1089950282312196177),(1444,8855491117550761377904),(1445,9150566931049000927325),(1447,132505916407953),(1448,1099011914909573335),(1449,133605361377415),(1450,990912328102273181),(1451,4612194984015327404061),(1452,136903225057464),(1453,21270061819109186654161797063058268174),(1454,8855148803289835233310),(1455,133601266884638),(1456,1035914781552861214),(1457,1094501713648107550),(1458,1040418382992457758),(1459,1040418383730794526),(1460,3357663238224448061471),(1461,75264598474127207283736750),(1462,56220880265119100404219918),(1463,37783433413509929845137437),(1464,475414918878966902829678305304),(1465,810742502202212376),(1466,4390716941745265041422),(1467,1053941280395296874),(1468,130304208887976),(1469,98967590600782),(1470,1035927975088218151),(1471,128658296397871),(1472,981870484633411611),(1473,65892212976519090115174414),(1474,75264524642109965081100456),(1475,4058499894839288782865),(1476,481918149437243418),(1477,133056343490679),(1478,963853886832238615),(1479,517946396499173398),(1480,8633913996085943459883),(1481,14430126103),(1482,711654509138894875),(1483,6862891406993494630427),(1484,7896044219949998620695),(1485,963870386016215063),(1486,614061785242755238289490698271),(1487,1094502817254269129),(1488,1094495120404390089),(1489,1094502817254269082),(1490,4058639521273291726862),(1491,3468280645673778593809),(1492,4722875425365692973103),(1493,4722659249834464370713),(1494,355810761995763743),(1495,3837386685927263756335),(1496,133055269232695),(1500,463918595744325646),(1501,13959946393),(1502,3468402267055859392538),(1504,7895918079570966880271),(1505,614082944101267448821977677856),(1506,1058470171944280203),(1508,1121530463808970936),(1510,4612194960923368480800),(1511,9187573052624927580329),(1512,562985691509096480),(1513,833234654902837280),(1514,9187523454194013405216),(1515,13959930001),(1516,1121528813870096557),(1517,58034859520060273776132118),(1518,130306960687304),(1519,1121512869475221688),(1521,1085496717980688557),(1522,15435948079),(1524,100063813394486),(1525,126458199982199),(1526,4464621008333423632416),(1527,16107036719),(1528,72542264296171569928200218),(1529,1062978719373934731),(1530,864770297587687439),(1533,1080949679992610877),(1534,8855419025868774957083),(1535,133055269265494),(1537,614073271440088705760091176990),(1538,4612231017210392879133),(1539,47757882928914488057135135),(1541,3209999211442194341917),(1542,711631420401696798),(1545,2535593382718844513869897874538527),(1546,1116992773615968284),(1547,65893541556477990894166048),(1548,136905372786872),(1549,8043744286519219970071),(1550,134702188298408),(1553,8854941594276937990176),(1554,131953878589552),(1555,6863008500583537827867),(1556,3800385093794521276447),(1557,136355683164238),(1559,508942496047685664),(1560,136905506594969),(1561,131957099815024),(1562,131956026073200),(1564,1116992768381034553),(1565,1117019162029252638),(1566,1080962878159519856),(1567,1121529913448792245),(1568,864793391291850816),(1569,98967926169768),(1570,128105185681579),(1571,126456051982451),(1572,4353823444802960932895),(1575,8892353066758370107560),(1576,1117012566570098778),(1577,1117021362931589240),(1578,1053944577990287390),(1580,3210089279036695240729),(1581,460561452939843755317899026454),(1582,2914851293618390671377),(1583,12483256427),(1584,8633913938910936162318),(1585,8855491099955487432747),(1586,684590028676145183),(1588,136351656673399),(1589,128653464657950),(1590,837756396002205711),(1593,1089973375009251358),(1594,1058445978594369566),(1595,65893320060386139829428238),(1596,981886983952359454),(1598,837768498281513083),(1599,16241352763),(1600,16241868923),(1601,1116994974384054330),(1602,119856432111632),(1603,1035947769452257382),(1604,136353804116046),(1605,8670956114573656211590),(1607,73148055578755715130343471),(1608,981886983549706264),(1609,1117024661198004336),(1610,1035927980054863896),(1611,981886985562972214),(1612,1094503917571096749),(1613,6862837345655286128655),(1614,1035947775424913498),(1615,1117012568717582426),(1616,1117010365802012700),(1617,1117024663345487984),(1619,1117019163908300858),(1620,1022435325195247754),(1622,136355684073591),(1623,1080990362393010288),(1624,1116971880411979792),(1625,1117025758159495184),(1626,539798078008857577433483042848),(1627,1053944575707963435),(1628,133056342974542),(1629,1058470170803527819),(1630,1121528813870129335),(1631,117655999504470),(1633,1080990368768385136),(1634,1035945572509343772),(1637,118207567487111),(1638,1117010364996706320),(1639,15705358447),(1640,4612194984014454841361),(1641,1089973374606598168),(1642,1089988768172007454),(1643,8043618171438351753274),(1644,1080990366889271354),(1645,711654511353274393),(1646,8855148809891132743705),(1647,4169428079254035374094),(1648,539798077934985043193031524410),(1650,15436054639),(1651,8633724803119682150415),(1652,8855148809893817745441),(1653,131949650665584),(1655,1094492920441208988),(1656,1094501167986827464),(1657,1094495670428688586),(1660,3947959048583220944927),(1662,1040449725650960534),(1663,680086977596620831),(1666,133605830647955),(1667,1080966173405634672),(1668,981871590654828571),(1670,120410953146515),(1672,981890284366291008),(1673,1080983769819603056),(1674,1117026308049682566),(1676,126456320352314),(1677,8255029307),(1678,837756400364281871),(1679,1094495120404177043),(1682,594258976740082588723840286750),(1683,990912328639283339),(1684,38690090632493787752112145),(1688,1053963273782313099),(1699,1085494518219350199),(1701,725148263845945392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4340ab856305a9 0xb52086cbe50222 0x131c0eb80f305da 0x140c3ba891d06de) (w 0xd541a7854707ca 0x22ac20f810d0872 0x8141418303005a 0x14c1138301083a)) (q (w 0x1662079c01b008e 0x142406483e502de 0x89c102830301e6 0x3ce023805300a2) (w 0x3ca086c1411351 0x3ce028822705ee 0x1602088c3050505 0x82c0ab85dd16b6))) (q (q (w 0x26c531416f8036 0x6c57d87890bba 0x89c0b78438844f 0x1ac42c381110d7e) (w 0x1e7c36286b5083a 0x18f410286bb1a32 0x14c182802d18da 0x3cc02388ab060e)) (q (w 0x44600d804b00a2 0x56414583550871 0x5bc17f811082df 0x144023820501e6) (w 0x179c0508ba680a3 0x5540ab86470c12 0x6c10287991346 0x3cc21288b881e7)))) (q (q (q (w 0x2154343870d031a 0x14c02382050602 0x1a84366804b0d72 0x14435c82f700a2) (w 0x12c35c82ff0096 0x1642ee404780a2 0x14e03081268097 0x247a079c3a30311)) (q (w 0x6c3c641118036 0x89e0508ac682df 0xa0e30b81470ba9 0x176a145ca910de9) (w 0x198414142a39352 0x4d421c83a70507 0x1f3c1228b20861f 0x21e437c43f9808e))) (q (q (w 0x14bc29a8732883f 0x1aac29486ac884b 0x134c3944489884a 0x134c39544df8df2) (w 0x42c10245458df6 0x4a600d81288ac7 0xff2095c01b0255 0x6c1ef43fd8036)) (q (w 0xf8600d83e087bf 0xe3a1ffc01b07fd 0x6c1c8438f8036 0xe3600d838c8723) (w 0x23aa1c9c01b0725 0x6c48645818036 0x170e00d89aa8b33 0x2202334c01b13d9))))) (q (q (q (q (w 0x6c1ee46718036 0xb600d802c87bb 0x23b2343c01b14d1 0x6c4ee473f8036) (w 0x1d7600d8b828eb3 0x216a3b0c01b1779 0x6c490478d8036 0x1eae00d89348f4b)) (q (w 0x2f6a3eac01b1041 0x6c5d347fb8036 0x209600d8c129043 0x32d22dac01b0b69) (w 0x6c62d48458036 0x6e00d811c908f 0x1640af842b0c21 0x193c37b81610bde))) (q (q (w 0x1cd42c386d502a2 0x215644583f8823b 0x10c44df885b9326 0x4d408e48798e0e) (w 0xbf4327411d90f2 0x47608e843890f3 0x1cd2440c3a101f9 0x22040ac86d50b0e)) (q (w 0x176624285d89103 0x49a1f8c2a907e1 0x22ae09c888f81be 0xbdc17e86c10c9e) (w 0x1cd42c386d50c62 0x47444083a70bde 0x16c02c87949103 0x1cd42c386d51102)))) (q (q (q (w 0x1bdc08e83a70bde 0x2e6c11a863a823b 0x1c2c2c386ca846b 0x9e613c878e9103) (w 0x1e3e35785870d31 0x22e630085870c29 0x22ee39185870d9d 0x4a245ec4111189)) (q (w 0xd7c45e48bf846a 0x1bec02d85f29183 0x32462cbf50b0e 0x151c2a6851f0356) (w 0x11dc55d848303ba 0x1bec2c386c8918f 0x23361d583e09197 0x23ae32985870c7d))) (q (q (w 0x28c3c782a51171 0x14744ce48ed8156 0x23341ea48ef949e 0x15bc0b180cf119b) (w 0x96e12d88cc819f 0x15bc0678155056a 0x1d2402540cf867a 0x23b406782ff0252)) (q (w 0x14742a588dd11d6 0x96a067c435026a 0xc1c3c782b5014a 0x15bc067814d1172) (w 0xcf41d3854b11ba 0x220446589c11176 0x1e0c28e843111de 0x4745278435066a)))))) (q (q (q (q (q (w 0xedc4cf8408819f 0x14742a580cf091a 0x33e08e88ef149e 0x161c36888870c41) (w 0x123447588cb0b9a 0x13b428e8bdc84b7 0x252c46a45cd8a8e 0x2942443c5710ade)) (q (w 0x7dc3ef802d00d2 0x129c2558b3f036a 0x24c4100825b14e6 0x221c19c896f06f6) (w 0x220420788cb067a 0x4740678205026a 0x121423984391176 0x47406785cd08f2))) (q (q (w 0xb45d788ca80d3 0x1a418383090f1e 0x173423984791176 0x1a644080cf023a) (w 0x1a20fbc5870e55 0x474028811d118e 0x22ea028c48d019e 0x14742a38473110e)) (q (w 0x270444088bb067a 0xe8445187831196 0x146067811d00a2 0x77457085870cf1) (w 0xe8423b8abb0356 0x96e04d812880d3 0x1a21bdc5870be5 0x120c2a3854d0a3e)))) (q (q (q (w 0x33c08e80511116 0x1a744cb864280a3 0x265c35240698dda 0x1aea2e6c7010c92) (w 0x1e623c1c62b05c2 0x221e02884830eb6 0x1732463c0470019 0xb43b480691772)) (q (w 0x12f4278839505f6 0x29c147823305fa 0x26942a5850f0892 0x14744e083c911aa) (w 0x231c02382f70442 0x47402885d9105a 0x8844988339019e 0x20b444385d9118e))) (q (q (w 0x222c08e80cf00a2 0x31da034c887019e 0x27442a540cf8eba 0xc7618e877d023b) (w 0x13ae19184eb0871 0x4a43248bb90c85 0xe543e780a7046a 0x293c21883cb1582)) (q (w 0x4d40af81611116 0x152c2a684eb064e 0xbec016831d137e 0x13d417c82fd05ee) (w 0x11dc485431d80d2 0xc7218fc321063e 0xe3a18ec31f1832 0xf7a18fc40506ba))))) (q (q (q (q (w 0xc6c38d44eb867a 0x139c48e45cd8d76 0xd7c353482d8736 0x231e208873e910f) (w 0x185c329863d075a 0x23d430448cd8c8e 0x57c03488cd0c52 0xc7409a815102b2)) (q (w 0x4943a48b968c53 0x1a418e88cd11bb 0x23be09a815102b2 0x18a618e86290d71) (w 0x28c2fa806b0c29 0x233431483ad11de 0x1a40af815902a2 0xbe40534629863a))) (q (q (w 0x293a477c629119b 0x152c23c83cb07f2 0xfa419089bf0a9a 0x1a427a831d11de) (w 0xf2c190854a87f3 0x13d418e8089078a 0x1d6a190c3f900d2 0xf944df834908f2)) (q (w 0x233403484f512b6 0xbec01643f98c52 0xc8619083f88c53 0x17921fcc0570251) (w 0xbdc19048ef9782 0x23d608886f48643 0x193a47dc1ff0059 0x9a454849078612)))) (q (q (q (w 0x2d1442f490d8416 0x217e2bd856f0bde 0x244e2bd856f09c9 0x80419380b10869) (w 0x217c0ad8b031226 0x1cb44fe84730a96 0x99c5c582b11832 0x1662058c629084a)) (q (w 0x15bc31887f11432 0x217e180815b8d82 0x55448380b10daa 0x21245894907826a) (w 0xa3c22685bd097a 0x24dc60c8b8504ba 0x53452f890d0e5a 0x15bc15989070d22))) (q (q (w 0x109437b82671716 0x212609a80b10daa 0x1b02483ca050721 0x2c436a80b30606) (w 0x246e184802c9227 0x2c436a89130416 0x247e1e48cfc9227 0x245c3964921886a)) (q (w 0x99c5c589f91226 0x17ba489c4251762 0xc0401649258222 0x814486815b124f) (w 0x10e44c987ef0e5a 0x2e2c4898a5f086a 0x1b5421286f704ce 0x56e39a88490162))))))) (q (q (q (q (q (q (w 0x212405a892113f1 0x21265d882671716 0x17bc489c1530c61 0x212452f81410276) (w 0x99c05886d502b6 0x56e20b85628163 0x56c21a81571249 0x28437b82671716)) (q (w 0x2ec40588611027e 0x2c4308813f10be 0x158c56386908ac7 0x184409f80a10dee) (w 0x15bc18b45638162 0x99c2b18a5e9093 0x217e12e82b48ac7 0x248602c813d0251))) (q (q (w 0x2c430880a10dee 0x113417d8b84924b 0xce41f885bd097a 0x28a41d28b13073e) (w 0x176449285ef0456 0x99c5c5842508f2 0xe96070884a873f 0x10d4318888b0e26)) (q (w 0x184419c81611032 0x158c36a839f0162 0x1fbc1ce826714be 0x17ba1cfc4250bde) (w 0x158c1cf86d5161e 0x297c05086f71242 0xe7e058861104ce 0xc2436a89530d21)))) (q (q (q (w 0xe7c058861105fa 0x158e0ad843487e3 0x4d40a285bd8c62 0x176417e86d48bb3) (w 0x18441338b8b07e2 0x2c65d8839f0162 0x1cb448b899310c5 0x2ec45c5839f0162)) (q (w 0x25fa058c267084a 0x17ba1f8c46b13be 0x2c4c1008223096e 0x18441f8844d097a) (w 0xa3c12e82a515b6 0x2a0448b89bf0daa 0x15bc65e854d126e 0xfc623c80b10d56))) (q (q (w 0x1643b982ff0d81 0x193a212c0b10d56 0x1c4c09a8425060e 0x17bc12283b1086a) (w 0xe9c45187cf0dee 0x202c4df80b10d56 0x20a41f4442587e2 0xc1c32780e113de)) (q (w 0x222c09a86310e26 0x1094218843914b6 0xfc44058735137e 0xb21f8c0b10d56) (w 0xbe43554425860a 0x283c21244b78162 0x218e5ba83908bb3 0xa942a684730ea5))))) (q (q (q (q (w 0x1aac2f78c590c22 0x1bdc1f8872d0162 0x316430849258c9e 0x1bdc09a892502ba) (w 0x1492494c7070c9e 0x26c06983d304c6 0x1844152854b158e 0x1bdc05886ab18b2)) (q (w 0x98e49487070c9e 0x4fc09d89130c21 0x2492131c64f04c6 0x1c1c13185ef0282) (w 0x4ec2de42638c9e 0x27343184525826a 0x15bc21a873502b6 0x14941f8872d0416))) (q (q (w 0x7ba2dec64f04c6 0x165c19d8ba50066 0x26c04f809d07da 0xce030857b0252) (w 0x257c0ae888b191d 0x1b9c0ad80330c22 0x82c37b86ab0ce6 0xf5c29e83f10e5a)) (q (w 0x149422a80b10a7e 0x2762de864f04c6 0xe2c232880301a9 0x5742a683ed0056) (w 0x18444af80b9054a 0x1bdc33986e70066 0x14f41f8872d0416 0x25e422a853f07ae)))) (q (q (q (w 0x149405886ab149a 0x27421885bd0c9e 0x11cc4e4403384c6 0xcc0ab85ef0ea6) (w 0x82c13185250b7a 0x193c1f8872d0ade 0x2c435584250dee 0xcc17c86d48067)) (q (w 0x2982019c0b10d56 0x27dc318409d96b2 0xd4450484170e6a 0x274218840f00e6) (w 0x153428a86750796 0xfc42ba856f0a96 0x12dc36a80331016 0x98e40b8630813b))) (q (q (w 0xd4450484170e6a 0xa94308813f051e 0x193c05886ab013a 0x1cc19a84b70daa) (w 0x26241f880331016 0x17bc04d811080e7 0x17ba292c3a30f12 0x22641e58afb0e96)) (q (w 0x1cc21885250f9e 0xa3c1528611027e 0x202c25b86d5013a 0x15bc32786f70066) (w 0xfc439680b10d56 0x2c418386aa8067 0x1d1a019c03300e7 0x34a4308409d8292)))))) (q (q (q (q (q (w 0x193c0a0873307e3 0x32cc182869100e6 0x15bc01982f90daa 0x18c225bc0b10d56) (w 0x82425b815511b2 0xbfc18286c10d22 0xcc17c86d51966 0x12de05886ab0ade)) (q (w 0x2e421a891f07d1 0xc1434883f10a4b 0x32cc0a08733195a 0xcc44b82f90daa) (w 0x193c05886ab0ade 0x14921f8c4b700e6 0x4fc18b44b782ba 0x184414d80730c9e))) (q (q (w 0x1b5465683f1096e 0x1aac2b7889705f2 0x149601987330162 0x10e40ab87f10625) (w 0x1494105872d074e 0x12dc308813f0536 0xfc417f83050d22 0xbe436a80730c9e)) (q (w 0xcc65688970e66 0xce05886ab0ade 0x1092039c0bd0769 0x120c27d40b180c2) (w 0x93a1dac54d0a96 0x93e2a5828d05fe 0xfc619c852315b5 0x1dc009802f0b2d)))) (q (q (q (w 0x2b1c09381f103de 0x774481401380c2 0x12f4589402f8cae 0x97a0f8c22303bb) (w 0xcc12f4223899e 0x149626d825e89f7 0x21e22cbc2230d21 0x10d410286310272)) (q (w 0x1e6413883a70bde 0x133412f45bd826a 0xcc49c87348caf 0x1a4426782f70d82) (w 0x16f62de872d05f6 0x13ea339c1350869 0x1b5427dc7350b0e 0x1bdc26685bd0dcf))) (q (q (w 0x1e6420b88090e5a 0x4d40a38631040a 0x1d2e2f785bd0daa 0xc0c1848c810b2d) (w 0x54c318813b0c9e 0x1b5439a85870066 0x9c22cbc74b0b7a 0x165c3968753874e)) (q (w 0x88a2cbc6730e96 0x3cc102474b8b1a 0x193c2f78631086a 0x184409f8149028a) (w 0x4d42de86d50b2e 0x16f60308ba48b2f 0xe323f8c3950861 0x4f43004803872a))))) (q (q (q (q (w 0x40c0448aec90f3 0x244e1cc83908113 0x4922acc55904bd 0x14c016491f8426) (w 0x24a61af83fe924b 0x2ac45c814d11d5 0x161c36248b9814a 0x22e41f049318d62)) (q (w 0x1cfc310478f8f1e 0x162c1928051075a 0x161c39f86349173 0x14424683ad1172) (w 0x1e3a39fc58b064a 0x15bc39f893105fe 0x22ec19e840f0872 0x10c446584f51326))) (q (q (w 0x144440848d075a 0x222a1d6c58b064a 0x13d421883ad137e 0xeb62c5832500a2) (w 0x10c41d689bf0409 0x162c192805109ea 0x7de0fb86d0875b 0xf3c225893f1239)) (q (w 0x14427a89931116 0x228c1d0839b0b16 0x177a39fc325075a 0x15c41c8437b86f6) (w 0x1e3e1d683951196 0x162c60c88ed0221 0x1cfc21a81351102 0xc941d683a706f6)))) (q (q (q (w 0x1e3c19e88bb1196 0xdec465888100b2 0x22e619283ad074e 0x30642378523119d) (w 0xcf445d8479126e 0x232c440858b0676 0x148e19283ad1146 0x231618488c50059)) (q (w 0x53418385230f1e 0xeb41d388b911d6 0x148e39f8435064a 0x22ea39fc56b0919) (w 0x15bc23984791342 0x22042c580510ae2 0x148c0fb83251196 0x222c4b488f68f1f))) (q (q (w 0x228c1d0839b0b16 0x1e3c2918325075a 0xeb41ca88cb0e7e 0x22ea39fc52303ee) (w 0x1e3c39f833d12fe 0xeb41d08523089a 0x162c192805109ea 0x23121d6c8cb1102)) (q (w 0x1644758325074e 0xe542b8835f071e 0x123446583a706f6 0x13d44df87cf0762) (w 0xeb419288a300a2 0x24740fb448d8b16 0xec41e5893f091a 0x13d44df844b0f9e)))))))) (q (q (q (q (q (q (q (w 0xe6c2c583ad00a2 0x23aa0fbc3251146 0xfa404d81110262 0x13d409a81f7122e) (w 0xdec2c583ad00a2 0x7de19288cb074e 0x7dc21a89930489 0x13d41d689bf1146)) (q (w 0x7de192858b00a2 0x26fc0fb885b0861 0x162c02884f5075a 0x12144aa4051864a) (w 0xc9611c899683ef 0xb4a0fbc1f70a99 0xb6440f42d393ea 0xeb657d843686f7))) (q (q (w 0x31621e5c3070d51 0x55c21a448d827e 0x162e02c838e8a47 0x97a39fcad117e1) (w 0x15c093478f80a2 0x67c46e86b890b7 0x129c1bc891c833f 0x22e62ad825e9103)) (q (w 0x1c8a45dc13f1335 0xd3c23448c5990e 0x30e4364446992fe 0x233e2c286fa9197) (w 0x189246ec58504bd 0xf6409248eb8276 0x23de3bc825e91db 0x247632288ef024d)))) (q (q (q (w 0x11040c583030c89 0xbdc4664441861a 0x1bb2220c4410d96 0x1e6407e49318a4a) (w 0x24fe183887a926b 0xbaa0c5c8cd0315 0xc0405342eb85da 0x1c0c29d86a685db)) (q (w 0x250e2308546919b 0x181a4a6c26b1091 0x8dc481495582a6 0x212211bc2010412) (w 0x1c1411b826984d2 0x1b2c01686ed121a 0xc0c17b83010c8a 0x1de45f58441014e))) (q (q (w 0x254c30342378d3e 0xaa61548c3e8ddb 0xb9e17382e90ccd 0xba62a3885f0a99) (w 0x237242fc55104bd 0x82c45d49538aa2 0x1bb622086ec92cf 0x97a4b4c2f7014d)) (q (w 0xa444aa49738a9e 0x1bb434f49558c4e 0x1bb634289690d96 0x1bb40a98acb0c4d) (w 0x25a436580510882 0x110445f46ed8d0a 0x1bb4385497f8c8a 0x23e047824c8ddb))))) (q (q (q (q (w 0x1bf420b89cd0c4d 0x82c12f870b0aa6 0x1a1426784410d96 0x93611b896900a2) (w 0x189a37ec4411595 0x25fc38586fd1282 0x1b2c43d86ed11de 0x9344b480510d0a)) (q (w 0x1bb617b86ca849b 0x93605383010499 0x254a37ec1610869 0x1ed440b487b8992) (w 0x250629f84410d96 0x23e24a9c1551269 0x21742f248f98526 0x24c4342485d82a6))) (q (q (w 0xbb44b4805117fe 0xb944aa4931846e 0x1a7c2208315062e 0x25fe1d384f292ab) (w 0x24724c8c4d504bd 0xbdc028491d81b6 0x141c1678408932b 0x11042428842859f)) (q (w 0x29c1268705132a 0x15444c848438d96 0x1c2c22088169323 0x266e17586270d96) (w 0x266c147854b0f69 0x25a416b80a71086 0x15a424983fc9087 0x266e4c886848927)))) (q (q (q (w 0x189a4cec9910e05 0x1c2417382eb1282 0x29c38087db08fa 0xb9e385824d0e0a) (w 0x29c4ca84411785 0x1302175c2d712d2 0xce40ec881306f2 0x1214241851d0cce)) (q (w 0x934382870305d6 0x217c42182611262 0xb9c180868509b2 0x29c3858995046e) (w 0x9864a0870a83b3 0x1104130885d0c4d 0xc0434286cb0d3e 0x1f411e4261814e))) (q (q (w 0x80c2d4812510de 0x181c11a82e310d6 0xc04322868504c2 0x110433286ff0606) (w 0x13d411b82b70d3e 0x29c38589951262 0x1f63da86cb0e12 0x1c04381844717c5)) (q (w 0x1f2101c4d909aa 0x1a0c41d407d92d2 0x13041c281e4847b 0x199c19c81c3097a) (w 0x8dc11e851f0a3a 0x76423980a71262 0x13643828483090a 0x1f43ed869f031a)))))) (q (q (q (q (q (w 0x265411b899d049a 0x29c49380a70e16 0x13643418a6e8387 0x63426c868283b3) (w 0x8f642f870283cb 0x199c62181e515a6 0x1a1426c818d03b2 0x8dc34f87db0602)) (q (w 0x29c38589951262 0x1c140e181ad08e6 0x13643af41ad849a 0x1f60d6807c8387) (w 0x29c4ca82ed1335 0x6b638182370e16 0x24c43808447109d 0x7660d682ed00fa))) (q (q (w 0x6040c189550459 0x804053870b132a 0x7964b486cb05da 0x110416a83031239) (w 0x9840da81c284c3 0x70e38288010402 0x76422381a308d5 0x6b403e89310e02)) (q (w 0x110443b81c2835b 0x7943658201132a 0x6b44b480a7049a 0x70e17686850d3e) (w 0x21b40ecc93f11dd 0x6b40e182410452 0x1a7c10082ed0d0a 0x29c12687051262)))) (q (q (q (w 0x21b44aa81d8835b 0x1a7c053870b132a 0x8244bf85e48387 0x1f412687050386) (w 0x70e05386ed035a 0x8dc10184bd0479 0x24c4053870b132a 0x1f4126870509de)) (q (w 0x111c23441d9835a 0x1c0427981d9098a 0x24c403e81ad0386 0x1a1203ec24d0e0a) (w 0x1f6053807d0602 0x1872053c7d30ca1 0x18ec0d6c5db18ba 0x4d40a8816102b2))) (q (q (w 0x766186878e8387 0x1ab20f2c4d704bd 0xe8444542038cfa 0x8de17e80508453) (w 0x102211ec1270c99 0x10c2126c405162e 0x4ec430426190aa 0xb9e09f812885c7)) (q (w 0x2f605e80c30b8d 0x194a175c8ad0d99 0x4ec31942ed94e2 0x165c4bb43798dae) (w 0x1afa1c2c6ab0c9e 0x23f2260c71101d6 0x14d412f45a983c2 0x181e2c2861a8bcb))))) (q (q (q (q (w 0xcac19784970dc5 0x186e2988032892f 0x1e3a313c3ab07fd 0xf1c1d7466585f2) (w 0x1c21d7c3df07c2 0x149401640718f36 0x1a0e01985248ccf 0x17bc10480b30e69)) (q (w 0xc240168597074e 0xbf436a83030d82 0x184453f86308d0b 0x165c21c814d0296) (w 0xc0c36083070d56 0x1a1417e86d500a2 0x1cb45e687348d0b 0xc0c36085970d0a))) (q (q (w 0xbf436a8309005a 0x13ec26686f68d0b 0x2bfc1be83f089f7 0x15342a5844b090a) (w 0xa4c39989bf1832 0xfc618286ab051e 0x1442cb87350f22 0xf820fec1fd061a)) (q (w 0x11c4383833b0156 0x12941b283ab121e 0x18c430c86550812 0x3ac06f871f0e26) (w 0x97c16484d701b6 0x1bdc342864f0066 0x1aac0e481fb036a 0x5d44154471860a)))) (q (q (q (w 0x26c389870707d2 0x1640888773070a 0x5d6342864f0b2e 0x18441f483c90699) (w 0x9d4383809b0142 0x1c40ff81871212 0xfc40ba85ef043a 0x1aac342864f08e2)) (q (w 0x1cd416d81fd060a 0x1bdc019830d00a2 0x5d619f801680e3 0xe1404d87070f12) (w 0x1dac2f780590222 0x97c26b871f00e2 0x193c2cb8033060a 0x1cb418680510d0a))) (q (q (w 0x14401986670dee 0x97a038c6f7061a 0x14427d80710b82 0x1c63608033061a) (w 0x160c39680690e65 0xb434187350b0a 0x1c436a86f705f6 0x7be2bb81ee80e3)) (q (w 0x1840f782bb0629 0x31fc36041ef8ada 0x82c0f7407180e2 0x7f604285a283df) (w 0x1ad20ffc2f700e1 0x2b1c016405380a6 0xe16148886e8577 0x97a1f8c47508b9))))))) (q (q (q (q (q (q (w 0x82c10f445d8e86 0x18542a78610843f 0x11d6299803288e3 0x81429144fb84be) (w 0x17a41728ab48a47 0x14436787230c56 0x1cc410586d88b83 0x1a0e43f878e8ccf)) (q (w 0x1b1431a888f0ca5 0x1aec2aa87228d0b 0x1b060ab89bc8d3f 0x148e36083350a45) (w 0x1b0607088ed00d5 0x1ecc2ec8c190c99 0xb9414786c107ae 0x1b0432846cb902e))) (q (q (w 0x1922365c52d0d96 0x1b2e29b86cb0d82 0x14436586c10c7d 0x1b2e5b486c88d83) (w 0x19fc29d83050d31 0xbfc35846cb8d96 0x14ec34c863f0d96 0x1bb6443896a8d97)) (q (w 0x2332254c4a9005d 0x11d41ae835f1932 0xe4a37fc3d717d6 0x1a7437f83ff0246) (w 0x15d42bd83db07b2 0x249a1ecc53b0c76 0x4a41ffc69d00c2 0x14ec17f863b07b2)))) (q (q (q (w 0x2f2415588be87b3 0x6ac60c46ff8a3e 0x11e426286ff001a 0x14b4356863b07ee) (w 0xf5c5f58475088e 0x5545cd46ff8a76 0x87c1ca84390252 0x111c35386ff0d52)) (q (w 0xf5c5f5863b08ea 0xacc45f421f8a76 0x2fac29686ad0c76 0x29bc006853b07ae) (w 0xfdc180802d043e 0xf5c29686ad08ea 0x18ec30e83ff0a76 0x1b041ec82ff0a76))) (q (q (w 0x2934006421f8d96 0x31b409443d98fbe 0xa34182809b005a 0xffe31e853b0d2e) (w 0x11cc18284e10059 0x152429d86970af6 0x14b43618bc90d7e 0x1afc25985370d76)) (q (w 0x1b0c1ff85051792 0x11d422386bd0a5a 0x17721ffc5370d76 0xc1401685231042) (w 0x1a5c1ff82a51732 0x18f429686c30a76 0x1b2c10f86c10c3e 0x1afa1ffc05107ae))))) (q (q (q (q (w 0x1b2c14784a91522 0xfdc29686c307b2 0x65c01683d708ea 0x1aec29d869707fe) (w 0x1b0a1ecc537043e 0x118c1ec852d0a9a 0x87c29b86bb07fe 0xa7c28f8bc887b3)) (q (w 0xffc2548adc87ff 0xa942a644639256 0x1ad462c85ff0a0b 0xb4361863d0d2e) (w 0x14b429b86bb0f26 0x32622a4c53b0d2e 0xf6c35e85bd06ba 0x31b427081290966))) (q (q (w 0x2b7435a8305005a 0x261c2a484730902 0x1b0c1ec84630d7e 0x87c34b86bb0c7a) (w 0x11d429d857b00a2 0x87e365852d0a6e 0xf661eb82f917d5 0xa3406b8305034d)) (q (w 0x182c15287490136 0xf5c5f5876f12da 0x15d416382330a6e 0xf6436782db01d6) (w 0x55447140d78a6e 0xf643608cc501ae 0x14dc32483d701d6 0x35e29b8c9d0e46)))) (q (q (q (w 0xb20d3c8cf0de9 0x16621ecc5ed10b6 0x160c33c43db8136 0x160c37c4463966a) (w 0x1206632864288eb 0x1b42270c56d0b25 0x11222a4c6b10abe 0x119e54583b908ce)) (q (w 0x31522c9c2ff0e4d 0x4e42ef467985fa 0x1b2e14186210c7e 0x1e8237fc2f70e4d) (w 0x1b222e7c5cf0aa2 0x1c0e3688701967a 0x1421cfc535073d 0xc7402843218642))) (q (q (w 0x16f626d85bc863b 0x1e2a383c4cd1225 0x2404447098996 0x1c2e09088468113) (w 0x912344c3350d11 0x14cc2ac4245866a 0x1c7e29c88c88e27 0x1d423afc58d12cd)) (q (w 0x1624497475197de 0x16362c685d88ed7 0xc52009c4db0025 0x1c222ecc30d00a2) (w 0x50408847098a56 0x19ae2c1866a8f17 0x1cec36c87030bbd 0x1e642b98c330cc2)))))) (q (q (q (q (q (w 0xb4112888b0426 0x31ac09a8301086a 0x1dc437f87270606 0xfbc1a284488cc3) (w 0x1f404d83b91516 0x164c2ab85d7024a 0x164c35386ff8cc2 0x41408185cf01b6)) (q (w 0x1aba381c7710e4e 0x164c38185510dfe 0x41408185cf01b6 0x1a9a37fc7710e4e) (w 0x5744de470397d2 0x1e4e03086fa8f23 0x1c0c05586610252 0x1c9c180802d0b26))) (q (q (w 0x4a403086f28f37 0x164c38180ab0cc2 0x1c9c493879b0aa2 0x10241e788948cc3) (w 0x2a2c22486ff114a 0x1f43b883b90a1e 0x164e2ab85930cc2 0x198639485510e6d)) (q (w 0x1c9c2c9830318d5 0x1b8c2af86b28b27 0xaee18082ba8dff 0x1c5a3cdc50307c9) (w 0x17c23dac7150b06 0x18223e9c5f30b06 0x2d8438447db8146 0x1914328864d0c92)))) (q (q (q (w 0x1b0c2c186c48e13 0x10a42c186328fbf 0x4aa214c7b501c6 0x161431748018136) (w 0x16c66f482b8c6a 0x192429b86449087 0x14dc06b86ba8c8b 0x1bc4246860a908f)) (q (w 0x217613e850e8de3 0x13b22d6c51d0b59 0x12ec44084f1188a 0x154c35744ed86fa) (w 0x1b12435c6a110bf 0x1bec329871716d2 0x17fc14d86c290df 0x1bbc07586b490ef))) (q (q (w 0x3ac49448878c86 0xa8615085e8915b 0x232636685530db1 0x23361de82490a25) (w 0x233e3868b690d75 0x19a084c03b0211 0x1c5a033c0050012 0xe2439146398c72)) (q (w 0x219e10588668713 0x1cba03ac0751511 0x238e35486d30526 0x23b634b85390d75) (w 0x762477c2db1755 0x18042fe86130a5e 0x18f42ae8b6291fb 0x1bd22aec6430c8e))))) (q (q (q (q (w 0x152a489c64d00c2 0xb94362491d948a 0x209a3f6c7ed0c3e 0x217e462818d10be) (w 0x24a632385530ca5 0xd601a8109023d 0x42637c84d70e41 0x12be2538b79095d)) (q (w 0x24be07f80fb0f45 0x24c639884cb0e45 0x24fe34b855b0d55 0x2aec0d584bd18f9) (w 0x120c11484770a9a 0x1aba23bc7270f3e 0x155436c49419416 0xb4184823e92ab))) (q (q (w 0x151a4b3c05b00b2 0x320424184770a3e 0x25a6445879e88ef 0x15542ff447788ee) (w 0xeac03a496d8c2a 0x13d42ba83e1075e 0x15dc2db894b1902 0x110c22c40758aea)) (q (w 0x13d42bb80750b7e 0x1e7c1fb8c5f1902 0x2504052857500eb 0x1c2c11f43af8316) (w 0xd5421c8135060e 0x8fa2dbc305005a 0xebc2db80a3060e 0x1a7c239896d082e)))) (q (q (q (w 0x1e7c5cf818b164a 0xfd21d7cc8108fe 0x26c1f083df078e 0x16fc04c85b901aa) (w 0x116421e84430366 0x14fc2ba8577082e 0xd2c19a8c5f09ea 0x2c9434f835908e6)) (q (w 0x11fc3cf8b9f0316 0x152c1d780c70a3e 0x2aa401640999902 0x3562ba85770612) (w 0x2ac59280750d3d 0x8fc0c585751282 0x2c9404c894101aa 0x11fc5cf869f0316))) (q (q (w 0x1d63cf8c8108e6 0x26659287390315 0x1e7c640833b0e9e 0xdac51c40d58e4e) (w 0xd6668d86b48697 0x25b203ac0750a99 0x302c4a043af8562 0xc241828135047e)) (q (w 0x11a413f818b0872 0x320444a847f088e 0x25a419a83330e4e 0x15543cf84170c6a) (w 0x17cc4b38cde878f 0x26f42f943df81e6 0x302c1fac1350272 0xfa40c583df047e))))))))) (q (q (q (q (q (q (q (q (w 0xd6419a8477184a 0x155420b863512d2 0x1e7c20083c70d3e 0x1d4147857513e2) (w 0x15b43ea43df92d2 0x25b2221c5750aee 0x110c2f980a10ae6 0xcd42aa83f512d6)) (q (w 0xb43e186d88887 0x3cc18482fd0be6 0xf7c15f8443047e 0xd6423b8c2506ba) (w 0x1e7c20b863512d2 0x4b444242bf8aaa 0x62c1dc83e919de 0x17cc4b383991772))) (q (q (w 0x11dc6128c8101e6 0x1e7c20b83590aaa 0xafc1e3869f12d2 0x1e7c19d8098825b) (w 0x25b43f68baa8133 0x17cc42c85730db2 0x8fc06f83f51352 0xd6419a856d025a)) (q (w 0x15543cf84170c6a 0x5143b2412d92d2 0xc1436c896d005a 0x4b44a082f9054a) (w 0x1e7c2b684170c6a 0x1d4147855508ee 0xebc358412d92d2 0xebe04d88d2857f)))) (q (q (q (w 0xf1e4bb81290316 0x234c4a082a51731 0x216464d802c87bf 0x205c35843f585f6) (w 0x8fc36283f50887 0xf1c04d83de87eb 0xfd411f8c810252 0x105c30f8075051e)) (q (w 0xf1e096879f1116 0x10e41aa80d50e0d 0x54422143df86b2 0x177430f86c507be) (w 0x17741ac896701e6 0x11dc61283c701e6 0x222c03a828f082e 0xafa1e3c12d0f3e))) (q (q (w 0x26f42ee81470286 0x187c03a83c7026a 0x4b420b84131116 0x25d425740758f3e) (w 0x261c41d412d888e 0x15542f942bf8a3e 0x5cc28943c78bba 0xfa42048a85010a)) (q (w 0x33cc1dc895b06d6 0x200c03a843087bf 0xfd61ac835d0aee 0x32042238c810132) (w 0x11fc06a40998e4e 0x1c9c1ef818b164a 0xfd464080750f3e 0x26434680d58672))))) (q (q (q (q (w 0x1e7c39383651902 0x2641db80d48133 0x1e7c39383651902 0x187c2aa86348133) (w 0xd644b3870681ab 0x293c57d8c25078e 0x1e7c2188405076e 0xfd604c8c8100ea)) (q (w 0x2c9422382bf0259 0x1e7c39383df0316 0xfd404c8c8100ea 0x26615f84ae80eb) (w 0x8cc54583df0891 0xee420480db058e 0x21c5a98170825b 0x36c44288d306d6))) (q (q (w 0x143c2248233058e 0x103c2b385150a16 0x15bc2aa83b9025a 0xb6c2aa889a825b) (w 0x17dc14d865087eb 0x11665ab86168887 0x205223bc7e704bd 0x24122dbc64f081e)) (q (w 0x1a405345b98472 0x1c1e57e863e8b7f 0x151c31d851505f2 0x185c3248c3b0a72) (w 0x105c3298b9f112a 0x11c44584150826 0x194a3eac575081e 0x103c23f854701ea)))) (q (q (q (w 0x3d65b185750ade 0x103c10284590ca5 0x2d8c07a82f90c7e 0x1f5432287b30f7a) (w 0x103c45b40f58c9a 0x18fc10286170ca6 0x12a45178ade88b3 0x2d8c22c83ff08f2)) (q (w 0x84c2c643ff85f2 0x1f56267842488b3 0x119412748158c9a 0x2e415283ed07d2) (w 0x199466a845908cb 0x264c3268989102a 0x18fc1728b0b07fe 0x194c102861705f2))) (q (q (w 0xbe4602863e87ff 0x116632886530c2e 0xb44c880470f79 0x2d8c3298051060a) (w 0x8141ff84590c9e 0xffe17c840f1116 0x1e3a22cc0470f65 0x222c18684590fd2)) (q (w 0x6600c83ff1616 0x11644a284d50f29 0x194c44586470b7e 0x18fc5b184f507fe) (w 0x3d446e40198032 0x6422cc64d14ee 0xb200cc6531616 0x1f0412f46658e96)))))) (q (q (q (q (q (w 0xffc00c8a5f1616 0xffe329864d0b0a 0xffc00c89930b6d 0xb9458c45b78ca6) (w 0x194435b863d0b6e 0x6432783ff1326 0x185c329888b0c8e 0xbdc31e4019840a)) (q (w 0x81430b86b707ff 0x191c32786510ca6 0x1c1c30b45b79116 0x2c2c102840f0b6e) (w 0x16de32788350ca6 0x144327840f06d1 0x81430b863f05ca 0xa942a543698ca6))) (q (q (w 0x1c1c109891c8e0f 0xb9402885b706d2 0x81430b82f90c7e 0x2e5440f43698ca6) (w 0xbdc31e82e10b6f 0x185c329888b0c8e 0xda431d864f040a 0x205626c89268f2b)) (q (w 0x192430d8b0b04be 0x20d63ca80510032 0xb9441a85b70c79 0xda431d87950c7e) (w 0x194c44586470c9e 0x11da1b4c2050c2e 0xda427a85bf1616 0x116400c88550c8a)))) (q (q (q (w 0x66585865306d2 0x178a1b4c4d70c09 0x176a22cc5e91772 0x1af223bc6a90dda) (w 0xff22dbc6bf0992 0x2e5430f45bf81c6 0x193e5c086b901c2 0x1bb631282d90d91)) (q (w 0x97a3cac1bb0de5 0x5042ed483580ea 0x309c350489b8d32 0x193409d862e916f) (w 0x120624086c891bb 0x24762ab82410b25 0xe0e58983831205 0x216a4a5c4471a09))) (q (q (w 0x29e452149678282 0x1cda4b4c447067e 0x13b24bfc6d705b6 0x2d0462744ed9466) (w 0x6ec162825e9323 0x228610288a09337 0x1b624aac9550d61 0xbfc41a499d8f56)) (q (w 0x267e2b9888a906b 0x84a4d0c08511a5 0x117a4d1c135038a 0x2e1222fc18d09b2) (w 0x269653e8b130346 0x17a42b9895115f5 0x13740a281470c16 0x18ac566872292a3))))) (q (q (q (q (w 0x2b324d5c439026a 0x18ac39189ab12a2 0x4d45ea4951882e 0x254438e87990906) (w 0x222c391862b05ca 0x1c761868051082e 0x26e425e81ab0b75 0x228c1998abb15d6)) (q (w 0x151c28f854d066a 0x193228fc9bf0906 0x16ee36985ed0282 0x21e244dc89b0c75) (w 0x174243cc5df12a6 0x21e409f814112a6 0x254642d85e890f3 0x26ae309813f0ca1))) (q (q (w 0x2d642a583d30671 0x26be1478b36935b 0x62a332c3050cc9 0x2db43254847908e) (w 0x18242a986149363 0x9601283ec936f 0x4d44e1c8330871 0xbe410980b90d96)) (q (w 0x27265f7878e938b 0x242a4e8c4db0f1d 0x328412f49d38ae6 0x76c2a983d700a2) (w 0x18bc2668617061a 0x11cc44f862c93bb 0x277444c854711e6 0x18941ca83cf0792)))) (q (q (q (w 0xd342b9843915e2 0xa0c10981db026a 0xc3c31782eb0c2e 0x14a43d24899861a) (w 0x227e26686248f4b 0x1e9644f87a50c65 0x16ac294809f0539 0x5dc2cd823b0b2a)) (q (w 0x6f4473807904a2 0x84434d86590d46 0xb6c2af82c9041e 0xb6c18982db062a) (w 0x1e609285870eb2 0x1d6403c8a190249 0x172a03cc2db0b0e 0x2a2204fc0bf0176))) (q (q (w 0x2f420bbc3b90606 0x25fc18941bd85a6 0x83e29786d70ade 0xc0c184884d0939) (w 0xdac3948177087a 0x27c07f840d06ba 0x15ec1dc88d30176 0xcc29d807d0aea)) (q (w 0x27e29782670a6a 0x14ec03e80470869 0x5de29a803304ce 0x5da108c09f026a) (w 0x2a2204fc14d013e 0x83a0bbca9707c6 0x1b0c108809f05a6 0x14bc133830305fa))))))) (q (q (q (q (q (q (w 0x83e2978651013f 0x2b9c1848345139d 0x1e6c50942118e9e 0x8ee4dc8339069e) (w 0x264428189f905d1 0x11e4108842f126e 0x1a128cc190356 0x9442358695042e)) (q (w 0x10bc60c82110356 0x11e44e08aeb08f2 0x99c29d807d013e 0x8ea04fc5350066) (w 0x270449b833901ba 0x29f206ec4790706 0xc2a003c007167e 0x6ac00382170442))) (q (q (w 0x1f406e8c19085e 0x14d401982670a76 0x2e720d5c09f056e 0x8464cd87cb0456) (w 0x8ee3e5822b0e89 0x2294204833f0a35 0x18cc62883b90e72 0x1e406d80df01d6)) (q (w 0x86c2f886d70282 0x14ec03e857b043a 0x111c394809f0ca2 0x31a429785350066) (w 0xb203cc1ab04ce 0x1ca463480790422 0x15d42bd856f088e 0x194429a803304ce)))) (q (q (q (w 0x80404f852f0356 0xdf43c3833880f3 0x84650981b5109a 0x31a410882c50475) (w 0x99c29d807d0af6 0x194415b85350066 0x80404f852f0356 0x1be2108c02d00f2)) (q (w 0x50462880eb1352 0x17c459a86d7151a 0x87410c82170436 0x14ec03e80790422) (w 0x194429a803304ce 0x1e604f852f0356 0x1b5c3a4826b17a1 0x14bc3288c5105f6))) (q (q (w 0x6ac1338c69013e 0x257428642118ce6 0x5645a5421d8b5e 0x3144297857507d6) (w 0x2b8a11dc26718d2 0x87411d832704f2 0x1e1c4c783ab077a 0xcc133853b00fa)) (q (w 0x3ac03c82b70a6a 0x14bc04f865118a2 0x184a10ec1ab04ce 0x259c5d585f1069a) (w 0x31a410e86d705b6 0x3ac2b78211005a 0x6ac328826718a2 0x1022108c09f0a5e))))) (q (q (q (q (w 0x8441dc8a8f1a0a 0xcc133853b00fa 0x1022108c2b70a6a 0x172a10ec3b91342) (w 0xee4698821d16a6 0x14bc133853b00fa 0x87629a8033088e 0x17c211dc57b0b15)) (q (w 0x19441ca823b074e 0x111c39486f906be 0x314429785350066 0x6ac04f8211043a) (w 0x1e4279423b84ce 0x3144339874880f3 0x19441338211043a 0x26c04f852f0356))) (q (q (w 0x8ec03c846107de 0x99c108853b00fa 0x19442ba88ac80f3 0x314429784470e52) (w 0x6ac04f8211043a 0xcc13380790756 0x14bc0d586f90a6a 0x27e19f888a80f3)) (q (w 0x1f403c80470e72 0x14d401982670a76 0x14e428f888a80f3 0x6ae13380790ef6) (w 0x1442108c85d0a95 0x11a10ec54b04fa 0xcc29d807d0356 0xfa20d5c2670a6a)))) (q (q (q (w 0x8461d9851d0422 0x8741f4423b8672 0x7da10ec3b30a3a 0x6ac21841f7890a) (w 0x228c1d0857e8357 0x9e64f187ce84a3 0x1f403c82510355 0x14d401982670a76)) (q (w 0x105c3c1812c80f3 0x1d8c224872307be 0xcc29d807d0772 0x14e413382b70a6a) (w 0x6ae463862a825b 0x1b3c32488ef1929 0x6ac2a1814b02aa 0x10c421a82790756))) (q (q (w 0x11c391835b0ade 0xcc29d807d025a 0x4b629c82670a6a 0xc5c39882150be5) (w 0x174a0d5c56f17a2 0xf9213ec5e71182 0x2c5410e429d9286 0x16b41f2421d8766)) (q (w 0xf3c2a342c58672 0x2a4a174c43515e2 0x1ca42648c5309ba 0x10d41148438862b) (w 0xf8e18080708707 0x216a1f5c0a107f1 0xbfc038446b8272 0x12160ff86e680e3)))))) (q (q (q (q (q (w 0x1d1a038c0710d55 0x1a440ff86d500a2 0x1aac41a8732893b 0x136c24e82910536) (w 0x1a4402880330dee 0x1b5430885ef0292 0x55c131403383fe 0x165c1d387350872)) (q (w 0xce01981ff0daa 0x1a440198a910e59 0xce0ff86d50b2e 0x1844019829100e1) (w 0x1bda019c1ff0daa 0x1cd2038c69109b6 0x18c42f78209139a 0x1a441c1895302ba))) (q (q (w 0xcc0ff86d500a2 0x1c424288090b2e 0x1276566863084c7 0x1cb44048597082e) (w 0x1a440ff86d504c6 0x1c603884850e6a 0x1c421a81550939 0x1cb401985970e6a)) (q (w 0x1a440ff86d504c6 0x133449c403387c6 0xc340288baa80e3 0x11e4234890283ff) (w 0xf8e0af843884c7 0x11a617c83050cfd 0xbca242c13d07f1 0x82c67c42f397b2)))) (q (q (q (w 0x140e29185d0893b 0x21ea288c4110b7d 0x14ac334451b8a52 0x13442a886130a3f) (w 0x134630a860b0c1a 0x2be44c7849f1121 0x222c1dc8413143e 0xcc4db873907be)) (q (w 0x1854181851f0a9e 0x134440a861305fe 0x79430244d18c16 0x293c1d9827883cb) (w 0x160c0f2451f8862 0x25b430586130a56 0x97a0f2c4d10c2a 0x147c190861b08e2))) (q (q (w 0x181426b81e5086a 0x4c42fb44d18c16 0x1b43ad81628263 0x1b60908047082e) (w 0x17445628ac70bf5 0x26c09a860500da 0x234c098804711a6 0x120c4df8799008e)) (q (w 0x7942688855048a 0x4c639c804680db 0x2824445847b07f5 0x10c41f283c90262) (w 0x796258866a8263 0x86c2fd84db0ab1 0x14a42c189db0c02 0x86c0f284f08437))))) (q (q (q (q (w 0x11c01989930c26 0x81444585f50c12 0x10c42078131067e 0x4c603686050c2a) (w 0x18140a889230bed 0x4d409883a70ba2 0x104428b847116e2 0x79630a86130066)) (q (w 0xb41808a5d0bfd 0x17d40a585f70a4a 0x1744302813503ca 0x160c2388131074e) (w 0xcc30985290c2a 0x17fc17b860083cb 0x19f410dc2e105ca 0x10d4207841d0bea))) (q (q (w 0x4c4451861303ca 0x159a0f2c6150066 0x17fa10dc4110436 0x17dc52e8821124e) (w 0x17d42a1814b0c02 0xe9c2e886050436 0x10d409a86150262 0x10d41f483210136)) (q (w 0x24dc4c989170a2a 0x796238806d03ca 0x256c69381fd0bf1 0x182444583b107d2) (w 0xe6c1d088a303ca 0x15ac30441e58262 0x86e302860d052a 0x235444e88cd15f1)))) (q (q (q (w 0x86c223878711ca 0xecc1f483e50676 0xe5445183a103ca 0x1852036c06d0262) (w 0x1804036860f179a 0xc242fd83030bfe 0x18344cd86148263 0x84444a804683cb)) (q (w 0x325429a820f0066 0x104c44a42118bfa 0x2e84445421b808e 0x97a1fdc047048b) (w 0x133c10883fb1902 0x17ec44e8439115e 0x4c409a83090266 0x484028806d0c1e))) (q (q (w 0x133430241318606 0x13460ec86008423 0x134464a8a0103c9 0xcc18485fb0416) (w 0x32442fa82d9103e 0x3fc021804101da 0x1442fe813101b6 0x84418185ff0c02)) (q (w 0x106183806d0c1e 0x4c666988851921 0x183450085e50065 0x4c4436860b097e) (w 0x17ec43e83070bfa 0x19401d803d0c0a 0x10402a803f00c6 0x144036860f0422)))))))) (q (q (q (q (q (q (w 0xee18185ff0c02 0xcc3ce88050bf1 0x3242020c535025a 0x1d2a02accd311a6) (w 0xc242fe85fb0082 0x1804036860f060e 0xec54e80550bfe 0x158c109403b8606)) (q (w 0x22e2020c03b026a 0x144036860f0422 0xb6c2c640558066 0x1b4307861500c7) (w 0x10429a85fd0c02 0xcc02a85310c16 0x15616c858c8083 0x140a020c0410bfd))) (q (q (w 0x17dc30082130282 0x222c02340658076 0x4c620783f508fe 0xb6c032805117a9) (w 0x17420f2c6010bfe 0x87452c8afb042a 0x10c41ca81e508e6 0x17fc30086150262)) (q (w 0x1b430780410422 0xb6c2c688fc8263 0x17fc300861512da 0x1b4307821100ca) (w 0xebc30441318262 0x4920f2cb69158e 0x794212421d938e 0x14412f8c950c0a)))) (q (q (q (w 0x1942ff803b0bee 0x4c4036860f0422 0x247a020c04112da 0x17dc46984170136) (w 0x1d2a032c0470076 0xc042fe85fb073e 0x1804036860f05fe 0x4c623880410076)) (q (w 0xaec302406580ca 0x38430488d30136 0xec2fb85f50426 0x105c02341e58082) (w 0x196032813103ca 0x1043c784cf124d 0x1832098c06d0c1e 0x154423889b707be))) (q (q (w 0x243449341e58c2a 0x17dc30082ff0bfa 0x4d4036860f0076 0x7940988605086a) (w 0x44201dc04100ca 0xea020c059120e 0x31742fb406585ee 0x5840a885f50ba2)) (q (w 0x10d42a18131826a 0x17fc01d83fb03cb 0x1812108c60500ca 0x1942ff803b03ca) (w 0xe7e1c08ab883cb 0x17d430485b90c29 0xe7c42c85231116 0x17f4108803303ca))))) (q (q (q (q (w 0x1942ff803b05f2 0x163c09841e580da 0xec30281e50872 0x97a098c0650bfe) (w 0x19430284cd12da 0x14bc036860f0b12 0xbe42fe81310c26 0x2b94019406d8076)) (q (w 0x7965f5825e8263 0x182a108ca8b0065 0x16434e436986d2 0x16437c43af8bb6) (w 0x2ac431643f58be2 0x8de11b864b12a6 0x215413b80a500f9 0x63421a81bf15ea))) (q (q (w 0x8dc34a860d0e36 0x13d411c8383089a 0x15bc03483210e56 0x14417c86a703ce) (w 0x160c65b40a58e4a 0x79c35e80a5109a 0x2f7a052c05105ee 0x1caa11bc8af0716)) (q (w 0x1082052c0a50b0a 0x22bc21a838312a6 0x161415886bf0efa 0x14417b8cb70fbe) (w 0x187a1c5c0a50376 0x10d435c81bf074a 0x32dc2c286bf0706 0xbf431e82f91722)))) (q (q (q (w 0x2940dd838b0bfe 0x1bea1c5c05105ee 0xfec4c9447588ea 0x16142f644bf90aa) (w 0x161435444d18be6 0x140e02882f90d5e 0x156632985850c99 0x19611a80a100c9)) (q (w 0xfac31e455f87f2 0x5840a885ff0bba 0xbe44ca8b9102be 0x4d405281bb00a2) (w 0x160c30940a58716 0x1440af838b8c2a 0x1abc2c186ac8ac7 0x1f4c1fc80a10ad7))) (q (q (w 0x5441908563014e 0x158e02882f9026a 0x1f22b7c0a100d9 0x15c40f9457f9892) (w 0x161e190843883e7 0x161c053806108e9 0x1840d345878ed2 0x1420d3c5870ab2)) (q (w 0xbe42b545878a86 0xbf4053456b80a2 0x1a54154844c8b13 0x29a2c7c2f908f2) (w 0x15c42b587d3103a 0x15c44294597814a 0x1df427a811c8b37 0xbf418c859700d2)))))) (q (q (q (q (q (w 0x1c8208ec56300a2 0x1a9218cc7230b06 0x113434a86bb107e 0xbe42b6806909ea) (w 0x265416b80a500a2 0x25ea2cbc1e7023a 0x14423182ef05fa 0x1ed420984348b57)) (q (w 0x13c431988a31182 0x11d42d581e105e2 0x1445a089950fbe 0x160c394811d0632) (w 0x27ac05341e18b2e 0x7840ac81510c66 0x294028856d0b06 0x26542cb87df05ae))) (q (q (w 0x16ae02b88aa83c3 0x1f7c02886350b12 0xbbc17884628b13 0xc645a081e10b12) (w 0x4744ca85970fa6 0x16a40e0411d80a2 0xe9c0288161086e 0x5842b1411d823a)) (q (w 0x22ac31a41e180a2 0x1f7c0d3897b0b06 0x14417e80a705ee 0x8142c342ef8fa6) (w 0xe9c18c87f305de 0x15ac2cd81e10872 0x14417e81a7014a 0x7ce05281f285df)))) (q (q (q (w 0xe9c0df8911024d 0x18ec0758439086a 0xbc602882f90d2e 0x10d43c681bf0c55) (w 0x63432486bb0c16 0x1a540f9882705e2 0xac418e84f5089a 0x78419382ef00d2)) (q (w 0x47417b82fd034e 0x4760f3805105f2 0xbf432480570b99 0x113434a811d0402) (w 0x14417c806909ea 0x1a540e382f703ce 0xbe403484f5089a 0x14408e822b03ce))) (q (q (w 0x69c0c6804e834f 0x15c40f68051023a 0x296052811d0402 0xca08ecbb900f9) (w 0x29417741a78a26 0x14411581c0814b 0x176c2d5861c8383 0x78609e8226838f)) (q (w 0x1afa0f9c2950065 0x20ac342888f0b0a 0x4d40a881590ab2 0x1614392422b80a2) (w 0x15c2ac42958e56 0xbf431d42ef89a2 0x544177822a85e3 0x157c02880a502c2))))) (q (q (q (w 0x5840a884d10ab2 0x14417c813502be 0x1afa115c0a50a06 0x4843988ad10fb2) (w 0x18543c686c48a27 0xfaa289c5130b0a 0x144c281455f827a 0xbf42ac82f7052a)) (q (w 0x8ac0e2882b00a2 0x1df44de4295814a 0xc4402882950562 0x22a214ac22b014a) (w 0x27f445784390efa 0x1f72289c0510562 0xa5426885130abe 0x140c11582fd0ab2))) (q (q (w 0x29602880a50622 0x4f405082ef0251 0x14417e855909a2 0x1614362422b8a06) (w 0x1e3441542958d7e 0xbdc14a822b038a 0x140c02882fd0ab2 0x20b4174422b8fba)) (q (w 0x13d44c9844b0872 0x1a418e8435037e 0xfe2034c0a50456 0x1b42e885f7046a) (w 0x5440b0813505f2 0x115c06900a2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,9187564043223227007144),(5,74961924180243597642252408),(6,8966099522201434030248),(7,810742502202146832),(9,1012658830855564870146263875615),(11,8892371089404626256054),(12,121509457936414),(13,8043618111508726407190),(18,8486470643495065673878),(22,1425454),(23,1121528813870252205),(25,1982578),(26,36558191914900458220800452084559372427),(27,8892398125847945208020),(28,111611974123661),(29,118210386133016),(32,64983821448313937288486929),(34,64078972100324597892792456),(35,133605495619799),(37,6862837357200896417807),(38,6715326495144419672203),(39,12953460790),(40,1572993),(41,6862450030039011680282),(42,6752017273473676345373),(49,6752071343057886732320),(50,56523997393479051893792791),(51,86871284777103),(52,1121484278347079727),(53,562999986703556637),(54,14429650968),(56,563014832191299643),(57,118211795673235),(58,16711630971),(60,132499137585207),(62,14362787926),(65,118210789040295),(68,1053962721878532243),(71,1089987120515678387),(75,1080990366620901488),(76,9187573052624592257192),(78,4722659247634904195089),(79,1040453024656056519),(82,15704530991),(83,136350046101534),(86,716156463526002742),(88,100610615795727),(89,562985691509030944),(94,8855405529915917942896),(100,7933045807684426907800),(103,8043618171432110120974),(106,102265051373596),(107,569518312424362021459212066848),(110,9187573055923462791344),(116,1089990971021205705),(121,13490184337),(122,8966198605240050049054),(124,8855279415932480438384),(126,13423083677),(132,136354877866095),(133,1089998118048161993),(134,355820106770759697),(136,355801964828868625),(139,128655343722619),(142,7896026175310087708686),(146,17594266632214),(147,17594266632206),(148,17594266599438),(149,17044175241230),(150,126451823632439),(151,702645114417717281),(152,1058472919313989746),(169,10537345169),(173,1089998118249488541),(182,91819019944070),(183,247715573772001294),(184,98416089710726),(185,124804368777350),(186,8892371093253386739894),(187,40379986168199147558125788063388024966),(188,92918531571846),(189,95117554827398),(190,99515601338502),(194,194621209362531),(196,13959946385),(197,14362820694),(199,10847144907794660253702),(200,1121523314097250473),(201,9187523510829667803318),(206,72542264287173719743709232),(207,8043618171432110120982),(211,124258908258418),(213,72540862375135072578109472),(214,450657327719861500639225053215),(216,8966135553199758000274),(217,1094498968963309715),(219,8375384824296529354802),(220,132505916399761),(222,614076294640189577247827910688),(223,132505983516829),(224,132506990026881),(225,7121262956100056473654),(226,10738704529),(227,55011880825167410387869727),(230,837765199746654346),(236,67078129041473),(237,864776898683871263),(238,9187564045425672847533),(240,2914833287466218364945),(241,1035898291227639855),(242,8486466144290800091246),(247,304567404733485990960005644319),(248,9187564045425672822929),(249,1053962723623764082),(251,136905372598441),(254,120960977133715),(255,292766964819157017),(257,74960115993963020622987318),(258,14832697501),(259,132505916383377),(263,136347428249630),(264,1017933926738837618),(265,864778000343957537),(269,1094501717876859084),(270,8117553796201465503766),(271,475416732267682800230327599136),(273,576527830432489519),(274,14698152093),(275,2914833287466285522969),(276,132505984000209),(277,1121479878756392984),(279,4243142982560129671193),(280,1117021362663121002),(282,963870386419859479),(283,9187559527529240068240),(285,9187573041627999568058),(286,8855148785696508166158),(287,102265185591326),(289,576527830633791543),(290,1094496220184502481),(293,837769598330101906),(294,66499000698567076326113426),(295,9187428909396083916950),(296,1094507216038977745),(297,1121524415823773900),(298,9150548933144977547322),(299,1117024664621293736),(301,83015275634702),(303,70376932425838),(304,126458267304136),(305,9187564043226314358960),(306,819741997224288271),(308,294653608033182348305372545055),(310,136905573802137),(312,1703969),(316,126458267320529),(318,539789010548616072404778049552),(319,9187573052624995147950),(321,711654512695713825),(323,9150449851752139046976),(325,8854788471889406058528),(334,9187577554025263587538),(336,1035927979517992976),(337,55011437810572915323953178),(340,1121529913448865973),(343,4612235521361185693788),(345,136904701190297),(348,8486213898726973644817),(349,842216563175317526),(351,1121529913650462901),(354,75264598429080214484648136),(359,9039999091788108751027),(360,680106769611423799),(361,1116998272919207993),(366,14765531289),(367,14765531295),(369,4722659249284775665693),(371,292751019887214606),(373,8043645194137707954209),(374,70730204065628346663690270),(375,8855148803295203942415),(376,106115086336030),(377,75264524642091273853288628),(378,477901077003981430194294751388),(391,1085454382084399137),(392,16644964481),(394,74962034730071763123617905),(396,136354877939814),(397,481917598943272974),(399,66499000698525289649135630),(400,136905372213377),(402,4243142982560129671199),(408,15638167753),(421,8966176086146227085451),(422,14765203601),(425,14765252761),(428,12483256398),(429,1035947773277429850),(432,269902967976462551764787347462),(433,12175328519691929477130),(435,968389382095683719),(436,126454038650904),(438,128657693294795),(442,38690238436167345779466269),(444,9150449837458353037343),(445,4243043903368260198426),(446,129207784546474),(447,74962367014719950362837190),(449,16175030432),(450,4353724365611158724633),(452,126456052023415),(453,136349643448344),(454,495439944778072134),(455,495439944778072078),(456,495439944778039310),(457,495439394686681102),(459,8670987639222433071242),(463,9187568551773408469136),(466,409857804741091353),(470,120960507445393),(471,819734300642762767),(474,1121528812528042168),(481,1090000317138518221),(483,102264246067216),(485,131952066560054),(486,7859263322892843270280),(492,72541969292395322546577434),(493,680075981473701917),(494,576523981604839483),(495,1094503916833038551),(496,531472590289027094),(497,13960224921),(501,2029353534884803715089),(504,36574175502955779451183151),(505,4612231017210057261081),(506,1116971880478400527),(509,133605495595217),(510,549489738181591066),(511,106113475756062),(515,14698127393),(527,136355683147854),(529,4243165518152532975642),(530,1499182),(531,1058466323184025754),(532,9150566931049268863003),(533,391830761847857166),(534,4243016880121228550169),(535,1121529914053157045),(543,131957100691567),(544,14362001441),(545,9150296712868308394014),(546,16108044399),(548,15705358563),(549,16242229475),(550,16242262243),(551,4612230989720387510304),(552,136904701452472),(553,277331515939561726010775109666),(555,35969601890166022993207310),(556,8486150840086859743246),(557,16174547089),(558,8855473078960982540406),(559,4353895526037841174575),(561,1116991675178483841),(562,9187528014428556943513),(563,73450877604221746274427030),(564,12281446446),(565,211686226863013905),(566,1121528813870399662),(568,133051108515864),(570,16644055118),(571,594281947732693398967999184927),(576,864778000074915873),(578,211686226594545681),(579,1085494518957547689),(580,136355683680375),(581,1080993112984207494),(582,3210089288933306523673),(585,2596457951153568316700270065582106),(586,1094503367077224661),(587,1053909390396850243),(588,8855491064770176073770),(589,98968060395688),(590,34156102363165156679475231),(596,1121529914053157037),(598,8117414155483744403483),(599,1058470170803470504),(602,8855495625551522644155),(603,1040449723704746129),(604,1121502420356202632),(607,9187564037728017981640),(608,8855419042361449373723),(610,1085496168627437740),(623,136355146301551),(624,4538444013425616412704),(625,4722875449006535335984),(629,4353895520541424082966),(630,1085496717980836020),(636,37783322706010695080042525),(637,1089941486756020311),(639,4280162600086766542898),(640,4243192539750297198647),(642,136904768413849),(644,9187573052623585460403),(648,4612235507614672707613),(649,136899936329857),(652,72544183234994528905068603),(653,563016481593237611),(655,1094507216039018711),(657,1286289),(658,576527830432210991),(670,123314861355260900778098742),(673,14765531293),(674,15704490095),(676,1053947878404218944),(683,16242262139),(684,131951999590430),(686,601708682602395730971864719390),(693,16644055094),(695,968357486459609111),(697,13490135185),(700,85767141990461),(702,475412500584538248063121621023),(703,64684246495680487078805535),(704,68727597850734),(709,4058644027621966602257),(710,824220858578337824),(711,75264524655623513480536238),(712,864777999538044961),(713,15704932475),(714,14942159955973048975366),(716,265729972281516054),(718,544971292731113504),(719,118479158076802384079274038),(720,3219811),(721,990912324880752787),(723,14698422429),(726,9187573050424696651975),(728,4612230989720387518496),(730,576527830633791591),(731,1080992565912526906),(733,8855301933380123099169),(734,355825057190502431),(736,69520318880206195565912095),(737,576527829895405623),(738,1085494518957547718),(739,1080944184179867760),(740,702641815480746012),(741,1116972981198831736),(743,1053922586415644795),(747,391843406298734618),(748,35738154827808),(754,576527830231138359),(771,563017031550378087),(780,121510733349021),(787,950326597691981850),(788,1581102),(795,508942495175229478),(796,1053962167894270027),(802,1035945572643561502),(807,8043618172539943247899),(810,986399382491603098),(811,576527830432489551),(813,819735405792378934),(815,837749804301860922),(816,136355146326136),(817,80273610948686),(818,824225809937866817),(819,1080969472007086127),(822,391845605254864921),(824,576527280475324507),(825,1802273),(826,128108541436114),(827,8855491084563197567006),(828,1053948428160032798),(830,563016481593065532),(833,1053947874109210671),(835,563014831989858363),(836,1121529913986040021),(837,6419876808651683659807),(838,1121529913046376658),(839,1058466873409265803),(841,116009685147786),(842,75264524655623515695136942),(847,126456320450662),(859,4612231017210325721117),(864,475416732267682800230327386141),(869,864778000343892001),(886,864776895597092923),(888,69518842897454580359356447),(894,14765531281),(895,128655343706179),(896,58033051536486213834113041),(897,128655075270710),(899,136905573720217),(900,74962256289207962059456542),(901,6862891382802493988886),(905,576523981604741207),(908,118210990121095),(910,75264118768700493536960559),(911,463901001544753174),(915,15704998011),(924,133605361377478),(925,1080969473349263407),(926,16108011631),(927,4868238873582969729425642809983007),(928,14698561741),(929,131956831797359),(931,4722659247634904252433),(932,409860003831472150),(934,55616786528941771397922950),(935,1094503917638443206),(936,8855301933380122566698),(937,16174424097),(938,8486484160886587252763),(939,576525630872182843),(942,8043483010116975058958),(943,4169256924873861881881),(944,414381198463688730),(946,72541305137525238052282400),(947,8855301932278463569979),(948,1085482419764977679),(949,4464621029225822289967),(950,128657491705979),(951,136354878636151),(952,15705260155),(953,409860003831472142),(954,1080993118353596618),(955,136351656632407),(956,136353804632183),(957,136354878374007),(958,136903493353632),(959,579412159856348615777823473678),(960,1094477525801844870),(962,136355885252793),(963,1094498968695120058),(964,118211527385238),(965,355820106770726929),(966,265742616665235481),(967,105561304514670),(968,14228332689),(969,68172875292687),(970,1053885197717987371),(971,7932820615056929751176),(972,16174882976),(974,127008022716551),(975,14631256187),(976,80273610948732),(977,864771402066083904),(978,9150287690829002579996),(979,128655746261056),(980,4280162589091381600311),(981,576529479699906619),(982,136353804157047),(983,136351656632398),(984,963875885588340800),(985,963870386419589150),(986,136354072633434),(987,117659959001207),(988,4722929496602459209788),(989,1117010367815278650),(990,1117010365936230430),(991,1116992773750186014),(992,131951999442974),(993,355820107844632593),(994,100066228912182),(995,120410952876179),(996,1117025761380720704),(997,1116998272918937664),(998,1089988770453708864),(999,126458267320520),(1000,1094504467595583658),(1001,136349106577424),(1002,12281847919),(1003,414381199000559647),(1005,8043465012764586795031),(1007,136351925149754),(1008,71637378225854510466957447),(1009,56220991170780567198687263),(1010,1080992564033478686),(1011,126454441304094),(1012,128653464559646),(1013,1058472916629209118),(1014,102265050898493),(1015,136905439715529),(1016,1802321),(1017,132506856513737),(1018,1053928081825734717),(1019,105560565874735),(1020,105564794118208),(1021,7084333437505344110614),(1022,1058432781837066270),(1023,128655075172406),(1024,83015208484878),(1025,941312800562167878),(1026,133605092483219),(1027,9150404801458388541468),(1028,16242131067),(1029,133056343752823),(1030,8486340030308973068315),(1031,131957100232815),(1032,4685796233235572398658551666794634),(1033,129206173802669),(1035,562985691307573277),(1036,16107872413),(1037,7932820613957418115208),(1039,517946946456313882),(1040,292759816382890001),(1041,136354877857870),(1042,309520676490623888115099762719),(1044,83015275634714),(1046,8892389117548708970705),(1047,4353949547791886106646),(1048,770176012574310414),(1049,968388829588406417),(1051,9150639008432972570679),(1052,1035933479626268736),(1053,9187577560622870315190),(1054,4612194984015260246045),(1056,616566985868164850988013240472),(1057,4169428079254035619857),(1058,65893320069440621171302432),(1059,69521278372129900352954400),(1060,535964093543481376),(1061,247715023881977881),(1062,9150639005139001606187),(1063,8560329705972183711912),(1064,990912328639144095),(1066,126458670014664),(1067,129207784136843),(1068,13490462865),(1069,211686776753045521),(1071,8486484158688973414439),(1072,4722659249284775673885),(1073,294662978020053707956804640782),(1074,38689795687284129957158959),(1075,279807698286494396312000520223),(1076,36876591447815424003498039),(1077,119858982248502),(1078,463901001410535438),(1079,8043618172537795895328),(1080,4464643520833666670617),(1081,4353949547791953354774),(1082,990912328974688403),(1083,9150422813657874776121),(1084,8892195420977785741343),(1086,1080959577744744497),(1087,15704383535),(1088,1062978719844090065),(1089,3357573164031870754841),(1090,1094495120404332698),(1091,981886983951990811),(1092,129207314784410),(1093,14832853192),(1094,4722911482202070376473),(1095,265729972281516046),(1097,7084252354570109820987),(1098,8966158071747718054092),(1099,136355683942519),(1100,601704751379737547558202122268),(1101,7084369466307731963937),(1103,85769491177500),(1104,114362632364189),(1105,16174973137),(1106,120410617782426),(1107,247715573772009497),(1111,1679520),(1112,995413728840712327),(1113,8154429270512010625174),(1114,136905439903956),(1115,8043618185727237677083),(1116,576525631207882811),(1117,4722659247085215539225),(1118,562999986166915101),(1119,64684246675877797279555598),(1121,126456051982414),(1122,126458467934310),(1124,119859653337152),(1125,1116998272918601785),(1126,1094498968694907027),(1127,569518311391092129759427297311),(1128,4722929492202801815581),(1129,133605361377430),(1130,133605831188693),(1131,1094498968963555482),(1132,4722659249284238778385),(1133,120410617389210),(1134,8855148809891133005857),(1135,6715263390866586460175),(1136,6715398548333900587023),(1137,9150666030035837517881),(1140,355801414938869777),(1141,702604427185627167),(1142,1035930181091385402),(1144,127007620407462),(1145,1099011915513651410),(1146,8854941576133116870673),(1147,9150548930944343949422),(1148,544971293066715168),(1149,792727004046802990),(1151,1085497268072095913),(1152,563012083009732682),(1154,562999985160208413),(1156,391843957598109727),(1157,14698479776),(1159,7933050323380293140618),(1160,711654513233231905),(1161,1080950779504091151),(1162,133605092409491),(1163,1121529364297343187),(1164,1058466323184050376),(1165,1302574),(1166,128655411290235),(1168,355801414670401553),(1170,783669768019501082),(1171,1531950),(1172,119857371635742),(1173,1085494518957400233),(1174,14765629643),(1175,8080538682834816122944),(1176,131956831387759),(1177,475423986523432632772171399199),(1178,16174547101),(1179,136905574195431),(1181,126456723005504),(1182,14228742344),(1183,1089973376619864118),(1184,102266796204086),(1186,576529479699906651),(1187,1121514518809747640),(1188,1040449725516931207),(1189,1094503917570711699),(1190,4390617853758443618327),(1191,9187573055923731357870),(1192,69518547749527408559251482),(1193,16174522521),(1194,105565599522880),(1195,3357699267022003896351),(1196,4612167953620597465117),(1197,14430126215),(1199,1121523314298642585),(1200,37783433278374451018612767),(1201,9003105606939157643476),(1202,409875396927135769),(1204,8966176092743297212554),(1205,508950193568473105),(1206,102264782938136),(1207,1941709),(1208,15906537672),(1209,576529479699947630),(1210,136904701657257),(1211,391843406298734606),(1212,127008022913159),(1213,74962034730089907481411631),(1214,8966176093294126874824),(1216,121510196502728),(1217,9187577560622870356153),(1218,1121523315976364201),(1219,1121529913046130869),(1220,136905439903965),(1221,70728875539728028401917966),(1222,1058466873409683661),(1223,1117026313418997970),(1224,72846414748464225292026033),(1225,1121529364297343197),(1226,1532033),(1227,391843957598208031),(1228,1058466323049701515),(1229,21270183535849729418832093937494523951),(1230,7084126249935339782203),(1231,121510732963985),(1233,864778000075464737),(1234,75264524664630714949877934),(1235,986403230916862106),(1236,355801964828901393),(1237,9150296712871999447073),(1238,1121511219872071829),(1239,833228057832980512),(1240,70729023347846359231479822),(1241,8154023897611037581372),(1242,133605831123122),(1245,1094495670428213395),(1246,14228390033),(1248,1121529914053157077),(1249,118208238633105),(1250,968374535803076641),(1252,1080969471873433647),(1253,120410483171473),(1256,864758206583922735),(1257,120407261913233),(1258,136905372541043),(1259,4612194960923368357905),(1260,9187564044875917402320),(1266,1085495067505336481),(1267,133605361377485),(1271,950328246959071261),(1273,126458467835994),(1274,1116992773347090489),(1276,118211594150041),(1277,4612235521359776063548),(1278,136904768495769),(1279,8966198612941531087050),(1280,1094503917571096746),(1284,1089990971021230278),(1289,1085494518957662409),(1290,75264192600716640523985070),(1293,127008023060630),(1294,8966203116541158547657),(1295,132506990485703),(1296,132506990485680),(1298,133605092925590),(1299,127008022667399),(1301,9150679564477508780242),(1302,1094504467595583690),(1305,1085496717980950733),(1306,127008023134409),(1307,74962366992199751793229870),(1310,1058466873409495179),(1312,1058470172011749515),(1313,127008761258150),(1315,8966180598543021744346),(1316,127008022642823),(1317,986406529585561735),(1319,16175038676),(1330,100063008055350),(1331,100067302621214),(1333,1044962122311000233),(1334,601707171482019217629267410998),(1338,409845160357371918),(1341,36876296263881447094837295),(1342,1121528813870399654),(1344,136905372393641),(1345,1117019164310954048),(1346,98416425255046),(1347,4501298320399858393117),(1348,8966135548799832473746),(1350,1094498968963571893),(1351,73450582456316567458594962),(1355,8523413684433464967302),(1360,1040449725651321031),(1362,8855274904080005603375),(1363,1117026313418735794),(1367,8670987648569556943002),(1369,4169459592354651783182),(1370,4722659249833927499793),(1372,9187568551772603121808),(1375,711647911263723535),(1376,86871082655759),(1379,355810211233259542),(1382,4612194960922563051549),(1383,837756402579128347),(1384,8855274911783164182555),(1385,1085496717980573866),(1386,981902378725728346),(1387,864777994169081871),(1391,810742502202261534),(1392,864790096045736000),(1395,1094503917638443174),(1396,995415378779332754),(1397,132506722140336),(1398,1053962723422060682),(1400,119860995817628),(1402,119860257620124),(1404,7933045807683017572498),(1405,14228791441),(1408,1058466873409249419),(1411,4722875446807511826479),(1412,7896039716350438858782),(1414,133605831123152),(1417,1121528814205984944),(1422,4612231017210392829981),(1423,990912328639144093),(1425,119860794843274),(1426,1035930177131700295),(1427,1121523315976298665),(1428,9150666051479267508390),(1429,869283249371987984),(1431,8707921672960638042284),(1432,73450951463264431780536494),(1436,6715326496793754263686),(1440,1085496168560468137),(1441,134706416476340),(1444,8855491117550761377904),(1447,132505916407953),(1448,1099011914909573335),(1449,133605361377415),(1450,990912328102273181),(1451,4612194984015327404061),(1452,136903225057464),(1454,8855148803289835233310),(1455,133601266884638),(1458,1040418382992457758),(1459,1040418383730794526),(1460,3357663238224448061471),(1461,75264598474127207283736750),(1463,37783433413509929845137437),(1465,810742502202212376),(1467,1053941280395296874),(1469,98967590600782),(1470,1035927975088218151),(1471,128658296397871),(1475,4058499894839288782865),(1476,481918149437243418),(1478,963853886832238615),(1479,517946396499173398),(1480,8633913996085943459883),(1481,14430126103),(1487,1094502817254269129),(1488,1094495120404390089),(1489,1094502817254269082),(1490,4058639521273291726862),(1492,4722875425365692973103),(1494,355810761995763743),(1500,463918595744325646),(1501,13959946393),(1506,1058470171944280203),(1510,4612194960923368480800),(1511,9187573052624927580329),(1512,562985691509096480),(1513,833234654902837280),(1515,13959930001),(1521,1085496717980688557),(1522,15435948079),(1525,126458199982199),(1526,4464621008333423632416),(1527,16107036719),(1528,72542264296171569928200218),(1529,1062978719373934731),(1533,1080949679992610877),(1534,8855419025868774957083),(1537,614073271440088705760091176990),(1539,47757882928914488057135135),(1541,3209999211442194341917),(1542,711631420401696798),(1546,1116992773615968284),(1547,65893541556477990894166048),(1548,136905372786872),(1549,8043744286519219970071),(1550,134702188298408),(1553,8854941594276937990176),(1554,131953878589552),(1556,3800385093794521276447),(1557,136355683164238),(1559,508942496047685664),(1560,136905506594969),(1561,131957099815024),(1562,131956026073200),(1565,1117019162029252638),(1566,1080962878159519856),(1568,864793391291850816),(1571,126456051982451),(1576,1117012566570098778),(1578,1053944577990287390),(1584,8633913938910936162318),(1585,8855491099955487432747),(1588,136351656673399),(1589,128653464657950),(1590,837756396002205711),(1593,1089973375009251358),(1594,1058445978594369566),(1596,981886983952359454),(1600,16241868923),(1601,1116994974384054330),(1602,119856432111632),(1604,136353804116046),(1605,8670956114573656211590),(1609,1117024661198004336),(1610,1035927980054863896),(1611,981886985562972214),(1614,1035947775424913498),(1615,1117012568717582426),(1617,1117024663345487984),(1619,1117019163908300858),(1620,1022435325195247754),(1622,136355684073591),(1623,1080990362393010288),(1624,1116971880411979792),(1628,133056342974542),(1629,1058470170803527819),(1631,117655999504470),(1633,1080990368768385136),(1637,118207567487111),(1638,1117010364996706320),(1639,15705358447),(1640,4612194984014454841361),(1643,8043618171438351753274),(1644,1080990366889271354),(1645,711654511353274393),(1646,8855148809891132743705),(1647,4169428079254035374094),(1648,539798077934985043193031524410),(1650,15436054639),(1651,8633724803119682150415),(1652,8855148809893817745441),(1653,131949650665584),(1655,1094492920441208988),(1656,1094501167986827464),(1657,1094495670428688586),(1663,680086977596620831),(1667,1080966173405634672),(1668,981871590654828571),(1670,120410953146515),(1672,981890284366291008),(1673,1080983769819603056),(1674,1117026308049682566),(1676,126456320352314),(1678,837756400364281871),(1679,1094495120404177043),(1682,594258976740082588723840286750),(1683,990912328639283339),(1688,1053963273782313099),(1699,1085494518219350199),(1701,725148263845945392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d4177816f0ab1 0xc84028815102c2 0x1a5a0b7c22b00d2 0x18ec4708995111e) (w 0x79c17c816f0c3a 0x5440ac8161026a 0x1f4a034c06900a2 0x10e41d3847503c2)) (q (w 0x15ac02882fd014e 0x5be03483110716 0x7860238b9f1115 0x5443e983eb014d) (w 0xe2c0b7813502c2 0x1a603480510ad6 0x2cba053ca470065 0x2cba0b7c2f7088e))) (q (q (w 0x2ac03e422b85ee 0x1a416e8050852b 0x22c41e8874c85d3 0x140403e88af15e2) (w 0x254c0b7843d0066 0x118c153822b0f32 0x7042b581e705f2 0x1ed447f89950fbe)) (q (w 0x1a4028815f0706 0x5be17480a50622 0x118428083e500f9 0x14417c84a7087a) (w 0xff4019835d0ad6 0x81452383c90852 0x13c42778a211146 0xba4207816f0442)))) (q (q (q (w 0x57c2b683830f6a 0x1444ca87df014a 0x1d320b7c0690622 0xa9c06980d9002a) (w 0x56028815f08c6 0x540c082ad05e9 0xce41d384e907a2 0x1e644a9843507c6)) (q (w 0x5bc25e84bb05ee 0x294028806902be 0x47423a40158622 0xc6442a83950ed2) (w 0xbf43cc82dd07c6 0x144034815f05f2 0x57c28980150622 0x2e3200ac05100d2))) (q (q (w 0x19b42fe40698ade 0x14400a8628814b 0x97a028c8f7002b 0x4763bd80d9802a) (w 0x142c987810aad 0x2454019416f8012 0x1b4428d86d28383 0x271434c42218db2)) (q (w 0x37c27a881f0f9a 0x188436c82e10c7e 0x1c1c28e89bc8457 0x27140c5852d06f2) (w 0x1b2c31f8135056e 0x11c1a642a78426 0xa9c3d882ad93a6 0x1b2c09a822b0066))))) (q (q (q (q (w 0x1334364422b8426 0xb7600a899c854f 0xb74153845b0da5 0x1eaa174c6cb026a) (w 0x8ac17442ef802a 0x1ef44e287be8457 0x2bec28e854a85d3 0xba4156843b1612)) (q (w 0x1102174c13501ea 0x4ec10982ad1132 0xba44e981350d96 0xba610986cb026a) (w 0xbe017842f000d 0x1ec217ac7530d95 0x8ac35882ad05fe 0x1b2c09a82f505d2))) (q (q (w 0x251417542e98426 0x274c15382f583b6 0x1b2c10982e90da6 0x2512153c015026a) (w 0xbd2188c015099a 0x237431289d3099a 0x84c17482a70276 0xa9e00a81350d96)) (q (w 0x1f044e9892904bd 0x4d4365821305d2 0x1b2212fc2a7002a 0x641a642a791d6) (w 0x251218cc79905eb 0x1d4c12f431d802a 0x54249425f8d96 0xde600a85248643)))) (q (q (q (w 0x1bec37788250d69 0x18521c5c79f06f2 0x1bca1e8c60d0aa2 0x1c6a1f5c6fb0aa2) (w 0x540f243f98aa2 0x17a40a086ce83cb 0x10be00a85c28853 0x1ac2115c22b0d61)) (q (w 0x545d4443d8a32 0x1ad43c6862488c3 0x118e32186050d3a 0x11d600a84cd09c9) (w 0x124e2ea813f0ba1 0x124c0a481410bed 0x129e16d881e8927 0x1346223882d12f9))) (q (q (w 0x23ca272c0150cad 0x1092274ca2b0a42 0x542f244ef89b6 0x140e3e880328a03) (w 0x1bea289c0151171 0x111c15f45218aa6 0x149600a8972857f 0x90a0f1c01503c5)) (q (w 0xee40194243802a 0x90612080328773 0xca286c50d0065 0x143c019450b8a16) (w 0x111e22380328a1f 0x11322acc7810065 0x5418b444d89ea 0xf1627a83c4862f)))))) (q (q (q (q (q (w 0xca2a0c0150a81 0xedc01943b38766 0xefe1df8032876f 0xca1dec3bd0065) (w 0x542b445078a0e 0x158e00a85648abf 0xca2b2c0150acd 0x924019451d8a3a)) (q (w 0x91e12380328493 0x1ee2189c0150625 0x13d43e64567802a 0x15ae27a87c88ad3) (w 0x112a2b6c8850065 0x13d445a444b89ea 0x15c646b80328adf 0xca2c1c98f0065))) (q (q (w 0x28ac019458593ce 0x162627a8a088b0f 0xca2cbc9c10065 0x1d3c019459b943a) (w 0xdd600a83748b53 0xca2d5c0151119 0x235401945af946e 0x16fe4da80328b73)) (q (w 0x19c22e1c01511a1 0x13d44c945cd802a 0x17964a780328ba3 0x42a2f7ca2d0065) (w 0x1ce4019410b89ea 0x9fe13f80328beb 0x3a22fcc4f50fdd 0x258c01940e989ea)))) (q (q (q (w 0xf0e27a83c28bf7 0xca1eec01507b9 0x26ec019437f86fe 0x184654780328c1b) (w 0xca30dca8d0065 0x27fc019462d9076 0x195e00a88d88c63 0x2622334ca6d0065)) (q (w 0x543ab466b89ea 0x19fe00a8b068ce3 0xca342c9830065 0x2a9c0194691961a) (w 0x1aae4be80328d47 0xca36acb530065 0x1e1c01946e796a2 0x1c6e54480328def))) (q (q (w 0xca396cba30065 0x234c01947339742 0x1ce659880328e6b 0xca3a2c9870065) (w 0x2dac01941b18362 0x1d3650080328e97 0xca3a7cbcf0065 0x54601475396be)) (q (w 0x1d1e00a87468eaf 0x225a3acc0151569 0x13d4405475b89ea 0x16d600a85b48ec7) (w 0x32e23c0c4f51959 0x13d4615478389ea 0x1e3627a8c808f0f 0xca3cdccf10065))))) (q (q (q (q (w 0x1a2401947ab99de 0x6ce0d980328d13 0xca3dac4f51571 0x13d463947b99a2a) (w 0x1f3668f80328f93 0xca244c4f50911 0x12540194047808e 0x1f466798032892b)) (q (w 0xca3e9c8950065 0x142401947d9900a 0x107e27a841e8a13 0x1c4a3eec4f5122d) (w 0x340194713802a 0x1f7e00a88ba801b 0x2d0a04ec0150139 0x5417147ef89ea))) (q (q (w 0x201600a886085c7 0x138a405cae70065 0xaa401944e3802a 0xb3e16780328553) (w 0x13ee27a801509f5 0xca254c4a90065 0x13d4404446788ce 0x155e27a85569013)) (q (w 0x1d92238c4f508e1 0x16b40194765802a 0x1a3634680328b5b 0xca07ac0f50065) (w 0xf7c019455d8aba 0x205627a893e87bf 0xca1a5c34b0065 0x264019481d919a)))) (q (q (q (w 0x209e4b480328133 0x88a415c94b0065 0x5422e4223802a 0xb16162803288bb) (w 0xca0bbc1770065 0x2894019425184a2 0x20ee00a8864906b 0xca047c4f5011d)) (q (w 0x544cd40dd81ba 0x56e27a815a802b 0xca28fc51f0065 0x914019421b8436) (w 0xfee1fd8032848b 0xca1cfc4f5073d 0x784019423b8476 0xab6156803283c3))) (q (q (w 0xca017c02f0065 0x30c401942e985d2 0x97e12f803289eb 0xca268c4d10065) (w 0xafc01944e989d2 0xafe4cf834c8067 0x3623b3c7670d7d 0x11942a6483f97de)) (q (w 0x214e66780d888cb 0x36242ec73d01b1 0x111406c48618aae 0x21ee28a856490cb) (w 0x362442c4d301b1 0x14e406c488d988e 0x22561dc8aec9123 0x1af244bc93b01b1))))))) (q (q (q (q (q (q (w 0x36244cc6b509a6 0x21fc06c489d8912 0x22ae26a802c9153 0x1a2456c07901b1) (w 0x203c06c48b182be 0x18ec17e8698916b 0x22ee092863a9173 0xb4a170c2e10f89)) (q (w 0x1aba3e2c151029a 0x13c19348c18a4a 0xc9e0a58224809f 0x4e42fe834d0bb5) (w 0x187417e863b026e 0x23361368778918f 0x13c3be82d70405 0x1a5a101c6af026a))) (q (q (w 0xac435682f7163a 0xab421c8afb0406 0x80e20786af026a 0x1aa435088cd0621) (w 0xe9c4e983cf0d3a 0x80c357813515f6 0x4dc2fe81390bb6 0x187409a88c70872)) (q (w 0x19ea101c2fd0c76 0xe9c354830908c2 0x1abc172828f0872 0x176c09a813b0c76) (w 0x18741018699028e 0x27e43bc831c8623 0x136c57883c90efa 0xd3435783090cf6)))) (q (q (q (w 0x17f415f869d0d42 0x4d409d863b028a 0x80c34c81470bb6 0x54c101c3110c3a) (w 0x1186045850e8623 0xeb23bec94101b1 0x10ea089c0950226 0xa6014820500de)) (q (w 0x16a2037c4b309c5 0x1a9403786a709f6 0xc2433d805b19be 0x1a7403e8553099a) (w 0x1e5c3508215072a 0x2eec1aa834f06ae 0x254c10284170d52 0x1abc09a86991136))) (q (q (w 0x19cc18885db0406 0x1a9c2c085a88877 0x8343b5806f0d4a 0x12e435682fb0cf6) (w 0x13341aa834f06ae 0x10ec35786a90752 0xe041ca83110bb6 0x80c4a9869d0ce6)) (q (w 0x11d2106c43b07c6 0x337c352846f08e6 0xfb4354807d0732 0xbf434c820912a6) (w 0x16c056801f003a 0xc2433d83110bb6 0x80c10680910cb6 0x43c1a9401d8d3a))))) (q (q (q (q (w 0x4d4056801d0266 0x144a00ec203041a 0xf401f874d0a66 0x1ab433e8586807b) (w 0x10e445789ad081e 0xf409980cb086a 0x1f41e08cdf0d4a 0x16c1068091012a)) (q (w 0x3b411282db09b6 0x254c3548cd10d4e 0xc2433d82fd0d32 0xc0c34b81350406) (w 0xf618885db0d5e 0x10d421c87890409 0x80c09a803d016a 0x143a00ec69d003a))) (q (q (w 0x1e1403e83c10e26 0x1a8415880cb07da 0x81420b804f069e 0x92c21a8439022a) (w 0x24c04a813505ee 0x133444d820d0122 0xc4400e89530d52 0x34200ec69d0406)) (q (w 0x52445c403d8226 0x3f2027c5db027a 0xe8c02740938bf2 0x4d421a8439040a) (w 0x7600e85fd0406 0x13e00e81bd0d31 0x7418087470cf5 0x32e4108926815b)))) (q (q (q (w 0x16c02c8a670cf5 0x1de4244804681db 0x154c26680d9021f 0x228c35086a90d3a) (w 0x10e43578417083a 0x1a9a089c14b086a 0x154c20785ef055e 0x1aa419386a10d5e)) (q (w 0xd542a38515037e 0x52c21c8435040a 0x3b466f41158226 0x18c4261811481db) (w 0x1f407686a5115e 0x6fc34e86a9008e 0x148c2ed8327086a 0x16a41b641158296))) (q (q (w 0x1f407686a5022a 0xd3c34e80470d52 0x10d410281bf06aa 0x10e429185db064e) (w 0x44c21c80930296 0x153c35740938296 0x1a7426b80d881db 0x3b60768c470d4a)) (q (w 0x176c1ca80410d39 0x1f4291815b0862 0x18ec00e88c10a66 0x1aba089c0ed0126) (w 0x45660c828f17a2 0x13c3574149803a 0x150c34b86990292 0x19ec076815b0602)))))) (q (q (q (q (q (w 0x1334354895309b6 0x442027c1130d3a 0x254c0278111846a 0x1aa429185db003a) (w 0x18ec089869d099a 0x133434e404f8126 0x7405941138d52 0x148c2ed86af042a)) (q (w 0x5242a186988293 0x105c3b986a08293 0x7435483af0292 0x148c34b80930c76) (w 0x744a988be8293 0x18ec29183af0292 0x105c02341bd8126 0x293c2cb851e837f))) (q (q (w 0x13c0de8203837e 0x148c1d741498292 0x18ec00e8773037b 0x176a106c6970126) (w 0x102406d89a90a46 0x18ec00e807d0772 0x85602784170126 0xabe35484cd0ef9)) (q (w 0x6f604981bd0c75 0x4a411a8953055d 0x8541eb8777037a 0x18ec00e820d0d42) (w 0x52634e81490126 0x6fc03e821f01b1 0x24c00e82f70226 0x154c0a482b7009e)))) (q (q (q (w 0x1a8421a89530d5e 0x6fc45f41bd844a 0x856180884e841b 0x18ec00e83af0419) (w 0x148c21a804f0126 0xb4c05641bd837a 0x1a6429185db0292 0x2b60de815502b2)) (q (w 0x7434e82030221 0x148c2ed80930c76 0x13c05681bd02aa 0x18ec00e8040815b) (w 0x1a741cc84cd0126 0x148c2ed80ad0d52 0x6f40aa869d0222 0x18ec00e85230bb6))) (q (q (w 0xd945aa40938126 0x44603c8c82815b 0x1f20dec07501b1 0x136406c420d92ee) (w 0xdb650f85c48623 0x1be21c0c293171d 0x207a1f1c8cb0a82 0x1db406c441d9a12)) (q (w 0x11be63c80d88877 0x7223ac4cf0a01 0x20fc01644b3860e 0x1cd2261c3090973) (w 0x21e3088211010e 0x54417089fb0d31 0x153421c80cd15f2 0x187435787030b06))))) (q (q (q (q (w 0xce420787330126 0x1cb42b88409114a 0x92437385150772 0x54622480870422) (w 0x21c10882cf0dcd 0x196c4cc8150859f 0x1cd445286d50fa6 0x21c10882490772)) (q (w 0x41436a866882a3 0x16e40a84249810e 0x1e6a0a8c2cf0492 0xee41f78341068a) (w 0x26c05f88ba8493 0x102406d801d0492 0x21439a42498772 0x10c124865b059f))) (q (q (w 0x10e1dc87d10812 0x1a5c31d85990c39 0x196c4cc80ff0696 0x26c36a801d010a) (w 0x1a5a124c3b90e6a 0x2b1c33d83010b32 0x2ec31d80930c3a 0x9242b6836b02e6)) (q (w 0x26c36a8151003a 0x1592124c69d0e6a 0x27c22442e1881e 0x92402185f502a2) (w 0x24c15f81ac8087 0x48411a8697003a 0x145c2d541518086 0x24dc12e8006835b)))) (q (q (q (w 0x85e10c82171832 0x36210cc4cd0d0d 0x88436b42498992 0x6b60d685fe8443) (w 0xd2e07d80ff0cbd 0x138e3f688930db1 0x36227dc55101b1 0x14a406c45418996)) (q (w 0x159620b8b1e8a8f 0x8922d5c4cd0a25 0x191406c45c582ae 0xb44558ce68bdf) (w 0x184639380d88bfb 0x1ac232dcc6b01b1 0x362271c4e30fda 0x12142f946699252))) (q (q (w 0xc0422e44858c2a 0x19ee44886488ce7 0x23b2343c74906b5 0x88c3264713825a) (w 0x10062008ae88e67 0x20fa3b5c42f00f9 0xf1402347778a6a 0x1e265f78628878b)) (q (w 0x30323cbc78d01b1 0x1f4601688ab09b2 0xcbc19589010dd5 0xa3c42480d88fdb) (w 0x1b842ce86e91832 0x163c4c8459d90da 0x1ba22c7c6951626 0x1674363858f0486)))))))) (q (q (q (q (q (q (q (w 0x79c133886d0dc2 0x125c3f686e50962 0x22ac53d44978922 0x1bfc197832b005a) (w 0xbdc17d86b30922 0x1acc37f88ac8963 0x163e26984910602 0x18424b820305d1)) (q (w 0xc0c06e86410402 0x14ec35986e90dba 0x221403c85350a5e 0x1b6c2c7802d09a6) (w 0x16f432040798962 0x1bfc181832b0652 0x1b6c2c7802d00f2 0x8042ec40798922))) (q (q (w 0x80e1d38bd681bb 0x1a410189210bc1 0x1aca101c9530c06 0x16409c8301111e) (w 0x180c17281fe85d3 0x5840ae86eb0d8e 0xba42f083a70872 0x80e36d82030c46)) (q (w 0xcb4197855b10d1 0xcac19485bc85d3 0x80c196c6810db6 0x80c18186408407) (w 0x13b40c18b2e892f 0xc2437b83390976 0x111c10186410b36 0x12c624b80790dc6)))) (q (q (q (w 0x47c36f88bd0c45 0x20404585b90ae2 0x1a8c37583390496 0x60c0e981d509da) (w 0x140c1b689a5165e 0x1acc22382670656 0x1e43718309092e 0xd1a040c2030c82)) (q (w 0x1f8424d8a97090e 0x12f425d84470d46 0x139c3488036823f 0x179408f8181109e) (w 0x190413383090102 0x1e437184470406 0x14d417440798962 0xc0c359407980f2))) (q (q (w 0x1e6101864100f2 0x364040c5550dd5 0x1acc03c86e10a72 0x36c414411f8602) (w 0x135c36d41d38e6a 0x47e03c86e1023e 0xca408f845f0d01 0x1e43708539065e)) (q (w 0xe540c485e080f3 0xe4c1c6864100b6 0x133c19583290b7a 0x1e437286810db6) (w 0xc0404086b280b7 0x133436d408180b6 0x1e4372808101b2 0x206401843080f3))))) (q (q (q (q (w 0x15ec1958329008e 0x14d429d86dd0db6 0xcfc11d411f80f2 0x47c2c285f50602) (w 0x14ec37086e90dba 0x1e429c85350a5e 0xc1434d405b80b6 0xc1c320832d00b6)) (q (w 0xdba02dc05b0d36 0xb34257807986fa 0x142c0d3871b04b2 0x1400185a90352) (w 0x47e098819b088e 0x1a44284882d06fd 0x16a422383350b7e 0x7562bb81ec8313))) (q (q (w 0x31a4628806b1829 0x36426d83e283db 0x14543f581d503da 0x8b4286830302ae) (w 0x74410083230e72 0xdc27881b51022 0xdfc1be839b086a 0xf0402388270672)) (q (w 0x61c08f83ab0312 0x111c2d481a908e6 0x6640168003000a 0x24f201bc1310336) (w 0x18b423f80990a3a 0x16a40d48447006e 0xcc201bc1310336 0x1bdc1be8339008e)))) (q (q (q (w 0x16a4098830103f6 0x47e01b8447152e 0x2438d81890781 0x7ec3a6837d06de) (w 0x111c54b81310602 0x69a08fc11f006e 0x6260988447050a 0x4c422382850b7d)) (q (w 0x20c1e04199823e 0x47c09881890332 0x60c35140838012 0xbfc0b681cd048e) (w 0x47c0cb8037088e 0x24b20c4c0830262 0xa140d383391302 0x6a4223847f0132))) (q (q (w 0x47c2d481310312 0x16fc123816c8313 0x62403c874c832f 0xdc08f8083032e) (w 0x161a01bc4470262 0xce4521827b0a9a 0x161a03cc44706fa 0xf0403c871b0326)) (q (w 0xcfc1b780090362 0xdf43a6833906a2 0x152a03cc037088e 0x20e03c851d0d0a) (w 0x131c0bf848f0d55 0xdbc0018346823f 0xdc1be874d0766 0x6262238079066a)))))) (q (q (q (q (q (w 0x4d43f587690251 0x10d418184310136 0xd1c38d85af07d2 0x1f84495847d14d6) (w 0xdf42818ad3183a 0x16fc2dc8335006e 0x13a4223850b00f2 0x1c6a0c9c0830312)) (q (w 0x2ca42478289042a 0x131c08f817f07d2 0xcd41be85030326 0x20c22380790b7e) (w 0x241b740798312 0x111c1be874d00f2 0x2204053843080f3 0x111c3484083888e))) (q (q (w 0x134416686f6814f 0xcdc2df8631014e 0x20c2518447066a 0x25c404140a780f2) (w 0x240e64189814e 0x307442781b105fe 0x2bac2fd81a303ea 0x290c1a8833f0c62)) (q (w 0x128c01b84470666 0x29c03c808303ae 0x2bec21840378312 0xb42ad805280f3) (w 0x27c1f24053860a 0x49a041c8750776 0x222405680db19b6 0x1e342ab8809082a)))) (q (q (q (w 0x27e238854f0ca6 0x336c053c4170865 0xce44788129026a 0xb42388061013e) (w 0x194c04d8301016e 0x1e7452483b10d26 0x1e3440487a112b6 0xb5204fc54f0df6)) (q (w 0x131c0c18813011e 0x12ac1c3878d05fe 0xe8400b408f8aae 0xce419f808f05fe) (w 0x28f425583b1070e 0x72c082836b1332 0x155c3c68809013e 0x5e3c688090106))) (q (q (w 0x109a011c0230691 0xf942ab88090762 0x1212011c0170046 0x11c43af86d910b2) (w 0x1e8405f80b70ca6 0x26c675854f0d5e 0x2b1c2b28cda8107 0x2bc05d84710ca6)) (q (w 0x8c37d80830776 0xc0401688090136 0x1e32011c54f0f1a 0x20c455740838606) (w 0x1841f683410672 0xec42bb80830ca6 0xc04016818d07d2 0x1c8c3c685570896))))) (q (q (q (q (w 0x20242a786af002e 0xfa41dd87a10df6 0x8e2a788090046 0x4d42f980270089) (w 0x212c093846b0c2a 0x12d42a783370c6a 0xb42a786fb00c2 0x155c00b844b0602)) (q (w 0xcec5d240838f1a 0x20c1ae840307ce 0x40c07b80db0aee 0xc0401686fb00c2) (w 0x20243c681010ca6 0x1bec03088010a9e 0x40c08087a10ca6 0xc04016802301b6))) (q (q (w 0x153c357878d1012 0x20e09a83828047 0x5c2258a331495 0x2b1a047c8090aae) (w 0xbdc36c409f827e 0x1bec04fc09f0203 0x2dc05f84710ca6 0xc04016808f0136)) (q (w 0x8c2a7878d0f42 0x11c404f86528047 0x1bec04d80af0176 0xeec1f4854f0f1a) (w 0x1e3401189271012 0x8c1b58cba8047 0x112c3c685571012 0xbfc3c64017802e)))) (q (q (q (w 0xc144924017802e 0x23e09f82268047 0x10c412683b115f5 0x60e404889c813f) (w 0x18042ef813d0c7d 0x1cf40de41898926 0x65e22386a28327 0x18d20ccc3030f3d)) (q (w 0x68e09a8145044a 0x1b6420382fd19b5 0x6660cc81a38346 0x664329813f0201) (w 0x1dc2080c1a30f3e 0xee401b4199806e 0x1afa0d1c34507de 0x1b4c354872f089e))) (q (q (w 0x1cd401b41a98e62 0xc343bd878e8363 0x11720dac1e70e86 0x1e9c06c41cb83ce) (w 0x841a28130839b 0x148c31740218346 0x1aa449083a50bda 0x1bd4326860f05fe)) (q (w 0x1c4404d80b7017e 0x6bc06941a39492 0x34e04881551036 0x1ac1fe807b06c1) (w 0x494208855f0822 0xb4030805f00ba 0x2fec61a823d0602 0x1934248866f0e62))))))) (q (q (q (q (q (q (w 0x7fa02ec7110c5e 0x229a02fc6d30ece 0x1c12035c64d19ba 0x2a1c369407b8bae) (w 0x18bc07d864d05f6 0x1afc11c8d0701e2 0x4920d7c6a90206 0x164c06c82e304d6)) (q (w 0x36c5f7881f1056 0x18bc35f864d0116 0x1b4c46e81030ece 0x2e220e8c0f101f6) (w 0x36c415872518c6 0x3c408187670d7e 0xfa438241d5805a 0x75e04680850a66))) (q (q (w 0x36444781e90bb1 0x193406d805303ae 0x40c3b3862f0d7e 0x3c407d86d311ba) (w 0xb40ea81d10d52 0x2141f48cc283a3 0x309406c408d811a 0xc143a18103011a)) (q (w 0x75668380d8811b 0x25c0818d0710b9 0xb3c03d41d7811a 0x1aa407d864d01b6) (w 0x17b203dc1d7011a 0x19346748139057e 0x3c403d808d8c5e 0x20ac222407b81f6)))) (q (q (q (w 0xc140d740f180f6 0x3ec5f7802c81f7 0x14d40ea40f181e2 0x164c07880d881f7) (w 0x75e045807b1056 0x7b629d87350e09 0xbe4354808503ae 0x40c17c86a901f6)) (q (w 0x7b406c40fb81e2 0x6bc354882b0b26 0x21407d81d1060a 0x1ee078807b0116) (w 0x1034042c44706e1 0x241df81b3114a 0x2f41f4408b80f6 0x14cc078c7050776))) (q (q (w 0x22e00486a90116 0x21c2b688a50109 0x14ec29a8705077e 0x1ec004808b04ce) (w 0x25c65787cc810b 0x3c4354408b9986 0x22a078c5350a66 0x240784085810a)) (q (w 0x14ec44a870481e3 0x69c22382ff0d52 0x140788559077e 0x214045807b0012) (w 0x105c17d805e810b 0x183c3268ac7005a 0x17c20b808c80bf 0x26c05d80af0dea))))) (q (q (q (q (w 0xefc03d84090e6a 0x22e5f7891a80bf 0x3c6317808d0b31 0x105c317808d1815) (w 0x1ec204864d0d7e 0x17e02f8705077e 0x17c0428c250985 0x143c16d887a80bf)) (q (w 0xefc17c82470da6 0x17c35440fb8e62 0x1afc61280fa80bf 0x17c03d8409081e) (w 0x171412f405f877e 0xafc43e40fb8b76 0x23c30780fb0bb2 0xb5417b82d70da6))) (q (q (w 0x129401686f50c9a 0xbfc35483010606 0x17c0028559034e 0x2403d83bf081a) (w 0xefc03d800915da 0x3ee18284b880bf 0xb2081cd07010a 0x3c432641a79392)) (q (w 0x21418081a681e3 0x33ac02f41a785ee 0x746447862e835f 0x10b20ebc2f70b75) (w 0x2b4403541ed8522 0x7d605783e880d7 0x7520d3c1af034d 0x6be02f81a7010a)))) (q (q (q (w 0xf20eacac70849 0x69c08140298052 0xe4205403d80be 0x46c08c81df0052) (w 0x168c0488155082e 0x1afc03d80f1082e 0xe143694029834e 0x1aa411c822502b2)) (q (w 0x2ac014860f00d6 0x1afc042803d0d52 0x1c14326805f034e 0x1ac51a86188053) (w 0x7d405e860f0d52 0x6bc39e840907d2 0x1ec00480290776 0x22c0d74029834e))) (q (q (w 0xdc3a140298052 0xc0c6894039901e 0xb40148bef01b2 0x1aa4382853b007b) (w 0xc2401e405f8612 0xf429a87d8807b 0xf618386a900be 0x36202fc0bb0361)) (q (w 0x1ee014806b986a 0x10e4042c3fb0869 0x24629d87050117 0x1c1405ec0af0381) (w 0x1ee048807a8207 0x24639e80370889 0x17b203dc02900f6 0xbfc26081c5021a)))))) (q (q (q (q (q (w 0xf432680290dea 0x1ec35482f90da6 0x193442d842480f7 0x193426085ed007a) (w 0x55c09a8029007a 0x1b4a08cc2ff00f6 0x55c2f681590196 0x55408c86a900d2)) (q (w 0x32e01e864d00f6 0x1aa406588830d7d 0x4d40aa860f0232 0x1934014871100f6) (w 0xc141ec407b807a 0x32e01e864d0a46 0x32a08cc8250849 0xa401e864d0982))) (q (q (w 0x54c2dd40cb85fe 0x32c08dc13f0c1e 0xbe4369803d0c9a 0x1640eb81288197) (w 0x2ac0a985ed0dea 0xf432680cb0d52 0x1ec207842280b3 0x16426086bf0e22)) (q (w 0x10d4014803d0c9a 0xd5c21c405982aa 0x2bc40d80d30056 0x5540a980590e0a) (w 0x1a447a402b800a 0x17b409e80cb0d52 0xf4326802b0c1e 0x2ff4092402b8a46)))) (q (q (q (w 0xf432680290056 0x1934489812a80b3 0x1b4c057c62900f7 0xac5fe805911ba) (w 0x166014803d0c9a 0x1a404d815d1385 0x193402c80ab0e0a 0x23a42f64059807a)) (q (w 0x2ff431786f500b2 0xf432680290056 0x209427c87d680b3 0x1c4421286bf0822) (w 0x1cc446e862f0c9a 0xa401e82f90da6 0xac02c86a905fe 0x10d409a8bf080b3))) (q (q (w 0x4d442d802d060a 0x40c1a684350bda 0xf4326802b17fa 0x1c92065c0590052) (w 0x2fec39885770642 0x1740d440d38da6 0x2ff438880d3060a 0xe412f86d30c9a)) (q (w 0x32c014806b081e 0x176015803d00b2 0x2fec43d870717e1 0x103c5fe8731186a) (w 0x40c369825f00ba 0x193401580590196 0x1cc202ec029007a 0x1c4412f805d0d82))))) (q (q (q (q (w 0xac317803d0052 0xea202ec0590206 0x22bc5ac851d15f6 0x57c158826d0872) (w 0x2ac5fe80ae8197 0x40c02e82f90d52 0xf4326802b00b2 0x26c0e0405d8052)) (q (w 0x1c444b281250e0a 0xa43268bfd0c5e 0xac674860f00b2 0x2015c05d007a) (w 0x16c2ca400180b6 0x4e02d8012807b 0x217202cc0970ce5 0xaec37a405b812e))) (q (q (w 0xee42b2862f0276 0x17604d82f70da6 0x266410d8c3300b5 0x3e442885c7114a) (w 0x17432680c1017e 0xa639a80290772 0xa461a82ff00b1 0x2441af808080b3)) (q (w 0x6c439286f5008e 0xcec014871100b2 0x5545a4405987da 0x136c014806a80b7) (w 0x17637a8301005a 0x314148814b0ec9 0x4d401586a90c1e 0xac05a805a8057)))) (q (q (q (w 0x68c0238037086a 0xc04016805d012e 0xa417b86d300b2 0x193448982e68053) (w 0x2e4060802d0c1e 0x16404d8029060a 0x62a014c2f70da6 0x99c389402b856e)) (q (w 0x16e090864e80b3 0x44202ec1211389 0xf14574406b84ce 0x25e17c81c28103) (w 0x192057c53b04ed 0x35c01540658242 0x34e26583f08057 0xd206bc52d01b1))) (q (q (w 0x223c31040098012 0x192c42d85ea806b 0x40e43c86ca81f3 0x4d436589d30425) (w 0x18bc32b85ec8223 0x3620d1c6d30d7e 0x2ac41741a78f02 0x7066238860835f)) (q (w 0x1b4435e844f0e51 0x720e1c72b0d4e 0x21c5f541d78a02 0x1e3428041df988e) (w 0x7fe1dc840883f7 0x19fa101c81d010d 0xa3c189421588ae 0x5360a683828437))))))))) (q (q (q (q (q (q (q (q (w 0xb2116c76f01b1 0x1f0406c423d893a 0x9ae3f380d884b3 0x17fa136cd1901b1) (w 0x9ee35a863d091a 0xa1640684d7159d 0x24ec68c80b319c9 0x193408d88dc859b)) (q (w 0x136c314411b8da6 0x198c26685c6859f 0xb5e26d891a85ab 0xde2173c4470e35) (w 0x7245f942e98a9e 0xc0626d831c8393 0xc8637784cd0e21 0xc8e39884cd0df5))) (q (q (w 0xca660c825d126d 0xcae36488cb062d 0x362196c23910e1 0xadc0fd432f847e) (w 0x1b0c2c086c48663 0xd1e2808046867f 0x18d21a4c20f01b1 0x17c21a8c5f30286)) (q (w 0xe7a1b0c6330286 0x213a1b6c5f9097e 0x216442a436f888e 0x216400c4371886a) (w 0xbdc02d437d886a 0x222c31280610256 0xbec0168859086a 0x4dc17c801d0142)))) (q (q (q (w 0x1b4291813506fa 0x5c0f1437f85fa 0x740df815b0a6a 0xb41bf891105f2) (w 0x4d421a82fd05f6 0x14d400b885c86ff 0x254c10281bf0216 0x18ba085c435082e)) (q (w 0x17721c2c6350f4a 0x17c42f98b1d05ee 0x2c741ff41398272 0xe1409c86510ca6) (w 0x10d4207843906da 0xbe400e837f0216 0x2b040954139826a 0xbec1f4802d0136))) (q (q (w 0x641e482f700b6 0x4e43cc82291146 0xdfc0858439086a 0x22c09a82f9003a) (w 0x11d403d410b826a 0xbec17b802d00b6 0xe9c1be88330136 0xafc15680170872)) (q (w 0x7409a837f0216 0xdfc085815305f2 0x1141e683e880f7 0x42e00b80d8808b) (w 0x118203dc2fd00f5 0x5c43514139877a 0x329c06c436d82e6 0xdfe05f8cca86fb))))) (q (q (q (q (w 0x1c641a9879d10a9 0xe3602c80d8870f 0xb45f283070381 0x22820e0c79d0612) (w 0x3bc1f68b230682 0x18821a0c0bf0006 0xe8609785df0286 0xe1c03d806d0682)) (q (w 0xc0e083970266 0xc0c184879d0896 0x270c09a80bf06fe 0x4d404280bf026a) (w 0x160a001c1350872 0x148c0c440858892 0x3f436540bf8426 0xd5c001807b026a))) (q (q (w 0x9c4d141c184e2 0x9e001807b0382 0xe001807b017d 0x105c102808106cd) (w 0x3440028095086a 0x9c09a8003016e 0x4d400180b7008a 0x442001c027000a)) (q (w 0x1f1a002c40700f6 0x19f41b040278176 0x91457d839f06a2 0x10e420784130706) (w 0x236c0368135086a 0x236c27183e9016a 0xdec043404580f6 0xd2c0b985c9003a)))) (q (q (q (w 0x3fc0778307125e 0xc03d804501b6 0xdec00e4045804e 0xc1c497834b0b92) (w 0x1ec06d80ff01de 0x1141dc80270006 0x2dcc15f800e8103 0x5ec0bc8147028a)) (q (w 0x9c00185c902fa 0xfb44d38438801f 0xfe05a8133007e 0x3c01f89bd025d) (w 0x26f42ef400f826a 0x1e8c01f806d0286 0xc03d800f0c42 0x2041128135004e))) (q (q (w 0xe09a80450762 0x4d44574005800a 0x11c0748204801f 0x22cc4fc4027886a) (w 0xe84036403f816a 0x10d403d8027007e 0x4d40078439026a 0x82c00a400f800a)) (q (w 0x4d41a38434802b 0x2fbc183801d000a 0x3c1d38309005a 0x76c329400f84e2) (w 0x187c09d863c807f 0x1f0426682a6808b 0x74271841c8103 0x97c11589c5008a)))))) (q (q (q (q (q (w 0x116007800500f6 0x71204ac3150e6d 0x11602280b5826a 0x1b2c0028135004d) (w 0x1603d800f008a 0x1e5a007c4cd0b99 0x141384045899a 0x2de4d586d6800b)) (q (w 0x1e7a05dc2a508c9 0xf7a001c0050006 0x97c3cf8727082e 0x1e34001800500f6) (w 0x139408d4003800a 0x5c13883a70d92 0x18fc02e801d0a6a 0x1603d80b504be))) (q (q (w 0x10e402ec225004d 0x1ec09a80050d96 0x2044e281d6800b 0xfec00b830f11ba) (w 0x1ec0028439086a 0x4d421c805d026a 0x9e0138438800b 0xe00183030009)) (q (w 0x600085b306c5 0x9da002c2f70ed9 0x1406c40118022 0xb1419a87d280bb) (w 0x2d65e98c1880f7 0xb205fc42f0039 0x12c09440d18322 0x3a63ad80d88097)))) (q (q (q (w 0x1a32077c7ff01b1 0xe2c3fc412f876e 0x30f2099c57b005a 0x50e5bd8007099a) (w 0x16920a3c19901b1 0x1a9201ec18f007a 0x232c192417b94ca 0x336406c417d8d3a)) (q (w 0x19242a0864c831f 0x666049861c8323 0x70616d86b7103e 0x75e35484cb0d49) (w 0x1caa0edc5b701b1 0x1a92102c7310992 0x2fac0de424589ae 0xc3e16d875684e3))) (q (q (w 0x54605581510d39 0x1512187c30f0ca5 0x14843774315889e 0xd062178440866b) (w 0x1b0c1a3cb690849 0x1734361434b8e2a 0x1a2c182848886a3 0xd461a8851306a2)) (q (w 0x1b5c35684a70e6d 0xd864a9806886af 0xd44074c00301d1 0x2742ee43519012) (w 0x254c29185ff10ee 0xc1401689590c3e 0x1ac435e8c830d8a 0x305204ec351006e))))) (q (q (q (q (w 0x8c4049835f0a22 0x1a2c01b830518d2 0xdc3b6806b013a 0xdc3b680d906a2) (w 0x116c081409d86a2 0x48404e8351826a 0xd8e4048546813b 0xbac09f89530c11)) (q (w 0x3142175c6cd0242 0x179a1b3c09d060a 0x6ec3ae87c30a46 0x1ae41b3802d00c2) (w 0xdc38782eb0d9a 0x36404e871506c6 0x1c541b180370eda 0xd8e277809d813a))) (q (q (w 0x254c03485230095 0x187c66b8b6e8097 0x1b0c34b86c50096 0xd8c04e85770d62) (w 0xd5e07583568097 0x3ac14981c10d5d 0xd9e27183128383 0x24c11c836104e5)) (q (w 0xd5c2bd81c106ce 0x18044a986208383 0x1a6436c832d0d6e 0xd8c02583570382) (w 0x4841a8809d0af6 0x2ac0d8818a8097 0x70607581250136 0x134c21280370385)))) (q (q (q (w 0xd44025809d09b6 0x113c38b404b8242 0x1c5435c83050d42 0xb402586cd05d6) (w 0x1bea025c09d09b6 0x1ad437c869d089e 0x21fc212409d8d92 0xec14d82e28387)) (q (w 0x178c29184b70c4a 0xc14644802d10b6 0x1b2437d86f90232 0x48435a8887013a) (w 0x12c37741198096 0x254c15341198232 0x12c153c1210902 0x3c35f404b8232))) (q (q (w 0x1afa08cc6b50d86 0x1cba171c6b509ca 0x762175c48909ca 0xc8406c4357899a) (w 0xd8e025811886c3 0x18ca1bdc3f50ee5 0xdec291805580aa 0xde4212437f8e5e)) (q (w 0x20241bf8529070f 0x1be43ea85cc86ff 0x12c1b1837f0dea 0x1aa4253873086c7) (w 0x12c1b1811901d6 0x20241b182eb001e 0x129c37d400f8096 0x464075800f0d3a))))))) (q (q (q (q (q (q (w 0x1c52007c04b06c6 0x12c00783210a8e 0x195c30e400f9012 0x12c090811a8233) (w 0x139435a42eb801e 0x2024074800e86c7 0x1ea2074c2eb0faa 0xd8c06c84cd083e)) (q (w 0xd8e00184410eb6 0xd8c19083310d71 0x12c17580e9003a 0x1b22007c00f1012) (w 0x1b4c40480e989ca 0x3e025800f0ad6 0x324c38883470d7d 0xbae02586f50096))) (q (q (w 0x1aa433881c10889 0x1afc37a82eb070e 0x3c02587111a26 0x7be0f784248383) (w 0xfbc313852300b5 0x16f41cc833b0bba 0xc140168c6d071e 0x1af41af81d50136)) (q (w 0x2440e081210f76 0x3c01b876d0096 0xb6c37d42eb868e 0x70417586b50b1a) (w 0x1db4025809101b2 0xb2175c00f006e 0x1ae4387830510ce 0x2440e082eb0dde)))) (q (q (q (w 0xbae00780370096 0x26c0ae88350759 0xdec44187490c26 0x1aba198c7790d5a) (w 0x14bc049861d107a 0x31440878c830662 0x1db417580d90462 0x12c0e080370122)) (q (w 0x3c01b4091801e 0x1b345b484688383 0x1b2426682870d62 0x12c04886d31a22) (w 0xbae01b843a8123 0x1ad435f87bb099a 0x24400780030096 0x33340a980b68663))) (q (q (w 0x97c00184410a5a 0x111406c81410242 0x12c1988561006e 0xbaa05bc091001e) (w 0x12c05b8321193e 0x3e048800f0006 0x70405bc2490da1 0x344436b86d30a5a)) (q (w 0x2440018441001e 0x1e3444e400f8096 0x156c1ab872e8097 0xaf42eb40918912) (w 0x215c39641c191f2 0x8441448a851016 0x92622381b10042 0x1b22144c2230d7d))))) (q (q (q (q (w 0xbae2b58c4106f2 0x222c52783b10809 0x343400543219a8e 0x138c2c6400b86d6) (w 0x152198c00f082e 0x25e42e583311602 0x1cbc00786c31a1a 0x2e007800b0642)) (q (w 0x198c4878b93158d 0xdac68689791a8e 0xc14190802d06ca 0x138c33e86c480ab) (w 0x362190c40f082e 0xc8420580db00a6 0x14a435a86bf099a 0x14c2ad80fa80a7))) (q (q (w 0x3c005852900aa 0x5cc0b68b288017 0xdac68689791916 0x2e00780550016) (w 0x36405984db0df5 0x104c23d8aeb0402 0x1e341bc40539116 0xc14016875b0d6a)) (q (w 0x10ac30240558016 0x82432b862512a6 0x4843b483a70bc6 0x14c1bc843101f7) (w 0xc1401680550ab6 0x3c005875b0316 0x2c3ad83868643 0x1bd2198c0550ab6)))) (q (q (q (w 0x1542ad83310cca 0x2e005875b0642 0x15611481751115 0x7f459c8953020d) (w 0x10244ad83e91a4e 0x15452783370762 0x138c06e8aea80ab 0x222c209841708f6)) (q (w 0x184c4a9863281bb 0x1ab405581ed0b32 0x23e2083c18b0d86 0x254c0d6417589c6) (w 0x62c34b86c502ea 0x4840058055020e 0x201c1924107801e 0xebc09341ad8c3a))) (q (q (w 0x37c40f8431074e 0xc920d6c4e3035a 0x6b44a9804f05a6 0x1540c580dd020e) (w 0x41e0058121001e 0x24637c80910d85 0x1ad435f84cd067d 0x44c06c41ad820e)) (q (w 0x138c06f881f0227 0x12240078417070a 0x207c15743218ab6 0x12241c284e301be) (w 0xfa41dd848a855f 0x2e3c04d83ed068a 0xabc0278b010526 0x6b4190809d001e)))))) (q (q (q (q (q (w 0x6b600581070122 0x122435a80450d7d 0x13c05583808643 0x62c190817d055e) (w 0x2c0838091035a 0xedc1ca831e8017 0x24606e8a4f0862 0x48435a8c6d09b6)) (q (w 0x136c030809081bb 0xd6402984308123 0x37404880fb1912 0x9240c58305005a) (w 0x161a048c00f0016 0x111c20987750802 0x47c0bf8b2e81bb 0xd940cd8a431652))) (q (q (w 0x6cc12483970916 0x290407dc305088e 0x9240d9809101ba 0x2460058447001e) (w 0x11ec52181f915d5 0xb9a083c88b0826 0x111c2b883b71056 0x293c083830a823f)) (q (w 0x10ca083c11f088e 0x2bec47c84e30fc6 0x1b0c34b878b0bba 0x86439b417d8d6a) (w 0x23e43be41ad8e5e 0x7e4266873e83f3 0x7e60d6812109c6 0x6a20e0c1c103b1)))) (q (q (q (w 0x7e404981c1099a 0xefc06e817d035a 0x54408f81070b0e 0x111c04387790316) (w 0x484007800b0122 0xbac005c091013a 0x1542d586d2810f 0x1ac42b58121001e)) (q (w 0x166431040558016 0x15ac16988728123 0x2420bec6990156 0x1b4a048c6b112a6) (w 0x2ac0be809109ca 0x11a434c80550316 0x1ac4620856b010e 0x1ac202ac00b0d92))) (q (q (w 0x11a426d808785ba 0x3c124818b0a5a 0x15400586c90dae 0x5f603886d88123) (w 0x2443e581070da6 0x48400786c900aa 0x40a005c00b0d62 0x15609a8121169e)) (q (w 0x16ec2f980710bb9 0x16ea038c1410b22 0xc3ad8591008a 0x116022860e8123) (w 0x1202081c4170699 0x4fc0488103008a 0x484088841700aa 0x3c00580030eb6))))) (q (q (q (q (w 0xc3bc8070808b 0x105c580805501f6 0x3c090800b0222 0x3ec08f83ad008a) (w 0x105c02a8b01026a 0x3c090800b0222 0x3a43694045808a 0x1ac40be86c880e3)) (q (w 0xc22086d70a5a 0x8ac20b80550da6 0x3c090800b008a 0x21340308ab28017) (w 0x2462b581cc808b 0x3a639484c90e5d 0x183469881730b05 0x5cc10840fb892a))) (q (q (w 0x18dc337410382e2 0x35c0c5410782ca 0x1ac021877881af 0x1de429780428223) (w 0x32c40ab897a82e3 0xc14016884d0f86 0x484509888b086a 0x14a43c3875b089a)) (q (w 0xc14022802c82fb 0x14a43c3817d0e5e 0x2c2ab800f01b2 0x155c048800b0386) (w 0x222c52740458016 0x11400587f303e6 0x10543e94091801e 0x1e14146417d8826)))) (q (q (q (w 0x32a4123813908ce 0x34c407d8583049a 0x25240be849503fe 0x18c3d640fb8772) (w 0x24407d87bb1946 0x48400780450016 0x35a031c00b0c22 0x18c36b854901f6)) (q (w 0x3c09080450386 0x1fcc44540638016 0xc1411e409180aa 0x32243dd8ca30e52) (w 0x1c9c43240d78a5a 0xc22080d701f7 0x48412f841700aa 0x2c031800f008a))) (q (q (w 0x1b4c29684e481af 0x1c9c06b86d70d92 0x11412f841700aa 0x48403180030882) (w 0x1ffa022c00b001e 0x2182031c4df11f2 0x18c02284890016 0x18e022800b09c6)) (q (w 0x1a406c8b8f1131 0x18c027895305a6 0x114244800b0aae 0x2c2ab848910ca) (w 0x4443084063808a 0x3c031800b008a 0x226418a87fe81af 0x11400580d709be)))))))) (q (q (q (q (q (q (q (w 0x4e604d873481af 0x1de40be81d303fd 0x18440078063008a 0x18e00580d7088a) (w 0x152406bc7a7050d 0x18e022800b00c6 0x1af435f851b0d89 0xa4c04a41a98d86)) (q (w 0x113c102409591c6 0x2e3c0d440e981d2 0x11040558779012a 0x244022801d0006) (w 0x884007800b00c6 0x18c005800f0122 0x105c02a80fa8123 0x1de4048812104be))) (q (q (w 0x11400780630006 0x1160d3800f8016 0x182a02ac781031d 0x2e3a031c62b12a6) (w 0xc14357409180d2 0xa6c4a986c50122 0x1aba048c9530c2a 0x18d406f881f084a)) (q (w 0x1364016809109c6 0x1e04362872301b2 0x75a048c737001e 0x24c40224095860a) (w 0x2463c6800f0122 0x116048854f0089 0x3ee022800f0211 0x63e022800f1a31)))) (q (q (q (w 0x114c0b4816b09f9 0x158c2b38377039e 0x13742a787810166 0x63c16d85170922) (w 0xa6414b800f0122 0x3ec0c785b101f6 0x333c02240fb8122 0x1cba07dc00f01f6)) (q (w 0x153c3c087210c0e 0x1562a7805482d3 0x1d0c0b482930129 0x5a402a80450b62) (w 0x116007809101f6 0x1140078c41034d 0x11600780451276 0x1c3202ac00f06f9))) (q (q (w 0x14ac39140918b6a 0x256007873701b2 0x1f0c2f940fb8f3e 0x105c1828207005a) (w 0xb0c06f863506b2 0x1cc40f7835882d3 0x1b1407d809502d2 0x1cdc270894082d3)) (q (w 0x25436282bd02d2 0x5a62eb818a812b 0x208a0b5cb690e19 0x3c06c81270162) (w 0x2c6007811d012a 0x63e0938d1d0849 0x2c605880950242 0x2ac0d3c7350315))))) (q (q (q (q (w 0x2c435781250136 0x256022809501f6 0x1e7c08e834b0df1 0x1e7c1be40b1801e) (w 0x3ec075809081f7 0x3c05880230f3e 0x8c41180d88047 0x3c08e879f001e)) (q (w 0xdac32f40238f3e 0x1cd42b68d0d0186 0x2c60ea86b48123 0xe4c1b980310001) (w 0x48c000c0a91772 0x62c59280b100ee 0x19741fb80db0122 0x1ad42a881170d76))) (q (q (w 0x2540078055031e 0xc60908023008a 0x172c20c836b0109 0x6fc40640558c66) (w 0x30c02a80d90a56 0x1f3439a856d03fe 0x37c11680db0772 0x4840118045001e)) (q (w 0x15604a80310aaa 0x112428a82e107bd 0xb1c11982110a1e 0x8b416d83b90aaa) (w 0x3c018855500aa 0xc60118095008a 0x8c0ff841702e9 0xc434b86c3008a)))) (q (q (q (w 0x2c941f0405581b6 0x2ac20b84090756 0x1540c580d902ea 0x1b0c3bd802301b6) (w 0x1560188697001e 0x8c0228139024a 0xc434b805502d2 0x254018877b05de)) (q (w 0x3c68c8023801e 0xa4c12288ca8063 0x3c6728022808b 0x21626b862480ab) (w 0xb4182804517a1 0x8c007810917ca 0x21a011c03100aa 0x24ec011800f1506))) (q (q (w 0x1882011c023001e 0x36c06f8409082e 0x3c001822c8063 0xa9c26b8062808b) (w 0x15609f813b0e7a 0x1cda022c0450045 0x25b2043c6c30aaa 0x1e3412f83c702a6)) (q (w 0x50409f80450242 0x8c00780550046 0xc3b782dc808b 0x8c022800f0d62) (w 0x3e00780451276 0x26a2011c1f7005d 0xbe2ed869d116e 0x13cc25d84830475)))))) (q (q (q (q (q (w 0x93c1f4404589e2 0x82c10a828880ab 0x24635f812118da 0x36204ac0751119) (w 0x1fbc1f440a991da 0x1dd420540b1926e 0x3ee18285e48187 0x290c19c83b70b59)) (q (w 0x3ec245819b0262 0x1d14257836506d6 0x3ee22389850366 0x5ca084ccff0e69) (w 0x256c1e781fd1a4e 0x45e1d8829d07d2 0x45e08b82530add 0x108208ec04303c9))) (q (q (w 0x10d445780270792 0x48e04d88b107d2 0x48c0cf8159004d 0x48e17c8182804f) (w 0x176091803700b9 0x4c64b586fd0be1 0x1ebc6498c5106be 0x17403582310a5e)) (q (w 0x48c01b82f9008e 0xdc00282f900a2 0x256435740058246 0x1765b4862880a3) (w 0x1a8434e81238d2e 0x1617c80050273 0xf60d081650079 0x1e3409dc2430d85)))) (q (q (q (w 0x54e17c84890a26 0x59621a88591115 0x12240a9881501b1 0x2b04093415385f2) (w 0x5f420486fd01b6 0xbec01681210772 0x5920b4c00502a6 0x2b1c1ac416582c2)) (q (w 0x5a40c580ab01b2 0x4c20b4c2fb005a 0xee40be840506ba 0x5c43d787791926) (w 0x54c17c816900d6 0x25041bc406b800a 0x1ac356869d02e2 0x140a982fb005a))) (q (q (w 0x1d4280400585f2 0x13dc482406b800a 0x4c635086af06ea 0x62a0a9c1bd0009) (w 0x54c29d8027804e 0x1ea09cc2f90272 0x223a03dc3b90b0a 0x1a5c30e812104ca)) (q (w 0x1ec0c5842f0292 0x1d417c82fb005a 0x1ac002c139000a 0x59406f82a280d7) (w 0x13c34e86970c3a 0xbe409c800500d6 0x1a7402e86a0800b 0xfb41d88aa0809f))))) (q (q (q (q (w 0xf413b405d87d2 0x14d411c8b8f01ca 0x1ae28e854a807b 0x32a072c88f0c39) (w 0xf2065c2b11832 0x57c1c1403d81ce 0xbe4167869c81cf 0x39c19686048273)) (q (w 0x15ec26d8bef0df2 0x8e4008803c8293 0x25dc2eb857b0156 0x460c581390292) (w 0x4401ec2cf0d69 0xdba008c00508aa 0xce40a4c47b090e 0x54e223811f1466))) (q (q (w 0x1e2417d802d10fe 0x56c2a1415f85f2 0x39c196806c82d3 0x15ec17c869d0df2) (w 0x140af80110f12 0x1401e8005059e 0x4e609c80048023 0x44055801b0c51)) (q (w 0x4409c80270272 0x9e3c480048023 0x166431281590705 0x1a74013818b0156) (w 0xb426d86b505f2 0x5a42314139800a 0xb426d813901ce 0x9c002812105f2)))) (q (q (q (w 0x27f4302413985f6 0x136c34e801b0142 0x11e409c862905f2 0x4e60088005004e) (w 0x1d2c5a084a916ed 0x11e415482f91156 0x9c09c800505f6 0xc1a040058022)) (q (w 0xbe4002801d0023 0x4e629d8512804f 0x7205fc2f9017d 0xc22082f90272) (w 0x1e345f780268273 0x7ac16540278c52 0x8e42ad853b035e 0xb3c04188870c52))) (q (q (w 0xbe400e81210272 0x9c00280030882 0x187c1d389ca8107 0x17fc09e81370bba) (w 0x202405f413981ce 0x110404180270272 0x20c01e80050006 0xf62238148804f)) (q (w 0x111c08f8a330671 0x7429d88b48107 0x1c9c00280030882 0x10d205fc2fb05f2) (w 0x32c2c383bf01ba 0x32e01b82f9023e 0x244209ec225006d 0xdc065813d02ca))))))) (q (q (q (w 0xc09a8121017e 0xb205fc027000a 0x110400e853b1152 0xbe439380050006) (w 0x54c01b400585f6 0xbe405f800505f6 0xbe44464005804e 0x2fe00181e4804f)) (q (w 0x32e17c8c470a25 0xe32013c005004d 0x14054413d800a 0xafc3cf40a985f2) (w 0x2eb41138aa50bfe 0x1ad417d802d031a 0x1aec34b8cd90152 0x362054c00505f2))) (q (q (w 0x32c054414983ae 0x69a065c0050e7a 0x13a0a8c09b02a2 0xbe40658151027a) (w 0x13e002873d0152 0xbe4013813d0239 0x1a1c06c4027800a 0xbe439e804f004e)) (q (w 0x542027c0a9000a 0x22c404540cb85f2 0xbe40658c971836 0x169c06f80d48117) (w 0x1584045811d824a 0x1e7c02780a90ab6 0x4f809e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10049005836356770436821313069832180660912139681806),(1,1761313),(2,127006546542623),(3,9187564043223227007144),(4,4462669911486872341406305186078859),(5,9150643533478849101855),(6,8043744285425212391538),(7,136352328269855),(8,67077591719969),(9,123615579857358102141861919),(10,2535603291982257605510870300287023),(11,14429413491),(12,121509457936414),(13,8043618111508726407190),(14,12214255649),(16,1058472920454586482),(17,1121528813870252146),(18,8486470643495065673878),(19,8080543201275635679263),(20,1080982120619196528),(21,69521278372114504572428320),(22,1425454),(23,65893320177527010617458719),(24,66196437121138222113742875),(25,1121525515335147634),(26,58034195013916011658469390),(27,129208120197234),(28,1080983769014222959),(29,118210386133016),(30,72846451641938078321721458),(31,864778000343728161),(32,64983821448313937288486929),(33,986406528108871734),(34,616566986015689261232606806130),(35,121510666362994),(37,1116994974384021614),(38,6715326495144419672203),(39,1080970025923510303),(40,55010072805568401717321757),(41,40047679156874724761394116437968543776),(42,9187446923794593398934),(44,126456320417847),(45,981886983817388059),(46,1040451924875903126),(47,8671010164365583343730),(49,1085493960878817304),(50,6899902022266128687127),(51,86871284777103),(52,83566574952471),(53,136903493353586),(54,14429650968),(55,4612194984014522212400),(56,1080969471873433664),(57,118211795673235),(58,16711630971),(60,14765686929),(61,1121523315506864242),(62,14362787926),(64,72542633438256565565906977),(65,596758131850837812301245366386),(66,85769356894236),(67,136351925100664),(68,1053962721878532243),(70,8855423530570867408929),(71,2914878327861612371993),(72,39880612703824374243874858267218141215),(73,12215099446),(74,9187514478888448057454),(75,869283244070625334),(76,9187537018878160076914),(78,9150449853955188572192),(79,544759813907128930000616702097),(82,55011732994509641951207453),(83,120410483196061),(86,8670960626971792859293),(87,391843407506751510),(88,75264524642103917632733299),(89,562985691509030944),(90,75264524642054431891218464),(91,8633940984702654357568),(93,1121523315238166681),(94,118207768846450),(95,1035927978041524257),(97,8855495625552529277082),(100,7933045807684426907800),(101,8080543201275098161175),(103,8043618171432110120974),(104,1121523314097201198),(105,4464621029225151258671),(106,102265051373596),(107,9150639008438073376832),(108,8188248174),(110,5030631863957386541208316260008050),(114,55011880442358691805782030),(115,132505849569433),(116,614090803668301655893244043296),(118,126456051949622),(119,1053942376551071798),(120,72543629562436545814159382),(121,13490184337),(122,8855432537767639138334),(124,70727990267159722550624282),(125,9187537021628080119922),(126,13423083677),(128,68177975582745),(129,8080642258478279213170),(131,1080899647851282467),(132,66196621237306433806270495),(133,118205419774062),(134,355820106770759697),(135,1117014218253975671),(136,74962293133141122025971826),(137,1080963974315294774),(138,616566985867966611231621955616),(139,75264155689210246304727155),(140,55011880469383039825608721),(141,1080969474289303585),(142,542276074740535736875356512278),(143,71032915284526946693070962),(145,477901076929793580198386728991),(146,17594266632214),(147,17594266632206),(148,17594266599438),(149,17044175241230),(150,126451823632439),(151,1121520566727778418),(152,65893172319831701833826333),(153,65893541556486790141181983),(156,72845861174982679116128287),(157,9150422797168220258359),(158,7121280949060169555999),(161,9187518979188869890159),(163,1040451368609792110),(164,8855473083358626365494),(166,132505849290905),(173,1040453024387145843),(178,14698422417),(181,569518308291935531589676826655),(182,91819019944070),(183,128655411011707),(185,124804368777350),(186,58035302232925687024902176),(187,38386042735230309766337391595998986354),(188,92918531571846),(189,126456051916854),(190,1040453024656056434),(194,194621209362531),(196,864778000075456545),(197,14362820694),(200,8855473070164486832158),(201,1121528264047149174),(203,9150643533478043730034),(204,12214255644),(206,72542264287173719743709232),(209,72542633564357357212663856),(213,72540862375135072578109472),(216,1058472920454709362),(218,74962256289190367457714223),(219,8375384824296529354802),(220,132505916399761),(222,136901680873582),(223,121510464561266),(226,10738704529),(227,55011880825167410387869727),(228,1062978719373975691),(229,1080990362594361391),(230,1053947874109210688),(232,72541305065464343868727310),(236,67078129041473),(237,8855491099956159103034),(238,9187564045425672847533),(239,8486520207831186456695),(240,128107937456242),(241,126452025442351),(242,1035945574254198894),(246,4243043903368260214809),(248,9187564045425672822929),(250,118211594100883),(253,102262299803703),(254,120960977133715),(255,990912328974418034),(257,8338914727844826472562),(262,7896026148918587023374),(263,136347428249630),(264,1017933926738837618),(265,864778000343957537),(266,294663885563072229661584252942),(267,1121528813869998255),(269,101709188136992),(270,8117553796201465503766),(271,475416732267682800230327599136),(273,67078129066031),(274,14698152093),(275,2914833287466285522969),(276,132505984000209),(279,4243142982560129671193),(280,1117021362663121002),(282,963870386419859479),(283,9187559527529240068240),(287,102265185591326),(288,102816485367922),(293,837769598330101906),(296,1085493968463601778),(297,1121524415823773900),(298,9150548933144977547322),(299,1117024664621293736),(300,1080950780175761438),(301,83015275634702),(303,864778000343646241),(304,126458267304136),(305,9187564043226314358960),(306,819741997224288271),(308,294653608033182348305372545055),(309,1035914783902056478),(310,1035930177064845370),(312,9187514494281879830638),(316,126458267320529),(317,56220880467802525320822831),(318,539789010548616072404778049552),(319,9187537022178641166450),(321,711654512695713825),(322,8486340030308973142043),(323,9150449851752139046976),(325,8854788471889406058528),(330,963870379506655255),(336,1035927979517992976),(339,1085473068547317791),(340,1121523863517569138),(342,968361891083722866),(345,136904701190297),(348,8486213898726973644817),(349,842216563175317526),(351,14698094737),(354,75264155635162102235725938),(358,8486367067296879738912),(359,12952920143),(360,680106769611423799),(361,1116998272919207993),(362,1080944184179867759),(363,10671218767),(367,14765531295),(369,1080966173338550330),(372,563014832325517359),(374,70730204065628346663690270),(376,106115086336030),(377,75264524642091273853288628),(378,900806797161537566),(384,563014830714904623),(391,74960116142554318320697374),(392,67078128984111),(393,35738154893344),(395,35737886392352),(396,8892051306340070596638),(397,481917598943272974),(398,68727396483163),(401,16107143279),(403,14698143901),(404,136905372786869),(405,9150449851749185749024),(407,837756400029253662),(410,14630740046),(420,1116959785179602974),(422,14765203601),(424,1085473073916026911),(425,14765252761),(429,1035947773277429850),(432,1080983765524594778),(435,7084387479601428234272),(436,126454038650904),(438,9150395788766475239538),(439,71032952232041246404968562),(440,1035946124748521617),(444,67078128787503),(449,16175030432),(452,126456052023415),(454,1035930177064779831),(456,495439944778039310),(459,8670987639222433071242),(463,9187559534127987425395),(470,120960507445393),(473,118211795902578),(474,1121528812528042168),(475,120410819158130),(476,120410953375858),(479,120410684416114),(481,1058466323318284403),(485,131952066560054),(488,128653062004760),(493,680075981473701917),(494,63229301415995),(495,1058466873409724530),(501,15704481870),(505,4612231017210057261081),(508,1053968765031506022),(509,121510464987250),(515,14698127393),(527,136347294523470),(530,1499182),(532,8486367044206531452959),(542,72544183234994530919088192),(543,131957100691567),(544,14362001441),(545,9150296712868308394014),(546,16108044399),(547,129208120270962),(548,15705358563),(550,15705333875),(551,4612230989720387510304),(552,136904701452472),(556,8486150840086859743246),(557,16174547089),(564,12281446446),(566,1121528813870399662),(567,8043618172537393758238),(568,83571139043352),(571,594281947732693398967999184927),(580,136351656632435),(581,1080993112984207494),(585,711652313672458273),(588,8855491064770176073770),(589,98968060395688),(596,1121528813869965426),(598,8117414155483744403483),(599,1058470170803470504),(601,10670751777),(609,131952066642038),(610,1085496168627437740),(625,105565599793213),(629,4353895520541424082966),(634,136901345615986),(637,68727396483179),(639,4280162600086766542898),(640,67077927714871),(642,136904768413849),(643,134704335839346),(649,64878904459323),(652,72544183234994528905068603),(654,136905641074802),(655,1085493968799195250),(657,1286289),(658,68727396524142),(670,123314861355260900778098742),(674,15704490095),(676,1053947878404218944),(683,15704481907),(686,571994191469915111133234454558),(692,963875881360449600),(695,136904768651379),(696,1017933926604423282),(697,13490135185),(700,85767141990461),(702,475412500584538248063121621023),(703,64684246495680487078805535),(707,9150643533480191475826),(708,981902930495455347),(709,4058644027621966602257),(712,864777999538044961),(713,15704932475),(715,1121528813870293106),(719,118479158076802384079274038),(720,3219811),(723,14698422429),(724,1058473471284658290),(732,124259646742642),(735,124259109585010),(736,69520318880206195565912095),(737,563009333156601885),(743,1053922586415644795),(744,1121528813870358643),(748,35738154827808),(754,9187564045425672831090),(759,8486466131096257806366),(766,8633859932003519160335),(776,128655343665262),(781,1017933926738862194),(788,1581102),(796,1053962167894270027),(802,1035945572643561502),(810,986399382491603098),(813,1053929182143037470),(815,837749804301860922),(816,136355146326136),(819,1080969472007086127),(820,981871588105109534),(821,136904768725107),(822,391845605254864921),(824,64878568759355),(826,128108541436114),(827,8855491084563197567006),(828,1053948428160032798),(829,8486213909725110001694),(833,1053947874109210671),(836,1121528264047370354),(839,1058466873409265803),(842,75264524655623515695136942),(847,126456320450662),(853,8671014676764995158130),(869,864778000343892001),(874,120410952753266),(883,1099002568590942322),(886,864776895597092923),(888,69518842897454580359356447),(896,58033051536486213834113041),(897,128655075270710),(899,136905573720217),(900,74962256289207962059456542),(901,6862891382802493988886),(910,75264118768700493536960559),(911,463901001544753174),(915,15704998011),(921,8855148791199837839390),(922,120410952876146),(925,1080969473349263407),(926,16108011631),(928,14698561741),(929,131956831797359),(931,292764765259038737),(935,9187537021625127215218),(936,8855301933380122566698),(937,86869069914142),(938,8486484160886587252763),(940,292766964282286097),(944,414381198463688730),(945,126458199466099),(947,8855301948774091194429),(948,1085482419764977679),(949,963870384003596343),(952,15705260155),(953,409860003831472142),(955,1080930988496183343),(956,136353804632183),(957,136354878374007),(958,837769594168786998),(959,579412159856348615777823473678),(961,126451824091214),(966,12483256435),(968,14228332689),(969,68172875292687),(970,1053885197717987371),(973,1035948325248499826),(975,14631256187),(979,128655746261056),(981,968384431541944434),(983,136351656632398),(984,963875885588340800),(985,963870386419589150),(986,9187559527530582114419),(987,117659959001207),(988,1116972981198831730),(990,1117010365936230430),(991,1116992773750186014),(992,131951999442974),(993,355820107844632593),(994,1116992773951840313),(996,837756400364838942),(999,126458267320520),(1000,783713204232380446),(1005,8043465012764586795031),(1006,1121528813870276723),(1007,292764215570325529),(1009,56220991170780567198687263),(1010,1080992564033478686),(1011,126454441304094),(1012,128653464559646),(1013,1058472916629209118),(1016,1802321),(1018,1053928081825734717),(1019,105560565874735),(1021,7084333437505344110614),(1022,1058432781837066270),(1026,292766415130460189),(1030,8486340030308973068315),(1031,131957100232815),(1034,837769594504372278),(1035,562985691307573277),(1036,16107872413),(1038,1017931725836279922),(1040,292759816382890001),(1051,9150639008432972570679),(1052,1035933479626268736),(1053,4169459615996366561327),(1055,131949583581231),(1056,616566985868164850988013240472),(1057,4169428079254035619857),(1058,65893320069440621171302432),(1059,69521278372129900352954400),(1063,8560329705972183711912),(1065,128658296488054),(1069,211686776753045521),(1070,131956831371382),(1071,8486484158688973414439),(1073,294662978020053707956804640782),(1077,119858982248502),(1079,8043618172537795895328),(1087,15704383535),(1093,14832853192),(1094,1035927978041565294),(1096,67077592113207),(1098,8634062633022300176498),(1099,1035933475599728704),(1100,128655343607866),(1103,85769491177500),(1105,16174973137),(1108,128651048697903),(1115,8043618185727237677083),(1121,126456051982414),(1122,126458467934310),(1124,119859653337152),(1127,569518311391092129759427297311),(1135,6715263390866586460175),(1142,1035930181091385402),(1149,792727004046802990),(1154,562999985160208413),(1156,391843957598109727),(1157,14698479776),(1161,1080950779504091151),(1164,1058466323184050376),(1165,1302574),(1166,128655411290235),(1171,1531950),(1177,475423986523432632772171399199),(1178,16174547101),(1179,136905574195431),(1181,126456723005504),(1187,1121514518809747640),(1190,4390617853758443618327),(1192,69518547749527408559251482),(1193,16174522521),(1194,105565599522880),(1195,3357699267022003896351),(1196,4612167953620597465117),(1197,14430126215),(1199,1121523314298642585),(1200,37783433278374451018612767),(1206,102264782938136),(1207,1941709),(1210,136904701657257),(1211,391843406298734606),(1212,127008022913159),(1221,70728875539728028401917966),(1222,1058466873409683661),(1227,391843957598208031),(1228,1058466323049701515),(1236,355801964828901393),(1239,833228057832980512),(1240,70729023347846359231479822),(1241,8154023897611037581372),(1246,14228390033),(1249,118208238633105),(1253,120410483171473),(1256,864758206583922735),(1258,136905372541043),(1259,4612194960923368357905),(1260,9187564044875917402320),(1266,1085495067505336481),(1271,950328246959071261),(1273,126458467835994),(1274,1116992773347090489),(1290,75264192600716640523985070),(1293,127008023060630),(1299,127008022667399),(1305,1085496717980950733),(1313,127008761258150),(1316,127008022642823),(1319,16175038676),(1338,409845160357371918),(1342,1121528813870399654),(1344,136905372393641),(1375,711647911263723535),(1376,86871082655759),(1379,355810211233259542),(1382,4612194960922563051549),(1384,8855274911783164182555),(1386,981902378725728346),(1387,864777994169081871),(1391,810742502202261534),(1392,864790096045736000),(1397,132506722140336),(1400,119860995817628),(1402,119860257620124),(1404,7933045807683017572498),(1405,14228791441),(1408,1058466873409249419),(1417,1121528814205984944),(1426,1035930177131700295),(1427,1121523315976298665),(1429,869283249371987984),(1431,8707921672960638042284),(1440,1085496168560468137),(1451,4612194984015327404061),(1454,8855148803289835233310),(1458,1040418382992457758),(1459,1040418383730794526),(1460,3357663238224448061471),(1470,1035927975088218151),(1471,128658296397871),(1475,4058499894839288782865),(1480,8633913996085943459883),(1481,14430126103),(1500,463918595744325646),(1506,1058470171944280203),(1510,4612194960923368480800),(1521,1085496717980688557),(1522,15435948079),(1525,126458199982199),(1526,4464621008333423632416),(1527,16107036719),(1539,47757882928914488057135135),(1541,3209999211442194341917),(1546,1116992773615968284),(1547,65893541556477990894166048),(1548,136905372786872),(1553,8854941594276937990176),(1554,131953878589552),(1556,3800385093794521276447),(1559,508942496047685664),(1561,131957099815024),(1562,131956026073200),(1565,1117019162029252638),(1571,126456051982451),(1576,1117012566570098778),(1578,1053944577990287390),(1584,8633913938910936162318),(1585,8855491099955487432747),(1588,136351656673399),(1589,128653464657950),(1590,837756396002205711),(1594,1058445978594369566),(1601,1116994974384054330),(1602,119856432111632),(1610,1035927980054863896),(1611,981886985562972214),(1614,1035947775424913498),(1631,117655999504470),(1639,15705358447),(1640,4612194984014454841361),(1643,8043618171438351753274),(1648,539798077934985043193031524410),(1650,15436054639),(1668,981871590654828571),(1670,120410953146515),(1676,126456320352314),(1682,594258976740082588723840286750),(1688,1053963273782313099),(1701,725148263845945392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1417c8c4704d9 0xe0c04b869c8117 0x25e07382f900d2 0x48400285a70509) (w 0x25c013c027024a 0x9a045c04f0116 0x27ca013c08b0196 0x164136408b92ae)) (q (w 0x2a65f28628812f 0x1a820a8c005027a 0x54434e80270246 0x48e3c6802785f2) (w 0x6fc0f089e50f55 0x5461ef879b0452 0x1aec35a825509d5 0x62c03a8575000a))) (q (q (w 0x32c0738151023a 0x48c013804f000a 0x362013c0270f3e 0xc0028beb0152) (w 0x25b2027c2f9004e 0x9c2d380d5026e 0x210c2ee40a9809e 0x2032065c6bb0d6a)) (q (w 0x32c09582c10e3e 0xafc56085a7011a 0x48417d802d0152 0xc22080ab000a) (w 0x13c17c8027003a 0x25b2046c04f0f3e 0x39c09c85550202 0x1e7c046804f004e)))) (q (q (q (w 0x77c3084027809e 0x9c66782f90892 0x1c9c1c6404f800a 0x9c002843f011b) (w 0xbe41b88bea8153 0xbe439380a901de 0x1a72065c027000a 0x2a4073c6a108ee)) (q (w 0x13c01382f90196 0x9c393813c8153 0x2a40b080e70197 0x9c002843f05f2) (w 0x16442940a9809e 0x9c39380050126 0x116c05440ef85f2 0x236667808c8153))) (q (q (w 0x2a40178005004e 0x333c05f804f05f2 0xbe40138727000a 0x32c0e38696805f) (w 0x1417d802d16fe 0x58407782f9004e 0x1f2412c4005805e 0xbe1dd81f4804f)) (q (w 0x13e1dd81fd07d1 0x1892054c0050691 0x174c184802d19a2 0x21431540bf8c6a) (w 0x32e03a838c810b 0x642077c0050cf1 0xbf403a8059000a 0x48e02382de823b))))) (q (q (q (q (w 0x62095c23f04d5 0x24d421a838315ea 0x164002826a8033 0x1dfa09bc2fd00ea) (w 0x1f940168b5d1582 0x4f60f3830a8273 0x203a0a8c1e70e85 0x79c2f2415383ce)) (q (w 0x57e0f3827e82b3 0x11b20b0c1e7109d 0x79c1cb416983ce 0x60e0f38b2e82e3) (w 0x1fea0c7c74f0059 0x2f14016419183ce 0x67e0f386948337 0x5da0d0cb270059))) (q (q (w 0x79c012417783ce 0x69e10b802c804b 0x1f420d4c1e70bf9 0x79c01c41ad83ce) (w 0x4ce0f381328073 0xdba016c1c90059 0x79c50a41af83ce 0xf60f3803c8367)) (q (w 0x110209cc1e70271 0x3bc28041c18006 0x143fe832e81df 0x11c21a41c385fa) (w 0x70c39380a8838f 0x72666886288153 0x74e0b281cf8baa 0x170c30b81c5039d)))) (q (q (q (w 0x193432581d30c8e 0x2caa0e7c6530cee 0x193432981cf0392 0x1431e864b0c86) (w 0x70c07741c98386 0x48e091876a81df 0x1c9c077807b0ed5 0x2a408e82f90386)) (q (w 0x1c9c280812281df 0x3bc0e482f90386 0x12a4154800681df 0x4dc5a0850108f2) (w 0x2a40e1872701de 0x2a416786428153 0x1417882fd000a 0xf7431e400585f2))) (q (q (w 0x3be02c81ca8153 0x1400780590255 0x48e133830e823b 0x1c8a095c91b0239) (w 0x136435d86cf089e 0x4de002838d0256 0x5d20e1c00512a9 0x4dc3cf81c3064e)) (q (w 0x4aa09bc11d000a 0x1444b40ef81de 0x2c94069417580b2 0x704077869f184a) (w 0x78a077c12b026e 0x352095c12b00b2 0x534193896d028a 0x3bc095879f0386)))))) (q (q (q (q (q (w 0x4aa06ac11d026e 0x32c043c0d5010e 0x1924265864c8197 0x3be148822e81ab) (w 0x4763268bcd0ca5 0x21c03a805910b9 0x4de5c9807c8257 0x25e0438075012d)) (q (w 0x516043807502e9 0x1f3c1cd821b0769 0x18120bac9d504c2 0x18c26b862512a6) (w 0x53460587e680c7 0x18a0e1c36900c6 0x3bc0e189f3120a 0x339416d817500fa))) (q (q (w 0x5140658d190472 0x18e095808704ce 0x94402282010599 0xa441894045800a) (w 0x22c67282db0386 0x24ec3a9804500fa 0x99c002891b0196 0x25c043812b00c6)) (q (w 0x21c03a805903c6 0x241449a8084808b 0x346467289f30472 0xe0c03a805901b2) (w 0x21c0958045026a 0x246c5f280ca80b3 0x4d402c893504be 0x116002812b008a)))) (q (q (q (w 0x14022800b0691 0x83c01340598ab6 0x246c02280050016 0x4d422d8492804f) (w 0x254c18c86ca80c7 0x18fc091813500c6 0x14022800b0c7a 0x4ea013c91b004e)) (q (w 0x18e01386bf099e 0x1e340318bef0a25 0x1140058027041e 0x99c0254063800a) (w 0x99c002809c8097 0x136c35a408589b6 0x9a043c0270096 0x21a025c04b010a))) (q (q (w 0xfcc37d405980b2 0x216149814d0c0a 0x1bec28b84ff0ddd 0x70432187f7010a) (w 0x136c37c84db0472 0x18c025808700b2 0x9c00280450016 0x6c402f8176804f)) (q (w 0x65a025c4470042 0xefc0b081810496 0x47c041858708f6 0x2c3f5891b088e) (w 0x95c2184059800a 0x290c1a181950b52 0x5c43dc83650672 0x161c1df80dd0d1e))))) (q (q (q (q (w 0x12c01b811f00b2 0x1400587eb1236 0x9c1338045088e 0x9e29a81bd0017) (w 0x2ac605889f01e1 0x16629a83608097 0x306415982ab000d 0x18e3ee83e880bf)) (q (w 0x2c03a800500e1 0x1d417140718a6a 0x2922042c5350107 0x1b4245829105a2) (w 0x55420b8b01009e 0x1ed4218404f844a 0x8940ab804f0786 0x25bc08b404f882e))) (q (q (w 0x289c16a819b005a 0x1f2016c06d005e 0x1f040f6802d0096 0x99c042804f0a02) (w 0x1c40058075008a 0x14d4041800a805b 0xc8c4b087c08097 0x12c11c805901b2)) (q (w 0x1c4005853500ea 0x14d403a883f005a 0x1d4261402d8016 0xb6016800b0a6a) (w 0x99c4cb813704e5 0xd4c0db88408097 0x1b6411c804b0c7e 0x14d413380050d62)))) (q (q (q (w 0x15bc3ee89370a2a 0x11e43358c19051e 0x12e016800b008a 0x7c00480670cbd) (w 0x128424f840511f6 0x6840d280d102c6 0x774589800700be 0xde460c8005034e)) (q (w 0x5e2027c0750d6a 0x23ec00f800900ce 0x58c250849f080a 0x17c0d081a501a2) (w 0x144c0ee8b130286 0x14179804f034e 0x15bc1e98431074e 0x10d449b8c1904ba))) (q (q (w 0xb423c866b0fba 0x4f4022800b0a6a 0xd9a004c00504ce 0xa3c02580090296) (w 0x11e43358c19086a 0x2c0228005005a 0x164440c89bc8013 0x46c0138081099a)) (q (w 0x246c0048135000a 0x7e00580750eee 0x9e23c866b0869 0x2c0048135003e) (w 0x24245b24009808a 0x15340c3891b051e 0xce423f8a4302be 0x1f44ba809906ca))))))) (q (q (q (q (q (q (w 0x124401b811f00f6 0x99c022800b088e 0x131c0c140098012 0xdac07f80c28017) (w 0x6bc0bf800a803f 0x5c41b2833908fe 0x2e223811f003e 0x1b4200fc0b70da5)) (q (w 0x7ea016c6d30992 0x17ca022c009088a 0x194c01f8141038a 0x59c083404b826a) (w 0x1660a980d8809f 0x19e004872703b5 0x143f184e319c1 0x1c636280090d7a))) (q (q (w 0x52c05f8cd716ad 0x10d4038863d029e 0x1f403d86b5008e 0x19c29d88ed1906) (w 0x1af402282670d8a 0x1afc00286b10012 0x14007834880cf 0x242a4801e80e3)) (q (w 0x99c143401f800a 0x140048549005a 0x1b24291857c805b 0x18fc03d86cd0a32) (w 0x7c48d87b1025a 0x1436986d1005a 0x19c022800904ce 0x243938070803f)))) (q (q (q (w 0x7c03380e9005b 0x2430840718012 0x162a040c009088a 0x194c37d85f30c72) (w 0x21613782c68107 0x20c04281251a49 0xd340aa84e31a12 0x24393801f000a)) (q (w 0xe5421a891b0af6 0x4b403d80470862 0x20429d807d00ce 0x20e038804504ce) (w 0x20c03682910355 0x204133853b00fa 0x2be200fc01f00ce 0xecc1ea83e900fe))) (q (q (w 0x20c00f8afb0a3a 0x1f403d80470862 0x20448d853b025a 0x19c022826700e2) (w 0x83c62a8732803f 0x7c0048005001e 0x2402c801e80db 0xbb2038c06d00ea)) (q (w 0xd340aa8ac1019e 0x11c21a8009003e 0x114033812d00f6 0x1c429d807d00da) (w 0x1460b407f84ce 0x1ec034801a8103 0x1b40228067025a 0x14ec03e807f003e))))) (q (q (q (q (w 0x194a00dc26700e2 0x6c326864b002a 0x4b403e807b0102 0x1b403a80710a76) (w 0x54c033804504ce 0x184200ac009003e 0x6e004801f02a6 0x1cec27185d90a31)) (q (w 0x11c21a814f0296 0x4b4107807d00f6 0x54090801b0a76 0x241338005003e) (w 0x1c9c0088067008a 0x4600484450012 0x23200ac14b1269 0x334058401b8012))) (q (q (w 0x306457583291082 0x10c200fc47904c6 0x7ec2cb88a313b2 0x4400d802d0012) (w 0x3c48d87e8805b 0x21fc004802d000a 0x29f2022c02d0012 0x1022033c17302da)) (q (w 0x69c00f4069876e 0x7e22685d1086a 0x8044ec8d4b086d 0x12a42cb84c51146) (w 0x15143d38899003e 0xb4022847910fe 0x99c00480110036 0x3541ee4009800a)))) (q (q (q (w 0x1400786490c7a 0x6e00481488023 0x3c00484250c75 0xb648d801f800a) (w 0xb403a8c470035 0x1dcc3ed401b884a 0x2f3435740458252 0x30ba038c6a900db)) (q (w 0x47431f407f89c6 0x1c434b40838c7a 0x1c600480050d32 0x1a62042c47f0365) (w 0x21e004800508d2 0x1762045c7950d69 0x23600286b50dda 0x18ec0218271001d))) (q (q (w 0x109404bc009000a 0x1e204ec01b0e7a 0x19c203cc689008e 0x4342ed807917d6) (w 0x1a74350800f116e 0x1434c86970c76 0x27400d873d0012 0x2762b982f48037)) (q (w 0x6e48d84250035 0x6a058c9d704f9 0x2b5c01a40b780e2 0xd600286b10c7e) (w 0x17a205fc1930021 0xe541d88afb0082 0x1b3c38e843104f2 0x14c43b187830c92)))))) (q (q (q (q (q (w 0x1cf40028011017e 0x3c04140118036 0x6f400d8083800a 0x3c61d40bf8e7a) (w 0xc409340c3800a 0x1b3c29b818b0772 0x14358863f15ae 0x17741cc80908063)) (q (w 0x1afc31e86b50d76 0x10c2048c01b0e7a 0x3461dc80cb84f2 0x62c29b80b30e45) (w 0x148c39d809101a2 0xc42ba8005082e 0x2ce00d8011017e 0x1aec29b81090315))) (q (q (w 0x4405f863d0d6a 0x1403f40d58036 0x6c48981d080ff 0xc403f80d50166) (w 0x2cc00d8011017e 0x3d406886448063 0x4600880bf0062 0xc600880810035)) (q (w 0x6c29888cf0f05 0x14dc03c818a8167 0x15d400886bb0122 0x24601880bf0186) (w 0x2cc04880790055 0xae00880bf0186 0x1fc410a875512a1 0x2fc059873d008e)))) (q (q (q (w 0x2b04002873b0022 0x254206ac01b0056 0x62c64e853701d6 0x24406a8c2281bb) (w 0x4405f80310166 0x1400d802b0e76 0x2cc048802b01ba 0xae05f80110036)) (q (w 0x1e43f88ac10429 0x1914298820b008e 0xc401586490c9a 0x1cf400880bf0186) (w 0x4605b83070036 0x1d421280090225 0xae038801b805a 0xc63e487eb18a9))) (q (q (w 0xc1c002800f01b2 0x44015801b17de 0x6e00d8bef037a 0x1a5a015c0830059) (w 0x24002869900da 0xf2c016802b060e 0x10c2015c0090056 0x286c02e888b073a)) (q (w 0x24c30e83db005b 0x62c00486970c76 0x187434b81310a66 0x4400d80090126) (w 0xd94228833880db 0x4bc25782bf056a 0x111c0c780370066 0xafc052818a8067))))) (q (q (q (q (w 0x1a5c049861d0086 0x1872038c0090bb6 0x1c4350809300a2 0x176c03680330d4e) (w 0x18ec30e80df021a 0x1a6434b80930d3a 0x440158009000a 0x9940724033884a)) (q (w 0x1a5c049863b00a3 0x148c01a406d8012 0x11fc445809e80e3 0x343401682810a9a) (w 0x31b4067402d8a46 0x148c03f40798c7a 0x102038c03300e2 0x18f435a85dd0732))) (q (q (w 0x1fe299818b0af6 0x10d2041c15b1601 0x122a048c439073e 0x62c4bc8d0d0106) (w 0x20e008801b0a66 0x162419d83911089 0x2b04299818b0af6 0x17ac02086f2813f)) (q (w 0x27c18d80830c96 0x58c0ad88190fe2 0x1cec560807f0122 0x14cc0c580bb00e2) (w 0x6c2bd8011000a 0x1fe019806d0056 0x1574009808b0931 0x2040c2820b009e)))) (q (q (q (w 0x167c29e80370b42 0x115400483d700f6 0x14fc00d85750022 0x4e03f80330056) (w 0x1882027c0fb006d 0x1ac431f86010cda 0x142718c2f000a 0xafc01980130316)) (q (w 0x218c630408b8a46 0x1cec009818b0272 0x13c0458ac1000a 0x44015806d00fe) (w 0x27e00d857b0066 0x105c445895f02c5 0x27c1ca84390862 0x1b40158011000a))) (q (q (w 0x3e2045c08b0066 0xbb403c80b100b6 0x1c4040820b011a 0x1b403f804f10de) (w 0x22c01980110056 0x257c0aa80fc80b7 0x2b04022827a80f3 0x62c02d80791362)) (q (w 0x22c040820b0026 0x1fc015806d009e 0xcc0388ac10022 0x20c39d81a28027) (w 0xac0088005005a 0x4c01980090d52 0xb600d85330316 0x148c56887670591)))))))) (q (q (q (q (q (q (q (w 0x6c35f8575000a 0xcc009802d18c6 0x140168c630ea2 0x2b42016c0130066) (w 0x1f0c09385ed0a46 0x44016804f18c6 0x1b4c00486a90056 0x244c32686f5000a)) (q (w 0x1c42016c0130066 0x1934019802d16d2 0x4e00986bf0dea 0x3cc485402d9236) (w 0x4642ed4033829e 0x2400286990d2e 0x1cec048814b060e 0x1a64105819c808b))) (q (q (w 0xe5433580c108e6 0x53c21c84351386 0x4c2bd8009000a 0xac00d85330316) (w 0x140168045005a 0x152a00dc0130056 0x10f428e820b135e 0x246c0a78005137a)) (q (w 0x4c01980370a46 0xb6008801b0056 0x2c022cb910f85 0x1434c869d0bb6) (w 0x4448d802d0012 0xc1c015801b0026 0x1142ed400b8026 0x2400286990d3a)))) (q (q (q (w 0xdc48d83070057 0x4400d802d0016 0x4c00483cb0026 0xc3de832e8017) (w 0x1400787c10016 0x24005801d060e 0xd341e789bc8023 0x4e0e282130e0e)) (q (w 0x62421c82a5046d 0x740088135000a 0x1400980090016 0x2c00e8011026a) (w 0x2425940118012 0x2e00580110027 0x461d389cb08dd 0x6e0ab89350015))) (q (q (w 0x7c4a984430e8d 0x6c2ea863f0016 0xc6200dc005001e 0x110c402402d82ba) (w 0x3c4e88642808b 0x3c11f404f800a 0x136c06180d9000a 0x140078643003e)) (q (w 0xb2439a8d0880b7 0x1ef45b280b90376 0x18ec328804f0a52 0x18fc30b82d90012) (w 0x1400780310c7a 0x185c00f805b008a 0x3c31f863d0036 0xb4141401b800a))))) (q (q (q (q (w 0x3c31f800b12a6 0x84a016c01b000a 0x2c01681890022 0x136c00d80030f7a) (w 0x140078643003e 0x1094004817a801f 0x6e023851e8023 0x3642988beb012e)) (q (w 0x1d400580090d4a 0x460088425001e 0x6f200fc02500a9 0x2e400f402597ca) (w 0x2fac0ae82ac803f 0x216c1bc85db0a62 0x1a74352861d01be 0x254c03a80090d2e))) (q (q (w 0x94008402d8016 0xa9400f4025801e 0x1c740358a4e803f 0x62c42387630a6e) (w 0xa945408025003e 0x444a98035005a 0x3a00fc00b001e 0x120c335402d837a)) (q (w 0x10c413081bf0063 0xc413040358016 0x2c1d888a3149e 0xc438e80ca8063) (w 0x1aec0b580050d9e 0x1c2a018c7830a62 0xd402387350136 0x9401882510a3e)))) (q (q (q (w 0x96008800b001e 0xb429b86f10d9d 0x62c00f801117ca 0x2a2008c005004a) (w 0x153200fc6490fce 0x194c0f082db0436 0x18f4005801f0a3e 0x3c00880050c7e)) (q (w 0x1d400887e70bde 0x109434b4011801e 0x109408a401f8012 0x2c004801f010e) (w 0x1a5c0498050803f 0x26a2012c01f0012 0x19c1798049095a 0xa7c00385df02c6))) (q (q (w 0x2a041d3807307a6 0x10c45278c19126e 0x14142e88979086a 0x1b24005802508f2) (w 0x1e0078011000a 0x1fdc00385690059 0x3c008801f000a 0x1da412d83e8800f)) (q (w 0x7c2e884310fba 0xc6005800f0022 0x14c3ee80a30439 0x136c09986b50c0a) (w 0xc40c58533005a 0x7c0128505000e 0x3c23c8075000a 0x8a003c00b0022)))))) (q (q (q (q (q (w 0x3c00385971146 0x194a003c00b0022 0x3c008800b016a 0x1c002863f0c7a) (w 0x2c0028351000f 0x1f9c299802c8023 0x4600381c10022 0x3c0038135004d)) (q (w 0x97a007c00b0022 0x1c09a800f126a 0x246c003c00b000a 0x122440a89d0801f) (w 0x3c00480050d3a 0x254008c007060e 0x3c004869d09b6 0x2c00a8006803f))) (q (q (w 0x1c183801e8047 0xb6410d8c18803f 0x1434c86970c3a 0x1c183800b0012) (w 0x4c00f80230022 0xb5c0034011800e 0x1df2009c0090d3a 0x4c008800b0222)) (q (w 0x1f14189401f8012 0x325c06c810f086a 0x24c30e82d9003e 0x1434c86970026) (w 0x1c18380070012 0x1600380090966 0x246c015815903c9 0x4403a80430066)))) (q (q (q (w 0x2c00280070026 0x6c5f540058012 0x4401b86af063a 0x14350800b0026) (w 0x9445f540118012 0x1d82009c8a30b2e 0x3c01581b9081e 0x38c00886a706be)) (q (w 0x5430e80050d42 0x2c00486970d3a 0x160038307000e 0xbdc0024007856e) (w 0x2e12080048013 0x12007c1050009 0xbfc002401181ee 0x7e4938004802b))) (q (q (w 0x12011c3030009 0x22400240259332 0x1e003821e804f 0x12015cbe30009) (w 0x2074002402d923a 0xce03280048063 0x1201ac16f0009 0xa40024045815a)) (q (w 0x1615d80048053 0x1262a882930db1 0x80c30d895b06d9 0x16e4698404f8772) (w 0x1b9c1dc804f0a4e 0x154c39b404f8c36 0x104c03440518e2a 0x1abc17285d880a7))))) (q (q (q (q (w 0x15634c80930c3a 0x20da02dc5510db1 0x251c3e740498092 0x1cd411a40658772) (w 0x33406440678136 0x84403283fb0872 0x1a606883b90e6a 0x1f43db800715a9)) (q (w 0x1ae0a8888c800f 0x194c3918c290df5 0x1ac2a786af0cce 0x7a035c009003e) (w 0x2f94446406d97ca 0xc4400f4071803e 0x5c4bb8cbe80e7 0x194c2a7801f0f26))) (q (q (w 0x5e038854f01da 0x40401f895308e1 0x5c004803f8a9e 0x36200bc06b00e2) (w 0x29d430e406b80da 0x1c6111801e80db 0x14d44bb810b00f9 0x1e600f8bef00eb)) (q (w 0x1fe3298b6701b1 0x14d400f8bef00f2 0x26c0314079802e 0x1b22031c20d0252) (w 0x2429a86d905d2 0x15e44d94081803e 0xccc1b286550816 0x189202ec6fb00ba)))) (q (q (q (w 0x1743778a7512a6 0xa5409380db083e 0x4a404d80a10c0a 0x20403a857709b6) (w 0x1e400b801f00c6 0x14d403f801680bb 0x7c02e864309b6 0x18e2a7877680bb)) (q (w 0x18437d854f0a01 0x17a03ac01f00ba 0x7a43ef860503e2 0x24364806300ea) (w 0x18437d8ac1002e 0xcaa02fc05d003e 0x17c03a81e90012 0x17600f805d00c2))) (q (q (w 0x194c3218b6706f1 0x14d400b801f00ba 0x14d4454801e80bb 0x15202ec05d0aae) (w 0xde202fc6990416 0x2402f40638912 0x45a02fc01f0d52 0x17440b487dd131a)) (q (w 0x7c299848900fa 0x1abc2a7869d06f2 0x24c0364075803e 0x17e02f80750d42) (w 0x1a640b280410bb5 0x222c2188395159a 0x14cc244807d010a 0x153c049861d00e2))))))) (q (q (q (q (q (q (w 0x113400f869d09b6 0x25640cc40418d52 0x1abc02080718d42 0x10602f86a70d3a) (w 0x1134020819f00c5 0x7c34e826500be 0x1abc2a7863b002e 0x149436c401780ba)) (q (w 0x5e00a80168083 0x603b833d0001 0x5c0e085330081 0x14cc292804a8083) (w 0x245f780410382 0x17ca020c01f002e 0x362025c615057e 0x7c3fb803f807e))) (q (q (w 0x2400b81c10a66 0x14cc01f405d8082 0xc3415384db0382 0x7c020801700ba) (w 0x4d400c8040807f 0x1b4a00bc03f002e 0x1b2436785df1086 0x5e01180168033)) (q (w 0x111c0d880310189 0x89c36440218042 0x180431f80318d32 0x1814148869c807f) (w 0x1760c8801e8083 0x6bc04c847f1231 0x17e00f812f12ea 0x18e00b8037088e)))) (q (q (q (w 0x7c02e80050515 0xeb202ec0170fd6 0x62400884170ae2 0xdc223813504be) (w 0x2c24d4075802e 0x1aac19c847d0b7e 0x1740158a33007a 0xdc03182d300ea)) (q (w 0x7c2238021046a 0xa4431d400b802e 0xfc00f40218bee 0x24c40b861c8057) (w 0xc04350403d8d5e 0x4a4019803c807f 0x9d201ec01f00c2 0x1a745be88c30066))) (q (q (w 0x2c015801f007a 0x8d439a8668807b 0x19240c682750136 0x5c01e863b18ea) (w 0xf6005801f17ca 0xcc033803f0d5d 0xfe00b801f000a 0x24c33a89ef0c39)) (q (w 0x194148854d06b6 0xfc1c48beb192a 0x27d400b8041051e 0x84005802b007a) (w 0x622005c02b007a 0x2c09a825f038a 0x4a2005c015002e 0x132010c53b04ca))))) (q (q (q (q (w 0x9e39a8895004e 0x21fc56383eb03b1 0xf4406c402b803e 0xfe0198004807b) (w 0xde2020c6990d92 0x7c01f80430ee2 0x9c3b8403f802e 0xcc09280d901b6)) (q (w 0x21fc00b803f0d3a 0x7a013c01f0016 0xc400f403f811e 0x1abc02180708063) (w 0xfe00b803f0d4e 0xe8c1ce83b30589 0x11c2f1843115f6 0x1ebc019807b1042))) (q (q (w 0xc401f869d1186 0x2c00b803b004e 0xac0204027803e 0x8401382350016) (w 0x7c013807d046a 0x1b4427d86d88043 0x9e29d801f10fe 0x14ec013813f0079)) (q (w 0x21fc01081c1003a 0x196a010c01f0016 0xa2013c01f10fe 0xe5400986771076) (w 0x1ec02386530862 0x1efc3d985390c92 0x7c43f8017004e 0x2c010863f0c76)))) (q (q (q (w 0x7fa005c023002a 0x6a010c01702fa 0x2244367401b802e 0x1474129402b8d32) (w 0xc600b854b0a9a 0xcd2005c0090015 0x1c8a019c06b158e 0x5402f403b87f2)) (q (w 0x11201ec017088e 0x94081403f8836 0x2c36a83b9005e 0x2b5c4bb402f802e) (w 0x2ac0024041803e 0x9436a87b8800b 0x2c00b83b9017a 0x1b342a98072804b))) (q (q (w 0x2fb402840438db2 0x1f40558032808b 0x5c01e80368067 0x1f40208698807b) (w 0x301c00f4041805e 0x1a72026c00b057e 0x237c094885b0002 0x13432c86a50bb6)) (q (w 0xfdc01e8491003e 0xbc03e800b057e 0x5444a985c08003 0x7c15f800109b2) (w 0x3212000c03d0016 0x30d41058b870f22 0x217c2bb80170d12 0x17601e801f0016)))))) (q (q (q (q (q (w 0xcd202fc03d0035 0x17402f807d000a 0x1ca002c8c910d6 0x1401e86cf1072) (w 0x9a4461405d8002 0xa4105803901b2 0x6c01e801f002e 0x1c035401b807a)) (q (w 0x4002803d0036 0xe9c344400580ba 0x176c0ae8af10872 0x24c30e80e110b6) (w 0xf400080050d42 0x60058017003e 0xb9415f87590bb5 0x13435780930c3a))) (q (q (w 0x9403e800b003e 0x1b3a002c0010082 0x1401b877b0086 0xa200dc001002e) (w 0x11c28f81b5008a 0x7c0198017003e 0x5c00280370ef6 0x1b2000c01b0002)) (q (w 0x4350809304ca 0x2a000c005003e 0x185a002c017017a 0x176432682e512a6) (w 0x82400586431086 0xafc03e801f0baa 0x1fac324800b005e 0x431f8653002e)))) (q (q (q (w 0x40d68c750cd2 0x600a8017003e 0xe5422c8bb90571 0x10e42c88abf0032) (w 0x4d400f803d038a 0x97c00589530382 0x10a200cc0170002 0x16a42c88abf1772)) (q (w 0xd541a7839515f6 0xfc0298339014e 0x70409a801f0022 0x4600b800104be) (w 0x70429d88c501b1 0x4401b801f0072 0x5400e800b12a6 0x6e000801704be))) (q (q (w 0x36402880d31869 0x960e0853b067a 0x6c012833501b1 0x7c01c81c10a76) (w 0x2c4a980190022 0x5c12f8015003a 0x63438440118002 0x6400887eb0c92)) (q (w 0x97c00a801d12a6 0x5c00f80010006 0x14ec0ec40018016 0x4600381d88007) (w 0x30ca00cc94d0251 0x198200dc66117da 0x434140258092 0x83c0134029803e))))) (q (q (q (q (w 0x1b42013c0010c76 0x141c3a0402f80b6 0xc5c147854b0062 0xafc24d84a90e76) (w 0x5c005801f0566 0x1b5400785ce8063 0x1dc401a80170042 0x12c2a887f48067)) (q (w 0xc4c00d882112a6 0x94019807d0156 0x2c063801f0062 0x1c0c3b88593005a) (w 0x1dc200dc001005e 0x15fc00b844900d2 0x6342c982330aea 0x4381801b0076))) (q (q (w 0x2b1c1f54025803e 0x94027807d0156 0x1dc4381801b0892 0x31ac0008017003e) (w 0x24cc03e401b8002 0xb639d8018804b 0x1d62017c87f003d 0x176c30e86af05ca)) (q (w 0x9401780030126 0x7c03d82bf00fa 0x2c00b801b0002 0xab400381cc8007) (w 0x6c000801702ba 0x1cec38040258016 0x12a436980250bbe 0x7c36886d915c2)))) (q (q (q (w 0xacc00b84f50002 0x42017c0030016 0x7c0ae82ad10fe 0x2c00d8001002e) (w 0x1cec00c80e68023 0x11c21880d90026 0x5c00f887f1582 0xbc008801b0002)) (q (w 0x12a402c40138006 0xc0098007001a 0x2c00f84f50566 0xe00b801b0002) (w 0xc00d800101ad 0x840078172800f 0x5c0278a27000a 0x6c02c40058016))) (q (q (w 0x2c0ae8383003e 0x6a44c5400d8002 0x1de400680d909aa 0x400f800500fa) (w 0xa2002c0030036 0x5740e3400d8036 0x3e00b80050016 0x305404989530059)) (q (w 0x314463487af12b2 0x3c560800d0462 0xc000800b003e 0x762002c007000a) (w 0x143bc80070036 0x400f887f0006 0xafc00880248007 0x6c01540058016))))))))) (q (q (q (w 0x400f800316fe 0x82400c8054800f 0x1c06c82a100ae 0xc5bf801b000a) (w 0x190a001c001003e 0x36407a87f100de 0xacc56f84a90c9a 0x82400b84f5035a)) (q (w 0x7c005809d0baa 0x192c32980270cf6 0xc0d6863f0c76 0x400b801f0036) (w 0xc203825e8007 0x54c29d8147002e 0x2c00b825f12a6 0x70400e8001003e))) (q (q (w 0x63405740058006 0x7c2c9803b0466 0x70400e80ab0002 0x14ec06c80050006) (w 0x97c4a98153003a 0x704000800b002e 0x54c32d801f0006 0x97c00e853b12a6)) (w 0x5c00f80030382 0x8c00a80010016 0x12 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h95 h97 h103 h108 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,Z2307,Z3925⟩,⟨(R u65 Z440 65),(R u95 Z1373 95),Z2682,Z4020⟩,⟨Z660,(R u127 (R u95 Z1594 95) 127),(R Z2938 u185 185),Z4118⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1223,(R Z2380 u126 126),Z3946⟩,⟨Z518,Z1427,Z2733,Z4040⟩,⟨Z724,(R u95 Z1638 95),Z3001,Z4156⟩,⟨(R u18 Z972 18),(R u112 Z2054 112),Z3495,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1268,Z2511,Z3967⟩,⟨Z557,Z1466,Z2795,Z4062⟩,⟨Z785,Z1781,(R Z3093 u188 188),Z785⟩,⟨Z1053,(R Z2112 u97 97),Z3774,Z1053⟩⟩,⟨⟨Z320,(R u82 Z1332 82),Z2623,Z3988⟩,⟨Z622,Z1510,(R Z2881 u184 184),Z4091⟩,⟨(R u112 Z823 112),Z1875,(R u63 Z3140 63),(R u112 Z823 112)⟩,⟨(R u82 Z1120 82),(R Z2196 u171 171),Z3904,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R (R Z2325 u111 111) u125 125),Z3930⟩,⟨(R u65 Z447 65),Z1381,Z2693,Z4026⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),Z2958,Z4122⟩,⟨Z922,(R u98 Z1950 98),(R u63 Z3269 63),Z922⟩⟩,⟨⟨Z185,Z1227,(R u63 Z2399 63),Z3951⟩,⟨Z530,Z1433,(R (R Z2748 u119 119) u125 125),Z4046⟩,⟨(R (R Z749 u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R u63 Z3019 63),Z4160⟩,⟨(R u82 Z1000 82),(R Z2060 u103 103),Z3553,(R u82 Z1000 82)⟩⟩,⟨⟨Z281,Z1280,(R (R Z2537 u97 97) u114 114),Z3975⟩,⟨Z592,(R (R Z1471 u31 31) u157 157),(R u63 Z2808 63),(R Z4067 u103 103)⟩,⟨Z794,(R (R Z1795 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z794⟩,⟨Z1065,(R u98 Z2148 98),Z3854,Z1065⟩⟩,⟨⟨(R Z350 u103 103),Z1350,(R (R Z2641 u119 119) u123 123),Z4005⟩,⟨Z633,Z1528,Z2901,Z4099⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,(R Z3201 u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1139,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3912,Z1139⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1199,Z2339,Z3937⟩,⟨Z486,Z1400,Z2700,Z4031⟩,⟨Z713,(R (R Z1628 u31 31) u160 160),(R Z2962 u123 123),Z4129⟩,⟨Z950,(R Z1983 u167 167),Z3318,Z950⟩⟩,⟨⟨(R u1 Z212 1),Z1231,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3958⟩,⟨Z543,Z1439,Z2753,Z4050⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),(R u63 Z3029 63),(R Z4164 u126 126)⟩,⟨(R u82 Z1011 82),Z2091,Z3641,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨(R Z613 u108 108),(R u95 Z1487 95),(R u63 Z2817 63),Z4074⟩,⟨(R u112 Z813 112),(R u98 Z1828 98),(R u63 Z3126 63),(R u112 Z813 112)⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3895,(R u82 Z1103 82)⟩⟩,⟨⟨Z393,(R (R Z1363 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),Z4010⟩,⟨Z651,Z1540,(R (R Z2909 u119 119) u128 128),(R Z4108 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u97 97) u103 103),(R u63 Z3234 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2227,Z3916,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1215,Z2362,Z3942⟩,⟨(R Z510 u66 66),Z1412,(R Z2722 u181 181),Z4035⟩,⟨Z719,(R u95 Z1633 95),Z2977,Z4141⟩,⟨Z962,Z2021,Z3328,Z962⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3963⟩,⟨Z548,Z1455,Z2776,Z4055⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3036 63),Z779⟩,⟨Z1037,Z2102,Z3730,Z1037⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R Z2615 u179 179),Z3983⟩,⟨(R Z617 u108 108),Z1503,(R u63 Z2824 63),(R Z4078 u126 126)⟩,⟨(R u112 Z819 112),(R u98 Z1841 98),(R u63 Z3136 63),(R u112 Z819 112)⟩,⟨(R u82 Z1113 82),Z2186,Z3900,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u95 Z1368 95),Z2678,(R Z4016 u126 126)⟩,⟨Z656,(R u127 (R u95 Z1586 95) 127),Z2928,(R Z4112 u103 103)⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u63 Z3239 63),(R u82 Z901 82)⟩,⟨(R u95 Z1160 95),(R Z2297 u173 173),Z3921,(R u95 Z1160 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1184,Z2320,Z3926⟩,⟨(R u65 Z441 65),Z1375,Z2690,(R Z4022 u103 103)⟩,⟨Z663,(R u127 (R u95 Z1595 95) 127),Z2946,Z4119⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u63 Z3265 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1224,(R u63 Z2394 63),Z3947⟩,⟨Z519,Z1429,Z2736,Z4042⟩,⟨Z735,(R u95 Z1640 95),Z3007,(R Z4157 u126 126)⟩,⟨(R u82 Z997 82),(R u112 Z2055 112),Z3496,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1271,Z2512,(R Z3969 u103 103)⟩,⟨Z558,Z1467,(R (R Z2800 u114 114) u126 126),Z4063⟩,⟨Z788,Z1782,(R Z3094 u188 188),Z788⟩,⟨Z1058,(R Z2114 u97 97),Z3800,Z1058⟩⟩,⟨⟨Z328,(R u82 Z1334 82),Z2624,(R Z3994 u103 103)⟩,⟨Z628,Z1513,(R Z2883 u184 184),Z4093⟩,⟨Z824,Z1877,(R Z3198 u190 190),Z824⟩,⟨(R u82 Z1121 82),Z2211,(R Z3906 u103 103),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,(R (R Z2326 u111 111) u125 125),Z3934⟩,⟨(R u65 Z449 65),(R u95 Z1384 95),(R Z2696 u114 114),Z4028⟩,⟨Z699,(R u95 Z1600 95),(R (R Z2959 u123 123) u125 125),(R Z4123 u126 126)⟩,⟨Z934,Z1955,(R u63 Z3271 63),Z934⟩⟩,⟨⟨(R Z190 u66 66),Z1228,(R u63 Z2401 63),Z3955⟩,⟨Z531,Z1436,(R (R Z2750 u119 119) u125 125),Z4047⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),(R u63 Z3023 63),(R Z4161 u126 126)⟩,⟨(R u82 Z1007 82),Z2064,Z3582,(R u82 Z1007 82)⟩⟩,⟨⟨Z293,Z1282,(R (R Z2538 u97 97) u114 114),Z3976⟩,⟨Z594,(R (R Z1473 u31 31) u157 157),(R u63 Z2811 63),Z4068⟩,⟨(R u112 Z807 112),Z1799,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u112 Z807 112)⟩,⟨Z1069,(R u98 Z2151 98),Z3857,Z1069⟩⟩,⟨⟨(R Z351 u103 103),Z1351,(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨Z634,Z1532,Z2904,(R Z4101 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R Z3202 u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1142,(R (R Z2220 u108 108) u123 123),Z3913,Z1142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1200,(R u112 Z2356 112),Z3938⟩,⟨Z497,Z1401,Z2703,Z4032⟩,⟨Z715,(R (R Z1629 u31 31) u160 160),(R (R Z2964 u123 123) u125 125),Z4130⟩,⟨Z952,(R Z1984 u167 167),Z3321,Z952⟩⟩,⟨⟨(R u1 Z213 1),Z1235,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3959⟩,⟨Z544,Z1440,Z2755,Z4051⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),(R u63 Z3030 63),Z4165⟩,⟨(R u82 Z1012 82),Z2093,Z3665,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),(R Z3980 u126 126)⟩,⟨(R Z614 u108 108),Z1490,(R u63 Z2820 63),Z4075⟩,⟨Z814,(R u98 Z1829 98),(R u63 Z3127 63),Z814⟩,⟨(R u82 Z1107 82),(R u98 Z2163 98),Z3896,(R u82 Z1107 82)⟩⟩,⟨⟨Z402,(R (R Z1364 u31 31) u155 155),Z2647,Z4011⟩,⟨Z652,(R Z1548 u126 126),(R (R Z2910 u119 119) u128 128),(R Z4109 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u63 Z3235 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2233,(R Z3917 u126 126),(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1217,Z2364,Z3943⟩,⟨Z512,Z1413,(R Z2724 u181 181),Z4036⟩,⟨Z720,(R u95 Z1634 95),Z2978,Z4153⟩,⟨Z963,(R u112 Z2051 112),Z3488,Z963⟩⟩,⟨⟨(R u65 Z231 65),Z1259,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3964⟩,⟨Z551,Z1456,Z2782,Z4059⟩,⟨Z780,Z1746,(R u63 Z3037 63),Z780⟩,⟨Z1038,Z2103,Z3756,Z1038⟩⟩,⟨⟨Z310,(R u82 Z1328 82),(R Z2616 u179 179),Z3984⟩,⟨Z618,Z1504,(R u63 Z2826 63),(R Z4079 u103 103)⟩,⟨Z820,(R Z1850 u108 108),(R u63 Z3137 63),Z820⟩,⟨(R u82 Z1114 82),Z2190,Z3901,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1369,Z2679,Z4017⟩,⟨Z657,(R u127 (R u95 Z1588 95) 127),(R Z2933 u185 185),(R (R Z4113 u103 103) u126 126)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u63 Z3241 63),(R u82 Z902 82)⟩,⟨(R u95 Z1166 95),(R Z2299 u173 173),Z3922,(R u95 Z1166 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,(R (R Z2323 u111 111) u125 125),(R Z3928 u103 103)⟩,⟨(R u65 Z443 65),(R u95 Z1378 95),Z2691,Z4023⟩,⟨Z664,(R u127 (R u95 Z1597 95) 127),Z2947,Z4120⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1944 98),(R u63 Z3266 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u63 Z2396 63),(R Z3949 u103 103)⟩,⟨Z522,Z1430,Z2745,Z4044⟩,⟨(R (R Z747 u31 31) u143 143),Z1649,(R (R Z3016 u114 114) u126 126),Z4158⟩,⟨(R u82 Z998 82),Z2056,Z3505,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2513,Z3970⟩,⟨Z559,(R (R Z1469 u31 31) u157 157),(R (R Z2804 u114 114) u126 126),(R Z4064 u126 126)⟩,⟨Z789,Z1792,Z3112,Z789⟩,⟨Z1059,(R Z2115 u97 97),Z3813,Z1059⟩⟩,⟨⟨Z340,Z1337,Z2630,Z3995⟩,⟨Z630,Z1516,(R Z2884 u184 184),Z4095⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R Z3199 u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1126,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3907,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1192,(R (R Z2328 u111 111) u125 125),Z3935⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),(R Z2697 u114 114),Z4029⟩,⟨Z701,Z1606,(R (R Z2960 u123 123) u125 125),Z4127⟩,⟨Z935,(R Z1979 u167 167),(R u63 Z3273 63),Z935⟩⟩,⟨⟨(R u1 Z205 1),Z1229,(R u63 Z2402 63),Z3956⟩,⟨Z539,Z1437,(R Z2751 u125 125),Z4048⟩,⟨Z751,(R u34 (R u1 Z1668 1) 34),(R u63 Z3024 63),Z4162⟩,⟨(R u82 Z1009 82),Z2076,Z3613,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1285,(R (R Z2539 u97 97) u114 114),Z3977⟩,⟨Z597,(R u95 Z1484 95),(R u63 Z2814 63),Z4069⟩,⟨(R u112 Z810 112),(R u34 Z1802 34),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u112 Z810 112)⟩,⟨Z1070,(R u98 Z2152 98),Z3866,Z1070⟩⟩,⟨⟨Z353,Z1356,(R Z2644 u123 123),Z4008⟩,⟨Z646,Z1534,(R (R Z2906 u119 119) u128 128),(R Z4103 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1899 u97 97) u103 103),(R u63 Z3232 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3914,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1202,(R u112 Z2357 112),(R Z3939 u126 126)⟩,⟨Z498,Z1404,Z2710,(R Z4033 u126 126)⟩,⟨Z716,(R (R Z1630 u31 31) u160 160),Z2965,Z4131⟩,⟨Z953,Z2011,Z3325,Z953⟩⟩,⟨⟨(R u65 Z221 65),Z1236,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),(R Z3960 u126 126)⟩,⟨Z545,Z1441,Z2767,(R Z4053 u103 103)⟩,⟨Z777,(R u98 Z1736 98),(R u63 Z3031 63),(R Z4166 u126 126)⟩,⟨Z1023,Z2094,Z3670,Z1023⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2594,Z3981⟩,⟨(R Z615 u108 108),(R Z1498 u125 125),(R u63 Z2821 63),Z4076⟩,⟨(R u112 Z816 112),(R u98 Z1837 98),(R u63 Z3128 63),(R u112 Z816 112)⟩,⟨(R u82 Z1108 82),(R Z2166 u108 108),Z3897,(R u82 Z1108 82)⟩⟩,⟨⟨Z406,(R (R Z1366 u31 31) u155 155),Z2652,Z4012⟩,⟨Z653,(R Z1551 u126 126),Z2912,(R Z4110 u103 103)⟩,⟨(R u18 Z890 18),(R u34 Z1911 34),(R u63 Z3237 63),(R u18 Z890 18)⟩,⟨Z1156,(R Z2249 u48 48),Z3918,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1218,(R u112 Z2368 112),Z3944⟩,⟨Z513,Z1418,(R Z2726 u181 181),(R Z4038 u103 103)⟩,⟨Z721,(R u95 Z1635 95),Z2994,Z4154⟩,⟨Z964,(R u112 Z2052 112),Z3489,Z964⟩⟩,⟨⟨(R u65 Z232 65),Z1260,Z2488,Z3965⟩,⟨Z554,Z1457,Z2783,Z4060⟩,⟨Z782,Z1763,Z3042,Z782⟩,⟨Z1043,Z2106,Z3767,Z1043⟩⟩,⟨⟨Z314,(R u82 Z1329 82),(R Z2619 u179 179),Z3985⟩,⟨Z619,Z1507,Z2859,Z4081⟩,⟨(R u112 Z821 112),Z1852,(R u63 Z3138 63),(R u112 Z821 112)⟩,⟨(R u82 Z1115 82),(R Z2193 u171 171),Z3902,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1370,Z2680,Z4018⟩,⟨Z658,(R u127 (R u95 Z1589 95) 127),(R Z2934 u185 185),Z4114⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u63 Z3242 63),(R u82 Z903 82)⟩,⟨(R u95 Z1169 95),(R Z2300 u173 173),Z3923,(R u95 Z1169 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1188,(R Z2324 u111 111),Z3929⟩,⟨(R u65 Z446 65),(R u95 Z1379 95),Z2692,Z4024⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),Z2948,Z4121⟩,⟨Z917,(R u98 Z1948 98),(R u63 Z3268 63),Z917⟩⟩,⟨⟨Z172,Z1226,(R u63 Z2398 63),Z3950⟩,⟨Z524,Z1432,(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨(R (R Z748 u31 31) u143 143),(R Z1658 u128 128),(R (R Z3017 u114 114) u126 126),Z4159⟩,⟨(R u82 Z999 82),(R u112 Z2057 112),Z3524,(R u82 Z999 82)⟩⟩,⟨⟨Z244,Z1277,Z2525,Z3971⟩,⟨Z565,(R (R Z1470 u31 31) u157 157),(R (R Z2805 u114 114) u126 126),Z4065⟩,⟨Z791,(R (R Z1794 u97 97) u103 103),(R (R (R Z3118 u108 108) u123 123) u128 128),Z791⟩,⟨Z1064,(R u34 Z2119 34),Z3852,Z1064⟩⟩,⟨⟨(R Z348 u103 103),Z1341,Z2636,Z3996⟩,⟨Z632,Z1527,Z2897,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,(R Z3200 u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,(R (R Z2218 u108 108) u111 111),Z3908,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1196,Z2329,Z3936⟩,⟨(R u65 Z452 65),Z1394,(R Z2699 u114 114),Z4030⟩,⟨Z704,(R (R Z1627 u31 31) u160 160),(R (R Z2961 u123 123) u125 125),Z4128⟩,⟨Z940,(R Z1982 u167 167),Z3317,Z940⟩⟩,⟨⟨(R u1 Z211 1),Z1230,(R u112 Z2476 112),Z3957⟩,⟨Z542,Z1438,(R (R Z2752 u119 119) u125 125),(R Z4049 u126 126)⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1669 1) 34),(R u63 Z3025 63),Z4163⟩,⟨(R u82 Z1010 82),Z2089,Z3632,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨Z603,(R u95 Z1485 95),(R u63 Z2815 63),Z4073⟩,⟨(R u112 Z812 112),(R u98 Z1826 98),(R u63 Z3125 63),(R u112 Z812 112)⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3868,(R u18 Z1089 18)⟩⟩,⟨⟨Z392,Z1357,(R (R Z2645 u119 119) u123 123),Z4009⟩,⟨Z648,Z1538,(R (R Z2907 u119 119) u128 128),(R Z4104 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1900 u97 97) u103 103),(R u63 Z3233 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2222 u111 111) u123 123),Z3915,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1212,(R u112 Z2359 112),Z3940⟩,⟨(R Z509 u66 66),Z1407,(R Z2721 u181 181),Z4034⟩,⟨Z718,(R (R Z1631 u31 31) u160 160),Z2966,(R Z4132 u126 126)⟩,⟨Z961,Z2014,Z3327,Z961⟩⟩,⟨⟨(R u65 Z226 65),Z1247,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3962⟩,⟨Z547,Z1447,Z2768,Z4054⟩,⟨Z778,(R u98 Z1739 98),(R u63 Z3035 63),(R Z4167 u126 126)⟩,⟨Z1025,Z2096,Z3704,Z1025⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2603,Z3982⟩,⟨(R Z616 u108 108),Z1500,(R u63 Z2823 63),Z4077⟩,⟨(R u112 Z818 112),(R u98 Z1838 98),(R u63 Z3135 63),(R u112 Z818 112)⟩,⟨(R u82 Z1109 82),Z2170,Z3899,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1367 u31 31) u155 155),Z2673,Z4014⟩,⟨Z654,(R u127 (R u95 Z1583 95) 127),Z2916,(R Z4111 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 Z3238 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1157 95),Z2276,Z3919,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1222,(R u112 Z2370 112),Z3945⟩,⟨Z517,Z1424,Z2732,Z4039⟩,⟨Z722,(R u95 Z1637 95),Z2995,Z4155⟩,⟨Z966,Z2053,Z3491,Z966⟩⟩,⟨⟨(R u65 Z233 65),Z1265,Z2499,Z3966⟩,⟨Z556,Z1465,Z2789,Z4061⟩,⟨Z783,Z1780,Z3071,Z783⟩,⟨Z1046,Z2109,Z3773,Z1046⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R Z2620 u179 179),Z3986⟩,⟨Z621,Z1509,(R Z2880 u184 184),Z4083⟩,⟨(R u112 Z822 112),Z1866,(R u63 Z3139 63),(R u112 Z822 112)⟩,⟨(R u82 Z1119 82),(R Z2195 u171 171),Z3903,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u95 Z1372 95),Z2681,Z4019⟩,⟨Z659,(R u127 (R u95 Z1592 95) 127),(R Z2935 u185 185),Z4116⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u63 Z3244 63),(R u82 Z906 82)⟩,⟨(R Z1178 u119 119),(R Z2302 u173 173),Z3924,(R Z1178 u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
