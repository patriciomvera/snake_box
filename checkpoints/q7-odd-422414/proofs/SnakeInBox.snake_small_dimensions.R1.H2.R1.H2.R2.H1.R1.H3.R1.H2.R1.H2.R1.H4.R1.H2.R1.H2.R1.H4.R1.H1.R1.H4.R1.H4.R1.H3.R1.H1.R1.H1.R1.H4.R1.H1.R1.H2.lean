import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2561501 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 101717040857256) (lf 130307900334251) (lf 15435874371)) (node (lf 7969714099905612644488) (lf 15503794375) (lf 8255266875) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1728595) (lf 100065222246416) (lf 1368103)) (node (lf 1450033) (lf 68725718605853) (lf 13825064995) (lf 1450033))) (node (node (lf 110512261177481) (lf 1548349) (lf 7449927727) (lf 14362124374)) (node (lf 14631256219) (lf 1663051) (lf 3162371) (lf 14631256219)) (node (lf 3825606697) (lf 16443416787) (lf 95667712540696) (lf 3825606697)) (node (lf 63225610018867) (lf 6376054815) (lf 126455514972206) (lf 63225610018867))) (node (node (lf 1187857) (lf 4362592287) (lf 549502933931933746) (lf 15704342624)) (node (lf 18144022470673) (lf 14832771277) (lf 3244331) (lf 18144022470673)) (node (lf 129204361732267) (lf 118761685926038) (lf 100066027552796) (lf 129204361732267)) (node (lf 16443154611) (lf 827491) (lf 133053121708086) (lf 16443154611))) (node (node (lf 117108525703317) (lf 11953940565911115726914) (lf 134706483601589) (lf 15436054630)) (node (lf 88521223381137) (lf 114363102478478) (lf 3342691) (lf 88521223381137)) (node (lf 15906349229) (lf 1794139) (lf 12482723870) (lf 15906349229)) (node (lf 101167352135830) (lf 127558852821158) (lf 548928) (lf 101167352135830)))) (node (node (node (lf 1630345) (lf 67624059232283) (lf 129758144512170) (lf 117661569302606)) (node (lf 1269787) (lf 15503909063) (lf 68727731888189) (lf 1269787)) (node (lf 100617059377319) (lf 102158438020455122562727954) (lf 113259361976336) (lf 100617059377319)) (node (lf 35737416605713) (lf 121510733455517) (lf 983075) (lf 35737416605713))) (node (node (lf 112161729937549) (lf 68723839311931) (lf 15906709681) (lf 133055269191766)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 3326211) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 14564368533) (lf 10201096216) (lf 12416524455)) (node (lf 102816619602099) (lf 436900847076180048) (lf 11677958190) (lf 102816619602099))) (node (node (lf 7674566190327676371080) (lf 4228309023) (lf 133605898215603) (lf 15435874405)) (node (lf 35736342749209) (lf 61028331806795) (lf 3309875) (lf 35736342749209)) (node (lf 128654538801323) (lf 1777753) (lf 113260167282716) (lf 128654538801323)) (node (lf 16443220149) (lf 1876195) (lf 12482797626) (lf 16443220149))) (node (node (lf 47830836387863) (lf 1745101) (lf 66528238960728) (lf 16241328242)) (node (lf 352291) (lf 53331750412365) (lf 3309933) (lf 352291)) (node (lf 61026184060967) (lf 4501428942933745811482) (lf 14362001438) (lf 61026184060967)) (node (lf 35737953558581) (lf 66527500755017) (lf 786496) (lf 35737953558581)))) (node (node (node (lf 1368215) (lf 4501284809600976371738) (lf 13429720636300764741676) (lf 15369617486)) (node (lf 32437673615379) (lf 7047028745) (lf 563017031415988284) (lf 32437673615379)) (node (lf 127005875314855) (lf 133605361377491) (lf 15369109520) (lf 127005875314855)) (node (lf 11879702701) (lf 6510338139) (lf 11677466670) (lf 11879702701))) (node (node (lf 43433863553039) (lf 68723839311917) (lf 1908945) (lf 15369715802)) (node (lf 34636696870935) (lf 128657491853515) (lf 3293461) (lf 34636696870935)) (node (lf 12416524425) (lf 423386749323591702) (lf 10201333784) (lf 12416524425)) (node (lf 102266796671155) (lf 1859683) (lf 113261912113206) (lf 102266796671155))) (node (node (lf 3422724115) (lf 292768064666533936) (lf 1099011914909499570) (lf 16242221170)) (node (lf 53330676293663) (lf 61028197523471) (lf 3227973) (lf 53330676293663)) (node (lf 7315365933) (lf 66526426882073) (lf 15369207836) (lf 7315365933)) (node (lf 279253966913945638) (lf 1892455) (lf 12483035194) (lf 279253966913945638))) (node (node (lf 47832447049751) (lf 1630279) (lf 8389615731) (lf 47832447049751)) (node (lf 10773348927599370633250) (lf 14027448525) (lf 3309941) (lf 10773348927599370633250)) (node (lf 4058562945784431853582) (lf 120960977617050) (lf 15435874334) (lf 4058562945784431853582)) (node (lf 66524279136297) (lf 15638257833) (lf 15704342592) (lf 66524279136297)))) (node (node (node (lf 10268844169) (lf 103366643826858) (lf 7449960551) (lf 13825409102)) (node (lf 50031738740763) (lf 14564335817) (lf 909407) (lf 50031738740763)) (node (lf 15503581351) (lf 133055538446547) (lf 9664659472) (lf 15503581351)) (node (lf 11879686289) (lf 6376087639) (lf 119858445107246) (lf 11879686289))) (node (node (lf 11745239183) (lf 103915929829532) (lf 1990771) (lf 14630715482)) (node (lf 3468267126628559273998) (lf 14027432139) (lf 3260709) (lf 3468267126628559273998)) (node (lf 25841543503883) (lf 119311441748119) (lf 10201530392) (lf 25841543503883)) (node (lf 7852171315) (lf 133606435250403) (lf 12214640694) (lf 7852171315))) (node (node (lf 5570256915) (lf 581699) (lf 66528306159669) (lf 1876092)) (node (lf 53330676293661) (lf 4058707078016750108686) (lf 3162451) (lf 53330676293661)) (node (lf 15906218155) (lf 119311441764505) (lf 10469965852) (lf 15906218155)) (node (lf 101717107957911) (lf 128108608643271) (lf 128655343566906) (lf 101717107957911))) (node (node (lf 14429905047) (lf 127007486189767) (lf 8255332459) (lf 14429905047)) (node (lf 1482925) (lf 14027448465) (lf 83572547584016) (lf 1482925)) (node (lf 96768768688294) (lf 53332555817045) (lf 1015838) (lf 96768768688294)) (node (lf 66524816023593) (lf 59930565173323) (lf 13825065027) (lf 66524816023593))))) (node (node (node (node (lf 1171593) (lf 101716906541208) (lf 130307900137643) (lf 15704342595)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 8255135803) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 63228026200147) (lf 102264245534736) (lf 56628540153895)) (node (lf 35737416622125) (lf 68725987057749) (lf 14362001443) (lf 35737416622125))) (node (node (lf 2885902347) (lf 35738222026805) (lf 7449731119) (lf 15369683030)) (node (lf 103914654638235) (lf 58829979639883) (lf 3187075) (lf 103914654638235)) (node (lf 7046832169) (lf 14295916693) (lf 100065759117336) (lf 7046832169)) (node (lf 63225878454323) (lf 6375989279) (lf 128654538260526) (lf 63225878454323))) (node (node (lf 114910844559501) (lf 4228341807) (lf 549502933931802674) (lf 16241279072)) (node (lf 35736342749213) (lf 15906513101) (lf 3211569) (lf 35736342749213)) (node (lf 129205167038635) (lf 972895731106496662) (lf 102265050841116) (lf 129205167038635)) (node (lf 12685090997) (lf 860261) (lf 12214796342) (lf 12685090997))) (node (node (lf 116560313417877) (lf 1679561) (lf 134705476960436) (lf 133056611369066)) (node (lf 10805805208) (lf 114363102445710) (lf 3211625) (lf 10805805208)) (node (lf 8707709976289488486540) (lf 67626206978075) (lf 524318) (lf 8707709976289488486540)) (node (lf 101167352037526) (lf 127558852591782) (lf 13825065024) (lf 101167352037526)))) (node (node (node (lf 1237135) (lf 4501284810151336230954) (lf 129758144315562) (lf 119860592590926)) (node (lf 32437673631771) (lf 1035945575865450695) (lf 68727329235005) (lf 32437673631771)) (node (lf 11745435815) (lf 120410953392339) (lf 117657408552976) (lf 11745435815)) (node (lf 35737416572945) (lf 121510733389981) (lf 1015843) (lf 35737416572945))) (node (node (lf 1171471) (lf 68723570860077) (lf 1941713) (lf 14362280022)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 3350935) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 16443482325) (lf 113259898847256) (lf 15637749927)) (node (lf 133602945179827) (lf 436900847076180000) (lf 102266795671606) (lf 133602945179827))) (node (node (lf 7674638247921714299016) (lf 4228243487) (lf 134156727894226) (lf 15436914790)) (node (lf 53328528793625) (lf 61028331806791) (lf 3350935) (lf 53328528793625)) (node (lf 128655344107691) (lf 53332287348809) (lf 117658213859356) (lf 128655344107691)) (node (lf 16443154581) (lf 1908965) (lf 113262180548666) (lf 16443154581))) (node (node (lf 47832447000599) (lf 1876173) (lf 66528238960696) (lf 16241361010)) (node (lf 417827) (lf 53331750412361) (lf 3285391) (lf 417827)) (node (lf 61026184060943) (lf 4501428942383386017818) (lf 14630469662) (lf 61026184060943)) (node (lf 35737953558569) (lf 66527500754985) (lf 827456) (lf 35737953558569)))) (node (node (node (lf 1630359) (lf 103916399648939) (lf 15906726093) (lf 126457662455886)) (node (lf 50029859659795) (lf 14027399367) (lf 1007727) (lf 50029859659795)) (node (lf 15503532199) (lf 119861130461395) (lf 126453501706256) (lf 15503532199)) (node (lf 97318524493969) (lf 6510338135) (lf 11677491246) (lf 97318524493969))) (node (node (lf 25840603750411) (lf 68723839311901) (lf 1908913) (lf 126458467762266)) (node (lf 3468132018089646800910) (lf 1679437) (lf 3178789) (lf 3468132018089646800910)) (node (lf 15637881001) (lf 423386749323493398) (lf 126454038577176) (lf 15637881001)) (node (lf 133053122248883) (lf 63229100089443) (lf 117659958689846) (lf 133053122248883))) (node (node (lf 3422740499) (lf 292768064666533920) (lf 133605831098546) (lf 983141)) (node (lf 35736342732825) (lf 4058707078566841499718) (lf 3260741) (lf 35736342732825)) (node (lf 11879686315) (lf 66526963769429) (lf 126454307012636) (lf 11879686315)) (node (lf 279253966913945622) (lf 61029942616163) (lf 12483076154) (lf 279253966913945622))) (node (node (lf 12282175639) (lf 47834058006599) (lf 8389615723) (lf 12282175639)) (node (lf 1417385) (lf 114912858316945) (lf 3252619) (lf 1417385)) (node (lf 4058562945784431820814) (lf 120960977551514) (lf 15704342558) (lf 4058562945784431820814)) (node (lf 66524279136281) (lf 15638012073) (lf 16241279040) (lf 66524279136281)))) (node (node (node (lf 11342651529) (lf 103366643826842) (lf 7449960527) (lf 13825441870)) (node (lf 120409073885339) (lf 15638077641) (lf 909375) (lf 120409073885339)) (node (lf 15503646887) (lf 7852433429) (lf 9664692240) (lf 15503646887)) (node (lf 11879653521) (lf 6376087631) (lf 11677728814) (lf 11879653521))) (node (node (lf 13892722831) (lf 4362592315) (lf 67627817787443) (lf 14630748250)) (node (lf 3468267126078467915790) (lf 14832738507) (lf 3309861) (lf 3468267126078467915790)) (node (lf 58827831894059) (lf 119311441649815) (lf 10201563160) (lf 58827831894059)) (node (lf 12416622771) (lf 128658297356515) (lf 15369420854) (lf 12416622771))) (node (node (lf 5570453523) (lf 614467) (lf 68727329415221) (lf 128658296356966)) (node (lf 53328528744465) (lf 114912858300559) (lf 3318163) (lf 53328528744465)) (node (lf 12685025453) (lf 119311441666201) (lf 10469998620) (lf 12685025453)) (node (lf 101717107859607) (lf 128108608643239) (lf 133053390143546) (lf 101717107859607))) (node (node (lf 3246879176145877778452) (lf 13893181639) (lf 8255332443) (lf 3246879176145877778452)) (node (lf 1876141) (lf 14027432081) (lf 85771570872336) (lf 1876141)) (node (lf 96768768688270) (lf 53332555817037) (lf 12214255651) (lf 96768768688270)) (node (lf 66524816023577) (lf 4501501009324950700106) (lf 14362001475) (lf 66524816023577))))) (node (node (node (node (lf 1237129) (lf 1531963) (lf 129207851638955) (lf 983107)) (node (lf 7969822190145161576584) (lf 14430101703) (lf 68727732084829) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 63228026216531) (lf 9664200720) (lf 56628540203047)) (node (lf 35737416622121) (lf 68725987057741) (lf 15435874339) (lf 35737416622121))) (node (node (lf 95118293082253) (lf 35738222026797) (lf 13503516619794991923246) (lf 126458199326806)) (node (lf 103914386186381) (lf 120410416455883) (lf 3285391) (lf 103914386186381)) (node (lf 7046897705) (lf 14832836821) (lf 102264782405656) (lf 7046897705)) (node (lf 63225878470707) (lf 53332555800609) (lf 133052584837166) (lf 63225878470707))) (node (node (lf 114910844690577) (lf 4228341791) (lf 549502383035138098) (lf 983136)) (node (lf 53328528793629) (lf 15906611405) (lf 3162419) (lf 53328528793629)) (node (lf 129205167055019) (lf 118761685827734) (lf 10469507100) (lf 129205167055019)) (node (lf 12416622741) (lf 893029) (lf 12214829110) (lf 12416622741))) (node (node (lf 1237015) (lf 1745097) (lf 66528306077785) (lf 15704457322)) (node (lf 10805772432) (lf 113813011087502) (lf 3309929) (lf 10805772432)) (node (lf 1433647) (lf 4501428942933745877066) (lf 548894) (lf 1433647)) (node (lf 100617260679318) (lf 127008761233574) (lf 14362001472) (lf 100617260679318)))) (node (node (node (lf 1368207) (lf 4501284810151336230938) (lf 129207784521898) (lf 13825212494)) (node (lf 50029859676187) (lf 1646665) (lf 563017031416119388) (lf 50029859676187)) (node (lf 127005338443943) (lf 133605092925651) (lf 119856431841296) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 121510666338508) (lf 100067235512366) (lf 11215841098488869093392))) (node (node (lf 25840603766799) (lf 68723570860061) (lf 1941681) (lf 14362312790)) (node (lf 8117414157133615890572) (lf 119860593524939) (lf 3178773) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 1761367) (lf 117657945423896) (lf 12416589993)) (node (lf 133603213615283) (lf 436900847076114464) (lf 12214337590) (lf 133603213615283))) (node (node (lf 7674638256168252850312) (lf 35738222010417) (lf 134156727894194) (lf 15705350250)) (node (lf 35736342749201) (lf 61028331806735) (lf 3178821) (lf 35736342749201)) (node (lf 3288703019) (lf 66526963769431) (lf 119857237147676) (lf 3288703019)) (node (lf 9002857885867424759956) (lf 1941733) (lf 117660227125306) (lf 9002857885867424759956))) (node (node (lf 30238650327059) (lf 1876181) (lf 66528238829624) (lf 1015928)) (node (lf 811043) (lf 53331750412305) (lf 3309935) (lf 811043)) (node (lf 61026049777679) (lf 120410684874907) (lf 786462) (lf 61026049777679)) (node (lf 35737953558553) (lf 13282128667113555558440) (lf 1876032) (lf 35737953558553)))) (node (node (node (lf 1630375) (lf 103916399583387) (lf 15906726061) (lf 128656685744206)) (node (lf 32437673615371) (lf 14564270279) (lf 1007711) (lf 32437673615371)) (node (lf 12282355879) (lf 133055269994707) (lf 128652524994576) (lf 12282355879)) (node (lf 11879702697) (lf 6510338127) (lf 113261375242286) (lf 11879702697))) (node (node (lf 43433863536651) (lf 103916399665309) (lf 1712305) (lf 128657491050586)) (node (lf 3468267126628559306774) (lf 6241787981) (lf 3195173) (lf 3468267126628559306774)) (node (lf 8560118009301034123400) (lf 423386199232135190) (lf 128653061865496) (lf 8560118009301034123400)) (node (lf 133053390684339) (lf 106993846205060452603936802) (lf 119858981978166) (lf 133053390684339))) (node (node (lf 5570224147) (lf 292768064666468384) (lf 2007157) (lf 1876088)) (node (lf 35736342732817) (lf 4058707078566841499662) (lf 3293509) (lf 35736342732817)) (node (lf 12684992683) (lf 66526963769417) (lf 128653330300956) (lf 12684992683)) (node (lf 279253966913847318) (lf 57731273482311) (lf 15369453626) (lf 279253966913847318))) (node (node (lf 14429659287) (lf 56630687948871) (lf 8389615707) (lf 14429659287)) (node (lf 1482921) (lf 14027448521) (lf 3187075) (lf 1482921)) (node (lf 4058562945234340462606) (lf 120410617757850) (lf 16241279006) (lf 4058562945234340462606)) (node (lf 66524816023605) (lf 1049465172316979368) (lf 983104) (lf 66524816023605)))) (node (node (node (lf 92919001391241) (lf 103366643761306) (lf 7449960495) (lf 119861129461846)) (node (lf 12483526811) (lf 15638143177) (lf 778303) (lf 12483526811)) (node (lf 1384489) (lf 14564368595) (lf 85772107743256) (lf 1384489)) (node (lf 797232803100295312) (lf 6376087583) (lf 11677769774) (lf 797232803100295312))) (node (node (lf 113811198713999) (lf 4362592311) (lf 64329148424243) (lf 1876064)) (node (lf 1318945) (lf 15906480331) (lf 3326245) (lf 1318945)) (node (lf 90068884478223274941366282) (lf 118211661586583) (lf 10469228572) (lf 90068884478223274941366282)) (node (lf 12685058227) (lf 133056343867619) (lf 126456051843126) (lf 12685058227))) (node (node (lf 10182981059645553156114) (lf 680003) (lf 68727597867061) (lf 133056342933606)) (node (lf 53330676293657) (lf 114363102478534) (lf 3162467) (lf 53330676293657)) (node (lf 15906250925) (lf 119311374647496) (lf 11677319198) (lf 15906250925)) (node (lf 828762948696850582) (lf 128108608413863) (lf 12483231802) (lf 828762948696850582))) (node (node (lf 3246879176145877778440) (lf 127008023060679) (lf 8255332411) (lf 3246879176145877778440)) (node (lf 1876149) (lf 14027399313) (lf 9663922192) (lf 1876149)) (node (lf 96768768655502) (lf 68725987057755) (lf 12482723875) (lf 96768768655502)) (node (lf 101717107974297) (lf 4501501008774590709802) (lf 14630469699) (lf 101717107974297))))) (node (node (node (node (lf 1368201) (lf 67624059232299) (lf 129758144512202) (lf 1015875)) (node (lf 7969822190145161560200) (lf 15503843527) (lf 68727732084797) (lf 7969822190145161560200)) (node (lf 10847144907794660253730) (lf 102157552558725185994768402) (lf 9664225296) (lf 10847144907794660253730)) (node (lf 35737416622097) (lf 68725987057693) (lf 16241279011) (lf 35737416622097))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 1941737) (lf 128657222615126)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 3293443) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 16443449557) (lf 10201071640) (lf 11879653543)) (node (lf 92487031319405306755432466) (lf 53332287299617) (lf 11677925422) (lf 92487031319405306755432466))) (node (node (lf 6493974569610265067656) (lf 4228309039) (lf 134706483716307) (lf 1015904)) (node (lf 18144022437905) (lf 1695823) (lf 3277107) (lf 18144022437905)) (node (lf 102266259734699) (lf 118211594469526) (lf 10469531676) (lf 102266259734699)) (node (lf 16443187381) (lf 958565) (lf 12482773050) (lf 16443187381))) (node (node (lf 30238650343447) (lf 1876169) (lf 66528305946681) (lf 15704490090)) (node (lf 319523) (lf 1712209) (lf 3244397) (lf 319523)) (node (lf 61026184060971) (lf 4501428942933745877018) (lf 13825064990) (lf 61026184060971)) (node (lf 1515577) (lf 1908841) (lf 14630469696) (lf 1515577)))) (node (node (node (lf 1630351) (lf 4501284810151336165402) (lf 1941613) (lf 13825253454)) (node (lf 50031738724379) (lf 5973352521) (lf 563017031416119356) (lf 50031738724379)) (node (lf 12282306727) (lf 133605361361107) (lf 9664462864) (lf 12282306727)) (node (lf 97318524526737) (lf 121510263619740) (lf 102266258800686) (lf 97318524526737))) (node (node (lf 43432789811215) (lf 68723839311925) (lf 15906513073) (lf 14630518874)) (node (lf 17044242358287) (lf 128656686547147) (lf 3277077) (lf 17044242358287)) (node (lf 15637815465) (lf 423386749323591750) (lf 119856968712216) (lf 15637815465)) (node (lf 133603213631667) (lf 436900846807679008) (lf 12214362166) (lf 133603213631667))) (node (node (lf 7674638256168252833928) (lf 35737953509409) (lf 134156727763122) (lf 16241279077)) (node (lf 53328528793617) (lf 61028197556239) (lf 3195205) (lf 53328528793617)) (node (lf 7315267629) (lf 53332287348761) (lf 10469769244) (lf 7315267629)) (node (lf 1499191) (lf 2007269) (lf 119859250413626) (lf 1499191))) (node (node (lf 47830836371475) (lf 125358554317000) (lf 66527433523256) (lf 47830836371475)) (node (lf 434217) (lf 53331750363153) (lf 3342703) (lf 434217)) (node (lf 4058562945784431853606) (lf 120960977617098) (lf 1875998) (lf 4058562945784431853606)) (node (lf 66524816023607) (lf 15638257865) (lf 15435874368) (lf 66524816023607)))) (node (node (node (lf 891803995751956616) (lf 102816351084699) (lf 130307900154029) (lf 133054732320846)) (node (lf 50029859659787) (lf 15638012103) (lf 1007679) (lf 50029859659787)) (node (lf 127005875364007) (lf 133055538430163) (lf 133050571571216) (lf 127005875364007)) (node (lf 11879702673) (lf 6510338079) (lf 117659421818926) (lf 11879702673))) (node (node (lf 43433863667727) (lf 103916399599773) (lf 129757943038128) (lf 133055537627226)) (node (lf 3468267126628559306766) (lf 7315529805) (lf 3227941) (lf 3468267126628559306766)) (node (lf 1400875) (lf 119311441748167) (lf 133051108442136) (lf 1400875)) (node (lf 4094074931) (lf 106994141370980030466244642) (lf 12214599734) (lf 4094074931))) (node (node (lf 3422773267) (lf 292768064398032928) (lf 68727597867123) (lf 1015909)) (node (lf 53328528777233) (lf 4058707078566841466894) (lf 3342661) (lf 53328528777233)) (node (lf 11611234445) (lf 66526963769369) (lf 133051376877596) (lf 11611234445)) (node (lf 101717107957927) (lf 495452590436827174) (lf 126456320278586) (lf 101717107957927))) (node (node (lf 118209782161559) (lf 118211393167559) (lf 8389615675) (lf 118209782161559)) (node (lf 1876137) (lf 114912858284177) (lf 3219847) (lf 1876137)) (node (lf 792729753094504590) (lf 1810525) (lf 983070) (lf 792729753094504590)) (node (lf 35737953443865) (lf 1925227) (lf 1015872) (lf 35737953443865)))) (node (node (node (lf 110511187435657) (lf 102816283967642) (lf 7449927759) (lf 14362083414)) (node (lf 14631010459) (lf 8560262142083443769480) (lf 67077592039486) (lf 14631010459)) (node (lf 3288670247) (lf 14832804051) (lf 10200793112) (lf 3288670247)) (node (lf 1466419) (lf 6376054863) (lf 15369355310) (lf 1466419))) (node (node (lf 13892968591) (lf 4362592303) (lf 549502933931933778) (lf 15435874400)) (node (lf 18144022470681) (lf 13758980237) (lf 3162407) (lf 18144022470681)) (node (lf 102816082665643) (lf 118761685926086) (lf 95667980976156) (lf 102816082665643)) (node (lf 12148170901) (lf 133056612303075) (lf 128655075131446) (lf 12148170901))) (node (node (lf 99516339658901) (lf 811075) (lf 112434676543674628493180980) (lf 15436021862)) (node (lf 53330676293649) (lf 936862535504150670) (lf 3309923) (lf 53330676293649)) (node (lf 12684992653) (lf 119311240331416) (lf 12214255646) (lf 12684992653)) (node (lf 101167352135846) (lf 127558852821190) (lf 12483264570) (lf 101167352135846))) (node (node (lf 6789122479188201341064) (lf 14430052551) (lf 8255266907) (lf 6789122479188201341064)) (node (lf 125356406571176) (lf 941365585509941392) (lf 95667175669776) (lf 125356406571176)) (node (lf 96218677297294) (lf 53332555816989) (lf 524323) (lf 96218677297294)) (node (lf 101717107875993) (lf 130307900334283) (lf 786499) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ba337c311067d 0xa4c17046718532 0x1d41a2467385ca 0x19de0c382568ceb) (w 0x14ca33cc10507ad 0x19ee32f863f06ae 0xd7a33ec1ef08d5 0xee41ef467f8532)) (q (w 0x1a0e00583448d03 0xd6c137468585c6 0x8fc11e858c8d0f 0x1a2e0fd82568d13) (w 0x1a360688397075d 0x2e2347c483093d 0x3417146918482 0x8f40f781d08d27))) (q (q (w 0x1a5e00582e48d2b 0xdba34cc2ab06dd 0x2c171469b8622 0x1a7e15c86708d3b) (w 0x37c1d746a185c6 0xbcc17b826e8d47 0x1a960a2817e85e7 0x4540f146a7822a)) (q (w 0xeba355c0730d53 0xd3423646ad85ce 0xf5c08081e48d5f 0x1ace1f384688d63) (w 0x1ad62d682490ac5 0x1ade23f84810b9d 0xb9235cc099016d 0xe5c2b546a18d42)))) (q (q (q (w 0xe742b646bb8722 0x143a35dc6bb0c5e 0x163a35ec0d1019a 0xeba35fc23f0476) (w 0x4641f146c1869a 0x131627a84c48d87 0x1b1614b83dd07e9 0xd12363c1c708c5)) (q (w 0x9ba364c2930532 0x19c05c46cb85e2 0x1b3e12480cb0d9b 0x1b46068822904a5) (w 0xf82369c31d0d3d 0x90412a46d5822e 0x1b660ff807e8daf 0x177a36dc23b04a9))) (q (q (w 0x135a36ec5cf08ea 0x1b7e25e82610956 0x1a1a370c28305b9 0xe84304468786b2) (w 0xe7c2b446e38ace 0x832371c6e30746 0x9142b146e5833e 0x7bc31546e78476)) (q (w 0x792374c5e50b66 0xd342e146eb822e 0x1912376c5b70b66 0x1bbe2db85e903de) (w 0x131a378c4710921 0x129625c81a7094a 0x98225cc62301fd 0x196407f44c7899a))))) (q (q (q (q (w 0x3c425584bc899b 0x12f611e855e8957 0x1bce1d083930ad9 0xf2437ac3cf0899) (w 0x1be60a281788def 0x102a123c2470b21 0xee420446fb828a 0x1bfe1c983ac8dfb)) (q (w 0x1c0608683f107c5 0x1adc2ec84830c69 0x1574122858e8d6f 0x92c12185608e07) (w 0x45c1f142438e06 0x1c1608b817e8e07 0x1c1e2b8841f0acd 0x1c262b3841b0ae5))) (q (q (w 0x11dc2ba81af0ac1 0x156a385c57908e2 0x127a386c229044e 0x8cc2d4470f88e2) (w 0x108c2f147118a7e 0x157238ac5910e27 0x164238bc563047e 0x1c5e38b82410496)) (q (w 0x1c66304841f0c49 0x1bcc30f83970ad1 0x18fc1cb85708de7 0x15d41d985728e37) (w 0x190c1d986408e3b 0x18f238fc71d072e 0x112a390c56f072e 0x169a391c3c9079e)))) (q (q (q (w 0x1902392c597069a 0x1ca62cd8727883a 0x153c32383810c5d 0x1cae1f7829e8703) (w 0xb8a396c45708d9 0x8cc129472f850e 0xa8418083748e63 0x1cd61a8846c8e67)) (q (w 0x80239bc1a50419 0x67239cc0f301f2 0x414319419d825a 0xd5c236473b8b6a) (w 0x1cfe099829e8e7b 0x86a3a0c2e705c5 0x15da3a1c1bb0386 0x19c0ea474588ae))) (q (q (w 0x19940f785f08e8f 0x1d163a285788e93 0x128625184a10001 0xb8a251c1f30e79) (w 0x115c221473d8026 0x52e0a9814a8887 0x9523a5c31f071d 0x67c0e9474d8302)) (q (w 0x1d4611082528e9f 0x14e23a9c10103a9 0xff23aac1ed03de 0x7bc2c847578766) (w 0x7cc23647598b1a 0x1d761c384908eb7 0x1d7e04d803f028d 0xef23b0c2f504dd)))))) (q (q (q (q (q (w 0xaac17243bd8792 0x1d960f782568ec7 0x1d9e1ca83970acd 0x1d9c30683a30ad9) (w 0x1da635d82ab0ecf 0x5ea3b5c01502f9 0x6940e8476d828a 0x147c1cb85308edf)) (q (w 0x1dce0f785628ee3 0x1dd62db83970abd 0x7cc3bbc06703a5 0x166c1cb855c8ef3) (w 0x19041cb85728ef7 0x5540ad817a8efb 0x1e06093817a8eff 0x13623c1c2f505c5))) (q (q (w 0x115c30d44d989ea 0x1e1e15583748f0b 0x86a3c4c3e708dd 0xd44237478b8ea2) (w 0x1e3e0f985f48f1b 0xdd23c8c2770689 0xa0c17247938622 0x1e5e11685448f2b)) (q (w 0x1e660088015068d 0xb723cdc32504dd 0x541a2479d84ee 0x1e8614a83408f3f) (w 0xd1a369c6d30689 0xdb41a047a3850a 0x1e9e1f285ee8f4b 0x17ba3d4c457087d)))) (q (q (q (w 0x3cc10147ab8eae 0x1ebe39685f68f5b 0xb823d8c2bb06e1 0x67c10f47b3801e) (w 0x1ede0e484628f6b 0x87a3dcc1af03c9 0x1b7c07847bb835e 0x16541cf85968dbf)) (q (w 0x165c1cc85988f7b 0xeee1e483ba8f7f 0x8607b802104dd 0x1f062ca83950b35) (w 0x19d23e1c3110681 0xcac22547c58d0e 0x1f2618783710f8f 0xb723e5c49704a5))) (q (q (w 0xd3c1d547cd8556 0x1e841a347cf892a 0x169c3ac81d28f43 0x129407847d18b1a) (w 0x1f4e0dc843b094b 0xdd23eac4950169 0x1a405a47b18f62 0x6bc22947d78742)) (q (w 0x1f6e1c8849e8fb3 0xa6e14d829307c5 0x1f7604c82450169 0x8623efc09906d1) (w 0x2da3f0c1c10392 0x22c05a47e3805e 0xc2c15647e5848a 0xa0c1a347e784de))))) (q (q (q (q (w 0x11d41be83688fd3 0x1e063c0817e8fd7 0x127a3d9c7b305b9 0x6bc22647ed8846) (w 0x1fc620a80fe8fdf 0x1ac19947f388c2 0x1fde3a7844e8feb 0xb4a3fcc08d0169)) (q (w 0xbc05c47fb85ce 0x1ffe03883328ffb 0x924400c0710169 0x201623a85a89007) (w 0xfc41f04807893e 0x202e17583ae9013 0x16a4406c37d0755 0x204617683ae901f))) (q (q (w 0x1482409c3770755 0xdf424648158196 0x20661c383aa902f 0x168440dc41f093d) (w 0x207e1be85a8903b 0x208622a88170b51 0x208e08781ff03c5 0x982410c8051041)) (q (w 0x11dc24f44d789ae 0x1fa413c5a9104b 0x1ffc2ae48298032 0x3fc08988089057) (w 0xf7c00a83e0905b 0x20b407987f2905f 0x1fce1dc844b08c2 0x205a418c0d11019)))) (q (q (q (w 0x16a423a8455081e 0x1dde12487769067 0xeb241ac0dd04a5 0x33c1d5483785ce) (w 0x20ee23a849e9073 0x107c2c88689100d 0x30c3e548078736 0x20fe065855c907b)) (q (w 0x166c290837d0756 0x1e41a083591083 0xcfc00983409087 0x7cc3bb855c908b) (w 0xd6429088430b1a 0xc9c227819f0b4e 0x166c1a48391108a 0x20cc2cd4843908a))) (q (q (w 0x211e06e83aa9067 0x1fc603988230fe1 0x1fc4290883f101d 0x16643df859b0b3e) (w 0x210c419844f0356 0xb9c1d447f18b32 0x1652419c7b3101f 0x166c1be8833100e)) (q (w 0x166442187bf0fe2 0x210c39247bf8b42 0x1efe2cc87bf0b36 0x1fc63d182850d2d) (w 0x166a3dfc7bf0b51 0x1efc1ff844b1042 0xeaa3dfc40f0b32 0x14fc2c8880781b2))))))) (q (q (q (q (q (q (w 0x165c392859b0726 0xe24192859b108a 0x20863df836f06ee 0x94a419c8250b1d) (w 0x1574388883f81a2 0x1d6434481b10136 0x1afc41348438b22 0x164442181af0b1e)) (q (w 0x11842d0841f0b4e 0xc9c42287bd0b36 0x112c22987c90b2a 0x1efc41083ff0556) (w 0x2086415858c8f7f 0x1efe2cf87f30f7d 0x1fce00a801303c5 0x1efc413c41304dd))) (q (q (w 0x440f047bf8b3e 0x118a425c1df1093 0x213622584530382 0x2641b3484f8772) (w 0x214e068855c90a3 0x203e1be8391101d 0x1ecc2ca8275065d 0xc342cb8725101e)) (q (w 0x167c20985a904de 0xe442d087bf0602 0xe441b248558b36 0x11d41be836490af) (w 0xe4442a82a10b52 0x21562cd87bf0602 0x21542cc830f104d 0x13c2413c7bf0b3e)))) (q (q (q (w 0x98422f84d509b6 0x216609681e290ab 0x79242dc7250755 0x51c206485d8026) (w 0x218608883e090bf 0xf7a268c4d104c1 0xa1c1f24863850e 0x219e04c820e90cb)) (q (w 0xa1c434c69307c9 0xab442f486b8772 0x20bc1f880ff035a 0x1c94407485f8772) (w 0x217c2d4886b0b36 0xc341908599089a 0x1054209826f061e 0x209c1dc87bf0b3e))) (q (q (w 0x203e1be88568f7f 0x20542ae482788ea 0x215e1c8883a902b 0x12242fc0670169) (w 0x1354130486b8032 0x21b6154836e89ab 0x21be23a839d093d 0x6bc22786c71095)) (q (w 0xa9c17887b290e3 0x1f6a439c59f04de 0x21c435f47db883e 0x16542c887db0d12) (w 0x168423a859b10e6 0xeaa3edc5a90b3e 0x3641bb88450692 0xdbc2cd838b0a7e))))) (q (q (q (q (w 0x1f6c2cc82a90b22 0x1fc43e0859f04de 0x16642cf826f0552 0x1ef442d48718fb6) (w 0x164406c88710f66 0xe2c160853f0b36 0x1664154836f06ee 0x1ef62cf826f0fb6)) (q (w 0x102c1ba82171065 0x1f7e24187de8fb7 0x1a22055c0290155 0x82a35fc6bf035e) (w 0x1572419c40b026e 0x166c39285911062 0xab420348318b52 0xd24343884090b7))) (q (q (w 0x1ef4134859f108a 0xc9c42248319062 0x20c641885a89083 0x11dc2c781af1041) (w 0x208620f8275093e 0x124c10b88330b1d 0x102c3ed83750e22 0x165434c82ab0712)) (q (w 0x16a42c886bf1042 0x113c0cf859b0e4a 0x16642d087bd0f7e 0x10da388c5971062) (w 0x56c06883f50d5a 0x26c11c855d01e6 0x11dc202858f0432 0x167c410849f08a6)))) (q (q (q (w 0x168420f85a90f7e 0x20c42cc85910e2e 0x1a642ca859b0e4a 0x1184195836f06e2) (w 0x20c42cc87bd0e22 0xaac3f840f38b2e 0x6b40d788428e23 0xdc424f84770b1e)) (q (w 0x1654422841f064a 0x164435f85a90b42 0x1f6e19288448d7f 0x169c22786bf0d32) (w 0x20c42cc80f30b36 0x1ef407988410f7a 0x165c1c9859a81e7 0xe4438885988d7f))) (q (q (w 0x3cc3e086bf0b36 0x20bc39286b281e7 0xc9c22a88450b4e 0xcfa35fc59b0896) (w 0xee435f47118506 0xee42cf884d01e6 0x7ec12940f381e6 0x1b161e586c48d7f)) (q (w 0x118a363c3cf0d8d 0xf2c1fa4463879e 0x1ede19587b687eb 0xfb209ec0e90279) (w 0xf1c22f43ed8786 0x69e07581a688bf 0xc22208c3c50821 0x974183430984ba)))))) (q (q (q (q (q (w 0x39e0738106860f 0xeda083c0ed0769 0xe5c36743b581da 0x1b3e1ce87dc876f) (w 0x1faa3dec0731045 0xf1c3e947c18722 0x1b4612086d0878f 0x74a3bcc2490ef1)) (q (w 0xe4c19947d38492 0x20861ca83ae8fd7 0x20323f1c3a30fc5 0xe5c05a48238722) (w 0x20ce1c883669063 0x23fac34f0fe9 0x12a400044a7894e 0x12a625980f08003))) (q (q (w 0x3c2259c4b501e1 0x12ec07844b5896e 0x12de267826081e3 0x1092130c4d304c1) (w 0x13bc21244bb89da 0x133e27a84dc884b 0x12ca25fc4f5097d 0x13dc25b44b389ee)) (q (w 0x12d627984b4896f 0x982268c4f309a1 0x136c258426189d6 0x129e26d84a68963) (w 0x2269c4db09a9 0x97c08340018996 0xed612f83b4820f 0xed2083c3c1020d)))) (q (q (q (w 0xf241df43b58782 0xf0609586c4877f 0x200a265c3cf0f6d 0x3ac1e344d58742) (w 0x136e1ce87de878f 0x1ffa26ec0cf0fc5 0xf3441644eb8742 0x13be13882dc89db)) (q (w 0xc4a279c11b0361 0x106424f44f58512 0x1b1600681e489ef 0x1b7a3dbc47f093d) (w 0x5221f4c3e907d6 0x1b7e10f821b02aa 0xdaa3efc2290db5 0x129c26447ff8546))) (q (q (w 0x21060388330905b 0x1f1a421c2a50f65 0xc8422947c7863e 0x1c43e94871889a) (w 0x1ede20d87b690e7 0x157243ac41b093d 0xac416e4877816e 0x21ee11884aa90f3)) (q (w 0x168a43ec28705c9 0x46c0f1487f90ea 0x220e180844e9103 0x1f5a442c0bf0fad) (w 0x1c405c48878192 0x222e239849e9113 0x10fa446c289068d 0x1a4198488f8762))))) (q (q (q (q (w 0x11ec24f489186a2 0x104426984e89127 0xfb244ac15109d3 0x2266259889789c6) (w 0xcba44dc2ab06e5 0xbc059489d8602 0x227e23c849e8167 0x2e2450c36d0f65)) (q (w 0x2241b848a380d2 0x229e04484d4914b 0xd1a454c0650169 0xb241d448ab801e) (w 0xfb2456c49f06ca 0xc5c19f4125824a 0x1bc40a88410915f 0xfbc1ef4151891a))) (q (q (w 0xec4220441184fa 0x134427381509163 0x164c2ce82e902a3 0x214c22b83ad0836) (w 0xd541a985910b52 0xeaa268c8930b4e 0x1344273c59110a6 0xee420844d1903e)) (q (w 0x22d60fe81e09167 0x168433ac2890ce9 0xd5c290849f083e 0x169c39288b78692) (w 0x214e42985909173 0x1efc132884f1039 0xc0426885a50b3e 0x22ee43f88b9115a)))) (q (q (q (w 0x216c40d83b90b41 0xd8416380f304c6 0x21fc45683010b4a 0x134645c84d11176) (w 0x1342456c3b9080d 0x15418444d1903e 0x1a0202ac32f0666 0xaba184c7bf07de)) (q (w 0x2274426481f857a 0x1efc184826504e2 0xee439285970b3e 0x3ca45cc41b0b46) (w 0x22ee2cf826f061e 0x22ec1f782810d01 0x168c45c88ad0552 0x49423648b98836))) (q (q (w 0x12dc271812588d2 0xccc032888089c7 0x22f413984e2917b 0x167423681e70eb2) (w 0x1c942cb85a10b26 0x169c2d28457070a 0x127c2cc88b90b52 0x1d66268881b0b42)) (q (w 0x1d663ac83830b51 0x110421f805b060d 0xc1e22b84e280b7 0x138e18888b301e5) (w 0x206e20982a9080d 0x22ce144879907c5 0x54c27f82fb086d 0x26c2ae814709ba)))))))) (q (q (q (q (q (q (q (w 0xaa420583730112 0x22cc185826f0826 0xc1c146846907ce 0xe1c1c284570a7e) (w 0xddc2c9859d0b3e 0x106c2d184e30b4a 0xe0c2cc841f0b42 0x1d6426885a70b52)) (q (w 0xc1e15f8048851b 0x127a271c0751029 0x1e4446428d851a 0xa3445b875889ff) (w 0xc44422428d8b4e 0x22b415488ba8eb3 0xc26340830907de 0x139a40ac2290921))) (q (q (w 0xd2442248b3851a 0x9bc4478410916f 0xc0418581510566 0x16742cf83f7116e) (w 0x16641a983550b26 0x20742d2887f08ae 0x1c941a4828d0eb2 0x169c45984d10b32)) (q (w 0x11c42d441518b52 0x4d2146c1510b4a 0xa043df42b3803a 0xa0445d44d1915a) (w 0xa3418484d10552 0x134614083e48613 0x94a2cec78907c5 0x11cc2d447bf83ce)))) (q (q (q (w 0x544184881d8b46 0x21fe23b85a88613 0x994231488f8b1e 0xeec20287e101e6) (w 0x1f660d787d9089e 0x3143ec88030b19 0x22404d853f0aba 0xc24447837106de)) (q (w 0x1f660a88597051a 0x86a401c6c71095 0x113c1c784cb0136 0x3cc0d7826304ca) (w 0x11cc23b85a30b1e 0x9d4415488f8b52 0xc242d0888f0b1a 0x1f6414685970e4a))) (q (q (w 0x72423147d982a2 0x9d444e87d88393 0x1c942cb83090b42 0x1f6640285988613) (w 0x216a184c1510612 0x20161dc88ad0576 0x6ca415c2890689 0x6ce10f821d037a)) (q (w 0x19427188310ab9 0x168c0798295068e 0xd1a271c0890902 0x1d6407982951152) (w 0x26c29f80c50112 0x207418883710aba 0x1d641b884e30b1e 0xc240a8828d0622))))) (q (q (q (q (w 0x1943da87d089c7 0x1e4c202827f068e 0x994426838f0136 0x11cc2d180f304c6) (w 0xc442cf85a9111e 0x138c43f858f051a 0x1132079c30902a2 0x3cc3ec428d835a)) (q (w 0x119c24840f382a2 0x3ce079859a82a3 0xdca184c0790689 0x6bc0ef438f855e) (w 0xe2c1c4826e88cf 0x12d4260813c89c7 0x12d613f8344827b 0x7940f181bb0369))) (q (q (w 0x13062098406836b 0x13522c7c3490d19 0x1f4618087b5914a 0x19c619282c10ce1) (w 0x2123ecc31506dd 0xee4417401d803a 0xb1415e836e903b 0x223e032883090ff)) (q (w 0x77a440c0731101 0xb04137489d8236 0x22a60d7821a914b 0x112a459c025008d) (w 0x6bc42548b78626 0xed426784a89173 0xd9415084ee9177 0xa0c1ef44ef865e)))) (q (q (q (w 0x22fe182832e917b 0x21da460c31d0d31 0x5640a348778056 0x63425984c29187) (w 0x12ce1428684831b 0xc8619583210d31 0xdca261c8370965 0xc14277468589c6)) (q (w 0x20de19288c089df 0xd5c1a280750a41 0xa9c26045218692 0xeac1a484c28983) (w 0x166c079859510a6 0x230615587b28987 0xdca277c47b09dd 0x228615586991142))) (q (q (w 0x166c261872509cd 0x139e22b86f08987 0x22f4218828310d1 0x21a618083468de3) (w 0xb8a462c4f70b41 0x232614388c78076 0x1e6a465c2850689 0xa9c16e48cd8576)) (q (w 0x1d861788760919f 0x13da3cec2f50f39 0xd7227bc5a308e6 0x1b3a468c26304d2) (w 0x67c22248d380e2 0x1486141852091ab 0x228417383af0b35 0x3cc2ca84c306ee)))))) (q (q (q (q (q (w 0x9bc185872511af 0x228434c82f105ea 0xdf42cc83770b3e 0x3cc2ca859b0986) (w 0x236622b84689143 0x231445e83e70b4e 0x165c2d185a908e2 0x169a46dc0f30b2a)) (q (w 0x165c46d88c50a42 0x11c407985950b36 0x218a290c5a30b52 0x3cc2ca846907ce) (w 0x22841df85a708ae 0x11c446285a50b52 0x16942d488a10b46 0xefc290832d0e4a))) (q (q (w 0x16a42d2859b1142 0x157444787a28a43 0xddc18883710112 0x166429080f30b2a) (w 0x166c26185a906fa 0x169e08d88648b47 0x218e08d828707c5 0xbd41f7869307c5)) (q (w 0xa94187826f050e 0x167e2cf837306e2 0xa1c044887705c5 0xdf42cc85210b3e) (w 0x130c1bb859b0b52 0x166c35680f30b2a 0x168446b84f681e7 0x16a41be859901e6)))) (q (q (q (w 0x168c39284c30b36 0x3ce2cd88530b36 0xeea261c3050661 0x13de0a2817d0232) (w 0x16c2290c81306e5 0x17122cac5bf0836 0x3442af459f901a 0x168e0fd85c28b43)) (q (w 0xe541a08349075d 0x1ab60a2821e8b53 0x5f2392c3571045 0xc74350480d8022) (w 0x204e3d18285068a 0x16aa429c217089d 0x8bc129487788ee 0x614254488f83ea))) (q (q (w 0x12cc37648a18306 0xeb41d582e70692 0xf94202817e918b 0x25c25348d78232) (w 0xdfc40348db8126 0x60c0c280f0900f 0x237e061825491bb 0x874470c1bd043d)) (q (w 0x239621782e291c7 0x108c2de86c30b19 0x239e14a829d083e 0x23a620e803f0b19) (w 0x1a8416e82ab0b7e 0x9942dd837d0b6a 0x239c2d88299052a 0x341f148eb8b8a))))) (q (q (q (q (w 0x16c414c82e30b7a 0x23b614a829d11ce 0xf42af88390a01 0x12641a485bb0d42) (w 0x239c2d8829504ca 0x23b4210858d11d6 0x23a417148398b6e 0x239e2df841b0b62)) (q (w 0x23a6193831d0895 0x16dc1be85a11189 0x1f342da85c50b5a 0x167a462c8e70932) (w 0x16dc2d685a10932 0x235c01580b68b3f 0x16d41b783710112 0x126424d83490b3e))) (q (q (w 0xc74192855f11ce 0x108c2c6841f0b7a 0x16c42d685b70b42 0x167c2da48c5918a) (w 0xd24067881091af 0x233c2d8855f0932 0x20e447385bb04de 0xe40be4811918a)) (q (w 0x16d440d83db11d7 0x14040cb859f086e 0x107c2de83491022 0x16c420984230b1a) (w 0x20e4462826f119e 0x20462db88e70b76 0x157c24d809909b9 0x1a342d648c58b6a)))) (q (q (q (w 0xb9c1a4855f0b6e 0x65c0bd468d9022 0x239e0a2821c9023 0x23a2476c1870fbd) (w 0x6440bd48ef8772 0x23ce00a817e91e3 0x16b41be85a10755 0x23d624c83490b8a)) (q (w 0xd7247bc2870b79 0x23d42da8837050a 0x23d62db868d1072 0x52e0be814b02fd) (w 0x23d42df841911ed 0x65c0be48f58d1a 0x140417686a291ef 0x20ba351c1970b5a))) (q (q (w 0x167c2da836f07fe 0x12641a486a3086e 0x107c2de841b0b7e 0x23d42d884230b1a) (w 0x20e4137831d064a 0xb9c2c7459f8b76 0x163e2af859f0b5a 0xf742cfc00f02f9)) (q (w 0x12641a4858f0d46 0x163420f85bd0d1a 0x163e47a85b10846 0x10dc1ec881b11ad) (w 0x16fc209841f0b7a 0x163424c86a30836 0xdbc46246a38846 0xbec37d85010b56))))))) (q (q (q (q (q (q (w 0xcdc35186710572 0x16ec2c7841311a2 0x106c2df868d0692 0x23d42d884230b1a) (w 0xae4158458d8b6e 0x1a3617688208b1f 0x103420482bd0559 0x20e62dd80fe8d47)) (q (w 0x9ba462c241093d 0xee4477882f053a 0x23d6086817891af 0x23e60bd800d02f1) (w 0x29c054815f0051 0x69c23b845e8053 0x29e0dc84c909e2 0x11c42e881af0c85))) (q (q (w 0xa1437940a988ee 0x1d14251445f8ece 0xa9434387710aee 0x1c8437986bb0ece) (w 0x115425144c9872e 0xeec26485750896 0x15dc1b6876907a2 0x1d9c15286870ee2)) (q (w 0xe5c39086f30d76 0xa0c3cc859c8993 0x1dc40f984c90ae2 0xa941b686870aee) (w 0x1aec3b386f30e42 0x1b2a264c349072e 0x1e8c18587b30d92 0x1c8437987670d76)))) (q (q (q (w 0x35e06b853c89e3 0xb7e142803b05bd 0xdc2463c285118d 0x1bca47dc26f064a) (w 0x13243ba88fd80f2 0x1326379833f068e 0x1d9c379869d068d 0x1d9c3f886f28d3b)) (q (w 0x23fc264837091ff 0x15b435d869d0ce2 0xa1439086f3067e 0x10fa34ec7670de6) (w 0xbd416e443f8e8a 0xc0424a843e9203 0x1a74188871f0aea 0x13c221fc6f30d76))) (q (q (w 0x1e7413744f18016 0x101c22f87cd0586 0x1c84188830b077a 0x1da435d87670de6) (w 0x1f34338833e8587 0xb0c3f8445f8d32 0x1d9c379843f0ed2 0x4dc1fe42c387a2)) (q (w 0x1a7600586a0887f 0xa0c278c4f105c9 0x240e3b382c30ae2 0x11a2482c0110689) (w 0x24141a485770e8a 0xefc1ef83e507ce 0xb0c2b882830aea 0x241e3b387690de6))))) (q (q (q (q (w 0x7cc14e875307c5 0x1dc4192877504de 0xdc403288fd0aee 0x19bc3f484c90d0e) (w 0x127415289070622 0xa0c2b686bb0e42 0x1bcc3b382c30ae2 0xf92161c6f31206)) (q (w 0x1fdc1df44c98ea6 0x1dc432281f30992 0x117c24e8359064e 0x1c4447e877500ca) (w 0x1aec16183970506 0x1d9c37987e90e42 0x1c8414187110d3a 0xc9e3b386f30fd2))) (q (q (w 0x2c171843502f9 0x12740ea81050ef6 0x7cc03283270e36 0xd1c47e87750c8a) (w 0x23fc15286870ee2 0xe5c39086bb0ece 0x404379833f0586 0x7cc032849d03aa)) (q (w 0xd1c47e87750c8a 0x23fc15286870ee2 0x1aec1618397067e 0xa1439086f30ece) (w 0x1a82193c6f30ece 0xc2c3b38721007e 0xc9c37983370d76 0x78c0ad819c88bf)))) (q (q (q (w 0x4ec21b85d1043a 0xfec1fe840f026e 0x1d1a0cec4950932 0x6743ba810503e6) (w 0x1914006871b0e3e 0x231c3b88411053a 0x1df41df868704de 0x1da4152836d0d3e)) (q (w 0xce4188849d0542 0xc2c350845f0ef6 0xe5c3b387210d76 0xc9c37983370586) (w 0xb743ce86ca833b 0x1d9c3908337033a 0x1aec37983270616 0xa142788766833b))) (q (q (w 0x11121fdc6f30ece 0x1c7c3218301092a 0x9dc482829b0e36 0x1c8418582a504de) (w 0xb0c1cb819d0ece 0x1bcc35d83270622 0x87a22fc3fb0ed2 0x67c0d285d1087e)) (q (w 0xa6c38d871f08be 0xc4432184950932 0x1da43be836d0542 0xd1447e8775120a) (w 0xc2c152826f04ee 0xb0c1cb8721064e 0x1aec1fd819d0de6 0x1d9c0ce84b30ece)))))) (q (q (q (q (q (w 0xfc172419d8de6 0xb0e15c82fe8537 0x2292193c1bd0471 0xfee1ba8373063e) (w 0x7040d8443f8526 0xb8a22fc4530896 0x1b4c17144958b1e 0x127618884528933)) (q (w 0xc4422581c108a5 0x13c40d8845289e3 0x1ec447d458f8622 0x1a7e08b81e28d3b) (w 0x884114821b0b99 0x1e8c18e83448d77 0xbe428746cb850a 0x230c20346d3830e))) (q (q (w 0xa0c1f246f3881a 0x1c7e13883d68e37 0x10fe172843f05c1 0xf5a390c27d04dd) (w 0x22f432543d78762 0x1fa23a3c3c90796 0x126614187950932 0xcde18e83370d41)) (q (w 0x1d4e14e82970689 0x1d9e006800f07c9 0xd1c1a0827d0d39 0x1ace1a486b28d3b) (w 0xc523b4c01307c9 0x41431f4771863e 0x1dee13d87828eeb 0x7923bec4570c75)))) (q (q (q (w 0xecc2204783842e 0x102415e840c8f2b 0xc401b84fc857b 0x159c01685088063) (w 0x208c30540318062 0x91c2d647f78c36 0xdc05c42478d12 0x229641185e68d13)) (q (w 0x14123bac7750b6d 0x230e2f48563019e 0x158a47dc4150811 0x3fa47ec5e3006e) (w 0x175407f48ff8ca2 0x241e09f88f89207 0x12f2484c56f01fe 0x1c5a25ec6b50482))) (q (q (w 0x15840ff81fd1212 0x1c5c0c884bd0dce 0x24262b780fe8d6b 0x12f40ff81fd0d6a) (w 0x242e09f80fe8d6b 0x17b407f490d8bda 0x24340c888f8921f 0x243c38b86e70b8e)) (q (w 0x90425e81fd03fe 0x1cc0f246b58d6a 0x21c4363490d822a 0x56c47c46c7889a) (w 0x6ec0eb82009223 0xbb41d649138252 0x245e1438016922b 0x179248cc3b907c9))))) (q (q (q (q (w 0xf8248dc5ef04ea 0x70c10c491d8772 0x4b40948178923f 0x248e18f83129243) (w 0x249609f877f0439 0x5da48fc1bb123d 0x156a493c12d0252 0x5fa1bfc37d06fe)) (q (w 0xd5c28e4929822a 0xd5c297492b8ab2 0x1d4c1fa492d8c72 0xdd43d882ae925f) (w 0x24ce08a81e49263 0x18ea49ac37d1065 0xdfe1bf854d070e 0x16c23c2c7850c2d))) (q (q (w 0x514351493784ea 0x150411e85448d47 0x24ee0a2840c9273 0x179a441c4551105) (w 0x17ca49ec5b5047a 0xdfc1c0493f889e 0xe063a2846c86ff 0x1d9c4a0c11902f9)) (q (w 0x251608588ea9287 0x2422406c00b1019 0x23ea4a3c1950322 0x66c48449498282) (w 0xe6c449494b8332 0x211e0ce8846929b 0xdc24a7c2fd04dd 0xdf42b549518136)))) (q (q (q (w 0x255617888ce92a7 0x78a4abc4230ace 0x13d442649598266 0x15bc27ac2ad04d2) (w 0x1fb24adc3b9050e 0x24240a0855d0486 0x11840d8870b12b2 0xaa4137830f0896)) (q (w 0x4c41786e312b6 0x15bc1448281002a 0x90e14385670772 0x15bc15487c904dd) (w 0x85c14084f50772 0xa1c1dc856f0486 0x9bc15483128487 0x114c43882890502))) (q (q (w 0x90e1dc856f0486 0x112c23088fb09d9 0xa041378409061e 0xee42b78243057a) (w 0xee412182bd055a 0x1b1c0f04243850e 0xee4189884c855b 0x6b40be814689eb)) (q (w 0x22b40ac84ed0852 0xee44388767081a 0xa2441783dd09ea 0xf7612183b90ade) (w 0xc3c225846109d9 0x10a440d826e8853 0x103445681590ade 0x90e1ee83b90486))))))))) (q (q (q (q (q (q (q (q (w 0x5bc01881810095 0xa04121403182ea 0x104c1f7826e8487 0x6b408c814687bb) (w 0x11841ee4147889a 0x15bc0ac8909028e 0x1a041dc83e50256 0x255c01843dd8486)) (q (w 0x9bc26082b9057e 0x1d9c003856f07de 0x404340855d048e 0x7841ee88ad026e) (w 0x7040e384610022 0x90c1f280f9028e 0xee41f281190772 0x21c423140318486))) (q (q (w 0x50c2798147889a 0xf9409580311212 0xc612186810772 0x102412184270d01) (w 0xb82018c3b90062 0x11dc2bc41c18556 0xd4429842438ac2 0xd3c32243dd869a)) (q (w 0x14b21eec3dd0a72 0xf74315861f06ae 0x14dc1a7864287bb 0x10a60188574884f) (w 0x1792276c0bf10bd 0xdfa279c5b3047a 0x15b227ac37706e2 0x157635e84fd01be)))) (q (q (q (w 0x83235ec1450fc1 0x21a116c22d0116 0xdc2d846e380be 0xca402f835e8e17) (w 0x1f8620e849e8653 0x29a42fc55d1185 0xe8442040a78876 0x130e1cc84c28877)) (q (w 0x24ca420c14111e1 0xe7435c48c380f2 0x1ae61d08888873b 0x1f52444c3971189) (w 0x1c8c42647d5892e 0x1fd61c987f48e47 0x22aa426c0d91031 0xe8444848ab8016))) (q (q (w 0x23161cc836a9123 0xeb21b2c39906c9 0x8fc0b848f18722 0x8ee11d882492af) (w 0x228a1f4c3c307d1 0x106c4a643a18742 0x25361cf832e9147 0xeaa059c39f0165)) (q (w 0x9141ce49598722 0xe761cc88be848b 0x201a45fc2490d71 0xe6c3db48078722) (w 0x1ede06e86be8737 0x156a1ccc39909dd 0x6d2277c647018a 0xaac21f495b822a))))) (q (q (q (q (w 0x186c176851a92bb 0x13ec176854892bf 0x258e08a817c92c3 0x19824a6c2751299) (w 0x23124b2c61b04ea 0x78a462c2e10542 0xddc27349678016 0x25ae01f873c92d3)) (q (w 0x18b24b6c65501fd 0x5f24b7c62908ae 0x5040bc49718016 0x5f41e082e292e7) (w 0x25d603b81e08783 0x19624bbc1af0d8d 0x25e632a865108ae 0xf2407f497b81fe))) (q (q (w 0x25fe0d480fe92fb 0x170a4c0c03f02f9 0xfc43e498388ae 0x26160a288f890fb) (w 0xdca4c3c3110895 0x1e7c0f149898136 0x8dc4bf498b80ee 0x5fa4c6c21f043a)) (q (w 0x6bc10c498f8072 0x212642484669323 0x44087897f03c1 0x265600783e29327) (w 0x1c5a4cbc03f02fd 0x20343dc4947928e 0x1b9c2b08717097a 0x3c43484449333)))) (q (q (q (w 0x454461817d033e 0x12f438b8497101a 0x15dc0f3838090d3 0xeec0e3844c9337) (w 0x266408481171212 0x4fc0a284bd035e 0x266637385610e2e 0x266c1a4871f0689)) (q (w 0x45c0ed85710e3a 0x15840a2849b0202 0x12f421c87170dce 0x15c438e88688e3f) (w 0x1c7c1df817d0ece 0x1c5c3738561028a 0xd444cd471d8872 0x15a435a851f0aee))) (q (q (w 0xa543cd471d8e3a 0x15a238fc341068e 0x4fc48847358e6a 0x1b9c2b081c31212) (w 0x3e4101479b8e2e 0x230c39a48698d6a 0xeec4bb85750e8a 0x15dc35a851f03ce)) (q (w 0x1c5c3738561028a 0x1c0c1a887888e6b 0x79446180130ad2 0x158410c8735022e) (w 0x1ad428f81e70dce 0x21a44bf85770e2e 0x1b9c2b0856f0f36 0x266438e85748e6b)))))) (q (q (q (q (q (w 0x1c5c096812902f2 0x259a38ec4bd0e6a 0x6a44a34735801a 0x45439a81df02fa) (w 0x158438b84bd0e3a 0x45c0ef471d8dce 0xd9c44184908f37 0x220e13a856690d3)) (q (w 0x24462ba80310ae5 0x25f24a3c47108e6 0x842490c91f1242 0x259e37383730112) (w 0x3fa4ccc64d01fd 0x4142d8499b8c22 0x1b9c107499d8c26 0x108420e865a841f))) (q (q (w 0x2686045854c933f 0x268239bc47d0e6d 0xa8c26d49a18132 0x1c4033852c8547) (w 0x26960d281d29347 0x14f23b7c6e70edd 0x1732047c08f0132 0x269e292856100d2)) (q (w 0x268c29180690b65 0x31c065850e9347 0x26ae37381709353 0x3fa4d6c63d01fd) (w 0xb44d549af8c96 0xdc209dc41d0276 0x26ae18887b10e3e 0xa5e14b829d0cdd)))) (q (q (q (w 0xa4e14982990cdd 0x1e4c14b88cd0eb1 0xb6214bc31106e2 0x1b9c412429d8746) (w 0x9d401b82d8904b 0x1c40ea48cd8842 0x836373820c9363 0x26b24d9c4770c8d)) (q (w 0x5ec0bf8925024e 0x6f610f821d037a 0x17a24dac0c90d21 0x183401b83a10192) (w 0x14c435287630b36 0x44009861f0ada 0x125c03c80730016 0x11d431784730c82))) (q (q (w 0x26de4d985d10c8e 0x187a4dcc1431321 0x15b418880c30fae 0x26c298844f0a9e) (w 0x1d0c0fe81c70112 0xdc13a829c9377 0xaa43e2856d0c3e 0x10540a1840b0542)) (q (w 0x18f44dd8203135a 0x166c0878493092e 0x343b1860d022a 0x17a44db81e5002a) (w 0x2a423a862f1172 0x11c432184730c82 0x2a64d985d10c8e 0x26de01b895d0c19))))) (q (q (q (q (w 0x15b42ae81810dad 0x3401c822102f2 0x237a0dec1bd043a 0x153c2b681810466) (w 0x6f60de809b11f2 0xc4445587990d49 0x6f60a281bc91bf 0x15b411980c304a5)) (q (w 0x26d24ddc09b0a9e 0x1834298856d006e 0x26ac155806500ea 0x67437789bb0f26) (w 0x17a40de859b0c7a 0x30c40049b58c8e 0x22404d854f0ada 0x20062f485b7033a))) (q (q (w 0x26de31e802b136d 0x1ae205cc19d0171 0x26d430f8801136e 0x16dc2f481bd0b36) (w 0x174423886430152 0x11cc32084971366 0x1ae632384750c5e 0x166c082824f1361)) (q (w 0x187c2db85e9037a 0x11cc32080a9136a 0x11d431784710c86 0x125c4d985d10c8e) (w 0x15b44db81730d72 0x187c40081050926 0x17a40de859b136a 0x190c23986410b6e)))) (q (q (q (w 0x11d431780a908e2 0x125c4d985d10c8e 0x6f617c84368153 0x1022127c0c904a5) (w 0x264c0f1459b885a 0x200601b860c8d73 0x1c724d9c02d0d21 0x92c38e49b58482)) (q (w 0x108c20e8614936f 0x26f60d7844e9377 0xb5e13a841f05ad 0xda207cc0f90f59) (w 0x42c0be47ad8906 0x26401680b6937f 0x270e01582449383 0x189a425c6c71095))) (q (q (w 0xec420783f9080e 0x117423543f98542 0x10e41da84e10956 0x27144b7846a938b) (w 0x18b431585830c42 0x138444784aa938b 0x271e2468471076a 0x6f421b87fb0c11)) (q (w 0x3444e3840f07f2 0x6742c186210ad2 0xfe62f2862d0c3e 0xe141d2888f07d1) (w 0x17ec23283f906a6 0x18b430f862b0b06 0xe961ea83e70bca 0x1384255845d08d9))))))) (q (q (q (q (q (q (w 0x27141d2870f076a 0x18ac2c186210dd2 0x8fc210862d033a 0x6bc42543a58bca) (w 0x11dc31485cd07ab 0x15a21fcc62d08e2 0x1fee30f846581a2 0x142c1d283f9093d)) (q (w 0x8fc0c28183030e 0x17940ce83b10842 0x100c0de43a58302 0xf40bd82e10782) (w 0x67424f41bd85f2 0x173435e828c8783 0xf0423884770c52 0x3fc28581bd0e32))) (q (q (w 0xf44311811d0316 0x25240c085e50c5a 0x115c22e88ba823b 0x11764c285cc851b) (w 0x1af62f2862d0452 0x12441c284e9091d 0x6f42858189051a 0x18842fd84930e32)) (q (w 0x1af42f2862d0b06 0xd541a986270302 0x1172425c62b0c3e 0x127a22ec62d08ee) (w 0x6741e8811d1096 0x6041d2859708ba 0x17944da83b10c4e 0xfac0fc846e823b)))) (q (q (q (w 0x134a425c5e50c56 0xa3423448bb8706 0xf4c0de850b0312 0xf442c186210e32) (w 0x6042f2862d0c56 0x189c1d285971096 0x165c22e819d093e 0x26d43138181074a)) (q (w 0x95208ec5e5023a 0x187c0de850b01be 0x6f631386bd0bca 0x11740de8719093d) (w 0x189c08e819d07a2 0x173406f87de837b 0x166c0cb81450a16 0x187c31383b1037a))) (q (q (w 0x6f608e85e50c5a 0x11aa146c75f0381 0x7e41e08251090e 0x1794316862b07d6) (w 0x6f42cb8421023a 0xf4e117887a874b 0xed437484e104a2 0x160c310847107f2)) (q (w 0x4742f2862d0762 0x165c210849f074a 0x17944da819d037a 0x5142cd88f8823b) (w 0xb8a0dec2290b9a 0x119412b42518ed6 0x79c45c86e8874b 0x674445862c87f3))))) (q (q (q (q (w 0x179208ec11d0832 0x18a208ec11d136a 0xe0c26b445d8e1e 0x44233459b870a) (w 0x202e1aa880a8ebf 0x14b2425c3851175 0x7ac0fb85b31102 0x95411782310956)) (q (w 0x160c31083a503ce 0x1384312861f08ca 0x1a7a0fbc11d020e 0x1ba43b4c1170ed2) (w 0x187c232825303ce 0x8a431283b10b2e 0x1fec447487b823a 0x1884315887b1142))) (q (q (w 0x47408384cf0b06 0x45c374487b83ee 0x51435e817904a6 0x119444788a10b2e) (w 0x21ec2e6861f0c56 0x189c31285830c42 0x60408e8107099e 0x167c1f241f783ee)) (q (w 0x167e08c8864899f 0x165a432c80d0d3d 0xec43b4487b8fc2 0x1ba443d811d0c4a) (w 0x67430f83a503ce 0x250a3b4c1f708e6 0x21ec08e86250762 0x11cc3b48181033a)))) (q (q (q (w 0x18220fbc62d03ee 0x17923b4c5970b3e 0x10cc26741f783ee 0x8fc2cb86d5022e) (w 0x18940fb85e509e6 0x95208ec3b1023a 0x1f7c31641bd837a 0x152c04d889a83ef)) (q (w 0xddc1be83870c3a 0x13ce01e81c0899f 0x8cc35d809b0a95 0x226e0f388b88d77) (w 0x95a45dc1e71101 0x1fec0fb489b9136 0x95c44d86e883ef 0x45c23347fb8bca))) (q (q (w 0x23aa233c1e70dd2 0x45c475489b8232 0x1eb404c856891d7 0x7dc2f249c58c3a) (w 0x187c23287fa83ef 0x1fee0fb85cd0bca 0x1a924e3c6e90749 0x45c4e34995932a)) (q (w 0x26524e3c5e50c3e 0xef44e381790866 0x1fec0fb85cd028a 0x18b430f8465037a) (w 0x108422e41bd8bca 0x6f42cb819d0c4a 0x17920dec62d0ff6 0x1ba20fbc61f074a)))))) (q (q (q (q (q (w 0x67c0fb81e7113a 0x18ac4b7811d0882 0x18b43fd862908e2 0xfc0a541bd837a) (w 0x67420c845c83ef 0x1fec31681bd0c4e 0xe942cf8624874b 0xe960de87fb077e)) (q (w 0x6741d288750c11 0x18b40de862708e6 0x6f4313847310f6 0x1eca0dec62d033a) (w 0xaac34c830f0ec2 0x188c1bb837d0c3a 0x258a1d2c62d0c3e 0x1cd44b1445d807e))) (q (q (w 0x219438c46238302 0x79c31186e88e33 0x18b411481bd04a6 0x17342f2861f08ca) (w 0xa8415589c48c47 0x18241dc86f3074a 0x108421186270c4a 0x165c2e6819d083a)) (q (w 0x173423b819d093e 0x22821d2c6230c5a 0x110402d81a309b2 0x25bc273837d0706) (w 0x188c2cb83a50c52 0x18842e684770452 0x18b430f811d0b06 0x16e0de862b0bca)))) (q (q (q (w 0x6f40c089850c4d 0x119c129411d80b6 0x119408e84190c4a 0x47630f85e500b6) (w 0x18240d1c2f91191 0x1084211850b0c4a 0x17941d2c597030e 0x167c01f84f688cf)) (q (w 0x106420d86250c12 0x47435e88f90c4e 0x16c0de818108ce 0x11941fc8252823b) (w 0xfe62f2861f00b6 0x2022233c11d0781 0x40408286250772 0x16cc0a184b90d2a))) (q (q (w 0x67c0d781ad043a 0x11d430e86bb0136 0x189c35e859708ce 0x88402d81810c56) (w 0xfe4119854b037a 0x474445862d0bca 0x124208ec62d033a 0x25bc30f805b099e)) (q (w 0x47431484710c56 0x60438c86270c5a 0x94c0f386e9037a 0x16e2f2861f08ca) (w 0x165c21088810c49 0x94c0f386e900b6 0x187c23287b70a5a 0x67424f862b0bca))))) (q (q (q (q (w 0x18b408e862908e2 0x16c35e83a480b7 0x17940de86270302 0x18a4238819d093e) (w 0x189202dc62d023a 0x106420d841d0ed2 0x16c1fb83bf093e 0x67408e862908e2)) (q (w 0x16e2f289b50c5a 0x8a423b86e710cd 0x6f604a84a0823b 0x8a41d2c6e704a5) (w 0x11961bb849087f3 0x102a233c6e7093d 0xc4a267c4130552 0xfe2285c45310e2))) (q (q (w 0x1b9c116452d83de 0xe5c3ee422d88ee 0x165e373868e8b07 0x189225fc4bf0951) (w 0x1b9c39b45b38832 0x187e24084668c3b 0x188611486e70f7d 0x82a311c2a705c1)) (q (w 0x2440de420b8dce 0x1a3e03684a0837b 0x5d235dc6e70fc1 0x116422046bd806e) (w 0x41e26f80f1020e 0x21a222cc9a30ad1 0x137e23b837d0132 0x1b9c08e816704a9)))) (q (q (q (w 0x1b9426f411d8452 0x59e23b86e70132 0x253a26fc1410815 0x4cc43046e585f6) (w 0x1b8e0fe86e28dd3 0x156a38cc6e71381 0x94a39bc55708ae 0x106c30b476983de)) (q (w 0x11d431a47dd8cc6 0x22942fb47e188e6 0x20260f785408ff7 0xd3430c82ed0dfd) (w 0x11c431b46ff8756 0x20b641681a690c3 0x219e336837d0c71 0x1702434c02f117d))) (q (q (w 0x55411c487189aa 0x227a43ac21b043e 0x1cdc236487b883a 0x96412e83348e6f) (w 0x3ac02b882c9117 0x3ae0c386d680af 0x127a36bc03f1281 0x105c205482d936a)) (q (w 0x218623a8860882f 0x227623984710cc5 0x19e2452c2330a91 0x13542e2494184ea) (w 0x1c240188706929f 0x258e0a2898e8063 0x1faa4b7c19f10e5 0x105a139c2730696)))))))) (q (q (q (q (q (q (q (w 0xac45f434b8286 0x263e1a68518882f 0x1b0237fc6ff0756 0x1b024cac55912c2) (w 0x26541c3866d12be 0x11ec33546c18dfe 0x184a23dc8610c76 0x218621186ff8842)) (q (w 0xc9a4cac4730c81 0x22220b0c21d02c2 0x11cc2e243278836 0x127c3f686fe9383) (w 0xdf4176860a8dff 0x5ea3f6c3ab075e 0x271e09f89c5831e 0x148a385c70b0abd))) (q (q (w 0x149a291c7550b46 0x147a2d1c7550f1e 0x1ae19689a300d6 0x1e3e0c9810902f9) (w 0x27260cc819b01fd 0x23c2201c403103d 0xdf4286481f86fa 0x254c2bc48f18a36)) (q (w 0x1cc60f7873092a7 0x272e2af87690aed 0x15e24e6c9110ae1 0x11dc31d49cf8fbe) (w 0x120c08e849e93a3 0x124415b8894823b 0xd8c3ea448d891a 0x11d42e247d58756)))) (q (q (q (w 0x3441208256912b 0x2756244825293a7 0x9044ebc16b04ad 0x46c48b49d981a2) (w 0x245e00c80730076 0x166a4edc34d1045 0x8840b149dd87a6 0x278602f807e93bf)) (q (w 0x274a4e8c48313a1 0x7fc00e49e383de 0x7f40d58974803b 0x476120811c92eb) (w 0x940a1841502c5 0x279611f849e82c7 0x199a4f3c11b0775 0x11fe3f0863b08fe))) (q (q (w 0x1f8611b82351211 0x1862404c8090ab1 0x25b24f4c5b103de 0x95241cc83903de) (w 0xdf431a49eb847e 0x3142a249ed8cce 0x27c623e85c693df 0x199a4f9c15301fd)) (q (w 0x9d427549f588f2 0xd343f544eb869a 0x120433249f784ea 0x33c27d49f98bba) (w 0x11dc2ec49fb818a 0x120423985de93fb 0x280618e835c93ff 0x280e2d584810b7d))))) (q (q (q (q (w 0x28162ef82450af1 0x15e2503c47f093d 0x13f2504c57308e6 0x158206bc9fb01ae) (w 0x1b724fdc5cb006e 0x3143f246dd93a2 0x1584241856a8fcb 0x240c23b84cc93a3)) (q (w 0x11f423b866a9417 0x177c23885da941b 0x11d42864a0d941a 0x284623a8632941f) (w 0x153a507ca0f0a35 0x13542b640c18182 0x1c6606787189427 0x285606880cb0a4d))) (q (q (w 0x285e06880dd0a3d 0x1a424f834f0fa9 0x1f5601b83a0869f 0x286629583570c31) (w 0x13e250dc3570bb9 0x2864176851906ae 0x19b250ec3ab075a 0x149250fc53b06ae)) (q (w 0xe1c30d4a1b9436 0xdf44af4a218a92 0x287a511c3af0756 0x28965118a1d06fa) (w 0x36e06780db0a3d 0x36c27e80cb09f1 0x13e64ff89fc81b7 0x1ee24fec2ab0de5)))) (q (q (q (w 0x27d43354a278016 0xb9c464489d913a 0x27d641186609193 0x27fe4ff84f90ccd) (w 0x1fb2514c8e90e45 0x2894478863b125a 0x281431d47ed943a 0x177c04c863a925b)) (q (w 0x2876134835e940b 0x289603c811b0f71 0x28ae30b82ed0a2d 0xd7a516c2830689) (w 0x28be1a08347052a 0x25da518c2830d41 0xf82519c9b90776 0x133251ac111025e))) (q (q (w 0x11c43164a3788e2 0x257c1c389609473 0x28ee18888aa870f 0x1aa14bc3cb052d) (w 0x1b9c108406b839e 0xb5e1cf82d68423 0x13b21cbc3970fc9 0xe7c46644ed8492)) (q (w 0xe561ca880a873f 0x58a11fc23f0ced 0x107c4a041638332 0xf161e284e88cef) (w 0x1c62274c4810d75 0x33407546bb8722 0x1c6606689b281d7 0x1fe211ec23d0ec9)))))) (q (q (q (q (q (w 0xe8c34447658722 0xe4e1c986c08747 0x1d5a344c47d12cd 0x1c744e546c18832) (w 0x59e1c881668eaf 0x26c21c8c3b90895 0x1b9c4d2444b8492 0x58e11b81628fcb)) (q (w 0x1d92120c241107d 0x92c1d14765818a 0x1b0623c86c08ff3 0xc5418f8269071d) (w 0x56407f43159262 0xe3e054863e82b3 0x172a405c8830ae1 0x174241fc5d704ea))) (q (q (w 0x156a441c62f0d9e 0x1be2466c579017e 0xd342e846f98212 0x106432e45cd8b9a) (w 0x106433049418cc6 0x16cc31349678cce 0x18fc20f860c8b67 0x26c620f861a934b)) (q (w 0x26ce017841f0a25 0x35c28780c10ad9 0x191c1a6862c8183 0x176420c85d681af) (w 0x154c20c85549397 0x18cc20c8634947b 0x29060168514947f 0x153a521c4710cd9)))) (q (q (q (w 0x1943fc4a459256 0x292620d8612948f 0x26b24d8c9b10cc1 0x292e25c896d069a) (w 0x1d8a3c7c78f1205 0x17342ee49038056 0x224618088908b9b 0x29362e884810c81)) (q (w 0x293e50a8a170ac5 0x16a528c07700b5 0x294e1a4834d0682 0x8424f7c9ef0ac5) (w 0x11e42f94a55833e 0x120c2f344798be2 0x34429e4a578b8e 0x27be4f780d981b2))) (q (q (w 0x29662f180d10acd 0x296e2f780d10ae1 0x17c42f387ff0bc5 0x29760688a568fff) (w 0x297e2f784190be1 0x2052530c34d0c51 0x5e240ac37d08ae 0x172a531c1950212)) (q (w 0x178a532c5d7083e 0x292432d491b9236 0xfcc010829e8cb7 0xa7e3b082dc8043) (w 0xfce4b28477107d 0x20fe37389b50b8d 0x18523aec2330eb9 0x196e32d8419083e))))) (q (q (q (q (w 0x186a4b2c83f093d 0x27ec01b8a4988ee 0x29744e84a678486 0x297623b85f693a3) (w 0x20423e3c7c70719 0x3442f64a69807a 0xbe41714a6b8ade 0x29be36e846694db)) (q (w 0xa72538c22902cd 0xfec3e64a738542 0xa1c1de4a758556 0x1bce15587630de6) (w 0x242a53bc11503ed 0x29e60be817f025a 0x29ee36583170f45 0x20253ec23f0a19))) (q (q (w 0x20343654a7f8646 0x1ae03584589503 0x19ba22cc0650fd1 0xac4172466f8e42) (w 0x2a0e14387628e43 0x2a161e483cd080d 0x20404281c500c5 0x2a1e2d185ac80c7)) (q (w 0x1a0a544c23d0bb9 0xa8c31d4683801e 0xa8e2bc86670c36 0x2a2e06680c309f5) (w 0x214224fc65b093d 0xbc28d4851833a 0x21461808850951b 0x36c29889a90ad9)))) (q (q (q (w 0x26a60f786d081b7 0x17c252cca590c19 0x179a547c64101a2 0x15ca548c56b01a2) (w 0x8f43364a93951e 0x158a54ac7df0b8a 0x2fe2a28527017e 0x119a54bc0c90a39)) (q (w 0x6744124467833a 0x2a660ce83aa904b 0x20ea0f9c1f30991 0xe3254dc19d0dce) (w 0x245254ec26304ca 0x106c2f84915833a 0x106c3054a9f8bc6 0x29c43064aa18c6a))) (q (q (w 0x106c53886409547 0x2a8e0188a9f1546 0x6741d581510481 0x906548862e82a3) (w 0x20141dc82c50f8d 0x6741028a6e8f8f 0x178c20f85ee900b 0x182c20f863294df)) (q (w 0xc44288844954b 0x81436e83771536 0x18e411481508063 0x18bc2b585e71522) (w 0x81436e83770062 0x5461bb82a28063 0x1f1c330841f1009 0xc6018861b02a2))))))) (q (q (q (q (q (q (w 0x5460f8810303a9 0x21aa0f8c19d0759 0x30c54b42a38d06 0x1f1c5518a9a900b) (w 0x18d420d846690a3 0x81436e88510c16 0x2a441d548518f8e 0x29c4383486b8c5e)) (q (w 0x21ac54d8a6f134a 0x2144018834906ee 0x3442bc4851833a 0x191c1a483770756) (w 0x67442885f70062 0xd9e0ce83668063 0x20ba1d5c27f0f89 0x15b2428c3c90796))) (q (q (w 0x27bc2f4854f0186 0x183420d864090d7 0x1efe3df869e94e3 0x165a05ac19d0169) (w 0x89c1d24597833a 0xe9603c84b4844f 0x200a25ac8470a55 0x127a401c7ef035e)) (q (w 0x34c29e449f833a 0x2fe05f88050a3e 0x1ee2069c8a50c35 0x6b4485479f8f3e) (w 0x211e406882a900b 0x3cc452c9bb0781 0x23ae0cb88ea9217 0x171c23f83270ac1)))) (q (q (q (w 0x1582193c5d90ba2 0xc9c2e54a9181a2 0x245427e43278062 0x2a5e25e83c0922b) (w 0x86a3f6c19d0fd9 0x1fb2402c21d100a 0xd2451146758cea 0x11fc54b8a710cea)) (q (w 0x6bc4614675833a 0x226a193c3270cea 0xc9e1938675832e 0xc9e193867510bd) (w 0x182c31a841b140d 0xc9c2f389b5033a 0x2de0ce80b6864f 0x11fc19387171215))) (q (q (w 0x6744f24327833a 0x171c54885d08fdb 0x176441f839a9217 0x11fc24f483f8b96) (w 0x20fc1ea84bd064e 0x127e19383bb0062 0x143a41fc2470781 0x20b42f349e5847e)) (q (w 0xc9c32d849f033a 0xa24361432788fe 0xa2408c83e4893f 0x281e04480b6905b) (w 0xc9c3e38a6512c9 0x25960ce80310dba 0x1bea511c18111f1 0x1f6a37dc2c50576))))) (q (q (q (q (w 0x1bec1c687db863e 0x1bfa548c965064e 0xdc2bc46ff833a 0x218435e8578952f) (w 0x19842e281050c36 0x102c09b86ff08ea 0x1f6c1c682c50576 0x1f1c548824701e6)) (q (w 0x25f2123c19d064e 0x1ee41af810f12ea 0xaec1a580790f3e 0x2a743ed838d1006) (w 0x2594123835f864e 0x41435e856a848f 0x1bec2058599026e 0x107c1c682c50576))) (q (q (w 0x24f43e386330fb6 0xc42e7860b064e 0x173c1af82470b6a 0x13b2018c2470062) (w 0x8fc28c4247833a 0xc9e01b80b68577 0x13f21afc19d0d99 0x95a06ac53d01aa)) (q (w 0x3442bb438d9446 0x16842db44ed8c8a 0x35654580d48b33 0x19922d0c7850c31) (w 0x199a366c6190836 0xeb237dc61b0836 0x6741b4819d0592 0xcbe0ce832e8593)))) (q (q (q (w 0x2ea1b4c19d075d 0x6741d440bb833a 0xcce0ce83328753 0xcc219ac19d0669) (w 0x6741b54331833a 0xb560ce82d486d7 0xb62169c19d05a5 0x67434842d9833a)) (q (w 0xebe0ce870e875b 0x224a02ac19d00a9 0x6740794691833a 0x8ee0ce823a81e7) (w 0x227a387c19d1099 0x67430f4785833a 0x1e7e0ce87ac8c3f 0x13a23d6c19d1075))) (q (q (w 0x67443d44e9833a 0x200e0ce888a8f8f 0x1ff238cc19d0e31 0x67408e47fd833a) (w 0xd3e0ce834e823b 0x1ffa40cc19d1031 0x67429047ff833a 0x14860058928833b)) (q (w 0x23fa41dc4190781 0x1ac2af484d825a 0xc04197406b9346 0x222e180833090f7) (w 0x2e2449c2750669 0xa8416a489f80ca 0x24a615286e085ab 0xeb249ec37703e1)))))) (q (q (q (q (q (w 0xfe42ed4965806e 0x268e0c7889a92eb 0xefa511c7df0cd5 0x25fc09686e90df2) (w 0x45c34f81e501f2 0x1ba603c88ca81f3 0x20d237cc2e703e1 0x26c4c648358442)) (q (w 0x37e06f8256931b 0xda2426c1531099 0x7e43344a8b85ce 0x2a6e1be866a9523) (w 0x4441f881ff0565 0x2a7606885748567 0x17ca551c4230781 0x10c0564a9d953a))) (q (q (w 0x2a9e04c86368087 0xa7254eca9d0c85 0x25041e0429d806e 0x2aae25986289553) (w 0x1f32556c3b70ae9 0x1ffa14ac299052a 0xcd416384970162 0x9d41fb83610ac6)) (q (w 0x9c421a82e28163 0x22405985e30666 0x65c28280c70e86 0x1b9c2e3871702fa) (w 0x158c35a852700d2 0x1b9c2e385ed14f2 0xd442fa40b38e2e 0x2ce35a85270166)))) (q (q (q (w 0xcca063c0c70a4d 0x1254172429986a2 0xc5610b831486a3 0x1c5a058c3050161) (w 0x1e9a24ac4bd022a 0x1a942f883bf0162 0x1b9c2e3800b0026 0x1e42f285f30e2e)) (q (w 0x1b9c2e388b9092a 0x12540f140b1897a 0x2c625e80b1092b 0x148224ac4950979) (w 0x45400586a5062a 0x171c38b84bd058e 0xa642fa43158dce 0x45418a81de8533))) (q (q (w 0x179c24a88b900f2 0x1c5c37385c70162 0xa843d540b1897a 0x4c09b82e507ca) (w 0x125c08a8997007e 0x17cc05885e30936 0x12f445c83bf0be2 0x2c637385c70e2e)) (q (w 0x171c05881450a41 0x1aa425e87170dce 0x1c5a058c4bd0e2e 0xa6218ac4bd1266) (w 0x2c435a852700d2 0x2cc01f891b0ac6 0x12f405881d70e2e 0xc540d780f9065a))))) (q (q (q (q (w 0x1c5c25e80b10d6a 0x3e62f686e70b8e 0x1eba14cc4570bed 0x12562fa80b103ce) (w 0xc540d481d714f1 0x171c38b84bd0162 0x1252290c5ed0dce 0x179429086830692)) (q (w 0xc540d785f301f2 0x3e625e86e70b8e 0x230c2f280b30016 0x3e40ec81db0e2e) (w 0xf92058c0b1097a 0x58420540b3822e 0x58619380f281f3 0x15b20ecc84101fd))) (q (q (w 0x4ee28786410276 0x21ca18ac8d30b59 0x148c5434495834a 0x14860d28210897b) (w 0x2da38bc1ed0fc9 0x267c1e047a7805a 0x2c23d7c0f30f57 0x106432047cd936a)) (q (w 0x101c15c885a8fff 0x216e0c889069083 0xe32483ca110cc1 0x27a42f1438d828a) (w 0x5060a089c49267 0x3ca4e2c7cd0781 0x132508c23f071a 0x2a62543c0390032)))) (q (q (q (w 0x1cc36c4aaf86ee 0xac05b401b8036 0x9c17d804e8db3 0x2ace23983c09563) (w 0x1a920dbc1b70949 0x265a252c0b70056 0x48c44c4ab58232 0x2ade20e83c09133)) (q (w 0x10841e04ab988e6 0x206640c85c49577 0xf0255ec229041d 0x1d9c3824abf883e) (w 0x2b0e06480b89583 0x2b162ee81ef0b8d 0x2b1e2fa80c30ab1 0x17042ba8a9d117d))) (q (q (w 0x285650a85e89593 0x1a1247ac19511e9 0xd3454c4acb8552 0x2b3e11f8516959b) (w 0x19403884990c51 0x124c0b84ad18ca2 0x2b4c10386da95a7 0x92438e4207806e)) (q (w 0x1f2e10487ca95a7 0x19ca183c2b9060d 0x49c35246738556 0x1dda56ac14502f6) (w 0x1140214ad783da 0x11603080828087 0x782041c4970171 0xdd256cc1fd0352)))))))))) (q (q (q (q (q (w 0x9523a5c3730e96 0x64407f49b5936a 0x6a4531817915b7 0x2b7e23d83c095bb) (w 0x15c431f80cb0a65 0x15b40648a1495c3 0x14ea50aca4f0a62 0x26dc2bc862d0faa)) (q (w 0x18fc1a7853295c7 0x2b9631985710c4a 0x2b9e29d84710a6d 0x3ca574c89d0781) (w 0x13d454c4aeb9576 0x26de4db83c089eb 0x254c2b64aed88f6 0x29ae535863c95df))) (q (q (w 0x17bc2b880eb0a25 0x2bce4dd89b695e3 0x18ba57ac1450811 0x6bc2854af78906) (w 0x4a43a180fe95f3 0x2bf641185d095f7 0x2bfe17282b905c5 0x28ca349c0150d25)) (q (w 0x25f408d8549046e 0x1cc0fe81e50e1e 0x6bc1ea87bd1172 0xd34519c61b0bc6) (w 0x2c0630c860d0c12 0x26c3dd84050339 0x21841dd834f0c16 0x4c07983e30ace)))) (q (q (q (w 0x4b409987b9101a 0x178c06e87cd021e 0x11d449a434f9172 0x22404d83010c16) (w 0x80c0e38743137a 0x152445c83d5069e 0xd34580852b0e1e 0x186c2f1860d0c12)) (q (w 0xdf425a434f8c32 0xc441a4860b1466 0x79400a8799120a 0x178c30681af00f2) (w 0x20d21a7c34f0c36 0x12d645c85f503ce 0x1ecc17c8a110a31 0xf5425a8991080a))) (q (q (w 0x12d62fa88b903ce 0x543b187ad0c71 0x3cc0f286c50842 0x12d429c890d00e6) (w 0xf540d7865f0776 0x10c439744b58cda 0xa1c3dc83e30016 0x13b425a46098236)) (q (w 0x1f844c844b58bea 0x285c06c84050f7a 0x217c06882f90f66 0x7f40b1890e81b3) (w 0x217c52789ef0f7a 0x1ee206cc8b901b2 0xb8a3f0c0150026 0x1e400583dd1516))))) (q (q (q (q (w 0xda241ac7e100e6 0x27be02d890d869a 0x34349881305ce 0x12d406c883503ca) (w 0x18241dd81af0dee 0x45457540d987aa 0x279407944b58c7e 0xb8c35280c905f2)) (q (w 0x1cc00585310ada 0x17a405484b50f72 0xeec3f080d90c7e 0x22e41ea81e70c12) (w 0x289a06cc7cd069e 0x25f437a434f801a 0x1eec0aa8afb096b 0x18260e18129035e))) (q (q (w 0x1a4e12980b70ac5 0x7840f286091151 0x11e43ca4609835e 0x11e62f885ef0be6) (w 0x23e237ac4970fa9 0xc2c3d14795842a 0x9d443d47d580f2 0x21ee24b8768906b)) (q (w 0x284602d88870ae5 0x14d43f783bb144a 0x21240fe81c70be2 0x227424b88a90112) (w 0x285c0e188b8942f 0x85436f4a17913a 0x79c41e85f0944f 0x26c2aa85731172)))) (q (w 0x227451387bb0442 0x22e444e483d88fe 0x5dc0ad8998944f 0x289c1a78115124e) (w 0x20f450b889d042a 0x2ef 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098314),(13,824251651280019604),(14,65288746528717261354746001),(16,534854177714488233604045676689),(20,66498447071048940483936400),(24,1094496220117393614),(33,66498631664601462463430801),(34,65289853400914029070958728),(42,102158438020457321854566470),(43,34456821090472030252523530),(45,1753174),(49,65289816399338940839149704),(53,117659959230487),(65,553960348433170446),(71,85768014356507),(83,14905523218638552064018),(84,8255234144),(85,544755279439118144216222564496),(88,524351),(89,1040455772025577647),(90,279240771163602966),(91,279240771163602958),(92,279240771163570190),(93,279240221072211982),(95,10470228001),(96,10470162465),(99,684582329947250705),(105,927827290380312637),(106,85771571175457),(107,117656066662489),(108,133603213631566),(109,10201727009),(111,3578961118364051046417),(115,1324114368627277863),(117,292766964282286097),(120,14905419600110310195234),(121,11677450286),(124,71031845229236790691594394),(131,549916578125628597215060713394414268252194),(142,37782289463144991374442527),(146,13282200732404309229640),(157,8633724797622929457199),(158,2150183021712667094620374800023562),(160,1058442131310518414),(163,133605830852786),(165,1053944579131490446),(168,4464575970687882436630),(172,1067478468093370536),(176,6419822756108494430234),(177,1058448728380383377),(179,73446855664506345412321311),(187,579413067030441300047413862506),(198,247603725700719154157431570448),(206,8080583716078418067488),(209,15503843473),(211,11289920815357093109778),(217,1089973926376063130),(218,1089973376687325334),(219,2312442301262406305528384630046738),(222,14351864159359312584731),(224,1058466322915647630),(228,16443408573),(236,8670996634326321660046),(248,53332488618016),(249,571996609764109536384212213782),(251,1053956124741853350),(259,2494931995422694782970579491487775),(261,549472143847866410),(262,549472143847866394),(263,549472143847800858),(264,549471593488007194),(275,292766415130460189),(278,562982392370028573),(285,68726859243579),(286,544971292731113504),(287,292764765259038737),(288,14630469665),(289,12483256350),(290,409860003831472142),(291,247715023881977881),(295,2398355985748245864473),(296,936862533759131790),(304,14794739153262386675778),(313,436896997912944662),(326,581898014827530504505419604123),(329,1094495120404390089),(330,1058466323519627465),(331,1094502817254269082),(332,66528306159680),(333,113813011087535),(334,4058639521273291857951),(335,1026937277166207174),(337,65289927295978364233457804),(342,1094498966547349654),(345,8523220017553987543185),(349,5313202760921521709088),(350,129207784546474),(353,941365585442832528),(356,302090920856209824533436432410),(361,495439944778072134),(362,914291202865094670),(363,463918595744325646),(364,495439394686681102),(367,968388282987135121),(377,1026937277300465809),(387,7564079388915934544008),(388,118761685827767),(394,55009482491735398500532255),(400,1103511116020621519),(403,2914864812663677116442),(404,977391082450165909),(407,48384350765126),(408,48384350765078),(409,48384350666774),(410,47834259308566),(411,8412692696942356586638),(421,1058458625931436205),(423,133603213631631),(424,1053962173465280654),(431,2287643980713756401678),(434,4501419935184466886730),(435,549489738181656602),(436,53332220182560),(437,549489187821797402),(447,14631010397),(448,544998782736465950),(451,7600761199081552584785),(454,71031291772808704465240096),(455,15436046432),(456,1099011915513651410),(457,7600761199081552535584),(458,544988886527975456),(459,436881601528569878),(460,62871780089971773629202519),(461,58829979639870),(462,517963990832963654),(463,3800421135787424604191),(464,3210012709596625575950),(465,2914864812663677116438),(466,118761685852343),(468,53332488683600),(469,1026938926232314009),(470,292751570045681678),(471,68727195156542),(474,194621209395299),(475,436879402505281550),(477,15705358563),(478,16242229475),(479,16242262243),(480,8188182590),(482,32947139672586426409041964),(483,37178785752499914044407826),(489,123617277192009961460531234),(490,133605830910135),(491,1022377595465416742),(494,14362542169),(500,2454431560583041301546289728946210),(502,1621353597059530792),(505,8486430117692468551751),(506,128108541313192),(508,562985691509096480),(509,8412701700842472407194),(513,130305953980587),(520,127008761372873),(523,644062579161038879),(530,15053043121986594258990),(531,1089954680358510679),(532,129208119345182),(541,396364601467789343),(543,8412701699742960402574),(545,4612235524110098776114),(549,391843957598109727),(556,1040449725517127703),(558,113811735838895),(559,1094498968359354550),(561,16443408564),(562,995364245313847356),(563,8188182587),(572,8929278100439850025010),(573,16242131067),(575,15705260155),(582,20771662175345085356104910423816994882),(586,4243142982560129671199),(588,8523422700980246069390),(590,1094498968963571890),(591,127558852731055),(592,1751936541212688394),(593,544999333096251417),(594,581888342203303770540000665626),(595,1823994135250616330),(596,14315123789751604543522),(597,15089887040847405711394),(600,3318037),(601,118761685909711),(602,8966149043105503215784),(603,14499591248083033849922),(604,963869287847886934),(605,14905469169396917846062),(606,12215058489),(607,10884029392041627942946),(608,129207784562893),(609,517963990832963606),(610,3186995),(611,14315123807345938333762),(612,69823804902812966394978326),(613,16443482301),(614,98967590600828),(615,129207314784426),(616,127008761258150),(617,14942313105852063088706),(618,391843406298734618),(619,15052993570294320398402),(620,3187027),(621,414381198463688735),(622,3579024168757156331537),(623,1062978718233125037),(625,1026942225773822109),(627,563016481593065532),(628,7181131823),(629,36573806509518714615291935),(630,8053596193),(631,85770228736031),(632,1094498968963571893),(633,8670956117324985655441),(634,7748335157168787095584),(635,8375664079363223412878),(636,128655343722619),(639,127008023134391),(645,1094498968896454834),(656,4501523500381562552346),(657,100065759207481),(662,4612230989720387510304),(686,9664208929),(705,3579078210303484485654),(710,119309226336310),(711,8966135553749580988598),(714,1053955574717079606),(715,7382720571),(716,100059920646177),(717,123315045737123898500644930),(718,8523287566047618203704),(719,127008761307311),(720,133054732345422),(721,10201014327),(723,127008761307319),(724,64987511112390551941013536),(729,1053968771004096598),(742,117660227149882),(772,1094477526070411414),(782,517946946456313882),(783,7382851643),(784,833234654902837280),(785,1058460275534569614),(813,128658297176175),(823,601708682971479263127449272524),(824,125359158403281),(825,1058466322848489614),(826,15503581329),(827,3800470679781707800623),(828,4058747620858488348719),(829,126454038577241),(830,544999333566095415),(831,119311240405144),(832,1094503917638443206),(833,14497276047),(834,8412701696994047139994),(835,1026940026482163865),(836,66499000662499239999717418),(837,4464404833901572522009),(838,436897547668422673),(839,117570471175457090184601610),(840,63229301317694),(841,2287666511906099904526),(842,544971292731129894),(843,113813011087511),(844,1058466873409683663),(845,1094495670428688586),(846,69823878784448976383066262),(847,1040432681274695830),(848,8412692695292820635790),(849,8670987648019868377263),(850,1058448728514674830),(851,1058448729051619470),(852,101167352111254),(853,101167352111257),(854,1058448728716075162),(855,544999333096513592),(856,55314923963859949501300806),(857,128107668250740),(858,12416393279),(859,128657491705979),(860,8412557571909225906326),(861,3579078210304491118609),(862,33248374904214966652682271),(863,4464404833902377828377),(864,517972787932512298),(865,127558852591791),(866,100617260548239),(867,133605830893746),(868,118211527385238),(869,118211795869846),(870,128656685858927),(871,409860003831472150),(872,4612122903329330626591),(873,7711671320714378879023),(874,1044962122311065775),(875,127007485984943),(876,644048833722179610),(877,292766965087731744),(878,14631256187),(879,1053945129088696474),(880,1040449725382910154),(881,65288746582760457151651976),(882,125358554357905),(883,516155),(884,118761685901495),(885,1040432131183337622),(886,117659958714422),(887,12214599737),(888,127008761372879),(889,73148683042801838890270862),(890,37177679042428883817455641),(891,16309330098),(892,114905475416096),(893,128656685891695),(894,1094504467595583658),(895,1035941172180664367),(896,127006881996969),(897,1044962120432017583),(898,1040432130981970062),(899,126457662529566),(900,128656685785118),(901,927841582420713487),(902,85766269542459),(903,563003285641371677),(904,1040450275608510671),(905,113257147269167),(906,113261375512640),(907,4243043903368260165654),(908,292759816382890001),(909,1040455773166624934),(910,516126),(911,8412710711340798935190),(912,8634058125027982229646),(913,133605831114962),(914,4612231007314720849945),(915,128650310320175),(916,128654538301536),(917,8523368653936024666248),(918,563016481593032760),(919,127007553347726),(920,37783396267791063751852061),(921,120406858686539),(922,12349530255),(923,8928926759743652298780),(924,12416630957),(925,8486484158686758821927),(926,114363102060686),(927,65289669010057027776749704),(928,113812742193233),(929,102816753819802),(930,7852679198),(931,125908511481958),(932,128649974456375),(933,986400482137440410),(934,797172872333721632),(935,806178421918326806),(936,851216067862134816),(937,128107534688406),(938,83567246254135),(939,819690870336127006),(940,133605361385687),(941,544999332492271641),(942,4612235521360111607837),(943,1094477526137757847),(944,125358554357967),(945,1058466322848465038),(946,3579078211952684802070),(947,15503999119),(948,4464404833902378016800),(949,109413219557518),(950,1058448728581857422),(951,517946396499173414),(952,133055739773139),(953,66524279136286),(954,1035927976296177703),(955,252231819058208793),(956,544965794837291033),(957,13893181582),(958,981851247072927834),(959,103915594293390),(960,96218677321870),(961,6899906536318566621334),(962,63229301448766),(963,1058466323049865370),(964,128101225529400),(965,56523849801464235422056480),(966,544992735355404313),(967,460569009612024922585177374778),(968,972895730905194646),(969,1094495120404332698),(970,851283145722814619),(971,702630265642000443),(972,14430126247),(973,1040432681274720431),(974,118211393175753),(975,414381198463688730),(976,118211594494102),(977,118211594543254),(978,8080646800015419990166),(979,2287607951916737445905),(980,4612235524110098907218),(981,1053968764829679663),(982,68726859456574),(983,1053968768319832126),(984,120410617782426),(985,13960339658),(986,66499000698512643587309599),(987,4464548950739855573017),(988,1094477526070509718),(989,1094477526070542490),(990,12282306713),(991,571983612963129057768875982880),(992,563003285842771994),(993,1094495120471548054),(994,1026938926232289433),(995,63229099753519),(996,1094498968963555482),(997,4538191808547680157723),(998,63),(999,4538335941879778246681),(1000,66499000144567690397483039),(1001,252231819058208790),(1002,986406530190008503),(1003,3210012709596625584153),(1004,8929215044004330766538),(1005,14832820437),(1006,1089999766509469807),(1007,562985691509030944),(1008,133604018970807),(1009,2914864804417272758289),(1010,517946396499173398),(1011,68916704768358342830153928),(1012,1040449725517127830),(1013,436897548205604886),(1014,67077591801903),(1015,1099011914909311159),(1016,118211594543306),(1017,13356171447),(1018,436896997308817433),(1019,8043708210992822992928),(1020,355810211233259542),(1021,981838050986819616),(1022,2914864804417272725521),(1023,128650310377568),(1024,927794302950825999),(1025,5839020054),(1026,73450656103665879947215002),(1027,436899197540114461),(1028,819740898450939932),(1029,1035941169831927838),(1030,11812593815),(1031,4612235510914348630090),(1032,96218677125262),(1033,1026938926433222798),(1034,309521886523473348041890078779),(1035,4612235521360850067547),(1036,6715051740376267489309),(1037,129207784661197),(1038,133606435258599),(1039,563003285842821152),(1040,436897547735916576),(1041,563003285842886688),(1042,8389509179),(1043,563003285842837578),(1044,6789122479188201341073),(1045,127008090284182),(1046,127008761372847),(1047,15571149026),(1048,3578947591070816616470),(1049,4501442453732627988506),(1050,950316152130297935),(1051,1058466323519676623),(1052,6715425585332478287929),(1053,67077390786622),(1054,579413067030441300048688930922),(1055,100067236069486),(1056,8707921672962785812686),(1057,120410483581133),(1058,14497276114),(1059,1040450275608232111),(1060,1094477526137757874),(1061,122408351372412926619615298),(1062,8929057396574412693618),(1063,8966176092744169717970),(1064,1892581),(1065,9003105598140983894171),(1066,2515308503280075497729613917339700),(1067,563010433071145022),(1068,824256049930616982),(1069,12550791341),(1070,109413689344166),(1071,1179681),(1072,126457662529583),(1073,127558852665527),(1074,1040432681274704047),(1075,119854821285981),(1076,3210089283434741751825),(1077,1277985),(1078,1058466873409683661),(1079,563010432668254239),(1080,73146727214986083770294298),(1081,391843957598208031),(1082,842272098311438490),(1083,837769594638655542),(1084,8634058125577939419334),(1085,4538444013425616412704),(1086,127007486197935),(1087,130306826453197),(1088,127005942538393),(1089,8043618138446761287702),(1090,3210012709046735552537),(1091,3210026236888182112281),(1092,549499634188820511),(1093,116004383023126),(1094,127008023134358),(1095,4612230989720588820512),(1096,950326047667380249),(1097,463918595878543382),(1098,100063813263414),(1099,1765468785135386664),(1100,259998239548003133278443110434),(1101,127005405601937),(1102,16242262139),(1103,680077630741143566),(1104,117269494144196338226946082),(1105,517972787127246910),(1106,1053955570690146351),(1107,698105774689484831),(1108,1094478076094898330),(1109,14430126223),(1110,1094504467595583690),(1111,8929206035155875692742),(1112,1022384193407967282),(1113,53199119357155448965939336),(1114,824258249557745814),(1115,9003105606939157643476),(1116,133603213639863),(1117,127005875183673),(1118,1044962122311327951),(1119,391843406298734606),(1120,129207314809039),(1121,118209782366383),(1122,515045623493308057539496787994),(1123,118211460325521),(1124,127007485730897),(1125,118761685901462),(1126,85770228736025),(1127,1058460275534569670),(1128,14564376781),(1129,3357699267022003896351),(1130,806211411226935378),(1131,8966176092744169758924),(1132,563016481593163864),(1133,14942272563556993196059),(1134,122105197422654854925770786),(1135,8966176086146227331247),(1136,851283146058317978),(1137,102816485294234),(1138,1067466924429287566),(1139,1058449279075868826),(1140,133605831155925),(1141,127005875363985),(1142,4611978784841914384401),(1143,1094503917571219669),(1144,981863890114289680),(1145,109413152407694),(1146,127005338452137),(1147,96218408689806),(1148,11812593834),(1149,129207784284330),(1150,113253993013263),(1151,1089970077414260850),(1152,113813011112134),(1153,1058466322848464911),(1154,118761685827751),(1155,126458467934310),(1156,98967590600734),(1157,12482723873),(1158,544988887064903712),(1159,98967590600768),(1160,127001244287006),(1161,12416606375),(1162,5313099192975042543646),(1163,1040445325658235025),(1164,1094503917571063974),(1165,1035945575864393792),(1166,1094503917638443174),(1167,102816753819818),(1168,8375664084311025746090),(1169,121510666354899),(1170,842269349196808334),(1172,8523382168583667310797),(1173,702645111263797276),(1174,981886981669912590),(1175,1049465171444301974),(1176,1053962723422486682),(1177,113261912113209),(1178,4612235510914348630042),(1179,7600878270131204579382),(1180,100066027626524),(1181,1058470170803527855),(1182,121502545084448),(1183,1098993769745629248),(1184,1089999768120082543),(1185,127008761053359),(1186,96768768680081),(1187,127001982623774),(1188,129207784300717),(1189,98967925956638),(1190,463919145969926223),(1191,6715173337014974275610),(1192,990912328639144093),(1193,119853277749278),(1194,129206509478086),(1195,4058576456583313965070),(1196,436899747497443360),(1197,1089973376687399062),(1198,8670996655768945770638),(1199,927820696397815889),(1200,7600761199081552486428),(1201,1058448728514674833),(1202,2914878323462559227926),(1203,128658296504431),(1204,995364245246730300),(1205,114363102257303),(1206,98967590600824),(1207,806192165813674015),(1208,96768768655511),(1209,1058442681200779430),(1210,73146874838493114969554976),(1211,1094498966815842487),(1212,16242221173),(1213,1089970077414260853),(1214,124806650757288),(1215,8412557571359201657000),(1216,113811266068646),(1217,819723859510845494),(1218,129205167063215),(1219,1099011914909573335),(1220,990912328102273181),(1221,972895729361543321),(1222,68916852234211894783967389),(1223,648571678628700176),(1224,1094478076094898346),(1225,8412557571909225906343),(1226,128651250065504),(1227,113811198918822),(1228,1053941280395296874),(1229,927840490828922958),(1230,8486430115490425069607),(1231,128658296397871),(1232,981870484633411611),(1233,127005338476689),(1234,126457662529632),(1235,963872585039691799),(1236,37783396411907901363773471),(1237,8966144560948835467414),(1238,98967590600800),(1239,1035926881885814886),(1240,126457662636143),(1241,8486150853280932290575),(1242,35738154827808),(1243,8188182575),(1244,8966176069101918019757),(1245,128656685785135),(1246,1099011913835569335),(1247,96768768680078),(1248,100063813394486),(1249,644064778452729887),(1250,999534),(1251,842269349196734606),(1252,125356406612113),(1253,1053968769125048378),(1254,62679277158430),(1255,292766414593589278),(1256,981886981603336225),(1257,436884901741330463),(1258,37783470180869797893832736),(1259,33550089850289508216733711),(1260,33551270455421024510140431),(1261,4612231007314721300512),(1262,20771215915288153484462613428554760226),(1263,8707655931444491026493),(1264,55617266144289887205113992),(1265,4464548950739385712671),(1266,5313094674530464817184),(1267,128658095661223),(1268,927841584031473721),(1269,292766964349526048),(1270,1053962166686457949),(1271,963836847220981792),(1272,102262836715584),(1273,1026919682966642856),(1274,8485961694400807108640),(1275,4464575989931483717654),(1276,128655343706232),(1277,927843781712404495),(1278,8670987648569691291822),(1279,15704998011),(1280,119311374639304),(1281,1053944579600900150),(1282,981886981669904411),(1283,698092029250625550),(1284,15704481822),(1285,837768498281513083),(1286,16241868923),(1287,119856432111632),(1288,70730056131336653198540825),(1289,432393396674625562),(1290,1245217),(1291,70729060353997623650115690),(1292,927825092632322126),(1293,837753100084912186),(1294,119310770569368),(1295,83571206004825),(1296,927827291655610446),(1297,8928737577771030937632),(1298,1094501717473976503),(1299,1053945129491423355),(1300,133605831155922),(1301,8929151952371149709393),(1302,1040450275608486038),(1303,968390482211307670),(1304,69823878775441777262977166),(1306,1040455771018895529),(1307,810742502201974899),(1308,117655999504470),(1309,133605361377423),(1310,1053968767111782428),(1311,1053968771272532058),(1312,8633724803119682150415),(1313,8255373427),(1314,85772108242972),(1315,680086977596620831),(1316,113257952690235),(1317,963869287847886937),(1318,128655343706208),(1320,100615582834774),(1321,945838393240854617),(1322,806211407468380186),(1323,119859250683968),(1324,13825064993),(1325,126450683093025),(1326,8254914619),(1327,128658296397888),(1328,8929187968523784953945),(1329,100617059385513),(1330,1035941176476033082),(1331,927843786074480655),(1332,113811198918801),(1333,1876001),(1334,113812742217870),(1335,126457662529600),(1336,128656685785184),(1337,7489873533320495882254),(1338,71032804604059206840533146),(1339,1053956124741918895),(1340,68915671633582329186009230),(1341,1089990971021189270),(1342,65891770236650222722080800),(1343,65289853522512868277403784),(1344,968391031765991599),(1345,1058472920723611790),(1346,15772459210),(1347,7674638264415596781713),(1348,6862481561285260869664),(1349,114905475383328),(1350,648586521364127759),(1351,128649974259743),(1352,1089933786348986409),(1353,15704342561),(1354,819690870269149216),(1355,68175022907407),(1356,53332488683552),(1357,1089933788496765019),(1358,16241279009),(1359,128656685785152),(1360,1053962173397459034),(1361,67075511402543),(1362,1035947774887977050),(1363,8929205979070312210459),(1364,8929278100440253087806),(1365,8929197023558036766806),(1366,8928737595362948358158),(1367,121502545149984),(1368,7563957791726800871560),(1369,68726859587646),(1370,127007485976746),(1371,67077390450735),(1372,68726657892399),(1373,67077122015279),(1374,4612235493320014774298),(1375,67077122154558),(1376,1040455771018879146),(1377,2398355969803246813198),(1378,102258474164279),(1379,85769960300575),(1380,1089971173032910862),(1381,71032804604058107328569498),(1382,544988887400505376),(1383,73145325262424388827209760),(1384,599232802117798418224710410263),(1385,516151),(1386,1058448728514699406),(1387,292764215704543257),(1388,842273747780182166),(1389,1026919682966675624),(1390,68915671624574580175487142),(1391,133055537594430),(1392,126454038577185),(1393,7895891078866071314464),(1394,569518312424334994914652176416),(1395,133051108515864),(1396,133056611336254),(1398,133055537594415),(1399,14630494238),(1400,1035907085978009647),(1401,128656685875247),(1402,1062978719843836079),(1403,119855022604347),(1404,8966135553199758074039),(1405,8412557572458243481754),(1406,6862751795407059632160),(1407,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561501,get4 s2561501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2f8824f0a69 0x1d7c4cc81e703fe 0x5dc30487bb027e 0x227424b8221107a) (w 0x284429a4177942e 0x26640ff85f11186 0x285c24b813f1092 0x5dc45480891322)) (q (w 0x221c2f8424f913a 0x189c29a8089092e 0x22a42b9807900e6 0x26c23f4627913a) (w 0x124c35e80d88ebf 0x189c3dc8101026e 0x125c12780f31322 0x5de2b9889d02ee))) (q (q (w 0x156c31688850a75 0x5dc23984971412 0x22403c80730ebe 0x93e44e87bb02ef) (w 0x5f409684b514f1 0x5661e68158896b 0x1d0c36f81550969 0x22741a781771152)) (q (w 0x5de1278a2703b6 0x1ee408d83bb0559 0x5de4ff889d02ee 0x76e2e384810be1) (w 0x2824127c0d10c8d 0x2a3c50442ad8bee 0x17da156c2ad08e6 0x12d65478473049e)))) (q (q (q (w 0xaca313c14311f5 0x108c14e42b38336 0xeae13183aa853b 0x8320b8c24b02e1) (w 0x92405a424b88fa 0x3a6074813c8c5b 0x81a09ec3c31131 0x99401042078dce)) (q (w 0xe8e12483a28043 0x1efa1e1cae115c9 0x11c4221475f8dce 0xeae13383aa8887) (w 0xf02010c2fd0041 0xa241dd47bf8162 0x194188849d068e 0x125c26a80b500b6))) (q (q (w 0x16fc41ec2ad113a 0x212623f808902ee 0x2124239883d0b89 0x20f623f808902ee) (w 0xdc2424c9c10b7d 0x2274227821b0996 0x10ea265c47f13fe 0x132c180832d01ae)) (q (w 0x5dc424883d0cda 0x27fc41e86de8997 0x1cc42aa46df82ca 0x11cc24b82350cca) (w 0xac3a689be8e63 0x884041873101fe 0x86c0aa82ad00e2 0x125c36f80f3043e))))) (q (q (q (q (w 0x27fc0bb8849107a 0x17c426584730c9a 0x26fa041c4cb08e6 0x168c23642ad807e) (w 0xd2434386650997 0x1ec41b8832b0cde 0xeec37b8849107a 0xc442278455093a)) (q (w 0x5dc041805b08fe 0x132c33645a3913a 0xcac33783490d0e 0x212441e87b106e2) (w 0x115424e83bb0dee 0x16c23f8311089e 0x11cc44e81770106 0x265432340838b46))) (q (q (w 0x1994239866c8657 0x20e0418a088997 0x157a2d1c4d50b85 0x1f4421d466f8ee6) (w 0x1cc63ac805a8dbf 0x5c23a6c3111119 0x24123b9c187005a 0x1c6c3b382831462)) (q (w 0x1f4623b83c08f63 0x5de0bb81af0d6d 0x174235bca8d0af1 0x2a6241ec64708ee) (w 0x17a21c3c369070e 0x1c942bb488586d2 0x221e44a85b48e4b 0x15ac2b687250af1)))) (q (q (q (w 0x19c2da47258a3e 0x224193488d8a5e 0x182c04c85ca9133 0x11d42fb48fb8ace) (w 0x49c42c49058bce 0x2166033862c824f 0x17d2493c0670ff1 0x19bc2bb44ed89da)) (q (w 0x266656285aa932b 0x24524dfca570781 0x24562b6856715de 0x15b24e0c6dd0781) (w 0xdf430d48019002 0x18bc23a86469423 0x150c11985de942f 0x225439d42338e1a))) (q (q (w 0x15e2386c907020a 0x182a39dc56b08ea 0x65456d48959422 0x186420f865e9423) (w 0xdcc3b88374944f 0x101c0ac840c8ee3 0xda41a685f482b3 0x293e52f83c09467)) (q (w 0x17da546c41d08cd 0x6943354a8f86fa 0x83e10782110452 0x8462de80710ae1) (w 0x149243bc8770b89 0x174a562c53b08ee 0x172a56dc65708ee 0x3ec5054a499492)))))) (q (q (q (q (q (w 0x1bd2505c0fd01ee 0x11dc28d46f58196 0x11dc2ad4ae18a06 0x24dc1084ae58a86) (w 0x202c198832f0876 0xbac2cd4211865e 0x3a2175ca9906d2 0x8341058023029a)) (q (w 0x147c0fd85768047 0x5260a4899081d3 0x5361a4834d0e61 0x82e504871d0781) (w 0x83601c80191165 0x2022cdc421136d 0x150a0e2c085038a 0x26842e7808d011e))) (q (q (w 0x23e0fd8544811b 0x55e0af81571321 0x20a047c08f0a39 0xd020afc89d035a) (w 0x16da398c30d06b2 0xa54137480b9426 0xa642514295906e 0x24de2d685f50a4e)) (q (w 0x26862fb80b1075d 0xcc2509c7ad0bed 0x29743df4aeb869a 0x3ca580c5c715df) (w 0x2c42108a6f007e 0x284c2f34b038bde 0x3400789191606 0x1f442fb4a138162)))) (q (q (q (w 0x22fc2d687b90b8e 0x158c00580b10056 0x284c51d85e51606 0x2c16006800f1232) (w 0xb5a583c7b91601 0x16b40388333074e 0xec2f1891b160e 0x179458285e910be)) (q (w 0x158c5818a131476 0x3400789190bde 0x1efa16bc02b0016 0x10841eb43a794de) (w 0x246e50a882287af 0x21aa509c95d0bcd 0xdba582c3710136 0xc4417f82c30582))) (q (q (w 0x214c20542c38526 0xc3c15583210f0e 0x1fc418e868290a7 0x17b43b0828505ca) (w 0x179c42985f2960f 0x11dc23a84710b8e 0xb9c42f8a3290a7 0xb9c5194b098bd2)) (q (w 0xd345454b0b8bd2 0xc741d7893e961b 0x20407f8913038e 0x29bc145807f002e) (w 0x25144068039041a 0x2c42f6889b0032 0x2f44358a1500c2 0xbe419685f7086a))))) (q (q (q (q (w 0x17b458486e505fa 0x83617385e91466 0x1f12145c2e71109 0x149c17ec0390ed6) (w 0x17b417d828b06ae 0x17942fa85e9086a 0x127c537428b841a 0xb0c2f9476b8f7e)) (q (w 0xb0e23a84710bce 0x17dc218828b0ed6 0x1d82145c20d0bca 0x179414585ed1502) (w 0x2852145c435041a 0xa2c42f82fb05fa 0x10d42f6820d0bca 0x17cc1878b04841b))) (q (q (w 0xf0423b84710b8e 0x21ac3d685e70712 0xbe437287150162 0x217c10685f70bda) (w 0x126217dcb0b0517 0x10842f78b0705b6 0x2c410680f30bda 0x214c2f842db8f7e)) (q (w 0x24342f242fd88e6 0x179416189b68ed7 0x17a41738715121a 0x3cc14585f70bea) (w 0xb6a161c0b1041a 0xbec17e85e5113e 0x17b401682c30ec2 0x83407985f70856)))) (q (q (q (w 0x158c282828b0162 0xc2c52385a88587 0x1dac058886f0bce 0x1b942f187150ac6) (w 0x3cc14582c305f2 0x17a42fa85f7041a 0x83617380b10bda 0x271c0af894501fd)) (q (w 0xec536415f8eda 0x108447b80f28517 0x70456f42c38bde 0x17cc17c87850be2) (w 0x543e6803b0586 0x2a32145c28b050e 0x3ca16dc5f103b6 0x1a6217dc14b151a))) (q (q (w 0x23044df42fd89c6 0x1f3439782c301b2 0xbe41718015058e 0xbea161c28b0076) (w 0x1f3416185f103b6 0x5416380d90b8e 0xec14582f905c6 0xb0e16d85c68517)) (q (w 0x257418782fd0139 0x2aec2f742db84ca 0xbf604c836a85f7 0x2e22d4c7cd156d) (w 0x31e0328073018e 0x3ca3b5c5a90be1 0x1e163e682c314ee 0x2842429c0990ac5))))))) (q (q (q (q (q (q (w 0x29542e3486f8356 0x221608a8997026e 0x217c5478acd0be9 0x79244dc5e70bd2) (w 0x226c3b18013110a 0x22163c2803f022a 0x17b404488531425 0x214c52e888490a7)) (q (w 0x214e3c285c7007e 0x2216155820d0f65 0x226e3e682fb01e5 0x226c44fc20d0e5d) (w 0xb5c0da489b94ae 0x221444d800b001a 0xf023c2c78510a6 0x2352429c7cd1606))) (q (q (w 0x214c3b381e50762 0x17cc182800b001a 0x36163878501b2 0x11ec006889f05f5) (w 0xb1c3e680f301b2 0x179c2f2828b0f0a 0xbee01f86a6801b 0x26c06087a70ac5)) (q (w 0xaac06c87710112 0x1f3417d80f3001a 0xa2c3c28505058e 0x169c527400d8bca) (w 0x214e16380d88d4f 0x3641df889d0d4d 0x17941458785001a 0x95a145c2c70f9a)))) (q (q (q (w 0x29e43a1809b01aa 0x1a9e0be818103ce 0x1e16299868b0cbd 0x1b04332868b0a69) (w 0xb94150855d0f0a 0x6a40ee80730026 0x6044cb81370f9a 0xefc2d3803f02fa)) (q (w 0x45416380d905f6 0x1a2c0ca80fe8d17 0xfc0be8997027e 0x1f343538aa9022a) (w 0x169c44e803f022a 0xb1c06c82fb077e 0x192c41d864c8d17 0xefc2d3889d0f9a))) (q (q (w 0x1a2c16380d905f6 0x22742d387aa8d17 0x1a2c07980d9077e 0x1a9e16387cd0516) (w 0x1b063e689b701e5 0x1dcc28b84710a35 0x3cc1de840d026e 0x1ecc21888628ee7)) (q (w 0x1dcc36047858556 0x144a360c2ab0f9a 0x3cc36084210f4e 0x26c06a80890f9a) (w 0x15e206ac2ab0ee2 0x15d42b88421075e 0x3cc353878501aa 0x36414587cd0d16))))) (q (q (q (q (w 0x1e0c20640d5858e 0x1dc41de80150026 0x36415587850ec6 0x202345c03b058e) (w 0x23dc3d746a7863a 0xec3e682e3002a 0x36444e83bf0b4e 0x35434582f9058e)) (q (w 0x1104182877c81ab 0x2b3c15d847b088a 0x7940f3819f0aba 0x10c4397800b0e6a) (w 0xefc17d80f300b6 0x46c43185a70762 0xb1c06c828b0f9a 0x189c4bf42bb81aa))) (q (q (w 0x9ec00586c510f2 0xfd421882630ef6 0xf2c16380d9077a 0x110615d80d50266) (w 0xb8a197c34d065d 0x110439a87f30862 0x77c09a897e8863 0x4d635c8993000a)) (q (w 0x19640efc42110ad 0x4d432586310c7a 0xbec07984350c4e 0x2bfc17182e50562) (w 0x3543e687350fe6 0xb1c06c82bb077a 0x25e435741358862 0x217215dc63d0caa)))) (q (q (q (w 0xbec53c83510352 0x263a17dc03f022a 0x146a218c823047e 0x10c453e4441847e) (w 0x3cc42f89e50882 0x3643e682bb05f6 0x16c09a81e7058e 0x18fa09ac0d50516)) (q (w 0xaee312865f121a 0x25fa0bbc17708f5 0xf2c0f181e50266 0x14e4064857685f7) (w 0x11ec55d86328863 0x15dc21088888883 0x111623d865f0c8a 0x18fc1a68a5b13e9))) (q (q (w 0x3542228aed0842 0x1f3406a84410516 0x214c3e680f300b6 0x1cbc17c81348883) (w 0x110609a803b0882 0x1104222c11511ed 0x146a09ac1350076 0x2c39e4441805a)) (q (w 0x15c408e86328abb 0x94c0c089de8c4b 0xc1c16f465984ae 0xec14287c505e6) (w 0x1b2c05e8a6b0032 0x7f44f042df80e6 0x20419280428d17 0x56c02482f300c2)))))) (q (q (q (q (q (w 0xd72021c8b3004a 0x7400b806104f6 0x10c07f810f0036 0xb7c4358a6b0d16) (w 0x2f442f803b0032 0xc8c353401780e6 0x227406c89fe8037 0x24f434c401d858e)) (q (w 0x4d441e8a0d061e 0x217c54287610faa 0xaac3d982e705f2 0x11ec06c86dc8087) (w 0x7600e82c70086 0x227404181af13fd 0x9ee03c87a28087 0x285216fcaf70ba1))) (q (q (w 0x11d429d4017802e 0xb1421b42f38a5e 0x45407942c58582 0x1a9e13887f486bb) (w 0x8ca360cae50781 0x16a362c221043a 0x10cc1f046cb908a 0x4643b3817d0e6b)) (q (w 0xf5440486ae8e7b 0x1dce2ac854f0a8a 0x45407984210475 0x1cc44081e30aa6) (w 0x79c04788090477 0x150c11986e704a6 0x1514435855b0ee6 0x8ec04747738ab2)))) (q (q (q (w 0x15142ad855903ce 0x202411dc5430dce 0x21ac2ad854307f2 0x122c54c477d8a8a) (w 0xf5449c880904a6 0x15641a687730efa 0x15142a7886b0ab6 0x152455f85528917)) (q (w 0x1534409882b08ea 0x29143ac868300ea 0x21123b9c5510692 0x1dcc54c477d9452) (w 0x21ac11983d51272 0xc441bf85450a9e 0x156c245805b0efa 0x1dce3e682528917))) (q (q (w 0x122e2a2886b0916 0x122c40483d50475 0x208c2a6423b8a8a 0xd141a383490622) (w 0x156c004800510d6 0x78c404448b8a9e 0x108429f478383ce 0x2b940ec86e70782)) (q (w 0x7940dd81310a86 0xc2a881e30f72 0xf441dd8007000a 0xb8c1c341d98476) (w 0xd3447b817d086a 0x15221c3c5590a96 0x208c2a687630cee 0x7642a083870a7e))))) (q (q (q (q (w 0xc00483d10776 0x156c2ac854b069a 0xec4245854f10d6 0x154a001c0070476) (w 0x15143c180030b3a 0x1c002854f069a 0x122c2a585590012 0x14fc0fb85488007)) (q (w 0x150c1e084e90836 0x46c2aa87b908e6 0x1f342ad823b0772 0x14fc5088980800b) (w 0xf0420f84210a92 0x7943dc81ab15ca 0x142a987cd0aa2 0x224193853c83b3))) (q (q (w 0x108436080d90c12 0x154c0ec81150a7e 0x1643587cd000a 0x155435286f50a7d) (w 0x156c572847301b2 0x7de17c855c83b3 0x1c643fc84fb0a92 0xc9e032854510d6)) (q (w 0xb8c36189b30a91 0x10d421983c1075a 0xc9c29f880d11ee 0x152c28e853d03b2) (w 0x4400580730026 0x21ac002806500f2 0x163e685450a9e 0x14404846d0ab1)))) (q (q (q (w 0x76622784550a8a 0xc9e1a4834d0d95 0xe1e2a7855903b2 0x20ca22ac3f90a85) (w 0x153c2a6837f08ea 0x10ec2a5448b8ab6 0x150424583110a7a 0x10ee1808089000a)) (q (w 0x15342a48475157d 0xd141888553050a 0xd241a6805b1056 0x153c2ac83870876) (w 0x1e2a1c3c7cd0ab6 0x151400288090f9a 0x14404855b08aa 0xe1e1c3886b0a8a))) (q (q (w 0x1124529886b09e9 0x15642a7823b070e 0x22426a853c88ab 0x21ac002854108aa) (w 0x38c4e4804c88ab 0x1a1c0d682e712c2 0x107c15486c11042 0xa242a485530776)) (q (w 0xdfc1b788ab0f46 0xc3e6855106ee 0x15642a78a5310d6 0x115402d83470682) (w 0x2a6411d83870892 0x21ac1c3844914a6 0xe2a7823b0ab2 0x1504071c7cd0e9d)))))))) (q (q (q (q (q (q (q (w 0x1942a280051012 0x10ec0ec423b8006 0x151411082330436 0x20243e682530476) (w 0x16a002c545000a 0x141a6892b00ea 0x15642a7800310d6 0x161d7855a8007)) (q (w 0xf0449c86b51315 0x152420f855b08e2 0xd1441582850aa6 0xd34495805b00ea) (w 0xd242ac80030aae 0xc002855683b3 0x7660ec854e800b 0x7642ac80030e6d))) (q (q (w 0xdfe039895a8477 0x79c04786ab1011 0x8ee2a285590476 0x22042a984210009) (w 0x15640f3808f1012 0x8ec29f85450f9a 0x7642ac80030e6e 0x1600888128007)) (q (w 0x2d2047c9c305c5 0x17ca0ecc6e7037a 0x1f341af423b84aa 0xd7e55b866284ab) (w 0x2a8a1c3c7cd113a 0x11562d2843b8f9a 0x7042e0802b1559 0xd7a245c89d003a)))) (q (q (q (w 0x1f3417c848b1182 0x121c335435f8b4a 0x108c4e2846d0f6e 0x7ec1ab835f0c2e) (w 0x17cc29b85a50f9a 0x122e460861686bf 0x19a21c3c3870b49 0x109c555435f86be)) (q (w 0x185c17c8a990692 0x14dc06e8a9b08aa 0xd7c31b847b0be6 0x17cc0fd866886bf) (w 0x17cc29b80dd047e 0x190c2d2835f0a2e 0xfec04487a681bb 0x9401088fe847f))) (q (q (w 0x134027826f001e 0x38432880191562 0x208c46086368043 0x18a4321834d153a) (w 0x19740d1861686bf 0x109e2d284210846 0x271444e88c108f5 0x21340104455884e)) (q (w 0x3843438085038a 0x1d2c1b98771063e 0x37400c865106ea 0x2a743e6840d140e) (w 0x169422a8617006e 0x11ec44e83bd1036 0x1f12010c427138a 0x2112274c0dd0ca2))))) (q (q (q (q (w 0x1a1c274827f0fce 0xe7c31480dd0ca2 0x115430b80210542 0xef440d865d0b4a) (w 0x109c4e2847b113a 0x115430b8a9d148e 0x1fe42d240218b4a 0x115654e84550c2e)) (q (w 0x1f1453044e980ca 0x155c26783d90e1e 0x58c3138143086e 0x2b6447f84150332) (w 0x1944159866b141a 0x11ec06e86430be6 0x275454c43d9913a 0xd2441544f583de))) (q (q (w 0x190c3e6866b09ea 0x1c431485f3153a 0x271427483d90b82 0x860108455084e) (w 0x190c185890d0c51 0x109c4e2847b153a 0x8432886e505ce 0x281c16a837487b3)) (q (w 0xbe430b803707b2 0x16943e6802105ce 0x109c4e2847b153a 0x12244f540218cd2) (w 0x8fa16ac18703e2 0x108c30b82ab05ea 0x194433582d50782 0x2a7432185a50f9a)))) (q (q (q (w 0xb9c01085170be6 0xb54335423f870e 0x8428b87cd0782 0x16942f98643153a) (w 0xb544608a2a85ab 0x8fc1c380210c86 0x84211848a8043 0x861c385a5047e)) (q (w 0xf0421187b30c2d 0x16943e6802108f6 0x19ac1af8668847f 0xf042118617070e) (w 0x16943e6802108f6 0xb5434384b285ab 0x374328823f054e 0xf042118617070e))) (q (q (w 0x16943e6802108f6 0xb9c40f866a81bb 0x190c010863701ba 0x1a92010c575153a) (w 0x8ea06ec0110016 0x2dc2ba423b8302 0x17ca11fc7cd0056 0x2b4405a42d5957a)) (q (w 0xb521afc23f0f9a 0x1f3411d42d588ee 0x176c16a866a8477 0xe1e1a6866885ab) (w 0x23fa1ecc7cd09b9 0x109e010818f0326 0x25d222ac1bb0dd5 0x2a7401087cd071a)))))) (q (q (q (q (q (w 0x2614010448b83de 0x271444e8a0d09d3 0x13ee36b802089eb 0x13d41108a9d0475) (w 0x13d43288a108a7f 0x6a4438454b8042 0x8640448a9d0a96 0x14fc47381450aea)) (q (w 0x152e4e28021113a 0x239c2ba808907b1 0x2714010889d0a7e 0x40434a86688a9b) (w 0x8428b85f312c6 0xa1414d454f913a 0x153c2e0429b8556 0x153428b84270352))) (q (q (w 0x152c314829b0c2e 0x51429f8219033e 0x271423d889d0042 0x6a64e28a0d09ea) (w 0x17cc0c08a9d1445 0x1f7436b8940884f 0x1faa27ac1a90042 0x257430b82d1070e)) (q (w 0x1db42ed80990c6e 0x1c426a8ac90056 0x6a454e80210ca2 0xb462e084f50aea) (w 0x5ec3b6813705a9 0x18a4423802082f7 0x13a427a42d585a2 0x155c5658636870f)))) (q (q (q (w 0xe1c2ed808b0132 0xedc29b868706b6 0x2a743e68651016e 0x18a42e084f50aea) (w 0xda2045c2d505a2 0x6a454e82cd859a 0x2574553835e85a3 0x185a1afca9d0ca2)) (q (w 0x1db42ed835f05a2 0xb541a4808b0056 0x170427a85750042 0xeb403281b48117) (w 0x5f40bc802b028a 0x8404581170be6 0x22e27a8575153a 0x197420f845d0c2d))) (q (q (w 0x22e01081a90116 0x19a42e0848b0cd5 0x22e04584f50be6 0x8fc0bdc17b0041) (w 0x22c0448a9d1282 0x5ea11fc4fb0352 0x22411f87dd0db2 0x6a454e87cd0116)) (q (w 0x2a4412b408b8aea 0x6043e68a9d0be6 0x1f3405b417b8116 0x8fe2ba8a9d016f) (w 0xef4204801511c9 0x10940a286a507a2 0x19ac3ef83d30bb6 0x59432785870476))))) (q (q (q (q (w 0xfdc0c081a9153a 0x185c04580210be6 0x15d411f802f0056 0x22c01081970a2e) (w 0x2384473401582f6 0x24020bdc5db028a 0x109c045423b84f2 0x6540c888ff02f6)) (q (w 0x22c01080150112 0xefc39e8020802b 0x190c0d480151282 0x860ad8920802b) (w 0x6443cd891f121d 0x5e42f68add11ea 0x8410c408b822e 0x8608b81790f36))) (q (q (w 0x17d2045c1450115 0x149c2f283e70f1a 0x4c03988c307c6 0x45c375879b03ce) (w 0x141401780c682f7 0x20342f180b1032e 0x22c08b81b5001a 0x1bf2006c5910ac6)) (q (w 0x4bc4f9890f02ba 0x24741dc81ab1286 0x2c60bd81170bda 0x22c08b80790369) (w 0x1644058800d0162 0x341df8766801b 0x164400681170296 0xbec51a880c8117)))) (q (q (q (w 0x17b4045813f12fe 0x341df86d5022e 0x4c375408b8b22 0x341df80b30116) (w 0xefc560408b8b22 0x22e2c8808b001a 0x119a058c03f0b21 0x1ee4059c5c703b6)) (q (w 0x2c40068a9f0016 0x2c62c881170116 0x31e3cd886f10c9 0x26f42b188910bc9) (w 0x17d4293814b1186 0x243c0d581c703fa 0x5f40a980c7032a 0x45c2f680b10e0a))) (q (q (w 0x36045800d0b22 0x2c629787ad0a75 0x2c2097c47f1389 0x206c46b40b18f9a) (w 0x246400a414b8772 0x5761be879e82a7 0x1d620bdc49d0029 0x59c00a41a991ae)) (q (w 0x140401785b082cf 0x8fe2298014805f 0x16a168c3b30029 0x135402d42d580e2) (w 0x127416883fc86bf 0xeec1a880830832 0x4dc0a282170cca 0xfc17282a10cbe))))))) (q (q (q (q (q (q (w 0x144cb42d1850a 0x1601f865505a2 0xa1401f87630141 0x19944fc883a85a3) (w 0x1416887cd0cbe 0xcb409a85a2800b 0x2ad4002862b0112 0xb4601f8780800b)) (q (w 0x8744b6803f0efd 0x12196c2d111c6 0x56c4b68235158e 0x17d21a8c8f905a2) (w 0x44003807f0862 0x6ec0df8005017a 0x8644cb82d112da 0x120dfc32d06a2))) (q (q (w 0x63c2fa8519019a 0x15dc19688f9037e 0x182c08e85ca800b 0x33636e8aa30c36) (w 0x63e29a84730a75 0x6fe30d84730c29 0x8a430e42d18ff2 0xd464e1817c865b)) (q (w 0xe1e42784610721 0x4840d281e90045 0x126c211835c8047 0xe460c8897286bb) (w 0xaee28982ed0575 0x126c21180f3032e 0xece20f82c7134a 0xecc0be80390575)))) (q (q (q (w 0x269424d842301e6 0xaee1ae841f058e 0x521aec4750c35 0x6ac00a43118622) (w 0x6b60d680148357 0x521d9c4610029 0x113c00a43b7889a 0xff6228801487a7)) (q (w 0xefa1dcc3b90029 0x112400a43bf8872 0x109622380148813 0x5218bc439062d) (w 0xc3c00a430d861a 0xc6621c8318861f 0x520d7c1af0029 0x10e41de44278f26))) (q (q (w 0x10c63e48014877b 0x52223c7230029 0x213c00a44498f72 0x113e21c88ae889b) (w 0x52228c6810029 0x10e43ec4453915a 0x119e45b801488c3 0x52245c8e90029)) (q (w 0x163c00a449d91de 0x13c6278801489d3 0x520dac4390369 0x1b1c00a44f591ae) (w 0x145e4bb801489f7 0x520a3c1470029 0x1d6400a4537903a 0x152e4c380148a7f))))) (q (q (q (q (w 0x25ea2a6c8b90029 0x1fbc00a454f8872 0x154e4c880148aa3 0x522aac9bd0029) (w 0x237c00a445f88be 0x15d64dc80148aaf 0x522c3c7c30029 0xa4c00a4297852e)) (q (w 0x163e4d580148527 0x2832285c50b0029 0x10e453d45918872 0x169621c86f28b47) (w 0x521eac3d50029 0x289400a40318062 0x176e34d80148b83 0x16822f2c8050029))) (q (q (w 0x1eec00a45a18872 0x17ce45480148bdb 0x11e206cc0d90029 0x182400a44798872) (w 0x6ce21c81b28c13 0x11ea30ac43915d1 0x10e444e447b8872 0x18a621c8ae68c2f)) (q (w 0x521a7c34f0029 0x1f8400a462b8dee 0x190e21c87708c6f 0x83a0a4c1490029) (w 0x53400a420f8872 0x193e21c8ade829b 0x520abc1570029 0xb5c00a46518e9a)))) (q (q (q (w 0x197621c895a85af 0x521bfc43906fd 0x1df400a46638e62 0x19ae57c80148cd3) (w 0x5216dc2db0029 0x10e404546819476 0x31e06380148117 0x520a5c14b0029)) (q (w 0xe1c00a41a98352 0xe1e56983c0802b 0x271221cca1f0c8d 0xc44498469b8836) (w 0x172c20d85d88d4b 0x126c20e80f28d57 0x1ad63e680f28937 0x1712360c02b0e81))) (q (q (w 0xd2455746c7875e 0x1b6654c85b68d97 0x1b1e3e6858d0d8d 0x24f2379c2631439) (w 0x16642d646f585ce 0x1bde43b83c08b33 0x2622100c1c30401 0xbe412846fd8552)) (q (w 0x26643574251807a 0x16a382c5dd0ba2 0x11bc3664723917e 0x39c0e847318782) (w 0x664012804e81cf 0x21e00c80868e6f 0xeda3a0c49b136d 0x1502200c2170802)))))) (q (q (q (q (q (w 0xc442cc89511032 0x20c22a0c5b70692 0x150429f474d8f9a 0x14fc2c686f68a83) (w 0x15062a085ab0dce 0xddc1a485990db1 0x1522a0c53f0a82 0x171202ac4c709b2)) (q (w 0xda415a80550706 0x16bc2dc8acd072a 0x150402d83610b32 0x16dc2a085c30dda) (w 0x9bc187845e80ab 0xee4228881b07de 0x15413882750b7a 0x1562a0805b0b76))) (q (q (w 0x1862092c4e50249 0x182c306861b13b6 0xd861a6872c856b 0x1366538834d0d99) (w 0x191236ccaa30c19 0x1e5c2fb46f790ce 0x1f1c079474f8466 0x193457a80f28eb3)) (q (w 0xf341e484190842 0x101a3b8c3c10edb 0x1df61e683c90556 0x1e0608286950ca9) (w 0x3ec07b80fd146d 0x2bd43c080f28f07 0x11cc2a8864d0b76 0x18ac0cf84cd1416)))) (q (q (q (w 0xf2442889af0f06 0x3dc48783cd079e 0x1e063e680fb01fa 0x3cc4178abb135d) (w 0x3f407b83cb0792 0x1e0e3c087cd01f6 0x243c41c88730add 0x152c25c862b033e)) (q (w 0x16ec07b80fd01f6 0x152e1e483cf0aa2 0x18422a8c7811389 0x126c211864d0efa) (w 0x1f3407985510efb 0x1b543b889ae8f0b 0x1f341e583c90f0a 0x3f407d80f70f02))) (q (q (w 0x22f4525846c8f0b 0x1db420d864b0c22 0xf2457a864d0aa2 0x19543e683cd0796) (w 0x243c41c854b0a9e 0x3ec3c280f701fa 0x3cc3be83c08a97 0x152e3c087cd0a96)) (q (w 0x6040cb80df0a21 0x3ec07e80f7121e 0x292a06fc63d0f9a 0xf04236876d0e8e) (w 0x3dc135826705fe 0x1e043e680fb01fa 0x228c30842678caa 0x10dc2a7826705f2))))) (q (q (q (q (w 0x18c43e683cb01be 0x3f407d80f70a96 0xf341e48af50c9a 0x3dc48781cf1072) (w 0x1eb206fc0fb01fa 0x16ec36a89af0eda 0x1f341e583c901be 0x3f407d80f7099a)) (q (w 0x1a4206fc54b0c62 0x292c1ce42678f9a 0x108c30887470972 0x192c1ef827104ce) (w 0x3ec07b83c901fa 0x99e3e680f30796 0x18c41338421075d 0x3ec07b84cd0a96))) (q (q (w 0x1f3406f80f301fa 0x18443b8874681bf 0x1e0c57a864d0736 0x152c31880df08ce) (w 0xf3413683cf0792 0x15ba06fc7810f9a 0xaac318815d0132 0x193430881590542)) (q (w 0x18f41e48419083e 0x1f341e080fd01ee 0x133406f85d50f02 0x56607e80fb01ee) (w 0x1dbc07e81b10c55 0x1e0c36a85bb1072 0x56432583e10202 0x37c2ea83cb0792)))) (q (q (q (w 0x3f407d80f7121e 0x3de03c865c81bf 0x271207dc0790b45 0xce437440fd803a) (w 0x5763ff863e82b3 0xcc20d8c01d0b35 0xc04032805b07ba 0x29020acc07302b2)) (q (w 0x19b2133c0f30936 0xc3c3b040d781ae 0x2032135c0df0aba 0x8cc2e3426d886a) (w 0x9b42ae42338e9e 0x1f34135875904db 0x1994575864084d7 0x16c180806504d6))) (q (q (w 0x9ae00580130ec6 0xcc605e80290181 0x197c31f89db0cc1 0x23c40f8439b8c66) (w 0x2aec1cd439d8a1e 0x1f3413680f310be 0xc64008815300b6 0x2e2136c01304d6)) (q (w 0x374079802d10be 0x1f3413686dd141e 0x1c82136c26b00ca 0x3ca1e4c00b0026) (w 0x15720efc7cd03be 0x28419883cb8df2 0x15ac2bc81df01ba 0x9b42b8856d12a6))))))))) (q (q (q (q (q (q (q (q (w 0x4c00883c902a6 0xc8c13483191246 0x77e0fb826b0626 0x27020fbc37d0795) (w 0x1d84259426b8f9a 0x77c136c339061a 0x234418431981be 0x1c5c2b0408d9106)) (q (w 0x2342b1855f0a3e 0x37405080e50052 0xf2a014c0db00ca 0xeb2046c56d12a6) (w 0x14342f380e5805a 0x146c07285f68663 0x143c07285e88793 0x23419883c903ee))) (q (q (w 0x1f3406d802901e6 0xc8c134815900ca 0xcf418c844f063e 0x77c03a81df0672) (w 0x23617c88c68053 0x1d8a014c1df0052 0x77c19e80290016 0xc2c3b0855c8053)) (q (w 0x1a5a06dc0df03be 0xcf422782690562 0x36c01481df0672 0xa606f81df04da) (w 0x37c19d83590d41 0x396014833e81b7 0xf02018c3170061 0x115c06b41598b22)))) (q (q (q (w 0xc20efc46b08de 0x2562018c2690716 0x9ba0fbc63513da 0x37c343426d81be) (w 0xac606f87c484df 0x113218bc0df0fcd 0x37c07f431981be 0xc8e06f867081ff)) (q (w 0x204a198c0df09c5 0x37c24c433981be 0xcf606f83fa8677 0x1a7219fc0df087d) (w 0x37c27a43c981be 0xcde06f83368797 0x25fa1e6c0df0ec1 0x37c4c943cf81be))) (q (q (w 0xf8606f871e87bf 0x163a1fdc0df0d71 0x37c518443f81be 0x113e06f8684889b) (w 0x29d214fc0df053d 0x37c2f2446781be 0x12ce06f89c88933 0x263225cc0df0dc9)) (q (w 0x37c4f944e381be 0x143606f8adc89eb 0x1ec2288c0df15f5 0x37c508454b81be) (w 0x154606f895c8a9f 0xa5216dc0df05b5 0x37c0af429581be 0x6a606f81a882bf))))) (q (q (q (q (w 0x31a00ac0df0029 0x37c0a540c781be 0x52e0dd84fa81bf 0x17443738a4d0781) (w 0x126c21089cc8377 0x1ea22aec71d01e6 0x200a2b7c25d04be 0xa4516458f80e2)) (q (w 0x11cc30345bb8e22 0x17e420d83868bab 0x96414e8564870f 0x17541c345e584b6) (w 0x184619785fa870f 0x126c2ea81cf107d 0x1b5c21a872e8bab 0xe1c2ea862b807e))) (q (q (w 0x175614e8592870f 0x18c61c683f90b91 0x18c22b7c4710add 0x1784302860703de) (w 0x18d612483870c06 0x17fc31a80d10bc1 0x18f641b829e8c6b 0xbf612e825b05f9)) (q (w 0x22fc2a380c50bfd 0x1b8413c85fb0662 0xac18f83cd053e 0xaac2a8878706e6) (w 0x6a2062c3870c06 0xa720d4c3b91036 0x18f214ec25b04b2 0xc7e15585bb0506)))) (q (q (q (w 0x1c414389030175 0x314044831f0bf6 0xe1c301829d0bf2 0x31631a85930492) (w 0x9bc303891b0bfd 0xa0c2dd89550692 0xe1c301858f0bf6 0x17e2062c0c50bfa)) (q (w 0x164c0628249853a 0x181a062c5650c6a 0x97412d85ff104e 0x96c407429d8bfa) (w 0x18c42c9438784ba 0x163e30385e10842 0x163c42b853f0bf9 0x17841a4856501a2))) (q (q (w 0x141a2c7c6070bfe 0x10dc1d484b305da 0x10141ff85f911c6 0x109c3c38293088e) (w 0xddc1988389052e 0xa4e18889510136 0x17f414987d10b91 0x181c387854710ae)) (q (w 0x1a643ce83308527 0x159214bc3110556 0x17f41be8a9901a2 0xa4c20f85f9052e) (w 0x17842c7870f0a8e 0x19a2149c6070bfe 0x215c2fe83898622 0xa4c30183bb0832)))))) (q (q (q (q (q (w 0xea630385ff0c02 0x18421ffc4191565 0x181c0f7856f0752 0x178456986050bfe) (w 0x316062825d04b2 0xcbe12e8259065d 0xbf62b2848305f9 0x1fc21d4c4710c0d)) (q (w 0x152a223c2ab0622 0x120e1dc85bb0916 0x181a245c03f0671 0x7ec1494387870e) (w 0x180413786050a52 0x1f340d4853f0552 0x12a149c5db0bc2 0xae415f85070966))) (q (q (w 0xabc27884dd0012 0x9ec1dd83470bf2 0x16bc34084ff00f2 0x1f342b285ff018a) (w 0xc441b880890bb6 0xe2c04e42938526 0x1e421f844907c2 0xc4406285af0f32)) (q (w 0xcbc30242938526 0xa4c2fd85ff055f 0xae620a84de8527 0xa72197c19502f9) (w 0x248428b42938526 0xf8623a89b6853b 0xea61e083a90525 0x17fa157c2af0bf5)))) (q (q (q (w 0x24ec32e4387870e 0xef41c385fd0556 0x106430184930526 0x10842c9841f0bf2) (w 0xf0606285af0c02 0x2524215828d0139 0x1e1c49d8407081a 0xef41c385fd0556)) (q (w 0x106430184930526 0xf0401484210b26 0xea4300841f0bf2 0xc7c157428d8f9a) (w 0xa342ff82fd0bfa 0xbf62b282490b92 0x3542dd83230dc1 0x17e418f813481ab))) (q (q (w 0xa3406285af0bca 0x168c14943a985fa 0x31409a85ae8783 0xea42f285f90782) (w 0x3443fc43a985fa 0xf062ff85e10aca 0x17f415580d50d31 0xf042fc8029070e)) (q (w 0x16bc17e83a900ca 0x16ba06ac28d018a 0xefc14680c50b4e 0x1594124829301aa) (w 0x97412f88d481ab 0x230c15742498526 0x3142d785ff0492 0x141a06ac0d50b26))))) (q (q (q (q (w 0xb64176802b11ee 0x45c12d825905a6 0x742fc84930bfe 0x3142d780d5051a) (w 0x35400e85f90baa 0x16bc12d82590aca 0xc4c18c40c5818a 0xa9c13640d584ca)) (q (w 0x436086832e8493 0xd2431b830907b9 0x1fac03286b084b3 0xf0c054805b04ea) (w 0x1f3433583b10772 0x3640bb81af0926 0x6040b840a988f6 0x100439d8437006e))) (q (q (w 0x3fc497867f038e 0xd141a3810f063a 0x2a403c85c103ca 0x6bc24980d904b2) (w 0x11ec31b854d026e 0x5dc0a280f30286 0x7f407f40a98f9a 0x153405487bd038f)) (q (w 0x2a623d81770286 0x283c03287191209 0x4c4023844901e6 0x15340878ad5025a) (w 0x8dc39d80ff069e 0x154c05180a5046a 0x26c23d81770152 0x2aec57840a98f9a)))) (q (q (q (w 0x4c407983b9008e 0x3fc14e8517025a 0x8843e6834f0a9a 0x218c45240478aa6) (w 0x145c09980f30776 0x153407f8047053a 0x28c0528235046e 0x11e05487cd0aa6)) (q (w 0x164430b81150949 0x29603b81b48147 0xac41fd82a90695 0x171429d80790fe6) (w 0x4c60f381ef03f6 0x4418b83ef07c5 0x4ce42282891056 0xd2441580750871))) (q (q (w 0x23341d1423788e2 0x3cc3b186290c36 0x374009800b00ea 0x26c30b849700ca) (w 0x11c423d85910af2 0x96e3d2893a84b3 0xaac1a1830b053d 0x13bc44c861b050a)) (q (w 0x15e412c825b01e6 0xd242c884970136 0x11ec30b84710b8a 0x1af212cc237077a) (w 0x124c24b81b3026e 0x964465861b0b22 0x8dc33081050692 0x11c42bc84710b8a))))))) (q (q (q (q (q (q (w 0x185c0a281b2846f 0x17dc06483a284b7 0x154431485790c36 0x8dc032800b00ea) (w 0x125c12c825b01e6 0x185c23885c50b22 0x7fc21c400b88f6 0x1d0c154834b01fe)) (q (w 0xd1418587f304da 0x185c03c83a5108a 0xd24005859108e2 0x28c0b0423788f6) (w 0x2a42ad85790186 0x186c11b80a38112 0x125c005801d0bee 0x28a005c4710b22))) (q (q (w 0x186c2fb8591092e 0xf7a051c471003a 0x4c452140a98286 0x185c23885f708f6) (w 0x43c27140c38b22 0x100c3a8821c821f 0x1d4c1018127086e 0xaa413683ab0d92)) (q (w 0x30c00e80790bee 0x11c423d8617092e 0x4c605185910e86 0x2c1bb8a990c8d) (w 0x2a4087416188e2 0x1f6c1b8410f83c6 0x5841b942038616 0x1e408782030262)))) (q (q (q (w 0x28c2c8861708f6 0x164407c8616821f 0x49c162874a81f3 0x3e40a180ff05f6) (w 0x185c3a1887503ae 0x4c623d83730b22 0x7840f180a901f1 0x2a62c886170262)) (q (w 0x80c25c86c905fd 0x3fc17d8127086e 0x100c1fd87430a22 0x2a415485910286) (w 0x28c00e810f00f2 0x94a054c61708f6 0x17dc24b80a90d8a 0x11c408780c30146))) (q (q (w 0x15e423885f7049e 0x2b0c2fb40a388e2 0xdc3148471092e 0x19406e80f30af2) (w 0xeac33983450c36 0x1a0c185826d04fe 0x185c2388497108a 0x15e2054c47b0b22)) (q (w 0x22404d855b048e 0x30e2c8847108f6 0x2a413786290366 0x164423880a30b8a) (w 0x11ec26786168153 0x32c54c40a98152 0xdcc1bb800b0c8e 0xc2c13683ab0c52))))) (q (q (q (q (w 0x11c42bc847b06ea 0x2114185826c81f3 0x30c29d826f0756 0x11ec05185c501f2) (w 0x125c0ba40c388e2 0x4dc54b80f98926 0x1644054814501e6 0x43e23884970c2e)) (q (w 0x41433082890b39 0x3cc005810f0202 0x185c2c88497028a 0x17142fb81ef0152) (w 0x2e52184710146 0x2c30d8285053d 0x2e23880c304d2 0x40408283e50cc1))) (q (q (w 0x124c16c827101f2 0xa8409b80a30b8a 0x5140798037080a 0x186c24b85910152) (w 0x185c23d800b0556 0x2e238857908e2 0x3fa051c09d06e5 0x51456a892511c6)) (q (w 0x30e1d5826c8153 0x28ba07cc2ab084d 0x16da087c341064a 0xde442a41279046) (w 0x11fa098c0c506f6 0x61c50741618ca2 0x1fec0b781810096 0xafc50b8493092e)))) (q (q (q (w 0x1fc2298841017a 0xedc27d84130396 0x50c07f81ad0de6 0x20b424b80f30dba) (w 0x1d9c24e844d0692 0x54c08980070202 0x20ac1e582bd026e 0xa241a383110772)) (q (w 0x1b6455187f68097 0xc1c42f407f8f9a 0x104c229807f017a 0x1c188804b0d6a) (w 0xf2c2268153068e 0x1d9c4168349093a 0x12e1dc882b0512 0x1fe2f489350bcd))) (q (q (w 0x279a079c0650675 0x1cc33584490772 0x5be03884c28227 0x27120e5c7cd157d) (w 0x196c4e241d7953e 0x8de3e687ac8407 0x2a2127c7cd0c9d 0x22fc26a802b0112)) (q (w 0x74e3e681d28153 0x54a129c3490f11 0x96602580110512 0x154212dc3771599) (w 0xb2c199425d882e 0x9a63e6876884bf 0x5ca05ac7cd0169 0x1f340ba41738f9a)))))) (q (q (q (q (q (w 0x95e3e6825682eb 0x2ea05cc7cd0171 0x1f340ea40bb8f9a 0x7463e681d083ab) (w 0x1f5a13ac7cd075d 0x31425342898f9a 0x60628000851b 0x134a130c0c504c1)) (q (w 0x3142634293818a 0xabe06284d6853f 0x128215ec0c5096d 0x1f343f142bf818a) (w 0xb2e3e687b6858b 0x223a169c0c511b5 0x3141f442fb8f9a 0xbfe3e683a085fb))) (q (q (w 0xf12183c7cd0991 0x3144254309818a 0xc5e062868e8627 0x1f1a0dec0c50379) (w 0x1f343b243198f9a 0xc96062848c863b 0x1ff202bc0c500ad 0x1f340f9432f8f9a)) (q (w 0x5463e6815083e7 0xe321a1c7cd0f4d 0x1f3455c434b8f9a 0xdd63e68614869f) (w 0xbaa1c3c7cd0d25 0x1f3432c42eb818a 0xe863e686be871b 0x7621d1c7cd13a9)))) (q (q (q (w 0x1f3406641d9818a 0x31606289dc819b 0x5621d2c7cd0dfd 0x1f3407341598f9a) (w 0x99e3e6826681cf 0xffa1d4c7cd0e61 0x1f344eb43af8f9a 0x11e02385ec876f)) (q (w 0xcba1e0c0890169 0x267c4e240cf819e 0x143c1a1856c8787 0xf7e23989c4878b) (w 0xdd21f1c9ff1389 0xd3c2b943e5933e 0xfee12189c487d3 0xffe35a89fd133d))) (q (q (w 0x13fa200c31106e1 0x2da201c3bb0812 0x102601b84058112 0x182403c807315c5) (w 0x10262ef80d90812 0x17cc04d85c10225 0x13340a181550776 0x15340fe81ff028e)) (q (w 0x324435853b008e 0x1ad2064c5f7035e 0x4fc01041138812 0x145c1dd81af0226) (w 0x1bea010c5df0af2 0x20c46189c5026a 0x291c06c4113835e 0x70c26681290892))))) (q (q (q (q (w 0x8408986b50292 0xe1a010c5df0af2 0x884044877f0056 0x51410c86ad053a) (w 0x177c0d784090d6a 0x15342bc802103ce 0x3242bc4021840a 0x2243a640218042)) (q (w 0x45c01e88f68193 0x51e01580b68227 0x23da0a4c7071389 0x1e419c41558072) (w 0xdec21e88328387 0x98405381a7012e 0x12bc25884c5057e 0x14418d805d095a))) (q (q (w 0x32c03e807b0522 0x1ddc251846f0372 0x117a028c35700ce 0x68c42f405d8772) (w 0x1f633a86b480f7 0x217c03d8a590846 0x15e406885f6814f 0x69e238843a8197)) (q (w 0x6e62dd86f30529 0x1a7a130c423046d 0x24cc12b429188aa 0x6943bc429d8bc6) (w 0x286c3ad8524857f 0x4f4235431b8bba 0x95c2f1413d84ae 0x179c04c85c68673)))) (q (q (q (w 0x102653889c4870f 0x104e03a80190389 0x2712213c10503a9 0x2c4e244398106) (w 0x113603a8828887b 0x18e0318a7f0681 0x16ea229c38f1389 0x9b206dc33b01b6)) (q (w 0x9bc2c3427d84fa 0xc4443f826e88ab 0x12c0b0445f8b0e 0x3fc13f873e82c3) (w 0x96013802504da 0x285442f80bd0545 0x204030802484ff 0x217c00c8413010a))) (q (q (w 0x2f413f8a1500ea 0x1d400c8062804b 0x2f401280bf0182 0x18e52d863e804b) (w 0x1a2c22682010159 0x1cdc0cd80ff00be 0x2f400c804f00ea 0x217c435826f004e)) (q (w 0xec4558031004a 0x9c05e80190092 0x9442f886b04de 0x6450a4025942a) (w 0x4b427a402790be 0x12e2018c17d02fe 0x9405e808100c2 0x1d442f886b004e)))))))) (q (q (q (q (q (q (q (w 0xd6425c4027942a 0x9450a802710be 0x9e4e882de804b 0x1ad2024c0cb0c8d) (w 0x65c35a404f94d2 0x20613b826c80c3 0x2b61a28337068d 0x1ad205fc1910d69)) (q (w 0x2a435a40c1827e 0x32e39d89c48153 0x18ea096c9370bd1 0x121c357413f87f2) (w 0x5f64e281fb0596 0x6461dc86a703e5 0x20a0cdc34b0d69 0xd2c2b041f392de))) (q (q (w 0x9fe16680b88403 0x33635a80cd0e29 0xa8e0f683b70171 0xbfa166c6210df5) (w 0x93401142df8056 0x93601584048047 0xbfe2d8868d0a01 0x1c42e6827f0b95)) (q (w 0x97e12f890c84ff 0x18ea0ffc1ff12d9 0x5744e243378a5a 0x197c20c86648697) (w 0x104e20c85be876f 0x1a7a100c52d0401 0xd8c566444d8062 0x123620f85bc86c7)))) (q (q (q (w 0xbfa204ca4d0811 0x14b435542ff8dda 0x125e54f86cd0b2a 0x158c24ec2290ead) (w 0x1c402a85b08943 0xccc138830680ab 0x39e25f80e6860f 0xcce1da800109c1)) (q (w 0x11321aec35d0c15 0x1cf21dac1170522 0x9c4e2444d8772 0x170c196866c804f) (w 0x1943af44a38bea 0x33c03281b4894b 0x19d4067c1170a06 0x1bdc16444a78ba2))) (q (q (w 0x129a256c4930c8a 0x12be21186b50d9e 0x12bc03281470769 0x108c35a84a70132) (w 0x29c44f682c8894f 0x8c41aa813c895f 0xdf4248846d045e 0x17744cc85df08ae)) (q (w 0xf442e8857d0b8e 0x47c073413d8926 0x89411182570ede 0x17140d281ef0c3a) (w 0xb241be858b0cae 0x39e04c84230926 0x39c323832d0b6d 0xdf416440e78132))))) (q (q (q (q (w 0x39c2f485f70593 0x129c09e8099095a 0x39e135849307a2 0xacc43289a3038d) (w 0xb3c05d413d832e 0x4f42cc807106d6 0x285448583050132 0x39c012805b10be)) (q (w 0x9ac21186b50926 0x8a425286ce8177 0x71e04c84a281cf 0x113435580e70df5) (w 0x16a167c6b5001a 0x16ac12c85d104fe 0x2ec167841b0bb2 0x9fe163826b0846))) (q (q (w 0x124c2db82c90b89 0xdae42c853a8593 0x194038804b00b5 0x12ba025c099016a) (w 0x12c20d8493058e 0xb3c13f80990592 0xb1c13584230176 0x52c50080868097)) (q (w 0xfc407f801500be 0xee44a480d50a6e 0x9405e8a151526 0x2ec025885f10d6) (w 0x9ac21186b50836 0x18e41d0852e8097 0x14bc0fd83f8810f 0x18e42e7863b06fe)))) (q (q (q (w 0x2ec19b85b48177 0x16d205dc6390b9e 0x113206ac22904d2 0x179c55082410176) (w 0x9ac21186b50096 0x14b430d404b858e 0x178c2e586190b62 0x2960528a188177)) (q (w 0x52e0158a6d04cd 0x2312133c34d1015 0x16dc122802b161a 0xc1404c826702de) (w 0x39c30e85b082df 0x23ec30d80cd0452 0x2bf2066c5e30b96 0x9fe2dd82678692))) (q (q (w 0x1744164c5cd1045 0x3342ef827f059f 0x1ad219bc04b049e 0x19b41d0c11d01ce) (w 0x110405b44a58bea 0xa44266444185f2 0x1c04073839100f2 0x23a148c283022e)) (q (w 0xa4435a811d0882 0x1fa208ec2830132 0x1fc180829180f2 0x26423d811d0bee) (w 0xed422086b4823b 0x130c0158065118a 0x2641a6824513b6 0xe843234245860a)))))) (q (q (q (q (q (w 0x47402d82450bd2 0xe84333411d88f6 0x10cc1a842458be2 0x91424d81170daa) (w 0xcdc252811d077e 0x476025824f019a 0xd6413783cd119d 0x149a1acc53b06a3)) (q (w 0xafc1ac832d06a2 0xafe2dd82830b1a 0x17da0b7c16f00b5 0x4041f3869511b2) (w 0xefc0d2871b117a 0x16ec15f83490b1a 0xcdc04c81c702de 0x11ec12780cd023a))) (q (q (w 0x234c02d40cd8096 0x178c1d0861a8203 0x47602585cb0176 0x177a0e3c3b90b4d) (w 0x177a13fc11d04fe 0x9fe13f82bf859e 0x4ea047c283011d 0x1fa4032874d0da6)) (q (w 0x23c17c83cd061a 0x1aec2f4413b8132 0x23c09d82f90a0a 0x4740e38a770d6a) (w 0x225a09dc27f019a 0xbbc09882bd01de 0x2a64486837906f6 0x35c323846d08de)))) (q (q (q (w 0x39c28d86570cda 0x44c063800d03ce 0x39e02d83d102ca 0x39c122849b0b2d) (w 0x4740e3827f0276 0x99c2ef40e7819a 0x1d341fc864681df 0xc3425e87e900ca)) (q (w 0x23c17883cd04de 0x1d32047c0990b76 0x17a403f830108b2 0x3bc04785f70132) (w 0x47436e80cd0b76 0x234c2e1407f81ce 0x14b43768126811f 0xc5404c894f011e))) (q (q (w 0x1fc15f80e700b6 0x8a445d877280ff 0x18ec2e78229010e 0x22f2047c07f0bce) (w 0x173a04cc5bb04a6 0x23c2da81ef027e 0x1fe03f85e70c72 0x1fc025807b14b1)) (q (w 0x1fe0cb82508097 0x1732047c1170369 0xcea066c3490b76 0x16ec02d40e780f2) (w 0x1ad2077c349069a 0x1bbc24a411386fe 0x51c06d411d8b32 0xba41c281f0824f))))) (q (q (q (q (w 0x55406785ca8263 0x174421186b5022e 0x33e2c889c50b96 0x25c421980130e05) (w 0x186a009c117011e 0x108c09dc50911da 0x16444e280130d6a 0x2372009c8eb019e)) (q (w 0x183c35a82fb051a 0x2dc04a80910b02 0x186430d87df02d6 0x33c00986b50846) (w 0x7c2009c591138a 0x3162368355018a 0x12441f6831309c9 0x95c0c580c50cfa))) (q (q (w 0x177c22b846d06aa 0x15f42e983d10b22 0xbb44cc85ab0bba 0x4c28185d10b96) (w 0x246048828c818b 0x19b4368847d0045 0xf62067c6530b86 0x1b4083828d012a)) (q (w 0x7bc0c4818b0fa6 0x162c32b851b034a 0x1b623e83d10b8a 0xcbc032882b05fd) (w 0x26a400986c70a02 0x31454a80cf00da 0x242036c3f70026 0x271419684bb012a)))) (q (q (q (w 0x1b42c085b10c36 0x11f400983f707a2 0x14b42db406d818a 0x25632280918c8e) (w 0x4ec067c47d0875 0x4c062809500da 0x634091846a80db 0x8bc2be85d30082)) (q (w 0x1dcc21185df0462 0x177c22b8a8902b2 0x172c2ee85ab1332 0x8a062c06d0026) (w 0x1f7c368847d07ee 0x10ec2e1866d0ca6 0x123a083c47d0c32 0xfe4090818d029e))) (q (q (w 0x8a422b82fb0fbe 0x11f42dc857b0b8a 0x63408f876e8243 0x7bc02082250446) (w 0x8f413486570b16 0x33c09081ef0da2 0x1b402080c5020e 0x25400980bb0026)) (q (w 0x14aa009c013018a 0x16a020c1fb06fe 0x1b630c834d014a 0x2b3424283130249) (w 0x113435a843b072a 0x177c2ee85d307a2 0x2961d18acc812b 0x6a402d85cd0129))))))) (q (q (q (q (w 0x2562e880130096 0x19b435a84770875 0x6f405b40c5889a 0x41e01b81f51142) (w 0x162c08387cb016d 0x10ec56d8477040e 0x31422686b5006e 0x1ad204ac013012a)) (q (w 0x76445040c5889a 0x1141364107936a 0x46c0a984d10012 0xee41e5870f0a92) (w 0x7d4295810700ca 0xd3411481e703f6 0x183c2c086190c36 0x16c1fc8933018a))) (q (q (w 0x12c40d81a90c36 0x25430685cb0772 0x22432140098026 0x1ad415585190686) (w 0x70416f85388027 0x18ac00982f9122e 0x2302009c31f00b6 0x2561a680459516)) (q (w 0x28a062c31f00b6 0x28e2e8822912d2 0x230404482f90789 0x18ac35a80a3089e) (w 0x4c11d80c50c8e 0x4e004804b0556 0x39c1ad824d08cd 0x28e0dc85bb0506)))) (q (q (q (w 0x128a062c24d0b49 0xe5c2ac844f0112 0x191418f805b00e2 0x8ec00985dd0b86) (w 0x39e004804b0556 0x16c083c8a70339 0xaac06685ab063e 0x1714453844e8237)) (q (w 0x171208fc2290466 0x47e08f84e704d2 0xdca090c2ab10f9 0x16c08f8377018a) (w 0x4c08d8121063e 0x2402582ab0476 0x125402d40c581ce 0x17442db86ef063e))) (w 0x4c0258009018a 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224852409729034),(1,1277980),(2,932347938948333688),(4,71032915225965300008878111),(5,14429413491),(6,127005874454574),(9,71032915135854274798682143),(10,1058472920119418994),(11,13893034017),(13,7859263322892843270280),(14,13893034107),(16,102816619135090),(17,20273059675297900876215268911184486446),(18,1761313),(19,119859250577441),(20,14161666199),(23,7600878292668978028559),(24,833264898855452814),(32,4178636947361671421589261390454841),(33,15704973435),(34,8670956116767847153696),(35,842273747042017394),(36,1015841),(37,127008224264223),(39,113810863169582),(40,164713282907300581937537245383196120678425),(42,4766908536861892264854642502131735),(43,4206118886174890352650),(45,1753174),(46,8671010161618616500338),(48,11879456814),(49,15435874337),(53,117659959230487),(54,510087517988444745259331297358),(61,15503843361),(62,15503335470),(63,13892968593),(64,968390482010407111),(65,15704932475),(67,8043465012763110637600),(69,1040432126954569774),(70,14430101649),(71,8523233532201562980467),(72,6715159831166109311008),(74,71032472508575398627041312),(76,8523413693780991090744),(81,581901642010853766053830590495),(82,309522188754847181406588043296),(83,15503056929),(84,71031291376486438624559135),(85,544755279439118144216222564496),(86,968387732626915470),(88,119856968876056),(89,128655343599680),(90,17594266632214),(91,17594266632206),(92,17594266599438),(93,927843790034157600),(95,11879686190),(96,102815948431406),(97,118211728736409),(99,1040432681274695794),(100,698111270704111638),(101,14630633502),(102,1040445325859037242),(103,63227220680751),(105,927827290380312637),(106,539796867865449268948152836128),(107,14362312793),(108,102816619053134),(109,1040449725315358862),(110,129205167054999),(111,1058472920723693682),(113,98410049232918),(114,972895730905170071),(116,83567246254110),(117,292766964282286097),(119,1040445321497026649),(120,14905419600110310195234),(121,1040449725315268631),(123,968376186748395635),(124,8670956121173276180594),(125,981902930159788147),(126,13893034094),(127,12081004712),(128,7895616323553063075871),(131,542278791539951814078447747103),(134,127005338443918),(135,995413729242972310),(137,837770146273452078),(142,55010367975995977589071903),(147,69823399115025767599431706),(150,100065759617088),(151,15705260142),(152,563003285037490208),(153,8523368657784650957003),(154,117661637238967),(158,1040432130981830801),(160,1058442131310518414),(164,126457662619678),(165,70729798291310713654992911),(166,986354846498824281),(168,544992183451983894),(169,1058472919313989746),(170,11745411217),(171,842273747243212914),(172,12483190894),(174,128658296397920),(175,6899875013318788890747),(176,1040449721489907826),(177,1058448728380383377),(179,37783138157505163148353567),(183,35561047796681506497961292023223025695),(184,4058499894839557218318),(185,495422350444249102),(186,495421800352890894),(187,128657491681403),(189,1017933926738837618),(190,37783396470472290584764441),(199,128653062004760),(200,4766938221730504733202942062174230),(205,8670811923511693918240),(209,15503843473),(211,68727194902575),(212,1058472920723677298),(213,100617462112370),(214,102816485367922),(215,102816619585650),(216,113811735240751),(217,842273197286178931),(219,2312442301262406305528384630046738),(221,128655343599712),(222,1751932692922097691),(223,128656685883470),(224,1058466322915647630),(225,118211393020046),(226,7969808679346279465096),(228,16443408573),(229,8188125263),(232,30790016974886),(233,30790016974870),(234,30790016876566),(235,128656685875264),(236,14351832620417891426326),(237,128655343706176),(239,963836848429137976),(248,53332488618016),(249,8633630217082751082527),(251,8634058069495463477280),(255,6826119564971933376632),(256,4766799573655288700511583962660894),(257,128658297176186),(261,15704375326),(262,1712192),(263,36876480542149558088843290),(264,8486430115491096485970),(275,292766415130460189),(278,562982392370028573),(283,8389509211),(286,544971292731113504),(287,124258908258418),(288,14630469665),(289,12483256350),(291,247715023881977881),(292,1058462474557808840),(293,517946946456272922),(295,14630674542),(296,113811266068625),(298,247715573772001294),(299,35737886392352),(300,129208120172658),(301,995362044612632608),(302,581898014790398278840720031775),(303,299615040777621047386105446422),(304,68725584289839),(308,544971293066715168),(309,14631256174),(310,14228750536),(311,119311441690777),(313,436896997912944662),(314,8389550190),(317,118211594543287),(318,1040449725651321031),(324,391830761847865369),(325,117661637206080),(328,1040449725517127863),(329,1824012830304206920),(330,1058466323519627468),(331,8670956121173276205170),(332,66528306159680),(333,1058466323385409711),(334,927841584031334432),(335,1747451636638908488),(337,274842335795276693636498268182),(342,113811266068649),(343,1837523629186318408),(344,118211191816345),(345,1040432130579177617),(346,981897974303539232),(348,129206173687981),(349,8486466144839414702112),(353,128655343222831),(354,355801964828901393),(356,64684394101181366642622496),(357,544988885588344857),(358,70729761339241133377019936),(360,70729761059982769893138454),(361,1824007879146070043),(362,117651435413527),(363,129202213765184),(364,495439394686681102),(365,71032472535644281364398194),(373,123315045737123898165157920),(377,119856968982552),(381,563016478237302816),(382,299613227610234533879222730786),(387,69823804407430751279570966),(388,4021867635813772754988),(391,120410819158130),(392,120410953375858),(395,14351814606019314769930),(396,7718395951),(397,6862873406341497962551),(398,436899193714614294),(399,1058472920723677391),(400,1103511116020621519),(401,14832836817),(402,2535603292888804364758900198219848),(403,115456841883737),(404,977391082450165909),(405,15704481888),(408,121510733349021),(409,4206335084794386464778),(410,47834259308566),(412,927784407950295072),(414,986403230916870298),(415,986402131404865678),(417,211686776753045521),(421,128658296488032),(423,8389484591),(428,71032398757675186586091544),(430,119860592861262),(431,963800558974787610),(432,4612231017210728603704),(433,37178933502114882306441243),(434,4501419935184466886730),(435,549489738181656602),(436,53332220182560),(437,5608368675000215134234),(442,15704416366),(448,544998782736465950),(451,981886977643372571),(452,124259512541298),(454,71333006696401531641987104),(455,15436046432),(456,129204361732262),(457,7600761199081552535584),(458,544988886527975456),(459,436881601528569878),(460,62871780089971773629202519),(461,1035947767908458528),(462,981863888972939280),(463,3800421135787424604191),(466,126457662619695),(467,126457662619712),(468,8634004035096497815608),(469,14430052505),(470,292751570045681678),(471,8389484647),(473,134704470073458),(475,128658296471663),(476,129208120270962),(477,15705358563),(478,15436898419),(479,15705333875),(480,85214298890262),(481,128658296487983),(483,37178785752499914044407826),(484,8523382168583801094294),(485,1058472920589369458),(486,14228791503),(487,842273747646120104),(489,134154512908402),(490,124257364795506),(491,1022373744959938598),(494,14362542169),(495,8389509227),(496,68726859456559),(497,15704997998),(498,128658296430639),(500,128651249442846),(505,8486430117692468551751),(506,128108541313192),(508,562985691509096480),(509,12483149854),(510,1099002567986659442),(511,69521573542564624594223215),(512,990912328974418034),(513,8634098661821265633394),(514,85214298890254),(516,128656686399584),(520,127008761372873),(521,1053942375812751414),(523,644062579161038879),(530,134705409843314),(531,463901551636111382),(532,129208119345182),(536,1017933926604423282),(540,15704932462),(541,8187928623),(542,14429347950),(543,986406526230118514),(545,563016481592983602),(546,100617059180686),(547,1058466323385409650),(548,842273746773524594),(549,391843957598109727),(551,986399382491603098),(552,1058473471284658290),(553,15435939936),(554,8080642290365123182706),(558,113811735838895),(559,8744743097464490475634),(560,8117553798412569755763),(561,16443408564),(562,995364245313847356),(563,8670956116774760267930),(572,8634112118189757825074),(573,14630740083),(575,15705260155),(577,1058472920455176306),(581,118211392954518),(582,1035927977303072822),(586,4243142982560129671199),(587,70729761343783769694134304),(588,6936818041063652671602),(589,11677851755),(590,6715177828521785688094),(591,127558852731055),(592,819723855617851422),(596,14315123789751604543522),(597,15089887040847405711394),(601,12081045649),(602,128651115110431),(604,14228791441),(606,12215058489),(608,129207784562893),(613,15704481912),(614,98967590600828),(615,129207314784426),(616,127008761258150),(618,391843406298734618),(620,1053955569952170071),(621,414381198463688735),(625,8080516178031825715357),(627,563016481593065532),(628,8338914727845095194738),(629,36573806509518714615291935),(630,983073),(633,8670956117324985655441),(635,8375664079363223412878),(636,128655343722619),(645,1017933376915914866),(646,6899906540717217235110),(656,4501523500381562552346),(657,100065759207481),(662,4612230989720387510304),(667,129208187412594),(672,986406528108871734),(678,102816686727282),(679,12081045679),(680,1058466322848104590),(682,1098993770350174322),(683,8670956121171934175346),(686,95665162936350),(698,8670816494190054449266),(705,3579078210303484485654),(707,986407080079573106),(712,12483256435),(714,1053955574717079606),(715,7382720571),(716,12214255649),(717,8188125231),(719,127008761307311),(720,113257550340174),(723,127008761307319),(724,8188157999),(729,1053968771004096598),(733,127008090284239),(742,117660227149882),(749,990912328974811250),(758,842273747041992818),(772,842273745968218226),(779,15704481907),(782,517946946456313882),(783,7382851643),(784,833234654902837280),(785,1058460275534569614),(786,569518309140589345071086034976),(787,129207784399021),(788,83571139043352),(789,15503843503),(790,247715573772009494),(795,109413957820530),(801,986405979695562867),(813,128658297176175),(817,968391028141899890),(823,100063678767134),(827,3800470679781707800623),(828,4058747620858488348719),(829,126454038577241),(832,120410952818802),(833,14497276047),(836,66499000662499239999717418),(837,55315034689386229911437448),(842,544971292731129894),(844,1058466873409683663),(845,8188158031),(847,1040432681274695830),(849,8670987648019868377263),(850,8634062633025789968498),(852,101167352111254),(853,1053955574985515066),(857,128107668250740),(858,1425454),(859,79173159346191),(864,113812741693455),(865,127558852591791),(866,765697708895248445),(867,119309226369078),(869,121510598287392),(870,128656685858927),(872,4612122903329330626591),(874,1044962122311065775),(877,292766965087731744),(879,66499000149073489048109087),(881,65288746582760457151651976),(884,118761685901495),(885,1040432131183337622),(886,117659958714422),(887,12214599737),(888,127008761372879),(890,121510061416480),(891,14630715485),(893,128656685891695),(894,8670960626971792859293),(896,127006881996969),(898,837769594034380858),(900,128656685785118),(901,927841582420713487),(902,8486484158688973414439),(903,563003285641371677),(905,113257147269167),(908,292759816382890001),(913,963800558974787598),(914,119856968237086),(915,128650310320175),(916,128654538301536),(917,8523368653936024666248),(918,563016481593032760),(919,127007553347726),(921,120406858686539),(922,127008761061542),(923,7674624745370176069768),(924,12416630957),(925,14630739998),(926,15503999151),(928,95665699774511),(929,102816753819802),(930,7852679198),(932,128649974456375),(938,83567246254135),(942,4612235521360111607837),(947,15503999119),(949,128651048255535),(953,35738154893344),(954,1035927976296177703),(957,13893181582),(963,1058466323049865370),(967,460569009612024922585177374778),(968,972895730905194646),(970,851283145722814619),(973,1040432681274720431),(976,118211594494102),(977,118211594543254),(985,13960339658),(986,66499000698512643587309599),(990,12282306713),(991,8188182592),(992,563003285842771994),(999,4538335941879778246681),(1007,562985691509030944),(1010,517946396499173398),(1012,1040449725517127830),(1014,67077591801903),(1020,355810211233259542),(1024,113256140496911),(1027,436899197540114461),(1030,11812593815),(1032,96218677125262),(1034,309521886523473348041890078779),(1035,4612235521360850067547),(1037,129207784661197),(1041,563003285842886688),(1042,8389509179),(1046,127008761372847),(1049,4501442453732627988506),(1050,950316152130297935),(1054,12483256416),(1057,120410483581133),(1058,14497276114),(1059,1040450275608232111),(1060,128655075270710),(1069,12550791341),(1071,1179681),(1072,126457662529583),(1076,3210089283434741751825),(1077,1277985),(1078,1058466873409683661),(1081,391843957598208031),(1083,102266796204086),(1085,4538444013425616412704),(1086,127007486197935),(1088,127005942538393),(1091,119858982248502),(1092,549499634188820511),(1093,116004383023126),(1094,8043600154838469697559),(1097,463918595878543382),(1098,981897974974750798),(1109,14430126223),(1112,1022384193407967282),(1113,53199119357155448965939336),(1114,824258249557745814),(1118,1044962122311327951),(1119,391843406298734606),(1120,129207314809039),(1121,118209782366383),(1122,515045623493308057539496787994),(1124,127007485730897),(1128,14564376781),(1134,122105197422654854925770786),(1137,102816485294234),(1145,109413152407694),(1147,96218408689806),(1148,11812593834),(1150,113253993013263),(1155,126458467934310),(1156,98967590600734),(1157,12482723873),(1158,544988887064903712),(1160,127001244287006),(1162,981897978128367646),(1167,102816753819818),(1168,8375664084311025746090),(1171,2914833287466285522969),(1172,8523382168583667310797),(1174,981886981669912590),(1176,1053962723422486682),(1177,113261912113209),(1186,96768768680081),(1187,127001982623774),(1189,98967925956638),(1190,463919145969926223),(1191,6715173337014974275610),(1193,119853277749278),(1194,129206509478086),(1195,4058576456583313965070),(1199,927820696397815889),(1202,2914878323462559227926),(1203,128658296504431),(1205,114363102257303),(1214,124806650757288),(1217,819723859510845494),(1226,12214280222),(1228,102266795671609),(1229,927840490828922958),(1230,8486430115490425069607),(1231,128658296397871),(1232,7718420544),(1234,126457662529632),(1235,963872585039691799),(1238,98967590600800),(1240,126457662636143),(1242,35738154827808),(1243,8188182575),(1245,128656685785135),(1250,999534),(1253,1053968769125048378),(1255,292766414593589278),(1257,436884901741330463),(1260,33551270455421024510140431),(1261,4612231007314721300512),(1265,4464548950739385712671),(1268,927841584031473721),(1271,963836847220981792),(1272,102262836715584),(1275,4464575989931483717654),(1276,128655343706232),(1277,927843781712404495),(1278,8670987648569691291822),(1279,15704998011),(1281,1053944579600900150),(1282,981886981669904411),(1284,15704481822),(1287,119856432111632),(1290,1245217),(1291,14630740064),(1296,927827291655610446),(1299,126457662603375),(1308,117655999504470),(1310,1053968767111782428),(1311,1053968771272532058),(1313,8255373427),(1316,113262180917326),(1320,100615582834774),(1323,119859250683968),(1324,13825064993),(1326,8254914619),(1327,128658296397888),(1329,100617059385513),(1330,1035941176476033082),(1331,927843786074480655),(1335,126457662529600),(1336,128656685785184),(1337,7489873533320495882254),(1339,1053956124741918895),(1345,1058472920723611790),(1347,7674638264415596781713),(1349,114905475383328),(1353,15704342561),(1356,53332488683552),(1359,128656685785152),(1362,1035947774887977050),(1367,121502545149984),(1368,7563957791726800871560),(1378,102264782938136),(1382,544988887400505376),(1387,292764215704543257),(1388,842273747780182166),(1392,102264246067216),(1399,7382499387),(1401,128656685875247),(1402,1062978719843836079),(1408,12483149888),(1409,126453434671168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f2062cacd00b5 0x2400983b90b3e 0x10ec2f140098096 0x1042073c9f10027) (w 0x8b42a283311162 0x6944f885f708ae 0x30a08dc5c70b5a 0xc2c3448137099e)) (q (w 0x17d4025811b06de 0x30e2e385ad034a 0x41e02d834d020d 0x22c2d6812d0186) (w 0x17a42fa804b01ce 0x9bc09940c38012 0x1c412f89c481cf 0x4b4073805b069a))) (q (q (w 0xaa4009808b0b5a 0x17d402589f10186 0x22e00485e30bd2 0x1352009c4770025) (w 0x4c41c1829f037a 0x16b402a8273159a 0x17dc02d8013001a 0x15fc025808b0352)) (q (w 0x17a42fa85c70bd6 0x2712009c0090bc6 0x28c145405593e2 0x22e004804b0026) (w 0xd6c2338089024d 0x4b408385bb0506 0x17a42fa808b0b5a 0x12c00982ab0012)))) (q (q (q (w 0xee443e89fc8013 0x12c00982ab0012 0x4e187805c8013 0x285409e80cf0d69) (w 0x2452c885f1216 0x94485805b023a 0x230202ec00901a2 0xbdc16e408b85f2)) (q (w 0x6400d40a384f2 0xcc434c84610052 0x12c02e82ab0146 0x21ac50a8025017a) (w 0x22ca00dc00910be 0xacc37189ad0966 0x1761dc87670032 0x12e4051c2810e55))) (q (q (w 0x206c02e801304da 0x12c00c83b901be 0x217c4358a15017a 0x4e00d800901a2) (w 0x4c2e380a715dd 0x4e1ba80098012 0xd3434f8a510a69 0x11ac23481e703f6)) (q (w 0xefc36a83e70836 0x1b4234401b88ae 0xf9c37d84570036 0x1b341df86d5022e) (w 0x1bea00dc9bb0d6a 0x6c2ca81ef0da2 0x4c3668a710d56 0xd4c175401b8012))))) (q (q (q (q (w 0x1760988395055e 0x2430b801b03ad 0x1b61df85a68037 0x16ec36381ef0131) (w 0x62412885188133 0x76425440a78302 0x1c42c48653014e 0x26d42e181e903d6)) (q (w 0x1c43f2866d0452 0x170c24d882d00b6 0x1b41df85dd0cca 0x29e004801b0026) (w 0x3344cc872d0bbd 0x29c004801b00da 0x3362cf849a8187 0x4c03681ef0b7e))) (q (q (w 0x241df801b014e 0xfe424a85c4819f 0x26402d80cf01bf 0x1b41df80a70186) (w 0x126a036c0090036 0x6c0ac809980fe 0x1b40048a9310be 0xefc066801280db)) (q (w 0x1b400485f10036 0x1b344fc89c48027 0x1b344e2401b8012 0x29e188829080db) (w 0x27e453b87410d69 0x30e00d80090cca 0x19436580c90801 0x3262dd83110fd2)))) (q (q (q (w 0x1c41cb40cd8096 0xbd420b82e2819f 0xdc2073c5c304f2 0x1cbc1e6830f0782) (w 0x126c0738331007e 0x1c40678559138a 0x27e42ee80cd00b6 0x12c2e180090cca)) (q (w 0x13b432280c30036 0x1aac1f1401b8026 0x27fc44440c38012 0xb3406340cd8012) (w 0x2406689bb0d6a 0x2420480c30026 0x34420d81ba8187 0x240618a9314b2))) (q (q (w 0x31e00483e28187 0x2406384970df5 0x187c48540c38186 0x2964240869a819b) (w 0x24061890b1526 0x3f453b849a8187 0x232428a40cf8bb2 0x126c35a80eb121a)) (q (w 0x29dc24d86670452 0x16c00480cf01fa 0x30a053c04b014e 0x29dc39440cf81fa) (w 0x4c00480a7019e 0x30c00b80c30036 0xfc545872e814f 0x15042df86ed0936)))))) (q (q (q (q (q (w 0xddc1a686de819f 0x33c064805b159a 0x29c0618009018e 0x33e02580130036) (w 0x29c06780910ba1 0x1ca4066401b8036 0x344549885f00fe 0x6e00480c30036)) (q (w 0x6c00680090585 0x240ed81d6801b 0x17a406480918036 0x29e00d804b0026) (w 0x2e41e6802b0e5d 0x96c3da40c3861e 0x29c02d80710186 0x16b42f485f50026))) (q (q (w 0x12c048801b001a 0x217c04c80c6801b 0x6c2f88091001a 0x272c1ba400d8012) (w 0x6e20985bc8027 0x16a025c0890aa1 0x1043b940918536 0x218435a80f70576)) (q (w 0x10653289b10452 0x8a420f82690b79 0x26c451380410176 0x106006815914ca) (w 0x2663ef818108b9 0x1f7c04c80230b85 0x19b421086b507f2 0x34329865f0bba)))) (q (q (q (w 0x7c2011c3f70b22 0x11b41aa8353064a 0xb2407b899906fa 0x108435a84570ba6) (w 0x10bc22e40a78bae 0x1c1402d40bb9182 0xaac20380bb0536 0x108435a80a70b9e)) (q (w 0xef42ef85d708ae 0x8c1fb8591001a 0x2aa053c04102b2 0x17c1bb82f10442) (w 0x231429d855b0db6 0xa2440380ff1066 0xe440c08195060a 0xfc02d80d702aa))) (q (q (w 0x3dc08a80a108ba 0x17e502863b0b22 0xa842068137041d 0x23428d40a189b6) (w 0xd5414980f10316 0xdec1bc82fd08de 0x88c112823d0142 0x5bc2e281ef0c3a)) (q (w 0x162c21086b500be 0x18ec3308a050cae 0x8c2c8800d077a 0x17e053804102b2) (w 0x18cc04384210225 0x8a407d805b13b6 0x21c40a80d4810f 0x8c2c8800d00be))))) (q (q (q (q (w 0x17e053804102b2 0x21e0f780df0121 0x17144c18229091d 0x101c20780bb010e) (w 0x29c02f83ff0556 0x164400683bd0046 0x1bba011c1590082 0x108435a83f90132)) (q (w 0x8c2e8863f0c8e 0x8e006804102b2 0x34011896706e9 0x8c1db83748083) (w 0x29dc35a405f801a 0x2714043c65b133e 0x286296801a8123 0x10402f8091138a))) (q (q (w 0x3401180130b22 0x17da011c0550027 0x2c0c2a840418026 0x297c5378089070e) (w 0x156009800d0046 0x2a6415b828f0611 0x8ac181881703e2 0x16b40d2824b06ce)) (q (w 0xdf44ed805b01ee 0x106422b89f10b8e 0x17e2f784210d6a 0x4dc05d85210b59) (w 0x179c155840d080e 0x171c1de805500be 0x29bc2fa804113e2 0x8c21086b514be)))) (q (q (q (w 0x17a400680130bde 0x40c34a40138026 0x10603c843e8047 0x16c12d883506e1) (w 0x19840448041029a 0x19b4323801d1492 0x1aa4039852a80ab 0x15202fc1e703f6)) (q (w 0x9ac4e28013001a 0x19b443d887680ab 0x1c444986188123 0x82402a8090814f) (w 0x14202ac9c50bbe 0x15f42e98525048e 0x6ac01840918bba 0x1e408a88c303c6))) (q (q (w 0xc205dc6b50157 0x792018c6a9022a 0xc608a80310356 0x1ad2061c1ab1169) (w 0xc4413d40c78916 0x2ae34080aa819b 0xcc41388a730bb5 0x1e404e87a1068e)) (q (w 0x1ad2067c3110082 0xac35b8a67088a 0x15400e8a49016e 0x13a41af40d5938a) (w 0x176a06bc3bb1406 0x9bc32382a9155e 0x16c29d85870692 0x2d4032807100ce))))))) (q (q (q (q (q (q (w 0x271406a80d70b8a 0x4c006805504d6 0xe601c86b480ab 0x74a06ac45d0d69) (w 0x12a206bc151036e 0x35c18b80570046 0x2ea011c0970126 0x15e01580cd13f6)) (q (w 0x2bc16c87331299 0x177441e85cd13ee 0x16c1f985cb0bae 0x10600e80890082) (w 0x742e58057019d 0x15e009826b138a 0x1ad406181410f1d 0xb140158a6715c2))) (q (q (w 0x2d403289a7016e 0x742e5804100ae 0x15400689c509f2 0x154412826b0026) (w 0xc6c24382ca8083 0x17444e28075158a 0x15421f85ab0bba 0x224020801304d6)) (q (w 0x11b4243826880af 0x15c2ee85cd138a 0x1044cc85ab00aa 0x150a049c0b500af) (w 0xaa438785db0716 0x14941a4826f0ba2 0x24c03280670b0e 0x4c00684e90776)))) (q (q (q (w 0x1042d5826b00aa 0x1042d5805706be 0xc2020c055104a 0x117401f843512d6) (w 0xbec11880228063 0x15f42e985cf0ee6 0x108435a80310b56 0x8e2ee8a650bae)) (q (w 0x8c02ac03f0aa1 0x1ad44e58a650112 0x922011c5d70842 0xac05682e104ee) (w 0x19433183cd016e 0xd7c2e88091016a 0xc44cc80230b56 0x272c2eb84210d6a))) (q (q (w 0x4c02085df14ca 0xa6c1af4057801a 0x266401180570b9e 0x1ad42ef80310b56) (w 0x175c53289cb0842 0x8e0208013001a 0x15e0f7848d1265 0x19405686630101)) (q (w 0x281449680b50056 0xa9c17882e08103 0x259c49680810056 0x253c02d40819362) (w 0x1714502836b0102 0x198421086b50062 0x3400980411362 0xa5c04e80f88103))))) (q (q (q (q (w 0x16c04a86468123 0x2044d889670122 0x104009800d0cda 0x24e11481668103) (w 0x340118aa50026 0xfe2057c0410102 0x2bc4d2405780ae 0x9b2057c041001a)) (q (w 0x24c31c40b58c46 0x8c04080130c8a 0x2ee21086248127 0x8a40f781670b69) (w 0x9bc3c8826c819b 0x33606683f8819f 0x198c13b83cd0169 0x33437783f8816b))) (q (q (w 0x2ec35a80930132 0x3402080230102 0x282049c013015e 0x42407f4087810e) (w 0x2660f081e30356 0x14e404c80c303fd 0x16c1e0806500d2 0x15415582b90122)) (q (w 0xd7c14b809c8123 0x15404480910b86 0xedc51384210d6a 0x17c3b940558cbe) (w 0x15c11480ab0576 0x8c040809300aa 0x15e00680130082 0x19401483c10f0d)))) (q (q (q (w 0xa431080988053 0x1bba014c2ab0572 0xa6c02d83f9012a 0x24c02a80570052) (w 0x4c02080230102 0x2241a14029801a 0xbe417a8513067a 0x218421082ab1182)) (q (w 0x10404980290d6a 0x3402a8087001a 0x24c01180810082 0x2d429340238026) (w 0x160c0328067015a 0xc42d6810105ae 0xe9c2cb84210d6a 0x295c2f385ef0b8e))) (q (q (w 0x4c011800d0bd2 0xa452f85968053 0x3401185c70bce 0x297401187be8053) (w 0xb6a018c0230b8e 0xb5c0e083cd05ae 0x10453780308083 0xa400680230026)) (q (w 0x4c52f80b28027 0x2a1a009c00d0046 0x269435a819705f2 0x9c00940238842) (w 0x18c50a885f0046 0x4c06880bd001a 0x4c06884528047 0x13cc35a4027801a)))))) (q (q (q (q (q (w 0x5744d2842105f2 0x8c013806310be 0x8e009800d01a2 0x1c02640279602) (w 0x1ad401e819711ee 0x29bc210885f05f2 0x2f401185ef004e 0x9f2003c00d0026)) (q (w 0x361a083450616 0x4e05c86c106d1 0xf2a006c26f0019 0x126c549402391a2) (w 0xa647982e4804f 0x16c2018c0ed0665 0x394067403d8396 0x106136827704de))) (q (q (w 0x176a026c4cf08a9 0x15649482a50582 0x171202bc0950aed 0x16ec33d405f846e) (w 0x1ad2040c3dd0692 0x45435a4087828a 0xfe01f86b48123 0x1ad2049c1190d69)) (q (w 0x1b0c35a40998216 0x2860bc86b4813b 0x1ad2055c1950d69 0x45c35a40ad82fe) (w 0x2ce0c986b4815f 0x1ad205ac7010d69 0x23e435a40bb89ee 0x33e35186b4819b)))) (q (q (q (w 0x1ad206bc8110d69 0x155c35a40df901a 0x39e49086b481cb 0x1ad2075ca630d69) (w 0x20b435a40ed8932 0x3de42386b481e3 0x1ad207cc49f0d69 0x1bac35a4101950e)) (q (w 0x41e57a86b48207 0x1ad2084c7950d69 0x143435a410b8f36 0x45615686b48227) (w 0x1ad208bc54f0d69 0x1cf435a4119928a 0x4760af86b48237 0x1ad206ec0dd0d69))) (q (q (w 0x216c35a4005800a 0x4860b2855c823f 0x1ad2091c62b0d69 0x80435a410d821a) (w 0x49e0aa86b4824b 0x1ad2013c165004d 0x5940a5408f811e 0xa601486b48263)) (q (w 0x16a03fc07f0d69 0x1840804133804a 0x217c17c89c50842 0xb2c28f84a1017a) (w 0x90c2b885770ada 0x158c2b085790452 0x73c1218149000e 0x1941a34101800e))))) (q (q (q (q (w 0x8dc2f3413b84e2 0x1063318040827b 0x4140ea813b0cf1 0x4fe51389c48277) (w 0x50602d83c104b9 0x15e209ec13d0bed 0x15dc337814587f2 0xe020a3c563039e)) (q (w 0x15b40a38133069a 0x15840e785770cde 0x3fa0a3c1010012 0x71439c81298252) (w 0x51c2144085810a 0xf8c004c1010012 0x51e0b482568203 0x52e2fa829908f1))) (q (q (w 0x9c42f807f0e11 0x53e0038562829b 0x15e20a8c0070ac1 0x73c24e4155800e) (w 0x53c0a88155000e 0x1c0808009029a 0x24003855e8013 0x3540c089ce8203)) (q (w 0x1c2b085630202 0x35400b859881ab 0x3f42af40178012 0x157c0d8857081ab) (w 0x40600380170012 0x15c20a6c59b0b79 0x1144a9414f8b36 0x3bc2bc822909ce)))) (q (q (q (w 0x15dc08084290ada 0x11600385630ac2 0x1142b9841d01a9 0x1160038009002e) (w 0x3bc2b589530731 0x217c2b682f90116 0x10a402281330aee 0x15ca022c0070202)) (q (w 0x7400b80450b52 0x5e00380090abe 0x271200ec34f0bed 0x1c1fd40458e4e) (w 0x35604881268117 0x90c00b80070291 0xac44f740ef800e 0x22cc39b800f05ce))) (q (q (w 0x1a2c4a589091562 0x3bc15980730032 0x242af85770ada 0x5142b04101800e) (w 0x1c2b1814581d2 0x522080c1010293 0x3c2070c10101c2 0x40c04784290806)) (q (w 0x27bc004855f00ee 0x15dc2b6807785da 0x38427e80170ace 0x158c0a280ef000e) (w 0x108c1fd408f800e 0x23c070c0170ace 0x1dc27e408f800e 0x5c2b3857700fa)))))))) (q (q (q (q (q (q (q (w 0x1c2b6800701de 0x1dc074822680ef 0x23c29e85630ac2 0x108c0454077800e) (w 0x5c003856700ee 0x157c06a885e802f 0x38400b8009000e 0x17c2da4007800e)) (q (w 0x5e10280068013 0xa203bc0990141 0x1c04382ab007e 0x1f60d980068053) (w 0x1a045c1ad000d 0x50c003408f846a 0x21e04380068133 0x1a04dc09b000d))) (q (q (w 0x86400340d5842e 0x3a610e800681c3 0x1a077c21b000d 0x6bc00340f1843e) (w 0x30606080068203 0x1a081c213000d 0x5c1e34143842a 0x5262248006828b)) (q (w 0x1a05dc0bb000d 0x1d0c00340cf819e 0x55648f800682a3 0x1a0acc3cf000d) (w 0x394003415d8aaa 0x57e2ba800681cb 0x1a073c0e7000d 0xf54003416382c6)))) (q (q (q (w 0x3b6076800682cb 0x1a0b3c5ed000d 0x41c003416989c6 0x5be0cd8006820f) (w 0x1a06cc0d9000d 0x44c00341098212 0x5e630480068227 0x1a0bfc627000d)) (q (w 0x18dc003418995b2 0x6362a680068317 0x1a0abc157000d 0x4740034135826a) (w 0x37606e8006823b 0x1a0c9c8e3000d 0x47c0034005800a 0x65637e8006823f))) (q (q (w 0x1a023c047000d 0x8400340a98152 0x5e00b8050800f 0x8623981ef0bed) (w 0x1460bd80d50d49 0x70a059c0b30231 0x10e208cc135007e 0x9a41db4197810e)) (q (w 0x21c0cb801b14be 0xdc20cbc0ef0442 0xa1418582e30dea 0x2ae05581148337) (w 0xd342bb80a70cbd 0x29e02d82110dda 0x28f452f84570eb9 0xd2c4e283b712ce))))) (q (q (q (q (w 0x20c0cb81158136 0x210c1364197810e 0x67601f83cd0ef6 0xc04187834b014e) (w 0x65c0bd8083047e 0xff20cbc0870776 0x67407f830f0766 0x66c136419d8156)) (q (w 0xdd20cdc33f054a 0x7bc1b041a5810e 0x69400d83b712ce 0x67c0a5819b00b6) (w 0x35401f80870ef6 0x185c1a5401b832e 0xfc00d8202807f 0x143a00dc0870c2e))) (q (q (w 0x16dc2b6860d10d2 0x144180805b014e 0x3b405980ab1262 0x65c06a81030036) (w 0x33200dc0870776 0x6c1de8107085a 0x16dc054856c807f 0x184072805b0726)) (q (w 0x384078809b0212 0x45c03b80fe80a3 0xa401f80510116 0x1f2014c01b023e) (w 0xa400d8617022a 0x27140ce865a807f 0x1461dd811f0106 0x14404581170199)))) (q (q (q (w 0x6e00d8029007e 0xa642f803901ad 0xe408e403f810e 0x18c0308419138a) (w 0x6c01f8a9310be 0x37404881dc8037 0x564070823902aa 0x3ac0b480cd017e)) (q (w 0x10c4e24039810e 0x6c01c81190cb6 0xe603a80c68037 0x16a01fc1ef02dd) (w 0xfc2f340518152 0x1de01f85f680c3 0x31a048c0610b69 0x14602880a781ba))) (q (q (w 0x17141be80a70189 0x1400d809100a2 0x4942b14051810e 0x1442af8579132a) (w 0x17a2002c087000a 0x1600286ef02de 0x21c002804f10bd 0x4fc01f83a6800b)) (q (w 0xfc01e85bc807f 0x1dc3364005800a 0x18431c403d8b8a 0x1401e84750b6a) (w 0x1604380290036 0xa629a84190101 0xf600d8005025d 0xd5c2d980390051)))))) (q (q (q (q (q (w 0x28fa014c3b7069a 0xf44b380291046 0x11fc1a580050036 0x1fc42f80050036) (w 0x178c27585ee8053 0x4ba01cc5f50b5a 0x14014865b0036 0x33c014c119000b)) (q (w 0x27a01ec01b077a 0x21c01e8167008e 0x80a01ec0050036 0x6c01e81770052) (w 0x11d43364005800a 0x1354017401b8c72 0x843a44029816e 0x30405980fe8043))) (q (q (w 0x88409b80e8805f 0x16fc34d85b0807b 0x13e04980a0807f 0x21c00283bf0235) (w 0x12030c07d00a3 0x3c05a40778246 0x9a4036407d821a 0x3bc11081d7007e)) (q (w 0xfe03b80870106 0x14081807d01d9 0x217c047802e80db 0x1b4077803f10d6) (w 0x45c027402f80c2 0xbe002802f0326 0x1a0407c84330175 0x1364387403f8236)))) (q (q (q (w 0x271454f86fb14e2 0x26c001803f00b6 0x21c01780d50106 0xfe002805100ee) (w 0x10940e681e70751 0x2ec1a483291156 0xf9c1f7843301ee 0x46c03e80f901fe)) (q (w 0x35404181430182 0x14403b8087005e 0xfc017809f000a 0x49c0148914809f) (w 0x1dc01780890126 0x13c02d803f000a 0x24c093885e8053 0x2712014c0050052))) (q (q (w 0x272017c579128e 0x2b4007803f8866 0xa400280cd0126 0x42c0738734801f) (w 0x1440508113017e 0xa6002800f015e 0x5240c5803f01bd 0x1400780af0052)) (q (w 0x6840f481d0800b 0xa61e18004801f 0x1a0a01fc1ef028d 0x1242027c551052a) (w 0xc5c1be84a90462 0x2e400780970c7e 0x16c0278633016e 0x2184260803f117e))))) (q (q (q (q (w 0x19243308457077a 0x3e00284210b0a 0xe7201fc59b0009 0x18a027c2e705f2) (w 0x22fc51c4051807e 0x154430d40618016 0x14030802b006e 0x186238861708f6)) (q (w 0x197a036c4710091 0x3a03bc5ef047a 0x1dc0c289c502d6 0x197c2f78571000a) (w 0x140a680050b36 0x184007c0050786 0x171400784710af2 0x144007c00f08e2))) (q (q (w 0x18fa007c00f00da 0xb8431982a10f82 0xb428982f90382 0x198430984050056) (w 0x3c04480050876 0x140a780050b36 0x28e44a7857880a3 0x22402884710016)) (q (w 0x2542e14051801e 0x1402883e480c3 0x27140b681d480a3 0x1fe400240778eaa) (w 0x22fc21e805a80fb 0x17dc0d385e280ff 0x34c2324081800a 0x98c154844f06e6)))) (q (q (q (w 0x95a006c61b001a 0xdf4248822f11ba 0x3430582d30c1a 0x186c2c0860f000a) (w 0xb5405b80890b42 0x2e403280670a56 0x1fc249842313d2 0x3602880050102)) (q (w 0x159c211802f00a1 0x186a006c005001a 0x14006803704ea 0xbc0b5829c805f) (w 0x36002800d006e 0x15e42b389470875 0x360288005001a 0x185c017caf30009))) (q (q (w 0x1dc096400d801a 0x144006800501b6 0x25452140778056 0x11ec005805b0c8e) (w 0x2064e2807f88e2 0x7b4033831d002d 0x17dc31d86470cda 0x5e2c5865706b2)) (q (w 0x2e4033872d0a71 0x2554137812d0eaa 0xa0c2dd8349002e 0x1c8c028800d063e) (w 0x206040800c802f 0x3402880f300ed 0x2a0c02840778056 0x19b2043c02b001a))))))) (q (q (q (q (q (q (w 0x23e2fb864713c6 0x179c2f489db0be9 0x18bc4f186388123 0xb8415083648127) (w 0x13e016802b009e 0xc14027823d0ded 0x21c04780910126 0x2040b5807700b6)) (q (w 0x3403f8005002e 0x13e0d18518802f 0x17c403bc74913a5 0xdd420e816b0e4e) (w 0x1bc402d80710172 0x3400b8005077e 0x15c2b6401780a2 0x144006831f0ad2))) (q (q (w 0x26542364057802e 0x16ec1a487450aee 0x3600b800d00a2 0x15e42b689db0aed) (w 0x15c2b5800d0ad2 0x5c2bc83e9002e 0x69c2e2400d800a 0x5e00680050b62)) (q (w 0x1b1c2dd806100b5 0x276c2e140578b6e 0x17142db80570b6a 0x15e36385bb00b6) (w 0x5c02b83190b7d 0x360028051001a 0x79c0fd88810a55 0x26407f40178bc6)))) (q (q (q (w 0x79407881510222 0xc041e4405183c2 0x146028819f0886 0x10f202bc4231341) (w 0x79c0ef40618846 0x10dc1f383db03c6 0x13340bf84150332 0xb9c4af82b30312)) (q (w 0x194034890d0c52 0x11c45218647075a 0x18402d8057006e 0x1421189c5000a) (w 0x14211800d06ea 0x116c117849080af 0x1fe0b589c480c3 0xce2040c4710172))) (q (q (w 0x20400bc619002e 0x3402b80050c36 0x186c02886188103 0x1b1451084e680a3) (w 0x6244cd809902c6 0x178c034852b0566 0x2372034c0650c36 0x2254305806105a6)) (q (w 0x224034805b00a2 0x11c430c85810c1e 0x61c28480650c36 0x2da028c5e3000a) (w 0x11c4002805100fe 0x15c04080170c36 0x26ec1ba4017801a 0x15c3068005002e))))) (q (q (q (q (w 0x146150839e802f 0x14423d84050c85 0x19840058a39006e 0x186c002843b000a) (w 0x5c4308275002e 0x11c42bc400b800a 0x159c21189c50016 0x3f4005c00b000a)) (q (w 0xa5407d4017801a 0xc7c07d40518dd2 0x14202bc00b001a 0x3402b83bd0982) (w 0x115c35940518016 0x199433388bd0b76 0x2c02883bf133e 0x5e0028017083a))) (q (q (w 0x4d2028c0910bed 0x2e006800b002e 0x2964211806d1389 0x1ec006c0050016) (w 0x26c12740178016 0x18c210886b001e 0x3f4002800b002e 0x1400b80630842)) (q (w 0x178a005c00b001a 0x149c2b185ad124e 0x1940448178801b 0x36400287f9016e) (w 0x36400280370016 0x7b42d8400f8016 0xfc429b40178a56 0x5fc00a805781fe)))) (q (q (q (w 0xf7444580158772 0x2c12c806b00b6 0x147c0f6855e80c3 0x1b650a800c80d3) (w 0xd2404d870f0a39 0x27141798587087e 0x2c03385310a76 0x8dc446407b80ca)) (q (w 0x2c03d85c50a82 0x14430800512ca 0x267403381d480f7 0x1403d852b0b62) (w 0x4ec1d8817a80f7 0x1cec0e88311033e 0x14082800b138a 0x218403d855f0ae2))) (q (q (w 0x1b450a8523000a 0x1f3a03dc00500c2 0x186c3f687730912 0x21844b2860d0a56) (w 0x109c2b8407f800a 0x1fe002807f0abe 0x1fc00b807d00d1 0x1b403d805b00d6)) (q (w 0x5e0308005142a 0x16d2006c00d0009 0x592030c5c504c2 0xd1a034c00b0772) (w 0x3c2b1406d8316 0x1b203dca15002e 0x2c392831100f2 0x108c0be857680db)))))) (q (q (q (q (q (w 0x1e6002800b01b2 0x1c03c806d0ad1 0x3c2b6851f0016 0x1e00b8a1500f6) (w 0x2712006ca150019 0x67c56b4017837e 0x2712036c083031e 0x144b28067031e)) (q (w 0x1ee42489c480f3 0x1c4dd801700f2 0x360068a15000a 0x15cc00bc34f0af1) (w 0x360068005000e 0x1e62f883df0bed 0x1c0068043005d 0x360058258800f))) (q (q (w 0x762f8801d0009 0x1202bc08b00ad 0x10ec06c407f874a 0x10e0058043000a) (w 0x16b42f480670025 0xb1c06c85630a4e 0x1c2dd83490506 0xa8c2df40138016)) (q (w 0x2712040c41d0a6a 0xd3c2e240878242 0x19c058408f8b7e 0x135416b804a8123) (w 0x11d423985e70be2 0x2c16380d90b5a 0x17c40c885e88097 0x16c02589c5083a)))) (q (q (q (w 0x17dc2fa80050026 0xb1c06c85ad00ce 0x158c293800b000e 0x179c16b85508027) (w 0x1e431684750112 0x4c2f78421138a 0x149c2d685f700ce 0xb1c06c80050ac6)) (q (w 0x2a0a009c00b000e 0x12e00583b90ece 0x1ec002806d0fd9 0x1c16380d90096) (w 0x4ba036c0130016 0x3fa03cc00b0906 0x11440a9808b0256 0x5fc045c2870a16))) (q (q (w 0x2c00383b90127 0x1c0368079025e 0x16fc098825480db 0x36424182830a6a) (w 0x1420e800b058e 0xee4025809280f3 0x1b403c806b0102 0x1c16380d9000a)) (q (w 0x2442025c00b0026 0x2c002804b002e 0x1c0058446802f 0x1438681d48097) (w 0x271400582c701b2 0x12f4025800900db 0x1c16380d9002e 0x43c34c404b8016))))) (q (q (q (q (w 0x17a03cc0650622 0x12c03c888d0122 0x2c00382c701b2 0xeec1c4812e8097) (w 0x12e00580170096 0x16da02fc141000d 0x16c02f85c3012a 0x2c00382c701b2)) (q (w 0x19e402c803080bf 0xcc1718271066a 0x22fc31682f90056 0x2c3f68907141e) (w 0x17c00480050e32 0x1ac02d801707ee 0x1c16380d90096 0x1fb2004c0130016))) (q (q (w 0x2403d800503e6 0x4c25e804b00b6 0x2c00382c701b2 0x14cc03382a28013) (w 0x1400484210b7a 0xb1c06c80170026 0x1e8a004c00b000e 0x21c00240138622)) (q (w 0x4c39d402b8016 0x754032806b0056 0x242af8571020a 0x36400284bd002e) (w 0x28540058007058e 0x2623f8028800f 0xf2009c0610b61 0x1c3c30d40178112)))) (q (q (q (w 0xce1c581948053 0x1f201ec7f90bc5 0x255a025c05b00e2 0xf400240598272) (w 0xc1a02fc00b0852 0x18603881ef069a 0xee4030807d0c31 0x22fa030c0710016)) (q (w 0x1c402f80611002 0x16c0058429000a 0x28c136405f801a 0x140400a8019061e) (w 0x16c448682e705da 0x16c02f85b70b86 0xee400680231036 0xa200ac0070016))) (q (q (w 0x5c447e8801006e 0x3d41fa84370302 0xc1e9832308c6 0x26c09b80d510da) (w 0x117c026834904de 0x21141d5843f0cc6 0x1c005831100ea 0x1862001c00510c2)) (q (w 0x12c30d8933014a 0x1c403f838f007a 0x16200cc05b000a 0x7d400084ab0306) (w 0x1bc052805d03f2 0x1c2c2e287f9138a 0x16b42db85c30b62 0x16c00c857b0b72))))))))) (q (q (q (q (q (w 0x5400288610006 0x1c3c04d853c8003 0xc4403a8327087e 0x15e401580a500b6) (w 0x158c4ca856d0aee 0x6003800b0002 0xc8420580d507a5 0xf34215833d061e)) (q (w 0x415587b305ea 0xe3410640018016 0x72413283f5086e 0x102c0ad836d02ba) (w 0x55c04c841502be 0x79c0fe817912fa 0x63403987bd02ca 0x1c005800100d2))) (q (q (w 0x179c23a803e8003 0xfa001c5ef0bee 0x4f200ac65f0036 0x1fe415a401990c2) (w 0x14006805b00e2 0x400280130002 0x34378808a801b 0x400583b902fe)) (q (w 0x5d400b80b6801b 0x14386803704d2 0x14430801506ba 0x4e0028861136e) (w 0x4c2da83e10b89 0x400288610032 0x9c41eb4013801a 0x19402084c112aa)))) (q (q (q (w 0x1c00281ef00da 0x241c00d84930016 0x56002870d110e 0x108438c808d0a25) (w 0xa144aa4017800a 0x271400b80650082 0xc00a800b000e 0x4e009800d0002)) (q (w 0x18b405283630c75 0x6c443807103de 0xfc1cd4015942e 0x4c02d8003002a) (w 0xaa001c001001a 0xe00080030e76 0x36421180cb001e 0x2c00280010006))) (q (q (w 0x7c00880848003 0xcc218826d09a2 0x21ac05e80070136 0x9401183b910be) (w 0x8da001c00b0002 0xc12081a30e26 0x4024885f000a 0xb5c04d8550801b)) (q (w 0xe4099400f8016 0x3c09e40118002 0x3403184210022 0x443580050bd2) (w 0x2c1dc850a801b 0x940b1800300ae 0x442f800b10d6 0x26c01d85508007))))) (q (q (q (q (w 0x3e000885f10d6 0xc3ba86ef0895 0x1664002800d01a2 0x19da001c0010266) (w 0x514236400d8062 0x1408281730306 0x2c00680048023 0x271401a8010801b)) (q (w 0x1a540ea8053001a 0x3c52c846f07d6 0x4142b1812107ee 0x166400584290ae2) (w 0x13b41a68995000a 0xc2b680010266 0x1400181210196 0x1cc00340038016))) (q (q (w 0x7840618128801b 0x11c04c800d0292 0xc003800b0202 0x1da000c00110d6) (w 0x271420e872702d6 0xb42001c0710172 0x140b080650192 0x84265400d8016)) (q (w 0x3402d8873001f 0x36041832b033e 0x46002800115e5 0x9ba009c001001a) (w 0x2c00985bb00aa 0x1dac0024007800e 0x144ec89c48027 0x1c9c3f6401583de)))) (q (q (q (w 0x44009804f002a 0x16c03880b9005a 0x4002800d000e 0x1e0008005011e) (w 0x4003847f005d 0x271420e81f6801b 0x16ec1a4804508fe 0x1c23f8005001a)) (q (w 0xc028400d8002 0x11fc002800d00b6 0x16fa001c001000e 0x1c23f80030b52) (w 0x38a001c001000a 0x1fb40388083001e 0x1e002899f003a 0x16fc2e283af0b79))) (q (q (w 0x2c1c4805b000e 0x1e00180010776 0x1c00180010011 0x4504802a8007) (w 0xe00080430006 0x271400180010969 0xc0008005004e 0x1400180270416)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h67 h79 h95 h120 h126 h128 h136
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2561501 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1442 u96 96) u124 124),Z2733,Z4091⟩,⟨Z613,(R u67 Z1782 67),(R u63 Z3139 63),Z613⟩,⟨Z917,Z2064,Z3901,Z917⟩,⟨Z1182,Z2339,Z3993,Z1182⟩⟩,⟨⟨Z186,Z1500,(R u63 Z2824 63),Z4116⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1852,Z3317,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3922,(R u18 Z981 18)⟩,⟨Z1239,(R u63 Z2401 63),Z4028,Z1239⟩⟩,⟨⟨Z353,(R u63 Z1563 63),(R (R Z2934 u59 59) u185 185),(R Z4136 u112 112)⟩,⟨Z779,(R u98 Z1942 98),Z3521,Z779⟩,⟨Z1053,(R (R Z2219 u111 111) u123 123),Z3944,Z1053⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z4047,(R u82 Z1323 82)⟩⟩,⟨⟨Z498,(R u34 (R Z1729 u2 2) 34),Z3001,(R Z4157 u126 126)⟩,⟨Z814,(R (R Z2008 u111 111) u119 119),Z3774,Z814⟩,⟨(R u82 Z1120 82),Z2276,(R Z3965 u79 79),(R u82 Z1120 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z4065 u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1457,(R (R Z2748 u119 119) u125 125),Z4103⟩,⟨Z618,(R u67 Z1792 67),Z3187,Z618⟩,⟨Z948,Z2089,Z3906,Z948⟩,⟨Z1196,Z2362,(R Z4013 u124 124),Z1196⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1504,(R u120 Z2898 120),Z4121⟩,⟨Z720,Z1886,Z3327,Z720⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3926,(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2456 u64 64) u176 176),(R Z4033 u126 126),Z1262⟩⟩,⟨⟨Z401,(R u63 Z1572 63),Z2958,Z4141⟩,⟨Z783,Z1961,Z3560,Z783⟩,⟨(R (R Z1072 u69 69) u81 81),Z2223,Z3949,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z4051,(R u82 Z1332 82)⟩⟩,⟨⟨Z519,(R u98 Z1739 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4165 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,Z3816,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1136,(R Z2300 u173 173),(R Z3970 u79 79),Z1136⟩,⟨Z1395,Z2655,(R (R Z4070 u96 96) u112 112),Z1395⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1473 u157 157),(R Z2776 u56 56),Z4107⟩,⟨Z630,(R u34 Z1815 34),(R (R Z3200 u64 64) u190 190),Z630⟩,⟨Z952,Z2102,Z3911,Z952⟩,⟨(R u120 Z1212 120),(R u63 Z2385 63),(R Z4019 u96 96),(R u120 Z1212 120)⟩⟩,⟨⟨Z310,Z1515,(R u128 (R u120 Z2902 120) 128),Z4126⟩,⟨Z736,(R (R Z1903 u69 69) u97 97),Z3418,Z736⟩,⟨(R u82 Z1010 82),(R (R Z2193 u59 59) u171 171),(R Z3931 u112 112),(R u82 Z1010 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2488,Z4038,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1628 u64 64) u160 160),(R Z2963 u125 125),Z4148⟩,⟨Z787,Z1977,Z3635,Z787⟩,⟨(R u18 Z1094 18),Z2233,Z3954,(R u18 Z1094 18)⟩,⟨(R (R Z1363 u59 59) u155 155),Z2594,(R Z4056 u112 112),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z531,Z1746,(R u63 Z3125 63),Z531⟩,⟨(R u18 (R Z900 u2 2) 18),(R u120 Z2040 120),Z3848,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1153 u151 151),(R (R Z2325 u111 111) u125 125),(R Z3975 u79 79),(R Z1153 u151 151)⟩,⟨Z1403,(R u120 Z2680 120),(R Z4074 u96 96),Z1403⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1495 u95 95) u125 125),(R u63 Z2817 63),(R Z4112 u124 124)⟩,⟨Z634,(R u98 Z1836 98),(R u63 Z3244 63),Z634⟩,⟨(R u67 Z962 67),(R (R Z2116 u73 73) u97 97),(R Z3916 u124 124),(R u67 Z962 67)⟩,⟨(R u120 Z1224 120),(R u63 Z2394 63),Z4024,(R u120 Z1224 120)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1552 u96 96) u126 126),Z2912,(R Z4131 u124 124)⟩,⟨(R Z749 u143 143),(R u98 Z1932 98),Z3493,(R Z749 u143 143)⟩,⟨Z1026,Z2200,(R Z3938 u124 124),Z1026⟩,⟨(R u18 Z1297 18),Z2525,Z4042,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2969,(R Z4152 u126 126)⟩,⟨Z793,(R Z1984 u167 167),Z3697,Z793⟩,⟨(R u82 Z1109 82),Z2253,(R Z3959 u124 124),(R u82 Z1109 82)⟩,⟨Z1370,Z2623,Z4060,Z1370⟩⟩,⟨⟨(R u67 Z558 67),Z1778,(R u63 Z3135 63),(R u67 Z558 67)⟩,⟨(R u82 Z910 82),(R u120 Z2047 120),Z3895,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2330,(R (R Z3980 u79 79) u126 126),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1412,Z2706,Z4079,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1446 u96 96) u124 124),Z2736,Z4093⟩,⟨Z615,Z1789,(R u63 Z3140 63),Z615⟩,⟨Z926,Z2070,Z3902,Z926⟩,⟨Z1184,Z2341,Z3995,Z1184⟩⟩,⟨⟨(R u1 Z211 1),Z1501,(R u63 Z2826 63),Z4117⟩,⟨Z700,Z1866,Z3318,Z700⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),Z3923,(R u18 Z983 18)⟩,⟨Z1242,(R u63 Z2402 63),Z4029,Z1242⟩⟩,⟨⟨Z395,(R u63 Z1568 63),(R (R Z2935 u59 59) u185 185),(R Z4138 u112 112)⟩,⟨Z780,(R u98 Z1943 98),Z3546,Z780⟩,⟨Z1058,(R Z2220 u123 123),Z3945,Z1058⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),(R Z4048 u124 124),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1735 98),(R (R Z3017 u124 124) u126 126),Z4159⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z2009 u111 111) u119 119),Z3794,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1126,Z2286,(R (R Z3966 u79 79) u96 96),Z1126⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z4067 u96 96),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1469 u157 157),(R (R Z2750 u119 119) u125 125),Z4104⟩,⟨Z621,(R Z1793 u97 97),Z3196,Z621⟩,⟨(R u67 Z949 67),Z2091,Z3907,(R u67 Z949 67)⟩,⟨Z1199,Z2364,(R Z4015 u126 126),Z1199⟩⟩,⟨⟨Z300,Z1509,(R u128 (R u120 Z2899 120) 128),(R Z4122 u124 124)⟩,⟨Z722,Z1892,Z3328,Z722⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3928,(R u82 Z1000 82)⟩,⟨Z1265,(R (R Z2458 u64 64) u176 176),Z4034,Z1265⟩⟩,⟨⟨Z402,(R u63 Z1573 63),(R (R Z2959 u123 123) u125 125),Z4142⟩,⟨Z784,Z1964,Z3613,Z784⟩,⟨(R (R Z1074 u69 69) u81 81),Z2228,Z3950,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1334 82),(R u98 (R u82 Z2583 82) 98),Z4053,(R u82 Z1334 82)⟩⟩,⟨⟨Z522,(R u98 Z1740 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4166 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,Z3823,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1139,(R Z2302 u173 173),(R Z3971 u79 79),Z1139⟩,⟨Z1399,Z2656,(R Z4071 u96 96),Z1399⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1478,(R u120 Z2782 120),Z4108⟩,⟨Z631,(R u98 Z1826 98),(R u63 Z3238 63),Z631⟩,⟨(R u67 Z953 67),(R (R Z2112 u73 73) u97 97),Z3912,(R u67 Z953 67)⟩,⟨Z1214,(R u63 Z2388 63),Z4020,Z1214⟩⟩,⟨⟨Z314,Z1516,(R u128 (R u120 Z2903 120) 128),Z4127⟩,⟨(R Z746 u143 143),Z1905,Z3488,(R Z746 u143 143)⟩,⟨(R u82 Z1011 82),(R (R Z2195 u59 59) u171 171),Z3934,(R u82 Z1011 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2499,Z4039,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1629 u64 64) u160 160),(R (R Z2964 u123 123) u125 125),(R Z4149 u124 124)⟩,⟨Z789,(R Z1979 u167 167),Z3637,Z789⟩,⟨(R u82 Z1103 82),Z2235,Z3955,(R u82 Z1103 82)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2595,Z4057,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u67 Z546 67),Z1751,(R u63 Z3126 63),(R u67 Z546 67)⟩,⟨(R u82 Z906 82),Z2041,Z3854,(R u82 Z906 82)⟩,⟨(R Z1154 u151 151),(R (R Z2326 u111 111) u125 125),(R Z3976 u79 79),(R Z1154 u151 151)⟩,⟨Z1404,(R u120 Z2692 120),(R Z4076 u96 96),Z1404⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1496 u95 95) u125 125),(R u63 Z2820 63),(R Z4113 u126 126)⟩,⟨Z654,(R u98 Z1837 98),(R u63 Z3245 63),Z654⟩,⟨(R u67 Z963 67),(R u34 Z2137 34),(R Z3917 u126 126),(R u67 Z963 67)⟩,⟨(R u120 Z1227 120),(R u63 Z2396 63),(R Z4025 u112 112),(R u120 Z1227 120)⟩⟩,⟨⟨(R u67 Z333 67),(R u63 Z1557 63),Z2919,(R Z4132 u126 126)⟩,⟨(R Z750 u143 143),(R u98 Z1936 98),Z3495,(R Z750 u143 143)⟩,⟨Z1038,Z2205,(R Z3939 u126 126),Z1038⟩,⟨(R u82 Z1316 82),(R (R Z2537 u81 81) u97 97),Z4043,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2972,Z4153⟩,⟨Z795,Z1988,Z3756,Z795⟩,⟨(R u82 Z1113 82),Z2258,(R Z3960 u126 126),(R u82 Z1113 82)⟩,⟨Z1375,Z2624,Z4062,Z1375⟩⟩,⟨⟨(R Z588 u140 140),(R u67 Z1779 67),(R u63 Z3136 63),(R Z588 u140 140)⟩,⟨(R u82 Z912 82),(R u120 Z2053 120),Z3896,(R u82 Z912 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2331,Z3983,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1413,(R Z2721 u181 181),Z4081,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1447,Z2745,(R Z4099 u124 124)⟩,⟨Z616,(R u67 Z1790 67),Z3183,Z616⟩,⟨Z935,Z2076,(R Z3903 u96 96),Z935⟩,⟨Z1187,Z2343,Z4005,Z1187⟩⟩,⟨⟨Z287,Z1502,(R Z2829 u56 56),Z4118⟩,⟨Z705,Z1880,Z3324,Z705⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3924,(R u18 Z985 18)⟩,⟨Z1248,Z2448,Z4031,Z1248⟩⟩,⟨⟨Z399,(R u63 Z1569 63),(R (R Z2938 u59 59) u185 185),(R (R Z4139 u112 112) u124 124)⟩,⟨Z781,(R u98 Z1948 98),Z3553,Z781⟩,⟨Z1064,(R (R Z2221 u111 111) u123 123),(R Z3946 u96 96),Z1064⟩,⟨(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z4049 u126 126),(R u82 Z1328 82)⟩⟩,⟨⟨Z512,(R u98 Z1736 98),Z3085,(R Z4160 u124 124)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R (R Z2010 u111 111) u119 119),Z3799,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨Z1129,(R Z2297 u173 173),(R Z3967 u79 79),Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z4068 u96 96),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1470 u157 157),(R (R Z2752 u119 119) u125 125),(R Z4105 u112 112)⟩,⟨Z622,Z1799,(R (R Z3198 u64 64) u190 190),Z622⟩,⟨Z950,Z2093,Z3908,Z950⟩,⟨(R Z1205 u56 56),(R (R Z2376 u112 112) u126 126),Z4017,(R Z1205 u56 56)⟩⟩,⟨⟨Z308,Z1510,(R u128 (R u120 Z2900 120) 128),(R Z4123 u126 126)⟩,⟨Z723,(R (R Z1900 u69 69) u97 97),Z3412,Z723⟩,⟨(R u82 Z1007 82),Z2170,Z3929,(R u82 Z1007 82)⟩,⟨Z1268,(R (R Z2459 u64 64) u176 176),(R Z4035 u96 96),Z1268⟩⟩,⟨⟨Z404,Z1617,(R (R Z2960 u123 123) u125 125),Z4144⟩,⟨Z785,Z1968,Z3632,Z785⟩,⟨(R u18 Z1077 18),Z2229,Z3951,(R u18 Z1077 18)⟩,⟨Z1337,(R u98 (R u82 Z2586 82) 98),Z4054,Z1337⟩⟩,⟨⟨Z524,(R u98 Z1742 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4167 u124 124) u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,Z3824,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1148,Z2320,(R (R Z3972 u79 79) u112 112),Z1148⟩,⟨Z1400,(R Z2670 u56 56),(R Z4072 u96 96),Z1400⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1481,(R u120 Z2783 120),Z4109⟩,⟨Z632,(R u98 Z1827 98),(R u63 Z3239 63),Z632⟩,⟨(R u67 Z960 67),(R (R Z2114 u73 73) u97 97),Z3913,(R u67 Z960 67)⟩,⟨(R u120 Z1215 120),(R u63 Z2390 63),Z4022,(R u120 Z1215 120)⟩⟩,⟨⟨Z316,Z1532,(R u128 (R u120 Z2905 120) 128),Z4128⟩,⟨(R Z747 u143 143),(R u34 Z1916 34),Z3489,(R Z747 u143 143)⟩,⟨Z1021,(R (R Z2196 u59 59) u171 171),Z3935,Z1021⟩,⟨(R (R Z1286 u73 73) u81 81),Z2511,Z4040,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1630 u64 64) u160 160),Z2965,(R Z4150 u124 124)⟩,⟨Z791,(R Z1982 u167 167),Z3639,Z791⟩,⟨(R u82 Z1107 82),Z2240,Z3956,(R u82 Z1107 82)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2597,Z4058,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u67 Z547 67),Z1763,(R u63 Z3127 63),(R u67 Z547 67)⟩,⟨(R u82 Z907 82),(R u120 Z2043 120),Z3866,(R u82 Z907 82)⟩,⟨(R Z1155 u151 151),(R (R Z2328 u111 111) u125 125),(R Z3978 u79 79),(R Z1155 u151 151)⟩,⟨Z1407,(R Z2697 u124 124),(R (R Z4077 u96 96) u124 124),Z1407⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1497 u95 95) u125 125),(R u63 Z2821 63),Z4114⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u98 Z1839 98),(R u63 Z3246 63),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨Z970,(R u98 Z2145 98),Z3918,Z970⟩,⟨(R Z1229 u96 96),(R u63 Z2398 63),Z4026,(R Z1229 u96 96)⟩⟩,⟨⟨Z336,(R u63 Z1560 63),Z2922,(R Z4134 u112 112)⟩,⟨Z777,(R u98 Z1937 98),Z3496,Z777⟩,⟨Z1046,Z2211,(R Z3940 u79 79),Z1046⟩,⟨(R u82 Z1319 82),(R (R Z2538 u81 81) u97 97),Z4044,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z484 u2 2),(R u34 (R u1 Z1668 1) 34),Z2978,Z4155⟩,⟨Z796,(R (R Z2005 u111 111) u119 119),Z3765,Z796⟩,⟨(R u82 Z1115 82),(R (R Z2270 u112 112) u124 124),(R Z3963 u79 79),(R u82 Z1115 82)⟩,⟨(R Z1388 u95 95),Z2630,(R Z4063 u124 124),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z590 u140 140),Z1780,(R u63 Z3137 63),(R Z590 u140 140)⟩,⟨(R u82 Z914 82),(R u120 Z2056 120),(R Z3897 u79 79),(R u82 Z914 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2332,Z3985,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1423,(R Z2726 u181 181),Z4083,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1456,(R (R Z2747 u119 119) u125 125),(R Z4101 u126 126)⟩,⟨Z617,(R u67 Z1791 67),Z3184,Z617⟩,⟨(R Z940 u3 3),Z2086,Z3904,(R Z940 u3 3)⟩,⟨Z1190,Z2345,Z4011,Z1190⟩⟩,⟨⟨Z288,Z1503,(R u128 (R u120 Z2896 120) 128),Z4119⟩,⟨Z719,Z1881,Z3325,Z719⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),(R Z3925 u96 96),(R u82 Z997 82)⟩,⟨Z1260,Z2453,(R Z4032 u124 124),Z1260⟩⟩,⟨⟨Z400,(R u63 Z1571 63),Z2946,(R (R Z4140 u112 112) u126 126)⟩,⟨Z782,Z1958,Z3559,Z782⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2222 u111 111) u123 123),Z3947,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),(R Z4050 u96 96),(R u82 Z1329 82)⟩⟩,⟨⟨Z518,(R u98 Z1737 98),Z3087,(R Z4161 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3813,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1133,(R Z2299 u173 173),(R Z3969 u79 79),Z1133⟩,⟨Z1394,Z2647,(R Z4069 u96 96),Z1394⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1471 u157 157),Z2753,Z4106⟩,⟨Z628,(R u34 Z1810 34),(R (R Z3199 u64 64) u190 190),Z628⟩,⟨(R u67 Z951 67),Z2096,(R Z3909 u112 112),(R u67 Z951 67)⟩,⟨Z1211,(R (R Z2381 u112 112) u126 126),Z4018,Z1211⟩⟩,⟨⟨Z309,Z1513,(R u120 Z2901 120),(R Z4124 u112 112)⟩,⟨Z735,(R (R Z1901 u69 69) u97 97),Z3417,Z735⟩,⟨(R u82 Z1009 82),(R (R Z2191 u59 59) u171 171),Z3930,(R u82 Z1009 82)⟩,⟨Z1274,(R (R Z2460 u64 64) u176 176),Z4036,Z1274⟩⟩,⟨⟨Z405,Z1623,(R (R Z2961 u123 123) u125 125),Z4147⟩,⟨Z786,Z1974,Z3633,Z786⟩,⟨(R u18 Z1089 18),Z2230,(R Z3952 u112 112),(R u18 Z1089 18)⟩,⟨Z1341,(R u98 (R u82 Z2587 82) 98),Z4055,Z1341⟩⟩,⟨⟨Z525,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z525⟩,⟨(R u18 Z891 18),Z2029,Z3825,(R u18 Z891 18)⟩,⟨(R Z1151 u151 151),(R (R Z2323 u111 111) u125 125),(R Z3974 u79 79),(R Z1151 u151 151)⟩,⟨Z1401,(R u120 Z2679 120),(R Z4073 u96 96),Z1401⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1490,Z2789,Z4111⟩,⟨Z633,(R u98 Z1828 98),(R u63 Z3240 63),Z633⟩,⟨Z961,(R (R Z2115 u73 73) u97 97),Z3915,Z961⟩,⟨(R u120 Z1218 120),(R u63 Z2392 63),Z4023,(R u120 Z1218 120)⟩⟩,⟨⟨Z320,Z1534,(R u120 (R Z2908 u119 119) 120),Z4130⟩,⟨(R Z748 u143 143),(R u34 Z1917 34),Z3491,(R Z748 u143 143)⟩,⟨Z1023,Z2198,Z3937,Z1023⟩,⟨(R u18 Z1293 18),Z2513,(R Z4041 u112 112),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1631 u64 64) u160 160),Z2966,(R Z4151 u126 126)⟩,⟨Z792,(R Z1983 u167 167),Z3641,Z792⟩,⟨(R u82 Z1108 82),Z2242,Z3958,(R u82 Z1108 82)⟩,⟨Z1369,(R (R Z2620 u59 59) u179 179),Z4059,Z1369⟩⟩,⟨⟨Z548,Z1777,(R u63 Z3128 63),Z548⟩,⟨(R u82 Z909 82),Z2044,Z3868,(R u82 Z909 82)⟩,⟨(R Z1176 u95 95),Z2329,(R (R Z3979 u79 79) u124 124),(R Z1176 u95 95)⟩,⟨Z1411,Z2700,(R (R Z4078 u96 96) u126 126),Z1411⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1499 u95 95) u125 125),(R u63 Z2823 63),(R Z4115 u112 112)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1850,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),(R Z3919 u79 79),(R u18 Z971 18)⟩,⟨Z1235,(R u63 Z2399 63),Z4027,Z1235⟩⟩,⟨⟨(R u67 Z345 67),(R u63 Z1562 63),(R (R Z2933 u59 59) u185 185),(R Z4135 u112 112)⟩,⟨Z778,(R u98 Z1938 98),Z3498,Z778⟩,⟨Z1051,(R (R Z2217 u111 111) u123 123),Z3943,Z1051⟩,⟨(R u82 Z1322 82),(R (R Z2539 u81 81) u97 97),Z4045,(R u82 Z1322 82)⟩⟩,⟨⟨Z497,(R u34 (R u1 Z1669 1) 34),Z2990,(R Z4156 u124 124)⟩,⟨Z797,(R Z2006 u111 111),Z3773,Z797⟩,⟨(R u82 Z1119 82),(R (R Z2275 u112 112) u124 124),(R Z3964 u79 79),(R u82 Z1119 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4064 u126 126),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z612,(R u67 Z1781 67),(R u63 Z3138 63),Z612⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2059 u112 112),Z3900,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2333,(R Z3987 u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1428,Z2732,(R Z4085 u112 112),Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
