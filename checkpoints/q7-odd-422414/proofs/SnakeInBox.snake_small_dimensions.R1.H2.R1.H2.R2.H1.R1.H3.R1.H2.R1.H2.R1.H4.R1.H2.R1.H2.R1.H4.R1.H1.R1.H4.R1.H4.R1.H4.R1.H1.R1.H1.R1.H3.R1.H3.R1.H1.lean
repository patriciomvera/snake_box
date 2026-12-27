import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2574720 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874339) (lf 90119) (lf 90119)) (lf 1384611) (lf 5973286921) (lf 8121131065)) (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 133605361377491) (lf 3178789)) (node (node (lf 29138736029715) (lf 133056611369066) (lf 29138736029715) (lf 29138736029715)) (lf 3825639475) (lf 123709890863261) (lf 3514795)) (node (lf 120409073901723) (lf 68723839311917) (lf 1941613) (lf 95667712540696))) (node (node (node (lf 4764803079) (lf 119858445107246) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 1053954476615417994) (lf 1990891)) (node (node (lf 96216999387275) (lf 16241942642) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 14832803989) (lf 3473717)) (node (lf 118207768879251) (lf 16443154581) (lf 15101296848) (lf 3539307)) (node (lf 990895282651873428) (lf 9298023808194401697964) (lf 9298226494919463764140) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 15033172022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 183623811153990) (lf 1139544861982818492)) (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446953) (lf 53332287234073) (lf 3547567)) (node (lf 101715094446217) (lf 66524816023577) (lf 7047274567) (lf 3342711)) (node (lf 18144022470681) (lf 12953518256) (lf 7852679219) (lf 10940039198))) (node (node (node (lf 5033385995) (lf 15369453626) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 132506252353737) (lf 3326221)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 68725987057755) (lf 3539279)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 136904835915945) (lf 102264245534736)) (node (lf 35736342700049) (lf 1745101) (lf 136905641074869) (lf 11677319203)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 15638077641) (lf 66528306077785)) (node (node (lf 918828892453707914) (lf 14630469699) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 8043744303020015894674) (lf 3309861)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 4094074901) (lf 9298167940976811344076) (lf 3260771)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 68727060930637) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 1035923583082487970) (lf 7315497035) (lf 1925307)) (node (node (lf 96217938911371) (lf 119861129461846) (lf 96217938911371) (lf 96217938911371)) (lf 96768768655502) (lf 5973401623) (lf 3391803)) (node (lf 118208171532435) (lf 3825655831) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 1302559) (lf 9298023808193998979228) (lf 1657386792527921200) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 15704342582) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 1712209) (lf 3227907)) (node (node (lf 114908697043081) (lf 133055537627226) (lf 114908697043081) (lf 114908697043081)) (lf 97318524526737) (lf 51133398278171) (lf 3260741)) (node (lf 101165338640520) (lf 136901614280857) (lf 127008828350631) (lf 3375485)) (node (lf 18144022437905) (lf 811075) (lf 16443662547) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 1080987069898653896) (lf 3424537)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 68725987057741) (lf 3342675)) (node (lf 87421711769739) (lf 12685107371) (lf 136904835670185) (lf 119856431841296)) (node (lf 319523) (lf 6912925767) (lf 991335) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 1876149) (lf 1663051) (lf 16712106168)) (node (node (lf 25840603766799) (lf 1876163) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 7852433491) (lf 3244331)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 1843297) (lf 3211625)) (node (lf 103914386186389) (lf 103916399599773) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 13758980237) (lf 1711436585663037532)) (node (node (lf 783713206245908618) (lf 126458199326806) (lf 783713206245908618) (lf 783713206245908618)) (lf 35737416622121) (lf 14430126278) (lf 3326269)) (node (lf 963857191810515078) (lf 11437233557518980268054) (lf 860261) (lf 3482023)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 132506990739664) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 16912449590) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 6510223377) (lf 3350935)) (node (node (lf 936828446616682632) (lf 15369764960) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849705) (lf 1558296054712647706) (lf 3211591)) (node (lf 17044376608779) (lf 136901614182553) (lf 127008761233574) (lf 3506557)) (node (lf 53328528793617) (lf 1859779) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 11476885643) (lf 117660629778496) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 1080987069898621072) (lf 3490077)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 139103322218715) (lf 3473755)) (node (lf 120407060603027) (lf 35738222026805) (lf 59930564976683) (lf 128652524994576)) (node (lf 1368227) (lf 127008023044231) (lf 942167) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 105564793733166) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 58829979607051) (lf 2072819)) (node (node (lf 2080497671) (lf 15705071722) (lf 2080497671) (lf 2080497671)) (lf 1360113478899384334) (lf 14832804051) (lf 3506479)) (node (lf 30238650327059) (lf 12416622741) (lf 1585320401323032608) (lf 3359083)) (node (lf 121506572181645) (lf 139101174472877) (lf 139104127393965) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 548918) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 15906611405) (lf 16980549869)) (node (node (lf 82209907429036952849072140) (lf 136353804124246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 118211594469526) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 1908965) (lf 3277173)) (node (lf 10671571094) (lf 106115490054320) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 1006739467) (lf 117660227125306) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 62128917192721) (lf 3383707)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 990912328639266970) (lf 3359055)) (node (lf 50031738724379) (lf 1116994424494424216) (lf 136905372803303) (lf 86871082516496)) (node (lf 53328528777241) (lf 1679555) (lf 136905641320629) (lf 131951999451166))) (node (node (node (lf 86321394720907) (lf 126456722931776) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 102158438002440724053245970) (lf 3440927)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 139103053766813) (lf 3375457)) (node (lf 102815008776339) (lf 68723570860085) (lf 15906726115) (lf 138548129792016)) (node (lf 368675) (lf 7047028807) (lf 712759) (lf 14631067738))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 1417379) (lf 14027399367) (lf 8121032793)) (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 120410953375891) (lf 3195173)) (node (node (lf 46731190542357) (lf 136355146301546) (lf 46731190542357) (lf 46731190542357)) (lf 4094074931) (lf 139103322218653) (lf 3539297)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 68727060930667) (lf 10200989720))) (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 1053962173196812426) (lf 1990875)) (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 1098999269653364884) (lf 3359031)) (node (lf 87421443301511) (lf 9002857885867424759956) (lf 1843408) (lf 3244397)) (node (lf 990895282651873420) (lf 9298023808194401697948) (lf 9298240007367613317292) (lf 95667980976156))) (node (node (node (lf 9740205152083120300038) (lf 827446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 183623811153934) (lf 3162371)) (node (node (lf 114908697059465) (lf 126458467762266) (lf 114908697059465) (lf 114908697059465)) (lf 62125695639569) (lf 66526963769369) (lf 3178821)) (node (lf 828746454143238280) (lf 94300641405253634983526424) (lf 7047274535) (lf 3449251)) (node (lf 18144022470673) (lf 581699) (lf 64329148424243) (lf 95668115193886))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (lf 102816082649227) (lf 123709085524113) (lf 3457297)) (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 53332555816989) (lf 3162451)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 128108608430249) (lf 105562780467216)) (node (lf 53328528744465) (lf 1876181) (lf 9298262528114529304756) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 14027399305) (lf 66527500640313)) (node (node (lf 1171471) (lf 14631329882) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 8929206032956583854226) (lf 3326245)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 9298167940976811344028) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 1035920284480454790) (lf 5436448781) (lf 1794235)) (node (node (lf 96217938911367) (lf 123159664394326) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 5839151175) (lf 3473723)) (node (lf 118208171532423) (lf 3691405351) (lf 133606435250403) (lf 3408241)) (node (lf 1288047087694594070) (lf 1581121) (lf 1657386792527724592) (lf 13087506460))) (node (node (node (lf 110511187370119) (lf 16107044918) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 6510223437) (lf 3260675)) (node (node (lf 114910844559501) (lf 136354072559706) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849709) (lf 51133398212635) (lf 3293509)) (node (lf 101165338624136) (lf 106115288604825) (lf 127558852821190) (lf 3391869)) (node (lf 35736342749209) (lf 1630403) (lf 134706483716307) (lf 13087522846))) (node (node (node (lf 10403045515) (lf 136351925076026) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 1008921229187940496) (lf 3522841)) (node (node (lf 82814444134824463330082835) (lf 16242221170) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827363070096) (lf 68725987057693) (lf 3211609)) (node (lf 102815008792731) (lf 12550758555) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 352291) (lf 98531217821732469624815622) (lf 991319) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 6107537483) (lf 136905574121656)) (node (node (lf 2080514063) (lf 15435874371) (lf 2080514063) (lf 2080514063)) (lf 1433647) (lf 6241853525) (lf 3359023)) (node (lf 17044108140563) (lf 12148170901) (lf 53332287299617) (lf 3260777)) (node (lf 121506572230805) (lf 106115557138589) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 14832771277) (lf 1711436585663037500)) (node (node (lf 783713206245908614) (lf 128657222615126) (lf 783713206245908614) (lf 783713206245908614)) (lf 62125695688745) (lf 118211594469526) (lf 3350935)) (node (lf 1253401) (lf 1515577) (lf 893029) (lf 3506545)) (node (lf 87421577519247) (lf 1441187618913452064) (lf 132506990739632) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 7583965201) (lf 3482023)) (node (node (lf 936845489248256140) (lf 126458870415456) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751783057) (lf 1558296054712582170) (lf 3342663)) (node (lf 32437673631771) (lf 864792845361676440) (lf 1908841) (lf 3383707)) (node (lf 53330676293663) (lf 696393) (lf 112434528969722038816768052) (lf 15369224222))) (node (node (node (lf 13624369291) (lf 119859653066816) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 1728595) (lf 3522845)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 123709890977949) (lf 3490139)) (node (lf 102814874558603) (lf 35738222026797) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 1400995) (lf 963880284776317062) (lf 942135) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 30239724199943) (lf 99740291233316286277107722) (lf 2072811)) (node (node (lf 3154239495) (lf 16107044931) (lf 3154239495) (lf 3154239495)) (lf 1360112928808026126) (lf 16443416787) (lf 3522863)) (node (lf 30238650327047) (lf 16443187381) (lf 1585320401054597152) (lf 3391851)) (node (lf 121508719730837) (lf 139101174472861) (lf 9298240007368016167116) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 1597494) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 14832738445) (lf 16980549853)) (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 66526963769429) (lf 3473729)) (node (lf 84122774184073) (lf 66524816023607) (lf 1941733) (lf 3309941)) (node (lf 10671571086) (lf 106115490054320) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (lf 90068884478223274941366282) (lf 132506252353741) (lf 3424519)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 1810525) (lf 3408207)) (node (lf 32437673615379) (lf 1116998273120665752) (lf 132506789404873) (lf 10939924496)) (node (lf 35736342732817) (lf 1679561) (lf 139104664576181) (lf 133051511095326))) (node (node (node (lf 95117487743115) (lf 128655746220096) (lf 95117487743115) (lf 95117487743115)) (lf 7315234829) (lf 120410953392339) (lf 3473695)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 837768498751226002) (lf 139103322218709) (lf 3408225)) (node (lf 120407194820755) (lf 68723570860077) (lf 130307900334251) (lf 85772107743256)) (node (lf 434211) (lf 5973352521) (lf 13798705061769037660214) (lf 15033172003))))) (node (node (node (node (node (lf 286727) (lf 15704809578) (lf 286727) (lf 286727)) (lf 1482915) (lf 15638012103) (lf 8121032761)) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 133605092909203) (lf 3227941)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 139103053717661) (lf 3162467)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 62129722712141) (lf 102264782405656))) (node (node (node (lf 4764852231) (lf 11677769774) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 1679437) (lf 1990843)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 1761367) (lf 3211577)) (node (lf 118208171548823) (lf 3825655859) (lf 15101296848) (lf 3309933)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 1974385) (lf 10469425180))) (node (node (node (lf 9740205152083657170950) (lf 1876022) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 183623811121166) (lf 3187075)) (node (node (lf 114910844559503) (lf 128657491050586) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446929) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 84122707067016) (lf 106115288703129) (lf 128108608643271) (lf 3187075)) (node (lf 35736342749213) (lf 614467) (lf 7718199347) (lf 10603642910))) (node (node (node (lf 10403029131) (lf 128655343566906) (lf 10403029131) (lf 10403029131)) (lf 129205167055019) (lf 132505178546321) (lf 3424531)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 68725718605853) (lf 3277139)) (node (lf 85231410240267290920763402) (lf 1414163272302936090) (lf 136905372803273) (lf 13087408144)) (node (lf 53330676293657) (lf 1026937276964864194) (lf 9298276040562678857908) (lf 442403)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 15638012041) (lf 16712106216)) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 1744981) (lf 3162407)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 93091568025198314593337364) (lf 9298167940976811278492) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 110016824868412175078228012) (lf 119856968712216))) (node (node (node (lf 79187223900077411688054791) (lf 131953073193006) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1035923583015338118) (lf 7315628109) (lf 1135040162709586106)) (node (node (lf 711647915559436422) (lf 14362124374) (lf 711647915559436422) (lf 711647915559436422)) (lf 1450033) (lf 5839151127) (lf 3506491)) (node (lf 711652314142883974) (lf 3691405335) (lf 8929278099347788546210) (lf 3441009)) (node (lf 1288047087694594062) (lf 35738221944865) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 92919001391241) (lf 16241279030) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 6510223433) (lf 3293443)) (node (node (lf 114910844559497) (lf 138553095848026) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783081) (lf 50033349713947) (lf 3342661)) (node (lf 1269787) (lf 136902151184553) (lf 127558852821158) (lf 3416479)) (node (lf 53328528793625) (lf 1663171) (lf 16309313747) (lf 117658348077086))) (node (node (node (lf 11476787339) (lf 138550948364346) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 1080978823225868432) (lf 3244315)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 123709890978005) (lf 3359067)) (node (lf 120407194837147) (lf 846779546229620890) (lf 1925227) (lf 15369109520)) (node (lf 417827) (lf 127008023060679) (lf 991287) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 11677384750) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 7181393995) (lf 16712007864)) (node (node (lf 3154255887) (lf 15436636262) (lf 3154255887) (lf 3154255887)) (lf 1360113478899417126) (lf 7852466261) (lf 3408175)) (node (lf 17044108140551) (lf 16443154611) (lf 1585320401323098192) (lf 3309929)) (node (lf 121508719730843) (lf 139101174472885) (lf 139104396091565) (lf 128653061865496))) (node (node (node (lf 10134610055) (lf 12482723894) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 15906513101) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 14430126230) (lf 3375425)) (node (lf 48932092846103) (lf 35737953558581) (lf 958565) (lf 3539313)) (node (lf 87421510402190) (lf 1441187618913386528) (lf 132506990543024) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 62128917192781) (lf 3514795)) (node (node (lf 936845489248256136) (lf 128657893703776) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607919) (lf 1558295504352788506) (lf 3162443)) (node (lf 50029859676187) (lf 1116998273120764072) (lf 66528037642343) (lf 83572547584016)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 139104933028083) (lf 126454441230366))) (node (node (node (lf 7453250302387237781643) (lf 123158187999296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 63228026200147) (lf 3359007)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 63225878437907) (lf 121510733455517) (lf 3539291)) (node (lf 120407060603019) (lf 35738222026781) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 1466531) (lf 1035937878814244998) (lf 843863) (lf 14362632278)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628540203047) (lf 120410282221707) (lf 2072795)) (node (node (lf 3154370575) (lf 16107724912) (lf 3154370575) (lf 3154370575)) (lf 97318524510375) (lf 14295916693) (lf 3162419)) (node (lf 84023517546404981246148614) (lf 12685058197) (lf 15101296848) (lf 3457387)) (node (lf 846763051944411276) (lf 139100905971869) (lf 9298240007368016167084) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 14362001462) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 8707854109071898132620) (lf 16980549821)) (node (node (lf 79724190736521) (lf 123159932829786) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446957) (lf 53332287332377) (lf 3506497)) (node (lf 101715094462613) (lf 35737953542169) (lf 2007269) (lf 3211639)) (node (lf 10671538318) (lf 12953551032) (lf 7852679267) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 123709085556881) (lf 3211529)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 53332555817045) (lf 3457359)) (node (lf 50029859659795) (lf 1531963) (lf 132506789404841) (lf 95667175669776)) (node (lf 53328528777233) (lf 1745097) (lf 139104933028053) (lf 136350046027806))) (node (node (node (lf 95118293049483) (lf 131954281152576) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 133605092925651) (lf 3490079)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 1089970077883973778) (lf 123709890928797) (lf 3473761)) (node (lf 102815008776331) (lf 68723570860061) (lf 15906726059) (lf 86871619387416)) (node (lf 368681) (lf 7047094345) (lf 2039929) (lf 15033720928))))) (node (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 1417385) (lf 13490512009) (lf 8120901689)) (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 8929206034056162730178) (lf 3260709)) (node (node (lf 99516339626131) (lf 133057014022256) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 139103053652125) (lf 3195235)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 68726792478797) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 6241755211) (lf 1925339)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 5973401683) (lf 3359035)) (node (lf 118207768879239) (lf 3825655847) (lf 1859683) (lf 3285391)) (node (lf 990895282651824268) (lf 9298010295745849426076) (lf 1657386792527921232) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 15435874358) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 183623408467982) (lf 3195139)) (node (node (lf 97316510998665) (lf 131956025983066) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783085) (lf 1794139) (lf 3227973)) (node (lf 101165338640532) (lf 136902151184565) (lf 128108608413863) (lf 3219847)) (node (lf 53328528793629) (lf 680003) (lf 16443662563) (lf 102265185058846))) (node (node (node (lf 11476770955) (lf 131953878499386) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 132506252353681) (lf 3211543)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 68725987057749) (lf 3293523)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 136905372803241) (lf 117657408552976)) (node (lf 53330676293649) (lf 1630279) (lf 991347) (lf 1335350)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 1044949476249747592) (lf 136905574121656)) (node (node (lf 1140973575) (lf 15033983072) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 5973385299) (lf 3211559)) (node (node (lf 954862087519248530) (lf 138554706460786) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 9298154428528259072156) (lf 3178857)) (node (lf 86322065875085) (lf 103916399665309) (lf 139104396091627) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 133052584837166) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 14027432139) (lf 2072701)) (node (node (lf 783705509597364358) (lf 15369683030) (lf 783705509597364358) (lf 783705509597364358)) (lf 62125695688749) (lf 118211661586583) (lf 3522875)) (node (lf 963853893275631750) (lf 3691307031) (lf 827491) (lf 3457393)) (node (lf 1288047087694561294) (lf 11806208974138999439392) (lf 132507057856689) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 16643981366) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 7584096337) (lf 3326211)) (node (node (lf 792713258540826760) (lf 15033213024) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 1558296054712647754) (lf 3162439)) (node (lf 17044376608787) (lf 136902151184537) (lf 127558852591782) (lf 3473789)) (node (lf 35736342749201) (lf 1728707) (lf 1099011914909499570) (lf 119857371365406))) (node (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 1080987069898653840) (lf 3375389)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 123709890977997) (lf 3391835)) (node (lf 102814874558611) (lf 1548349) (lf 59930565173291) (lf 126453501706256)) (node (lf 811043) (lf 118210990497927) (lf 942183) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 102266258800686) (lf 1597579) (lf 1597579)) (lf 30239724216359) (lf 6107521035) (lf 136905574121656)) (node (node (lf 2080497675) (lf 15704342595) (lf 2080497675) (lf 2080497675)) (lf 1360113478899417102) (lf 7852433429) (lf 3457327)) (node (lf 30238650343447) (lf 12685090997) (lf 1585320401323098144) (lf 3342697)) (node (lf 103914386137229) (lf 106115557073053) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 12885426230) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 14027432077) (lf 1711436585126035516)) (node (node (lf 44533509398541) (lf 133055269191766) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446959) (lf 14430027926) (lf 3408193)) (node (lf 84626873552489231146975240) (lf 35737953558569) (lf 1876195) (lf 3178869)) (node (lf 87421510402190) (lf 1441187618644951072) (lf 132506722107568) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 62128917192777) (lf 3547567)) (node (node (lf 936845489248239752) (lf 131956428636256) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849681) (lf 121510733439131) (lf 3244363)) (node (lf 50029725442067) (lf 1116998273120764056) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 35736342732825) (lf 1646787) (lf 136905641320661) (lf 128653464518686))) (node (node (node (lf 9887797121270329483274) (lf 15369502784) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 63228026183699) (lf 3408159)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 121510733389981) (lf 3318163)) (node (lf 120409073885339) (lf 68723839311931) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 1859747) (lf 5973286983) (lf 843831) (lf 14630469667)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 129206375243915) (lf 2072763)) (node (node (lf 87420906365067) (lf 16241279043) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 16443482325) (lf 3309875)) (node (lf 87421443301523) (lf 16443220149) (lf 1843420) (lf 3506539)) (node (lf 990878240020267148) (lf 139100905906333) (lf 8855504637150434525356) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 14630469686) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 5436432399) (lf 139104664395965)) (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 35737416572945) (lf 66526963769417) (lf 3522881)) (node (lf 101715094462601) (lf 35737953443865) (lf 1892455) (lf 3252619)) (node (lf 87421510402190) (lf 12953551024) (lf 7852679251) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 96218878664843) (lf 132505178579089) (lf 3326217)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 53332555817037) (lf 3490127)) (node (lf 32437673615371) (lf 33539064487963) (lf 136904835915977) (lf 9664118800)) (node (lf 53330676293661) (lf 1876169) (lf 139104933028021) (lf 138549069316126))) (node (node (node (lf 112710479093899) (lf 133053792796736) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 118211795902611) (lf 3522847)) (node (node (lf 15944596496403) (lf 131957099724906) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 139103322218701) (lf 3490145)) (node (lf 120407194820747) (lf 68723839311925) (lf 1062978719843958954) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 8121131097) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208a489c4810961 0x163248ac76b0572 0xb1440c49178a66 0xadc3b149198572) (w 0x110248cc9190eba 0xf9c258491b889e 0x247e3a98674923b 0x248e0d589218d6a)) (q (w 0xed2492c7530d69 0x58c0d549279242 0x1afe32b86be9253 0x19f41db86550d79) (w 0x24b60b1885c9257 0x1a4a497c52b0a95 0x74c28d46938ea6 0x24ce48f86f89263))) (q (q (w 0x1d4c3534935835e 0x24de3a987288d4f 0x1c8a49cc6570cfd 0xf542c686c70e7e) (w 0x1c8e34987288b1b 0x19ea49dc2b7076d 0x146a49ec6970e62 0x6b249fc45903c6)) (q (w 0x250e0e9894182c6 0x25162f585f9109d 0x251445c85ed1079 0x17a42f68846928f) (w 0x213c2fb88fa9293 0x95c14b48fb9292 0x74c0e7876a9297 0x146c30585ac929b)))) (q (q (q (w 0x1ad437c8729076e 0x1a763a2869c8c17 0x253e0ff82f70d02 0x17924a8c3770761) (w 0x10d42d949538636 0x100c25b49558b6e 0x73408b81ae92af 0x256e18782fa92b3)) (q (w 0xd844aec6a70d69 0x257e0e983770766 0x25861da8921035d 0x258e3a5874d0df5) (w 0x4940de49658a32 0x6e4092883c92cf 0x221c3fa801c92d3 0x25b6092814492d7))) (q (q (w 0x229c41980a90039 0x19643a4496f9026 0x25ce38086fe92e3 0x25de28c89758d7a) (w 0x185a36ec7310db9 0x14e429e88ef069e 0x25e617083c08c2f 0x1b7a4bdc4610a45)) (q (w 0x25f634c86df8e02 0x1ada4bfc9330a31 0x724c0c74b0e9a 0x1bb24c1c17102ea) (w 0x261e37c89858ea6 0x1aa24c4c6550d59 0x263633b898b8e9a 0x216a4c4c9890de5))))) (q (q (q (q (w 0x260e42b87eb1306 0x1fe644587f90039 0x260c0bb816f02e6 0x222e4c2874882ef) (w 0x260e40988a70039 0x1fbe43787ef0039 0x1ff63fe888f0039 0x1fae42b87eb0039)) (q (w 0xf9242bc16702d2 0xefa4c7c4ff09f6 0x194c34b49918512 0x264e35d82990d2f) (w 0x60e0c280130305 0xf940c2c7ff0039 0x1a8e3a986a28fff 0x1cd233ac9370ce9))) (q (q (w 0x4c24cac5ad0cae 0x17e441b499781ea 0x17e43e6499990e2 0x1f9c00e499b8f8a) (w 0x195c34d47e79076 0x267e12f82a6933b 0xe644d0c2c7077d 0x20f419d88b89347)) (q (w 0x17e442848b990e2 0x1d2e3a6874a934b 0x236a32ac6550cf9 0x84a33ec8ab0bd6) (w 0x23cc4098833058e 0x269c1668832934f 0x22bc3fa8212934f 0x26a636183d48feb)))) (q (q (q (w 0x204e47988130425 0x26ae3e285ed0fb9 0x19460ff86510d15 0x6e2345c0a90375) (w 0x26be0bc89ad823e 0x12e24d8c0a9037d 0x22024d9c3cb079e 0x236a4dac8370bda)) (q (w 0x21024dbc8410bda 0xb541dd49b98bf2 0x25c64b886d89377 0x6e24c9c9930769) (w 0x1d4c36c49bd82f6 0x11144e0c6f9137f 0x2716230898e9387 0x1f624e3c74d0ddd))) (q (q (w 0x27263e987df138a 0x242a4e5c34f0295 0x212a4e6c83305aa 0x20ec4228851138a) (w 0x273e2ea860c938b 0x11144e8c6dd0cf5 0x22d42ac88b093a7 0x275e16d83be93ab)) (q (w 0xc74250819b021d 0xdd43df49d981da 0xdd443449db86ee 0x24ac0d749dd8f76) (w 0x1f8c40e801c93bf 0x12840c9810e8fc7 0x24f40d749e181de 0x11fc25a49e38532)))))) (q (q (q (q (q (w 0x17d42f788b693cb 0x1f540a987b493cf 0x14f430749e990c6 0x194c39749eb8a72) (w 0x237427288bc93db 0x10d42d149ef8f62 0x1d4c38c45a38a76 0xdf412b83648e33)) (q (w 0xd6c10483568ea7 0x81c106835886af 0x27c62c085b286b7 0x16dc2d984350b41) (w 0x6e24f9c20b049a 0x91417349f5824a 0x27e64c083b293ef 0xe9a4fdc7190e91))) (q (q (w 0x16d445a49fd862e 0x14ec2d049ff8892 0x280e4ae83629403 0x1d143214a058766) (w 0x7fc0048681140f 0x282e12b829a9413 0x190e32286430011 0x9b2322c74b0e55)) (q (w 0x1d3434a4a0d84fa 0xcec3cd46a98d52 0x25741b24a0f8672 0x8a60f882289423) (w 0x82417083a70775 0x95c4184a13840e 0x195c3574a1590d6 0x1abe35387488caf)))) (q (q (q (w 0x16b436cc9370db1 0x1cbc32986ba926f 0x1cbe09084b28ca7 0x1aac38ec7310e39) (w 0x9fc14282a6942f 0x286e11e82a69433 0x15da50ec2f306c5 0x285c1b24a1f84ae)) (q (w 0x1d3438d4a178aee 0x1c8e39182968e37 0x1b0c371c7450dc5 0x1b563a286d49443) (w 0x288e41682b50ee5 0x288a512c293056e 0x160c31b4a239232 0x28a62c185aa944f))) (q (q (w 0x1ea2515c4ef07c9 0x12641f24a2d86fa 0x185418d85e2945f 0x13b45154a318c1a) (w 0x28ce2e8860c9457 0x9342b54a358aa6 0x18522b5c60d0c22 0x99c1554a378492)) (q (w 0x168c14689909473 0x1a6e4ca869a8b47 0x1dfe3c4877f0039 0x26461e08317077d) (w 0x196632c87490c6d 0xf540048a070d85 0xbec18883bc8d87 0xbc4504499592b6))))) (q (q (q (q (w 0xc7c2f24a0785de 0xe5c0ce45e58c7e 0x126428f463f80fa 0x80400e4a3b896a) (w 0xef412283588403 0x11841f24a3d877e 0x183429e8a30947f 0x290e04f81ba9483)) (q (w 0x291629184330a3d 0x291e0dd80f50379 0x29261e082850779 0x292e45481590f59) (w 0x142e28583e10a19 0x1cca286c4590a35 0x120425a4a4d8e02 0x18341268610949f))) (q (q (w 0x294e16982a694a3 0x6b23a6c74d0ced 0x73c1b18a55931a 0x105c3614a5786ee) (w 0x100c2a744178826 0x26341b24a598812 0x29761c183b294b7 0x1bb22d0c4390b41)) (q (w 0x128a32cc4cf0cb2 0x270428a44af895e 0x15ca52fc44f0886 0x15642db4a618b06) (w 0x1bbe3a686ee94c7 0x1d360b184d31252 0x134a22dc45b147d 0x168251fc41502aa)))) (q (q (q (w 0x29962db85b10512 0x88c00e825f0425 0x18842454a67844a 0x24cc28d4a698c4e) (w 0x6aa536c1ad14d7 0x70c3bd4a6f82a6 0xbc02a4a718eaa 0x134a539c0d701a6)) (q (w 0x286c1554a7589c2 0x13444c385169437 0x1bfe52686fe94ef 0x6ea526c44f0b55) (w 0x113c28c4a7982da 0x29f604f81b494f7 0x29fe28d89c10881 0x169a535ca6b0355))) (q (q (w 0x113428d4a81889e 0x2a1616f83c09507 0xef2543c39b0779 0x1b341ea4a898716) (w 0x2a2e01f854c8d9b 0x12c2546c9810c6d 0x24cc0d54a8f87ea 0x12c401e84b49267)) (q (w 0x2a461be8362807b 0x2a3a549c6d90b4d 0x261c28c4a8f807a 0x153411f8614952b) (w 0x1b1c1ea4a978ac2 0x169c32286308d8f 0x153401f83f29533 0x15643064a9b8a96))))))) (q (q (q (q (q (q (w 0x2a7e37c8518953b 0x18d2550c16306cd 0x58c2694aa38ba2 0x1b2e36583d4954b) (w 0x1b04088867f035d 0x110c4e085188cff 0x2a9e22881d10126 0x146a510ca2107a9)) (q (w 0x1c0437949c39386 0xecc49286ec8de7 0x128e08584a28ddb 0x16c2492c6af0c69) (w 0x24c0d64aa98ab2 0x2ab61f384449557 0x6b2557c339076d 0x89a558c09313a6))) (q (q (w 0x7c4116422783e2 0x12261e78488845b 0x14b22f1c53d0bc5 0xf2c1f9452d83ee) (w 0xbf60fa82fc87e7 0x9a2245c3cf0915 0x7cc136426983e6 0x9ae0f9826a84db)) (q (w 0x8aa243c3cf090d 0xf2c1fa422b83e2 0xbee0fa82fa87eb 0x167a4a9c53d12a5) (w 0xf34210459f8a76 0xf361e684228843 0x1672211c53b0b35 0x7d44ad459b8a76)))) (q (q (q (w 0x256e1d58a228b3b 0x1792506c1f31419 0xf3c53445e5893e 0x96e0f5825a9447) (w 0x106a1f5c3c307d5 0x14c42ab441b878a 0x174e29a85d28aaf 0x11e217bc1ed05ed)) (q (w 0x7a41104479878e 0x14a60f785288443 0x28e2534c12113c9 0x1f2c4e44a398152) (w 0x26560fa89949393 0x147a4a7c1ed129d 0x7cc5334ab389fa 0x105e1e2841694cf))) (q (q (w 0x22326c64d0011 0x191c004464f8c9e 0x192632480088c8f 0xb2004c64b0011) (w 0x1994075402d8cb6 0x192e34081fe81d7 0x7fa32dc68303fd 0x1a1c0ff46658d0a)) (q (w 0x7fe34481fe8d03 0xf52186c6a10619 0x1b241ea46838d8a 0x1a1639e85fa87ab) (w 0x19a22fdc7410bf5 0x1d0c01646698e86 0x3ae3a180ea805b 0x19c2331c7310cc5))))) (q (q (q (q (w 0x1b0433546718e02 0x19ce36086728cd7 0x1b3a343c7450e09 0x1d1434646898e8a) (w 0x1a863a387068d1b 0x196a323c7470c8d 0x1d1c341465b8e8e 0x192639f86488d07)) (q (w 0x1b1a332c73f0cc9 0x1c9c38446c18e7e 0x1b1e39387128d8b 0x1a02004c7270011) (w 0x1c9c1ea46818e4e 0x1b2637b86e687ab 0x1b2a326c6f70c99 0x1acc32f46cb8dee))) (q (q (w 0x198635986608cbf 0x193a358c6b30d61 0x7c400e464f8d66 0x816102801c83e3) (w 0x720fbc1f70039 0x7d400e41f383e6 0x80e101801c83eb 0x72359c7c10039)) (q (w 0x202c00e46cf9006 0x1bde403801c8dcf 0x72380c7a10039 0x201400e4705901e) (w 0x763ad801c8e0f 0x84a007c00f0425 0x641094015802a 0x84e3f882128033)))) (q (q (q (w 0x14a629783c90a51 0x14b20c2c8910309 0x14f42f2452d8a6e 0x7de1e881f68bcb) (w 0x1aca109c8910425 0x225436746b38f96 0x1b9e45086e68d9f 0x1c0237bc89d0ded)) (q (w 0x228c38247018f56 0x1c1e44c87068e0b 0x1b6a00ec7650039 0x262c1b14709938e) (w 0x1c9e0ac8a908e27 0x7d2398c03907e9 0x135239ec015001e 0x17dc40a473f882a))) (q (q (w 0x16d23a1c8290e83 0x10543a647458872 0xed432985aa8e8f 0x1e8637781ac8eb7) (w 0x6b2389c7130ced 0x1fc622387c193a2 0x22c401c14d0375 0x2802403c4d3100b)) (q (w 0x202e2d885b70512 0x1942407c6ef09a9 0x222c26948918702 0xdf427281590c6e) (w 0x226455987a29133 0x105440b882d0b06 0x186441986231042 0x207441383e50c4a)))))) (q (q (q (q (q (w 0x2a723d1c6211056 0x17b440a48178bae 0x2a4640b88319062 0x5a40dd8063033d) (w 0x2ade1cb83be956b 0xf943a18a910f45 0xed23d1c81d104e 0x28fa548c3770ca6)) (q (w 0x27b42d54a3f89ca 0x2aee54683b49573 0xed255ec6450c65 0x29541b24abf855a) (w 0x2b0632786e894ab 0x5400c800f0fc5 0x2b0e22985aa8fc7 0x24c3e0c7c10885))) (q (q (w 0x2b1e04581bc958b 0x2b2604984530f81 0x2b2e40f85f91029 0x29923d1ca450f45) (w 0x105444c4acd8ab2 0x2aea568c583159f 0x16c42db8581055a 0x160c44c4abb8ab2)) (q (w 0x2b56311882095a7 0xab456bc36f077d 0x2b6e0e18ab095b3 0xeca20bc477082d) (w 0x222c2684add8d7e 0x18c44b8844095bf 0x19624b8c583082a 0x1342570c583082a)))) (q (q (q (w 0x16042da4ae38dde 0x18d2572c2ad0c6e 0xdf456fc15915be 0x2ba636e844695cf) (w 0x18d439385c309a1 0x6ac49083b28b87 0x20bc2f988149243 0x12da576c7a315d7)) (q (w 0xdc0f84aef8222 0x2bce236851c95e3 0x148257ac0a30379 0x13945734af78892) (w 0xef414282e895cf 0x1d2c3194af98782 0xb6c1c483be95f7 0x2bfe2c185a695fb))) (q (q (w 0x17142df89250e4d 0x11cc25a45bf89ca 0x2c060b18aaa8b8b 0xccc581c5d10c21) (w 0x13940ac85c2960b 0x2c1e32985ac8b87 0x13942684b09876e 0xab41df4b0b82aa)) (q (w 0x2c3e01c84b8961b 0x11e23f1c8270fc5 0x941f54a219442 0x2c4e09284b49623) (w 0x141e282850707c9 0x49425b87310379 0x2c5612781488e63 0x18c258bc1e50765))))) (q (q (q (q (w 0x11cc2584b198b06 0x2c762678b1b87ce 0x12dc25880f90915 0xfb42ad854a963f) (w 0x2c8e23984d09643 0x152a592c2e5077d 0x39c23c4b2787da 0x16d420485b29653)) (q (w 0x2cb609284b69657 0x14a423c86c90e15 0x29d4267857301ce 0x18c43a489850e32) (w 0xb941db8818965f 0x2ca42674b31855a 0x2c442204b2994ea 0x2cc43ae4b118886))) (q (q (w 0x112428984510b6a 0x1bc435f86dd1622 0x1b443728b290dea 0x2cbc2c3868307aa) (w 0xf5620a881b104a 0x2c42289c2e50b6d 0x1b94368847907a6 0x9407380090c8e)) (q (w 0x110c26984cf00b6 0x1be44df89850882 0xe4c00a40098a2a 0x161e17283c0804b) (w 0x1114220805d0835 0x600083ea904b 0x145a594c6510e2d 0x15324bac3b312ea)))) (q (q (q (w 0x12da598c551080a 0x25fc0d54b3387e2 0x2cde22d8520966b 0x2ce62a983e70a95) (w 0xef40a489d90295 0xf742018b1e93b3 0xf741f68b1e9677 0xf6c2ad880a967b)) (q (w 0x2d0608885c4967f 0x5240a580ed021d 0x2b8e57181aa9687 0x27c25a2c3dd1461) (w 0xccc1d949f1855a 0x13dc27a83e4968f 0xccc2e8860e89eb 0x1afc3a583b30c6a))) (q (q (w 0x112428c87030df6 0x1a4412d44f79576 0x4ac5994abb8cca 0x13de2ac84f69693) (w 0x1b5641286d51351 0x209622186d90b55 0xdf428c89630c6d 0xfc1134b4b89d6)) (q (w 0xeda5a6c54d0a96 0x15941f24b4f8666 0x2c9e2af8b2696a3 0xf025a7c6bf169d) (w 0x127c5184b53869e 0x2d5e2ac8a9d16ab 0x2d661ee85651461 0xef25adc2450fc5)))))))) (q (q (q (q (q (q (q (w 0xd3c30a4b5d869e 0x2d8654b8b4c96bf 0x155a5b1c3770765 0xddc1da4b658e2a) (w 0xf742048a3096cf 0x2dae2a9854a96d3 0x133425883e71235 0x28d42d344cd88e6)) (q (w 0x1d2c37e89ed0c62 0xc7c2f14a358df6 0x2dbe2ee860c96db 0x159c2d982450c29) (w 0xf74576458f8b1e 0x2dc64c484d095db 0x1462548ca910b59 0x2dd62c18b73946a))) (q (q (w 0x133a5bbc5dd163d 0x13364c284d3099a 0x6e220bc475082d 0x18845754475829a) (w 0x27e64fc863496f3 0x17643818b4f0c1d 0xb8c0f287e30a2e 0x16dc40c82ad05ba)) (q (w 0x1144416875d0a26 0x206c0048449089e 0x20c457585bb0fc2 0x1bb61bb86ec969f) (w 0x16e62cb82dd0b71 0x13325bdc37709ed 0x160c2d38729137e 0x13362708415089e)))) (q (q (q (w 0x133441685590e85 0x1d0e2a9882b1062 0x133a5bec6ff0a31 0x1d245978985091e) (w 0x28d431885410a2a 0x113c2c184cd12e2 0x133625284e1082a 0x16c41a885970fc5)) (q (w 0x2d3c22487811016 0x20c43f0881b0012 0x20ac20a8aeb0b76 0xf52004c83309c2) (w 0x130425e8b2f0b02 0x138420a8aeb0b76 0xedc4f8857287ab 0x1c0c37c86bf0e32))) (q (q (w 0x202c2dc875c8fc3 0x1f8428c844908a2 0x172c58987c303a6 0x2d343f188190a4e) (w 0xf543c08351069e 0x138420a88290012 0x185419985d9094a 0x18342e884cd105a)) (q (w 0x16ec41588330e86 0x2b2c3a0883115d6 0xf561b78adc8013 0x208c57586190011) (w 0x45c0d5400996f2 0x16e60ba819e899b 0x26575800915a9 0x2d6a3a0c44f15fd))))) (q (q (q (q (w 0x1d0e2d885b70b22 0x243d184090a45 0x1504414475d95d6 0x160c4b8854b1532) (w 0x171c291882b0806 0x18342e888330c42 0x2457587a30eba 0x14ac593475d9062)) (q (w 0x1d763ae88208f87 0x1d763ae862315d5 0x243ae84490a45 0x17643a1880a8ebb) (w 0x116c2b2860d0c2a 0x209c40e875d105a 0x2bac3d183db15da 0x147a3a1c8310012))) (q (q (w 0x1d0c004875d89b6 0x170a004caeb0c32 0x2db41de45c386fa 0x1f862f086108e87) (w 0x194240cc1630361 0x253a40dc2bd0582 0xdc113481d8602 0x1b2c39d85d29043)) (q (w 0x18c418584950e77 0x121425a430b8c6e 0x208e12285b6892b 0x185217dc31105f5) (w 0x89a188c56106a2 0x1bfc2d64827847a 0x143622c850d1053 0x1d32415c98906c9)))) (q (q (q (w 0x127c1f2482d822e 0x20ce36f871e9063 0x152a4b8c7a1147d 0x188c51849898ab2) (w 0x20a6414851a93e3 0x1342565c44f0b59 0x25cc53d4ad582b2 0xec07c81f095bb)) (q (w 0x7140dd87c495d7 0x2cbe2f3884e95db 0x213a5a7c1670fcd 0xa4c0574b5b8682) (w 0x13844bb8b6696f3 0x2e0616982a896ff 0x134a5c1c253054d 0x5a45a74b85882a))) (q (q (w 0x2e1e3298a28969f 0xd06261834112e9 0x2e260ad815f0c9d 0xdfc1d983070c69) (w 0xddc5088b66860f 0x5740b0864c9423 0x140427e83e49717 0x6400a87e6971b)) (q (w 0xa7c4134b8f908a 0x3c5c74827806e 0x2e462938b6a971f 0xa9a052c0a50551) (w 0xad45bf4b9385ae 0xb2c1534b9583ce 0xaa450682aa972f 0x2e6616b82a8941b)))))) (q (q (q (q (q (w 0x6ea5cdc2230a99 0x5e43f34b9d82d6 0x27042214b9f82fa 0x2e3e4228b8e9383) (w 0xb7c5d0c34b0781 0x2e9616c8ab69747 0x2e3a5d3c3930779 0x69a5d4c3970726)) (q (w 0x29ca5d5c1a301de 0x2eb606b824f081a 0x18c25d7c2430455 0xe425b46098c12) (w 0x88c1514bb1837a 0xe241c38b8e9767 0x2ede0ac8752976b 0x2ee61a2834b171d))) (q (q (w 0x1e7a5ddc1550359 0x1abc5134bbd83ba 0x18325dfc37d0ea6 0x2bac25b4b5596aa) (w 0x1a6c14c4bc18962 0x28a412b87228d37 0x2f0e09587fc8e47 0x26f20fac0f703e9)) (q (w 0x9cc50449bd8252 0xb145c38b6684e7 0x2f1621084d8970f 0x2f1e0f981f10555) (w 0x152c2a88243044d 0x2f2635483608487 0x1dfa5e5c1290371 0x68a5e6c78b0252)))) (q (q (q (w 0xfb41f24bcf89f2 0x87c10c8a0897a3 0x87e2758bbe8433 0x154c2e88abd0b51) (w 0x23ba55ec6150c22 0xadc55749eb93d6 0x2f5604a829897a7 0x2f5e01b80390aa1)) (q (w 0x2f660058013025d 0xd825edc5590a99 0x62a5eec2ef06f2 0x1d6207fc15701fe) (w 0x20da0abc095013a 0x234a5efc8790bee 0x11125f0c8410bee 0x114c2d643e987d2))) (q (q (w 0x212c2fb88f697c7 0x2f96229876a91ef 0x270622789c10a35 0x21d43e481d10ec5) (w 0x2fa62fb88e097cf 0x2fae2fa85f71079 0x2fac45885f9108d 0x20fc2fc88a897db)) (q (w 0x23f42fb885097df 0x2fce227844297e3 0x21fa5fac09d0f91 0x1b9a5fbc77505a6) (w 0x2fe64758015001e 0x2fee16682c7001d 0x218400a800f0fd5 0x48c05581bc97fb))))) (q (q (q (q (w 0x30060bd89ac97ff 0x300e26987090885 0x3c0f981f10545 0x2bc2602c213002a) (w 0x2bc615382a300d6 0xbf25fec01917f9 0x3012603c36d0c4a 0x12642454c058032)) (q (w 0x5435944d789ae 0x110a604c7d3001e 0x1b6620a8a290db2 0x30263e980191811) (w 0x3c00a80190fdd 0xb2c5784c0b90ee 0x303e05587ee981b 0x16cc2db84351401))) (q (q (w 0x2a405582049823 0x303e0548c0e9827 0x153260acb3107e5 0x8fc1514c178a56) (w 0xf9c2a84c19848a 0x122624c84889837 0x1efa025c04b0289 0x1ff260ec4e109c6)) (q (w 0x307e42e817d02f2 0x146a5becb7d0b59 0xf842354c21889e 0x309622d85b69847) (w 0x8aa613c9bf0885 0xa9c15180ab047e 0x194438685289853 0x1c3620a84408ca3)))) (q (q (q (w 0x2f2a615c4150885 0x10dc0d34c2d82ce 0x2f2a617c5010a42 0x2a400e4bcb82f2) (w 0x1bc2618c0ab014e 0x2ba626783e715d2 0x6fa619c5470c19 0x233261ac12b0072)) (q (w 0x307660e87af09d6 0x30de28f8a450a1d 0x30e61b680f7180d 0x52261dc0950ebd) (w 0xef261ec1230092 0xdac1554c3f870e 0x310e1b48c189883 0x6740d0843b010d))) (q (q (w 0xf6c1ee850e988b 0x27be60e89ee8a1f 0xf02623c50f0a3d 0x160c3eb4c49869a) (w 0x12d401e812c9897 0x1894296854c989b 0x118c1f24c4f8c52 0xec1544c5188ba)) (q (w 0xf746114c53806a 0x11bc1ed84709847 0x11c62fc87c488df 0x3064154806d04d9) (w 0x8fe122823f040e 0x2cfa62ac04f0289 0x2cfe1ee83d708b6 0x111420080210089))))))) (q (q (q (q (q (q (w 0x8622880bb0a36 0x2dc2022c5590b65 0x17cc3e240bb82b2 0x183a62bc7db16e3) (w 0xd343074c59862e 0x177c62c864098b7 0x317623283e498b3 0x30da62fc5590fa9)) (q (w 0xfd2630c51f093e 0xfd62458b1f001a 0x1f3a631c2570ae9 0x15842a64c6589c2) (w 0x31a64be829898cf 0xe92635c0730311 0x19021d1c3a3041a 0x2f021d2c507073e))) (q (q (w 0x10244184641807e 0x20c62918a450a3e 0x31b61ee83e108d9 0x2d545188c6f8a3a) (w 0x5ec0bf81f098e3 0x31ce20a890482f7 0x31d62588405151d 0x31de16383990775)) (q (w 0x14a63cc06d0545 0xe4c6044c7b8816 0x31e41544c7d872e 0xb8416d8c0898f3) (w 0x26ac2fb8c5e98ff 0x119c0ab4c5f8f8a 0xd341a38c089903 0x321631087da9907)))) (q (q (q (w 0x3042643c129178d 0x7042664c898ace 0x1a0c0038220899b 0x155c38787110d1a) (w 0x2a22003c531046a 0x101c029468d869e 0x1d640f387d09917 0xb6c5c7494d929a)) (q (w 0x113c4254c8d85c2 0xb6416f8b8e991f 0x116c62882e89923 0x3256084814a9927) (w 0x2f3a64bc09d035d 0x48c3f34bcf82da 0xf442964c99823e 0x2bae1e78aea8a5b))) (q (q (w 0x168226bc0fb09ad 0x25345f345a18a76 0x1cf600c873c929b 0x2d625f3c12315e9) (w 0xf1c5104b5987be 0x1cee29a873a9443 0xe92418c5391061 0x81c64443a5841e)) (q (w 0x8660f482189913 0x2c6058800b0165 0x27c2059c2130e79 0xdf42df473d8c3a) (w 0xd060f283408b7f 0x1efa2cfc2830b3d 0x2ff24f8c8dd038e 0xd45874bfd90c2))))) (q (q (q (q (w 0x41c0b38c44961f 0xfca622c0130726 0x151c5d74a8b9516 0x25cc28b4c9b807e) (w 0x327e2288778993b 0xa8c63c828304d9 0x14e429d85b29943 0x32963a58a269947)) (q (w 0x160c2ba4ca78df6 0x32a60ec87a88aeb 0x6ea655c07115e1 0x32be0548cad82d2) (w 0x2bca658c28b077d 0x2bce1ee83e10932 0x183a594cb290aad 0x29c0de4cb3863e))) (q (q (w 0x32de00c8bc6996b 0xb341098bfb002a 0x643824bfb858e 0x32e6477800f002a) (w 0x15260acc150aa1 0x640fb4cbb881a 0x14de29b800f002a 0x178a65ec01903e1)) (q (w 0x114c3ba45e38936 0xd3416683ba997f 0x329e6538a7a9983 0x15da661c1150c9d) (w 0x2a8c3084cc5882a 0x289c3228a289547 0x146437f8a28998f 0xd403586b29993)))) (q (q (q (w 0x33362298cc69997 0x333e3ed86210fad 0x33461a685610c29 0xf0428f824713b1) (w 0x316c1a3853699a7 0x4ac5e64c5b8c1e 0x643bf4bcd894a 0x1e440078791002a)) (q (w 0x54007870699ab 0x7ca66bc8e50032 0x211a66cc019001e 0x33764268cdb8bde) (w 0x2d3266fc1530f5d 0x17cc5fc4ce18ab2 0x17f44f580190c32 0x2e3c1de83950732))) (q (q (w 0x27ae1de83950732 0xef42b3863d0c1d 0x1754307463d93d6 0x27ae12b8a168bab) (w 0x337a50bc4151179 0x263c28f4cdf82c6 0x33962f987e699c7 0x1b9c673c5f3171d)) (q (w 0x33a600a8019001e 0xd345c785f70d9d 0x2e3a675c63d068e 0xd1c1a68ced8bee) (w 0x33ac00788e10c7a 0x33ae31e834d068e 0x2e3c6758be90029 0x2fa631e8347069a)))))) (q (q (q (q (q (w 0x2fa400c8ced11c1 0x338431e8347069a 0xd1c1a685370526 0x328c6024be98c7a) (w 0xd1c5f487e305aa 0xf231ec63d069a 0x20f23f1c011145e 0x23e2517c8b70be6)) (q (w 0x2fa666e85f30bee 0x1e4a66ec5f71161 0x17dc4614ceb8bee 0x20d412b884899db) (w 0x33c6219846a99df 0x18f631e839913ad 0x2102679c5f3107d 0x3c3fe4cf58be6))) (q (q (w 0x1d5267bc0150032 0x21a67cc1dd03b2 0x21e0d381a100ca 0x33ee48685f3109d) (w 0x33f62f385ed1099 0x443204cfb99f6 0x58c3cf46418016 0x5543d34cff82b2)) (q (w 0x340e61588489a03 0x34160e481cd0ed5 0x341e14b893d1281 0x33da684c0150039) (w 0x3c3674cf791a2 0x342e47080150032 0x110a5fcc01917f1 0x341a4bec29712fa)))) (q (q (q (w 0x100c4894d0d8122 0x29ec04e89349a1f 0x344e0a984cc9a23 0x1f4268ac24519ed) (w 0xd40dc4d17813a 0x346e15b83b49a33 0x347619c81cb0765 0xd841b1805f04b5)) (q (w 0x150c11a855684b7 0x2c1a4812c846b 0x2744f145438026 0x206604e881893c7) (w 0x6840ce80830a11 0xad404889de9a3f 0x17cc2fc88b69a43 0x184441886149a47))) (q (q (w 0x102c06180529063 0x14f429c860c8187 0x289448c887c8a7b 0x212410e88f49a4b) (w 0x3182693c2991296 0x2542630c51f0c76 0xb4c1df4a8d951a 0x34ae0538b929a53)) (q (w 0x134a696c2d9077d 0xa240694d2f9056 0xdfc4484d31851e 0x22460b4896a86ff) (w 0x22440dd4d3397fe 0x34d62278a289123 0x34de27484e70d99 0xa52541c4bf1505))))) (q (q (q (q (w 0x100c54d4bc99792 0xffc28d4a9b8a96 0x34d22d3c4570b4e 0x145269ac6bb13da) (w 0x34d41da45158c12 0x34d60b7896a8c13 0x26b269cc0790339 0x94c1b34d3b82ce)) (q (w 0x34fe05381ba9a7b 0xa9a2c6c42d0b19 0x138428c426784ce 0x193c36983ea9a83) (w 0x35160b48a429a87 0x27e43a886071939 0x17fc4ba4c9d8c6a 0x190a4bacc9d0c02))) (q (q (w 0x1564307415f82be 0x319e1118c66993b 0x351e02282831821 0x96a6a4c2ad12a1) (w 0x13f4628425b8d22 0x20f2348c5230a3e 0x1a443d64d4b99ba 0x73c0e28d4d8ece)) (q (w 0x1adc65288b49a9f 0x74c27083b309ee 0x22bc6a783b2994b 0x353c4944d51910e) (w 0x247c3538363065a 0x32944558d510d6a 0x22bc4a385f71162 0x58c1bb883d110e)))) (q (q (q (w 0x7146a688aa994b 0x221c45781d3039e 0xc9438989289a9b 0x58c6528d4d0652) (w 0x188c31088a91166 0x1f344388377107a 0x1c4e42c883d1a46 0x2f8a652c4f71169)) (q (w 0x34ec3d64be3858a 0x25ac0f081db0f16 0x29c05580a90ece 0x353e038896a9a9b) (w 0x354608f81670369 0x1d2c3328a2704b5 0x1bec15e83250cae 0x113c53d8b7f0e06))) (q (q (w 0x1fcc45684f7116a 0xcd419b84e106ee 0xa9c6298d4e84b7 0xa7c2a7466581ea) (w 0x114c4ea88b50b6e 0x110c4a383e70892 0x29c3b38415088e 0x26fc29f88a90116)) (q (w 0x13845138ca4853f 0x18dc2b884d298a7 0x200c1b2875d194b 0xa7c4a38c531156) (w 0x1adc35389850e96 0x22a41bb83b30d6a 0x20c412d88aa853f 0x221c14f83331172))))))))) (q (q (q (q (q (q (q (q (w 0x22a44388293107a 0x352c31088b30c46 0x1e2c69987ac84b7 0x6ec07a81e103b6) (w 0x28a214fcd4d037a 0x13844f688ab15ee 0x254454686bb09b6 0x22e2401c58306ee)) (q (w 0x160c4018333157a 0xa7c3b382d7116a 0x6f40dd8665055a 0x22a4459825b1a9a) (w 0x21c41bb86230c42 0x20f4691871310b2 0x19961298a5284b7 0x2e0a389c3970fe9))) (q (q (w 0x200e0d683650116 0xe4c418c3450779 0x2a3637c8a7a9173 0x200a57bcb53128d) (w 0x2af2401c9390cae 0x1fd42c18947068e 0xb5416682c7116a 0x31243894abd855a)) (q (w 0x1eb25c1c3bf1322 0x1bd44a38b83147e 0x58c4598abd1006 0x200e31086231152) (w 0x1fd455ec347128d 0xefc1de82cd058e 0x96c42c880306de 0xe4c38948038f9a)))) (q (q (q (w 0xefc1e0823f0e27 0x20f44018d2298a7 0x34ce4c681b09007 0x22e43d64d4b86ca) (w 0x1fd40e481c30f16 0xb3416982c70ece 0x1f344018af71a9b 0x18846294af784b6)) (q (w 0x2bdc3c581c10f5a 0x200c12d87cd1a9a 0x3332401c83d1a46 0x188445488b309ca) (w 0x22e43d6837d0c46 0xb5445a82ad10b2 0xb1c3fa82d30ece 0x184257bc25b059a))) (q (q (w 0x33362ec8c53868e 0x4bc01dc03b1419 0x304c0dd81bd02d2 0x2b3c3d64d4d988a) (w 0x22a445985831a9a 0x221c57b86230c42 0x1fd4169880310b2 0xb5445a82cd058e)) (q (w 0x11646a0480384b6 0x2bde1a38ba6959f 0x200e41e88031a45 0x1d242218a2713fd) (w 0x134c37889850dba 0x2864272808b082a 0x1fd43d68a4b051a 0x22a4459823f0e26))))) (q (q (q (q (w 0xdbc42c86230c42 0xefc1e089911a46 0x96e12d883d1006 0x190a401cc510a45) (w 0x205c1f249ff8236 0x350604c86429433 0x1b0a6a6c6211165 0x125c06d802307f6)) (q (w 0x146431a842b00b2 0x62c0d681ab0a2e 0x19544b98749031a 0xd8c35686a70ce2) (w 0x1661be815309d6 0xfee0b184e11669 0x10ae0b186231151 0x22ea338cc49128d))) (q (q (w 0x67212dc25b0c32 0x102c2db46c3850e 0x247c5554d4f881a 0xb141da8d538d6a) (w 0x355e56e86bc9aab 0x2b526acc037175d 0x96c5174ad589c6 0x356e0a9836284b7)) (q (w 0xecc6aec32506c5 0x6000841a9abf 0x1c0c20dc9391555 0x177c6294d618a32) (w 0xa54195836098a7 0x353612b8d4c9ac7 0x22d44ea88171849 0x35964588887115e)))) (q (q (q (w 0x359e41e86211a45 0x358e34986a71ac5 0x254419283271791 0x2f261bb8d630d6a) (w 0x16dc21a84651431 0x22d44ea8767008a 0x2f2415682b7056a 0x348c6b388b304ae)) (q (w 0x22bc4a38cdd0a7e 0x207c41e8859110e 0x286643888bb04b6 0xd9a0adc15b02bd) (w 0x85c325815b1a66 0x57e10d832f0656 0x86e1af832d0361 0xa6a1afc11913fd))) (q (q (w 0x352c355832f0d2e 0x86c1b349ff86ca 0x1a5434c898b0caa 0xdec1bc815f0536) (w 0x22b4442809d13fe 0x1f34215883d0fe6 0x96c45d881f1a9a 0xef20afca2f10b2)) (q (w 0xb6c38987f5068e 0x22d410dcb8305c2 0x22a452584e1144e 0x1d241568d6286f7) (w 0x188c525837b1706 0x33221bdc83d1166 0x1d9c22c84db03c6 0xa1c16c88b50346)))))) (q (q (q (q (q (w 0xd343c587f505b6 0x1eb41568347069e 0xdbc1be83bf077a 0x1884459825706f6) (w 0x96c40f8859029a 0x251c45d88ab1432 0x10ae270863486f7 0xb8416d8c5b1699)) (q (w 0x160445a89d5008a 0x18d431b8a270ba2 0xab414b47f39162 0x1eb453c8b830116) (w 0x1fcc27084eb1152 0x1a5c3a486211166 0x207c1b286ab0d4e 0x207c6a6883d0bee))) (q (q (w 0x29e456788a8915b 0x1c8c399808b12e6 0x116445981e31452 0xb6445a86210ece) (w 0xd343c587f505b6 0x1eb41568347069e 0xdbc1be83bf077a 0x207c42c837b115a)) (q (w 0x28640af88bb04b6 0x20f469189471156 0x1d9c01880ce86f7 0x27f415c812f0516) (w 0xf046b281bd148e 0x22c5c183bf16a6 0x95c14a829b055a 0x251c2fb86211166)))) (q (q (q (w 0x57c1bd8a19107a 0xa2e12d881f10b2 0x1d24399c75d0fe5 0x1d2c39947f38d4e) (w 0xd84195828b0d2a 0x22cc12b88bb0fe6 0x20f44a385f70c42 0x207c42c837b1432)) (q (w 0xcac1b3473384b6 0x6ec145814d0657 0x1cd4045899d0cae 0x148c2248a290e46) (w 0x1eb4156821b116a 0x1ccc1b7837d077e 0x251c31088b304ae 0x22ec12d881f107a))) (q (q (w 0x57c1bd8a1910b2 0x348c30c883d1a46 0xff42ab415f907a 0x9d413c85ab0b52) (w 0x96e23385208437 0x34ba145c34f0c21 0x14ac60a437b882a 0x1486652836487fb)) (q (w 0x131634186eb0989 0x14ae1bb82b70c11 0x16d42db859716a1 0x182622f8c5c8b2f) (w 0x39440e45978b2e 0x34a072c36506c2 0x138453d46eb8102 0x31e413682a28e67))))) (q (q (q (q (w 0x25420a897c8fe7 0x156c23285b6903b 0x216604e89408ab7 0x287a456c6e908f1) (w 0x116c29149d5882a 0x1aa41b249ff89fa 0x1eb2354c2571296 0x25414b4a1983b6)) (q (w 0x13844654a1f856a 0x24d428d4a2f9222 0x292e2f58880926b 0x24f60d7893d0535) (w 0x24ca5a6c2a90011 0x24ce53b8517095a 0x24cc25384a915c5 0xa3414280448953))) (q (q (w 0x29de18a86109267 0x2b8e42385591095 0x1dca206c40d00a5 0x153a5a8c451089e) (w 0xb241534b838ac2 0x2743e24c5d84ba 0x283c5ad8782994b 0x84c00a8cd8941f)) (q (w 0x177c1a4861096b7 0x2fe64758bf89993 0x293266ccab90cf5 0x113c43e4a4d856e) (w 0x293437f8a7a99bb 0x29ec37f8a809a67 0x2df62278b7c9a97 0x1da26a6c41514e9)))) (q (q (q (w 0x16d26b1c77909c2 0x1f7a678cb2b19e2 0xcbc14c4c6598ca 0x231a6b2c6b50d26) (w 0x1dba6b3c7b902aa 0x1dda6b4c75f0bee 0x17b441f4d6b8bda 0x17b44284d6d9196)) (q (w 0x17b43de4d6f9222 0x35ce49c8bba9ae3 0x2e52254c1630951 0x2e563af885108a2) (w 0x87610e8c6907d1 0x1d7a286c5530a19 0x17dc4314c699ad6 0x35c66b887a49aeb))) (q (q (w 0x1852010c65d0041 0xf2c2a5465d8ab2 0xb7437543d187a2 0x34d60b98d348dd7) (w 0x34226bbc37f1a6d 0x622684c00f0032 0x20d26bcc00b001a 0x20c0cf4d7b82c6)) (q (w 0x10f45d58c6a9afb 0x12a627084a89757 0x278a50aca151205 0x277a635c3270652) (w 0x1ad45a34d659aca 0x35fe333811c968f 0xa6a6c0c4e112e9 0x357a0f4c1eb03d2))))))) (q (q (q (q (q (q (w 0x19dc48f898b0d6a 0x2eae5d581a29abf 0x39c324866d02c9 0x19264d288ba82cb) (w 0x19b60ef81e70ead 0x13424d2c5f31909 0x184220bc4d3082e 0x512642c3490bb2)) (q (w 0x28c0da4d838942 0x42c0a541b58246 0x3c00c87009b0b 0x17c447c4d87802a) (w 0x29f2458c9e71162 0x6437b48f982d2 0x30424f3c015001e 0x231253ec5b3051a))) (q (q (w 0x22c26c4c90509c2 0x176430748b18c32 0x36363848aa49b17 0x2a826c7c1c70f51) (w 0x164c5544aa184ae 0x364e14685b29b23 0x2d6a6cac88b0c61 0x17cc66d427d84fa)) (q (w 0x36660e387a69b2f 0x1bd26cdc1530359 0x5545644d739ae6 0xb6c29b4d9d882a) (w 0x2ee42f68cb89b3f 0x2eea6d0c3450696 0x1d5a5ddc4e312fe 0x232a6d1c1c703a2)))) (q (q (q (w 0x240c48887bd176e 0x27c43ef4bb790d6 0x219c12b88fe93e3 0x35ce6b98a3e9b4b) (w 0x2ef66d18bbd0eb1 0x36824d2c9a50f89 0x17b44354da1869e 0x70c3d84da7906a)) (q (w 0x36ae3a48a269b53 0xef26d6c3891a59 0x7343c34daf98fa 0x7943be4db183a6) (w 0x17b44844db383a6 0x33ac3c14db59096 0x5400787f899d7 0x71c3bd4db78032))) (q (q (w 0x7643cf4db9839a 0x279a6dccdb90efa 0x58c43548e791ce 0x23046db49e79196) (w 0x1ddc26187549b6f 0x36ee28b851908a2 0x36f63bb85eb0ecd 0x36fe3c581e30ecd)) (q (w 0x1d5a6e0c76d1a11 0x33e667c877b03c6 0x370e66a81d91b0d 0x239a6e2c3991a59) (w 0x31226e3c2d905ca 0x78c3be4dc985be 0x7343aa4dcb83a2 0x1da26e5cdcb0eb2))))) (q (q (q (q (w 0x7643d94dcd812a 0x2e126e1cdc319aa 0x432377c1ad0dde 0x373e0ce81a30942) (w 0x1b0a6e8c2d90771 0xe5c6e846c3872e 0x374e21985089ba3 0x2443b481630ec1)) (q (w 0x926eac1af0356 0x11443ba4025872e 0x270604e89c09baf 0x376643682571209) (w 0x24d604e844f1269 0x309e37c8451184d 0x54109800f1979 0x376e2ae8c10997b))) (q (q (w 0x1f626eec20705c2 0x22e46844ddf889e 0x34260e88da30eda 0x1e6a6d1c0250771) (w 0x2ce42d64de18bce 0x17a43c94b39888a 0x24a43d74de38f36 0x1ecc6c34de594de)) (q (w 0x379e51388c69b0f 0x6ea5a5c5831695 0x34c26f4c09f02fe 0x108e2cd8423086a) (w 0x34c616d8d93077d 0x33c069840b00a9 0x275e1cb89d69b27 0x1dda6f5c1690371)))) (q (q (q (w 0x93c65d4ded812a 0x30e01780c29977 0x332a692c2931a49 0x4945e64ccb8366) (w 0x371e16f8dc6979b 0x2cfa39ec53d0e79 0x8346224b3f87be 0x334e1a58cd2988b)) (q (w 0x2ca21efc3df16d1 0x14cc2c645318a62 0x2ca60e78d208b1b 0x1625b4c1c31b39) (w 0x7f410d4059838e 0x281e0f68a068437 0x332a2cbc20f0b2d 0xb742cb4ccb81ea))) (q (q (w 0x165e0e38bba85bb 0x2d6a5ddc4510885 0x78c3c24d218506 0x1be46dd4d9d8ec2) (w 0x37c60ac87b69bdf 0x26226f9c58311a9 0x1ff2545c5591516 0x5643df4df59a8a)) (q (w 0x37e60e487569bef 0x1df26fdc3971971 0x7043dc4a7194e2 0xe1c5fc4dfd8fb2) (w 0xe4c67b4bf98712 0x29c40e08df89bff 0x194629786509bf3 0x230a391c4530e45)))))) (q (q (q (q (q (w 0x14a461c7b502b2 0x36a43e84d4f9a9e 0x52a5decbbd0ed6 0x145a6d4c52318f6) (w 0xb4c56b4e0189c2 0x26861cb89a095af 0x1ec26fecdfd0f2d 0xf9c5774e038382)) (q (w 0x1f7c049877895df 0x1c8e15c87229c0b 0x31426adc37d1ab5 0x2f4251dc9b31476) (w 0x381e4d984b7148a 0x13b42778b3f07c9 0x13941bd44ed8c4e 0x1f3c12b837d19fe))) (q (q (w 0x1f1c3cf87df0fae 0x1a3c001822089df 0xe0f6865b129e 0xc297853318c5) (w 0xa6c13a83030462 0x95c4a58aa106ca 0x19ec4c5871b0d2e 0xdb2001c1630cee)) (q (w 0x7543ac41ed82e6 0x8866fc8a710f3e 0x2e12118c2cd0781 0x5642718a7b130e) (w 0x1f5453787b48537 0x27400188588607 0x14be42c87d08007 0x99a299cc131959)))) (q (q (q (w 0xa046c942678142 0x36cc3e44281854e 0x78c3b1468f9b62 0x303c0f38c3094e3) (w 0x214c0f287849543 0x303e6a286f6967f 0x24ea631c44f0e19 0x20a438186050d7e)) (q (w 0x24ea302c2b70a36 0x180c30385ad0ca6 0x29c43c34829856e 0x363e6c787c894e3) (w 0x2a3626889851519 0x363c0ef81d30f3d 0x21e40e987d49b1f 0x1fbc0e986b29bf3))) (q (q (w 0x382e384870c9c13 0x5e60bc817d0e09 0x3836270837712e9 0x383e0f381e50ea9) (w 0x19b43d481dd0ec5 0x38460ed87008cdb 0x267e5fd899f0029 0x5125fdc5d70ad5)) (q (w 0xf2c258449d893a 0xf7c23643cb879e 0x14e429d85b09c27 0x16c62d085b48a73) (w 0x2f1600980f51789 0x1c8a70ac453170d 0xdd43544e17812a 0x1d7c40a8835012a))))) (q (q (q (q (w 0x1d5270cc7a51092 0x4ac57a4e1b83b6 0x2c4c26b81b895eb 0x7843ab4e1d824a) (w 0x4a424a4e1f83ae 0x386e70d877a892b 0x12ca710c2c5198d 0xb1456143ef87de)) (q (w 0x2b0e1c18a268967 0x17962f289530779 0x11f4308859d0b9d 0x2f8c42549538bae) (w 0x2b0c4364e238ebe 0x2b0e3d3886510ce 0x1534712c23d1911 0x38a66708e278ab2))) (q (q (w 0xf02715c0950d51 0x2a3a716c99106b2 0x1852717c81708fa 0x2a5c2ac85e106a6) (w 0x127c2e74e31953a 0x2e3428f4e338932 0x291c09781bc9c6b 0x2ec60958bb09c6f)) (q (w 0x1b9a71cc4030961 0xd6c4fe4e3b82fe 0x6f21adc3c1077e 0x194c1d849fd8246) (w 0x38fe0be8a429c7b 0x21444258a911069 0x52418c810e9c83 0x2854508410f828a)))) (q (q (q (w 0x390e2f6891110d6 0x30dc0c3812913c9 0x256c66388e693cb 0x260c230846306ee) (w 0x2f1c10282030e0e 0x6cc3ff87eb0402 0x1ffa0d9c4490256 0x12dc0de8e458072)) (q (w 0x13f40b381b312ae 0x6ce21984db13ca 0x20fc41a87270f49 0x1a8c3538331138a) (w 0xc8c17683b70d6a 0x286c1558015042a 0x1ac0388013181a 0x16941d581690746))) (q (q (w 0xcc47218e188663 0xcc62338169029a 0x105412b83771a5d 0x1dc43b487790ec2) (w 0xab41538009056a 0xcc470f8e1a8747 0x53426d84670746 0xd5c035807102d2)) (q (w 0x2122198ca0f0756 0x285412b83578bda 0x15241d1c2ab0012 0xd8c1b282ed1c66) (w 0x1a9c3a58ac313b6 0x136c1db86b50d6e 0x1a8e31286210c32 0xa9c00482b71b69)))))))) (q (q (q (q (q (q (q (w 0x280c1d849c5855a 0x75c3d34a0393b6 0xe8c1b24ac38f0a 0x1ad471986a70a92) (w 0x276c50183b105da 0xcc44e286a31586 0x44454784b1141e 0x259c1f184990942)) (q (w 0x143c61b8c61037a 0x6cc0b4807100d6 0x53431286210c32 0xd641de41b38a46) (w 0x4ac10082050fde 0x12da176c1bd12ce 0xbb466589571c8a 0x279427e8167032a))) (q (q (w 0x26d2176c4330352 0x1c40098af105aa 0x240c6f686a88663 0x2124715875e86b3) (w 0x35ba1acc3590bda 0x20721d1cd7106fa 0x24143bc88cd1bb2 0x119c1d183588d47)) (q (w 0x1aa67058b8486b3 0x38b240ec85b10ca 0xd644da82ad1bba 0x5a40a683310012) (w 0x21f41be8cc68663 0xb4c3d4887b1106 0x1ef24e2caf1055a 0x240c4888909177e)))) (q (q (q (w 0x1e945df884a981b 0x2332665c8511092 0x332a70cc905170a 0x27140048c0d0bda) (w 0xf9c40e833108da 0x259c24c8a8f0962 0x1c4035850f186e 0x6cc176801302d2)) (q (w 0x1894310861909b6 0x148c2198449029a 0x18342e484b08367 0x254a176c4090806) (w 0x183400984b10a8a 0x279424c8e2f17f6 0xbb45c683e518c2 0x148c21981b30a7a))) (q (q (w 0x1c120d9c6250c32 0x7dc71943318bda 0x4a409589c583ea 0x6cc30c81b9186e) (w 0xbb617688fa93cb 0x4ac0f887ff14b2 0x140429181b90252 0x27960d989e509fa)) (q (w 0x2eda606cdf71199 0x1a4c353894b06ae 0x369c4ed83af0d6a 0xebe6ba883486af) (w 0x1dea5dbcde71189 0xad41ab8e1f03b6 0x23121abcc69141e 0x1b844ce894b1be2))))) (q (q (q (q (w 0x369c2248359088a 0x15146988c11055a 0xd5c4da89951c66 0x38bc54784b107ce) (w 0x49404584990f46 0x6ec61b868b08da 0x143c2918a450372 0x4c31286210c32)) (q (w 0xd5e0d989e51486 0xd6620a825712f9 0x23044728861055a 0x1e8e224845b1946) (w 0x271c70c84d1176d 0x152c17648c18e96 0x102420184b10b9a 0x243d1846d05db))) (q (q (w 0x1404291868b0116 0x290c1ab84fd195a 0x189431081b313ca 0x1b9411b86808367) (w 0x2d9c18382710a6a 0xecc31a849108f2 0xe401a84b686af 0x21ec56888828073)) (q (w 0x124643e87a910e6 0xdf43d78b850f6d 0x19dc4c589c706ca 0x1f62280ccdf1bca) (w 0x1f3c3eb879f15a2 0x7ac07483568f47 0x276c1b288c106c6 0x247c35a874b1316)))) (q (q (q (w 0x1d1c46643578cee 0x3752472c7df120a 0x186464084ef13a6 0x119c22486250c42) (w 0x28342a48e3289df 0x189431081f5015a 0x2ecc6a7814a83eb 0x2d9c1d982ad0666)) (q (w 0x152463c49e593b6 0x26d44ca82d51c66 0x247c12986b513ca 0x4c6268de50a02) (w 0x136c277800903ea 0xf8c3f184a10c42 0x12d40888a8f148a 0x38bc4d584670c4a))) (q (q (w 0x126425883e70a1e 0x6cc2918619186e 0x73c0e2875683eb 0xd14698853689df) (w 0x334c7198da90a8a 0x48427789b5132a 0x18944d581f50442 0xf8c3f184a10366)) (q (w 0x12c425a8a8f148a 0x38bc29184670932 0x7d630c8c370a1e 0x1efc6068adb0ef1) (w 0x169423381f51392 0x12c41f385230892 0x6cc30c8c370932 0x274529800883eb)))))) (q (q (q (q (q (w 0x1b7424884450116 0x140433d835704a6 0x23943d18cdf1bca 0x1e54568878c86af) (w 0x14063d181c11bfa 0x22c04e8b810011 0x23944e981b091cb 0x4844ca8e330a92)) (q (w 0x35c40e284910a02 0x18941f3811106ae 0x129426d85bb0c32 0xd5e31087a319be) (w 0x15144a980f71c65 0x12d425886250c1a 0x382c70c45018932 0xd5c48288cd181a))) (q (q (w 0x188426d81f508da 0x148c2248a450366 0x140425883e7096a 0x31842878499151e) (w 0x20720fac619186e 0x1f1c42d87a702aa 0x126425883e703ea 0x136c2918c370892)) (q (w 0x6cc31286210c32 0x14f42f688ee8367 0x17b448141f5908a 0x143e1f688fa86af) (w 0x2e322a4c16309a1 0x148c17687a383ea 0xddc1a041b38366 0x21ec481879505db)))) (q (q (q (w 0x2d9c5ef434191aa 0x105426786f50d7e 0x23962288b7e903b 0x254e46a887b0ee2) (w 0x33b441f481d903a 0x16d4156881d1393 0x11cc24c85090872 0x20765668565151e)) (q (w 0x2d3a4e9cc231ba5 0x121401c81690662 0x49458981bd0372 0x1afc6a485b48663) (w 0x133c32c86f50b02 0x201c223465986ee 0x2542403c9bf130a 0xddc35a874915ca))) (q (q (w 0x11cc48e880693cb 0x1054507865913ca 0xcc41a089b51ada 0x188428584db0663) (w 0x2832403c1b30c32 0x304c29981bd15d6 0xd4a173c20d05ce 0x10e42da82e70e62)) (q (w 0x12642e485090c22 0x159c2b28c75090a 0x142c3128807159a 0x186429c8a650366) (w 0x17942e742e78c42 0x151409489951c66 0x186425884b518ea 0x17b43af45338c4a))))) (q (q (q (q (w 0x26744a580951bda 0x179620a84cf0dea 0x35b21abc3571091 0x14cc23983570bca) (w 0x3232299c62109b6 0x18441a38d0b0bee 0x14cc5668c750b92 0xab417082d50012)) (q (w 0xb9c4eb85a10b6a 0x14e453281b30a16 0xcc2173c6210c32 0xb942d843318c42) (w 0x105432c453393ae 0x1fbc38387f90b63 0x12142e486110666 0xcc45668c7508e6))) (q (q (w 0x29941738d450a66 0x142c31084db0a72 0xb9e5d886190366 0x351425a81291389) (w 0x10cc2848c230932 0x6cc2858bb105ce 0x2c7438642e78c32 0xcc620a89bf130a)) (q (w 0x237444181e70a31 0xab435189cc8bcb 0x17944eb85a119e2 0x1de464f83310df2) (w 0x23742d2850b09b6 0x260a2f2c8cd120a 0x19666a28bb1092a 0x189431082e70bca)))) (q (q (q (w 0xb9e30c81b30a16 0x383437a841b0eed 0x26d44d58163154a 0x279220dc415136e) (w 0x58c19d8aab123e 0x212443d89030ee2 0x20746b6841b0fae 0xcee26d853914ca)) (q (w 0x1e3c50b882d0fa1 0x317a20dc84111aa 0x1dc22f2c415154a 0x26142f287d71602) (w 0x36ec38186f91272 0xcea20dcd6d0836 0x1df219dc94d13a6 0x1f443e487dd05da))) (q (q (w 0x6cc173833a85db 0x341a19dc6210c32 0x31fc66b8db704ae 0x106a2f2c2e1055a) (w 0xe4c45c83bd068e 0x240ab89d70bca 0x34143e8441b85aa 0x33da2f2cdcb0f1e)) (q (w 0x179445c8c7f1a12 0x16842da841b05c2 0x142c26d833b13ae 0x274c29c8a6505ce) (w 0xcee31086190366 0x10540498d8d1775 0x1f7c48288cd0ef2 0x186426d833b11ba))))))) (q (q (q (q (q (q (w 0xcee17381b30c42 0x1e6c42781170e8d 0x26dc1bb89751ada 0xbb61a082ed136a) (w 0xd0642485f711e9 0x6240358cbb01a1 0xc6418b8d1f1af2 0x1424308843b06a6)) (q (w 0x31d424284990b92 0x136c1768acd0ace 0xb9c19d850b0c4a 0x186429c8a650366) (w 0xca442742ed8c42 0x26144da8e0d13ca 0x58c3a38b85136e 0x18844d58d6d06ae))) (q (q (w 0x335c2d88db68837 0x184419983491816 0x11cc24c85c905ba 0x106c566856718ea) (w 0x136c29c8a6505da 0x186419d82e70c42 0xfec46a42ed8366 0x14044d58d6d0e8e)) (q (w 0x127c25a8a8f0222 0x10cc23285090932 0x188426d82ed0892 0x6cc30c833b05ce) (w 0x26dc0e989b485db 0x23540e9887a8837 0x1cc60e988728b63 0x21ca20dc41b18bd)))) (q (q (q (w 0x1a4c4e389e50a92 0x317c04e8d270d2a 0x16d415682d70012 0x142430884390666) (w 0x31d423984990b92 0x14e4532841b159a 0x186419d862109b6 0x106e0d982e705da)) (q (w 0x22f229cc1630d51 0x26ac2d885390e62 0x12c454783e70a02 0x11942848499093e) (w 0xbb420d84490866 0x6cc310861909b6 0x1ffa176c33b05ce 0x2cac05984331c66))) (q (q (w 0x640078537002a 0x1684608824d0a66 0x2e942c38ca31322 0x2ce310861905ca) (w 0x112428482d70e89 0x216428c84990012 0x44449c86f9096a 0x2a943a686f5130a)) (q (w 0x2334441841503a6 0xbb446e87df120a 0x136c173833b0166 0x18640d9850b0c42) (w 0x1dac5f28b8685cf 0x2a7a176c87511ae 0xbb45a8833b8662 0x1dc4162895285db))))) (q (q (q (q (w 0xbb6176887b11fe 0x231c4398b51170d 0xbb445e88c50ed2 0x29ec19886f885db) (w 0x1bdc3fe8707089e 0xbb46a28bb10ff2 0xddc5f28e2085db 0x21d446b88d50ed6)) (q (w 0x79c51387728837 0x1a2c48c446586ee 0x21f43f78a2902d2 0x1196394874908ca) (w 0x14063b481e710e5 0x11965d8833108c9 0x119443d81e70ee1 0x106e20d8b510a02))) (q (q (w 0xddc232c3311b55 0x1fbc3fe8707089e 0x106c6a287f90dee 0x136c24a82ed1762) (w 0x1864173850b0c42 0x222c51342ed8366 0x285c3e88377154a 0x21d446b88bd11aa)) (q (w 0x1afc5b1887c8837 0x1d1c55286f50652 0xcec22787d91096 0x28d46b64501882a) (w 0x113c53d85338b06 0x2302280c501118e 0x2cd437d81110b8a 0x58c1bb844f14f6)))) (q (q (q (w 0x1f5c462887b11fe 0x188420d86190a02 0x1f6422784648a03 0x14c2232c37703a6) (w 0x8e41fc83790a82 0x15dc28a8a2704e2 0x1be43a48a290e82 0x261429c89ed0e3a)) (q (w 0x2a9422785830de2 0x11943e4887d0fda 0x1cc43e74239882a 0x14562d887d688cb) (w 0x106c28084650472 0xb9c31084db05da 0x19643ef42398366 0xcec0f381d30ef2))) (q (q (w 0x23344858883089e 0x136c11c88dd120a 0x18640d9850b0c42 0x22c391423985ce) (w 0x32b43b582ed8012 0x1ff40b48d450d16 0x2d4220dc8d711aa 0x231a280c44f181e)) (q (w 0x14ce28c833b0a66 0xd5c2a985c70c19 0xae42d68d271672 0x32b43b880090116) (w 0x1c1c0b48d450d16 0x26fc4f6853311fe 0x1c0c37c86fd133a 0x2ec420d85010a32)))))) (q (q (q (q (q (w 0x15222a0c621092a 0x1be425a898508e6 0x16c61fd85190222 0x15dc04586650011) (w 0x1c743b5894110b2 0x1bd43788ac91272 0x1f442c18aa502c6 0x235c45e88d5142e)) (q (w 0x10ec16980d28cb3 0x2164284808b0012 0x12d449c84991282 0x1d1c55281110dea) (w 0x11242278b510fb2 0x10ee26d833b082a 0x10ec463844f0a65 0x113c2d8443b89b6))) (q (q (w 0x10ec3eb88c511fe 0x188426d85410cb2 0x276221dc6190a16 0x1e5a284c04d0696) (w 0x6e43b9812503c6 0x14ce37b81691a8a 0x16ac2a0cad9144d 0x16c62c187290e92)) (q (w 0x32b434582ed0ed1 0xcc43fc81691a8a 0x1e52176cbb10b62 0x6e43b8812503c6) (w 0xbb438381691a8a 0x2ec420d85010a66 0x22176c621092a 0x27545138be515ae)))) (q (q (q (w 0x261438e87490b62 0x1f442c18aa50de2 0x235c45e88d5142e 0x14066d083c08837) (w 0x1dcc45c8ba51b8e 0x1f640e681d10f2e 0x113c19885b08a67 0x368454245338a66)) (q (w 0x22e45d28db70cb3 0x7340e8878d0ed2 0x335a299c5330f9e 0x1dc445c8ba50a12) (w 0x1f5c0e681d10f2a 0x10ec176841b0a66 0x1864285862109b6 0x25bc15c86a285db))) (q (q (w 0x260c6a28cad0ef2 0x188430c84951762 0x1964409441b8c4a 0x1e743bc88b9174a) (w 0x106c3ef81cd03a2 0x2334485844f0676 0x8e417688dd120a 0x142c31084db05ce)) (q (w 0x1faa11cc6190366 0xcea173cd451762 0xb9a176c45103ce 0x21aa173c625092a) (w 0x17dc2f68863159a 0xcec224883510c2 0x1d8417387c703a6 0x142c26d885305da))))) (q (q (q (q (w 0x2174310886510b6 0x189430c82390366 0x2ff417085b485cf 0x36744eb88b90b42) (w 0x1d844e984510676 0x142c26d82e70166 0x2174310886510b6 0x189430c82390366)) (q (w 0x289c1d688528167 0x1ca43a485b11452 0x219c227833b0662 0x216c432886d0166) (w 0x136c0d9823910ba 0x2ce31286210c32 0x261422188051709 0x220d9c415137e))) (q (q (w 0x7043e442399a7e 0x22173c7a90f0e 0x72c3bd42ed84ae 0x5641be8d2e8663) (w 0x7945ef433b882a 0xddc5db43ad99d6 0xb14557441b90e6 0x14262a08a288877)) (q (w 0x1bf437d89ed0e96 0x150616580088a67 0xcea059c3cb0165 0x45c491465984ae) (w 0x309c28c46659a3a 0x1a8e22880950d2b 0x1daa354c5d91539 0x1c8e707878f03c2)))) (q (q (q (w 0xdee4818a1506f5 0x22f2398c2e11891 0x25745b1446588ca 0x11446b0474586c6) (w 0x1fb61998aa28e9b 0x15223ffc09d0011 0x1d7a402c1631056 0x33da403cba9164a)) (q (w 0xb944c8481d9322 0x201c2fb876f1a16 0x148a403c73113ae 0xf9c5c8482b88c6) (w 0x27b438685730e82 0x1d243a789bf0e32 0x10545138583089e 0x3de07b859c8e9f))) (q (q (w 0x16762c18d951709 0x2e122b5c53d0ad5 0x3442416ca271116 0x1f6242cc1cd022e) (w 0x28dc62448619896 0x2a54552488b869a 0x71419848c183a6 0x23d66f988d68663)) (q (w 0x231a48cc58313a9 0x2e946854923889e 0x252e3b78af71b92 0x2982118c34b0461) (w 0x14bc45e4953882a 0xd5c14d89b68a5f 0x34ba4aecdb51ae2 0x18124bac15906ea)))))))))) (q (q (q (q (q (w 0x17b43cd46059052 0x1ec40e287d09053 0x156a4cacd8f10ea 0x4840a249c585ae) (w 0x29c443a49cd820a 0x25746b649d38e46 0x27560e1801c92bb 0x1e7a4f2c2ad0761)) (q (w 0xb9c198877d03ae 0xcc60aa866485cf 0x25c2332c9811a35 0x25c647f87d91ace) (w 0x376a4c0c4150d45 0x23c0b24a0f840e 0x110c2678b8500b6 0x146437c89bf130a))) (q (q (w 0x29202dc41508a2 0x11cc57440a5844a 0x27d20b2c4b5096e 0x1c744a94a3582d6) (w 0x113c47f471d8de2 0x294e1118b82946f 0x29961f882250aa1 0x111c2228415146d)) (q (w 0x23d647a88dc946f 0x7ca332c665144d 0x12645474a7184c6 0x2a8e09e819c953f) (w 0x2a9604982c513bd 0x2abe3cf81db0eb1 0x2b5e46d81d30fb9 0x2b6642081d30f89)))) (q (q (q (w 0x2aba56dc1730339 0x2a7c1fa44ef89de 0x243254fc0b3151e 0x2e32486c5ed0be6) (w 0x18ec3064aaf967a 0x2a7e5158a9e8c77 0x22dc28e8b5916ae 0x2245bc8a111d6)) (q (w 0xd1c3f04ae5854e 0x1ab432a8aaa8fc3 0x3864606886c8d5b 0x1ed41be886295d3) (w 0xde01b822a90c7 0x30943f08d311809 0x328c2ac8cd107a2 0xd341a38c0495d7))) (q (q (w 0xa8c6ac82a69603 0x6ac4948d00963b 0x2ce604981ae9657 0x21a4480837d144d) (w 0x18743158627121e 0x154c10a854e9703 0x2fe416a83be9707 0x18f4296862d19c2)) (q (w 0x255459d846a9723 0x156416a8aeb0b6e 0xb54022857d1a56 0xef2575c73119c2) (w 0x33a462d8347063e 0x2bac2bc804505b6 0x23ac39885591722 0x15e6691890d17d2))))) (q (q (q (q (w 0x24ee15b8d651275 0x24ea575c31f19d1 0x24ee04e82b718d6 0xcbc39a8939192d) (w 0x32fc15c869b0b5a 0x236234dc09d0eea 0x2e46224844f0a46 0x52457c80c116a5)) (q (w 0x2ede1a7812512ce 0x2d4c1de82d915d5 0xd3c3088be919a2 0xa4c57c88eb121a) (w 0x24341a7865d19a2 0xb1c5754bbb97d2 0x2fa46688b53077a 0x24486834f0c22))) (q (q (w 0x243a575c8eb1776 0x13ac4648bbb8c3a 0xe0c31a4bdf89c6 0x5440a78d4097f3) (w 0xcd40d581af0c96 0xca4502414f8652 0x357c5378151865a 0x21a43dd89dd02a6)) (q (w 0x297430f890e93bb 0x232451f8900940b 0x187c487862b0c52 0x277450286b5130a) (w 0x28163dd8aeb10fe 0x53a537caef0889 0x53e19b84eb12fe 0x1b7437c865b0041)))) (q (q (w 0x19ec48f83810cc6 0x24c1628b3912c2 0xe0c51a87ba8043 0xe065b383b510d2) (w 0x139c51ac3ff0da9 0x146428d8acf0b12 0x25cc5f18a290b56 0x1aec35e89bf13da)) (w 0x23a416283810d6a 0xf9c575887f113e 0x113c6918125096e 0x15df)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,54837267154132689459542323985201561671),(1,2312459644815663473045342135779359),(3,297137347494770285183347638311),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,11419241669880461004983444105944143337497200607249),(18,8412584596254762442891),(22,127242025229758921382625287),(27,126455112851599),(28,14429577351),(29,70729023424464184121835655),(30,14430126215),(34,1121528814205984944),(37,905307647808536711),(44,2535548817783202240660741470543901),(45,145656971797817563039802907948494673379345),(67,66498447197157976588845200),(82,1040428282691068039),(88,95668115996815),(89,133605495619799),(93,11621863147636018077725),(97,114910240563337),(114,52174511276858908223245567086349860904),(117,127242468005662085500534803),(123,102266997989527),(127,703177750965524787600633831443),(135,7822122132917426733192),(167,11419096710950457563705320799367596213172852482077),(168,19647258443769185967489047),(171,86871082655759),(173,117570471193471488694116358),(175,14362820694),(178,7932775542222855159822),(187,707150362641645626),(188,9150427321111833264248),(189,8080547694432385982598),(193,981886983952629915),(194,125903880405126),(217,15237726736054888390736),(218,716157013416091783),(244,166029410197518),(246,6936818042713054355595),(248,873790146729820294),(249,873792345753075846),(250,229),(251,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(265,107214464712872),(268,2089335797133173826439968242941962),(269,111234457600773039487164461),(270,31133049948863736691679246),(271,309519165923789295375412863002),(272,711654513233231905),(275,95668787273862),(276,126455515512999),(277,126455112851590),(278,126455515504774),(280,106114617516185),(282,1621361843598065703),(284,87421510361134),(287,1053944579802652841),(289,1040455772025503878),(301,132506252443793),(307,1058442681200550027),(308,1053944579064430763),(309,1053937981860438154),(310,1053944578930204810),(313,16616688737389691836617105506075492358),(318,1026919682966642856),(320,435807790716392134604403884166),(325,136905573802137),(333,34156102444244243623182365),(335,64683988425928083304095761),(366,9187564032778806075537),(371,864778000343957537),(374,95664692748331),(379,11289920813158069854226),(381,103916332540050),(382,133052988022930),(385,708171221535739103332985470998),(387,114859759342597481028821024),(389,517249969341432039186687935647780430217282),(390,128150416794022560659816468),(392,136904701190297),(405,11584821020907001929754),(408,225324734408364952174647812121),(413,37782879880570133010530333),(416,15705358442),(427,16644915306),(428,32342123342433154566053902),(429,76171477090079192420417688),(431,117570471175457090184601610),(445,41210814413745933865844880044882092058),(447,123617277192009961460531234),(448,53174028706882995959704776547412344864),(465,1135043456008691771),(466,76473561164692741804105885),(470,1035933477612822561),(471,15436562490),(485,1761475),(486,128657491845258),(488,15571148995),(490,1950162546862784544),(495,1135044011537080521),(500,1504258906229702670),(501,12027736550504451858438),(503,968389382095683719),(505,117661167575174),(506,73148498570861901959028936),(509,309514329630138465305336471574),(510,8966176092743229816966),(518,1049431081818857606),(523,7017998479299053705291418459914246),(525,7707909931336695836263705259753531),(528,128656552321162),(529,9298240007368015487118),(533,14020088509750865256508),(541,96718234826095206831693841),(557,8892357587952331268290),(562,8265123235304366096417),(567,131956429430928),(568,10603913246),(570,10671538203),(572,12470512451469814947858),(579,1089990970954121427),(580,995415378779332754),(581,1089990970819895442),(584,623994323983066653078063677499),(586,133605092483219),(590,959382729375531144),(593,9003002017000365203609),(596,37782510941182860168790047),(599,73752592532275843088703636),(601,1657386792527601681),(610,2434136767347830231678982132613144),(614,10551785325185745502233),(619,133055739748507),(630,623994626103886146435678953666),(631,711654512695713825),(634,8412710713539151020189),(635,5050916748228279694518374927663136),(640,106114684649625),(643,9335079443521531822237),(644,940945658153299779342303985744),(645,1135030266232520860),(646,70424098393610353373347857),(647,136353871896775),(649,1085495067505336465),(650,8634085138376321482785),(656,63145348290970494991996903881989120026),(660,194621209362531),(661,309519165923789298674753200160),(662,16242262243),(663,708169410360627974135089586208),(664,297137347494716228791800496162),(665,106694824587215559564427344),(667,124806650757288),(668,32342160285472444234817567),(670,2040037),(672,132503030833198),(673,9187311814154826997899),(676,12765561280206010277919),(683,13282196222757367775272),(685,1085494517279621265),(693,1121530463741853896),(698,13356005721448725102634),(700,73148904399219425383694391),(707,132504104665233),(710,307042076882487431396084695084),(711,1139547611097555113),(715,3579078221848289452046),(717,1135039063399415980),(718,37783212016547850265255962),(719,1080994218401956011),(720,1135037413930541228),(721,1135039063399211201),(723,111234162421339913628229664),(728,124526480426531339891343440),(732,8117553767072192888971),(735,4612203982417885093917),(737,940939013525403965817992208413),(738,14429634643),(745,13724918087124272185396),(746,1139547611231748280),(753,1135041812513841332),(754,1008893188151312417),(765,15053083658781287170102),(770,36574175444396339576037408),(772,8892357580805304238225),(773,1020099166546597742856454406176),(779,125907034644600),(797,139104932921565),(798,139104932995265),(799,7121222421509420777611),(800,14429773959),(801,14351864145614343323654),(802,3121521),(803,14499438098204019736582),(804,16913186940),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,34458149440692921592774690),(809,3023169),(810,3514655),(811,3547451),(812,37782879880570133010571293),(813,14499591230488700059682),(814,136905372786872),(815,3350793),(816,3350797),(817,3481873),(818,309519165923766780676683456544),(820,3449113),(821,3547417),(822,864776900026572833),(824,117660697624745),(825,3547421),(826,3023135),(830,136354475982944),(831,1950141653927059470),(832,14794739135668052885538),(833,14499591248083033849922),(834,14462787848422581518390),(835,3187043),(836,3187015),(837,96217939001483),(838,1121502422637977753),(839,864778000075071521),(840,1026944423119003793),(841,3383599),(842,29319845686892974311612430),(843,3481903),(845,4908699685273573723696596567457823),(846,3186995),(848,3219811),(849,3579082722150455705617),(851,3383611),(852,1121529914053157045),(854,1418651476888338449),(855,3121467),(856,3350845),(857,711649014735487006),(863,3547457),(864,14647165200672710262850),(865,7121240444704224657556),(866,3285347),(867,3285353),(868,3318099),(869,14942313105852063088706),(870,15052993570294320398402),(871,1035908187906162790),(874,55497419007053436558229601451265015874),(876,37783101309053013345042446),(878,3481935),(879,3514703),(881,3187027),(883,1089951383434608754),(885,8892267487368790024334),(886,12802603372845937917984),(887,32342160285446053338234894),(889,3514715),(891,1080944184179867760),(895,3023201),(896,702641815480746012),(898,1116972981198831736),(899,1053922586415644778),(900,2842959),(902,1504261105521393734),(905,7896075762190894997590),(908,3383659),(909,3416427),(910,12802603399237438554203),(913,1008889889078911009),(915,11585118278274758623261),(919,968389381894381715),(920,136905372475561),(921,12987070839973862924320),(925,297140974714950986839901093940),(926,136904768708820),(927,1558304301049856026),(928,13577366650333239771233),(929,9298262528113455407288),(930,309504657079788838461712367642),(931,32342160285460896812359702),(933,3416445),(934,3579082699059637731345),(935,571966081251154743316080975932),(937,94905289007684416478355482),(941,34156139261156903793066016),(942,1843293),(959,684627416971264024),(976,1562766664964194318),(977,1013431425616593053),(992,2951812335760220307470),(993,9187573052624927908041),(1008,136903493427381),(1009,8412710711340396249223),(1011,80273610948662),(1013,837749804301860922),(1014,14020646961052125724729),(1015,864771402066083904),(1016,2730433392477196206094),(1017,8633913992795529773222),(1018,963869287847886934),(1020,981864992377716826),(1022,1008886590141939808),(1023,11677196303),(1025,1026944424327266449),(1026,27808651527886044909617183),(1027,9187564042674343485456),(1029,9298244509318241714380),(1031,1292583126337929242),(1033,1135006073687965820),(1035,1121529914053157077),(1036,10551947470166701629462),(1037,123616834470152191827386402),(1038,8265010636518528974944),(1040,95668787273871),(1041,1085495067505270953),(1042,4169450593403546238990),(1043,11879637135),(1044,136349642842136),(1045,15101141137),(1046,37783101309053563839152154),(1048,106115490029721),(1049,2974031),(1067,6862904954082770862138),(1068,34155733486824979280683033),(1072,8855491084563197567006),(1073,8486340029207381065789),(1093,16711688361),(1096,64683398121143515860746326),(1100,4612172457219889520669),(1110,15053056621789152174098),(1112,16980426966),(1115,623997044361412292109921042518),(1116,106115020071065),(1120,240188176272882659873069162527),(1121,8486484144393913065499),(1138,309514329630070911311999664145),(1139,1080962878159519856),(1146,9298240005718076661856),(1147,16108011632),(1148,716158662482206859),(1149,2031846),(1158,16644980791),(1161,133605361377478),(1162,8264925050529462878257),(1163,13429788191944845393964),(1164,109412398870107955571154991),(1165,1504264404458881094),(1166,14430126151),(1167,3383583),(1168,19647258430245742634549270),(1169,1080983763846643793),(1170,1418702609883824188),(1171,1292568831210160160),(1172,10551947470165694996502),(1173,1292568830941724704),(1174,8264979067335235330075),(1175,1094503917638443206),(1176,12986944725439260139551),(1177,1121528813870096557),(1178,34155733468806181718056982),(1179,1508768004556062768),(1180,3547423),(1181,4169256924873861890079),(1182,14206428078128464511811598),(1183,12987016787981636935697),(1184,10551947470165694996494),(1185,86441775180659589822799886),(1186,2031703),(1187,2031830),(1188,1884281),(1189,9187514482735060926480),(1190,1008911880251637793),(1191,282280554095039643588122443794),(1192,11806479192865622130736),(1193,13356005721448725102683),(1194,132506722082992),(1195,118211527385238),(1196,10551974489564368805902),(1197,1080959577744744497),(1198,614090803668810646770286026784),(1199,309514328670813196232205615135),(1200,19647258394216945615552526),(1201,3121505),(1202,1715924790516776992),(1203,118208171548814),(1204,716157013415608374),(1205,963850593868234838),(1206,968361341327933576),(1207,76168193357941247314985006),(1208,326709956584934163515319547520532980408334),(1209,3514721),(1210,27808651491859996669722653),(1211,1445708812874547232),(1212,132504104665257),(1213,16175079625),(1214,2951812344557387202574),(1215,1292586425543950368),(1216,32342344757422826727931921),(1217,1134987379708313724),(1218,3383643),(1219,2892123),(1220,1121528813870399686),(1221,3416379),(1222,2580767),(1223,9335079445721964413122),(1224,12953493680),(1225,19647258394225192422604814),(1226,1008911880251736097),(1227,963857192078991494),(1228,14362869824),(1229,14362591262),(1230,3547439),(1231,68915892971990466314748043),(1232,106114617548957),(1233,139101174358189),(1234,15771877406),(1235,9298028306845622304814),(1236,14315123807345938333762),(1237,16644292638),(1238,87421510426771),(1239,102815008759955),(1240,788217356300238987),(1241,14430003350),(1242,16644571200),(1243,16644833376),(1244,15033172055),(1245,1085473625686343855),(1246,120410952949907),(1247,3383631),(1248,34155733468821026131673119),(1249,3579064711052024610830),(1250,1085494517279613073),(1251,3416411),(1252,15436824666),(1253,1121502420356202632),(1254,968360241816297608),(1255,139104933011688),(1256,2744607),(1257,1008911879848984609),(1258,44131105699797611298676765),(1259,132504104575133),(1260,995401632870244488),(1261,1134992872366907451),(1262,599219199820633730400519454751),(1263,19647110820264355939139598),(1264,121508115734677),(1265,1771099121151472033814),(1266,1441249191900184632),(1267,9150566947541339070491),(1268,8486340030308973068315),(1269,32644945066126123295170586),(1270,3481969),(1271,1135030266030686301),(1272,9298167906338033598497),(1273,76171219020309195453202601),(1274,118208171557017),(1275,7084382987553988771984),(1276,37783211921949166198521888),(1277,3121515),(1278,87421443227783),(1279,8892357587952935125149),(1280,1135037413930401964),(1281,623968930305139101836910133274),(1282,599210132766306151291649523743),(1283,2028404386284037923462673126735878),(1284,2028404384168011861222355525255174),(1285,11142315338119445266446),(1286,8633913992245169733770),(1287,9298244509318174343337),(1288,37781330205425513064038426),(1289,76171218835662161023672476),(1290,9150639005139001606187),(1291,1008926170479853643),(1292,7895909072372920229905),(1293,96218677321870),(1294,11585073225236054728730),(1295,1360122824748253201),(1296,282280555275775397087943393298),(1297,129206845071506),(1298,1080943079768596527),(1299,14020088508102268911676),(1300,13577366650333239574576),(1301,8412728729038447247554),(1302,7084252354570109820987),(1303,9298276025712023183453),(1304,9298280542513307353300),(1305,16712007797),(1306,454634856607218560917781761662463251103810),(1307,100954161428872561898864654),(1308,1058442130840871051),(1309,8412728725739240865937),(1310,1116998823077904536),(1311,12765709907790410276893),(1312,1135044011537268948),(1313,87421510361227),(1314,1843405),(1315,10671513742),(1316,12953518253),(1317,136352327458880),(1318,13577312604388260847663),(1319,133605361377430),(1320,16712106153),(1321,1121523314097250473),(1322,18136064199188913963876366),(1323,309504657042854804172140847118),(1324,127007620407462),(1325,1292566082363932698),(1326,11806479192865420607517),(1327,4169401060405654667278),(1328,13356005721448725102666),(1329,1121528813870252208),(1330,1040455773166362759),(1331,571997214079711165617330774162),(1332,118211795427475),(1333,29319698112917294823981078),(1334,29319698112917294823981070),(1335,1504320478410629134),(1336,7158178969948368552070),(1337,62871522110316104501043340),(1338,12765709902292852490266),(1339,136901547172019),(1340,120407194837134),(1341,1585329197751697440),(1342,9298244509318241558704),(1343,3579064711052293357600),(1344,1657386792527921249),(1345,1585333595798052896),(1346,106115221495953),(1347,139101174431901),(1348,106115422945437),(1349,9187564043226314358984),(1350,34155733486844772838801434),(1351,1035946125889700034),(1352,309519165813032273038830600224),(1353,1508768004824694864),(1354,1562802403186180128),(1355,136904701657257),(1356,37783212016548400826384464),(1357,8560329705974331482306),(1358,136905574195431),(1359,69521647356570215724417218),(1360,58034896418080613427060769),(1361,56826339524344657906688140),(1362,34154552733062029826506769),(1363,436899746356125713),(1364,1121528814205984976),(1365,1288047087694594065),(1366,183631797157902),(1367,4908915121298927836564649309388957),(1368,2951794321361710825489),(1369,15101239453),(1370,990879339733221515),(1371,106114684657821),(1372,1914091971287842864),(1373,2150183021712667094620374800023562),(1374,117660697698485),(1375,1441249191900184608),(1376,12507189738243388162054),(1377,6862891440529069260833),(1378,2951812335760220307473),(1379,10671538191),(1380,4169297444625050714129),(1381,1657386792259428400),(1382,623997044324487282064988283088),(1383,106390084321065885076029457),(1384,4612194984015260246045),(1385,37783101309053012942479389),(1386,12765583798204147130397),(1387,9150593953745940783137),(1388,1008893182312103969),(1389,6936818031166705729675),(1390,1932106369059225632),(1391,309520072064724675183499501597),(1392,37783101309053563839332412),(1393,1121524407836917814),(1394,96768432914478),(1395,4612208486017445355549),(1396,856730678146176985348088758364),(1397,1089977222964330551),(1398,5682236721587380559901),(1399,40212372154468120930493501360952311825),(1400,7158129430352400441490),(1401,1080987619922960528),(1402,118208171483271),(1403,136902151151773),(1404,8855306451275415355536),(1405,1878069771875745852),(1406,132504104689837),(1407,13577366650333239771216),(1408,75264044855604722401665196),(1409,16711614581),(1410,16711065657),(1411,1445717609772875824),(1412,34155991687204313848217632),(1413,12765709898993713274909),(1414,12953550897),(1415,118211594018951),(1416,100957333674372041076719688),(1417,118211594150041),(1418,1049439879589732502),(1419,11806353092076122865689),(1420,14020088509751939129436),(1421,14429085767),(1422,1049465168827113642),(1423,1089990971021230278),(1424,1085494518957662409),(1425,1558361475721682970),(1426,132504104698001),(1427,1121523315976626377),(1428,2398328957001978265617),(1429,86445058993852977741291542),(1430,118210788843673),(1431,16643940406),(1432,127008761258150),(1433,127008022642823),(1434,29319845686869884500394006),(1435,8892357587952868163778),(1436,1288047087694561297),(1437,1089990971021205705),(1438,1089998118048161993),(1439,7084387477404552478753),(1440,14429085719),(1441,7822248248550802792584),(1442,9298280542513307353289),(1443,1855584755664781344),(1444,127008022716551),(1445,309519165923789306921090285597),(1446,96768164479022),(1447,716158662817660982),(1448,131951059804241),(1449,136902151110809),(1450,9298280542513307353309),(1451,76171514204273961842016477),(1452,1135044011537342665),(1453,1026919682631098536),(1454,136902151209113),(1455,136904768495769),(1456,1121523866068074670),(1457,11806479192865622130720),(1458,14905509701243808317480),(1459,11806479192865622065184),(1460,4169446095848346984465),(1461,127008761233513),(1462,1135041812513849533),(1463,139104932921557),(1464,10604142622),(1465,616531922665432936812076728352),(1466,616531922665428433212449357856),(1467,76473745672688966901096646),(1468,648596970684858415),(1469,5050916748228279694518374927654944),(1470,4169432588352093552672),(1471,309514329630138468605683433504),(1472,114856882073872445161046045),(1473,127006881423399),(1474,1558304301117038618),(1475,309519165923712737481087778833),(1476,123615100291544634567647238),(1477,122407096840658888262115334),(1478,8412728729037172129949),(1479,98967590600758),(1480,133048558297169),(1481,1085463728873414798),(1482,623965304708415998803279527983),(1483,1085463729074946190),(1484,1085463728604979342),(1485,1044962122311000233),(1486,102815008792718),(1487,842260551895662646),(1488,106114684625049),(1489,106114214731921),(1490,106114483200145),(1491,106115221594269),(1492,869298643206905910),(1493,39216688545572550453213186462703657100),(1494,8597119583838369095820),(1495,128108541042822),(1496,14429708423),(1497,1040428282691272873),(1498,869298644482064438),(1499,616566683046265496742223143065),(1500,869296444452053046),(1501,133055604818034),(1502,1008893188419747873),(1503,309519165923766777377276010522),(1504,968382784556294282),(1505,67707778714526292569571424),(1506,70730278001252019729522835),(1507,7158124910807975280774),(1508,37781330205429361757511722),(1509,118210050646163),(1510,968361341193633816),(1511,9335038892980191862924),(1512,69823878766432928203858114),(1513,96718234826095207838384153),(1514,1360113478899384337),(1515,127008760782983),(1516,117657945956491),(1517,1121528813870399654),(1518,11585118260682304167978),(1519,1089933788496764957),(1520,15436873824),(1521,1657386792259166225),(1522,1008885488952279121),(1523,87421443252359),(1524,1982694),(1525,1753191),(1526,1884374),(1527,14631485530),(1528,16913318012),(1529,1504264404458881038),(1530,864777994169081871),(1531,8929021365024385925136),(1532,14020088509750529499165),(1533,75264598469620858676224200),(1534,837768498281513018),(1535,96217938993287),(1536,120407194804371),(1537,3394610781114079592462),(1538,8412526042313250930856),(1539,6936818043812565958802),(1540,810742502202261534),(1544,9298244509318241452204),(1545,7158151948349799022735),(1546,1040455773099180166),(1547,1094503917638443174),(1548,101716571013289),(1549,127008760971335),(1550,1135026963334570077),(1551,8264857502583775559738),(1552,1585329197751664672),(1553,123159598211216),(1554,72846340947976033335263408),(1556,8486335536606225973407),(1557,1504261105521393678),(1558,118208171581587),(1559,1013422628717961364),(1560,788217355763310608),(1561,1121530463137620135),(1562,968383331963191431),(1563,1135030815786959004),(1564,6936818043812565958807),(1565,79168461463567),(1566,828755250840281223),(1567,106115422945461),(1568,842269348727054478),(1569,851283146326794409),(1570,7121258451406152687760),(1571,1135030815786868892),(1572,136902151110825),(1574,968389379210018962),(1575,1044962120163614886),(1576,8412728724089973784721),(1577,139104932602037),(1578,905307647808536721),(1579,16241639454),(1580,9335174027362191507637),(1582,842269349196734606),(1585,12322934006826255736902),(1586,9298140884736309698590),(1587,1121523315976298665),(1588,16644177936),(1590,131955691233424),(1591,1080987620392738960),(1592,623997044361407792359927455888),(1593,1135035757280059467),(1594,1049465171444646082),(1595,1139516820946280621),(1596,96768768655499),(1597,941344690761965702),(1598,7121294485151041167390),(1601,9187347845151808798750),(1602,136905506594969),(1603,532372856252041408883350126726),(1604,9298280541963685331113),(1605,896308694488260742),(1607,131947905556534),(1608,869293696008462390),(1609,4624946526731039330177480918401192),(1610,828761847775830152),(1611,1288055334098952214),(1612,716156463526002742),(1613,15637995687),(1614,1121530463808970936),(1616,8744810635517526139046),(1617,16175112368),(1618,86865042857999),(1619,37783101309056312685330464),(1620,7084252339176946802713),(1621,7158129430351393734795),(1622,87421711663243),(1623,96217939026059),(1624,106114684657805),(1625,1121523863249158325),(1626,96217938968721),(1627,4624869764775942602002249773301894),(1628,1116991675178483832),(1630,1026919682631073959),(1631,1089950282312196177),(1632,1121502422705234089),(1633,1012654900665982928595003260938),(1634,1630362445917413418),(1635,37783101309053563100954672),(1636,139104932503705),(1637,5111761502066994175337067939487770),(1638,136905506693301),(1639,86869069873182),(1640,136904701386921),(1641,123708011520153),(1642,810742502202212376),(1643,1053941280395296874),(1644,1292595222710714416),(1645,15435980854),(1646,1080969470195408960),(1647,981870484633411611),(1648,9187564043226314031272),(1649,1139536065151434946),(1650,80273610948723),(1651,98967590600819),(1652,1089996466230231208),(1653,15436283928),(1655,1053944571010342955),(1657,14630674522),(1658,15033327712),(1659,1008905284121591904),(1660,702645114417979425),(1661,2031858),(1662,1982585),(1663,711654509138894875),(1665,12323478933583933390862),(1667,225322920576877649162462814222),(1669,1035926881885814886),(1670,225322920576877649162462814225),(1671,1094495120404390089),(1672,34155733486820580227538966),(1673,10551803352778528759833),(1674,8264974609920868843616),(1675,1008893184392421391),(1676,87421510344839),(1677,11806425149670160719904),(1678,11806208974138932191257),(1680,1067478468093370536),(1681,16242098231),(1682,1080969473349263407),(1684,106115489980561),(1685,1085463728873529489),(1686,106115489964177),(1688,132506721984685),(1689,34156139337732941200875552),(1690,7896048723000072126550),(1691,123315045737123898500644930),(1692,6936682921528617214091),(1693,87421711753363),(1694,1414224295198343194),(1695,96217939001489),(1697,2069018727022511956627962493747206),(1698,87421711687819),(1699,623997044324487282614945054891),(1701,4169450606599229636640),(1702,12765709907790813421594),(1704,716158662683549838),(1705,1445673074652561425),(1706,34154552751076428336021521),(1707,1445717609303212064),(1709,11585118260681968443421),(1710,11584825526706659319834),(1711,86742825904327642453377050),(1713,9298140877039728304144),(1716,15436218384),(1717,136349105971216),(1718,16644784218),(1719,16913465468),(1720,16644276252),(1721,37782879876034095910985742),(1723,20771215915288153484462613428554760226),(1724,981886983952621703),(1725,837719562094108699),(1726,8117490716677812420753),(1727,118477903405421912725274630),(1728,37783396411922195417628704),(1729,995412625906122888),(1730,959367886237016200),(1731,810742502202245148),(1732,9298212975316300472413),(1733,1121529913448792245),(1736,9335174030110903369933),(1737,53198934853679317580349574),(1739,1884275),(1740,6862891410292029530143),(1741,10551803340134145040398),(1743,8892353066758370107560),(1744,106115288629401),(1745,68915892990005414580166795),(1746,8855491099955487432747),(1747,16644522042),(1750,106115422855313),(1751,7121271967152904314910),(1752,864774697848676383),(1753,711652310518341665),(1754,16644964464),(1755,981883686357368922),(1756,711654513232846881),(1758,136353804320784),(1759,7895891089862395871265),(1760,810742502202146832),(1761,54408008319310178454085665),(1762,139101174341777),(1763,869293696008462448),(1764,136902151053457),(1766,981863889644150799),(1767,56826155056903920744022156),(1768,869295894763380881),(1771,1089950282312065105),(1772,9298212957725321977899),(1774,9298244509318174482601),(1775,1080950778497736734),(1776,136349643333656),(1777,136354878128152),(1778,86446239585456102966550550),(1780,120407194738827),(1781,87421711728779),(1783,124528509689993679640166432),(1786,67705712670180088998838368),(1788,8486367051903113371681),(1789,74960522110598757613805688),(1791,67706967192906584519057504),(1792,12987070831177367224352),(1793,8264843959342521901081),(1794,1134993977180651535),(1795,8523422706478341587094),(1796,58034269170230913495998497),(1800,47153494035810481221148689),(1801,76171514204273410609610896),(1802,37783101309038718284464145),(1803,4612194984013112664081),(1806,1089992620288237721),(1807,702640711069343769),(1809,13577884581332615962678),(1810,9298280541963685273767),(1811,76171514199766513923932329),(1812,76171514199766513923932334),(1816,75264524642109967161622680),(1818,1026944423521960093),(1819,963857741633405062),(1820,118211594559689),(1821,73148092476746912555384946),(1822,1661864000654606384),(1823,102815008694411),(1824,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574720,get4 s2574720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162427384e11469 0x16b42d585190a36 0x26fc4f689731452 0xe0435a86bb0d7a) (w 0x2bac43f889f11d2 0x348c09284b707ce 0x32d40044381889e 0x1dd41c082b7146b)) (q (w 0x494575887f15de 0x126470343819a46 0xc6c2f14aef8a3e 0x241c605ca9d0cba) (w 0x2c4c57788d90702 0x348c5f488eb024a 0xa921c0c62f121a 0x3ec13f86e700d6))) (q (q (w 0x33a577c19f034e 0x3cc0a086e70142 0x6741ea8702981b 0x2bbc26d84d70a32) (w 0xb143ba8081181a 0x154c64d8b09055a 0x242278a050c1a 0xccc575887f1276)) (q (w 0x23ac486835119d2 0x24345f48c0b120e 0x18bc2f1838118ae 0x1b9c1648c7887ab) (w 0x3cc64d8ce900a6 0x5240a38613049e 0x2ccc47585e307aa 0x24ec00484b707da)))) (q (q (q (w 0x18bc25a8c0b120e 0x21fc4868be91a46 0x3ce1c08c5715d6 0xd240a383210c21) (w 0x241a079c90d01e6 0x243427b83b31aae 0x7b4434432197d2 0xdbc1c183770f76)) (q (w 0x232403e85b883db 0x136c27584e10f76 0x21a403e8ada87ab 0xdbc1c183770f76) (w 0x4f467483d50642 0x23ac199834906a2 0x1b9c575887f121a 0x348c07981270242))) (q (q (w 0x7b453b8c3887ab 0x1eec434826302e6 0x7b61b7838306ee 0xe3c1318a7706d9) (w 0x1dd419b802089af 0x67426d80790642 0x4cc40488e90342 0x24ec00481ed0222)) (q (w 0x315c5f4865d120e 0x48437383d50702 0x2bac43f80f3024e 0x67a2dcc90d1a46) (w 0x14c27a8a0580f2 0x16e418f86130abe 0x135c43483fb1192 0x1b9c08888a111d6))))) (q (q (q (q (w 0x113c07981270242 0x1974483893b0012 0x315c575887f17d2 0x42417f82090702) (w 0x243469183d5192a 0x2cd427088c889af 0x315c26b814d02ea 0x48437381110702)) (q (w 0x241c22780f3024e 0x2fa469183d50cba 0xaf455c44d7921a 0x29ec0a786fd0b16) (w 0x227c47484eb0642 0x24020a7c44f1012 0xed451382ad04ce 0x8435f874b0eea))) (q (q (w 0xcd419b87030df6 0x2024474832114f6 0x240f681110266 0x2fa432e89071276) (w 0x1b9c1ea838118ae 0x21fc07981270242 0x864868d2315d6 0x33c16482cf19d1)) (q (w 0x1e4050819f0276 0x24c16289608643 0x23240ba83210eea 0x135c01084db09c2) (w 0x240f6814f0f76 0xf5432e89071276 0x44409081270dce 0x348c5f488eb01e6)))) (q (q (q (w 0x315c575887f121a 0x28415540218702 0x12c437382631936 0x126453489dd0012) (w 0x241c1f28b8d1276 0x2d5c1ef87e31c26 0x147c2918a4516aa 0xe0462b802111b2)) (q (w 0x2fa445088eb0c5e 0x2bac43f890d1a46 0x3ce2788b3a8043 0x23ac28f8523131e) (w 0x186c296414f9142 0x243c5f481ed964e 0xc86691890d0042 0x187c4ee8e1d0fb5))) (q (q (w 0x141c575887f1a46 0x23ac010890f0642 0x14b467043219142 0x166402282cb0c36) (w 0x177c2ee8ce907ca 0x243445088eb153a 0x2d0426a438197d2 0x1b6c49c89c70356)) (q (w 0x58c20a870d0dc2 0x2c7c43488c907ce 0xf56691861f0c3a 0xe94308834919d1) (w 0x2fa418888a111d6 0xf5448043a5921a 0x27741d2861b0bba 0x113c575887f0c3e)))))) (q (q (q (q (q (w 0x2fa41888381120e 0x84487814f11b2 0x27721d2cd23121a 0x187c5348af10346) (w 0xa3c144828d07ca 0x241d28d210b32 0x22841c089071276 0x33a41908aeb10fe)) (q (w 0x8448783111992 0x23ac4868d2317d2 0x2fa4010890f03da 0x1b9a010c90d1a46) (w 0x6f40dc80fb00d6 0x7b65a481251626 0x348c5f480210fb6 0x154c58383b08043))) (q (q (w 0xadc308860d0666 0x348c0f68be8851f 0x1dd434887ba83db 0x74c0e781c511b2) (w 0x21fc01081ed18ae 0x8645088eb15d6 0x23ac0f6c4f3155d 0x247422243219142)) (q (w 0xc86190851e874b 0xcc21d8cd2317d2 0x18ac48788c90706 0xec44ee87bb0c3e) (w 0xcc601087990396 0x17742608d77121d 0xf9428c8931153a 0x16dc68e84350892)))) (q (q (q (w 0x1ad437c855b008a 0x247c2ac82ad0562 0x325c48389df0eea 0x23ac49d809d1652) (w 0x202444f88e91142 0xce408b8be9121a 0x236401087990396 0x15ec60c42b18662)) (q (w 0x38c42f0852d06a6 0x10d41f28a9d0cba 0x271416b80450b6e 0x243445088eb0ab2) (w 0xac400480210756 0x4da1d8cbe918ae 0x206c32780430202 0x12f426086cd0cbe))) (q (q (w 0x256449880970132 0x1af448f866912e6 0xce408b86b50d72 0xf56160844f0396) (w 0x135e25e84c10d99 0x26418480dd1411 0x19ac4ac8139012e 0x29ac28d87031272)) (q (w 0x187c4344139822e 0xdfc184c371121e 0x8bc5b2457b9036 0x12f426083530d96) (w 0x29ec498831b085a 0x25cc30a860d0b56 0x1aec35e855313da 0x72c1d583b71612))))) (q (q (q (q (w 0x15ec68e422f889e 0xb0440483d509ae 0xce419888d9045e 0x24342f680210f32) (w 0xf56474889f0bee 0xdfc69b858916e5 0x2c442148a8086ff 0x1be437e89bf13da)) (q (w 0x2a4c5884429889e 0x10a453d8427085a 0x113c36987170aae 0x34741bf83088853) (w 0xb04214881b089e 0x8bc40485f90396 0xce419888d9120e 0x24342f680210f32))) (q (q (w 0xc26474889f0bee 0x193c02180dd026d 0x25640d580970132 0x1ad435c891f0cd2) (w 0xf54214865f0612 0x45c2fc88090982 0x236411782c10396 0x843cc83390662)) (q (w 0x227c2fb890d0bda 0x3472021c90711d2 0x146c09c87030d7e 0x8bc15e82c10086) (w 0x2d41d88907089e 0x17dc404889f11d2 0x72c19c85ed121a 0xcc446c80210f32)))) (q (q (q (w 0xc6c1a9404398ae 0x2a7432e8a5301bb 0x19ec36e844507ce 0x24c5528b39120e) (w 0x2402187751bae 0x72c19888d90562 0x2fa448683ab0672 0x843cc8c57022e)) (q (w 0x2324313852c8087 0x14641f384e10a96 0x24342ac8451088a 0xe9209bc90f17d2) (w 0x236445b8c0b0892 0x247c36e86f9026e 0x24c0e481af0cf6 0x2fa42fc8d23121a))) (q (q (w 0x4de0108799022e 0x16442968d2919c1 0xf943f08ce91266 0x144c2ad804508be) (w 0x1cc409b877505ca 0x228447585590c7a 0x11a209bcbe9121a 0x2d5451883e10a3e)) (q (w 0x264560413987be 0x134c222847900ba 0x19ec4e386dd09a2 0x3641f384cd0cee) (w 0x232409684b102aa 0x136c51587e30932 0x123451d851f0f76 0x23ac23483e51566))))))) (q (q (q (q (q (q (w 0x348c404889f1142 0x4dc01087990bf2 0x112462b804310fe 0x2fdc0528d9280bb) (w 0x1dd4045809d0012 0x1b5c3688000845f 0x138426086c10d06 0x110c53d851b09ce)) (q (w 0x1b7437c8741088a 0x6bc33d891f13da 0x10dc46c822f039a 0x154c02e842508ba) (w 0x23ac22483df0272 0x17e42fb889f11d2 0x241c0108799022e 0x33443ba8c57026e))) (q (q (w 0x10c43f8be9121a 0xa045804001921e 0x245fb83c1014a 0x21fc475808b013a) (w 0x2eb45a2405d8eea 0x2db41dc40a594e6 0x33a41a387e10c22 0x8447580a51962)) (q (w 0x2965f4890d19a2 0xd1c3f087430c21 0x23ac05282d919d2 0x1dd45f4890d19a2) (w 0x6021800110fe 0x155c5408571122d 0x278c49e82b3055e 0xf044d18b00814b)))) (q (q (q (w 0xac052800917ee 0x1c5439286d107d6 0x12f426086cb0d06 0x110c53d851b084e) (w 0x27b436e86f9088a 0x25640e6867b123e 0x53c5c8805d11b2 0x23ac66880010c5e)) (q (w 0x24342fb889f11d2 0x2fa42fc85ed1a46 0x241c0108799022e 0x315c021887f026e) (w 0x4b42968a648003 0x12dc57980f91446 0x2bdc674402b8962 0x29ec5ef87bb1342))) (q (q (w 0x23ac529802b11b2 0x2d45f48d23121a 0x11141f3891f0df2 0x7240d7867b0dba) (w 0x24c0108799022e 0x4dc483800108a6 0xae62b804310fe 0xae434d8b8313c5)) (q (w 0x11141f3802b105e 0x7240d7867b0dba 0x405a809308a6 0x10c43f8137120e) (w 0x1e6462b811717d2 0x154c39e40018042 0x1b5426c874108f6 0x5b458883eb0822))))) (q (q (q (q (w 0x1a0c3dd88c90da2 0x136c27584e909c2 0x146c53d84bd0982 0x227c47487030e6a) (w 0x1e642fc890d0bee 0x113c69180010042 0x21a45ce87ba8057 0x1e6419c8b6314ba)) (q (w 0x1b9a021c0010042 0x32b40de812b0252 0x193c24b88ac80bb 0x1c9c07486350316) (w 0x232443484d106fa 0x1b9c02b817f02fa 0x6ec0958129029a 0x17e4404889f037a))) (q (q (w 0x1d2c052cd230002 0x146437c86fb130a 0x195c02e87bb09d6 0x348c000802b0ce6) (w 0x2322015c44f0116 0x13ac27087bb14f2 0x26441408ce8826f 0x10c43f8bf719a2)) (q (w 0x4dc28c87030d7e 0x23c04d87750012 0x2434475802b003e 0x22c000802117d2) (w 0xa6c434402b889e 0x35140be88c90f76 0x4ac09486e702fe 0x186c48081bd0376)))) (q (q (q (w 0xa6c02e87ba8273 0x21a4480861d1192 0xac487861f0c36 0xae0458d230002) (w 0xf9c28e8c6d163d 0x232459e870d131e 0x23ac30d861d1202 0x384c291422f9142)) (q (w 0x114c1178281948a 0x23642d28be9016a 0x8be691890d0056 0x1c443f85a30afd) (w 0x21a41be81bb051e 0x240451c8629105e 0x1514220870d0822 0x12c437383e70a8e))) (q (q (w 0x126409487bb1192 0x2d5424f8b8d1456 0x147c4878c511476 0x20ac0a78b910a46) (w 0x23645a4822f0eea 0x243445088eb0056 0x1694691800117d2 0x26c417402b8116)) (q (w 0x364c2728bf7014a 0x1b9c0bf80651192 0x6f40dd812b0252 0x21fc668805d0f76) (w 0x2fa4486890f0086 0x22c69180010042 0x1b8432b86730d7e 0xac36d874b138e)))))) (q (q (q (q (q (w 0x53c46c409b8eea 0x4691809b0272 0x236204dc7750116 0x56414d8b850eba) (w 0x187448088691192 0x292117c61b0c3e 0x1d2c32b867309ca 0x1eec117890f011e)) (q (w 0x1b8404d808b00ba 0x401586db138e 0x147c46c408f9a46 0x2e0426d84eb0137) (w 0x8bc487808f1192 0x271c3a5805d0f76 0x4045802b0db6 0x4ac71d402b9a46))) (q (q (w 0x23e4de81bd0376 0x2f7c30e828111b1 0x29648685a5016a 0x1dd46f480a30dcd) (w 0x348c4de808f014a 0x138c04d40a58002 0x26e26d80a51192 0x1ec16c809f019d)) (q (w 0x1f840948ce90dce 0xf942368a3b00aa 0x148c5a4888b167a 0x2fa445088eb148a) (w 0x243469180010042 0x11e43718736814b 0x3fc17781030ba6 0x1c9c56a818b0c6a)))) (q (q (q (w 0x243c434837d02b2 0x1054480861b0c52 0x26fc4c2874b0886 0x1be437d86730cae) (w 0x23642278a7b0e06 0x17e42f688c9014a 0xac2d280210f32 0x14245dd40ff8136)) (q (w 0x1bf437d89ed0e96 0x240404d844f14f6 0x28aa04dc0ff0c4e 0x148c0a7851f07be) (w 0x3fc04d88d9045f 0x243469188a111d6 0x5b44de8dce8137 0x26fc556854e81ff))) (q (q (w 0x2b3c5be86f90aa6 0x232405288d909c2 0xae4413828701fe 0x20bc3ba8cbf077e) (w 0x33a44d08ba5072e 0x2fa4475890f19a2 0x17401585a50042 0x26c3dd8af71a46)) (q (w 0x21a202ec90d0002 0x2f3c30f88c906b2 0x3714143882f197e 0xd341568ce91346) (w 0xe6c5438901077e 0x1eec57b805d0c36 0xac00088eb0136 0x29c047405d921a))))) (q (q (q (q (w 0x2f4c21d80090eea 0x17443f80011a46 0x2f8a047c0210f32 0x5fc521877516d6) (w 0x12dc29680f90dce 0xf9c3138b490962 0x348c0008be9088a 0x26fc02e887f0056)) (q (w 0x23c35d89ed0d6a 0xab40328d92811f 0x1b9c584809f1486 0x2d5409485530ac2) (w 0x148c0a7851f1476 0x21fc19c8b9111d6 0x2d24010879900ba 0x348c5f48001121a))) (q (q (w 0x18341f38b768137 0x26fc2a9844518e2 0x10ec16286b51612 0x1694475809b0eea) (w 0x17443f83390056 0x2e4404780210f32 0x163204dc90d1a46 0xfe420a827b09ba)) (q (w 0x16ac05c8acf14f6 0x198c4b984450886 0x1af458489bf13da 0x10ec16286b50d76) (w 0x2dbc48740b98672 0x29ec1f384e1163e 0x1af44df8973088a 0x23c464802b0d6a)))) (q (q (q (w 0x23644868d231722 0x4e448740ff8136 0x2f4c00480a70086 0x26c46c80b90eea) (w 0x17443f808f1192 0x348c0008b910056 0x10e44f80210f32 0x137426082bd0b19)) (q (w 0x146c584841509c2 0x154c2218a8114f6 0x3fc4df89ed12e6 0x10c35a86bb0d7a) (w 0x21fc19c802b113e 0x2324010879900ba 0x26c46c8b91011e 0x236419087ba8057))) (q (q (w 0x292021c1e503ae 0x169445088eb045e 0x1e64015804310fe 0x24346918be90042) (w 0x37245d28ce880bb 0x7643ba87bb15ee 0x21fc02e88d903c6 0x2434475802b0086)) (q (w 0x348c010879917d2 0x11ac4998d2c8057 0xb542db89551822 0x15642968ce11642) (w 0x189c2bc40438c7a 0x2fa469187310086 0x243401589070002 0x317460840438a22)))))))) (q (q (q (q (q (q (q (w 0x16c3ba82d7014e 0x18a4296890119c2 0x13dc5bd838310d2 0x6a4404889f09c2) (w 0xac48385590002 0x21fc0f28be9121a 0x243c01087990086 0x176053813680b7)) (q (w 0x11042088c0b09b1 0x1ad44df805d1bae 0x2d8c1f3817b09b6 0x2624532854d16f6) (w 0x18ac296886919c2 0x243c02d88c90c4e 0x79419c85591142 0x241c5f4804310fe))) (q (q (w 0x348c000890d0056 0xe02000c0210f32 0x430d852d1642 0x348c015890717d2) (w 0x186c2968a968003 0x16e000890d17d2 0x15643148e25189d 0x189c2968e2680bb)) (q (w 0x21a45bd84e11192 0x402d890f00ba 0x2284021887f03ca 0x241c48680210f32) (w 0x3092000cbe90056 0x18f42ee8353048a 0x2d5c28f40438636 0x236454e865d0086)))) (q (q (q (w 0xac48385590002 0x23ac4868be90042 0x29bc0d740019142 0x123c2538a208043) (w 0x10e04e84448057 0x16e22584df0a31 0x193a047c9d117e5 0x8cc139409b8226)) (q (w 0xa5c06f805f004e 0x26740d781ad0532 0x2a72013c3051272 0xa2453140a58bba) (w 0x5ac0dc40b99552 0x4de11d853081ff 0x1afc1db80270769 0x6000884c804f))) (q (q (w 0x51209cc0a9172d 0x32aa0a7c51f13c2 0x5a40cf417b8026 0xce41d9422f80f2) (w 0x8ee22789c28467 0x28fa139c4e1099d 0x114434a42818e3a 0xabe62081be851f)) (q (w 0xac609581290fdd 0xace00a800f196d 0xc261a8834916b5 0x147a190c55907a1) (w 0x20ac67143318a06 0xdfe1e5888686a3 0xe0654e8c750c19 0x121a1d2c97b19c5))))) (q (q (q (q (w 0x163c29643b187ea 0xf562b389cf152e 0x1b7428e84490885 0x6b4377867b09b6) (w 0x2cac42d43f5882a 0x12b40d544299bca 0x22cc36c88ba885b 0x21c221bc6290c3e)) (q (w 0x10ee1c3838f1432 0x75443888310f15 0x26bc4b5445d83b6 0x25aa22fcbe71a8a) (w 0x1f344d78be71c7e 0x1e2c22f87cc88d3 0x117e45581e503a6 0x57c1c38abd0779))) (q (q (w 0x1fd416f8670890f 0x121e0af8dad090e 0x75c0e284690f15 0x11a6243887102be) (w 0x1eb445788870d21 0x11a43d6845f08d2 0x117e243815f10e2 0x7443e68d511121)) (q (w 0x36fc3b381dd0f5a 0x301a234c45f1156 0x1b40af84878716 0x22e4234896b00d6) (w 0x1eb40e887cd1a76 0x1d9c0f3887103ba 0x11a622f88ab1b7e 0x48c0dc816b02bd)))) (q (q (q (w 0x1eb43e68469091b 0x22ac0ee8dbf03a2 0x251a234c45f0ece 0x334c38984a796ba) (w 0x12343e681cf10e2 0x1236234845f0ece 0xe243fa834b1879 0x1f340af84a70876)) (q (w 0x1eb40ed81c310e2 0x123622f8767091a 0x57c0b58d191739 0x7540e487ad0f9a) (w 0x117c3b3848d0f16 0x5ac61c81b8891b 0x7540e487ad0f9a 0xd3c1a3878b04fa))) (q (q (w 0x57c22f8767115e 0x129e1df83bd048a 0x26bc4b5817d180d 0x301a256c15f091a) (w 0x34d41b686c301e2 0x12b43e681c30f5a 0x22bc51e87f504fa 0x57c246845f0ece)) (q (w 0x129c1df83bd048a 0x6e4622812e81e3 0x1eb40e48d350f9a 0x3c41a2845d0f16) (w 0x123422f8767077a 0x334c3c540f182be 0xe243d687f503aa 0x57c078838b0876)))))) (q (q (q (q (q (w 0x3c6234845f0ece 0x22a2097c97b1c69 0x114c28f84f3086e 0x207c15a812f116a) (w 0x1f345ce829f0116 0x21c40ed81cf0f5a 0x1d9c23480f102be 0x3c6457888708be)) (q (w 0x138414fc415154d 0x10ee2ae85b6886f 0x1f5a22ec105033d 0x1f443ec87cf0536) (w 0x212222fc79f0f8e 0x32ca234c8b30bf2 0x1514306448d862e 0xedc1938294894f))) (q (q (w 0x1992256c6bf133a 0x348a266c38309ca 0x13de0af883d0c4a 0x1852298c3471b15) (w 0x20b206ec60d01ba 0xd1c1dd454589ca 0xa9c01b82a28777 0x3f607e82fc806f)) (q (w 0x20da17ec4e309a5 0x28ac28f454b9c46 0xef4122827c8ab7 0x56417e455d877e) (w 0x15e64dd883685fb 0x14722bdcb4f0371 0x1054562458b953e 0x163e3b988ff16a2)))) (q (q (q (w 0x1646463816310cd 0xa522cccdb110e9 0x26346ad45a3856e 0x22dcc2f31a26) (w 0xdc440d45df8bde 0x194e3298a4c8c27 0x24422c8cd90359 0x194e3298d1a8cbf)) (q (w 0x23722b1c563081d 0x25c4463466397e6 0x234c0e687928cd3 0x72c2cc466b8faa) (w 0x1a3c2ccc78f0fa2 0x1a562f880008ce3 0x22332c3830cc9 0x126c245469b8556))) (q (q (w 0x1b066ef8a988d73 0x235a361cc650fa1 0x364a369cb5117ca 0xef203dc00b00f6) (w 0x19643d846d786de 0x217445e88d511ba 0x14f4401465993de 0x1f6404e86688dc7)) (q (w 0x2c2a334c90b0f72 0x261448f8155085a 0x10b43108860885b 0x1ad435b874b0c6e) (w 0x174454e84e50d2a 0x1f243ea8bf90706 0x1adc216874b0fba 0x13942f585f50d6a))))) (q (q (q (q (w 0x1ce43f286808dcf 0x9ec24b85350ba6 0x62c5fc83070c6e 0x10b43378749031a) (w 0x17c42fc847102aa 0xed411b84e50bd6 0x1b9c41b8a5d0706 0x188434a427b8bf2)) (q (w 0x11c6049875e885b 0x227224bc2d30781 0x159c2db45358642 0x19be29d8d208ba7) (w 0xee2340c0930eed 0x1d8a373c2df0696 0x13bc3d487c90386 0x5ee00b817a89df))) (q (q (w 0x2f0209cc25f0271 0x139419d47138796 0x17630f805c8677 0x2a3a03dc20700f5) (w 0x14f45aa47178796 0x1c961e58c748e3b 0x13b239bc3dd17f5 0x3e45e244ed89e2)) (q (w 0x1ce60e8874c81f3 0xaca1e8c3d11535 0x7ac55d42138426 0xace1e58a9e83d7) (w 0x17232fc2b90cbd 0xf8c39b405d8642 0x1cde270874e87c7 0x24415a89270359)))) (q (q (q (w 0xd2c1a2800e8123 0x23e04781ae8e87 0x12c22aec8b90ab9 0x5643d8474d8b96) (w 0x232c51f89028e9f 0x373a3aec9110f7a 0x2543b9476780c6 0x1e6630c86948eeb)) (q (w 0x1eb63b5891517a9 0x2d2a3ddc62111a9 0x58c56247cd889e 0x14723edc8bd142e) (w 0x1f6c3b547e38566 0x1fd659f885c8fb7 0x20266dc8e030f1d 0x40c03b86610d99))) (q (q (w 0x62c0c6825504b2 0x1e84268407786ca 0x1e3408b883e8207 0x60c03281a68317) (w 0x8f450741838312 0x17b43c14661844e 0x9245d947a18f36 0x3174004481f9736)) (q (w 0x163e2c788c6904f 0x1a3a417c1630e7d 0x31242cc468f9892 0x1ac0c445998d1e) (w 0x1a3e2708b7c8313 0x1f4446a87db10b9 0x20f603783cc8fb7 0x198c426cc731199))))))) (q (q (q (q (q (q (w 0x68c4ca46639216 0x21c656b888090d3 0x21fe270895311a9 0x15ce2b988330885) (w 0x21b2419c61511f5 0x221e4ed87a70706 0x2d0a0c1c1830341 0x76c3b5405180a2)) (q (w 0x19b633687b110ea 0x174a448c44f10cd 0x113469b45d385a2 0x192a226c5170a36) (w 0x8dc31b830704ee 0x7aa13bc3b50766 0xd8c1b0805f04e2 0x7ae250814a80bf))) (q (q (w 0x9c61b683130339 0xd92189c62518ad 0x266a1b0c6370d5e 0x1f4c3e58a2b0166) (w 0x24dc1f4463798ae 0x275438043e98aaa 0x4400b801b0f96 0x21dc4a486168aab)) (q (w 0x1ecc0e081c50f22 0x301230bc5030fa6 0xe544d182d30462 0x28404446af9a52) (w 0x314412580d501ae 0xe54357878919aa 0x34a416984971346 0x22627f84fb0a06)))) (q (q (q (w 0x704044886f1005 0x22630b84fb038a 0x140c04487ab1005 0x200a044c61709f6) (w 0x13ec30b80890f96 0x185e1ca88308113 0x3704357c1c31b0d 0x268c11886171812)) (q (w 0x140c044822109de 0x185e3578c088113 0x1abe1ca83450771 0x13bc11082e90c2e) (w 0xd2c028898e8c2f 0x13ec28182090416 0x185c3578dc080a3 0x82e277822105d2))) (q (q (w 0x13c40598b3b0a45 0x1dba30bc20f131e 0x1ef210ec75f043a 0x1abe3dc87b507d2) (w 0x1f543ec83e90fb9 0x55c10e86af0386 0x1ee40e187d882af 0x55a10ecd6908a6)) (q (w 0x185c078821d161a 0x82c1cc8af9069e 0x1554277800900a2 0x14604485030442) (w 0x1e943af8b691091 0x1a541bf40899096 0x13ec107855f07ca 0x55e30c851f09fe))))) (q (q (q (q (w 0x82e45085ef1129 0x263c2028b1f1161 0x13ec10781570416 0x18ec28f84f10c32) (w 0x2cc67d41578a3e 0x52418c81448417 0x55467f87a6841f 0x28f210eccdf10b6)) (q (w 0x55e106839902ae 0x57a1f4c5eb09ed 0x32443af44fb8be2 0x1be037843c89ff) (w 0x1d7a30bc1cf1aa9 0x20fa31dc837039e 0x38f42d546959af6 0x200e31180b28d5f))) (q (q (w 0x17cc418c6250001 0x226244fc75f113b 0x30ac22485b50b02 0xb5436e82a70116) (w 0x2e1400487730de2 0x5641298257105a 0x227c3b0833b06fa 0x11244fc4e5082a)) (q (w 0x1d7c6b4832513ca 0x1afc32b872718d2 0x20b42c086f50ee6 0x10540ac8899170a) (w 0x227c3b1838309ca 0x11421a8a62913f 0x22a630182349143 0x367a455c47d0969)))) (q (q (q (w 0x25443fa48ad9bba 0x95c5e448af876e 0x1e3c0ef87869163 0x75c3d848b38ef6) (w 0xc5c1468cf6916f 0x232649283649177 0x1e0a465c5f3106d 0x91468548d996ba)) (q (w 0x93e127840c91d3 0x4ba206c63b0f89 0x4ba31dc87710de 0x18ec0e787650eda) (w 0x43418e81a28c77 0x68a3b2c01300f2 0x21604282910872 0x18540058baf18f1))) (q (q (w 0x322401b827f04da 0x148a148c9bb05aa 0x1eca21cc53d1476 0x18dc43b876d838a) (w 0x20ac291851f1476 0x1f4a475c99509de 0x156a3b6c8770eda 0x17e43d2455b9056)) (q (w 0x21de2a98c168fa7 0x1e92480c5831a95 0x37a438049078be6 0x179c08a8342921b) (w 0x196c4a7864d0d4a 0xd0e070830103fe 0x9641a1809314ad 0xafc41c87e51086)))))) (q (q (q (q (q (w 0x1ab41b2465b8576 0x47232dc3770cb6 0x1a7c33382f70be2 0xd0c3268647067e) (w 0xd8c04680e10602 0x95448f86a7035a 0xed450886b504b2 0x1f9442183770cb6)) (q (w 0xddc6a983b31072 0x365c32e8cfa811b 0x197401b411d8b76 0x18bc19982531912) (w 0x188c41f42598ada 0x1804319857109aa 0xbdc0748259109e 0x212c34e811d0002))) (q (q (w 0xafc16283330c96 0xecc12a8301055a 0x1ad41b2836316ce 0x247c4c589c70e96) (w 0x1f9404681ab0cee 0xddc04880091086 0x357c0a881aa811b 0x1c12046c377011a)) (q (w 0x2048c12b0252 0x5462f9811d8c46 0x21aa12cc0b30a3d 0x188400042bf86f6) (w 0x2572180c5f305ef 0x147c6b889b703b2 0x42fc84f70166 0xcfe2f6886b0be6)))) (q (q (q (w 0xafc4c28d2b1bdd 0x27bc1d181d905fa 0xcfc28f8619136e 0x5340bc807110d6) (w 0x105465681bb1ae2 0x494048879b0166 0x17e427b81bd0256 0x5446b685f30002)) (q (w 0x5e62f683011206 0x17cc15fc6190001 0xcfe312886a85fb 0xae4412856f12f9) (w 0x2a43bb800908a6 0x2c3a1a1c08b013e 0x40bc8bd70b9a 0x23ec2fc84f70be6))) (q (q (w 0xe8e517828e86f7 0xe8c2b6c51f136d 0x5e420a80b30116 0x17e427b85f30002) (w 0x35b42f683011206 0x27d21d1c2fd02a2 0x300c3cd856f829a 0x26dc517845103c6)) (q (w 0x2cc04583a30a3e 0x17cc0008179082a 0xc0448185f909ee 0xbf40a88d6d0bda) (w 0x271c23a8a748747 0x12e41f384470db6 0x26dc0488705090a 0xe8c3bb825b013e))))) (q (q (q (q (w 0x1054059808b06f6 0x13dc2f9800102f2 0x17b418089030bf2 0xbf46b781511ada) (w 0x1c6c48c833e84b7 0x12e41f384470db6 0x240488705090a 0x22c05380a3013e)) (q (w 0x17cc0008179082a 0xc0448185f909ee 0xbf46b781511ada 0xcfe2f6825b1212) (w 0x36423c847509a9 0x2ac2ab870507a6 0x24364870f15fe 0x1a1c04889c70e52))) (q (q (w 0x26fc16182b90e16 0x209429483430db6 0x1ddc22985731856 0x96c4848583067e) (w 0x22c20a82fd1ade 0x35b4180890302f2 0x17dc2f687dd02a2 0x2462f985f909ee)) (q (w 0x5e6224851d0da5 0x17e427b84e102c9 0x271c23a84d28587 0x16940bc84430db6) (w 0x17cc00084c70166 0x33da1a1c5f909ee 0x21d463385311342 0x12cc2938553122a)))) (q (q (q (w 0x27bc43f8aff1452 0x1dac46988d511ea 0x2cc2d281790bee 0x13dc2f98001098e) (w 0xd0c28f862f0bf2 0x26fc39486db0e36 0x2cc2d281790886 0x13dc2f98001098e)) (q (w 0x24431082c30bf2 0x2372161c5f30002 0x17cc00086190a3e 0xdee30c88dc8687) (w 0x426380b30685 0xe8e2fc84f70be6 0x10f4310883d037d 0x2415c88250b02))) (q (q (w 0x260c0a689b100fe 0xfc41f683e509aa 0x23cc60e847308fa 0x12d425b88fd0ef2) (w 0x11bc24a861902ca 0x26cc16183a30a22 0x110c36d89c70bee 0x131c05985a502f2)) (q (w 0x17e427b85f30002 0x16b411a829882cb 0x1a2c00442358572 0x1b2c0b48715046a) (w 0x29ec24984c1183a 0x1e740f1893f00b6 0x1de447888a51306 0x1b844ce85ed0c32))))))))) (q (q (q (q (q (q (q (q (w 0x110c4df87290df2 0x131c05985a502f2 0x17e427b85f30002 0x426380b30686) (w 0xa662fc84f70be6 0x16b410a887711a9 0x234c48a87ad1452 0x242f980010bee)) (q (w 0x8562d281790a3e 0x21d4161cccd14cd 0xab416282a9054e 0x28a43dd434391a2) (w 0x234c3fe80a90686 0x17dc1bf851f0ed6 0x4a409585f30002 0x26744df8729042a))) (q (q (w 0x16940bc84430dc2 0x7210ac5f909ee 0x4a40958bcd03c6 0x8d41ff85ac8687) (w 0x18843b842358572 0xd0c3458009046a 0x1b14363852912a6 0x123c07384790dca)) (q (w 0x297c53d84cf029a 0xa6410a84e114ea 0x59409581250252 0x271c38d86f90e52) (w 0x1b8436d89bf133a 0x17b42d281790886 0x131c05980910bee 0x17cc00085f909ee)))) (q (q (q (w 0xf942e38b2081cf 0x2c820b2c3211142 0x202c1f284030e9a 0x172c58980dc842b) (w 0x273c3548a9d115a 0x197412285590c42 0x38a41658cbc846b 0x188412282350a9a)) (q (w 0x15644e786a90cba 0x2a7429e81650a7a 0x17e427b825b102e 0x8520b2c5f30002) (w 0x2a744e783e50f86 0xc8465188a1102e 0x14dc5ed42158ab2 0x171c7144235997a))) (q (q (w 0x91431082350596 0x2a7435489cf0a7a 0x13dc10a85590cba 0x96e2f980010bf2) (w 0x285214cc1d10ad9 0x188c6b643a38c42 0xb943bb82991a1a 0x35bc1d18bc9136a)) (q (w 0xd742f980010c32 0x5942f6825b0fba 0x44018009055a 0xa662fc84f70be6) (w 0x18646af83771add 0x73c6b681631556 0xb543bb88810c46 0x17cc000829905ae))))) (q (q (q (q (w 0x5942f6825b0fba 0xe8e1bb8d5e8533 0x188448184370ad9 0x35b42f980010eee) (w 0x35bc0b285ed0fba 0x1a444db43d384b6 0x23bc451875d14ea 0x17b448184151ade)) (q (w 0x34f415343f19ada 0x2504494808b065a 0xfc437a89390cae 0xa642f980010c42) (w 0x96c3ee8d6d02c6 0x1d121f8c1650bda 0xe8c494832d0652 0xfc41e9444786ee))) (q (q (w 0x1ef41188dfa87a7 0x71c4c883bf0f36 0x147c4db8871039a 0xf4a1f8c5ed0fba) (w 0x17cc00083f10c32 0xf4e0b2825b0532 0x1ef44c889d71971 0x240c5078a150676)) (q (w 0xd742f980010c42 0x35bc2f68d6d0532 0xe8c4a1429984b6 0x1f740b189b710e2) (w 0xa6428f85ed1102 0x2404e86191ade 0x35b42f9800107a6 0x5942f6825b0fba)))) (q (q (q (w 0x200c2f980010c46 0x17cc00085f909ee 0x1f545898cea82cb 0x13dc2fb81c703b2) (w 0x3dc2e742998bf2 0x54405940f78c22 0x17cc00085f909ee 0x175c07b84b487a7)) (q (w 0x176447443f188fa 0x1c941c086150b6e 0x208c30a4381912a 0x130439d44758ace) (w 0x1af44b98517097a 0xeb458b842513f2 0xd241bb83e519d6 0x184443c85650666))) (q (q (w 0xbfc2ec8ccd0c1a 0x272427084751a16 0x17b41c0848108fa 0x234c44a889311c2) (w 0x23f42fc84f70a3a 0xf4c2f980010c32 0xbfe0b285f711f6 0x10541c0c6210681)) (q (w 0x76440387b4884b 0x17dc67581e3075a 0xb6c5a9448191f6 0x23e401c86ce891f) (w 0x77c3b787b50dd6 0x494247887903ce 0x13dc2fb84950902 0x23ec2f980010bf2)))))) (q (q (q (q (q (w 0x1ed46e8876e898f 0x37e40e381d1069e 0x234c26387d50cd6 0x59447d83d30a3a) (w 0x2922263c2ff0bee 0xc0a293c8fb069e 0x27a402c83a3065a 0x237c449835d0f6a)) (q (w 0x1662fb87d51002 0x6b43b7808b0dd5 0x1643ea83a31556 0x23f4263852710f2) (w 0x17cc00082ff0c32 0x17dc1e9851d11a6 0x188c4e4405982ca 0x1f5402c81630607))) (q (q (w 0x5942f980010bee 0x195c6ae8b6280b3 0x15bc26886f50d7e 0x293c23989c909c2) (w 0xddc02c81251626 0x1474469852710f2 0x186447e85f909ee 0x17cc00083d305fe)) (q (w 0x16626381650bee 0xce41a98b0313f1 0x81c10683ab06ee 0x23ec17f861911fa) (w 0x131c2fb85f30002 0x149e0b2805919d6 0x252c3da886300ed 0x146402d84c108a2)))) (q (q (q (w 0x19cc32b86f90a2e 0xd045c286f5130a 0x138429388790c42 0x234c46f889306ba) (w 0xf4c30c88fd0a3a 0x17dc2f9800111f6 0x59402c8ceb098e 0x16455b88c280b3)) (q (w 0x1384293887905b6 0x186447e81511392 0x147446985f30002 0xbfc0b285f707a6) (w 0x1de23e871680b3 0x1da17fc45b08c2 0x38e438b407787ba 0x1cc42478d0a87a7))) (q (q (w 0x79c2408879199a 0x23ec2f980010bee 0x261421284ce88c3 0x11cc23085190df2) (w 0x186447e84e107a6 0x35a417f88d30892 0x17cc00080770c12 0x238402c85f909ee)) (q (w 0x1660b285f7112a 0xc0a119c3770465 0x17cc000816500b2 0x218c2728ade80b3) (w 0x9620b2c35d0f6a 0x42fc84f702a2 0xeb2212c5f30607 0x134453d814d13ea))))) (q (q (q (q (w 0x1d243a8898512e6 0x17dc43c83770c6a 0x16447b85f909ee 0x11860a889c909c2) (w 0xd3c3738dd11a15 0x10ac3358df906de 0x1dbc37c874914f6 0x58c2a48739130a)) (q (w 0x120646984e10faa 0xd3c143810d034d 0xefc44583bd1a16 0x11862e88460891f) (w 0x123c44583971a15 0x23dc240849508c2 0x23f403b89c900b2 0x13dc0a880b30c32))) (q (q (w 0x17dc21288d30bf2 0x17cc00085d90ba2 0xdbc247446191f6 0x1d2c119842b10f2) (w 0x29ec38186fb0d7e 0x4341178d6903c6 0x125458986cf19d6 0x138403b805911ee)) (q (w 0x23f44e4842511a6 0x17dc0a880b30c32 0xf447d85d90ba2 0x17e427b846108e6) (w 0x37e201ec5f30002 0x1f541fd866b16be 0x12d43928111007a 0x23f44e4846108e6)))) (q (q (q (w 0x17e427b81510c32 0x113c47d85f30002 0x16447b842511a6 0xa6456e403d8bee) (w 0x59431a84730ea2 0x174401e87b510c6 0x138402c88f706ba 0x23f44e4842511a6)) (q (w 0x17cc00081510c32 0x20b41c0403d8bee 0x42fb88631186 0x16447b835d0be6) (w 0x4360a889c909c2 0x1c941cb8485091d 0x3334528860d1a16 0x1b3a119c07702cb))) (q (q (w 0x4943b788f917ce 0x37e41d681e7092a 0xf4086823310f2 0x186447e842511a6) (w 0x17e427b81510166 0x17dc47d85f30002 0xb04192805e8467 0xecc1838d1b144e)) (q (w 0x16447b837716fe 0x272427085f711be 0x59443c405f82a2 0x1afc32b874b00be) (w 0x8cc53d87030df6 0x113c270803d021a 0x186447e842511a6 0x17dc4e4805911ee))))))) (q (q (q (q (q (q (w 0x23ec03b81510166 0x17e427b85f30002 0x17e1bb8736807b 0x29c6a28c870379) (w 0x1b4c5c3876a821b 0x235c57089ef021a 0x235443a8377117a 0x1054073416586f6)) (q (w 0x2f1c3fc808b014e 0x113c5b942338352 0xa646568c1c8533 0x6a404882330152) (w 0x424a8b4906fe 0xf42fc84f70be6 0x17cc00086230b06 0x97c2a382aa8533))) (q (q (w 0x17644cf821301ba 0x12d425880f71626 0x3de054853d18ce 0x21f4109cccd133d) (w 0x1bd419986bf16c6 0x11cc2e484cf0c22 0x1384054841501ee 0x16414c88c70dee)) (q (w 0xd7431184951692 0x13dc63385f30002 0x24429e803d0bf2 0xc640d242998352) (w 0xa6c65687be8703 0x242c466898312de 0x12545a480590532 0x13dc01e86230526)))) (q (q (q (w 0xa662f980010bf2 0x31e415382c310f5 0x2df435f82ad16c6 0x29ec19985530e06) (w 0x3dc2e486110c1a 0x24146c487070152 0x1254310829911fe 0x188c02c837f1692)) (q (w 0x13dc2f9800106ba 0x24429e803d0bf2 0x227c3ab42998352 0x29140b242c38ed2) (w 0x2d2431080a90426 0xf94633862300b2 0x2c9c29e835d07e2 0x4239829906fe))) (q (q (w 0xf42fc84f70be6 0x1c1a0b2c1a90122 0x18840b282138466 0x188c1bf8b49092a) (w 0x13dc2f98001007a 0x291446b41658bf2 0xfc41f2805902ca 0x244593853d06ba)) (q (w 0x13dc1bf803d0352 0xa642f980010bf2 0x3dc10986f682cb 0x2d2424a862102ca) (w 0x1640d4809106fe 0x41ae803d0c46 0x3de2fc84f70be6 0x17342e384a70961))))) (q (q (q (q (w 0x6a4048861901ee 0x13dc2f98001007a 0x27c03d40f78bf2 0x2f740f7865080f7) (w 0x17cc2fb82570aea 0x1ca438c87350cae 0xe4c1cb801882cb 0x84e4d08bfc83df)) (q (w 0x3012119c12b0379 0xf044c88afd049a 0xc640ce424d9946 0x147c4bd8a2a8533) (w 0xfc60cc814a875b 0x10ae6ad898d1b35 0x118605c855907a1 0x351a04dc09b09ad))) (q (q (w 0x1d9c0dd44818ab2 0x129e0598cfc891f 0x1bd42da86bf157d 0x22640ac84d30b02) (w 0xf4a263c37709ca 0x134e28e8b3708fa 0x1e4c3c487910bbe 0xacc4018b588a2f)) (q (w 0x145e6f187910a2e 0x2c7a293c9130165 0x12c424c852709da 0x2d5c6f044ed8a3a) (w 0xfb451580b30002 0x145c3c8851d09da 0x17cc3c144ed8f12 0x205c3d045278002)))) (q (q (q (w 0x145c276845b0a4e 0x1864276c7890f22 0x145c2ef87928a2f 0x159630e84ec8a7b) (w 0x263c59b80a51bc1 0x13b43c48791167a 0x145c2b280010a7a 0x145e2f9800089db)) (q (w 0x1e7229ec89d0f05 0x343c51545658c32 0x2b443ce45678166 0x1e5c31086190f2a) (w 0x1dec3c6878509da 0x5fc0b485f30002 0x15b629e87830376 0x1e341ac83010f29))) (q (q (w 0x256c229878302a2 0x27c05487550f02 0x13b43cb856d0116 0x13b629e87850f0e) (w 0x14f62768bcd0371 0x1dfc2b6c0fb0969 0x13b45e681bc8adf 0x15be01c856e8ae7)) (q (w 0x13b45e6853d0ae6 0xddc3f68b6289db 0x24c5378b388a7b 0x1e442b3851e8ae7) (w 0x3cc23645758f12 0x145a079c4331c26 0x145e29187830aea 0x15d60b4816703e5)))))) (q (q (q (q (q (w 0x26a22dac5f90f15 0x1dfa2dbc4dd09be 0x177e6a28af5185a 0x16d2117c765045d) (w 0x22cc6d987830bbe 0xeae391878f0756 0x1e0a2dacdc919a9 0x14242b2462f82a2)) (q (w 0x1d2402c8797089e 0x2e14378898513da 0x1e0c29386210f2a 0x5343c7878d09c6) (w 0x27c0dd817d0f0a 0x6e2293caf50efe 0x4c09481bd0ade 0x1e1c3bd8db90a4e))) (q (q (w 0x149e317878f0756 0x210441f89811029 0x236a2b2c8490ebe 0x15be3ee877703a2) (w 0x6ec5ec8035015d 0xcec41f40af8372 0x193619d87a48c5f 0x194652381870375)) (q (w 0xf3e1e783d70e2d 0x9361df824d14f9 0x9621ebcc911875 0x44cc865b8ab6) (w 0x2654277876d1196 0x196c4cd466790de 0x1f4c078466b8f96 0x7143b687ab0cb6)))) (q (q (q (w 0x1db4335899509de 0x8d2335c99509de 0x196a343c0b90d52 0x19ac333469d86fe) (w 0x19ae252869c8ccf 0x1dfa34ec3ab0f0d 0xb4c5a9469f83c6 0x124624888528d4b)) (q (w 0x1d52356c5f109ed 0x1df2362c7590396 0x1b1636281e1039e 0xd8a363c4711a05) (w 0x2d2a364c16306ee 0xb646e646e5838e 0xcac14a46eb9b6e 0x2464390899d0cae))) (q (q (w 0x6ec6568983029a 0x17e40af8c2d0466 0xcae12b835d0116 0x361a382c89d07ad) (w 0x1c145fe88990656 0xf5c15686eb082a 0x204c6e38cd70b06 0x28a2195c2d905be)) (q (w 0x1aac4f589ed087e 0x6045fe875306fa 0x29e46c381bb029a 0xab466b85830656) (w 0xb7c4098dc70116 0x85c14a418185b2 0x95c39a8165133a 0x112429186d282cb))))) (q (q (q (q (w 0x5943128760842f 0x1dc43bc82171452 0x17cc0008619012a 0x8341eb826f055a) (w 0x59616c82db0eea 0x594106830107ad 0x1e9410f883482cb 0x36d45a78b9f1ade)) (q (w 0x2bd40a6861906ae 0x1d7c0dd862105ca 0x33344a380911356 0x85e04e80950116) (w 0x35bc5df84e51ad9 0x36d43d288351bd2 0x2e7c3f3861906ae 0x4ac31082e50d22))) (q (q (w 0x6f441d875f029a 0x2444d581bb148e 0x33341088947136e 0x27404a808b042e) (w 0x33dc31182588423 0x35a210bc16505be 0x59410b8dc119a2 0x13dc04e8091012a)) (q (w 0x85e10883d70bf2 0x1cac3a586d70c65 0x17443bc8a290b06 0x17545a887750ee2) (w 0x91417086210c1e 0x5941568dc10492 0xf5c04e8091012a 0x60210bc2170422)))) (q (q (q (w 0xb7c60486210c32 0x59404e8211042e 0xef418f861082cb 0x17cc1eb8181868e) (w 0x5960b2800119f6 0x12943f0837f0dc5 0x85e1a38c3e8423 0x210fc5d90001)) (q (w 0x173c00042598bb6 0xa562dd852c84df 0x216dc5cd0001 0x172c000432b8b8e) (w 0x122e2dd848a87af 0x223ec47d0001 0x17240004485890a 0x171e2dd862c8a5b))) (q (q (w 0x29022e4c5d70001 0x16ec58f45cb8b76 0x173e40b80008b9b 0x2cf22eac92f0001) (w 0x244c00045d78b76 0xf7e2dd83de8bb3 0x1c722edc5bb1675 0xf8c000460f8b76)) (q (w 0x18662dd8cfa87c7 0x2059c0b30001 0x125400046218d52 0x188e2dd8c0a892b) (w 0x21d8c5bb0761 0x16ec2f14625999a 0x14c629880008bc7 0x2316c5bb0d71)))))))) (q (q (q (q (q (w 0xdec00046a99006 0xbfe17f800086f7 0x3f2355c8ab0001 0x85400040fd8b76) (w 0x1de03b8000842b 0x20f6c5bb03d9 0x134c00043fd87fa 0x159e2b3800089a7)) (q (w 0x2079c5bb01e5 0x1a1c00045bb8cb6 0x199e33380008cb7 0x2343cc850001) (w 0xddc35740018cd6 0x19ae46b88dd11ea 0x96e2fb825b11a5 0x217444c8c2d0f61))) (q (q (w 0xafc1bd883111ea 0x8ca35cc2f704b6 0xfc25b46d78156 0xfe055812b055e) (w 0x27ca126c2d50499 0x22743f342af840e 0xfc34586eb9796 0xfc2f98b9e8e0b)) (q (w 0x148201fc8310e0a 0x14860ac84e506fa 0x1c1616782c90029 0x22ca05dc0bb0e4d) (w 0x159c28f44ed89da 0x15450180d105e6 0x311c0a68a1b055a 0x34fc032807102f6)))) (q (q (q (w 0x1eac3d880a71bd2 0xce40f287b30e02 0x2b0c27681d71c3e 0x4ac0928129007e) (w 0x741e5810c80ab 0x1546578bcd03c2 0xbaa02ac1290256 0x80457887fd025e)) (q (w 0x15d455081850406 0x2ac05480a7185a 0x3ec7088c30821b 0x2a4055810d096a) (w 0x1544d981b9037a 0x31e45d78c1080ab 0x692054c00b05aa 0xa7424040ab820e))) (q (q (w 0x43630c810797b6 0x9a46cb82950b36 0x18620bdc57d0506 0x5ec31c8d97153a) (w 0x5ec31c860c830b 0xbac64d85cc85d7 0x18740c2859f07c2 0xbae27d857d02f6)) (q (w 0x30543458cc91899 0xa54633866f05d6 0x9a4038800b1b2e 0x167c1f0848b0506) (w 0x5ec30e857d030a 0x18620bdc6190026 0x98c6cb82951c52 0x15f40bd861f0b36))))) (q (q (q (w 0x434135417b8506 0x187c2cd8d97052a 0xa0c2be817b04da 0x43408e8d6c821b) (w 0x616239882e82f7 0x133c28e84e1136d 0x1c7c37984b108e6 0x35bc4a384150aee)) (q (w 0x31e464d82bf06ae 0x9a412985810b5e 0x20c4136859b0b42 0xa0c15f8a01086a) (w 0x9ae0bd810d0afa 0x369c6b789511369 0x9ac60882ad05aa 0x166c41882690d6a))) (q (q (w 0x434141857d057e 0xbae662835684d7 0x94c2c0826b0e32 0x15e20bdc17b0afa) (w 0x1d24319836f06ee 0x35bc30082eb0e32 0x94c2c085ed1b4e 0xafc2cd883104d2)) (q (w 0x5ec19982830afa 0x43408e8d6d021a 0x21ac02c884e82f7 0xa0c2be859b02f6) (w 0x5ee0868831057e 0x156464e848d0701 0x4d7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026944424528191602),(1,2312459644815663473045342135779359),(3,297137347494770285183347638311),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,100955858443749600448995342),(18,8412584596254762442891),(19,71946493676246668789299004826024402958),(21,34458075608697675058839570),(22,127242025229758921382625287),(27,1035924683063902376),(28,14429577351),(29,70729023424464184121835655),(30,15435522103),(31,118210050777247),(33,1504246260704862239),(34,1121528814205984944),(37,905307647808536711),(40,626470203914095002178630582305),(42,623986766646973886522093658145),(44,16173719607),(45,1585320401255899168),(46,1121528813870080169),(47,571966081251154743316013654075),(55,71334740861516985543000203),(59,126458267345010),(61,6494033124102673408139),(66,61964385023750113577902234),(67,66498447197157976588845200),(68,72544182955744959366873119),(70,309517350985362219609727647761),(71,34155733405747540530479118),(72,16643448862),(77,136129065463146919049809389030130734678022),(82,1139547611097522389),(84,623994626214575600481917567115),(85,66497856869814173953056908),(87,7895990177304360976528),(88,95668115996815),(89,121510666362994),(92,1121528813870252205),(93,37782326473739374294351901),(97,114910240563337),(110,1121523863450353816),(114,52174511276858908223245567086349860904),(115,393708457991631082978281766926),(117,127242468005662085500534803),(120,14362001441),(121,616566683415326501548720259187),(123,788217349924118560),(124,8634067138824306352275),(126,116010557792371),(127,102815008792726),(129,27808651527870649867649038),(131,623997044324487282064853688491),(134,15906201715),(135,7822122132917426733192),(142,1794162),(151,1085492869622939805),(155,297137347494716231541116469282),(156,1085463729074856075),(167,8301845566324644954248),(168,1794103),(171,1139534413736288408),(173,117570471193471488694116358),(175,14362820694),(178,106114750734351),(187,707150362641645626),(188,131956160462929),(189,16644939947),(192,16711688373),(193,544759510679549846363074363538),(194,12766097217358364368927),(196,8043618172539877081231),(197,981868287690530839),(217,15237726736054888390736),(218,716157013416091783),(244,166029410197518),(245,995412627986522248),(246,571997215223593967763821142131),(247,8412584596254762442899),(248,873790146729820294),(249,873792345753075846),(250,229),(251,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(261,136354274689239),(263,99516071198856),(264,9187491976833968545937),(265,58337533795945429102469178),(266,9187564043225575850098),(267,136902151200949),(268,2089335797133173826439968242941962),(269,111234457600773039487164461),(270,8043618172539943247899),(271,136905640812658),(272,711654513233231905),(275,95668787273862),(276,126455515512999),(277,126455112851590),(278,126455515504774),(279,544757696220778661555605741707),(280,106114617516185),(281,118208171458695),(282,75264524642111064458494120),(284,87421510361134),(285,4169401058205423108110),(287,1053944579802652841),(289,1040455772025503878),(294,9298244509315624296623),(295,128102769434758),(300,139104664068210),(301,1121528813399572535),(307,1058442681200550027),(308,1053944579064430763),(309,5050924178894741219571912292909196),(310,1053944578930204810),(311,1099002567986659442),(312,56826413419416140163268748),(313,12765709902292852555850),(315,64475265903537215234865257122017591328),(317,58034269075629479643316253),(318,1026919682966642856),(320,37783101309056862373797917),(325,136905573802137),(327,3579082722149448949774),(328,5111783787106199810153540585193647),(330,15705333875),(332,6936809037162194616460),(333,34156102444244243623182365),(335,3948040131521341022225),(343,9298244509315087335593),(344,7932964730244871307328),(345,8486529218331325161672),(351,2072690),(353,65892213201735360400810000),(365,15235440754),(366,9187564032778806075537),(371,864778000343957537),(374,95664692748331),(379,1925234),(381,103916332540050),(382,2072631),(383,596756620582909859418164707442),(384,1925175),(385,15100428343),(387,114859759342597481028821024),(388,9187505471138766872729),(389,517249969341432039186687935647780430217282),(390,128150416794022560659816468),(392,136904701190297),(393,12550651934),(400,136905372786883),(405,16443531378),(408,16980385949),(413,4612167953619255377949),(415,136350113341495),(416,15705358442),(417,64985629549024475609833505),(424,1139536065151385745),(427,16644915306),(428,32342123342433154566053902),(429,76171477090079192420417688),(431,117570471175457090184601610),(432,37782916774041237999403034),(445,123153624744032),(447,1597526),(465,86745039536134485736423450),(466,1139543212178546882),(469,1008889883777048600),(470,1085492869623144642),(471,15436562490),(472,8486484175187554664563),(477,1121502422705283248),(485,1761475),(486,128657491845258),(487,15436800195),(488,1044962122311319761),(489,126458267320529),(490,1139547611097522345),(491,134705409843314),(495,1135044009322422387),(497,1121528264047370354),(500,1753209),(501,12027736550504451858438),(503,968389382095683719),(504,8154289629232989577352),(505,117661167575174),(506,68006025366399825278615566),(509,309514329630138465305336471574),(510,8671010163816297185394),(518,864777999537848353),(523,7017998479299053705291418459914246),(525,7707909931336695836263705259753531),(528,128656552321162),(529,9298240007368015487118),(530,1843255),(532,86446239720617418101612566),(533,37781108803955435071840270),(534,1925207),(539,4612167956919937654801),(540,1121520016703013009),(541,1085494517749383337),(547,309512515282083773737479692314),(550,1010265462141132823407404531744),(557,8892357587952331268290),(558,8117274542246364078220),(559,4868357728522675976307766825582622),(560,9187564043226314358957),(562,8265123235304366096417),(564,15705227370),(567,131956429430928),(568,79168461332495),(570,136905372598441),(572,12470512451469814947858),(574,118211795902578),(578,118211661160562),(579,58337570689430827004280978),(580,995415378779332754),(581,981901281160478835),(582,136904768463029),(583,465519862299957406928664150155),(584,623994323983066653080077697088),(586,118208171499634),(587,106115221545105),(590,959382729375531144),(593,9003002017000365203609),(595,121510666363001),(596,37782510941182860168790047),(598,130868618297737561342558240),(599,73752592532275843088703636),(601,1657386792527601681),(610,2434136767347830231678982132613144),(611,4888575735318684794046332956573725),(614,309519165923762277076183547933),(617,596756620582909862167346430066),(619,123314123386405014953541657),(631,864778000343892001),(634,8412710713539151020189),(635,1753174),(637,14362820723),(639,869293696007716880),(640,106114684649625),(643,9335079443521531822237),(644,940945658153299779342303985744),(645,1135030266232520860),(646,70424098393610353373347857),(647,136353871896775),(649,1085495067505336465),(650,8634085138376321482785),(651,123709487775768),(656,940939013525403961419945697309),(659,67707778701016043375304728),(660,194621209362531),(661,309519165923789298674753200160),(662,16443400306),(663,708169410360627974135089586208),(664,1121523863517569138),(665,106694824587215559564427344),(666,136904701403248),(667,124806650757288),(668,32342160285472444234817567),(670,940931153109499728499986358304),(672,132503030833198),(673,9187311814154826997899),(674,37783101309053012002709530),(676,12765561280206010277919),(677,13577884607723579703350),(682,878288799226003489),(683,13282196222757367775272),(685,1026944424797028497),(686,8412584595705207955609),(689,8523332621290513440904),(690,579423646275020509530112311328),(691,68917073748280761432686706),(693,1121530463741853896),(694,118207903088787),(695,9150593953747551846433),(697,100955858443749600448995345),(701,716158662482116662),(707,132504104665233),(709,69521647356566916719771842),(710,307042076882487431396084695084),(711,4868357726706556795462998198312986),(712,8855419042361449373723),(715,3579078221848289452046),(716,75263897205082141758783521),(717,1135039063399415980),(718,37783212016547850265255962),(720,1135037413930541228),(721,11142342363015744405542),(723,111234162421339913628229664),(728,124526480426531339891343440),(730,75262753524965619140796440),(731,117269494288334069109948482),(732,37783174879836731571675161),(733,8412728725738234191986),(735,4612203982417885093917),(737,940939013525403965817992208413),(738,14429634643),(739,1135035763589070963),(740,136905641074802),(741,1135044010866016371),(742,981902930495455347),(743,1121528813870293106),(745,1121528812326477993),(746,1058473471284658290),(747,1040451375120064627),(748,120410953269362),(749,981902930294153331),(751,7932816110357723619352),(753,1135041810433212531),(754,1008893188151312417),(765,15053083658781287170102),(770,36574175444396339576037408),(772,8892357580805304238225),(773,1020099166546597742856454406176),(775,1135044010866090099),(777,1012669107979486760398422941730),(779,4169256927621567168529),(780,2031731),(784,1121528813870030962),(785,9298280541963484291187),(786,136902151151730),(790,1103501769634365555),(791,65891069336933316755275805),(795,1013431425616298014),(797,72846082531392026856136735),(798,139104932995265),(799,7121222421509420777611),(800,14429773959),(801,14351864145614343323654),(802,3121521),(803,14499438098204019736582),(804,16913186940),(805,14315123789751604543522),(806,47152719132924157069017130),(807,15089733908562725388294),(808,8043618173089699971210),(809,34156139337718097458356256),(810,3514655),(811,3547451),(812,623992510225402346361575964719),(813,75264524642111066337509490),(814,136905372786872),(815,279807093454505574191325200401),(816,76171219020334484086382726),(817,827020117424760866123944001550),(818,309519165923766780675810918429),(819,864778000343646241),(820,5111761502069281868893113536602144),(821,41875550224953368170963243486224515120),(822,1008911880117420065),(823,130304208887976),(824,1008911880251703329),(825,3547421),(826,3023135),(830,136354475982944),(831,1950141653927059470),(832,1116971880478400527),(833,14499591248083033849922),(834,14462787848422581518390),(835,136901345615986),(836,3187015),(838,1121502422637977753),(839,37783101295545513736011808),(840,1026944423119003793),(841,3383599),(842,981886976972283931),(843,3481903),(845,93469629595694),(846,1008911879848075288),(847,45944568216195854193926161),(848,3219811),(849,3579082722150455705617),(850,1121502421832638609),(851,3383611),(852,14832820338),(853,118211795402866),(854,1753203),(855,34156139261156903793131568),(856,3350845),(857,711649014735487006),(860,41376765160919001636205379462625837111),(863,3547457),(864,39880044803784925990605695044190699550),(865,9298167939323516395550),(866,711652313672458273),(867,100953939662616411647688735),(868,94905288935630121780789279),(869,14942313105852063088706),(870,15052993570294320398402),(871,1035908187906162790),(873,131956428898385),(874,55497419007053436558229601451265015874),(875,118209245339783),(876,37783101309053013345042446),(878,3481935),(879,3514703),(881,1121520016502046865),(882,309519165923789306921090277405),(883,869298093518168209),(885,968376734893293702),(886,12802603372845937917984),(887,32342160285446053338234894),(891,1080944184179867760),(895,3023201),(896,702641815480746012),(898,8412526042863006523531),(899,1053922586415644778),(900,2842959),(902,1504261105521393734),(905,118210788909194),(909,3416427),(919,968389381894381715),(920,136905372475561),(921,12987070839973862924320),(923,69820078277728850502443068),(926,136904768708820),(927,1558304301049856026),(928,13577366650333239771233),(929,8412584594056007590023),(931,32342160285460896812359702),(933,3416445),(935,8264843959346414444571),(941,34156139261156903793066016),(972,2072663),(977,1013431425616593053),(992,2951812335760220307470),(998,37783101309056310470508573),(1005,4746638510285410799007433988112416),(1009,8486529218330922451144),(1011,80273610948662),(1013,837749804301860922),(1015,864771402066083904),(1016,2730433392477196206094),(1017,8633913992795529773222),(1018,8265006138415116664865),(1020,981864992377716826),(1022,1008886590141939808),(1023,11677196303),(1026,27808651527886044909617183),(1028,8264852999535111446559),(1031,1292583126337929242),(1033,1135006073687965820),(1036,10551947470166701629462),(1037,123616834470152191827386402),(1038,8265010636518528974944),(1039,1040455770481967273),(1040,95668787273871),(1043,842268247806033966),(1044,136349642842136),(1045,15101141137),(1046,37783101309053563839152154),(1047,12765628834200420835359),(1048,1532018),(1049,15571140792),(1062,1135035763588563019),(1067,6862904954082770862138),(1068,34155733486824979280683033),(1072,8855491084563197567006),(1076,554663635604325655665584472097),(1080,9150593972440189042721),(1091,1135009371148263485),(1093,16711688361),(1096,1080966171660525626),(1100,4612172457219889520669),(1102,1531959),(1104,1121528813870227632),(1108,1621353596187115559),(1111,6490925728341436600939762757861424),(1112,37782879758955350617096239),(1115,8264843959344669401113),(1116,106115020071065),(1117,8744765601171123798112),(1120,240188176272882659873069162527),(1124,37783211921946417352228890),(1125,12885844032),(1132,1121502422704242712),(1138,309514329630070911311999664145),(1139,1080962878159519856),(1141,7932964729695451136033),(1146,9298240005718076661856),(1148,716158662482206859),(1149,2031846),(1152,37783101309060161311834144),(1155,10469924892),(1158,66194555391158202903085084),(1164,109412398870107955571154991),(1165,1504264404458881094),(1167,3383583),(1168,19647258430245742634549270),(1169,1080983763846643793),(1172,10551947470165694996502),(1173,1292568830941724704),(1174,8264979067335235330075),(1176,12986944725439260139551),(1177,1121528813870096557),(1178,34155733468806181718056982),(1180,3547423),(1184,10551947470165694996494),(1185,86441775180659589822799886),(1186,2031703),(1187,2031830),(1188,1884281),(1190,1008911880251637793),(1192,11806479192865622130736),(1195,118211527385238),(1199,309514328670813196232205615135),(1201,3121505),(1202,1715924790516776992),(1203,118208171548814),(1204,716157013415608374),(1206,968361341327933576),(1209,3514721),(1210,27808651491859996669722653),(1211,1445708812874547232),(1212,132504104665257),(1215,1292586425543950368),(1217,1134987379708313724),(1218,3383643),(1219,2892123),(1221,3416379),(1223,9335079445721964413122),(1224,12953493680),(1225,19647258394225192422604814),(1226,1008911880251736097),(1227,963857192078991494),(1228,14362869824),(1230,3547439),(1232,106114617548957),(1233,139101174358189),(1234,15771877406),(1235,9298028306845622304814),(1236,14315123807345938333762),(1237,16644292638),(1238,87421510426771),(1241,14430003350),(1242,16644571200),(1243,16644833376),(1244,15033172055),(1246,120410952949907),(1247,3383631),(1248,34155733468821026131673119),(1251,3416411),(1252,15436824666),(1253,1121502420356202632),(1254,968360241816297608),(1257,1008911879848984609),(1259,132504104575133),(1260,995401632870244488),(1267,9150566947541339070491),(1269,32644945066126123295170586),(1270,3481969),(1271,1135030266030686301),(1272,9298167906338033598497),(1274,118208171557017),(1275,7084382987553988771984),(1277,3121515),(1278,87421443227783),(1279,8892357587952935125149),(1280,1135037413930401964),(1282,8117274542246028517515),(1283,2028404386284037923462673126735878),(1285,11142315338119445266446),(1286,8633913992245169733770),(1289,76171218835662161023672476),(1294,11585073225236054728730),(1295,1360122824748253201),(1298,1080943079768596527),(1299,14020088508102268911676),(1300,13577366650333239574576),(1301,8412728729038447247554),(1302,7084252354570109820987),(1303,9298276025712023183453),(1305,16712007797),(1306,87421241925678),(1307,100954161428872561898864654),(1310,1116998823077904536),(1313,87421510361227),(1314,1843405),(1316,12953518253),(1317,136352327458880),(1318,13577312604388260847663),(1322,18136064199188913963876366),(1324,127007620407462),(1325,1292566082363932698),(1328,13356005721448725102666),(1329,1121528813870252208),(1330,1040455773166362759),(1332,118211795427475),(1333,29319698112917294823981078),(1334,29319698112917294823981070),(1336,7158178969948368552070),(1338,12765709902292852490266),(1341,1585329197751697440),(1343,3579064711052293357600),(1344,1657386792527921249),(1345,1585333595798052896),(1346,106115221495953),(1347,139101174431901),(1348,106115422945437),(1349,9187564043226314358984),(1350,34155733486844772838801434),(1352,309519165813032273038830600224),(1354,1562802403186180128),(1358,136905574195431),(1361,56826339524344657906688140),(1365,1288047087694594065),(1368,2951794321361710825489),(1370,990879339733221515),(1378,2951812335760220307473),(1379,10671538191),(1380,4169297444625050714129),(1381,1657386792259428400),(1382,623997044324487282064988283088),(1383,106390084321065885076029457),(1385,37783101309053012942479389),(1388,1008893182312103969),(1392,37783101309053563839332412),(1393,1121524407836917814),(1394,96768432914478),(1395,4612208486017445355549),(1396,856730678146176985348088758364),(1398,5682236721587380559901),(1400,7158129430352400441490),(1402,118208171483271),(1403,136902151151773),(1405,1878069771875745852),(1406,132504104689837),(1408,75264044855604722401665196),(1410,16711065657),(1412,34155991687204313848217632),(1416,100957333674372041076719688),(1417,118211594150041),(1418,1049439879589732502),(1420,14020088509751939129436),(1421,14429085767),(1422,1049465168827113642),(1425,1558361475721682970),(1426,132504104698001),(1427,1121523315976626377),(1430,118210788843673),(1431,16643940406),(1432,127008761258150),(1433,127008022642823),(1434,29319845686869884500394006),(1443,1855584755664781344),(1444,127008022716551),(1445,309519165923789306921090285597),(1446,96768164479022),(1447,716158662817660982),(1449,136902151110809),(1453,1026919682631098536),(1454,136902151209113),(1455,136904768495769),(1456,1121523866068074670),(1457,11806479192865622130720),(1459,11806479192865622065184),(1464,10604142622),(1466,616531922665428433212449357856),(1468,648596970684858415),(1469,5050916748228279694518374927654944),(1471,309514329630138468605683433504),(1474,1558304301117038618),(1475,309519165923712737481087778833),(1476,123615100291544634567647238),(1477,122407096840658888262115334),(1478,8412728729037172129949),(1479,98967590600758),(1481,1085463728873414798),(1482,623965304708415998803279527983),(1484,1085463728604979342),(1486,102815008792718),(1487,842260551895662646),(1488,106114684625049),(1489,106114214731921),(1490,106114483200145),(1491,106115221594269),(1492,869298643206905910),(1493,39216688545572550453213186462703657100),(1496,14429708423),(1498,869298644482064438),(1499,616566683046265496742223143065),(1500,869296444452053046),(1502,1008893188419747873),(1503,309519165923766777377276010522),(1505,67707778714526292569571424),(1507,7158124910807975280774),(1509,118210050646163),(1512,69823878766432928203858114),(1515,127008760782983),(1517,1121528813870399654),(1520,15436873824),(1521,1657386792259166225),(1523,87421443252359),(1525,1753191),(1526,1884374),(1527,14631485530),(1528,16913318012),(1530,864777994169081871),(1534,837768498281513018),(1535,96217938993287),(1536,120407194804371),(1537,3394610781114079592462),(1538,8412526042313250930856),(1539,6936818043812565958802),(1540,810742502202261534),(1544,9298244509318241452204),(1545,7158151948349799022735),(1546,1040455773099180166),(1549,127008760971335),(1550,1135026963334570077),(1551,8264857502583775559738),(1552,1585329197751664672),(1553,123159598211216),(1556,8486335536606225973407),(1557,1504261105521393678),(1558,118208171581587),(1559,1013422628717961364),(1561,1121530463137620135),(1562,968383331963191431),(1563,1135030815786959004),(1564,6936818043812565958807),(1567,106115422945461),(1569,851283146326794409),(1570,7121258451406152687760),(1572,136902151110825),(1576,8412728724089973784721),(1577,139104932602037),(1578,905307647808536721),(1580,9335174027362191507637),(1585,12322934006826255736902),(1586,9298140884736309698590),(1587,1121523315976298665),(1590,131955691233424),(1591,1080987620392738960),(1595,1139516820946280621),(1596,96768768655499),(1597,941344690761965702),(1598,7121294485151041167390),(1601,9187347845151808798750),(1604,9298280541963685331113),(1605,896308694488260742),(1607,131947905556534),(1608,869293696008462390),(1609,4624946526731039330177480918401192),(1610,828761847775830152),(1611,1288055334098952214),(1612,716156463526002742),(1616,8744810635517526139046),(1618,86865042857999),(1619,37783101309056312685330464),(1620,7084252339176946802713),(1622,87421711663243),(1623,96217939026059),(1626,96217938968721),(1630,1026919682631073959),(1632,1121502422705234089),(1633,1012654900665982928595003260938),(1635,37783101309053563100954672),(1636,139104932503705),(1637,5111761502066994175337067939487770),(1639,86869069873182),(1640,136904701386921),(1641,123708011520153),(1642,810742502202212376),(1643,1053941280395296874),(1645,15435980854),(1646,1080969470195408960),(1648,9187564043226314031272),(1650,80273610948723),(1651,98967590600819),(1655,1053944571010342955),(1657,14630674522),(1658,15033327712),(1659,1008905284121591904),(1660,702645114417979425),(1665,12323478933583933390862),(1667,225322920576877649162462814222),(1672,34155733486820580227538966),(1673,10551803352778528759833),(1674,8264974609920868843616),(1675,1008893184392421391),(1678,11806208974138932191257),(1682,1080969473349263407),(1684,106115489980561),(1685,1085463728873529489),(1686,106115489964177),(1688,132506721984685),(1689,34156139337732941200875552),(1692,6936682921528617214091),(1693,87421711753363),(1695,96217939001489),(1697,2069018727022511956627962493747206),(1698,87421711687819),(1702,12765709907790813421594),(1713,9298140877039728304144),(1716,15436218384),(1717,136349105971216),(1718,16644784218),(1719,16913465468),(1720,16644276252),(1721,37782879876034095910985742),(1724,981886983952621703),(1726,8117490716677812420753),(1727,118477903405421912725274630),(1728,37783396411922195417628704),(1729,995412625906122888),(1730,959367886237016200),(1731,810742502202245148),(1732,9298212975316300472413),(1736,9335174030110903369933),(1737,53198934853679317580349574),(1739,1884275),(1740,6862891410292029530143),(1741,10551803340134145040398),(1744,106115288629401),(1745,68915892990005414580166795),(1746,8855491099955487432747),(1747,16644522042),(1750,106115422855313),(1751,7121271967152904314910),(1754,16644964464),(1755,981883686357368922),(1756,711654513232846881),(1758,136353804320784),(1760,810742502202146832),(1761,54408008319310178454085665),(1762,139101174341777),(1764,136902151053457),(1767,56826155056903920744022156),(1772,9298212957725321977899),(1780,120407194738827),(1781,87421711728779),(1786,67705712670180088998838368),(1788,8486367051903113371681),(1791,67706967192906584519057504),(1792,12987070831177367224352),(1794,1134993977180651535),(1796,58034269170230913495998497),(1802,37783101309038718284464145),(1803,4612194984013112664081),(1812,76171514199766513923932334),(1818,1026944423521960093),(1819,963857741633405062),(1824,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab43af81e711c9 0x20dc6508b991082 0x2a41158bed0b16 0x212419d87a504d6) (w 0x94c29d805910a2 0x1c400b800b0b42 0xf6c136806d00ce 0x9a42e9866f043e)) (q (w 0x5ec50084351062 0x43414182bf0b36 0x18841d740a98afa 0x9a42e9866f0152) (w 0x5ec50084351062 0x43414182bf0b36 0x16441f40a98afa 0xafc2cd80a910b6))) (q (q (w 0x15f40868831023a 0x187c3f940a98506 0xbf441f410d8c36 0x7941d5417b8c3a) (w 0x8ae57a8df4843f 0x20d2135c44f14fd 0x318c42542838be6 0x71c3eb42eb9092)) (q (w 0x76448342f38f6e 0x144415f8cf90a4e 0x1ac2b681868703 0x187c4b381250372) (w 0x1f1427d83810c3a 0x187c15f87a5038e 0x351457a87e68703 0x1f143af83ab985a)))) (q (q (q (w 0x18621edc1cd03c6 0x12061cd82bf11b2 0xe0424083db09f5 0x15ea1c0c2bf0c3e) (w 0x1e946a28be71932 0x87c0ef8ad90ebe 0x14441c0883703ce 0xf6e04c81b08703)) (q (w 0x20fa240c29b02f5 0x37a43f344ed8c4e 0x1d7c5f3853b9802 0x1d7a2bac7c50f06) (w 0x2d7441b457786a2 0x15e60e681d30f06 0x20dc6e48ba9077d 0xbdc424457b83ca))) (q (q (w 0x100c2e680b28afb 0x1e9427c85050a0e 0x211441d8841038e 0x175c02844f98f8a) (w 0x263c1d2856706a2 0x211441d84f909e2 0xe96092895680a3 0x51c12580c312cd)) (q (w 0xe941f284a11b06 0x211441d8051024a 0x76442040518866 0x2114283898f0f4a) (w 0xeac4a343a59076 0x324427ccaf709e3 0x1d7c3d2839b077e 0x78c0ec87c5106e))))) (q (q (q (q (w 0x1d7a282c1cd03ca 0x140c3d281d51056 0x1e0c1d285051082 0xef41ca8c90874b) (w 0x14166e28bb90782 0x21022c5c79909ed 0x21140ef81db0aee 0x148c42045779076)) (q (w 0x14143af805103ba 0xe942bb88370b16 0x4945998b4e80a3 0x17a427b8969108e) (w 0x2a1c1a7884f0bd6 0x7440f387c5106e 0x1e942818841074a 0x4143f3450580a2))) (q (q (w 0x32622bbc8f918aa 0x141c2bb858b9a8a 0x31522bbc83b108a 0x15dc0da81230326) (w 0x48e422883b0a0e 0x6dc06880791931 0xef45d28bb88a0f 0x48c56c88370736)) (q (w 0x1e9428185050ebe 0x2d3a028c3a500a2 0x147c420412397ce 0x147c1c08840874b) (w 0xd64424405180a2 0x140e0ee83a48703 0x332c17b86110c31 0x2ed418f883502b2)))) (q (q (q (w 0xb4c5dc8815077a 0xb9416c82df1922 0x14ec41f87a500a2 0x27c0c3450597ce) (w 0x2ed44b3849512d2 0xefc30c8947128a 0x13ac2828b531742 0x147c5f388410a76)) (q (w 0x14163d2805110a2 0x14143c181d90749 0x140c3af45058f4a 0xe92281c7a50a0a) (w 0x1e9428187c5038e 0x7740e385748a07 0x144420850b03b2 0x251a282c7a50a06))) (q (q (w 0x2ee40a5428b8516 0xa2a285c2d9019a 0xf9424c849f1626 0x2914422883b1056) (w 0x15aa29dc5050a06 0xff627b85f107fa 0x1f9c1fe81290871 0x29c05188211092)) (q (w 0x20fc0ac8651105a 0x127c425883500f6 0x119c5da8b8f1456 0x148c624846318a2) (w 0x144428883b108a 0x14ec282850309b6 0x1e941df836f1322 0x179c2b3894687fb)))))) (q (q (q (q (q (w 0x140c41d88450a46 0xff421cc84f0a0a 0x28ac005865087fb 0x85c23180c51c6e) (w 0x324421c85230422 0x20ec422853b07fa 0x27f2108c5050a06 0x276420580530186)) (q (w 0xff6669834f0a46 0x1e0c1fe8967128d 0x1414108875f03aa 0x141221cc7a50a06) (w 0xff44a344638a46 0x7543c185030a0a 0xff63d282110ebe 0x1294092814f12d1))) (q (q (w 0x30c4ec834507fa 0x1e0c21c846319a6 0x140c108875f03aa 0x2cba0a7c5050f4a) (w 0x128428583c1069e 0x21142dd852318a2 0x127c14542119076 0x84441d884518a2)) (q (w 0x7043c181c30ebe 0x1e9428285030a46 0x13da0a7c14f0f8a 0x331c4b68849085a) (w 0x112426d82ad019a 0x212c28f8c370942 0x21441c1852308ce 0x75c3c1883b0ab6)))) (q (q (q (w 0x1d7c02881c50f8a 0x20dc0ef884103b6 0x70e42287a5029e 0x27c06780651485) (w 0x30dc28f8d831932 0x1e0c422883b0ab6 0x7143e2805103ae 0x77c42081db0ebe)) (q (w 0x70c3d2814f106e 0x30c09f81bc8387 0x1e0c29181c3009a 0x1d7c0e287c503ae) (w 0x20dc0ef884103b6 0x15f20e1c7a5029e 0x5342f88211905a 0x30c27b884b15da))) (q (q (w 0x12642918b1308ce 0x20fc28f84db0706 0x1f1441d855b10a2 0x77c4208051038a) (w 0x76c3af804d108a 0x53c41b81d70f06 0x21042ad8c370f4a 0x76c3af883b03be)) (q (w 0x1e940a78837108a 0x7ac62840c380a2 0x147c0e180c30a46 0x76c42087830ebe) (w 0x53c41b81df03ae 0x30e41d88450f4a 0x20da0a7c3f10a49 0x63c648850715b2))))) (q (q (q (q (w 0x3540a7814b0212 0x2b6206ac0c301a2 0xee43f38837036a 0x1e40cb818f020a) (w 0x32e065814b0186 0x21140658d8518a1 0x6ea065c0c31076 0x324441b8ad90246)) (q (w 0x33c348814b0212 0x20ec42280d50196 0x28c3f340cb8186 0xf0441b40a3813e) (w 0x31408280a315b2 0x20ec06186910196 0xd43f340c5908a 0x52a06ac06b01ea))) (q (q (w 0x1a4456c40c5818a 0x35c64888370247 0x211401a87e700f2 0x28c08480c51076) (w 0x32c061814b020a 0x6d43f340c58292 0x32640a28105031e 0x20dc09180c300f2)) (q (w 0x20ec42280811772 0x1a42065c0c50186 0x30c0a7c83b108a 0x6d614283a0831f) (w 0x30c0c7858b15b1 0x33c06a819c8387 0xd141a58c911752 0x20da06ac13d0186)))) (q (q (q (w 0x32c06280d50386 0x31440de8ad881ab 0x32c41d884501a2 0x30c06a81450216) (w 0x70c05181228387 0x514082883b108a 0x251a091c0c301aa 0x33c062834f0072)) (q (w 0x83c09188371922 0xfa20e1c0d50196 0x1ac04283e512ae 0x33c0e187e700da) (w 0x32444278ba901ae 0x20dc1a7834b1772 0x83c08581050246 0x31406580d5028a))) (q (q (w 0x316061883b108a 0xf943f3806d0109 0x21140ce810b020a 0x51a042c0c31076) (w 0x2b64051811f020a 0x2145d4883706aa 0x51a042c0c3041a 0x20dc56c80a3023e)) (q (w 0x4240ce83170726 0x2160618085171e 0x3d407d84b5128d 0x13c042806b0fce) (w 0x2f4060804d008e 0x2d3c4d64085818a 0x2d4c41b8ad90146 0x30402380c3010a))))))) (q (q (q (q (q (q (w 0x20ec4228691018a 0x2d3c0dd40858186 0x30c5d4883715b2 0x214062804d008e) (w 0x34e464c40bd831e 0x30c5a781b70276 0x2f404280c5008e 0x6742538996810b)) (q (w 0x4fc09d83b9018e 0x213c56c8837008e 0x210404287c50af2 0x30c27a80bd031e) (w 0x20ec062804f108a 0x51c6968bb8808f 0x21456c8837017a 0xee2023c047031e))) (q (q (w 0x30c08481411922 0x31c5dc83b88183 0x30402381a70102 0x2f40428ad9106e) (w 0x11e06180c5031e 0x2ad41238c990285 0x7441d240819742 0xef45d480810f8a)) (q (w 0x206023875f0186 0xe5c0d38287077d 0x20606180811772 0x21641b81e70749) (w 0x206023875f0102 0x1b6442485f10ba9 0x205404a85f5108e 0x112427b8c99195e)))) (q (q (q (w 0x25b441f82c5028a 0x148c20484030816 0x4bc5c684f31096 0x20dc20681e71082) (w 0x144428883b108a 0x204023875f0186 0x212430c85d4817b 0xae42f486d9108e)) (q (w 0x213c4d08815012a 0x20fc0a589cb1772 0x13cc20484030816 0x2144425846f08da) (w 0x1d7c05e80c300a2 0x2042198449008e 0x52c4eb8bb88183 0x304097846b0816))) (q (q (w 0x20ec05e80470186 0x2060408433108a 0x3065d082470295 0x18c0ce8ba90696) (w 0x7443e28169195a 0x2f404085231082 0x2f6023875f0186 0x1f9c0de802f0289)) (q (w 0x1f1469d80bd1932 0x204291884103a2 0xbe023875f0186 0x211c2f58b3309ed) (w 0xef41a7884f0bd2 0xbc0c881050fce 0x2140618c990372 0x1d7c64c81b90326))))) (q (q (q (q (w 0x206061802f008e 0x1b64042c42d1091 0x212c2798449107e 0x2104097851f0a46) (w 0x20ec42281e7056a 0x1d7c04a805110a2 0x25a46578815008e 0x21205ec0c302d2)) (q (w 0x20d4170884b1c2e 0xef454483c11752 0x25a409e80bd106e 0x32bc0b488150372) (w 0x30c02888510102 0x20601780470ebe 0x1d40b184111805 0x268460380b1106a))) (q (q (w 0x13cc5c7855d107e 0x136c0cd81990326 0x414084851f19a6 0x114c2068471005e) (w 0x744420812f1096 0x20ec06180810f8a 0x216023875f108a 0x8a442485e70ba9)) (q (w 0x2c415c80410db2 0xd2c4d0884f102a 0x20fc5dc834f027a 0xef420484030816) (w 0x148c0cd8b8d09e6 0x11c402888510a3e 0x4bc4258453081a 0x2043e281d11082)))) (q (q (q (w 0x11c3af88451076 0xbc08280850fce 0xf7c71a402f8186 0x20ec17b85230083) (w 0x11e02880c3108a 0x1d2c58c84091465 0x147c39584db171a 0x20da040c4491452)) (q (w 0x1e0c0e581c909fe 0x2044244085805e 0x148c1568851008e 0x211441d80c300a2) (w 0x11c4ff884a808f 0x30c41d88450a3e 0xb3405980ae808f 0x28f45d481950bce))) (q (q (w 0x1d7c27981e1106e 0x11c348851f109e 0x20ec42280850f8a 0x11e01787830186) (w 0x13cc2f380b3128d 0x20642780c30a3e 0x20dc1df8c491751 0x2114348875f03c2)) (q (w 0xbc3c180c31076 0x13c2023c0470102 0x78c3af8c910af6 0x79441b81cd0f8a) (w 0xbc3c180471082 0xe4c1df40478186 0x1d7c34888408103 0x20ec42281e103ca)))))) (q (q (q (q (q (w 0x21601787830186 0xe4c1de8347165d 0x11c04288370186 0x73427c87c4810b) (w 0x78c3af80c3008e 0xbc3c181e5106e 0x13e402340af9082 0xbdc01d40bd8186)) (q (w 0x304c3f38b9d037a 0x30c042883b195e 0x324c291403b808e 0x311404384fd0076) (w 0x2e9c18c8c2f017a 0x30c41d88450726 0x2bc023820d0412 0x784348875e8077))) (q (q (w 0x211401d8085906e 0xbc3c180c31076 0x2114042403b815e 0xbc3c180c31076) (w 0x30c01d8081015e 0x53c057403b808e 0xec3e281c90ebe 0xbe061802f0f06)) (q (w 0x13cc01dc20b128d 0x6cc3a440478a3e 0x112417b88491632 0x20fc198885109b6) (w 0x17444ff884b023a 0x147c5c684090c1a 0x11c422883b0a46 0x20419880408103)))) (q (q (q (w 0x20ec42280470a46 0x247c4df85728083 0x154c2ac854a808f 0x13dc0f6851e8103) (w 0x365c41d88450be2 0x21e57d86b6810b 0x2ac2057c2bf10a1 0x58c27b81030956)) (q (w 0x136c279883f0166 0x212c23884530a3e 0x21402087c5005e 0x1060a7875f106a) (w 0x10441d8845025d 0x2f627980b28083 0x10604288310081 0x3382061c0591b4d))) (q (q (w 0x31610380450596 0x223a063c74f1179 0x32e00880171c12 0x3c206ac5f300a1) (w 0xd2c00a411f8bf2 0x74400e4123868a 0x2f44121412f8ffa 0x33da0a0c00b002e)) (q (w 0x2bd43f7414f868e 0x1ff20c7cc2d1a8a 0x64e11981bd0686 0xba0cac1291785) (w 0x79445b41998be6 0x6cc65488748367 0x36e43e841b38d3a 0x37a44de87fc836f))))) (q (q (q (q (w 0x7746c341c395ea 0xbf402841c59b82 0x72e1ca8cf680a3 0x2b8a0ebcba90779) (w 0x1f9a0edc5530e82 0x21220eec17102ea 0x21220efc4150c36 0x79c3f741e18c4e)) (q (w 0x50a0f2c01d0ffa 0xc6c11a40498092 0xb44165865d153a 0x7ae51788da83cf) (w 0x220a0f6c6290529 0x14f2105c887145a 0x8a635f820f8e92 0x203a119ce090ff9))) (q (q (w 0x67a145c92902c6 0x214a039c06900e6 0x1462105c20b110e 0x1aca15ac76b1ac6) (w 0xa2c43642cb825e 0x1cc4ca428b919a 0xf601e83ae80e7 0x21f44298b4b1105)) (q (w 0xb463d4887510f6 0x116451486ff159d 0xcc655183bc8633 0x31e406782411b45) (w 0x97c091806705a6 0xfec428406783ea 0xbc420883f106a 0x91c1e042418f8a)))) (q (q (q (w 0xd56005812d027e 0x2ca012c1f50049 0x941de43838916 0x4b409f83550743) (w 0x18fc091413f8016 0x2c096813f0296 0x5046cb413f83ea 0xcc20a0c1f5052a)) (q (w 0x189c0a0406980d2 0x189c134414180fe 0x18ac034814100ea 0x54166810b023a) (w 0x7d409e83b90212 0x5065af861880d3 0x11bc1f2850f081d 0x68c28f8b5f00fe))) (q (q (w 0x2c403481410166 0x543738249059a 0x4c400b83b91492 0x42c084813b027a) (w 0x7d4005812d027e 0x1fe124883280d3 0x1fc128856911f5 0x1fe012800b045a)) (q (w 0x9403f83ed0ac5 0x1d203fc51f08de 0x506313841d04d2 0x35b43bb8a2f053d) (w 0x26ac2f68357136e 0x1d4054843c8297 0x2c4668814b083e 0xf4369824108de)))))))) (q (q (q (q (q (q (q (w 0x1fc1f281410482 0x444058851f0da6 0x941cb839b002e 0x65c11881f50716) (w 0x94098813b0216 0x66c005812d027a 0x945428069027e 0x4b409f813d00d2)) (q (w 0x48c06040698016 0x7d41cb80250322 0x1fe0fa869080eb 0x4f41a7803b0305) (w 0x1a403a817302ea 0x1d41de800b025a 0x1a6005812d00d2 0x186403e86a9034d))) (q (q (w 0xe8409e834f0246 0x25e203ac1f5004a 0x1a403a807d8696 0x1a60058131025a) (w 0x1d609383cb0405 0x263a054c1f507c9 0x7d422d40b183ea 0x4c60fa8acc8183)) (q (w 0x5200cc1f50031 0x7d4007401583ea 0x4f60fa84f4801f 0x301209fc1f518a1) (w 0x7d45ad414183ea 0x5d60fa8a2a8297 0x18220cbc1f50611 0x7d4580419b83ea)))) (q (q (q (w 0x9260fa83508463 0x9f2128c1f50565 0x7d465e426983ea 0xa7e0fa87e284fb) (w 0x8d2159c1f50e85 0x7d40f7423583ea 0xbfe0fa82fe83df 0x156a184c1f50759)) (q (w 0x7d4269433183ea 0x60fa800086a3 0x196a1aac1f50acd 0x7d44ff43a183ea) (w 0xeb60fa8704874b 0x79a091c1f50245 0x16442041e783ea 0x8fc0a041f590ba))) (q (q (w 0x1ec21f2c9910782 0x1ae444c87fd195e 0x47436b88bd06f6 0xfc42e85f3136e) (w 0x105442085f909ee 0xafc45e825b11ea 0x23544db85f3023a 0xb340e5425b9082)) (q (w 0x72e63b83c1077a 0xf041de82cd1bfd 0x8fc0a7437b9342 0x14843d889a106f6) (w 0x47445e883110ba 0x195c4c2874b0be6 0x235439a87290e56 0x22f20a7c8dd1082))))) (q (q (q (q (w 0x271c3a58521023a 0x16e468986771316 0xefc3d8838910ba 0x1e3c67b82c71342) (w 0x21041a3834f069a 0x154c2f9853086f7 0xb3416385a919ee 0x53c1bd83c1055a)) (q (w 0x1f4442088dd11ea 0x53e46a88d704b6 0x268c1a3834d19ed 0x53e4db814f0396) (w 0xb541df838d0499 0x26dc0228b1c8397 0x22ec67b85b304fe 0x26441e081cb047e))) (q (q (w 0x53e0a782d5077e 0x21520e5c9a107c9 0x9ca11fc89d00b2 0x2222126c3c7078a) (w 0xbdc44b425b823a 0x1bc436e891a84e7 0xf0c15f88a5049a 0x17cc11f889b078a)) (q (w 0x9ca126c5f304b6 0x110436d871b14c2 0xf0c059851d0892 0x8fc44d83c9078a) (w 0x17e444282bf114a 0x474126888d0be6 0xd4211fc8390be6 0x5840d6424d8166)))) (q (q (q (w 0x44c6614161812e 0x7b44184113847e 0x4fe09f851c83db 0xa41fc80611a85) (w 0x24d411d8a6d01be 0x8fc227809d1382 0x18649581ac8053 0x37e09581291305)) (q (w 0x22c3598bc70ffd 0x96e13f814a8477 0x1f22139ca5b0355 0x1b143c387630392) (w 0x32e00d80ca858f 0x172a1a6c2bf1b11 0xdee53183519846 0x4144e6824b028d))) (q (q (w 0xf0e2f9884a871b 0x2d8a1e2c5f30929 0x147a1e3c4e112ee 0x22d41e4c52306aa) (w 0xf0c425801b0bf2 0x6ac0b0811287d3 0xff611f864e87e3 0x26a2201c23f0d95)) (q (w 0x8fc3664409847e 0x103611f86828817 0x191a207c23f0c85 0x8fc1854411847e) (w 0x107611f86d48617 0x2e2220fc23f1715 0x8fc10c442d847e 0xd7e11f835e8433)))))) (q (q (q (q (q (w 0x56a21cc23f140d 0x8fc2c6415b847e 0x9e11f802688b7 0x1312231c23f09ad) (w 0x8fc226446b847e 0x11b611f85b6889b 0x202204dc23f0135 0x6a410e423f8352)) (q (w 0x1a60098068843b 0x87a0dbc23f036d 0xe0c244421f8a22 0xe0e1d2851e847f) (w 0x8b20e8c1d10cbd 0x6a4073422d8cc2 0xe96009848e81cf 0x11be4a6863b09dd))) (q (q (w 0x20d44288b870ebd 0x12264258849106e 0x1e9442886e51081 0xe9a245c849106a) (w 0xb4c69489910396 0xabe1578a128397 0x1c52247cd970239 0x17cc42844038806)) (q (w 0x192402a80f68943 0x5f4436888310a2 0x35bc2f9862480ab 0x21441498055134e) (w 0x4c4538af080ab 0xdea009c05500e2 0x7202ac55903ce 0xe4c6e040718d3e)))) (q (q (q (w 0x74c3e3417d872e 0x74c441437b90a6 0x17e41bf44ab8fbe 0x134e0f987e7098b) (w 0x135e270897f1281 0x4da278c1271665 0xedc610830507fe 0xc1635a86f9076a)) (q (w 0x10ea27ac9650c61 0x7ec1c242e385c6 0x137c231809b0d62 0x10220fdc11509c2) (w 0x110c1f584130d12 0x146437c89bf088a 0xedc1d982bd03f6 0x25040d78115026a))) (q (q (w 0x12f435f893902c2 0x45622785970982 0xaf42ab845b1501 0x9e418241fb8582) (w 0x7ec1da85ad0b56 0xfac48f80050d6a 0x132c3448711035a 0x1464204840d09c2)) (q (w 0x11142218c2b00b6 0x45437087030e6a 0x1622784c1097a 0x1cd4386845b0b55) (w 0x24a41c2405b8dc2 0xed41db833d026a 0x16e02d86bf1272 0x5742d686750355))))) (q (q (q (q (w 0x7f408983fd0aae 0x1c441f5805b03f2 0x118c20686890d62 0x138427184df08da) (w 0x25c22784c1097a 0x105a02dc0050132 0x19e2089c519130e 0x13d2075c10101d6)) (q (w 0x1124428858109c2 0x91423a83d5008a 0x2a7432e80dd0ba2 0x1112080c84b15c6) (w 0x214a08aca371246 0x35fa09ac87302c6 0x24a404c81ad8822 0x1f1a0fcc1611282))) (q (q (w 0x13843fc41fb9b32 0x358c6a28af51306 0x26f448641fd985a 0x734048427995ea) (w 0x37246d7433d805e 0x36b410b8dc2870b 0x121a204cdc90f4e 0x2e940a58bfd02d6)) (q (w 0x7642048af7185a 0x373a0b5c33d1b92 0x246205fc3bf017e 0x239c3838a2713f6) (w 0x1fe40fe805905ee 0xe6c4c185f3023a 0x34fc00480bf06de 0x2bdc6e48ba50376)))) (q (q (q (w 0x2fe57a8c2d1a8a 0x113c5c289850b61 0x239c4c181fd0e0e 0x17cc02c82bf05ee) (w 0x7f661687f915ee 0x351405f814d02da 0x2bd40f1802f174a 0x102619e816b1b92)) (q (w 0xb4c004816506b1 0x6ec0328d93055a 0x113c24a8701013e 0x16417b87b90f6e) (w 0x102413c87af0be6 0xbc57a8dc902d6 0xd0a0b5c33d03b2 0x8d20ecc1bd195a))) (q (q (w 0x1dcc10a89d705c2 0x1da43b8841501ce 0x17cc6b4811d05ee 0x33e40ec808b15ee) (w 0xcf40f1802f02d6 0x2e94641838481cf 0x39c2f28db902d7 0x39e28881cd067a)) (q (w 0x17942da81990c49 0x17945d2851101ce 0xbc4148db90a22 0x149c67c41cd81ce) (w 0x1ac1d241e38a22 0xe466a8071072e 0x177c0ec8c2d1116 0x39c0e681e315ee))))))) (q (q (q (q (q (q (w 0xbc0e681a90122 0x39e28b878e80e3 0xe920e6cc2d0455 0x6ec0ca80630532) (w 0x7661cd8a870372 0x23540fa8e1711ad 0xe40c941e390ba 0x73461681690ffa)) (q (w 0xc040f1419380e2 0x23740e6876b005e 0x654657800903b2 0x76603881930372) (w 0x7641c58271180d 0x6ec0ca806d00c6 0x1c461681930372 0x307c52187fc80c7))) (q (q (w 0x64e57a835d1796 0x17cc5df82f711a9 0x31c45e87b109ca 0x14446e40c790ba) (w 0x2c9446b802f018e 0x39c3d881d50ed6 0x364c169800900e2 0x1ec40ea876b0412)) (q (w 0x53a028c07101ce 0xef20ecc2d304ce 0x23746e283bf1a2a 0x2c9446b8051018e) (w 0x64c0e18af5005e 0x2404f81bb00ca 0x1ec40ea876b03b2 0x14603880e700c6)))) (q (q (q (w 0x33dc063839511b9 0xb9416f82d911ae 0x33c12583c0818f 0x2402880c71b26) (w 0x27c0dd806503b2 0x64c0e18af5005e 0x18c3d881d50ed6 0x1962028c07101ce)) (q (w 0x242f982f7057e 0x1440ca81bd014e 0x7543b581c30326 0x39c01780630f62) (w 0x544017405180e2 0x29e2f980b280c7 0x144063c6a90a3d 0xba028c02f0be6))) (q (q (w 0x17cc05e41938bda 0x12c42a382a2832b 0x94424f84990c1a 0x9fc371851f1056) (w 0xc5c16983a706b6 0x75603f84971a52 0x36b40e08c431b0d 0x1c407381d50626)) (q (w 0x125c694831700a2 0x2c428f41d580fe 0xf2c12481d483b3 0xb346248d6a83ab) (w 0xd1c6b5417d82fa 0xefc1de82cd1b82 0x268401781c902fa 0x754110807101ce))))) (q (q (q (q (w 0x320c048417d80a2 0x2420e4c9a1077a 0x72463e82cd1892 0xbc0ea822102fa) (w 0xbdc0a7417d80a2 0x1c4017817d0be6 0x1c45d2881c82fb 0x1c42cc89b68393)) (q (w 0x1fa0e4c1c900a2 0x7260e481d58796 0x4400d812d1365 0x85c4db41f580fe) (w 0xb6416f81f519ee 0x267468b82968413 0x23d42d482570e6a 0xbdc15f855311aa))) (q (q (w 0x217400488d70a62 0x33dc10485f3136e 0xb9416f82d903ea 0x1c401781c9055a) (w 0x9420bec17d00a2 0x18da0e4c51f1056 0xd520fac51f1056 0x1eac28f85230be6)) (q (w 0x6dc0fa81c1005e 0x14403880e702fa 0x8840ca802e80e3 0x147c02880710bca) (w 0x14602880710bca 0x1c63d185db0179 0xf2c28f84f30a46 0x15540cc83c8817b)))) (q (q (q (w 0x17cc00040bd817a 0x802000c02f017a 0x14205ec12700d2 0xe5c40940e79746) (w 0xbb466b417d8726 0x195c50e82f70396 0x58c2a488050dea 0xe5c280419597fa)) (q (w 0xef20dbc051077e 0x6dc16c80511b42 0x335c12b88c88383 0x11cc13782f70ba2) (w 0x58c2708199032a 0x14dc67b80631b6e 0x7bc17d817d17fa 0xe2c1cd839318fa))) (q (q (w 0xb6400481c106de 0xbc07381b705a6 0x71c67b40e78002 0x12d20becd871812) (w 0x5f2087c10f093a 0x402886e71a5a 0x244017419581ce 0x1b020dbc051069e)) (q (w 0x218430885530ba2 0x269402c8b5f0fb2 0x27c40fd84eb0122 0x14401783990712) (w 0x1e7c00087d1032a 0x30220e0c1b701ce 0x6de0db81c1150a 0x26da0e0c2f311a9)))))) (q (q (q (q (q (w 0x14400082d916a6 0x7d65d1817c8397 0x39c00080510396 0x2efc08e89ee8397) (w 0x27c446b87b10382 0x18cc3228a8083f7 0x18445af85d10aa6 0x7042c18d71069e)) (q (w 0x1441cc89f105ee 0x71c3dc836f0002 0x39c02881cb03ea 0x6640db81950002) (w 0x2bf403e817c832b 0xbc5a980c280fb 0x1440ca807d05ca 0x161a03ec0e70002))) (q (q (w 0x5f6028807d068a 0x35c20cac99100f9 0x1f41a2831f0c22 0xef407381c700a2) (w 0x6de028807d068a 0x35412c8611136d 0x7ea06ac051068a 0x54c06a85f305ee)) (q (w 0xbc0db87b110ba 0x4073817d00fa 0x3560ca82d30012 0xbc04885f30d0d) (w 0x30fc03e80d500a2 0x1f6028807d068a 0x5c00d812f0f95 0x17b42b740d58022)))) (q (q (q (w 0x2ef445c805081cf 0x3a097c00100fa 0x12609382b30092 0x14409080690595) (w 0x5f6000807d177a 0x49c0a28033096d 0x50c12383b8832b 0x322c39741b78696)) (q (w 0xb2c07d81b7139a 0x69c032819502fa 0x1f45de80510342 0xd2c0a340658002) (w 0x1240be81ef032b 0x1f45de8065072e 0x686028812f0002 0x6841658123028d))) (q (q (w 0x1941cb804902fa 0x4bc000807d177a 0x49c025406580a2 0x48e20384b68097) (w 0x4f4025817d028a 0x1f406a8bbd00a2 0x14a025c0650002 0x1f40288123032a)) (q (w 0xd3c073405382fa 0x5f402981430247 0x403e8051005e 0x1a34253856e80a7) (w 0x12c143819d1af2 0x1940978049072e 0x14c000807d177a 0x48c1dc404b80a2))))) (q (q (q (q (w 0x14c02483970096 0x1f45de8051005e 0xb2a024c12f0002 0x2a2007c00f002a) (w 0x2f458a404b87da 0x93a029cb5f069e 0x1960a484b70066 0x3c032806900e9)) (q (w 0x3541a78b5f00a6 0x1440248105025e 0x39c000807d177a 0x6000807d005e) (w 0x3e07781950031 0x5343f581fd030d 0x6a40488af5016a 0x1b3c6708bb68093))) (q (q (w 0x7dc10085f70122 0x27d403581a9001e 0x32d44b389b315ea 0xf141014053824a) (w 0x26cc4fa806b00a6 0x14e092896715ea 0x51a032c03912cd 0x368403ac3bd0322)) (q (w 0x3c10087fd038a 0xf244fa896700d6 0x19409289b300a6 0x3e01780510002) (w 0x19400784950405 0x26cc4fa896700d6 0x3e0288001024a 0x4941de831d028d)))) (q (q (q (w 0x3c02883450002 0x147a000c02f0be6 0x37e4469400f8166 0x14e1bd885c80a3) (w 0x147a032c19310e1 0xc425b406b8f46 0x1fc16340318066 0x2ec4008800105ce)) (q (w 0xaac12282688067 0x8fc1f7407d8552 0x42c28f84f30f46 0x49c0a28011001a) (w 0x49c08780310066 0x36018800d0066 0x4602885f7005d 0x433881271666))) (q (q (w 0x1362006cbb1001a 0x2372018c48302e2 0x4240da40338956 0x14603c8a050346) (w 0x18c0c383c5005d 0x40d981250372 0x2f404f81bc817b 0x40d981250cda)) (q (w 0x1aaa05ec1cd013f 0xac206ac02f0be6 0x39e0008125043e 0x352077c21f031d) (w 0x27c6a280bd01ce 0x3560b4822e817b 0x354087c1990165 0x3ba06ac12501ce))))))))) (q (q (q (q (q (q (q (q (w 0x1172073c09f0002 0x1642cd40ef82ce 0xbdc15f83cd087a 0x3bc1ec8203005e) (w 0x17cc00688f90106 0x3bc3f5802f00c6 0x29c00688f90106 0x2f406a802f01ce)) (q (w 0x1fd2073c09f00c6 0xd62077c7eb01de 0x32d400482b7158e 0x80437b857f19ae) (w 0x7dc26982050406 0x3400087f90fde 0x3bc61688f900c6 0x10cc217819b086a))) (q (q (w 0xf6404180e70892 0x35447c800d0002 0x39e04f8063017a 0x2cb405483ed0079) (w 0x30b43f7821f1366 0x23e4017800d0002 0x27c03180bd01aa 0x2f604f81cd01ce)) (q (w 0x40068c2d03c9 0x44e981251bd6 0x147a04fc09f017a 0x34ac004407180e2) (w 0x35615b88b0817b 0xbc03180a70a3d 0x664333409f813e 0x29e0ea809f0002)))) (q (q (q (w 0x4844e6838d18f5 0x73c3f740e7801a 0x1c2077c6b3003a 0x39c077801700c6) (w 0x29c16384ef001a 0x133a00bc001013e 0x1b6c4e3882f0d86 0x52038c70d082a)) (q (w 0x2812053c39f073a 0xc0401740e78216 0x1abc160843881df 0x235c192825507b6) (w 0xd9446787d111ea 0x10541bb8a7506c6 0x289c3ec412380b2 0x15c09181630992))) (q (q (w 0x12d408881210466 0x24e432b89c70e96 0x1b8436d805908e6 0x3bc28a870d00e2) (w 0x19c4224803306ee 0x5c031846500a6 0x341f3809f0002 0x3be01782fd005e)) (q (w 0x17cc091c47d0961 0x4be02c802e824f 0xeb406685431929 0x105417b8514819b) (w 0x4ec0cf814d09aa 0x19c405080cd019e 0x50e4a6899500f2 0x1f643618ae1199d))))) (q (q (q (q (w 0x254419286c8828b 0x247c15b898b0d6a 0x192a0b3c8190cee 0x19ac20782550582) (w 0xc9417782f10a2a 0xf6c364836505ee 0x50c37a89390cae 0x233c46b81670012)) (q (w 0x5140e981630ff6 0xbf4438803306ee 0x11242e6823f0bda 0x15c017806308ca) (w 0x14c0068233025e 0x12c423984b70222 0x3bc000809f002e 0x15e077802f024e))) (q (q (w 0x3bc02b8121096d 0x404f80170ce2 0x10cc2b6819e80af 0x273462a80c90152) (w 0x265433881050242 0x400b80cb129a 0x446540c9813e 0x138415f803281df)) (q (w 0x3bc17b85150a72 0x1194029844907ce 0x15c3e4806310ea 0x3be000809f002e) (w 0xdbc17b8ae10a29 0x334067813b0306 0x20640d880090116 0x13842a486f51272)))) (q (q (q (w 0x14c4da82fd0066 0x1f2409a887508ca 0x15c065819b10fa 0x34064823300f2) (w 0x19c4017894d132a 0x2cc000809f002e 0x11cc25b811100c6 0x3bc2e680ef0962)) (q (w 0x17244da403380c6 0x664059847d0946 0x19c44ca80570066 0x27c0318001002e) (w 0x2a407d8d7c802f 0x4840828a69096a 0x3440c480508067 0x148c008405181ae))) (q (q (w 0x46000809f002e 0x43a028c07900a1 0x3154019805780c6 0x6e08281210036) (w 0xe3425b8c8b1399 0x23ac090800d0036 0x6e04f80010242 0x48a019c0170a45)) (q (w 0xb5c00440c9895e 0x10f42c0842313d6 0xc5c0a380c90152 0x29c00a8415063e) (w 0x13402782850a2a 0xdbc06880d305ee 0x1cc0c1814d0312 0x12941bf8017033e)))))) (q (q (q (q (q (w 0x1e4031846500a6 0x2654006801b0466 0x404f8033129a 0x142029c19900ae) (w 0x5c09d802f05fa 0x3400d823300c6 0x26540298057129a 0x14604f80010066)) (q (w 0x13406b82450291 0xa3403780d280e7 0x1cc0538015036a 0x14425b83ed0152) (w 0x44252837f002e 0x3400d823300f2 0x42c0848057129a 0x4019899500a6))) (q (q (w 0xa245d54011813e 0x13402780150152 0x21a40c480d101a6 0x14c084810b0022) (w 0x2534119807900ae 0x12941bf8033132a 0x27c031800d0002 0x19c2006c01b002e)) (q (w 0x404f800d0066 0x1baa000c1991062 0x366a280ff0256 0x1f9c05a80bf067d) (w 0x49457a8c2d0fd6 0x372402440119a8a 0x2e943f38017867e 0x2bd46a28c2d02da)))) (q (q (q (w 0x5b400b40118022 0x1f9c5d280110372 0x4657a8c2d1a8a 0x1fe415f8b7f1305) (w 0x1bdc08e82b7089e 0x1f9c00080590be6 0x440c780090fd6 0x3dc57a8c2d1a8a)) (q (w 0x7346a287e70fd6 0x340008af5185a 0x5e0008468801b 0x33443438a4919ad) (w 0x17cc1a08357069e 0xe4506401b9092 0x2122005c00b0c82 0x113c1fd403382a2))) (q (q (w 0x1643eb88ff022e 0xafc432890501ee 0xcc46285f31062 0x6c3ca8849002e) (w 0x241a688588073 0x1e5442480330072 0x20c443240498036 0x13642485f300b2)) (q (w 0x59404a807b0ee1 0x12c416d8242809f 0x26fc0278a3707ce 0x146466b87070df2) (w 0x33445a484950c4a 0x113c02487d7069a 0x17cc1a0804d11fe 0x2400d8849002e))))) (q (q (q (q (w 0xcc23488c50072 0x940b483a4802f 0x9600b83568037 0xce32e831b1539) (w 0xed2024c25d0011 0x5c46a404d86e6 0x14649688bc809f 0x1e9442487cd1095)) (q (w 0x61425a4053906a 0x36044db40579092 0x26d44278d6f06ee 0x186415f8da700c7) (w 0x3534432406f8186 0x194037407390ba 0x131a032cd6d0352 0x10543af8d7108ce))) (q (q (w 0x35bc1ab808d0082 0x58c17b82bf136a 0x19430c80c31b4e 0x11bc233852280df) (w 0x35b403281a900de 0x2f8c1fc813680cb 0x1841b9837113da 0x114c55886170cf6)) (q (w 0x1a043bb8941058a 0x36d2030c80d02c6 0xc142d6406580ca 0xafc0f5406f889e) (w 0x58c4db8079966a 0xfdc610407b9b4e 0x261436e86f90e1a 0x1ba423c882f0de2)))) (q (q (q (w 0x25c1af83fd08da 0x105446087c109ba 0xbdc08d81191206 0x23b4406884f00f6) (w 0x58c4db844f128a 0x184c205407b9b4e 0x181c25f860b1242 0x29ac48f84dd09be)) (q (w 0x2360b18929166a 0x308454180e30055 0x247c4e386f9105e 0x1b74186402b8cee) (w 0x36c40d891b06e2 0x7e420583e701c2 0x130c25f84b71612 0x17b430185ff0c0e))) (q (q (w 0x137c26e808d0222 0x12e204ac44f1182 0x1be41f38985030a 0xac04a8c2104d6) (w 0x212420a88c109be 0x1f94046811105ee 0x113c03d85ed1086 0x26dc4a389451b4e)) (q (w 0xae03286191ada 0x228c1d182491add 0x1aac09f407b909e 0x18403d89290222) (w 0x1860b189471146 0x1e9415f8ad310a1 0x105403085ed0082 0xd5c6b6803b1b4e))))))) (q (q (q (q (q (q (w 0x14fc032802b05ee 0x1fa015c9b50c32 0x17ac33e8dbd1146 0x6a4333800101e2) (w 0xac30c81cf03a6 0xac00080f11496 0x112c27485188057 0x134394806e8077)) (q (w 0x12ec226404d8d6a 0x18601d8a830816 0x6ba032c3a30355 0x186408e406f8236) (w 0x25d2015c02b00f7 0x22fc325408d89c6 0xeca04ac16302b6 0x27e2c08087810e))) (q (q (w 0x29e41f873f1091 0x1342015c02b11f5 0x138433b89c70b8a 0x1544fb865c816b) (w 0x186c1a880b914c6 0x8d202ac02b0ab2 0xce05c82e30066 0x188c25a81110481)) (q (w 0x17c40af80330892 0xac30d81a90be6 0x294054403380aa 0x31413e40558642) (w 0x164c219823d18b2 0x2c9c02a88a11b22 0x1560158bdb0ab2 0x298c32e81e713ed)))) (q (q (q (w 0x2fe2ac83d108c2 0xa5405f80550b8d 0x338202ac02b0066 0x2fe53182e305ae) (w 0xc8405f80a50335 0xcc14a80550b8e 0x11d41d040338056 0xad2052c02b00ab)) (q (w 0x247c4df89730ae6 0xab41db86b50d7a 0x2fe32e8333042a 0x2a7405f832b07a1) (w 0x29422482bf0ab2 0x152052c02b0066 0x66a05fc02b0066 0xcc05280bf0b9e))) (q (q (w 0x2a2019c02b0642 0x27b404040a58bba 0x2fe28c85f30dfa 0x2043af80470e51) (w 0x3162c8858e8103 0x57c01585f30101 0x1a5455840818be2 0xf9c2f980c98ebe)) (q (w 0x18342ee84fb0b9a 0xac01986d30102 0x26740f480268103 0x235c1bb8616804f) (w 0x2174028876b11ba 0x20fc26b88348197 0x32c2f9885108e2 0x20601986d30102))))) (q (q (q (q (w 0x33d4065c5f3191d 0x17cc34a40cd8066 0x11dc17a80ea819f 0x26c20783f11036) (w 0x16c26f846d0816 0x12f404b80990226 0x1f02002c4c1000a 0x186c175405b83be)) (q (w 0x137c36e846b07ee 0x24a459a867b09ba 0x1f9c12f82a48137 0x6b425b80d90a8e) (w 0x25c04c809b0222 0x339c164805b0116 0x143c18cc909e2 0x14fc2fe85f30fca))) (q (q (w 0x210a002c561094a 0x186c02b40d18be6 0x17cc37c8111130a 0x344002893114d6) (w 0x1614180cf19e6 0x6b425a80d90c59 0x29aa02bc4a50222 0x25c04c80570136)) (q (w 0x17f406e813300b6 0x1f9441f860d094a 0xb3c08640578be6 0x34402b82070446) (w 0xf0c0028283019e 0xcc0158081019a 0x20fc1c08834800b 0xadc30d809d0be6)))) (q (q (q (w 0xf0c67a80050012 0x1627d8033019a 0x2c8a02bc2c1076d 0x44437c84b5130a) (w 0x13841fd815f0a32 0x25202dc1630952 0x16c6794081866a 0x33d406582830942)) (q (w 0x57a002c033000a 0x1bb453a405b8bf2 0x250c494843f0652 0x58c227890b0746) (w 0x25e64789231122 0x9da02bc33700ad 0x103c38a81ff0436 0x26e0ae8307083e))) (q (q (w 0x1ca037c09900dd 0x15c037809b05ee 0x26144f6874b02c2 0x1bf437d86bf1272) (w 0x138428c87030df2 0x1fa44368867106a 0x84202bc53f10be 0x2144425837709c2)) (q (w 0xca41fd407382c6 0x2c6c220409b878e 0x1b7417b884d0516 0x32e04d89290cf6) (w 0x12dc23983e700e1 0x44417b8905096a 0x192404d81a90196 0x17f402b80730136)))))) (q (q (q (q (q (w 0x106a02bc2bf012e 0x1cb2038c51912c6 0x10042d38099005a 0xc9c235809507ee) (w 0xddc5b18d1d066a 0x169c216840a805b 0x1aec48f89ed00de 0xb6498802d0d6a)) (q (w 0x24e45b1806f0101 0x19401687030d7e 0xaf403884e909ce 0x23142c1875b0582) (w 0x1fdc01585fd05ee 0x216c1bb88c7117e 0x30cc150402d894a 0x1fe42e882530142))) (q (q (w 0x1214156808712be 0x243b48329065a 0x2ccc25a84b70eb6 0x23142c1852b170e) (w 0xac016811105ee 0x216c1bb88c7107e 0x25c02b88cd17de 0xac0198005057e)) (q (w 0x23742238840805b 0xb442e88bd00a2 0x82002c005057e 0x1be44df87031272) (w 0xb60028d968043 0x2614114403385ee 0x10542708a750dea 0xebc0b1834117e2)))) (q (q (q (w 0xcc01689c9057e 0x145f080050056 0x2a742f184b4800b 0xce30e8004805b) (w 0x16b447880270e69 0x9e04e82b71522 0x1114370867f0969 0xf9c2ec4051889e)) (q (w 0x196313829480af 0xd240228595171d 0xf5432e81e701ba 0x27c022406f8ab2) (w 0xddc19985d1008b 0x214432e8a9d03ce 0x38a2039c5f300e3 0x18740398627052a))) (q (q (w 0x1424782830056 0xb14023804c80e7 0xffc27380068103 0xa44c9858914f6) (w 0x9c15b86530042 0x1e1bb84a5013a 0x3e409680e70841 0x2a423d84b509b2)) (q (w 0x2c143194027827a 0x1cac35f874b16c6 0x172c2a987410e6a 0x9c1f0858306ee) (w 0x189c424848b03ba 0x240328b2714ca 0x323c040875f000e 0x20d43f288511096))))) (q (q (q (q (w 0xcc03980050bfa 0x6a401583cb0a7e 0x1424784fb0be6 0x9e08e8004800f) (w 0x18640074029800e 0x19603d8033928e 0x2b9c27285c10175 0x2c40bc80c880e7)) (q (w 0x1cc42882490c7a 0x12d425b847307ce 0x2143d2883f1076 0x1ee41a85f102be) (w 0x32463683e70b99 0x18f405881790a3a 0x1d2c2e188510492 0x10a433b898b138e))) (q (q (w 0x57c2eb807b0222 0x20fc41a87a50be2 0x1942f980851076 0x17e4007815e80f7) (w 0x2e4c425408180f6 0x94c416808b08e2 0xcec1be84e51ae6 0xc00482bf10a2)) (q (w 0x20d402088490f4a 0xbdc040883f0d2a 0x47403dc53f00f6 0x782043c5f30103) (w 0x147422487c10ae2 0x9cc31a863309b6 0x54c215837d0b82 0x111204ac0850f4a)))) (q (q (q (w 0x136c31183e702f2 0x44431a84b5096e 0x10ac1be80950b82 0x17c40af861d10a2) (w 0x19dc33d874b0dba 0x54c3af84711556 0x20ec41a87a50662 0x1ec0408087010a)) (q (w 0x27bc59a406580ca 0x26846db407b843a 0x1da2040c08f082a 0x2040498e0507f6) (w 0x6a436980c500f6 0x248a040c14f0072 0x2e944f7807b0e8e 0xe404082d30282))) (q (q (w 0x385c0624039829e 0x1b4c3ed82b5002e 0x344433440178352 0x1ee0d489ef0cb2) (w 0x335c47389191b6d 0x198c00b807b174a 0x247c38d86dd0df2 0x325c04e86770cf6)) (q (w 0x19431280390012 0x5e17b8cd100b2 0x195436f81150a5d 0x6a404e8a0b0d32) (w 0x58c05a89408073 0x1f40c5879d0116 0x18343088547069e 0xe4004814f0a5a)))))))) (q (q (q (q (q (w 0x189425a84b707ce 0x45c197804f0222 0x19402c801705ee 0x2dd44334017857e) (w 0x2ff416c82151122 0x10dc3b0862519a2 0x21b427082f7009e 0xafc032885d10b6)) (q (w 0x1e200bc05b002e 0xefa01cc9b7089e 0xa9c033826d04fe 0x22c04e800905a6) (w 0x2b243e08d710eee 0x240c3cd84150536 0x113c01c82f7022e 0x369c6b68db513ce))) (q (q (w 0x1944db80c30bda 0x1546474017802e 0xafc42082410892 0xafc6b740398352) (w 0x92027c74709c2 0x210401c804f05ee 0x1e0a01cc835107e 0x241f8875f0d4a)) (q (w 0x214400180b5086e 0xbdc2fd82bf1092 0x1a5441f853f094a 0x13e2fe87e5106a) (w 0x13c0af84a9015d 0x44441a883f1082 0x13e03280170072 0x94c1fe80e106cd)))) (q (q (q (w 0x195c37c82a700c2 0x2614045802305a6 0x1bbc0b0875f0dea 0x138405a843714ea) (w 0x105400482bf10a2 0x251c17b88490006 0xe4088804f109e 0x20fc03288410a7e)) (q (w 0x1f9441a88430d2a 0x5e2f98003802e 0x188c2708a8d1095 0xbaa011c47310a2) (w 0x186c41f80a70e12 0x11cc1f380230c7a 0x8e41f84b5096e 0x11442ac85130ebd))) (q (q (w 0x1b1a01cc449191e 0x340a027c61b1a52 0x13c004809d0c36 0x2cd427187a51752) (w 0x19ec36e80390482 0x57c01181111252 0x20d430c8cd10be2 0x5c420883f0d2a)) (q (w 0xe03281a90006 0x12d425b847b0095 0x8e0a88002802f 0x1ca416980470ebd) (w 0x2b8c2a3874118f2 0x212439e88510aa6 0x11e29f86270c3a 0x1cf442481db10a1))))) (q (q (q (q (w 0x26fc39486270c3a 0x1f9c02380090086 0x12d41f083e70906 0x14fc5998017096e) (w 0x13ec00bc0391076 0x210430c80030222 0x34a2023c02300ca 0x13ac59a404b9752)) (q (w 0x10c40d2404f82a6 0x1f9c076803101f2 0x7745d4813d00d2 0x2144593804f0f4a) (w 0x189c30e82950016 0xe441a883b0352 0x7c096400b99a2 0x120c368813307d6))) (q (q (w 0x109c258840d08d6 0x10c22183e707ee 0x146428d86dd0926 0x329464b80210cf6) (w 0x129400b800b0012 0x210c001853f0352 0x210430c80390bfa 0x13ec023802300ca)) (q (w 0x75a001c003023a 0x408f400b869e 0xe001802f002f 0x365a00fc02511a9) (w 0xc24740238006 0xd1c64883be804b 0x1d7c1b788fb077a 0x13842c181d106c2)))) (q (q (q (w 0x7c12b800310a2 0x1a5441f88410012 0x8c15f884b004a 0x2fb2018c003007a) (w 0x12c23840398002 0xdbc1be8cc10f4a 0x2fb405a894111f6 0x53c42886950006)) (q (w 0x329c012883f0062 0x20fc018814f09c2 0x212c00f8851004a 0x1be41858e008087) (w 0x247c22b84550e96 0x4440d582410cee 0x214427085830086 0xc40a7801f0352))) (q (w 0x1a5441f884b1086 0x252442385ef004a 0x211c2f782bf0006 0xe4001803d0006) (w 0x318006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(1,127006546542623),(2,67707889543628758546907167),(3,554655172901898628062970642463),(4,1425454),(5,9187347835804953288758),(6,1008924524702572689),(7,123709689618546),(8,64986884085255722429980769),(9,9297947230505981272188),(10,98967590600843),(11,450593),(12,98967590600851),(13,58337312380964552228143243),(14,657604719695413264),(15,128657894416490),(16,13024369633941440946190),(17,106115355271199),(18,120409476775967),(19,67706930285875745467400223),(20,67706930285866399618564127),(21,136352328269855),(22,623997044324473762466791342195),(23,442401),(24,72544183262016678438330399),(25,16644841690),(27,1035924683063902376),(28,1884193),(29,1585335794821341216),(30,15436562487),(31,118210050777247),(32,15100780598),(34,41377110001501482094820368448185892896),(36,102815948431406),(38,68457675951880885720854169159995768864),(40,532377689667644334545563803662),(41,594281947880321413446109675552),(43,120410952581191),(44,16173719607),(45,14362820663),(46,1121528813870080169),(47,571966081251154743316013654075),(49,623996741465653851740063580192),(53,123708481487005),(55,76473745654668519332503606),(56,5111783787106088881920741554438176),(57,4612203982417817985053),(58,7121271961105389002902),(59,126458267345010),(63,123708078530705),(68,72544182955744959366873119),(70,29319808766378283138105373),(72,16643448862),(81,716152614832693302),(82,9335174032308114620610),(84,116561924391106),(85,66497856869814173953056908),(87,8322433078),(89,121510666362994),(92,1121528813870252205),(94,1085460979356147758),(95,41376947742229489285707224182543745056),(96,1085491219483205826),(99,15101255794),(106,37783101309038718284652591),(110,1121523863450353816),(111,9298127374490807648380),(114,52174511276858908223245567086349860904),(121,616566683415326501548720259187),(123,788217349924118560),(126,116010557792371),(128,41376907080838868479260401041527980064),(129,27808651527870649867649038),(131,623997044324487282064853688491),(142,1794162),(152,76171514199766513923891408),(154,8043645209524696244251),(156,1085463729074856075),(159,1013430876666085521),(165,98967590625448),(167,1053965471060451424),(168,1794103),(171,1139534413736288408),(175,14362820694),(178,106114750734351),(181,9187347830307395084318),(186,1013431426891710658),(187,707150362641645626),(188,131956160462929),(189,2072666),(192,16711688373),(203,1121498023584948377),(204,942113),(225,8265127751548444745824),(228,126458938450065),(230,8265109706363475468384),(236,139103322046658),(241,70730425426539085209919505),(243,1121528813869998255),(246,1859771),(248,873790146729820294),(249,873792345753075846),(257,873793445264703622),(258,873797843311214726),(261,1135012671697158205),(263,1020159315623764066093530308640),(265,58337533795945429102469178),(266,9187564043225575850098),(268,255045873156951779398740230154),(270,981886983817388059),(275,95668787273862),(278,9298244509314349064326),(280,9187347845152077373612),(282,9187564043223227007144),(284,87421510361134),(285,7158048349614041513999),(292,139103321997457),(294,72846267147485091525574770),(301,103915929821352),(317,58034269075629479643316253),(320,37783101309056862373797917),(327,3579082722149448949774),(328,5111783787106199810153540585193647),(330,15705333875),(333,34156102444244243623182365),(335,1035951623783448776),(343,623994626214408963447481245852),(351,2072690),(353,65892213201735360400810000),(360,41875550224953371713215537228148113440),(366,9187564032778806075537),(374,95664692748331),(379,1925234),(382,2072631),(383,72846267147483441855479922),(384,1925175),(385,15100428343),(388,132506252435650),(392,136904701190297),(396,309519165923789312967666040849),(408,123709756555409),(413,4612167953619255377949),(428,32342123342433154566053902),(449,132506252230813),(469,968361341596344374),(471,15436562490),(472,8486484175187554664563),(477,1121502422705283248),(483,309514329630138468605683499040),(487,15436800195),(489,126458267320529),(490,1139547611097522345),(491,134705409843314),(495,1135044009322422387),(497,1121528264047370354),(498,8633945523490546639020),(500,131956496031856),(505,117661167575174),(506,68006025366399825278615566),(513,1625854446699905096),(526,6774587281134452704862011895906374),(530,1843255),(559,4868357728522675976307766825582622),(566,14315123814493904920648),(568,79168461332495),(576,76468727536724444061106205),(580,5111761502068322764295470989099040),(582,136904768463029),(583,1884379),(584,623994323983066653080077697088),(598,130868618297737561342558240),(601,1657386792527601681),(610,1597495),(611,4888575735318684794046332956573725),(614,309519165923762277076183547933),(619,309514329630138465305336471566),(630,15771320374),(635,1753174),(637,14362820723),(644,940945658153299779342303985744),(646,70424098393610353373347857),(660,194621209362531),(665,106694824587215559564427344),(666,136904701403248),(672,132503030833198),(674,37783101309053012002709530),(690,579423646275020509530112311328),(693,1121530463741853896),(702,7651278902),(718,37783212016547850265255962),(721,11142342363015744405542),(735,4612203982417885093917),(737,940939013525403965817992208413),(740,136905641074802),(741,1135044010866016371),(742,981902930495455347),(743,1121528813870293106),(749,981902930294153331),(770,36574175444396339576037408),(775,1135044010866090099),(779,4169256927621567168529),(780,2031731),(784,1121528813870030962),(785,9298280541963484291187),(791,65891069336933316755275805),(798,139104932995265),(806,47152719132924157069017130),(811,3547451),(812,623992510225402346361575964719),(814,136905372786872),(818,309519165923766780675810918429),(825,3547421),(834,14462787848422581518390),(836,3187015),(839,37783101295545513736011808),(841,3383599),(842,981886976972283931),(843,3481903),(845,93469629595694),(848,3219811),(849,3579082722150455705617),(851,3383611),(854,1753203),(857,711649014735487006),(863,3547457),(865,9298167939323516395550),(881,1121520016502046865),(899,1053922586415644778),(905,118210788909194),(920,136905372475561),(921,12987070839973862924320),(923,69820078277728850502443068),(933,3416445),(1011,80273610948662),(1016,2730433392477196206094),(1039,1040455770481967273),(1043,842268247806033966),(1048,1532018),(1067,6862904954082770862138),(1093,16711688361),(1100,4612172457219889520669),(1108,1621353596187115559),(1111,6490925728341436600939762757861424),(1112,37782879758955350617096239),(1149,2031846),(1152,37783101309060161311834144),(1167,3383583),(1177,1121528813870096557),(1184,10551947470165694996494),(1187,2031830),(1209,3514721),(1217,1134987379708313724),(1218,3383643),(1221,3416379),(1224,12953493680),(1228,14362869824),(1233,139101174358189),(1244,15033172055),(1246,120410952949907),(1247,3383631),(1251,3416411),(1252,15436824666),(1259,132504104575133),(1270,3481969),(1274,118208171557017),(1285,11142315338119445266446),(1295,1360122824748253201),(1298,1080943079768596527),(1306,87421241925678),(1313,87421510361227),(1314,1843405),(1318,13577312604388260847663),(1322,18136064199188913963876366),(1324,127007620407462),(1330,1040455773166362759),(1336,7158178969948368552070),(1338,12765709902292852490266),(1341,1585329197751697440),(1349,9187564043226314358984),(1354,1562802403186180128),(1358,136905574195431),(1378,2951812335760220307473),(1381,1657386792259428400),(1393,1121524407836917814),(1394,96768432914478),(1396,856730678146176985348088758364),(1400,7158129430352400441490),(1403,136902151151773),(1412,34155991687204313848217632),(1416,100957333674372041076719688),(1417,118211594150041),(1427,1121523315976626377),(1432,127008761258150),(1433,127008022642823),(1443,1855584755664781344),(1444,127008022716551),(1446,96768164479022),(1447,716158662817660982),(1455,136904768495769),(1456,1121523866068074670),(1459,11806479192865622065184),(1464,10604142622),(1468,648596970684858415),(1469,5050916748228279694518374927654944),(1471,309514329630138468605683433504),(1474,1558304301117038618),(1479,98967590600758),(1482,623965304708415998803279527983),(1487,842260551895662646),(1496,14429708423),(1509,118210050646163),(1515,127008760782983),(1517,1121528813870399654),(1520,15436873824),(1525,1753191),(1526,1884374),(1530,864777994169081871),(1535,96217938993287),(1539,6936818043812565958802),(1544,9298244509318241452204),(1546,1040455773099180166),(1549,127008760971335),(1550,1135026963334570077),(1552,1585329197751664672),(1556,8486335536606225973407),(1558,118208171581587),(1562,968383331963191431),(1564,6936818043812565958807),(1577,139104932602037),(1586,9298140884736309698590),(1587,1121523315976298665),(1591,1080987620392738960),(1604,9298280541963685331113),(1607,131947905556534),(1618,86865042857999),(1619,37783101309056312685330464),(1639,86869069873182),(1640,136904701386921),(1645,15435980854),(1646,1080969470195408960),(1648,9187564043226314031272),(1650,80273610948723),(1651,98967590600819),(1655,1053944571010342955),(1667,225322920576877649162462814222),(1682,1080969473349263407),(1688,132506721984685),(1689,34156139337732941200875552),(1721,37782879876034095910985742),(1732,9298212975316300472413),(1739,1884275),(1741,10551803340134145040398),(1746,8855491099955487432747),(1762,139101174341777),(1772,9298212957725321977899),(1802,37783101309038718284464145),(1803,4612194984013112664081),(1812,76171514199766513923932334),(1824,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc4021c02305ed 0x11e001803c8063 0x2722025c11d0d29 0x11445628415023a) (w 0x8c023875f0096 0x8c2025c01f0006 0x18f403b829105ba 0x20ec16a88fb17da)) (q (w 0xc0258023008e 0x123c34a40238062 0x862025c0470006 0x29d450580e90832) (w 0x262c4e3869706ce 0x19dc33d827506f2 0x2504683810314aa 0x20fc42884e1194a))) (q (q (w 0x12c47d848f0c7a 0x95c02388471086 0x6a400f80230012 0x2f8402180310006) (w 0xc5f640238006 0xeba011c0230002 0x102011c0230006 0xc60018023007a)) (q (w 0xc01181c917d9 0x20fc23883f48097 0x87402580471092 0x10c01180250062) (w 0xc62001c0030072 0xae418c4023855a 0xd1c24683bc804b 0x1cc42ac8d31046a)))) (q (q (q (w 0xe63448b108063 0x10e16a8c290781 0x10c4c8825b077d 0xb541f2404385aa) (w 0x12e0018090808f 0xdbc3ac8023077d 0x117c3ef8ca702d6 0xc3ec87cf18ca)) (q (w 0x49403a4023803e 0x260a027c34f13ea 0x57c01e80df1666 0x943b040558bf2) (w 0x2d2400e402590b6 0x57c01e80251c2e 0x3dc109401d8bf2 0x6c02a801d0012))) (q (q (w 0x4457b803d19a2 0x762fc815f185a 0x105427086a30011 0x242c463877301ee) (w 0x44027801d10ce 0x2ba2008c5f902be 0x26144f6874b0a12 0x29ec37c86fd0df6)) (q (w 0xcea00ecc1d089e 0x231c3dc80f705da 0x4400e88671216 0x7c0a8804b0046) (w 0x16a008c2fd0602 0x7340af401d8386 0x1dac00e89b90cb2 0x53c46e800903c6))))) (q (q (q (q (w 0xc17e80110fa2 0xc401e40118602 0x1f9a008c0110096 0x2bdc0058c2d0036) (w 0x26143a585c30f4a 0x1be437d8bb10cae 0x29ec445815f0e06 0x20fc27085f10c32)) (q (w 0x20d430d88510c4e 0x210442580030f8a 0x186200ec2f70022 0xbdc011cd970062) (w 0xd640bd401d803a 0xefc00482b902ca 0x37141cc89a30ebe 0x18646298cd1171e))) (q (q (w 0x20d44258c8f1b2e 0x1862012c01f1082 0x4400e80250c7a 0x2c00d8202804b) (w 0x2bdc5a48c2d171e 0x17c430c815f19a2 0x1f1442080531b2e 0x94428801d0006)) (q (w 0x29ea005c0230022 0x47441f84e10a66 0x212c64782bf10a2 0x159200dc01f1082) (w 0x1f144eb83ab008e 0x151c38940238006 0x11c15181390b66 0x95c2c0800905aa)))) (q (q (q (w 0x1e9419d889904a6 0x20d447d89470046 0x7c20a80030f8a 0x8e420883f09c2) (w 0x159467783ab0c99 0xc40218bed0012 0x20fc27080230e62 0x6c15f8851023a)) (q (w 0x210400e801f0016 0xc00887c5106a 0xcec08e88c68007 0xb5415780368017) (w 0x6e12982570012 0x92428f80f3057d 0x89a00ec3cf0a46 0x994004401f8526))) (q (q (w 0x9611280088047 0x2201bc2630011 0xa4c1744043853a 0x12e1498b60808f) (w 0x22027cbff0011 0xa4c670405595e2 0x1861498e2880b7 0x22032cc670011)) (q (w 0xa4c116406794ca 0x1d640f800880d3 0x2203bc0f70011 0x79c004407994e2) (w 0x1f6083800880f7 0x2201fc03f0011 0x1bc00440138026 0x26038800880df)))))) (q (q (q (q (q (w 0x2d7c2af80a50c21 0x5c0084071869e 0x20654a8b848023 0x4441d802f0005) (w 0x4652280708007 0x2faa038c4250005 0x23ec4238003003a 0x1c466d401d80e2)) (q (w 0x189c0078bec810b 0x1512042c003010a 0x47441f808782b2 0x20d41be85ef011f) (w 0x7442880410f4a 0x211c04288491096 0x18ba00ec00300e2 0x18f418488510036))) (q (q (w 0x23ec0428849003a 0x1043d2883b106a 0x23a00dc00300e2 0x251a00ec85106fa) (w 0x213c2f3811d001e 0x1ca007c00300e2 0x20fc42880738b7e 0x189c17b80858c36)) (q (w 0x1c402087a5106a 0x55c5c7408f8006 0x334441d801118a6 0x24e039883e8023) (w 0x4442883df02ea 0x1e9441d851f0a46 0xafc00e40118082 0x212c04788490022)))) (q (q (q (w 0x1e9400d800f0062 0xc03888350082 0x1a9c35a820e8007 0x460068762801f) (w 0x6e4fa804f10ad 0x12d200ec4e116f5 0x2172018c1250c46 0x13e00188530052)) (q (w 0x1cdc038c11d10b5 0x1cd435f88ae811f 0x1e1416284b30672 0x82c006801b0ec2) (w 0x217402787c7011e 0x160c00188530be6 0x219443382fd10da 0xebc2fc84f70602))) (q (q (w 0x17cc2fc84f7018e 0x34cc27080708037 0x217417e886d0b06 0x214c18088650be6) (w 0xc0c00d88670006 0x24200dc0170be6 0xa2027c0030056 0x35446e40718006)) (q (w 0x4d42708080811f 0x1f2466e811d10e6 0x21ec00d85f300ee 0x21d417e88830602) (w 0x44cc40818006 0x20600180810003 0x2fd408e84d710e5 0x21d404081a919ba))))) (q (q (q (q (w 0x17cc00d82fd1106 0x4416840918006 0x2443e48cdd1c2e 0x21ec43e801b1332) (w 0x21d417e88830602 0xc00080810006 0xc01487de8003 0x20603880008023)) (q (w 0x333c653811d0d85 0x17cc00883770102 0x6c03b800105fa 0x4401487d88023) (w 0x400d800300ee 0x1dc01387d08023 0x6c2f980030022 0x100c45440118002))) (q (q (w 0x1a4c1ff84930b46 0x1346108a7b0b0a 0x1c0c39a8acb149a 0x20444788dd9095a) (w 0x17f417e801b120a 0xf429f8301009e 0x1de0088001056e 0x139c6c480570839)) (q (w 0x29ec01d8b7f07fe 0x25cc565844f1842 0x1af447189bf13da 0x2d9c45886b50d76) (w 0xadc2fc84f700ee 0x417e801b0be6 0x1ee201dc3010022 0x1c43ec800d0016)))) (q (q (q (w 0x22c451285f909ee 0xec48588ff1b4a 0x417e801b0be6 0x2352005c3010022) (w 0x4400588d7011e 0x417e801b0602 0x62f98303002e 0x214a005c3d500b5)) (q (w 0x46000800300b2 0x17e427b807b0429 0x17cc000804f007a 0xf5c58983528037) (w 0x197454e8621048a 0x217401487c7042a 0xc2fc805909ee 0x6c03082950022))) (q (q (w 0x13c01e82fd0002 0x1472008c0170602 0x17cc2e780c10262 0x169429a830105fa) (w 0x44000803d009e 0x4612980e48003 0xc3af84590911 0x210200bc0011096)) (q (w 0xc41b87c5000e 0x9c3e2401b8002 0x6c0008003106e 0x400188368037) (w 0x57c00687a4804f 0xb142f880730ebe 0x189c428883f16fe 0xa600088350c36))))))) (q (q (q (q (q (q (w 0x13423689bf0071 0x37416284c1017e 0x2d3c4fa875f0f06 0xa6c20a87a5001a) (w 0x1f9441a85fd0006 0x45a484a51086 0x5c00680528073 0x5e00d800110a2)) (q (w 0x1d7c06e82c50a19 0x1e940068b4f13ea 0x5c0bd829b0072 0x365c2f78b4900ca) (w 0xa5441a86190006 0x212c64780291092 0x13ec000801b004e 0xe600088408053))) (q (q (w 0x2dfc27640298052 0xadc41a861b10a2 0xc41b884b191e 0x1e9201dc0010052) (w 0x287c3af800d0902 0xec6778849002e 0x20d42f7804d0d26 0x181415b801b0fca)) (q (w 0xc41b8029191e 0xe427d80011096 0xc15f80628037 0xa608e883f106a) (w 0x6c17b82bf002d 0x20fc02f8850802f 0x21245f6811d057e 0x6c000883505ee)))) (q (q (q (w 0x44258017004e 0x4fa00bc0011082 0xb0a00dc3e30166 0x5e424440399c2a) (w 0x2cc15f801b0077 0xc41d82f717da 0x123c6cb80170002 0x43e2401b91f6)) (q (w 0x2142015c0030056 0xdd4424883f010e 0x1e9417b811d057e 0x20dc41a80410c32) (w 0x212c00b80010006 0x189c042403d8002 0x402087a5106a 0x1cc0ec8850809b))) (q (q (w 0xa545938331107e 0xf42f8815f009a 0x1043d288350036 0xa02026c001002e) (w 0xafc35088510a52 0x17f429f84a50d0a 0x2ba027c0410f4a 0x20fc027815f04f6)) (q (w 0x13417b8849023a 0xdd40a986170ebe 0x20d402087c50f4a 0xf40008003106e) (w 0x147a026c01b002e 0x212a027c52301e6 0xea026c04d0002 0x2c9c0bf81750472))))) (q (q (q (q (w 0x26f430e82950fce 0x2d2400080030c4e 0x17c40af8017007a 0x20d200dc04d0036) (w 0x61c00987a50126 0x8e403f82490252 0x17c40af8001146a 0x57c026801b009e)) (q (w 0x6e00b803d0be2 0x154c41b82b71c81 0x148c28f84490c1e 0xf400080030492) (w 0x57c027801b002e 0x6e00b803d0be2 0x20fc2be85450f49 0x3d40c380130416))) (q (q (w 0x8e408e82bf029a 0x4e0008003146a 0x183419985531611 0x172422482b70c22) (w 0xafc37185230922 0xbdc03f80130006 0x6c01e804d0662 0x6c08e4013802e)) (q (w 0x15f401c88508077 0xc41b88350082 0x4c01d82bf0002 0x442580170036) (w 0xba009c0011076 0xbc00940178002 0x1c08e40138002 0x400180051082)))) (q (q (q (w 0x4741264005804e 0x442385ef17da 0x43e280050026 0x4001806e800f) (w 0x2441a401b8026 0x6c01380130002 0x197448f8b468013 0x32943d283751b36)) (q (w 0xc41b88350082 0x1400480130002 0x43e2802b000e 0x365a002c001005e) (w 0x1e30c80170012 0x296430d803107e5 0x7c14a80b90a9e 0x1564188804b046a))) (q (q (w 0x4c32e8a9d0636 0x9143138c888013 0x40406e883f07aa 0x14fc2ac865d0012) (w 0x5c2d280031b2e 0x141c18841000e 0x5e00080130c32 0x57c00dcb491b2d)) (q (w 0x5e00b80050be2 0xf54122804510a1 0x57c5a4800901ba 0x2a7419985d10be2) (w 0x20d43d283750cba 0x15640008003106e 0x5c30c80050026 0x40178d97000e)))))) (q (q (q (q (q (w 0xa2004c11d000f 0xbda00bc0070002 0x24019401f800e 0x5e000802f002e) (w 0x8dc15d801115c9 0xf1c5bf808b055a 0x343af8451051e 0x13841bb8bed001e)) (q (w 0xafc20a8851003a 0x4c00282f71092 0xc41b8007002e 0x21040178843106a) (w 0x3e0008009107e 0x1415f800d1729 0x20d40018837000e 0x4004883f1082))) (q (q (w 0x74057400f801e 0x2441f800f17da 0x20dc00b80070026 0x210401788350006) (w 0x2dc3af400f8002 0x2f41da818d0a32 0x33bc35f86730df2 0x23437a898504a6)) (q (w 0x7c4248415170a 0x2441f84e302b2 0x210400787a506ea 0xc41b80050026) (w 0x16000802f106a 0x3042e782ff17d9 0xafc2638850801f 0xbc41a8003106e)))) (q (q (q (w 0x212420a83830f4a 0x4004883f003e 0x1c00b8005001e 0x6000883b0026) (w 0x187c000400386ba 0x1e17c8000800b 0x2004c3870001 0x18a4000400f871e)) (q (w 0x4e01180008023 0x200bc1730001 0x5bc000401d86d6 0x8e1b68000803f) (w 0x2013c62b0001 0xda400040299062 0xbe02480008057 0x2018c0370001))) (q (q (w 0x98400040338712 0xe61c88000806f 0x2001c00302ed 0x30e4000403b973e) (w 0x1166038000807b 0x2024cbcb0001 0x174000404b904e 0x13e03c8000809b)) (q (w 0x201fc03f0001 0x365c014400183da 0x5c00f820480a7 0x166019804480af) (w 0x16e2ed83b107a5 0xf4c02d849b0ad5 0x10142e6405b8bb6 0xa7c28e83dd0c1e))))) (q (q (q (q (w 0x1864014405b80b6 0x17e03386ac80bb 0x1852031c4b70d59 0x17403180678a8e) (w 0x1734356406380a6 0x1940a585e1004e 0xbc0298013052a 0x3b4191806700ba)) (q (w 0x52c015800700c6 0xbc029829500ca 0x372003c01300ba 0x17c427b87130a8e) (w 0xeec0188007032e 0xa54032814b0056 0x17401780530026 0x21444808840800f))) (q (q (w 0x136c2f9884b1092 0x1403f80830156 0x4c14a80650296 0xbe017805300ba) (w 0x214441f8d730f49 0x4c2f98b711092 0x212c028884080c7 0x2a42f98b7108fe)) (q (w 0x2b4031807f005e 0x30542a983e70116 0x15345988551169a 0xc4013802b000e) (w 0x4c14a804f000a 0x1a3c420400780a6 0x17cc4258851107e 0x16f42ce402b855a)))) (q (q (q (w 0xa042728155005f 0x2124428883f0f4a 0x1ac2f98b710063 0x154c013802b07d2) (w 0x1c021854d1662 0x4c14a804f000a 0x17c029400780a6 0x1a009c013052a)) (q (w 0x1ab2003c0130332 0x740034013896a 0x11401c8ce6800f 0xf407e8012803b) (w 0x7400c80390046 0x14c008829500ea 0x22c0254013800e 0x20fc3d280891ae6))) (q (q (w 0x2dc4673884910a2 0xa5403a80198be6 0x14c00280130022 0x1842009c027000e) (w 0x3c0118315061e 0x3e003801300ba 0x17cc5b880311095 0x140138011001e)) (q (w 0x105460d87f0801f 0x7c435987070476 0x14c00f80170006 0xa5403a8019029a) (w 0x9c02980050022 0xa02001c007001e 0x20fc3d284e5005e 0x2dc4425884910a2)))))))) (q (q (q (q (q (w 0xc02b80110be6 0x14007814d004e 0x1a6c0008bd68007 0x6640014001804a) (w 0xa402980070002 0xf407a80548003 0x15041ef8a8b005a 0x13411a80b91266)) (q (w 0x14014829500fa 0x3042001c0530022 0x44001820d00f6 0x17400280010ab2) (w 0xfc356400180a6 0xeea000c0290002 0x8439940038012 0x1e940208841191e))) (q (q (w 0x20fc2f88d7309ee 0x2124428884b004e 0x18430c40078022 0x32940088295000e) (w 0x17cc3e28d970002 0xea003c199000a 0x3e5a480098be6 0x212c42484eb0cc9)) (q (w 0x210441b87a510a2 0x13dc00680110be6 0x17c400280070002 0x4e0948ce4801b) (w 0x1c0008b79037e 0x212418c883e802f 0x2104428884b0ebe 0x349400280270be6)))) (q (q (q (w 0x36008800d0002 0x17c427b800f1b2d 0x360cc800c801f 0x2e000800b00c1) (w 0x3400882951b2e 0x30d425b400d8c32 0x2c30c40198256 0x11c001814a8017)) (q (w 0x17cc051401d99a2 0xdc00e401f8376 0xf40198014803b 0x162010c1b90302) (w 0xc00a4023841a 0x334400e8023008e 0x400f80170c32 0xa54005800d000e))) (q (q (w 0x222c01040038022 0x365a005c1bb00da 0x1ab400380490006 0x3600c80068007) (w 0x1c00486ad0006 0xc00d80068007 0xea401e40038d5a 0x6e410181f3040a)) (q (w 0x172a004c0071486 0x2b8a00ac60f18de 0x20fc4248851099a 0x542f988370f4a) (w 0x4013805b0a7e 0x2f6c6cb40158006 0x4414a801500d2 0x186400280090002))))) (q (q (w 0x142f98040800b 0x1ab2001c6ad0006 0x3400380030092 0x4c35640038d5a) (w 0x6e40dd80351486 0x2c30c4005800e 0x6ec0dc803516f2 0x600280070002)) (q (w 0x3c00081990005 0x1314000c029000e 0x11076 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h39 h59 h80 h91 h95 h108 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574720 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4005,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),(R u34 Z1814 34),(R u59 Z3075 59)⟩,⟨⟨Z287,Z4077,Z287,Z287⟩,(R u82 Z1108 82),Z2102,Z3488⟩,⟨⟨Z462,Z4159,Z462,Z462⟩,(R u18 Z1290 18),Z2370,Z3763⟩,⟨Z660,Z1515,Z2753,Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,(R Z1901 u103 103),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z329,Z4098,Z329,Z329⟩,(R Z1176 u95 95),(R u98 Z2161 98),Z3568⟩,⟨Z542,(R u82 Z1334 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3809⟩,⟨(R Z720 u80 80),Z1548,Z2804,Z3942⟩⟩,⟨⟨⟨Z139,(R Z4041 u91 91),Z139,Z139⟩,(R u82 Z999 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3229 u128 128)⟩,⟨⟨Z385,Z4126,Z385,Z385⟩,Z1200,Z2241,Z3620⟩,⟨Z605,Z1413,(R u59 Z2602 59),Z3857⟩,⟨Z778,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u59 Z2916 59),Z3962⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4058,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,Z2054,Z3380⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,Z2332,Z3688⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),Z2682,Z3902⟩,⟨Z794,(R u98 Z1739 98),Z3007,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z3085⟩,⟨⟨(R Z298 u66 66),Z4083,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2112,Z3495⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R u18 Z1305 18),Z2376,Z3771⟩,⟨Z670,Z1528,Z2767,Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z965 u91 91),(R u34 Z1911 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z340,Z4114,Z340,Z340⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2180 59),Z3591⟩,⟨Z551,(R u59 Z1351 59),Z2512,Z3826⟩,⟨Z724,Z1552,(R (R Z2881 u55 55) u64 64),Z3946⟩⟩,⟨⟨⟨Z175,(R Z4045 u91 91),Z175,Z175⟩,(R u82 Z1009 82),Z2011,Z3321⟩,⟨⟨Z392,Z4130,Z392,Z392⟩,Z1211,Z2283,Z3637⟩,⟨(R (R Z616 u80 80) u108 108),Z1436,Z2636,Z3873⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R u125 Z2944 125),Z3966⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,(R Z2058 u103 103),Z3434⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,Z2343,Z3706⟩,⟨Z646,(R u125 Z1482 125),Z2693,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1763 39),(R u63 (R u59 Z3023 59) 63),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z914 82),Z1852,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z308,Z4090,Z308,Z308⟩,Z1126,(R u34 Z2125 34),Z3521⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R u82 Z1319 82),Z2435,Z3794⟩,⟨Z703,Z1534,Z2783,Z3933⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z350 u103 103),Z4118,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1187,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3604⟩,⟨(R Z564 u91 91),(R Z1362 u31 31),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨Z187,(R Z4049 u91 91),Z187,Z187⟩,Z1021,(R u39 Z2020 39),Z3328⟩,⟨⟨(R Z401 u80 80),Z4134,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1215,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z620,Z1440,(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨Z786,(R u98 (R u65 Z1695 65) 98),Z2965,Z3972⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4068,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R Z2062 u103 103),Z3456⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2358,Z3738⟩,⟨Z651,Z1501,Z2710,Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,(R u63 (R u59 Z3030 59) 63),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1872,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u39 Z318 39),Z4094,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3542⟩,⟨Z524,(R u82 Z1328 82),(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨Z715,Z1541,Z2799,Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),(R u98 Z1948 98),(R u125 Z3208 125)⟩,⟨⟨Z377,Z4122,Z377,Z377⟩,Z1192,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z588,Z1400,(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1653 u80 80) u95 95),(R Z2911 u128 128),Z3957⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,Z2031,Z3341⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1222,(R Z2324 u111 111),Z3680⟩,⟨Z628,(R Z1444 u91 91),Z2678,Z3897⟩,⟨Z790,(R u98 Z1731 98),Z2995,Z3977⟩⟩,⟨⟨⟨Z275,Z4073,Z275,Z275⟩,(R u18 Z1094 18),Z2088,Z3463⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2365,Z3758⟩,⟨Z656,Z1507,(R u125 Z2731 125),Z3917⟩,⟨(R u18 Z886 18),(R u34 Z1802 34),(R u63 (R u59 Z3037 59) 63),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),(R u98 Z1826 98),(R u59 Z3079 59)⟩,⟨⟨Z288,Z4078,Z288,Z288⟩,(R u82 Z1109 82),Z2103,Z3489⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,(R u18 Z1293 18),Z2371,Z3764⟩,⟨Z667,Z1516,Z2755,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,(R Z1904 u103 103),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),(R Z2166 u108 108),Z3572⟩,⟨Z543,Z1337,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3813⟩,⟨(R Z721 u80 80),Z1549,Z2805,Z3943⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4042 u91 91),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3317⟩,⟨⟨Z386,Z4127,Z386,Z386⟩,Z1201,Z2242,Z3632⟩,⟨(R Z612 u80 80),Z1418,(R u59 Z2603 59),Z3861⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2922,Z3963⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4059,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1063,Z2055,Z3395⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2333,Z3697⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2683,Z3903⟩,⟨Z795,(R u98 Z1742 98),Z3016,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),(R u98 Z1838 98),Z3091⟩,⟨⟨Z300,Z4084,Z300,Z300⟩,(R u82 Z1119 82),Z2115,Z3496⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,(R u18 Z1306 18),Z2378,Z3773⟩,⟨Z694,Z1529,Z2768,Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z967 u91 91),(R u34 Z1918 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z343,Z4115,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2184 59),Z3594⟩,⟨Z556,(R u59 Z1356 59),Z2525,Z3827⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R (R Z2883 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨Z176,(R Z4046 u91 91),Z176,Z176⟩,(R u82 Z1010 82),(R u39 Z2013 39),Z3323⟩,⟨⟨Z395,Z4131,Z395,Z395⟩,Z1212,Z2285,Z3639⟩,⟨(R (R Z617 u80 80) u108 108),Z1437,(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨Z783,(R u98 (R u65 Z1689 65) 98),Z2946,Z3968⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4063,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,(R Z2059 u103 103),Z3439⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,Z1234,Z2345,Z3726⟩,⟨Z647,(R u125 Z1493 125),Z2696,Z3909⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,(R u63 (R u59 Z3024 59) 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1854 39),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u39 Z309 39),Z4091,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1129,(R u34 Z2128 34),Z3536⟩,⟨Z513,(R u82 Z1322 82),Z2453,Z3797⟩,⟨Z704,Z1538,Z2793,Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4119,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1189,(R (R Z2218 u108 108) u111 111),Z3613⟩,⟨Z565,Z1394,(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z761,(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R u39 Z2021 39),Z3335⟩,⟨⟨(R Z403 u80 80),Z4135,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1216,(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨Z621,(R Z1441 u91 91),Z2647,Z3881⟩,⟨Z787,(R u34 Z1720 34),Z2989,Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4069,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2064,Z3458⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2359,Z3739⟩,⟨Z652,Z1502,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u103 103),(R u63 (R u59 Z3031 59) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,Z1877,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u39 Z319 39),Z4095,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3543⟩,⟨Z529,(R u82 Z1329 82),(R (R Z2460 u47 47) u64 64),Z3803⟩,⟨Z716,Z1542,Z2800,Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4037 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R u98 Z1949 98),(R u125 Z3209 125)⟩,⟨⟨Z378,Z4123,Z378,Z378⟩,Z1196,Z2235,Z3617⟩,⟨Z593,Z1401,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2912,Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4055,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1046,Z2051,Z3343⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2329,Z3682⟩,⟨Z630,(R Z1445 u91 91),Z2679,Z3899⟩,⟨Z791,(R u98 Z1735 98),Z2998,Z3978⟩⟩,⟨⟨⟨Z276,Z4074,Z276,Z276⟩,(R u18 Z1095 18),Z2091,Z3464⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u91 91),Z2367,Z3759⟩,⟨Z657,Z1509,Z2733,Z3918⟩,⟨(R u18 Z887 18),(R u34 Z1810 34),(R u59 Z3042 59),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z903 82),(R u98 Z1828 98),(R u59 Z3080 59)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,(R u82 Z1113 82),Z2106,Z3491⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R u18 Z1299 18),Z2374,Z3765⟩,⟨Z668,Z1525,Z2756,Z3924⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,Z1905,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,(R Z1178 u119 119),Z2170,Z3582⟩,⟨Z545,(R u59 Z1345 59),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3816⟩,⟨Z722,Z1550,Z2859,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4043 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3318⟩,⟨⟨Z389,Z4128,Z389,Z389⟩,Z1202,Z2247,Z3633⟩,⟨(R (R Z613 u80 80) u108 108),Z1432,Z2623,Z3866⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R u59 Z2928 59),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1064,Z2056,Z3405⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,Z2339,Z3703⟩,⟨Z639,(R (R Z1471 u31 31) u61 61),Z2690,Z3905⟩,⟨Z796,(R u98 (R Z1745 u66 66) 98),Z3017,(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R u98 Z1841 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z305,Z4085,Z305,Z305⟩,(R u82 Z1120 82),Z2117,Z3498⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1311,Z2379,Z3774⟩,⟨Z695,Z1530,Z2778,Z3930⟩⟩,⟨⟨⟨Z113,Z4030,Z113,Z113⟩,(R Z969 u91 91),(R u34 Z1922 34),(R u125 Z3175 125)⟩,⟨⟨(R Z348 u103 103),Z4116,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1182,(R u59 Z2186 59),Z3595⟩,⟨(R Z559 u91 91),(R u59 Z1357 59),Z2539,Z3828⟩,⟨(R (R Z748 u31 31) u47 47),Z1620,(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z184,(R Z4047 u91 91),Z184,Z184⟩,(R u82 Z1011 82),(R u39 Z2016 39),Z3325⟩,⟨⟨Z398,Z4132,Z398,Z398⟩,Z1213,Z2294,Z3641⟩,⟨Z618,Z1438,(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨Z784,(R u98 (R u65 Z1692 65) 98),(R u125 Z2955 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4064,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,(R Z2060 u103 103),Z3445⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2356,Z3733⟩,⟨Z648,(R Z1494 u95 95),Z2700,Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u63 (R u59 Z3025 59) 63),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4017 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u39 Z1866 39),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4092,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3538⟩,⟨Z517,(R u82 Z1323 82),(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z707,Z1539,Z2794,Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4034 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,Z1190,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3614⟩,⟨Z575,Z1395,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1630 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,Z2025,Z3337⟩,⟨⟨(R Z404 u80 80),Z4136,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1217,(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z622,(R Z1442 u91 91),Z2652,Z3895⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2992,Z3975⟩⟩,⟨⟨⟨Z244,Z4070,Z244,Z244⟩,(R u18 Z1087 18),Z2070,Z3460⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1254,Z2362,Z3741⟩,⟨Z653,Z1503,(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u103 103),(R u63 (R u59 Z3035 59) 63),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z935,Z1887,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u39 Z320 39),Z4096,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1156,(R u98 Z2152 98),Z3553⟩,⟨Z536,(R u82 Z1331 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3806⟩,⟨(R Z718 u80 80),Z1545,Z2801,Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4039 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z1955,(R u125 Z3210 125)⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,Z1197,Z2236,Z3618⟩,⟨Z594,Z1406,(R u98 (R u82 Z2587 82) 98),Z3852⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u59 Z2914 59),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4056,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1051,Z2052,Z3352⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,Z2330,Z3684⟩,⟨Z631,Z1447,Z2680,Z3900⟩,⟨Z792,(R u98 Z1736 98),Z3003,Z3979⟩⟩,⟨⟨⟨Z281,Z4075,Z281,Z281⟩,(R u82 Z1103 82),Z2093,Z3465⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1285 u91 91),Z2368,Z3761⟩,⟨Z658,Z1510,(R u125 Z2735 125),Z3919⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z3071,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z906 82),(R u98 Z1829 98),(R u59 Z3081 59)⟩,⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2111,Z3493⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,(R u18 Z1303 18),Z2375,Z3767⟩,⟨Z669,Z1527,Z2761,Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u91 91),(R u34 Z1910 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2173 59),Z3589⟩,⟨Z547,(R u59 Z1350 59),Z2488,Z3823⟩,⟨(R Z723 u80 80),Z1551,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z172,(R Z4044 u91 91),Z172,Z172⟩,(R u82 Z1008 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3319⟩,⟨⟨Z391,Z4129,Z391,Z391⟩,Z1210,Z2276,Z3635⟩,⟨(R (R Z614 u80 80) u108 108),Z1433,Z2630,Z3868⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R u125 Z2943 125),Z3965⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4061,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,Z2057,Z3424⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,Z2341,Z3704⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),Z2691,Z3907⟩,⟨Z797,Z1746,(R u63 (R u59 Z3019 59) 63),(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),(R Z1850 u108 108),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 Z307 39),Z4086,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3500⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),Z2380,Z3793⟩,⟨Z702,Z1532,Z2781,Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u98 Z1932 98),Z3177⟩,⟨⟨(R Z349 u103 103),Z4117,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1186,Z2211,Z3596⟩,⟨(R Z562 u91 91),(R u59 Z1361 59),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1627 u31 31),Z2898,Z3951⟩⟩,⟨⟨⟨Z185,(R Z4048 u91 91),Z185,Z185⟩,(R u82 Z1012 82),(R u39 Z2019 39),Z3327⟩,⟨⟨(R Z400 u80 80),Z4133,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1214,(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨Z619,Z1439,(R (R Z2645 u119 119) u123 123),Z3877⟩,⟨Z785,(R u98 (R u65 Z1694 65) 98),(R Z2962 u123 123),Z3971⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,(R Z2061 u103 103),Z3451⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2357,Z3735⟩,⟨Z650,Z1500,Z2707,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R u63 (R u59 Z3029 59) 63),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4018,(R u65 Z30 65),(R u65 Z30 65)⟩,Z922,(R u39 Z1867 39),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u39 Z315 39),Z4093,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3540⟩,⟨Z518,(R u82 Z1325 82),(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨Z714,Z1540,Z2795,Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4035 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z369,Z4121,Z369,Z369⟩,Z1191,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3615⟩,⟨Z586,Z1399,(R u98 (R u82 Z2577 82) 98),Z3842⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,Z1038,Z2028,Z3339⟩,⟨⟨(R Z405 u80 80),Z4137,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1218,Z2309,Z3665⟩,⟨Z625,(R Z1443 u91 91),Z2671,Z3896⟩,⟨Z789,(R u98 Z1730 98),Z2994,Z3976⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4072,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),Z2083,Z3462⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,Z2364,Z3756⟩,⟨Z654,Z1504,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R u63 (R u59 Z3036 59) 63),Z3997⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z936,Z1888,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z328,Z4097,Z328,Z328⟩,Z1161,(R u98 Z2160 98),Z3560⟩,⟨Z539,(R u82 Z1332 82),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3808⟩,⟨(R Z719 u80 80),Z1546,Z2802,Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),(R u39 Z1962 39),Z3222⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,Z1199,Z2240,Z3619⟩,⟨Z599,Z1411,Z2594,Z3854⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u59 Z2915 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1052,Z2053,Z3359⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2331,Z3686⟩,⟨Z632,Z1453,Z2681,(R Z3901 u91 91)⟩,⟨Z793,(R u98 Z1737 98),Z3004,Z3980⟩⟩,⟨⟨⟨Z282,Z4076,Z282,Z282⟩,(R u82 Z1107 82),Z2094,Z3467⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,Z1288,Z2369,Z3762⟩,⟨Z659,Z1513,(R Z2749 u119 119),Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R u59 Z3074 59),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
