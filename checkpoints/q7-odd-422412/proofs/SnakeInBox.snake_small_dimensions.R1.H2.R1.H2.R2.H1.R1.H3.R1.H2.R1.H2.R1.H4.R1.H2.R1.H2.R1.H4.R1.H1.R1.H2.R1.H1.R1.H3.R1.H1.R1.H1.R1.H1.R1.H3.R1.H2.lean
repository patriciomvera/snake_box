import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2559922 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 16443482325) (lf 3260709)) (node (lf 3154239495) (lf 16443220149) (lf 999919527894007962) (lf 3490139)) (node (lf 1261056275853262868) (lf 139100906021037) (lf 1071986469458690218) (lf 102265050841116)) (node (lf 1417385) (lf 5436448843) (lf 8255332459) (lf 1417385))) (node (node (lf 9597689991) (lf 1071952929991475342) (lf 119311441748119) (lf 3277107)) (node (lf 7674638247921714299016) (lf 1581239) (lf 121510733455517) (lf 3457387)) (node (lf 6107127819) (lf 175930450911292) (lf 7449960495) (lf 138550679928886)) (node (lf 819750800968704134) (lf 7449747527) (lf 139104060407996) (lf 819750800968704134))) (node (node (lf 1138699) (lf 1466419) (lf 5973286937) (lf 3350935)) (node (lf 12013756563) (lf 11585104750433446215706) (lf 1859683) (lf 3375485)) (node (lf 51131384569877) (lf 13490512007) (lf 134706483716307) (lf 1785946)) (node (lf 58827831894059) (lf 14027423888) (lf 3227907) (lf 58827831894059))) (node (node (lf 9887797121271134789642) (lf 837769598330101906) (lf 12765696388745191374874) (lf 3359055)) (node (lf 5838659603) (lf 68723570860061) (lf 130857051930790) (lf 105562780467216)) (node (lf 8117414157133615890572) (lf 6107537483) (lf 139104664576181) (lf 8117414157133615890572)) (node (lf 4094009387) (lf 133605092909203) (lf 3424537) (lf 4094009387)))) (node (node (node (lf 1204359) (lf 26941189316623) (lf 1761367) (lf 3211559)) (node (lf 96216999387271) (lf 65424633159703) (lf 8389369947) (lf 3375457)) (node (lf 10268893321) (lf 106115557073053) (lf 1941613) (lf 1277980)) (node (lf 1368103) (lf 6241755149) (lf 8255266875) (lf 1368103))) (node (node (lf 11208351879) (lf 35737416622097) (lf 118211661586583) (lf 3359031)) (node (lf 1204243) (lf 1581237) (lf 139103053717661) (lf 3309933)) (node (lf 120407060603027) (lf 106115489988768) (lf 1958063) (lf 1523770)) (node (lf 11879653543) (lf 7449698319) (lf 1007735) (lf 11879653543))) (node (node (lf 2885902347) (lf 63225610002451) (lf 14564384969) (lf 3522881)) (node (lf 29139004497941) (lf 103916399583387) (lf 16242262243) (lf 3539325)) (node (lf 86322065875085) (lf 5436416071) (lf 134156727894226) (lf 1982578)) (node (lf 102816082665643) (lf 63228026216531) (lf 3350935) (lf 102816082665643))) (node (node (lf 112711552868493) (lf 1482805) (lf 122610379350219) (lf 3162451)) (node (lf 84023517546404981246148614) (lf 68723839311901) (lf 109412288176133265261609034) (lf 133050571571216)) (node (lf 19193315342) (lf 7181262859) (lf 7986896983) (lf 19193315342)) (node (lf 7315365933) (lf 1089990970819895442) (lf 3293467) (lf 7315365933)))) (node (node (node (lf 1006706695) (lf 11142328842871013425166) (lf 48934106488855) (lf 3359023)) (node (lf 95667109314694) (lf 1396180759362191382) (lf 68725718605853) (lf 3490145)) (node (lf 1269787) (lf 139100905906333) (lf 139104127639725) (lf 1425454)) (node (lf 96218610196615) (lf 13758980237) (lf 114852675792889672658419804) (lf 96218610196615))) (node (node (lf 13356032135) (lf 11215908654132547092496) (lf 972895731106496662) (lf 3522871)) (node (lf 3422740499) (lf 1384601) (lf 1135028616763703452) (lf 3424627)) (node (lf 120409073868947) (lf 1745101) (lf 67627817787475) (lf 128655746220096)) (node (lf 1450153) (lf 1504262754050555918) (lf 1958111) (lf 1450153))) (node (node (lf 13624254603) (lf 133602945179827) (lf 14564270233) (lf 3227973)) (node (lf 954862087519248530) (lf 103366643761306) (lf 16040878279) (lf 3441023)) (node (lf 121508719763613) (lf 14564270279) (lf 2007157) (lf 121508719763613)) (node (lf 129205167038635) (lf 12470512451469814947858) (lf 3547567) (lf 129205167038635))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 122610245066955) (lf 3490135)) (node (lf 118207768879239) (lf 95509714830349899516968988) (lf 131407546245323) (lf 102264782405656)) (node (lf 106113677893777) (lf 120410282221707) (lf 2007273) (lf 106113677893777)) (node (lf 15906218155) (lf 6241853525) (lf 3408159) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 12618104419557713788950) (lf 3522863)) (node (lf 10035389090457605750792) (lf 12282290327) (lf 6241755165) (lf 3309923)) (node (lf 6107144219) (lf 9298023808194401632412) (lf 130307833036972) (lf 119858981978166)) (node (lf 100617059360903) (lf 15906480269) (lf 139104127525053) (lf 100617059360903))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 5973401685) (lf 3522875)) (node (lf 14161191059) (lf 67624059232299) (lf 6241853521) (lf 3252619)) (node (lf 981886983818403986) (lf 5839052807) (lf 111830139851395719213367378) (lf 128657222615126)) (node (lf 1908905) (lf 663625) (lf 1056833) (lf 1908905))) (node (node (lf 11476885643) (lf 102816619585683) (lf 51133398212635) (lf 3162439)) (node (lf 3691192343) (lf 35738222026805) (lf 130857454813382) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 16980549875) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 133605361361107) (lf 3457297) (lf 129205167022219))) (node (node (lf 139279) (lf 12148170901) (lf 8191345281055680184474) (lf 3277145)) (node (lf 963853893275631750) (lf 139101174472891) (lf 131407411962027) (lf 128653061865496)) (node (lf 105563922071696) (lf 119860459298954) (lf 8389615731) (lf 105563922071696)) (node (lf 12684992653) (lf 14832804051) (lf 3522847) (lf 12684992653))))) (node (node (node (node (lf 155655) (lf 26941189349415) (lf 14832803989) (lf 3309861)) (node (lf 122887) (lf 1499191) (lf 1810525) (lf 3539291)) (node (lf 1261056275853262856) (lf 139100906021021) (lf 1071986469458493610) (lf 105563585773596)) (node (lf 1482921) (lf 6241755211) (lf 8255332443) (lf 1482921))) (node (node (lf 11208302727) (lf 1450033) (lf 122610110881991) (lf 3309875)) (node (lf 7674638256168252850316) (lf 12282306713) (lf 139103053766861) (lf 3506539)) (node (lf 6107389979) (lf 1441222253865304112) (lf 909359) (lf 105565599039546)) (node (lf 1384489) (lf 5436399631) (lf 1056891) (lf 1384489))) (node (node (lf 1006739467) (lf 32439284441139) (lf 12691760790363645214744) (lf 3375425)) (node (lf 14161240211) (lf 11585104749883086422042) (lf 23757406307) (lf 3391869)) (node (lf 10478164998020038606868) (lf 14430036103) (lf 134706483716275) (lf 138553095848026)) (node (lf 58827831861259) (lf 14027391120) (lf 3285391) (lf 58827831861259))) (node (node (lf 95117487743115) (lf 1089973376620331187) (lf 12765696388745191309338) (lf 3457359)) (node (lf 3691175943) (lf 35738221977629) (lf 1908937) (lf 119856431841296)) (node (lf 1812127759) (lf 7181279307) (lf 16980549845) (lf 1812127759)) (node (lf 7315234859) (lf 133605361344659) (lf 3490073) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 61026184060943) (lf 65426915254355) (lf 3162411)) (node (lf 79174434898054) (lf 1396146124410372118) (lf 6241869853) (lf 3408225)) (node (lf 10805780629) (lf 139101174472877) (lf 68726792478797) (lf 133051376877596)) (node (lf 30239724216359) (lf 14027432139) (lf 8255135803) (lf 30239724216359))) (node (node (lf 13355835527) (lf 35737416605713) (lf 122609976533143) (lf 3408183)) (node (lf 1543675923) (lf 1482905) (lf 139103053652125) (lf 3285391)) (node (lf 102814874558603) (lf 178126521466952) (lf 1990771) (lf 138550948364346)) (node (lf 1384615) (lf 7449665551) (lf 1007727) (lf 1384615))) (node (node (lf 5033385995) (lf 11289920813158069854226) (lf 119311441666201) (lf 3547567)) (node (lf 10182981059645553156114) (lf 846779546229620890) (lf 16040927459) (lf 3359103)) (node (lf 103914386186389) (lf 5973286983) (lf 134156727894194) (lf 2064508)) (node (lf 96218878664843) (lf 50033618214931) (lf 3449251) (lf 96218878664843))) (node (node (lf 112711552966797) (lf 4094074931) (lf 122610379350171) (lf 3342675)) (node (lf 100615582834835) (lf 68723570810909) (lf 109412288176133265261609002) (lf 138548129792016)) (node (lf 157231907782670) (lf 58829979607051) (lf 7986896951) (lf 157231907782670)) (node (lf 11879686315) (lf 5973385299) (lf 3391773) (lf 11879686315)))) (node (node (node (lf 2617319431) (lf 11142328842320922066958) (lf 65426915254295) (lf 3408175)) (node (lf 1187857) (lf 11437512780695877238806) (lf 8389369941) (lf 3514795)) (node (lf 1946378259) (lf 7084401006900703232156) (lf 130307900154029) (lf 102266795671606)) (node (lf 11745435815) (lf 14832771277) (lf 114852675792889672658288700) (lf 11745435815))) (node (node (lf 13745036271623) (lf 106114751783085) (lf 999917878962077846) (lf 3359035)) (node (lf 3422773267) (lf 864791196094234776) (lf 1135028616763637916) (lf 3506547)) (node (lf 120409073868939) (lf 14228750536) (lf 64329148424243) (lf 1572928)) (node (lf 11879653513) (lf 1504262753647902734) (lf 1949918) (lf 11879653513))) (node (node (lf 10403045515) (lf 102816485367955) (lf 977398781112287384) (lf 3260741)) (node (lf 1237015) (lf 846779546229620890) (lf 16040878247) (lf 3473791)) (node (lf 121508719730837) (lf 15638012103) (lf 68727329415221) (lf 121508719730837)) (node (lf 102816082649227) (lf 12470512453668838203410) (lf 3383707) (lf 102816082649227))) (node (node (lf 1171471) (lf 11363716799950764785684) (lf 122610245066907) (lf 3539287)) (node (lf 118209782145171) (lf 106115557187765) (lf 131407546245291) (lf 105563317338136)) (node (lf 106113677861009) (lf 129206375243915) (lf 2007257) (lf 106113677861009)) (node (lf 12685025453) (lf 7852466261) (lf 3440927) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 1071953480082866342) (lf 12618104419557713690646) (lf 3178801)) (node (lf 88520417992845) (lf 100617260679318) (lf 8389369885) (lf 3342691)) (node (lf 3959644179) (lf 9298023808193998979228) (lf 138554371571884) (lf 128655075131446)) (node (lf 12282355879) (lf 8707854109071898132620) (lf 139104597410012) (lf 12282355879))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 5973401673) (lf 3178813)) (node (lf 10403111059) (lf 67624059232283) (lf 193522637176920) (lf 3449251)) (node (lf 981886983818403978) (lf 1468220762355195910) (lf 111830139851395719213367346) (lf 1753174)) (node (lf 15637749897) (lf 663569) (lf 3162371) (lf 15637749897))) (node (node (lf 13624369291) (lf 133603213631667) (lf 67626206978075) (lf 3211591)) (node (lf 5838675991) (lf 35738222026797) (lf 130857454813350) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 16443662549) (lf 8117414157133615939732)) (node (lf 1053937981860438154) (lf 120410819158163) (lf 3522833) (lf 1053937981860438154))) (node (node (lf 3154255887) (lf 16443154611) (lf 999920078253867162) (lf 3359067)) (node (lf 1253401) (lf 103916399665309) (lf 131407411765419) (lf 1245208)) (node (lf 434217) (lf 128656552321162) (lf 8389615723) (lf 434217)) (node (lf 15906349229) (lf 16443416787) (lf 3178789) (lf 15906349229))))) (node (node (node (node (lf 141838208024582) (lf 26941189349391) (lf 16443416725) (lf 3326245)) (node (lf 385039) (lf 65424633258023) (lf 6241869909) (lf 3244381)) (node (lf 10268893333) (lf 106115557138589) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 1482925) (lf 7315529805) (lf 8255332411) (lf 1482925))) (node (node (lf 13355786375) (lf 35737416622125) (lf 122609976631495) (lf 3326259)) (node (lf 7674638256168252850312) (lf 1499305) (lf 121510733389981) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 175930450911280) (lf 1958123) (lf 119859250413626)) (node (lf 3288670247) (lf 7449747471) (lf 1056887) (lf 3288670247))) (node (node (lf 1812062219) (lf 32439284424723) (lf 14564384981) (lf 3408193)) (node (lf 14161436819) (lf 103916399648939) (lf 23757471843) (lf 3416479)) (node (lf 10478164998020038606860) (lf 117661167575174) (lf 134706483585203) (lf 1917034)) (node (lf 10994520702001000833034) (lf 1728595) (lf 3293443) (lf 10994520702001000833034))) (node (node (lf 95118293082253) (lf 1089971177462849682) (lf 12765696388194831515674) (lf 3490127)) (node (lf 5838659591) (lf 68723839311925) (lf 1908905) (lf 128652524994576)) (node (lf 19193348118) (lf 7181393995) (lf 16980549813) (lf 19193348118)) (node (lf 4094042157) (lf 981902380739747986) (lf 3522841) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 61026049810447) (lf 48934106587159) (lf 3309867)) (node (lf 95667176464522) (lf 1396180759362289702) (lf 68725718605909) (lf 3440993)) (node (lf 14563942553) (lf 139101174472861) (lf 1639370194860736556) (lf 138548935098396)) (node (lf 1324087979945549830) (lf 14832738507) (lf 2072701) (lf 1324087979945549830))) (node (node (lf 11208417415) (lf 35737416572945) (lf 999917878962176198) (lf 3424567)) (node (lf 1812111379) (lf 1581225) (lf 1135028616763703500) (lf 3482023)) (node (lf 120407060603019) (lf 1679561) (lf 65428794531923) (lf 117660629778496)) (node (lf 11342766217) (lf 1504262754050588742) (lf 974959) (lf 11342766217))) (node (node (lf 10403029131) (lf 11289920815357093109778) (lf 14564384921) (lf 3178821)) (node (lf 86321931657363) (lf 103366643826858) (lf 15638225095) (lf 3383707)) (node (lf 121508719730843) (lf 5973352521) (lf 134156727763122) (lf 121508719730843)) (node (lf 129204361732267) (lf 63228026183699) (lf 3482023) (lf 129204361732267))) (node (node (lf 918820095555379338) (lf 7852171315) (lf 121510733439179) (lf 3359063)) (node (lf 118207768879251) (lf 68723570745373) (lf 109412288176133265261412394) (lf 85772107743256)) (node (lf 88521223381137) (lf 12175328519691929477130) (lf 7986667575) (lf 88521223381137)) (node (lf 12684992683) (lf 6241820755) (lf 3490077) (lf 12684992683)))) (node (node (node (lf 4764803079) (lf 131403519221931) (lf 65426781003799) (lf 3457327)) (node (lf 10035389073414974177288) (lf 12282388647) (lf 6241820701) (lf 3539297)) (node (lf 1946378251) (lf 9298023808194401697964) (lf 139104127393965) (lf 105565330604086)) (node (lf 12282306727) (lf 15906611405) (lf 114852675792889672121417788) (lf 12282306727))) (node (node (lf 22541666164743) (lf 97318524526737) (lf 999917328870719638) (lf 3391803)) (node (lf 10403094675) (lf 1531963) (lf 14967070935) (lf 3309941)) (node (lf 837755303000948874) (lf 1630279) (lf 65428660052019) (lf 133053792796736)) (node (lf 15637815465) (lf 1712209) (lf 1056893) (lf 15637815465))) (node (node (lf 11476787339) (lf 133603213615283) (lf 1794139) (lf 3293509)) (node (lf 1677910035) (lf 102816283967642) (lf 15235342503) (lf 3506559)) (node (lf 121508719730829) (lf 13490512009) (lf 1675403390463148084) (lf 121508719730829)) (node (lf 129205167055019) (lf 120410953392339) (lf 3211529) (lf 129205167055019))) (node (node (lf 1140973575) (lf 1482931) (lf 122610245001371) (lf 3178841)) (node (lf 118209782145159) (lf 106115557187757) (lf 130307900334283) (lf 117657945423896)) (node (lf 88521156264080) (lf 129207314768011) (lf 1908953) (lf 88521156264080)) (node (lf 11879686285) (lf 7852433429) (lf 3473695) (lf 11879686285)))) (node (node (node (lf 4764917767) (lf 1071953480082866318) (lf 12618104419007622332438) (lf 3326257)) (node (lf 6493974569610265067656) (lf 12282405017) (lf 105181121517887267174711324) (lf 3359083)) (node (lf 6107127827) (lf 1581121) (lf 1957999) (lf 1490998)) (node (lf 11745419399) (lf 7449747531) (lf 139104597409980) (lf 11745419399))) (node (node (lf 900812294115631238) (lf 106114751766673) (lf 5973401625) (lf 3277117)) (node (lf 12013723795) (lf 11585104750433446281258) (lf 193522637176912) (lf 3187075)) (node (lf 1286173) (lf 14430052551) (lf 111830139851395719213236274) (lf 138552827412566)) (node (lf 1400875) (lf 5436448785) (lf 3187075) (lf 1400875))) (node (node (lf 13624500363) (lf 133602945163411) (lf 67626072629275) (lf 3342663)) (node (lf 47832447000599) (lf 35738222026781) (lf 127558517047462) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 16443662517) (lf 8117414157133615939724)) (node (lf 1053944578930204810) (lf 133605361377491) (lf 3326229) (lf 1053944578930204810))) (node (node (lf 3154239499) (lf 1548469) (lf 999920078253801626) (lf 3391835)) (node (lf 48929945346057) (lf 139100906021045) (lf 129207851638955) (lf 138548666662936)) (node (lf 434221) (lf 128657491845258) (lf 8389615707) (lf 434221)) (node (lf 15906218125) (lf 14832836821) (lf 3195173) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 61026184060971) (lf 9003002018649834406036) (lf 3162407)) (node (lf 96216999387275) (lf 65424633258007) (lf 6241869901) (lf 3318163)) (node (lf 10805780631) (lf 139101174472885) (lf 1071985919098699946) (lf 128653330300956)) (node (lf 12081004712) (lf 5436448781) (lf 8255266907) (lf 12081004712))) (node (node (lf 10134610055) (lf 35737416622121) (lf 122609976631447) (lf 3375413)) (node (lf 7674638256168252833928) (lf 1499289) (lf 139103053766813) (lf 3244397)) (node (lf 102814874558611) (lf 12953460897) (lf 16040943791) (lf 128655343566906)) (node (lf 3288670217) (lf 5033746447) (lf 1056879) (lf 3288670217))) (node (node (lf 5033287691) (lf 63225878470707) (lf 119311441764505) (lf 3506497)) (node (lf 7748434236364146507923) (lf 103916399648923) (lf 16309379299) (lf 3506557)) (node (lf 121506840682651) (lf 1646665) (lf 133605898215603) (lf 138554169589866)) (node (lf 10994736881380184383498) (lf 63228026200147) (lf 3326211) (lf 10994736881380184383498))) (node (node (lf 112710479126669) (lf 1089973376486105234) (lf 122610379350227) (lf 3539279)) (node (lf 5838921751) (lf 68723839311917) (lf 61030211084363) (lf 1179664)) (node (lf 19193348110) (lf 6107521035) (lf 1135041812513849524) (lf 19193348110)) (node (lf 7315267629) (lf 1089988771796639890) (lf 3244315) (lf 7315267629)))) (node (node (node (lf 1105927) (lf 11142328842871013457934) (lf 65426915254343) (lf 3326251)) (node (lf 95667176464518) (lf 1396180759362289686) (lf 68725718605901) (lf 3473761)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 139104127639757) (lf 100067235512366)) (node (lf 100617059377319) (lf 15906480331) (lf 68727329235005) (lf 100617059377319))) (node (node (lf 13355901063) (lf 11215841098488869093392) (lf 999917878962176150) (lf 3506487)) (node (lf 1812127763) (lf 1581209) (lf 995415378645057692) (lf 3391859)) (node (lf 120409073885339) (lf 1745097) (lf 65428794531891) (lf 119859653066816)) (node (lf 15637749927) (lf 1504262754050588686) (lf 1720445434587955310) (lf 15637749927))) (node (node (lf 11476770955) (lf 102816619602099) (lf 14564368537) (lf 3195205)) (node (lf 954862087250813074) (lf 103366643826842) (lf 15638225063) (lf 3408255)) (node (lf 121506840682637) (lf 14027399367) (lf 133605831098546) (lf 121506840682637)) (node (lf 102815948431499) (lf 12470404365078758055954) (lf 3514795) (lf 102815948431499))) (node (node (lf 918828891648401546) (lf 4094074901) (lf 121510733439131) (lf 3424599)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 109412288176132714901618730) (lf 100065759117336)) (node (lf 106113677893785) (lf 129207314784459) (lf 16443580633) (lf 106113677893785)) (node (lf 11611234445) (lf 7852433491) (lf 3359007) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 96218744414351) (lf 65426780905495) (lf 3506479)) (node (lf 10035389090457605750796) (lf 12282388631) (lf 8389369933) (lf 3162467)) (node (lf 3959660571) (lf 9298023808194401697948) (lf 138554371817644) (lf 117659958689846)) (node (lf 11342766215) (lf 14832738445) (lf 139104664395965) (lf 11342766215))) (node (node (lf 9740205152083657170950) (lf 106114751783081) (lf 1777753) (lf 3506491)) (node (lf 12013707411) (lf 33539064487979) (lf 14967062742) (lf 3342709)) (node (lf 981870491076804746) (lf 5839069255) (lf 67627683307571) (lf 138551351017536)) (node (lf 1384585) (lf 663629) (lf 8658067521) (lf 1384585))) (node (node (lf 13624270987) (lf 133602810945683) (lf 51133398278219) (lf 3342661)) (node (lf 1677910023) (lf 1548349) (lf 16040648871) (lf 3539327)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 1675407238955171892) (lf 6936696433977169445004)) (node (lf 129204361715851) (lf 133605092925651) (lf 3326221) (lf 129204361715851))) (node (node (lf 3154255887) (lf 12685058227) (lf 999920078253867210) (lf 3211609)) (node (lf 819738705199775878) (lf 106115557187741) (lf 130307900137643) (lf 119856968712216)) (node (lf 105563922071704) (lf 128657491853515) (lf 16376463576) (lf 105563922071704)) (node (lf 15906250925) (lf 14564368595) (lf 3490079) (lf 15906250925)))) (node (node (node (lf 4765048839) (lf 1071953480082833550) (lf 122610110882003) (lf 3162419)) (node (lf 7674566190327676371080) (lf 1499317) (lf 139103053766869) (lf 3391851)) (node (lf 3959644171) (lf 1441222253865304112) (lf 909419) (lf 133053121708086)) (node (lf 12282290311) (lf 5436432399) (lf 139104597278908) (lf 12282290311))) (node (node (lf 900812294652502150) (lf 864788446912544936) (lf 5973385241) (lf 3326269)) (node (lf 14161207443) (lf 11585104750433446281242) (lf 193522637144144) (lf 3219847)) (node (lf 33537051025429) (lf 118210990497927) (lf 111830139851395168316571698) (lf 128657491050586)) (node (lf 58827831877675) (lf 5436416017) (lf 3195139) (lf 58827831877675))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 12765696388745191374922) (lf 3342667)) (node (lf 3691175955) (lf 68723839311931) (lf 130857454583974) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 1663051) (lf 139104664576213) (lf 8117414155484147122316)) (node (lf 1417261) (lf 120410953375891) (lf 3211543) (lf 1417261))) (node (node (lf 122891) (lf 2007221) (lf 990912328639266970) (lf 3473755)) (node (lf 1261021641035644936) (lf 103916399599773) (lf 1071986469458690250) (lf 100066027552796)) (node (lf 160532187676712) (lf 1679437) (lf 8389615675) (lf 160532187676712)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 3227941) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x83a1abc3570665 0x1b342f7474d80ee 0x5943a8c6430e9f 0x1d5636686428ea7) (w 0xc94324c5d10c91 0xc942e786468eaf 0x131c26c47598bee 0x112e22583328eb7)) (q (w 0x1a223aec6cd0c21 0x1d860b4875f8e9e 0x1d8e2e986cb0b5d 0x1b2a3b2c6cd0d11) (w 0x1d9e2d786890d9a 0x1b343194769897e 0x1dae0d5829a8c67 0xcca3b6c7550c21))) (q (q (w 0x17442fc476f8736 0x1dce0ea82208ee3 0x4443bac1bd05a1 0x17bc3088167041e) (w 0x122c38445ef8ba6 0x1b542d747778e82 0x16bc2e886d68ef3 0x1ab42fa45f98bf2)) (q (w 0xb74384477b8c2a 0x161c2c487248efb 0x1e0609181668eff 0x83a0cac1950e39) (w 0x97c00647838382 0x17ec35e861e8f0b 0xc7a30fc17f0496 0x8c01f431f85be)))) (q (q (q (w 0x87402b85028f0f 0x1e2e3bd81668f13 0x9823c6c0d902d1 0x7c42ce478f84ea) (w 0x18cc321479183da 0xb7c19082bd0f27 0x66c26d47958b6a 0x1e662ac854c8f2f)) (q (w 0x1e6e191875102d1 0x191c348c6930d21 0x198a3cfc4bd0f3b 0x1a4c33246638d5a) (w 0x172e2e5862c8ccb 0x1912316c75f0979 0x19ea3d0c6c30d8a 0x1e9634487a38d9a))) (q (q (w 0x1e9e392857d0e55 0x17c431ac6c50c69 0x1eae2dc87228f53 0x323d6c5b90e5d) (w 0x1ec609387af8256 0x181419585c90cad 0x1b4636885ae8f67 0x86a223c4470895)) (q (w 0xf74216444b8336 0x17362e686148f6b 0x174e2e986110421 0x4e609d800b0271) (w 0x190c09dc6cd0c51 0x185612082be8c23 0xa443dbc5cf0c5d 0x1aec33747b98bee))))) (q (q (q (q (w 0x106c3ddc5f30cdf 0x19b6366866c8f7b 0x1c523dfc5cb0be5 0x1862396c72d0ada) (w 0x72c10e46198ba2 0x1f0e11983288f83 0x15b439047c58616 0x1f260cd829a8f8f)) (q (w 0x1a223e5c4a30665 0x1b1436147cd8cda 0x173e2e785f68f9f 0x18823e8c5790b25) (w 0x170e300824d0b86 0x1812310c64d0655 0xb3a2e4c17f0b92 0x164166460585f2))) (q (q (w 0x1d7434447d3859e 0x1e763ce83228fab 0x14023ebc5590a95 0x66c10f47d9898e) (w 0x198636686608fb7 0x1b1433e47dd8d12 0x1f86263854e8fbf 0x15da3f1c3c908c1)) (q (w 0x198c2fa47e58ab2 0x5a43f4c3b10fcf 0x1c9c2c5873e8fd7 0x14a426f477f8efe) (w 0x66c11047ed8336 0xb7c16e870c8fdf 0xc8c3aa86ca8fe3 0x1d640b447f38b5e)))) (q (q (q (w 0x34613c80d08feb 0x8723fbc4a502b1 0x1a4c36a47f983a6 0x5a22fbc5f70dab) (w 0x148438847fb8bf2 0x140a3ffc7450ffb 0x1a72400c1ed03f6 0x704160469d8d9a)) (q (w 0x8a4192480385c2 0x1ac635d86b0900b 0x201e02780550139 0xc82404c259059d) (w 0x9f416747a18f42 0x1e4c15f480b84ea 0x1af42dd480d8642 0x5fc00285fb101f))) (q (q (w 0x1abe36286ae9023 0xc8a409c1c10425 0x123b6c20f0eda 0x7722ddc5bd0b76) (w 0xb5c19045bd83d6 0x1e4e3c982c0902b 0x18e23bac2d70ee9 0x16c28345d18ba2)) (q (w 0x15c283463980b2 0x6f4110481780aa 0x154416b859e9033 0x1f2e24f87ca9037) (w 0x1844147481d88ee 0x11bc168481f8642 0x208e098847a9043 0x872412c6ad0d41)))))) (q (q (q (q (q (w 0xafa413c1ed03e6 0x7042764829848e 0x1a7e362869e9057 0x19a2416c5d10579) (w 0xb3a334c64d0d7a 0xbe42cf4815902a 0x20c611486e6905f 0xf7424048338e22)) (q (w 0x20de1708702906b 0x20e601680310869 0xc4a41dc3fd0665 0x90414d483d83e6) (w 0x210613a82b2907f 0x1932276c82509d9 0x19361958005101e 0x91612182451021))) (q (q (w 0xb52407c25b0535 0xbd4168484384b6 0x1ece3d9817e908b 0x211e2da85b90e6d) (w 0x12ca424c79d0975 0x10ba258c4b10662 0x10042a444b387ba 0x16a42d1881e9097)) (q (w 0x168c21e84ba903f 0x213e0dc8576909b 0x214621a8351085d 0x1c3e38780770db9) (w 0x1f622e1c5c302fd 0x1eec20c47d98a4a 0x12ea429c5a902ca 0x11ea42ac1650ebe)))) (q (q (q (w 0x59242bc481071a 0x96c2a7485981b6 0x217636285f090b7 0x1b3a3b3c7670975) (w 0x16bc22f885f8fbe 0x218e2da848910c3 0x21961b083670c99 0x166a433c7a90581)) (q (w 0x16c1bd486983f6 0x5a2435c47b08ee 0x61a436c28f0f7e 0xba4190486f83f6) (w 0xd5401f48718b6e 0x12fa012c1b7004a 0x5921aac41b0f9a 0x104c25d47cd8246))) (q (q (w 0x217433e48738b4a 0x48c23187cd0cfb 0xd9408c846290bb 0x1ab433f48758b0e) (w 0x13bc22f86a18d42 0x1d7c25f487786ca 0xeec43dc16710f3 0x45c0b2487d80f2)) (q (w 0xccc1ea837890ff 0x28c010803e9103 0x12242314021814e 0x1e9425d48838afa) (w 0x59a443c461110b 0x17de04285af0bee 0x143c27f48898a46 0x223612d854a9117))))) (q (q (q (q (w 0xa3a3dbc7b70ce1 0x223e0b287bf8f7e 0x224620c87bb02d1 0x59243cc87902c9) (w 0x19c23dec0e70f7a 0x1b5620d85af0daa 0x16ba449c68b0975 0x156c2a446cf8d9e)) (q (w 0x225e2448766912b 0x59232bc6570655 0x15f444b48998222 0x18a63b28628912f) (w 0x19c23b2c6890979 0x174436b46718d26 0x22762d782c31137 0x21c244fc75f02c9))) (q (q (w 0x18c2450c6950c92 0xa3c36b86318c96 0xbc21748a38b5e 0x1d7c0b348a5885a) (w 0x39c0b2475f897a 0x1a343378418914f 0x22a629285b28d1b 0x22ae27281ab09b5)) (q (w 0x22b62ae82510a95 0x1b0e36186c51125 0x117a328c6510655 0x39c1474893910a) (w 0x136c0188344915f 0x15642cd48b189b2 0x22d609182c29167 0x1d9245bc3350861)))) (q (q (q (w 0x1b2e2d786cb0d9a 0x118a366c4890afa 0x9442a647658222 0x48c23148b98aba) (w 0x195632a832a9177 0x22f61d787dd0979 0x9d42a648bf80f2 0x19a6334832a9183)) (q (w 0x1202340c6930d01 0x226c2d748c38266 0x19ee3aa867a9137 0xde23aac8a10975) (w 0x228628084ff00ba 0x118244dc89b057d 0xb3a42fc5af10be 0x1e40b348c585ee))) (q (q (w 0x1fa63f48166918f 0x6b43c348c980f2 0x34605b80d0835b 0x12fa3c3c4b51069) (w 0x15fc40148358b72 0x218e2be88629007 0x212242ec58b10b9 0x171400248498b72)) (q (w 0x171e2e380048b8b 0x122dfc5bf0009 0x17ec0bf40058b82 0x17ee2fe817e8b83) (w 0x5fa2fec5ff02fd 0x180c0bf45ff8c02 0x9ce313827282ff 0xcaa300c64f0655))))))) (q (q (q (q (q (q (w 0x1b5c2d7432b8ca6 0x16be36985ae8c07 0x17822f5c6c50bd5 0x1ab42ec45e18d76) (w 0x178e34985e28bb3 0x176a2f6c6930bd9 0x192c2f245db8c96 0x189e35e86968bcb)) (q (w 0x181a325c6bd0cb1 0x1af430546078d7a 0x16fe35f85be8c17 0x18022fdc6bf0bf5) (w 0x1ae400246018d7e 0x17f635c85fc800b 0x17fa327c6b90ca1 0x1aac19545ff8d56))) (q (q (w 0x17a634385e88657 0x19522e2c6870b89 0x19042eb46518d0e 0x177632085dc8baf) (w 0x1872307c6410c1d 0x1904312461d8c82 0x18fe320863e8c4b 0xc7a2e3c6410b8d)) (q (w 0x15fc3ca46418b6e 0x19562da88968ca7 0xeca32cc5b50d99 0x198c232841d02c6) (w 0x1b442d787df0cde 0x18d415f46878d9e 0x1a5e3b887cc8d27 0xc82355c2970f1d)))) (q (q (q (w 0x1640ed46ad85ba 0xb3c0f681da8d73 0x2c06186bb85aa 0x1afe3b186428d7b) (w 0x188a362c67d02cd 0xfe442546238b8a 0x152c1fd854e8d9b 0x1b5e3f381668da7)) (q (w 0x20942d747958766 0x167c0fd85189097 0x39407085c6912f 0xb9c2e448cb82d2) (w 0xce419b864c919b 0x23461848328919f 0xf92469c49110e9 0x1afc19248d5818a))) (q (q (w 0x23661e2854c91af 0x1b5c1d748db8482 0x23761a184348daf 0x237e3bc85cf02c9) (w 0xc82470c3cd10c9 0xab40c348e38c92 0xc82473c2a911cb 0x19f423046bf8d7e)) (q (w 0x23ae33183b291d3 0x223a476c5330b25 0xc0c2cf488f848e 0x141c0f8851a91df) (w 0x23ce069843291e3 0x1aa247ac0290019 0x7a447bc50d0ca2 0x23e613e818683d3))))) (q (q (q (q (w 0x158c44bc8970b35 0xd7c088847c91f7 0x23fe2b1859a91fb 0x1182480c3c5085d) (w 0x10d2481c1190922 0x196c19d49058056 0xf4633483d0920f 0x2182334c36508bd)) (q (w 0x1932430c51f06ca 0x12ac19949098106 0x24362d0890b8952 0x10cc21680bf07d1) (w 0x1a9e353850c921f 0x1d6a488c33d09b1 0x131c27f475b8a4a 0x152248ac5251227))) (q (q (w 0x152a48bc55f07ae 0x5c2e349198ac2 0x11e1d883ad008e 0x127248dc38f06f5) (w 0x27a24ec64f0d0a 0x3d446e464f8722 0x247636185928d0b 0x247e099837508fd)) (q (w 0xd4e270835309b5 0x12ea490c2f905a1 0x126c25d468d8d1a 0x244c1c688a09247) (w 0xd0c21948a1898e 0xb4413b8264924b 0x18b40b2492785aa 0x24ae120828e9253)))) (q (q (q (w 0x1fca496c12b05a1 0x31435e492f85be 0x24c60e882d08d7b 0x24ce197833d121d) (w 0x11f2480c0d31201 0xdec23e493586be 0x23a64748164926f 0x24e625284a10665)) (q (w 0x68219fc33f0865 0x24ee26d84d90062 0x99e14d827504cd 0x24f619e84490865) (w 0x24fe22484450665 0x2492488c4e31221 0xd44458494181ea 0x113c19948b189b2))) (q (q (w 0x1fc484444f88a2 0xff41c983569213 0x26407e816886af 0x250e16f832081fb) (w 0x6824a2c12908f5 0x137401681ab0532 0x222a4a3c33d0866 0xc042d0488b86de)) (q (w 0xbf42cf49498a22 0x304132494b8aca 0x253e166894d85a2 0x324a8c1ab09bd) (w 0x96414d48099012 0xbec12782ce92a7 0x159e140856692ab 0x255e28883110b41)))))) (q (q (q (q (q (w 0xa7c4acc2a5030d 0x257628a85a092b7 0x11821e3c3c711c1 0x1e9423148e18246) (w 0x257e2b9854a8f4b 0x153a3d0c7a10b25 0xd6c3ad496187c6 0x138c2bb496386a2)) (q (w 0x238e16b88e292cb 0x11da4b3c0d902c9 0x22ca4b4c395071e 0x25a449f496b8946) (w 0xb3a4b4c3dd096a 0x9542a6496d84b6 0x25a44b5496f8aba 0x20041684969927e))) (q (q (w 0x19404e496b83a2 0x152446a854a92e3 0x131c292891091ab 0x14fc136855692e7) (w 0x14442ce45398a72 0x23ee47d833292eb 0x23fe3e588ff0665 0x25de0b381151195)) (q (w 0x12ba4bcc93908f9 0x4440b3497b865e 0x25fe073816892fb 0x260632886b50aa9) (w 0x9c6138898387e6 0x26161f080f3085d 0x16424c3c3d71129 0xb52138c59504e2)))) (q (q (q (w 0x19f40b5498984be 0x15324c5c12308c6 0x67c26f498d84ae 0x25161f18944931f) (w 0xb3a4c8c3c90831 0x36443649938f0a 0x265e36288d2932b 0x3da4ccc5d10581)) (q (w 0x7dc2ce499b805a 0xb405f800c933b 0x26860ce821e933f 0x122c39083030dfd) (w 0x161c38d49a38912 0x269e28f871a934b 0x1d524d4c1d305a1 0x1a5425e47558936))) (q (q (w 0x26b60ea82d49357 0xc7e244879f063d 0x171a3cfc4c70a0d 0xc824d7c11b023e) (w 0x89c2e049b185ca 0x162c45d49b3844a 0x47409085c49177 0x26de16c8320936b)) (q (w 0x26e6112822702fd 0x26ee168827705a9 0x15224dec12f05a1 0x87a1ffc3ff07ee) (w 0x75416849bf8112 0x270e26383fe9383 0x8824e2c2770b3d 0x11da2dec21f0b7a))))) (q (q (q (q (w 0xde24e3c47d0186 0x27262838501071e 0x2342497c57f125d 0x97c167423d847a) (w 0x272e2dc877891a3 0xc161848305030d 0x2d60ae80b502c1 0x29c0dd835d0041)) (q (w 0x7cc0fb85a082c3 0x244c26388f0939b 0x343c2896091e3 0x9542ae854a9227) (w 0x27460c9821a939f 0x274e16880c10599 0x59a4c8c5691321 0x1f2c23d49d58232))) (q (q (w 0x276613d826493af 0x267e216899f0865 0x276e19983fd08f5 0xc6a3c9c7930645) (w 0x324eec1f304ee 0x9ec13049df817a 0x153a4f0c54f0a92 0x9ec2a749e387ba)) (q (w 0x153a4f2c3dd0a92 0x27961ee89e504c2 0x6824edc85713b5 0x279e26c84e1035e) (w 0xcca4f4c34309c1 0xe5425749eb867a 0x14f24f6c59f0b3a 0x165c2b349ef848e)))) (q (q (q (w 0x165e0fd851a8acf 0x27c6014802b09c1 0x10d4217833d13b5 0x20fe0c4883e93b7) (w 0x982446c5591119 0xe3413b8505058a 0x27ce287859b0b3a 0x167423682c50a09)) (q (w 0x166441045058b36 0x141c2d8847c9043 0x13c423885b293eb 0x167c16389f489e3) (w 0x119c2cf48219042 0x208427982c50b66 0x23543c7850509e2 0x152406289f3127e))) (q (q (w 0x13c61ff85590a96 0x61c28883010b39 0x13c4427878f04ea 0x15642a58549018a) (w 0x14041c7850689e3 0x141604287fa89e7 0x2086073856d0831 0x27ce39481170e11)) (q (w 0x1cec41087bb114d 0x9e40af871d13e6 0x13940c3827704aa 0x23c445883990a26) (w 0x11c42398467122a 0x22a4292841f11aa 0x152c2a483c509e2 0x1fd213cc3ff086e)))))))) (q (q (q (q (q (q (q (w 0x16c1bc43ff81b2 0x14040fd850705a2 0x744279833307b2 0x1e3c4278275030e) (w 0x152413c854b018a 0x27d6073886c91e3 0x9e42bb84e311e1 0x165c16842798a4a)) (q (w 0x180a2cbc4f30a02 0x1714306482d905a 0x8cc0c3460d838a 0x14a410e4237846e) (w 0x27de2d8886a91e3 0x87410d805311e9 0x27e616889d311eb 0x27ee23783f907d1))) (q (q (w 0xa6a4fec1c9030d 0xb3a4ffc19901de 0xd12500c2d503da 0x131c2704a0386a6) (w 0x281e26384da940b 0xb32504c55904c9 0x6c44e84a0b84fa 0x283e180894e941b)) (q (w 0x167c2ce83950a31 0x284e0f885189423 0x28560e4882705a1 0x862505c2751415) (w 0x1c3250bc1b10356 0x1dba50cc4890916 0x122c380476f8786 0x287633083ae9437)))) (q (q (q (w 0xeba50fc3650759 0x8d40c34a2186ca 0xdea512c6e51447 0x19fa513c48110ae) (w 0x23ae22f833511d6 0x137a514c1990535 0x9941674a2b8a4a 0x126c3a14a2d9016)) (q (w 0x167250cca190e0a 0x15c3c34a2f8ab2 0x1dce29387729463 0x283246cc55111b1) (w 0x229407b4a3383aa 0x6444df4a35885e 0xdd4096847c8323 0xf0419683c2946f))) (q (q (w 0x7c40fb821a8783 0x1540ee43c38b62 0x6045068a39843e 0x43a51dc1b10356) (w 0xc0c4de4a3d8076 0x159417e859c937b 0x29062c08762947f 0x11ea521c36508c5)) (q (w 0xc3c2cf4a45825e 0x291e0e084ea861f 0xc62524c4e509b5 0x235a18bc317030a) (w 0x15410d43198b72 0x292e29385b291af 0x87a3c4c1d70f11 0x6bc10f48d791ae))))) (q (q (q (q (w 0x14a42d941af836a 0xc3e2b0830e836b 0xd6c2b0c35109bd 0x146028807086b7) (w 0x171a038c58b1315 0x1e0a4c5c65700fa 0xc4c2d047838a42 0x159a1ccc39900ce)) (q (w 0x30c4fd45678802 0x1ed625a87b493f7 0x2742526c5230e21 0x3d451449d18a52) (w 0x291e2c48a469453 0xc823c4c5270f11 0x149c4fb4a4f8b72 0x21862c3886093ef))) (q (q (w 0x26823d0c5b70f41 0x16dc4d849a18a52 0x1a603483989363 0x2360468007011d) (w 0x291a047c57d1205 0x147c43b43998a42 0x228629288a090ef 0x24ba18fc5b9063d)) (q (w 0xe5c03449038b6e 0x24be25a89da80d3 0x2412520c5691481 0x6641334905804e) (w 0x1fbe29487ee948f 0x11ea528c2e90f41 0xeec3754a538906 0x295e1dd86da94ab)))) (q (q (q (w 0x86c46b81f103b9 0x296602c88f483bb 0x146e28084f30a35 0x1192501ca0309c1) (w 0xd942774a5b86ca 0x297e05d813694bb 0x87c46b80270115 0xd761ae803e94c3)) (q (w 0xb3a531c0bb059d 0x1a8427746b98d72 0x299625a85b28d43 0x27e2533c1f10599) (w 0x93c0c34a698392 0x17fe2ff863c94d7 0x274c168805b026d 0x75429389f88c7b))) (q (q (w 0x29be1ee88a494db 0x44e08a81130b8d 0x230a08ac0d70b8d 0xbfc53548c386ea) (w 0x882538c2d505a2 0x14942814a738112 0x29de12d82cc94eb 0x20ea165c1270595)) (q (w 0x20ee217843506a2 0x29e6294834309bd 0xb3416a8053104d 0x146c0fb850094f7) (w 0x294e1e28a5294fb 0x236623088d90b25 0xa3a53fc13111e9 0x28340c34a81848e)))))) (q (q (q (q (q (w 0xbf41674a839416 0x16402e8786950b 0x2a2635e854c950f 0x1b3a434c8690b3d) (w 0x1d62545c53d0d5e 0x45c38247598b72 0x2a3e0b38781151b 0x2a32548c5890581)) (q (w 0xd9442e4a8d8246 0x2a4e17c82cc90bb 0x1bd254ac2f90b39 0x287a37ac0e701b2) (w 0x4643804a1f8a3e 0x1bbc06d8716952f 0x288438d46ef8dea 0x1c5e3ea820e8deb))) (q (q (w 0x1f5625a83dd13b5 0xa423b0c0850ec1 0x45c4b349db81ce 0x2a6e0e88a769533) (w 0x23a54ec08502d1 0x2140b34a9f8cfa 0x8a403b87f49543 0x27be1e489ee9547)) (q (w 0x92c2aa86250d6d 0x20c4399424b84da 0x18960d8823e84db 0x28c04f81b3047d) (w 0x20c611d83288367 0x10ba552c25b0a99 0x13e40ed4aa7817a 0x15ac44744f98a52)))) (q (q (q (w 0xf0e0cd83c29553 0x1942555c649149d 0xb944664aad8926 0x125c2498656919b) (w 0x2ac61ba8506955f 0xb3a556c4971559 0x74c53d4ab384a6 0x13844f8834494f7)) (q (w 0x21c3fc4ab586a6 0x197632e833a8ff3 0x23f42774ab78b8e 0x23f6319869d0582) (w 0x292255cc11f0b75 0x149c2638a498326 0x17f62fe86a69577 0x1afa353c9990c05))) (q (q (w 0x1b4c1f249998afe 0x62414946d38a9e 0x23de47b8270957b 0xe041f5834d1301) (w 0x164c25e84bb0486 0x1a2415f888308c2 0x1d3c31a87df0f9e 0x12242da857f0be2)) (q (w 0x1f3c3ef88d8957f 0x2b06039821e91b3 0x16ea561c0330129 0x190c1904ac581c6) (w 0x5c1a6864c958f 0xe1c02183f50156 0x59425d84bd0b26 0x1b040a2814302ce))))) (q (q (q (q (w 0x18cc2f685cf0d22 0x45c24d82bf0c6e 0x5e2da857f05c2 0xc12021c0c50f1d) (w 0x8ec0b88329055a 0x50e2ac859e8157 0xc4a182c2ab030d 0x19f443a43f584fa)) (q (w 0x190c3a789668bdb 0x14a40d5821e9593 0x2b363a88a4e9597 0x1932567c3c50f31) (w 0xfbc2ab4387870e 0x2b4615881868aaf 0x2392414c5851051 0x2b561838ad38616))) (q (q (w 0xe6256bc30b030d 0x58c14943998982 0x15c426d4ad98426 0x2ae608d8ab895b7) (w 0x20b2562c0df1589 0x14fa416c5210382 0x1adc261853b0aae 0x2b7626384f08aaf)) (q (w 0x167a56bc30715ad 0x1a6c2ab4adf8f96 0x28ac26484dc8aaf 0x2b8e3bd820e95c3) (w 0x15fc244812311b1 0x2b9e2638a0295cb 0x15fc091861515c9 0x2ba61b288ba95cb)))) (q (q (q (w 0x19de30086770885 0x2bae0f581f70a05 0x94626382511231 0x1e022b0c56108a5) (w 0xd944154919810a 0x1d32415c5230b16 0x1cfa3a6c7370452 0x932576c57b0afa)) (q (w 0x1e44bf424d8c46 0x2bbe17f81868c47 0x8b43ac4af185f6 0xc8417382e50b92) (w 0x1a2432184bd155e 0x83a116c97f0e9e 0x24b23bac3230eea 0x4bc25b492d83a6))) (q (q (w 0x2bd60f7815e95e7 0xb3c16a81ed0635 0x142f381248637 0x179e3bd8212800b) (w 0xb422e2c5c51371 0x2a823bdc1fb03e2 0x15f446c4af78ee2 0x2be63a8816691b3)) (q (w 0x624104821f0e21 0x932104c22300e6 0x8a43cd424d8166 0x82456c4afb810a) (w 0x186407388df0ff6 0x229a56cc6030c62 0x1c6a3dfc0e70f7e 0x7240e887110a42))))))) (q (q (q (q (q (q (w 0x7bc0c34afd830e 0x2bfe57782d102be 0x227a57acaf505a1 0x16a444384bb082a) (w 0x102c20988e8913f 0x15b438e440b913e 0x17fe2ff82ee913f 0x2bfa579c40915e5)) (q (w 0x2bcc15582b10216 0x12242be859295e7 0x15b42b4871e95ff 0x1c443ff85f69603) (w 0x2c0e0e887448bef 0x2c040e481d10bed 0x594206808e8bef 0x21c4321874f0f46))) (q (q (w 0x2c1637f87190eaa 0x9c40d284e70bf9 0xe042b689db0ef2 0xb9421d857d1106) (w 0xc8425d870505ce 0x190c3448871064a 0x173c3ef87cf0b96 0x24a42f885f30e9e)) (q (w 0x286458280e7114e 0x190c438870885cf 0xe1a583c8a70e9e 0x51425e80e100fe) (w 0x17ac348816502ce 0x190c32286470e9e 0x21c4007843b0872 0x3424d82e90eaa)))) (q (q (q (w 0x4c458381458dfe 0x44429582e70266 0x21c43f18704870f 0x17c43a787df0c86) (w 0x2c1417388a70af2 0x17dc16642e79432 0x1c2c16b8579030e 0x1d3c32188710642)) (q (w 0x4c40a28265114e 0x4441c382e70266 0x211c15582b10e96 0x1ff4383414595e6) (w 0x1c42173c1d10392 0xe1e0398085142a 0x21b22f5c0850e21 0x20c00245f7810a))) (q (q (w 0x75453947e380fe 0x2b642bd87068ffb 0x6f417381d10e22 0xb5c0c382d1142a) (w 0x190c4388321064a 0x27d414780730276 0x1c74120856d01ce 0xaac15882e78636)) (q (w 0x29ce0a28af3108e 0x9042b6838713e9 0xac418d8ad9830e 0x15b42fb4b058556) (w 0xee41aa45f781ce 0x1c82583c3370876 0x2bcc0a28a73160a 0x7c40c34145854e))))) (q (q (q (q (w 0x5160a2873294e7 0x141255ec5cb1579 0x190c43845058a46 0x2af655e85f295e7) (w 0x1d2a582c07312fd 0xeec3734b098b6a 0x51615781449617 0x5a242ac11910a9)) (q (w 0x17d434785af10e6 0x137a347c20f0b9a 0x8244bf487389ca 0x18a6314828e961b) (w 0x2c3e0a88147059d 0xc940c381c91065 0x39c147813b0c86 0x1c82419c2410ada))) (q (q (w 0x8a43478b118af6 0x744388870f0e36 0x1b740c38afd0392 0x51c16881bd1066) (w 0x120c0bc873302a2 0xac41558145108e 0x11ac56c871c8d1f 0x514347816d0962)) (q (w 0x12c2347c2b10556 0x1a3c587831b08d6 0xabc15381450556 0x1a3e06e881e828b) (w 0x1c3e0e482350439 0x2a7240fc25b0e91 0x63c10f483381b6 0x50c132418f8472)))) (q (q (q (w 0xc0c09381471296 0x57c287806e95b3 0x7c400580cd03b6 0x1be0a185a104ca) (w 0x2b4257ec55911a9 0x10342304b0f8556 0x213c0c3440d8d02 0xc040c34b138ab2)) (q (w 0x24ea58bc7d3162b 0x2b143104b198352 0x27541f5838100fa 0xd343b8846108c6) (w 0x1b2c30187670fbe 0x46424588df0d9e 0xe04040898a80fb 0x118c4ea83cd07d6))) (q (q (w 0x1f7c1a6877108c2 0x1b3c36586030ece 0x2062c181190916 0x19243b88b0d0649) (w 0xa740c3498b8b62 0xc045334b0d8546 0x1de420688de94cf 0x16a4205440d8ece)) (q (w 0x122c42a440b881a 0x1be03782ce881b 0x129c181812f1296 0xb4242ac179137a) (w 0xc040f8886908d6 0x1eee3dd897e937b 0x2c6e2ac89bd161d 0x39c04285810ff5)))))) (q (q (q (q (q (w 0x6140f8894c963b 0x2c0ed89d2929b 0x2534508856504ca 0xe3c062847e963f) (w 0xb1c2cc851904ca 0x2c6c58f830105fa 0x2c3a163c5b1028a 0x102425b82c70a22)) (q (w 0x2c3a163c5b1028a 0x276a1c7ca2f0602 0x1a5438f86311316 0xed436584bd0b02) (w 0x7bc581803b0142 0xb4424187cb03d6 0x2c3c58083010b42 0x2400581310122))) (q (q (w 0xb1c51f838f04ca 0x102425b88550a46 0xb1e2d881450e22 0x1d2228cc6b90599) (w 0x2c0438e8745163a 0x11ac4a58ad08d73 0x299c20484b7059e 0x21563a78ac68e3f)) (q (w 0xb5c38e808512fe 0x514388871f1317 0xb3a563c2c70b62 0x262c580c5a108d6) (w 0x102425b82c7158e 0xb1e2d881450e22 0x1024396824113e9 0xbf4568498b8e2a)))) (q (q (q (w 0x5144c58a670e3e 0x24c238fc0850b62 0x1cc458789318602 0x99439a81310b02) (w 0x2b421c7ca3f071e 0x28fc1c78b010602 0x1c5407385050e3e 0x102425b82c70e5a)) (q (w 0x5162d881450e22 0x1db2163c7170979 0x1cca1c7c22900f6 0x5160a287178b72) (w 0x13de02e84f71235 0x16c438fc3750a05 0x51615381448e6b 0x141a48dc0850761))) (q (q (w 0x274c31e82650a86 0x1b8a31ec5b1059a 0x3424c5c6eb0912 0x2c2c3af4405880a) (w 0x28fe0888711010a 0x1c44585826d058d 0xb1e51f82d1037a 0x148c04282ff108e)) (q (w 0xe0c1954a3f8e22 0x198c22183af0cf2 0x21f42fa834b07e2 0xeec29181671192) (w 0xcac0888af48657 0x211c51f84831316 0xcae388808505fe 0x28fc0f7848302bd))))) (q (q (q (q (w 0xbfc195812f05a2 0x5e4085814501f6 0x1c24174874a8217 0x190c33cc3210657) (w 0x28fe3a781669193 0x23da563c1111192 0x12ec1f583610772 0x21d40478883097a)) (q (w 0x1f7c3e786890ad6 0x15f42f8874f00fa 0x1cbc381871502ce 0x4440428ac70e6e) (w 0xe1a03ec52303be 0x4643a043618b62 0x23de0b383878e12 0x1f41b088c90e9e))) (q (q (w 0x1ccc388873b096a 0x211c39d84b51432 0x2c3c0a2810b02da 0x42e324880480fb) (w 0x2bca1b0c34b0ced 0x42c4d548c98e9e 0x148c16349ab8776 0xb1e38880850e22)) (q (w 0x12fc1c183f106c1 0x199c34a83af0762 0x42e29183bb0216 0x1be181806f05a1) (w 0x1bc56c8a6715a1 0xc0c16384830b42 0x1c5c03e82ab02f2 0xb1e2f7864280df)))) (q (q (q (w 0x14440e8863d0b39 0x59c24585ec86c3 0xe1c3a08745010a 0x17b44ea45ef8e12) (w 0x17ba31ec48b0bdb 0xaac25a8b0f06c2 0x1d242b5808086c3 0x2c4c384871d0e82)) (q (w 0xaac29183610602 0x5b439d84b5089a 0xb1c19240818e2e 0x1f4040806e858f) (w 0x12f2037c1450e22 0xa9c037407d8906 0x48c2c5840a80df 0x48c2c588de8103))) (q (q (w 0xb041038322828b 0x17c43a786350c86 0x2c1c11642078b56 0x1b7c39580e70776) (w 0xae457d422d8e26 0x15fc2e686eb0e9a 0x39c4bf85050bea 0x240a160c523010a)) (q (w 0xb0436e87210452 0x21444f8523045a 0x2a8a116c8470e76 0x1c4c3d586df01ce) (w 0x2bec15c820e8583 0x2b7437442b98452 0x16142e682b90dca 0x25fc3fd85f50b12))))))))) (q (q (q (q (q (q (q (q (w 0x227c38e808501ce 0xae616085b90a46 0x1bc388822d0e76 0x2144648168845b) (w 0x1c4c395870101ce 0x14142bf874a8583 0xb0438e856d01ce 0xd8656e87488583)) (q (w 0x16242c2840b8e8a 0x1c742b680e70a0a 0x1c44160874d8e52 0x1cec11685b902da) (w 0x8b6153873300de 0x1d0a3d5c2df1331 0x42c4d548c98afe 0x1c4a085c5b901f6))) (q (q (w 0x10240854999854e 0x2afa4d5c0850dbe 0x1e0c3724aa385be 0x2a8c3758add04da) (w 0x17344e5856b0dd2 0x162c48c85f50b9e 0x42c36e86e30246 0x21425a84090a46)) (q (w 0x1c444d58711054e 0x1d02085c22d00de 0x2b742f746e9896a 0x15ac3858aa30e1a) (w 0x190c2dc86ad0dfe 0x162c4e582a70e9e 0x173c29186e90246 0x12d43888085151e)))) (q (q (q (w 0x5b4116806f0e52 0x1932037c7330216 0xe140f4410b823a 0x61a0f4c5910b26) (w 0x25340c3422d94ce 0x7444a7422d845a 0x17be56e8187070b 0x8b60a1822d0b41)) (q (w 0x17be15882ab0bdd 0x19363ef838108c5 0x1c2e24386cf0d96 0x5724a6c1cf05a1) (w 0x2409b49ab80ca 0x7442804aa3800e 0x2a1255fc5b10ef6 0x29a535c18714d6))) (q (q (w 0x7bc0ab4ac7876a 0x253256cc2ff05a2 0x15b44fa494d85fe 0xb3c120871d15e7) (w 0x1cec042818705fe 0x4bc388880b0562 0x8b257dc2a7096e 0x28bc35c422d9296)) (q (w 0xb440c3877b03a2 0xbf458a4b018a46 0xb5c116832a9607 0x59c3a786430642) (w 0x8b62dc811108d6 0x16e42d8858d05cd 0x27d4580872085cf 0x27d604282cf0482))))) (q (q (q (q (w 0x1d3c4bf8b030e41 0x16e416b83210c86 0x2c0444f89f49603 0xaac158822d05ce) (w 0x12dc38880850b72 0x61a116c73b15f6 0xa9c11642e784f6 0x27d626387fe845b)) (q (w 0x2bee3a5857f0e51 0x12ac485844f1479 0x19418880cd016a 0x26ae18889aa947b) (w 0x227c3a587ab0e51 0x1cec38885230b72 0x255c35c47ab845a 0x1e6456885230b72))) (q (q (w 0x1c44094847304c2 0x2b4235cc4a70556 0xae415586b91356 0x1bc25b87ab094e) (w 0xae6116873b0e22 0x1ae618884ab12b9 0x1c4215cc2a70571 0x1d3439d85b90582)) (q (w 0x8b439d85b90e22 0x2322116c2a70572 0x4443ba42b98b16 0x173c324861902ce) (w 0xb062dc89cb0c06 0x1fd432182890ba5 0x174e04285b9064a 0x2142dc82d7058d)))) (q (q (q (w 0x174e2e9871c858f 0x2ada3a6c57d0e81 0x6c42483b30696 0x48408e845b08ba) (w 0x1d7433081670422 0xc8c3cd86430e9e 0x174c16086e9058e 0x1c4404284090b72)) (q (w 0xb1e374822c8583 0x6f4109801b0b89 0x444090811d05a2 0x186416b82e502ce) (w 0x180c3fd86bf0b9e 0x17f222dc5b91396 0x195c13883eb0cd2 0x12ec25e83b70772))) (q (q (w 0x1d3c3ef87cf0d12 0x2b1222ec4890be2 0x11740b481670242 0x2142dc88cd1366) (w 0x15ac1728227044a 0x117638e808508b6 0xaac1688aef070d 0x1d7410981bd109e)) (q (w 0xc843d086430aa2 0x5a40b382890222 0x1c7404285b9159a 0x12d4244845b08ba) (w 0x282222dc085089a 0xac40c38791147a 0x9b43a583870556 0x34c25a82d1059e)))))) (q (q (q (q (q (w 0x2bbc386445d8222 0xb5c35f45c59606 0x1fec2e7816708ba 0x1c4404285b91396) (w 0xd943b2877a88bb 0x28bc3a28a110906 0x1d242f785590286 0x1f7c2b585d38e96)) (q (w 0x174a2f7c71d0be2 0xa2410986130fbe 0xb440de87110ad6 0x5a40b381110e3a) (w 0x174e38880850bde 0x190c3a789d50b89 0xb5c15582b10642 0xb1c22d845d0ba6))) (q (q (w 0x293416080850b72 0x1be388806f045a 0x1d2a160cadd0e89 0x15f42c385830816) (w 0x1be153806f058e 0x28aa163c4c713d1 0x177c074440b8686 0x173c48c872881d3)) (q (w 0xb7c3a5445b9396 0x20ac160445d8e52 0x17c434f8a2f0a12 0x15ac39489190e92) (w 0x1c7422e82d70e22 0x1bc52686e908b6 0x1afa160c711045a 0x215448c445d8b72)))) (q (q (q (w 0xb042dc87110e52 0xb06116806f0dd2 0x16e62888311145d 0xb022e2c58b0e51) (w 0x8b437485c5054e 0x9042fb406f80de 0xb062d888aa845b 0x17162b582471135)) (q (w 0x2ad22e9c5510f41 0x16c44e445df8b62 0x17de0cf800c8bdf 0xf1e23183c708c1) (w 0x17f63a5857b0e89 0x2bb43a185870e8d 0x1d142c387408c27 0x1afe3a6874a8cd3))) (q (q (w 0x1cfa3a6c7c70e79 0x5623b2c7470912 0x152a0acc31503f2 0x28a021c5490086) (w 0x7ec2804315876a 0x1be03787328eeb 0x1eae1af848308fd 0x22d23e3c4690b41)) (q (w 0x122c381482b8382 0x23262458874916b 0x14840e086a11175 0x4841b584648d43) (w 0x252c4a7436b8b0e 0x1be157806e9357 0x2144e4c11702cd 0x122c31689d493d3))))) (q (q (q (q (w 0x6141838a109413 0x28f62bf8726860f 0x2ade2c4857b0e55 0x2b4638985890e35) (w 0x2bbe39481c10e89 0x1e9a2e2c5850b89 0x1f4c09b42b98572 0x34c43f47a7859e)) (q (w 0x1bdc2c586f09603 0x1c642c587129627 0x290e2c38a429637 0x3f63b885db01f9) (w 0x1cca58ec91111f5 0x7c448a4b1f8542 0x126c3844b218f3e 0x1dc448c4b238e96))) (q (q (w 0x2c9e2638726964b 0x55c0ae8403019d 0x2ca63b888328807 0x1ca251ecab71479) (w 0x203a595c7450b12 0x28f43a34b2d804e 0x48c3a14a3d956e 0x5c411e4ab78e56)) (q (w 0x2cbe09186de847b 0x2cc607980f50019 0x287634483bb1439 0x2842599c1d90a0d) (w 0xc2c4ba499d933a 0x286e50d872492eb 0x2cd638081190e49 0x2cde43f87cd0e09)))) (q (q (q (w 0x1cea3c5c78b041d 0xfa59cc6fb087a 0xfe04e80a306b2 0x29ba04ec1bb06b9) (w 0x14943cf41bb896a 0xd76095894c86b3 0x1e5a3cfc5251641 0x161c43b47978a52)) (q (w 0x253605e8a6290ef 0x2a024edc56d13b5 0x14a45414a638ad6 0x22be2b688ae94df) (w 0x2a224f7c58313dd 0x16244164a8184be 0xe3e291838e905b 0x1a82415c5871055))) (q (q (w 0x16d43aa46a18b16 0x81e2d382068eab 0x23f21e3c583078d 0x131c2a448fd8b12) (w 0x1ff629387fc9507 0x27ba544c5b515fd 0x15b43df49ef8ada 0x1ef62b687bc8f7f)) (q (w 0xeba572c5b515c9 0xcc449b4aff8776 0xf9e51383e707f2 0x1bc249bc1eb03b5) (w 0x21fa590c6f90b12 0x7ec28d4b3b81b6 0x2cf612c800c8a37 0x2cee37d8b3b0e11))))))) (q (q (q (q (q (q (w 0x1ca259fc5270a01 0x1f0a59dc73b1676 0x15e43a547c38612 0x23ce19a88f29683) (w 0xafa5a1c1cd0439 0xc0c64b45822e 0x6942fd861f0c12 0x2a4410981e504d6)) (q (w 0x17340e087831056 0x14842f885f50c6a 0x90441540038246 0x17ee51c821a8a43) (w 0x1d24304c5850e51 0x21400189188c3f 0x87447a8a308007 0x1b0c5444a31950e))) (q (q (w 0x31413346c38912 0xc045354a398536 0x285c0c34b4785a2 0xb5417e830100a6) (w 0x2d2612d81d314ee 0x29ae5a381cf14d5 0xb3c0de82d70ed9 0x120c3464b4785aa)) (q (w 0x1a36240847d078a 0x1532558c1d71561 0x3cc4a94b4b87ae 0x1c8c2c5872e969b) (w 0x22d645a872e969f 0x1d025a8c4a708f5 0x25825a9c7290b16 0x20c432496184ba)))) (q (q (q (w 0x5e60bc810e90cb 0x27124d4c9a91011 0x30c2a7427b84f6 0x1b3425649c58182) (w 0x18d416f8ae496ab 0x8840d889fc96af 0x144c53a4b59843e 0x74c16a451383a2)) (q (w 0x157e2af8b4a94eb 0x1f0611b87c1030d 0x208a5a5c37108ed 0x2d2c435482387be) (w 0x2d6e06c86f89697 0x2d7619883d910d5 0x152a3dac9eb0f69 0x33a420c84f1082))) (q (q (w 0x290c3a140b98172 0xe341bb49eb8e8e 0x2d7e28f874486ef 0x1b8a5b0c0790db5) (w 0x5160a287fb00f2 0x23825b1c0790dd5 0x21725b2c7cd0cfa 0x250c3994b6781b2)) (q (w 0x2da625d86950c92 0x1e32574cae90e81 0x1ea45474b6b80f2 0x200e54680851006) (w 0x2362564cac90641 0x287425e46158c2a 0x290a03dc3bb00f6 0xe545aa4a1d8cfa))))) (q (q (q (q (w 0x18525aac8a1098e 0x185632186450c66 0x18b61dd862d118d 0xf841304b6d8dca) (w 0x2dc61dc83d096df 0x1e8c348845f097a 0xfcc4a186430c8e 0x164c285836516d2)) (q (w 0xedc5b8450b8b2a 0x1a4422f84bd07d6 0x142c36086c70f46 0x1cca285c36516d2) (w 0x2c415f46c785be 0x17c43e6850b0ba2 0x2ba40918b570d06 0x142e20487330a56))) (q (q (w 0x1cc409186150641 0x1b1c28582b50572 0xad415c848316aa 0x185605e86aa8a17) (w 0x1cca046c08d00bd 0x2b92285c50b0b6e 0x1b1e2f886ab8c6a 0x5861c9839702c1)) (q (w 0x2b962bb84cd0a91 0x1f7c5b8ca430e89 0x21409187810be2 0x152a5b9c1b50e22) (w 0x1a0c26085d10a42 0x48c1b28a430d42 0xa1c41545218e8a 0x1a0c3ef85d10d9e)))) (q (q (q (w 0xd9452180710e3a 0x2dca038c0850246 0x1dc43c046a18906 0x1cc58584bd0d2a) (w 0x133c119823d043e 0xaa40218711030e 0xad415085770a42 0x1b92290c5b1055a)) (q (w 0x1e8c091862d1486 0x5c458584bd0d12 0x1c440388b6c96e7 0x61c11e87c30542) (w 0x14842ae8b730246 0x12c45aa8b5f0d42 0xad415c8483055a 0xaa45b740718a16))) (q (q (w 0x142e15085490a96 0x10b2038c5b500e1 0x1c43a0452195ca 0x6d438840718e96) (w 0x2da64238b688d43 0x1c72574cae90e89 0xa8437d874516ce 0x120c21b8b690e82)) (q (w 0x2da65aa8071089a 0xd9424188851175 0x10dc58487430e8e 0x1c60388b6916aa) (w 0x12ba442c7b902c9 0x22842638395122e 0x245e196897a9143 0x238219fc0f5067d)))))) (q (q (q (q (q (w 0x234006497b8b16 0xacc4a081b502c2 0x24a2046c39702ee 0x2c2c5b287ad151a) (w 0x34c0848107014e 0x1e3c3eb84cd0866 0x7cc3c8808d054e 0xe4c1cb827d0626)) (q (w 0xf841fc84af13da 0x1dfc4278521078a 0x120c2ac857706ee 0x23615a80710272) (w 0x234084c4e31215 0x23603885590aee 0x23209cc58b16c9 0x18543cc408d9152))) (q (q (w 0x86c0374b65884e 0xc4c15981f30f22 0x10c41fc89ed04fa 0x16c402184cf099a) (w 0x2da657284308087 0x1e8c19088e10e5d 0x12f434a86890c92 0xc4c0f981611616)) (q (w 0xfe425789ed05ae 0xa9c0bb8b69078a 0x120c38b8043053e 0x2d942ac884f0aee) (w 0x15dc08482b50efe 0x10e04680710ab2 0x15dc02181091141 0xafa021c0710ab2)))) (q (q (q (w 0x20c2046c58b0246 0x2d94218410982e2 0x133419983f9085a 0x2b5c517839509c6) (w 0x15642bb884f0a16 0x10e03882b50086 0x12ea0b0c77d0e65 0x236c230450b8e2e)) (q (w 0x1a542e88123011a 0x10dc28586890f46 0x27b416b82b50efe 0x1c4021855907fa) (w 0xff44f68ad50906 0x23602180710ab2 0x12ec285caab0d29 0x10dc241872f0f5a))) (q (q (w 0x15641fe89ed05ae 0x236021808d00e2 0x27b4046830715a5 0x1c42ac804307fa) (w 0x10c22480711216 0x2344508070811b 0x1c402184491216 0x1c3443a87468087)) (q (w 0x1d141c3899680e3 0x1df61b2807a811b 0x22fa3d6c25513f9 0x2a9c51a48bf8776) (w 0x264e496899291b7 0x1eb616887ad059d 0x324cbc19d137d 0x287437249bf824e))))) (q (q (q (q (w 0x1b82553c62d02ce 0x1df629187310efa 0x1aea50eca1d02cd 0xf1445b4ad38f0a) (w 0x22de1b288610766 0x10bc21983c511d5 0x67c07a880e91d7 0x25b402c89be96cb)) (q (w 0x22dc3724b6d94ee 0x141421b83bb01a6 0x16bc33187670d96 0x24b44df8992916f) (w 0x13944fe8220925b 0x67421884df004e 0x324c9c5290686 0x283421581d3018e))) (q (q (w 0x139442784df0a86 0x54c17f81870326 0x25bc4c9892d029a 0x21dc3a241538a52) (w 0x13041668993837a 0x151c2a0884f15e2 0x54e2418153078a 0x4441108073154d)) (q (w 0x1eb40e481ff046a 0x67453c84e5030e 0x21ca4dfc529125a 0x26fa439c5290326) (w 0x25bc439818705fe 0x107c2118395072e 0x211c0da8153127e 0x13820a9c4830e52)))) (q (q (q (w 0x26fe2948343033a 0xbfc0c385291491 0x54c4e789bf125a 0x54e25880430e52) (w 0x2c09381db05a5 0x29260c382b1146a 0x41407687af02ad 0x29240c082b3020e)) (q (w 0x10042a184ad072e 0x10bc4528b6d0a42 0x12c40a9872912de 0x29743a241578086) (w 0x12ec344869d0f5f 0x3409582d1037a 0x4ae21b84c1108e 0x2926095812711a1))) (q (q (w 0xecc553c3650e89 0x2d7c2418a4896df 0x1c443b084ba9493 0x29241a1843501a6) (w 0x211c3098157086e 0x10c25881530e52 0x264c16941578906 0x264e26087b10ec3)) (q (w 0x1184524caf70d05 0xaca57bc4830222 0x76c5b9c84f030a 0x24940788af705a6) (w 0x221a5bac711000e 0x10dc3b088470222 0x15044c98b6516ea 0x184c0ab83c50a8e)))))))) (q (q (q (q (q (q (q (w 0x12c40a984c10e52 0x2da20abc4830086 0x3dc2a385430256 0x2db43d888d1059e) (w 0x2143c5412b96be 0x1394159476184da 0x25bc218802d09be 0x1ca45b283430b62)) (q (w 0x14623c5c06f0086 0x1e2c2a3854116e6 0x10c3948b6500de 0xb440de87ae8f17) (w 0x1e8c34e8b710222 0x1e2c21b84bb0d12 0x184c0ab806f0256 0x1304394884716be))) (q (q (w 0x120c02184b102a6 0x2145a3877c8257 0x1aec16a880704da 0x213c2a18625036e) (w 0x1ca4388884716be 0x1d1a0abc4830086 0x6f42a88a5d123a 0x1a2434e82d50a9a)) (q (w 0xcd45b7478b8976 0x3dc02f843500e6 0x1e2c12f8785058a 0x12ec344866105ae) (w 0xf14553889280bf 0x17e2608b5f00be 0x17c2d8842312a1 0x184c0ab8437089a)))) (q (q (q (w 0x5540a6884706ee 0x61c4ad84e502a2 0x1ca409582ff05f6 0x54c24180430962) (w 0x2143cd877c80bf 0xd5c0d980d304da 0x151c4528905086a 0x65c26f85b10d76)) (q (w 0x1c4402f80070686 0xbfc0a8818709ca 0xb5c0a682fb02aa 0x10c24187290256) (w 0x17e0a984b1108e 0x2102095cb6516d9 0xac451a81558a8a 0x1e140e7818702af))) (q (q (w 0x1ec446882cf05a2 0xb3a1abc729139e 0xf140788af702aa 0x1c441ab88a5124a) (w 0x556394812b0e52 0xd5e25e879d0ef9 0x1541c781b30dcd 0x55c16a4055837a)) (q (w 0x15439941578016 0x211c569818702ae 0xbfc16b8711139e 0x15617f89cf12b2) (w 0x61c4cf84e509b9 0x54402a80070686 0xe4c0aa814d05fe 0x15639489cf072e))))) (q (q (q (q (w 0x2b4a0a6c35d030d 0x2bdc35d41518f62 0xb421883c50a8a 0xd0c5b284e11082) (w 0x5340a887110e52 0x1542d8806f0582 0x2a7202ac729139e 0x1c7437d815581b2)) (q (w 0x12ec34a877102af 0xa2437a41b38e22 0x10dc42381b286ef 0x96c4af41b3889a) (w 0x12b439480550366 0x120c0a9805f0d9a 0x1d0430984b10086 0x17e15786f080ab))) (q (q (w 0x1eb40a387c311cd 0x2a720a9c2f7055a 0x1dc4330821306ee 0x12f434a86890c32) (w 0x2c240d9c085116e 0x95420181711616 0x234416781bd009e 0x2d7c3d8815105a2)) (q (w 0x13e38882af05ee 0xb4458581bd0365 0x2d7c241814702e2 0x29245b8415185ee) (w 0x44449b82d08367 0x2c240a883290366 0xbdc241804f000e 0xbdc0a9812b0e22)))) (q (q (q (w 0x10c02a87410e52 0x27e2027c6130962 0x156190822305ae 0x4ae1fc84011549) (w 0x10044b7884f0565 0x75c598415187f2 0x13e5aa804e82a7 0x1ca20d9c93f12c9)) (q (w 0x1ee454e40438086 0x1c0c2f6873086ef 0x12b6450804e8807 0x1bda02ac0550649) (w 0x1c62258c6f90b0e 0xff40a844dd934a 0x21241ab872e82a3 0x29c13687171616))) (q (q (w 0x213c21b8625036e 0x6de0bb87110ab2 0xc041c983971606 0x5444f684af05ae) (w 0x13c2ac80430906 0x2c544f64357836a 0x213c155852107f2 0x15640218357089a)) (q (w 0x21cc0db4357809e 0xe5c0c3884f0846 0xb5c17e83010726 0x120c0a889ed095e) (w 0x7dc4fc41518ab2 0x61c18081c9145e 0x1134155806f109e 0x10c1ab85b102a2)))))) (q (q (q (q (q (w 0x546256804f0ab2 0xfe45b48aa301ed 0x29cc49089d313da 0x24fc42782a9055e) (w 0x54417c8a95072a 0x54602785590086 0x242c2ac84ab0365 0x29da0a8c04f02a2)) (q (w 0x61a0d9c96d00b2 0xc044ad41b7853e 0x2d9400681b306af 0x10c2ac8aa507c2) (w 0x1d7a021c04f02a2 0x12f2027c3a9073a 0x1dc43448167074a 0x13c23186830f46))) (q (q (w 0x28a4079800c809f 0x90440641518536 0x61a1c9c19b0536 0x1a043bc43979416) (w 0x5921cec5b711a6 0x6c40c343a98ee2 0x12ae5ac871087fb 0x213a256c21d0e21)) (q (w 0x17b438045218ab6 0x2a5a2a2c7250e4e 0x253a2f6c1650f9a 0x27f2312c2f90552) (w 0x1bc615686250552 0x164a3afc07902d1 0x1df62d485a505d2 0xec23c5c5a510a9)))) (q (q (q (w 0x110432b479b91e6 0x9fc159479d887e 0x824126828a84ff 0x250c192816505ca) (w 0x19243b886310642 0x12f2126c0d90b4a 0x57a3d7c3b7090e 0x3542e347b983fa)) (q (w 0x12e02585c6900f 0x29c2165c2590595 0x7ac1fe4841825e 0x211e571816887fb) (w 0x3e6003800b01f1 0x2bc00d80490b8d 0x2a740b38211041e 0x6e042874f0eba))) (q (q (w 0x35408080ad02c9 0x2b60058a588093 0x1e52107c77102d1 0x1f741d8475d810a) (w 0x2bac0f987c68fbb 0x10623e3c5b10a22 0x209a450c3c50cda 0x21c38748b78116)) (q (w 0x96405d82d491a7 0x254629484e0920b 0x117a165c2ff0595 0x66c270495f8fbe) (w 0x264e09884b692cb 0x16c403980850955 0x91c08b87be8957 0xa3c3db841a933f))))) (q (q (q (q (w 0x9f42cf47b7866a 0x7e405349a58aca 0x19f423249fd83e6 0x213c0f681868cfb) (w 0x282c4a74a2984fa 0x296612387289493 0x29c61d787e7118d 0x275c1af81110f29)) (q (w 0x19f43c0479588ee 0x17b4392467d8246 0x10f434645ed966e 0x2a5e0ea8054952b) (w 0x2362569c4c716bd 0x8dc10f44918922 0x10540b24ae38b62 0x16c414a8352882b))) (q (q (w 0x11941b5810a95ef 0xcdc3ef848f091a 0x1a1c36788610672 0x9dc2a6410b86ca) (w 0x7343ba42778502 0xf2408542818b62 0xe9c20e410b8afa 0x259a0b5c46502d6)) (q (w 0x2a5c38843378232 0xce618e8717100a 0xdae04480390149 0x12ea1d3c4ed0b5d) (w 0x9c087448d8912 0xe405380a50292 0xd9428f88be821f 0x123e50d85448293)))) (q (q (q (w 0x27e2276c4cd0aed 0x1a1e0e482f50466 0x15da015c02b0689 0xac5ac427f84fe) (w 0x15c449d402b86a2 0x201606282648eeb 0x21860ea852700a9 0x27e60c285651421)) (q (w 0xe9a50dc6650ef1 0xe9e28f858706ca 0xfe423780c307c9 0x10e421d865687cb) (w 0x29c603c8a70952f 0x1ea59bc3fd0651 0x16143b1407b8a46 0x794137881096ab))) (q (q (w 0x12408081a70022 0x20460b48103064a 0xef61de83bf0c41 0x17021dfc4c70bdd) (w 0xeca175c2eb05da 0xd9453842ed91e6 0x1b9c3a28b0b16be 0x2da6150871691e7)) (q (w 0x28345b8c1f3030d 0x14a4506c27d0436 0x26a25b9c1d30336 0x1c294822100a6) (w 0x74e0cd81d316e6 0x132429489f10fdd 0xa940c381c9101e 0x74c12c800d049e))))))) (q (q (q (q (q (q (w 0x1d4446349a98336 0x270437381110672 0x26a429387fd141a 0x1ccc15281870392) (w 0x964127800d0542 0x74e3e481d30336 0xc8219cc8110641 0xb5c08887538ea6)) (q (w 0xa5c06982cd05aa 0x1c5c4ad81c903a6 0x13ba0e9c2a10e66 0x22ec38047fd9096) (w 0x48c39448118e0a 0x91c44e484b8e82 0x2a7c19b489d8ad6 0x298c30889429353))) (q (q (w 0x10741f583d28c23 0xeac20d43d38836 0xafc16c85c0883b 0x9144518163158a) (w 0xc7438b86030ba2 0xa3415b8320848b 0xa3618e8717034a 0x289a15bc38b0c9d)) (q (w 0xb6600581310d7a 0x149c10e81a90ee5 0x1a4425e41a983aa 0x75411c89d08717) (w 0x193e04283b28b83 0x1d243b9c5830e81 0x2360468740941b 0x24c43e5890b026d)))) (q (q (q (w 0x294c20c4a9f9292 0x294e368866f0ece 0x2a5a5b9c5690e91 0x14742d94b758b8e) (w 0x1461c8805096ef 0x1d021c8c3fb07d1 0x193a1fdc745143a 0x165a3f3ca9d0fce)) (q (w 0x165e2d881d90c72 0x280a5bcc24f12b1 0xb425bdc4c90b62 0x18c04f89fd00a6) (w 0x1a4425e83b51616 0x5dc50c86790c8e 0x2745bd84b5163e 0x136c1ae81cf000e))) (q (q (w 0x18e5b485b10992 0x1cd204ec679163d 0x1dee0e781330ef6 0x1d3c3bd84ab11ed) (w 0x2da4031809d0c86 0xd7414a82a70542 0x18e127825b16f2 0x2762d88a650085)) (q (w 0x1b342a4846711a9 0xd762c9874a849f 0x1c32207c40f0761 0x1e02366c72b1392) (w 0x21404645f98bf2 0x23a046c74b0e12 0x1e8c3a78119082a 0x10562c68678811f))))) (q (q (q (q (w 0x96c4b6827d0635 0x1d3c42c85ed0222 0x1c0c06d84150c86 0x15b438b86ff0dda) (w 0x10562c6845516e6 0x1cca047c08f0c85 0x1c42047c08f10e2 0x16b452e470d8eba)) (q (w 0x130453b81bd0b52 0x115412d84090da6 0x1d145b9896d024e 0x203c06983a90d4a) (w 0x444093800d033e 0xbfc54d896d0366 0x29ec52f43a996e6 0x10523aec5290f92))) (q (q (w 0x1c7404783a9054e 0x14a4387408f8ada 0x21403c87110dba 0x1e436e43a980e6) (w 0x6ac4058186882b 0x23c4ad889e8ef7 0x37420d408f8e52 0x72447348d5887a)) (q (w 0x2dcc36a48f7843a 0x27f62ac899c8dab 0x2a22183c565060d 0x1f3c15f88e10a66) (w 0x48c2f886350fbe 0x203a299c4890f02 0x2cb2017c031005e 0x7b44a648e18052)))) (q (q (q (w 0x7b43bd4a5f920a 0x12442f8477b9086 0x1c0c397873702ce 0x124638b8af90642) (w 0x216a532c94d0019 0x241405f8a5f09f2 0x1dec4b644f98016 0x27123bdc25b0536)) (q (w 0x13e414d877b09a6 0x61450744f984b6 0x14a40ce8352941f 0xcfe49f833e94bf) (w 0x2be6197856315bd 0x275a596c30112b1 0x2b2a4ebc32f07aa 0xcfc1994acb8472))) (q (q (w 0x16062c08744867f 0x7b44ac4b698e92 0x1d3c5504b79853e 0x2a862d183210c86) (w 0xb5c55082a10e61 0x2de442181110e22 0x2d243094aa196d2 0x29ba5a4cb690266)) (q (w 0x2dee09881270eba 0x66450b8b710431 0x2d245bd800d11c2 0x2a8414f8b690592) (w 0x8660e489588333 0x2da455081991086 0xa7c10c4199853e 0x8665b4819914ee)))))) (q (q (q (q (q (w 0x190c09788710e0d 0x28bc3a787470c26 0x4445b4873110b2 0x3bc39c82a10df2) (w 0x6cc4b68a6501ea 0x179c0b3473996d2 0x4440de85ab010a 0x1ce4407818912da)) (q (w 0x1c4428c8a7703e2 0x6665b481990432 0x1cba10cc1b314c9 0x184c17c85a30ea6) (w 0x4cc00645e785ae 0x179e08885e70e73 0x190c19082a10e6d 0x1cf437e88590e9e))) (q (q (w 0x6642bd85a3165a 0x179c07a80ef05ae 0x210c50589050222 0x6642c38b6914ee) (w 0x19e439b45e781a6 0x1d3c32182a10b46 0x1cf437e812f10b2 0x3d40cc857b0c26)) (q (w 0x2d620ccc11101de 0x29cc5174215842a 0xb240cc829f054a 0x26820ccc5e716d2) (w 0x66440586bb042a 0xa645b4800711c2 0x2de410c41998bce 0x6665b485e70332)))) (q (q (q (w 0x184c09981310bed 0x2da40cc877b101e 0x29dc5058b14842b 0x76c0f88a2e8bcf) (w 0x8542f380590592 0x6643bd880f0356 0x66c407421596d2 0x66610a8b690332)) (q (w 0x85639185890e61 0x114008813f0009 0x12408181010576 0x1dc42f2832102d2) (w 0x214c20c86730c92 0x2b3c06d85a90b46 0x1dfc22a8a3d16d2 0xf743cc40118332))) (q (q (w 0x854008873b0207 0x2c843bf8a3d16d2 0x138c3e540118332 0x256c3f28869027f) (w 0xa8400884370ab2 0x6643bf8a3d16d2 0x149c5584011854e 0xaee2ac85488333)) (q (w 0x208a164c525140d 0x27412745e7896a 0x17de2da8922849f 0x265a39ec5b71285) (w 0x148c48d47538a52 0x12362da848c9047 0x2352327c5230c9d 0x16d436148d58ada))))) (q (q (q (q (w 0x23862c38a5c8d87 0x247233ec58b0cf9 0x2d7c5b749058b6a 0x43e0b6810e9237) (w 0x200a2dbc5b70c21 0x16142994611827a 0x13e2d3804e8a67 0x42a00dc5230035)) (q (w 0x1c5c191410b8a3e 0x5a43a78643063a 0x754293821c8647 0x200e28f88e08b0b) (w 0x28c2470c4b513ad 0x15a4085491d8016 0x248e22681ba8217 0x23924a1cb110e35))) (q (q (w 0x1ed2179c2f505e6 0x21a4473496d927e 0x265e2fe8b690ab2 0xb3c41783e50a99) (w 0x10245b4855905f2 0x119c54a49a18bfa 0x1534590846f08da 0x16a42d18559055e)) (q (w 0x4456880e716d2 0x265c4d085fd0efe 0xe5450982d2932f 0xf962cf8a2f07ca) (w 0x2da42ac884f1606 0x268659584090bfa 0x26824ebc13314e9 0x44440a4a07886e)))) (q (q (q (w 0x39c33988530c92 0x205638e85a31042 0x1c5404287bb1041 0x1eee2948711102a) (w 0xccc2cf8395145d 0x156427284e31606 0x156420483e4902b 0xf965b485fd1656)) (q (w 0x2c0c0d582b10ac1 0xfdc3dd881507ca 0x2da41e28a071342 0x265c20485fd0022) (w 0x17f45b487991656 0xfde581859e87cb 0x1c122b0c2231581 0x17f22c3c7070b0e))) (q (q (w 0x2da41f2873b0206 0x2d0c38841038cd2 0x1dfa3ddc073010a 0xca2008c01104b6) (w 0x15324cbc233104e 0x156c57249a18c2a 0x1cbc45a8402940f 0x90c4c085928807)) (q (w 0xedc21f801705c2 0x16d437b87050e32 0x28743834243869a 0x12ec12186ab05c2) (w 0x1a244f585b5097a 0x17c43a787df0f9e 0x14ac2018a8f0542 0x1514121ca8d1432)))))))))) (q (q (q (q (q (w 0x10345ad871a8a8b 0x8ec47b48b590ea 0x17b437187110e5e 0x21403f8083049a) (w 0x1e3406c8b6b00e6 0x1dc445a86f70e32 0x12ec34487a30d2a 0x21d43aa8730849b)) (q (w 0x1d9c12682a10dd2 0x12d42d8852b15da 0x93625d86890f46 0xf140fd8277030d) (w 0x22cc0a18711031e 0x21403c86e508c2 0x21d408c807100e6 0x1a543b885b113aa))) (q (q (w 0x293a038c6890f46 0x1d0c397814305ae 0x12d4150801100e2 0x4634a8649013a) (w 0x17b4190882f0e5d 0x1c640a180d905ae 0x4445a87430dee 0x192404e84b5049a)) (q (w 0x1a243d186950ee2 0x20c30640118976 0x13a43c681e3010a 0x2a9426086ff1006) (w 0x47409083c50a92 0x290c40888bb1126 0x1bb4382858706ca 0x1dc425a80110e0e)))) (q (q (q (w 0x1a2434e87a30d2a 0x13a008cb5f0976 0x13ca038c5ab0232 0x2aec1998187039a) (w 0x15742d88973098e 0x9ec0c341e38ab6 0x1f6447881f714fa 0x340c981d7102e)) (q (w 0x10942a589bf12a2 0x27454184c707c2 0x148c38881e30b62 0x1b1423041e396be) (w 0x19043558644849b 0x1b1c3c0427785be 0x36438c44e985be 0x5640ad45878dee))) (q (q (w 0x12d4309854482b3 0x5bc3e14545863a 0x279c34382b28c1b 0x96c16081870b62) (w 0x24ec343827e8c83 0x108c21285490ae2 0x16c416081870c82 0xf40bc464184b6)) (q (w 0x53420288d3007b 0x136415787850856 0x11342d8891100de 0x15242b882c1030e) (w 0x34401e41798c82 0x1e14343814d11a6 0x11340c38179084e 0x261c2d882c11222))))) (q (q (q (w 0xa2a01ec64100de 0x90454e85f30b96 0x16c4270818901b2 0x53603280a081a3) (w 0xeec46486dd0dfe 0xefc37a871b076a 0x8441098223037a 0x17d43ef85cd0cc6)) (q (w 0x2bd20bcc7190be2 0x59c37f811105fe 0x1c641d4817913aa 0x78c04e84b501a2) (w 0x16c4270818904b6 0x7bc4be82d081a3 0x25f40af417985fe 0x1bb20bcc2ff02f2))) (q (q (w 0x1b620bcc17913aa 0x2bfc37683b5029a 0x1be41b288c9075e 0x84c11181bd077e) (w 0x1f7c2e686630422 0x2140bc85f10bea 0x1c04e80d10dee 0x97c4c380cf13e2)) (w 0x6240cb81870046 0x1c442d8834309c2 0x78c01e89bf00de 0x23896a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4206339583997645340719),(2,27202970889757340920266758),(8,40546383076396965412283215558344409176),(11,68723436568605),(13,227076599054383),(16,515043509127709532471063355532),(17,73450582474330966035169459),(18,13355909257),(21,589325050821657887174663987366),(23,1094484123408851079),(31,435805674616520401644369838214),(33,133605495619799),(35,123624987976077015267860498),(36,1288183430961635347),(37,1842013481092661254),(39,549500183609303066),(40,111611974221965),(42,96722847061618768718331969),(47,106115354804248),(49,9298163418683137220747),(52,76472122120488911333630093),(55,14966702233),(56,61029070102557),(61,576511334804742161),(62,193528878596176),(64,4722861929412298465339),(70,1135035763588825135),(71,7084112739684938604602),(78,133605629862103),(85,106114617417873),(86,1071953480082743435),(90,8117414157133615882380),(92,954879131560116373),(116,118477903405421912725274630),(124,117657945956491),(126,130869503854043088608698382),(129,15704932475),(132,869298093920854161),(133,4722929496052166516823),(135,534852967607865303783185719431),(137,224852074258438),(138,1841985993033531402),(149,1094496219781619895),(156,414381199000559638),(157,3383607),(159,139103859089627),(161,139104530170044),(162,539785383180847913409060495382),(164,576519582350270481),(168,7932924208295196278922),(169,8670938089180433309847),(170,157233854144537),(171,157242377830447),(172,5111711971772808855189187672096916),(176,105563585749051),(181,57496048109920639436951885544996159510),(191,222104838832168),(199,8781474434036165386382),(200,8781442908838773792903),(202,11342766134),(204,1058470171944280203),(212,1058448728514699406),(214,109962371203209),(215,1071984816164249742),(217,1094478076094898315),(218,1818799),(219,12282331304),(221,1094495120471548039),(233,12550856879),(238,71939831077705953421156518),(241,133605629812847),(244,63140926257734657715710472770380505160),(259,86744523027300971893350426),(260,130845172359183),(263,29058318350),(266,1053947878404218944),(268,8965964399369407094918),(278,98412129607727),(283,106114953126063),(286,106114483200145),(289,41875611072180367951178672738950144014),(290,166077403401581804119728164995039771049990),(293,4317051569788667977746),(294,4501419935184130883598),(295,1099011914909606109),(296,1139544312159592629),(307,8929061901822569136274),(310,105562780344367),(312,63140926257734657641932503675132543048),(313,15200639567282351521812),(315,8965680619808405020720),(316,1099011915513610422),(317,139102986346675),(319,8560262133286075433112),(320,8670987650767506497709),(326,6491138631658601492537318637396009),(347,7564079388915934544008),(348,138553096355963),(349,139104530219218),(352,15168430249),(355,8966189605741202292871),(356,133606435258534),(357,6899906537418346700947),(364,8634076146022420430995),(371,134702188298408),(373,1747465378990456861),(374,827011049595584409792327901198),(377,12953559227),(386,11544101017),(387,139103925969077),(391,1139544311152943261),(394,6493974569610265067601),(395,1135012671898730652),(396,549504033107746864),(397,76169411027718040785748122),(399,4612095889978306289712),(401,292766964349321230),(405,138548934615101),(411,1288079524898250777),(412,6491079259500535909039777599635466),(415,8191322759208849825927),(425,130857051955366),(426,38689980055634130378473494),(427,139100906021047),(428,133606435012778),(429,130856447975590),(430,114857250598930751509200956),(432,139103992987762),(437,62870636662092568835793031),(443,531454995753910294),(450,73148682903179255057121453),(451,14631010331),(453,235853834846288),(455,4722659249833927589905),(456,1103514964244193426),(457,3712114281821446722184918069633050),(459,102815881314472),(460,13356465085861937504303),(462,309521886412770371099054055453),(467,4722897967006484226090),(478,213310893596689),(479,8966176088345451774090),(480,1712272),(481,1067475719515660461),(483,104576326562183575138156550),(488,34457559077345613054541842),(489,6937420967582946143707958096347154),(498,128654806835287),(499,599233709365912283561411625098),(506,864795044787617948),(507,1139544860908806312),(509,1053962165746352142),(510,12081045675),(511,4722659247085215490062),(513,8634058116778422697998),(517,1058473470210654343),(518,576510785988304918),(519,100949696758355972078567438),(522,100065222246415),(526,103367511508600132879958031),(547,119311441690777),(549,1071957328440713386),(551,14564294809),(557,56219552149119477031116847),(558,549504033107746876),(582,193522435842136),(583,8634058113479887765518),(584,5111768924872855162096402393415694),(590,37480131907821365445066780),(597,1004405533321773071),(598,1071953479747092526),(600,1053962169773678616),(601,8966117539351138853014),(622,1053962171786944566),(628,8965680619808405020686),(630,134155654070471),(632,1139544312159944886),(633,1071985919098724522),(635,15906463915),(636,1094506113641406611),(642,576527830431948822),(645,23689961532),(649,1058458625931436205),(652,8633923006042299809964),(653,76171108353383043224281258),(656,133605160034473),(665,4612203982416341590030),(668,7545972485668694524207276902482002),(674,343045005903313971489617301491013009506318),(683,8276139231400154659469378485387314),(687,1139544310817661106),(688,1071952929722081295),(691,134706416558269),(704,15704481907),(706,1058448728581857422),(707,981884784526180375),(715,9298217483321826828427),(727,1909596618937516142),(731,4612203968122623287318),(732,1139544312159510685),(733,213856219643910),(734,71939720181062681064751242),(735,216055242899462),(736,1058448728514699409),(737,34456525915544702910005266),(738,38689869474234035106930714),(739,224851335921670),(740,224853617901608),(741,3449143),(742,3481903),(743,3514655),(744,3547451),(745,9039467613147485446204),(747,3350797),(748,3481873),(749,3547409),(750,3350805),(751,1017936125694886031),(752,3449113),(753,3514649),(754,3547417),(755,990912328974688403),(756,3318043),(757,1425423),(758,1288149352678916118),(759,8670987650769452613770),(763,193522435817501),(764,38690127764707353997828110),(765,71939720181063231424790694),(766,16913350779),(767,37478951172067865624117276),(768,216059672625224),(769,1945625415956480110),(770,1139516821147631770),(771,3186983),(772,12483256435),(773,3186987),(774,869290946961055897),(775,3350827),(776,8043343424918617710621),(777,138554170359931),(778,12483715223),(780,3547439),(782,3350833),(783,16241868923),(784,213310893555784),(785,157236001693713),(786,9335142478522279706794),(787,3187043),(788,1589835543339221014),(790,70374918406161),(792,3547447),(793,3383611),(794,3416379),(796,1071985919098314891),(798,58829979230222),(799,3350845),(804,3547457),(805,3187015),(806,126035018114760275527311386),(807,183623408468015),(808,222656742391880),(809,562985691509047338),(810,563014831990071384),(811,224306009833544),(812,563014831990071376),(814,1837515931799576582),(816,3383631),(817,3481935),(818,3514703),(820,15705260155),(822,3383639),(823,3449175),(824,3514711),(827,3283907800872843280408),(828,1441290429693689921),(829,2842945),(830,409872651033993230),(832,3514715),(834,999917328870596743),(835,1071962826737049773),(838,4503237210804313894915800862220310),(839,37177678979385637403508761),(840,3514721),(841,15385134029617613914138),(843,238050374803478),(846,3383659),(847,3416427),(848,1818670),(851,316949526648482626907777875994),(854,1441222253865295901),(855,3416435),(856,3449203),(860,139101979648157),(861,8633918497494601515146),(862,1053958323832209555),(863,16913219707),(865,563013731203350588),(869,4722915986902753181776),(870,10552672619533012271118),(871,1873567821918552174),(872,1891582220428034158),(873,8966135553199758000274),(874,599201669141852719513258737686),(875,495439944442134542),(884,14967038042),(887,117659959230487),(888,9335142478522279706799),(901,38690127764707353997975578),(902,783686813268623386),(903,8781492448434943303822),(907,1572993),(911,8781713157805120503947),(918,963875885588340800),(922,8707921671313585160331),(924,986391133134405766),(926,175930249584699),(934,1135024766056366199),(935,3383583),(936,2629919),(937,96768768483463),(938,68725382848541),(939,238052857880624),(940,19260776496),(941,133606435258566),(942,539798381162802851700182057115),(943,19193315345),(944,7084198303127103160346),(945,1860057023036440686),(946,1135035763588415581),(947,4722915986902753181784),(948,4722915986902753149008),(949,100617260703894),(950,316945897915443724627797688334),(951,71334740879529738610278540),(952,3547423),(953,14630740083),(954,9039976577086023647400),(955,14631010397),(956,1927611017446998126),(957,1094477526070411414),(958,114852565085400332491038749),(959,128657491705979),(960,157236270161934),(961,11142315338119512449038),(962,1094477525801844870),(963,1094495120404332698),(964,1062978716488294539),(965,157787905073212),(966,157233853964302),(967,102266796662930),(968,139104596893867),(969,316949524692902574562702868506),(970,5131999341600316024675479472095246),(971,127558516924591),(972,139104530088114),(973,827011049595584409792730554382),(974,224306345377817),(975,133606435012781),(976,4612235521359776063548),(977,3383643),(978,13023950805777125031962),(979,8043627195683594010770),(980,2580767),(981,986403777450582091),(982,8965964399368870363290),(983,193522637168717),(984,102814874558598),(985,3099395317540793450536),(986,8966104026902922166476),(987,60148413353793796551622678),(988,71636972226331059042861204),(989,1071985915743019023),(990,396364600662482970),(991,47832447205402),(992,71938207521027039251513483),(994,1139516820342284448),(995,9335110969819709972653),(996,100617260753046),(997,139103053766856),(998,157236270161942),(999,3416445),(1000,114852675792886374056296508),(1001,103366643826827),(1002,1094495120403939478),(1003,139104530219186),(1004,133606502391978),(1005,1071957328440713358),(1006,1589831146970595342),(1007,3416411),(1008,133606435078322),(1009,3320675157441081655311),(1010,139104530268376),(1011,495436645638987798),(1012,495439944173699086),(1013,495439944173666318),(1014,127556637876399),(1015,100617059385486),(1016,1134992872366907451),(1017,38690127764707352253005872),(1018,576496489652731918),(1019,66196252509633430609363084),(1020,8781492448984833335435),(1021,4722915986902752608270),(1022,316949526648482652748918636586),(1023,15704899695),(1024,1071985917487980717),(1025,1630361895557619754),(1026,1089987120515678387),(1027,1841985993033465862),(1028,6936818045460759527558),(1029,12550840474),(1030,38690127525989083808940058),(1031,1094477526070509718),(1033,91277958146518317667762190),(1034,1139544312025612475),(1036,1071952929722843179),(1037,139102985822269),(1038,9335052420824927125704),(1039,102816619585650),(1040,1540279456911474743),(1041,183623811121199),(1042,3481963),(1043,1071960626908471438),(1044,11585073225236054728730),(1045,11585037213481465954351),(1046,38689980141187678482087983),(1048,869298093920878737),(1049,157236001628185),(1050,193519952724033),(1051,7084252354570109820987),(1052,999917328870465671),(1053,8191349782456284315798),(1054,7084401006900703273116),(1055,100615380688935),(1056,8080516178031825715357),(1057,1094477526070542490),(1058,869297544030929050),(1059,4058499894839557144590),(1060,414379548592275504),(1061,14631256091),(1062,1585334694974251033),(1063,16376332457),(1064,999917328870744214),(1065,4538295406734017249302),(1066,157788509052988),(1067,999919527894032538),(1068,157236001456153),(1069,1094498968359362743),(1070,481935743770910742),(1071,316949526648482644502111731738),(1072,11806974655902627397697),(1073,4612217503662664728650),(1074,3357685765020355543055),(1075,10588980570453130428442),(1076,139104597278893),(1077,8634076146574324023500),(1078,531454995955105806),(1079,130304812941480),(1080,175930249584669),(1081,13288988841),(1083,3948044635120968810538),(1084,576509136183967766),(1085,576509136183967758),(1086,70374649970705),(1087,157234122432534),(1088,7933050323380293140618),(1089,1558314196654440474),(1090,531454995149832214),(1091,38690127647603318124593178),(1092,576527830431948826),(1093,9335124487216131956941),(1094,1139544311555645623),(1095,4353949547791886008342),(1096,4353827965996921700366),(1097,38690127647603318124593226),(1098,133605831123154),(1099,1139544861848600780),(1100,19194404886),(1101,316949526648482626907777941530),(1102,316949526537802161915496316954),(1103,12214788183),(1104,15237960929282557141014),(1105,38690127764707351581835286),(1106,999917878962176135),(1107,157236001693722),(1108,1925342),(1109,15973761193),(1110,133605830877365),(1111,170430141227058),(1112,1071984269831381206),(1113,139104530301148),(1115,71938059924555350315974790),(1116,133604757135541),(1117,1558296054712582203),(1118,4722861929411560161294),(1119,576521231617572881),(1120,134156727763125),(1121,8670969634171383144587),(1122,869297544366366874),(1123,19193348113),(1124,190222692999197),(1125,1842129483595890698),(1126,1842040971433844776),(1127,3210111812980367835146),(1128,1094478076094660755),(1129,8781492448434943303819),(1130,1540278906014588953),(1131,1071953480082833547),(1132,8458366497383761163934009743867930),(1133,67103352950441142543343768),(1134,999917328870326407),(1135,4722915986902752641046),(1136,1139531116678127770),(1137,238056952037441),(1138,12953485484),(1139,1581228),(1140,4501419935184130883606),(1141,36890458415865360346342285857515978766),(1142,7707632599821125204926016757661747),(1143,1139544860908806301),(1145,128652524871706),(1146,8781442908838840983698),(1148,12684984488),(1149,1139539363350806728),(1150,68625898522088102642450012936014880810),(1151,1139540462795325640),(1152,999917878961135639),(1153,4612217503660919709744),(1154,4612235521359776251964),(1155,1765458337761648646),(1156,378344154972962831),(1157,139103053611165),(1158,1139540461520126109),(1159,73148203422957272563351750),(1160,130857052070089),(1161,8966135553747701547142),(1162,133606502392010),(1163,121510666248348),(1164,157236270161967),(1165,1504330924509675534),(1166,73451025178174335816687755),(1167,8670960626972128403595),(1168,1139516821147566234),(1169,1094495120403931271),(1170,999917878961684615),(1171,8929066404872709161106),(1172,576511335207223318),(1173,1396214298694836246),(1174,8965964399368870273158),(1175,986406529988247702),(1176,1139539910891774106),(1177,8929224050653963935945),(1178,999920078253408331),(1179,1053939631262097546),(1180,121510733349021),(1181,8781695138456325701800),(1182,122060220735638),(1183,14564384972),(1184,999917878961954951),(1185,1135035761172635702),(1186,8966117539901095518355),(1187,70126036465887687812391086),(1188,1139539913106481325),(1189,139102986395829),(1190,103366643605651),(1191,8929070911221921120426),(1193,842273746773524627),(1194,842273747780214938),(1195,1139539913106366621),(1196,12282396844),(1197,1499308),(1198,1139531665762648237),(1199,15385134047211947704394),(1200,1094498968963309715),(1201,133606435135689),(1202,1071980969417171119),(1203,157233853972505),(1204,1139544311086129367),(1205,8781708636061403816090),(1206,1094495120404414668),(1207,133604757168309),(1208,53199119357155448965939336),(1210,1139544861915488429),(1211,1842129483596013582),(1212,8191340768109532520602),(1213,1558296054712647739),(1215,157236001693710),(1217,4317051572538923614260),(1218,8966117537701804040339),(1219,133605831139541),(1220,1094477525197996179),(1221,1135026962529230864),(1222,1099011913835520147),(1223,1071984267952054407),(1224,12618090910408166268950),(1225,1004420377198420115),(1226,531454995955130382),(1227,8781519470032707649678),(1228,102264849514550),(1229,819746951604134034),(1230,1139544861848338609),(1231,517961789863288861),(1232,1099011913835561111),(1233,6973711533054328791094),(1234,16980345013),(1235,128655075172406),(1236,4612095891077146583065),(1237,76473487305652255388516522),(1238,1058448728716075162),(1239,224854087524358),(1240,175930249584693),(1241,1747432393037717551),(1242,222657211752454),(1243,1441222253865295925),(1244,1819489987075645487),(1245,102816485294234),(1246,76473561169208987493032109),(1247,124259243778183),(1248,1058449279075868826),(1249,133606435135701),(1250,133605830647955),(1251,999920078253801619),(1252,157234122432526),(1253,1927607718643613761),(1254,139102986313901),(1255,133605830910133),(1256,96768768688297),(1257,103366643761299),(1258,157236269916174),(1259,986391134678147211),(1260,1103514961828012178),(1261,170430141227046),(1262,9298023808193931911324),(1263,98416425255046),(1264,8966135548799832473746),(1265,1094498968963571890),(1266,73450582456316567458594962),(1268,157234122579997),(1270,9335151499467107565724),(1271,111829918476942290041921591),(1273,12483526683),(1274,133605897912431),(1275,8818534579561804955823),(1276,139103925928117),(1277,133055739748507),(1278,1139544312092524721),(1279,824256600088977543),(1280,102816283992218),(1281,1071980970490773638),(1282,1094505567106941094),(1283,1094493471002738887),(1284,576510785451433998),(1285,12550840490),(1286,16242131067),(1287,9335142475223409205418),(1288,1139544861848338604),(1289,130307833036971),(1290,8781492448434943377550),(1292,138553096110173),(1293,1508776252101541998),(1295,1504261105521393734),(1296,12322920496026970882062),(1297,810745251451175057),(1298,70728802072555694746058768),(1299,8634076146023963771018),(1300,134154915651755),(1301,129208187142310),(1302,8929070911221920907410),(1303,139104530301116),(1305,1071985916481233065),(1306,67103352950441142543122578),(1307,8670969634721742692491),(1308,8929174493463661822102),(1309,1071985366658310313),(1310,138554170097787),(1311,27716173838),(1312,15237587128865694507095),(1313,1558304301117038618),(1314,8191345281055680061597),(1315,73146875099735434166681735),(1316,1089974476467519658),(1317,15772401839),(1318,1425519),(1319,21475369020),(1320,4612235521359776063517),(1321,36890519112058837416565322393538191382),(1322,138548129792081),(1323,85771571306524),(1324,102262299353139),(1325,12765696396991528583194),(1327,124258304254087),(1328,8781442908838572515472),(1329,1396179110363324438),(1331,1139541010403442861),(1332,8781496958631842013357),(1333,9334894775043940892811),(1334,1058449279075877039),(1335,102816082657450),(1336,495439944442134545),(1337,130304208887976),(1339,1094478076094898346),(1340,1044953322795352199),(1341,8781492450084345192587),(1342,9298230999068712509610),(1343,71939166783244619765596315),(1344,9003105611335123452051),(1345,134156727967954),(1346,1139513522210095258),(1347,1094495120404078731),(1348,1711436585662898236),(1349,316949526648509678745534742578),(1350,119857236893723),(1351,1288149350664855566),(1352,11585037196439035658266),(1353,1139516821147631786),(1355,224306345467980),(1356,1288061932712206361),(1357,8966176069101918019757),(1358,19193520150),(1359,76473228961162680211751050),(1361,119857237680263),(1362,1099011913835569335),(1363,15704219723),(1364,517946396431826966),(1365,29058670652),(1366,222659493994568),(1367,224308761436232),(1369,846779546430816403),(1370,1071980970490773647),(1371,1135026965348057115),(1372,213858971246598),(1373,133606434791593),(1374,10589183264321930936342),(1375,8670987650767372263578),(1377,82209907325445914880999431),(1378,213858702778378),(1379,6493974569610130817105),(1380,4722659249834464329753),(1381,96218610016398),(1382,19260776508),(1384,1053944579600900150),(1385,16309313647),(1386,16980123837),(1387,139101174472872),(1388,6899861494274374975636),(1389,134706148163750),(1390,139104530292918),(1391,1139544860841803964),(1392,133056477839526),(1393,8228117150570334437518),(1395,8966189605741135184006),(1396,1558374128561127483),(1397,1071985917487882413),(1399,128655343083563),(1400,103916399558813),(1401,47832447205390),(1403,1017936124822610099),(1404,139102919499964),(1405,16912957563),(1406,9335147000265929572564),(1407,1504262753647468558),(1408,157240296693789),(1409,139100906021032),(1410,157239760052279),(1411,576525629328531478),(1412,2064513),(1413,1179729),(1414,12282331289),(1415,1409177),(1417,981886983549706264),(1419,9334894773395344654475),(1420,71939646574234220350521511),(1421,981886985562972214),(1422,76473339794770953431081164),(1423,1499200),(1424,1053944577587634200),(1425,16912711773),(1426,238050374803503),(1427,1094499516503900218),(1428,238050106269721),(1429,15704998011),(1431,837748701635239952),(1432,118209782145162),(1433,8781708649256550097035),(1434,981886983817609243),(1435,869298094256513184),(1436,14362542169),(1437,1288147153655660696),(1438,842273747645841542),(1439,1062978719843737770),(1440,16912441459),(1442,11585104750433446281245),(1443,3793251349085214881733789310377998),(1445,8634076146574324023435),(1446,968376736504135827),(1447,981890284366291008),(1448,9335052420824926757018),(1449,14631256187),(1450,15237587130515297517627),(1451,15385679000908801253435),(1452,8781492451183856763022),(1454,8966171584196203208917),(1455,1917039),(1456,85771570872335),(1457,138548129792015),(1458,1094492919501873287),(1459,3948017612971301068825),(1460,16242262139),(1461,157233853964305),(1462,8965964399369407144070),(1465,16241320023),(1466,3283912300070531317766),(1467,1818735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559922,get4 s2559922 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559922 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf61808a670b41 0x152c212857109b1 0x16c401180cf8a9e 0x1bac18f86e28047) (w 0x1d02068c6df0dc2 0x16c4067414d91e6 0x5e60918a5a819f 0xf84130829509c1)) (q (w 0x16c401180cf084a 0xa542d88ada8423 0xc7e10880cf0a92 0x15121d4c2110575) (w 0xc24202c0731432 0x109625a85b1104e 0x22c10b809b03fd 0xb0c1c58636842f))) (q (q (w 0xed450c8729151a 0x6f40f7839b02be 0x2742d88217043a 0x12d41be8b090572) (w 0x8740af8404842f 0xca410b8a7303fa 0x16c41598233084a 0x85e0d0809d096a)) (q (w 0x2a3439987f11019 0xe2e58482b90e52 0x5640af816d116d 0x85c157838b00d6) (w 0x68404e84b50b62 0x85c0e683be842f 0xccc56d84b50342 0xea41608911030e)))) (q (q (q (w 0x2400589c5016e 0x8442a4831f13c2 0x16c401180cf0482 0x13a43994023930e) (w 0x33e3a587410e52 0x8465478b3502cd 0x85e1f0825f0a9d 0x72e2de81cb0441)) (q (w 0x1cac3a383650cf9 0x16c40e542c18e86 0x15e02b837c8397 0xc7e2f887cf06b9) (w 0xd76004800b0115 0xe2e0a1886f1165 0x26521d4c58b0bf1 0xefe38a86f3010a))) (q (q (w 0x12f2202ca711315 0x10161b284050f4a 0x18b2213c7170e82 0x1c5c2138a250eca) (w 0x61c11a8b0b0c26 0x16c45348687098e 0xfdc0c381e3096a 0x44404e80230a86)) (q (w 0x131c011442785a2 0x136624487408857 0x1d2c3a0848907f5 0x1c4421584b5010a) (w 0xfdc1688111084e 0xfee04e80230a86 0x1d12213c5cf02ad 0x1a8c25a87411006))))) (q (q (q (q (w 0x7240378711084e 0x13041fd81bd03a2 0xfee011825b030e 0xf041cd84470aed) (w 0xa4267800d11a6 0x1bc413821b00ae 0x96c12f85b10566 0x7ec0fc89dd058a)) (q (w 0x2742a183f7096a 0x61c1fd82f505fe 0xa601184c70046 0xaca01fc03f0ec1) (w 0xc7c0b341f980de 0xf84039854d0aa2 0xb3400682d7104e 0x16c40fc81c914f6))) (q (q (w 0x1c5c21586130222 0x2a8c04e803d1432 0x61c0148a01096a 0xb340e481f8863f) (w 0x61c014831f05fe 0x15cc20f854c863f 0x138c11e876e8783 0x15342bb813707ae)) (q (w 0x1a1c500809d1502 0x12d43e9837d0b62 0xbd416681ef03e2 0x25344cd43fb8782) (w 0x109e2d8843109be 0x12f434486611045 0x1ec41cd8a19076a 0xcd419e83430666)))) (q (q (q (w 0x15042ad8571084e 0x7bc58483c107f6 0x1f4c166837d03e2 0x1a1c17a871100de) (w 0x12d450085b1063e 0x2740c38029007a 0x1c4218fc0230856 0x2d943d8875d011a)) (q (w 0xf425a8a01063e 0x10ac04e81870052 0x17c43ef8ae88053 0x10c439480d30bda) (w 0x1d4c26a800d07c2 0xf040ba8ae30f82 0x10942a2832900e6 0x61c11980290b62))) (q (q (w 0xabc25a8a190046 0x1b945b386de807b 0x1c9a046c6dd0db2 0x23431681490246) (w 0x295455b8a70811b 0x1d94244898b06ca 0x2b0c19d4175811a 0x18842eb864b00c2)) (q (w 0xd8c24984410f3a 0xec425e84bf06d2 0x1764331868915fe 0xeec03c85f50e9e) (w 0x1c6437186f716d6 0x77c0ba873f0e86 0x4243068b09063f 0x102401e813d0612)))))) (q (q (q (q (q (w 0xa8401481e3096a 0xf601184c7030e 0x1a92084c1c11005 0x5d2084c109164a) (w 0x2142da848f047a 0x90a0bac2a10e56 0x2142da808d047a 0x5d408487470eca)) (q (w 0x23615c82a1063a 0x1844121823d063d 0x1d0c39280850b6a 0xc74260808d0e7e) (w 0x131c046c2b90542 0xf4084c06f0e22 0x61c0f184b50812 0x1a4a01ec0290046))) (q (q (w 0x20c42f88a8d05ae 0x8442a2848f02e6 0x286415c807306ba 0x4340084173896a) (w 0x13542188b09086e 0x131c0b9899715c6 0x150c12081870b62 0x98405e80230a8e)) (q (w 0x286401e82a10052 0x12d42048109096a 0xa4011818703c6 0x1c44281808c8023) (w 0x7f4035821d06f2 0xd740b7832703de 0xc2411e815b02be 0x2c06080b70022)))) (q (q (q (w 0x16c4204803d04c2 0x61c0f1809d096a 0x4615080290046 0x274008830b0285) (w 0x7ec4594011830e 0x2741c5403d8286 0x34403c80ce80d7 0x48c202408d9616)) (q (w 0x1c5c391872f0e62 0x10143a340d18efe 0x232084c743156e 0x1012046c223046a) (w 0x1c9a086c149165e 0x1a2c068810d16ae 0x1c5c3a08489097a 0x1dfc38b81090efe))) (q (q (w 0x192439e40d19616 0x574056800c8213 0x2b60b68065016a 0x217400b82870739) (w 0x1c743a287330e12 0x1dfc3a0874b0e52 0x3443a980ad1432 0x1ac04e85b1011a)) (q (w 0x61c014801100de 0x562056c4b503c6 0x3b4083810511ea 0x11342bb85410862) (w 0xa4011809d0b62 0x133c26a806f0022 0x2b40f683170436 0x12d42d8806b011a))))) (q (q (q (q (w 0x440148023030e 0x1ae01184c700de 0x78c25a84c701a1 0x23600880290046) (w 0x12d40088029019d 0x36434b86a4815b 0x1cac3a386fd1006 0x217205ac7430e42)) (q (w 0x1d043a280d90912 0x2d4394871d0df6 0x2b4039821d037a 0xa403584c10b62) (w 0x2340c38235098e 0x33a035c023096a 0x1ac388808d810a 0xf40088029096a))) (q (q (w 0xf2008c187013a 0x1f6c388406b813a 0x13a41118073010a 0x2c7c2d8874104ee) (w 0x1ac3a58729096a 0x460c380290022 0xa611c85b10321 0xdda035c4450a41)) (q (w 0xa9400840ad81b2 0x108c3f2808c819f 0x442d884e509be 0x23600881ab096a) (w 0x16c40468a3b0e21 0x1242046c42b0022 0xc6c20181110656 0x1cc27287e5096a)))) (q (q (q (w 0x2342d8819316b2 0x21cc211884f0a86 0x34601180110856 0x41632186610761) (w 0xed408283210e65 0x24b403382d70736 0x1c5c0f1809d01a2 0x1ac19e8333066a)) (q (w 0x145c25a805700e6 0x21cc21181810fca 0x2d640d888d70116 0x139453c808d0b62) (w 0x15e21580110326 0xb5c14582410a31 0x190c40183210406 0x17cc3a7869f0b96))) (q (q (w 0x55c06c83ff0be2 0x1d043a286fb0e3a 0x60426084b50e66 0x8c21587170022) (w 0x15c0378711011a 0x15c3888085019e 0x2692008c011055a 0x42011c011013a)) (q (w 0xaac00840578552 0x441f0898c80d7 0x161c0b18460811b 0x1d3c3d185ed0422) (w 0x9f419087a70c86 0x15c38b854d078a 0x442ae808d00d6 0x9d425a80231432))))))) (q (q (q (q (q (q (w 0xba439540cf8022 0x1e9a068c7f10e02 0x33c16b80d104aa 0x15740468023096a) (w 0xf1446040cf8022 0x1bcc38187371352 0x4162ae87150e5e 0xae412a827d0f4d)) (q (w 0x8c0468105019e 0x4425a806b0aba 0x624163402380ae 0x59c2fa85cd0426) (w 0x7540068711010a 0xb340888127037a 0xae417d87d3059e 0x440f184b50b62))) (q (q (w 0xae412a81030046 0x44011830f096a 0x9d40084057813a 0x1c440ea874480d7) (w 0x6f41268877010a 0xf144e787410982 0x13643a5408d92de 0x444166808d019f)) (q (w 0x15c03582fb059e 0x44011809d061e 0xd94593408d896a 0x1bea082c97b08be) (w 0x1c74155810781b2 0x1a0c3b887290f9a 0x152c2a683c5020a 0x234008805700d6)))) (q (q (q (w 0x12d43a080110aba 0x1c4440c80b480af 0x1cc04282ab099e 0xf1420f82c10aee) (w 0x152c2a684c1098e 0x15c37484890aba 0xc3c25a85b1011a 0x1ac04e80110046)) (q (w 0x8c14f80108047 0x15dc09f89a48023 0x29cc28340238aca 0x20cc388405789fe) (w 0x1dfc1508adc80d7 0x2b72046c61f0f96 0x234189409d84a2 0x1f2c3bf809d1216))) (q (q (w 0x1e443ec408d8c3e 0x15643e5877f011a 0x2a0a046c5990c3e 0x242c04689ed07f2) (w 0x187c2ac87cb0efe 0x1f9205ac917011b 0x258c30f810589c6 0x1062086c08d0c3e)) (q (w 0x2134344866d01b6 0x20ea093c5a9087a 0x1854093873b07ba 0x23419681030906) (w 0x2d630f810d016a 0x1a543b881b500d5 0xf1441d873b109a 0x120c5908615016a))))) (q (q (q (q (w 0x434081808d065a 0x1ac228810480d7 0x1dfa035c61f011a 0x1ae03584a71152) (w 0x10ba046c5251479 0x2342d940b5889a 0x4343a2406b80d6 0x187a046c7290b12)) (q (w 0xae42338a3d1506 0x15a082c08d00d6 0x16c4086c4c71156 0x1ac15c8469147a) (w 0x187c082855d011a 0x1574456827880d7 0x41626389c4811b 0x40a093c08d00ad))) (q (q (w 0x61a0a4c27b013a 0x1ac01e814909ca 0xb220acc61f15f6 0x5240c381590356) (w 0x187c57d806b007a 0x1a3c473821482b3 0x1cec0a182d715a2 0x2bec035803d0022)) (q (w 0x56408182410c3e 0x5240c38b21054a 0x187c57d806b007a 0x5240c382b102b2) (w 0x1ac30f8afb007a 0x4441e288528293 0x56623e84770dde 0x56e06180c10f31)))) (q (q (q (w 0x90432188a10f31 0x2d3c06e868f0642 0x13d40ac8b131636 0x168c15682a509e2) (w 0x5240a182d70b52 0x24fc39d844f086e 0x22cc595850f109e 0x2bec035861f0ab2)) (q (w 0x52404e81868293 0x1ac57d803d1656 0xee4557406b8c3e 0x213a04ec4bb097e) (w 0x21425641498ab2 0x298a0acc5b100e6 0x2b820b7c5f30b96 0x9b43ab41738312))) (q (q (w 0x20d20bac7330e2e 0x19bc2d6841b0742 0x7063a786890be6 0x2cda0f1c2dd10a9) (w 0x7b616782d104aa 0x7ee5b482550205 0x80e0a1814911f1 0x15241fc846f095d)) (q (w 0x149450242118b3e 0x90e4658a96842b 0x2832101c03d0405 0xcca128c4b50022) (w 0x1e1212ac9c312c6 0x2da40fd81870322 0x1fe42c2870f0206 0xf2409184648323)))))) (q (q (q (q (q (w 0x1de03b86e684c3 0x9de39e87510f99 0x1dea13dc009148d 0x216c36980c3017e) (w 0x18cc15e428784b6 0x3be077827a8517 0x1e2a15cc51b0a01 0x3643e642bd85be)) (q (w 0xb1e00885b28583 0x10b2174c4ed0859 0x4449f8333140e 0xc4e29489648613) (w 0x2ae218bc0730b09 0x1d60b4816500ea 0x1734161883f0425 0x59c2f885f50c6a))) (q (q (w 0xae453e8a6c863f 0x231215cc1d50a4e 0xcd40b94321825e 0x12141dc865682e7) (w 0x1ebc3ce87670ed2 0x22f2193c7790d22 0x120423d835f0906 0x1a2403e847686c7)) (q (w 0x59c36b874f06be 0x282a03ec3630222 0xc5c0b3436383aa 0x180c3f987710446) (w 0xf2c070816a862f 0xa460c4829082d7 0x1e721bbc2750f91 0x19ac1e94379900e)))) (q (q (q (w 0xe6e11a808a86fb 0xe7626685750861 0x287a1e0c52515cd 0x1d7a1e5c51f1436) (w 0xe621e9c0790f36 0x8543a443998a12 0x12142438620842b 0x1294250896c87f7)) (q (w 0x100e4f1874887ff 0x1016294868711cd 0x28458580850fd5 0xcd40128345069e) (w 0x243ff809115c2 0x101415087110dde 0x15c40e881ef039e 0x240d082af0f22))) (q (q (w 0xbe450781eb145a 0x960c084050542 0x2b2050c7bf0e39 0x1bec21e87bd02e6) (w 0x1c44150871d16e6 0x1e442b884050e76 0x283c0128111055e 0x15643c840258542)) (q (w 0x211408880a0815b 0x9405682cd0482 0x96150873b05f2 0xa842ac8add1421) (w 0x239a050c02505f2 0x37438e4025804a 0x27f44a741738df6 0x2c2417c89f90652))))) (q (q (q (q (w 0x6f438b82a115de 0x84426587e48343 0x50c1ca8147127e 0x253c1638559145e) (w 0xbe4012892113f2 0x51e38b82a11612 0x68657781a1037a 0x253c4ec800b126d)) (q (w 0x1c5c150899d13f2 0x27e413141ef93fa 0x1c5c15089fd03de 0x10ba0f7cb090402) (w 0x37439d893f0022 0x13ac3528631051e 0x1e3c06282bb0982 0x142453981470c2a))) (q (q (w 0x168c0a18a2f072a 0x9d412085a70b4a 0xab4150871d0e8a 0x84638b82af0df6) (w 0x15c421785b11275 0x61c4a687910ae6 0x99440280250c4a 0xab410884c904c6)) (q (w 0xca40d082010542 0x2c240f7871704ea 0x84656a8b0883df 0x1d220f7c1ef0e2e) (w 0x65c00642658a9e 0x1c5c16380248577 0x1f5c1cc8a2e869f 0x1ca435282470e92)))) (q (q (q (w 0x169406c8995041e 0xa8438e874503de 0x83e38b82af0df6 0x10bc452894d01ed) (w 0x2b42d0857313f6 0x181428c81f10f22 0xabc10780251526 0x7bc10087170542)) (q (w 0x1c5c1088b090b62 0x2c6426d40ad810a 0x83c2b8899c841f 0x27f426480ad0542) (w 0x1dd2107c7170402 0x2a4c1a787910992 0x84638b82ad0542 0xd3e06c816f0581))) (q (q (w 0x16cc1ccc4b50e82 0x1bec05682c70e92 0xb0a202c717055e 0x298c3158635022e) (w 0x107e06e85a3048e 0x120c23381390e81 0x1e640a185b3078a 0x1c240b88076884b)) (q (w 0x1d24123841f10da 0x101439d80dd084a 0x61c37d82110e52 0xca415682a9055e) (w 0x80438b85a5041e 0x1c7405681ef0342 0x1c5c56a87170542 0x1e643a440779612)))))))) (q (q (q (q (q (q (q (w 0x6864738716815b 0x18920f7c8a900ed 0x6841cc872903a2 0x1bc00886fb0e92) (w 0x1c7403b820103de 0x7be58487170542 0x1c74253899f0e11 0x9439482a10e76)) (q (w 0xc2c28885a103de 0x1dc4ba85590e92 0x25ea107cb090e2e 0xf244f786b30d02) (w 0x1d24241820f0e82 0x14442a885590b42 0x1dc38e830b12ea 0x9439482a10e76))) (q (q (w 0x68438b8b0903de 0xab44fc818680ef 0x1c5c03b87110466 0xd3c378872883df) (w 0x1c7403b87110a56 0x1e62107c7170542 0x17cc1e285cb1256 0x51c39482c10272)) (q (w 0x15640a187910906 0x1bec06c820f0e92 0xa842d281870e3a 0xca415782a9055a) (w 0x7720f7c71703de 0x1d240c48a2f0a52 0x2a6408b816f110a 0x36411985a50e52)))) (q (q (q (w 0xc1c0c382af0df6 0x1c7403b8711055a 0x51a0b7c7170542 0x51e03b87110392) (w 0x87429e83c513ed 0x265431580730d5e 0x14540f8824714c6 0x167c2d087490aa2)) (q (w 0x5bc38484a7007a 0x1bec06c81470e52 0x61c3e28233055e 0x7bc38e8741060e) (w 0xab415085a50b46 0x51e38b80770e22 0x53c04d838d00d9 0x7fc3c485030b42))) (q (q (w 0x8cc0e68511043a 0x51c29381a10f8a 0x2b5438b80770e22 0x2da2036cb090e2e) (w 0x2c00481030f0a 0x26e4c4874880ef 0x1ca439981610fe5 0x1b04476414780da)) (q (w 0x15fc3b1889b10be 0x2c7c38a414f80da 0x68658f872c82df 0x1dc4336841d12fd) (w 0x77607386950d12 0x22220f7c9ad0e21 0x139445841ff80da 0x156412782030716))))) (q (q (q (q (w 0x1bf2107c0110b62 0x17f2108c6f90af6 0x83e03581fb041e 0x1cc2ef8abd12fd) (w 0x67439c424f81ce 0x7242d88221142a 0x55410842c1960a 0x61c160871100de)) (q (w 0x106c19a84df0356 0x22bc31785cf0ce2 0x16a42d8894301ce 0x1cec081824103f6) (w 0x2b7c47186728423 0x137c19a83510836 0x1bbc15981ab077e 0x1cec2d8871100de))) (q (q (w 0x21ca160c06d086e 0x1672015c1930056 0xac0c38b03137a 0x16c410880a10582) (w 0x9040fd85a90022 0x150c035825b04be 0xae21b8103041e 0x138c2fe87cb07ed)) (q (w 0x1ac01584e50423 0xae081820f0a86 0xac2bb884f0421 0x40c107854300d6) (w 0x7dc53481f88057 0x16c40c38b030b3a 0x1eda050c0110142 0x6ac25884df01ba)))) (q (q (q (w 0x52427282b1086e 0xac26e86130142 0x16a42d8820f0a86 0x96c39d824103f6) (w 0xae008810300d6 0x112a050c2391445 0x42c3a041ab8b62 0x42e03687450e96)) (q (w 0x16c40c288010709 0x5ae08e816a83ef 0x5a41d583a506a9 0x16b406d843d0382) (w 0xa1416141f980da 0x83e3ec874883f7 0x1d22046c4c70119 0x95c3a4421187ba))) (q (q (w 0x96e2ae874884af 0x1d2212fc5490e91 0x131c3a442c18a9a 0xc2e3c28748860f) (w 0x1d22194c52b0991 0x151c3a4434f8a86 0xd562a0874886a3 0xfa2192c06d0649)) (q (w 0x1b425f43858a56 0xe3603684ba8717 0x1d221ccc5590e91 0xf643a443bf87ae) (w 0xf5e1f187488793 0x16421ecc3e10e91 0x1b42ca43dd80da 0xf8e03684bc87c3)))))) (q (q (q (q (q (w 0x98a1f4c06d0b25 0x156c3a442638a56 0x97612e874887ef 0x1fea202c06d0fa1) (w 0x1b43fa441d80da 0x10963c38748883f 0x1d22213c06d0ecd 0x1b443e442b90b6)) (q (w 0x112e03688a2888b 0x1d22228c8b30e91 0x1b443c4465901e 0x11de45c874888df) (w 0x243a247c06d110d 0x1d6c3a444918a56 0x129603687628943 0x1b42256c06d0c05))) (q (q (w 0x1b436744af80da 0x12ee03687788963 0x237a25ec06d0b5d 0x24543a444bf80da) (w 0x13262958932898f 0x1d22138c06d04e1 0x26143a444cf92d2 0x136e03689b689b3)) (q (w 0x1db226ec9450e91 0x27943a444e980da 0x99e295826689d7 0x1d22276c88d0e91) (w 0x1b43b4427984f2 0x13d64e7874889e3 0x159a27fc9130e91 0x23443a445078a56)))) (q (q (q (w 0x14660368a408a2f 0x1b2a0ddc1bb0e91 0x1b4494451b80da 0x14f653b87488a43) (w 0x1d222a0ca2f0e91 0x25bc3a44543954a 0x151e54387488a8b 0x1d222a4c06d1135)) (q (w 0x1f543a4454b9536 0x153e036882c8a9b 0x1d222acc06d0fe5 0x22b43a441438286) (w 0x1b446c87488ab7 0xd661ac87488abb 0x2022b3cabb0e91 0x1b4206408180da))) (q (q (w 0x7a603681e8881b 0x1c2a282c06d0a09 0x1b4353457380da 0x16164fa87488af7) (w 0x2c1a1c7c06d071d 0x14ac4a7458980da 0x16460368a088b17 0x17122c9c79f0e91)) (q (w 0x25843a4459580da 0x157e2af87488b33 0x1a322d1c06d168d 0x14ac51c45a580da) (w 0x16be03688928b4f 0x1d222dac91d0e91 0x1b456445c5938a 0xe4e03683928bf3))))) (q (q (q (q (w 0x1ea2fec06d0c59 0x10c3a4407b80da 0x180e5b287488087 0x1d22306c92d0e91) (w 0x6cc3a4461196ba 0x184e5b687488367 0x1d2202ac06d00a9 0x16e43a446158f5a)) (q (w 0x187e3da87488b73 0x217a312c06d117d 0x1b40a2462d80da 0x4ae0958748828b) (w 0x1d5a319c06d0f5d 0x14ac570464180da 0x1a3642187488ce7 0x29221f3c52b07cd))) (q (q (w 0x2bf43a446938a56 0x1a7e3f287488d2f 0x26aa351c06d0d59 0x1b444e46a78a56) (w 0xce603683388d57 0x1ff2164c2c90e91 0x1b41d346ad80da 0x1ace0368860874f)) (q (w 0x294a362c06d16a9 0x1b436a46c780da 0x20543a446cb8a56 0x1b463bd87488d9f) (w 0x249a10cc2190e91 0x248c3a446d38a56 0x13e627c87488dab 0x19e236bc06d1515)))) (q (q (q (w 0x14ac1c8467980da 0xbe01787488723 0x283a36cca070e91 0x22543a446e58a56) (w 0x1bb6036887a8dd7 0x1d2201ec03d0e91 0x4343a4415b82b6 0xc3e1878748821b)) (q (w 0xea20f6c1ed0e91 0x5243a443a980da 0x4600887488293 0x1d2204ec06d0139) (w 0x1b40f14217842e 0x49e093874883c7 0x1d22082c1050e91 0xb1c3a4425584aa))) (q (q (w 0xc261848748858f 0xc5a193c06d064d 0x14ac13d431780da 0x1bc64d0874884f7) (w 0x1d22077c52b01dd 0x12cc3a442038406 0xa1e14387488967 0x1e4a03ec06d00f9)) (q (w 0xf043a446f380da 0x1bd63f087488783 0x1d22036c06d0795 0xac3a443cb87fe) (w 0xffe56987488057 0x1d220fbc52b03ed 0x584394408d811a 0x14ae0b687f682c3))))))) (q (q (q (q (q (q (w 0x289a37bc56b0e39 0xe9c38d46f98422 0xd0c0cb8672874f 0x142e285838c8ce7) (w 0x15a44c8866f095d 0x1c16344838a8e07 0x20cc383c43d0e9e 0x1c5e3b884ac8e17)) (q (w 0x7b215cc3070571 0x10b20b8c17105ee 0x1a441f141ed896a 0x2f42a642f78c8e) (w 0x100e27584030b8a 0x2372275c93f0c3d 0xc9a2e2c2110022 0x6bc0c3471b8b8e))) (q (q (w 0x177c0e683288e4f 0x61c2d8821f0436 0xa8e15185df8336 0x1cae06888370e6d) (w 0x9ea381c7730e05 0x344391427b81ea 0xabc07b40d18e56 0x1cae49f8a348e47)) (q (w 0x2b2396c0110369 0x90420c8731878a 0x37425d844b0ce2 0x233452740dd8ada) (w 0x89c32186570e6f 0x1d1e5788a6c8e7f 0xae23a4c2511151 0x127c47d42b986c2)))) (q (q (q (w 0x119426982c6893f 0x134e16e8b4488cb 0x1dc4192856102d1 0x1cc20f45618c92) (w 0x88c192441f8446 0x1d5437f4751843e 0xdf23a6c56d0e9a 0x1fc04180b30b8e)) (q (w 0x25fc45780e70756 0x10e412540b3914e 0x126c528887f0162 0x1c4c37f80170bee) (w 0x2ce25680b30e42 0x1c4c37f841310fd 0x1a44059856d0e9a 0x19243a7813b0cda))) (q (q (w 0x1ccc52786430c8e 0x1cea059c73b01a2 0xa8438e40d1913e 0x15ac00881a086fb) (w 0x4840b3416f82de 0x35408a41a180fe 0xeae17d8ab2822b 0x6bc39382fb0c29)) (q (w 0x840f9823e835f 0x8fe00884b68043 0x14f417d82ff12b1 0x19b63ac81668c2b) (w 0x9ca393c1d30e51 0x1ecc24e82e30192 0x2244298853707da 0xe3406d83b70772))))) (q (q (q (q (w 0x2ce439d86fb106a 0x1a242bc85830b52 0x24ba064c20100de 0x552139c0bd07be) (w 0xbb454e4155959a 0xb8e042874f0cc2 0x1c12176c3d50665 0x4d21f6c3af0cc2)) (q (w 0x61a09ac47d138e 0x7540d48a151376 0x13ec2d945278a4e 0x874120824e89f7) (w 0x219c0b2424f84ca 0xb2627282c88a63 0x213229bc5b11465 0xc1c45545838c52))) (q (q (w 0x1c1603b8a3c8c53 0x8540cf856f04f1 0x4449283430942 0x4445444a1860e) (w 0x1504047874a8adf 0x14f418381db03e2 0x15b438e81b3050e 0x115439d831d0ad2)) (q (w 0x7a2047c72905ae 0x12341a684390aaa 0x1d3c3e7868907c6 0x1bea0d9c4890be2) (w 0x1ee40594287889a 0xa0403580b70a02 0xb9c185800d039a 0xfdc199826514be)))) (q (q (q (w 0xdbc234847108ea 0xc1c08682790332 0x43600885b106c2 0x1bc25a81b10545) (w 0xd7400641838306 0x1cd410d821d033a 0x61c0e685110f8e 0x15a42568b5f0562)) (q (w 0x1bc2d882ab0406 0x2d8c24d8b608333 0x120c0cc8b22833b 0x2c2c1c583e3086e) (w 0x12b4207838a8333 0x66439d421b8cce 0x10520ccc06b096a 0x45c4e488a7054e))) (q (q (w 0x295c1dd86df04f3 0x47c121838a8547 0x126c24b870102ce 0xa8c1f1819d0d9a) (w 0x6643b884b50e76 0x69c2ea8036833b 0x39404b80950b7e 0x1d7c1c480af023e)) (q (w 0x1b6c24e8079118e 0x1dc407d84550e02 0x6742c681990bb6 0xe2c21c843b07c6) (w 0x2dd201bc4b50e76 0x272407280e100fe 0x1e44bb409790fe 0x126404b86df152e)))))) (q (q (q (q (q (w 0x1cec1c583e3006e 0x2c2c0cc8771096a 0x1b7c13c86da806f 0x25fc4e48998812f) (w 0x1a543b8809700f2 0x66625a873b006e 0x1e44bf82a70dfd 0x1a543b880970332)) (q (w 0xde25a873b006e 0x12b204bc43d0715 0x1dc42b688d50742 0x2c7a0ccc5f30cde) (w 0x1d3c321871d0d46 0x12d439d806b0332 0x1c2425a8b3b0e52 0x1dc459d419d8df6))) (q (q (w 0x12d40ce838b0d2a 0x15b40ee84f0833b 0x5644e441a78716 0x15ec2e78223037a) (w 0xb7408b84bb0ab2 0x68456283fa8487 0xfec1a5806c84f3 0x63c0c3406d8972)) (q (w 0x1cc04287110e1e 0xee4483418f8b62 0x38c1d783b30b7e 0xa8e25d841d0cca) (w 0x149a16ec5b112d5 0x1692173c0730222 0xd3620481731672 0x1c7437d81730b05)))) (q (q (q (w 0x11d41ac43618b52 0x65c27f43599152 0xc1c27a81870592 0x65e03581d903a2) (w 0x1604081881f1655 0xd0c10a42c98e92 0xe8628784508713 0xe221fbc7490cd1)) (q (w 0x17e21c4c4a1005a 0xbe41818733070e 0x10c0a1440f85ae 0x180c38e840f087b) (w 0x1c42207c0f10df6 0x6ba228c52902ae 0x55c388870f1132 0x1b9c384845109be))) (q (q (w 0x1c741a1875f066e 0x117a0d7c6fb0c06 0x1224300848d07d6 0xd2419d865b0c66) (w 0x1c44042864f1442 0x1f7c3318689036a 0x6bc2f885f50e9e 0x2d7c1b2840f0e96)) (q (w 0x34c01380f1005a 0x441fb87410812 0x9e1c48745001e 0xb621b84890b5d) (w 0xe6447787770b5d 0xb43a584370e82 0x10d41e2892507ee 0xd941a18011004e))))) (q (q (q (q (w 0x10c1c487450e82 0x10f4246874a804f 0x5543a782d70d12 0x1c7437d874102ae) (w 0x1c4422684370e66 0x2c2c3d88170805b 0x21431e83ed0e12 0x14943a28365005a)) (q (w 0x148c21b80270e82 0x76400641578e22 0x7442c541af8da6 0x5dc15b433785fe) (w 0x340488b0b0596 0x144c1af837307da 0xa7c0d68195030e 0x10dc21185751456))) (q (q (w 0x214291806f0542 0xcb438e81d30e22 0x144c1b9800c832b 0xa9426a839712a6) (w 0x16c427981950862 0x256a0cac71d1152 0x13542f741ad83a2 0x18a15bc00b12a6)) (q (w 0xa6c2bb83330ac6 0x24fc26a84cd067a 0x18e41528a6a8597 0xadc00682cb0b2e) (w 0x6b40ca893f0862 0x22a425a85b10e3a 0x7dc5378710832b 0x34088805b03fe)))) (q (q (q (w 0x8ec399405b835e 0x1c44373831702b2 0x7fc2fe804f02ce 0x26ec19b8186835f) (w 0x6ba0fbc111070e 0x12240fb804f0e2e 0xb5c3a08b030e96 0x6a42e0835c835f)) (q (w 0x1bc08385048353 0x442b582510e22 0x274c0d481ae820f 0x15ac08381d500b6) (w 0x12d412881950506 0x1a4a02dc8a90022 0x440e981d5035e 0x1c6a0cac251096a))) (q (q (w 0x7fc37d80d50242 0x1c4403785230a0a 0x6a625a874104a2 0x6a40ca84e50ce5) (w 0xb72007c011001e 0x1224440824d0222 0xf141c2874b0662 0x12ac271839d153e)) (q (w 0xa7c27084df030e 0xd0c0cf80f5054a 0x1d04007856b0e3a 0x16c400884b504a2) (w 0x1012007c009000e 0xcac2f8852d0f9e 0x1ec40ff8167049a 0x2cf20cac74b0222))))))))) (q (q (q (q (q (q (q (q (w 0x12240ca82d500c6 0xd5c16840638e96 0xa9414f8b16832b 0xf1402d8b31052e) (w 0x4443d88777049a 0x1c740d68063032a 0x3c08380850e82 0x1c4400884b504a2)) (q (w 0x1d3c3218678801f 0x4c439c405b82ce 0x41e098806a80c7 0x2140cac7c90e21) (w 0x173c06c89c90e3a 0x2ec08884bb097e 0x1c2409887290182 0x14bc16041a98252))) (q (q (w 0x5c17089050aa2 0x4d440e84830e96 0x10dc49f81a906de 0x2c25a842f10a2) (w 0x1ca406180c10176 0x1bec09487090262 0x15a40824135820e 0x4d439d80db097e)) (q (w 0x41e37d8111020e 0x4d639d856902b5 0x2c8c09a8b5f0975 0x1d3c2e78689071a) (w 0x4a40988b391676 0x1a8a09ac0c10206 0x1f24386415b8c92 0xe34591881d06be)))) (q (q (q (w 0xa84399815b0d2a 0x2ec08880d90e3a 0x4c439480c30182 0x1e520adc1290e12) (w 0x120c59184951212 0xee41db8689071a 0x56c0b2846f0e9e 0x10bc4288335086e)) (q (w 0x4440548b5f086a 0x1c2425a80c30176 0x364447415b8252 0x148c38887c90e3a) (w 0x56c08381050b5a 0x4c4060872901f6 0x58422e41078222 0x5842fc415b8e66))) (q (q (w 0x36455441a98e66 0xabc37d41af8e52 0x4c408881af03ef 0x1cec25a80b48477) (w 0x134c31b85cf114e 0x6bc37d823b0e66 0x1c2406180bb0222 0x1ca412386090252)) (q (w 0x27a205ac71d0262 0x2bbc54886370b9e 0x1ca408881050e8a 0x4a409881610e12) (w 0x8144e4423b8e22 0x12ec0a3857b0b9e 0x51e0b087090e52 0x12d40838287085d))))) (q (q (q (q (w 0x30c05d85690e76 0x82c10686f28187 0x30c0a382071392 0x1c24394811100d6) (w 0x4a4399813102c2 0x56a061c7110476 0x4145af41478c12 0x2ec3e480b4840b)) (q (w 0x81452682078182 0x272404286a0840b 0x4c439484bb0b9e 0x40c09482050e12) (w 0x12ca105c0c1020a 0x15b439d8107050e 0xa8438e80bb0416 0x81c0ff8710820f))) (q (q (w 0x1c74083856b0c12 0x41e09881110542 0x15b439d844d0965 0x6a408186fb02b6) (w 0x1f2405a871d020a 0x2ec08881070186 0x4a410281310182 0x18240828102816b)) (q (w 0x2c7c38e40c18182 0x30e25f824301ce 0x41438e82a70269 0x30406185690ada) (w 0x81405a84b50e76 0x4c409487290e12 0xe6c0d540b58222 0x6f457787110fde)))) (q (q (q (w 0x1bea060c00b0012 0x14c406d80c3854e 0x61c3a582df0182 0x166423b80ad060e) (w 0x15a415283d704ba 0x1ca42d484b50e76 0xdea082c2a10e66 0x215c2408107860e)) (q (w 0x2d400583d70b32 0xf7c598892e8253 0x4a42b481358e76 0x2d4005871d020a) (w 0x109442b8106820b 0x1cec1eb84b50806 0x414141856d0ad6 0xfa2082c0b50016))) (q (q (w 0x1a9436484ef0f56 0xa940c380c11556 0x1d143a582df0252 0xc1c2a8839904b6) (w 0x166439982c10982 0x16b405a82a104ba 0x3061eb87290b52 0x1cec25a83cb09b9)) (q (w 0x306060871d0ada 0x15ac2b481350e39 0x4144f980c1020f 0x41a060c0b50016) (w 0x1aea082c0b50016 0x12d437c410783a6 0x41c38e856d0e76 0xc2c1eb8265060e)))))) (q (q (q (q (q (w 0x2d40058009020a 0x112430f40c18182 0xb0420084ea820b 0x11ec42b854d017a) (w 0xe32094c3d7016a 0x5cc59c86c703ba 0x2d423d84830182 0x1c74094873b07ae)) (q (w 0x1d41de413580d6 0x6c40fa818680eb 0xec052809f0556 0x24e403a86e702da) (w 0xed421c807313e6 0x109c20e84bf0b9e 0x120c06084bb0a36 0x25fa03ac06b0e52))) (q (q (w 0xabc399409f874a 0x1ca438481e3014b 0xabc39e873282b7 0x56c5a8874b02e7) (w 0x2d4394874f0c86 0x19240b9415b87ae 0xf8c5a886950e96 0x56c453809f13e6)) (q (w 0x39c03a87290906 0x2d423d81290e76 0x1d638e813507ae 0xfa436083ff0949) (w 0x1ccc16082df0aa2 0x304150825d0b32 0x1ca457d874b07ae 0x11ec24180ad013f)))) (q (q (q (w 0xf5c03a825d016a 0x2418586f480eb 0x289c00583d700ea 0x1d61eb80b50016) (w 0xd7c27e84ef0e89 0x20941f4848308fe 0x130425284bd0d82 0x65c3824129837a)) (q (w 0x304056874b0252 0xb5c13283ff0136 0xb042a880b50a2e 0xf5c004800b0616) (w 0x1c741cf897e8137 0x120c056809f0a36 0x6f4356835f08fe 0x26c25a873b016a))) (q (q (w 0xffc25d85cf0982 0x30403a83d704ca 0xb7c052409f8e8a 0x12d421383e91672) (w 0x562052c4a50d82 0xecc0c38b0b046a 0x1c444678873075a 0xcb457781c3068a)) (q (w 0x11fc1af837b09de 0x29424184970926 0x2412d80ad0e96 0x1cec05a80a90016) (w 0x130404d8729096a 0x12ec33282c10aa2 0x3041ff84bd104a 0xf5c03a82650e8a))))) (q (q (q (q (w 0xf5c1328307013e 0xa4c0c48a02813f 0x1cec07384af0b96 0x57c0fe8b3e814b) (w 0x49c14081cd08d2 0x29345af8567030e 0x1d2c00b8709014a 0x30405a834f0732)) (q (w 0x1ca403a84b50b62 0x2dc12b82410136 0x27c12e871d0012 0x97c1ff844a802f) (w 0x9041eb80c1002e 0x27c12e871d01ce 0x1ac03a84b50e76 0xe8c04b40178136))) (q (q (w 0x173c37d878d11aa 0x1ca203ac6910ce2 0x147c29385570ca6 0x182204dc44b16be) (w 0x8bc0bd809b0322 0x16ec2e381bd0c36 0x20c38886e702b2 0x88c0f2804500e6)) (q (w 0x2bcc54e875f149e 0x2d405483250f7e 0x39c2d880170182 0x18ac357862f0b9e) (w 0x1cec457813b0c86 0xabc03a409b896a 0x22bc317809b0e66 0x90403ac4b50e76)))) (q (q (q (w 0x1b2c1d184f08137 0x7e420e8b39013f 0x29639d86fb01b6 0x2cf43998609054e) (w 0x12d404d871d0542 0x2400580170182 0x5c13a82628137 0x173c0738a9c816f)) (q (w 0x1c44093c5230976 0x2de15380b68253 0x120c09acb390719 0x2ddc252868908f6) (w 0x182406280c1016a 0x2de04d80b7002e 0x24ba09dc0b504e5 0x24bc05b4159816a))) (q (q (w 0x2400589df016a 0x30409440b7818a 0x292c39d82590e3a 0x2d4062800b144e) (w 0x4a609d80b70136 0x1a3c0adc2b10df5 0x162c37282d7030e 0x16720b9cb410e3a)) (q (w 0x9040b982c509ee 0x945a087330902 0x4ec39d81291682 0x26c05b825904a6) (w 0x26e00b80b5018a 0x120403b84fb05a9 0xd32094c09b016a 0x4ee23682b10ed6))))))) (q (q (q (q (q (q (w 0x4ec23e84f70b35 0x1cec05f809b0182 0x7440c380b507be 0x4a404d82d5150a) (w 0x5c5a08077016a 0x8943a780c88253 0x1ccc2d181a31066 0x21439d81870df6)) (q (w 0x28040378605150a 0x26b43888129096a 0x2d42d580771682 0x1172064c09b002e) (w 0x29403781d516be 0x12d416a86050e66 0x28a2094c2cf05ae 0x1174399413b886e))) (q (q (w 0x3042138b230642 0x5ce05a82cf05ae 0x6465af852303dd 0xb3c094813b02e6) (w 0x5c06080b505aa 0x41a094c0c90136 0x16a083c00b04b2 0x3b441d405b93e6)) (q (w 0x289c27d84808277 0x5ce062800b016a 0x2c40480750e39 0x5cc05a82410012) (w 0x2d416780b505a2 0x20cc061871c82e7 0x34c0ac873b01ce 0x64425d85cf0a0a)))) (q (q (q (w 0x195a0acc0c1016a 0xdec089843906fe 0x11fc041809f0fc6 0x25fc07388a70b12) (w 0x12d4094873b0a0e 0x74c4d6871d144e 0x12ec2e781590e22 0x30422a80a90016)) (q (w 0x6440b982b5002e 0xc543854113816a 0x168c37d822304da 0x244042817700a2) (w 0x179c23f806f0e76 0x141c388873308f6 0x26b418182f90602 0x44c03b8b410192))) (q (q (w 0x5cc00b800b0012 0x1c72028c0b50322 0x1bc3b586fb02aa 0x61c4d688a90e22) (w 0xbe418082fd0e66 0x5c05a80771682 0x14405f817305ae 0x1c44419815a80ef)) (q (w 0x1441ef873b135a 0x64403b84bb0b9e 0x5ca05fc0c1016a 0x74416a40c984fa) (w 0x2d405f80c9030e 0xbd417f831a817f 0x3240c34113830a 0x2d40b98b030226))))) (q (q (q (q (w 0x1cc56586e68193 0x49c20e875f0e22 0x32407384bb0b9e 0x1cec05f81070e3a) (w 0x64403b805107be 0x11ea028c0c1016a 0x2cf4283871d00ea 0x14412080c50136)) (q (w 0x2d4005800902e6 0x1de05b8051802e 0x27a04dc5230329 0x69c0cc878d074a) (w 0x36c39982a10e3a 0x1cec37d80a51672 0x304304844a813f 0x5c0288729048e))) (q (q (w 0x61a052c73b01ce 0x134a05bc4a712ae 0x29205fc87f0f52 0x25c458640a596ee) (w 0x19040b6803b0446 0x24388809102ea 0x31615087330016 0xccc0ba80670a55)) (q (w 0x1f241ed8711018a 0x12b40a380cd018e 0x1c7415080eb0136 0x30405a809f014a) (w 0x1dc00b80510c12 0x31639e874a814b 0x10b2063c9f3035d 0x31c49c833d0892)))) (q (q (q (w 0x4ec59886fb0e3a 0xf7c23d8857125e 0x5c05a800b014a 0x8c05b40a580a2) (w 0x1ca412380748047 0x1d6052801700a2 0x1d438e80eb0135 0x29425a809f00ee)) (q (w 0x30400b80510c12 0x1de153809e80eb 0x30430480a5096a 0x298a04dc051002e) (w 0x26c38e80b581ce 0x1cec03a84af0b96 0x1ca406080a5096a 0x5e00b80510c12))) (q (q (w 0x1463a28b5f1441 0x1cf203ac7770719 0x16ca04dc48905ee 0x184c39440a589f2) (w 0x1ccc00482d705be 0x212c44740b78542 0x92060c56b0e52 0x31e35f8b5307ee)) (q (w 0x1ccc3a580b70655 0x92c15f40b78542 0x123c34a83ef0ba2 0x2dc244848d0d86) (w 0x29439480ad0e96 0xa0c00b87410152 0x10dc16483d904ba 0x256a052c01109b2)))))) (q (q (q (q (q (w 0x1234241874b007a 0x21643a78689071a 0x1bec052873b1672 0x29600b8741054e) (w 0xafc41082410e61 0xb5c21b872916a6 0xe640a1820311de 0x120c3bb84890e96)) (q (w 0x19bc2f886350e82 0x4e42e140b78be6 0x2b413581a5078a 0x77c1208a4f064a) (w 0x61c4ed87bf0e66 0x39c0a482ab055e 0x1d3c32185f30b96 0x5f40d940c9914e))) (q (q (w 0x139c35486b50a1a 0x12fc1c082710ca2 0x3243a586bf1106 0x10dc59c843b0872) (w 0x1a2405b838d0a42 0x17c43a787df0f9e 0x39c2b68741114e 0x5c05480b78e76)) (q (w 0x10ba064c0a50e3a 0x19341e8410781da 0x59447485210be2 0x1d2c21f84410912) (w 0x2f407680ad0df6 0x2a421b842f01a6 0xf6400884090e82 0x2a600b80c907ee)))) (q (q (q (w 0xb5c18685f90e65 0x1234241874b0286 0x1d3c3848689071a 0x2f606c8165081a) (w 0x2f437d844d020d 0x32400883d90152 0x5c3a080a50e3a 0x1ddc2858732814b)) (q (w 0x2a616b830305f2 0x1c7412088af0e75 0xfe409580ad0612 0x16741ca89ed122e) (w 0xe3434a86310732 0x32605481430906 0x23e399808f149d 0x1c72076c2b5004a))) (q (q (w 0x1cec076856d03a6 0x152076c4550086 0x1ccc29486b31426 0x1561ca8043004a) (w 0x16e44ad8b0f06c1 0x109c2ff866904d6 0xc941138a4f044a 0x9434b87330b0a)) (q (w 0x15438880430e76 0x32409e84a901da 0x120c1c686950c92 0xe64054859d0286) (w 0x15622a82b50e96 0x15b438e82a1011d 0xad439d8a4d0caa 0x15424686950c92))))) (q (q (q (q (w 0x293c1798732811f 0xd5421640a985ae 0x134426581570aee 0x32600882a10b66) (w 0x1154016836505c5 0xcac30980110e22 0x2a40648733149e 0x115401383070e8a)) (q (w 0x131c3a240a98b1a 0x1cca076c35f06ca 0xbac466870902e2 0x13140d1869b0c4e) (w 0x6f40e784ef030e 0x41e34e874505a2 0x1b9c08381d9041d 0x15f428480ed00f6))) (q (q (w 0x2cca03dc7110912 0xd7c1b287450a4a 0x220c088807a820f 0x15441ee8a8905ae) (w 0x41c2d783c504be 0x13d410b8027001a 0x12242be84550152 0x1a243d186950c92)) (q (w 0x154246868b0f9e 0x1ee3888523011e 0x19542b682c70e75 0x1c7415c852916be) (w 0x15602a807b03a6 0x2143a5848911d5 0x1d141b2814301ee 0x9c3888043042e)))) (q (q (q (w 0x147429480c91152 0x15459c80110b66 0x115417a82af018e 0x1ee15488e50542) (w 0x1ec047c43700a9 0x604266827e80f7 0x2a418381da8153 0x1e8416b860d05a6)) (q (w 0x2c3a585510912 0x28d413280ad0582 0xfdc03d873311b6 0x22943d8842d08aa) (w 0x6b455340a98022 0x1a3438885850fce 0x1ec405481d30856 0x10bc452833501a6))) (q (q (w 0x17c2054c011085a 0x1d1454e836512be 0x74c38880d3035a 0x164018800c818f) (w 0x31c368829b0866 0xf641e2845507ee 0x21c2018c011103e 0x18542ae87090c8a)) (q (w 0x14f434682d70222 0x80c3a584890062 0x10dc399881f0086 0xc622a8b3900f6) (w 0xc940f0873f0389 0x13143248877149e 0x183c34c86830f46 0xd943ce865108be)))))))) (q (q (q (q (q (q (w 0x15bc199874506fe 0x10fc21b8433067a 0x3dc24480110882 0xf641e2800d0082) (w 0x10c101874b077e 0x2ce41fb8031086e 0x1ec39986fb08aa 0x115459c8027056a)) (q (w 0x2a7416b8acc8063 0x16606980f50432 0x1b443218111147d 0xe1a02cc059149e) (w 0x2ec00b80a5118a 0x1c8a05dc00d0616 0x2e05d82a10016 0x1d0205dc0630a99))) (q (q (w 0x2e00580bb00f6 0x133c3a5407b8b8a 0x5943a786890bee 0x6ec21b807b01a6) (w 0x240038709026e 0x9a003c1110016 0x1e0058007025e 0x1caa03dc0270015)) (q (w 0x153442b80c781e2 0x24003807b0422 0x1e00882a10016 0x153442b80f5018d) (w 0x2600b82110022 0x1a2408081410719 0x259c2f9874f0bc2 0xa6a005c0d90bf2)))) (q (q (q (w 0x1bea03dc81f01ea 0x4bc384800b0daa 0x1c39980090222 0x1ec38e81bb086e) (w 0x2600882111072 0x26ec05085290b69 0x7b419a87e70e22 0x3dc31284470dce)) (q (w 0xd7c241868d16be 0x215c06985471186 0x2ec006848108f6 0x844008800900c6) (w 0xb5c3064009802e 0x1c443be83e90e12 0xee433b808507e6 0x1e8c33186c1143e))) (q (q (w 0x218c22f88eb0cfe 0xc43a580fb0912 0x1ccc20480550406 0x10c19a800707ee) (w 0xd945af833306fe 0xf141df856f0e8a 0x1d040088433085e 0x44219833d0012)) (q (w 0x1d040478009004e 0xae45af400b8012 0x24003802c8023 0x3b422f402d8e5a) (w 0x19dc13883eb0a12 0x1a2431983e30772 0x17c43a787df0f9e 0x34c20480fb153a))))) (q (q (q (q (w 0xe1c05240638912 0x18c01880f70152 0xfdc02182030e96 0x1c44016802700aa) (w 0x243a0800b0e5a 0x21416b80588013 0x74c07a82190e22 0x1c399800b0012)) (q (w 0x2625a84b2800f 0x1c0a005c51f1441 0x121c3ce402788aa 0xa2a016c83507c6) (w 0x1ca44d38643048e 0x106a018c45d149e 0x160401540558746 0x18e3878b0e80b3))) (q (q (w 0x30203dc4b5146d 0xa34122408f81b2 0xea432186310386 0xc6436284ad0d56) (w 0x2963a2856b16be 0x29416d81bf0061 0x15ac14186090e8a 0x212c06080e30e82)) (q (w 0x1fc2dd40318e52 0x75c38f40a587f6 0x2ee52c871c8153 0x2c72060c6430649) (w 0x9d40a840c78652 0x3260d5819b03ae 0x1ca4076c123009d 0x2d7c13e8a6d01e3)))) (q (q (q (w 0x212a07bc5230e22 0x1c402787090e8e 0x1c443a08b5f0302 0x14dc07840718a46) (w 0x1c4407b8071030e 0x12d45af85230e82 0x2ec161407184a2 0x1cc3c085f10c6a)) (q (w 0x64c0de821f054a 0x94411f85b113a2 0x12d43a087290246 0x120c4d2874a81e3) (w 0x3de25a87410912 0x61c4e881d501e1 0x3c60388b5f01ee 0x122c06789570e11))) (q (q (w 0x1c440788b5f0e82 0x12d403884830a46 0x33c4e6818680e3 0x6c425a848301ee) (w 0x1ca408889c0819f 0x1a243d188bb08c6 0x2bac585835f07c6 0x2d7c2d881f3046a)) (q (w 0x13a078c5230e22 0x1ca40ea89bb0222 0x33c078818701da 0x148c3a087110362) (w 0x1c412884b516be 0xebc1c1851a809f 0x1c625d8665076e 0x20c067c11d0b75)))))) (q (q (q (q (w 0x68408a841d097e 0xc9c31084bb0b9e 0x1294344863301db 0x3b2078c441087e) (w 0x109c1c584850772 0x1a24374863301e2 0x3b60278251094a 0x16c44ab86b9018d)) (q (w 0x61a063c4b5047e 0x1d2c06382a5134a 0x123424184b500ea 0x2941e34075871a) (w 0x59c0b2808301aa 0x31e04183c6814b 0x59a06ac11913aa 0x45432e40c7818e))) (q (q (w 0x3c0b4891b01ae 0x212c3938955031e 0x5bc20481110246 0x12d407681a10542) (w 0x2961dc80a481e3 0x294078c0f1070d 0x1dc433087a30dce 0xee403a86950d12)) (q (w 0x14203ac4b5047e 0x1c9c4aa818f001e 0x12d408881231096 0xddc050821e801f) (w 0x21406987110336 0x16c4376816500e6 0x2861c586950ee2 0x1b9c050800f070d)))) (q (w 0x1984150816f096a 0x3b403a838b0d12 0x8a43938710801f 0x1a54324832500eb) (w 0xeec222838b0246 0x3b4150816f001e 0x1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4206339583997645340719),(2,27202970889757340920266758),(3,14429937778),(4,986407080079573106),(5,1504261105521393678),(7,8228216231405766246425),(8,842273197621395567),(11,1794195),(13,227076599054383),(16,34563984847754646280370220166768894092),(17,9335110967620485316765),(18,139102583791803),(19,4243246582945892982806),(20,1004398935513636999),(21,128657826734194),(22,15054128481248976838681),(23,896319142465953906),(24,8634058113477136359479),(27,8228234247457905778832),(30,139102986281074),(31,2141111125762285635662218743189460865559904282),(33,121510666362994),(35,123624987976077015267860498),(36,1288183430961635347),(37,1842013481092661254),(39,14967038063),(40,1504330924509757454),(42,103367511405016791291969551),(43,8781708649256550039720),(44,15705301115),(45,1135009371148263438),(47,106115354804248),(49,8781492448433601126542),(52,76472122120488911333630093),(53,1523835),(54,117270306039656601220767833),(55,14966702233),(56,549504033107845134),(58,824194469829419025),(59,963870933759475827),(61,8670960626972463702155),(62,8191340772501538603022),(64,495446542653251643),(70,15772065906),(71,981886981066121241),(75,193519885615129),(77,562999986569617467),(78,224323995410520),(79,963853891329245299),(84,8781713157805120544907),(85,106114617417873),(86,139102315233394),(89,5111697116492337439630886764953690),(90,1396179112242405431),(91,8043744249133475774482),(92,954879131560116373),(93,102266796138547),(94,4206267524754071306265),(95,4501298320399858376726),(96,27649384496),(97,1499160),(98,175938772410427),(99,104582635452240126265589786),(100,71032620118590875820753071),(103,1751950284638208006),(104,14362787959),(106,104582635452240126265589789),(110,626434536322253758437924462617),(116,118477903405421912725274630),(118,122609975869465),(119,6863013050369298194547),(120,454664766630740246387490682660614823960601),(124,117657945956491),(126,130869503854043088608698382),(129,15704932475),(130,8080642294766592663666),(132,238052656554043),(133,1135035763588489303),(134,39050595895799290450817522220720341082),(135,534852967607865303783185719431),(138,224851805790218),(154,193528409030748),(159,139103859089627),(162,65891770380794551480049686),(166,128657491361818),(167,2535593389066406164736285002391578),(169,8670938089180433309847),(176,105565599793213),(181,856757880895147315218327724051),(183,122608432373824),(188,12765696396991528583227),(191,222104838832168),(193,8228234245809510752371),(206,8228234247457905770584),(208,19193880587),(213,1004403334030155946),(218,1818799),(219,12282331304),(221,986407080079450226),(224,10588931046252271378454),(229,70730388533078430749868174),(238,13023932801823774793783),(241,157784281145373),(244,7707625171273973726472114388213832),(251,1581080),(253,777463221299307890986755350554),(255,67078128525338),(257,139102986633330),(260,130845172359183),(264,120410953375858),(266,129205905178738),(269,130576975575707475910459406),(278,98412129607727),(283,106114953126063),(286,106114483200145),(287,14967062642),(295,2654096330941412020361448472803481609917095991),(296,14967038075),(298,129207180558450),(304,104576584920183399508426811),(306,124258908258418),(307,6863013045421294633075),(310,105562780344367),(315,562999985562935318),(316,10551956494959820333079),(317,7932937721842857205875),(323,14564384792),(328,1396207701625069590),(337,2474746158743408354146031400763402),(348,1058448728984510578),(349,92919940923530),(350,1292601820518555707),(364,8634076146022420430995),(371,1058448728513536015),(372,9003033547145962250450),(374,986406530055766216),(386,11544101017),(387,15772442738),(388,968389382297419890),(389,842271545871089778),(391,1139531664151781490),(393,124258102993071),(396,549504033107746864),(399,3712052376356337349345442009399310),(401,292766964349321230),(402,21475369008),(403,15053092668180102078489),(404,15705333875),(412,792368073669318855701794308106),(415,8191322759208849825927),(424,124808731189362),(425,130857051955366),(428,1058466320365084786),(429,130856447975590),(430,9866182799),(433,129205167104175),(437,62870636662092568835793031),(443,100617462079638),(444,3283862732437419278342),(446,1581110),(453,23623041104),(454,23623073880),(455,292766964282376209),(456,1103501769634365555),(457,453138950417630017645032464410),(460,16980549746),(464,1139539913106628722),(467,70728875593782772762066986),(468,531485235276636174),(469,842272646657949843),(480,1058463571317407858),(481,1067475719515660461),(484,120410819158130),(485,995415928601813106),(489,827030392630063734070042034193),(491,120410684416114),(496,14020088513050138345532),(497,23623073872),(498,128654806835287),(499,579423041849184339849221587059),(500,14020088513050675216444),(506,864795044787617948),(509,213311497658440),(510,12081045675),(511,15234646127),(513,8338914727845095194738),(517,1058473470210654343),(522,100065222246415),(526,549504033107394574),(527,97316376158230),(551,14564294809),(557,56219552149119477031116847),(562,8375790186200640438386),(567,48383880544278),(582,193522435842136),(584,67103426741923787801411699),(591,9335106464020656914632),(594,227057339383918),(598,237502699847790),(599,230905630081134),(600,228706606825582),(605,235303676592238),(607,549504033107427350),(612,8191336272207493537907),(615,1139531116812361842),(621,175926223003701),(628,33247858386374253621886990),(630,1139534963089530994),(632,549504033107935312),(642,67078128525334),(652,1860049875405463639),(653,549504033107968080),(665,4612203982416341590030),(668,7545972485668694524207276902482002),(673,1098993770350174322),(674,115461271756914),(676,36876591425276533602140186),(677,8670816494190054449266),(679,4353913519544891490351),(685,124257096343666),(687,1139528917520367730),(688,15975952320762193911830),(695,15772344434),(697,4501537039220407377946),(704,15704481907),(707,981884784526180375),(709,6936818044912748806259),(712,50033148010510),(713,129206173671538),(714,4243246565901516333082),(716,1017933924591100018),(723,7785363769252576936051),(731,4612203968122623287318),(733,213856219643910),(734,71939720181062681064751242),(735,216055242899462),(739,224851335921670),(740,224853617901608),(741,3449143),(742,3481903),(743,3514655),(744,3547451),(745,9039467613147485446204),(747,3350797),(748,3481873),(750,3350805),(751,552185941804948060945247436915),(752,3449113),(753,3514649),(754,3547417),(756,3318043),(757,1425423),(758,1288149352678916118),(763,193522435817501),(764,292766964819116057),(765,71939720181063231424790694),(771,3186983),(773,3186987),(775,3350827),(776,8634076146574324047986),(780,3547439),(782,3350833),(784,213310893555784),(785,157236001693713),(788,130857655672946),(790,36876591425294127935930394),(792,3547447),(793,23623065677),(794,3416379),(798,58829979230222),(799,3350845),(800,29058670640),(804,3547457),(805,3187015),(807,183623408468015),(808,222656742391880),(810,563014831990071384),(811,224306009833544),(812,563014831990071376),(816,3383631),(817,3481935),(818,3514703),(822,35737349341198),(823,3449175),(824,3514711),(828,175938773155905),(829,2842945),(830,409872651033993230),(832,3514715),(834,999917328870596743),(835,1071962826737049773),(840,3514721),(847,139103791939698),(848,1818670),(849,175926223003677),(851,76472675504797274000932979),(853,36876480744811541320515610),(855,3416435),(856,3449203),(862,1053958323832209555),(867,4503237196296023422879139034226710),(869,36876480744827486386831382),(871,1139538813057982578),(872,842273745968218226),(873,6899902032168378056819),(875,36876591452328371358941234),(876,972894631594877042),(885,124259109847154),(886,48383880544270),(887,117659959230487),(888,1098993770282803314),(891,12214788211),(899,157785757712409),(903,8781492448434943303822),(923,1842148177844117544),(926,175930249584699),(935,3383583),(936,11806988160103835877441),(938,68725382848541),(943,19193315345),(952,3547423),(953,14630740083),(955,14631010397),(960,157236270161934),(961,11142315338119512449038),(971,127558516924591),(974,224306345377817),(977,3383643),(984,102814874558598),(989,1071985915743019023),(996,100617260753046),(997,139103053766856),(998,157236270161942),(999,3416445),(1006,1589831146970595342),(1007,3416411),(1009,3320675157441081655311),(1012,495439944173699086),(1014,127556637876399),(1015,100617059385486),(1020,8781492448984833335435),(1024,1071985917487980717),(1029,12550840474),(1033,91277958146518317667762190),(1037,139102985822269),(1038,9335052420824927125704),(1039,102816619585650),(1041,183623811121199),(1043,1071960626908471438),(1044,11585073225236054728730),(1045,11585037213481465954351),(1049,157236001628185),(1054,7084401006900703273116),(1056,8080516178031825715357),(1059,4058499894839557144590),(1060,414379548592275504),(1061,14631256091),(1062,1585334694974251033),(1067,999919527894032538),(1068,157236001456153),(1074,3357685765020355543055),(1076,139104597278893),(1077,8634076146574324023500),(1080,175930249584669),(1089,1558314196654440474),(1093,9335124487216131956941),(1099,1139544861848600780),(1103,12214788183),(1107,157236001693722),(1108,1925342),(1111,170430141227058),(1123,19193348113),(1124,190222692999197),(1125,1842129483595890698),(1126,1842040971433844776),(1129,8781492448434943303819),(1131,1071953480082833547),(1136,1139531116678127770),(1139,1581228),(1146,8781442908838840983698),(1149,1139539363350806728),(1150,68625898522088102642450012936014880810),(1151,1139540462795325640),(1152,999917878961135639),(1153,4612217503660919709744),(1157,139103053611165),(1158,1139540461520126109),(1160,130857052070089),(1164,157236270161967),(1165,1504330924509675534),(1167,8670960626972128403595),(1176,1139539910891774106),(1178,999920078253408331),(1180,121510733349021),(1182,122060220735638),(1183,14564384972),(1184,999917878961954951),(1187,70126036465887687812391086),(1188,1139539913106481325),(1189,139102986395829),(1195,1139539913106366621),(1196,12282396844),(1197,1499308),(1198,1139531665762648237),(1212,8191340768109532520602),(1215,157236001693710),(1217,4317051572538923614260),(1223,1071984267952054407),(1225,1004420377198420115),(1233,6973711533054328791094),(1234,16980345013),(1235,128655075172406),(1239,224854087524358),(1240,175930249584693),(1241,1747432393037717551),(1242,222657211752454),(1244,1819489987075645487),(1247,124259243778183),(1252,157234122432526),(1253,1927607718643613761),(1259,986391134678147211),(1273,12483526683),(1276,139103925928117),(1279,824256600088977543),(1280,102816283992218),(1281,1071980970490773638),(1290,8781492448434943377550),(1301,129208187142310),(1313,1558304301117038618),(1314,8191345281055680061597),(1317,15772401839),(1318,1425519),(1319,21475369020),(1328,8781442908838572515472),(1333,9334894775043940892811),(1343,71939166783244619765596315),(1348,1711436585662898236),(1355,224306345467980),(1358,19193520150),(1365,29058670652),(1366,222659493994568),(1370,1071980970490773647),(1372,213858971246598),(1375,8670987650767372263578),(1378,213858702778378),(1379,6493974569610130817105),(1387,139101174472872),(1388,6899861494274374975636),(1399,128655343083563),(1403,1017936124822610099),(1404,139102919499964),(1407,1504262753647468558),(1408,157240296693789),(1409,139100906021032),(1413,1179729),(1415,1409177),(1425,16912711773),(1428,238050106269721),(1432,118209782145162),(1436,14362542169),(1445,8634076146574324023435),(1446,968376736504135827),(1455,1917039),(1466,3283912300070531317766),(1467,1818735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559922 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc407e878100e9 0x1d603c82a102de 0x26404a822b00c1 0xcec2fa80330bb2) (w 0x11642eb864b118e 0xf8c01683670c42 0x1a5457f83b10c66 0xeec03c85910cce)) (q (w 0x13c20483bb00ea 0x10fc07682a102de 0x1d42016c00f0882 0x5943a786430336) (w 0x21403f871106f2 0xce3f4848700e6 0xcec0198121019d 0xce22083fb0c96))) (q (q (w 0xca40e680c9030d 0x1fb418981ab0372 0x71a030c4b5047e 0x89410989b909b6) (w 0x19b411180610e22 0x2c19a801f08b2 0x198c32183b1075e 0x5a42fa874f0b9a)) (q (w 0xcc000808301ae 0x3b4150816f0b62 0x182c3288409009e 0x10fc220848707f6) (w 0x3c4373400b801e 0x198434a8771096a 0xb422080c70d12 0x1dc425a823f001e)))) (q (q (q (w 0xf8c34487a30d2a 0x4540b2400b8016 0xb0c394401f8342 0x144428181bd03a2) (w 0x1d2c152829f030e 0x14d41af81e90e8a 0x118452184630a5a 0x17c431a87df0f9e)) (q (w 0xedc3ce85b1003e 0x10fc220800b0972 0x8fc12880ed001e 0x84c117401f896a) (w 0x5f40bd81c7064a 0xc8c0f383e08067 0x190c4d888cd02fe 0x5a42f887cf0e9e))) (q (q (w 0x18401a80fe80c3 0x17842ee89b10196 0x5a43a786430be6 0xecc1b28032806b) (w 0x9bc07f80150026 0xc9452781e505de 0x17343318643006a 0x17cc2fa874f0bc2)) (q (w 0x4542e3808302d2 0x48c090811d0232 0x5bc0168251003e 0x12e402780ed0542) (w 0x183c220843f0ca2 0xedc3ce863f0c3a 0x15ac38e800f0016 0x1d0425a823f01da))))) (q (q (q (q (w 0xa9c37d800b896a 0x4e48d8740801f 0x5625f8279018d 0x641a585bb07f5) (w 0x47422c83ad075e 0x19d422140198342 0x924147401f87e2 0x20c0b1801f0b76)) (q (w 0x102411f800b00fe 0x94402784ad0c62 0x12c32b401f896a 0x1c41d780e301be) (w 0x19941f8801f083a 0x94428d84f10976 0x824149401f809e 0x12b431882470632))) (q (q (w 0xb40318724805b 0x58c37182af0e5e 0xd2c1d8807300f2 0x1bc2d88019003e) (w 0x12d411f800b0df6 0x19942e784f10a36 0x7e02782510976 0x1bec2d8806300dd)) (q (w 0x167c3a1402d8016 0x1b5c16b858f0aa2 0xb439282471052 0x8fc20486e3079e) (w 0x120c25685d1096a 0x231c278851b07e2 0x59c03984bf01be 0x13c12884bb0b9e)))) (q (q (q (w 0x130c29c402d8cd6 0x1b41a583ad08ae 0x1adc016865907f6 0x1fc2e385bb0d36) (w 0x12fc0b380e301be 0x173c25a823f003e 0x12bc35884bb0cca 0x13c278851b07e2)) (q (w 0x14241d3401f84a2 0x1a9c2d081bd03aa 0x3a2016c4831346 0x206c36b40338b7e) (w 0xcc05883cd0a92 0x59c041802d0e26 0x68400c8721097e 0x1bc00f87190cb2))) (q (q (w 0x8fc005800f0df6 0x173c2788409096a 0x146c24184bb0cca 0x3c37b804f04a2) (w 0x1c7200cc4b5047e 0x1ddc06a400f801e 0x43c3d8401f8e12 0xac456c8186805b)) (q (w 0xb400680cd0756 0xdac22685b10ff2 0x52016c06f02da 0x12ec34085cf0772) (w 0x88c18c40158ad6 0x54425802d0067 0x2c2c00f82af0e66 0xee41da800b0df6)))))) (q (q (q (q (q (w 0x12ec34085cf0032 0x12d411f800f0ad6 0x12d43a0804f04a2 0x3e1b889788017) (w 0x6610f83fd0441 0x53c4d883b91305 0x122432c86551512 0x12c43e7857305be)) (q (w 0x18b200fc4a50c86 0xb600584bf1202 0x1aa01ac11d097d 0x11a025c0591292) (w 0x2ce2023c0e10822 0x2c25b404f8016 0x1b6434818680c7 0x190c39e4075934a))) (q (q (w 0xac400854a80ff 0x1514239880a812b 0x286005873a8133 0x1a7a052c13314d5) (w 0x18a2058c203027e 0x32601580c78b62 0x1c42065c0450671 0x272066c6951652)) (q (w 0x190c34484db0b92 0xc8c3a78225044e 0xb7c06d80851066 0x10743388054819f) (w 0xe2a02ac4f10976 0x7040ee8169074a 0x2c2b4873a81ab 0x3a6035805481c3)))) (q (q (q (w 0x38405080ed81b6 0x11ac49840f1809e 0x1c42025c0590096 0x15e402a40f785ce) (w 0x190c06540fb8e96 0x12fc20e85e30b9e 0x1dcc39784bb094a 0x3f606d80548197)) (q (w 0x2134241894b030d 0x5a441980f681ff 0xaea07bc0db10b2 0x3fc27284df002e) (w 0x1d3c344804b0b62 0x120c48f805901ee 0x106c42683c5066a 0x1d3c33786890832))) (q (q (w 0x36c02780f70be6 0x32c07880fd00b2 0x38405080db004e 0x28406d80fb009e) (w 0x2c2013c04f01c2 0x1f2c056829506b6 0xa940db803d08ce 0x2bdc19940cb8b62)) (q (w 0x11c413286eb01c3 0x3c6183859306de 0x1f8a067c0cf0e51 0x179439e81690092) (w 0x11bc34a86490ee2 0x1263aa80db012e 0x72c04380890019 0x33c38880170336))))) (q (q (q (q (w 0x13c07880491616 0x1d2c22a80a1004e 0x9c065816f12b6 0x15c44c7404980c6) (w 0x4cc2a1800d005e 0x256c500813108e6 0x16c40318049103e 0x604159402f804e)) (q (w 0xbc44f80a08093 0xbc02780e8805f 0x12fa04bc0a101b6 0x28040888475012a) (w 0x18c4ad8097103e 0x28406d80270b62 0x9c11f4095805e 0x32e04c8186812f))) (q (q (w 0x324074c04f00a9 0x3b406d80270196 0x13c050802f012e 0x32404c80488193) (w 0xbc04a809701da 0x9e013804f0142 0x27a017c2910ac1 0x9c024c5ad0b56)) (q (w 0x2345af40958016 0x25e04a8027011b 0x1bac13280e10219 0xc1c02b836f08e2) (w 0x26622a85b1018e 0x9c04b8a4d16be 0x1d2a013c09500c6 0x167a025c5790096)))) (q (q (q (w 0x14ec56b87cb0aa2 0x137c26084e509c6 0x91c149818909c2 0x1c7419a86af0c62) (w 0x1b2c25884ad0e52 0x13c2d8802500d6 0x2c150873b0ad2 0x15e437780e8812b)) (q (w 0x2c150873b0ad2 0x2c37780950e96 0x25603180270542 0x9403580dd06f9) (w 0x2c013873b009e 0x1a1c06685f6804b 0x13c2d8819d0dfe 0x9c150800b0e76))) (q (q (w 0xeec383875e812f 0x61c11e8096813f 0xaa404f86dd055a 0x2c377873b0ada) (w 0x1543a580270542 0x2c377873b009e 0x25401280270542 0xd6455f402580c6)) (q (w 0x31c18380cb03a2 0x254012802b00d6 0x2c024802580c6 0x13e0638b5e8093) (w 0x11c40e68233049d 0x148c38e85930e22 0x13c0c38b5f07fe 0x16c40318049011a))))))) (q (q (q (q (q (q (w 0x2c01382a10e76 0x9637d80250b5a 0x92013c6550df9 0xc140124049854e) (w 0x13c01987ba809f 0x1cec2b4841d0b62 0x1ccc01282b10016 0x1c7405d82928067)) (q (w 0x18c402781cb0312 0x1cc01282b1095a 0x1cec2b4841d0066 0x28540c340338016) (w 0x1cc019804f9016 0x16c425f841d0222 0xac4005873b0ad2 0x39c38e4033804a))) (q (q (w 0x1bc005873b0066 0x13a019c0250092 0xd8c0c3404f8b62 0x164035804b0562) (w 0x9403780330ee6 0x12e14e80248067 0xf0c11a80a90115 0x12c2ef81870032)) (q (w 0x60c0778a030652 0x9400585b1056a 0x23d4369404b8336 0x61c2c5801703e6) (w 0xac42d8836303aa 0x1243948b5f004a 0x94025806e80b3 0x1d2a025c00b096e)))) (q (q (q (w 0x2fc38480230b6e 0x9415885ab0e66 0x91c005873b01ce 0x10dc38e8b5f00b2) (w 0x39c06a87328047 0x1cec2d680230e3a 0x1bc02c804b0016 0x2c25b8033004a)) (q (w 0xce00b800c8047 0x10740888073009d 0xac425d85cf02ca 0x92025c02501ce) (w 0x8e011804f855e 0xbe2d88631005d 0x113a02cc2ab0049 0x94058803d0946))) (q (q (w 0x1ac15380b30046 0x2c22a8059030e 0x22e0318023004a 0x8e401483c10bf5) (w 0x2c2d881810326 0x22c012806f0046 0xa60318025006e 0x9403780e7005d)) (q (w 0x1b82017cb5f095a 0x1c742e7802f0c46 0x1cec5af80d10976 0x1bc04c806b0016) (w 0x1640118049004a 0xec563402f80c6 0x5b4241893907c6 0x1cc413815c806f))))) (q (q (q (q (w 0x16c4453897f0222 0x173c348871d006e 0x8d45af889f0976 0x1cec017816d00ca) (w 0x1bc04c806b0016 0xa40118049004a 0xac40318059030e 0x1a2410d4029804a)) (q (w 0x1d7c03c874f0ee2 0x1f741c5402f8776 0x3ac4c986d0806f 0x207c4eb89ff001a) (w 0x9403780230016 0x8c15c403b80c6 0x12601d802500de 0x16b42b6802f0db9))) (q (q (w 0x269c20a841c805f 0x1bc008804a80b3 0x2c01d873b004a 0x16401180490056) (w 0x2c01d873b005e 0x8c01480490056 0x29fc1858a008023 0x234c38782350112)) (q (w 0x1bc01185b10392 0x92017c063004a 0x44012c02f161e 0x105c01b40118052) (w 0x11c54b402f8826 0x272c03884f10cca 0x1b7420a83bb005e 0x1c544d3802501ce)))) (q (q (q (w 0xec39d801101ce 0xa4024802b0016 0x62005c04f0046 0x118a008c19b06ee) (w 0x42011c51b073e 0x12fc0b380d300e6 0xe4a012c4bb0b9e 0xd74133402981a6)) (q (w 0xb7c01482768057 0x15bc39d40298246 0x14a4012402f81ce 0x440a987ee804b) (w 0x7fc0128710806f 0xac2948010804b 0x125c1f140118336 0x1e7404e402b876e))) (q (q (w 0xac1bc809c8077 0x45439e86470d22 0x10dc1e9404781ae 0x12ec27887710cca) (w 0x2a5a024c00b095a 0x20c34489af0056 0x107402a84a5097e 0x3c176404b8afe)) (q (w 0x13e005812d08f6 0x16f202cc4290b4d 0x27202ec7ef00ba 0x1be4658063952e) (w 0x2c02024c3bb0091 0xb7c08b839303c6 0x2a5c328806080f3 0x18620984390972)))))) (q (q (q (q (q (w 0x22625286430d45 0x21438481e31391 0x23600581b48117 0x1b1a04ac0e302d1) (w 0x25e00584bf0222 0x12b439481090e95 0x1a0424580228133 0xdbc40e40238976)) (q (w 0x195421b802c813f 0x78c0b3402d8912 0x2a600588a88143 0x62059c84b0299) (w 0x2ee294829f0336 0x1bb2059c0a90165 0x13c205fc0851096 0xda063c71d0ad6))) (q (q (w 0x440698a61083e 0x1e5a008c5250336 0x10ba008c0110652 0x32602c80871662) (w 0x66c19483130176 0x5205dc00b1496 0x58200ac7411096 0x190c52782d7121a)) (q (w 0x61c48c85110e9e 0x138c065c7410e52 0x20aa066c71109ca 0x17c433e86350a6a) (w 0x1d14042891906ca 0x212c01280d58e52 0xa7c05d8711019a 0x1ac3a080150e3a)))) (q (q (q (w 0x2ad400c40cd8166 0x14a4525819b0652 0x15a422d40d78016 0x35e14f80d681b7) (w 0x35c00ac0150e39 0x1ac3a080db0e22 0x15d406680d78e76 0x1d0406580d4819b)) (q (w 0x1c4442580250197 0xa94264806b0176 0x15dc2b280b30016 0x2ee0358015019a) (w 0x9414f82a50195 0x234388806b1096 0x1ac00a80bb0892 0x324270401581ae))) (q (q (w 0x292c0cd83290032 0x14200cc00b0a52 0x24642fa86631152 0x1d0400580850e52) (w 0x6614f80190e22 0x2343888437017d 0x104441140198032 0x173c54e866509e2)) (q (w 0x1a8439d85690976 0x66005806b0032 0x61c48589570061 0x165415582b102c2) (w 0x1ca438e808f0df6 0x6400584c91096 0x31a012c0b3002a 0x640358025086e))))) (q (q (q (q (w 0xea2012c0b3002a 0x1c640b5826110ca 0x12ec34086710b9e 0x212c45340318ad2) (w 0x12ec2e787290062 0x15a4278843b0872 0x5400c80250e76 0x14ca00ac0b300d6)) (q (w 0x1ca416f80290bd6 0x6603587410e96 0x1ca438e82df0b29 0x5400c884b0e96) (w 0xc1d08744802b 0x6d41018711127e 0xe00582830086 0x1ddc01e830f12b1))) (q (q (w 0xc39d80810906 0x1bea001c7410e52 0x80c21b844d017a 0x15b401a40198086) (w 0x6439d80b701ce 0x1d04394812300d6 0x1cf2001c0030e3a 0x1e041cf88830cf6)) (q (w 0x48c3a5801f057a 0x25200cc7410e52 0x26c3a5401f8106 0x1ac00180190e52) (w 0x102a001c0150e82 0x13401f4015833e 0x11f44f9817700a6 0x2bbc0068371009e)))) (q (q (q (w 0x15c403640198016 0xc27187cb053e 0x2c2d94025854a 0x27cc05087088053) (w 0x8201fc4a70063 0x14542d0831102ee 0x251a010c8fb00d2 0x61a026c00b0892)) (q (w 0x861da8b0b0042 0x27cc00c80f5063d 0x14542d08311107a 0x1c440358aef030e) (w 0x1f2c47d829f054a 0xf7c00581b5009a 0x1343e5802100fa 0xca41528025053e))) (q (q (w 0x1c4415380850152 0x2c3948003036a 0x8649c805a8033 0x13c01985751281) (w 0x2c271802100b6 0x21401b87108043 0x86292802100e6 0xda012c08d0e21)) (q (w 0x149413d800d010e 0x24f414c8a2a806f 0x1ec0058939067a 0x146388808500b6) (w 0x3402880370021 0x640108015002e 0x1cc02e40118006 0x4b449c832308f2)))))))) (q (q (q (q (q (q (q (w 0x235c06987090446 0x3413382df00f2 0x138c03580170e96 0x164005819b0a52) (w 0xca40cd827b0626 0x8649c8030802b 0xcc598819f04cd 0xc40278037802e)) (q (w 0x1c4404284e30042 0x1ca400c8011002a 0x1d3c03f40158006 0x1bec0208047153a) (w 0x1c44153874b006e 0x4400a83290f2e 0x4639480030032 0x5639d856900ed))) (q (q (w 0x26bc031401980d6 0x1d2c025802b01ca 0x460088018806f 0x1c4200cc4cf0161) (w 0x1c24045874b00f2 0x11e00c806b0796 0x12e196832f0209 0x1a140238b4b0065)) (q (w 0x11e005856f0422 0xd4c19983c90db1 0x954006819f042a 0x156c02b836f06ea) (w 0x149418382a50b32 0x18441538452809f 0x2c058804f0f96 0xcb401f889680a3)))) (q (q (q (w 0x234388808500a2 0x3a028c04f0732 0x244007c00b025a 0x5b405380a30072) (w 0xee403080cf0df6 0x2aac34a821b076a 0x1b9c111822700ce 0x26416f838f09d2)) (q (w 0x2143a58aef0062 0x1844199837f0e22 0x23438880850042 0x144027873b00d6) (w 0xc3948011008e 0x104c19140218016 0x235c11188491206 0xc63a5803305be))) (q (q (w 0x1fbc10f81eb12b5 0x1cec241803100e6 0x3e2018c19b0a52 0xd4400687c9054e) (w 0xd04018886b07ae 0x138c19687970fda 0x1841c640318016 0x2aac34a821b0056)) (q (w 0x26416f84e9044e 0xe6042874b15de 0x131447e8643149d 0x2bbc16f8aad0d32) (w 0xe424187450e96 0xd1c01887110016 0x1ac02780510042 0x1ca400880470e76))))) (q (q (q (q (w 0x172c05a40118006 0x52c1fa4021895e 0x23841ea84070a22 0xccc47f856315f2) (w 0x149444589110f96 0xe600582e88063 0xe4224809f127d 0x14ec29f8551078a)) (q (w 0xe600584c10652 0x1494445893f0061 0x1c24007800c8063 0x24443e588fb002e) (w 0xe40448529137e 0x3e25786b1048e 0x46c01f89350545 0x7fc0428111023e))) (q (q (w 0x1ac204800f0e22 0x91c01c80310016 0x1bdc25786b10e3a 0xc008806b0e52) (w 0x1c740108728801f 0x1ac007873b0ad2 0x4438e400f8022 0x129432180c48043)) (q (w 0x8403587290ad6 0x120c2e9400f801e 0x6ec0068b4b0de2 0xc1c108806b0012) (w 0x643a582df002e 0x4442fc400d8016 0x113449f86fb10ae 0x8443a582df001a)))) (q (q (q (w 0x100c394800b0032 0x3c00880030e3a 0x12fc01b8728801b 0x15b4252868901ce) (w 0x15b404b84370162 0x3439d871d01ce 0x3c008800300d6 0xa1441587408007)) (q (w 0x18d42e687451026 0x2a7404285f10bea 0x15bc00581b50e22 0x3e2468740801b) (w 0x1f342f680ab0dc5 0x5e01e88e68023 0x204c30b86650025 0x10cc19a86a1010a))) (q (q (w 0xa1c005874501a6 0x3401780d90512 0x24c0088710801b 0x12ec2e78145153a) (w 0xabc2c3401180d6 0xa8421783c502f2 0x34c03584bb0d02 0x9c2c340198016)) (q (w 0x1d1400c8437089a 0x34008802f01b2 0xa8402180170e52 0xd43198b74801b) (w 0x173c3928055003e 0x12ec00880450d12 0x15b420e84bf094a 0x1ac006873b01ce)))))) (q (q (q (q (q (w 0x48c016400d86fa 0xa8415785870dfa 0x9a417840178ee6 0x874011863b046e) (w 0x6f40f08529158a 0x1aac2ca80730e22 0x48c1d481a11232 0x15ac25d85cf063a)) (q (w 0x5c3b987410b1a 0x39c39d856b01b2 0x46006856b0022 0xd42e3832700bd) (w 0x5e25d85cf0342 0x7c00b80d900bd 0x12ec2e780110e4a 0xdf400687730ad6))) (q (q (w 0x62c0f28230801b 0xdb42a788130f06 0x47c32f861b0546 0x7fc03889af1572) (w 0x1f2c49a4011810a 0x2c19a833d0c9e 0x2340088710802f 0x186422a831d048e)) (q (w 0x12ec2e7801f095a 0x15ac035873b0092 0x39c06f80d900be 0x14143504011801a) (w 0x2c035856b0022 0x1cec14380088023 0x3406980e701b2 0x7ec40940098022)))) (q (q (q (w 0x1d14088872915de 0x12c184830710ae 0x18d42e682110806 0x15b42f885f50e76) (w 0x214004841d02d2 0x6d438882a100d6 0xdf40058011001a 0x10ca004c00b16ee)) (q (w 0x2c21a400d8016 0x66005842c8023 0xf9a00fc00b1489 0x2c16c40218016) (w 0x9e005833e8047 0x1af2005c00b0921 0x804011402d8402 0xbe100804c8047))) (q (q (w 0xa018c32f093d 0x24399800916be 0xcc401840038152 0xbe271802e8013) (w 0xa018c02b0075 0xbec0014035856a 0xe60978002806f 0xa01dc2cd0005)) (q (w 0xd4092403d85a2 0x10e40f8002807f 0xa022c2ff0005 0x13b4001402d805a) (w 0x7e00f8002808f 0xa002c0350009 0x21040014035969a 0x8e01180028093))))) (q (q (q (q (w 0xa025c6cf0005 0x1194001404d8da2 0x1465818002809f 0xa003c0070005) (w 0x1140c34003814a 0x2140124037806e 0xcd400b8012808b 0x11340064017804a)) (q (w 0x12ec33286fb002e 0x59c08880d901a6 0x39c39d84ad0ee2 0x15ac0128523083a) (w 0x2a438e80450b02 0xd944388004802f 0x3419a864f06d2 0x34c3a286fb089a))) (q (q (w 0x1607180d901be 0x199400281f70e65 0x1cec3a581670c92 0x36425d85cf12fe) (w 0x160429184ad083a 0x9400b856b0152 0x1638e8025010a 0x167a006c95d004d)) (q (w 0x64005839107f2 0xd426b80108017 0xca008c0f3005a 0xc00487cb001a) (w 0xe02889f9030e 0x2c485895d127d 0x4c46483350e12 0x1d043a286670d06)))) (q (q (q (w 0x16840f8803c8013 0x1c240b3890b0222 0x1d04004863d0ee2 0x1d14008802f0006) (w 0xa9402889f9030e 0x5419480250052 0x2140548581000a 0x1e740614003804a)) (q (w 0xa9c05c4009813a 0xdc03283d502be 0xfa42418b23003e 0x17241348553030e) (w 0x1d3c0b381110012 0x9b41528a4f0c86 0xa843998227044a 0x1a5401586c9004a))) (q (q (w 0xac004400b8e96 0x154c54487408013 0x2446685c90016 0x8943a586950d92) (w 0x941508733044e 0x40c682128017 0x1154024803f037a 0x744da40018506)) (q (w 0x198400087410026 0x242f486070d12 0x233405789b91366 0x19e40b4816705ca) (w 0x18643b88871149e 0x1604291800b0c92 0x1ccc11382a50e96 0x302000c0250542))))))) (q (q (q (q (w 0x190434a80090036 0x1ccc3a580250002 0x10403740018542 0x8c2e781110042) (w 0x12ec03881ff0d12 0x1cec2b485190216 0x1d2c04285810a46 0xc04280010e8a)) (q (w 0x60548025000a 0x211c16b81bd0075 0xe06982970646 0x1a2401882270e6d) (w 0x44402640058c86 0x9454e816701a6 0x2601280850002 0x1c72003c001000d))) (q (q (w 0x9042e5873b115e 0x141454e83e50be6 0x1c377873b004a 0x120c03a400b8152) (w 0x2c00380d0801b 0x12c21085768017 0x11c0568399009e 0x4600080430abe)) (q (w 0xe64152800d0269 0x243a786890022 0x132006c0010016 0x1459180030072) (w 0x1bec59c8135001e 0x1c344800d0e96 0x214004874f0e66 0x94291800b0002)))) (q (w 0x4150800a8003 0x9411681028003 0x1cec2b680e70a0a 0x1c740548025000e) (w 0xc15380008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h56 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2559922 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,(R u98 Z2160 98),Z3493⟩,⟨(R u15 Z317 15),(R u82 Z1332 82),(R Z2328 u125 125),Z3739⟩,⟨(R (R Z588 u16 16) u28 28),Z1535,(R Z2748 u125 125),Z3945⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u63 Z3135 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1181 u95 95),Z2200,Z3559⟩,⟨Z402,(R u124 (R u92 Z1427 92) 124),Z2362,Z3806⟩,⟨(R u15 Z633 15),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u63 Z2821 63),Z4049⟩,⟨(R Z964 u81 81),(R u39 Z1964 39),(R (R Z3227 u125 125) u128 128),(R Z964 u81 81)⟩⟩,⟨⟨Z194,Z1235,(R u48 Z2241 48),Z3613⟩,⟨(R u65 Z449 65),(R Z1471 u31 31),Z2488,Z3873⟩,⟨Z690,(R u115 Z1782 115),Z2946,(R (R Z4129 u56 56) u120 120)⟩,⟨Z1038,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3321,Z1038⟩⟩,⟨⟨(R Z272 u2 2),(R Z1282 u81 81),(R Z2299 u47 47),Z3680⟩,⟨(R u15 Z525 15),Z1510,(R (R u115 Z2646 115) u123 123),Z3903⟩,⟨Z723,(R u39 Z1854 39),Z2998,Z723⟩,⟨(R u18 Z1081 18),Z2106,Z3434,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1135,Z2170,Z3500⟩,⟨Z332,Z1361,(R u48 Z2332 48),Z3758⟩,⟨(R u92 Z599 92),Z1540,Z2753,(R (R Z3957 u56 56) u120 120)⟩,⟨Z917,(R u34 Z1923 34),(R u63 Z3139 63),Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1190,Z2211,Z3572⟩,⟨Z406,(R u124 (R u92 Z1433 92) 124),Z2374,Z3816⟩,⟨Z651,(R (R Z1656 u95 95) u128 128),(R u127 (R u115 Z2850 115) 127),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u82 Z997 82),(R u39 Z1974 39),(R u63 Z3237 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R u124 Z2257 124),Z3619⟩,⟨Z471,Z1481,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3879⟩,⟨Z702,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨Z1051,Z2076,Z3328,Z1051⟩⟩,⟨⟨Z289,Z1288,Z2304,Z3697⟩,⟨Z536,Z1516,Z2721,Z3915⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1868 39),(R u63 Z3030 63),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),Z3447,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1154 u31 31),Z2179,Z3536⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1366 u28 28) u31 31),Z2339,Z3762⟩,⟨Z618,Z1546,Z2788,(R (R Z4030 u56 56) u120 120)⟩,⟨Z949,(R u98 Z1938 98),Z3198,Z949⟩⟩,⟨⟨(R u65 Z130 65),(R Z1208 u56 56),(R Z2220 u123 123),Z3579⟩,⟨(R u1 Z420 1),(R u124 (R u92 Z1440 92) 124),(R Z2378 u112 112),Z3837⟩,⟨Z663,(R u98 Z1739 98),Z2918,Z4074⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R u39 Z1983 39) u47 47),(R u127 Z3260 127),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R u124 Z2269 124),Z3635⟩,⟨(R Z510 u66 66),(R (R Z1497 u95 95) u125 125),(R u115 Z2632 115),Z3883⟩,⟨Z713,(R u98 Z1827 98),Z2965,Z713⟩,⟨Z1058,(R Z2088 u33 33),Z3339,Z1058⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2313,Z3722⟩,⟨Z547,Z1526,Z2729,Z3924⟩,⟨Z817,Z1887,(R u124 (R u92 Z3112 92) 124),Z817⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3462,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R Z2193 u47 47),Z3543⟩,⟨(R Z378 u16 16),(R u92 Z1375 92),(R u48 Z2344 48),Z3773⟩,⟨(R u15 Z622 15),Z1550,(R (R Z2802 u114 114) u120 120),Z4040⟩,⟨Z960,(R u98 Z1950 98),Z3223,Z960⟩⟩,⟨⟨Z172,Z1214,(R u48 Z2224 48),Z3596⟩,⟨(R u65 Z441 65),Z1456,(R u48 Z2446 48),Z3854⟩,⟨(R Z667 u79 79),(R u39 Z1764 39),Z2933,Z4119⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u48 (R u39 Z2016 39) 48),(R u63 (R u48 Z3274 48) 63),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2285,Z3642⟩,⟨(R u15 Z518 15),Z1501,(R (R u115 Z2641 115) u123 123),Z3895⟩,⟨Z719,(R u98 Z1838 98),(R u124 Z2992 124),Z719⟩,⟨Z1069,Z2096,Z3395,Z1069⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1322 82),Z2324,Z3729⟩,⟨(R Z560 u79 79),Z1530,Z2739,Z3935⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1900 u97 97) u103 103),(R u63 Z3125 63),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3467,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1130,(R u98 Z2161 98),Z3495⟩,⟨(R u39 (R u15 Z318 15) 39),Z1341,Z2329,Z3741⟩,⟨(R (R Z590 u16 16) u28 28),Z1536,(R Z2750 u125 125),Z3946⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u63 Z3136 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2201,Z3560⟩,⟨Z403,(R u92 Z1428 92),Z2363,Z3808⟩,⟨(R u15 Z634 15),(R (R Z1630 u16 16) u31 31),(R u63 (R u39 Z2826 39) 63),Z4050⟩,⟨Z970,(R u39 Z1965 39),(R u63 Z3232 63),Z970⟩⟩,⟨⟨(R u1 Z195 1),Z1236,(R Z2247 u60 60),Z3614⟩,⟨(R u65 Z450 65),(R Z1473 u31 31),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3874⟩,⟨(R Z694 u16 16),(R u115 Z1792 115),Z2947,Z4132⟩,⟨Z1043,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3324,Z1043⟩⟩,⟨⟨Z276,(R Z1283 u81 81),(R Z2300 u47 47),Z3684⟩,⟨(R u15 Z529 15),Z1512,(R u124 (R u115 Z2681 115) 124),Z3908⟩,⟨(R u15 Z735 15),(R u39 Z1855 39),(R u124 Z3003 124),(R u15 Z735 15)⟩,⟨(R u18 Z1083 18),Z2109,Z3437,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1139,Z2173,Z3517⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1362 u28 28) u31 31),(R u48 Z2333 48),Z3759⟩,⟨(R u92 Z603 92),Z1541,Z2761,Z3958⟩,⟨Z922,(R u98 Z1932 98),(R u63 Z3140 63),Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2214,Z3574⟩,⟨(R u1 Z408 1),(R u124 (R u92 Z1436 92) 124),Z2375,Z3823⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4064⟩,⟨(R u92 (R u82 Z998 82) 92),(R u39 Z1977 39),(R u63 Z3238 63),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1259 u17 17),Z2258,Z3620⟩,⟨(R Z484 u2 2),(R Z1494 u95 95),(R u115 Z2621 115),Z3880⟩,⟨Z703,(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨Z1052,Z2077,Z3333,Z1052⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2306,Z3706⟩,⟨Z541,Z1519,Z2722,Z3917⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1872,(R u63 Z3031 63),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3452,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1155 u31 31),Z2180,Z3538⟩,⟨Z353,(R Z1367 u31 31),(R u48 Z2341 48),Z3763⟩,⟨(R u15 Z619 15),Z1547,Z2789,Z4034⟩,⟨(R u115 Z950 115),(R u98 Z1942 98),Z3200,(R u115 Z950 115)⟩⟩,⟨⟨Z146,Z1210,(R Z2221 u123 123),Z3589⟩,⟨(R u1 Z423 1),(R u92 Z1441 92),(R Z2379 u112 112),Z3840⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u82 Z1008 82),(R (R u39 Z1984 39) u47 47),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1267,(R Z2271 u112 112),Z3637⟩,⟨Z512,(R Z1498 u125 125),(R u115 Z2633 115),Z3884⟩,⟨Z716,(R u98 Z1828 98),Z2972,Z716⟩,⟨Z1063,(R Z2089 u33 33),Z3341,Z1063⟩⟩,⟨⟨Z300,(R Z1311 u28 28),Z2315,Z3724⟩,⟨Z554,Z1527,Z2730,Z3925⟩,⟨Z820,Z1888,(R u124 (R u92 Z3113 92) 124),Z820⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3463,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1177 u95 95),(R Z2195 u47 47),Z3545⟩,⟨Z381,(R (R Z1393 u95 95) u123 123),(R u48 Z2345 48),Z3774⟩,⟨(R u15 Z630 15),Z1552,(R (R Z2805 u114 114) u120 120),Z4045⟩,⟨(R u115 Z961 115),Z1955,(R (R Z3224 u125 125) u128 128),(R u115 Z961 115)⟩⟩,⟨⟨Z185,Z1216,(R u48 Z2228 48),Z3598⟩,⟨(R u65 Z443 65),Z1457,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3861⟩,⟨(R Z668 u79 79),(R (R Z1770 u33 33) u51 51),Z2934,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u82 Z1012 82),(R u48 (R u39 Z2020 39) 48),Z3317,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2286,Z3644⟩,⟨(R u15 Z519 15),Z1502,(R (R u115 Z2642 115) u123 123),Z3896⟩,⟨Z720,(R u98 Z1839 98),(R u124 Z2994 124),Z720⟩,⟨(R Z1072 u81 81),Z2097,Z3399,(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1323 82),(R Z2325 u125 125),Z3733⟩,⟨Z565,Z1532,Z2742,(R (R Z3936 u56 56) u120 120)⟩,⟨(R u18 Z891 18),(R (R Z1901 u97 97) u103 103),(R u63 Z3126 63),(R u18 Z891 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3488,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1132,(R u98 Z2163 98),Z3496⟩,⟨(R u39 (R u15 Z320 15) 39),Z1356,(R u48 Z2330 48),Z3745⟩,⟨(R u92 Z594 92),Z1538,(R Z2751 u125 125),Z3951⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R u63 Z3137 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1184,Z2207,Z3561⟩,⟨Z404,(R u124 (R u92 Z1429 92) 124),Z2364,Z3809⟩,⟨Z643,(R (R (R Z1631 u16 16) u28 28) u31 31),(R u127 (R u115 Z2843 115) 127),Z4055⟩,⟨(R u18 Z971 18),(R u39 Z1968 39),(R u63 Z3233 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R u124 Z2252 124),Z3615⟩,⟨(R u65 Z452 65),Z1478,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3875⟩,⟨(R Z695 u16 16),(R (R Z1794 u97 97) u103 103),Z2948,(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z1044 u17 17),Z2064,Z3325,(R Z1044 u17 17)⟩⟩,⟨⟨Z287,(R Z1285 u81 81),(R Z2302 u47 47),Z3686⟩,⟨(R u15 Z530 15),Z1513,(R u124 (R u115 Z2682 115) 124),Z3913⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1866 39),(R u124 Z3004 124),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R Z2112 u97 97),Z3439,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1145,Z2174,Z3524⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1363 u28 28) u31 31),Z2335,Z3760⟩,⟨(R u92 Z610 92),Z1542,(R (R Z2776 u50 50) u56 56),Z3960⟩,⟨(R (R Z941 u17 17) u51 51),(R u98 Z1936 98),Z3177,(R (R Z941 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R Z2217 u123 123),Z3575⟩,⟨(R u1 Z411 1),(R u124 (R u92 Z1438 92) 124),(R Z2376 u112 112),Z3830⟩,⟨Z653,(R u98 Z1735 98),Z2915,Z4068⟩,⟨(R u82 Z999 82),(R (R u39 Z1979 39) u47 47),(R u63 Z3241 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1260 u17 17),(R u124 Z2259 124),Z3632⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R u115 Z2623 115),Z3881⟩,⟨Z707,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z707⟩,⟨Z1053,Z2083,Z3335,Z1053⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1297 18),Z2307,Z3716⟩,⟨Z542,Z1520,Z2724,Z3918⟩,⟨Z814,(R Z1877 u33 33),(R u63 Z3037 63),Z814⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3456,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1159,Z2186,Z3540⟩,⟨(R Z375 u16 16),(R u92 Z1369 92),(R u48 Z2342 48),Z3764⟩,⟨(R u15 Z620 15),Z1548,Z2799,Z4035⟩,⟨(R u115 Z952 115),(R u98 Z1948 98),Z3201,(R u115 Z952 115)⟩⟩,⟨⟨Z149,Z1211,(R Z2222 u123 123),Z3591⟩,⟨(R u65 Z437 65),Z1447,(R u127 Z2420 127),Z3848⟩,⟨(R Z665 u79 79),Z1746,Z2928,Z4076⟩,⟨(R u82 Z1009 82),Z2011,(R u63 (R u48 Z3267 48) 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1268,Z2276,Z3639⟩,⟨(R u15 Z513 15),(R (R Z1499 u95 95) u125 125),(R u115 Z2636 115),Z3885⟩,⟨Z717,(R u98 Z1829 98),(R (R Z2989 u50 50) u60 60),Z717⟩,⟨Z1064,Z2091,Z3352,Z1064⟩⟩,⟨⟨(R u15 Z305 15),(R u92 (R u82 Z1316 82) 92),Z2317,Z3725⟩,⟨Z558,Z1528,Z2732,Z3929⟩,⟨(R (R Z825 u79 79) u112 112),Z1898,(R u124 (R u92 Z3117 92) 124),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1114 82),(R u34 Z2137 34),Z3464,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1179 u95 95),(R Z2196 u47 47),Z3551⟩,⟨Z400,(R u92 Z1423 92),Z2354,Z3801⟩,⟨(R u15 Z631 15),Z1606,Z2806,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u115 Z962 115),(R u39 Z1961 39),(R (R Z3225 u125 125) u128 128),(R u115 Z962 115)⟩⟩,⟨⟨(R Z190 u66 66),Z1222,(R u48 Z2230 48),Z3602⟩,⟨(R u65 Z446 65),(R Z1469 u31 31),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3866⟩,⟨Z671,(R u115 Z1780 115),Z2935,Z4123⟩,⟨Z1023,(R u48 Z2026 48),Z3318,Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2296,Z3651⟩,⟨Z522,Z1503,(R (R u115 Z2644 115) u123 123),Z3901⟩,⟨Z721,(R u98 Z1841 98),(R u124 Z2995 124),Z721⟩,⟨(R Z1074 u81 81),Z2102,Z3420,(R Z1074 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),(R u92 (R u82 Z1325 82) 92),(R Z2326 u125 125),Z3735⟩,⟨Z574,Z1533,Z2745,Z3939⟩,⟨(R u18 Z894 18),(R (R Z1904 u97 97) u103 103),(R u63 Z3127 63),(R u18 Z894 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3489,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1133,Z2166,Z3498⟩,⟨Z329,Z1357,(R u48 Z2331 48),Z3756⟩,⟨(R u92 Z597 92),Z1539,(R Z2752 u125 125),Z3956⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1918 34),(R u63 Z3138 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1187,Z2209,Z3563⟩,⟨Z405,(R u124 (R u92 Z1430 92) 124),Z2365,Z3813⟩,⟨Z650,(R u92 Z1649 92),(R u127 Z2847 127),Z4060⟩,⟨(R u18 Z982 18),(R u39 Z1971 39),(R u63 Z3234 63),(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,Z2253,Z3618⟩,⟨Z455,Z1479,(R u115 Z2525 115),Z3878⟩,⟨Z701,Z1799,Z2958,Z4161⟩,⟨(R Z1048 u17 17),Z2070,Z3327,(R Z1048 u17 17)⟩⟩,⟨⟨Z288,(R Z1286 u81 81),Z2303,Z3688⟩,⟨(R u15 Z531 15),Z1515,Z2703,(R (R Z3914 u56 56) u120 120)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1867 39),(R Z3016 u114 114),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R Z2114 u97 97),Z3445,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1153 u31 31),Z2178,Z3525⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1364 u28 28) u31 31),Z2337,Z3761⟩,⟨Z613,Z1545,Z2787,Z4017⟩,⟨Z948,(R u98 Z1937 98),Z3196,Z948⟩⟩,⟨⟨(R u65 Z129 65),(R Z1205 u56 56),(R Z2219 u123 123),Z3578⟩,⟨(R u1 Z417 1),(R u124 (R u92 Z1439 92) 124),(R Z2377 u112 112),Z3835⟩,⟨Z654,(R u98 Z1736 98),Z2916,Z4069⟩,⟨(R u82 Z1000 82),(R (R u39 Z1982 39) u47 47),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1262,(R u124 Z2265 124),Z3633⟩,⟨(R Z509 u66 66),(R (R Z1496 u95 95) u125 125),(R u115 Z2624 115),Z3882⟩,⟨Z712,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z712⟩,⟨Z1057,(R Z2086 u33 33),Z3337,Z1057⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1305 18),Z2309,Z3719⟩,⟨Z546,Z1525,Z2726,Z3923⟩,⟨Z815,Z1886,(R u124 Z3111 124),Z815⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3460,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1167,Z2190,Z3542⟩,⟨(R Z377 u16 16),(R u92 Z1370 92),(R u48 Z2343 48),Z3765⟩,⟨(R u15 Z621 15),Z1549,(R (R Z2801 u114 114) u120 120),Z4039⟩,⟨(R u115 Z953 115),(R u98 Z1949 98),Z3222,(R u115 Z953 115)⟩⟩,⟨⟨(R Z165 u2 2),Z1213,Z2223,Z3595⟩,⟨(R u65 Z440 65),Z1452,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3849⟩,⟨(R Z666 u79 79),(R u39 Z1751 39),Z2931,Z4078⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u48 (R u39 Z2013 39) 48),(R u63 Z3268 63),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z233 65),Z1271,Z2281,Z3641⟩,⟨(R u15 Z517 15),Z1500,(R u115 Z2639 115),Z3886⟩,⟨Z718,(R u98 Z1836 98),(R (R Z2991 u50 50) u60 60),Z718⟩,⟨Z1065,Z2093,Z3380,Z1065⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1319 82),(R Z2323 u125 125),Z3726⟩,⟨(R Z559 u79 79),Z1529,Z2736,Z3930⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1899 u97 97) u103 103),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3465,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1180 u95 95),Z2197,Z3553⟩,⟨Z401,(R u124 (R u92 Z1424 92) 124),Z2361,Z3803⟩,⟨(R u15 Z632 15),(R (R Z1628 u28 28) u31 31),(R u63 (R u39 Z2820 39) 63),Z4047⟩,⟨(R u115 Z963 115),(R u39 Z1962 39),(R (R Z3226 u125 125) u128 128),(R u115 Z963 115)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1230 u120 120),(R u48 Z2236 48),Z3604⟩,⟨(R u65 Z447 65),(R Z1470 u31 31),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3868⟩,⟨Z677,Z1781,Z2938,Z4128⟩,⟨Z1032,(R u48 Z2029 48),Z3319,Z1032⟩⟩,⟨⟨Z244,Z1280,(R Z2297 u47 47),Z3670⟩,⟨(R u15 Z524 15),Z1504,(R (R u115 Z2645 115) u123 123),Z3902⟩,⟨Z722,Z1852,Z2997,Z722⟩,⟨Z1076,Z2103,Z3424,Z1076⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u92 (R u82 Z1329 82) 92),(R Z2327 u125 125),Z3738⟩,⟨(R (R Z586 u16 16) u28 28),Z1534,(R Z2747 u125 125),Z3944⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,(R u63 Z3128 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1126,(R u98 Z2157 98),Z3491,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
