import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 62126769446957) (lf 1777753) (lf 3490135)) (node (lf 15944596496403) (lf 106115288719529) (lf 1008927826794610844) (lf 128653061865496)) (node (lf 103914386186381) (lf 696397) (lf 132507057873069) (lf 117659958689846)) (node (lf 8265006124671624773776) (lf 1712209) (lf 2040001) (lf 126458467762266))) (node (node (lf 1269903) (lf 1466419) (lf 123709622509769) (lf 3506535)) (node (lf 47832447049751) (lf 4094124059) (lf 133606435250403) (lf 131951865233436)) (node (lf 1288047087694561294) (lf 1646665) (lf 134706483585203) (lf 123157785346106)) (node (lf 127005875364007) (lf 123709085573265) (lf 3547567) (lf 16643981413))) (node (node (lf 1215988393138315270) (lf 12685090997) (lf 1794139) (lf 3416479)) (node (lf 101715094462601) (lf 68723839311925) (lf 127008828350631) (lf 131951999451166)) (node (lf 53328528793617) (lf 13893214411) (lf 66528306077785) (lf 128655746220096)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 3359031) (lf 16644014200))) (node (node (lf 114908697059465) (lf 101167352135846) (lf 68725718605853) (lf 133050571571216)) (node (lf 32437673615379) (lf 1441187618913452064) (lf 8855486620552901755048) (lf 13825851470)) (node (lf 88521357598865) (lf 14832771277) (lf 942171) (lf 123159127523406)) (node (lf 12685025453) (lf 16443482325) (lf 3293509) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 66526963769431) (lf 3408225)) (node (lf 117108525703317) (lf 136901614297257) (lf 1585320401323098192) (lf 10201563160)) (node (lf 103914386137229) (lf 1745101) (lf 1974385) (lf 15369420854)) (node (lf 1417385) (lf 62128917192783) (lf 136355549806784) (lf 136354072559706))) (node (node (lf 1663131) (lf 133602945179827) (lf 119311441666201) (lf 3375473)) (node (lf 118209782210711) (lf 102816351084699) (lf 827491) (lf 11678236702)) (node (lf 87971601793166) (lf 15638012103) (lf 134156727763122) (lf 128655343566906)) (node (lf 126456052433063) (lf 123709085524113) (lf 3359007) (lf 128658296356966))) (node (node (lf 96217938927759) (lf 16443220149) (lf 121510733439179) (lf 86871082516496)) (node (lf 119309428007061) (lf 106115557187757) (lf 127008761233574) (lf 1425443)) (node (lf 53328528777241) (lf 14698537163) (lf 1693419987324829752) (lf 12885917760)) (node (lf 12550774955) (lf 133055538430163) (lf 3522871) (lf 12550774955))) (node (node (lf 114910844559497) (lf 1515577) (lf 68725987057693) (lf 86871619387416)) (node (lf 12550643867) (lf 12953559225) (lf 130307900334251) (lf 1425509)) (node (lf 123705863954577) (lf 15906480269) (lf 745531) (lf 133054732320846)) (node (lf 8707709976289488486540) (lf 12617969311018801217558) (lf 3244363) (lf 8707709976289488486540)))) (node (node (node (lf 110511187435657) (lf 132503030849705) (lf 66526963769429) (lf 3514795)) (node (lf 17044108140563) (lf 106115288604825) (lf 15101305049) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 132507057856721) (lf 133053121708086)) (node (lf 1876141) (lf 62128917192777) (lf 3260675) (lf 128657893703776))) (node (node (lf 11611119757) (lf 133053122248883) (lf 136904298930377) (lf 3506545)) (node (lf 117659959279767) (lf 102816283967642) (lf 1908965) (lf 10603749406)) (node (lf 18144022470681) (lf 15638143177) (lf 136905641320661) (lf 12483264570)) (node (lf 12416524455) (lf 8855446076609906933904) (lf 3522847) (lf 133056611369066))) (node (node (lf 13892837519) (lf 1396146674501828646) (lf 120960977617050) (lf 105562780467216)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 62129454243881) (lf 14630469667)) (node (lf 35736342700049) (lf 1679437) (lf 16712016089) (lf 15033172035)) (node (lf 15772016811) (lf 7852433491) (lf 3440961) (lf 15772016811))) (node (node (lf 7674638247921714299016) (lf 35737953558553) (lf 121510733455517) (lf 105563317338136)) (node (lf 14698143899) (lf 12953526433) (lf 129758144315562) (lf 16107552880)) (node (lf 123705863938201) (lf 1504246261309063182) (lf 8389501021) (lf 123159664394326)) (node (lf 96218744414351) (lf 119311441748167) (lf 3457359) (lf 96218744414351)))) (node (node (node (lf 1171597) (lf 106114751766673) (lf 66526426767385) (lf 3309923)) (node (lf 30238650327059) (lf 9150418326558640242840) (lf 15101206689) (lf 119857237147676)) (node (lf 1302559) (lf 127008023109831) (lf 1085497268139327664) (lf 12482797626)) (node (lf 56628540137479) (lf 114912858316945) (lf 3350935) (lf 15033401440))) (node (node (lf 112711552966797) (lf 93091568025198314593337364) (lf 9150593986187843240136) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 1612345848116297798) (lf 123155906297886)) (node (lf 18144022437905) (lf 58829979639883) (lf 1117027414004498612) (lf 119859653066816)) (node (lf 11879653513) (lf 63228026216531) (lf 3326245) (lf 136355548954736))) (node (node (lf 1187857) (lf 101717107957927) (lf 53332555817045) (lf 123154966773776)) (node (lf 1269787) (lf 864795044384964764) (lf 132506789404873) (lf 12215238710)) (node (lf 88521357631641) (lf 7315628109) (lf 1024107) (lf 16643981379)) (node (lf 7315267629) (lf 16443416787) (lf 3547567) (lf 7315267629))) (node (node (lf 5570224147) (lf 66524816023577) (lf 1008927827197329612) (lf 119856968712216)) (node (lf 1286173) (lf 614467) (lf 68727060930667) (lf 102266795671606)) (node (lf 106113677861009) (lf 936862535504150670) (lf 68726792364093) (lf 136353804124246)) (node (lf 96768768688270) (lf 118761685926086) (lf 3342675) (lf 96768768688270))))) (node (node (node (node (lf 1006706695) (lf 62126769446953) (lf 53332287348821) (lf 3539287)) (node (lf 29139004497941) (lf 106115288719513) (lf 1843297) (lf 131951596797976)) (node (lf 121508719730843) (lf 11953940565911115726914) (lf 1080994218402152620) (lf 119858981978166)) (node (lf 417827) (lf 53331750412365) (lf 1974497) (lf 128657491050586))) (node (node (lf 1400975) (lf 32439150206995) (lf 136904298930391) (lf 3539303)) (node (lf 100615985504407) (lf 3959840795) (lf 128658297356515) (lf 133051376877596)) (node (lf 1288046537603203086) (lf 7047159881) (lf 133605898215603) (lf 12483076154)) (node (lf 100067236446375) (lf 132505178595473) (lf 3293455) (lf 16644874360))) (node (node (lf 10671497359) (lf 12416622741) (lf 6241869899) (lf 3383707)) (node (lf 119309428007063) (lf 35738221912093) (lf 127558852821190) (lf 133051511095326)) (node (lf 53330676293663) (lf 129207314784459) (lf 1693419988130267224) (lf 131954281152576)) (node (lf 102816082665643) (lf 133605361377491) (lf 3424567) (lf 102816082665643))) (node (node (lf 97316510998665) (lf 101167352135830) (lf 68725987057749) (lf 136349106503696)) (node (lf 10671595675) (lf 1441187618913386528) (lf 9150634525732254580904) (lf 14362722390)) (node (lf 106113677910169) (lf 15906513101) (lf 942139) (lf 15369617486)) (node (lf 15906250925) (lf 14832803989) (lf 3342661) (lf 15906250925)))) (node (node (node (lf 13745036271623) (lf 132503030849709) (lf 53332287348761) (lf 3440993)) (node (lf 116560313385109) (lf 136901614297241) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 121506572181645) (lf 125358554317000) (lf 1657386792527921232) (lf 126456051843126)) (node (lf 1482921) (lf 53331750412305) (lf 3162371) (lf 14630748250))) (node (node (lf 1663147) (lf 133603213615283) (lf 136903762043033) (lf 3441009)) (node (lf 100066162573463) (lf 103366643826858) (lf 860261) (lf 100066161770526)) (node (lf 87971601760398) (lf 13490512009) (lf 133605831098546) (lf 131953878499386)) (node (lf 3288670217) (lf 132505178546321) (lf 3440927) (lf 136354877866086))) (node (node (lf 113810124972175) (lf 9002857885867424759956) (lf 121510733439131) (lf 11678122000)) (node (lf 119309428007049) (lf 106115557187741) (lf 1908841) (lf 12214255651)) (node (lf 35736342732817) (lf 15772278987) (lf 16712114409) (lf 13825065027)) (node (lf 129205167038635) (lf 133055538446547) (lf 3350935) (lf 129205167038635))) (node (node (lf 114910844690577) (lf 35737953558581) (lf 123709890978005) (lf 11678187544)) (node (lf 14698127515) (lf 12953559217) (lf 129207851638955) (lf 1876142)) (node (lf 123708011454623) (lf 8707854109071898132620) (lf 8389566573) (lf 136353267253326)) (node (lf 97318524510375) (lf 1540279456911474710) (lf 3342667) (lf 97318524510375)))) (node (node (node (lf 110512261243017) (lf 106114751783057) (lf 66526426865689) (lf 3539297)) (node (lf 30238650343447) (lf 136902151184537) (lf 15101305041) (lf 105563585773596)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 16175177905) (lf 136351656640566)) (node (lf 1876149) (lf 62128917192721) (lf 3285391) (lf 131956428636256))) (node (node (lf 13758603405) (lf 133053390684339) (lf 123709622395033) (lf 3252619)) (node (lf 1253401) (lf 1548349) (lf 1941733) (lf 113260301500446)) (node (lf 18144022470673) (lf 14564270217) (lf 136905641320629) (lf 12885450816)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3178789) (lf 136355146301546))) (node (node (lf 13892968591) (lf 1396146674501828630) (lf 120960977551514) (lf 9664225296)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 66528037642313) (lf 15704342563)) (node (lf 53328528744465) (lf 5436448843) (lf 16712016057) (lf 15435874371)) (node (lf 15772115115) (lf 6241853525) (lf 3473729) (lf 15772115115))) (node (node (lf 7674638256168252850316) (lf 66524816023607) (lf 121510733389981) (lf 10201096216)) (node (lf 120409073901723) (lf 12953460897) (lf 1062978719843958954) (lf 16241770610)) (node (lf 106113677893777) (lf 1504246261309030414) (lf 8389500989) (lf 128657222615126)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3490127) (lf 792729753094504590)))) (node (node (node (lf 1269901) (lf 106114751733905) (lf 123709622509781) (lf 3359079)) (node (lf 47830836371475) (lf 1531963) (lf 1013430876934635680) (lf 123155772080156)) (node (lf 17044242358287) (lf 117661570236615) (lf 1990771) (lf 113262180548666)) (node (lf 100617059377319) (lf 123709085573321) (lf 3449251) (lf 15705350250))) (node (node (lf 1171471) (lf 12416622771) (lf 8265118743802991411352) (lf 3187075)) (node (lf 84122774184073) (lf 68723839311931) (lf 1612345848116297766) (lf 15369224222)) (node (lf 35736342749209) (lf 12175328519691929477186) (lf 1103514964915290292) (lf 123158187999296)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3277107) (lf 16107143280))) (node (node (lf 79724190736521) (lf 101717107957911) (lf 53332555817037) (lf 15369109520)) (node (lf 17044376608787) (lf 1581121) (lf 132506789404841) (lf 12483674170)) (node (lf 88521357631633) (lf 14027432139) (lf 1024091) (lf 1015875)) (node (lf 11879686315) (lf 14295916693) (lf 3178821) (lf 11879686315))) (node (node (lf 3422773267) (lf 106115288719541) (lf 1008927827197329564) (lf 123155503644696)) (node (lf 86322065875085) (lf 680003) (lf 68727060930637) (lf 105565330604086)) (node (lf 123705863905425) (lf 114363102478478) (lf 14020088509751603462204) (lf 14362312790)) (node (lf 96768768655502) (lf 118761685926038) (lf 3359063) (lf 96768768655502))))) (node (node (node (node (lf 1543626759) (lf 62126769446929) (lf 66526426882133) (lf 3318163)) (node (lf 46731190542357) (lf 136902151184567) (lf 53332555800657) (lf 133051108442136)) (node (lf 121506840682645) (lf 1679561) (lf 1067481769849749676) (lf 123157516910646)) (node (lf 811043) (lf 62127843434573) (lf 1974465) (lf 131956025983066))) (node (node (lf 1663119) (lf 92487031319405306755432466) (lf 123709622509721) (lf 3309929)) (node (lf 118208171548823) (lf 103916399648923) (lf 133056343867619) (lf 136349911810076)) (node (lf 720663361889681550) (lf 14027399367) (lf 134156727894226) (lf 15369453626)) (node (lf 126455515512999) (lf 123709085556881) (lf 3424537) (lf 1015909))) (node (node (lf 11745239183) (lf 16443187381) (lf 6241869851) (lf 83572547584016)) (node (lf 101715094446217) (lf 68723839311901) (lf 127558852821158) (lf 136350046027806)) (node (lf 18143888220177) (lf 14698520779) (lf 1693419988130267192) (lf 133053792796736)) (node (lf 11745468587) (lf 119861130461395) (lf 3473719) (lf 11745468587))) (node (node (lf 114908697043081) (lf 101167352037526) (lf 53332555767837) (lf 9664692240)) (node (lf 102815008792731) (lf 1441187618644951072) (lf 9150666052578913616040) (lf 14631157850)) (node (lf 123705863954585) (lf 15906611405) (lf 876635) (lf 128656685744206)) (node (lf 15906349229) (lf 1761367) (lf 3211591) (lf 15906349229)))) (node (node (node (lf 40133852274697) (lf 106114751783081) (lf 66526426882121) (lf 3473761)) (node (lf 116560313417877) (lf 106115288703129) (lf 1585320401323032608) (lf 11678220316)) (node (lf 121508719730837) (lf 1630279) (lf 1657386792527724592) (lf 128655075131446)) (node (lf 1876137) (lf 62127843434513) (lf 3187075) (lf 15369764960))) (node (node (lf 909820593553129612) (lf 133603213631667) (lf 123709622493337) (lf 3457393)) (node (lf 117658348617879) (lf 103366643826842) (lf 893029) (lf 102265185058846)) (node (lf 87421510402190) (lf 14564335817) (lf 2007157) (lf 133053390143546)) (node (lf 7046832169) (lf 8855378520966094717072) (lf 3473695) (lf 15436054630))) (node (node (lf 113811198713999) (lf 1499191) (lf 120960977617098) (lf 100065222246416)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 66528037642343) (lf 12482723875)) (node (lf 53328528777233) (lf 15772377291) (lf 16712114393) (lf 14362001475)) (node (lf 12550791339) (lf 1744981) (lf 3375425) (lf 12550791339))) (node (node (lf 6493974569610265067656) (lf 66524279136309) (lf 123709890977997) (lf 100065759117336)) (node (lf 120409073885339) (lf 12953559201) (lf 129758144512202) (lf 15436464230)) (node (lf 88521223381137) (lf 1695823) (lf 8389566557) (lf 13825441870)) (node (lf 97318524510351) (lf 1540279456911376406) (lf 3359055) (lf 97318524510351)))) (node (node (node (lf 109962438246537) (lf 132504104607919) (lf 66526963769417) (lf 3162467)) (node (lf 47830836387863) (lf 136901614182553) (lf 15101304993) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 16175145137) (lf 12214829110)) (node (lf 125356406571176) (lf 123709085573325) (lf 3293443) (lf 133055940280416))) (node (node (lf 95118293082253) (lf 133053390700723) (lf 136904298930329) (lf 3375481)) (node (lf 84626873552489231146975240) (lf 35738222026805) (lf 2007269) (lf 117658348077086)) (node (lf 35736342749213) (lf 15638012041) (lf 134706483601589) (lf 113262583201856)) (node (lf 15637749927) (lf 1728595) (lf 3260709) (lf 15704490090))) (node (node (lf 113811198828687) (lf 1396146674501730326) (lf 120410617757850) (lf 113259361976336)) (node (lf 7969822190145161576584) (lf 864795044787683500) (lf 66528037642281) (lf 16643981347)) (node (lf 53330676293657) (lf 6241755211) (lf 1121530463204868280) (lf 15704342595)) (node (lf 1417261) (lf 14564368595) (lf 3506497) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 66524279136297) (lf 123709890928797) (lf 113259898847256)) (node (lf 14698373275) (lf 869298094524989600) (lf 129207784521898) (lf 16644423800)) (node (lf 123705863938193) (lf 1504245711217672206) (lf 8389369917) (lf 131955757547606)) (node (lf 96768768688294) (lf 119311441649815) (lf 3539279) (lf 96768768688294)))) (node (node (node (lf 1400973) (lf 8855301943827497320616) (lf 136903762043093) (lf 3424615)) (node (lf 30238650327047) (lf 33539064487963) (lf 1859683) (lf 15369207836)) (node (lf 1288047087694594070) (lf 126457663258823) (lf 134706483716307) (lf 117660227125306)) (node (lf 127005338443943) (lf 132505178595529) (lf 3482023) (lf 16108003440))) (node (node (lf 43432789811215) (lf 12685058227) (lf 9150593986187843240088) (lf 3219847)) (node (lf 101715094462613) (lf 68723570860061) (lf 1612345848116068390) (lf 126454441230366)) (node (lf 53328528793625) (lf 120410416455883) (lf 1117027413064843444) (lf 15369502784)) (node (lf 15637881001) (lf 120410953392339) (lf 3309875) (lf 136355683172466))) (node (node (lf 97316511015053) (lf 101717107859607) (lf 68725987057755) (lf 128652524994576)) (node (lf 32437673631771) (lf 35738222010417) (lf 136904835915977) (lf 12886327360)) (node (lf 106113677910173) (lf 14832738507) (lf 1024059) (lf 117661569302606)) (node (lf 12684992683) (lf 14832836821) (lf 3227973) (lf 12684992683))) (node (node (lf 5570256915) (lf 101717107974297) (lf 1008927827197264028) (lf 15369175064)) (node (lf 103914386186389) (lf 811075) (lf 68727060930605) (lf 12214362166)) (node (lf 123708011454617) (lf 114363102445710) (lf 2040049) (lf 123159932829786)) (node (lf 96218677297294) (lf 118761685827734) (lf 3424599) (lf 96218677297294))))) (node (node (node (node (lf 2617368583) (lf 106114751783085) (lf 53332287348809) (lf 3375457)) (node (lf 99516339658901) (lf 101717107875993) (lf 53332555800609) (lf 136349643374616)) (node (lf 121508719763613) (lf 1745097) (lf 1080994217999302828) (lf 12214640694)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 1843393) (lf 133055537627226))) (node (node (lf 1400987) (lf 102816619602099) (lf 136903762043081) (lf 3285391)) (node (lf 118209782161559) (lf 103916399583387) (lf 133056612303075) (lf 10469998620)) (node (lf 87971601793174) (lf 14564270279) (lf 134156727894194) (lf 126456320278586)) (node (lf 126456052383911) (lf 132505178579089) (lf 3522841) (lf 1876092))) (node (node (lf 13892722831) (lf 12685058197) (lf 6107521051) (lf 85771570872336)) (node (lf 119307280490633) (lf 106115557187765) (lf 127558852591782) (lf 10604216350)) (node (lf 35736342732825) (lf 129207314800843) (lf 1693419988130136120) (lf 136352327729216)) (node (lf 129204361732267) (lf 133055269994707) (lf 3506487) (lf 129204361732267))) (node (node (lf 114910844559501) (lf 100617260679318) (lf 68725987057741) (lf 85772107743256)) (node (lf 120407194837147) (lf 11806208974138999439392) (lf 1925227) (lf 15033811040)) (node (lf 106113677910161) (lf 14832738445) (lf 876603) (lf 131955220676686)) (node (lf 15906218125) (lf 1540279456911474758) (lf 3162443) (lf 15906218125)))) (node (node (node (lf 92919001391241) (lf 97318524493969) (lf 66526426882073) (lf 3490145)) (node (lf 1237015) (lf 136901614280857) (lf 1585320401054597152) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 1482925) (lf 62128917192781) (lf 3195139) (lf 126458870415456))) (node (node (lf 10537279629) (lf 102266796671155) (lf 136903762026649) (lf 3482023)) (node (lf 117659959230615) (lf 103366643761306) (lf 1876195) (lf 105563719991326)) (node (lf 1318945) (lf 15638077641) (lf 68727597867093) (lf 136351925076026)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 3490079) (lf 131957099724906))) (node (node (lf 11745353871) (lf 31339772698647) (lf 990912328639266970) (lf 102264245534736)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 62129454243913) (lf 12885426211)) (node (lf 53330676293661) (lf 1053962173398221003) (lf 16712114361) (lf 14630469699)) (node (lf 129205167055019) (lf 5973385299) (lf 3408193) (lf 129205167055019))) (node (node (lf 7674566190327676371080) (lf 35737953558569) (lf 123709890977949) (lf 102264782405656)) (node (lf 12550660251) (lf 12953526449) (lf 129758144512170) (lf 15704899690)) (node (lf 106113677893785) (lf 1504246261309063238) (lf 8389566525) (lf 119861129461846)) (node (lf 97318524477583) (lf 1540278906820018198) (lf 3440975) (lf 97318524477583)))) (node (node (node (lf 109962438312073) (lf 132503030849681) (lf 66526963769369) (lf 3228003)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 15101272273) (lf 113260167282716)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 16174948529) (lf 105565599039546)) (node (lf 1368103) (lf 132505178595533) (lf 3326211) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 4094074901) (lf 136903761928345) (lf 3424633)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 1892455) (lf 119857371365406)) (node (lf 53328528793629) (lf 1663051) (lf 1117027414004498644) (lf 117660629778496)) (node (lf 12416589993) (lf 47834460741651) (lf 3309861) (lf 133057014022256))) (node (node (lf 927837191354318991) (lf 1396146124410372118) (lf 1810525) (lf 119856431841296)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 108807751456828358694338600) (lf 1015843)) (node (lf 53330676293649) (lf 7315497035) (lf 1024115) (lf 16107044931)) (node (lf 4094042157) (lf 14832804051) (lf 3522881) (lf 4094042157))) (node (node (lf 1812111379) (lf 66524279136281) (lf 123709890863261) (lf 117657945423896)) (node (lf 981886983952629915) (lf 581699) (lf 1941613) (lf 1425532)) (node (lf 123708011454621) (lf 114363102478534) (lf 68727329235005) (lf 133055269191766)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3277139) (lf 792729753094504590)))) (node (node (node (lf 1663117) (lf 8855301943827363070096) (lf 119311441764505) (lf 3457383)) (node (lf 47830836371463) (lf 4094124083) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 1288047087694594062) (lf 126458200129735) (lf 134706483716275) (lf 119859250413626)) (node (lf 127005875314855) (lf 114912858284177) (lf 3514795) (lf 16242221170))) (node (node (lf 43432789794823) (lf 16443154611) (lf 9150593986187843141784) (lf 3391869)) (node (lf 119307280507029) (lf 35738221977629) (lf 1612345298024710182) (lf 128653464518686)) (node (lf 35736342749201) (lf 129206509478091) (lf 2039929) (lf 126456722931776)) (node (lf 15637749897) (lf 133605092925651) (lf 3391797) (lf 16241361010))) (node (node (lf 97316511015049) (lf 100617327796375) (lf 53332555816989) (lf 131951059927056)) (node (lf 50029859676187) (lf 1441187618913452080) (lf 136904835915945) (lf 1425475)) (node (lf 123705863954589) (lf 15906480331) (lf 942187) (lf 119860592590926)) (node (lf 15906218155) (lf 16443449557) (lf 3260741) (lf 15906218155))) (node (node (lf 5570453523) (lf 136901614297269) (lf 995415378645057692) (lf 126454038577176)) (node (lf 121506572230805) (lf 696393) (lf 132507057873101) (lf 113261912113206)) (node (lf 123708011454609) (lf 113813011087502) (lf 2040033) (lf 14630559834)) (node (lf 1450033) (lf 118211594469526) (lf 3473751) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b723e1c3c307f1 0xdba3e2c64b040a 0xcb418547c78712 0xdfc192837a8f93) (w 0x1f36321861a8f97 0x190c2d447cf8b9a 0x4743e8c5cd0b53 0x4743e882e28fa7)) (q (w 0x1e4c20b86828fab 0x16842eb47d78f72 0xb942cf85d48baf 0x18e431b47d98b5e) (w 0x130a3eec5d10fb7 0x10a418547df8942 0x18dc31c860a8fc3 0x150a3f1c48f0c6f))) (q (q (w 0x16a430347e5899a 0x1adc2b486ac8fcf 0x1fae32186348fd3 0x181a3f6c7db0fc9) (w 0x18142db47ef8c86 0x1fc618181870bc2 0x11323f9c59d0c3d 0x6d427247f5868e)) (q (w 0x1fe61e1844c8fef 0xdf43fdc35b0f91 0x1ffe32186288ffb 0x20061cc839f0615) (w 0x200e1bf87cb063d 0x7f22d0c5a10b61 0x8b415545b1839e 0x201e186837e900b)))) (q (q (q (w 0x1c7a404c5690ef9 0xdfa405c5650ace 0x6f413047fd8ffa 0x1962406c19f098e) (w 0x4aa407c143027e 0x2a4096481182d2 0x94613982509027 0x14f240ac2bb05bd)) (q (w 0xcb41fe4817848a 0x1ffc30d4819864a 0x94278461b8a16 0x8ec117481b83f2) (w 0x1fee1ea87fa903b 0x48240fc1a10989 0x1cc2410c2e30fa2 0x4aa411c7490596))) (q (q (w 0x2940934825814a 0x20a602786d8904f 0x1754415c6110c1d 0x17c2417c48d105b) (w 0x18442f948318c5e 0x166e2cd85c29067 0x1cc22e1c7e70919 0xb8a38fc71f0ab6)) (q (w 0xe6c185482f905e 0x20de18c8376906b 0x1f8241ac46d1069 0xe5418547e1883e) (w 0x20e632185c0872b 0x17323eec7dd0a8d 0x167c2e3483b9072 0x20f62d782550b8f))))) (q (q (q (q (w 0x16ac2fec6390bf9 0x17ea420c3ed107f 0x210e31a85fb8c86 0x95a422c59b0b55) (w 0x17ba2e3c5af0b8e 0x7140fc48478bfa 0x212e0d082669093 0x1c1438084090e25)) (q (w 0x213e2fd8606909b 0x16ba31fc6410c7d 0x81c0ca459f8b3e 0x21463d386f70b5f) (w 0x16d411285930b75 0x214410686f68b27 0x16ee2ed83028b6b 0x16e2428c7a70329))) (q (q (w 0x114a2ccc1870b32 0x13c09445b98692 0x215625a852690a7 0xab442bc0270555) (w 0x4a401182b090b3 0x20b4171485b81de 0x217e0e781f490bb 0x2186077804f0259)) (q (w 0x13c2431c0510e69 0x12842774865839e 0x21a632185ec90cf 0x21b61b9886b8c0e) (w 0x16b2437c4a10a55 0x21ce1b988719062 0x23243ac7f30bfd 0x21de12383e3021a)))) (q (q (q (w 0x1aa437088730241 0x21e6420812090e7 0x202c39485690f05 0x21ee1a4844c9017) (w 0x1a9a43ec1a103f9 0x1bda43fc2bb0572 0x442440c68d058a 0x37c3be488388e6)) (q (w 0x12d429240df8d36 0x7340fc4885895e 0x1674316488780a6 0xa427884a69113) (w 0x1b8c20486f49117 0x1e64230877c911b 0x79427844618d36 0xc241d9488f83ba))) (q (q (w 0xed422a43b3860e 0x8c0364891866e 0x5640934893803a 0x6240c78296912b) (w 0x226631a8548912f 0x226e11d82410559 0x16cc44ec63b0b15 0x12fa44fc1870002)) (q (w 0xccc00a48a1832e 0x16342c580009147 0x16361eb84808b17 0x229613882730d0d) (w 0x229e36c82730db9 0x1292454c39d0615 0x16742e244a5895e 0x22b601484f49157)))))) (q (q (q (q (q (w 0x9427a48af804e 0x13342a448b18046 0x1ffe3ff85ec9167 0x7e22cec59d0ba5) (w 0x167431648b5839e 0x18b613986ae8b3b 0x20ee170883b04a5 0x22de0ee81e103f1)) (q (w 0x187a45cc1af03f1 0x18ec2f3461f9156 0x20d623588348bcf 0x70619583290381) (w 0xc72455c2770e8d 0x22ee1ff83fb064e 0x22f6210831307f9 0x143245fc3c308a9))) (q (q (w 0x18e430e44f989f2 0x230618c837e8c3b 0xdea461c46d08a5 0x11b418548c58042) (w 0x2326236844c918f 0x4a215ec2bd0d25 0xc2a465c1f9004e 0x20641fd88cd87ba)) (q (w 0x1fac2f648cf86c2 0x23461ae84508fd7 0xc2a3fdc7fb07f9 0x231a469c41b0842) (w 0x14b42a248d588d6 0x23660e881fc91af 0xe5246dc34d08a9 0x1541bf43958736)))) (q (q (q (w 0x6960d881a480ab 0xc0c000889d0bb5 0x214040800d0016 0x360a280b70172) (w 0x43a040c2490a79 0x4a2042c03105a6 0x8b4133439b8086 0x237611682b0913b)) (q (w 0x4a246fc2c9055d 0x128a470c04302d2 0xc9c18d44a3895e 0x239642e848a91c7) (w 0x11ee23d830908f9 0x18c223ec393091d 0xf0c1fd48e78c22 0x23ae1f0852491d3))) (q (q (w 0x1142476c34706ed 0x102c24548ef88de 0x164e2c9818691e3 0x1152479c21303f1) (w 0x25408e48d191a2 0x23de116852a91eb 0x113247cc4c10949 0x48247dc4510052)) (q (w 0xb8247ec253108a 0x1f7417048ff858a 0x14161b285048fbb 0x3cc22a84eb0561) (w 0x240e43584889203 0x123a00bc32b002d 0x241e1f68905909e 0x10b6219842d0615))))) (q (q (q (q (w 0x242611f82490555 0x1522485c0dd0239 0x1f8e26684170fc6 0x7f2486c31907fd) (w 0x161c16c48b99172 0x231601488c4921f 0x4aa488c7c505c9 0x239c307416182c2)) (q (w 0x239e11685268c1f 0xe4626783910a15 0x56c489c0e70251 0x123c435836e922b) (w 0x246615982ae922f 0x48248dc84504a5 0x142a48ec3eb107e 0x210408e491f8712))) (q (q (w 0x156c37b48418142 0x248e017802c9243 0x123a492c1d311b9 0xe2c3254927870e) (w 0x178e2f183029253 0x1702495c55d0ded 0x94c24585c18fde 0x24b6028812c8fdf)) (q (w 0x1b7445381430fdd 0x248437247ef8db2 0x186e30d84b8925f 0x24c604b8155120d) (w 0x1b6a300c6110c01 0x24d607a89338aba 0x24de49784550dee 0x24e61fc834b0639)))) (q (q (q (w 0x24ba49dc55b0dc9 0x24de49b893d869a 0x24fe30985d711fd 0x17224a0c12f0251) (w 0x9409445c98bb2 0x25162c086dc9287 0x122a498c9310cd5 0x24ac36d493f927e)) (q (w 0x142c30784889257 0x252618e83f8928f 0x12e325804b0d51 0x4724a5c31f06ed) (w 0x24d4229494d8142 0xc2c37b836506be 0x24dc49086e50782 0x5ec33549378dd6))) (q (q (w 0x185431d85da929f 0xf0449745db8606 0x133425c46158616 0x5ee0bd864a8c77) (w 0x254630585fd07d5 0x137c4a9c19f0989 0x255e013845292ab 0x130a2eec5dd0605)) (q (w 0x1fdc26449598636 0x92415647f78986 0x2576011837a92b7 0x12844afc34b09ea) (w 0x258e0ab894492c3 0x2342464c3431191 0x1b94375830b126a 0x8a429449358ab6))))))) (q (q (q (q (q (q (w 0x24d437b45338a66 0xfb44278488926b 0x17862f0830292cb 0x14f24b3c3430899) (w 0x25a6292852b047e 0x25ae13c814705c1 0x12a2a1c6370a85 0x1232025c14302ae)) (q (w 0xf4435c37110d6 0x21b6436848e92db 0x25be32185ed0f8d 0x11524b8c0f508a9) (w 0x107449c84f1004e 0x115415489329273 0x10bc498497389e2 0x4bc24649318802))) (q (q (w 0x3cc228812708ae 0x94c04780a10d52 0x1b64498855504d2 0x157426586db045a) (w 0x181c2e286210972 0x17cc321862f0c22 0xe243e385ed0be2 0xcdc1a386e1061e)) (q (w 0x884292849d12e6 0x1b8c29885290dee 0x1b9c37886dd1272 0x1b942bf857d0b02) (w 0x24d437689371242 0x17c648187c68b8b 0x1f92317c0a104a5 0x25223f5c7c70fd6)))) (q (q (q (w 0xac27649038836 0x98249cc4ef1263 0x18ec3784975832e 0xd344b949778dda) (w 0x14a437b89798dca 0x25f6490893712f7 0xe041c6817b0935 0x127447b893282f7)) (q (w 0x18842a28977114e 0x17cc32186110c6a 0x1bc4266836f0bda 0x22043ee45ed8dda) (w 0x4bc0ba840f04f2 0x5ec24d864b0cd6 0x1b742f68381071a 0x1bdc2c185870de2))) (q (q (w 0x245a0bdc6ed061e 0x50c27185190702 0xb64354818903c2 0x1b6c155890101da) (w 0x25e4295855d09d6 0x1bdc2e289370dd6 0x1b74376830f066e 0x1bc449086e50b0a)) (q (w 0x5ec373888d0fd6 0x1fd419b86e1061e 0x14d41f0844d08a2 0x1bd449a897d0a5a) (w 0x248437286ed0b8a 0xf7c4bd417b8dc6 0x248449a893702f6 0x138e3fa894882f7))))) (q (q (q (q (w 0x25241ee834d0899 0x24d449086e502f6 0xd1c4b986f68a6b 0x248437289370a6a) (w 0xf8427145358a52 0x1b940bd853507be 0x17c20bdc9351242 0x115c370830f0712)) (q (w 0x11542288337068e 0x14d618787c689c7 0x24ea2e2c31907f1 0x128449845ed868e) (w 0x24dc0bd85f190ce 0x17ce01e811e82f7 0x14da308c30d06e5 0x12d429d4537896a))) (q (q (w 0x14e625a85388a77 0x14f2321c4b5102d 0x12c4270453d896a 0x139625884e489c3) (w 0x140a283c4b30a0d 0xf8404045038966 0xcee17c833a8103 0x89226bc4ab09ad)) (q (w 0xbec1dd42258306 0xc4617b83108777 0x23620c2c185093d 0x1654000449f809e) (w 0x165e2cb80008b2b 0x22c7c58f0001 0x16cc0c340018b22 0x61e2db81868b23)))) (q (q (q (w 0xc0a11cc5bf0471 0x190411c43038bbe 0x169631c85a48473 0x163a2d3c5d90b4d) (w 0x18cc30b458f8c7a 0x16de31985dc8b67 0xc0a000c6270001 0x18142d143038c4e)) (q (w 0x165630285948b47 0x165a2dfc6050bc1 0xbf40c245978b96 0x12bc25341858952) (w 0x20625a8080894f 0x12e2254c0271115 0x18540bd45cb90ea 0x10142df45d98dd6))) (q (q (w 0x18640c24405881a 0x13c42368956881b 0x176449b892f0686 0x177612d881c8bb3) (w 0xb822efc5590ded 0x9e417245e18572 0xb8c2ce850c8c0b 0x16f62ca85bc8c2b)) (q (w 0x17642efc5df0ddd 0xfb442383748bb3 0x23aa30bc08f0076 0xf64295462787ae) (w 0x21c408f43d98a4e 0x1aa231cc3750c67 0x26c2cb463d823e 0xb8a320c121013e)))))) (q (q (q (q (q (w 0xdc23f5c7c51102 0x3b436d46338c66 0x23fc170868d0576 0x3641da8450902f) (w 0x222e0ef850690eb 0x23ae27688d989ea 0x2472312c5bf0c49 0x240620780950272)) (q (w 0x1bcc48ec5570ded 0x240249ac5d91263 0x5ac33586a9007a 0x13ec3f8490182fa) (w 0x23c09347f189fa 0xcdc06c845292af 0xed419b844c92e7 0x23ae1a388ea92f3))) (q (q (w 0x1b743e286050cd5 0x5d4097817702e2 0x1816375819482ef 0x130a4bdc15505c1) (w 0x9f4131497d862e 0x2606250896892ff 0xff24c1c4a109d9 0x29c1fe4985862e)) (q (w 0xdcc0028596930f 0xfb403c83ba9313 0x26242fc498b87ce 0xf9c1f680790776) (w 0x26361a6845280f3 0xc84181498f81d6 0x262c1da85f702f6 0x1bcc36f86e907ce)))) (q (q (q (w 0xc2c1e0817a8607 0xb440ca498b8dd6 0x264e19d836e9323 0x262a4cac3c311f5) (w 0x3ac24049978686 0x20b42454999917e 0xc1c0bd499b85c2 0x26624cec6eb1302)) (q (w 0x5ec1a68305060e 0x3ac45f49998786 0x268607a898c933f 0x13d24c4c9890bd5) (w 0xd3425089a383a6 0x269637b855d0db6 0x24dc0ef83050a0d 0x269e250898309ea))) (q (q (w 0x13124d2c9a51261 0xab24d4c4c90652 0x254424545218a42 0x26964d285de92a3) (w 0x24240bd83070a79 0x23dc29484a309d6 0x210436c49ab845a 0x1a3435481371356)) (q (w 0x113406c80ed01e6 0x24ac376830f08a2 0x1b8c4468931134a 0xf9c1e887e49257) (w 0x21a42fd87db00f2 0xe2424486070c16 0x3b415649ab861e 0xc1c29484810102))))) (q (q (q (q (w 0x1b6c0bd822d060a 0x1bdc2ac855d0dde 0x185c09340818906 0x24a448b46178252) (w 0x185e30b812f02b6 0xac405082210fdd 0x25a430b84eb0d52 0x3b422a83370b0a)) (q (w 0x5ec18283070902 0x15642ae86ef0db6 0xc3c24186eb0dee 0x26ac37880810db2) (w 0x110428d86ed08ae 0x1b7c36486f50dc6 0x223449889a51256 0x13ae124853c8103))) (q (q (w 0x1b6c2ac89a10ddd 0x1fbe37b86178aba 0x1b740a1839b0d51 0x115c245812f0b0a) (w 0xe2c32585fd0c16 0x112c4d584890de2 0x17f430587ef08ae 0xc3c04083b507ce)) (q (w 0x24c428d89a50dda 0x1bd436486df0882 0x206497888d0dc6 0x8c23f7c08f07fd) (w 0x24a615882af047a 0x24ae04089951261 0x1bba4d2c5c30239 0x120c37b85591332)))) (q (q (q (w 0x26b613b87e29357 0x20449589ab1261 0x3a41574081925e 0x2322497c1d31257) (w 0x1b9a4d5c309078e 0xf9a4d7c0810b06 0x1fac36e49b1876a 0x1a34440896a8fd7)) (q (w 0x1b740a587ea92d7 0x253a3f5c64b0d1a 0x253e36e87eb12d6 0x141a4d9c7df0dd9) (w 0x5dc4a749b58396 0x269c224898082ef 0x185c372494f8dd6 0x216230bc6f70ab6))) (q (q (w 0x229c06b822d10ee 0x3cc470498184d2 0x260447f81350d52 0x25ac3f5866b0022) (w 0x1a3424885d90dee 0x13b23f5c6dd08de 0x25a422484f5136a 0x17343e68977093a)) (q (w 0x253c376830f0fd6 0x1b8c37a86eb0c2e 0x1564377855b0dca 0xc1c182855d0db6) (w 0x1bdc2ab86f30bb2 0x26bc37880810dce 0x25ae04086e70b0e 0x26061c284fb0a15)))))))) (q (q (q (q (q (q (q (w 0x1014181852f0fc9 0x25dc0c286191302 0x253c376830f099a 0x1f343ed88890c2e) (w 0x17342e885d30bf6 0x1bd436f86e902ee 0x1bbc2ad86e50dc6 0x1bcc2ec83070ab2)) (q (w 0x20437386f70aae 0x5de4b589af0de2 0xed4187899d0dd9 0xf41c6890110e6) (w 0x1aa4335864b012a 0x5dc0b5817d02fe 0x26bc378896b025e 0x155c2ac86f30dde))) (q (q (w 0x1b9c37a836d0dc6 0x24ea0bbc6f70102 0x5dc49886f7132a 0x1b6c2eb87ea82fb) (w 0x12744bb855d0c46 0x1f0c4b4830d062e 0x1bdc37a86eb0786 0x10842c186f1060e)) (q (w 0x24c40be893b0bb2 0x1bdc04086e702ee 0x5fe116885882ef 0x1b9c0be849502ed) (w 0x20437385870102 0x5de11682608103 0xc2a0bec08d01ad 0x222a30bc47308e2)))) (q (q (q (w 0x21ce27684f506ca 0x264c2f3c5e70b75 0x101c18783551117 0xf4e1e983890a6a) (w 0x1bc226bc62509ad 0x68c26246258afa 0x253e1cd864a9203 0xc2a27fc4ff09d9)) (q (w 0x25f220ec427083a 0x100c244496b89ba 0xc9c4ac497d88c6 0x10bc18549af8986) (w 0x17ac19d442f886e 0xf741b087c8936b 0x26de15d82e08f93 0x143419181ad09ad))) (q (q (w 0x25448341ad8a16 0x165c2f54323827a 0x253e4a786a889af 0x1b7249ac3071269) (w 0xfc40bd49119222 0x1f7c2508327135e 0x5ec19483f887e3 0x8b40e582aa9373)) (q (w 0x26e61e189b89377 0x265e26e8997134d 0x26f61b2835f0899 0x1bba4dfc3610615) (w 0x109c0bd89c18ab2 0x156c37280810786 0x127427649c39262 0xf9c2ff87f30972))))) (q (q (q (q (w 0xd0c4c186ed061e 0x5ec49b898b076a 0x132c19889c10dca 0x1b8c498855b0802) (w 0x3cc27149c59386 0x10dc33583230d52 0x179a4e3c40102f6 0xd542b889930722)) (q (w 0x182c29a848912fa 0x17fc2fe88311112 0x1b6c4e383b507ce 0x1b7c37483890aba) (w 0x156c37284010dce 0xfc4376830f09ce 0xdb44988081138a 0x20431289c30dc6))) (q (q (w 0x179e4be807887e3 0xfc637b83f11381 0x1aa44bec0e70735 0x1f140a781430d1a) (w 0x1f1609785810dba 0x1b6c4a7c0ed129d 0x205444081570286 0x1f1413486dd05be)) (q (w 0x4bc37b85550b02 0xc3418789b2902b 0x17a420385b69367 0x139c4d989930606) (w 0x16de28d86df0dd2 0x26cc2db84850605 0xedc4c444858a36 0x17ec181899307ce)))) (q (q (q (w 0x251c30384fb10d2 0x1b2436f848912ca 0x1022dbc3890dde 0x168c00381570286) (w 0x20ac30c84bd091a 0x18a431881850f9a 0x222c27d89810c36 0xe2436f86e906e6)) (q (w 0xc3c2db8403080e 0x26042ed81848083 0x21a430e86290972 0x1044a244bd8bde) (w 0x16dc2038403097a 0x14244cb86ed061e 0x1bdc28d86df0dd2 0x1b944dc86e30996))) (q (q (w 0xf4c2f340418dde 0x18c443485fb1056 0x15c4187850b0c52 0x265c1c480410dda) (w 0x26e4371857d0de2 0x1b2436f86e90996 0x156437786e50a36 0x26644ca40418dee)) (q (w 0xedc26b833a87a7 0x1e41f380050602 0x21a42fd87c706e6 0xe2424489650c0e) (w 0xc0644782ae800b 0x1b7430288170396 0x1604134828f052a 0xede37b8555102a)))))) (q (q (q (q (q (w 0x21ca25ec03500d9 0x205c22984550a3a 0x16043e286dd05ba 0x14341db852d0af6) (w 0x18242eb88890c7e 0x142437b86130c1a 0x1aa4076812885bb 0x4bc0a781430d1a)) (q (w 0x135c16e848c89af 0x222c19b803b09f6 0xe2437487c706e6 0x160436e8403080e) (w 0x26cc002840b0cd6 0x1b8c36f86c90a36 0x1bbc2ae86db07a6 0x10437286f70ab2))) (q (q (w 0x24c41f886e71242 0x253c34640058102 0x4bc0a781570286 0x14418860d091a) (w 0x1b6c1c485810dba 0x248437b86e50aba 0x20431280810dce 0xe444d386ec800b)) (q (w 0x22243e3888b066e 0x1bbc36f86e91062 0x1b6216ec3890a12 0x1664134826b02ee) (w 0x12fc10082e1032e 0x6b40c286dd09a2 0x18642c0850b0a1a 0x178c2df861d0c52)))) (q (q (q (w 0x101c24385ef10d2 0x174c2ff8303090a 0x1b7c374838905ba 0x1b6c28d853f0d92) (w 0x118c2b885750aba 0x265437189b308ce 0x1bbc372800508ae 0x248402086f70ab2)) (q (w 0x24c404086e707e2 0x1492002c0810c4a 0x15fc0024041878a 0xc9c4a540058102) (w 0xf543fa408186ee 0xec028863c835b 0x364078863c8403 0xec1f383b508aa))) (q (q (w 0xb761bb837b061a 0x114a1c8c04b09ad 0xf740d643d38c2e 0xfc619f84fe835b) (w 0xd1c242c8c508a5 0xf9c1008806890f 0x1fd422983b501b2 0x18dc2454201868e)) (q (w 0x135e050812089a3 0x1b6c27fc0f5117d 0x168e2ad86e50aba 0x15542c082691221) (w 0x120407684e30a3a 0x262c183832f073e 0xb7443983610f92 0x1bc437386eb0402))))) (q (q (q (q (w 0x1b841a389a70dda 0xe444a24201800a 0x168c371820105bb 0x156c36d86e5068e) (w 0x175c2d085fb0aba 0x1bdc37386130c0e 0x80649880050dc2 0x1b92271c31302f5)) (q (w 0x15742ad86db05ba 0x1437082010916 0x1bdc4e086f70dce 0xd1c4d342018dea) (w 0xb7649086e51382 0x168e37b80050dc2 0x26643fa45b79262 0x1b944e085db8786))) (q (q (w 0x1bdc00286e10ab6 0xc3418145e79262 0x251c1c0838f06ee 0x1f6c3f2856b0a5e) (w 0x1334303860b0bf6 0x192a181c6e5068e 0xe041c9837b008e 0x1b841a383030912)) (q (w 0x1bb4378851b000a 0x1b8c2ad89c10dca 0x1b9c37b85b70bce 0x1bda100c2011262) (w 0x3d449242dd85ba 0x9ac13781868607 0x13f427d82e10b7e 0x148422a44fd8ae6)))) (q (q (q (w 0x15ec159888101da 0xdda290c6f70a5a 0x142c1c0894b0652 0x13f429083b70996) (w 0x1b741c883030db2 0x100c205866b0b02 0x176c1a386e3080e 0x156c37786db0dca)) (q (w 0x222431f85590aba 0x184c30686090bae 0x1b8436486df0dd2 0x1bd420086f1000a) (w 0x24c410085a30dee 0xd2c1bd43918dce 0x149227ec047076f 0x14be1df85218a62))) (q (q (w 0x24ea271c4e307f1 0x1437086e30bb6 0x13f2298c6f71262 0xe644c5439f873e) (w 0xd1c023839f06f6 0xe4c4b1848c8733 0x156c37283990c96 0x1bdc1c886f50de2)) (q (w 0x1437086e71262 0x14c21c8c6f71382 0x1b9c10083910812 0x5ea100c6f71382) (w 0xc54185839187aa 0x1bac25087df07e2 0xe661cb88a8862b 0xc2c278839712b9))))))) (q (q (q (q (q (q (w 0x138c1df86eb126e 0x8042be86f4873f 0xc2c1df817a89c7 0x26742ef417b8dd6) (w 0x2702298c53f07aa 0x14c421c84d9062a 0x1437082011262 0x138c29f85e70dee)) (q (w 0x20449e89c0862b 0x1bdc00286e1062a 0xe4421c43158bce 0x179c18a839d1382) (w 0x1437082011262 0xc5637b84e30a7e 0x5ee1cf833f02f5 0xc4c1be802506ed))) (q (q (w 0x27040bd833f873a 0x5ee37b80050dc2 0xe464b085ed1295 0xe441cb898b1275) (w 0x8ba1c8c0050dc2 0x2314094439f847a 0x1bdc1c889c089b3 0x1b842f683768723)) (q (w 0x98a298c6f7000a 0x15ee11685290c86 0xb84159892f1101 0x1b7429f857b114e) (w 0xf9c04783b51266 0x1bdc298830d07da 0x14370839d060e 0x175c2c289c10bf6)))) (q (q (q (w 0x1bdc24586130c0e 0xe4429f888d0dc6 0x1364354453182f6 0x161436e804b0286) (w 0xe441ce8531025e 0x24c4373831502f6 0x138c00286e10402 0x142c307848e8097)) (q (w 0x806204848e82f7 0x270218ac0ed1265 0x1b8437b8453068e 0x1b943468315000a) (w 0x1b9c37b845d08d2 0x1fda025c04b08ae 0x123a18ac4c30662 0x183c28743918a86))) (q (q (w 0x43a1cec39308fa 0xc4c3e144d985a2 0xc343e7897689c7 0x12541bb849d0fd6) (w 0x1b94243834711d6 0x156c16e86ef0db6 0x1bc437a85590aba 0xc142c385830afe)) (q (w 0xe5448e86f30bb2 0x14370804b126a 0x23f2002c6f70dd6 0x6ec272404b8126) (w 0x11a438a42dd8662 0x1c0c1a3870c890f 0x4a2298c55b0ab2 0x12436c454381c6))))) (q (q (q (q (w 0x1be42b487028af7 0x1a3a2d1c0ef01e2 0xe2c326815b090e 0x1c041e18710890f) (w 0x181c2fd83eb0abe 0x1bfc0478487091e 0xd2409681290e1a 0x114c1da8025069a)) (q (w 0x121e2d1845708a2 0x1c522dbc5590e29 0xf0c38885bf8aae 0x11541da83eb0e02) (w 0x23c2db870d069a 0x181c2fd85a3025a 0x121e41484870916 0x7e22edc45d0e29))) (q (q (w 0x177e0ff86d91052 0xabc15985db11c9 0x1c3437c81d30bbe 0x121c38185650ad2) (w 0x144c0fc44878b46 0x73415745db89e2 0x17b602185428bcf 0x50c326868f0d56)) (q (w 0x18160978157029e 0x1be2304c469127d 0x9e438946198aba 0x1896052866c8c37) (w 0x1c52318c1cf0561 0x18f638186378ab6 0x1c4c42684170c49 0x128427a46258906)))) (q (q (q (w 0x134c26a87f08c7f 0x1356459870a89a7 0x192e15781cd0db1 0x4a438a82ed0c32) (w 0x1432346c8290b46 0x74c15844fb89f6 0x165c11186f90d93 0x2d411c800b0442)) (q (w 0x143c2a084d30106 0x106420985e30a1a 0x13e438684fb001a 0x23c38386cb0dfa) (w 0x22242e885a50b9e 0x1c4c13c82e70ba6 0x8140b2866d0afe 0x5a432685830e1e))) (q (q (w 0x1bec38a82c5025e 0x4a40af868f0d1a 0x2e41485a3025a 0x1c34006c5650e05) (w 0x1bfc1bd83b70692 0x1c3c326800b071a 0x4a42c181690932 0x32005c8290b46)) (q (w 0x36414837b0692 0x20a400683b70e19 0x1b640e68618801b 0x184c2eb82e30bbe) (w 0x2c382812f091a 0x168c094868d0df6 0x16e438140839052 0x1c142d1845708ba)))))) (q (q (q (q (q (w 0x192c37c40b58016 0x20c15981698576 0x1a3437d85a3016a 0x3638a800d0702) (w 0x4bc0968625090d 0x2c38288290252 0x2d634686fb0b46 0x1c34171859d09f1)) (q (w 0x114c326834d040a 0x1174347870302b6 0x4bc041845708d2 0x1bec41485a30252) (w 0x15f438783890d1a 0x1c1400686ff016a 0x1c52005c7150016 0x1bec00582b302d2))) (q (q (w 0x266a005c5a30d1a 0xc2a006c41704f2 0xac2041c47708ea 0x5a615780b5847a) (w 0xaba111c7090329 0xf54292423981da 0x46c48342bb87be 0xede10b81f885cf)) (q (w 0xaea209c1cf055d 0x14c1bf42bb8942 0xf561ea83c48833 0x121e45c81a703f9) (w 0xf74463449983a2 0x13ee04a887889a7 0x1aaa2a0c19d0989 0x57c09445a38016)))) (q (q (q (w 0x17ec44c45a581ca 0x174611582aa8b9f 0x10f621e8307087d 0x5a21fc2130db1) (w 0x174e03780730372 0x177e16982d10445 0x1fb2312c1b5034d 0x12244a3860b0ad6)) (q (w 0x128446c464b899a 0xcc4185468d9306 0x1b2e25082bb135e 0x88a36dc19d03e9) (w 0x142a370c28d0522 0x20cc1c2836f06ae 0xd5e3e686290c42 0x11421c2c14d0d15))) (q (q (w 0xc9c468830b07ba 0xb62372c3ff07f6 0x1bae0f086e9847a 0x26fa376c02b08a5) (w 0x1bbe22a845307ae 0x8fc11746f5864a 0x98a37bc52b0a4a 0x9c0fe47078516)) (q (w 0x1f3e3fd837c8f8b 0xf0c292823f0a55 0x1fac117852a8fd7 0x73449447f18786) (w 0x1fee0d082648fef 0xb8a403c2ef00d9 0x8c240ac2b90296 0x205e15782b1058e))))) (q (q (q (q (w 0xdea414c3650a0d 0x4a237ac37f0dea 0x1f3c486487981e2 0xb23e7c3191182) (w 0x141a440c1df03ce 0x10041fe488d83ca 0xf1c1eb84529133 0xd7c27a43c792e2)) (q (w 0xe34287435f89de 0x5ee1c4817a914f 0x1a6a454c0a107d5 0xdc03a48b3858a) (w 0x1abc0a08650918f 0xd0c46148d98e76 0x239628084ee9187 0xdc247ec0a111f9))) (q (q (w 0x2234157490d8712 0x1d12446c35f09de 0x652488c6610426 0x8342d7491d8f3e) (w 0x248639281948b5f 0x7e2498c0f30561 0x3bc15749338042 0x24de49982ae926b)) (q (w 0x1aec0ca893b8386 0x24fe35d8194927b 0x190a4a2c73d0329 0x151a321c52707b2) (w 0xc3c39b44d189a2 0x128426249478e7e 0x258612082aa929f 0x258e0db81b103e9)))) (q (q (q (w 0xaba4bbc3d70789 0x25824c4c1c3116e 0xe4c3b3423b8476 0x117c35349618716) (w 0x11a43c5445f88ba 0xaba22fc45f0d32 0x262e07781290046 0x12024cac30f0dfd)) (q (w 0x9445f49978b0e 0x266e0e784f49333 0x11fa4cec40b12c9 0x11824d3c305060e) (w 0x2ac1fd446188be 0x73402281f8935f 0xe941d4830a9367 0x23960e388e48753))) (q (q (w 0xebe1d783050761 0x33a1d8c3890919 0x211c1b749b98022 0xeac185484787ce) (w 0x26fe07684508757 0x270619883270fbd 0x1aa24e1c4df0989 0x1b1a4e2c4f503a2)) (q (w 0xd344e3c6b70ab6 0xdea4e2c4a1138a 0x157436349c9868e 0x7403849cb8d5a) (w 0x6a40d9804d090e 0x1024207867a8353 0x1a1c2058796939b 0x105c33b4687939a))))))))) (q (q (q (q (q (q (q (q (w 0xc241d647718ee2 0x1dc43bc43ad860e 0xce43da46878d0e 0x19d4205875c8ee3) (w 0x273e01181f4939b 0x24fa119c23304c1 0x206a4e8c2d305a2 0x273c0fd481b83a2)) (q (w 0x274e4e286c2939f 0x524eac30f120d 0x55c35c49d78656 0x88a407c80f0c92) (w 0x35a4ecc2190436 0x53c41749db810e 0x1084269482f8572 0x134e25985048843))) (q (q (w 0x2362282c2830dc1 0x12bc25446e1901e 0x203e44289688953 0x32191c40b0645) (w 0x4dc353400d82aa 0x14f429348d98f32 0xc6c3ef496987b2 0x277e1a386f493bb)) (q (w 0x27863b6838b0cc9 0x278e323838b0d2d 0x2796140827b0329 0x1eb249cc4b31271) (w 0x1a4a4f3c76d061e 0x9c49949e98292 0x13144d484e493d7 0x27be1c489d493db)))) (q (q (q (w 0x27c63d684cd0f81 0x232a4f9c04f0a85 0x148c25248cb809e 0x27de01281f893eb) (w 0x1d824fcc0a3024d 0x20424fdc659071a 0xd7c28348118092 0x13343d949fd89de)) (q (w 0x1e8c0ca49ff8f52 0x280e1a588029403 0x2816253852308a9 0x652503c1cf126d) (w 0x98a504c2c9058e 0x8b43214a0b814e 0x25a40cf84a2941b 0x234a507c22d02ee))) (q (q (w 0x12bc4f24a1188ee 0x284e257819493cb 0x1da250ac2270329 0x151250bc661071a) (w 0xbcc49b4545899a 0x286e06d85969433 0xac250ec0ed08a5 0xd344b84a1f918a)) (q (w 0x288e41484f09443 0xac415782cf1429 0xffc19388cc944b 0x89c29d4a2787f6) (w 0x8445b453b845a 0x16c2514c2ab0562 0x7840fa4a2b9162 0x27f40f184ee945b))))) (q (q (q (q (w 0x28c60d08260945f 0xb1c49f819b0d51 0x24fc14082610592 0x1b0a354c2c9058e) (w 0x1aa41168a338aae 0x83436d46a98d8e 0x28de18786b2946b 0x252a03cc30f00f1)) (q (w 0x6a40e0494b868e 0xe4c4a588ed0c92 0x192c35f86b70702 0x1b0436385590ab6) (w 0x6a620483e50d7a 0x1afc35b834709fd 0x155c36185590ab6 0xb1c49f81a90d6a))) (q (q (w 0x1b1417582e90592 0xb2c34584690b02 0xf0c51041a98d8e 0x192c35b84090d6a) (w 0xe242ac86bf0ab6 0x155c36181a90d66 0x1aa435e85810d8a 0x1a2c36386b908d2)) (q (w 0x6a62c286c10596 0x1b0c0e0c9c50d7d 0x6a42ab855909ff 0x73c51a41a98d8e) (w 0x8ec4b18a128d53 0x9fc1448a128477 0x256e4ad88e69473 0x28ee013802b117d)))) (q (q (q (w 0x65251ec67d0329 0x284c4b44a3f8f36 0xa0614282811483 0xc2a142c7630329) (w 0x69c4e74763874e 0x28404986769487 0x5340a486448cef 0x1ab404a871c948b)) (q (w 0x2543804a478cde 0x196233bc6770cda 0x652380c139027a 0xf0c372478d8f1a) (w 0xca419887c28dcb 0xc9419687c29493 0x293605082549497 0x12527c55d0f31))) (q (q (w 0x27d41584a5183fa 0x25c407a81d309ea 0x1e442ac879893eb 0x1c8425b89f514a7) (w 0x156c3cc4a55949e 0x295652a8a578efa 0x7f44c481af0f19 0xac4157823d03f2)) (q (w 0xa4012802b0dce 0x1b9e527872114aa 0x293e506854f11cd 0x8ea30fc61f0975) (w 0x4ec1704a2d945a 0x144c517427184e2 0xda42834a5589de 0x43c01b847886d3)))))) (q (q (q (q (q (w 0x6dc10e4a598226 0xaac12c81f4843b 0x2976116852894b7 0x13d252fc30f06e5) (w 0x298e0e78a61869a 0x156c2ae876f0e3a 0x9e44bd4a658ef6 0x299e434890c92f7)) (q (w 0x27f452a81e5126d 0x1dea534c1cf09de 0x118c2f14a6b8aba 0x10544934a6d88ce) (w 0x136e26d8540882b 0x9b613a826d0b31 0x1dca13ac1cd1451 0x6ec4e745998ab2))) (q (q (w 0x249e40f81a113da 0x1dda514c02f021d 0x1240944a6f8aae 0x29ce0e881f894e3) (w 0x1232424c0451091 0x14c0fc4a7588ba 0x243253cc1d114ef 0xd344fa4a7b866e)) (q (w 0x12842ad876f13eb 0x2994535871d0ef6 0x1664371877b14de 0xd241bd45998ef6) (w 0xbb450c46e3808e 0x270e0ce89c28edf 0xf1250cc205114d 0x95a295c52b07b2)))) (q (q (q (w 0x65c0f94a65832e 0x29ae1c98a7483e7 0x162a128c19704a1 0xa8c08e458b813a) (w 0xe243f14a6f8b52 0x162e04c858a94eb 0x1bd235ac6770d69 0x29f627a88b1004e)) (q (w 0x13c253fc1c709e1 0xeaa540c1db03c6 0x6844e743a7874e 0x6f60de89528757) (w 0x254e11e824104c1 0x1e0a541c0251501 0x1ce23c1c5590ab6 0x2a1e3a48a858ab6))) (q (q (w 0x8923c3c5570f0d 0x15dc2a342258b7a 0x24aa2bbc63505c2 0xe2c3b545bd839a) (w 0x24ae245848d0812 0x2a2617b82fb07dd 0xec0cb81fb0009 0x1ec1124a8b83fe)) (q (w 0x246c4a641838306 0x14c45c42258142 0x1e1e2ad87869237 0x2a362ac85570f61) (w 0x24ac24584090cc5 0x1a944f182009257 0x1f044f0820093c7 0x24ae49589e308d2))))) (q (q (q (q (w 0x258432a83890cbd 0x1e2c2b087be93c3 0x137c26347878f0e 0x2a3e10481f893c7) (w 0x186c3364a918386 0x22ac338461b914a 0x25c33448a5914a 0x7ea455c3e50cee)) (q (w 0x1e7a549c20f0336 0xd342784a95910a 0x2a662ae878a952f 0x1f72119c19f0465) (w 0x4522bac5750ada 0x3c0364a9b806a 0x2a7e23486a2953b 0x1caa11fc23f0329))) (q (q (w 0x442550c7bb0aba 0x2240884aa3806e 0x2a62238c471154b 0x8a45054a998ad2) (w 0xbc0374aa784fa 0x223c28384f09553 0x53c0ab86469557 0x21a42fd8078955b)) (q (w 0x1eec2ac87ae80f3 0x1e2c2b287b4955f 0x10242a447838f06 0x156c3c24ab184e6) (w 0x9cc3b547858f76 0x22406b4ab38dfe 0x2ade09b8692956b 0x28fa55cc1db0329)))) (q (q (q (w 0x1ed251fc9210ace 0x159c3b24abb8abe 0x15143974abd8e36 0x1eca2a2c7270e56) (w 0x191a55fc72f0ace 0x1e22560c1370282 0x1ca2561c7b30aca 0x15643984ac58aba)) (q (w 0x1b1a564c567158f 0x159c38648d991b2 0x15643634acb8df2 0x1922567c6bf159b) (w 0x1b0a1c2cac1070a 0x2a6438f4ac18ac6 0x242e09b890a8e3f 0x2a66490855d10a1))) (q (q (w 0x2b462b1855d0f7d 0x2b4439885570e59 0x2b562ad865695a7 0x1e0232dc1410cb5) (w 0x2b5433247818ab6 0x2b5e099869a95ab 0x1d0a56cc0b101a5 0x19c2341c68302aa)) (q (w 0x19a256dc143027a 0x28f256ec14302aa 0x50409e86450432 0x4f409b8666947b) (w 0x19a40a4868a95bf 0x1e740ca4adf95be 0x19d420b876a95c3 0x2b9620b872e95c7))))))) (q (q (q (q (q (q (w 0x291433381530c8d 0x1a2420b87c0948b 0x2b96572866e95cf 0x123457183890fad) (w 0x19a23ebc4830916 0x1912571c14102a6 0x2b8e5718649027a 0x43c08a83e30115)) (q (w 0x5cc10c82f495d3 0x2bb6168891c95d7 0x1caa562cac91589 0x280a577c7af0ace) (w 0x2aec3df4af19162 0x148c4394a8d951a 0x1ed255dc45308aa 0x1f5a579cac9158a))) (q (q (w 0x36422b811d0fce 0xb23ebc455089a 0xb4c57547e786ba 0xa0613d828095d7) (w 0x113a4c8c2d31321 0xe2c330444f81d6 0x15743e04af58ed2 0x155c3db4af78e5e)) (q (w 0x62c1194af98f76 0x12c625884c28467 0x5ce165817305e9 0x283257dc31907f9) (w 0x238a57ec9bb0946 0x264417a4aff87ea 0x3a446f4b0182de 0x1a740ca41c98392)))) (q (q (q (w 0xb2c0b782f49607 0x19bc205871c960b 0xe4c234864a960f 0x1a44395872f0e4e) (w 0x21e2584c55d0c9e 0x2a40954b0b8086 0x22143724b0d8086 0xda2442c3c301e2)) (q (w 0x82442441e783ce 0x212612688aa86d3 0x256a2f6c15b0bd9 0x28f456d48ab844e) (w 0x283e0c58a0e92b7 0x149251ec1891485 0x5744894a438942 0x18260a78608961f))) (q (q (w 0xe720efc1df0329 0x54c3374b11899a 0x840954b138c9e 0x2c5e0548127162b) (w 0x1c6a51bca370d79 0x195a58cc727061e 0x280258dc64f0ad2 0x247258ec2c9058e)) (q (w 0x8e258fc2c9058e 0xb4417a42398596 0x2c8e1c68a5e9643 0x217a592ca890e99) (w 0x6844f64b278336 0x1c74204872093db 0xb240e789fc8e3b 0x279c01e84fa93fb))))) (q (q (q (q (w 0x1b1c33286890eda 0x10243f644fb8ef6 0x196456b86b88fdb 0x14c5014385870a) (w 0x1e64204877a95af 0x1ef42ab87c08ef7 0x2cae098869a9653 0x16d6490855d0b69)) (q (w 0x1cbc3958b110e4d 0x2cb654989209623 0x1c6a560cac10d59 0x1cba4f7c72113de) (w 0x159c3c8471d8e3a 0x86c17a4b2f8e42 0x1dbe0e6876e9663 0x27f40e78a2f05e9))) (q (q (w 0x14252876f151a 0x70c0ca476f8b0a 0xba45038a8c93fb 0x1dbe002876f05de) (w 0x216416382c91481 0x28be11681770336 0x28bc1748afd0501 0x1dbe002876f045a)) (q (w 0x9841d582270b5d 0x70c52d4a2f8342 0x28bc17782e913ca 0x16143b78927095e) (w 0x2796569876f800a 0x2c42517c76f15e5 0x29063278ae51626 0x83410382290b69)))) (q (q (q (w 0xfac427892a8b6b 0x26f407583b5070a 0x13c40f38507005a 0x1c7c43c8a03069a) (w 0x23c10982f30b0e 0x9840f581ef04c6 0x28bc3b789e50b6a 0x102400282070b0a)) (q (w 0x7ae3b78af70b32 0x199457389f10739 0xe76520855d0f76 0x1f5e1e1834d0fad) (w 0x16d45058ae30739 0x84c4f281eb162e 0x142c281ff05e6 0x24cc55d41eb8ede))) (q (q (w 0x2bcc38f81d1069a 0x7ac002876f0b0a 0x29e44f742f393ca 0xe762cc808f0e4e) (w 0xe4c4838a7913cd 0x141ce855d0cca 0x16640978af30812 0xbd41798263011e)) (q (w 0x2a843b7858703d6 0x1dbc57b876f0b0a 0x29e43eb86c6873b 0x16d6579871f0aba) (w 0x16d453c87d70d59 0x282c0548af30e3e 0xbcc131808f073a 0x4bc002876f0b0a)))))) (q (q (q (q (q (w 0xbce4f281eb05ea 0x1140fc81d115e5 0x140f582f3073b 0x15b41c841eb8ede) (w 0x193c26683930c96 0x206a179c7310e4e 0x1834444850b09ee 0x19944f8839308fa)) (q (w 0x2a8457982f30aba 0x1dbc00285850812 0xbce2cc81eb05d6 0x2bda23ec19b139d) (w 0x652179c76f05e6 0x273c0cd89d10cb6 0xbcc1c282d305a2 0xbac17685871196))) (q (q (w 0x2662176c00503d6 0xbce51d81f91266 0x19e4285c55b0d11 0xbcc3b7871e8adb) (w 0x7ac17582ed13ca 0x11453942ed800a 0xbac3b7839c8b6b 0x7ae176800503d6)) (q (w 0xbae3cc855d0e41 0x7ae3b7858703d6 0x12bc2d7822915a5 0x68413089270756) (w 0x1dbc002858503d6 0x2ba458484fa83d7 0x29e4571893303ce 0x128c1b481c51036)))) (q (q (q (w 0x232c12c86430502 0xbbc13d8585139e 0x161c34382e905e2 0x1dbc00289e50506) (w 0xbcc38f425983d6 0x7ac177876f000a 0xeaa12cc9e504b2 0x7ac002825905de)) (q (w 0x7ae2c3876f05d6 0x96656d8add0d5d 0x19ba140c1530ca1 0x25a2176c71702aa) (w 0x8b449284a31156 0x586024816085e3 0x16221cec0eb07a5 0x28a21e9c48303d6))) (q (q (w 0x115c4a844fb82da 0x192e22a8453076a 0xe6c140c2810ce1 0x166232dc12f13f2) (w 0x1dbe200840907f6 0x1a4c05181490ce1 0x8409780e30256 0x21e655b86ae8faf)) (q (w 0x232e07180a30ccd 0x24ca483c1d114c1 0x5b4087492b83fe 0x1c5c2b4873892a3) (w 0x53c0a1868a937b 0x228c066487990f2 0x50c4de48a381a2 0x2796008806e93a3))))) (q (q (q (q (w 0x1f02409c04f1025 0x15643e049ef8ab6 0x27bc3c449f98f66 0x2576015895c93df) (w 0x7e2514c045076d 0x11f2517c8b114aa 0x744517447d8422 0x8440cd81f4945f)) (q (w 0x1e1c178871e9483 0x251e4a3873494ab 0x2b4c5468a630009 0x2bca52dc4a514aa) (w 0x236c530ca5b05e2 0xe641bb48db94aa 0x279c2ae8b1886ef 0x2bc4257837694c7))) (q (q (w 0x17ec1f3830d14c6 0x114c22b848b0c0e 0xf042cc834d0812 0xbc446d83b50786) (w 0x298452d8a5507a6 0x2a3425288af05e3 0xa4010880291b7 0x9c484896894ab)) (q (w 0x236c178822d11ce 0x2bca46dc80b0946 0x236c178890981ea 0x8401385da91b7) (w 0x15743b645db8052 0x176e2ed800494b7 0xbc61e982f111b6 0x236e0ab81550c89)))) (q (q (q (w 0x4bc32d80a30736 0x232a1cdc12f024e 0x1f5c095814f02aa 0x21e232dc12f0042) (w 0x27443f447d781d2 0x232e1d184fc8fd3 0x11e24e8c65b0735 0x7344054a618c4e)) (q (w 0x1b8410b8a290b6a 0x7ac1cd848303d6 0xe6e1e9800505e2 0x2ab4349814d0ca1) (w 0x196c3eb87e89017 0xe6e17881eb0736 0x196e35d81430e79 0x11c403980110ec5))) (q (q (w 0x28a401780451126 0x4bc1e98471842e 0x120c3708259000a 0xe6c4e8865b10f2) (w 0x21e407581eb05e2 0x7ac178839b13a2 0x1b8a1cdc9ef05e3 0x3c449643a38746)) (q (w 0x196e0e682b087a7 0x16e21e3c0f5078d 0x3d422945b981e2 0xd242424345868a) (w 0xc562588314890b 0x8ca258c94308a5 0xd241e341bd837a 0xf1e42486b48467)))))))) (q (q (q (q (q (q (q (w 0x191a35ac14b0c89 0x199a371c14702a2 0x3c44c646b58d6a 0x1f5e0e684868ec7) (w 0x193a424c32507f1 0x22c40944893840a 0x79e0f384f0925b 0x250e25784b309d9)) (q (w 0x33c06a82430119 0x27460fc8004931b 0x1b8c35a49ef83fe 0x1b8e45286fa8d6b) (w 0x191a452c55d0e91 0x1992323c13f026a 0x1c0435c4a73807a 0x1d02380cae30cf6))) (q (q (w 0x1ce253cc7910286 0x55c32e4ab78286 0x2ade55b86b695c7 0x1a62572ca790d7d) (w 0x1aba573c6b7026a 0x4c634986710262 0x224a574c13b0ccd 0x189c23f489382b6)) (q (w 0x2bc62f884a106ca 0x9c613880930fa5 0x11e249cc4af1271 0x1e4257ec305060e) (w 0x54432c4ae395c6 0x1df246dc8db0cf6 0xd945304ab7956e 0x17ca2f8c5f10942)))) (q (q (q (w 0x2ba2530c38b0b86 0x4fc32a4ae9826a 0x1ae232ac7350d66 0x21e439d869b026a) (w 0x20f641e811c90f3 0xa0646d82810e75 0x1a2a341c3890d05 0x4c45748669028e)) (q (w 0x240e1eb89028263 0xd7438f88650bb1 0x2bc4481847f06ca 0x11ee4d3847b0f06) (w 0x11fe35381350e91 0x25b22ecc22b13f9 0x176415649038716 0x5744c545d9855e))) (q (q (w 0x6744f1415d8596 0x240e0a0890292db 0x196a4c5c2911609 0x269e116817f0206) (w 0x24da4f1c0e510a5 0x27f617081ff0566 0x148c4d7801301ad 0xac4509823b134e)) (q (w 0xb3408682cf111a 0x12544f185bd0206 0x160c49c88d30616 0x73c23d847508ee) (w 0xd7443240138f06 0xf744a4410386ca 0x40c23c83dd87ae 0x1e0c0098afd0be2))))) (q (q (q (q (w 0x43a009c0050e3e 0x15943a04103817a 0x29445d44798e72 0x1a2c0a5864888f7) (w 0x17c64fe82e48acb 0x1a2e3d487e30d01 0x1f8e38281430d55 0x159249cc8650009)) (q (w 0xf1c35545658c8e 0x172c1f343c78cee 0x19de41f83ee8b97 0x1241fc30f07dd) (w 0x18940fa49a783ee 0x278e01e81208c4b 0x44219ec33d106d 0x81441049fd805e))) (q (q (w 0x116c2464ae9807a 0x21c44864af18706 0x2c26415848a921b 0x2892588c0dd023d) (w 0x15e43df4b1381da 0x2dc03b811c8af3 0x17b433040778122 0x53c0ab86c30d46)) (q (w 0x13c3794b178286 0x2cce09785431633 0x1bca59ac2130de5 0x4a40138b3503f2) (w 0x1a8c0a686610086 0x2c5c3a2812f1666 0x198447987449667 0x2bac10d891c91e7)))) (q (q (q (w 0x2ec05e808700da 0x9c47986f2966f 0xa3448e48f38042 0x5cc5694b398522) (w 0x2cd401a81739672 0x86c54e4b358d46 0x43c16982d1123a 0x2a763518b35166e)) (q (w 0x2cd608887c901ad 0x86c48e808709b1 0x2baa02ec17300ba 0x17401a82d30206) (w 0x198435188f3153a 0x4f40a081370d0a 0x1d140978b330d86 0xab4569405d962e))) (q (q (w 0xb4c57582830462 0x262c5694103831e 0x40c043891d0436 0x43c0078aec82e7) (w 0x40c59c8173019a 0x63e598891c82e7 0xa0e59c80870212 0x3c0318b211239)) (q (w 0x2ce40b98283019a 0x4dc33086a30206 0x4bc09386c30282 0x40e02e8b170e8a) (w 0x3ec17a80630199 0x185c3c340fb8202 0x247416881170203 0x1e7c066800f0022)))))) (q (q (q (q (q (w 0x21c0c741739672 0x2ce407d817301fa 0x314010806c81f7 0x33c3e4807482e7) (w 0x63c0088100831f 0xb4c5758173022e 0x1e7c07d8219006a 0x50409b86610d46)) (q (w 0x17458b8745025e 0x2c5436140fb8206 0x174097810301f6 0x406021812a81f7) (w 0x4f40a986c30cc2 0x4bc02e80fb0d0a 0x19e033811680bb 0x3ee02e85870f29))) (q (q (w 0x1e1a081c0ef0d91 0x52c0b9c6a308de 0x3ec3a2805d0f2a 0x2c2c3c342838cc2) (w 0x5ca141c12f0506 0x1e5414186c3026a 0x5ce07d874500ba 0x10b454689ab0f0d)) (q (w 0x5cc097849b084a 0xa0e02e87950f3e 0xab628383690de5 0x4d4351802f1549) (w 0xda609788e10d86 0x13d426cc5590f61 0xda401484a9004e 0x1efc07d8745055a)))) (q (q (q (w 0x160c14183a9074a 0x1743ca879f02e6 0x444063807482e7 0x4bc58c81288507) (w 0x5cc330813f0d86 0x1a8c07180fb0e8a 0x198409f814b0d86 0x5ce07d874502e6)) (q (w 0x1b0c56980430b49 0x1a8c0a886610276 0x1d140b98685028e 0x17602e879501f6) (w 0x3ee01780e30221 0x140b9c1cf1171 0xda61c4886c855b 0x49a1d2c44910e5))) (q (q (w 0xc9c476444982c6 0x2a0c0fe4327865a 0x73412f8a1503ea 0x198617887468953) (w 0x6523d8c1cf090d 0x21b60e688b91312 0x1322479c7ff06e1 0x140444644c98342)) (q (w 0x1bac0fc49ab89de 0x48e33b81229507 0x1254ec1f50009 0x6840024aa5839e) (w 0x2574029802c95db 0x12016c349118a 0x14c0024b159266 0x2c6609383c6962f))))) (q (q (q (q (w 0x1230dc61b0dc5 0x16c400246e3903e 0xdc443885f2903f 0x19ec06f827090e3) (w 0x123206fc73b0e0a 0x4ec1384b2188ae 0x1e063c087ac84e3 0x1cd22f8c1cf0be1)) (q (w 0x2541f54ab39566 0x71c5474b31881e 0x2cce2f88004951f 0x2a8a59bc34708a9) (w 0xce44814aa388ee 0x1f663ec811e9673 0x277259dc2cb055d 0x18442634b3d9382))) (q (q (w 0x1b6c0fe81bb0076 0x69c0fa4611833a 0x2d061c9848c967f 0x9425a1c389091d) (w 0x112c1e242518442 0xb340ca4b4587ae 0x18ec39f4b47859e 0x100c20385e29693)) (q (w 0x21c601e88709697 0x227a26ac4d50e25 0x6ac00181d7046e 0x2e41728077016e) (w 0x90413140038242 0x66c3ce8a1515c2 0x47c01d88b680ef 0x9a447f85cd0b52)))) (q (q (q (w 0x3bc360813504c6 0x1d0c3dd80d9054a 0x1dc16786a10592 0x2dc46e8af8816f) (w 0x179c03bc07703ba 0x1dc4028af8816f 0x285442b40b98386 0x1dc0cd879d0172)) (q (w 0x2de1328077816e 0x7d44b181e115c1 0x73403b80b98482 0x842f340b7816e) (w 0x1dc0e680b703fa 0x2de2c081ea80ef 0x196a001c00305c1 0x6dc4e741ab81de))) (q (q (w 0x2b8403b825d03af 0x7f4022821e83d7 0x62c11bc1cd139e 0x1dc12e81eb04f6) (w 0x9ee3e982e083d7 0x7ac0e180b90555 0x98403b825d04b6 0x1d0c09a87d48173)) (q (w 0x24cc0ca81ff058e 0x1b04159879d116e 0x3a401086a101b2 0x6ac15880b90336) (w 0x208205cc077011e 0x197c3a186c1027e 0x1140ff85af009e 0x97c0fe81f50076))))))) (q (q (q (q (q (q (w 0x1e7415980b9044e 0x7f205cc077011e 0xabc0d5c25f0042 0x73403b80b90556) (w 0x2e6573873880ef 0x1c5a0f5c42d0935 0x1a92152c72f04e6 0x135a350c747026a)) (q (w 0x1e7638886c300ba 0x134a3e9cadb0e75 0x84436d44d383ca 0xfbc1e783ba8fab) (w 0xd1c53e43cf87da 0x227e479850c90af 0x1f2a479c16d1371 0x20ac24649b9868e))) (q (q (w 0x34419988cc942b 0xe6402b4333819a 0x74c49a4057874e 0x19e0358066919b) (w 0x1ae050867709ad 0x1636229858d08a9 0x2a3249ac13f15d1 0x97c11684a51456)) (q (w 0x14ec18485069457 0x129c57f855509e2 0x28ac4e1896d09be 0x96c11681891482) (w 0x96e0298025039a 0x179c4e781e1046d 0x8412d857d04be 0x82c0ca4237816e)))) (q (q (q (w 0x89c52081f504b7 0x1ae409d87d2844f 0x191212cc2590cf6 0x155c342453b8816) (w 0x165c5a546858d12 0x1de03b86f08fa7 0x21e437080e913f9 0x8dc0fe46f1825e)) (q (w 0x1cea11bc25f039a 0x27ec3c9425f9166 0x8dc00248b393c2 0x3d40748460846f) (w 0x28ae457888c93c3 0x1eb2277c1cf09dd 0x2ce253ec7270aba 0x20243904adb88ba))) (q (q (w 0x1cd456d873a9013 0x2b860e1800495b7 0x652573c38d06e5 0x1244dc1b11136) (w 0x212c0024ae9839a 0x2bfe04b83ec95f3 0x2ce6013887d14a9 0x2d2e1bf835b06f9)) (q (w 0x9925a6c19b0009 0xb3c0bf4237846e 0xa1c3048a130d2e 0x2d3e05b873504d2) (w 0x2d3c5a8caed02ed 0x10243b6822d12d2 0x2d4e3b0876b0eba 0xbc45a9827d16a1))))) (q (q (q (q (w 0x15f43b585830ec2 0x297418689b096a3 0x1734296880d0bf6 0xb344bd87dd050a) (w 0xbc40bf82b3059e 0x182434b8155045a 0x10245a8867504f2 0x1dac2c187610eba)) (q (w 0x2dc39a876d0afa 0x1f762ad875e8ebb 0x11743af83c3137d 0x5fc159800d08ae) (w 0x105c13c86090d2e 0x2262006c0b70e6a 0x25a41338b4f0982 0x19d45538a0b014e))) (q (q (w 0x1dac3ae82f1001a 0x160c11687610eda 0x15643d9400d8afa 0x1d76373878e8ceb) (w 0x123c7c95d143d 0x8b43c78517110e 0x3d43ee400d801a 0x293c3b684a30c62)) (q (w 0x97457c81a5045a 0x24ac0024517845a 0x4742d485cd05c6 0x3bc34b86b3026a) (w 0x8b415880d901d2 0x1a5e04780b70e6a 0x145c13182b315d2 0x145e1168859045a)))) (q (q (q (w 0x77414281d70009 0x216415982410d2e 0x8b428b889d02ee 0x153c51c88e683af) (w 0x16242d2890e850b 0x293c25188c1015a 0x5dc142817f12a6 0x1394262831e8a2f)) (q (w 0x145c14380a71426 0xac1bf87cb050a 0x5dc0ee81d30046 0x702142c17f12a6) (w 0x8452841c1959a 0xa1611682850562 0x7fc272c9eb0009 0xc7a28bc5cd05c6))) (q (q (w 0xe8450586470382 0x271a0e0c8790262 0x70428b85a9023a 0x3640bf82b3045a) (w 0x1f2c07a80ef01d2 0xdfc54380210052 0x1e3c07a80290042 0xa1412e808f045a)) (q (w 0x128c1fb88f68383 0x65212ec37f1006 0x130429388ab096a 0xac1bf825d033e) (w 0x237449281dd0046 0x5fc11682850382 0x226c5098854833f 0x6c411688dd03ba)))))) (q (q (q (q (q (w 0x9d40d241c18482 0xdfc52784c11426 0x9040e080290042 0x67c13382630362) (w 0x2dc0eb822d02fe 0xa9c499400d801a 0x69620487e4833f 0x120e0c4090915)) (q (w 0x8dc13041d7924e 0x97607a8782846f 0x1412e81cd11b9 0x2e413d425d951a) (w 0x77a133c6b70e72 0x159c3a041df8966 0x2bb413042758e2e 0x193c2b3865c850b))) (q (q (w 0x97612e8af2854f 0x145e34885670d3d 0x169610d829105e9 0x1a4c35781330ca1) (w 0x2c2c33245658aca 0x1d240a187988c8f 0x169234bca790ab2 0x56c07d45a582f2)) (q (w 0x1ace0ba8aa281f7 0xf723c7c14114c1 0xaa40d543dd860e 0x1f760108b388357) (w 0x11c2406c0ef10d9 0x14fc178447182da 0x14fe027880c85e3 0x26aa238c0eb08e1)))) (q (q (q (w 0x24243c1480d839e 0x21662c3879890ab 0x1f1a2dbc5b70e19 0x16043a4486d866e) (w 0x226657482b0910f 0x1eca44dcaf310aa 0x225244ec4090b02 0x834002489581ce)) (q (w 0x196e07a865a9157 0x1aaa473c90d0241 0x20b40e0462d8c5a 0x1abc35c82e1105b) (w 0x20fe050883e91ef 0x18bc15f80070305 0xb8426b894d149a 0x1e2eb85a10b92))) (q (q (w 0x1b1a0c1ca8b1499 0xd6c1a742bf94e6 0x1f3453184b8869f 0xbb61768720921b) (w 0x24ae56f8b2b0cf5 0x45a4a9c8b102e5 0x3de07b897b8036 0x26ae33782790e5d)) (q (w 0x34c06881790029 0x15040dd86da81a3 0x1506548800482f3 0x1e2a0e3c1c7167d) (w 0x18b436247718ee2 0xa9615286f88c5b 0x1c3c3a182730f71 0x19644fd88709363))))) (q (q (q (q (w 0xce435c87610f26 0xce63be87610f22 0x19224fdc273136d 0x282e35786c1040a) (w 0x17542b8882b1681 0x287e10282e30c2a 0x66c59381b702ed 0x293e13b8a749473)) (q (w 0x21fc34882c50e61 0x3de07b811290ff 0xf9a12dc21104b5 0x14c0fe4a51861e) (w 0x13b40ef84f494bb 0x74c555892e83bf 0xd241ce4a618696 0x1c40b68016873b))) (q (q (w 0x15643a4401780e6 0x229438b40718e82 0x1c2c05086bc94e7 0x267604b899c8d7b) (w 0x29d638b85630e89 0x172a30cc6190e29 0x12222e5ca7d14c6 0x19fa341c48b0d06)) (q (w 0x29441f5870b012e 0x1c2e1e18a268cff 0x1a6c39d814b0cb1 0xe94292414b9016) (w 0x23c06a8b18874b 0x22cc0ad83c68a4b 0x4bc082848d01a6 0xfbc04782630a4a)))) (q (q (q (w 0x115c1da844b0a46 0x1a242ae8b0681a7 0x23c424588b302da 0x4162cc812f091a) (w 0x1496344855d0cdd 0x35c07f834d1575 0x102c341873481ff 0x3fc29288f102aa)) (q (w 0x18040698529020a 0x12e448686210c0e 0x1b9c24083a5093a 0x15f422b85810afe) (w 0xcc42658307060a 0x23b45318a7d066a 0x16641948af3065e 0x137438f8ad31492))) (q (q (w 0x1e942ae872281a7 0x34e2a580d281ff 0x127425084b914f9 0x554452410595e6) (w 0x1f0a194c52505da 0x1f7c5318599084e 0x2bcc38f8ad3061a 0xcc61a6899e865f)) (q (w 0x272a19aca5b0e35 0x4bc0a181570c8e 0xdcc4348607091a 0x1c7c3dd87490712) (w 0x2c2c32743a585d6 0x4bc0a181571396 0xdcc4348607091a 0x157439587170712)))))))))) (q (q (q (q (w 0xe96175871f074a 0x4bc0a189131395 0x15cc286454b8e3e 0x127425f8a8b05c6) (w 0x22243e3833710e6 0x18342eb88690f9a 0x152c1d886130c0e 0x1cc439587170712)) (q (w 0x191e01d8af308ae 0xb944e5824f0239 0x115454580d901ce 0x21cc24e851d097e) (w 0x21a43e687c7066e 0x184c30385d70b42 0x1eec3a4854b0762 0x1c7c22b86470aba))) (q (q (w 0x1a32373c03b15e6 0x1b9c3efca7d069a 0x15fc1758481074a 0x115c56985550b02) (w 0xc14579871f0afa 0xcd4069832f060e 0x26741c48aa08dcf 0x109c29282eb0b32)) (q (w 0x115c37384370862 0xcd4069832f0afa 0xcdc01d83748863 0x272c0738455025a) (w 0xf9c0478095076a 0x181c43485fb07da 0x109c34185250b32 0x2dc38f8401086e)))) (q (q (w 0x147c4ba84be8d07 0x1f1c19b8873093a 0x123430388690f9a 0x1eec3a483890a96) (w 0x115c56986470aba 0xec05b8af30afa 0x1a0c2aa83a50fbe 0x115c56982eb0902)) (w 0xc14579871f0afa 0xcd4069832f060e 0xe962188619016e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,29233222134314316329596799643072931738253860741142),(2,174),(3,589388002770738417019819339684221330645021),(5,12215115830),(6,133603213631566),(9,1094496220117393614),(11,515043206896254627164032450700),(22,986402681496395916),(32,9003105606939157643476),(37,16926990841650492131713038),(42,932356186829086879),(43,72846193301957050977468559),(46,16241279009),(51,66498631664601462463430801),(53,26297162157928485549760526),(56,15705047104),(59,131953946189936),(60,562165413741641321675455296180960576946210),(64,8486479672687237652682),(65,1026944424931295389),(66,7121222423158889595028),(90,851283146058317978),(91,1581239),(92,8043645194137707954209),(104,534850550383536977367725686932),(105,9187528008930059305144),(111,37222805922695227471906260298668179487),(123,544759510679549847462653173908),(125,990879339733221521),(127,1523813),(128,87971601760401),(129,129205167079583),(130,13208963256292542840902),(145,26297162157915291007500302),(152,864778000343957537),(165,1008911880117420065),(174,106115422740637),(176,788217356233130129),(180,102816485294234),(185,1058448728514699406),(187,1094477526137757862),(188,1040455770481967273),(189,34156139369260888915304480),(190,534854176828936409132123234440),(191,133603280773303),(193,93694961005834405492809743),(194,194621209395299),(195,14905419600110310195234),(199,37887480728195765903539943364824760456),(207,851283145722814619),(210,113643491678320666228826199),(212,8265010643666361106462),(213,6899906540717217112215),(214,1058466323519676623),(222,8929264587446643253417),(224,12987052816778924843040),(227,71032878224385271357874344),(228,106115422855325),(235,1117024664487215287),(239,1058470170803470504),(243,1080993116742566029),(245,68917073743773313178796185),(249,792729753094307879),(256,12987052816778589241376),(270,8855301948225745174700),(273,819754099772031030),(274,26296202859679909463449626),(275,596756014607177867081553363110),(281,1089991520709894331),(283,1121499123901980838),(284,986394433816969373),(285,8375664084311025746090),(287,1103507265045233832),(296,11437787561850562945079),(300,1008911880251703329),(301,1085492866602901679),(302,1917111),(303,8265006121920630620221),(307,4422040710329475402731867395538966),(310,123617129618052973334986786),(312,2398346975798534291481),(314,128655746875456),(317,19647258430245742634549270),(320,1008911879848984609),(321,36558171682005433899783182154179158156),(322,127005942538418),(338,9150449853955188408377),(339,128655343878160),(342,129205167005838),(349,1094503917571219669),(350,7084252354570109820987),(351,711647914283884559),(366,1117024664621359281),(371,1967611635298214628990811881299983),(373,15033909344),(374,8265006138415116664865),(376,126456119107681),(377,1094495120404119727),(384,8670879544584166523034),(385,1094503916765667511),(392,12027736546106405347334),(394,9150666051479267909830),(401,3579060207452397232153),(403,1058466323519627465),(404,8265006138415116984353),(407,9187523497084094726215),(408,1094503916765896861),(409,564567458592767445992035500180),(410,13825949774),(412,39881586512057762335782982190780121114),(413,1486246157188956235),(414,8523382168583667310797),(415,132505581248713),(418,120960977576123),(423,1053962173599563979),(427,13245271208861257801798),(431,129207784546474),(436,34155733468823776454246414),(443,8892357580805170086086),(450,1008893188419747873),(456,36574286156395326617550880),(458,1026944424327389391),(460,1085492868750647503),(461,1117019166056308833),(462,1026941125456887965),(463,103916332564659),(465,132505849684113),(466,75263897407764468841529528),(467,1085492868750647441),(468,1026944424327389329),(469,127005875372207),(470,1080981022584717456),(471,1080987069898670224),(472,12987016787981905813536),(473,1080987070167130256),(475,1085463728873414798),(477,12470512453668838203410),(483,963870386419859479),(487,846853145309220564801958363154),(489,120410416078998),(490,119861331804371),(492,133605831123122),(494,1035949424760234190),(504,1085496717980852429),(514,122408203798455938494070850),(518,222109000089699),(521,1058449279075868826),(522,12987052816778052313120),(524,113813011087535),(526,1121521666105204940),(528,8412728729038447386839),(534,1026944424662892697),(535,1121521666105114777),(542,1117015867454570648),(543,869294795520090166),(548,869282149592932502),(551,990912328639266973),(559,119857237205085),(560,123159933321309),(568,72846193333463555530498193),(572,128657491755072),(573,8486470663288825045145),(574,132503433502889),(575,864776898683871263),(578,120960977600719),(579,1035927981598785678),(588,1058472368484507790),(591,129204361674911),(593,15705358563),(594,16242229475),(595,16242262243),(596,581900734135753303782763856023),(600,990912325283471514),(606,53199119357155448965939336),(612,1040455772025577647),(616,36574286124867380446691360),(617,130307833176253),(618,931005871429744064899861381174),(619,10551929453568162258958),(620,133056611459186),(621,1085494518957334697),(624,1080992019110232232),(625,8966104026902922125513),(626,1441947),(629,136355885252797),(631,1062978719843836079),(636,13577366650333239574576),(637,6936682921528952782993),(638,129206576603281),(639,1040418382992457758),(641,131957302050988),(642,869296444452053046),(643,131957301805228),(645,10201292824),(651,128655343976476),(656,1121529913046376658),(658,12483493912),(661,1094498968896454834),(663,1121529913046393045),(664,932356735510749238),(665,1121529911972389045),(666,100949475365906288218857546),(667,136355885498580),(668,136355885498548),(669,5608458770086332391440),(670,136355885252788),(671,1026923531458699423),(672,102815948218510),(673,87971601817742),(674,931005871798895159290219675704),(677,6862895938633286033441),(690,864778000343892001),(694,14630977560),(698,37783396393906147640672288),(699,8357145076113027251948350610014240),(700,1089933789302071357),(701,819742553087795254),(709,14351864157160289329175),(710,8265127745504016564378),(711,1769950939722170374),(712,14315123789751604543522),(713,2312442300355490579888528234397714),(714,1823994135250616326),(715,1842008533760098310),(716,1753174),(717,3449143),(718,3023169),(719,3514655),(720,3547423),(721,12214255646),(722,869298093518168209),(723,3547417),(724,3383583),(727,1026926829993599151),(728,1058448728514674830),(729,3252579),(730,129204428857489),(731,15704965174),(732,120960977592479),(733,14315123807345938333762),(734,103366643802269),(735,12214755382),(736,2892087),(737,1292586425543950368),(738,1040450275608510671),(739,1292563332980850710),(740,3547447),(741,569514684613642303519270297682),(743,1544801199621603384),(744,1094478076094881962),(745,62871485144761566481203340),(747,3547457),(748,73450656103665879947215002),(749,16175161499),(750,102266997989527),(751,7121294492848293650486),(752,11806208973589243494429),(753,15052993570294320398402),(755,103366643802266),(758,10671595665),(760,96722736381154319414001696),(761,10551893412126692425745),(765,3383639),(766,3449175),(768,3514711),(770,819708462857895969),(772,4612122915974116999197),(775,3023201),(776,100953829121806994521063503),(778,34156139261156903793066016),(779,1026942225773822109),(780,12483739702),(781,1116998272919207993),(782,3449191),(783,1400676665629884454),(786,8597218666330316988586),(787,133605831188693),(790,9150449851754554531870),(791,11437373169657520209951),(792,1058448728716075162),(793,24181431311140196295327758),(795,12214558774),(796,23879015370781403396653070),(797,13208413754460270772294),(798,14631223350),(799,1094503917571096746),(800,1012721393541574235948188950542),(801,1117026313418776754),(805,542278793642921171429886263318),(810,7600923336367873310753),(813,120409074057391),(816,9150620994039630798912),(826,136355146342520),(827,1292580927314640918),(831,846820506821127387566534443087),(834,16241590296),(835,1117015867252736089),(837,38884584207287975284874406033407541280),(838,8966198612941531087050),(843,1053965470992179231),(848,9150449837458353037343),(852,8671010152272834715817),(857,8301958157414907936913),(858,702645114417717281),(862,8486322015906839584791),(868,129205167079578),(869,601709892008019875145216278732),(877,1040428282691272873),(880,1008911880251637793),(881,127558852821175),(882,8966144560948835467414),(884,864795044317855900),(885,864795044317896860),(886,120960977297562),(887,8412701700842472407194),(888,67707963330605609383002145),(890,8412701699742960402574),(891,1094498968359354550),(896,1008893188151312417),(899,1121496924475826326),(901,73450656252302262521135254),(910,9150593984536695742522),(911,1786042),(942,15436873824),(945,129207382007967),(951,945838393240854617),(952,1053962167894270027),(957,1008923972597653593),(960,15436824678),(961,1917146),(962,16107913328),(963,1982682),(966,1008905284121591904),(967,3579082724898160984081),(974,86447125146319662665621518),(984,8671005645374336917646),(993,1094495120471548102),(994,96218408771726),(995,12322934001327489499206),(996,125359158403281),(997,113813011112078),(998,3383655),(999,8523422700980246069390),(1000,2629919),(1001,2028481147634597968372238003617798),(1002,1085494515534741673),(1003,1035930730847658126),(1004,19647110820264355939172366),(1005,3449209),(1006,963884131993116827),(1008,1026940026482163865),(1009,8264961087019841667105),(1010,13872496542763753201752),(1011,8154384211972057055372),(1012,8043645209531005018145),(1013,1094498968963571893),(1014,127243907148985244444270679),(1015,118211594469399),(1016,8966135553749580988598),(1017,3481959),(1018,1058466873409683663),(1019,1089973926376104090),(1020,1094495670428688586),(1021,1040432681274695830),(1022,8412692695292820635790),(1023,3023183),(1024,1026937277300465809),(1025,1035945575932575886),(1026,1094478076094898346),(1027,58337496812368794716569736),(1028,123159933567072),(1030,8670987630975357657242),(1031,1117026313418997970),(1032,1013406134097330321),(1033,968374536943952026),(1034,11806208973588706598929),(1035,8929093429220057890970),(1036,118211527385238),(1037,129758144102575),(1038,102266998014131),(1039,129205166981262),(1040,19647258394216945615552526),(1041,851266649557827642),(1042,968361891486441614),(1043,968361891486449817),(1044,131957301944492),(1045,3514721),(1046,11843354684208932642848),(1047,29319845686888028321480733),(1048,3481935),(1049,3514703),(1050,8412728729038447321295),(1051,1040449725382910154),(1052,3383607),(1053,19647258430258388293386262),(1054,16926990787607296603275286),(1055,103366957998188231465033759),(1056,26599578080272879938953242),(1057,3088727),(1058,2547999),(1059,26599578134329822517215302),(1060,972895731106586825),(1061,1040432131183337622),(1062,9150593984536427307062),(1063,2892119),(1064,98967590600828),(1065,96218006151322),(1066,1917083),(1067,1058471271926030543),(1068,12953026656),(1069,102816283885727),(1070,1589806406616612896),(1071,1058448728581857446),(1072,102816082550934),(1073,864778549226750016),(1074,1062978718233223343),(1075,1094504467595583658),(1076,3383631),(1077,29319845686895725909377038),(1078,12323339334091253866566),(1079,1094503917571162290),(1080,24181431311140196295327761),(1081,1080993118353596618),(1082,120960976576539),(1083,14832607381),(1084,1008911880251736097),(1085,120960977617103),(1086,1040432130981970062),(1087,102265050898493),(1088,1067464173972308110),(1089,66196252509633430609363084),(1090,1094495120403980438),(1091,16711123008),(1092,3481969),(1093,454634856505781752285016908601761049657410),(1094,8855495625550381531290),(1095,129206173802669),(1096,120406858686539),(1097,460562359745172693794660237361),(1098,986375740105891990),(1099,1116998273120780461),(1100,12550815898),(1101,1917106),(1102,8633945479504779223127),(1103,34156139261164601313984526),(1104,1612380482732572742),(1105,55616786528941771532173456),(1106,12885426235),(1107,13577312602188029493265),(1108,12617969311018801094687),(1109,12953460905),(1110,129207784259739),(1111,15772434587),(1112,15772434575),(1113,1080987069696835665),(1114,1058448728581857422),(1115,103915594293390),(1116,96218677321870),(1117,1035946125889749142),(1118,1013428127551529110),(1119,1094495120404332698),(1120,1040449725315760270),(1121,1058469622188712090),(1122,13960339611),(1123,62871706577752443885592712),(1124,1058469622188753101),(1125,132506923425937),(1126,129205234262175),(1127,8412710711340798976150),(1128,120410617782426),(1129,1026944424662982860),(1130,1026944424931451080),(1131,1693488158186733624),(1132,1008893188419584033),(1133,1008889889078911009),(1134,1094477526070542490),(1135,869297544030929050),(1136,123705729695889),(1137,119311374598343),(1138,1085496717980590253),(1139,279803768244540444497489870862),(1140,1094495120471548054),(1141,8855495625552529318092),(1142,1058466322915647686),(1143,1013430326775750810),(1144,12986944727638752886809),(1145,65289410557456870878118033),(1146,10551929440923711389721),(1147,37222278495847171376844260680000602142),(1148,133056142303399),(1149,14765744338),(1150,26296202859679909463449614),(1151,11806479192865420607517),(1152,8560329705972183711912),(1153,3579082724901046706193),(1154,1544788004408262688),(1155,129207784661167),(1156,15705268379),(1157,10551974491763392094230),(1159,1013413832088191132),(1160,8929021365024385925136),(1161,986376289995956366),(1162,986375740105826446),(1163,29319698112943136233275424),(1164,102815746965565),(1165,113811198918825),(1166,1089970077414260850),(1167,13577312604388730871887),(1168,837768498281513018),(1169,7453250304037310570638),(1170,1094503914618151066),(1171,9150666051479267631279),(1172,1089973926376063130),(1173,8264852999535111446559),(1174,1058470167984726170),(1175,129205234262173),(1176,986391134678106271),(1177,96768768688283),(1178,34155069282443883503075345),(1179,846779546095444138),(1180,129758144315579),(1181,846779546095444141),(1182,465521978694990563564387024926),(1183,810742502202261534),(1184,87421510336545),(1185,15772459210),(1186,864790096045736000),(1187,8486466157489234174016),(1188,8486475169637500305608),(1189,71032878391039350506381512),(1190,10551929453568162258970),(1191,1094503917638443174),(1192,56825306493165181198278796),(1193,1058470169796796585),(1194,1121523315976364201),(1195,87971601793047),(1196,8560329705974331457736),(1197,54408192786748712834834463),(1198,13960339627),(1199,129207784571087),(1200,1080977166776803345),(1201,101716571013289),(1202,29319845722928921377816598),(1203,1058466873409683661),(1204,1117026313418735794),(1205,1121523315976626377),(1206,1121523314097250473),(1207,15237519564973598654534),(1208,120410617757883),(1209,120960976511003),(1211,121510666354899),(1212,120960976576587),(1213,8117414157133615947924),(1214,986376289995956369),(1215,824258249557745814),(1216,13577366650333038239821),(1217,1094504467595583690),(1218,1040450275608436886),(1219,972895730301067417),(1220,842269349196808334),(1221,7121285482350571135129),(1222,65289816399338940839149704),(1223,129207382007965),(1224,1026926830597505181),(1225,827043686533867342118183862342),(1226,7600878270131204579382),(1227,995412079573213340),(1228,1094495120403939471),(1229,1058470170803527855),(1232,129207382007995),(1233,129207784521915),(1234,29319845686869884500394006),(1235,96768433111182),(1236,127008761258150),(1237,9150422813657874776121),(1238,299615645461932312131952443417),(1239,7969961829223346978968),(1240,9150666030035837517881),(1241,102816149790865),(1242,1837526928123854923),(1243,11806479192865622130720),(1244,1058466322848489614),(1245,8966176069101918019757),(1246,119859653853248),(1247,990912328639144093),(1248,1094503917571219657),(1249,1121523315976298665),(1250,1094503917570736158),(1251,14631026718),(1252,1058466322915647630),(1253,12483543070),(1254,7896134288640320413774),(1255,11812593830),(1256,11812552846),(1257,1058472916629209118),(1258,255044967790932805512935505942),(1259,109412682432649),(1260,7121262966551994310710),(1261,65288783476248604570755208),(1262,73450914556265487358607560),(1263,8670996655768945770638),(1264,123157852938333),(1265,10551893412126692392977),(1266,62871558931738411075223692),(1267,1035941172315086919),(1268,7084252339176946802713),(1269,11812593819),(1270,74962256293718160435437736),(1271,11409670193),(1272,1117019159747502185),(1273,96218006151325),(1274,129208053096635),(1275,111612242813098),(1276,16644915320),(1277,96718677800160054364004384),(1278,8117288054694580748433),(1279,9150639029324163661929),(1280,1116991675178483832),(1281,1058472370632253582),(1282,8634098664021563957402),(1283,1058449279075877039),(1284,1026926830597660840),(1285,8855301933380122583070),(1286,9150679559526753444023),(1287,74962366987671961165291689),(1288,8412728729038313152669),(1289,124806650757288),(1290,1932097572630560800),(1291,8929151952371149840465),(1292,13577312602188029632529),(1293,123615100178952994481725446),(1294,990912328102273181),(1295,309519165554777856006963855377),(1296,129207314825403),(1297,8855495622802609111210),(1298,68915671624569631903293594),(1299,8412710711340798935190),(1300,132502896590993),(1301,1080993118353318058),(1302,68613513974664914764382374),(1303,15772434607),(1304,1040432681274720431),(1305,133051511185438),(1306,1040437628540108969),(1307,8486430102296889712670),(1308,8966176068551893704873),(1309,133605361377451),(1310,1035927981665935533),(1311,1053944579467083944),(1312,1085468127255675049),(1313,1099011915513651410),(1314,702645114417979425),(1315,7896044219949998620695),(1317,1094495120404390089),(1318,11437373169657520111647),(1319,299615645461932311582196629529),(1320,12618036865563303231567),(1321,15705309280),(1322,126458200187035),(1323,15034171488),(1324,4543799557155107736773363735101585),(1326,113811198918822),(1327,12322888959833724805134),(1328,8855495615106162057373),(1329,1035941176475836487),(1330,1396207697397170198),(1331,15237519564973598654478),(1332,1080993118353318063),(1333,106390084321065885076029457),(1334,123315045737123898500644930),(1335,15237276345301798739990),(1336,788217906391629969),(1337,12886425664),(1338,133053793386560),(1339,113811266068650),(1341,12323339334091253866510),(1342,15436562534),(1343,1062978718233125037),(1344,129206173704365),(1345,58035413017002614572941454),(1346,119859653353536),(1347,14631305280),(1348,188022327369750),(1349,3288653839),(1350,1982698),(1351,1058442131310518414),(1353,824254950418817166),(1354,15369650290),(1355,129758144454826),(1356,102266662387880),(1357,66497856833787026402918545),(1358,11812552870),(1359,8928926761944420720733),(1360,16107651184),(1362,15772115115),(1363,1094492919233421465),(1364,7674566196924947480712),(1366,702640713217089569),(1367,16108044400),(1368,113643491624268673533354039),(1369,9150512907648506642489),(1370,65289853400915678606860424),(1371,8265123235304366096417),(1372,1026919682966642856),(1373,73451099037210425460940954),(1374,128656686399566),(1375,136355146842232),(1376,133053390503966),(1377,136355147104376),(1378,15704998013),(1379,12483125306),(1380,1523819),(1381,128655344189494),(1383,15704768542),(1384,1982523),(1385,1982650),(1386,14630912016),(1387,1058472370632253615),(1388,534854781291855222546252333192),(1389,4543769840547211261093262703976465),(1390,711652310518341665),(1391,711654513232846881),(1392,12550774955),(1393,8634085111984552419361),(1394,8634085138376321482785),(1395,12322933991431280402446),(1396,1532075),(1397,869295894763380881),(1398,15503646887),(1399,131957100331120),(1400,12986944727088460570656),(1401,1917114),(1402,8929151952371149709393),(1403,16644522104),(1405,1040450275608486038),(1406,123160135155913),(1407,12617969311017995788313),(1408,68915892990005414580166809),(1409,810742502202245148),(1410,7121285486749087408281),(1411,7896044216647773003834),(1412,1932097572630626336),(1413,120407261962385),(1414,968374535937319057),(1415,986394431937814670),(1416,10551803340134145040398),(1417,68916852234211894783967389),(1418,11812552859),(1419,1695887),(1421,119859250855952),(1422,9150454359204419666040),(1423,8929093430319905046642),(1424,1585388571379499040),(1425,100949475365900790123339790),(1426,188030850195478),(1427,8670811988390934077609),(1428,16644980856),(1430,460569009612024922585177374778),(1431,128657894359136),(1432,12618117929806504124441),(1433,11806974655895244832800),(1434,37887237359087562859652910133361606792),(1435,1058466323049865370),(1437,869297543829495962),(1438,73450914556265487559999694),(1439,8486322025807343861928),(1440,12987016787981905428497),(1441,12987016787981637378080),(1442,121510397894811),(1443,1026924631440031901),(1444,886434588447054839993682411584),(1445,113813212414094),(1446,12282306727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155428e80eb166d 0x12041d2832711d6 0xc1418380d30afe 0x2bcc38f857d15a6) (w 0x141c01384f081a7 0xf842aa84e10312 0x185c250830b0b1a 0xe961a38873095e)) (q (w 0xd941b0895d09e1 0x22fa1d2c347074a 0xe943e48081118a 0xd1c43984af0942) (w 0x2bcc38f857d15a6 0x213c1f3408181a6 0x16d433243a58912 0x20bc00281ff040a))) (q (q (w 0x185c35385810e92 0x1c7c22b855d0f4e 0x2a841c480d315e6 0x20419a82eb0afa) (w 0x142da864e8863 0x12261718a1f03fe 0x23fc323c5810e2d 0x1c5c43f84888d07)) (q (w 0xec430985d70b02 0xbac550838915e6 0x191a244c731066a 0x185c3488489029e) (w 0xbac04084310e4a 0x34c38f857d08ae 0x1db41c0894a8103 0x175441583b1091a)))) (q (q (q (w 0x1d240a7887f05c2 0x14a42ee8581144e 0x12041e083e11486 0x2a84579845715a6) (w 0xbac30b86a70afa 0x1c7c46a808104d2 0x28ec27844318f4e 0x221a244c9831296)) (q (w 0xec430985d70bc2 0x1492323c2690aba 0x5243a486e78526 0x122419a8647029e) (w 0x10c41a1836506c2 0x235435382eb0102 0x1c7c22b8ad30c2e 0x1e9c2be8aa115e6))) (q (q (w 0x2f444a44318aba 0x272c4be86648913 0x16043a4814302ae 0x191e175871f025e) (w 0xec024811f1395 0x24414585248f4f 0xfc2c585950c32 0x272a048c11f134a)) (q (w 0x19943d38091122a 0x81410181870b22 0x1415082b5056e 0x3fc38f82e105ca) (w 0x9a42ae86d70eb6 0x184c2d085d70712 0x2a8432388870762 0x115c24082eb0aba))))) (q (q (q (q (w 0x34c18383050afa 0x2462bf83350862 0xc3453187c30b31 0xe3c3e941878e3e) (w 0x123424580e1013e 0x16a4415811f0242 0x1992070c5cd0baa 0xb940028205009a)) (q (w 0x23c45378606856b 0x186429283c711fa 0xad43a480b70526 0x1d6c07f811901c2) (w 0xec134855d0dae 0x1444e540e18b32 0xbac240864701c2 0xc9c3e584e30afe))) (q (q (w 0xc1c0698091068e 0x2b4c2ae8431060a 0x2a84579871f08ae 0x109c0c340918afa) (w 0x21a452f83730b32 0xcd41c483b10c0e 0x2a84569803b00a2 0x224c48940d3896e)) (q (w 0xec430985d705ca 0x1c6a070cb0f0e2e 0x25ba070c0e11372 0x1a34303832f066e) (w 0xcd453e83b109ba 0x185c070805101a6 0x1c7c22b8ad308e6 0x1c942be8aa115e6)))) (q (q (q (w 0x20413482eb0122 0x184c2eb868281a7 0x1cc419a83b101c3 0xade5508051056b) (w 0x27241c080e10919 0x1cc4579871f08ae 0x20413482eb0122 0x34c34882b7056a)) (q (w 0x2442be8aa108ae 0x34e040826905d6 0x52415ac6e70e2d 0x10c25e42b7829e) (w 0x122401a810f03c2 0xa3c3278a990022 0x1c5c1948157052a 0x1a4430b80e70b02))) (q (q (w 0x1c7c069812f056e 0x20417580910e4a 0x50c09e82b481a7 0x2bcc1988ad2856b) (w 0x169c00142b78e3e 0x23c430985d70b42 0xadc2cc8a47160e 0x1c6436680ff0a4a)) (q (w 0xbac4e582b504d2 0x20406985810e2e 0x164a001c09108ae 0x94c160820300f6) (w 0x175c2e482e105ca 0x1c6c1c089c880f7 0x472101c3b1091a 0x80c30985a100f6)))))) (q (q (q (q (q (w 0xec15b85990142 0x3fc5798ad30a36 0xad413487310d9a 0x160438b82eb1396) (w 0x15f455080d30e3e 0xa2c30c809108ae 0xa3c14a8a9903aa 0x1c2a03dc0810006)) (q (w 0x135c0908599011e 0x1c6c026864e83ab 0xec45a08203000a 0x1ec0ea85a90c0e) (w 0x11cc001828b0c32 0x2bcc38f845715a6 0xad4392857d1542 0xbac04080d31396))) (q (q (w 0x173434140038122 0x272c15a82690e62 0x1a44175808101a6 0x22fa03dc0910006) (w 0x135c0ea85990686 0x291a0eac11f01b2 0x75437286190516 0x47c09080d9011e)) (q (w 0x1c94579871f15a6 0x20406989cb056a 0x1ec2d4809105d6 0xec070820280f7) (w 0xad4001869100f6 0x20413480d31396 0x2bcc38f845705d6 0x244398857d1542)))) (q (q (q (w 0xe2439540038afe 0x6340c88a9880f7 0x15f455040818326 0x13c457940918712) (w 0x1c7c0018453004e 0x2bcc38f834306c6 0x1d242a586a681a7 0x133c445846508c6)) (q (w 0x17a42d981850b96 0x297c4c982f90076 0xe2429a8b43074a 0x181c2c0857d1542) (w 0x29442ff85fb1062 0x2b2428d8a7d14c6 0x2b4c1a8844101fe 0x2bcc1a1844d076a))) (q (q (w 0x38619a871f0006 0x10dc070855113b9 0x1664569843505d6 0x20421784010856) (w 0x10bc069848515e6 0x34e040871f0006 0x38629a897914a1 0x17ec0708b3d14f9)) (q (w 0xcd45a1860710d2 0x2bcc38f800315a6 0x2a842a883e50802 0x160417583290afa) (w 0x10ea070c0d30afe 0x15fc0708327035a 0xf940698af30e3e 0x193c2ae866481a7))))) (q (q (q (q (w 0x1fe41a1841c81c3 0xc56980d30b32 0x34e0408af30e3e 0x2bca0c2c34d0ff1) (w 0x1a9a0d6c71f069a 0x24120eac6910aba 0xed40ea83e70292 0x272c229844d01ce)) (q (w 0x80e205871f0646 0xe0404884850669 0x6142cc82eb0406 0x2b4c001871f15e6) (w 0x2462bf8525035a 0x61a101c4a1115d 0x61e229820314aa 0x34c0c28091035a))) (q (q (w 0x2b4c001871f15e6 0x34c0c281868123 0x2b4c001871f15e6 0x61452a4187835a) (w 0xc38f845315e6 0x2b4c1018ad3035a 0x6b438f845315e6 0x80c56942b58006)) (q (w 0x6b438f845315e6 0xbe43e342038006 0xd5c20188331116 0x4142e583210c42) (w 0x132c2708aa10712 0x15fc2aa857d05d6 0x166422080ff1592 0x61c57980d3030a)))) (q (q (q (w 0x80c15a8335076a 0x6b4226851d093a 0x416569871f0006 0xdbc1aa82f91115) (w 0xa3c08284f4830f 0x114c013809115e6 0xa3e0d6871f0006 0x114c01384f515e5)) (q (w 0xad638f81ad0006 0x69c0028a8103ed 0x65415a81050516 0x2445798081051e) (w 0x114c01080270406 0x4160d6871f0006 0x6d40df826115b1 0xa5428e85230aaa))) (q (q (w 0x4140c5808d09ea 0xf044c780f1004e 0x34c0c28453089a 0x2b4c001871f15e6) (w 0x1af2001c091035a 0xfac1f388a9132a 0x29b2048c3e7146e 0x34e245848f070e)) (q (w 0x27142ad89f50d6d 0x2b3c36385570d86 0x6b651986c6820b 0x33a0dac4ef0009) (w 0x120dfc0d50486 0x104c00241f7808a 0x1bec09f864c8407 0x1ce409f86568487))))))) (q (q (q (q (q (q (w 0xa3e45f80128517 0xad6546822b1135 0xade1df841f07f5 0x199c33d814f0ce1) (w 0xc860a3869a8583 0x18fa191c0f1051d 0xdb419189470046 0x1cdc4ab83ee8647)) (q (w 0x39c22a88bf076a 0x181c246812f0296 0xdcc2f788690bfa 0xe2c22b803b0646) (w 0x52e012873b0ca2 0x1260a580490009 0x148c37481e509e5 0x157438b8103119a))) (q (q (w 0x114c024846f0e92 0x218c011802508aa 0x10cc4c6404981e2 0x11ac23788d50262) (w 0x11520a5c12f0e7a 0xc9e0108323804a 0xec03581f70dc1 0x198449280028653)) (q (w 0x1abc4a383290df6 0x2c5c39d84b707ca 0xc9c1da898f08de 0x297a193c0490042) (w 0x16b419d883106a6 0xca606e8b110c72 0x21e40a5801111a9 0x165c2f583290aca)))) (q (q (q (w 0x25404d809f0ce2 0x1cf406e8123011e 0x1abc22086cf0e66 0x27d438b40958d26) (w 0x2c5c39a8947012a 0x9422a8453076a 0xf9402484e70076 0x1260108327096e)) (q (w 0x12439f84a11161 0x1cdc01089988093 0x13400240498092 0x141c2748300812b) (w 0x174204dc87306ca 0x4fc360409f858e 0x1aaa091c7430cbe 0x154418a414b8486))) (q (q (w 0x270418542438986 0x91c08a42bb8576 0x32045c02f0116 0x154c11b424786da) (w 0xc5620483e68603 0x287a145c28b0d6d 0xd9408a43278726 0x2bca01cc03903d2)) (q (w 0x7a61b68a8d001a 0x26a194c22d0a55 0xfdc1de84f106ee 0x25c44d081d301ea) (w 0x1e1c1a389430466 0x1ba204dc247151a 0x20dc029805714c2 0x277c15881e506ca))))) (q (q (q (q (w 0xef427884a5055e 0x74c4d180f507a6 0x2dc11989711342 0x1e1c04d83471286) (w 0x2b4c02bc247151a 0x8ce02b871e8137 0x1fe422987dd0009 0x106400242478692)) (q (w 0x280c22588ce865f 0x128458b89df06f6 0xd2412381e910ae 0x13b451f409b8136) (w 0x12bc0c681910966 0x15c1a4809b0326 0x1204dc0570e3e 0x250c42b84a115ae))) (q (q (w 0x2694175433b868e 0x3644628381106a 0x22fc19889cb0262 0x115c19d80a9014e) (w 0x23c02b80b7048e 0x8cc1a389430136 0x15e0f4805715a6 0x146204dc0530fad)) (q (w 0x1a720f4c36106ca 0x8ce39e86bb026a 0x12123c8610009 0x15a434c433b809e) (w 0x74c31f89f486a3 0x156c0ea86a30d32 0x156434f86a70aae 0xd3434c43538d4e)))) (q (q (q (w 0xd8e4c4800486ab 0x15641a983550d3d 0x148c49443538ab6 0xd4e1a986a686ab) (w 0x13121b2c09b0009 0x7fc42f43778a2a 0xb940c184d6870f 0x60e2eb85a10b92)) (q (w 0x180c2fd85d70aed 0x38c021812485cb 0x14fc0e680b4871f 0x29422440b58bce) (w 0x19741028740874b 0xf4e4248948877b 0x229a1c7c15b071d 0x3d43c343e58ffe))) (q (q (w 0x10c60e782af084f 0x29a425286a9163e 0xa0e0b68282886b 0x10de187840907d9) (w 0x114419b845710d5 0x2c84226443b88aa 0x18cc2d483370c0e 0x10ee21d80d9023e)) (q (w 0x112631485790a19 0x1e7c37980ef0169 0xec0ff88208897 0x2dc0b98b270e8a) (w 0x18c449482b30952 0x734047879f0826 0x1b0c02e84270de6 0x1d12213ca8d0896)))))) (q (q (q (q (q (w 0x85c3db444b85c6 0x11962c1879488c7 0x109c242cad10e59 0x184c2eb85e08913) (w 0x7fc10a844a8953 0x103e2078afe8897 0x1232225c44b0de5 0x173430382e30892)) (q (w 0x824107891c8893 0x26dc39644b78de6 0x9cc02e86f30be2 0x13160d082f08987) (w 0x27d2267c0570461 0x18c411e82310342 0x281c0e7893303ea 0x1bcc546878715a6))) (q (q (w 0x2bd41c484628463 0x2852231c36d0de6 0x18543df85d50ae2 0x85c48887b705c6) (w 0x7fc02e86f300b2 0x87a26ec2b30462 0x13860f0818b058e 0x13dc4348a7b10c9)) (q (w 0x1d1401d86150892 0x138448e820d02e6 0x2a3402e86f30a12 0x13740f082b303fe) (w 0x1232224c23108c6 0x20ac16687bf153e 0x112c10885d5123a 0x1bcc23184490f6e)))) (q (q (q (w 0x8c40f082b300ba 0x18c411e84ce8463 0x1e1c118876901ea 0x104a118c6f3151a) (w 0x2a34379823101ea 0x1194118cad30f0e 0x6ec0d784c68893 0x1bcc21a84d88897)) (q (w 0x3d40b444638f7e 0x119637981cf096e 0x119450b8611043d 0xb8c3c385cd10d2) (w 0x73c21882b303c2 0x1743798769151a 0x118c3a287b703fe 0x131a02ec449090a))) (q (q (w 0x2bec0f7842305ba 0x109c02e83190f9e 0x8c43ca879f090a 0x17622487770de6) (w 0x29a40e788f903e9 0xb762448ad307fa 0x1bcc11887950922 0x2a34224805d0eee)) (q (w 0x1ddc16e86f28847 0x176546844900ba 0x108c3c3834515a5 0x1e5402e879f11a6) (w 0x1e7202ec7770462 0xb76379803b009e 0x87c52688110d85 0x16c40b988b7032e))))) (q (q (q (q (w 0x16a441c82dd116a 0x1ef426182730b9a 0x8c43ca87110afe 0x1d143df842700ba) (w 0x17656986f3086a 0x1fea16ec1e10475 0x109c02e81a1145a 0x1bcc5698a69039e)) (q (w 0x160c3798ad30862 0x17654682310f2a 0x2a34569858314d1 0x129411887950de6) (w 0xb74155405d80ba 0x8c60d081f51462 0x8b402e85570e91 0x8c445742dd816e))) (q (q (w 0x8c60e782dd0c62 0x13c45408513043d 0x258c0d081f5016e 0x21f401280451462) (w 0x78c43342dd83a2 0xeac0dd8ab9128a 0x2dc39e894f0452 0x8c453a82dd0342)) (q (w 0x2b9a0f1c0b70dba 0x78c546423187ca 0x2b445f847885bb 0x654114827d1096) (w 0x273c01280210416 0x13c0f1873d08fa 0x2dc36e81a105ba 0xeac114825a815b)))) (q (q (q (w 0x1cf405683e59462 0x2b605b82dd0dba 0xeae05b83ab0db9 0x87c0f0880504e9) (w 0xb740f181ed036e 0xeac05b80ad0dba 0x5de0bb8274815b 0x78c36e81a1015a)) (q (w 0x5da056c0b705ba 0xb740f1821f036e 0x2b40fd887d03b6 0x5de05b86dd0342) (w 0x251411481e31135 0x21f40ed81770422 0xb740d080ad03f6 0x226a056c0b70dba))) (q (q (w 0x82410789450452 0xb7405b81e30dba 0x1b740d089cf015a 0x156434040ad816e) (w 0x214c33541778d12 0x1564510868083b7 0x1a242b685250786 0x116c2dd41e38d0a)) (q (w 0x27cc33541ed88b2 0x87e057838e8423 0x19e40738a710cd5 0x236c56e82c10a16) (w 0xb0633d812f05b6 0x4bc4ad829905e9 0x84c3354299816e 0x26ba122c24505ea)))))))) (q (q (q (q (q (q (q (w 0x14f416ec3c307be 0x2dc2c082450a72 0xb04338812f0422 0x13ac16e8538848b) (w 0x2dc12282d10b02 0xb04338812f0422 0x14a41158524848b 0xb7612286850786)) (q (w 0x289a1d5c9bf1039 0x14a41d584730156 0xbd4342867d0786 0xb742c082990436) (w 0x4bc1088669016e 0x91433d82c10ce2 0x84416585248423 0x76a108c2c10ce2))) (q (q (w 0x4bc108870101ce 0x8465858a4483b7 0x19ec09781db15be 0x193401e86fe83b7) (w 0x8fe25a823e848b 0x214a14cc03d1645 0x299452e42dd81e2 0x1aa458e82ab0442)) (q (w 0x1f0433a80b70e26 0x10621d5c5ab0b36 0x19d21efc3190052 0xeae1d587c1039e) (w 0x1a8409b85870f2d 0xb0c2c944238d4a 0x9bc13583b900fe 0x1d1c12b83ef05c6)))) (q (q (q (w 0xeac2cd85fd0b9a 0x253441e85ab0b52 0x1c4c0cb830d0142 0x1e2435281fd06fe) (w 0xa43ee87790846 0x1b1407a80e900a6 0x1b543d080ef07be 0x24cc0ff829b01b2)) (q (w 0x157c4cd87b280ff 0x26c006805d094a 0x1fe03f836d0052 0xabc50081e114ed) (w 0x1fe03f891b02d2 0x1de443288bf1585 0x24d430a80a109ee 0x1d1c3dc813f071a))) (q (q (w 0x7fc2d7825b0cc6 0x7f40fa8045004a 0xabc159807f0ed6 0x1e8c0b4853f0d8a) (w 0x2b0a135c8dd0e26 0x23c45d852312a6 0x171c4f1426f80fe 0x1de445f826e8587)) (q (w 0x1dac09f82c30142 0x14fc36282b10442 0x65c38987a302d2 0x26cc33181f9004a) (w 0x9ac46e81a7035e 0x148c446426f80fe 0x22fc45d85851586 0xb0c04780a10ef2))))) (q (q (q (q (w 0x1d1c16586a50266 0x26cc012866304de 0x65c0d381af03f2 0x1e8c29f86c504d6) (w 0xabc0b4807f0ed6 0xac411088dd0e26 0x1284594407f9652 0x280440681cf00fe)) (q (w 0x2ca2099c1cf02d2 0x1b6c0ce81bb129e 0x4ce0e7813300fe 0x1d020d3c9f90042) (w 0x2aec15841af8ab2 0x1bc00d801d069a 0x268424988d50022 0x156c3a080b90092))) (q (q (w 0x11fc45287170ab2 0x1594119812f026a 0x12643c83530262 0x12405cc1051395) (w 0x1d92024c8790b06 0x1ea20ddc76d0ab2 0x6ec18789e70ab2 0x9ae16086708467)) (q (w 0x9be324813b0c89 0x9bc0a8813f0cd1 0xb065a4874284df 0xeae395863b0e4d) (w 0x278a1dcc2cd1425 0x248a1efc38b0b86 0x185c2274423808a 0x219c02e44278692)))) (q (q (q (w 0xf0e1e1805c8863 0x172114c22900b9 0x149c02e422b8456 0x1126294805c886b) (w 0x14da227c4a100b9 0x146c25344598a36 0x118e28f805c88b7 0xf22232c52300b9)) (q (w 0xefc02e43c98a36 0xf061e0805c877f 0x8d21e5c51b0795 0x8b402e42358a36) (w 0x11e645f805c845b 0x17223ec51b0949 0x14cc02e4485901e 0x1286313805c8913))) (q (q (w 0x1721ecc3d900b9 0x260c02e44a58a5e 0x12d63e1805c894f 0x172020c04100b9) (w 0x1fac02e44b78fe2 0x131e346805c8987 0x1fda267c51b102d 0x1b2c02e44d98a36)) (q (w 0x1386321805c89bb 0x172271ca0d00b9 0x201402e44e992d2 0x13be507805c89db) (w 0x172278c6f700b9 0x26ec02e44f39476 0x1426474805c89ef 0x172285ca4b00b9)))))) (q (q (q (q (q (w 0x18fc02e450d8dca 0x1476553805c8a2b 0x2b4a28fca4300b9 0x221402e45238a36) (w 0x14a628d8ac08a4f 0x6f2179c2f300b9 0x4c02e41bd8a36 0x14ae3fc805c8027)) (q (w 0x1720bfc17f00b9 0x237402e452f8bb2 0x14de437805c8a67 0x17229cc94f00b9) (w 0x146c494400d801a 0x152e28d87868a7b 0x1722a8c51b1519 0x61402e45218a42))) (q (q (w 0xa3e147805c830b 0x1720d6c51b0359 0x28e402e43318662 0x27e04f805c8a37) (w 0x17215dc2bb00b9 0xadc02e43038606 0xca6194805c856f 0x1721f2c3e500b9)) (q (w 0x2a5405a40498092 0x3bc40984d90786 0x26245098a2e80bb 0x5a402e878302e6) (w 0x176077804f039a 0x157e10782090329 0x245a24cc04f0931 0x4dc35f45718712)))) (q (q (q (w 0x160437d45778d3e 0x16462c386fa8af3 0x5ae0b581650c35 0x168a2bcc1430af1) (w 0x5042d14593827a 0x58436c45958e0a 0x1c1409b86aa8b4f 0x16ce34785870016)) (q (w 0xf8e18483e30665 0x16cc37d81350b45 0x4bc55445b38d1e 0xbc2d945c38b66) (w 0xea424b8ab48b8f 0x172e16889d8892f 0x172c37d80fb0fc5 0x1c2406b87c900ce))) (q (q (w 0x250207dc5b3025e 0x276437d87e301c6 0x1b424b80fb010e 0x4bc38485c30b8e) (w 0x11436c40fb8b66 0x45a07dc0fb092f 0xa444ec85df031e 0x16cc0978709051a)) (q (w 0x8720c7c0c90186 0x876036806f074e 0x45c0db82410445 0xea423b889700ea) (w 0x16cc09787090afe 0x78403343a78612 0x1b4037821d0f92 0xe9c3f181610086))))) (q (q (q (q (w 0x16cc09787090612 0x1bec07d80c90186 0x10b408087e280cf 0x30c097870900ce) (w 0x1f8a033c6fb01f6 0x19c01b842d0b4e 0x30c2d987090df6 0xd40c7406781f6)) (q (w 0x3ec2d980670a0a 0x30e1d4849a80cf 0x45c12080e905a9 0x15fc23a88970222) (w 0x1f8a080c5b3025e 0x16cc16d81010bda 0x40607d80bd0b8e 0x177c0368021021d))) (q (q (w 0x4bc146829113b2 0x8720b0c0bd0b66 0x38c4f9895103c2 0x1b403783a90fc6) (w 0x58437d8101092e 0x16cc0978709017a 0x1f8a080c5c701f6 0x1c2403783a90256)) (q (w 0x40406780890b8e 0x4ae2d98067025e 0xea414b81b700e9 0x4ac02187e30afe) (w 0x171c07d870905b6 0x4040678089037e 0x4ae2d98067025e 0x8c01082af0c31)))) (q (q (q (w 0xa444ec85df00da 0x4040df812b0df6 0x4bc07d80670b8e 0x8c01c40678b66) (w 0x1c2408780890616 0x1bea07dc5b3025e 0x16cc07d85df0c0a 0x15ec3f140fb8e0a)) (q (w 0x21c4a882d10df6 0x842d980fb0446 0x16c02f800f0022 0x8414140fb80ce) (w 0x16c07d80830936 0x4bc384806100be 0x16e03380110b66 0x1b6202fc241052d))) (q (q (w 0x3ac1ea406193d6 0x1094124823d0892 0x78424d82230b7e 0x4bc007806100d2) (w 0x16cc03380110106 0x31c06140618e12 0x30e00880830112 0x20c01b806503d5)) (q (w 0x18408840658022 0x20c0618065022e 0x442d9812f0e12 0x150c3f1406180ce) (w 0x16cc09785df0df6 0x18402d8067001e 0x49405d84fa80cb 0x19c2d9812f01c6))))))) (q (q (q (q (q (q (w 0xbd2061c06500b6 0x1f8c37d80c1087e 0x19409780610186 0x3a440e40c780ce) (w 0xd8418583e10892 0x1c24282821900e6 0x10e2071c5b3025e 0x2d1407180d107c6)) (q (w 0x4bc2d9810f0e12 0x20041ae837a81a3 0x34400982b70616 0x15e402d800f0b7e) (w 0x1bec03287050d56 0x185c03080c30fc6 0x19c00887090b66 0x1414199405b818e))) (q (q (w 0x1c2402d8037006a 0x1f8c37d85b3025e 0x16e06380610186 0x21c06289d905e9) (w 0xbd2063c5b3025e 0x45c01a80630a0a 0x1f8c37d80c700b6 0x19c03080650186)) (q (w 0x165202dc5b3025e 0x18602d864d0b0e 0x16c030800b0295 0x1aac09d859080b7) (w 0x18602d866d0016 0x19b403085930e09 0x25cc1b8405b80b6 0x16c32682450be6)))) (q (q (q (w 0x11bc37f800b0d56 0x18f2030c8330b3e 0x2874381406388de 0xb8a032c55b0a62) (w 0xcdc2ea889f0ae6 0x18dc3818a1d00c2 0xdb402c861900b6 0x8141c686ab007a)) (q (w 0x1c5400585870df6 0x16603185830e1e 0x1c52030c44f14d1 0x18c02c86ff00ca) (w 0x210c26a40598c32 0x10cc26e861b0cfe 0xea4185849b0802 0xf0c1e086ff0b32))) (q (q (w 0x26fc1a18531076a 0x156c2db8703143a 0x164326817500c6 0x160c2bf87150e1e) (w 0x1c242df86190b0e 0x20240ab8b1a80b3 0x53c3904063937a 0x2cfa032c7170d22)) (q (w 0x652033c1890386 0x1df2061c28d0522 0x27cc00240c78ac2 0x38e0aa832081a3) (w 0x9ac07189e90e75 0x1a7c0a6865c81c7 0x1e41e88a5081f7 0x1d8203cc5fb0712))))) (q (q (q (q (w 0x14ec32c4101939a 0x49613982e0822f 0x4ae43f82bd0e91 0x52e2ac81b50f35) (w 0x4920a6c05d0009 0x11bc4df4157905a 0x21440a5808082c3 0x64c0c684b3095e)) (q (w 0x23c40840818322 0x5d62e783ea8297 0x636023880106f1 0x63e00f80290221) (w 0x27f20c6c0810319 0x1dec3e0416d82da 0x4ac43f87168323 0x64e02b80b08257))) (q (q (w 0xfdc58b834b06fd 0x15441e141b58326 0x6d43c181b50326 0x7c4f2830a8327) (w 0x2004023818d0682 0x213c1f440478102 0xd243c1418d891e 0x183c53541b58696)) (q (w 0x6d437a41c389f2 0x1460c980510102 0x14202ac0550009 0x27ca028c19301e2) (w 0x1443c1415982b2 0x240428884c683d7 0x257c4d1822f0316 0x113c25381d107b2)))) (q (q (q (w 0xc7c0f583090a2a 0xfdc1e583c5060e 0x15402881b500ae 0x70a028c193036a) (w 0x6cc58040558726 0x5bc10989cf00da 0x2040e280c3003a 0x128c2a584f08327)) (q (w 0x171404d848703a2 0x6d60298051016e 0x2041fa841f0ff9 0x1f2c21381b48387) (w 0x70c2e284870056 0x20402880b700a6 0x70e00e81e6836b 0x2ac05881b50009))) (q (q (w 0x13ac22441b5816e 0x2dc00980f7073e 0x5bc07480eb0a96 0x1c7a0f3c41f0856) (w 0x5bc08782cb1106 0x79c04087e10066 0x2ac05883f3017e 0x1205fc1b5016e)) (q (w 0x6cc0dc81e7939e 0x816040899083d7 0x12d411a84590495 0x88e1e48012843b) (w 0x87605b84cf0439 0xa3c10e858715f9 0xc1c195801f0b02 0x5bc089810f002a)))))) (q (q (q (q (q (w 0xc400e8195005e 0x3040f58205021e 0x2dc055816f0162 0x7e04080bf036a) (w 0x7c06b80850185 0x2fc05b80ab02de 0x81c002401f8102 0x452018c16f05ea)) (q (w 0x652019c0330fce 0x5bc17a80311156 0x2ac00f8087017a 0x1c7a018c081016e) (w 0x7c086889b131e 0xc416580b7073e 0x6cc0dc89a6803f 0x81407e80c301ae))) (q (q (w 0x9c010816f05a6 0x22ac17a40318102 0x3da042c16f0522 0x276c043801515fa) (w 0x81c06181950b0e 0x14040816f03f2 0x3a40138031010a 0x2fc00f802101d6)) (q (w 0x116205ec0b70156 0x4c11a824b07c2 0xbbc05d819501ee 0x5bc039806f0432) (w 0xc4042801b0042 0x2fc00f80eb01d2 0x2dc05880ab036a 0x652039c0810b02)))) (q (q (q (w 0xbd4575806913b6 0x201a034c08102de 0x5bc03980690182 0xc4042801b0042) (w 0x2dc05580bf003e 0xad4579401f817a 0x1a6040830a8063 0x233a039c0810fc1)) (q (w 0x2041ca40858102 0x2f604088d28177 0x107205fc0810329 0x2043e440c18102) (w 0x6560408616821b 0x1bba0dac081085d 0x20437a41eb8102 0x81604085ae83f3))) (q (q (w 0xe6210ec0810751 0x204512422f8102 0x8f60408a08846b 0x1432120c081144d) (w 0x20423842458102 0x92e040852e8493 0x20a14bc0811421 0x20459a40838102)) (q (w 0xaf6040853e856f 0x2d1a16ac0811625 0x20455c43078102 0xc2e04083328613) (w 0x215a18fc0811001 0x20411343218102 0xcce040839c844f 0x277a12dc08104b5))))) (q (q (q (q (w 0x20415d43418102 0x2d604080b48577 0x157a1aec08107c9 0x20406143618102) (w 0x20604084208187 0xdc63a680a11649 0xde62e2805115f5 0x1d6a1bdc57d0eb1)) (q (w 0x3041bc437f8ab2 0x253414e82e0872b 0x18bc2c187510286 0x9cc1bd429d8e66) (w 0x175c2d085c9053a 0xa760508a890c06 0xcf41ccc5690e9d 0xcf61bc8073072e))) (q (q (w 0x8fa1cbc307140d 0x147c29b88e509b6 0x1d3a11fc3c3089e 0x1d6c2ab823f0ab6) (w 0x1cca11fc37f0eaa 0xdea1cec1430b0a 0x16143ad873313f6 0x194c10b88b50e32)) (q (w 0x180c01d803d0bae 0x1d340508a8900d6 0x160c3a8839d047e 0xdfc3aa82fb05ee) (w 0xde414e874c842f 0xfc415d429d8e66 0xa6c14e8523089e 0x1d2c1bf875506f3)))) (q (q (q (w 0x1f541cb439d842e 0x1d541ce8719039e 0x8fc3a6439786fe 0xbdc45a803b00d6) (w 0x1ae1bf875505f6 0x19cc420833d0e99 0xa7415c82710802 0x4d4035871901ba)) (q (w 0xbdc39983970d2a 0x1ae2c282170e96 0x144c3ad85570861 0x1ac1bf8755039e) (w 0x8fc1bc8718847f 0x85c3a5806b042a 0x1ae36f837f0eaa 0x14b429c82510869))) (q (q (w 0x18d455885470996 0xf9c30185fb0b92 0x1d643a882730812 0x16142be85830e66) (w 0x1d5422782fb05ee 0x1b7a10ac74d06fe 0x1ac358821500ba 0x113c25b839880d7)) (q (w 0x1c64126837f0eaa 0x1d6a035c21500d6 0x1ae03582158aae 0xf0c510855d0e31) (w 0x85e3ad855b0e9e 0xf0c24284a111f5 0x128c2ad874f047f 0x85e3ad857d042e))))))))) (q (q (q (q (q (q (q (q (w 0x1c6416f83870dbd 0x12fc2ae856f032e 0x15643aa82fd05ee 0x175c3f986350a8e) (w 0xf9c30185ff0bf6 0x155c10b874d0812 0x1d643a8875b04e6 0x16142be85830e66)) (q (w 0x1ac3a982fb05ee 0x1c642ae875a80d7 0x94604789a4842f 0xc3ac4085810a) (w 0xa7626588d684e3 0x1ac40a1857f0ea1 0xbdc18a42b98e66 0x26c10b42df85f6))) (q (q (w 0x1d6a04dc6df049a 0x1d5218ac74f0ab6 0x15643aa433d86fe 0x2c940a586b086f3) (w 0x17c20a5c6df06e2 0xf0c0b085d70092 0x9cc31d874f0c46 0x1d6c39987590ab6)) (q (w 0xbf417b85870afe 0x1b7c02e806b0eae 0x15421bfc753067a 0x1ac1bf847d14d2) (w 0x93c2f8437f8dbe 0xec39982b911ce 0x1ac436f85b10b02 0xbe43e385f50bae)))) (q (q (q (w 0x65c17b806b0eae 0x18ec25f8759067a 0x1d443e385ef0c3a 0xbe417b805d06fe) (w 0x1d5c3a986df05fa 0x85c04d874b00d6 0xe340a5865280bb 0x18043e3836f0ea2)) (q (w 0x1d5c17c82f71066 0x17404d874b00d6 0xdc424c86b08297 0xec1ba85ef0bfa) (w 0x1b7c12682f90b62 0x17410b809b0e96 0x52c31084bf032e 0x1d543a982f705fa))) (q (q (w 0x85a02ec75b0ab2 0xcf436f806b00c2 0xde202ec05d042a 0x15fc3ad8927089e) (w 0x17437e86df0b06 0x7fc02482e280c3 0x24cc16a89310566 0x8b428d853309da)) (q (w 0x175c2ae8719039e 0x1d643ad863b0c46 0x160c3ab833d0afe 0x2dc39982fd05ee) (w 0x1843a9805d0dfa 0x1ae116889a80c3 0x1c1a030c0610dbd 0x2c943398759011e))))) (q (q (q (q (w 0x211c2fe840b0812 0xbdc3e383890bde 0x17437e82fb05f2 0x1bf4116800d0e9a) (w 0x26e030875100ba 0xe24423840904e1 0x52e17d82f905ee 0x26c0a580570e95)) (q (w 0x1843a8805d0dfa 0xf04290409b8e9a 0x26e04d87568297 0x113c4aa834d03bd) (w 0x17437e83c30912 0x1c64485869483bf 0x2a418183310d62 0x1843a888bb011e))) (q (q (w 0xcf402e86fd0786 0x17d42d0836d0136 0xbe403087510f8e 0xcf210bc2f70eae) (w 0x77e04d821703be 0xcf4279834d0a29 0x77c3ac863b0ea6 0xbdc3e385ef0c3a)) (q (w 0x1843a882fd05f2 0x2120efc09b0eae 0x1b7a042c4570702 0x1ac443c8085005a) (w 0x364078801b01d6 0x1d2c1a488fb08f2 0x2dc04d83c303be 0x1843a8805d0dfa)))) (q (q (q (w 0x231404286b08037 0x11e455680d901e2 0xe8c1a4887b0666 0x1bf405b8733067e) (w 0x6c030875100ba 0xedc36f402d8786 0x843c7809b8ca6 0x1d44358801b01b2)) (q (w 0xf7c04d41df80c2 0x91423c808f004a 0x1ccc358814303be 0x1d4402e86fd016e) (w 0x1d2c279801b00c2 0x2a4293402d805a 0xb422b88fa8137 0xf0c02e86fd0136))) (q (q (w 0x4b426287c4805b 0x142be804f0eb2 0x17437e80610ea2 0x28a4329409b8036) (w 0x63436f802b0716 0x102c0aa874b08a6 0x28c33985b901e2 0xbec17b809b011e)) (q (w 0x1843a880b70e66 0xb43a6805d0dfa 0x28c44a402b8036 0x53c0aa86950ce6) (w 0x17437e80b70e66 0xb7c42781c08137 0x115c04d837b0147 0x6c03087510056)))))) (q (q (q (q (q (w 0x6a015c02d0e9a 0x140453f409b8afa 0x13d45208a128153 0xb943ad40a98152) (w 0x17437e80b70e66 0x28e16f80a30812 0xd7402e82f10df9 0x50c00d80a304d2)) (q (w 0xac358802d0e9a 0x2dc39980610ea2 0x6e36f805d0dfa 0x6e00d809b0eb1) (w 0xc52015c23b09c5 0x113c493401b8036 0x6e10a801a805b 0x23ea02ec1f10009))) (q (q (w 0xee412540618902 0xb8c0d589188137 0x9a42e6826104ca 0x7fc08f87d90b52) (w 0x73c2d881f50076 0x1542051c1a1015a 0x2b623e854b120e 0x154405680a30a45)) (q (w 0x11bc24d40a3800a 0x4b626c8004815b 0x6362a5852301ea 0x1a9c36381350145) (w 0x152c06c80e901e6 0x155c05b87490a46 0x2a444788288147 0x5a4209886508a6)))) (q (q (q (w 0x28c002834d039e 0x63429185510a96 0x2a62c387488147 0x5cc4c48169017d) (w 0x56c58640f3839e 0x5ce0c481c682b7 0x19c432881390d5d 0x22c359413984de)) (q (w 0x1e642de825e8357 0x2a43cc41c18566 0x1a9c0a481470153 0x5440218ad4838f) (w 0x57407287490252 0x2a2072c71f025e 0x2a6363813d0276 0x1b1a072c1c701ca))) (q (q (w 0x4ec3538665043e 0x4a6059814702a2 0x93407380af024d 0x4f442c40af8166) (w 0x1d2409780af0d8e 0x2162057c24d0252 0x1d2405786a70292 0x23ba057c24d0252)) (q (w 0x1d240a386a701ce 0x49e05483c30b0e 0x19943a48043161d 0x5240a981550d4e) (w 0x28c05481270f32 0x10d2021c0e5015e 0x226c2278539053a 0x94c12a8221032e))))) (q (q (q (q (w 0x912057c59b0fb6 0x2612093c7831212 0xfea094c0690576 0x4a615d8129077e) (w 0xd7c27981d30e3d 0x3ca094c44f0252 0x135c4a6803b01b2 0x94c422811c828f)) (q (w 0x54e18f84fc82a3 0x145422780291119 0x74c515415583a6 0x77e2de8004838f) (w 0x135a0f8c8b30919 0x10120fac1250fa2 0x6c00042158036 0x85e00d85968003))) (q (q (w 0x16ea10fc01b0c81 0x6c2f1424f8036 0x97e00d858e84ab 0x162a130c01b1435) (w 0x6c003426f8036 0x34e00d80d2800f 0x1e20f6c01b03d9 0x3bc05a401b8036)) (q (w 0x2d6074853280f3 0x265a138c155155d 0x1144468834907ba 0x7c1e180f512e2) (w 0x9c60a682710f0a 0x1214ec0f50489 0xa743c242b98bce 0xd84179427184e2)))) (q (q (q (w 0x240c32f800502d2 0x115c3b3814d0d82 0x114427983370692 0xf0c3c980f508aa) (w 0x196c54185e6853b 0x11542798025000a 0x9c41e1829d02c2 0x24aa138c78501ea)) (q (w 0x5041ef429d8232 0x88e11189768577 0x121a06fc29d01bd 0x14c1a488c1004e) (w 0x14c1a481f900ae 0xb560018588853b 0x7f4260832115e5 0xd2402988030832))) (q (q (w 0x9e14e80f5004e 0xa7605086771299 0xb7e31688f70d89 0xd24029802703f1) (w 0x272c0a082ea804f 0x9c002405381c2 0x7e61e18450804f 0x13ba172c2130009)) (q (w 0xb3c16688510afe 0xbde05a817f03a6 0xa1c42881dd02fd 0x1e6405a82f704fa) (w 0x4ec0a180490d12 0x77605b87490232 0x47c01d88b50009 0x1ae035873084fb))))))) (q (q (q (q (q (q (w 0x18c401581e1033d 0x8b400281cf0556 0x40a015c06b0e62 0x9f4363406b845a) (w 0xb842e685a900d6 0x14cc15981e101b2 0x2dc3a481cb09ee 0x7fc45a889a80d7)) (q (w 0x842d485cd05c6 0xacc29980d9023a 0x98c0bf808f039a 0x1405b8749045a) (w 0x2144035889a8207 0x9a4015827f0512 0xae116829b0206 0xac36380ef1131))) (q (q (w 0x8b442d402b845a 0xac0ee86c7025e 0x1abc14c86508057 0x7f2035c73f0e86) (w 0x744517849d1142 0x1c5c0a186ac8207 0x1b1c0a1874882ff 0xa540da80d6833f)) (q (w 0x6d61c4843a81af 0x2a5a0e5c0b101a9 0x220441441cf83a2 0x73c1a680f1009e) (w 0x9bc0f6404f8ec6 0x1b5c3d2882b082a 0x104412741d188ba 0x82410386e083bb)))) (q (q (q (w 0x272c4978ace83db 0x272a127c13d15be 0x4f456f824f0596 0x39c1918b0e849f) (w 0x39e09782110786 0x1c7c2ad815d0d31 0x93c0a480e701ca 0xb9417a40e58146)) (q (w 0x3940ed856c81cf 0x4bc06840e58906 0x84c2da8a5281a3 0x1964108c00503b7) (w 0x78c068869b028a 0x1c02068c58701ca 0x344072858703b6 0x7ac38f40d1800a))) (q (q (w 0xa0c214807306b6 0x3f406a88770212 0xa444c5801f019a 0x34410d85a5001e) (w 0x12f406140e5825e 0x30e17a80f7018a 0x39416882d31531 0xa3407280be81fb)) (q (w 0x34409780fd05ea 0x31440c80748213 0x3ac08a810f032a 0x3440848035003e) (w 0xd609780fd05ea 0xdc52c8021002d 0xf5c1118069063e 0x3dc1fd83fd11e6))))) (q (q (q (q (w 0x32c08688c6802f 0x5e07b801700e6 0x42c111831f00e9 0x8454d8a12806f) (w 0xf2401b80c309d2 0x22406480c507f6 0xa3440e8293002e 0x161c00f80b705ea)) (q (w 0xd4072812f01a2 0x158c2c084e8802f 0xb4c1cf89211426 0x39405b801705a2) (w 0xb2c49d8004802f 0x5c582828d017e 0x5e17280e501a2 0x2c0c49f81370f19))) (q (q (w 0x161c09b8210806b 0x272a01bc01706a6 0xdc10c8005127a 0x5c06885a5006a) (w 0xb244e540358b0e 0x6a416b4075806a 0xd400b858700ea 0x1d62bb8790806b)) (q (w 0x272a01ac0370069 0x5c0ea82eb026e 0xb1c07340178b0e 0x4bc01a828d002e) (w 0x7c451401781a2 0x4bc043828d0316 0x161c00b838501a2 0x4bc0758112806b)))) (q (q (q (w 0x6cc4e74037870a 0x4bc45180cd041a 0x5c00f83848187 0xba406140c58b0e) (w 0x5c0688037018a 0x262c38f40378b0e 0x34409788a3041a 0x3142c38017070a)) (q (w 0xba44bd81128187 0x5c1c2812f0186 0xde00280370b0e 0x314067832b07f9) (w 0x34409781950852 0xdc2c38017070a 0xa4406180048197 0x5c0688afd002a))) (q (q (w 0x30e06580370b0e 0x1cc1b384e5021d 0xba41c28037019e 0x4bc06280c3019a) (w 0xde0688587002e 0xda065c1ed0009 0x31406180cd05de 0x4a01bc0d1025e)) (q (w 0x32c17a40c38a96 0xd409780bf05a6 0x32e2c38017070a 0x141068b0500a5) (w 0x5c1c280d10196 0xbbc0f340cb8b0e 0xe403440cd8196 0x28f44f581c5062e)))))) (q (q (q (q (q (w 0xbbc1fe80cd0346 0x31404480b7025e 0xa4405f80c905d2 0xe1406880370196) (w 0x5e2c38017006a 0x4bc1d280211049 0x49a00bc0d1002e 0x5fc39040358252)) (q (w 0x7f40db8308806f 0x1201cc00503f6 0x1fa440440c5841e 0x32e21180048193) (w 0x1ad2066c19f0f31 0x33e09788271616 0x78c0a28b0b0ca1 0x5c0678693104e))) (q (q (w 0x11bc25840cf825e 0x33e09780f1019e 0xfe2068c47f0d8d 0x1441fc40e5877e) (w 0x20c028c8bd0626 0x1b842b284250936 0x39e00b812f0272 0x12045c08b0221)) (q (w 0x28a400240eb945e 0x2bcc237818481ef 0x4c429180fd8e3e 0x1c7a084c01704b2) (w 0x42e08480cf819e 0x56c2ae804300b5 0x9ac14080e305da 0x10e00b81090216)))) (q (q (q (w 0x18c1c7835100c9 0x149c4de8809029e 0x148c02180a5002e 0x3f40244043819e) (w 0x2b92031c043002e 0xdc06485670662 0x10c291804900c6 0x945544037802e)) (q (w 0x11e40ca80110a16 0x96409780ed03f2 0xdc00b86e110f2 0xbc00981148087) (w 0xdc09780e902a6 0x1b84065887880c7 0x19401282ac80cb 0x18c16782cd017e))) (q (q (w 0x3a40e986e10086 0x18e01b801710f2 0xb3c1a588cb1445 0x224378810f0026) (w 0x96409781d300c6 0xbc01b80e90086 0x18e00b86e110f2 0xdc37080e90195)) (q (w 0x43a032c01710f2 0xda043c087059a 0x22415b40a595d2 0x1b41a781b7063e) (w 0x1a2007c00f00de 0x4c04480470626 0xb3c08a810f0066 0x194012800f017e))))) (q (q (q (q (w 0xbc0318087014a 0xdc097804301d2 0x5c370887904b2 0x3e00b80cd0aae) (w 0xbc20d82970115 0x4441ed821c8067 0x14411140438936 0x10c041846f08ea)) (q (w 0x10c0b08a848087 0x4bc074802f0066 0x4c409c80a9006e 0xce00780170166) (w 0x5b424d80890439 0x4c011853c808f 0x20c008805100de 0xfec05380470926))) (q (q (w 0x3a4017804302c2 0x3c2128037025e 0x4405180488023 0x8e00b803303c6) (w 0xfe2017c01700e1 0x10e158898706aa 0x187416080a302a9 0x10c18683730bde)) (q (w 0x1d1c01781c7093a 0xf407484250afe 0x2ba40918651071a 0x160c01981e30caa) (w 0x8c2b2800f0d5e 0x1d02017c017006e 0x63c08885590386 0x39c05d84930112)))) (q (q (q (w 0x160c0748749005e 0xcc0f180230aca 0x3c01b8017025e 0x2fc48d80048047) (w 0x44416782cd003a 0x2ec09c80890226 0x4bc041849b0742 0xd4c09a81ac805f)) (q (w 0x5c028802f0092 0xbe0078023006e 0x2f409881ab0271 0xbc212841b0922) (w 0xbe0078017025e 0x3a446283a10ac9 0x3c01b8017005e 0x78c0088664805f))) (q (q (w 0x34436380a9027e 0x14f2019c023002e 0xa2a01ec3c90dda 0xf40fc80438ab6) (w 0xdc192898707f2 0x5c09c84250066 0x3c2c183ad0926 0xd14021403d805e)) (q (w 0x160c1d6803d00d2 0xdc0078493005e 0xdc0748033002e 0x2b4061849a807b) (w 0x4bc09c8425007a 0x3e007802f002e 0x440f1813b0209 0x3e0118037001e)))))))) (q (q (q (q (q (q (w 0xcc00785570091 0x3e01b814d002e 0x1e0c5728b0b15c5 0x4609784830e82) (w 0x4bc0ae8b0b01f5 0x19742d280be802f 0x1d40a082cb0392 0x2bcc24180170d7e)) (q (w 0x5e00880310f06 0x52435f815d0d3d 0x2bcc00b8681027a 0x22743b940118022) (w 0x8e14d8af2802f 0x1ca407788530009 0x27da011c1630046 0x140e68971040a))) (q (q (w 0x15441e18af3056a 0x5e00b802f8f06 0x3b4157801d0229 0x1a7c579816f0596) (w 0x1ed422b878308d2 0x253443a83ea803b 0x184c30385a10bf6 0x28400880170916)) (q (w 0x2dc386802f0ee6 0x743c180230d7e 0x8bc3f287ae8067 0x1d942c0837d0f66) (w 0x2cea01bc30d061e 0x120432e8ac50326 0xdc18882bb0f6a 0x1f6c019848311a2)))) (q (q (q (w 0xed406c803b0c16 0xbfc1e6825f0bca 0x42fb83bb07a2 0xfb426b80090da6) (w 0x16844a6807d0aa2 0xfac3c184410c26 0x4424586070bf6 0x2dc38680a1003a)) (q (w 0xbc3b980230d7e 0xbc3b9889d000a 0x94c2e08b428003 0x226c2c282210f5e) (w 0x1a043d982770022 0x2605b870d0002 0x1a043868773012e 0x9c3b280170002))) (q (q (w 0x23c284401d816e 0x1d9400b85510012 0x762c0801d004e 0x1544004808f0069) (w 0x16143d783890d16 0x120c3d9843d04ee 0x1a0405b870d0022 0x9c3b280170002)) (q (w 0x63c18581003a 0x12004c5c904a5 0x25b400240178416 0x8e0998004803b) (w 0x180a017c0af0c15 0x51c00240098012 0x17c43e881468067 0x3cc0024035800a))))) (q (q (q (q (w 0x26c167824a806f 0x10e0ce8004807b 0x5ca023c51b0009 0x2cfc0024051840e) (w 0x1405b805080c7 0x1960de89ec80a3 0x5ca033c20b00cd 0x604451406d8412)) (q (w 0x4a42ee84e080df 0x13244d4831b089e 0x1c622781a106ba 0x180a03ac5830f31) (w 0x1203ec3ef0306 0x119c246402d805a 0x19400240838706 0x1c6038800480cb))) (q (q (w 0x113c043c9070009 0x263a044c5230e3e 0x116c032408b88de 0x12ac256891e80cb) (w 0x95420880d28137 0x482041c083082a 0x9142cc409d813a 0x2260448af28147)) (q (w 0xda2052c1f30009 0x2a6204838905ce 0x1f0403ac2f100e9 0x2bcc0458588815b) (w 0x1c7c04480ad0d4e 0x28a045c73101ba 0x9cc41d808f0142 0xa8404587c10c32)))) (q (q (q (w 0x36438f87310546 0x8a44bf408b8a46 0x9ec14f81508147 0x70c2e984b4815b) (w 0x124c053834d008a 0x61445d8081092a 0x127448340458786 0x1664187863b0103)) (q (w 0x222450c80e1008a 0x47c2d585ad0c3a 0x2be5798057066a 0x23d404780a30d11) (w 0x40c31185a1023a 0x11454c8599061e 0xec15f8a8f1526 0x27c40028589015e))) (q (q (w 0x2bcc19a80750f76 0x46402b87ad0f82 0x1c7c04585230112 0xec422b8184808b) (w 0x9cc112859880eb 0x226c56584b70442 0x752057c4a3157e 0x115c239848b0952)) (q (w 0x1cc3cc83430a56 0x1a242848401084a 0x23c05080930b32 0x1f0438a8273015a) (w 0x1c7c02280af0e62 0x11629180890116 0xbaa045c34d08f1 0x2be39780ad85e2)))))) (q (q (q (q (w 0xeac4c082150819 0x17f430e888907da 0x133439185ab0b5a 0x141c0e740b38e4e) (w 0x278c01d80e1151e 0x160c55080b30242 0x298c38d85590e5e 0x230c02b808b0b32)) (q (w 0x2ee0028ac501b2 0x26d2040c0810755 0x16844198375043e 0x204311862106ae) (w 0x11042c18aa1099a 0x298c38d87270d9a 0x15c06c808b0b32 0x2bc05d811b000a))) (q (q (w 0x22e2ac8ac50e5e 0x9ea05dc2f10e5d 0x23c053812b1356 0x614464824108de) (w 0x2b141e180bb05d6 0x148c022871f0116 0x2cc55040a78112 0x1c6c2ac811d0b06)) (q (w 0x202059c05714c6 0x16ac30e80050b06 0x2a3c5964081958a 0xec07080050146) (w 0x291c040811f0be6 0x298c05780b3011e 0x1c6c04580a70b32 0x2243978ac500ae)))) (q (q (q (w 0x46438f8523008a 0x128a02bc0450aba 0x22425b8479069a 0x36402b85230e3e) (w 0x13442b781568103 0x1cbc390871d0aea 0x298c03e408b8b32 0x114422983b5068e)) (q (w 0x17e203ec0a108de 0x298c0cc83cf04c2 0x180c41c8341149a 0x36c00385cd0076) (w 0x4ac348812503ea 0x2840458ac500fa 0x11406c80810b32 0x1b34291871f0882))) (q (w 0x1be404487270e5e 0x4aa003c057054a 0x1c152827b0662 0x15c29184b70946) (w 0x3ec0890e3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128655813328993),(1,2039994),(2,174),(3,614076294787371679834068738075),(4,1544765462205054998),(5,12215115830),(6,102816619053134),(7,1761313),(8,128649974784033),(9,995415378846400626),(11,16174686381),(13,562165912425303196434723922727003249827874),(14,136904701427881),(15,106113476567191),(17,1117021912754765944),(19,1794255),(21,102816619135090),(22,9150666053678626431090),(23,106696226521751309313826838),(24,1917109),(25,86446866914381592246091807),(26,581888338956221946707763789855),(27,129205166882958),(28,101716906524814),(30,68613440133636077340803186),(32,9003029041347177382002),(33,15503532199),(34,74960485203569018073776159),(35,1058448729051570290),(36,864778000343646241),(37,16926990841650492131713038),(39,1080993117883457695),(40,129208052883629),(41,1008908581716754465),(42,309519165923789312967666040849),(43,74960485203601453666795551),(44,123707273224246),(45,12214255649),(46,11476983951),(47,9150449855604658192552),(48,8265127749902600339612),(49,1035927981665894568),(50,74962256307231708298010739),(51,8892366574258851537069),(52,14228750536),(53,6774919088358833793343727323439168),(54,8671005642625088069777),(55,37222278560234260733345524105107112080),(56,614091105937190557177334915186),(57,119311441690777),(58,7139990078500473355283763900833824),(59,131953946189936),(60,12550791327),(61,8855274878243026100282),(62,5030569953957808801720609045471254),(63,74961887160650264221007992),(65,1010265462141227400649450840096),(66,547234484875516184432147161114),(67,15772434651),(68,1892538),(69,41210611658978166510926605259190493216),(72,846820507706706249576388157522),(74,13892722831),(77,1657386792058101839),(78,10551785325735635435527),(79,869297544567799922),(82,96768432914471),(84,2454451365810391832186183173267483),(86,1035951072081272953),(90,842273747042017394),(91,1581239),(92,1294366),(95,12081004712),(96,136903762043084),(98,11879653521),(99,123159932985440),(102,1008911880251473953),(107,75263159303789047847223432),(111,4543799551110257259754182165364767),(112,12483428368),(114,972895731307823218),(117,1925346),(123,16174629009),(127,1523813),(128,8265105228602035347534),(130,12550651934),(139,8264825971336050040848),(150,102816552271987),(156,864778000075456545),(165,1121520566727778418),(166,14429937823),(170,1080993118688862322),(172,96217939026073),(180,102816485294234),(181,9150598470542459920441),(185,8671005642625155195053),(186,36573843362474465589395478),(187,15704719384),(188,1040455770481967273),(189,34156139369260888915304480),(190,534854176828936409132123234440),(195,55497419007054343473973257905663180870),(198,1491059),(200,1117015867252506713),(210,113643491678320666228826199),(211,1116995523670302840),(215,128655746375744),(218,542281209981927381692559122446),(221,15705161806),(223,7969808679346279465096),(224,8265006138966416293949),(227,131957167767739),(229,534854781291855223646099546248),(232,71282305685716634040921000708099268631),(235,1117024664487215287),(238,117270269065098162682298440),(239,12617998493),(241,14429650968),(244,1085495068377850032),(248,871582331471153756995930783776),(250,299607786041985620508739362830),(251,1187983),(252,990912328974418034),(256,12987052816778589241376),(257,129205234262170),(258,106114953126063),(267,224852409729030),(275,72844680538322124993282214),(276,100617462112370),(277,102816485367922),(278,102816619585650),(280,34155991682703462462791694),(281,1053968770467029063),(282,6899906535768945041562),(283,1121499123901980838),(284,986394433816969373),(285,8375664084311025746090),(286,106115557187752),(287,1117016967100424306),(289,1080990919330308294),(290,986406526230118514),(291,12550660246),(292,8892317028064202793105),(296,45640528773177699329105946),(300,1008911880251703329),(301,132503232192687),(302,1917111),(307,4422040710329475402731867395538966),(310,123617129618052973334986786),(311,1751930493898842135),(312,1080982120619196528),(314,128655746875456),(317,19647258430245742634549270),(322,127005942538418),(327,8154429267762761384050),(334,26297162157928485549760538),(338,9150449853955188408377),(339,128655343878160),(348,12617998490),(350,102816418226335),(353,195611150781955346336275677201),(362,131956429291706),(366,120408268603551),(367,41210611604507597074156980532410581022),(373,15033909344),(377,986406527706718322),(384,1121524412870746278),(387,103916399558813),(389,66800678634040638034854036),(400,129207784661199),(403,37783101264002722077868049),(404,8338910223695779127410),(407,13893189830),(410,13825949774),(412,39881586512057762335782982190780121114),(413,1302671),(425,1277980),(433,102815948292238),(434,126457730261174),(443,1085494518957351078),(456,36574286156395326617550880),(458,1121523315238363340),(461,1117019166056308833),(471,1080987069898670224),(472,12987016787981905813536),(473,1080987070167130256),(478,8633940996796946661425),(480,120410819158130),(481,120410953375858),(483,963870386419859479),(489,8486475169637500330190),(519,12618117929805699014681),(522,12987052816778052313120),(536,1062978720179241074),(539,103367622153040725921095702),(549,127006882013353),(551,129208120270962),(557,15705333875),(559,119857237205085),(560,123159933321309),(561,134705409581170),(562,124808731189362),(572,986406529451376754),(573,8486470663288825045145),(574,15436898419),(588,1058472368484507807),(591,129204361674911),(593,15705358563),(594,1121520566459342962),(602,986407080079966322),(603,8338914727845095194738),(609,1017933926738862194),(617,130307833176253),(619,10551929453568162258958),(626,1441947),(630,846779546565165170),(639,1040418382992457758),(641,131957302050988),(643,131957301805228),(644,986407080079573106),(651,128655343976476),(654,968374537346556018),(657,1523827),(658,12483493912),(660,102265185525790),(661,990912328974811250),(665,842273747041992818),(666,100949475365906288218857546),(672,102815948218510),(674,931005871798895159290219675704),(677,1785971),(680,1917043),(696,34155733468823776722993184),(710,8265127745504016564378),(716,1753174),(718,3023169),(720,3547423),(721,12214255646),(724,3383583),(730,129204428857489),(731,15704965174),(740,3547447),(747,3547457),(749,16175161499),(765,3383639),(766,3449175),(772,4612122915974116999197),(780,12483739702),(781,1116998272919207993),(782,3449191),(783,1400676665629884454),(786,8597218666330316988586),(793,24181431311140196295327758),(797,13208413754460270772294),(798,14631223350),(805,542278793642921171429886263318),(810,7600923336367873310753),(835,1117015867252736089),(843,1053965470992179231),(868,129205167079578),(877,1040428282691272873),(880,1008911880251637793),(881,127558852821175),(884,864795044317855900),(885,864795044317896860),(910,9150593984536695742522),(911,1786042),(942,15436873824),(951,945838393240854617),(952,1053962167894270027),(960,15436824678),(961,1917146),(962,16107913328),(984,8671005645374336917646),(995,12322934001327489499206),(998,3383655),(1002,1085494515534741673),(1005,3449209),(1014,127243907148985244444270679),(1015,118211594469399),(1018,1058466873409683663),(1025,1035945575932575886),(1034,11806208973588706598929),(1037,129758144102575),(1039,129205166981262),(1041,851266649557827642),(1045,3514721),(1048,3481935),(1055,103366957998188231465033759),(1056,26599578080272879938953242),(1062,9150593984536427307062),(1066,1917083),(1070,1589806406616612896),(1078,12323339334091253866566),(1080,24181431311140196295327761),(1083,14832607381),(1084,1008911880251736097),(1092,3481969),(1096,120406858686539),(1099,1116998273120780461),(1101,1917106),(1108,12617969311018801094687),(1109,12953460905),(1110,129207784259739),(1111,15772434587),(1112,15772434575),(1113,1080987069696835665),(1116,96218677321870),(1117,1035946125889749142),(1121,1058469622188712090),(1122,13960339611),(1128,120410617782426),(1132,1008893188419584033),(1135,869297544030929050),(1136,123705729695889),(1137,119311374598343),(1142,1058466322915647686),(1150,26296202859679909463449614),(1159,1013413832088191132),(1167,13577312604388730871887),(1174,1058470167984726170),(1179,846779546095444138),(1180,129758144315579),(1190,10551929453568162258970),(1196,8560329705974331457736),(1200,1080977166776803345),(1201,101716571013289),(1202,29319845722928921377816598),(1203,1058466873409683661),(1205,1121523315976626377),(1208,120410617757883),(1223,129207382007965),(1225,827043686533867342118183862342),(1234,29319845686869884500394006),(1238,299615645461932312131952443417),(1240,9150666030035837517881),(1249,1121523315976298665),(1251,14631026718),(1253,12483543070),(1256,11812552846),(1257,1058472916629209118),(1258,255044967790932805512935505942),(1259,109412682432649),(1264,123157852938333),(1267,1035941172315086919),(1271,11409670193),(1272,1117019159747502185),(1274,129208053096635),(1276,16644915320),(1279,9150639029324163661929),(1282,8634098664021563957402),(1285,8855301933380122583070),(1289,124806650757288),(1292,13577312602188029632529),(1306,1040437628540108969),(1319,299615645461932311582196629529),(1321,15705309280),(1323,15034171488),(1326,113811198918822),(1329,1035941176475836487),(1331,15237519564973598654478),(1337,12886425664),(1342,15436562534),(1347,14631305280),(1349,3288653839),(1358,11812552870),(1360,16107651184),(1362,15772115115),(1367,16108044400),(1369,9150512907648506642489),(1371,8265123235304366096417),(1374,128656686399566),(1379,12483125306),(1380,1523819),(1383,15704768542),(1386,14630912016),(1389,4543769840547211261093262703976465),(1392,12550774955),(1396,1532075),(1398,15503646887),(1399,131957100331120),(1400,12986944727088460570656),(1401,1917114),(1403,16644522104),(1412,1932097572630626336),(1418,11812552859),(1419,1695887),(1431,128657894359136),(1432,12618117929806504124441),(1433,11806974655895244832800),(1437,869297543829495962),(1441,12987016787981637378080),(1445,113813212414094),(1446,12282306727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x182429584730d21 0x109403987210686 0x24c284866f0802 0x12dc251807d011e) (w 0x1c7c02285230112 0x1f602b82a50df2 0x15bc3ed85830a89 0x2844a6827b0b56)) (q (w 0x1c03e85990116 0x15c02286f9054a 0x1e022855d0112 0x994114819b017d) (w 0x1c539404584c6 0x1c0a1875c800f 0x263c57940578112 0x15c291804908de))) (q (q (w 0x1e00381190e3e 0x18a4315801b0fd9 0x1c53940578812 0x1ee03d871a800f) (w 0x1201fc03f0139 0x4597407d85e6 0x4600887908003 0xd4a000c5670001)) (q (w 0x7e08c8245003e 0xcdc4f385710ed9 0xc0c8864b004e 0x1eec06c80890b32) (w 0x36400f85990142 0x3742ae85630e3e 0x7e05b82eb0c32 0x259c31084571611)))) (q (q (q (w 0x149418680730972 0x24c28483ff0ede 0xc57b83c3011e 0x23b404287f480e7) (w 0x18ec03a830d066a 0x16ac2d4861d0c0e 0x27c457b8073023a 0xf0c24e8a7d1542)) (q (w 0xc04480b7096e 0x10dc01383348103 0x16640018a7d15ee 0x25342d585fd0112) (w 0x1c7c04085990142 0x7c30c80890eba 0x405b85630aba 0x2061a38802803f))) (q (q (w 0xc57b4085809a 0x152413685ea8117 0x20c431a81d91326 0x17ec287896506b2) (w 0x15c1c4891f0bfe 0x1024531833507da 0x27c404280ff14fa 0x22c550878b0dae)) (q (w 0x284273811900a6 0x2dc02d800f0b32 0x2243ae80890006 0x15a42ae8053800a) (w 0x1614000801f0ac6 0x12dc24e80728003 0x2842cc85230e3e 0x15e013871e803f))))) (q (q (q (q (w 0x1c8405b801f0df1 0x224393872b099a 0x7e00080030e5e 0x222425d8a8b0a1d) (w 0x183424e81b50f9a 0x1d425b83c30c0e 0x1c6c39080b70e3e 0x22439384cd00ae)) (q (w 0x1ce00080030e5e 0x1cc2cc871d13a9 0x1c6c03d801f0a46 0x1c9c395872100ae) (w 0x2bcc00080030112 0x134040871e803f 0x504327800f0112 0x7c00280010e42))) (q (q (w 0x15ac2218052809b 0x18d448f8535034a 0x17ec4b288891062 0x1ec21b830f0bfe) (w 0x1cac266804d0e36 0x1c7439780890e4e 0x3c2cc80a10006 0x7c29180b70df2)) (q (w 0x161457980010e42 0x26c0c340018b0e 0x100c1c483b1061e 0x22bc496401f880e) (w 0x14e24c8004809b 0x272a039c2dd0009 0xf0c23d40758002 0x15ac36b801a80f7)))) (q (q (q (w 0x8040bd83910c0e 0x149403d85990812 0x11041c484cd149e 0x1c7c57b8aa114fa) (w 0x1d42918057066a 0x13200dc5810eba 0x1d4291801b089e 0x2dc2d18af30b0a)) (q (w 0x26b4292401b8002 0x382026ca7d15ee 0x59c550804d0726 0x13600d807502c6) (w 0x16642478097005d 0x12dc20b827712c2 0x2bdc29280e10642 0x113c0b181670e3e))) (q (q (w 0x6c05b804d13a6 0xbac2c080010a46 0x12000c58515e6 0x824002401b83de) (w 0x13624f8004805f 0x1203dc8b90009 0x1b6c0024081840a 0x22649b8004810b)) (q (w 0x12045c9630009 0x8ec00240939036 0x26e1248004812f 0x1204ec5b50009) (w 0x189400240a39386 0x2be15e8004814f 0x12059c7d50009 0x297400240bb844e)))))) (q (q (q (q (q (w 0x30e12d8004817b 0x12064c1790009 0x1fc002407980f2 0x32e0d3800480ff) (w 0x12067c1590009 0xf4002406780ce 0x3463d88004807b 0x12069c1730009)) (q (w 0x13c00240db8382 0x37651a8004809f 0x12022c0450009 0x3c2cc400580da) (w 0x4097807280db 0x1862000c71f00ea 0x62c38001016e 0x403ac0071395))) (q (q (w 0x384126805281c3 0x113c07540e18006 0x2fa070c52301c2 0x3540df88970362) (w 0x3860708af281c7 0x39e18c8b4b0729 0x33e06680cf0d4d 0x1db4332877110e1)) (q (w 0x1c29440eb8d8e 0x38400540f38002 0x3ee00082d481c3 0xe000800300e9) (w 0x1d6000804f04e9 0x1ca2078c0f111c1 0x3f6001804f158e 0xef450c859d1029)))) (q (q (q (w 0xa9c55e851713fe 0x3fe02b80010ace 0x3f2081c15f00e5 0x40c078807501fe) (w 0x1d607d8003009e 0xc03a804f15dd 0x13e38f80fb0afe 0x13c0798ac909fd)) (q (w 0x192000c001000e 0x3840278aed009a 0xb457940078002 0x4070804f000e) (w 0xa000c0fb0afe 0x2b457b400381c2 0x1e00085830006 0x402b807115e5))) (q (q (w 0x15f429180070006 0xe14d80018002 0x1dd2003c3650001 0x9c436089b1006a) (w 0xb600082db0e1e 0x41201ac9f50001 0x8e4000404d826e 0x1360268000809f)) (q (w 0x202bc12d0001 0x2a9400040658456 0x1d607a800080e3 0x2056c0ed0001) (w 0xaa400040e181de 0x3a6074800081db 0x2077c2af0001 0x8b400040f18562))))) (q (q (q (q (w 0x3d6570800081e7 0x207dcae90001 0xc41140fd859e 0x3fe49c80008007) (w 0x2081c9710001 0x237c00040898112 0x42640f8000820b 0x2085c3630001)) (q (w 0x13b4000410d846a 0x44611e8000821f 0x204bc0970001 0x91c00041138a82) (w 0x4660ef8000822b 0x208dc5330001 0x1b2400041238406 0x2be0578000824b))) (q (q (w 0x2093c3070001 0x1dc00041299676 0x4ae599800080ef 0x2006c00d0001) (w 0x2ec000412d846e 0x4c64f080008177 0x2023c0470001 0x1e4000409f813e)) (q (w 0x4ce0e3800080f3 0x209ac3010001 0x8c00041378652 0x1fe03f80008047) (w 0x209dc1690001 0x19c00040cb8196 0x4f615c800080cf 0x209fc14d0001)))) (q (q (q (w 0xf4000414182aa 0x2d605a8000807b 0x2068c0d10001 0x36c0004037806e) (w 0xce019800081b7 0x2015c02b0001 0x1ec05f400184e2 0x42e09d810b00f7)) (q (w 0x21020a1c0350aa1 0x27e411984090152 0x2abc52981bb159e 0x292054c5990b6e) (w 0xcac06b40a58076 0x3f408384b5017e 0x21dc03080c100d2 0x9140fc88d10156))) (q (q (w 0x52c03a83c301de 0xd425184c3047e 0x95a030c0fb0286 0x168405084d7014a) (w 0x6bc00140a58b92 0xacc0ff86eb05c6 0xe11085d7014a 0x180c3e3889107dd)) (q (w 0x28407780030bea 0x20c4436844c8007 0x26942d683b508ae 0xc06c894d053a) (w 0x8cc1c480a10b02 0x294c0dd8acf1136 0x166405485b7155e 0xd407d802700c2))))))) (q (q (q (q (q (q (w 0x13c2ac88d88007 0x1564067404f8022 0x13c024825901f2 0xd4008814301f6) (w 0xe01a825d0006 0x461448b4d0259 0x1b143d5883f0ed5 0x1664048884d0812)) (q (w 0x16dc26b8ace809f 0x19ea030c6030b42 0x2cc4027832d01c6 0xb7c0308519020e) (w 0x134c03484810b0a 0xed41e0845703d2 0x1664058810308a6 0xec003807d004a))) (q (q (w 0x29c0d9807f0566 0x2a7458a808913a2 0x226c03280c3017e 0x19c07d80350286) (w 0x26c370404f8006 0x13c2c2825910f2 0x15f4001404f8006 0x11f40434003809e)) (q (w 0x97403a80710236 0x4a41a940038006 0x19e001854a809f 0x1e0a016c02d0e85) (w 0x7c2043c0710006 0x12ec310809d1056 0x133454e849d032e 0x1e0c3c287810266)))) (q (q (q (w 0xc094808108be 0x21c09d807f000e 0x13c2c440818b12 0x295c0438081009a) (w 0x3b444d404d8006 0x284c4558b14809f 0x22bc038809f00a2 0x1e0c033804d0b12)) (q (w 0x299c303404d8006 0x111401b848d0076 0x1461c480d9088e 0x18cc45d844304a1) (w 0xdc092803b08ca 0x21e01080d08103 0x1db41c480510102 0x14600081330f16))) (q (q (w 0xacc19381f715a9 0x21c00080370246 0x152c2c08a8700a2 0x60268003000e) (w 0x7e3af801f1685 0x1db41d884430a69 0x1e143c0801f0ab6 0x16a444488310c0e)) (q (w 0x42cc80330b5a 0x139c00380030c7a 0x36401d80368003 0x1e0a00fc11d0242) (w 0x600189c70002 0x160455b855b0199 0x295c000804d0006 0x77424540018006))))) (q (q (q (q (w 0x105457881d104de 0x17542d4882b003e 0x1d24139812b0b9a 0x1e2c3d2876d0f82) (w 0x85a026c7150dae 0x7c01f80830132 0x17342ea85a91056 0x1dfc39c82730256)) (q (w 0x1c0c3af87890da2 0x16144e3804d0ab6 0x295c0018001000e 0xfe00080030afa) (w 0x161401f80f70dc1 0xc3c1800100e2 0xe6c00180c68003 0x162201fc0010006))) (q (q (w 0x1c401f811b0bb6 0x412e8001016e 0x13604a8112807f 0x17405f827f0259) (w 0x27ba028c01101ea 0x17608f82e30076 0x16842ad86b70e72 0x11841d886130bae)) (q (w 0x2d401580d90566 0x2dc0388125021e 0x15f403b80f3001a 0xfc03380030f06) (w 0x156c01540818002 0x19c00180810efa 0x3a401e40818002 0x2040078879026e)))) (q (q (q (w 0x2dc01f801100ce 0x2ba000c0030002 0xe00080530062 0xf612e833b006d) (w 0x407080030002 0x11ac1e084508003 0x1bac0c480628007 0x94229846f121e)) (q (w 0x3c409d85870216 0x18e418806a807f 0x407d803f0279 0x11f42c18132807f) (w 0x1ae2c3800080cf 0x1e0a040c03f0a95 0x2260388083807e 0x29400f87ef0b31))) (q (q (w 0x133425d86230b42 0x271c54e81970f02 0x24c2838305063a 0x34c3748059000e) (w 0x1274077822100fe 0x4cc2c3802d08ca 0x404480f1007e 0xf4c24d401f8102)) (q (w 0x22ec055842502e2 0x18c55940138026 0xcc47e81f50b5a 0x3140098599138e) (w 0x1bac05f80bd00b2 0x161c00f81e10036 0xdc01d813308ca 0x4ec03f803f0002)))))) (q (q (q (q (q (w 0x3bc15980f10442 0xfc3c180810112 0x2009c0010b06 0x6cc54e401b80ce) (w 0x31405f401f8372 0x1d40094005800a 0x4e0438012805b 0x4e009802d0f05)) (q (w 0x8c2016c61f04ad 0x1432a8ad5061e 0xb40cb8a9d03fe 0x1b43c08785099a) (w 0x16110807100b6 0x160c00280a1138d 0xec458849d0b0e 0xdc092813b000e))) (q (q (w 0x16c03680010046 0x1601a80710026 0x142c380e90091 0x1600980010036) (w 0x1404140078aa2 0x12405687828037 0x14003801b00d6 0x16000857f0026)) (q (w 0x103a003c08f0229 0x8cc0bb82210012 0x5ac003889b13f2 0xd4005807302ca) (w 0x4fc2cc8001004e 0x14c0024007800a 0x140038782800b 0x1e092889a800b)))) (q (q (q (w 0x16000857f0009 0xdc08d847d1161 0x2fa004c071000a 0x43c272851d03c2) (w 0x22bc23e804700e2 0x172005c0050012 0x18ec31185d70b42 0x156c18787390f12)) (q (w 0x2dc2cc89c70f02 0xac08782b3001a 0x1e2413c8266801b 0x114047855b0e72) (w 0x2c0f081e3012e 0xacc015800d09ca 0x3a4087857f0092 0xd4457849d08fa))) (q (q (w 0x1400080b700ee 0x160c00480d900e2 0x6002825d0002 0x384000803d0009) (w 0x12c0bb40018002 0xc2c30d8acf0b6e 0x11b404680b1092a 0x1624001847908a6)) (q (w 0x1940a082210f06 0x41444b803b000e 0x4085802501fa 0xe02b80fb01de) (w 0x3240128a050f05 0x1940a08003017e 0x3ec02b810b000e 0x37408840038002))))) (q (q (q (q (w 0x4e447181ca800b 0x7c05e80c50896 0x2fc02180850116 0x3c002804901fa) (w 0x1940778003025e 0x400380fb00ae 0x194456d87388007 0x5d2002c7410e92)) (q (w 0x132c30d83c70d0e 0xed443b81e900de 0x114c2c685990162 0x1e0c02f807d08aa) (w 0x3f421880f7004a 0x2fc06180cb03ca 0x2cc077813b0216 0x15c2c2858301f6))) (q (q (w 0x13c001c0010006 0x1d42a5400780e2 0x215400140098006 0x2e00480010282) (w 0x36000844f1159 0x3e00180071629 0x3c00b8031017d 0x4005800d0166)) (q (w 0xe00180070012 0x162428388c30a95 0x3bc0f0802501fe 0x42403880b7153a) (w 0xc57681d708b6 0x116c08480210002 0x400181d715da 0x1c227825c800f)))) (q (q (q (w 0x1e000800303ae 0x5c142809706ed 0x2bb407d8a9d0176 0xe0008003000e) (w 0x1afc35b80550c91 0x1b043638a0b0d72 0x13404a807a800f 0x304147836a8013)) (q (w 0x22c231855511c6 0x140c051801d09be 0x9407780fd024e 0x15fc0fb83af0032) (w 0x408580f1162e 0x1a4232896a8017 0x30400080e507f2 0xc5c2528068801b))) (q (q (w 0xa3c1b5800d0982 0xb0c08b400d8002 0x2b3c45483c70202 0x90c2a9806101aa) (w 0x16dc18d8959002a 0x40c2c683b5060a 0x1e0c2cc8221140a 0x2a740cb800d0162)) (q (w 0xb64375818903ca 0x641d7800b0302 0x15fc58b81f7004a 0x3c40a080030b02) (w 0x3ec085803b01de 0x13a005c18d0002 0x2c000818d0282 0x3e010807a801b)))))))) (q (q (q (q (w 0x39a009c0fd0231 0x36c06f40158042 0x153c0be83c7134a 0x13044eb80410a9a) (w 0x1c19783810766 0x1d401488c50262 0x4c0c08015017a 0x15fc004800f0312)) (q (w 0x6340a080030b02 0x3400580d90002 0x1234162885c8013 0x1c19c80eb000a) (w 0xbc45980750262 0x3c58a80d903fe 0x16042bf80e906a6 0x2c00081410006))) (q (q (w 0x160c68009001a 0x15fc00286970171 0x6340a080030b02 0x6340a080310002) (w 0x16001857d0002 0x494091810d0dd5 0x4d43714007816e 0x4454e800708b6)) (q (w 0x9fc01c80510236 0x40018aed025a 0x9fc01c8021000a 0x145768003025a) (w 0x790002 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h23 h59 h61 h69 h95 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1197,Z2223,Z3722⟩,⟨Z460,Z1425,(R Z2381 u126 126),Z3935⟩,⟨Z705,(R u34 Z1723 34),Z2783,Z4039⟩,⟨Z827,Z2011,(R u128 (R u127 Z3297 127) 128),Z4127⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1235,Z2254,Z3791⟩,⟨Z531,(R u61 Z1457 61),Z2525,Z3957⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z2948,Z4056⟩,⟨Z961,Z2046,Z3339,Z4149⟩⟩,⟨⟨(R (R Z321 u5 5) u23 23),(R u82 Z1325 82),Z2276,Z3875⟩,⟨Z599,Z1513,Z2636,Z3977⟩,⟨Z786,(R u69 Z1882 69),Z3085,Z4074⟩,⟨Z1021,Z2096,Z3572,(R Z4167 u126 126)⟩⟩,⟨⟨Z386,(R (R Z1389 u95 95) u123 123),Z2339,Z3915⟩,⟨Z630,(R (R Z1629 u31 31) u64 64),Z2696,(R Z4022 u23 23)⟩,⟨Z808,(R u98 Z1942 98),(R u63 (R u61 Z3136 61) 63),Z4105⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3639,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,Z2229,Z3759⟩,⟨Z498,Z1429,(R (R Z2456 u47 47) u64 64),(R Z3939 u126 126)⟩,⟨Z714,(R u98 Z1739 98),Z2859,Z4043⟩,⟨(R u82 Z906 82),Z2019,(R u128 (R Z3316 u126 126) 128),Z4131⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1265,Z2258,Z3826⟩,⟨Z557,Z1490,(R u34 (R u18 Z2551 18) 34),(R Z3963 u23 23)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨(R (R Z969 u67 67) u81 81),Z2055,Z3460,Z4153⟩⟩,⟨⟨Z334,(R u82 Z1332 82),Z2307,Z3897⟩,⟨Z607,Z1528,(R (R Z2646 u119 119) u123 123),(R Z3981 u23 23)⟩,⟨Z790,(R u69 Z1893 69),(R (R Z3096 u59 59) u64 64),(R Z4078 u126 126)⟩,⟨(R u69 Z1057 69),(R (R Z2115 u73 73) u97 97),Z3579,(R u69 Z1057 69)⟩⟩,⟨⟨Z398,Z1394,Z2345,Z3919⟩,⟨(R u69 Z652 69),(R u128 Z1645 128),Z2733,(R Z4026 u23 23)⟩,⟨Z812,(R u98 Z1950 98),(R u63 (R u61 Z3140 61) 63),Z4111⟩,⟨Z1126,(R Z2192 u47 47),Z3665,Z1126⟩⟩⟩,⟨⟨⟨Z185,Z1215,Z2235,Z3763⟩,⟨Z513,Z1437,(R u128 Z2473 128),Z3945⟩,⟨Z719,Z1769,Z2897,Z4047⟩,⟨(R u82 Z912 82),Z2028,Z3323,Z4136⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1285 u73 73) u81 81),Z2266,Z3831⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3967⟩,⟨Z778,(R u98 Z1839 98),Z2994,(R Z4064 u126 126)⟩,⟨(R u82 Z998 82),Z2062,Z3467,Z4159⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3903⟩,⟨Z614,Z1538,Z2654,Z3997⟩,⟨Z794,Z1905,(R u128 Z3114 128),Z4085⟩,⟨(R u69 Z1065 69),(R u34 Z2125 34),Z3616,(R u69 Z1065 69)⟩⟩,⟨⟨Z402,Z1400,Z2362,Z3925⟩,⟨(R u69 Z659 69),(R u128 Z1651 128),(R (R Z2750 u119 119) u125 125),(R Z4030 u23 23)⟩,⟨Z816,(R (R Z1982 u47 47) u55 55),(R u61 Z3185 61),Z4115⟩,⟨Z1167,Z2198,Z3684,Z1167⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1222,Z2243,Z3773⟩,⟨Z524,Z1444,(R u128 Z2481 128),Z3951⟩,⟨Z724,Z1789,(R Z2908 u119 119),Z4051⟩,⟨Z937,Z2041,Z3328,(R Z4140 u126 126)⟩⟩,⟨⟨Z293,Z1311,Z2270,Z3861⟩,⟨Z590,Z1503,(R (R Z2615 u55 55) u59 59),Z3972⟩,⟨Z782,Z1866,(R Z3013 u126 126),Z4069⟩,⟨(R u82 Z1008 82),Z2076,Z3496,Z4163⟩⟩,⟨⟨Z353,Z1369,Z2330,Z3909⟩,⟨Z618,(R Z1552 u126 126),Z2679,(R Z4017 u23 23)⟩,⟨Z804,(R u34 Z1922 34),(R u63 (R u61 Z3126 61) 63),Z4099⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3620,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1413,(R Z2376 u126 126),Z3930⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2755,Z4034⟩,⟨Z820,(R Z2006 u111 111),Z3197,Z4122⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3706,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1200,Z2224,Z3724⟩,⟨Z471,Z1426,Z2435,Z3936⟩,⟨Z707,(R u34 (R Z1729 u2 2) 34),(R Z2801 u126 126),Z4040⟩,⟨(R u18 (R u1 Z838 1) 18),Z2013,(R u128 (R u127 Z3298 127) 128),Z4128⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1241,Z2255,Z3792⟩,⟨Z544,(R u61 Z1466 61),(R (R Z2537 u81 81) u97 97),Z3958⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),Z2958,Z4057⟩,⟨(R (R Z964 u67 67) u81 81),Z2047,Z3388,Z4150⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1328 82),(R u61 Z2284 61),Z3881⟩,⟨Z601,Z1514,(R (R Z2641 u119 119) u123 123),Z3978⟩,⟨Z787,Z1886,(R (R Z3092 u59 59) u64 64),Z4075⟩,⟨Z1051,Z2102,Z3575,Z1051⟩⟩,⟨⟨Z391,(R (R Z1390 u95 95) u123 123),Z2341,Z3916⟩,⟨(R u69 Z646 69),(R (R Z1630 u31 31) u64 64),Z2697,(R Z4023 u23 23)⟩,⟨Z809,(R u98 Z1943 98),(R u63 (R u61 Z3137 61) 63),Z4107⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3641,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z146,Z1212,Z2230,Z3760⟩,⟨(R (R Z509 u66 66) u73 73),Z1430,(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z715,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2880 u55 55) u64 64),Z4044⟩,⟨(R u82 Z907 82),Z2020,Z3317,(R Z4132 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1268,Z2259,Z3828⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z4061⟩,⟨(R u18 Z982 18),Z2056,Z3463,Z4156⟩⟩,⟨⟨Z335,Z1337,Z2309,(R Z3900 u23 23)⟩,⟨Z611,Z1529,Z2647,Z3983⟩,⟨Z791,(R u69 Z1894 69),(R u128 Z3108 128),Z4079⟩,⟨Z1058,(R (R Z2116 u73 73) u97 97),Z3613,Z1058⟩⟩,⟨⟨Z399,Z1395,Z2356,(R Z3922 u23 23)⟩,⟨(R u69 Z653 69),(R u128 Z1647 128),Z2745,(R Z4027 u23 23)⟩,⟨Z813,Z1955,(R u61 Z3182 61),Z4112⟩,⟨Z1156,(R (R Z2193 u47 47) u59 59),Z3670,Z1156⟩⟩⟩,⟨⟨⟨Z187,Z1216,Z2239,Z3764⟩,⟨Z518,Z1439,(R u128 Z2475 128),Z3946⟩,⟨Z720,Z1777,(R u128 Z2900 128),Z4048⟩,⟨(R u82 Z914 82),Z2031,Z3324,Z4137⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1286 u73 73) u81 81),Z2267,Z3854⟩,⟨Z565,Z1500,(R u98 (R u82 Z2586 82) 98),Z3969⟩,⟨Z779,(R u98 Z1840 98),Z2995,Z4065⟩,⟨(R u82 Z999 82),Z2063,Z3488,Z4160⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3904⟩,⟨Z615,Z1540,Z2664,Z4007⟩,⟨Z795,(R u34 Z1906 34),(R u128 Z3115 128),Z4091⟩,⟨(R u69 Z1069 69),(R u34 Z2128 34),Z3617,(R u69 Z1069 69)⟩⟩,⟨⟨Z403,Z1401,Z2364,Z3926⟩,⟨Z660,(R u128 Z1652 128),(R Z2751 u125 125),(R Z4031 u23 23)⟩,⟨Z817,(R (R Z1983 u47 47) u55 55),(R u61 Z3186 61),Z4119⟩,⟨(R Z1176 u95 95),Z2200,Z3686,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1225,Z2250,Z3784⟩,⟨Z525,Z1447,(R Z2483 u111 111),Z3952⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),Z2912,Z4053⟩,⟨Z948,Z2042,Z3333,Z4144⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2271,Z3866⟩,⟨Z593,Z1504,(R (R Z2616 u55 55) u59 59),Z3974⟩,⟨Z783,(R Z1877 u5 5),(R Z3016 u126 126),Z4070⟩,⟨(R u82 Z1009 82),Z2089,Z3559,(R Z4164 u126 126)⟩⟩,⟨⟨Z380,Z1370,Z2331,Z3911⟩,⟨Z619,Z1606,Z2680,(R Z4018 u23 23)⟩,⟨Z805,(R u98 Z1932 98),(R u63 (R u61 Z3127 61) 63),(R Z4101 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),Z3632,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1421,(R Z2378 u126 126),Z3931⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),Z2767,Z4035⟩,⟨Z821,(R (R Z2008 u111 111) u119 119),(R Z3203 u64 64),(R Z4123 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3716,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1202,Z2226,Z3756⟩,⟨Z472,Z1427,Z2446,Z3937⟩,⟨Z710,(R u98 Z1735 98),(R Z2804 u126 126),Z4041⟩,⟨(R u18 (R u1 Z840 1) 18),Z2014,(R u128 (R u127 Z3299 127) 128),Z4129⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1260,Z2256,Z3799⟩,⟨Z545,Z1479,(R (R Z2538 u81 81) u97 97),Z3959⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4058⟩,⟨(R (R Z966 u67 67) u81 81),Z2052,Z3434,(R Z4151 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1329 82),(R u61 Z2286 61),Z3895⟩,⟨Z605,Z1516,(R (R Z2642 u119 119) u123 123),Z3979⟩,⟨Z788,(R u69 Z1887 69),(R (R Z3093 u59 59) u64 64),Z4076⟩,⟨(R u69 Z1052 69),(R (R Z2112 u73 73) u97 97),Z3577,(R u69 Z1052 69)⟩⟩,⟨⟨Z392,(R (R Z1392 u95 95) u123 123),Z2342,(R Z3917 u126 126)⟩,⟨Z647,(R (R Z1631 u31 31) u64 64),Z2699,(R Z4024 u23 23)⟩,⟨Z810,(R u98 Z1948 98),(R u63 (R u61 Z3138 61) 63),Z4109⟩,⟨(R u82 Z1120 82),Z2170,Z3644,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z159,Z1213,Z2231,Z3761⟩,⟨(R (R Z510 u66 66) u73 73),Z1432,(R (R Z2459 u47 47) u64 64),(R Z3943 u23 23)⟩,⟨Z716,Z1746,(R (R Z2883 u55 55) u64 64),Z4045⟩,⟨(R u82 Z909 82),Z2021,Z3318,Z4134⟩⟩,⟨⟨(R u69 Z244 69),Z1274,Z2262,Z3829⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3965⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),Z2965,Z4062⟩,⟨(R u18 Z983 18),Z2060,Z3464,(R Z4157 u126 126)⟩⟩,⟨⟨Z336,Z1341,(R (R Z2323 u111 111) u125 125),Z3901⟩,⟨Z612,Z1532,Z2652,Z3985⟩,⟨Z792,(R u69 Z1898 69),(R u128 Z3109 128),Z4081⟩,⟨(R u69 Z1063 69),Z2117,Z3614,(R u69 Z1063 69)⟩⟩,⟨⟨Z400,Z1398,Z2357,Z3923⟩,⟨Z654,(R u128 Z1648 128),(R (R Z2747 u119 119) u125 125),(R Z4028 u23 23)⟩,⟨Z814,Z1958,(R u61 Z3183 61),(R Z4113 u126 126)⟩,⟨Z1158,(R (R Z2195 u47 47) u59 59),Z3680,Z1158⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1217,Z2240,Z3765⟩,⟨Z519,Z1440,(R u128 Z2477 128),Z3947⟩,⟨Z721,Z1778,(R u128 Z2903 128),(R Z4049 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2039,Z3325,Z4138⟩⟩,⟨⟨Z287,(R (R Z1287 u73 73) u81 81),Z2268,Z3858⟩,⟨Z586,Z1501,(R u98 (R u82 Z2587 82) 98),Z3970⟩,⟨Z780,(R u98 Z1841 98),Z3001,Z4067⟩,⟨(R u82 Z1000 82),Z2064,Z3493,(R Z4161 u126 126)⟩⟩,⟨⟨Z346,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3906⟩,⟨Z616,(R Z1548 u126 126),Z2665,Z4013⟩,⟨Z796,(R u34 Z1910 34),(R Z3121 u123 123),Z4093⟩,⟨Z1076,(R u98 Z2145 98),Z3618,Z1076⟩⟩,⟨⟨Z405,Z1403,Z2368,Z3928⟩,⟨(R u69 Z664 69),(R Z1653 u95 95),(R (R Z2752 u119 119) u125 125),(R Z4032 u23 23)⟩,⟨Z818,(R (R Z1984 u47 47) u55 55),(R u61 Z3187 61),Z4120⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,Z3688,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1230,Z2252,Z3787⟩,⟨Z529,Z1453,Z2488,Z3954⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1795 u67 67) u97 97),Z2946,Z4054⟩,⟨Z950,Z2043,Z3335,Z4146⟩⟩,⟨⟨Z309,(R u82 Z1319 82),Z2272,Z3868⟩,⟨Z594,Z1510,(R (R Z2619 u55 55) u59 59),Z3975⟩,⟨Z784,Z1880,(R Z3017 u126 126),Z4072⟩,⟨(R u82 Z1011 82),Z2091,Z3560,Z4165⟩⟩,⟨⟨Z382,Z1375,Z2332,Z3913⟩,⟨Z621,Z1617,Z2681,(R Z4019 u23 23)⟩,⟨Z806,(R u98 Z1936 98),(R u63 (R u61 Z3128 61) 63),Z4103⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3635,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1423,(R Z2379 u126 126),Z3933⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2768,Z4036⟩,⟨Z822,(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3295 127) 128),Z4124⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3719,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1210,Z2228,Z3758⟩,⟨Z497,Z1428,Z2448,Z3938⟩,⟨Z713,(R u98 Z1736 98),(R Z2805 u126 126),Z4042⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,(R u128 (R u127 Z3300 127) 128),Z4130⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1262,Z2257,Z3823⟩,⟨Z548,Z1481,(R (R Z2539 u81 81) u97 97),(R Z3960 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨(R (R Z967 u67 67) u81 81),Z2053,Z3439,(R Z4152 u126 126)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1331 82),(R u61 Z2296 61),Z3896⟩,⟨Z606,Z1527,(R (R Z2645 u119 119) u123 123),(R Z3980 u126 126)⟩,⟨Z789,Z1892,(R (R Z3094 u59 59) u64 64),Z4077⟩,⟨Z1053,(R (R Z2114 u73 73) u97 97),Z3578,Z1053⟩⟩,⟨⟨Z395,(R (R Z1393 u95 95) u123 123),Z2343,Z3918⟩,⟨Z648,(R Z1632 u64 64),Z2700,(R Z4025 u23 23)⟩,⟨Z811,(R u98 Z1949 98),(R u63 (R u61 Z3139 61) 63),Z4110⟩,⟨(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3661,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z184,Z1214,Z2233,Z3762⟩,⟨Z512,Z1436,(R (R Z2460 u47 47) u64 64),Z3944⟩,⟨Z718,Z1763,(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨(R u82 Z910 82),Z2025,Z3319,Z4135⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1282 u73 73) u81 81),Z2265,Z3830⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3966⟩,⟨Z777,(R u98 Z1837 98),Z2977,Z4063⟩,⟨(R u82 Z997 82),Z2061,Z3465,Z4158⟩⟩,⟨⟨(R u69 Z340 69),Z1349,(R Z2324 u111 111),Z3902⟩,⟨Z613,Z1534,Z2653,Z3987⟩,⟨Z793,(R Z1899 u97 97),(R u128 Z3110 128),Z4083⟩,⟨Z1064,(R u34 Z2119 34),Z3615,Z1064⟩⟩,⟨⟨Z401,Z1399,Z2359,Z3924⟩,⟨(R u69 Z658 69),(R u128 Z1650 128),(R (R Z2748 u119 119) u125 125),(R Z4029 u23 23)⟩,⟨Z815,(R (R Z1979 u47 47) u55 55),(R u61 Z3184 61),Z4114⟩,⟨Z1161,(R (R Z2196 u47 47) u59 59),Z3683,Z1161⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1218,Z2242,Z3769⟩,⟨Z522,Z1442,(R u128 Z2478 128),Z3949⟩,⟨Z723,Z1780,(R u128 Z2905 128),Z4050⟩,⟨Z917,Z2040,Z3327,Z4139⟩⟩,⟨⟨Z288,(R u18 Z1305 18),Z2269,Z3860⟩,⟨Z588,Z1502,Z2594,Z3971⟩,⟨Z781,Z1852,(R Z3012 u126 126),Z4068⟩,⟨(R u82 Z1007 82),Z2068,Z3495,Z4162⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1367 u31 31) u59 59),Z2329,Z3908⟩,⟨Z617,(R Z1551 u126 126),Z2671,(R Z4015 u126 126)⟩,⟨Z797,(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63),Z4095⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3619,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1404,Z2370,Z3929⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1663 1) 34),Z2753,(R (R Z4033 u23 23) u126 126)⟩,⟨Z819,(R (R Z2005 u111 111) u119 119),Z3196,Z4121⟩,⟨(R Z1178 u119 119),Z2211,Z3703,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1234,Z2253,Z3789⟩,⟨Z530,(R u61 Z1454 61),Z2513,Z3956⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1796 u67 67) u97 97),Z2947,Z4055⟩,⟨Z952,Z2044,Z3337,Z4148⟩⟩,⟨⟨Z318,(R u82 Z1323 82),Z2274,Z3874⟩,⟨Z595,Z1512,(R (R Z2620 u55 55) u59 59),Z3976⟩,⟨Z785,Z1881,Z3071,Z4073⟩,⟨(R u82 Z1012 82),Z2093,Z3564,(R Z4166 u126 126)⟩⟩,⟨⟨Z385,Z1381,Z2333,Z3914⟩,⟨Z622,(R (R Z1628 u31 31) u64 64),Z2682,(R Z4020 u23 23)⟩,⟨Z807,(R u98 Z1937 98),(R u63 (R u61 Z3135 61) 63),Z4104⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3637,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1424,(R Z2380 u126 126),Z3934⟩,⟨Z704,(R u34 Z1720 34),Z2782,Z4038⟩,⟨Z823,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z4125⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3721,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
