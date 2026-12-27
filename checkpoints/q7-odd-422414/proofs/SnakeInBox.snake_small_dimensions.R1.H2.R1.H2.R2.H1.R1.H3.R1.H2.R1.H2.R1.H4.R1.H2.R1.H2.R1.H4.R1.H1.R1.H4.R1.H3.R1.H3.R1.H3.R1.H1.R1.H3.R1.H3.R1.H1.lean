import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2521195 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8389566517) (lf 141838208024582) (lf 141838208024582)) (node (lf 8117414157133615890572) (lf 3391869) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414162721943142426) (lf 1558296054712647754)) (node (node (lf 13624369291) (lf 3326211) (lf 13624369291) (lf 13624369291)) (node (lf 123705863954589) (lf 1425454) (lf 123705863954589) (lf 123705863954589)) (lf 1745101) (lf 139103053652125)) (node (node (lf 96217938911367) (lf 3375425) (lf 96217938911367) (lf 96217938911367)) (lf 129204361715851) (lf 14027432077) (lf 16175145161)) (node (node (lf 10671546515) (lf 3490145) (lf 10671546515) (lf 10671546515)) (lf 7583703087) (lf 132505178595533) (lf 1657386792527921200))) (node (node (node (lf 2617368583) (lf 16376463576) (lf 2617368583) (lf 2617368583)) (node (lf 87971601793174) (lf 85771570872336) (lf 87971601793174) (lf 87971601793174)) (lf 4094124061) (lf 1810525)) (node (node (lf 43433863553039) (lf 3547567) (lf 43433863553039) (lf 43433863553039)) (node (lf 19596214312) (lf 1785946) (lf 19596214312) (lf 19596214312)) (lf 113263121064070) (lf 123709823844560)) (node (node (lf 7600842263877932630150) (lf 3522881) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1941675) (lf 1504246261309063182) (lf 1630362445917470762)) (node (node (lf 50029859676187) (lf 3342697) (lf 50029859676187) (lf 50029859676187)) (lf 11879702673) (lf 123709085573265) (lf 132506990739632))) (node (node (node (lf 13355835527) (lf 1925339) (lf 13355835527) (lf 13355835527)) (node (lf 1318945) (lf 86871887822876) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 68725718605901)) (node (node (lf 81605370651179753903570950) (lf 3408159) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7046766631) (lf 2064508) (lf 7046766631) (lf 7046766631)) (lf 15638012103) (lf 1917155)) (node (node (lf 7674638256168252833928) (lf 3342661) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417102) (lf 62127843434573) (lf 68727060930667)) (node (node (lf 87421711769739) (lf 3375473) (lf 87421711769739) (lf 87421711769739)) (lf 12483715218) (lf 132506252353737) (lf 958547))) (node (node (node (lf 13422895238) (lf 1711436585662906428) (lf 13422895238) (lf 13422895238)) (node (lf 6509830173) (lf 123155906297886) (lf 6509830173) (lf 6509830173)) (lf 175925887369248) (lf 123709890928797)) (node (node (lf 113811198713999) (lf 3457327) (lf 113811198713999) (lf 113811198713999)) (lf 15772016811) (lf 58829979639883) (lf 1908841)) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (lf 96768768655502) (lf 62128917192781) (lf 16175177963)) (node (node (lf 102815008776331) (lf 3539313) (lf 102815008776331) (lf 102815008776331)) (lf 11946737814) (lf 16443482325) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 16980549845) (lf 1204359) (lf 1204359)) (node (lf 1288047087694594070) (lf 3416479) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12550758555) (lf 1558296054712647706)) (node (node (lf 13758603405) (lf 3350935) (lf 13758603405) (lf 13758603405)) (node (lf 123705863954577) (lf 131953073193006) (lf 123705863954577) (lf 123705863954577)) (lf 14228750536) (lf 1585320401323032608)) (node (node (lf 113810124955783) (lf 3408193) (lf 113810124955783) (lf 113810124955783)) (lf 1450155) (lf 15906611405) (lf 1925227)) (node (node (lf 10671546503) (lf 3514795) (lf 10671546503) (lf 10671546503)) (lf 62125695688721) (lf 123709085573321) (lf 1657386792527724592))) (node (node (node (lf 9597689991) (lf 2072811) (lf 9597689991) (lf 9597689991)) (node (lf 87971601793166) (lf 86871082516496) (lf 87971601793166) (lf 87971601793166)) (lf 8389107771) (lf 68725987057755)) (node (node (lf 25840603750411) (lf 3244303) (lf 25840603750411) (lf 25840603750411)) (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (lf 7047159881) (lf 123709823844512)) (node (node (lf 82209907429036952849072136) (lf 3178821) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1941681) (lf 114912858267791) (lf 1630362445917274154)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 16174686383) (lf 132505178595473) (lf 132506990543024))) (node (node (node (lf 13355901063) (lf 1925307) (lf 13355901063) (lf 13355901063)) (node (lf 270367) (lf 1277980) (lf 270367) (lf 270367)) (lf 12685107357) (lf 68725718605853)) (node (node (lf 87420906365067) (lf 3490079) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 15638077641) (lf 15571108038)) (node (node (lf 3422740499) (lf 3162443) (lf 3422740499) (lf 3422740499)) (lf 1360113478899384334) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 1466535) (lf 123709085524113) (lf 958515))) (node (node (node (lf 1812062219) (lf 1711436585126035516) (lf 1812062219) (lf 1812062219)) (node (lf 270353) (lf 128653464518686) (lf 270353) (lf 270353)) (lf 21475229728) (lf 123709890863261)) (node (node (lf 96217938911371) (lf 3359035) (lf 96217938911371) (lf 96217938911371)) (lf 12550758539) (lf 12175256455500821782538) (lf 197919140020264)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 96218677297294) (lf 62128917192777) (lf 16980517101)) (node (node (lf 8043492070650799079562) (lf 3252619) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1414163272303001642) (lf 1777753) (lf 679987)))) (node (node (node (node (lf 1204363) (lf 16913440980) (lf 1204363) (lf 1204363)) (node (lf 1288047087694594062) (lf 3539325) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 846779546229620890) (lf 1558296054712582170)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 123705863938193) (lf 1523770) (lf 123705863938193) (lf 123705863938193)) (lf 13893181639) (lf 1585320401054597152)) (node (node (lf 113811198697607) (lf 3473729) (lf 113811198697607) (lf 113811198697607)) (lf 1548459) (lf 14832738445) (lf 59930564976683)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (lf 7583703081) (lf 132505178595529) (lf 1657386792259289136))) (node (node (node (lf 10134610055) (lf 2072795) (lf 10134610055) (lf 10134610055)) (node (lf 87971601760398) (lf 1179664) (lf 87971601760398) (lf 87971601760398)) (lf 68723570860061) (lf 53332555816989)) (node (node (lf 25840603750407) (lf 3457297) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433767) (lf 1917034) (lf 1433767) (lf 1433767)) (lf 14027399367) (lf 123709823778976)) (node (node (lf 7674638247921714299016) (lf 3195205) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 114363102478478) (lf 1630361895557480490)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 16174686353) (lf 132506252353741) (lf 132506722107568))) (node (node (node (lf 13356032135) (lf 1794235) (lf 13356032135) (lf 13356032135)) (node (lf 6509830175) (lf 131951865233436) (lf 6509830175) (lf 6509830175)) (lf 16980091037) (lf 68725987057749)) (node (node (lf 87420906365063) (lf 3326245) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 15638012041) (lf 15571108006)) (node (node (lf 3422773267) (lf 3244363) (lf 3422773267) (lf 3422773267)) (lf 1360112928808026126) (lf 62128917192783) (lf 1639371844329750604)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (lf 1466519) (lf 132506252353681) (lf 7852417075))) (node (node (node (lf 9597722763) (lf 1139544861982818492) (lf 9597722763) (lf 9597722763)) (node (lf 794657) (lf 131951999451166) (lf 794657) (lf 794657)) (lf 178126521466952) (lf 139103322218653)) (node (node (lf 113810124955787) (lf 3391803) (lf 113810124955787) (lf 113810124955787)) (lf 102816082649227) (lf 12175328513094859710474) (lf 1974505)) (node (node (lf 14228299922) (lf 3391835) (lf 14228299922) (lf 14228299922)) (lf 1450033) (lf 62128917192721) (lf 1974385)) (node (node (lf 8117288054694580748428) (lf 3187075) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 15101272277) (lf 2007157)))) (node (node (node (node (lf 9799024774) (lf 2007273) (lf 9799024774) (lf 9799024774)) (node (lf 1288047087694561294) (lf 3383707) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1548349) (lf 1558295504352788506)) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 123156108116112) (lf 1687630) (lf 123156108116112) (lf 123156108116112)) (lf 13893165191) (lf 123709890961617)) (node (node (lf 113811198828687) (lf 3506497) (lf 113811198828687) (lf 113811198828687)) (lf 1400973) (lf 8707854109071898132620) (lf 1630362445917470794)) (node (node (lf 32437673631771) (lf 3211625) (lf 32437673631771) (lf 32437673631771)) (lf 7583703057) (lf 132506252353743) (lf 132506990739664))) (node (node (node (lf 11208351879) (lf 2072763) (lf 11208351879) (lf 11208351879)) (node (lf 87421510402190) (lf 131951059927056) (lf 87421510402190) (lf 87421510402190)) (lf 8389107765) (lf 68725718605909)) (node (node (lf 43433863667727) (lf 3359007) (lf 43433863667727) (lf 43433863667727)) (node (lf 1368199) (lf 1966192) (lf 1368199) (lf 1368199)) (lf 14564270279) (lf 123709555343520)) (node (node (lf 7674638256168252850316) (lf 3293509) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417126) (lf 1712209) (lf 1941613)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 12550824083) (lf 123709085556881) (lf 1085497268139327664))) (node (node (node (lf 4899086345) (lf 1711436585663037500) (lf 4899086345) (lf 4899086345)) (node (lf 270365) (lf 1294366) (lf 270365) (lf 270365)) (lf 21475328032) (lf 68725987057741)) (node (node (lf 113810124972175) (lf 3359023) (lf 113810124972175) (lf 113810124972175)) (lf 12550791339) (lf 1663051) (lf 15168225446)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 96768768688294) (lf 62127843434513) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 1368215) (lf 8855378520966094717072) (lf 811091))) (node (node (node (lf 10403045515) (lf 3227907) (lf 10403045515) (lf 10403045515)) (node (lf 88521357631633) (lf 138549069316126) (lf 88521357631633) (lf 88521357631633)) (lf 1745097) (lf 139103053717661)) (node (node (lf 113811198697611) (lf 3350935) (lf 113811198697611) (lf 113811198697611)) (lf 129205167055019) (lf 129207314800843) (lf 1908937)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 3288719377) (lf 123709085573325) (lf 1657386792527921232)) (node (node (lf 8117414157133615939724) (lf 3219847) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414163272302936090) (lf 15101272265) (lf 8389566549)))))
set_option maxRecDepth 65536 in
private def p2521195 : Prog := (q (q (q (q (q (q (q (q (w 0x902117c287045d 0x1b404142b5850e 0x8a611482488107 0x89c12342498236) (w 0x8da113c2330236 0x2540d24233850e 0x8ee143823a812b 0x9c211bc2b5046d)) (q (w 0x2fc06d4271850e 0xad6070811a817f 0x34215bc06d0109 0x8e406942b9816a) (w 0x2b40da40d3844a 0xaee13182608473 0x46415ec1a3048e 0xa041418242857f))) (q (q (w 0x96e143825a8583 0x91211ec2830479 0x57c09140d381a6 0xa0614182808587) (w 0x2a605482230469 0x88e03c8077000d 0x97211ac28704b1 0x6f4157425d8506)) (q (w 0xb1e05680da858b 0xa4a164c0bd01b5 0x89c04342cb8212 0xb361128272810f) (w 0x46a135c28704d5 0xb0408b428781a6 0x34411b8118859f 0x5960b28122846f)))) (q (q (q (w 0x91212cc27104b1 0x9b2112c273044a 0x9f4129426d8506 0x92e08e813b0496) (w 0xa3a129c1670351 0x33407082a301be 0x9ce0e8821a84e3 0x48a13ec1d103c5)) (q (w 0x814104417f82fe 0x30606080da840b 0x48a0b1c1630585 0x1ac149417182e2) (w 0x28c04542838552 0x98c13b40338066 0x71e0e881c684c7 0x5fa13bc1bd03d9))) (q (q (w 0x5b40b8417f82fa 0x7b406581e682db 0x13c00580188197 0x7c0a6400b80a2) (w 0x8fc12b40218042 0x13e000813d0442 0x47209ec26304c1 0xb0410d417184a2)) (q (w 0x42c04e81170437 0x8fe08680fc8443 0x4a2128c15503c5 0x560d981b5002a) (w 0x61212bc1bd0411 0x93c08e418580da 0x9860de81e6849f 0x2060c03b0181))))) (q (q (q (q (w 0x93408e4001843e 0x87e13a822c823b 0x208ec27f0239 0x97c127400184f6) (w 0x8fe035823e845b 0x89608582250231 0x17210dc21b0231 0x15e044807d00ae)) (q (w 0x66c0b780a50359 0x9360de80ca80fb 0x7b40e780dd0435 0x60a10dc1bd03ce) (w 0x7d610c823f03ea 0x7560ea822d04dd 0x52046c0350119 0x1ac0fa422d837a))) (q (q (w 0x92413c406b8326 0x1a40c9818283eb 0x67c0d0812280d3 0x4c409681e68307) (w 0x7ac09981e8833f 0x6dc09881b48267 0x99411481168263 0x68610d814f0346)) (q (w 0x6cc126812d0029 0x3c407c412d837a 0x6ca078c063015e 0x4bc00a421b837e) (w 0x5e4102412f8366 0x47c0e0820482f3 0x75e0eb81e68383 0x4620f3c10b022d)))) (q (q (q (w 0x6f4097423f8216 0x3e607780f8825f 0x872112c22503c9 0x5b40eb424f840e) (w 0x75e167821882db 0x1aa0d0c10b0341 0x27c045406b821a 0x394054409f806e)) (q (w 0x43606e81e081cb 0x86a0b0c16102c9 0x1840444125824a 0x57e0af817e82cb) (w 0x86e0c582bd047d 0x6060c081f10431 0x7c60cd81990245 0x86606c80c301b5))) (q (q (w 0x5b60be816d02fd 0x20212fc0a10115 0x2a02cc07f00b2 0x6da005c051026a) (w 0x5e410440518362 0x3c00881b680ff 0x18c0308006801f 0x5e60de81b4826b)) (q (w 0x4a205ec0bd000d 0x6c40da42638262 0x6b40a0808084df 0x40c06d40818336) (w 0x9d60dc81b48207 0x48a13dc1d10535 0x68a13fc16f02e6 0x90408d428f82aa)))))) (q (q (q (q (q (w 0x6f40f4429b8466 0x34400d80fe8547 0x6e05a82330476 0x8720e4c0b50391) (w 0x5da08ac183022a 0x6a408fc11f0242 0x99a03fc07f040a 0x47605881bb023a)) (q (w 0x2660848099057d 0x35a001c00301e1 0x1bc0b240c98192 0x3c613181b680df) (w 0x1a03ac0750209 0x862006c00d003e 0xc05680f1008e 0x5ac0f641218362))) (q (q (w 0x6a6070811882ef 0x7220ddc0b10375 0x8fc158420583a2 0x99414982290306) (w 0x2660c481a30132 0x60e03680270109 0x222114c027052d 0x43c0544263826a)) (q (w 0x77c09581a48153 0x1cc04f410f82b6 0x6540aa824a813f 0x9f4087818b032e) (w 0xa0416682bb04e6 0x4641218245048e 0x62c0c0412b83a2 0x554153813f0552)))) (q (q (q (w 0xa04120825b026e 0x62c0d1413f8486 0x19412f828282b7 0x56e0ae815a8303) (w 0x2540fe817b04ad 0x7b40e7814f042e 0x25615782c50546 0x50c0a2800b03dd)) (q (w 0x5d40d781ad02fe 0x37c157828d0146 0x5fa005c0dd01c2 0x50e0d681af0336) (w 0x1720a2c20302c1 0x5f4040814100b2 0x2840a181ab02fe 0x41c0848293033a))) (q (q (w 0x6c09581ca80b3 0x90413580b503a2 0x17608580e10232 0x91c14082bb0129) (w 0x20608582ab0486 0x42c075811703ba 0x25615082a50562 0x3ac095c1d90545)) (q (w 0xa8404a82970242 0x48610882a8812b 0xaac074828d02b6 0x50405680d68283) (w 0x45c05c82470576 0xa8415282b10216 0xb1a05cc095055e 0x7820a0c0250166))))) (q (q (q (q (w 0x5c410081b901ca 0x65410b810f0472 0xa0416682bb032e 0x90c12282470442) (w 0x396152810b022e 0xaaa087c1b90471 0x7440d882a101ca 0xabc15880b9055a)) (q (w 0x60c0904095812a 0xa5c04a80ed051a 0x37408c8241045e 0xabc15282b10216) (w 0x13a05cc2af0256 0xb4015805302b2 0x86c0c2828f01fa 0x62c03682b70106))) (q (q (w 0x90412d823b045e 0x38408c82470576 0xac40e181210216 0x2e41558095054a) (w 0x9c146402b852e 0x8cc06e80ed0572 0x42c08b82410102 0xab415782a50562)) (q (w 0xac156805d012a 0xac415582a5052e 0xdc0a6402b812a 0x574153813f051a) (w 0x46410d814f02aa 0x62c0d082af01c2 0xaac08582110552 0xb615282b1012a)))) (q (q (q (w 0x3dc06a8025011d 0xb1403281b50156 0x904119823b01fe 0x6c4158810b022e) (w 0xa9401682ad016a 0xb4156805d012a 0xaac15280950056 0xae155809d0562)) (q (w 0xadc016c14101fd 0x834154404f80da 0x91c15d81a3031a 0x4541498109022e) (w 0x7ac0998207029e 0xa9407581db03d2 0x14e01582ab055e 0x6c4166810f03c9))) (q (q (w 0x46c146824502ba 0x26202ec0dd01d2 0xe414680e702ba 0x3c10380f1043a) (w 0x3140d882390262 0x17406c80d70192 0x14c10582a5015a 0xe601582ab0542)) (q (w 0x8cc06780ab04dd 0x14e05a81190482 0x14c06e81db0545 0x17615681bd054a) (w 0x67c00a81450229 0x6c40d981db04c2 0x82c02e81090526 0xaa00ac2a5037a))))))) (q (q (q (q (q (q (w 0x1b409d40818416 0x9540fc8031039a 0x5540ae80010456 0x794004805503a6) (w 0x33c07f80fb03c2 0x8ec135801b059a 0x90412281b90466 0x38408c823700a6)) (q (w 0xa6c0674001816a 0xabc07081b50156 0x81c08a4009802a 0x782004c009037e) (w 0x2ac0da81b903ea 0x240e7829b019e 0x408482930362 0x38404082ad016a))) (q (q (w 0xa9401c8015055e 0xaac04e802b0556 0xc06080068003 0xa4c14b80a100de) (w 0x844154806b009e 0x8bc11d825b0502 0x2b40f382410486 0xa94158810b0002)) (q (w 0xa400b804a8013 0xa9c10b828d03aa 0x87c0a7817501ba 0x9840f482530502) (w 0x63c0c88243048a 0x75c08b81d90312 0xaa40b6820903fa 0x40ee8211037a)))) (q (q (q (w 0x70c15282b10216 0x50a00ac0090542 0xa9c0b48017814a 0x2140c1802f051a) (w 0x69c02b401b80da 0xf400e811f00fe 0x1c40dc808b0066 0x1bc0a78007044a)) (q (w 0xa5c00180a10286 0xaa403582930036 0xa0412d823b0422 0x8fc120822f0486) (w 0x54157800101c2 0xa9415880090542 0x28401d82628013 0xa9403282830302))) (q (q (w 0xa340a78016802b 0x7440f080e703be 0xb3411c81b9058a 0xab41588001048a) (w 0xa4c0f380090362 0xa8415282b100ce 0x8ec0168084802f 0x79a00ec2a5045e)) (q (w 0x42c00b801d0482 0x5e15082a50562 0x11c0e8810d01b1 0x8e407881b9058a) (w 0x91416680ad0006 0x240d882ad0562 0xa8400b829703ce 0x14a00bc2a50562))))) (q (q (q (q (w 0xabc16282a301ba 0x7e410b8205039e 0x9ac14080fb03e6 0x42c12082430476) (w 0x45c15682a5016a 0x2415282b10216 0x9410c4009802e 0x11c1634017856e)) (q (w 0xc07f80f10166 0x5c14b8059002a 0x8ec11781b1015a 0x24154820b054a) (w 0xb2c07f40158002 0x8ec117806d0036 0x940c04017816a 0x2c02c82b901fe))) (q (q (w 0x8ec1198017052e 0x5415080b50552 0x2410582ad054a 0x2e004820d0002) (w 0x93a00ac20b0011 0x8e408d80dd0192 0x424149819d015a 0xa940008117020e)) (q (w 0x90400a80090362 0x17415740178016 0x51a00ec11901c2 0x80c09181630046) (w 0xa9c092819d043a 0x72409b8139039e 0x4040fd81f9030e 0x8c411e825d04da)))) (q (q (q (w 0xa4c14b801b00da 0x74083810900b2 0x2415480010362 0xa9400b82a1016a) (w 0x2c1208015055a 0x6aa004c009041a 0x6b40b7800b82fe 0x5e04d828c802b)) (q (w 0x40048091002a 0x66413f8142802b 0x26c04b828d0526 0x2400080150122) (w 0x2601480d08003 0x94200ac04501b5 0x4f4147401b81c2 0x444159401b8036))) (q (q (w 0x7608b82b5052a 0x23a011c0630119 0x16c006402b807a 0xad407080d2801b) (w 0xc607081e0805b 0xe604b809b0511 0xa4201dc27b0539 0x6a2022c093012e)) (q (w 0x6ba025c2730582 0xa32027c1730146 0x84c02840538452 0x1d2028c0af024e) (w 0x13c0f8405581de 0xfc003404f8356 0x44c02a4015802a 0x9f412c8148807f)))))) (q (q (q (q (q (w 0x15e05681b680ab 0x93202cc103011d 0x39c0f1405b82ce 0x15609c805480bb) (w 0x24403e817f009d 0xa5a027c0970526 0xaaa027c04f0126 0x5e00b804f013a)) (q (w 0xa62007c00f058d 0x9f2027c09d0126 0x294005406781c2 0x782005c1f100fa) (w 0xee14e829f0076 0xb22026c0c70099 0x444025403d807a 0x10e021808e80d7))) (q (q (w 0x2a00ac01501b5 0x172005c14302e6 0x18c021405d82ae 0x136061804c80db) (w 0x2037c0510001 0x1640014071842a 0x15c07880110026 0x2b407c4003815a)) (q (w 0x6f40a581b28023 0x84c0d8401384ee 0x26c049828a80b3 0x1f605f81b080eb) (w 0xf409a80110179 0x11c0568051058e 0xf402c80f0807b 0x702020c0ad0082)))) (q (q (q (w 0xa023c22d025e 0xf402080ad00fa 0x56a001c0010542 0xf60ae827d027a) (w 0x58a020c2270109 0x1460d781ab0332 0x2202cc1130001 0x864150400981be)) (q (w 0x1fe07582a080fb 0xa82040c0b70541 0x6c4096405780ae 0xf6071803c8107) (w 0xa82024c0cd0091 0x2b4150408581ae 0x24611c82a0811b 0xa82007c00f0541))) (q (q (w 0x441504015802a 0x2e052800a8023 0x284028815f0285 0x55c0e2814880a3) (w 0x26004805d0052 0x202ec2130001 0x1cc000407980f2 0x1de03b800080e7)) (q (w 0x2049c20f0001 0x2040004095820a 0x25e05d80008103 0x204cc2230001) (w 0x44000403f807e 0x604f80008023 0x5600880150251 0x6c40988057001e))))) (q (q (q (q (w 0x26e046808100ba 0x26c07a80590129 0x17c00a409b8102 0x914166803b010e) (w 0x6e404d80450236 0x3c02b80910262 0x94049805d0362 0x1f4040808501ba)) (q (w 0x10414b400f811a 0x2c03a4015804a 0x21406e8015009e 0x1f400780650102) (w 0x1c403d400b811a 0x7c005800d0022 0x1fc046807d001e 0xc0468081010a))) (q (q (w 0x7fc05482168007 0x6ec058811d04d2 0xb4018815302a2 0xab415881d100ce) (w 0x3841248279050a 0xc02e8093005e 0x2e14b82af054e 0x2c006c05d0105)) (q (w 0x2ac13a80308017 0xac4156802d03a2 0xc070824904f2 0x3e15780930362) (w 0x71c14981f700d1 0x5340268137007e 0x9ac1668067029e 0x64120824504b6)))) (q (q (q (w 0xac40d88125056a 0x1c415482ad0126 0xa4a008c06f000e 0x41c02c804b0326) (w 0x9c008828c802b 0xc0078025055e 0x6d40798094801f 0xc40a781b90042)) (q (w 0x91404b82cd00ce 0x5400781d1056a 0xac415680710552 0x1740d88003055e) (w 0xa32007c00b0126 0x4606e80df02ee 0xa1c029816b0195 0x6f40bc80ab0022))) (q (q (w 0x1740d88003001e 0x2e00b82970016 0x62c007c0710551 0x17415681d10036) (w 0xaac15882a7055e 0xa4a008c0930006 0x12c14681110002 0x62c02e82ad007a)) (q (w 0xac415482ab055e 0x2c001809300e2 0x34000c0170022 0x407b8178801b) (w 0xfa008c05d0362 0x1c00980a70186 0xac0478089006e 0x2c02e81b10022)))))))) (q (q (q (q (w 0x34036800d0002 0x1bc00340018016 0x403c8077001a 0xd404540018016) (w 0x46024808e801b 0x42009c19300d5 0x15400740118146 0xac4146802902ae)) (q (w 0x9c415382af055a 0xc007c1b1008e 0x17400380330126 0x4200ac00b0002) (w 0x54002816500c2 0x16000800b0006 0xaa415780130561 0x24c02d8293055a))) (q (q (w 0x2c02880710006 0x1602e80050002 0x3a006c0a30019 0x10c006809300ba) (w 0x2c001800500c6 0x1a002c0170002 0x1e400080a30046 0x6005800500ee)) (q (w 0x8cc11a82cd0011 0xa9c156828d055e 0x1cc00e8241048a 0xe001800b000a) (w 0x1e00580990009 0xc00380af02f1 0x1cc00080390126 0x1740d8800b000a)))) (w 0x403780988003 0xb000a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2521195 : (runProg 5 (evenMask 217) (s2521195,get4 s2521195 0) p2521195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h111 h119 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u91 := (R (R (R Z4039 u27 27) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u115 := (R (R (R Z4118 u43 43) u51 51) u107 107)
  have u124 := (R (R (R Z4122 u43 43) u60 60) u107 107)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u12 := (R (R (R Z3929 u43 43) u76 76) u107 107)
  have u32 := (R (R (R Z4068 u43 43) u96 96) u107 107)
  have u86 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have good : Claims4 f s2521195 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u57 Z2972 57),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z723,Z3874,Z723,Z723⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u65 Z238 65),Z3327,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z807,(R (R Z4023 u43 43) u107 107),Z807,Z807⟩,(R u98 Z1739 98),Z2375⟩,⟨⟨Z343,Z3614,Z343,Z343⟩,Z1065,(R u98 Z1944 98),(R u124 Z2690 124)⟩,⟨⟨(R u91 Z550 91),Z3762,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u32 Z1191 32),Z2040,(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z773 u95 95) u111 111),Z3896,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R u32 Z1503 32),Z2329⟩,⟨⟨Z310,Z3339,Z310,Z310⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z4114 u43 43) u107 107),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,(R (R Z1794 u97 97) u107 107),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z349,Z3619,Z349,Z349⟩,(R u86 (R u82 Z1109 82) 86),(R (R Z1982 u47 47) u55 55),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z622,Z3800,Z622,Z622⟩,(R u86 Z1211 86),Z2046,(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u125 Z3164 125) 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z777,Z3940,Z777,Z777⟩,(R u32 Z1516 32),Z2337⟩,⟨⟨Z322,Z3462,Z322,Z322⟩,⟨(R u18 Z974 18),(R (R Z4123 u43 43) u107 107),(R u18 Z974 18),(R u18 Z974 18)⟩,(R u98 Z1828 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121)⟩,⟨⟨Z405,Z3641,Z405,Z405⟩,(R (R Z1153 u31 31) u55 55),Z2014,Z2755⟩,⟨⟨Z646,Z3826,Z646,Z646⟩,(R (R (R Z1286 u81 81) u90 90) u121 121),Z2054,(R u59 (R u57 Z2915 57) 59)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z3200 u61 61) u64 64),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u32 Z793 32),Z3972,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2368⟩,⟨⟨Z336,Z3540,Z336,Z336⟩,(R u86 Z1053 86),Z1866,Z2647⟩,⟨⟨(R u65 Z437 65),Z3680,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1180 u95 95) u119 119),Z2025,(R u86 Z2783 86)⟩,⟨⟨Z658,Z3832,Z658,Z658⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u98 Z2160 98),(R u59 (R u57 Z2927 57) 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3003 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z3875,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u125 Z1493 125),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u86 Z293 86),Z3328,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z812,Z4030,Z812,Z812⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z344,Z3615,Z344,Z344⟩,(R u86 (R u82 Z1103 82) 86),(R u98 Z1948 98),Z2700⟩,⟨⟨(R u91 Z555 91),Z3763,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1192,Z2042,(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u125 Z3152 125) 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z3897,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u32 Z1504 32),Z2332⟩,⟨⟨Z314,Z3385,Z314,Z314⟩,⟨Z917,(R (R Z4115 u43 43) u107 107),Z917,Z917⟩,(R u34 Z1813 34),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z378,Z3632,Z378,Z378⟩,(R u86 (R u82 Z1115 82) 86),Z1991,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z628,Z3801,Z628,Z628⟩,(R u86 Z1212 86),Z2047,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R u125 Z3165 125) 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 (R u12 Z783 12) 32),(R (R Z3950 u43 43) u107 107),(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,(R u86 Z1534 86),Z2339⟩,⟨⟨Z328,Z3465,Z328,Z328⟩,⟨Z1023,Z4164,Z1023,Z1023⟩,(R u98 Z1837 98),(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨(R u1 Z420 1),Z3661,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1154 u31 31) u55 55),Z2017,Z2756⟩,⟨⟨Z647,Z3829,Z647,Z647⟩,(R u92 (R u91 Z1369 91) 92),Z2055,(R u59 (R u57 Z2916 57) 59)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3201 u61 61) u64 64),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 (R u12 Z794 12) 32),Z3976,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2370⟩,⟨⟨Z340,Z3589,Z340,Z340⟩,(R u86 Z1057 86),(R Z1874 u33 33),(R (R (R Z2671 u50 50) u51 51) u60 60)⟩,⟨⟨(R u65 Z443 65),Z3733,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1181 u95 95) u119 119),Z2028,(R u86 Z2794 86)⟩,⟨⟨Z666,Z3854,Z666,Z666⟩,(R (R Z1469 u31 31) u61 61),Z2223,(R u59 (R u57 Z2928 57) 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3016 u90 90) u114 114) u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z748 u31 31) u47 47),Z3879,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R Z1494 u95 95),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z300,Z3335,Z300,Z300⟩,⟨Z818,(R (R Z4054 u43 43) u107 107),Z818,Z818⟩,(R u115 Z1778 115),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z345,Z3617,Z345,Z345⟩,(R u86 (R u82 Z1107 82) 86),(R u98 Z1949 98),Z2710⟩,⟨⟨Z618,Z3764,Z618,Z618⟩,(R u32 Z1200 32),Z2043,(R (R Z2884 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u125 Z3153 125) 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z3907 u43 43) u107 107),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1510,Z2333⟩,⟨⟨Z317,Z3395,Z317,Z317⟩,⟨(R u115 (R u91 Z961 91) 115),(R (R Z4119 u43 43) u107 107),(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,(R u98 Z1826 98),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z402,Z3633,Z402,Z402⟩,Z1129,(R (R Z2008 u111 111) u119 119),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z634,Z3803,Z634,Z634⟩,(R u86 Z1224 86),Z2051,(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u125 Z3166 125) 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z787 32),Z3957,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u86 Z1546 86),Z2341⟩,⟨⟨Z331,Z3496,Z331,Z331⟩,Z1038,(R u98 Z1841 98),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨(R u1 Z423 1),Z3665,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1155 u31 31) u55 55),Z2019,(R (R Z2776 u22 22) u50 50)⟩,⟨⟨Z650,Z3830,Z650,Z650⟩,(R u92 (R u91 Z1370 91) 92),Z2057,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3229 u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 (R u12 Z796 12) 32),Z3977,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2371⟩,⟨⟨Z341,Z3591,Z341,Z341⟩,Z1063,(R Z1875 u33 33),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z3735,(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,Z1182,Z2031,Z2859⟩,⟨⟨Z719,Z3866,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),(R u124 Z2261 124),Z2965⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u124 (R u92 Z3112 92) 124),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z749 u31 31) u47 47),Z3881,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1500,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z308,Z3337,Z308,Z308⟩,⟨(R (R Z829 u76 76) u96 96),(R (R Z4103 u43 43) u107 107),(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,(R u115 Z1791 115),Z2472⟩,⟨⟨Z346,Z3618,Z346,Z346⟩,(R u86 (R u82 Z1108 82) 86),Z1955,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z621,Z3794,Z621,Z621⟩,(R u32 Z1202 32),Z2045,(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u125 Z3154 125) 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z3914,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u32 Z1513 32),Z2335⟩,⟨⟨Z320,Z3460,Z320,Z320⟩,⟨(R u115 (R u91 Z963 91) 115),(R (R Z4120 u43 43) u107 107),(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩,(R u98 Z1827 98),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z403,Z3639,Z403,Z403⟩,(R (R Z1151 u31 31) u55 55),Z2011,Z2753⟩,⟨⟨Z645,Z3816,Z645,Z645⟩,(R u91 Z1273 91),Z2052,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z3199 u61 61) u64 64),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R Z3970 u43 43) u107 107),(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2343⟩,⟨⟨Z335,Z3536,Z335,Z335⟩,(R u86 Z1051 86),Z1852,(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3670,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1177 u95 95) u119 119),Z2021,Z2782⟩,⟨⟨Z656,Z3831,Z656,Z656⟩,(R u92 (R u91 Z1375 91) 92),Z2060,(R u59 (R u57 Z2926 57) 59)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3321,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z805,Z3980,Z805,Z805⟩,(R u98 Z1736 98),Z2374⟩,⟨⟨Z342,Z3613,Z342,Z342⟩,Z1064,Z1892,(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,(R u32 Z1190 32),Z2039,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z721,Z3868,Z721,Z721⟩,(R (R Z1471 u31 31) u61 61),(R u124 Z2266 124),(R u57 Z2971 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2521195 ok2521195)
