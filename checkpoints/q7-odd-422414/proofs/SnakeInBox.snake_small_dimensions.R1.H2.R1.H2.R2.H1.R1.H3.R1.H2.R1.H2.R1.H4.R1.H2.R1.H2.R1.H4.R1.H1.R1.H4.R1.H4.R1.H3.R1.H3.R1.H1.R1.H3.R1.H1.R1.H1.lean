import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2577935 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13087653934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 44535523139599) (lf 7449927759)) (node (node (lf 17044108140551) (lf 16107044931) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 6241820693) (lf 8389615731)) (node (node (lf 3468267126628559306774) (lf 133057014022256) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 103366643826858) (lf 4501428942933745877018) (lf 3244369)) (node (lf 1482915) (lf 1679555) (lf 8929260084949279064226) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 123157516910646) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 113813011087502) (lf 63228563054643)) (node (node (lf 117659959230615) (lf 13825441870) (lf 117659959230615) (lf 117659959230615)) (lf 4353710855362368028694) (lf 52232641470487) (lf 1007711)) (node (lf 53328528793629) (lf 106115557187757) (lf 53332555816989) (lf 3219847)) (node (lf 1035923583082487970) (lf 127008023060679) (lf 128108608643271) (lf 102265185058846))) (node (node (node (lf 43433863536647) (lf 12483076154) (lf 43433863536647) (lf 43433863536647)) (lf 97318524526737) (lf 123709085573321) (lf 68727597867061)) (node (node (lf 7969822190145161560200) (lf 131956025983066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 1777753) (lf 3162371)) (node (lf 53330676293649) (lf 4228309039) (lf 1008927826794610844) (lf 128652524994576)) (node (lf 15637749897) (lf 15638077641) (lf 8855486620552901755048) (lf 12214255651))) (node (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 63228026216531) (lf 7986667575)) (node (node (lf 119859250954395) (lf 16108003440) (lf 119859250954395) (lf 119859250954395)) (lf 136902151184553) (lf 136904298930391) (lf 3309867)) (node (lf 123708011454621) (lf 12953526449) (lf 436900846807679008) (lf 123155503644696)) (node (lf 1053944578930204834) (lf 1053962173263995074) (lf 68726792478765) (lf 1335397)))) (node (node (node (node (lf 2617368583) (lf 15369355310) (lf 2617368583) (lf 2617368583)) (lf 61026184060943) (lf 4058707078566841499718) (lf 1974385)) (node (node (lf 30238650327059) (lf 1015875) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 14295916693) (lf 8255332459)) (node (node (lf 88521357615255) (lf 16241361010) (lf 88521357615255) (lf 88521357615255)) (lf 1548349) (lf 121510733439131) (lf 3211609)) (node (lf 1482925) (lf 1876169) (lf 893029) (lf 10469810204))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 62127843434569) (lf 4501537041969656250418)) (node (node (lf 3246879176145877778440) (lf 15369683030) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101717107859607) (lf 4353854988144777773078) (lf 974911)) (node (lf 35736342749201) (lf 106115557138589) (lf 68725987057693) (lf 10939924496)) (node (lf 3825541159) (lf 1035945575462789314) (lf 127558852821158) (lf 117658348077086))) (node (node (node (lf 113811198713999) (lf 133053390143546) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 123709085573265) (lf 134706483601589)) (node (node (lf 50031738724379) (lf 15033213024) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 53332287348761) (lf 3293443)) (node (lf 123705863954589) (lf 35738356260921) (lf 6510338079) (lf 9664692240)) (node (lf 58827831877675) (lf 1663051) (lf 4501501009324950700106) (lf 12885426211))) (node (node (node (lf 1812111379) (lf 13825065027) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 102158438020455122562727954) (lf 66528305946681)) (node (node (lf 103914386186381) (lf 16644874360) (lf 103914386186381) (lf 103914386186381)) (lf 9150449853405299277976) (lf 136903762043033) (lf 3309875)) (node (lf 1335331) (lf 1597507) (lf 15101305041) (lf 131951596797976)) (node (lf 4094009387) (lf 6241787981) (lf 132507057873069) (lf 15704342563)))) (node (node (node (node (lf 2582715319200744800263) (lf 136351119769646) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4058562945784431820814) (lf 114912858300615) (lf 62129722499121)) (node (node (lf 47832447049751) (lf 123159127523406) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 14832803989) (lf 8255266875)) (node (lf 87971601793174) (lf 68723839311931) (lf 990912328639266970) (lf 3309929)) (node (lf 56628540203047) (lf 47834058006599) (lf 1941733) (lf 131951865233436))) (node (node (node (lf 17043571204103) (lf 12214829110) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688721) (lf 62128917192781) (lf 134156727894194)) (node (node (lf 119309428007061) (lf 133055269191766) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135830) (lf 119311441748119) (lf 549504033107984446)) (node (lf 35736342732825) (lf 864795044384964764) (lf 121510733455517) (lf 105562780467216)) (node (lf 12416524455) (lf 5973352521) (lf 1908841) (lf 15369224222))) (node (node (node (lf 113261375783055) (lf 113262583201856) (lf 113261375783055) (lf 113261375783055)) (lf 106114751766673) (lf 123709085524113) (lf 8121147495)) (node (node (lf 50029859659787) (lf 133055940280416) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719529) (lf 66526963769417) (lf 3178789)) (node (lf 106113677910161) (lf 292768064666533936) (lf 6376054863) (lf 95667712540696)) (node (lf 90068884478223274941366282) (lf 58829979607051) (lf 129207851638955) (lf 1597603))) (node (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 133605361377491) (lf 545000433077911608)) (node (node (lf 6936696433977169445004) (lf 131956831289446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 67624059232283) (lf 136904298930329) (lf 3195205)) (node (lf 811043) (lf 811075) (lf 1013430876934635680) (lf 86871887822876)) (node (lf 12684992683) (lf 15906480331) (lf 1080994217999302828) (lf 16241680498)))) (node (node (node (node (lf 109962438246537) (lf 13087719478) (lf 109962438246537) (lf 109962438246537)) (lf 97318524477583) (lf 114363102478534) (lf 16175145137)) (node (node (lf 118209782161559) (lf 128656685744206) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 48934106587159) (lf 563017031415988284)) (node (lf 1318945) (lf 68723839311917) (lf 1810525) (lf 3309941)) (node (lf 127005338443943) (lf 56630687883271) (lf 4353927054535982596166) (lf 10603487262))) (node (node (node (lf 25840603750411) (lf 113262180548666) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446953) (lf 101553901283135817486237712) (lf 2007157)) (node (node (lf 7969714099905612644488) (lf 14630559834) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 972895731106496662) (lf 1974497)) (node (lf 53330676293661) (lf 4362592287) (lf 1008927827197329612) (lf 119856431841296)) (node (lf 11879653513) (lf 14564270279) (lf 132506789404841) (lf 133051511095326))) (node (node (node (lf 114908697059465) (lf 12885729344) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607889) (lf 8855446076609772716176) (lf 7986896983)) (node (node (lf 120409073885339) (lf 15436914790) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 123709622509781) (lf 3326245)) (node (lf 106113677893785) (lf 12953559225) (lf 53332287299617) (lf 13087473688)) (node (lf 129205167038635) (lf 129207314784459) (lf 129758144315562) (lf 14630469667))) (node (node (node (lf 116560313385109) (lf 15435874371) (lf 116560313385109) (lf 116560313385109)) (lf 3825639475) (lf 1089990970954113218) (lf 16712016089)) (node (node (lf 8117414157133615890572) (lf 131957099724906) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4501284809600976371738) (lf 52233044189259) (lf 3162439)) (node (lf 1859747) (lf 1859779) (lf 106994141352965631956762658) (lf 100066027552796)) (node (lf 15906250925) (lf 15906611405) (lf 7584210991) (lf 1335420))))) (node (node (node (node (node (lf 1589410) (lf 113261375242286) (lf 1589410) (lf 1589410)) (lf 26941189349391) (lf 44535523106831) (lf 7449927727)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 14564368595) (lf 8389615723)) (node (node (lf 3468267126628559306766) (lf 136355548954736) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 103366643826842) (lf 4501428942933745811482) (lf 3162451)) (node (lf 1417385) (lf 1745091) (lf 8929278099347788546210) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 12214640694) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 1712209) (lf 4501537042520553046098)) (node (node (lf 117659959279767) (lf 119861129461846) (lf 117659959279767) (lf 117659959279767)) (lf 4353710854812276670486) (lf 47834326425623) (lf 1007679)) (node (lf 18144022437905) (lf 106115557187741) (lf 68725718605853) (lf 83572547584016)) (node (lf 1035927981128999074) (lf 127008023109831) (lf 128108608413863) (lf 105563719991326))) (node (node (node (lf 43433863667727) (lf 126456320278586) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849709) (lf 132505178595529) (lf 112434528969722038816768052)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 53332287348821) (lf 3187075)) (node (lf 88521357631641) (lf 4228309023) (lf 6510338139) (lf 131951059927056)) (node (lf 8560118009301034123400) (lf 14027399305) (lf 9150666052578913616040) (lf 12215148598))) (node (node (node (lf 7674638256168252850316) (lf 133053792796736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 50033618214931) (lf 2039929)) (node (node (lf 119859250970779) (lf 16241279077) (lf 119859250970779) (lf 119859250970779)) (lf 136902151184537) (lf 123709622509721) (lf 3326251)) (node (lf 106113677861009) (lf 12953526433) (lf 436899747296051232) (lf 15369175064)) (node (lf 1053944579064422562) (lf 1053962173398212802) (lf 68727060930637) (lf 1876131)))) (node (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 61026049777679) (lf 4058707078566841499662) (lf 62129856946257)) (node (node (lf 47830836371475) (lf 1597564) (lf 47830836371475) (lf 47830836371475)) (lf 16443187381) (lf 14832836821) (lf 8255332443)) (node (node (lf 88521357615247) (lf 16644014200) (lf 88521357615247) (lf 88521357615247)) (lf 35738222026805) (lf 121510733373595) (lf 3318163)) (node (lf 1876149) (lf 1745101) (lf 958565) (lf 15369207836))) (node (node (node (lf 112161730035853) (lf 131953610063926) (lf 112161730035853) (lf 112161730035853)) (lf 35737416622121) (lf 62128917192783) (lf 134706483585203)) (node (node (lf 101715094462613) (lf 126458199326806) (lf 101715094462613) (lf 101715094462613)) (lf 100617327796375) (lf 4353854988144777674774) (lf 909407)) (node (lf 53328528793617) (lf 106115557073053) (lf 123709890978005) (lf 95667175669776)) (node (lf 3825606697) (lf 1646665) (lf 1044962122311188646) (lf 119857371365406))) (node (node (node (lf 113811198828687) (lf 136351925076026) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783057) (lf 132505178595473) (lf 1103514964915290292)) (node (node (lf 32437673615379) (lf 126458870415456) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719541) (lf 66526426882073) (lf 3326211)) (node (lf 88521357598865) (lf 35738222010417) (lf 6376087639) (lf 85772107743256)) (node (lf 32438747488267) (lf 50033081294923) (lf 4501501009324950700074) (lf 12886237248))) (node (node (node (lf 1812127763) (lf 13826023502) (lf 1812127763) (lf 1812127763)) (lf 102816619602099) (lf 120410953392339) (lf 545000433883349080)) (node (node (lf 121508719730843) (lf 1015909) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 123709622493337) (lf 3326259)) (node (lf 319523) (lf 581699) (lf 15101304993) (lf 133051108442136)) (node (lf 4094042157) (lf 7315529805) (lf 130307900154029) (lf 15704809578)))) (node (node (node (node (lf 92919001391241) (lf 11677958190) (lf 92919001391241) (lf 92919001391241)) (lf 4058562945234340462606) (lf 114912858300559) (lf 62129454063665)) (node (node (lf 84023517546404981246148614) (lf 13825253454) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772698647) (lf 9003002018649834406036) (lf 8255135803)) (node (lf 87971601793166) (lf 68723570860077) (lf 120960977617050) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 56630151028807) (lf 2007269) (lf 133051376877596))) (node (node (node (lf 25840603766799) (lf 105565599039546) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 53331750395921) (lf 134156727763122)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 101167352037526) (lf 119311441649815) (lf 2040049)) (node (lf 53328528777241) (lf 4362592315) (lf 121510733389981) (lf 13087408144)) (node (lf 11342766217) (lf 5436416009) (lf 66528037642343) (lf 126454441230366))) (node (node (node (lf 113261375897743) (lf 117660629778496) (lf 113261375897743) (lf 113261375897743)) (lf 132503030833297) (lf 132505178546321) (lf 8121147479)) (node (node (lf 50031738740763) (lf 136354475212896) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 53332287234073) (lf 3195173)) (node (lf 123705863954577) (lf 292768064666533920) (lf 6376054815) (lf 100065759117336)) (node (lf 90068884532266470469812234) (lf 99740291233316286277107722) (lf 129758144512202) (lf 13825064995))) (node (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (lf 837769598330101922) (lf 981902380739748034) (lf 16712114393)) (node (node (lf 8117288054694580748428) (lf 133056342933606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4501284810151336230954) (lf 9150593986187843240136) (lf 3227973)) (node (lf 1368227) (lf 1630403) (lf 1859683) (lf 10469269532)) (node (lf 11611234445) (lf 13758980237) (lf 7584211051) (lf 16643981347)))) (node (node (node (node (lf 109962438312073) (lf 113261912113206) (lf 109962438312073) (lf 109962438312073)) (lf 96218744414351) (lf 936862535504150670) (lf 1085497268139327664)) (node (node (lf 118209782210711) (lf 131955220676686) (lf 118209782210711) (lf 118209782210711)) (lf 65424633258023) (lf 52232775721031) (lf 563017030879117372)) (node (lf 18144022470681) (lf 68723839311901) (lf 53332555817045) (lf 3342709)) (node (lf 127005875314855) (lf 98531217785703672605851654) (lf 4353927054535982596134) (lf 10940039198))) (node (node (node (lf 43432789794827) (lf 117660227125306) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446929) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 7969822190145161576596) (lf 15369715802) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 118761685926038) (lf 1974465)) (node (lf 35736342700049) (lf 4228341815) (lf 1008927827197329564) (lf 123154966773776)) (node (lf 15637815465) (lf 15638012103) (lf 136904835915977) (lf 136350046027806))) (node (node (node (lf 97316510998665) (lf 15369502784) (lf 97316510998665) (lf 97316510998665)) (lf 8855301943827497320616) (lf 1728595) (lf 7986896951)) (node (node (lf 120409073901723) (lf 15704342629) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 136903762043093) (lf 3162407)) (node (lf 123705863938201) (lf 106115557105825) (lf 436900847076180048) (lf 113259898847256)) (node (lf 129205167055019) (lf 129207314800843) (lf 129207784521898) (lf 14631067738))) (node (node (node (lf 116560313417877) (lf 15436636262) (lf 116560313417877) (lf 116560313417877)) (lf 4094107701) (lf 5973385299) (lf 16712016057)) (node (node (lf 1302559) (lf 133056611369066) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 51133398278171) (lf 3211591)) (node (lf 10773348927599370633250) (lf 630857) (lf 106994141370980030466244642) (lf 102265050841116)) (node (lf 12684992653) (lf 8707854109071898132620) (lf 7449960551) (lf 100067235512366))))) (node (node (node (node (node (lf 1006706695) (lf 117659421818926) (lf 1006706695) (lf 1006706695)) (lf 26941189316623) (lf 61028331806735) (lf 7449731119)) (node (node (lf 47830836387863) (lf 16241942642) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 14832804051) (lf 8389615707)) (node (node (lf 3468267126628559273998) (lf 16107143280) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 103366643761306) (lf 4501428942383386017818) (lf 3277139)) (node (lf 1482921) (lf 1679561) (lf 827491) (lf 119857237147676))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 53331750412365) (lf 4501537042520553046066)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 4353854988144777773126) (lf 974959)) (node (lf 35736342749209) (lf 103916399665309) (lf 68725987057749) (lf 85771570872336)) (node (lf 1384489) (lf 963883583378350274) (lf 127008828350631) (lf 13087522846))) (node (node (node (lf 96217938927759) (lf 128655343566906) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 53332287348809) (lf 3195139)) (node (lf 88521357631633) (lf 4228243487) (lf 6510338135) (lf 133050571571216)) (node (lf 1400875) (lf 15638143177) (lf 1925227) (lf 12482723875))) (node (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 63228026183699) (lf 66528440393785)) (node (node (lf 86322065875085) (lf 16242221170) (lf 86322065875085) (lf 86322065875085)) (lf 9150449853405433594024) (lf 136903762043081) (lf 3211569)) (node (lf 123705863905425) (lf 12953460897) (lf 123709890961617) (lf 126454038577176)) (node (lf 1417261) (lf 5436448843) (lf 68727060930605) (lf 15435874339)))) (node (node (node (node (lf 2617434119) (lf 128654538260526) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431853606) (lf 4058707078566841466894) (lf 62129856716849)) (node (node (lf 30238650327047) (lf 117661569302606) (lf 30238650327047) (lf 30238650327047)) (lf 12685058197) (lf 16443449557) (lf 8255332411)) (node (lf 88521357582479) (lf 35738222026797) (lf 120410684874907) (lf 3309923)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 1876195) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 53331750412305) (lf 133605898215603)) (node (node (lf 119309428007063) (lf 128657222615126) (lf 119309428007063) (lf 119309428007063)) (lf 828762948696850582) (lf 4353854987594686316566) (lf 909375)) (node (lf 53330676293663) (lf 864795044787683500) (lf 123709890977997) (lf 100065222246416)) (node (lf 7046832169) (lf 5436416071) (lf 127558852591782) (lf 123155906297886))) (node (node (node (lf 95668115996815) (lf 12483264570) (lf 95668115996815) (lf 95668115996815)) (lf 132504104607919) (lf 123709085556881) (lf 1117027413064843444)) (node (node (lf 50029859659795) (lf 128657893703776) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 66526963769429) (lf 3350935)) (node (lf 106113677910169) (lf 35738222010401) (lf 6376087631) (lf 86871619387416)) (node (lf 58827831894059) (lf 58829979639883) (lf 4501501009324950503466) (lf 1597475))) (node (node (node (lf 3422740499) (lf 14362894422) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 133605092925651) (lf 545000433883349048)) (node (node (lf 121508719763613) (lf 1876092) (lf 121508719763613) (lf 121508719763613)) (lf 33539064422427) (lf 136903762026649) (lf 3350935)) (node (lf 352291) (lf 614467) (lf 15101272225) (lf 136349643374616)) (node (lf 7315267629) (lf 14027432139) (lf 1080994218402152620) (lf 16107044899)))) (node (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 114912858267791) (lf 16175177961)) (node (node (lf 100615985504407) (lf 15369617486) (lf 100615985504407) (lf 100615985504407)) (lf 65424767508519) (lf 1761367) (lf 563017031416119388)) (node (lf 87971601760398) (lf 68723570860061) (lf 120960977551514) (lf 3285391)) (node (lf 88859811120682653817520134) (lf 56630687948871) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 43432789811215) (lf 12482797626) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 62128917192777) (lf 1099011914909499570)) (node (node (lf 119309428007049) (lf 14362312790) (lf 119309428007049) (lf 119309428007049)) (lf 100617260679318) (lf 118211661586583) (lf 2040033)) (node (lf 35736342732817) (lf 4362592311) (lf 123709890928797) (lf 113259361976336)) (node (lf 15637749927) (lf 5973286921) (lf 108807456308923179341512744) (lf 128653464518686))) (node (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 132506252353681) (lf 8121147447)) (node (node (lf 102815008792731) (lf 15033401440) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 66526963769369) (lf 3227941)) (node (lf 123708011454623) (lf 292768064666468384) (lf 6375989279) (lf 102264782405656)) (node (lf 102816082665643) (lf 120410416455883) (lf 129758144512170) (lf 13825761358))) (node (node (node (lf 99516339658901) (lf 1597541) (lf 99516339658901) (lf 99516339658901)) (lf 1089971177462849698) (lf 1089988771796639938) (lf 16712114361)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501284810151336230938) (lf 9150593986187708924056) (lf 3293509)) (node (lf 1400995) (lf 1663171) (lf 63229100089443) (lf 10940022812)) (node (lf 15906218155) (lf 14832771277) (lf 7584211047) (lf 16644333688)))) (node (node (node (node (lf 1812062219) (lf 117659958689846) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 114363102478478) (lf 1990771)) (node (node (lf 100066162573463) (lf 133054732320846) (lf 100066162573463) (lf 100066162573463)) (lf 4353710855362368127014) (lf 48934106488855) (lf 1007735)) (node (lf 18144022470673) (lf 68723570810909) (lf 53332555817037) (lf 3252619)) (node (lf 127005875364007) (lf 118211393167559) (lf 4353927054535982366758) (lf 95668115193886))) (node (node (node (lf 25840603750407) (lf 119859250413626) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 7969822186296669536392) (lf 126458467762266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 118761685827734) (lf 1843393)) (node (lf 53328528744465) (lf 4228341807) (lf 1008927827197264028) (lf 15369109520)) (node (lf 12416524425) (lf 13490512009) (lf 136904835915945) (lf 10604216350))) (node (node (node (lf 114908697043081) (lf 126456722931776) (lf 114908697043081) (lf 114908697043081)) (lf 8855234388183685070992) (lf 50033618231379) (lf 7986798679)) (node (node (lf 102265185861787) (lf 15705350250) (lf 102265185861787) (lf 102265185861787)) (lf 106115288703129) (lf 119311441764505) (lf 3309863)) (node (lf 106113677893777) (lf 12953559217) (lf 436900847076180000) (lf 117657945423896)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 1941613) (lf 15033172003))) (node (node (node (lf 1237015) (lf 15704342595) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 6241820755) (lf 136904835801273)) (node (node (lf 18144022454287) (lf 136355146301546) (lf 18144022454287) (lf 18144022454287)) (lf 103916399583387) (lf 51133398212635) (lf 3342663)) (node (lf 1384611) (lf 11953940565911115726914) (lf 133606435250403) (lf 105563585773596)) (node (lf 15906349229) (lf 1695823) (lf 7449960527) (lf 102266258800686))))) (node (node (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (lf 61026184060967) (lf 61028197556239) (lf 110620845065368920025317422)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 16443416787) (lf 8389615675)) (node (node (lf 3468267126078467915790) (lf 136355683172466) (lf 3468267126078467915790) (lf 3468267126078467915790)) (lf 102816283967642) (lf 121510733439179) (lf 3342675)) (node (lf 1876137) (lf 1745097) (lf 860261) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 53331750412361) (lf 4501537042520552914994)) (node (node (lf 3246879176145877778452) (lf 14362124374) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101717107957911) (lf 3468384250458863616022) (lf 974943)) (node (lf 53328528793625) (lf 103916399599773) (lf 68725987057741) (lf 86871082516496)) (node (lf 3288670247) (lf 1035941177416278210) (lf 127558852821190) (lf 113260301500446))) (node (node (node (lf 113810124972175) (lf 131953878499386) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 132506252353743) (lf 136905641320629)) (node (node (lf 50029859676187) (lf 14630748250) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023593) (lf 66526963769431) (lf 3260675)) (node (lf 106113677910173) (lf 1581121) (lf 6510338127) (lf 136349106503696)) (node (lf 32438747504683) (lf 15638012041) (lf 61030211084387) (lf 12483584058))) (node (node (node (lf 7674638256168252833928) (lf 12885917760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 102158438002440724053245970) (lf 66528440164409)) (node (node (lf 103914386186389) (lf 16643981413) (lf 103914386186389) (lf 103914386186389)) (lf 9150418326558640242840) (lf 119311441666201) (lf 3162419)) (node (lf 8265006124671624773776) (lf 869298094524989600) (lf 15101305049) (lf 128653061865496)) (node (lf 3288703019) (lf 6241755211) (lf 110016382146554406048989228) (lf 15436374118)))) (node (node (node (node (lf 4764917767) (lf 131953073193006) (lf 4764917767) (lf 4764917767)) (lf 4058562945784431853582) (lf 4058707078016750108686) (lf 62129722695761)) (node (node (lf 47830836371463) (lf 119860592590926) (lf 47830836371463) (lf 47830836371463)) (lf 16443220149) (lf 16443482325) (lf 8255266907)) (node (lf 87421577519247) (lf 35738222026781) (lf 120960977617098) (lf 3342691)) (node (lf 1368103) (lf 1630279) (lf 1908965) (lf 128653330300956))) (node (node (node (lf 17043571204107) (lf 136351656640566) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446959) (lf 62127843434513) (lf 134156727894226)) (node (node (lf 101715094446217) (lf 131955757547606) (lf 101715094446217) (lf 101715094446217)) (lf 101167352135846) (lf 119311441748167) (lf 778303)) (node (lf 18143888220177) (lf 851282596235411612) (lf 123709890977949) (lf 102264245534736)) (node (lf 11879653543) (lf 5973286983) (lf 127008761233574) (lf 10604027934))) (node (node (node (lf 113260302041231) (lf 13087801408) (lf 113260302041231) (lf 113260302041231)) (lf 132503030849681) (lf 132505178579089) (lf 8121147507)) (node (node (lf 32437673615371) (lf 131956428636256) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 53332287332377) (lf 3211543)) (node (lf 123705863954585) (lf 35738221944865) (lf 6376087583) (lf 10939990040)) (node (lf 90067113590792198824411146) (lf 50033081278475) (lf 4501501008774590709802) (lf 1335363))) (node (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 133605361361107) (lf 545000433883217976)) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (lf 67624059232299) (lf 123709622395033) (lf 3178821)) (node (lf 417827) (lf 680003) (lf 15101206689) (lf 10201563160)) (node (lf 11879686315) (lf 14832738507) (lf 1067481769849749676) (lf 16107462768)))) (node (node (node (node (lf 109961364504713) (lf 105565330604086) (lf 109961364504713) (lf 109961364504713)) (lf 97318524510351) (lf 113813078204559) (lf 16175177905)) (node (node (lf 118208171548823) (lf 126457662455886) (lf 118208171548823) (lf 118208171548823)) (lf 65424767508503) (lf 48934106587207) (lf 563017031416119356)) (node (lf 87421510402190) (lf 68723839311925) (lf 120410617757850) (lf 3309935)) (node (lf 100617059377319) (lf 47834057990151) (lf 65427854647335) (lf 10469998620))) (node (node (node (lf 43433863553039) (lf 13087752250) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 62128917192721) (lf 133605831098546)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 118761685926086) (lf 2040001)) (node (lf 53328528777233) (lf 4362592303) (lf 123709890863261) (lf 117657408552976)) (node (lf 12416589993) (lf 14027399367) (lf 136905372803303) (lf 131951999451166))) (node (node (node (lf 79724190736521) (lf 123158187999296) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 8855378520966094717072) (lf 7986896999)) (node (node (lf 120407194837147) (lf 15435874405) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 88521223381137) (lf 292768064398032928) (lf 1843297) (lf 105563317338136)) (node (lf 129204361732267) (lf 129206509478091) (lf 1062978719843958954) (lf 14362632278))) (node (node (node (lf 117108525703317) (lf 1876163) (lf 117108525703317) (lf 117108525703317)) (lf 1089973376486105250) (lf 1089990970819895490) (lf 136905641107641)) (node (node (lf 8117414157133615939724) (lf 15436054630) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4501284810151336165402) (lf 1794139) (lf 3342661)) (node (lf 1466531) (lf 1728707) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 12685025453) (lf 15906513101) (lf 7584211023) (lf 1015843)))) (node (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 114363102445710) (lf 64329148424243)) (node (node (lf 117658348617879) (lf 136353267253326) (lf 117658348617879) (lf 117658348617879)) (lf 4353710855362368126998) (lf 65426915254295) (lf 1007727)) (node (lf 35736342749213) (lf 106115557187765) (lf 68725987057755) (lf 3187075)) (node (lf 819750800968704162) (lf 127007486189767) (lf 4353927053985891008550) (lf 100066161770526))) (node (node (node (lf 43432789794823) (lf 123157785346106) (lf 43432789794823) (lf 43432789794823)) (lf 106114751783085) (lf 114912858316945) (lf 68727597867093)) (node (node (lf 7969822190145161576584) (lf 128657491050586) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 118211594469526) (lf 136355549806784)) (node (lf 53330676293657) (lf 4228341791) (lf 995415378645057692) (lf 126453501706256)) (node (lf 15637881001) (lf 14564335817) (lf 9150666052579048063176) (lf 11678277678))) (node (node (node (lf 7674566190327676371080) (lf 128655746220096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 63228026200147) (lf 7986798647)) (node (node (lf 119857371906203) (lf 16107044965) (lf 119857371906203) (lf 119857371906203)) (lf 106115288604825) (lf 123709622509769) (lf 3244331)) (node (lf 123705863938193) (lf 12953559201) (lf 436900847076114464) (lf 119856968712216)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 68727060930667) (lf 15033720928))) (node (node (node (lf 17044108140563) (lf 15705071722) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 7852466261) (lf 1121530463204868280)) (node (node (lf 17044242358287) (lf 15704490090) (lf 17044242358287) (lf 17044242358287)) (lf 102816351084699) (lf 4501428942933745877066) (lf 3293515)) (node (lf 1417379) (lf 1646787) (lf 8634112179769926238370) (lf 13087506460)) (node (lf 1433647) (lf 61028331806795) (lf 7449960495) (lf 105564793733166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ffa486c471096d 0x1cc2487c2310476 0x243e487872b045e 0x10ac2fb85470811) (w 0x17d42fb88969223 0x202c024873e9227 0xe3248ac5f50bf2 0x108c20e4917877e)) (q (w 0x10841db841c9233 0x247632885989237 0x202e47885f91015 0x202c2fa8603101d) (w 0x247e11683569017 0x234a490c1910b3d 0x402491c8cb0b66 0x4b419c892581a6))) (q (q (w 0x23143dd884b0a86 0x233c26a8768924f 0x10fc20e49299206 0xc0a496c0491257) (w 0x8ec1ab492f8186 0x24ce15f866c9263 0x169a49ac0d3107d 0x139c1c649378afa)) (q (w 0x16cc328866a89cf 0xcdc19a87fa9273 0x24f616483569277 0x24fe09685490ac1) (w 0x1cfa4a0c3390209 0xac24a1c8f1086e 0x17d435849458362 0xcd415f829c928f)))) (q (q (q (w 0xabc0c7859a9293 0x25361ed850e9297 0x143a4a7c1b50b85 0xfb448b495188e2) (w 0xa4aac41f12a7 0xe323f5c87f0fd6 0x8924abc43f088a 0x9c4180495983b6)) (q (w 0x2576117835692b7 0x151409680911249 0x257e1c7841e924b 0x19aa4b0c07d0561) (w 0x4f42b049638b62 0xcf43ff4965886e 0x205c1a187a292cf 0x1a3c348883c92d3))) (q (q (w 0xccc19a881492d7 0x194432988aa92db 0x17cc2fd88f092df 0x23d432e88b292e3) (w 0x34c081496f92de 0x20ba4bac12d12e7 0x20724bbc6530cc2 0x25e64bb88b30caa)) (q (w 0x209a4aac9550841 0x23d24bdc6510caa 0x25ee4bd882f0cbe 0x1cea4bec1cd041d) (w 0x1ff24bfc12d0252 0x15824c0c3370666 0x20fc4258983898e 0x5dc00149859076))))) (q (q (q (q (w 0x26260a98114930f 0x99c368871f0dcd 0x26c08b46e782f6 0x12ec246862e9317) (w 0xc441a8498d88da 0x2646145864c931f 0x12f24c9c22f0419 0x16724cac3b7077e)) (q (w 0x16cc33849978b66 0x24be184892e9333 0xd0c09380830209 0x267614082729337) (w 0x267e096831106a5 0x4524d0c3630229 0x6742d449a382aa 0x269e04b8114934b))) (q (q (w 0x44a4d4c0970221 0x1f5c00149ab8096 0x1f0c00149ad90da 0x222c00147c39032) (w 0xccc1aa49af8ff2 0x26ce2a587aa9363 0x21324dac33b0f41 0xa4dbc83d0d0a)) (q (w 0xa3e3c8370f8e 0x3643edc8710fb6 0x1f2c00149b98f8e 0x21cc00147cb909e) (w 0x1b3437b49bb8fbe 0xe324dec6d906fa 0xe8c20c49bf8882 0x26fe29689be9383)))) (q (q (q (w 0x26b2273c4dd09cd 0x25c4e1c9bb0a8a 0x271e0a68111138b 0x22d24e4c43b0719) (w 0x22324e5c7bd0aa6 0x1ea24e6c7a70aa6 0x27364e685550aa2 0xe343f1c7e30005)) (q (w 0x27462a889ac939f 0x274e1ba83770a1d 0x242a4eac25f05e9 0x206a4ebc8b50ca6) (w 0x205a4ecc89f0caa 0x20c24edc8530cc2 0x67415a49dd8cc2 0x2074263882e93bf))) (q (q (w 0xafc46949e19042 0x234a4f1c82110ae 0x6324f2c8a50ca6 0x23b43fc8813047e) (w 0x27a6025822093cf 0x204a4f5c6810d31 0x6324f3c9e7048a 0xdf23ebc8a90fae)) (q (w 0x1fe40c649ed8dde 0x194c42547f991da 0x194c3dd49ef9076 0x13c44bc49f18f52) (w 0x19543dd44f189c6 0x17dc3d349f38f3e 0x1b3436c49f58f6e 0xcd43cf46cd82f6)))))) (q (q (q (q (q (w 0x26ec2a187da8db3 0x20fc2a2883a93ef 0x5cc0bb82b493f3 0x27f606d87da93f7) (w 0x27fe1b98377097d 0x1f0a500c3410ffd 0x28163e58a03866a 0x2082503c1db0bb1)) (q (w 0x218a504c857066a 0x2192505c8650c9e 0x234a506c8170caa 0x107a507c8210caa) (w 0x11842804a11873a 0x28561b983a89427 0x1ec63d885531151 0x25ac4228693117d))) (q (q (w 0x21ec2fa888292d7 0x1e7419f87fc942f 0xd1419e87a09433 0x39c03d4a199432) (w 0x26ce4d987a881cf 0x26cc2a9854f1145 0x1edc2f987b49367 0x28760ce85ac9437)) (q (w 0x287e3d2855310d9 0x1ed2510c19d0449 0x1e5a511c7a70bfa 0x1ac2512c311061e) (w 0xc6c47f4a278d02 0x18144284a298f1e 0x16ba3ffc7ff1457 0x22ca516c37306f2)))) (q (q (q (w 0xa517c7bb0aa6 0xa3dfc7bf1002 0x27ee4ff880193f6 0x1f5643587d50005) (w 0x1ee4518c5750f69 0x28d6142807a9467 0x1f7e3ef85490f35 0x28de3c380c7116d)) (q (w 0x28e62c685930c5d 0x68251dc3450421 0x17d447c41a182e6 0x195c4584a3d8bf6) (w 0x9ac1804a3f8cba 0xfb422c4a41863e 0x290e20f8421077e 0x291647c85ff101d))) (q (q (w 0x29142fc85f31019 0x20142638810901b 0x29162ff88cc900b 0x148c45b4a47900e) (w 0x17c2524c78711aa 0x19ba1fbc59107ee 0xc6c1a94a4b8c76 0xc540e682f6949b)) (q (w 0x2946357891e949f 0x442529c26505e9 0x295e04b8a558286 0x12e61b983770971) (w 0x19ba52cc45b0c45 0x177c34a4a5b89aa 0x297e2ef85cc94bb 0x17ba530c423083d))))) (q (q (q (q (w 0xa2418145ef8b22 0x7341094a638502 0x299e35786ab14cb 0x1b44534c71f0d81) (w 0x19b2535c17b0002 0x18ec3dd4a6d8b62 0x189c250829e94df 0x217a250c6af0d42)) (q (w 0x1ef2538c8fd057e 0xc544f54a6f94de 0x1b0c360800094e7 0x1b0e1608a5a8d83) (w 0x1a6252dc5df0d35 0x18ec3134a758c76 0x29e616082a094ef 0x1db253dc1ef03c1))) (q (q (w 0x173a53ec2bd057e 0x110c1c64a7f8aea 0x2a0e0c882129503 0x1a62542c5190d29) (w 0x45a543c529062a 0x16342c04a8980fa 0xf6c210458182f2 0x128631d84a09517)) (q (w 0xd5a546c1910421 0xc3c1a94a8f857e 0x882549c6af1523 0x99414e4a9583b6) (w 0x2a5e15f87a2853b 0x2a6642782bf110d 0x1e9254dc2650c51 0x1f7c00189bb0a92)))) (q (q (q (w 0x2a76041829e8fbf 0x6445334a9f8582 0x7c40fb822094cf 0x2a8e0d782209543) (w 0x2a964dd85470fa9 0x158a52cca590a25 0xddc28b4563886e 0x1c7c3814aa786ea)) (q (w 0x2aa631d88a08e07 0x26fa555c8870005 0x12c3df49bf8a56 0x2abe2d88670955b) (w 0x1d0a498c6af1261 0x8bc558c80f045a 0x243c5584ab383fe 0x2ad635389989563))) (q (q (w 0x107a55bc6390cd9 0xb04432456f8ade 0x137c1ce84bc9573 0x15b62b681109577) (w 0x10824a2c9450341 0x14b428a4abd8746 0x2b06296838c957f 0x19b2561c3150ef9)) (q (w 0x122c1c64ac58b66 0x2b261ce8418958f 0xe32565c3b90975 0x188a566c4d909be) (w 0xfbc2894acf8c76 0x2b4e2ee869495a3 0x166a56ac52b1581 0x15ac0894ad78322))))))) (q (q (q (q (q (q (w 0x2b6e132862695b3 0x215a56ec411096d 0x1a8434d4adf8d6a 0x272622089c895c3) (w 0xdcc28b810f0841 0x1124023841a95c7 0x2b9602584208837 0x67a573c4470831)) (q (w 0x21ec51685a7036a 0x1d6444382c1156a 0x25c26084e11032 0x1f444ff84b70136) (w 0x2b9c441837906e6 0x21c42a5886d15ca 0x152c4d642c186e6 0x251415a4ae98fb6))) (q (q (w 0x1d643a7800295d7 0xdd41bb82c08e9f 0x453486ee8583 0x98c53546ef86fa) (w 0x16cc56b426184c2 0xa3e147864c84c7 0x98e35586a704c5 0x1f520bec17d0005)) (q (w 0xad2534c7db0a9a 0xadc1574aed84e2 0x22a42a8889495df 0x27464e887d49153) (w 0x5ea578c271060d 0x154443549bd937a 0x154439a4af390da 0x154444d4af58e6e)))) (q (q (q (w 0x1abc1ab4af7915e 0xddc57182c095f3 0x1abc15142c186ea 0x1a6a571c1910d4e) (w 0x16342bf4afb8a46 0x14ec1c5853c8aff 0x14f621b85608a77 0x18ba57ec4710975)) (q (w 0x11bc2898aff891e 0x2c0e35183529603 0x144a582c3db0831 0x2b2c25f4b078a5e) (w 0x2c26019872c9597 0x2ac611382211561 0x145a585c0c30201 0x19543614ad195a2))) (q (q (w 0x154c04281008d87 0x2c3e1388636961b 0x2c4619f831105e9 0x1bba589c64f0d61) (w 0x143a58ac3cb079e 0x36c1814b1787be 0x17dc215840a9633 0x17cc2ef85c89637)) (q (w 0xef400d4b1d8d06 0x34c19f8100963f 0x2c8e06985029643 0x1176231845d0ddd) (w 0x118e27784eb0719 0x1a3c1e680c70a05 0x13be1e685ce89d7 0x402592c0350205))))) (q (q (q (q (w 0x19c2593c33f018a 0x19a594c5b309aa 0xe8c25f4b2b8036 0x1a1428f8502965b) (w 0x2a8e5518224965f 0x62598c6bd0661 0x2cce05d81bd837a 0x45259ac6510d61)) (q (w 0x2ce60238b378296 0x44a59dc2710c61 0x10b42054b3d81aa 0x4125a0c035167f) (w 0x2442554b43806a 0xd0c0488100968b 0x66c2dc85a8968f 0x2d2e21385609693))) (q (q (w 0x15725a6c4d50ab9 0x10b42b04b4f8a3e 0x2d4e1ca84aa96a3 0x15725aac51f0d29) (w 0x2d660908b578a52 0x1ac237bc6f706f9 0xd0c3fd4b5b8d0e 0x24762d9891c96bb)) (q (w 0x1ac254ec3431539 0xe542044b5f8d0a 0x2d8e09f855c96c3 0x2c425b2c2db0cfd) (w 0x4b41a94b1181a6 0x2da61d384b696cf 0x10625b5c6390d29 0x68415743a98752)))) (q (q (q (w 0x2dbe215855a96db 0x14025b8c31105e5 0x153c3584b7381a6 0x2dde16882ae96eb) (w 0x18c25bcc19b0b51 0xdf25bdc64704da 0x253c2d746f38de6 0x150c5af494f8b4e)) (q (w 0x19de33b82b096fb 0x1ac25bfc0d305f1 0x6d42e04b819016 0x12fc04c84f49707) (w 0x1bd41be4b85896e 0x2dd63428b748deb 0x18bc31b82870c99 0x2e2601a840a970f))) (q (q (w 0x24425c5c51f0abd 0x1a4c5914b8d872a 0x1a4c06485029647 0x124e03b8492971f) (w 0x2a4a5c8c4d916d1 0xf742e94b938262 0x1e765ae879c972b 0x12da5aec3230605)) (q (w 0xe3c4884b978746 0x2e6e1c7840c9733 0x16025cec2bd06ad 0x5e42bf458186f2) (w 0x9de0bb82768aff 0x11ca0cfc173033d 0x164c325447386ee 0x160e0bc85828c97)))))) (q (q (q (q (q (w 0x9d21d2c3730749 0xddc23b427582ee 0x7760ba81dc88ef 0x77a0f0c17503c1) (w 0xdd41ee41df82ea 0x11d61bb847487bb 0x68a23cc37708f1 0xdcc1d341a382e6)) (q (w 0x9ce0bb8272874f 0x19324c8c5931321 0x5d40f1464d8b26 0xf861ba83e083c7) (w 0xf8a1efc37507bd 0x245448943e386ea 0x254e1ba8952922b 0x17022dfc58f0b7d))) (q (q (w 0x163c2e145c18b1e 0x17c62c885f08b87 0x26722f6c5910bd9 0x5d453d417782ee) (w 0xa3e247828e933b 0x16d20e8c16d03a1 0xdb41e945878b0e 0x74e0b681d287a7)) (q (w 0x9a22dac58b0c85 0x5bc133426982de 0x179e2c485e684cf 0x119a234c36f08d1) (w 0x5b40e7446786de 0x6560b58194839f 0xe6a0c9c16b0325 0x5c42bc436b86d6)))) (q (q (q (w 0x15de0b885768737 0x266a2bcc1710af5 0x153c590457b8a92 0x266e2a18b2e8c87) (w 0x2aaa53dc333131d 0xd1c55847f58fea 0x25d62a489749557 0x2492373c16f0dcd)) (q (w 0x194c25049258686 0x293e3438a4e8943 0x267a0bac1750005 0xcec151499f8672) (w 0x2a7e1a18a9e9563 0x12aa597c343053d 0xdb458a4b9f8a8a 0x2c5634284fe86db))) (q (q (w 0x2d3a592c5551649 0xdbc22e4b4f8a86 0x2e862a4810088bb 0x2d125d1c5430a01) (w 0x5fc0014b458cc2 0x2e9633086b082ff 0x2364c6c90001 0x1b1400046cb8d96)) (q (w 0x636380008d8b 0x5ea363c6d102f5 0x1b540bd46d18da6 0x5ee36b817a8da7) (w 0x181a1bec6f106f9 0x1c7c37c46078e2e 0x1b5e38f86da8dab 0x1b42362c7210d89))))) (q (q (q (q (w 0x1c841be46d18e42 0x1b4e38e86d286fb 0x236dc71d0de5 0x1c2c37f40018e2a) (w 0x1b2638586c88de3 0x1b8a379c70b0de9 0x1bb437546e38dda 0x1b2e37686ca8dd7)) (q (w 0xa0b9c1730005 0x5e400141818302 0x5a60b4800282f3 0xa376c7cf0005) (w 0x1e6c00146f58fc2 0x1bfe3f380028df3 0xa385c7f10005 0x1dd400147158fde))) (q (q (w 0xe39480028e2f 0xe6a0c6c7d10319 0xdc42bb439b86e2 0xdc61b885788aef) (w 0x15da1cdc5850735 0x16141b845778b0a 0x15e643b87e286e3 0x160a2bfc3790afd)) (q (w 0x164c14745838b1a 0x5e61bc8178851f 0x1bb20b4c7cd02d1 0x21d437a436986d2) (w 0x63643b818c8ddb 0x1bfa37ac7a50df1 0x221438546f990f6 0x1c2e44187148dff)))) (q (q (q (w 0xa38ac77f0e2d 0x19544a440038e66 0x1c762a98b468e2f 0x293a38fc33f12e9) (w 0x151c58d4721867a 0x1dd62a78b228e53 0x2d123cdc12b1649 0x194459447cd8aa6)) (q (w 0x1f464fc89848f9f 0x1f862fd83cd16c1 0x5da3f1c5fb0d61 0x1a3c35847e7854e) (w 0x1fc61e684fe8fdf 0xc1c18181f103bd 0x21de497850090eb 0x26c2497c2ed0b99))) (q (q (w 0xf3428249498622 0x261636486e892eb 0x2bfa4fcc3d50751 0x121c31b4a4f890a) (w 0x2445974aff8c62 0x2c8e1e68b1c9637 0x1ac23f7c5fd0fdd 0xf8420c4b298bfa)) (q (w 0x2d1e18c86cc968b 0x13aa57dc31515f5 0x10bc5c44b618a46 0x2e9e4c386329713) (w 0x1ac25d4c45b0c65 0x2440824bab8caa 0x30c22d8512975b 0x2c360428b0d0952)))))))) (q (q (q (q (q (q (q (w 0x10725d7c3ed0a1d 0x15d43114bb1955a 0xdb6232836c9767 0x2c52232c5730c45) (w 0x3242804bb5879a 0x2ee618d8698976f 0x4025ddcaad0225 0x7d42f84bbd80fa)) (q (w 0x174c5e0c5db177f 0x2f162fb86b09787 0x25825e3c07d0979 0x193c525496184be) (w 0x2f2e16489989793 0x179e2f386f30e25 0x257a389c63b1271 0x1ac24afc4ab005a))) (q (q (w 0x1a045894bcd8d12 0x2f462f986b0979f 0x269a5e9c68d0d61 0xb244984bd5829e) (w 0x17f41e6840897af 0x29ce2918a7297b3 0x178e2f285e31379 0x4124dec4610c45)) (q (w 0x1bf41b54bdb810a 0x30c28946fd8d96 0x2f7e061851497bb 0x1c725e1c3db1785) (w 0x1e407c4be18186 0x2f9622d87f097c7 0x13fa5f3c0970975 0x116c25b4be988b6)))) (q (q (q (w 0x244648884ff071e 0x169a5f5c477096d 0x25c25e4bed8742 0x2fc62be8b8697df) (w 0x12f25f9c57d0ba5 0x1c3654bf58742 0x2fde20684090042 0x1294255806f08d1)) (q (w 0x11a45fb870697f3 0x11a625284ab00de 0xf4a5fdc8050ac1 0xf4e20684090042) (w 0x1a625fec3a1096d 0x18ec52e4bff8622 0x300e00981c29803 0x16a2602ca350179))) (q (q (w 0x1582603c5af0776 0xfbc5ca4c098856 0x9d25cac57d17e6 0x302e18383050506) (w 0x29ea606c987060d 0x2fa2607c239058e 0x19a434c4c118792 0xb1c11c83508cd3)) (q (w 0x1a64320863f0bc6 0x7642f84c138d36 0x2faa60ac5db0ba6 0x41260bc3870742) (w 0xf7c28a4c1980fa 0x307613882ae9837 0x1c6a60fc3cd0815 0x14a42af471b8d9a))))) (q (q (q (q (w 0x308e15b83529843 0x309629985310719 0x174c2ed83f9177d 0x1b4c36f81d0977f) (w 0x1b4e215855e83a3 0xad4159828104ed 0x309e26085608dbf 0x45c25e802d1735)) (q (w 0x254e24189529853 0x139627284db0719 0x174c2ed85eb03b9 0x30ae2dd85a68bd7) (w 0x1c725f6c5bb17d9 0x245a5eec45b17ba 0x143a48bc48b07ea 0x9d41804c2d88ea))) (q (q (w 0xdb622f836c985f 0x18c2618c0c30221 0x34c4cd46778cee 0x30d61fa838c9867) (w 0x2f7a61bc5190d35 0x9c41814bdf8a32 0x2ca63418b289873 0xd5a5f6c57d17d9)) (q (w 0x5140894c3b8232 0x30b261fc047187b 0x30b65e18bbf0716 0x1292620c3a30b4d) (w 0x120c4a64c4388c2 0x311e0fa81dc988b 0x8f611e86d10dc9 0x1b4621b81370abd)))) (q (q (q (w 0x30b2372c6890fc5 0x309428a47e387b6 0x1294007836a985b 0x122c622400f8952) (w 0x31261cf8418988b 0x1a524f5c63b13d5 0x182e31d855b0c16 0xaca373c2790dcd)) (q (w 0x1c642da4c4b8342 0x1c6c2da47198de6 0x9fc23f87188b6b 0x24aa13fc69b0d2a) (w 0x12bc20c471b87ae 0x31361eb84189257 0x2b22540c43d1501 0xf2458a4ac98886))) (q (q (w 0x31460488642989f 0x9ca629c39d1689 0x257c0824c558506 0x17ae2f58bc292bf) (w 0x11da62bc63b0cd5 0xf144a74c598906 0xe7c6154c5b8b4e 0x317623084a89857)) (q (w 0xc0a5f7c4e717dd 0xe744864c5f930e 0x318e1ce84b698c3 0x2ac2632c5210a05) (w 0x14a434c4c6784ca 0x31ae04a811498d3 0x19c2636c6a91495 0x11c08a4c6f8d52)))))) (q (q (q (q (q (w 0xf140dd85c298e3 0x190431f85e298e7 0x18fe21b855e8bc7 0x20a263ac5450ab9) (w 0x17f440d4c778d1e 0xe8c4bd4c799052 0x138c25e4c7b92f2 0x31fe164882e98fb)) (q (w 0x309e2a38c270975 0x12f2640c1db060d 0x15f42ed4b9b9736 0x321618d88309907) (w 0x31d2643c4d50a79 0x15142b04c758992 0x1a1c40a4c898992 0x296e3418a5a9917))) (q (q (w 0x1b2a646c22f06a9 0xd4a647c0cb019e 0x1a62648c2c5062e 0x9f618b835304fa) (w 0x324e114822b0d8d 0x325606680d10d91 0x325e29b85350719 0x3266114822b02f5)) (q (w 0x24b25e9c65717a5 0x36c28b43d787ae 0xc141418306925b 0x14dc64287789937) (w 0x327635c882a990b 0x18ba64fc0d90609 0x882650c48d0906 0x76c1824ca3849e)))) (q (q (q (w 0x329e1168948994b 0x892650c57d1941 0x2b02654caa30346 0x26741124cab8916) (w 0x93c111499d8446 0x3540a48112995b 0x32c6025841e995f 0xc02659c3ed07c1)) (q (w 0xfc41ee4cb584de 0x32e62ed8cb78baa 0x17c03181b9163d 0x32f60da81a29977) (w 0x2f065f9857d1781 0x191e13786470c61 0x32fe21585470ab5 0x87a660c6a90cdd))) (q (q (w 0x196462e4cc38332 0x33161e6850298bb 0xd4a663c39f0719 0x13a43b04cc98d5e) (w 0x1dc2665c2bd13c6 0x7342e54ccd826e 0x110e2218418999f 0x1abc668c2bd06a5)) (q (w 0x3356141833099a7 0xc3c6694cd783ee 0x336e06d8c5e99b3 0x30d21afc35f18bd) (w 0x30d628b8515090a 0x60c0f04cdd876e 0x337e4ce8ca90346 0x18dc317828704e5))))) (q (q (q (q (w 0x32ce659841e99c3 0x15d42cf4ce395ca 0x107c4a984bc8b3f 0x12ec1dc83a692a7) (w 0x11c431b4ce5897e 0x18bc143863699cf 0x7a45354ce988e2 0x33a4139863683d3)) (q (w 0x8ec4a4427388e2 0x158e26a856299d3 0xaca675c09b13f5 0x26c4d64ced833a) (w 0x1abc53e835299df 0x1b0e31d86c299e3 0x33ce0ba81730449 0x33d61b9837515c9))) (q (q (w 0x33d467bc04b19e5 0x33ee3ef8aa519f3 0x169c2d781b5033d 0x33fe09f8b9c99fb) (w 0x2302680c13f0ebd 0xe3c2ce4d038d76 0x33660988cd89a0b 0x24c2665cccb1041)) (q (w 0x4ec57c4d078276 0xc7c13a4af9845a 0x174a684c305060e 0x1fd2623c5db188e) (w 0x1f1a361c9af0d86 0x1adc3614d0b84ca 0x9cc37f4d0d8f86 0x270c688c1791a1f)))) (q (q (q (w 0x43c68683071a27 0x5d43ef89f71376 0x27dc0878aa7130e 0x26c4e14d0d8fbe) (w 0xe8c2d74d158fbe 0x2ab452880029a2f 0xaf4528c7df008e 0x34343e5813f1a33)) (q (w 0x2a9468a87c31376 0x34344e2874e9a1b 0xe7400c49c58fbe 0x1fd427484bd017e) (w 0x50452882b7057e 0x5f402380031376 0x29463ef89c313fe 0x1c543fa863b150d))) (q (q (w 0x35c35b8d130f8e 0x1f2c4e389af01b6 0x27dc35087c314a2 0x27143ef8aa51376) (w 0x27144e1874f13f6 0x9741738366938f 0x1f2c35d86b7065e 0x1f0c06d80d71a32)) (q (w 0x5fc0c0811113f6 0xc4ff813d02fa 0x27144e380a51386 0x33ec3ef8aa5008e) (w 0x1f7a173c9bb13ee 0x10724e2c2e7022a 0x1b0a4e3c42119ba 0x9cc25b86ff09ca))))))) (q (q (q (q (q (q (w 0xf5408980db0a1a 0x1b0e0bc87c30842 0x44c06d8c670f8d 0x18dc0c886ff0d4e) (w 0x1b0c1d184b50df2 0x1f0c04b874f00fa 0x1efc4c381790136 0xdcc1ba84208d87)) (q (w 0x1b0e2bc86c314a3 0x2a92543c3a10719 0x1f7c4e289c30d86 0xb9c4dd89f719f6) (w 0x1b0e1d18cfc85cf 0x176a4e1c315135d 0x270c17a49c587b6 0x1bfc13286a10d5e))) (q (q (w 0x1f1c4fd87c304e6 0x36c06b871502f2 0x9dc15849c38186 0x1b7c0d081850362) (w 0x4244e189f699bb 0x215a4e1c7df05ce 0x8bc5ce4d0d8d6e 0x270c4c587c29a27)) (q (w 0x9945714d158fbe 0xc1c13987c70dfe 0x27dc5538175130e 0x33ec03e87bf02f2) (w 0x34543ef89c31316 0x34563578d1295c7 0x270c3ef8ae3022d 0x163c62088d895c7)))) (q (q (q (w 0x5e467e4d198b1a 0x262c37c8d1b8746 0x270c3ef8ae319f6 0x2af44a98b2c9317) (w 0x12bc4aa49538746 0x6442ce49c38906 0x166e2ba859a8b3b 0x2a92571c3a30b59)) (q (w 0x13044b1498b9316 0x27164e287ea92c7 0xc1c37c87c714ce 0x5d455687c30d86) (w 0x33ec4fd898702f2 0x4344ff810b005a 0x1f7c4c58aa505ce 0x265462942e793ee))) (q (q (w 0xb9c4d647df870a 0x14a42b142e78a8a 0xb9e17389ba8a8b 0xaba250c2650941) (w 0x121423a4563930e 0x27de2db85a89317 0xb9a533c08714f1 0x15bc1734a798d7a)) (q (w 0x2a962a587da8adf 0x2ece35086a71765 0x33a2629c6b905cd 0xafc53d4cfb826a) (w 0x347e3578a4c9a3b 0x189249ec6af1279 0xfc42ed4d218aea 0x10c3934d238baa))))) (q (q (q (q (w 0xcc39a4d25806e 0x205a692cd250f4e 0x233a49dc93b1402 0x280648288c1169e) (w 0x349e1a283410f3d 0x2152694c0430209 0x19842544d2b969e 0xa40334d2d8122)) (q (w 0x1e8c09587309a5f 0xf6455f4d3190ae 0x34ce06a8110957f 0x20e43d380c50f01) (w 0x17a62f485d49a6b 0x34de40f86611145 0x1e8a5b8c68716e1 0x319269cc8510086))) (q (q (w 0xc1a632c6af0d46 0xcec3e34d3b81b6 0x26d43cf4d3d8f86 0x29ce31d8a72936b) (w 0x5d469fc173043d 0x8826a1c18d1a83 0xf343944d4585fa 0x35262308ba29a8f)) (q (w 0x352e0ba89870601 0x1e72632c3cd18c9 0x2e1c13a479d9a4e 0x7541bb83830602) (w 0x15e40bc8d431a96 0x1f0c1a08d3d0f7e 0x35361a187c29a4f 0xb7c1b083591a4d)))) (q (q (q (w 0x349e16982dd05c6 0x1b664b483390db1 0x11da4b4c4610c4d 0x14262848d4f890a) (w 0x296a60fc42f183d 0x354e18d8d518a46 0x355637a83390f95 0x1ab460f4d579a4e)) (q (w 0x2bfc4c84c1f8d5e 0x14a44f54d598c62 0x349e69387ca9ab7 0x87a6aec51f14b5) (w 0x1ae442b4d5f8346 0x358e216855e9ac3 0xe924b3c9671065 0xf344cd4d65980e))) (q (q (w 0x35a629189ea9acf 0x214a6b5c57d0b5d 0x16a26b6c85d072a 0xa241804d6f8afa) (w 0x6dc0d8821e8513 0x35ce1c785ae9ae3 0x35224c1c42d1305 0x12142394d498d46)) (q (w 0x75455083049aeb 0x26b44c189ba9aef 0x4444fd8119029e 0x2ab43ea87f50006) (w 0x355c3578117008a 0x260e16d8d27066e 0x1ab461486af17f5 0x201c21681190d5e)))))) (q (q (q (q (q (w 0x1cac5568803029e 0x44405981110296 0x349c19b8d5705b6 0x1f0c6ab81171306) (w 0x1f0a059cd27066a 0x355c0598803812a 0xa22059cd27066a 0x280c69342898502)) (q (w 0x10b421b889a9307 0x147c29087969407 0x1f1c63289fc97f7 0x30c3f587d50e2a) (w 0x35e619987c69853 0x89455082a50602 0x222a550c9831a4e 0x2e444284c11792))) (q (q (w 0x35400c8b0f00f6 0x1f1c1bf83770706 0x42c0bc817f0fea 0xccc15b8aa1008a) (w 0xb6c16680b31a4e 0x355c4c1809505ae 0x2ce19b87be80f7 0x200203dc07b1a4e)) (q (w 0xb5c166807b031a 0x1ee6ab8983012a 0x349a400c18d02e9 0x7543df4aa19af2) (w 0xcdc4008aa11793 0x260c16b82cd1a4e 0x27fc0ba407b80f6 0x231426a875e9543)))) (q (q (q (w 0x259e4c089669a4f 0x2d424c0c42f0819 0xcec40b4b518d5e 0x1dea6abc96d1066) (w 0x1f0a6bcc83f0a42 0x35f619d8d7b99d6 0x35fe366870f0735 0x1f1a6c0c6bd107d)) (q (w 0x13d425b4d7d9afa 0xdcc1c186bd0d6e 0x360e0ba837f06ee 0xf7a6c2c0450005) (w 0x5d26c3c51715a2 0x28126c4c0db154e 0x1af44dd4d8b93f6 0x33ac6c18a049b1b))) (q (q (w 0xd841104d8380f6 0x30a46c64d8f9b06 0xbac06d80d51972 0x363c02581791b06) (w 0xb845c34d8f9afa 0x9d41bb8383031a 0xc141838321130e 0x15e46758d8f14c6)) (q (w 0xb866be8d8302f2 0xb861708ceb1409 0xc125d1c51f1745 0x2cc3e54d7d8216) (w 0x360e28f89ea8167 0x24ea6c7c0db0609 0x364635b82e119d6 0x364e3df83410f85))))) (q (q (q (q (w 0x365640383411041 0x231a6cbc5291699 0x2fee5fd87850a52 0x1d12554caa91139) (w 0x31b26ccc7490c76 0x13043374c6d89aa 0xb846758d929b37 0x20ac1a0880e9b3b)) (q (w 0x367e35b8810901f 0x1cae39583410e59 0xf2e1e783cb08b9 0x30a21e7cd4d0de9) (w 0xdd41c08cf5182a 0x93435e8cf31376 0x1176089817905d6 0x44c22e8d4506cd))) (q (q (w 0x260c22ecd930f96 0xc7c0c68c0c9a8b 0x8fc1228217060a 0xe0460a887e9a9b) (w 0x14a40be8a5b06ea 0x1c2c4d789bb1a86 0x1af41848321063e 0x5e46a683670d76)) (q (w 0x32e463287ea9b43 0xd9c35e82fd1376 0x368e06187d502f2 0x1c2c65c8c1f0fd5) (w 0x27f46d1824d042e 0x5e43ea8da101b6 0x260c5028d850e2a 0x35146c9804b005a)))) (q (q (q (w 0xf3c3e183350e9e 0x35341918366842f 0x85c6c980d5140a 0x1bd24c1c74f1306) (w 0x260c1e74c1f8686 0x2e2e21b8b8a9307 0x85c4c18b3d079d 0x260e6a68366842f)) (q (w 0x367459ec0a10221 0x281419181131306 0x85c0528d9301aa 0x35160ed8cb89307) (w 0x1c2c3fa85451375 0x1aec35b86bd135e 0x364c6c28715025e 0x28140898983042e))) (q (q (w 0x353619a87ca8a8b 0xdd46d0caad19e5 0x76c0bc85db1972 0x18e45d44cb983fe) (w 0x364c65c87ea9753 0x117265cc54501b6 0x364c08780a105c2 0x28141a38217014a)) (q (w 0x363210bc5451306 0x30c02587d518ca 0x1172170c0db0fb6 0x1c5410b82e11342) (w 0x151450283471972 0x215210bcd931306 0x20c2170c81f066a 0x1cc222ec867066a))))))))) (q (q (q (q (q (q (q (q (w 0x14fa2a2c72d066a 0x29224c1c385070e 0x296c45049a197f6 0x2fee52d88c09493) (w 0xf3a632c6af1b2d 0x27425d4217842e 0x1134228838c9973 0x17a60eb85e89b27)) (q (w 0x35c60c181e11ae1 0x2d8a5dbc693176d 0x18a26cbc55705ce 0x114c1c64da388c2) (w 0x369606c851288a7 0x2faa2ccc6570b31 0xf142e14da7874e 0x19f633e81bf1b53))) (q (q (w 0x31326d5c51f0f55 0xee449b4dad887a 0x16f42d443c5878a 0x36be2fc86b08b7b) (w 0x6642d481bb0445 0x36ce6ac82b09b63 0x10726dac1ff19f9 0x12420e4db787b6)) (q (w 0x1a1c3de4db98892 0x20144034dbb8f42 0x212c2658754900b 0xf061e085c29b7b) (w 0x1fd26dfc33b0f85 0x1d826e0c74f0996 0x234a6e1c4c70996 0x370e6e1876d0992)))) (q (q (q (w 0x371645284d50eb9 0x18ae143862b04ed 0x115e1c3838b08ad 0x37166e18dc51165) (w 0xac26e3c3cd11fd 0x26b2315c4bb0c56 0x9dc1574dc993f6 0x1eec26a87ac9b97)) (q (w 0x1e8c3a686b70d7a 0x1adc6758dc49b9b 0x19fc1dd8b829b9f 0x12f4159862b033a) (w 0x214c6c886b30136 0x215c26a84c910ca 0x13046e7885b0eae 0x132c67588528c57))) (q (q (w 0x1af435a875710ca 0xccc1758dcd0c56 0x367a315cdbf067e 0x1d4435e880709aa) (w 0xcf4175862b12ce 0x1adc67588048c57 0x623fdc9670ff6 0x454022817306fe)) (q (w 0x1f2a402c07b017e 0xacc0cb8805029a 0xccc26087c3012a 0xcec31587fb00f6) (w 0x1f2a19dc2eb067a 0xccc19d87fb8d7a 0x6744cb87b28677 0x12f4159838f031e))))) (q (q (q (q (w 0x1edc26387a90132 0x1adc35d87ad0f76 0x26d43d18a190d7a 0xcfc315807b0676) (w 0x130435486ad0666 0x1154692433b85d6 0x6d4111462b888e 0xf8448d41bb8376)) (q (w 0x35146144805870a 0x33d408b80db01aa 0xbac0b989bb02f2 0xe542cf491b9346) (w 0x1abc35189748b3f 0x25d46a2887e92eb 0x1f0c587888508c2 0xcd41bb8cf510d6))) (q (q (w 0x362c0b98179135a 0x30c06d89fd0f96 0x246e48d81171347 0x26d60b98cf50fa9) (w 0x286628c85131341 0x25fc39381410f59 0x20ac215881a92ff 0x362e09581029853)) (q (w 0xbd2390c0c50e41 0x25f26c8c315018a 0x137c655497d8bfe 0x160e1bc85829957) (w 0xb9a6e7c37702e5 0x163c5c142c18582 0x374616987c29707 0x34b24bfc97f1a61)))) (q (q (q (w 0x152c62e4d2d8aa6 0x13ae2a684ea9a63 0x2d823f0c54d0fc1 0x153c4b94b618a9a) (w 0x310e32c8c4292e7 0x332a5d6c5531759 0x151c6044ccb868e 0x333e3488cce9ba7)) (q (w 0x2e1a6eac9d3162d 0x1a1c57d4b879472 0x375e3448c0095f7 0x30d238cc58b0e31) (w 0xcd46894c35954e 0x270e1bb89c29a27 0x27e26ecc13916ad 0x15545c449f9870a))) (q (q (w 0x376e2a585049713 0x157a27fc54b09fd 0x16242f14ddd8a86 0x2e7619a8b9c8bc7) (w 0x2f6a5b8c33316e1 0xcd467f4bdb8aa6 0x377e19b895c99ff 0x1572305c6ab0c15)) (q (w 0x6344c34de18a86 0x25ce19f89729bc7 0x2eb22a5c54b1885 0x151c3694bad8686) (w 0x310e2ff8cce8da7 0x2f12277c5fd09dd 0x15343f74bc58a8e 0x2e262fb8b888fdf)))))) (q (q (q (q (q (w 0x2f2a667c04b19c5 0x1a0c5e84bcb8ca2 0x1b9632b86e497a3 0xf825e6c6591799) (w 0x4843cb450b8a16 0x19343184ce391aa 0xf6c6dc464d95fe 0x24762fa891c9bcb)) (q (w 0x24da6f3c5190a25 0xf6c4e34de9874a 0x32f62d18cbc9bd7 0x1d226f6c6af16ad) (w 0x37b26f7c8a1085a 0xb2c6a14ded8676 0xc544f54df185a2 0x37d61f683dc9be7))) (q (q (w 0x1f2a6a4c51f1a91 0xe9c25e4df78666 0x37ee35d8df69bf3 0x1f2a4c0c3951301) (w 0xcce1998dfd8d6e 0x333c402c8051429 0x10741e48dda999f 0x3806099877c9bff)) (q (w 0x380e2d48c070b85 0x381610f8a2d02e9 0xd9c0e181f11bc5 0x25408685bf002e) (w 0x261c37a837f008a 0x88c15982af04da 0x26643d94017843e 0x1be20e1c7b70f76)))) (q (q (q (w 0x1aa43fa870b1332 0xadc1998dfb0676 0xccc6fd833f002e 0x5e6df8df71c0a) (w 0xcec19f86a90385 0x70e15b83331bf6 0xadc19d86a91331 0x26043a345bf8df2)) (q (w 0x16fc44f88f51166 0xb419986af0d5a 0x114025870b1b3a 0x88c7028dfb0386) (w 0x1bd408683668387 0xacc1578dcb0506 0xcfc17580170386 0x5e1118df71b7e))) (q (q (w 0x70e44f8b510e8d 0x16fe35786a916a5 0xaa4c0c33b18dd 0xcfc37a402b87e6) (w 0x23dc2d9890a9333 0x26844e9817296a7 0xcec357855b0a32 0x31be6fb86bd002e)) (q (w 0x3816194832b1a85 0x1af47028c6f1375 0x5c0cb8df706ce 0x1f3c3a74c6f9b7e) (w 0x363438586f90fea 0x37ec63782b700f6 0x5c0ce8df70666 0x10ac4da47cf9b7e))))) (q (q (q (q (w 0x1f3c35e89bb0e16 0x5c6fb8dfb1332 0x31be6828cb08f9f 0x232c39d842f1122) (w 0xccc35686a91246 0x36fc00b819d031e 0x1f3c6fb815102aa 0x16cc63749238846)) (q (w 0x10ac21b87470e6a 0x1ab435489231286 0x6740c783331bf6 0x37dc0a88dbf002e) (w 0x37ec38584230f9e 0x5542b088ce9247 0x46419d8dfb1bee 0x250e49186af0f9e))) (q (q (w 0x31be00b8cf502e5 0xe5435686a9132d 0x1abc2b088cb1122 0x248c08c818f0676) (w 0x37dc3e781551286 0x36fc00b8c6f033a 0x5c0e188d2802f 0x55408c83330676)) (q (w 0x31bc3e78df702a2 0x26b467789fa802f 0x5e6df80170387 0x37b2199c6bd1bed) (w 0x25943a649238232 0x1dc40ae81590e4e 0xccc3d687bd1246 0x1f3c6fb833b0d5e)))) (q (q (q (w 0xcfc6fd80170f6e 0x44200bc33d0f7e 0x14644f54333812a 0xcf619e87be867f) (w 0x22423e7c1730ac5 0x376a491c73b085e 0x1144c4494388c2 0x31be49c87b2932f)) (q (w 0x34162ea8d230be1 0x376e47985b3120d 0x9146f6c18d19e5 0x1aa43354dfb847e) (w 0x35942d74e078676 0x382635b87f49acb 0x382e4d68cef13fd 0x2292706ce091bed))) (q (q (w 0x383e46888b71a62 0xd9415982190229 0xcf400b8dbf06c2 0x26d2708cdf71332) (w 0x12ac19e8999072a 0x1abc708807d0d52 0x1af44654e138676 0x384c39f876512ca)) (q (w 0x37dc1258999012a 0x36fc19e8017033a 0x384e19d86af1c22 0x1d744b286bd1149) (w 0xcec3578e130e6e 0x36fc708809b012a 0xcf46fb824b1332 0x18ec45a433b802e))))))) (q (q (q (q (q (q (w 0x18ec4d748a59162 0x383470389658dfe 0x260415b82af04da 0x266619d8dbf1c1a) (w 0x8fc4cc818d0f9d 0x5c19e8df7048a 0x36fc7068981056e 0x26662d986f89303)) (q (w 0x380a4c0ce0d1302 0x91419d898102f2 0x182470686631bee 0x1c2a19dc33d002e) (w 0xcf400b8df7049a 0xfc42f740178676 0x1bfc6a489ae8677 0xc8418f8d42867b))) (q (q (w 0x17be04c82b087e3 0x2b324c0c2711ab1 0x132c2df4d498a6e 0x239431d88ec8b7f) (w 0x25943fa4dbf91d2 0x9ae1358de292cb 0x192a6fbc18d02e5 0x15d4314464b890e)) (q (w 0x241431d89009c0f 0x1aa43518d209c1b 0x1eac1a1881e9a43 0x384e53787b89c23) (w 0x305270ac1db1a7d 0x30561bc83750702 0x11c43174e179a7e 0x386e29486d29c33)))) (q (q (q (w 0x1b4270ec0810d95 0xc6c52d46d18d5e 0xc14193826a9c3f 0x29bc3374e21860e) (w 0x27fc1dc8ac69c47 0xc02563c4bb097e 0x7e42ea4e258612 0x6741574e279a0a)) (q (w 0x379e22d8de69c53 0x2ea62808ba90d31 0x11a2661c2451985 0xdcc1d44469872a) (w 0x15721d4c3db160a 0x76c6614e2b898e 0x38b604d8cec9987 0x1062717c1bf0ac5))) (q (q (w 0xb9a283c4b70a0e 0x5e43264e318ad2 0x64440d4e3385aa 0x5c17b4e35912e) (w 0x15d432f8ad69c6f 0x17fc4774ad78bfe 0x3143c24e398c06 0x38f608189731c77)) (q (w 0x173271fc01712f9 0x390634881cd0bfe 0x390e44883cd116d 0x2052722c69105ed) (w 0x294a723c0170682 0x34c71d4a538d1a 0x39261e687749c77 0x392e34686891089))))) (q (q (q (q (w 0x1d7604880830eb9 0x3936132865b053d 0x4de38a81370005 0x393e00b865b0539) (w 0x1dc214ec0170539 0x2072064c0c901a6 0x1d763ae8753010a 0x362a5a6cb4d0ecd)) (q (w 0x144a6c5c0d30066 0x2b1e2388ad1158e 0x39461db83bf1219 0x2d6a729c555081d) (w 0x2441504b5b802e 0xbd600b82f49cab 0x19d64c086751675 0x299a72bc2cb1c65))) (q (q (w 0x4941a94a678322 0x185c7134e59857a 0x10c51d4e5b8baa 0xa429c4a3b8c0a) (w 0x2502078c0f501e2 0x118456d4e5d8066 0x397e19c86f495b7 0x1ac2730c3450de9)) (q (w 0x16400c4e63802e 0x243c43040598786 0x29ec42f43c39566 0x17fc44c490f91fe) (w 0x177c6214e658c0a 0x1d9409287b29887 0xc04152821e9ccf 0xddc1c18b869cd3)))) (q (q (q (w 0x85c41c4e6b86f2 0x9c43194e6d802e 0x39c60228ca29cdf 0x39ce1ca86010819) (w 0xd4273ac6930a05 0x39de354830b058a 0x34c73cc0330205 0x39f60aa81129cf7)) (q (w 0x1a5a73fc02d12e5 0x149437941ed83da 0x2d1e18b8b468de7 0x2c3a740c0d518bd) (w 0x15c2741cc1d1b9e 0x782742c5190982 0x373c60e4e8783e6 0x149c29286f69d13))) (q (q (w 0x2c3c33a8e889d17 0x19d633a87ce9d13 0x3a0a746c19d0ac5 0x13445a54e839302) (w 0x1bce29386f29697 0x35fa0e3c1c70419 0x6526bfc63b0c82 0x3a3e106820f0012)) (q (w 0x6ee2d481bb1c05 0x9a2748c9870c99 0x35461f4e9380da 0x6747178e02987f) (w 0xf243ba4e2f934a 0x3a5e0168db69d2b 0x3a3e36386d71d1d 0x107a74cc0491b6d)))))) (q (q (q (q (q (w 0x1244ce4e9b805a 0xadc3e74e9d833a 0x3a8602281129d3f 0x3a2a751c5f316b5) (w 0x7746824ea58d96 0x199633283529d4f 0x1996332869d0d31 0x246a754c3231d01)) (q (w 0x33c360491b8436 0x3ab62fa8b5a9d57 0xd4a2dec1990b79 0x1e0a757c311002e) (w 0x146434c4eb1818a 0x18dc57f84729d67 0x71411382209d6b 0x3ae615f8eae9d6f))) (q (q (w 0x27e275dc02d0445 0x63c10e49f98876 0x63c03e8ab09d7b 0xc5618a8d509563) (w 0x1b026a8c18f0e2d 0x5c6c84ebf811a 0x15245904d918d0e 0x3b062fa88aa9643)) (q (w 0x294a761c5fb1155 0x180c3584a53802e 0x3b1e11789489d8b 0xa6e106829b05e5) (w 0x3b2618880171845 0x390214dc0170535 0xa6a720c5df079a 0xa7214dc3110d0e)))) (q (q (q (w 0xbca103c2070d4a 0x32c755429d802e 0x3afe0448ebe9d57 0x18926a8cd51180d) (w 0x1c340bd85770c7a 0x18f63ae87a88aef 0x1a1c28f80d31751 0x39d61e68e749d97)) (q (w 0x27aa6c1c3111b05 0x193c5ad4ecd8622 0x34c4ea8eca9d9f 0x135a4eac687002e) (w 0x17621bec37d0e12 0x114a0fcc1ef03f2 0x1c4373444f889e 0xbce00b82f705e6))) (q (q (w 0x18a229c1c51441 0x5c5e944d7804e 0x1c2600b86e48dcf 0x22c2765c9610201) (w 0x1a447314ed18c9e 0x2de60df8b789da7 0x251a76ac5190da5 0x25bc7624ed7802e)) (q (w 0x3b6602189729d8b 0x65c6e54edb911a 0x63c03e82b29dbb 0x39ea76fc213020a) (w 0x18ec3cb4e7b802e 0xcd43584ee18f26 0x25c451e88ee9dc7 0x28f615f835292e3))))) (q (q (q (q (w 0x3b963418685117d 0x230a773cd2b10cd 0x19644834ee98d02 0x26141344eeb8ca6) (w 0x242c28f88c484d3 0x242c5a788c4930b 0x3bbe5a7881e9ddb 0x1572778cb4f0fb5)) (q (w 0x25943374ef39342 0xc1c0f883309deb 0x131c5ab4ef78606 0x3bee2ff8bcc9df3) (w 0x1e525d4c6851751 0x1c41344efd949a 0x8dc1ab407182de 0x3bfe21b890484d3))) (q (q (w 0x23ea774c6851dd1 0x1e02780c6830d02 0xe544904f038636 0x3c1e38e88309e0b) (w 0x2e7a58dc6611635 0x23021c8c391098a 0x17cc44d4b9f8be6 0x10ac3a14f098bfa)) (q (w 0x2422501ca030e6a 0x3ba677488c70d16 0x3c2e3028603112d 0x2332368c5290da1) (w 0x1a0c4184f0d8d06 0x3c4629e88c09e1f 0x3c4e330865d104d 0x158428f842d111d)))) (q (q (q (w 0x9041104f158aba 0x1eda78cc1d51e2f 0x1d4a78dc79f1a26 0x1d5a63fca7d18fe) (w 0x1d3255cca7d1572 0x3c7624a875d010e 0x88a777ceef1061 0x205a78fc247032e)) (q (w 0x1402790c7a30e3a 0x180c5464f238932 0x257615f895c951b 0x3c8e2ae8f230201) (w 0x157408084fb0951 0x3c9e5d6882a9e4b 0x226a794c7ef1199 0x1cb2795c6050bf2))) (q (q (w 0xaba796c747057e 0xcdc3e54f2f82e6 0x3cce3f787b49e63 0x1ce26eec51f1bb9) (w 0x1ef279ac7490a3e 0xc6c4824dab9b56 0x20041834f378f22 0x1fbc3c74f399bc6)) (q (w 0x21bc3f7887c9e77 0x3cf618d89ea90fb 0x3c8e06986931e45 0x25a22cec3950b39) (w 0xbd24b4c6a50d3e 0x1a1c4634f3f84be 0x3d0e0cd8dca9e83 0x252417b820312e5)))))))) (q (q (q (q (q (q (q (w 0x80e34980d30622 0xbde0c782b70565 0x1e527a2c21106ae 0x21527a3c7790caa) (w 0x24440f4f4992e6 0x6a41064f4b9146 0xde41b985a69e9b 0x94e12984d69e9f)) (q (w 0x389226bc6851061 0xce41ab4e25838a 0xf942814f51825a 0x2d3a1f2c51d0abe) (w 0x2d1c7454f53898e 0x1e5418d890a9eab 0x3d6622582529eaf 0x3ca7adc0d31029))) (q (q (w 0x1dc0794f5d8052 0x1a4c7a04f5f8a62 0x242c28f8f229e83 0xa5451d4f61918a) (w 0x3d8e15f8f509477 0x24a7b2c64f1139 0xce410140938d9e 0x1b3e4b082f48407)) (q (w 0x27f437f8a131359 0x3bac76888b292c3 0x140c1b685009da3 0x3bae28f88f686db) (w 0x3d9e482868311f1 0x3b94463868f11fd 0x122c24880b89dcb 0x3c163308f049ed3)))) (q (q (q (w 0x3dae48286851181 0x3db644c85df1135 0x3dbe40d82bf113d 0x3dc63e182bf0fe9) (w 0x20724eec9dd1169 0x3c4e78988ab0cbe 0x23ca7b9c5210da5 0x28fe51f88ab0cb2)) (q (w 0x3dd63dd86510f65 0x2dbc234847d0949 0x11a61ca84c70856 0x129647f851f117d) (w 0x7ee19681fb01e5 0x1ac2703c6591c0d 0x180c59a4f77941a 0x3dee090877c9ef3))) (q (q (w 0x1df25bfc1cd16fd 0xf442824f7d8a42 0x20ca1e8c68f01a2 0x7bc4004f7f8d1a) (w 0x3e0e32d879e9f03 0x3e1632d8657104d 0x23fa7c3c1210ef5 0x378c75a4f898d12)) (q (w 0x20e434888989f17 0x3e3e32a87f49f1b 0x195440f4dd19ba2 0x4ac3924f91918a) (w 0x1a1c4224f938242 0x1a44341884c9f2b 0x3e6624184f29f2f 0x3e6e40a86911051))))) (q (q (q (q (w 0x3e7642381cd11f1 0x3e7e41886551215 0x3e863da86830f79 0x301604c8c050bdd) (w 0x33367c98ccd0e4d 0x3e4e41c80430f41 0x391e10b8e470f7d 0x26da7d1c79d029a)) (q (w 0x200468249b79e82 0x3e960908b269e83 0x3e9e3d086930f55 0x3ea63e386870ff1) (w 0x3eae34686871211 0x3eac42686811091 0x205432a884a9f57 0x3ebe34288bc9f5b))) (q (q (w 0x20ea7d8c653113d 0xdd40be4eb19d62 0x3ed62fc870a9f67 0x362e3ba8d8b1e69) (w 0x218273dc12b1cf5 0x1d5a7dbc769027e 0x1d327dcc12d024e 0x240a7ddc12d027e)) (q (w 0x1d927dec82b0caa 0x20527dfc7530cbe 0x3c927e0c81f0d26 0x3e2a792c4c9010a) (w 0x4843a54f8b82f2 0x4cc3b84fc3824e 0x226a7e2cfc30e9a 0x10c5ed4fc79a52)))) (q (q (q (w 0x3f2676886b097b7 0x3f2e3ad84d5113d 0x212a662c68f1989 0x212a7e6c8c501a6) (w 0x13543914fcf89aa 0x157c7e5842d0e8e 0x4cc38a4fd18aba 0x2fca7eac74f1fa7)) (q (w 0x27ba5f9cc8303ea 0x3d8624a86531ec2 0x3f5e3b784d51215 0x1e527e7cfcf0ea9) (w 0x14a44504fd98a52 0x147c6f74fdb8f02 0x3f5a7eec5610aba 0x22d27efcfd10a3e))) (q (q (w 0x1c2a7f0c76f0992 0x3f644854fe384b2 0x3f767ef8fdc9fb3 0x39e639b8e790f51) (w 0x22327efc6530fad 0x197445e488d9f62 0x197447b4fb19146 0x194c4514fe5916a)) (q (w 0xa947014fe7918a 0x3fae5e786fe9fd3 0x3fb645786531205 0x3db64508f6d0d35) (w 0xac27f7c6d310c1 0x32c7524ff1813e 0x40421a8039007a 0x1f4c449889b020a)))))) (q (q (q (q (q (w 0x9441b34ff390d2 0x194c7044ff582ba 0x3e567cb8f949fef 0x14647308b0d0de9) (w 0xf6c6234ff79fee 0x3fee042895e9ff3 0x3ff616a86530fe9 0x3fee2b084231ff5)) (q (w 0x125435b89f116b5 0x400635d87b69fff 0x49c3d08fff0bf2 0x19aa7fbc55d1fee) (w 0x1bd2307c6950c1e 0x275a7fbcff7024e 0x22827ffc4950d6e 0x400e04281271a52))) (q (q (w 0x257e2b0842312bd 0x3ffc80181271ff5 0x3fde7308ff70f7a 0x49c7fb86b71ec1) (w 0x190c4474f619cc2 0x27c1594ff79072 0x13247b04ffb8336 0x147c7888f349ec3)) (q (w 0x3ff41388ff09e23 0x1adc24a8ed1014a 0x34a47fb4f619ec2 0x157428c8b0c9fe3) (w 0x223a586c4c9024e 0x39845864ff79a52 0x2d3c7fb4b0d9ec2 0x21426481272006)))) (q (q (q (w 0x49c7308b0d12be 0x257e7b080850992 0x2c367808f891211 0x3c0645e8b4f11ed) (w 0x3d864608c5d1201 0x3e267cb8f9511fd 0x3e560c28f430b01 0x2fc44c682ab19cd)) (q (w 0x11c451c857d1c06 0x2c2e5858516931b 0x39ac4c38e6b1e5d 0x2da27fbc6b71f2f) (w 0x12364c88387091a 0x123431982a719c9 0x3752246c4711cd6 0x2e9c4c8838b091e))) (q (q (w 0x26b4238848d131a 0x1aec7fb82d51cd6 0x257c4d6448d92be 0x1f47d98b0a974f) (w 0x261c5bb4b0b99ca 0x1adc7358b0b0336 0x12345d38b0b88e2 0x25f2246c1271cc2)) (q (w 0x2efa4bec0330462 0x1aec1ed894d02f2 0x5e462d4b7788e2 0x339a5d3c3a3172e) (w 0x39ac5d3857f130e 0x28e435d8b770d6e 0x257c24689ad08e2 0x228c76d883a891b))))) (q (q (q (q (w 0x2dde28f86d29147 0x1f6c3fc8c330f8d 0x3b6e32887ee9867 0x3cd44638d271e29) (w 0x38ca78acfd11fba 0x380a7d9c2cb1bc6 0xcac7fa4fd182e6 0x3ecc735817e9feb)) (q (w 0x3c607180f09f67 0x3fc6730807d1fe1 0x3ff631684b50b5d 0x228c7f8cff113f5) (w 0x1236246895f024e 0x157479a8f111dfd 0x34c46348a38ac2 0x2e2c3a34eff909a))) (q (q (w 0x3f5c26a8d271252 0x2e5a494c0a50aae 0xaac7fe85ad1b52 0x2db22d6c3a31e5e) (w 0x1adc73585ad130e 0x12344d681ff0d76 0x316c25e45ad92be 0x2cb41d18d190c5a)) (q (w 0x1aec35b81a10b2a 0x26b42d682b10566 0x1236246895f03fe 0x212a2d6c9291145) (w 0x38ca451c8430ca2 0x26b44fd82cb054e 0x39ac0be895f091a 0x5e4741448d8d6e)))) (q (q (q (w 0x123624686b71253 0x36a63fc8feb0fe9 0x38ce327865111e5 0x3a8a741c657120d) (w 0x36443ca4f118cae 0x24e27f5c84b1216 0x371445788ab114a 0x2f3c4804ffd9166)) (q (w 0x2f3c4504fff920a 0x25f44815003913a 0x4016425874711fa 0x23fa803ce330d61) (w 0x2282804c84d039a 0x3f1c21588391fe6 0x6040bf8c329f8f 0x270458283c906ea))) (q (q (w 0x15842118fc70746 0x39843fa84d50aba 0xf0420f4c33824e 0x10c44f83a31882) (w 0x15821e0c105005a 0x3f1e730855d1f8e 0x346462d8dcf172d 0x3fce70185950746)) (q (w 0xf047f984d51f8d 0x49c7308c330b06 0x2f4c47a43c180fa 0x7fc405884b120e) (w 0x17ae1ed85ea97a7 0x3f1c2f58ef1135d 0x49c7308bd309aa 0x240a2f5c1ff0b02))))))) (q (q (q (q (q (q (w 0x241c47a88fd1e22 0xf825e9c84b1216 0x16b40ae805f0052 0x12d458f8a190a26) (w 0xb4061841f083a 0x41408084230a32 0x13547e385610aba 0x1f41e085eb17a6)) (q (w 0x123409380a50aae 0x257c73089ad0d76 0x109c4f643c18d6e 0x237c44d85250d82) (w 0xfa448288810fda 0x21a475288a08b5b 0x10ac21a88930fa6 0xf046e445ad8b5a))) (q (q (w 0x302444f43c192be 0x2f3c42445eb9206 0xe408180cf109a 0x157403f80810b5a) (w 0x39842f58fc70ac2 0x2060ff880b024e 0x5f22d6c1851e85 0x414016841f06e6)) (q (w 0xf040938e6100fa 0x2042b0842319ba 0x16b435d81270d6e 0x7fc24683c105a2) (w 0x1aec7538bd28103 0x16b404084d50d6e 0xf040c182d11f2a 0x23d2040c48d03fe)))) (q (q (q (w 0x227a1e0ce331d06 0x27fc0b945eba006 0x163c2d348698566 0x28667ff89029103) (w 0x3cac2f5c5eb1812 0x123435d86b71cc2 0x5e47f94bd3824e 0x1adc5e98c09935a)) (q (w 0x5fa5e9c6bb12be 0x1adc2f54c33982a 0x202c24681271cc2 0x17ae0ff86bb17a6) (w 0x5d2719c3c10d61 0x30c20f830506e6 0x4140808423005a 0x312c190807d0ac2))) (q (q (w 0x1ac2741cb6d04d6 0x36a46198ea5961a 0x1adc1e08e830596 0x1aec5e9880b0bd6) (w 0x12340938e6103fe 0x193c48142cb8102 0x3d9444f45eb9202 0x2f4e32b88f09203)) (q (w 0x30ce0cd8a2d02f9 0xf045c0c1ff1701 0x2c3460a817c9b53 0x1aec35b8c331b52) (w 0x2042468e610596 0x34a403e8b9a8103 0x240c7e580430856 0x155c79586b71b8a))))) (q (q (q (q (w 0x130409380a51cc2 0xb2e35d808109aa 0x30225cdc3a30979 0x1aec4af82cb0d6e) (w 0x241c1e08a268597 0x257e40586b71fae 0x39840ff86bb0596 0x20426a848d014a)) (q (w 0xabc44389868597 0x257c168819b0d6e 0x20426a82cb0d76 0x29473081ff091a) (w 0xb2e0e68e368103 0x123641c8693111d 0x2af44afc37512a9 0x35e441e4c098746))) (q (q (w 0x35e60ae80f49867 0x3562040c0810de9 0x11c45d34da99fd2 0x156e307855a974f) (w 0x3a9a307c5f9179d 0x97c6c84e838afa 0x3c46040874e9de3 0x3fec68b8b0b1fe1)) (q (w 0x2c2e0cd8e610afa 0x24144238d910f21 0xac412f853d1e87 0x1e5260cc0331832) (w 0xd9a7b2c8fd0e42 0x3ac473c432f865e 0x257c2104e799cc2 0x156a758c02d12bf)))) (q (q (q (w 0x2c4c3b64f958c9e 0x212477887929627 0x3f1e768864f0bde 0x1db27ebcfd90ab9) (w 0x1dbc3b4876b0c1e 0x240c29e87469fd3 0x17ac29e87449fe3 0x3eac3588ff10c9e)) (q (w 0x3fc604c8dc88bd7 0x2da7fdc64f0dfd 0x3d402d80c3177a 0x37dc6e5405b81f2) (w 0x157428c805b00ea 0x16b41b385eb1fea 0x16e0ac86b70d76 0xca419581791e81))) (q (q (w 0x39ec1ed88c0816f 0x7fc12e874303f2 0x17e479588471fc6 0x16b405b836700b6) (w 0x1aec35b8fe902b2 0x16e73080811fee 0x3eac7048ffb0d61 0x1d0a2f5cff71cc2)) (q (w 0x4ac2f585f91fc6 0x56405b836700b6 0x1aec35b8fe90b5a 0x16e73080811fee) (w 0x1d246cc85291f29 0x306439287430e8a 0x39846668fd71f56 0x193c7e38908977b)))))) (q (q (q (q (q (w 0x39847d586b09cf7 0x3fa402d87f51cf6 0x1aec35b8e610102 0x2d643c84e7b9fee) (w 0x16c73d85f9120a 0x20342f5405b8d76 0x16e0ff86bb00b6 0x3b7a2f5c64f1d45)) (q (w 0x362a73dc12b0066 0x26345f9875f0792 0x1c8c0958b0b1d06 0x1aec3aa8e6103fe) (w 0x155c35b8dc50102 0x3fd4741498d80b6 0x263635d81ff131a 0x26343b586b71625))) (q (q (w 0x1d543b786871cc2 0x20435d87690bf2 0x3147658d90931b 0x1dbc4c68fc30e96) (w 0x26360408e610eaa 0x17bc05d807504ed 0x36bc4814b0b8132 0x2c2c76889ad098e)) (q (w 0x5647fb8fab0d6e 0x18fc3a34b138982 0x2f231fc9031fb2 0xe8413b8019050a) (w 0x2f604c85ef097a 0x333431f84c7135a 0x1aec4c68b130982 0x3fdc2d68e6100b6)))) (q (q (q (w 0x3147654d8b8d6e 0x36be42587951fd6 0x12ec05d84891469 0x36ba2f7c0990bde) (w 0x26b426387950242 0x1adc6c581630bde 0x1304730898d1626 0x20ea4c6c6bb00b6)) (q (w 0x25f43914a3592fa 0x25f63aa87690ece 0x22b439b8a35115d 0x242c7b2884a946b) (w 0x22d4390883a9627 0x2c4c26388ad0f06 0x2f451a47218bde 0x1304802897d098e))) (q (q (w 0x17ac3b540bd8b5a 0x1dbc3b487670eda 0x131c3fa45eb8eaa 0x58c2608b0b135a) (w 0x2f42f581630e42 0x1aec4c686b71fee 0x204730805b0982 0x1d943438f7880b7)) (q (w 0x39843aa876f0eda 0x26466e40bd8102 0x1c8604c8c4a8bd7 0x242c450846911ed) (w 0x1a1c3fb8889120a 0x22260ff880b0d26 0x212c41c84691085 0x13dc3e28835108e))))) (q (q (q (q (w 0x2e044db83db1112 0x7e4390896f135a 0x202c05b836704ba 0x5f40ac861d03fe) (w 0x2f435d8e611cd6 0x1c920fcc05b0d6e 0x30642ae87490a52 0x1aec0fc8e61199a)) (q (w 0x131c39089ac88d3 0x1c865b6825f1fd6 0xacc23681b31809 0x36ba41ac0990976) (w 0x1c8441a89ad098e 0x7e466684690982 0x1adc05e8e6103fe 0x7bc72d41f980b6))) (q (q (w 0x2de05b836704ba 0x56405b81831d4d 0x7e42c080bd177a 0x7fc02d86bb0d6e) (w 0x39e4263863e84bb 0x71473d4469999a 0x60c2638d050e8e 0x11a40ac80b7135a)) (q (w 0x7e42c0825d0bd6 0x39840ff86bb1016 0x2de02d86b7017a 0x2f635b805b0179) (w 0x6140c18255065d 0x6860d08dca83f3 0x160435d8ff51d4d 0xd9c0ee8e5a84bb)))) (q (q (q (w 0x2db40d081890506 0x3fdc2c0825d03f2 0x16c0ff80bd02c6 0x36443c640b7816e) (w 0x38ca05ec84311ee 0x38e47c48e610d6e 0x1bd47fb805b016e 0x15f4621876680b7)) (q (w 0xb4416a8da90ae6 0x1aec3b487550ede 0x2de040805b05a6 0x17e405b8b350ec9) (w 0x1db473086bb0ed2 0x1d543b7868705aa 0x2de040805b05a6 0x1dac35d860f0ed1))) (q (q (w 0xb543b68e61016e 0x20402d82d30ede 0x3074735817280b7 0x2de60a87ce8103) (w 0x198c16980811ff5 0x1aec16980b68343 0x684752805b1e22 0x3c4416986630102)) (q (w 0x3ed4730805b1c12 0x5d42ed405b8d76 0xc8c0ac8366816f 0x7e61ba87ce8343) (w 0x7e420c83730f9d 0x1da426488ae84bb 0x1c9421b8790865f 0x23c432e88ae88d3)))))))))) (q (q (q (q (q (q (q (w 0x1e3432e87828bd7 0x1d54264883a8c1f 0x15845ab84688c7f 0x1d2429e890488d3) (w 0x13243c1446988d2 0x371423447218e96 0x20d604d886888d3 0x19ac37c85b10b4d)) (q (w 0x1adc3fa863b1272 0x26b41b986590992 0x5e437f88350f9e 0x26bc3a786bb0e16) (w 0x1fd2434cff700b6 0x1bfc4d787151ab6 0x25f604d81149113 0xdfc1c184f30175))) (q (q (w 0x1f3c41a8277050a 0x53435b80950562 0xe042a0850e84ef 0x13ce1bb838306ea) (w 0x155c4348ff704ed 0x194447e427780b6 0xb4416a8fb290d3 0x1f1a51ac277131b)) (q (w 0x3b3c4d74b0b9cc6 0x2c4e37f87f50f8e 0x21344248c6d1095 0x2eda59ac0170eaa) (w 0x3ed45894b6d88b6 0x28d413b82d50d76 0x33bc62e87da84ef 0x142a51ac07d0dfe)))) (q (q (q (w 0x12c37a450b87de 0xf0e0ff83c29627 0x1d3a5c0c10f0de9 0x2543a74bbd812e) (w 0x30661488f1c980b 0x24ea60ec2e31ba1 0x5c17c493b9f46 0x310e00b8e4485f3)) (q (w 0x2f62625c5511ce5 0x15247d24bd98a9a 0xf462a783d08a93 0x3952277c68f09dd) (w 0xcd472c4c5d8cc2 0x151e2a38b4a98db 0x2e2a4fcc38113f1 0xcdc48f4b4b8a86))) (q (q (w 0x2e2e3008f04923f 0x35fa2c4c5890bcd 0x1a2c56d45e782e2 0x333600b8e3c95b7) (w 0x2a3214dc6a50535 0x4a472e4a8d8682 0x1676300859c99bb 0x2dfa4aec34112b9)) (q (w 0x2a9c6164b7f8d1e 0x2a3e19a8a8e985b 0x34a2130c16f04c1 0x17fc5324d298aaa) (w 0x362e3448e069aff 0xdb253fc5fb14fd 0x193c2bb436d8d16 0x150e2a189d48aef))))) (q (q (q (q (w 0x31724eac57d0c5d 0x5c72643438686 0x33162a68cc498bb 0x2b6a2f3c58b0bcd) (w 0xd145ed4adb8cc2 0x167632e859c97b7 0x182a5bfc01716fd 0xce45b3460b8d3e)) (q (w 0x34a61a28d2896cf 0x29fa332c6a90cc9 0x15341b646898d12 0x29046f1830086db) (w 0x12141c58c1a8a9b 0x11a2520cd8708ea 0x5340a881190d6e 0x155c02d81470d76))) (q (q (w 0xc140f781de88d3 0x7be06a832306ce 0x29fe06d8aa70f9d 0x1c2c4d78c010dfd) (w 0x2c34600c7f50fd6 0x4447e98c049b23 0x36be4d08d909b53 0x1adc2ab81ef14fe)) (q (w 0x1aec13b805b03fe 0x305462f41ef88d2 0x303253fc0d50646 0x30565538c0d82ea) (w 0x38ac4d64dd181b6 0x30c4b04e078fea 0x26847748e071b52 0x29fc6e886b70aae)))) (q (q (q (w 0x1aec13b805b03de 0xc0a0f7cff708d2 0x3541918111054e 0x37442ab8dae92c3) (w 0x26847ea8e0694ff 0x7bc16982d50aae 0x258402d82771ba2 0x7bc234827700b6)) (q (w 0x1d1a02dc05b19d6 0x1fd20f7c7370ca6 0x8c471f42779fbe 0xb562ef88cc8463) (w 0x1f3a234c1551375 0x374289436386c6 0x36a66de883a8e6f 0x36be41e85230ef5))) (q (q (w 0x312a64fc323193d 0x381e01b8dbd885e 0x9aa704c05b1b19 0x18ec6ed4e2b847e) (w 0x3bb44694b5396a6 0x38f60ce8e029bb7 0x3c022a6c1db0a99 0x2147b04e458bea)) (q (w 0x3f2472287b70ed2 0x3eac08c8ef3028e 0x20fa042cffd1b8a 0x22ba41dc83b098e) (w 0x401c77984c71d82 0x29cc3c34e459f56 0x235446888b7107e 0x180444d48d19c8a)))))) (q (q (q (q (q (w 0x1ac4489c91311e2 0x385a722c7e314e7 0x39140424e1783b6 0x2167d585811da2) (w 0xc0a722c4c71a61 0x8fc70b4e4d81be 0x1b443bd454d8a9a 0x2134423883f0e5e)) (q (w 0x131c2ad4e55802e 0x25943fc870b0a52 0xc844dd87150fae 0xc867688323063e) (w 0x212441f8d5b0ef5 0x5c3518321109a 0x28b474643218612 0x2cd441f455b833a))) (q (q (w 0x17ec47b4b35802e 0x3b0c4564e5991fe 0x232c30088909cbb 0x39e630088a09ce7) (w 0x39ee34b863b0dfd 0x22d2741c5f50e15 0x210a45ac8d5098e 0x1e3a752c8450bf6)) (q (w 0x22fa753c78d0bf6 0x252a760c8bd0bf6 0x18ec2ba8d2104be 0x36743e7494b8b66) (w 0x2e12690c4951c16 0x19b25c2c3730706 0xf0438589651332 0x2f1e1c78bc69333)))) (q (q (q (w 0x211c422894b1085 0x25c400b884d1092 0x3b0e21b8f349297 0x398a765c51f1179) (w 0x17d43734ecf8ca2 0x20fc643872e9dbf 0x61476e4c878eaa 0x182e28f860a9dbb)) (q (w 0x310468b81b51fe5 0x3bce0218e3e9ddb 0x34a25fecbfd0719 0x25cc45b4f0180fa) (w 0x3c465278b869e0b 0x23da78ec5fd112d 0xb4476e4e799cf2 0x1edc63787ba9dbb))) (q (q (w 0xdd4026842098df 0x17d4465404d86e6 0x131c4dd4f41919e 0x233a3ebc7d70fea) (w 0x3d8648188af098e 0x233241dc83b1095 0x1d427b2c83f0d22 0x38243df475198ca)) (q (w 0x221c77c871498cb 0x382608c89ad06c6 0x3714385853d0005 0x464704815d02b2) (w 0xd8a29ec6bb0d7a 0x28d229ec53d1116 0x1af404a8dc51ba2 0x86417d8366946b))))) (q (q (q (q (w 0x44415982b1022a 0x29fa51acc65146a 0x28d41ac82d10a9a 0x258435d8c650a7a) (w 0x1f3a2a6c53d146a 0x38ac72644f389e6 0x13ce1b3824509e6 0x1af427983091111)) (q (w 0x13ce632853d0a9a 0x9ac15782150601 0xd9c122c23f048a 0x319429e84f30646) (w 0x14f60ea880089e7 0x153615b89990fe9 0x202279c6bb09e6 0x2e12040c2711cae))) (q (q (w 0x1f3c444c37f06ee 0x1af404084f312c3 0x20435d854c89e7 0x9141b183668103) (w 0xfc40cb8562848b 0x13cc439824506ba 0x20663286bd0102 0xd646f881d51cd1)) (q (w 0x6745168e8d06c2 0x212a040cc650102 0x1ac41e080171296 0x6046e5424592e2) (w 0x9121b1c0810556 0xacc1f8c2151a0a 0x3eac632823f0d76 0x13ce1e085810102)))) (q (q (q (w 0x1be438584c70e25 0xd8c443888b110a 0xd8e4d686bb09e6 0x1aec1b183f1055d) (w 0x2047d58c65047e 0x31ba1b1c3c10b02 0x9121f8cdcd1c26 0x85468283c11f56)) (q (w 0xd8c4448987055e 0x20435e86bb0b02 0x1c2a10acc65047e 0x1f1c4f386f91d5a) (w 0xa122c1ff04da 0x5e4682426d8256 0x1be432887f486c7 0x8547358f2f048a))) (q (q (w 0x8560408c650d76 0x211c64381591ca9 0x91608c80171096 0x464042815911a1) (w 0x17d447a4085848a 0x1f8c04284f39206 0x91471989711226 0x16047d586bd0d76)) (q (w 0x8541b386bd12c2 0x2d643bd40858102 0x5c7e78017109a 0x2f47a185f50d62) (w 0x5740a8816307e2 0x1aec1a3825f010a 0x2047d5821506ce 0x222479740bd8782))))))) (q (q (q (q (w 0x2140a88163013e 0xd9c35e80bd0562 0xc82042cf97042a 0x285c3e740bd9c0a) (w 0x1af435d80bd200e 0x2f676e8fab06ba 0x23d44838edf1095 0x20435d80bd1206)) (q (w 0x2167cb8c65010a 0x21604286bd12c1 0x194435d8ed7119d 0x20fc34388d31196) (w 0x1af404288d50102 0x2142ad8c64810b 0x2f60ba8d04810b 0x38cc0aece830df1))) (q (q (w 0x20435d8fab166a 0x1af404282d3056e 0x2044c680848103 0x8562158c4a8103) (w 0x37c40eb898d0b05 0x38f41b0819d043e 0x2141688c650102 0xb246ef40818d76)) (q (w 0x2163e5870b0e9e 0x9167dc8fbb0f45 0x3612168c13d0e61 0x1d3a169c7cb0282) (w 0x6041984321827e 0x20cc09f875486bb 0x9c44a28aec87e3 0x25416981148a9b)))) (q (q (q (w 0xe3c2cc45638232 0x1bd2468c5b30aea 0x252e3e58945825a 0x1afa4b0c045166d) (w 0x3ad24c6c5570102 0x2644d64a1784e2 0x29fe04a86f4946b 0x377a59ac0d50e29)) (q (w 0x1d5a333c6b10cce 0x52c19942d185a2 0x1bd453f8110966f 0x12ec4d64a7f8e9e) (w 0x1e8a5acc4c1098e 0x3fc43a74b859ef6 0x1584306835698cb 0x1a2c50b86fe8c1b))) (w 0x305660a81790fb6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1179664),(7,6612357715470792692375182931247176),(11,516155),(21,111611974221965),(38,932352336927637648),(44,114910240563337),(45,869295339906777135),(56,282270278373146871828672757766),(61,12416393279),(64,136352395354206),(66,8855301930080044179488),(73,118477903405421912725274630),(89,12886327359),(91,129207784521922),(94,1080993118353375404),(100,711654509138894875),(115,954867036932235413),(120,37222805972214643538891600549358239889),(155,85771571437601),(174,16108011631),(180,35),(185,1589415),(186,1589419),(187,102266998014131),(188,227),(189,14905419600110310195234),(190,1589417),(191,1589421),(192,1589429),(198,107214464712872),(201,10847144907794660253702),(202,10847144912192706764806),(207,100067236446375),(208,7121285486749087408281),(209,126456052383911),(221,74962256293718159898493070),(222,109963579097225),(225,12282224726),(227,33247747701406211737231398),(231,10994520702001000833034),(232,2150183021712667094620374800023562),(233,10994736881380184383498),(238,102266259734699),(239,128654538801323),(240,128655344107691),(241,128655344124075),(244,16616688737389691836617105506075492358),(246,4612235521357628448813),(247,1117010364996706320),(252,13624606903),(253,4462605538907061055616509398958228),(257,37782289463144991374442527),(259,34760712756848120325087279),(266,4169428084752130891790),(267,102816552321087),(280,4169446078257234583566),(286,2271877479334687806636249575604240),(290,864778000075071521),(297,72845455256526777952116878),(302,114363102331063),(304,2028404386284037923462673126735878),(305,36574175471427834958241839),(307,11289920813158069854226),(308,2398355983548215984145),(309,842273747646120104),(310,79171347030047),(313,8966135553749580988598),(314,133053122248883),(315,9150548929847785488503),(318,37783433282878050847334432),(319,170161456621576387110593497139729249402946),(324,102816753819818),(327,136355885326525),(333,309520977762821076142776508458),(334,549472143847866410),(352,932352335920947295),(357,4501487472134567878682),(360,7084234350619175419937),(361,7084337941660029427745),(362,8634085101539662078048),(368,981890284097585215),(371,1835103),(377,20273039378020927273554197639621591080),(378,549472143847866394),(379,100615380738087),(380,549471593488007194),(394,4612194984015260246045),(400,83569393803297),(407,8855401009271242760281),(409,824246703410593945),(413,130307833028780),(414,8928661030872895971354),(415,995364245246730300),(417,391843957598109727),(430,873803893511127196),(431,873804443132633242),(433,131957167325354),(436,67),(437,12027736546106405347334),(438,2332724720236450689190755142156294),(440,194621209395299),(446,2434136767347830231678982132613144),(456,4353868498393367126038),(461,194621209362531),(466,117661570236615),(467,126457663258823),(468,71032878391039350506381512),(480,136355684073591),(481,1080969473349263407),(482,1094503917571219657),(485,2028466291749516073564784185065478),(487,12215107647),(488,481935193410887691),(489,6693467548053696636604553487810630),(491,1058459725644292241),(494,119860593524939),(495,128656686547147),(496,128657491853515),(497,128657491869899),(498,36875816589984887401087002),(504,7084387477404552478753),(507,131957301846188),(525,8301967189356127182993),(545,1085481323207401670),(551,8892357580805304238225),(553,1040432130981740587),(555,1080981022584717456),(558,105565331095615),(561,8412728726838417309849),(562,8375371313497647243346),(563,12470512451469814947858),(564,106113677910112),(569,119861130461395),(570,133055269994707),(571,133055538430163),(572,133055538446547),(582,981897980947685454),(585,73752592536779443454320793),(592,309521584070567438007828676663),(594,1053962166686457949),(604,118761685803158),(619,100063813263414),(626,9187505488733838868674),(627,8412692696941886718105),(629,3948017612972643049501),(631,481939042305957930),(632,1013429225385042039),(633,1117024664419237999),(639,4501419935184466886730),(643,66801232180508277658476742),(644,133055739748507),(645,128657693171867),(669,123160135155868),(670,842272098110234792),(673,73446855664506345412321311),(674,864791193677455376),(675,544988886527975456),(676,436881601528569878),(677,517963990832963654),(678,8966153550553756844182),(685,127005942538415),(689,58035191638050534314483745),(694,1013429223841546390),(695,932353985322532959),(699,549916578125628597215060713394414268252194),(700,229),(701,436879402505281550),(703,15705358563),(704,16242229475),(705,16242262243),(707,13282160193960348811304),(708,277331515939597768003812868140),(716,4243246590093725286470),(717,35667554925223303713710118),(718,3837386685927263756335),(719,292188609947429303471884066854),(726,8929264565456276480169),(730,2434178864865468816020628893401122),(734,1121523315976298665),(735,36573806464478319221088278),(736,1080992019110232232),(737,1117024664621220008),(753,2535600817311215543840439949131810),(755,37783396502000237560561704),(756,1085496717980590253),(757,1080990368768385136),(758,131957302050988),(759,65289927187904618030137497),(760,131957301805228),(771,122105640351707897185026094),(773,309521584070648515997811302488),(774,2292187137221279622220187380940832),(775,1035945572509343772),(789,8892344068353730928655),(798,7896026205551489368087),(799,7896044216647773003834),(801,409860003831472150),(803,1121529913046163637),(805,134706416476340),(806,1117026313418735794),(818,37783396511001936975593504),(819,20273181387089706720828441678708072480),(820,37783433413497285260050489),(826,1094498967285620919),(827,75264598406563314047271062),(830,131957033476281),(836,517972787932512298),(864,14351864145614343323654),(865,8523413693780991590574),(866,14499438098204019736582),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,55617339760076063580045335),(872,4612194978515822813201),(873,508960090381475872),(874,3187015),(875,3186983),(876,105565331374143),(877,14647165200672710262850),(879,1089973376687325334),(881,3350827),(882,517972787932676158),(883,517974437200117819),(885,3350835),(886,101),(887,2028448957264014187361744988487686),(888,3318091),(889,122408351372412926619615298),(890,1294366),(891,15052993570294320398402),(892,1884262),(894,2068998919981883390543564107759622),(895,1982578),(897,3187027),(900,517972787932676155),(901,1966192),(905,4612231017211802476632),(906,1277980),(907,544971292731129894),(908,297140974714950986839901093940),(909,1058459725644046478),(910,391843406298734618),(911,3579078213603831308302),(912,7895909108658951888924),(916,508960089509019662),(917,819750799357239312),(923,8117553796211801309340),(935,1245208),(936,3529515642590729821277192037072925),(942,963870386016215063),(954,414381198463688735),(973,3579024168757156331537),(974,100067236364351),(984,125908443971679),(991,1425454),(993,1490998),(995,1523770),(997,1572928),(998,396364600662482975),(999,13020627127),(1000,74961665921324610918760480),(1002,1687630),(1003,74961665921321318558793817),(1005,1785946),(1007,8634058129426230091926),(1008,3948067152569081397327),(1009,73148867582310617599099087),(1011,102266997989527),(1013,1917034),(1015,531483586009358398),(1016,36876185524866912287866959),(1018,2031736),(1020,98967590600828),(1021,1843264),(1023,927847088032440384),(1024,98967590625448),(1025,87421443301430),(1026,70730646931632093518160014),(1029,131956831797359),(1030,131957100232815),(1031,1080963977804906559),(1050,118209849516191),(1053,9150593984536695742522),(1076,1117021358435156071),(1082,1053945129088696474),(1083,463043376393134016744292761661),(1086,8634058076091325112382),(1088,127008962789574),(1092,1117015867320197303),(1094,1117010369157455950),(1105,1117019163908300858),(1106,1089988765688963158),(1108,125908444364895),(1114,1008923972597653593),(1128,60148524155869726090551399),(1152,1117025762320244814),(1158,1094495120471548102),(1159,8633940975902601445424),(1160,35893516906349038996672578884435828810),(1161,131956832059503),(1162,1035906536960811024),(1163,1026942225639678146),(1164,113813010628689),(1165,56523739197617068433391679),(1166,544997684231815238),(1167,292764765259038737),(1168,35667370426252419142180911),(1169,8265069165717538734161),(1170,29319808824925078294028319),(1171,614084152805618043778272600086),(1172,136355750830263),(1173,8006855317922267128010),(1174,986403780672577695),(1175,302090619030650835145106874395),(1176,4169392038360845123601),(1177,4464643554372395474999),(1178,8264979067335235330075),(1179,1094503917638443206),(1180,544999334170386520),(1181,100067236323391),(1182,4464539943539661078553),(1183,436897547735801887),(1184,3468280637427441385486),(1185,4501523517975896342554),(1186,86867928686625),(1187,4501537040870480265278),(1188,562985691509030944),(1189,105563720261665),(1190,1058466873409683663),(1191,74962256293719262832951494),(1192,1094495670428688586),(1193,8523422700980246069390),(1194,68916778559838786648817806),(1195,8412670175645416308881),(1196,1058448728514674830),(1197,1094478076094898346),(1198,4464621008333423632416),(1199,8412692695292820635790),(1200,788217356233130129),(1201,1049458018310078580),(1202,16644980853),(1203,105565599940671),(1204,4280162600086766542898),(1205,128657491705979),(1206,102266795728959),(1207,136354878636151),(1208,131957100691567),(1209,409860003831472142),(1210,3948013104425213616154),(1211,136351656632407),(1212,136353804632183),(1213,136354878374007),(1214,968374535937319054),(1215,1008911880251637793),(1216,9150679559526753444023),(1217,121510666248348),(1218,1117012562409168989),(1219,1589427),(1220,1013397337400287374),(1221,133055739773139),(1222,1117024661264932958),(1223,4611978786491987329072),(1224,136355885252793),(1225,34156212980577554080808998),(1226,118211527385238),(1227,1013406134097330321),(1228,9150675063626592624696),(1229,563003285842771994),(1230,1053944579131490446),(1231,4612122903329330626591),(1232,123159933321309),(1233,475425498824765623832872665151),(1234,1044962122311065775),(1235,968361891486441614),(1236,968361891486449817),(1237,932341340871843994),(1238,1753174),(1239,124),(1240,292766965087731744),(1241,119861130018911),(1242,96218475913294),(1243,14631256187),(1244,86322065391674),(1245,1835104),(1246,36876591452328370553708631),(1247,68917073748282960456048834),(1248,1040449725382910154),(1249,8412692696942356586638),(1250,1017933926201901162),(1251,68916852324294334302339214),(1252,8412728724089973891266),(1253,117658348388447),(1254,117661569892447),(1255,116561924391106),(1256,14362984543),(1257,14765744323),(1258,1099011915513651410),(1259,136353804157047),(1260,1117005969500332110),(1261,963875885588340800),(1262,117659959001207),(1263,1040432131183337622),(1264,9150593984536427307062),(1265,9150593972441799458873),(1266,1117015867252465760),(1267,869293696008290350),(1268,932341891634380959),(1269,563016481593065532),(1270,14315123807345938333762),(1271,1117010367815278650),(1272,1117010365936230430),(1273,1116992773750186014),(1274,1080977170870689822),(1275,1121528813870399654),(1276,8486515704233438339277),(1277,14429905046),(1278,102815008776282),(1279,14430003350),(1280,8855446081551400108064),(1281,1080977169931051089),(1282,12886392895),(1283,1062978718233223343),(1284,1008911881861857343),(1285,1117025761380720704),(1286,1116998272918937664),(1287,1117015865104982112),(1288,968388282987126926),(1289,36876480672772091640733722),(1290,126458200129735),(1291,8966135553199758074039),(1292,74962330121164174857584702),(1293,1080992564033478686),(1294,1044962120432017583),(1295,117660831694943),(1296,1040432130981970062),(1297,1053955573106466846),(1298,85766269542459),(1299,4612217506412718964798),(1300,1053928081825734717),(1301,927847083804196911),(1302,15503745190),(1303,1117010365936238687),(1304,8633787858466026315806),(1305,8929278060856559296542),(1306,100615582834774),(1307,8265123215508995563547),(1308,16309330130),(1309,35968457975834282608156703),(1310,4464404833902378016800),(1311,133056343752823),(1312,8929278094399113904282),(1313,72543814295617704243101838),(1314,1053965465556877359),(1315,1053965469784858720),(1316,7600567523956274872380),(1317,4612231018861204013112),(1318,4611978786491785805853),(1319,133605831188693),(1320,13893132430),(1321,517946946456313882),(1322,716158662750707862),(1323,968361341596418201),(1324,544759811656337900638982529122),(1325,563012083009683516),(1326,4612235521361185693788),(1327,37783433377478385053810730),(1328,113812742193233),(1329,102816753819802),(1330,33249407921889691792883726),(1331,299617156619161784526542594073),(1332,14631419999),(1333,2028404384168011861222355525255174),(1334,1049405241550602296),(1335,1116979576859156510),(1336,9150639008432972570679),(1337,72544035606960258243346494),(1338,4612235524110098858044),(1339,37783433413511580656222258),(1340,1581151),(1341,562985691509096496),(1342,1116976274834137143),(1343,824246703074033688),(1344,8892357580805304344770),(1345,33249260347934903093248014),(1346,995364245313847404),(1347,69823878766432928203858114),(1348,87421510336535),(1349,1058466322848465038),(1350,463901001410535438),(1351,544971292731113504),(1352,2398355985198490058781),(1353,3505174140419945267229),(1354,1058448728581857422),(1355,7084261359569871495198),(1356,1116999922856960055),(1357,36876591447815424003498039),(1358,4353683833214512390169),(1359,4464643520833666670617),(1360,14429806742),(1361,96218677321870),(1362,14630510679),(1363,14698438810),(1364,1089984367642452046),(1365,8855202846491604951089),(1366,113810124955694),(1367,1049405241550372920),(1368,6161892629037869097010),(1369,1080943079768596527),(1370,4464621029226829250616),(1371,1103448437078949944),(1372,1116998270905163831),(1373,1013428127551529110),(1374,1040449725315760270),(1375,1058469622188712090),(1376,68917073748282960657318082),(1377,7084252354570109820987),(1378,4464643554372999766072),(1379,8966144560948835467414),(1380,1085485721589465289),(1381,118211594494102),(1382,8412728726839155589314),(1383,37783433413511580656353362),(1384,120410617782426),(1385,1067421839351775324),(1386,8412728729038447247554),(1387,4243233079294842822703),(1388,1013431422864801934),(1389,4280162589091381600311),(1390,7969961829225159319755),(1391,136902083346496),(1392,563009333425307708),(1393,1044962121573064870),(1394,932356186829086879),(1395,1085491219147604166),(1396,14631485535),(1397,1035928531555958934),(1398,1094477526070509718),(1399,100617260679225),(1400,1094477526070542490),(1401,117661570195551),(1402,963883579619401744),(1403,1080981572138434655),(1404,3505174138770073788433),(1405,563009333156601885),(1406,1094495120471548054),(1407,133605831123122),(1408,1094498968963555482),(1409,553978492321464352),(1410,1058466322915647686),(1411,1013430326775750810),(1412,6715263390866586460175),(1413,837736608819953758),(1414,16242262139),(1415,1094498968359362743),(1416,37783433278374451018612767),(1417,113811198697502),(1418,4612109407376003186762),(1419,70730278001252019864174786),(1420,986391685037965471),(1421,391843957598208031),(1422,563012083009732682),(1423,109412682498185),(1424,3579078210303484485654),(1425,4612194984015730270287),(1426,2914864804417272758289),(1427,3468253615829677219862),(1428,4612217502013598588990),(1429,515043509127709532471063355532),(1430,1040449725517127830),(1431,4353683833214512390166),(1432,1013413832088191132),(1433,534850549165912247018506551433),(1434,102815008776220),(1435,824246153319227537),(1436,932332544308986001),(1437,1099011914909311159),(1438,7896026206651471315096),(1439,33249039131134402605752334),(1440,33249039131134402605867025),(1441,28412671625748202878320657),(1442,8634058125577939419334),(1443,123617277192009961460531234),(1444,1085494518957400233),(1445,4612194978517701885969),(1446,579401882031292825292264669216),(1447,563003285842886688),(1448,3579064710501799034897),(1449,74962330076133126856122473),(1450,4612235521360850067547),(1451,4612122919274195189789),(1452,945838393240854617),(1453,563014831990095931),(1454,869297544366366874),(1455,4612217503662866128958),(1456,4612167953620597465117),(1457,3579091739248066830361),(1458,9187577554574280941721),(1459,436884902009831455),(1460,69521204589670402503540930),(1461,1103450636370673756),(1462,7784949388054045876253),(1463,4169401061505434845263),(1464,562985691509047338),(1465,36875705900513246224801823),(1466,4612217503662664564767),(1467,4612194978517702271008),(1468,1040455771153162409),(1469,1121529913046130869),(1470,4612217503663067455550),(1471,3948013091778883608607),(1472,85222285762590),(1473,1080992019110232231),(1474,7084261378814009409569),(1475,1117026313418997970),(1476,508950193568473105),(1477,3800470679781707800623),(1478,4169428084752130891850),(1479,3468402267055859392541),(1480,569520428081687583222958457026),(1481,3505174140419945242649),(1482,601710194387062244390360170690),(1483,1040450275608510671),(1484,896278454763905098),(1485,1040450275608486038),(1486,292764215570333721),(1487,1080983764786307162),(1488,3578947591070816616470),(1489,4612235510914348630042),(1490,4501501001627026833463),(1491,614091710584567817325860544719),(1492,601692660903777071975251804186),(1493,4501550550019490693175),(1494,391843406298734606),(1495,990912328639324365),(1496,936862535503831086),(1497,4280162597888548659282),(1498,37782879889577884168896591),(1499,3468402267056396263453),(1500,4612235521359776063517),(1501,932333094467485742),(1502,118208171532312),(1503,1080993118353596618),(1504,8966198612941531087050),(1505,8855495625552529318092),(1506,4501537040870077489214),(1507,118761684787223),(1508,102815948431406),(1509,4464621029226359300121),(1510,4243246591742388658238),(1511,4612231017211601076286),(1512,4612217505313006010430),(1513,1080990362393010288),(1514,1013428124329910414),(1515,36574175435380891769315345),(1516,481935193277063238),(1517,3210089279036695240729),(1518,66499000144567690397483039),(1519,120410079993883),(1520,698105774689484831),(1521,544757697290793403921059741836),(1522,63775338472162517446254671),(1523,972895731106177177),(1524,7785075489943191248970),(1525,8929206035155875692742),(1526,9187573052624927908041),(1527,68916704736828746720600217),(1528,74962366992199753001500882),(1529,1094503917571096749),(1530,1040450275608436886),(1531,67959012582317134502898406325194252306),(1532,6855746634341390205314186816946246),(1533,72543592520302671315025980),(1534,571997214891525551191091675330),(1535,4612235521359776063547),(1536,9150675063626861068380),(1537,70124486732194071539032209),(1538,100615985487896),(1539,127008761258150),(1540,69823878775441777262977166),(1541,1089973926376063130),(1542,13020651674),(1543,4612231016109069262889),(1544,7785440296906305273947),(1545,1393962652810086960464033542832548501860614178),(1546,963873136876667003),(1547,8929264583050610270409),(1548,711652309847171095),(1549,8634067138824441004186),(1550,106115288473719),(1551,10603716663),(1552,4612122919273658318877),(1553,833201669352685600),(1554,8412710713539151020189),(1555,64987511112390551941013536),(1556,8855364996965891448886),(1557,1121523315976560841),(1558,8412701696994047139994),(1559,8929070911221921120426),(1560,87971601760283),(1561,8265123232005697019962),(1562,8412701700842472407194),(1563,995364245313781820),(1564,1094478076094898330),(1565,725115278295760944),(1566,716158662750642318),(1567,932347937874485393),(1568,1044962122311327951),(1569,481918149437243418),(1570,1058466323519676623),(1571,1058470170803519662),(1572,1040445877025063113),(1573,463918595744325646),(1574,1058460275534569670),(1575,7489941095562720534610),(1576,3357699267022003896351),(1577,1974367),(1578,103916332564659),(1579,4612231018861204144216),(1580,133055538471123),(1581,74962256293719262833090758),(1582,517946396499173398),(1583,106665245892762),(1584,8966104026902922125513),(1585,972895731106570441),(1586,118209781612568),(1587,4353949547791886106646),(1588,4612235521360111566877),(1589,824246703410585742),(1590,292766964819157017),(1592,932333094467453073),(1593,1117024664621359281),(1594,436899747228549145),(1595,1053942376617959478),(1596,1053955574717079606),(1597,1117006520397512823),(1598,1013428126947156118),(1599,1116992773347090489),(1600,1058448728716075162),(1601,1094503917571096746),(1602,68010231737541454230691894),(1604,436896997979717657),(1605,837769594638655542),(1606,4169256928723025125408),(1607,123615100291544634567647238),(1608,4612230989720588820512),(1609,117269494144196338226946082),(1610,122407096840658888262115334),(1611,8412728729037172129949),(1612,122105197422654854925770786),(1613,102816485294234),(1614,123707272855606),(1615,986394433816969373),(1616,1094503917571219669),(1617,1085463728873414798),(1618,1058449279075868826),(1619,4611978784841914384401),(1620,1035927981598785678),(1621,68917073748282960992985282),(1622,1085463728604979342),(1623,1013412731167154318),(1624,936862535235526815),(1625,8634058125027915120782),(1626,1094478076094881962),(1627,8670987648019868508330),(1628,7969961829223346978968),(1629,62871485144761566481203340),(1630,128106460790951),(1631,508960090381549647),(1632,544999332492337208),(1633,8671010152272834715817),(1634,481935743771074586),(1635,69823878752919380542677186),(1636,427877702755090464),(1637,67707852753721205614714937),(1638,65892212976519090115174414),(1639,579425459663930110099156361358),(1640,2398355985748178763801),(1641,3505174140969633972249),(1642,864795044317855900),(1643,864795044317896860),(1644,3505174140419878133785),(1645,986394983640031391),(1646,3468280645673778593809),(1647,8634112156677162000526),(1648,1094498968359354550),(1649,1008892086759727135),(1650,1035946125889749142),(1651,1094498968963571890),(1652,4612194960923368357905),(1653,14429905055),(1654,1040432681274695830),(1655,100615985487958),(1656,74959009054183119290556448),(1657,13020553358),(1658,113812541137055),(1659,113812474028191),(1660,13892968607),(1661,4612194960923368333329),(1662,1040455772025569454),(1663,436884901674221593),(1664,8043465016613079097377),(1665,119859720355930),(1667,4169392038360845066257),(1668,8929093429220057890970),(1669,102262299353139),(1670,136904230830144),(1671,8338914727845095194738),(1672,986406528377864306),(1673,4169256924873861890073),(1674,34155659578251494503481369),(1675,1040455773166624934),(1676,125908511481958),(1677,1040449725315596462),(1678,4612230989720387510320),(1679,4612113896129874362397),(1680,118209782210623),(1681,129207784546474),(1682,927828394320977935),(1683,9150566928848098377817),(1684,355810211233259542),(1685,65893541281724880130670624),(1686,396364601467789343),(1687,62871706577752443885592712),(1688,517963990832963606),(1689,842261101920100502),(1690,7600896314770914394139),(1691,981902378725728346),(1692,7600923336362504347663),(1693,986391134678106271),(1694,12483739711),(1695,106664440488106),(1696,13020561583),(1697,810744701695393960),(1698,8670987648019868377263),(1699,4169446099150908809230),(1700,68917073748281861346967709),(1701,13020659899),(1702,12885418039),(1703,133055739805907),(1704,69823804916356201474089010),(1705,4612194984015260295197),(1706,12886196287),(1707,105565600006207),(1708,1117026313418776754),(1709,4612231017210728382493),(1710,4612194984015663161404),(1711,8486322025807343861928),(1712,132504036835392),(1713,3579091739247462580241),(1714,1040455773099507878),(1715,4612167956919938048026),(1716,4612231017210325729309),(1717,1094503917571063974),(1718,8486466149785069477952),(1719,1094503917638443174),(1720,1053944579802652841),(1721,127008760971335),(1722,121510666354899),(1723,842269349196808334),(1724,66498041368780108440174737),(1725,14429708342),(1726,6936818038314403881103),(1727,3947882487389488463886),(1728,106115355115578),(1729,37783396492990288990052411),(1730,96217938911248),(1731,1053962723422486682),(1732,120409074000031),(1733,4243233078744013488178),(1734,1581152),(1735,986391685037899935),(1736,1117025764602888284),(1737,8412728724089973784721),(1738,1008906383766847551),(1739,436899747295928345),(1740,1089950282781990928),(1741,977347647512674360),(1742,118209916428351),(1743,106114550005806),(1744,932351787238940718),(1745,36876591447815424607707186),(1746,990912328639144093),(1747,599232500292505206097327014088),(1748,9150548933144977547322),(1749,981871586695684126),(1750,1085496716705767622),(1751,8043618171438351753274),(1752,1040455770481959054),(1753,9150679559526484951190),(1754,1040455772025569327),(1755,1058466322915647630),(1756,1013423729169260689),(1757,102265185591326),(1758,4169428079254035374094),(1759,136355684065397),(1760,136349643120727),(1761,1117015863091470423),(1762,1117015867252736089),(1763,1053910488633172043),(1764,12282150998),(1767,1728679),(1768,14698373279),(1769,508960090113040416),(1770,8634067138824709456076),(1771,4612231017211802509404),(1772,4612122919274195460125),(1773,9150593986731289804832),(1774,563003285842821152),(1775,508942495779250208),(1776,436899747497443360),(1777,98968060395688),(1778,8670983144970063831185),(1779,120406858768467),(1780,73450914556265487358607560),(1781,71032804604059206437519502),(1782,810744151738220686),(1783,927820696397815889),(1785,4612231017210392829981),(1786,119860794867915),(1787,98967590600871),(1788,8486475169637231820950),(1789,869293696008708238),(1790,2039872),(1791,515045623493308057539496787994),(1792,7084252339176946802713),(1793,9150666051479267508390),(1795,4169428079254035619857),(1797,107214665932886),(1798,1090003059340124272),(1799,73148277209932459902959638),(1800,981884784928833599),(1802,1058452577610760367),(1803,1080993115735982255),(1804,1099011914909573335),(1805,4612194978516896579613),(1806,1012654900665982928595003260938),(1807,4612194984015327404061),(1808,6899906535768945041562),(1809,614066016520066948023932354590),(1810,102816283074603),(1811,1080993118353236138),(1812,1040432681274720431),(1814,8523364137141049614495),(1815,74962256293718161173700783),(1816,14832771167),(1818,8486430115490425069607),(1819,549472143847800858),(1820,128658296397871),(1821,981870484633411611),(1822,74962256293718160435437736),(1823,481917598943272974),(1824,37783101309053013278023727),(1825,8265123242997524987979),(1826,4464630033127280664598),(1827,100067236380735),(1828,3948017612972643278879),(1829,128655343706227),(1831,517946396499173414),(1832,1094495120404390089),(1833,4058639521273291726862),(1836,128658296504431),(1837,129207784317098),(1838,1053968771004096598),(1839,10603733055),(1840,10603716655),(1841,549504033107984443),(1842,128656685785135),(1843,8486213926217247629345),(1845,16644989123),(1846,927841589534507071),(1847,1099011913835569335),(1848,1085463728873529489),(1849,1035951073422860384),(1850,32342234076958386618327066),(1851,4464648029931456340016),(1852,126457662636143),(1853,8928787148707174645820),(1854,1013416029702013070),(1855,644064778452729887),(1856,873801694353547421),(1857,16107036775),(1858,1013424276105830489),(1859,128655344099469),(1860,133605830910135),(1861,123315045737123898500644930),(1862,1040438178900009135),(1863,1226679837741495606097674426274549346397913122),(1864,1117026313418850484),(1865,11289920815357093109783),(1866,914281307998478367),(1867,1058466322915647503),(1868,8670956117324985655441),(1869,114363102445583),(1870,70730683775565250262589585),(1871,13020618809),(1872,788217906391629969),(1873,4612217505313006010427),(1874,1053968769125048378),(1875,1053968767111782428),(1876,873804443132616861),(1877,117570471193471488694116358),(1879,562985691509096480),(1880,8412692695292820635663),(1881,995364245313847356),(1882,1094498968896454834),(1883,96216797290539),(1884,4612230989720387510304),(1885,96768768655375),(1886,792729753094307879),(1887,117570471175457090184601610),(1888,1053968771272532058),(1889,8043428996612623147089),(1890,614087780615932416860896084015),(1891,4612194960923368480800),(1892,833234654902837280),(1893,8486484127351483146333),(1894,4612231017210392879163),(1895,4501550550020094935099),(1896,136355683942519),(1897,531485236350664763),(1898,995357646566055968),(1900,3357663238224448061471),(1901,4464594007628796518462),(1904,1089956879851757596),(1905,4501537039220608606263),(1906,15705260155),(1907,8043645160598039691296),(1908,16242131067),(1909,1035883995898552411),(1910,9150666051479267893455),(1911,8043600124601765904416),(1912,806213056735731741),(1913,3947959048583220944927),(1914,9150674998198134308920),(1915,7084391996402779259034),(1917,4243233073796210999343),(1918,614065412204740073008740630560),(1919,981886981669904411),(1920,680086977596620831),(1921,7600761188634916823101),(1922,67707889111213373116375054),(1923,6715173337014974275610),(1924,131955220668523),(1925,126457662529583),(1926,1053965466496622688),(1927,100063813394486),(1928,1117026313419071698),(1929,126458199982199),(1930,614084153543460798323030212640),(1931,788225053955334286),(1932,842269349196734606),(1933,594266230811238884687697133593),(1934,1035941171442835558),(1935,824254950418817166),(1936,58035154667961604838260762),(1937,1967626492090249233019706968113183),(1938,2393564522011632934011561415270425),(1939,72542264296171569928200206),(1940,70730425120278367294840894),(1941,131955220668463),(1942,9150404794861318774800),(1944,12885418031),(1945,70727990150057888049512478),(1946,981863890114289680),(1947,1080949679992610877),(1948,842272097908883610),(1949,70727916363081593211306012),(1950,4612231017210392879133),(1951,806211407535628314),(1952,1080990369439408224),(1954,3712052372727899697046269599154190),(1955,1116992773615968284),(1956,65893541006984408381775886),(1957,8043744286519219970071),(1958,33247747692399012482465833),(1959,15571148995),(1960,436884901741330463),(1961,4612231007314721300512),(1962,20771215915288153484462613428554760226),(1963,1116978477548445757),(1964,72845418363038630533013646),(1965,6863008500583537827867),(1966,66498483964537087903039633),(1967,66196547657538609962229900),(1968,9150666047630171045977),(1969,4464548950739385712671),(1970,1053965470590263392),(1971,131957099815024),(1972,8154420235271450837128),(1973,131956026073200),(1974,72544183180912846174797884),(1975,9150512902143969075257),(1976,136351656190009),(1977,4169401059855294529565),(1978,1117019162029252638),(1979,614076294640054461014615785534),(1980,4501550546171199995951),(1982,7084252339178893434944),(1983,864793391291850816),(1984,98967926169768),(1985,819742001586921502),(1986,126456051982451),(1987,6862891410292029530143),(1988,15704998011),(1989,8966099522201434030248),(1990,1053955574985613390),(1991,16643973175),(1992,1117012566570098778),(1993,7600896314764337471503),(1996,9150593986187843231944),(1997,1053944579600900150),(1998,8855491099955487432747),(1999,136351656673399),(2000,128653464657950),(2003,981886983952359454),(2004,837768498281513083),(2005,16241868923),(2006,1116994974384054330),(2007,1035947769452257382),(2008,1035947775424913498),(2010,16107036719),(2011,8855301930079440609313),(2012,864774697848676383),(2014,1117024661198004336),(2015,1035927980054863896),(2016,981886985562972214),(2018,711654513232846881),(2021,9150512885652569923662),(2022,9150566947541339070491),(2023,9150422813660022513722),(2024,9150666051479267721384),(2026,85772108308513),(2029,927827291655610446),(2030,614080524773717539839130951712),(2032,963853891463290969),(2033,106114751537264),(2034,126458199507063),(2035,1117012568717582426),(2038,1117024663345487984),(2039,72542633163501801642131488),(2042,869295894763380881),(2044,8670987648569691291822),(2048,106113476198430),(2052,1053944575707963435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577935,get4 s2577935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f40c080a505d1 0x2224632cc650f9e 0x1a4c42a4889892a 0x3df442a4c6f9066) (w 0x183630686b0990f 0x2e1409c812d0ee1 0x214409687a6970b 0x217409687b29a0b)) (q (w 0x29fe09f8a7e9b97 0x158e3e585630641 0x1b326e6c12d18dd 0x1a0c4854df1861a) (w 0x50c1994e0591fa 0xe1c2418df88667 0x5c43144e0988ee 0x17ec42f416f82de))) (q (q (w 0x268479e4e1390ba 0x26ba715c8c70f0a 0xdd44c34e33969e 0x39360ed83070bb6) (w 0x38cc2638e5d0d61 0x17ec3f54e558782 0x38246724e578df2 0x9a6163826899cb)) (q (w 0x3a42704c3110cc9 0x39a60bc8e5d8302 0x1f1a1a4c3491981 0x360c4d74cc1802e) (w 0x360e3e587c70dfe 0x2ffa748cb4f1099 0x38ca5ffc51f0c76 0x20444489ad098e)))) (q (q (q (w 0x65c10f4e338aae 0x38cc3ed4ead8492 0x3b5e04087ca9c67 0x38cc19c8dd10de9) (w 0x395c3584dd19dae 0x37466e883c11daf 0x2cc3df8f790df1 0x16040408dd11c9a)) (q (w 0x296628c8a589ba3 0x1d3a373c6e71065 0x26b426a8b590132 0x17745424e4d898e) (w 0xf6c542c5d30a2a 0x1b9c709860110a2 0x218c433863b10ba 0xd2453a46e78b02))) (q (q (w 0x18ec2ba8a590c76 0x210c424884d108a 0x20e21a4ced7002e 0x1f52431c8430c02) (w 0x2a141ed86f90c02 0x39ea52cc63b0d62 0x22741ed85d30bba 0x23cc18886b10c02)) (q (w 0x33042c08a591092 0x37444d786e70692 0xd260408e330782 0xd2426388891359) (w 0x1be21a4c5570102 0x35b442846e78c06 0x23ce4c38db29093 0x2a9c254807d02f2))))) (q (q (q (q (w 0x26b426389ad12de 0xd24289845b08e2 0x382447b4a599c66 0x228e451865110ba) (w 0x131c4d684711c99 0x146471983490aba 0x3c74477434994b2 0x3eac4448c1494b3)) (q (w 0xd2604085570692 0x39a253aca810831 0xd261a48e33154e 0x30c3ed833d1359) (w 0x230c4dc8e2a867b 0x155c19e8e5510aa 0x20444482eb161a 0x1f6a19ec3490aae))) (q (q (w 0xcf619e80811b06 0x26bc3e5831b1ab5 0x2a1606c87150dfe 0x305643385290ef9) (w 0x1f1c37c8e571d9d 0x2d9a6adca85161a 0x356c19e4d6d856e 0x2e8a19ec3490102)) (q (w 0x1bfc4d789ad08c2 0x22240618ee90fb6 0x2e8e1a485570102 0xd261a48081150a) (w 0xf6c05bc9d3016d 0x180434c87d50a32 0x1be4188863b1d9e 0x1f1c37f89af0f96)))) (q (q (q (w 0x31a2542cfab0b02 0x2a145d14c698636 0xcf6040833d0692 0x29642fd86011131) (w 0x1ecc2fd87b48693 0x228c77588bc94b3 0x39ac73448a38ca2 0x4fc391433d867a)) (q (w 0x29fc3e54a858282 0x2cd253fc11901f6 0x3e9a5d1c7cb0272 0x29fc4a54d5b9b9a) (w 0x1be26c1c33d0102 0x1efc4db88891d8a 0x155c0408ba312ce 0xcf40408d831296))) (q (q (w 0x360e09c871492cf 0x252c53f87cb01ae 0x259e040833d12ce 0x285253fca4f0a71) (w 0x1246514a15802a 0x2042b1894a9b9b 0x1fd419ec967067a 0x259e18885428ac7)) (q (w 0x22b63da85531159 0x37461ed8c351609 0x1dba715ca251361 0x11d249ec90b127a) (w 0x126c2cc44758906 0x28cc53789390d56 0x36fc49c449b8f72 0x23a42ccc8d911c2)))))) (q (q (q (q (q (w 0x155444d4a33959a 0x377c3fd4e338f6e 0x8940db853c9c9b 0x2a4c3cb453d8446) (w 0x154c37a4e55909a 0x29743f54e57935a 0x39ee350870b135e 0x272435a899104b9)) (q (w 0x15fc1738aff0c62 0xb044c38e570582 0x23ca12ec5791cae 0x15fc50f82e70d6a) (w 0x4d438a48f384ba 0x106c06b80031c56 0x8bc1b98375154e 0x1efc3e3870b130e))) (q (q (w 0x1f2c2a68aeb05ce 0x9744798cf914f2 0x5e45e1425d93a2 0x153653d87a08837) (w 0xb9c12e89f90835 0x1ad45c3425d93a2 0xa9c0fc850f0a56 0x7e6238863705ce)) (q (w 0x18dc0fc89ff130d 0x15543ea41f988e2 0x155445042a78dea 0x5e40fc48f38f7a) (w 0x153c3ed41f984ba 0x272420c425d8dea 0x26c12e454f896a 0x37224c8c1f915d2)))) (q (q (q (w 0x7e60fc8991154a 0x22ae45585530f65 0x264645785530f6d 0x28bc2a985b30935) (w 0x7e417386b5135a 0x2c7224dc9911156 0x1f8c24d4aeb8aea 0x27344d981f90b02)) (q (w 0x143c235854e8937 0x2baa2a7c2e713a6 0x37242bc854f0792 0x125431d8e7b0a32) (w 0x153e3f5870b135e 0x1fd256ecadd0a1d 0x1be4153854f0d6a 0x126c0fc82e70dfe))) (q (q (w 0xe042f8449b84ba 0x176c2e9817503ea 0x153e15381f587b6 0x97424d81f90b02) (w 0x23b46eb88e88937 0x372647088e511ba 0x15563da85551131 0x2392715c4c10e25)) (q (w 0xdd420c4e7b8e26 0x1a8434b4ec586e6 0xddc1b984b69d9f 0x22cc2a8889e9daf) (w 0x1be471586fe9167 0x38ae4d7870b0fea 0x1f3c15a809505d1 0x6040be8173130e))))) (q (q (q (q (w 0x126c4e98a791dbb 0x30063508c009dbf 0x14640fc85810fc6 0x274424d8ceb1dbe) (w 0xb9c35a849b19d6 0x33ac24d41f995d2 0x7e617386b903f2 0x253a24dc88118b5)) (q (w 0x15e476e837f06e6 0x220635a87e382f2 0x1ae40fc82e70d7a 0x316e72b8ae985ce) (w 0x3b7e0b981791a2d 0x316c0fc89c106ea 0xa9a574cae9054e 0x316e57482e7088e))) (q (q (w 0x2e5a775c46b1391 0x274c4e48acd08d6 0x34641738ae90876 0xa9c12e81f90b2a) (w 0x26fc6a74ef99cae 0x165468c8b971dae 0x2ba4173856503f2 0x287c3d889be972f)) (q (w 0x2ba41738b971366 0x24324d9cef9054e 0x316c1738ba709c2 0xe8c2ca8d191366) (w 0x395c12e82a703f2 0x2e5e4e88ceb1367 0x22022d6cb790b59 0xb9c22389b314f2)))) (q (q (q (w 0x7e60fc8b9715d2 0x366a440c173180d 0x46466449b38d4e 0xb9c18889b30ae2) (w 0x2c5a4d9c2bf0c76 0xf545664ae9975e 0x24ac2874b7986ea 0x1bfc46887ea9257)) (q (w 0x10643fa86f90e16 0x7e465c46ab8d56 0x1bfc57587ea91a3 0x1ae44d786f90e16) (w 0x274c1538edf05ce 0x5fc0c08b30972f 0x1cdc4c381750602 0x2e5a39bc9d305ce))) (q (q (w 0x1ae435a86ab0792 0x274c17382a71dbe 0x1ae476f85810a9e 0x153e4e982a705ce) (w 0x7e43cf85531039 0x1ee62a987b89663 0x16622a7c54f1cad 0x2b342c688e91dda)) (q (w 0x166617384c109c2 0x36fc46e8bb311b1 0x116c23589c911ca 0x11ac2c689c891cb) (w 0x10ec223894d1786 0x3bb44728adc9393 0x16644e485830d6a 0x153c21d844713a6))))))) (q (q (q (q (q (q (w 0x1ee22a7c2e7054e 0x16664e588a50c76 0x3b7a2a7c54f1cad 0x9723dcceed06f2) (w 0x1ae4719454f8a9e 0x143c1e482e7163a 0x2e1c2b9854f08e2 0x15544798dd50716)) (q (w 0x1cda2aac54f08e2 0x2de42b888d102b6 0x143c51c82e70aaa 0x2b720adc54f08e2) (w 0x143c0ad8ae916f2 0x274c17384711472 0x18f20adce570a9e 0x1ad40ad450f9832))) (q (q (w 0x2534153415b85ce 0x395c0ad854f08e2 0xafc3fd415b84ba 0x155676b8ede8a9f) (w 0x137c47488870719 0x2f0c6e4463d89c2 0x15541ce8581071a 0x1ae42b38ed70a0e)) (q (w 0x14ac29685190d6a 0x56c153850785ce 0x2b34630838c8e6f 0x3b5a452c4711472) (w 0x229473588d189c2 0x14ac2968737054e 0x56a153c2e702b6 0xa9e15382e70ad2)))) (q (q (q (w 0x14bc3c185530ee1 0x154e153815b05ce 0xb9c153854f1661 0x1a9c56288aa8a9f) (w 0x15a615389910b32 0x2c142c18a6d0b4d 0x314c2a78569073e 0x27344df86a70b32)) (q (w 0x14ac29687b1071a 0xa9c50f82e702b6 0x153c35a8a2e8a9f 0x1fea2a7c2a705ce) (w 0x154c28c8ae10636 0x272c62989910bbe 0x22b40ad82e7054e 0x24744554553854e))) (q (q (w 0x2c145e08573071e 0x26442a983db1786 0x1ec44df852d18a6 0xb9c4e68a1f02b6) (w 0x1ad41538a2f0a9e 0x1a9c336415b85ce 0x56c12e42a78b66 0x9762b382e682b7)) (q (w 0x4643578f3706a5 0x56c0aa87cb0292 0xdc118454f85ce 0x1fac00187d50463) (w 0x36c3df87c70e16 0xc6c66d884c8aa7 0x15a60ad8309144a 0x33222ccc1350e45))))) (q (q (q (q (w 0x1be239bc5690262 0x1c2c0b98e03156a 0x160c4e984c102fa 0x11c40bc8b868f63) (w 0xb9c26c87f50f62 0x1af43e18ab914d2 0xb9c27181f90d72 0x1d3c39b87148f63)) (q (w 0xb9c2718abf01ae 0x56c53c87cb13a6 0x164c70c8ef48e6f 0x1a9c39b8acd0b1a) (w 0x1f2c63f89d30982 0xb9c0fc84e314f2 0x212c5c987948e6f 0x1db455f80db01ae))) (q (q (w 0x1f2c63f87370c7a 0x138c0ad81f914f2 0x29a43d882e709b2 0xafc3e1425d84ba) (w 0x1f2c3d8c1f90e6f 0x46468f48ab94f2 0x23966838748915b 0x56c0a9854f115a)) (q (w 0x18ec767454f85ce 0x1da43b585df0636 0x53c2a787670ede 0x1d2a2a7c2e702b6) (w 0x22b63c887251a0e 0x2bf4084c1090a25 0x54c456854f08e2 0x15c435c8149029e)))) (q (q (q (w 0x29e43e5815b05ce 0x1a622a7c25d1156 0x3864456c31b1b7e 0x16342c988ed0f16) (w 0x14b4295852f071a 0xb9c350854f0a32 0x97476b8a790f96 0x15c42488ac08a9f)) (q (w 0x31fc04b814f0176 0x56c0fc82e7056e 0x221c4748a790f96 0x4640a48efc91e7) (w 0x56c17386af0ae2 0x23cc56a8a790f96 0x23ce47488871216 0x153e12e82e70a9e))) (q (q (w 0x4260ad81090975 0x15c408c88ab1a3d 0x97453c87cb05ce 0x2afc06d877a923b) (w 0x1e2c3c9838d1366 0x274c53c87cb123a 0x56c0a481f90f86 0xb9c2b8810908d6)) (q (w 0x21323c9c25d0a9e 0xe3455f80db1526 0x1f2c3c988ed0f2e 0x4644e988ab14f2) (w 0x424235815b0292 0x9742a782e70ae2 0xb9c2b8810908e2 0x22b43c5479384ba)))))) (q (q (q (q (q (w 0x29e43e586a111da 0x1f0c66c8bbc8f17 0x2a9c4fe87c70e2a 0x7e43c5838d0972) (w 0x13dc53c87cb02b6 0x28e45f88b688f17 0x14bc3c584711cd6 0x1e4c28c852d0a56)) (q (w 0x23cc12e854f05ce 0x258212ec25d05ce 0x974534454f812e 0x2f9c284811084bb) (w 0x11bc6ea478b812e 0x9744e847938716 0x26b42a888a084bb 0x4c409d87249157))) (q (q (w 0x56c16089fe915b 0x53c63f8a4c91e7 0x7e417386af0232 0x354c461491d82b6) (w 0x3b8431d8e0d11f6 0x3cdc153878c9187 0x1a8446186990636 0x3b1467b815a854f)) (q (w 0x1cf45eb87ca91f7 0x53c0a981550ec6 0x1cf60ad82e70232 0x1ae43c8891d1209) (w 0x1af40ad81490f96 0x354c3c6491d85ce 0x1efa4a6c8bd11ee 0x2646762815b1b42)))) (q (q (q (w 0x46448e8e4d05cd 0x56c3e1814f1572 0x264417386bd03f2 0x148c153491d84ba) (w 0x1e4448288c1054f 0x1a9c461866c9323 0x230c472876e9187 0x1f2c4c8894d0b66)) (q (w 0x230e17386b90d7a 0x1e3c47f82a7117d 0x1af43e586b91186 0x354c48142a785ce) (w 0x231448588fd0f2a 0x23967628e689187 0x1e2c0ad494d84ba 0x1f2c15f82a68f17))) (q (q (w 0x7e43e182e70d7a 0x44c285841c854f 0xa9c461499182b6 0x325c3c58991008e) (w 0x1f2c0ad8ec50ae2 0x974776891d0d7a 0x25342c182e70d72 0x16662cc874a854f)) (q (w 0x19bc3388b531c19 0x1a9e17386b90d4e 0x56c08a84b312a9 0x1a9a3c5c2e709b2) (w 0x2ae42c186b91dda 0xb9c35e81f90f86 0x1d1c57c88109187 0x1e2c02388c30eda))))) (q (q (q (q (w 0x130427188fb1572 0x974762894d054e 0x1f2c0fc815b0f86 0xa9e48e82e70d7a) (w 0x23946e48e851cf5 0x23a44768d1911c2 0xb9c35c891d054e 0x2ee439242a784ba)) (q (w 0x1a863508d990e92 0x160405ec17f0179 0x3b1435c8edf1cd2 0x974153878b85ce) (w 0x1aac1ea89ce854f 0x42476f8e6908d6 0x3b143c58ad50ae2 0x97417386b9054e))) (q (q (w 0x386462089988213 0x164c2c788e91ee2 0x24aa355c1f90b1a 0x1aac56a810916f2) (w 0xa9c35c86bd0f96 0x42612e82e71d8a 0x56c28a810b0839 0x2c0406d8ce0854f)) (q (w 0x1aae0ad81f908de 0x5cc461c17d1c05 0x1c2c38986fe91cb 0x1be46e089af0fea) (w 0xe340bc86ab11ca 0x1ae40a782a707aa 0x2a941738ec515aa 0x56c12e8109135a)))) (q (q (q (w 0x1c4e0bc88e4854f 0x27e42bf86ab0719 0x3b1435c87130752 0x4244d68aa505ce) (w 0x1c4c71543a984ba 0x2b5415385710752 0x97476282e70d72 0x15e408489ad154a)) (q (w 0x9761bf8e688213 0x26b41ce878b1689 0x29a45528109070a 0xea63508746854f) (w 0x306c0858cf30aa5 0x56c0a9838506fe 0x42e173856b0d72 0x42c05ec1790179))) (q (q (w 0x424153837f0d72 0x9746c8410b85ce 0x2f417385190d72 0x137c08585710d72) (w 0x42e084837f05ce 0x9763c185510f01 0x2272085c10b13a1 0x2aea2a9c8b10aa2)) (q (w 0xb9c0ad841f021a 0x436084810b073a 0x229408685070ae1 0xe141bf82e709be) (w 0x42c1538109070e 0x4645eb8f36821b 0x56c0aa87cb0292 0x52418d872505ce)))))))) (q (q (q (q (q (q (q (w 0x56c0aa87cb02a6 0x8ec49e450785ce 0x334a350c749120a 0x5543e581190a0e) (w 0x56c3e182e70d72 0xb9c0a7874f03f2 0x464350450782b6 0x5543e58153029e)) (q (w 0x240a350c2e702b6 0x1a8428387471262 0x1f2c63f81530232 0x7e435c814f02aa) (w 0x33f2283c15b05ce 0x56c0fc839f1962 0xd5a350c10b0212 0x5e435046ab98fe))) (q (q (w 0x1e0e09d80028d43 0x4241bf857f1cb9 0x4241bf80bd0d42 0x1a84353478b98a6) (w 0x1e2c08689ad0996 0x12c68a8810821b 0x4c442580db0226 0x20bc481879519b2)) (q (w 0x56c0fc8c7f021a 0x14bc62985070216 0x1fec3a782a705ce 0x1a84715410d85ce) (w 0x141c173810d0ae2 0x3002086c78b18a6 0x1c4c28c85811786 0x1e2c08684630ae2)))) (q (q (q (w 0xa9c085850718a6 0x4241bf83850712 0x3b5c543410985ce 0x154440d410b921a) (w 0x2132086c1f9103a 0x1dec42288471c3e 0xb9c35a8108854f 0x24c21c4ce310213)) (q (w 0x141e0fc80a518fe 0x1a8653488f31cd1 0x29a4353c4470e15 0x141a3c5c10905ce) (w 0x13e457545078276 0x1d1439f84f99bae 0x1d1c3a087390e92 0x160c77684490a0e))) (q (q (w 0xb9c53484470d42 0x28ca283c78b0212 0x160c776843b0982 0x1d1608482e7088e) (w 0x1d7c3b38d530ed1 0x5240a7874b0ede 0xb9c534844702b6 0x1daa408c7cb0212)) (q (w 0x1d943af876709f2 0x160c776876d0ede 0x141c08482e7088e 0x29a43508a790f96) (w 0x2fbc20a8bd489f3 0x42421d878b09f2 0x56c1738a6911e6 0x6404b80be89f3))))) (q (q (q (q (w 0x62c0c3876305ca 0x1f2c283881109f2 0x7e4350874514f2 0xb9c220844902b6) (w 0x26b453488f30212 0xb0425c4019954a 0x1ad400c418782b6 0xf84210401985ce)) (q (w 0x39ac56a8ae88317 0x4241738e5108e2 0x314c38542c18032 0x3b5c2b289d289f3) (w 0x31fc68383a88a0f 0x364c1db8bef0e9e 0xfd4295852f15aa 0x56c0fc82e70a32))) (q (q (w 0xb0427c80190212 0x341c68e87548753 0x7e43e180030476 0x5cc46183a68d43) (w 0x1a8404b8c7d132a 0x1824084815b05ce 0xfb41ef46a18f62 0xf7e00c81090a2a)) (q (w 0x1d1c4258cfb0f29 0xf7c06d80d70d42 0xea4574846b1b26 0x64084815b05ce) (w 0x141c27c82c10b06 0x1fec00c810905ce 0x2fbc67842c185ce 0xedc3a481350ad2)))) (q (q (q (w 0x14bc56a8d930f2e 0x56c17383f50a56 0x20c444580190212 0x364c3a443a983f2) (w 0x35c3cb8e55026a 0xb9c57483df08d6 0x222c00c810902b6 0xea40fc8831057e)) (q (w 0xf7a27cc2c11216 0x56c1d484f901b6 0x1f2a160c2c10032 0xb062bc82c114f2) (w 0x11042b2818715a9 0x2b720c3c10905ce 0x23cc1c68acd08d6 0x42417384410876))) (q (q (w 0x61e1608019030e 0x12c08980db19bd 0x15d439e82631012 0x386437f8c4111b2) (w 0x23a441288dd11c2 0x61c2c685930b1e 0x7e417382c1088e 0x1ad400c810902b6)) (q (w 0x220c1c6418785ce 0x33ec57a426391c2 0x12842a987931b26 0x6408482e7057e) (w 0x61c454810d15e6 0x9742a888390ff6 0xf7c06d80d7135a 0xe2400c815b05ce)))))) (q (q (q (q (q (w 0x61c6298af71166 0x1a9c086c1871156 0x263a0c3c2e70212 0x1f1c35782bf0476) (w 0xb9c08484490006 0x1f2c3e18187021a 0x26bc3fa81f914f2 0x10442b78112830f)) (q (w 0x61c06d85150826 0x4341c4801902b6 0xddc67040198212 0xc4452d410d86f2) (w 0xb9c35a801882b7 0x61e35c80bc8033 0x29a400c89d305ce 0x23cc05e41f98712))) (q (q (w 0x42417384470032 0x106c0fc8aa5135a 0x7e4223843b0032 0x166200cc10905ce) (w 0x4c43bd4109915a 0x195441441f98eaa 0xb0600c86b084bb 0x231a173cab9102d)) (q (w 0xe2647f88a1198a 0xea678485f711f1 0x22fa1efca8f1095 0xe24280841197f6) (w 0xc543db43898032 0xc563d587b50ee2 0x1f425d845b0711 0x106e63f83528713)))) (q (q (q (w 0x1c92220c0c91989 0x1e9a223c129023e 0x2dca250c7ab1e66 0x141e22d84f98032) (w 0x21543af8d271b2d 0x197c42e4551916e 0x643f84553902e 0x15a604d8df88acb)) (q (w 0x1fba2b7c0191eed 0x2eac469458d8cbe 0x1dd43d6458f9042 0x16664668e430b27) (w 0x2242350c2bf133d 0x4b442f46a79a0a 0x4b442a46af919a 0x21441888f6c8e4b))) (q (q (w 0x233c0ad88cc8e7b 0x166445b474590ae 0x1dae72487b68ec7 0x1ed2392c7250f55) (w 0x2a3c485478b8d5e 0x33123d8c9491062 0x8bc71f48098186 0x1eac08f87849023)) (q (w 0x1d5c08d87a2903b 0x4943a5411b8efa 0x227600c8b8e904b 0x1ac2452cf470d61) (w 0x22a600c80171f22 0x1faa455c01916b5 0xb416987bf1c7e 0x22b608c8097022a))))) (q (q (q (q (w 0x22c67df813f0aa5 0x1d9a459cd0110a9 0x1572461c85f027e 0xc4420848e58032) (w 0x1cf445048e990aa 0x97612e88fc91e7 0x33123b5c76b1181 0x1b4a47dc3cd125e)) (q (w 0x494427491d825a 0x24be5b68b689257 0x24c600c801716bd 0x15f41fc8a4f0a7d) (w 0x3d1c3f7493d972a 0x10c08f8ccc929b 0x6422087b50f1e 0x2556662885e8883))) (q (q (w 0x190a4c7ceb9103d 0xe1c29c49918106 0x646b14999870a 0x1d8409d873a9367) (w 0x4fc4dd49c9950a 0x195473a88fc9397 0x39a24e6c0191262 0x163447b49d18d66)) (q (w 0x17f442f458d9142 0x17f444749f990a2 0x197c2504a1f917e 0x2d9a517c7b30f3e) (w 0x19a600c855d0cd2 0x28ce3d18e4910bd 0x29fa526c725116d 0x29a65ca857d07f2)))) (q (q (q (w 0x24c2536cf3f0c65 0x180442e4a798ca2 0x39244664a7f90a2 0x2a4e5f484ba950b) (w 0x232a552c5731e21 0x207a53cc8d314f2 0x33ac40d4ab58cbe 0x2ae63d3889f0caa)) (q (w 0x2ed255fca3917f9 0x14dc5434ac18032 0x3d1c51c84b70a6a 0x177c5608afb08b6) (w 0x12de28c8fbd04ba 0x27444988ab919d6 0x2b0422d8abe9473 0xc543da85350a6e))) (q (q (w 0x14644988ab91472 0x146439e431593a2 0x14dc2838abe9473 0x5e47174a878a6a) (w 0x146422087bf1573 0xbac4db8519150e 0x12dc4aa80fb13a2 0xc5406989311472)) (q (w 0x274417589b70a32 0x3b7427c8f74862b 0x2e1c22d893112f6 0x146418a857f149e) (w 0x146447482eb136e 0xea444c431593a2 0x12de49884419e12 0x25567de8a5b04b9))))))) (q (q (q (q (q (q (w 0x28e64f98e4904b9 0x274422083150d7d 0x2a1e22088aa862b 0x2b1600c808113b1) (w 0x97447dc5df11f5 0x6404089551f7a 0x26dc28c8a87158a 0xc544e8844105d6)) (q (w 0x6404088a892ab 0x26dc220831512aa 0x313a18ac9d105d6 0x2e1c5df88a988b6) (w 0x1464489857d149e 0x30445e049558032 0x398a543c01917e2 0x64562c2eb136e))) (q (q (w 0x2da45b6878c95bb 0x194428c8983127a 0x274418a895515ba 0x22a45e04ae18032) (w 0x23844788bf11153 0x2afa470c0190a32 0x22a600c85191152 0x21e446b80171825)) (q (w 0x325c1d5885d0fca 0x26dc28c88a911b2 0x14d429b88e105d6 0x255456e865115c2) (w 0x193243cc9d1062a 0x301c25e81890556 0x2e542be83a10be2 0x216c506885d192e)))) (q (q (q (w 0x2b8429b88790622 0xc544aa8add0ca2 0x24bc3ca485b93a2 0xc5428c8983127a) (w 0x29b243cc01910b6 0xc4431c850701a6 0xc4428c86990a32 0x22a44bd8edd0f76)) (q (w 0x219443c85350a6e 0x26dc4aa8add10b6 0x141e18a89d105d6 0x216e00c89131cc5) (w 0x232c4518ceb1b95 0x26dc42d897b0ca2 0x25c6fc485b85d6 0x228e00c8e6290f3))) (q (q (w 0x15a4454c9670f75 0x234c43288a312f6 0x2664534891310b6 0x274417589b70a0e) (w 0x244c4984507862a 0x236635e850690b7 0xc5446c8a6914e5 0x5c17589b713a2)) (q (w 0x2044bd48e18032 0x141c46c8a6911c2 0xf4a283c019062a 0x5ec45e86f10726) (w 0x17742f28641172a 0x1a6c34c837b0852 0x5c28c8c0f1826 0x1f6445c886f0b8a))))) (q (q (q (q (w 0x64188888f0bee 0x231446082eb136e 0xdee35e8a6882f7 0x230444785f71589) (w 0x194400c850713a2 0x5ec42a837b117a 0x274418a8507118a 0xc564e884b682f7)) (q (w 0x24f45348591192d 0x5ec18a8b9517da 0x1cf218ac9d110b6 0x5ea1bdc2eb136e) (w 0x296c42f43938d6a 0x23ec42f43d390c2 0x10a6188885110c2 0x16d225bccc50fd5))) (q (q (w 0x3abc4a4827d0356 0x178400b88e508fe 0x3eda13ec69b0d32 0x237c13e81191352) (w 0x187452d88cf0fda 0x1d046c28c3c84fb 0x141e117823b0f7e 0x252409f88ad0ecd)) (q (w 0x9f447c88cd0a0e 0xbac4db84b70186 0x10a413ec37b07a6 0xbac4db86630d4a) (w 0xf4e52d876a86f7 0x23e442f891d0f69 0xdec3b188f307a6 0xe4c29d8a690852)))) (q (q (q (w 0x274417589b70a32 0xdee18a86a502f6 0xf4e44b865f1035 0x141e477865f1051) (w 0x9f22c8c3110aa5 0x198c4e88519017a 0x16441c9853b02f6 0x26641bd83150ad2)) (q (w 0x13e437a427d8726 0xdec28c8b6908b6 0x26dc1c9827d1332 0x49c369427d85d6) (w 0x23c432f882a862b 0x5ec35b827c86f7 0xe4c53488e884fb 0x164613e89d10a32))) (q (q (w 0x22ca2dac0190abd 0x14642da872510f2 0x22dc21589990b22 0x9f4460888f0726) (w 0x5ee0bd86b713a2 0x23b43f78a8711fd 0x64488427d9f3e 0x5ee0bd89ae8727)) (q (w 0x20922c8cac111b9 0x159c0bd45e1823e 0x22244e687c28bcb 0x50c04b81110186) (w 0x251454287ac8287 0x234a320ca331c12 0x24c432088651152 0x17f43f541438286)))))) (q (q (q (q (q (w 0x14643ea81430c83 0x122c27a8a690a76 0x1f6c0bd85e51332 0xb5616a88ce8287) (w 0xb545b18bc50ed1 0x3eda378c0190d36 0x23e23b1c8e514b6 0x10a43a2876316de)) (q (w 0x1acc220873d11d2 0x1464534814309d2 0x5ec26082eb136e 0x1d6a0a1c0190bca) (w 0x64448885116c6 0x157467588b08853 0x5c28c83110de2 0x1bc600c84e90982))) (q (q (w 0x464458802d12f9 0x22ac1e688e50e52 0x1d14378885f10c2 0x50c21483490d66) (w 0x13042f28e6909d2 0x146417589b702f6 0x21545b188b68287 0x14640a184298ebe)) (q (w 0x39a427485e50982 0x15720a1c01902f6 0x14642608599048a 0x14640a184290032) (w 0x39a427485e50982 0x33ca0a1c01902f6 0x1acc05e4429808a 0x50e73481430b33)))) (q (q (q (w 0x13d404b88090221 0x233444881470d6e 0x640408a0e8de3 0x146437885928e53) (w 0x224446683cd0916 0x164e4cc853b116e 0x110225bc4b70fa9 0x12dc3ed46f18d76)) (q (w 0x56404b81110186 0x2044ec8930896f 0x22aa39ec0190286 0x12dc040873d1472) (w 0x50c4cc848b09ea 0x14640bd85e50a76 0x2f1468144b78032 0x20425b888f1f22))) (q (q (w 0x17942c989b7002e 0xbac0a186f102f6 0xdc00144b78032 0x50c35b84b689eb) (w 0x22dc7398a78896f 0x223c21588c08b27 0x1cf635d89128de3 0x23023a2c97b1261)) (q (w 0x1aec3a2888f178a 0x2044bd85930e7a 0x6417589b7002e 0x1da409387b68b27) (w 0x157600c855d178a 0x179453486b70b25 0x23e20a1c143096e 0x2ad445e44b78ed6))))) (q (q (q (q (w 0x242c76d88f68b27 0x2d8c3b7473d91fe 0x14644338e6909d2 0x17940a188d50982) (w 0x24120bdc01902f6 0x2047cf8bc50d76 0x228417589b7002e 0x5ec2f2814311aa)) (q (w 0x197c41841438032 0x5ec35b81428bcb 0x5ee00c85008287 0x1cd23a2c86911dd) (w 0x1d8e42887a70252 0x23f23b5ced90f7d 0x643f788cd169a 0x20243f887449013))) (q (q (w 0x2332404c0190a32 0x33ac4bd48259186 0x154440488250fde 0x47c3d645518a32) (w 0x20265c288570f0e 0x209644885fd1199 0x40242dcc2319d9 0x1a4c45148698032)) (q (w 0x1e9c21587b690df 0x116c34984f890f3 0x2724168885689f3 0x222632f882085a3) (w 0x1d6a454cf911789 0x2372456c8511b2e 0x18ba458c8950fde 0x15fc28383d317ca)))) (q (q (q (w 0x234429c48c38032 0x23461c083831cd6 0x13ac3d141438286 0x2366428885f0efa) (w 0x20ca46ec6b90a75 0x106c7bb42a7854e 0x25747ab441b8032 0x1d3a470cf37190a)) (q (w 0x1dc2474c7150262 0x46c2f0874d0262 0x31c79d87808237 0x25ec36c84a10a02) (w 0xc6c4d744a18032 0xc2462f87cb166a 0x140667582170836 0x1ef22f0cf031141))) (q (q (w 0x13ae18d88ff09d6 0x1e5c3c783cd14bd 0x34fc0e285e109d6 0x238479b82270f7e) (w 0x85c46c841b0d56 0x140449484410a32 0xa9c29f84411dca 0x15ac28c814311ba)) (q (w 0x85c2b7441b8a76 0x106c08d88e919d6 0x1104772853b0ad6 0x14640a188dd054e) (w 0x1fac70f87ca8837 0x4443858b35135e 0x14ea0a7c14f012e 0xe2408046ab8ad6))))))))) (q (q (q (q (q (q (q (q (w 0x2292080c0191dca 0x3b9437a8101018e 0x2c72080c0190882 0xf3452e82390bce) (w 0x1e543c78319151e 0x3cdc2f084eb0f2e 0x85c46c8101190a 0xe26772853b0a32)) (q (w 0xad425e85a51b65 0x16541c482710132 0x146429d814f09c6 0x12844c085ee8713) (w 0xe242bf8b6908b6 0x14fc77289830d56 0xa9c20d814f09c6 0x146429d88dd0286))) (q (q (w 0x1ed470f87b68713 0x1e3a250c11f0f7a 0x23642508781129a 0xe9a250c119042e) (w 0xad425e8db30b4a 0xe2425082710132 0xa9c20d84e3029e 0x14ec4c181430a32)) (q (w 0x2c8c42342a791ba 0xe2641c8845109a 0x229220dc5011971 0x236408085e109d6) (w 0x1104772841b029e 0x15ba080c019042e 0x4042508be711d2 0xe2473786ab042e)))) (q (q (q (w 0x123c52784d90ae6 0x237422082a7090a 0x14ec0a185191dca 0x53e2428b908203) (w 0xfe41f781750bb1 0x24f40a7853f054f 0x40608089830a76 0x4421c4c3371919)) (q (w 0x1eac3af809713fa 0x104220dc11f0262 0x1e1418d851911ba 0x123e0808855118e) (w 0xe22250c1190711 0x281c3df84a10836 0x230429f83f907de 0x123c49e86b9029e))) (q (q (w 0x20f43c288550636 0x260c0a18101118e 0x40629d86bd0a76 0x53e47f858d1061) (w 0x40629d86b50201 0xfe613781d51bc5 0x106e4488fcb1159 0x2d02247c1751ce1)) (q (w 0x6478a44a18032 0xc141fc830289d7 0x140600c858e87f3 0x21d2081c0190205) (w 0x64549453b930e 0x232c72f8eda8adf 0x1636466885711a6 0x146452b85510835))))) (q (q (q (q (w 0x5044d9441b88b6 0x9c404d86768aa3 0x35452b45698ad2 0x169644488ca8b1f) (w 0x14d429b8d49157d 0x116c5528b228bb3 0x211442688471582 0x3db22f3c5191072)) (q (w 0x1ac22f7c01910ee 0x18b42f7856504ba 0x6422d84410a32 0x325c12f8d508cef) (w 0x214444f881b0bde 0x325a2f7c519112a 0x9f42c886ab9102 0x2afc22d86770bde))) (q (q (w 0x24a42b58567042e 0x1afc29b85350a32 0x40477289d10bce 0x8c662427d8286) (w 0xe6c38786e3039e 0x177c18c8b1d0b9a 0x20cc42383cd14b6 0x110441c8845109a)) (q (w 0x3ce20e7c1ff0b2a 0x352c07583270b7a 0x14640e781790c8e 0x274477281430c3a) (w 0x23520e7c10104fa 0x13a41c942d585aa 0x20fc1e686d307e2 0xe4e41c8845108e)))) (q (q (q (w 0x159e28c86b51a96 0xe4c2b380eb0a75 0x9f40e785190d6a 0x274477281010286) (w 0x172c7128410839f 0x146435585730c5a 0x231c45f85df1dca 0x9f645d85d91182)) (q (w 0x22a22b3cf9117a1 0x9f445b892905c2 0x9f6460883d1dca 0x22ca208c3090821) (w 0x22dc36987250b1e 0x20f4460827d0d6a 0x50c28c81cf111e 0x73e4e884410202))) (q (q (w 0x1f1c13ec3231a95 0x73e08081cf0286 0x58404082170acd 0x30c08141618032) (w 0x2114560884c8acf 0x206a2b5c5191072 0x352c2b545919dc6 0x15fc5278b8708b6)) (q (w 0x23e22e5c143039e 0x1a643f488fd0bc6 0x1fbc1d581a50d36 0x1cf443e8c971bc6) (w 0x25ec10b88b11eda 0x3b4147864d1676 0x14641848325064e 0x15ac2e5857f1dca)))))) (q (q (q (q (q (w 0x15fc5278b8708b6 0x4040a189d1039e 0x1cf45be858c834b 0x85c4bd841b1eda) (w 0xc2407580ed1252 0x15ac22085191a96 0x3b944e88b8708b6 0x293c0d281430202)) (q (w 0x682076c1cf0afe 0x9f407641a585be 0x116c08081430ad6 0x73c2bf8a4f170e) (w 0x3a0472f8bd081db 0x194446088bf118e 0x104213ec019118a 0x58442a827d0a32))) (q (q (w 0x22f446088bf118e 0x163c59d8e1082c3 0x32fc34a8d270c72 0x19440b088b7178a) (w 0x230446288bd0bbe 0x223c463883d117e 0x4040a1851901da 0x73c2bf89d11dca)) (q (w 0x1adc28c839281db 0x1ad407641618d6a 0x21441e9859084fb 0x3032147c0190882) (w 0x3b94461439381aa 0x1fbc1bd85df16d6 0x1572208c6d91dca 0x2f1220dc8cd0a0e)))) (q (q (q (w 0x2354418855d8cbe 0x106c20888f7120a 0x1b6477284c109d2 0x15942838b748823) (w 0x2da40a7845b145e 0x11041c986d90822 0x58413e828f1332 0x27440e780ed0286)) (q (w 0x40628c81011dca 0x584080857f0ce9 0x50c77289d101da 0x40607686b7039e) (w 0x53e170855d103d 0x1b4c0a785690e49 0x146435a8999116e 0x22f40a1883d111e))) (q (q (w 0x3b408088c10d6e 0x3b944e881cf0afe 0x40600c833c81db 0x2da20a1c2271a7d) (w 0x39a20a7c4850916 0x64441541618d6a 0xa9c29c41cf91e2 0x26640768a69029e)) (q (w 0x10c08140ed82c2 0x9f67f7885082c3 0xa3e3b881350e4d 0x1eea0a1c14306ad) (w 0x207a153c8d3025a 0x1a3c3f8433d98ee 0x3f3c6e943938032 0x3b646880ec8823))))) (q (q (q (q (w 0x369a147c447051d 0x227a20dc0ed029e 0x196c48344479552 0x193c417448b8caa) (w 0x23f2245c48b105a 0x23fa283c89f0bfa 0x305a29cc8a10bfa 0x157a2aecc971a92)) (q (w 0x64281801907fe 0x41600c810487ff 0x41a2afc0190ac1 0x6428141078032) (w 0x12ae00c84aa8a07 0x12a2256c0190959 0x6428244a98032 0x129e00c84a68a0b))) (q (q (w 0x1032205c0190815 0x64204440d8032 0x103e00c840e8813 0x289a2b0c0191281) (w 0x6458a45658032 0x15ae00c8bce8ad3 0x2e922c6c019164d 0x645fb45918032)) (q (w 0x173600c8bf88b97 0x3a2ecc0191841 0x646ec400f8032 0x179e00c8bb68bc7) (w 0x1b922f7c01917a1 0x645e646758032 0x1aae00c8ed28cef 0x2ca2358c01916bd)))) (q (q (q (w 0x6475146d98032 0x1b9600c87088dc7 0x3bea384c0191751 0x6479147258032) (w 0xf9600c83e48e7b 0x2d0a3cbc01919b9 0x647ee47f18032 0x21f600c8f2490ef)) (q (w 0x251a02dc01900b5 0x6450c48818032 0x229600c8a129113 0x2c2a454c019167d) (w 0x645ab48ad8032 0x20600c80809163 0x1832459c0191319 0x64333460d8032))) (q (q (w 0x6600c85628ccf 0x1e7a20dcad50835 0x2272287c75d0a1e 0x21c25545638a46) (w 0x158e1e685628ebb 0x1cc244ec395081d 0xe5425648bb8246 0x234606e8aa69187)) (q (w 0x12aa46cc3c90815 0xcc08248dd872a 0xe4e291839291c3 0x1582476c3d51381) (w 0x28ec6ef48ef8106 0x2f1c20648f3845e 0x241e1c78bd891f7 0x15822aec52f0ab9))))))) (q (q (q (q (q (q (w 0x134c37b49118086 0x1aa41ab44cf899e 0x247628f89b289a7 0x24a615b8e8d0f7d) (w 0xd4a497c02d0209 0x1582494c3891252 0x75c2c14931805a 0x24f6120821f1aca)) (q (w 0x15a24a0c13b123d 0x14742da45698792 0xa1c3254945884a 0x1b2a143c2b10976) (w 0x364710464b80fe 0x2536211855e928f 0x1ce23e80730ddd 0x1a624080690ddd))) (q (q (w 0x8c00681a903d1 0x40c108820f00d6 0xd5c1aa827b020a 0x16e416b8c02801b) (w 0x514088406b8336 0x199c2af41e981aa 0x9ee34e86a50d52 0x19fa16bcf4d1d1d)) (q (w 0x2e0c1594287850e 0xb6c25e82870776 0x10c00643bb89d2 0x1206260855e88fb) (w 0x41a333c5f90581 0x41a4aac3450086 0x17dc16049678186 0x263619b82c092fb)))) (q (q (q (w 0xe224ccc0431ca5 0x53408849a98636 0x27362fc898c9393 0xee61df83b91609) (w 0x34ca43ece6110f9 0x2b7c43249d18292 0x12b2503c4cb0992 0x32cc2104a1388c2)) (q (w 0x289e217840c9433 0x1df2517c10110c9 0x32a2519c8551ad2 0xe3c2564a3983b6) (w 0x295e2648dd2949f 0xb0252fc19d0b5d 0x148c4524a698d16 0x29ce1e6850494db))) (q (q (w 0xbe21eec3ef07b9 0x314440b43ef8186 0xa261448c2e94f3 0x250a542c2651635) (w 0x16dc7a74a878792 0x1d5c04388168b6f 0xb9e63f82e69527 0x1efa552c30f14a5)) (q (w 0x99417c4aa9934a 0x2afe76b886c956b 0x215c41f8a910f0d 0x2b062fd88cc9523) (w 0x2b1600b868d0581 0x23da56ec1251739 0x76c0a14adf9f5e 0x2ba67b7885095c3))))) (q (q (q (q (w 0x2bae220857d1225 0x103a579c1d71e2d 0xb02207c1070946 0x4e42da44a392f2) (w 0x2bde29b8f5c95eb 0x128257cc51911c9 0xc12250c3cd0bfa 0xa5410643058646)) (q (w 0x2bee35286a906ae 0x134a585c29709a5 0x62412d44d39476 0x8bc56e4189830a) (w 0x107c1ea8cc695bb 0xb0258ac957083a 0x17fc1604b1b8bfa 0x2c8e023841e963b))) (q (q (w 0x350a593c6831639 0x1bba594c327064a 0x1dd4037847b0042 0x40c00383e50bce) (w 0x23941d880c510d2 0x724535447b8b6a 0x40c621801f000e 0x1bda0e4c01710d2)) (q (w 0x38da2f3c4c3098a 0x3312377c9491d6e 0x1a1c34d45238a46 0x1adc040469b8622) (w 0x29ae4b882c08103 0x2152598c04919e5 0x118c2b8481d903a 0x12ac7a587aa9677)))) (q (q (q (w 0xafc4194b3f8a96 0x5f412d4b419096 0x1ae435e8b4382fe 0x47c3ca4b319662) (w 0x194c1604b4590ca 0x23040698846969b 0x2d5e7dc885696a7 0x2d6e507809b13c9)) (q (w 0x1d725afc65b1145 0xefc22c44cb8996 0x116632b86fe877f 0x228a3aec4c711c9) (w 0x24425648a38bfe 0x2dae34f820e96c7 0x10c5b582ef1361 0xbc61788b0285df))) (q (q (w 0x2c0e00b822f05dd 0x200a5b5c5f70815 0x1a8c23e4803857e 0x6bc4ac447d8d3e) (w 0x2bd20d7c1db0442 0xaf454e46a38a42 0x2bd608c8114953b 0x2f7a5b6c4c70abd)) (q (w 0xd140824b6f8792 0x2dce08286f4868b 0x21ca5bac2431bc5 0x2dcc4a58b838d6a) (w 0x261c03e80811aaa 0x13244dd4b73805a 0x2a9c3ed86b51a62 0x9c437f898700fa)))))) (q (q (q (q (q (w 0x33bc602810f170b 0x16c4dd4b7396e6 0x252c6944b8f8d7a 0x1ad421089bb0faa) (w 0xdcc03e87bf171e 0x1bd45b9898706ea 0x1c2c2f789ae971f 0x1fac35b86b31aaa)) (q (w 0x2dcc1558b8f12b2 0x116451686f8971f 0x261c13882ab171e 0x2e3e09f855e88b3) (w 0x16c21584c90f96 0x33bc60289871706 0x220a02dc4590f7e 0x16e4c3805b0d66))) (q (q (w 0xdcc02d842110d5 0x16e5b9898706ea 0x301411282ff1709 0xaac02d845919de) (w 0x202c160405b96e6 0x1eb40928b5688b3 0x12a2122c2450ec2 0x1bfa5abc8e51bce)) (q (w 0xe545094b738cb2 0x2e0e79882c09427 0x26b2197c32f119d 0x36ac3d64b8596e6) (w 0x280c49188ce9723 0x2e4e0ed85d49247 0x22025cac64f0581 0x244c16048818ca2)))) (q (q (q (w 0x2e9634988b6972f 0xe325d3c4611b15 0x1144224889510d6 0x2ea6762886a912b) (w 0x1f0a5d5c51f0e79 0x5e450b4baf8cc2 0x20025b9c49516e6 0x2eba0d8c1b114c6)) (q (w 0x23925b9c4f716e6 0x6746b2463f8c7e 0x2dce5b987c69767 0x2ed607d8c1f020d) (w 0x88a5dbccf90de9 0xcd46fe4bb9936a 0x2f047e5855e9783 0x22440a881191406))) (q (q (w 0xa44736814d02aa 0x2edc35d83350f96 0x280e19a87cb0dea 0x1ddc08c893b0ea1) (w 0x85c0aa8807028e 0x1f2c14880170ffa 0x367c1a08813066a 0x280c1a083350f96)) (q (w 0x2ab408b47518dea 0x1ff60408f308eef 0x1efc3fe87510f85 0x35523a8c7d5176e) (w 0xf3c3a880fb0102 0x107a3a8c75101f6 0x21a21f6c42107da 0x12420f46cf8d9e))))) (q (q (q (q (w 0x16e02d82b28ffb 0x6c2403c13d0abd 0x2c3a0d8caf103e2 0x24ee0ba817906ee) (w 0x30e2501c1791d11 0x9c415882b50362 0x238647087308363 0x34fa5dbc3c90d11)) (q (w 0x16c1574bc185fa 0x25c0a5811080b7 0x11ac58b42af81b6 0x26ba58bcd930892) (w 0x217a5e1c7eb0d06 0x3b725e3c8330d22 0x8bc7ce4bcd8102 0x95416f8366979f))) (q (q (w 0x1e8c08e873097a3 0x235208ec28f0efa 0x1abc3418867025a 0xea61fe83a8851f) (w 0x225231ec4d90c79 0x58c5e846af889a 0x1ae12b806a82c7 0x266212bc15f15ed)) (q (w 0x17dc51348958c0a 0x289e76b81729333 0x35fa57bcb510ea1 0x193c53b4b51802e) (w 0x23be09288ee94ef 0x2da24c9c3371325 0x268c6aa4b699dae 0x16fe2df87509347)))) (q (q (q (w 0x2a0a5e8c68d05e9 0xe1c0a74a838c06 0x29a632c8a68829f 0x12aa0e8c16d03a1) (w 0x197446e4bd78cb2 0xbbe00b82ee91bb 0x333a4bac9750ea1 0x5c39e4bdf8096)) (q (w 0x21f607d887c8e7b 0x2cfa039c36f00e5 0x3b5c20d436f892a 0x22b60ae88ac8837) (w 0x3242dc01710b5 0xcdc7a2400d8672 0xce600b847a866f 0x11ee22480470839))) (q (q (w 0x29da080c6630201 0x17e44c94a778d02 0x2a0e1a08a829327 0x21f20a7c383029d) (w 0x19641b7487d824e 0xeee04c83ba86df 0x20a259fc71d1359 0x10c3df4be59e1e)) (q (w 0x2fb67f08dd297d3 0x27f25fbcf0d11a9 0x29525fcc7eb0d1e 0x1a3c43f4a5581ae) (w 0x2a5c3cf4bfb90e2 0x2f765ee8d2c952f 0x77a5fec2271d75 0x194c4554c0182fe)))))))) (q (q (q (q (q (q (q (w 0x2a9c07589d29807 0x157c70748d191a2 0x303e3f38632981b 0xf3a1f8c3f1107d) (w 0x30466aa83cf8102 0x207a609ce270441 0x3d260bc75f0106 0xb2442541fb83f6)) (q (w 0x19541604c198eaa 0x1cc44a487489837 0x34c41c4c1f8e5e 0x29ca610c7a7111e) (w 0x75c6af4a7381a6 0x147c369885083af 0x308e430885510ce 0x26ca61ccdc7118d))) (q (q (w 0x20c69449b38256 0x17962f288f6987b 0x2192621cb770b25 0x2a5c3dd42a7854e) (w 0x2d065a08814989f 0x20ac43082bf1205 0xce6290833898a7 0x2c8262dc31118d9)) (q (w 0x2c8642a87570106 0x198c41e8fcf169d 0x1edc11d872698bf 0x10ac2064c618f46) (w 0x321628f88a098ef 0x323640d8d130eb5 0x32fe3db80431135 0x2d3a662cc5b10ad)))) (q (q (q (w 0xc6c4264cc78982 0x1ef218dca250ef6 0x3d2512c7ab0d0a 0x32144474cc981c6) (w 0x9261248b74990b 0x2dd644f860111e9 0x55e0ab802901ed 0x262e28a898b0a2d)) (q (w 0xb02666c02d1505 0x17d442e4ccf8cbe 0x26d44ac4cd390c2 0x24142fa88f699b3) (w 0x33766e284a899b7 0xbe418882651211 0x1a3441642f99c6e 0x1a34442482d902a))) (q (q (w 0x49c5ed4885906e 0x2f6e64588309213 0x322e47586871081 0x337e430842b10a1) (w 0x33c64458687106d 0x211a67bc0bd1f11 0x33c40bf4cfb8856 0x3ea4678817c9a03)) (q (w 0x340667881811a02 0x11c44c381790c6d 0x157c2138e8a9a07 0x79c0e84d0591ca) (w 0x341e17a829d0046 0x34563a682c90f75 0x167268ec6b90f6d 0x17cc4224d1f8b66))))) (q (q (q (q (w 0x36746aa4d2d908e 0x31c064877a9a67 0x2ed2063ce3b107a 0xc3c42840c98122) (w 0x73444c47818f02 0x1dfc08f884e9a97 0x215409487389a9f 0x358e7ad881e9aa3)) (q (w 0x21b44438bfb1699 0x47c3c84b4d9aaa 0x103c2824d698f6e 0x10c6aa868f079a) (w 0x2dae1e68b6a8d1f 0x35fe46981410e8d 0x76c1bc83750bb5 0x324c0e386c69b23))) (q (q (w 0x12ea0e3c2b90576 0x2bfa6cbc46d09ba 0xb026ccc383130e 0x1e1a14dc1cd0536) (w 0x12c65447878262 0x31141dc838c9b37 0x1a61d980689b3f 0x5d21d9c1c51505)) (q (w 0x261c6404da1909e 0x2b5e2d98ad69b4f 0x1eda65ac31f1969 0x36ae43087430252) (w 0x25a631d826512d1 0x169e2d386790935 0xf1665083c50719 0x3da33ccb6d10c9)))) (q (q (q (w 0x10b4403428d851a 0x328604087ca900f 0x8b611680330019 0x144a6d9c4830171) (w 0x11d6297857108ea 0x229a6dfc67b00b5 0x161445c88e3137a 0x1eaa2c2cee90b16)) (q (w 0x7fc22c458b9aa2 0x1db409287ba88b3 0x233c76388d4914f 0x273446748e3907e) (w 0x35460198748937b 0x20fa6d9c4891b65 0x1a143b74ba5974a 0x5e42ed4dc18ebe))) (q (q (w 0x372634089ae9b8f 0x37566808a030dfe 0x5e43e386911389 0x2644fd49c5936e) (w 0x1c524fdc0810236 0x37666508dd7823e 0x1a6a6f3cdd70f95 0x18464a485b50c22)) (q (w 0x329234dc13f1809 0x263266acc8119aa 0x2646764df984f6 0x382630c85a89bfb) (w 0x16a62d481bf1c05 0x7061e381c10b85 0x6ce0d981010345 0x27521e3c0971391)))))) (q (q (q (q (q (w 0x8ec42f49c98ce6 0x4f40014e0d8e82 0x1acc7c74e0f977a 0x37dc0bc89f69c23) (w 0x389614b8eae9c33 0x107a1c6c3ed0719 0x1acc4bd4e2b9cfe 0x38ce32f86f89c63)) (q (w 0x302271dc6b71f1d 0x169a604cd190096 0x3572257c9c9095e 0x1f6c3e589af0622) (w 0x9cc257870b0fd6 0x3844175865b0dfe 0x19844d68f8f1c66 0x27260bc8e3b0522))) (q (q (w 0x26bc3858ec70f95 0x224472088d49c77 0x384446787bf0d86 0x38cc13988b7119a) (w 0x272432d86ff05d6 0x19844d68f8f09c2 0x33a46864e438522 0x390c46a84290e76)) (q (w 0x13844398e11119e 0x272433089ad1f1e 0x15f425749c982f2 0x1bfc33089ad1392) (w 0x3e3c7198e110cb6 0xe8c68c838c895f 0x33a42148738871b 0x19842578abf1aba)))) (q (q (q (w 0x1c2c3f589af0622 0x1ad435b89bb0f96 0x3e3c2578abf017a 0x1bfc17582731c22) (w 0xa4433089ad0cb6 0x10a6607867e84e7 0x38b2139c17904e5 0xff40ce8d651a66)) (q (w 0x30443df867f8ea2 0xcd43e181791e62 0x24742a249c98f96 0x4640a481451412) (w 0x30443a88d57042e 0x19fe2c1867e8a8b 0x15463a8851f0aa1 0x1c8a48eca130dfd))) (q (q (w 0x26b428f855118ea 0x7a43e583331a42 0x330406a81110232 0x4440a489bb1822) (w 0x5266088cc101aa 0x33bc0f4ca171239 0x1aa40a4807d02f2 0x30446608d210ea2)) (q (w 0x246c183414989ee 0x15140a486f88aa3 0xe4c3a841499392 0x15160a98ea08727) (w 0xe4a15ac9a30569 0x285c3f586ff08c2 0x13dc0bc8cef1a8a 0x3044690875107fa))))) (q (q (q (q (w 0x1faa1c9c1490e2a 0x1be44d686ff174e 0x86c08b491b84be 0xc1c77b8a63055a) (w 0x6c42c08d451236 0x34843a883fd09ee 0x246c15a41b19822 0x268c0bc8aed1a8a)) (q (w 0x1d441fe84f70362 0x304469081491392 0x1f2c19a87c30726 0x13dc6d7863e8363) (w 0x7e44b68c1119d6 0x5c0d881490f96 0x1ae45e588468293 0x25b4675884b1b52))) (q (q (w 0x1d544e488430f96 0x6c400b8149107e 0x52441f86b51822 0x1f3a0a4c0170362) (w 0x25b403d8017106e 0x2cc3e581b10292 0x53435b887680f7 0xff410b811902a2)) (q (w 0x304403d80810ea2 0x6c60408d3c8293 0x16020a4c14900f6 0x9346fd8c13196a) (w 0x85a0fcc1db152a 0x36040408c1108d2 0x1ee03d80170292 0x5b40b884ef0fd1)))) (q (q (q (w 0x212c37188fc8293 0x21a40188eaa82e3 0x385a00bc017020a 0xb02018c1db1c4e) (w 0x3645ae42ad901a 0x3be07780c0866b 0x334434806f0a09 0x159c46c851680df)) (q (w 0x11a626a88068727 0x133a26ac28113bd 0x32f420f45678c96 0x10142af463f8446) (w 0x110e1cf84428c97 0x35923f4c43b1899 0x5fc0f048078096 0x23661178ef290ef))) (q (q (w 0x2d4248dc64f0bdd 0x196c160491d8322 0x27262f986aa92db 0x23ee01a88fb0fe1) (w 0x27ac52984fb0c4d 0x1a1c32a863b04ca 0x189e6b586fe89f7 0x13142ac83cb0811)) (q (w 0xf2e1ca88dd095a 0x83671b834f0419 0xd3e28d851d13d9 0x10fc1f680291975) (w 0x393c100829c87db 0x17fc455420184ca 0x14c4272810a853b 0x339c37f45338a66))))))) (q (q (q (q (q (q (w 0x150e2a186fe8ab3 0x23763a38035113d 0x1eec3a3812b11a5 0x285e041874e9413) (w 0x21aa31bc6370dfd 0x2b9e1b9837515ce 0x116c2b986210c6d 0x2bb62708b688c43)) (q (w 0x1faa5a8c0911359 0x15825b4c0310bde 0x246c4304ba78122 0xaa5e5c86710be) (w 0x2cc4031822103e6 0x1246dc844914a2 0x2d120f9c119023a 0x27ec4d686530d6a))) (q (q (w 0x28324fdc8090f46 0x27ee40489fb0d6a 0x17dc3df81f310a1 0x20220f9c8090bf2) (w 0x27ec1604b458d72 0x35545a2886103e6 0x3020f9c8670d0e 0x3060e085c3037e)) (q (w 0x20e20dfcde70de9 0x584450888f0406 0x1d9c341876e8383 0x2284341889893f7) (w 0x1cfc094885c968b 0x1e8c2a687bc981f 0x7ce0f988328a9b 0x1c8e39381250e45)))) (q (q (q (w 0x1c8c09d81290e99 0x1c9e1888a528e47 0x2752567c461159d 0x341a324cbf10c92) (w 0x27560d582650572 0x21aa27ac4f50fa9 0x1bfa609c7a50086 0x9bc37f447188e2)) (q (w 0x18c631886fe84df 0x1bfa317c62f0dfd 0x18d437f46338c66 0x15f62be86fe8c6b) (w 0x1bfa2c1c61d0b05 0x187413a462d8c5a 0x11de30e847684eb 0x1bfa236c46d0dfd))) (q (q (w 0x187423c446f88de 0x9c613886fe88f3 0x282a322c6450dfd 0x18742c04a0b8c3a) (w 0x2c3e58786fe8b03 0x1bfa580cb010dfd 0x2fc437f4b87970e 0x2fae30e8bea97e3)) (q (w 0x1bfa49bc9370dfd 0x243437f4aff95fe 0x1b7e30e86de921b 0x3422323c6470dfd) (w 0x18742844c758c3a 0x32ee6ac86fe8a13 0x1bfa4c0c9810dfd 0x37a437f464d8c9a))))) (q (q (q (q (w 0x259630e8964997b 0x1bfa4adc95b0dfd 0x338437f4ce79cd6 0x2bf657e86fe99c3) (w 0x1bfa563cac70dfd 0x3ad437f4b7b96f6 0x1c2638486fe9a0f 0x3b42641cc830dfd)) (q (w 0x187451f4d098c3a 0x2fce5f986fe947f 0xf02444c61d1111 0x187448043c18c3a) (w 0x343630e8faa9203 0x339268cce690dfd 0x18742d64ce58c3a 0x122e30e848a8b5b))) (q (q (w 0x1bfa076c0ed0dfd 0x254437f47938f26 0xfe61fc86fe92a3 0x1bfa085c10b0dfd) (w 0x1874223410d821a 0x2bc657886fe888f 0xa1a520c61d1481 0x18741dd42878c3a)) (q (w 0x34867c586fe8777 0x30ba144c61d0511 0x187449e4c2f8c3a 0x34ce6b786fe927b) (w 0x1bfa501ca030dfd 0x1874605493b9276 0x316630e8c589817 0x2c3269ec61d1dd1)))) (q (q (q (w 0x18744c54b0d8c3a 0x2e1630e8b849317 0x20b2681cd030dfd 0x187417c482d8c3a) (w 0x221630e888485f3 0x1bfa65accb50dfd 0x187433f43c5878a 0x161630e85848cff)) (q (w 0x11d2214c4290dfd 0x366437f44758c3a 0x35666cb86fe9aaf 0x1572606c61d1819) (w 0x14cc37f455d8c3a 0x187657586fe8a67 0x1cc2324c6490dfd 0x238c42b46ff9e5a))) (q (q (w 0x2bae32b82c091c7 0x22dc03d8f291121 0x1ec22e4d6b91aa 0x1ec46a42e185c2) (w 0xc222ec4eb116e 0x76c69f8179049a 0x339c1af44eb9b22 0x25c458682c086bf)) (q (w 0x362463a4d6f8916 0x11746b74d898102 0x13ac0408cf91b12 0x5340a881190d76) (w 0x16d46b5445d86be 0x3bb44918d891342 0xd7c2c1848b08ba 0x20408c814702a2)))))) (q (q (q (q (q (w 0x2ef21afc6bb09d6 0xc4dd87d508d2 0x26ac0888ea10fea 0x110460d435f86be) (w 0x1fd410b87c31786 0xd7c73e81550096 0xd7e35d84eb0102 0xd7a22ec4410581)) (q (w 0x148c4d7435f8d6e 0x1fac4fe8b350186 0xd7c67c87d509d6 0x60406a833106bf) (w 0x5d44c3830102fe 0x248e08789fe88d3 0x3d3c76b86190b4d 0x5e449182211952))) (q (q (w 0x169e675846906e6 0x169c17f896d0c6d 0x1fac3ea85fd17f2 0x5e406d8cf91a8a) (w 0x1f0c6a6846906ee 0x2c6a234c35f19d6 0x33e43ea835f1a9a 0x169e2388d8686bf)) (q (w 0x1fac30ccd911b4d 0x1f6a1afc46906be 0xc243f585a71aba 0xfe44dd870b0062) (w 0x16f435a86b3135e 0x3e3c0bc8cf90df2 0x11a41af865f0cb6 0x2c342d3435f9af6)))) (q (q (q (w 0xd7c67c86191dca 0x17f4422435f88d2 0x122c16043f99072 0x169e69e82c088d3) (w 0x23122dec6590fdd 0x1efa30cc8b7098e 0x2e7c45f49238bfe 0x2c6e07180f69357)) (q (w 0x2e7e41485f31055 0xb02530c02d14c1 0xc844dd4bf98cb2 0x10d42af4ca98f96) (w 0x35ae2948df29abb 0x169a6b7cbf91359 0x844a145a78cb2 0x91c02282228043))) (q (q (w 0x3bc2b842478332 0x17459d40ef88c6 0x5600a8c970052 0x3ba02ec6591589) (w 0x17c0328029036e 0x122c07640ef8026 0x14bc076446392f2 0x36262be80309677)) (q (w 0x107431f833b0c35 0x294a19dc0490896 0x2eb44d6461b8186 0x21926cbc02d0c7f) (w 0x4d40014d7f9afe 0x1dfc09887589b33 0x3f3c4724da9909e 0x60c0ea8d5e9b5f))))) (q (q (w 0x2a464f18a909abf 0x124405d81bd1ed1 0x12464a58872837b 0x37a64dd81210e29) (w 0x1eda6f9c26d1375 0x17e45af4dfb8cce 0x1e1e09f87869c2f 0x1d3c3c38e0110ad)) (w 0x38063468e168f0f 0x3a713c22f0f95 0xa1413a400f88c2 0x7ac30301ea)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1179664),(6,18278913346430690420807794767205490702),(7,6612357719400096767539256075337800),(10,4624946521289065194346043797512329),(11,963137300016918435932225585169),(12,136354878382177),(16,36876480659258539616886795),(21,111611974221965),(24,1080993118353318063),(38,932352336927637648),(44,114910240563337),(45,1121499123901980838),(46,63229301284923),(52,136128400686889749762659555718424179056646),(53,8892371075658583056529),(55,36875595138968064400547859),(56,282270278373146871828672757766),(57,2028471242300489109506482273075206),(61,8389353535),(64,1581239),(66,8855301930080044179488),(73,118477903405421912725274630),(89,12886327359),(91,1058470172011749578),(94,16108052674),(96,614090803631881119930512515220),(99,8043618172539943247899),(100,391843406231584782),(115,954867036932235413),(118,995415378846400626),(119,37887561937072619484293552398677450894),(120,37222805972214643538891600549358239889),(122,544750443698991235197847158899),(128,126456119107681),(129,279240771163602958),(130,279240771163570190),(131,279240221072211982),(132,702645114417717281),(133,571997215002210520882378014834),(134,107214867447922),(141,864778000343957537),(142,864778000343892001),(155,85771571437601),(161,58639359377382988258410528),(164,128648968003619),(167,1035949424760234190),(171,66498484090637877469454481),(173,4612194984015327404091),(174,16108011631),(176,2914864812663677116442),(177,869298093518168209),(180,35),(183,549504033443430435),(184,74962034730071763123617905),(185,1589415),(186,1589419),(187,102266998014131),(188,227),(189,549489738181656602),(190,1589417),(191,1589421),(192,1589429),(195,15772426434),(196,1080969475833340078),(197,8634058125027982229646),(198,107214464712872),(201,10847144907794660253702),(202,10847144912192706764806),(207,100067236446375),(208,7121285486749087408281),(209,126456052383911),(210,7121285482350571135129),(215,1058448728514699406),(216,12953534527),(217,1035919732711039073),(221,74962256293718159898493070),(222,547234787217611054777789235344),(223,105563720744993),(224,4422075381109698697152615653040154),(225,12282224726),(227,528136512374640449199211136474513553014818),(228,1193225992035504769351963476334033625973735442),(231,8855473083357954695207),(232,262473513392659557448776220682),(233,10994736881380184383498),(235,71032878224385271357874344),(238,102266259734699),(239,128654538801323),(240,128655344107691),(241,128655344124075),(244,307651485500312209997287619699710584545302),(246,4612235521357628448813),(247,1117010364996706320),(249,7084387480707046834209),(250,1080993118353580239),(252,8671005648673207345294),(253,544751652587908354480348020884),(256,302092128416821739677337133103),(257,37782289463144991374442527),(259,34760712756848120325087279),(262,20272958161727314379760647328518905882),(266,4169428084752130891790),(267,102816552321087),(278,2231312664359215134748017422491665),(280,4169446089253156413457),(286,2271877479334687806636249575604240),(290,1008911880251703329),(291,1040427732532715665),(292,1085466478256726191),(297,72845455256526777952116878),(299,8301958157414907936913),(302,1117021362663121002),(304,2028404386284037923462673126735878),(305,1080980472493310064),(307,11289920813158069854226),(308,4464404833901102759953),(309,842273747646120104),(310,79171347030047),(311,102816485367922),(312,102816619585650),(313,6457076563563996700704),(314,100067639189619),(315,9150548929847785488503),(317,299617459219596615550576746528),(318,72543150100180579761258528),(319,170161456621576387110593497139729249402946),(323,616564265231618840321659682931),(324,6936818046562150465651),(326,66497598520821549844570252),(327,8634085138373972074527),(333,20771662160490105824728043888191078447),(334,563014831788482607),(339,9150593972440189042721),(342,8855491093359089336382),(343,8080642281019677024401),(346,475425499119963077404219588671),(352,67078129041470),(357,4501487472134567878682),(360,1008911879848984609),(361,7084337941660029427745),(362,1080992568462647392),(363,1226679837741495613525919272475096149085470754),(368,119859653820479),(371,1116998272919207993),(375,304557128347483404903075020831),(376,4538191808547680157723),(377,20273039378020927273554197639621591080),(378,549472143847866394),(379,100615380738087),(380,36876480542149558088843290),(386,869297543829495962),(394,4169401060405050335257),(397,102265050898493),(400,83569393803297),(407,8855446079355061403737),(409,824246153520562329),(410,986394433817034909),(411,453131393155261185790444830734),(412,20272755416868205347821407340079603741),(413,596757828733772546724802691217),(414,1053962171786944566),(415,995364245246730300),(417,391843957598109727),(418,211686776753012750),(420,128658297176175),(423,117269494288334069109948482),(430,873803893511127196),(431,118210050777247),(433,131957167325354),(436,67),(437,12027736546106405347334),(438,2332724720236450689190755142156294),(439,65893172495472089247703110),(440,194621209395299),(445,1080990366620901488),(446,2434136767347830231678982132613144),(452,508942496047685664),(454,571993285735001815661434486886),(456,4353868498393367126038),(457,4442367671264627556832459066957838),(461,194621209362531),(466,117661570236615),(467,126457663258823),(468,131957099716687),(473,770172164820557838),(476,1058466323519627465),(477,75264487744112170787610739),(479,8855446081008154804368),(480,136354877857907),(481,1080969473349263407),(482,71032915325061543570718834),(483,968380033428308121),(485,1315893708070590905153562187441711967195283462),(487,12953305151),(488,481935193410887691),(489,1035941176207663182),(491,1058459725644292241),(494,121510666289355),(495,74960263297668294092652576),(496,128657491853515),(497,128657491869899),(498,4501442453181932240922),(502,62569475050789542951002254),(503,698125016411553834),(504,8265006138415116664865),(507,131957301846188),(508,1053955574985515066),(511,302090920856209824533436432410),(516,495439944778072134),(517,495439944778072078),(518,495439944778039310),(519,2231280483056645078669690939850766),(520,614074480144479855103802032160),(525,569521335145023207765188395208),(532,616567892599378012461369319538),(544,131957100494959),(545,1085494517682487497),(547,1117005965138223182),(551,8892357580805304238225),(553,1040432130981740587),(555,1080981022584717456),(556,8855473050373008637999),(558,8855491110951275380798),(561,9150580475938179825783),(562,8375371313497647243346),(563,12470512451469814947858),(564,9150404782770046746686),(566,118211795902578),(567,120410819158130),(568,120410953375858),(569,119861130461395),(570,557139214263188324893569794163),(571,119860996235379),(572,119861130453107),(573,1013423729169129617),(574,20438908871767922594345081297543888927),(576,119303521828896),(581,136351656632435),(582,981897980947685454),(583,1085474174569537681),(584,1008913531800895521),(585,73752592536779443454320793),(589,9150666051479267909830),(592,3948040130970779901969),(593,9150548930943941197886),(594,1053962166686457949),(595,396364601467912214),(596,531473140380483606),(597,531473140380385302),(598,531472590289027094),(599,8006603065755599036448),(603,594281949060922034215614799931),(604,118761685803158),(613,4464643538427195088921),(615,123314123386405014953541657),(617,294653608033182348305372545055),(618,8523229028602338467990),(619,100063813263414),(626,9187505488733838868674),(627,8412692696941886718105),(629,129205569806511),(631,481939042305957930),(632,1013429225385042039),(633,1117024664419237999),(634,113259361722383),(636,950310105017442335),(637,37783396492986988374745143),(639,4501419935184466886730),(640,74961665777174240484393022),(641,549489738181591066),(642,549489187821797402),(643,1117021364273741935),(644,121510196109427),(645,128657693171867),(647,963870386419859479),(657,4612167953620597448730),(665,5050891988524341946570840460206194),(668,128656685891695),(669,1053948977983373466),(670,6899915548466227757198),(673,37783138157505163148353567),(674,1013406134097363089),(675,544988886527975456),(676,436881601528569878),(677,517963990832963654),(678,7084387480700335816734),(679,968370137823649937),(680,463043378348817688168171225151),(681,1035933479626268736),(682,127008090284239),(684,1017933926738837618),(685,127005942538415),(686,571997215223593967763821142131),(687,53332220182560),(688,292751570045681678),(689,4612167953620597694493),(690,563014832325771326),(691,136129065463146919049809389030130734678022),(692,914299450007707730),(693,563016481593212990),(694,1013429223841546390),(695,65289927034748691030958154),(699,549916578125628597215060713394414268252194),(700,229),(701,436879402505281550),(702,129208120270962),(703,15705358563),(704,15436898419),(705,15705333875),(706,981902374430728293),(707,13282160193960348811304),(708,277331515939597768003812868140),(709,8043645194136902647841),(710,265729972281516054),(711,968376734893449369),(712,549499633517707319),(713,1035947773277429850),(716,16712032450),(717,35667554925223303713710118),(718,3837386685927263756335),(719,292188609947429303471884066854),(722,1035951071812313184),(723,981847948068053054),(724,9150666051479267647654),(726,8523413677836462268531),(730,53332488618016),(731,136905372786883),(734,4243233072146943696958),(735,4464575984432314523670),(736,1080992019110232232),(737,1117024664621220008),(741,8295777898883607280199393268129810),(742,836883134074858718549053702214),(748,563003285104230429),(752,927827290380312637),(753,563003285641371677),(754,126456052023415),(755,123314123386405015691821122),(756,1085496717980590253),(757,1080990368768385136),(758,131957302050988),(759,563014832191529022),(760,131957301805228),(771,122105640351707897185026094),(773,309521584070648515997811302488),(774,2474746159650508610282520186388512),(775,1035945572509343772),(776,37783101264017565820608544),(780,9150593986729276547159),(781,698121168188039223),(782,1080988718964031599),(784,97863179329587),(787,1058472919313989746),(789,8892344068353730928655),(790,124808731189362),(791,134155586912370),(792,134155586650226),(793,134154512908402),(794,1099002567986659442),(795,124258908258418),(798,1013429227600052344),(799,963800558974787598),(800,15704383567),(801,409860003831472150),(802,136905641074802),(803,1121520564580032626),(804,74962071826278524663537778),(805,4095614081911188881423),(806,1117016964482875506),(818,37783396511001936975593504),(819,549504033309048879),(820,2535603294399629561840217857720351),(826,63229100089406),(827,517974437468495934),(828,74960484802728311279583264),(830,131957033476281),(831,579425760936014692741844721727),(836,517972787932512298),(839,31904676791934508679775982937245474842),(845,6752224486338085789729),(848,37783396411907901363773471),(849,436899197003243549),(851,8265069192108837552161),(853,64878568890427),(855,1013426478417846350),(856,563014831990071358),(864,14351864145614343323654),(865,8523413693780991590574),(866,14499438098204019736582),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3732416490000810971946652512018458),(872,4612194978515822813201),(873,508960090381475872),(874,3187015),(875,3186983),(876,563014831788646462),(877,14647165200672710262850),(879,837770147146154099),(881,563014832191529019),(882,63229100089403),(883,15435948079),(885,3350835),(886,101),(887,3549773293393632533466952254095386),(888,8855419053355559501905),(889,122408351372412926619615298),(890,1294366),(891,15052993570294320398402),(892,1884262),(894,2068998919981883390543564107759622),(895,9150449851753615007760),(897,3187027),(900,53801811172330366824841242),(901,1966192),(905,136355549864130),(906,1277980),(907,544971292731129894),(908,297140974714950986839901093940),(909,1058459725644046478),(910,391843406298734618),(911,3579078213603831308302),(912,7895909108658951888924),(913,711652313672458273),(914,517972786858672175),(915,4612203968122623287322),(916,1117015865843179616),(917,819750799357239312),(923,100063678832697),(926,29319845736439718850330655),(930,1117021365884346474),(935,1245208),(936,639039),(942,544988887400505376),(945,7600923336367873310753),(949,6419876808651683659807),(954,414381198463688735),(955,932332544376094766),(960,7600923335263932358715),(961,79169199546393),(963,1008911880117485601),(965,8634085138376321482785),(969,8634067138824910782578),(971,292759816382890001),(973,3579024168757156331537),(974,100067236364351),(984,9150404751430206750752),(988,1117024664487125199),(991,1425454),(993,1490998),(995,1523770),(997,1572928),(998,396364600662482975),(999,13020627127),(1000,74961665921324610918760480),(1002,1687630),(1003,74961665921321318558793817),(1005,1785946),(1007,8634058129426230091926),(1008,3948067152569081397327),(1009,9150666051476985929887),(1011,102266997989527),(1012,1058469621383405766),(1013,1917034),(1015,531483586009358398),(1016,2914864804417272725521),(1018,2031736),(1020,98967590600828),(1021,1843264),(1022,936862535235526801),(1023,927847088032440384),(1024,98967590625448),(1025,5866753749203873701945),(1026,70730646931632093518160014),(1027,69823804974932690222702735),(1028,1008911880251736097),(1029,131956831797359),(1030,131957100232815),(1031,1080963977804906559),(1032,4169446081556575019022),(1038,8043645194137707954209),(1042,1053965471932342368),(1046,837769594504372278),(1050,118209849516191),(1053,9150593984536695742522),(1060,8486466157489234174016),(1069,571983612963129057768741756960),(1073,1035941176476033082),(1076,279240771163602966),(1079,64878568759355),(1082,1053945129088696474),(1083,128655881093291),(1084,8855364983771751915550),(1086,35666890756857258307739673),(1088,549505682576826430),(1090,107214866964595),(1092,9150665987699942211646),(1094,1117010369157455950),(1098,355825057190502431),(1102,4058747614811778531342),(1105,549504032906371119),(1106,4501523518525920698394),(1107,9150296712871999447073),(1108,4058720588815631785998),(1109,68727396483131),(1110,1080990366889361526),(1112,563003285641101341),(1113,136355549470817),(1114,1008923972597653593),(1117,7084198277837396107289),(1121,4353895519991332724758),(1128,986395533462945950),(1132,34156102363165156679475231),(1134,9150512881256066441231),(1136,475412498776554642663943692310),(1137,72543814183016161840848928),(1138,53332488683552),(1140,85772108046369),(1142,8523382168583667310797),(1143,292764214429425678),(1145,294663884419202946561789394975),(1149,4381532821854065399363366304342033),(1152,1117005965272440910),(1155,896275155826376783),(1156,3579060206901097914393),(1158,986407080079966322),(1159,8633940975902601445424),(1160,2914878323462559227926),(1161,131956832059503),(1162,1035906536960811024),(1163,1026942225639678146),(1164,113813010628689),(1165,4612231017211802509374),(1166,3948067134974747598862),(1167,292764765259038737),(1168,35667370426252419142180911),(1169,11677851755),(1170,29319808824925078294028319),(1171,614084152805618043778272600086),(1172,571986937804114269992246542368),(1173,878307482668359705),(1174,986403780672577695),(1175,644048833722179606),(1176,644050482989621270),(1177,4464643554372395474999),(1178,8264979067335235330075),(1179,1058473471284658290),(1180,544999334170386520),(1181,102816619520114),(1182,571992983282041853086264336499),(1183,436897547735801887),(1184,292764765258981393),(1185,4501523517975896342554),(1186,436899196936232992),(1187,8080516178031825715357),(1188,562985691509030944),(1189,105563720261665),(1190,114905475383328),(1191,74962256293719262832951494),(1192,990912328974811250),(1193,8523422700980246069390),(1194,355810211166109718),(1195,8412670175645416308881),(1196,1058448728514674830),(1197,846779546565165170),(1198,4464621008333423632416),(1199,8412692695292820635790),(1200,788217356233130129),(1201,1049458018310078580),(1202,16643956851),(1203,698092029183442958),(1204,309521584070639497802768932919),(1205,128657491705979),(1206,549502383840280631),(1207,136354878636151),(1208,131957100691567),(1209,409860003831472142),(1210,481935193411149850),(1211,136351656632407),(1212,136353804632183),(1213,136354878374007),(1214,549504033309188158),(1215,1008911880251637793),(1216,9150602976892477169778),(1217,121510666248348),(1218,1117012562409168989),(1219,1589427),(1220,1013397337400287374),(1221,986405979695562867),(1222,549504033107746863),(1223,539796867865449268948152836128),(1224,3357573164031870754841),(1225,508942495175229478),(1226,118211527385238),(1227,1013406134097330321),(1228,508950193299922958),(1229,563003285842771994),(1230,1053944579131490446),(1231,4612122903329330626591),(1232,123159933321309),(1233,58035339212007522172059711),(1234,1044962122311065775),(1235,968361891486441614),(1236,4612194960922563051549),(1237,1080992568060010586),(1238,1753174),(1239,124),(1240,292766965087731744),(1241,436899746691670033),(1242,96218475913294),(1243,14631256187),(1244,86322065391674),(1245,1835104),(1246,72543813867726804529717295),(1247,68917073748282960456048834),(1248,1040449725382910154),(1249,8412692696942356586638),(1250,113811937116283),(1251,68916852324294334302339214),(1252,64878770217019),(1253,123149664657433),(1254,549504033309073455),(1255,116561924391106),(1256,1013412731167154326),(1257,14765744323),(1258,166076904860040403977992385416869901115438),(1259,136353804157047),(1260,1117005969500332110),(1261,963875885588340800),(1262,117659959001207),(1263,1040432131183337622),(1264,9150593984536427307062),(1265,9150593972441799458873),(1266,1117015867252465760),(1267,869293696008290350),(1268,932341891634380959),(1269,563016481593065532),(1270,14315123807345938333762),(1271,1117010367815278650),(1272,1117010365936230430),(1273,1116992773750186014),(1274,1080977170870689822),(1275,1121528813870399654),(1276,1053955575388168256),(1277,128653062004760),(1278,102815008776282),(1279,14430003350),(1280,8855446081551400108064),(1281,12550856818),(1282,12886392895),(1283,864740062561566745),(1284,9150593953747551846433),(1285,1116998268691046464),(1286,1116998272918937664),(1287,1117015865104982112),(1288,968388282987126926),(1289,35667554893689309088047126),(1290,8486466153638326837385),(1291,83566574952471),(1292,1053962173465280654),(1293,1080992564033478686),(1294,1044962120432017583),(1295,1053962173397459034),(1296,1040432130981970062),(1297,1053955573106466846),(1298,119857371635742),(1299,14497276071),(1300,1053928081825734717),(1301,927847083804196911),(1302,15503745190),(1303,9150620994039630798912),(1304,8633787858466026315806),(1305,539799891323714469535376998460),(1306,100615582834774),(1307,8265123215508995563547),(1308,8671005645374336917646),(1309,35968457975834282608156703),(1310,4464404833902378016800),(1311,126458199466099),(1312,8634062632476034154611),(1313,72543814295617704243101838),(1314,1053965465556877359),(1315,1053965469784858720),(1316,7600567523956274872380),(1317,4612231018861204013112),(1318,8265123235304366096417),(1319,896281202871910422),(1320,13893132430),(1321,517946946456313882),(1322,986375740105891990),(1323,4169401057656271274009),(1324,1053968767246000158),(1325,563012083009683516),(1326,4612235521361185693788),(1327,1040455772025577647),(1328,113812741693455),(1329,102816753819802),(1330,33249407921889691792883726),(1331,299617156619161784526542594073),(1332,517974436394754110),(1333,8855491124145414914110),(1334,37783433386475137605541914),(1335,1116979576859156510),(1336,9150639008432972570679),(1337,36876185511350615042121759),(1338,72846193301955953345216706),(1339,563016481592983602),(1340,475423984568077760959764234271),(1341,562985691509096496),(1342,1116976274834137143),(1343,1035941176878686272),(1344,8892357580805304344770),(1345,463901001343385614),(1346,4243142982560129671199),(1347,7489927596308643373082),(1348,87421510336535),(1349,1058466322848465038),(1350,463901001410535438),(1351,544971292731113504),(1352,5030592236878516465540593997037600),(1353,7084369463005371957271),(1354,1058448728581857422),(1355,7084369466306188484638),(1356,1116999922856960055),(1357,36876591447815424003498039),(1358,4353724365611158724633),(1359,4464643520833666670617),(1360,14429806742),(1361,96218677321870),(1362,4243043903368260198426),(1363,14698438810),(1364,1044962122311065646),(1365,8855202846491604951089),(1366,113810124955694),(1367,1049405241550372920),(1368,6161892629037869097010),(1369,1080943079768596527),(1370,4501523500381562552346),(1371,1103448437078949944),(1372,9150666051477120147631),(1373,1013428127551529110),(1374,1040449725315760270),(1375,14497112150),(1376,1053965465556934752),(1377,7084252354570109820987),(1378,64878904459323),(1379,8412701704137785655410),(1380,1085485721589465289),(1381,118211594494102),(1382,8412728726839155589314),(1383,309521886523486868736846815319),(1384,120410617782426),(1385,1067421839351775324),(1386,8412728729038447247554),(1387,36574249303445074409349167),(1388,1013431422864801934),(1389,4280162589091381600311),(1390,4169256924873861881881),(1391,126458467934310),(1392,581890458266250487958012887072),(1393,1044962121573064870),(1394,932356186829086879),(1395,132506252238926),(1396,9150512907648506642489),(1397,549502383840616510),(1398,75264118786712700272099528),(1399,100617260679225),(1400,842273747041992818),(1401,1058442131310518414),(1402,87421241901089),(1403,436897546594680849),(1404,121502545149984),(1405,35967941457989171128123424),(1406,986407080079573106),(1407,124259109585010),(1408,1017933926604423282),(1409,304567404733485990960005644319),(1410,1058466322915647686),(1411,1013430326775750810),(1412,6715263390866586460175),(1413,4390617853758443618327),(1414,15704481907),(1415,1017928977057505394),(1416,37783433278374451018612767),(1417,113811198697502),(1418,571997215002192502084613578894),(1419,38884543823237938542435237913033195665),(1420,986391685037965471),(1421,544759510679549847462653173900),(1422,549504032906395695),(1423,109412682498185),(1424,4422040708513909840415085771882527),(1425,936862535235395729),(1426,2914864804417272758289),(1427,563014831788507183),(1428,6973711529761297465501),(1429,515043509127709532471063355532),(1430,1040449725517127830),(1431,4353683833214512390166),(1432,1013423728632406161),(1433,534850549165912247018506551433),(1434,102815008776220),(1435,824246153319227537),(1436,932332544308986001),(1437,8302030246898272804978),(1438,7896026206651471315096),(1439,963800558974787610),(1440,9150449853955188408377),(1441,1080970576083165358),(1442,128656685883470),(1443,123617277192009961460531234),(1444,1085494518957400233),(1445,4612194978517701885969),(1446,614088989689740365829577621614),(1447,563003285842886688),(1448,117651435413527),(1449,8855419042361449373723),(1450,4612235521360850067547),(1451,542264285204920222572702072854),(1452,945838393240854617),(1453,9150593954297777414240),(1454,869297544366366874),(1455,549502383840256055),(1456,4612167953620597465117),(1457,4353823459647710224415),(1458,9187577554574280941721),(1459,436884902009831455),(1460,594279530065661240729509175358),(1461,4169446095851635728398),(1462,544988887064903712),(1463,120402764980251),(1464,562985691509047338),(1465,65427049472058),(1466,1117019165250486383),(1467,4612194978517702271008),(1468,68917073739274662092333259),(1469,1121520564311597170),(1470,4612217503663067455550),(1471,3948013091778883608607),(1472,85222285762590),(1473,864758206584176687),(1474,14362271859),(1475,1117016966630621298),(1476,508950193568473105),(1477,3800470679781707800623),(1478,4169428084752130891850),(1479,436897547735801881),(1480,1008926173902381086),(1481,1062978719843836079),(1482,549505682711101502),(1483,8855473096552765898814),(1484,896278454763905098),(1485,1040450275608486038),(1486,292764215570333721),(1487,1080992565644091446),(1488,3578947591070816616470),(1489,7084391984856363180065),(1490,1008926175781675104),(1491,3210026233039958564878),(1492,13960241230),(1493,309514329630169992153807454239),(1494,391843406298734606),(1495,12214788183),(1496,936862535503831086),(1497,8523413693231168676015),(1498,247715023680618510),(1499,914293953456300074),(1500,792729752356110414),(1501,932333094467485742),(1502,118208171532312),(1503,1080993118353596618),(1504,7158187983745028841627),(1505,1917051),(1506,4501537040870077489214),(1507,1053947878404218944),(1508,102815948431406),(1509,72544183117861903179186238),(1510,136352462463135),(1511,72544183090809514660061227),(1512,517946946456272922),(1513,1080990362393010288),(1514,1013428124329910414),(1515,517962341498273814),(1516,481935193277063238),(1517,102266796204086),(1518,66499000149073489048109087),(1519,70730646931632093517963423),(1520,698105774689484831),(1521,544757697290793403921059741836),(1522,128655075270710),(1523,972895731106177177),(1524,95662813470735),(1525,8043753311868605218931),(1526,64683139718089551261589536),(1527,68916704736828746720600217),(1528,74962071826278524797993074),(1529,1058472919582482546),(1530,1040450275608436886),(1531,128657893843040),(1532,549502383840485438),(1533,128657491779707),(1534,96218407903247),(1535,309521886523473348041890078779),(1536,128655880994987),(1537,563016481257480251),(1538,100615985487896),(1539,127008761258150),(1540,571993890308614609263431770214),(1541,842273197286178931),(1542,554663031952743786333545431062),(1543,8486367044206531452959),(1544,1294399),(1545,927848736225615887),(1546,864776896872423488),(1547,8043600154838469697559),(1548,9150422813657874776121),(1549,549505682375163959),(1550,106115288473719),(1551,7084387473003217420304),(1552,8043708259925788049435),(1553,72543592885140970711547936),(1554,8412710713539151020189),(1555,64987511112390551941013536),(1556,8855364996965891448886),(1557,1121523315976560841),(1558,8412701696994047139994),(1559,6936818044912748806259),(1560,87971601760283),(1561,8265123232005697019962),(1562,8412701700842472407194),(1563,995364245313781820),(1564,1053962167894270027),(1565,725115278295760944),(1566,2914833287466285522969),(1567,932347937874485393),(1568,1044962122311327951),(1569,4665494005707749637782263225245728),(1570,1058466323519676623),(1571,1058470170803519662),(1572,1040445877025063113),(1573,463918595744325646),(1574,1058460275534569670),(1575,9150449851754554531870),(1576,3357699267022003896351),(1577,9150666030035837517881),(1578,103916332564659),(1579,4612231018861204144216),(1580,119861331779699),(1581,4611978784842451247129),(1582,517946396499173398),(1583,539798077787411095000730517536),(1584,8855301933380122583070),(1585,972895731106570441),(1586,9150553441145336553558),(1587,4353949547791886106646),(1588,4612235521360111607837),(1589,824246703410585742),(1590,292766964819157017),(1591,981890284366291008),(1592,932333094467453073),(1593,1117024664621359281),(1594,7121285485649173102707),(1595,4169459609948985540622),(1596,1053955574717079606),(1597,1117006520397512823),(1598,1013428126947156118),(1599,1116992773347090489),(1600,1058448728716075162),(1601,1058472919582457970),(1602,981897974974750798),(1603,8043645193034236928064),(1604,436896997979717657),(1605,12483256421),(1606,510086307918688286936800813088),(1607,123615100291544634567647238),(1608,4612230989720588820512),(1609,117269494144196338226946082),(1610,122407096840658888262115334),(1611,8412728729037172129949),(1612,122105197422654854925770786),(1613,102816485294234),(1614,123707272855606),(1615,986394433816969373),(1616,1499200),(1617,1085463728873414798),(1618,1058449279075868826),(1619,4611978784841914384401),(1620,123158188458017),(1621,68917073748282960992985282),(1622,1085463728604979342),(1623,1013412731167154318),(1624,936862535235526815),(1625,8634058125027915120782),(1626,869297544567799922),(1627,8670987648019868508330),(1628,7969961829223346978968),(1629,1117016964818419826),(1630,71032952232058840738758770),(1631,8855364983772758269967),(1632,1523775),(1633,8671010152272834715817),(1634,554655170651310261786093281305),(1635,977349845126438944),(1636,544759510679549847462653173908),(1637,67707852753721205614714937),(1638,644071375254183978),(1639,549499634591449143),(1640,2398355985748178763801),(1641,1080990367291924544),(1642,71031476294353117611524250),(1643,864795044317896860),(1644,8670811983991746445390),(1645,131956831387759),(1646,614085967227338111151822749718),(1647,8855365002463449587776),(1648,1017928976990388338),(1649,1008892086759727135),(1650,8486484176836486152307),(1651,16644595826),(1652,4612194960923368357905),(1653,14429905055),(1654,1040432681274695830),(1655,100615985487958),(1656,13087752315),(1657,13020553358),(1658,113812541137055),(1659,131954415976571),(1660,13892968607),(1661,8855274878243026100282),(1662,1040455772025569454),(1663,436884901674221593),(1664,1523835),(1665,120410953236594),(1666,1010196854678518973768973959200),(1667,1017933376915914866),(1668,136353804116083),(1669,102262299353139),(1670,12483256435),(1671,8338914727845095194738),(1672,986406528377864306),(1673,4169256924873861890073),(1674,9150296712868308394014),(1675,1040455773166624934),(1676,16644587634),(1677,1040449725315596462),(1678,123705662242846),(1679,36574175471421786570547247),(1680,8043744285425212391538),(1681,129207784546474),(1682,927828394320977935),(1683,9150566928848098377817),(1684,355810211233259542),(1685,65893541281724880130670624),(1686,1080992565912526906),(1687,62871706577752443885592712),(1688,517963990832963606),(1689,1058473471284396146),(1690,7600896314770914394139),(1691,981902378725728346),(1692,7600923336362504347663),(1693,986391134678106271),(1694,14630740083),(1695,106664440488106),(1696,13020561583),(1697,810744701695393960),(1698,8670987648019868377263),(1699,4169446099150908809230),(1700,68917073748281861346967709),(1701,8634004010904221769771),(1702,12885418039),(1703,878307490922766367),(1704,648586519216644111),(1705,4612194984015260295197),(1706,12886196287),(1707,15168348274),(1708,968391028141899890),(1709,65893541556477994853998625),(1710,508960090112991264),(1711,8486344547104082747565),(1712,132504036835392),(1713,8043618185727237677083),(1714,1040455773099507878),(1715,4612167956919938048026),(1716,8855148809891133005857),(1717,4612231017210728374301),(1718,833219261740056607),(1719,963837398185001022),(1720,1053944579802652841),(1721,127008760971335),(1722,121510666354899),(1723,842269349196808334),(1724,66498041368780108440174737),(1725,14429708342),(1726,6936818038314403881103),(1727,9150593972439249518625),(1728,106115355115578),(1729,85768417058849),(1730,96217938911248),(1731,1053962723422486682),(1732,8855495628299160641650),(1733,4243233078744013488178),(1734,1581152),(1735,986391685037899935),(1736,129205704024239),(1737,8412728724089973784721),(1738,1008906383766847551),(1739,963848939029921823),(1740,79169199546397),(1741,8486434619096563007647),(1742,118209916428351),(1743,71032804604064704868483266),(1744,12886302784),(1745,36876591447815424607707186),(1746,990912328639144093),(1747,1058452577610752154),(1748,878307490923741217),(1749,8855301933380123099169),(1750,1085496716705767622),(1751,74960263689502904633737248),(1752,1040455770481959054),(1753,7859263322892843270280),(1754,1040455772025569327),(1755,1058466322915647630),(1756,1013423729169260689),(1757,102265185591326),(1758,4169428079254035374094),(1759,1121524412870746278),(1760,119856968982552),(1761,1117015863091470423),(1762,1117015867252736089),(1763,15772237994),(1764,1007731),(1765,8486367051903113371681),(1766,1085481321395208337),(1767,1728679),(1768,71032804604059206840533146),(1769,508960090113040416),(1770,1499259),(1771,85766269313055),(1772,100615783194655),(1773,9150593986731289804832),(1774,563003285842821152),(1775,508942495779250208),(1776,436899747497443360),(1777,98968060395688),(1778,8670983144970063831185),(1779,105563585519647),(1780,123155771564063),(1781,71032804604059206437519502),(1782,810744151738220686),(1783,927820696397815889),(1784,1012665177679282912195445588002),(1785,123154966257695),(1786,119860794867915),(1787,98967590600871),(1788,2474753587291223978450729214271520),(1789,72541378897509072587055134),(1790,8523364137141049614489),(1791,515045623493308057539496787994),(1792,517976083514449967),(1793,9150666051479267508390),(1794,136355146326136),(1795,4169428079254035619857),(1796,1085494518957351078),(1797,107214665932886),(1798,8633940996796946661425),(1799,7932816107058651471905),(1800,16174211127),(1801,1053968769527701568),(1802,1058452577610760367),(1803,4501523530068645044271),(1804,9187564043223227007144),(1805,4612194978516896579613),(1806,1012654900665982928595003260938),(1807,4612194984015327404061),(1808,6899906535768945041562),(1809,614066016520066948023932354590),(1810,37783322480813119646203927),(1811,105560699969583),(1812,1040432681274720431),(1813,62871780463769990797197343),(1815,74962256293718161173700783),(1816,132506587676791),(1817,15436013623),(1818,8486430115490425069607),(1819,549472143847800858),(1820,128658296397871),(1821,1080969467644993568),(1822,74962256293718160435437736),(1823,481917598943272974),(1824,37783101309053013278023727),(1826,4464630033127280664598),(1827,100067236380735),(1828,3948017612972643278879),(1829,128655343706227),(1831,517946396499173414),(1833,4058639521273291726862),(1836,128658296504431),(1837,129207784317098),(1842,128656685785135),(1843,8486213926217247629345),(1848,1085463728873529489),(1849,1035951073422860384),(1851,4464648029931456340016),(1852,126457662636143),(1855,644064778452729887),(1857,16107036775),(1859,128655344099469),(1861,123315045737123898500644930),(1862,1040438178900009135),(1864,6862625694617493258272),(1865,11289920815357093109783),(1866,914281307998478367),(1867,1058466322915647503),(1868,8670956117324985655441),(1869,114363102445583),(1870,70730683775565250262589585),(1871,13020618809),(1872,788217906391629969),(1874,1053968769125048378),(1875,1053968767111782428),(1876,873804443132616861),(1877,117570471193471488694116358),(1878,1085468127255675049),(1879,562985691509096480),(1880,8412692695292820635663),(1881,995364245313847356),(1884,4612230989720387510304),(1886,792729753094307879),(1887,117570471175457090184601610),(1888,1053968771272532058),(1889,8043428996612623147089),(1890,13960339651),(1891,4612194960923368480800),(1892,833234654902837280),(1893,8486484127351483146333),(1894,4612231017210392879163),(1898,995357646566055968),(1899,14497276099),(1900,3357663238224448061471),(1902,1116999373102178463),(1903,127008023109826),(1906,15705260155),(1907,8043645160598039691296),(1909,564568668072129022462250311874),(1910,9150666051479267893455),(1911,8043600124601765904416),(1912,806213056735731741),(1919,981886981669904411),(1920,680086977596620831),(1922,67707889111213373116375054),(1923,6715173337014974275610),(1925,126457662529583),(1929,126458199982199),(1932,842269349196734606),(1933,594266230811238884687697133593),(1935,824254950418817166),(1936,58035154667961604838260762),(1939,72542264296171569928200206),(1941,131955220668463),(1944,12885418031),(1946,981863890114289680),(1952,1080990369439408224),(1955,1116992773615968284),(1956,65893541006984408381775886),(1957,8043744286519219970071),(1959,15571148995),(1960,436884901741330463),(1961,4612231007314721300512),(1962,20771215915288153484462613428554760226),(1964,72845418363038630533013646),(1967,66196547657538609962229900),(1968,9150666047630171045977),(1969,4464548950739385712671),(1970,1053965470590263392),(1971,131957099815024),(1973,131956026073200),(1975,9150512902143969075257),(1977,4169401059855294529565),(1978,1117019162029252638),(1983,864793391291850816),(1984,98967926169768),(1985,819742001586921502),(1986,126456051982451),(1987,6862891410292029530143),(1988,15704998011),(1990,1053955574985613390),(1991,16643973175),(1992,1117012566570098778),(1993,7600896314764337471503),(1996,9150593986187843231944),(1997,1053944579600900150),(1998,8855491099955487432747),(1999,136351656673399),(2000,128653464657950),(2006,1116994974384054330),(2008,1035947775424913498),(2010,16107036719),(2014,1117024661198004336),(2015,1035927980054863896),(2016,981886985562972214),(2018,711654513232846881),(2021,9150512885652569923662),(2022,9150566947541339070491),(2024,9150666051479267721384),(2026,85772108308513),(2029,927827291655610446),(2032,963853891463290969),(2033,106114751537264),(2034,126458199507063),(2035,1117012568717582426),(2038,1117024663345487984),(2042,869295894763380881),(2044,8670987648569691291822),(2048,106113476198430),(2052,1053944575707963435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a142c2d31375 0x148c3f542d38bee 0x2cd44fe89b5135e 0x169a181c0c30062) (w 0x18ec56d49b58882 0x60454c87c295b7 0x390e4ac85829c5b 0x1f2a6c1cd830f95)) (q (w 0xc4dd8e4d8282 0x39560bc8d649ca3 0x395e41284c70a0d 0x39763ea897d0e15) (w 0x26b272fc07d066d 0x261446949b5936a 0x25645568e54930b 0x6ee40381ba9cc3))) (q (q (w 0x1172320c6410fa9 0xf343ea445d8cb2 0x27f4403c9430fd6 0x1d9a731cb0d0186) (w 0x26b2734c7690be6 0x20410b824d08ba 0x13ac08980db1a7a 0x13ae731811688bb)) (q (w 0xd9667c836508b9 0x2840a683030225 0x2a5411184eb0b06 0x1aec67c8081135a) (w 0x160c0dd430386ca 0x350c35b8cc30332 0x2da20ddc31f0d76 0x279c0bc870b042e)))) (q (q (q (w 0x196418f81bb06b6 0x6ee35d8081135a 0xa26040828906cd 0x359410d82191afa) (w 0x374c3a8431f82f2 0xc0c0dd831e86b7 0x33e472a41bb99f2 0xc7e6c88e148607)) (q (w 0x26bc3ea86d90fd5 0x86c6c782e1063e 0x6744d686590432 0x34ec17089b4863f) (w 0x34fa1b2c6b30506 0x28cc433445d9b22 0x1c5409a8a3c8db3 0x1fd436c8d850f86))) (q (q (w 0x34ec170845d06ca 0xc7c1848b290506 0x67410d82191bee 0x6ec67c83030332) (w 0xc241a986d8826b 0xd4c432419985c2 0x4641708e2d0332 0xbf46e781131b0e)) (q (w 0xc241118a950442 0x36c66a4199864a 0x256210ccb0d1a7a 0x213c4fc828382e6) (w 0x33cc6c88e6285c3 0x35bc1aa82e085fb 0xc940cc82270432 0xbf408981190612))))) (q (q (q (q (w 0x66667c89ad140a 0x6bc58686410581 0x196467c81991bda 0x21920ccca05135a) (w 0x28145fc42199796 0x2c6450f42e1961a 0x1894311825f08c2 0x18ec2e38b0d0cb2)) (q (w 0x2c3434b85070a72 0xc0e28385390c76 0x196433786b91cad 0x29c4283863b0882) (w 0xb8429c83031052 0xa0e6c8828285c3 0xa0c4d68cf905c1 0xa843e141998332))) (q (q (w 0x13ac716807d031e 0xa0c50289ad0cb2 0x2c345028d6e85c3 0xb9a18fc2830607) (w 0x17f42f043259006 0xc9461d43659452 0xd9406a81170226 0x89c18f850713f2)) (q (w 0xa0c50282e10446 0x1fe42b587f485c3 0x66417086411b62 0x4d467c82830b06) (w 0x326a0ccc1bb140a 0x25640d78df705fa 0x1acc220428383b6 0x26b40cc82830606)))) (q (q (q (w 0x66609a81bb19f2 0x6640ce8e431765 0x6663df8cf9026a 0x6ee18d8ac310cd) (w 0x1efa141c7250f7d 0x34c52942e19726 0xc0e2718be685fb 0x183218fc52f1b49)) (q (w 0xa1a192c2bf098e 0xa1e04c82db09d2 0xd9606e852f13a5 0xb403e89671701) (w 0x13ae4a589ba88bb 0x1d4447087970005 0x1d3a2e3c08107fa 0x171c312c7231176))) (q (q (w 0x1f437a80990102 0x190656088ca8b8f 0x171c36cccf30f7d 0x15843e545c786ee) (w 0x1f431285c7005a 0x171e04c86f50102 0x11b438586570ccd 0x33cc4ab844b0f7e)) (q (w 0x37541fe8751083e 0x15e41bb8edf0df2 0x1f2c3a781251262 0x26437a808100fa) (w 0x189604f85c78b8e 0x1f5c24385c116c9 0x11244ab844b088a 0xb4001841f0952)))))) (q (q (q (q (q (w 0x1d443018105045a 0x5f4650845b07fa 0x5fc1b481690dda 0x1be432e83770302) (w 0x24bc679422d8af2 0x3ac2243c3fd0ea2 0x1efc11681050906 0x1d443128a35090e)) (q (w 0x1bd41bb807d07fa 0x26b2116c5790b8e 0x5e42d7448799ba 0x11d2116cdcf045a) (w 0x193420c84790a1a 0x26ec00186b50892 0x5e44c381811bce 0x8b408c812d0252))) (q (q (w 0x1bd404083771942 0x24bc210422d8b8e 0x11d603e83fd0ea2 0x12b22e0c12d10c1) (w 0x5fc4d6817d04ee 0xb6c3e742778302 0x116c1bb82770b8f 0x8b425a809f071e)) (q (w 0x22d4485409f80fa 0x9de33c8856845b 0x6ee0dd831b1065 0x219218dc1910685) (w 0x3cd42da4625924e 0x1aec4bf46798e76 0x22d604f80a29007 0x1f1a45dcb7d135d)))) (q (q (q (w 0x37cc37a48e18c86 0x147c2b485da924f 0x5e44dd87db135e 0x15a622d837702ea) (w 0x1d524acc6bb0179 0x371a4b3c7a1024e 0xddc2b483db02ea 0x18a463a8d0a8ad3)) (q (w 0x1be408285751296 0x1bd40ba87c31376 0x1f4016845d0fd6 0x3e14586845b06ee) (w 0x373c68b8421136b 0x160c04f83fd0ea2 0x22d425a856908e2 0x160c68b8a6a93cf))) (q (q (w 0x3e141fe8751161a 0x15a42c18dcf1a2e 0x281645a8471013e 0x2a0420f8df3125d) (w 0x1f41fe8751140a 0x22d423584b506ee 0x26d420f492f8af2 0xff43a8892f12ae)) (q (w 0x345c1bb846b096a 0x27c2b485831b9e 0x24be2bc88b508e2 0x9940e28c0b0f41) (w 0x1ecc51886290b9e 0x24bc3cf87b514b2 0x14346e78d171f0a 0x2c342c189e70792))))) (q (q (q (q (w 0x22d404f845b08e2 0x333c3d9492f8ad2 0x24bc772809f0f3e 0xff43a8856914b2) (w 0x279e1bb8ede936b 0x289a4dac8b5136a 0x2a6a502c8b50962 0x1fac37c87c70aea)) (q (w 0x289e0168420943f 0xe2c1f084751369 0x22d425884b517d6 0x259223ac569125e) (w 0x15d44a586230d6e 0x11d43f589bb0df2 0x3e144978ee508b6 0x160c45a8a051a2e))) (q (q (w 0x286223ac09f0ad2 0xff43a88105005a 0x12d403e8df3140b 0x22d44da8569125e) (w 0x12d403e8a049453 0x22d44da8569125e 0x255c25a841e940b 0x11d423683771452)) (q (w 0x1f1a23ac579116a 0x2ed40e680c3060a 0x1fac37c8de91506 0x11d40168c0109d6) (w 0x15a41bb807d0f7e 0x1f0c45a89e7136a 0x286223ac09f140a 0x24bc51484750092)))) (q (q (q (w 0x11d645a84b50ad2 0xc08281290ff5 0x1d4401680491626 0x15a623a807d07fa) (w 0x28643fdceeb083d 0x22d425a83770ad2 0x1fea2b4c57908ea 0x62a3fdc57906ee)) (q (w 0x62e3fd841f0876 0x73406188750f8d 0x1f0c37c8a83176a 0x3b7c3f586f5130e) (w 0x15a43df818b005a 0x12d404f837700fa 0x11d40c38475116a 0xddc679409f86ee))) (q (q (w 0x1be2025c09f0096 0x1c4c3df864d15ae 0x6043f581790fea 0xddc67c870b130e) (w 0x1ad435c8187013e 0x275a0c5c3770f86 0x1ad476e443b9292 0x27c0c5808106ee)) (q (w 0x11d6677809e8317 0x1df442b85d910cd 0x26ec2648b8e8ad3 0x27c0c58c051942) (w 0x22d621187fb88ea 0x18403281450055 0x11c20f841d163e 0x2d0c3fd84370006))))))) (q (q (q (q (q (q (w 0x26ec0bf817d0e16 0x62c1bb804b116a 0xae04f80950102 0x116c03e838f094d) (w 0x27c60284750992 0x2c8c4a080028097 0x2bbc67c87bf0096 0x30146508377130e)) (q (w 0x4fc4a6809f1b9e 0x27c6028ca10992 0x2d6c254404b88ea 0xac02586b31b86) (w 0x116c03e809508ea 0x26ea015c18b013e 0x1f4243404b8316 0xf82030c18b08b6))) (q (q (w 0xddc540843d08d6 0x247c00144758af2 0x11d46588b230f7e 0x27c7c78061096a) (w 0xac3e140618d66 0x1acc173406180c2 0x1863e5802b00c2 0x22ea23ac02b0141)) (q (w 0x1be43df865f0c06 0x1f6c76f8cf90f86 0x1841ed8475090f 0x27c1bb83fd0ea2) (w 0x1efa025c04b0056 0x2ef467c87c31a26 0x27c015870b0f96 0xf54239404b8096)))) (q (q (q (w 0x12c05040618716 0x21d450f404b8056 0x261c67c87c31f0a 0x11c42868b0d13ce) (w 0x27c015845b06ee 0x1f6c4b888ba8143 0xff43a889bb1dbe 0x1aec050818b06ee)) (q (w 0x1f0a050c04b08ea 0x1f0a253cedf1c66 0x28435b87fb9f1e 0x26ea025c04b0056) (w 0x11d402583db090e 0x27c1bb83fd0ea2 0x3482025c02b0316 0x11e40bf817d0302))) (q (q (w 0x12c04b837707b6 0x1841f040a1813e 0x28404f804b012e 0x11d635587c680c3) (w 0x1fac49181751a76 0x2841bb898719f2 0x26b403087c30cc2 0xac04f804b012e)) (q (w 0x1860158cfc8097 0xe3c25a84ad1359 0x2ebc050c45b00fa 0x11e601584b5135a) (w 0x11e4572817900c1 0x1f1a030c09f0096 0x176c18387eb123a 0x261c210802d021e))))) (q (q (q (q (w 0x1f0c1bb817502f2 0x1efc03086f90056 0x27c025847915ca 0x1f6c35889ae8097) (w 0x14143ed40619a76 0x43c21083c90a1a 0x43e04f845b0186 0x104c5328c470fd5)) (q (w 0x2840878113005a 0x46403089c50f8e 0xddc0ba8179130e 0x12c3e181910c06) (w 0x27c67c87bf0056 0x982087c3fd0ea2 0x72c0d584ad0732 0x2a0c54689ad03ce))) (q (q (w 0x107c591802d1c1e 0x1f1c05082a10546 0x180c0c8810f00c2 0x12c3e1845b00fa) (w 0x62c4dd89870056 0x1bb41bb817506d2 0x1d4404f8cf90f7e 0x293c67e404b87fa)) (q (w 0x1b0c4d6845b00fa 0x27c67c804b0df2 0x1be2025c02b02f2 0x198432f89ad0d86) (w 0x27c67c81790096 0x1faa015c02b0f86 0x257a025c6f90cea 0x1862bc84b309ba)))) (q (q (q (w 0x3b204fc02b18c5 0x343416040a188ee 0x19c431d822c821f 0x3bbc410418b8cda) (w 0x8b62bc84e68397 0x253a130c5791599 0x15e44af43998af2 0x11e62bc8bf08827)) (q (w 0x245a243c57909c9 0x15e461244b38af2 0x13962bc8bee896b 0x30d2273c57912a5) (w 0x15e44e3450d8af2 0x19d62bc89c28ce3 0x26fa43ac5791b25 0x15e454048b58af2))) (q (q (w 0x245e2bc8ac69177 0x29d248ec5791859 0x15e46e8492f8af2 0x253e2bc8b789283) (w 0x2b52085c5790215 0x15e46a449538af2 0x26d62bc8c9692bf 0x106a227c579089d)) (q (w 0x15e44ab441b8af2 0x26fe2bc8b1692af 0x37aa4e1c5791629 0x15e41e249c58af2) (w 0x271e2bc8d9e878b 0x1572299c5790a65 0x15e4324455d8af2 0x562bc80148c93)))))) (q (q (q (q (q (w 0x32aa077c57901dd 0xa0465d45798af2 0x230e22d88c293cf 0xfa405380690151) (w 0x29e243855480d3 0x24ba502c3111479 0xf6c2aa83a3188a 0x28a64c38558925f)) (q (w 0x3fe2518c5b1156d 0x13842aa4a338afa 0x29663f48260949f 0x29ae2be8d891a1d) (w 0x29d62aa84b31381 0x2a061ab8bfd0209 0xe8c2aa84d90825 0x36445878cfc8827))) (q (q (w 0xde41bb837317f6 0x170c1bf8172952b 0x1ae43138937036a 0xdcc0c346278d6a) (w 0x34408146278c4e 0x1fc70e49378076 0x7dc12d407f86d2 0x7fc0be825b9656)) (q (w 0x1ae40af8029070a 0x6245954a9b8702 0x1ae454d8be3030a 0xe2c1c281ff02be) (w 0xb34400415f8052 0x8a411586cc8313 0x2ade43a85709537 0x235409286bd10cd)))) (q (q (q (w 0x37428a4ac1824e 0x2b0e5ac8dd281bb 0x1f5437a8cf317d1 0x326c6f64ac7805a) (w 0x6be0ed81af1aee 0x11a2566cb950f75 0x60c0eb4ad59a7a 0x1ce03984a883af)) (q (w 0x1d5c39881230f45 0x24ac3ac41238e46 0x50439947238f4a 0x20620a0c873109e) (w 0x2b963d2892b975a 0xe3c1d187cd1359 0x2b0656087bc8f9b 0x15f46998a310c61))) (q (q (w 0xa8412f818f1786 0x2fd2518c655053e 0x2bbe4ff89cf078a 0x20ac4818a05108d) (w 0x12ea502c90510c2 0x27fc1e28aef08da 0x2bbc5508d2295df 0x8c75f4aa18afa)) (q (w 0x139a577c36902c2 0x2c564d68b1380fa 0x233a58bc20906ad 0x138c1168c4d129a) (w 0x26b45cd83a30982 0x1f404180910ed2 0x2c5c082882b1106 0x314c0ff898d101a))))) (q (q (q (q (w 0x1bf258bc459068e 0x131400e80cd0016 0x34c40828869095a 0x1bf61b484610cb2) (w 0x1f0c1a086d11025 0x51c3958d950e2a 0x203c723815102aa 0xd0635d80810f3a)) (q (w 0x6c41a0835f079d 0xd6c70d87208363 0xcbc57b43418ea2 0xd045f6435b8e86) (w 0x1aec3a889bb06b6 0x5540a681510232 0x2046608217028e 0x35520a3c1b11822))) (q (q (w 0x5360a38d4d1af6 0x19fa059c1470165 0x3554059819d1cc2 0x54666081471e62) (w 0x5441388e290f7d 0x20d466081471e62 0x1efa0a8c1471aaa 0x36c520415586be)) (q (w 0x51c6aa875107fa 0x118443841b19982 0x1fac4d18d871b16 0x21ec6c8825f04e2) (w 0xacc158837710da 0x5443a883fd0f9e 0x51c66080b3029a 0x1fac2cf8b0e829b)))) (q (q (q (w 0x1aa46e78cef0df2 0x51c6aa87510d5a 0x2cc640857f031e 0x5440a682ab1982) (w 0x11844ba887e842f 0x33bc3e78d45161e 0x36c4fe81791b9e 0x1d441fe82170186)) (q (w 0x35540a68cc10166 0x16fc37c4217828e 0x5443fa8cef180a 0x51c6aa814d00fa) (w 0x53610b8cc100b6 0x1f40bc81e913f9 0x5346ce87510d52 0x51c6aa8cc101b6))) (q (q (w 0x33041fe8e6282a3 0x35143a881471aaa 0x330406d83fd0b02 0x1d442ca81471aaa) (w 0x7a413882b483d3 0x1efc660814702a2 0x1be20a8c1471e62 0x1d441fe81791766)) (q (w 0x51c6aa814d1b3a 0x36744d681510166 0x5460a681471aaa 0x1f6a0f4c93b1981) (w 0xddc2ba8d8709de 0xff40ba87eb0df2 0x4d40e281510ea2 0x35540a68d9d1e62)))))))) (q (q (q (q (q (q (q (w 0x33040ed81d5028e 0x298c660413583d2 0x4d429e8151029a 0x4d6059814d1982) (w 0x36745538da70361 0x2bc40a38d55029a 0x2cc0a88cc1026a 0x1f6c03d89ae8167)) (q (w 0x15446aa407b8166 0x1ec15482a5028e 0x1efc0a88cc1029a 0x35343e181471e62) (w 0x2ce2de807b828e 0x27e409ac07b0581 0x5361a48134828f 0xa7a0a8c07b0d61))) (q (q (w 0x130455741b180f6 0x85e6598abc83d3 0x9c646786bd10c1 0x3bb214fc3a30935) (w 0x2182152c55509d2 0x180c09a42a98496 0x35a409082708563 0xbca138c7910f6e)) (q (w 0x1ec4d883530356 0xb0603d8888856b 0x3c9a156c07b0559 0x25c409a42f3997e) (w 0xd6e03d8cd08683 0x2e5a1e7c57511f1 0x1ec2c844ef80f6 0x2034313880a8a7b)))) (q (q (q (w 0xe3c2b98cfc8aa3 0x16460a28ea08aeb 0x12ea2cfc07b14cd 0x1ec51e45bd89c6) (w 0x19400a80628b7f 0x110200ac4491662 0x211a33fc9130c4e 0x9940d846a998b6)) (q (w 0x25c2356c65b108e 0x20aa14fc441053e 0x1ec43446b18a7a 0x24dc01784388da3) (w 0xd3c36d8ebf0e02 0xbe1b4807b0a36 0x83a108c07b0421 0x1ec109420f80f6))) (q (q (w 0xd5e03d83568427 0xd421aac07b06a9 0x1ec082435180f6 0x40e03d8102820b) (w 0xa82083c07b020d 0x1ec1a942a180f6 0xa8e03d82a286a7 0x2df221cc07b0ac9)) (q (w 0x1ec2b5456580f6 0x1b6e03d879a8ad7 0x2f12380c07b1741 0x1ec3f7472180f6) (w 0x61b480008e57 0x1b2a364c3690d91 0xda44f646cb86d2 0x1bde1b486f68ea3))))) (q (q (q (q (w 0x1b12360c3690d81 0xda42e546c586d2 0x1e6e03d8b248b97 0x1c6213fc36904fd) (w 0xda464a471986d2 0x1fbe03d8c908f3b 0x17ba407c369191d 0x1ec33b45ef80f6)) (q (w 0x16261b485888cef 0x3a2a379c3690de5 0xda475f481386d2 0x21a61b48eaa906b) (w 0x1c2392c07b0e49 0x1ec3f8407186d2 0x220603d88808fe3 0x50a306c07b0c19))) (q (q (w 0xda4006414380f6 0x222603d8a68801b 0x24a216bc07b05ad 0xda4267492980f6) (w 0x7261b481c8899f 0xdf2134c07b04d1 0xda42f3437d86d2 0x25d603d8ae08bcf)) (q (w 0x2c9a19cc3690671 0x1ec5d549a380f6 0x1b3e03d86ce9363 0x306a23ec36908f9) (w 0x1ec28049ed80f6 0x28f61b48d048a03 0x71a207c07b081d 0x1ec33341c780f6)))) (q (q (q (w 0xa6e03d829a8ccf 0xe4a00bc369002d 0x1ec037439380f6 0x70603d81c080df) (w 0x832531c07b1639 0x1ec4be420d80f6 0x58603d816092fb 0xd3a533c3691ea9)) (q (w 0xda42b3434f86d2 0x23ee03d88fa8acf 0x12a48dc07b1235 0x1ec6fd404b80f6) (w 0x11a603d846894d3 0x2baa192c07b0649 0x1ec22e4aaf80f6 0x43e03d810e88bb))) (q (q (w 0xa0a2d3c07b0b4d 0x1ec251428380f6 0x299603d8a648947 0x397210cc07b0431) (w 0xda40344ae180f6 0xda603d8a8080d3 0x25b249bc07b126d 0x1ec566496d80f6)) (q (w 0x2b3603d8ad49503 0x28c2548c07b1521 0x1ec5024a3180f6 0x2b5603d8aee940b) (w 0x2c5a22cc07b08b1 0x1ec37e4aeb80f6 0x1bf674982a080f7 0xa82577cd290f7d)))))) (q (q (q (q (q (w 0xdec41587bf039e 0x2bde274809c839f 0x2c5e4898d890881 0x31a19cc6930671) (w 0x2e8c4a540c781f6 0x1fc609587f09633 0x2aba050c0a11ae9 0x194c2654b1d8bf6)) (q (w 0x166e32b859a8997 0x167a509c6571425 0x17dc206459f8ca2 0x2b3e3298ace963f) (w 0x4d2192c6530649 0x2043f14b258c9e 0xce609083388fc7 0x1a3a0c5cd090315))) (q (q (w 0x38cc50f468f8bfa 0x2c9e2fe8134943f 0x2cb2594c03d0d95 0x4d2595c55518b2) (w 0xbb41074b318cb2 0x25fa176c10306aa 0x38e409a4b598d72 0x2d961e0813496b7)) (q (w 0x120c2448b331b65 0x2da60488c669667 0x2de650d8091173d 0x4d25bec6830269) (w 0x3e2409a4b81961a 0x2e4e4b687c2971f 0x20a441589c91029 0x2de0bc80b69393)))) (q (q (q (w 0x12aa5cacd010269 0x412201c1050806 0x11c42894b9780fa 0x2e8630281349737) (w 0x2aba5d1c9b70269 0x165c2064bab9a7a 0x30c081440d8422 0x19bc30f81b08b2f)) (q (w 0x30c380461f857e 0x2ece2fb8904975f 0x4d25e2c65d0269 0x39e409a4bcb9cb2) (w 0x2fa6016810297c7 0x15325f6c96f0269 0x23643df454d98c2 0x2fbe300813491b3))) (q (q (w 0x4d25f8c8630269 0x34f409a4bf59cca 0x2ff603e82a297f3 0x2c52600c4e71359) (w 0x2d4c3568b158e3a 0x7e00f81d08d5b 0x1a20e8c4410269 0x23942af800501a2)) (q (w 0x49c05486d10af6 0x2e843df40058106 0x2a61ed80b680d3 0x1d0a602ccf90e69) (w 0xb4460285f70d76 0x29609e80a50aae 0x1aec44180bd0751 0x1141108da10bee))))) (q (q (q (q (w 0xaa209ec0a5027e 0x4fc2fb813d049e 0x92c5dc413d814a 0x29409e87cb008a) (w 0x29609386f5027e 0x17e409ec6bb0e15 0x1f2c05282a98f7e 0x33e415440a5827e)) (q (w 0xdfc1b983988553 0x1a9434f8ae085a3 0xaa41d4c6bb0733 0xaa413686f48553) (w 0x9b4726800284db 0x2ad406185908553 0x20642db88370c92 0x7140ed819d06ee))) (q (q (w 0x39c46568cf31bda 0x1efc0228af3048e 0x1a7c38a87d50c0a 0x4e615487cb0272) (w 0xe62123c57d19c1 0x3ed43df41398272 0x34623a1c13919f2 0x5f470c87d70a96)) (q (w 0x360c7ac81810fb6 0x36dc1c783a3135a 0x29443a1844b1646 0xaa408c8139008e) (w 0x17043db41398aae 0x20cc09687a08b83 0x1ef409688668e87 0x2b860ed8cfc8faf)))) (q (q (q (w 0x5d2591c6610e55 0x45c3d24bb9821a 0xa8c1f7807d0122 0x99432d81c5031e) (w 0xdcc2d7411782ea 0x5d44428179022e 0x45e3e387c31772 0x5d408b821b1459)) (q (w 0x311c0f141178522 0x22165fe89fe87df 0x45c4d685af031e 0x5e432d826507de) (w 0x5d43e3837506e6 0x206452f83ee822f 0xdd41b98179022e 0x2fcc0ee411782ea))) (q (q (w 0x45c5dc8a5f03c6 0x5d41ba837302f2 0x7765738882822f 0x297c3df87251c15) (w 0x84a0f1c17906e6 0x1c8c1a24725831e 0x2cb4016807d146a 0x2041ba8377157a)) (q (w 0xd161b98a5f0f7e 0xd1460987251459 0x297c1414345935a 0x84a392c17906e6) (w 0x1c941a24bb99826 0x1fac49181e30dea 0x45c49d81c503b2 0x5d41b98a5f0f7e))))))) (q (q (q (q (q (q (w 0x18547a741d982f2 0x78c4c9870a83c7 0xd165d087d483c7 0x2043e581c503c5) (w 0x63c1ba85d30f7e 0xdcc52f81df0b5e 0x7660ec817502f2 0x37da0efc8891359)) (q (w 0x3d3c2d781d5036a 0xe4a0dac37319fa 0x78e02181d58856 0x18562f985fd03b9) (w 0x61435a86b90b85 0x15041bf81b51e9e 0x5e455389d301b2 0x45c0ec83810706))) (q (q (w 0x9bc31b454182ea 0x170c32d872a8b87 0x1fac10d8a510faa 0x2b840da8cfd0b5e) (w 0x5d41b9837702f2 0x1f6c0ec87c3022e 0x24472241178a82 0x3b5c271809c836b)) (q (w 0x4d22d7c9ff0a83 0x10e44d745c397f6 0x1efc32b86030e4b 0x4d2570c1170df2) (w 0xecc3e14bf39baa 0x5d41ba83ef1276 0x45c37c8ae102f2 0x24b42e143b38f7e)))) (q (q (q (w 0x180c1bb83b31826 0x24ec3e1865f0f7e 0x5e40ba837507de 0xff408b86f915c2) (w 0x44c17f86368767 0xb460984f502a6 0xdd41f783fd06ee 0x5d43df8ae102f2)) (q (w 0xfbc49d87c31506 0x1efc570817906ea 0x7140ba81170df2 0x6443018bb88b87) (w 0x2ee61fe87bf0f86 0x97c17f8a890545 0x1a1434a86390c6a 0x2a0c01689af0a3e))) (q (q (w 0x26ec5dc892d0fb6 0xecc2e985dd0b86 0x64432f8377038a 0xdd41f7893b0f86) (w 0x1be4570817902ea 0x29421d9c7bf022e 0x24ec3e181c5199a 0x2b840bc837507de)) (q (w 0x21ac3df81170df2 0x213a1d9c1750766 0x37cc09483ef8d7a 0x5d439989730b87) (w 0x2afc33988868c6b 0xddc32e86510c5e 0x26ec6f985b48c5f 0x145c4e983650a32))))) (q (q (q (q (w 0xdd41bb863510e2 0x1240168cf50dea 0x1f1c1d9817514a2 0x2a0e2e187328d2b) (w 0x2b9403e89ff1359 0x24ec54186f5020a 0x108c01680490d2a 0x33d437a8ba914a2)) (q (w 0x1a561d9817510d6 0x1bd408180c3154d 0x1ccc67a86f50b86 0x5d41d9886b0092) (w 0x364458e87ea8b87 0x170c3ed8635106e 0x33d437a89af0d02 0x12408b86f90d2a))) (q (q (w 0x10841d9817510d6 0x5d4435837506e6 0xdd41b9886b144e 0x18045d545c382ea) (w 0x26b457688868c6b 0xddc1bf865d0ca2 0x353a1bfc1350df2 0x195c31746958d7a)) (q (w 0x36445e1462f82f2 0x2fba1d9c3b302ea 0x45c2e186f90c5e 0xece1d9811782ea) (w 0x2a9a49dc62f0df1 0x33c408b436586ca 0x227208bc1750766 0x5cc68b43b38c02)))) (q (q (q (w 0x223c2fb88c0913b 0x39e43008eca9507 0x2ecc6424a89990a 0x33b2570ca830a3e) (w 0x2ba41ab44d589aa 0x99454f4ae590a2 0x151c41a834e953f 0x147c3fb88eb126e)) (q (w 0x101441a810495db 0x13344a285b50ea2 0x2eac44b475189a2 0x102c1f385b4906b) (w 0xfc1b643e7884a 0x334368436d8206 0x2c762ad87be928b 0x8bc0064bb39932))) (q (q (w 0x2fee3df80431773 0x2ff642a80d31065 0x1b44081802f06d9 0xebc360834e805f) (w 0x13f4204840b0016 0x24a1b6c937019a 0x25cc321803f0d8a 0x10ac0174093926e)) (q (w 0x8f2017c425084e 0x1c5c185830d034e 0x1efa204c5bf151e 0x63c108442782c2) (w 0x301655788ca89fb 0x1e82608c077139d 0x29409a4c1b9f0e 0xcd2612c7c31f1e)))))) (q (q (q (q (q (w 0x30946dd8a25130e 0x20409387a51f8a 0x30b66dd8134824f 0x30d64d7851f0fb5) (w 0x3442612c0811849 0x339c38a80811d52 0x1a1475487849877 0x30944d789b719ce)) (q (w 0x49e09381331876 0x3724099c9ed0fe9 0x49c05280810f86 0x49e0c882a0814b) (w 0x43a052c6b70149 0x196c3334c258cb6 0x18e631c86969877 0x1a5e0408e010f85))) (q (q (w 0x1efa622c5f913d9 0x2943a74c478cce 0xa2c1408632814b 0xa2e32d8bf88503) (w 0x2944dd4c598f86 0x212c2b5884c814b 0x2a9e553898698b7 0xe0424a863d157d)) (q (w 0x29635e80a48703 0x180c4488ae31195 0x3b9409a4ae38c0a 0x318e36286fa98c3) (w 0x21fa633cf2b0269 0x6442ed8ce70b36 0x17e42d5887b0b66 0x31cc44187bf033e)))) (q (q (q (w 0xca41b382590496 0xdcc1bc8081031a 0x13a4443811706ea 0x125455f80ad1fea) (w 0x34c5e840ad93fe 0x2344086826510e2 0x58c0d28309106e 0x2043d280ad04aa)) (q (w 0x58e63387be815b 0x1f0c05280ad02f9 0x1fe20c6c1190102 0xd9c07b82dd004e) (w 0xca419587f8834b 0x95407181a484ab 0x69608c80a5031a 0x6943ed851f1375))) (q (q (w 0x22b20d2c5190d7a 0x2bc033844f0b52 0x2e2033c0f900ee 0x15c072822d08ba) (w 0x343c68680670052 0x5fc0bc8c1d1bee 0xd9c16e82e30102 0x1efc34b813c80af)) (q (w 0x20046fb8d0f043a 0xb7404081790f8e 0x2b402b817f014a 0x14640c680810f86) (w 0x29408c8367034a 0x19410f805280af 0x273c25e83b7073a 0x2bc05588011bee))))) (q (q (q (q (w 0xa401380770162 0xb7402b80f71af2 0x1f0c05280ad06ce 0x14640c681190102) (w 0x99453b87f4804f 0x144a029c45b0d6e 0x1f1c68780530c36 0x9c184825502f2)) (q (w 0x2043e18519034a 0x27ac3fa4027831a 0x9540bc8d0f0d6e 0x9c0c680810612) (w 0x1fac7fc834480a7 0x1efc3e38179053a 0x343c6868d430ff2 0x6340408179183a))) (q (q (w 0x464029836705ba 0x294056817f014a 0x14e08c80810f86 0x332425d848501e1) (w 0x2d42598d2e80af 0x15e6648057045a 0x12ec23b81790c99 0xb8c02b80770162)) (q (w 0x2041b382dd02ee 0x30746a18c4680af 0x1aec0bf89b70e16 0x294056836705ba) (w 0x63408c80810f86 0xbf4384406780a6 0x315412a87c701a6 0x19c18486f50fb6)))) (q (q (q (w 0x2043e1802700a6 0xa2465d4027831a 0x5fc0bc88011bc6 0x68435b832305ba) (w 0x1f0c05280ad004e 0x9e0c681190102 0x1fd43fc86851889 0x2043e18fe30fb6)) (q (w 0xcd412587bf04a2 0x1f0c05681811bc6 0x9440c681190102 0x14e05286b7004e) (w 0x2043e18e011a1d 0x18da033c1790f8e 0x5e43fc851f09f2 0x19c3ed86971bc6))) (q (q (w 0x1f1c7f186f51376 0x1af405680530302 0x46404087c3014a 0x92c3df8251031a) (w 0x4844dd4027804e 0x1af401387150dea 0x14e2fc8ac4804f 0x1552033c1330f85)) (q (w 0x1e92030c4e700c2 0x9c49340779be6 0xaa457140278d7a 0x2ae3df819f026a) (w 0x273a056c9ed0f85 0x4ac3de40af8742 0x1932058c8d50e92 0x1adc05ac179130e))))))))) (q (q (q (q (q (q (q (q (w 0x294013809713fe 0x2e44ff81808173 0x2e60528027012e 0x196c35e8dc90155) (w 0xb7c05c80810f86 0x2ae35d867d014a 0x27fc055817f1a85 0x29416f8027012e)) (q (w 0x380c50f40ab86c2 0x45c0b980bd0602 0x39622d827502f2 0x2ac4b0804702c5) (w 0xb7c1ac80e50976 0x1adc35d8dc9134e 0x1f0c32d809713fe 0x29401380b90102))) (q (q (w 0x24e437c40ab8232 0x1fd43858e030c76 0x1aec0bc89af02e6 0x3c604b89ff0d6e) (w 0x2ec072848901cd 0x5f407884c117ce 0x1aec6e483c70156 0x1f0c04b89ff0d6e)) (q (w 0x29401380b90102 0x25c4ff81810232 0xfea013c0a5004e 0x1cea052c417082a) (w 0x38cc09a40ab9e6a 0x39628481108173 0x1df2073cf851701 0x3c60848731025e)))) (q (q (q (w 0x95a07bc99d0f7d 0x232a07cc029051a 0x1d0c41f41099b96 0x8940db8f808243) (w 0x356c5d2412f8446 0x5de01384ea82c7 0x26fa0c6c7d711a9 0x113422a8365017a)) (q (w 0xc3a784e30ae2 0x1f2c37a8129024a 0x5dc29780270232 0x1f2a0cfc027037e) (w 0x1d3c58387150262 0x9c08c8111012e 0x1f0c5528d0e8343 0x1f2c3e381790e2a))) (q (q (w 0x68406180d719d6 0x2a943e141a1804e 0x33ac3e587c70e2a 0x11c401380c301ae) (w 0x2ef408841a58342 0x1f2c08c87150262 0x1e40fd4131804e 0x25c52a41b78a5e)) (q (w 0x6940988181036e 0x9c0d0837708d6 0x2ef452a41318232 0x26ec3e5813f0e9e) (w 0x6860cf8131004e 0x6840d2cd831375 0x67e0cf8131004e 0x15520d0c0d70349))))) (q (q (q (q (w 0xc843e541a58982 0x7ee0138097036f 0x35643df865b0689 0x7ec67587c312c2) (w 0x8764dd8027036e 0x11c08a81fb1375 0x2bd210ec119043a 0x6a111c1fb008e)) (q (w 0x6e02f80630372 0x1faa02fc027036d 0xc4471b8aa1039a 0x13a425e89af074e) (w 0x181401387cb00ce 0x33ac4b087bf0faa 0xc444d74063870a 0x33ac3e1806314a6))) (q (q (w 0x88c3e380270f96 0x7ec02f81191862 0x273c1d080b880bf 0x1efc30289ff09ca) (w 0x1f2c3ea832112c2 0x88c67587c3004e 0x26ec02f821d03f6 0x17c0138e5080bf)) (q (w 0xe7459989ce80bf 0x25c08c84e50976 0x4ec3a74063845a 0xddc42787330606) (w 0x3c43a74067804e 0x14fc242830301e3 0x9c3e541b7804e 0xc0c03180a08373)))) (q (q (q (w 0x14d40dc87830e9e 0x4641308571036e 0x1d3c3c187ca80c7 0x46429b857109c6) (w 0x9c07840a1804e 0x25c070811081e3 0x18a078c11901e2 0x18e03380f10142)) (q (w 0x16405f86b505c9 0x1d3c5de84e317aa 0xc0c0817d0276 0x19c0138ceb0f96) (w 0x17c0cf80630232 0x33ac0c082e480b3 0x12246d980bb0026 0x1ad4013887517ce))) (q (q (w 0x25c27184b90232 0x3b407283028027 0x138c00985711672 0x1f1a009c119012e) (w 0x1f2c4d787f51d9a 0x15c435a851901da 0x1efa031c0270232 0x18141cc80679ce2)) (q (w 0x3382050c7d5022e 0x5e44d780a10ad6 0x138404d87f50962 0x15b40af80e0817f) (w 0x9c07689ff04c2 0x18c05f89970f7e 0x15ac4d740bf8026 0x138405f87f50142)))))) (q (q (q (q (q (w 0xfcc00d406380c6 0xdd408c84df04c2 0x61c2858ad88037 0x11ec1ba801b0ae2) (w 0x4c08c8063008e 0x1fac7c785ee8037 0x1f0c1fb85d70d6a 0x45c0bf89af0e16)) (q (w 0x3b5c22a8ceb02f2 0x17dc67580ac80c7 0x136431e86af04c6 0x11342288df500c6) (w 0x67c00d844908aa 0x242a00dc05900be 0x1ad4632405982e2 0x3b5a02fc027092a))) (q (q (w 0x9c02f872309c6 0x21d40bc8d5680bf 0x18e00d805f0b5e 0xe6400d805f1725) (w 0x1f2a02fc45500c6 0x18e37a80030252 0x11dc5ec86270e81 0x31f425d838f074e)) (q (w 0x265422b84e30846 0xb40e28aaa817f 0xc445da8e3706a2 0x1f435a86ff0e92) (w 0x4a439780d3017e 0x48c35c819f0b16 0x9c00d805f0ec6 0x313c2a640bf8522)))) (q (q (q (w 0x17c35c80bf0d6a 0x2fe14880270036 0x1f44cc838f18f9 0x2ff43988035176a) (w 0x36ac0cf80bf0f46 0x17c3b181230d72 0x1d0205fc0270036 0x2f64070c6f50252)) (q (w 0xe9c23b86271942 0x265425e84bb071e 0x115c05f87c30132 0x162c3b184e30d72) (w 0x67c013805f0246 0x6c0bb84230036 0x2fe2fa856480bf 0x195c3e180991ab1))) (q (q (w 0x2fc0c640e58cbe 0x4240728a4d0b82 0x2fe01382450aaa 0x2fc46785f50269) (w 0x8b42aa810901ca 0x124421f844b12ae 0x67c013824512fe 0x18a05fc05f0036)) (q (w 0x9c02f80bf0892 0x27c55d405f8036 0x2afc05fc9b5013f 0x25fc08e84e30ae2) (w 0x9c08c84950246 0x3c66eb81f281cb 0x15c404f86f5136a 0x6c02f80270232))))) (q (q (q (q (w 0x4766e687be813f 0x13aa0afc0490f7d 0x3b14013801b013e 0x138c275409f80be) (w 0x9c00d809f02e3 0x6140c1832c813f 0xfb458d804904b6 0x60e1c285370052)) (q (w 0x60c13080bf0ae1 0x914391811b0d72 0x9c08c80e5013e 0x27e02f801b033e) (w 0x1e205fc8a710c9 0xa407180f301f2 0x3b42b884d904c2 0x46402f819f16ca))) (q (q (w 0x48c08d86b91226 0x6c04f82450e46 0xf745df4079804e 0x26745a140e38ae2) (w 0x39607780650346 0x2ed43ed80d30f8d 0x38c072802d0dea 0x1f404c87c300c6)) (q (w 0x260c5f583bd19ca 0x1ae420d814f157e 0x46424a84e30ae2 0x17c00d819f004e) (w 0x38e2c08079013e 0x38c35386350211 0x67c00d809f004e 0xa9c3288bee81c7)))) (q (q (q (w 0x27c35380270212 0x15c2072c0270036 0x38c07680e509c6 0x67c08c809f00f2) (w 0x1ad4275407980be 0x1e603c80270036 0x3b42ae80f10de9 0x67c01381190ae2)) (q (w 0x2afc2aa805f0036 0x4d204fc079092a 0x93c3df40e39416 0x9c04f84ea81cb) (w 0x6c01381710036 0xfec0fe85ec81df 0xe642b5862707c6 0xa435c81831636))) (q (q (w 0x98456080bf12be 0x48c3a786b5013e 0x3bc12287230236 0x67c00d805f00f2) (w 0x26da00dc0270232 0x1c8c68680299a06 0x26da02fc01b004e 0x17c00d80798262)) (q (w 0xfc434389ae80bf 0x17e00d802700be 0x26dc01381a1122d 0x343402f80970036) (w 0x1e600d80790036 0x6c24a8abf0051 0x3434275805f09c6 0x6e013801b00f2))))))) (q (q (q (q (q (q (w 0x5dc2718ed70301 0x193448d87ea8053 0x1ae40c387f50e16 0x5e44c389af0d6a) (w 0x5dc2718495157e 0x4943e540298052 0x9c014874f0dea 0x1bfc0948c4e8053)) (q (w 0x4ec5ea874e80bf 0x1f2c1af800300a2 0x1e6013801b0052 0xa400d82af0025) (w 0x5cc35a8e028027 0xe0204fc17902fa 0x1be404f80ef93da 0xd7c3df822f151a))) (q (q (w 0x32bc0168d7b0e16 0x9c3e5801311d2 0x2e6a078c0290036 0x1a146e487db1676) (w 0x23a406a89af01e2 0x3cac3e580790026 0xa41af87bf004e 0x2ef203cc6b90036)) (q (w 0x1f2c4e88c3f0f06 0x9c00d802900f2 0x1c540098d9880f3 0x9c3e5807911d2) (w 0x26ec58c81108027 0x9c08c8787012e 0x1e6009801b0052 0x4c03c858f1951)))) (q (q (q (w 0x4e013801b0052 0x1c2a00dcaa71a75 0x4c36981351c22 0x2843ea8ceb0f86) (w 0x1f6c3428c35187e 0x45c4d780d50036 0x3e3c455401b9376 0x26bc67587c30d6e)) (q (w 0x33e436140278f8e 0x1aec01380a102ba 0xa82013c17919d6 0x1f45de8191057a) (w 0x1efc08a8e330df2 0x1f0c67c80470d86 0x343c4db402982f2 0x26ba03cc1791a1a))) (q (q (w 0x3844385822f1292 0x4d43e387c30026 0x1f2c01480a10f7e 0x33ac0a28079004e) (w 0xa841138ebc8053 0x45415e8cff00fa 0x153c02282730e9e 0x45c01387cb0052)) (q (w 0x4c4dd87c30f8e 0x6e00d8ceb028a 0x12fa013c5f91771 0x4d2014c4bd0cea) (w 0x39fc03040799786 0x2600482a2812f 0x1c02050c0c316ad 0x2c344b640f18106))))) (q (q (q (q (w 0x8c01285ce81e7 0x3e62f98134804b 0x446045849d0b95 0x4d208dc2430f7d) (w 0xc441ad41239a12 0xa8c12f86208263 0x4d20a2c1911716 0x340429e414f8ca6)) (q (w 0x5de75788c682e3 0x4d20c1ceaf0f79 0x25ac09a418593ca 0x50e0a187be833f) (w 0x157a0d0c9750f7d 0x6bc3df41a38806 0x6de5188134835f 0x4120dcc9750f41))) (q (q (w 0x187c25441f38c96 0x7f66c487be83f7 0x2c00e83e900e5 0x1b4408288e5075a) (w 0x22e460688b717ae 0x1efa005cd310fb2 0x26c45b940739c76 0x181461081c0843b)) (q (w 0x88e07d87bf0ffe 0xa82002c2bd0009 0x1b541a74225831e 0x157c2a583ad001e) (w 0x2d3c3de400f91ca 0x956188892884a3 0x54446a4257919e 0x9665b0877882a3)))) (q (q (q (w 0x75e040823f03ad 0x8fe1a783d10d81 0x64e0c986c90db9 0x275212dc935116d) (w 0x98e62e82618696 0x20e213ac02d0b2d 0x7ce048883b03e6 0x3d8426385f311f9)) (q (w 0xa362d68e3c8513 0x26aa131c2631291 0x2440fd429d98a2 0xabe08b85da83f7) (w 0x23c36542dd86ea 0x1ec1f285e70116 0x17ec47e400f801e 0x17ec41442df91ea))) (q (q (w 0x90e1218d5e85c7 0x20a442f89251089 0x5ac10942e5917e 0x294c3e142fd82da) (w 0x3ae40dc43038622 0x844b941b98f4a 0x208440a8d63001e 0x34f432c846102de)) (q (w 0x1c7403d825a8043 0x16140b780210122 0x26b42308d3d0cb2 0x205419c87788043) (w 0x3d2c41187c11042 0x31c4d686d10122 0xc860978cec80f7 0x23fa194c091036d)))))) (q (q (q (q (q (w 0x17ba195c9050be6 0x233c46a88cd0cc2 0x334c09a432d9042 0xd163208134866b) (w 0xd2e7b288250269 0x4d21a8c0910f85 0x3c4c09a43599eca 0xd7e24f855e86b7)) (q (w 0x14e2088c1110bcd 0x8a415a43619d72 0xd9e29e89ac856b 0xe761098bcf0421) (w 0xc860ce84d50641 0x20543bc8339103d 0x140a19cc8230f82 0x1e521d0c5b50802))) (q (q (w 0x9943b987890812 0xe846438c330a42 0x2a943c243b79a7a 0xce41db883d10aa) (w 0x1e6c01683211522 0x1b443df807d0206 0x3ec404860902c2 0xce441043b7818e)) (q (w 0xadc0dd83528673 0x1e3a1decca10ab6 0x146c290846714e6 0x41d087051866) (w 0x52408189371522 0x1b44048808d0112 0x31c07d880912d6 0x1f455040018672)))) (q (q (q (w 0x1ee06386d100f6 0x23143c2830f0b7d 0x1ec000883d10aa 0xedc07d88090672) (w 0x41de84268003 0x607d8809018e 0x25cc0168cad11b9 0x212c3b583fd033a)) (q (w 0x193c24588c5054e 0xb4190407b81f6 0x526081807d018f 0x2bb4418430f8da2) (w 0x1b441d089850a3e 0x3ae446a43398206 0xede46983a19042 0x1ee69e807b0269))) (q (q (w 0x15f455087e71975 0x93c43b821e877b 0xef442284a10e5e 0x20dc4f7819d0ab6) (w 0x384412d80d31ac6 0x40c0168cac878f 0x3eb40ce86db0e5e 0xef41d243d1907e)) (q (w 0x6742ad8a5f180e 0x147c33243bd8afa 0x20bc7cf8311141e 0x2ac72443dd941a) (w 0xb401a8cad0e82 0xf740ce83bd0206 0x1ec1fe83c707a2 0x55c11640ab9c22))))) (q (q (q (q (w 0xf34250856f0e5e 0xc2404c8aa1108a 0x147c3328c5f01da 0x3bfc41b884b13de) (w 0x96c5fe80d31ac6 0x40c34e83fd0186 0x384405587bf0086 0x65d1807b0002)) (q (w 0x1ee009814f1359 0x2ae0e28cb71905 0x40b1807b054d 0x1bcc5d9400181f6) (w 0x151c3f782b7103e 0xc445b385bf0cd2 0x23144db88c71292 0x22dc526883d10aa))) (q (q (w 0x3ec00087d91172 0x55e592884a8003 0x219441787271215 0xf1e03e885a854f) (w 0xc82000c6b90001 0x1fc403e83d1809e 0xf761fe80fb0e5e 0x1a7c469898507fd)) (q (w 0xfa604c86de87c7 0x1f1c069814911c1 0xffa1f8c6050f7e 0x1d421f9c825094a) (w 0x147c1ff866f01a2 0x20545a0884d0c76 0x20fc42087c51096 0x6c21fbc6a50d3e)))) (q (q (q (w 0x20c413282bf15da 0x1a9434f83ff0a3e 0x1c9c41043fb81a6 0xfee06983fb11aa) (w 0x219c201c51f07fd 0x34c1f183fb10ae 0x434f83f107ee 0x87c49e818887c7)) (q (w 0x93c0ce806b0ab6 0x1414203810680d7 0x34c03587c30122 0x2d64122812108c2) (w 0x3ec1f18013135a 0x18143df869f07fa 0xf1c321406b8002 0x34c15341078622))) (q (q (w 0x1ae35c806a8313 0xef41fc81070a71 0x26b21e3c7bf1942 0x34620f9c83f03e6) (w 0x20c21f1c06b106e 0xfc634f88210806 0x1f40488aa11359 0x34c1fdc6d107ef)) (q (w 0x1a7c1fe83f28807 0x34c1f884030bfa 0x181403583c707c6 0xf1e35c83fd0002) (w 0x93c0ce8117043d 0xe1c239847887c7 0x3e6405180ba870f 0x3484324807513ce)))))))) (q (q (q (q (q (q (q (w 0x17a41c38cbd0b72 0x464122878b0afa 0xf8c35c81bf0026 0x3ec03583c716b2) (w 0x18143df85fd07fa 0x2c4a000c7db0002 0x139c0ef406b805a 0x190c4b9807d005a)) (q (w 0xc3c0e087be80eb 0x407d88511842 0x242c66385548177 0x4d43278d0911a6) (w 0x2ee35c80bb1a7a 0x26b20e0c83b169d 0x3ae445041a5834a 0x214441c889f1036))) (q (q (w 0x190c0358972870f 0x821e3cc5b00d7 0x2ec1c383c70d72 0x3f2a05dc0010b2a) (w 0x20c3b643c787d2 0x234c4438701045a 0x41c529881a87d3 0x308445082230622)) (q (w 0x88e07d88511072 0x20fa1f8c8371dbd 0x21341f886b90382 0x70600080bb0446) (w 0xfc610181070f7d 0x40a1f9c8651216 0x297a203c44b1aa2 0x38aa204c3a302f2)))) (q (q (q (w 0x10243df8203080e 0x80e65083a301a6 0x37fc19084070f7d 0x3d4c698802d00fa) (w 0x118406984c712e6 0xfc435c88d4880f 0x80c4d684071ac2 0x88c0e083f31a7a)) (q (w 0x3132101c0010176 0xfce26e822d1176 0x1d5a203c88b0ede 0x101c393884f07e6) (w 0x15541d187c3153e 0xc0c78343f38d4a 0xc0e4d68a7901a6 0x16c438b8c5710cd))) (q (q (w 0x99468b8c41031e 0xfcc26087c30b06 0x34c0c483030aaa 0x1a9411182030382) (w 0x132000c0010176 0x228205dcec50896 0x339c68c41c187e2 0x88e4c389de8407)) (q (w 0x80a181c3a31c55 0x297c05d40018002 0x104a1f9c37906e6 0x3a7c1a9441597d2) (w 0x20f443884178622 0x106e0008855118e 0x7a62aa81e91881 0x207c15f81771079))))) (q (q (q (q (w 0x442a88c50836 0x3ec35c86a68003 0x62e2d8818a82ef 0x407d86b909d5) (w 0x93c129833a8003 0xc3a129c44b0092 0x34c213841b81a6 0x113e7958df8889b)) (q (w 0x311a228c30f0f7d 0x584228441b8836 0x321430888a088a3 0x25f442344559136) (w 0x1176245883908af 0x11ce0698d3d0671 0x11de40d87271141 0x4d223cc97d119d))) (q (q (w 0x193c22b447b9506 0x34f400088391096 0x121646e897288af 0x70622b844d0381) (w 0x34c41587271209 0x469e81c108ba 0x34f40e0848b12fa 0x70422e80d308ee)) (q (w 0x23120e0cd3d0002 0x40e08a83164a 0x3c4d641c19a7a 0x1f4016803909ce) (w 0x155441d400f8f7e 0xadc74644578982 0x1efc22b860d08bb 0x20dc41f81570bf2)))) (q (q (q (w 0x11de425864f108e 0x1242c185d11441 0x1172244cdb9051a 0x1cbc11d8357106e) (w 0x55c2fc87bf0912 0x34f4000884708ee 0x2fa452141578382 0x43dc8d0888ef)) (q (w 0xc3c007449d8382 0xff42ca89730c86 0x1fcc469800f81a6 0x237c00744a191ce) (w 0x129669e88cf0fda 0x131c254c5551359 0x12ce30684b18982 0x13661ab823b0e76))) (q (q (w 0x136626c82b70ab5 0x2bcc78f81811bd9 0x28b42c184d90092 0x17e43df819d051a) (w 0x425084a500ea 0x12740ab81c11a7a 0x1fa42c1449d8fb6 0x15541d18eed0c7a)) (q (w 0x55a250c64f1a12 0xd5a03ac1c100ea 0x28b43a4823b08ba 0x17e43df819d0912) (w 0x55c38583f100ea 0x1d600081c1093a 0x21c44948311118d 0x55c03a88c107e3)))))) (q (q (q (q (q (w 0x39fc35640758002 0x4415884718a6 0x20fa0abc0750382 0x1ac22ecb410c1a) (w 0x165401085550982 0x122c0e083fd1a7a 0x1172035c15700ea 0x694306445d88ae)) (q (w 0x8ee11d8356834b 0x207c19282bf0349 0x1ac46288c1116e 0x122c0e08d3d0002) (w 0x285c0d8406b80ea 0x6260c4884a834b 0x6c62aa83a314b1 0x26b424ec46116c5))) (q (q (w 0x12420f8413071e 0x1efc11d872f0892 0x122c40a8b4112ba 0x1d403581570312) (w 0x1cdc0c441578382 0x138c13281a48313 0x1f0a0d2c5550f86 0x6240d289ad0e3a)) (q (w 0x7040ab80d30916 0x23020abc06b00ea 0x3d2c62e41898476 0x62439c80490826) (w 0x207c15f895d0f7e 0x55c41e88c51182 0x40e0807500d6 0x41cc8bf880d7)))) (q (q (q (w 0x1d603580131a12 0x1ac0abc01303bd 0x3a34166812e8313 0x17e43df819d0092) (w 0x25fc248824502ae 0x55e09688cf01f6 0x55c3e189e31509 0x407d8121149a)) (q (w 0x1ac009812d135a 0x1224031415780ea 0x1c2c0c485f90f7e 0x55c03a800101f6) (w 0x15d4256406380d6 0x124426863b0c46 0x212c3978755002a 0x17c62e4189906e))) (q (q (w 0x1246ff405f8f86 0x385c3df805f0892 0x1c2c38a818901a6 0x118403187c30122) (w 0x46469e800101f6 0x49408f8129135a 0x1d403580131a12 0x17e42d3405f82ae)) (q (w 0x1d7c00a80490f7e 0x21c4460881d0b16 0x49403a815700be 0x1ac08c8013135a) (w 0x214202fc00101f6 0x82031cd3d12fa 0x1d5c1fe8595012e 0x215c0078817153e))))) (q (q (q (q (w 0x215442c87c91a7a 0x26b2007c0631066 0x190c01680910826 0x328440b802192e6) (w 0x20cc42a8063001e 0x18e02f8ca0801f 0x18c3e18adb10cd 0x21840078013135a)) (q (w 0x215441988651416 0x2812007c00100be 0x444d8b5308a2 0x16a43168ac280bf) (w 0x6744258ced13be 0x18c04c841080c7 0x27bc215844f0f7e 0x1a7441c884b107e))) (q (q (w 0x102c06387be80c7 0x26b2035c3cd1db2 0x1ac47e8aa106be 0x234c215864300fa) (w 0x18a035c6a5113e 0x88c3df40758c86 0x1d403e89ff1db2 0x18c0358653135a)) (q (w 0x99c36486e880eb 0xe45bf8e7700da 0x226419087bf045e 0xb4003807d1542) (w 0x1d43e989730c86 0x18c0358653135a 0x190c7d640638522 0x1c1c2338a7280d7)))) (q (q (q (w 0x102c28d803b0d96 0x22447e83cd0eea 0x20bc03583f7011a 0x25dc34e86a50fe6) (w 0x3eb44ec8a0f0856 0x13045cc84bc80d7 0xf346e9864300fa 0x190c03e8aa11052)) (q (w 0x25e47d6806b0caa 0x18e0318a0f13b2 0x374a035c57d1c5d 0x24c4190406d9a4e) (w 0x309a036c06d0132 0x33b44ef85a90c5a 0x1efc0ce806d00fa 0x3f9c7c886f1089e))) (q (q (w 0x18c44788c5116e 0xdb42da40638d3a 0x10ac2fb84511ba6 0x113442087c5107e) (w 0x1d603587be80db 0x3084246830f188d 0x1b603180fb00da 0x11ec4b58b0300e9)) (q (w 0x1b4438888f107a 0xfdc518406d80c6 0x25f40abc96b018f 0x3c42588151682) (w 0x1b403185f710de 0x626000800f00be 0x206c09a83fb0881 0x3ec0c48c21091a))))))) (q (q (q (q (w 0x3c02f806d00c6 0x55c09a41898002 0x2a0c462881f057e 0x4031806d0312) (w 0x3062031c05f001e 0x6741b482b71bfa 0x16f4174406d95de 0x277c2d48d710c5a)) (q (w 0x55e0ce8ced09aa 0x55c3df8f931771 0x1f144f7806d00fa 0x19fc02f80fb1082) (w 0x3c03186270002 0xc44450406d889a 0x20e40c4c92902af 0x17c03681a590d6))) (q (q (w 0x17c313819e80bf 0x3c03180010cfe 0x356455b405f8fb6 0x1db403e84f102ca) (w 0x20bc24289910c86 0x1f0a036c979110e 0x3eb403681c18caa 0x17c09a8f9108c6)) (q (w 0x18c33f862712d6 0xa202fc001001e 0x25cc380802d00fa 0x2d4c7f688cf0746) (w 0x8744854029908e 0x189403e8aa1135a 0x18e07d800f11a6 0x18c3298eed1359)))) (w 0x17c00780010afa 0xc7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74962293187201910412099615),(1,1179664),(2,2028481148239097722122056795152409),(4,4353679326864226770951),(5,37222805977145244874427908957418020886),(6,2231312664056356490545854004060174),(7,74961924193759347010854943),(9,1761313),(10,557135586747643543626013876366),(11,117570212826463366564462609),(12,136354878382177),(13,1008924524702572689),(15,262473513392659557448776220687),(16,571996307864560916415601967135),(18,4501501008774590324747),(19,279804674422274725315143262222),(20,2765619114076043548320443612019566644285407263),(21,14161666199),(23,156546506101198065766588267816342144671770),(24,1080993118353318063),(37,15705358451),(38,932352336927637648),(41,531487985532100655),(43,167636615139609427465416319146623321057820326373802129),(44,9150639005135377711217),(45,1121499123901980838),(46,63229301284923),(47,5030609575897822203174967469932575),(48,1040449725315358862),(49,2765612308428705129546640872703851602899107871),(51,1085460979356147758),(52,95665699864655),(53,614090803705735646922770079858),(55,4501415422235299274771),(56,34456525915544701768908806),(57,1080969475362611232),(58,614090803705735646922769580078),(59,1008913529519079457),(60,15704440942),(61,67078330368033),(63,15089589791725851959306),(64,1581239),(66,8855301930080044179488),(73,15121712934891691953268163930916847634),(75,571993285550291120612016652319),(79,131956899324098),(80,542253404097739906864235372566),(82,71334740857013389673750668),(83,9187518998432672481474),(84,129207382008015),(85,71032915316054894205354027),(86,100063746400366),(87,8523364152535621886146),(88,1008893187614277665),(89,517972787127312463),(90,136352462438514),(91,129207382008010),(92,126452025376823),(93,1085481322737418398),(94,16108052674),(95,9150449838560012861473),(96,614090803631881119930512515220),(99,581901638468655514400810524703),(100,391843406231584782),(110,8117553791813754798236),(112,8633787874409145966625),(113,9150449818766320451648),(114,132503030603822),(115,1053968768856645742),(118,995415378846400626),(119,8302003214299754774583),(120,3578916065873425023001),(121,128650578870327),(122,544750443698991235197847158899),(123,1053944578527313966),(124,67078129066091),(128,126456119107681),(129,17594266632206),(130,17594266599438),(131,4685689757393031021134186086137887),(132,8486511185786645037089),(133,69823546729544850863652978),(134,107214867447922),(135,102262501171310),(136,149740858762774346550589365166179300401175),(139,171),(141,132503030833198),(142,1085481321059459118),(144,8265006138415519318049),(145,1117010363520278638),(147,4353895502947090292758),(151,833264898855452814),(152,4611978784842451255321),(153,136347630026807),(154,8188248174),(155,85771571437601),(156,71032915162900064906256417),(158,1581168),(160,1008913531800780833),(161,7158102348273845387296),(162,292184982321312132606376402966),(163,8634004073580612993088),(164,69822218379223341591642135),(166,1053968770467315830),(167,67078330368087),(168,1008871195099791451),(170,118210050646062),(171,927784408554381371),(173,4612194984015327404091),(174,16108011631),(175,113809185431598),(176,355810211233259546),(177,67707889543628764788776993),(180,35),(183,549504033443430435),(184,102261964070967),(185,1589415),(186,1589419),(187,8892258490609593229343),(188,227),(189,549489738181656602),(190,1589417),(191,1589421),(192,1589429),(193,5829463893707348770846),(194,9150593984532400947296),(195,15772426434),(196,4685746708379375713195209364299808),(197,74961998007769329879113784),(198,1008911880251473953),(201,252553672137058329290067755014),(202,10847144912192706764806),(204,69823362131476081516896302),(207,1053962172055339118),(208,71031550081268931524673568),(209,292183168969494213206999293974),(210,571990564692568856685296754720),(215,1058448727105191982),(216,8671010169866900070594),(217,1035919732711039073),(218,36574249231378683204657183),(219,571964872509834101765802745878),(220,39049622189089378619321477798050398238),(221,105565599793213),(222,547234787217611054777789235344),(223,105563720744993),(224,12214804599),(225,12282224726),(227,64469789108232476598198605441363394594),(228,145657469609199642671983077534381105168402),(229,8265123229802110042144),(231,72544035498902454085812246),(232,1080992567254794358),(233,10994736881380184383498),(234,4442367672172428807261992662589454),(235,1058472369222705325),(236,15503646891),(238,123708145270862),(239,117655462592603),(240,128655344107691),(241,4442367672172428807261993669230623),(244,69823804979453879015882808),(246,4612235521357628448813),(247,1117010364996706320),(249,41210611658984213390734620980421066783),(250,1080993118353580239),(252,8671005648673207345294),(253,299617157061888159639765704735),(254,8855495628299160141870),(256,302092128416821739677337133103),(257,2031730),(259,34760712756848120325087279),(262,2474726338101368071612739061293082),(263,495422350444281870),(264,495422350444249102),(265,495421800352890894),(266,4169428084752130891790),(267,70730683825120790693068942),(268,9150666053126252814400),(274,752166012715458582),(278,977399330331181209),(280,4169446089253156413457),(286,2271877479334687806636249575604240),(287,145657470359732989718342727961833950560262),(289,8892366574258851537069),(290,1008911880251703329),(291,8671010161618616500338),(292,1085466478256726191),(296,5829608026489758154782),(297,596757828733772546174040121489),(298,571986937804168339576255373344),(299,39881525664821696977155150005276205088),(300,450657327019011344221692411935),(301,8265123232001669980187),(302,1117021362663121002),(304,20273059675297900876215268911184486446),(305,170161456520144529632563518983695174467606),(308,544971291791458321),(309,842273747646120104),(310,869273900369584161),(311,102816485367922),(312,1080950782457413665),(313,6457076563563996700704),(314,85221747982367),(315,74961665822190993291083808),(317,299617459219596615550576746528),(318,72543150100180579761258528),(319,20771662185251023817211120256314605640),(320,115461137539186),(321,95665230012503),(322,8265006132368273170465),(323,9187523502030688821363),(324,5030631863654896800303048160911447),(325,119854485848119),(326,614090803558139171936910303347),(327,8634085138373972074527),(333,2535603291075452371180973009010735),(334,4868357726705339197743253506228255),(335,74962256307228961599578223),(336,531455546046595094),(337,531454995955236886),(338,8855477611153751400601),(339,74960485185552423896703002),(340,79172287078433),(342,1080992565107310710),(343,15772434634),(344,67078128984111),(346,166076738584759815927654082749230311882784),(352,1117024656701653102),(357,4501487472134567878682),(360,1117024664487215299),(361,1080966172600033338),(362,1080992568462647392),(363,149741191130541283453327168935843458269218),(366,15772434627),(367,1117021365884354671),(368,1062978719843835950),(369,1053942375812751414),(370,4746623647146921655014545966161951),(371,1116998272919207993),(374,272366455864284397522408169486),(375,304557128347483404903075020831),(376,4538191808547680157723),(377,4868288391184540946464508590948383),(378,549472143847866394),(379,100615380738087),(380,36876480542149558088843290),(382,60476293931022),(385,571993285587427803139313762335),(386,869297543829495962),(391,8523220016995036815386),(394,4169401060405050335257),(397,3800421123141765816351),(399,1013430326775996573),(400,1040432130981806222),(402,302093943761077187263253110816),(404,4685536235600560961682498591842335),(405,131957099823215),(406,8855491120850906382423),(407,8855446079355061403737),(409,824246153520562329),(410,8855473088856184504384),(411,453131393155261185790444830734),(412,337597330791468874046289524478054406283290),(413,596757828733772546724802691217),(414,1053962171786944566),(415,995364245246730300),(416,1080992568865407094),(417,391843957598109727),(418,8634112177563855929440),(420,128658297176175),(421,8634085146074782023776),(423,14315123814493904920648),(424,100061396852759),(425,35738154893344),(426,35738154827808),(427,35737886392352),(428,8634085135075102277728),(429,1035945574254198894),(430,873803893511127196),(431,4390761986540853002263),(432,579418202529880123189724897312),(433,131957167325354),(434,1013430325769355422),(435,117655932354615),(437,12027736546106405347334),(439,65893172495472089247703110),(440,194621209395299),(445,1080990366620901488),(446,297135835857889432578000748568),(447,8486515697085336993902),(448,123709488128120),(451,74961001739458772418019360),(452,508942496047685664),(454,571993285735001815661434486886),(456,4353868498393367126038),(457,542281209871170356056636514318),(460,16107815023),(461,194621209362531),(462,594281947880114214874546225166),(464,67706561058250399892856864),(466,117661570236615),(467,126457663258823),(468,13826007151),(473,463918595677175822),(475,74961665777159943813029920),(476,1058466323519627465),(477,75264487744112170787610739),(478,614089292400774581657894510706),(479,8855446081008154804368),(480,136354877857907),(481,1080969473349263407),(482,8671010165468115255410),(483,41210429097484695157603912787048472654),(485,1315893708070590905153562187441711967195283462),(487,8855491060922825105507),(488,69823066965558152855208080),(489,1035941176207663182),(491,1058459725644292241),(494,4685697187452963285760838564528159),(495,74960263297668294092652576),(496,128657491853515),(497,1085494516071653521),(498,4501442453181932240922),(499,4058720588815833235470),(500,41210611666414574373664352944838139930),(502,62569475050789542951002254),(503,15101091904),(504,571994191359031971511391445024),(505,8892371088854467666078),(507,8671010108833265868823),(508,1053955574985515066),(509,71032914811562114064572442),(511,302090920856209824533436432410),(513,581901638136478982848580419615),(515,596758131334310967687963967512),(516,1040449725315604655),(517,495439944778072078),(518,294662978610349518316584165390),(519,272373105841875619952715841550),(521,1040455223410811022),(522,69823768085965725623377946),(523,7158160928054954123296),(525,4685689741374505755916803040870431),(531,783669768019501082),(532,616567892599378012461369319538),(540,68727396524142),(541,74961296558534650264682528),(544,131957100494959),(545,1085494517682487497),(547,1117005965138223182),(551,39881018352019772192298728357137604640),(552,8523219964218478682138),(553,1040432130981740587),(554,594277112914646979659107360800),(555,74961924220789191112073274),(556,1080990362594361391),(558,22655851419626823949364972850319124323600066625568),(562,8375371313497647243346),(564,1116992771334234222),(566,118211795902578),(567,120410819158130),(568,120410953375858),(569,337597330791468871930669340152455162495007),(570,102262501130347),(571,4868332967605864310042536802770970),(572,8855446028775244693583),(574,2494983993135695768517623094181919),(576,119303521828896),(579,1121515618656944322),(581,136351656632435),(583,1085474174569537681),(584,1008913531800895521),(585,73752592536779443454320793),(589,9150666051479267909830),(590,35667554839643913395298335),(592,74962256293717612289777779),(593,1117010367546867822),(595,968387732358742135),(596,127008090218582),(597,531473140380385302),(598,531472590289027094),(599,8006603065755599036448),(600,1040445321497026649),(601,38385657139171345671491877038555856928),(602,995415927595483293),(603,594281949060922034215614799931),(604,118761685803158),(613,544983388365709337),(615,15052993577442018426905),(617,294653608033182348305372545055),(619,100063813263414),(627,1040449725315334286),(629,123158188507169),(631,1080990368231538806),(632,1013429225385042039),(633,1117024664419237999),(634,113259361722383),(637,37783396492986988374745143),(638,752161614132011022),(639,4501419935184466886730),(640,9150593966940214902880),(641,549489738181591066),(643,1117021364273741935),(646,986403230916870298),(647,963870386419859479),(657,4612167953620597448730),(665,616563963184649408843139489906),(668,128656685891695),(669,1053948977983373466),(670,67077591982135),(672,8302003214303781699735),(673,37783138157505163148353567),(674,1013406134097363089),(675,544988886527975456),(676,436881601528569878),(680,1080987617304920175),(681,1035933479626268736),(682,127008090284239),(684,1017933926738837618),(685,127005942538415),(687,53332220182560),(688,292751570045681678),(689,4612167953620597694493),(691,16617317561419300461217300369379508230),(692,8265006121917610459168),(699,549916578125628597215060713394414268252194),(700,8302030249098034733250),(701,436879402505281550),(702,129208120270962),(703,15705358563),(704,15436898419),(705,15705333875),(707,13282160193960348811304),(708,33853944816845430664527916),(710,265729972281516054),(712,788217356501598353),(713,1035947773277429850),(716,16712032450),(718,3837386685927263756335),(719,4464575984431777832985),(722,1035951071812313184),(723,119854485848151),(724,9150666051479267647654),(726,8523413677836462268531),(730,53332488618016),(731,136905372786883),(735,544971293066715168),(736,8855301933377975492641),(737,1400910),(739,136902218277017),(742,836883134074858718549053702214),(748,563003285104230429),(752,927827290380312637),(753,563003285641371677),(754,126456052023415),(755,15052993577442018517068),(757,1080990368768385136),(758,131957302050988),(759,68727396507755),(760,131957301805228),(771,122105640351707897185026094),(773,309521584070648515997811302488),(774,302093037066712476841127903264),(775,1035945572509343772),(778,123708145262699),(780,9150593986729276547159),(782,1080988718964031599),(786,614084153027105094344618287126),(787,129208120254578),(789,8892344068353730928655),(791,13087203431),(792,134155586650226),(793,134154512908402),(795,124258908258418),(796,1103450636370673724),(799,963800558974787598),(800,1053968771675185248),(801,409860003831472150),(802,136905641074802),(803,1121520564580032626),(806,1117016964482875506),(819,67078129066031),(820,2535603294399629561840217857720351),(824,8080606260471344087182),(827,63229301448791),(828,8265123208910852063248),(836,517972787932512298),(839,3894613865295658275534087376855066),(842,1013417129011322911),(845,6752224486338085789729),(848,37783396411907901363773471),(849,436899197003243549),(851,8265069192108837552161),(852,594267438519785069531676008473),(853,64878568890427),(856,8855256877590492594263),(864,1751918947952836614),(865,8523413693780991590574),(866,1769933346462318598),(867,14315123789751604543522),(868,1823976541990764550),(870,15089887040847405711394),(871,455617247314543112848134103066),(872,17594266632214),(873,508960090381475872),(875,3186983),(876,13020282926),(877,436892596644823057),(881,563014832191529019),(882,63229100089403),(883,15435948079),(885,3350835),(886,101),(887,3549773293393632533466952254095386),(888,8855419053355559501905),(889,14942425704640249831496),(890,1294366),(891,1837523629186318408),(892,1884262),(894,6206709527023208433034036066541606),(896,436866758121570326),(897,3187027),(901,1966192),(905,136355549864130),(906,1277980),(907,544971292731129894),(908,36272091640008665385730100),(909,1058459725644046478),(910,391843406298734618),(911,3579078213603831308302),(912,549504033309335631),(914,7919788142),(915,4612203968122623287322),(916,1117015865843179616),(917,64878367432783),(923,100063678832697),(926,29319845736439718850330655),(930,1117021365884346474),(935,1245208),(942,544988887400505376),(949,6419876808651683659807),(954,414381198463688735),(955,932332544376094766),(960,7600923335263932358715),(963,1008911880117485601),(965,8634085138376321482785),(969,8634067138824910782578),(971,292759816382890001),(974,14942272545964605792262),(984,9150404751430206750752),(988,1117024664487125199),(991,1425454),(993,1490998),(995,1523770),(997,1572928),(998,8523328116583991533599),(999,13020627127),(1000,74961665921324610918760480),(1002,1687630),(1005,1785946),(1007,8634058129426230091926),(1008,3948067152569081397327),(1009,1117024664486863007),(1013,1917034),(1015,563016478237302816),(1018,2031736),(1020,98967590600828),(1021,16644489335),(1022,936862535235526801),(1024,98967590625448),(1025,1085490666102980641),(1026,70730646931632093518160014),(1027,70729761055516557620994074),(1028,1008911880251736097),(1029,131956831797359),(1030,131957100232815),(1031,15089702383366206349318),(1032,4169446081556575019022),(1033,15053106169082507141192),(1042,1053965471932342368),(1046,837769594504372278),(1050,8486484171882576592974),(1053,9150593984536695742522),(1060,8486466157489234174016),(1069,571983612963129057768741756960),(1073,1035941176476033082),(1076,14351832620417824284678),(1082,1013426478418247825),(1084,8855364983771751915550),(1086,35666890756857258307739673),(1088,67078330392679),(1090,7932978218497321877542),(1092,63229301317719),(1094,1117010369157455950),(1098,355825057190502431),(1102,1040455773166624962),(1105,549504032906371119),(1106,4501523518525920698394),(1108,4058720588815631785998),(1109,68727396483131),(1112,563003285641101341),(1113,136355549470817),(1114,8302030249097497796802),(1117,1085484072456282306),(1121,7785057480492148449302),(1132,52592442599325622658883615),(1137,72543814183016161840848928),(1138,53332488683552),(1142,8523382168583667310797),(1143,292764214429425678),(1145,294663884419202946561789394975),(1149,534855080792732592693710151697),(1152,1117005965272440910),(1155,896275155826376783),(1156,3579060206901097914393),(1158,986407080079966322),(1159,8633940975902601445424),(1160,2914878323462559227926),(1161,131956832059503),(1162,1035906536960811024),(1163,986406526230118514),(1164,113813010628689),(1165,563016481593237611),(1166,986399382491603098),(1167,292764765259038737),(1168,35667370426252419142180911),(1169,11677851755),(1172,69822624243666292723646496),(1173,7195049891709810106382),(1174,986403780672577695),(1175,72846451641947976141234370),(1177,4464643554372395474999),(1179,409870998947749899),(1181,15436636279),(1183,436897547735801887),(1184,8670956116774760267930),(1185,4501523517975896342554),(1186,409845160357314579),(1187,8080516178031825715357),(1188,562985691509030944),(1189,105563720261665),(1190,114905475383328),(1191,8302021240799134081227),(1192,990912328974811250),(1193,1013431426891710658),(1194,355810211166109718),(1195,954878033860771985),(1196,15772172481),(1197,846779546565165170),(1198,4464621008333423632416),(1200,788217356233130129),(1201,1049458018310078580),(1202,16643956851),(1203,6862900447730471485473),(1204,309521584070639497802768932919),(1205,128657491705979),(1206,67077927714871),(1207,136354878636151),(1208,131957100691567),(1209,409860003831472142),(1212,136353804632183),(1213,136354878374007),(1214,67078129066063),(1215,1008911880251637793),(1216,9150602976892477169778),(1218,1117015867520909405),(1219,1589427),(1220,1013397337400287374),(1221,986405979695562867),(1222,549504033107746863),(1223,539796867865449268948152836128),(1225,508942495175229478),(1229,563003285842771994),(1230,1053944579131490446),(1231,4612122903329330626591),(1232,123159933321309),(1233,68727396458543),(1234,1044962122311065775),(1236,4612194960922563051549),(1237,1080992568060010586),(1238,1753174),(1239,124),(1240,37782510941182860168790047),(1241,436899746691670033),(1243,14631256187),(1244,86322065391674),(1245,1835104),(1246,72543813867726804529717295),(1248,1040449725382910154),(1249,69823546711526053099217038),(1250,8670956116774357254286),(1251,8670956122272788218050),(1252,8855491099960185634870),(1253,123149664657433),(1254,549504033309073455),(1255,116561924391106),(1257,14765744323),(1259,136353804157047),(1260,1117005969500332110),(1261,963875885588340800),(1262,117659959001207),(1264,9150593984536427307062),(1265,9150593972441799458873),(1266,1117015867252465760),(1267,1117016964818444402),(1268,932341891634380959),(1269,563016481593065532),(1270,67078330368055),(1271,1117010367815278650),(1272,1117010365936230430),(1273,1116992773750186014),(1274,1080977170870689822),(1275,1121528813870399654),(1276,1053955575388168256),(1277,128653062004760),(1278,102815008776282),(1279,14430003350),(1280,8855446081551400108064),(1281,12550856818),(1283,864740062561566745),(1284,9150593953747551846433),(1285,1116998268691046464),(1286,1116998272918937664),(1287,1117015865104982112),(1288,968388282987126926),(1289,4243215057748434214934),(1290,8486466153638326837385),(1291,83566574952471),(1292,1053962173465280654),(1293,1080992564033478686),(1294,1044962120432017583),(1297,1053955573106466846),(1298,119857371635742),(1299,113813011087375),(1300,1017933926738968690),(1301,927847083804196911),(1302,15503745190),(1303,9150620994039630798912),(1304,69820004526785198222139414),(1305,71032915284523648158122098),(1306,100615582834774),(1307,8265123215508995563547),(1308,8671005645374336917646),(1309,35968457975834282608156703),(1310,123315045737123898165157920),(1311,126458199466099),(1312,8634062632476034154611),(1314,1053965465556877359),(1315,1053965469784858720),(1316,7600567523956274872380),(1317,4612231018861204013112),(1318,8265123235304366096417),(1319,1121523315909517519),(1320,13893132430),(1321,517946946456313882),(1322,986375740105891990),(1323,4169401057656271274009),(1325,563012083009683516),(1326,4612235521361185693788),(1327,1040455772025577647),(1328,113812741693455),(1329,67078129016879),(1330,4058765613814977445902),(1331,2535548817784198423395765091368994),(1332,8855148791199837839390),(1333,594282251772267059997515833458),(1334,37783433386475137605541914),(1335,1116979576859156510),(1336,9150639008432972570679),(1337,36876185511350615042121759),(1338,8523391175782854901954),(1341,562985691509096496),(1342,1116976274834137143),(1343,1035941176878686272),(1344,9150296696378989854750),(1345,1080983771161682010),(1346,4243142982560129671199),(1347,7489927596308643373082),(1348,8486484171882308051037),(1349,1058466322848465038),(1350,463901001410535438),(1351,544971292731113504),(1353,7084369463005371957271),(1354,8523377653987513688178),(1355,7084369466306188484638),(1356,1116999922856960055),(1357,123616354697173141394153506),(1358,4353724365611158724633),(1360,1058472920454709362),(1361,96218677321870),(1364,1044962122311065646),(1366,113810124955694),(1367,67077927714919),(1368,6161892629037869097010),(1369,1080943079768596527),(1370,4501523500381562552346),(1372,9150666051477120147631),(1374,1040449725315760270),(1375,14497112150),(1378,64878904459323),(1379,113262718074895),(1380,1085485721589465289),(1381,118211594494102),(1382,1117012566570066030),(1383,37783433413509930248003671),(1384,120410617782426),(1385,1067421839351775324),(1386,7890052946971171092316472484290583),(1387,36574249303445074409349167),(1390,4169256924873861881881),(1391,126458467934310),(1392,8855419053356499083357),(1394,74961001739456566415196192),(1395,132506252238926),(1396,9150512907648506642489),(1397,337599989024353938238641815247747604021279),(1399,783669768019501078),(1400,842273747041992818),(1401,1058442131310518414),(1403,9187455948036211196055),(1404,121502545149984),(1405,35967941457989171128123424),(1406,986407080079573106),(1407,124259109585010),(1408,1017933926604423282),(1410,1058466322915647686),(1412,6715263390866586460175),(1413,4390617853758443618327),(1414,15704481907),(1415,1017928977057505394),(1416,37783433278374451018612767),(1417,1040449725315268631),(1418,571990865300133776570471104535),(1419,8855364999719905280111),(1422,127005942538286),(1423,508950743660150798),(1424,4422040708513909840415085771882527),(1425,481935193746825271),(1427,67078129016911),(1428,123614399202678192780468234),(1429,8523377664983972364403),(1430,1040449725517127830),(1431,4353683833214512390166),(1432,67077927714903),(1434,102815008776220),(1435,824246153319227537),(1438,7896026206651471315096),(1439,963800558974787610),(1440,9150449853955188408377),(1442,128656685883470),(1443,123617277192009961460531234),(1444,1085494518957400233),(1445,4612194978517701885969),(1446,614088989689740365829577621614),(1447,563003285842886688),(1448,117651435413527),(1449,8855419042361449373723),(1450,4612235521360850067547),(1451,542264285204920222572702072854),(1452,1085473073916936225),(1453,1053968764830138415),(1454,869297544366366874),(1455,549502383840256055),(1458,1117019159613300846),(1459,436884902009831455),(1460,35667554821614120716255263),(1461,4169446095851635728398),(1462,544988887064903712),(1463,120402764980251),(1464,562985691509047338),(1465,65427049472058),(1466,1117019165250486383),(1467,4612194978517702271008),(1468,72544183072846247602348055),(1469,1121520564311597170),(1470,68727396483179),(1472,128650780237934),(1473,864758206584176687),(1474,14362271859),(1475,1117016966630621298),(1476,508950193568473105),(1478,4169428084752130891850),(1479,128655343665262),(1480,1008926173902381086),(1482,12483215470),(1483,83015275634702),(1485,990912328974418034),(1486,292764215570333721),(1487,1080992565644091446),(1488,67078128787503),(1489,119859250643054),(1491,3210026233039958564878),(1492,13960241230),(1493,119854485848167),(1494,391843406298734606),(1495,698111270704111638),(1496,936862535503831086),(1498,247715023680618510),(1499,914293953456300074),(1501,932333094467485742),(1503,1080993118353596618),(1504,7158187983745028841627),(1505,1917051),(1506,67077592113239),(1507,1053947878404218944),(1508,102815948431406),(1509,1053968764964388982),(1510,136352462463135),(1512,517946946456272922),(1513,1080990362393010288),(1517,102266796204086),(1518,66499000149073489048109087),(1519,70730646931632093517963423),(1520,698105774689484831),(1521,1035941172315373686),(1522,128655075270710),(1524,78617229123610),(1526,1117019165787373678),(1528,8486430117692401696826),(1529,12281888878),(1530,1053955570690605103),(1531,128657893843040),(1533,3529419078733418893746100112719903),(1534,8043645209524696244251),(1535,309521886523473348041890078779),(1536,1040445323443552342),(1537,563016481257480251),(1538,8486511147300852449376),(1539,127008761258150),(1540,571993890308614609263431770214),(1541,842273197286178931),(1543,8486367044206531452959),(1544,7527172408662136397973),(1545,927848736225615887),(1546,864776896872423488),(1547,8043600154838469697559),(1548,9150422813657874776121),(1549,6862900449929494741025),(1551,7084387473003217420304),(1553,72543592885140970711547936),(1554,102262299803703),(1556,8855364996965891448886),(1557,1121523315976560841),(1558,837756400029253662),(1559,6936818044912748806259),(1563,995364245313781820),(1564,1053962167894270027),(1565,549502384041549871),(1566,2914833287466285522969),(1568,1044962122311327951),(1569,4665494005707749637782263225245728),(1571,95665699864689),(1572,1040445877025063113),(1573,463918595744325646),(1574,1058460275534569670),(1575,9150449851754554531870),(1576,3357699267022003896351),(1577,9150666030035837517881),(1579,4612231018861204144216),(1580,119858982183022),(1581,1116994969887686714),(1582,517946396499173398),(1584,128657491148910),(1585,1472695771055865862),(1588,4612235521360111607837),(1589,824246703410585742),(1590,292766964819157017),(1591,981890284366291008),(1592,932333094467453073),(1595,4169459609948985540622),(1596,1053955574717079606),(1597,1117006520397512823),(1599,1116992773347090489),(1600,1058448728716075162),(1601,1058472919582457970),(1602,981897974974750798),(1604,436896997979717657),(1605,12483256421),(1606,510086307918688286936800813088),(1609,117269494144196338226946082),(1612,122105197422654854925770786),(1614,123707272855606),(1615,986394433816969373),(1616,1499200),(1617,1085463728873414798),(1618,1058449279075868826),(1619,4611978784841914384401),(1622,1085463728604979342),(1626,869297544567799922),(1628,7969961829223346978968),(1631,8855364983772758269967),(1634,554655170651310261786093281305),(1637,67707852753721205614714937),(1641,1080990367291924544),(1643,864795044317896860),(1644,8670811983991746445390),(1645,131956831387759),(1647,8855365002463449587776),(1649,1008892086759727135),(1651,16644595826),(1652,4612194960923368357905),(1653,14429905055),(1654,1040432681274695830),(1655,100615985487958),(1656,13087752315),(1657,13020553358),(1658,113812541137055),(1659,131954415976571),(1660,13892968607),(1661,8855274878243026100282),(1664,1523835),(1665,120410953236594),(1667,1017933376915914866),(1668,136353804116083),(1670,12483256435),(1671,8338914727845095194738),(1672,986406528377864306),(1673,4169256924873861890073),(1674,9150296712868308394014),(1675,1040455773166624934),(1676,16644587634),(1677,1040449725315596462),(1678,123705662242846),(1679,36574175471421786570547247),(1680,8043744285425212391538),(1682,927828394320977935),(1684,355810211233259542),(1685,65893541281724880130670624),(1686,1080992565912526906),(1688,517963990832963606),(1689,1058473471284396146),(1690,7600896314770914394139),(1691,981902378725728346),(1692,7600923336362504347663),(1693,986391134678106271),(1694,14630740083),(1695,106664440488106),(1696,13020561583),(1698,8670987648019868377263),(1699,4169446099150908809230),(1701,8634004010904221769771),(1703,878307490922766367),(1705,4612194984015260295197),(1708,968391028141899890),(1710,508960090112991264),(1712,132504036835392),(1715,4612167956919938048026),(1717,4612231017210728374301),(1718,833219261740056607),(1721,127008760971335),(1725,14429708342),(1727,9150593972439249518625),(1728,106115355115578),(1731,1053962723422486682),(1734,1581152),(1736,129205704024239),(1739,963848939029921823),(1741,8486434619096563007647),(1745,36876591447815424607707186),(1747,1058452577610752154),(1748,878307490923741217),(1749,8855301933380123099169),(1750,1085496716705767622),(1751,74960263689502904633737248),(1754,1040455772025569327),(1755,1058466322915647630),(1757,102265185591326),(1758,4169428079254035374094),(1759,1121524412870746278),(1760,119856968982552),(1762,1117015867252736089),(1763,15772237994),(1764,1007731),(1769,508960090113040416),(1770,1499259),(1772,100615783194655),(1773,9150593986731289804832),(1774,563003285842821152),(1775,508942495779250208),(1776,436899747497443360),(1777,98968060395688),(1778,8670983144970063831185),(1780,123155771564063),(1782,810744151738220686),(1783,927820696397815889),(1784,1012665177679282912195445588002),(1788,2474753587291223978450729214271520),(1793,9150666051479267508390),(1794,136355146326136),(1795,4169428079254035619857),(1796,1085494518957351078),(1797,107214665932886),(1798,8633940996796946661425),(1800,16174211127),(1801,1053968769527701568),(1802,1058452577610760367),(1805,4612194978516896579613),(1807,4612194984015327404061),(1808,6899906535768945041562),(1809,614066016520066948023932354590),(1810,37783322480813119646203927),(1811,105560699969583),(1815,74962256293718161173700783),(1816,132506587676791),(1817,15436013623),(1818,8486430115490425069607),(1819,549472143847800858),(1820,128658296397871),(1821,1080969467644993568),(1823,481917598943272974),(1824,37783101309053013278023727),(1829,128655343706227),(1831,517946396499173414),(1832,123158188392481),(1833,4058639521273291726862),(1834,127007955992742),(1836,128658296504431),(1837,129207784317098),(1839,453119302236781511120410304526),(1842,128656685785135),(1843,8486213926217247629345),(1844,1080992563630825496),(1849,1035951073422860384),(1852,126457662636143),(1855,644064778452729887),(1857,16107036775),(1859,128655344099469),(1864,6862625694617493258272),(1866,914281307998478367),(1867,1058466322915647503),(1868,8670956117324985655441),(1869,114363102445583),(1870,70730683775565250262589585),(1871,13020618809),(1872,788217906391629969),(1874,1053968769125048378),(1875,1053968767111782428),(1878,1085468127255675049),(1879,562985691509096480),(1881,995364245313847356),(1884,4612230989720387510304),(1888,1053968771272532058),(1889,8043428996612623147089),(1890,13960339651),(1891,4612194960923368480800),(1892,833234654902837280),(1898,995357646566055968),(1899,14497276099),(1903,127008023109826),(1906,15705260155),(1907,8043645160598039691296),(1910,9150666051479267893455),(1911,8043600124601765904416),(1912,806213056735731741),(1919,981886981669904411),(1920,680086977596620831),(1922,67707889111213373116375054),(1925,126457662529583),(1929,126458199982199),(1932,842269349196734606),(1933,594266230811238884687697133593),(1936,58035154667961604838260762),(1941,131955220668463),(1952,1080990369439408224),(1955,1116992773615968284),(1956,65893541006984408381775886),(1960,436884901741330463),(1961,4612231007314721300512),(1967,66196547657538609962229900),(1968,9150666047630171045977),(1969,4464548950739385712671),(1970,1053965470590263392),(1971,131957099815024),(1973,131956026073200),(1975,9150512902143969075257),(1977,4169401059855294529565),(1978,1117019162029252638),(1983,864793391291850816),(1985,819742001586921502),(1986,126456051982451),(1988,15704998011),(1990,1053955574985613390),(1991,16643973175),(1992,1117012566570098778),(1993,7600896314764337471503),(1997,1053944579600900150),(1998,8855491099955487432747),(2000,128653464657950),(2006,1116994974384054330),(2008,1035947775424913498),(2010,16107036719),(2014,1117024661198004336),(2015,1035927980054863896),(2016,981886985562972214),(2022,9150566947541339070491),(2024,9150666051479267721384),(2026,85772108308513),(2029,927827291655610446),(2032,963853891463290969),(2034,126458199507063),(2038,1117024663345487984),(2044,8670987648569691291822),(2048,106113476198430),(2052,1053944575707963435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe43608d5d069d 0x1efc24f873d0116 0x1c2738321135a 0x189438f807d005a) (w 0x1f1c47387f311a6 0x3ec000805f0052 0x25cc01682168053 0xa432989ad0746)) (q (w 0xa602f87c700c6 0x3fb4031ce7f0825 0x30646ef406d908e 0x155420484e30f7e) (w 0xc44485421d93de 0x26b2111c8871252 0x34c1118653082a 0x4014806d043a))) (q (q (w 0x1aa014c7db00be 0x311c035c19d145a 0x34b409a406d9baa 0x1b420d8dd5043b) (w 0x375400780010e16 0x1b446042238052 0x8ee4d5813480db 0xa46ea800f00da)) (q (w 0x85a014c0010446 0x31ec23b406d8092 0x9ec1f4882e842f 0x1efc1818423087e) (w 0x3ef4507821700da 0x34c4bc855518f6 0x126c2be80631f22 0x25e47d68c7b0aaa)))) (q (q (q (w 0x17c00780011f22 0x31c22e40638052 0x212c40a8b41108e 0x18c014805f0002) (w 0x20aa063c00f0c4e 0x3c01480010806 0x100c4174217818e 0x88e063800f0052)) (q (w 0x88e11180290e6d 0x99e41089e10c19 0x88c069869307f6 0x15f406382171dda) (w 0x17c00780010c4e 0x872063c0630052 0x31c4b580630002 0x88e000870a842f))) (q (q (w 0xb403e80911801 0x9ee41789730c86 0x233204bc09718fd 0x130404b860d01f2) (w 0x37c40e440978aaa 0x146c21a808b0dee 0x1cf45b6864307ca 0xb1c41187c11052)) (q (w 0x34c15f89e3058a 0x72462882668393 0x88c13d8097135a 0x25ac031802900be) (w 0x1f0a04bc217018e 0x17c10b80970042 0x28c419240218052 0xfdc45b8eed135a))))) (q (q (q (q (w 0xafc46086270afa 0x25ac11d4097918a 0x18c010881f012e 0x3c000805f0052) (w 0xe5c3ce40218f96 0x1c343df868f112a 0x17242b9839b1c5e 0x211442683cd0bbe)) (q (w 0x211c2fb862712d6 0x20dc3e288390242 0x4c4d680010b2a 0xa6010800f01f6) (w 0x8bc02180ab041d 0x1a9c46787bf0bee 0x3ec313857d00d6 0x114c71b405f825a))) (q (q (w 0x1efc2078311005a 0xf343478a73120a 0x26b407d889b11f2 0x110434980d30026) (w 0x25e016899c80c7 0x3952055c19d1339 0x31e0108013033a 0x84403e82f7121d)) (q (w 0x72644c804312aa 0x72434781570595 0x18c06387bf045e 0x1a4c069805f0882) (w 0x4c4d680010052 0xa6010800f01f6 0x22fc02fcab911b1 0x20f44608a4d0c4e)))) (q (q (q (w 0x40148871111e 0xa6010800f01f6 0x189c353816308f1 0x25e4007800101f6) (w 0x67a031c0210026 0x1104063c01312f2 0x4b401480630002 0x4c25140298042)) (q (w 0xbd412f8d0680c7 0x3020abc013069a 0x15f46998c071822 0x29ec0c640c1878a) (w 0x96c3df822f02ae 0x15f40358121119e 0x3c07d80010c4e 0x1ae6ea8021025a))) (q (q (w 0x27940abc0f90f15 0x3ec0098001119e 0x1ac6ea8021025a 0xb440887be833f) (w 0x2fc47e80151d3a 0x194c0f789ef110e 0x4a400989ad0232 0x6fc0cf870b00d6)) (q (w 0x3ec00080210052 0x1d042f78748817f 0xf8420e41c98252 0x38fc016801507da) (w 0x1efc762822f0fd6 0x1f1c0e48e9d0892 0x1ac0cf870b017e 0x3ec0df81190002)))))) (q (q (q (q (q (w 0x302035c0290042 0xb438d8343031e 0x96c4f18091176a 0x189c122849112fe) (w 0x3ec0df81190002 0x1f0c014812d001e 0x8400989ad00d6 0x3ec0ab88ce817f)) (q (w 0x25ac0098979025a 0x5402485508183 0x220c6d5876900c6 0x49407d81bf0232) (w 0x55e024801480c7 0x8403580bf018d 0x21fc0ab8766818f 0x31c2f9855101c2))) (q (q (w 0x2fc4b580c100c6 0x4092802900d6 0x3ec01081bf0232 0x252c42b4029801e) (w 0xa400780fb0c4e 0x132c3ab400f8042 0x217c2f9807a80c7 0x31bc4328861001e)) (q (w 0x600080210052 0x22a2007c64f0fe9 0x114401a89b316de 0x8641c883f0e5e) (w 0x16d2014c00f0269 0x28f2035c4250a4e 0xb0c366807b899e 0x76410f40bf80d6)))) (q (q (q (w 0x31e1ee88388183 0x674063824f0181 0x20e441f86050f7e 0x33ca060cd0d0052) (w 0x1f42b080c7805a 0x3ec0ce83d1145a 0x1cd465388a081c3 0x3843df860502af)) (q (w 0xf8c0608d0d0052 0x38630287d48183 0x343401480c10f7e 0x134453385b48183) (w 0x1bcc388419f8cde 0x67c49986990b0e 0x19bc2688357046e 0x1654686884d0c76))) (q (q (w 0x212c3e288410916 0x20e42168b41102a 0x304304872f107e 0x32c04686c8833f) (w 0x7263468260837f 0x267a0ecc6c90dc1 0x239c417890b0392 0x157c26088fa8393)) (q (w 0x1b2406786da83df 0x2cbc044808d0aee 0x99415f8233046e 0x20c43fb88eb0e92) (w 0x1f0a107c68d0b2a 0x122c10786a10182 0x3040cf87b10392 0x33c0df41c98b8a))))) (q (q (q (q (w 0x4d43938c5d0c0e 0x1f4c40d8ae91142 0x18242e285950392 0x67c34680c10916) (w 0x72675c8820837f 0x55c107c68d1741 0x122c0cf83b7037e 0x343423441578182)) (q (w 0x6fe40985b4833f 0x182411e81ad0cd9 0xc5c3e2884100aa 0xd4c302884d0632) (w 0x213431d83df033e 0x20e442588151682 0x6b60ab80c10916 0x267c34685c504c1))) (q (q (w 0x20bc48588e71292 0xa4c56a81c6842f 0x1814694835316e2 0x242c1328311042e) (w 0x239c3f9889f105e 0x101440781be838f 0x7b411e41bf807e 0x1fbc4a48eaf0356)) (q (w 0x1f0441883110c76 0x393a0d5c68d1046 0xc34185823d034e 0x1fdc15f80550c12) (w 0x267c54785bf11d6 0x122c10781ab057e 0x55c02a81ad038e 0x3041c386090182)))) (q (q (q (w 0x15606081ad076e 0x227c26383c71359 0x15602a86be8183 0x84a0abc28d0f7d) (w 0x1b5c36081950046 0x8ac649808f0116 0x11f43f78d290206 0x1efc7c986051742)) (q (w 0x165407d8291077a 0x213442587c51082 0xd440f981b6832b 0x27bc0ca88151682) (w 0x1540008d03135a 0x34620cac84b106e 0x194c5d041ab910e 0x21a40478104835b))) (q (q (w 0xb140dbcc930206 0xbc408141c78086 0x1a1c17787f7038e 0x1efc02181ad1916) (w 0x26b40ca81ab077a 0x1540008ce71a06 0x4140df871c8357 0x1fcc417890b1156)) (q (w 0x68a0dfc39111ce 0xd444bc81bf098e 0x339c68189ad0356 0x6ae0ca80550002) (w 0x23c43482c51925 0x34a40b082ed06a6 0x7220dfc6050086 0xc440df87bf077a))))))) (q (q (q (q (q (q (w 0x468188d5135a 0x1f74439819500aa 0x1560d588d31192 0x17320cac043004d) (w 0x326438186f3075a 0x19a416285251926 0xc445b68b671292 0x8240db41ab898e)) (q (w 0x6ae0d588a0836f 0x1f520dfc57d1451 0x12d4054405580aa 0x71c57c80dc838f) (w 0x3ec49789ad098e 0x3720e4c3db0886 0x20fc18880fb067e 0xfcc0e488d5038e))) (q (q (w 0xf6c07d87f50886 0xa3206ec0550002 0xb448c41c982f2 0x211c01385f91bf2) (w 0x3a5a0f6c8410f8a 0x8bc6fc82ed0846 0xf6c0f6870b0bf2 0x7243df87f51baa)) (q (w 0x26f4000805501ba 0x1fd432781c90f7e 0xa9a06ecdd501ba 0x15243ca891d0186) (w 0x234c49789ad0122 0x374443884b105e 0x15400083db0886 0x24bc0fd89ac8393)))) (q (q (q (w 0x122c41b8457102a 0xde42e185da83db 0x7ce1ed83fd125e 0x6ec4188be11239) (w 0x16fc418420f8622 0x2dc28c820f13d6 0xf6c22181f3135a 0x15400080dd03da)) (q (w 0x2a144d641c98392 0x3bb41bc8a7483db 0x7cc3ae89ac83e7 0x83e05483db0a32) (w 0x278c05b81f303d9 0x1fd4107883f1042 0x1541ed80dd0392 0x170c64140dd8002))) (q (q (w 0xff41ed80dd0393 0x1563e5800100aa 0x1ae407d83650179 0x156000805501bb) (w 0x31220f6c46f048d 0xf6c05b8953116a 0xf6c22181c683e7 0xe7c2228418841f)) (q (w 0x88e09689ba842f 0x374000405580aa 0x242a02ac7cb00aa 0x297c3df40dd9156) (w 0x1545868028846f 0x7be21681ee8053 0x131c6768a350ecd 0x19b433582b70592))))) (q (q (q (q (w 0x26942d886a50bfa 0x19aa11dc63b0b06 0x14e431d823b0182 0x160c4d2819d0b62) (w 0x39943df85070d4a 0xafc4cf85388183 0x20941fc80c118f2 0x30602a80290a0e)) (q (w 0x8ee0098d09021d 0x151c37b84cd1479 0x27e4071424780d6 0x30602a8b0d0182) (w 0x193c3e182bf03d1 0x13141b584ac81c7 0x16c462b884c84c3 0x211422b8923134a))) (q (q (w 0x99e2c186a51096 0x9ee07d83f31d3d 0xfcc44e818b1349 0x6da0c5c58301f6) (w 0x1efc1a983570616 0x26b4133827b0316 0x160c07d83f3113a 0x3b24475418b8fea)) (q (w 0x3b243fb41b78f9e 0x99c0db818b0f9e 0x20320c5c0fb07e6 0x62e2c1818b051a) (w 0x1d1a0dbc8871139 0x89c0f282330676 0x1b1c00b823c83cb 0x1fcc473860903ca)))) (q (q (q (w 0x20bc15c82bb0122 0x3174485831106aa 0x248c0db89ad0122 0x212c47e882f0bfe) (w 0x304014818b0b06 0x292c426401780aa 0x1a9422b8b4103cb 0x15406080290316)) (q (w 0x2a144144233802e 0x9ee542882084cf 0x5c014818b0e6d 0x20c2149c0550182) (w 0x9ec2638eaf03f6 0x8cc07189ad0526 0x62c3528583002e 0x5e02a80c10052))) (q (q (w 0x38e47e85f31205 0x99c0fdc5f30e15 0x34b44d680e3057e 0x62c00b8b9f1dda) (w 0x30402a85830052 0x26b474e8282802f 0xa64bf878b0026 0xa411d82531245)) (q (w 0x25fc40481190182 0x5c02a80fb0f16 0x233c2f9823a8053 0x5c3c5812d0052) (w 0x23b200bc05501f6 0xb9c2af822d0846 0xa62aa81e90982 0x2eb421187cd1d35)))))) (q (q (q (q (q (w 0xa44d68277098e 0x30402a85830002 0x282c42b8865109e 0x5c6508017102e) (w 0x5c42b80fb1296 0x14640618b9a802f 0x1f4014c8e50da2 0x155423884c1165a)) (q (w 0x6ec29486688183 0x1fd43bd8f89109a 0x36ba0c5c055107e 0x245c5cd80990a32) (w 0x1a20f4c4f71372 0x27bc7c4802107c6 0x400b818b03d2 0x1541fc883f1072))) (q (q (w 0x1a605587be8043 0x11c41c9802d1f26 0x1f441fc883901f6 0x20fc01088470856) (w 0x400b80551072 0x842c687148043 0x6ec42d84268157 0x1f448b80c30042)) (q (w 0x62e00b80010156 0x216c0f4c2cb0f7d 0x30c0c588990f02 0x154055807d122e) (w 0x1a7400b80010042 0xa0451680b48157 0x8ce238855b033a 0x8ee3c98179170d)))) (q (q (q (w 0x8ec25a8f011595 0x1f54133c47119ce 0x15405582330f7e 0x7a2055c0170002) (w 0x226469a8781061e 0x15407d818b1f1a 0x3e3409a418b8042 0x8cc3df8e6504ce)) (q (w 0x402a80ab0316 0xc446f740ab802e 0xf8c15b8b6716da 0x1f4c0d5418b8ab6) (w 0x1efc7c481ad1126 0x15400084f70316 0x26b43298021002e 0x194c1a587f50156))) (q (q (w 0x1fd402a80ab135a 0x4c0c240218d7e 0x1a9c09685fd0d22 0x3ec01081210f16) (w 0x1bf438b402180aa 0x8f412381a70dd6 0x2d9c0f7831703d6 0x2104304884d151e)) (q (w 0x20541fc88390f8a 0x2ac19489ac8157 0xfe440a8b411f5a 0x5c01087f500aa) (w 0x2f0c4f640ab83fe 0x3e241b080ac830b 0x1fd402a80ab0f86 0x245c4d640ab8042))))) (q (q (q (q (w 0x39947c480ac8317 0x1fd402a80ab0f7e 0x209428040ab8042 0x8402a80ab1eca) (w 0x1fd40c287c28157 0x15405584410042 0x3ec35581208157 0x25e43488b26815b)) (q (w 0x4c090878b0d4e 0x15407d80210156 0x2ae3298bf28043 0x2d2050c0a10da1) (w 0x2d62ad817913ce 0x2d40c2c9230fd5 0x3b7c4d680550156 0x1fd400b80fb07e6))) (q (q (w 0x264c3f640ab8042 0x2ac35f40b582d6 0x6ae07c88ce8157 0x2720d6c07d175d) (w 0x2cb40d68ad1045a 0x6b607d855508e2 0x1d7428c84c717b9 0x339c3e181ad135a)) (q (w 0x5c3fa80ab0042 0xe8441f41ad8002 0x6b63fa80ab035a 0x2820f4c0551391) (w 0x7be04881eb898e 0x4641298a470159 0x3ec3c5897f1012 0x4b434881ab025a)))) (q (q (q (w 0x7040d681210f16 0x1543fa80210156 0x2ae650802181f6 0x2ac5068bc7028d) (w 0x26b2056c02100aa 0x2b40a3c0c103de 0x215c0558817141a 0x84000801710ca)) (q (w 0x1545e38134802f 0x6ae01080ab141a 0x248c2f982530b81 0x464404897f0356) (w 0x215c05580ad002e 0x15407d802110be 0x240c1468bfa802f 0x240447387f30d72))) (q (q (w 0x2282010c5830c9e 0x8409a40ab9d8e 0x8602a8b0d002e 0x84056c6b90881) (w 0x866508055002e 0x42a0d5c6b9002d 0x6b6295852d0af2 0x70667384710476)) (q (w 0x27bc7f6825513ad 0x5c02a81ab0382 0x2e3c000802119ce 0x1540568ca100aa) (w 0x8bc1084021802e 0x8320e0c8471f26 0xe7407e80431a96 0x3f622080fb0382)))))))) (q (q (q (q (q (q (q (w 0x7060c785ad1c05 0xa343df8b0d01fa 0x70453240fd8b06 0x3f469c883310be) (w 0x1ae4220828d0f7e 0x5c02a80fb0b06 0x17c47e40fd8042 0x194c44689ef1fda)) (q (w 0x4c4d68b8f19ce 0x5c07e80ad0d72 0x219a02fc0550042 0x17c41988651806) (w 0x8400989ad015a 0x2fca010c01700aa 0xa34156405f9a12 0x375400b81ab0942))) (q (q (w 0x8601080550b06 0x3e744a483110569 0x2b642388df120a 0x742010c0210405) (w 0x154586848b0356 0x13c457e40fd8042 0x30c368807d142e 0x25e43e181ad1736)) (q (w 0x3f46738021002e 0x6ac2208b8f0002 0x1244e140fd80aa 0x7be4a789508383) (w 0x6ac010848b03d1 0x211c48d884c83d3 0x6ac106c84b108a 0xafc02c423380aa)))) (q (q (q (w 0x8cc62e805998a6 0x3bb44d681e90122 0x842c1848b0356 0x1f0a0d5c05501fa) (w 0x6b40f741e98042 0x3ae419541ad8aaa 0x87409a81ef81c6 0x1ae40f481ad12f2)) (q (w 0x47c481ab19ce 0x3f4010801700aa 0x1b8c43040018f96 0x16462e820c81fb) (w 0x4c4d6809112f2 0x435c80210f86 0x1ae410c8055002e 0x6101801700aa))) (q (q (w 0x20cc42f80fd10cd 0x861e08b80802f 0x23f202ccea50269 0x3f61e082df0d56) (w 0x209a0d5c00116c9 0x22e436341e985c6 0x2e02106c0d310d2 0x25c4010421992e2)) (q (w 0x87606983388043 0x2dd2119cd0d0355 0x218c73c831113d6 0x218c20b8e78847b) (w 0x18042df882684ab 0x274c12a83870622 0x39cc11e85191512 0x8cc4318e7916ea))))) (q (q (q (q (w 0xc44377423d8002 0x23140698973005a 0x956425890b1a1a 0xf6c1888c37016d) (w 0x9541ed85d30bba 0x212c48586030f7e 0x3434000858111ea 0xbe40d3801e84ab)) (q (w 0xc2c13289730e2e 0x20c45478a53061a 0x3bfc47586030202 0x343400088c711ee) (w 0x8f411982550b8a 0x2ffc4c7401f8f8e 0x3434000801f0202 0x1f1c11e823304aa))) (q (q (w 0x7c1ed82ae803f 0x26ec11e80010b02 0x34341e08058803f 0x34341e08bca80b3) (w 0x1620d3c001003e 0x3f6000801f01fa 0x40409a8eb903d1 0x34341e081a701fa)) (q (w 0x166000801f00b2 0x233441f86e51195 0x1ae4000801f00b2 0x7c66d81aa803f) (w 0x6aa02ccd0d0002 0x7c0ae80590d02 0x3dfc09a401f8002 0x16600083c1003e)))) (q (q (q (w 0x205a07ec01f10cd 0x24745178ac90c7e 0x27141ed877d005a 0x213c0618bfd018a) (w 0x384c53f8cd31066 0x31600f800100b2 0x23941f583b10b11 0xc4c22f8b550b6a)) (q (w 0x205c1328bd102f6 0x3dfc419851f0202 0x21742fa85fb0c76 0x40455a881682f7) (w 0x21541ed85db038a 0x20cc2c080c502f6 0x29fc43280fd1efe 0x400f80591c26))) (q (q (w 0x1640008cd31ac2 0x1ae4465401f803e 0x1f4048818a80b3 0x255c50889ce818b) (w 0x5ee4bd813481fb 0x2a20c5c2b70d9d 0xd4a0d3c75d0a32 0xc442a1418b8316)) (q (w 0x7a608089ba8357 0x2eb4061802d1389 0x7c10142338e3a 0x19450a87fc803f) (w 0x1efc127844b0092 0x8f63018f411ce6 0x412ac01317d9 0x9de35c891284cf)))))) (q (q (q (q (q (w 0x399c00a891511e1 0x303c43d86b90f1a 0x47c094811901f6 0x1ae4385401584ee) (w 0x9ee00a85f50253 0x99a140c3cd0765 0x8f400f80fb02c6 0x3ec084824512fe)) (q (w 0x4b400981190002 0x95400f4163803e 0x26dc13d823d8002 0x58e00f800102c6) (w 0x242a111c223003d 0x3e2212ac84b0d0e 0x58c1118365030e 0x1efa111c23d01f6))) (q (q (w 0x39cc301844b1d32 0x4244bf8f410c82 0x25c46f28daa847b 0x5435c85f51016) (w 0x58c111823d04ee 0x7c00080fb025a 0x25bc4558866802b 0x5400f88330026)) (q (w 0x6cc42b41638002 0x93c65686b900ca 0x2d6422587bf0092 0x58c6698a7f0c06) (w 0x46400a886510ba 0x607d8001003e 0xbf400640158d66 0x1fb446f802e803f)))) (q (q (q (w 0xbe3788b531136 0x233c410865b12f9 0x41c3b540659122 0x10ac4828847020f) (w 0x6960d2889a82c7 0x23520b1c6f102c6 0x6ce41f887304ae 0x20f4111cddd1099)) (q (w 0x23040838904847b 0x34c0a48700820f 0x8f408383f10ed6 0x41e0d98163034a) (w 0x20e445082651621 0x30a4378802f0856 0x5264b68830805f 0x5246ee896d103d))) (q (q (w 0x34040838065005e 0x33ec41c402f802a 0x52669b897c80cb 0x266a083c015020d) (w 0x10ac482871f0802 0x1bc4032845501a6 0x13a448384bc82c7 0xfdc04188ff0ede)) (q (w 0x6966ee864300fa 0x34040d289dd12f9 0x377448288a11bba 0x6960b182230f86) (w 0xebc1da803f0021 0xae414a837d041a 0x24fc1888eaf18da 0x16d429385250da2))))) (q (q (q (q (w 0x25f41aa8239046a 0x1f640008d010cc6 0x20f418888c11172 0xa5c1a94011892a) (w 0x441fb88bf0bde 0x20f418888c1103e 0x223c46388c10292 0xbc6808163034a)) (q (w 0x460838001002a 0xfdc4668e250bdd 0x235446788210c86 0x41c008883f116e) (w 0x22f2008c015005e 0x194111402f9756 0xdf41d583a6820f 0x1f40038567097a))) (q (q (w 0xf9449b84c10a36 0x157c2da864312e6 0x241447587f70856 0x34c24a8d010cc6) (w 0x4d43698bd2800f 0x41c68080070a3e 0x540008011106a 0x1e008802f03be)) (q (w 0xbe0d5888b0179 0x10ac32181111ba5 0x26c448288eb0fee 0x26c4450873d0a3a) (w 0xbc0834111935a 0x24a003c007002a 0x190c6e9806f0ace 0x102c28e803b007e)))) (q (q (q (w 0x23ac3fb842b0eea 0xbe24a8c39120a 0x147c36980fb096d 0x41c1488d01005e) (w 0x2284642815a805f 0x41c01788991136 0x5400381070222 0xc440c540078fb6)) (q (w 0x96c41f8d0111aa 0x3e1409a4007800e 0x1c0088d01005f 0x1be083883c8077) (w 0x340409a81ab0bc9 0x25f4460406f80de 0x54037888f0b26 0x1c0088d010076))) (q (q (w 0xec2d281348077 0x1e6808011000e 0x46021822f05d9 0x2f201dc1791349) (w 0x2efc4e9406f802a 0x1c037837906ea 0x25c63b406f802a 0x67452f838f0e16)) (q (w 0x5438540938b06 0x1f1c04987bf0022 0x1ca037c06f002a 0x62444d407394be) (w 0x54037886b0127 0xaac516406f8f8e 0x2a840df857d0c6e 0x10c034409788e2))))))) (q (q (q (q (q (q (w 0x1acc38581d5005a 0x1a6000809708e2 0x287204bc67b0ab5 0x1efa04bc097074a) (w 0x463df8011015a 0x16641488d01012e 0x1bc03480010d66 0xea034c0070f8e)) (q (w 0x1acc03480110b76 0xa440008d010b32 0x1ca008c7c700de 0xee1bc83730b6e) (w 0xec00886b30125 0x1be2008c0010f8e 0x4d4008803b8cae 0x1acc38540699a02))) (q (q (w 0x1a4003847103aa 0x1be07d8ac70002 0x157a039c35f0209 0x24e01f880f0bce) (w 0x24c380849f1ba5 0x3f94049c6d30a4e 0x10ac46b87e500e6 0x1bc4d685eb0cba)) (q (w 0x435980110f8e 0x220a037cd01026a 0x1acc03789d31daa 0x26b2037c0070002) (w 0x2e5c48b4097978a 0x2b1a056c1030186 0x25c07d80ad10d6 0x44034806f112e)))) (q (q (q (w 0x26ec008c0071a02 0x27fc57b8ed680d3 0x25b403487c280df 0x2ebc56840979a02) (w 0x168421486450216 0x11c457e890d00fa 0x168431c8428815b 0x11c46808afd121a)) (q (w 0x344400341078622 0x24a04bc09700d2 0x20ac41887c11046 0x30a44d68073102a) (w 0x14f468081351036 0x340404b89ad002a 0x5ac0c9401580d2 0x27b442540738352))) (q (q (w 0x7840f880568127 0x5643df824b0442 0x3d1c3a3802d0086 0xf347b98b890816) (w 0xfdc04188fd0eda 0x3f3421586d100fa 0x25e47c88fbd110e 0x1ca4708865513b2)) (q (w 0x1adc35e80fb0102 0x1adc10e40579746 0x208440f881b102a 0x1af404080571f82) (w 0x208204bc28b00af 0x205440d881f08e6 0x15c04b86b70102 0x11ac05740578d7a))))) (q (q (q (q (w 0x8ea04bc4bb097a 0x13044dd88e50a32 0x1af403e847115fa 0x26b4612805707ee) (w 0x29ac6c340af8122 0x44635d808108e2 0x26b40d184c701b9 0x26ec36880c30222)) (q (w 0x2043fd86bd00ae 0x14645cd883a81bb 0x1b442da855f0186 0x1aec4dd80dd00ca) (w 0x309457780570d7a 0x1aec67b4065815e 0x1304298810a81bb 0x11c40148b9b15a2))) (q (q (w 0x30c69a81eb135a 0x22444ec80fb0da2 0x30940578065113e 0xa602b86bd0102) (w 0x317406580730545 0xa202bc65b04ca 0xa604087c30d6e 0x130420f894d04b5)) (q (w 0x1962aa83a30826 0x1f340828a610abd 0x155426d838c80e7 0x1f0a057ca510b2a) (w 0x42e61280cb8102 0x1d1c2b98b011385 0x1a440e681470b9e 0x19c44e283c90fd6)))) (q (q (q (w 0x1c7401680330186 0x339c0658029175a 0x2044bc89ad0216 0x31c08241118f7e) (w 0x26b4048810b19ce 0x7ac42540c78196 0x2044bc80c70222 0x26ec06589ad0122)) (q (w 0x3041ac40c78d7a 0x343c2be8ce7035a 0x31c014810b0102 0x31c0d680c10e52) (w 0x31e085802919ce 0x24401484c700e5 0x31820a3c0cb0223 0x23140a388b70c4e))) (q (q (w 0x25e4063810b0c86 0x32c4d680910102 0x32c08889ac828f 0x14f2088c1471096) (w 0x44441f86271dca 0x32c08589ad028e 0x25cc3ed410b818e 0x1cc03e84e7005a)) (q (w 0x155426080c70196 0x3c12088c0290216 0x139c3a7802d09c6 0x51e2aa807d0106) (w 0x414368802d00c9 0x42c0658111028e 0x3a42032c029018e 0xa408585550982)))))) (q (q (q (q (q (w 0x360403280c7107a 0x2e7a014c6b700ca 0x69c04080290d76 0x196040882f135a) (w 0x63c5b440c78c7e 0x1a943f58923133a 0x2ebc4e2410b8052 0x31c0168a510216)) (q (w 0x36344d680650122 0x31e2f9813c80cb 0xf6c0e4410b8fd6 0xff401480650216) (w 0x21140d38d8080cb 0x26b4032884b018e 0x1aec14f40658052 0xa403285550b06))) (q (q (w 0x2c1413a850c8217 0x42c1ed83b91516 0x42e03285550746 0x339c0d680c11375) (w 0x15a032c0650216 0x2eb4004871d019e 0xa403283a88013 0x196169883880af)) (q (w 0x3bba04bc22d012d 0x155c060c08113c2 0x23040da8902819f 0x99404880088217) (w 0x26b4067810b0bf2 0x1241df40098d4a 0x33e2aa8abd1382 0xa42ca87b90011)))) (q (q (q (w 0x182c426400980ae 0x20f422b88470217 0x15c01480091096 0x15c06040098aae) (w 0x261c31b40c18aae 0x43405e41118056 0x304040829d027b 0x240148057135a)) (q (w 0x51e0fd87ea8183 0xa40608eed0afa 0x2635d87c70012 0x34c57083ff0fa9) (w 0xa40048a830d3e 0x24014806500ae 0x154446740098d76 0x20a2014c7bf0bf2))) (q (q (w 0xb4202bc8210c4e 0x246c6406586f2 0x4c1b340098d6e 0x240a4c7c30183) (w 0x203458681598102 0x58e3308ac482b7 0x1f3410b89b91281 0x20fc60d812b0e5e)) (q (w 0x13dc3e180fb08ae 0x26b40b1816b87b6 0x1af47da87c30026 0x56c3df80090102) (w 0x6260408c5882b7 0x230435e8f611a61 0x2440ad81890bf2 0x4c4d680810f86))))) (q (q (q (q (w 0x26b20adc7bf0012 0x243e1801302c6 0x1adc0ad418b8102 0x2040b187c282b7) (w 0x8820b1c013135a 0x92c0248f5f1d0e 0x4ac39789b90382 0x20fc0b589671836)) (q (w 0x3ec040818b106e 0x13dc0ad80090232 0x1245288cf28257 0x4aa0b5c9bb04da) (w 0x56c004816b0d6e 0xa24698412b8d7a 0x26b404889ab1376 0x5ae04087c30026))) (q (q (w 0x2bcc2f88a870ba5 0x4c4d6804907ae 0x28244b480b08093 0x5ac06980fb0092) (w 0x1f0c00989ad1a7a 0x20fa024c7db0102 0x20f422b88470216 0x368c3ed40b19096)) (q (w 0x2c413280490ae6 0x4c4d686610312 0x56c04080090f86 0x1af435b812b1a7a) (w 0x2c633087208093 0xe64004816318b5 0x12635d86b70092 0x564069c6910fd5)))) (q (q (q (w 0x43406e81588217 0x2032095c0490102 0x7b40e041599466 0x5644dd826d0fd6) (w 0x204086812b018e 0x522063c0490012 0x31c0048081136e 0x2409e81468013)) (q (w 0x42a004c0490102 0xe640248081027a 0x1af43e386bb0012 0x4d435b897a8013) (w 0x31e00486f88093 0x3a0c00480810091 0x2635d8d01018e 0xa8c150827900e1))) (q (q (w 0x41400e8191007a 0xde416e401d8da2 0x1c629785108093 0x2542063c0811a35) (w 0x42e47683d507ea 0x243d682510f55 0x31a095c5550982 0xe2c085812b1812)) (q (w 0x196c4d680a70aaa 0x38cc7c7865f0cc2 0x4ae67c8184818f 0x4aa09ec0090de9) (w 0x31c09a813d12b2 0x3d4c3ed40c781ba 0x31c3e140dd8fea 0x38cc5ca40c78102))))))))) (q (q (q (q (q (q (q (q (w 0x4f60a284ac8257 0x3e2406384410265 0x31e35d86b712b2 0x1f0a0a2cddd103d) (w 0x124063c081018e 0x19842578abe828f 0x243d2888301f2 0x51c3f5883701a6)) (q (w 0x132a063c6bb018e 0x2a44d04147872a 0x2e2054c8e50a32 0xc7438c41499f12) (w 0x56e0cb87be82b3 0x1420b1c1db0f7d 0x87c3df405183fe 0x62612687be82d7))) (q (q (w 0x202a0c5c19d0f7d 0x1143df418f83fe 0x64e10d87be808b 0x20320cbc2410f7d) (w 0x2a8c3df419d83fe 0x6960ff86c28347 0x1efa0d3ccf50f7d 0x35143df41a99a7e)) (q (w 0x6b665187be8357 0x1efa0d9cbdf0f7d 0x7fc7fc41b59e32 0x72675687be837f) (w 0x14ea0e6cd410f7d 0x3a843df41db83fe 0x7ae6f687be83c3 0x1efa0f6cca50f7d)))) (q (q (q (w 0x27a43df41f19902 0x83670a87be83f7 0x1efa10bcbc10f7d 0x33e43df421b92c2) (w 0x87e12487be843b 0x1efa110ccd90f7d 0x366c3df422384e6 0x8e624787be846b)) (q (w 0x1efa11dcda70f7d 0x7e43df40318062 0x8f62a287be83f3 0x132120cd910f7d) (w 0x90c3df404d83fe 0x92619d87be8487 0x1efa125c2850f7d 0x16443df424d9472))) (q (q (w 0x73e0ff81ce849f 0x1efa128cb170f7d 0x4bc3df41b98372 0x75e0eb87be825f) (w 0x2ea0c2c1ff0309 0x7fc01440bb83fe 0x1b603687be8053 0x1efa067c0cf0f7d)) (q (w 0x7043df41ff84a6 0x94e00989ac8383 0x17d412986611859 0x31c00487b30f6e) (w 0x268428140098d76 0x96e02480bc84af 0x5c412942678d76 0x31c004821d0692))))) (q (q (q (q (w 0x17fc23a400984ce 0x198413387eb0012 0x14f2004c0c704a6 0x46459e40c78bf2) (w 0x19438941718026 0x2435b86bb04cf 0x132425440098196 0x14f443640cb8982)) (q (w 0x2635e800884db 0x1ef418884fb0f55 0x9d600086f484e7 0x92c36c42778012) (w 0x9ee03e84be84f3 0x1f2a141c0090d7d 0x5d40fd42858012 0x69c1428a8f044e))) (q (q (w 0xdc449041fb84ee 0x1b34727838f0e1e 0x8a4115830b083e 0x2a3c1a9844b008e) (w 0x247c0c886030e92 0x21343fb88eb11ee 0x210a144c2bf1c66 0x7ec1448eb90562)) (q (w 0xa0c13b8e330b8a 0x2fc20fdcd01050a 0x38cc5f142899c66 0x7ec1448eb903f6) (w 0x5020fdcd01050a 0x19e13c811700ce 0x19c71986e70269 0x2413b828303f6)))) (q (q (q (w 0x1eca0a0c7f51a02 0x5046dd8d1d1102 0x18a0fdc0090002 0x87448940639092) (w 0x7ec05c86b9031e 0x33c405e41fb8282 0x7ee0a081fb0d72 0x2e213cc0090669)) (q (w 0x7ec12a81fb09e6 0x2e435c81408173 0x38cc68082788173 0x4ae0ae812a8283) (w 0x854048803f0795 0x216442b88610f46 0x2c8442b403f84a6 0x2e4359812a83f7))) (q (q (w 0x95600d87308173 0x2e213cc88910e1 0xa0e05c80650e26 0x60a139c2730f75) (w 0x1e8c14887bb152e 0x94c2638e228307 0x2a5c7c787ad0306 0x1e8435c82910f76)) (q (w 0xa0c00480b900aa 0xafc75789ae8307 0xa263fa82850f8e 0x60c141800900ce) (w 0x19c35c828280cf 0xd5c1038b5e80cf 0x60e03382bf0d1a 0x19c42385f90125)))))) (q (q (q (q (q (w 0x81e1ed898a8127 0x806188820114f5 0x24c56285f9120a 0x19c7c782bf1a1a) (w 0x14c4814093850a 0x19c7c780931096 0x24e7c78ac480a7 0x3b9a141c0091066)) (q (w 0x110c48e428b925e 0x21543be83db01ae 0x26b44338f531ad6 0xa0c51584b10516) (w 0x20cc029806710ae 0x2e402a87a310ca 0xa0e02986b90012 0x7920cfc291033d))) (q (q (w 0x212c5a0883908ae 0x60c3fa41e58012 0x2e47c7829103ca 0x19c0cf86050506) (w 0x43a0c1c0530d72 0x24090883f0272 0x1e8c09c8856821f 0x9cc10786a68243)) (q (w 0x80446a419f9012 0x1a3415f819f0272 0x43c04981210c0a 0x60c03380531f1e) (w 0x19e00480b900aa 0x19c3dd813911a5 0x1547c7810f0126 0x1ae40c180090172)))) (q (q (q (w 0x36d2029c04900a6 0x346202ac4ab071e 0x14e0298291021a 0x96a033c667108d) (w 0x33a029c0530d66 0x215a049c0a706ea 0x196c1a040b99846 0x23c2067c0531c96)) (q (w 0x4537410d879e 0x3e442f410f8012 0x2a7473440f990c2 0xa940578aad1436) (w 0x160c2208c2b0cb6 0x21842f9885e8243 0x17cc46d82628273 0x4844d68b790e16))) (q (q (w 0x392c1488a1b0002 0x34b4132832b019e 0x240298c250272 0x48610e8440819f) (w 0x3094220821d019d 0x1ad400040cf80a6 0x233c10e85c08307 0x67e22087eb0be6)) (q (w 0x240cf81831435 0x45455880f683cb 0x34b413281e5155a 0x33c08c8c250882) (w 0x4d2067c0530cb6 0x392c0678201833a 0x692067c65b00a6 0x89407b420f82f2))))) (q (q (q (q (w 0x14c1a0422580fa 0x35c12742639f1e 0x14c0698262849f 0x14c07c40d38f8e) (w 0x233207cc0091f1e 0x38c2f982bf0966 0x14c07c81350882 0x4ca069c0d31f1e)) (q (w 0x43db80530242 0x34e06982010012 0x52071c0f10ead 0x1552078c0090882) (w 0x67c06040f989d2 0x14c7c480d284c7 0x67c09a40d39f1e 0x3e3c0698f890012))) (q (q (w 0x89408a40d380a6 0x46402980090496 0x3e3c10080d2833f 0x5a069c0531f12) (w 0x7ea00bc00900a6 0x24e04980f90216 0x2e6c27480c301c5 0xa446878533015a)) (q (w 0x359a056c009109e 0x15a4056885517fa 0x1e8c049885119be 0x50400b822313b6) (w 0x34c3e380cf0522 0x215c433805310be 0x11bc24940178012 0x24e322853109da)))) (q (q (q (w 0x276c09a40e38382 0xa4400b81c18026 0x2402981391f12 0x42c2608d2a802f) (w 0x7ee42780a70aaa 0x34e42b480ad1e91 0x276c07d81fb19be 0x215c00b8141026a)) (q (w 0x3e24069813910ce 0xa4406787c700a6 0x9542b440ad8012 0x83c4288cdf0462) (w 0x4d44ed80ad0f46 0x3e243e382910282 0x14c09c885f10c2 0x70400b800910ae))) (q (q (w 0x3e2414880090272 0xcac09a401780a6 0x2e3a056c0531f12 0x4c43b340fb80a6) (w 0x4e622080f90263 0x11bc38a8ef10c65 0x57c4e180e30c8a 0x38c706894881c7)) (q (w 0x17cc43f84410012 0x5c09580ad01f6 0x14c06787c701a6 0xa4400482e481c7) (w 0x4c20a0c5f300a6 0x4e44d6814101c6 0x4ac05680fb0be6 0x14c3e380d3002e))))))) (q (q (q (q (q (q (w 0x2b410e86f4815b 0x1c2c02980fb0882 0x38e3548768815b 0x3b0c4e08e950e71) (w 0x13042af8423086e 0xe8c2aa810b00da 0x14c0048015014e 0x1a940958017019e)) (q (w 0xa4433089ad00de 0x1f1c056822301a6 0x2b43e382230dea 0x5407c80e280db) (w 0x26b403689050f6e 0x2b435282230cc2 0x34c3e380090256 0x33143b04015802e))) (q (q (w 0x1f1c00480f900db 0x1b2056c8d501a6 0x1c687810709d2 0x88c71987ad015a) (w 0xcb42f785f3135a 0x233c46682d511aa 0x33c1488009002a 0x5c06980530f8e)) (q (w 0x1c0ce8148800f 0x6745c7401580a6 0x83a036c00700a6 0x402457d40ad8522) (w 0x1c00b822f00a6 0x1f1c117894900da 0x2302036c007002e 0x6c3c885631a22)))) (q (q (q (w 0x2b444d80f10f6e 0x2acc09a8661135a 0x1b448288f90536 0x1f1c0678291002a) (w 0x1c0ce80171f12 0x2400388e300a6 0x5604989c2800f 0x3e24004820104c5)) (q (w 0x1c129866100a6 0x14c7c48132800f 0xa143e381ef002f 0x185443f401b80a6) (w 0x1c35a801a80db 0x6e531885e800f 0x24e7c480c1000d 0x1c0f280c180a6))) (q (q (w 0x484060400780a6 0x24a003c00700a6 0x1e0038053033a 0x35fa049caad01ed) (w 0x67c15f8a990472 0x3060038e110012 0x5e00386b3002d 0x1e8c42b82390551)) (q (w 0x7fc51140cf909e 0x61408c897f1012 0xa240c280cf0182 0x5c00380530522) (w 0x1c35c80090002 0x5e40b989f6802f 0x1c359801680a7 0x5e45989ba800f))))) (q (q (q (q (w 0x9da060c0070f85 0x5745ca40cf843a 0x38e52886d881a7 0x26bc0018ce90f95) (w 0x57c004870b0f8e 0xe1405740e381c6 0x87427540af814e 0x2862078c0e30012)) (q (w 0x1ad413a40f7900a 0x41e07880fb8012 0x5740608dd516c9 0x4ae07881218d6a) (w 0x4ac098c6b51a31 0x4ae0788107034e 0x55c087846108c9 0x1d40f989f10f56))) (q (q (w 0x2410e86b50002 0x3754129801301e2 0x38c3e1818b145a 0x41a03ac12b000e) (w 0x1f0c0c580750126 0x33a03ac0070256 0x273203ac0750d66 0x43db87a31eea)) (q (w 0x37545e680938012 0x33e02480c100ea 0x1c4bd8f9b1705 0x33c03a818f0012) (w 0x3754049807481c7 0x1d1422c409381c6 0x3c4451806681e3 0x38c03a8dd5019e)))) (q (q (q (w 0x33e6bd896e80cf 0x19e049800700ce 0x1d43d9860317e5 0x4003879f1eea) (w 0x180c0bd40938012 0x38e03a8007104e 0x38e071800717b5 0x40402c40f197e6)) (q (w 0x33c078860311ea 0x38c0338075000e 0x20b44e640598126 0x19e0038009102e) (w 0x1d40df83791799 0x26c595409384ee 0x26e049827700b2 0x33e0608bcd04ed))) (q (q (w 0x24c06780dd1115 0x26ec060809b135a 0x268c43340938406 0x1d2071c85f0137) (w 0x33a078cdd50402 0x1d4531809310fe 0x3422083c0c11baa 0x160c083864f036e)) (q (w 0x2f32049c0590126 0x24c060827719ce 0x1d40338c9c8127 0x171402b80070126) (w 0x24c2ab8059000e 0x20a42ff86aa80af 0x1d4003881500ae 0x15cc2d68fd080af)))))) (q (q (q (q (q (w 0x2442a8867159e 0x19e02c80651baa 0x26b403389cd0e15 0x1d403281b103e6) (w 0x15c02c80931baa 0x16431380930d72 0x1ae402b80f10126 0x69202bc7f50126)) (q (w 0x194c4d6817919d6 0x15c13b805900ea 0x8bc675843a80cf 0x20bc43286b91206) (w 0x24c02b80671096 0x9dc03a80070012 0x2f342258ba880af 0x19e1fe8e510fc6))) (q (q (w 0x19c35c826700b1 0x9dc02b80070f86 0x20c202bc00900b2 0x19e40a80599d8e) (w 0x2ea2049c9871a0d 0x1eca026c04d0892 0x38ec3e340f1955e 0x239203ac0750012)) (q (w 0x16d421a843104fe 0x132083c5df0a3e 0x13ac03a404d87fa 0x1acc02b86b50012) (w 0x164415410f80ae 0x1c0048817102a 0x4ae32c866680b3 0x1d2029c5b700a5)))) (q (q (q (w 0x31c203ac0570d66 0x1f2c72889bb0d36 0x1c3e186b50232 0x2402b810f00ea) (w 0x1242cc86be80af 0x1a43e540758012 0x1d422080570012 0x1a637a80c100ae)) (q (w 0x86a03ac1451061 0x105c46a410f812a 0x1c6bd413390e6 0x295460a413980d2) (w 0x13243ab80950172 0x214466f8dd30b6a 0x1a406080570012 0x1cfa0a0c139135a))) (q (q (w 0x1764674860f049e 0x3f9442188970856 0xa1402b80d30cba 0x5160348139135a) (w 0x3f947d88b77112d 0x15c0a280d30cba 0x3952069c139135a 0x4e406080d30316)) (q (w 0x19c40b40d380ae 0x1a467580070012 0x164069406781a6 0x15c055883880b3) (w 0x1d52055c0d30282 0x322441e80d70666 0x1b4c1c4851f0376 0x4e62158009109a))))) (q (q (q (q (w 0x374c0a2cec71fc1 0x2ac0348139012a 0x19c4d6814100b2 0x52c60f414981a6) (w 0xcdc0168037022a 0x4e41178009028a 0x50402c80ab00d2 0x15c7958067135a)) (q (w 0x2ac6e9814901a6 0x4cc41f40378e16 0x1c410800910ae 0x1660908037806e) (w 0x19e3ed8a130fa9 0x302034c0fb006d 0x1a603480ab979a 0xdc35a805919ce))) (q (q (w 0xdc35a806880b3 0xe24188888a806f 0x213c41b8883046e 0xdc1bc83731032) (w 0xde003800900b2 0x400989f11859 0x402b89f50012 0x605580370012)) (q (w 0x1667958b3104a5 0x171c3a789cb1941 0x1ad400387c300d3 0x1e92000c0370002) (w 0xdc00484910306 0x33c409a40ab8002 0x94c44386530732 0x30601b800100ae)))) (q (q (q (w 0x1446de823710f5 0x4ec3ac8c6b005a 0xde412981190006 0x13f2028c86b06e6) (w 0x31ac71382b3005a 0x25616d8095021e 0x21ca038c0d700e1 0x21fa069c13f06fe)) (q (w 0x174313888b1c82 0x1c443880d3046e 0xdd41b9837706f2 0x1d6409f887310d6) (w 0x1440608d01012a 0x220c02b83990156 0x94c00387c3106e 0xdc004884f0232))) (q (q (w 0x30404a8da90002 0x220c1cc80ab00a2 0x4643e18001109e 0x15c0038009006e) (w 0xde035807a8003 0x33a028c1e90fe9 0x1e9202ec0010d66 0x206402b84910022)) (q (w 0x21cc004884f000e 0x18045ca400980ba 0xde411b887b1276 0x21ac003881906e6) (w 0x221a008c05d00ae 0x21cc00081010d66 0x1c6003805d1032 0x16dc4438cf1029d)))))))) (q (q (q (q (q (q (w 0x2467589ad00e2 0x206400080110c0a 0x17402b886b000e 0xbac000c0010d72) (w 0x2611d8000800f 0x2008c97101cd 0x302c0004057993e 0x1c6137800080bb)) (q (w 0x204ac1630001 0x36c00040ab81b2 0x33e17f80008183 0x2069c2fb0001) (w 0xc8c00040d581aa 0x366180800081af 0x74a06dc3070001 0x2f2400040e7800e))) (q (q (w 0x43e193800081f7 0x2090c0071371 0x2c3c000413393fa 0x4ee32380008273) (w 0x209fc1ab0001 0x9ac00041419302 0x5267108000828b 0x20a5c95b0001)) (q (w 0x2cd4000414f836a 0x5760ed800082af 0x20b1caf10001 0x7b40004183985e) (w 0x6ae0f88000833f 0x20dac9470001 0x2d7400041b7860a 0x6fe17080008377)))) (q (q (q (w 0x20e0c20d0001 0x1c5b941a18342 0x76e496800083a7 0x20f2ca030001) (w 0x16c00041ed842e 0x7be110800080b7 0x20f8ccb50001 0x7e400040318062)) (q (w 0x7e66df800083e7 0x20fdc2410001 0x3d400041ff9a76 0x80e121800081eb) (w 0x2106c31f0001 0x664000415582aa 0x7f60fe80008333 0x210bca950001))) (q (q (w 0x6bc000421b849a 0x61288000835f 0x7aa003c0070039 0x2f4008401d8346) (w 0x7ae4bd83408347 0x25c45148f1300f1 0x68e0d180bd0afe 0x68a010c02103c9)) (q (w 0x56c02d4017802e 0x35b43e7415b85b2 0xc2404086f50f96 0x261c0d1817501b2) (w 0x2f45e18971180a 0x2dec0bf8330843b 0x5d40da821d0296 0x2f42bf801702b6))))) (q (q (q (q (w 0x31a200bc1a30102 0x39647538e130c76 0x5c35d817b05be 0x23f20d1c0ab1376) (w 0x185c0d4421d8d12 0x45c00b8581037e 0x8861aa8f20837f 0x2ac0f6818906b9)) (q (w 0x6a2111c0d901b6 0x6fc1118071043e 0x6fe08b80170406 0x7410fcbe90de9) (w 0x2c340d1805c8447 0x8820d1c1bf022e 0x30c4d682270312 0x36c2ac830903da))) (q (q (w 0x378a0f6c57f01b2 0x68c0f6807102fa 0x5c1018117037e 0x2024055800880e3) (w 0x9220d1c0170d76 0x230c6c341bf81ca 0x1bd404881bf0d4e 0x20244bf81090156)) (q (w 0x94c3e181a30d76 0x5c101897b00e2 0x1c4359801680e3 0x68e35b897e80e3) (w 0x46c0a2835d01b1 0x2540e481b50352 0x40432041458102 0x7941e08b8105be)))) (q (q (q (w 0x5c03881450d66 0x16040188340802f 0x3b940f540719a7a 0x36a080c017012a) (w 0x51608080db930e 0x4203acc2900e9 0x75c1b14011812a 0x3620e4c1010d7e)) (q (w 0x7241a041d7930e 0x2fa451241c992f6 0x7ae0618ee503e6 0x7b6081802d0435) (w 0x6843d141f38186 0x7240f581f3189e 0x7245e18017028a 0x7264bd80708343))) (q (q (w 0x19320f5c1790061 0x75c069894b03e2 0x6840e481eb0afe 0x4060a280170202) (w 0x26ea0a2c179027d 0x3e1403841018202 0x7b437a4071802e 0x68604a80db0186)) (q (w 0x12f43ef80a5139d 0x19cc01585ed003a 0x2bfc07580e9021e 0x37c31886371a0e) (w 0x4ec06d81d701a6 0x6842bf8175014b 0x1c6080801700e2 0xdec1e98c430bc9)))))) (q (q (q (q (q (w 0x34c77284ee81a7 0x1c600b8071017a 0x1a9a069c15f0435 0x334c3e480d3007e) (w 0x4b40848a4d12fe 0x1f0c08080170d6e 0x34e03880131e26 0xfc353815f01ed)) (q (w 0x29344bf8cd30f92 0x1adc09680d30212 0x4c3e18f130dea 0xfe080801700e2) (w 0x22dc7a085a502a1 0x36a01fc017007e 0x702038c09503e6 0x6e43d140d38312))) (q (q (w 0x1e7c3de80d3189e 0x1acc01f87f500e2 0x4744bf4071807e 0x25401f80710d76) (w 0x34e2c0813e80e3 0x1c600b80710289 0x384c0ba82bf0285 0xfc09a82df0d76)) (q (w 0x25ec00b80711dca 0x1bdc1348b4681bf 0x205c26884cd0cd2 0x2d3c28f8ddd0866) (w 0x207c418872d0d76 0x1f04411879f105e 0xfc10181bf01be 0x1acc00b80711dca)))) (q (q (q (w 0x16941a240df807e 0x1c400b8ee501be 0xfc10181bf1006 0x5c63040df80e2) (w 0x25ec03880df0692 0x7a401fc03f0d66 0x6601f801911a6 0x53a018c6b30061)) (q (w 0xec09a407182be 0x160401889711a7a 0x5e00b80190d66 0x64c40082cf00b5) (w 0x79200cc15b01f6 0x17200bc03f002e 0x23d201fc0c1012a 0x1740e2875d043a))) (q (q (w 0xac1e485130a32 0x26b455687770ce2 0x5c0aa803f0182 0xfc586896f029a) (w 0xae4dd801702aa 0xac08c8bbb1481 0x5c0aa80c1007e 0x34c556821a8057)) (q (w 0x55401581b3007f 0xfc0a640df802e 0x37c0aa896f1a7a 0x6ca015c0170056) (w 0x4443bb403f82aa 0xac06080090afe 0xd245f6402b802e 0x30400481550056))))) (q (q (q (w 0x3040048bc3002e 0x15c09b402b802e 0x15e12581171376 0x51404a8235002d) (w 0xac01f80df8056 0x5545f640e9802e 0x5c06f80e90692 0xae06f802b1dca)) (q (w 0x55c09985230fa9 0x14401540df8186 0x1760ba805c8057 0x3a64c3817503fd) (w 0x6bc07b40eb802e 0x1be207bc155155a 0xd24630406780ce 0x55478980f70012))) (q (q (w 0x7ba004c0eb002e 0x2ec207bcaad07fa 0x108c45e88bf176e 0x5544d685b51112) (w 0x3a9a080c235038a 0x4047608e5914da 0x26846838155135a 0x3dc2bf8235019e)) (q (w 0x35406180eb02aa 0x3b92067c0170012 0xff455680cf03de 0x4d2067c01701d6) (w 0x34c09f86b30c3a 0x3ac0aa8f130056 0x69c0cf002e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1080977167917899822),(1,1179664),(2,2028481148239097722122056795152409),(3,292188307457485764812016443414),(4,8486511186887767703598),(5,37222805977145244874427908957418020886),(6,2231312664056356490545854004060174),(7,16643973235),(8,8855473083361914675246),(9,1761313),(10,41376907147704256356204393895054917746),(11,1035951072617938990),(12,1121496924005982254),(13,8633940984702653956143),(14,810742502336348206),(15,272377034186566954412201467918),(16,1117024664688574647),(18,4501501008774590324747),(19,279804674422274725315143262222),(20,1080926590181572655),(21,1117019166459052078),(23,1035927978041565294),(24,136904970092590),(27,123315045737123897560793113),(29,15436013683),(31,8634112174271025635374),(34,87420906364974),(36,1925315),(37,15705358451),(38,1013423728699359279),(40,136354878718135),(41,16712081639),(42,571996609173800229522423275542),(43,67707926288475033753206817),(44,8855364963981750296609),(45,136901547188390),(46,106664842969203),(47,1117010367613919342),(48,1040449725315358862),(49,4665484109443462284756901238931511),(50,136355549864131),(51,8486484171882576404502),(52,1121519465538183201),(53,563003285037490208),(54,128657961541743),(55,1121514517802959006),(56,113811064496174),(57,571990863640075441368765554710),(58,72543592885135473153327136),(59,1008913529519079457),(60,15704440942),(61,1010196854678518968820970029081),(63,15089589791725851959306),(64,1581239),(66,8855301930080044179488),(73,1017933376916045938),(74,15771983918),(75,69823546725035202713952406),(77,864756006822346799),(79,131956899324098),(80,542253404097739906864235405334),(82,338961119039771719132051089137363332251694),(83,9187518998432672481474),(84,71032656976035377176051744),(85,14698127515),(86,1040449725314555951),(87,9187518998432672399502),(88,4501514514075176525879),(89,517972787127312463),(90,1080899647851282467),(91,129207382008010),(92,72543814300120753711349792),(93,1085481322737287215),(94,16108052674),(95,170157800778005888907665418252958143086617),(96,14698143899),(98,8080367521303252688919),(99,549501282785091631),(100,391843406231584782),(101,1040445319886348313),(103,569520125554999190592912998432),(105,4766935776983217879396099639590944),(106,10671595675),(107,12953559197),(108,12617924778),(109,13020512410),(110,9150566914004691378208),(111,927828944815628395),(112,13825335343),(113,1053947873840332847),(114,132503030603822),(115,1342130966025822218),(116,14698430623),(117,1035951074295955502),(118,995415378846400626),(119,8302003214299754774583),(120,8486213909725445996574),(121,128650578870327),(122,66497856874319423049252979),(124,1121523315238363289),(125,11611234350),(126,64987585156130857062375566),(129,17594266632206),(130,17594266599438),(131,20771662185251024001710090589385220128),(133,8523382168583600185458),(134,8855491124144945102947),(139,171),(141,132503030833198),(144,10537361498),(145,1117010363520278638),(147,4353895502947090292758),(148,1843312),(149,549502384041812015),(151,833264898251276334),(152,15101083762),(153,10671579226),(154,8188248174),(155,85771571437601),(156,124258908299378),(157,136904365744242),(158,292184982321294113260064595990),(160,1117016964818460786),(163,4464575984433388511257),(164,824252201572737178),(165,103366375325810),(166,1053968770467315830),(170,14429708334),(171,10671579164),(172,2535598341431173753980246311804957),(173,136901479964718),(174,128655880831023),(175,113809185431598),(176,355810211233259546),(177,100616723710066),(180,35),(181,96768433111086),(183,549504033443430435),(184,819742553691848737),(185,1589415),(186,1589419),(187,8892258490609593229343),(188,227),(189,1117019163639890030),(190,1589417),(191,1589421),(192,1589429),(193,846776797584769139),(194,15704383535),(195,15772426434),(197,127005875298350),(198,1008911880251473953),(199,131956831281199),(202,279804674938864631319263182879),(203,97318390079534),(204,8523359626942741372974),(206,131957099716655),(207,129205233991726),(209,1121519463121944609),(210,8523413693780991590447),(211,113812541005870),(212,106664440447022),(213,129204562903086),(214,1085460978416599086),(216,8671010169866900070594),(218,986388935117963421),(219,106114281873562),(221,106114818744474),(222,547234787217611054777789235344),(225,12282224726),(227,8670956116774760235165),(229,8265123229802110042144),(230,13020561454),(231,72544035498868365467181078),(232,1080992567254794358),(233,7986700375),(234,4442367672172428807261992662589454),(235,13020659882),(236,1346594981489491974),(237,120410617757855),(238,123708145270862),(239,117655462592603),(240,720663361889640494),(241,4442367672172428807261993669230623),(242,1499250),(245,16108052526),(250,1080993118353580239),(252,136904835522726),(253,15772180526),(254,1080993118688264238),(256,1080992561617616943),(259,8670956120623520366707),(262,123709756686493),(263,1040449725315596335),(264,495422350444249102),(265,495421800352890894),(266,4169428084752130891790),(267,1040451373777248370),(268,1080992568865374323),(269,1058472368484237358),(271,86871015424026),(273,54408008328318470106382362),(278,977399330331181209),(281,581898014790578422825814851615),(283,1040455772025577518),(286,1013397337668722734),(287,145657470359732989718342727961833950560262),(290,1008911880251703329),(291,123315045831701140211359776),(293,8265006123571105611809),(297,704545),(299,67707889381463989334655002),(300,450657327019011344221692411935),(301,1966315),(302,1117021362663121002),(304,54168434405137640467195697692076589062),(310,963877530829176887),(312,1080950782457413665),(316,981891928868896855),(317,118211594469399),(318,72543150100180579761258528),(320,3948067152569081389070),(323,9187523502030688821363),(327,8634085138373972074527),(336,531455546046595094),(338,8855477611153751400601),(352,1117024656701653102),(363,149741191130541283453327168935843458269218),(371,1116998272919207993),(377,4868288391184540946464508590948383),(394,4169401060405050335257),(397,3800421123141765816351),(407,8855446079355061403737),(411,453131393155261185790444830734),(414,1053962171786944566),(425,35738154893344),(427,35737886392352),(429,1035945574254198894),(437,12027736546106405347334),(439,65893172495472089247703110),(445,1080990366620901488),(448,123709488128120),(452,508942496047685664),(460,16107815023),(473,463918595677175822),(477,75264487744112170787610739),(481,1080969473349263407),(485,1315893708070590905153562187441711967195283462),(489,1035941176207663182),(499,4058720588815833235470),(503,15101091904),(515,596758131334310967687963967512),(518,294662978610349518316584165390),(540,68727396524142),(544,131957100494959),(545,1085494517682487497),(547,1117005965138223182),(551,39881018352019772192298728357137604640),(556,1080990362594361391),(564,1116992771334234222),(566,118211795902578),(568,120410953375858),(576,119303521828896),(579,1121515618656944322),(581,136351656632435),(584,1008913531800895521),(590,35667554839643913395298335),(593,1117010367546867822),(595,968387732358742135),(598,531472590289027094),(602,995415927595483293),(604,118761685803158),(615,15052993577442018426905),(617,294653608033182348305372545055),(619,100063813263414),(629,123158188507169),(634,113259361722383),(639,4501419935184466886730),(647,963870386419859479),(665,616563963184649408843139489906),(670,67077591982135),(672,8302003214303781699735),(681,1035933479626268736),(682,127008090284239),(687,53332220182560),(688,292751570045681678),(701,436879402505281550),(702,129208120270962),(703,15705358563),(704,15436898419),(705,15705333875),(716,16712032450),(718,3837386685927263756335),(719,4464575984431777832985),(722,1035951071812313184),(723,119854485848151),(724,9150666051479267647654),(730,53332488618016),(731,136905372786883),(748,563003285104230429),(752,927827290380312637),(753,563003285641371677),(755,15052993577442018517068),(759,68727396507755),(780,9150593986729276547159),(787,129208120254578),(789,8892344068353730928655),(791,13087203431),(795,124258908258418),(799,963800558974787598),(819,67078129066031),(827,63229301448791),(828,8265123208910852063248),(842,1013417129011322911),(849,436899197003243549),(856,8855256877590492594263),(866,1769933346462318598),(872,17594266632214),(873,508960090381475872),(876,13020282926),(883,15435948079),(886,101),(890,1294366),(892,1884262),(901,1966192),(905,136355549864130),(906,1277980),(908,36272091640008665385730100),(909,1058459725644046478),(914,7919788142),(917,64878367432783),(935,1245208),(963,1008911880117485601),(971,292759816382890001),(974,14942272545964605792262),(988,1117024664487125199),(993,1490998),(997,1572928),(999,13020627127),(1002,1687630),(1005,1785946),(1008,3948067152569081397327),(1013,1917034),(1015,563016478237302816),(1018,2031736),(1020,98967590600828),(1024,98967590625448),(1027,70729761055516557620994074),(1028,1008911880251736097),(1082,1013426478418247825),(1084,8855364983771751915550),(1086,35666890756857258307739673),(1088,67078330392679),(1090,7932978218497321877542),(1092,63229301317719),(1102,1040455773166624962),(1106,4501523518525920698394),(1112,563003285641101341),(1117,1085484072456282306),(1143,292764214429425678),(1145,294663884419202946561789394975),(1156,3579060206901097914393),(1160,2914878323462559227926),(1163,986406526230118514),(1166,986399382491603098),(1173,7195049891709810106382),(1175,72846451641947976141234370),(1185,4501523517975896342554),(1186,409845160357314579),(1198,4464621008333423632416),(1201,1049458018310078580),(1202,16643956851),(1206,67077927714871),(1212,136353804632183),(1213,136354878374007),(1218,1117015867520909405),(1219,1589427),(1220,1013397337400287374),(1222,549504033107746863),(1232,123159933321309),(1233,68727396458543),(1236,4612194960922563051549),(1238,1753174),(1239,124),(1245,1835104),(1250,8670956116774357254286),(1251,8670956122272788218050),(1254,549504033309073455),(1257,14765744323),(1260,1117005969500332110),(1261,963875885588340800),(1264,9150593984536427307062),(1270,67078330368055),(1273,1116992773750186014),(1277,128653062004760),(1280,8855446081551400108064),(1283,864740062561566745),(1286,1116998272918937664),(1287,1117015865104982112),(1291,83566574952471),(1299,113813011087375),(1300,1017933926738968690),(1301,927847083804196911),(1307,8265123215508995563547),(1309,35968457975834282608156703),(1310,123315045737123898165157920),(1311,126458199466099),(1314,1053965465556877359),(1316,7600567523956274872380),(1319,1121523315909517519),(1323,4169401057656271274009),(1325,563012083009683516),(1326,4612235521361185693788),(1332,8855148791199837839390),(1335,1116979576859156510),(1336,9150639008432972570679),(1342,1116976274834137143),(1344,9150296696378989854750),(1350,463901001410535438),(1351,544971292731113504),(1353,7084369463005371957271),(1357,123616354697173141394153506),(1360,1058472920454709362),(1364,1044962122311065646),(1367,67077927714919),(1374,1040449725315760270),(1379,113262718074895),(1382,1117012566570066030),(1385,1067421839351775324),(1387,36574249303445074409349167),(1390,4169256924873861881881),(1391,126458467934310),(1394,74961001739456566415196192),(1395,132506252238926),(1396,9150512907648506642489),(1397,337599989024353938238641815247747604021279),(1406,986407080079573106),(1412,6715263390866586460175),(1413,4390617853758443618327),(1414,15704481907),(1417,1040449725315268631),(1418,571990865300133776570471104535),(1422,127005942538286),(1423,508950743660150798),(1425,481935193746825271),(1428,123614399202678192780468234),(1429,8523377664983972364403),(1430,1040449725517127830),(1432,67077927714903),(1435,824246153319227537),(1439,963800558974787610),(1442,128656685883470),(1443,123617277192009961460531234),(1444,1085494518957400233),(1445,4612194978517701885969),(1446,614088989689740365829577621614),(1447,563003285842886688),(1448,117651435413527),(1451,542264285204920222572702072854),(1452,1085473073916936225),(1453,1053968764830138415),(1458,1117019159613300846),(1461,4169446095851635728398),(1467,4612194978517702271008),(1470,68727396483179),(1474,14362271859),(1475,1117016966630621298),(1478,4169428084752130891850),(1480,1008926173902381086),(1483,83015275634702),(1485,990912328974418034),(1486,292764215570333721),(1488,67078128787503),(1491,3210026233039958564878),(1494,391843406298734606),(1505,1917051),(1510,136352462463135),(1522,128655075270710),(1529,12281888878),(1530,1053955570690605103),(1531,128657893843040),(1545,927848736225615887),(1546,864776896872423488),(1547,8043600154838469697559),(1556,8855364996965891448886),(1565,549502384041549871),(1566,2914833287466285522969),(1568,1044962122311327951),(1573,463918595744325646),(1574,1058460275534569670),(1580,119858982183022),(1584,128657491148910),(1585,1472695771055865862),(1599,1116992773347090489),(1606,510086307918688286936800813088),(1612,122105197422654854925770786),(1616,1499200),(1628,7969961829223346978968),(1631,8855364983772758269967),(1637,67707852753721205614714937),(1643,864795044317896860),(1649,1008892086759727135),(1653,14429905055),(1655,100615985487958),(1665,120410953236594),(1668,136353804116083),(1673,4169256924873861890073),(1674,9150296712868308394014),(1675,1040455773166624934),(1676,16644587634),(1678,123705662242846),(1679,36574175471421786570547247),(1680,8043744285425212391538),(1682,927828394320977935),(1684,355810211233259542),(1688,517963990832963606),(1691,981902378725728346),(1694,14630740083),(1699,4169446099150908809230),(1703,878307490922766367),(1705,4612194984015260295197),(1708,968391028141899890),(1721,127008760971335),(1725,14429708342),(1739,963848939029921823),(1750,1085496716705767622),(1754,1040455772025569327),(1755,1058466322915647630),(1760,119856968982552),(1762,1117015867252736089),(1763,15772237994),(1764,1007731),(1770,1499259),(1772,100615783194655),(1773,9150593986731289804832),(1774,563003285842821152),(1775,508942495779250208),(1776,436899747497443360),(1780,123155771564063),(1794,136355146326136),(1795,4169428079254035619857),(1796,1085494518957351078),(1797,107214665932886),(1805,4612194978516896579613),(1807,4612194984015327404061),(1816,132506587676791),(1818,8486430115490425069607),(1820,128658296397871),(1832,123158188392481),(1833,4058639521273291726862),(1837,129207784317098),(1839,453119302236781511120410304526),(1842,128656685785135),(1843,8486213926217247629345),(1881,995364245313847356),(1890,13960339651),(1898,995357646566055968),(1899,14497276099),(1903,127008023109826),(1906,15705260155),(1907,8043645160598039691296),(1910,9150666051479267893455),(1925,126457662529583),(1929,126458199982199),(1933,594266230811238884687697133593),(1941,131955220668463),(1960,436884901741330463),(1961,4612231007314721300512),(1969,4464548950739385712671),(1971,131957099815024),(1973,131956026073200),(1975,9150512902143969075257),(1985,819742001586921502),(1991,16643973175),(1992,1117012566570098778),(2000,128653464657950),(2010,16107036719),(2015,1035927980054863896),(2026,85772108308513),(2029,927827291655610446),(2048,106113476198430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577935 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x30c09989a11149 0x34c0a640f781aa 0x5c0aa8f13019e 0x1acc05e8ee4819f) (w 0x26ec075802b019e 0x78402b8112819f 0x33c08c80170182 0x44c35b824a80af)) (q (w 0x26b469e80f70232 0x15fc04940d382aa 0x55409b80450436 0xac067805701a6) (w 0x26ec00b800901aa 0xc401f814c8013 0x5542c08a3f1a7a 0x34840fb81a88063))) (q (q (w 0x5d416780310296 0x3a40ad81550f9e 0x2600b802b0012 0x4200bc17501b5) (w 0x6a2008c0090d72 0x862015c5811cb6 0xac4bd80090d72 0x61c00440118022)) (q (w 0xc634188668057 0x2435a80111a31 0xfe03188648023 0x1ad4008802b0041) (w 0x2600486b90012 0x4603e806719dd 0xdbc30c849d13c1 0x207a010c48b135a)))) (q (q (q (w 0x20a4418881b04b2 0x1f0c59f86f48057 0x240e885831dda 0x2c3424580170186) (w 0x1c4c0044045817a 0x18e0c0822280af 0x18a027c04f0db1 0x5c06181cd0236)) (q (w 0x482022c175008a 0x18e58680c3100e 0x1aec5ac80e50351 0x34640ba804500ae) (w 0x62c2d48b1c808b 0x19e004804502f2 0x160c5a481811001 0x114033809501f6))) (q (q (w 0x5e470440938012 0x19c0c5809302d6 0x502033c009008a 0x1140338b1d02f2) (w 0xac7c140458012 0x272015c1d10cb6 0xcc2033cb2b054a 0x2ac0c1817f0d6e)) (q (w 0x1b646cb86f48127 0x160c00480670f86 0x5d402e8093017a 0x24a033c181008a) (w 0x35cc72940938302 0x1bd43f58ac7079a 0x2409087d502e6 0x160c220802b012b))))) (q (q (q (q (w 0x24c69e806703d6 0xae022817500ba 0x76038815f0039 0x11400e86b50345) (w 0x1ad435b8808803b 0x17405e801d00c6 0x1140ba802b04a6 0x74c69b401d8302)) (q (w 0x2ac0bc80a48057 0x1adc4c380d90662 0x740fe817f008a 0x18e0ba80170012) (w 0x75a033c1790129 0x65c02740718662 0x1adc03380710352 0x5c00481fd008a))) (q (q (w 0x74031800102ea 0xae01589ac8003 0x11400081790275 0x602286b3003a) (w 0x6ac0cf814919ad 0x7e4554401d8102 0x56c0b5801d0b06 0xb3c097801902c6)) (q (w 0x24022818b00b6 0x1ad412240198002 0x30c16d8081043e 0x16c167812f0032) (w 0x24000818b008a 0x5540bf81988003 0x1c2004c0090002 0x3540bf81750302)))) (q (q (q (w 0x15c35b8017802e 0x1acc68c40018002 0x1164000c0010012 0x205c56b885e8013) (w 0x200cc85d10ca 0x1b9c017401d96b6 0x112c33c402f8002 0x107c022c4230c56)) (q (w 0x13e0168001138a 0x632017cdc9005d 0x39a02bc6810d72 0x1f22011c02303b2) (w 0x1b42031c16d016a 0x8141504067962a 0x24e0d2800080e3 0x25b204ac6670001))) (q (q (w 0x82c15040a59e56 0x2d632d8a7d08d2 0x1c92067cd290001 0x479580d38cb6) (w 0x84c0f3802281b3 0x10e443340238422 0x36e06c86bb0cb6 0x406d86bb1455)) (q (w 0x178475940db81b2 0xe141ec891d0a2a 0xd5a04bc8a1012e 0x147c34c83171932) (w 0x223c3ce86b91122 0x1f4c4498001012e 0x40c06184471142 0x20c046875b16a2)))))) (q (q (q (q (q (w 0x18147b7810500fa 0x1acc06d80d30d3e 0x1bd406c802f0002 0x29634080a4812f) (w 0x25c02188a10d66 0x29445040d98002 0x29604b80010086 0x227c450868113d9)) (q (w 0x25c000804301b2 0x82435d8ae481b7 0x10c06c80a501b6 0x25e37a8001012e) (w 0x2c3432d8bf50001 0x30ec4824097812e 0x8a052cdc90002 0x15cc22d86290532))) (q (q (w 0x18c4d68093165a 0x224048808d0206 0x196c000810500fa 0x3e447787688047) (w 0x2184575863f10c2 0x42e280230bf2 0x18fa011cdc90cb6 0x8c031c5830126)) (q (w 0x22605a87ca8047 0x25c00080af00c2 0x7d2030c02d005e 0x9846f0408d82f2) (w 0x1b1446786fb0a3e 0xe432d80cd0d6a 0x2443f68001007a 0x23436888c108c2)))) (q (q (q (w 0x2bac05789ad0122 0x406985f910c2 0x37241fe865b0b2a 0x25c011802d014a) (w 0x196c0008201005e 0x2a446940239b92 0x188c12f863b0376 0x15cc260845b0c52)) (q (w 0x6c40498555165a 0x24408189ad0186 0x372432d810500fa 0x18e03186b7014a) (w 0x174403981b7146d 0x24c2aa8abd0982 0x19c06189c50362 0xdac0b78c6280e7))) (q (q (w 0x18641d78497128a 0x1af44d6800b0042 0x30c07f89c500e6 0xff432d859500ce) (w 0xf401c802d1b92 0x1adc000809700c6 0x3724100802f0046 0x1db2005c0010cb6)) (q (w 0x3134311822d0c76 0x120c0d288bb0ae6 0x1acc596840708b6 0x2444d683a30aaa) (w 0x4082807d0106 0x25c0058dc90cb6 0x271c0de4021805e 0x22ec05180b702ce))))) (q (q (q (q (w 0x71c6db844b087a 0x231a011c3db0886 0x26b425684610872 0x13c4e28061071e) (w 0x196c03380c301fe 0xbc04b800b1b92 0x40108033005a 0xbc58980608073)) (q (w 0x22201ec02d012e 0xbc00086b90046 0x8e01e802d012e 0x219c46a8f631215) (w 0x215c7a98864809f 0x3d8c462406190aa 0xf2427f4063916e 0xcc0168045083a))) (q (q (w 0x1145478984808b 0x13c030806308c2 0x24435980230d72 0xe4104803d135a) (w 0x2c6e480010042 0x8600586bb012e 0x291442f8a711ea1 0x41407985ff0412)) (q (w 0x1acc0d289ad0122 0x2c35c80010b06 0x1aec01780970042 0x2e3e186f50016) (w 0x8616c819b00b5 0x8bc0218e5f1a51 0x1fbc54d82468047 0x328201cc903001a)))) (q (q (q (w 0x2c3ea8f2b0046 0x168c02d403d8002 0x1da425e82db050e 0x237c51e84cf0982) (w 0x2643b44045919e 0x237c51e84cf008a 0xd4c5a388cf00d6 0x241444d87ed11be)) (q (w 0x404088610456 0x2642d184bc808b 0x1da2027c4e9050e 0xadc02d804f017e) (w 0x4114822b008a 0x241444d87ed11be 0x7c467808110c2 0x218446f80011e56))) (q (q (w 0x19dc457401f8102 0x1ea022c8f91e56 0x5843b4802500fe 0x4341dd83e7020a) (w 0x2c340008f2b003e 0x241444d87ed11be 0x11401c88f9119e 0x226c4828861119e)) (q (w 0xf446f87ed197e 0x4795800b0102 0x2e5c19b401f817a 0x3cac35a82c0804b) (w 0x7e00f803d0002 0x6d46ef81c505ad 0x2e4418b83190ee2 0x1ef436983891352))))))) (q (q (q (q (q (q (w 0x21e422787bb0042 0x2c3479582910f5a 0x2f43d387af0f32 0x2c04087a3045e) (w 0x1654000801f0f6e 0x2c347958a810d6a 0x3c4000801f017a 0x3cac05e8b0d003e)) (q (w 0xd4a00fc6b30002 0x8a411580bf168e 0x37245d04021806e 0x1f5400f800f0002) (w 0x7e34087bc801f 0x2a01bc9cd0001 0x8bc012403997e6 0x963858ca10002))) (q (q (w 0x9401680af1709 0x1acc005800f0072 0x2012c0390076 0x9635980251f6a) (w 0x2c01287b900bd 0x5740004039801e 0xf60c380508077 0x2c6ea803916c9)) (q (w 0x13046ed4039804a 0x193c6848555125e 0x3422022c6b917e6 0x1142c18bf3113a) (w 0x3c01c80250016 0x2c6ea802516ca 0x1160008fb50073 0xf4027cedf001d)))) (q (q (q (w 0x258a01ec0250016 0x23fc62085550c76 0xf42c18e3911fa 0x17fc3528025001e) (w 0x371a01ec0010072 0x26ea028c3db022e 0x1ae44d689af01ba 0xf4022802500a2)) (q (w 0xe42ff87eb001e 0x345433740258002 0x15546d684c1045a 0x1eaa01cc7bb0746) (w 0xe43d48f5300a2 0x1ef453787ad0c9e 0x2f435986b90f76 0x2c04080250f46))) (q (q (w 0x180c557400f801e 0x3754000800f0f66 0x1ea2007c00b004a 0x1ed42ff804f0cee) (w 0x3c40078001004a 0x9400787b50bfe 0x2e000800b1baa 0x162007c5a704a5)) (q (w 0x9600580011b92 0x28ac01cc0570269 0x2c12986590002 0xe201ec0250d76) (w 0x5dc30282530cb2 0x94005803d068e 0x13ac00540258002 0x6201ec09f0073))))) (q (q (q (q (w 0x1c546ec86b5023e 0xf42c081f504e2 0x9400580390002 0x64055803a8033) (w 0x9401e858103ea 0x338c2fc84388033 0x94c32c800104e2 0x4c103403d8016)) (q (w 0x36d2022c0ab0016 0x12d41cf80450b06 0xf405580d701ea 0x20400581190002) (w 0x6435e8019004a 0x3c00c8081005e 0x3e0008fb50016 0x1aec00786b90071))) (q (q (w 0x6600f800f801e 0x94c32c8a690001 0x1ae400c800f0016 0x1a0409540198072) (w 0x3c80082530f7a 0x2e00c80010016 0x4cc3e586a302ad 0x2ddc4dd400f9376)) (q (w 0x1f6c4d787d50e16 0x26bc70d87d48033 0x7e4dd81570e16 0x196c4108c29001d) (w 0x1740608d3d026a 0x19640e1400f8016 0x3e392800f0016 0x2c02e80c118b1)))) (q (q (q (w 0xbe028803a804b 0x13243988b370ead 0x215c42a8ee71696 0xe6429886110ce) (w 0xe43858dd5006d 0x33ac5c2802f19d6 0x3e012800f0016 0x3c0998ceb03bd)) (q (w 0x47da800b004a 0x960238e50801f 0x94c0608d3d01ed 0xbc034805c805f) (w 0x2b32007c00f0016 0x3c005805d0182 0xe6074800a806f 0x3c0058ceb0245))) (q (q (w 0x3ed401c8d3d006e 0x1f409e400f8002 0x2c3598bcc806f 0xee02e8039801e) (w 0xec06086b31599 0xe601c800b001e 0x26b201ec00101c2 0x1fe468b805301ba)) (q (w 0x6040bf81730df2 0x3044dd817902fa 0x180c01d80458016 0x3c01e80390002) (w 0x2c017803a801f 0x94089400f801e 0x20402e40258232 0x1aec00f402f801e)))))) (q (q (q (q (q (w 0x7e005802f001e 0x17544b28ad30ff1 0x6040bf89a102f2 0x34f406a817502fa) (w 0x3c35b800b0182 0x6940254039805e 0x20400080390b06 0x1c2a007c01f001e)) (q (w 0x222430185f9008a 0x26b400f80010266 0x3e007800b005e 0x7e06a8fd51375) (w 0xe40c288890265 0x40078253005e 0x5c005400f8016 0x1fac06f89ae8017))) (q (q (w 0x26bc6a9870a802f 0x4cc0ab87cb0fd6 0x3c35e800a805f 0x3e04e8aa08017) (w 0x2c000857d00a9 0x214201cc979135a 0xee3d18817187a 0x1d5a01ec0850fe9)) (q (w 0x377c179403b8076 0x11e00581e4808b 0x215c42889090ead 0x11602289ac8097) (w 0x13e3ad82bd1035 0x40258045019e 0x3c28789ad0dea 0x11635982450016)))) (q (q (q (w 0x143c0228dc50071 0x189a007c00b001e 0x3e00780398016 0x9140008ddf0075) (w 0x2ac5cd40458e16 0xc5428c8c150172 0x1e8c42b88510eae 0x12e005870b048a)) (q (w 0x11c457e81d51995 0x305c15e84d680a3 0x33c03e80511b82 0x14600080430016) (w 0x16944138c290819 0x10c02881351476 0x4385822f1e16 0xaf43cf4051809e))) (q (q (w 0x12c02880538e9a 0x116122800f008a 0x1d2a025c2450075 0x245c26080ab0bc6) (w 0x1dbc09a8dc115fa 0x1f400580830ec2 0x38c400089110f86 0xa82028c0011e16)) (q (w 0x206c71a83d30106 0x14600080510eb6 0x1ef43d787990041 0x1e9c3d683570002) (w 0x4d2010c0510e9a 0x1acc63f40519b82 0x12c12280450042 0x225a010c001001e))))) (q (q (q (q (w 0x2c488881b000e 0x49c3d940458002 0x11600080450f3e 0x11402780cf00a5) (w 0x12c010850f1e26 0x860078001048a 0x1f0a01dc03b0001 0x1160008d29142e)) (q (w 0x225c1e98a17000d 0x400580451036 0x399a022c6f5001e 0x1ad4173803f024e) (w 0x94c3e1850f1e26 0x3c01080450026 0x1c2a007c0470002 0x91401d40219bbe))) (q (q (w 0x473280788077 0x1c2c47987c2807f 0x15ec3b640458002 0x283c3e180430caa) (w 0xfc00080450d66 0x12e689870a808b 0x1d6c01d82450002 0x1144ec86b31036)) (q (w 0xec122800f007e 0x1164fd8134807f 0x3c3da89a30f79 0x2027c03f0002) (w 0x13c4f986b30042 0xec3cf82bd048a 0x4a2010c03f0e9a 0x43e587c31a26)))) (q (q (q (w 0x219a01dc0210e9e 0x4732885f16fa 0x494022403f8cc2 0x94c3e18661007e) (w 0x40078e650076 0x46898d1c8077 0x14f201fc79f0e9a 0x1e7c01f82531f42)) (q (w 0x3994010803b0f46 0x3e0238001001e 0x860608ed51735 0x43c380d502b9) (w 0x217c04d80008077 0x1d846898820807f 0x4c0058020809f 0x14e0098dde8043))) (q (q (w 0x15600982bd00e9 0x1543b78b770ebd 0x4c000802100a6 0x4c000804f0e16) (w 0x323400787cb0e16 0x43e5870b0026 0x1d4c4fd853c8043 0x2fdc29e404f94ae)) (q (w 0x2d1429e40539042 0x13e029804f1036 0x13c7958f670d61 0x3cac05e800f0076) (w 0x8601089ad0002 0x8201dc0c116ad 0x2c68c40218d66 0x1ad4010c021009f)))))))) (q (q (q (q (q (q (q (w 0x15401e800080ab 0x15e01086b9007b 0x231202cc0c102e1 0x2b7c342888f028e) (w 0x3e3c09a8253135e 0x1d9202dc0011e16 0x1d6c3b687691a3e 0x16e000825300b6)) (q (w 0x189c02d86b90041 0x3c005805700b2 0x15e3e180550042 0x1f2c3a7804b0f85) (w 0x3c060800102e2 0x3182007c0210d72 0x399401e801312f2 0x154007800100ae))) (q (q (w 0x2c0f280210d72 0x20c32f8006801f 0x1e8c3ab881710ba 0x21f411988548043) (w 0x1d5c40b885713b6 0x7944d680010f46 0x219201ec00b001e 0x1d5c40b885d0b3e)) (q (w 0x79401080008097 0x2b400040218016 0x42c52781e50396 0x1554260800b014e) (w 0x15f40fa4055801e 0x276c06580a080af 0x26b43d1875710ae 0x32c02240598a1e)))) (q (q (q (w 0x16e0ce89ad00a6 0x6746898f671319 0x1d8202ec6610002 0x198402d805d0142) (w 0x2c02b81e5135a 0x2c0f287c30002 0x17c78d874c80bf 0x79402a850f00b2)) (q (w 0x166000800b001e 0x27ec02fc6670ed1 0x176000866100ba 0x3daa02cc6b500b1) (w 0x186000898d1a26 0x40308dc100bd 0x207c43e882080bf 0x1446040618ea6))) (q (q (w 0x1da446f87ed065e 0x18402f85f90052 0x437a8627007a 0x15402c802b135a) (w 0x3182002c00b03ca 0x1640158005033a 0x2c0f2800100aa 0x2c51440058d66)) (q (w 0x20a44d188308053 0x26b4789802100ba 0x405e857f0052 0x1acc002800b03ca) (w 0x860028020807b 0x456e80070ec9 0x1a1433340558016 0x402a881f1062))))) (q (q (q (q (w 0x3f42368cb880ab 0x1cfc02cc71b090e 0x197c4778797005a 0x2c0f28fbf0002) (w 0x1cb4016805880bb 0x79400087970ac2 0x164584405f8016 0x2c0f28001005a)) (q (w 0x15402e805e80b3 0x14202ec00b03ca 0x16401340518106 0x402887c11046) (w 0x14600581e500ba 0x1f0441180590019 0x1740288fbf0106 0x8bc007803d03ca))) (q (q (w 0x63c010800b0e16 0x3637a8001000a 0x20ac3b482bd039d 0x1d345ce879e80a3) (w 0x3c4c028822f00aa 0x22028c0010a1e 0x344c00040099dca 0x247df87c300ab)) (q (w 0x1c2c006800b03ca 0x2c0f2802100a2 0x13c359803d000a 0xe44d1885e800b) (w 0x79400989790002 0x91435a88670016 0x94c000804b000a 0x91435a800b03ca)))) (q (q (q (w 0x17fc2514009800a 0x401c89fb0ece 0x79412286b50026 0x1400481250016) (w 0x3418d8e66801b 0xb9c3e182530002 0x79400282450d6a 0x1637a80090016)) (q (w 0x215c549803b1dcd 0x1f0c3308757140e 0xcbc500400983ca 0x1546e08666801b) (w 0x1acc0008057001a 0x4e00589ad0cc2 0x344c467803b0019 0x1143308001010e))) (q (q (w 0x1ad4004801300b6 0x83c4d686610d66 0x79400287c30002 0x1acc7da800b001e) (w 0x38a004c04f0002 0x79440b885d0cbe 0x242cc80010016 0x4060815c801b)) (q (w 0x72009c0050b32 0x166400480131dca 0x3efc02a800c8027 0x2400986b306f6) (w 0x7943e1800b03ca 0x92004c04f0016 0x2c098400d803e 0x3c0028009001a)))))) (q (q (q (q (q (w 0x260058d02800b 0x2002c6b70009 0x13a003c00b000e 0x30543694005800a) (w 0x1acc027400d90a2 0x2ca2009c0bd001f 0x41421885e701a2 0x37745a786d1128a)) (q (w 0x218443388550122 0x1f2442c881710ae 0x34430401d935a 0xc742188718801b) (w 0x296c2da84c50986 0x276c04880a114ba 0x1a0c00680f9135a 0x2c4308867182a))) (q (q (w 0x4c42f8663000a 0x2e6a006c6b30efa 0x7e055800b0a66 0x276c000801301c5) (w 0x3642b800d003e 0xec4218847f02b1 0x22c42ec8a5d14b6 0x21844338c150d06)) (q (w 0x4c42f86630016 0x1a010c6b30efa 0x217401080ab018a 0x2c42b800d0aa6) (w 0x860f18000801b 0x22642f08fdb1491 0x3e4238870b0042 0x40ce80050016)))) (q (q (q (w 0x26b433080788043 0x86000819d0042 0x134c4d680f91121 0x233c333822f00a6) (w 0x40ce802117ee 0x26340004021800a 0x863598020804b 0xb401980150e91)) (q (w 0x4002800b174e 0xcc00a87408073 0xe43418561005a 0x140058d29168a) (w 0x674330898d0002 0x2c05580c50002 0x1acc010801f135a 0x2f0c014835a802b))) (q (q (w 0x540008e390afe 0x363e18013001a 0x7400280f904f9 0x215c42a88670a3e) (w 0x263200ac00d0002 0x134c3ea401d8056 0x3e4385822f026a 0x3b94000819d000a)) (q (w 0x3b94000819d003a 0x1acc00680150026 0x762a9803e802b 0x25426984a707a5) (w 0x3b94000870b045e 0x1c478401d803a 0x26b40158091012a 0x3400a8ee5003a))))) (q (q (q (q (w 0x2c2c2b040078026 0x1e3598006802b 0x2c41581071061 0x1acc40f88230cc6) (w 0x1c4108829067a 0x1e37a8013001a 0x36702895d1ecd 0x227c5748071151d)) (q (w 0x763e58d29020a 0x1e00580071a31 0x1a00fc0131785 0x4c1474007808e) (w 0x40c28135000e 0x94c3e186610026 0x2c0f286f5000e 0x86018885e800f))) (q (q (w 0x435a86b90019 0x4c0108be5000e 0x8635a8006801b 0x5ea00ac3c30029) (w 0x802014c0011c72 0x1c35c8001001a 0x8400489790026 0x4009801a8013)) (q (w 0x6e010800d141a 0x76000801d0f85 0x3e444ec804316d5 0x356403e801d04ba) (w 0x15c4385842310ea 0x4c00081650d72 0x138c2aa80ed0042 0x2c0048007000a)))) (q (q (q (w 0x4c0068bf48013 0x1427185550002 0x1ae400a401d800e 0x24692801d0f86) (w 0x1400084e30aaa 0x92002c01b000e 0x144bc801b001a 0x1ae40ce40058042)) (q (w 0x1c0098001000a 0x840098028800b 0x1637a800d000a 0x1f0c330801f0269) (w 0x4c00386b9033a 0x11c000800504a6 0x4017815c800b 0x600780bd000a))) (q (q (w 0x2c00086b71a31 0x2002c3770003 0xe0c000400786e6 0x2e1ba80008013) (w 0x2ac4398de903a9 0x2c00080050a2e 0x1e941298160801b 0x1400085170186)) (q (w 0x30c3d280c90016 0x400580050a2e 0x20470f884e801f 0x96c43f800f1032) (w 0x1c2c4358c131116 0x2ac3bf89d30a32 0x2c00280010a2e 0x21cc6f486d2801f))))))) (q (q (q (q (q (q (w 0x145c05589d30a32 0x4e00580050002 0x411b806f00c9 0x1b4200ac00702f2) (w 0x5443680910d2a 0x3c11b88190026 0x21ac28b80c30156 0x1c00087a50e16)) (q (w 0x3e002800b02f2 0x4438868b042d 0x21b42408ed68027 0x421580b104a6) (w 0x1244011884e8037 0x21cc00d88190102 0x1e941cc870b10d6 0x6e000800f0026))) (q (q (w 0x140008541097d 0x4c148826d000e 0x94c013401d8002 0x2cc400fc1690dda) (w 0x20640408139109e 0x1c2c609801b003a 0x3c00987a50732 0x6e00281790002)) (q (w 0x21fc40c8b2310d9 0x6c0fd8237002a 0x4435800f10e2 0x2007c179000e) (w 0x351c43f401b8092 0x21b200ec0010036 0x40ed801301de 0x31c010c00b000a)))) (q (q (q (w 0x76c38580130732 0x21cc0058005001e 0x21c4435870b003a 0x14000800f03b6) (w 0x2cc09c401d8016 0x746bd881910da 0x21c4435801b10fe 0x5e4000800f03b6)) (q (w 0x6200ec00b000a 0x14007801983b6 0x35412b40238016 0x8c08c81130186) (w 0x6c43f83cd0026 0x3c0ed887110d6 0x14000801d005a 0x14f401040258016))) (q (q (w 0x76c0098399004a 0x860058005001e 0x44c08c81530045 0x21b409c89430186) (w 0x13d40108d7b1032 0xf34009801d005a 0x21c4435801b10fe 0x140bc800f03b6)) (q (w 0x206200ec00b0002 0x7411b815504da 0xe6400781db0026 0x2c0bc80070002) (w 0x2214436400f800a 0x64412f8b1f072a 0x1a2c09c88190c6e 0x21ec385886b0d3a))))) (q (q (q (q (w 0x5e40008871001e 0x4e440c4013800a 0x863178000803b 0x3421580130269) (w 0xe64385886b10e6 0x4007887b0042 0x2a3411783ee801b 0x83413c40138002)) (q (w 0x213c00f81951a9e 0x4c40c80810272 0x1c2c4358c13001a 0x1e94007887b0732) (w 0x5a437680050002 0x7ec5e1400d82f2 0x37a42da40138002 0x145c4e980ab0a32))) (q (q (w 0x14005800110e6 0xe640098134803f 0x34007887b0042 0x1400c800d8002) (w 0x1f41e540198016 0x8540168041022a 0x21cc00c811904a6 0x841cc870b10d6)) (q (w 0x76c438800f10f6 0x43768169001a 0x222a00cc00b000a 0x76c011c8710d0a) (w 0x2c0028001001a 0x21b44408380804b 0x21ec01280190e16 0x2a32012c001001e)))) (q (q (q (w 0x452014cc4b0c26 0x54c014802d006e 0x16741ca8e070006 0x34385886b004a) (w 0x3c43d80210032 0x176c43f40258002 0x76c43883b3079a 0x40bc81170016)) (q (w 0x262427a4029800a 0x4e40088029005a 0x946bd881910da 0x3c43d886b0032) (w 0x140bc800d03b6 0x8f2008c00b0002 0x10bc4398003002e 0x21b41e687e1171a))) (q (q (w 0x440fd815510fe 0x21ec00681db10e2 0x4435870b001e 0xa006c0050016) (w 0x9ec6944003835a 0x14435825310da 0x72007c001000e 0x1400086610cb2)) (q (w 0x37a40b0401182f2 0x21ac28b80c30156 0x5e00080050016 0x16dc00d86bb1699) (w 0x18140078495001a 0x43d2801710d6 0x21c4140887a8033 0x304c00780170032)))))) (q (q (q (q (q (w 0x1e9400d887f10d6 0x9ec082400f8002 0x1443682530f4a 0xa00bc001000e) (w 0x34435802d006a 0x40a001c1170002 0x145c06180ab1bd2 0x24aa00cc0050016)) (q (w 0x1aec43d8491046e 0x6443883cd0766 0x21fc0078003002e 0x1e94435800d0036) (w 0x1ae40bc80070002 0x1cac4384003801a 0x6c43f800303b6 0x2c002800110d6))) (q (q (w 0x382c6da887a801b 0x5e400180210022 0x3e0068001000e 0x55443680110019) (w 0xe0008003001e 0x2ec000400d87fa 0x328440c400f8006 0x1c2c3d28bad004e)) (q (w 0x1bb40008017001e 0x34c45c3400f82d2 0x221c40c84c70122 0x3c24886b70102) (w 0x1e94439801910e2 0x140048179002e 0xc000804d0002 0x2c0038003144e)))) (q (q (q (w 0x3e01180008013 0x76c4388ddd1115 0x2c002800110e6 0x5c2118ec4802f) (w 0x77200bc0010006 0x21ec01080170cce 0x94c4368ceb034a 0xc00481db001e)) (q (w 0x5e400680010016 0x6c43f4017800a 0x4409a80010bfe 0x240ed800f002e) (w 0xa002c0050016 0x260028001034e 0x2c00384210005 0xc0038418801f))) (q (q (w 0x2437a40078016 0x5e00d87ea8017 0x57a00cc02d001d 0xe0078003000a) (w 0x4a003c423000d 0x1f425c400f800a 0x21cc2af81050982 0x64005800100ee)) (q (w 0x4e0018009000e 0x23c0458499047d 0x16d408284c510e2 0x1dc439855f003e) (w 0x2c0b4801310da 0x6400086ed002e 0xe0018009000e 0xc000800d15cd))))) (q (w 0x2e0948002800f 0xc00d806d0001 0x842f7888a8007 0x24436801510f6) (w 0x1400b800b0002 0x4d2000c011000e 0x800f0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h67 h69 h73 h95 h126 h128 h184
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577935 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4021,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z1962,(R u63 Z2823 63)⟩,⟨⟨Z517,Z4095,Z517,Z517⟩,(R u82 Z1316 82),(R u34 Z2135 34),(R u63 Z3125 63)⟩,⟨⟨(R Z747 u143 143),Z4162,(R Z747 u143 143),(R Z747 u143 143)⟩,(R (R Z1495 u95 95) u125 125),(R Z2299 u173 173),Z3691⟩,⟨(R u82 Z903 82),(R u98 Z1731 98),Z2538,Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),Z2932⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4113 u126 126),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R Z1366 u155 155),Z2183,(R u63 Z3239 63)⟩,⟨Z781,Z1528,Z2333,Z3868⟩,⟨(R Z966 u67 67),Z1780,Z2623,Z3965⟩⟩,⟨⟨⟨Z319,Z4057,Z319,Z319⟩,Z1211,Z2042,Z2978⟩,⟨⟨Z617,Z4129,Z617,Z617⟩,Z1404,Z2223,Z3317⟩,⟨Z797,(R u63 Z1571 63),(R Z2381 u126 126),Z3913⟩,⟨(R u82 Z1012 82),(R u98 Z1837 98),Z2696,Z3983⟩⟩,⟨⟨⟨Z402,Z4075,Z402,Z402⟩,Z1236,Z2076,(R u63 Z3037 63)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4146,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1438,Z2255,Z3524⟩,⟨Z819,(R u128 Z1650 128),(R (R Z2460 u64 64) u176 176),Z3931⟩,⟨(R Z1074 u69 69),(R Z1903 u69 69),Z2762,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1139,(R Z1979 u167 167),Z2859⟩,⟨⟨Z524,(R Z4101 u126 126),Z524,Z524⟩,(R u82 Z1325 82),(R u98 Z2152 98),(R u63 Z3135 63)⟩,⟨⟨Z751,(R Z4166 u126 126),Z751,Z751⟩,Z1500,Z2309,Z3726⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3953⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,Z1184,Z2017,(R Z2938 u185 185)⟩,⟨⟨(R Z590 u140 140),Z4117,(R Z590 u140 140),(R Z590 u140 140)⟩,Z1375,(R Z2193 u171 171),(R u63 Z3243 63)⟩,⟨Z785,Z1538,Z2345,Z3899⟩,⟨(R u18 Z972 18),(R Z1796 u67 67),(R (R Z2642 u119 119) u123 123),Z3970⟩⟩,⟨⟨⟨Z336,Z4062,Z336,Z336⟩,Z1215,Z2046,Z3001⟩,⟨⟨Z628,Z4133,Z628,Z628⟩,Z1413,Z2230,Z3325⟩,⟨Z807,Z1607,(R u63 Z2392 63),(R Z3917 u126 126)⟩,⟨Z1032,Z1852,(R Z2721 u181 181),Z3987⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2089,Z3087⟩,⟨⟨Z705,Z4150,Z705,Z705⟩,Z1446,Z2259,Z3560⟩,⟨Z830,Z1659,(R u128 Z2475 128),Z3936⟩,⟨(R u18 Z1081 18),(R u34 Z1916 34),Z2783,Z4007⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4032,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1154 u151 151),Z1985,Z2875⟩,⟨⟨Z531,Z4105,Z531,Z531⟩,Z1341,(R u98 Z2161 98),(R u63 Z3139 63)⟩,⟨(R (R Z773 u95 95) u111 111),Z1504,(R Z2324 u111 111),Z3799⟩,⟨Z935,Z1751,(R u98 (R u82 Z2586 82) 98),Z3957⟩⟩,⟨⟨⟨Z305,(R Z4049 u126 126),Z305,Z305⟩,Z1192,Z2025,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z607,Z4121,Z607,Z607⟩,(R (R Z1390 u95 95) u123 123),Z2200,(R (R (R u63 Z3247 63) u64 64) u191 191)⟩,⟨Z789,(R Z1552 u126 126),Z2362,Z3903⟩,⟨(R u82 Z998 82),(R u34 Z1810 34),Z2647,Z3974⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4067,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1222,Z2055,(R u63 Z3023 63)⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1425,Z2240,Z3488⟩,⟨Z811,(R (R Z1628 u64 64) u160 160),(R u63 Z2399 63),Z3922⟩,⟨Z1046,Z1872,Z2745,Z3992⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4084,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2102,(R (R Z3096 u64 64) u188 188)⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,Z1457,Z2268,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R Z2483 u111 111),Z3940⟩,⟨(R u82 Z1107 82),(R u98 Z1937 98),(R Z2805 u126 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4037,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1161,(R (R Z2005 u111 111) u119 119),(R u128 Z2903 128)⟩,⟨⟨Z548,Z4109,Z548,Z548⟩,Z1355,Z2174,(R (R Z3200 u64 64) u190 190)⟩,⟨Z777,Z1515,Z2329,Z3848⟩,⟨Z950,Z1766,(R Z2615 u179 179),Z3961⟩⟩,⟨⟨⟨Z314,Z4053,Z314,Z314⟩,Z1200,Z2034,Z2965⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1395,(R Z2218 u111 111),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z793,(R u63 Z1563 63),(R Z2376 u126 126),Z3908⟩,⟨(R u82 Z1008 82),(R u98 Z1827 98),Z2680,Z3978⟩⟩,⟨⟨⟨Z386,Z4071,Z386,Z386⟩,Z1228,Z2063,(R u63 Z3030 63)⟩,⟨⟨Z654,Z4142,Z654,Z654⟩,Z1429,Z2250,Z3496⟩,⟨Z815,(R u128 Z1645 128),Z2453,Z3927⟩,⟨Z1058,Z1886,(R (R Z2750 u119 119) u125 125),Z3997⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4091,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1290 18),(R Z2116 u73 73),(R u128 Z3114 128)⟩,⟨⟨Z723,Z4158,Z723,Z723⟩,(R Z1473 u157 157),Z2278,Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),Z2512,Z3944⟩,⟨(R u82 Z1115 82),(R u98 Z1948 98),(R u63 Z2815 63),(R Z4016 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4022,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1132,Z1965,(R u63 Z2824 63)⟩,⟨⟨Z518,Z4096,Z518,Z518⟩,(R u82 Z1319 82),(R u98 Z2145 98),(R u63 Z3126 63)⟩,⟨⟨(R Z748 u143 143),Z4163,(R Z748 u143 143),(R Z748 u143 143)⟩,(R (R Z1496 u95 95) u125 125),(R Z2300 u173 173),Z3697⟩,⟨(R u82 Z906 82),(R u98 Z1732 98),Z2539,Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),Z2011,(R Z2933 u185 185)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4114,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R Z1367 u155 155),Z2185,(R u63 Z3240 63)⟩,⟨Z782,Z1529,Z2339,Z3895⟩,⟨(R Z967 u67 67),Z1789,Z2630,Z3966⟩⟩,⟨⟨⟨Z320,Z4059,Z320,Z320⟩,Z1212,Z2043,Z2989⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,Z1406,Z2224,Z3318⟩,⟨Z804,(R u63 Z1572 63),(R u63 Z2385 63),Z3914⟩,⟨Z1021,(R u98 Z1838 98),Z2699,Z3984⟩⟩,⟨⟨⟨Z403,Z4076,Z403,Z403⟩,Z1247,Z2077,Z3071⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4147,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1439,Z2256,Z3525⟩,⟨Z820,(R u128 Z1651 128),(R (R Z2461 u64 64) u176 176),Z3933⟩,⟨(R Z1075 u69 69),(R Z1904 u69 69),Z2767,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1148,(R Z1982 u167 167),Z2862⟩,⟨⟨Z525,(R Z4102 u126 126),Z525,Z525⟩,(R u82 Z1329 82),(R u98 Z2154 98),(R u63 Z3136 63)⟩,⟨⟨Z752,(R Z4167 u126 126),Z752,Z752⟩,Z1501,Z2311,Z3756⟩,⟨(R u82 Z914 82),(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3954⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4046,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1187,Z2019,Z2948⟩,⟨⟨Z594,Z4118,Z594,Z594⟩,Z1381,(R Z2195 u171 171),(R u63 Z3244 63)⟩,⟨Z786,Z1540,Z2356,Z3900⟩,⟨(R u18 Z981 18),Z1799,(R Z2644 u123 123),Z3971⟩⟩,⟨⟨⟨Z346,Z4063,Z346,Z346⟩,Z1216,Z2047,(R Z3016 u126 126)⟩,⟨⟨Z630,Z4135,Z630,Z630⟩,Z1421,Z2233,Z3327⟩,⟨Z808,Z1617,(R u63 Z2394 63),Z3918⟩,⟨Z1037,Z1854,(R Z2722 u181 181),Z3988⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1262,Z2091,(R (R Z3092 u64 64) u188 188)⟩,⟨⟨Z707,(R Z4151 u126 126),Z707,Z707⟩,Z1447,Z2262,Z3561⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u128 Z2477 128),Z3937⟩,⟨(R u18 Z1087 18),(R u34 Z1917 34),Z2789,Z4008⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4033 u126 126),Z184,Z184⟩,(R Z1155 u151 151),Z1988,Z2878⟩,⟨⟨Z536,Z4106,Z536,Z536⟩,Z1349,Z2166,(R u63 Z3140 63)⟩,⟨(R (R Z774 u95 95) u111 111),Z1509,(R (R Z2325 u111 111) u125 125),Z3816⟩,⟨Z940,Z1752,(R u98 (R u82 Z2587 82) 98),Z3958⟩⟩,⟨⟨⟨Z308,Z4050,Z308,Z308⟩,Z1196,Z2026,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,(R (R Z1392 u95 95) u123 123),Z2205,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z790,(R u63 Z1557 63),Z2364,Z3905⟩,⟨(R u82 Z999 82),(R u34 Z1812 34),Z2652,Z3975⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4068,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1224,Z2056,(R u63 Z3024 63)⟩,⟨⟨Z634,Z4139,Z634,Z634⟩,Z1426,Z2241,Z3489⟩,⟨Z812,(R (R Z1629 u64 64) u160 160),(R u63 Z2401 63),Z3923⟩,⟨Z1048,Z1877,(R (R Z2747 u119 119) u125 125),Z3993⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4086,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1282 u73 73),(R Z2112 u73 73),(R u128 Z3109 128)⟩,⟨⟨Z719,Z4155,Z719,Z719⟩,(R Z1469 u157 157),Z2270,Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1689 65) 98),Z2488,Z3941⟩,⟨(R u82 Z1108 82),(R u98 Z1938 98),(R u63 Z2808 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4038,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1167,(R Z2006 u111 111),(R Z2908 u119 119)⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,Z1356,Z2175,(R (R Z3201 u64 64) u190 190)⟩,⟨Z778,Z1516,Z2330,Z3849⟩,⟨Z952,Z1769,(R Z2616 u179 179),Z3962⟩⟩,⟨⟨⟨Z315,Z4054,Z315,Z315⟩,Z1202,Z2039,Z2966⟩,⟨⟨Z614,Z4126,Z614,Z614⟩,Z1399,(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z794,(R u63 Z1566 63),(R Z2378 u126 126),Z3909⟩,⟨(R u82 Z1009 82),(R u98 Z1828 98),Z2681,Z3979⟩⟩,⟨⟨⟨Z391,Z4072,Z391,Z391⟩,Z1230,Z2064,(R u63 Z3031 63)⟩,⟨⟨Z660,Z4143,Z660,Z660⟩,Z1430,Z2252,Z3498⟩,⟨Z816,Z1646,(R (R Z2456 u64 64) u176 176),Z3928⟩,⟨Z1064,Z1892,(R (R Z2752 u119 119) u125 125),Z3998⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4092,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u18 Z1299 18),(R u34 Z2119 34),(R u128 Z3115 128)⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,Z1479,Z2283,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1719 34),Z2513,Z3945⟩,⟨(R u82 Z1119 82),Z1955,(R u63 Z2817 63),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4023,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,Z1968,(R u63 Z2826 63)⟩,⟨⟨Z519,Z4098,Z519,Z519⟩,(R u82 Z1322 82),(R u98 Z2148 98),(R u63 Z3127 63)⟩,⟨⟨(R Z749 u143 143),(R Z4164 u126 126),(R Z749 u143 143),(R Z749 u143 143)⟩,(R (R Z1497 u95 95) u125 125),(R Z2302 u173 173),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3951⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),Z2013,(R Z2934 u185 185)⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1369,(R Z2191 u171 171),(R u63 Z3241 63)⟩,⟨Z783,Z1532,Z2341,Z3896⟩,⟨Z970,(R Z1794 u67 67),Z2636,Z3968⟩⟩,⟨⟨⟨Z334,Z4060,Z334,Z334⟩,Z1213,Z2044,Z2994⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1407,Z2228,Z3319⟩,⟨Z805,(R u63 Z1573 63),(R u63 Z2388 63),Z3915⟩,⟨Z1023,(R u98 Z1839 98),Z2700,Z3985⟩⟩,⟨⟨⟨Z404,Z4077,Z404,Z404⟩,Z1248,Z2083,Z3075⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,Z1442,Z2257,Z3546⟩,⟨Z821,(R u128 Z1652 128),Z2472,Z3934⟩,⟨Z1076,(R u34 Z1906 34),Z2768,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1151 u151 151),(R Z1983 u167 167),Z2869⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,(R u82 Z1331 82),(R u98 Z2157 98),(R u63 Z3137 63)⟩,⟨Z755,Z1502,Z2320,Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2577 82) 98),Z3955⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,Z1190,Z2020,Z2958⟩,⟨⟨Z601,Z4119,Z601,Z601⟩,(R Z1388 u95 95),(R Z2196 u171 171),(R u63 Z3245 63)⟩,⟨Z787,(R Z1548 u126 126),Z2357,Z3901⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3972⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4064 u126 126),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1217,Z2052,(R Z3017 u126 126)⟩,⟨⟨Z631,Z4136,Z631,Z631⟩,Z1423,Z2235,Z3328⟩,⟨Z809,Z1618,(R u63 Z2396 63),Z3919⟩,⟨Z1038,Z1866,(R Z2724 u181 181),Z3990⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4082,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2093,(R (R Z3093 u64 64) u188 188)⟩,⟨⟨Z713,(R Z4152 u126 126),Z713,Z713⟩,Z1455,Z2265,Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u128 Z2480 128),Z3938⟩,⟨(R u18 Z1089 18),(R u98 Z1932 98),(R Z2801 u126 126),Z4009⟩⟩⟩,⟨⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1156,Z1991,(R u128 Z2896 128)⟩,⟨⟨Z544,Z4107,Z544,Z544⟩,Z1350,Z2170,(R (R Z3198 u64 64) u190 190)⟩,⟨(R (R Z775 u95 95) u111 111),Z1510,(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z941,Z1763,Z2594,Z3959⟩⟩,⟨⟨⟨Z309,Z4051,Z309,Z309⟩,Z1197,Z2028,(R Z2963 u125 125)⟩,⟨⟨Z611,(R Z4123 u126 126),Z611,Z611⟩,(R (R Z1393 u95 95) u123 123),Z2211,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z791,(R u63 Z1560 63),Z2368,Z3906⟩,⟨(R u82 Z1000 82),(R u34 Z1814 34),Z2670,Z3976⟩⟩,⟨⟨⟨Z353,Z4069,Z353,Z353⟩,Z1225,Z2057,(R u63 Z3025 63)⟩,⟨⟨Z647,(R Z4140 u126 126),Z647,Z647⟩,Z1427,Z2242,Z3491⟩,⟨Z813,(R (R Z1630 u64 64) u160 160),(R u63 Z2402 63),Z3924⟩,⟨Z1051,Z1880,(R (R Z2748 u119 119) u125 125),Z3994⟩⟩,⟨⟨⟨Z497,Z4089,Z497,Z497⟩,(R Z1285 u73 73),(R Z2114 u73 73),(R u128 Z3110 128)⟩,⟨⟨Z720,Z4156,Z720,Z720⟩,(R Z1470 u157 157),Z2275,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1692 65) 98),Z2499,Z3942⟩,⟨(R u82 Z1109 82),(R u98 Z1942 98),(R u63 Z2811 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4039,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),Z2912⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4111,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R Z1363 u155 155),Z2179,(R u63 Z3237 63)⟩,⟨Z779,Z1519,Z2331,Z3854⟩,⟨Z961,Z1777,(R Z2619 u179 179),Z3963⟩⟩,⟨⟨⟨Z317,Z4055,Z317,Z317⟩,Z1205,Z2040,Z2969⟩,⟨⟨Z615,Z4127,Z615,Z615⟩,Z1400,(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z795,(R u63 Z1568 63),(R Z2379 u126 126),Z3911⟩,⟨(R u82 Z1010 82),(R u98 Z1829 98),Z2682,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z392,Z4073,Z392,Z392⟩,Z1231,Z2065,(R u63 Z3035 63)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4144,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1432,Z2253,Z3505⟩,⟨Z817,(R u128 Z1647 128),(R (R Z2458 u64 64) u176 176),Z3929⟩,⟨(R Z1070 u69 69),(R Z1900 u69 69),Z2753,Z3999⟩⟩,⟨⟨⟨Z512,Z4093,Z512,Z512⟩,(R u18 Z1303 18),(R u34 Z2122 34),Z3117⟩,⟨⟨Z726,Z4160,Z726,Z726⟩,Z1481,Z2285,Z3651⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z2525,Z3946⟩,⟨(R u82 Z1120 82),Z1958,(R u63 Z2820 63),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1136,Z1974,Z2829⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,(R u82 Z1323 82),(R u98 Z2151 98),(R u63 Z3128 63)⟩,⟨⟨(R Z750 u143 143),Z4165,(R Z750 u143 143),(R Z750 u143 143)⟩,(R (R Z1499 u95 95) u125 125),Z2307,Z3706⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3952⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1182,Z2016,(R Z2935 u185 185)⟩,⟨⟨(R Z588 u140 140),Z4116,(R Z588 u140 140),(R Z588 u140 140)⟩,Z1370,(R Z2192 u171 171),(R u63 Z3242 63)⟩,⟨Z784,Z1534,Z2343,Z3897⟩,⟨(R u18 Z971 18),(R Z1795 u67 67),(R (R Z2641 u119 119) u123 123),Z3969⟩⟩,⟨⟨⟨Z335,Z4061,Z335,Z335⟩,Z1214,Z2045,Z2995⟩,⟨⟨Z622,(R Z4132 u126 126),Z622,Z622⟩,Z1412,Z2229,Z3323⟩,⟨Z806,Z1606,(R u63 Z2390 63),Z3916⟩,⟨Z1025,(R u98 Z1841 98),Z2701,Z3986⟩⟩,⟨⟨⟨Z405,(R Z4078 u126 126),Z405,Z405⟩,Z1259,Z2088,Z3081⟩,⟨⟨Z703,Z4149,Z703,Z703⟩,Z1444,Z2258,Z3553⟩,⟨Z827,(R Z1653 u95 95),(R u128 Z2473 128),Z3935⟩,⟨(R u18 Z1077 18),(R u34 Z1910 34),Z2776,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1153 u151 151),(R Z1984 u167 167),Z2871⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,(R u82 Z1332 82),(R u98 Z2160 98),(R u63 Z3138 63)⟩,⟨Z761,Z1503,(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨Z917,Z1746,(R u98 (R u82 Z2583 82) 98),Z3956⟩⟩,⟨⟨⟨Z302,Z4048,Z302,Z302⟩,Z1191,Z2021,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z605,Z4120,Z605,Z605⟩,(R (R Z1389 u95 95) u123 123),Z2198,(R u63 Z3246 63)⟩,⟨Z788,(R Z1551 u126 126),Z2359,Z3902⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3973⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4066,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1218,Z2053,(R u63 Z3019 63)⟩,⟨⟨Z632,Z4137,Z632,Z632⟩,Z1424,Z2236,Z3424⟩,⟨Z810,Z1620,(R u63 Z2398 63),Z3921⟩,⟨Z1044,Z1867,(R Z2726 u181 181),Z3991⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2096,(R (R Z3094 u64 64) u188 188)⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,Z1456,Z2267,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u128 Z2481 128),(R Z3939 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z1936 98),(R Z2804 u126 126),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4035,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1158,Z1997,(R u128 Z2900 128)⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,Z1351,Z2172,(R (R Z3199 u64 64) u190 190)⟩,⟨(R (R Z776 u95 95) u111 111),Z1513,(R (R Z2328 u111 111) u125 125),Z3824⟩,⟨Z948,Z1764,Z2614,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z310,Z4052,Z310,Z310⟩,Z1199,Z2031,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,Z1394,(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z792,(R u63 Z1562 63),Z2370,Z3907⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),Z2678,Z3977⟩⟩,⟨⟨⟨Z380,Z4070,Z380,Z380⟩,Z1227,Z2060,(R u63 Z3029 63)⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,Z1428,Z2247,Z3495⟩,⟨Z814,(R (R Z1631 u64 64) u160 160),Z2435,Z3925⟩,⟨Z1053,Z1881,(R Z2749 u119 119),Z3996⟩⟩,⟨⟨⟨Z498,Z4090,Z498,Z498⟩,(R Z1286 u73 73),(R Z2115 u73 73),Z3113⟩,⟨⟨Z721,(R Z4157 u126 126),Z721,Z721⟩,(R Z1471 u157 157),Z2276,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),Z2511,Z3943⟩,⟨(R u82 Z1113 82),(R u98 Z1943 98),(R u63 Z2814 63),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z2922⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4112,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R Z1364 u155 155),Z2180,(R u63 Z3238 63)⟩,⟨Z780,Z1527,Z2332,Z3866⟩,⟨(R Z964 u67 67),Z1778,(R Z2620 u179 179),Z3964⟩⟩,⟨⟨⟨Z318,Z4056,Z318,Z318⟩,Z1210,Z2041,Z2977⟩,⟨⟨Z616,Z4128,Z616,Z616⟩,Z1401,(R (R Z2222 u111 111) u123 123),(R u128 (R Z3316 u126 126) 128)⟩,⟨Z796,(R u63 Z1569 63),(R Z2380 u126 126),Z3912⟩,⟨(R u82 Z1011 82),(R u98 Z1836 98),Z2694,Z3982⟩⟩,⟨⟨⟨Z401,Z4074,Z401,Z401⟩,Z1235,Z2070,(R u63 Z3036 63)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4145,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1437,Z2254,Z3521⟩,⟨Z818,(R u128 Z1648 128),(R (R Z2459 u64 64) u176 176),Z3930⟩,⟨(R Z1072 u69 69),(R Z1901 u69 69),Z2755,Z4000⟩⟩,⟨⟨⟨Z513,Z4094,Z513,Z513⟩,(R u18 Z1306 18),(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨⟨Z735,(R Z4161 u126 126),Z735,Z735⟩,Z1490,(R Z2297 u173 173),Z3668⟩,⟨(R u82 Z902 82),(R u98 Z1730 98),Z2537,Z3948⟩,⟨Z1129,Z1961,(R u63 Z2821 63),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
