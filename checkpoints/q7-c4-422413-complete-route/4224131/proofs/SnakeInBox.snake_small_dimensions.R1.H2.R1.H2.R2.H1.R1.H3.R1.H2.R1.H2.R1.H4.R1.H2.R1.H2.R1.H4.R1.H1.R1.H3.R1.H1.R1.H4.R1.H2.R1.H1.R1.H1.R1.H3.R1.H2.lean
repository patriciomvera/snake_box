import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2539828 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906349229) (lf 66526963769369) (lf 3408225)) (node (lf 82209907429036952849072140) (lf 35737953558569) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 32437673631771) (lf 7084401006900703232156) (lf 139104933028083) (lf 16107044899)) (node (lf 417827) (lf 15906480331) (lf 3359007) (lf 16241279043))) (node (node (lf 4765048839) (lf 62126769446957) (lf 53332555767837) (lf 3285391)) (node (lf 10403111059) (lf 136902151184553) (lf 139104127639725) (lf 10940022812)) (node (lf 85837127537679366701088780) (lf 12953518240) (lf 1892567) (lf 15369355310)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 3211569) (lf 131955757547606))) (node (node (lf 9597722763) (lf 133603213598867) (lf 1585320401323032608) (lf 3187075)) (node (lf 17044108140563) (lf 103366643761306) (lf 13503521123394619293742) (lf 1335326)) (node (lf 18144022421519) (lf 127008023060679) (lf 139104664527069) (lf 128655075131446)) (node (lf 3825541159) (lf 16309182611) (lf 3473723) (lf 16107044965))) (node (node (lf 1171471) (lf 12685058197) (lf 7047274595) (lf 105562780467216)) (node (lf 1253401) (lf 106115557187765) (lf 1666395641519685682) (lf 11677319203)) (node (lf 53330676293663) (lf 14564270217) (lf 3514795) (lf 12885450816)) (node (lf 129204361715851) (lf 9003002018649834406036) (lf 3342661) (lf 138554169589866)))) (node (node (node (lf 1335431) (lf 3288719375) (lf 136903761928345) (lf 3539297)) (node (lf 936836693155233932) (lf 66524279136281) (lf 129207851638955) (lf 10201186328)) (node (lf 102814874558611) (lf 1581121) (lf 139104933028021) (lf 16643981347)) (node (lf 1466531) (lf 15906611405) (lf 3522847) (lf 1876046))) (node (node (lf 11208351879) (lf 1466419) (lf 12839366271999003951132) (lf 3391859)) (node (lf 14161240211) (lf 1531963) (lf 9298226494919463764140) (lf 105563585773596)) (node (lf 121506840682651) (lf 811075) (lf 2039929) (lf 133052584837166)) (node (lf 56628540137479) (lf 132505178579089) (lf 3408183) (lf 827488))) (node (node (lf 11476787339) (lf 1482805) (lf 1053968771944571042) (lf 3416479)) (node (lf 30238650327059) (lf 35738222026797) (lf 7584161873) (lf 12885426206)) (node (lf 1288047087694561294) (lf 1646665) (lf 139104597410012) (lf 138550679928886)) (node (lf 7046897705) (lf 6241853525) (lf 3375425) (lf 16643981413))) (node (node (lf 43432789811215) (lf 31339772796951) (lf 15638257891) (lf 9664503824)) (node (lf 101715094462613) (lf 103916399665309) (lf 16443662515) (lf 12483584058)) (node (lf 53330676293661) (lf 15772262603) (lf 3244303) (lf 15369502784)) (node (lf 8633913990596238000266) (lf 1540279456911376406) (lf 3440975) (lf 136355683172466)))) (node (node (node (lf 89070240874630) (lf 11142049619144025096206) (lf 14765670602) (lf 3211625)) (node (lf 1543675923) (lf 94300641436780481642561560) (lf 129207784521898) (lf 126454038577176)) (node (lf 12550643867) (lf 1441187618913452064) (lf 9298276040562678857908) (lf 100067235512366)) (node (lf 1384611) (lf 5436465167) (lf 3309861) (lf 16241279054))) (node (node (lf 84122371432583) (lf 63225610002451) (lf 16980353229) (lf 3252619)) (node (lf 10182981059645284720658) (lf 1414163272302936090) (lf 925775) (lf 10469769244)) (node (lf 103914386137229) (lf 1745097) (lf 1693419987324829752) (lf 105565330604086)) (node (lf 127005338443943) (lf 63227757764691) (lf 3178809) (lf 16107044960))) (node (node (lf 13624500363) (lf 7852204085) (lf 860261) (lf 3383707)) (node (lf 47832447049751) (lf 68723570860085) (lf 16175169768) (lf 786462)) (node (lf 18144022470673) (lf 5436416009) (lf 3162371) (lf 117660227125306)) (node (lf 1400875) (lf 14564368595) (lf 3506497) (lf 128658296356966))) (node (node (lf 43432789794823) (lf 1396146124410372118) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 1099011914909499570) (lf 14362001443)) (node (lf 88521223381137) (lf 6241787981) (lf 3326229) (lf 133053792796736)) (node (lf 3020251149) (lf 66526426882133) (lf 3359063) (lf 3020251149)))) (node (node (node (lf 1543626759) (lf 96218677297294) (lf 120960373571738) (lf 3244397)) (node (lf 10134659219) (lf 101717107875993) (lf 139104396091627) (lf 136349643374616)) (node (lf 1286173) (lf 106115490054304) (lf 2039991) (lf 11677581358)) (node (lf 1876137) (lf 53331750412365) (lf 3309863) (lf 14362124374))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 139103053652125) (lf 3449251)) (node (lf 117108525703317) (lf 103916399583387) (lf 876591) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 1711436585663037532) (lf 12214599734)) (node (lf 8486285992611741450374) (lf 16309199059) (lf 3326265) (lf 15435874405))) (node (node (lf 86321394720907) (lf 16443154611) (lf 1908965) (lf 9663963152)) (node (lf 118207768879239) (lf 68723839311925) (lf 1990771) (lf 16107044894)) (node (lf 35736342749209) (lf 14564335817) (lf 3293443) (lf 131953878499386)) (node (lf 102815948431499) (lf 16443449557) (lf 3195205) (lf 138553901154406))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 132506789404873) (lf 85772107743256)) (node (lf 7969822190145161560200) (lf 139101174472877) (lf 68727329415253) (lf 15435874339)) (node (lf 88521156264080) (lf 6241755149) (lf 3391773) (lf 14362001475)) (node (lf 7315365933) (lf 66526426882121) (lf 3539287) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 119311441764505) (lf 3440993)) (node (lf 114909770817679) (lf 35737953558553) (lf 1925227) (lf 102264782405656)) (node (lf 32437673615379) (lf 9298023808194401697964) (lf 139104664576213) (lf 16107462768)) (node (lf 811043) (lf 14832771277) (lf 3408159) (lf 14362001486))) (node (node (lf 9597689991) (lf 35737416572945) (lf 68725987057741) (lf 3309935)) (node (lf 12013723795) (lf 136902151184537) (lf 139104396091597) (lf 95667980976156)) (node (lf 85837127663781805736280084) (lf 106115490054304) (lf 1892535) (lf 126455514972206)) (node (lf 1368103) (lf 53331750395921) (lf 3162419) (lf 133055269191766))) (node (node (lf 11476770955) (lf 8929061901273753084066) (lf 1585320401054597152) (lf 3219847)) (node (lf 30238650343447) (lf 102816283967642) (lf 1974385) (lf 11677319198)) (node (lf 17044242358287) (lf 118210990497927) (lf 139104664527037) (lf 131953610063926)) (node (lf 7046766631) (lf 1089988771796639890) (lf 3506491) (lf 16108003440))) (node (node (lf 17043571204107) (lf 16443220149) (lf 7047274567) (lf 9664315408)) (node (lf 84628054252200188107210772) (lf 106115557187757) (lf 1666395090623021106) (lf 11678277678)) (node (lf 53328528777241) (lf 15638012041) (lf 3547567) (lf 12885540928)) (node (lf 129205167022219) (lf 1761367) (lf 3211591) (lf 133057014022256)))) (node (node (node (lf 1204363) (lf 3154468903) (lf 1117012018962530504) (lf 3195235)) (node (lf 936836693155233928) (lf 66524816023605) (lf 129758144512202) (lf 117657945423896)) (node (lf 10537361555) (lf 35738222010417) (lf 139104664330421) (lf 16644333688)) (node (lf 1859747) (lf 15906480269) (lf 3178789) (lf 15435874382))) (node (node (lf 13355835527) (lf 63225610018867) (lf 12839492372788570325020) (lf 3424627)) (node (lf 14161436819) (lf 32439015923739) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 103914386186389) (lf 630857) (lf 1693419988130267224) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 132505178546321) (lf 3424567) (lf 1876064))) (node (node (lf 13624270987) (lf 4094074931) (lf 1089997568963535010) (lf 3441021)) (node (lf 47830836371475) (lf 35738222026781) (lf 7584161841) (lf 548894)) (node (lf 1288046537603203086) (lf 5436416071) (lf 139104597409980) (lf 105565599039546)) (node (lf 12416524455) (lf 7852466261) (lf 3408193) (lf 16644874360))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 128108608643239) (lf 15369109520)) (node (lf 119309428007063) (lf 139100906021045) (lf 134706483585203) (lf 12886237248)) (node (lf 53328528744465) (lf 13758980235) (lf 3457297) (lf 126456722931776)) (node (lf 1417261) (lf 1540278906820018198) (lf 3457359) (lf 138554706460786)))) (node (node (node (lf 1105927) (lf 11745444006) (lf 120960373571738) (lf 3228009)) (node (lf 1812111379) (lf 106115288719541) (lf 1941613) (lf 128653061865496)) (node (lf 12550627475) (lf 1441187618913386528) (lf 2040051) (lf 102266258800686)) (node (lf 1482915) (lf 5302181903) (lf 3326245) (lf 16643981390))) (node (node (lf 110511187370119) (lf 92484965266054652776169490) (lf 14832738461) (lf 3375481)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 925743) (lf 15369207836)) (node (lf 121508719730837) (lf 1745101) (lf 16712016057) (lf 12214362166)) (node (lf 100617059360903) (lf 63227757748243) (lf 3211577) (lf 16241279072))) (node (node (lf 15944059559947) (lf 12416622771) (lf 893029) (lf 83572547584016)) (node (lf 100615582834835) (lf 33539064438813) (lf 132506990739664) (lf 1875998)) (node (lf 35736342749213) (lf 7047159881) (lf 3187075) (lf 12483035194)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3522881) (lf 131956831289446))) (node (node (lf 43433863667727) (lf 12416639155) (lf 1908841) (lf 133050571571216)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 2007157) (lf 14362632278)) (node (lf 106113677893785) (lf 7315529805) (lf 3490073) (lf 136352327729216)) (node (lf 7315234859) (lf 53332287348809) (lf 3408215) (lf 7315234859)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 14094516378) (lf 3309933)) (node (lf 10403094675) (lf 106115288703129) (lf 132507057873101) (lf 138548666662936)) (node (lf 33537319477275) (lf 12953551032) (lf 1990887) (lf 117659421818926)) (node (lf 1482925) (lf 53331750412361) (lf 3244331) (lf 15369683030))) (node (node (lf 1006739467) (lf 133603213615283) (lf 53332555735073) (lf 3473785)) (node (lf 954848893111279762) (lf 102816351084699) (lf 843855) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 43435608825863) (lf 1711436585663037500) (lf 12214640694)) (node (lf 8486322021408760414342) (lf 14295916691) (lf 3359035) (lf 15436914790))) (node (node (lf 95118293082253) (lf 12685090997) (lf 1941733) (lf 10939924496)) (node (lf 118209782161559) (lf 68723839311917) (lf 64329148424243) (lf 16241279006)) (node (lf 53328528793625) (lf 15638077641) (lf 3326211) (lf 133053390143546)) (node (lf 129205167038635) (lf 16443482325) (lf 3227973) (lf 131957099724906))) (node (node (lf 79174434898054) (lf 1515577) (lf 132506789404841) (lf 10200793112)) (node (lf 1269787) (lf 139101174472861) (lf 68727329415221) (lf 15436374118)) (node (lf 105563922071696) (lf 7315496973) (lf 3440925) (lf 786499)) (node (lf 12684992683) (lf 66526426882073) (lf 3244381) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 119311441666201) (lf 3490145)) (node (lf 720655664502898824) (lf 66524816023607) (lf 130307900334251) (lf 105563317338136)) (node (lf 32437673615371) (lf 9298010295745849426076) (lf 139104664576181) (lf 16241279011)) (node (lf 1368227) (lf 15906513101) (lf 3440927) (lf 786510))) (node (node (lf 10134560903) (lf 62126769446953) (lf 53332555702301) (lf 3482023)) (node (lf 14161207443) (lf 9150449853405433594024) (lf 139104396091565) (lf 100066027552796)) (node (lf 85837127663781805736280076) (lf 581699) (lf 1761463) (lf 128654538260526)) (node (lf 30239724199943) (lf 53331750363153) (lf 3309875) (lf 136353804124246))) (node (node (lf 13624254603) (lf 8929043885775664726162) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 47830836387863) (lf 1548349) (lf 7584194665) (lf 12214255646)) (node (lf 1288047087694594070) (lf 127007083520135) (lf 139104664395965) (lf 133053121708086)) (node (lf 3825606697) (lf 1744981) (lf 3522875) (lf 16241279077))) (node (node (lf 17043571204103) (lf 9002857885867424759956) (lf 7047274535) (lf 117657408552976)) (node (lf 84628054252200188107210760) (lf 106115557187741) (lf 16443662563) (lf 12214255651)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 3383707) (lf 117660629778496)) (node (lf 6862972516324592599178) (lf 1540279456911474758) (lf 3457353) (lf 136355548954736)))) (node (node (node (lf 1335435) (lf 3154468879) (lf 14832787611) (lf 3309923)) (node (lf 936836693155217544) (lf 66524816023593) (lf 129758144512170) (lf 10201333784)) (node (lf 102814874558603) (lf 35738222010401) (lf 9298276040563618513076) (lf 16912449571)) (node (lf 368675) (lf 5436465223) (lf 3195173) (lf 15704342606))) (node (node (lf 11208417415) (lf 63225878454323) (lf 16980353237) (lf 3506547)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 925803) (lf 10469621788)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 1693419988130267192) (lf 138550143057966)) (node (lf 100617059377319) (lf 114912656949392) (lf 3506487) (lf 15435874400))) (node (node (lf 11476885643) (lf 4094107701) (lf 1089999767986790562) (lf 3506557)) (node (lf 30238650327047) (lf 68723839311931) (lf 7583965233) (lf 639006)) (node (lf 1318945) (lf 7047028807) (lf 139104597278908) (lf 12482797626)) (node (lf 15637749927) (lf 6241820693) (lf 3440961) (lf 16912449637))) (node (node (lf 43432789794827) (lf 1396146674501828630) (lf 15638257831) (lf 126453501706256)) (node (lf 101715094446217) (lf 103916399599773) (lf 16309313747) (lf 639011)) (node (lf 53330676293657) (lf 15772246155) (lf 3178773) (lf 128655746220096)) (node (lf 3288703019) (lf 1777753) (lf 3277139) (lf 138555109113976)))) (node (node (node (lf 1006706695) (lf 11745443982) (lf 14765670554) (lf 3309929)) (node (lf 5570256915) (lf 106115288719529) (lf 68726792233005) (lf 131951596797976)) (node (lf 12550627467) (lf 1441187618644951072) (lf 2040039) (lf 105564793733166)) (node (lf 1417385) (lf 12322785372643846045710) (lf 3162407) (lf 16912449614))) (node (node (lf 92919001391241) (lf 92487031301390908245950482) (lf 16980353181) (lf 3408249)) (node (lf 117108257235091) (lf 103916399648939) (lf 876647) (lf 126454307012636)) (node (lf 121508719730829) (lf 125358554317000) (lf 1121530463204868280) (lf 12214452278)) (node (lf 127005875364007) (lf 12470386349580669698066) (lf 3277113) (lf 16643981408))) (node (node (lf 24740957921293) (lf 12685058227) (lf 958565) (lf 85771570872336)) (node (lf 118207768879251) (lf 68723570860077) (lf 16175169744) (lf 15435874334)) (node (lf 53328528793629) (lf 99135754527527676485877768) (lf 3195139) (lf 126456320278586)) (node (lf 102816082665643) (lf 16443416787) (lf 3547567) (lf 133056342933606))) (node (node (lf 81605370723237347941498886) (lf 12282388647) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 7969822186296669536392) (lf 139101174472885) (lf 68727597867123) (lf 786467)) (node (lf 106113677893777) (lf 5436448781) (lf 3522841) (lf 138551351017536)) (node (lf 3288702989) (lf 66526963769431) (lf 3424599) (lf 3288702989)))) (node (node (node (lf 4764852231) (lf 35737416622097) (lf 1810525) (lf 3342701)) (node (lf 12013707411) (lf 136902151184565) (lf 132507057873069) (lf 10469228572)) (node (lf 51129505521691) (lf 106115490054304) (lf 1990871) (lf 11677728814)) (node (lf 1876141) (lf 62128917192783) (lf 3309867) (lf 126458199326806))) (node (node (lf 1812062219) (lf 102816619585683) (lf 1585320401323098192) (lf 3506553)) (node (lf 954862087519248530) (lf 103366643826858) (lf 843823) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1711436585662906428) (lf 15369420854)) (node (lf 1384489) (lf 16309215443) (lf 3391803) (lf 15704342629))) (node (node (lf 112710479126669) (lf 12416622741) (lf 2007269) (lf 95667175669776)) (node (lf 963853893275631750) (lf 68723839311901) (lf 1666395641519816786) (lf 16643981342)) (node (lf 35736342749201) (lf 14027399305) (lf 3350935) (lf 136351925076026)) (node (lf 102816082649227) (lf 14832803989) (lf 3260741) (lf 133056611369066))) (node (node (lf 1187857) (lf 35737953558581) (lf 136905372803241) (lf 10200834072)) (node (lf 17044376608787) (lf 139100905971869) (lf 68727597867093) (lf 15704342563)) (node (lf 319523) (lf 14027432139) (lf 3490077) (lf 15435874371)) (node (lf 15906218155) (lf 66526963769429) (lf 3318163) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 26941189316623) (lf 136903762026649) (lf 3514795)) (node (lf 7674566190327676371080) (lf 66524279136297) (lf 130307900137643) (lf 10201096216)) (node (lf 10404224881745549475850) (lf 9298023808193998979228) (lf 139104933028053) (lf 16241680498)) (node (lf 1400995) (lf 14027432077) (lf 3490079) (lf 827470))) (node (node (lf 10134610055) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3359091)) (node (lf 12013756563) (lf 9150418326558640242840) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 85837127663781805736230924) (lf 680003) (lf 1117025763931635894) (lf 131953073193006)) (node (lf 56628540203047) (lf 62128917192721) (lf 3359031) (lf 138552827412566))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 133606435250403) (lf 3391869)) (node (lf 47832447000599) (lf 35738222026805) (lf 7584194609) (lf 12482723870)) (node (lf 1288047087694594062) (lf 117661167575174) (lf 139104127525053) (lf 136351656640566)) (node (lf 7046832169) (lf 6241820755) (lf 3350935) (lf 16242221170))) (node (node (lf 25840603766799) (lf 1499191) (lf 6912794663) (lf 9664462864)) (node (lf 84122774184073) (lf 139101174472891) (lf 16443662547) (lf 12215148598)) (node (lf 53328528777233) (lf 1663051) (lf 3178765) (lf 12885688384)) (node (lf 8633859947400709554314) (lf 1540279456911474710) (lf 3359055) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 3154436111) (lf 14832722075) (lf 3342691)) (node (lf 1204243) (lf 66524816023577) (lf 129758144315562) (lf 10201374744)) (node (lf 10537361547) (lf 1441187618913452080) (lf 9150688575524852891828) (lf 16912769148)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 3227941) (lf 16107044942))) (node (node (lf 1122313) (lf 63225878470707) (lf 14832803997) (lf 3539315)) (node (lf 1220629) (lf 1414163272303001626) (lf 925799) (lf 117658213859356)) (node (lf 121508719763613) (lf 1679561) (lf 1693419988130136120) (lf 102266795671606)) (node (lf 96218610196615) (lf 1728595) (lf 3522871) (lf 15704342624))) (node (node (lf 13624369291) (lf 3825639445) (lf 827491) (lf 3539325)) (node (lf 47830836371463) (lf 33539064504349) (lf 132506990739664) (lf 14362001438)) (node (lf 18144022470681) (lf 5973352521) (lf 139104060407996) (lf 12482887738)) (node (lf 15637881001) (lf 7852433429) (lf 3473729) (lf 16913309820))) (node (node (lf 25840603750407) (lf 1396146674501730326) (lf 15504007335) (lf 128652524994576)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 16309313715) (lf 1335374)) (node (lf 53330676293649) (lf 128656552321162) (lf 3277077) (lf 131954281152576)) (node (lf 4094009387) (lf 53332287348821) (lf 3342675) (lf 4094009387)))) (node (node (node (lf 2617319431) (lf 11745411214) (lf 14765605018) (lf 3342697)) (node (lf 5570453523) (lf 106115288719513) (lf 110016382146554406048989228) (lf 133051108442136)) (node (lf 837755303000948874) (lf 106115557171361) (lf 2040023) (lf 11677491246)) (node (lf 1482921) (lf 1712209) (lf 3211559) (lf 14362083414))) (node (node (lf 110511187435657) (lf 102816619602099) (lf 139103053717661) (lf 3424633)) (node (lf 99516339658901) (lf 103916399648923) (lf 876623) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 1630279) (lf 2072701) (lf 117659958689846)) (node (lf 127005338427527) (lf 118211795902611) (lf 3309881) (lf 16912449632))) (node (node (lf 9887797121271134789642) (lf 12148170901) (lf 1876195) (lf 9663922192)) (node (lf 100615582834823) (lf 68723570860061) (lf 16175136976) (lf 15704342558)) (node (lf 18144022437905) (lf 14027399367) (lf 3227907) (lf 128655343566906)) (node (lf 129204361732267) (lf 14832836821) (lf 3178821) (lf 136354877866086))) (node (node (lf 96216999387275) (lf 12282290327) (lf 136905372803303) (lf 138548129792016)) (node (lf 7969822190145161576584) (lf 106115557073053) (lf 66528306159669) (lf 1335392)) (node (lf 106113677861009) (lf 7315628109) (lf 3244315) (lf 639043)) (node (lf 7315267629) (lf 53332287348761) (lf 3490135) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 35737416605713) (lf 68725987057749) (lf 3211631)) (node (lf 14161191059) (lf 106115288604825) (lf 139104127639757) (lf 10469269532)) (node (lf 51129237069845) (lf 12953551008) (lf 1990839) (lf 11677769774)) (node (lf 1876149) (lf 53331750412305) (lf 3359023) (lf 128657222615126))) (node (node (lf 2885902347) (lf 133603213631667) (lf 1585320401323098144) (lf 3539321)) (node (lf 1237015) (lf 103366643826842) (lf 647215) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 1711436585126035516) (lf 126456051843126)) (node (lf 3288670247) (lf 14430134419) (lf 3440955) (lf 15705350250))) (node (node (lf 918828892453707914) (lf 16443187381) (lf 1892455) (lf 100065222246416)) (node (lf 963870385950048390) (lf 68723570745373) (lf 1666395641519816754) (lf 16912449566)) (node (lf 53328528793617) (lf 15638143177) (lf 3449251) (lf 138550948364346)) (node (lf 129205167055019) (lf 16443416725) (lf 3293509) (lf 136355146301546))) (node (node (lf 44533509398543) (lf 66524279136309) (lf 132506789159081) (lf 95667712540696)) (node (lf 17044376608779) (lf 139100905906333) (lf 68727597867061) (lf 15704809578)) (node (lf 352291) (lf 14832738507) (lf 3522845) (lf 15704342595)) (node (lf 12684992653) (lf 66526963769417) (lf 3375457) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe25784b10f15 0x1c8a3f8c3590669 0x1c9a3f9c7d30966 0x1fce3f984af097a) (w 0x17243fac6510b01 0x174a3fcc1450fef 0x1fee18a85d38ac6 0x161c18a85610ba1)) (q (w 0x1ffe31c86368ffb 0x158c31f48018b9a 0xcd2401c5890a5e 0x19442cf4805880a) (w 0x18dc31c86028b3f 0x20262978443100f 0x17fa405c1610885 0x1944319480d8fea))) (q (q (w 0x157c31b852e901f 0x16ee32885ba8c6f 0x204636c83a70cad 0x1fc2407c80f0b4d) (w 0x158c2c4481386fa 0x205616586b88b13 0x205e36181df0d8d 0x206625684b50fa5)) (q (w 0x206e0b0815d0ccd 0x20760c482410021 0x8d42c586410b45 0xa141354235831e) (w 0xc3e166830e8b47 0x207e10a804b091d 0x20860ad80c30291 0xab4411c5bb0b91)))) (q (q (q (w 0x20960b082cd0622 0x176a413c499099d 0x10a419685fb0c62 0xc4c3fb81488853) (w 0x20ae14d81a09053 0x20b62b786210bb9 0x20be32386490c01 0x1912418c6f30021)) (q (w 0xbec36f48338aca 0x181c30248358d92 0x110441bc5d10c0b 0x17ae31285ea9073) (w 0x16022afc55f0b55 0x203422045819066 0x191c32485ca8b57 0x16f632485bc9067))) (q (q (w 0x1c3c008483b8b06 0x1bae3758010907b 0x4237bc6f70021 0x20b405846e98dd2) (w 0xbe418f482d865a 0x20ae14f882a907f 0x84a402c4031009 0x20dc1894841836a)) (q (w 0x169e32885a69087 0x1722422c8010a5d 0x15842d648478b4e 0x212e2c3826f1093) (w 0x16142fac6390be9 0x17c2427c3e9109b 0x214631985f18ca2 0x9c2429c55f0b09))))) (q (q (q (q (w 0x37a42ac5871092 0x1b9c00840df8142 0x1cdc14287a48dcf 0x10c419a48578eca) (w 0x1cdc1fa874690b3 0x17c42ff485b8e72 0x191e324864690bb 0x1ed22b0c5610b0d)) (q (w 0x161e39c8767050a 0x63c2d986430b19 0x1f3c387882a8b67 0x68242fc2e305ce) (w 0xcb2379c79b0de6 0x62415e48618bae 0x11742a54863830e 0x218c415886588b6))) (q (q (w 0x1f3c38781a090c7 0xa6c14f88630e1f 0x1b6425886cc8f9f 0x63c2ae859290cf) (w 0x164e05284148abb 0xafa434c2e30635 0x77c109486b85ce 0x111e223848c90db)) (q (w 0x2f22f3c6510bcd 0x4ce13083dd0266 0x1b5a437c84f0291 0x1b32438c6d9095a) (w 0x1b5a439c6d50976 0x1afa43ac6cd096e 0x1ad243bc2cd0596 0x1d8a43cc7550596)))) (q (q (q (w 0x1ff40a4487b897e 0x21fe371801090fb 0x22063c184bb0f39 0x6e2377c6ef0021) (w 0xd6c24041b9830a 0x1f6a441c4d509a2 0x85a442c4b5095e 0x40435a4887835a)) (q (w 0xaf2444c7550daa 0x135a445c2e1046e 0x1c9a446c35906be 0x1c92447c7db0972) (w 0x223e44784b3095a 0x224638d83f50e55 0x224e38e84b90f5d 0x22560ca819b054d))) (q (q (w 0x16fc315c6390c55 0x225e08881788c73 0x10e02180490109 0xc42328c6510c4d) (w 0x19242d448999066 0x73c1b2489b8c52 0x12a622d84a8913b 0x227e290851d0fa9)) (q (w 0x227c3ce851b0f45 0x94c12d82be913f 0x228e41182ae9143 0x14b2452c6410aa1) (w 0x13d436e48a788e6 0x18a632486289153 0x137a455c6510c65 0xe22b2c5650c4e)))))) (q (q (q (q (q (w 0x14843d2462786c2 0x145c3ce48ad8fae 0x1b7a456c8ad0a2a 0x154400148a99152) (w 0x18dc32545518aa6 0x18de27a84e08aa7 0x22be137880f0a61 0x6540cb83050635)) (q (w 0x1c4414287149163 0x158e2b185c49167 0x17160c584570895 0x124245ac5bb0c89) (w 0xeb245bc04d009e 0x22e626884d506b6 0x22ee024804b0921 0x123245ec2850629))) (q (q (w 0x77c10a48bf8932 0x230e24c85489183 0x138a462c2850d91 0x144c22548c7845e) (w 0x148c22548c98a2a 0x10b442c444b8a3e 0x232e279854c90b3 0xaba466c1130829)) (q (w 0xa5418d48cf845e 0x133e23c84ce91a3 0x1e52469c3db0a9d 0xb9c2a648d589ea) (w 0x23661eb833491af 0xdba46dc38106dd 0xfec29748dd809e 0xc8412d831e91bf)))) (q (q (q (w 0xc45285d691c3 0x98c28845d7865a 0x64400845118a8a 0x8fe11f82c28323) (w 0x11222a2c3d90a91 0x210c21f444988ae 0x22961d384429087 0x238e38880670cbd)) (q (w 0xdfe20d837f0829 0x51a472c0c50289 0xb340ae82af1076 0x105446e841091cf) (w 0x9b4429814891bb 0x23ae16e831091d3 0x110a422c8450621 0xc7242ec3e910ba))) (q (q (w 0x11cc26b48ed82e6 0x23c6406844291df 0x1a41cf88f3828e 0x23de080814491eb) (w 0x239406283f7109d 0x127e24f848a91f3 0x17da47dc36d0921 0x214c13648499092)) (q (w 0x52247ec14510a7 0x51247fc3e7109a 0x213c0a2490191e2 0xe6c221484f81a2) (w 0x241625d87229207 0x14fa2f0c5e10659 0x181c2fb48339066 0x20ae41583208bef))))) (q (q (q (q (w 0x241e30485d311d5 0x1c522d7c5d50b5d 0x241c21f4909859a 0x242e0688144920f) (w 0x5340b0831f0e29 0x1c54415867e921b 0x1b8c0a6816102b6 0x17d41f346e38e42)) (q (w 0x176c196482b8c06 0x243e28085488bb7 0x14aa2efc5df0659 0x45420d4911900e) (w 0x245606286c29227 0x9b248bc2f90e29 0x10b42a4491981a2 0x2476162831a9237))) (q (q (w 0x51a48fc47309a1 0x62c224492180d2 0x91e0c482468893 0x1132287c45d0a1d) (w 0x624122444d8316 0x7960c381e4848b 0x79a0f4c18703d1 0x6140dd41e7830e)) (q (w 0x143622e850c8377 0x129a121c1890485 0x116c25544a788b6 0x120622c84808957) (w 0x112a464c18b1191 0xf6c288444b8316 0x74e0bf81d28a23 0x8ca23ac45108e9)))) (q (q (q (w 0x114c24b42338302 0xed619383b4892f 0xcfa0d5c17d0355 0x60c222433f864a) (w 0x111642f87ce8307 0xa0c0c1810469 0x156c00142358ab2 0x15562aa80028ab3)) (q (w 0x63a001c5570005 0x16340c745578b16 0x162e2c7818e8ab7 0xcb20c7c591031d) (w 0x1774196458d8bb2 0xd562f28354865b 0x13022c7c61f0981 0x19242bc44c18c46))) (q (q (w 0x15ae312856a8af3 0x15ca1aac62506a9 0x181c2be45738c0e 0x15d62ea85748afb) (w 0x16522bfc5d50afd 0x190c30545918c82 0x155632185548b2b 0x16322adc6430ab5)) (q (w 0x18c4309458d8c86 0xe31880028bab 0x176a2c5c6310b15 0x188419645d98c62) (w 0x8d62fe8234865b 0x15c22edc5fd0bbd 0x171c2dc45718b8e 0x15662e385588b73))))))) (q (q (q (q (q (q (w 0x420c2c1850021 0x62c00841938326 0x61e0c380108317 0x420c4c1890021) (w 0x1bec00845c78d82 0x177e38380108bbb 0x422f2c7030021 0x1c2c00845fd8d42)) (q (w 0x182e37f80108c0f 0x682008c65b0021 0x340d040098012 0x3e00781a0801b) (w 0x60e22783290305 0x14420d0c4570899 0xb9c431444d88ba 0x11760af88f4889f))) (q (q (w 0x176a288c15b11f1 0x6221f8c3f907e2 0x79a309c00d0012 0x21441f341e7809a) (w 0x32c2ac461f8a5e 0x1572310c149019e 0xbdc18f462385b6 0x16062c0853e8c4b)) (q (w 0x18c618a88010a61 0x34007800910fd 0x190e173854e8c83 0x1c4a324c27b1239) (w 0xc4435182cd0222 0x31c30f465b91d6 0xa7415086408c3f 0x31c1f346a18e42)))) (q (q (q (w 0x1bee01481848d83 0x186a30fc2890c3d 0x11d230dc4970bb6 0x14ea37fc55b0c22) (w 0xb8c18f47038c8e 0x1c2e07d84148e0f 0x1342283c5070a91 0x98c2a747cf893a)) (q (w 0x153c131850e90a3 0x1c84320485f8a92 0x218e0e484748c83 0x10de21b84390669) (w 0x1a8c38a82fb0a9e 0x10e6390815502c2 0xbd4190829f0c81 0x15161eb85448c83))) (q (q (w 0x14e429e81f9092d 0x1b8e37186c290ff 0x1a8c47ac2fb063d 0x5340b681630e2a) (w 0x11d4195887e91f3 0x9342ae86170c3a 0x14ac29781f90392 0x191c3ff85390a7a)) (q (w 0x72621e86010c06 0xcae26a835b09a1 0xd6e47689150cfd 0x13cc30ec91f0a55) (w 0xc7a476c72b0a92 0x5340b487150c82 0x1b0a320c8f90cfe 0xe5c26a41418282))))) (q (q (q (q (w 0x5a448b8640922b 0x17ec21589150886 0x1cb438b871f0bb2 0xbc48f83548857) (w 0xce41f480bf01e2 0x110c0a688f90cfe 0x10e4361402f8736 0xbc21583710886)) (q (w 0x18ec31e85f10c0a 0xf641ef83310c66 0x153c2a4885f11da 0x1c6c20e872d0932) (w 0x218c297402f9122 0x242411943558a56 0xb1413d826906b6 0xafc38942338496))) (q (q (w 0x92e16282cd0cb6 0x1c54134c175063d 0xb1411482330496 0x19741f283e90766) (w 0x1a8c1c6839f0876 0x1b8c2214233884e 0x137c29d82330497 0x17c432886470c0a)) (q (w 0x18cc31a863d0ba6 0x16940c183550c7e 0x16342ed86110c1a 0x108c26187170e3e) (w 0x1c9424e849309ea 0x148c4594233896e 0x14bc162827b06b6 0x180c32387ff0a76)))) (q (q (q (w 0x224438d872b0c02 0x1274448824b0926 0x92e448871b07d2 0x9ec18683230e29) (w 0x110c29782c5029a 0x191c30186330a76 0x92c2f985f50be2 0x124c119839b0672)) (q (w 0x1ca427a88910e36 0xbc21386a30e56 0x1c8c25b87250a36 0x243436142338976) (w 0xfa40a083948497 0x14ec162824a8283 0x110c37181eb092e 0x18d431e86470c0a))) (q (q (w 0x1764308861906aa 0x130c38b871f0b1a 0x18720f5c4f5096e 0x110c301830d8ffe) (w 0xc8e39584f51122 0x123c37181fb0495 0x50418685e88497 0xce4191824b06ce)) (q (w 0x224438d891503d6 0x1cac39484f50846 0x12dc392851b005e 0x50611984bb0e46) (w 0x7ae2c6861106a9 0x5042f886330c39 0x1ca401784f50466 0x1c8c448872b0a36)))))) (q (q (q (q (q (w 0xbe25b87250976 0x1cb424c851b10bd 0x1c9401783c5083e 0x107425d8723096e) (w 0xbc2588726805f 0x137404b83b4805f 0xda4245409789be 0x148439141418936)) (q (w 0xbe01782338976 0x21fa125c1750641 0x7ac30c86350c8e 0x18620f5c4f50bb2) (w 0x18cc43f83550baa 0xf942f985f10c8e 0xe6c1cc81eb0762 0x13d425b84bb071a))) (q (q (w 0x12dc25d84f50392 0x181448a843c8393 0x1cb424c88ed0c7a 0x1c7c25b87250392) (w 0x1c9c39586e10e2e 0x7ae01784b10e36 0x1264186c32b10b1 0x12dc0e487250e5a)) (q (w 0x1b8438b871f0e42 0x12c4393871b0e56 0x1c8a017c1eb005e 0xbc39484bb0a36) (w 0x20bc21f402f8466 0x22420f5c53d0393 0x6aa017c02f0466 0xb9c16042338b32)))) (q (q (q (w 0x153427582be8647 0xf16415843e86b7 0xb0c16082550489 0xf7e2d5814487b3) (w 0xd7e1ac835f104d 0x10ae20b80a90785 0x10e617181db0581 0x1c7221dc36f082d)) (q (w 0x10bc19a402f805e 0x166c0e9448f8866 0x20bc29f44978b16 0x1522275c4410937) (w 0x1454017458b8946 0x10242038334805f 0xebc385890a880f 0x169615183208b37))) (q (q (w 0x1fc2017c02f1209 0x13422eac3d70706 0x10ac208447788ee 0x176616683108857) (w 0x127a2f4c2cd0625 0xbac2a6449f86d2 0x29c12245fb8a12 0x217230cc2bd0582)) (q (w 0x153a30ec15b018a 0x11f4268463b85fe 0x196e01a80f68c83 0x153232ec8990a79) (w 0x30c0a2467f8402 0x1b861c183348d47 0x1682371c4a50a95 0x152a113c2270ab6))))) (q (q (q (q (w 0xfdc36045a18942 0x216428383348d83 0x1c2e27985348a0f 0xc52389c48f082d) (w 0x2b238fc5310996 0x13d429e40b5816a 0x1c8e403843e8e43 0x88611082250ab9)) (q (w 0x522112c4db04d9 0x5d418e472581a2 0xd7c2a283348e4f 0x1fec304435f8932) (w 0x1cae23d84d08a8b 0x153427882b70829 0x110a15bc5030772 0x244422143b987ea))) (q (q (w 0x18b62fb862c8e5b 0x1fc619984a310bd 0x21123fdc333094d 0xbc38c480789ea) (w 0x209e06188e8805f 0x20ae19a83d111b9 0x10fa422c25f0639 0x109c0f5449b8936)) (q (w 0x109c0b381ea90c7 0x7260e4853890ff 0x1cd22a9c5530a79 0x110a448c741096e) (w 0x77416045458a8a 0x22ce0b086c49133 0x210a476c427120d 0xb0a47cc2dd084e)))) (q (q (q (w 0xb5c29f490583be 0x24260e88214920f 0x1c42419c8330bd1 0x12fc39a4711897e) (w 0x40c0828558921b 0xa2c16c83109223 0x946128853c922f 0x247616082550585)) (q (w 0x247e39f84bb0e69 0x1cf4007800d0dcd 0x73410946e78012 0x1d0c25887349247) (w 0x249e03c8216924b 0x1532494c1df0581 0x96c077492b84aa 0x21be062886e925b))) (q (q (w 0x201a497c14d063d 0xf4420a4931859a 0x112427885269267 0x1b9e39e86e6926b) (w 0x1cf6362815b0e71 0xc7249bc29f0641 0x24ee17989398536 0xc7249ec241057d)) (q (w 0xbcc373493f85e6 0x7340dd494185ee 0x25160d882129287 0x29e16080a70579) (w 0x251e14d829f0dcd 0x252627383d50a1d 0x10520b3c1670d39 0x8bc26f494b90b2)))))))) (q (q (q (q (q (q (q (w 0x253e0ca8882929b 0xeb2455c8ab09b9 0x954183437d86fa 0x254e051818892a3) (w 0x106c20b83d30dc1 0x25560ee83d88dc3 0x255e16581650625 0xb2c4acc4350d5d)) (q (w 0x18e631c84e092b7 0x105a4aec22f04d5 0x257e48983c307a6 0x154a4b0c3d30785) (w 0x91a2a9c4f50802 0xe04248496384aa 0x1cc32b4381891a 0x19c331406b80d6))) (q (q (w 0xf9a035c06b0d9a 0x57c330496581a2 0x1b3a4b3c7670d92 0x404356496982b6) (w 0x1ae24b5c74f0d9a 0x25b63ac86d90202 0x1ec44b7c4b10f09 0x25ce213843e92e3)) (q (w 0x23a24bac49d0919 0x242ef497781a2 0x84a4bcc7c7001a 0x340048187030a) (w 0x25f6369800c92f7 0x171a4bfc6d30011 0x1bea4bec97f12fa 0x1bee10a8213008e)))) (q (q (q (w 0x3c4bd497f814e 0x25fe4bf82c092f7 0x44c37d498183aa 0x1b4c007897c9307) (w 0x152c1ed850e92fb 0x3c37543db8a9e 0x1da63b48009001a 0x134426b83850951)) (q (w 0x1c8e391852e870b 0x84a4c2c25b0579 0xbbc30c49878396 0x234e469850e9313) (w 0x253a33fc67f0a91 0x1284246498b894a 0x94c4c2498d83ae 0x1436469850c930b))) (q (q (w 0x234e1cf83a70f1d 0xdba4c7c49909a1 0x1e424c8c41b06fe 0x14042a548d591aa) (w 0x265619e87349327 0x214045838700bd 0xe261c484a6870f 0x25ea49ac51b1269)) (q (w 0x265e17182e1130e 0x44c20d80ab057d 0x266e15083209333 0x13c40ef851b0891) (w 0x24f649e80a9014e 0xe262a583890a99 0x267610981df0709 0x249a4cfc40d09e1))))) (q (q (q (q (w 0x1dc2e349a1835e 0xb410b49a380f2 0x21642a7402d804e 0xbc0da86d4934b) (w 0x25d24d3c4b9096a 0x43c20b497583ae 0x7a24d5c36d1353 0x261c4d6c2170092)) (q (w 0x3c24d7c1cb032a 0xb9c18d49b1806e 0x126442888c29367 0x26d625f86cc90a3) (w 0x152a4dbc2a11365 0xeac19a49b98932 0x187e1fd861e9377 0x26f63a383fb0d01))) (q (q (w 0x26fe1fa83fb0d19 0x26fc34c83f70f69 0x1e5c200868a8d33 0x2706200867a937f) (w 0x1e924e1c2950641 0x1a4a4dfc699137e 0x84a4e2c7af07ee 0xbcc4be40498092)) (q (w 0x78440f49c785ee 0x1260248216903f 0x2726150829d12f9 0x1a8a4e5c51b0db5) (w 0x107420a46a3829e 0xa8c172831c939b 0x195c0b786d0939f 0x123c09f481b9036)))) (q (q (q (w 0x27460af8738827f 0x1b12285c50b0669 0x115c46449d193a2 0x112e22b844a9193) (w 0x259a4a3c297128d 0x5cc49d481b9036 0x259e0bb89369277 0x246a4e7c173139d)) (q (w 0x3c309491b8a06 0x262e0ce898a8c27 0x23e230ec3f70c39 0x10b415b48f982d2) (w 0x24f6120893c856f 0x25524a7c19d129d 0x15a403a49558016 0x55435f40758006))) (q (q (w 0x1c08b45698f6e 0xe7c33b4005800a 0xe7c35641178f2a 0x7f40f449d38caa) (w 0x2756243805103d3 0x7a6109804903d1 0x275e4bd82930635 0x12a24ecc39f0d99)) (q (w 0x116c268432f865e 0xcf43ec445988b2 0x6b444144a98f2a 0x1ec10b49db836a) (w 0x147c4b149dd8092 0x258e003802704f2 0xcbc24049dd93ba 0x120619e86cc865f)))))) (q (q (q (q (q (w 0x21fa4efc04d0df5 0xbd44be49e189ea 0x122c02881e493c7 0xe843c241e5891a) (w 0xe0425549e58cce 0x3c3034381891a 0x1f2e3e58009001a 0x279e3d184f50f4d)) (q (w 0x25fa4f4c40f0915 0x10d42a649eb83be 0x27be0eb821293db 0x27c617182e112f5) (w 0x222c4f9c1e7057d 0x153a4fac2e10336 0x143437149f7894a 0xb7c0c749f9894a))) (q (q (w 0x34007818a85bf 0x184a0c5c4570012 0x1a439a4457846e 0x27f627a874693f7) (w 0x27fe07f80fd0ab1 0x1b24500c14d0641 0xdb44894a0382d2 0xf6c3fd850e9227)) (q (w 0xe9c40447fb8712 0x281e12f87fa940b 0x105a316c62d09c1 0xcbc1c24a098096) (w 0x282e1d789cc865f 0x20be21f882f0e41 0x1b0a506c9b50d85 0x21c42598817128a)))) (q (q (q (w 0xa7c33d48178db2 0xb9434e81631406 0x21c617182e112fa 0x1b6440b84af0da9) (w 0x1b0c43686d6902f 0x11ec36a84bd096a 0xe5c27546c3839a 0x1b0c26884d70926)) (q (w 0xb141548871102e 0x109c17182e112fa 0x1a7417386df0da2 0x77c4a242a985ca) (w 0xfec06388ae89d7 0x8bc13646c38512 0x26144c3818a902f 0x22be17582be90e3))) (q (q (w 0x3ec1d786390565 0x182a31cc4170822 0x1efc007800d0012 0x29e0ea80a68f7f) (w 0x261e0078009030d 0x3c00680090ddd 0x6bc1094a038f12 0x12f425c87d0941f)) (q (w 0x22fc25a87be9423 0xbe40c581870bba 0x11640044a1385ea 0x285618d82f905ea) (w 0x145450984590019 0x285418d82f905ea 0x284c22c800e9427 0x284e18d82f505f2))))) (q (q (q (q (w 0x151c29a888d1055 0x66426885430946 0x284c18d847d131e 0x84c25c86a08333) (w 0x243df8185030e 0x1264252800d001e 0x664150829d08b6 0x6660cc853309a2)) (q (w 0x177223ec2e70579 0xb9c2a54533897a 0x1a8622c897a8a6b 0x20ae0d181d10425) (w 0x284e34588270e6d 0x285606880c30d15 0x3400780090ded 0x1b1c0628750942f))) (q (q (w 0x31439b4a198d06 0x199a50aca150d02 0x420abc15702b6 0x100421e4a1b801a) (w 0x285e3d58a16943b 0x3400780090bb9 0x3c4bc4a1f8f76 0x1d1c0d387d692f3)) (q (w 0x200e40186a2834f 0x1a8a510c0d104dd 0x34442a46a38202 0x288e0a986d090ab) (w 0x1c74512c4bf0f09 0x1e9c4f686ae8e3b 0x12fc25c878c93db 0x28a60d78216944f)))) (q (q (q (w 0x1d943cb81610d9d 0x28b620f85da9457 0x25fa16cc2d90c45 0x107c2f046238402) (w 0x12c43c14a2f8846 0x240a519c7a11463 0x108c516490387fe 0x28d625f8782945b)) (q (w 0x12dc3c14a378e36 0x28ee0df81aa9473 0xafa51ec4b90e35 0x6aa51fc1090472) (w 0x9fc2ae4a41803e 0x12b43cf4a43850e 0x1e8c4f3894c948b 0x155c2c881aa929b))) (q (q (w 0x75c2234591803e 0x29260f08214948f 0x1e72525ca390f3d 0x1e7a526c79f096a) (w 0x146c4404a4f896a 0x294e082855094a3 0x295642b85151101 0x183a52bc4b10f41)) (q (w 0x253400f81831222 0x19442d18817055e 0x1bc43bc85a70b76 0x1e8c11782cd0a6e) (w 0xddc263861a929b 0x14ec0fb83c906a6 0xc3c297852d0e42 0x25342e486330c8a))))))) (q (q (q (q (q (q (w 0x1de43d2885713ce 0x1d9416685370f32 0x138a263c7370f46 0x145426343b5876a) (w 0x1b3c528888108be 0x1e5a263c7511472 0x184484494d82c2 0x1bca484c1470562)) (q (w 0xc7c19082f7053e 0x1bca4f3c1731276 0xc8447082f70396 0x85c3328175063e) (w 0x63a52cc06100d2 0x158c4844a5b945a 0x2444164a5d8b12 0xd3c27c84fb06e6))) (q (q (w 0x14f429f8123028a 0x15f42b08441087e 0x29742e186090c9e 0x1abc0808427055e) (w 0x1e643bc80e113ce 0x208452c86ae86e7 0x20ac13844fb91ee 0x16142de855f055a)) (q (w 0x28543c184fb0b06 0x1cdc11783730d16 0xdce3d187510f2e 0x199450980690f05) (w 0xc6c4f3817504f6 0x1cdc3d1822f063e 0xb1416b86af0ea2 0x2944367875106e6)))) (q (q (q (w 0x279c3454373898e 0x13ee0aa815b0d5e 0x20b6158883b0295 0x1b3c1b984fb0f2d) (w 0x26fc5024373898e 0x3342a844c78f2e 0x641a785d6940b 0xdd401d83cf0122)) (q (w 0x51421f84410a7a 0x19140928123028e 0x16ec2be85610c0a 0x40421382af0b86) (w 0x94c18d401985ae 0xbfc379409184aa 0x16ec48442ff85fa 0x11ec4c7434f8fea))) (q (q (w 0xf3e24c8a4a86eb 0x10da484c3730f4e 0x1294509c54f0656 0x1e742508a4694a3) (w 0x1e8425684af0f3e 0x1e72523c79b14a2 0x1e7c0f484b50362 0x1e6c5098a598932)) (q (w 0x134423d88809427 0x297e5198a5914bb 0xd8e1b1835d09ad 0x24243d084af113d) (w 0x291c37985050a96 0x1e9c26c8a5f05fe 0x151c186490986e6 0x250e0148942948f))))) (q (q (q (q (w 0x215a1c1c38309a9 0xd3c2e44a5f8a26 0x4041658a5f0622 0x24243b287510d5e) (w 0x263c527434f8d9e 0x7343ce84af0f42 0x70c2c849098362 0x14b42d1881708ca)) (q (w 0x1bc43cc87a510ae 0xb2439b87a3045e 0x1bca2c8c765058e 0x215c4f68a510a12) (w 0x28c44ae82ff0f42 0x74410981a31212 0x1e6c2d385bb055a 0x1cdc3d1822f0f4e))) (q (q (w 0x296451941198232 0x24262a6854905fe 0xbfe17f85430c81 0xbfc5288a130de5) (w 0x1e7217fc5090f36 0x1e82320c4af0a2a 0x242417fc64105fe 0x4642e4831110ae)) (q (w 0x1d941b987a70ea2 0x13cc17f85908233 0x17342d387ff0a9a 0xdcc3d382050b92) (w 0x159217fc2c50ea2 0x14b430786330306 0x215c18a84cb0442 0x1d9437887990f4a)))) (q (q (q (w 0x1e7428a84af095a 0x1e9c1e787a1095e 0x1cdc3d1822f06e6 0x15342a784f30ea2) (w 0xb141b987a705fe 0x1d443b28119058e 0x12943794119869e 0x172452a83108443)) (q (w 0x1e8c11782af0b76 0x1abc16581010e6e 0x1b3c08c87510eca 0x20ac1564119869e) (w 0x8bc1a787a285ff 0x228a1a7c7370ea2 0xec2a843cf8202 0x23dc0a380c9019a))) (q (q (w 0x4940fa85570202 0xabc2e1857d0ac2 0xc4c188828104fa 0x1cdc37887990ef2) (w 0xf3c080841d0eca 0x256c36784350d5e 0x1d441a781190eca 0x1b3c4a683730f4e)) (q (w 0x13cc461403b8eca 0x496280854c8233 0x7d62e485bb119d 0x26ba1a7c25f0a99) (w 0x131a1e7c1cf131e 0x1bcc1e787a11196 0x9ec44a8665069e 0x279c18f831b02ea)))))) (q (q (q (q (q (w 0x1e941b987a705f6 0x131e01d879709f6 0xd3e17a834f0635 0x882265ca590a91) (w 0x12845224221879e 0x26fc40145498de6 0x1e842a4829f0d16 0x15342a784f30442)) (q (w 0x4041a787a50e6e 0xdcc3d384c70d5e 0xec18d827b0ea2 0xd3e3cd830c8443) (w 0x18242c486a312b1 0x1cdc34589bf087e 0xc32263c797083a 0x15263cd830d894a))) (q (q (w 0x1bcc265854314b9 0x1e0c52b82f905ea 0xdcc01d82210f4e 0x162449042218d9e) (w 0xe9c22086090f06 0xc840bb8665074f 0x1bcc1a7829f0f42 0x107417a82f90a8e)) (q (w 0x279c357810109f6 0xe9c3d0434f8ea2 0xa7c33286f30a92 0xc7c18d81770536) (w 0x279c3578101069e 0x88420e84fb098e 0x1d441b987a70076 0x28ca110c6cf0f2e)))) (q (q (q (w 0xdcc3d382210332 0x229a01dca370076 0x40c52942218ffe 0xdce0648a04869f) (w 0x137a1d3c29d0639 0x18340c7818309ee 0x132e24c84d4898f 0x220227bca150d9d)) (q (w 0x26ea27dc03b0a46 0xb441845498752 0x15f625e879c8acb 0x84a12dc25b0a95) (w 0x97c12d459193b6 0x190619589a484b7 0x133a351c03701e9 0xeac26b44cf8756))) (q (q (w 0x13d435f47a388f2 0x12dc3c948038d76 0x22143e8482b8fbe 0xa1418848199032) (w 0x1f7425b8790910b 0x1d8c25b876c912b 0x229e0ea83849147 0x1e4a45ec21d1179)) (q (w 0x12fc01748cb80d2 0xc2bb81069213 0x41e25a87de8007 0xfaa2bbc7f7028d) (w 0xba4a6c325064e 0x68c1038959842e 0xe94517420780c2 0x84c017495b8886))))) (q (q (q (q (w 0x276e11183149377 0x242a4f3c4b9005d 0xba429c0d110a6 0x146c43949ed9306) (w 0xb044a882c2940b 0xe44221495183be 0x11de10084769427 0xce41f9839b10b9)) (q (w 0x12dc256878e8673 0x198c1ce86709467 0x12f43c548d391a6 0x293e0178a45897e) (w 0x1e12528c4bb0f09 0x1e3a529c7af096e 0x1f6a52ac4bf0966 0x295e3c687db8962))) (q (q (w 0x19ea52cca55005d 0x19ea52ec68112ee 0xf8e1f18a15018e 0x1b5a4c3c00d130d) (w 0x12cc25c86d90932 0x297e42687248973 0x25e24f9c9f30579 0xbbc4fb49798f8e)) (q (w 0x29861ba8a0293ef 0x236e028848711b5 0x1782083c1070fad 0x1d3a210c4250842) (w 0x14aa212c02f097e 0x2882531c45508a2 0xb02532c315108e 0xd404241d983b2)))) (q (q (q (w 0x240078a1a94cf 0x10bc05c81389437 0x2dc17e813a94d3 0xa6614c865a85fb) (w 0x196e1eb83dd01e1 0x29ae39a82850f25 0x34004800f0bf9 0x2400785e494db)) (q (w 0x8041c24a6f801a 0x7fc09c4a7189a2 0x12f438a41ff8606 0x16ce2d982908e2b) (w 0x1342539c1550d51 0x5543534a758402 0x29de17c89f88d4f 0x26ca53cc101028d))) (q (q (w 0xbd40c5444f889e 0x57c32a4a7b85f2 0x15a436f4a7d82aa 0x24e617a89388ad3) (w 0x195a53fc1770641 0x23da0b3ca7d02ce 0x5443584a8182aa 0x2a160b983209507)) (q (w 0x1a120c8c36d0321 0x19ea342c16102b6 0x19e2543c16102da 0x1a7233cc15b02aa) (w 0x19e633c867b02c6 0x1e4a537c7c314dd 0xc6a544c6890802 0x194a545c29305ea))))))))) (q (q (q (q (q (q (q (q (w 0x2a241cf86750802 0x11f2544c43f0882 0x219422b8a8d930e 0x1a244b588e4951f) (w 0x2a4621386bc91cb 0x2a4e35684270f29 0x266a548ca910fd9 0x5ac33d4a9582ea)) (q (w 0x56c329416b82be 0x1e2a0b5c16b0cae 0x2a5e25f84bd0a46 0x29da54cc2f312f1) (w 0x12640f24a778336 0x1c9e17b872683cb 0x27d254dc1750c49 0x78c2484237846e))) (q (q (w 0x168617c85a083c7 0x128617c84a10a1a 0x14360ca847b0709 0x29f4335893b1435) (w 0xb5c417466b82be 0x29b250dc42713eb 0xfd443f4a6d8d66 0x1ad4336879d09ea)) (q (w 0x27a243fc7d90faa 0x261c11b88510932 0x21a422b847d057e 0x274a11bc2e710ca) (w 0x1e8222bc117084e 0x1e7a4f4c69507ee 0x29d418f49c5938a 0x28fe1748a3e94eb)))) (q (q (q (w 0x29da1f1c26707c5 0x66c2504a778332 0x258e01489628943 0x27e2441c4591105) (w 0x114c30d49f98336 0x660aa80188c37 0x23b253ec40f0581 0x278441e48ed82d2)) (q (w 0x177c2fe80110c0e 0x110c22b843e8023 0xaf422d861288af 0x10ea22dc88b091a) (w 0x26441e183d30666 0xf4e3098a8c8787 0x21642a687f10a15 0x120436a419f833e))) (q (q (w 0x120629187f28877 0x1f2a139c2730579 0xe02285c2e305c2 0xfd400847f38402) (w 0x4637b88310c0e 0x116a445c1ad10d9 0xfd43a9445b83be 0x12ec3c747518ea2)) (q (w 0x148c3e9c7ef0fa6 0xb8c0ef83808fdf 0x25ec0fe82728703 0xc6c149888308b2) (w 0x1fbc4688a97005e 0xa5e14b831a84e7 0x51c47284bb1111 0x21d4440863f0b12))))) (q (q (q (q (w 0x11cc08389bf0a62 0x5340bc808309ae 0x269c36b49e180c2 0x1a1c488895a934f) (w 0x1a34329868f0cfa 0x14e450c80c5019e 0x191c3028149028e 0x18fc31a863d0b12)) (q (w 0x12d43ea46358a5e 0x13d431a463d8fba 0x1f8425a87d88c6b 0x194c31a8a4c8ca7) (w 0x5d408389a70c7a 0x84c10a806113c2 0x25ec24981fd093a 0x9ec149888308b2))) (q (q (w 0x534139802f0636 0x1fbc14b89bf11a2 0x194a083c523152e 0x2940a489cd0b02) (w 0x9e424980bf01ba 0xaa415a82b909aa 0x84c030808300f2 0x27c444581ad110e)) (q (w 0x2a5c017845902f2 0xc5c16287ef029a 0x4206ec10705ca 0xad413c802d01a6) (w 0x27c40d682130092 0xb140bb802f08b2 0x372008c2e5062e 0x1fbc54b80110a46)))) (q (q (q (w 0xcbc4414011820e 0x2a4c323890681bb 0x12ec300874f0d5a 0x1eb2139c87f08ae) (w 0x12ec3ca429794a2 0xa5c43f82730553 0x1fb4548849a84e7 0x109c40142b58f6a)) (q (w 0x1a42197c53f0a76 0xe441c684bb10de 0x162430288e50886 0x2204197864f0c9a) (w 0x124c0a6829710e6 0x4042548510865f 0x1afc36f869b0ebe 0xad419787b70f4e))) (q (q (w 0xb140a688830926 0xc5c00888b1137e 0x221a197c7ef020e 0xbdc4bd81ad13ba) (w 0x1164197817505e6 0x2a5c008802f0a46 0xcbe3f78107062e 0x124c16282730569)) (q (w 0x20b2139c5231106 0x171c37485fd0202 0x1844b180bf01a6 0x85c024827903a2) (w 0xe2024c2c50426 0x9dc07a403986c6 0xfb402481b30072 0xc14048826104e6)))))) (q (q (q (q (q (w 0x5cc45888830402 0xbc291832f02ee 0x2a5c08383170022 0x19b2008c7ef029a) (w 0x206201cc0690976 0xbc2e2831f0702 0x12654b80110a46 0x59c3338a830da1)) (q (w 0x17142468818817f 0x7ec42081fb0402 0x41e470831f060a 0x148c25787bb12f5) (w 0xc8417b829514de 0x12408388e1063e 0x1260088a97005e 0x270c01788e10d41))) (q (q (w 0x8040fd8590820f 0x41c0ce831f005e 0x4654b80110092 0x1263db83f50f4d) (w 0x1d52008c51f0021 0x1ada139c757096a 0x1ac213bc6b5096a 0x1494008414f829e)) (q (w 0xa561de84108023 0xb5c15ac101055d 0xc16508802e85af 0x1f6218bc4b70f15) (w 0xa4c11b42a98552 0x23442e289f9151e 0x44240851f05ce 0x1284445845a846f)))) (q (q (q (w 0x8dc2e2881905ce 0x262c4eb42938022 0x147c149432f91a2 0xb9c4328237065e) (w 0x2a5c01742378022 0x6b44d682128527 0x1e841fa87b0865f 0x1d443ae43638fca)) (q (w 0xcac041837c8703 0xcbc24c84cb0916 0x25ec08385c5110e 0x262c22c8a8b0a3e) (w 0x8dc3e98293040a 0x2292008c5230022 0x7544c3410782be 0xa4e03b8a48846f))) (q (q (w 0x1b22197c4b10fc9 0x1b621dec685150e 0x8f40c343ed82c2 0xf1222bc2c1057e) (w 0x106c20b83af083a 0x2cc0b880ee878b 0x120653986c888b7 0x126e1fa852509f5)) (q (w 0x23ea250c0350019 0x8f416141e183c2 0x1ffc38f44a983be 0x12be30486030ba6) (w 0x110c26684c90c61 0x58434e44af895e 0x171a240c48102d2 0x58436644cd82c2))))) (q (q (q (q (w 0x10d420a45118ec6 0x1dac0b086d48b03 0x133626686ea8b23 0x189e079862701dd) (w 0x1b72303c1130c0d 0x12d43b6463182c2 0x62416146358ed6 0x182a0c4c4a903be)) (q (w 0x276a305c5dd096a 0x7ec4fc467d851a 0x14aa0f2c1e5117e 0x2c4af468588c6) (w 0x226422b468f80a2 0x1afe00886348d43 0x624374c36d12bd 0x149438a84a98952))) (q (q (w 0x1afe008876b0d7e 0x14416182750431 0x146005895f0096 0x75413c81ad01b9) (w 0x29440382c304f6 0x1054305863d047a 0x1a8416287d30d7e 0x7ac27a863c81bb)) (q (w 0x1a8416280dd083a 0x37618280510ca6 0x86622b868f0581 0x1342182c00b0dd1) (w 0x121c13c81b9039a 0x107420a8417014a 0x13d440381eb04f6 0x1f520dcc23d0586)))) (q (q (q (w 0xbc29981b9097a 0x6e425e87d88373 0xbc10c82c5060a 0x1afc3e980dd0952) (w 0x149452640dd8a4a 0x15f20dcc0dd07ea 0x374017852507ea 0x6240ef88fa81bb)) (q (w 0x3762e281b901ba 0xdba0dcc4bd0ed5 0x291a0e6c4170fe2 0x1440e681eb88b2) (w 0x293c35085250952 0x722028c7d301ba 0x122c20b8493083a 0x72625d876281bb))) (q (q (w 0x12ec3c641cd8ed6 0x1f42182c4b50433 0x1d3a182c305062e 0xf9218bc7550976) (w 0x17342f887ff0d0a 0x5c407944578b92 0x17a410f888d0cc6 0xd24517855d08ae)) (q (w 0xeec04f84fb066a 0x1a2437783bf014a 0x1ddc54987890dda 0x27e1d784bb0f0e) (w 0x18540c188ab06a9 0xcd41a48a2d0c1a 0x1ee43dd85dd0776 0x130c1d7809f0efa))))))) (q (q (q (q (q (q (w 0xc5c166882f09ea 0xa2c146828f139a 0xb34417880704f6 0x13d406e836d062e) (w 0x1e4204fc1410906 0x27c06ec7d50976 0xaa40e683050b8a 0x126c00887d300a2)) (q (w 0x964495409f80a2 0x17140f28a1084b3 0x14401787d3013e 0x230c428894888af) (w 0x1f4c04f8415060a 0x48c08089a68953 0x9d44bd8265015e 0xcac2a081e9035a))) (q (q (w 0xc4413d845910b2 0x9cc13b81eb0596 0x15fc2e984350c6a 0x2be20e843f0c12) (w 0x25ac35682cb0561 0x222415841ad8ec6 0x6b425d876b10f2 0x2bc45f81d1062e)) (q (w 0x10d421f86090ac6 0x13ec1fa84a9083a 0x27c22b898b0a4a 0x1f4c00885c500a2) (w 0x45430540518a3e 0x109c354409f8226 0x1bec01740af8eea 0x2c0268a11035b)))) (q (q (q (w 0x13d443b8862809b 0x194c139863504ee 0x134305810b0c7a 0x4404f849b013e) (w 0xfd4417404d80a2 0x1bac41882dd084e 0x17f429285df107a 0x4445b81110226)) (q (w 0x27e02685c500a2 0x9ce2ee84bb0ddd 0x1dd435480af13e9 0x218a057c74b0ee2) (w 0x12ec356427585ba 0xac213ac2750d6a 0x642b1818103da 0x1b6c3ad8609051a))) (q (q (w 0x23e447687810e0a 0x13fc27a82dd12e6 0xaa413a84551006 0x9cc047810b015e) (w 0x126c2e288b701f6 0x44133804d013e 0x22dc0c3404d80a2 0x44c08a860b117e)) (q (w 0x1f4c02685c500a2 0x153c0858300811f 0x253c207818710a2 0x126445f88b70916) (w 0x1714026808f060a 0x147c02887d30022 0x14600881c8809b 0x1644028816110e5))))) (q (q (q (q (w 0x13da026c011009a 0x203c40b405187c6 0xb7427a865c811f 0x2be47082a6813f) (w 0x135208aca330fb5 0x54c32a418183d2 0x1a433b415d82ba 0x1a340ab86d08393)) (q (w 0x14443c2415782d6 0x1ebc0b0876c82d7 0xbcc1d341e98dae 0xe7c2d5892084e7) (w 0x2504134865e84eb 0x18941398a1684ef 0x28cc52b42739336 0x259c49d870e851b))) (q (q (w 0x1d9c51186b085bb 0x212c0a243a78902 0x2cc06a80f087c7 0x126e24c832a88af) (w 0x1332254c28b0aad 0x20543b7407780ee 0x8ec0ea8612896b 0x249a27bc2c1057e)) (q (w 0x7740c34511836e 0x15f6258876e8a67 0x195a074c0e9026d 0x1ec20b2c69d02ca) (w 0x1ed22eec6b902d2 0x22cc39c460b8c62 0x18d624c89a48c63 0x21f4366463d90ca)))) (q (q (q (w 0x5740b246538ec6 0x59646a879282bb 0x19563ca84b70fc1 0x1a1615788b50e41) (w 0x14650a80510d89 0x1b321f5c84d07d5 0x1a3e3c1873512ee 0x1e7436a89770e7d)) (q (w 0x6ee01481ba8d43 0xa86150829d12f5 0x1afe10989430429 0x26cc173829d0c31) (w 0xa7443282368dd3 0x26cc17389b70dd2 0x1ba60348148846f 0x15de080857712ad))) (q (q (w 0x1b6a1cec39d0f21 0x2542eb46eb82c2 0x24c2eb4095878e 0x129426a43cd879a) (w 0x38c04981448baf 0x4b404240938182 0x39e07380848183 0x1c1614f829b12f1)) (q (w 0x304042805b0632 0x43c2ef8027004a 0x19cc34b87710142 0x24cc20540a18d76) (w 0x22c07c840706b2 0x963e3802501b2 0x94060c5930bbd 0x16418c8131026a)))))) (q (q (q (q (q (w 0x1aec02d870500ba 0xbcc5338978804b 0x94073813705ee 0x175407c40258d76) (w 0x28242ef40e78272 0x23407380990266 0x30204cc0270f8e 0xd404c8041026a)) (q (w 0x9c18c82f312f2 0x3a439340998e0a 0x9404c805b05ee 0x1a5c33986bb0142) (w 0x1b6c0ad815f02aa 0x963758771029a 0x15243f184b10f21 0x4dc1ee80ed011a))) (q (q (w 0x16c17b8727027a 0x204c37040998f8e 0xd407b808d06b2 0x1f1c05c80b712f2) (w 0x2a62050c0990e0a 0x2840778137006a 0xc62050c0990e0a 0x25e2060c7050262)) (q (w 0x3040778035127e 0x1aec04c87050142 0x1b6c0af81550ce6 0x943758771029a) (w 0x28609683188133 0xdc4bc82f3027d 0x1c143e380ef006a 0x30409583188183)))) (q (q (q (w 0x232050c7050142 0x282060c0f10baa 0x55433986bb0c4a 0x1bac3b8814d02be) (w 0x9636d8099004a 0x9434b815b0db5 0x2c4ef40258f66 0x2862cd89648133)) (q (w 0x39e117810110a5 0x1862074c84907d1 0x8bc3ac40ed930a 0x13c422589348257) (w 0x7e40f982b0825b 0x4ce05e80f08263 0x1d9a09ac4a50c75 0xf8209fc3bd02b2))) (q (q (w 0x64e13081930776 0xc820fcca6b0ec5 0x9860ef897f132e 0x1bca1f0c4410f2d) (w 0x84c4a2846b0f9e 0xc4045440b83be 0x58c3cb444b80f2 0x58e357829f0d16)) (q (w 0xa6c34589690f2d 0x13ec0a682e1063a 0xc84172816288d7 0x1c1c23586f3063e) (w 0x58e515814d09f6 0x232235c47b09ad 0x2f21d4c05d0752 0xd6409940bd87ba))))) (q (q (q (q (w 0xb8c4bf41338662 0xac1a342e383aa 0x8540dd82128b27 0x166e4c189048377) (w 0xf6a2eac0ab0489 0x22fa2efc0ed03fa 0x96c1ed463b83be 0x19ce0e386fe87b7)) (q (w 0x85c23883570b25 0xd5e23d81b108d6 0x2414054840f1199 0xa445d82551062) (w 0x1244460886d12fe 0x77c4a286f303be 0x28c43d0803b12ea 0x134431183848153))) (q (q (w 0x22040548a4a870b 0x25fc12a859a8153 0x28c43d085c50816 0xec05481a103be) (w 0x8842e640a9946e 0x228424c81e68443 0x1e7a0f3c25b130a 0xc6c0e7898f147a)) (q (w 0x28c43d0803b05ce 0x162441086ce84b7 0x1e5c4df84430c12 0x102e030868b02c6) (w 0x66410b84d7072e 0xc6c0e581cf053e 0x1cdc379825b05ce 0x96e51887a10076)))) (q (q (q (w 0x654252851b1105 0x28c43d081990152 0x4b6206812c88d7 0x22bc29a88d70932) (w 0x11ac12d823b0a0a 0x2a451887a10332 0x4b427b425b8076 0x102a096c1970476)) (q (w 0x5ec446839f01e2 0x10d442c8797017a 0x1e401186650f06 0x774418802d1452) (w 0x126409686f312fe 0x1e6c2a6854b127a 0xd740bd81328047 0x2f61ad8418805b))) (q (q (w 0x44408985650059 0x20241b789bf017a 0x135c3cb83970a92 0x128c2a0833508fe) (w 0x13cc3d2879b02c6 0x25fc0ef81dd0a06 0x141437986410a0a 0x1e6c39b88570046)) (q (w 0x1e8412d803b0152 0x8e05485131462 0x51c0a480cd13fd 0x199421086cf00d2) (w 0xe5c2a484410f06 0xd2423f84d70f2e 0x146c22482b7066a 0x1bc43cc88c30b16)))))))) (q (q (q (q (q (q (q (w 0x1abc3cd87370ef2 0x18142e487f505e2 0x144c42b83110ba2 0xec51887a10152) (w 0x96c3b28163058a 0x13541cb83e0805b 0x1814016841d0a8e 0x144c42b83110ba2)) (q (w 0x96c3b280a902c6 0xb651887a1058a 0x215c26882210621 0x13cc28085430f4a) (w 0xb1417586f3005a 0x1e840b1803b0046 0x96c3b280a91462 0x1e5c41c88bc8047))) (q (q (w 0x10741cb85490cca 0x1e6c0b1854f09aa 0x8e0118a36805b 0x140c38d802d0f49) (w 0x129437189811326 0x1e8439b802305de 0x1d9401d80a91462 0x12f444f402384b6)) (q (w 0x6ea016c0a909b2 0xbc51c879f03be 0x2a428d803b005a 0x28e43cf81df1246) (w 0xb601d802d005e 0xc1a05ec8a70709 0x20c413082c30212 0x6bc0418197103a)))) (q (q (q (w 0x1e6c28d82930376 0x134424e89eb09ae 0x2f40ef82150426 0x1e840548023005a) (w 0xec51a871b1462 0x85404c807a825b 0x207427788ba8133 0xa40968099120a)) (q (w 0x2f40ef8213042a 0x1e840548023005a 0xec51a871b1462 0xa614d831a8047) (w 0xb61f783f30bc1 0xee28d81a108e1 0x12a204cc49910bd 0xc4c188821f0446))) (q (q (w 0xe8c1d288608153 0x4ce162882c825b 0x1ec20bdc7f90621 0x54c35e422182c2) (w 0x113420a425b8ee6 0x144c27484e7057e 0xbc61a28470856f 0x205a1a2c83b05ad)) (q (w 0x31c1a4c3e91092 0x121423e435b87f6 0x139427784490a6a 0x211c2ec435d8a36) (w 0xe4c1f44385902e 0xf86163818e874b 0x3d2020c04100bd 0x5c44d840338066))))) (q (q (q (q (w 0x3cc1b088d881eb 0x42409b40f381de 0x102e0bb808c86c3 0xfae06883eb0e49) (w 0x1a42206c62d07cd 0x106636a87ad02b6 0xef4346813f0da1 0x11265228718827f)) (q (w 0x1ec2226c4bd005d 0x27943d8446b93d2 0x12c43a7449d91a6 0x12c43c944a98eb2) (w 0xfd44b944bd8fca 0x139e0a688e089cb 0x13be0e588a1130d 0x251423884850075))) (q (q (w 0x140639581b108f6 0x140e1fb80c707d1 0x962008c5190021 0x966173847d14fa) (w 0x260a1a2c34511ed 0x66c4c4447d8572 0x10c621887f08a83 0x1f7a2a1c3f5087d)) (q (w 0x16041d3454b87ea 0x162e14f83188acb 0x1aa436481510cc1 0x5dc2c5415182ba) (w 0x9d60af827482bb 0x15da24bc17f092d 0x1144339415382a6 0x79e0cd81e68aef)))) (q (q (q (w 0x64a1adc28906b5 0xc9c04a419384c6 0x98e17785de812b 0x98a026c5290099) (w 0xa6c00442638336 0xadc2784529853e 0x235c1ae899e856f 0x1c8a1aec2e7057e)) (q (w 0x231436244f187ea 0x164e41b85428b17 0xf4e173886507a5 0x1a320e4c1c90dbd) (w 0x10620a7c679029e 0x1eb40a68591126e 0x7fe0ff813a8833 0x6ea2cdc1730c49))) (q (q (w 0x2c03d45df83ae 0x182c3b94623800e 0x1dbc14287e48c17 0x534312462d8e86) (w 0x494100890e8c83 0x80614285d8824b 0x2b222bc80508ad 0x12ec3eb40ad81aa)) (q (w 0x258420d46618f26 0x24ec05f4665882e 0xb34419467382ae 0x16562ca86108d17) (w 0x1faa16fc24d05bd 0xac415982cd045e 0x1a5e4ea84d08c23 0x1abe39f80d10da9)))))) (q (q (q (q (q (w 0x1aee0a689371035 0xf944b289950d5d 0xf961f2843b07ce 0xab401f81ed092d) (w 0x1aec0ab46af855e 0x1b3e18f813e8d77 0x1b4409f82e50cf1 0x10a61bb84288dab)) (q (w 0x1b3e36a814d0d9d 0xd8236ac6790da1 0x12ec34443618166 0x3dc12e80f08dc3) (w 0x106020808a84bb 0x16f440b8649119d 0x22e2c2855f0b06 0x17d41f4838d1015))) (q (q (w 0x19263fa85ff0b0a 0x17c42d3822507cd 0x1ce442986d08dd7 0x1bce218835e8de3) (w 0x24121a8c3510799 0x14840dc43cd903a 0x1f5c1dc87ac8373 0x24043d946ff8f3a)) (q (w 0x88436c47058db6 0x91a259c4b30443 0x1232123c2790a3e 0xbdc00742798fe6) (w 0x14540dd470f85e6 0x1c1c0e7897a8e2b 0x1c6622c832111c2 0x5240a28065069d)))) (q (q (q (w 0x77c13c89ea8e37 0x1c7e25f879084f3 0x1c8e44f83f50fd1 0x9ba38fc71f0e51) (w 0x11bc4ba47278512 0xb5c41d8a788e53 0x1cde52388c285af 0x1d1231ac49b0c69)) (q (w 0x1c1638280d10a46 0x1c8e22f85150e45 0x1323a8c173126d 0x163a3aac1b3036a) (w 0xe741b883c70b1a 0x110c2a1834b071a 0x17d42ff83e907ce 0x1f143c085850fea))) (q (q (w 0x227c012871f040a 0x12c426887e2840b 0x11b41e2879111b6 0x5240308217042a) (w 0x1fa43a280d1040a 0x14542918723113e 0x120c36d80250e3e 0x81606e845f112a)) (q (w 0x1d14382838d109d 0x942918723113e 0x117c10280fb0db6 0x963d9879101ba) (w 0x37608e811b0e41 0x158c08dc2ff12b9 0x1a4208ec22f0b5e 0xbfe29082058dc2))))) (q (q (q (q (w 0xa9c3fd852106ad 0xe22131c1a104c6 0x20c44b439d940e 0x97c15381cf09ae) (w 0xa8418f801106ba 0xaec18d886505c6 0x27ac14682e712fe 0x202439c43c785ce)) (q (w 0xe243a184f30742 0x53418d827b0022 0x1a821d0c2e7063e 0xe84280886f067a) (w 0x209c4de87470cbe 0x8a452e88650542 0xc7c0a6851d0046 0x44173831b04f6))) (q (q (w 0xfa428d843a867b 0xfec13685ad0bee 0x297419e86dd0d8a 0x20744d0802b0d1e) (w 0xf1c43584f70452 0xc7c0a6827b00c2 0x8c4bf81dd13d6 0xc6c43282e30542)) (q (w 0x1474008805105ce 0xf4c282835c8057 0x219427781cb0576 0xac10b433d85ce) (w 0xc6c171897f067a 0x27ec32f402b85ce 0xd764658674867b 0x14dc17184450055)))) (q (q (q (w 0x67a015c2e70636 0x235c09481790f46 0xc7c13188a104be 0x77c1ce8537088a) (w 0xc6c008823701da 0x8dc29382e70056 0x15020bcc02b0022 0x44015817903aa)) (q (w 0x76c53b888f0057 0xc7a0bcc0110a82 0x214c36e423785ce 0x97e37884f10e8e) (w 0x214c2c488e3028d 0x14bc4fb88110c7e 0x97c1fa841d1012 0x13c4449425f8de2))) (q (q (w 0x76c0fe8643083a 0x8c12f8229057a 0x5dc0a6802b05ce 0x44151827b046e) (w 0x1b44033897684bf 0x107427887390cce 0x21ac0fe82290c86 0x8c12f80fb0646)) (q (w 0x5dc0a6802b005e 0x7f6008827b046e 0x13cc2d086e3111d 0x7f601582e703fa) (w 0x157c510851b034d 0x34403381490b0a 0x7f43a386dd0cea 0x5e4011827b0546))))))) (q (q (q (q (q (q (w 0x5340158011005e 0x19e434823702ee 0x6540cd8513054d 0x440bc80671366) (w 0x5e64db83d280cf 0x69e284819b80ce 0x7f624382bb0cc9 0x8e40fe82590921)) (q (w 0x14d446485130336 0xb9c03381a70712 0x26c05d419b8332 0xa74132409b87ba) (w 0xc7c094809b02f2 0xb9c0d3819b057e 0x17ec0bc409b80ce 0x1d0a04dc0670136))) (q (q (w 0x112205dc695018e 0x4a601589090056 0x1c420bcc0110e69 0x5e60bc802b0022) (w 0x17dc1f483370075 0x27cc114826d0b5a 0x13a41ce403b86ea 0x12e20cdc9f30712)) (q (w 0x8a415f80fb1216 0x17e42c485af04da 0x1214238833707d2 0x66c28d80ed07b6) (w 0x9ec0e581cf0076 0x4401782e70636 0x3b60158a588077 0xc6a0cdc6eb0bfd)))) (q (q (q (w 0xec1e980ed03ce 0xb9c01189bf00a2 0x4404d80670056 0xae0a681790252) (w 0x11cc21f85310f69 0x68c23887ff0bfe 0xf8c19b85850fea 0xee0a7884f1216)) (q (w 0x113c173802b063d 0x12fc3bb402b80ce 0x26e28d802480cf 0xaba045c08b0289) (w 0x1af2076c2cf045a 0x1c6453841298202 0x21543924179863e 0x1b74290825b0f4a))) (q (q (w 0x84c0d181b50e8e 0x19843e5850b05da 0xb0c114891d0582 0x2514460806103be) (w 0x1bea0d3c1df0cc2 0x6d60ef81a70c46 0x11c0da80790c0d 0x3e2023c82b034e)) (q (w 0xe9439241a7839e 0x18242ff85890be2 0x241401741b581a2 0x1904335897c839f) (w 0x280a0f3c6730d76 0x18d415441fd91c2 0x8b63e982c5059a 0x714117827d0d5d))))) (q (q (q (q (w 0xe4c1c8885c846f 0x3141fb86490292 0x13428c8660818b 0x96625f802f0366) (w 0xd3c30485d30151 0x8b41cf845d0dfe 0x77c03c83170cda 0xfd40098213042e)) (q (w 0x1eec28c87d7009a 0x22043dc877d0df2 0x1f4414b84bf005e 0xa5c12c84b70976) (w 0xe7c2d586e8845b 0x96e223802484b3 0x9212fc9c10db9 0x147401242638a3e))) (q (q (w 0xa76289802484cb 0x143a11dc23b0049 0x207401242a789b2 0x68626c81a08577) (w 0x912160c4ed0049 0xf04012424589b2 0x90e26c8242859f 0x1712120c2410049)) (q (w 0x136442f42e389b2 0xcde48d80248647 0x25521a7c4d90855 0x13644fc438989b2) (w 0xe864c98024873b 0x18621d2ca050049 0x13640cf43c189b2 0xf1e26c8a76833f)))) (q (q (q (w 0x10c20f2c4d903c9 0xa5401243d389b2 0x59626c8164852b 0xf0a11fc23f0049) (w 0x136404c43c389b2 0xf6626c83d88133 0x9215bc2b70049 0x13643084125824a)) (q (w 0x961e6802487b7 0x1bca1e6c4d90ba9 0x12d43ac43e389b2 0x102620486a28857) (w 0x1d5a04fc285013d 0x1b5a218c74f096e 0x14ea21dc6b702aa 0x10a429d44458926))) (q (q (w 0x1a02214c4f50e42 0x55439c44478e7a 0xbec13444498d8a 0x1a92227c6310e62) (w 0x113e22784498892 0x113e22789d10cbd 0x1b9a238c6310e61 0x53449d8625126e)) (q (w 0x111e22384710892 0x4960928a470741 0x1cb2186c19d0619 0x8c529882b07ea) (w 0xdf42398151052a 0x175c26883970a92 0x13cc4c5825b0656 0x4d433f82f903f6)))))) (q (q (q (q (q (w 0x674133830d0a9e 0x67409284a5066e 0x22fc1824125894a 0x153c23b81fb05c6) (w 0x54609284a5061a 0xf5446e425b9316 0x67442c867f0646 0x544252832b07a6)) (q (w 0x11a4246419d824a 0x7ec12d84d1033a 0x12940928151073a 0x6540ea81ba824b) (w 0x14b4400831082a3 0x7e43c98763033b 0x676142819c84b7 0xb5414ac4950a7d))) (q (q (w 0xcfc2f1858d0ab6 0x70e0e1834d0042 0xbe61368a4104d5 0x1eac36981550d65) (w 0xcd401b840a861b 0xcae21683238a92 0xe0a19fc00b00be 0xcfc0a7434d8946)) (q (w 0x49405f834d061a 0x10d41d38011089e 0x1b441958678867f 0xc341a6805f067e) (w 0x2fc008844f024a 0xcae0058435074e 0xcfe294803101f1 0xdf614d829f0019)))) (q (q (q (w 0xc6407c82f50941 0xf7419f85c706fa 0xdc020438387ae 0xe0c2a483350646) (w 0xc3419586d10cf2 0x4940a680bf069a 0x1061d38011089e 0x17f21bec37d0641)) (q (w 0xe1a1c1c6f702aa 0xc4191865b004e 0x53c1be805f0706 0xd3422781250082) (w 0xe9c05f830d0022 0x9e21a832b029a 0x278a020c93712f9 0x17e18f883f126e))) (q (q (w 0x26c186c4bb0e7d 0x27f430a83548647 0x1d1c399873b145a 0x95c04e82448657) (w 0x90a122c2bf0276 0x13d430f425784aa 0x46e117811a869b 0x16a42de82ad0861)) (q (w 0xfd4415435584e2 0x164c442437d94a6 0x1f0c25887888707 0xa141fa84ae870f) (w 0xe1e22c8386873b 0x4e21d0c4cd0ded 0x1fb2022c045009e 0x56c34140498092))))) (q (q (q (q (w 0x1141d3404f8d8e 0x166c4bd4045829a 0x13d402443dd870e 0xd3a024c52d0a62) (w 0xcd2199c33306d2 0xe1c4024335870e 0xda61c38858869f 0x32007c387001d)) (q (w 0xe1c004400d870e 0x102e1c385068013 0x123a1afc38706bd 0xe1c203442d870e) (w 0x10de1c38436880f 0x252a224c3870c25 0xe1c4bd444f870e 0x11c61c389f088b3))) (q (q (w 0x1c4a242c387130d 0xe1c2a44487870e 0x3061c380c0891f 0x982150c3870541) (w 0xe1c0794261870e 0x12461c3863481e7 0x1cda24ac3870e1d 0xe1c1f144a1870e)) (q (w 0x115e1c3845687c7 0x1c9a19fc387067d 0xb9c0bc4387818e 0xd440724179863e) (w 0x102173c37101c6 0x1060b9859b1276 0xaa1a8c4b70eed 0x24dc1ee44a38a42)))) (q (q (q (w 0x1d8434384a59276 0x12be0a6816102b6 0x12d63a8893b07b9 0x12e6216810b0275) (w 0x162447b88c10e99 0xfac4a680610bf2 0x1366193832501a2 0x55426c85210ef1)) (q (w 0x1dec1a8877f0d56 0x2214162849089b3 0x10dc08c819c89d3 0x124424d8473058a) (w 0x231a08cc49909a2 0x26c3a683270652 0x17cc03086291182 0x1de4068894d07d6))) (q (q (w 0x1dec26c84af0a42 0xd443bf8327064a 0xc940338716864b 0x12ec3bb40678d96) (w 0x19e03383258efa 0x19c39985230649 0xc9620e843c80cf 0x61215ac2cb0569)) (q (w 0x6cc0f081890226 0x6260d88216830b 0x51a0d9c48f09a9 0xedc05a43278ffa) (w 0xca60ca85de816b 0x1d0c3f282010eb1 0x110a1a8c7e70ede 0xe3428143b787ee)))))))))) (q (q (q (q (w 0x219a1f5c5850bea 0x169221bc443036a 0x76c1e0443d82ee 0x5543d841db85da) (w 0x22a1e0c6b90db2 0xf0429087a101a2 0x42c07d87590db2 0x221445644af8226)) (q (w 0x16ec2b085c91216 0x10ac2ee82b50b86 0x1b6407d84af0ede 0x8bc22f810b0d72) (w 0xad63a181130eb2 0xad2257c09b0fa5 0xad625787d30a46 0x1ec2257c2210edd))) (q (q (w 0x4b2268c6d902b6 0x1e3a096c0670e36 0x2a6c53744d984b2 0x5d407c829b053e) (w 0x302276c0370166 0xa7c0758a6f00b6 0x13b419081750536 0x3ae0ba80b3006e)) (q (w 0xfa429884670385 0x17c432387ff070e 0x6d427e84ff0b5e 0x18242ff86010c06) (w 0x1344144854309e2 0x34420e87c10e02 0x13620e1c0670db2 0x1a54075867102be)))) (q (q (q (w 0x160421687e70386 0xb3c15a8415083a 0x1b6406887e50eb2 0x9941b187b10f42) (w 0x23dc406854281d7 0x1ec407586b90782 0xb3c15a8415083a 0x1b6406887e50eb2)) (q (w 0x1f9a075c2650f42 0xe0c21582cd0b02 0x1ec4075876f02c2 0xad420a841d0db2) (w 0x9943d08759059e 0x160421540eb8fca 0x1d0c3b783510706 0x1f942a186090ba6))) (q (q (w 0x1d0c14e80ea8387 0x122416140eb84c6 0x3ac00382bb056e 0x2c15a82cf0836) (w 0xb3c15a800b1322 0xade30b847481d7 0x1a5215dc80f0a5d 0x1ec40b087a1018a)) (w 0x1ec420e8274818b 0x1e3c36c896d082a 0x2758ce2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(2,102265051635847),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1581239),(12,2535548817783202240660741470543901),(17,14362787926),(18,71031291772857637833588850),(19,139104395960353),(20,106115490029721),(21,139102583791803),(22,123314123386405015691821122),(23,1425454),(25,65289410679054060817121415),(28,1035907084434268175),(29,22655851422340608244730206434835578679463547977750),(32,106113409425438),(33,770203506942501000),(34,8117481728719608438817),(35,1116995523670302840),(36,931007081019790585770514645048),(38,1035928528602734689),(39,837753100084658209),(40,117659959230487),(47,1139516819335487518),(51,67),(53,9664061455),(58,1582191371073917348503010435743750),(59,475421870977296535680889659425),(69,477879613958434222971333853206),(71,13909362977973501091862),(72,12953493683),(73,708186330525489717430808944659),(74,2028471242300489109506482273075206),(75,111838108835827811588161620),(76,76473708761182572816007283),(77,1892466),(79,309521584070553915114050027549),(80,846837433184266311048850833439),(83,846779546028318867),(84,7870367244415686452791706793541649),(86,64987511238522682488291475),(87,74960522092585458615976088),(90,64987621918987124745617555),(93,8855256894083166822423),(94,9298244509318241542319),(95,10470162465),(96,547217860042301974545221910664),(98,72543445067950019484065823),(110,114852565094406978030247963),(111,963870386218524806),(115,284752505349182113926925770781),(116,1400667868462891030),(117,131951261270128),(118,11585073224685896048666),(121,66800678634040638034854036),(122,65289410557456870878118033),(131,12987016787981636984849),(138,16108044367),(139,1134986279256858705),(140,626470506329711046816535339040),(141,777520042879117319142489129015),(142,130872676851656352961331255),(146,139104395567159),(148,9150287688076464742427),(149,8855274888140710928435),(150,389299645075102643614248539636182877913105),(152,1414190210337841178),(153,57123921881760154756759566),(154,1139543211641249949),(159,12886147105),(160,132506923581645),(167,85772107784223),(168,1035930730847658157),(169,19647221500728248306376718),(171,10201727009),(174,869298093518168209),(177,14362001441),(178,1135043453391888462),(179,85771571437601),(181,12885540897),(188,8892384591956231446688),(189,19647258430245742634549270),(192,8892384600202501546150),(193,194620672491619),(194,8670987630975894544551),(195,94018043199622),(196,127005338443918),(197,124806650757288),(199,14905419600110310195234),(200,1058457524204880006),(201,66498890031615083761713286),(204,139104932995265),(205,874021033058849703535061688342),(206,36574286156377732552253472),(207,76473708761163329214783603),(208,15705333875),(211,70427898747188300177637512),(213,10847144907794660253702),(214,93468891430958),(217,132506990575761),(218,106690950599804599530684447),(220,118210385412143),(221,1035927981598785704),(225,2765619110586170943042003110933423612049940512),(228,1134986279256711183),(230,15436611648),(231,1058448728715903022),(233,10994736874783114616842),(236,846779545893945483),(237,71031291804397131225342067),(240,129207784300683),(241,1058470170803527819),(242,626472622171607639805522198643),(243,7121150361715688087585),(244,128655746220065),(245,139104395960509),(250,11843327642267988451354),(252,1116998272918601785),(254,869289297358094414),(255,5111711971772808855189187672096916),(256,96718677800160054364004384),(258,15436283928),(259,3288653839),(268,15704342631),(272,131948912058401),(274,93696068076206599713513494),(275,2271877479334687806636249575604240),(278,69521130658506892114133023),(281,14905428604010761609222),(282,14942159955973048975366),(283,427413762655321143917864083924467887513646),(285,102816485367922),(287,842273747041992818),(288,102816350888050),(289,837769598330101875),(290,544750443698991235197847158899),(291,56221839838157080735432850),(293,106115221397649),(296,14020088496554242416693),(299,851282596369686643),(300,29319845682366284872990737),(301,614076294640027436117242904608),(302,7969808679346279465096),(303,1116976276981882910),(304,1058452027854938272),(305,1499250),(306,1761394),(308,106115489833105),(313,1121502420826038368),(314,72543297647144011427872880),(315,7121262959953581621264),(316,9298240006267967332527),(326,1966314),(329,129204361502859),(330,14020088496555383291949),(331,1884256),(332,65288746528717261354746001),(334,2039922),(336,1121502422503907500),(339,1117027411990839411),(340,16913318012),(346,131951798411376),(347,15053047625036465766440),(349,1400686012351053880),(352,15235440754),(363,37781108803955435071840270),(364,123617277192009961460531234),(366,76169447853639547732762748),(367,1000293334364073784938147889181),(369,15436898419),(371,209530010150096005081521412084636491548285924710367238),(376,8560329705973458714759),(380,767611684168065468537604784168),(382,76472675473257231524511897),(383,14429650968),(386,1917158),(390,126456051654710),(391,11806479192865622130736),(395,15436562490),(401,100063209185334),(402,1585388571379564624),(403,19647110820264355939172366),(404,1058472368484507821),(405,4192877687674215211631825992392432482469347382),(406,14794739153262386675778),(407,136355548954703),(409,1058466873074098291),(410,14228750536),(411,139104060350578),(412,3579060206902842753046),(414,819734300642762767),(415,534848433988481306033139097735),(418,37781108803955435071840278),(420,284752808613717738307371589654),(422,37783396492984790827851801),(423,119311441690777),(426,579412155650027063224675123222),(427,8892371099301103132841),(429,36574249186331140179812377),(430,1116971880478400527),(431,1139543212648243404),(432,56826413324833400894414988),(433,1117024663345430617),(436,16980353224),(441,117570471175457090184601610),(442,1139543212648358057),(446,136355146047575),(447,14094540954),(448,1117010367815032890),(449,299610809352780439751368302624),(450,309519768837001462063827255318),(451,11437526309087280939033),(452,6899902034917157068915),(462,36574175444400187866800160),(464,864771402066083873),(466,933918),(467,12886179873),(468,8892253969423082332296),(474,916177787546131376591931326482),(475,12986944724889504055321),(476,12987052816778589241376),(478,105563317608481),(480,131951865233441),(481,8634040081488521805939),(482,61056435924611024069853206),(483,1139543209829310579),(486,950359589014364275),(487,9335137971074227364009),(489,1139547061341495411),(492,6899902032168378056819),(493,777502511240898437642916806682),(494,7121253956603356618905),(495,29319845686869884500394006),(496,1000285777286429109445917474850),(497,9335169526511544508531),(498,12618608874393092939858),(501,86744006617557646042390553),(502,1080925489730166817),(504,122408203798455938494070850),(515,136903761952921),(516,75263048690874751508447377),(517,1139547610761756872),(518,35063091916325800731099158),(524,126455179427873),(528,123314123386407213708361757),(530,12483674170),(532,517249969361716922252418927612285914939420),(534,14832697501),(536,15704997946),(539,594240538555127000835295731744),(540,1058452027854921882),(541,1053928081825996833),(542,136902150922385),(546,1711498158918238268),(547,12214255649),(548,98968060395688),(549,7674633752569162375303),(550,1425511),(551,139102315413658),(555,64987289796530653948436616),(556,98967791960232),(557,55616380669045303061651592),(558,3579064710499651502097),(565,1080981568514555993),(568,869298644482121896),(570,13282160193960348811304),(571,1121528813870096557),(574,103916399616155),(576,105563586043937),(578,98967590625448),(579,111064097464474),(583,132505379938449),(584,139104396075196),(586,869298643206906003),(587,262473513392659557448776220682),(589,139104396075209),(590,16107307089),(591,139103993348301),(592,1139544862318485693),(593,139103724642491),(594,869290946088640665),(595,1080994218401956012),(596,16107651130),(597,1135039063399170220),(599,131954281152545),(601,131945757794337),(602,106114617417881),(604,7379544394185233825939),(606,16644964472),(608,14905473672996545216558),(611,549957784193497929607120731413282958934050),(613,139104396075216),(614,7084207325725359611937),(615,1085497268072161425),(626,106390084357094681826557981),(627,12953493537),(628,792358098593123057195991621664),(629,1058472918575866025),(632,36574286124867380379582496),(637,14362820694),(640,1085494517078286505),(641,12618009843414642122777),(646,1135039612953878697),(648,127005338247303),(665,842269349062525062),(673,12987052816778924843040),(674,29319698112935438443741216),(677,9150638961153368858711),(680,14351864145614343323654),(681,309521584070576447955929595929),(682,14499438098204019736582),(683,14315123789751604543522),(684,15089733908562725388294),(685,14499591230488700059682),(686,15089887040847405711394),(687,3449143),(688,3514655),(689,3547451),(690,1139526167331815457),(692,138548935098401),(693,3481873),(696,3350805),(697,3514649),(698,3547417),(699,277330306866150144393750085666),(700,3416349),(702,131954280882240),(703,3547421),(704,139102315061402),(707,1116998272918749241),(708,3547423),(709,864791192133902366),(712,1035933474257379361),(714,2957667),(719,3383599),(721,11437526296992653131814),(723,3383607),(727,3547447),(729,2434136759790973803798492227059736),(732,3350841),(733,3383611),(734,3416379),(745,3547457),(748,11806479192865622130720),(749,14942313105852063088706),(752,15052993570294320398402),(754,1080944184179867760),(755,3383631),(756,11806479192865622065184),(757,3481935),(760,3383639),(762,3449175),(763,3514711),(770,3514721),(773,136352327729185),(781,277331515939597768003812868140),(782,3579060207452397232153),(783,4464634531228745654297),(784,8296213655892576140887563882840074),(785,9866182799),(786,106114483224733),(787,455612715245090992391564951686),(788,3416435),(789,3449203),(790,9150666030035837517881),(795,13651153631026661179442),(796,66498373085891165921099818),(797,9335137998015013806255),(798,1139543212648104124),(800,106114483200033),(803,3416445),(804,710606902247952746125117874198),(808,3383667),(809,58031317285805668635426830),(810,16913350780),(814,37783211921949166198521888),(816,16644882552),(830,11806461178465904492561),(834,309521584070553912365539541018),(837,37782916774043986778521632),(839,64684246315537051739750414),(843,1085495067169734827),(844,136349643120727),(851,6862891410292029530143),(863,1049465169229766826),(864,12618009843415447429145),(865,4464580488031405129753),(871,102814538014750),(874,85772107784222),(880,10201391128),(883,819754099772031030),(884,10551893412126692392977),(887,80273610948686),(897,1878069771875745852),(899,106115422855328),(901,1121523865061097589),(906,1121496374518825128),(909,7890565457472423925014783756255249),(910,1425504),(912,14020088512500852293692),(914,10551929453568162258958),(916,8892389116445774422183),(917,132506990731433),(936,106114214764697),(938,824254950284402785),(948,864790096045736000),(977,132506654941329),(991,1053941280395296874),(997,1116991675178483832),(1001,1966310),(1015,1966263),(1018,3383583),(1019,2629919),(1023,3449209),(1027,309521584070535900715876286496),(1028,36574286124865180886564896),(1035,11437499272096421175318),(1037,12886081569),(1039,129758144094347),(1040,10551974489564368805902),(1041,2629947),(1042,309514328670813196232205615135),(1044,19647258394216945615552526),(1045,16644915320),(1047,309521584070576447957808676896),(1050,851266649557827614),(1051,2892097),(1052,1445708812874547232),(1055,139101174341792),(1057,29319845722916825407553568),(1058,1103488024195801248),(1063,26599578080272879938953242),(1064,1139543212648267957),(1065,26296202859679909463449626),(1069,1117010367546597430),(1072,14315123807345938333762),(1075,1966110),(1076,106115422945453),(1079,26599578080260235488075790),(1080,8375664084311025746090),(1081,1884190),(1082,1916958),(1085,12885426223),(1086,19647110820264355939139598),(1090,11806461178467179749408),(1092,1035930179346415643),(1096,15704965174),(1097,15704899680),(1101,3039543),(1102,65289669010057027776749704),(1105,15705047104),(1108,1135043453391888414),(1116,132506990510224),(1119,1139543212648317098),(1120,129205167054990),(1121,1139544862318485724),(1124,2040035),(1126,120960373448851),(1127,11585073225236054728730),(1131,1139544860908855483),(1135,13872496542762007986201),(1136,12953493664),(1139,309504657042854804172140847118),(1140,16926990841650492131688462),(1141,11806479192865420607517),(1143,16174940265),(1144,1292586425275514912),(1145,29319698112917294823981070),(1146,139101174235293),(1150,16926990841650492131721238),(1151,26599578134303431016497166),(1152,29319698112917294823981078),(1153,12987052816778052313120),(1154,1058448728716075162),(1157,10551929453568162258970),(1158,12214255663),(1160,123615100291544634567647238),(1161,129206710657163),(1162,16175169617),(1163,11806479223652350337056),(1164,11437373169657520209951),(1166,102816485294234),(1167,15436529718),(1170,16107618358),(1171,96218408689799),(1172,1058449279075868826),(1174,57128423418805974448898184),(1175,12953550881),(1176,309521584070535900715809177632),(1179,106114214789273),(1180,1139516820744831129),(1181,106115020071065),(1186,127005338452137),(1187,869296444452053046),(1192,623992811276126011666770133146),(1193,98416425255046),(1196,11141234734),(1198,11437499272096421175334),(1202,12617969311018801094687),(1203,106114214731921),(1205,102265051004955),(1206,1080966175620202523),(1207,925792),(1208,1966176),(1209,12987070831177165439005),(1210,1085496717980590253),(1211,26296202859679909463449614),(1214,98967590600734),(1222,1139539913509036205),(1223,139104396075240),(1224,128656954572938),(1228,111063292403859),(1230,76171219011303095642980518),(1232,96218610016391),(1233,788210208870621214),(1236,120959836332171),(1237,129207381500043),(1239,1053944579802652841),(1242,385054),(1244,1139544862318485692),(1245,11409866798),(1250,1053959970750283865),(1251,869298643206905886),(1252,1121502422503882782),(1253,15503081502),(1255,1121502422637977753),(1257,702640713217220636),(1258,130305752514731),(1260,53331750010897),(1267,1425515),(1269,129205234262191),(1270,102815746973742),(1271,129204361732262),(1273,8633923006042299809964),(1279,123615100178952994481725446),(1280,12953518113),(1281,98967590600782),(1285,10335526995),(1286,1425438),(1287,96218677321863),(1289,12986944725439192760335),(1291,98967590600800),(1293,309521584070576445756839034909),(1294,12987052816778924785689),(1295,1035926881885814886),(1296,11437373169657520111647),(1298,786479),(1299,1916975),(1302,122408351372412926619615298),(1303,123315045737123898500644930),(1309,10847144909444330348550),(1311,102816485187731),(1313,123617129618052973334986786),(1314,1884207),(1319,1884334),(1321,1917024),(1322,1966127),(1324,1966254),(1325,20771215915288153484462606280588328994),(1327,12654858277971051143182),(1328,76473450479741741410123854),(1329,206716307021912),(1330,215421213946507966182341214239),(1332,7859033637662647066764),(1333,1116992768381034553),(1334,810742502202245148),(1335,1080962878159519856),(1336,1135039612953886909),(1338,1085495066498539680),(1341,1139535513248047272),(1343,106115221364881),(1344,10551974491763392094230),(1346,106115221397657),(1348,106394622395774242019573792),(1353,1134992874514653262),(1354,1121502421430018193),(1357,106114483200145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539828,get4 s2539828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96410f822314b5 0x1a416688290672 0x1f9c3b787b101a2 0x9d42c081730db2) (w 0x1c3388627029a 0x1d6415a87c10e02 0x96603387430f1e 0x5340b883450d71)) (q (w 0x1ae41e0834482e3 0x5c407780370972 0x2c4a9809d0452 0x70a077c6d9000e) (w 0x1ec420e80f302ee 0xdfc20a84090782 0x3bc3f3844f0b02 0xad412c86d901a2))) (q (q (w 0x1c0058953013a 0x95c3a187590156 0x90c1298249032e 0x3be3d087ef01d6) (w 0x16b43028a1d0f61 0xa241ad826d071a 0x105420e85150fca 0x1e843c787590fa6)) (q (w 0xad43a180bb0d2a 0x1e8407580ab0452 0x1f4a05dc7ef01de 0x2ee05d80ef8a42) (w 0x26440b8c1df14b1 0x70e15a80ab0016 0x296424684eb05c5 0x10e453784ab0386)))) (q (q (q (w 0x26441bf823901d6 0x70e15a80ab0016 0x27c0ca87150fc9 0x1d0c20e86b9060e) (w 0x1b6204fc76f0fce 0x4bc43880f3018a 0x24a413c809f03b6 0x29643b7822106fe)) (q (w 0x8e4466809d01d6 0x70c4c8878f047a 0x254c05580bb01de 0x5c415a80070016) (w 0xad4055800b1322 0x23243f2409d8176 0xb142a38383091a 0x5a452c892903be))) (q (q (w 0xac35c87b10ede 0x233420e809d0b02 0x2c4c8823d0e86 0x1e8405d82b50156) (w 0x29540e7409d81de 0x5641c2409f822a 0x1e3a05dc2830186 0x27604e82b5013e)) (q (w 0x10dc1f583911041 0x56c3b780110e86 0x1e3c34a80c508d6 0x27e3d887a10db2) (w 0x105419983bb0669 0x14541b140c5885a 0xe4421b40f38fa6 0x34432481610292))))) (q (q (q (q (w 0xe4452f83e8822b 0x34421b812f871a 0xa7c14d8a6e82b3 0x5a454283c082d3) (w 0x1dbc0ac821303ae 0x1e3c0d180f3022a 0x27c3d887a10db2 0x27e52a802f051a)) (q (w 0xebc1c683250829 0x3cc08ac3e707d2 0x9c42d685f70c0a 0xad411780d1013e) (w 0x1e8436c87590f1e 0x276075809d0f62 0x3bc04e87ef0e85 0x22143fb8724813b))) (q (q (w 0x3ae03383f0813f 0x1562077c0670469 0x19c31040f380ce 0x5c6033832c82d3) (w 0x21820e1c0670bb5 0x19c2f041d780ce 0x886033855083b7 0x244211ac0670aa9)) (q (w 0x19c4ff423d80ce 0x94e033861a8487 0x28ba12bc0671459 0x19c00c425980ce) (w 0x9b603383728033 0xa13ac0670841 0x19c016400380ce 0x1d60338074805b)))) (q (q (q (w 0x10a2141c0670e35 0x19c17342b580ce 0xb3e1f6876e80cf 0x9da173c14f0da9) (w 0x1d441ee42778022 0xc9639489ee860f 0x1a6c3ba864105b9 0x56c0b085690cee)) (q (w 0xb763db86df02be 0x14ba196c28900cd 0x1512112c285044a 0x5be03e811702de) (w 0xd1644484bb12d5 0xfe156803f055d 0x14fa0fac1f50625 0x10fa098c2d50262))) (q (q (w 0x17c430283e71416 0xa157c5c90ba2 0xf40728093002a 0x1e4c14486888007) (w 0x10744ea8638802b 0x1b742a9872b1152 0x125417d883504f6 0x9a41258515058a)) (q (w 0xe944338873045e 0x85c10989a303a2 0x9a40d889c68127 0x44223809310e6) (w 0x1b3c0ab82e7009e 0x56c0b680e1027e 0x1792049c15b141a 0x55a0b6c6ef0962)))))) (q (q (q (q (q (w 0x82c01741b183ce 0x6c40b341e7855a 0x1da0d8c81b02cf 0xa4c017407780f2) (w 0x13340b581b1097e 0x5ac25f802f0a22 0x58436341b18362 0x5843ba43518e96)) (q (w 0x16426643638dbe 0x534044844b06e7 0x206c03b8481077a 0x28c48281fe8113) (w 0xf5c1af80d301be 0x28e05c80f908b6 0x34e1af81a7131d 0x37e2c884bb02d5))) (q (q (w 0x267418140f988f6 0xcc40ca81970972 0x1e403b80a30396 0xea405c80d3032e) (w 0xef440d8481006a 0x37a051c0f9029a 0x212051c0a30312 0x3c403b80d906e6)) (q (w 0x2e4051840308ae 0x12041de80350752 0x22203bc14d1036 0x135a044c81b091e) (w 0x1dc247833508fe 0xef424080350752 0x23c203bc14d1036 0x23c29740a387ea)))) (q (q (q (w 0x34e0958742811f 0x8bc14480c311f9 0x233c411888481bf 0x9ec0d1826a81f3) (w 0xb140e8831b0426 0x16b42e188cf0566 0xc412e412b845e 0x1a9c363418981b2)) (q (w 0x65e04982fe832b 0x11d20d3c2e513d5 0x11840c183530b2a 0x137c296852f12de) (w 0x16a42d386290c66 0x99427a822f102e 0x1ed447a82890f6e 0x120c34681bd152a))) (q (q (w 0x69e52981a70ea6 0x4413980af0495 0xb9c36880c3034e 0x44223814d02ae) (w 0x1c72057c1970d1a 0x1132057c0af032e 0x259c50f8a9b08b2 0x2bc290893b1536)) (q (w 0x25f40aa8a1682af 0x46c0f3419794da 0x193c2d7856312ba 0x109c132822f0e42) (w 0x20fc3838569032a 0xa7c15181970dba 0x44223814d04f6 0x1b4449782c5015e))))) (q (q (q (q (w 0x46e50081570d3a 0x1ad20d3c521052d 0x55435684bb0a42 0x139c0ab811b034e) (w 0x2fc49d80ae8237 0xc1c38e41578236 0x55c08d80bf015e 0x121a057c11b02ce)) (q (w 0x12fc0b5411b86d6 0x21c03c802f02af 0xe9c0a6834f00ba 0x2bc09f881b0062) (w 0x241a1889c80f3 0x23402e805b066a 0x62407880f70172 0x206c06c803100f2))) (q (q (w 0x2bc0a6813f074e 0x1e62c887ac8013 0x206a046c3510ea5 0xc409f41a7815e) (w 0x6e2018c0af034e 0xa944d0802f0966 0x3dc0c485250a2e 0x36407880b9091e)) (q (w 0xe9c09f8031029a 0xc600480af1036 0x12ba06cc4ad095d 0x100c247816b0962) (w 0x2409f881b0062 0x42c2094009815e 0x26a41d04031877e 0x2bc1d380090062)))) (q (q (q (w 0xd0424783648063 0x12c414b87b108f2 0x5ac40d813f006e 0x22401740f1815e) (w 0x3c425884bf059e 0xd3c21780af02d6 0xc409f842d0866 0x3d2044c0af074e)) (q (w 0x354059842d069e 0x4fc01884330112 0xc6057881b074e 0xefc085856505b9) (w 0x1eda044c0af074e 0xdc04240f186c6 0x12c1b580b9066a 0xe8421a8059008a))) (q (q (w 0x240a6808901e2 0x2bc40d83a7027e 0x123c06c40458062 0x7a419a8037010e) (w 0xdb4025836b14d2 0xe9c09f814d00b2 0x115a025c0af1036 0x216219842d006e)) (q (w 0x21409d825503fd 0xe8405983bf015a 0x4fc004814d0096 0x14dc057881b074e) (w 0x43c08583a08097 0xe9c01880450096 0x2892018c009015e 0x6c445140458126))))))) (q (q (q (q (q (q (w 0x2160e085b28097 0x21e05b82e9026d 0xd841d0810d03b1 0x240a6805b05da) (w 0x206c1d3813f0062 0x46c1a7405b815e 0xc409f810d080a 0x992044c0af074e)) (q (w 0xe9c086800b07b2 0xa62005c031015e 0x16c006800b01b6 0x534057813f1036) (w 0xe9c08680870112 0x2bc0a68031027e 0x21c00680350086 0x4fc018814d021a))) (q (q (w 0x16c057881b074e 0x3c01a80c08017 0x35405980870272 0x53400583a10212) (w 0xe9c09f80310012 0x2e02d80af1036 0xcd400782390169 0x35405980f5006a)) (q (w 0xe841a784570212 0x16c005805900ba 0x53409f83a71036 0x260188009015e) (w 0x2e349815b0dad 0xbdc17989670f7d 0x53418c400d83d2 0x1efa018c1e9001a)))) (q (q (q (w 0x574018829b1536 0x2e00581e9001a 0x2c337815f0dad 0x152c3cf400b8876) (w 0xc12006c5210a2a 0x4ac01740318a42 0x157c15982710416 0x160c2c285610b7a)) (q (w 0x1e7c068800b1216 0x1d5c11786d70062 0x129a01ac0110e82 0x80c1c582a70332) (w 0x4f42a7854d0172 0x5cc17d82fd0276 0xd407d81010d6e 0x21201ac7570dae))) (q (q (w 0x3b4138854305a6 0x16f42af85ff119e 0x39c2c185850fea 0x10d435b81011502) (w 0x1ef437e8035083a 0x34407083090016 0x8bc36b80310f3e 0xd600887410eae)) (q (w 0x9c42a182d10109 0x157c2ff88cf0262 0x16143fa85bd0c8e 0x34448588530b06) (w 0xa540b84043845e 0xa442d985b505aa 0x164126825080b3 0x7041f783f300b3))))) (q (q (q (q (w 0x205c1388543087e 0x1fd4323855f0bfe 0x16e11785830b0a 0xec427c83ef0819) (w 0x2c19c878c80bb 0x1d04018879f01a2 0x1d2042c6d70022 0x83c00d8391025a)) (q (w 0x16bc30282710882 0x1e32043c64f0c9a 0x16b430284410722 0x1640e082710113) (w 0x16c3928087010a 0x3840218103020a 0xd43f0805d0612 0x1e7c0688757045e))) (q (q (w 0x443a086d70062 0x16637e87bd0016 0x63c138801b01dd 0x1c8430482d50b5e) (w 0x1642a1828704fe 0x41402d8725010e 0xc2407080430206 0x8bc01a87e100ba)) (q (w 0xc43cf80d10eae 0x2c00887410dae 0x2462021c6fd0f7a 0x16c39280430112) (w 0xc2400587bd0dfa 0x8bc01a87e101c2 0x443a080d10eae 0x10e018879f0dae)))) (q (q (q (w 0xa0c02cc43d0cdd 0x1ef437e83f303ae 0xc43cf80d10016 0x16e36b80110e82) (w 0x110c1a5801d0129 0x3441a48965010b 0x17dc4298977007a 0x8bc48c85ad0c0a)) (q (w 0xfd402d87de810f 0x16b42b0808700b7 0x2c3de86fd1232 0x3443ab822f00ba) (w 0x1e7c36b80110e82 0x1f8402184230062 0x16c3cf4087806a 0x8f4095405b8062))) (q (q (w 0x9c4107801b005e 0x16c2c285610abe 0x1743de86fd005a 0x1d040688757045e) (w 0xc43cf86d70022 0xd43f080430846 0x110c1c7878c80b7 0x1fd42fa85ff07d2)) (q (w 0xba02ec00b0b0a 0x16b4138820f096a 0x259404283e88113 0x41404485f70c0a) (w 0x2c02d805d1216 0x1adc018879f01a2 0x1ef437e86d70032 0x443a08757045e)))))) (q (q (q (q (q (w 0xd43f080430846 0xfa41a584428033 0x16e2118259005a 0x6a41f4800d0fa1) (w 0xc43cf80d10042 0x3636b80110e82 0x233c16a82d10ab9 0x70402d800d047a)) (q (w 0x157c2fa85ff04e2 0x160c2c287f50b7a 0x10c04380190e4a 0x1d5c11780350fc2) (w 0x34400587bd0dfa 0x443a080310f3e 0x10742a1400d8dae 0xb9408887df048a))) (q (q (w 0x440058173139e 0x6600680310f3e 0xa44127824d0245 0x34442982710382) (w 0x16142af85830af2 0x5dc33740359216 0x4841628053063a 0x8ac07980b10246)) (q (w 0x15c42dc80350462 0x15e407083090dfa 0x443a0890b0b06 0x19ba021c7df0546) (w 0x14ca029c3a314fe 0xafc15e89f30226 0x21a40588123058a 0x4c00082290456)))) (q (q (q (w 0x16dc2b78043006a 0x14c0e18171005a 0x1f7c1ef83ef0546 0x25cc272842707e6) (w 0x15e42ff80190d6e 0x1ef448585830fea 0x34407083090016 0x1b5c00887410f3e)) (q (w 0xc4006802b0fc2 0x28842af857a8003 0x19bc02a81a9024e 0x29fc148855d0fa2) (w 0xb843df81bd0a2a 0x21a415f80b1058a 0x1ef437e82290456 0x38400887410612))) (q (q (w 0x273c35b85b90ae2 0x6c13840198fbe 0x3443fa85a70e4a 0xa4416f8250806b) (w 0x34448c82710382 0x15603280588087 0x14c2af81c30085 0x17fc39284410b0a)) (q (w 0x6401a864500aa 0x273c35b80fd0486 0xfbc1fa83f30fbe 0xc2400587bd0dfa) (w 0x1b5c07080110e82 0x3401587e10f3e 0x16e400080fb0062 0xecc00e80f28033))))) (q (q (q (q (w 0x1c944b283e9007a 0x18242ff85890be2 0x1f7a01ac0d1087e 0xd41fa80190546) (w 0x443a0800b0dfa 0x4018879f0dae 0x1f7c27a84f08033 0x1e7c005827b0546)) (q (w 0xc4006802b0fc2 0xf60da878c806b 0x1d0400583f50a86 0xc43cf86d70022) (w 0x2c01e843e80b3 0xc43cf80110e82 0xdec29f403d8dae 0xafc05882c5024e))) (q (q (w 0x16c402182290456 0x15411080ef0ada 0x15fc2d786470e4a 0x110430486010b12) (w 0xf41f7802d00a6 0x273c35b80ff01fa 0x6401a80590fbe 0xc2400587bd0dfa)) (q (w 0x1b5c07080110e82 0x3401587e10f3e 0x6600080fb0062 0x1adc0b982e50489) (w 0x3ec00c841d084e 0x3401587e10002 0x1f42000c0310022 0x404d800d8432)))) (q (q (q (w 0x1f7c28b89c48003 0x6600086930802 0x1b5a016c5150609 0xd607d875701be) (w 0x235c2d788170ead 0xd3427985f90fc2 0x31c144861f0d82 0x443a080010d26)) (q (w 0xec21386b6807b 0xac08887e10dae 0xebc20a80fb006a 0x31c144800b007a) (w 0x26c0d080310f3e 0x1a4c00c802d0fbe 0xae00887410002 0x107421f819b09e1))) (q (q (w 0x64005809b0056 0x31c01687df0512 0x434980310f3e 0x600680110e82) (w 0xedc1c6839110dd 0x8bc138400d836a 0xae0ea802e8033 0xf1c24882f50dcd)) (q (w 0x118c23386c2805b 0x10fc00b832c8063 0x16bc2ff80e504de 0x17e42f881050aea) (w 0x5e281884f0c3a 0x10fa01ac8c1005d 0x17fc0718003023e 0x17e42f885890aea)))))))) (q (q (q (q (q (q (q (w 0x140c427886f002e 0x284c0a440038512 0xf9a01dc649036a 0x1ffc2af85f5044a) (w 0x10e0088328807b 0x14e0d580ef0b31 0x205c02ac30b046d 0x63c16480a880b3)) (q (w 0x52406780ef0442 0x18242e985890cfa 0x11742218103020a 0x1cec19e865f073e) (w 0x1d2a02ec7350dca 0x3441c0874f0076 0xee403f807480cb 0x740818105062a))) (q (q (w 0xd2447e85cd0c06 0x1e4c0fc868f007a 0x8c068803b0dda 0x4bc1dc403b845e) (w 0x1642f4407f836a 0x1662e985af0ac6 0x5aa042c85112f9 0x62043c1e9096e)) (q (w 0x7ec22c401981a2 0x216c02e87468113 0x17627d87310e5e 0x1d7436e88e70ce9) (w 0x3441918734815b 0x5ac25d8078815f 0xe7c05186e880f3 0x2c63a3865f0147)))) (q (q (q (w 0x233a05aca630f91 0x1dcc3a387ed059a 0x31e16680f88183 0x1963a9806509f5) (w 0x1d8c3c984e90e69 0x1cd4100879481ab 0x3663b1874f0f26 0x2a433e82c907c1)) (q (w 0x14aa054c22101de 0x14ec32587ff11de 0x13d416684d50926 0xe64211844081b7) (w 0x12841ea844e81c3 0xf4c248849b066a 0x240c11e825881c7 0x110432c8669028a))) (q (q (w 0x1c403487f50c0a 0x20a42e485d10722 0x3ba072c2cd0bd2 0x60c108860d003e) (w 0xebc27084dd0556 0x3ec0828103082a 0x1fd424181471052 0xc4c2e486510b3e)) (q (w 0x25e0c1809681db 0x8f430785ef00b6 0x1bc10682b10286 0x14f420e841f01da) (w 0x17c432886470c0a 0x17242e585d10b76 0x16e16684830626 0x1be23a82570c29))))) (q (q (q (q (w 0x148c397852100c9 0x274c41c84e880cb 0x153c20e84350d4a 0x3b624c82c50596) (w 0x22e207ac0cd01dd 0x15a07bc3d30932 0x204070856703e2 0x15ac302826d055a)) (q (w 0x173c2e881050b76 0x17a405688290b92 0x8bc1cf8153059a 0x1d1c33a835d0fda) (w 0xde422040578e12 0x15ac30281db0102 0x17441ff83fd047a 0xc540b780cd0b9e))) (q (q (w 0x45c142832710fa 0x1d2438687cd0cee 0x5a430680968103 0x76c0e1818d0bda) (w 0x107c229825302e2 0x14ec0708903020a 0x191c30281470e42 0x172c2e887f50ca2)) (q (w 0xb3427a85e90b92 0x50c07240818102 0x20419e81c9018e 0x40c07a405780ae) (w 0x13042dd803f0103 0x8bc0638385059a 0x1cd40fc87950b92 0x15c376879301b2)))) (q (q (q (w 0x9b4141405788be 0x9f42e185570ac2 0x396111821f00aa 0x3d60e980ef0b39) (w 0xe1441280fd819a 0x2b4082810301ca 0xd743f6822f043e 0x1f2438487470cea)) (q (w 0x131c44d82f8815b 0x148427d40e58b32 0x8bc142897701ff 0xa2c403410d8e92) (w 0x148c290805d10b6 0x39202ec065059a 0xd4c0bf81ed04ae 0x201c32e8451038e))) (q (q (w 0x8bc142819d104a 0x43416684f500ba 0x130c02b80ad08be 0x120c291806501ee) (w 0x31c0a1838480bb 0x17419e81c9050a 0x3dc2618057015a 0x176241852300ca)) (q (w 0xe1426081050101 0x1cd40fc8795018e 0x15c056805d0dda 0x148c261848308be) (w 0xad202bc0f700ca 0x172c1e483530c8e 0x201c32e819d00bb 0x13d4117820105ae)))))) (q (q (q (q (q (w 0x1ce42c38069059a 0x1ed43c286670f6e 0x87402d40818f52 0x1bb433181650f2a) (w 0x20402b84bf0f0e 0x148c22f806501ee 0xffc0e3806e80af 0x13d4403865d033a)) (q (w 0x4941ba87ca80b7 0x11a44c6406f8e8e 0xbc1ba898f0dce 0x1bc07c8735097e) (w 0xf54162841501f6 0xcd446188510a9e 0xf4c24c84cf06d2 0xe6c19d839480df))) (q (q (w 0x1834077825700e2 0xebc1b384e30306 0x120c20e8415082e 0x7cc1cd82528103) (w 0x14f434584410796 0xab407080811086 0x179c32886470c0a 0x3ec08281030b76)) (q (w 0x7d42e485cb0ba2 0xb3411784830bd2 0x7dc040853e815b 0x89c2f5862b0c8a) (w 0x9f42e085bf0b76 0x8bc24181c500aa 0x40c08280fb059a 0xe140f680fc8103)))) (q (q (q (w 0x4140818081104a 0x206056822f0906 0x17bc20f81830769 0x32407984410c1e) (w 0x242c03680710722 0x18143158147028a 0x3042e185bf0ac2 0x1c243e484830102)) (q (w 0x12fc3a3822f0fda 0x17b404b40718f26 0x95c0b883f50c1a 0x384481841f0656) (w 0x191c3ff86050e42 0x172c2e685d10ca2 0x20627a873b0b92 0x13ec42d832b0a85))) (q (q (w 0x18143ff89030a42 0x7dc29d864d0c96 0x17a42ec81c5044e 0xb3427a8081122e) (w 0x117c39d86e50e92 0x246407f40818906 0x25e18a85c90b4e 0x122060c285045e)) (q (w 0x25742d386330a42 0xb1c11381c7037e 0xa1403e84c30592 0x392070c7cd0e1a) (w 0x7c0df81ed01de 0x16ec2d18817055a 0x38444285c90b4e 0x120c22f81050206))))) (q (q (q (q (w 0x1f343868285045e 0xf6c03680f4803f 0x16a42b085bd028e 0x89c0df895d0b5a) (w 0xb2416380c9019a 0x30400f80f911fa 0x130c241870d0f9a 0x7e142822f00fa)) (q (w 0xffc22880f304b1 0x414081817f019a 0xe14403819d0cba 0xb3427a80c7104a) (w 0x2041178285003e 0x1940378071097e 0x130c291805700fa 0x108c04a401f88be))) (q (q (w 0x414066863707fe 0xe1432888070cba 0x172411782cd018e 0x1cd40fc81650f2a) (w 0x7c3c386ed01b2 0x1f4261845f00e2 0x148c02b806500de 0x1974080805c803f)) (q (w 0x31c1008807033a 0x1ce42c382cd09ea 0x7c3d487b50f6e 0x148c02b806500de) (w 0x28ea02bc4a9003f 0x18bc2d785a314aa 0x183c2cc818309c6 0x1794009823d01de)))) (q (q (q (w 0x160421a89ab075e 0x3ec082810312da 0x4e04e87010906 0x25c009885301fd) (w 0xcbc06987430c5a 0x7c29184b108be 0xe7407f401380ae 0x1e3c3c985230e6a)) (q (w 0x16a009c01f0026 0x18b43f380ad059a 0xcbc38087c10e86 0x7c22f85230962) (w 0x1c0a02ec01300ae 0x36412d85cb098a 0x5943ca82cd0a46 0x7c009805d0f1e))) (q (q (w 0x26c00f897100ae 0x7e068803c8027 0x13ec1fa80d100fd 0x1dcc29187310a42) (w 0x4e00987630ece 0x9c07882cd0e41 0xdd450b403d883a 0x3aa02bc851026a)) (q (w 0x14bc0f680e506ee 0x71c39082ad0a76 0x12416684f5061e 0x18cc01e805701e2) (w 0x1ec42de86470b92 0x12c425f85a90b4e 0x111c2c3822f1232 0x120c22f816b0a46))))))) (q (q (q (q (q (q (w 0xe9c305808d02c6 0x5843d486f50012 0x45201ec09b0026 0x191432685f10c0a) (w 0x42c26984930a72 0x148c22380d10096 0xb3c27a84790756 0x10b421a84b10eea)) (q (w 0x1d9c1fa881b083a 0x15e3b1800902c6 0x214409a83750ed1 0x29401b892c80bb) (w 0x105406281ff0276 0x174025810b0166 0x206c09f8009029a 0x1dcc1d380570ece))) (q (q (w 0x1d8c2be8013007a 0xea009c09b007a 0x22445298a2706fa 0x4c218852109f6) (w 0x228c00980870a46 0x290c13a40378026 0x17fc467854305a6 0x160c3fa834b0b7a)) (q (w 0x39c540884f1202 0xee06883f50202 0x13ea01bc0370135 0x14071403d84ca) (w 0xdc14b8661009a 0x42c4d081868097 0x121426a8581075a 0x230c428833107aa)))) (q (q (q (w 0xf4c02584350132 0x126440f8975117e 0x247c01b82e303ca 0x12e01b8305006e) (w 0x103c00281930601 0x38c24888b9091e 0x161f184990996 0x1202bc037062d)) (q (w 0x207c0258125093e 0xb8c24c848b03ca 0x4643304005806e 0xc140258037000a) (w 0xdc3e94005806e 0x362002c0050097 0x174c27d8525061a 0x20bc327828507ea))) (q (q (w 0x198427a87210cba 0x17618b82a9059a 0xeb405b83590065 0x1a2406b80db048e) (w 0x2a4c403827b051e 0x249c27d822d07ea 0x1343aa8525000e 0xb34522802f052e)) (q (w 0x16a003c3170552 0x1be439f80ad050a 0xce16684bb0f72 0x8bc23285a70b45) (w 0x1e2c39a825b0b92 0x504003803301b2 0xa5c27a82cd00ba 0xb8c18b82a90cc2))))) (q (q (q (q (w 0x12c2618005006e 0xdc0e68037060a 0x1e068803c800b 0x7e2019c0630151) (w 0x197a01ec285061a 0x33c2e986e50066 0x182422a80d10196 0xee4404890111e6)) (q (w 0xce1fa84d5072e 0xcc025c0fb055d 0x99427d80af07ea 0xa5c0d980ed0622) (w 0x98c01e8499066e 0xdc02b8661060a 0xaa401b87d3000a 0x12c0bd4033806e))) (q (q (w 0x99427d80af07ea 0xa5c131803d0bb2 0x15c0198661059a 0xdc0e68037000a) (w 0xdc0b08296800b 0x1601b81cd000a 0x22e2019c23d03b5 0x14a01bc499093e)) (q (w 0x116201ec1c102fa 0x5dc49b883f1272 0x40c01e82708097 0x8ca01ec22f102e) (w 0xd2c01083710386 0xfa4221843f0762 0x14aa026c8ff016a 0x68c239827109b6)))) (q (q (q (w 0xee41cb818109ae 0x1fd43ff855f0bfe 0x34439288ff0b0a 0x19c221405387ea) (w 0x9a42b986051512 0xc16285ad003a 0x1a2400a835504e2 0x85c25a81d10346)) (q (w 0x1e1c376896b042a 0xfd402984b700c2 0x414117882b0002 0x289c01780d10116) (w 0x10c414680111122 0xcc159400194a6 0x82c0d2834b06e2 0x641f484430a86))) (q (q (w 0x16f42af85f50bfe 0x160c2c287f50762 0x8bc068872511fe 0x17dc050400387ea) (w 0x9c421685ad0ac2 0xc035820f0f46 0x34411783f50d5a 0x1bb439a87930076)) (q (w 0x4425f8a550f0e 0x197c080845c8007 0x12d44a38a7f0d4a 0x286c35240158022) (w 0x140401682770e92 0x2c43d18511068e 0xc9400a80510146 0x1cd43a3885b124a)))))) (q (q (q (q (q (w 0x70402640158022 0x157c2fa85ff0032 0x23a42c287f50ffe 0xb611780d10e4a) (w 0x1d42d68605020d 0xce0818105007a 0x6c00e80e904e1 0x12c0b2852a8037)) (q (w 0x1a2424e84c90ffe 0x242c06f89010b0a 0x564376878f0066 0x117c016801b005e) (w 0xf1200dc0d1045e 0x85407d846d0d2e 0x76068808b042e 0x18400e801b0979))) (q (q (w 0xc017845f005a 0x12d4094808a8037 0x34400d869907ea 0x4001802f002a) (w 0x4bc221400189f6 0x1cbc1c081b501a2 0x13ec00880010e9e 0xe00887388003)) (q (w 0xacc12681ef0ab5 0x165c11a8105007e 0x5f401081c10356 0x17d405a801907d2) (w 0xecc2de87ff0abe 0x23fc47485830b0a 0x5611780d10e4a 0x199c346827b14fd)))) (q (q (q (w 0xe4c034835b0692 0x34400a87850f6a 0x12d43584015944a 0x5404581010d32) (w 0xc0688a25005e 0x1ffc46f400389f6 0x23fc474858509b6 0x5614480d10e4a)) (q (w 0x117c00080030ea5 0x280a000c09b0a42 0x5cc49d8625126e 0x6e10682b28007) (w 0x1292000c5150001 0x1ab4344801d829a 0xa4c0b6809d0962 0x59c0aa815b0a22))) (q (q (w 0xbc0008971051a 0x2c449402194aa 0xbdc19f400b93ce 0x105409d86ef07a2) (w 0x26ac004814d018a 0x6c0a5402d8172 0x16b42d485610b7a 0x83c09983188037)) (q (w 0x205c00c827b0416 0xcd401680fb0036 0x1ab43d1842d0666 0x1e14344816702aa) (w 0x58c068814d008a 0x44223822f0012 0x84005802f097e 0x12435e401b8002))))) (q (q (q (q (w 0x29d423b82f708e6 0x7444a28459024a 0x16f446782ad0202 0x205c08e85a90c7e) (w 0xc7c470827b058a 0x534117801b1402 0x58c008844701a2 0x6e01080010012)) (q (w 0x654027801d0849 0x26c000801b0ea6 0xc1200dc7d30003 0x12d4102401d8002) (w 0x30c010c001068a 0x13d4144808e805b 0x1ec10a40338802 0xf1422c89d5141e))) (q (q (w 0x13ec18d83f705e6 0xcc33085170542 0x22e401b80210552 0xb407d8043068a) (w 0x417181e10282 0xbec248403b8036 0xaa40198660807b 0x84125803d0542)) (q (w 0x6c016803b068a 0xb6000801d0086 0x1e1c3768031002d 0xfdc144800d0f16) (w 0x13ec00080210cc2 0xb4003829d04ca 0x59422282a8800f 0x50401c80371172)))) (q (q (q (w 0x29fc102400d85c6 0x145c18d82c5001a 0x19144ae827b0002 0xacc2df85bb0abe) (w 0x85410b81d10346 0x158427d814700c2 0x22c09580d10186 0x1c00d801d045e)) (q (w 0x10444ea86be801b 0x10741d784d509ae 0xee42a183e5072e 0x4008866107ea) (w 0x17d413284fb053a 0x242c3fa85ff0b0a 0x1c006826509f6 0x448f40078036))) (q (q (w 0x452780070022 0x360008296800f 0x2240dd4007800e 0x280418f88e1135e) (w 0x2c0a680010022 0xa7c370400b800e 0x10c47084590832 0x2c527814d1402)) (q (w 0x34000800702b6 0x1c0008316800f 0x23841e784588003 0x4940cc81e50642) (w 0x2e0008872800f 0x26e2006c00110cd 0x1c53d818b108a 0xca003c12506ea))))))))) (q (q (q (q (q (q (q (w 0x1a74020867b00a2 0x1b741fa86df1436 0x13ec00080110d8e 0x3400385210a2a) (w 0x1e00086d10016 0x1c00bc00110e9 0x1c00083a4800f 0x1e00080110d8a)) (q (w 0xdd44be82f50921 0x4006812510e6 0xa244ec8808801b 0x272c36e88a904be) (w 0x5d432b85150cf6 0x2c006800702e6 0xfd407f40078002 0x2c4e586dd1436))) (q (q (w 0x1b7c36380070d3a 0x2c28a8001001a 0x1e00086d1002e 0xba006c1df005d) (w 0x6bc0174017836e 0x760ee802e8037 0xba010c389005d 0x25d4017402d928a)) (q (w 0xce053802e8063 0xba01bc511005d 0x98401740398d7e 0xf631d802e8077) (w 0xba021c357005d 0x11f40174045817a 0x12e238802e8093 0xba012c025005d)))) (q (q (q (w 0x2544017404d84f2 0x11e023802e809f 0xba029c11d005d 0x14cc017405793de) (w 0x1760a8802e80b7 0xba031c179005d 0x249c0174065830a 0xbe03b802e80cf)) (q (w 0x1a12034c00902c5 0x1b7c32780dd084e 0x10402f80530d3a 0x24c18f867b058a) (w 0xb9a020c22f029a 0x1b7415189c90c82 0x1b44500827b0082 0x26c00380010d8e))) (q (q (w 0x1b1400089b50016 0x21ca000c0010022 0xee2003c001000a 0xe4385400b922a) (w 0x126c20540118a76 0x42020c1410932 0xab40e8849703e6 0x17a2008c483007e)) (q (w 0x17243928019040e 0x16fc2dd85610abe 0x193c00840198b86 0x1e1c3448059080e) (w 0xb8c0a0848304ce 0xa0413d82cd045e 0x2b2008c38504fa 0x4425d87b900aa))))) (q (q (q (q (w 0x120c00c82ad02fe 0xe1405d82cd0986 0xaa428b802301a2 0x99c171822f0082) (w 0xc5c14b81cd10e6 0x1e43e980070002 0x2914003829d0002 0x4400988668023)) (q (w 0x20dc00540198002 0x24c436f849909d2 0x1484011400b87ea 0x1b742c5800b007f) (w 0x2e36886c904ce 0x9e09280270109 0xb3429780530c7d 0xfd401386df1152))) (q (q (w 0x1b440058069005e 0x1b2413386dd0b16 0x400880130d8e 0x4c366400b8032) (w 0x2c25f80010022 0x4400080131396 0x21d2005c0110a2a 0x460058001000a)) (q (w 0x42005c00b0609 0xada005c00b0a2a 0x148c362401185b2 0x1c0058001000a) (w 0x1464005891e8003 0x600085150002 0xb0c01083cd1321 0x2002c001123a)))) (q (q (q (w 0x8ec00040078472 0x4e17580008017 0x200cc2e90001 0x44c000400d801a) (w 0x9e08880008043 0x2017c2e50001 0xaf400040418212 0x15615f800080a7)) (q (w 0x202cc2c30001 0x74000402b8056 0x17e1208000803b 0x2034c2ef0001) (w 0x1c1c000406d8572 0x1c6466800080df 0x203ac9130001 0xcc00040779332))) (q (q (w 0x1e651f80008067 0x203dc9ed0001 0x8fc000407d83c6 0x2060e7800080ff) (w 0x201dc03b0001 0x114000403d807a 0x1260248000808b 0x2042c3d90001)) (q (w 0x94000404b8096 0x1360268000804b 0x2027c04f0001 0x11c0004087923a) (w 0x16e02d8000808f 0x202ec05d0001 0x128c000406380c6 0x19603280008113)))))) (q (q (q (q (q (w 0x105a000c0350001 0x341e9836f03d6 0x341824035803a 0x23605589908117) (w 0x126029804900b1 0x20c217803b009d 0x2ac03884d7091e 0x1ec00080850c46)) (q (w 0xb8c01e80390092 0x604587d300ba 0x64403a82c100f9 0x26ec0d6801b004a) (w 0x124005805f0892 0xc14045805d0002 0x26ec17180648003 0x3403d800d00fe))) (q (q (w 0xdbc03b83c28017 0x6e1e9801d006a 0x6000800b0609 0x2e00780690065) (w 0x3e0a3890b0679 0x7400085210785 0xce040828c804b 0x234012c00d0049)) (q (w 0x26c019801d001a 0xb400540338002 0xcc04280870002 0x13423789ba8017) (w 0x2e00080330016 0x2e00580330009 0x2e005809b0001 0x1214025809100a9)))) (q (q (q (w 0x2c00080890a1a 0x1392019c00d0056 0x1dd435487670bfe 0xe6392809f0fea) (w 0xe436488a90339 0x11b44ac8061008e 0xe61628a7108e6 0x216c39c8427105d)) (q (w 0xe43a387490d4a 0x14342428019058a 0xefc011802b001a 0x44c88035004a) (w 0x34019801d0016 0x11e4178401980aa 0x4290801a803b 0x9200dc00d0016))) (q (q (w 0x6c2868485000e 0xac00580010032 0x1e42424007801a 0x206c01b804300b6) (w 0x5340048063074e 0x3401581a1000e 0xc2003c00b0002 0x21c224805708de)) (q (w 0x4005802d0102 0x1c0024009800e 0x16000809b0012 0x21d2003c00d0519) (w 0x14b431f8589028a 0x11cc023865509ea 0x1144ac827b00a2 0x67c07d831b0052))))) (q (q (q (q (w 0xac2908043090a 0x16c00b801d00da 0x340d080050042 0x15da004c001000e) (w 0xc541fc852d0d3e 0x221427a82db11d6 0x1ffc2e48285003e 0x224441588a30caa)) (q (w 0x21d400785850fea 0x1214124819f0012 0x7403380230086 0x8402d80170a42) (w 0x3ec000845f004e 0x684002806d0056 0x2600384c3001a 0x206c020803700b5))) (q (q (w 0x240a68063074e 0x340028001000e 0x12003c0010136 0x4291800700f6) (w 0x2914000c0010a2a 0x14bc1a98010800b 0x172431988850a5a 0x2003c4f5050a)) (q (w 0x289c0004009921a 0x364da80008017 0x12fc3fa85c901a9 0x34401f400f8292) (w 0x224000800f0023 0x3e005800d000a 0x133c31e801314c1 0x4007807300d6)))) (q (q (q (w 0x1264092800d000a 0x295400285150016 0x2005c0090002 0xfec00a400f94aa) (w 0x1ab427287848027 0x1fd434485ff0006 0x148401187250026 0x21ec25f87950f26)) (q (w 0x1400585150002 0x1fd410d80068007 0x1e1c18481490ca6 0x29ac3c980110dda) (w 0x145400184bf0f2a 0x2c002845f0002 0x44da800f0986 0x1e28a80048007))) (q (q (w 0x3e3b181f914c9 0xe1c1fd82890575 0x259c03781fc8023 0x3c008868902ee) (w 0x83c10485210046 0x1cc00381650f26 0xc035800b000a 0x2400089b50002)) (q (w 0xe0008a450a46 0x160a6806f032d 0x12003c87b0001 0x2fc0a7896711c2) (w 0xbc18f4005829a 0xc0a68007000a 0x141848156800b 0x26c00680010006))))))) (w 0x1148a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h59 h79 h88 h95 h97 h103 h109 h112 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539828 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),Z2242,Z3759⟩,⟨Z377,Z1399,Z2697,Z3923⟩,⟨Z621,Z1547,Z2992,Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3460,Z4097⟩⟩,⟨⟨(R u1 Z104 1),Z1197,Z2342,Z3823⟩,⟨(R u65 Z443 65),Z1438,Z2788,Z3942⟩,⟨Z693,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u127 (R u123 Z3061 123) 127),Z4027⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,Z3546,Z4120⟩⟩,⟨⟨(R u65 Z221 65),Z1280,(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨Z513,(R (R Z1497 u95 95) u125 125),(R u55 Z2829 55),(R Z3962 u79 79)⟩,⟨Z729,Z1780,Z3220,Z4045⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),Z3594,Z4145⟩⟩,⟨⟨Z300,(R u82 Z1331 82),(R u55 Z2595 55),Z3903⟩,⟨Z565,Z1527,(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨Z787,(R u98 Z1840 98),Z3337,Z4065⟩,⟨Z1065,Z2166,Z3641,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u55 Z1139 55),Z2269,Z3764⟩,⟨(R Z403 u88 88),Z1404,Z2745,(R Z3928 u103 103)⟩,⟨Z650,Z1606,Z3004,Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),Z3467,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R Z2351 u45 45),Z3835⟩,⟨(R u65 Z450 65),Z1447,Z2804,Z3946⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z3071,Z4031⟩,⟨Z937,Z2053,Z3574,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R Z2537 u97 97),Z3875⟩,⟨Z524,Z1502,(R u55 Z2865 55),(R Z3966 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,(R (R Z3224 u125 125) u128 128),Z4049⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3614,Z4149⟩⟩,⟨⟨Z309,Z1344,(R u123 Z2622 123),Z3910⟩,⟨Z594,Z1532,(R u123 Z2942 123),Z3986⟩,⟨Z793,(R u109 Z1886 109),Z3385,Z4072⟩,⟨Z1074,(R (R Z2195 u47 47) u59 59),Z3683,Z4165⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1150 u31 31),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3794⟩,⟨(R u1 Z408 1),Z1420,(R (R Z2752 u119 119) u125 125),Z3934⟩,⟨(R u109 Z654 109),(R (R Z1629 u31 31) u64 64),Z3017,Z4017⟩,⟨(R u82 Z901 82),(R u55 Z1968 55),Z3495,(R Z4111 u103 103)⟩⟩,⟨⟨Z172,Z1251,(R u109 Z2363 109),Z3854⟩,⟨(R Z483 u2 2),(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2814 55) 63),(R Z3952 u112 112)⟩,⟨Z714,(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64),Z4035⟩,⟨Z950,Z2067,Z3581,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z531,Z1507,(R (R (R Z2907 u88 88) u119 119) u128 128),(R (R Z3972 u79 79) u112 112)⟩,⟨Z779,(R u34 Z1812 34),Z3317,Z4054⟩,⟨Z1023,(R u98 Z2145 98),Z3618,Z4153⟩⟩,⟨⟨Z318,(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),Z3914⟩,⟨Z613,Z1536,(R Z2963 u125 125),Z3995⟩,⟨Z814,(R u34 Z1916 34),Z3420,Z4076⟩,⟨(R u18 Z1082 18),Z2226,Z3716,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1181 u95 95) u119 119),(R (R u109 Z2327 109) u125 125),Z3813⟩,⟨(R u65 Z434 65),Z1428,Z2781,Z3938⟩,⟨Z671,(R (R Z1653 u88 88) u95 95),(R u127 (R u123 Z3051 123) 127),(R Z4022 u103 103)⟩,⟨(R u82 Z909 82),Z2013,Z3505,Z4116⟩⟩,⟨⟨(R Z190 u66 66),Z1267,Z2375,Z3861⟩,⟨Z498,Z1481,(R u63 (R u55 Z2821 55) 63),Z3957⟩,⟨Z719,Z1751,(R (R Z3198 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨Z966,(R u109 Z2096 109),Z3587,Z4141⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3898⟩,⟨Z547,Z1513,Z2912,(R Z3977 u79 79)⟩,⟨Z783,(R u98 Z1836 98),Z3325,Z4061⟩,⟨Z1057,(R u98 Z2157 98),Z3633,Z4157⟩⟩,⟨⟨Z332,(R Z1388 u95 95),Z2679,Z3918⟩,⟨Z617,Z1541,Z2971,Z4005⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1923 34),Z3452,Z4081⟩,⟨(R u18 Z1094 18),Z2231,Z3724,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2253,Z3760⟩,⟨Z388,Z1400,Z2700,Z3924⟩,⟨Z630,Z1548,Z2997,Z4010⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3462,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z115 65),Z1199,Z2343,Z3824⟩,⟨(R u65 Z446 65),Z1439,Z2793,Z3943⟩,⟨Z694,(R (R Z1658 u88 88) u128 128),(R u127 (R u123 Z3062 123) 127),Z4028⟩,⟨Z917,Z2026,Z3553,Z4121⟩⟩,⟨⟨(R u65 Z226 65),Z1283,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨Z518,(R (R Z1499 u95 95) u125 125),Z2859,(R Z3963 u79 79)⟩,⟨Z735,Z1781,Z3221,Z4046⟩,⟨(R u18 Z974 18),(R Z2114 u97 97),Z3595,Z4146⟩⟩,⟨⟨Z302,(R u82 Z1332 82),(R u55 Z2600 55),(R Z3906 u103 103)⟩,⟨Z588,Z1528,(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨Z790,(R u98 Z1841 98),Z3339,(R Z4067 u103 103)⟩,⟨Z1069,Z2170,Z3644,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1142 55),(R Z2270 u112 112),Z3767⟩,⟨(R Z404 u88 88),Z1407,(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R u109 Z651 109),Z1617,Z3010,Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),Z3488,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1239,(R Z2354 u45 45),Z3837⟩,⟨(R u65 Z452 65),Z1464,Z2805,Z3947⟩,⟨Z703,(R u34 Z1719 34),(R (R Z3092 u59 59) u64 64),Z4032⟩,⟨Z940,Z2056,Z3575,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R Z2538 u97 97),Z3876⟩,⟨Z525,Z1503,(R u55 Z2866 55),(R Z3967 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1800 34),(R (R Z3225 u125 125) u128 128),Z4050⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3615,Z4150⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),Z2624,Z3911⟩,⟨Z601,Z1533,Z2948,Z3988⟩,⟨Z795,(R u109 Z1887 109),Z3395,Z4073⟩,⟨Z1076,(R (R Z2196 u47 47) u59 59),Z3684,Z4166⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R u109 Z2324 109) u111 111),Z3795⟩,⟨(R u1 Z411 1),Z1421,Z2753,Z3935⟩,⟨(R u109 Z663 109),(R (R Z1630 u31 31) u64 64),(R u127 (R u123 Z3045 123) 127),Z4018⟩,⟨(R u82 Z903 82),(R u55 Z1977 55),Z3496,(R Z4112 u103 103)⟩⟩,⟨⟨Z176,Z1256,(R u109 Z2364 109),Z3858⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z3954⟩,⟨Z716,(R u98 Z1739 98),(R u123 Z3106 123),Z4036⟩,⟨Z960,Z2080,Z3582,(R Z4138 u112 112)⟩⟩,⟨⟨Z249,(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨Z541,Z1508,(R (R Z2908 u88 88) u119 119),(R Z3974 u79 79)⟩,⟨Z780,(R u34 Z1813 34),Z3318,(R Z4056 u112 112)⟩,⟨Z1046,(R u98 Z2148 98),Z3619,Z4154⟩⟩,⟨⟨Z320,(R u123 Z1371 123),Z2647,Z3915⟩,⟨Z614,Z1538,Z2965,Z3996⟩,⟨Z815,(R u34 Z1917 34),Z3437,Z4077⟩,⟨(R u18 Z1083 18),Z2228,Z3718,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3816⟩,⟨(R u65 Z437 65),Z1432,Z2782,Z3939⟩,⟨Z674,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u127 (R u123 Z3055 123) 127),Z4023⟩,⟨(R u82 Z910 82),Z2016,Z3521,Z4117⟩⟩,⟨⟨(R u1 Z195 1),Z1268,Z2450,Z3862⟩,⟨(R Z507 u66 66),Z1490,(R u63 (R u55 Z2823 55) 63),Z3958⟩,⟨Z720,Z1753,(R (R Z3199 u61 61) u64 64),Z4042⟩,⟨Z967,(R u109 Z2097 109),Z3589,Z4142⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z548,Z1515,Z2922,(R Z3978 u79 79)⟩,⟨Z784,(R u98 Z1837 98),Z3327,Z4062⟩,⟨Z1058,(R u98 Z2160 98),Z3635,Z4158⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1394,Z2680,(R Z3919 u79 79)⟩,⟨Z618,Z1542,Z2972,Z4006⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1924 34),Z3454,(R Z4085 u112 112)⟩,⟨(R u82 Z1107 82),Z2233,Z3745,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2258,Z3762⟩,⟨(R Z400 u88 88),Z1401,Z2733,Z3925⟩,⟨Z632,Z1551,Z2998,Z4011⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3463,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1200,Z2344,Z3830⟩,⟨(R u65 Z447 65),Z1442,Z2794,Z3944⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3063 123) 127),Z4029⟩,⟨Z934,Z2029,Z3560,Z4122⟩⟩,⟨⟨(R u65 Z227 65),Z1285,Z2511,Z3873⟩,⟨Z519,Z1500,(R u55 Z2860 55),(R Z3964 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),Z1782,Z3222,Z4047⟩,⟨(R u18 Z981 18),Z2117,Z3596,Z4147⟩⟩,⟨⟨Z305,Z1337,(R u55 Z2601 55),Z3907⟩,⟨Z590,Z1529,(R u123 Z2940 123),Z3983⟩,⟨Z791,Z1850,Z3341,Z4068⟩,⟨Z1070,(R (R Z2191 u47 47) u59 59),Z3656,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u55 Z1145 55),(R u109 Z2309 109),Z3773⟩,⟨(R Z405 u88 88),Z1412,(R (R Z2748 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨Z652,Z1618,Z3013,Z4015⟩,⟨(R u18 Z886 18),(R u55 Z1964 55),Z3489,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1242,(R u109 Z2361 109),Z3840⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),(R Z3949 u103 103)⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64),Z4033⟩,⟨Z948,(R (R Z2059 u103 103) u112 112),Z3578,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R Z2539 u97 97),Z3878⟩,⟨Z529,Z1504,(R u55 Z2869 55),(R (R Z3969 u79 79) u103 103)⟩,⟨Z777,(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨(R u82 Z1000 82),(R u34 Z2135 34),Z3616,Z4151⟩⟩,⟨⟨Z315,(R (R Z1364 u31 31) u59 59),(R u123 Z2629 123),Z3912⟩,⟨Z605,Z1534,(R u123 Z2952 123),(R Z3993 u103 103)⟩,⟨Z796,(R u109 Z1898 109),Z3412,Z4074⟩,⟨(R u18 Z1077 18),Z2223,Z3703,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3799⟩,⟨(R u1 Z424 1),Z1425,Z2773,Z3936⟩,⟨(R u109 Z664 109),(R (R Z1631 u31 31) u64 64),(R u127 (R u123 Z3049 123) 127),Z4019⟩,⟨(R u82 Z906 82),(R Z1980 u47 47),Z3498,(R Z4113 u103 103)⟩⟩,⟨⟨Z184,Z1259,(R u109 Z2365 109),Z3859⟩,⟨Z489,Z1478,(R u63 (R u55 Z2817 55) 63),Z3955⟩,⟨Z717,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3123 u128 128),(R Z4038 u103 103)⟩,⟨Z961,(R Z2086 u45 45),Z3585,(R Z4139 u112 112)⟩⟩,⟨⟨Z261,(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z542,Z1509,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3975 u79 79)⟩,⟨Z781,Z1824,Z3319,Z4059⟩,⟨Z1051,(R u98 Z2151 98),Z3620,Z4155⟩⟩,⟨⟨Z323,(R u123 Z1382 123),Z2670,Z3916⟩,⟨Z615,Z1539,Z2966,(R Z3999 u112 112)⟩,⟨Z817,(R u34 Z1918 34),Z3439,Z4078⟩,⟨(R u18 Z1088 18),Z2229,Z3719,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1190,Z2329,Z3817⟩,⟨(R u65 Z440 65),Z1433,Z2783,(R Z3940 u79 79)⟩,⟨Z675,(R (R Z1655 u95 95) u128 128),(R u127 (R u123 Z3056 123) 127),(R Z4025 u112 112)⟩,⟨(R u82 Z912 82),Z2019,Z3524,Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨(R Z510 u66 66),(R (R Z1495 u95 95) u125 125),(R u63 (R u55 Z2824 55) 63),Z3959⟩,⟨Z721,Z1763,(R (R Z3200 u61 61) u64 64),Z4043⟩,⟨Z970,(R u109 Z2102 109),Z3591,Z4143⟩⟩,⟨⟨Z288,(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R Z560 u79 79),Z1516,(R (R Z2933 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z785,(R u98 Z1838 98),Z3328,Z4063⟩,⟨Z1063,(R u98 Z2161 98),Z3637,Z4159⟩⟩,⟨⟨Z353,Z1395,Z2691,Z3920⟩,⟨Z619,Z1545,Z2977,Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3456,Z4091⟩,⟨(R u82 Z1109 82),Z2235,Z3756,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1135,Z2265,Z3763⟩,⟨Z401,Z1403,Z2736,Z3926⟩,⟨(R Z643 u45 45),Z1552,Z3003,Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z3465,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),Z1205,Z2345,Z3833⟩,⟨(R u65 Z449 65),Z1444,Z2802,Z3945⟩,⟨Z697,(R u34 (R u1 Z1668 1) 34),(R u123 Z3068 123),Z4030⟩,⟨Z935,Z2031,Z3572,Z4123⟩⟩,⟨⟨(R u65 Z231 65),Z1286,Z2525,Z3874⟩,⟨Z522,Z1501,(R u55 Z2863 55),(R Z3965 u79 79)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1794 u97 97) u103 103),Z3223,Z4048⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3613,Z4148⟩⟩,⟨⟨Z308,Z1341,(R u55 Z2613 55),(R Z3909 u112 112)⟩,⟨Z593,Z1530,(R u123 Z2941 123),Z3984⟩,⟨Z792,Z1852,Z3372,(R Z4070 u112 112)⟩,⟨Z1072,(R (R Z2193 u47 47) u59 59),Z3680,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u55 Z1148 55),(R u109 Z2311 109),Z3774⟩,⟨Z406,Z1413,(R (R Z2750 u119 119) u125 125),Z3932⟩,⟨(R u109 Z653 109),(R (R Z1628 u31 31) u64 64),Z3015,Z4016⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,Z3491,(R Z4110 u103 103)⟩⟩,⟨⟨Z141,Z1248,(R u109 Z2362 109),Z3841⟩,⟨Z459,(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),Z3950⟩,⟨Z713,(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),Z4034⟩,⟨Z949,Z2064,Z3579,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨Z530,Z1506,(R (R Z2906 u119 119) u128 128),(R Z3970 u79 79)⟩,⟨Z778,(R u34 Z1810 34),(R (R Z3227 u125 125) u128 128),(R Z4053 u103 103)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3617,Z4152⟩⟩,⟨⟨Z317,(R (R Z1366 u31 31) u59 59),(R u123 Z2635 123),Z3913⟩,⟨Z612,Z1535,(R u123 Z2953 123),(R Z3994 u103 103)⟩,⟨Z797,(R (R Z1901 u97 97) u103 103),Z3417,Z4075⟩,⟨(R u18 Z1081 18),Z2224,Z3706,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3800⟩,⟨(R u1 Z426 1),Z1426,Z2776,Z3937⟩,⟨(R Z665 u79 79),Z1644,(R u127 (R u123 Z3050 123) 127),Z4020⟩,⟨(R u82 Z907 82),Z2011,Z3500,(R Z4115 u112 112)⟩⟩,⟨⟨Z185,Z1262,Z2374,Z3860⟩,⟨Z497,Z1479,(R u63 (R u55 Z2820 55) 63),Z3956⟩,⟨Z718,Z1746,Z3177,Z4039⟩,⟨Z962,Z2094,Z3586,(R Z4140 u112 112)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),(R Z3897 u79 79)⟩,⟨Z546,Z1510,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3976 u79 79)⟩,⟨Z782,(R u98 Z1826 98),Z3321,Z4060⟩,⟨Z1053,(R u98 Z2154 98),Z3632,Z4156⟩⟩,⟨⟨Z329,(R u123 Z1387 123),Z2678,Z3917⟩,⟨Z616,Z1540,Z2969,(R Z4000 u112 112)⟩,⟨Z820,(R u34 Z1922 34),Z3445,(R Z4079 u103 103)⟩,⟨(R u18 Z1089 18),Z2230,Z3722,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1196,Z2341,Z3820⟩,⟨(R u65 Z441 65),Z1437,Z2787,Z3941⟩,⟨Z678,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u127 (R u123 Z3057 123) 127),Z4026⟩,⟨(R u82 Z914 82),Z2020,Z3536,Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1274,(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R u63 (R u55 Z2826 55) 63),Z3960⟩,⟨Z723,Z1769,(R (R Z3201 u61 61) u64 64),Z4044⟩,⟨(R u18 Z971 18),(R u109 Z2103 109),Z3593,Z4144⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1329 82),Z2594,Z3901⟩,⟨(R Z564 u79 79),Z1520,(R (R Z2934 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨Z786,(R u98 Z1839 98),Z3333,Z4064⟩,⟨Z1064,(R u98 Z2163 98),Z3639,Z4160⟩⟩,⟨⟨Z363,Z1398,Z2692,Z3922⟩,⟨Z620,Z1546,Z2978,Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3458,Z4093⟩,⟨(R u82 Z1119 82),Z2240,Z3758,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
