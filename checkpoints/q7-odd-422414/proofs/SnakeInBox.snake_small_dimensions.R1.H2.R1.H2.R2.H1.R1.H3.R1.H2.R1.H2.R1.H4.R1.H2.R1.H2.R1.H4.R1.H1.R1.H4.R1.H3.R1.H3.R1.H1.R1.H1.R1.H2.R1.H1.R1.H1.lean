import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1843415) (lf 15369224222) (lf 9518817198302440800262)) (node (lf 6509813785) (lf 7449731119) (lf 15033983072) (lf 6509813785)) (node (lf 65424633159703) (lf 1007735) (lf 138554572243056) (lf 65424633159703)) (node (lf 127008023109831) (lf 3408241) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1171471) (lf 860261) (lf 1753251) (lf 1171471)) (node (lf 56628003282983) (lf 134156727894194) (lf 126457662455886) (lf 56628003282983)) (node (lf 136902151184537) (lf 3350935) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906513101) (lf 3441023) (lf 15906513101) (lf 15906513101))) (node (node (lf 10403111059) (lf 66528037642313) (lf 102266795671606) (lf 10403111059)) (node (lf 129205167055019) (lf 7986896951) (lf 15369715802) (lf 129205167055019)) (node (lf 68723570810909) (lf 3424567) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852433491) (lf 95667712540696) (lf 7852433491) (lf 7852433491))) (node (node (lf 50029859676187) (lf 68727060930667) (lf 14362820666) (lf 50029859676187)) (node (lf 132504104607919) (lf 8255332459) (lf 16108003440) (lf 132504104607919)) (node (lf 1597507) (lf 3359067) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 128653330300956) (lf 50033349713947) (lf 50033349713947)))) (node (node (node (lf 873787397950750854) (lf 1794207) (lf 133051511095326) (lf 873787397950750854)) (node (lf 6509797393) (lf 111225898279995991998988336) (lf 15436636262) (lf 6509797393)) (node (lf 93696104730988573316399126) (lf 14093889000144529899582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15638012103) (lf 3359091) (lf 15638012103) (lf 15638012103))) (node (node (lf 43433863536647) (lf 1941733) (lf 1335397) (lf 43433863536647)) (node (lf 56628003266567) (lf 68727597867123) (lf 136353267253326) (lf 56628003266567)) (node (lf 94905178124558541550600218) (lf 3547567) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12322920480632667160590) (lf 83572547584016) (lf 12322920480632667160590) (lf 12322920480632667160590))) (node (node (lf 1237015) (lf 132506789404873) (lf 119858981978166) (lf 1237015)) (node (lf 4094042157) (lf 66527500640313) (lf 133055537627226) (lf 4094042157)) (node (lf 4362592287) (lf 3440955) (lf 4362592287) (lf 4362592287)) (node (lf 14564368533) (lf 86871887822876) (lf 14564368533) (lf 14564368533))) (node (node (lf 50031738740763) (lf 68727060930605) (lf 15369453626) (lf 50031738740763)) (node (lf 32439284441139) (lf 8255266875) (lf 16913309820) (lf 32439284441139)) (node (lf 1630403) (lf 3318163) (lf 1630403) (lf 1630403)) (node (lf 14698569931) (lf 138548935098396) (lf 14698569931) (lf 14698569931)))) (node (node (node (lf 13355786375) (lf 1008926177661403294) (lf 12215148598) (lf 13355786375)) (node (lf 1368227) (lf 132506990739664) (lf 16643981379) (lf 1368227)) (node (lf 101167352037526) (lf 8658034801) (lf 101167352037526) (lf 101167352037526)) (node (lf 58829979639883) (lf 3449251) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 96217938911371) (lf 108203214782563847118798886) (lf 16107462768) (lf 96217938911371)) (node (lf 7046832169) (lf 1135043461982863588) (lf 1876182) (lf 7046832169)) (node (lf 103916399583387) (lf 3309861) (lf 103916399583387) (lf 103916399583387)) (node (lf 132505178595473) (lf 100065222246416) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 87421443301511) (lf 109412288176133265261609034) (lf 126456051843126) (lf 87421443301511)) (node (lf 91277957943850287122137102) (lf 136905574121688) (lf 126458870415456) (lf 91277957943850287122137102)) (node (lf 4228309039) (lf 3350935) (lf 4228309039) (lf 4228309039)) (node (lf 1777753) (lf 102265050841116) (lf 1777753) (lf 1777753))) (node (node (lf 102815008776331) (lf 7584211051) (lf 133053390143546) (lf 102815008776331)) (node (lf 63225878437907) (lf 114852675792889672658419772) (lf 136354877866086) (lf 63225878437907)) (node (lf 11953940565911115726914) (lf 3424615) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 53332555816989) (lf 100066161770526) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 13356032135) (lf 63229100089443) (lf 1335363) (lf 13356032135)) (node (lf 10773348927599370633250) (lf 1990771) (lf 119860592590926) (lf 10773348927599370633250)) (node (lf 66524279136297) (lf 3162371) (lf 66524279136297) (lf 66524279136297)) (node (lf 129207314800843) (lf 3416479) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 3422773267) (lf 127008761233574) (lf 102266258800686) (lf 3422773267)) (node (lf 58827831894059) (lf 8121147507) (lf 16242098290) (lf 58827831894059)) (node (lf 102816283967642) (lf 3457327) (lf 102816283967642) (lf 102816283967642)) (node (lf 63228026183699) (lf 123154966773776) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 972878684850667656) (lf 129758144512202) (lf 136351656640566) (lf 972878684850667656)) (node (lf 96768768688294) (lf 8389615731) (lf 136354475212896) (lf 96768768688294)) (node (lf 106115490054320) (lf 3342661) (lf 106115490054320) (lf 106115490054320)) (node (lf 136903762043033) (lf 119857237147676) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 10551816850382935736334) (lf 7449960527) (lf 15369502784) (lf 10551816850382935736334)) (node (lf 1089971177395601554) (lf 139104597409980) (lf 136355146301546) (lf 1089971177395601554)) (node (lf 1876181) (lf 3391851) (lf 1876181) (lf 1876181)) (node (lf 68725987057693) (lf 113260301500446) (lf 68725987057693) (lf 68725987057693))))) (node (node (node (node (lf 1335431) (lf 1843359) (lf 126454441230366) (lf 1335431)) (node (lf 6509813777) (lf 1974385) (lf 1876035) (lf 6509813777)) (node (lf 93696104730989123407855654) (lf 1007679) (lf 136355683172466) (lf 93696104730989123407855654)) (node (lf 7896134315035445444742) (lf 3457393) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 25840603766799) (lf 893029) (lf 14631067738) (lf 25840603766799)) (node (lf 56628540153895) (lf 134156727763122) (lf 128656685744206) (lf 56628540153895)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963)) (node (lf 1695823) (lf 3473791) (lf 1695823) (lf 1695823))) (node (node (lf 12013756563) (lf 66528037642281) (lf 12214362166) (lf 12013756563)) (node (lf 129205167022219) (lf 7986798647) (lf 126458467762266) (lf 129205167022219)) (node (lf 106115557187741) (lf 3473719) (lf 106115557187741) (lf 106115557187741)) (node (lf 14564368595) (lf 13087473688) (lf 14564368595) (lf 14564368595))) (node (node (lf 50031738724379) (lf 68726792478797) (lf 119859250413626) (lf 50031738724379)) (node (lf 132504104607889) (lf 8255332443) (lf 16242221170) (lf 132504104607889)) (node (lf 581699) (lf 3391835) (lf 581699) (lf 581699)) (node (lf 12765696388745191374922) (lf 131951865233436) (lf 12765696388745191374922) (lf 12765696388745191374922)))) (node (node (node (lf 4764852231) (lf 1761487) (lf 136350046027806) (lf 4764852231)) (node (lf 6509764625) (lf 111225898279995991730552880) (lf 15705071722) (lf 6509764625)) (node (lf 101717107957927) (lf 8658067577) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638077641) (lf 3391859) (lf 15638077641) (lf 15638077641))) (node (node (lf 43433863667727) (lf 2007269) (lf 1876131) (lf 43433863667727)) (node (lf 127005875364007) (lf 68727329415221) (lf 138552290541646) (lf 127005875364007)) (node (lf 94905178124557991190806554) (lf 3383707) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1712209) (lf 85771570872336) (lf 1712209) (lf 1712209))) (node (node (lf 30238247673863) (lf 1080992019110461640) (lf 123157516910646) (lf 30238247673863)) (node (lf 1433647) (lf 113643749955258445950943320) (lf 136354072559706) (lf 1433647)) (node (lf 4228341815) (lf 3473723) (lf 4228341815) (lf 4228341815)) (node (lf 16443482325) (lf 10940022812) (lf 16443482325) (lf 16443482325))) (node (node (lf 102815008792731) (lf 139104396091627) (lf 126456320278586) (lf 102815008792731)) (node (lf 63225610018867) (lf 8255135803) (lf 128658296356966) (lf 63225610018867)) (node (lf 1663171) (lf 3375457) (lf 1663171) (lf 1663171)) (node (lf 14698569883) (lf 10603487262) (lf 14698569883) (lf 14698569883)))) (node (node (node (lf 11208351879) (lf 1843297) (lf 12482723875) (lf 11208351879)) (node (lf 1400995) (lf 132506990739632) (lf 16644595832) (lf 1400995)) (node (lf 100617260679318) (lf 8658034785) (lf 100617260679318) (lf 100617260679318)) (node (lf 50033081278475) (lf 3187075) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 96217938911367) (lf 108203214782563297027211302) (lf 16241680498) (lf 96217938911367)) (node (lf 7046897705) (lf 1117027414004498644) (lf 15436791910) (lf 7046897705)) (node (lf 103366643826858) (lf 3326245) (lf 103366643826858) (lf 103366643826858)) (node (lf 8265082710607389065360) (lf 102264245534736) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 100615985504407) (lf 109412288176133265261609002) (lf 128655075131446) (lf 100615985504407)) (node (lf 91277957943849737030778894) (lf 136905574121656) (lf 128657893703776) (lf 91277957943849737030778894)) (node (lf 4228309023) (lf 3547567) (lf 4228309023) (lf 4228309023)) (node (lf 66526963769429) (lf 13087506460) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 8043492070650799079562) (lf 7584211047) (lf 136351925076026) (lf 8043492070650799079562)) (node (lf 102816619585683) (lf 114852675792889672658288700) (lf 138553901154406) (lf 102816619585683)) (node (lf 1679561) (lf 3457383) (lf 1679561) (lf 1679561)) (node (lf 68725718605853) (lf 102265185058846) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 110511187435657) (lf 8634112179769926238370) (lf 1597603) (lf 110511187435657)) (node (lf 1867938) (lf 111830139851395719213367346) (lf 123159127523406) (lf 1867938)) (node (lf 106115288719513) (lf 3187075) (lf 106115288719513) (lf 106115288719513)) (node (lf 8043708269824413548682) (lf 3359103) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 5570256915) (lf 1908841) (lf 123156980039726) (lf 5570256915)) (node (lf 58827026554891) (lf 8121147495) (lf 16644751480) (lf 58827026554891)) (node (lf 1548349) (lf 3506479) (lf 1548349) (lf 1548349)) (node (lf 12470512450370236071954) (lf 15369109520) (lf 12470512450370236071954) (lf 12470512450370236071954))) (node (node (lf 972878684850651272) (lf 129758144512170) (lf 138550679928886) (lf 972878684850651272)) (node (lf 96768768688270) (lf 8389615723) (lf 138553498501216) (lf 96768768688270)) (node (lf 12953551032) (lf 3457359) (lf 12953551032) (lf 12953551032)) (node (lf 136903761928345) (lf 123155772080156) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 87421510402190) (lf 7449960495) (lf 13825065027) (lf 87421510402190)) (node (lf 3825639475) (lf 139104060407996) (lf 138554169589866) (lf 3825639475)) (node (lf 1026937276964864194) (lf 3457387) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 139103053717661) (lf 14362591262) (lf 139103053717661) (lf 139103053717661))))) (node (node (node (node (lf 1335435) (lf 1794263) (lf 128653464518686) (lf 1335435)) (node (lf 6510092319) (lf 111225898279995991999184976) (lf 1597541) (lf 6510092319)) (node (lf 93696104730989123407855638) (lf 974911) (lf 138554706460786) (lf 93696104730989123407855638)) (node (lf 7047028807) (lf 3482023) (lf 7047028807) (lf 7047028807))) (node (node (lf 43433863553039) (lf 1876195) (lf 15033720928) (lf 43433863553039)) (node (lf 30239724199943) (lf 133605831098546) (lf 131955220676686) (lf 30239724199943)) (node (lf 33539064422427) (lf 3482023) (lf 33539064422427) (lf 33539064422427)) (node (lf 12322920481182758551566) (lf 3506559) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 14161436819) (lf 108807751488355205353373736) (lf 113261912113206) (lf 14161436819)) (node (lf 837765199679471754) (lf 2039929) (lf 128657491050586) (lf 837765199679471754)) (node (lf 139101174472891) (lf 3522871) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443416787) (lf 123155503644696) (lf 16443416787) (lf 16443416787))) (node (node (lf 32437673615379) (lf 68726792478765) (lf 123157785346106) (lf 32437673615379)) (node (lf 131953275027600) (lf 8255332411) (lf 16643981413) (lf 131953275027600)) (node (lf 614467) (lf 3490139) (lf 614467) (lf 614467)) (node (lf 12765696388745191374874) (lf 133051376877596) (lf 12765696388745191374874) (lf 12765696388745191374874)))) (node (node (node (lf 4764917767) (lf 1761439) (lf 138549069316126) (lf 4764917767)) (node (lf 319523) (lf 132507057856721) (lf 16107724912) (lf 319523)) (node (lf 101167352135846) (lf 8658067569) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638143177) (lf 3424627) (lf 15638143177) (lf 15638143177))) (node (node (lf 87420906365067) (lf 1892455) (lf 15436374118) (lf 87420906365067)) (node (lf 819750800901554310) (lf 139104933028083) (lf 14631485530) (lf 819750800901554310)) (node (lf 103916399648939) (lf 3408159) (lf 103916399648939) (lf 103916399648939)) (node (lf 62128917192783) (lf 86871082516496) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 87421443301523) (lf 1117020816129425608) (lf 12214640694) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 113643749955258445950943288) (lf 138553095848026) (lf 91277957943850287122169894)) (node (lf 4228341807) (lf 3506491) (lf 4228341807) (lf 4228341807)) (node (lf 14564384979) (lf 95667980976156) (lf 14564384979) (lf 14564384979))) (node (node (lf 102814874558603) (lf 1135037413930598604) (lf 128655343566906) (lf 102814874558603)) (node (lf 63225878470707) (lf 70926889558125) (lf 131956831289446) (lf 63225878470707)) (node (lf 1728707) (lf 3514795) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 10940039198) (lf 1810525) (lf 1810525)))) (node (node (node (lf 13355835527) (lf 12987084341976316444752) (lf 12483584058) (lf 13355835527)) (node (lf 1466531) (lf 132506990543024) (lf 16913031292) (lf 1466531)) (node (lf 1515577) (lf 8657969249) (lf 1515577) (lf 1515577)) (node (lf 58829174300683) (lf 3375485) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 936845489248256136) (lf 127558852821190) (lf 16644333688) (lf 936845489248256136)) (node (lf 1400875) (lf 1135041812513980628) (lf 15705227370) (lf 1400875)) (node (lf 103366643826842) (lf 3408175) (lf 103366643826842) (lf 103366643826842)) (node (lf 1728595) (lf 13087408144) (lf 1728595) (lf 1728595))) (node (node (lf 100615582834823) (lf 109412288176133265261412394) (lf 131953610063926) (lf 100615582834823)) (node (lf 97318524510375) (lf 136905573990584) (lf 131956428636256) (lf 97318524510375)) (node (lf 4228243487) (lf 3178821) (lf 4228243487) (lf 4228243487)) (node (lf 66526963769417) (lf 113260167282716) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1302559) (lf 7584211023) (lf 138550948364346) (lf 1302559)) (node (lf 133603213631667) (lf 114852675792889672121417788) (lf 131957099724906) (lf 133603213631667)) (node (lf 1876169) (lf 3506535) (lf 1876169) (lf 1876169)) (node (lf 68725987057749) (lf 10603749406) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 11476885643) (lf 8929278099347788546210) (lf 13825064995) (lf 11476885643)) (node (lf 1368103) (lf 111830139851395168316571698) (lf 13825253454) (lf 1368103)) (node (lf 136902151184567) (lf 3293443) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315497035) (lf 3383707) (lf 7315497035) (lf 7315497035))) (node (node (lf 10134659219) (lf 66528037642343) (lf 15369355310) (lf 10134659219)) (node (lf 58827831861259) (lf 8121147447) (lf 16913186940) (lf 58827831861259)) (node (lf 68723570860085) (lf 3522863) (lf 68723570860085) (lf 68723570860085)) (node (lf 133605361377491) (lf 86871619387416) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 1269787) (lf 129207784521898) (lf 13087752250) (lf 1269787)) (node (lf 1450033) (lf 8389615707) (lf 15436914790) (lf 1450033)) (node (lf 12953551024) (lf 3490127) (lf 12953551024) (lf 12953551024)) (node (lf 8265118743802991411352) (lf 15369207836) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 6509813789) (lf 7449927759) (lf 13826023502) (lf 6509813789)) (node (lf 4094107701) (lf 1056891) (lf 133057014022256) (lf 4094107701)) (node (lf 1630279) (lf 3539307) (lf 1630279) (lf 1630279)) (node (lf 139103053652125) (lf 119857371365406) (lf 139103053652125) (lf 139103053652125))))) (node (node (node (node (lf 1335443) (lf 1794255) (lf 131951999451166) (lf 1335443)) (node (lf 6509797401) (lf 111225898279995991999184944) (lf 1876163) (lf 6509797401)) (node (lf 93696104730989123407757334) (lf 909375) (lf 138555109113976) (lf 93696104730989123407757334)) (node (lf 14564270279) (lf 3539313) (lf 14564270279) (lf 14564270279))) (node (node (lf 43433863536651) (lf 1908965) (lf 1876003) (lf 43433863536651)) (node (lf 56628540203047) (lf 2007157) (lf 133054732320846) (lf 56628540203047)) (node (lf 94905178124558541550665770) (lf 3514795) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12322920481182758518798) (lf 3539327) (lf 12322920481182758518798) (lf 12322920481182758518798))) (node (node (lf 116558702747794) (lf 136905372803303) (lf 14362787894) (lf 116558702747794)) (node (lf 1053937981793255562) (lf 66528306077753) (lf 131956025983066) (lf 1053937981793255562)) (node (lf 139101174472861) (lf 3391803) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443449557) (lf 15369175064) (lf 16443449557) (lf 16443449557))) (node (node (lf 32437673615371) (lf 68727060930637) (lf 12483076154) (lf 32437673615371)) (node (lf 1466419) (lf 8255266907) (lf 16644874360) (lf 1466419)) (node (lf 680003) (lf 3539291) (lf 680003) (lf 680003)) (node (lf 12765696388745191309338) (lf 136349911810076) (lf 12765696388745191309338) (lf 12765696388745191309338)))) (node (node (node (lf 11208302727) (lf 1695903) (lf 11678277678) (lf 11208302727)) (node (lf 352291) (lf 132507057856689) (lf 16241942642) (lf 352291)) (node (lf 101167352135830) (lf 8658067553) (lf 101167352135830) (lf 101167352135830)) (node (lf 50033081294923) (lf 3375481) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 96217938927759) (lf 57731273482279) (lf 15704809578) (lf 96217938927759)) (node (lf 3825606697) (lf 139104664576213) (lf 15034138720) (lf 3825606697)) (node (lf 103916399648923) (lf 3178789) (lf 103916399648923) (lf 103916399648923)) (node (lf 53331750412305) (lf 10939924496) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 100615582834835) (lf 1117024664621449416) (lf 15369420854) (lf 100615582834835)) (node (lf 91277957943850287122169870) (lf 113643749955258445950812216) (lf 15369764960) (lf 91277957943850287122169870)) (node (lf 4228341791) (lf 3522875) (lf 4228341791) (lf 4228341791)) (node (lf 14564384967) (lf 100066027552796) (lf 14564384967) (lf 14564384967))) (node (node (lf 102815008776339) (lf 1135039063399366860) (lf 131953878499386) (lf 102815008776339)) (node (lf 63225610002451) (lf 114852675792889672658419804) (lf 133056342933606) (lf 63225610002451)) (node (lf 1859779) (lf 3408231) (lf 1859779) (lf 1859779)) (node (lf 68725987057755) (lf 95668115193886) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 11208417415) (lf 1859683) (lf 12886237248) (lf 11208417415)) (node (lf 1859747) (lf 132506722107568) (lf 14362984526) (lf 1859747)) (node (lf 66524279136309) (lf 8657838145) (lf 66524279136309) (lf 66524279136309)) (node (lf 129206509478091) (lf 3391869) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 5570224147) (lf 127558852821158) (lf 16912769148) (lf 5570224147)) (node (lf 58827026571307) (lf 1135043461982748884) (lf 16107880560) (lf 58827026571307)) (node (lf 103366643761306) (lf 3440943) (lf 103366643761306) (lf 103366643761306)) (node (lf 63228026200147) (lf 113259361976336) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 828746454143238280) (lf 109412288176132714901618730) (lf 133053121708086) (lf 828746454143238280)) (node (lf 97318524510351) (lf 136904768684216) (lf 133055940280416) (lf 97318524510351)) (node (lf 106115557171377) (lf 3293509) (lf 106115557171377) (lf 106115557171377)) (node (lf 66526963769369) (lf 14362574876) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 17044242358287) (lf 7449960551) (lf 13087801408) (lf 17044242358287)) (node (lf 837769598262853778) (lf 139104597410012) (lf 133056611369066) (lf 837769598262853778)) (node (lf 1876173) (lf 3309929) (lf 1876173) (lf 1876173)) (node (lf 68725987057741) (lf 13087522846) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 13624500363) (lf 1876069) (lf 13825761358) (lf 13624500363)) (node (lf 30239724216359) (lf 134156727894226) (lf 15369617486) (lf 30239724216359)) (node (lf 136901614297241) (lf 3326211) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906480331) (lf 3408255) (lf 15906480331) (lf 15906480331))) (node (node (lf 12013707411) (lf 66527500754985) (lf 136351119769646) (lf 12013707411)) (node (lf 102816082649227) (lf 7986896999) (lf 123159932829786) (lf 102816082649227)) (node (lf 68723570860077) (lf 3408183) (lf 68723570860077) (lf 68723570860077)) (node (lf 8043744303020015894674) (lf 10939990040) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 32437673631771) (lf 1941613) (lf 113262180548666) (lf 32437673631771)) (node (lf 106114751783057) (lf 8389615675) (lf 15705350250) (lf 106114751783057)) (node (lf 12953518256) (lf 3342675) (lf 12953518256) (lf 12953518256)) (node (lf 1794139) (lf 126454307012636) (lf 1794139) (lf 1794139))) (node (node (lf 2080579601) (lf 7449927727) (lf 14631329882) (lf 2080579601)) (node (lf 1499191) (lf 1056831) (lf 136355548954736) (lf 1499191)) (node (lf 56630151012359) (lf 3375473) (lf 56630151012359) (lf 56630151012359)) (node (lf 8265136760400524181660) (lf 123155906297886) (lf 8265136760400524181660) (lf 8265136760400524181660))))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142613982750941 0x142e11e82bb0595 0x1436195839b0611 0xe6a287c39d06d5) (w 0xc941b94511873a 0xe3a289c23306e7 0x9cc18485118a22 0xdfa285c2bb0a16)) (q (w 0xf8a28ac39b073a 0xc2228bc4c703e2 0xba423143a5874a 0x9dc276451985ce) (w 0xaf4223451b84e2 0xaf4228451d8976 0xb0c278451f8576 0x33a28fc51f08b2))) (q (q (w 0xfbc1f985218172 0x14960ec82d68a47 0xd6a195c32b0729 0xdb41ae435b870a) (w 0xd0219dc33b06bb 0x52c1f943238646 0xdac1ce83608683 0x118c16e847486c3)) (q (w 0xc9e193834c86d7 0xcb41a3c399068d 0xc9e1938364865b 0xd3623f84230011) (w 0x108e21b84950011 0x105e23b84170011 0x11de21284810011 0x117622e84150011)))) (q (q (q (w 0xccc0b8832106b1 0xe861d083088a4f 0x22294c3250671 0x8ac17b442b8856) (w 0xe141d142f78452 0xce606883090672 0xe5a19ec3290679 0x76416a452b8732)) (q (w 0x113c208809a8a5b 0x12c4210809a8823 0x13a421b809a8843 0x26a297c145086f) (w 0xbca20ac41508d2 0x254099453185b2 0x8ac17c45338126 0x14cc04d85358452))) (q (q (w 0x26419083328a67 0xb5615682d48643 0xcce112822b0541 0xa8229bc14502b5) (w 0xe641b14539855a 0x13cc123850086c7 0x12dc12384b28a77 0xc3c18584d88a7b)) (q (w 0xffc189840a8a7f 0xc4418a84d88a83 0x112c189845889b3 0x1094267809a8a87) (w 0x24404a810c884b 0x11b417584c48a8b 0x53c21c45198a32 0x5341f943ef87de))))) (q (q (q (q (w 0x26a1f7c3ef02aa 0x107c00444398a8a 0x864202441f88fa 0xc4c278447d8812) (w 0x8ac14f454589a2 0x62c1264547844a 0x13d20c5c2950526 0x13fa14ac27704e6)) (q (w 0x13fe26c84d50626 0x1526113822b05a5 0x152e02780f3021d 0xe32192c3250705) (w 0xe741c443838722 0xe7612f8292871b 0x9b2195c32b0711 0xe4c18c426d8452))) (q (q (w 0x264000832f0713 0x2de05b80bb0727 0xe2a2a6c2a90815 0x2e4069438b8732) (w 0x15362a6840c8a9f 0xc6618d83190001 0x10fa18dc52b0701 0xd3a1c0c4730172)) (q (w 0x7e417743298652 0x3b409c8464869f 0x9ac12d443f81ce 0xf2404483ac8aa3) (w 0xffc03f83b88aa7 0xdee1c2837a80ff 0xde21c2c0b904a9 0xee619f83798732)))) (q (q (q (w 0xa422aac329024d 0x72c17d455784be 0xbd613082f48397 0xdc22acc2610511) (w 0x39c09c43718722 0xf0c1df80088723 0xf0e06e815e877f 0x5c4000838906a9)) (q (w 0xe26293809886ab 0xb3a10dc2250435 0xae415483090a22 0x78c1b1839e8a23) (w 0x64c1aa45278612 0x834223418f831e 0x64403081e68327 0x3d4150406185ce))) (q (q (w 0x10f4207809a86ab 0xb6016807a881f 0x56a2adc1ad0509 0xe7c184455d828e) (w 0x15860a1815a8abf 0xc241cb8399073d 0x5c21ccc2ef072f 0x143c10a435986b2)) (q (w 0xca41d3439b8736 0xd121cfc3090256 0x1454184434586a6 0xa1418d82ee86a7) (w 0x8dc00c8182850b 0x93c11a42ef846a 0xf0604383c08a1f 0x79a28ac0690255)))))) (q (q (q (q (q (w 0xd5c0b8456380d2 0xd5e1cd830882e3 0x4321b2c36d06c9 0x11a00bc10f002e) (w 0x25c10d403f807e 0x2b604880ac8437 0xaca0dfc16d037d 0x8ac15a42b38456)) (q (w 0x87604b821c856b 0x3e20b4c1690305 0x24c06240f9812a 0x31e04980c6818b) (w 0xac20b5c16b0335 0x25407b41838456 0x66e11582b681ef 0x93a125c2270495))) (q (q (w 0x8a4137424f844e 0x936113824c84df 0x6ea122c2210489 0x46c208416782ce) (w 0xac60ab84388377 0x2da15bc3ef0a45 0x5940c740b7811e 0xe001809a82cb)) (q (w 0x20c7c31d0001 0xcbc04c4001863e 0x2661988098863b 0xc2218fc3a70611) (w 0xda40c743098746 0x5c61b48170831f 0x22000c3510001 0x25c00440918122)))) (q (q (q (w 0x24e0498008812f 0x2204ac0950011 0x10a4004432f8832 0xd461f680088663) (w 0x221b4c42d0011 0x10c4004436d8866 0xe8e1e580088737 0x221d3c4350011)) (q (w 0xebc00443cb885e 0x16002809a8013 0x26a003c0070135 0x121c215409b8836) (w 0x86e0b7821a875f 0x25a10ec2250439 0x584197409782de 0xcbe242833082c3))) (q (q (w 0xd4204dc4870135 0x12241b4433187ee 0xda6247836c86a3 0xe8a1b6c48d0735) (w 0x124c1d3439b87a6 0xe9e24583ca8747 0x14ca004c3b50011 0xc04a43b5828a)) (q (w 0x7406343cb800a 0x31e1a98288803b 0x71615081c50549 0x1821a9c26d0521) (w 0x1140df43d383e6 0xa8e0da82a287db 0x592063c261018d 0x14ac1b741658372))))) (q (q (q (q (w 0xfbe1ca82f28373 0xdda20cc26f04b1 0x99c1c4417182e2 0x3940af426784d2) (w 0x9a609d815a81cb 0x56a0ccc1990831 0x3740ae43778236 0x9e40c885268713)) (q (w 0x9d40d683568833 0x7ec0fe817a86af 0xe920fec2fb03f7 0xe6220dc2b905c6) (w 0x2bc16644298552 0xbc2057c2430516 0x8da064c2890192 0x4da0c4c2390312))) (q (q (w 0x4d2036c0c300da 0xb94286401d803a 0x16c01e80468187 0x3741ce403d80b2) (w 0x16e071815e808f 0x8dc11a80190159 0x8d40c382ee8033 0xa26090815e830f)) (q (w 0xb5a145c12102b5 0x10c07c42ef8242 0x5921cec133026e 0xfb41504165836e) (w 0xa9c16943ed853e 0x6060c082348857 0x47e16b811f0031 0x8c216bc2a90a61)))) (q (q (q (w 0x79a216c23f0146 0x47a217c3a506ca 0x6342874431848e 0xc9c094418d846a) (w 0xc9e073810c846b 0x99a15ac1c70569 0x1562121c2410486 0xb6c17a443384e2)) (q (w 0x10d6175856285eb 0xfc2242c2bf0185 0x81422341938326 0x70c14f44898892) (w 0x1f41e741c3838e 0x122e1038444838f 0x97412d819f02d5 0x4dc0218132891f))) (q (q (w 0xe601c80b68087 0xe4a09bc0ad0471 0xe42050c0a90142 0x152427340a9816a) (w 0xe4e19e80cc8723 0x1372249c0ed0205 0x143e11282270302 0x4e00980150471)) (q (w 0x334093809d064d 0x49a00ac33d0652 0x3a60a580e9027a 0x4f616882270795) (w 0x67e12d819f04b9 0x96012802b0759 0x941fc8023076d 0x96411483ca8047))))))) (q (q (q (q (q (q (w 0x70c0e683ed03d2 0xa8414f804502da 0xa7c0b68045027a 0x6b40d240258542) (w 0x5b618a855a827b 0x67e0cf826f04b5 0xda20e1c555063d 0x73627180050006)) (q (w 0x1c0f4c2030801 0xc04980d884df 0xc048809b000a 0x26c0f48327800a) (w 0x14001845c83d3 0x26c19343b788d2 0x5440f4840e864f 0x46c208815304de))) (q (q (w 0x9be1a083f083d3 0x1406d80310801 0x4c406d4031817e 0xcc028815d00f6) (w 0xe6a019c0030802 0x50c028c0090112 0x11dc06d815d005e 0xc404d83310126)) (q (w 0xbe20881530066 0x1004018c20d0841 0x54c01780070067 0xbe0f4811b0822) (w 0x36e2088151081d 0x1102017c11b005e 0x1182098c153029e 0x52c098826f041a)))) (q (q (q (w 0xbe08d802f0376 0x46c098c14b0821 0x1ec06b804283d3 0xfb2021c04d00de) (w 0x136112822b02f2 0x82409a83cb01f2 0x1be021809b041a 0x1c404980950265)) (q (w 0x80c04484ce81af 0x35c00183bb07ba 0x37c021806f00d6 0x1c19840438136) (w 0x1ae2008003000a 0x46c20881530086 0xbc0f4841502ae 0xc9a017c11b01b6))) (q (q (w 0x1c20b4043800e 0x1be23c8003000a 0x22615081c50335 0xbc035814900dd) (w 0xa5c0d0826c805f 0x6240b440d78526 0x4d60be823881f3 0x5260c181cb0565)) (q (w 0x54e0f781f107d1 0xf32017c031005d 0x4c41db41698782 0x10440a584688263) (w 0x9ac149414b800e 0xf640fc84cc8307 0xab417c419b82a6 0x72e00383be8343))))) (q (q (q (q (w 0xa1a0f4c2a70545 0xd740d24203847a 0xef2137c1910836 0x6440f342878116) (w 0xace05c82528547 0x141a193c2df0611 0xcc629f84db0626 0xb8410c85130611)) (q (w 0x534031842e8683 0xcae19582f086bb 0x1aa0dcc1b90461 0xe9a0a7c031029e) (w 0x137c0018005000e 0x89c0ee82d0874f 0x7760ba822b02f2 0x14821dbc1210ac1))) (q (q (w 0x5bc10e43bd84f6 0x876186843282df 0xf2a0b6c27502d9 0xb7c07443bf800e) (w 0xb5e18582d681d3 0x4c217ac30d05e9 0xaf421641318296 0x4f613a813c8297)) (q (w 0x142a159c2e90565 0xc2c28843c18622 0xa1618682848797 0x10621abc31506ad) (w 0xc4405743cd85ce 0x88e1118266815f 0x282121c2210485 0x9e4137408d811a)))) (q (q (q (w 0x99e13b83408143 0x52137c2eb06b9 0x7c0b54015829a 0xefa0a6c25904b6) (w 0x9ec159416b8136 0xace16c83ca84ef 0x8c2133c2bf04cd 0x10c20743418432)) (q (w 0xf521aec297044e 0x9b21dfc3ab035e 0x8a40a6417382e6 0x894136c177029b) (w 0x89c11482928797 0x5ce0b9824c882f 0x93611b8189049d 0x96c12c801f0189))) (q (q (w 0x10660ab82f8803f 0xc002800706a1 0x1c1d1441b89ba 0x10b62738003000a) (w 0x12f207cc0f90471 0x95a217c4b90552 0x105c02144338322 0x554207445d81c2)) (q (w 0xbc2230c45d00d6 0xbfc13082190372 0x6e618383050606 0x139c27182a909d1) (w 0x108c15481cc85e3 0xc00280070746 0x30412d42ff85e2 0x14003809684b7)))))) (q (q (q (q (q (w 0x93204bc2250006 0x8f416643038156 0x6f60de829e860b 0xc1e17a831b0439) (w 0xc6e09c8041021d 0x6e6154823d0371 0x43206bc17301ad 0xe5c16b40ab8156)) (q (w 0xbca0b9c30b05b2 0xfba0f4c1e503d2 0x41216bc2dd0a1a 0xcac14d410581da) (w 0x140e5432b85b2 0x72e1e38003078e 0xe5e00380030125 0x12621d1c0970111))) (q (q (w 0x107a1f7c2050416 0x127c00380050006 0x12840538444883f 0x9fc13d84ea8847) (w 0x141e123801888ef 0x8c414d823b0855 0x86405383730706 0x49c1a8834b0692)) (q (w 0x32c13d80b90a0e 0xb0407f82e5029e 0x38406c40ff81da 0xe9c07f80d9881e) (w 0x51420a813b0aa2 0x5ac29c81cd0126 0x140018091012e 0x26c1628391000e)))) (q (q (q (w 0x43420840e182b6 0x1c001809101c2 0xb141c8800502d6 0xab416940e18136) (w 0x126c0c884be81ff 0x10ae17481288693 0x142e0a781510881 0x29c13b83b90205)) (q (w 0x10541ae80ed04ef 0x97c08a81450262 0xa3c08e84110582 0x91c1a88219051a) (w 0x14003800306d2 0x25c114816b0a72 0xa36070826b074e 0xa36146828f02b9))) (q (q (w 0xc049809101b1 0x8a4003809b000a 0xb0410c827681b3 0x4ca13bc0ed02a2) (w 0x9dc20a835d828a 0x364065801906a2 0x14e41b48093051a 0x5ac0038003074e)) (q (w 0x104404b809b000a 0x454114825f04d6 0x5c206cc0e1023a 0x2c4122819d0382) (w 0x95c14e829b030a 0x9dc06682310466 0x9fc17082190172 0xd0c1bd83730a52))))) (q (q (q (q (w 0x3b4081833f0716 0x2c60a882c3014e 0x5460588551074d 0x14e40e6835d082a) (w 0x24c197816106a2 0x4541628283012a 0x26c04b811d0822 0x5440e6409381c2)) (q (w 0x48c07b80c50a72 0x104408a82c50506 0x32c0708097023a 0x3160a282f8812b) (w 0x120c26e809508d2 0x24c001822b043e 0x10640c1409381b2 0x14e40e680b1074e))) (q (q (w 0x1374062841501ee 0x8ac10f82270906 0xb141418093000a 0x47420880d9022a) (w 0xa4a049c0e1012e 0x24c003822702ae 0x8ac17c80e101b2 0x141c06c8093000e)) (q (w 0x38404b811d0196 0x25622e840e8127 0xb8423640938126 0xb0c27740d985ca) (w 0x1c001805081c3 0x53c2494051800a 0x26002800882a3 0x8c20b0c0a702a1)))) (q (q (q (w 0xdc414d8151058e 0xcd419b838b0646 0x3b410c80a7019a 0x112426584c30172) (w 0x147c26284c908c6 0x7320b8c4770a16 0xcec0d24183800e 0xe4c18f419d819e)) (q (w 0x6c60d882968383 0x7360a7830d064d 0x12ba119c20d095d 0xffa122c4bf040a) (w 0x554035426b8466 0x9de16084b882ab 0xa0e115822705a1 0xef422980a709d5))) (q (q (w 0x9ec251428d81a2 0x37c0ae42938502 0xbac11a81e6852f 0x7dc0fa8358846b) (w 0x46408b832083ef 0xb961bd825285a3 0x3e2063c271018d 0x19c18c43218026)) (q (w 0xa940e281be80cf 0x14ac1b181e8837f 0x4a41968078838b 0x8242564079829e) (w 0xc66024807a83d3 0x6c2193c3110609 0x1dc08441b181c6 0x194033432d81a6)))))))) (q (q (q (q (q (q (q (w 0x4fc052809f063a 0xe7c09380e9065a 0xc7c1948345067a 0x34a032c14f05be) (w 0x1e41a581010a52 0x62033c14f0252 0x12cc17a853d012e 0x9ec05c81c280f3)) (q (w 0x8418c409f829e 0x342010c0d10212 0x8ec00c40a581ba 0x11407b40d1859a) (w 0x7bc03481c4808b 0x6441c240e985be 0x13aa07bc28105d6 0x44a080c51b052a))) (q (q (w 0x1c00180050122 0x122a089c16b0136 0x70e1d88449035e 0x7160f782dd05e5) (w 0x9ee228824708a9 0xe5a14ac1ef05ad 0x1ca16bc09b000a 0x13da039c007000a)) (q (w 0xce2171c2e305ce 0x9fe161827f014e 0x4ca18cc54709c5 0x138c0c1431d803a) (w 0x14048810c8307 0x7fc17b432d8006 0x4e2197c17702f2 0x1cc09c433785ae)))) (q (q (q (w 0xb7c266407385ae 0xf3c15e83e68673 0x15c0e4803e8677 0x5ac039403f80b2) (w 0xc003800880af 0x444007803e8013 0xd4201fc055002e 0x1c04b80050a0e)) (q (w 0x3b41b440558006 0x1ce0b5832c80b3 0x10920e4c2eb0671 0x85c09a432d810a) (w 0x126c1a482570352 0x6360e7818c826b 0x73e103820f07f9 0x73c1fc82090931))) (q (q (w 0x31e0d680c6839f 0x1122103c1870861 0xa1219cc3f10412 0x1aa142c261035a) (w 0x5940f2433f841a 0xcfc210416583ce 0x2a401041e5865a 0xc7c1a2833d0382)) (q (w 0x1404b848e8043 0x2a6104820f05ae 0x1400180070735 0xcfe05c8432865b) (w 0x14001800706d9 0xa7c02282a08687 0x102c0e982ca853f 0x8bc1af81a102ce))))) (q (q (q (q (w 0x100c000847d0432 0xf340f381890076 0x85c15381ed03f6 0x95c04e82f905f6) (w 0x704013802904be 0x2e415b80f70322 0xfac1fb8123080a 0xe941b2840107ea)) (q (w 0x14341c7831f067a 0xa04175830906f6 0xa61238206804f 0xd207bc1e500dd) (w 0x4c007809d014a 0x47a007c1370472 0x7642184013830e 0x2e428a40298052))) (q (q (w 0x1860f88060814b 0xcb405c80630855 0x29208fc415074e 0xe9c003806b00b2) (w 0x104420a8003000a 0x1c160836880b3 0x48e2088003000a 0x4de16082bf08a1)) (q (w 0x38609b80e108ad 0x1ac09bc0ed0149 0x59e20a8411074e 0x13dc01580a70a9d) (w 0x102422b84ef094e 0x59c0c3c29308e2 0xc7c19e855f068e 0x834070829305c6)))) (q (q (q (w 0x103c07b84210a6e 0x4ec076809e82cf 0x56c23184c9098a 0x62603a82090672) (w 0xd020d0c02b0519 0x1124261823b014e 0x61c1028525098a 0xcf429b81890842)) (q (w 0x3dc1d0831f06e2 0x59c070840f0526 0x105417483a683cb 0x11c417484f683db) (w 0x7ee29b80d981b2 0x10820f2c0f703ca 0x3740b88207840a 0x7940fd853702be))) (q (q (w 0x59e0b3840f01ee 0x101c0b8c3290149 0x108412b820d06fa 0x86425282fd0322) (w 0xc5422a80ed0172 0x7ee10384c683cb 0x14dc18a846f03ca 0x24c27e84ed09ea)) (q (w 0x102a0f2c3150526 0x95c106837d02e2 0x12a417e81910842 0x150c07682190626) (w 0x8be10384ca842f 0xc4c2398381042e 0x151427c85030a6e 0xa4c07b831303ca)))))) (q (q (q (q (q (w 0x11920f2c167081e 0x5c41ff42178a6e 0x108412b820d06fa 0x86424d82478322) (w 0x91422580ed0172 0x134c26b84d1042e 0x3dc0b382fd03ca 0x13aa0b3c40f0526)) (q (w 0x586236845302c2 0x8fc0c880b704ad 0x117c2338473001a 0x8c40b180ef01d6) (w 0x99c0818151020e 0xe841b88323014e 0x79610c855f06f2 0x794220833f0889))) (q (q (w 0x7962af83790432 0x11ac201813708a1 0xc40c3816103ca 0x157c1a383a10646) (w 0xa4c06c831f067a 0x81c231413781c2 0x1224053815102c3 0x85e10384c283cb)) (q (w 0x4dc018818703ca 0xe8418f8323067a 0x4de070829301b2 0x13e428180b108e5) (w 0x1092058c49109ca 0x13642a280b10626 0x4841da81370a86 0x103c07b8167022a)))) (q (q (q (w 0x11f401584a28163 0x374118827f0432 0x844292815f0476 0xe841b881df0062) (w 0x29c070829301b2 0x61e10384c482cf 0x8c411d85250841 0x29c0b381870432)) (q (w 0xa4c06c83a106e2 0x644244416781c2 0x114c05c821904ae 0xde40b38441088a) (w 0x38414980d90abe 0x29c1e181c082cf 0x11c422b84f70172 0xa4c06c816703cb))) (q (q (w 0x9a404f416781c2 0x13ac277809f81da 0x364070846b08a2 0x61c134829484bf) (w 0xa0627c84fb0552 0xe7c12b81e10539 0xe841c180b901da 0xa6a0f0c55f06f2)) (q (w 0x7bc0b282570072 0x5fc0c88117058e 0x117c209847308ea 0xde41b1838303c2) (w 0x99c0c281630abe 0x86411880b30442 0xe605383a106e2 0x42414d80770a99))))) (q (q (q (q (w 0x2e407680d3073e 0xcf41d083830646 0xe40c48161063e 0xa4c05382810432) (w 0xac069403981b2 0x3ec0788339011a 0xa6c1328191032a 0x864154825304ae)) (q (w 0x114c22c845b0172 0x11042268443088a 0xde41d083830072 0x36418f833d0abe) (w 0x59c09b81e50526 0x38414980d904be 0x83403e84048073 0xb4a03bc3e1096a))) (q (q (w 0x1da046c2ef056a 0xe841b880a70682 0xf4c22440b38526 0x111c106820507e2) (w 0x1114229845b079e 0xa4c2af83630166 0x100c10684b28167 0x13cc1ef821707a6)) (q (w 0xd8c05984a109d6 0x2ce07082930abe 0x3c616c82e109f5 0xf4c26440b38166) (w 0x12e410682050812 0xf9416d855f06c6 0x2cc25384f70a0a 0xa4c1db808d0476)))) (q (q (q (w 0x125a07dc0e1081e 0x2c047805d02ca 0x37413f81c10042 0x157c1b1820d02be) (w 0x1841f4400b814e 0x41ac806b04c6 0xec0db808f0176 0xf340f3825704a2)) (q (w 0xde41b1817f0322 0x54c0b182190abe 0xfe403e83d48003 0x2c000c0010077) (w 0x29c133856102a6 0x23e10681e88017 0xd3c25b804704fd 0x10bc25e823d0056))) (q (q (w 0x8ec25d83fb07ae 0x34c07780b6808f 0xbcc015829b0282 0x66c1fe823f0552) (w 0x81426584cd07b2 0xe54110817f008e 0xcf41d083830a1a 0x99c0b18219063e)) (q (w 0x125a023c08f014e 0x2c023c04707de 0x15840538267030a 0x4ec18e400b8442) (w 0x7e414d82f301ce 0x116422d83cf0552 0x2cc07d82190016 0xe841c1850d072a))))))) (q (q (q (q (q (q (w 0x158403b80e10526 0x103c07b80b10072 0x7e413482f28017 0x13c427983df0552) (w 0xa4c28683950016 0xe42b080fb01c2 0x3c407b840f0162 0xf0c010400b8162)) (q (w 0xf4c0f3840900ba 0xd8c2b083e50322 0x12e2010c2db0abe 0x8403bc4c9040a) (w 0x14141f280a703f2 0x115c27784a709ee 0x3dc01c85610016 0x2c4070840f0526))) (q (q (w 0x50c00e839c8017 0x95c0a580b6803b 0x58c10c81910976 0x8624b80a704ce) (w 0xde4010820d0001 0x99c00681850abe 0x40c07580ef020e 0x29c11882210646)) (q (w 0x11c10c83a106e2 0x40c11880e7003a 0xe841b88323014e 0xe9c10c80e10526) (w 0x2c08a8121026e 0x6ec07b840f0162 0x13b2000c0f70016 0x4f41cc81ab0aae)))) (q (q (q (w 0xac0c881ef0142 0x83410284030986 0xaa4166823b0966 0x427884a109e6) (w 0xc241c7835b074e 0x2c407082930a1a 0x103c00581150242 0x605880f101ee)) (q (w 0xcdc02e82a300ed 0x39c00e83e503f2 0x157c19183630206 0x141405382db0742) (w 0x13bc25384e309ee 0x48409b800108ae 0xa4c07b800b022a 0x605880e1081e))) (q (q (w 0xf6c05a81430739 0x7841e9825708ca 0xde41ff84bf0692 0x157c106820506c6) (w 0x136c1708219095e 0x134c22584d709a2 0xa4c07b80010936 0x605880e1081e)) (q (w 0x8341be81710819 0x8640c8842104ae 0x116c23a80ed0172 0x3610384cc8017) (w 0x834206400b8016 0x341878061097a 0x8ec118837506ca 0x2c1db808d07d2))))) (q (q (q (q (w 0x12ac27d80a70432 0xc3c22d84f30a0a 0x48417e80e10526 0x864123400b8662) (w 0x3612280ed0172 0xbb402e843f0535 0x95c12882a3016a 0x91417e819103e6)) (q (w 0xdbc1b283790716 0xf6c11d823106ea 0x3423283b7011a 0x134426d80a70432) (w 0x126c269844b09ae 0xbf419881210016 0x3dc07080b10002 0x162000c40f0526))) (q (q (w 0x157c1a384df0062 0x61c06c84530582 0x89c02c400b8526 0x3606c816f0032) (w 0xf241f981f104dd 0x103c018800c803b 0x8606c855f068e 0xe620782930002)) (q (w 0xe4160844f0245 0x174190807a8073 0x4141cf809d0092 0x45405c80ed02a2) (w 0x834104818908c6 0xa4c1d0832302de 0xac035404781b2 0x1241de84148093)))) (q (q (q (w 0x1660a3815d01ba 0x1761e8807d07e5 0x89c035805f0659 0x2e4076839f0032) (w 0x5bc023805900ba 0xe407b800b0002 0x103c149831f067a 0x1640e3405d81b2)) (q (w 0x2c02e833900ea 0xc7c19e803901ee 0x2e06c840f0526 0xe400583ef0841) (w 0x16616084888017 0x342005c0390016 0x454090840b0a9a 0x103c076809f014a))) (q (q (w 0x6bc00783b28073 0x6a40d2817d0356 0x117c20781910056 0x3dc018803907e6) (w 0x157c1a3850d071e 0xc241ad831f067a 0x7bc21a81928073 0x1104222845b0322)) (q (w 0x157c1b183a70072 0x40b7840f0526 0x9ea01cc00b01b2 0x176153823b050a) (w 0x484296852503de 0x1164222845308b6 0xe415c82c10842 0x8b4207829301ee)))))) (q (q (q (q (q (w 0xe600580d90002 0x1d6205854d0599 0x1d401583890779 0x48409d80190476) (w 0x3b404f8127022a 0x14341c7840f0172 0xc7c19e855f068e 0x19203ac0f702c2)) (q (w 0x73c25580b901da 0x117c23d841d093a 0xa4c07b804700ea 0x3640058039030e) (w 0x2e207816f0002 0x69c0d580350385 0x3e4190817d0022 0x34c06e809d0472))) (q (q (w 0x2e40158205019e 0x110422283390892 0xcf41ad81870016 0x103c149831f0612) (w 0xe406c800102de 0x3da005c03900b2 0x12ea008c00b076a 0x66c25e807902e6)) (q (w 0xe540ef813b0286 0xb5a01ac2e10a1a 0xe600c839d044e 0xd6116820d006a) (w 0x6ac1df817d001d 0xac03081a50352 0x3dc01c814300d6 0x157c1b18191081e)))) (q (q (q (w 0xc241ad831f067a 0x441d3803505c2 0xa4c0b780010016 0xe2007c0f7081e) (w 0x3c01d40478286 0x441d38293006a 0x40058047081e 0x1492007c0f702de)) (q (w 0x111c090852d00ba 0xb0422c844508b6 0x77c0cd800f0572 0xe9c170822d0526) (w 0x2c023840f0022 0x3e07b816f0002 0x5cc26380290995 0x11fc0cd813b05ea))) (q (q (w 0x11c1048039099a 0x8142608056806b 0xd407b80470842 0x3dc170850d072a) (w 0x441d3800f00b2 0x5bc20782930016 0x8403b400b8002 0x103c00580010526)) (q (w 0x56406e819c801f 0x19c27e813b035a 0xac03481910862 0x1024264812103b2) (w 0xaf410682050a06 0x11c405c800f04ee 0x103c14980f701b2 0x129c22b800102de))))) (q (q (q (q (w 0x12e2007c00b09ee 0xd8c0308409041a 0xf9427b82e30abe 0x4603b816f008e) (w 0x9dc106807d0811 0x3c02383e50022 0x3dc0058457094e 0x40b7840f0526)) (q (w 0xb84052826a8017 0x119412284d701da 0x134c170855f068e 0x112c160840f0526) (w 0x136a007c00b09ae 0x8cc1ff83d3076a 0x11c12283db09a6 0xb042af8363001e))) (q (q (w 0x134c22584d705c2 0xa4c07b800b0936 0x2e000816f081e 0x13ec27a809309f1) (w 0x46090842c801f 0x2e411a40218aba 0xf8c28b846f00c6 0x7c411a403583be)) (q (w 0x11cc1f3838100c6 0xd620780350126 0xd409d801102b5 0x3dc18983150042) (w 0xcc429d80128023 0xc3c18a822d092a 0x129404984a88027 0x4c00881910043)))) (q (q (q (w 0xc4c18a80f7041a 0x11cc01583bc8023 0x14a409080dd0a82 0x51c1a5815b02ba) (w 0xc4c187800f001a 0xca4095400d862a 0x1a403080ed06ce 0x116423983e70702)) (q (w 0xd409d828b0a82 0xbf42078191001a 0xc54189830f001e 0x3c008802101ee) (w 0x3dc18a8313061e 0x360b780010016 0xcc429d81210a49 0x77c0088211001a))) (q (q (w 0x3c000822d02de 0x2c18a8313061e 0x24c0fd400d81ee 0x3418a8313045e) (w 0x1402006c0f70016 0xc5424a83310052 0x24c281400f861e 0xc4c007800d09fa)) (q (w 0x40b780f7062a 0x27409a400d8016 0x14a41ad837b01a6 0xffc01580a50696) (w 0x2e424d81df0466 0x135c07682fd048a 0xc3401484d48023 0x1192009c4db0662))))))))) (q (q (q (q (q (q (q (w 0x34269844b0022 0x2c000840f0526 0x2c1da800e801b 0x3dc0b78001001a) (w 0x12041da8012801f 0x4005800d001e 0x92a000c0f702de 0x24c16a80ff03b6)) (q (w 0x1c0df400b8242 0x4ec08f400d82d6 0x1054011828c801f 0x51c0ae80dd01c6) (w 0x38c02840118526 0xcbc007815d0027 0xd1c19e8011001f 0x77c28c855f063e))) (q (q (w 0x7b418440218526 0x4614980110a52 0xa6202807d07c1 0xd61fe807d07b1) (w 0x4401cc421040a 0x147c010800b0a3e 0xc1427c40118016 0x9a010c4eb09ea)) (q (w 0x11ca013c40f0342 0x11e235846f060a 0x108c015802707f9 0x11c05c828d0382) (w 0x37421082050042 0xa7c0ae8115054e 0x14341c781470aba 0x103c149831f067a)))) (q (q (q (w 0x8610d800b0a3e 0xac030813d07c5 0xd8c01d8191003a 0xe4184835b0abe) (w 0xa4c010801d8052 0xc4008800b0a3e 0x7b407b840f0002 0x86189842c8023)) (q (w 0x407b800b0022 0x92414781fc8017 0x57411580190136 0xd2008c147053e) (w 0xd1c2108205001e 0xc420782930abe 0x3dc000800b0022 0x4615e842c801f))) (q (q (w 0x6ea013c0930822 0x9c00740118022 0x72007c09701ee 0x93a00ec40f0526) (w 0xf407280190036 0x7428e8011031a 0xa7c11582ad055e 0x2c00080f7028e)) (q (w 0x2b200cc00f0062 0xa7c126822b0006 0x3dc00c815b0242 0x25c007800b0002) (w 0x3e03e833a8017 0x6603e80830755 0x10b2005c1ed0015 0xab414f401b8126))))) (q (q (q (q (w 0xc4c04b801b09fe 0x2e00080f70016 0x2a00dc16b0639 0x32005c0f7076a) (w 0x9fa006c209041a 0x7b402a800d0046 0x38c06e840f0822 0x4842a48289012e)) (q (w 0xa7c115816a803b 0x74011c0970112 0x76005800101ee 0x74013c30f086d) (w 0x1524006401d8016 0xcd2014c0970242 0x1241de834d01d2 0xc0b5800500d6))) (q (q (w 0x107c1d38437000e 0xa42108205082a 0x15240058001081e 0x56c09d828901ba) (w 0x1402014c0f70242 0x8a01ac315061e 0x7401a80010052 0x6cc1a9401d8016)) (q (w 0x8e0ba8177044e 0x50c0ae801b01c6 0x3604b800c8037 0x4c1444029809a) (w 0x3dc00d81210a92 0x6e0b583a28027 0x8c0b54039882e 0xe407180970112)))) (q (q (q (w 0x2c00080f70026 0x8340144013803a 0x31c27040298412 0xe540fc82f48073) (w 0xb6c28683dd09c2 0x14bc00883a70036 0x5740af813b0286 0x4e201dc0350512)) (q (w 0xb5c0b582a503d6 0x4842a48211012e 0x81402b403d8052 0x4842a483b7007a) (w 0xb6c01c403d8052 0x107c1d384370036 0x46008801b806a 0x1ac00780dd0035))) (q (q (w 0x37401480110ac2 0x4c01e82930076 0x103c000800b003a 0xe1c10e400181ee) (w 0x600084248017 0x1ac039805f07b9 0x39c0878053009e 0x3e04d8129024e)) (q (w 0x27403580530221 0x14a406780cd0056 0x105405c800f0696 0xa4c0f6841f074e) (w 0x3740ad813b0aba 0x4207811b02be 0x642a9400f81ee 0x16c01184388023)))))) (q (q (q (q (q (w 0x3dc000811b001e 0x540d6800a8027 0x7b421b80b909c2 0x105421c841f074e) (w 0x3740ad813b0526 0x4207811b02be 0x2e009800f01ee 0x44a007c11b01c9)) (q (w 0x16c02983b50046 0x158400840138236 0x4009811b00b6 0x14da008c00b01ee) (w 0x2c07b80010236 0x5ac01683ae802b 0x56c01f810f025e 0x15842a58053001e))) (q (q (w 0x6b4183400f8236 0x107c1ee84e103f2 0x37421c8437074e 0x15840ad815f0276) (w 0x2c00880150236 0x621280f70002 0xbc0a784690871 0x2c00984608017)) (q (w 0x103c00781548023 0x406d800b0022 0x7241b5400181ee 0x3e11482d68017) (w 0x4620a82df086d 0xb5c0028207091d 0x404b801f0452 0x8241e580a88027)))) (q (q (q (w 0x25c1368056802b 0x123c13682d68033 0x6200dc207012e 0x7600a8019840e) (w 0x6a00cc1430031 0x4c00a801900da 0x400e80f70002 0x82c21040018026)) (q (w 0xd32000c0010027 0xe00380050006 0xd0a002c0810395 0xb9c151400789c2) (w 0xe2608002802b 0x84c06580010009 0xeec004401980d6 0x6e0e5808b0013))) (q (q (w 0x107a00cc0310031 0x1403540138026 0x760418286800b 0x741d680810751) (w 0x4742a48438803b 0x8e1c8816a803f 0xe62014c0830011 0xb6421b402b84c2)) (q (w 0xb040a8402d8306 0xd60a78484805f 0x80a01cc2c10209 0x105c0c5403b8622) (w 0xfe1878294807b 0xea01cc14f0071 0xc3c0e2403b84e6 0xee130803a808f))))) (q (q (q (q (w 0x1424276827d0949 0xee01d841a8093 0xe9a01ec0d70079 0xee0af80dd0076) (w 0x13615482190655 0x13e08680d50265 0x4e2028c0fd0445 0x1ba029c0c101e6)) (q (w 0x11e202ac06b010a 0x5ea02bc401010a 0xf1202cc4e1091a 0xbd200ec01d00fe) (w 0xe5412a8015024a 0xe94286837b06ca 0x984186814f039a 0x16e112814c802b))) (q (q (w 0x109200ac1910029 0x84212405d8402 0x7614b801c8043 0x103c02fc0190849) (w 0x15e02b842480c3 0x1092031c0f30635 0x1082032c06f062e 0x19603280678402)) (q (w 0x30a034c143052d 0xb64214406d829e 0x1ce0b4843a80df 0x1d60a2853502d5) (w 0x50c000805f00e5 0x984026405f88ba 0x67c15c84dd074e 0x60c04b80230606)))) (q (q (q (w 0x1c073816b086e 0x4b402f806101ea 0x1d4198815b0276 0x86412d84de809b) (w 0xb3c1c7838d0536 0xae40eb84dd081e 0x89c11482370032 0x109421682ff0396)) (q (w 0x5ac0c18097005a 0x13408a810b0236 0x1d407a80e70662 0xb1408e8022809b) (w 0x6e40154023809a 0xf41d3810109c2 0x104031805301aa 0xb427482ff013a))) (q (q (w 0x8941aa81830572 0xb626e84e70456 0x4e4038807d0801 0x7e40168091017e) (w 0x43409d814307ba 0x13a42438017021e 0x2ac1158229018a 0x139c1898019087a)) (q (w 0x5c0278158802f 0x10e42678019087a 0xf7200bc01f0046 0x22c004808700d2) (w 0x133c1e38019081e 0x4ca004c0170236 0x18402182d702ae 0x2601180170012))))))) (q (q (q (q (q (q (w 0x10e408d800d0039 0x3629a82f90292 0xcba00bc2b10085 0x340a38017040e) (w 0x37c08d801a801b 0x3411480430872 0x1ac107841e801b 0x660eb808106ae)) (q (w 0xbc402d820b07d9 0xfc115817702f2 0x46c09d80170076 0x7bc00c81cb06ee) (w 0x9cc15d809703be 0x7340a783250836 0xaec1398437082a 0x25c00383030836))) (q (q (w 0x77c005840f012a 0x24207800d085a 0x10841028003003e 0xe03084250196) (w 0x1ba004c20503fd 0xc34015400b8572 0x5613c8014801b 0x32005c30b0015)) (q (w 0xb7400a400d84e2 0xe0338002802b 0x3e12c800f04b9 0x74c0ea8051008d) (w 0x6613984dc802f 0x6e0fa81d306ad 0x7dc12180c905a1 0x45c0d683570036)))) (q (q (q (w 0xb2c120839506fe 0x78a00ec50d071e 0x9c212401f86c2 0x19404980208047) (w 0x86033802300ce 0x19c00383150849 0x8616680078042 0xc7a011c0070429)) (q (w 0x1c1d04027800e 0xb6003855e8057 0xd201dc0070611 0x940c14035800e) (w 0xf60de8182804b 0xbfa01fc29905e1 0x1c03640418532 0x1361998182808f))) (q (q (w 0x5ea003c0070039 0x3c0cb80590032 0xb92007c1010092 0x6615f803b0432) (w 0x133c200807d07b9 0xbd4295802c803b 0x98400c402d84e2 0xee04e82368033)) (q (w 0xc62024c20d00ad 0x122022c04d008a 0x1302024c4b100ce 0x51c004404d840a) (w 0x5dc210853505ee 0x26024821302f2 0xa7404c8037031d 0x864155813f017a))))) (q (q (q (q (w 0x87c006802d0032 0x113c0768483084e 0xac1c180490006 0x1a400083c68033) (w 0xc4035801d0102 0xca00ec0490426 0x74015c3bb0106 0xb610384c0803b)) (q (w 0xc602481210a91 0x7440c8801f0045 0xa0c26f81ad03de 0xf4012849f0982) (w 0x12c4273850f036a 0xb0415e82c30632 0x113c11582250602 0x2421b80490006))) (q (q (w 0x12c0518018803f 0xf1c2878039005e 0x152401881dd022a 0x54006849f0082) (w 0x10dc109844f03de 0x9c1a2804508d2 0x7c004801104e2 0xc00e813109c2)) (q (w 0xc40ee400d8092 0x36006802c802b 0x10dc1ab81ef0099 0x4409884e1003e) (w 0x5400e80030012 0x12414181d10426 0x46400b40138026 0x2c1c783950042)))) (q (q (q (w 0x3c01a823d0782 0x5e40ba81810a1e 0x121c2418427044e 0x11a4270801f089e) (w 0xfc27380110262 0xc00e80450026 0x66426081ef0092 0x8940bb800d09be)) (q (w 0x2e2108009086e 0x109c10f80070565 0x7c21b844f0906 0xfc27380110262) (w 0x7402280090026 0x127c13a80490006 0x5b2003c4e10016 0x109c08b82c90446))) (q (q (w 0x4400d844f0906 0xe3c0578131086e 0x11a413a804706fe 0x740228009007e) (w 0x127c0d680490006 0x754270801f0016 0x1e00984e7000e 0xc9c017803b09b9)) (q (w 0x9c1c78345000e 0x2c24f8275008e 0x11400984e7007e 0x7423481310022) (w 0x89c11284e1003e 0x240248003089e 0x105c07181b28007 0x89c0bb81750522)))))) (q (q (w 0x12400182130452 0x6c401540078346 0x89c0018007093e 0x80426740038092) (w 0xe02184210006 0xc06f802900d5 0x80402e80550002 0x83402e8005041a)) (w 0x842 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h43 h84 h86 h90 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u127 (R u111 Z2414 111) 127),Z3974,(R (R u1 Z18 1) u2 2)⟩,⟨(R u16 Z784 16),(R u63 Z2826 63),Z4086,(R u16 Z784 16)⟩,⟨Z1361,(R u63 Z3237 63),Z4164,Z1361⟩,⟨Z1789,Z3827,Z1789,Z1789⟩⟩,⟨⟨Z300,(R u34 (R u18 Z2557 18) 34),(R Z3996 u43 43),Z300⟩,⟨Z924,(R (R Z2960 u123 123) u125 125),Z4108,Z924⟩,⟨Z1439,Z3328,Z1439,Z1439⟩,⟨(R u98 Z1943 98),Z3883,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2664,Z4034,(R u65 Z443 65)⟩,⟨Z1064,(R u63 Z3031 63),Z4126,Z1064⟩,⟨Z1519,Z3575,Z1519,Z1519⟩,⟨(R u34 Z2125 34),Z3922,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z622,Z2755,(R Z4054 u43 43),Z622⟩,⟨Z1217,(R u63 Z3135 63),Z4146,Z1217⟩,⟨Z1659,Z3733,Z1659,Z1659⟩,⟨Z2294,Z3956,Z2294,Z2294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u127 (R u111 Z2424 111) 127),Z3978,(R (R u65 Z34 65) u66 66)⟩,⟨(R u16 Z792 16),Z2883,Z4092,(R u16 Z792 16)⟩,⟨Z1367,(R u63 (R Z3247 u47 47) 63),Z1367,Z1367⟩,⟨(R u98 Z1828 98),Z3833,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z319,(R u98 (R u82 Z2586 82) 98),Z4003,Z319⟩,⟨Z936,Z2966,Z4112,Z936⟩,⟨Z1471,Z3339,Z1471,Z1471⟩,⟨(R Z1984 u47 47),Z3895,(R Z1984 u47 47),(R Z1984 u47 47)⟩⟩,⟨⟨Z512,Z2679,Z4040,Z512⟩,⟨(R u18 Z1087 18),Z3091,Z4130,(R u18 Z1087 18)⟩,⟨(R u63 Z1563 63),Z3593,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u98 Z2158 98),Z3940,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨Z634,Z2768,Z4058,Z634⟩,⟨Z1236,(R u63 Z3139 63),Z4152,Z1236⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3756,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u111 Z2313 111),Z3960,(R u111 Z2313 111),(R u111 Z2313 111)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u111 Z2430 111),Z3984,(R u65 Z118 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2906 u119 119) u128 128),Z4099,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3269 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1866,Z3861,Z1866,Z1866⟩⟩,⟨⟨Z340,Z2616,Z4010,Z340⟩,⟨(R u18 Z983 18),(R Z3013 u90 90),(R Z4117 u43 43),(R u18 Z983 18)⟩,⟨Z1481,Z3495,Z1481,Z1481⟩,⟨Z2047,Z3901,Z2047,Z2047⟩⟩,⟨⟨Z543,Z2721,Z4044,Z543⟩,⟨Z1154,(R (R Z3118 u123 123) u128 128),Z4135,Z1154⟩,⟨(R u63 Z1571 63),Z3613,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2223,Z3945,Z2223,Z2223⟩⟩,⟨⟨Z658,(R u63 Z2808 63),Z4062,Z658⟩,⟨Z1254,Z3199,Z4156,Z1254⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3787,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2333,Z3964,Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2499,Z3991,(R u65 Z130 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2912,Z4104,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1403,Z3317,Z1403,Z1403⟩,⟨Z1892,Z3875,Z1892,Z1892⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2646 u119 119) u123 123),Z4018,(R u1 Z423 1)⟩,⟨Z1038,(R u63 Z3019 63),(R Z4121 u43 43),Z1038⟩,⟨(R (R Z1499 u95 95) u125 125),Z3540,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2083,Z3909,Z2083,Z2083⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z2747 u119 119) u125 125),Z4048,(R Z616 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z3125 63),Z4139,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3641,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2259,Z3951,Z2259,Z2259⟩⟩,⟨⟨(R Z750 u47 47),(R u63 Z2820 63),Z4072,(R Z750 u47 47)⟩,⟨(R Z1285 u90 90),(R (R Z3225 u125 125) u128 128),Z4160,(R Z1285 u90 90)⟩,⟨(R u98 Z1742 98),Z3803,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨Z2345,Z3969,Z2345,Z2345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u111 Z2418 111) 127),Z3975,(R u65 Z26 65)⟩,⟨(R u16 Z786 16),Z2859,Z4088,(R u16 Z786 16)⟩,⟨Z1363,(R u63 Z3240 63),Z4165,Z1363⟩,⟨Z1794,Z3829,Z1794,Z1794⟩⟩,⟨⟨Z308,(R u34 (R u18 Z2560 18) 34),Z3998,Z308⟩,⟨Z926,(R (R Z2961 u123 123) u125 125),Z4109,Z926⟩,⟨Z1447,Z3333,Z1447,Z1447⟩,⟨Z1958,Z3884,Z1958,Z1958⟩⟩,⟨⟨(R u65 Z449 65),Z2665,Z4036,(R u65 Z449 65)⟩,⟨Z1069,(R u63 Z3036 63),Z4127,Z1069⟩,⟨Z1529,Z3577,Z1529,Z1529⟩,⟨(R u98 Z2145 98),Z3927,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z628,Z2761,Z4055,Z628⟩,⟨Z1228,(R u63 Z3136 63),Z4148,Z1228⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3735,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R Z2297 u47 47),Z3957,(R Z2297 u47 47),(R Z2297 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R u111 Z2425 111) 127),Z3979,(R u1 Z101 1)⟩,⟨(R u16 Z795 16),Z2884,Z4094,(R u16 Z795 16)⟩,⟨Z1369,(R u63 Z3265 63),Z1369,Z1369⟩,⟨(R u98 Z1837 98),Z3835,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z320,(R u98 (R u82 Z2587 82) 98),Z4004,Z320⟩,⟨Z961,Z2972,Z4113,Z961⟩,⟨Z1473,Z3341,Z1473,Z1473⟩,⟨Z2011,Z3896,Z2011,Z2011⟩⟩,⟨⟨Z520,(R Z2696 u84 84),Z4041,Z520⟩,⟨Z1129,Z3092,Z4131,Z1129⟩,⟨(R u63 Z1566 63),Z3594,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u98 Z2160 98),Z3942,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z647,Z2781,Z4059,Z647⟩,⟨Z1239,(R u63 Z3140 63),Z4153,Z1239⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3758,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u111 Z2315 111),Z3961,(R u111 Z2315 111),(R u111 Z2315 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2435,Z3985,(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2907 u119 119) u128 128),Z4100,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3270 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1867,Z3866,Z1867,Z1867⟩⟩,⟨⟨Z343,Z2620,Z4012,Z343⟩,⟨(R u18 Z985 18),(R Z3015 u90 90),(R Z4118 u43 43),(R u18 Z985 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3496,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2059,Z3902,Z2059,Z2059⟩⟩,⟨⟨Z544,Z2722,Z4045,Z544⟩,⟨Z1155,(R (R Z3119 u123 123) u128 128),Z4136,Z1155⟩,⟨(R u63 Z1572 63),Z3620,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2235,Z3948,Z2235,Z2235⟩⟩,⟨⟨Z666,(R u63 Z2811 63),Z4063,Z666⟩,⟨Z1273,Z3200,Z4157,Z1273⟩,⟨(R u98 Z1735 98),Z3789,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2339,Z3965,Z2339,Z2339⟩⟩⟩,⟨⟨⟨Z185,Z2537,Z3992,Z185⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2934,Z4105,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1426,Z3318,Z1426,Z1426⟩,⟨Z1900,Z3880,Z1900,Z1900⟩⟩,⟨⟨(R u1 Z424 1),Z2647,Z4025,(R u1 Z424 1)⟩,⟨Z1039,(R u63 Z3023 63),(R Z4122 u43 43),Z1039⟩,⟨Z1500,Z3542,Z1500,Z1500⟩,⟨(R Z2088 u43 43),Z3911,(R Z2088 u43 43),(R Z2088 u43 43)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z2748 u119 119) u125 125),Z4049,(R Z617 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z3126 63),Z4140,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3684,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2269,Z3952,Z2269,Z2269⟩⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R u63 Z2821 63),Z4079,(R (R Z771 u80 80) u95 95)⟩,⟨(R u18 Z1290 18),(R (R Z3227 u125 125) u128 128),Z4161,(R u18 Z1290 18)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3806,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨Z2374,(R Z3970 u43 43),Z2374,Z2374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R u111 Z2420 111) 127),Z3976,(R u65 Z29 65)⟩,⟨(R u16 Z787 16),Z2880,Z4089,(R u16 Z787 16)⟩,⟨Z1364,(R u63 Z3243 63),Z4166,Z1364⟩,⟨(R u34 Z1802 34),Z3830,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z310,(R u98 (R u82 Z2577 82) 98),Z4000,Z310⟩,⟨Z934,(R (R Z2964 u123 123) u125 125),Z4110,Z934⟩,⟨Z1455,Z3335,Z1455,Z1455⟩,⟨(R Z1982 u47 47),Z3885,(R Z1982 u47 47),(R Z1982 u47 47)⟩⟩,⟨⟨(R u65 Z452 65),Z2673,Z4038,(R u65 Z452 65)⟩,⟨(R Z1070 u86 86),Z3071,Z4128,(R Z1070 u86 86)⟩,⟨Z1530,Z3579,Z1530,Z1530⟩,⟨(R u98 Z2151 98),Z3931,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z630,Z2762,Z4056,Z630⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z3137 63),Z4149,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3739,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R Z2299 u47 47),Z3958,(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 (R u111 Z2427 111) 127),Z3980,(R u1 Z103 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2897,Z4096,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3266 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3837,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z328,Z2594,Z4006,Z328⟩,⟨(R Z964 u84 84),Z2992,(R Z4114 u43 43),(R Z964 u84 84)⟩,⟨Z1478,Z3462,Z1478,Z1478⟩,⟨Z2019,Z3897,Z2019,Z2019⟩⟩,⟨⟨Z539,(R Z2697 u84 84),Z4042,Z539⟩,⟨Z1151,Z3093,Z4132,Z1151⟩,⟨(R u63 Z1568 63),Z3595,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u111 Z2197 111),Z3943,(R u111 Z2197 111),(R u111 Z2197 111)⟩⟩,⟨⟨Z652,(R Z2804 u86 86),Z4060,Z652⟩,⟨Z1248,Z3188,Z4154,Z1248⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3763,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2329,Z3962,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2456 u47 47),Z3986,(R u65 Z127 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2909 u119 119) u128 128),Z4102,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1394,(R u63 Z3272 63),Z1394,Z1394⟩,⟨Z1868,Z3873,Z1868,Z1868⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2641 u119 119) u123 123),Z4014,(R Z404 u80 80)⟩,⟨Z1023,(R Z3016 u90 90),(R Z4119 u43 43),Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),Z3538,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2064,Z3905,Z2064,Z2064⟩⟩,⟨⟨Z546,Z2724,Z4046,Z546⟩,⟨Z1156,(R (R Z3120 u123 123) u128 128),Z4137,Z1156⟩,⟨(R u63 Z1573 63),Z3632,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2240,Z3949,Z2240,Z2240⟩⟩,⟨⟨Z724,(R u63 Z2814 63),Z4064,Z724⟩,⟨Z1274,Z3201,Z4158,Z1274⟩,⟨(R u98 Z1737 98),Z3791,(R u98 Z1737 98),(R u98 Z1737 98)⟩,⟨Z2341,Z3967,Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2539,Z3993,(R u65 Z237 65)⟩,⟨Z917,Z2938,Z4106,Z917⟩,⟨Z1427,Z3325,Z1427,Z1427⟩,⟨(R u34 Z1911 34),Z3881,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u65 Z434 65),Z2652,Z4027,(R u65 Z434 65)⟩,⟨Z1043,(R u63 Z3025 63),(R Z4123 u43 43),Z1043⟩,⟨Z1507,Z3543,Z1507,Z1507⟩,⟨Z2102,Z3919,Z2102,Z2102⟩⟩,⟨⟨Z618,(R (R Z2752 u119 119) u125 125),Z4052,Z618⟩,⟨Z1182,(R u63 Z3127 63),Z4142,Z1182⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3686,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2271,Z3954,Z2271,Z2271⟩⟩,⟨⟨(R u16 Z781 16),(R u63 Z2823 63),Z4080,(R u16 Z781 16)⟩,⟨(R u18 Z1299 18),(R u63 Z3232 63),Z4162,(R u18 Z1299 18)⟩,⟨Z1746,Z3809,Z1746,Z1746⟩,⟨Z2375,Z3971,Z2375,Z2375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u127 (R u111 Z2422 111) 127),Z3977,(R u65 Z31 65)⟩,⟨(R u16 Z790 16),Z2881,Z4090,(R u16 Z790 16)⟩,⟨Z1366,(R u63 Z3245 63),Z4167,Z1366⟩,⟨(R u98 Z1827 98),Z3832,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z316,(R u98 (R u82 Z2583 82) 98),Z4002,Z316⟩,⟨Z935,Z2965,Z4111,Z935⟩,⟨Z1469,Z3337,Z1469,Z1469⟩,⟨(R Z1983 u47 47),Z3886,(R Z1983 u47 47),(R Z1983 u47 47)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2678,(R Z4039 u43 43),(R (R Z510 u66 66) u90 90)⟩,⟨(R Z1072 u86 86),Z3086,Z4129,(R Z1072 u86 86)⟩,⟨Z1542,Z3591,Z1542,Z1542⟩,⟨(R u98 Z2157 98),Z3933,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z632,Z2767,Z4057,Z632⟩,⟨Z1235,(R u63 Z3138 63),Z4150,Z1235⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3741,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R Z2300 u47 47),Z3959,(R Z2300 u47 47),(R Z2300 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R u111 Z2428 111) 127),Z3982,(R u65 Z117 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2898,Z4098,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3267 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1854,Z3858,Z1854,Z1854⟩⟩,⟨⟨Z334,Z2598,Z4008,Z334⟩,⟨(R u18 Z981 18),Z2997,(R Z4115 u43 43),(R u18 Z981 18)⟩,⟨Z1479,Z3488,Z1479,Z1479⟩,⟨Z2020,Z3899,Z2020,Z2020⟩⟩,⟨⟨Z541,(R Z2699 u84 84),Z4043,Z541⟩,⟨Z1153,Z3094,Z4134,Z1153⟩,⟨(R u63 Z1569 63),Z3596,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u111 Z2201 111),Z3944,(R u111 Z2201 111),(R u111 Z2201 111)⟩⟩,⟨⟨Z656,(R Z2805 u86 86),Z4061,Z656⟩,⟨Z1251,Z3198,Z4155,Z1251⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3786,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2332,Z3963,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2488,Z3988,(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2910 u119 119) u128 128),(R Z4103 u43 43),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1398,(R u63 Z3274 63),Z1398,Z1398⟩,⟨Z1881,Z3874,Z1881,Z1881⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2642 u119 119) u123 123),Z4016,(R u1 Z421 1)⟩,⟨Z1027,(R Z3017 u90 90),(R Z4120 u43 43),Z1027⟩,⟨(R (R Z1497 u95 95) u125 125),Z3539,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2070,Z3906,Z2070,Z2070⟩⟩,⟨⟨(R Z612 u80 80),Z2726,Z4047,(R Z612 u80 80)⟩,⟨Z1158,(R (R Z3122 u123 123) u128 128),Z4138,Z1158⟩,⟨Z1643,Z3639,Z1643,Z1643⟩,⟨Z2242,(R Z3950 u43 43),Z2242,Z2242⟩⟩,⟨⟨Z735,(R u63 Z2817 63),Z4066,Z735⟩,⟨(R Z1282 u90 90),(R (R Z3224 u125 125) u128 128),Z4159,(R Z1282 u90 90)⟩,⟨(R u98 Z1740 98),Z3799,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2343,Z3968,Z2343,Z2343⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2541,Z3994,(R u65 Z239 65)⟩,⟨Z922,(R (R Z2959 u123 123) u125 125),Z4107,Z922⟩,⟨Z1430,Z3327,Z1430,Z1430⟩,⟨(R u98 Z1937 98),Z3882,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z440 65),Z2656,Z4032,(R u65 Z440 65)⟩,⟨Z1063,(R u63 Z3029 63),Z4124,Z1063⟩,⟨Z1509,Z3574,Z1509,Z1509⟩,⟨Z2112,Z3921,Z2112,Z2112⟩⟩,⟨⟨Z621,Z2753,Z4053,Z621⟩,⟨Z1216,(R u63 Z3128 63),Z4144,Z1216⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3706,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2276,Z3955,Z2276,Z2276⟩⟩,⟨⟨(R u16 Z782 16),(R u63 Z2824 63),Z4084,(R u16 Z782 16)⟩,⟨Z1341,(R u63 Z3236 63),Z4163,Z1341⟩,⟨Z1765,Z3826,Z1765,Z1765⟩,⟨Z2377,Z3972,Z2377,Z2377⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
