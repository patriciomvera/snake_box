import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2084311 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66526963769431) (lf 136355146301546) (lf 141838208024582)) (node (lf 121506840682651) (lf 15571108038) (lf 121506840682651) (lf 121506840682651)) (node (lf 2007189) (lf 114852675792889672658288700) (lf 2007189) (lf 2007189)) (node (lf 14564270279) (lf 3416479) (lf 14564270279) (lf 14564270279))) (node (node (lf 11476787339) (lf 9150593986187708924056) (lf 11476787339) (lf 11476787339)) (node (lf 1008894837687255184) (lf 1941613) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 136901614297241) (lf 3187075) (lf 136901614297241) (lf 136901614297241)) (node (lf 14027432139) (lf 102264782405656) (lf 14027432139) (lf 14027432139))) (node (node (lf 14161191059) (lf 139103053766869) (lf 14161191059) (lf 14161191059)) (node (lf 128655344099466) (lf 16376414418) (lf 128655344099466) (lf 128655344099466)) (node (lf 12685107357) (lf 3522875) (lf 12685107357) (lf 12685107357)) (node (lf 14027448521) (lf 1753174) (lf 14027448521) (lf 14027448521))) (node (node (lf 88520954929301) (lf 1794263) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 113643749955258445950943320) (lf 12550856883) (lf 12550856883)) (node (lf 12349472928) (lf 3375457) (lf 12349472928) (lf 12349472928)) (node (lf 5973385299) (lf 136351925076026) (lf 5973385299) (lf 5973385299)))) (node (node (node (lf 9799024774) (lf 66526963769369) (lf 9799024774) (lf 9799024774)) (node (lf 8117414155484147122316) (lf 1908841) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 828762948696850582) (lf 139104597278908) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15638143177) (lf 3473791) (lf 15638143177) (lf 15638143177))) (node (node (lf 13624500363) (lf 12765696388745191309338) (lf 13624500363) (lf 13624500363)) (node (lf 11745419399) (lf 16980484301) (lf 11745419399) (lf 11745419399)) (node (lf 16711622809) (lf 3383707) (lf 16711622809) (lf 16711622809)) (node (lf 14832771277) (lf 123155503644696) (lf 14832771277) (lf 14832771277))) (node (node (lf 14161240211) (lf 139103322218701) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169870) (lf 2007157) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2072765) (lf 3457359) (lf 2072765) (lf 2072765)) (node (lf 14027399313) (lf 2031736) (lf 14027399313) (lf 14027399313))) (node (node (lf 7969822186296669536392) (lf 1843297) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466515) (lf 136905574121688) (lf 1466515) (lf 1466515)) (node (lf 1745101) (lf 3514795) (lf 1745101) (lf 1745101)) (node (lf 14295916693) (lf 128656685744206) (lf 14295916693) (lf 14295916693)))) (node (node (node (lf 13355835527) (lf 136903762043081) (lf 13355835527) (lf 13355835527)) (node (lf 53328528744465) (lf 109412288176133265261609034) (lf 53328528744465) (lf 53328528744465)) (node (lf 1515577) (lf 974959) (lf 1515577) (lf 1515577)) (node (lf 58829979639883) (lf 1179664) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 43433863553039) (lf 121510733439131) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827831894059) (lf 7449731119) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842)) (node (lf 61028197556295) (lf 119857237147676) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 47832447000599) (lf 139103053652125) (lf 47832447000599) (lf 47832447000599)) (node (lf 96768768688294) (lf 16980549845) (lf 96768768688294) (lf 96768768688294)) (node (lf 4228309039) (lf 3424599) (lf 4228309039) (lf 4228309039)) (node (lf 1522263958689046546) (lf 113261912113206) (lf 1522263958689046546) (lf 1522263958689046546))) (node (node (lf 102814874558611) (lf 12987084341976047943712) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 8389615723) (lf 1515699) (lf 1515699)) (node (lf 13893181639) (lf 3482023) (lf 13893181639) (lf 13893181639)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)))) (node (node (node (lf 5033517067) (lf 136903762026649) (lf 5033517067) (lf 5033517067)) (node (lf 15100813469) (lf 129758144512202) (lf 15100813469) (lf 15100813469)) (node (lf 12416639129) (lf 8658067577) (lf 12416639129) (lf 12416639129)) (node (lf 129207314768011) (lf 136349106503696) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 82209907429036952849072136) (lf 68725987057755) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 129205167022219) (lf 15839592624) (lf 129205167022219) (lf 129205167022219)) (node (lf 68723570745373) (lf 3522863) (lf 68723570745373) (lf 68723570745373)) (node (lf 1712209) (lf 1425454) (lf 1712209) (lf 1712209))) (node (node (lf 118209782161559) (lf 9298167940976811278492) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702673) (lf 8121147479) (lf 11879702673) (lf 11879702673)) (node (lf 12416589985) (lf 3391835) (lf 12416589985) (lf 12416589985)) (node (lf 14430134419) (lf 113262180548666) (lf 14430134419) (lf 14430134419))) (node (node (lf 981886983818403986) (lf 1859683) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548473) (lf 8255266875) (lf 1548473) (lf 1548473)) (node (lf 13893165191) (lf 3506553) (lf 13893165191) (lf 13893165191)) (node (lf 14564384979) (lf 136354072559706) (lf 14564384979) (lf 14564384979))))) (node (node (node (node (lf 1138823) (lf 53332287348761) (lf 138554169589866) (lf 1138823)) (node (lf 121508719763613) (lf 15571108006) (lf 121508719763613) (lf 121508719763613)) (node (lf 1098981675520901268) (lf 114852675792889672121417788) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15638012103) (lf 3359103) (lf 15638012103) (lf 15638012103))) (node (node (lf 13624270987) (lf 1794139) (lf 13624270987) (lf 13624270987)) (node (lf 19596148776) (lf 68726792478797) (lf 19596148776) (lf 19596148776)) (node (lf 1515673) (lf 3482023) (lf 1515673) (lf 1515673)) (node (lf 14832738507) (lf 113259898847256) (lf 14832738507) (lf 14832738507))) (node (node (lf 10403111059) (lf 139103053766861) (lf 10403111059) (lf 10403111059)) (node (lf 3020251149) (lf 16376414386) (lf 3020251149) (lf 3020251149)) (node (lf 16980091067) (lf 3547567) (lf 16980091067) (lf 16980091067)) (node (lf 14027448465) (lf 1785946) (lf 14027448465) (lf 14027448465))) (node (node (lf 119307817394327) (lf 1794255) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388627) (lf 113643749955258445950812216) (lf 12282388627) (lf 12282388627)) (node (lf 178126521466952) (lf 3408225) (lf 178126521466952) (lf 178126521466952)) (node (lf 14564368595) (lf 138550948364346) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 1543626759) (lf 136903762043093) (lf 1543626759) (lf 1543626759)) (node (lf 1318945) (lf 2040041) (lf 1318945) (lf 1318945)) (node (lf 101167352135846) (lf 139104060407996) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564270217) (lf 3506559) (lf 14564270217) (lf 14564270217))) (node (node (lf 7453250302387237781643) (lf 12765696388194831515674) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067236438150) (lf 138554371817676) (lf 100067236438150) (lf 100067236438150)) (node (lf 1531963) (lf 3293453) (lf 1531963) (lf 1531963)) (node (lf 15906513101) (lf 136349643374616) (lf 15906513101) (lf 15906513101))) (node (node (lf 14161436819) (lf 123709890863261) (lf 14161436819) (lf 14161436819)) (node (lf 91277957943850287122137102) (lf 16980582645) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16980091037) (lf 3490127) (lf 16980091037) (lf 16980091037)) (node (lf 15101206673) (lf 2064508) (lf 15101206673) (lf 15101206673))) (node (node (lf 50029725442059) (lf 12987084341976316444752) (lf 50029725442059) (lf 50029725442059)) (node (lf 102816619585683) (lf 136905574121656) (lf 102816619585683) (lf 102816619585683)) (node (lf 14228750536) (lf 3539297) (lf 14228750536) (lf 14228750536)) (node (lf 14832836821) (lf 136353267253326) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 11208417415) (lf 119311441666201) (lf 11208417415) (lf 11208417415)) (node (lf 10805813401) (lf 109412288176133265261412394) (lf 10805813401) (lf 10805813401)) (node (lf 66524279136281) (lf 974911) (lf 66524279136281) (lf 66524279136281)) (node (lf 129206509478091) (lf 102264245534736) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 927837190414786698) (lf 14698569883) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 102816082649227) (lf 15906709681) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366643761306) (lf 3309861) (lf 103366643761306) (lf 103366643761306)) (node (lf 12322920481182758551566) (lf 123155772080156) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 100615582834835) (lf 9298167940976811344076) (lf 100615582834835) (lf 100615582834835)) (node (lf 96768768688270) (lf 2072821) (lf 96768768688270) (lf 96768768688270)) (node (lf 12685090993) (lf 3490135) (lf 12685090993) (lf 12685090993)) (node (lf 14430150867) (lf 117659958689846) (lf 14430150867) (lf 14430150867))) (node (node (lf 102814874558603) (lf 15101305049) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548467) (lf 8389615707) (lf 1548467) (lf 1548467)) (node (lf 14430052551) (lf 3375481) (lf 14430052551) (lf 14430052551)) (node (lf 12618104419557713788998) (lf 138552827412566) (lf 12618104419557713788998) (lf 12618104419557713788998)))) (node (node (node (lf 11476770955) (lf 136904298930329) (lf 11476770955) (lf 11476770955)) (node (lf 10805780625) (lf 129758144512170) (lf 10805780625) (lf 10805780625)) (node (lf 16711622839) (lf 8658067553) (lf 16711622839) (lf 16711622839)) (node (lf 1053962173398221003) (lf 138548129792016) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 7674638247921714299016) (lf 53332555816989) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102266259726474) (lf 15839396016) (lf 102266259726474) (lf 102266259726474)) (node (lf 1548475) (lf 3359031) (lf 1548475) (lf 1548475)) (node (lf 53331750412365) (lf 1490998) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 118209782145171) (lf 1843419) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450159) (lf 8121147447) (lf 1450159) (lf 1450159)) (node (lf 12617973936) (lf 3440987) (lf 12617973936) (lf 12617973936)) (node (lf 14698569875) (lf 119859250413626) (lf 14698569875) (lf 14698569875))) (node (node (lf 981886983818403978) (lf 1925347) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2007225) (lf 8255135803) (lf 2007225) (lf 2007225)) (node (lf 14430036103) (lf 3187075) (lf 14430036103) (lf 14430036103)) (node (lf 14430134423) (lf 138553095848026) (lf 14430134423) (lf 14430134423))))) (node (node (node (node (lf 1204359) (lf 66526426882073) (lf 138555109113976) (lf 1204359)) (node (lf 8117288054694580748428) (lf 15570878630) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 93696104730989123407855638) (lf 139104597410012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13490512009) (lf 3383707) (lf 13490512009) (lf 13490512009))) (node (node (lf 11476885643) (lf 12765696388745191374922) (lf 11476885643) (lf 11476885643)) (node (lf 1368103) (lf 16980484331) (lf 1368103) (lf 1368103)) (node (lf 2039993) (lf 3514795) (lf 2039993) (lf 2039993)) (node (lf 15906480331) (lf 117657945423896) (lf 15906480331) (lf 15906480331))) (node (node (lf 14161207443) (lf 139103322218709) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 16376283314) (lf 1433647) (lf 1433647)) (node (lf 139100906021021) (lf 3178821) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101206733) (lf 1835104) (lf 15101206733) (lf 15101206733))) (node (node (lf 6789122479188201341064) (lf 1761487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499315) (lf 113643749955258445145505848) (lf 1499315) (lf 1499315)) (node (lf 1679561) (lf 3440993) (lf 1679561) (lf 1679561)) (node (lf 14832804051) (lf 117661569302606) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 11208302727) (lf 119311441764505) (lf 11208302727) (lf 11208302727)) (node (lf 53328528777241) (lf 1908937) (lf 53328528777241) (lf 53328528777241)) (node (lf 101167352135830) (lf 1056831) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638012041) (lf 3539327) (lf 15638012041) (lf 15638012041))) (node (node (lf 9887797121271134789642) (lf 14832853203) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 2751782921) (lf 7449960527) (lf 2751782921) (lf 2751782921)) (node (lf 94905178124558541550665754) (lf 3522833) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906611405) (lf 138548666662936) (lf 15906611405) (lf 15906611405))) (node (node (lf 1220629) (lf 139103322218653) (lf 1220629) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 16712114389) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 4228341815) (lf 3162451) (lf 4228341815) (lf 4228341815)) (node (lf 1728595) (lf 128654538260526) (lf 1728595) (lf 1728595))) (node (node (lf 50031738724379) (lf 12987084341976316444704) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 136905573990584) (lf 12550856883) (lf 12550856883)) (node (lf 1630279) (lf 3359083) (lf 1630279) (lf 1630279)) (node (lf 16443449557) (lf 138552290541646) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 13356032135) (lf 136903762043033) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938201) (lf 109412288176132714901618730) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524279021593) (lf 909375) (lf 66524279021593) (lf 66524279021593)) (node (lf 129207314784459) (lf 117657408552976) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 927837190414786694) (lf 120410684874907) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 129205167055019) (lf 15906513073) (lf 129205167055019) (lf 129205167055019)) (node (lf 1548349) (lf 3408175) (lf 1548349) (lf 1548349)) (node (lf 12322920481182758518798) (lf 136349911810076) (lf 12322920481182758518798) (lf 12322920481182758518798))) (node (node (lf 100615582834823) (lf 8265136760400524181660) (lf 100615582834823) (lf 100615582834823)) (node (lf 96768768655502) (lf 2007253) (lf 96768768655502) (lf 96768768655502)) (node (lf 12685090977) (lf 3539287) (lf 12685090977) (lf 12685090977)) (node (lf 14698586323) (lf 128655075131446) (lf 14698586323) (lf 14698586323))) (node (node (lf 120409073885339) (lf 15101304993) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466517) (lf 8389615675) (lf 1466517) (lf 1466517)) (node (lf 13490512007) (lf 3424633) (lf 13490512007) (lf 13490512007)) (node (lf 12618104419557713788950) (lf 123159932829786) (lf 12618104419557713788950) (lf 12618104419557713788950)))) (node (node (node (lf 13624254603) (lf 136903761928345) (lf 13624254603) (lf 13624254603)) (node (lf 15100813465) (lf 129758144315562) (lf 15100813465) (lf 15100813465)) (node (lf 12416639129) (lf 8658034785) (lf 12416639129) (lf 12416639129)) (node (lf 981897982156300426) (lf 85772107743256) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 5570256915) (lf 68725718605853) (lf 5570256915) (lf 5570256915)) (node (lf 128655344124075) (lf 15570960560) (lf 128655344124075) (lf 128655344124075)) (node (lf 12685107357) (lf 3522871) (lf 12685107357) (lf 12685107357)) (node (lf 53331750412361) (lf 1523770) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 118209782145159) (lf 1843415) (lf 118209782145159) (lf 118209782145159)) (node (lf 1450129) (lf 7986667575) (lf 1450129) (lf 1450129)) (node (lf 12617973920) (lf 3490139) (lf 12617973920) (lf 12617973920)) (node (lf 981902380739747986) (lf 123157785346106) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 1286173) (lf 15638225063) (lf 1286173) (lf 1286173)) (node (lf 1548437) (lf 2072701) (lf 1548437) (lf 1548437)) (node (lf 963883583378350214) (lf 3375485) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 972895731106496662) (lf 136354475212896) (lf 972895731106496662) (lf 972895731106496662))))) (node (node (node (node (lf 1204363) (lf 66526963769417) (lf 1204363) (lf 1204363)) (node (lf 8117414157133615939732) (lf 15168225446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407757334) (lf 139104597409980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564335817) (lf 3408255) (lf 14564335817) (lf 14564335817))) (node (node (lf 13624369291) (lf 12765696388745191374874) (lf 13624369291) (lf 13624369291)) (node (lf 12282355879) (lf 15906726093) (lf 12282355879) (lf 12282355879)) (node (lf 16711622809) (lf 3547567) (lf 16711622809) (lf 16711622809)) (node (lf 13758980237) (lf 119856968712216) (lf 13758980237) (lf 13758980237))) (node (node (lf 12013756563) (lf 123709890928797) (lf 12013756563) (lf 12013756563)) (node (lf 91277957943850287122169894) (lf 15168323762) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1548445) (lf 3359055) (lf 1548445) (lf 1548445)) (node (lf 15101206729) (lf 1917034) (lf 15101206729) (lf 15101206729))) (node (node (lf 7969822190145161576596) (lf 123159933796558) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532083) (lf 136905641238745) (lf 1532083) (lf 1532083)) (node (lf 1745097) (lf 3490145) (lf 1745097) (lf 1745097)) (node (lf 16443416787) (lf 119860592590926) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 11208351879) (lf 123709622509721) (lf 11208351879) (lf 11208351879)) (node (lf 53328528777233) (lf 16712016073) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352037526) (lf 1007679) (lf 101167352037526) (lf 101167352037526)) (node (lf 1663051) (lf 83572547584016) (lf 1663051) (lf 1663051))) (node (node (lf 112160656195725) (lf 14832853147) (lf 112160656195725) (lf 112160656195725)) (node (lf 1400875) (lf 7449960495) (lf 1400875) (lf 1400875)) (node (lf 103366643826858) (lf 3391773) (lf 103366643826858) (lf 103366643826858)) (node (lf 1695823) (lf 1277980) (lf 1695823) (lf 1695823))) (node (node (lf 1237015) (lf 139103053717661) (lf 1237015) (lf 1237015)) (node (lf 97318524510375) (lf 2040053) (lf 97318524510375) (lf 97318524510375)) (node (lf 4228341807) (lf 3359063) (lf 4228341807) (lf 4228341807)) (node (lf 50033618214931) (lf 102266795671606) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 50031738707987) (lf 12987084341976316379168) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 136904768684216) (lf 12550824083) (lf 12550824083)) (node (lf 47834057990151) (lf 3391851) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443482325) (lf 123159664394326) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 109960827576454) (lf 136904298930389) (lf 109960827576454) (lf 109960827576454)) (node (lf 10805813393) (lf 130307900137643) (lf 10805813393) (lf 10805813393)) (node (lf 1515703) (lf 14093889000144529899582) (lf 1515703) (lf 1515703)) (node (lf 129206509461643) (lf 119856431841296) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 82209907429036952849072140) (lf 1810525) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 129204361715851) (lf 15839592656) (lf 129204361715851) (lf 129204361715851)) (node (lf 68723570860061) (lf 3457327) (lf 68723570860061) (lf 68723570860061)) (node (lf 12322920480632667160590) (lf 138548935098396) (lf 12322920480632667160590) (lf 12322920480632667160590))) (node (node (lf 118207768879239) (lf 9298167940976811344028) (lf 118207768879239) (lf 118207768879239)) (node (lf 1450033) (lf 16980582645) (lf 1450033) (lf 1450033)) (node (lf 12685025441) (lf 3359067) (lf 12685025441) (lf 12685025441)) (node (lf 14295916691) (lf 136351656640566) (lf 14295916691) (lf 14295916691))) (node (node (lf 981870491076804746) (lf 15101206689) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 2007219) (lf 8255266907) (lf 2007219) (lf 2007219)) (node (lf 14430101703) (lf 3449251) (lf 14430101703) (lf 14430101703)) (node (lf 12618104419557713690646) (lf 128657491050586) (lf 12618104419557713690646) (lf 12618104419557713690646)))) (node (node (node (lf 10403045515) (lf 8265118743802991411352) (lf 10403045515) (lf 10403045515)) (node (lf 15100813457) (lf 129207784521898) (lf 15100813457) (lf 15100813457)) (node (lf 16711622839) (lf 3162371) (lf 16711622839) (lf 16711622839)) (node (lf 5167996941) (lf 1245208) (lf 5167996941) (lf 5167996941))) (node (node (lf 10403094675) (lf 68725987057693) (lf 10403094675) (lf 10403094675)) (node (lf 128654538793098) (lf 16443531443) (lf 128654538793098) (lf 128654538793098)) (node (lf 16980091067) (lf 3391803) (lf 16980091067) (lf 16980091067)) (node (lf 53331750412305) (lf 1687630) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 963853893275631750) (lf 1843407) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466419) (lf 2039929) (lf 1466419) (lf 1466419)) (node (lf 12617908384) (lf 3318163) (lf 12617908384) (lf 12617908384)) (node (lf 1744981) (lf 128655343566906) (lf 1744981) (lf 1744981))) (node (node (lf 85837127663781805736280084) (lf 15637995687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2007229) (lf 114852675792889672658419804) (lf 2007229) (lf 2007229)) (node (lf 14027399367) (lf 3391869) (lf 14027399367) (lf 14027399367)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753))))))
set_option maxRecDepth 65536 in
private def p2084311 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd2203c18702d5 0x9ec140440986ee 0x84e109816a8817 0xdd61ba837706c9) (w 0xca61948383062d 0xe0a206c38506e5 0xc5c1b08383870a 0xdca208c271081f)) (q (w 0x103419d43838706 0xe2e1c583168677 0x10361dc80b50779 0x104e17b82f907b5) (w 0xf5e16c82dd07ad 0xf5c1f882db07a5 0x105605880c887a7 0x2220bc3b9077a))) (q (q (w 0xa9415b441981de 0xdfc1c083628837 0x25604a83c4883b 0xd2220fc36906cd) (w 0xda41a5434986e2 0x5360a683bc8697 0xf8a1abc38506ad 0xcfa210c3db05e6)) (q (w 0xd5c1be433f8702 0x924122816a8847 0x8361068212848b 0x1e2109c323066d) (w 0xd4203cc07b000e 0xe141a7407b86ee 0xf42191c3730493 0xf021a7c3eb05b6)))) (q (q (q (w 0xe221a8c3bb05ba 0xcde18b833706e2 0x5aa19cc3270671 0xe041bf42438486) (w 0xdde10a82ec86e3 0xc96192836704dd 0xf041b3c2d90791 0x83c10d83d286ff)) (q (w 0xeec16d83c8841f 0xf4616782ec8437 0x4ba212c13f0261 0x56a213c131004a) (w 0xe141a3442981b6 0x9160e38244868f 0xf2a1acc38106b1 0x9141e5442b8632))) (q (q (w 0xc6c18c83fc848b 0xf1418e83c8885b 0xf7c17d83f6885f 0x53c1de44138826) (w 0xab41e344318772 0x3840974433877e 0x3ac08644358276 0x62415e405380a6)) (q (w 0x8f41fa40eb830e 0xdb21d9c3b307fe 0xdcc172436d870a 0x3c407c813086e7) (w 0x62e0c58016870b 0x6190831f0001 0xb9218fc0db0579 0xcd2190c1070676))))) (q (q (q (q (w 0xc9c1a0433b8702 0x84011829e864f 0xd06152829a8047 0x90a1fac2a50609) (w 0x52418442418482 0x10de1c0836e8487 0xd3219dc33b06dd 0xb921a2c34506f6)) (q (w 0x4fc184434d8512 0xdee0b8828086df 0x10e617480fb05dd 0x10ee0b080f902bd) (w 0xc120e3c1c702d5 0x5a412c443d83da 0x7bc160425784ae 0x10fe07682c684b3))) (q (q (w 0xe0e18b838305c5 0xe1a207c40f04d9 0x110618b822506b2 0xbb2221c31b0472) (w 0x6b4155444581f2 0x1126049815c888f 0xada0e2c1c5038d 0x3fc09741c7888e)) (q (w 0x3dc163444781ee 0xb54160444b8582 0xe1e1c38316889b 0x1122227c239081d) (w 0xbcc22744518296 0xd4e1b48352889f 0xe32229c0b90831 0xd0c19e4455864e)))) (q (q (q (w 0xc5c082838d067b 0x116609b812c88af 0x112a22dc09d02b9 0x2ec14f445d84f6) (w 0x1116222830888bf 0x1186141801502f9 0x5e414344638502 0xba614582e888cb)) (q (w 0x5f4233c0ab050d 0x63c14e44698006 0x540fe429d815e 0x58e1a2816288d7) (w 0xc5a1a2c36906b9 0xa40ce435d88aa 0x4b21b4c29b0532 0x4c085435d86ba))) (q (q (w 0x47c1764455821a 0x110e179844288db 0x28a20bc431082d 0xccc05143318662) (w 0xcce1c683168147 0xcba18bc389062d 0xd0c196432f8702 0xcae1af832a865b)) (q (w 0x7721a1c31b089d 0xd7e025800902f6 0xaea1c0c06d08b1 0x9405f4389835a) (w 0x113e098812f071b 0xc8e171832303e9 0xb1a12cc1e504b1 0xada0f3c2c303ce)))))) (q (q (q (q (q (w 0x108c11444598556 0x4dc11e806d0606 0x11be16682e88847 0x772238c04503b9) (w 0x48c0ae44738096 0x11de0e682c488eb 0x71a23cc14708e9 0x17400441c78516)) (q (w 0x85c237405b80b6 0x85e028832280bb 0x85a191c05103e9 0x68c14c42178226) (w 0x58c0e841a386d2 0x74616983f482c7 0x11021fac1910449 0x5aa220c2ad0322))) (q (q (w 0x10f2127c24f04a2 0xa34140443d83d6 0x3740af447b82e6 0x11fe06e82bc88fb) (w 0x5bc0fb800b036d 0x5be06e82ba8017 0xb020dbc27b0531 0x11d2240c2d103a6)) (q (w 0x65414c44838292 0x10741364485854e 0x60c141441d8602 0x9ec0d14487850e) (w 0xd36088834c8347 0x61e0c381890835 0x1162039c0730265 0x1c0ee4459851a)))) (q (q (q (w 0x59422c4489833a 0xf34146841a88b3 0x3740b043cd855a 0xc96192838a8837) (w 0xa0c14080150155 0xa6615382988917 0x82e108820b02d5 0x84610e821902d5)) (q (w 0x101a10cc28b0871 0x4c2203c1eb0352 0x5060a0848d81c2 0x2e402d80e10219) (w 0x6040c4840a80b7 0x124608f82ee891f 0xbaa249c2cb05d1 0xb2c24ac28b024a))) (q (q (w 0xb0423982c2892f 0xa3e147843888e7 0xc8a21cc2a702d5 0x64c14c43238406) (w 0xdd61ba826c8533 0x8a224cc16704a9 0x5aa24dc38b068a 0x61e1528187087a)) (q (w 0xbb21bdc28d06f5 0xa640b54127824e 0x12761458284887b 0x57220cc4190261) (w 0xb5c184449f8292 0x128e0a4815a8943 0xc1a252c2d30611 0xb9c15b44a785a6))))) (q (q (q (q (w 0x1072154c2a9060a 0x89a15bc23f011e 0x11400442e780da 0x9400443058026) (w 0x12a61048342883b 0x5aa255c27b053d 0xb02123c24b048e 0x9ec0f1c1ed03c6)) (q (w 0xa6c0d2819c83db 0x3bc098424b853e 0x12be0a3815c895b 0xb0a258c18902d5) (w 0x4ba259c0e7059e 0xeba023c133008e 0x294190408f811e 0xa0614082870512))) (q (q (w 0xa1a190c33b0525 0xbaa008c00f0022 0xa7a19dc0f10962 0xe420d2c29b034a) (w 0x12d61df84b18062 0xcea25bc1510775 0x78c0fc8473090a 0x6720f1c2c30582)) (q (w 0x3c4176433b88d2 0xeea0f1c2c303c6 0x11c004414d829a 0x34c068800f003e) (w 0x12dc1dc400f8266 0xaf40d582aa803f 0xdd417140478572 0x6ae13d82868267)))) (q (q (q (w 0xeda155c1e503b9 0xe7215cc2390476 0xe9a171c3b50412 0xaf21cec3f90412) (w 0x6fc13843a7838a 0xec411f83fa876b 0x36c00f43b18572 0xfe61648476876f)) (q (w 0xede1db813b02bd 0xb121d8c3b10765 0xaaa1d9c4ad0092 0x9409842318462) (w 0xaae07b80ff088e 0x8606a80210181 0x1162060c13f02b5 0x5aa223c167038a))) (q (q (w 0xf0c24280e703ce 0xbd417983c7077a 0xb4c1b7445985e2 0x7441e382f9077a) (w 0xb9a22cc4590796 0x70418f42e785f6 0xf1c15784330772 0x57c0e180a08383)) (q (w 0x10cc1dc80db057a 0xebc046840f055e 0x11a61e38269073e 0x2441c881c908fd) (w 0x11a412781c1081e 0x4c20e0c237073e 0xbdc1e180e7045e 0xecc03b422f878e))))))) (q (q (q (q (q (q (w 0x11a60978131004a 0xc7c05f447781ce 0xa940978131004a 0x10a400f431f860e) (w 0xf0a256c0e101e2 0x9041df84b78322 0xdb40e481c30526 0x9ac04083610142)) (q (w 0x91418f41c382be 0x8a20e4c30905fa 0x6e40e142298322 0xf14104831f01b6) (w 0x2bc01280bf0392 0xc3c18a812f0262 0xe7c24b83c9061a 0xf1c1508309046e))) (q (q (w 0x86a05fc307054a 0xad40e080c1022e 0xa94184831f045e 0x10bc0a180bf060e) (w 0xf241cf83c50412 0x2fe0a181c9092e 0xefa060c2390785 0x10f20a1c2b104ca)) (q (w 0x7060b8827b03da 0xba413d82cd0879 0xa620e0c1710382 0x22c04241c384f6) (w 0xd841c0826d075e 0x7cc1aa8249064e 0x97c1e282390402 0xa9417d83cb0632)))) (q (q (q (w 0x9400d83bd0862 0x6dc14f8453016e 0x75c1e18009032e 0xf040e681d503d2) (w 0x9ec0f380df04b2 0xdfc0e1816b089a 0x5e40b881c10792 0x2160b6827b02ee)) (q (w 0x6740b4835f0895 0x5de13d80850052 0x5ac0bcc1d50899 0x5d40bb81950383) (w 0xa413d80e90012 0x5f400281dc82ef 0x5ec0ec80088387 0x5ac0ca81c28393))) (q (q (w 0xda40ed8008832b 0x7240ca816502ea 0xa40bb82c703ce 0x5de042827b052e) (w 0x6560ed81990011 0x5cc0ba844b0912 0x5dc0d2808502ce 0x6940e0819984f6)) (q (w 0x11320e0c27b02ee 0xc0be81e983a6 0x6640b581c1033a 0x21413d8177034a) (w 0x10e413d81e882ef 0x6dc042800302fa 0x724225419982ee 0x70c22541c184f6))))) (q (q (q (q (w 0x35405d41e984f6 0xa7c0db82b301ce 0x7a413d81e70022 0x704231817d04fe) (w 0x5dc042827b0332 0x5e4242816a8333 0xea0bcc19904f6 0x33406384b501ae)) (q (w 0xc6417a83168077 0x39416182d30796 0xac401d82130916 0x6c1dc8431077a) (w 0xefc01180b70172 0x5dc14f80af0792 0x2140c2818302fe 0x121c052817306fe))) (q (q (w 0x112a00dc27b02f2 0x81410b408583b6 0x33615281b68173 0x81410b810d0775) (w 0xc140208069073e 0x3ec18c81cd0096 0xb2406683cb0896 0x6c004808508e6)) (q (w 0x61424383c106fe 0x59c0c0817302ea 0x9ec1e4817702f2 0x9ec0f182cf0037) (w 0xa340b5401b8036 0x3940f38041854e 0xa405b81b708ce 0x6c205827b0006)))) (q (q (q (w 0x12c0548008810b 0x12cc16082c30176 0x2a405d40cd859e 0xb0c02580e70012) (w 0xb54020404b8582 0x102c13d82870096 0xea0bac0850036 0x6840d38143066e)) (q (w 0xbcc146816b0532 0x4c411a83c303ba 0x7c0028011001a 0x102c1dc84670176) (w 0x5d40db80af014a 0xf241e5831901fe 0x112c182810d0436 0x3dc07d82d305aa))) (q (q (w 0xa1c04280cd0096 0x21a01dc27b0036 0x8dc11c83af012a 0xbd4115822500da) (w 0x19c04e83c4810f 0x102417081ff0402 0x2e41cf808706b6 0x76402483c30782)) (q (w 0x2a42068009032a 0xeec10d803b018a 0x7341828319021a 0x404169844b0796) (w 0xb2407b80ff01f6 0xa1c066804b0792 0x6c205828904f6 0x5d40db818f010a)))))) (q (q (q (q (q (w 0x12e13d83410077 0x80408980510501 0x97c03483c5073e 0x119c19d8013001a) (w 0x2161e083bb050e 0x2400e80270111 0x108c1d780850152 0xef40e981d50786)) (q (w 0x3d4160821b029a 0x39407380f301e2 0x79c16a831908b2 0x1041e4825903da) (w 0x12c1e5828b051a 0x69400d840b050e 0xa6c150829f031e 0x79a00ec27b0076))) (q (q (w 0x6c205804101d2 0x7413d803b0536 0x80417783c88037 0xc74202401d83fe) (w 0x126a013c42d07fe 0xea201dc14f00da 0xff2025c201040a 0x12e02583ab0406)) (q (w 0xfc41f782090749 0x29c085404b8096 0x21e1458490810b 0x8041e0408983fe) (w 0x6cc14e83c6812b 0xac40df84170192 0xee41c883bf096a 0x45c0ad40b98862)))) (q (q (q (w 0x37c1648102819b 0x1fc0968301009a 0x4dc197833f06e2 0xabc20a404d85ea) (w 0x3d6049847880ff 0xe02080c2b10799 0xb74191412d85e6 0x53e17a84228287)) (q (w 0xada0bac2f70881 0xbec01d41778636 0xcc00180348077 0xd607783b28067) (w 0x1182077c0f30959 0x5320bcc40b04f6 0x45c251414d8256 0xfb40df839a82ff))) (q (q (w 0x8601080d0830b 0x3cc08540d1814e 0x53408b80a702b6 0x45c0b040a78862) (w 0x29e09580a6829b 0xe420c7c28b05d5 0x57204fc3c5013e 0x4ac2184195822e)) (q (w 0x66406d80a68333 0x66609d8428814f 0x3a0d0c0a7077a 0x1d41e1400f816a) (w 0x9b411f8239075e 0xb941c28379083e 0x11c1e482890412 0xc4c18683cb024a))))) (q (q (q (q (w 0x48c1cf81110116 0x29c1de8155001e 0xb92007c3c501b6 0xc24144823706ea) (w 0xc4c18680fb017e 0x82405383bd0222 0xf240778123073e 0xf140aa808b024a)) (q (w 0x3e05383bd001e 0x26407d825b08ed 0x29c1de8155001e 0x5341db400f8342) (w 0x10c03b40b581b6 0xef400780b4817f 0x48c0cc400f814e 0x4460218130816b))) (q (q (w 0x45c218805b0869 0xe34098405b803e 0x16c0a6c13b086a 0x444085801300be) (w 0x4ec00f8117021a 0x16e007843101de 0x16c03082ab0205 0x42c08880130012)) (q (w 0x4ec0ae80ef021a 0x3c00f81170862 0x18602c810c80b7 0x7a077c0e10299) (w 0x5ec142400f801e 0x89c1fc83008207 0xe2c194834506fa 0x6c1e3411185e6)))) (q (q (q (w 0xf9a0aac2f1029b 0x1fa0ccc26104ca 0xabc17c80b10642 0x5441e741a1814e) (w 0xc742084151814e 0x70603683ae834f 0xfa20eac0a706b9 0x11920ecc2b1055e)) (q (w 0x10415d41db8152 0xb1c0f381dc8083 0x7a605b829e83c7 0x7120f6c27d008d) (w 0x36421d405d80ba 0x71606d843a81b3 0x3cc06d80f102b5 0x194006818a83e7))) (q (q (w 0x3607c80fd00ce 0x1292032c12308b5 0x48c0ad418b8292 0x3ac0d6816a842f) (w 0x81c13542258576 0x8960f58224844f 0x11c2115c14900c9 0xb14086822d03ca)) (q (w 0xa52116c0e505a6 0x3e4085422f886e 0x34084423581e6 0xbcc1fb400d81e6) (w 0xabc0a6410985e2 0x1ce0598072848b 0x2ce1e182450685 0x5da135c01b0865)))))))) (q (q (q (q (q (q (q (w 0xbac17782c903fe 0x8fe11f83ae82ef 0x4a413fc0f7031d 0x63c15f82828503) (w 0x5b424e42838516 0x10a41dc4287814a 0xa5613183be8527 0xee414dc0b30562)) (q (w 0x8fc100840f03e6 0x9c1eb83cb0792 0xa06049808b0502 0xfc034818d002d) (w 0x7fc00e80050086 0xc9200bc0b300ee 0x98c1df81bf0562 0xa4c18d8391002e))) (q (q (w 0x4c409782dd004a 0xf2c09d823f0776 0x26c049808b0252 0xd3402340178502) (w 0xee4206842901b6 0x103c1b284090536 0x8fc097820104da 0xf5c1e5813b0792)) (q (w 0x4ac1408017004e 0xf2a00bc0930116 0x3e007801702aa 0x5e086806307a1) (w 0x4c409780550839 0x14c09d80ed021a 0x3e1e2800f023a 0x7604180810261)))) (q (q (q (w 0xbac0f58189043d 0x1441cf402585da 0x10e16b8126807f 0x2ca029c0c10795) (w 0x98c1e483cb0402 0x18e06f81d480ab 0x5a034c2f507f5 0x39c22740178242)) (q (w 0x1a617d806880ef 0x20608c80e500c1 0x20e21384550011 0xf0a060c17b03f9) (w 0x4661df80e584c6 0xcd2090c1bd044d 0x2940638279045e 0xfec17b8402824f))) (q (q (w 0xac41df41098212 0x556167818e825f 0xefc0bdc1bf0721 0xef411d803a831b) (w 0x2540d3403b875e 0xe441e48261037e 0x69e1df80958786 0xef201dc1910075)) (q (w 0xefa0dec3c705f2 0x7640d383c70076 0x2402b80c08077 0xac0e982c501d2) (w 0xbc12a819b041a 0xb4c1848307035a 0x120c04d8093017a 0x98403c814904c2))))) (q (q (q (q (w 0x26c019803b07a6 0x125c241808b0126 0x86c01d40578772 0x15e0de80568077) (w 0x15c060c497085d 0x69e09f807680af 0x4a40aa405780ae 0x3cc07f82c283ab)) (q (w 0x7ec0fc8066843f 0xce420b83c680cf 0xee425a81d90666 0xb1403383d3037a) (w 0x37407980ff01fa 0x7540ae816101ae 0xbd41ef40678246 0x7540de803a81fb))) (q (q (w 0x19c04580930136 0x754013403b8772 0xf8a013c0570076 0x1da01dc2f905e2) (w 0x11d2013c0270276 0xbc41e540578276 0x9c1e24067878e 0x9c08e84a2804f)) (q (w 0xc5c109841683ab 0xb4c116830883f3 0x794235800883f7 0x66c12a802b03d6) (w 0xc2418381ad005e 0x1e408780e301ee 0x7ec130805900c2 0x11440ea8157017a)))) (q (q (q (w 0x120c04d8033023a 0x26c20d402b804e 0x8d413e821e805f 0x4740ad802b008e) (w 0xc6c1e54033804e 0x1860478390808f 0xdfc1df81bd0129 0x99c0c780610446)) (q (w 0x55c00680ff00b2 0xbc07a83b903b2 0x36013811d0066 0xdfa00bc27f002d) (w 0xec0fc80170102 0xee425a81d9078e 0x35c006815d008e 0x9c08e802f0066))) (q (q (w 0x3bc013400d8056 0x3602d83c5001a 0x108200bc18f07ad 0xbec1e1402780d2) (w 0x3c1e0402b877a 0xce409780c88067 0x3600d800c80b3 0x5c0c780550771)) (q (w 0xf0400f801781fe 0x584006808b04ca 0x1a61e281490246 0xf0407a8061002d) (w 0x34132801f0292 0xf1403480dd02a6 0x103c11b84a4802f 0x104c1e083c90402)))))) (q (q (q (q (q (w 0x184131826507a6 0x1e615783c680d3 0x37407a842f00d2 0x5c00f83b9042e) (w 0x1a61e2800d092e 0x4a404583d300a9 0x9941e0815b02be 0x70402683868103)) (q (w 0xef41a883af0796 0x184091826501ca 0x104c04080dd008e 0x1e413180f50762) (w 0x7c1dc8069078a 0x5e00d8017001a 0x5a00fc2a5094d 0x5c09f801f034e))) (q (q (w 0x9940198056809b 0x5e00b804d001a 0xeba007c00f00ad 0x7ea019c0e50476) (w 0x474006814904ca 0x12bc030404d802e 0x51c22440578116 0x4dc145817680d3)) (q (w 0x15203cc3af05e6 0x9941e0805b06fe 0x3c1de807900ab 0xf04017839100ae) (w 0x1341e580e504ca 0x3400b811d00d2 0x1282006c3b9078a 0xdfc08f82cb004a)))) (q (q (q (w 0x52c08b81fa801f 0x22c0ca401784ca 0x109c05f810c804b 0x45c017c0e10262) (w 0x3e0a4800e809b 0x103c015813b0099 0xe7c0198203001e 0x16c062800d0782)) (q (w 0x9a4131801704ca 0xe7c04683ae801f 0x3400b800f0057 0x282007c269018a) (w 0x5e0ae815b01ba 0x3140068149022e 0x914007403384d2 0xe8c10483ea801f))) (q (q (w 0x15e17b8228809b 0xe3a034c20907c1 0x1340df83990412 0x28a03cc26d04de) (w 0x2b40cf802d0656 0xdc0d980190186 0xd1c06580c90072 0xdac1b08339065a)) (q (w 0x125c1e4820904e2 0x35c25a8391037e 0x45c0ae815b012e 0xcc0a5807d00b6) (w 0x9a4062800d073e 0x52c01283bf0562 0x127a007c00f0066 0x1541df4019822e))))) (q (q (q (q (w 0xeb41048404805b 0x704114814c8067 0xde1de836106ae 0xb8c0a781910299) (w 0x1a41d04039809a 0xa840dc816e80d3 0xdc01c807904de 0x1a40258265009a)) (q (w 0xcc13480c5001a 0xec401380c5001a 0xf9201cc22304d2 0x9841ce404d8332) (w 0xf02034c2690096 0xef203ec3c304c2 0xd9c1e5832905ea 0x1f408c83610562))) (q (q (w 0x20611f83ca80fb 0xac425884170299 0xb41b58339018a 0xfcc1328184805b) (w 0xb4138826d0472 0x7c402a8266811b 0x1561118269011a 0x994016823900f1)) (q (w 0x3402a804b0066 0x11b2016c269018a 0xbfc15382c90416 0x2e403f82a1078e) (w 0x12d41e58239077a 0x9c13480c504ce 0xce406b802d0446 0xdc41b0834706d6)))) (q (q (q (w 0xa0c085404b86c6 0xf1c05880c7014a 0x80c05983110036 0xf041e5839f077a) (w 0xdac19c804b04ca 0x88c13480c5001a 0x612025c0d7005a 0x156138826d0472)) (q (w 0x14c136407f8112 0xb402580890446 0x9841e1402d81ae 0x6d414380ca8097) (w 0xe441df81bf0562 0x39419c80d7096a 0xdac1b0834700fa 0xe5c1308394811b))) (q (q (w 0x9c2026c04d037e 0x3140068069031a 0x57404b808b04d2 0x1340448270811f) (w 0xefc10183b48113 0x23c044839f0722 0x23413480c5001a 0x5740458097005a)) (q (w 0xb4072811702b6 0x56c0ae808b012e 0x3408b8017022e 0x502016c269018a) (w 0x1340f8826700ea 0x21c034404d84d2 0x284026827103fe 0x13613480c5001a))))))) (q (q (q (q (q (q (w 0x13403ac0dd02b5 0xca026c15d005a 0x15403f80790472 0x37413480c5001a) (w 0x20a019c15b009a 0xbc070814100e2 0xce016803304c6 0xca017c097005d)) (q (w 0x2bc02c4033822e 0x35c03a84b5086a 0x115402f404d82b6 0x5040708071021a) (w 0x9a4062800d0142 0x1341318265005e 0xcc1b5811702ba 0x63a012c025005a))) (q (q (w 0xb12016c02501fe 0x204136402f808a 0x9a4062800d00d2 0xae401c826c8067) (w 0xdc1df40338066 0x1f411182b9004e 0xb401281470066 0x1154017805e805b)) (q (w 0x3407980ff021a 0x9940128269018a 0x45c012813b005a 0xb40a3802a805b) (w 0x9413480c5001a 0xe44048839e804b 0x3c02d80248057 0x100c01d80fc801f)))) (q (q (q (w 0x6a412940258076 0xbe1948372805b 0x482019c0a70259 0x6fc0d94037863a) (w 0xe61c983d90062 0xee201dc0610789 0x74c162404d838a 0xf1c02b83be80ab)) (q (w 0x17e1e1805300b3 0x152030c25904a5 0xfc1e0405585a2 0x1a616d83d4807f) (w 0xf0c1df8175078d 0x1f6223824680eb 0x1002015c02b0789 0x18c088406980d2))) (q (q (w 0x59c1294063814e 0x6b4030407f82ca 0xe22030c1a304f6 0x1bc0b140838352) (w 0x78410381bb00be 0x1d41a1832506b2 0x4ac01380a7070e 0x36c068405f877e)) (q (w 0x17c10d800f0772 0x4ac1e282370792 0x11f407a802a80bf 0x17c0458257028e) (w 0x71c237802c80bf 0x9740f8805f005b 0x17c016842c80bf 0x37421d405f84ba))))) (q (q (q (q (w 0x974030805e80df 0x7bc0f982c480bf 0x21e041825303ca 0x1840ec83b901b6) (w 0x22402f83c28113 0x18a02fc3cb04ba 0xf1a031c13700da 0x3d4110406d87ea)) (q (w 0x7ac139807f04ae 0x101c0e3408980be 0x9cc030808900be 0xd6402c405f80be) (w 0x4ac20980a7070e 0x120412a40598382 0x2260d1827b035a 0x152046c1650931))) (q (q (w 0x36c041825503e6 0x86c02c408f84ba 0xee40ec842f0786 0x17c12e8237011e) (w 0x16612e805f0112 0x7341ab806d077d 0xf1403c82c506c2 0x25c04982d303e6)) (q (w 0x8dc06d815f0116 0x17c02c814b04ba 0x2aa03cc12b0826 0x5cc0fe82850026) (w 0xe1a009c24f051a 0xefc03683590436 0xee40ec8013039a 0x17c053823700f2)))) (q (q (q (w 0x10bc095841300b2 0x52c00f83c304ba 0x5fa009c05f00b2 0x10bc007405981b6) (w 0x1641dc806d878a 0x4e009825d00be 0x4a00fc14b003d 0xa12009c05f0926)) (q (w 0x60423d80d7024e 0x101c12782250312 0x1a41a780b10322 0xee418882fb014e) (w 0x20c06d800c80b3 0x9cc04682550442 0xf12034c01303d6 0x1e602f8069049a))) (q (q (w 0x10bc207800f00b1 0xefc01583b90202 0x8dc075847f01b6 0x9a417d81ff014e) (w 0x944106840700f2 0x1a402f824f0312 0x9440c340598026 0x4c02f805900d2)) (q (w 0x125c02f40138786 0x97412b40138026 0x7ac0e3822080b3 0x39c00e405f80fe) (w 0x1a60398418803b 0x17a038c0710011 0x7ac10a82530352 0x974043402d805a)))))) (q (q (q (q (q (w 0xa8c148405f81b6 0x77c12c816304f2 0xf406e808304a6 0xd2402b80370072) (w 0xc5c1ac843706c2 0xb6c22183870652 0xf7400783cf02a2 0x42411b81f100fa)) (q (w 0xab402c805f0772 0xc641ec83df0322 0x4c1f0801307c6 0xe609e8076806f) (w 0xde02c805f006e 0x16401b807d0059 0x36c00e815e805b 0xb41ed813d0072))) (q (q (w 0x1a200ec0590026 0x182016c07300e2 0xef200ec01d04ba 0x97404440138026) (w 0xa340814037803a 0xb60a2802d0152 0x15201cc4b7078d 0x564041825501ce)) (q (w 0x1da00bc13f002e 0x4fc00b815f01b6 0x5e00e801304ba 0x4fc01ec1230851) (w 0x740098017001a 0xb4127401784ba 0x1dc00e8013002e 0x4e00e8013027e)))) (q (q (q (w 0x74009801f006e 0x5e0ff82188027 0x125200ec03f0775 0xb5c222401f859e) (w 0xd6c03d81f4805b 0xfe11e8062806f 0x79c024823303b9 0x39c10f8131058e)) (q (w 0xb1401a823080ab 0xb4c01ac42506de 0xf2202cc13f01ce 0x4e4198405f8856) (w 0x18e09d806480c3 0x7a2032c12907a1 0x9240a14069832e 0x14e02983c480e3))) (q (q (w 0x4e13082650025 0x1ce08b81f30109 0x1b61dc849700d9 0x1b41e28047001d) (w 0xaa007c0730772 0x552015c08b00de 0x1440fb40478236 0x45c11a815c80db)) (q (w 0x6413a81d080e7 0x97c1df4077801e 0x123203dc00f00f3 0x1f6076810d01f2) (w 0x4ca03fc25b001d 0x16c03a4083863a 0xfe179803e80eb 0x20a01ac13f0069))))) (q (q (q (q (w 0xbdc1e140838402 0xcc1de4085878e 0x2bc085843501be 0xc9c06580c9014a) (w 0xac401883330672 0x35c0ac80db0772 0xce179805b00f6 0x92419481b103ed)) (q (w 0x4341be814f009e 0x4ec0798303077a 0x1ec08b80cd026a 0xa8411e82f300b6) (w 0x17c1e580330576 0x27c03f83c300ee 0x9dc04c83af04d2 0x9741e0820506fe))) (q (q (w 0x3c04e839f0792 0x408a8060809f 0xa84035802f0606 0x15c00581cf0512) (w 0xd4c03a82bd0576 0xcc1ac83710692 0xe1c18b838b047a 0x9a404f805f0796)) (q (w 0x9dc02d8099075e 0x9741e0820506fe 0x21404e839f0792 0xf1c0c881af0866) (w 0x3c03f83c3009e 0x6841de400180f6 0xee407782a10062 0x35c0ab80db0616)))) (q (q (q (w 0xf1c0c8800102fe 0x1fc1e1807b009e 0x9d40078269013e 0x12d40264001801e) (w 0x403d81af0017 0xcda018c00100de 0x35c05280cb06fe 0xc407c816100e6)) (q (w 0x1ec000804d0562 0x9c007805b04ba 0x3e000819500fe 0x3c09d80010329) (w 0x6000801900be 0x2007c03f075d 0x9941354001808e 0xf2c25483c88033))) (q (q (w 0x86c1cf83c3078a 0xce12e83c48063 0x4c00f82430809 0x11e019831d0636) (w 0x11c16782d30809 0xce019831b063a 0xf2a023c09b01b1 0xf2a009c0130486)) (q (w 0x32009c01305a6 0x97413080310852 0x4c02d82fd0032 0x3fc0ae808b059e) (w 0xac018404d81f6 0x13424a805b05fa 0x98412e80190026 0x39c09d84688063))))))))) (q (q (q (q (q (q (w 0x12c00783bc809f 0x98407a804f0032 0xddc00980330436 0x3e02680310246) (w 0x4e1e182f30795 0xa3a007c001001d 0x5e200cc025091e 0x9413180190516)) (q (w 0x6624b800f004e 0xb9a012c01b0379 0xd40e683bd006e 0x41a883c1058a) (w 0x3c407d83c9040a 0xe7c0a4815d024a 0xf0411b83c3075e 0x9d41158001003a))) (q (q (w 0x62c12e825b049a 0xf24102839e804f 0xce10084108063 0x1f201ac35303e9) (w 0x10fc0f18049008a 0x44c083403781da 0x126102806c808b 0x17a019c2d90065)) (q (w 0x304013804b803e 0x73401a404b8096 0xda415980d2806b 0x240b480b70046) (w 0x9ec07b80e908e6 0x3c02a4023801e 0x2c0d9404d84f6 0x10cc01c838b0696)))) (q (q (q (w 0x96c12f80130036 0x9dc0dc802700b6 0x12c02e825d07a6 0x2e0e5800100f2) (w 0x9b2009c04b04e1 0x12c13740398096 0x1560258456809f 0xe0a02bc04b0651)) (q (w 0x12c199405d8096 0x186025838a80bf 0xfa017c04b005d 0x12c019403f8096) (w 0x83c03283d28067 0xb2406f82c48097 0x116028804480cb 0x2940b682890509))) (q (q (w 0x44c0228049005e 0xd4c02f833d073e 0xc402d82db00c2 0x117a017c2df0782) (w 0x11cc0b4819d009a 0x97c00781e301ee 0x140d580a904f6 0x8c0f140058006)) (q (w 0x79c020402384f6 0x1c12580cf01d2 0x3c005825f0046 0x6ac205827b08ce) (w 0x1172002c001000a 0x5cc0ce800703ba 0x694255816b02e2 0x5f2005c00504f6))))) (q (q (q (q (w 0x74c12f819d0006 0x59c00281a50956 0x2e22e827b0016 0x8e0b8819302d5) (w 0x59422e81c90385 0x1413d802306d2 0x8e00581b70052 0x8c0b4825f06d1)) (q (w 0x35422f402384f6 0x4400a82b3009a 0x3c0be81790006 0xa5c12f8167000a) (w 0xe13d800b0046 0x4600184390045 0x78c01b80070175 0x11cc06780f70916))) (q (q (w 0x121c0c18173074e 0xc005800504f6 0x3c13340038022 0x1e0eb816a800b) (w 0x9aa005c25b0789 0xec012803304c6 0xf041e4800b04b6 0x2c0bd805b04c2)) (q (w 0x13a008c2230232 0x96c01d817b0102 0xb200ac2950016 0x4c02781ff046e) (w 0x44005825b0076 0x904154400b802a 0x6e4021821d0422 0x2e00880150016)))) (q (q (q (w 0x41a8826b00ad 0x6402d826104c6 0x2e008800b06c2 0x152008c05b0209) (w 0x16c02e401380b6 0x6602d8060802b 0x4a008c0df0021 0x20a009c01500ca)) (q (w 0x44162401585b2 0x541b582c9067a 0x3c1e040118072 0xeea00ac0170062) (w 0x73403840178226 0x4601c801106c2 0x4411b818b00a5 0x741e480170776))) (q (q (w 0x41e083d7002a 0xd40094011801e 0x441e240138032 0x5e00083ba8023) (w 0xf2408981bd0025 0xf5c00a80170036 0x4007801d0782 0x19a00dc04d0033)) (q (w 0xf24089801300b2 0x5400c80170036 0x3c00e83c107ae 0x44131826b0002) (w 0x96c00140118056 0x10cc01740138022 0xf24000800f0776 0x9c12f80130212)))))) (q (q (q (w 0x7c1cf801104b6 0x712009c0f50023 0x2200ac011013a 0xa640ed837b000e) (w 0x1e13d845d00d2 0x8410f814903d9 0x4406d803d000e 0x160028011001a)) (q (w 0x1400880b50019 0x34023800a800b 0x4c05a80050022 0x12a002c011001a) (w 0x140088001001e 0xee400181d88003 0x1412f825b002a 0xfc07a83ae8007))) (w 0xc1e183bd0796 0x9c12d80110002 0x18c0024001800a 0x10022))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2084311 : (runProg 5 (evenMask 217) (s2084311,get4 s2084311 0) p2084311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h57 h79 h86 h90 h95 h96 h115 h120 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084311 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2229,Z4160,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z701,(R (R (R u115 Z2641 115) u119 119) u123 123),Z701,Z701⟩,⟨(R u90 (R u82 Z1334 82) 90),Z3200,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u98 Z1827 98),Z3875,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z232 65),Z2275,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z825 u79 79),Z2753,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1430,Z3318,Z1430,Z1430⟩,⟨(R u98 Z1932 98),Z3924,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z441 65),Z2361,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R u121 Z2959 121) u123 123) u125 125),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1532 90),Z3596,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u120 Z2043 120),(R (R Z3970 u15 15) u79 79),(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨Z592,(R u127 (R u111 Z2420 111) 127),Z592,Z592⟩,⟨(R u90 Z1262 90),Z3092,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3758,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u34 Z2119 34),Z4063,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2242,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z722,Z2647,Z722,Z722⟩,⟨(R Z1388 u95 95),(R (R Z3226 u125 125) u128 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1839 98),Z3884,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2300 u47 47),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u115 Z962 115),(R u120 Z2793 120),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u96 Z1439 96),Z3341,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u98 Z1942 98),Z3931,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2369,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1153,Z2965,Z1153,Z1153⟩,⟨(R u96 (R u90 Z1539 90) 96),Z3684,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u120 Z2056 120),(R (R Z3979 u15 15) u79 79),(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨Z615,Z2435,Z615,Z615⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z3118 u123 123) u128 128),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u98 Z1739 98),Z3763,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2152 98),Z4109,(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z795,Z2721,Z795,Z795⟩,⟨Z1394,(R u63 Z3241 63),Z1394,Z1394⟩,⟨Z1866,(R (R Z3897 u15 15) u79 79),Z1866,Z1866⟩⟩,⟨⟨Z310,Z2309,Z310,Z310⟩,⟨Z1038,(R u63 Z2826 63),Z1038,Z1038⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1970,Z3951,Z1970,Z1970⟩⟩,⟨⟨Z522,Z2375,Z522,Z522⟩,⟨(R (R Z1177 u95 95) u119 119),(R u121 Z2997 121),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1571 63),Z3719,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2088 u33 33) u57 57),Z4038,(R (R Z2088 u33 33) u57 57),(R (R Z2088 u33 33) u57 57)⟩⟩,⟨⟨Z650,(R Z2460 u47 47),Z650,Z650⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z3126 63),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u115 Z1778 115),Z3830,(R u115 Z1778 115),(R u115 Z1778 115)⟩,⟨Z2170,Z4122,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2265,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z819 96),(R (R Z2747 u119 119) u125 125),(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R u90 Z1423 90),(R u63 Z3265 63),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z1898,Z3916,Z1898,Z1898⟩⟩,⟨⟨Z378,Z2332,Z378,Z378⟩,⟨Z1069,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z1069,Z1069⟩,⟨Z1520,Z3543,Z1520,Z1520⟩,⟨Z2011,(R (R Z3963 u15 15) u79 79),Z2011,Z2011⟩⟩,⟨⟨Z548,Z2379,Z548,Z548⟩,⟨(R u96 Z1216 96),(R u63 Z3024 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1649 96),Z3735,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2106 121),Z4053,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R Z667 u79 79),Z2488,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z3139 63),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u115 Z1791 115),Z3863,(R u115 Z1791 115),(R u115 Z1791 115)⟩,⟨(R u111 Z2197 111),Z4131,(R u111 Z2197 111),(R u111 Z2197 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2230,Z4161,(R u65 Z24 65)⟩,⟨Z713,(R (R (R u115 Z2642 115) u119 119) u123 123),Z713,Z713⟩,⟨(R u90 Z1337 90),Z3201,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u98 Z1828 98),Z3880,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2276,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2761,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z3335,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u98 Z1936 98),Z3928,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2363,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 Z1082 18),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u90 Z1533 90),Z3620,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u120 Z2047 120),(R (R Z3971 u15 15) u79 79),(R u120 Z2047 120),(R u120 Z2047 120)⟩⟩,⟨⟨Z598,(R u127 (R u111 Z2422 111) 127),Z598,Z598⟩,⟨(R u90 Z1264 90),Z3094,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3759,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u98 Z2145 98),Z4064,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2252,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z777,(R u120 (R u115 Z2678 115) 120),Z777,Z777⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3227 u125 125) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1840 98),Z3885,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z244,(R Z2302 u47 47),Z244,Z244⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2804 u86 86) u114 114),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1447,Z3378,Z1447,Z1447⟩,⟨(R u98 Z1943 98),Z3938,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2370,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1154,(R u121 Z2992 121),Z1154,Z1154⟩,⟨(R u96 Z1542 96),Z3686,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u120 Z2057 120),(R (R Z3980 u15 15) u79 79),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z627,(R Z2456 u47 47),Z627,Z627⟩,⟨Z1273,(R (R Z3119 u123 123) u128 128),Z1273,Z1273⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3764,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u98 Z2154 98),Z4112,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2258,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z815 96),Z2724,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1404,(R u63 Z3243 63),Z1404,Z1404⟩,⟨Z1881,Z3902,Z1881,Z1881⟩⟩,⟨⟨(R Z350 u79 79),(R u111 Z2315 111),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1063,(R u120 Z2898 120),Z1063,Z1063⟩,⟨(R (R Z1497 u95 95) u125 125),Z3495,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z1982 u47 47),Z3952,(R Z1982 u47 47),(R Z1982 u47 47)⟩⟩,⟨⟨Z541,Z2376,Z541,Z541⟩,⟨(R (R Z1179 u95 95) u119 119),(R u121 (R u90 Z2998 90) 121),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1643 96),Z3722,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2093 121),Z4039,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z652,(R u111 Z2462 111),Z652,Z652⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u63 Z3127 63),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u115 Z1780 115),Z3858,(R u115 Z1780 115),(R u115 Z1780 115)⟩,⟨(R Z2191 u47 47),Z4123,(R Z2191 u47 47),(R Z2191 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2268,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z820 96),(R (R Z2748 u119 119) u125 125),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u90 Z1424 90),(R u63 Z3267 63),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z1899 u97 97),Z3917,(R Z1899 u97 97),(R Z1899 u97 97)⟩⟩,⟨⟨Z402,Z2333,Z402,Z402⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z3572,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2013,(R (R Z3964 u15 15) u79 79),Z2013,Z2013⟩⟩,⟨⟨Z554,(R u127 (R u111 Z2411 111) 127),Z554,Z554⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u63 Z3025 63),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3737,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 Z2109 121),Z4055,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨(R Z668 u79 79),(R u121 (R u115 Z2525 115) 121),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z3140 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u115 Z1792 115),Z3866,(R u115 Z1792 115),(R u115 Z1792 115)⟩,⟨(R u111 Z2209 111),Z4132,(R u111 Z2209 111),(R u111 Z2209 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2233,Z4167,(R u65 Z25 65)⟩,⟨Z719,(R (R (R u115 Z2645 115) u119 119) u123 123),Z719,Z719⟩,⟨Z1364,(R (R Z3224 u125 125) u128 128),Z1364,Z1364⟩,⟨(R u98 Z1829 98),Z3881,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2297 u47 47),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z917,(R u120 Z2781 120),Z917,Z917⟩,⟨(R u96 (R u90 Z1433 90) 96),Z3337,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u98 Z1937 98),Z3929,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2367,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1129,(R (R (R u121 Z2961 121) u123 123) u125 125),Z1129,Z1129⟩,⟨Z1536,Z3632,Z1536,Z1536⟩,⟨(R u120 Z2051 120),(R (R Z3972 u15 15) u79 79),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z612,(R u127 (R u111 Z2425 111) 127),Z612,Z612⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3096,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u98 Z1735 98),Z3760,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u98 Z2148 98),Z4103,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2253,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z790,(R u120 (R u115 Z2679 115) 120),Z790,Z790⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3236 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1841 98),Z3886,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R Z272 u2 2),(R u111 Z2303 111),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u18 Z973 18),(R u63 Z2820 63),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1470,Z3399,Z1470,Z1470⟩,⟨(R u98 Z1948 98),Z3939,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z459,Z2371,Z459,Z459⟩,⟨Z1155,(R u121 Z2994 121),Z1155,Z1155⟩,⟨(R u63 Z1566 63),Z3697,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2064,Z4029,Z2064,Z2064⟩⟩,⟨⟨Z628,(R Z2458 u47 47),Z628,Z628⟩,⟨(R u121 Z1274 121),(R (R Z3120 u123 123) u128 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1746,Z3801,Z1746,Z1746⟩,⟨(R u98 Z2157 98),Z4113,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2259,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z816,Z2726,Z816,Z816⟩,⟨Z1414,(R u63 Z3245 63),Z1414,Z1414⟩,⟨Z1886,Z3907,Z1886,Z1886⟩⟩,⟨⟨(R Z351 u79 79),Z2320,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1064,(R u120 Z2901 120),Z1064,Z1064⟩,⟨Z1500,Z3538,Z1500,Z1500⟩,⟨(R Z1983 u47 47),Z3959,(R Z1983 u47 47),(R Z1983 u47 47)⟩⟩,⟨⟨Z546,Z2377,Z546,Z546⟩,⟨(R (R Z1180 u95 95) u119 119),(R u121 (R u90 Z3001 90) 121),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1644 96),Z3724,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2096 121),Z4045,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z654,(R u111 Z2465 111),Z654,Z654⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u63 Z3128 63),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u115 Z1782 115),Z3860,(R u115 Z1782 115),(R u115 Z1782 115)⟩,⟨(R Z2193 u47 47),Z4124,(R Z2193 u47 47),(R Z2193 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2269,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z822 96),(R (R Z2750 u119 119) u125 125),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 Z1426 96),(R u63 Z3270 63),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z1900 u97 97),Z3918,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u1 Z424 1),Z2339,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u96 Z1529 96),Z3579,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2016,(R (R Z3965 u15 15) u79 79),Z2016,Z2016⟩⟩,⟨⟨Z558,(R u127 (R u111 Z2414 111) 127),Z558,Z558⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u63 Z3037 63),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3739,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2112 u97 97),Z4056,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨Z671,(R u115 Z2624 115),Z671,Z671⟩,⟨(R u90 (R u82 Z1331 82) 90),Z3177,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z1794 u97 97),Z3873,(R Z1794 u97 97),(R Z1794 u97 97)⟩,⟨(R Z2220 u123 123),Z4139,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z720,(R (R (R u115 Z2646 115) u119 119) u123 123),Z720,Z720⟩,⟨Z1366,(R (R Z3225 u125 125) u128 128),Z1366,Z1366⟩,⟨(R u98 Z1836 98),Z3882,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2299 u47 47),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u115 Z961 115),(R u120 Z2782 120),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u90 Z1436 90),Z3339,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u98 Z1938 98),Z3930,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2368,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1151,(R (R (R u121 Z2964 121) u123 123) u125 125),Z1151,Z1151⟩,⟨(R u96 (R u90 Z1538 90) 96),Z3680,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u120 Z2054 120),(R (R Z3976 u15 15) u79 79),(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z614,(R u111 (R Z2430 u79 79) 111),Z614,Z614⟩,⟨(R u121 (R u90 Z1268 90) 121),Z3111,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u98 Z1736 98),Z3762,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2151 98),Z4104,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2256,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z792,(R u120 Z2690 120),Z792,Z792⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3240 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1852,Z3895,Z1852,Z1852⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R u111 Z2306 111),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨Z1023,(R u63 Z2821 63),Z1023,Z1023⟩,⟨(R (R Z1495 u95 95) u125 125),Z3452,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1958,(R (R Z3940 u15 15) u79 79),Z1958,Z1958⟩⟩,⟨⟨Z512,Z2374,Z512,Z512⟩,⟨Z1156,(R u121 (R u90 Z2995 90) 121),Z1156,Z1156⟩,⟨(R u63 Z1568 63),Z3716,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2077,Z4034,Z2077,Z2077⟩⟩,⟨⟨Z637,(R Z2459 u47 47),Z637,Z637⟩,⟨(R u121 Z1280 121),(R (R Z3122 u123 123) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1764,Z3803,Z1764,Z1764⟩,⟨(R u98 Z2160 98),Z4115,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z2261,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u96 Z817 96),Z2736,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R u63 (R Z3247 u47 47) 63),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z1894,Z3908,Z1894,Z1894⟩⟩,⟨⟨Z377,Z2329,Z377,Z377⟩,⟨Z1065,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1065,Z1065⟩,⟨Z1510,Z3540,Z1510,Z1510⟩,⟨(R Z1984 u47 47),Z3960,(R Z1984 u47 47),(R Z1984 u47 47)⟩⟩,⟨⟨Z547,Z2378,Z547,Z547⟩,⟨Z1182,(R u90 Z3004 90),Z1182,Z1182⟩,⟨(R u96 Z1646 96),Z3733,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2100 121),Z4048,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R Z666 u79 79),(R u111 Z2470 111),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z3138 63),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u115 Z1789 115),Z3861,(R u115 Z1789 115),(R u115 Z1789 115)⟩,⟨(R Z2195 u47 47),Z4128,(R Z2195 u47 47),(R Z2195 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2271,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z823 96),(R (R Z2752 u119 119) u125 125),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1427 96),Z3317,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u34 Z1912 34),(R (R Z3919 u15 15) u79 79),(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩,⟨⟨(R u65 Z437 65),Z2345,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u121 Z2947 121),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u96 Z1530 96),Z3591,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2020,(R (R Z3969 u15 15) u79 79),Z2020,Z2020⟩⟩,⟨⟨(R Z560 u79 79),(R u127 (R u111 Z2416 111) 127),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1235,Z3071,Z1235,Z1235⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3756,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2117,Z4060,Z2117,Z2117⟩⟩,⟨⟨Z694,(R u115 Z2630 115),Z694,Z694⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3198,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 Z1826 98),Z3874,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2223,Z4140,Z2223,Z2223⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2084311 ok2084311)
