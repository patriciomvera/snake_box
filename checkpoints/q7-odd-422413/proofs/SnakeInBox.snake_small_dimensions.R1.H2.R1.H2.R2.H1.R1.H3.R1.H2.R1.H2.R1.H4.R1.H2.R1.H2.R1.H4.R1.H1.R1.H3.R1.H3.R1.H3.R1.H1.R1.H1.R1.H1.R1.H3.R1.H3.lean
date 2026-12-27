import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2005711 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 139104933028021) (lf 141838208024582)) (node (lf 954862087519248530) (lf 100949364644900102929432590) (lf 3178789) (lf 954862087519248530)) (node (lf 2080612377) (lf 1117012018828214424) (lf 86871082516496) (lf 2080612377)) (node (lf 1071953480082866318) (lf 66528037642313) (lf 126457662455886) (lf 1071953480082866318))) (node (node (lf 110511187435657) (lf 9298010295745849426076) (lf 13872528070710259515480) (lf 110511187435657)) (node (lf 118208171532423) (lf 132505178595473) (lf 3350935) (lf 118208171532423)) (node (lf 30239724216359) (lf 8389369941) (lf 102264782405656) (lf 30239724216359)) (node (lf 1466419) (lf 138554371571884) (lf 1884262) (lf 1466419))) (node (node (lf 1171471) (lf 118211393167559) (lf 139104597278908) (lf 1171471)) (node (lf 50031738740763) (lf 7852433491) (lf 3318163) (lf 50031738740763)) (node (lf 15637815465) (lf 778271) (lf 1277980) (lf 15637815465)) (node (lf 16443154611) (lf 111225898279995991998988336) (lf 16443154611) (lf 16443154611))) (node (node (lf 936845489248256140) (lf 50033081294923) (lf 1056893) (lf 936845489248256140)) (node (lf 8043618171440365453450) (lf 972895731106496662) (lf 3424633) (lf 8043618171440365453450)) (node (lf 12684992683) (lf 1884387) (lf 113261912113206) (lf 12684992683)) (node (lf 2039991) (lf 134706483585203) (lf 2039991) (lf 2039991)))) (node (node (node (lf 9799024774) (lf 12685107381) (lf 8121147507) (lf 9799024774)) (node (lf 47832447000599) (lf 8781650092566125297806) (lf 3457327) (lf 47832447000599)) (node (lf 253977) (lf 104576584825608357357895706) (lf 117657408552976) (lf 253977)) (node (lf 97318524526737) (lf 132506789404841) (lf 136353267253326) (lf 97318524526737))) (node (node (lf 5033287691) (lf 4228309039) (lf 8389615731) (lf 5033287691)) (node (lf 7896026205551422750854) (lf 1728595) (lf 3342661) (lf 7896026205551422750854)) (node (lf 127005338443943) (lf 139103053766861) (lf 126454038577176) (lf 127005338443943)) (node (lf 102816619602099) (lf 7584210991) (lf 1966192) (lf 102816619602099))) (node (node (lf 87420906365067) (lf 127008023044231) (lf 1056831) (lf 87420906365067)) (node (lf 102815008792731) (lf 14832836821) (lf 3490145) (lf 102815008792731)) (node (lf 1400875) (lf 14967070935) (lf 95668115193886) (lf 1400875)) (node (lf 16443220149) (lf 132507057660081) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570224147) (lf 14027432139) (lf 3162371) (lf 5570224147)) (node (lf 121508719730843) (lf 8120901719) (lf 3375485) (lf 121508719730843)) (node (lf 11879686285) (lf 108203214782563847118569510) (lf 1490998) (lf 11879686285)) (node (lf 2039977) (lf 134156727763122) (lf 2039977) (lf 2039977)))) (node (node (node (lf 11208302727) (lf 139100906021037) (lf 7986896999) (lf 11208302727)) (node (lf 118207768879251) (lf 5436465225) (lf 3408183) (lf 118207768879251)) (node (lf 237585) (lf 122610245066907) (lf 131951059927056) (lf 237585)) (node (lf 11879702673) (lf 1117020816129196200) (lf 1753174) (lf 11879702673))) (node (node (lf 11476787339) (lf 1540272) (lf 8255332411) (lf 11476787339)) (node (lf 10268893321) (lf 12470512451469814947858) (lf 3490127) (lf 10268893321)) (node (lf 127005875298439) (lf 1135028616763703500) (lf 138548666662936) (lf 127005875298439)) (node (lf 133602945163411) (lf 16175194343) (lf 133057014022256) (lf 133602945163411))) (node (node (lf 96217938911371) (lf 14564270279) (lf 974911) (lf 96217938911371)) (node (lf 120409073885339) (lf 16443416725) (lf 3342691) (lf 120409073885339)) (node (lf 102816082665643) (lf 14967038111) (lf 1294366) (lf 102816082665643)) (node (lf 93696104730988573316399126) (lf 1085498367650955440) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 10403111059) (lf 15906513101) (lf 3350935) (lf 10403111059)) (node (lf 990895282651873420) (lf 8120901705) (lf 3383707) (lf 990895282651873420)) (node (lf 15906218125) (lf 127008828350631) (lf 117660227125306) (lf 15906218125)) (node (lf 94905178124558541550665754) (lf 68727597867123) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 11208417415) (lf 12684992669) (lf 7986798647) (lf 11208417415)) (node (lf 100615985488019) (lf 7583965257) (lf 3522871) (lf 100615985488019)) (node (lf 1482921) (lf 999919527894007962) (lf 85772107743256) (lf 1482921)) (node (lf 11879653521) (lf 139104396091597) (lf 1785946) (lf 11879653521))) (node (node (lf 95118293082253) (lf 1745101) (lf 139104664527069) (lf 95118293082253)) (node (lf 972861642219094152) (lf 133605361377491) (lf 3490135) (lf 972861642219094152)) (node (lf 11879653543) (lf 1826911) (lf 113260167282716) (lf 11879653543)) (node (lf 1089973376486105234) (lf 16040911023) (lf 138554706460786) (lf 1089973376486105234))) (node (node (lf 113811198828687) (lf 15638077641) (lf 1958111) (lf 113811198828687)) (node (lf 120407194820747) (lf 103367511432038939215052822) (lf 3457393) (lf 120407194820747)) (node (lf 102266125508746) (lf 729169) (lf 100067235512366) (lf 102266125508746)) (node (lf 100617260679318) (lf 111830139851395719213236274) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161436819) (lf 15906480269) (lf 3547567) (lf 14161436819)) (node (lf 87421510402190) (lf 136903762043081) (lf 3506559) (lf 87421510402190)) (node (lf 91277957943849737030778894) (lf 1071984270166769830) (lf 133053390143546) (lf 91277957943849737030778894)) (node (lf 102816351084699) (lf 136905641320661) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 1135043461982863540) (lf 1138823)) (node (lf 1237015) (lf 114912858267791) (lf 3309861) (lf 1237015)) (node (lf 2080612369) (lf 1794139) (lf 100065222246416) (lf 2080612369)) (node (lf 1071953480082833550) (lf 66528037642281) (lf 1687630) (lf 1071953480082833550))) (node (node (lf 110512261177481) (lf 4228341815) (lf 13872528070710259417176) (lf 110512261177481)) (node (lf 118209782210711) (lf 132505178579089) (lf 3547567) (lf 118209782210711)) (node (lf 30239724199943) (lf 8389369933) (lf 113259898847256) (lf 30239724199943)) (node (lf 32439284441139) (lf 1957999) (lf 131956831289446) (lf 32439284441139))) (node (node (lf 25840603766799) (lf 127008023060679) (lf 139104060407996) (lf 25840603766799)) (node (lf 50031738707987) (lf 14564368595) (lf 3375457) (lf 50031738707987)) (node (lf 1384585) (lf 6376087639) (lf 131951865233436) (lf 1384585)) (node (lf 1548469) (lf 111225898279995991730552880) (lf 1548469) (lf 1548469))) (node (node (lf 936845489248256136) (lf 50033081278475) (lf 8658034801) (lf 936845489248256136)) (node (lf 121506572230805) (lf 999917878962077846) (lf 3449251) (lf 121506572230805)) (node (lf 11611234445) (lf 1982691) (lf 117659958689846) (lf 11611234445)) (node (lf 1482905) (lf 133605898215603) (lf 1482905) (lf 1482905)))) (node (node (node (lf 1543626759) (lf 12685107373) (lf 8121147495) (lf 1543626759)) (node (lf 47832447049751) (lf 8781650092566125265038) (lf 3506479) (lf 47832447049751)) (node (lf 253969) (lf 122610379350227) (lf 119856431841296) (lf 253969)) (node (lf 11879702697) (lf 136904835915977) (lf 138552290541646) (lf 11879702697))) (node (node (lf 9597722763) (lf 4228309023) (lf 8389615707) (lf 9597722763)) (node (lf 1253401) (lf 50033618231379) (lf 3162443) (lf 1253401)) (node (lf 100617059360903) (lf 139103053766813) (lf 1245208) (lf 100617059360903)) (node (lf 133602945179827) (lf 7449927759) (lf 1982578) (lf 133602945179827))) (node (node (lf 87420906365063) (lf 963883583378350214) (lf 1007735) (lf 87420906365063)) (node (lf 120407194837147) (lf 16443449557) (lf 3514795) (lf 120407194837147)) (node (lf 32438747504683) (lf 14967070927) (lf 100066161770526) (lf 32438747504683)) (node (lf 11437512784544503578662) (lf 1085498367919587536) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 5570453523) (lf 14832738507) (lf 3187075) (lf 5570453523)) (node (lf 846763051944411276) (lf 5973401625) (lf 3391869) (lf 846763051944411276)) (node (lf 15906250925) (lf 108203214782563297027211302) (lf 131953610063926) (lf 15906250925)) (node (lf 2039961) (lf 1099011914909499570) (lf 2039961) (lf 2039961)))) (node (node (node (lf 10134610055) (lf 139100906021021) (lf 7986896983) (lf 10134610055)) (node (lf 87421443301511) (lf 7583965263) (lf 3424567) (lf 87421443301511)) (node (lf 204817) (lf 999920078253867210) (lf 133050571571216) (lf 204817)) (node (lf 16174686383) (lf 1117024664621220008) (lf 131955757547606) (lf 16174686383))) (node (node (lf 13624270987) (lf 178126521466952) (lf 8255135803) (lf 13624270987)) (node (lf 10268876937) (lf 133605092925651) (lf 3162451) (lf 10268876937)) (node (lf 819750800968704134) (lf 995415378645057692) (lf 86871887822876) (lf 819750800968704134)) (node (lf 133603213598867) (lf 16175194319) (lf 136355548954736) (lf 133603213598867))) (node (node (lf 113810124955787) (lf 15638012103) (lf 909375) (lf 113810124955787)) (node (lf 102815008776339) (lf 1761367) (lf 3359079) (lf 102815008776339)) (node (lf 102815948431499) (lf 14966972575) (lf 131951999451166) (lf 102815948431499)) (node (lf 12282388647) (lf 1085497268139327664) (lf 12282388647) (lf 12282388647))) (node (node (lf 12013723795) (lf 14027432077) (lf 3449251) (lf 12013723795)) (node (lf 990895282651824268) (lf 8120901657) (lf 3408255) (lf 990895282651824268)) (node (lf 1433647) (lf 1071984270166999238) (lf 119859250413626) (lf 1433647)) (node (lf 94905178124558541550600218) (lf 66528306159669) (lf 94905178124558541550600218) (lf 94905178124558541550600218)))) (node (node (node (lf 13355901063) (lf 16980091053) (lf 7986667575) (lf 13355901063)) (node (lf 118208171532435) (lf 7583965201) (lf 3391803) (lf 118208171532435)) (node (lf 1482925) (lf 1810525) (lf 86871619387416) (lf 1482925)) (node (lf 16174686377) (lf 139104396091565) (lf 131956025983066) (lf 16174686377))) (node (node (lf 112711552966797) (lf 14228750536) (lf 139104664395965) (lf 112711552966797)) (node (lf 1269787) (lf 133605092909203) (lf 3359067) (lf 1269787)) (node (lf 1384615) (lf 778331) (lf 117658213859356) (lf 1384615)) (node (lf 1482805) (lf 16040714415) (lf 138555109113976) (lf 1482805))) (node (node (lf 7600842263877932630150) (lf 14027399305) (lf 1949918) (lf 7600842263877932630150)) (node (lf 120409073901723) (lf 122609976631447) (lf 3482023) (lf 120409073901723)) (node (lf 1417261) (lf 12987084340327049003088) (lf 126455514972206) (lf 1417261)) (node (lf 1499317) (lf 111830139851395168316571698) (lf 1499317) (lf 1499317))) (node (node (lf 86321931657363) (lf 8707854109071898132620) (lf 3383707) (lf 86321931657363)) (node (lf 122056462254230) (lf 119311441666201) (lf 3539327) (lf 122056462254230)) (node (lf 97318524477583) (lf 1071983720075411622) (lf 136351925076026) (lf 97318524477583)) (node (lf 103366643826858) (lf 136905641320629) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 68723570860077) (lf 1117027414004367540) (lf 1204359)) (node (lf 30238247673875) (lf 113813078204559) (lf 3326245) (lf 30238247673875)) (node (lf 253981) (lf 104576584825608357357961290) (lf 102264245534736) (lf 253981)) (node (lf 1450033) (lf 136905372803303) (lf 131955220676686) (lf 1450033))) (node (node (lf 900812294652502150) (lf 4228341807) (lf 16712016089) (lf 900812294652502150)) (node (lf 118209782145159) (lf 132505178546321) (lf 3178821) (lf 118209782145159)) (node (lf 56628540203047) (lf 8389369885) (lf 117657945423896) (lf 56628540203047)) (node (lf 32439284424723) (lf 7584211047) (lf 133056342933606) (lf 32439284424723))) (node (node (lf 43433863553039) (lf 118210990497927) (lf 1139544861982818492) (lf 43433863553039)) (node (lf 87421711769747) (lf 14832804051) (lf 3440993) (lf 87421711769747)) (node (lf 1908905) (lf 6376087631) (lf 136349911810076) (lf 1908905)) (node (lf 1482901) (lf 132507192107217) (lf 1482901) (lf 1482901))) (node (node (lf 936845489248239752) (lf 1486230763086635018) (lf 1056889) (lf 936845489248239752)) (node (lf 103914386186381) (lf 999917328870719638) (lf 3506553) (lf 103914386186381)) (node (lf 15906218155) (lf 1892455) (lf 119858981978166) (lf 15906218155)) (node (lf 2039989) (lf 134156727894226) (lf 2039989) (lf 2039989)))) (node (node (node (lf 9597689991) (lf 12685107357) (lf 8121147479) (lf 9597689991)) (node (lf 47832446984199) (lf 8781650092016033906830) (lf 3522863) (lf 47832446984199)) (node (lf 1946361873) (lf 122610379350171) (lf 126453501706256) (lf 1946361873)) (node (lf 97318524493969) (lf 136905372803273) (lf 119861129461846) (lf 97318524493969))) (node (node (lf 10403029131) (lf 4228243487) (lf 8389615675) (lf 10403029131)) (node (lf 5972893719) (lf 63228026216531) (lf 3359055) (lf 5972893719)) (node (lf 127005875364007) (lf 139103053717661) (lf 131951596797976) (lf 127005875364007)) (node (lf 133603213615283) (lf 7449927727) (lf 2031736) (lf 133603213615283))) (node (node (lf 96217938927759) (lf 1035941177416278150) (lf 1007679) (lf 96217938927759)) (node (lf 102814874558611) (lf 16443482325) (lf 3539297) (lf 102814874558611)) (node (lf 32438747488267) (lf 14967070879) (lf 113260301500446) (lf 32438747488267)) (node (lf 11437512784544503578646) (lf 1085498367919587504) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 10134659219) (lf 15906480331) (lf 3293443) (lf 10134659219)) (node (lf 990878240020267148) (lf 66526426882073) (lf 3416479) (lf 990878240020267148)) (node (lf 12684992653) (lf 128108608643271) (lf 133053121708086) (lf 12684992653)) (node (lf 1116992775226982552) (lf 133605831098546) (lf 1116992775226982552) (lf 1116992775226982552)))) (node (node (node (lf 11208351879) (lf 12685058205) (lf 7986896951) (lf 11208351879)) (node (lf 118208171548823) (lf 5436465169) (lf 3473719) (lf 118208171548823)) (node (lf 160532187676712) (lf 999920078253867162) (lf 136349106503696) (lf 160532187676712)) (node (lf 11879686289) (lf 68727060930637) (lf 133055269191766) (lf 11879686289))) (node (node (lf 11476885643) (lf 1679561) (lf 2072701) (lf 11476885643)) (node (lf 14563877013) (lf 118211795902611) (lf 3359063) (lf 14563877013)) (node (lf 1035923583082487942) (lf 1135028616763703452) (lf 95667980976156) (lf 1035923583082487942)) (node (lf 837769598330101906) (lf 16175194287) (lf 138554572243056) (lf 837769598330101906))) (node (node (lf 96217938911367) (lf 13490512009) (lf 778303) (lf 96217938911367)) (node (lf 120407194820755) (lf 103367511432038939215151174) (lf 3457383) (lf 120407194820755)) (node (lf 102816082649227) (lf 1004422578034032798) (lf 136350046027806) (lf 102816082649227)) (node (lf 12282388631) (lf 1990771) (lf 12282388631) (lf 12282388631))) (node (node (lf 12013756563) (lf 15906611405) (lf 3482023) (lf 12013756563)) (node (lf 17044242358287) (lf 136903762043093) (lf 3441023) (lf 17044242358287)) (node (lf 91277957943850287122169870) (lf 1071984270166999206) (lf 1523770) (lf 91277957943850287122169870)) (node (lf 94905178124557991190806554) (lf 68727597867061) (lf 94905178124557991190806554) (lf 94905178124557991190806554)))) (node (node (node (lf 13356032135) (lf 16980091037) (lf 113643749955258445950943320) (lf 13356032135)) (node (lf 118209782145171) (lf 114912858316945) (lf 3506491) (lf 118209782145171)) (node (lf 12081004712) (lf 8389369947) (lf 95667712540696) (lf 12081004712)) (node (lf 16174686353) (lf 139104127393965) (lf 136354072559706) (lf 16174686353))) (node (node (lf 918828891648401546) (lf 1630279) (lf 139104597410012) (lf 918828891648401546)) (node (lf 32437673631771) (lf 981902380739747986) (lf 3391835) (lf 32437673631771)) (node (lf 15637749927) (lf 778327) (lf 119857237147676) (lf 15637749927)) (node (lf 1482931) (lf 1080995317645164718) (lf 1482931) (lf 1482931))) (node (node (lf 792713258540826760) (lf 15638143177) (lf 8658067577) (lf 792713258540826760)) (node (lf 120409073868939) (lf 999917878962176198) (lf 3424627) (lf 120409073868939)) (node (lf 4094009387) (lf 23757373539) (lf 1425454) (lf 4094009387)) (node (lf 1499305) (lf 134706483716307) (lf 1499305) (lf 1499305))) (node (node (lf 117108525703317) (lf 44535523139655) (lf 3408159) (lf 117108525703317)) (node (lf 122056462254222) (lf 136903762043033) (lf 83572547584016) (lf 122056462254222)) (node (lf 792729753094504590) (lf 1908841) (lf 138550948364346) (lf 792729753094504590)) (node (lf 103366643826842) (lf 139104664576213) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204363) (lf 68723570860061) (lf 1135043461982617780) (lf 1204363)) (node (lf 30238247673863) (lf 131405532684431) (lf 3326251) (lf 30238247673863)) (node (lf 2080579601) (lf 104576584825608357357961242) (lf 113259361976336) (lf 2080579601)) (node (lf 11879702701) (lf 132506789404873) (lf 133054732320846) (lf 11879702701))) (node (node (lf 1138699) (lf 4228341791) (lf 136905574121688) (lf 1138699)) (node (lf 6715326495144419672198) (lf 941365585509941392) (lf 3293509) (lf 6715326495144419672198)) (node (lf 100617059377319) (lf 139103053766869) (lf 119856968712216) (lf 100617059377319)) (node (lf 63225878470707) (lf 7584211023) (lf 136354877866086) (lf 63225878470707))) (node (node (lf 43433863667727) (lf 127008023109831) (lf 1056891) (lf 43433863667727)) (node (lf 87421711769739) (lf 16443416787) (lf 3473761) (lf 87421711769739)) (node (lf 15637749897) (lf 6376087583) (lf 138548935098396) (lf 15637749897)) (node (lf 2007221) (lf 132507192107185) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 113263389532298) (lf 1056881) (lf 1204243)) (node (lf 121506572230797) (lf 1777753) (lf 3187075) (lf 121506572230797)) (node (lf 12685025453) (lf 57731273252903) (lf 126456051843126) (lf 12685025453)) (node (lf 1384601) (lf 134156727894194) (lf 1384601) (lf 1384601)))) (node (node (node (lf 10134560903) (lf 16980091067) (lf 8121147447) (lf 10134560903)) (node (lf 87421443301523) (lf 1712209) (lf 3359031) (lf 87421443301523)) (node (lf 237593) (lf 121510733439131) (lf 1179664) (lf 237593)) (node (lf 132503030849705) (lf 1080992019110232232) (lf 126458199326806) (lf 132503030849705))) (node (node (lf 10403045515) (lf 1548465) (lf 8255332443) (lf 10403045515)) (node (lf 10268893333) (lf 50033618214931) (lf 3457359) (lf 10268893333)) (node (lf 127005338427527) (lf 139103053652125) (lf 136349643374616) (lf 127005338427527)) (node (lf 133603213631667) (lf 7449731119) (lf 2064508) (lf 133603213631667))) (node (node (lf 113810124972175) (lf 14027399367) (lf 974959) (lf 113810124972175)) (node (lf 102814874558603) (lf 14832803989) (lf 3309923) (lf 102814874558603)) (node (lf 1342097980676988938) (lf 14967038159) (lf 119857371365406) (lf 1342097980676988938)) (node (lf 11437512784544503480342) (lf 1085498367919390896) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 10403094675) (lf 14832771277) (lf 3326211) (lf 10403094675)) (node (lf 990895282651873428) (lf 8120901717) (lf 3359103) (lf 990895282651873428)) (node (lf 15906349229) (lf 131407143526599) (lf 136351656640566) (lf 15906349229)) (node (lf 1531963) (lf 2007157) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355835527) (lf 16980091061) (lf 7986798679) (lf 13355835527)) (node (lf 118207768879239) (lf 7583965261) (lf 3506487) (lf 118207768879239)) (node (lf 1417385) (lf 990912328639266970) (lf 138548129792016) (lf 1417385)) (node (lf 16174686381) (lf 68727060930605) (lf 136353804124246) (lf 16174686381))) (node (node (lf 13624369291) (lf 1745097) (lf 114852675792889672658288700) (lf 13624369291)) (node (lf 14563877001) (lf 133605361361107) (lf 3424599) (lf 14563877001)) (node (lf 7046766631) (lf 1135028616763637916) (lf 102265050841116) (lf 7046766631)) (node (lf 1089971177462849682) (lf 16040911055) (lf 136355683172466) (lf 1089971177462849682))) (node (node (lf 113810124955783) (lf 14564335817) (lf 115457138689183988937637950) (lf 113810124955783)) (node (lf 102815008776331) (lf 103367511432038939215151126) (lf 3375473) (lf 102815008776331)) (node (lf 95669055742090) (lf 761937) (lf 138549069316126) (lf 95669055742090)) (node (lf 12282290327) (lf 64329148424243) (lf 12282290327) (lf 12282290327))) (node (node (lf 14161240211) (lf 14832738445) (lf 3514795) (lf 14161240211)) (node (lf 86441664369572064459407374) (lf 119311441764505) (lf 3473791) (lf 86441664369572064459407374)) (node (lf 91277957943850287122137102) (lf 1044962122311188646) (lf 131953878499386) (lf 91277957943850287122137102)) (node (lf 103916399648923) (lf 139104933028083) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 92919001391241) (lf 139100905906333) (lf 13872528070710259515496) (lf 92919001391241)) (node (lf 100615985488007) (lf 114912858284177) (lf 3522875) (lf 100615985488007)) (node (lf 1368103) (lf 6241869853) (lf 100065759117336) (lf 1368103)) (node (lf 8855234388183685070992) (lf 131957301805228) (lf 138553095848026) (lf 8855234388183685070992))) (node (node (lf 918828892453707914) (lf 56630687948871) (lf 139104597409980) (lf 918828892453707914)) (node (lf 50031738724379) (lf 1089990970819895442) (lf 3490139) (lf 50031738724379)) (node (lf 1450153) (lf 778319) (lf 126454307012636) (lf 1450153)) (node (lf 12685058227) (lf 1974385) (lf 12685058227) (lf 12685058227))) (node (node (lf 936828446616682632) (lf 15638012041) (lf 8658067569) (lf 936828446616682632)) (node (lf 8043492070650799079562) (lf 999917878962176150) (lf 3375481) (lf 8043492070650799079562)) (node (lf 11879686315) (lf 23757471843) (lf 131953073193006) (lf 11879686315)) (node (lf 1499289) (lf 134706483716275) (lf 1499289) (lf 1499289))) (node (node (lf 954862087250813074) (lf 100949364644900102929465414) (lf 3522847) (lf 954862087250813074)) (node (lf 122056462221454) (lf 1117012018962530504) (lf 85771570872336) (lf 122056462221454)) (node (lf 1071953480082866342) (lf 66528037642343) (lf 119860592590926) (lf 1071953480082866342)) (node (lf 103366643761306) (lf 139104664576181) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f61d283a70b01 0x156a2dfc2570475 0x157a2adc5a30752 0x156e2ad83a5075a) (w 0x8ea269c4f109a5 0x138c26242fb85f6 0x102c20e44c589c2 0x13bc22b441d86fe)) (q (w 0x13c426f447b88f6 0x157e27884c289c3 0x14022e0c4f109dd 0x13522e1c5530536) (w 0x170426f44d588ea 0x1386270848e8b83 0xa2e14582690b7d 0xa7614e829f0475))) (q (q (w 0x11fa14fc4c50841 0x13e422b447f88f2 0x13e604b82e2898b 0x163e205840d0b1d) (w 0x163c2d384170b2d 0x103420d856e8b1f 0x165c20785628b8b 0xa2c14645638b8a)) (q (w 0x102c20785668517 0x15bc20c85a68b8b 0x6cc004456f8b8a 0x17160e384068b4f) (w 0x171e127825705c5 0xfa22e4c1bd0369 0x78c08e45cb87ee 0x173e1c684268b9b)))) (q (q (q (w 0x3ea2e8c09501fd 0x16407e45d3812a 0x175e10e85568bab 0x12ba264c4cb0991) (w 0x132c25844af89b6 0x472245c48b0963 0x11cc24945d9842e 0x124e067800888e7)) (q (w 0x13c425d45db819a 0x15cc215857c8977 0x127623b849c8bbb 0x12fa24dc4ed0935) (w 0x11c4254449d893a 0x115a238c4850466 0x5ac118448589ea 0x173227ac21b0886))) (q (q (w 0xbdc17d45df83ce 0x11ac255826485f7 0xb72132c233094a 0x11d4244446b8572) (w 0x178602980088957 0x123a2f1c0d90011 0x6840f8448f89e2 0x11de23b84968bcb)) (q (w 0x12d225bc4e3096d 0x179e26f84b589e2 0x17a62c4840f0ac1 0x115c24484db09ed) (w 0x123623c848c8913 0x86c26dc1870461 0x17b6194823a8bd7 0x13aa2f7c4b50985))))) (q (q (q (q (w 0x62c08e45f189da 0x17d602980fc8be7 0x10da2fbc1870239 0x79c08e45f98852) (w 0x152c20785548bf7 0x17fe02880fc8bfb 0x34c300c08f01f5 0x18160c585f68c07)) (q (w 0x22303c2090239 0x116a304c0d701a6 0x126c248460b8746 0x183e1fb83e68c1b) (w 0x12b2308c0d501f5 0xa0426184ad89e2 0x184e27684bc89e3 0x155230ac3f7084d))) (q (q (w 0xe241bc461788ca 0x65c11846198252 0x166230ec21b0c37 0xda230fc5750866) (w 0x38c040462186fe 0x1542037c06f059e 0xad416f40818682 0x11942d942b585ee)) (q (w 0x6a40fd434188ce 0x9741e846238412 0x11d426c462584ae 0x16a41d4855c88eb) (w 0x45c08d81ec89b3 0x7fc03a81b68c4f 0x1372315c1fb0c53 0x9c41d044dd89c6)))) (q (q (q (w 0x1242271c3d1079a 0x15c2f0449189da 0x8860e182208bc3 0x1642316c4df0845) (w 0xcfc2c1462f867a 0x28404d80088c63 0x178e05085e28c67 0x18d60de81c303f9)) (q (w 0x7f4100816102ad 0x11a627384688403 0x120608a80010902 0x155231bc2f30841) (w 0x166231cc55707e2 0x11e424f463b8676 0x127e02b80fe88f3 0xf341e78259054d))) (q (q (w 0x183630681ca854f 0x1012193c3270bd9 0x83c0ff45ed8596 0x18fe0e084408c7b) (w 0x602320c37f0b51 0x1102321c16102ce 0x69c0f84645842e 0xf261e4839e8c8f)) (q (w 0x12ca324c2cd0885 0x162a259c4a509ce 0x15400444e787e2 0x193610784408c97) (w 0xa361db82470519 0xe42327c2c90475 0x19461e583cf0282 0x8ea248c4910979)))))) (q (q (q (q (q (w 0x5141c74653858a 0x4ec09a438f884e 0x195e0e182308cab 0x1840cc802500bd) (w 0x11a425246598092 0xd82234c2330002 0x69424044a58772 0x72420341a38346)) (q (w 0x12941f341a58876 0x8c409f81ec8cb7 0x197e02480fc8cbb 0x762330c21901e5) (w 0x82c0ff4663835e 0x11c623881148ccb 0xcda011c0230475 0x13e219ac3350472))) (q (q (w 0xb341f2433785f6 0x199e0a2842689f3 0x19a6172825105bd 0x9ae18c826b0629) (w 0x181231bc40f0c6d 0x13b423e466b83b6 0x115c2e0842088fb 0x19b620483f10b83)) (q (w 0xc14337c61309e5 0xcec230831d08ae 0xc1c24881cc860b 0x10cc11182ad034e) (w 0x96412783788923 0x19ce0b7843c8ce3 0xc54189803704cd 0xe8613a83a08ceb)))) (q (q (q (w 0x12f233bc19b0799 0xaac234447d88fa 0x5ac1d042ab855e 0x7ea157c3d10796) (w 0x1462234c1c10392 0x92081c4fd0206 0x12f60328061001a 0x19e61a7824705c9)) (q (w 0xa2601b802f0511 0x3f233dc1af07cd 0x11dc25c467d8196 0x115a33fc1cd08ef) (w 0x13b4279468189e6 0x8ca275c45709d6 0x8ac2ac44a98952 0x2c6058805c89db))) (q (q (w 0x13be277855f06b5 0x13ea25cc4cb0971 0x115c0fa84f388f2 0x1266251849883eb) (w 0x128e22b81cd09f6 0x6e16e801b05bd 0x24c07f800d0171 0x6c12682dc801b)) (q (w 0x157e1c284268ab3 0xc22341c3f70879 0x17bc1ad46858182 0x129c11945ef85b2) (w 0xfb40e08406894f 0x13bc22b468787ca 0x8ce259823289df 0x115a259c4cb097d))))) (q (q (q (q (w 0x22c0e644bf89e6 0x12fe25f81f08997 0xc1a276c4ed0a91 0x7f2279c4570cde) (w 0xd6a2a4c0c9041a 0x1cc07d466f8636 0x1a2e12382dc8d13 0x3ec346c02f01fd)) (q (w 0x8f4140468f88b2 0x69616681a48d23 0xad220ec4630839 0x119431b42b58122) (w 0xc1621583048c6f 0x12422f7c33d0bdd 0x11b400044918826 0x6237800088db))) (q (q (w 0x115a08ac4830229 0x13dc22b446f89f6 0x11b6260846c88af 0x121a241c4c1094d) (w 0x128400044878942 0xf2613883c88003 0x1722248c3430921 0x9d41e744a183aa)) (q (w 0x130601a8156894f 0x13de21085e705ad 0xfb227cc2c509f1 0x116a27dc3e7058e) (w 0xfe42af45e78762 0x3f401580ec87f3 0x864118455f818e 0x1a5620383e88d27)))) (q (q (q (w 0xfa234bc1970239 0xe1415746998552 0x1a6e1078442855f 0x10da34ec24905c9) (w 0x22427b469f89d2 0x1a860f4811c89ef 0x26400446a383ca 0xb5a353c09f0d4b)) (q (w 0x5400446a98112 0xce01980088d57 0x472356c04b01fd 0x65c0cd86af842a) (w 0xe5c1ca84708d63 0xe5e1058230872b 0x7740cf4471832e 0x1ad600b82e48d67))) (q (q (w 0x13ba119c2330561 0x8ea158c3a70526 0xdca277c32d065e 0x1ade12183b1070e) (w 0x2ec35cc2a9060d 0x1af60ce82308d77 0xf2e129824f0795 0x9661e782590799)) (q (w 0xf4235fc09505c5 0xacc1f246c1833a 0xffc1f346c387fa 0xa400580008d8b) (w 0x472000c28104fe 0x29434e400b8332 0x9fe12182dc8053 0x1a761bd825306e9))))))) (q (q (q (q (q (q (w 0x7fa363c24905c5 0x8fc16a46c9819e 0x1b2e05086c685ab 0xdd41b9801d0265) (w 0x7640de81b8803b 0xdce04f81310373 0x1a42157c3b1055d 0x8ea348c2e30082)) (q (w 0x16fa17ac2f905ea 0xb522dfc2c904de 0x47216ac411055a 0x5a407946cd8436) (w 0x1b461cd843e8d9f 0x1b4e11d83990d05 0x1aa236ac04f01f9 0xfc42fc46a985d6))) (q (q (w 0x176610d85d88bf3 0x110236bc2370665 0xdf41bc46d98bb2 0x8c40ca85de8db7) (w 0x131425983088dbb 0xaec04e82de8dbf 0x1b860b5811c813b 0xb7a371c19b0239)) (q (w 0xdc07e46e58576 0x1b9e10c85fa806f 0x19da0dfc1bf0369 0x11f407b46778712) (w 0x1ba60ca85cc88fb 0x19e2375c2c3057d 0x4ca376c07700e2 0x8e41cf41398272)))) (q (q (q (w 0x1bbe10c811c8473 0x1afa378c2ad05ad 0x169c0fe46bf85f6 0x1bd604c80fa8de7) (w 0x10fa37bc3ff0881 0x65c37146f987fe 0x7ce23c81f28dc7 0x10fa248c0890921)) (q (w 0x13c07f46fb82d6 0x1bfe00c80088dfb 0xc1a380c15f02ad 0x13c41ad4703817e) (w 0x1c160c8818289e3 0xe561c083830729 0x4e2342c4330d09 0xdd209cc01502f6))) (q (q (w 0xc4004417b8252 0x7f40ff80730026 0x1aba383c0fb01fa 0x65434946af8432) (w 0x51c12f84bc8e13 0xfec1f3414780ca 0x82c30344bd835a 0x7fc03a81fa8c0f)) (q (w 0x1bc620986f08e17 0x6d2386c6eb05c5 0x1c3e1f683e50382 0x3f2388c1650239) (w 0x18422f1c0ff0bc6 0x94412646118136 0x1c4e15c83ec849b 0xae41f281c107d9))))) (q (q (q (q (w 0x7040da83ec8383 0x18340f841c18572 0x183604d80fa83e3 0x3f238ac24706f5) (w 0xcac07840d981b2 0x18bc30885e08e2f 0x18c419c80810c76 0x18ec31786110bc6)) (q (w 0x6e2040c0810672 0x9d419945e18caa 0xf622f1c441087e 0x69c0e543d9834e) (w 0x97412982e28c5f 0xb7c00b824c8c63 0x540dc424d85ca 0x5c1bd45e18bc2))) (q (q (w 0xfbc20e463b802a 0x1140238500883b 0x153402185068cab 0x8fc14040438caa) (w 0x8b4114854a8cab 0x5fc0b081588e33 0x15cc11185648e37 0x1c7e06a86008e3b)) (q (w 0x1aaa390c1df0ad1 0x1aae0c0817f005e 0x79c0f183970239 0x1c8e028864a872f) (w 0xe5c39082230ae9 0x79c0f185f68e43 0x1c6427645f78e42 0x8a6114856889db)))) (q (q (q (w 0x157224fc353093d 0x77c2fb82298452 0x1c660a8811c8bef 0x1c860ff870b0d55) (w 0xb1415f472582a2 0x13ec2e2430f861e 0xed40bf472787ce 0x1cae02c81348e53)) (q (w 0x1caa396c0ff093e 0x1a74125472b802a 0x1cc60e181fa8e5f 0xaf2399c2110c55) (w 0x19242024735858a 0x1cde03a81d88c93 0x1ce60a8864303fd 0x100a398c1bd0e61))) (q (q (w 0xa6c2c244038c92 0xc7c2a34649852a 0xa4126473b863a 0x28c1a880fe8e7b) (w 0x1cae33c872a8e7f 0x14d629a810f0a39 0x1d06290810f0a6d 0x17dc0628535044a)) (q (w 0x4ec395824d025a 0x1dc03a81d90e7e 0x1cae05183510012 0x1cfe2a282f30a31) (w 0x1caa3a1c2250ab9 0x1a3605183510d1a 0x3ea395c6310721 0x1a3634683510146)))))) (q (q (q (q (q (w 0x51431883b10725 0x7641f1837706f6 0xdcc09880290492 0xa600280a306a2) (w 0x1484318c1130a09 0x1a4e349811c8e8b 0x116c08e81970779 0x1cf415c80e10d26)) (q (w 0x127c07f80fb00aa 0x1400183510372 0x1a340ee81db0052 0x5407f40298146) (w 0x1a3405183510052 0x88c2b4402983c2 0x88e01485750373 0x1832346c31f0a6d))) (q (q (w 0x2843044693818a 0x88c1a880ff01fa 0xd44069860c8e7b 0x1834391873c8c1b) (w 0x192c07f473d8446 0x12402580088c97 0x1cf40f082288e8f 0x1d2e0ed811c8e93)) (q (w 0x4c41b0474d83ba 0x1d3e0d786630e4e 0x1cec29e83250b3d 0x139e2738586864b) (w 0x144e28b83f10a25 0x67c0e383c7087d 0xafc331862703da 0x36c17282e30586)))) (q (q (q (w 0x3ec0258017002a 0x18341a880a101fe 0xc40ff42c3827e 0x116a3a8c0d701fa) (w 0x8c43a880090586 0x1cf41a885f7041e 0xb0e111860d0e92 0xb94171874f0dd5)) (q (w 0x1d242fb87310cba 0x3fc00b82c30c1a 0xd4405080fb01b6 0x1c0411842c38446) (w 0xc39e82c30dd7 0x1d261d883608587 0xb0c0fb81d90451 0x28407f80fb002a))) (q (q (w 0x7de111873d06a2 0x35c07d80a30451 0x7dc1a8860d0012 0x4720fbc2230e7a) (w 0xb0e09f822382be 0xfa39ec3f7087d 0x9ce02e806304e6 0xaae13182610555)) (q (w 0xe7a3a7c5f70a55 0x1d4e220843f04ea 0x8ac2a84755838e 0x4ec0c147578ad2) (w 0x1ce4104811d0316 0x3e422c807303fa 0x17ca069c0d301fa 0x116411887390c6a))))) (q (q (q (q (w 0x834391822901fa 0x15022f9c2290192 0xfbc34c4739821e 0x17cc39c874e8d33) (w 0x143a069c22901a6 0x1343a785f38226 0x34e3ab822901a6 0xcca39cc2090ea9)) (q (w 0xb34277826f064e 0xf0e1d483c28e9f 0x1d3e21f874f0885 0xe161c283b10799) (w 0xe42381c4330e05 0x1d561e783d30762 0x8ea3acc4c10c69 0x9741c942a5854a))) (q (q (w 0x153a212c425028a 0x122c0bb475b863a 0xbb617684f68917 0x16ea27bc3b708b5) (w 0x1b7a3aec46108ca 0x14ba36fc225017e 0x165a3afc2e905d6 0x14923b0c5550052)) (q (w 0xbcc28d476385e6 0x1d7c3b087630052 0x6e411381ef03c2 0x26439b86f48053) (w 0x1d7c3b185968e6f 0x146c17985548ebf 0xb7412985588ec7 0x1d9e11385508ecb)))) (q (q (q (w 0x1da62c882eb0a55 0xa2018c03102fd 0xe541e040298bee 0xc60188182872b) (w 0x110c01682790079 0x60a077c0ef01e6 0x157209ec141027a 0x4a408e4141845a)) (q (w 0x65400543c186c2 0xea41ca83c28017 0x1c5e0658716872b 0xc3a1e4c16b0791) (w 0xd24235430f80ee 0xa361a7828c88d7 0x1a2a33bc3b10ced 0xd1c342468b869e))) (q (q (w 0x18661d88618868f 0x19f2342c3530da9 0xd44308467d869a 0x17e622e85f88c23) (w 0x1ab21a1c3430de1 0xd3438f46d58126 0x1c561db87148de3 0xb52354c41b0d51)) (q (w 0x141b942d5868a 0xdce1a886be868b 0x1cb235fc11b0e71 0x106c176471f86a6) (w 0x1966001865885db 0xac2336c45d0cd9 0x10cc36f42b188ce 0x1cb6231862c8dbf)))))))) (q (q (q (q (q (q (q (w 0x19b2354c33d0d51 0xcfc158466d8852 0x1ce60b2839e8563 0x8fc14a80450501) (w 0x101c1f3433d867a 0x4c35a476b89f6 0x1db600c80fe8d6b 0x5fc018816502b1)) (q (w 0xdac268835e82b3 0x12d4269800105aa 0xd6c2f784c3095a 0x115422984510892) (w 0xb5610c874c8003 0x76c0dc435f8462 0x4b40f0839086d7 0x5bc0bf83cd04b2))) (q (q (w 0xdac08e81b902c2 0x1d0c0dc81dd0462 0xdac1da855c86d7 0x7840dc436b844a) (w 0x12d606286f48723 0xe4a268c0350d55 0x14522f7c3750d3a 0x8c234ec52f0226)) (q (w 0x1d34355c17f02c2 0xd40be476f8372 0x6e20bec05101fa 0x1cdc0be864b0d4e) (w 0x15443b784590372 0x31c07e417d844e 0x1a9e39180fe8c97 0x1440c0803501f1)))) (q (q (q (w 0x14635384590012 0x163410d82190e75 0x8642a3458d823a 0x474087831d0436) (w 0x163411f85230afe 0x134c264836906b6 0xdfc211872d09ca 0x115422984510892)) (q (w 0x4b42d043698462 0x15121bfc1b902fa 0x14bc08e8219021e 0xe44014837f06d2) (w 0x7dc0ed85f7023e 0x4b409381d70e3e 0x1d9c1a681b902fa 0xc94000437f8462))) (q (q (w 0x47411f821b0432 0x16142d185930b36 0xa41a6823106fe 0x144033871f023e) (w 0x1d9c0ed81d703ee 0x6e4093812b025a 0x164a000c36b02fa 0x115422985850caa)) (q (w 0x1d8432a858880cf 0x1154229806706d2 0x47c014822703de 0x14407d80d50e3e) (w 0x4b42fb81db03ee 0xdac1c881270256 0x75c00080ff0082 0x19e0be87670372))))) (q (q (q (q (w 0xd6c192821b0e99 0x112403384ad0986 0x31406a802908aa 0x4095805101f6) (w 0x5f43b381b903ae 0x5f409685a10462 0x5b411840018372 0x1444014c04d00c2)) (q (w 0xa3c2c2811d052a 0x141c014811c80a3 0xa3c02882930536 0x4b4093871f03b6) (w 0x40dc817d03ae 0x8942ae836b0ece 0xa6397837a8003 0x1d0c000866b0371))) (q (q (w 0x14616382de8003 0x22033c4710e99 0x74c0fd40cd819a 0x64c39481270c0e) (w 0x5443a641278eae 0x15d2093c757024e 0x49e093812b8002 0x188c0bec4c103f9)) (q (w 0x1c9a0dcc2090236 0x5042a841d7835e 0x8b42a84127824e 0xe6c20186d08283) (w 0x8960b281fa83ef 0x472113c1af03f5 0x100c21f42c783ba 0xb94128864e86d3)))) (q (q (q (w 0x944180436b85be 0xda411c840486f7 0x5ac1b442398ea6 0x17e21c8c23906ff) (w 0x112622e842909d6 0x10de1838699086d 0x131423d84b309d2 0xd2422d44558856)) (q (w 0x10ac23d869e8983 0x13961a7845a89a7 0x1102274c1a70399 0x4942b044eb8ce6) (w 0x2f429e458d8b02 0x83c0fd40bd8182 0x188e107843e8bf3 0x15d2327c6530035))) (q (q (w 0x10642d246538862 0x195630e86a28b4b 0x1504088810f09f9 0x18be000862e8ce7) (w 0x1a6605f80c10a65 0x1a7e179846506b5 0xc52353c1250c5d 0xd2415c826b06d6)) (q (w 0x93c12b846a84d7 0x11ae00084be84af 0x3ea25fc1ad0d89 0xab41ec46d18026) (w 0x1c7e1d7858287b3 0x5fa391c1910461 0x8c20e9c1fb03a6 0xeac1404729832a)))))) (q (q (q (q (q (w 0xc84241472d847e 0x31430043218646 0x120e02680fc8647 0x197a014c63b0051) (w 0x7cc2374601818e 0x23c06280f883e7 0xfb427d82bc8c77 0x17c4309843689f7)) (q (w 0x78c3738230886f 0x45619081148be3 0x1492190c6430441 0x13ba292c5090226) (w 0x197e1cd844304b2 0x1c0a35cc6130d71 0x10c432346e7863e 0xfdc22046478002))) (q (q (w 0x189413a823a8e5f 0x3d40e8473b879e 0x4840d140f582f2 0x4860a5814d0246) (w 0x7c2091c2f106b5 0xff4220414b8002 0x7c6164873a8347 0x10da178c2170369)) (q (w 0x1794216831d0182 0x10de21680010182 0x10fa151c2a30549 0x1d3a0e1c1c70386) (w 0x165212cc3cf04b2 0x6ac36242a58812 0x165621585988357 0x16de20684130b6d)))) (q (q (q (w 0x7fa0aac1550d91 0x104c2b645e582ca 0x10a42d546c58836 0x5bc0b383848d93) (w 0x1cee20d84a2870b 0x143a3a1c3fb0239 0xba42d646498c92 0x16562ca85ae8ec3)) (q (w 0x16aa269c31d09a5 0x8441124767885e 0x46c0b28628844b 0xc5e03c83168c53) (w 0x17920bec17d03f5 0xea42c242118422 0x8441b445e5875e 0x8460fe811d035e))) (q (q (w 0x145e28b831d0a15 0x1cb23adc75b0aad 0x1542245c1250916 0x684235472d86a6) (w 0x1dc6216859e8edf 0x472112c2250239 0x5f2112c2250c52 0x1d9c2cc4629835a)) (q (w 0xc00280de8ecf 0xcbc1ce844281bf 0x10cc3b84773843e 0x10540d3846a8ee3) (w 0xa622c80288eeb 0xa962db82a50b2d 0x15a2091c2910245 0x1f407945978836))))) (q (q (q (q (w 0x69c15683da8b6f 0xf340b784e287b7 0x16bc18e85988eef 0xf9c03c85c88ef3) (w 0x10442b3477b87ca 0x16942b64411882a 0x41429b44118822 0x194c2d545678aa2)) (q (w 0x15a435385a08adb 0x121423985ab0aea 0x1696208871f0ada 0x896107822506d1) (w 0x16b20fbc21b03ed 0x8942d2865388ca 0x15740f581e703c6 0x1a9e0828550844b))) (q (q (w 0x107a3bec4290b5d 0x4741f884710c82 0x137c2d685a10b5e 0x894208871f08f6) (w 0x7ac2d281e303ce 0x16ac112877d0aba 0x107e23085ae8823 0x8c2112c2250822)) (q (w 0x8740f3843f0dc2 0x1b9c1f7854103c6 0xd442c882ad07b2 0xf662b484150aea) (w 0x143a208c1950239 0x11ac08582030dba 0x69c1ec85510182 0x184c24284dd0aea)))) (q (q (q (w 0x15b42b484150d02 0x154404584e887b3 0x16641a4834d0b22 0x121423983d90117) (w 0x1c7c2ba8569082a 0x15921ecc55d0ada 0x1b1420a85910692 0x1cec046846c8b4b)) (q (w 0xd7413180c3099e 0xab41ed8305060e 0x1a04309848509ba 0x2c11840c3834e) (w 0x191c08582030a1e 0x16441a885510182 0x16bc3bc81e30186 0xc0c2ba85690b06))) (q (q (w 0x157438f86810936 0xf642b6822506ca 0x2c20a85688017 0x15d404585688017) (w 0x157438f848508e6 0x2c2d2800b0ada 0x78c1bf85de8017 0x2c107823103d6)) (q (w 0x4740f485ac8117 0x80c104820b0892 0x57c2ef40c38b5e 0xc1c05d823103fe) (w 0x8961a88591055a 0x78c0ba81490c55 0x11c182c231030a 0xc7406182250aa2))))))) (q (q (q (q (q (q (w 0x11bc24686810c26 0x15a420a85af0852 0x41410685408187 0xd342a88047060a) (w 0x11bc24680c30b32 0x160c2d784150852 0x2c045871f0ad2 0x16b2005c5ab0aba)) (q (w 0x22e2d785a90caa 0x30e233846508c2 0x1a5c118400b8016 0x78c182c6cd044b) (w 0xba42e0435d83ce 0xdfe082854086cb 0xcf428743d98aa2 0x47219ec5830b42))) (q (q (w 0x78c19581e709ea 0xd6a1edc3d90c3e 0xc6c32484498ec2 0x47411884f5032a) (w 0x130c0f381e30bb2 0xd740f5856308f6 0x157438f83510b22 0x11b610d85de86bb)) (q (w 0x133e2ce840f0ac9 0x13761ae821d07b1 0x15442b2c10b0a1d 0x190608e81950b4b) (w 0x8c4362c1e703c6 0x16b21aec35d09ba 0x13fa26ec2e903d6 0x1b362a881050216)))) (q (q (q (w 0x79c2ec86e90461 0x187c1a683da8dbb 0x85c3a9435d86ba 0x119404543db8236) (w 0x10d41ae84670117 0x1644022848a86bb 0xd442b485a10a1e 0x192438f85830b4a)) (q (w 0x97c00c80b88917 0x17bc21283930266 0x1bc1ef848b003a 0x5ac33285f90c46) (w 0x11c427a819502be 0x79c0f185df030a 0x157422c823103d6 0x18a4371401d841e))) (q (q (w 0x74005425f832e 0x7241f3401d86ba 0x11ec26184488393 0x16442b1861f064a) (w 0xf641aec351069a 0x5bc1e7828f0e3e 0x4740cb82310432 0x11640f581e703c6)) (q (w 0x15d21efc01d0aba 0x107c1ef4425885a 0x16c31d43df803a 0x16d220fc005000e) (w 0x16da224c46708c2 0x6d41f482bd058a 0xb4416680f2857b 0x5a420f82bd0b8a))))) (q (q (q (q (w 0xd34377811d032a 0xaf60f385f103c6 0x4cc125837906c1 0xdf402580210ef6) (w 0x108c030806507de 0x8c4110816d06ca 0x187c23d84df08b2 0xba42ae871f069a)) (q (w 0x19240f386e903ce 0xaf41ae85ad051e 0x1644005855d0e3e 0xf7c22481eb0ac6) (w 0xc340794021803a 0xc2c07842bd81d6 0x1ec0da86950622 0x8bc0b482bd00fa))) (q (q (w 0x78c2f881e7023a 0x2c01083d906aa 0x1682010c01d03d6 0xf0c1be836706f2) (w 0x47c140823d0b52 0x123425781770b06 0x11ec237845709ae 0x17f203dc71f08b2)) (q (w 0x1924021807b0aca 0x6140f3811d032a 0xd4422481e30be2 0xd441ec83490c3e) (w 0xf7c2ae81eb0042 0x82412f4021803a 0x2c23885fb0cae 0x1d842c8400b8042)))) (q (q (q (w 0x7fc064832506b6 0x82c0ca815f0c92 0x158c23d84c30bbe 0xd342ca839703d6) (w 0x1f6224871f06a2 0x157403e86c5072d 0x2e00e800b0042 0x7608c811b033d)) (q (w 0x2e2fb81df0015 0x1772010c4310ee9 0x10b42dc407d8ee2 0x10a42bc425f8862) (w 0x7fa12fc25f0afa 0x1cb215ec1490176 0xb4600586af06fe 0x8c2185c10b0a29))) (q (q (w 0xb441a981e30c82 0xffc3a9400b8016 0x1ca2186c11b05a3 0x79c00543118416) (w 0x15ac20785b28017 0x6540cc874a86bb 0x104427e43658462 0x14621b3c10b0212)) (q (w 0x14ca1efc109020a 0xf7e1ef851b021e 0xa9a20fc1730016 0x1dcc394839b032e) (w 0x474153c21d08b2 0x76c0ee83668847 0x8740b9800b0462 0x163a20fc551083e)))))) (q (q (q (q (q (w 0x16a403d83c30db6 0xa04113823d0c3e 0x5ac324843f0806 0x12b422c8729054e) (w 0x87426384750986 0x5d40a48177023e 0x474266848d030a 0x10cc206847a80f7)) (q (w 0x142428585050a2a 0x784261807b008a 0x13d2022c1db0e3e 0x108c0cf86490cde) (w 0x7843af81db008a 0x87411881730016 0xd4c1a8834d06ca 0x3241084045843a))) (q (q (w 0x44c394850680f7 0x1ec0228523023a 0xd4c0b9800b043a 0x1ca2022c1e103b6) (w 0xa9e08e82118436 0x76c02283658ce6 0x18c2022c1730016 0x1ec08e85210e52)) (q (w 0x7840ed81dd043a 0x40ee81db06ca 0x5cc00581dd008a 0x1ca408e4045883e) (w 0x654280407b83b6 0xd9c28d811d0226 0x2c11881db03ba 0x1abc1ef436582e6)))) (q (q (q (w 0xd961b281730016 0xd9e08581130a35 0xd9c280810909f9 0xd960ee836486cf) (w 0x1642112c6af0449 0x14e21e1c5ad081a 0x14c2201c523021e 0x145c0898527063a)) (q (w 0x11ec206869c883f 0x192420f835b0986 0x1ca4206c75f0a4a 0x8c434b85e5023a) (w 0x2c1a6807d06a6 0x11ea20fc35102e6 0x108e1ad84c30786 0xf3c1d78429851e))) (q (q (w 0x8640b783250806 0x1f41a98459023a 0x5cc005875f069a 0x150a1e7c41f06a2) (w 0xac2216c52d021e 0x100c21683c38786 0x47410c83250893 0x76c20f822f079e)) (q (w 0x2c03e81e10ebe 0xd4c1a8834d02e6 0x3240ff43cf86ca 0x474394815f0ce6) (w 0x107e303823103b6 0xd940b9800b079e 0x1abc03d436583ba 0x43c08985370a0a))))) (q (q (q (q (w 0x5cc005841f0a42 0x7741b281410002 0x3c4167807e80f7 0x11403d40f181d6) (w 0x1ee0848550808b 0x16ba0a0c11b03ed 0x10942d741f78d92 0xd9616583ea859f)) (q (w 0x179a1e7c26f0661 0x19b42d8441f808a 0x19b42c544258b6a 0x6a40dc44678b0e) (w 0x119e23385888373 0x119c14984250b65 0xf4c2e3874e884b 0x47410d839b032e))) (q (q (w 0x195439587490356 0x18b20d5c45b0762 0x1b0c180439b88f6 0xb7c172825106de) (w 0x11d637d875284a3 0xdee16f837b05c9 0x91e12383b70515 0x15ca145c2170c7d)) (q (w 0x144202448b8d1a 0x57c11840518bda 0x12b61c484e2880b 0x67a263c1170336) (w 0x4442a044cd82d6 0x77c29544fd8a1e 0x44c295450980f6 0x14b417585928acb)))) (q (q (q (w 0x15e606385f48ad7 0x15c629082eb0ae1 0x14ee28c82eb0a75 0xa221e1c3250785) (w 0xedc07e80e10852 0x10b41e18403009e 0x1d7c0b984d9059e 0x362144c12b064a)) (q (w 0x12401b40d98092 0xf0e04f86ac806f 0x12d41e186010011 0x1d1c05180fe8853) (w 0x10b415884028afb 0x11425a80088b0f 0xb54078458b8a12 0x76c06380fd0056))) (q (q (w 0x103216ac4b503be 0x47410c8231032e 0x7740ed8451089e 0x3ec065807d093e) (w 0x11416a858b013e 0x113e0f081df0a12 0x115c257833d0a49 0x179c095871f00fa)) (q (w 0x3ec065849f03be 0x11416a858b013e 0x4ac206433d8a12 0x77c227833d0bca) (w 0x32c03e849f03c2 0xb542c5809f01f6 0x8c219ec509008a 0xcc408e82190d9e))))))))) (q (q (q (q (q (q (q (q (w 0xacc180807f046a 0x76c19e82e30d6a 0x12d40ee81e103be 0x3fc00b80fb0196) (w 0x142416a858b013e 0xdc41b2407f808a 0xdda16ac2e506f6 0x1fc339433d87c6)) (q (w 0x1bb4004407f83be 0x1cda1b2c02f00b6 0x1ad209ac005026a 0x35437a43778572) (w 0xdee1e180d90012 0x1d7c192807d0891 0x18412d80248893 0x4ac224402580ba))) (q (q (w 0xf0c35280ff009e 0x142403f842906f6 0x7840ef841f008a 0x96c003828884b7) (w 0x1fc214837b03be 0x78420f80450a12 0x27416a873684b7 0x28c2be81b10576)) (q (w 0x7840ef804504b6 0x9204ec50900fe 0x12407e802d0822 0x27409a81b18012) (w 0x1140b9807f0786 0x7740ef81db0a12 0x27610c861a80ff 0x13f40ee81db0449)))) (q (q (q (w 0xac37780f084b7 0x12d400480c701fa 0x1141a286730513 0x7740ef81db0a12) (w 0x178407f42d580fe 0x10321bdc0a3026a 0x27c24f80fb0196 0x1d1400086730512)) (q (w 0xb541bd825b0ab6 0x76c284804502e6 0x97c0ee81e103be 0x43a0409f80fe) (w 0x12409a800884b7 0x10a4110816d004a 0x5cc35e819d083e 0x27c1e181dd03be))) (q (q (w 0xa2216ac0450a12 0x13c2c342898786 0x1bd406a80ff064a 0xa2412d825f0132) (w 0x76c0ee809f05aa 0x77c3af80450a12 0x6c403f81e1054a 0x76c0ee809f0786)) (q (w 0x2660ef80450a12 0xb9c233842509e1 0xb9416f85e5047a 0xc941bd80770dda) (w 0x3ec07f86110082 0x96c04c80a30afa 0x1fc04f82d50512 0x76c0ef81e103ba))))) (q (q (q (q (w 0x1fe284804502e6 0x2a04cc1530239 0x1054317400b8672 0x50632a8140813f) (w 0x13a206cc34d01b1 0x11940914153882a 0x6c620d84ca8247 0x7d2123c34f048d)) (q (w 0x118426941f58002 0x7ce00081f284b7 0x3d212fc35106f5 0x11741ca40f5845a) (w 0xa2619d8436845b 0x54a152c3510ba1 0xcfc09141538002 0x6c611581b08247))) (q (q (w 0x197a115c33b04b5 0x1184144421f843e 0x19e033807e84b7 0x3f407d80490d49) (w 0xa261e186090786 0x3c41188169033d 0x774064820d096a 0x5cc33981df03b6)) (q (w 0x142403f81df00ce 0x14240228289008a 0x5c386406780fe 0x741c8407f8d6a) (w 0xa9c339821d0462 0x5cc0ee81db03be 0x76c182401d80ce 0x19c00e828983ba)))) (q (q (q (w 0x1d44380401d83c2 0xa9e10782270462 0x1d1216ac1df0ebd 0x75424f430583be) (w 0x3c406384fb0012 0x7561b083bd026a 0x75427b86490845 0x13d438b831b0c3e)) (q (w 0x874118819f02d2 0x40ee81df0ce6 0x116c1d182d5060a 0x19c00e82a703b6) (w 0x760b980450a12 0xb1a0cfc3c70461 0x19c0ed801d0c3a 0x75610882c6803b))) (q (q (w 0x78403381db003a 0x5ac3a386b2803b 0x83c1b4860d0462 0x77412f42d583b6) (w 0xd140ea836484bf 0x3fc0ed82d504be 0x8c20eac0a301f6 0x87421f825f899a)) (q (w 0xae40ec80e107c2 0x1d1c00486b5002a 0x28c07d80ff005e 0x94409a401583ba) (w 0x116c15380150576 0x77c0ee80a303aa 0x19c00e81e10512 0x560b980450a12)))))) (q (q (q (q (q (w 0x124a00ec16d0049 0x13fa09ac6650e16 0x40c28d4107820e 0x40c08081068207) (w 0x89c1118230820f 0x16120b9c1db041e 0x7562de85a30756 0xd7a0ecc3b508b5)) (q (w 0x195c08e42238cd6 0x7742ae8193044f 0x195c00e811c8513 0x774118804d0786) (w 0x88c33983df0322 0x136a00ec0150aba 0xa9e08e82238432 0xee411880310e35))) (q (q (w 0x72096c66b025a 0x6e43b5401d83be 0x3820dcc1af06c2 0xc4a16ac0fb0d1e) (w 0xdbc17243058572 0x9fe13f823a8673 0x40c299810d0a01 0x17ac1634103820e)) (q (w 0x2f42a7410783b6 0x7740b940bd8d32 0x83c118839102e7 0x58c012433b83b6) (w 0x13407f40258302 0x606064870682c7 0x160a19fc2b307d1 0xfb21a2c5a10756)))) (q (q (q (w 0x1fa1afc07500ee 0xff419f407f800a 0xd9605086ac867f 0x1b921b4c09502c5) (w 0x24c24f437b8136 0x8c431382208723 0xe5620785688443 0x16d21e1c40f0b59)) (q (w 0x16a21e3c46308ba 0x4c171440d874e 0x117c2d94411802e 0x304183441f88ba) (w 0x159428744238102 0x10a60a2811c884b 0x10de0f187090bf5 0x424085852b0a1e))) (q (q (w 0xe561ca85ac8893 0x1a82227c081003a 0x1dbc22a44518e12 0xcc222ac0810002) (w 0x16a22ec235046e 0x3ec07f80c70822 0x7642128351012a 0x174c0a3445f86a2)) (q (w 0x67411883d301d2 0xcc4137827708be 0x179c1d0836109f2 0x3a61a88335013a) (w 0x49420c848902f1 0x9bc25341798102 0xabc1fc83ce8743 0xfe60748550879f))))) (q (q (q (q (w 0x106635786bd0a05 0x14540ce8709044d 0x80c35e850e88bf 0x7bc03e831b08aa) (w 0x19c14444558182 0x117c04e840f0832 0xec4263810b08aa 0x1a02144c081066a)) (q (w 0x1164309801d0ade 0x9d415486510846 0x13e4198868704de 0x418d828906c2) (w 0x20422e81ef00fa 0x6742e683668513 0xcc41d0819b032e 0xf9a20cc36109f2))) (q (q (w 0xaec00a85c90e86 0x15640f4809d0aba 0xd8420c8459076a 0x7bc1fc8289079e) (w 0x204074845d066a 0x67432b40e988c2 0xfa40de822487f3 0xe8419882c5059a)) (q (w 0xd142ae84c70326 0x10661d183350e3e 0x6741e981eb028d 0x51e13b827504de) (w 0x16bc20c80e90b31 0x1066206858281d3 0x1a4222ac4230aa1 0x1a7c29582a5012a)))) (q (q (q (w 0xd442d485ad0526 0x107c26284c90962 0x53a22fc0810002 0x121c0fa80f7008e) (w 0x8cc254806b00d2 0xbbc1318261040a 0x3041a3842304b6 0x16b42a882b10246)) (q (w 0x13242c1845f0b52 0x131423f84790c26 0xf54169846f0d02 0x107c0f7807d0002) (w 0x1682034c0810832 0x19c205855d025a 0xc6c03483950b5a 0x204074841f03de))) (q (q (w 0xaec0da40698b32 0x3a6084852280d7 0x128207bc0490011 0x7ac212412380e6) (w 0x1b2a096c11d0e12 0x7a4096414f86a2 0x1a6034833503ca 0xf92096c49b04b5)) (q (w 0x14aa102c42706da 0x96e2a882338212 0x794035426183d6 0x1ae0f083e507ce) (w 0x16ba131c20505b9 0xf1c2dd406980d2 0x1a0435c86b485a7 0xd1e04085e90012))))))) (q (q (q (q (q (q (w 0xc1c00482a90d69 0x179c2b743c78102 0x1a041ad829306ba 0xf1c25d86130986) (w 0xd1e040801d068e 0x1324285829506b5 0x133c00484c50096 0x31430583470afe)) (q (w 0x25407d80bb018e 0xa56040801d054a 0xc0414a82890aa1 0xcd4230845d0592) (w 0x7bc03e806905ce 0x16a2144c31b0002 0xa241ca80010562 0xb9c230801d0b06))) (q (q (w 0xc6c0f7807d00d2 0x7c03242898102 0x42c285819d0eaa 0x153c26782b10b36) (w 0x7414a82890afe 0x1f4000831b0602 0x9bc22e833505ce 0xb24198827704ea)) (q (w 0x7bc305806908c2 0x794228401f8102 0xcd429585f30513 0x7e034801f05fa) (w 0x25412686bb01f5 0x17ea14ac081054a 0x2c1a3c1e30446 0x117419a830106bb)))) (q (q (q (w 0x1a603482c9003e 0x154408582890a1d 0x7c1a88069066a 0x28c387401f8b5e) (w 0xcda034c37b05be 0x1cc1f64245848a 0x11521e3c2df0e1e 0x1b5a211c1ef0c3e)) (q (w 0x48c2e54425846a 0x814170412385b6 0x6d4045801c840b 0xefc21a85e3042e) (w 0xf9415d83e70d86 0x7c0f785e706c2 0xdbc03442db8102 0x1964339406985ba))) (q (q (w 0xdbc00482e3012a 0x9dc10b81b507ce 0xb1419985e304de 0x740f7814f00d2) (w 0x20422d837b0682 0xf9c17885e280d3 0xdec03483610d86 0x2041a0801d03de)) (q (w 0xfa404881b480d3 0x11b42f1409185be 0x7bc1ef8091058a 0xd040348081003a) (w 0x1a600f82db07b6 0x1a2048c27f06c1 0x67c22d4069884a 0x108c2cc414f843a))))) (q (q (q (q (w 0x187c00084c50966 0x10fa0cfc08103de 0x1a400f821d029e 0x9fe23a8230836b) (w 0x7c0da8069043a 0x6d6232858880d3 0xb6e3aa814507a5 0x1b8c1d042e38dc6)) (q (w 0x10e43a782e285e3 0x7c03483ff034a 0x25432e43e7884a 0x7bc1a0801d05aa) (w 0xf9c03483ff034a 0x20400f845b06f6 0x2441e343e787b2 0x95407180b88123))) (q (q (w 0x197404a837301f6 0x167205cc4ef065e 0x194c0cf40e388ca 0x67e30586b70ade) (w 0x1154309844f0d01 0x166404083410002 0xaa41ee80b9033e 0x182c30f831b0122)) (q (w 0xffc0d283fd03de 0x7c1f384ef065e 0x65c1e9409180d2 0xb743b2824f023a) (w 0x30423e40b98d6e 0x38c040800108aa 0x185c02380b90552 0x15740d580830146)))) (q (q (q (w 0x6d43a481d903ba 0x24400e845b0682 0x10e41ff83e709de 0x7bc18d861f00d2) (w 0xf7a034c081003e 0x17ac2fd40918016 0xf7c05cc1e30147 0xd4400f80918122)) (q (w 0x64c11840c180d2 0x38e00f80c1043a 0x1cc33b843907d1 0xde400c80a70266) (w 0x11641c3824305c2 0xb82099c00b06a2 0xfb421c80730796 0x4cc1b083e50e1e))) (q (q (w 0x1a02099c45909de 0x11540cbc613072a 0x157438f81330552 0x7c000831b01c6) (w 0x187c060806906a2 0x10d4045808103de 0x38e2cc83bf003e 0x28c099c72306cd)) (q (w 0x2c32e419f843a 0x38c10e830d033e 0x7c060806906a2 0x6961a8813281c7) (w 0x15720d5c35107bd 0x87c08e41b5808a 0x6d40ee819303b6 0x1a4060845901c6)))))) (q (q (q (q (q (w 0x10d40458081003e 0x69210fc01f077e 0x30410e80e303be 0x38c0da801f00d2) (w 0x204034821f0682 0xb7409182e080d3 0xe2c1b6823b058a 0x176439e836104ea)) (q (w 0xfdc213866700d6 0x1a600f81ef00d2 0x8740a781c30cb9 0x1af421d83e480d7) (w 0xa5421186cd0552 0x742b786810c26 0xc0421980010636 0x10942f383610c16))) (q (q (w 0x20400f80690592 0x64c0f840c18ca6 0xc0406084590016 0xb24199826f084a) (w 0xce41af40c180d2 0x116c16a80fb0576 0xac42a140e3812a 0x48e2a881050a72)) (q (w 0x10cc0f7800101c6 0x2041a0801d072a 0x184c14a812281c7 0x74071856f0d02) (w 0xd0420c84330002 0xd4404840e38102 0x109418080c101c6 0xb24173801f0636)))) (q (q (q (w 0x74035409180d2 0x24421a808b0102 0xd9a035c01f077e 0x1ac22c83510d82) (w 0x97419782fb0b7e 0x1a4048801f09de 0x19741ff847480d7 0x30610e808b8462)) (q (w 0xd44186819f0ab9 0xd04060801d008a 0xcbc10e82fb00d6 0x20400f80690122) (w 0x86c35040458b32 0xb242f1865507b6 0x7c02283f700d2 0x11417c801f09de))) (q (q (w 0x171433d401f80d2 0x1a620f82d2808b 0x117416482af0601 0x2460d6871880d7) (w 0x3061d881170959 0xda2071c1550de5 0x2440fe412386a2 0x169c100409183fe)) (q (w 0x4c40528662829f 0xcc4137806a814b 0x1ae1e782c905fa 0xd840de84c7054d) (w 0xb1416684f907d2 0x64c1da83a10662 0x67e00f85748263 0x6960be81ad0239))))) (q (q (q (q (w 0x8341d884c7013a 0x6061068180836b 0x12ac18382bd02e9 0x10c34084570c26) (w 0x11640c081270aba 0xb6c3288185033a 0x1d74198826f04ea 0x1a1c2b782a908ba)) (q (w 0xd141b081b909f2 0xc6c0cf820d036a 0x20419a81310b2a 0x7ac0c083668087) (w 0x13e42ba8331028e 0x10c00f806b06c2 0x11641784127866a 0x15d425e8331024e))) (q (q (w 0x10c035836109f2 0x38a021c599003e 0x169a035c155019a 0x3360fd81ff019e) (w 0x53c0ff86350131 0x834118813f0bb6 0xde40a283928133 0x8340358249025e)) (q (w 0x15d2067c3b90aea 0x10c22e80cf0132 0xd9a04cc335003e 0x9bc04b800f00be) (w 0x117432786c70822 0xaa40cb830681c7 0xb24180809705ca 0x106405d80e701c6)))) (q (q (q (w 0x294124845d00d2 0x25e040831b0b2a 0x83404b86eb03fd 0x15d405284ed0006) (w 0x33c2ba8181003e 0x7c021833508ba 0x189c0d240038132 0xc0058231027e)) (q (w 0x15d41068099014a 0xcd400f845d019e 0x602001c5990086 0x15d4130809786a2) (w 0xcd400f80030133 0x6b40f380f08007 0xc1c05d81fd0122 0x15bc3ab86810c26))) (q (q (w 0x1a41b0841903ae 0x1582048c081041a 0x15a2052c58d01ea 0x29402385a102f2) (w 0x7fc0fe81490342 0x11cc25583070176 0x1a0424284570c26 0x15bc3ab85510aba)) (q (w 0x83404b8091008a 0xc6c2ba833104ee 0x10642ca8335003e 0xaec154804300d2) (w 0xc1b084f90d0e 0x8c2001c5990102 0x7c04c40438c0a 0x1562001c003066a)))))))) (q (q (q (q (q (q (q (w 0x10a00fc2c50592 0x83c22d84a5097e 0x1d4a021c003033e 0x1972022c20f0c4e) (w 0x179c107804507fe 0x1ad419e85f8808b 0x240af83930492 0x1d4409c85df03ce)) (q (w 0x11415286030462 0xc0cf820f0bce 0x9bc13a82e280d3 0x7c1de84bf0666) (w 0x7e001845b06c2 0x10c00f806907b1 0x13ca00fc425033e 0x57c06640438102))) (q (q (w 0x11412282310bbe 0x11610784ef065e 0xd8425f820f0cb9 0x67c001801f008a) (w 0x177c0af8134808b 0x11410782450462 0x67c00f832f09de 0x64c314401f8006)) (q (w 0x83c31382310cba 0xc0cf820f0116 0x1a639285de808b 0x1a2045c20f0326) (w 0x2c045830d0c0a 0xc0cf820f008a 0x29a00fc01f08b2 0x98c102835101be)))) (q (q (q (w 0x10942f1838f058a 0x7ac388863d0e16 0x9d417a866703ca 0x67c32a820f0c46) (w 0x116001801f07ee 0xbd4213838d04fd 0x114197821309de 0xc0cf801f07ee)) (q (w 0xe001819f02e6 0xc2200fc4e70b11 0x2041ad40458102 0x24604082d880d3) (w 0xa0204bc08105ad 0x20433640998102 0x29e04084a2814b 0x1702066c08108f5))) (q (q (w 0x20423740cf8102 0x38e040848481bf 0x1312073c0810d01 0x20417640f58102) (w 0x4c604081f4824f 0x1c0a09ac0810dbd 0x20423541398102 0x51e04081f2828b)) (q (w 0x52010c0810041 0x20403340158102 0x526040839a80cf 0x47200ec0810039) (w 0x12e40484081827e 0xfdc2e786d2829f 0x1fe009807e82ab 0x2c2023c0470131))))) (q (q (q (q (w 0x1c2684099833a 0x10bc15680428163 0x5e6398862a82e7 0xdd20a5c1a70295) (w 0x11642f78029027a 0xe241d883d08053 0x65e2cb8590827b 0x54410581870e41)) (q (w 0x69600b824a833f 0x5e203cc079036d 0x5e60af816b0e7a 0x5f20dac7590e61) (w 0x6b408d87490392 0x60c33881a48373 0x69608e83c10c32 0x3d20e1c2c30461))) (q (q (w 0x53e1d5823f029e 0x4c620a81a70261 0x61c0a8820b03a5 0x11dc0a941c988b2) (w 0x194015803e83a7 0x18d40e1403f80c6 0x18e064821303fe 0x75e22084690c55)) (q (w 0x15720f7c1bd0385 0x7843ae81c900ce 0x7840a0833a80cf 0xb1a033c1af00ce) (w 0x472033c0670352 0x6a60ee81db0392 0x541a082590eb9 0x7ec0af816508b2)))) (q (q (q (w 0x784033874d0416 0xa033c1a90aba 0x6a622c84c109ca 0xf7c02683210e45) (w 0x88c22c81df0ce6 0x76c1638067020e 0x15743298014820f 0xd9a00ac1e1020e)) (q (w 0x1c407f410787f2 0x1c602c83530baa 0xd4c0c880b10ba9 0x5400e40b18776) (w 0x7261fb8474802b 0xe7c0edc11b0e65 0x83c0fb41dd8e72 0x111c00e41df8ada))) (q (q (w 0x7f403c8314803b 0x7a40ec823880f3 0x1c4403c80dd02ae 0x71c34d862b02ca) (w 0x77c0fb87670c9a 0x1a9a03cc56d003a 0xcac2a0856d01b6 0x18d40fb876700f2)) (q (w 0x70c31540798ada 0x77c2b6801d00f2 0x1e6195837e803b 0x15442b681f70d36) (w 0x3763b3801d069a 0xa2c0db81f9062d 0x7f4068837e82cb 0xca413681d702ca)))))) (q (q (q (q (q (w 0x77c2b681f703ba 0x1d9c00e834d0aa2 0x5f4045813283b3 0xd3422c81df0ada) (w 0x7dc0a08767003a 0x59400382668117 0xd2c0eb828b036e 0x7641cc808b00f2)) (q (w 0x77c2b681f701ba 0x1d9c00e834d0aa2 0x7600e856d00ce 0x52033c20f0b29) (w 0xadc1f44079888e 0x18940aa408b87fa 0xf241cf823b0e92 0x1a0c04584eb04e2))) (q (q (w 0xb3c00e860f07ee 0x22c00e40dd8c3e 0x116a045c61f059e 0x13d41674141878a) (w 0x5061388141073e 0x17640aac1e70a55 0xa74154867482cb 0x111c2958673024e)) (q (w 0x176410e81e70c3e 0x8ec12b8591059e 0x110c2b4861f003a 0x75e167843d07de) (w 0x1644154812702c9 0x75c13483050626 0x504221843d07de 0x187c167801d088e)))) (q (q (q (w 0x220a0c5ad0ad2 0x75e36a816581b2 0x1e406e808b0281 0x37637881d68117) (w 0x143c087852b0c3e 0x50608285510222 0x5042a0832b0115 0x1c8a045c61f059e)) (q (w 0x1504287800b043a 0x424082810b0a56 0x22c0ebc34d0aa2 0xb3a045c61f059e) (w 0x3ca0ebc61f03ae 0x6540b880650166 0x11041ff81e7023a 0xcac00e821d0886))) (q (q (w 0x5042a0861f059e 0x2bc07d40b383ae 0x87427a80cb01de 0x2cc287810b0aa2) (w 0x75c0a085410656 0x1972057c61f059e 0x874220872f038e 0x5042a0832b015e)) (q (w 0x75c30f82cf003a 0x1afa03cc0790116 0x1c040e1808b8326 0x17e411881fd006a) (w 0x40a01ac079041e 0x36c0f1817d0e46 0x7ec0e1815f01a2 0x120a057c23103fa))))) (q (q (q (q (w 0x154428780db069a 0x79c2958101021a 0x8242ca8541023a 0x802059c20d0416) (w 0x154428780db01b2 0x79c2958101021a 0xd42ca8541023a 0x1e4106820b0412)) (q (w 0x2bc03c80350166 0xd603c80350b2a 0x6e203cc35106f5 0xec426340af876a) (w 0x11e1d780468167 0x1882068c3b902f5 0x116416a40ef874a 0x40e20981728203))) (q (q (w 0x6d20a0c417029d 0x59c0bc414f8236 0x9608b802482bf 0x3ba0b3c45904a1) (w 0x62401240ef8816 0x112c2238420804b 0x5ce27a85de82e3 0x7a42ec81c90461)) (q (w 0x13920bcc01d0caa 0xfbc326417b8776 0x16b423280148313 0x6d610b86f6802b) (w 0x6e60c386430461 0x52078c02b01e1 0x88c2a0401583c2 0xebc2ae81c9820a)))) (q (q (q (w 0x169c19f823a83b3 0x9240ac80310732 0x4a41e680c10486 0x11641c4818f0c32) (w 0x4740f181068063 0x10641a281d90062 0xd3c2a883af0aba 0xc61a7858306a2)) (q (w 0x67a0acc40f019d 0x2c1b3419f88b2 0x67e0cf811c83b3 0x7620eec2cb080d) (w 0x15420ecc7090446 0x7640d5800b0392 0x7260f3811d06a2 0x76600a872f0cb9))) (q (q (w 0x6a40ec821d0355 0x72412d41ab8392 0x4b429041c986a2 0x79436c85ba825b) (w 0xfec1ff85ba83b3 0x6a4230846503b2 0x155a0ecc1c90232 0x78c29841df8212)) (q (w 0x6a41a8864503be 0x6a60e481c70392 0x7862aa81090a5d 0x195c17781850459) (w 0x4cc14982b10aba 0xc740dd86bd0a5a 0x82409641338856 0x39c26b81330406))))))) (q (q (q (q (q (q (w 0x424293842b019a 0x39e0f08757081e 0xd9c07381090a3d 0xac42a940e781d2) (w 0x146c215810705e6 0x15342a7875b0bfa 0x1d5c21a81e101ce 0xc40ec81a903ca)) (q (w 0x7241a7834906a2 0xc600a81c903c6 0x47c09287150b41 0x137c0c4817081cf) (w 0x1932074c61f0b2a 0x1d9c01a859507c2 0x19c30f41078c3e 0x1574035854080cf))) (q (q (w 0xd642a88047020a 0x12bc26f84210ea2 0x19c0e68495091e 0x18541f285ad07de) (w 0x90412983610b06 0x112c22684470486 0x240d785690342 0xb7c04181b30036)) (q (w 0x6ac08382dd047a 0x187c01a81ad0b2a 0xdbc22d401b8ece 0x6c11d86c306c2) (w 0x16540d5810705ba 0x1d9c30f8035035a 0xef4073855c8037 0x1d9c01a81af0ad2)))) (q (q (q (w 0x3bc2d040478c3e 0x39c0e8849509aa 0x11342ac817b0aba 0x6bc2b481a10896) (w 0xb7411e82df0106 0xd40d685950356 0x552035c7670c3e 0x15a424784df0c6e)) (q (w 0x16b430f8035035e 0x11041f787670e5e 0x47404181cd0b2a 0x110c1f0839d05be) (w 0x113400d80670882 0x16540d581a10896 0xd40d78569035a 0x1a2a00dc61f0ece))) (q (q (w 0x116a033c36107c6 0xd40d685950356 0x16b2073c7670c3e 0x188c39e83e100d6) (w 0xd4033823504ea 0xc1d985a9076e 0x165410787670036 0xf8416e406b8c3e)) (q (w 0x8c411d84750482 0x39c1d9820f00d6 0x1b0c30f81ad0356 0xd400d800300ce) (w 0x197200dc7670b2a 0x83c08e83f703ce 0x6b42ca84f50c9a 0x187c3b38035035e))))) (q (q (q (q (w 0x13d4040823080cf 0x165430f8035035a 0x165410787670006 0xd84023406b8c3e) (w 0x1ac1db83bb0766 0x10742d6404781ce 0x137c118817908ea 0x112c22681cb091e)) (q (w 0x6bc2b481a10b2a 0x16a430f8767006a 0x165430f820f0b42 0xedc001806680d7) (w 0x6c173876700d6 0x123c0744067808e 0x113432a85ad0396 0x6bc2b481a10896))) (q (q (w 0xc023801b05ce 0xd42ca80670766 0x6ac22d87670c3e 0x187c2ca8767035a) (w 0x1274323401b806a 0xab409340478272 0x664011803e80cf 0x63c0d283d08047)) (q (w 0xd142ae838901a2 0xfe08b81190e3e 0x4f2014c1290051 0x87432e406b8336) (w 0xfc20c4081802a 0x3460e38644807f 0x7f40ff81ad0385 0xacc17b82de81cf)))) (q (q (q (w 0xcb40d140e98062 0x4161a4837681df 0x41e1a480310ecd 0x4660a28121028d) (w 0x32c1a686d10cf9 0x25e25c8096825b 0x19e2099c03108b5 0xec33041398136)) (q (w 0x2415d81388077 0x14e123805700a6 0x4aa02bc3510d25 0x4ae00a80d381a6) (w 0x4e632b84710851 0x3aa09ec3eb0b55 0x4840534147838a 0x37c246817502ee))) (q (q (w 0x80c08c81ce8243 0x4840c281198462 0x462090c0df0932 0x3f208cc0df0932) (w 0x1c4c2d540f181e2 0xd94308800882ab 0x14b41d4851c82e3 0x8c20bac6bd0e46)) (q (w 0xb4408e4177841e 0x5dc0c9818b030e 0x22c08e4177841e 0x22e10782310316) (w 0x5dc045815103b5 0x10140ed408b802a 0x19720a8c20f002a 0x83c00a823102be)))))) (q (q (q (q (q (w 0x342d3415f8236 0x10fc21283fd05fe 0x5ac03780db03f6 0x1d4407381c303d6) (w 0x83c03184f50462 0x22c00581510236 0x1be1858554801b 0x140c21084e10361)) (q (w 0x1a2073c10b05d2 0x39c2e182e9053e 0x10fc0d083ef00de 0xc6c0fd85630682) (w 0x13d40e181eb02d6 0x164411884710622 0x3400a811b041e 0xfdc3a9400d82be))) (q (q (w 0x1be32a800d041e 0x5f40ab8007036d 0x83c00a84010c56 0x1d4c037800d0116) (w 0x1be32a820f001a 0x1bf2073c14f0cb9 0x1bc073410b86a6 0x177c045820f002a)) (q (w 0xfb42d5400d801a 0x2fc103804680df 0x8c409c8776808f 0xf7c14483668117) (w 0x46e15c85aa81cf 0x16aa09cc3ff0b55 0xf541b1414f87d2 0x55e1ea82be82a3)))) (q (q (q (w 0x16aa0afc0c30841 0x30c03441778576 0x5e60d985aa80d3 0x332053c0c3014d) (w 0x30c06740cd8186 0x37e06180de819f 0x3d2071c0c301c5 0x30c09340f58186)) (q (w 0x5ee0e085aa824f 0x4d20bec3d5061d 0x1c9c2d541358186 0x62632d85aa830b) (w 0x16aa0c5c3d50a25 0x30c0a2418f8ed6 0x66e13585aa828b 0x142010c0c30041))) (q (q (w 0x30c0a4405187aa 0x59e0b385aa8293 0x16aa03fc3d500fd 0xc2d541a386be) (w 0x10e06180428007 0x7a03cc0790b55 0x30c081401f87aa 0x4c606181308207)) (q (w 0x16aa0a0c0c30281 0xf543b340af815e 0x761ea801c834b 0x5620d4c1b50b55) (w 0xc42d541598186 0x19e06180668063 0x462077c0ef0b55 0x14c2d541198186))))) (q (q (w 0x3a607485aa80a7 0x16aa061c0c30241 0x4cc2d54105820a 0x4ce37c85aa8243) (w 0xd4402a80a101fd 0xed40c9808a8143 0x17fc30680088117 0x28430480a106a2)) (q (w 0x158c1f780ce8143 0x2fc08141ab829e 0xd0c25b80e28207 0x1340c140e38826) (w 0x60e09483b9031a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(1,995415378846400626),(5,14966702233),(6,16980295867),(10,183),(13,14631493755),(14,1007731),(15,9298276019114752237646),(16,4243246565901516333082),(17,64080743203938902759145617),(18,71937543406702542388838534),(20,5030631862748276263157399928823977),(24,14967038066),(25,111610229284998),(26,1458299),(27,999910728377966731),(29,990904629574475924),(31,1071974372884160623),(33,302093036956009496051142082586),(34,12765696388745191309338),(35,309519769833269771526138683421),(40,74962440720620453369135219),(41,69823472938063306794721394),(43,118208171581587),(49,139100771573917),(51,36574286205931623916429337),(52,193520221225040),(53,132506654998697),(55,124258908258418),(56,113811198828691),(60,972895727683526770),(61,1294361),(62,138553096355963),(63,8191336271652905345139),(64,1139547057247461528),(69,138554639868079),(72,12618104419557713690646),(75,15827837888383175770134),(76,8892019777293851410572),(78,16174653597),(79,1396179110363324454),(80,118210050777247),(81,139100301942937),(82,4612231017211601027134),(83,36876591425277632845332502),(87,1085498914386649202),(88,932341340804620427),(89,138554640228521),(92,16979976345),(94,981871590654828571),(96,1135039612752101545),(97,20273120532418747128844295192443011086),(102,1860053724233056318),(103,36876702141800562626854974),(104,16980345013),(105,1491007),(108,120407194738827),(110,999919524471054481),(111,1945622117153095742),(113,302092130261640279830701785110),(115,16711401624),(116,968391028141899890),(119,1139527816330846322),(120,4503160451872970791523218449645707),(122,1927607718643613758),(123,716152614832693382),(128,72241361340147182888730770),(129,284759457890287650490668245021),(130,986406525491798130),(131,14967038075),(133,113810125013137),(138,4612104892778641981480),(140,29245490653426891726726631827045564438),(141,120410953375858),(144,15973671026),(145,968370137823649937),(147,4464634531228745654297),(149,63),(150,120407194837127),(152,36876480744811541320515610),(153,1139540460714762354),(154,292187098125999924993035984925),(156,139104664068210),(158,1099002567986659442),(160,36876037923889975262691350),(162,36876591425276533602140186),(163,846776246285320332),(164,36876702141797263689318462),(165,302093037140332804006163562522),(167,134154512908402),(168,1859699),(169,1396179110363324438),(170,1017933926738837618),(171,981901281160478835),(172,36876702132790063360622647),(175,1693419988264583256),(177,999895335215218833),(178,986375739367628934),(179,5132063720225199252000530349867122),(184,8191340775253606539402),(185,16980344985),(186,846760302561058840),(187,118211661160562),(188,102816350888050),(189,68312389450507019835555954),(190,121510196109427),(192,122058341343389),(193,1040427732532715665),(194,1135043460707270770),(196,1099009712664731762),(197,9297807598024261525520),(199,9298276030114096889970),(203,14362787959),(205,986406526230118514),(207,1004405533321846952),(209,124255217016946),(210,14630740083),(212,139102986346610),(213,337595669094214882998118978263380478591038),(220,130853629173902),(223,851282596369686674),(233,1544797898066550806),(234,131956832059503),(235,14966800507),(238,1135043461982658740),(239,138549069316121),(240,136350046290040),(247,12617932971),(264,16979959953),(272,76171477058551796005568664),(273,11745468573),(274,132503232118941),(275,11812569256),(276,12215238719),(277,37783285817036593185669180),(281,1245215),(294,69521425950599287017750671),(303,8855504611858042912912),(306,3099404326940615180298),(313,53199082445646305766228104),(324,16711393425),(326,1040449725315760270),(334,116562259992721),(337,132505379938449),(338,118208171548814),(339,98967791927453),(341,27506272503543844001349638),(344,36876591438804926616690750),(346,999917329071677587),(392,12550774929),(401,999886538988003475),(402,138553096110173),(403,139103053766856),(410,138553297944732),(411,8191322754810400415879),(417,12618090910408166268950),(419,11745337497),(430,14966562969),(434,999917325447733383),(437,8191349782456284315798),(450,1121528813870096557),(456,113810125037703),(459,12550799513),(481,16643973175),(484,15906513073),(492,1294492),(495,10604478616),(513,113260167888974),(518,16107036751),(520,999917878961627271),(524,16107815023),(530,121510666248348),(534,131951865561200),(539,10537345169),(548,1286175),(568,16174768301),(576,1918659564040838266886),(581,981886983817895994),(584,284754017687187866719820660761),(588,3547447),(591,113810125013127),(594,16040878255),(601,3514715),(604,3514711),(612,3514721),(614,8855504605810728960144),(620,16107552879),(622,10268385367),(625,9298244511517264707756),(634,16980345005),(638,1278096),(651,1135026962529230864),(666,95667981844526),(669,963856092365529116),(676,102816283877533),(685,131956831797359),(687,8191345248066774139019),(691,102265185861690),(693,1080981568514555993),(696,963872585039945786),(700,999912927401320587),(707,4868288383326301803093576165031998),(714,16913219707),(722,1294480),(740,102266796662930),(745,999917325447807129),(747,851267201528725534),(751,1409177),(754,131955220668463),(755,16175128798),(757,16979976365),(761,1179673),(763,1253439),(765,12081004697),(768,999886538987937931),(772,102815008776326),(773,1818735),(774,118210050646163),(776,120410952949907),(782,16980517037),(783,14631256187),(787,136351657074840),(793,118208171532426),(795,1693419988129865753),(796,9298275992726473170974),(804,131955220938833),(805,999886538987913355),(806,139104597278907),(810,16980582641),(811,1482928),(814,1116996073896181912),(820,999917328870744214),(825,10470228112),(830,120407194837134),(831,12654997893409333985302),(834,113810125045905),(836,999897534238507155),(848,16711581868),(849,2039980),(852,1540278906819895321),(853,1071953480082890918),(855,12684951709),(856,132503836172445),(862,16174776465),(870,10604478608),(874,999886538719502471),(878,16979796113),(895,91819355553930),(898,1071952929722867854),(900,11611119761),(910,981886985562701887),(911,13825335343),(913,12617900177),(916,12617883793),(922,995415378779332754),(927,1116978479696125980),(930,102264783110202),(932,16175194339),(943,136353804386393),(945,1116979579207753758),(948,14362542169),(950,999890937168642183),(956,16913219677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2005711,get4 s2005711 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2005711 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13432b81b90239 0x116400581e70322 0x6b62618068831b 0x17ea032c0b700c9) (w 0x53a05bc1e3013a 0xa5c03441af8342 0x6ce10b86bc8363 0x15ca0dac1e30a55)) (q (w 0x69405380e3034e 0x1af42f941b78826 0xd0a0dcc52b043a 0x166c2b581a70cfe) (w 0x6ee00684130aee 0x12e41a181130a15 0x54c24b82eb0383 0xea42ae87230e8a))) (q (q (w 0x3410e84530376 0x164400a85690112 0x8a439187448377 0x6da0e1c0150002) (w 0x6e40dd81c305d6 0x87400685690112 0xcac2c8852b002a 0x18041b280088373)) (q (w 0xdaa0e4c3510377 0x55c1a8832f0c66 0x6e4195832d00ae 0xac0a380f0839b) (w 0x15c0e680c70c96 0x154410e81b906a2 0x2fc248402b8466 0x15a42c8800d0a0a)))) (q (q (q (w 0x29a05fc10d002a 0x1c8c21685350752 0x542b482170366 0xa74151858681e3) (w 0x69c078811d0046 0x22429b80010862 0x10542c8800d0a76 0x8d408780150ad2)) (q (w 0x3641a68171046e 0xf7c108831b084a 0x1af42c340238056 0x5140618203015a) (w 0x1040268535075e 0x40d384030176 0x14dc08580fb01fe 0x43c20a860d0136))) (q (q (w 0x50c02e404186a2 0x69c078811d0332 0xb404185370002 0x12407e80ff01ae) (w 0xd441b280410012 0x84400a8569082a 0x74c1a14041821e 0x3429d80890a6e)) (q (w 0x69429e80410b22 0xc6c0878023064e 0xac1ef80150ad2 0x8e01586730a56) (w 0xae29b81110a09 0x5540d180730335 0xfbc0d7404182f6 0x64c045822080e7))))) (q (q (q (q (w 0xfc4093408b802a 0x30e14781ac815b 0x4741d7806b019a 0x22c32b855d0c4e) (w 0x1d7c158842d033a 0xd34192801506a2 0x149a035c3530806 0xbac29d85710206)) (q (w 0xe1421683a70562 0x79408e87290622 0xd4c201806b03d2 0xd442c88413034a) (w 0x1ae339834d064a 0x22e0f381e3033d 0x15042b480470ae9 0x22c2cc82ad0b5e))) (q (q (w 0x34c192806b0016 0xd341a880150b22 0x2b40f285ac808f 0xab42b4852b023a) (w 0x16441a68599002a 0xa2035c5af06a2 0x54403581e90166 0x88c1a9835106ba)) (q (w 0x2942ce4029808e 0x69404480e30b3e 0x14bc1d780a480d7 0x19a045c5230a62) (w 0xebc2bf8589003e 0x1d7c045856900d6 0x1ca4285401f8b22 0x38c357811d0226)))) (q (q (q (w 0xd442c8834d034a 0x1ae11285e480cf 0x15a404482eb00cd 0x7c0f481e500d6) (w 0x11c014855d06ba 0x34c1a8859106a6 0xd74295834d002a 0x2c011401f808e)) (q (w 0x1a8c014c5eb09ea 0xc7c0814047803e 0x19e28c85270a42 0x19e03380b90015) (w 0x22e04082a70015 0x22c0f1802301a1 0x19c10e8231027e 0x342c8834d008e))) (q (q (w 0x1572023c351003e 0x1ac033c11d0bd6 0x874118813f036a 0x5d4339406b86a6) (w 0xfc08e821703c6 0x1164023806b0052 0xa61a8801f06a6 0x2240a981c1092d)) (q (w 0x15740c887450ad2 0x195c0f2875f0e3e 0x2ac00680150b22 0x7a42f28066808f) (w 0xfc0f640678caa 0x11c00a845900ce 0x2ac1a6835106a6 0x6da01fc01f0052)))))) (q (q (q (q (q (w 0x3417585690112 0xd3401f8029003e 0xa61a880150b22 0x2fa01fc2170385) (w 0x2040c185370916 0x8a42f5803f023a 0x541a6871d0156 0x7c00680290002)) (q (w 0x8a42f586a306a2 0x148400f80150052 0x3401480010bee 0x38a000c351003e) (w 0xd8409e401f834a 0xfe26480688053 0x612023c1570005 0x19e22d8749037a))) (q (q (w 0xaac13e808d0121 0xd5c1488043008a 0x106c07a84b30972 0x1ae1a98578808b) (w 0x152a018c03106a9 0x8c00a86390c6e 0x146c20480cd09be 0x15c0e4408b8aaa)) (q (w 0x2460878546811b 0x2440ef818100f9 0x105417e80788123 0x4ac0e740ad8786) (w 0x2e609581ca8167 0x29a052c12b0149 0x4ac06640a78256 0x33609580ce817f)))) (q (q (q (w 0x37a067c12b0561 0x4ac07a40d38256 0x38e095822a81bf 0x161a078c12b0291) (w 0x4ac02140f58256 0x40e09581408087 0x462086c12b02b1 0x4ac0d541198256)) (q (w 0x1160958044824f 0x7a045c12b0115 0x1cc053401f8256 0x542e44073819a) (w 0x4f61a883648257 0x7a023c0470e69 0x5432e401f8606 0x51600a82208283))) (q (q (w 0x29c06f83d7012d 0x7fa04bc089021a 0x3242a4820d03de 0x143408985288193) (w 0x13402c8506828f 0xd4c3b6800880b3 0x164283807100d6 0x64c04e822680b3)) (q (w 0xe9c0a385110252 0x2ac33980590756 0x1af420640598226 0x2742064129842a) (w 0x164094813b023a 0x42a094c10f0a82 0x1c405881478dfe 0x51a0a4c0ab0806))))) (q (q (q (q (w 0x1af2038c07100d6 0x75402e80f901ca 0x13409780110032 0x7b2008c0710322) (w 0x9432b813b0d46 0xe8c00a81910022 0x1640948149009a 0x13438240118156)) (q (w 0x44c008850f0746 0x7b2008c1090aa2 0x195c10e86a10182 0x2ac0ce809d0d7a) (w 0x18200cc4d9002a 0x13c34282a101ca 0x156c2c0819d0d7a 0x15741d683af0032))) (q (q (w 0x442a8810f0a82 0x46089850f0212 0x4429583230011 0x14aa00cc06b06a6) (w 0x6600880190722 0x6429580b70831 0x6627e85a50022 0x960c883470d99)) (q (w 0x16600583510462 0x52a030c4150295 0x5fc08f8567017a 0x195c08e821902c2) (w 0x79c1018459072e 0x9400a8569082a 0xd3c01880590016 0x2e08383510692)))) (q (q (q (w 0x175c22040258466 0x29404583ef0c72 0x146c3b18011021a 0x542b481e1004a) (w 0x41c00583df01ce 0xd3c1a883490062 0x963a4818e8017 0x6fc01286b109c5)) (q (w 0x5402b809d042a 0x19cc0ce8144804b 0x9403381408063 0xbcc07840258016) (w 0x941be808d0a2a 0xf0c08980110062 0x2e2012c0150ad2 0x63c29f81a1024a))) (q (q (w 0xd842ae8181015e 0x942f380a108b6 0x126403d810f0016 0x15a41e1801101a6) (w 0xc9407a4025802a 0x6ec32440318e7e 0x16602b800b00d2 0x15c00581bb0a2d)) (q (w 0xbcc046851480cf 0x94018806700b2 0x130c03d810f0226 0x15a41e18011017e) (w 0xcc18c4025802a 0x2c065867d025a 0x592018c6110236 0x18440188673027a))))))) (q (q (q (q (q (q (w 0x10ac064853c8067 0xcc012809100fa 0x9603d810f0016 0x10cc0a0820f0a6d) (w 0xce001853d0352 0x16609e861102c9 0x3f42ae80bb0231 0x40402481890106)) (q (w 0x19e29b80090256 0x5dc13981670499 0x50c03380070136 0x5041f78199041e) (w 0xcc0d4810d023a 0x4f410880590006 0x2c339873f0a8a 0x15a41e1810f0022))) (q (q (w 0x1ec0128121002a 0x53c0188046800f 0x4ac077813901a2 0x15c031821d0102) (w 0x1e03d8025000e 0x9e401e86bd073d 0x71c2af80f3088a 0x8740408627038a)) (q (w 0x432012c0150046 0x23428a818b05e6 0x15a40058025003a 0x1ec0898011002a) (w 0x5342404025800e 0x1574010813102ba 0x3fc07d804d0176 0x20c0438085026e)))) (q (q (q (w 0x193429b8153013e 0x12641f783f30046 0x34c06680f10a8e 0x151402c81a5014a) (w 0x1c01286730e7e 0x43c008800b00f6 0x1e00a85690786 0x14fc24c81250165)) (q (w 0x10cc2ae828d01a6 0x2429b80b1006e 0x20c04d853d0c12 0x4f4085805901fa) (w 0x2c1ef8673009e 0x15a41e1810f0022 0x127a011c007002a 0x15c2bc80090c66))) (q (q (w 0x1c011807b0016 0x143c08785410512 0x10dc003c52b0226 0xb92011c5a507b2) (w 0xe44143800902ee 0x9604a82a50016 0xc602d81050005 0x174c152802f0049)) (q (w 0x1c00580230242 0x36c2528040804b 0x5401280030062 0x2c2e982a5005e) (w 0x5cc0118121000e 0x13342224003800e 0x18740f5823100a2 0x2c2ef81170436))))) (q (q (q (q (w 0xcbc1b54025812a 0x174c012817d09fa 0x8c0f180950016 0x78c0518003000e) (w 0x8442fd4003800e 0xe00381e30006 0x2fc17380c300c9 0x2b403c807d064a)) (q (w 0x5b438480090c22 0x17ec39481950622 0x4f42e9802f0e3e 0x58c2ae82a5009e) (w 0x1a2012c0950016 0x192405a803b064a 0xce05f84c305ce 0xde04e847101c1))) (q (q (w 0x1401b801b0065 0xc400b8337020a 0x1c7c2e9802f004a 0x1542ae8095093e) (w 0xa9420882fd0786 0x1a002c5df0016 0x61c35540178bf6 0xdc41b7805300b6)) (q (w 0xbf40ee806f0052 0x5dc03a807905ca 0x9400280170012 0xa9401780150ad2) (w 0x25407480030ba6 0x1600580070046 0x1400bc1e3000d 0xa14141827a800b)))) (q (q (q (w 0x179405f81ac8037 0x16c032828f0546 0x9617383250aba 0x5fc08f80610055) (w 0x93401283b90246 0x5bc0b0816d0036 0xa940178203045e 0x183400e84150176)) (q (w 0x1400b81e7023a 0xb9416f80150ad2 0x25433482b50476 0xc8c2e98077066a) (w 0x184400180070016 0x6c02d40258046 0x1ca40b58169030e 0x8ec19a80250462))) (q (q (w 0x1dc15a866905ca 0xbc3088323023a 0x5c0f385d3054a 0x1c01180950006) (w 0xa9401780090016 0x2c00380230ba6 0xb9c30580a4802f 0x8200dc00b0822)) (q (w 0x15142c48207075e 0x6e05d801b0af6 0x6a001c0030b5d 0x174c06d80cb03d6) (w 0x157404a849f0016 0xc03f82a500aa 0x8c1528005002e 0x2c00a8569000e)))))) (q (q (q (q (q (w 0x32406c84fc8007 0x3ec049852a800b 0x1406d810f0012 0x3242ca8541069a) (w 0xd4001800d02f2 0x3543444005803a 0x1430f81d70256 0x11241ec4005806a)) (q (w 0x592002c0050aa2 0x3dc0544007825a 0x1a8c2d6400b8026 0x1684000870900e6) (w 0x600a81970ad2 0xc6c06080cf0b51 0x3b410e86af045e 0x407d806d01d6))) (q (q (w 0x1a142c181030b42 0x15440448769018a 0x12e435482a90212 0x65c002801101be) (w 0x542b480030b22 0x3f2006c4370a56 0x40c00080fb0016 0x2e00a86850b06)) (q (w 0x47403481330ef1 0x654117828f0792 0x4e02e805f027e 0x3fc2c181030001) (w 0x12c009800f0216 0x132400580c70012 0x37c25c86a90552 0x166400f8197000a)))) (q (q (q (w 0x4242a8800d000e 0x164400a85690112 0x14ac00880030ed2 0x25c0934001886e) (w 0x1a8c05385ad0342 0x540cb85690112 0x1aa415480010072 0x1da400880df0972)) (q (w 0x142c884370a56 0xc00a81970ad2 0x1e1fa81148003 0x16bc2f5825f0889) (w 0xe0c034831b000e 0xfbc2d4829b0702 0x3c40ad8219013a 0x16b408e82e902be))) (q (q (w 0x137c0f581e703c6 0x37c05f852b0992 0x428780190226 0x540cb80050b22) (w 0xd3406e40018006 0x6c414c8264800f 0x38c26482c100d2 0x136406f8043026a)) (q (w 0x33c2c180b10aba 0x540cb80050b52 0x1c2cc831f0006 0x1b742d78207004e) (w 0x444287810f0a56 0x264000854107b2 0x2ec01680d70aea 0xf6402480fd01fe))))) (q (q (w 0x43c29581110a1e 0xfa005c0010a82 0x157438f80df008a 0x3ec0b185830176) (w 0x2c004808f0216 0x15a400285910daa 0xc7c0018015032e 0x43c29580070b32)) (q (w 0x15041ec81110a1e 0x14ac0c684dd0002 0xf64088810f0a1e 0xc2c880010a82) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  intro h16 h53 h92 h95 h96 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2005711 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),Z3004,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z510 u66 66),Z1983,Z3488,(R Z510 u66 66)⟩,⟨(R u16 Z778 16),(R Z2275 u112 112),Z3897,(R u16 Z778 16)⟩,⟨(R Z1179 u95 95),Z2664,Z4108,(R Z1179 u95 95)⟩⟩,⟨⟨Z185,Z1551,(R Z3094 u28 28),Z185⟩,⟨Z556,Z2047,Z3613,Z556⟩,⟨Z922,(R u48 Z2341 48),Z3924,Z922⟩,⟨Z1235,(R (R Z2804 u114 114) u117 117),(R (R Z4153 u53 53) u117 117),Z1235⟩⟩,⟨⟨Z300,Z1777,(R (R Z3226 u125 125) u128 128),Z300⟩,⟨Z634,(R u34 Z2125 34),Z3756,Z634⟩,⟨(R u82 Z1009 82),(R u63 (R u48 Z2392 48) 63),(R (R Z3956 u53 53) u117 117),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2883,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z403 u80 80),Z1854,(R u63 (R u48 Z3267 48) 63),(R Z403 u80 80)⟩,⟨Z669,(R Z2220 u123 123),Z3860,Z669⟩,⟨(R u82 Z1107 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4038,(R u82 Z1107 82)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2948,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1527 96),(R u63 Z3019 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z522,Z2008,Z3540,Z522⟩,⟨(R u48 (R u16 Z784 16) 48),Z2300,Z3907,(R u48 (R u16 Z784 16) 48)⟩,⟨Z1211,Z2680,Z4112,Z1211⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1571 63),(R u63 Z3125 63),(R u1 Z207 1)⟩,⟨Z564,Z2064,Z3641,Z564⟩,⟨Z950,Z2363,Z3934,Z950⟩,⟨Z1262,(R u63 Z2815 63),(R (R Z4158 u53 53) u117 117),Z1262⟩⟩,⟨⟨Z328,Z1792,(R u63 Z3236 63),Z328⟩,⟨Z647,(R u98 Z2154 98),Z3762,Z647⟩,⟨Z1023,(R u127 Z2420 127),Z3963,Z1023⟩,⟨(R u82 Z1332 82),Z2901,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1932 98),Z3317,(R u1 Z421 1)⟩,⟨Z707,(R u48 Z2229 48),Z3873,Z707⟩,⟨(R u82 Z1114 82),Z2619,(R (R Z4045 u53 53) u117 117),(R u82 Z1114 82)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z2961 u123 123) u125 125),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1535,(R u63 Z3029 63),(R u65 Z117 65)⟩,⟨Z542,(R u48 Z2016 48),Z3574,Z542⟩,⟨(R u48 (R u16 Z792 16) 48),Z2315,Z3914,(R u48 (R u16 Z792 16) 48)⟩,⟨(R u96 Z1216 96),(R Z2697 u114 114),(R (R Z4119 u53 53) u117 117),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z3137 63),(R u65 Z232 65)⟩,⟨(R u92 Z599 92),(R Z2088 u33 33),Z3686,(R u92 Z599 92)⟩,⟨Z963,(R Z2376 u112 112),Z3939,Z963⟩,⟨Z1277,(R u127 Z2837 127),Z4162,Z1277⟩⟩,⟨⟨Z340,(R u98 Z1827 98),(R u63 Z3243 63),Z340⟩,⟨Z654,(R u98 Z2163 98),Z3774,Z654⟩,⟨Z1051,(R u127 Z2427 127),(R (R Z3976 u53 53) u117 117),Z1051⟩,⟨Z1367,(R Z2910 u128 128),Z1367,Z1367⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1943 98),Z3328,(R u65 Z443 65)⟩,⟨(R Z721 u80 80),(R u48 Z2240 48),Z3881,(R Z721 u80 80)⟩,⟨(R u82 Z1121 82),Z2636,Z4054,(R u82 Z1121 82)⟩,⟨Z1470,Z2966,Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1540 96),(R u63 Z3036 63),(R u65 Z128 65)⟩,⟨Z550,(R u48 Z2028 48),Z3579,Z550⟩,⟨(R u82 Z907 82),(R Z2328 u125 125),Z3918,(R u82 Z907 82)⟩,⟨(R u96 Z1225 96),Z2793,(R (R Z4128 u53 53) u117 117),(R u96 Z1225 96)⟩⟩,⟨⟨Z287,(R u98 Z1739 98),Z3220,Z287⟩,⟨(R Z613 u80 80),Z2102,Z3722,(R Z613 u80 80)⟩,⟨(R u82 Z997 82),Z2382,Z3949,(R u82 Z997 82)⟩,⟨(R Z1286 u81 81),(R u127 Z2850 127),Z4166,(R Z1286 u81 81)⟩⟩,⟨⟨Z346,(R u98 Z1837 98),(R u127 Z3260 127),Z346⟩,⟨Z659,Z2195,Z3829,Z659⟩,⟨(R (R Z1074 u81 81) u117 117),(R u48 (R u16 Z2453 16) 48),Z4017,(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2935,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1950 98),Z3339,(R u65 Z452 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z2257,Z3885,(R (R Z771 u80 80) u95 95)⟩,⟨Z1155,(R Z2645 u123 123),Z4062,Z1155⟩,⟨Z1490,Z2994,Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R Z3013 u114 114),(R u65 Z24 65)⟩,⟨Z512,Z1991,Z3495,Z512⟩,⟨(R u16 Z779 16),Z2276,Z3901,(R u16 Z779 16)⟩,⟨(R Z1180 u95 95),Z2665,(R (R Z4109 u53 53) u117 117),(R Z1180 u95 95)⟩⟩,⟨⟨Z186,(R u63 Z1566 63),(R Z3096 u28 28),Z186⟩,⟨Z557,Z2053,Z3620,Z557⟩,⟨Z934,(R u48 Z2343 48),Z3928,Z934⟩,⟨Z1236,Z2806,Z4154,Z1236⟩⟩,⟨⟨Z308,Z1780,(R (R Z3227 u125 125) u128 128),Z308⟩,⟨Z637,(R u98 Z2145 98),Z3758,Z637⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u63 Z2394 63),Z3957,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2884,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R Z404 u80 80),Z1867,(R u63 Z3269 63),(R Z404 u80 80)⟩,⟨Z704,(R Z2221 u123 123),Z3861,Z704⟩,⟨(R u82 Z1108 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4039,(R u82 Z1108 82)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2958,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1528 96),(R u63 Z3023 63),(R u1 Z99 1)⟩,⟨Z531,Z2009,Z3542,Z531⟩,⟨(R u48 (R u16 Z786 16) 48),Z2303,Z3908,(R u48 (R u16 Z786 16) 48)⟩,⟨(R u96 Z1213 96),Z2681,Z4113,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z1572 63),(R u63 Z3127 63),(R u65 Z221 65)⟩,⟨Z565,Z2065,Z3661,Z565⟩,⟨Z960,Z2365,(R (R Z3935 u53 53) u117 117),Z960⟩,⟨Z1265,(R u63 Z2823 63),(R (R Z4159 u53 53) u117 117),Z1265⟩⟩,⟨⟨Z331,(R Z1794 u97 97),(R u63 Z3237 63),Z331⟩,⟨Z648,(R u98 Z2157 98),Z3763,Z648⟩,⟨Z1025,(R u127 Z2422 127),Z3964,Z1025⟩,⟨(R Z1363 u28 28),(R Z2906 u128 128),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1936 98),Z3318,(R u1 Z426 1)⟩,⟨(R Z718 u80 80),(R u48 Z2230 48),Z3874,(R Z718 u80 80)⟩,⟨(R u82 Z1115 82),Z2620,Z4046,(R u82 Z1115 82)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z2962 u123 123),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1536,(R u63 Z3030 63),(R u65 Z125 65)⟩,⟨Z543,(R u48 Z2019 48),Z3575,Z543⟩,⟨(R u48 (R u16 Z795 16) 48),(R Z2323 u125 125),Z3915,(R u48 (R u16 Z795 16) 48)⟩,⟨(R u96 Z1217 96),(R Z2699 u114 114),Z4120,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3140 63),(R u65 Z233 65)⟩,⟨(R u92 Z605 92),Z2093,Z3697,(R u92 Z605 92)⟩,⟨(R Z964 u81 81),(R Z2377 u112 112),Z3940,(R Z964 u81 81)⟩,⟨Z1280,(R u127 Z2840 127),Z4163,Z1280⟩⟩,⟨⟨Z341,(R u98 Z1828 98),(R u63 Z3245 63),Z341⟩,⟨Z656,Z2170,Z3784,Z656⟩,⟨Z1057,(R u127 Z2428 127),Z3977,Z1057⟩,⟨(R u92 Z1369 92),(R Z2911 u128 128),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1944 98),Z3333,(R u65 Z446 65)⟩,⟨(R Z723 u80 80),(R u48 Z2242 48),Z3882,(R Z723 u80 80)⟩,⟨Z1129,(R Z2641 u123 123),Z4055,Z1129⟩,⟨Z1471,Z2969,Z1471,Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1541 96),(R u63 Z3037 63),(R u65 Z129 65)⟩,⟨Z551,(R u48 Z2031 48),Z3591,Z551⟩,⟨(R u82 Z910 82),Z2329,Z3919,(R u82 Z910 82)⟩,⟨(R u96 Z1226 96),Z2794,Z4129,(R u96 Z1226 96)⟩⟩,⟨⟨Z293,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3222,Z293⟩,⟨Z618,Z2106,Z3733,Z618⟩,⟨(R u92 (R u82 Z998 82) 92),(R u63 (R u48 Z2385 48) 63),Z3950,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1288,(R u127 Z2852 127),Z4167,Z1288⟩⟩,⟨⟨Z349,(R u98 Z1838 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z349⟩,⟨Z660,Z2209,Z3830,Z660⟩,⟨Z1076,(R u48 Z2456 48),Z4028,Z1076⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2938,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨Z486,Z1955,Z3341,Z486⟩,⟨(R (R Z773 u80 80) u95 95),Z2258,Z3886,(R (R Z773 u80 80) u95 95)⟩,⟨Z1161,(R Z2646 u123 123),Z4063,Z1161⟩,⟨(R (R Z1495 u95 95) u125 125),Z2995,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1509,(R Z3015 u114 114),(R u65 Z25 65)⟩,⟨Z515,Z1997,Z3496,Z515⟩,⟨(R u48 (R u16 Z781 16) 48),Z2297,Z3902,(R u48 (R u16 Z781 16) 48)⟩,⟨Z1182,Z2678,Z4110,Z1182⟩⟩,⟨⟨(R Z191 u66 66),(R u63 Z1568 63),(R u92 Z3117 92),(R Z191 u66 66)⟩,⟨Z558,Z2056,Z3632,Z558⟩,⟨Z935,(R u48 Z2345 48),Z3929,Z935⟩,⟨Z1247,(R u63 Z2811 63),Z4155,Z1247⟩⟩,⟨⟨Z310,Z1781,(R Z3229 u128 128),Z310⟩,⟨Z645,(R u98 Z2148 98),Z3760,Z645⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u63 Z2396 63),Z3959,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2888,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1875 u33 33) u53 53),(R u63 (R u48 Z3270 48) 63),(R Z405 u80 80)⟩,⟨Z705,(R Z2222 u123 123),Z3863,Z705⟩,⟨(R u82 Z1109 82),Z2594,Z4040,(R u82 Z1109 82)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z2959 u123 123) u125 125),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1529 96),(R u63 Z3024 63),(R u65 Z115 65)⟩,⟨Z532,Z2010,Z3543,Z532⟩,⟨(R u16 Z788 16),Z2306,Z3912,(R u16 Z788 16)⟩,⟨Z1214,Z2690,Z4114,Z1214⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1573 63),(R u63 Z3128 63),(R u65 Z225 65)⟩,⟨(R u16 Z572 16),Z2076,Z3680,(R u16 Z572 16)⟩,⟨Z961,Z2374,Z3936,Z961⟩,⟨Z1268,(R u63 Z2824 63),(R (R Z4160 u53 53) u117 117),Z1268⟩⟩,⟨⟨Z334,(R Z1795 u97 97),(R u63 Z3240 63),Z334⟩,⟨Z650,(R u98 Z2160 98),Z3764,Z650⟩,⟨Z1037,(R u127 Z2424 127),Z3969,Z1037⟩,⟨(R Z1364 u28 28),(R Z2907 u128 128),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1937 98),Z3325,(R u65 Z434 65)⟩,⟨(R Z719 u80 80),Z2233,Z3875,(R Z719 u80 80)⟩,⟨(R u82 Z1119 82),Z2623,Z4047,(R u82 Z1119 82)⟩,⟨(R u92 Z1444 92),(R (R Z2964 u123 123) u125 125),(R u92 Z1444 92),(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1538 96),(R u63 Z3031 63),(R u65 Z126 65)⟩,⟨Z545,(R u48 Z2020 48),Z3577,Z545⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2325 u125 125),Z3916,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1222 96),Z2767,Z4121,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),Z3177,(R u65 Z237 65)⟩,⟨(R u92 Z607 92),Z2094,Z3716,(R u92 Z607 92)⟩,⟨(R Z966 u81 81),(R Z2378 u112 112),Z3943,(R Z966 u81 81)⟩,⟨(R Z1282 u81 81),(R u127 Z2841 127),Z4164,(R Z1282 u81 81)⟩⟩,⟨⟨Z343,(R u98 Z1829 98),(R u63 Z3246 63),Z343⟩,⟨Z657,Z2191,Z3789,Z657⟩,⟨Z1063,(R Z2430 u112 112),Z3979,Z1063⟩,⟨(R u92 Z1370 92),Z2912,(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1948 98),Z3335,(R u65 Z449 65)⟩,⟨Z735,Z2252,Z3883,Z735⟩,⟨Z1153,(R Z2642 u123 123),(R (R Z4060 u53 53) u117 117),Z1153⟩,⟨Z1473,Z2978,Z1473,Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1542 96),Z3092,(R u65 Z130 65)⟩,⟨Z554,Z2041,Z3595,Z554⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2332 48),Z3922,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1228 96),Z2799,Z4131,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1746,(R (R Z3224 u125 125) u128 128),(R Z296 u66 66)⟩,⟨Z621,(R Z2112 u97 97),Z3735,Z621⟩,⟨(R u82 Z1000 82),(R u63 (R u48 Z2388 48) 63),Z3951,(R u82 Z1000 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2855 u117 117),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1839 98),(R u63 Z3265 63),(R Z400 u80 80)⟩,⟨Z664,(R Z2217 u123 123),Z3837,Z664⟩,⟨(R u18 Z1081 18),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z4029 u53 53) u117 117),(R u18 Z1081 18)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2946,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨Z498,Z1959,Z3462,Z498⟩,⟨(R (R Z774 u80 80) u95 95),Z2259,Z3895,(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1176 u95 95),Z2647,Z4064,(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2997,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1510,(R Z3017 u114 114),(R u65 Z28 65)⟩,⟨Z520,Z2003,Z3525,Z520⟩,⟨(R u16 Z782 16),Z2299,Z3906,(R u16 Z782 16)⟩,⟨(R u96 Z1210 96),Z2679,Z4111,(R u96 Z1210 96)⟩⟩,⟨⟨Z194,(R u63 Z1569 63),(R (R Z3118 u123 123) u128 128),Z194⟩,⟨Z559,(R Z2059 u112 112),Z3639,Z559⟩,⟨Z948,Z2361,Z3930,Z948⟩,⟨Z1248,(R u63 Z2814 63),Z4156,Z1248⟩⟩,⟨⟨Z320,Z1789,(R u63 Z3232 63),Z320⟩,⟨Z646,(R u98 Z2151 98),Z3761,Z646⟩,⟨(R u82 Z1012 82),(R u63 Z2398 63),Z3960,(R u82 Z1012 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2889,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z406,(R (R Z1901 u97 97) u117 117),(R u63 (R u48 Z3272 48) 63),Z406⟩,⟨Z706,Z2223,Z3866,Z706⟩,⟨(R u82 Z1113 82),Z2604,Z4044,(R u82 Z1113 82)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R (R Z2960 u123 123) u125 125),(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1530 96),(R u63 Z3025 63),(R u65 Z116 65)⟩,⟨Z539,Z2011,Z3572,Z539⟩,⟨(R u48 (R u16 Z790 16) 48),Z2309,(R (R Z3913 u53 53) u117 117),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1215,(R Z2696 u114 114),Z4118,Z1215⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u92 Z1643 92) 96),(R u63 Z3136 63),(R u65 Z231 65)⟩,⟨(R u92 Z594 92),Z2077,Z3684,(R u92 Z594 92)⟩,⟨Z962,Z2375,Z3938,Z962⟩,⟨Z1274,(R u63 Z2826 63),(R (R Z4161 u53 53) u117 117),Z1274⟩⟩,⟨⟨Z335,(R u98 Z1826 98),(R u63 Z3241 63),Z335⟩,⟨Z652,(R u98 Z2161 98),Z3773,Z652⟩,⟨(R (R Z1046 u17 17) u53 53),(R u127 Z2425 127),Z3971,(R (R Z1046 u17 17) u53 53)⟩,⟨(R Z1366 u28 28),(R Z2909 u128 128),(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),Z3327,(R u65 Z437 65)⟩,⟨(R Z720 u80 80),(R u48 Z2235 48),Z3880,(R Z720 u80 80)⟩,⟨(R u82 Z1120 82),Z2632,Z4048,(R u82 Z1120 82)⟩,⟨Z1447,Z2965,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1539 96),(R u63 Z3035 63),(R u65 Z127 65)⟩,⟨Z547,(R u48 Z2025 48),Z3578,Z547⟩,⟨(R u82 Z906 82),(R Z2327 u125 125),Z3917,(R u82 Z906 82)⟩,⟨(R u96 Z1223 96),Z2768,Z4122,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z3200,(R u65 Z238 65)⟩,⟨(R u92 Z611 92),Z2096,Z3719,(R u92 Z611 92)⟩,⟨(R u18 Z974 18),(R Z2379 u112 112),Z3945,(R u18 Z974 18)⟩,⟨(R Z1285 u81 81),(R u127 Z2849 127),Z4165,(R Z1285 u81 81)⟩⟩,⟨⟨Z344,(R u98 Z1836 98),(R u63 Z3247 63),Z344⟩,⟨Z658,Z2193,Z3826,Z658⟩,⟨(R (R Z1072 u81 81) u117 117),(R u48 (R u16 Z2450 16) 48),Z3980,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u92 Z1375 92),Z2922,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1949 98),Z3337,(R u65 Z450 65)⟩,⟨Z750,Z2253,Z3884,Z750⟩,⟨Z1154,(R Z2644 u123 123),Z4061,Z1154⟩,⟨Z1479,Z2992,Z1479,Z1479⟩⟩⟩,⟨⟨⟨Z184,Z1546,(R Z3093 u28 28),Z184⟩,⟨Z555,Z2044,Z3596,Z555⟩,⟨Z917,(R u48 Z2333 48),Z3923,Z917⟩,⟨Z1231,(R (R Z2802 u114 114) u117 117),Z4132,Z1231⟩⟩,⟨⟨(R Z298 u66 66),Z1763,(R (R Z3225 u125 125) u128 128),(R Z298 u66 66)⟩,⟨Z628,(R Z2115 u97 97),Z3739,Z628⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u63 (R u48 Z2390 48) 63),Z3955,(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u82 Z1319 82),Z2859,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1841 98),(R u63 Z3266 63),(R Z401 u80 80)⟩,⟨Z666,(R Z2219 u123 123),Z3858,Z666⟩,⟨(R u82 Z1103 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4030,(R u82 Z1103 82)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2947,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R Z509 u66 66),Z1979,Z3467,(R Z509 u66 66)⟩,⟨(R (R Z775 u80 80) u95 95),(R Z2270 u112 112),Z3896,(R (R Z775 u80 80) u95 95)⟩,⟨(R Z1177 u95 95),Z2652,Z4104,(R Z1177 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2998,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
